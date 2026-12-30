import Nilpotent.AppBCollision

/-! Appendix B.1. A continuous local choice of frame independent of
the individual limiting speed eigenvectors. Project the reference
columns onto the BD space using the canonical pairing. -/
noncomputable section
namespace Nilpotent.AppB
open Filter Matrix Complex General Channels
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def project (u : ι → V ι) (x : V ι) :=
  ∑ i, (-I * W x (star (u i))) • u i

theorem project_unitary (u : ι → V ι) (x : V ι) {L : Matrix ι ι ℂ} (hl : Lᴴ * L = 1) :
    project (fun i => ∑ k, L k i • u k) x = project u x := by
  have h (i) : W x (star (∑ k, L k i • u k)) =
      ∑ k, star (L k i) * W x (star (u k)) := by
    change form _ _ = _
    simp only [star_sum,star_smul,map_sum,map_smul,smul_eq_mul]
    rfl
  simp only [project,h,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [←Finset.sum_smul]
  congr 1
  calc
    _ = ∑ j, (L * Lᴴ) k j * (-I * W x (star (u j))) := by
      simp only [Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [mul_eq_one_comm.mp hl, Matrix.one_apply]

theorem project_fixed {u : ι → V ι}
    (hu : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0) (k : ι) :
    project u (u k) = u k := by
  simp [project,hu,mul_ite,ite_smul]

variable {A M G₀ : Matrix ι ι ℝ} {G : ℕ → Matrix ι ι ℝ}
    {v₀ : Vacuum A M G₀} {v : ∀ n, Vacuum A M (G n)}
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg₀ : G₀ᵀ = G₀) (hg : ∀ n, (G n)ᵀ = G n)

include ha hm hg₀ hg in
theorem project_limit (h₀ : G₀.PosDef) (ht : Tendsto G atTop (𝓝 G₀)) (x : V ι) :
    Tendsto (fun n => project (v n).u x) atTop (𝓝 (project v₀.u x)) := by
  have hc : Continuous (fun u : ι → V ι => project u x) := by
    unfold project W dotProduct
    fun_prop
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h := compact_input ha hm hg₀ (v₀:=v₀) (v:=fun n => v (ns n)) (G:=G ∘ ns) h₀ (ht.comp hns)
  obtain ⟨j,L,_,hl,hu⟩ := unitary_limit ha hm hg₀ (fun n => hg (ns n)) h id strictMono_id
  refine ⟨j,?_⟩
  rw [←project_unitary v₀.u x hl]
  exact (hc.tendsto _).comp (tendsto_pi_nhds.mpr hu)

def test (u w : ι → V ι) : Matrix ι ι ℂ :=
  Matrix.of (fun i j => I * W (star (u i)) (w j))

lemma test_identity {u : ι → V ι}
    (hu : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0) : test u u = 1 := by
  ext i j
  rw [test, of_apply, W_swap, hu, Matrix.one_apply]
  split_ifs with h h' <;> simp_all

lemma independent {u w : ι → V ι} (h : (test u w).det ≠ 0) :
    LinearIndependent ℂ w := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he : test u w *ᵥ c = test u w *ᵥ 0 := by
    rw [mulVec_zero]
    funext j
    have d := congrArg (form (star (u j))) hc
    rw [map_sum, map_zero] at d
    simp only [map_smul, smul_eq_mul] at d
    simp only [mulVec,dotProduct,test,of_apply,Pi.zero_apply]
    rw [←mul_zero I, ←d,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc,mul_comm _ (c k)]
    rfl
  exact congrFun (mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)) he) i

include ha hm hg₀ hg in
theorem local_basis (h₀ : G₀.PosDef) (ht : Tendsto G atTop (𝓝 G₀)) :
    let b := fun n i => project (v n).u (v₀.u i)
    Tendsto b atTop (𝓝 v₀.u) ∧
    ∀ᶠ n in atTop, LinearIndependent ℂ (b n) ∧
      Submodule.span ℂ (Set.range (b n)) = Submodule.span ℂ (Set.range (v n).u) := by
  intro b
  have ht₀ := (v₀.symplectic ha hm hg₀).2
  have hb : Tendsto b atTop (𝓝 v₀.u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [project_fixed ht₀] using!
      project_limit (v₀:=v₀) (v:=v) ha hm hg₀ hg h₀ ht (v₀.u i)
  have hc : Continuous (fun w => (test v₀.u w).det) := by
    apply Continuous.matrix_det
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [test,Matrix.of_apply,W,dotProduct]
    fun_prop
  refine ⟨hb,?_⟩
  filter_upwards [((hc.tendsto _).comp hb).eventually_ne
    (by simp [test_identity ht₀] : (test v₀.u v₀.u).det ≠ 0)] with n hn
  have hbn : LinearIndependent ℂ (b n) := independent (u:=v₀.u) hn
  have hv : LinearIndependent ℂ (v n).u := independent (u:=(v n).u)
    (by simp [test_identity ((v n).symplectic ha hm (hg n)).2])
  refine ⟨hbn,Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_)
    ((finrank_span_eq_card hbn).trans (finrank_span_eq_card hv).symm)⟩
  rintro _ ⟨i,rfl⟩
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j))

end Nilpotent.AppB
