import Nilpotent.Multifield

/-! # Compactness modulo unitary mixing, Appendix B
A subsequential limit of rescaled columns lies in the limiting positive
frequency subspace. Its canonical norm rules out escape to infinity.
-/
noncomputable section
namespace Nilpotent.Channels
open Filter Topology General Matrix Complex Reflection
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M G₀ : Matrix ι ι ℝ}
    {G : ℕ → Matrix ι ι ℝ}

def Admissible (v₀ : Vacuum A M G₀) (v : ∀ n, Vacuum A M (G n)) :=
  ∀ (j : ℕ → ℕ), StrictMono j → ∀ (i : ι) (a : ℕ → ℂ) (x : V ι),
    Tendsto (fun n => a n • (v (j n)).u i) atTop (𝓝 x) → ∀ k, W (v₀.u k) x = 0

private theorem large_subsequence {q : ℕ → ℝ} (h : ∀ C, ∃ n, C < q n) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ n, 0 < q (j n)) ∧ Tendsto (q ∘ j) atTop atTop := by
  have hu (N : ℕ) : ∃ j, N ≤ j ∧ (N:ℝ) < q j := by
    obtain ⟨b,hb⟩ := ((Set.finite_Iic N).image q).bddAbove
    obtain ⟨j,hj⟩ := h (max b N)
    refine ⟨j,?_,lt_of_le_of_lt (le_max_right _ _) hj⟩
    by_contra! e
    exact (not_lt_of_ge (hb (show q j ∈ q '' Set.Iic N from ⟨j,e.le,rfl⟩)))
      (lt_of_le_of_lt (le_max_left _ _) hj)
  choose u hu hv using hu
  obtain ⟨t,ht,hut⟩ := strictMono_subseq_of_id_le hu
  have he : Tendsto (q ∘ u) atTop atTop :=
    tendsto_atTop_mono (fun n => (hv n).le) tendsto_natCast_atTop_atTop
  exact ⟨u ∘ t,hut,fun n => lt_of_le_of_lt (Nat.cast_nonneg _) (hv (t n)),he.comp ht.tendsto_atTop⟩

private theorem columns_form {u : ι → V ι}
    (hu : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0) (a b : ι → ℂ) :
    W (∑ i, a i • u i) (star (∑ i, b i • u i)) = I * innerRow a b := by
  have h (i : ι) : W (∑ j, a j • u j) (star (u i)) = a i*I := by
    rw [W_swap]
    change -form (star (u i)) (∑ j, a j • u j) = _
    have e (j : ι) : form (star (u i)) (u j) = -(if j=i then I else 0) := by
      change W _ _ = _
      rw [W_swap,hu]
    simp [map_sum,map_smul,e,mul_ite]
  change form (∑ i, a i • u i) (star (∑ i, b i • u i)) = _
  rw [star_sum,map_sum,innerRow_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_smul,map_smul,smul_eq_mul]
  change star (b i) * W _ _ = _
  rw [h,star_def];ring

private theorem isotropic_zero {u : ι → V ι}
    (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    {x : V ι} (hx : ∀ k, W (u k) x = 0) (hz : W x (star x) = 0) : x = 0 := by
  obtain ⟨c,rfl⟩ := lagrangian u hu hu' x hx
  rw [columns_form hu',innerRow_self] at hz
  have hc := ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left I_ne_zero)
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).mp hc
  exact Finset.sum_eq_zero fun i hi => by
    have e : c i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (h i hi))
    rw [e,zero_smul]

omit [DecidableEq ι] in
private theorem prod_limit {x y : ℕ → V ι} {a b : V ι}
    (ha : Tendsto x atTop (𝓝 a)) (hb : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => W (x n) (star (y n))) atTop (𝓝 (W a (star b))) := by
  have h : Continuous (fun p : V ι × V ι => W p.1 (star p.2)) := by
    simp only [W,dotProduct];fun_prop
  have e := (h.tendsto (a,b)).comp (ha.prodMk_nhds hb)
  simpa only [Function.comp_def] using e

variable {v₀ : Vacuum A M G₀} {v : ∀ n, Vacuum A M (G n)}
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg₀ : G₀ᵀ = G₀) (hg : ∀ n, (G n)ᵀ = G n)
    (h : Admissible v₀ v)
include ha hm hg₀ hg h

theorem column_bound (i : ι) : ∃ C : ℝ, ∀ n, ‖(v n).u i‖ ≤ C := by
  by_contra! e
  obtain ⟨j,hj,hp,ht⟩ := large_subsequence e
  let a (n : ℕ) := (‖(v (j n)).u i‖⁻¹ : ℝ)
  let y (n : ℕ) : V ι := (a n:ℂ) • (v (j n)).u i
  have hy (n) : y n ∈ Metric.sphere (0 : V ι) 1 := by
    unfold y; rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ a n from inv_nonneg.mpr (norm_nonneg _))]; unfold a; rw [inv_mul_cancel₀ (hp n).ne']
  obtain ⟨x,hx,t,hs,hx'⟩ := (isCompact_sphere _ _).tendsto_subseq hy
  have hz := h (j ∘ t) (hj.comp hs) i (fun n => (a (t n):ℂ)) x hx'
  have hw : W x (star x) = 0 := by
    have ha' : Tendsto (fun n => (a (t n):ℂ)) atTop (𝓝 0) := by
      simpa only [ofReal_zero,a,Pi.inv_apply,Function.comp_def] using (ht.comp hs.tendsto_atTop).inv_tendsto_atTop.ofReal
    have h0 := (ha'.mul ha').mul_const I
    rw [mul_zero,zero_mul] at h0
    refine tendsto_nhds_unique (prod_limit hx' hx') (h0.congr fun n => ?_)
    simp only [Function.comp_apply,y]; rw [star_smul,star_def,conj_ofReal,W_smul,
      ((v _).symplectic ha hm (hg _)).2,ite_eq_left rfl]
  have hu := v₀.symplectic ha hm hg₀
  have hx0 := isotropic_zero hu.1 hu.2 hz hw
  simp [hx0] at hx

theorem unitary_limit (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ (j : ℕ → ℕ) (L : Matrix ι ι ℂ), StrictMono j ∧ Lᴴ * L = 1 ∧
      ∀ i, Tendsto (fun n => (v (τ (j n))).u i) atTop (𝓝 (∑ k, L k i • v₀.u k)) := by
  choose C hC using column_bound ha hm hg₀ hg h
  have hc (i : ι) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0)
  let R := ∑ i, C i
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => hc i)
  have hb (n : ℕ) : (v (τ n)).u ∈ Metric.closedBall (0 : ι → V ι) R := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
    intro i
    exact (hC i (τ n)).trans (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i))
  obtain ⟨x,_,j,hj,he⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hx (i : ι) : Tendsto (fun n => (v (τ (j n))).u i) atTop (𝓝 (x i)) :=
    tendsto_pi_nhds.mp he i
  have hz (i : ι) : ∀ k, W (v₀.u k) (x i) = 0 := by
    apply h (τ ∘ j) (hτ.comp hj) i (fun _ => 1)
    simp only [one_smul];exact hx i
  have hu := v₀.symplectic ha hm hg₀
  choose c hc using fun i => lagrangian v₀.u hu.1 hu.2 (x i) (hz i)
  let L := Matrix.of fun k i => c i k
  refine ⟨j,L,hj,?_,fun i => by simpa only [L,Matrix.of_apply,← hc i] using hx i⟩
  have hw (i k : ι) : W (x i) (star (x k)) = if i=k then I else 0 := by
    refine tendsto_nhds_unique (prod_limit (hx i) (hx k)) (tendsto_const_nhds.congr fun n => ?_)
    exact (((v (τ (j n))).symplectic ha hm (hg _)).2 i k).symm
  ext i k
  have e := hw k i
  rw [hc k,hc i,columns_form hu.2] at e
  apply mul_left_cancel₀ I_ne_zero
  rw [Matrix.one_apply,show (Lᴴ*L) i k = innerRow (c k) (c i) by
    simp [innerRow,dotProduct,L,Matrix.mul_apply],e]
  by_cases hik : i=k
  · subst i;simp
  simp [hik,Ne.symm hik]
end Nilpotent.Channels
