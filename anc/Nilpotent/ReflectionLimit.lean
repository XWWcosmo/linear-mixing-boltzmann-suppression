import Nilpotent.FlowLimit
import Nilpotent.ColumnLimit

/-! # A change of positive-frequency frame acts on S by congruence -/
noncomputable section
namespace Nilpotent.Channels
open Filter Topology General Matrix Complex Reflection
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M G₀ : Matrix ι ι ℝ}
    {G : ℕ → Matrix ι ι ℝ}

variable (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg₀ : G₀ᵀ = G₀) (hg : ∀ n, (G n)ᵀ = G n)

theorem entry_value {S : Matrix ι ι ℂ} {v : Vacuum A M G₀}
    (hs : reflects (fun i => v.f.E ha hm hg₀ 0 (v.u i)) S) (i j : ι) :
    W (star (v.f.E ha hm hg₀ 0 (star (v.u i)))) (v.f.E ha hm hg₀ 0 (v.u j)) = S i j := by
  have hw (k : ι) : W (v.f.E ha hm hg₀ 0 (star (v.u i))) (v.f.E ha hm hg₀ 0 (v.u k)) =
      if i=k then -1 else 0 := by
    rw [v.f.E_pair ha hm hg₀,W_swap,(v.symplectic ha hm hg₀).2]
    by_cases e : i=k
    · subst i;simp
    simp [e,Ne.symm e]
  rw [paired hs]
  simp [pair_star,hw,apply_ite (starRingEnd ℂ),mul_ite]

omit [DecidableEq ι] in
private theorem W_sum (a b : ι → ℂ) (x y : ι → V ι) :
    W (∑ k, a k • x k) (∑ l, b l • y l) =
      ∑ l, (∑ k, a k * W (x k) (y l)) * b l := by
  change form (∑ k, a k • x k) (∑ l, b l • y l) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul,smul_eq_mul,mul_comm]
  congr 1
  change W _ _ = _
  rw [W_swap]
  change -form (y l) (∑ k, a k • x k) = _
  rw [map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,W_swap (x k) (y l),mul_neg]
  rfl

theorem frame_value {S : Matrix ι ι ℂ} {v : Vacuum A M G₀}
    (hs : reflects (fun i => v.f.E ha hm hg₀ 0 (v.u i)) S)
    (L : Matrix ι ι ℂ) (i j : ι) :
    W (star (v.f.E ha hm hg₀ 0 (star (∑ k, L k i • v.u k))))
      (v.f.E ha hm hg₀ 0 (∑ k, L k j • v.u k)) = (Lᵀ * S * L) i j := by
  simp only [star_sum,star_smul,map_sum,map_smul,star_star]
  rw [W_sum (fun k => L k i) (fun k => L k j) (fun k => star (v.f.E ha hm hg₀ 0 (star (v.u k))))
    (fun k => v.f.E ha hm hg₀ 0 (v.u k))]
  simp only [entry_value ha hm hg₀ hs,Matrix.mul_apply,Matrix.transpose_apply]

omit [DecidableEq ι] in
private theorem axis_limit {f : ∀ n, Flow A M (G n)} {f₀ : Flow A M G₀}
    (ht : Tendsto G atTop (𝓝 G₀)) {x : ℕ → V ι} {a : V ι} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => (f n).E ha hm (hg n) 0 (x n)) atTop (𝓝 (f₀.E ha hm hg₀ 0 a)) := by
  simp only [Flow.E_apply]
  exact (flow_limit f f₀ ht hx (shift 0)).const_smul phase

theorem reflection_limit {v : ∀ n, Vacuum A M (G n)} {v₀ : Vacuum A M G₀}
    (ht : Tendsto G atTop (𝓝 G₀)) {S : ℕ → Matrix ι ι ℂ} {S₀ L : Matrix ι ι ℂ}
    (hs : ∀ n, reflects (fun i => (v n).f.E ha hm (hg n) 0 ((v n).u i)) (S n))
    (hs₀ : reflects (fun i => v₀.f.E ha hm hg₀ 0 (v₀.u i)) S₀)
    (hu : ∀ i, Tendsto (fun n => (v n).u i) atTop (𝓝 (∑ k, L k i • v₀.u k))) :
    Tendsto S atTop (𝓝 (Lᵀ * S₀ * L)) := by
  have hc : Continuous (fun p : V ι × V ι => W (star p.1) p.2) := by
    simp only [W,dotProduct];fun_prop
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have a := axis_limit ha hm hg₀ hg (f:=fun n => (v n).f) (f₀:=v₀.f) ht (hu i).star
  have b := axis_limit ha hm hg₀ hg (f:=fun n => (v n).f) (f₀:=v₀.f) ht (hu j)
  have e := (hc.tendsto _).comp (a.prodMk_nhds b)
  simpa only [Function.comp_def,frame_value ha hm hg₀ hs₀ L,entry_value ha hm _ (hs _)] using e
end Nilpotent.Channels
