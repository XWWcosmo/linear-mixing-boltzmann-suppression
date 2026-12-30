import Nilpotent.Selected
import Nilpotent.AxisExpand
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
variable {u : ι → V ι} {S : Matrix ι ι ℂ}

theorem propagate (h : reflects (fun i => f.E ha hm hg 0 (u i)) S) (s : ℝ) :
    reflects (fun i => f.E ha hm hg s (u i)) S := by
  intro j
  apply sub_eq_zero.mp
  apply W_nondegenerate
  intro z
  obtain ⟨x,rfl⟩ := (f.E ha hm hg s).surjective z
  rw [W_swap,← show ⇑(form (f.E ha hm hg s x)) = W (f.E ha hm hg s x) from rfl,
    map_sub,neg_eq_zero,sub_eq_zero]
  change W _ _ = W _ _
  rw [combine,f.E_pair ha hm hg,← f.E_pair ha hm hg 0,paired h]
  simp_rw [f.E_star ha hm hg]

lemma qE (x : V ι) {y : ℝ} (hy : 0 < y) :
    f.q x (y*I) = (-I * ↑(Real.exp (Real.log y/2))) • (f.E ha hm hg (-Real.log y) x).1 := by
  rw [Flow.q,Flow.τ_imag hy,Flow.E_apply,Prod.smul_fst,← mul_smul,
    ← exp_neg_pi_div_two_mul_I,ofReal_exp,phase,← exp_add,← exp_add]
  congr 2
  simp [shift];ring

theorem q_reflection (h : reflects (fun i => f.E ha hm hg 0 (u i)) S) (i : ι)
    (y : ℝ) (hy : 0 < y) : f.q (u i) (y*I) = ∑ j, S j i • star (f.q (u j) (y*I)) := by
  have a := propagate f ha hm hg h (-Real.log y) i
  dsimp only at a
  simp only [qE f ha hm hg _ hy]
  rw [a,Prod.fst_neg,Prod.fst_sum,smul_neg,Finset.smul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Prod.smul_fst,star_smul,star_def,map_mul,map_neg,conj_I,neg_neg,conj_ofReal,
    ← mul_smul,← neg_smul]
  rw [neg_mul,neg_mul,neg_neg,mul_comm (S j i)]
  rfl

variable [DecidableEq ι] {d ν : ι → ℝ} {L U : Matrix ι ι ℂ}
variable (hd : ∀ i, 0 < d i) (hl : Lᴴ * L = 1)
    (hG : L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L)
    (hA : L * A.map ofReal = U * L)
    (hu : Normal.block d ν U)
include hd hl hG hA hu in
theorem on_axis {i : ι} {x : V ι} (hi : BD f d ν L U i x) :
    Tendsto (fun y : ℝ => Real.exp (d i*y) • (L *ᵥ f.q x (y*I)) -
      Pi.single i (leading d ν i y)) atTop (𝓝 0) :=
  axis_expand (Normal.relative (estimate f hd hl hG hA hu (x:=x)) hi (support d i))
