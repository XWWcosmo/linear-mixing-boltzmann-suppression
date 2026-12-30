import Nilpotent.Highest
import Nilpotent.Multifield

noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι]
variable {A M G₀ : Matrix ι ι ℝ} {G : ℕ → Matrix ι ι ℝ}

def pot (M G : Matrix ι ι ℝ) (t : ℝ) (q : ι → ℂ) :=
  (star q ⬝ᵥ (G.map ofReal *ᵥ q - (t:ℂ)^2 • (M.map ofReal *ᵥ q + (1/4:ℂ) • q))).re

theorem positive (h : G₀.PosDef) {q : ι → ℂ} (hq : q ≠ 0) : 0 < pot M G₀ 0 q := by
  have p : (star q ⬝ᵥ (G₀.map ofReal *ᵥ q)).re =
      (fun i => (q i).re) ⬝ᵥ G₀ *ᵥ (fun i => (q i).re) +
      (fun i => (q i).im) ⬝ᵥ G₀ *ᵥ (fun i => (q i).im) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_apply, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add,
      Finset.sum_add_distrib]
  simp only [pot,ofReal_zero,zero_pow (by decide : 2 ≠ 0),zero_smul,sub_zero,p]
  rcases eq_or_ne (fun i => (q i).re) 0 with e|e
  · have hn : (fun i => (q i).im) ≠ 0 := by
      intro f; apply hq
      funext i; apply Complex.ext
      · exact congrFun e i
      · exact congrFun f i
    simpa [e] using h.dotProduct_mulVec_pos hn
  · have a := h.dotProduct_mulVec_pos e
    have b := h.posSemidef.dotProduct_mulVec_nonneg (fun i => (q i).im)
    simpa using add_pos_of_pos_of_nonneg a b

set_option maxHeartbeats 900000 in
theorem uniform (M : Matrix ι ι ℝ) (h : G₀.PosDef) (ht : Tendsto G atTop (𝓝 G₀)) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ n in atTop, ∀ y ≥ Y, ∀ q,
      0 ≤ (star q ⬝ᵥ ((G n).map ofReal *ᵥ q - ((y:ℂ)⁻¹)^2 •
        (M.map ofReal *ᵥ q + (1/4:ℂ) • q))).re := by
  let K := Metric.sphere (0 : ι → ℂ) 1
  have hK : IsCompact K := isCompact_sphere _ _
  have u : ∀ᶠ x : Matrix ι ι ℝ × ℝ in 𝓝 (G₀,0), ∀ q ∈ K, 0 < pot M x.1 x.2 q := by
    refine hK.eventually_forall_of_forall_eventually (x₀:=(G₀,(0:ℝ))) (P:=fun (x : Matrix ι ι ℝ × ℝ) q => 0 < pot M x.1 x.2 q) ?_
    intro q hq
    have a : q ≠ 0 := by intro e; simp [e,K] at hq
    have c : Continuous (fun x : (Matrix ι ι ℝ × ℝ) × (ι → ℂ) => pot M x.1.1 x.1.2 x.2) := by
      simp only [pot,dotProduct,mulVec,map_apply,Pi.star_apply,Pi.sub_apply,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul]; fun_prop
    exact (c.tendsto _).eventually (lt_mem_nhds (positive h a))
  have lim : Tendsto (fun x : ℕ × ℝ => (G x.1,x.2⁻¹)) (atTop ×ˢ atTop) (𝓝 (G₀,0)) :=
    (ht.comp tendsto_fst).prodMk_nhds (tendsto_inv_atTop_zero.comp tendsto_snd)
  obtain ⟨_,h₁,_,h₂,hu⟩ := eventually_prod_iff.mp (lim.eventually u)
  obtain ⟨Y,hy⟩ := eventually_atTop.1 (h₂.and (eventually_gt_atTop 0))
  refine ⟨Y,(hy Y le_rfl).2,?_⟩
  filter_upwards [h₁] with n hn
  intro y hy' q
  by_cases hq : q = 0
  · simp [hq]
  have ht' := hu hn (hy y hy').1 (‖q‖⁻¹ • q) (by
    simp [K,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)])
  have hscale (a : ℝ) : pot M (G n) y⁻¹ (a • q) = a * (a * pot M (G n) y⁻¹ q) := by
    simp only [pot,← Complex.coe_smul,star_smul,star_def,conj_ofReal,mulVec_smul,
      smul_dotProduct,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul]
    simp;ring
  change 0 < pot M (G n) y⁻¹ (‖q‖⁻¹ • q) at ht'
  rw [hscale,← mul_assoc] at ht'
  have p := pos_of_mul_pos_right ht' (by positivity)
  simpa only [pot,ofReal_inv] using p.le
