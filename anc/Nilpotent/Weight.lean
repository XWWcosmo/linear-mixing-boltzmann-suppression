import Nilpotent.Gamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

noncomputable section
namespace Nilpotent.Vertical
open Filter Real Finset
open scoped Topology ComplexConjugate

lemma wpos (x : ℝ) : 0 < weight x := positive (by norm_num) _

lemma contW : Continuous weight := by
  unfold weight W
  refine Continuous.pow (Continuous.norm ?_) 2
  rw [continuous_iff_continuousAt]
  intro x
  apply (Complex.hasDerivAt_Gamma_of_re_pos (s := z (3/4) (x/2))
    (by norm_num [z])).continuousAt.comp (f := fun u => z (3/4) (u/2))
  unfold z
  fun_prop

lemma evenW (a t : ℝ) : W a (-t) = W a t := by
  unfold W
  rw [show z a (-t) = conj (z a t) by simp [z], Complex.Gamma_conj, Complex.norm_conj]

lemma half (t : ℝ) : W (1/2) t = π / cosh (π*t) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (z (1/2) t)
  have e : 1 - z (1/2) t = conj (z (1/2) t) := by simp [z,map_ofNat]; ring
  have u : (π:ℂ) * z (1/2) t = π/2 - ↑(-(π*t)) * Complex.I := by
    unfold z; push_cast; ring
  rw [e, Complex.Gamma_conj, Complex.mul_conj, u, Complex.sin_pi_div_two_sub,
    Complex.cos_mul_I, ← Complex.ofReal_cosh, cosh_neg] at h
  unfold W
  rw [Complex.sq_norm]
  exact Complex.ofReal_injective (by rw [Complex.ofReal_div]; exact h)

def P (a x y : ℝ) (n : ℕ) :=
  ∏ j ∈ range (n+1), ((a+j)^2+x^2)/((a+j)^2+y^2)

lemma P_limit {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    Tendsto (P a x y) atTop (𝓝 (W a y / W a x)) := by
  have l := Complex.GammaSeq_tendsto_Gamma
  refine (((l (z a y)).norm.pow 2).div ((l (z a x)).norm.pow 2)
    (positive ha x).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have N (v : ℝ) : ‖Complex.GammaSeq (z a v) n‖^2 =
      ((n:ℝ)^a * ‖(n.factorial:ℂ)‖)^2 / ∏ j ∈ range (n+1), ((a+j)^2+v^2) := by
    rw [Complex.GammaSeq, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn,
        show (z a v).re = a by simp [z], norm_prod, div_pow, ← prod_pow]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [show z a v + j = z (a+j) v by simp [z]; ring, norm2]
  have f : 0 < ‖(n.factorial:ℂ)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simp only [Pi.div_apply, N, P, prod_div_distrib]
  rw [div_div_div_comm, div_self (by positivity), one_div, inv_div]

lemma compare {a b x y : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : x^2 ≤ y^2) :
    W a y / W a x ≤ W b y / W b x ∧ W b y / W b x ≤ 1 := by
  have hb := ha.trans_le hab
  constructor
  · refine le_of_tendsto_of_tendsto' (P_limit ha x y) (P_limit hb x y) fun n => ?_
    unfold P
    apply Finset.prod_le_prod₀ (fun j _ => by positivity)
    intro j _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have m := pow_le_pow_left₀ (by positivity : 0 ≤ a+j) (add_le_add_left hab (j:ℝ)) 2
    nlinarith [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr h)]
  · apply le_of_tendsto' (P_limit hb x y)
    intro n
    unfold P
    apply Finset.prod_le_one₀ (fun j _ => by positivity)
    intro j _
    exact div_le_one_of_le₀ (by linarith) (by positivity)

lemma growth_aux {x y : ℝ} (h : x ≤ y) (hx : 0 ≤ x) :
    weight x ≤ weight y * exp (π*(y-x)/2) := by
  have e := (compare (a:=1/2) (b:=3/4) (x:=x/2) (y:=y/2) (by norm_num)
    (by norm_num) (by nlinarith)).1
  rw [half, half, div_div_div_comm, div_self pi_pos.ne', one_div, inv_div] at e
  have v : cosh (π*(y/2)) ≤ cosh (π*(x/2)) * exp (π*(y-x)/2) := by
    rw [cosh_eq, cosh_eq, div_mul_eq_mul_div, add_mul, ← exp_add, ← exp_add,
      show π*(x/2)+π*(y-x)/2 = π*(y/2) by ring]
    gcongr
    nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr h)]
  have u := (div_le_div_iff₀ (cosh_pos _) (wpos x)).mp e
  change _ * weight x ≤ weight y * _ at u
  apply le_of_mul_le_mul_left _ (cosh_pos (π*(x/2)))
  exact u.trans (by rw [mul_left_comm]; gcongr; exact wpos y |>.le)

lemma growth {x y : ℝ} (h : x ≤ y) : weight x ≤ weight y * exp (π*(y-x)/2) := by
  by_cases w : x^2 ≤ y^2
  · have hy : |x| ≤ |y| := by rw [← sq_le_sq]; exact w
    have e (t : ℝ) : weight |t| = weight t := by
      rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg ht]
      rw [abs_of_nonpos ht, weight, neg_div, evenW]; rfl
    have k := growth_aux hy (abs_nonneg _)
    rw [e,e] at k
    refine k.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (wpos y).le)
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
    gcongr
  · have u := (compare (a:=3/4) (b:=3/4) (x:=y/2) (y:=x/2)
      (by norm_num) le_rfl (by nlinarith)).2
    apply ((div_le_one (wpos y)).mp u).trans
    exact le_mul_of_one_le_right (wpos y).le (one_le_exp_iff.mpr (by have := sub_nonneg.mpr h; positivity))

end Nilpotent.Vertical
