import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Appendix A.1, finite-channel maximisation

This is a purely mathematical implication from the moment and selection identities.
The proof uses a polynomial certificate that also works when a weight vanishes.
It never divides by the canonical weight, by a probe coefficient or by the overlap.
-/
namespace Nilpotent.Overlap
open scoped ComplexConjugate
open Complex (I)

def D (h L : ℝ) : ℝ := L * (1 - h^4)
def E (h L : ℝ) : ℝ := h^2 * (L - 1)^2

/-- Multiplier for the selection equation, scaled by the common denominator. -/
def T (h L : ℝ) : ℂ :=
  Complex.ofReal (L - h^2 * (L^2 - L + 1)) + I * Complex.ofReal (h * L * (1 - h^2))

def F (h L x : ℝ) : ℂ := Complex.ofReal (D h L) - T h L * (1 - I * h * x)

/-- The affine majorant, scaled by the square of the common denominator. -/
def Q (h L x : ℝ) : ℝ :=
  E h L * D h L + E h L * (L - h^2 * (L^2 + L + 1)) * (x - 1)

def gap (h L x : ℝ) : ℝ :=
  h^2 * (1 + h^2) * (1 - h^2 * L) * (L - h^2) * (L - x) * (L*x - 1)

theorem certificate (h L x : ℝ) :
    (1 - h^2 * x) * Q h L x - ‖F h L x‖^2 = gap h L x := by
  simp only [D, E, F, T, Q, gap, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring

theorem edge (h L : ℝ) :
    Q h L L = h^2 * (L - 1)^2 * (1 - h^2 * L) * (L^2 + h^2) := by
  unfold Q E D
  ring

variable {h L x : ℝ}

theorem D_pos (hh : 0 < h) (hh1 : h < 1) (hL : 1 ≤ L) : 0 < D h L :=
  mul_pos (by linarith) (sub_pos.mpr (pow_lt_one₀ hh.le hh1 (by decide)))

private theorem facts (hh : 0 < h) (hh1 : h < 1) (hL : 1 ≤ L) (hw : h^2 * L ≤ 1)
    (lo : 1 / L ≤ x) (hi : x ≤ L) :
    0 ≤ 1 - h^2 * x ∧ 0 ≤ gap h L x ∧ 0 ≤ Q h L x := by
  have hLp : 0 < L := by linarith
  have hx := (div_le_iff₀ hLp).mp lo
  have hx' : 0 ≤ L * x - 1 := by linarith
  have h1 : 0 ≤ 1 - h^2 * L := by linarith
  have h2 : 0 < L - h^2 := sub_pos.mpr ((pow_lt_one₀ hh.le hh1 (by decide)).trans_le hL)
  have h3 : 0 ≤ L - x := by linarith
  have h4 : 0 ≤ 1 - h^2 * x :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hi (sq_nonneg h)).trans hw)
  have hg : 0 ≤ gap h L x := by unfold gap; positivity
  refine ⟨h4, hg, ?_⟩
  rcases hi.eq_or_lt with rfl | hlt
  · rw [edge]
    positivity
  have hp : 0 < 1 - h^2 * x :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hlt (by positivity : 0 < h^2)).trans_le hw)
  exact nonneg_of_mul_nonneg_right (by linarith [certificate h L x, sq_nonneg ‖F h L x‖]) hp

/-- Slack in the channel-wise quadratic estimate. -/
noncomputable def slack (h L x : ℝ) (z n a : ℂ) : ℝ :=
  Q h L x * ‖n‖^2 + (1 - h^2 * x) * ‖a‖^2 * ‖z‖^2 -
    2 * (F h L x * (n * conj a) * conj z).re

theorem squares (h L x : ℝ) (z n a : ℂ) :
    (1 - h^2 * x) * slack h L x z n a =
      ‖F h L x * n - Complex.ofReal (1 - h^2 * x) * (a * z)‖^2 + gap h L x * ‖n‖^2 := by
  rw [← certificate]
  unfold slack
  rw [Complex.sq_norm (_ - _), Complex.normSq_sub, ← Complex.sq_norm,
    ← Complex.sq_norm, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  rw [map_mul, Complex.conj_ofReal, map_mul,
    show F h L x * n * (Complex.ofReal (1 - h^2 * x) * (conj a * conj z)) =
      Complex.ofReal (1 - h^2 * x) * (F h L x * (n * conj a) * conj z) by ring,
    Complex.mul_re (Complex.ofReal _), Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem slack_nonneg (hh : 0 < h) (hh1 : h < 1) (hL : 1 ≤ L) (hw : h^2 * L ≤ 1)
    (lo : 1 / L ≤ x) (hi : x ≤ L) (z n a : ℂ) : 0 ≤ slack h L x z n a := by
  obtain ⟨hwx, hg, hq⟩ := facts hh hh1 hL hw lo hi
  rcases hwx.eq_or_lt with he | hp
  · have hf : F h L x = 0 := by
      apply norm_eq_zero.mp
      nlinarith [certificate h L x, norm_nonneg (F h L x)]
    simp [slack, hf, ← he, mul_nonneg hq (sq_nonneg ‖n‖)]
  · apply nonneg_of_mul_nonneg_right _ hp
    rw [squares]
    positivity

variable {ι : Type*} [Fintype ι]
variable (xv : ι → ℝ) (n α : ι → ℂ)

private theorem total
    (hn : ∑ a, ‖n a‖^2 = 1) (hm : ∑ a, xv a * ‖n a‖^2 = 1)
    (ha : ∑ a, (1 - h^2 * xv a) * ‖α a‖^2 = 1)
    (hs : ∑ a, (1 - I * (h : ℂ) * xv a) * (n a * conj (α a)) = 0) (L : ℝ) :
    let z := (D h L : ℂ) * ∑ a, n a * conj (α a)
    ∑ a, slack h L (xv a) z (n a) (α a) =
      E h L * D h L - (D h L)^2 * ‖∑ a, n a * conj (α a)‖^2 := by
  intro z
  have hF : ∑ a, F h L (xv a) * (n a * conj (α a)) = z := by
    simp only [F, sub_mul (Complex.ofReal (D h L)), mul_assoc (T h L), Finset.sum_sub_distrib,
      ← Finset.mul_sum, hs, mul_zero, sub_zero, z]
  have hQ : ∑ a, Q h L (xv a) * ‖n a‖^2 = E h L * D h L := by
    simp only [Q, add_mul, mul_assoc (E h L * _), sub_mul, one_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hn, hm, sub_self, mul_zero, add_zero, mul_one]
  rw [show (D h L)^2 * ‖∑ a, n a * conj (α a)‖^2 = ‖z‖^2 by
    simp [z, Complex.norm_real, mul_pow]]
  simp only [slack, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hQ, ← Finset.sum_mul, ha, ← Finset.mul_sum, ← Complex.re_sum,
    hF, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

variable (hh : 0 < h) (hh1 : h < 1) (hL : 1 ≤ L) (hw : h^2 * L ≤ 1)
  (lo : ∀ a, 1 / L ≤ xv a) (hi : ∀ a, xv a ≤ L)
  (hn : ∑ a, ‖n a‖^2 = 1) (hm : ∑ a, xv a * ‖n a‖^2 = 1)
  (ha : ∑ a, (1 - h^2 * xv a) * ‖α a‖^2 = 1)
  (hs : ∑ a, (1 - I * (h : ℂ) * xv a) * (n a * conj (α a)) = 0)
include hh hh1 hL hw lo hi hn hm ha hs

/-- Sharp overlap estimate including both the degenerate spectrum `L = 1` and
the threshold `h^2 * L = 1`. -/
theorem sharp :
    ‖∑ a, n a * conj (α a)‖^2 ≤ h^2 * (L - 1)^2 / (L * (1 - h^4)) := by
  have hp := D_pos hh hh1 hL
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ hp
  have ht := total xv n α hn hm ha hs L
  dsimp only at ht
  have hb := (Finset.sum_nonneg (s := Finset.univ) (fun a _ =>
    slack_nonneg hh hh1 hL hw (lo a) (hi a)
      ((D h L : ℂ) * ∑ b, n b * conj (α b)) (n a) (α a)))
  rw [ht] at hb
  change _ ≤ E h L * D h L
  linarith

/-- At equality the scaled complex channel amplitudes must align. In the strict
regime every channel carrying clock power must be an endpoint. -/
theorem necessary
    (he : ‖∑ a, n a * conj (α a)‖^2 = h^2 * (L - 1)^2 / (L * (1 - h^4))) (a : ι) :
    F h L (xv a) * n a = Complex.ofReal (1 - h^2 * xv a) *
      (α a * ((D h L : ℂ) * ∑ b, n b * conj (α b))) ∧
    (h^2 * L < 1 → n a ≠ 0 → xv a = 1 / L ∨ xv a = L) := by
  have hp := D_pos hh hh1 hL
  let z := (D h L : ℂ) * ∑ b, n b * conj (α b)
  have ht := total xv n α hn hm ha hs L
  change ∑ a, slack h L (xv a) z (n a) (α a) = _ at ht
  have hz : ∑ a, slack h L (xv a) z (n a) (α a) = 0 := by
    rw [ht, he]
    change E h L * D h L - D h L ^ 2 * (E h L / D h L) = 0
    field_simp
    ring
  have hs0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    slack_nonneg hh hh1 hL hw (lo b) (hi b) z (n b) (α b))).mp hz a (Finset.mem_univ a)
  have hsq := squares h L (xv a) z (n a) (α a)
  rw [hs0, mul_zero] at hsq
  have hg := (facts hh hh1 hL hw (lo a) (hi a)).2.1
  obtain ⟨hzero, hprod⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (mul_nonneg hg (sq_nonneg ‖n a‖))).mp hsq.symm
  refine ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)), ?_⟩
  intro hlt hn0
  by_contra! hn'
  have hLp : 0 < L := by linarith
  have hx := (div_lt_iff₀ hLp).mp ((lo a).lt_of_ne (Ne.symm hn'.1))
  have hx' : 0 < L * xv a - 1 := by linarith
  have h1 : 0 < 1 - h^2 * L := by linarith
  have h2 : 0 < L - h^2 := sub_pos.mpr ((pow_lt_one₀ hh.le hh1 (by decide)).trans_le hL)
  have h3 : 0 < L - xv a := sub_pos.mpr ((hi a).lt_of_ne hn'.2)
  have h4 := norm_pos_iff.mpr hn0
  exact (show 0 < gap h L (xv a) * ‖n a‖^2 by unfold gap; positivity).ne' hprod

end Nilpotent.Overlap
