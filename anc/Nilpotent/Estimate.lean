import Nilpotent.Strip
noncomputable section
namespace Nilpotent.Incoming
open Frobenius Complex

def cost (m ρ : ℝ) :=
  3*|ρ| + |m| + (2+|ρ|/2)*(1+|ρ|/2)
def margin (ρ H : ℝ) := H + |ρ| * Real.pi
def control (m ρ H : ℝ) := Real.exp (margin ρ H) ^ 2 * cost m ρ

lemma cost_nn (m ρ : ℝ) : 0 ≤ cost m ρ := by unfold cost; positivity
lemma ctrl_nn (m ρ H : ℝ) : 0 ≤ control m ρ H := mul_nonneg (sq_nonneg _) (cost_nn _ _)

lemma K_bound (m ρ : ℝ) (X : V) (i : J) {u : ℝ}
    (hu : ∀ p, ‖w p X‖ ≤ u) : ‖K m ρ X i‖ ≤ cost m ρ * u := by
  have u0 := (norm_nonneg _).trans (hu 0)
  have n : ‖X 1‖ ≤ u := by
    have e : w 1 X - w 0 X = 2*I * X 1 := by norm_num [w,b,s]; ring
    have r := norm_sub_le (w 1 X) (w 0 X)
    rw [e,norm_mul,norm_mul,norm_I,mul_one,norm_ofNat] at r
    linarith [hu 0,hu 1]
  have r : ‖a ρ i‖ = |ρ|/2 := by simp [a,bn]
  have f : ‖-3*(ρ:ℂ)+ b i*m‖ ≤ 3*|ρ| + |m| := by
    apply (norm_add_le _ _).trans
    simp [bn]
  have g : ‖2+a ρ i‖ ≤ 2+|ρ|/2 := (norm_add_le _ _).trans_eq (by rw [norm_ofNat,r])
  have k : ‖1+a ρ i‖ ≤ 1+|ρ|/2 := (norm_add_le _ _).trans_eq (by rw [norm_one,r])
  unfold K cost
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,add_mul]
  gcongr
  exact hu _

lemma phase_bounds {ρ h H : ℝ} {z : ℂ} (hz : z ≠ 0) (he : |z.im-h| ≤ H) (j i : J) :
    |(Ψ ρ h (τ z) j i).re - 2*(τ z).re| ≤ margin ρ H := by
  have t : |(τ z).im| ≤ 2*Real.pi := by
    simp [τ,log_im]
    have u := abs_arg_le_pi (-(I*z))
    rw [abs_le] at u ⊢
    constructor <;> linarith [Real.pi_pos]
  have eq : (Ψ ρ h (τ z) j i).re - 2*(τ z).re =
      s j * (z.im-h) - (s i * ρ /2) * (τ z).im := by
    unfold Ψ phase a b
    rw [Zτ hz]
    simp; ring
  have hs (p : J) : |s p| = 1 := by fin_cases p <;> norm_num [s]
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,hs,one_mul,abs_mul,abs_div,abs_mul,hs,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add he ((mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ |ρ|/2)).trans_eq (by ring))

lemma B_bound (ρ h : ℝ) (X : ℂ → V) {z : ℂ} (hz : z ≠ 0) {H : ℝ} (he : |z.im-h| ≤ H)
    (j i : J) : ‖B ρ (τ z) (X (τ z)) j i‖ ≤
      Real.exp (margin ρ H - 2*(τ z).re) * ‖G ρ h X z‖ := by
  have e : G ρ h X z j i = exp (Ψ ρ h (τ z) j i) * B ρ (τ z) (X (τ z)) j i := by
    rw [G,rescale,F,Ψ,exp_add,mul_assoc]
  have u := (norm_le_pi_norm (G ρ h X z j) i).trans (norm_le_pi_norm _ j)
  rw [e,norm_mul,norm_exp] at u
  have b := (abs_le.mp (phase_bounds (ρ:=ρ) hz he j i)).1
  apply le_trans _ (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))

lemma w_bound (ρ h : ℝ) (X : ℂ → V) {z : ℂ} (hz : z ≠ 0) {H : ℝ} (he : |z.im-h| ≤ H)
    (i : J) : ‖w i (X (τ z))‖ ≤
      Real.exp (margin ρ H - 2*(τ z).re) * ‖G ρ h X z‖ / ‖z‖ := by
  have u := (norm_add_le _ _).trans (add_le_add (B_bound ρ h X hz he 0 i) (B_bound ρ h X hz he 1 i))
  rw [show B ρ (τ z) (X (τ z)) 0 i+B ρ (τ z) (X (τ z)) 1 i =
    2*z*w i (X (τ z)) by unfold B; rw [Zτ hz]; norm_num [b,s]; ring,
    norm_mul,norm_mul,norm_ofNat] at u
  rw [le_div_iff₀ (norm_pos_iff.mpr hz)]
  linarith

theorem derivative_bound (m ρ h : ℝ) (X : ℂ → V) {z : ℂ} (hz : z ≠ 0) {H : ℝ}
    (he : |z.im-h| ≤ H) :
    ‖Gd m ρ h X z‖ ≤ control m ρ H / ‖z‖^2 * ‖G ρ h X z‖ := by
  have hn := ctrl_nn m ρ H
  have hc := cost_nn m ρ
  have hp := norm_pos_iff.mpr hz
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have k := K_bound m ρ (X (τ z)) i (w_bound ρ h X hz he)
  have u : Real.exp (Ψ ρ h (τ z) j i).re ≤ Real.exp (margin ρ H + 2*(τ z).re) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (phase_bounds (ρ:=ρ) hz he j i)).2])
  rw [Gd,norm_mul,norm_mul,norm_mul,norm_exp,bn,mul_one,norm_neg,norm_inv]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul u k (norm_nonneg _) (by positivity))
    (by positivity))
  rw [Real.exp_add,Real.exp_sub,control]
  field_simp
  ring_nf
  exact le_rfl
end Nilpotent.Incoming
