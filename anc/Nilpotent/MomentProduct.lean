import Nilpotent.LegendreODE
import Nilpotent.Concentration
import Nilpotent.Signals

/-!
The exact Gamma factor from the auxiliary Legendre equation. Finite products
come from integration by parts, their endpoint normalization from concentration,
and their limits from the Euler product and reflection identity.
-/
noncomputable section
namespace Nilpotent.Legendre
open Real Filter Finset Vertical
open scoped Topology ComplexConjugate

variable (μ ρ : ℝ)

private def s : ℂ := Complex.I*ρ/2
private def drift (j : ℕ) : ℝ :=
  ((1+(j:ℝ))^2+(ρ/2)^2)^2 /
    (((1+j)^2+0^2)*((1+j)^2+ρ^2))

private def block (b : ℝ) (j : ℕ) : ℝ :=
  ((3/4+(j:ℝ))^2+((b+μ)/2)^2) * ((3/4+j)^2+((b-μ)/2)^2)

private def fac (n : ℕ) :=
  (∏ j ∈ range n, drift ρ j) * (∏ j ∈ range (n+1), block μ ρ j / block μ 0 j)

private theorem Gamma_one {a : ℝ} (ha : 0 < a) :
    W 1 a = π*a/sinh (π*a) := by
  have h : (a:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') Complex.I_ne_zero
  apply Complex.ofReal_injective
  rw [W,z,Complex.sq_norm, ← Complex.mul_conj, ← Complex.Gamma_conj, Complex.ofReal_one,
    show conj (1+(a:ℂ)*Complex.I) = 1-a*Complex.I by simp [sub_eq_add_neg],
    add_comm 1, Complex.Gamma_add_one _ h, mul_assoc, Complex.Gamma_mul_Gamma_one_sub,
    ← mul_assoc, Complex.sin_mul_I, Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_mul]
  have hn := Complex.I_ne_zero
  have hs := Complex.ofReal_ne_zero.mpr (sinh_pos_iff.mpr (mul_pos pi_pos ha)).ne'
  rw [Complex.ofReal_sinh, Complex.ofReal_mul] at hs
  field_simp

private theorem drift_limit (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ => ∏ j ∈ range n, drift ρ j) atTop
      (𝓝 (1 / (cosh (π*(ρ/2)) * W 1 (ρ/2)))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hp := (P_limit (a:=1) one_pos (ρ/2) 0).mul (P_limit (a:=1) one_pos (ρ/2) ρ)
  have hw : W 1 0 = 1 := by simp [W,z]
  have he : W 1 0 / W 1 (ρ/2) * (W 1 ρ / W 1 (ρ/2)) =
      1 / (cosh (π*(ρ/2)) * W 1 (ρ/2)) := by
    rw [hw, Gamma_one hρ, Gamma_one (half_pos hρ), show π*ρ = 2*(π*(ρ/2)) by ring,
      Real.sinh_two_mul]
    have ht := Real.sinh_pos_iff.mpr (mul_pos pi_pos (half_pos hρ))
    have hc := Real.cosh_pos (π*(ρ/2))
    field_simp
  rw [he] at hp
  apply hp.congr
  intro n
  unfold P
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [drift, div_mul_div_comm]; ring

private theorem block_limit :
    Tendsto (fun n : ℕ => ∏ j ∈ range (n+1), block μ ρ j / block μ 0 j)
      atTop (𝓝 (Signals.R μ ρ)) := by
  have hp := (P_limit (a:=3/4) (by norm_num) ((ρ+μ)/2) (μ/2)).mul
    (P_limit (a:=3/4) (by norm_num) ((ρ-μ)/2) (μ/2))
  rw [div_mul_div_comm, ← sq] at hp
  apply hp.congr
  intro n
  unfold P
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_mul_div_comm, block, block, zero_add, zero_sub, neg_div, neg_sq]

private theorem fac_limit (hρ : 0 < ρ) :
    Tendsto (fac μ ρ) atTop
      (𝓝 (1 / (cosh (π*(ρ/2)) * W 1 (ρ/2)) * Signals.R μ ρ)) :=
  (drift_limit ρ hρ).mul (block_limit μ ρ)

private def num (b : ℝ) (j : ℕ) : ℝ :=
  ((1+(j:ℝ))^2+((b+ρ)/2)^2) * ((1+j)^2+((b-ρ)/2)^2)

private theorem drift_eq (j : ℕ) : drift ρ j = num ρ 0 j / num ρ ρ j := by
  unfold drift num
  rw [zero_add, zero_sub, neg_div, neg_sq, sub_self, zero_div, show (ρ+ρ)/2 = ρ by ring]
  ring

private theorem num_eq (b : ℝ) (n : ℕ) :
    ‖4 * (s b + 1 + n)^2 + (ρ:ℂ)^2‖^2 = 16 * num ρ b n := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [num,s,sq]
  ring

private theorem block_eq (b : ℝ) (n : ℕ) :
    ‖((μ^2+1/4:ℝ):ℂ) + (2*(s b + n)+1)*(2*(s b + n)+2)‖^2 =
      16 * block μ b n := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [block,s,sq]
  ring

private def massL (f : Sol (μ^2+1/4) ρ) (b : ℝ) (n : ℕ) :=
  ‖L f.w (s b + 1 + n)‖^2

variable {μ ρ}
private theorem moment_rec (f : Sol (μ^2+1/4) ρ) (hρ : 0 < ρ) (b : ℝ) (n : ℕ) :
    block μ b (n+1) * massL μ ρ f b (n+1) =
      num ρ b n * massL μ ρ f b n := by
  have hs : 0 < (s b + 1 + n).re := by simp [s]; positivity
  have h := congrArg (fun z : ℂ => ‖z‖^2) (f.recur (f.bounded (by positivity) hρ) _ hs)
  rw [norm_mul, norm_mul, mul_pow, mul_pow, num_eq,
    show s b + 1 + (n:ℂ) = s b + ↑(n+1) by push_cast; ring, block_eq] at h
  unfold massL
  rw [show s b + 1 + ↑(n+1) = s b + ↑(n+1) + 1 by ring,
    show s b + 1 + (n:ℂ) = s b + ↑(n+1) by push_cast; ring]
  linarith

private theorem plain (μ : ℝ) : 16 * block μ 0 0 = (μ^2+1/4+2)^2 := by
  unfold block
  push_cast
  ring

private theorem first (f : Sol (μ^2+1/4) ρ) (hρ : 0 < ρ) {ℓ : ℂ}
    (hl : Tendsto f.out atTop (𝓝 ℓ)) :
    16 * block μ ρ 0 * massL μ ρ f ρ 0 = ‖ℓ‖^2 := by
  have h := f.boundary (f.bounded (by positivity) hρ) hl
  change (_ + (2*s ρ+1)*(2*s ρ+2)) * L f.w (s ρ + 1) = (4:ℂ)^(s ρ)*ℓ at h
  have he : ‖(4:ℂ)^s ρ‖ = 1 := by
    simpa [s] using Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ)<4 by norm_num) (s ρ)
  rw [← block_eq, massL, Nat.cast_zero, add_zero, add_zero, ← mul_pow, ← norm_mul, h,
    norm_mul, he, one_mul]

private theorem finite (f : Sol (μ^2+1/4) ρ) (hρ : 0 < ρ) {ℓ : ℂ}
    (hl : Tendsto f.out atTop (𝓝 ℓ)) (n : ℕ) :
    massL μ ρ f ρ n * fac μ ρ n * ((μ^2+1/4+2)^2 * ‖L f.w 1‖^2) =
      massL μ ρ f 0 n * ‖ℓ‖^2 := by
  induction n with
  | zero =>
    rw [← plain, ← first f hρ hl, fac, Finset.prod_range_zero, one_mul, Finset.prod_range_one]
    have h0 : massL μ ρ f 0 0 = ‖L f.w 1‖^2 := by simp [massL, s]
    rw [h0]
    have hu : 0 < block μ 0 0 := by unfold block; positivity
    field_simp
  | succ n ih =>
    have hf : fac μ ρ (n+1) =
        fac μ ρ n * (num ρ 0 n / num ρ ρ n) * (block μ ρ (n+1) / block μ 0 (n+1)) := by
      unfold fac
      rw [Finset.prod_range_succ (n:=n), Finset.prod_range_succ (n:=n+1), drift_eq]
      ring
    have h1 : 0 < num ρ ρ n := by unfold num; positivity
    have h2 : 0 < block μ 0 (n+1) := by unfold block; positivity
    rw [hf]
    generalize (μ^2+1/4+2)^2 * ‖L f.w 1‖^2 = D at ih ⊢
    field_simp
    linear_combination
      fac μ ρ n * num ρ 0 n * D * moment_rec f hρ ρ n +
      num ρ 0 n * num ρ ρ n * ih -
      num ρ ρ n * ‖ℓ‖^2 * moment_rec f hρ 0 n

set_option maxHeartbeats 500000 in
theorem Sol.gamma (f : Sol (μ^2+1/4) ρ) (hμ : 0 < μ) (hρ : 0 < ρ) {ℓ : ℂ}
    (hl : Tendsto f.out atTop (𝓝 ℓ)) :
    (cosh (π*(ρ/2)) * ‖Complex.Gamma (1+Complex.I*(ρ/2:ℝ))‖^2 * ‖ℓ‖^2) /
      ((μ^2+1/4+2)^2 * ‖L f.w 1‖^2) = Signals.R μ ρ := by
  have hq : 0 < μ^2+1/4 := by positivity
  have hb := f.bounded hq hρ
  have hne := f.Lne hb hq
  have hrat := f.ratio hb (s ρ) (by simp [s])
  let D := (μ^2+1/4+2)^2 * ‖L f.w 1‖^2
  have hD : 0 < D := by unfold D; positivity
  have hp := (((hrat.norm.pow 2).mul (fac_limit μ ρ hρ)).mul_const D)
  have hv : Tendsto (fun _ : ℕ => ‖ℓ‖^2) atTop
      (𝓝 (‖(1:ℂ)‖^2 * (1/(cosh (π*(ρ/2)) * W 1 (ρ/2)) * Signals.R μ ρ) * D)) := by
    apply hp.congr'
    filter_upwards [hrat.eventually_ne one_ne_zero] with n hn
    have hnon : L f.w (1 + (n:ℂ)) ≠ 0 := (div_ne_zero_iff.mp hn).2
    have hfin := finite f hρ hl n
    have h0 : massL μ ρ f 0 n = ‖L f.w (1 + (n:ℂ))‖^2 := by simp [massL,s]
    rw [h0] at hfin
    rw [norm_div, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnon))).mpr
    exact hfin.trans (mul_comm _ _)
  have hr := tendsto_nhds_unique tendsto_const_nhds hv
  have hW := Vertical.positive (a:=1) one_pos (ρ/2)
  have hc := Real.cosh_pos (π*(ρ/2))
  have hg : ‖Complex.Gamma (1+Complex.I*(ρ/2:ℝ))‖^2 = W 1 (ρ/2) := by
    rw [W,z,Complex.ofReal_one,mul_comm Complex.I]
  rw [hg,hr]
  change _ / D = _
  rw [norm_one,one_pow,one_mul]
  field_simp

end Nilpotent.Legendre
