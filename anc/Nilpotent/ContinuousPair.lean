import Nilpotent.ContinuousCoeff
import Nilpotent.Coalescence
import Nilpotent.Paper

/-! The limiting constant and logarithmic coefficients for the incoming pair. -/
noncomputable section
namespace Nilpotent.Coalescence
open Filter Complex Frobenius Frobenius.Modes Dynamics Incoming Reflection
open scoped Topology ComplexConjugate Real

variable {ρ : ℝ} {M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-ρ^2) ρ 1} {c : ℝ → J → V}

private theorem exact_data (hρ : 0 ≤ ρ)
    (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i)) (x : ℝ) (hx : 0 < x) :
    mass (row (c x) 0) = Signals.R x ρ ∧
    conj (coef (c x) 2) = coef (c x) 3 ∧ ‖coef (c x) 2‖^2 = Signals.Q x ρ := by
  have hm : 9*(1:ℝ)^2/4 < x^2+9/4-ρ^2+ρ^2 := by nlinarith [sq_pos_of_pos hx]
  have hμ : mu 1 (x^2+9/4-ρ^2) ρ = x := by simp [mu,Real.sqrt_sq hx.le]
  have hp := Paper.exact_power (M x hx) (c x) hm hρ (hi x hx)
  rw [hμ] at hp
  obtain ⟨ha,hb⟩ := incoming_pair (M x hx) (c x) (hi x hx) 0
  refine ⟨hp, ?_, ?_⟩
  · unfold coef
    rw [map_div₀,(M x hx).mixed (c x) hm ha hb,conj_ofReal,star_def,starRingEnd_self_apply]
  have hc := ((M x hx).readout (c x) hm hρ (hi x hx)).2.2
  rw [hp,hμ] at hc
  exact (eq_div_iff (Signals.Rpos _ _).ne').mpr hc

private theorem norm_log (hρ : 0 ≤ ρ) {a : ℝ → ℂ} {p b : ℂ}
    (hp : Tendsto (fun μ => constCoeff (a μ)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun μ => logCoeff μ (a μ)) (𝓝[>] 0) (𝓝 b))
    (hq : ∀ μ, 0 < μ → ‖a μ‖^2 = Signals.Q μ ρ) :
    ‖b‖ = 2 * Real.sinh (π*ρ/2) / Real.sqrt π / Real.sqrt (Signals.R 0 ρ) := by
  have hz : Tendsto (fun μ : ℝ => (μ:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).ofReal
  have ht := (((hz.const_mul I).mul hp).sub hb).norm.pow 2
  rw [mul_zero,zero_mul,zero_sub,norm_neg] at ht
  have hl := (Signals.near_Q ρ).const_mul 4
  have hc : ‖b‖^2 = 4 * (Real.sinh (π*ρ/2)^2 / π / Signals.R 0 ρ) := by
    refine tendsto_nhds_unique ht (hl.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    change 4 * (x^2 * Signals.Q x ρ) =
      ‖I * x * constCoeff (a x) - logCoeff x (a x)‖^2
    rw [show I * x * constCoeff (a x) - logCoeff x (a x) = 2 * I * x * a x by
          unfold constCoeff logCoeff; ring, norm_mul,norm_mul,norm_mul,norm_I,norm_ofNat,
      norm_real,Real.norm_eq_abs,abs_of_pos hx,mul_pow,hq x hx]
    ring
  have hR := Signals.Rpos 0 ρ
  have hs : 0 ≤ Real.sinh (π*ρ/2) := Real.sinh_nonneg_iff.mpr (by positivity)
  rw [← Real.sqrt_sq (norm_nonneg b),hc,Real.sqrt_mul (by norm_num),
    Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Real.sqrt_sq hs,
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

theorem physical_pair_limit (hρ : 0 ≤ ρ) (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hF : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).F t else 0) (𝓝[>] 0) (𝓝 a))
    (hP : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).P t else 0) (𝓝[>] 0) (𝓝 a))
    (hU : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).U t else 0) (𝓝[>] 0) (𝓝 a))
    (hD : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).D t else 0) (𝓝[>] 0) (𝓝 a))
    (hQ : ∀ t, ∃ a : V, Tendsto
      (fun x : ℝ => if hx : 0<x then (2*I*x)⁻¹ • ((M x hx).U t - (M x hx).D t) else 0)
      (𝓝[>] 0) (𝓝 a))    : ∃ p b : ℂ, Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b) ∧
      ‖b‖ = 2 * Real.sinh (π*ρ/2) / Real.sqrt π / Real.sqrt (Signals.R 0 ρ) ∧
      ∀ t : ℝ, Tendsto (fun x => pair x t (coef (c x) 2)) (𝓝[>] 0)
        (𝓝 ((Real.exp (-3*t/2):ℂ)*(p+b*↑(-t)))) := by
  obtain ⟨a,u,v,ha,hu,hv⟩ := coeff_limit hi hF hP hU hD hQ 0
  obtain ⟨e,w,z,he,hw,hz⟩ := coeff_limit hi hF hP hU hD hQ 1
  have hr := (Signals.near_R ρ).ofReal
  have hn := ofReal_ne_zero.mpr (Signals.Rpos 0 ρ).ne'
  let p := (a*conj u + e*conj w) / ↑(Signals.R 0 ρ)
  let b := -(a*conj v + e*conj z) / ↑(Signals.R 0 ρ)
  have hp : Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p) := by
    apply (((ha.mul hu.star).add (he.mul hw.star)).div hr hn).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hm,hc,_⟩ := exact_data hρ hi x hx
    rw [constCoeff,hc]
    simp only [Pi.div_apply,coef,hm,star_def,
      innerRow_sum,Fin.sum_univ_two,row,map_add]
    ring
  have hb : Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b) := by
    apply (((ha.mul hv.star).add (he.mul hz.star)).neg.div hr hn).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hm,hc,_⟩ := exact_data hρ hi x hx
    rw [logCoeff,hc]
    simp only [Pi.div_apply,coef,hm,
      star_def,innerRow_sum,Fin.sum_univ_two,row,map_mul,map_sub,conj_I,conj_ofReal]
    ring
  exact ⟨p,b,hp,hb,norm_log hρ hp hb (fun x hx => (exact_data hρ hi x hx).2.2),
    pair_limit hp hb⟩

end Nilpotent.Coalescence
