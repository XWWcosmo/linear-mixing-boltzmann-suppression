import Nilpotent.ModesLimit
import Nilpotent.ContinuousPair

/-! # The zero-frequency limit of the two physical residues in §5.3 -/
noncomputable section
namespace Nilpotent.Coalescence
open Complex Filter Topology Frobenius Frobenius.Modes Dynamics Incoming Set
open scoped ComplexConjugate Real
variable {ρ x : ℝ}

theorem one_radian (hx : 0 < x) (hu : x ≤ Signals.critical) :
    Real.exp (-3/(2*x)) < 0.065 := by
  have hl : (2.7336:ℝ) ≤ 3/(2*x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Cert.bracket.2]
  have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.3417 by norm_num) 6
  have hp := pow_le_pow_left₀ (by positivity) he 8
  rw [← Real.exp_nat_mul, show (↑(8:ℕ):ℝ) * 0.3417 = 2.7336 by norm_num] at hp
  rw [neg_div,Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ,Nat.factorial])
    (mul_le_mul_of_nonneg_left (hp.trans (Real.exp_le_exp.mpr hl)) (by norm_num))

theorem phase_advance (hx : 0 ≤ x) (t s : ℝ) :
    |x*t-x*s| = x*|t-s| ∧
      Real.exp (-3*(s+t)/2) = Real.exp (-3*t/2) * Real.exp (-3*s/2) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hx, ← Real.exp_add]
  exact ⟨rfl, by congr 1;ring⟩

theorem pair_sinusoid (x t : ℝ) (a : ℂ) : pair x t a = ↑(sinusoid x t a) := by
  have he : exp (rate 1 x*t) = ↑(Real.exp (-3*t/2)) * conj (Modes.phase x t) := by
    rw [Modes.phase,ofReal_exp,← exp_conj,← exp_add]
    congr 1
    simp [rate];ring
  rw [← polar,he,map_mul,conj_ofReal,starRingEnd_self_apply,pair,lead]
  ring

theorem full_limit {M : ∀ x, 0 < x → Modes 1 (bare ρ x) ρ 1} {c : ℝ → J → V} {p b : ℂ}
    (hp : Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b)) (t : ℝ) :
    ∃ a : ℂ, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).oscillatory (c x) t else 0)
      (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,hu⟩ := U_limit M t
  obtain ⟨_,hd⟩ := D_limit M t
  obtain ⟨_,hq⟩ := Q_limit M t
  have hu' := (tendsto_pi_nhds.mp hu) 1
  have hd' := (tendsto_pi_nhds.mp hd) 1
  have hq' := (tendsto_pi_nhds.mp hq) 1
  refine ⟨_, ((hp.mul ((hu'.add hd').div_const 2)).add (hb.mul hq')).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have hn := ofReal_ne_zero.mpr hx.ne'
  simp only [dite_eq_left hx,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,oscillatory,
    ← (M x hx).starU t,Pi.star_apply,star_def,constCoeff,logCoeff]
  field_simp [I_ne_zero]
  ring

/-- The coefficient is measured by the quarter-period readout at each
positive frequency. Its two leading powers have the stated finite limit.
The full, untruncated heavy contribution has a finite pointwise limit too. -/
theorem merged (hρ : 0 ≤ ρ) :
    ∃ (M : ∀ x, 0 < x → Modes 1 (bare ρ x) ρ 1) (c : ℝ → J → V) (p b : ℂ),
      (∀ x (hx : 0 < x) i, Asym (M x hx) (c x i) (bd i)) ∧
      (∀ x (hx : 0 < x), Tendsto (sample x ((M x hx).mixedSignal (c x))) atTop
        (𝓝 (coef (c x) 2))) ∧
      Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b) ∧
      ‖b‖ = 2 * Real.sinh (π*ρ/2) / Real.sqrt π / Real.sqrt (Signals.R 0 ρ) ∧
      (∀ t : ℝ, Tendsto (fun x => (sinusoid x t (coef (c x) 2):ℂ)) (𝓝[>] 0)
        (𝓝 ((Real.exp (-3*t/2):ℂ)*(p+b*↑(-t))))) ∧
      ∀ t : ℝ, ∃ a : ℂ, Tendsto
        (fun x : ℝ => if hx : 0<x then (M x hx).oscillatory (c x) t else 0)
        (𝓝[>] 0) (𝓝 a) := by
  have hm (x : ℝ) (hx : 0 < x) : 9*(1:ℝ)^2/4 < bare ρ x+ρ^2 := by
    unfold bare
    nlinarith [sq_pos_of_pos hx]
  let M (x : ℝ) (hx : 0 < x) := Classical.choice (modes_exist one_pos (hm x hx) 1)
  choose d hd using fun (x : ℝ) (hx : 0 < x) (i : J) =>
    (exists_unique (M x hx) (hm x hx) (bd i)).exists
  let c (x : ℝ) := if hx : 0 < x then d x hx else (0 : J → V)
  have hi (x : ℝ) (hx : 0 < x) (i : J) : Asym (M x hx) (c x i) (bd i) := by
    simp only [c,dite_eq_left hx]
    exact hd x hx i
  obtain ⟨p,b,hp,hb,hn,hl⟩ := physical_pair_limit (M:=M) hρ hi (F_limit M) (P_limit M)
    (U_limit M) (D_limit M) (Q_limit M)
  refine ⟨M,c,p,b,hi,?_,hp,hb,hn,?_,full_limit hp hb⟩
  · intro x hx
    have h := ((M x hx).readout (c x) (hm x hx) hρ (hi x hx)).1
    rwa [mu_bare ρ hx] at h
  intro t
  exact (hl t).congr (fun x => pair_sinusoid x t (coef (c x) 2))
end Nilpotent.Coalescence
