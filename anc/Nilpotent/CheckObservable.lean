import Nilpotent.CheckSignal
import Nilpotent.CheckHighest
import Nilpotent.Interference

/-! From the measured late-time clock to the highest-frequency bound. -/
noncomputable section
namespace Nilpotent.Check
open Complex Matrix General General.Even Reflection Channels Filter Highest
open scoped Topology

/-- Two distinct weights. The ratio in (4.14) applies in the second case.
The first case is possible for a probe blind to this heavy pair. -/
theorem two_sectors {r t : ℝ} {u v : ℂ} (hr : 0 < r) (hlt : r < t)
    (h : (1-I*r)*u + (1-I*t)*v = 0) :
    (u = 0 ∧ v = 0) ∨
    (u ≠ 0 ∧ v ≠ 0 ∧ u+v ≠ 0 ∧ v/u = -(1-I*r)/(1-I*t) ∧
      ‖u+v‖/‖u‖ = (t-r)/Real.sqrt (1+t^2) ∧ (t-r)/Real.sqrt (1+t^2) < 1) := by
  have ne (x : ℝ) : 1-I*(x:ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  by_cases hu : u = 0
  · rw [hu,mul_zero,zero_add] at h
    exact .inl ⟨hu,(mul_eq_zero.mp h).resolve_left (ne t)⟩
  obtain ⟨h1,_,_,h2,h3⟩ := Interference.two hr hlt hu h
  refine .inr ⟨hu,?_,?_,h1,h2,h3⟩
  · intro hv
    rw [hv,mul_zero,add_zero] at h
    exact mul_ne_zero (ne r) hu h
  · intro hz
    rw [hz,norm_zero,zero_div] at h2
    exact (ne_of_lt (div_pos (sub_pos.mpr hlt) (by positivity))) h2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)
local notation "B₀" => Model.mixing ρ C
local notation "M₀" => massShift B₀ (Model.bare m)
local notation "A₀" => Action.A B₀
local notation "J" => Unit ⊕ ι

/-- The highest mode has positive sign and an exponentially bounded overlap.
The amplitude bound holds for every real unit field projection. -/
theorem measured_exclusion (hC : Cᵀ = -C) (hm : m.PosSemidef)
    {μ : ℝ} (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ)
    (b : Vacuum A₀ M₀ 1)
    {e : V J} (hc : e.1 (.inl ()) = 1) {c : J → ℂ}
    (hl : ∀ i, Tendsto (b.f.physical (b.u i)) atTop (𝓝 (c i • e)))
    {p : ℕ → V J}
    (hp : Rec 1 (-3/2) (mainOp A₀ M₀) (smallOp 1) p)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    (hr : mass (readout (cseries (-3/2) p 0) b.u) = 1)
    (hs : (mainOp A₀ M₀).toLinearMap.charpoly.rootMultiplicity (I*μ) = 1)
    (nr : ∀ n : ℕ, ∀ w : V J, freq 1 (I*μ) (n+1) • w = mainOp A₀ M₀ w → w = 0) :
    let R := 2 * mass c
    (∀ i, Tendsto (fun t => (b.f.physical (b.u i) t).1 (.inl ())) atTop (𝓝 (c i))) ∧
    0 < R ∧ ∃ v : ℕ → V J, Rec 1 (I*μ) (mainOp A₀ M₀) (smallOp 1) v ∧
      W (v 0) (star (v 0)) = -I ∧
      let Z := innerRow (frozenRow c)
        (proj (cseries (I*μ) v 0) b.u 1)
      ‖Z‖ ≤ Real.exp (-(Real.pi * Exclusion.gap μ)) ∧
      ∀ w : J → ℝ, w ⬝ᵥ w = 1 →
        let a := ‖(fun i => (w i : ℂ)) ⬝ᵥ vector (v 0)‖ * ‖Z‖ / Real.sqrt R
        a ≤ Real.exp (-(Real.pi * Exclusion.gap μ)) / Real.sqrt (Exclusion.gap μ * R) ∧
          (1 ≤ R → 1.7502 ≤ μ → a < 1) := by
  intro R
  have hM := massShift_symm (Model.mixing ρ C) (Model.bare_symm m (by simpa using hm.isHermitian.eq))
  obtain ⟨hR,_,a,ha,hnorm⟩ := normalized_row b.f (Action.anti _) hM transpose_one hl hp hr
  have hlim (i) := tendsto_pi_nhds.mp (hl i).fst_nhds (Sum.inl ())
  simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,hc,mul_one] at hlim
  obtain ⟨v,hv,hv',h⟩ := Model.simple_exclusion ρ C m hC hm hμ hμ' hR b hp hpr hr hs nr
  refine ⟨hlim,hR,v,hv,hv',?_⟩
  dsimp only at h ⊢
  rw [hnorm,(phase_independent ha (frozenRow c) (proj (cseries (I*μ) v 0) b.u 1)
    (0:Matrix J J ℂ)).1] at h
  exact h

end Nilpotent.Check
