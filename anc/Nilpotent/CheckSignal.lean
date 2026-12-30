import Nilpotent.CheckEntropy
import Nilpotent.CheckSaturation

/-! Physical version of A.2. All the readouts refer to the same set
of columns and to the same normalized heavy modes. -/
noncomputable section
namespace Nilpotent.Check
open Complex Matrix General General.Even Reflection Channels Filter
open scoped Topology
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- c is the frozen physical column, before removing 1/√2 at H=k=1. -/
def frozenRow (c : ι → ℂ) := (↑(Real.sqrt (mass c)):ℂ)⁻¹ • c

omit [DecidableEq ι] in
theorem normalized_row {A M G : Matrix ι ι ℝ} (f : Flow A M G)
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    {u : ι → V ι} {e : V ι} {c : ι → ℂ}
    (hl : ∀ i, Tendsto (f.physical (u i)) atTop (𝓝 (c i • e)))
    {p : ℕ → V ι} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    (hr : mass (readout (cseries (-3/2) p 0) u) = 1) :
    0 < 2 * mass c ∧ mass (frozenRow c) = 1 ∧
    ∃ a : ℂ, ‖a‖ = 1 ∧ readout (cseries (-3/2) p 0) u = a • frozenRow c := by
  have eq : readout (cseries (-3/2) p 0) u = W (p 0) e • c := by
    funext i
    rw [readout,f.freeze_pair ha hm hg hp (hl i),Pi.smul_apply,smul_eq_mul,mul_comm]
    simpa using W_smul (p 0) e 1 (c i)
  rw [eq,mass_smul] at hr
  have hc : 0 < mass c := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖W (p 0) e‖) h]
  refine ⟨by positivity,?_,W (p 0) e * (Real.sqrt (mass c):ℂ),?_,?_⟩
  · rw [frozenRow,mass_smul,norm_inv,norm_real,Real.norm_eq_abs,inv_pow,
      sq_abs,Real.sq_sqrt hc.le,inv_mul_cancel₀ hc.ne']
  · rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hc)]
    rw [←Real.sqrt_sq (norm_nonneg (W (p 0) e)),← Real.sqrt_mul (sq_nonneg _),hr,Real.sqrt_one]
  · rw [eq,frozenRow,smul_smul,mul_assoc,mul_inv_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'),mul_one]

/-- The one overall phase of the clock row drops out at each frequency
and inside each left singular subspace. -/
theorem phase_independent {a : ℂ} (ha : ‖a‖ = 1) (n α : ι → ℂ)
    (S : Matrix ι ι ℂ) :
    ‖innerRow (a • n) α‖ = ‖innerRow n α‖ ∧ share S (a • n) = share S n := by
  constructor
  · rw [innerRow,innerRow,dotProduct_smul,smul_eq_mul,norm_mul,ha,one_mul]
  · simp only [share,coord,mulVec_smul,Pi.smul_apply,smul_eq_mul,norm_mul,ha,one_mul]

variable (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)
local notation "J" => Unit ⊕ ι
local notation "A₀" => Action.A (Model.mixing ρ C)
local notation "M₀" => massShift (Model.mixing ρ C) (Model.bare m)

theorem measured_sum (hC : Cᵀ = -C) (hm : mᵀ = m)
    (hD : (m + vecMulVec ρ ρ - (9/4:ℝ) • 1).PosDef)
    {G : Matrix J J ℝ} (hg : Gᵀ = G) (b : Vacuum A₀ M₀ G)
    {e : V J} (hc : e.1 (.inl ()) = 1) {c : J → ℂ}
    (hl : ∀ i, Tendsto (b.f.physical (b.u i)) atTop (𝓝 (c i • e)))
    {p : ℕ → V J} (hp : Rec 1 (-3/2) (mainOp A₀ M₀) (smallOp G) p)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    (hr : mass (readout (cseries (-3/2) p 0) b.u) = 1)
    {μ ε : κ → ℝ} (hμ : ∀ j, 0 < μ j)
    (hi : Function.Injective μ) (he : ∀ j, ε j = 1 ∨ ε j = -1)
    {v : κ → ℕ → V J} (hv : ∀ j, Rec 1 (I*μ j) (mainOp A₀ M₀) (smallOp G) (v j))
    (hn : ∀ j, W (v j 0) (star (v j 0)) = -I*ε j)
    (F₀ : V J)
    (full : ∀ y : V J, ∃ (r t : ℂ) (a d : κ → ℂ),
      y = r • F₀ + AppA.late (cseries (-3/2) p 0)
        (fun j => cseries (I*μ j) (v j) 0) t a d)
    {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) :
    let α := fun j => proj (cseries (I*μ j) (v j) 0) b.u (ε j)
    let z := fun j => innerRow (frozenRow c) (α j)
    let y := fun j => vector (v j 0) ∘ Sum.inr
    let R := 2 * mass c
    (∀ i, Tendsto (fun t => (b.f.physical (b.u i) t).1 (.inl ())) atTop (𝓝 (c i))) ∧
    0 < R ∧ (∀ j, ε j = 1) ∧
    ∃ S : Matrix J J ℂ, reflects (fun i => b.f.E (Action.anti _) (massShift_symm _
      (Model.bare_symm _ hm)) hg 0 (b.u i)) S ∧
    (∑ j, Real.sinh (2*Real.pi*μ j)/2 * ‖z j‖^2) = share S (frozenRow c) ∧
    R/2 * (∑ j, μ j * Real.sinh (2*Real.pi*μ j) * Response.signal R w (y j) (z j)^2) ≤
      share S (frozenRow c) ∧
    share S (frozenRow c) ≤ Real.sinh (Real.pi*singularShift S)^2 ∧
    (∀ j, ‖z j‖^2 = 2 * Real.sinh (Real.pi*singularShift S)^2 / Real.sinh (2*Real.pi*μ j) →
      ∀ k, k ≠ j → z k = 0) := by
  intro α z y R
  have hA := Action.anti (Model.mixing ρ C)
  have hM := massShift_symm (Model.mixing ρ C) (Model.bare_symm m hm)
  obtain ⟨hR,hrow,a,ha,hnorm⟩ := normalized_row b.f hA hM hg hl hp hr
  obtain ⟨hu,hu'⟩ := b.symplectic hA hM hg
  obtain ⟨S,hS,hinv,hs⟩ := AppA.sum_from_modes b.f hA hM hg b.u hu hu'
    (b.decays hA hM hg) hp hpr hr hμ hi he hv hn F₀ full
  have hactual (j) := (AppA.entropy_from_leading ρ C m hC (hv j).1 (hn j)).2
  have hpos (j) : ε j = 1 := by
    obtain ⟨hmode,hform⟩ := hactual j
    have heq := (Response.physical hC hD (hμ j) hmode
      (by rw [hform]; rcases he j with h|h <;> simp [h]) w hw).1
    rw [hform] at heq
    exact_mod_cast heq
  have hlim (i) := tendsto_pi_nhds.mp (hl i).fst_nhds (Sum.inl ())
  simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,hc,mul_one] at hlim
  change (∑ j, ε j * (Real.sinh (2*Real.pi*μ j)/2) *
    ‖innerRow (readout (cseries (-3/2) p 0) b.u) (α j)‖^2) =
    share S (readout (cseries (-3/2) p 0) b.u) at hs
  rw [hnorm,(phase_independent ha _ (frozenRow c) S).2] at hs
  simp only [(fun j => (phase_independent ha (frozenRow c) (α j) S).1)] at hs
  obtain ⟨hs₁,hs₂,hs₃⟩ := actual_max hinv
  obtain ⟨hup,hmax⟩ := Response.signal_sum hR hw hC hD hμ (fun j => (hactual j).1)
    (fun j => (hactual j).2) he hs₁ hinv hs₂ hrow hs
  rw [hs₃] at hmax
  simp only [hpos,one_mul] at hs
  exact ⟨hlim,hR,hpos,S,hS,hs,hup,hmax,fun j h => (positive_saturation hinv hrow hμ hs j h).2⟩

end Nilpotent.Check
