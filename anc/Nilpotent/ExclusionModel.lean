import Mathlib.Algebra.Order.Star.Real
import Nilpotent.Principle
import Nilpotent.TopBound
import Nilpotent.TopMode

/-! Highest-frequency exclusion for the block Lagrangian, including the
canonical normalization of the entropy probe and the actual clock power. -/
noncomputable section
namespace Nilpotent.Model
open Complex Matrix General Filter Reflection Highest Channels
open scoped Topology ComplexConjugate
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)

def mixing : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks 0 (Matrix.of fun _ i => ρ i) 0 C
def bare : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks 0 0 0 m

omit [Fintype ι] [DecidableEq ι] in
lemma spin (hC : Cᵀ = -C) :
    I • (Action.A (mixing ρ C)).map ofReal = rotation (row ρ) (internal C) := by
  ext i j
  cases i <;> cases j <;>
    simp [Action.A,mixing,rotation,Highest.row,internal]
  all_goals ring_nf
  rename_i i j
  rw [show C j i = -C i j from congrFun (congrFun hC i) j]
  push_cast; ring

omit [Fintype ι] [DecidableEq ι] in
lemma bare_symm (hm : mᵀ = m) : (bare m)ᵀ = bare m := by
  rw [bare, fromBlocks_transpose,hm]; simp

local notation "B₀" => mixing ρ C
local notation "M₀" => massShift B₀ (bare m)
local notation "A₀" => Action.A B₀

variable [Fintype κ] [Nonempty κ]
theorem exclusion (hC : Cᵀ = -C) (hm : m.PosSemidef)
    (b : Module.Basis κ ℂ (V (Unit ⊕ ι))) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A₀ M₀ (b j))
    (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)
    (k : κ) (hk : s k = 3/2) (hs : ∀ j, j ≠ k → (s j).re < 3/2)
    (hclock : (b k).1 (.inl ()) = 1)
    (j : κ) {μ : ℝ} (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ) (hj : s j = I*μ)
    (simple : ∀ l r, s l = -I*μ → s r = -I*μ → l=r) :
    ∃ (v : Vacuum A₀ M₀ 1) (r : Result v μ (b k) (b j)),
      (∀ i, Tendsto (fun t => (v.f.physical (v.u i) t).1 (.inl ())) atTop (𝓝 (r.c i))) ∧
      ∀ w : Unit ⊕ ι → ℂ, mass w = 1 →
      let Z := innerRow w (vector (r.w 0)) * innerRow
        (readout (General.Even.cseries (-3/2) r.p 0) v.u)
        (proj (General.Even.cseries (I*μ) r.w 0) v.u r.ε)
      let R := 2 * mass r.c
      ‖Z‖^2 / R ≤ Real.exp (-(2*Real.pi*Exclusion.gap μ)) / (Exclusion.gap μ * R) ∧
      (1 ≤ ‖Z‖^2 / R → R * Exclusion.gap μ * Real.exp (2*Real.pi*Exclusion.gap μ) ≤ 1) ∧
      (1 ≤ R → 1.7502 ≤ μ → ‖Z‖^2 / R < 1) := by
  have hb := bare_symm m (by simpa using hm.isHermitian.eq)
  obtain ⟨v,⟨r⟩⟩ := multifield (Action.anti B₀) (massShift_symm B₀ hb)
    (PosDef.one : (1:Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ).PosDef) b he h k hk hs j hμ.1.1 hj simple
  refine ⟨v,r,?_,fun w => top_bound r ρ hC hm (Action.anti B₀) (spin ρ C hC) hμ hμ' w⟩
  intro i
  have hc : Continuous (fun x : V (Unit ⊕ ι) => x.1 (Sum.inl ())) := by fun_prop
  simpa [hclock,Function.comp_def] using (hc.tendsto _).comp (r.limit i)

end Nilpotent.Model
