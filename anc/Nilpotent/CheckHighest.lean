import Nilpotent.AppASimple
import Nilpotent.AppDGap
import Nilpotent.ExclusionModel
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Highest-frequency bound with a supplied normalized decaying clock partner.
Only the selected oscillatory eigenvalue has a simplicity and nonresonance
condition. The positive clock power R is kept as an input to the bound. -/
noncomputable section
namespace Nilpotent.Model
open Complex Matrix General General.Even Reflection Highest Channels
open scoped ComplexConjugate

private lemma amplitude {μ R : ℝ} (hμ : 3/2 < μ) (hR : 0 < R)
    {d z : ℂ} (hd : Exclusion.gap μ * ‖d‖^2 ≤ 1)
    (hz : ‖z‖ ≤ Real.exp (-(Real.pi * Exclusion.gap μ))) :
    let a := ‖d‖ * ‖z‖ / Real.sqrt R
    a ≤ Real.exp (-(Real.pi * Exclusion.gap μ)) / Real.sqrt (Exclusion.gap μ * R) ∧
      (1 ≤ R → 1.7502 ≤ μ → a < 1) := by
  intro a
  have hg := Exclusion.gap_pos hμ
  have ha : a^2 ≤ Real.exp (-(2*Real.pi*Exclusion.gap μ)) / (Exclusion.gap μ * R) := by
    rw [show -(2*Real.pi*Exclusion.gap μ) =
        -(Real.pi*Exclusion.gap μ) + -(Real.pi*Exclusion.gap μ) by ring,
      Real.exp_add, ← sq, ← div_div]
    unfold a
    rw [div_pow, Real.sq_sqrt hR.le, mul_pow]
    apply div_le_div_of_nonneg_right _ hR.le
    rw [le_div_iff₀' hg, ← mul_assoc]
    exact (mul_le_of_le_one_left (sq_nonneg _) hd).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow (Real.exp _) _, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add,
      show -(Real.pi*Exclusion.gap μ) + -(Real.pi*Exclusion.gap μ) =
        -(2*Real.pi*Exclusion.gap μ) by ring]
    exact ha
  · intro hR' hμ'
    exact lt_of_not_ge fun h => (AppD.unit_necessary hμ hR' h ha).2.not_ge hμ'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)
local notation "B₀" => mixing ρ C
local notation "M₀" => massShift B₀ (bare m)
local notation "A₀" => Action.A B₀
local notation "J" => Unit ⊕ ι

/-- The highest mode has positive sign and an exponentially bounded overlap.
The amplitude bound holds for every real unit field projection. -/
theorem simple_exclusion (hC : Cᵀ = -C) (hm : m.PosSemidef)
    {μ R : ℝ} (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ) (hR : 0 < R)
    (b : Vacuum A₀ M₀ 1) {p : ℕ → V J}
    (hp : Rec 1 (-3/2) (mainOp A₀ M₀) (smallOp 1) p)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    (hr : mass (readout (cseries (-3/2) p 0) b.u) = 1)
    (hs : (mainOp A₀ M₀).toLinearMap.charpoly.rootMultiplicity (I*μ) = 1)
    (nr : ∀ n : ℕ, ∀ w : V J, freq 1 (I*μ) (n+1) • w = mainOp A₀ M₀ w → w = 0) :
    ∃ v : ℕ → V J, Rec 1 (I*μ) (mainOp A₀ M₀) (smallOp 1) v ∧
      W (v 0) (star (v 0)) = -I ∧
      let Z := innerRow (readout (cseries (-3/2) p 0) b.u)
        (proj (cseries (I*μ) v 0) b.u 1)
      ‖Z‖ ≤ Real.exp (-(Real.pi * Exclusion.gap μ)) ∧
      ∀ w : J → ℝ, w ⬝ᵥ w = 1 →
        let a := ‖(fun i => (w i : ℂ)) ⬝ᵥ vector (v 0)‖ * ‖Z‖ / Real.sqrt R
        a ≤ Real.exp (-(Real.pi * Exclusion.gap μ)) / Real.sqrt (Exclusion.gap μ * R) ∧
          (1 ≤ R → 1.7502 ≤ μ → a < 1) := by
  have hA := Action.anti B₀
  have hM := massShift_symm B₀ (bare_symm m (by simpa using hm.isHermitian.eq))
  have hG : (1 : Matrix J J ℝ)ᵀ = 1 := transpose_one
  have he : Module.End.HasEigenvalue (mainOp A₀ M₀).toLinearMap (I*μ) :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.rootMultiplicity_pos'.mp (by rw [hs]; exact Nat.one_pos)).2
  obtain ⟨F,hF⟩ := he.exists_hasEigenvector
  obtain ⟨v,_,ε,S,_,_,_,hv,hn,hS,hbound⟩ :=
    AppA.simple_bound hA hM hF.apply_eq_smul.symm hF.2 hs hμ.1.1 hG b hp hpr hr nr
  have hu := b.hu
  rw [b.unit_speed] at hu
  have ht : IsGreatest (AppA.rotSpectrum A₀) (singularShift S) := by
    rw [b.same_speed (b.triangular hA hM hG hS) (by intros; rw [b.unit_speed])]
    exact AppA.max_common b.hl b.hA hu
  have hx : 0 ≤ singularShift S := by linarith [ht.2 (AppA.spectrum_flip ht.1)]
  obtain ⟨x,hx',hex⟩ := ht.1
  rw [spin ρ C hC] at hex
  have hb : singularShift S ≤ μ/2 + 9/(8*μ) := by
    apply (le_abs_self _).trans
    apply Highest.physical ρ hC hm hμ hx'
    funext i
    simpa only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] using congrFun hex i
  have hle : singularShift S ≤ μ := by
    have hg := Exclusion.gap_pos hμ'
    unfold Exclusion.gap at hg
    linarith
  obtain ⟨hε,hz⟩ := hbound hle
  subst ε
  have hoverlap := AppD.top_overlap hμ' hx hb hz
  have hcan := field_norm hA hv.1 hn
  rw [spin ρ C hC] at hcan
  refine ⟨v,hv,by simpa using hn,hoverlap,?_⟩
  intro w hw
  let u := fun i => (w i : ℂ)
  have hu' : mass u = 1 := by
    simpa [mass,u,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,dotProduct] using hw
  have hd := Exclusion.response ρ hC hm hμ hμ' _ u hu' hcan
  have hs' : star u = u := by ext; simp [u]
  have hnorm : ‖innerRow u (vector (v 0))‖ = ‖u ⬝ᵥ vector (v 0)‖ := by
    unfold innerRow
    nth_rw 1 [← hs']
    rw [star_dotProduct_star,norm_star]
  rw [hnorm] at hd
  exact amplitude hμ' hR hd hoverlap

end Nilpotent.Model
