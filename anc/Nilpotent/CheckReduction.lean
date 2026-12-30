import Nilpotent.CheckCovariance
import Nilpotent.CheckPlane
import Nilpotent.CheckProject
import Nilpotent.CheckSignal

/-! A.2. A closed clock–entropy plane gives the actual two-field BD
correlator at every pair of times. No nondegeneracy outside the plane. -/
noncomputable section
namespace Nilpotent.Check
open Complex Matrix General General.Even Reflection Channels Filter
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A M : Matrix ι ι ℝ} {B N : Matrix κ κ ℝ}

theorem projected_vacuum (P : Matrix κ ι ℝ)
    (u : Vacuum A M 1) (v : Vacuum B N 1)
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hb : Bᵀ = -B) (hn : Nᵀ = N)
    (hp : P * Pᵀ = 1) (hA : P * A = B * P) (hM : P * M = N * P)
    (L R : V κ →ₗ[ℂ] ℂ) :
    innerRow (fun i => L (project P (u.u i))) (fun i => R (project P (u.u i))) =
    innerRow (fun j => L (v.u j)) (fun j => R (v.u j)) := by
  obtain ⟨h,h'⟩ := u.symplectic ha hm transpose_one
  obtain ⟨k,k'⟩ := v.symplectic hb hn transpose_one
  refine covariance u.u v.u h h' k k' (project P) (project Pᵀ)
    (fun z => (project_star _ z).symm) ?_ ?_ (project_span P u v hb hn hA hM) L R
  · intro z x
    have eq (a : κ → ℂ) (b : ι → ℂ) : (Pᵀ.map ofReal *ᵥ a) ⬝ᵥ b =
        a ⬝ᵥ (P.map ofReal *ᵥ b) := by
      rw [dotProduct_mulVec,← mulVec_transpose,← transpose_map]
    simp only [W,project_apply,eq]
  · intro z
    have he : (P*Pᵀ).map ofReal = P.map ofReal * Pᵀ.map ofReal :=
      Matrix.map_mul (f:=ofRealHom)
    simp only [project_apply,mulVec_mulVec,← he,hp,Matrix.map_one _ ofReal_zero ofReal_one,
      one_mulVec]

def physicalAt (g : Flow A M 1) (t : ℝ) : V ι →ₗ[ℂ] V ι :=
  exp ((-3/2:ℂ)*t) • g.Y t

theorem projected_times (P : Matrix κ ι ℝ)
    (u : Vacuum A M 1) (v : Vacuum B N 1)
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hb : Bᵀ = -B) (hn : Nᵀ = N)
    (hp : P * Pᵀ = 1) (hA : P * A = B * P) (hM : P * M = N * P)
    (t s : ℝ) (L R : V κ →ₗ[ℂ] ℂ) :
    innerRow (fun i => L (project P (u.f.physical (u.u i) t)))
      (fun i => R (project P (u.f.physical (u.u i) s))) =
    innerRow (fun j => L (v.f.physical (v.u j) t))
      (fun j => R (v.f.physical (v.u j) s)) := by
  simp only [project_physical P u.f v.f hb hn hA hM]
  exact projected_vacuum P u v ha hm hb hn hp hA hM
    (L.comp (physicalAt v.f t)) (R.comp (physicalAt v.f s))

open PairFamily
local notation "J" => Unit ⊕ ι

theorem closed_pair (ρ : ι → ℝ) {μ : ℝ} (C m : Matrix ι ι ℝ)
    (hρ : ρ ≠ 0) (hμ : 0 < μ) (ha : Cᵀ = -C) (hc : C *ᵥ ρ = 0)
    (hm : mᵀ = m) (hb : m *ᵥ ρ = (μ^2+9/4-ρ ⬝ᵥ ρ) • ρ)
    (u : Vacuum (Action.A (Model.mixing ρ C))
      (massShift (Model.mixing ρ C) (Model.bare m)) 1) :
    ∃ (e : ι → ℝ) (r : ℝ) (v : Vacuum (PairFamily.A r) (PairFamily.M r μ) 1),
      e ⬝ᵥ e = 1 ∧ 0 < r ∧ ρ = r • e ∧
      Nonempty (Result v μ (mode r μ 0) (mode r μ 2)) ∧
      (∀ L R : V (Fin 2) →ₗ[ℂ] ℂ,
        innerRow (fun i => L (project (plane e) (u.u i))) (fun i => R (project (plane e) (u.u i))) =
        innerRow (fun j => L (v.u j)) (fun j => R (v.u j))) ∧
      ∀ (t s : ℝ) (L R : V (Fin 2) →ₗ[ℂ] ℂ),
        innerRow (fun i => L (project (plane e) (u.f.physical (u.u i) t)))
          (fun i => R (project (plane e) (u.f.physical (u.u i) s))) =
        innerRow (fun j => L (v.f.physical (v.u j) t))
          (fun j => R (v.f.physical (v.u j) s)) := by
  obtain ⟨e,r,he,hr,hρe,_,hP,hA,hM⟩ := plane_of_nonzero ρ μ C m hρ ha hc hm hb
  obtain ⟨v,res,_⟩ := PairFamily.pair r hμ Matrix.PosDef.one
  have h₁ := Action.anti (Model.mixing ρ C)
  have h₂ := massShift_symm (Model.mixing ρ C) (Model.bare_symm m hm)
  have h₃ : (PairFamily.A r)ᵀ = -PairFamily.A r := by rw [← skew]; exact Action.anti _
  exact ⟨e,r,v,he,hr,hρe,⟨res⟩,
    projected_vacuum _ u v h₁ h₂ h₃ (herm r μ) hP hA hM,
    projected_times _ u v h₁ h₂ h₃ (herm r μ) hP hA hM⟩

end Nilpotent.Check
