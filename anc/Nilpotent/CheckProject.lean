import Nilpotent.AppBDecay

/-! Projections of unit-speed linear systems. The same real rectangular
matrix acts on the two components of the canonical data. No rank condition
is needed to transport a decaying solution into the smaller BD space. -/
noncomputable section
namespace Nilpotent.Check
open General Channels Complex Matrix Filter
open scoped Topology

variable {ι κ : Type*} [Fintype ι] (P : Matrix κ ι ℝ)

def project : V ι →ₗ[ℂ] V κ :=
  (P.map ofReal).mulVecLin.prodMap (P.map ofReal).mulVecLin

theorem project_apply (x : V ι) :
    project P x = (P.map ofReal *ᵥ x.1, P.map ofReal *ᵥ x.2) := rfl

theorem project_star (x : V ι) : project P (star x) = star (project P x) := by
  ext i <;> simp [project_apply,mulVec,dotProduct]

variable [Fintype κ] {A₁ M₁ : Matrix ι ι ℝ} {A₂ M₂ : Matrix κ κ ℝ}

private theorem intertwine {B₁ : Matrix ι ι ℝ} {B₂ : Matrix κ κ ℝ}
    (h : P * B₁ = B₂ * P) (x : ι → ℂ) :
    P.map ofReal *ᵥ (B₁.map ofReal *ᵥ x) = B₂.map ofReal *ᵥ (P.map ofReal *ᵥ x) := by
  have h' : P.map ofReal * B₁.map ofReal = B₂.map ofReal * P.map ofReal := by
    have hl : (P * B₁).map ofReal = P.map ofReal * B₁.map ofReal :=
      Matrix.map_mul (f:=ofRealHom)
    have hr : (B₂ * P).map ofReal = B₂.map ofReal * P.map ofReal :=
      Matrix.map_mul (f:=ofRealHom)
    rw [←hl,←hr,h]
  rw [mulVec_mulVec,mulVec_mulVec,h']

variable [DecidableEq ι] [DecidableEq κ]

theorem project_rhs (hA : P * A₁ = A₂ * P) (hM : P * M₁ = M₂ * P) (t : ℂ) (x : V ι) :
    project P (rhs A₁ M₁ 1 t x) = rhs A₂ M₂ 1 t (project P x) := by
  simp only [project_apply,rhs,Matrix.map_one _ ofReal_zero ofReal_one,add_mulVec,
    smul_mulVec,one_mulVec,mulVec_sub,mulVec_neg,mulVec_add,mulVec_smul,
    intertwine P hA,intertwine P hM]

section
variable (f : Flow A₁ M₁ 1) (g : Flow A₂ M₂ 1) (ha₂ : A₂ᵀ = -A₂) (hm₂ : M₂ᵀ = M₂)
  (hA : P * A₁ = A₂ * P) (hM : P * M₁ = M₂ * P)
include ha₂ hm₂ hA hM

/-- Projecting initial data commutes with evolution in complex time. -/
theorem project_flow (t : ℂ) (x : V ι) :
    project P (f.Y t x) = g.Y t (project P x) := by
  have h (s : ℂ) : HasDerivAt (fun r => project P (f.Y r x))
      (rhs A₂ M₂ 1 s (project P (f.Y s x))) s := by
    rw [← project_rhs P hA hM]
    exact (project P).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (f.ode s x)
  simpa only [f.initial,LinearMap.id_apply] using (g.evolve ha₂ hm₂ (by simp) h t).symm

theorem project_physical (t : ℝ) (x : V ι) :
    project P (f.physical x t) = g.physical (project P x) t := by
  rw [Flow.physical,Flow.physical,map_smul,project_flow P f g ha₂ hm₂ hA hM]

theorem project_qr (z : ℂ) (x : V ι) :
    P.map ofReal *ᵥ f.q x z = g.q (project P x) z ∧
    P.map ofReal *ᵥ f.r x z = g.r (project P x) z := by
  simp only [Flow.q,Flow.r,← project_flow P f g ha₂ hm₂ hA hM]
  simp only [project_apply,mulVec_smul,mulVec_sub,and_self]

end

/-- A projected incoming column is a combination of the incoming
columns of the target system. Its coefficients may all vanish. -/
theorem project_span (full : Vacuum A₁ M₁ 1) (small : Vacuum A₂ M₂ 1)
    (ha₂ : A₂ᵀ = -A₂) (hm₂ : M₂ᵀ = M₂)
    (hA : P * A₁ = A₂ * P) (hM : P * M₁ = M₂ * P) (i : ι) :
    ∃ c : κ → ℂ, project P (full.u i) = ∑ j, c j • small.u j := by
  apply (AppB.decay_iff_span small ha₂ hm₂ (by simp) _).mp
  obtain ⟨hq,hr⟩ := full.fall i 1
  rw [one_smul] at hq hr
  have hc := (P.map ofReal).mulVecLin.continuous_of_finiteDimensional.tendsto 0
  rw [map_zero] at hc
  have he := project_qr P full.f small.f ha₂ hm₂ hA hM
  exact ⟨(hc.comp hq).congr fun y => (he (y*I) (full.u i)).1,
    (hc.comp hr).congr fun y => (he (y*I) (full.u i)).2⟩

end Nilpotent.Check
