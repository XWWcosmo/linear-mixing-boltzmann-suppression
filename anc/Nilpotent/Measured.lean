import Nilpotent.ManyFock
import Nilpotent.Principle

/-! A single set of witnesses for the raw action, Wightman limit, decomposition
and bound. Units H=k=1. The physical clock coordinate is fixed before taking
a limit. The selected component is a field, with no unknown probe response. -/
noncomputable section
namespace Nilpotent.Paper
open Matrix Complex General General.Even Action Channels Reflection Filter Topology
open scoped ComplexConjugate
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {B m G : Matrix ι ι ℝ} {μ : ℝ}
local notation "A₀" => Action.A B
local notation "M₀" => massShift B m

theorem general (hm : mᵀ = m) (hg : G.PosDef)
    (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A₀ M₀ (b j))
    (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)
    (k : κ) (hk : s k = 3/2) (hs : ∀ j, j ≠ k → (s j).re < 3/2)
    (clock : ι) (hc : (b k).1 clock = 1)
    (j : κ) (hμ : 0 < μ) (hj : s j = I*μ)
    (simple : ∀ l r, s l = -I*μ → s r = -I*μ → l=r) :
    ∃ (v : Vacuum A₀ M₀ G) (r : Result v μ (b k) (b j)),
      (∀ i, ∃! x, BD v.f v.d v.ν v.L v.U i x) ∧
      (∀ (i : ι) (P : ℂ →L[ℝ] ℝ) (t : ℝ), rawEL (volume 1) (fun _ => B) (fullMass m G)
        (physicalField (v.f.projected P (v.u i)))
        (physicalVelocity A₀ (v.f.projected P (v.u i))) t) ∧
      (∀ i j, Tendsto (fun t => Many.field (Many.qrow v i t) (Many.field (Many.qrow v j t)
        Many.vac) 0) atTop (𝓝 (if i=j then 1/(2*(v.d i:ℂ)) else 0))) ∧
      (let φ := Many.row v clock
       let P := fun t => Many.field (φ t) (Many.field (φ t) Many.vac) 0
       let K := mix r.c v.u
       let F := cseries (I*μ) r.w 0
       let a := innerRow r.c (proj F v.u r.ε)
       let d := innerRow r.c (dual F v.u r.ε)
       Tendsto P atTop (𝓝 (mass r.c : ℂ)) ∧
       (∀ l t, Tendsto (fun u => Many.field (φ u) (Many.field (Many.row v l t) Many.vac) 0 / P u)
          atTop (𝓝 ((v.f.physical K t).1 l / (mass r.c : ℂ)))) ∧
       (∃ (w : κ → ℕ → V ι) (c : κ → ℂ),
          (∀ l, w l 0 = b l ∧ Rec 1 (s l) (mainOp A₀ M₀) (smallOp G) (w l)) ∧
          (∀ l, s l = I*μ ∨ s l = -I*μ → c l = 0) ∧
          ∀ t : ℂ, v.f.Y t K = a • v.f.Y t F + d • v.f.Y t (star F) +
            ∑ l, c l • cseries (s l) (w l) t) ∧
       (singularShift r.S ≤ μ → ∀ l : ι,
          ‖(r.w 0).1 l * a‖^2 / mass r.c ≤
          ‖(r.w 0).1 l‖^2 * (2 * Real.sinh (Real.pi * singularShift r.S)^2 /
            Real.sinh (2*Real.pi*μ)))) := by
  have ha := Action.anti B
  have hM := massShift_symm B hm
  have ht : Gᵀ = G := by simpa using hg.isHermitian.eq
  obtain ⟨v,⟨r⟩⟩ := multifield ha hM hg b he h k hk hs j hμ hj simple
  refine ⟨v,r,v.one ha hM ht,fun i P t => (original_iff B hm ht _ _ _).mpr
    (v.f.physical_el ha hM ht P (v.u i) t),Many.uv v,
    (Many.late v r clock hc).1,Many.mixed ha hM ht r clock hc,?_,
    fun hi l => Many.physical_bound r _ hi⟩
  exact (v.f.projections ha hM ht b he h j hj simple r.oscillator r.norm r.sign r.c v.u).2
end Nilpotent.Paper
