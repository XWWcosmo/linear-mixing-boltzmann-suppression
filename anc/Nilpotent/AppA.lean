import Nilpotent.AppANorm
import Nilpotent.AppASum
import Nilpotent.AppAChord

/-! Appendix A. Consequences using the actual BD rows. For A.1 only the
selected heavy pair and clock partner are required. A.2 uses the full
late-time expansion specified in that subsection. -/
noncomputable section
namespace Nilpotent.AppA
open Complex Matrix General Reflection General.Even
open scoped ComplexConjugate Topology
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {S : Matrix ι ι ℂ}

theorem sectors (S : Matrix ι ι ℂ) (n : ι → ℂ) (f : ℝ → ℝ) :
    ∑ i, ‖coord S n i‖^2 * f (x S i) =
    ∑ t ∈ Finset.univ.image (x S), mass (Reflection.P S t n) * f t := by
  have hm (i : ι) (_ : i ∈ Finset.univ) : x S i ∈ Finset.univ.image (x S) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro t _
  rw [mass_coord S,Finset.sum_mul,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_P]
  by_cases h : x S i = t <;> simp [h]

theorem flat {n α β : ι → ℂ} {h : ℝ}
    (hinv : S.map star * S = 1) (hi : ∀ a, x S a ≤ 1)
    (hf : n = -T S n) (hb : β = (-Complex.I * (h : ℂ)) • T S α)
    (hs : innerRow n α = star (innerRow n β)) :
    innerRow n α = 0 := by
  have hv i : x S i = 1 :=
    le_antisymm (hi i) (by simpa using x_lower hinv hi zero_lt_one i)
  have he := selection hf hb hs
  simp only [hv,ofReal_one,mul_one,←Finset.mul_sum,←innerRow_coord] at he
  refine (mul_eq_zero.mp he).resolve_left ?_
  intro hzero
  simpa using congrArg Complex.re hzero

theorem overlap_and_sign [Nonempty ι] {n α β : ι → ℂ} {μ ε : ℝ}
    (hμ : 0 < μ) (he : singularShift S ≤ μ)
    (hinv : S.map star * S = 1)
    (hn : mass n = 1) (hf : n = -T S n)
    (hb : β = (-I * ↑(Real.exp (-(Real.pi*μ)))) • T S α)
    (hc : mass α - mass β = ε) (heps : ε = 1 ∨ ε = -1)
    (hs : innerRow n α = star (innerRow n β)) :
    ε = 1 ∧ ‖innerRow n α‖^2 ≤
      2 * Real.sinh (Real.pi*singularShift S)^2 / Real.sinh (2*Real.pi*μ) := by
  have hrow : mass α - mass β = 1 ∨ mass α - mass β = -1 := by rwa [hc]
  have hw : Real.exp (-(Real.pi*μ))^2 * Real.exp (Real.pi * (2*singularShift S)) ≤ 1 := by
    rw [sq,←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]
  refine ⟨hc.symm.trans (sign_positive (upper_spec S) hw hb hrow), ?_⟩
  simpa using Branches.bound 1 hμ he hinv (upper_spec S) hn hf hb hrow (by simpa using hs)

variable [Nonempty ι] {A M G : Matrix ι ι ℝ}
    (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    (u : ι → V ι)
    (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (hd : ∀ i, Filter.Tendsto (fun y => f.E ha hm hg (-Real.log y) (u i)) Filter.atTop (𝓝 0))
    {p : ℕ → V ι} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    (hr : mass (readout (cseries (-3/2) p 0) u) = 1)

include hu hu' hd hp hpr hr
theorem isolated_overlap {μ ε : ℝ} (hμ : 0 < μ) (he : ε = 1 ∨ ε = -1)
    {v : ℕ → V ι} (hv : Rec 1 (I*μ) (mainOp A M) (smallOp G) v)
    (hn : W (v 0) (star (v 0)) = -I*ε) :
    let r := readout (cseries (-3/2) p 0) u
    let a := proj (cseries (I*μ) v 0) u ε
    ∃ S : Matrix ι ι ℂ, reflects (fun i => f.E ha hm hg 0 (u i)) S ∧
      (singularShift S ≤ μ → ε = 1 ∧ ‖innerRow r a‖^2 ≤
        2 * Real.sinh (Real.pi*singularShift S)^2 / Real.sinh (2*Real.pi*μ)) := by
  obtain ⟨S,hs,hi,hf,hb,hc,hmix,_⟩ :=
    f.from_modes ha hm hg u hu hu' hd hμ he hv hn hp hpr hr
  exact ⟨S,hs,fun h => overlap_and_sign hμ h hi hr hf hb hc he hmix⟩

theorem sum_from_modes {μ ε : κ → ℝ} (hμ : ∀ j, 0 < μ j)
    (hi : Function.Injective μ) (he : ∀ j, ε j = 1 ∨ ε j = -1)
    {v : κ → ℕ → V ι} (hv : ∀ j, Rec 1 (I*μ j) (mainOp A M) (smallOp G) (v j))
    (hn : ∀ j, W (v j 0) (star (v j 0)) = -I*ε j)
    (C : V ι)
    (full : ∀ y : V ι, ∃ (e c : ℂ) (a b : κ → ℂ),
      y = e • C + late (cseries (-3/2) p 0) (fun j => cseries (I*μ j) (v j) 0) c a b) :
    let r := readout (cseries (-3/2) p 0) u
    let α := fun j => proj (cseries (I*μ j) (v j) 0) u (ε j)
    ∃ S : Matrix ι ι ℂ, reflects (fun i => f.E ha hm hg 0 (u i)) S ∧
      S.map star * S = 1 ∧
      (∑ j, ε j * (Real.sinh (2*Real.pi*μ j)/2) * ‖innerRow r (α j)‖^2) =
        ∑ i, ‖coord S r i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2 := by
  let E := f.E ha hm hg 0
  let P := cseries (-3/2) p 0
  let F := fun j => cseries (I*μ j) (v j) 0
  have hw := f.E_pair ha hm hg 0
  have hP := f.partner_phase ha hm hg hp hpr
  have hF (j) := f.heavy_phase ha hm hg (hv j)
  have ho : ∀ i j, W (E (u i)) (star (E (u j))) = 0 :=
    cross_zero _ _ (fun y _ i j => f.E_star ha hm hg (-Real.log y) (u i) (u j)) hd
  obtain ⟨S,hs,hinv⟩ := reflected_space E u hw hu hu' ho
  have hc : W P C ≠ 0 := by
    intro h
    have hz : P = 0 := by
      apply W_nondegenerate
      intro y
      obtain ⟨e,c,a,b,hy⟩ := full y
      have hf (j) : W P (F j) = 0 := isolated E hw (hμ j) hpr hP (hF j)
      have hfr (j) : W P (star (F j)) = 0 := by
        rw [show W P (star (F j)) = conj (W P (F j)) by
          rw [←W_star,show star P = P from hpr],hf,map_zero]
      rw [hy]
      change form P (e • C + late P F c a b) = 0
      rw [map_add,map_smul]
      change e*W P C + W P (late P F c a b) = 0
      simp [W_late,h,hf,hfr,W_self]
    change mass (readout P u) = 1 at hr
    simp [hz,mass,readout,W] at hr
  exact ⟨S,hs,hinv,sum_rule E hw hμ hF hi
    (fun j => (f.normalization ha hm hg (hv j)).trans (hn j)) he hpr hP hc full hu hu' hs hinv⟩

end Nilpotent.AppA
