import Nilpotent.AppA
import Nilpotent.RespFull

/-! Sign, amplitude and saturation for one pair. No inequality between μ
and the singular shift occurs in this identity. -/
noncomputable section
namespace Nilpotent.AppA
open Complex Matrix Reflection General General.Even
open scoped ComplexConjugate Topology
local notation "J" => Fin 2

theorem two_product (S : Matrix J J ℂ) (hinv : S.map star * S = 1) :
    x S 0 * x S 1 = 1 := by
  have h : (S*Sᴴ).det = 1 := by
    have h0 : Sᴴ = (S.map star)ᵀ := by ext; simp
    rw [h0, det_mul, det_transpose, ←det_mul, mul_eq_one_comm.mp hinv,det_one]
  rw [(gram S).det_eq_prod_eigenvalues, Fin.prod_univ_two] at h
  apply Complex.ofReal_injective
  rw [ofReal_mul,ofReal_one]
  exact h

theorem two_mean (S : Matrix J J ℂ) (hinv : S.map star * S = 1)
    {n : J → ℂ} (hn : mass n = 1) :
    1 ≤ Real.sqrt (upper S) ∧
    ∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2 =
      Real.sinh (Real.log (Real.sqrt (upper S)))^2 := by
  have h1 := x_positive hinv 0
  have h2 := x_positive hinv 1
  have hp := two_product S hinv
  have hu : 1 ≤ upper S := by
    have h0 : x S 0 ≤ upper S := Finset.le_sup' _ (Finset.mem_univ _)
    have h1' : x S 1 ≤ upper S := Finset.le_sup' _ (Finset.mem_univ _)
    by_contra! hlt
    have hlt' := (mul_lt_of_lt_one_right h1 (h1'.trans_lt hlt)).trans (h0.trans_lt hlt)
    exact hp.not_lt hlt'
  refine ⟨by simpa using Real.sqrt_le_sqrt hu,?_⟩
  have ht : x S 1 = 1/(x S 0) := (eq_div_iff h1.ne').mpr (by rw [mul_comm,hp])
  have hw : Real.sinh (Real.log (Real.sqrt (x S 1)))^2 =
      Real.sinh (Real.log (Real.sqrt (x S 0)))^2 := by
    rw [ht,one_div,Real.sqrt_inv,Real.log_inv,Real.sinh_neg,neg_sq]
  rw [Fin.sum_univ_two,hw,←add_mul]
  have hd := (mass_coord S n).symm.trans hn
  rw [Fin.sum_univ_two] at hd
  rw [hd,one_mul]
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x S)
  rw [upper,he]
  fin_cases i
  · rfl
  · exact hw.symm

variable {A M G : Matrix J J ℝ}
/-- A.2, one-pair specialization. The leading conjugate entropy component
is y. Its shift-frame normalization reduces to μ times its squared modulus
by the zero clock momentum identity Response.clock_drops. -/
theorem pair_from_modes (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    (u : J → V J)
    (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (hd : ∀ i, Filter.Tendsto (fun y => f.E ha hm hg (-Real.log y) (u i)) Filter.atTop (𝓝 0))
    {p : ℕ → V J} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    (hr : mass (readout (cseries (-3/2) p 0) u) = 1)
    {μ ε : ℝ} (hμ : 0 < μ) (he : ε = 1 ∨ ε = -1)
    {v : ℕ → V J} (hv : Rec 1 (I*μ) (mainOp A M) (smallOp G) v)
    (hn : W (v 0) (star (v 0)) = -I*ε)
    (C : V J)
    (full : ∀ w : V J, ∃ (e c a b : ℂ), w =
      e • C + (c • cseries (-3/2) p 0 + a • cseries (I*μ) v 0 +
        b • star (cseries (I*μ) v 0)))
    (y : Unit → ℂ) (hy : Response.form μ 0 y = ↑ε) :
    let n := readout (cseries (-3/2) p 0) u
    let a := proj (cseries (I*μ) v 0) u ε
    let b := dual (cseries (I*μ) v 0) u ε
    ∃ S : Matrix J J ℂ, reflects (fun i => f.E ha hm hg 0 (u i)) S ∧
      let s := Real.sqrt (upper S)
      1 ≤ s ∧ ε = 1 ∧
      (Real.sinh (2*Real.pi*μ)/2 * ‖innerRow n a‖^2 = Real.sinh (Real.log s)^2) ∧
      ‖conj (y ()) * innerRow n a‖^2 = ‖y () * innerRow n b‖^2 ∧
      ‖conj (y ()) * innerRow n a‖^2 = (s-1/s)^2/(2*μ*Real.sinh (2*Real.pi*μ)) := by
  intro n a b
  have hf (w : V J) : ∃ (e c : ℂ) (a b : Unit → ℂ),
      w = e • C + late (cseries (-3/2) p 0) (fun _ => cseries (I*μ) v 0) c a b := by
    obtain ⟨e,c,a,b,ht⟩ := full w
    exact ⟨e,c,fun _ => a,fun _ => b,by simpa [late] using ht⟩
  obtain ⟨S,hs,hinv,hsum⟩ :=
    sum_from_modes (κ:=Unit) (μ:=fun _ => μ) (ε:=fun _ => ε) (v:=fun _ => v)
      f ha hm hg u hu hu' hd hp hpr hr (fun _ => hμ)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => he) (fun _ => hv) (fun _ => hn) C hf
  let s := Real.sqrt (upper S)
  have hnum : μ * ‖y ()‖^2 = ε := by
    apply Complex.ofReal_injective
    rw [←hy]
    simp [Response.form, dotProduct, ←Complex.normSq_eq_norm_sq,
      ←Complex.mul_conj, mul_left_comm,mul_comm,mul_assoc]
  have ep : ε = 1 := he.resolve_right (by
    intro he';linarith [mul_nonneg hμ.le (sq_nonneg ‖y ()‖)])
  have hab : innerRow n a = star (innerRow n b) :=
    (canonical u hu hu' (cseries (-3/2) p 0) (cseries (I*μ) v 0) ε hpr
      (isolated _ (f.E_pair ha hm hg 0) hμ hpr (f.partner_phase ha hm hg hp hpr)
        (f.heavy_phase ha hm hg hv)) he ((f.normalization ha hm hg hv).trans hn)).2
  obtain ⟨h1,ht⟩ := two_mean S hinv hr
  rw [ht] at hsum
  have hc : Real.sinh (2 * Real.pi * μ) / 2 * ‖innerRow n a‖ ^ 2 =
      Real.sinh (Real.log s)^2 := by
    rw [Fintype.sum_unique] at hsum
    change ε * (Real.sinh (2*Real.pi*μ)/2) * ‖innerRow n a‖^2 = _ at hsum
    rw [ep,one_mul] at hsum
    exact hsum
  refine ⟨S,hs,h1,ep,hc,?_,?_⟩
  · rw [hab,norm_mul,norm_mul,norm_conj,norm_star]
  rw [norm_mul,norm_conj]
  exact Response.pair_residue hμ (zero_lt_one.trans_le h1)
    ((eq_div_iff hμ.ne').mpr (by rw [mul_comm,hnum,ep])) hc

section Energy
variable {ι : Type*} [Fintype ι]
open Response

private theorem split_energy {D : Matrix ι ι ℝ} (hd : Dᵀ = D) (x v : ι → ℂ) :
    star v ⬝ᵥ v + star x ⬝ᵥ D.map ofReal *ᵥ x =
    (↑(energy D (R x) (R v) + energy D (Response.J x) (Response.J v)) : ℂ) := by
  have h : R x ⬝ᵥ D *ᵥ Response.J x = Response.J x ⬝ᵥ D *ᵥ R x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hd, dotProduct_comm]
  rw [row_complex,row_complex,
    show R (D.map ofReal *ᵥ x) = D *ᵥ R x by funext i;exact re_mv _ _ _,
    show Response.J (D.map ofReal *ᵥ x) = D *ᵥ Response.J x by funext i;exact im_mv _ _ _,
    h, dotProduct_comm (Response.J v) (R v),sub_self,sub_self]
  unfold energy
  push_cast
  ring

theorem complex_conserved {B D : Matrix ι ι ℝ} (ha : Bᵀ = -B) (hd : Dᵀ = D)
    (x v : ℝ → ι → ℂ) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v ((-2:ℂ) • (B.map ofReal *ᵥ v t) - D.map ofReal *ᵥ x t) t)
    (t u : ℝ) :
    star (v t) ⬝ᵥ v t + star (x t) ⬝ᵥ D.map ofReal *ᵥ x t =
    star (v u) ⬝ᵥ v u + star (x u) ⬝ᵥ D.map ofReal *ᵥ x u := by
  rw [split_energy hd,split_energy hd]
  have hr := conserved ha hd (fun t => R (x t)) (fun t => R (v t))
    (fun t => hasDerivAt_pi.mpr fun i =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hx t) i))
    (fun t => hasDerivAt_pi.mpr fun i => by
      apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mp (hv t) i)).congr_deriv
      simp [Response.re_mv,Complex.mul_re]) t u
  have hi := conserved ha hd (fun t => Response.J (x t)) (fun t => Response.J (v t))
    (fun t => hasDerivAt_pi.mpr fun i =>
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hx t) i))
    (fun t => hasDerivAt_pi.mpr fun i => by
      apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_pi.mp (hv t) i)).congr_deriv
      simp [Response.im_mv,Complex.mul_im]) t u
  rw [hr,hi]
end Energy

end Nilpotent.AppA
