import Nilpotent.AppMomentum
import Nilpotent.PairFamily
import Nilpotent.Rescale

/-! Appendix C in H = k = 1 units. The late endpoint is the one-sided
limit of the real clock projection of the field. Opposite momenta have
independent oscillator labels, with the momentum delta removed. All
operator limits below are pointwise on joint occupation coefficients. -/
noncomputable section
namespace Nilpotent.CheckClock
open General General.Even Channels Many Momentum Complex Matrix Filter
open scoped Topology ComplexConjugate

section
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ} (g : Flow A M G)

/-- Remove the velocity shift from the rescaled phase space. -/
def unshift : V ι →ₗ[ℂ] V ι :=
  let p := LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)
  let q := LinearMap.snd ℂ (ι → ℂ) (ι → ℂ)
  p.prod (q - (3/2:ℂ) • p)

def data (x : V ι) (z : ℝ) := unshift (g.physical x (-Real.log z))

theorem covariant (x : V ι) (t : ℝ) :
    HasDerivAt (fun s => (g.physical x s).1)
      ((unshift (g.physical x t)).2 - A.map ofReal *ᵥ (g.physical x t).1) t := by
  have h : HasDerivAt (fun s : ℝ => (g.Y s x).1) (rhs A M G t (g.Y t x)).1 t :=
    (ContinuousLinearMap.fst ℝ (ι → ℂ) (ι → ℂ)).hasFDerivAt.comp_hasDerivAt t (g.real_time x t)
  apply (((hasDerivAt_id' t).ofReal_comp.const_mul (-3/2:ℂ)).cexp.fun_smul h).congr_deriv
  change _ = (g.physical x t).2 - (3/2:ℂ) • (g.physical x t).1 - A.map ofReal *ᵥ (g.physical x t).1
  simp only [rhs,Flow.physical,Prod.smul_fst,Prod.smul_snd,mulVec_smul,ofReal_one]
  module

/-- In physical variables the conserved denominator includes a³ = z⁻³. -/
theorem pairing (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    (P C : V ι) {z : ℝ} (hz : 0 < z) :
    W (data g P z) (data g C z) / (z:ℂ)^3 = W P C := by
  have eq (x y : V ι) : W (unshift x) (unshift y) = W x y := by
    change x.1 ⬝ᵥ (y.2 - (3/2:ℂ) • y.1) - (x.2 - (3/2:ℂ) • x.1) ⬝ᵥ y.1 = W x y
    rw [W,dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct]
    ring
  rw [data,data,eq,Flow.physical,Flow.physical,W_smul,g.preserve ha hm hg,← exp_add]
  have h : exp ((-3/2:ℂ)*↑(-Real.log z) + (-3/2:ℂ)*↑(-Real.log z)) = (z:ℂ)^3 := by
    rw [ofReal_neg,show (-3/2:ℂ)*(-↑(Real.log z)) + (-3/2:ℂ)*(-↑(Real.log z)) =
      ↑(3:ℕ)*↑(Real.log z) by push_cast; ring,exp_nat_mul,← ofReal_exp,Real.exp_log hz]
  rw [h,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (ofReal_ne_zero.mpr hz.ne'))]

def clock (e : ι → ℝ) (x : V ι) (z : ℝ) :=
  (fun j => (e j:ℂ)) ⬝ᵥ (data g x z).1

private theorem decay {x : V ι} (h : Tendsto (data g x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (g.physical x) atTop (𝓝 0) := by
  have hz : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,
      Eventually.of_forall fun _ => Real.exp_pos _⟩
  let r := fun y : V ι => (y.1, y.2 + (3/2:ℂ) • y.1)
  have hr : Continuous r := by unfold r; fun_prop
  have hn := (hr.tendsto _).comp (h.comp hz)
  rw [show r 0 = 0 by simp [r]] at hn
  apply hn.congr
  intro t
  simp only [Function.comp_apply,data,Real.log_exp,neg_neg]
  change ((g.physical x t).1, (g.physical x t).2 - (3/2:ℂ) • (g.physical x t).1 +
    (3/2:ℂ) • (g.physical x t).1) = g.physical x t
  rw [sub_add_cancel]

private theorem clock_limit {e : ι → ℝ} {x C : V ι} {a : ℂ}
    (h₀ : Tendsto (clock g e C) (𝓝[>] 0) (𝓝 1))
    (hd : Tendsto (data g (x - a • C)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (clock g e x) (𝓝[>] 0) (𝓝 a) := by
  let read := fun y : V ι => (fun j => (e j:ℂ)) ⬝ᵥ y.1
  have hr : Continuous read := by unfold read dotProduct; fun_prop
  have h := ((hr.tendsto _).comp hd).add (h₀.const_mul a)
  rw [show read 0 = 0 by simp [read],zero_add,mul_one] at h
  apply h.congr
  intro z
  change clock g e (x - a • C) z + a * clock g e C z = _
  simp only [clock,data,unshift,LinearMap.prod_apply,Flow.physical,
    map_sub,map_smul,Prod.smul_fst,Prod.fst_sub,smul_sub,dotProduct_sub,dotProduct_smul,
    smul_eq_mul]
  ring

variable [DecidableEq ι]

private theorem plus_continuous (f : States ι) :
    Continuous (fun a : ι → ℂ => plus a (star a) f) := by
  apply continuous_pi
  intro n
  simp only [plus_apply,Pi.star_apply]
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).mul continuous_const).add
    ((continuous_apply i).star.mul continuous_const)

private theorem comm_continuous (b : ι → ℂ) (f : States ι) :
    Continuous (fun a : ι → ℂ => plus a (star a) (minus b (star b) f) -
      minus b (star b) (plus a (star a) f)) := by
  simp only [Momentum.opposite,Pi.star_apply]
  exact ((continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i).star)).smul
    continuous_const

/-- The actual endpoint limit determines the clock row. The same row
gives the time-slice and plane-wave commutators, including the limit of
the commutator before replacing the clock by its frozen value. -/
theorem at_time (v : Vacuum A M G) (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    {p : ℕ → V ι} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p) (hn : p 0 ≠ 0)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    {C : V ι} (hc : star C = C) (e : ι → ℝ)
    (h₀ : Tendsto (clock v.f e C) (𝓝[>] 0) (𝓝 1))
    (hd : ∀ i, ∃ a : ℂ, Tendsto (data v.f (v.u i - a • C)) (𝓝[>] 0) (𝓝 0))
    (L : V ι →ₗ[ℂ] ℂ) (hr : ∀ x, L (star x) = conj (L x))
    {z : ℝ} (hz : 0 < z) (f : States ι) :
    let P := cseries (-3/2) p 0
    let a := fun i => W P (v.u i) / W P C
    let row := fun s i => clock v.f e (v.u i) s
    let b := fun i => L (data v.f (v.u i) z)
    let value := -I * L (data v.f P z) / W P C
    W P C ≠ 0 ∧ W (data v.f P z) (data v.f C z) / (z:ℂ)^3 = W P C ∧
    Tendsto row (𝓝[>] 0) (𝓝 a) ∧
    Tendsto (fun s => plus (row s) (star (row s)) f) (𝓝[>] 0) (𝓝 (plus a (star a) f)) ∧
    (∀ w : State ι, field a (field b w) - field b (field a w) = value • w) ∧
    plus a (star a) (minus b (star b) f) - minus b (star b) (plus a (star a) f) = value • f ∧
    Tendsto (fun s => plus (row s) (star (row s)) (minus b (star b) f) -
      minus b (star b) (plus (row s) (star (row s)) f)) (𝓝[>] 0) (𝓝 (value • f)) := by
  intro P a row b value
  obtain ⟨hx,hy⟩ := v.symplectic ha hm hg
  choose d hd₀ using hd
  have hd' := fun i => decay v.f (hd₀ i)
  have hY (i : ι) : W P (v.u i - d i • C) = 0 := by
    simpa [W] using v.f.freeze_pair ha hm hg hp (hd' i)
  have hP : P ≠ 0 := v.f.mode_ne ha hm hg hp hn
  obtain ⟨hne,he⟩ := AppC.clock_row v.u hx hy hpr hP d hY
  have heq : d = a := he
  have hrow : Tendsto row (𝓝[>] 0) (𝓝 a) := by
    rw [← heq]
    exact tendsto_pi_nhds.mpr fun i => clock_limit v.f h₀ (hd₀ i)
  let D := L.comp (unshift (ι:=ι))
  have hD (x : V ι) : D (star x) = conj (D x) := by
    have h : unshift (star x) = star (unshift x) := by
      ext j <;> simp [unshift]
    rw [LinearMap.comp_apply,h,hr]
    rfl
  let t := -Real.log z
  let R := (exp ((-3/2:ℂ)*t)) • (D.comp (v.f.Y t))
  have hR (x : V ι) : R x = L (data v.f x z) := by
    simp [R,D,t,data,Flow.physical]
  have hr' (x : V ι) : R (star x) = conj (R x) := by
    simp only [R,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,
      v.f.reality ha hm hg,conj_ofReal,hD,map_mul,← exp_conj,map_div₀,map_neg,map_ofNat]
  have hop : plus a (star a) (minus b (star b) f) - minus b (star b) (plus a (star a) f)
      = value • f := by
    have h := Momentum.clock_probe v.u hx hy hpr hP hc d hY R hr' f
    simpa only [heq,hR] using h
  refine ⟨hne,pairing v.f ha hm hg P C hz,hrow,(plus_continuous f).tendsto _ |>.comp hrow,
    ?_,hop,?_⟩
  · intro w
    rw [← heq]
    exact (AppC.operator_at_time v.f ha hm hg v.u hx hy hp hn hpr hc d hd' D hD t w).2
  rw [← hop]
  exact ((comm_continuous b f).tendsto _).comp hrow

end

open PairFamily

/-- In the two-field family, the equations alone supply the normalized
frozen solution and its decaying partner. This includes unequal speeds. -/
theorem two_fields (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) {G : Mat} (hG : G.PosDef) :
    ∃ (v : Vacuum (A ρ) (M ρ μ) G) (p : ℕ → V (Fin 2)) (C : V (Fin 2)),
      let P := cseries (-3/2) p 0
      let row := fun s i => clock v.f ![1,0] (v.u i) s
      Rec 1 (-3/2) (mainOp (A ρ) (M ρ μ)) (smallOp G) p ∧ p 0 = mode ρ μ 1 ∧ p 0 ≠ 0 ∧
      star P = P ∧ star C = C ∧ Tendsto (clock v.f ![1,0] C) (𝓝[>] 0) (𝓝 1) ∧
      (∀ i, ∃ a : ℂ, Tendsto (data v.f (v.u i - a • C)) (𝓝[>] 0) (𝓝 0)) ∧
      W P C = -3 * (4 * (μ:ℂ)^2 + 9) ∧ W P C ≠ 0 ∧
      ∀ (L : V (Fin 2) →ₗ[ℂ] ℂ), (∀ x, L (star x) = conj (L x)) →
        ∀ z : ℝ, 0 < z → ∀ f : States (Fin 2),
          let b := fun i => L (data v.f (v.u i) z)
          Tendsto (fun s => plus (row s) (star (row s)) (minus b (star b) f) -
            minus b (star b) (plus (row s) (star (row s)) f)) (𝓝[>] 0)
            (𝓝 ((-I * L (data v.f P z) / W P C) • f)) := by
  have ha : (A ρ)ᵀ = -A ρ := by rw [← skew]; exact Action.anti _
  have hm := herm ρ μ
  have hg : Gᵀ = G := by simpa using hG.isHermitian.eq
  obtain ⟨v,r,_⟩ := PairFamily.pair ρ hμ hG
  have nr := gap (basis ρ hμ) (spectral ρ hμ) (separation μ)
  obtain ⟨p,hp₀,hp⟩ := rec_exists (eigen ρ μ 1) (nr 1) (smallOp G)
  change Rec 1 (-3/2) _ _ p at hp
  have hn : p 0 ≠ 0 := by rw [hp₀]; exact nonzero _ _ _
  have hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0 := by
    apply real_partner hp _ (nr 1)
    rw [hp₀]
    ext i <;> fin_cases i <;> simp [mode]
  obtain ⟨q,hq₀,hq⟩ := rec_exists (eigen ρ μ 0) (nr 0) (smallOp G)
  change Rec 1 (3/2) _ _ q at hq
  let C := cseries (3/2) q 0
  have hc : star C = C := by
    have he : ∀ n, star (q n) = q n := by
      intro n
      induction n with
      | zero =>
        rw [hq₀]
        ext i <;> fin_cases i <;> simp [mode]
      | succ n ih =>
        have hs := congrArg star (hq.2 n)
        have e : star (freq 1 (3/2) (n+1)) = freq 1 (3/2) (n+1) := by simp [freq]
        rw [star_smul,e,star_add,real_main,real_small,ih] at hs
        apply sub_eq_zero.mp
        apply nr 0 n
        change freq 1 (3/2) _ • _ = _
        rw [smul_sub,map_sub,hs,hq.2,add_sub_add_right_eq_sub]
    unfold C
    rw [cseries,tsum_star]
    exact tsum_congr fun n => by simp [cterm,he]
  have ht : Tendsto (fun z : ℝ => -Real.log z) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hl := (v.f.clock_limit ha hm hg hq).comp ht
  rw [hq₀] at hl
  have h₀ : Tendsto (clock v.f ![1,0] C) (𝓝[>] 0) (𝓝 1) := by
    have h := ((show Continuous (fun x : V (Fin 2) => x.1 0) by fun_prop).tendsto _).comp hl
    change Tendsto (fun z => clock v.f ![1,0] C z) _ _
    simpa [clock,data,unshift,dotProduct,Fin.sum_univ_two,C,Function.comp_def,mode] using h
  have hd : ∀ i, ∃ a : ℂ, Tendsto (data v.f (v.u i - a • C)) (𝓝[>] 0) (𝓝 0) := by
    intro i
    refine ⟨r.c i,?_⟩
    have h := ((r.limit i).comp ht).sub (hl.const_smul (r.c i))
    rw [sub_self] at h
    have h' := ((unshift (ι:=Fin 2)).continuous_of_finiteDimensional.tendsto _).comp h
    rw [map_zero] at h'
    apply h'.congr
    intro z
    simp only [Function.comp_apply,data,C,Flow.physical,map_sub,map_smul,smul_sub]
    rw [smul_comm (r.c i)]
  have result := at_time v ha hm hg hp hn hpr hc ![1,0] h₀ hd
  have hW : W (cseries (-3/2) p 0) C = -3 * (4 * (μ:ℂ)^2 + 9) := by
    unfold C
    rw [v.f.freeze_pair ha hm hg hp (v.f.clock_limit ha hm hg hq),hp₀,hq₀]
    simp [W,mode,dotProduct,Fin.sum_univ_two]
    ring
  have hne : W (cseries (-3/2) p 0) C ≠ 0 := by
    rw [hW]
    have h : (4:ℝ) * μ^2 + 9 ≠ 0 := by positivity
    have h' := ofReal_ne_zero.mpr h
    push_cast at h'
    exact mul_ne_zero (by norm_num) h'
  refine ⟨v,p,C,hp,hp₀,hn,hpr,hc,h₀,hd,hW,hne,?_⟩
  exact fun L hr z hz f => (result L hr hz f).2.2.2.2.2.2

end Nilpotent.CheckClock
