import Nilpotent.Normal
import Nilpotent.Transport

/-! Existence and uniqueness of data specified at the positive real end of a
finite-channel normal form. In particular, the limiting amplitudes retain
all initial data, even when propagation speeds coincide. -/
noncomputable section
namespace Nilpotent.Normal
open Complex Filter Matrix
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d ν : ι → ℝ} {B C : Matrix ι ι ℂ} {x : ℂ → ι → ℂ} {p : ι → ℂ}

def asym (d ν : ι → ℝ) (B : Matrix ι ι ℂ) (x : ℂ → ι → ℂ) (p : ι → ℂ) :=
  Tendsto (fun t : ℝ => Y d ν B 0 x t) atTop (𝓝 p)

private def g (d ν : ι → ℝ) (B : Matrix ι ι ℂ) (x : ℂ → ι → ℂ) (t : ℝ) :=
  Y d ν B 0 x ↑(t + radius d B)

private lemma shift_estimate (hb : block d ν B) (hx : Sol d B C x) (t : ℝ) (ht : 1 ≤ t) :
    HasDerivAt (g d ν B x) (deriv (g d ν B x) t) t ∧
      ‖deriv (g d ν B x) t‖ ≤ control d ν B C 0 / t^2 * ‖g d ν B x t‖ := by
  have ha := radius_ge_one d B
  have hk : 0 < t+radius d B := by linarith
  have hn : ‖(↑(t+radius d B) : ℂ)‖ = t+radius d B := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos hk]
  have hs : -I*(↑(t+radius d B):ℂ) ∈ slitPlane := by
    simp [mem_slitPlane_iff]; linarith
  obtain ⟨v,dv,hv⟩ := estimate hb hx 0 hs (by rw [hn]; linarith) (H:=0) (by simp)
  have e : HasDerivAt (g d ν B x) v t := by
    simpa only [ofReal_one,one_smul] using!
      dv.scomp_of_eq t (((hasDerivAt_id' t).add_const (radius d B)).ofReal_comp) rfl
  rw [e.deriv]
  rw [hn] at hv
  refine ⟨e,hv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have := control_nonneg d ν B C 0
  have : 0 < t := by linarith
  exact div_le_div_of_nonneg_left (control_nonneg _ _ _ _ _) (by positivity) (by gcongr; linarith)

theorem real_limit (hb : block d ν B) (hx : Sol d B C x) : ∃ p, asym d ν B x p := by
  obtain ⟨p,hp,_⟩ := Transport.tail_limit (control_nonneg d ν B C 0)
    (fun t ht => (shift_estimate hb hx t ht).1) (fun t ht => (shift_estimate hb hx t ht).2)
  refine ⟨p,?_⟩
  have h := hp.comp (tendsto_atTop_add_const_right (atTop : Filter ℝ) (-radius d B) tendsto_id)
  simpa [Function.comp_def,g,asym] using h

theorem terminal_zero (hb : block d ν B) (hx : Sol d B C x) (hp : asym d ν B x 0) :
    ∃ t : ℝ, 0 < t ∧ x t = 0 := by
  have h : Tendsto (g d ν B x) atTop (𝓝 0) :=
    hp.comp (tendsto_atTop_add_const_right (atTop : Filter ℝ) (radius d B) tendsto_id)
  have hu := control_nonneg d ν B C 0
  have hs := Transport.tail_zero hu (fun t ht => (shift_estimate hb hx t ht).1)
    (fun t ht => (shift_estimate hb hx t ht).2) h _ le_rfl
  let t := 1 + 2*control d ν B C 0 + radius d B
  have ht : 0 < t := by unfold t; linarith [radius_ge_one d B]
  refine ⟨t,ht,?_⟩
  have hn : radius d B ≤ ‖(t:ℂ)‖ := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos ht]
    unfold t; linarith
  have u := recover d ν B 0 x hn (H:=0) (by simp)
  change Y d ν B 0 x t = 0 at hs
  simpa [hs] using u

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem exists_unique (X : ℂ → E →ₗ[ℂ] (ι → ℂ)) (hd : Module.finrank ℂ E = Fintype.card ι)
    (hb : block d ν B) (hx : ∀ x, Sol d B C (fun z => X z x))
    (hi : ∀ t : ℝ, 0 < t → Function.Injective (X t)) (p : ι → ℂ) :
    ∃! x, asym d ν B (fun z => X z x) p := by
  choose F hF using fun x => real_limit hb (hx x)
  let L : E →ₗ[ℂ] (ι → ℂ) := {
    toFun := F
    map_add' := by
      intro x y
      apply tendsto_nhds_unique (hF (x+y))
      apply ((hF x).add (hF y)).congr
      intro t
      funext i
      simp [Y,T,mulVec_add]
      ring
    map_smul' := by
      intro a x
      apply tendsto_nhds_unique (hF (a • x))
      apply ((hF x).const_smul a).congr
      intro t
      funext i
      simp [Y,T,mulVec_smul]
      ring }
  have hl : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x e
    change F x = 0 at e
    have h := hF x
    rw [e] at h
    obtain ⟨t,ht,he⟩ := terminal_zero hb (hx x) h
    exact hi t ht (he.trans (map_zero _).symm)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hd.trans (Module.finrank_pi ℂ).symm)).mp hl
  obtain ⟨x,hx'⟩ := hs p
  refine ⟨x,?_,fun y hy => hl ((tendsto_nhds_unique (hF y) hy).trans hx'.symm)⟩
  rw [← hx']
  exact hF x

omit [DecidableEq ι] in
theorem expand (ha : asym d ν B x p) (i : ι) :
    Tendsto (fun t : ℝ => x t i - exp (I*d i*t-I*ν i*Incoming.τ t) * p i) atTop (𝓝 0) := by
  have hi := tendsto_pi_nhds.mp ha i
  have hu := (hi.sub_const (p i)).norm
  rw [sub_self, norm_zero] at hu
  have hw := tendsto_inv_atTop_zero.mul
    ((ha.norm.const_mul (2*Real.exp (margin d ν 0))).const_mul ‖op (K d B)‖)
  rw [zero_mul] at hw
  have bound := hu.add hw
  rw [zero_add] at bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ bound
  filter_upwards [eventually_ge_atTop (radius d B)] with t ht
  have h : 0 < t := lt_of_lt_of_le zero_lt_one ((radius_ge_one d B).trans ht)
  have hr : radius d B ≤ ‖(t:ℂ)‖ := by rwa [norm_real, Real.norm_eq_abs, abs_of_pos h]
  let a := I*d i*t-I*ν i*Incoming.τ t
  have hs : ‖exp a‖ = 1 := by
    rw [norm_exp]
    simp [a, Incoming.τpos h]
  have hy : exp a * Y d ν B 0 x t i = T d B t (x t) i := by
    rw [Y, mul_zero, neg_zero, ofReal_zero,exp_zero,one_mul,← mul_assoc,← exp_add,
        show a + (-I*d i*t+I*ν i*Incoming.τ t) = 0 by unfold a; ring, exp_zero,one_mul]
  have he : x t i - exp a*p i = exp a * (Y d ν B 0 x t i - p i) -
      (t:ℂ)⁻¹ * (K d B *ᵥ x t) i := by
    rw [mul_sub,hy,T,Pi.add_apply, Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,hs,one_mul,norm_mul,norm_inv,norm_real,Real.norm_eq_abs, abs_of_pos h]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((norm_le_pi_norm _ i).trans (op_le _ _)).trans
    (mul_le_mul_of_nonneg_left (recover d ν B 0 x hr (H:=0) (by simp)) (norm_nonneg _))

end Nilpotent.Normal
