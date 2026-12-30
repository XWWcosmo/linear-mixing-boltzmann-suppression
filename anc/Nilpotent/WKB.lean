import Nilpotent.Stability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-!
# Section 2.4. A two-term incoming trial function

Take the orthonormal gradient eigenbasis. Write K=A*/H and U=M²/H²-2I in
(2.12). The residual identities are exact on the positive real axis.
No assertion of exact asymptotic boundary matching is implicit in this file.
-/
noncomputable section
namespace Nilpotent.WKB
open Matrix Complex Filter Topology
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι]
local notation "V" => ι → ℂ
local notation "Mat" => Matrix ι ι ℂ

def phase (c : ℝ) (s : ℂ) (z : ℝ) := exp (I*c*z + s*↑(Real.log z))
def mono (c : ℝ) (s : ℂ) (v : V) (z : ℝ) := phase c s z • v

theorem phase_shift (c : ℝ) (s : ℂ) {z : ℝ} (hz : 0 < z) :
    phase c (s-1) z = (z : ℂ)⁻¹ * phase c s z := by
  unfold phase
  rw [show I*c*z + (s-1)*↑(Real.log z) = -↑(Real.log z) + (I*c*z + s*↑(Real.log z)) by ring,
    exp_add, exp_neg, ← ofReal_exp, Real.exp_log hz]

theorem phase_deriv (c : ℝ) (s : ℂ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (phase c s) (phase c s z * (I*c) + phase c (s-1) z * s) z := by
  apply ((((hasDerivAt_id' z).ofReal_comp.const_mul (I*c)).fun_add
    ((Real.hasDerivAt_log hz.ne').ofReal_comp.const_mul s)).cexp).congr_deriv
  rw [phase_shift c s hz, ofReal_inv, ofReal_one]
  unfold phase
  ring

def D (K : Mat) (f : ℝ → V) (z : ℝ) := deriv f z - (z:ℂ)⁻¹ • K *ᵥ f z
def ode (K G U : Mat) (f : ℝ → V) (z : ℝ) :=
  D K (D K f) z + G *ᵥ f z + ((z:ℂ)⁻¹)^2 • U *ᵥ f z

def cov (K : Mat) (f g : ℝ → V) : Prop :=
  ∀ z : ℝ, 0 < z → HasDerivAt f (g z + (z:ℂ)⁻¹ • K *ᵥ f z) z

variable {K : Matrix ι ι ℂ} {f g p q : ℝ → ι → ℂ}

theorem cov.add (hf : cov K f g) (hp : cov K p q) : cov K (f+p) (g+q) := by
  intro z hz
  apply ((hf z hz).add (hp z hz)).congr_deriv
  rw [Pi.add_apply, Pi.add_apply, mulVec_add, smul_add]
  abel

theorem cov.eq (hf : cov K f g) {z : ℝ} (hz : 0 < z) : D K f z = g z := by
  rw [D, (hf z hz).deriv, add_sub_cancel_right]

theorem cov.second {r : ℝ → ι → ℂ} (hf : cov K f g) (hg : cov K g r)
    {z : ℝ} (hz : 0 < z) : D K (D K f) z = r z := by
  have he : D K f =ᶠ[𝓝 z] g := by
    filter_upwards [lt_mem_nhds hz] with t ht
    exact hf.eq ht
  rw [D, he.deriv_eq, hf.eq hz]
  exact hg.eq hz

def L (K : Mat) (s : ℂ) (v : V) := s • v - K *ᵥ v
def first (K : Mat) (c : ℝ) (s : ℂ) (v : V) :=
  mono c s ((I*c) • v) + mono c (s-1) (L K s v)
def secondTerm (K : Mat) (c : ℝ) (s : ℂ) (v : V) :=
  first K c s ((I*c) • v) + first K c (s-1) (L K s v)

theorem mono_cov (K : Mat) (c : ℝ) (s : ℂ) (v : V) : cov K (mono c s v) (first K c s v) := by
  intro z hz
  apply ((phase_deriv c s hz).smul_const v).congr_deriv
  simp only [first, mono, Pi.add_apply, phase_shift c s hz, L, mulVec_smul]
  module

theorem mono_cov₂ (K : Mat) (c : ℝ) (s : ℂ) (v : V) :
    cov K (first K c s v) (secondTerm K c s v) :=
  (mono_cov K c s _).add (mono_cov K c (s-1) _)

def P (G : Mat) (c : ℝ) (v : V) := G *ᵥ v - (c:ℂ)^2 • v
def Q (K : Mat) (c : ℝ) (s : ℂ) (v : V) := (2*I*c) • L K s v
def R (K U : Mat) (s : ℂ) (v : V) := L K (s-1) (L K s v) + U *ᵥ v

theorem mono_residual (K G U : Mat) (c : ℝ) (s : ℂ) (v : V) {z : ℝ} (hz : 0 < z) :
    ode K G U (mono c s v) z =
      mono c s (P G c v) z + mono c (s-1) (Q K c s v) z + mono c (s-1-1) (R K U s v) z := by
  rw [ode, (mono_cov K c s v).second (mono_cov₂ K c s v) hz]
  simp only [secondTerm, first, Pi.add_apply, P, Q, R, L, mono,
    phase_shift c (s-1) hz, phase_shift c s hz, mulVec_smul, mulVec_sub]
  rw [← mul_smul (I * c), ← sq, mul_pow I, I_sq]
  module

def trial (c : ℝ) (s : ℂ) (v w : V) := mono c s v + mono c (s-1) w

theorem residual (K G U : Mat) (c : ℝ) (s : ℂ) (v w : V) {z : ℝ} (hz : 0 < z) :
    ode K G U (trial c s v w) z =
      phase c s z • (P G c v + (z:ℂ)⁻¹ • (P G c w + Q K c s v) +
        ((z:ℂ)⁻¹)^2 • (R K U s v + Q K c (s-1) w + (z:ℂ)⁻¹ • R K U (s-1) w)) := by
  have h : ode K G U (trial c s v w) z =
      ode K G U (mono c s v) z + ode K G U (mono c (s-1) w) z := by
    unfold ode trial
    rw [((mono_cov K c s v).add (mono_cov K c (s-1) w)).second
      ((mono_cov₂ K c s v).add (mono_cov₂ K c (s-1) w)) hz,
      (mono_cov K c s v).second (mono_cov₂ K c s v) hz,
      (mono_cov K c (s-1) w).second (mono_cov₂ K c (s-1) w) hz,
      Pi.add_apply, Pi.add_apply, mulVec_add, mulVec_add, smul_add]
    abel
  rw [h, mono_residual K G U c s v hz, mono_residual K G U c (s-1) w hz]
  simp only [mono, phase_shift c (s-1-1) hz, phase_shift c (s-1) hz, phase_shift c s hz]
  module


def matchesTwo (K G : Mat) (c : ℝ) (s : ℂ) (v w : V) : Prop :=
  P G c v = 0 ∧ P G c w + Q K c s v = 0

/-- Exact second-order scaled limit of the residual when the two lowest orders vanish. -/
theorem residual_limit {G : Mat} {c : ℝ} {s : ℂ} {v w : V}
    (hm : matchesTwo K G c s v w) (U : Mat) :
    Tendsto (fun z : ℝ => ((z : ℂ)^2 / phase c s z) • ode K G U (trial c s v w) z)
      atTop (𝓝 (R K U s v + Q K c (s-1) w)) := by
  have hi : Tendsto (fun z : ℝ => (z : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).ofReal
  have he := (hi.smul_const (R K U (s-1) w)).const_add (R K U s v + Q K c (s-1) w)
  rw [zero_smul, add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hp : phase c s z ≠ 0 := exp_ne_zero _
  have hn : (z:ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  rw [residual _ _ _ _ _ _ _ hz, hm.1, hm.2, smul_zero, add_zero, zero_add,
    smul_smul, smul_smul, show ((z:ℂ)^2 / phase c s z * phase c s z) * ((z:ℂ)⁻¹)^2 = 1 by
      field_simp, one_smul]

def proj (d : ι → ℝ) (c : ℝ) (v : V) : V := fun i => if d i = c then v i else 0

omit [Fintype ι] in
theorem proj_add (d : ι → ℝ) (c : ℝ) (v w : V) :
    proj d c (v+w) = proj d c v + proj d c w := by
  ext i
  by_cases hi : d i = c <;> simp [proj, hi]

omit [Fintype ι] in
theorem proj_sub (d : ι → ℝ) (c : ℝ) (v w : V) :
    proj d c (v-w) = proj d c v - proj d c w := by
  ext i
  by_cases hi : d i = c <;> simp [proj, hi]

omit [Fintype ι] in
theorem proj_smul (d : ι → ℝ) (c : ℝ) (a : ℂ) (v : V) :
    proj d c (a • v) = a • (proj d c v) := by
  ext i
  by_cases hi : d i = c <;> simp [proj, hi]

theorem imag_phase {d : ι → ℝ} {c : ℝ} {s : ℂ} {v : V} (hK : Kᴴ = -K) (hv : v ≠ 0)
    (hp : proj d c v = v) (he : proj d c (K *ᵥ v) = s • v) : s.re = 0 := by
  have h : star v ⬝ᵥ K *ᵥ v = star v ⬝ᵥ proj d c (K *ᵥ v) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : d i = c
    · simp [proj, hi]
    have hv0 : v i = 0 := by simpa [proj, hi] using (congrFun hp i).symm
    simp [hv0]
  have hz := Stability.skew_contraction hK v
  obtain ⟨hn, hi⟩ := Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)
  rw [h, he, dotProduct_smul, smul_eq_mul, mul_re, ← hi, mul_zero, sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right hn.ne'

omit [Fintype ι] in
theorem unit_phase (c z : ℝ) {s : ℂ} (h : s.re = 0) : ‖phase c s z‖ = 1 := by
  simp [phase, norm_exp, h]

theorem simple_speed {d : ι → ℝ} {c : ℝ} {s : ℂ} {v : V} (hK : Kᵀ = -K) (hv : v ≠ 0)
    (hp : proj d c v = v) (he : proj d c (K *ᵥ v) = s • v)
    (hd : ∀ i j, d i = c → d j = c → i = j) : s = 0 := by
  have hz : proj d c (K *ᵥ v) = 0 := by
    funext i
    by_cases hi : d i = c
    · simp only [proj, hi, ↓reduceIte, Pi.zero_apply, mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : d j = c
      · have h0 : K i i = -K i i := congrFun (congrFun hK i) i
        have h1 : K i i = 0 := by
          apply (mul_eq_zero.mp (show 2 * K i i = 0 by linear_combination h0)).resolve_left
          norm_num
        rw [← hd i j hi hj, h1, zero_mul]
      have h0 : v j = 0 := by simpa [proj, hj] using (congrFun hp j).symm
      rw [h0, mul_zero]
    simp [proj, hi]
  exact (smul_eq_zero.mp (he.symm.trans hz)).resolve_right hv

variable [DecidableEq ι]
def speeds (d : ι → ℝ) : Mat := diagonal fun i => (d i : ℂ)^2

private theorem distinct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (a:ℂ)^2 - (b:ℂ)^2 ≠ 0 := by
  rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero, sq_sub_sq]
  exact mul_ne_zero (add_pos ha hb).ne' (sub_ne_zero.mpr hne)

theorem proj_P (d : ι → ℝ) (a c : ℝ) (v : V) :
    proj d a (P (speeds d) c v) = ((a:ℂ)^2 - (c:ℂ)^2) • proj d a v := by
  funext i
  by_cases hi : d i = a <;> simp [P, speeds, mulVec_diagonal, proj, hi, sub_mul]

/-- The two equations of (2.13) are jointly equivalent to support in the
incident speed, the restricted eigenproblem and the full family of (2.15). -/
theorem projected {d : ι → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 < c)
    (K : Mat) (s : ℂ) (v w : V) :
    matchesTwo K (speeds d) c s v w ↔
      proj d c v = v ∧ proj d c (K *ᵥ v) = s • v ∧
        ∀ a : ℝ, 0 < a → a ≠ c →
          proj d a w = (2*I*c / ((a:ℂ)^2 - (c:ℂ)^2)) • proj d a (K *ᵥ v) := by
  have hzero : ∀ a, proj d a 0 = 0 := fun a => by ext; simp [proj]
  have hp : P (speeds d) c v = 0 ↔ proj d c v = v := by
    constructor
    · intro h
      funext i
      by_cases hi : d i = c
      · simp [proj, hi]
      have he := congrArg (proj d (d i)) h
      rw [proj_P, hzero] at he
      have h0 := (smul_eq_zero.mp he).resolve_left (distinct (hd i) hc hi)
      simpa [proj, hi] using (congrFun h0 i).symm
    intro h
    funext i
    by_cases hi : d i = c
    · simp [P, speeds, mulVec_diagonal, hi]
    have h0 : v i = 0 := by simpa [proj, hi] using (congrFun h i).symm
    simp [P, speeds, mulVec_diagonal, h0]
  rw [matchesTwo, hp]
  refine and_congr_right fun hv => ?_
  have ha (a : ℝ) (hne : a ≠ c) : proj d a v = 0 := by
    rw [← hv]
    funext i
    by_cases hi : d i = a <;> simp [proj, hi, hne]
  have hq (a : ℝ) : proj d a (P (speeds d) c w + Q K c s v) =
      ((a:ℂ)^2 - (c:ℂ)^2) • proj d a w +
      (2*I*c) • (s • proj d a v - proj d a (K *ᵥ v)) := by
    rw [proj_add, proj_P, Q, L, proj_smul, proj_sub, proj_smul]
  constructor
  · intro h
    have he (a : ℝ) := hq a
    simp only [h, hzero] at he
    constructor
    · have ht := he c
      rw [sub_self, zero_smul, zero_add, hv] at ht
      exact (sub_eq_zero.mp ((smul_eq_zero.mp ht.symm).resolve_left (by
        exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr hc.ne')))).symm
    intro a h₁ h₂
    have ht := he a
    rw [ha a h₂, smul_zero, zero_sub, smul_neg, ← sub_eq_add_neg] at ht
    have hl := congrArg (fun x : V => ((a:ℂ)^2 - (c:ℂ)^2)⁻¹ • x) (sub_eq_zero.mp ht.symm)
    simpa only [smul_smul, inv_mul_cancel₀ (distinct h₁ hc h₂), one_smul,
      div_eq_mul_inv, mul_comm] using hl
  rintro ⟨h₁,h₂⟩
  funext i
  have ht := hq (d i)
  have hz : proj d (d i) (P (speeds d) c w + Q K c s v) = 0 := by
    rw [ht]
    by_cases hi : d i = c
    · rw [hi, sub_self, zero_smul, hv, h₁, sub_self, smul_zero, zero_add]
    rw [h₂ (d i) (hd i) hi, ha _ hi, smul_zero, zero_sub, smul_neg,
      smul_smul, mul_div_cancel₀ _ (distinct (hd i) hc hi), add_neg_cancel]
  simpa [proj] using congrFun hz i


/-- An explicit first correction for any incident eigenchannel. The parallel
component of this trial correction is taken zero, not asserted to vanish for
an exact outgoing solution. -/
theorem exists_correction {d : ι → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : 0 < c)
    (K : Mat) (s : ℂ) (v : V) (hp : proj d c v = v) (he : proj d c (K *ᵥ v) = s • v) :
    ∃ w, matchesTwo K (speeds d) c s v w := by
  refine ⟨fun i => if d i = c then 0 else
    (2*I*c / ((d i:ℂ)^2 - (c:ℂ)^2)) * (K *ᵥ v) i, (projected hd hc _ _ _ _).mpr
      ⟨hp, he, ?_⟩⟩
  intro a _ ha
  funext i
  by_cases hi : d i = a <;> simp [proj, hi, ha]


/-- Construct a normalized matching channel for every occurring speed, even
when its eigenspace has multiplicity greater than one. -/
theorem channel {d : ι → ℝ} (hd : ∀ i, 0 < d i) {c : ℝ} (hc : ∃ i, d i = c)
    (K : Mat) (hk : Kᴴ = -K) :
    ∃ (ν : ℝ) (v w : V), (∑ i, ‖v i‖^2) = 1 ∧ matchesTwo K (speeds d) c (I*ν) v w := by
  obtain ⟨i₀,hi₀⟩ := hc
  let E := {i // d i = c}
  let B : Matrix E E ℂ := K.submatrix Subtype.val Subtype.val
  have hh : ((-I) • B).IsHermitian := by
    unfold IsHermitian
    ext i j
    have h : star (K j.val i.val) = -K i.val j.val := congrFun (congrFun hk i.val) j.val
    simp [B, show (starRingEnd ℂ) (K j.val i.val) = -K i.val j.val from h, mul_comm]
  let j : E := ⟨i₀,hi₀⟩
  let ν := hh.eigenvalues j
  let x := hh.eigenvectorBasis j
  let v : V := fun i => if hi : d i = c then x ⟨i,hi⟩ else 0
  have hx (a : E) : v a.val = x a := by simp [v,a.property]
  have hn : (∑ i, ‖v i‖^2) = 1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => d i = c), Finset.sum_eq_zero
      (f := fun i : {i // ¬d i = c} => ‖v i.val‖ ^ 2) (by intro i _; simp [v, i.property]),
      add_zero]
    have h₁ : ‖x‖^2 = 1 := by rw [show ‖x‖ = 1 from hh.eigenvectorBasis.orthonormal.norm_eq_one j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h₁
    simpa only [hx] using h₁
  have hp : proj d c v = v := by
    funext i
    by_cases hi : d i = c <;> simp [proj, v, hi]
  have he : proj d c (K *ᵥ v) = (I*ν) • v := by
    funext i
    by_cases hi : d i = c
    · have hm : ((-I) • B) *ᵥ x.ofLp = ν • x.ofLp := hh.mulVec_eigenvectorBasis j
      rw [smul_mulVec] at hm
      have ht := congrArg (fun z : ℂ => I*z) (congrFun hm ⟨i,hi⟩)
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc,
        mul_neg, I_mul_I, neg_neg, one_mul] at ht
      simp only [proj, hi, ↓reduceIte, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => d i = c), Finset.sum_eq_zero
        (f := fun a : {i // ¬d i = c} => K i a.val * v a.val)
        (by intro a _; simp [v, a.property]), add_zero]
      simp only [hx]
      simpa [v, hi, B, mulVec, dotProduct] using ht
    simp [proj, v, hi]
  obtain ⟨w,hw⟩ := exists_correction hd (hi₀ ▸ hd i₀) K _ _ hp he
  exact ⟨ν, v, w, hn, hw⟩

/-- Continuing the logarithmic phase by a half-turn. -/
theorem half_turn (ν z : ℝ) :
    exp (I*ν*((Real.log z:ℂ)+I*Real.pi)) =
      ↑(Real.exp (-Real.pi*ν)) * exp (I*ν*↑(Real.log z)) := by
  rw [ofReal_exp, ← exp_add]
  push_cast
  congr 1
  linear_combination (ν:ℂ)*Real.pi*I_sq

end Nilpotent.WKB
