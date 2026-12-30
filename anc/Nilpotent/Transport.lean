import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Appendix B.1. Quantitative transport estimates after removal of the free phases.
These inequalities apply to complete real normed spaces, in particular finite
complex vector spaces by restriction of scalars.
-/

noncomputable section
namespace Nilpotent.Transport
open Filter Real Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g g' : ℝ → E} {a b C h : ℝ}

/-- A finite-interval estimate using an arbitrary differentiable primitive F.
    No continuity of the derivative is needed. -/
theorem segment {F k : ℝ → ℝ} {q : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (k t) t)
    (hk : ∀ t ∈ Icc a b, 0 ≤ k t)
    (he : ∀ t ∈ Icc a b, ‖g' t‖ ≤ k t * ‖g t‖)
    (hq : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, F y - F x ≤ q) :
    ∃ M : ℝ, (∀ z ∈ Icc a b, ‖g z‖ ≤ M ∧ (1-q)*M ≤ ‖g z‖) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖g x - g y‖ ≤ q * M := by
  have hc : ContinuousOn g (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨t, ht, htmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  let M := ‖g t‖
  have hu : ∀ x ∈ Icc a b, ‖g x‖ ≤ M := fun _ hx => htmax hx
  have hstep (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      ‖g y - g x‖ ≤ q * M := by
    have hs : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hB : ∀ z ∈ Icc x y, HasDerivAt (fun r => (F r - F x)*M) (k z*M) z :=
      fun z hz => ((hF z (hs hz)).sub_const _).mul_const _
    have hbound : ∀ z ∈ Ico x y, ‖g' z‖ ≤ k z*M := by
      intro z hz
      have hm := hs (Ico_subset_Icc_self hz)
      exact (he z hm).trans (mul_le_mul_of_nonneg_left (hu _ hm) (hk _ hm))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hq x hx y hy) (norm_nonneg _))
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      ((hc.mono hs).sub (continuousOn_const (c := g x)))
      (fun z hz => ((hd z (hs (Ico_subset_Icc_self hz))).sub_const _).hasDerivWithinAt)
      (by simp) (fun z hz => (hB z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hB z (Ico_subset_Icc_self hz)).hasDerivWithinAt) hbound (right_mem_Icc.mpr hxy)
  have hfull : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖g x - g y‖ ≤ q * M := by
    intro x hx y hy
    rcases le_total x y with h | h
    · rw [norm_sub_rev]; exact hstep x hx y hy h
    exact hstep y hy x hx h
  refine ⟨M, ?_, hfull⟩
  intro z hz
  refine ⟨hu z hz, ?_⟩
  have hm : M ≤ ‖g t - g z‖ + ‖g z‖ := norm_le_norm_sub_add _ _
  linarith [hfull t ht z hz]

theorem tail_segment (hC : 0 ≤ C) (ha : 1 ≤ a) (hab : a ≤ b)
    (hd : ∀ t, 1 ≤ t → HasDerivAt g (g' t) t)
    (he : ∀ t, 1 ≤ t → ‖g' t‖ ≤ C/t^2 * ‖g t‖) :
    ∃ M : ℝ, (∀ z ∈ Icc a b, ‖g z‖ ≤ M ∧ (1-C/a)*M ≤ ‖g z‖) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖g x - g y‖ ≤ C/a * M := by
  apply segment (F := fun x => -C / x) (k := fun x => C/x^2) hab
    (fun t ht => hd t (ha.trans ht.1)) _ _ (fun t ht => he t (ha.trans ht.1))
  · intro x hx y hy
    have hp : 0 < a := by linarith
    have hpy := hp.trans_le hy.1
    rw [neg_div, neg_div]
    linarith [div_nonneg hC hpy.le, div_le_div_of_nonneg_left hC hp hx.1]
  · intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    simpa using! (hasDerivAt_const t (-C)).div (hasDerivAt_id' t) ht'.ne'
  · intro t ht; positivity

theorem tail_bound (hC : 0 ≤ C) (ha : 1+2*C ≤ a) (hab : a ≤ b)
    (hd : ∀ t, 1 ≤ t → HasDerivAt g (g' t) t)
    (he : ∀ t, 1 ≤ t → ‖g' t‖ ≤ C/t^2 * ‖g t‖) :
    ‖g b‖ ≤ 2*‖g a‖ ∧ ‖g a‖ ≤ 2*‖g b‖ ∧ ‖g a - g b‖ ≤ C/a*(2*‖g a‖) := by
  have hp : 0 < a := by linarith
  obtain ⟨M, hv, hdiff⟩ := tail_segment hC (by linarith : 1 ≤ a) hab hd he
  have hq : C/a ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hA := hv a (left_mem_Icc.mpr hab)
  have hB := hv b (right_mem_Icc.mpr hab)
  have hm := mul_le_mul_of_nonneg_right hq ((norm_nonneg _).trans hA.1)
  refine ⟨by linarith, by linarith, (hdiff _ (left_mem_Icc.mpr hab) _
    (right_mem_Icc.mpr hab)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hC hp.le)

/-- No nontrivial tail can obey the zero terminal condition. -/
theorem tail_zero (hC : 0 ≤ C) (hd : ∀ t, 1 ≤ t → HasDerivAt g (g' t) t)
    (he : ∀ t, 1 ≤ t → ‖g' t‖ ≤ C/t^2 * ‖g t‖)
    (hz : Tendsto g atTop (𝓝 0)) : ∀ a, 1 + 2*C ≤ a → g a = 0 := by
  intro a ha
  have h : ‖g a‖ ≤ 2*‖(0 : E)‖ := ge_of_tendsto (hz.norm.const_mul 2)
    ((eventually_ge_atTop a).mono fun _ hb => (tail_bound hC ha hb hd he).2.1)
  simpa using h

variable [CompleteSpace E]

/-- Existence and O(1/x) approach, including C=0. -/
theorem tail_limit (hC : 0 ≤ C) (hd : ∀ t, 1 ≤ t → HasDerivAt g (g' t) t)
    (he : ∀ t, 1 ≤ t → ‖g' t‖ ≤ C/t^2 * ‖g t‖) :
    ∃ p : E, Tendsto g atTop (𝓝 p) ∧
      ∀ a, 1+2*C ≤ a → ‖g a - p‖ ≤ C/a*(2*‖g a‖) := by
  let A := 1 + 2*C
  have hc : Cauchy (map g atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    have hh : ∀ᶠ t in atTop, 4*C*‖g A‖/t < ε :=
      (tendsto_id.const_div_atTop (4*C*‖g A‖)).eventually (gt_mem_nhds hε)
    let s := {t : ℝ | A ≤ t ∧ 4*C*‖g A‖/t < ε}
    have hm : s ∈ (atTop : Filter ℝ) := (eventually_ge_atTop A).and hh
    have hpair (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) (hxy : x ≤ y) :
        dist (g x) (g y) < ε := by
      rw [dist_eq_norm]
      have hp : 0 < x := by have := hx.1; unfold A at this; linarith
      have hx' := (tail_bound hC le_rfl hx.1 hd he).1
      refine ((tail_bound hC hx.1 hxy hd he).2.2.trans ?_).trans_lt hx.2
      calc
        _ ≤ C/x*(2*(2*‖g A‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hC hp.le)
        _ = _ := by ring
    refine ⟨g '' s, image_mem_map hm, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rcases le_total x y with h | h
    · exact hpair x hx y hy h
    rw [dist_comm]
    exact hpair y hy x hx h
  obtain ⟨p, hp⟩ := CompleteSpace.complete hc
  change Tendsto g atTop (𝓝 p) at hp
  refine ⟨p, hp, ?_⟩
  intro a ha
  exact le_of_tendsto ((tendsto_const_nhds.sub hp).norm)
    ((eventually_ge_atTop a).mono fun _ hb => (tail_bound hC ha hb hd he).2.2)

omit [CompleteSpace E] in
theorem horizontal_segment (hC : 0 ≤ C) (hh : 0 < h) (hq : π*C/h < 1)
    (hd : ∀ t, HasDerivAt g (g' t) t)
    (he : ∀ t, ‖g' t‖ ≤ C/(t^2+h^2) * ‖g t‖) (hab : a ≤ b) :
    ‖g a - g b‖ ≤ (π*C/h)/(1-π*C/h)*‖g b‖ := by
  have hF : ∀ t ∈ Icc a b, HasDerivAt (fun x => (C/h) * arctan (x/h))
      (C/(t^2+h^2)) t := by
    intro t _
    convert (((hasDerivAt_id' t).div_const h).arctan.const_mul (C/h)) using 1
    field_simp
    ring
  have hdiff : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      C/h * arctan (y/h) - C/h * arctan (x/h) ≤ π*C/h := by
    intro x _ y _
    rw [← mul_sub, show π*C/h = C/h*π by ring]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hh.le)
    linarith [Real.arctan_lt_pi_div_two (y/h), Real.neg_pi_div_two_lt_arctan (x/h)]
  obtain ⟨M, hm, hv⟩ := segment hab (fun t _ => hd t) hF
    (fun _ _ => by positivity) (fun t _ => he t) hdiff
  have htop : M ≤ ‖g b‖ / (1-π*C/h) :=
    (le_div_iff₀' (sub_pos.mpr hq)).mpr (hm b (right_mem_Icc.mpr hab)).2
  calc
    _ ≤ π*C/h * M := hv a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)
    _ ≤ π*C/h * (‖g b‖ / (1-π*C/h)) := mul_le_mul_of_nonneg_left htop (by positivity)
    _ = _ := by ring

/-- Both limits exist for every h>0. The uniform transfer estimate requires
    only the explicit smallness condition π C/h < 1. -/
theorem horizontal (hC : 0 ≤ C) (hh : 0 < h)
    (hd : ∀ t, HasDerivAt g (g' t) t)
    (he : ∀ t, ‖g' t‖ ≤ C/(t^2+h^2) * ‖g t‖) :
    ∃ p m : E, Tendsto g atTop (𝓝 p) ∧ Tendsto g atBot (𝓝 m) ∧
      (π*C/h < 1 → (∀ x, ‖g x - p‖ ≤ (π*C/h)/(1-π*C/h)*‖p‖) ∧
                    ‖m - p‖ ≤ (π*C/h)/(1-π*C/h)*‖p‖) := by
  have hcmp (t : ℝ) (ht : 1 ≤ t) : C/(t^2+h^2) ≤ C/t^2 := by
    have ht' : 0 < t := by linarith
    exact div_le_div_of_nonneg_left hC (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨p, hp, _⟩ := tail_limit hC (fun t _ => hd t)
    (fun t ht => (he t).trans (mul_le_mul_of_nonneg_right (hcmp t ht) (norm_nonneg _)))
  have hdn (t : ℝ) (_ : 1 ≤ t) : HasDerivAt (fun r => g (-r)) (-g' (-t)) t := by
    simpa using! (hd (-t)).scomp_of_eq t (hasDerivAt_id' t).neg rfl
  have hen (t : ℝ) (ht : 1 ≤ t) : ‖-g' (-t)‖ ≤ C/t^2 * ‖g (-t)‖ := by
    rw [norm_neg]
    apply (he (-t)).trans
    rw [neg_sq]
    exact mul_le_mul_of_nonneg_right (hcmp t ht) (norm_nonneg _)
  obtain ⟨m, hm, _⟩ := tail_limit (g' := fun t => -g' (-t)) hC hdn hen
  have hm' : Tendsto g atBot (𝓝 m) := by
    simpa [Function.comp_def] using hm.comp (tendsto_neg_atBot_atTop (G := ℝ))
  refine ⟨p, m, hp, hm', ?_⟩
  intro hq
  have hu (x : ℝ) : ‖g x - p‖ ≤ (π*C/h)/(1-π*C/h)*‖p‖ :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hp).norm) (hp.norm.const_mul _)
      ((eventually_ge_atTop x).mono fun _ hb => horizontal_segment hC hh hq hd he hb)
  exact ⟨hu, le_of_tendsto ((hm'.sub tendsto_const_nhds).norm) (Eventually.of_forall hu)⟩


omit [CompleteSpace E] in
private theorem vertical_bound {f : ℝ → E} (hC : 0 ≤ C) (hh : 0 < h)
    (hd : ∀ y ∈ Icc 0 h, ∃ d, HasDerivAt f d y ∧ ‖d‖ ≤ C * ‖f y‖)
    (hsmall : C*h ≤ 1/2) : ‖f h - f 0‖ ≤ C*h*(2*‖f 0‖) := by
  choose! d hd' he using hd
  have hF (y : ℝ) (_ : y ∈ Icc 0 h) : HasDerivAt (fun t => C*t) C y := by
    simpa using (hasDerivAt_id' y).const_mul C
  have hdiff : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h, C*y - C*x ≤ C*h := by
    intro x hx y hy
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [hx.1, hy.2]) hC
  obtain ⟨M, hm, hv⟩ := segment (k := fun _ => C) hh.le hd' hF (fun _ _ => hC) he hdiff
  have h0 := hm 0 (left_mem_Icc.mpr hh.le)
  have hmul := mul_le_mul_of_nonneg_right hsmall ((norm_nonneg _).trans h0.1)
  exact (hv _ (right_mem_Icc.mpr hh.le) _ (left_mem_Icc.mpr hh.le)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/- Finite vertical transport preserves each real-axis asymptote. -/
omit [CompleteSpace E] in
theorem vertical_eventually {G : ℝ → ℝ → E} {p : E} {l : Filter ℝ}
    (hC : 0 ≤ C) (hh : 0 < h)
    (hd : ∀ᶠ x in l, ∀ y ∈ Icc 0 h, ∃ d, HasDerivAt (G x) d y ∧ ‖d‖ ≤ C/x^2 * ‖G x y‖)
    (hl : l = atTop ∨ l = atBot) (hp : Tendsto (fun x => G x 0) l (𝓝 p)) :
    Tendsto (fun x => G x h) l (𝓝 p) := by
  have hx : Tendsto (fun x : ℝ => x^2) l atTop := by
    rcases hl with rfl | rfl
    · exact tendsto_pow_atTop (by decide)
    simpa [Function.comp_def] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp tendsto_neg_atBot_atTop
  have hz : Tendsto (fun x : ℝ => C/x^2*h) l (𝓝 0) := by
    simpa using (hx.const_div_atTop C).mul_const h
  have hdiff : Tendsto (fun x => ‖G x h - G x 0‖) l (𝓝 0) := by
    have hu : Tendsto (fun x => C/x^2*h*(2*‖G x 0‖)) l (𝓝 0) := by
      simpa using hz.mul (hp.norm.const_mul 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [hd, hz.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/2 by norm_num))] with x hd' hs
    exact vertical_bound (by positivity) hh hd' hs.le
  have hsub : Tendsto (fun x => G x h - G x 0) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
  simpa using hsub.add hp

omit [CompleteSpace E] in
theorem vertical {G : ℝ → ℝ → E} {p : E} {l : Filter ℝ}
    (hC : 0 ≤ C) (hh : 0 < h)
    (hd : ∀ x, x ≠ 0 → ∀ y ∈ Icc 0 h, ∃ d, HasDerivAt (G x) d y ∧ ‖d‖ ≤ C/x^2 * ‖G x y‖)
    (hl : l = atTop ∨ l = atBot) (hp : Tendsto (fun x => G x 0) l (𝓝 p)) :
    Tendsto (fun x => G x h) l (𝓝 p) := by
  apply vertical_eventually hC hh _ hl hp
  rcases hl with rfl | rfl
  · exact (eventually_gt_atTop 0).mono fun x hx => hd x hx.ne'
  exact (eventually_lt_atBot 0).mono fun x hx => hd x hx.ne

end Nilpotent.Transport
