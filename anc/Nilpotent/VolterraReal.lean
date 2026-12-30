import Nilpotent.VolterraFlip
import Nilpotent.PairedBasis

/-! The assumptions about reality in the diagonal coordinates follow from
the original real constant matrices. The solution is transformed back to
the field basis on both sides of the reflection. -/

noncomputable section
namespace Nilpotent.Volterra
open Complex Matrix Filter
open scoped Topology Real ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def massOp (L : Matrix ι ι ℂ) (M : Matrix ι ι ℝ) : Op ι :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (L * M.map ofReal * Lᴴ))

variable {L : Matrix ι ι ℂ} {p : ι → ι}

omit [DecidableEq ι] in
theorem bar_transform (hc : ∀ i, L (p i) = star (L i)) (x : Space ι) :
    bar p (L *ᵥ x) = L *ᵥ star x := by
  funext i
  rw [bar_apply, mulVec, hc, mulVec, dotProduct, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

theorem bar_inverse (hu : Lᴴ * L = 1) (hc : ∀ i, L (p i) = star (L i)) (x : Space ι) :
    Lᴴ *ᵥ bar p x = star (Lᴴ *ᵥ x) := by
  have ht := bar_transform hc (Lᴴ *ᵥ x)
  rw [mulVec_mulVec, mul_eq_one_comm.mp hu, one_mulVec] at ht
  rw [ht, mulVec_mulVec, hu, one_mulVec]

theorem real_mass (hu : Lᴴ * L = 1) (hc : ∀ i, L (p i) = star (L i))
    (M : Matrix ι ι ℝ) (x : Space ι) :
    bar p (massOp L M x) = massOp L M (bar p x) := by
  change bar p ((L * M.map ofReal * Lᴴ) *ᵥ x) = (L * M.map ofReal * Lᴴ) *ᵥ bar p x
  have he (w : Space ι) : star (M.map ofReal *ᵥ w) = M.map ofReal *ᵥ star w := by
    funext i
    simp [mulVec, dotProduct]
  simp only [← mulVec_mulVec, bar_transform hc, he, bar_inverse hu hc]

def physical (L : Matrix ι ι ℂ) (a : ι → ℝ) (M : Matrix ι ι ℝ) (i : ι) (z : ℂ) :=
  Lᴴ *ᵥ full a (massOp L M) (Pi.single i 1) z

/-- A is the dimensionless rotation and M is M_bulk²/H² − 2I in real field coordinates. -/
theorem real_exterior {A : Matrix ι ι ℝ} (ha : Aᵀ = -A) (M : Matrix ι ι ℝ) :
    ∃ (L : Matrix ι ι ℂ) (a : ι → ℝ) (p : ι → ι), Lᴴ * L = 1 ∧
      L * A.map ofReal = Normal.D a * L ∧ Function.Involutive p ∧
      (∀ i, a (p i) = -a i) ∧ (∀ i, L (p i) = star (L i)) ∧
      ∀ i x, size a (massOp L M) < x →
      physical L a M i (-↑x) =
        -(Real.exp (-(π * a i)) : ℂ) • star (physical L a M (p i) x) := by
  obtain ⟨L,a,p,hu,he,hi,hp,hc⟩ := Channels.Pairing.paired_basis ha
  refine ⟨L,a,p,hu,he,hi,hp,hc,?_⟩
  intro i x hx
  rw [physical, physical, full_reflection hp hi (real_mass hu hc M) i hx, mulVec_smul,
    bar_inverse hu hc]

section OnRay
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : ℂ → E →L[ℂ] E} {C r B : ℝ} {v : E} {f : ℝ → E}

omit [Fintype ι] [DecidableEq ι] in
theorem positive_eq (h : Potential V C r) (hf : ContinuousOn f (Ici r))
    (bf : ∀ x ≥ r, ‖f x‖ ≤ B) (pf : ∀ x ≥ r, f x = v + K V (fun z => f z.re) x) :
    ∀ x ≥ r, f x = solution V v x := by
  have hp := h.nonneg.trans_lt h.small
  have hs (x : ℝ) (hx : r ≤ x) : (x:ℂ) ∈ sector r := by
    simpa [sector, abs_of_pos (hp.trans_le hx)] using hx
  let u (z : ℂ) := f ‖z‖
  have hu : ContinuousOn u (sector r) :=
    hf.comp' continuous_norm.continuousOn (fun _ hz => hz.1)
  have bu : ∀ z ∈ sector r, ‖u z‖ ≤ B := fun _ hz => bf _ hz.1
  let d (z : ℂ) := f ‖z‖ - solution V v ‖z‖
  have he (x : ℝ) (hx : r ≤ x) : f x - solution V v x = K V d x := by
    have hre (t : ℝ) (ht : 1 < t) : ray x t = ↑(t*x) := by simp [ray]
    have hn (t : ℝ) (ht : 1 < t) : ‖ray x t‖ = t*x := by
      rw [hre t ht, norm_real, Real.norm_eq_abs, abs_of_pos
        (mul_pos (zero_lt_one.trans ht) (hp.trans_le hx))]
    have hp' : f x = v + K V u x := by
      rw [pf x hx, K, K]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have hr : (ray x t).re = t*x := by rw [hre t ht, ofReal_re]
      simp only [F, u, hn t ht, hr]
    have ha := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a:=1))
    have hu' := (weight_int _).mono' (F_meas h hu (hs x hx))
      (ha.mono fun _ ht => major h bu (hs x hx) ht)
    have hv' := (weight_int _).mono' (F_meas h (continuous v h) (hs x hx))
      (ha.mono fun _ ht => major h (solution_bound v h) (hs x hx) ht)
    rw [hp', fixed_point v h (hs x hx), add_sub_add_left_eq_sub, K, K, K, ← integral_sub hu' hv']
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have hr : ↑‖ray x t‖ = ray x t := by rw [hn t ht, hre t ht]
    simp only [F, u, d, hr, map_sub, smul_sub]
  let B' := B + (1 - C/r)⁻¹ * ‖v‖
  have hi (n : ℕ) : ∀ x ≥ r, ‖f x - solution V v x‖ ≤ (C/r)^n * B' := by
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (bf _ hx) (solution_bound v h _ (hs x hx)))
    | succ n ih =>
      intro x hx
      rw [he x hx, pow_succ', mul_assoc]
      exact contraction (f := d) h (fun _ hz => ih _ hz.1) (hs x hx)
  intro x hx
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (geometric h).1 (geometric h).2).mul_const B'
  rw [zero_mul] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hl (Eventually.of_forall (fun n => hi n x hx))))

omit [Fintype ι] [DecidableEq ι] in
theorem positive_eq_of_ray {w : ℂ → E}
    (h : Potential V C r) (hc : ContinuousOn (fun x : ℝ => w x) (Ici r))
    (tw : Tendsto (fun x : ℝ => w x) atTop (𝓝 v))
    (pf : ∀ x : ℝ, r ≤ x → w x = v + K V w x) :
    ∀ x : ℝ, r ≤ x → w x = solution V v x := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (tw.norm.eventually
    (gt_mem_nhds (show ‖v‖ < ‖v‖+1 by linarith)))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=r) (b:=L)).exists_bound_of_continuousOn
    (hc.mono Icc_subset_Ici_self)
  apply positive_eq h hc (B := max B (‖v‖+1))
  · intro x hx
    rcases le_total x L with ht|ht
    · exact le_max_of_le_left (hB _ ⟨hx,ht⟩)
    exact le_max_of_le_right (le_of_lt (hL x ht))
  intro x hx
  rw [pf x hx, K, K]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  have he : ↑(ray ↑x t).re = ray ↑x t := by simp [ray]
  simp only [F, he]

end OnRay
end Nilpotent.Volterra
