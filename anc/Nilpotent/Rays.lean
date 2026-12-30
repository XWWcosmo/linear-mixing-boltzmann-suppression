import Nilpotent.Estimate
import Nilpotent.Transport
import Nilpotent.Scattering
import Nilpotent.Mirror

noncomputable section
namespace Nilpotent.Incoming
open Filter Complex Frobenius Dynamics
open scoped Topology ComplexConjugate
variable {m ρ : ℝ} {X : ℂ → V}

lemma zeroScale (D : Data) : rescale 0 D = D := by ext; simp [rescale]
lemma pnorm (x y : ℝ) : ‖point x y‖^2 = x^2+y^2 := by
  rw [Complex.sq_norm]
  simp [normSq_apply,point,sq]

lemma nonzero {x y : ℝ} (u : 0 < y ∨ x ≠ 0) : point x y ≠ 0 := by
  intro e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp [point] at a b
  simp [a,b] at u

lemma up (hx : Sol m ρ X) {h : ℝ} (hh : 0 < h) {p : Data} {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) (hp : Tendsto (fun x : ℝ => G ρ 0 X x) l (𝓝 p)) :
    Tendsto (fun x => G ρ h X (point x h)) l
      (𝓝 (fun j => (Real.exp (-(s j*h))) • p j)) := by
  have v : Tendsto (fun x => G ρ 0 X (point x h)) l (𝓝 p) := by
    apply Transport.vertical (G:=fun x y => G ρ 0 X (point x y)) (ctrl_nn m ρ h) hh _ hl
    · simpa [point] using hp
    intro x nx y hy
    have q : HasDerivAt (point x) I y := by
      unfold point; simpa only [one_mul] using ((hasDerivAt_id' (y:ℂ)).mul_const I).comp_ofReal.const_add (x:ℂ)
    have d := (dG hx 0 (slit (.inr nx : 0 < y ∨ x ≠ 0))).scomp y q
    refine ⟨_,d,?_⟩
    rw [norm_smul,norm_I,one_mul]
    apply (derivative_bound m ρ 0 X (nonzero (.inr nx)) (H:=h)
      (by simp [point,abs_of_nonneg hy.1,hy.2])).trans
    rw [pnorm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (ctrl_nn _ _ _)
      (sq_pos_of_ne_zero nx) (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _)
  rw [tendsto_pi_nhds]
  intro j
  have u := (tendsto_pi_nhds.mp v j).const_smul (Real.exp (-(s j*h)))
  apply u.congr
  intro x
  funext i
  simp [G,rescale,Complex.real_smul]

set_option maxHeartbeats 600000 in
lemma along (hx : Sol m ρ X) (h : ℝ) (hh : 1 ≤ h) (x : ℝ) :
    ∃ d, HasDerivAt (fun x => G ρ h X (point x h)) d x ∧
      ‖d‖ ≤ control m ρ 0 / (x^2+h^2) * ‖G ρ h X (point x h)‖ := by
  have u : 0 < h ∨ x ≠ 0 := .inl (by linarith)
  have q : HasDerivAt (fun t => point t h) 1 x := by
    simpa only [point] using ((hasDerivAt_id' (x:ℂ)).add_const (h*I)).comp_ofReal
  have d := (dG hx h (slit u)).scomp x q
  refine ⟨_,d,?_⟩
  rw [one_smul,← pnorm]
  exact derivative_bound _ _ _ _ (nonzero u) (by simp [point])

variable (M : Modes 1 m ρ 1)
def wave (c : V) := fun t => M.full t c

lemma wave_sol (c : V) : Sol m ρ (wave M c) := fun t => M.full_deriv t c

lemma pos_ray (c : V) {x : ℝ} (hx : 0 < x) :
    G ρ 0 (wave M c) x = F ρ (↑(-Real.log x)) (M.combo (-Real.log x) c) := by
  rw [G,zeroScale,τpos hx,wave,M.full_real]

lemma ray_iff (c : V) (p : Data) :
    Tendsto (fun x : ℝ => G ρ 0 (wave M c) x) atTop (𝓝 p) ↔ Asym M c p := by
  exact tendsto_congr' ((eventually_gt_atTop 0).mono fun _ hx => pos_ray M c hx)

theorem real_limits (c : V) : ∃ p : Data, Asym M c p := by
  let X := wave M c
  have d (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt (fun t : ℝ => G ρ 0 X t) (Gd m ρ 0 X x) x := by
    have u := slit (.inr (by linarith) : 0 < (0:ℝ) ∨ x ≠ 0)
    simp only [point,ofReal_zero,zero_mul,add_zero] at u
    have g := (dG (wave_sol M c) 0 u).scomp x (hasDerivAt_id' (x:ℂ)).comp_ofReal
    rw [one_smul] at g
    exact g
  obtain ⟨p,hp,_⟩ := Transport.tail_limit (ctrl_nn m ρ 0) d (fun x hx => by
    have h : 0 < x := by linarith
    simpa only [norm_real,Real.norm_eq_abs,abs_of_pos h] using
      derivative_bound m ρ 0 X (ofReal_ne_zero.mpr h.ne') (H:=0) (by simp))
  exact ⟨p,(ray_iff M c p).mp hp⟩

theorem exists_unique (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (p : Data) : ∃! c : V, Asym M c p :=
  scattering M hm (real_limits M) p

def back (ρ : ℝ) (q : Data) : Data :=
  fun j i => -↑(Real.exp (ν ρ i * Real.pi)) * q (1-j) i

lemma neg_ray {c : V} {q : Data} (hq : Asym M (Modes.twist (mu 1 m ρ) c) q) :
    Tendsto (fun x : ℝ => G ρ 0 (wave M c) x) atBot (𝓝 (back ρ q)) := by
  have h := hq.comp tendsto_neg_atBot_atTop
  rw [tendsto_pi_nhds]
  intro j; rw [tendsto_pi_nhds]; intro i
  have y := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (1-j)) i).const_mul
    (-↑(Real.exp (ν ρ i * Real.pi)) : ℂ)
  apply y.congr'
  filter_upwards [eventually_lt_atBot 0] with x hx
  have e := τneg (neg_pos.mpr hx)
  rw [ofReal_neg,neg_neg] at e
  rw [G,zeroScale,e,wave,M.full_shift,M.full_real,F_shift]
  rfl
end Nilpotent.Incoming
