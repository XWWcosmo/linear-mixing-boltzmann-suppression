import Nilpotent.Incoming
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace Nilpotent.Incoming
open Complex Frobenius Dynamics Filter Topology
open scoped ComplexConjugate

def current (x y : Data) : ℂ :=
  I / 4 * (x 0 0 * y 1 1 - x 1 0 * y 0 1 + x 0 1 * y 1 0 - x 1 1 * y 0 0)

theorem cancel_phase (ρ : ℝ) (t : ℂ) (X Y : V) (j i : J) :
    F ρ t X j i * F ρ t Y (1-j) (1-i) =
      exp (4*t) * (B ρ t X j i * B ρ t Y (1-j) (1-i)) := by
  have e : phase ρ t j i + phase ρ t (1-j) (1-i) = 4*t := by
    unfold phase a
    rw [flip,flip]
    ring
  unfold F
  rw [mul_mul_mul_comm, ← exp_add, e]

theorem B_pair (ρ : ℝ) (t : ℂ) (X Y : V) (i : J) :
    B ρ t X 0 i * B ρ t Y 1 (1-i) - B ρ t X 1 i * B ρ t Y 0 (1-i) =
      2*I*Z t * (v i X*w (1-i) Y - w i X*v (1-i) Y + 2*a ρ i*w i X*w (1-i) Y) := by
  unfold B a
  rw [flip,show b 0 = I by simp [b,s],show b 1 = -I by norm_num [b,s]]
  ring

theorem flux (ρ t : ℝ) (X Y : V) : W 1 ρ t X Y = current (F ρ t X) (F ρ t Y) := by
  unfold current
  have aa := cancel_phase ρ t X Y 0 0
  have ab := cancel_phase ρ t X Y 0 1
  have ba := cancel_phase ρ t X Y 1 0
  have bb := cancel_phase ρ t X Y 1 1
  have e := B_pair ρ t X Y 0
  have f := B_pair ρ t X Y 1
  simp only [sub_zero,sub_self] at aa ab ba bb e f
  rw [add_sub_assoc, aa, ba, ab, bb, ← mul_sub, ← mul_sub, ← mul_add,
    e, f, ← mul_add, ← mul_assoc (exp _), mul_left_comm (exp _) (2*I)]
  have he : exp (4*(t:ℂ))*Z t = scale 1 t ^ 3 := by
    rw [Z, ← exp_add, scale, one_mul, ofReal_exp, ← exp_nat_mul]
    push_cast
    ring_nf
  rw [he]
  norm_num [W,ω,w,v,a,s,b]
  ring_nf
  simp only [I_sq,
    show I^4 = 1 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,I_sq];norm_num]
  ring

def reflect (x : Data) : Data := fun j i => conj (x (1-j) (1-i))

theorem star_F (ρ t : ℝ) (x : V) : F ρ t (star x) = reflect (F ρ t x) := by
  funext j i
  simp [reflect,F,phase,Z,B,a,v,w, ← Complex.exp_conj,flip,b_conj,map_ofNat]
  ring

theorem current_cont : Continuous (fun xy : Data × Data => current xy.1 xy.2) := by
  unfold current
  fun_prop

theorem current_bd (i j : J) : current (bd i) (bd j) = 0 := by
  simp [current,bd]

theorem current_reflect (i j : J) : current (reflect (bd i)) (bd j) =
    if i=j then -2*I else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [current,reflect,bd,map_ofNat] <;>
    ring_nf <;> rw [← ofReal_pow, Real.sq_sqrt (by norm_num)] <;> norm_num

variable {ρ m : ℝ} (M : Modes 1 m ρ 1) (c : J → V)

theorem star_sol {X : ℝ → V} (hx : EL 1 m ρ 1 (pack X)) :
    EL 1 m ρ 1 (pack (fun u => star (X u))) := by
  rw [el_iff_motion] at *
  intro t
  obtain ⟨a,b,c,d⟩ := hx t
  refine ⟨a.star,b.star,c.star.congr_deriv ?_,d.star.congr_deriv ?_⟩ <;>
    simp [pack,scale,-ofReal_exp]

theorem incoming_pair
    (hi : ∀ i, Tendsto (fun x : ℝ => F ρ (↑(-Real.log x)) (M.combo (-Real.log x) (c i)))
      atTop (𝓝 (bd i))) (t : ℝ) :
    (∀ i j, W 1 ρ t (star (M.combo t (c i))) (M.combo t (c j)) =
      if i=j then -2*I else 0) ∧
    (∀ i j, W 1 ρ t (M.combo t (c i)) (M.combo t (c j)) = 0) := by
  constructor
  · intro i j
    have cont : Continuous reflect := by unfold reflect; fun_prop
    have h := (current_cont.tendsto (reflect (bd i),bd j)).comp
      (((cont.tendsto (bd i)).comp (hi i)).prodMk_nhds (hi j))
    rw [← current_reflect]
    refine tendsto_nhds_unique ?_ h
    apply tendsto_const_nhds.congr
    intro x
    change _ = current (reflect (F ρ _ (M.combo (-Real.log x) (c i)))) (F ρ _ _)
    rw [← star_F, ← flux]
    exact W_const (star_sol (M.combo_sol one_pos _)) (M.combo_sol one_pos _) t _
  · intro i j
    have h := (current_cont.tendsto (bd i,bd j)).comp ((hi i).prodMk_nhds (hi j))
    rw [← current_bd i j]
    refine tendsto_nhds_unique ?_ h
    apply tendsto_const_nhds.congr
    intro x
    change _ = current (F ρ _ (M.combo (-Real.log x) (c i))) (F ρ _ _)
    rw [← flux]
    exact W_const (M.combo_sol one_pos _) (M.combo_sol one_pos _) t _
