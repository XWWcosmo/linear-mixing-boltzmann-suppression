import Nilpotent.Weight
/-! Analysis of the two explicit expressions on pp. 27–30.  C and Q are
squared amplitudes, not definitions of physical propagators. -/
noncomputable section
namespace Nilpotent.Signals
open Vertical Filter Real
open scoped Topology

def D (x : ℝ) := 1 - exp (-(π*x))
def E (x : ℝ) := weight x * exp (π*x/2)
def C (μ l : ℝ) := 2 * sinh (π*l/2)^2 / (μ*sinh (2*π*μ))
def R (μ l : ℝ) := weight μ ^ 2 / (weight (l+μ) * weight (l-μ))
def Q (μ l : ℝ) := C μ l / R μ l

theorem Dmono : StrictMono D := by
  intro a b h
  unfold D; gcongr

theorem Dzero : D 0 = 0 := by simp [D]
theorem Dpos {x : ℝ} (hx : 0 < x) : 0 < D x := Dzero ▸ Dmono hx
theorem Dlt (x : ℝ) : D x < 1 := sub_lt_self _ (exp_pos _)
theorem Epos (x : ℝ) : 0 < E x := mul_pos (wpos x) (exp_pos _)
theorem Rpos (μ l : ℝ) : 0 < R μ l :=
  div_pos (pow_pos (wpos μ) _) (mul_pos (wpos _) (wpos _))
theorem Emono : Monotone E := by
  intro a b h
  unfold E
  refine (mul_le_mul_of_nonneg_right (growth h) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]; congr 2; ring

lemma Dlim : Tendsto D atTop (𝓝 1) := by
  have u : Tendsto (fun x : ℝ => π*x) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  unfold D
  simpa! [Function.comp_def,D] using (tendsto_exp_neg_atTop_nhds_zero.comp u).const_sub 1

lemma Cexp (μ l : ℝ) :
    C μ l = exp (π*l-2*π*μ)*D l^2 / (μ*D (4*μ)) := by
  have f (x : ℝ) : sinh x = exp x * (1-exp (-(x+x)))/2 := by
    rw [sinh_eq, mul_sub, mul_one, ← exp_add, show x+ -(x+x) = -x by ring]
  unfold C D
  rw [f,f, show π*l/2+π*l/2 = π*l by ring, show 2*π*μ+2*π*μ = π*(4*μ) by ring,
      div_pow, mul_pow, sq (exp _), ← exp_add, show π*l/2+π*l/2 = π*l by ring, exp_sub]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

lemma C_from_pair (μ l : ℝ) :
    (exp (-(π*μ)))^2 * (exp (π*l)-1)^2 /
      (exp (π*l)*(1-(exp (-(π*μ)))^4)) / μ = C μ l := by
  rw [Cexp, exp_sub]
  unfold D
  rw [show π*(4*μ) = π*μ+π*μ+(π*μ+π*μ) by ring, show 2*π*μ = π*μ+π*μ by ring]
  simp only [exp_neg, exp_add]
  rw [show exp (π*l) - 1 = exp (π*l)*(1-(exp (π*l))⁻¹) by
        rw [mul_sub, mul_one, mul_inv_cancel₀ (exp_pos _).ne']]
  simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
  ring_nf
  field_simp
  ring

lemma Qexp (μ l : ℝ) :
    Q μ l = D l^2 * E (l+μ) * E (l-μ) / (μ*D (4*μ)*E μ^2 * exp (π*μ)) := by
  rw [Q,Cexp,R]
  unfold E
  rw [mul_pow (weight μ), sq (exp _), ← exp_add, show π*μ/2+π*μ/2=π*μ by ring,
      show π*l-2*π*μ = π*(l+μ)/2 + π*(l-μ)/2 - (π*μ+π*μ) by ring, exp_sub, exp_add, exp_add]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

theorem Qmono {μ : ℝ} (h : 0 < μ) : StrictMonoOn (Q μ) (Set.Ici 0) := by
  intro x hx y _ he
  have dx : 0 ≤ D x := Dzero ▸ Dmono.monotone (show 0 ≤ x from hx)
  have a := Dpos (show 0 < 4*μ by positivity)
  have b := Epos μ
  rw [Qexp,Qexp]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos _ (Emono (sub_le_sub_right he.le _)) _ (Epos _)
  · apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos _ (Emono (add_le_add_left he.le μ)) _ (Epos _)
    · exact pow_lt_pow_left₀ (Dmono he) dx (by norm_num)
    · positivity
  · exact mul_nonneg (sq_nonneg _) (Epos _).le

theorem Qzero (μ : ℝ) : Q μ 0 = 0 := by simp [Q,C]
theorem Qcont (μ : ℝ) : Continuous (Q μ) := by
  have e : Continuous E := contW.mul (by fun_prop)
  simp_rw [funext (Qexp μ)]
  apply Continuous.div_const
  unfold D; fun_prop

theorem Elim : Tendsto (fun x => E x ^ 2 / (2*π^2*x)) atTop (𝓝 1) := by
  apply correction_limit.congr
  intro x
  rw [correction, E, mul_pow, sq (exp _), ← exp_add,
    show π*x/2+π*x/2=π*x by ring, exp_neg]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

end Nilpotent.Signals
