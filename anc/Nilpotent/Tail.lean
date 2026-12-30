import Nilpotent.Window

/-! Certified two-sided Euler-product tail at the massless edge. -/
noncomputable section
namespace Nilpotent.Cert
open Real Filter Signals Vertical
open scoped Topology

def term (x : ℝ) (j : ℕ) :=
    ((2*(j:ℝ)+3/2)^2 + x^2)^2 /
    (((2*(j:ℝ)+3/2)^2+2*x^2+9/4)^2 - 4*x^2*(x^2+9/4))
def blockP (x : ℝ) (n : ℕ) := ∏ j ∈ Finset.range n, term x j

theorem tend (x : ℝ) :
    Tendsto (fun n => blockP x (n+1)) atTop (𝓝 (1 / R x (free x))) := by
  have u := P_limit (show (0:ℝ)<3/4 by norm_num) (x/2) ((free x+x)/2)
  have v := P_limit (show (0:ℝ)<3/4 by norm_num) (x/2) ((free x-x)/2)
  rw [R,one_div,inv_div,sq]
  have g := u.mul v
  rw [div_mul_div_comm] at g
  apply g.congr
  intro n
  rw [P,P,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have w : free x^2 = x^2+9/4 := sq_sqrt (by positivity)
  rw [div_mul_div_comm,term]
  have z : ((3/4+(j:ℝ))^2+((free x+x)/2)^2)*((3/4+(j:ℝ))^2+((free x-x)/2)^2) =
      (((2*(j:ℝ)+3/2)^2+2*x^2+9/4)^2 - 4*x^2*(x^2+9/4))/16 := by
    linear_combination (2*(2*(j:ℝ)+3/2)^2+free x^2-x^2+9/4)*w/16
  rw [z,show ((3/4+(j:ℝ))^2+(x/2)^2)*((3/4+(j:ℝ))^2+(x/2)^2) =
    ((2*(j:ℝ)+3/2)^2+x^2)^2/16 by ring,div_div_div_cancel_right₀ (by norm_num)]

def y (n : ℕ) := 1/(4*(n:ℝ)+1)

lemma local_est {x : ℝ} (h : x=0.548705 ∨ x=0.548715) (j : ℕ) (hj : 64 ≤ j) :
    exp (5.104*(y (j+1)-y j)) ≤ term x j ∧ term x j ≤ exp (5.098*(y (j+1)-y j)) := by
  have a : (64:ℝ) ≤ j := by exact_mod_cast hj
  let z := (2*(j:ℝ)+3/2)^2
  have b : 16700 ≤ z := by unfold z; nlinarith
  have p : 0 < z-1 := by linarith
  have d : y (j+1)-y j = -1/(z-1) := by
    unfold y; push_cast; field_simp; unfold z; ring
  have u : 0 < (z+x^2)^2 := by have : 0 < z := by linarith
                               positivity
  have v : 0 < (z+2*x^2+9/4)^2-4*x^2*(x^2+9/4) := by
    rcases h with rfl | rfl <;> nlinarith
  rw [d]
  unfold term
  change exp _ ≤ (z+x^2)^2 / ((z+2*x^2+9/4)^2-4*x^2*(x^2+9/4)) ∧ (z+x^2)^2 / ((z+2*x^2+9/4)^2-4*x^2*(x^2+9/4)) ≤ _
  constructor
  · rw [show 5.104 * (-1 / (z-1)) = -(5.104/(z-1)) by ring, exp_neg,← one_div,
        div_le_div_iff₀ (exp_pos _) v, one_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) u.le)
    field_simp
    rcases h with rfl | rfl <;> nlinarith [mul_nonneg (sub_nonneg.mpr b)
      (show 0 ≤ z by linarith)]
  · refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ v]
    field_simp
    rcases h with rfl | rfl <;> nlinarith [mul_nonneg (sub_nonneg.mpr b)
      (show 0 ≤ z by linarith)]

lemma finite {x : ℝ} (h : x=0.548705 ∨ x=0.548715) (hp : 0 < blockP x 64)
    {n : ℕ} (hn : 64 ≤ n) :
    blockP x 64 * exp (5.104*(y n-y 64)) ≤ blockP x n ∧
    blockP x n ≤ blockP x 64 * exp (5.098*(y n-y 64)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨u,v⟩ := local_est h n hn
    have eq : blockP x (n+1) = blockP x n * term x n := Finset.prod_range_succ _ _
    have f (a : ℝ) : exp (a*(y (n+1)-y 64)) =
        exp (a*(y n-y 64)) * exp (a*(y (n+1)-y n)) := by rw [← exp_add]; congr 1; ring
    rw [eq,f,f 5.098,←mul_assoc,←mul_assoc]
    exact ⟨mul_le_mul ih.1 u (exp_pos _).le (le_trans (by positivity) ih.1),
      mul_le_mul ih.2 v (le_trans (exp_pos _).le u) (by positivity)⟩

theorem tail {x : ℝ} (h : x=0.548705 ∨ x=0.548715) (hp : 0 < blockP x 64) :
    blockP x 64 * exp (-(5.104/257)) ≤ 1/R x (free x) ∧
    1/R x (free x) ≤ blockP x 64 * exp (-(5.098/257)) := by
  have u : Tendsto (fun n : ℕ => y (n+1)) atTop (𝓝 0) := by
    unfold y
    apply Tendsto.const_div_atTop
    apply tendsto_atTop_add_const_right
    apply Tendsto.const_mul_atTop (by norm_num)
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have v (k : ℝ) := ((Real.continuous_exp.tendsto _).comp
    ((u.sub_const (y 64)).const_mul k)).const_mul (blockP x 64)
  have f := (eventually_ge_atTop 64).mono fun n hn =>
    finite h hp (show 64 ≤ n+1 by omega)
  have l := le_of_tendsto_of_tendsto (v 5.104) (tend x) (f.mono fun _ a => a.1)
  have r := le_of_tendsto_of_tendsto (tend x) (v 5.098) (f.mono fun _ a => a.2)
  norm_num [y] at l r ⊢
  exact ⟨l,r⟩
end Nilpotent.Cert
