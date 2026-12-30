import Nilpotent.Rays
import Nilpotent.Triangular
import Nilpotent.CCR

/-! From the positive real BD boundary condition to the measured two-field
residue. No negative-axis values or symplectic normalizations are assumed. -/
noncomputable section
namespace Nilpotent.Incoming
open Filter Complex Frobenius Dynamics Reflection
open scoped ComplexConjugate Topology
variable {m ρ : ℝ} (M : Modes 1 m ρ 1)
variable (hm : 9*(1:ℝ)^2/4 < m+ρ^2)

theorem transported {c : V} {i : J} (h : Asym M c (bd i)) {q : Data}
    (hq : Asym M (Modes.twist (mu 1 m ρ) c) q) :
    back ρ q = bd i := by
  have hx := wave_sol M c
  have r := (ray_iff M c (bd i)).mpr h
  have b := neg_ray M hq
  have u : ∀ j, s j ≠ 1 → bd i j = 0 := by
    intro j hj; fin_cases j
    · exact False.elim (hj (by simp [s]))
    · ext; simp [bd]
  have a := Triangular.transfer s (bd i) (back ρ q)
    (fun y x => G ρ y (wave M c) (point x y)) (ctrl_nn m ρ 0) u (along hx)
    (fun _ hy => up hx (by linarith) (.inl rfl) r)
    (fun _ hy => up hx (by linarith) (.inr rfl) b)
  exact funext fun j => a j (by fin_cases j <;> norm_num [s])

lemma back_inj (ρ : ℝ) : Function.Injective (back ρ) := by
  intro p q e
  funext j i
  have a := congrFun (congrFun e (1-j)) i
  simp only [back,sub_sub_cancel] at a
  exact mul_left_cancel₀ (neg_ne_zero.mpr (ofReal_ne_zero.mpr (Real.exp_pos _).ne')) a

lemma reflected_bd (ρ : ℝ) (i : J) : back ρ
    ((-↑(Real.exp (-Real.pi*ν ρ i)) : ℂ) • reflect (bd (1-i))) = bd i := by
  have eq : (Real.exp (ν ρ i * Real.pi) : ℂ) * ↑(Real.exp (-Real.pi*ν ρ i)) = 1 := by
    rw [← ofReal_mul,← Real.exp_add,show ν ρ i * Real.pi + -Real.pi*ν ρ i = 0 by ring_nf,
      Real.exp_zero,ofReal_one]
  funext j k
  simp only [back,Pi.smul_apply,smul_eq_mul,reflect,bd,sub_sub_cancel]
  by_cases e : j=0 ∧ k=i
  · obtain ⟨rfl,rfl⟩ := e
    simp only [and_self,ite_true,conj_ofReal]
    linear_combination ↑(2*Real.sqrt 2) * eq
  ·
    simp [e]

include hm in
lemma star_asym {c : V} {p : Data} (hp : Asym M c p) (a : ℂ) :
    Asym M (a • mirrored c) (a • reflect p) := by
  have ct : Continuous reflect := by unfold reflect; fun_prop
  apply (((ct.tendsto _).comp hp).const_smul a).congr
  intro x
  rw [map_smul,← combo_star M hm,F_mul]
  exact congrArg (a • ·) (funext fun j => funext fun i => (F_star _ _ _ j i).symm)

include hm in
theorem reflected {c : J → V} (hi : ∀ i, Asym M (c i) (bd i)) (i : J) :
    Modes.twist (mu 1 m ρ) (c i) =
      (-↑(Real.exp (-Real.pi*ν ρ i)) : ℂ) • mirrored (c (1-i)) := by
  obtain ⟨q,hq⟩ := real_limits M (Modes.twist (mu 1 m ρ) (c i))
  have e := back_inj ρ ((transported M (hi i) hq).trans (reflected_bd ρ i).symm)
  rw [e] at hq
  exact (exists_unique M hm _).unique hq (star_asym M hm (hi (1-i)) _)

include hm in
theorem bd_residue (hρ : 0 ≤ ρ) {c : J → V} (hi : ∀ i, Asym M (c i) (bd i)) :
    ‖innerRow (Modes.clockRow c) (Modes.row c 2)‖^2 = Signals.C (mu 1 m ρ) ρ := by
  obtain ⟨hx,hy⟩ := incoming_pair M c hi 0
  have u := twist_eq (reflected M hm hi 0)
  have v := twist_eq (reflected M hm hi 1)
  rw [show -Real.pi*ν ρ 0 = -(Real.pi*ρ/2) by simp [ν,s]; ring_nf,
      show (1-0:J) = 1 by decide] at u
  rw [show -Real.pi*ν ρ 1 = Real.pi*ρ/2 by norm_num [ν,s]; ring_nf,
      show (1-1:J) = 0 by decide] at v
  apply M.residue c hm hx hy hρ
  · rw [u.1]; ring_nf
  · rw [u.2,neg_mul]; ring_nf
  · rw [v.2,neg_mul]; ring_nf
end Nilpotent.Incoming
