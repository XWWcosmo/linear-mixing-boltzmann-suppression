import Nilpotent.AppC
import Nilpotent.Ordering

/-! The frozen-clock commutator as an operator identity on all occupation
coefficients at a fixed Fourier mode. No vacuum matrix element is taken. -/
noncomputable section
namespace Nilpotent
open General Reflection Complex Many
open scoped ComplexConjugate

namespace Many
variable {ι : Type*} [DecidableEq ι]

/-- The two oscillator labels can differ, even for a single field projection. -/
theorem op_comm (a b c d : ℂ) (i j : ι) (f : State ι) (n : ι → ℕ) :
    op a b i (op c d j f) n - op c d j (op a b i f) n =
      if i = j then (a*d-c*b)*f n else 0 := by
  have ha := congrFun (ac i j f) n
  have hb := congrFun (ac j i f) n
  rw [twice,twice,aa i j,cc i j]
  by_cases h : i = j
  · subst j
    simp only [ite_true,Pi.sub_apply] at ha ⊢
    rw [sub_eq_iff_eq_add.mp ha]
    ring
  simp only [ite_eq_right h,ite_eq_right (Ne.symm h),Pi.zero_apply,Pi.sub_apply] at ha hb ⊢
  rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb]
  ring

variable [Fintype ι]

theorem field_twice (a b : ι → ℂ) (f : State ι) (n : ι → ℕ) :
    field a (field b f) n =
      ∑ i, ∑ j, op (a i) (conj (a i)) i (op (b j) (conj (b j)) j f) n := by
  simp only [field,op,ann,cre,Finset.mul_sum,← Finset.sum_add_distrib]

/-- The commutator of two arbitrary real linear observables is a scalar
multiple of the identity on all number coefficients. -/
theorem field_comm (a b : ι → ℂ) (f : State ι) :
    field a (field b f) - field b (field a f) =
      (innerRow a b - innerRow b a) • f := by
  funext n
  rw [Pi.sub_apply,field_twice,field_twice]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib,op_comm,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Pi.smul_apply,smul_eq_mul,innerRow_sum,Finset.sum_mul]
end Many

namespace AppC
variable {ι : Type*} [DecidableEq ι] [Fintype ι] (u : ι → V ι)
    (hx : ∀ i j, W (u i) (u j) = 0)
    (hy : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    {P C : V ι} (hp : star P = P) (hP : P ≠ 0) (hc : star C = C)
    (a : ι → ℂ) (hY : ∀ i, W P (u i - a i • C) = 0)

include hx hy hp hP hY
/-- The decaying remainder is annihilated by P. Completeness already
precludes a zero denominator for any nonzero choice of P. -/
theorem clock_row :
    W P C ≠ 0 ∧ a = fun i => W P (u i) / W P C := by
  have he (i : ι) : W P (u i) = a i * W P C := by
    have hi : form P (u i - a i • C) = 0 := hY i
    rw [map_sub,map_smul] at hi
    exact sub_eq_zero.mp hi
  have hd : W P C ≠ 0 := by
    intro hz
    have h := readout_pos hP hp u hx hy
    simp [mass,readout,he,hz] at h
  exact ⟨hd,funext fun i => (eq_div_iff hd).mpr (he i).symm⟩

include hc
theorem operator_probe (L : V ι →ₗ[ℂ] ℂ) (hr : ∀ x, L (star x) = conj (L x)) (f : State ι) :
    let b := fun i => L (u i)
    field a (field b f) - field b (field a f) = (-I * L P / W P C) • f := by
  intro b
  obtain ⟨hd,he⟩ := clock_row u hx hy hp hP a hY
  rw [field_comm,he]
  exact congrArg (fun z : ℂ => z • f) (real_probe u hx hy hp hc hd L hr)

theorem operator_field (j : ι) (f : State ι) :
    let b := fun i => (u i).1 j
    field a (field b f) - field b (field a f) = (-I * P.1 j / W P C) • f := by
  intro b
  obtain ⟨hd,he⟩ := clock_row u hx hy hp hP a hY
  rw [field_comm,he]
  exact congrArg (fun z : ℂ => z • f) (clock_commutator u hx hy hp hc hd j)
end AppC
end Nilpotent

namespace Nilpotent.AppC
open General General.Even Complex Matrix Filter Many
open scoped Topology ComplexConjugate

/-- Apply the commutator on any real slice. The input about the remainder is
its future decay in physical variables. The pairing, including its nonzero
denominator, follows from the symplectic flow and the canonical columns. -/
theorem operator_at_time {ι : Type*} [DecidableEq ι] [Fintype ι]
    {A M G : Matrix ι ι ℝ} (g : Flow A M G)
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    (u : ι → V ι) (hx : ∀ i j, W (u i) (u j) = 0)
    (hy : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    {p : ℕ → V ι} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p) (hn : p 0 ≠ 0)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    {C : V ι} (hc : star C = C)
    (a : ι → ℂ) (hd : ∀ i, Tendsto (g.physical (u i - a i • C)) atTop (𝓝 0))
    (L : V ι →ₗ[ℂ] ℂ) (hr : ∀ x, L (star x) = conj (L x)) (t : ℝ) (f : State ι) :
    let P := cseries (-3/2) p 0
    let b := fun i => L (g.physical (u i) t)
    W P C ≠ 0 ∧
      field a (field b f) - field b (field a f) =
        (-I * L (g.physical P t) / W P C) • f := by
  intro P b
  have hP : P ≠ 0 := g.mode_ne ha hm hg hp hn
  have hY (i : ι) : W P (u i - a i • C) = 0 := by
    simpa [W] using g.freeze_pair ha hm hg hp (hd i)
  let R : V ι →ₗ[ℂ] ℂ := (exp ((-3/2:ℂ)*t)) • (L.comp (g.Y t))
  have he (x : V ι) : R x = L (g.physical x t) := by
    simp [R,Flow.physical]
  have hr' (x : V ι) : R (star x) = conj (R x) := by
    simp only [R,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,
      g.reality ha hm hg,conj_ofReal,hr,map_mul,← exp_conj,map_div₀,map_neg,map_ofNat]
  refine ⟨(clock_row u hx hy hpr hP a hY).1, ?_⟩
  have hh := operator_probe u hx hy hpr hP hc a hY R hr' f
  simpa only [he] using hh
end Nilpotent.AppC
