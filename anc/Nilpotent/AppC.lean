import Nilpotent.AppendixC
import Nilpotent.Hamiltonian

/-! Appendix C. Arbitrary real linear probes on phase space include
both field projections and probes involving a covariant derivative. -/
noncomputable section
namespace Nilpotent.AppC
open General Reflection Complex Matrix AppendixC
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι]

/-- The projection of the initial data at any time. Only the stated
pairing and annihilation of the decaying remainder enter. -/
theorem extract {P C Y : V ι} (hc : W P C ≠ 0) (hy : W P Y = 0) (c : ℂ) :
    W P (c • C + Y) / W P C = c := by
  have h : W P (c • C + Y) = c * W P C + W P Y := by
    change form P _ = _
    rw [map_add,map_smul]
    rfl
  rw [h,hy,add_zero,mul_div_cancel_right₀ _ hc]

theorem scale_invariant {P C : V ι} (a : ℂ) (ha : a ≠ 0) (L : V ι →ₗ[ℂ] ℂ) :
    L (a • P) / W (a • P) C = L P / W P C := by
  have h : W (a • P) C = a * W P C := by simpa using W_smul P C a 1
  rw [map_smul,smul_eq_mul,h,mul_div_mul_left _ _ ha]

variable [DecidableEq ι]
omit [DecidableEq ι] in
theorem represent (L : V ι →ₗ[ℂ] ℂ) (hr : ∀ x, L (star x) = conj (L x)) :
    ∃ Y : V ι, star Y = Y ∧ ∀ x : V ι, W Y x = L x := by
  let B : V ι →ₗ[ℂ] (V ι →ₗ[ℂ] ℂ) := {
    toFun := form
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      simp [form,W,add_dotProduct]
      ring
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro z
      simp [form,W,smul_dotProduct,mul_sub] }
  have hi : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro x hx
    exact W_nondegenerate x (fun y => DFunLike.congr_fun hx y)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B) (by simp)).mp hi
  obtain ⟨Y,h⟩ := hs L
  have h' (x) : W Y x = L x := DFunLike.congr_fun h x
  refine ⟨Y, hi ?_, h'⟩
  apply LinearMap.ext
  intro z
  change W (star Y) z = W Y z
  simpa [h',hr] using W_star Y (star z)

theorem real_probe (u : ι → V ι) (hx : ∀ i j, W (u i) (u j) = 0)
    (hy : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    {P C : V ι} (hp : star P = P) (hc : star C = C)
    (_hd : W P C ≠ 0) (L : V ι →ₗ[ℂ] ℂ) (hr : ∀ x, L (star x) = conj (L x)) :
    let a := fun i => W P (u i) / W P C
    let b := fun i => L (u i)
    innerRow a b - innerRow b a = -I * L P / W P C := by
  intro a b
  obtain ⟨Y,hy',hl⟩ := represent L hr
  have h := symplectic_identity u hx hy P Y
  have hY : readout Y u = b := funext (fun i => hl (u i))
  have hreal : conj (W P C) = W P C := by rw [← W_star,hp,hc]
  rw [hp,hy',W_swap P Y,hl,hY] at h
  simp only [innerRow_sum,readout] at h
  simp only [innerRow_sum,a,map_div₀,hreal,div_mul_eq_mul_div,← mul_div_assoc,
    ← Finset.sum_div,← sub_div,← h,mul_neg,neg_mul]

/-- Both basis functions solve F'' - (2/z) F' + F = 0.
The equation is written without division and is valid even at zero. -/
theorem free_equation (H k z : ℝ) :
    z * deriv (deriv F₀) z - 2*deriv F₀ z + z*F₀ z = 0 ∧
    z * deriv (deriv (F₃ H k)) z - 2*deriv (F₃ H k) z + z*F₃ H k z = 0 ∧
    F₀ 0 = 1 ∧ F₃ H k 0 = 0 ∧ wave 0 = I := by
  have d₀ (w : ℝ) : HasDerivAt F₀ (w*Real.cos w) w := by
    apply ((Real.hasDerivAt_cos w).add ((hasDerivAt_id' w).fun_mul
      (Real.hasDerivAt_sin w))).congr_deriv
    ring
  have d₃ (w : ℝ) : HasDerivAt (F₃ H k) (H^2/k^3*(w*Real.sin w)) w := by
    apply (((Real.hasDerivAt_sin w).sub ((hasDerivAt_id' w).fun_mul
      (Real.hasDerivAt_cos w))).const_mul (H^2/k^3)).congr_deriv
    ring
  rw [show deriv F₀ = fun w => w*Real.cos w from funext fun w => (d₀ w).deriv,
      show deriv (F₃ H k) = fun w => H^2/k^3*(w*Real.sin w)
        from funext fun w => (d₃ w).deriv]
  rw [((hasDerivAt_id' z).fun_mul (Real.hasDerivAt_cos z)).deriv,
    (((hasDerivAt_id' z).fun_mul (Real.hasDerivAt_sin z)).const_mul (H^2/k^3)).deriv]
  simp [F₀,F₃,wave]
  constructor <;> ring

theorem free_commutator {H k : ℝ} (hH : 0 < H) (hk : 0 < k) (z : ℝ) :
    let w := (↑(H^2/(2*k^3) : ℝ):ℂ)*wave 0*conj (wave z)
    w = clockW H k z ∧ w - conj w = -I * F₃ H k z := by
  intro w
  have hw : w = clockW H k z := by
    unfold w
    rw [(free_equation H k z).2.2.2.2,← ordered hH hk z]
    push_cast
    ring
  exact ⟨hw,hw.symm ▸ reversed H k z⟩
end Nilpotent.AppC
