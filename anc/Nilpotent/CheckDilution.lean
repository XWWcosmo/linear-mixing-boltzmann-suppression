import Nilpotent.Reflection

/-! Section 6.3. The spectator bispectrum is an input. These statements
only concern the normalisation of a statistically independent contribution. -/
namespace Nilpotent.Check

private def products (p : Fin 3 → ℝ) := p 0 * p 1 + p 1 * p 2 + p 2 * p 0

/-- The common fraction applies at each of the three wavenumbers. -/
theorem spectator_weight (B : ℝ) (total sp : Fin 3 → ℝ)
    (hp : ∀ i, 0 < sp i) {f : ℝ} (hs : ∀ i, sp i = f * total i) :
    B / (total 0*total 1 + total 1*total 2 + total 2*total 0) =
    f^2 * (B / (sp 0*sp 1 + sp 1*sp 2 + sp 2*sp 0)) := by
  have hf : f ≠ 0 := by
    intro h
    have h₀ := hp 0
    rw [hs,h,zero_mul] at h₀
    exact lt_irrefl _ h₀
  have he : products sp = f^2 * products total := by
    unfold products
    rw [hs,hs,hs]
    ring
  change B / products total = f^2 * (B / products sp)
  rw [he,← mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero 2 hf)]

theorem dilution {s c d : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hd : c < d) :
    (s/(s+d))^2 < (s/(s+c))^2 := by
  have := hc.trans hd.le
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_left hs (by positivity)
    (add_lt_add_right hd s)) (by positivity) (by decide)

end Nilpotent.Check
