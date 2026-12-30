import Nilpotent.Wronskian
import Nilpotent.Power

/-! # Matching both ends of the conserved product -/
noncomputable section
namespace Nilpotent.Legendre
open Complex Frobenius Filter Topology
variable {m ρ : ℝ}

private theorem product_error {X U G : ℝ → ℂ} {a b : ℂ} (hx : Tendsto X atTop (𝓝 a))
    (hg : Tendsto G atTop (𝓝 b)) (hu : ∀ y : ℝ, ‖U y‖ ≤ ‖G y‖) :
    Tendsto (fun y => (X y - a)*U y) atTop (𝓝 0) := by
  have h := hx.sub_const a
  rw [sub_self] at h
  apply h.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a:=‖b‖+1)
  filter_upwards [hg.norm.eventually (gt_mem_nhds (show ‖b‖ < ‖b‖+1 by linarith))] with y hy
  exact (hu y).trans hy.le

private theorem product_id {r x y xp yp a b ap bp c : ℂ} (hr : r ≠ 0) :
    (r*(a+I*b)+r*(ap+I*bp))*c +
    ((r⁻¹*x-c)*(r*ap) - (r⁻¹*xp- -c)*(r*a) -
     I*((r⁻¹*y- -c)*(r*bp) - (r⁻¹*yp-c)*(r*b))) =
      ap*x-a*xp-I*(bp*y-b*yp) := by
  field_simp
  ring

private theorem estimate {U : ℝ → ℂ} {a b : ℂ} {A B : ℝ → ℝ}
    (hu : Tendsto U atTop (𝓝 a)) (hg : Tendsto (Sol.grow ρ A B) atTop (𝓝 b)) :
    Tendsto (fun y => (U y-a)*(mul ρ y * (A y:ℂ))) atTop (𝓝 0) ∧
    Tendsto (fun y => (U y-a)*(mul ρ y * (B y:ℂ))) atTop (𝓝 0) := by
  exact ⟨product_error hu hg (fun y => (Sol.grow_bound ρ A B y).1),
    product_error hu hg (fun y => (Sol.grow_bound ρ A B y).2)⟩

theorem match_pair (M : Modes 1 m ρ 1) (c : V) (f : Sol (m+ρ^2-2) ρ)
    (hq : 0 < m+ρ^2-2) (hρ : 0 < ρ) {l : ℂ} (hl : Tendsto f.out atTop (𝓝 l))
    (hx : Tendsto (fun y => (mul ρ y)⁻¹ * X ρ y (axis M c y)) atTop (𝓝 (coeff ρ)))
    (hy : Tendsto (fun y => (mul ρ y)⁻¹ * Y y (axis M c y)) atTop (𝓝 (-coeff ρ)))
    (hxp : Tendsto (fun y => (mul ρ y)⁻¹ * Xp ρ y (axis M c y)) atTop (𝓝 (-coeff ρ)))
    (hyp : Tendsto (fun y => (mul ρ y)⁻¹ * Yp y (axis M c y)) atTop (𝓝 (coeff ρ))) :
    (f.Ap 0:ℂ)*c 0 = coeff ρ * goal ρ l / ρ := by
  obtain ⟨ga,gp⟩ := f.growth hq hρ hl
  have ex := (estimate hx gp).1
  have ey := (estimate hy gp).2
  have ex' := (estimate hxp ga).1
  have ey' := (estimate hyp ga).2
  have h := ((ga.add gp).mul_const (coeff ρ)).add ((ex.sub ex').sub ((ey.sub ey').const_mul I))
  simp only [sub_zero,mul_zero,add_zero] at h
  have he : (goal ρ l/(2*ρ)+goal ρ l/(2*ρ))*coeff ρ = coeff ρ*goal ρ l/ρ := by ring
  rw [he] at h
  refine tendsto_nhds_unique ?_ h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [← pair_value M c f hq hρ hy]
  have hn : mul ρ y ≠ 0 := mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  exact (product_id (x:=X ρ y (axis M c y)) (y:=Y y (axis M c y)) (xp:=Xp ρ y (axis M c y))
    (yp:=Yp y (axis M c y)) (a:=f.A y) (ap:=f.Ap y) (b:=f.B y) (bp:=f.Bp y) (c:=coeff ρ) hn).symm
