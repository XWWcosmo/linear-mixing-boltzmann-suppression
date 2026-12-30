import Nilpotent.ShortWave
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Positivity on the imaginary momentum axis

The first-order variables Q=q(iy), R=i r(iy) carry a real monotone
quadratic form on the positive far end. This avoids choosing individual
eigenvectors when several propagation speeds coincide.
-/
noncomputable section
namespace Nilpotent.General.Flow
open Complex Matrix Filter Reflection
open scoped Topology
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ} (f : Flow A M G)
    (x : V ι) {y : ℝ}

def axisQ (y : ℝ) := f.q x (y*I)
def axisR (y : ℝ) := I • f.r x (y*I)
def energy (y : ℝ) := (star (f.axisQ x y) ⬝ᵥ f.axisR x y).re

def axisPotential (M G : Matrix ι ι ℝ) (y : ℝ) (q : ι → ℂ) :=
  G.map ofReal *ᵥ q - ((y:ℂ)⁻¹)^2 • (M.map ofReal *ᵥ q + (1/4:ℂ) • q)

private theorem dArg (y : ℝ) : HasDerivAt (fun y : ℝ => y*I) I y := by
  simpa using! ((hasDerivAt_id' (y:ℂ)).mul_const I).comp_ofReal

private theorem arg_mem (hy : 0 < y) : -I*(y*I) ∈ slitPlane := by
  simpa [Incoming.point] using Incoming.slit (.inl hy : 0 < y ∨ (0:ℝ) ≠ 0)

theorem dQ (hy : 0 < y) : HasDerivAt (f.axisQ x)
    (f.axisR x y + (y:ℂ)⁻¹ • (A.map ofReal *ᵥ f.axisQ x y)) y := by
  apply ((f.dq x (arg_mem hy)).scomp y (dArg y)).congr_deriv
  rw [smul_add,smul_smul,mul_inv, mul_left_comm I, mul_inv_cancel₀ I_ne_zero,mul_one]
  rfl

theorem dR (hy : 0 < y) : HasDerivAt (f.axisR x)
    (axisPotential M G y (f.axisQ x y) + (y:ℂ)⁻¹ • (A.map ofReal *ᵥ f.axisR x y)) y := by
  apply (((f.dr x (arg_mem hy)).scomp y (dArg y)).const_smul I).congr_deriv
  rw [smul_smul,I_mul_I]
  have h : ((y*I)⁻¹)^2 = -((y:ℂ)⁻¹)^2 := by
    rw [inv_pow,mul_pow,I_sq,mul_neg_one,inv_neg,inv_pow]
  rw [h,mul_inv,show I⁻¹ = -I by field_simp [I_ne_zero]; simp]
  simp only [axisPotential,axisQ,axisR,mulVec_smul]
  module

private theorem dot_deriv {g h : ℝ → ι → ℂ} {a b : ι → ℂ}
    (hg : HasDerivAt g a y) (hh : HasDerivAt h b y) :
    HasDerivAt (fun s => (star (g s) ⬝ᵥ h s).re)
      (star a ⬝ᵥ h y + star (g y) ⬝ᵥ b).re y := by
  have hd : HasDerivAt (fun s => star (g s) ⬝ᵥ h s) (star a ⬝ᵥ h y + star (g y) ⬝ᵥ b) y := by
    unfold dotProduct
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hg.star i).mul (hasDerivAt_pi.mp hh i)
  exact reCLM.hasFDerivAt.comp_hasDerivAt y hd

private theorem collapse (ha : Aᵀ = -A) (q r a b : ι → ℂ) (y : ℝ) :
    star (a + (y:ℂ)⁻¹ • (A.map ofReal *ᵥ q)) ⬝ᵥ r +
      star q ⬝ᵥ (b + (y:ℂ)⁻¹ • (A.map ofReal *ᵥ r)) = star a ⬝ᵥ r + star q ⬝ᵥ b := by
  have hh : (A.map ofReal)ᴴ = -A.map ofReal := by
    rw [← conjTranspose_map _ (by intro z; simp),conjTranspose_eq_transpose_of_trivial,
      ha, Matrix.map_neg _ ofReal_neg]
  rw [star_add,add_dotProduct,star_smul,star_inv₀,Complex.star_def,conj_ofReal,
    smul_dotProduct,star_mulVec,hh,vecMul_neg,neg_dotProduct,dotProduct_add,dotProduct_smul,
    dotProduct_mulVec]
  simp only [smul_eq_mul]
  ring

variable (ha : Aᵀ = -A)
include ha
theorem dEnergy (hy : 0 < y) : HasDerivAt (f.energy x)
    (mass (f.axisR x y) + (star (f.axisQ x y) ⬝ᵥ axisPotential M G y (f.axisQ x y)).re) y := by
  apply (dot_deriv (f.dQ x hy) (f.dR x hy)).congr_deriv
  rw [collapse ha,add_re,show star (f.axisR x y) ⬝ᵥ f.axisR x y =
    ↑(mass (f.axisR x y)) from innerRow_self _, ofReal_re]

theorem dMass (hy : 0 < y) :
    HasDerivAt (fun t => mass (f.axisQ x t)) (2*f.energy x y) y := by
  have h (z : ι → ℂ) : (star z ⬝ᵥ z).re = mass z := by
    change (innerRow z z).re = _
    rw [innerRow_self,ofReal_re]
  simp_rw [← h]
  apply (dot_deriv (f.dQ x hy) (f.dQ x hy)).congr_deriv
  have h' (q r : ι → ℂ) : (star r ⬝ᵥ q).re = (star q ⬝ᵥ r).re := by
    have he := Matrix.star_dotProduct_star r (star q)
    rw [star_star] at he
    rw [he,star_def,conj_re]
  rw [collapse ha,add_re,h',energy,two_mul]

variable {Y : ℝ} (hY : 0 < Y)
    (hp : ∀ y ≥ Y, ∀ q, 0 ≤ (star q ⬝ᵥ (G.map ofReal *ᵥ q -
      ((y:ℂ)⁻¹)^2 • (M.map ofReal *ᵥ q + (1/4:ℂ) • q))).re)
include hY hp

theorem energy_nonpos {x : V ι}
    (hq : Tendsto (fun y : ℝ => f.q x (y*I)) atTop (𝓝 0))
    (hr : Tendsto (fun y : ℝ => f.r x (y*I)) atTop (𝓝 0)) :
    ∀ y ≥ Y, f.energy x y ≤ 0 := by
  have hm : MonotoneOn (f.energy x) (Set.Ici Y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici Y)
    · exact fun y hy => (f.dEnergy x ha (hY.trans_le hy)).continuousAt.continuousWithinAt
    · exact fun y hy => (f.dEnergy x ha (hY.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt
    intro y hy
    have h₀ : Y ≤ y := interior_subset hy
    rw [(f.dEnergy x ha (hY.trans_le h₀)).deriv]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hp y h₀ _)
  have h : Continuous (fun z : V ι => (star z.1 ⬝ᵥ I • z.2).re) := by
    unfold dotProduct
    fun_prop
  have hl : Tendsto (f.energy x) atTop (𝓝 0) := by
    simpa only [Function.comp_def,star_zero,zero_dotProduct,zero_re] using!
      (h.tendsto _).comp (hq.prodMk_nhds hr)
  exact fun y hy => ge_of_tendsto hl
    ((eventually_ge_atTop y).mono fun _ hz => hm hy (hy.trans hz) hz)


omit hp in
private theorem bounded_Q {x : V ι} (he : ∀ y ≥ Y, f.energy x y ≤ 0) :
    ∀ y ≥ Y, mass (f.axisQ x y) ≤ mass (f.axisQ x Y) := by
  have hm : AntitoneOn (fun y => mass (f.axisQ x y)) (Set.Ici Y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici Y)
    · exact fun y hy => (f.dMass x ha (hY.trans_le hy)).continuousAt.continuousWithinAt
    · exact fun y hy => (f.dMass x ha (hY.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt
    intro y hy
    have h₀ : Y ≤ y := interior_subset hy
    rw [(f.dMass x ha (hY.trans_le h₀)).deriv]
    linarith [he y h₀]
  exact fun y hy => hm (Set.mem_Ici.mpr le_rfl) hy hy

private theorem bounded_R {x : V ι} (he : ∀ y ≥ Y, f.energy x y ≤ 0) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ ∀ n, mass (f.axisR x (s n)) ≤ 1 := by
  apply (frequently_iff_seq_forall (p:=fun y => mass (f.axisR x y) ≤ 1) (l:=atTop)).mp
  by_contra hf
  have hz : ∀ᶠ y in atTop, 1 < mass (f.axisR x y) := not_frequently.mp hf |>.mono fun _ h => lt_of_not_ge h
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hz.and (eventually_ge_atTop Y))
  have hd (y : ℝ) (hy : b ≤ y) := (f.dEnergy x ha (hY.trans_le (hb y hy).2)).fun_sub
    (hasDerivAt_id' y)
  have hm : MonotoneOn (fun y => f.energy x y - y) (Set.Ici b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici b)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    intro y hy
    have h₀ : b ≤ y := interior_subset hy
    rw [(hd y h₀).deriv]
    exact sub_nonneg.mpr (le_add_of_le_of_nonneg (hb y h₀).1.le (hp y (hb y h₀).2 _))
  let c := b - f.energy x b + 1
  have hc : b ≤ c := by unfold c; linarith [he b (hb b le_rfl).2]
  have hu := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hc) hc
  have hv := he c (hb c hc).2
  unfold c at hu hv
  linarith

omit ha hp hY in
private theorem small_dot {a b : ℕ → ι → ℂ} {K : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, mass (b n) ≤ K) :
    Tendsto (fun n => a n ⬝ᵥ b n) atTop (𝓝 0) := by
  have h (i : ι) : Tendsto (fun n => a n i * b n i) atTop (𝓝 0) := by
    apply (show Tendsto (fun n => a n i) atTop (𝓝 0) from tendsto_pi_nhds.mp ha i).zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a:=Real.sqrt K)
    filter_upwards [hb] with n hn
    change ‖b n i‖ ≤ Real.sqrt K
    rw [← Real.sqrt_sq (norm_nonneg (b n i))]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f:=fun j => ‖b n j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hn)
  simpa only [Finset.sum_const_zero] using!
    tendsto_finsetSum (f:=fun i n => a n i * b n i) (a:=fun _ => (0:ℂ)) Finset.univ (fun i _ => h i)

omit hY hp in
/-- Pair against any decaying solution. Only one sequence on which R is
bounded is needed, since the symplectic pairing has no y dependence. -/
theorem energy_pair (hm : Mᵀ = M) (hg : Gᵀ = G) (hY : 0 < Y)
    (hp : ∀ y ≥ Y, ∀ q, 0 ≤ (star q ⬝ᵥ (G.map ofReal *ᵥ q -
      ((y:ℂ)⁻¹)^2 • (M.map ofReal *ᵥ q + (1/4:ℂ) • q))).re)
    {x x' : V ι} (he : ∀ y ≥ Y, f.energy x y ≤ 0)
    (hq : Tendsto (fun y : ℝ => f.q x' (y*I)) atTop (𝓝 0))
    (hr : Tendsto (fun y : ℝ => f.r x' (y*I)) atTop (𝓝 0)) : W x x' = 0 := by
  obtain ⟨s,hs,hr'⟩ := f.bounded_R ha hY hp he
  have hq' : ∀ᶠ n in atTop, mass (f.axisQ x (s n)) ≤ mass (f.axisQ x Y) :=
    (hs.eventually (eventually_ge_atTop Y)).mono fun n hn => f.bounded_Q ha hY he _ hn
  have hrr : Tendsto (fun y => f.axisR x' y) atTop (𝓝 0) := by
    simpa only [smul_zero] using! hr.const_smul I
  have h1 := small_dot (hrr.comp hs) hq'
  have h2 := small_dot (hq.comp hs) (.of_forall hr')
  have hd := h1.sub h2
  rw [sub_zero] at hd
  have hc : -I*W x x' = 0 := by
    apply tendsto_nhds_unique _ hd
    apply tendsto_const_nhds.congr
    intro n
    rw [neg_mul, ← mul_neg,← f.qr_pair ha hm hg x x' (s n*I)]
    simp only [Function.comp_apply,axisQ,axisR,W,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    rw [dotProduct_comm (f.r x' _),dotProduct_comm (f.q x' _)]
    ring
  exact (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr I_ne_zero)

end Nilpotent.General.Flow
