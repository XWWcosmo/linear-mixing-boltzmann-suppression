import Nilpotent.Bound
import Nilpotent.Projection

/-! Number coefficients of finite vacuum words at a fixed real Fourier mode.
No domain assumption on unbounded Hilbert space operators is needed. -/
noncomputable section
namespace Nilpotent.Many
open Complex Matrix Filter Topology Reflection General Channels
open scoped ComplexConjugate Classical
set_option maxHeartbeats 350000
variable {ι : Type*} [DecidableEq ι]
abbrev State (ι : Type*) := (ι → ℕ) → ℂ
def vac : State ι := fun n => if n = 0 then 1 else 0
def ann (i : ι) (f : State ι) : State ι := fun n =>
  ↑(Real.sqrt ((n i:ℝ)+1)) * f (n + Pi.single i 1)
def cre (i : ι) (f : State ι) : State ι := fun n =>
  ↑(Real.sqrt (n i)) * f (n - Pi.single i 1)

theorem annihilated (i : ι) : ann i vac = 0 := by
  funext n
  have h : n + Pi.single i 1 ≠ 0 := fun he => by
    simpa using congrFun he i
  simp [ann,vac,h]

theorem unique (f : State ι) (h0 : f 0 = 1) (hf : ∀ i, ann i f = 0) : f = vac := by
  funext n
  by_cases hn : n = 0
  · simp [vac,hn,h0]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h : Pi.single i 1 ≤ n := by
    intro j
    by_cases he : j = i
    · subst j;simpa using Nat.one_le_iff_ne_zero.mpr hi
    simp [Pi.single_eq_of_ne he]
  have e := congrFun (hf i) (n - Pi.single i 1)
  have hh : n - Pi.single i 1 + Pi.single i 1 = n := funext fun j => Nat.sub_add_cancel (h j)
  simp only [ann,hh,Pi.zero_apply] at e
  rw [vac,ite_eq_right hn]
  exact (mul_eq_zero.mp e).resolve_left (by apply ofReal_ne_zero.mpr;positivity)

variable [Fintype ι]
def field (u : ι → ℂ) (f : State ι) : State ι := fun n =>
  ∑ i, (u i * ann i f n + conj (u i) * cre i f n)

theorem first (u : ι → ℂ) (i : ι) : field u vac (Pi.single i 1) = conj (u i) := by
  rw [field,Finset.sum_eq_single i]
  · have h : (Pi.single i 1 : ι → ℕ) - Pi.single i 1 = 0 :=
      funext fun j => Nat.sub_self _
    simp [annihilated,cre,vac,h]
  · intro j _ h
    simp [annihilated,cre,Pi.single_eq_of_ne h]
  simp

theorem two_point (u w : ι → ℂ) : field u (field w vac) 0 = innerRow u w := by
  rw [field,innerRow_sum]
  simp [ann,cre,first]

variable {A M G : Matrix ι ι ℝ} (v : Vacuum A M G)

def qrow (j : ι) (t : ℝ) (i : ι) := (v.L *ᵥ v.f.q (v.u i) t) j
theorem uv (j k : ι) :
    Tendsto (fun t => field (qrow v j t) (field (qrow v k t) vac) 0)
      atTop (𝓝 (if j=k then 1/(2*(v.d j:ℂ)) else 0)) := by
  have h (i : ι) : Tendsto (fun t => qrow v i t - Pi.single i (incident v.d v.ν i t))
      atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro l
    have h := tendsto_pi_nhds.mp (asymptotic v.f v.hd (v.hi l)).1 i
    by_cases e : l = i
    · subst l;exact h
    simpa only [qrow,Pi.zero_apply,Pi.sub_apply,Pi.single_eq_of_ne e,Pi.single_eq_of_ne (Ne.symm e)] using h
  have e := Plane.row_limit (h j) (h k) (incident_norm v.d v.ν j) (incident_norm v.d v.ν k)
  rw [← tendsto_sub_nhds_zero_iff]
  apply e.congr
  intro t
  rw [two_point]
  congr 1
  rw [innerRow,dotProduct_single,Pi.star_apply,Pi.single_apply]
  by_cases h' : j = k
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,star_def,mul_comm,mul_conj,normSq_eq_norm_sq,
      incident_norm,div_pow,Real.sq_sqrt (by have := v.hd j;positivity)]
    push_cast;ring
  simp [h']

variable {μ : ℝ} {clock heavy : V ι} [Nonempty ι]
def row (j : ι) (t : ℝ) (i : ι) := (v.f.physical (v.u i) t).1 j

theorem late (r : Result v μ clock heavy) (j : ι) (hj : clock.1 j = 1) :
    Tendsto (fun t => field (row v j t) (field (row v j t) vac) 0)
      atTop (𝓝 (mass r.c : ℂ)) ∧
    ∀ w : ι → ℂ, Tendsto (fun t => field (row v j t) (field w vac) 0)
      atTop (𝓝 (innerRow r.c w)) := by
  have h : Tendsto (row v j) atTop (𝓝 r.c) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (fun x : V ι => x.1 j) := by fun_prop
    simpa [row,hj,Function.comp_def] using (hc.tendsto _).comp (r.limit i)
  have hh {y z : ℝ → ι → ℂ} {u w : ι → ℂ}
      (hy : Tendsto y atTop (𝓝 u)) (hz : Tendsto z atTop (𝓝 w)) :
      Tendsto (fun t => field (y t) (field (z t) vac) 0) atTop (𝓝 (innerRow u w)) := by
    simp only [two_point,innerRow_sum]
    apply tendsto_finsetSum
    intro i _
    exact (tendsto_pi_nhds.mp hy i).mul ((tendsto_pi_nhds.mp hz i).star)
  constructor
  · simpa only [innerRow_self] using hh h h
  intro w
  exact hh h (tendsto_const_nhds (x:=w))
end Nilpotent.Many

namespace Nilpotent.Many
open Complex Matrix Filter Topology Reflection General Channels General.Even
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
  {A M G : Matrix ι ι ℝ} {v : Vacuum A M G} {μ : ℝ} {clock heavy : V ι}

/-- The full field in the second slot, without inverting a late-time field matrix. -/
theorem mixed (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    (r : Result v μ clock heavy) (j : ι) (hj : clock.1 j = 1) (k : ι) (s : ℝ) :
    Tendsto (fun t => field (row v j t) (field (row v k s) vac) 0 /
      field (row v j t) (field (row v j t) vac) 0) atTop
      (𝓝 ((v.f.physical (mix r.c v.u) s).1 k / (mass r.c : ℂ))) := by
  have h := late v r j hj
  have e : innerRow r.c (row v k s) = (v.f.physical (mix r.c v.u) s).1 k := by
    simp only [innerRow_sum, row,Flow.physical,mix,map_sum,map_smul,
      v.f.reality ha hm hg,conj_ofReal,Finset.smul_sum,Prod.fst_sum,Finset.sum_apply,
      Prod.smul_fst,Pi.smul_apply,smul_eq_mul,Prod.fst_star,Pi.star_apply,star_def,
      map_mul,← exp_conj,map_div₀,map_neg,map_ofNat]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← e]
  exact (h.2 _).div h.1 (ofReal_ne_zero.mpr r.power.ne')

theorem physical_bound (r : Result v μ clock heavy) (d : ℂ)
    (h : singularShift r.S ≤ μ) :
    let F := cseries (I*μ) r.w 0
    ‖d * innerRow r.c (proj F v.u r.ε)‖^2 / mass r.c ≤
      ‖d‖^2 * (2 * Real.sinh (Real.pi * singularShift r.S)^2 / Real.sinh (2*Real.pi*μ)) := by
  have he (a : ℂ) (x : ι → ℂ) : innerRow (a • r.c) x = a * innerRow r.c x := by
    rw [innerRow,dotProduct_smul];rfl
  have e := r.bound h d
  rw [r.read,he,mul_left_comm,norm_mul,r.rms,mul_pow,inv_pow,
    Real.sq_sqrt r.power.le,inv_mul_eq_div] at e
  exact e

end Nilpotent.Many
