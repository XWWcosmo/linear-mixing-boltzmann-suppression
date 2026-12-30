import Nilpotent.Canonical
import Nilpotent.Units
import Nilpotent.Free

/-! # Appendix C. The frozen field commutator and the free massless example -/
noncomputable section
namespace Nilpotent.General
open Complex Matrix Reflection
open scoped ComplexConjugate

/-- The commutator for a real frozen projection along P and arbitrary
normalization of P. The equal-time canonical pairing is normalized to i. -/
theorem clock_commutator {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → V ι)
    (hx : ∀ i j, W (u i) (u j) = 0)
    (hy : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    {P F : V ι} (hp : star P = P) (hf : star F = F) (_hd : W P F ≠ 0) (j : ι) :
    let a := fun i => W P (u i) / W P F
    let b := fun i => (u i).1 j
    innerRow a b - innerRow b a = -I * P.1 j / W P F := by
  intro a b
  let Y : V ι := (0,-Pi.single j 1)
  have hy' : star Y = Y := by apply Prod.ext <;> funext i <;> simp [Y,Pi.single_apply]
  have hr : readout Y u = b := by funext i; simp [readout,W,Y,b]
  have hv : W P Y = -P.1 j := by simp [W,Y]
  have hc : conj (W P F) = W P F := by rw [← W_star,hp,hf]
  have h := symplectic_identity u hx hy P Y
  rw [hp,hy',hv,hr] at h
  simp only [innerRow_sum,readout] at h
  simp only [innerRow_sum,a,map_div₀,hc,div_mul_eq_mul_div,← mul_div_assoc,
    ← Finset.sum_div,← sub_div,← h,mul_neg,neg_mul]

end Nilpotent.General
namespace Nilpotent.AppendixC
open Complex Frobenius Frobenius.Modes Dynamics Reflection Filter Topology Incoming
open scoped ComplexConjugate

def F₀ (z : ℝ) := Real.cos z + z*Real.sin z
def F₃ (H k z : ℝ) := H^2/k^3 * (Real.sin z - z*Real.cos z)
def wave (z : ℝ) : ℂ := ((z:ℂ)+I)*exp (I*z)
def zeta (H k t : ℝ) := Real.exp (-Units.time H k t)

variable {H k m : ℝ}

theorem scale_z (hH : 0 < H) (hk : 0 < k) (t : ℝ) :
    zeta H k t = k / (Real.exp (H*t)*H) := by
  rw [zeta,Units.time,neg_sub, Real.exp_sub,Real.exp_log (by positivity)]
  ring

theorem dz (H k t : ℝ) : HasDerivAt (zeta H k) (-H*zeta H k t) t := by
  apply ((((hasDerivAt_id' t).const_mul H).sub_const (Real.log (k/H))).neg.exp).congr_deriv
  simp [zeta,Units.time,mul_comm]

theorem incoming (hH : 0 < H) (hk : 0 < k) (z : ℝ) :
    wave z = I * ↑(F₀ z) - ↑(k^3/H^2:ℝ) * ↑(F₃ H k z) := by
  rw [wave,mul_comm I,exp_mul_I,← ofReal_cos,← ofReal_sin,F₀,F₃,← ofReal_mul,
    ← mul_assoc,show (k^3/H^2)*(H^2/k^3) = 1 by field_simp,one_mul]
  push_cast
  linear_combination sin (z:ℂ)*I_sq

theorem wronskian (hH : 0 < H) (hk : 0 < k) (t : ℝ) :
    let z := zeta H k
    Real.exp (H*t)^3 * (F₃ H k (z t) * deriv (fun s => F₀ (z s)) t -
      deriv (fun s => F₃ H k (z s)) t * F₀ (z t)) = 1 := by
  intro z
  have h : HasDerivAt z (-H*z t) t := dz H k t
  have h₀ : HasDerivAt (fun s => F₀ (z s)) (-H*z t^2*Real.cos (z t)) t := by
    apply (h.cos.add (h.fun_mul h.sin)).congr_deriv
    ring
  have h₃ : HasDerivAt (fun s => F₃ H k (z s))
      (-H*z t^2 * H^2/k^3*Real.sin (z t)) t := by
    apply ((h.sin.sub (h.fun_mul h.cos)).const_mul (H^2/k^3)).congr_deriv
    ring
  rw [h₀.deriv,h₃.deriv,F₃,F₀]
  calc
    _ = (Real.exp (H*t) * H * z t / k)^3 *
        (Real.sin (z t)^2 + Real.cos (z t)^2) := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq,show z t = _ from scale_z hH hk t]; field_simp

private theorem projection (M : Modes 1 m 0 1) (hm : 9*(1:ℝ)^2/4 < m+0^2)
    {c : V} {j : J} (hi : Asym M c (bd j)) (t : ℝ) :
    M.combo t c 0 = ↑(Real.sqrt 2)/2 * wave (Real.exp (-t)) := by
  obtain ⟨p,hp,_⟩ := M.complete one_pos hm (project_free (M.combo_sol one_pos c))
  obtain ⟨q,hq,_⟩ := M.complete one_pos hm (free_sol (↑(Real.sqrt 2)/2))
  have hp' : Asym M p freeIncoming := by simp_rw [Asym,hp]; exact projected_free hi
  have hq' : Asym M q freeIncoming := by simp_rw [Asym,hq]; exact limit_free
  have he := (exists_unique M hm _).unique hp' hq'
  have he' := congrFun (((hp t).symm.trans (congrArg (M.combo t) he)).trans (hq t)) 0
  simpa only [wave,freeField,clockOnly,Matrix.cons_val,freeZ,mul_assoc] using he'

private theorem unit (M : Modes 1 m 0 1) (hm : 9*(1:ℝ)^2/4 < m+0^2)
    (c : J → V) (hi : ∀ i, Asym M (c i) (bd i)) (t : ℝ) :
    Tendsto (fun s => Fock.Wightman M c s t 0) atTop
      (𝓝 (I*conj (wave (Real.exp (-t)))/2)) := by
  have hp := Fock.frozen M c t 0
  have he : (↑(Real.sqrt 2):ℂ)^2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num),ofReal_ofNat]
  convert hp using 2
  simp only [innerRow_sum,Fin.sum_univ_two,row,Fock.mode,projection M hm (hi 0),
    projection M hm (hi 1),frozen_free M hm (hi 0),frozen_free M hm (hi 1),map_mul,
    map_div₀,map_ofNat,conj_ofReal]
  linear_combination -I * conj (wave (Real.exp (-t))) / 4 * he


def clockW (H k z : ℝ) := (↑(H^2/(2*k^3):ℝ) : ℂ) * F₀ z - I / 2 * F₃ H k z

theorem ordered (hH : 0 < H) (hk : 0 < k) (z : ℝ) :
    ↑(H^2/k^3:ℝ) * (I*conj (wave z)/2) = clockW H k z := by
  rw [incoming hH hk, map_sub,map_mul,map_mul,conj_I,conj_ofReal,conj_ofReal,conj_ofReal,
    clockW]
  push_cast
  have hH' := ofReal_ne_zero.mpr hH.ne'
  have hk' := ofReal_ne_zero.mpr hk.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem reversed (H k z : ℝ) : clockW H k z - conj (clockW H k z) = -I * F₃ H k z := by
  simp only [clockW,map_sub,map_mul,map_div₀,conj_I,map_ofNat,conj_ofReal]
  ring

private theorem frozen_any {ρ : ℝ} (hρ : ρ = 0) (M : Modes 1 m ρ 1)
    (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (c : J → V) (hi : ∀ i, Asym M (c i) (bd i)) (t : ℝ) :
    Tendsto (fun s => Fock.Wightman M c s t 0) atTop
      (𝓝 (I*conj (wave (Real.exp (-t)))/2)) := by
  subst ρ
  exact unit M hm c hi t

/-- Physical frozen correlator in the zero-coupling branch, evaluated from
the incoming columns of the actual free solution. -/
theorem frozen (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+0^2)
    (M : Modes 1 (m/H^2) (0/H) 1) (c : J → V)
    (hi : ∀ i, Asym M (c i) (bd i)) (t : ℝ) :
    Tendsto (fun s => Units.measured M c k s t 0) atTop (𝓝 (clockW H k (zeta H k t))) := by
  have hp := ((frozen_any (zero_div H) M (Units.heavy hH hm) c hi (Units.time H k t)).comp
    (Units.time_limit hH k)).const_mul (↑(H^2/k^3:ℝ) : ℂ)
  rw [ordered hH hk] at hp
  exact hp.congr fun s => (Units.two_point M c hH hk s t 0 (.inl rfl)).symm

theorem commutator (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+0^2)
    (M : Modes 1 (m/H^2) (0/H) 1) (c : J → V)
    (hi : ∀ i, Asym M (c i) (bd i)) (t : ℝ) :
    Tendsto (fun s => Units.measured M c k s t 0 - conj (Units.measured M c k s t 0))
      atTop (𝓝 (-I * F₃ H k (zeta H k t))) := by
  rw [← reversed]
  have h := frozen hH hk hm M c hi t
  exact h.sub h.star

end Nilpotent.AppendixC
