import Nilpotent.BornEstimate
import Nilpotent.ToyLimit
import Nilpotent.Boundary

/-! Identification of the exact conversion amplitude with the reflected
    solution, and the order of the error at vanishing mixing. -/
noncomputable section
namespace Nilpotent.Born
open Complex Matrix Filter General Channels Nilpotent.Normal
open scoped Topology ComplexConjugate Real

variable {ι : Type*} [Fintype ι]
variable {A M G : Matrix ι ι ℝ}
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
variable {u : ι → V ι} {S : Matrix ι ι ℂ}
variable (hs : reflects (fun i => f.E ha hm hg 0 (u i)) S)

include hs in
lemma qr_conj {x : ℝ} (hx : 0<x) (i k : ι) :
    f.q (u i) (-(x:ℂ)) k = ∑ j, S j i * conj (f.q (u j) x k) ∧
    f.r (u i) (-(x:ℂ)) k = -∑ j, S j i * conj (f.r (u j) x k) := by
  let t : ℂ := ↑(-Real.log x)
  have h := f.boundary ha hm hg hs t i
  simp only [f.reality ha hm hg,show conj t = t from conj_ofReal _] at h
  have hq := congrArg (fun v : V ι => v.1 k) h
  have hr := congrArg (fun v : V ι => v.2 k) h
  simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_sum,
    Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,Pi.neg_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Prod.fst_star,Prod.snd_star,Pi.star_apply,star_def] at hq hr
  have eq : exp (-(t-I*π)/2) = -exp t * exp (-3*(t-I*π)/2) := by
    rw [neg_mul,← exp_add,show t + -3*(t-I*π)/2 = -(t-I*π)/2 + π*I by ring,
      exp_add,exp_pi_mul_I];ring
  have er : exp ((t-I*π)/2) = exp (2*t) * exp (-3*(t-I*π)/2) := by
    rw [← exp_add,show 2*t + -3*(t-I*π)/2 = (t-I*π)/2 + 2*π*I by ring,
      exp_add,exp_two_pi_mul_I];ring
  simp only [Flow.q,Flow.r,Incoming.τpos hx,Incoming.τneg hx,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  change exp (-(t-I*π)/2) * _ = _ ∧ exp ((t-I*π)/2) * _ = _
  constructor
  · rw [eq,mul_assoc,hq,neg_mul_neg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul,← exp_conj,map_div₀,map_neg,conj_ofReal,map_ofNat]
    rw [mul_left_comm,← mul_assoc (exp t),← exp_add,show t + -3*t/2 = -t/2 by ring]
  rw [er,mul_assoc,mul_sub,mul_left_comm _ (1/2:ℂ),hq,hr,mul_neg,neg_sub_neg,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,← exp_conj,map_div₀,conj_ofReal,map_ofNat,map_sub,map_one]
  rw [show exp (↑(-Real.log x)/2) = exp (2*t) * exp (-3*t/2) by rw [← exp_add]; congr 1; unfold t; ring]
  ring

variable [DecidableEq ι]
include hs in
lemma X_conj (d : ι → ℝ) {x : ℝ} (hx : 0<x) (i : ι) (k : ι ⊕ ι) :
    X f d 1 (-(x:ℂ)) (u i) k = ∑ j, S j i * conj (X f d 1 x (u j) k) := by
  obtain ⟨h₁,h₂⟩ := qr_conj f ha hm hg hs hx i (idx k)
  simp only [X,LinearMap.coe_mk,AddHom.coe_mk,component,one_mulVec,h₁,h₂,neg_div,
    Finset.sum_div,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_add,map_div₀,map_mul,conj_ofReal,conj_I,map_ofNat]
  ring

omit [DecidableEq ι] [Fintype ι] in
lemma K_conj (d : ι → ℝ) (A : Matrix ι ι ℝ) (i j : ι ⊕ ι) :
    conj (K (signed d) (B d (A.map ofReal)) i j) = -K (signed d) (B d (A.map ofReal)) i j := by
  simp only [K,B,of_apply,Matrix.map_apply]
  split
  · simp
  simp only [map_div₀,map_mul,map_add,map_sub,conj_ofReal,conj_I,map_ofNat,map_one]
  rw [show -I*(signed d i:ℂ) - -I*(signed d j:ℂ) = -(I*signed d i - I*signed d j) by ring,div_neg]

def output (d : ι → ℝ) (i : ι) (x : ℝ) :=
  Y (signed d) 0 (B d (A.map ofReal)) 0 (fun z => X f d 1 z (u i)) x

include hs in
lemma Y_conj (d : ι → ℝ) {x : ℝ} (hx : 0<x) (i : ι) (k : ι ⊕ ι) :
    output f (u:=u) d i (-x) k = ∑ j, S j i * conj (output f (u:=u) d j x k) := by
  simp only [output,Y,T,Pi.zero_apply,mul_zero,ofReal_zero,zero_mul,add_zero,neg_zero,exp_zero,
    one_mul,ofReal_neg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    X_conj f ha hm hg hs d hx,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul,map_add,← exp_conj,map_neg,conj_I,conj_ofReal,neg_neg,
    map_inv₀,map_sum,K_conj,inv_neg]
  rw [show -I*(signed d k:ℂ)* -(x:ℂ)=I*signed d k*x by ring,mul_left_comm (S j i),mul_add (S j i),Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intros
  ring

include hs in
lemma reflected {d : ι → ℝ} (hi : ∀ j, BD f d 0 1 (A.map ofReal) j (u j)) (i : ι) :
    Tendsto (output f (u:=u) d i) atBot (𝓝 (fun k => ∑ j, S j i * conj (input d j k))) := by
  rw [tendsto_pi_nhds]
  intro k
  have hp (j : ι) : Tendsto (output f (u:=u) d j) atTop (𝓝 (input d j)) := hi j
  have hh (j : ι) : Tendsto (fun x => S j i * conj (output f (u:=u) d j (-x) k))
      atBot (𝓝 (S j i * conj (input d j k))) :=
    ((tendsto_pi_nhds.mp (hp j) k).comp tendsto_neg_atBot_atTop).star.const_mul _
  apply (tendsto_finsetSum Finset.univ (fun j _ => hh j)).congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  simpa only [neg_neg] using (Y_conj f ha hm hg hs d (neg_pos.mpr hx) i k).symm

local notation "J" => Fin 2
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "CM" => Matrix (Fin 2) (Fin 2) ℂ

def mixing (t : ℝ) := Toy.connection (-2*t)
def perturbation (d : J → ℝ) := B d ((mixing 1).map ofReal)
def shifted := (-(1/4):ℝ) • (1: Mat)

lemma shifted_eq : shifted = (2:ℝ) • (1:Mat) - (9/4:ℝ) • (1:Mat) := by
  rw [← sub_smul]; norm_num [shifted]

lemma symmetric : shiftedᵀ = shifted := by simp [shifted]
lemma skew (t : ℝ) : (mixing t)ᵀ = -mixing t := Toy.skew _
lemma entry (t : ℝ) : mixing t 1 0 = t := by simp [mixing,Toy.connection]

lemma linear (d : J → ℝ) (t : ℝ) :
    B d ((mixing t).map ofReal) = (t:ℂ) • perturbation d := by
  have h (i j : J) : mixing t i j = t * mixing 1 i j := by
    fin_cases i <;> fin_cases j <;> simp [mixing,Toy.connection]; ring
  ext i j
  simp only [B,perturbation,Matrix.map_apply,of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [h (idx i) (idx j),ofReal_mul]
  ring

lemma coefficient {d : J → ℝ} (hd : ∀ i, 0 < d i) (hlt : d 0 < d 1) (t : ℝ) :
    ↑(Real.sqrt (2*d 1)) * ((t:ℂ) * K (signed d) (perturbation d)
      (Sum.inl 1) (Sum.inl 0) * (1/↑(Real.sqrt (2*d 0))) * ↑(-2*π*(d 1-d 0):ℝ)) =
    I*π*t*((d 0:ℂ)+d 1)/Real.sqrt (d 1*d 0) := by
  have h₁ := hd 1
  have h₀ := hd 0
  have hn := ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne'
  rw [ofReal_sub] at hn
  simp only [K,perturbation,B,of_apply,Matrix.map_apply,idx,Sum.elim_inl,id_eq,
    signed,ite_eq_right hlt.ne',entry,ofReal_one]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul h₁.le,← mul_sub]
  push_cast
  have h2 : (↑(Real.sqrt 2):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h3 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h₁).ne'
  have h4 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h₀).ne'
  have h5 := ofReal_ne_zero.mpr h₁.ne'
  field_simp [I_ne_zero]
  ring_nf
  rw [I_sq,← ofReal_pow, Real.sq_sqrt h₁.le]
  ring

def remainder (d : J → ℝ) :=
  Real.sqrt (2*d 1) * constant (signed d) (perturbation d) (input d 0)

def first (d : J → ℝ) (t : ℝ) := I*π*t*((d 0:ℂ)+d 1)/Real.sqrt (d 1*d 0)

set_option maxHeartbeats 400000 in
lemma physical {d : J → ℝ} (hd : ∀ i, 0 < d i) (hlt : d 0 < d 1) {t : ℝ}
    (ht : slow (signed d) (perturbation d) t)
    (v : Vacuum (mixing t) shifted (Toy.gradient d)) {S : CM}
    (hv : v.d = d) (hn : v.ν = 0) (hl : v.L = 1)
    (hr : reflects (fun i => v.f.E (skew t) symmetric (Toy.symmetric d) 0 (v.u i)) S) :
    ‖S 1 0 - first d t‖ ≤ t^2 * remainder d := by
  have hU : v.U = (mixing t).map ofReal := by simpa [hl,eq_comm] using v.hA
  have hb := same_block v.hd v.hu
  have hx := system v.f v.hd v.hl v.hG v.hA (v.u 0)
  have hi : ∀ j, BD v.f d 0 1 ((mixing t).map ofReal) j (v.u j) := by
    simpa [hv,hn,hl,hU] using v.hi
  have hc : C d (potential shifted 1) = 0 := by
    have e : potential shifted 1 = 0 := by
      ext i j
      by_cases hij : i=j <;> simp [shifted,potential,hij]
    ext
    simp [e,C]
  have h0 := hi 0
  unfold BD asym at h0
  have hh := reflected v.f (skew t) symmetric (Toy.symmetric d) hr hi 0
  unfold output at hh
  rw [hv,hn,hU,linear] at hb
  rw [hv,hU,hl,hc,linear] at hx
  have hb' : block (signed d) 0 ((t:ℂ) • perturbation d) := hb
  rw [linear] at h0 hh
  have hh' := tendsto_pi_nhds.mp (lift_line hb' hx (.inr rfl) hh) (Sum.inl 1)
  have hp : (∑ j, S j 0 * conj (input d j (Sum.inl 1))) =
      S 1 0 * (1/↑(Real.sqrt (2*d 1))) := by simp [input,Fin.sum_univ_two]
  rw [hp] at hh'
  have h1 := lift_line hb' hx (.inl rfl) (p:=input d 0) h0
  have hf : signed d (Sum.inl 0) < signed d (Sum.inl 1) := by simpa only [signed,Sum.elim_inl] using hlt
  unfold input at h1
  have hq := quadratic ht hb' hx hf h1 hh'
  have hq' := mul_le_mul_of_nonneg_left hq (norm_nonneg (↑(Real.sqrt (2*d 1)):ℂ))
  rw [← norm_mul,mul_sub,show (↑(Real.sqrt (2*d 1)):ℂ) * (S 1 0 * (1/↑(Real.sqrt (2*d 1)))) =
    S 1 0 by rw [mul_left_comm,one_div,mul_inv_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hd 1))).ne'),mul_one],
    show signed d (Sum.inl 1) = d 1 by rfl,show signed d (Sum.inl 0) = d 0 by rfl,
    coefficient hd hlt,norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hq'
  exact hq'.trans_eq (by unfold remainder input; ring)

theorem expansion {d : J → ℝ} (hd : ∀ i, 0 < d i) (hlt : d 0 < d 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ (v : Vacuum (mixing t) shifted (Toy.gradient d)) (κ : ℝ),
      v.d = d ∧ v.ν = 0 ∧ v.L = 1 ∧
      reflects (fun i => v.f.E (skew t) symmetric (Toy.symmetric d) 0 (v.u i)) (Toy.S κ) ∧
      (Toy.S κ) 0 1 = 0 ∧ ‖(Toy.S κ) 1 0 - first d t‖ ≤ t^2 * remainder d := by
  filter_upwards [near (signed d) (perturbation d)] with t ht
  obtain ⟨v,κ,hv,hn,hl,hr⟩ := Toy.ordered (-2*t) symmetric d hd hlt
  exact ⟨v,κ,hv,hn,hl,hr,rfl,physical hd hlt ht v hv hn hl hr⟩

theorem nonzero {d : J → ℝ} (hd : ∀ i, 0 < d i) (hlt : d 0 < d 1) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ (v : Vacuum (mixing t) shifted (Toy.gradient d)) (κ : ℝ),
      v.d = d ∧ v.ν = 0 ∧ v.L = 1 ∧
      reflects (fun i => v.f.E (skew t) symmetric (Toy.symmetric d) 0 (v.u i)) (Toy.S κ) ∧
      (Toy.S κ) 0 1 = 0 ∧ (Toy.S κ) 1 0 ≠ 0 ∧
      ‖(Toy.S κ) 1 0 - first d t‖ ≤ t^2 * remainder d := by
  have hu : 0 < ‖first d 1‖ := by
    have h : 0 < d 0+d 1 := add_pos (hd 0) (hd 1)
    have he := ofReal_ne_zero.mpr h.ne'
    rw [ofReal_add] at he
    unfold first
    rw [norm_pos_iff]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) (ofReal_ne_zero.mpr one_ne_zero)) he)
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hd 1) (hd 0))).ne')
  have lim : Tendsto (fun t : ℝ => |t| * remainder d) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).abs.mul_const (remainder d)
  filter_upwards [(expansion hd hlt).filter_mono nhdsWithin_le_nhds,
    lim.eventually (gt_mem_nhds hu),self_mem_nhdsWithin] with t hb ht hn
  obtain ⟨v,κ,hv,hν,hl,hr,hz,hq⟩ := hb
  refine ⟨v,κ,hv,hν,hl,hr,hz,?_,hq⟩
  intro h
  have he : first d t = (t:ℂ) * first d 1 := by unfold first; rw [ofReal_one]; ring
  rw [h,zero_sub,norm_neg,he,norm_mul,norm_real,Real.norm_eq_abs,← sq_abs t,sq,mul_assoc] at hq
  exact not_le_of_gt (mul_lt_mul_of_pos_left ht (abs_pos.mpr (show t ≠ 0 from hn))) hq

theorem first_integral {d : J → ℝ} (hd : ∀ i, 0 < d i) (hlt : d 0 < d 1)
    {h H : ℝ} (hh : 0<h) (hH : 0<H) (a : ℝ) :
    Tendsto (fun x : ℝ => (a:ℂ) / (2*I*H*Real.sqrt (d 1*d 0)) *
      (∫ y in x..-x, integrand h (d 0) (d 1) y)) atTop (𝓝 (first d (a/H))) := by
  have k := conversion hh (hd 0) (hd 1) hH hlt.ne a
  rw [ite_eq_left hlt] at k
  unfold first
  rw [ofReal_div,← mul_div_assoc]
  exact k

end Nilpotent.Born
