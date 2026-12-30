import Mathlib.Algebra.Order.Star.Real
import Nilpotent.Paired
import Nilpotent.Collision
import Nilpotent.Toy

/-! Two-channel coalescence at fixed connection and fixed symmetric
completed mass. The ordered unequal-speed channels use real polarizations. -/
noncomputable section
namespace Nilpotent.Toy
open Complex Matrix General Channels Reflection Filter
open scoped Topology ComplexConjugate

local notation "J" => Fin 2
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "CM" => Matrix (Fin 2) (Fin 2) ℂ

def connection (ρ : ℝ) : Mat := !![0, ρ/2; -ρ/2, 0]
def gradient (d : J → ℝ) : Mat := diagonal (fun i => d i ^ 2)

lemma skew (ρ : ℝ) : (connection ρ)ᵀ = -connection ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [connection,neg_div]

lemma symmetric (d : J → ℝ) : (gradient d)ᵀ = gradient d := by simp [gradient]

lemma equal_gradient (c : ℝ) : gradient (fun _ => c) = c^2 • (1:Mat) := by
  ext i j
  by_cases h : i=j <;> simp [gradient,h]

variable (ρ : ℝ) {M : Matrix (Fin 2) (Fin 2) ℝ}

theorem ordered (hm : Mᵀ=M) (d : J → ℝ) (hd : ∀ i, 0 < d i) (hlt : d 0 < d 1) :
    ∃ (v : Vacuum (connection ρ) M (gradient d)) (κ : ℝ),
      v.d = d ∧ v.ν = 0 ∧ v.L = 1 ∧
      reflects (fun i => v.f.E (skew ρ) hm (symmetric d) 0 (v.u i)) (S κ) := by
  obtain ⟨f⟩ := exists_flow (connection ρ) M (gradient d)
  have hl : (1:CM)ᴴ * 1 = 1 := by simp
  have hg : (1:CM) * (gradient d).map ofReal = diagonal (fun i => (d i:ℂ)^2) * 1 := by
    ext i j
    by_cases h : i=j <;> simp [gradient,h]
  have ha : (1:CM) * (connection ρ).map ofReal = (connection ρ).map ofReal * 1 := by simp
  have hu : Normal.block d 0 ((connection ρ).map ofReal) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [connection,Normal.D] at * <;> linarith
  choose u hi using fun i => (Channels.unique f (skew ρ) hm (symmetric d) hd hl hg ha hu i).exists
  let v : Vacuum (connection ρ) M (gradient d) := ⟨f,d,0,1,_,u,hd,hl,hg,ha,hu,hi⟩
  obtain ⟨R,hr,hinv,hb⟩ := v.reflection (skew ρ) hm (symmetric d)
  have e (i : J) : R i i = 1 := by
    rw [((hb i i).2 rfl).1]
    simp [v]
  have z : R 0 1 = 0 := (hb 1 0).1 hlt
  have he : R = lower (R 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower,z,e]
  rw [he] at hinv
  obtain ⟨κ,hκ⟩ := (imaginary _).mp hinv
  exact ⟨v,κ,rfl,rfl,rfl,by rwa [show S κ = R from (he.trans (congrArg lower hκ)).symm]⟩

private lemma turn_sq {c : ℝ} (v : Vacuum (connection ρ) M (c^2 • 1))
    (hd : ∀ i, v.d i = c) (i : J) : v.ν i ^ 2 = (ρ/2)^2 := by
  let A := (connection ρ).map ofReal
  have he : v.L * A = Normal.D v.ν * v.L := by
    have h : v.U = Normal.D v.ν := by
      ext i j
      exact v.hu i j (by rw [hd,hd])
    rw [← h]
    exact v.hA
  have hs : A*A = (-((ρ:ℂ)/2)^2) • (1:CM) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,connection,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have h : Normal.D v.ν * Normal.D v.ν = (-((ρ:ℂ)/2)^2) • (1:CM) := by
    have h' := congrArg (fun R : CM => v.L * R * v.Lᴴ) hs
    have hl := mul_eq_one_comm.mp v.hl
    simp only [← Matrix.mul_assoc,he] at h'
    rw [Matrix.mul_assoc (Normal.D _) v.L A,he,← Matrix.mul_assoc,Matrix.mul_assoc _ v.L,
      hl,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hl] at h'
    exact h'
  have hi := congrFun (congrFun h i) i
  rw [Normal.D,diagonal_mul_diagonal,diagonal_apply_eq,← sq,mul_pow,I_sq] at hi
  apply ofReal_injective
  push_cast
  simpa using hi

lemma sum_squares (κ : ℝ) : ∑ i, x (S κ) i = 2 + κ^2 := by
  apply ofReal_injective
  rw [ofReal_sum]
  change ∑ i, (RCLike.ofReal ((gram (S κ)).eigenvalues i):ℂ) = _
  rw [← (gram (S κ)).trace_eq_sum_eigenvalues,Matrix.trace_fin_two]
  simp [S,lower,Matrix.mul_apply,Fin.sum_univ_two]
  ring_nf
  simp [I_sq]

private lemma sum_equal {c : ℝ} (v : Vacuum (connection ρ) M (c^2 • 1))
    (hd : ∀ i, v.d i = c) {R : Matrix (Fin 2) (Fin 2) ℂ} (h : v.blocks R) :
    ∑ i, x R i = Real.exp (Real.pi*ρ) + Real.exp (-(Real.pi*ρ)) := by
  have e (j i : J) := (h i j).2 (show v.d j = v.d i by rw [hd,hd])
  obtain ⟨a,b⟩ := signed_spectrum v.hl (fun j i => (e j i).1) (fun j i => (e j i).2)
  have u (i : J) : Real.exp (2*Real.pi*v.ν i) + Real.exp (-2*Real.pi*v.ν i) =
      Real.exp (Real.pi*ρ) + Real.exp (-(Real.pi*ρ)) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (turn_sq ρ v hd i) with k|k
    · rw [k,show 2*Real.pi*(ρ/2) = Real.pi*ρ by ring,show -2*Real.pi*(ρ/2) = -(Real.pi*ρ) by ring]
    rw [k,show 2*Real.pi*-(ρ/2) = -(Real.pi*ρ) by ring,show -2*Real.pi*-(ρ/2) = Real.pi*ρ by ring,
      add_comm]
  replace a := congrArg Multiset.sum a
  replace b := congrArg Multiset.sum b
  simp only [← Finset.sum_eq_multiset_sum,Fin.sum_univ_two] at a b ⊢
  linarith [u 0,u 1]

private lemma identity (ρ : ℝ) :
    Real.exp (Real.pi*ρ) + Real.exp (-(Real.pi*ρ)) - 2 =
      (2 * Real.sinh (Real.pi*|ρ|/2))^2 := by
  rw [show Real.pi*|ρ|/2 = |Real.pi*ρ/2| by
        rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)],
      ← Real.abs_sinh,mul_pow,sq_abs,Real.sinh_eq]
  let t := Real.pi*ρ/2
  have a : Real.exp (Real.pi*ρ) = Real.exp t ^ 2 := by rw [sq,← Real.exp_add]; simp [t]
  have b : Real.exp (-(Real.pi*ρ)) = Real.exp (-t) ^ 2 := by
    rw [sq,← Real.exp_add]; congr 1; unfold t; ring
  have h : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [a,b]
  unfold t at *
  linear_combination 2*h

/-- Coalescence of the two speeds, retaining the same bare matrices in the bulk. -/
theorem collision (hm : Mᵀ=M) (d : ℕ → J → ℝ) (hd : ∀ n i, 0 < d n i)
    (hlt : ∀ n, d n 0 < d n 1) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto d atTop (𝓝 (fun _ => c))) :
    ∃ (v : ∀ n, Vacuum (connection ρ) M (gradient (d n))) (κ : ℕ → ℝ),
      (∀ n, (v n).d = d n ∧ (v n).ν = 0 ∧ (v n).L = 1 ∧
        reflects (fun i => (v n).f.E (skew ρ) hm (symmetric (d n)) 0 ((v n).u i)) (S (κ n))) ∧
      Tendsto (fun n => |κ n|) atTop (𝓝 (2 * Real.sinh (Real.pi*|ρ|/2))) := by
  choose v κ hv using fun n => ordered ρ hm (d n) (hd n) (hlt n)
  refine ⟨v,κ,hv,?_⟩
  obtain ⟨v₀,p,hd₀,_⟩ := paired_vacuum (skew ρ) hm hc
  have h₀ : (c^2 • (1:Mat)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hg₀ : (c^2 • (1:Mat))ᵀ = c^2 • 1 := by simp
  obtain ⟨R,hr,_,hb⟩ := v₀.reflection (skew ρ) hm hg₀
  have hG : Tendsto (fun n => gradient (d n)) atTop (𝓝 (c^2 • (1:Mat))) := by
    have h : Continuous gradient := by unfold gradient; apply Continuous.matrix_diagonal; fun_prop
    rw [← equal_gradient]
    exact h.continuousAt.tendsto.comp ht
  have h := Channels.spectral_limit (skew ρ) hm hg₀ (fun n => symmetric (d n))
    (v:=v) (v₀:=v₀) (S:=fun n => S (κ n)) h₀ hG
    (fun n => (hv n).2.2.2) hr (fun a => ∑ i, a i) (by fun_prop)
    (fun a b e => by rw [Finset.sum_eq_multiset_sum,Finset.sum_eq_multiset_sum,e])
  have u := (h.sub_const 2).sqrt
  have hp : 0 ≤ 2 * Real.sinh (Real.pi*|ρ|/2) :=
    mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by positivity))
  simp only [sum_squares,sum_equal ρ v₀ hd₀ hb, identity,add_sub_cancel_left,Real.sqrt_sq hp,
    Real.sqrt_sq_eq_abs] at u
  exact u

theorem limiting_values {κ : ℕ → ℝ}
    (h : Tendsto (fun n => |κ n|) atTop (𝓝 (2 * Real.sinh (Real.pi*|ρ|/2)))) :
    Tendsto (fun n => hi (κ n)) atTop (𝓝 (Real.exp (Real.pi*|ρ|/2))) ∧
    Tendsto (fun n => lo (κ n)) atTop (𝓝 (Real.exp (-(Real.pi*|ρ|/2)))) := by
  let a := Real.pi*|ρ|/2
  have k := ((((h.pow 2).div_const 4).const_add 1).sqrt).add (h.div_const 2)
  have hh : Tendsto (fun n => hi (κ n)) atTop (𝓝 (Real.exp a)) := by
    have e : 1+(2*Real.sinh a)^2/4 = Real.cosh a ^ 2 := by rw [Real.cosh_sq]; ring
    have v : 2*Real.sinh a/2 = Real.sinh a := by ring
    rw [e,Real.sqrt_sq (Real.cosh_pos _).le,v,Real.cosh_add_sinh] at k
    simpa only [hi,sq_abs] using k
  exact ⟨hh, by simpa only [lo_inv,a,Real.exp_neg] using hh.inv₀ (Real.exp_pos _).ne'⟩

end Nilpotent.Toy
