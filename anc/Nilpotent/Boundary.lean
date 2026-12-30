import Nilpotent.Monodromy

/-! Reflection at the two real boundary rays by periodicity of the entire generator. -/
noncomputable section
namespace Nilpotent.General.Flow
open Complex Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
variable {u : ι → V ι} {S : Matrix ι ι ℂ}

include ha hm hg

theorem periodic (x : V ι) (t : ℂ) :
    f.Y (t-I*Real.pi) x = f.Y t (f.Y (-I*Real.pi) x) := by
  have h (z : ℂ) : HasDerivAt (fun s => f.Y (s-I*Real.pi) x)
      (rhs A M G z (f.Y (z-I*Real.pi) x)) z := by
    have h' := (f.ode (z-I*Real.pi) x).scomp_of_eq z
      ((hasDerivAt_id' z).sub_const (I*Real.pi)) rfl
    rw [one_smul] at h'
    apply h'.congr_deriv
    rw [rhs,rhs,show -2*(z-I*Real.pi) = -2*z + 2*Real.pi*I by ring,
      exp_add,exp_two_pi_mul_I,mul_one]
  simpa only [zero_sub,neg_mul] using (f.evolve ha hm hg h t).symm

private theorem reflected_initial (h : reflects (fun i => f.E ha hm hg 0 (u i)) S) (i : ι) :
    phase • f.Y (-I*Real.pi) (u i) = - ∑ j, S j i • (conj phase • star (u j)) := by
  let t : ℂ := I*Real.pi/2
  have e : t - I*Real.pi = shift 0 := by simp [t,shift]; ring
  have hc : conj t = shift 0 := by simp [t,shift,map_ofNat]; ring
  apply (f.bijective ha hm hg t).1
  rw [map_smul, ← f.periodic ha hm hg,e,map_neg,map_sum]
  simpa only [E_apply,star_smul,star_def,map_smul,f.reality ha hm hg,hc] using (h i)

theorem boundary (h : reflects (fun i => f.E ha hm hg 0 (u i)) S) (t : ℂ) (i : ι) :
    exp (-3*(t-I*Real.pi)/2) • f.Y (t-I*Real.pi) (u i) =
      - ∑ j, S j i • (exp (-3*t/2) • f.Y t (star (u j))) := by
  have e : exp (-3*(t-I*Real.pi)/2) = exp (-3*t/2) * phase * phase := by
    rw [phase, ← exp_add, ← exp_add]
    congr 1
    ring
  have hφ : phase * conj phase = 1 := by
    rw [phase,← exp_conj,← exp_add]
    simp [map_ofNat,neg_div]
  rw [e, f.periodic ha hm hg, mul_smul, ← map_smul, f.reflected_initial ha hm hg h i,
    map_neg,map_sum,smul_neg,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,smul_comm _ (S j i),← mul_smul (_ * phase),mul_assoc,hφ,mul_one]

end Nilpotent.General.Flow
