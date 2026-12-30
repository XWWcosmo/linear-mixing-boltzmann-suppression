import Nilpotent.TopBound

/-! Appendix A.1. Normalisation without any diagonalizability hypothesis on
the complement of the selected pair. The rotation here is A*/H. -/
noncomputable section
namespace Nilpotent.AppA
open Complex Matrix General Reflection Channels
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {A M : Matrix ι ι ℝ} {μ ν ε ξ : ℝ}

theorem isolated_sign {F : V ι} (hn : F ≠ 0)
    (hi : ∀ y : V ι, ∃ (c : ℂ) (r : V ι), y = c • star F + r ∧ W F r = 0) :
    ∃ a ε : ℝ, 0 < a ∧ (ε = 1 ∨ ε = -1) ∧
      W ((a:ℂ) • F) (star ((a:ℂ) • F)) = -I*ε := by
  apply unit_heavy
  intro hz
  apply hn
  apply W_nondegenerate
  intro y
  obtain ⟨c,r,rfl,hr⟩ := hi y
  change form F (_ + _) = _
  rw [map_add,map_smul]
  change c * W F (star F) + W F r = 0
  rw [hz,hr,mul_zero,zero_add]

theorem eigenvalue_flip {v : ι → ℂ} (h : (I • A.map ofReal) *ᵥ v = (ν:ℂ) • v) :
    (I • A.map ofReal) *ᵥ star v = (↑(-ν):ℂ) • star v := by
  replace h := congrArg star h
  have he : star (A.map ofReal *ᵥ v) = A.map ofReal *ᵥ star v := by
    ext i; simp [mulVec,dotProduct]
  rw [smul_mulVec,star_smul,star_smul,he,star_def,conj_I,neg_smul,
      conj_ofReal] at h
  rw [smul_mulVec,ofReal_neg,neg_smul,←h,neg_neg]

def rotSpectrum (A : Matrix ι ι ℝ) : Set ℝ :=
  { t | ∃ v : ι → ℂ, v ≠ 0 ∧ (I • A.map ofReal) *ᵥ v = (t:ℂ) • v }

theorem spectrum_flip (h : ν ∈ rotSpectrum A) : -ν ∈ rotSpectrum A := by
  obtain ⟨v,hv,h⟩ := h
  exact ⟨star v, star_ne_zero.mpr hv,eigenvalue_flip h⟩

theorem spectrum_min (h : IsGreatest (rotSpectrum A) ξ) :
    IsLeast (rotSpectrum A) (-ξ) := by
  refine ⟨spectrum_flip h.1,fun r hr => ?_⟩
  linarith [h.2 (spectrum_flip hr)]

theorem rot_lower (ha : Aᵀ = -A) (ht : IsGreatest (rotSpectrum A) ξ) (f : ι → ℂ) :
    -ξ * mass f ≤ (star f ⬝ᵥ ((I • A.map ofReal) *ᵥ f)).re := by
  classical
  let K := I • A.map ofReal
  have hh : K.IsHermitian := Highest.internal_hermitian ha
  let B : Matrix ι ι ℂ := ↑(star hh.eigenvectorUnitary)
  have hu : Bᴴ * B = 1 := Unitary.coe_star_mul_self (star hh.eigenvectorUnitary)
  have he : B * K * Bᴴ = diagonal (fun i => (hh.eigenvalues i : ℂ)) :=
    hh.conjStarAlgAut_star_eigenvectorUnitary
  have hb (i : ι) : -ξ ≤ hh.eigenvalues i := by
    apply (spectrum_min ht).2
    refine ⟨⇑(hh.eigenvectorBasis i),?_,?_⟩
    · intro h
      have hi := hh.star_eigenvectorUnitary_mulVec i
      rw [h,mulVec_zero] at hi
      simpa using congrFun hi i
    · funext k
      simpa only [K,Pi.smul_apply,Complex.real_smul,smul_eq_mul] using congrFun (hh.mulVec_eigenvectorBasis i) k
  have hk : B * K = diagonal (fun i => (hh.eigenvalues i : ℂ)) * B := by
    rw [←he,mul_assoc,hu,Matrix.mul_one]
  have hdot (x : ι → ℂ) : star f ⬝ᵥ x = star (B *ᵥ f) ⬝ᵥ (B *ᵥ x) := by
    rw [star_mulVec,←dotProduct_mulVec,mulVec_mulVec,hu,one_mulVec]
  have hm : mass f = mass (B *ᵥ f) := by
    apply Complex.ofReal_injective
    rw [←innerRow_self,←innerRow_self]
    exact hdot f
  rw [hm,hdot (K *ᵥ f),mulVec_mulVec,hk,←mulVec_mulVec]
  simp only [mass,dotProduct,Pi.star_apply,star_def,mulVec_diagonal,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      mul_comm (conj _), Complex.mul_conj,Complex.ofReal_re,normSq_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

theorem projection_bound (ha : Aᵀ = -A) (ht : IsGreatest (rotSpectrum A) ξ)
    (hg : ξ < μ) {z : V ι} (he : (I*μ) • z = mainOp A M z)
    (hn : W z (star z) = -I*ε) (hε : ε = 1 ∨ ε = -1)
    {v : ι → ℂ} (hv : mass v = 1) :
    ε = 1 ∧ ‖innerRow v (vector z)‖^2 ≤ mass (vector z) ∧
      mass (vector z) ≤ 1/(μ-ξ) := by
  have h := field_norm ha he hn
  have hK := rot_lower ha ht (vector z)
  have nm : 0 ≤ mass (vector z) := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hp := mul_nonneg (sub_nonneg.mpr hg.le) nm
  have hp' : ε=1 := hε.resolve_right (by intro hne; linarith)
  exact ⟨hp',overlap_bound hv _,(le_div_iff₀ (sub_pos.mpr hg)).mpr (by linarith)⟩

theorem eigen_sign {z : V ι} (ha : Aᵀ = -A) (he : (I*μ) • z = mainOp A M z)
    (hn : W z (star z) = -I*ε)
    (hv : A.map ofReal *ᵥ vector z = (I*ν) • vector z) :
    ε = (μ - ν) * mass (vector z) := by
  have h := field_norm ha he hn
  rw [smul_mulVec,hv,smul_smul,←mul_assoc,I_mul_I,dotProduct_smul,smul_eq_mul,
      show star (vector z) ⬝ᵥ vector z = _ from innerRow_self (vector z)] at h
  simp only [one_mul,neg_mul,Complex.neg_re,←Complex.ofReal_mul,Complex.ofReal_re] at h
  linarith


/-- A decoupled entropy block, H = 1, completed mass squared 5/2.
The rescaled evolution uses 5/2 - 9/4 = 1/4. -/
theorem negative_example :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 0; 0, 1/4]
    let v : V (Fin 2) := (![1,-I],![-I/2,-1/2])
    (I*(1/2:ℂ)) • v = mainOp B M v ∧
      B.map ofReal *ᵥ star v.1 = I • star v.1 ∧
      (I*W v (star v)).re < 0 := by
  intro B M v
  refine ⟨?_,?_,?_⟩
  · change (I*(1/2:ℂ)) • v = (v.2 - B.map ofReal *ᵥ v.1, -(B.map ofReal *ᵥ v.2) - M.map ofReal *ᵥ v.1)
    apply Prod.ext <;> funext i <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.sub_apply,Pi.neg_apply,mulVec,dotProduct,Fin.sum_univ_two] <;> fin_cases i <;>
      simp [B,M,v] <;>
      ring_nf <;> simp [I_sq] <;> norm_num
  · funext i;fin_cases i <;> simp [v,B,mulVec,dotProduct,Fin.sum_univ_two]
  · norm_num [v,W,dotProduct,Fin.sum_univ_two,map_ofNat,div_ofNat_re,div_ofNat_im]

variable [DecidableEq ι] [Nonempty ι] {L U S : Matrix ι ι ℂ} {d : ι → ℝ}

theorem max_common (hl : Lᴴ * L = 1) (ha : L * A.map ofReal = U * L)
    (hb : Normal.block (fun _ => 1) d U) :
    IsGreatest (rotSpectrum A) (Finset.univ.sup' Finset.univ_nonempty (fun i => |d i|)) := by
  have hu : U = Normal.D d := by ext j k; exact hb _ _ rfl
  constructor
  · obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |d i|)
    rw [he]
    have hn : -d i ∈ rotSpectrum A := by
      obtain ⟨v,hv,he⟩ := common_eigen hl ha hb i
      exact ⟨v,hv,by rw [ofReal_neg];exact he⟩
    rcases le_total 0 (d i) with hp|hp
    · rw [abs_of_nonneg hp]; simpa only [neg_neg] using spectrum_flip hn
    · rwa [abs_of_nonpos hp]
  · rintro z ⟨v,hv,hz⟩
    have hne : L *ᵥ v ≠ 0 := by
      intro h
      have he := congrArg (fun y => Lᴴ *ᵥ y) h
      simp only [mulVec_mulVec,hl,one_mulVec,mulVec_zero] at he
      exact hv he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have he := congrArg (fun w => L *ᵥ w) hz
    simp only [smul_mulVec, mulVec_smul] at he
    rw [mulVec_mulVec,ha,hu,←mulVec_mulVec,Normal.D] at he
    have h := congrFun he i
    simp only [Pi.smul_apply,smul_eq_mul,mulVec_diagonal,←mul_assoc,I_mul_I,neg_one_mul] at h
    have hq := mul_right_cancel₀ hi h
    have h0 : -d i = z := ofReal_injective (by rw [ofReal_neg];exact hq)
    rw [← h0]
    exact (neg_le_abs _).trans (Finset.le_sup' (fun j => |d j|) (Finset.mem_univ i))

end Nilpotent.AppA
