import Nilpotent.Projection

/-! Appendix A.2. Equality of the BD and late-time evaluations of the norm.
We compute the negative of Yφ (an irrelevant overall sign). Clock readout
is scaled to unit Euclidean mass. The proof allows signed heavy norms. -/
noncomputable section
namespace Nilpotent.AppA
open Complex Matrix General Reflection
open scoped ComplexConjugate
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {S : Matrix ι ι ℂ} {n α β : ι → ℂ} {h : ℝ}

def weights (S : Matrix ι ι ℂ) (n : ι → ℂ) := n + S *ᵥ star n

omit [DecidableEq ι] in
theorem weights_eq (hf : n = -T S n) :
    weights S n = (S - Sᵀ) *ᵥ star n := by
  rw [weights,sub_mulVec,mulVec_transpose]
  have : star n ᵥ* S = -n := by simpa only [neg_neg,T] using congrArg Neg.neg hf.symm
  rw [this,sub_neg_eq_add,add_comm]

theorem weighted_mass (hinv : S.map star * S = 1) (hf : n = -T S n) (hx : ∀ i, 0 < x S i) :
    mass (weights S n) = ∑ i, (1 / x S i + x S i - 2) * ‖coord S n i‖^2 := by
  let z := Sᵀ *ᵥ (S.map star *ᵥ n)
  have ht : Sᴴ * Sᵀ = 1 := by
    simpa only [transpose_mul,transpose_one,← conjTranspose_transpose, transpose_transpose] using congrArg Matrix.transpose (mul_eq_one_comm.mp hinv)
  have hz : Sᴴ *ᵥ z = S.map star *ᵥ n := by
    rw [show z = _ from rfl, mulVec_mulVec,ht,one_mulVec]
  have hz' : (S * Sᴴ) *ᵥ z = n := by
    rw [← mulVec_mulVec,hz,mulVec_mulVec,mul_eq_one_comm.mp hinv,one_mulVec]
  have hT : T S z = S *ᵥ star n := by
    have hh := congrArg star hz
    rw [star_mulVec,conjTranspose_conjTranspose] at hh
    rw [T,hh]
    ext i
    simp [mulVec,dotProduct, mul_comm]
  have hh : weights S n = T S (z-n) := by
    rw [weights,←hT]
    have he : T S (z-n) = T S z - T S n := by rw [T,T,T,star_sub,sub_vecMul]
    rw [he,sub_eq_add_neg,←hf,add_comm]
  rw [hh,T_mass]
  apply Finset.sum_congr rfl
  intro i _
  have hk : ((x S i : ℂ) * coord S z i) = coord S n i :=
    (coord_eigen S z i).symm.trans (by rw [hz'])
  rw [show coord S (z-n) i = (↑(1/x S i - 1 : ℝ))*coord S n i by
    unfold coord
    rw [mulVec_sub,Pi.sub_apply]
    unfold coord at hk
    have hp := ofReal_ne_zero.mpr (hx i).ne'
    rw [←hk];push_cast;field_simp]
  rw [norm_mul, mul_pow, norm_real,Real.norm_eq_abs,sq_abs]
  have hp := hx i
  field_simp
  ring

omit [DecidableEq ι] in
theorem frozen_cancel (hf : n = -T S n) : innerRow (weights S n) n = 0 := by
  have he : star n ᵥ* S = -n := by simpa only [neg_neg,T] using congrArg Neg.neg hf.symm
  rw [innerRow,weights,dotProduct_add,dotProduct_mulVec,he,neg_dotProduct,dotProduct_comm n,add_neg_cancel]

theorem branch_coeff (hinv : S.map star * S = 1) (hh : 0<h)
    (hb : β = (-I * (h : ℂ)) • T S α)
    (hs : innerRow n α = star (innerRow n β)) :
    innerRow (weights S n) α = (1+I/(h:ℂ))*innerRow n α ∧
    innerRow (weights S n) β = (1+I*(h:ℂ))*star (innerRow n α) := by
  have he : star β ᵥ* S = (I*(h:ℂ)) • α := by
    change T S β = _
    rw [hb, T, star_smul, smul_vecMul]
    change star (-I * (h:ℂ)) • T S (T S α) = _
    rw [T_twice hinv]
    simp
  have ha : innerRow n α = -I * (h:ℂ) * ((star α ᵥ* S) ⬝ᵥ star n) := by
    rw [hs, innerRow, ← star_dotProduct,dotProduct_comm,hb,T,smul_dotProduct,smul_eq_mul]
  have hc : innerRow n β = star (innerRow n α) := by rw [hs,star_star]
  constructor
  · conv_lhs => rw [innerRow,weights,dotProduct_add,dotProduct_mulVec]
    rw [show star α ⬝ᵥ n = innerRow n α by rfl,ha]
    have hp := ofReal_ne_zero.mpr hh.ne'
    field_simp
    ring_nf
    simp [I_sq];ring
  · conv_lhs => rw [innerRow,weights,dotProduct_add,dotProduct_mulVec,he,smul_dotProduct,
        smul_eq_mul,show star β ⬝ᵥ n = innerRow n β by rfl,hc]
    rw [innerRow,←star_dotProduct,dotProduct_comm (star n)]
    ring

variable {u : ι → V ι} {P C : V ι} {Y : V ι}
    {F : κ → V ι} {ε μ : κ → ℝ}

omit [DecidableEq ι] in
theorem W_mix (z : V ι) (w : ι → ℂ) (u : ι → V ι) :
    W z (mix w u) = innerRow w (readout (star z) u) := by
  change form z (∑ i, w i • star (u i)) = _
  rw [map_sum,innerRow_sum]
  simp only [map_smul, smul_eq_mul, readout, ←W_star,star_star]
  rfl

theorem bd_norm (hu : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (w : ι → ℂ) :
    I * W (mix w u) (star (mix w u)) = ↑(mass w) := by
  rw [W_swap,W_mix,star_star,innerRow_sum]
  have he (i : ι) : readout (mix w u) u i = -(w i*I) := by
    rw [readout,W_swap,W_mix,innerRow_sum]
    have hs (j : ι) : conj (W (star (u i)) (u j)) = W (u i) (star (u j)) := by
      rw [←W_star,star_star]
    simp [readout,hs,hu,mul_ite]
  simp only [he,map_neg,map_mul,conj_I,mul_neg,neg_neg,← mul_assoc, mul_conj,
    ← Finset.sum_mul, normSq_eq_norm_sq, mass,ofReal_sum,ofReal_pow]
  linear_combination -(∑ i, ((‖w i‖:ℝ):ℂ)^2) * I_sq

omit [DecidableEq ι] in
theorem W_self (Z : V ι) : W Z Z = 0 := by
  linear_combination (W_swap Z Z) / 2

def late (P : V ι) (F : κ → V ι) (c : ℂ) (a b : κ → ℂ) :=
  c • P + ∑ j, a j • F j + ∑ j, b j • star (F j)

omit [DecidableEq ι] in
theorem W_late (Z : V ι) (c : ℂ) (a b : κ → ℂ) :
    W Z (late P F c a b) =
      c * W Z P + ∑ j, a j * W Z (F j) + ∑ j, b j * W Z (star (F j)) := by
  change form Z (_ + _ + _) = _
  rw [map_add,map_add,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

omit [DecidableEq ι] in
theorem late_norm (hp : star P = P) (hpf : ∀ j, W P (F j) = 0)
    (hff : ∀ i j, W (F i) (F j) = 0)
    (hd : ∀ i, W (F i) (star (F i)) = -I*ε i)
    (ho : ∀ i j, i ≠ j → W (F i) (star (F j)) = 0)
    (c : ℂ) (a b : κ → ℂ) :
    let Z := late P F c a b
    (∀ i, W (star (F i)) Z = a i * (I * ε i)) ∧
    (∀ i, W (F i) Z = b i * (-I * ε i)) ∧
    I * W Z (star Z) = ↑(∑ i, ε i * (‖a i‖^2 - ‖b i‖^2)) := by
  classical
  intro Z
  have hr (i) : W P (star (F i)) = 0 := by
    simpa only [hp,hpf,map_zero] using W_star P (F i)
  have hc : W P Z = 0 := by simp [Z,W_late,W_self,hpf,hr]
  have hf1 (i j) : W (F i) (star (F j)) = if i=j then -I*ε i else 0 := by
    split
    · subst j;exact hd i
    · exact ho _ _ (by assumption)
  have hf2 (i j) : W (star (F i)) (F j) = if j=i then I*ε i else 0 := by
    rw [W_swap,hf1];split
    · subst j;simp
    · simp
  have ha (i) : W (star (F i)) Z = a i * (I * ε i) := by
    simp [Z,W_late,W_swap (star (F i)) P, hr,W_star,hff,hf2,mul_ite]
  have hb (i) : W (F i) Z = b i * (-I * ε i) := by
    simp [Z,W_late,W_swap (F i) P, hpf,hff,hf1,mul_ite]
  refine ⟨ha,hb,?_⟩
  have hzc : star Z = late P F (conj c) (fun i => conj (b i)) (fun i => conj (a i)) := by
    simp only [Z,late,star_add,star_sum,star_smul,star_star,hp,star_def]
    abel
  rw [hzc,W_late,W_swap Z P,hc,neg_zero,mul_zero,zero_add,← Finset.sum_add_distrib,
    Finset.mul_sum,ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [W_swap Z (F i),W_swap Z (star (F i)),ha,hb]
  simp only [ofReal_mul,ofReal_sub,← normSq_eq_norm_sq,← mul_conj]
  linear_combination (ε i * (conj (b i) * b i - conj (a i) * a i)) * I_sq

omit [DecidableEq ι] in
theorem cancel_clock (hc : W P C ≠ 0) (hp : star P = P)
    (hpf : ∀ i, W P (F i) = 0)
    (full : ∀ v : V ι, ∃ (e c : ℂ) (a b : κ → ℂ), v = e • C + late P F c a b)
    (hz : W P Y = 0) : ∃ c a b, Y = late P F c a b := by
  obtain ⟨e,c,a,b,he⟩ := full Y
  have hr (i) : W P (star (F i)) = 0 := by
    simpa only [hp,hpf,map_zero] using W_star P (F i)
  have hh : e * W P C = 0 := by
    rw [he] at hz
    change form P (_ + _) = _ at hz
    rw [map_add,map_smul] at hz
    change e * W P C + W P (late P F c a b) = 0 at hz
    simpa only [W_late,W_self,hpf,hr,mul_zero,Finset.sum_const_zero,add_zero] using hz
  refine ⟨c,a,b,?_⟩
  simpa [(mul_eq_zero.mp hh).resolve_right hc] using he

private lemma phase_norm (x : ℝ) : ‖1+I*(x:ℂ)‖^2 = 1+x^2 := by
  rw [Complex.sq_norm]; simp [Complex.normSq_apply,pow_two]

private lemma hyp (t : ℝ) :
    (Real.exp (-t))⁻¹ ^ 2 - Real.exp (-t)^2 = 2*Real.sinh (2*t) := by
  rw [Real.sinh_eq, Real.exp_neg, inv_inv, Real.exp_neg, two_mul t, Real.exp_add]
  ring

theorem p_weight {t : ℝ} (ht : 0<t) :
    1 / t + t - 2 = 4 * Real.sinh (Real.log (Real.sqrt t)) ^2 := by
  have hp := Real.sqrt_pos.mpr ht
  rw [Real.sinh_eq, Real.exp_neg,Real.exp_log hp]
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

variable (E : V ι ≃ₗ[ℂ] V ι)
    (hw : ∀ x z, W (E x) (E z) = -I * W x z)
    (hμ : ∀ j, 0 < μ j)
    (hF : ∀ j, E (star (F j)) = (-I * ↑(Real.exp (-(Real.pi*μ j)))) • star (E (F j)))

include hw hμ hF in
omit [DecidableEq ι] [Fintype κ] in
theorem ortho_same (i j : κ) : W (F i) (F j) = 0 := by
  have hh := congrArg norm (hw (star (F i)) (star (F j)))
  rw [hF i,hF j,W_smul,W_star,hw,W_star] at hh
  simp only [norm_mul, norm_neg,norm_I,norm_conj,one_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hh
  have hlt (k : κ) : Real.exp (-(Real.pi * μ k)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos Real.pi_pos (hμ k)))
  by_contra hn
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn)
    ((mul_lt_of_lt_one_right (Real.exp_pos _) (hlt j)).trans (hlt i))).ne hh

include hw hF in
omit [DecidableEq ι] [Fintype κ] in
theorem ortho_cross (hi : Function.Injective μ) (i j : κ) (hij : i ≠ j) :
    W (F i) (star (F j)) = 0 := by
  have he (a b : κ) :
      ‖W (F a) (star (F b))‖ = Real.exp (-(Real.pi*μ b)) * ‖W (E (F a)) (star (E (F b)))‖ := by
    rw [← one_mul ‖W (F a) _‖,← norm_I,← norm_neg I,← norm_mul,← hw,hF]
    conv_lhs => rw [←one_smul ℂ (E (F a)),W_smul]
    simp [-ofReal_exp]
  have hc := he j i
  rw [W_swap (F j), W_swap (E (F j)),
      show W (star (F i)) (F j) = conj (W (F i) (star (F j))) by rw [←W_star,star_star],
      show W (star (E (F i))) (E (F j)) = conj (W (E (F i)) (star (E (F j)))) by
        rw [← W_star,star_star], norm_neg,norm_neg,norm_conj,norm_conj] at hc
  have hne : Real.exp (-(Real.pi*μ j)) ≠ Real.exp (-(Real.pi*μ i)) := by
    exact fun h => hij.symm (hi (mul_left_cancel₀ Real.pi_pos.ne' (neg_inj.mp (Real.exp_injective h))))
  have hz : ‖W (E (F i)) (star (E (F j)))‖ = 0 := by
    by_contra hn; exact hne (mul_right_cancel₀ hn ((he i j).symm.trans hc))
  apply norm_eq_zero.mp
  rw [he,hz,mul_zero]

/-- Squared singular values are positive by double reflection. -/
theorem x_positive [Nonempty ι] (hinv : S.map star * S = 1) (i : ι) : 0 < x S i :=
  lt_of_lt_of_le (by exact one_div_pos.mpr (Real.exp_pos _))
    (ReflectLower i) where
  ReflectLower (a : ι) := Reflection.x_lower hinv (upper_spec S) (Real.exp_pos _) a

include hw hμ hF in
/-- A.2, signed sum rule under the stated full late basis. The clock partner P
is real and has been scaled so that its row readout has unit Euclidean mass.
C is the frozen mode. Orthogonality, the sign-dependent branch projection,
and equality of the two norm evaluations are derived, not added as inputs. -/
theorem sum_rule [Nonempty ι] (hi : Function.Injective μ)
    (hnorm : ∀ j, W (F j) (star (F j)) = -I * ε j)
    (he : ∀ j, ε j = 1 ∨ ε j = -1)
    (hp : star P = P) (hP : star (E P) = - E P)
    (hc : W P C ≠ 0)
    (full : ∀ v : V ι, ∃ (e c : ℂ) (a b : κ → ℂ), v = e • C + late P F c a b)
    (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (hs : reflects (fun i => E (u i)) S)
    (hinv : S.map star * S = 1) :
    let r := readout P u
    (∑ j, ε j * (Real.sinh (2 * Real.pi * μ j) / 2) *
      ‖innerRow r (proj (F j) u (ε j))‖^2) =
    ∑ i, ‖coord S r i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i))) ^2 := by
  intro r
  let w := weights S r
  have hf : r = -T S r := frozen_reflect E u hw hs P hP
  have hpf (j) := isolated E hw (hμ j) hp hP (hF j)
  have hc0 : W P (mix w u) = 0 := by rw [W_mix,hp];exact frozen_cancel hf
  obtain ⟨c,a,b,hy⟩ := cancel_clock hc hp hpf full hc0
  have hh := late_norm hp hpf (ortho_same E hw hμ hF) hnorm (ortho_cross E hw hF hi) c a b
  dsimp only at hh
  rw [←hy] at hh
  obtain ⟨ha,hb,hn⟩ := hh
  have hL : mass w = ∑ j, ε j * (‖a j‖^2 - ‖b j‖^2) :=
    ofReal_injective ((bd_norm hu' w).symm.trans hn)
  have hZ (j) :
      ‖a j‖^2 - ‖b j‖^2 =
      2 * Real.sinh (2*Real.pi*μ j) * ‖innerRow r (proj (F j) u (ε j))‖^2 := by
    have hz : (ε j:ℂ) ≠ 0 := by rcases he j with he'|he' <;> simp [he']
    have hm := mixed_rows (F j) (ε j) w u
    rw [ha j,hb j,mul_div_cancel_right₀ _ (mul_ne_zero I_ne_zero hz),
      mul_div_cancel_right₀ _ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz)] at hm
    have hβ := heavy_reflect E u hw hs (F j) (ε j) _ (hF j)
    have hsel := (canonical u hu hu' P (F j) (ε j) hp (hpf j) (he j) (hnorm j)).2
    have ht := branch_coeff hinv (Real.exp_pos _) hβ hsel
    rw [hm.1,hm.2,ht.1,ht.2,norm_mul,norm_mul,norm_star,mul_pow,mul_pow,div_eq_mul_inv,
      ← ofReal_inv,phase_norm,phase_norm, mul_assoc (2:ℝ) Real.pi,← hyp]
    ring
  have hR := weighted_mass hinv hf (x_positive hinv)
  change mass w = _ at hR
  simp_rw [hZ] at hL
  simp_rw [p_weight (x_positive hinv _)] at hR
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Eq.trans ?_ ((hL.symm.trans hR).trans ?_)
  · apply Finset.sum_congr rfl; intros; ring
  · apply Finset.sum_congr rfl; intros; ring
