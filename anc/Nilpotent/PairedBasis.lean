import Nilpotent.SameSpeed

/-! Conjugate-paired diagonalization of a real skew connection.
Positive-frequency rows are chosen freely. The kernel uses a real basis
from the real spectral theorem applied to A Aᵀ. -/
noncomputable section
namespace Nilpotent.Channels.Pairing
open Matrix Complex
open scoped ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

private theorem diag_count {H P : Matrix ι ι ℂ} {ν : ι → ℝ} (hu : Pᴴ * P = 1)
    (he : P * H = diagonal (fun i => (ν i:ℂ)) * P) :
    H.charpoly.roots = Finset.univ.val.map (fun i => (ν i:ℂ)) := by
  have h : H.charpoly = (diagonal (fun i => (ν i:ℂ))).charpoly := by
    conv_lhs =>
      rw [← Matrix.one_mul H,← hu,Matrix.mul_assoc,he,charpoly_mul_comm,
        Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.mul_one]
  rw [h,charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private abbrev Rows (ν w : ι → ℝ) :=
  ({i // 0 < ν i} ⊕ {i // 0 < ν i}) ⊕ {i // w i = 0}

private theorem size {H P Q : Matrix ι ι ℂ} {ν w : ι → ℝ} (ht : Hᵀ = -H)
    (hp : Pᴴ * P = 1) (he : P * H = diagonal (fun i => (ν i:ℂ)) * P)
    (hq : Qᴴ * Q = 1) (hf : Q * (H*H) = diagonal (fun i => (w i:ℂ)) * Q) :
    Fintype.card (Rows ν w) = Fintype.card ι := by
  have hneg : P * (-H) = diagonal (fun i => (↑(-ν i):ℂ)) * P := by
    rw [Matrix.mul_neg,he,← Matrix.neg_mul, Matrix.diagonal_neg]
    simp
  have hsq : P * (H*H) = diagonal (fun i => (↑(ν i ^ 2):ℂ)) * P := by
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, he,← Matrix.mul_assoc,diagonal_mul_diagonal]
    simp [sq]
  have h : Finset.univ.val.map ν = Finset.univ.val.map (fun i => -ν i) := by
    apply Multiset.map_injective ofReal_injective
    rw [Multiset.map_map,Multiset.map_map]
    simpa only [Function.comp_def] using
      (diag_count hp he).symm.trans (by rw [← charpoly_transpose H,ht,diag_count hp hneg])
  have h' : Finset.univ.val.map w = Finset.univ.val.map (fun i => ν i ^ 2) := by
    apply Multiset.map_injective ofReal_injective
    rw [Multiset.map_map,Multiset.map_map]
    exact (diag_count hq hf).symm.trans (diag_count hp hsq)
  have hn := congrArg (Multiset.countP (fun x : ℝ => 0 < x)) h
  have hz := congrArg (Multiset.countP (fun x : ℝ => x = 0)) h'
  simp only [Multiset.countP_map,neg_pos, sq_eq_zero_iff] at hn hz
  have k : Fintype.card (Rows ν w) =
      Fintype.card {i // 0 < ν i ∨ ν i < 0} + Fintype.card {i // ν i = 0} := by
    have hdis : Disjoint (fun i => 0 < ν i) (fun i => ν i < 0) :=
      fun _ ha hb i hi => (ha i hi).not_gt (hb i hi)
    simp only [Rows,Fintype.card_sum,Fintype.card_subtype_or_disjoint _ _ hdis,Fintype.card_subtype,
      Finset.card_def, Finset.filter_val]
    rw [hz,← hn]
  have e : {i // 0 < ν i ∨ ν i < 0} ≃ {i // ¬ν i = 0} :=
    Equiv.subtypeEquivRight (fun i => by constructor <;> intro h <;> grind)
  rw [k,Fintype.card_congr e,Fintype.card_subtype_compl]
  exact Nat.sub_add_cancel (Fintype.card_subtype_le _)

variable {H P Q : Matrix ι ι ℂ} {ν w : ι → ℝ}

private def sign : Rows ν w → ℝ
  | .inl (.inl i) => ν i
  | .inl (.inr i) => -ν i
  | .inr _ => 0

private def vr (P Q : Mat) : Rows ν w → ι → ℂ
  | .inl (.inl i) => P i
  | .inl (.inr i) => star (P i)
  | .inr i => Q i

private def pair : Rows ν w → Rows ν w
  | .inl (.inl i) => .inl (.inr i)
  | .inl (.inr i) => .inl (.inl i)
  | .inr i => .inr i

private theorem rows_eigen (ht : Hᵀ = -H) (hh : H.IsHermitian)
    (he : P * H = diagonal (fun i => (ν i:ℂ)) * P)
    (hf : Q * (H*H) = diagonal (fun i => (w i:ℂ)) * Q)
    (i : Rows ν w) : vr P Q i ᵥ* H = (sign i:ℂ) • vr P Q i := by
  have hp (i : ι) : P i ᵥ* H = (ν i:ℂ) • P i := by
    funext j
    change (P * H) i j = (ν i:ℂ) * P i j
    rw [he,diagonal_mul]
  rcases i with (i|i)|i
  · exact hp _
  · have a := congrArg star (hp i)
    rw [star_vecMul,hh.eq,← vecMul_transpose,ht,vecMul_neg,star_smul,star_def,conj_ofReal] at a
    simpa [vr, sign] using congrArg Neg.neg a
  have h : Q i ᵥ* (H*H) = 0 := by
    funext j
    change (Q * (H*H)) i j = 0
    rw [hf,diagonal_mul,i.property,ofReal_zero,zero_mul]
  simp only [vr,sign,ofReal_zero,zero_smul]
  rw [← dotProduct_star_self_eq_zero,dotProduct_comm,star_vecMul,hh.eq,
    dotProduct_mulVec,vecMul_vecMul,h,zero_dotProduct]

omit [DecidableEq ι] in
private theorem orthog (hh : H.IsHermitian) {a b : ℝ} (hne : a ≠ b)
    {x y : ι → ℂ} (hx : x ᵥ* H = (a:ℂ) • x) (hy : y ᵥ* H = (b:ℂ) • y) :
    x ⬝ᵥ star y = 0 := by
  have e := congrArg star hy
  rw [star_vecMul,hh.eq,star_smul,star_def,conj_ofReal] at e
  have h := dotProduct_mulVec x H (star y)
  rw [e,hx,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (by rw [sub_mul,h,sub_self] : ((a:ℂ)-b)*(x ⬝ᵥ star y) = 0)).resolve_left
    (sub_ne_zero.mpr (fun h => hne (ofReal_injective h)))

private theorem ortho (ht : Hᵀ = -H) (hh : H.IsHermitian)
    (hp : Pᴴ * P = 1) (he : P * H = diagonal (fun i => (ν i:ℂ)) * P)
    (hq : Qᴴ * Q = 1) (hf : Q * (H*H) = diagonal (fun i => (w i:ℂ)) * Q)
    (i j : Rows ν w) :
    vr P Q i ⬝ᵥ star (vr P Q j) = if i=j then 1 else 0 := by
  by_cases h : sign i = sign j
  · have hu {A : Mat} (hA : Aᴴ * A = 1) (i j : ι) :
        A i ⬝ᵥ star (A j) = if i=j then 1 else 0 := by
      change (A*Aᴴ) i j = _
      rw [mul_eq_one_comm.mp hA,Matrix.one_apply]
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
      simp only [sign] at h
    · simp [vr,hu hp,Subtype.ext_iff]
    · linarith [i.property,j.property]
    · linarith [i.property]
    · linarith [i.property,j.property]
    · rw [vr,vr,star_star,dotProduct_comm,hu hp]
      simp [Subtype.ext_iff,eq_comm]
    · linarith [i.property]
    · linarith [j.property]
    · linarith [j.property]
    · simp [vr,hu hq,Subtype.ext_iff]
  rw [ite_eq_right (ne_of_apply_ne sign h)]
  exact orthog hh h (rows_eigen ht hh he hf _) (rows_eigen ht hh he hf _)

private theorem assemble (ht : Hᵀ = -H) (hh : H.IsHermitian)
    (hp : Pᴴ * P = 1) (he : P * H = diagonal (fun i => (ν i:ℂ)) * P)
    (hq : Qᴴ * Q = 1) (hf : Q * (H*H) = diagonal (fun i => (w i:ℂ)) * Q)
    (hreal : ∀ i, star (Q i) = Q i) :
    ∃ (L : Mat) (μ : ι → ℝ) (p : ι → ι), Lᴴ * L = 1 ∧
      L * H = diagonal (fun i => (μ i:ℂ)) * L ∧ Function.Involutive p ∧
      (∀ i, μ (p i) = -μ i) ∧ (∀ i, L (p i) = star (L i)) := by
  let e := (Fintype.equivOfCardEq (size ht hp he hq hf)).symm
  let L : Mat := Matrix.of fun i => vr P Q (e i)
  refine ⟨L,sign ∘ e,fun i => e.symm (pair (e i)),?_,?_,?_,?_,?_⟩
  · apply mul_eq_one_comm.mp
    ext i j
    change vr P Q (e i) ⬝ᵥ star (vr P Q (e j)) = _
    simp only [ortho ht hh hp he hq hf,Matrix.one_apply,e.apply_eq_iff_eq]
  · ext i j
    rw [diagonal_mul]
    exact congrFun (rows_eigen ht hh he hf (e i)) j
  · intro i
    have h (x : Rows ν w) : pair (pair x) = x := by rcases x with (x|x)|x <;> rfl
    simp only [e.apply_symm_apply,h,e.symm_apply_apply]
  · intro i
    simp only [Function.comp_apply,e.apply_symm_apply]
    rcases e i with (x|x)|x <;> simp [pair,sign]
  intro i
  change vr P Q (e (e.symm (pair (e i)))) = star (vr P Q (e i))
  rw [e.apply_symm_apply]
  rcases e i with (x|x)|x <;> simp [pair,vr,hreal]

theorem paired_basis {A : Matrix ι ι ℝ} (ha : Aᵀ = -A) :
    ∃ (L : Mat) (ν : ι → ℝ) (p : ι → ι), Lᴴ * L = 1 ∧
      L * A.map ofReal = Normal.D ν * L ∧ Function.Involutive p ∧
      (∀ i, ν (p i) = -ν i) ∧ (∀ i, L (p i) = star (L i)) := by
  let H : Mat := (-I) • A.map ofReal
  have ht : Hᵀ = -H := by
    unfold H
    rw [transpose_smul,← transpose_map,ha,Matrix.map_neg ofReal ofReal_neg,smul_neg]
  have hh : H.IsHermitian := by
    unfold IsHermitian
    ext i j
    have h : A j i = -A i j := congrFun (congrFun ha i) j
    simp [H,h]
  let P : Mat := ↑(star hh.eigenvectorUnitary)
  have hp : Pᴴ * P = 1 := Unitary.coe_star_mul_self (star hh.eigenvectorUnitary)
  have he : P * H = diagonal (fun i => (hh.eigenvalues i:ℂ)) * P := by
    have h : P * H * Pᴴ = diagonal (fun i => (hh.eigenvalues i:ℂ)) :=
      hh.conjStarAlgAut_star_eigenvectorUnitary
    rw [← h,Matrix.mul_assoc _ Pᴴ,hp,Matrix.mul_one]
  have hk := isHermitian_mul_conjTranspose_self A
  let R : Matrix ι ι ℝ := ↑(star hk.eigenvectorUnitary)
  have hr : Rᴴ * R = 1 := Unitary.coe_star_mul_self (star hk.eigenvectorUnitary)
  have hfr : R * (A*Aᴴ) = diagonal hk.eigenvalues * R := by
    have h : R * (A*Aᴴ) * Rᴴ = diagonal hk.eigenvalues := hk.conjStarAlgAut_star_eigenvectorUnitary
    rw [← h,Matrix.mul_assoc _ Rᴴ,hr,Matrix.mul_one]
  let Q := R.map ofReal
  have hmap (X Y : Matrix ι ι ℝ) : (X*Y).map ofReal = X.map ofReal * Y.map ofReal :=
    Matrix.map_mul (f:=ofRealHom)
  have hq : Qᴴ * Q = 1 := by
    unfold Q
    rw [← conjTranspose_map _ (by intro x; simp),← hmap,hr,Matrix.map_one _ ofReal_zero ofReal_one]
  have hsq : H * H = (A*Aᴴ).map ofReal := by
    have hA : Aᴴ = -A := by simpa using ha
    rw [hmap,hA,Matrix.map_neg _ ofReal_neg,Matrix.mul_neg]
    unfold H
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul_neg,I_mul_I,neg_one_smul]
  have hf : Q * (H*H) = diagonal (fun i => (hk.eigenvalues i:ℂ)) * Q := by
    have hdiag : (diagonal hk.eigenvalues).map ofReal = diagonal (fun i => (hk.eigenvalues i:ℂ)) := by
      ext i j
      by_cases h : i=j <;> simp [h]
    unfold Q
    rw [hsq,← hmap,hfr,hmap,hdiag]
  obtain ⟨L,ν,p,hl,he',a,b,c⟩ := assemble ht hh hp he hq hf
    (by intro i; funext j; simp [Q])
  refine ⟨L,ν,p,hl,?_,a,b,c⟩
  have h := congrArg (fun Z : Mat => I • Z) he'
  simp only [H,Matrix.mul_smul,smul_smul,mul_neg,I_mul_I,neg_neg,one_smul] at h
  rw [h,← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases hj : i=j <;> simp [Normal.D,hj]

end Nilpotent.Channels.Pairing
