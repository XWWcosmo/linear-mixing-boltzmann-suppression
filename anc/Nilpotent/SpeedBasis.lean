import Nilpotent.Normal
import Mathlib.Analysis.Matrix.PosDef

/-! # Orthonormal ultraviolet basis with arbitrary speed degeneracies -/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

private theorem diagonal_speed {G : Matrix ι ι ℝ} (hg : G.PosDef) :
    ∃ (L : Mat) (d : ι → ℝ), Lᴴ * L = 1 ∧ (∀ i, 0 < d i) ∧
      L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L := by
  let h := hg.isHermitian
  let P : Matrix ι ι ℝ := ↑(star h.eigenvectorUnitary)
  let d := fun i => Real.sqrt (h.eigenvalues i)
  have hu : Pᴴ * P = 1 := Unitary.coe_star_mul_self (star h.eigenvectorUnitary)
  have hp : P * G * Pᴴ = diagonal h.eigenvalues := h.conjStarAlgAut_star_eigenvectorUnitary
  have he : P * G = diagonal h.eigenvalues * P := by rw [← hp,mul_assoc,hu,mul_one]
  have hmap (X Y : Matrix ι ι ℝ) : (X*Y).map ofReal = X.map ofReal * Y.map ofReal :=
    Matrix.map_mul (f:=ofRealHom)
  refine ⟨P.map ofReal,d, ?_, fun i => Real.sqrt_pos.mpr (hg.eigenvalues_pos i), ?_⟩
  · rw [← conjTranspose_map _ (by intro x; simp), ← hmap, hu,
      Matrix.map_one _ ofReal_zero ofReal_one]
  have hd : (diagonal h.eigenvalues).map ofReal = diagonal (fun i => (d i:ℂ)^2) := by
    ext i j
    by_cases e : i = j
    · subst j
      simp only [Matrix.map_apply,diagonal_apply_eq,d,← ofReal_pow,
        Real.sq_sqrt (hg.eigenvalues_pos i).le]
    simp [diagonal_apply_ne _ e]
  rw [← hmap,he,hmap,← hd]

private theorem diagonal_skew {K : Mat} (hk : Kᴴ = -K) :
    ∃ (P : Mat) (ν : ι → ℝ), P * Pᴴ = 1 ∧ P * K * Pᴴ = Normal.D ν := by
  have h : ((-I) • K).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul,hk]
    simp
  let P : Mat := ↑(star h.eigenvectorUnitary)
  have hu : Pᴴ * P = 1 := Unitary.coe_star_mul_self (star h.eigenvectorUnitary)
  have hp : P * ((-I) • K) * Pᴴ = diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨P,h.eigenvalues,mul_eq_one_comm.mp hu,?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul] at hp
  have he := congrArg (fun Z : Mat => I • Z) hp
  rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul] at he
  rw [he]
  ext i j
  by_cases e : i = j
  · subst j; simp [Normal.D]
  simp [Normal.D,diagonal_apply_ne _ e]

private abbrev E (d : ι → ℝ) (s : ℝ) := {i // d i = s}
private def piece (d : ι → ℝ) (K : Mat) (s : ℝ) : Matrix (E d s) (E d s) ℂ :=
  K.submatrix Subtype.val Subtype.val
private def gather (d : ι → ℝ) (P : ∀ s, Matrix (E d s) (E d s) ℂ) : Mat :=
  Matrix.of fun i j => if h : d j = d i then P (d i) ⟨i,rfl⟩ ⟨j,h⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem inside (d : ι → ℝ) (P : ∀ s, Matrix (E d s) (E d s) ℂ)
    (s : ℝ) (i j : E d s) : gather d P i.val j.val = P s i j := by
  rcases i with ⟨i,rfl⟩
  simp [gather,j.property]

omit [DecidableEq ι] in
private theorem piece_prod (d : ι → ℝ) (R T : Mat) (s : ℝ)
    (hr : (∀ i j, d i ≠ d j → R i j = 0) ∨ (∀ i j, d i ≠ d j → T i j = 0)) :
    piece d (R*T) s = piece d R s * piece d T s := by
  ext i j
  change (∑ k, R i.val k * T k j.val) = ∑ k : E d s, R i.val k.val * T k.val j.val
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => d k = s),add_eq_left]
  apply Finset.sum_eq_zero
  intro k _
  rcases hr with hR|hT
  · rw [hR _ _ (by rw [i.property]; exact Ne.symm k.property),zero_mul]
  rw [hT _ _ (by rw [j.property]; exact k.property),mul_zero]

private theorem block_basis (d : ι → ℝ) {K : Mat} (hk : Kᴴ = -K) :
    ∃ (P : Mat) (ν : ι → ℝ), P * Pᴴ = 1 ∧
      (∀ i j, d i ≠ d j → P i j = 0) ∧ Normal.block d ν (P*K*Pᴴ) := by
  have hsk (s : ℝ) : (piece d K s)ᴴ = -piece d K s := by
    ext i j
    exact congrFun (congrFun hk i.val) j.val
  choose Q μ hu hd using fun s => diagonal_skew (hsk s)
  let P := gather d Q
  let ν := fun i => μ (d i) ⟨i,rfl⟩
  have hP (i j : ι) (h : d i ≠ d j) : P i j = 0 := by simp [P,gather,h.symm]
  have hPt (i j : ι) (h : d i ≠ d j) : Pᴴ i j = 0 := by simp [hP _ _ h.symm]
  have hp (s : ℝ) : piece d P s = Q s := by ext i j; exact inside d Q s i j
  have ht (s : ℝ) : piece d Pᴴ s = (Q s)ᴴ := by rw [← hp]; rfl
  have hv (s : ℝ) (i : E d s) : ν i.val = μ s i := by rcases i with ⟨i,rfl⟩; rfl
  refine ⟨P,ν,?_,hP,?_⟩
  · ext i j
    by_cases h : d i = d j
    · have he : piece d (P*Pᴴ) (d j) = 1 := by
        rw [piece_prod _ _ _ _ (.inl hP),hp,ht,hu]
      have h1 := congrFun (congrFun he ⟨i,h⟩) ⟨j,rfl⟩
      simpa [piece, Matrix.one_apply,Subtype.ext_iff] using h1
    rw [Matrix.one_apply_ne (ne_of_apply_ne d h),Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases he : d i = d k
    · rw [hPt _ _ (he ▸ h), mul_zero]
    rw [hP _ _ he,zero_mul]
  intro i j h
  have he : piece d (P*K*Pᴴ) (d j) = Normal.D (μ (d j)) := by
    rw [piece_prod _ _ _ _ (.inr hPt),piece_prod _ _ _ _ (.inl hP),hp,ht,hd]
  have h1 := congrFun (congrFun he ⟨i,h⟩) ⟨j,rfl⟩
  change (P*K*Pᴴ) i j = Normal.D (μ (d j)) ⟨i,h⟩ ⟨j,rfl⟩ at h1
  rw [h1]
  by_cases e : i = j
  · subst j
    simp [Normal.D,ν]
  rw [Normal.D,Normal.D,diagonal_apply_ne _ (by simp [e]),diagonal_apply_ne _ e]

/-- Orthogonalize the real gradient matrix and then rotate within each
speed block to diagonalize the compressed skew connection. -/
theorem speed_basis {A G : Matrix ι ι ℝ} (ha : Aᵀ = -A) (hg : G.PosDef) :
    ∃ (L : Mat) (d ν : ι → ℝ) (U : Mat), Lᴴ * L = 1 ∧ (∀ i, 0 < d i) ∧
      L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L ∧
      L * A.map ofReal = U * L ∧ Normal.block d ν U := by
  obtain ⟨L,d,hu,hd,hG⟩ := diagonal_speed hg
  let K : Mat := L * A.map ofReal * Lᴴ
  have hA : (A.map ofReal)ᴴ = -A.map ofReal := by
    ext i j
    have h : A j i = -A i j := congrFun (congrFun ha i) j
    simp [h]
  have hk : Kᴴ = -K := by simp [K,hA,mul_assoc]
  obtain ⟨P,ν,hp,hb,hk'⟩ := block_basis d hk
  have hc : P * diagonal (fun i => (d i:ℂ)^2) = diagonal (fun i => (d i:ℂ)^2) * P := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases h : d i = d j
    · rw [h,mul_comm]
    rw [hb _ _ h,zero_mul,mul_zero]
  have hpt := mul_eq_one_comm.mp hp
  refine ⟨P*L,d,ν,P*K*Pᴴ,?_,hd,?_,?_,hk'⟩
  · rw [conjTranspose_mul,mul_assoc,← mul_assoc Pᴴ,hpt,one_mul,hu]
  · rw [mul_assoc,hG,← mul_assoc,hc,mul_assoc]
  unfold K
  rw [mul_assoc _ Pᴴ,← mul_assoc Pᴴ,hpt,one_mul,mul_assoc P _ L,mul_assoc _ Lᴴ,
    hu,mul_one,mul_assoc]

end Nilpotent.Channels
