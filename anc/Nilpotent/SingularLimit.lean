import Nilpotent.Reflection

/-! Sequential continuity of the unordered squared singular values,
including limiting changes of basis by unitary congruence. -/
noncomputable section
namespace Nilpotent.Reflection
open Matrix Filter Complex
open scoped Topology ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

private lemma U_bound (S : Mat) (i j : ι) : ‖U S i j‖ ≤ 1 := by
  have h := congrFun (congrFun (U_right S) i) i
  have e : (mass (U S i) : ℂ) = 1 := by
    rw [← innerRow_self,innerRow_sum]
    simpa [Matrix.mul_apply] using h
  have h1 : mass (U S i) = 1 := by exact ofReal_injective (by rw [e,ofReal_one])
  have hle : ‖U S i j‖^2 ≤ mass (U S i) := Finset.single_le_sum
    (f:=fun k => ‖U S i k‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [h1] at hle
  nlinarith

private lemma unitary_subseq (S : ℕ → Mat) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ Q : Mat, Tendsto (fun n => U (S (j n))) atTop (𝓝 Q) := by
  let W : ℕ → ι → ι → ℂ := fun n i j => U (S n) i j
  have h (n : ℕ) : W n ∈ Metric.closedBall (0:ι → ι → ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => U_bound _ _ _
  obtain ⟨v,_,j,hj,hv⟩ := (isCompact_closedBall _ _).tendsto_subseq h
  refine ⟨j,hj,Matrix.of v,?_⟩
  have hc : Continuous (fun P : ι → ι → ℂ => Matrix.of P) := continuous_matrix
    (fun i k => by simp only [Matrix.of_apply]; fun_prop)
  exact (hc.tendsto _).comp hv

private lemma conjugate_charpoly (L M : Mat) (hl : Lᴴ * L = 1) :
    (Lᴴ * M * L).charpoly = M.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc,mul_eq_one_comm.mp hl,Matrix.one_mul]

private lemma congruence_charpoly (L S : Mat) (hl : Lᴴ * L = 1) :
    ((Lᵀ*S*L)*(Lᵀ*S*L)ᴴ).charpoly = (S*Sᴴ).charpoly := by
  have ht : L.map star * Lᵀ = 1 := by
    have e := congrArg Matrix.transpose (mul_eq_one_comm.mp hl)
    rwa [transpose_mul,conjTranspose_transpose,transpose_one] at e
  rw [conjTranspose_mul,conjTranspose_mul,transpose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc L Lᴴ,mul_eq_one_comm.mp hl,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc S, charpoly_mul_comm,
    Matrix.mul_assoc _ _ Lᵀ,ht,Matrix.mul_one]

private lemma diag_eigen (S : Mat) :
    (U S)ᴴ * (S*Sᴴ) * U S = diagonal (fun i => (x S i : ℂ)) := by
  rw [spectral,← Matrix.mul_assoc, ← Matrix.mul_assoc,U_left,Matrix.one_mul,
    Matrix.mul_assoc,U_left,Matrix.mul_one]

private lemma charpoly_spectrum {S : Matrix ι ι ℂ} {w : ι → ℝ}
    (h : (diagonal (fun i => (w i:ℂ))).charpoly = (S*Sᴴ).charpoly) :
    Finset.univ.val.map w = Finset.univ.val.map (x S) := by
  apply Multiset.map_injective ofReal_injective
  rw [Multiset.map_map,Multiset.map_map]
  change _ = Finset.univ.val.map (RCLike.ofReal ∘ (gram S).eigenvalues)
  rw [← (gram S).roots_charpoly_eq_eigenvalues,← h,charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

theorem singular_limit {S : ℕ → Matrix ι ι ℂ} {L S₀ : Matrix ι ι ℂ} (hl : Lᴴ * L = 1)
    (hs : Tendsto S atTop (𝓝 (Lᵀ*S₀*L))) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ x₀ : ι → ℝ, Tendsto (fun n => x (S (j n))) atTop (𝓝 x₀) ∧
      Finset.univ.val.map x₀ = Finset.univ.val.map (x S₀) := by
  obtain ⟨j,hj,Q,hQ⟩ := unitary_subseq S
  have hu : Qᴴ * Q = 1 := by
    have h := hQ.star.mul hQ
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ?_)
    exact (U_left _).symm
  let A := Lᵀ*S₀*L
  let H := Qᴴ * (A*Aᴴ) * Q
  let x₀ := fun i => (H i i).re
  have hj' := hs.comp hj.tendsto_atTop
  have hd : Tendsto (fun n => diagonal (fun i => (x (S (j n)) i:ℂ))) atTop (𝓝 H) := by
    apply ((hQ.star.mul (hj'.mul hj'.star)).mul hQ).congr
    intro n
    exact diag_eigen _
  have hx : Tendsto (fun n => x (S (j n))) atTop (𝓝 x₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : Continuous (fun R : Mat => (R i i).re) := by fun_prop
    simpa only [Function.comp_def,diagonal_apply_eq,ofReal_re] using! (hc.tendsto H).comp hd
  refine ⟨j,hj,x₀,hx,charpoly_spectrum ?_⟩
  have hc : Continuous (fun w : ι → ℝ => diagonal (fun i => (w i:ℂ))) :=
    Continuous.matrix_diagonal (by fun_prop)
  have e : diagonal (fun i => (x₀ i:ℂ)) = H := tendsto_nhds_unique ((hc.tendsto x₀).comp hx) hd
  rw [e]
  unfold H A
  rw [conjugate_charpoly _ _ hu,congruence_charpoly _ _ hl]

end Nilpotent.Reflection
