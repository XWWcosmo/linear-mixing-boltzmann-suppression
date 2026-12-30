import Nilpotent.Multifield
import Nilpotent.Common
import Nilpotent.Boundary
import Nilpotent.Circular

/-! Same-speed reflection in arbitrary degenerate eigenspaces.
Both Gram matrices are diagonal, with multiplicities retained. -/
noncomputable section
namespace Nilpotent.Channels
open Matrix Complex General Reflection
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L S : Matrix ι ι ℂ} {ν : ι → ℝ}
    (hl : Lᴴ * L = 1)
    (hs : ∀ j i, S j i = ↑(Real.exp (-Real.pi * ν i)) * (L.map star * Lᴴ) j i)
    (hp : ∀ j i, S j i ≠ 0 → ν j = -ν i)

private lemma diag_real (a : ι → ℝ) :
    (diagonal (fun i => (a i : ℂ)))ᴴ * diagonal (fun i => (a i : ℂ)) =
      diagonal (fun i => (a i : ℂ)^2) := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  simp [sq]

include hl hs in
theorem right_gram : Sᴴ * S = diagonal (fun i => (↑(Real.exp (-2*Real.pi*ν i)):ℂ)) := by
  let a := fun i => Real.exp (-Real.pi * ν i)
  let Z := L.map star * Lᴴ
  have ht : S = Z * diagonal (fun i => (a i:ℂ)) := by
    ext i j
    rw [hs,mul_diagonal,mul_comm]
  have hu : Zᴴ * Z = 1 := mul_eq_one_comm.mp (common_unitary hl)
  rw [ht,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Zᴴ, hu,Matrix.one_mul,diag_real]
  congr 1
  funext i
  rw [← ofReal_pow, sq, ← Real.exp_add]
  congr 2
  ring

include hl hs hp in
theorem left_gram : S * Sᴴ = diagonal (fun i => (↑(Real.exp (2*Real.pi*ν i)):ℂ)) := by
  let a := fun i => Real.exp (Real.pi * ν i)
  let Z := L.map star * Lᴴ
  have ht : S = diagonal (fun i => (a i:ℂ)) * Z := by
    ext j i
    rw [diagonal_mul]
    by_cases h : S j i = 0
    · have he := (mul_eq_zero.mp ((hs j i).symm.trans h)).resolve_left
        (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      rw [h,show Z j i = 0 from he,mul_zero]
    rw [hs]
    simp [Z,a,hp j i h,neg_mul]
  have hu : Z * Zᴴ = 1 := common_unitary hl
  rw [ht,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Z, hu,Matrix.one_mul,
    diagonal_conjTranspose,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [Pi.star_apply, star_def, conj_ofReal,← ofReal_mul,← Real.exp_add]
  congr 2
  ring

private lemma singular_values {w : ι → ℝ}
    (h : (S*Sᴴ).charpoly = (diagonal (fun i => (w i:ℂ))).charpoly) :
    Finset.univ.val.map (Reflection.x S) = Finset.univ.val.map w := by
  apply Multiset.map_injective ofReal_injective
  rw [Multiset.map_map,Multiset.map_map]
  change Finset.univ.val.map (RCLike.ofReal ∘ (gram S).eigenvalues) = _
  rw [← (gram S).roots_charpoly_eq_eigenvalues,h,charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

include hl hs hp in
theorem signed_spectrum :
    Finset.univ.val.map (Reflection.x S) =
      Finset.univ.val.map (fun i => Real.exp (2*Real.pi*ν i)) ∧
    Finset.univ.val.map (Reflection.x S) =
      Finset.univ.val.map (fun i => Real.exp (-2*Real.pi*ν i)) := by
  constructor
  · exact singular_values (by rw [left_gram hl hs hp])
  exact singular_values (by rw [charpoly_mul_comm,right_gram hl hs])

include hl hs hp in
theorem common_shift [Nonempty ι] :
    singularShift S = Finset.univ.sup' Finset.univ_nonempty (fun i => |ν i|) := by
  obtain ⟨h₁,h₂⟩ := signed_spectrum hl hs hp
  have lower (t : ℝ) (ht : Real.exp t ∈ Finset.univ.val.map (Reflection.x S)) :
      t ≤ Real.pi*(2*singularShift S) := by
    obtain ⟨a,_,he⟩ := Multiset.mem_map.mp ht
    exact Real.exp_le_exp.mp (he ▸ upper_spec S a)
  apply le_antisymm
  · obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Reflection.x S)
    have hw : Reflection.x S a ∈ Finset.univ.val.map (Reflection.x S) :=
      Multiset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    rw [h₁] at hw
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hw
    rw [singularShift,upper,ha,← hi,Real.log_exp, mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]
    exact (le_abs_self _).trans (Finset.le_sup' (fun j => |ν j|) (Finset.mem_univ i))
  apply Finset.sup'_le
  intro i _
  have hpos := lower (2*Real.pi*ν i) (by rw [h₁]; exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hneg := lower (-2*Real.pi*ν i) (by rw [h₂]; exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rw [abs_le']
  constructor <;> apply le_of_mul_le_mul_left _ Real.pi_pos <;> linarith

namespace Vacuum
variable {A M G : Matrix ι ι ℝ} (v : Vacuum A M G)
theorem same_speed [Nonempty ι] (h : v.blocks S) (hc : ∀ i j, v.d i = v.d j) :
    singularShift S = Finset.univ.sup' Finset.univ_nonempty (fun i => |v.ν i|) :=
  common_shift v.hl (fun j i => ((h i j).2 (hc j i)).1) (fun j i => ((h i j).2 (hc j i)).2)

end Vacuum
end Nilpotent.Channels
