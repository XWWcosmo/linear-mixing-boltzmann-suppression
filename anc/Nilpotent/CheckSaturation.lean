import Nilpotent.AppABridge

/-! Verify the positive-sign consequence of the signed identity, including
multiplicities of the singular values and zero overlaps. -/
noncomputable section
namespace Nilpotent.Check
open Complex Matrix General General.Even Reflection Channels
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι]
 {S : Matrix ι ι ℂ}

lemma actual_max (hi : S.map star * S = 1) :
    1 ≤ Real.sqrt (upper S) ∧ (∀ i, x S i ≤ Real.sqrt (upper S)^2) ∧
    Real.log (Real.sqrt (upper S)) = Real.pi * singularShift S := by
  have ht (i : ι) : x S i ≤ upper S := Finset.le_sup' _ (Finset.mem_univ _)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hpos := (AppA.x_positive hi i).trans_le (ht i)
  have hge : 1 ≤ upper S := by
    have h := (div_le_iff₀ hpos).mp ((x_lower hi ht hpos i).trans (ht i))
    nlinarith
  refine ⟨by simpa using Real.sqrt_le_sqrt hge,by rwa [Real.sq_sqrt hpos.le],?_⟩
  rw [Real.log_sqrt hpos.le,singularShift]
  have := Real.pi_pos
  field_simp

def share (S : Matrix ι ι ℂ) (n : ι → ℂ) :=
  ∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2

theorem positive_saturation {n : ι → ℂ} {μ : κ → ℝ} {z : κ → ℂ}
    (hi : S.map star * S = 1) (hn : mass n = 1) (hμ : ∀ j, 0 < μ j)
    (hsum : (∑ j, Real.sinh (2*Real.pi*μ j)/2 * ‖z j‖^2) = share S n)
    (j : κ) (heq : ‖z j‖^2 =
      2 * Real.sinh (Real.pi*singularShift S)^2 / Real.sinh (2*Real.pi*μ j)) :
    share S n = Real.sinh (Real.pi*singularShift S)^2 ∧
    ∀ k, k ≠ j → z k = 0 := by
  classical
  obtain ⟨h,hx,ha⟩ := actual_max hi
  have hle := Response.singular_mean h hi hx hn
  rw [ha] at hle
  let a := fun k => Real.sinh (2*Real.pi*μ k)/2 * ‖z k‖^2
  have hp (k) := Real.sinh_pos_iff.mpr (show 0 < 2*Real.pi*μ k by
    have := hμ k; positivity)
  have hp' (k) : 0 ≤ a k :=
    mul_nonneg (div_pos (hp k) (by norm_num)).le (sq_nonneg _)
  have hj : a j = Real.sinh (Real.pi*singularShift S)^2 := by
    dsimp [a]
    rw [heq]
    have := hp j
    field_simp
  change share S n ≤ _ at hle
  have hmax := le_antisymm hle
    (hj.ge.trans ((Finset.single_le_sum (f:=a) (fun k _ => hp' k)
      (Finset.mem_univ j)).trans hsum.le))
  refine ⟨hmax,?_⟩
  have hz : ∑ k ∈ Finset.univ.erase j, a k = 0 := by
    have e := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
    rw [hsum,hmax,hj] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  intro k hk
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp' i)).mp hz k
    (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hzero).resolve_left (div_pos (hp k) (by norm_num)).ne'))

end Nilpotent.Check
