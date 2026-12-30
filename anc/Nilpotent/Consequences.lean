import Nilpotent.Paper
import Nilpotent.RaysLimit
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Nilpotent.Signals
open Real Dynamics Filter Topology

theorem period {μ l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l)
    (h : 1 ≤ Q μ l) (hm : 0 ≤ μ^2+9/4-l^2) : 11.45 < 2*π/μ := by
  have he := ((window hμ hl).mp ⟨h,hm⟩).1
  rw [lt_div_iff₀ hμ]
  linarith [pi_gt_d6,Cert.bracket.2]

theorem region {μ l : ℝ} (hμ : 0 < μ) (hs : μ ≤ 0.4) (hl : 2 ≤ l) :
    Q 0.4 2 ≤ Q μ l :=
  ((at_mixing (l:=2) (by norm_num)).antitoneOn hμ (by norm_num : (0.4:ℝ) ∈ Set.Ioi 0) hs).trans
    ((Qmono hμ).monotoneOn (by norm_num) (by exact (show (0:ℝ) ≤ l by linarith)) hl)

theorem contours_band {T : ℝ} (ht : 0 < T) :
    ∀ᶠ μ in atTop, ∀ l ∈ ({unitC μ, threshold T μ} : Set ℝ),
      let m := μ^2+9/4-l^2
      m < 0 ∧ 0 < √(-m) ∧ ∀ p : ℝ, 0 < p → (lower m l p < 0 ↔ p < √(-m)) := by
  filter_upwards [over_line ht,eventually_ge_atTop 1] with μ he hu
  intro l hl m
  have g : 2*μ < l := by
    rcases Set.mem_insert_iff.mp hl with h|h
    · exact h.symm ▸ C_needs hu
    rw [Set.mem_singleton_iff.mp h];exact he
  have hn : m < 0 := by
    unfold m
    nlinarith [mul_pos (sub_pos.mpr g) (show 0 < l+2*μ by linarith)]
  refine ⟨hn,Real.sqrt_pos.mpr (by linarith),fun p hp => ?_⟩
  rw [negative_band (by unfold m;nlinarith) hp,and_iff_right hn]
end Nilpotent.Signals
