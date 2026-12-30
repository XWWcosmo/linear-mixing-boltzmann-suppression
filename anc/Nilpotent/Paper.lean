import Nilpotent.Match
import Nilpotent.Imaginary
import Nilpotent.Units
import Nilpotent.Free
import Nilpotent.Critical

/-!
From the Fourier Lagrangian (5.5) to the physical two-point limits.
The signed variable m denotes the bare mass *squared*. The scale factor is
exp(H t). Both helicities are fixed by the incoming plane-wave boundary data.
-/
noncomputable section
namespace Nilpotent.Paper
open Frobenius Frobenius.Modes Dynamics Incoming Reflection Filter
open scoped Topology
variable {H k m ρ : ℝ}

/-- The incoming problem is unique among all Euler–Lagrange solutions. -/
theorem unique_wave (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (p : Data) :
    ∃! X : ℝ → V, EL 1 m ρ 1 (pack X) ∧
      Tendsto (fun x : ℝ => Incoming.F ρ (↑(-Real.log x)) (X (-Real.log x))) atTop (𝓝 p) := by
  obtain ⟨M⟩ := modes_exist one_pos hm 1
  obtain ⟨c,hc⟩ := (exists_unique M hm p).exists
  refine ⟨fun t => M.combo t c,⟨M.combo_sol one_pos c,hc⟩,?_⟩
  intro X h
  obtain ⟨d,hd⟩ := (M.complete one_pos hm h.1).exists
  have ha : Asym M d p := by simp only [Asym,hd]; exact h.2
  rw [(exists_unique M hm p).unique hc ha]
  exact funext fun t => (hd t).symm

theorem exact_power (M : Modes 1 m ρ 1) (c : J → V)
    (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hρ : 0 ≤ ρ) (hi : ∀ i, Asym M (c i) (bd i)) :
    mass (row c 0) = Signals.R (mu 1 m ρ) ρ := by
  rcases hρ.eq_or_lt with e | h
  · subst ρ
    exact free_power M hm c hi
  have hq : 0 < m+ρ^2-2 := by linarith
  obtain ⟨f⟩ := Legendre.exists_sol (m+ρ^2-2) ρ
  obtain ⟨l,hl⟩ := f.limit hq h
  obtain ⟨hx,hy,hxp,hyp⟩ := Legendre.xyz M (c 1) (hi 1)
  exact Legendre.power_of_pair M c hm h hi f hl
    (Legendre.match_pair M (c 1) f hq h hl hx hy hxp hyp)

/-- Equations (5.7)–(5.9), (5.11). The inner limit freezes the first clock.
The outer sample includes the smooth response, using s = -log z. -/
theorem predictions (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+ρ^2) (hρ : 0 ≤ ρ) :
    ∃ (M : Modes 1 (m/H^2) (ρ/H) 1) (c : J → V) (g : ℝ → ℂ) (a : ℂ),
      (∀ i, Asym M (c i) (bd i)) ∧
      (∀ i, EL H m ρ k (pack (Units.column (k:=k) M c i))) ∧
      (∀ i j t f, Fock.observable M c t i (Fock.observable M c t j f) -
          Fock.observable M c t j (Fock.observable M c t i f) =
          (Complex.I * Fock.comm i j) • f) ∧
      0 < Signals.R (mu H m ρ) (ρ/H) ∧
      Tendsto (fun t => Units.measured M c k t t 0) atTop
        (𝓝 (↑(H^2/(2*k^3)*Signals.R (mu H m ρ) (ρ/H) : ℝ) : ℂ)) ∧
      (∀ s, Tendsto (fun t => Units.measured M c k t (Units.back H k s) 1 /
          Units.measured M c k t t 0) atTop (𝓝 (g s))) ∧
      Tendsto (sample (mu H m ρ) g) atTop (𝓝 a) ∧
      ‖a‖^2 * Signals.R (mu H m ρ) (ρ/H) = Signals.C (mu H m ρ) (ρ/H) ∧
      ‖a‖^2 = Signals.Q (mu H m ρ) (ρ/H) ∧
      (1 ≤ ‖a‖ ∧ 0 ≤ m ↔ mu H m ρ ≤ Signals.critical ∧
        Signals.threshold 1 (mu H m ρ) ≤ ρ/H ∧ ρ/H ≤ Signals.free (mu H m ρ)) ∧
      0.548705 < Signals.critical ∧ Signals.critical < 0.548715 := by
  have hu := Units.heavy hH hm
  have hr : 0 ≤ ρ/H := div_nonneg hρ hH.le
  obtain ⟨M⟩ := modes_exist one_pos hu 1
  choose c hi using fun i => (exists_unique M hu (bd i)).exists
  have hp := exact_power M c hu hr hi
  obtain ⟨ha,hp',hc⟩ := M.readout c hu hr hi
  rw [Units.unit_mu hH] at hp ha hc
  rw [hp] at hp' hc
  have he := (eq_div_iff hp'.ne').mpr hc
  refine ⟨M,c,M.mixedSignal c,coef c 2,hi,Units.column_el M c hH hk,
    fun i j t => Fock.canonical_fields M c hi t i j,hp',?_,?_,ha,hc,he,?_,Cert.bracket⟩
  · rw [← hp]; exact Units.frozen_power M c hH hk
  · intro s
    simpa only [Units.time_back hH] using Units.physical_signal M c hH hk hm hi (Units.back H k s)
  · have hm' := heavy_mu hH hm
    rw [← Signals.window hm'.1 hr,Signals.Q,← he,← hm'.2.2]
    have hi' : 1 ≤ ‖coef c 2‖ ↔ 1 ≤ ‖coef c 2‖^2 := by
      constructor <;> intro hu' <;> nlinarith [norm_nonneg (coef c 2)]
    rw [hi',le_div_iff₀ (by positivity : 0 < H^2),zero_mul]
end Nilpotent.Paper
