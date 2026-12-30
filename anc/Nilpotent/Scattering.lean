import Nilpotent.Flux
import Nilpotent.Transport
import Nilpotent.Strip
import Nilpotent.Continuation

/-! The real-axis scattering map is an isomorphism once its limits exist.
Nondegeneracy at every finite time precludes loss of a channel at infinity.
-/
noncomputable section
namespace Nilpotent.Incoming
open Complex Frobenius Dynamics Filter Topology

variable {ρ m : ℝ}
def Asym (M : Modes 1 m ρ 1) (c : V) (p : Data) :=
  Tendsto (fun x : ℝ => F ρ (↑(-Real.log x)) (M.combo (-Real.log x) c)) atTop (𝓝 p)

theorem F_add (ρ : ℝ) (t : ℂ) (x y : V) :
    F ρ t (x + y) = F ρ t x + F ρ t y := by
  funext i j
  simp [F,B,w,v]; ring

theorem F_mul (ρ : ℝ) (t : ℂ) (x : V) (a : ℂ) :
    F ρ t (a • x) = a • F ρ t x := by
  funext i j
  simp [F,B,w,v]; ring

theorem scatter_flux {M : Modes 1 m ρ 1} {a c : V} {p q : Data}
    (hp : Asym M a p) (hq : Asym M c q) (t : ℝ) :
    W 1 ρ t (M.combo t a) (M.combo t c) = current p q := by
  unfold Asym at hp hq
  have h := (current_cont.tendsto (p,q)).comp (hp.prodMk_nhds hq)
  refine tendsto_nhds_unique ?_ h
  apply tendsto_const_nhds.congr
  intro x
  change _ = current (F ρ _ (M.combo (-Real.log x) a)) (F ρ _ _)
  rw [← flux]
  exact W_const (M.combo_sol one_pos _) (M.combo_sol one_pos _) t _

theorem scattering (M : Modes 1 m ρ 1) (hm : 9*(1:ℝ)^2/4 < m+ρ^2)
    (all : ∀ c : V, ∃ p : Data, Asym M c p) (p : Data) :
    ∃! c : V, Asym M c p := by
  choose L h using all
  unfold Asym at h
  let T : V →ₗ[ℂ] Data :=
    { toFun := L
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (h (x+y))
        simp only [map_add,F_add]
        exact (h x).add (h y)
      map_smul' := by
        intro a x
        apply tendsto_nhds_unique (h (a • x))
        simp only [map_smul,F_mul,RingHom.id_apply]
        exact (h x).const_smul a }
  have inj : Function.Injective T := by
    intro a b he
    change L a = L b at he
    apply M.independent one_pos hm 0
    apply Modes.W_nondeg 1 ρ 0
    intro z
    obtain ⟨c,rfl⟩ := M.spanning one_pos hm 0 z
    rw [scatter_flux (M:=M) (h c) (h a),scatter_flux (M:=M) (h c) (h b),he]
  have dim : Module.finrank ℂ V = Module.finrank ℂ Data := by
    simp [V,Data,J,Module.finrank_pi_fintype]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  obtain ⟨c,rfl⟩ := sur p
  exact ⟨c,h c,fun d hd => inj (tendsto_nhds_unique (h d) hd)⟩
