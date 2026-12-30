import Nilpotent.Collision

/-! Ordered singular values at sound-speed degeneracy. The order statistics
are defined by finite max-min operations, with no eigenvector continuity
assumption and without requiring the ordered values to be distinct. -/
noncomputable section
namespace Nilpotent.AppB
open Finset Matrix Complex General Channels Reflection Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] {k : ℕ}

def kth (a : ι → ℝ) (hk : 0 < k) (hn : k ≤ Fintype.card ι) : ℝ :=
  ((univ : Finset ι).powersetCard k).attach.sup'
    (powersetCard_nonempty.mpr (by simpa using hn)).attach
    (fun t => t.val.inf' (card_pos.mp ((mem_powersetCard.mp t.property).2.symm ▸ hk)) a)

theorem kth_spec (a : ι → ℝ) (hk : 0 < k) (hn : k ≤ Fintype.card ι) (r : ℝ) :
    r ≤ kth a hk hn ↔ k ≤ Multiset.countP (fun y => r ≤ y) (univ.val.map a) := by
  classical
  unfold kth
  rw [le_sup'_iff,Multiset.countP_map]
  change _ ↔ k ≤ #(univ.filter (fun i => r ≤ a i))
  constructor
  · rintro ⟨t,_,ht⟩
    rw [le_inf'_iff] at ht
    rw [←(mem_powersetCard.mp t.property).2]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,ht i hi⟩
  · intro h
    obtain ⟨t,ht⟩ := powersetCard_nonempty.mpr h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    let p := (⟨t,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩ :
      ↥((univ : Finset ι).powersetCard k))
    refine ⟨p,mem_attach _ _,(le_inf'_iff _ _).mpr ?_⟩
    intro i hi
    exact (mem_filter.mp (hs hi)).2

theorem kth_continuous (hk : 0 < k) (hn : k ≤ Fintype.card ι) :
    Continuous (fun a : ι → ℝ => kth a hk hn) := by
  unfold kth
  apply Continuous.finset_sup'_apply
  intro t _
  apply Continuous.finset_inf'_apply
  exact fun i _ => continuous_apply i

theorem kth_symmetric (hk : 0 < k) (hn : k ≤ Fintype.card ι) (a b : ι → ℝ)
    (he : univ.val.map a = univ.val.map b) : kth a hk hn = kth b hk hn := by
  apply le_antisymm
  · rw [kth_spec, ←he, ←kth_spec a hk hn]
  · rw [kth_spec,he,←kth_spec b hk hn]

variable [DecidableEq ι] {A M G₀ : Matrix ι ι ℝ} {G : ℕ → Matrix ι ι ℝ}
    {v₀ : Vacuum A M G₀} {v : ∀ n, Vacuum A M (G n)}
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg₀ : G₀ᵀ = G₀) (hg : ∀ n, (G n)ᵀ = G n)

def singular (S : Matrix ι ι ℂ) (hk : 0 < k) (hn : k ≤ Fintype.card ι) :=
  Real.sqrt (kth (x S) hk hn)

theorem ordered_limit (h₀ : G₀.PosDef) (ht : Tendsto G atTop (𝓝 G₀))
    {S : ℕ → Matrix ι ι ℂ} {S₀ : Matrix ι ι ℂ}
    (hs : ∀ n, reflects (fun i => (v n).f.E ha hm (hg n) 0 ((v n).u i)) (S n))
    (hs₀ : reflects (fun i => v₀.f.E ha hm hg₀ 0 (v₀.u i)) S₀)
    (hk : 0 < k) (hn : k ≤ Fintype.card ι) :
    Tendsto (fun n => singular (S n) hk hn) atTop (𝓝 (singular S₀ hk hn)) :=
  (Real.continuous_sqrt.tendsto _).comp (spectral_limit ha hm hg₀ hg h₀ ht hs hs₀
    (fun a => kth a hk hn) (kth_continuous hk hn) (kth_symmetric hk hn))

end Nilpotent.AppB
