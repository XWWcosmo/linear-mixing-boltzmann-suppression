import Nilpotent.SplitLimit
import Nilpotent.SingularLimit
import Nilpotent.ReflectionLimit

/-! Stability through speed degeneracies, with no uniform lower bound on
speed differences. We keep the entire multiset of squared singular values. -/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter Reflection
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M G₀ : Matrix ι ι ℝ} {G : ℕ → Matrix ι ι ℝ}
    {v₀ : Vacuum A M G₀} {v : ∀ n, Vacuum A M (G n)}
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg₀ : G₀ᵀ = G₀) (hg : ∀ n, (G n)ᵀ = G n)

theorem spectral_limit (h₀ : G₀.PosDef) (ht : Tendsto G atTop (𝓝 G₀))
    {S : ℕ → Matrix ι ι ℂ} {S₀ : Matrix ι ι ℂ}
    (hs : ∀ n, reflects (fun i => (v n).f.E ha hm (hg n) 0 ((v n).u i)) (S n))
    (hs₀ : reflects (fun i => v₀.f.E ha hm hg₀ 0 (v₀.u i)) S₀)
    (F : (ι → ℝ) → ℝ) (hc : Continuous F)
    (hF : ∀ a b : ι → ℝ, Finset.univ.val.map a = Finset.univ.val.map b → F a = F b) :
    Tendsto (fun n => F (x (S n))) atTop (𝓝 (F (x S₀))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h := compact_input ha hm hg₀ (v₀:=v₀) (v:=fun n => v (ns n)) (G:=G ∘ ns) h₀ (ht.comp hns)
  obtain ⟨j,L,hj,hl,hu⟩ := unitary_limit ha hm hg₀ (fun n => hg (ns n)) h id strictMono_id
  have u := reflection_limit ha hm hg₀ (G:=fun n => G (ns (j n)))
    (v₀:=v₀) (v:=fun n => v (ns (j n))) (L:=L) (S:=fun n => S (ns (j n)))
    (fun n => hg (ns (j n))) ((ht.comp hns).comp hj.tendsto_atTop) (fun n => hs (ns (j n))) hs₀ hu
  obtain ⟨k,_,a,ha',he⟩ := singular_limit hl u
  refine ⟨j ∘ k,?_⟩
  rw [← hF a _ he]
  exact (hc.tendsto _).comp ha'

theorem collision (g₀ : G₀.PosDef) (g : ∀ n, (G n).PosDef) (ht : Tendsto G atTop (𝓝 G₀))
    (ha : Aᵀ = -A) (hm : Mᵀ = M) :
    ∃ (v : ∀ n, Vacuum A M (G n)) (v₀ : Vacuum A M G₀)
      (S : ℕ → Matrix ι ι ℂ) (S₀ : Matrix ι ι ℂ),
      (∀ n, reflects (fun i => (v n).f.E ha hm (by simpa using (g n).isHermitian.eq)
        0 ((v n).u i)) (S n)) ∧
      reflects (fun i => v₀.f.E ha hm (by simpa using g₀.isHermitian.eq) 0 (v₀.u i)) S₀ ∧
      ∀ F : (ι → ℝ) → ℝ, Continuous F →
      (∀ a b : ι → ℝ, Finset.univ.val.map a = Finset.univ.val.map b → F a = F b) →
      Tendsto (fun n => F (x (S n))) atTop (𝓝 (F (x S₀))) := by
  obtain ⟨u⟩ := prepared ha hm g₀
  let w := fun n => Classical.choice (prepared ha hm (g n))
  have h₀ : G₀ᵀ = G₀ := by simpa using g₀.isHermitian.eq
  have h (n : ℕ) : (G n)ᵀ = G n := by simpa using (g n).isHermitian.eq
  obtain ⟨T,hT,_⟩ := u.reflection ha hm h₀
  choose S hs using fun n => (w n).reflection ha hm (h n)
  exact ⟨w,u,S,T,fun n => (hs n).1,hT,
    spectral_limit ha hm h₀ h g₀ ht (fun n => (hs n).1) hT⟩
end Nilpotent.Channels
