import Nilpotent.Propagate
import Nilpotent.SpeedBasis
import Nilpotent.TriangularAxis
import Nilpotent.Freeze

/-! Exact de Sitter, H=k=1. A is skew, M is the completed symmetric
mass shifted by -9/4, G is the positive gradient matrix. -/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter Reflection Nilpotent.General.Even
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}

/-- Coordinate and boundary data only. Existence is proved below. -/
structure Vacuum (A M G : Matrix ι ι ℝ) where
  f : Flow A M G
  d : ι → ℝ
  ν : ι → ℝ
  L : Matrix ι ι ℂ
  U : Matrix ι ι ℂ
  u : ι → V ι
  hd : ∀ i, 0 < d i
  hl : Lᴴ * L = 1
  hG : L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L
  hA : L * A.map ofReal = U * L
  hu : Normal.block d ν U
  hi : ∀ i, BD f d ν L U i (u i)

variable (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
theorem prepared (ha : Aᵀ = -A) (hm : Mᵀ = M) (g : G.PosDef) : Nonempty (Vacuum A M G) := by
  obtain ⟨f⟩ := exists_flow A M G
  obtain ⟨L,d,ν,U,hl,hd,hG,hA,hu⟩ := speed_basis ha g
  have hg : Gᵀ = G := by simpa using g.isHermitian.eq
  choose u hi using fun i => (unique f ha hm hg hd hl hG hA hu i).exists
  exact ⟨⟨f,d,ν,L,U,u,hd,hl,hG,hA,hu,hi⟩⟩

namespace Vacuum
variable (v : Vacuum A M G)
include ha hm hg

theorem one (i : ι) : ∃! x, BD v.f v.d v.ν v.L v.U i x :=
  unique v.f ha hm hg v.hd v.hl v.hG v.hA v.hu i

theorem symplectic :
    (∀ i j, W (v.u i) (v.u j) = 0) ∧
    (∀ i j, W (v.u i) (star (v.u j)) = if i=j then I else 0) :=
  canonical v.f ha hm hg v.hd v.hl v.hG v.hA v.hu v.u v.hi

theorem decays (i : ι) :
    Tendsto (fun y => v.f.E ha hm hg (-Real.log y) (v.u i)) atTop (𝓝 0) :=
  decay v.f ha hm hg v.hd v.hl v.hG v.hA v.hu (v.hi i)

def blocks (S : Matrix ι ι ℂ) : Prop :=
  ∀ i j, (v.d j < v.d i → S j i = 0) ∧
    (v.d j = v.d i → S j i = ↑(Real.exp (-Real.pi * v.ν i)) * (v.L.map star * v.Lᴴ) j i ∧
      (S j i ≠ 0 → v.ν j = -v.ν i))

theorem triangular {S : Matrix ι ι ℂ}
    (hs : reflects (fun i => v.f.E ha hm hg 0 (v.u i)) S) : v.blocks S :=
  triangular_axis v.d v.ν v.L S (fun i y => v.f.q (v.u i) (y*I)) v.hd v.hl
    (fun i => on_axis v.f v.hd v.hl v.hG v.hA v.hu (v.hi i)) (q_reflection v.f ha hm hg hs)

theorem reflection :
    ∃ S : Matrix ι ι ℂ, reflects (fun i => v.f.E ha hm hg 0 (v.u i)) S ∧
      S.map star * S = 1 ∧ v.blocks S := by
  obtain ⟨a,b⟩ := v.symplectic ha hm hg
  obtain ⟨S,hs,hi⟩ := reflected_space _ v.u (v.f.E_pair ha hm hg 0) a b
    (cross_zero _ _ (fun y _ i j => v.f.E_star ha hm hg (-Real.log y) (v.u i) (v.u j))
      (v.decays ha hm hg))
  exact ⟨S,hs,hi,v.triangular ha hm hg hs⟩

end Vacuum

theorem selection (ha : Aᵀ = -A) (hm : Mᵀ = M) (g : G.PosDef) :
    ∃ (v : Vacuum A M G) (S : Matrix ι ι ℂ),
      (∀ i, ∃! x, BD v.f v.d v.ν v.L v.U i x) ∧
      (∀ i j, W (v.u i) (v.u j) = 0) ∧
      (∀ i j, W (v.u i) (star (v.u j)) = if i=j then I else 0) ∧
      (∀ s, reflects (fun i => v.f.E ha hm (by simpa using g.isHermitian.eq) s (v.u i)) S) ∧
      S.map star * S = 1 ∧ v.blocks S := by
  obtain ⟨v⟩ := prepared ha hm g
  have hg : Gᵀ = G := by simpa using g.isHermitian.eq
  obtain ⟨a,b⟩ := v.symplectic ha hm hg
  obtain ⟨S,hs,h1,h2⟩ := v.reflection ha hm hg
  exact ⟨v,S,v.one ha hm hg,a,b,propagate v.f ha hm hg hs,h1,h2⟩
end Nilpotent.Channels
