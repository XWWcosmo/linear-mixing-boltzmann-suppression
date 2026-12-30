import Nilpotent.ColumnLimit
import Nilpotent.Uniform
import Nilpotent.FlowLimit
import Nilpotent.Energy
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M G₀ : Matrix ι ι ℝ} {G : ℕ → Matrix ι ι ℝ}
    {v₀ : Vacuum A M G₀} {v : ∀ n, Vacuum A M (G n)}
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg₀ : G₀ᵀ = G₀) (hg : ∀ n, (G n)ᵀ = G n)

theorem Vacuum.fall (v : Vacuum A M G₀) (i : ι) (a : ℂ) :
    Tendsto (fun y : ℝ => v.f.q (a • v.u i) (y*I)) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ => v.f.r (a • v.u i) (y*I)) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := small v.f v.hd v.hl v.hG v.hA v.hu (v.hi i)
  obtain ⟨q,r⟩ := restore v.hd v.hl (fun y : ℝ => v.f.q (v.u i) (y*I))
    (fun y : ℝ => v.f.r (v.u i) (y*I)) h₁ h₂
  have hr : Tendsto (fun y : ℝ => v.f.r (v.u i) (y*I)) atTop (𝓝 0) := by
    have k := (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul r
    rw [zero_smul] at k
    apply k.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact inv_smul_smul₀ hy.ne' _
  have c := q.const_smul a
  have d := hr.const_smul a
  rw [smul_zero] at c d
  constructor
  · apply c.congr;intro y
    rw [Flow.q,Flow.q,map_smul,Prod.smul_fst,smul_comm]
  · apply d.congr;intro y
    simp only [Flow.r,map_smul,Prod.smul_fst,Prod.smul_snd,smul_sub]
    module

omit [DecidableEq ι] in
theorem energy_limit (f : ∀ n, Flow A M (G n)) (f₀ : Flow A M G₀)
    {x : ℕ → V ι} {x₀ : V ι} (ht : Tendsto G atTop (𝓝 G₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (y : ℝ) :
    Tendsto (fun n => (f n).energy (x n) y) atTop (𝓝 (f₀.energy x₀ y)) := by
  let E := fun z : V ι =>
    (star (exp (-Incoming.τ (y*I)/2) • z.1) ⬝ᵥ
      (I • exp (Incoming.τ (y*I)/2) • ((1/2:ℂ) • z.1 - z.2))).re
  have he : Continuous E := by unfold E dotProduct; fun_prop
  exact (he.tendsto _).comp (flow_limit f f₀ ht hx (Incoming.τ (y*I)))

include ha in
theorem bounded_side (v : ∀ n, Vacuum A M (G n)) (v₀ : Vacuum A M G₀)
    (h₀ : G₀.PosDef) (ht : Tendsto G atTop (𝓝 G₀))
    (i : ι) (a : ℕ → ℂ) (x : V ι)
    (hx : Tendsto (fun n => a n • (v n).u i) atTop (𝓝 x)) :
    ∃ Y : ℝ, 0 < Y ∧ (∀ y ≥ Y, ∀ q, 0 ≤ (star q ⬝ᵥ Flow.axisPotential M G₀ y q).re) ∧
      ∀ y ≥ Y, v₀.f.energy x y ≤ 0 := by
  obtain ⟨Y,hY,hb⟩ := uniform M h₀ ht
  obtain ⟨Z,_,hz⟩ := uniform M h₀ (tendsto_const_nhds (α:=ℕ) (f:=atTop))
  refine ⟨max Y Z,lt_max_of_lt_left hY,fun y hy => hz.exists.choose_spec y (le_of_max_le_right hy),?_⟩
  intro y hy
  apply le_of_tendsto (energy_limit (fun n => (v n).f) v₀.f ht hx y)
  filter_upwards [hb] with n hn
  obtain ⟨q,r⟩ := (v n).fall i (a n)
  exact (v n).f.energy_nonpos ha hY hn q r y (le_of_max_le_left hy)

include ha hm hg₀ in
theorem compact_input (h₀ : G₀.PosDef) (ht : Tendsto G atTop (𝓝 G₀)) : Admissible v₀ v := by
  intro j hj i a x hx k
  have u := ht.comp hj.tendsto_atTop
  obtain ⟨Y,hY,hp,he⟩ := bounded_side ha (G:=G ∘ j) (fun n => v (j n)) v₀ h₀ u i a x hx
  have h := v₀.f.energy_pair ha hm hg₀ hY hp he
    (x':=v₀.u k) (by simpa using (v₀.fall k 1).1) (by simpa using (v₀.fall k 1).2)
  rw [W_swap,h,neg_zero]
end Nilpotent.Channels
