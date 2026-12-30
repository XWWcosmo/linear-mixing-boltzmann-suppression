import Nilpotent.SecondOrder
import Nilpotent.Multifield

/-! # The wave expansion and conversion coefficient in (2.14) and (2.15)
All velocities and frequencies here are in H=1 units. The canonical
amplitude 1/√(2c) is included in the incident wave, so that the
coefficient of 1/t in the bracket has unit input polarization.
-/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M G : Matrix ι ι ℝ} {d ν : ι → ℝ} {L U : Matrix ι ι ℂ}

def pol (d ν : ι → ℝ) (U N : Matrix ι ι ℂ) (i j : ι) :=
  Normal.correction (signed d) (ν ∘ idx) (B d U) (C d N) (.inl i) (.inl j) 1 +
  Normal.correction (signed d) (ν ∘ idx) (B d U) (C d N) (.inr i) (.inl j) 1

theorem conversion (hd : ∀ i, 0 < d i) (ν : ι → ℝ) (U N : Matrix ι ι ℂ)
    {i j : ι} (h : d i ≠ d j) :
    pol d ν U N i j = 2*I*d j/((d i:ℂ)^2-(d j:ℂ)^2) * U i j := by
  have hn : -d i ≠ d j := by linarith [hd i,hd j]
  have ha : (d i:ℂ) ≠ 0 := ofReal_ne_zero.mpr (hd i).ne'
  have hb : (d i:ℂ) - d j ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne h)
  have hc : (d i:ℂ) + d j ≠ 0 := by
    rw [← ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos (hd i) (hd j)).ne'
  simp only [pol,Normal.correction,Normal.first,Normal.K,Matrix.of_apply,signed,
    Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,h,hn,ite_false,zero_sub,mul_one,B,idx,
    id_eq,ofReal_neg]
  rw [sq_sub_sq,← mul_sub,show I*(-(d i:ℂ))-I*d j = -I*((d i:ℂ)+d j) by ring]
  field_simp [I_ne_zero]
  ring_nf
  simp [I_sq]

private theorem scale_correction (d ν : ι → ℝ) (U N : Matrix ι ι ℂ) (i j : ι) (a : ℂ) :
    Normal.correction d ν U N i j a = a * Normal.correction d ν U N i j 1 := by
  unfold Normal.correction Normal.first
  split <;> ring

theorem corrected_column (f : Flow A M G) (hd : ∀ i, 0 < d i)
    (hl : Lᴴ * L = 1)
    (hG : L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L)
    (hA : L * A.map ofReal = U * L) (hu : Normal.block d ν U)
    {x : V ι} {j : ι} (hx : BD f d ν L U j x) (i : ι) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t : ℝ in atTop,
      ‖(L *ᵥ f.q x t) i - incident d ν j t *
        ((if i=j then 1 else 0) + pol d ν U (potential M L) i j/t)‖ ≤ m/t^2 := by
  unfold BD input at hx
  have h (k : ι ⊕ ι) := Normal.expansion (same_block hd hu) (system f hd hl hG hA x)
    hx k
  obtain ⟨a,ha,ea⟩ := h (.inl i)
  obtain ⟨b,hb,eb⟩ := h (.inr i)
  refine ⟨a+b,by positivity,?_⟩
  filter_upwards [ea,eb,eventually_gt_atTop 0] with t h₁ h₂ ht
  rw [add_div]
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  have eq : X f d L t x (.inl i) + X f d L t x (.inr i) = (L *ᵥ f.q x t) i :=
    Plane.split_q d (L *ᵥ f.q x t) (L *ᵥ f.r x t) i
  rw [sub_add_sub_comm,eq]
  unfold pol incident
  simp only [Pi.single_apply,Sum.inl.injEq,reduceCtorEq,ite_false,
    Normal.wave,Incoming.τpos ht,Function.comp_apply,
    show signed d (Sum.inl j) = d j by rfl, show idx (Sum.inl j) = j by rfl]
  rw [scale_correction _ _ _ _ _ _ (1/↑(Real.sqrt (2*d j))),
    scale_correction _ _ _ _ (Sum.inr i) _ (1/↑(Real.sqrt (2*d j)))]
  split <;> ring

theorem Vacuum.wave_expansion (v : Vacuum A M G) (i j : ι) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t : ℝ in atTop,
      ‖(v.L *ᵥ v.f.q (v.u j) t) i - incident v.d v.ν j t *
        ((if i=j then 1 else 0) + pol v.d v.ν v.U (potential M v.L) i j/t)‖ ≤ m/t^2 :=
  corrected_column v.f v.hd v.hl v.hG v.hA v.hu (v.hi j) i

/-- (2.15) in the basis which diagonalizes the speed blocks. -/
theorem Vacuum.off_block (v : Vacuum A M G) {i j : ι} (h : v.d i ≠ v.d j) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t : ℝ in atTop,
      ‖(v.L *ᵥ v.f.q (v.u j) t) i - incident v.d v.ν j t *
        (2*I*v.d j/((v.d i:ℂ)^2-(v.d j:ℂ)^2) * v.U i j/t)‖ ≤ m/t^2 := by
  simpa only [ite_eq_right (ne_of_apply_ne v.d h),zero_add,conversion v.hd _ _ _ h]
    using v.wave_expansion i j

end Nilpotent.Channels
