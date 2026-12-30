import Nilpotent.Monodromy

/-! # Constructing and normalizing the decaying partner of the clock -/
noncomputable section
namespace Nilpotent.General
open Complex Matrix Filter Nilpotent.General.Even Reflection Topology
open scoped ComplexConjugate Real
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}

theorem real_main (x : V ι) : star (mainOp A M x) = mainOp A M (star x) := by
  ext i <;> simp [mainOp,mulVec,dotProduct]

theorem real_small (x : V ι) : star (smallOp G x) = smallOp G (star x) := by
  ext i <;> simp [smallOp,mulVec,dotProduct]

theorem real_partner {p : ℕ → V ι} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    (hr : star (p 0) = p 0)
    (nr : ∀ n : ℕ, ∀ w : V ι, freq 1 (-3/2) (n+1) • w = mainOp A M w → w = 0) :
    star (cseries (-3/2) p 0) = cseries (-3/2) p 0 := by
  have h (n : ℕ) : star (p n) = p n := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      have hs := congrArg star (hp.2 n)
      have e : star (freq 1 (-3/2) (n+1)) = freq 1 (-3/2) (n+1) := by
        simp [freq]
      rw [star_smul,e,star_add,real_main,real_small,ih] at hs
      apply sub_eq_zero.mp
      apply nr n
      rw [smul_sub,map_sub,hs,hp.2,add_sub_add_right_eq_sub]
  rw [cseries,tsum_star]
  exact tsum_congr fun n => by simp [cterm,h]

theorem rescale_rec {p : ℕ → V ι} {r : ℂ} (hp : Rec 1 r (mainOp A M) (smallOp G) p)
    (a : ℂ) : Rec 1 r (mainOp A M) (smallOp G) (fun n => a • p n) := by
  constructor
  · rw [smul_comm r,hp.1,map_smul]
  · intro n
    rw [smul_comm (freq ..), hp.2,smul_add,map_smul,map_smul]

theorem rescale_mode {p : ℕ → V ι} {r : ℂ} (hp : Rec 1 r (mainOp A M) (smallOp G) p)
    (a t : ℂ) : cseries r (fun n => a • p n) t = a • cseries r p t := by
  rw [cseries,cseries,← (cterm_summable hp t).tsum_const_smul]
  exact tsum_congr fun n => smul_comm _ a (p n)

namespace Flow
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)

include f ha hm hg in
theorem mode_ne {p : ℕ → V ι} {r : ℂ} (hp : Rec 1 r (mainOp A M) (smallOp G) p)
    (hn : p 0 ≠ 0) : cseries r p 0 ≠ 0 := by
  intro h
  have hz (t : ℝ) : series 1 0 p t = 0 := by
    have e := f.mode ha hm hg hp t
    rw [h,map_zero,cseries_real,factor one_pos hp] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (exp_ne_zero _)
  apply hn
  exact tendsto_nhds_unique (leading one_pos hp)
    (tendsto_const_nhds.congr fun t => (hz t).symm)
end Flow

variable [DecidableEq ι]
theorem readout_pos {P : V ι} (hP : P ≠ 0) (hr : star P = P)
    (u : ι → V ι) (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0) :
    0 < mass (readout P u) := by
  have h : ∃ i, W P (u i) ≠ 0 := by
    by_contra! e
    apply hP
    apply W_nondegenerate
    intro y
    obtain ⟨c,rfl⟩ := complete u hu hu' y
    have g (i : ι) : W P (star (u i)) = 0 := by
      simpa [hr,e] using W_star P (u i)
    simp [W_synth,e,g]
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

omit [DecidableEq ι] in theorem rescale_readout (P : V ι) (u : ι → V ι) (b : ℂ) :
    readout (b • P) u = b • readout P u := by
  funext i
  simpa only [readout,one_smul,mul_one,Pi.smul_apply,smul_eq_mul] using W_smul P (u i) b 1

namespace Flow
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)

include f ha hm hg in
theorem partner (p₀ : V ι) (hn : p₀ ≠ 0) (hr : star p₀ = p₀)
    (he : (-3/2:ℂ) • p₀ = mainOp A M p₀)
    (nr : ∀ n : ℕ, ∀ w : V ι, freq 1 (-3/2) (n+1) • w = mainOp A M w → w = 0)
    (u : ι → V ι) (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0) :
    ∃ (p : ℕ → V ι) (b : ℝ), 0 < b ∧ p 0 = (b:ℂ) • p₀ ∧
      Rec 1 (-3/2) (mainOp A M) (smallOp G) p ∧
      star (cseries (-3/2) p 0) = cseries (-3/2) p 0 ∧
      mass (readout (cseries (-3/2) p 0) u) = 1 := by
  obtain ⟨p,h0,hp⟩ := rec_exists he nr (smallOp G)
  let P := cseries (-3/2) p 0
  have hP : P ≠ 0 := f.mode_ne ha hm hg hp (by rwa [h0])
  have hs : star P = P := real_partner hp (by rwa [h0]) nr
  have h := readout_pos hP hs u hu hu'
  let b := (√(mass (readout P u)))⁻¹
  have hb : 0 < b := by unfold b; positivity
  refine ⟨_,b,hb,?_,rescale_rec hp (b:ℂ),?_,?_⟩
  · exact congrArg ((b:ℂ) • ·) h0
  · rw [rescale_mode hp,star_smul,star_def,conj_ofReal]
    exact congrArg ((b:ℂ) • ·) hs
  rw [rescale_mode hp,rescale_readout,mass_smul,norm_real,Real.norm_eq_abs,abs_of_pos hb]
  change b^2 * mass (readout P u) = 1
  rw [show b = (√(mass (readout P u)))⁻¹ from rfl,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

end Flow
end Nilpotent.General
