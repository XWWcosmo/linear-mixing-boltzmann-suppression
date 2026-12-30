import Nilpotent.Gap

/-! # Isolated heavy projections are the coefficients of the Frobenius expansion -/
noncomputable section
namespace Nilpotent.General
open Complex Matrix Filter Nilpotent.General.Even Reflection Topology
open scoped ComplexConjugate Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A M G : Matrix ι ι ℝ}
    {r : ℂ} {μ ε : ℝ} {v w : ℕ → V ι}

theorem star_rec (hv : Rec 1 r (mainOp A M) (smallOp G) v) :
    Rec 1 (conj r) (mainOp A M) (smallOp G) (star v) := by
  constructor
  · simpa only [star_smul,star_def,real_main,Pi.star_apply] using congrArg star hv.1
  intro n
  have e : star (freq 1 r (n+1)) = freq 1 (conj r) (n+1) := by simp [freq]
  simpa only [star_smul,e,star_add,real_main,real_small,Pi.star_apply] using congrArg star (hv.2 n)

omit [Fintype ι] in theorem star_origin (r : ℂ) (v : ℕ → V ι) :
    cseries (conj r) (star v) 0 = star (cseries r v 0) := by
  simp [cseries,tsum_star,cterm]

theorem unique_rec (hv : Rec 1 r (mainOp A M) (smallOp G) v)
    (hw : Rec 1 r (mainOp A M) (smallOp G) w) (h0 : v 0 = w 0)
    (hn : ∀ n, ∀ y, freq 1 r (n+1) • y = mainOp A M y → y = 0) : v = w := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply sub_eq_zero.mp
    apply hn n
    rw [smul_sub,map_sub,hv.2,hw.2,ih,add_sub_add_right_eq_sub]

variable (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A M (b j))
    (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)

include he h in
theorem simple_mode (hs : ∀ k l, s k = r → s l = r → k=l)
    (hv : Rec 1 r (mainOp A M) (smallOp G) v) (hn : v 0 ≠ 0)
    (hw : Rec 1 r (mainOp A M) (smallOp G) w) :
    ∃ a : ℂ, cseries r w 0 = a • cseries r v 0 := by
  obtain ⟨k,hk⟩ := eig_index b he hn hv.1
  have ev := eigen_single b he hv.1 k (fun i hi => hs i k hi hk)
  have ew := eigen_single b he hw.1 k (fun i hi => hs i k hi hk)
  have h0 : b.repr (v 0) k ≠ 0 := by
    intro e;rw [e,zero_smul] at ev;exact hn ev
  let a := b.repr (w 0) k / b.repr (v 0) k
  have e : w 0 = a • v 0 := by rw [ev,← mul_smul,show a * _ = _ from div_mul_cancel₀ _ h0,← ew]
  have u := unique_rec hw (rescale_rec hv a) e (hk ▸ gap b he h k)
  exact ⟨a,u.symm ▸ rescale_mode hv a 0⟩

def remove (F : V ι) (ε : ℝ) : V ι →ₗ[ℂ] V ι where
  toFun x := x - (W (star F) x / (I*ε)) • F - (W F x / (-I*ε)) • star F
  map_add' := by
    intro x y
    have a (z : V ι) : W z (x+y) = W z x + W z y := map_add (form z) x y
    rw [a,a,add_div,add_div,add_smul,add_smul]
    abel
  map_smul' := by
    intro c x
    have a (z : V ι) : W z (c • x) = c * W z x := map_smul (form z) c x
    simp only [a,RingHom.id_apply,smul_sub,← mul_smul,mul_div_assoc]

theorem remove_pair {F : V ι} (hw : W F (star F) = -I*ε) (hε : ε = 1 ∨ ε = -1) :
    remove F ε F = 0 ∧ remove F ε (star F) = 0 := by
  have hn : (ε:ℂ) ≠ 0 := by rcases hε with e|e <;> simp [e]
  have e (x : V ι) : W x x = 0 := by rw [W,dotProduct_comm,sub_self]
  have h : W (star F) F = I*ε := by rw [W_swap,hw]; ring
  simp [remove,hw,h,e,hn]

namespace Flow
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    (j : κ) (hj : s j = I*μ)
    (hs : ∀ k l, s k = -I*μ → s l = -I*μ → k=l)
    (hv : Rec 1 (I*μ) (mainOp A M) (smallOp G) v)
    (hn : W (v 0) (star (v 0)) = -I*ε) (hε : ε=1 ∨ ε= -1)

include f ha hm hg he h hj hs hv hn hε
theorem remove_mode (l : κ) (hw : Rec 1 (s l) (mainOp A M) (smallOp G) w) :
    remove (cseries (I*μ) v 0) ε (cseries (s l) w 0) =
      if s l = I*μ ∨ s l = -I*μ then 0 else cseries (s l) w 0 := by
  have hu := remove_pair ((f.normalization ha hm hg hv).trans hn) hε
  have hu' : v 0 ≠ 0 := by
    intro hz
    rw [hz] at hn
    rcases hε with e|e <;> simp [W,e,eq_comm] at hn
  have h0 : (star v) 0 ≠ 0 := by simpa using hu'
  have hc : conj (I*μ) = -I*μ := by simp
  have hs' : ∀ k l, s k = conj (I*μ) → s l = conj (I*μ) → k=l := by rwa [hc]
  have e := star_rec hv
  by_cases hp : s l = I*μ ∨ s l = -I*μ
  · rw [ite_eq_left hp]
    rcases hp with hp|hp
    · rw [hp] at hw ⊢
      obtain ⟨a,ha⟩ := simple_mode b he h hs' e h0 (star_rec hw)
      rw [star_origin,star_origin] at ha
      have hd := congrArg star ha
      rw [star_star,star_smul,star_star] at hd
      rw [hd,map_smul,hu.1,smul_zero]
    · rw [hp,← hc] at hw ⊢
      obtain ⟨a,ha⟩ := simple_mode b he h hs' e h0 hw
      rw [ha,star_origin,map_smul,hu.2,smul_zero]
  rw [ite_eq_right hp]
  obtain ⟨k,hk,_⟩ := opposite ha hm b he j
  rw [hj,← neg_mul] at hk
  have a := f.orthogonal ha hm hg hv hw (fun n => by
    have e := monodromy_gap h (j:=l) (k:=k) (fun u => hp (.inr (u.trans hk))) n
    rwa [hk,neg_mul,sub_neg_eq_add,add_comm] at e)
  have d := f.orthogonal ha hm hg e hw (fun n => by
    have e' := monodromy_gap h (j:=l) (k:=j) (fun u => hp (.inl (u.trans hj))) n
    rwa [hj,sub_eq_add_neg,← neg_mul,add_comm,← hc] at e')
  rw [star_origin] at d
  simp [remove,a,d]

variable [Nonempty κ]

theorem expansion (x : V ι) :
    let F := cseries (I*μ) v 0
    ∃ (w : κ → ℕ → V ι) (c : κ → ℂ),
      (∀ l, w l 0 = b l ∧ Rec 1 (s l) (mainOp A M) (smallOp G) (w l)) ∧
      (∀ l, s l = I*μ ∨ s l = -I*μ → c l = 0) ∧
      ∀ t : ℂ, f.Y t x = (W (star F) x / (I*ε)) • f.Y t F +
        (W F x / (-I*ε)) • f.Y t (star F) + ∑ l, c l • cseries (s l) (w l) t := by
  classical
  let F := cseries (I*μ) v 0
  choose w h0 hw using fun l => rec_exists (he l) (gap b he h l) (smallOp G)
  obtain ⟨d,hd⟩ := f.mode_span ha hm hg b h0 hw x
  let c (l : κ) := if s l = I*μ ∨ s l = -I*μ then 0 else d l
  have heq : remove F ε x = ∑ l, c l • cseries (s l) (w l) 0 := by
    rw [← hd,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul,show F = _ from rfl,remove_mode b he h f ha hm hg j hj hs hv hn hε l (hw l)]
    simp only [c]
    split <;> simp
  refine ⟨w,c,fun l => ⟨h0 l,hw l⟩,fun l e => ite_eq_left e,?_⟩
  intro t
  have h' := congrArg (f.Y t) heq
  simp only [remove,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_smul,map_sum,F] at h'
  simp_rw [f.mode ha hm hg (hw _)] at h'
  rw [← h']
  abel

end Flow

def mix (n : ι → ℂ) (u : ι → V ι) : V ι := ∑ i, n i • star (u i)

theorem mixed_rows (F : V ι) (ε : ℝ) (n : ι → ℂ) (u : ι → V ι) :
    W (star F) (mix n u) / (I*ε) = innerRow n (proj F u ε) ∧
    W F (mix n u) / (-I*ε) = innerRow n (dual F u ε) := by
  have h (v : V ι) : W v (mix n u) = ∑ i, n i * W v (star (u i)) := by
    change form v (∑ i, n i • star (u i)) = _
    rw [map_sum]
    simp only [map_smul,smul_eq_mul];rfl
  have e (i : ι) : W F (star (u i)) = conj (W (star F) (u i)) := by rw [← W_star,star_star]
  simp only [h,Finset.sum_div,innerRow_sum,proj,dual,W_star,e,map_div₀,map_mul,map_neg,conj_I,
    neg_neg,conj_ofReal,mul_div_assoc]
  constructor <;> trivial

namespace Flow
theorem projections [Nonempty κ] (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ} (he : ∀ j, s j • b j = mainOp A M (b j))
    (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)
    (j : κ) (hj : s j = I*μ) (hs : ∀ k l, s k = -I*μ → s l = -I*μ → k=l)
    (hv : Rec 1 (I*μ) (mainOp A M) (smallOp G) v)
    (hn : W (v 0) (star (v 0)) = -I*ε) (hε : ε=1 ∨ ε= -1)
    (n : ι → ℂ) (u : ι → V ι) :
    let F := cseries (I*μ) v 0
    let K := mix n u
    (∀ t : ℂ, W (f.Y t (star F)) (f.Y t K)/(I*ε) = innerRow n (proj F u ε) ∧
      W (f.Y t F) (f.Y t K)/(-I*ε) = innerRow n (dual F u ε)) ∧
    ∃ (w : κ → ℕ → V ι) (c : κ → ℂ),
      (∀ l, w l 0 = b l ∧ Rec 1 (s l) (mainOp A M) (smallOp G) (w l)) ∧
      (∀ l, s l = I*μ ∨ s l = -I*μ → c l = 0) ∧
      ∀ t : ℂ, f.Y t K = innerRow n (proj F u ε) • f.Y t F +
        innerRow n (dual F u ε) • f.Y t (star F) + ∑ l, c l • cseries (s l) (w l) t := by
  let F := cseries (I*μ) v 0
  have m := mixed_rows F ε n u
  constructor
  · intro t
    rw [f.preserve ha hm hg,f.preserve ha hm hg]
    exact m
  obtain ⟨w,c,e,z,g⟩ := expansion b he h f ha hm hg j hj hs hv hn hε (mix n u)
  refine ⟨w,c,e,z,fun t => ?_⟩
  rw [← m.1,← m.2]
  exact g t
end Flow
end Nilpotent.General
