import Nilpotent.Reflection
noncomputable section
namespace Nilpotent.General
open Complex Matrix Reflection
open scoped ComplexConjugate

abbrev V (ι : Type*) := (ι → ℂ) × (ι → ℂ)
variable {ι : Type*} [Fintype ι]

def W (x y : V ι) : ℂ := x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1

def proj (F : V ι) (u : ι → V ι) (ε : ℝ) (i : ι) : ℂ := W F (u i) / (-I*ε)
def dual (F : V ι) (u : ι → V ι) (ε : ℝ) (i : ι) : ℂ := W (star F) (u i) / (I*ε)
def readout (P : V ι) (u : ι → V ι) (i : ι) : ℂ := W P (u i)

theorem W_swap (x y : V ι) : W x y = -W y x := by
  rw [W, W, dotProduct_comm x.1, dotProduct_comm x.2, neg_sub]

theorem W_star (x y : V ι) : W (star x) (star y) = conj (W x y) := by
  simp [W, dotProduct]

def form (x : V ι) : V ι →ₗ[ℂ] ℂ where
  toFun y := W x y
  map_add' := by
    intro y z
    simp only [W, Prod.fst_add, Prod.snd_add, dotProduct_add]
    ring
  map_smul' := by
    intro a y
    simp [W, dotProduct_smul, mul_sub]

def synth (u : ι → V ι) : V ι →ₗ[ℂ] V ι where
  toFun c := ∑ i, c.1 i • u i + ∑ i, c.2 i • star (u i)
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro a x
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_add, Finset.smul_sum]

theorem W_synth (u : ι → V ι) (x c : V ι) :
    W x (synth u c) =
      (∑ i, c.1 i * W x (u i)) + ∑ i, c.2 i * W x (star (u i)) := by
  change form x ((∑ i, c.1 i • u i) + ∑ i, c.2 i • star (u i)) = _
  rw [map_add, map_sum, map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

variable [DecidableEq ι] (u : ι → V ι)
    (hx : ∀ i j, W (u i) (u j) = 0)
    (hy : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)

include hx hy

theorem coeffs (c : V ι) (i : ι) :
    W (u i) (synth u c) = c.2 i * I ∧ W (star (u i)) (synth u c) = c.1 i * -I := by
  have hz (i j : ι) : W (star (u i)) (u j) = if j=i then -I else 0 := by
    rw [W_swap,hy]
    split <;> simp
  simp [W_synth,W_star,hx,hy,hz,mul_ite]

theorem complete : Function.Surjective (synth u) := by
  rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have a (i : ι) := coeffs u hx hy c i
  simp [hc,show ∀ x : V ι, W x 0 = 0 by simp [W], I_ne_zero] at a
  exact Prod.ext (funext fun i => (a i).2) (funext fun i => (a i).1)

theorem lagrangian (v : V ι) (hv : ∀ i, W (u i) v = 0) :
    ∃ c : ι → ℂ, v = ∑ i, c i • u i := by
  obtain ⟨c,rfl⟩ := complete u hx hy v
  have hz (i : ι) : c.2 i = 0 :=
    (mul_eq_zero.mp ((coeffs u hx hy c i).1.symm.trans (hv i))).resolve_right I_ne_zero
  exact ⟨c.1,by simp [synth,hz]⟩

/-- Completeness gives the symplectic pairing in terms of one half of the columns. -/
theorem symplectic_identity (x y : V ι) :
    I*W x y = innerRow (readout x u) (readout (star y) u) -
      innerRow (readout y u) (readout (star x) u) := by
  have h (a : V ι) (i : ι) : conj (W (star a) (u i)) = W a (star (u i)) := by
    rw [← W_star,star_star]
  rw [innerRow_sum,innerRow_sum,← Finset.sum_sub_distrib]
  simp only [readout,h]
  obtain ⟨c,rfl⟩ := complete u hx hy y
  rw [W_synth, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [W_swap (synth u c) (star (u i)), W_swap (synth u c) (u i),
    (coeffs u hx hy c i).1,(coeffs u hx hy c i).2]
  ring

theorem canonical (P F : V ι) (ε : ℝ)
    (hp : star P=P) (hf : W P F=0) (he : ε = 1 ∨ ε = -1) (hn : W F (star F) = -I*ε) :
    mass (proj F u ε) - mass (dual F u ε) = ε ∧
    innerRow (readout P u) (proj F u ε) = star (innerRow (readout P u) (dual F u ε)) := by
  have a := symplectic_identity u hx hy F (star F)
  rw [hn,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul,star_star,innerRow_self,innerRow_self,
    ← ofReal_sub] at a
  have b := symplectic_identity u hx hy P F
  rw [hp,hf,mul_zero] at b
  have d := sub_eq_zero.mp b.symm
  constructor
  · have hε : |ε| = 1 := by rcases he with rfl|rfl <;> simp
    have e := ofReal_injective a.symm
    simpa [mass, proj, dual, readout, norm_div, norm_mul, hε] using e
  · simp only [innerRow_sum, readout] at d
    replace d := congrArg (fun z : ℂ => conj z) d
    simp only [innerRow_sum, readout, proj, dual, Complex.star_def, map_sum, map_mul, map_div₀,
      map_neg, conj_I, conj_ofReal, starRingEnd_self_apply, neg_neg] at d ⊢
    simp only [← mul_div_assoc, ← Finset.sum_div]
    simpa only [mul_comm] using congrArg (fun z => z / (I*ε)) d.symm

end Nilpotent.General
