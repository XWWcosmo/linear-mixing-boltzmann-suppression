import Nilpotent.Canonical

/-! Wightman function on a closed subsystem of a BD vacuum.
The full incoming basis may mix the two blocks, even at coincident shifts. -/
noncomputable section
namespace Nilpotent.Check
open Complex General Reflection
open scoped ComplexConjugate
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma represent (v : κ → V κ)
    (h : ∀ i j, W (v i) (v j) = 0)
    (h' : ∀ i j, W (v i) (star (v j)) = if i=j then I else 0)
    (L : V κ →ₗ[ℂ] ℂ) :
    ∃ a : V κ, ∀ x : V κ, (∃ c : κ → ℂ, x = ∑ j, c j • v j) →
      W a x = 0 ∧ W (star a) x = L x := by
  let d : V κ := (fun i => -I * conj (L (v i)),0)
  let a := synth v d
  have h1 (i : κ) : W a (v i) = 0 := by
    rw [W_swap, (coeffs v h h' d i).1]
    simp [d]
  have h2 (i : κ) : W (star a) (v i) = L (v i) := by
    rw [W_swap, ←star_star (v i), W_star, (coeffs v h h' d i).2]
    simp only [d,map_mul,map_neg,conj_I,neg_neg,starRingEnd_self_apply,star_star]
    linear_combination -L (v i) * I_sq
  refine ⟨a,?_⟩
  rintro _ ⟨c,rfl⟩
  change form a _ = 0 ∧ form (star a) _ = _
  have h₁ (i) : form a (v i) = 0 := h1 i
  have h₂ (i) : form (star a) (v i) = L (v i) := h2 i
  simp only [map_sum,map_smul,h₁,h₂,smul_zero,Finset.sum_const_zero,and_self]

private lemma covariance_aux (u : ι → V ι)
    (h : ∀ i j, W (u i) (u j) = 0)
    (h' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (x y : V ι) (a b : ι → ℂ) (ha : ∀ i, W x (u i) = a i)
    (hb : ∀ i, W (star y) (u i) = b i) (hz : ∀ i, W y (u i) = 0) :
    innerRow a b = I * W x y := by
  rw [symplectic_identity u h h' x y,show readout x u = a from funext ha,
    show readout (star y) u = b from funext hb,show readout y u = 0 from funext hz]
  simp [innerRow]

theorem covariance (u : ι → V ι) (v : κ → V κ)
    (h : ∀ i j, W (u i) (u j) = 0)
    (h' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (k : ∀ i j, W (v i) (v j) = 0)
    (k' : ∀ i j, W (v i) (star (v j)) = if i=j then I else 0)
    (P : V ι →ₗ[ℂ] V κ) (Q : V κ →ₗ[ℂ] V ι)
    (hs : ∀ z, star (Q z) = Q (star z))
    (had : ∀ z x, W (Q z) x = W z (P x))
    (hp : ∀ z, P (Q z) = z)
    (hspan : ∀ i, ∃ c : κ → ℂ, P (u i) = ∑ j, c j • v j)
    (L R : V κ →ₗ[ℂ] ℂ) :
    innerRow (fun i => L (P (u i))) (fun i => R (P (u i))) =
    innerRow (fun j => L (v j)) (fun j => R (v j)) := by
  obtain ⟨x,hx⟩ := represent v k k' L
  obtain ⟨y,hy⟩ := represent v k k' R
  have hv (j) : ∃ c : κ → ℂ, v j = ∑ i, c i • v i :=
    ⟨Pi.single j 1,by simp [Pi.single_apply,ite_smul]⟩
  rw [covariance_aux u h h' (Q (star x)) (Q y) _ _
        (fun i => (had _ _).trans (hx _ (hspan i)).2)
        (fun i => by rw [hs,had];exact (hy _ (hspan i)).2)
        (fun i => (had _ _).trans (hy _ (hspan i)).1),had,hp]
  exact (covariance_aux v k k' (star x) y _ _ (fun i => (hx _ (hv i)).2)
    (fun i => (hy _ (hv i)).2) (fun i => (hy _ (hv i)).1)).symm

end Nilpotent.Check
