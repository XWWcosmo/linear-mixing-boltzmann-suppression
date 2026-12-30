import Nilpotent.Endpoint

/-!
# The spatial current in §4.1

We work in real space with the three spatial derivatives in Cartesian
coordinates. The density is `bulk` plus one `spatial` per spatial direction.
The Euler principle is expressed using derivatives of those densities.
-/
noncomputable section
namespace Nilpotent.Action
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix ι ι ℝ
local notation "Vec" => ι → ℝ
abbrev Space := Fin 3 → ℝ
def axis (y : Space) (i : Fin 3) (z : ℝ) := y + z • Pi.single i 1
def grad (x : Space → Vec) (i : Fin 3) (y : Space) :=
  deriv (fun z => x (axis y i z)) 0

def spatial (a : ℝ) (N : Mat) (g : Vec) := -a / 2 * (g ⬝ᵥ N *ᵥ g)

theorem spatial_variation (a : ℝ) (N : Mat) (hN : Nᵀ = N) (g l : Vec) :
    HasDerivAt (fun z : ℝ => spatial a N (g + z • l)) ((-a) • (N *ᵥ g) ⬝ᵥ l) 0 := by
  have hx : HasDerivAt (fun z : ℝ => g + z • l) l 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const l).const_add g)
  have hn : MD (fun _ => N) 0 0 := fun i j => hasDerivAt_const 0 _
  apply ((dDot hx (dMV hn hx)).const_mul (-a/2)).congr_deriv
  simp only [zero_smul, add_zero, zero_mulVec, zero_add, smul_dotProduct, smul_eq_mul,
    flip N, hN, dotProduct_comm l (N *ᵥ g)]
  ring

variable {u a : ℝ → ℝ} {G M N B dB : ℝ → Matrix ι ι ℝ} {t : ℝ}
    {x v : ℝ → Space → ι → ℝ} {e w : ℝ → ι → ℝ} {y : Space}

def spatialMomentum (a : ℝ) (N : Mat) (x : Space → Vec) (i : Fin 3) (y : Space) :=
  (-a) • (N *ᵥ grad x i y)

/-- Local Euler–Lagrange principle for the real-space Lagrangian. -/
def fieldEL (u a : ℝ → ℝ) (G M N : ℝ → Mat) (x v : ℝ → Space → Vec) (t : ℝ) (y : Space) :=
  HasDerivAt (fun s => x s y) (v t y) t ∧
  (∀ i r, DifferentiableAt ℝ (fun z => x t (axis (axis y i r) i z)) 0) ∧ ∀ l : Vec,
  HasDerivAt (fun s => deriv (fun z : ℝ => bulk (u s) (G s) (M s) (x s y) (v s y + z • l)) 0)
    (deriv (fun z : ℝ => bulk (u t) (G t) (M t) (x t y + z • l) (v t y)) 0 -
      ∑ i : Fin 3, deriv (fun r => deriv (fun z : ℝ =>
        spatial (a t) (N t) (grad (x t) i (axis y i r) + z • l)) 0) 0) t

def j0 (u : ℝ → ℝ) (G : ℝ → Mat) (x v : ℝ → Space → Vec) (e w : ℝ → Vec)
    (t : ℝ) (y : Space) :=
  mom (u t) (G t) (x t y) (v t y) ⬝ᵥ e t - momentum u G e w t ⬝ᵥ x t y

def ji (a : ℝ → ℝ) (N : ℝ → Mat) (x : ℝ → Space → Vec) (e : ℝ → Vec)
    (t : ℝ) (i : Fin 3) (y : Space) :=
  -a t * (e t ⬝ᵥ N t *ᵥ grad (x t) i y)

/-- Mixed time-space fields need just the spatial regularity to differentiate
the three spatial momenta. -/
theorem fieldMotion (hM : ∀ s, (M s)ᵀ = M s) (hN : (N t)ᵀ = N t)
    (h : fieldEL u a G M N x v t y) {D : Fin 3 → Vec}
    (hd : ∀ i, HasDerivAt (fun r => spatialMomentum (a t) (N t) (x t) i (axis y i r)) (D i) 0) :
    let p := fun s => mom (u s) (G s) (x s y) (v s y)
    HasDerivAt p ((G t)ᵀ *ᵥ p t - u t • (M t *ᵥ x t y) - ∑ i, D i) t := by
  intro p
  classical
  rw [hasDerivAt_pi]
  intro j
  let l : Vec := Pi.single j 1
  have h1 (s : ℝ) : deriv (fun z : ℝ => bulk (u s) (G s) (M s) (x s y) (v s y + z • l)) 0 =
      p s j := by
    simpa [l, p] using (variation (u s) (G s) (M s) (hM s) (x s y) (v s y) 0 l).deriv
  have h2 : deriv (fun z : ℝ => bulk (u t) (G t) (M t) (x t y + z • l) (v t y)) 0 =
      ((G t)ᵀ *ᵥ p t - u t • (M t *ᵥ x t y)) j := by
    simpa [l, p] using (variation (u t) (G t) (M t) (hM t) (x t y) (v t y) l 0).deriv
  have h3 (i : Fin 3) (r : ℝ) :
      deriv (fun z : ℝ => spatial (a t) (N t) (grad (x t) i (axis y i r) + z • l)) 0 =
      spatialMomentum (a t) (N t) (x t) i (axis y i r) j := by
    rw [(spatial_variation _ _ hN _ _).deriv]
    simp [l,spatialMomentum]
  have h4 (i : Fin 3) := (hasDerivAt_pi.mp (hd i) j).deriv
  simpa only [h1,h2,h3,h4,Pi.sub_apply,Finset.sum_apply] using h.2.2 l

/-- (4.2), pointwise continuity equation including the spatial divergence.
The on-shell shift profile can move in the orthonormal frame. -/
theorem continuity (hM : ∀ s, (M s)ᵀ = M s) (hN : (N t)ᵀ = N t)
    (h : fieldEL u a G M N x v t y) (he : EL u G M e w t)
    (hd : ∀ i, DifferentiableAt ℝ (fun r => grad (x t) i (axis y i r)) 0) :
    HasDerivAt (fun s => j0 u G x v e w s y)
      (-(∑ i, deriv (fun r => ji a N x e t i (axis y i r)) 0)) t := by
  let D := fun i => (-a t) • (N t *ᵥ deriv (fun r => grad (x t) i (axis y i r)) 0)
  have hf (i : Fin 3) :
      HasDerivAt (fun r => spatialMomentum (a t) (N t) (x t) i (axis y i r)) (D i) 0 := by
    have h₁ : MD (fun _ => N t) 0 0 := fun _ _ => hasDerivAt_const _ _
    simpa only [zero_mulVec,zero_add] using! (dMV h₁ (hd i).hasDerivAt).const_smul (-a t)
  have hji (i : Fin 3) : deriv (fun r => ji a N x e t i (axis y i r)) 0 = D i ⬝ᵥ e t := by
    have ht := dDot (hf i) (hasDerivAt_const (0:ℝ) (e t))
    simpa only [ji, spatialMomentum, dotProduct_smul, smul_dotProduct, dotProduct_zero, add_zero, smul_eq_mul,
      dotProduct_comm _ (e t), dotProduct_comm (D i) (e t)] using ht.deriv
  simp_rw [hji]
  rw [← sum_dotProduct]
  apply ((dDot (fieldMotion hM hN h hf) he.1).sub (dDot (motion hM he) h.1)).congr_deriv
  rw [sub_dotProduct, sub_dotProduct, sub_dotProduct, flip, flip (G t)ᵀ, transpose_transpose,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, flip (M t), hM,
    dotProduct_comm (M t *ᵥ e t)]
  simp only [momentum, mom, smul_dotProduct, smul_eq_mul, add_dotProduct,
    dotProduct_comm (w t) (v t y), dotProduct_comm (G t *ᵥ e t) (G t *ᵥ x t y),
    dotProduct_comm (G t *ᵥ e t) (v t y), dotProduct_comm (G t *ᵥ x t y) (w t)]
  ring

omit [Fintype ι] in
theorem dA {D : Mat} (hb : MD B D t) : MD (fun s => A (B s)) (A D) t :=
  fun i j => ((hb i j).sub (hb j i)).const_mul (1/2 : ℝ)

/-- (4.3) when the original coupling varies with time. -/
theorem protection_time {D : Mat} {l : Vec} {m : Mat} (H : ℝ)
    (hb : MD B D t) (hl : ∀ s, B s *ᵥ l = 0) (hm : m *ᵥ l = 0) :
    (mBulk m (B t) D H + A D + (3*H) • A (B t)) *ᵥ l = 0 := by
  have h₁ := dMV hb (hasDerivAt_const t l)
  simp only [hl,mulVec_zero,add_zero] at h₁
  have h₂ := h₁.unique (hasDerivAt_const t _)
  rw [show mBulk m (B t) D H + A D + (3*H) • A (B t) = m + D + (3*H) • B t by
    have he := decomposition D
    have hf := decomposition (B t)
    unfold mBulk
    rw [show m + S D + (3 * H) • S (B t) + A D + (3 * H) • A (B t) =
      m + (S D + A D) + (3 * H) • (S (B t) + A (B t)) by module, he,hf]]
  simp [add_mulVec,hm,h₂,smul_mulVec,hl]

variable {m : ℝ → Matrix ι ι ℝ} {l : ι → ℝ} {H : ℝ → ℝ}

/-- Constant displacement solves the homogeneous Euler equations, even for
time-varying mixing, mass and scale factor. -/
theorem clock_time (hu : HasDerivAt u (3*H t*u t) t)
    (hb : MD B (dB t) t) (hl : ∀ s, B s *ᵥ l = 0) (hm : m t *ᵥ l = 0)
    (hs : ∀ s, (m s)ᵀ = m s) :
    EL u (fun s => A (B s)) (fun s => completed (m s) (B s) (dB s) (H s))
      (fun _ => l) (fun _ => 0) t := by
  refine ⟨hasDerivAt_const t _, ?_⟩
  intro r
  have he (s : ℝ) := completed_symmetric (hs s) (B s) (dB s) (H s)
  have h1 (s : ℝ) : deriv (fun z : ℝ => bulk (u s) (A (B s))
      (completed (m s) (B s) (dB s) (H s)) l (0 + z • r)) 0 =
      u s * ((A (B s) *ᵥ l) ⬝ᵥ r) := by
    simpa [mom] using (variation (u s) (A (B s)) _ (he s) l 0 0 r).deriv
  simp_rw [h1]
  apply (hu.fun_mul (dDot (dMV (dA hb) (hasDerivAt_const t l))
    (hasDerivAt_const t r))).congr_deriv
  have h2 := (variation (u t) (A (B t)) _ (he t) l 0 r 0).deriv
  simp only [smul_zero, add_zero, dotProduct_zero, zero_add, mom] at h2
  have hp := protection_time (H t) hb hl hm
  rw [add_mulVec, add_mulVec, smul_mulVec, add_assoc] at hp
  rw [h2, completed, add_mulVec, ← mulVec_mulVec, eq_neg_of_add_eq_zero_left hp,
    mulVec_smul, smul_add, sub_add_cancel_right]
  simp only [smul_dotProduct, smul_eq_mul, neg_dotProduct, mulVec_zero, add_zero,
    dotProduct_zero,add_dotProduct,smul_neg]
  ring

/-- Homogeneous component of the total charge is constant between any two times. -/
theorem conserved_shift {f g : ℝ → Vec} (hu : ∀ s, HasDerivAt u (3*H s*u s) s)
    (hb : ∀ s, MD B (dB s) s) (hl : ∀ s, B s *ᵥ l = 0)
    (hm : ∀ s, m s *ᵥ l = 0) (hs : ∀ s, (m s)ᵀ = m s)
    (hx : ∀ s, EL u (fun r => A (B r)) (fun r => completed (m r) (B r) (dB r) (H r)) f g s)
    (t₁ t₂ : ℝ) :
    u t₁ * (l ⬝ᵥ (g t₁ + (2:ℝ) • A (B t₁) *ᵥ f t₁)) =
    u t₂ * (l ⬝ᵥ (g t₂ + (2:ℝ) • A (B t₂) *ᵥ f t₂)) := by
  have hd (s : ℝ) := charge (fun r => completed_symmetric (hs r) (B r) (dB r) (H r))
    (hx s) (clock_time (hu s) (hb s) hl (hm s) hs)
  simpa only [momentum, fixed_charge _ _ (anti _)] using
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t₁ t₂

/-- (4.4), including the time derivative of the varying coupling. -/
theorem split_mixing {φ σ ρ : ℝ → ℝ} {h f g r : ℝ} (hu : HasDerivAt u (3*h*u t) t)
    (hφ : HasDerivAt φ f t) (hσ : HasDerivAt σ g t) (hρ : HasDerivAt ρ r t) :
    u t * ρ t * f * σ t =
      u t * ρ t / 2 * (f * σ t - φ t * g) -
      u t / 2 * (r + 3*h*ρ t) * φ t * σ t +
      deriv (fun s => u s * ρ s * φ s * σ s / 2) t := by
  rw [((((hu.fun_mul hρ).fun_mul hφ).fun_mul hσ).div_const 2).deriv]
  ring

end Nilpotent.Action
