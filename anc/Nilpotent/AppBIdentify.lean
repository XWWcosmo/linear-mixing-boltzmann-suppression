import Nilpotent.AppBInput

/-! A precise identification of the uniformly convergent series with
the canonically normalised BD column in the speed-one problem. -/
noncomputable section
namespace Nilpotent.AppB
open Matrix Complex General Channels Volterra Filter Set
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}
    (f : Flow A M 1) {x : V ι} {L : Matrix ι ι ℂ} {a : ι → ℝ} {i : ι}
    (ha : L * A.map ofReal = Normal.D a * L) (hl : Lᴴ * L = 1)
    (hd : BD f (fun _ => 1) a L (Normal.D a) i x)

lemma valid {s : ℝ} (h : 0 < s) : -I * (s:ℂ) ∈ slitPlane := by
  simp [mem_slitPlane_iff,h.ne']

include ha hl hd in
theorem via_ray {s : ℝ} (hs : Volterra.size a (massOp L (turnMass M)) < s) :
    w f x L a s =
      solution (Volterra.potential a (massOp L (turnMass M))) (Pi.single i 1) s := by
  obtain ⟨h1,h2⟩ := boundary f hd
  have hs0 := (size_nonneg _ _).trans_lt hs
  apply positive_eq_of_ray (potential_spec _ _ hs) _ h1 _ s le_rfl
  · intro t ht
    have ht0 := hs0.trans_le ht
    exact ((factored_ode f x ha hl (ofReal_mem_slitPlane.mpr ht0)
      (valid ht0)).1.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  · intro y hy
    have hy0 := hs0.trans_le hy
    have hy' : (y:ℂ) ∈ sector s := ⟨by simpa [abs_of_pos hy0], le_rfl⟩
    have hh (t : ℝ) (ht : 1 ≤ t) := factored_ode f x ha hl
      (z := ray y t) (by rw [ray,←ofReal_mul]; exact ofReal_mem_slitPlane.mpr (mul_pos (zero_lt_one.trans_le ht) hy0))
      (by rw [ray,←ofReal_mul]; exact valid (mul_pos (zero_lt_one.trans_le ht) hy0))
    have dt (t : ℝ) : HasDerivAt (ray y) (y:ℂ) t := by
      simpa [ray] using! ((hasDerivAt_id' (t:ℂ)).mul_const (y:ℂ)).comp_ofReal
    have hm := Tendsto.atTop_mul_const hy0 (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    refine from_ode (potential_spec _ _ hs) hy' (q:=fun t => w' f x L a (ray y t)) ?_ ?_ ?_ ?_
    · intro t ht; exact (hh t ht).1.scomp t (dt t)
    · intro t ht
      apply ((hh t ht).2.scomp t (dt t)).congr_deriv
      rw [smul_sub,←mul_smul,mul_comm (y:ℂ)]
    · simpa [Function.comp_def,ray] using! h1.comp hm
    · simpa [Function.comp_def,ray] using! h2.comp hm

include ha hl hd in
theorem physical_solution {s : ℝ} (hs : Volterra.size a (massOp L (turnMass M)) < s) :
    full a (massOp L (turnMass M)) (Pi.single i 1) s =
      (Real.sqrt 2:ℂ) • (L *ᵥ wave f x s) := by
  have hs0 := (size_nonneg _ _).trans_lt hs
  have inv : ∀ q, rot a s (rot (-a) s q) = q := by
    intro q; simpa using Volterra.inverse (-a) s q
  rw [full,←via_ray f ha hl hd hs,w,strip_rot,map_smul,inv,
    rescale f x (ofReal_ne_zero.mpr hs0.ne'), mulVec_smul,←mul_smul,←mul_smul]
  congr 1
  rw [neg_mul,exp_neg]
  field_simp

end Nilpotent.AppB
