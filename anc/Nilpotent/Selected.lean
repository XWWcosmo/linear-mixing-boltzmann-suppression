import Nilpotent.Entire
import Nilpotent.Frame
import Nilpotent.ChannelsODE
import Nilpotent.HighAxis
import Nilpotent.UVData
import Nilpotent.PlaneLimit
import Nilpotent.PlaneFlux

/-! Real positive-frequency data and decay on the imaginary ray. -/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
variable {d ν : ι → ℝ} {L U : Matrix ι ι ℂ}

def BD (d ν : ι → ℝ) (L U : Matrix ι ι ℂ) (i : ι) (x : V ι) :=
  Normal.asym (signed d) (ν ∘ idx) (B d U) (fun z => X f d L z x) (input d i)

variable (hd : ∀ i, 0 < d i) (hl : Lᴴ * L = 1)
    (hG : L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L)
    (hA : L * A.map ofReal = U * L)
    (hu : Normal.block d ν U)

def potential (M : Matrix ι ι ℝ) (L : Matrix ι ι ℂ) :=
  L * (M.map ofReal + (1/4:ℂ) • (1:Matrix ι ι ℂ)) * Lᴴ

include hd hl hG hA in
theorem system (x : V ι) :
    Normal.Sol (signed d) (B d U) (C d (potential M L)) (fun z => X f d L z x) :=
  solve f hd hG hA (by rw [potential,mul_assoc _ Lᴴ,hl,Matrix.mul_one]) x

include ha hm hg hd hl hG hA hu in
theorem unique (i : ι) : ∃! x, BD f d ν L U i x :=
  Normal.exists_unique (X f d L) size (same_block hd hu) (system f hd hl hG hA)
    (injective f ha hm hg hd hl) (input d i)

include hd in
theorem asymptotic {x : V ι} {i : ι} (h : BD f d ν L U i x) :
    Tendsto (fun t : ℝ => L *ᵥ f.q x t - Pi.single i (incident d ν i t)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => L *ᵥ f.r x t - Pi.single i (I*d i*incident d ν i t)) atTop (𝓝 0) := by
  apply Plane.recover hd
  intro j
  apply (Normal.expand h j).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [incident_eq d ν i ht]
  rfl

include hd hl hG hA hu in
theorem estimate {x : V ι} :
    Normal.Estimate (signed d) (ν ∘ idx) (B d U) (C d (potential M L)) (fun z => X f d L z x) :=
  fun h _ hz hr _ he => Normal.estimate (same_block hd hu) (system f hd hl hG hA x) h hz hr he

include hd hl hG hA hu in
theorem small {x : V ι} {i : ι} (h : BD f d ν L U i x) :
    Tendsto (fun y : ℝ => X f d L (y*I) x) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ => y • X f d L (y*I) x) atTop (𝓝 0) := by
  apply Normal.vanish (estimate f hd hl hG hA hu (x:=x)) h (support d i) (hd i)
  filter_upwards [eventually_ge_atTop (Normal.radius (signed d) (B d U))] with y hy
  have hy' : Normal.radius (signed d) (B d U) ≤ ‖Incoming.point 0 y‖ :=
    hy.trans (by simpa [Incoming.point] using im_le_norm (Incoming.point 0 y))
  exact Normal.recover (signed d) (ν ∘ idx) (B d U) y (fun z => X f d L z x) hy'
    (H:=0) (by simp [Incoming.point])

include hd hl in
lemma restore (q r : ℝ → ι → ℂ)
    (a : Tendsto (fun y => component d (L *ᵥ q y) (L *ᵥ r y)) atTop (𝓝 0))
    (b : Tendsto (fun y => y • component d (L *ᵥ q y) (L *ᵥ r y)) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 0) ∧ Tendsto (fun y : ℝ => y • r y) atTop (𝓝 0) := by
  obtain ⟨u,w⟩ := Plane.recover_zero hd hl (q:=q) (r:=r)
    (tendsto_pi_nhds.mp a) (fun j => by
      simpa only [Pi.smul_apply,real_smul,Pi.zero_apply] using tendsto_pi_nhds.mp b j)
  refine ⟨u,w.congr ?_⟩
  intro y
  funext j
  simp [real_smul]

include ha hm hg hd hl hG hA hu in
theorem decay {x : V ι} {i : ι} (h : BD f d ν L U i x) :
    Tendsto (fun y => f.E ha hm hg (-Real.log y) x) atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := small f hd hl hG hA hu h
  obtain ⟨q,r⟩ := restore hd hl (fun y : ℝ => f.q x (y*I)) (fun y : ℝ => f.r x (y*I)) a b
  exact f.E_decay ha hm hg x q r

include ha hm hg hd hl hG hA hu in
theorem canonical (u : ι → V ι) (hi : ∀ i, BD f d ν L U i (u i)) :
    (∀ i j, W (u i) (u j) = 0) ∧
    (∀ i j, W (u i) (star (u j)) = if i=j then I else 0) := by
  have h := fun i => decay f ha hm hg hd hl hG hA hu (hi i)
  constructor
  · intro i j
    have hc : Continuous (fun x : V ι × V ι => W x.1 x.2) := by
      simp only [W,dotProduct]; fun_prop
    have ht := (hc.tendsto _).comp ((h i).prodMk_nhds (h j))
    simp only [Function.comp_def, f.E_pair ha hm hg,show W (0:V ι) 0 = 0 by simp [W]] at ht
    exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)).resolve_left
      (neg_ne_zero.mpr I_ne_zero)
  · apply Plane.canonical (q:=fun i t => f.q (u i) t) (r:=fun i t => f.r (u i) t)
      hd hl (incident_norm d ν)
      (fun i => (asymptotic f hd (hi i)).1) (fun i => (asymptotic f hd (hi i)).2)
    intro i j t ht
    have a := f.reality ha hm hg (u j) (Incoming.τ t)
    rw [Incoming.τpos ht,conj_ofReal,ofReal_neg] at a
    have b : star (f.q (u j) t,f.r (u j) t) = (f.q (star (u j)) t,f.r (star (u j)) t) := by
      apply Prod.ext <;> funext k <;> simp [Flow.q,Flow.r,Incoming.τpos ht,a,← exp_conj,map_ofNat]
    rw [b,f.qr_pair ha hm hg]
end Nilpotent.Channels
