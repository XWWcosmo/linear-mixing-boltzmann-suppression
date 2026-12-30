import Nilpotent.Partner

/-! # From a homogeneous clock to the late-time canonical readout
The rescaled phase-space solution has one nondecaying direction.
The Frobenius columns form a basis by openness of linear independence
at the late endpoint and invertibility of Hamiltonian transport.
-/
noncomputable section
namespace Nilpotent.General
open Complex Matrix Filter Nilpotent.General.Even Reflection Topology
open scoped ComplexConjugate Real
variable {ι κ : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}

def liftClock (A : Matrix ι ι ℝ) (e : ι → ℂ) : V ι :=
  (e,(3/2:ℂ) • e + A.map ofReal *ᵥ e)

theorem lift_eq {e : V ι} (h : (3/2:ℂ) • e = mainOp A M e) :
    liftClock A e.1 = e := by
  exact Prod.ext rfl (eq_sub_iff_add_eq.mp (show (3/2:ℂ) • e.1 =
    e.2 - A.map ofReal *ᵥ e.1 from congrArg Prod.fst h))

namespace Flow
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    {p : ℕ → V ι} {r : ℂ}

def physical (x : V ι) (t : ℝ) := exp ((-3/2:ℂ)*t) • f.Y t x

include ha hm hg
theorem freeze_pair (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    {x e : V ι} (hx : Tendsto (f.physical x) atTop (𝓝 e)) :
    W (cseries (-3/2) p 0) x = W (p 0) e := by
  have hc : Continuous (fun z : V ι × V ι => W z.1 z.2) := by
    simp only [W,dotProduct];fun_prop
  have h := (hc.tendsto _).comp ((leading one_pos hp).prodMk_nhds hx)
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr fun t => ?_)
  simp only [Function.comp_apply,physical]
  rw [← f.preserve ha hm hg t (cseries (-3/2) p 0) x,f.mode ha hm hg hp,cseries_real,factor one_pos hp]
  simp only [W,Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_dotProduct]

theorem readout_late (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    {p₀ x : V ι} {b : ℝ} (h0 : p 0 = (b:ℂ) • p₀)
    {e : ι → ℂ}
    (h1 : Tendsto (fun t : ℝ => exp ((-3/2:ℂ)*t) • (f.Y t x).1) atTop (𝓝 e))
    (h2 : Tendsto (fun t : ℝ => exp ((-3/2:ℂ)*t) • (f.Y t x).2) atTop
      (𝓝 ((3/2:ℂ) • e + A.map ofReal *ᵥ e))) :
    W (cseries (-3/2) p 0) x = (b:ℂ)*W p₀ (liftClock A e) := by
  have h : Tendsto (f.physical x) atTop (𝓝 (liftClock A e)) := h1.prodMk_nhds h2
  rw [f.freeze_pair ha hm hg hp h,h0]
  simpa using W_smul p₀ (liftClock A e) b 1

theorem clock_limit (hp : Rec 1 (3/2) (mainOp A M) (smallOp G) p) :
    Tendsto (f.physical (cseries (3/2) p 0)) atTop (𝓝 (p 0)) := by
  apply (leading one_pos hp).congr
  intro t
  rw [physical,f.mode ha hm hg hp,cseries_real,factor one_pos hp,← mul_smul,← exp_add]
  rw [show (-3/2:ℂ)*t+3/2*t = 0 by ring,exp_zero,one_smul]

theorem decay_limit (hp : Rec 1 r (mainOp A M) (smallOp G) p) (hr : r.re < 3/2) :
    Tendsto (f.physical (cseries r p 0)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => exp ((-3/2+r)*t)) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact tendsto_id.const_mul_atTop_of_neg (by simp [div_ofNat_re];linarith)
  have e := h.smul (leading one_pos hp)
  rw [zero_smul] at e
  apply e.congr
  intro t
  rw [physical,f.mode ha hm hg hp,cseries_real,factor one_pos hp,← mul_smul,← exp_add,add_mul]

variable [Fintype κ] [Nonempty κ] {v : κ → ℕ → V ι} {s : κ → ℂ}
include f in
theorem mode_span (b : Module.Basis κ ℂ (V ι))
    (h0 : ∀ j, v j 0 = b j)
    (hv : ∀ j, Rec 1 (s j) (mainOp A M) (smallOp G) (v j)) (x : V ι) :
    ∃ c : κ → ℂ, ∑ j, c j • cseries (s j) (v j) 0 = x := by
  have ht : Tendsto (fun t j => series 1 0 (v j) t) atTop (𝓝 (⇑b)) :=
    tendsto_pi_nhds.mpr fun j => (h0 j) ▸ leading one_pos (hv j)
  obtain ⟨t,ht⟩ := (ht.eventually b.linearIndependent.eventually).exists
  have hsp := ht.span_eq_top_of_card_eq_finrank (Module.finrank_eq_card_basis b).symm
  let B := Module.Basis.mk ht hsp.ge
  let a := B.repr (f.Y t x)
  refine ⟨fun j => a j * (exp (s j*t))⁻¹, (f.bijective ha hm hg t).1 ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (B.sum_repr (f.Y t x))
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,f.mode ha hm hg (hv j),cseries_real,factor one_pos (hv j),
    ← mul_smul,inv_mul_cancel_right₀ (exp_ne_zero _)]
  simp only [B,Module.Basis.mk_apply];rfl

include f in
theorem freeze (b : Module.Basis κ ℂ (V ι))
    (he : ∀ j, s j • b j = mainOp A M (b j))
    (nr : ∀ j n, ∀ w : V ι, freq 1 (s j) (n+1) • w = mainOp A M w → w = 0)
    (k : κ) (hk : s k = 3/2) (hs : ∀ j, j ≠ k → (s j).re < 3/2) (x : V ι) :
    ∃ a : ℂ, Tendsto (f.physical x) atTop (𝓝 (a • b k)) := by
  classical
  choose v h0 hv using fun j => rec_exists (he j) (nr j) (smallOp G)
  obtain ⟨c,rfl⟩ := f.mode_span ha hm hg b h0 hv x
  have h (j : κ) : Tendsto
      (fun t => c j • f.physical (cseries (s j) (v j) 0) t) atTop
      (𝓝 (if j=k then c k • b k else 0)) := by
    by_cases hj : j=k
    · subst j
      rw [ite_eq_left rfl, hk,← h0 k]
      exact tendsto_const_nhds.smul (f.clock_limit ha hm hg (hk ▸ hv k))
    rw [ite_eq_right hj]
    simpa using (f.decay_limit ha hm hg (hv j) (hs j hj)).const_smul (c j)
  have ht := tendsto_finsetSum Finset.univ (fun j _ => h j)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  refine ⟨c k,ht.congr fun t => ?_⟩
  simp only [physical,map_sum,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem weight (b : Module.Basis κ ℂ (V ι))
    (he : ∀ j, s j • b j = mainOp A M (b j))
    (nr : ∀ j n, ∀ w : V ι, freq 1 (s j) (n+1) • w = mainOp A M w → w = 0)
    (k : κ) (hk : s k = 3/2) (hs : ∀ j, j ≠ k → (s j).re < 3/2)
    (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    (u : ι → V ι) (hr : mass (readout (cseries (-3/2) p 0) u) = 1) :
    ∃ c : ι → ℂ, (∀ i, Tendsto (f.physical (u i)) atTop (𝓝 (c i • b k))) ∧
      0 < mass c ∧ W (p 0) (b k) ≠ 0 ∧
      readout (cseries (-3/2) p 0) u = W (p 0) (b k) • c ∧
      ‖W (p 0) (b k)‖ = (√(mass c))⁻¹ := by
  choose c hc using fun i => f.freeze ha hm hg b he nr k hk hs (u i)
  have h : readout (cseries (-3/2) p 0) u = W (p 0) (b k) • c := by
    funext i
    rw [readout,f.freeze_pair ha hm hg hp (hc i),Pi.smul_apply,smul_eq_mul,mul_comm]
    simpa using W_smul (p 0) (b k) 1 (c i)
  rw [h,mass_smul] at hr
  have hm' : 0 < mass c := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖W (p 0) (b k)‖) he]
  have hn : W (p 0) (b k) ≠ 0 := by intro e;simp [e] at hr
  refine ⟨c,hc,hm',hn,h,?_⟩
  rw [← one_div,eq_div_iff (Real.sqrt_pos.mpr hm').ne']
  rw [← Real.sqrt_sq (norm_nonneg (W (p 0) (b k))),← Real.sqrt_mul (sq_nonneg _),hr,
    Real.sqrt_one]

include f in
theorem orthogonal {q : ℕ → V ι} {z : ℂ}
    (hp : Rec 1 r (mainOp A M) (smallOp G) p)
    (hq : Rec 1 z (mainOp A M) (smallOp G) q)
    (hs : ∀ n : ℤ, r + z ≠ 2*n) : W (cseries r p 0) (cseries z q 0) = 0 := by
  have e := f.preserve ha hm hg (0-I*Real.pi) (cseries r p 0) (cseries z q 0)
  rw [f.mode ha hm hg hp,f.mode ha hm hg hq,cseries_shift hp,cseries_shift hq,
    W_smul,← exp_add,← add_mul] at e
  by_contra hn
  have a := mul_right_cancel₀ hn (e.trans (one_mul _).symm)
  obtain ⟨n,he⟩ := exp_eq_one_iff.mp a
  apply hs (-n)
  apply mul_right_cancel₀ (show -I*(Real.pi:ℂ) ≠ 0 from
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rw [he,Int.cast_neg];ring

end Flow
end Nilpotent.General
