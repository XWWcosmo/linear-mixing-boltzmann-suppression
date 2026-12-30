import Nilpotent.ContinuousTail

/-! At the coalescence of the two heavy exponents, extract the finite
coefficients using symplectic pairings against a regular basis of solutions. -/
noncomputable section
namespace Nilpotent.Coalescence
open Filter Complex Frobenius Frobenius.Modes Dynamics Incoming
open scoped Topology

variable {ρ : ℝ} {M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-ρ^2) ρ 1} {c : ℝ → J → V}

private def valAt (M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-ρ^2) ρ 1) (d : ℝ → V)
    (x t : ℝ) := if hx : 0<x then (M x hx).combo t (d x) else 0
private def regularAt (M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-ρ^2) ρ 1) (d : ℝ → V) :=
  ∀ t, ∃ v : V, Tendsto (fun x => valAt M d x t) (𝓝[>] 0) (𝓝 v)

private theorem probe (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    {d : ℝ → V} (hd : regularAt M d) (i : J) :
    ∃ b : ℂ, Tendsto (fun x => W 1 ρ 0 (valAt M d x 0) (valAt M (fun z => c z i) x 0))
      (𝓝[>] 0) (𝓝 b) := by
  have hs (x : ℝ) : ∃ p, ∀ hx : 0 < x, Asym (M x hx) (d x) p := by
    by_cases h : 0<x
    · obtain ⟨p,hp⟩ := real_limits (M x h) (d x)
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun ht => (h ht).elim⟩
  choose p hp using hs
  have hsol (x : ℝ) (hx : 0<x) : EL 1 (x^2+9/4-ρ^2) ρ 1 (pack (valAt M d x)) := by
    rw [show valAt M d x = fun t => (M x hx).combo t (d x) by funext t; simp [valAt,hx]]
    exact (M x hx).combo_sol one_pos _
  have ht (x : ℝ) (hx : 0<x) : Tendsto (fun y : ℝ => Incoming.F ρ (↑(-Real.log y))
      (valAt M d x (-Real.log y))) atTop (𝓝 (p x)) := by
    simp only [valAt,hx,↓reduceDIte]
    exact hp x hx
  obtain ⟨b,hb⟩ := scatter_limit hsol ht hd
  have hl := (current_cont.tendsto (b,bd i)).comp (hb.prodMk_nhds tendsto_const_nhds)
  refine ⟨_, hl.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0<x at hx
  simp only [valAt,hx,↓reduceDIte]
  exact (scatter_flux (hp x hx) (hi x hx i) 0).symm

private def f0 (_ : ℝ) : V := ![1,0,0,0]
private def f1 (_ : ℝ) : V := ![0,1,0,0]
private def f2 (_ : ℝ) : V := ![0,0,1,0]
private def f3 (_ : ℝ) : V := ![0,0,0,1]
private def fq (x : ℝ) : V := ![0,0,(2*I*x)⁻¹,-(2*I*x)⁻¹]

private theorem clk (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hp : regularAt M f1) (i : J) :
    ∃ a : ℂ, Tendsto (fun x => c x i 0) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨b,hb⟩ := probe hi hp i
  have hc : Tendsto (fun x => charge 1 (x^2+9/4-ρ^2) ρ) (𝓝[>] 0)
      (𝓝 (charge 1 (0^2+9/4-ρ^2) ρ)) :=
    (show Continuous (fun x => charge 1 (x^2+9/4-ρ^2) ρ) by unfold charge; fun_prop).continuousWithinAt
  have hne : charge 1 (0^2+9/4-ρ^2) ρ ≠ 0 := by
    norm_num [charge]
  refine ⟨_, (hb.div hc hne).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0<x at hx
  have hm : 9*(1:ℝ)^2/4 < x^2+9/4-ρ^2+ρ^2 := by nlinarith [sq_pos_of_pos hx]
  have he : valAt M f1 x 0 = (M x hx).P 0 := by simp [valAt,hx,f1,combo]
  simp only [Pi.div_apply]
  rw [he,valAt,dite_eq_left hx,(M x hx).W_combo,W_same,(M x hx).PF one_pos,
    (M x hx).PU one_pos,(M x hx).PD one_pos]
  simp [charge_ne one_pos hm]

private def response (M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-ρ^2) ρ 1)
    (d : ℝ → V) (c : ℝ → J → V) (i : J) (x : ℝ) : ℂ :=
  W 1 ρ 0 (valAt M d x 0) (valAt M (fun z => c z i) x 0) -
  c x i 0 * W 1 ρ 0 (valAt M d x 0) (valAt M f0 x 0)

private theorem Wlimit {f g : ℝ → V} {u v : V}
    (hu : Tendsto f (𝓝[>] 0) (𝓝 u)) (hv : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun x => W 1 ρ 0 (f x) (g x)) (𝓝[>] 0) (𝓝 (W 1 ρ 0 u v)) := by
  simp only [W,ω]
  have hu' := tendsto_pi_nhds.mp hu
  have hv' := tendsto_pi_nhds.mp hv
  have ha := (hu' 0).mul ((hv' 2).add ((hv' 1).const_mul (ρ:ℂ)))
  have hb := (hu' 1).mul (hv' 3)
  have hc := ((hu' 2).add ((hu' 1).const_mul (ρ:ℂ))).mul (hv' 0)
  have hd := (hu' 3).mul (hv' 1)
  exact (((ha.add hb).sub hc).sub hd).const_mul _

private theorem resp (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hf : regularAt M f0) {d : ℝ → V} (hd : regularAt M d) {i : J} {a : ℂ}
    (ha : Tendsto (fun x => c x i 0) (𝓝[>] 0) (𝓝 a)) :
    ∃ b : ℂ, Tendsto (response M d c i) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨b,hb⟩ := probe hi hd i
  obtain ⟨u,hu⟩ := hd 0
  obtain ⟨v,hv⟩ := hf 0
  have hW := Wlimit (ρ:=ρ) hu hv
  exact ⟨b-a*W 1 ρ 0 u v,hb.sub (ha.mul hW)⟩

private theorem proc {x : ℝ} (hx : 0 < x) (i : J) :
    response M f2 c i x = 2*I*x*c x i 3 ∧
    response M f3 c i x = -(2*I*x)*c x i 2 ∧
    response M fq c i x = c x i 2 + c x i 3 := by
  let R := M x hx
  have hμ : mu 1 (x^2+9/4-ρ^2) ρ = x := by
    simp [mu,Real.sqrt_sq hx.le]
  have h0 : valAt M f0 x 0 = R.F 0 := by simp [valAt,hx,f0,combo,R]
  have h2 : valAt M f2 x 0 = R.U 0 := by simp [valAt,hx,f2,combo,R]
  have h3 : valAt M f3 x 0 = R.D 0 := by simp [valAt,hx,f3,combo,R]
  have hq : valAt M fq x 0 = (2*I*x)⁻¹ • (R.U 0 - R.D 0) := by
    simp [valAt,hx,fq,combo,R,sub_eq_add_neg]
  have h1 : response M f2 c i x = 2*I*x*c x i 3 := by
    rw [response,h2,h0,valAt,dite_eq_left hx,R.W_combo,W_same,R.UD one_pos,hμ,ofReal_one,
      W_swap 1 ρ 0 (R.U 0) (R.P 0),R.PU one_pos]
    ring
  have h4 : response M f3 c i x = -(2*I*x)*c x i 2 := by
    rw [response,h3,h0,valAt,dite_eq_left hx,R.W_combo,W_same,
      W_swap 1 ρ 0 (R.D 0) (R.U 0),R.UD one_pos,hμ,ofReal_one,
      W_swap 1 ρ 0 (R.D 0) (R.P 0),R.PD one_pos]
    ring
  refine ⟨h1,h4,?_⟩
  have h5 (z : V) : W 1 ρ 0 ((2*I*x)⁻¹ • (R.U 0 - R.D 0)) z =
      (2*I*x)⁻¹ * (W 1 ρ 0 (R.U 0) z - W 1 ρ 0 (R.D 0) z) := by
    simp [W,ω];ring
  have h6 : response M fq c i x = (2*I*x)⁻¹ * (response M f2 c i x - response M f3 c i x) := by
    simp only [response,h2,h3,hq,h5];ring
  rw [h6,h1,h4]
  have hn := ofReal_ne_zero.mpr hx.ne'
  field_simp [I_ne_zero]
  ring

theorem coeff_limit (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hF : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).F t else 0) (𝓝[>] 0) (𝓝 a))
    (hP : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).P t else 0) (𝓝[>] 0) (𝓝 a))
    (hU : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).U t else 0) (𝓝[>] 0) (𝓝 a))
    (hD : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).D t else 0) (𝓝[>] 0) (𝓝 a))
    (hQ : ∀ t, ∃ a : V, Tendsto
      (fun x : ℝ => if hx : 0<x then (2*I*x)⁻¹ • ((M x hx).U t - (M x hx).D t) else 0)
      (𝓝[>] 0) (𝓝 a)) (i : J) :
    ∃ a b d : ℂ, Tendsto (fun x => c x i 0) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun x => c x i 2 + c x i 3) (𝓝[>] 0) (𝓝 b) ∧
      Tendsto (fun x : ℝ => I*x*(c x i 3 - c x i 2)) (𝓝[>] 0) (𝓝 d) := by
  have hf : regularAt M f0 := by simpa [regularAt,valAt,f0,combo] using hF
  have hp : regularAt M f1 := by simpa [regularAt,valAt,f1,combo] using hP
  have hu : regularAt M f2 := by simpa [regularAt,valAt,f2,combo] using hU
  have hd : regularAt M f3 := by simpa [regularAt,valAt,f3,combo] using hD
  have hq : regularAt M fq := by simpa [regularAt,valAt,fq,combo,sub_eq_add_neg] using hQ
  obtain ⟨a,ha⟩ := clk hi hp i
  obtain ⟨b,hb⟩ := resp hi hf hq ha
  obtain ⟨u,hu'⟩ := resp hi hf hu ha
  obtain ⟨d,hd'⟩ := resp hi hf hd ha
  refine ⟨a,b,(u+d)/2,ha, hb.congr' ?_, ((hu'.add hd').div_const 2).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (proc hx i).2.2
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(proc (M:=M) (c:=c) hx i).1,(proc (M:=M) (c:=c) hx i).2.1]
  ring

end Nilpotent.Coalescence
