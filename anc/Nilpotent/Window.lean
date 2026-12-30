import Nilpotent.Contours

/-! A product comparison instead of differentiating the digamma series. -/
noncomputable section
namespace Nilpotent.Signals
open Vertical Real Filter Set
open scoped Topology

def edge (c μ : ℝ) := √(μ^2+c)

lemma edge_props {c x y : ℝ} (hc : 9/4 ≤ c) (hx : 0 < x) (h : x < y) :
    3/2 ≤ edge c x ∧ edge c x < edge c y ∧ edge c y - edge c x ≤ y - x ∧
    edge c y / y ≤ edge c x / x := by
  have p : 0 < c := by linarith
  have q := hx.trans h
  unfold edge
  have a : x^2+c < y^2+c := by nlinarith
  refine ⟨by rw [le_sqrt (by norm_num) (by positivity)]; nlinarith,
    sqrt_lt_sqrt (by positivity) a, ?_, ?_⟩
  · rw [sub_le_iff_le_add, sqrt_le_iff]
    have g : x ≤ √(x^2+c) := by rw [le_sqrt hx.le (by positivity)]; linarith
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_sqrt (show 0 ≤ x^2+c by positivity), mul_nonneg (sub_nonneg.mpr h.le)
      (sub_nonneg.mpr g)]
  · rw [div_le_div_iff₀ q hx, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        sq_sqrt (by positivity), sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right a.le p.le]

lemma D_anti : StrictAntiOn (fun x => D x ^ 2 / x) (Ici (3/2)) := by
  have a : Continuous D := by unfold D; fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact (a.pow 2).continuousOn.div continuousOn_id (fun x hx =>
      (show 0 < x by have : 3/2 ≤ x := hx; linarith).ne')
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  have p : 0 < x := by linarith
  have k : 2 < π*x := by nlinarith [two_le_pi]
  have l : 1+2*π*x < exp (π*x) := by
    nlinarith [quadratic_le_exp_of_nonneg (show 0 ≤ π*x by linarith)]
  have v : HasDerivAt D (π * exp (-(π*x))) x := by
    apply (((((hasDerivAt_id' x).const_mul π).neg).exp).const_sub 1).congr_deriv
    simp only [Pi.neg_apply]
    ring
  change deriv (D ^ 2 / fun x => x) x < 0
  rw [((v.pow 2).div (hasDerivAt_id' x) p.ne').deriv]
  norm_num
  apply div_neg_of_neg_of_pos _ (by positivity)
  have s : 2*π*exp (-(π*x))*x < D x := by
    unfold D; rw [exp_neg]; field_simp; linarith
  nlinarith [mul_lt_mul_of_pos_left s (Dpos p)]

lemma E_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    E y ≤ E x * exp (π*(y-x)/2) := by
  have g := (compare (a:=3/4) (b:=3/4) (x:=x/2) (y:=y/2)
    (by norm_num) le_rfl (by nlinarith)).2
  have u : weight y ≤ weight x := (div_le_one (wpos x)).mp g
  unfold E
  rw [mul_assoc, ← exp_add, show π*x/2+π*(y-x)/2 = π*y/2 by ring]
  gcongr

lemma falling {x y a b : ℝ} (hx : 0 < x) (h : x < y) (ha : 0 < a)
    (hab : a ≤ b) (hd : b-a ≤ y-x) (hs : D b^2 / y ≤ D a^2 / x) :
    Q y b < Q x a := by
  have hy := hx.trans h
  have hb := ha.trans_le hab
  have u : E (b+y) / exp (π*y) ≤ E (a+x) / exp (π*x) := by
    rw [div_le_div_iff₀ (exp_pos _) (exp_pos _), ← le_div_iff₀ (exp_pos _), mul_div_assoc,
        ← exp_sub]
    refine (E_le (by positivity) (by linarith : a+x ≤ b+y)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Epos _).le
    rw [exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hd pi_pos.le]
  have v := Emono (show b-y ≤ a-x by linarith)
  have eq (m l : ℝ) : Q m l =
      (D l^2/m * (E (l+m)/exp (π*m)) * E (l-m)) / (D (4*m)*E m^2) := by
    rw [Qexp]; simp only [div_eq_mul_inv,mul_inv]; ring
  rw [eq,eq]
  have := Dpos ha
  have := Epos (a+x)
  have := Epos (a-x)
  have := Epos (b+y)
  have := Epos (b-y)
  have := Epos x
  have := Epos y
  have := Dpos (show 0 < 4*x by positivity)
  have := Dpos (show 0 < 4*y by positivity)
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hs u (by positivity) (by positivity)) v (by positivity)
      (by positivity)) (by positivity))
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (Dmono (by linarith)) _ (by positivity) (by positivity)
  exact pow_le_pow_left₀ (Epos _).le (Emono h.le) _

theorem at_mass {c : ℝ} (hc : 9/4 ≤ c) :
    StrictAntiOn (fun x => Q x (edge c x)) (Ioi 0) := by
  intro x hx y _ h
  have hx' : 0 < x := hx
  obtain ⟨a,b,e,f⟩ := edge_props hc hx' h
  have v := D_anti a (a.trans b.le) b
  apply falling hx' h (by linarith) b.le e
  have px : 0 < edge c x := by linarith
  have py : 0 < edge c y := by linarith
  have hy := hx'.trans h
  have g := mul_le_mul v.le f (by positivity) (by positivity)
  dsimp only at g
  rwa [div_mul_div_cancel₀ py.ne',div_mul_div_cancel₀ px.ne'] at g

theorem at_mixing {l : ℝ} (hl : 0 < l) : StrictAntiOn (fun x => Q x l) (Ioi 0) := by
  intro x hx y _ h
  exact falling hx h hl le_rfl (by linarith)
    (div_le_div_of_nonneg_left (by positivity) hx h.le)


def free (x : ℝ) := edge (9/4) x
def diff (x : ℝ) := D (free x)^2 * E (free x + x) * E (free x - x)
  - x * D (4*x) * E x^2 * exp (π*x)

lemma free_pos (x : ℝ) : 0 < free x := by unfold free edge; positivity
lemma diff_sign {x : ℝ} (hx : 0 < x) :
    (diff x = 0 ↔ Q x (free x) = 1) ∧ (diff x < 0 ↔ Q x (free x) < 1) := by
  have := Dpos (show 0 < 4*x by positivity)
  have := Epos x
  rw [Qexp,diff,sub_eq_zero,div_eq_iff (by positivity),sub_neg, div_lt_iff₀ (by positivity),one_mul]
  simp

theorem crossing : ∃! x, 0 < x ∧ Q x (free x) = 1 := by
  have a : Continuous D := by unfold D; fun_prop
  have b : Continuous E := contW.mul (by fun_prop)
  have c : Continuous free := by unfold free edge; fun_prop
  have ct : Continuous diff := by unfold diff; fun_prop
  have p : 0 < diff 0 := by
    have := Dpos (free_pos 0)
    have := Epos (free 0)
    simp only [diff,zero_mul,add_zero,sub_zero]
    positivity
  obtain ⟨y,hy,hq⟩ := ((eventually_gt_atTop 2).and (line.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  have hy' : 0 < y := by linarith
  have ub : free y ≤ 2*y := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have q : diff y < 0 := (diff_sign hy').2.mpr
    (((Qmono hy').monotoneOn (free_pos y).le (by show 0 ≤ 2*y; positivity) ub).trans_lt
      (by nlinarith : Q y (2*y) < 1))
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' hy'.le ct.continuousOn
    (show 0 ∈ Icc (diff y) (diff 0) from ⟨q.le,p.le⟩)
  have h : 0 < x := hx.1.lt_of_ne (by intro g; rw [← g] at e; linarith)
  have w := (diff_sign h).1.mp e
  exact ⟨x,⟨h,w⟩,fun t ht => (at_mass (c:=9/4) le_rfl).injOn ht.1 h (ht.2.trans w.symm)⟩

def critical := crossing.exists.choose

theorem critical_spec : 0 < critical ∧ Q critical (free critical) = 1 := crossing.exists.choose_spec

theorem window {μ l : ℝ} (h : 0 < μ) (hl : 0 ≤ l) :
    1 ≤ Q μ l ∧ 0 ≤ μ^2+9/4-l^2 ↔
    μ ≤ critical ∧ threshold 1 μ ≤ l ∧ l ≤ free μ := by
  have e := threshold_spec one_pos h
  rw [one_pow] at e
  have m : 0 ≤ μ^2+9/4-l^2 ↔ l ≤ free μ := by
    rw [sub_nonneg,free,edge,le_sqrt hl (by positivity)]
  have s : 1 ≤ Q μ l ↔ threshold 1 μ ≤ l := by
    simpa only [e.2] using (Qmono h).le_iff_le e.1 hl
  rw [m,s]
  refine ⟨fun v => ⟨?_,v⟩,fun v => v.2⟩
  apply ((at_mass (c:=9/4) le_rfl).le_iff_ge critical_spec.1 h).mp
  exact critical_spec.2.trans_le ((s.mpr v.1).trans ((Qmono h).monotoneOn hl (free_pos μ).le v.2))

end Nilpotent.Signals
