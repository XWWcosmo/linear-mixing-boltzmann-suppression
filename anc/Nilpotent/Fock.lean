import Nilpotent.Readout

/-! # Vacuum correlators of the two linear fields in a real spatial mode
Number-basis coefficients are used algebraically. All vacuum words below
have finite length. No unbounded operator is asserted to act on all ℓ².
-/
noncomputable section
namespace Nilpotent.Fock
open Complex Filter Topology Frobenius Frobenius.Modes Incoming Reflection Dynamics
open scoped ComplexConjugate

abbrev State := ℕ → ℕ → ℂ
def vac : State := fun n m => if n = 0 ∧ m = 0 then 1 else 0
def root (n : ℕ) : ℂ := ↑(Real.sqrt n)
def lower0 (f : State) : State := fun n m => root (n+1) * f (n+1) m
def lower1 (f : State) : State := fun n m => root (m+1) * f n (m+1)
def raise0 (f : State) : State := fun n m => root n * f (n-1) m
def raise1 (f : State) : State := fun n m => root m * f n (m-1)
def ann (i : J) := if i = 0 then lower0 else lower1
def cre (i : J) := if i = 0 then raise0 else raise1

theorem root_sq (n : ℕ) : root n * root n = (n:ℂ) := by
  rw [root, ← ofReal_mul, ← sq,Real.sq_sqrt (by positivity), ofReal_natCast]

theorem vacuum (i : J) : ann i vac = 0 := by
  funext n m
  fin_cases i <;> simp [ann,lower0,lower1,vac]

theorem ladder (i j : J) (f : State) :
    ann i (cre j f) - cre j (ann i f) = if i=j then f else 0 := by
  funext n m
  fin_cases i <;> fin_cases j <;> simp [ann,cre,lower0,lower1,raise0,raise1,← mul_assoc,root_sq]
  · cases n with
    | zero => simp [root]
    | succ n => simp [root_sq]; ring
  · ring
  · ring
  · cases m with
    | zero => simp [root]
    | succ m => simp [root_sq]; ring

/-- Field operator for a column row with canonical norm 2. -/
def field (u : J → ℂ) (f : State) : State := fun n m =>
  (∑ i, (u i * ann i f n m + conj (u i) * cre i f n m)) / root 2

theorem two_point (u w : J → ℂ) :
    field u (field w vac) 0 0 = innerRow u w / 2 := by
  have hn : root 2 ≠ 0 := by simp [root]
  have he : root 2 * root 2 = 2 := by simpa using root_sq 2
  have r0 : root 0 = 0 := by simp [root]
  have r1 : root 1 = 1 := by simp [root]
  simp [field,innerRow_sum,Fin.sum_univ_two,ann,cre,lower0,lower1,raise0,raise1,
    vac,r0,r1]
  field_simp
  linear_combination -(u 0*conj (w 0)+u 1*conj (w 1))*he

variable {m ρ : ℝ} (M : Modes 1 m ρ 1) (c : J → V)

def mode (s : ℝ) (j : Fin 4) (i : J) := M.combo s (c i) j
def Wightman (s t : ℝ) (j : Fin 4) :=
  field (mode M c s 0) (field (mode M c t j) vac) 0 0

theorem clock_limit (i : J) :
    Tendsto (fun s => mode M c s 0 i) atTop (𝓝 (c i 0)) :=
  tendsto_pi_nhds.mp (M.combo_limit one_pos (c i)) 0

theorem power :
    Tendsto (fun s => Wightman M c s s 0) atTop (𝓝 (↑(mass (row c 0))/2 : ℂ)) := by
  simp only [Wightman,two_point, innerRow_self,mass,Fin.sum_univ_two]
  have h := (((clock_limit M c 0).norm.pow 2).add ((clock_limit M c 1).norm.pow 2))
  exact ((continuous_ofReal.tendsto _).comp h).div_const 2

theorem frozen (t : ℝ) (j : Fin 4) :
    Tendsto (fun s => Wightman M c s t j) atTop
      (𝓝 (innerRow (row c 0) (mode M c t j)/2)) := by
  simp only [Wightman,two_point,innerRow_sum,Fin.sum_univ_two]
  exact (((clock_limit M c 0).mul_const _).add ((clock_limit M c 1).mul_const _)).div_const 2

theorem normalized (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hi : ∀ i, Asym M (c i) (bd i)) (t : ℝ) :
    Tendsto (fun s => Wightman M c s t 1 / Wightman M c s s 0) atTop
      (𝓝 (M.mixedSignal c t)) := by
  obtain ⟨hx,hy⟩ := incoming_pair M c hi 0
  have hp := ofReal_ne_zero.mpr (M.power_pos c hm hx hy).ne'
  have h := (frozen M c t 1).div (power M c) (div_ne_zero hp (by norm_num))
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℂ) ≠ 0),innerRow_sum] at h
  exact h

/-- The power and response are characterized by physical limits alone. -/
theorem measured (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hρ : 0 ≤ ρ)
    (hi : ∀ i, Asym M (c i) (bd i)) :
    ∃ (R : ℝ) (g : ℝ → ℂ) (a : ℂ), 0 < R ∧
      Tendsto (fun s => Wightman M c s s 0) atTop (𝓝 (↑R/2 : ℂ)) ∧
      (∀ t, Tendsto (fun s => Wightman M c s t 1 / Wightman M c s s 0) atTop (𝓝 (g t))) ∧
      Tendsto (sample (mu 1 m ρ) g) atTop (𝓝 a) ∧
      ‖a‖^2 * R = Signals.C (mu 1 m ρ) ρ := by
  obtain ⟨ha,hp,hc⟩ := M.readout c hm hρ hi
  exact ⟨mass (row c 0), M.mixedSignal c, coef c 2, hp, power M c, normalized M c hm hi, ha, hc⟩

/-! ## Normalization check on the entire number basis -/

def raw (u : J → ℂ) (f : State) : State := fun n m =>
  ∑ i, (u i * ann i f n m + conj (u i) * cre i f n m)

theorem raw_commute (u v : J → ℂ) (f : State) (n m : ℕ) :
    raw u (raw v f) n m - raw v (raw u f) n m =
      (innerRow u v - innerRow v u)*f n m := by
  have h₀ := congrFun (congrFun (ladder 0 0 f) n) m
  have h₁ := congrFun (congrFun (ladder 1 1 f) n) m
  simp [raw,Fin.sum_univ_two,innerRow_sum,ann,cre,lower0,lower1,raise0,raise1] at h₀ h₁ ⊢
  linear_combination (u 0*conj (v 0)-v 0*conj (u 0))*h₀ +
    (u 1*conj (v 1)-v 1*conj (u 1))*h₁

theorem double_field (u v : J → ℂ) (f : State) (n m : ℕ) :
    field u (field v f) n m = raw u (raw v f) n m / 2 := by
  have hn : root 2 ≠ 0 := by simp [root]
  have he : root 2 * root 2 = 2 := by simpa using root_sq 2
  change raw u (field v f) n m / root 2 = _
  have hv (i j : ℕ) : field v f i j = raw v f i j / root 2 := rfl
  have hl (i : J) : ann i (field v f) n m = ann i (raw v f) n m / root 2 := by
    fin_cases i <;> simp [ann,lower0,lower1,hv,mul_div_assoc]
  have hr (i : J) : cre i (field v f) n m = cre i (raw v f) n m / root 2 := by
    fin_cases i <;> simp [cre,raise0,raise1,hv,mul_div_assoc]
  conv_lhs =>
    arg 1
    unfold raw
  simp only [hl,hr,← mul_div_assoc,← add_div,← Finset.sum_div]
  change raw u (raw v f) n m / root 2 / root 2 = _
  rw [div_div,he]

theorem field_commute (u v : J → ℂ) (f : State) :
    field u (field v f) - field v (field u f) =
      ((innerRow u v - innerRow v u)/2) • f := by
  funext n m
  rw [Pi.sub_apply,Pi.sub_apply,double_field,double_field,← sub_div,raw_commute,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]

def quad (ρ t : ℝ) : V →ₗ[ℂ] V where
  toFun x := ![x 0, x 1, scale 1 t ^ 3 * (x 2 + ρ*x 1), scale 1 t ^ 3 * x 3]
  map_add' := by intro x y; funext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro a x; funext i; fin_cases i <;> simp <;> ring

def dual (ρ t : ℝ) (j : Fin 4) : V :=
  ![ ![0,0,(scale 1 t ^ 3)⁻¹,0], ![0,0,0,(scale 1 t ^ 3)⁻¹],
    ![-1,0,0,0], ![0,-1,ρ,0] ] j

def comm (i j : Fin 4) : ℂ :=
  ![ ![0,0,1,0], ![0,0,0,1], ![-1,0,0,0], ![0,-1,0,0] ] i j

theorem quad_star (ρ t : ℝ) (x : V) : quad ρ t (star x) = star (quad ρ t x) := by
  funext i
  have hs : conj (scale 1 t) = scale 1 t := by unfold scale; rw [conj_ofReal]
  fin_cases i
  · rfl
  · rfl
  · change scale 1 t ^ 3 * (conj (x 2) + ρ * conj (x 1)) = conj (scale 1 t ^ 3 * (x 2 + ρ*x 1))
    rw [map_mul,map_pow,hs,map_add,map_mul,conj_ofReal]
  · change scale 1 t ^ 3 * conj (x 3) = conj (scale 1 t ^ 3 * x 3)
    rw [map_mul,map_pow,hs]

theorem W_dual (ρ t : ℝ) (x : V) (j : Fin 4) :
    W 1 ρ t x (dual ρ t j) = quad ρ t x j := by
  have hn := scale_ne 1 t
  fin_cases j <;> simp [W,ω,dual,quad] <;> field_simp

theorem quad_dual (ρ t : ℝ) (i j : Fin 4) :
    quad ρ t (dual ρ t j) i = -comm i j := by
  have hn := scale_ne 1 t
  fin_cases i <;> fin_cases j <;> simp [quad,dual,comm,hn]

def observable (t : ℝ) (i : Fin 4) :=
  field (fun a => quad ρ t (M.combo t (c a)) i)

/-- Equal-time CCR for the actual field operators, including the velocity shift. -/
theorem canonical_fields (hi : ∀ i, Asym M (c i) (bd i)) (t : ℝ)
    (i j : Fin 4) (f : State) :
    observable M c t i (observable M c t j f) -
    observable M c t j (observable M c t i f) = (I * comm i j) • f := by
  let e (a : J) := M.combo t (c a)
  obtain ⟨hx,hy⟩ := incoming_pair M c hi t
  have h := congrArg (fun x => quad ρ t x i) (reconstruct (e:=e) hx hy (dual ρ t j))
  simp only [map_smul,map_add,map_sub,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,
    W_dual,quad_star,Pi.star_apply,star_def,quad_dual] at h
  unfold observable
  rw [field_commute]
  congr 1
  simp only [innerRow_sum,Fin.sum_univ_two]
  unfold e at h
  linear_combination -h/2

theorem frozen_commutes (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hi : ∀ i, Asym M (c i) (bd i))
    (t : ℝ) (j : Fin 4) (f : State) :
    field (row c 0) (field (mode M c t j) f) - field (mode M c t j) (field (row c 0) f) =
      ((-I/charge 1 m ρ) * M.P t j) • f := by
  obtain ⟨hx,hy⟩ := incoming_pair M c hi t
  have h := congrFun (M.commutator c hm hx hy) j
  simp only [correlator,Pi.sub_apply, Pi.star_apply, Pi.smul_apply, Pi.add_apply,smul_eq_mul,
    star_def,map_mul,map_div₀,map_add,map_one,map_ofNat,starRingEnd_self_apply] at h
  rw [field_commute]
  congr 1
  simp only [innerRow_sum,Fin.sum_univ_two,row,mode]
  linear_combination h
