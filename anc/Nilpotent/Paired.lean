import Nilpotent.PairedBasis
import Nilpotent.Bound

/-! Realization of (3.2) in a paired incoming basis, including repeated
rotation eigenvalues, and its consequences for normalized observables. -/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Reflection General.Even
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}

def Paired (v : Vacuum A M G) (p : ι → ι) : Prop :=
  Function.Involutive p ∧ (∀ i, v.ν (p i) = -v.ν i) ∧ (∀ i, v.L (p i) = star (v.L i))

theorem paired_vacuum (ha : Aᵀ = -A) (hm : Mᵀ = M) {c : ℝ} (hc : 0 < c) :
    ∃ (v : Vacuum A M (c^2 • 1)) (p : ι → ι), (∀ i, v.d i = c) ∧ Paired v p := by
  let G : Matrix ι ι ℝ := c^2 • 1
  have hg : Gᵀ = G := by simp [G]
  obtain ⟨L,ν,p,hl,he,hp,hn,hr⟩ := Pairing.paired_basis ha
  obtain ⟨f⟩ := exists_flow A M G
  let d : ι → ℝ := fun _ => c
  have hd : ∀ i, 0 < d i := fun _ => hc
  have hu : Normal.block d ν (Normal.D ν) := fun _ _ _ => rfl
  have hG : L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L := by
    have h1 : G.map ofReal = ((c:ℂ)^2) • (1:Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i=j <;> simp [G,hij]
    have h2 : diagonal (fun i => (d i:ℂ)^2) = ((c:ℂ)^2) • (1:Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i=j <;> simp [d,hij]
    rw [h1,h2,Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  choose u hi using fun i => (unique f ha hm hg hd hl hG he hu i).exists
  exact ⟨⟨f,d,ν,L,Normal.D ν,u,hd,hl,hG,he,hu,hi⟩,p,fun _ => rfl,hp,hn,hr⟩

variable {v : Vacuum A M G} {p : ι → ι}

theorem paired_S (hp : Paired v p) (hd : ∀ i j, v.d i = v.d j)
    {S : Matrix ι ι ℂ} (h : v.blocks S) : S = Circular.S p v.ν := by
  have he (i j : ι) : (v.L.map star * v.Lᴴ) j i = (if j = p i then 1 else 0) := by
    have e : (v.L.map star * v.Lᴴ) j i = (v.L * v.Lᴴ) (p j) i := by
      rw [Matrix.mul_apply',Matrix.mul_apply',hp.2.2]
      rfl
    rw [e,mul_eq_one_comm.mp v.hl,Matrix.one_apply]
    have hiff : p j = i ↔ j = p i :=
      ⟨fun a => (hp.1 j).symm.trans (congrArg p a),fun a => (congrArg p a).trans (hp.1 i)⟩
    simp [hiff]
  ext j i
  rw [((h i j).2 (hd j i)).1,he]
  simp [Circular.S,neg_mul]

theorem polarization (ha : Aᵀ = -A) (hm : Mᵀ = M) {c : ℝ} (hc : 0 < c) :
    ∃ (v : Vacuum A M (c^2 • 1)) (p : ι → ι), (∀ i, v.d i = c) ∧ Paired v p ∧
      ∀ (t : ℂ) (i : ι), exp (-3*(t-I*Real.pi)/2) • v.f.Y (t-I*Real.pi) (v.u i) =
        -(↑(Real.exp (-Real.pi * v.ν i)):ℂ) •
          (exp (-3*t/2) • v.f.Y t (star (v.u (p i)))) := by
  obtain ⟨v,p,hd,hp⟩ := paired_vacuum ha hm hc
  have hg : (c^2 • (1:Matrix ι ι ℝ))ᵀ = c^2 • 1 := by simp
  obtain ⟨S,hs,_,ht⟩ := v.reflection ha hm hg
  refine ⟨v,p,hd,hp,fun t i => ?_⟩
  rw [v.f.boundary ha hm hg hs,paired_S hp (fun i j => (hd i).trans (hd j).symm) ht]
  simp [Circular.S,ite_smul,neg_mul]

variable [Nonempty ι] {μ : ℝ} {clock heavy : V ι} (r : Result v μ clock heavy)

include r in
theorem paired_channels (hp : Paired v p) (hd : ∀ i j, v.d i = v.d j) (i : ι) :
    let F := cseries (I*μ) r.w 0
    dual F v.u r.ε i = -I * ↑(Real.exp (-(Real.pi * (μ + v.ν i)))) *
      conj (proj F v.u r.ε (p i)) := by
  have h := congrFun r.reflected i
  rw [paired_S hp hd r.triangular,Pi.smul_apply,smul_eq_mul,Circular.apply_T] at h
  dsimp only
  rw [h,mul_add,neg_add,Real.exp_add,ofReal_mul]
  ring

theorem paired_ratio (hp : Paired v p) (hd : ∀ i j, v.d i = v.d j) (i : ι)
    (h : proj (cseries (I*μ) r.w 0) v.u r.ε (p i) ≠ 0) :
    let F := cseries (I*μ) r.w 0
    ‖dual F v.u r.ε i‖ / ‖proj F v.u r.ε (p i)‖ = Real.exp (-(Real.pi * (μ + v.ν i))) := by
  dsimp only
  have e := paired_channels r hp hd i
  dsimp only at e
  rw [e,norm_mul,norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),norm_conj,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]

open Circular in
theorem paired_interference (hp : Paired v p) (hd : ∀ i j, v.d i = v.d j) (d : ℂ) :
    let n := readout (cseries (-3/2) r.p 0) v.u
    let α := proj (cseries (I*μ) r.w 0) v.u r.ε
    let β := dual (cseries (I*μ) r.w 0) v.u r.ε
    let h := Real.exp (-(Real.pi*μ))
    (∀ t, conj (Circular.component v.ν n β (conj d) (-t)) =
      I * h * (Real.exp (2*Real.pi*t) : ℂ) * Circular.component v.ν n α d t) ∧
    (∑ t ∈ sectors v.ν, (1 - I*↑(h * Real.exp (2*Real.pi*t))) * Circular.component v.ν n α d t = 0) ∧
    ‖d * innerRow n α‖^2 =
      h * ∑ t ∈ sectors v.ν, ∑ u ∈ sectors v.ν with t < u,
        (Real.exp (2*Real.pi*u) - Real.exp (2*Real.pi*t)) *
          (Circular.component v.ν n α d t * conj (Circular.component v.ν n α d u)).im := by
  have a := r.freeze
  have b := r.reflected
  dsimp only at b
  rw [paired_S hp hd r.triangular] at a b
  have h : d * innerRow (readout (cseries (-3/2) r.p 0) v.u) (proj (cseries (I*μ) r.w 0) v.u r.ε) =
      star (star d * innerRow (readout (cseries (-3/2) r.p 0) v.u)
        (dual (cseries (I*μ) r.w 0) v.u r.ε)) := by
    have k := r.conjugate
    dsimp only at k
    rw [star_mul,star_star,← k,mul_comm]
  exact ⟨Circular.opposite p v.ν hp.1 hp.2.1 a b d,signed_selection p v.ν hp.1 hp.2.1 a b h,
    signed_interference p v.ν hp.1 hp.2.1 a b h⟩

theorem paired_result {κ : Type*} [Fintype κ] [Nonempty κ]
    (ha : Aᵀ = -A) (hm : Mᵀ=M) {c : ℝ} (hc : 0 < c)
    (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A M (b j))
    (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)
    (k : κ) (hk : s k = 3/2) (hs : ∀ j, j ≠ k → (s j).re < 3/2)
    (j : κ) {μ : ℝ} (hμ : 0 < μ) (hj : s j = I*μ)
    (simple : ∀ l r, s l = -I*μ → s r = -I*μ → l=r) :
    ∃ (v : Vacuum A M (c^2 • 1)) (p : ι → ι) (r : Result v μ (b k) (b j)),
      (∀ i, v.d i = c) ∧ Paired v p ∧ r.S = Circular.S p v.ν := by
  obtain ⟨v,p,hd,hp⟩ := paired_vacuum ha hm hc
  obtain ⟨r⟩ := vacuum_bound ha hm (by simp) v b he (gap b he h) k hk hs j hμ hj simple
  exact ⟨v,p,r,hd,hp,paired_S hp (fun i j => (hd i).trans (hd j).symm) r.triangular⟩

end Nilpotent.Channels
