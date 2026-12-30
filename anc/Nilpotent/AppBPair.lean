import Nilpotent.AppBMatch

/-! B.1. Combine the real speed decomposition of SpeedBasis and the
conjugate-paired rotation basis of PairedBasis on *each* speed eigenspace.
The partition is by equality, so repeated rotation eigenvalues and the
zero rotation subspace require no choices of simple spectrum. -/
noncomputable section
namespace Nilpotent.AppB
open Complex Matrix Channels General
open scoped Matrix ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

private theorem diagonal_speed {G : Matrix ι ι ℝ} (hg : G.PosDef) :
    ∃ (L : Mat) (d : ι → ℝ), Lᴴ * L = 1 ∧ (∀ i j, star (L i j) = L i j) ∧ (∀ i, 0 < d i) ∧
      L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L := by
  let h := hg.isHermitian
  let P : Matrix ι ι ℝ := ↑(star h.eigenvectorUnitary)
  let d := fun i => Real.sqrt (h.eigenvalues i)
  have hu : Pᴴ * P = 1 := Unitary.coe_star_mul_self (star h.eigenvectorUnitary)
  have hp : P * G * Pᴴ = diagonal h.eigenvalues := h.conjStarAlgAut_star_eigenvectorUnitary
  have he : P * G = diagonal h.eigenvalues * P := by rw [← hp,mul_assoc,hu,mul_one]
  have hmap (X Y : Matrix ι ι ℝ) : (X*Y).map ofReal = X.map ofReal * Y.map ofReal :=
    Matrix.map_mul (f:=ofRealHom)
  refine ⟨P.map ofReal,d, ?_, by intros; simp, fun i => Real.sqrt_pos.mpr (hg.eigenvalues_pos i), ?_⟩
  · rw [← conjTranspose_map _ (by intro x; simp), ← hmap, hu,
      Matrix.map_one _ ofReal_zero ofReal_one]
  have hd : (diagonal h.eigenvalues).map ofReal = diagonal (fun i => (d i:ℂ)^2) := by
    ext i j
    by_cases e : i = j
    · subst j
      simp only [Matrix.map_apply,diagonal_apply_eq,d,← ofReal_pow,
        Real.sq_sqrt (hg.eigenvalues_pos i).le]
    simp [diagonal_apply_ne _ e]
  rw [← hmap,he,hmap,← hd]

private abbrev E (d : ι → ℝ) (s : ℝ) := {i // d i = s}
private def piece (d : ι → ℝ) (K : Mat) (s : ℝ) : Matrix (E d s) (E d s) ℂ :=
  K.submatrix Subtype.val Subtype.val
private def gather (d : ι → ℝ) (P : ∀ s, Matrix (E d s) (E d s) ℂ) : Mat :=
  Matrix.of fun i j => if h : d j = d i then P (d i) ⟨i,rfl⟩ ⟨j,h⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem inside (d : ι → ℝ) (P : ∀ s, Matrix (E d s) (E d s) ℂ)
    (s : ℝ) (i j : E d s) : gather d P i.val j.val = P s i j := by
  rcases i with ⟨i,rfl⟩
  simp [gather,j.property]

omit [DecidableEq ι] in
private theorem piece_prod (d : ι → ℝ) (R T : Mat) (s : ℝ)
    (hr : (∀ i j, d i ≠ d j → R i j = 0) ∨ (∀ i j, d i ≠ d j → T i j = 0)) :
    piece d (R*T) s = piece d R s * piece d T s := by
  ext i j
  change (∑ k, R i.val k * T k j.val) = ∑ k : E d s, R i.val k.val * T k.val j.val
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => d k = s),add_eq_left]
  apply Finset.sum_eq_zero
  intro k _
  rcases hr with hR|hT
  · rw [hR _ _ (by rw [i.property]; exact Ne.symm k.property),zero_mul]
  rw [hT _ _ (by rw [j.property]; exact k.property),mul_zero]


private theorem block_pairs (d : ι → ℝ) {K : Mat} (hk : Kᴴ = -K)
    (hr : ∀ i j, star (K i j) = K i j) :
    ∃ (P : Mat) (ν : ι → ℝ) (p : ι → ι), P * Pᴴ = 1 ∧
      (∀ i j, d i ≠ d j → P i j = 0) ∧ Function.Involutive p ∧
      (∀ i, d (p i) = d i) ∧ (∀ i, ν (p i) = -ν i) ∧
      (∀ i, P (p i) = star (P i)) ∧ Normal.block d ν (P*K*Pᴴ) := by
  let A (s : ℝ) := (piece d K s).map Complex.re
  have hsk (s : ℝ) : (A s)ᵀ = -A s := by
    ext i j
    have h := congrFun (congrFun hk i.val) j.val
    change star (K j.val i.val) = -K i.val j.val at h
    rw [hr] at h
    change (K j.val i.val).re = -(K i.val j.val).re
    rw [h,neg_re]
  have heq (s : ℝ) : (A s).map ofReal = piece d K s := by
    ext i j
    apply Complex.ext
    · rfl
    · have h := congrArg Complex.im (hr i.val j.val)
      simp only [star_def,conj_im] at h
      change (↑(K i.val j.val).re : ℂ).im = (K i.val j.val).im
      rw [ofReal_im]; linarith
  choose Q μ p₀ hu₀ hd₀ hi₀ hn₀ hr₀ using fun s => Pairing.paired_basis (hsk s)
  have hu (s) := mul_eq_one_comm.mp (hu₀ s)
  have hd (s) : Q s * piece d K s * (Q s)ᴴ = Normal.D (μ s) := by
    rw [← heq,hd₀,mul_assoc,hu,mul_one]
  let p := fun i => (p₀ (d i) ⟨i,rfl⟩).val
  have vp (s : ℝ) (i : E d s) : p i.val = (p₀ s i).val := by rcases i with ⟨i,rfl⟩; rfl
  let P := gather d Q
  let ν := fun i => μ (d i) ⟨i,rfl⟩
  have hP (i j : ι) (h : d i ≠ d j) : P i j = 0 := by simp [P,gather,h.symm]
  have hPt (i j : ι) (h : d i ≠ d j) : Pᴴ i j = 0 := by simp [hP _ _ h.symm]
  have hp (s : ℝ) : piece d P s = Q s := by ext i j; exact inside d Q s i j
  have ht (s : ℝ) : piece d Pᴴ s = (Q s)ᴴ := by rw [← hp]; rfl
  have hv (s : ℝ) (i : E d s) : ν i.val = μ s i := by rcases i with ⟨i,rfl⟩; rfl
  have same (i) : d (p i) = d i := (p₀ (d i) ⟨i,rfl⟩).property
  have hi (i) : p (p i) = i := by
    change p (p₀ (d i) ⟨i,rfl⟩).val = i
    rw [vp,hi₀ (d i) ⟨i,rfl⟩]
  have hn (i) : ν (p i) = -ν i := by
    change ν (p₀ (d i) ⟨i,rfl⟩).val = -ν i
    rw [hv,hn₀]
  have hc (i) : P (p i) = star (P i) := by
    funext j
    by_cases h : d j = d i
    · change P (p₀ (d i) ⟨i,rfl⟩).val (⟨j,h⟩ : E d (d i)).val =
        star (P (⟨i,rfl⟩ : E d (d i)).val (⟨j,h⟩ : E d (d i)).val)
      unfold P
      rw [inside,inside,hr₀]
      rfl
    simp [hP _ _ (Ne.symm h), hP _ _ (show d (p i) ≠ d j by rw [same];exact (Ne.symm h))]
  refine ⟨P,ν,p,?_,hP,hi,same,hn,hc,?_⟩
  · ext i j
    by_cases h : d i = d j
    · have he : piece d (P*Pᴴ) (d j) = 1 := by
        rw [piece_prod _ _ _ _ (.inl hP),hp,ht,hu]
      have h1 := congrFun (congrFun he ⟨i,h⟩) ⟨j,rfl⟩
      simpa [piece, Matrix.one_apply,Subtype.ext_iff] using h1
    rw [Matrix.one_apply_ne (ne_of_apply_ne d h),Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases he : d i = d k
    · rw [hPt _ _ (he ▸ h), mul_zero]
    rw [hP _ _ he,zero_mul]
  intro i j h
  have he : piece d (P*K*Pᴴ) (d j) = Normal.D (μ (d j)) := by
    rw [piece_prod _ _ _ _ (.inr hPt),piece_prod _ _ _ _ (.inl hP),hp,ht,hd]
  have h1 := congrFun (congrFun he ⟨i,h⟩) ⟨j,rfl⟩
  change (P*K*Pᴴ) i j = Normal.D (μ (d j)) ⟨i,h⟩ ⟨j,rfl⟩ at h1
  rw [h1]
  by_cases e : i = j
  · subst j
    simp [Normal.D,ν]
  rw [Normal.D,Normal.D,diagonal_apply_ne _ (by simp [e]),diagonal_apply_ne _ e]

theorem speed_pairs {A G : Matrix ι ι ℝ} (ha : Aᵀ = -A) (hg : G.PosDef) :
    ∃ (L : Mat) (d ν : ι → ℝ) (U : Mat) (p : ι → ι), Lᴴ * L = 1 ∧ (∀ i, 0 < d i) ∧
      L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L ∧
      L * A.map ofReal = U * L ∧ Normal.block d ν U ∧ Function.Involutive p ∧
      (∀ i, d (p i) = d i) ∧ (∀ i, ν (p i) = -ν i) ∧ (∀ i, L (p i) = star (L i)) := by
  obtain ⟨L,d,hu,hr,hd,hG⟩ := diagonal_speed hg
  let K : Mat := L * A.map ofReal * Lᴴ
  have hA : (A.map ofReal)ᴴ = -A.map ofReal := by
    ext i j
    have h : A j i = -A i j := congrFun (congrFun ha i) j
    simp [h]
  have hk : Kᴴ = -K := by simp [K,hA,mul_assoc]
  have hrK (i j) : star (K i j) = K i j := by
    simp only [K,Matrix.mul_apply,Matrix.conjTranspose_apply,star_sum,star_mul',
      Matrix.map_apply,hr,star_def,conj_ofReal]
  obtain ⟨P,ν,p,hp,hb,hi,same,hn,hcP,hk'⟩ := block_pairs d hk hrK
  have hcL (i) : (P*L) (p i) = star ((P*L) i) := by
    funext j
    simp only [Matrix.mul_apply,hcP,Pi.star_apply,star_sum,star_mul',hr]
  have hc : P * diagonal (fun i => (d i:ℂ)^2) = diagonal (fun i => (d i:ℂ)^2) * P := by
    ext i j
    rw [mul_diagonal,diagonal_mul]
    by_cases h : d i = d j
    · rw [h,mul_comm]
    rw [hb _ _ h,zero_mul,mul_zero]
  have hpt := mul_eq_one_comm.mp hp
  refine ⟨P*L,d,ν,P*K*Pᴴ,p,?_,hd,?_,?_,hk',hi,same,hn,hcL⟩
  · rw [conjTranspose_mul,mul_assoc,← mul_assoc Pᴴ,hpt,one_mul,hu]
  · rw [mul_assoc,hG,← mul_assoc,hc,mul_assoc]
  unfold K
  rw [mul_assoc _ Pᴴ,← mul_assoc Pᴴ,hpt,one_mul,mul_assoc P _ L,mul_assoc _ Lᴴ,
    hu,mul_one,mul_assoc]


variable {A M G : Matrix ι ι ℝ}

/-- Analytic continuation for positive arbitrary speeds in a basis paired
by conjugation. Both the incoming data and the reflection matrix are outputs. -/
theorem continuation (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : G.PosDef) :
    ∃ (v : Vacuum A M G) (p : ι → ι) (S : Mat),
      Paired v p ∧ (∀ i, v.d (p i) = v.d i) ∧
      (∀ i, ∃! x, BD v.f v.d v.ν v.L v.U i x) ∧
      (∀ i j, v.d j < v.d i → S j i = 0) ∧
      (∀ i j, v.d j = v.d i → S j i =
        ↑(Real.exp (-Real.pi * v.ν i)) * (if j = p i then 1 else 0)) ∧
      S.map star * S = 1 ∧
      (∀ z : ℂ, -I*z ∈ slitPlane → ∀ i,
        wave v.f (v.u i) (-conj z) = -∑ j, S j i • star (wave v.f (v.u j) z) ∧
        deriv (wave v.f (v.u i)) (-conj z) = ∑ j, S j i • star (deriv (wave v.f (v.u j)) z)) ∧
      (∀ y : ℝ, 0 < y → reflects (fun i => jet v.f y (v.u i)) S ∧
        (∀ c : ι → ℂ, (∑ i, c i • jet v.f y (v.u i)) = 0 → c = 0)) := by
  have hG : Gᵀ = G := by simpa using hg.isHermitian.eq
  obtain ⟨f⟩ := exists_flow A M G
  obtain ⟨L,d,ν,U,p,hl,hd,hg',ha',hu,hp,hs,hn,hr⟩ := speed_pairs ha hg
  choose u hi using fun i => (unique f ha hm hG hd hl hg' ha' hu i).exists
  let v : Vacuum A M G := ⟨f,d,ν,L,U,u,hd,hl,hg',ha',hu,hi⟩
  obtain ⟨S,he,hinv,hb⟩ := v.reflection ha hm hG
  refine ⟨v,p,S,⟨hp,hn,hr⟩,hs,v.one ha hm hG,fun i j => (hb i j).1,?_,hinv,
    fun _ hz => reflected v.f ha hm hG he hz,fun y hy =>
      ⟨stack v.f ha hm hG he hy, fun _ hz =>
        full_rank v.f ha hm hG hy (v.symplectic ha hm hG).2 hz⟩⟩
  intro i j hij
  rw [((hb i j).2 hij).1]
  have e : (L.map star * Lᴴ) j i = (L * Lᴴ) (p j) i := by
    rw [Matrix.mul_apply',Matrix.mul_apply',hr]
    rfl
  rw [mul_eq_one_comm.mp hl,Matrix.one_apply] at e
  have hiff : p j = i ↔ j = p i :=
    ⟨fun a => (hp j).symm.trans (congrArg p a),fun a => (congrArg p a).trans (hp i)⟩
  rw [if_congr hiff rfl rfl] at e
  exact congrArg (fun a => (↑(Real.exp (-Real.pi * v.ν i)):ℂ) * a) e
end Nilpotent.AppB
