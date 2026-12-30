import Nilpotent.Gap
import Nilpotent.Multifield
import Nilpotent.EigenPair
import Nilpotent.Boundary

/-! Branch and clock observables from the original matrices. All fields of
the conclusion are outputs. No asymptotic coefficient is an input. -/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter Reflection Nilpotent.General.Even
open scoped Topology ComplexConjugate
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A M G : Matrix ι ι ℝ}

structure Result (v : Vacuum A M G) (μ : ℝ) (clock heavy : V ι) where
  p : ℕ → V ι
  w : ℕ → V ι
  ε : ℝ
  a : ℝ
  c : ι → ℂ
  S : Matrix ι ι ℂ
  pos : 0 < a
  sign : ε = 1 ∨ ε = -1
  start : w 0 = (a:ℂ) • heavy
  norm : W (w 0) (star (w 0)) = -I*ε
  oscillator : Rec 1 (I*μ) (mainOp A M) (smallOp G) w
  partner : Rec 1 (-3/2) (mainOp A M) (smallOp G) p
  power : 0 < mass c
  limit : ∀ i, Tendsto (v.f.physical (v.u i)) atTop (𝓝 (c i • clock))
  read : readout (cseries (-3/2) p 0) v.u = W (p 0) clock • c
  rms : ‖W (p 0) clock‖ = (Real.sqrt (mass c))⁻¹
  unit : mass (readout (cseries (-3/2) p 0) v.u) = 1
  turn : ∀ t i, exp (-3*(t-I*Real.pi)/2) • v.f.Y (t-I*Real.pi) (v.u i) =
      -∑ j, S j i • (exp (-3*t/2) • v.f.Y t (star (v.u j)))
  triangular : v.blocks S
  involutive : S.map star * S = 1
  freeze : readout (cseries (-3/2) p 0) v.u = -T S (readout (cseries (-3/2) p 0) v.u)
  reflected : let F := cseries (I*μ) w 0
              dual F v.u ε = (-I*↑(Real.exp (-(Real.pi*μ)))) • T S (proj F v.u ε)
  difference : let F := cseries (I*μ) w 0
               mass (proj F v.u ε) - mass (dual F v.u ε) = ε
  conjugate : let F := cseries (I*μ) w 0
              let n := readout (cseries (-3/2) p 0) v.u
              innerRow n (proj F v.u ε) = star (innerRow n (dual F v.u ε))
  bound : singularShift S ≤ μ → ∀ d : ℂ,
    ‖d * innerRow (readout (cseries (-3/2) p 0) v.u) (proj (cseries (I*μ) w 0) v.u ε)‖^2 ≤
    ‖d‖^2 * (2 * Real.sinh (Real.pi * singularShift S)^2 / Real.sinh (2*Real.pi*μ))

variable [Fintype κ] [Nonempty κ]

theorem vacuum_bound (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    (v : Vacuum A M G) (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A M (b j))
    (nr : ∀ j n, ∀ x : V ι, freq 1 (s j) (n+1) • x = mainOp A M x → x = 0)
    (k : κ) (hk : s k = 3/2) (hs : ∀ j, j ≠ k → (s j).re < 3/2)
    (j : κ) {μ : ℝ} (hμ : 0 < μ) (hj : s j = I*μ)
    (simple : ∀ l r, s l = -I*μ → s r = -I*μ → l=r) :
    Nonempty (Result v μ (b k) (b j)) := by
  obtain ⟨h1,h2⟩ := v.symplectic ha hm hg
  obtain ⟨p₀,hp₀,rp,ep⟩ := clock_dual ha hm b he k hk
  obtain ⟨l,hl,_⟩ := opposite ha hm b he k
  rw [hk,← neg_div] at hl
  have nrp := nr l
  rw [hl] at nrp
  obtain ⟨p,_,_,_,hp,hr,hu⟩ := v.f.partner ha hm hg p₀ hp₀ rp ep nrp v.u h1 h2
  obtain ⟨c,hc,pc,_,read,rms⟩ := v.f.weight ha hm hg b he nr k hk hs hp v.u hu
  obtain ⟨a,ε,pa,sg,hn⟩ := heavy_basis ha hm b he j hj simple
  have nrj := nr j
  rw [hj] at nrj
  have e : (I*μ) • ((a:ℂ) • b j) = mainOp A M ((a:ℂ) • b j) := by
    rw [map_smul,← he,hj,smul_comm]
  obtain ⟨w,hw,hrec⟩ := rec_exists e nrj (smallOp G)
  rw [← hw] at hn
  obtain ⟨S,hS,inv,fr,re,df,co,bnd⟩ :=
    v.f.from_modes ha hm hg v.u h1 h2 (v.decays ha hm hg) hμ sg hrec hn hp hr hu
  exact ⟨⟨p,w,ε,a,c,S,pa,sg,hw,hn,hrec,hp,pc,hc,read,rms,hu,
    v.f.boundary ha hm hg hS,v.triangular ha hm hg hS,inv,fr,re,df,co,bnd⟩⟩

/-- Sharp finite-channel bound, with the clock and the reflected waves
constructed. The gap is a spectral restriction on the constant matrices. -/
theorem multifield (ha : Aᵀ = -A) (hm : Mᵀ=M) (g : G.PosDef)
    (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A M (b j))
    (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)
    (k : κ) (hk : s k = 3/2) (hs : ∀ j, j ≠ k → (s j).re < 3/2)
    (j : κ) {μ : ℝ} (hμ : 0 < μ) (hj : s j = I*μ)
    (simple : ∀ l r, s l = -I*μ → s r = -I*μ → l=r) :
    ∃ v : Vacuum A M G, Nonempty (Result v μ (b k) (b j)) := by
  obtain ⟨v⟩ := prepared ha hm g
  have hg : Gᵀ = G := by simpa using g.isHermitian.eq
  exact ⟨v,vacuum_bound ha hm hg v b he (gap b he h) k hk hs j hμ hj simple⟩

end Nilpotent.Channels
