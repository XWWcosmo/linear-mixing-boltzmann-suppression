# Selected theorem statements

This index lists the Lean types of 112 results, grouped by appendix. See the [module guide](README.md) for source files.

[Appendix A](#appendix-a) · [Appendix B](#appendix-b) · [Appendix C](#appendix-c) · [Appendix D](#appendix-d) · [Appendix E](#appendix-e)

## Appendix A

### AppA.simple_pairing

[View proof in AppASimple.lean, line 46](Nilpotent/AppASimple.lean#L46)

```lean
Nilpotent.AppA.simple_pairing.{u_1} {ι : Type u_1} [Fintype ι] {A M : Matrix ι ι ℝ} (ha : A.transpose = -A)
  (hm : M.transpose = M) {μ : ℝ} {F : Nilpotent.General.V ι}
  (he : (Complex.I * ↑μ) • F = (Nilpotent.General.mainOp A M) F) (hn : F ≠ 0)
  (hs : Polynomial.rootMultiplicity (Complex.I * ↑μ) (↑(Nilpotent.General.mainOp A M)).charpoly = 1) :
  Nilpotent.General.W F (star F) ≠ 0
```

### AppA.simple_series

[View proof in AppASimple.lean, line 70](Nilpotent/AppASimple.lean#L70)

```lean
Nilpotent.AppA.simple_series.{u_1} {ι : Type u_1} [Fintype ι] {A M : Matrix ι ι ℝ} (ha : A.transpose = -A)
  (hm : M.transpose = M) {μ : ℝ} {F : Nilpotent.General.V ι}
  (he : (Complex.I * ↑μ) • F = (Nilpotent.General.mainOp A M) F) (hn : F ≠ 0)
  (hs : Polynomial.rootMultiplicity (Complex.I * ↑μ) (↑(Nilpotent.General.mainOp A M)).charpoly = 1) (G : Matrix ι ι ℝ)
  (nr :
    ∀ (n : ℕ) (w : Nilpotent.General.V ι),
      Nilpotent.General.Even.freq 1 (Complex.I * ↑μ) (n + 1) • w = (Nilpotent.General.mainOp A M) w → w = 0) :
  ∃ v a ε,
    v 0 = ↑a • F ∧
      0 < a ∧
        (ε = 1 ∨ ε = -1) ∧
          Nilpotent.General.Even.Rec 1 (Complex.I * ↑μ) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) v ∧
            Nilpotent.General.W (v 0) (star (v 0)) = -Complex.I * ↑ε
```

### AppA.simple_bound

[View proof in AppASimple.lean, line 82](Nilpotent/AppASimple.lean#L82)

```lean
Nilpotent.AppA.simple_bound.{u_1} {ι : Type u_1} [Fintype ι] {A M G : Matrix ι ι ℝ} (ha : A.transpose = -A)
  (hm : M.transpose = M) {μ : ℝ} {F : Nilpotent.General.V ι}
  (he : (Complex.I * ↑μ) • F = (Nilpotent.General.mainOp A M) F) (hn : F ≠ 0)
  (hs : Polynomial.rootMultiplicity (Complex.I * ↑μ) (↑(Nilpotent.General.mainOp A M)).charpoly = 1) [DecidableEq ι]
  [Nonempty ι] (hμ : 0 < μ) (hg : G.transpose = G) (b : Nilpotent.Channels.Vacuum A M G) {p : ℕ → Nilpotent.General.V ι}
  (hp : Nilpotent.General.Even.Rec 1 (-3 / 2) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) p)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) b.u) = 1)
  (nr :
    ∀ (n : ℕ) (w : Nilpotent.General.V ι),
      Nilpotent.General.Even.freq 1 (Complex.I * ↑μ) (n + 1) • w = (Nilpotent.General.mainOp A M) w → w = 0) :
  ∃ v a ε S,
    v 0 = ↑a • F ∧
      0 < a ∧
        (ε = 1 ∨ ε = -1) ∧
          Nilpotent.General.Even.Rec 1 (Complex.I * ↑μ) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) v ∧
            Nilpotent.General.W (v 0) (star (v 0)) = -Complex.I * ↑ε ∧
              Nilpotent.General.reflects (fun i => (b.f.E ha hm hg 0) (b.u i)) S ∧
                (Nilpotent.General.singularShift S ≤ μ →
                  ε = 1 ∧
                    ‖Nilpotent.Reflection.innerRow
                            (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) b.u)
                            (Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0) b.u ε)‖ ^
                        2 ≤
                      2 * Real.sinh (Real.pi * Nilpotent.General.singularShift S) ^ 2 / Real.sinh (2 * Real.pi * μ))
```

### AppA.isolated_overlap

[View proof in AppA.lean, line 69](Nilpotent/AppA.lean#L69)

```lean
Nilpotent.AppA.isolated_overlap.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A M G : Matrix ι ι ℝ}
  (f : Nilpotent.General.Flow A M G) (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G)
  (u : ι → Nilpotent.General.V ι) (hu : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hu' : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (hd : ∀ (i : ι), Filter.Tendsto (fun y => (f.E ha hm hg (-Real.log y)) (u i)) Filter.atTop (nhds 0))
  {p : ℕ → Nilpotent.General.V ι}
  (hp : Nilpotent.General.Even.Rec 1 (-3 / 2) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) p)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u) = 1)
  {μ ε : ℝ} (hμ : 0 < μ) (he : ε = 1 ∨ ε = -1) {v : ℕ → Nilpotent.General.V ι}
  (hv : Nilpotent.General.Even.Rec 1 (Complex.I * ↑μ) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) v)
  (hn : Nilpotent.General.W (v 0) (star (v 0)) = -Complex.I * ↑ε) :
  have r := Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u;
  have a := Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0) u ε;
  ∃ S,
    Nilpotent.General.reflects (fun i => (f.E ha hm hg 0) (u i)) S ∧
      (Nilpotent.General.singularShift S ≤ μ →
        ε = 1 ∧
          ‖Nilpotent.Reflection.innerRow r a‖ ^ 2 ≤
            2 * Real.sinh (Real.pi * Nilpotent.General.singularShift S) ^ 2 / Real.sinh (2 * Real.pi * μ))
```

### AppA.chord_proof

[View proof in AppAChord.lean, line 210](Nilpotent/AppAChord.lean#L210)

```lean
Nilpotent.AppA.chord_proof.{u_1} {h L : ℝ} {ι : Type u_1} [Fintype ι] (x : ι → ℝ) (n a : ι → ℂ) (hh : 0 < h)
  (h1 : h < 1) (hl : 1 < L) (hw : h ^ 2 * L < 1) (lo : ∀ (i : ι), 1 / L ≤ x i) (hi : ∀ (i : ι), x i ≤ L)
  (hn : ∑ i, ‖n i‖ ^ 2 = 1) (hm : ∑ i, x i * ‖n i‖ ^ 2 = 1) (ha : ∑ i, Nilpotent.AppA.w h (x i) * ‖a i‖ ^ 2 = 1)
  (hc : ∑ i, Nilpotent.AppA.g h (x i) * (n i * (starRingEnd ℂ) (a i)) = 0) :
  ‖∑ i, n i * (starRingEnd ℂ) (a i)‖ ^ 2 ≤ h ^ 2 * (L - 1) ^ 2 / (L * (1 - h ^ 4))
```

### AppA.sum_from_modes

[View proof in AppA.lean, line 81](Nilpotent/AppA.lean#L81)

```lean
Nilpotent.AppA.sum_from_modes.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Nonempty ι] {A M G : Matrix ι ι ℝ} (f : Nilpotent.General.Flow A M G) (ha : A.transpose = -A) (hm : M.transpose = M)
  (hg : G.transpose = G) (u : ι → Nilpotent.General.V ι) (hu : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hu' : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (hd : ∀ (i : ι), Filter.Tendsto (fun y => (f.E ha hm hg (-Real.log y)) (u i)) Filter.atTop (nhds 0))
  {p : ℕ → Nilpotent.General.V ι}
  (hp : Nilpotent.General.Even.Rec 1 (-3 / 2) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) p)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u) = 1)
  {μ ε : κ → ℝ} (hμ : ∀ (j : κ), 0 < μ j) (hi : Function.Injective μ) (he : ∀ (j : κ), ε j = 1 ∨ ε j = -1)
  {v : κ → ℕ → Nilpotent.General.V ι}
  (hv :
    ∀ (j : κ),
      Nilpotent.General.Even.Rec 1 (Complex.I * ↑(μ j)) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G)
        (v j))
  (hn : ∀ (j : κ), Nilpotent.General.W (v j 0) (star (v j 0)) = -Complex.I * ↑(ε j)) (C : Nilpotent.General.V ι)
  (full :
    ∀ (y : Nilpotent.General.V ι),
      ∃ e c a b,
        y =
          e • C +
            Nilpotent.AppA.late (Nilpotent.General.Even.cseries (-3 / 2) p 0)
              (fun j => Nilpotent.General.Even.cseries (Complex.I * ↑(μ j)) (v j) 0) c a b) :
  have r := Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u;
  have α := fun j => Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑(μ j)) (v j) 0) u (ε j);
  ∃ S,
    Nilpotent.General.reflects (fun i => (f.E ha hm hg 0) (u i)) S ∧
      S.map star * S = 1 ∧
        ∑ j, ε j * (Real.sinh (2 * Real.pi * μ j) / 2) * ‖Nilpotent.Reflection.innerRow r (α j)‖ ^ 2 =
          ∑ i, ‖Nilpotent.Reflection.coord S r i‖ ^ 2 * Real.sinh (Real.log √(Nilpotent.Reflection.x S i)) ^ 2
```

### AppA.pair_from_modes

[View proof in AppAPair.lean, line 55](Nilpotent/AppAPair.lean#L55)

```lean
Nilpotent.AppA.pair_from_modes {A M G : Matrix (Fin 2) (Fin 2) ℝ} (f : Nilpotent.General.Flow A M G)
  (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G) (u : Fin 2 → Nilpotent.General.V (Fin 2))
  (hu : ∀ (i j : Fin 2), Nilpotent.General.W (u i) (u j) = 0)
  (hu' : ∀ (i j : Fin 2), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (hd : ∀ (i : Fin 2), Filter.Tendsto (fun y => (f.E ha hm hg (-Real.log y)) (u i)) Filter.atTop (nhds 0))
  {p : ℕ → Nilpotent.General.V (Fin 2)}
  (hp : Nilpotent.General.Even.Rec 1 (-3 / 2) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) p)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u) = 1)
  {μ ε : ℝ} (hμ : 0 < μ) (he : ε = 1 ∨ ε = -1) {v : ℕ → Nilpotent.General.V (Fin 2)}
  (hv : Nilpotent.General.Even.Rec 1 (Complex.I * ↑μ) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) v)
  (hn : Nilpotent.General.W (v 0) (star (v 0)) = -Complex.I * ↑ε) (C : Nilpotent.General.V (Fin 2))
  (full :
    ∀ (w : Nilpotent.General.V (Fin 2)),
      ∃ e c a b,
        w =
          e • C +
            (c • Nilpotent.General.Even.cseries (-3 / 2) p 0 + a • Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0 +
              b • star (Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0)))
  (y : Unit → ℂ) (hy : Nilpotent.Response.form μ 0 y = ↑ε) :
  have n := Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u;
  have a := Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0) u ε;
  have b := Nilpotent.General.dual (Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0) u ε;
  ∃ S,
    Nilpotent.General.reflects (fun i => (f.E ha hm hg 0) (u i)) S ∧
      have s := √(Nilpotent.General.upper S);
      1 ≤ s ∧
        ε = 1 ∧
          Real.sinh (2 * Real.pi * μ) / 2 * ‖Nilpotent.Reflection.innerRow n a‖ ^ 2 = Real.sinh (Real.log s) ^ 2 ∧
            ‖(starRingEnd ℂ) (y ()) * Nilpotent.Reflection.innerRow n a‖ ^ 2 =
                ‖y () * Nilpotent.Reflection.innerRow n b‖ ^ 2 ∧
              ‖(starRingEnd ℂ) (y ()) * Nilpotent.Reflection.innerRow n a‖ ^ 2 =
                (s - 1 / s) ^ 2 / (2 * μ * Real.sinh (2 * Real.pi * μ))
```

### AppA.response_from_charge

[View proof in AppABridge.lean, line 58](Nilpotent/AppABridge.lean#L58)

```lean
Nilpotent.AppA.response_from_charge.{u_1} {ι : Type u_1} [Fintype ι] (ρ : ι → ℝ) {C : Matrix ι ι ℝ} {μ b : ℝ}
  {M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (ha : C.transpose = -C) {z : Nilpotent.General.V (Unit ⊕ ι)} {ε : ℝ}
  (he : (Complex.I * ↑μ) • z = (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C)) M) z)
  (hn : Nilpotent.General.W z (star z) = -Complex.I * ↑ε)
  (hq :
    (fun i => ↑(ρ i)) ⬝ᵥ Nilpotent.Channels.vector z ∘ Sum.inr =
      (↑b + Complex.I * ↑μ) * Nilpotent.Channels.vector z (Sum.inl ())) :
  Nilpotent.Response.form μ C (Nilpotent.Channels.vector z ∘ Sum.inr) = ↑ε
```

### AppA.paired_commutator

[View proof in AppAOperator.lean, line 83](Nilpotent/AppAOperator.lean#L83)

```lean
Nilpotent.AppA.paired_commutator.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] (u : ι → Nilpotent.General.V ι)
  (hx : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hy : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (x : Nilpotent.General.V ι) (f : Nilpotent.Many.State ι) :
  Nilpotent.AppA.pairedField u x (Nilpotent.AppA.pairedAdjoint u x f) -
      Nilpotent.AppA.pairedAdjoint u x (Nilpotent.AppA.pairedField u x f) =
    (Complex.I * Nilpotent.General.W (star x) x) • f
```

### AppA.operator_row_norm

[View proof in AppAOperator.lean, line 130](Nilpotent/AppAOperator.lean#L130)

```lean
Nilpotent.AppA.operator_row_norm.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] (u : ι → Nilpotent.General.V ι)
  (hx : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hy : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (F : Nilpotent.General.V ι) (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hn : Nilpotent.General.W F (star F) = -Complex.I * ↑ε) :
  Nilpotent.Reflection.mass (Nilpotent.General.proj F u ε) - Nilpotent.Reflection.mass (Nilpotent.General.dual F u ε) =
    ε
```

### AppA.bogoliubov_commutator

[View proof in AppAOperator.lean, line 145](Nilpotent/AppAOperator.lean#L145)

```lean
Nilpotent.AppA.bogoliubov_commutator.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] (u : ι → Nilpotent.General.V ι)
  (hx : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hy : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (F : Nilpotent.General.V ι) (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hn : Nilpotent.General.W F (star F) = -Complex.I * ↑ε)
  (f : Nilpotent.Many.State ι) :
  have α := Nilpotent.General.proj F u ε;
  have β := Nilpotent.General.dual F u ε;
  Nilpotent.AppA.combo α (star β) (Nilpotent.AppA.adjoint α (star β) f) -
      Nilpotent.AppA.adjoint α (star β) (Nilpotent.AppA.combo α (star β) f) =
    ↑ε • f
```

### Response.signal_from_modes

[View proof in RespFull.lean, line 11](Nilpotent/RespFull.lean#L11)

```lean
Nilpotent.Response.signal_from_modes.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {ν : Type u_3} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [Fintype ν] [Nonempty ι] {S : Matrix ι ι ℂ} {u : ι → Nilpotent.General.V ι}
  {P C : Nilpotent.General.V ι} {F : κ → Nilpotent.General.V ι} {μ ε : κ → ℝ}
  (E : Nilpotent.General.V ι ≃ₗ[ℂ] Nilpotent.General.V ι)
  (hw : ∀ (x z : Nilpotent.General.V ι), Nilpotent.General.W (E x) (E z) = -Complex.I * Nilpotent.General.W x z)
  (hμ : ∀ (j : κ), 0 < μ j)
  (hF : ∀ (j : κ), E (star (F j)) = (-Complex.I * ↑(Real.exp (-(Real.pi * μ j)))) • star (E (F j)))
  (hi : Function.Injective μ) (hnorm : ∀ (j : κ), Nilpotent.General.W (F j) (star (F j)) = -Complex.I * ↑(ε j))
  (he : ∀ (j : κ), ε j = 1 ∨ ε j = -1) (hp : star P = P) (hP : star (E P) = -E P) (hc : Nilpotent.General.W P C ≠ 0)
  (full : ∀ (w : Nilpotent.General.V ι), ∃ e c a b, w = e • C + Nilpotent.AppA.late P F c a b)
  (hu : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hu' : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (hs : Nilpotent.General.reflects (fun i => E (u i)) S) (hinv : S.map star * S = 1) {D A : Matrix ν ν ℝ}
  {y : κ → ν → ℂ} {v : ν → ℝ} {s R : ℝ} (hR : 0 < R) (hv : v ⬝ᵥ v = 1) (ha : A.transpose = -A) (hd : D.PosDef)
  (hmode : ∀ (j : κ), Nilpotent.Response.Mode D A (μ j) (y j))
  (hform : ∀ (j : κ), Nilpotent.Response.form (μ j) A (y j) = ↑(ε j)) (h : 1 ≤ s)
  (ht : ∀ (i : ι), Nilpotent.Reflection.x S i ≤ s ^ 2)
  (hn : Nilpotent.Reflection.mass (Nilpotent.General.readout P u) = 1) :
  have n := Nilpotent.General.readout P u;
  have z := fun j => Nilpotent.Reflection.innerRow n (Nilpotent.General.proj (F j) u (ε j));
  R / 2 * ∑ j, μ j * Real.sinh (2 * Real.pi * μ j) * Nilpotent.Response.signal R v (y j) (z j) ^ 2 ≤
      ∑ i, ‖Nilpotent.Reflection.coord S n i‖ ^ 2 * Real.sinh (Real.log √(Nilpotent.Reflection.x S i)) ^ 2 ∧
    ∑ i, ‖Nilpotent.Reflection.coord S n i‖ ^ 2 * Real.sinh (Real.log √(Nilpotent.Reflection.x S i)) ^ 2 ≤
      Real.sinh (Real.log s) ^ 2
```

### Response.closed_plane

[View proof in RespSum.lean, line 105](Nilpotent/RespSum.lean#L105)

```lean
Nilpotent.Response.closed_plane.{u_3} {ν : Type u_3} [Fintype ν] {ρ : ν → ℝ} {C m : Matrix ν ν ℝ} {b : ℝ}
  (h : m.mulVec ρ = b • ρ) (hc : C.mulVec ρ = 0) (a x : ℝ) :
  m.mulVec (x • ρ) = (x * b) • ρ ∧
    Nilpotent.Response.rotate ρ C (a, x • ρ) = (x * ρ ⬝ᵥ ρ / 2, (-a / 2) • ρ) ∧
      (m + Matrix.vecMulVec ρ ρ).mulVec (x • ρ) = (x * (b + ρ ⬝ᵥ ρ)) • ρ
```

### AppA.entropy_from_leading

[View proof in CheckEntropy.lean, line 43](Nilpotent/CheckEntropy.lean#L43)

```lean
Nilpotent.AppA.entropy_from_leading.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)
  (ha : C.transpose = -C) {μ ε : ℝ} {z : Nilpotent.General.V (Unit ⊕ ι)}
  (he :
    (Complex.I * ↑μ) • z =
      (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
          (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
        z)
  (hn : Nilpotent.General.W z (star z) = -Complex.I * ↑ε) :
  (fun i => ↑(ρ i)) ⬝ᵥ Nilpotent.Channels.vector z ∘ Sum.inr =
      (3 / 2 + Complex.I * ↑μ) * Nilpotent.Channels.vector z (Sum.inl ()) ∧
    Nilpotent.Response.Mode (m + Matrix.vecMulVec ρ ρ - (9 / 4) • 1) C μ (Nilpotent.Channels.vector z ∘ Sum.inr) ∧
      Nilpotent.Response.form μ C (Nilpotent.Channels.vector z ∘ Sum.inr) = ↑ε
```

### Check.two_sectors

[View proof in CheckObservable.lean, line 13](Nilpotent/CheckObservable.lean#L13)

```lean
Nilpotent.Check.two_sectors {r t : ℝ} {u v : ℂ} (hr : 0 < r) (hlt : r < t)
  (h : (1 - Complex.I * ↑r) * u + (1 - Complex.I * ↑t) * v = 0) :
  u = 0 ∧ v = 0 ∨
    u ≠ 0 ∧
      v ≠ 0 ∧
        u + v ≠ 0 ∧
          v / u = -(1 - Complex.I * ↑r) / (1 - Complex.I * ↑t) ∧
            ‖u + v‖ / ‖u‖ = (t - r) / √(1 + t ^ 2) ∧ (t - r) / √(1 + t ^ 2) < 1
```

### Check.actual_max

[View proof in CheckSaturation.lean, line 11](Nilpotent/CheckSaturation.lean#L11)

```lean
Nilpotent.Check.actual_max.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℂ}
  (hi : S.map star * S = 1) :
  1 ≤ √(Nilpotent.General.upper S) ∧
    (∀ (i : ι), Nilpotent.Reflection.x S i ≤ √(Nilpotent.General.upper S) ^ 2) ∧
      Real.log √(Nilpotent.General.upper S) = Real.pi * Nilpotent.General.singularShift S
```

### Check.positive_saturation

[View proof in CheckSaturation.lean, line 28](Nilpotent/CheckSaturation.lean#L28)

```lean
Nilpotent.Check.positive_saturation.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [Nonempty ι] {S : Matrix ι ι ℂ} {n : ι → ℂ} {μ : κ → ℝ} {z : κ → ℂ} (hi : S.map star * S = 1)
  (hn : Nilpotent.Reflection.mass n = 1) (hμ : ∀ (j : κ), 0 < μ j)
  (hsum : ∑ j, Real.sinh (2 * Real.pi * μ j) / 2 * ‖z j‖ ^ 2 = Nilpotent.Check.share S n) (j : κ)
  (heq : ‖z j‖ ^ 2 = 2 * Real.sinh (Real.pi * Nilpotent.General.singularShift S) ^ 2 / Real.sinh (2 * Real.pi * μ j)) :
  Nilpotent.Check.share S n = Real.sinh (Real.pi * Nilpotent.General.singularShift S) ^ 2 ∧ ∀ (k : κ), k ≠ j → z k = 0
```

### Check.normalized_row

[View proof in CheckSignal.lean, line 16](Nilpotent/CheckSignal.lean#L16)

```lean
Nilpotent.Check.normalized_row.{u_1} {ι : Type u_1} [Fintype ι] {A M G : Matrix ι ι ℝ}
  (f : Nilpotent.General.Flow A M G) (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G)
  {u : ι → Nilpotent.General.V ι} {e : Nilpotent.General.V ι} {c : ι → ℂ}
  (hl : ∀ (i : ι), Filter.Tendsto (f.physical (u i)) Filter.atTop (nhds (c i • e))) {p : ℕ → Nilpotent.General.V ι}
  (hp : Nilpotent.General.Even.Rec 1 (-3 / 2) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) p)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u) = 1) :
  0 < 2 * Nilpotent.Reflection.mass c ∧
    Nilpotent.Reflection.mass (Nilpotent.Check.frozenRow c) = 1 ∧
      ∃ a,
        ‖a‖ = 1 ∧
          Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) u = a • Nilpotent.Check.frozenRow c
```

### Check.phase_independent

[View proof in CheckSignal.lean, line 41](Nilpotent/CheckSignal.lean#L41)

```lean
Nilpotent.Check.phase_independent.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {a : ℂ} (ha : ‖a‖ = 1) (n α : ι → ℂ)
  (S : Matrix ι ι ℂ) :
  ‖Nilpotent.Reflection.innerRow (a • n) α‖ = ‖Nilpotent.Reflection.innerRow n α‖ ∧
    Nilpotent.Check.share S (a • n) = Nilpotent.Check.share S n
```

### Check.measured_sum

[View proof in CheckSignal.lean, line 53](Nilpotent/CheckSignal.lean#L53)

```lean
Nilpotent.Check.measured_sum.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] [DecidableEq ι]
  (ρ : ι → ℝ) (C m : Matrix ι ι ℝ) (hC : C.transpose = -C) (hm : m.transpose = m)
  (hD : (m + Matrix.vecMulVec ρ ρ - (9 / 4) • 1).PosDef) {G : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} (hg : G.transpose = G)
  (b :
    Nilpotent.Channels.Vacuum (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
      (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)) G)
  {e : Nilpotent.General.V (Unit ⊕ ι)} (hc : e.1 (Sum.inl ()) = 1) {c : Unit ⊕ ι → ℂ}
  (hl : ∀ (i : Unit ⊕ ι), Filter.Tendsto (b.f.physical (b.u i)) Filter.atTop (nhds (c i • e)))
  {p : ℕ → Nilpotent.General.V (Unit ⊕ ι)}
  (hp :
    Nilpotent.General.Even.Rec 1 (-3 / 2)
      (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
        (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
      (Nilpotent.General.smallOp G) p)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) b.u) = 1)
  {μ ε : κ → ℝ} (hμ : ∀ (j : κ), 0 < μ j) (hi : Function.Injective μ) (he : ∀ (j : κ), ε j = 1 ∨ ε j = -1)
  {v : κ → ℕ → Nilpotent.General.V (Unit ⊕ ι)}
  (hv :
    ∀ (j : κ),
      Nilpotent.General.Even.Rec 1 (Complex.I * ↑(μ j))
        (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
          (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
        (Nilpotent.General.smallOp G) (v j))
  (hn : ∀ (j : κ), Nilpotent.General.W (v j 0) (star (v j 0)) = -Complex.I * ↑(ε j))
  (F₀ : Nilpotent.General.V (Unit ⊕ ι))
  (full :
    ∀ (y : Nilpotent.General.V (Unit ⊕ ι)),
      ∃ r t a d,
        y =
          r • F₀ +
            Nilpotent.AppA.late (Nilpotent.General.Even.cseries (-3 / 2) p 0)
              (fun j => Nilpotent.General.Even.cseries (Complex.I * ↑(μ j)) (v j) 0) t a d)
  {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) :
  have α := fun j => Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑(μ j)) (v j) 0) b.u (ε j);
  have z := fun j => Nilpotent.Reflection.innerRow (Nilpotent.Check.frozenRow c) (α j);
  have y := fun j => Nilpotent.Channels.vector (v j 0) ∘ Sum.inr;
  have R := 2 * Nilpotent.Reflection.mass c;
  (∀ (i : Unit ⊕ ι), Filter.Tendsto (fun t => (b.f.physical (b.u i) t).1 (Sum.inl ())) Filter.atTop (nhds (c i))) ∧
    0 < R ∧
      (∀ (j : κ), ε j = 1) ∧
        ∃ S,
          Nilpotent.General.reflects (fun i => (b.f.E ⋯ ⋯ hg 0) (b.u i)) S ∧
            ∑ j, Real.sinh (2 * Real.pi * μ j) / 2 * ‖z j‖ ^ 2 = Nilpotent.Check.share S (Nilpotent.Check.frozenRow c) ∧
              R / 2 * ∑ j, μ j * Real.sinh (2 * Real.pi * μ j) * Nilpotent.Response.signal R w (y j) (z j) ^ 2 ≤
                  Nilpotent.Check.share S (Nilpotent.Check.frozenRow c) ∧
                Nilpotent.Check.share S (Nilpotent.Check.frozenRow c) ≤
                    Real.sinh (Real.pi * Nilpotent.General.singularShift S) ^ 2 ∧
                  ∀ (j : κ),
                    ‖z j‖ ^ 2 =
                        2 * Real.sinh (Real.pi * Nilpotent.General.singularShift S) ^ 2 /
                          Real.sinh (2 * Real.pi * μ j) →
                      ∀ (k : κ), k ≠ j → z k = 0
```

### Check.plane_of_nonzero

[View proof in CheckPlane.lean, line 92](Nilpotent/CheckPlane.lean#L92)

```lean
Nilpotent.Check.plane_of_nonzero.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (μ : ℝ)
  (C m : Matrix ι ι ℝ) (hρ : ρ ≠ 0) (ha : C.transpose = -C) (hc : C.mulVec ρ = 0) (hm : m.transpose = m)
  (hb : m.mulVec ρ = (μ ^ 2 + 9 / 4 - ρ ⬝ᵥ ρ) • ρ) :
  ∃ e r,
    e ⬝ᵥ e = 1 ∧
      0 < r ∧
        ρ = r • e ∧
          r ^ 2 = ρ ⬝ᵥ ρ ∧
            Nilpotent.Check.plane e * (Nilpotent.Check.plane e).transpose = 1 ∧
              Nilpotent.Check.plane e * Nilpotent.Action.A (Nilpotent.Model.mixing ρ C) =
                  Nilpotent.PairFamily.A r * Nilpotent.Check.plane e ∧
                Nilpotent.Check.plane e *
                    Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m) =
                  Nilpotent.PairFamily.M r μ * Nilpotent.Check.plane e
```

### Check.project_flow

[View proof in CheckProject.lean, line 49](Nilpotent/CheckProject.lean#L49)

```lean
Nilpotent.Check.project_flow.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] (P : Matrix κ ι ℝ) [Fintype κ]
  {A₁ M₁ : Matrix ι ι ℝ} {A₂ M₂ : Matrix κ κ ℝ} [DecidableEq ι] [DecidableEq κ] (f : Nilpotent.General.Flow A₁ M₁ 1)
  (g : Nilpotent.General.Flow A₂ M₂ 1) (ha₂ : A₂.transpose = -A₂) (hm₂ : M₂.transpose = M₂) (hA : P * A₁ = A₂ * P)
  (hM : P * M₁ = M₂ * P) (t : ℂ) (x : Nilpotent.General.V ι) :
  (Nilpotent.Check.project P) ((f.Y t) x) = (g.Y t) ((Nilpotent.Check.project P) x)
```

### Check.project_span

[View proof in CheckProject.lean, line 71](Nilpotent/CheckProject.lean#L71)

```lean
Nilpotent.Check.project_span.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] (P : Matrix κ ι ℝ) [Fintype κ]
  {A₁ M₁ : Matrix ι ι ℝ} {A₂ M₂ : Matrix κ κ ℝ} [DecidableEq ι] [DecidableEq κ]
  (full : Nilpotent.Channels.Vacuum A₁ M₁ 1) (small : Nilpotent.Channels.Vacuum A₂ M₂ 1) (ha₂ : A₂.transpose = -A₂)
  (hm₂ : M₂.transpose = M₂) (hA : P * A₁ = A₂ * P) (hM : P * M₁ = M₂ * P) (i : ι) :
  ∃ c, (Nilpotent.Check.project P) (full.u i) = ∑ j, c j • small.u j
```

### Check.covariance

[View proof in CheckCovariance.lean, line 43](Nilpotent/CheckCovariance.lean#L43)

```lean
Nilpotent.Check.covariance.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] (u : ι → Nilpotent.General.V ι) (v : κ → Nilpotent.General.V κ)
  (h : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (h' : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (k : ∀ (i j : κ), Nilpotent.General.W (v i) (v j) = 0)
  (k' : ∀ (i j : κ), Nilpotent.General.W (v i) (star (v j)) = if i = j then Complex.I else 0)
  (P : Nilpotent.General.V ι →ₗ[ℂ] Nilpotent.General.V κ) (Q : Nilpotent.General.V κ →ₗ[ℂ] Nilpotent.General.V ι)
  (hs : ∀ (z : Nilpotent.General.V κ), star (Q z) = Q (star z))
  (had :
    ∀ (z : Nilpotent.General.V κ) (x : Nilpotent.General.V ι),
      Nilpotent.General.W (Q z) x = Nilpotent.General.W z (P x))
  (hp : ∀ (z : Nilpotent.General.V κ), P (Q z) = z) (hspan : ∀ (i : ι), ∃ c, P (u i) = ∑ j, c j • v j)
  (L R : Nilpotent.General.V κ →ₗ[ℂ] ℂ) :
  (Nilpotent.Reflection.innerRow (fun i => L (P (u i))) fun i => R (P (u i))) =
    Nilpotent.Reflection.innerRow (fun j => L (v j)) fun j => R (v j)
```

### Check.projected_times

[View proof in CheckReduction.lean, line 41](Nilpotent/CheckReduction.lean#L41)

```lean
Nilpotent.Check.projected_times.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {A M : Matrix ι ι ℝ} {B N : Matrix κ κ ℝ} (P : Matrix κ ι ℝ) (u : Nilpotent.Channels.Vacuum A M 1)
  (v : Nilpotent.Channels.Vacuum B N 1) (ha : A.transpose = -A) (hm : M.transpose = M) (hb : B.transpose = -B)
  (hn : N.transpose = N) (hp : P * P.transpose = 1) (hA : P * A = B * P) (hM : P * M = N * P) (t s : ℝ)
  (L R : Nilpotent.General.V κ →ₗ[ℂ] ℂ) :
  (Nilpotent.Reflection.innerRow (fun i => L ((Nilpotent.Check.project P) (u.f.physical (u.u i) t))) fun i =>
      R ((Nilpotent.Check.project P) (u.f.physical (u.u i) s))) =
    Nilpotent.Reflection.innerRow (fun j => L (v.f.physical (v.u j) t)) fun j => R (v.f.physical (v.u j) s)
```

### Check.closed_pair

[View proof in CheckReduction.lean, line 57](Nilpotent/CheckReduction.lean#L57)

```lean
Nilpotent.Check.closed_pair.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) {μ : ℝ} (C m : Matrix ι ι ℝ)
  (hρ : ρ ≠ 0) (hμ : 0 < μ) (ha : C.transpose = -C) (hc : C.mulVec ρ = 0) (hm : m.transpose = m)
  (hb : m.mulVec ρ = (μ ^ 2 + 9 / 4 - ρ ⬝ᵥ ρ) • ρ)
  (u :
    Nilpotent.Channels.Vacuum (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
      (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)) 1) :
  ∃ e r v,
    e ⬝ᵥ e = 1 ∧
      0 < r ∧
        ρ = r • e ∧
          Nonempty (Nilpotent.Channels.Result v μ (Nilpotent.PairFamily.mode r μ 0) (Nilpotent.PairFamily.mode r μ 2)) ∧
            (∀ (L R : Nilpotent.General.V (Fin 2) →ₗ[ℂ] ℂ),
                (Nilpotent.Reflection.innerRow
                    (fun i => L ((Nilpotent.Check.project (Nilpotent.Check.plane e)) (u.u i))) fun i =>
                    R ((Nilpotent.Check.project (Nilpotent.Check.plane e)) (u.u i))) =
                  Nilpotent.Reflection.innerRow (fun j => L (v.u j)) fun j => R (v.u j)) ∧
              ∀ (t s : ℝ) (L R : Nilpotent.General.V (Fin 2) →ₗ[ℂ] ℂ),
                (Nilpotent.Reflection.innerRow
                    (fun i => L ((Nilpotent.Check.project (Nilpotent.Check.plane e)) (u.f.physical (u.u i) t))) fun i =>
                    R ((Nilpotent.Check.project (Nilpotent.Check.plane e)) (u.f.physical (u.u i) s))) =
                  Nilpotent.Reflection.innerRow (fun j => L (v.f.physical (v.u j) t)) fun j =>
                    R (v.f.physical (v.u j) s)
```

### Check.pair_exact_general

[View proof in CheckPair.lean, line 61](Nilpotent/CheckPair.lean#L61)

```lean
Nilpotent.Check.pair_exact_general {ρ μ : ℝ} (hμ : 0 < μ) {G : Nilpotent.PairFamily.Mat}
  {v : Nilpotent.Channels.Vacuum (Nilpotent.PairFamily.A ρ) (Nilpotent.PairFamily.M ρ μ) G}
  (r : Nilpotent.Channels.Result v μ (Nilpotent.PairFamily.mode ρ μ 0) (Nilpotent.PairFamily.mode ρ μ 2)) :
  ‖Nilpotent.Reflection.innerRow (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) r.p 0) v.u)
          (Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) r.w 0) v.u r.ε)‖ ^
      2 =
    2 * Real.sinh (Real.pi * Nilpotent.General.singularShift r.S) ^ 2 / Real.sinh (2 * Real.pi * μ)
```

### Check.pair_exact

[View proof in CheckPair.lean, line 70](Nilpotent/CheckPair.lean#L70)

```lean
Nilpotent.Check.pair_exact {ρ μ : ℝ} (hμ : 0 < μ)
  {v : Nilpotent.Channels.Vacuum (Nilpotent.PairFamily.A ρ) (Nilpotent.PairFamily.M ρ μ) 1}
  (r : Nilpotent.Channels.Result v μ (Nilpotent.PairFamily.mode ρ μ 0) (Nilpotent.PairFamily.mode ρ μ 2)) :
  ‖Nilpotent.Reflection.innerRow (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) r.p 0) v.u)
          (Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) r.w 0) v.u r.ε)‖ ^
      2 =
    2 * Real.sinh (Real.pi * Nilpotent.General.singularShift r.S) ^ 2 / Real.sinh (2 * Real.pi * μ)
```

### Check.block_saturation

[View proof in CheckBlock.lean, line 15](Nilpotent/CheckBlock.lean#L15)

```lean
Nilpotent.Check.block_saturation.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) {μ : ℝ}
  (C m : Matrix ι ι ℝ) (hρ : ρ ≠ 0) (hμ : 0 < μ) (ha : C.transpose = -C) (hc : C.mulVec ρ = 0) (hm : m.transpose = m)
  (hb : m.mulVec ρ = (μ ^ 2 + 9 / 4 - ρ ⬝ᵥ ρ) • ρ)
  (u :
    Nilpotent.Channels.Vacuum (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
      (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)) 1) :
  ∃ e r v b S,
    e ⬝ᵥ e = 1 ∧
      0 < r ∧
        ρ = r • e ∧
          Nilpotent.General.reflects (fun i => (u.f.E ⋯ ⋯ ⋯ 0) (u.u i)) S ∧
            have cols := fun i => (Nilpotent.Check.project (Nilpotent.Check.plane e)) (u.u i);
            have n := fun i => Nilpotent.General.W (Nilpotent.General.Even.cseries (-3 / 2) b.p 0) (cols i);
            have a := fun i =>
              Nilpotent.General.W (Nilpotent.General.Even.cseries (Complex.I * ↑μ) b.w 0) (cols i) /
                (-Complex.I * ↑b.ε);
            have s := √(Nilpotent.General.upper b.S);
            Nilpotent.Reflection.mass n = 1 ∧
              2 * ‖(b.w 0).1 1 * Nilpotent.Reflection.innerRow n a‖ ^ 2 =
                  (s - 1 / s) ^ 2 / (2 * μ * Real.sinh (2 * Real.pi * μ)) ∧
                (‖Nilpotent.Reflection.innerRow n a‖ ^ 2 =
                    2 * Real.sinh (Real.pi * Nilpotent.General.singularShift S) ^ 2 / Real.sinh (2 * Real.pi * μ) ↔
                  s = √(Nilpotent.General.upper S))
```

### Interference.sectors

[View proof in Interference.lean, line 125](Nilpotent/Interference.lean#L125)

```lean
Nilpotent.Interference.sectors.{u_2} {ι : Type u_2} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} {n α β : ι → ℂ}
  {d : ℂ} {h : ℝ} (hf : n = -Nilpotent.Reflection.T S n) (hb : β = (-Complex.I * ↑h) • Nilpotent.Reflection.T S α)
  (hp : d * Nilpotent.Reflection.innerRow n α = star (star d * Nilpotent.Reflection.innerRow n β)) :
  ‖d * Nilpotent.Reflection.innerRow n α‖ ^ 2 =
    h *
      ∑ t ∈ Nilpotent.Interference.values S,
        ∑ u ∈ Nilpotent.Interference.values S with t < u,
          (u - t) *
            (Nilpotent.Interference.sector S n α d t * (starRingEnd ℂ) (Nilpotent.Interference.sector S n α d u)).im
```

### Interference.interference

[View proof in Interference.lean, line 31](Nilpotent/Interference.lean#L31)

```lean
Nilpotent.Interference.interference.{u_1} {κ : Type u_1} [LinearOrder κ] (s : Finset κ) (r : κ → ℝ) (z : κ → ℂ)
  (h : ∑ i ∈ s, (1 - Complex.I * ↑(r i)) * z i = 0) :
  ‖∑ i ∈ s, z i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s with i < j, (r j - r i) * (z i * (starRingEnd ℂ) (z j)).im
```

### AppA.generalized_orthogonal

[View proof in AppASimple.lean, line 19](Nilpotent/AppASimple.lean#L19)

```lean
Nilpotent.AppA.generalized_orthogonal.{u_1} {ι : Type u_1} [Fintype ι] {A M : Matrix ι ι ℝ} (ha : A.transpose = -A)
  (hm : M.transpose = M) {μ : ℝ} {F : Nilpotent.General.V ι}
  (he : (Complex.I * ↑μ) • F = (Nilpotent.General.mainOp A M) F) {z : ℂ} (hz : z ≠ Complex.I * ↑μ)
  {y : Nilpotent.General.V ι} (hy : y ∈ Module.End.maxGenEigenspace (↑(Nilpotent.General.mainOp A M)) z) :
  Nilpotent.General.W (star F) y = 0
```

### AppA.endpoint_cauchy

[View proof in AppAChord.lean, line 252](Nilpotent/AppAChord.lean#L252)

```lean
Nilpotent.AppA.endpoint_cauchy.{u_1} {h L : ℝ} {ι : Type u_1} [Fintype ι] (x : ι → ℝ) (n a : ι → ℂ) (hw : h ^ 2 * L = 1)
  (hi : ∀ (i : ι), x i ≤ L) (hn : ∑ i, ‖n i‖ ^ 2 = 1) (hm : ∑ i, x i * ‖n i‖ ^ 2 = 1)
  (ha : ∑ i, Nilpotent.AppA.w h (x i) * ‖a i‖ ^ 2 = 1)
  (hc : ∑ i, Nilpotent.AppA.g h (x i) * (n i * (starRingEnd ℂ) (a i)) = 0) :
  ‖∑ i, n i * (starRingEnd ℂ) (a i)‖ ^ 2 ≤ (1 - h ^ 2) / (1 + h ^ 2)
```

### AppA.positive_curvature

[View proof in AppAChord.lean, line 300](Nilpotent/AppAChord.lean#L300)

```lean
Nilpotent.AppA.positive_curvature {h L : ℝ} (h0 : h ≠ 0) (hl : 1 < L) (hw : h ^ 2 * L < 1) (t : ℂ)
  (ht : IsLeast (Set.range (Nilpotent.AppA.chord_cost h L)) (Nilpotent.AppA.chord_cost h L t)) :
  0 < Nilpotent.AppA.curvature h t
```

### AppA.projection_bound

[View proof in AppANorm.lean, line 81](Nilpotent/AppANorm.lean#L81)

```lean
Nilpotent.AppA.projection_bound.{u_1} {ι : Type u_1} [Fintype ι] {A M : Matrix ι ι ℝ} {μ ε ξ : ℝ}
  (ha : A.transpose = -A) (ht : IsGreatest (Nilpotent.AppA.rotSpectrum A) ξ) (hg : ξ < μ) {z : Nilpotent.General.V ι}
  (he : (Complex.I * ↑μ) • z = (Nilpotent.General.mainOp A M) z) (hn : Nilpotent.General.W z (star z) = -Complex.I * ↑ε)
  (hε : ε = 1 ∨ ε = -1) {v : ι → ℂ} (hv : Nilpotent.Reflection.mass v = 1) :
  ε = 1 ∧
    ‖Nilpotent.Reflection.innerRow v (Nilpotent.Channels.vector z)‖ ^ 2 ≤
        Nilpotent.Reflection.mass (Nilpotent.Channels.vector z) ∧
      Nilpotent.Reflection.mass (Nilpotent.Channels.vector z) ≤ 1 / (μ - ξ)
```

### Response.saturation_iff

[View proof in RespSum.lean, line 88](Nilpotent/RespSum.lean#L88)

```lean
Nilpotent.Response.saturation_iff {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
  Real.sinh (Real.log t) ^ 2 = Real.sinh (Real.log s) ^ 2 ↔ t = s
```

### Response.physical

[View proof in RespMode.lean, line 66](Nilpotent/RespMode.lean#L66)

```lean
Nilpotent.Response.physical.{u_1} {ι : Type u_1} [Fintype ι] {A D : Matrix ι ι ℝ} {μ : ℝ} (ha : A.transpose = -A)
  (hd : D.PosDef) (hμ : 0 < μ) {y : ι → ℂ} (h : Nilpotent.Response.Mode D A μ y)
  (hn : Nilpotent.Response.form μ A y = 1 ∨ Nilpotent.Response.form μ A y = -1) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
  Nilpotent.Response.form μ A y = 1 ∧ ‖(fun i => ↑(v i)) ⬝ᵥ y‖ ^ 2 ≤ 1 / μ
```


## Appendix B

### Volterra.from_ode

[View proof in AppBRay.lean, line 35](Nilpotent/AppBRay.lean#L35)

```lean
Nilpotent.Volterra.from_ode.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : ℂ → E →L[ℂ] E} {C r : ℝ} {z : ℂ} {w : ℂ → E} {q : ℝ → E} {v : E} (h : Nilpotent.Volterra.Potential V C r)
  (hz : z ∈ Nilpotent.Volterra.sector r)
  (hw : ∀ t ≥ 1, HasDerivAt (fun s => w (Nilpotent.Volterra.ray z s)) (z • q t) t)
  (hq :
    ∀ t ≥ 1,
      HasDerivAt q ((-2 * Complex.I * z) • q t - z • (V (Nilpotent.Volterra.ray z t)) (w (Nilpotent.Volterra.ray z t)))
        t)
  (tw : Filter.Tendsto (fun s => w (Nilpotent.Volterra.ray z s)) Filter.atTop (nhds v))
  (tq : Filter.Tendsto q Filter.atTop (nhds 0)) : w z = v + Nilpotent.Volterra.K V w z
```

### Volterra.full_reflection

[View proof in VolterraFlip.lean, line 90](Nilpotent/VolterraFlip.lean#L90)

```lean
Nilpotent.Volterra.full_reflection.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {a : ι → ℝ} {p : ι → ι}
  (hp : ∀ (i : ι), a (p i) = -a i) (hi : Function.Involutive p) {M : Nilpotent.Volterra.Op ι}
  (hm : ∀ (w : Nilpotent.Volterra.Space ι), (Nilpotent.Volterra.bar p) (M w) = M ((Nilpotent.Volterra.bar p) w)) (i : ι)
  {x : ℝ} (hx : Nilpotent.Volterra.size a M < x) :
  Nilpotent.Volterra.full a M (Pi.single i 1) (-↑x) =
    -↑(Real.exp (-(Real.pi * a i))) • (Nilpotent.Volterra.bar p) (Nilpotent.Volterra.full a M (Pi.single (p i) 1) ↑x)
```

### Volterra.real_exterior

[View proof in VolterraReal.lean, line 45](Nilpotent/VolterraReal.lean#L45)

```lean
Nilpotent.Volterra.real_exterior.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
  (ha : A.transpose = -A) (M : Matrix ι ι ℝ) :
  ∃ L a p,
    L.conjTranspose * L = 1 ∧
      L * A.map Complex.ofReal = Nilpotent.Normal.D a * L ∧
        Function.Involutive p ∧
          (∀ (i : ι), a (p i) = -a i) ∧
            (∀ (i : ι), L (p i) = star (L i)) ∧
              ∀ (i : ι) (x : ℝ),
                Nilpotent.Volterra.size a (Nilpotent.Volterra.massOp L M) < x →
                  Nilpotent.Volterra.physical L a M i (-↑x) =
                    -↑(Real.exp (-(Real.pi * a i))) • star (Nilpotent.Volterra.physical L a M (p i) ↑x)
```

### AppB.physical_solution

[View proof in AppBIdentify.lean, line 46](Nilpotent/AppBIdentify.lean#L46)

```lean
Nilpotent.AppB.physical_solution.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}
  (f : Nilpotent.General.Flow A M 1) {x : Nilpotent.General.V ι} {L : Matrix ι ι ℂ} {a : ι → ℝ} {i : ι}
  (ha : L * A.map Complex.ofReal = Nilpotent.Normal.D a * L) (hl : L.conjTranspose * L = 1)
  (hd : Nilpotent.Channels.BD f (fun x => 1) a L (Nilpotent.Normal.D a) i x) {s : ℝ}
  (hs : Nilpotent.Volterra.size a (Nilpotent.Volterra.massOp L (Nilpotent.AppB.turnMass M)) < s) :
  Nilpotent.Volterra.full a (Nilpotent.Volterra.massOp L (Nilpotent.AppB.turnMass M)) (Pi.single i 1) ↑s =
    ↑√2 • L.mulVec (Nilpotent.AppB.wave f x ↑s)
```

### AppB.continuation

[View proof in AppBPair.lean, line 175](Nilpotent/AppBPair.lean#L175)

```lean
Nilpotent.AppB.continuation.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}
  (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.PosDef) :
  ∃ v p S,
    Nilpotent.Channels.Paired v p ∧
      (∀ (i : ι), v.d (p i) = v.d i) ∧
        (∀ (i : ι), ∃! x, Nilpotent.Channels.BD v.f v.d v.ν v.L v.U i x) ∧
          (∀ (i j : ι), v.d j < v.d i → S j i = 0) ∧
            (∀ (i j : ι), v.d j = v.d i → S j i = ↑(Real.exp (-Real.pi * v.ν i)) * if j = p i then 1 else 0) ∧
              S.map star * S = 1 ∧
                (∀ (z : ℂ),
                    -Complex.I * z ∈ Complex.slitPlane →
                      ∀ (i : ι),
                        Nilpotent.AppB.wave v.f (v.u i) (-(starRingEnd ℂ) z) =
                            -∑ j, S j i • star (Nilpotent.AppB.wave v.f (v.u j) z) ∧
                          deriv (Nilpotent.AppB.wave v.f (v.u i)) (-(starRingEnd ℂ) z) =
                            ∑ j, S j i • star (deriv (Nilpotent.AppB.wave v.f (v.u j)) z)) ∧
                  ∀ (y : ℝ),
                    0 < y →
                      Nilpotent.General.reflects (fun i => (Nilpotent.AppB.jet v.f y) (v.u i)) S ∧
                        ∀ (c : ι → ℂ), ∑ i, c i • (Nilpotent.AppB.jet v.f y) (v.u i) = 0 → c = 0
```

### AppB.inverse_formula

[View proof in AppBMatch.lean, line 86](Nilpotent/AppBMatch.lean#L86)

```lean
Nilpotent.AppB.inverse_formula.{u_1} {ι : Type u_1} [Fintype ι] {A M G : Matrix ι ι ℝ}
  (f : Nilpotent.General.Flow A M G) (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G)
  {u : ι → Nilpotent.General.V ι} {S : Matrix ι ι ℂ} {y : ℝ} [DecidableEq ι]
  (h : Nilpotent.General.reflects (fun i => (f.E ha hm hg 0) (u i)) S) (hy : 0 < y)
  (hinv : IsUnit ((Nilpotent.AppB.fields f u y).map star).det) :
  S = -((Nilpotent.AppB.fields f u y).map star)⁻¹ * Nilpotent.AppB.fields f u y
```

### AppB.decay_iff_span

[View proof in AppBDecay.lean, line 16](Nilpotent/AppBDecay.lean#L16)

```lean
Nilpotent.AppB.decay_iff_span.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}
  (v : Nilpotent.Channels.Vacuum A M G) (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G)
  (x : Nilpotent.General.V ι) :
  Filter.Tendsto (fun y => v.f.q x (↑y * Complex.I)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun y => v.f.r x (↑y * Complex.I)) Filter.atTop (nhds 0) ↔
    ∃ c, x = ∑ i, c i • v.u i
```

### AppB.negative_wave

[View proof in AppBDecay.lean, line 147](Nilpotent/AppBDecay.lean#L147)

```lean
Nilpotent.AppB.negative_wave.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}
  (v : Nilpotent.Channels.Vacuum A M G) (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G) (i : ι) :
  ∃ x,
    Nilpotent.Normal.asym (Nilpotent.Channels.signed v.d) (v.ν ∘ Nilpotent.Channels.idx) (Nilpotent.Channels.B v.d v.U)
        (fun z => (Nilpotent.Channels.X v.f v.d v.L z) x) (Pi.single (Sum.inr i) 1) ∧
      Filter.Tendsto (fun y => ‖(Nilpotent.Channels.X v.f v.d v.L (↑y * Complex.I)) x‖) Filter.atTop Filter.atTop
```

### AppB.connection

[View proof in AppBDecay.lean, line 125](Nilpotent/AppBDecay.lean#L125)

```lean
Nilpotent.AppB.connection.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {d ν : ι → ℝ} {B C : Matrix ι ι ℂ}
  {X : ℂ → ι → ℂ} {p : ι → ℂ} {c : ℝ} (he : Nilpotent.Normal.Estimate d ν B C X) (hp : Nilpotent.Normal.asym d ν B X p)
  (hs : ∀ (i : ι), d i ≠ c → p i = 0) :
  ∃ m,
    Filter.Tendsto (fun t => Nilpotent.Normal.Y d ν B 0 X ↑t) Filter.atBot (nhds m) ∧
      (∀ (i : ι), d i ≤ c → m i = p i) ∧
        ∀ (h : ℝ),
          Nilpotent.Normal.radius d B ≤ h →
            Real.pi * Nilpotent.Normal.control d ν B C 0 / h < 1 →
              ∀ (i : ι),
                ‖m i - p i‖ ≤
                  Real.exp (-((c - d i) * h)) *
                    (Real.pi * Nilpotent.Normal.control d ν B C 0 / h /
                        (1 - Real.pi * Nilpotent.Normal.control d ν B C 0 / h) *
                      ‖p‖)
```

### AppB.finite_matching

[View proof in AppBCheck.lean, line 24](Nilpotent/AppBCheck.lean#L24)

```lean
Nilpotent.AppB.finite_matching :
  ∃ v r κ,
    v.d = Nilpotent.AppB.speeds ∧
      v.ν = 0 ∧
        v.L = 1 ∧
          r.S 1 0 = Complex.I * ↑κ ∧
            r.S 0 1 = 0 ∧
              ‖r.S 0 1‖ < 10⁻¹ ^ 10 ∧
                have n := Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) r.p 0) v.u;
                have a := Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑2) r.w 0) v.u r.ε;
                2 * ‖(r.w 0).1 1 * Nilpotent.Reflection.innerRow n a‖ ^ 2 =
                  ‖r.S 1 0‖ ^ 2 / (4 * Real.sinh (4 * Real.pi))
```

### AppB.local_basis

[View proof in AppBFrame.lean, line 88](Nilpotent/AppBFrame.lean#L88)

```lean
Nilpotent.AppB.local_basis.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A M G₀ : Matrix ι ι ℝ}
  {G : ℕ → Matrix ι ι ℝ} {v₀ : Nilpotent.Channels.Vacuum A M G₀} {v : (n : ℕ) → Nilpotent.Channels.Vacuum A M (G n)}
  (ha : A.transpose = -A) (hm : M.transpose = M) (hg₀ : G₀.transpose = G₀) (hg : ∀ (n : ℕ), (G n).transpose = G n)
  (h₀ : G₀.PosDef) (ht : Filter.Tendsto G Filter.atTop (nhds G₀)) :
  have b := fun n i => Nilpotent.AppB.project (v n).u (v₀.u i);
  Filter.Tendsto b Filter.atTop (nhds v₀.u) ∧
    ∀ᶠ (n : ℕ) in Filter.atTop,
      LinearIndependent ℂ (b n) ∧ Submodule.span ℂ (Set.range (b n)) = Submodule.span ℂ (Set.range (v n).u)
```

### AppB.weighted_estimate

[View proof in AppBKernel.lean, line 43](Nilpotent/AppBKernel.lean#L43)

```lean
Nilpotent.AppB.weighted_estimate.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {c Y B C : ℝ}
  (hc : 0 < c) (hY : 0 < Y) (hB : 0 ≤ B) (hC : 0 ≤ C) (y : ℝ) (g : ℝ → E)
  (hg : ∀ t ≥ Y, ‖g t‖ ≤ C / t * Real.exp (-c * |y - t|) * (B * Real.exp (-(c / 2) * (t - Y)))) :
  Real.exp (c / 2 * (y - Y)) * ‖∫ (t : ℝ) in Set.Ici Y, g t‖ ≤ 4 * C / (c * Y) * B
```

### AppB.ordered_limit

[View proof in AppBCollision.lean, line 58](Nilpotent/AppBCollision.lean#L58)

```lean
Nilpotent.AppB.ordered_limit.{u_1} {ι : Type u_1} [Fintype ι] {k : ℕ} [DecidableEq ι] {A M G₀ : Matrix ι ι ℝ}
  {G : ℕ → Matrix ι ι ℝ} {v₀ : Nilpotent.Channels.Vacuum A M G₀} {v : (n : ℕ) → Nilpotent.Channels.Vacuum A M (G n)}
  (ha : A.transpose = -A) (hm : M.transpose = M) (hg₀ : G₀.transpose = G₀) (hg : ∀ (n : ℕ), (G n).transpose = G n)
  (h₀ : G₀.PosDef) (ht : Filter.Tendsto G Filter.atTop (nhds G₀)) {S : ℕ → Matrix ι ι ℂ} {S₀ : Matrix ι ι ℂ}
  (hs : ∀ (n : ℕ), Nilpotent.General.reflects (fun i => ((v n).f.E ha hm ⋯ 0) ((v n).u i)) (S n))
  (hs₀ : Nilpotent.General.reflects (fun i => (v₀.f.E ha hm hg₀ 0) (v₀.u i)) S₀) (hk : 0 < k)
  (hn : k ≤ Fintype.card ι) :
  Filter.Tendsto (fun n => Nilpotent.AppB.singular (S n) hk hn) Filter.atTop (nhds (Nilpotent.AppB.singular S₀ hk hn))
```

### Check.nonzero_near

[View proof in CheckConversion.lean, line 30](Nilpotent/CheckConversion.lean#L30)

```lean
Nilpotent.Check.nonzero_near {ρ μ : ℝ} (hρ : ρ ≠ 0) (hμ : 0 < μ) (d : ℕ → Fin 2 → ℝ)
  (hd : ∀ (n : ℕ) (i : Fin 2), 0 < d n i) (hlt : ∀ (n : ℕ), d n 0 < d n 1) {c : ℝ} (hc : 0 < c)
  (ht : Filter.Tendsto d Filter.atTop (nhds fun x => c)) :
  ∃ v r κ,
    (∀ (n : ℕ), (v n).d = d n ∧ (v n).ν = 0 ∧ (r n).S = Nilpotent.Toy.S (κ n)) ∧
      Filter.Tendsto (fun n => |κ n|) Filter.atTop (nhds (2 * Real.sinh (Real.pi * |ρ| / 2))) ∧
        ∀ᶠ (n : ℕ) in Filter.atTop,
          κ n ≠ 0 ∧
            have a :=
              Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) (r n).w 0) (v n).u (r n).ε;
            have x := Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) (r n).p 0) (v n).u;
            0 < 2 * ‖((r n).w 0).1 1 * Nilpotent.Reflection.innerRow x a‖ ^ 2
```

### Toy.collision

[View proof in ToyLimit.lean, line 125](Nilpotent/ToyLimit.lean#L125)

```lean
Nilpotent.Toy.collision (ρ : ℝ) {M : Matrix (Fin 2) (Fin 2) ℝ} (hm : M.transpose = M) (d : ℕ → Fin 2 → ℝ)
  (hd : ∀ (n : ℕ) (i : Fin 2), 0 < d n i) (hlt : ∀ (n : ℕ), d n 0 < d n 1) {c : ℝ} (hc : 0 < c)
  (ht : Filter.Tendsto d Filter.atTop (nhds fun x => c)) :
  ∃ v κ,
    (∀ (n : ℕ),
        (v n).d = d n ∧
          (v n).ν = 0 ∧
            (v n).L = 1 ∧
              Nilpotent.General.reflects (fun i => ((v n).f.E ⋯ hm ⋯ 0) ((v n).u i)) (Nilpotent.Toy.S (κ n))) ∧
      Filter.Tendsto (fun n => |κ n|) Filter.atTop (nhds (2 * Real.sinh (Real.pi * |ρ| / 2)))
```

### Toy.unequal

[View proof in Saturation.lean, line 65](Nilpotent/Saturation.lean#L65)

```lean
Nilpotent.Toy.unequal (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (d : Fin 2 → ℝ) (hd : ∀ (i : Fin 2), 0 < d i) (hlt : d 0 < d 1) :
  ∃ v r κ,
    v.d = d ∧
      v.ν = 0 ∧
        v.L = 1 ∧
          r.S = Nilpotent.Toy.S κ ∧
            have n := Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) r.p 0) v.u;
            have a := Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) r.w 0) v.u r.ε;
            2 * ‖(r.w 0).1 1 * Nilpotent.Reflection.innerRow n a‖ ^ 2 = κ ^ 2 / (2 * μ * Real.sinh (2 * Real.pi * μ))
```

### AppB.factored_ode

[View proof in AppBMode.lean, line 70](Nilpotent/AppBMode.lean#L70)

```lean
Nilpotent.AppB.factored_ode.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}
  (f : Nilpotent.General.Flow A M 1) (x : Nilpotent.General.V ι) {L : Matrix ι ι ℂ} {a : ι → ℝ}
  (ha : L * A.map Complex.ofReal = Nilpotent.Normal.D a * L) (hl : L.conjTranspose * L = 1) {z : ℂ}
  (hz : z ∈ Complex.slitPlane) (hz' : -Complex.I * z ∈ Complex.slitPlane) :
  HasDerivAt (Nilpotent.AppB.w f x L a) (Nilpotent.AppB.w' f x L a z) z ∧
    HasDerivAt (Nilpotent.AppB.w' f x L a)
      ((-2 * Complex.I) • Nilpotent.AppB.w' f x L a z -
        (Nilpotent.Volterra.potential a (Nilpotent.Volterra.massOp L (Nilpotent.AppB.turnMass M)) z)
          (Nilpotent.AppB.w f x L a z))
      z
```

### AppB.boundary

[View proof in AppBInput.lean, line 43](Nilpotent/AppBInput.lean#L43)

```lean
Nilpotent.AppB.boundary.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}
  (f : Nilpotent.General.Flow A M 1) {x : Nilpotent.General.V ι} {L : Matrix ι ι ℂ} {a : ι → ℝ} {i : ι}
  (hd : Nilpotent.Channels.BD f (fun x => 1) a L (Nilpotent.Normal.D a) i x) :
  Filter.Tendsto (fun t => Nilpotent.AppB.w f x L a ↑t) Filter.atTop (nhds (Pi.single i 1)) ∧
    Filter.Tendsto (fun t => Nilpotent.AppB.w' f x L a ↑t) Filter.atTop (nhds 0)
```

### Volterra.unique

[View proof in VolterraSeries.lean, line 104](Nilpotent/VolterraSeries.lean#L104)

```lean
Nilpotent.Volterra.unique.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ℂ → E →L[ℂ] E} {C r : ℝ}
  (v : E) (h : Nilpotent.Volterra.Potential V C r) {f g : ℂ → E} {B D : ℝ}
  (hf : ContinuousOn f (Nilpotent.Volterra.sector r)) (hg : ContinuousOn g (Nilpotent.Volterra.sector r))
  (bf : ∀ z ∈ Nilpotent.Volterra.sector r, ‖f z‖ ≤ B) (bg : ∀ z ∈ Nilpotent.Volterra.sector r, ‖g z‖ ≤ D)
  (pf : ∀ z ∈ Nilpotent.Volterra.sector r, f z = v + Nilpotent.Volterra.K V f z)
  (pg : ∀ z ∈ Nilpotent.Volterra.sector r, g z = v + Nilpotent.Volterra.K V g z) :
  Set.EqOn f g (Nilpotent.Volterra.sector r)
```

### Volterra.asymptotic

[View proof in VolterraSeries.lean, line 98](Nilpotent/VolterraSeries.lean#L98)

```lean
Nilpotent.Volterra.asymptotic.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ℂ → E →L[ℂ] E}
  {C r : ℝ} (v : E) (h : Nilpotent.Volterra.Potential V C r) [CompleteSpace E] {z : ℂ}
  (hz : z ∈ Nilpotent.Volterra.sector r) : ‖Nilpotent.Volterra.solution V v z - v‖ ≤ C / ‖z‖ * ((1 - C / r)⁻¹ * ‖v‖)
```

### AppB.small_kernel

[View proof in AppBKernel.lean, line 73](Nilpotent/AppBKernel.lean#L73)

```lean
Nilpotent.AppB.small_kernel {c C Y : ℝ} (hc : 0 < c) (hY : 0 < Y) (h : 4 * C / c < Y) : 4 * C / (c * Y) < 1
```

### Born.first_integral

[View proof in BornPhysical.lean, line 235](Nilpotent/BornPhysical.lean#L235)

```lean
Nilpotent.Born.first_integral {d : Fin 2 → ℝ} (hd : ∀ (i : Fin 2), 0 < d i) (hlt : d 0 < d 1) {h H : ℝ} (hh : 0 < h)
  (hH : 0 < H) (a : ℝ) :
  Filter.Tendsto
    (fun x => ↑a / (2 * Complex.I * ↑H * ↑√(d 1 * d 0)) * ∫ (y : ℝ) in x..-x, Nilpotent.Born.integrand h (d 0) (d 1) y)
    Filter.atTop (nhds (Nilpotent.Born.first d (a / H)))
```

### Born.expansion

[View proof in BornPhysical.lean, line 199](Nilpotent/BornPhysical.lean#L199)

```lean
Nilpotent.Born.expansion {d : Fin 2 → ℝ} (hd : ∀ (i : Fin 2), 0 < d i) (hlt : d 0 < d 1) :
  ∀ᶠ (t : ℝ) in nhds 0,
    ∃ v κ,
      v.d = d ∧
        v.ν = 0 ∧
          v.L = 1 ∧
            Nilpotent.General.reflects (fun i => (v.f.E ⋯ Nilpotent.Born.symmetric ⋯ 0) (v.u i)) (Nilpotent.Toy.S κ) ∧
              Nilpotent.Toy.S κ 0 1 = 0 ∧
                ‖Nilpotent.Toy.S κ 1 0 - Nilpotent.Born.first d t‖ ≤ t ^ 2 * Nilpotent.Born.remainder d
```

### Born.nonzero

[View proof in BornPhysical.lean, line 208](Nilpotent/BornPhysical.lean#L208)

```lean
Nilpotent.Born.nonzero {d : Fin 2 → ℝ} (hd : ∀ (i : Fin 2), 0 < d i) (hlt : d 0 < d 1) :
  ∀ᶠ (t : ℝ) in nhdsWithin 0 {0}ᶜ,
    ∃ v κ,
      v.d = d ∧
        v.ν = 0 ∧
          v.L = 1 ∧
            Nilpotent.General.reflects (fun i => (v.f.E ⋯ Nilpotent.Born.symmetric ⋯ 0) (v.u i)) (Nilpotent.Toy.S κ) ∧
              Nilpotent.Toy.S κ 0 1 = 0 ∧
                Nilpotent.Toy.S κ 1 0 ≠ 0 ∧
                  ‖Nilpotent.Toy.S κ 1 0 - Nilpotent.Born.first d t‖ ≤ t ^ 2 * Nilpotent.Born.remainder d
```


## Appendix C

### AppC.real_probe

[View proof in AppC.lean, line 58](Nilpotent/AppC.lean#L58)

```lean
Nilpotent.AppC.real_probe.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (u : ι → Nilpotent.General.V ι)
  (hx : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hy : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  {P C : Nilpotent.General.V ι} (hp : star P = P) (hc : star C = C) (_hd : Nilpotent.General.W P C ≠ 0)
  (L : Nilpotent.General.V ι →ₗ[ℂ] ℂ) (hr : ∀ (x : Nilpotent.General.V ι), L (star x) = (starRingEnd ℂ) (L x)) :
  have a := fun i => Nilpotent.General.W P (u i) / Nilpotent.General.W P C;
  have b := fun i => L (u i);
  Nilpotent.Reflection.innerRow a b - Nilpotent.Reflection.innerRow b a = -Complex.I * L P / Nilpotent.General.W P C
```

### AppC.operator_at_time

[View proof in AppCOperator.lean, line 97](Nilpotent/AppCOperator.lean#L97)

```lean
Nilpotent.AppC.operator_at_time.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] {A M G : Matrix ι ι ℝ}
  (g : Nilpotent.General.Flow A M G) (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G)
  (u : ι → Nilpotent.General.V ι) (hx : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hy : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  {p : ℕ → Nilpotent.General.V ι}
  (hp : Nilpotent.General.Even.Rec 1 (-3 / 2) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) p)
  (hn : p 0 ≠ 0)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  {C : Nilpotent.General.V ι} (hc : star C = C) (a : ι → ℂ)
  (hd : ∀ (i : ι), Filter.Tendsto (g.physical (u i - a i • C)) Filter.atTop (nhds 0))
  (L : Nilpotent.General.V ι →ₗ[ℂ] ℂ) (hr : ∀ (x : Nilpotent.General.V ι), L (star x) = (starRingEnd ℂ) (L x)) (t : ℝ)
  (f : Nilpotent.Many.State ι) :
  have P := Nilpotent.General.Even.cseries (-3 / 2) p 0;
  have b := fun i => L (g.physical (u i) t);
  Nilpotent.General.W P C ≠ 0 ∧
    Nilpotent.Many.field a (Nilpotent.Many.field b f) - Nilpotent.Many.field b (Nilpotent.Many.field a f) =
      (-Complex.I * L (g.physical P t) / Nilpotent.General.W P C) • f
```

### Momentum.heavy

[View proof in AppMomentum.lean, line 76](Nilpotent/AppMomentum.lean#L76)

```lean
Nilpotent.Momentum.heavy.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] (u : ι → Nilpotent.General.V ι)
  (hx : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hy : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  (F : Nilpotent.General.V ι) (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hn : Nilpotent.General.W F (star F) = -Complex.I * ↑ε)
  (f : Nilpotent.Momentum.States ι) :
  have α := Nilpotent.General.proj F u ε;
  have β := Nilpotent.General.dual F u ε;
  Nilpotent.Momentum.plus α (star β) (Nilpotent.Momentum.minus β (star α) f) -
      Nilpotent.Momentum.minus β (star α) (Nilpotent.Momentum.plus α (star β) f) =
    ↑ε • f
```

### Momentum.clock_probe

[View proof in AppMomentum.lean, line 88](Nilpotent/AppMomentum.lean#L88)

```lean
Nilpotent.Momentum.clock_probe.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] (u : ι → Nilpotent.General.V ι)
  (hx : ∀ (i j : ι), Nilpotent.General.W (u i) (u j) = 0)
  (hy : ∀ (i j : ι), Nilpotent.General.W (u i) (star (u j)) = if i = j then Complex.I else 0)
  {P C : Nilpotent.General.V ι} (hp : star P = P) (hP : P ≠ 0) (hc : star C = C) (a : ι → ℂ)
  (hY : ∀ (i : ι), Nilpotent.General.W P (u i - a i • C) = 0) (L : Nilpotent.General.V ι →ₗ[ℂ] ℂ)
  (hr : ∀ (x : Nilpotent.General.V ι), L (star x) = (starRingEnd ℂ) (L x)) (f : Nilpotent.Momentum.States ι) :
  have b := fun i => L (u i);
  Nilpotent.Momentum.plus a (star a) (Nilpotent.Momentum.minus b (star b) f) -
      Nilpotent.Momentum.minus b (star b) (Nilpotent.Momentum.plus a (star a) f) =
    (-Complex.I * L P / Nilpotent.General.W P C) • f
```

### AppC.free_equation

[View proof in AppC.lean, line 77](Nilpotent/AppC.lean#L77)

```lean
Nilpotent.AppC.free_equation (H k z : ℝ) :
  z * deriv (deriv Nilpotent.AppendixC.F₀) z - 2 * deriv Nilpotent.AppendixC.F₀ z + z * Nilpotent.AppendixC.F₀ z = 0 ∧
    z * deriv (deriv (Nilpotent.AppendixC.F₃ H k)) z - 2 * deriv (Nilpotent.AppendixC.F₃ H k) z +
          z * Nilpotent.AppendixC.F₃ H k z =
        0 ∧
      Nilpotent.AppendixC.F₀ 0 = 1 ∧ Nilpotent.AppendixC.F₃ H k 0 = 0 ∧ Nilpotent.AppendixC.wave 0 = Complex.I
```

### AppC.free_commutator

[View proof in AppC.lean, line 97](Nilpotent/AppC.lean#L97)

```lean
Nilpotent.AppC.free_commutator {H k : ℝ} (hH : 0 < H) (hk : 0 < k) (z : ℝ) :
  have w := ↑(H ^ 2 / (2 * k ^ 3)) * Nilpotent.AppendixC.wave 0 * (starRingEnd ℂ) (Nilpotent.AppendixC.wave z);
  w = Nilpotent.AppendixC.clockW H k z ∧ w - (starRingEnd ℂ) w = -Complex.I * ↑(Nilpotent.AppendixC.F₃ H k z)
```

### CheckClock.covariant

[View proof in CheckClock.lean, line 25](Nilpotent/CheckClock.lean#L25)

```lean
Nilpotent.CheckClock.covariant.{u_1} {ι : Type u_1} [Fintype ι] {A M G : Matrix ι ι ℝ}
  (g : Nilpotent.General.Flow A M G) (x : Nilpotent.General.V ι) (t : ℝ) :
  HasDerivAt (fun s => (g.physical x s).1)
    ((Nilpotent.CheckClock.unshift (g.physical x t)).2 - (A.map Complex.ofReal).mulVec (g.physical x t).1) t
```

### CheckClock.pairing

[View proof in CheckClock.lean, line 36](Nilpotent/CheckClock.lean#L36)

```lean
Nilpotent.CheckClock.pairing.{u_1} {ι : Type u_1} [Fintype ι] {A M G : Matrix ι ι ℝ} (g : Nilpotent.General.Flow A M G)
  (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G) (P C : Nilpotent.General.V ι) {z : ℝ}
  (hz : 0 < z) :
  Nilpotent.General.W (Nilpotent.CheckClock.data g P z) (Nilpotent.CheckClock.data g C z) / ↑z ^ 3 =
    Nilpotent.General.W P C
```

### CheckClock.at_time

[View proof in CheckClock.lean, line 105](Nilpotent/CheckClock.lean#L105)

```lean
Nilpotent.CheckClock.at_time.{u_1} {ι : Type u_1} [Fintype ι] {A M G : Matrix ι ι ℝ} [DecidableEq ι]
  (v : Nilpotent.Channels.Vacuum A M G) (ha : A.transpose = -A) (hm : M.transpose = M) (hg : G.transpose = G)
  {p : ℕ → Nilpotent.General.V ι}
  (hp : Nilpotent.General.Even.Rec 1 (-3 / 2) (Nilpotent.General.mainOp A M) (Nilpotent.General.smallOp G) p)
  (hn : p 0 ≠ 0)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  {C : Nilpotent.General.V ι} (hc : star C = C) (e : ι → ℝ)
  (h₀ : Filter.Tendsto (Nilpotent.CheckClock.clock v.f e C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
  (hd :
    ∀ (i : ι), ∃ a, Filter.Tendsto (Nilpotent.CheckClock.data v.f (v.u i - a • C)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
  (L : Nilpotent.General.V ι →ₗ[ℂ] ℂ) (hr : ∀ (x : Nilpotent.General.V ι), L (star x) = (starRingEnd ℂ) (L x)) {z : ℝ}
  (hz : 0 < z) (f : Nilpotent.Momentum.States ι) :
  have P := Nilpotent.General.Even.cseries (-3 / 2) p 0;
  have a := fun i => Nilpotent.General.W P (v.u i) / Nilpotent.General.W P C;
  have row := fun s i => Nilpotent.CheckClock.clock v.f e (v.u i) s;
  have b := fun i => L (Nilpotent.CheckClock.data v.f (v.u i) z);
  have value := -Complex.I * L (Nilpotent.CheckClock.data v.f P z) / Nilpotent.General.W P C;
  Nilpotent.General.W P C ≠ 0 ∧
    Nilpotent.General.W (Nilpotent.CheckClock.data v.f P z) (Nilpotent.CheckClock.data v.f C z) / ↑z ^ 3 =
        Nilpotent.General.W P C ∧
      Filter.Tendsto row (nhdsWithin 0 (Set.Ioi 0)) (nhds a) ∧
        Filter.Tendsto (fun s => Nilpotent.Momentum.plus (row s) (star (row s)) f) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (Nilpotent.Momentum.plus a (star a) f)) ∧
          (∀ (w : Nilpotent.Many.State ι),
              Nilpotent.Many.field a (Nilpotent.Many.field b w) - Nilpotent.Many.field b (Nilpotent.Many.field a w) =
                value • w) ∧
            Nilpotent.Momentum.plus a (star a) (Nilpotent.Momentum.minus b (star b) f) -
                  Nilpotent.Momentum.minus b (star b) (Nilpotent.Momentum.plus a (star a) f) =
                value • f ∧
              Filter.Tendsto
                (fun s =>
                  Nilpotent.Momentum.plus (row s) (star (row s)) (Nilpotent.Momentum.minus b (star b) f) -
                    Nilpotent.Momentum.minus b (star b) (Nilpotent.Momentum.plus (row s) (star (row s)) f))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (value • f))
```

### CheckClock.two_fields

[View proof in CheckClock.lean, line 168](Nilpotent/CheckClock.lean#L168)

```lean
Nilpotent.CheckClock.two_fields (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) {G : Nilpotent.PairFamily.Mat} (hG : Matrix.PosDef G) :
  ∃ v p C,
    have P := Nilpotent.General.Even.cseries (-3 / 2) p 0;
    have row := fun s i => Nilpotent.CheckClock.clock v.f ![1, 0] (v.u i) s;
    Nilpotent.General.Even.Rec 1 (-3 / 2)
        (Nilpotent.General.mainOp (Nilpotent.PairFamily.A ρ) (Nilpotent.PairFamily.M ρ μ)) (Nilpotent.General.smallOp G)
        p ∧
      p 0 = Nilpotent.PairFamily.mode ρ μ 1 ∧
        p 0 ≠ 0 ∧
          star P = P ∧
            star C = C ∧
              Filter.Tendsto (Nilpotent.CheckClock.clock v.f ![1, 0] C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
                (∀ (i : Fin 2),
                    ∃ a,
                      Filter.Tendsto (Nilpotent.CheckClock.data v.f (v.u i - a • C)) (nhdsWithin 0 (Set.Ioi 0))
                        (nhds 0)) ∧
                  Nilpotent.General.W P C = -3 * (4 * ↑μ ^ 2 + 9) ∧
                    Nilpotent.General.W P C ≠ 0 ∧
                      ∀ (L : Nilpotent.General.V (Fin 2) →ₗ[ℂ] ℂ),
                        (∀ (x : Nilpotent.General.V (Fin 2)), L (star x) = (starRingEnd ℂ) (L x)) →
                          ∀ (z : ℝ),
                            0 < z →
                              ∀ (f : Nilpotent.Momentum.States (Fin 2)),
                                have b := fun i => L (Nilpotent.CheckClock.data v.f (v.u i) z);
                                Filter.Tendsto
                                  (fun s =>
                                    Nilpotent.Momentum.plus (row s) (star (row s))
                                        (Nilpotent.Momentum.minus b (star b) f) -
                                      Nilpotent.Momentum.minus b (star b)
                                        (Nilpotent.Momentum.plus (row s) (star (row s)) f))
                                  (nhdsWithin 0 (Set.Ioi 0))
                                  (nhds
                                    ((-Complex.I * L (Nilpotent.CheckClock.data v.f P z) / Nilpotent.General.W P C) •
                                      f))
```

### AppC.extract

[View proof in AppC.lean, line 14](Nilpotent/AppC.lean#L14)

```lean
Nilpotent.AppC.extract.{u_1} {ι : Type u_1} [Fintype ι] {P C Y : Nilpotent.General.V ι}
  (hc : Nilpotent.General.W P C ≠ 0) (hy : Nilpotent.General.W P Y = 0) (c : ℂ) :
  Nilpotent.General.W P (c • C + Y) / Nilpotent.General.W P C = c
```

### AppC.scale_invariant

[View proof in AppC.lean, line 22](Nilpotent/AppC.lean#L22)

```lean
Nilpotent.AppC.scale_invariant.{u_1} {ι : Type u_1} [Fintype ι] {P C : Nilpotent.General.V ι} (a : ℂ) (ha : a ≠ 0)
  (L : Nilpotent.General.V ι →ₗ[ℂ] ℂ) : L (a • P) / Nilpotent.General.W (a • P) C = L P / Nilpotent.General.W P C
```

### Momentum.plane_adjoint

[View proof in AppMomentum.lean, line 24](Nilpotent/AppMomentum.lean#L24)

```lean
Nilpotent.Momentum.plane_adjoint.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] (a b : ι → ℂ) (m n : ι ⊕ ι → ℕ) :
  (starRingEnd ℂ) (Nilpotent.Momentum.plus a b (Nilpotent.AppA.ket m) n) =
    Nilpotent.Momentum.minus (star b) (star a) (Nilpotent.AppA.ket n) m
```

### Momentum.opposite

[View proof in AppMomentum.lean, line 30](Nilpotent/AppMomentum.lean#L30)

```lean
Nilpotent.Momentum.opposite.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι] (a b c d : ι → ℂ)
  (f : Nilpotent.Momentum.States ι) :
  Nilpotent.Momentum.plus a b (Nilpotent.Momentum.minus c d f) -
      Nilpotent.Momentum.minus c d (Nilpotent.Momentum.plus a b f) =
    (∑ i, a i * d i - ∑ i, c i * b i) • f
```


## Appendix D

### AppD.entropy_decay

[View proof in AppDLimit.lean, line 159](Nilpotent/AppDLimit.lean#L159)

```lean
Nilpotent.AppD.entropy_decay.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {H : ℝ} {M C : Matrix ι ι ℂ} (hH : 0 < H)
  (roots : ∀ (Δ : ℂ), (Nilpotent.Stability.pencil H M C Δ).det = 0 → 0 < Δ.re) (σ v : ℝ → Nilpotent.AppD.Field ι)
  (hσ : ∀ (t : ℝ), HasDerivAt σ (v t) t)
  (hv :
    ∀ (t : ℝ), HasDerivAt v (-((3 * ↑H) • v t + 2 • C.mulVec (v t) + (3 * ↑H) • C.mulVec (σ t) + M.mulVec (σ t))) t) :
  Filter.Tendsto (fun t => (σ t, v t)) Filter.atTop (nhds 0)
```

### AppD.growing_solution

[View proof in AppDLimit.lean, line 173](Nilpotent/AppDLimit.lean#L173)

```lean
Nilpotent.AppD.growing_solution.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {H : ℝ} {M C : Matrix ι ι ℂ}
  (hH : 0 < H) {Δ : ℂ} (hd : Δ.re < 0) (root : (Nilpotent.Stability.pencil H M C Δ).det = 0) :
  ∃ f,
    (∀ (t : ℝ), HasDerivAt f ((Nilpotent.AppD.system H M C) (f t)) t) ∧
      Filter.Tendsto (fun t => ‖(f t).1‖) Filter.atTop Filter.atTop
```

### AppD.optimal

[View proof in AppD.lean, line 112](Nilpotent/AppD.lean#L112)

```lean
Nilpotent.AppD.optimal.{u_1} {ι : Type u_1} [Fintype ι] (m ρ : Option ι → ℝ) {T r : ℝ} (hl : m none ≤ T)
  (hd : ∀ (i : ι), T < m (some i)) (hn : r ^ 2 = ∑ i, ρ i ^ 2) :
  ρ none ^ 2 ≤ r ^ 2 ∧ T - m none ≤ (T - m none) * (1 + ∑ i, ρ (some i) ^ 2 / (m (some i) - T))
```

### Highest.physical

[View proof in Highest.lean, line 265](Nilpotent/Highest.lean#L265)

```lean
Nilpotent.Highest.physical.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) {C m : Matrix ι ι ℝ}
  (hC : C.transpose = -C) (hm : m.PosSemidef) {μ : ℝ} (hμ : IsGreatest (Nilpotent.Highest.roots ρ C m) μ) {ν : ℝ}
  {v : Unit ⊕ ι → ℂ} (hv : v ≠ 0)
  (he : (Nilpotent.Highest.rotation (Nilpotent.Highest.row ρ) (Nilpotent.Highest.internal C)).mulVec v = ν • v) :
  |ν| ≤ μ / 2 + 9 / (8 * μ)
```

### AppD.cutoff

[View proof in AppDGap.lean, line 39](Nilpotent/AppDGap.lean#L39)

```lean
Nilpotent.AppD.cutoff :
  ∃ μ, 1.75019 < μ ∧ μ < 1.7502 ∧ Nilpotent.AppD.cost μ = 1 ∧ ∀ (x : ℝ), 3 / 2 < x → Nilpotent.AppD.cost x = 1 → x = μ
```

### AppD.finite_prefactor

[View proof in AppDGap.lean, line 77](Nilpotent/AppDGap.lean#L77)

```lean
Nilpotent.AppD.finite_prefactor {μ ξ : ℝ} (hμ : 3 / 2 < μ) (hx : 0 ≤ ξ) (hb : ξ ≤ μ / 2 + 9 / (8 * μ)) :
  √2 * Real.sinh (Real.pi * ξ) / √(Real.sinh (2 * Real.pi * μ)) =
      Real.exp (-(Real.pi * (μ - ξ))) * (1 - Real.exp (-(2 * Real.pi * ξ))) / √(1 - Real.exp (-(4 * Real.pi * μ))) ∧
    Real.exp (-(Real.pi * (μ - ξ))) * (1 - Real.exp (-(2 * Real.pi * ξ))) / √(1 - Real.exp (-(4 * Real.pi * μ))) ≤
      Real.exp (-(Real.pi * Nilpotent.Exclusion.gap μ))
```

### Model.simple_exclusion

[View proof in CheckHighest.lean, line 50](Nilpotent/CheckHighest.lean#L50)

```lean
Nilpotent.Model.simple_exclusion.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)
  (hC : C.transpose = -C) (hm : m.PosSemidef) {μ R : ℝ} (hμ : IsGreatest (Nilpotent.Highest.roots ρ C m) μ)
  (hμ' : 3 / 2 < μ) (hR : 0 < R)
  (b :
    Nilpotent.Channels.Vacuum (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
      (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)) 1)
  {p : ℕ → Nilpotent.General.V (Unit ⊕ ι)}
  (hp :
    Nilpotent.General.Even.Rec 1 (-3 / 2)
      (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
        (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
      (Nilpotent.General.smallOp 1) p)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) b.u) = 1)
  (hs :
    Polynomial.rootMultiplicity (Complex.I * ↑μ)
        (↑(Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
              (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))).charpoly =
      1)
  (nr :
    ∀ (n : ℕ) (w : Nilpotent.General.V (Unit ⊕ ι)),
      Nilpotent.General.Even.freq 1 (Complex.I * ↑μ) (n + 1) • w =
          (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
              (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
            w →
        w = 0) :
  ∃ v,
    Nilpotent.General.Even.Rec 1 (Complex.I * ↑μ)
        (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
          (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
        (Nilpotent.General.smallOp 1) v ∧
      Nilpotent.General.W (v 0) (star (v 0)) = -Complex.I ∧
        have Z :=
          Nilpotent.Reflection.innerRow (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) b.u)
            (Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0) b.u 1);
        ‖Z‖ ≤ Real.exp (-(Real.pi * Nilpotent.Exclusion.gap μ)) ∧
          ∀ (w : Unit ⊕ ι → ℝ),
            w ⬝ᵥ w = 1 →
              have a := ‖(fun i => ↑(w i)) ⬝ᵥ Nilpotent.Channels.vector (v 0)‖ * ‖Z‖ / √R;
              a ≤ Real.exp (-(Real.pi * Nilpotent.Exclusion.gap μ)) / √(Nilpotent.Exclusion.gap μ * R) ∧
                (1 ≤ R → 1.7502 ≤ μ → a < 1)
```

### Check.measured_exclusion

[View proof in CheckObservable.lean, line 43](Nilpotent/CheckObservable.lean#L43)

```lean
Nilpotent.Check.measured_exclusion.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)
  (hC : C.transpose = -C) (hm : m.PosSemidef) {μ : ℝ} (hμ : IsGreatest (Nilpotent.Highest.roots ρ C m) μ)
  (hμ' : 3 / 2 < μ)
  (b :
    Nilpotent.Channels.Vacuum (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
      (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)) 1)
  {e : Nilpotent.General.V (Unit ⊕ ι)} (hc : e.1 (Sum.inl ()) = 1) {c : Unit ⊕ ι → ℂ}
  (hl : ∀ (i : Unit ⊕ ι), Filter.Tendsto (b.f.physical (b.u i)) Filter.atTop (nhds (c i • e)))
  {p : ℕ → Nilpotent.General.V (Unit ⊕ ι)}
  (hp :
    Nilpotent.General.Even.Rec 1 (-3 / 2)
      (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
        (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
      (Nilpotent.General.smallOp 1) p)
  (hpr : star (Nilpotent.General.Even.cseries (-3 / 2) p 0) = Nilpotent.General.Even.cseries (-3 / 2) p 0)
  (hr : Nilpotent.Reflection.mass (Nilpotent.General.readout (Nilpotent.General.Even.cseries (-3 / 2) p 0) b.u) = 1)
  (hs :
    Polynomial.rootMultiplicity (Complex.I * ↑μ)
        (↑(Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
              (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))).charpoly =
      1)
  (nr :
    ∀ (n : ℕ) (w : Nilpotent.General.V (Unit ⊕ ι)),
      Nilpotent.General.Even.freq 1 (Complex.I * ↑μ) (n + 1) • w =
          (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
              (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
            w →
        w = 0) :
  have R := 2 * Nilpotent.Reflection.mass c;
  (∀ (i : Unit ⊕ ι), Filter.Tendsto (fun t => (b.f.physical (b.u i) t).1 (Sum.inl ())) Filter.atTop (nhds (c i))) ∧
    0 < R ∧
      ∃ v,
        Nilpotent.General.Even.Rec 1 (Complex.I * ↑μ)
            (Nilpotent.General.mainOp (Nilpotent.Action.A (Nilpotent.Model.mixing ρ C))
              (Nilpotent.General.massShift (Nilpotent.Model.mixing ρ C) (Nilpotent.Model.bare m)))
            (Nilpotent.General.smallOp 1) v ∧
          Nilpotent.General.W (v 0) (star (v 0)) = -Complex.I ∧
            have Z :=
              Nilpotent.Reflection.innerRow (Nilpotent.Check.frozenRow c)
                (Nilpotent.General.proj (Nilpotent.General.Even.cseries (Complex.I * ↑μ) v 0) b.u 1);
            ‖Z‖ ≤ Real.exp (-(Real.pi * Nilpotent.Exclusion.gap μ)) ∧
              ∀ (w : Unit ⊕ ι → ℝ),
                w ⬝ᵥ w = 1 →
                  have a := ‖(fun i => ↑(w i)) ⬝ᵥ Nilpotent.Channels.vector (v 0)‖ * ‖Z‖ / √R;
                  a ≤ Real.exp (-(Real.pi * Nilpotent.Exclusion.gap μ)) / √(Nilpotent.Exclusion.gap μ * R) ∧
                    (1 ≤ R → 1.7502 ≤ μ → a < 1)
```

### Three.intervals

[View proof in Three.lean, line 31](Nilpotent/Three.lean#L31)

```lean
Nilpotent.Three.intervals :
  0.27878787 < Nilpotent.Three.low ∧
    Nilpotent.Three.low < 0.27878788 ∧ 6.27878788 < Nilpotent.Three.high ∧ Nilpotent.Three.high < 6.27878789
```

### Three.frequencies

[View proof in Three.lean, line 45](Nilpotent/Three.lean#L45)

```lean
Nilpotent.Three.frequencies :
  Nilpotent.TopMode.modes Nilpotent.Three.ρ Nilpotent.Three.C Nilpotent.Three.m =
      {Nilpotent.Three.low, Nilpotent.Three.high} ∧
    IsGreatest (Nilpotent.TopMode.modes Nilpotent.Three.ρ Nilpotent.Three.C Nilpotent.Three.m) Nilpotent.Three.high
```

### AppD.at_most_one

[View proof in AppD.lean, line 88](Nilpotent/AppD.lean#L88)

```lean
Nilpotent.AppD.at_most_one.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (m ρ : ι → ℝ) (T : ℝ) :
  Fintype.card { i // T < ⋯.eigenvalues i } ≤ Fintype.card { i // T < m i } + 1
```

### AppD.negative_survives

[View proof in AppD.lean, line 102](Nilpotent/AppD.lean#L102)

```lean
Nilpotent.AppD.negative_survives.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (m ρ : ι → ℝ)
  (hm : 2 ≤ Fintype.card { i // m i < 0 }) : ∃ x ∈ spectrum ℝ (Nilpotent.Stability.effective m ρ), x < 0
```

### AppD.nonrotating

[View proof in AppD.lean, line 46](Nilpotent/AppD.lean#L46)

```lean
Nilpotent.AppD.nonrotating.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} {H : ℝ} (hH : 0 < H)
  (hm : M.IsHermitian) (Δ : ℂ) :
  (Nilpotent.Stability.pencil H M 0 Δ).det = 0 ↔
    ∃ x ∈ spectrum ℝ M,
      Δ = 3 / 2 + Nilpotent.AppD.offset (9 / 4 - x / H ^ 2) ∨ Δ = 3 / 2 - Nilpotent.AppD.offset (9 / 4 - x / H ^ 2)
```

### Stability.threshold

[View proof in Stability.lean, line 144](Nilpotent/Stability.lean#L144)

```lean
Nilpotent.Stability.threshold.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (m ρ : Option ι → ℝ) (T : ℝ)
  (hd : ∀ (i : ι), T < m (some i)) :
  (∀ z ∈ spectrum ℝ (Nilpotent.Stability.effective m ρ), T < z) ↔
    ρ none ^ 2 > (T - m none) * (1 + ∑ i, ρ (some i) ^ 2 / (m (some i) - T))
```

### Stability.decay

[View proof in Stability.lean, line 243](Nilpotent/Stability.lean#L243)

```lean
Nilpotent.Stability.decay.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {H : ℝ} {M C : Matrix ι ι ℂ} {Δ : ℂ}
  (hH : 0 < H) (hC : C.conjTranspose = -C) (hM : M.PosDef) (hr : (Nilpotent.Stability.pencil H M C Δ).det = 0) :
  0 < Δ.re
```

### Stability.oscillate

[View proof in Stability.lean, line 254](Nilpotent/Stability.lean#L254)

```lean
Nilpotent.Stability.oscillate.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {H : ℝ} {M C : Matrix ι ι ℂ} {Δ : ℂ}
  (hH : 0 < H) (hC : C.conjTranspose = -C) (hM : (Nilpotent.Stability.shifted H M).PosDef)
  (hr : (Nilpotent.Stability.pencil H M C Δ).det = 0) : Δ.re = 3 / 2 ∧ Δ.im ≠ 0
```

### AppD.unit_necessary

[View proof in AppDGap.lean, line 65](Nilpotent/AppDGap.lean#L65)

```lean
Nilpotent.AppD.unit_necessary {μ R a : ℝ} (hμ : 3 / 2 < μ) (hR : 1 ≤ R) (ha : 1 ≤ a)
  (hb : a ^ 2 ≤ Real.exp (-(2 * Real.pi * Nilpotent.Exclusion.gap μ)) / (Nilpotent.Exclusion.gap μ * R)) :
  Nilpotent.AppD.cost μ ≤ 1 ∧ μ < 1.7502
```


## Appendix E

### AppE.growth

[View proof in AppEGrowth.lean, line 211](Nilpotent/AppEGrowth.lean#L211)

```lean
Nilpotent.AppE.growth {r H : ℝ} (m : ℝ) (hm : m < 0) (hr : 0 < r) (hH : 0 < H) (heff : 0 < m + r ^ 2) :
  ∫ (p : ℝ) in 0..√(-m), √(-Nilpotent.AppE.omegaSq r (√(m + r ^ 2)) p) / (H * p) =
    Real.pi / (2 * H) * (r - √(m + r ^ 2))
```

### AppE.strong_mixing

[View proof in AppEPower.lean, line 158](Nilpotent/AppEPower.lean#L158)

```lean
Nilpotent.AppE.strong_mixing (m : ℝ) :
  Filter.Tendsto
      (fun l =>
        have μ := √(m + l ^ 2 - 9 / 4);
        √(Nilpotent.Signals.C μ l) * √μ * Real.exp (Real.pi * μ / 2))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
        (fun l =>
          have μ := √(m + l ^ 2 - 9 / 4);
          √(Nilpotent.Signals.R μ l) / √√μ)
        Filter.atTop (nhds (√Real.pi / Real.Gamma (3 / 4))) ∧
      Filter.Tendsto
        (fun l =>
          have μ := √(m + l ^ 2 - 9 / 4);
          √(Nilpotent.Signals.Q μ l) * (√μ * √√μ) * Real.exp (Real.pi * μ / 2))
        Filter.atTop (nhds (Real.Gamma (3 / 4) / √Real.pi))
```

### AppE.rms_large_gap

[View proof in AppEPower.lean, line 128](Nilpotent/AppEPower.lean#L128)

```lean
Nilpotent.AppE.rms_large_gap {l : ℝ → ℝ} (h : Filter.Tendsto (fun μ => l μ - μ) Filter.atTop Filter.atTop) :
  Filter.Tendsto
    (fun μ => √(Nilpotent.Signals.R μ (l μ)) * √√(l μ ^ 2 - μ ^ 2) / (√μ * Real.exp (Real.pi * (l μ - μ) / 2)))
    Filter.atTop (nhds 1)
```

### AppE.digamma_series

[View proof in AppEDigamma.lean, line 125](Nilpotent/AppEDigamma.lean#L125)

```lean
Nilpotent.AppE.digamma_series {a : ℝ} (ha : 1 / 2 ≤ a) (t : ℝ) :
  Nilpotent.AppE.psiIm a t = ∑' (n : ℕ), Nilpotent.AppE.frac a n t
```

### AppE.envelope_slope

[View proof in AppE.lean, line 126](Nilpotent/AppE.lean#L126)

```lean
Nilpotent.AppE.envelope_slope {μ : ℝ} (hμ : 0 < μ) :
  2 * deriv (fun u => Real.log √(Nilpotent.Signals.Q u (Nilpotent.Signals.free u))) μ = Nilpotent.AppE.logSlope μ ∧
    Nilpotent.AppE.logSlope μ < Nilpotent.AppE.slopeUpper μ ∧ Nilpotent.AppE.slopeUpper μ < 0
```

### AppE.E1

[View proof in AppE.lean, line 134](Nilpotent/AppE.lean#L134)

```lean
Nilpotent.AppE.E1 {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (h : 9 / 4 < m + l ^ 2)
  (hu : 1 ≤ √(Nilpotent.Signals.Q (√(m + l ^ 2 - 9 / 4)) l)) :
  0 < √(m + l ^ 2 - 9 / 4) ∧
    √(m + l ^ 2 - 9 / 4) ≤ Nilpotent.Signals.critical ∧
      0.548705 < Nilpotent.Signals.critical ∧ Nilpotent.Signals.critical < 0.548715
```

### Check.fixed_bare

[View proof in CheckPaths.lean, line 13](Nilpotent/CheckPaths.lean#L13)

```lean
Nilpotent.Check.fixed_bare (m : ℝ) :
  Filter.Tendsto (fun l => l - Nilpotent.Dynamics.mu 1 m l) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun l => √(Nilpotent.Signals.Q (Nilpotent.Dynamics.mu 1 m l) l)) Filter.atTop (nhds 0)
```

### Check.changing_bare

[View proof in CheckPaths.lean, line 38](Nilpotent/CheckPaths.lean#L38)

```lean
Nilpotent.Check.changing_bare :
  Filter.Tendsto (fun u => Nilpotent.Signals.threshold 1 u - u) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun u => Nilpotent.Signals.threshold 1 u / (u ^ 2 * Real.exp (Real.pi * u))) Filter.atTop (nhds 1) ∧
      ∀ᶠ (u : ℝ) in Filter.atTop,
        Nilpotent.Check.tuning u < 0 ∧
          0 < Nilpotent.Signals.threshold 1 u ∧
            9 / 4 < Nilpotent.Check.tuning u + Nilpotent.Signals.threshold 1 u ^ 2 ∧
              Nilpotent.Dynamics.mu 1 (Nilpotent.Check.tuning u) (Nilpotent.Signals.threshold 1 u) = u ∧
                √(Nilpotent.Signals.Q u (Nilpotent.Signals.threshold 1 u)) = 1
```

### Check.measured_contour

[View proof in CheckPaths.lean, line 64](Nilpotent/CheckPaths.lean#L64)

```lean
Nilpotent.Check.measured_contour :
  ∀ᶠ (u : ℝ) in Filter.atTop,
    have m := Nilpotent.Check.tuning u;
    have l := Nilpotent.Signals.threshold 1 u;
    ∃ M c g a,
      (∀ (i : Nilpotent.Incoming.J), Nilpotent.Incoming.Asym M (c i) (Nilpotent.Incoming.bd i)) ∧
        (∀ (s : ℝ),
            Filter.Tendsto
              (fun t =>
                Nilpotent.Units.measured M c 1 t (Nilpotent.Units.back 1 1 s) 1 / Nilpotent.Units.measured M c 1 t t 0)
              Filter.atTop (nhds (g s))) ∧
          Filter.Tendsto (Nilpotent.Frobenius.Modes.sample u g) Filter.atTop (nhds a) ∧ ‖a‖ = 1
```

### CheckEdge.magnitudes

[View proof in CheckEdge.lean, line 52](Nilpotent/CheckEdge.lean#L52)

```lean
Nilpotent.CheckEdge.magnitudes (m : ℝ) :
  Filter.Tendsto (fun x => x * √(Nilpotent.Signals.C x (Nilpotent.CheckEdge.mixing m x))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sinh (Real.pi * Nilpotent.CheckEdge.mixing m 0 / 2) / √Real.pi)) ∧
    Filter.Tendsto (fun x => x * √(Nilpotent.Signals.Q x (Nilpotent.CheckEdge.mixing m x))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (Real.sinh (Real.pi * Nilpotent.CheckEdge.mixing m 0 / 2) / √Real.pi /
          √(Nilpotent.Signals.R 0 (Nilpotent.CheckEdge.mixing m 0))))
```

### CheckEdge.merged

[View proof in CheckEdge.lean, line 770](Nilpotent/CheckEdge.lean#L770)

```lean
Nilpotent.CheckEdge.merged (m : ℝ) (hmass : m ≤ 9 / 4) :
  (∀ (x : ℝ), Nilpotent.Coalescence.bare (Nilpotent.CheckEdge.mixing m x) x = m) ∧
    ∃ M c p b,
      (∀ (x : ℝ) (hx : 0 < x) (i : Nilpotent.Incoming.J),
          Nilpotent.Incoming.Asym (M x hx) (c x i) (Nilpotent.Incoming.bd i)) ∧
        (∀ (x : ℝ) (hx : 0 < x),
            Filter.Tendsto (Nilpotent.Frobenius.Modes.sample x ((M x hx).mixedSignal (c x))) Filter.atTop
              (nhds (Nilpotent.Frobenius.Modes.coef (c x) 2))) ∧
          Filter.Tendsto (fun x => Nilpotent.Coalescence.constCoeff (Nilpotent.Frobenius.Modes.coef (c x) 2))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds p) ∧
            Filter.Tendsto (fun x => Nilpotent.Coalescence.logCoeff x (Nilpotent.Frobenius.Modes.coef (c x) 2))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds b) ∧
              ‖b‖ =
                  2 * Real.sinh (Real.pi * Nilpotent.CheckEdge.mixing m 0 / 2) / √Real.pi /
                    √(Nilpotent.Signals.R 0 (Nilpotent.CheckEdge.mixing m 0)) ∧
                (∀ (t : ℝ),
                    Filter.Tendsto
                      (fun x => ↑(Nilpotent.Frobenius.Modes.sinusoid x t (Nilpotent.Frobenius.Modes.coef (c x) 2)))
                      (nhdsWithin 0 (Set.Ioi 0)) (nhds (↑(Real.exp (-3 * t / 2)) * (p + b * ↑(-t))))) ∧
                  ∀ (t : ℝ),
                    ∃ a,
                      Filter.Tendsto (fun x => if hx : 0 < x then (M x hx).oscillatory (c x) t else 0)
                        (nhdsWithin 0 (Set.Ioi 0)) (nhds a)
```

### Check.spectator_weight

[View proof in CheckDilution.lean, line 10](Nilpotent/CheckDilution.lean#L10)

```lean
Nilpotent.Check.spectator_weight (B : ℝ) (total sp : Fin 3 → ℝ) (hp : ∀ (i : Fin 3), 0 < sp i) {f : ℝ}
  (hs : ∀ (i : Fin 3), sp i = f * total i) :
  B / (total 0 * total 1 + total 1 * total 2 + total 2 * total 0) =
    f ^ 2 * (B / (sp 0 * sp 1 + sp 1 * sp 2 + sp 2 * sp 0))
```

### Check.dilution

[View proof in CheckDilution.lean, line 26](Nilpotent/CheckDilution.lean#L26)

```lean
Nilpotent.Check.dilution {s c d : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hd : c < d) : (s / (s + d)) ^ 2 < (s / (s + c)) ^ 2
```

### Paper.predictions

[View proof in Paper.lean, line 46](Nilpotent/Paper.lean#L46)

```lean
Nilpotent.Paper.predictions {H k m ρ : ℝ} (hH : 0 < H) (hk : 0 < k) (hm : 9 * H ^ 2 / 4 < m + ρ ^ 2) (hρ : 0 ≤ ρ) :
  ∃ M c g a,
    (∀ (i : Nilpotent.Incoming.J), Nilpotent.Incoming.Asym M (c i) (Nilpotent.Incoming.bd i)) ∧
      (∀ (i : Nilpotent.Incoming.J),
          Nilpotent.Dynamics.EL H m ρ k (Nilpotent.Frobenius.pack (Nilpotent.Units.column M c i))) ∧
        (∀ (i j : Fin 4) (t : ℝ) (f : Nilpotent.Fock.State),
            Nilpotent.Fock.observable M c t i (Nilpotent.Fock.observable M c t j f) -
                Nilpotent.Fock.observable M c t j (Nilpotent.Fock.observable M c t i f) =
              (Complex.I * Nilpotent.Fock.comm i j) • f) ∧
          0 < Nilpotent.Signals.R (Nilpotent.Dynamics.mu H m ρ) (ρ / H) ∧
            Filter.Tendsto (fun t => Nilpotent.Units.measured M c k t t 0) Filter.atTop
                (nhds ↑(H ^ 2 / (2 * k ^ 3) * Nilpotent.Signals.R (Nilpotent.Dynamics.mu H m ρ) (ρ / H))) ∧
              (∀ (s : ℝ),
                  Filter.Tendsto
                    (fun t =>
                      Nilpotent.Units.measured M c k t (Nilpotent.Units.back H k s) 1 /
                        Nilpotent.Units.measured M c k t t 0)
                    Filter.atTop (nhds (g s))) ∧
                Filter.Tendsto (Nilpotent.Frobenius.Modes.sample (Nilpotent.Dynamics.mu H m ρ) g) Filter.atTop
                    (nhds a) ∧
                  ‖a‖ ^ 2 * Nilpotent.Signals.R (Nilpotent.Dynamics.mu H m ρ) (ρ / H) =
                      Nilpotent.Signals.C (Nilpotent.Dynamics.mu H m ρ) (ρ / H) ∧
                    ‖a‖ ^ 2 = Nilpotent.Signals.Q (Nilpotent.Dynamics.mu H m ρ) (ρ / H) ∧
                      (1 ≤ ‖a‖ ∧ 0 ≤ m ↔
                          Nilpotent.Dynamics.mu H m ρ ≤ Nilpotent.Signals.critical ∧
                            Nilpotent.Signals.threshold 1 (Nilpotent.Dynamics.mu H m ρ) ≤ ρ / H ∧
                              ρ / H ≤ Nilpotent.Signals.free (Nilpotent.Dynamics.mu H m ρ)) ∧
                        0.548705 < Nilpotent.Signals.critical ∧ Nilpotent.Signals.critical < 0.548715
```

### Signals.high_frequency

[View proof in RaysLimit.lean, line 125](Nilpotent/RaysLimit.lean#L125)

```lean
Nilpotent.Signals.high_frequency {l : ℝ → ℝ} (h : Filter.Tendsto (fun μ => l μ - μ) Filter.atTop Filter.atTop) :
  Filter.Tendsto (fun μ => √(Nilpotent.Signals.Q μ (l μ)) * (μ * Real.exp (Real.pi * μ / 2)) / √√(l μ ^ 2 - μ ^ 2))
    Filter.atTop (nhds 1)
```

### AppE.unstable

[View proof in AppE.lean, line 201](Nilpotent/AppE.lean#L201)

```lean
Nilpotent.AppE.unstable {r M b : ℝ} (hr : 0 < r) (hb : 0 < b) (he : b + M ^ 2 = r ^ 2) {p : ℝ} (hp : 0 < p)
  (hpt : p < √b) : Nilpotent.AppE.omegaSq r M p < 0
```

### AppE.bound_chain

[View proof in AppE.lean, line 145](Nilpotent/AppE.lean#L145)

```lean
Nilpotent.AppE.bound_chain {μ l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (hm : 0 ≤ μ ^ 2 + 9 / 4 - l ^ 2) :
  have x := Nilpotent.Signals.free μ;
  √(Nilpotent.Signals.Q μ l) / √(Nilpotent.Signals.Q μ x) ≤
      Real.exp (Real.pi * (x - l) / 2) * (Real.sinh (Real.pi * l / 2) / Real.sinh (Real.pi * x / 2)) ∧
    Real.exp (Real.pi * (x - l) / 2) * (Real.sinh (Real.pi * l / 2) / Real.sinh (Real.pi * x / 2)) =
        Nilpotent.Signals.D l / Nilpotent.Signals.D x ∧
      Nilpotent.Signals.D l / Nilpotent.Signals.D x ≤ 1
```

### AppE.exponent_comparison

[View proof in AppEPower.lean, line 137](Nilpotent/AppEPower.lean#L137)

```lean
Nilpotent.AppE.exponent_comparison (l : ℝ → ℝ) :
  Filter.Tendsto (fun μ => μ * (Real.pi * (l μ - μ) / 2 - Real.pi * (l μ - √(μ ^ 2 + 9 / 4)) / 2)) Filter.atTop
    (nhds (9 * Real.pi / 16))
```

### AppE.strict_via_derivatives

[View proof in AppE.lean, line 157](Nilpotent/AppE.lean#L157)

```lean
Nilpotent.AppE.strict_via_derivatives :
  StrictAntiOn (fun u => 2 * Real.log √(Nilpotent.Signals.Q u (Nilpotent.Signals.free u))) (Set.Ioi 0)
```

### AppE.integrable_rates

[View proof in AppE.lean, line 212](Nilpotent/AppE.lean#L212)

```lean
Nilpotent.AppE.integrable_rates {r M b H : ℝ} (hr : 0 < r) (hM : 0 < M) (hb : 0 < b) (hH : 0 < H)
  (h : b + M ^ 2 = r ^ 2) :
  IntervalIntegrable (fun p => √(-Nilpotent.AppE.omegaSq r M p) / (H * p)) MeasureTheory.volume 0 √b ∧
    IntervalIntegrable (Nilpotent.AppE.xIntegrand b M r H) MeasureTheory.volume 0 b
```
