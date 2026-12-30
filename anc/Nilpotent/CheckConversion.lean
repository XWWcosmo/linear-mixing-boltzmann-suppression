import Nilpotent.Saturation

/-! Nonzero conversion in the physical clock model at fixed mixing.
This is a neighbourhood result, with no claim about the size of that
neighbourhood at a specified finite splitting. -/
noncomputable section
namespace Nilpotent.Check
open Complex General General.Even Channels Reflection PairFamily Filter
open scoped Topology
local notation "J" => Fin 2

private theorem same_reflection {ρ μ : ℝ} {d : J → ℝ}
    (v : Vacuum (Toy.connection ρ) (M ρ μ) (Toy.gradient d))
    (r : Result v μ (mode ρ μ 0) (mode ρ μ 2)) {κ : ℝ}
    (hs : reflects (fun i => v.f.E (Toy.skew ρ) (herm ρ μ)
        (Toy.symmetric d) 0 (v.u i)) (Toy.S κ)) : r.S = Toy.S κ := by
  obtain ⟨ha,hb⟩ := v.symplectic (Toy.skew ρ) (herm ρ μ) (Toy.symmetric d)
  have hi := LinearMap.injective_iff_surjective.mpr (complete v.u ha hb)
  ext i j
  have h := (r.turn 0 j).symm.trans
    (v.f.boundary (Toy.skew ρ) (herm ρ μ) (Toy.symmetric d) hs 0 j)
  have e : ((0: J → ℂ), fun i => r.S i j) = (0, fun i => Toy.S κ i j) := by
    apply hi
    simpa [synth,v.f.initial] using (neg_injective h)
  exact congrFun (congrArg Prod.snd e) i

/-- For any unequal positive speeds coalescing at c, with μ and ρ fixed,
the two logarithmic shifts vanish while the actual clock residue is
eventually nonzero. The common-speed limit is imposed only on G. -/
theorem nonzero_near {ρ μ : ℝ} (hρ : ρ ≠ 0) (hμ : 0 < μ)
    (d : ℕ → J → ℝ) (hd : ∀ n i, 0 < d n i)
    (hlt : ∀ n, d n 0 < d n 1) {c : ℝ} (hc : 0 < c)
    (ht : Tendsto d atTop (𝓝 (fun _ => c))) :
    ∃ (v : ∀ n, Vacuum (Toy.connection ρ) (M ρ μ) (Toy.gradient (d n)))
      (r : ∀ n, Result (v n) μ (mode ρ μ 0) (mode ρ μ 2)) (κ : ℕ → ℝ),
      (∀ n, (v n).d = d n ∧ (v n).ν = 0 ∧ (r n).S = Toy.S (κ n)) ∧
      Tendsto (fun n => |κ n|) atTop (𝓝 (2 * Real.sinh (Real.pi*|ρ|/2))) ∧
      ∀ᶠ n in atTop, κ n ≠ 0 ∧
        let a := proj (cseries (I*μ) (r n).w 0) (v n).u (r n).ε
        let x := readout (cseries (-3/2) (r n).p 0) (v n).u
        0 < 2 * ‖((r n).w 0).1 1 * innerRow x a‖^2 := by
  obtain ⟨v,κ,hv,hlim⟩ := Toy.collision ρ (herm ρ μ) d hd hlt hc ht
  have hs (j : Fin 4) (hj : j ≠ 0) : (roots μ j).re < 3/2 := by
    fin_cases j <;> norm_num [roots,div_ofNat_re] at *
  have hr (n : ℕ) : Nonempty (Result (v n) μ (mode ρ μ 0) (mode ρ μ 2)) := by
    have e := vacuum_bound (Toy.skew ρ) (herm ρ μ) (Toy.symmetric (d n)) (v n)
      (basis ρ hμ) (spectral ρ hμ) (gap (basis ρ hμ) (spectral ρ hμ) (separation μ))
      0 rfl hs 2 hμ rfl (fun _ _ e e' => injective hμ (e.trans e'.symm))
    simpa only [basis,Module.Basis.mk_apply] using e
  let r := fun n => Classical.choice (hr n)
  have hS (n) : (r n).S = Toy.S (κ n) := same_reflection _ _ (hv n).2.2.2
  refine ⟨v,r,κ,fun n => ⟨(hv n).1,(hv n).2.1,hS n⟩,hlim,?_⟩
  have hpos : 0 < 2 * Real.sinh (Real.pi*|ρ|/2) :=
    mul_pos two_pos (Real.sinh_pos_iff.mpr (by positivity))
  filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with n hn
  have hk := abs_pos.mp hn
  refine ⟨hk,?_⟩
  have h := Toy.equal_overlap (κ:=κ n) hμ (r n).unit (hS n ▸ (r n).freeze)
    (hS n ▸ (r n).reflected) ((r n).difference.trans (normalized hμ (r n)).1) (r n).conjugate
  have he : ((r n).w 0).1 1 = ofReal ((r n).a*(4*μ^2+9)) := by simp [(r n).start,mode]
  dsimp only
  rw [norm_mul,mul_pow,he,norm_real,Real.norm_eq_abs,sq_abs,h]
  have := (r n).pos
  have := Real.sinh_pos_iff.mpr (show 0 < 2*Real.pi*μ by positivity)
  positivity

end Nilpotent.Check
