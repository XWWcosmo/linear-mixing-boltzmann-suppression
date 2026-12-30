# Lean proofs for My Chemical Romance in Multifield Inflation: How Much Can Linear Mixing Lift Boltzmann Suppression?

Xiangwei Wang and Yi Wang

[Paper](../paper.pdf) · [Proof index](STATEMENTS.md) · [All Lean modules](Nilpotent/)

These files accompany Appendices A-E of *My Chemical Romance in Multifield Inflation: How Much Can Linear Mixing Lift Boltzmann Suppression?*. The [theorem index](STATEMENTS.md) gives the exact Lean types of 112 selected results. The numerical integrations and the physical interpretation of the mathematical hypotheses are outside the proof audit.

## Theorems identified in Appendix E

All names below are in the `Nilpotent` namespace.

| Result | Theorem | Source |
|---|---|---|
| Single-pair overlap bound | `AppA.simple_bound` | [AppASimple.lean](Nilpotent/AppASimple.lean#L82) |
| Signed sum rule | `AppA.sum_from_modes` | [AppA.lean](Nilpotent/AppA.lean#L81) |
| Highest-frequency bound | `Highest.physical` | [Highest.lean](Nilpotent/Highest.lean#L265) |

The algebraic sum rule is [AppA.sum_rule](Nilpotent/AppASum.lean#L250). For the equality condition when all signs are positive, see [Check.positive_saturation](Nilpotent/CheckSaturation.lean#L28).

## Verification

From the repository root, change into `anc`. Use Linux with Bash 4 or later, Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan). The toolchain file selects Lean 4.36.0. Lake pins Mathlib v4.36.0 and its dependencies. The initial run may need to download the toolchain, packages and Mathlib cache.

```bash
bash verify.sh
```

For a machine with limited memory, use `JOBS=2 bash verify.sh`. The [verifier](Nilpotent/check.py) compiles 188 proof modules into a fresh directory with warnings treated as errors. [Audit.lean](Nilpotent/Audit.lean) checks the transitive axiom dependencies of all 4,493 declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The first line of the verification output identifies the source tree. The digest covers the 189 files matching `Nilpotent/*.lean`, including the audit driver. For each file in ascending filename order, hash the filename, a zero byte, the file contents and a zero byte into one SHA-256 stream.

```text
1b953398cd17e3ac869dfe2a0233dd4d82a9ba46bb48c5ad8553905885c16873
```

## Module guide

| Appendix | Topics | Entry points |
|---|---|---|
| A | Symplectic orthogonality, clock overlaps, sum rule | [AppASimple](Nilpotent/AppASimple.lean), [AppA](Nilpotent/AppA.lean), [RespFull](Nilpotent/RespFull.lean) |
| B | Analytic continuation, reflection, coinciding sound speeds | [AppBPair](Nilpotent/AppBPair.lean), [AppBDecay](Nilpotent/AppBDecay.lean), [AppBCollision](Nilpotent/AppBCollision.lean) |
| C | Frozen clock and commutators | [AppCOperator](Nilpotent/AppCOperator.lean), [AppMomentum](Nilpotent/AppMomentum.lean) |
| D | Entropy stability and highest-frequency bound | [AppD](Nilpotent/AppD.lean), [AppDLimit](Nilpotent/AppDLimit.lean), [AppDGap](Nilpotent/AppDGap.lean) |
| E | Growth, fixed bare mass and the unit-amplitude threshold | [AppEGrowth](Nilpotent/AppEGrowth.lean), [AppEPower](Nilpotent/AppEPower.lean), [AppE](Nilpotent/AppE.lean) |

## License

The Lean code and verification scripts are available under the [MIT License](LICENSE).
