# My Chemical Romance in Multifield Inflation: How Much Can Linear Mixing Lift Boltzmann Suppression?

Xiangwei Wang and Yi Wang

**[Version 1](https://github.com/XWWcosmo/linear-mixing-boltzmann-suppression/releases/tag/v1)** · 30 December 2026 · [DOI 10.5281/zenodo.25793714](https://doi.org/10.5281/zenodo.25793714)

**[Read the interactive paper](https://xwwcosmo.github.io/linear-mixing-boltzmann-suppression/)** · [PDF](paper.pdf) · [Browse Lean proofs](anc/Nilpotent/) · [Theorem index](anc/STATEMENTS.md) · [Download ZIP](https://github.com/XWWcosmo/linear-mixing-boltzmann-suppression/archive/refs/heads/main.zip)

Vary the parameters in Figure 5 and follow numbered equations to their Lean proofs. To read offline, extract the ZIP and open [index.html](index.html).

[![Figure 2. The elephant can carry the ant, but the ant cannot carry the elephant.](figures/fig2.svg)](paper.pdf#page=20)

**Figure 2. [Generalised Hermitian analyticity at unequal sound speeds](https://xwwcosmo.github.io/linear-mixing-boltzmann-suppression/#section-4-2).** The elephant (slow wave) can carry the ant (fast wave). Along the positive imaginary axis, a fast component leaves the slow wave’s leading decay unchanged, so $S_{21}$ may be nonzero. A slow component would dominate the fast wave, forcing $S_{12}=0$.

## Abstract

In de Sitter space with expansion rate $H$, we consider one shift-symmetric clock and other decaying entropy fields with constant masses and mixings. For positive squared sound speeds, analytic continuation pairs superpositions of incoming vacuum waves through a reflection matrix $S$. At frequency $\mu H$, each singular value of $S$ multiplies the Boltzmann factor $e^{-\pi\mu}$ relating the late-time branch magnitudes of the two paired waves. Conversion between waves of unequal speeds can split these singular values. The frozen clock selects a single superposition of incoming waves. We show that a heavy mode overlaps with the clock only through interference between contributions with different singular values. At or above a mixing-dependent frequency threshold, the largest singular value sets a sharp bound on each overlap. Supposing that all entropy modes form pairs with late-time scaling exponents $3/2\pm i\mu_j$ for distinct $\mu_j>0$, and the $3/2+i\mu_j$ branch of each pair has positive canonical norm, if one mode saturates its bound, all other overlaps vanish. At unit sound speed, the fastest rotation in field space sets the largest singular value. For nonnegative bare squared masses, the clock overlap of the mode at the highest frequency $\mu_{\max}H$ of the full system falls at least as fast as $e^{-\pi\mu_{\max}/2}$ for $\mu_{\max}\gg1$ under the same set of assumptions.

## From the paper to the proofs

The [theorem index](anc/STATEMENTS.md) gives the precise assumptions and conclusions of 112 selected results from Appendices A–E. Each entry links to its proof. The names below are in the `Nilpotent` namespace.

| Paper | Result | Lean source |
| --- | --- | --- |
| (4.19) | Sharp bound on a single clock overlap | [`AppA.simple_bound`](anc/Nilpotent/AppASimple.lean#L82) |
| (4.20) | Signed sum rule for clock overlaps | [`AppA.sum_from_modes`](anc/Nilpotent/AppA.lean#L81) |
| Appendix A | Saturation with positive signs | [`Check.positive_saturation`](anc/Nilpotent/CheckSaturation.lean#L28) |
| (6.10) | Highest-frequency bound | [`Highest.physical`](anc/Nilpotent/Highest.lean#L265) |
| (E.1) | Unit-amplitude threshold | [`AppE.E1`](anc/Nilpotent/AppE.lean#L134) |

The formal proofs cover the mathematical statements under their stated hypotheses. The physical interpretation of those hypotheses and the numerical integration in Appendix B.1 are separate.

## Verify the proofs

Use Linux with Bash 4 or later, Git, Python 3.9 or later and [elan](https://github.com/leanprover/elan). From the root of the downloaded repository, run

```bash
cd anc
bash verify.sh
```

The [verification guide](anc/README.md) describes the pinned Lean 4.36.0 and Mathlib versions and the [axiom audit](anc/Nilpotent/Audit.lean). The script prints the SHA-256 fingerprint of all 189 Lean files. Its first 12 characters should match `1b953398cd17` in footnote 18.

## Paper information

**Primary subject**  hep-th (High Energy Physics – Theory)

**Cross-listed subjects**  astro-ph.CO (Cosmology and Nongalactic Astrophysics), gr-qc (General Relativity and Quantum Cosmology)

**Suggested citation**  Xiangwei Wang and Yi Wang (2026). *My Chemical Romance in Multifield Inflation: How Much Can Linear Mixing Lift Boltzmann Suppression?* Version 1. Zenodo. [https://doi.org/10.5281/zenodo.25793714](https://doi.org/10.5281/zenodo.25793714)

**Licenses**  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the paper and figures. [MIT](anc/LICENSE) for the Lean code and verifier. See [licensing details](LICENSE.md).
