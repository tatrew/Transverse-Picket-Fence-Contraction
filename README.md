# Inscribed Squares via Transverse Picket-Fence Contractions

[![Lean 4 Verification](https://github.com/tatrew/Transverse-Picket-Fence-Contraction/actions/workflows/lean.yml/badge.svg)](https://github.com/tatrew/Transverse-Picket-Fence-Contraction/actions/workflows/lean.yml)

**Author:** Elmir Salikhzyanov

Companion LaTeX manuscript and complete **Lean 4 (`v4.37.0-rc1`) + Mathlib4** formalization for:

> *Inscribed Squares via Transverse Picket-Fence Contractions: Lacunary Polar Weierstrass Curves and Warped Logarithmic Spirals*

- **Manuscript (PDF):** [`paper/toeplitz_picket_fence.pdf`](paper/toeplitz_picket_fence.pdf) (10 pages)
- **LaTeX Source:** [`paper/toeplitz_picket_fence.tex`](paper/toeplitz_picket_fence.tex)
- **Lean 4 Project:** [`toeplitz_lean/`](toeplitz_lean/) — **5,638 lines** across 5 modules, **28 audited theorems**, **0 `sorry`**, **0 custom axioms**.

---

## Overview

Toeplitz's inscribed square problem (1911) asks whether every continuous Jordan curve in $\mathbb{R}^2$ contains the four vertices of a non-degenerate square. Following recent breakthroughs resolving all rectifiable curves (Asano–Ike, `arXiv:2412.21057`) and all Jordan curves of finite $p$-variation for $1 \le p < 2$ (Li–Pan, `arXiv:2609.04918`), the remaining frontier consists of asymmetric zero-area curves of infinite $p$-variation for all $p < 2$.

We introduce a unified, elementary perturbation framework—the **transverse picket-fence contraction**—built on a single Banach fixed-point lemma on $(\mathbb{R}^2)^4$ and an explicit trigonometric formula for the $4 \times 4$ square Jacobian:

1. **Symmetry Obstruction (Proposition 1.2):** For purely radial or concentric-circle foliations ($\Phi = \mathrm{id}$), the $4 \times 4$ square Jacobian vanishes identically on every square due to infinitesimal homothety and rotation invariance. A nonlinear diffeomorphism $\Phi$ breaks both symmetries and restores transversality ($\det L \neq 0$).
2. **Warped Super-Weierstrass Curve — Boss #1 (Theorem 3.1 & Corollary 3.3):** Using a quartic polynomial shear $\Phi_{\mathrm{B1}}$ and $r(\theta) = 1 + \sum_{n=1}^\infty 3^{-(n+30)} \cos(2^{(n+30)^2}\theta + n)$, we prove unconditionally (starting at $N_0 = 0$ with $\det L_0 = -64$) that $\gamma = \Phi_{\mathrm{B1}}(r(\theta) e_r(\theta))$ is a zero-area Jordan curve of infinite $p$-variation for every $p > 0$, violates Matschke's $1 + \sqrt{2}$ annulus bound (ratio $> 6.5$), and admits an explicit constructively converging sequence of inscribed squares limiting to a square of $\ell^\infty$-side length $\ge \frac{1}{2}$—even though smooth tangential transversality at $Q^{(0)}$ fails by Proposition 1.2(2).
3. **Warped Logarithmic Spiral — Boss #2 (Theorem 4.1 & Corollary 4.2):** Using a quadratic shear $\Phi_{\mathrm{B2}}$ and $g(\theta) = 1/\ln(\theta + 3)$ ($\theta \ge 0$), we prove in a single contraction step that every Jordan curve containing the zero-area, infinite-$p$-variation ($\forall p > 0$) spiral arm $\Phi_{\mathrm{B2}}(g(\theta) e_r(\theta))$ unconditionally contains infinitely many inscribed squares of pairwise distinct side lengths.

---

## Formally Verified Theorems (28/28 in Lean 4)

Every result below compiles cleanly with `0 sorry` and depends exclusively on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`). Only Case A of Theorem 4.1 (and the elementary $C^\infty$/$\det J \equiv 1$ remarks for the polynomial shears $\Phi_{\mathrm{B1}}, \Phi_{\mathrm{B2}}$) is proved purely analytically in the text.

| Module | Paper Result | Lean 4 Identifier |
| :--- | :--- | :--- |
| [`Basic.lean`](toeplitz_lean/ToeplitzPicket/Basic.lean) | Bound (1): $\|F(E)\|_\infty \le 4 \max_k \|E_k\|_\infty$ | `norm_F_le` |
| | Prop. 1.2(1): Trigonometric $\det L$ identity | `det_squareMatrix_trig` |
| | Prop. 1.2(2): Radial homothety degeneracy | `det_radial_eq_zero_of_isSquare` |
| | Prop. 1.2(2): Tangential rotation degeneracy | `det_coil_eq_zero_of_isSquare` |
| | Explicit Cramer operator norm bound | `norm_L_op_equiv_symm_le_cramer` |
| [`ContractionLemma.lean`](toeplitz_lean/ToeplitzPicket/ContractionLemma.lean) | Lemma 2.1: Transverse four-arc contraction | `lemma_transverse_contraction` |
| | Neumann-series inverse stability | `neumann_inv_bound` |
| [`Boss1Weierstrass.lean`](toeplitz_lean/ToeplitzPicket/Boss1Weierstrass.lean) | Theorem 3.1: Radial picket-fence theorem | `theorem_boss1_radial_picket` |
| | Example 3.2: Super-Weierstrass lacunarity rates | `superWeier_fast_lacunary` |
| | Cor. 3.3(1): Global left inverse of $\Phi_{\mathrm{B1}}$ | `boss1Phi_left_inv` |
| | Cor. 3.3(1): Global right inverse of $\Phi_{\mathrm{B1}}$ | `boss1Phi_right_inv` |
| | Cor. 3.3(2): Base determinant $\det L_0 = -64$ | `boss1_det_L0` |
| | Cor. 3.3(2): Unconditional square (side $\ge \frac{1}{2}$) | `corollary_boss1_super_weierstrass` |
| [`Boss2Spiral.lean`](toeplitz_lean/ToeplitzPicket/Boss2Spiral.lean) | Theorem 4.1 (Case B): Single-step coil theorem | `theorem_boss2_spiral_caseB` |
| | Theorem 4.1: Infinitely many squares | `theorem_boss2_infinite_squares` |
| | Cor. 4.2(1): Global right inverse of $\Phi_{\mathrm{B2}}$ | `boss2Phi_rightInv` |
| | Cor. 4.2(2): $\lim_{r\to 0^+} \det L(r)/r = -7/10$ | `boss2_det_asymptotic` |
| | Cor. 4.2(2): Coil gap $\Delta(r) = o(r^3)$ | `boss2LogG_gap_o_r3` |
| | Cor. 4.2(2): Unconditional $\infty$ squares on spiral | `corollary_boss2_log_spiral` |
| [`Geometry.lean`](toeplitz_lean/ToeplitzPicket/Geometry.lean) | Cor. 3.3(1): Jordan curve embedding | `boss1Gamma_jordan` |
| | Cor. 3.3(1): Outside Matschke $1 + \sqrt{2}$ annulus | `boss1Gamma_outside_matschke` |
| | Cor. 3.3(1): Planar Lebesgue measure $0$ (`volume`) | `boss1Gamma_measure_zero` |
| | Cor. 3.3(1): Infinite $p$-variation ($\forall p > 0$) | `boss1Gamma_infinite_p_variation` |
| | Cor. 4.2(1): Global left inverse of $\Phi_{\mathrm{B2}}$ | `boss2Phi_leftInv` |
| | Cor. 4.2(1): Injective spiral embedding (avoids $0$) | `boss2Spiral_embedding` |
| | Cor. 4.2(1): Planar Lebesgue measure $0$ (`volume`) | `boss2Spiral_measure_zero` |
| | Cor. 4.2(1): Infinite $p$-variation ($\forall p > 0$) | `boss2Spiral_infinite_p_variation` |
| | Cor. 4.2(2): Infinitely many distinct side lengths | `boss2Spiral_infinite_side_lengths` |

---

## Reproducing the Verification Locally

Requires [elan](https://github.com/leanprover/elan) (which automatically installs the toolchain pinned in [`toeplitz_lean/lean-toolchain`](toeplitz_lean/lean-toolchain)):

```bash
cd toeplitz_lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
```

To check for any `sorry` or custom `axiom` declarations across the Lean codebase:

```bash
grep -rnE --include='*.lean' --exclude-dir='.lake' '\b(sorry|axiom)\b' toeplitz_lean/
```
