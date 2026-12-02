# Inscribed Squares via Transverse Picket-Fence Contractions

[![Lean 4 Verification](https://github.com/tatrew/Transverse-Picket-Fence-Contraction/actions/workflows/lean.yml/badge.svg)](https://github.com/tatrew/Transverse-Picket-Fence-Contraction/actions/workflows/lean.yml)

**Author:** Elmir Salikhzyanov — QAIRU (Qazaq AI Research University)

Companion LaTeX manuscript and complete **Lean 4 (`v4.37.0-rc1`) + Mathlib4** formalization for:

> *Inscribed Squares via Transverse Picket-Fence Contractions: Lacunary Polar Weierstrass Curves and Warped Logarithmic Spirals*

- **Manuscript (PDF):** [`paper/toeplitz_picket_fence.pdf`](paper/toeplitz_picket_fence.pdf) (14.4 pages in standard 10pt AMS/PAMS `amsart` layout, with vector TikZ figures and comparison table)
- **LaTeX Source:** [`paper/toeplitz_picket_fence.tex`](paper/toeplitz_picket_fence.tex)
- **Lean 4 Project:** [`toeplitz_lean/`](toeplitz_lean/) — **7,969 lines** across 5 modules, **38 audited theorems**, **0 `sorry`**, **0 custom axioms**.

---

## Overview & Position Relative to Recent Literature

Toeplitz's inscribed square problem (1911) asks whether every continuous Jordan curve in $\mathbb{R}^2$ contains the four vertices of a non-degenerate square. Landmark results have settled the conjecture for locally monotone curves (Stromquist 1989), curves in thin annuli of ratio $< 1 + \sqrt{2}$ (Matschke 2010/2014), unions of two Lipschitz graphs with constant $< 1$ (Tao 2017), smooth curves (Greene–Lobb 2021), all rectifiable curves and all Jordan curves admitting a continuous Legendrian lift (Asano–Ike, `arXiv:2412.21057`, Theorem 1.1), and all Jordan curves of finite $p$-variation for $1 \le p < 2$ (Li–Pan, `arXiv:2609.04918`).

We introduce a unified, elementary perturbation framework—the **transverse picket-fence contraction**—built on a single Banach fixed-point lemma on $(\mathbb{R}^2)^4$ and an explicit trigonometric formula for the $4 \times 4$ square Jacobian:

1. **Symmetry Obstruction (Proposition 1.2):** For purely radial or concentric-circle foliations ($\Phi = \mathrm{id}$), the $4 \times 4$ square Jacobian vanishes identically on every square due to infinitesimal homothety and rotation invariance. A nonlinear diffeomorphism $\Phi$ breaks both symmetries and restores transversality ($\det L \neq 0$).
2. **Warped Super-Weierstrass Curve — Boss #1 (Theorem 3.1 & Corollary 3.3):** Using a quartic shear $\Phi_{\mathrm{B1}}$ and $r(\theta) = 1 + \sum_{n=1}^\infty 3^{-(n+30)} \cos(2^{(n+30)^2}\theta + n)$, we prove unconditionally (at $N_0 = 0$, $\det L_0 = -64$) that $\gamma = \Phi_{\mathrm{B1}}(r(\theta) e_r(\theta))$ is a zero-area Jordan curve that is **nowhere locally monotone** (outside Stromquist), has infinite $p$-variation for every $p > 0$ (outside Li–Pan), and violates Matschke's $1 + \sqrt{2}$ annulus bound for **every interior center** $c \in \operatorname{int}(\gamma)$ (ratio $> 3.56 > 1 + \sqrt{2}$; at $c = 0$, ratio $> 6.5$). While warped polar curves still admit a continuous Legendrian lift in the sense of Asano–Ike Theorem 1.1, our method yields an elementary, locally unique, constructively converging Cauchy sequence of squares $Q^{(N)} \to Q^{(\infty)}$ near $Q^{(0)}$ with rate $O(\omega_N^{-1})$ and certified side length $\ge \frac{1}{2}$—even though smooth tangential transversality at $Q^{(0)}$ fails by Proposition 1.2(2).
3. **Warped Logarithmic Double Spiral — Boss #2 (Theorem 4.1 & Corollary 4.2):** Using a quadratic shear $\Phi_{\mathrm{B2}}$ and $g(\theta) = 1/\ln(\theta + 3)$ ($\theta \ge 0$), the spiral arm $\Phi_{\mathrm{B2}}(\sigma)$ embeds into an **explicit zero-area closed double logarithmic spiral Jordan curve** $\gamma_{\mathrm{B2}}$ with second arm $\sigma_2(\theta) = e_r(\theta)/\ln(\theta + 3 + \pi)$. Every Jordan curve containing $\Phi_{\mathrm{B2}}(\sigma)$ fails local monotonicity at $0$ (outside Stromquist), has infinite $p$-variation for every $p > 0$ (outside Li–Pan), and has a **divergent Liouville 1-form integral**
   $$\int_0^T (\Phi_{\mathrm{B2}} \circ \sigma)^*\lambda = \frac{1}{2}\int_0^T \frac{d\theta}{(\ln(\theta+3))^2} + H_{\mathrm{B2}}(\sigma(T)) - H_{\mathrm{B2}}(\sigma(0)) \xrightarrow{T \to \infty} +\infty,$$
   which by a tubular-neighborhood Green's-theorem argument rules out **every** $C^0$-approximating sequence of smooth Jordan curves with uniformly convergent Liouville primitives—placing this family **strictly outside Stromquist, Matschke, Tao, Li–Pan, and Asano–Ike's general Theorem 1.1**. Theorem 4.1 (both Case A for non-similarity $d\Phi_0$ and Case B for $d\Phi_0 = I$) applies in a single contraction step and produces infinitely many inscribed squares of pairwise distinct **Euclidean** (and $\ell^\infty$) side lengths.

---

## Formally Verified Theorems (38/38 in Lean 4)

Every result below compiles cleanly with `0 sorry` and depends exclusively on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`). Only the elementary $C^\infty$/$\det J \equiv 1$ remarks for $\Phi_{\mathrm{B1}}, \Phi_{\mathrm{B2}}$, the nowhere-local-monotonicity argument for Boss #1, and the Green's-theorem approximation bridge to Asano–Ike Theorem 1.1 are proved purely analytically in the text.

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
| [`Boss2Spiral.lean`](toeplitz_lean/ToeplitzPicket/Boss2Spiral.lean) | Theorem 4.1 (Case A): Non-circular ellipse square ($\det L \neq 0$) | `exists_nondeg_ellipse_square_of_not_similarity` |
| | Theorem 4.1 (Case A): Single-step coil theorem | `theorem_boss2_spiral_caseA` |
| | Theorem 4.1 (Case A): Infinitely many squares | `theorem_boss2_infinite_squares_caseA` |
| | Theorem 4.1 (Case B): Single-step coil theorem | `theorem_boss2_spiral_caseB` |
| | Theorem 4.1 (Case B): Infinitely many squares | `theorem_boss2_infinite_squares` |
| | Cor. 4.2(1): Global right inverse of $\Phi_{\mathrm{B2}}$ | `boss2Phi_rightInv` |
| | Cor. 4.2(2): $\lim_{r\to 0^+} \det L(r)/r = -7/10$ | `boss2_det_asymptotic` |
| | Cor. 4.2(2): Coil gap $\Delta(r) = o(r^3)$ | `boss2LogG_gap_o_r3` |
| | Cor. 4.2(2): Unconditional $\infty$ squares on spiral | `corollary_boss2_log_spiral` |
| [`Geometry.lean`](toeplitz_lean/ToeplitzPicket/Geometry.lean) | Cor. 3.3(1): Jordan curve embedding | `boss1Gamma_jordan` |
| | Cor. 3.3(1): Matschke $> 1 + \sqrt{2}$ ($c = 0$) | `boss1Gamma_outside_matschke` |
| | Cor. 3.3(1): Matschke $> 6.5$ ($c = 0$) | `boss1Gamma_outside_matschke_ratio65` |
| | Cor. 3.3(1): Matschke $> 1 + \sqrt{2}$ ($\forall c \in \operatorname{int}\gamma$) | `boss1Gamma_outside_matschke_all_centers` |
| | Cor. 3.3(1): Planar Lebesgue measure $0$ (`volume`) | `boss1Gamma_measure_zero` |
| | Cor. 3.3(1): Infinite $p$-variation ($\forall p > 0$) | `boss1Gamma_infinite_p_variation` |
| | Cor. 4.2(1): Global left inverse of $\Phi_{\mathrm{B2}}$ | `boss2Phi_leftInv` |
| | Cor. 4.2(1): Injective spiral embedding (avoids $0$) | `boss2Spiral_embedding` |
| | Cor. 4.2(1): Spiral arm planar Lebesgue measure $0$ | `boss2Spiral_measure_zero` |
| | Cor. 4.2(1): Infinite $p$-variation ($\forall p > 0$) | `boss2Spiral_infinite_p_variation` |
| | Cor. 4.2(1): Divergent Liouville 1-form integral | `boss2Spiral_liouville_diverges` |
| | Cor. 4.2(2): Infinitely many distinct $\ell^\infty$ side lengths | `boss2Spiral_infinite_side_lengths` |
| | Cor. 4.2(2): Infinitely many distinct Euclidean side lengths | `boss2Spiral_infinite_eucl_side_lengths` |
| | Cor. 4.2(1): Explicit closed double spiral Jordan curve $\gamma_{\mathrm{B2}}$ | `boss2DoubleSpiral_jordan` |
| | Cor. 4.2(1): Double spiral $\gamma_{\mathrm{B2}}$ planar Lebesgue measure $0$ | `boss2DoubleSpiral_measure_zero` |
| | Cor. 4.2(1): Failure of local monotonicity at $0$ | `boss2Spiral_not_locally_monotone_at_zero` |

---

## Reproducing the Verification Locally

Requires [elan](https://github.com/leanprover/elan) (which automatically installs the toolchain pinned in [`toeplitz_lean/lean-toolchain`](toeplitz_lean/lean-toolchain)):

```bash
cd toeplitz_lean
lake exe cache get
lake build
lake env lean AuditAxioms.lean
```

To verify zero `sorry` and zero custom `axiom` declarations across the Lean codebase:

```bash
grep -rnE --include='*.lean' --exclude-dir='.lake' '\b(sorry|axiom)\b' toeplitz_lean/
```

---

## Declaration of AI Assistance

The core mathematical ideas, geometric constructions, and overall proof strategy were conceived and directed by the author. AI coding and writing assistants were used to help write and debug the Lean 4 / Mathlib4 formalization, tighten auxiliary analytic estimates and supplementary arguments, and assist with LaTeX typesetting, literature comparison formatting, and TikZ figure generation. All 38 formal theorems are independently checked by the Lean 4 kernel (`0 sorry`, standard axioms only), and the author takes full responsibility for all mathematical claims and proofs.
