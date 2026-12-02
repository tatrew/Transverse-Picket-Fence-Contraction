# Toeplitz Picket-Fence Formalization (Lean 4 + Mathlib4)

Machine-checked proofs accompanying `../paper/toeplitz_picket_fence.tex` (*Inscribed Squares via Transverse Picket-Fence Contractions: Lacunary Polar Weierstrass Curves and Warped Logarithmic Spirals*).

## Modules

- `ToeplitzPicket/Basic.lean`: linear square operator `F`, sharp $\ell^\infty$ bound (`norm_F_le`), exact trigonometric determinant identity (`det_squareMatrix_trig`), homothety & rotation degeneracy obstructions (`det_radial_eq_zero_of_isSquare`, `det_coil_eq_zero_of_isSquare`), and explicit Cramer's-rule operator norm bound (`norm_L_op_equiv_symm_le_cramer`).
- `ToeplitzPicket/ContractionLemma.lean`: transverse four-arc contraction lemma (`lemma_transverse_contraction`) via Mathlib4's `ContractingWith.exists_fixedPoint`, and Neumann-series operator stability (`neumann_inv_bound`).
- `ToeplitzPicket/Boss1Weierstrass.lean`: radial picket-fence theorem (`theorem_boss1_radial_picket`) with the $M_{N-1}$-free monotone needle construction, fast lacunarity for $a_n = 3^{-n}, \omega_n = 2^{n^2}$ (`superWeier_fast_lacunary`), global quartic-shear invertibility (`boss1Phi_left_inv`, `boss1Phi_right_inv`), exact base determinant $\det L_0 = -64$ (`boss1_det_L0`), and the unconditional theorem for the warped Super-Weierstrass curve at $N_0 = 0$ (`corollary_boss1_super_weierstrass`).
- `ToeplitzPicket/Boss2Spiral.lean`: concentric-coil spiral theorem covering **both Case A** (non-similarity $d\Phi_0$: `exists_nondeg_ellipse_square_of_not_similarity`, `theorem_boss2_spiral_caseA`, `theorem_boss2_infinite_squares_caseA`) and **Case B** ($d\Phi_0 = I$: `theorem_boss2_spiral_caseB`, `theorem_boss2_infinite_squares`), global right inverse (`boss2Phi_rightInv`), exact linear determinant limit $\lim_{r\to 0^+} \det L(r)/r = -7/10$ (`boss2_det_asymptotic`), logarithmic coil-gap decay $\Delta(r)/r^3 \to 0$ (`boss2LogG_gap_o_r3`), and the unconditional theorem for the warped logarithmic spiral (`corollary_boss2_log_spiral`).
- `ToeplitzPicket/Geometry.lean`: complete Part (1) geometric and measure-theoretic verification for both bosses plus strengthened distinct Euclidean side lengths and explicit double-spiral closure for Boss #2 — Jordan curve embedding (`boss1Gamma_jordan`), Matschke annulus violation at the origin (`boss1Gamma_outside_matschke`, exact `ratio > 6.5` in `boss1Gamma_outside_matschke_ratio65`) and for **every** interior center $c \in \operatorname{int}(\gamma)$ (`boss1Gamma_outside_matschke_all_centers`), planar Lebesgue measure $0$ (`boss1Gamma_measure_zero`, `boss2Spiral_measure_zero`, `boss2DoubleSpiral_measure_zero`), infinite $p$-variation for every $p > 0$ (`boss1Gamma_infinite_p_variation`, `boss2Spiral_infinite_p_variation`), left inverse & spiral embedding (`boss2Phi_leftInv`, `boss2Spiral_embedding`), explicit zero-area closed double logarithmic spiral Jordan curve (`boss2DoubleSpiral_jordan`), failure of local monotonicity at $0$ (`boss2Spiral_not_locally_monotone_at_zero`), exact divergence of the Liouville $1$-form integral (`boss2Spiral_liouville_diverges`), and infinitely many distinct $\ell^\infty$ and Euclidean side lengths (`boss2Spiral_infinite_side_lengths`, `boss2Spiral_infinite_eucl_side_lengths`).

## Build & Axiom Audit

```bash
lake exe cache get
lake build
lake env lean AuditAxioms.lean
```

All **38 audited theorems** across the 5 modules (`7,969` lines in `ToeplitzPicket/`) compile with zero `sorry` and depend solely on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
