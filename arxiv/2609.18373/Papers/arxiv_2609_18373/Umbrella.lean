module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, "The sharp step-size constant for
one-call reflection splittings on monotone inclusions", arXiv:2609.18373 (v1),
https://arxiv.org/abs/2609.18373. Original paper copyright (c) 2026 Yekini Shehu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_18373.PhaseDiagram
public import Papers.arxiv_2609_18373.StepSizeSharpness

/-!
# The Sharp Step-Size Constant for One-Call Reflection Splittings on Monotone Inclusions

Lean 4 (`v4.36.0-rc2`) formalization of Yekini Shehu, *"The sharp step-size constant for one-call
reflection splittings on monotone inclusions"* (`arXiv:2609.18373v1`,
`main.tex`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem` axioms, zero open-conjecture
hypotheses, and zero `sorry`s.

## Mathematical Overview

For a real Hilbert space $\mathcal{H}$, a maximally monotone operator
$A : \mathcal{H} \rightrightarrows \mathcal{H}$, and a single-valued monotone $L$-Lipschitz
operator $B : \mathcal{H} \to \mathcal{H}$ with $\mathrm{zer}(A + B) \ne \emptyset$, the
forward-reflected-backward (FRB) method of Malitsky and Tam (`MonotoneOperator.frbIter`) and the
reflected-forward-backward (RFB) method of Cevher and Vũ (`MonotoneOperator.rfbIter`) update
iterates via
$$x_{k+1} = J_{\lambda A}\bigl(x_k - 2\lambda B(x_k) + \lambda B(x_{k-1})\bigr)
  \quad \text{and} \quad
  x_{k+1} = J_{\lambda A}\bigl(x_k - \lambda B(2x_k - x_{k-1})\bigr).$$

This formalization establishes:
1. **Unconditional Hilbert-space weak convergence of FRB** (`PaperLib` foundation
   `PaperLib.Optimization.MonotoneOperator.ReflectedSplitting`): exact coincidence of RFB and
   FRB on affine and linear operators (`rfbIter_eq_frbIter_affineMap`,
   `rfbIter_eq_frbIter_continuousLinearMap`), together with Malitsky–Tam Theorem 2.5
   (`IsMaximalMonotone.existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_frbIter`) proving weak
   convergence to a unique zero of $A + B$ for all $\lambda \in (0, \frac{1}{2L})$ in any real
   Hilbert space.
2. **Complex quadratic Schur–Cohn stability and two-step recurrences** (`PaperLib` foundation
   `PaperLib.Analysis.Complex.QuadraticRecurrence`): exact Vieta root factorization of
   `Complex.schurCohnBezoutian`, bidirectional unit-disk stability, saddle instability, and
   unit-circle boundary criteria, and Binet/convergence/oscillation/divergence dynamics for
   `Complex.twoStepRec`.
3. **Sharpness of the uniform step-size constant $\frac{1}{2L}$** (`StepSizeSharpness`): on the
   planar Hilbert space `EuclideanSpace ℝ (Fin 2)` with $\pi/2$ rotation `planeRotJ` and matched
   skew operators $A = L J$, $B = L J$ ($L > 0$), both FRB and RFB fail to converge on an open
   dense generic initial-data set for every $\lambda \ge \frac{1}{2L}$
   (`matchedSkew_not_converge_of_ge_inv_two_mul`), diverge geometrically for every
   $\lambda > \frac{1}{2L}$ (`matchedSkew_geom_diverge_of_gt_inv_two_mul`), and satisfy
   `IsUniformFRBStepConstant L lamBar ↔ lamBar ≤ 1 / (2 * L)` (`isUniformFRBStepConstant_iff`,
   `sSup_isUniformFRBStepConstant`, `le_inv_two_mul_of_isUniformRFBStepConstant`).
4. **Exact threshold curve for the skew-rotation family $A = \gamma J$, $B = J$**
   (`StepSizeSharpness`): universal convergence to $0$ for $\lambda \in (0, \lambda^\star(\gamma))$,
   generic geometric divergence for $\lambda > \lambda^\star(\gamma)$, boundary persistent
   oscillation at $\lambda = \lambda^\star(\gamma)$, and exact values
   $\lambda^\star(0) = \lambda^\star(2) = 1 / \sqrt{3}$ and global minimum
   $\lambda^\star(1) = 1 / 2$ (`skewRotThreshold`, `tendsto_frbIter_skewRot_zero_of_lt`,
   `geom_diverge_frbIter_skewRot_of_gt`, `sInf_skewRotThreshold_Ici`).
5. **Complete phase diagram for $A = a I + \gamma J$, $B = J$ ($a \ge 0$, $\gamma \in \mathbb{R}$)**
   (`PhaseDiagram`): cubic boundary polynomial `phaseCubic` and exact threshold `phaseThreshold`,
   subcritical universal convergence (including the degenerate semisimple $r_1 = 1$ case at
   $(a, \gamma) = (0, -1)$ where $\mathrm{zer}(A + B) = \mathbb{R}^2$), supercritical geometric
   divergence, unique global worst case
   $\min_{a \ge 0, \gamma \in \mathbb{R}} \lambda^\star(a, \gamma) = \lambda^\star(0, 1)$
   $= \frac{1}{2}$ (`half_le_phaseThreshold`, `phaseThreshold_eq_half_iff`,
   `half_lt_phaseThreshold_of_pos`, `sInf_phaseThreshold_halfPlane`), section agreement
   `phaseThreshold_zero_eq_skewRotThreshold`, solvable benchmark $(a, \gamma) = (1, 0)$, and strict
   monotonicity along $\gamma = 0$ (`strictMono_phaseThreshold_zero_of_lt_top`,
   `monotoneOn_phaseThreshold_zero`).

## Main declarations

- **Planar operators & complex isometry (`PlaneOperators`)**:
  `MonotoneOperator.planeComplexEquiv`, `MonotoneOperator.planeRotJ`,
  `MonotoneOperator.normalPlaneCLM`, `MonotoneOperator.normalPlaneOp`,
  `MonotoneOperator.isMaximalMonotone_normalPlaneOp`,
  `MonotoneOperator.planeComplexEquiv_resolvent_normalPlaneOp`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_smul_planeRotJ`,
  `MonotoneOperator.zeroSet_opAdd_normalPlaneOp_zero_neg_one_planeRotJ`,
  `MonotoneOperator.planeGenericPairSet`, `MonotoneOperator.isOpen_planeGenericPairSet`,
  `MonotoneOperator.dense_planeGenericPairSet`.
- **Step-size sharpness & skew-rotation curve (`StepSizeSharpness`)**:
  `MonotoneOperator.matchedSkewRoot1`, `MonotoneOperator.matchedSkewRoot2`,
  `MonotoneOperator.deriv_norm_matchedSkewRoot1_sq_half`,
  `MonotoneOperator.matchedSkew_instance_props`,
  `MonotoneOperator.matchedSkew_not_converge_of_ge_inv_two_mul`,
  `MonotoneOperator.matchedSkew_geom_diverge_of_gt_inv_two_mul`,
  `MonotoneOperator.IsUniformFRBStepConstant`, `MonotoneOperator.IsUniformRFBStepConstant`,
  `MonotoneOperator.isUniformFRBStepConstant_iff`,
  `MonotoneOperator.sSup_isUniformFRBStepConstant`,
  `MonotoneOperator.le_inv_two_mul_of_isUniformRFBStepConstant`,
  `MonotoneOperator.skewRotThreshold`, `MonotoneOperator.tendsto_frbIter_skewRot_zero_of_lt`,
  `MonotoneOperator.geom_diverge_frbIter_skewRot_of_gt`,
  `MonotoneOperator.not_converge_frbIter_skewRot_at_threshold`,
  `MonotoneOperator.half_le_skewRotThreshold`, `MonotoneOperator.skewRotThreshold_eq_half_iff`,
  `MonotoneOperator.sInf_skewRotThreshold_Ici`.
- **Normal-family phase diagram (`PhaseDiagram` and umbrella)**:
  `MonotoneOperator.phaseA3`, `MonotoneOperator.phaseA2`, `MonotoneOperator.phaseA1`,
  `MonotoneOperator.phaseA0`, `MonotoneOperator.phaseCubic`, `MonotoneOperator.phaseThreshold`,
  `MonotoneOperator.schurCohnBezoutian_normalPlane`,
  `MonotoneOperator.existsUnique_pos_root_phaseCubic_of_phaseA3_neg`,
  `MonotoneOperator.phaseThreshold_eq_top_iff`,
  `MonotoneOperator.tendsto_frbIter_normalPlaneOp_zero_neg_one`,
  `MonotoneOperator.tendsto_frbIter_normalPlaneOp_of_lt_phaseThreshold`,
  `MonotoneOperator.geom_diverge_frbIter_normalPlaneOp_of_gt_phaseThreshold`,
  `MonotoneOperator.not_converge_frbIter_normalPlaneOp_at_phaseThreshold`,
  `MonotoneOperator.eight_mul_eval_phaseCubic_half`, `MonotoneOperator.half_le_phaseThreshold`,
  `MonotoneOperator.phaseThreshold_eq_half_iff`,
  `MonotoneOperator.half_lt_phaseThreshold_of_pos`,
  `MonotoneOperator.sInf_phaseThreshold_halfPlane`, `MonotoneOperator.phaseCubic_one_zero`,
  `MonotoneOperator.phaseThreshold_one_zero`,
  `MonotoneOperator.strictMono_phaseThreshold_zero_of_lt_top`,
  `MonotoneOperator.monotoneOn_phaseThreshold_zero`,
  `MonotoneOperator.phaseThreshold_zero_eq_skewRotThreshold`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.18373v1`):
- Section 1 (`\eqref{eq:frb}`, `\eqref{eq:rfb}`, affine coincidence, Malitsky–Tam Theorem 2.5,
  lines 52–74): `PaperLib.Optimization.MonotoneOperator.ReflectedSplitting`.
- Section 1, `\label{thm:main}` and `\eqref{eq:char}` (lines 75–129): `PlaneOperators`,
  `StepSizeSharpness`.
- Section 1, `\label{thm:curve}`, `\eqref{eq:curve}`, and `\label{rem:landscape}` (lines 131–198):
  `StepSizeSharpness`, `PhaseDiagram`.
- Section 2, `\label{thm:phase}`, `\eqref{eq:min}`, and `\label{rem:diag}` (lines 216–322):
  `PhaseDiagram`, `phaseThreshold_zero_eq_skewRotThreshold`.

-/

@[expose] public section

namespace Papers.arxiv_2609_18373

/-- Along the skew-rotation section $a = 0$ ($\gamma \ge 0$), the general normal-family stability
threshold `phaseThreshold 0 γ` agrees identically with `skewRotThreshold γ`. -/
theorem phaseThreshold_zero_eq_skewRotThreshold {γ : ℝ} (hγ : 0 ≤ γ) :
    phaseThreshold 0 γ = skewRotThreshold γ := by
  by_cases hγ3 : γ < 3
  · rw [phaseThreshold_zero_of_mem_Ioo (by linarith) hγ3, skewRotThreshold_of_lt_three hγ3]
  · push Not at hγ3
    rw [phaseThreshold_zero_of_three_le hγ3, skewRotThreshold_of_three_le hγ3]

end Papers.arxiv_2609_18373
