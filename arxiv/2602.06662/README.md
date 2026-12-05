# Quantitative Stability of the Betke-Henk-Wills Conjecture

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Chao Wang, *Quantitative Stability of the Betke-Henk-Wills Conjecture*,
`arXiv:2602.06662v1` (`math.GM`), staged from `V2.tex`.

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Chao Wang,
*Quantitative Stability of the Betke-Henk-Wills Conjecture*, `arXiv:2602.06662v1` (`V2.tex`),
together with the amended formulations in `Basic.lean`, `RotationStability.lean`, and
`LpStability.lean` and the compiling counterexamples in `Errata.lean`.

### 1. Geometric Condition Ratio in the Lipschitz Bound for Successive Minima (`lem:lipschitz`, `V2.tex:123-128`)

- **Compiled source statement**: For any $o$-symmetric convex body $K \in \mathcal{K}^d_0$ and
  non-singular linear transformation $T \in GL(d, \mathbb{R})$,
  $$(1 - \|T^{-1} - I\|_{\mathrm{op}}) \lambda_i(K, \mathbb{Z}^d) \le \lambda_i(TK, \mathbb{Z}^d) \le (1 + \|T - I\|_{\mathrm{op}}) \lambda_i(K, \mathbb{Z}^d).$$
- **Note**: For an anisotropic convex body $K$ satisfying $B(0, r) \subseteq K \subseteq B(0, R)$
  with $0 < r \le R$, the Euclidean bound $\|Tx - x\|_2 \le \|T - I\|_{\mathrm{op}} \|x\|_2$ implies
  $Tx - x \in ((R/r) \|T - I\|_{\mathrm{op}}) K$ rather than $\|T - I\|_{\mathrm{op}} K$. Without the
  aspect-ratio factor $R / r$ (and the reciprocal $(1 + (R/r)\|T - I\|_{\mathrm{op}})^{-1}$ on the
  lower bound, as well as the swapped roles of $T$ and $T^{-1}$), the inequality does not hold for
  elongated boxes.
- **Counterexample (`lipschitz_unscaled_counterexample` in `Errata.lean`)**: In $d = 2$, let
  $K = [-100, 100] \times [-1, 1]$ and $T(x_0, x_1) = (x_0, \frac{1}{10} x_0 + x_1)$. Then
  $\|T - I\|_{\mathrm{op}} \le \frac{1}{10}$ and $\lambda_1(K, \mathbb{Z}^2) = \frac{1}{100}$
  (attained at $(1, 0)$), whereas every nonzero integer vector in $t \cdot TK$ has
  $10 z_1 - z_0 = 10 t x_1 \in (-1, 1)$ for $t < \frac{1}{10}$, forcing $z_0 = 10 z_1$, $z_1 \ne 0$,
  $|z_0| \ge 10$, and $t \ge \frac{1}{10}$; hence $\lambda_1(TK, \mathbb{Z}^2) \ge \frac{1}{10} >
  \frac{11}{1000} = (1 + \frac{1}{10}) \lambda_1(K, \mathbb{Z}^2)$.
- **Amended formalization (`successiveMin_map_equiv_bounds` in `Basic.lean`)**: Incorporates the
  geometric ratio $R / r$:
  $$(1 + (R/r)\|T - I\|_{\mathrm{op}})^{-1} \lambda_i(K, \Lambda) \le \lambda_i(TK, \Lambda) \le (1 + (R/r)\|T^{-1} - I\|_{\mathrm{op}}) \lambda_i(K, \Lambda).$$

### 2. Exterior Lattice Norm Bound & Non-Integer Semi-Axes in Rotation Stability (Theorems 5–6, `V2.tex:207, 230-256`)

- **Compiled source statement**: Theorem 6 (`V2.tex:230-236`) states for any box
  $K_0 = \prod_{i=1}^d [-\alpha_i, \alpha_i]$ with $\alpha_1 \ge \dots \ge \alpha_d$ and
  $\Delta = \operatorname{dist}(\partial K_0, \mathbb{Z}^d \setminus K_0)$ that
  $G(K_R, \mathbb{Z}^d) \le \mathcal{R}(K_R, \mathbb{Z}^d)$ whenever
  $\|R - I\|_{\mathrm{op}} < \frac{\Delta}{\sqrt{d}(\alpha_1 + \Delta)}$, claiming in the proof
  (`V2.tex:245-255`) that candidate entering lattice points satisfy $\|y\|_2 \le (\alpha_1 + \Delta)\sqrt{d}$
  and that $\mathcal{R}(K_R)$ remains at least $\mathcal{R}(K_0)$.
- **Note**:
  1. Unbounded exterior lattice points $y \in \mathbb{Z}^d \setminus K_0$ do not satisfy
     $\|y\|_2 \le \sqrt{d}(\alpha_1 + \Delta)$ (for instance $y = (11, 11)$ for $K_0 = [-10, 10] \times [-1.49, 1.49]$);
     instead, any lattice point $y \in K_R \cap \mathbb{Z}^d$ satisfies $\|y\|_2 = \|R^{-1}y\|_2 \le \sqrt{d}\alpha_1 < \sqrt{d}(\alpha_1 + \Delta)$,
     which cleanly proves $K_R \cap \mathbb{Z}^d \subseteq K_0 \cap \mathbb{Z}^d$ and
     $G(K_R, \mathbb{Z}^d) \le G(K_0, \mathbb{Z}^d) \le \mathcal{R}(K_0, \mathbb{Z}^d)$.
  2. When semi-axes $\alpha_i$ are non-integers, the $2^d - 1$ vertex-drop count in the proof of
     Theorem 5 (`V2.tex:207`) and the invariance $\mathcal{R}(K_R) \ge \mathcal{R}(K_0)$
     (`V2.tex:255`) need not hold, whereas for integer boxes $\alpha_i \in \mathbb{Z}_{>0}$ we have
     $\Delta = 1$ and $\frac{1}{\sqrt{d}(\alpha_1 + 1)} \le \frac{\alpha_d}{\alpha_1}$, which
     keeps the standard basis vectors inside $(1/\alpha_k) K_R$ and yields
     $\mathcal{R}(K_R) \ge \mathcal{R}(K_0)$.
- **Counterexample (`explicit_radius_noninteger_counterexample` in `Errata.lean`)**: For $d = 2$,
  $\alpha = (10, 149/100)$ ($\Delta = 51/100$, $G(K_0, \mathbb{Z}^2) = 63$), and rotation $R$ by
  $\theta = 3/100$, we verify $\|R - I\|_{\mathrm{op}} < \frac{\Delta}{\sqrt{2}(10 + \Delta)}$,
  $61 \le G(K_R, \mathbb{Z}^2)$ (exceeding $G(K_0, \mathbb{Z}^2) - (2^2 - 1) = 60$),
  $84 \le \mathcal{R}(K_R, \mathbb{Z}^2)$, and $(11, 11) \in \mathbb{Z}^2 \setminus K_0$ has
  $\|(11, 11)\|_2 = 11\sqrt{2} > \sqrt{2}(10 + 51/100)$.
- **Amended formalization (`RotationStability.lean`)**: `explicit_stability_radius_count` proves
  $G(K_R, \mathbb{Z}^d) \le G(K_0, \mathbb{Z}^d) \le \mathcal{R}(K_0, \mathbb{Z}^d)$ for all boxes
  with $\alpha_1 \ge \dots \ge \alpha_d > 0$, while `explicit_stability_radius_integer_box` and
  `strict_stability_integer_box` prove $G(K_R, \mathbb{Z}^d) \le \mathcal{R}(K_R, \mathbb{Z}^d)$
  (strictly when $R \ne I$) for all integer boxes.

### 3. Integral and Sub-Unit Semi-Axes in the $L_p$ Stability Threshold (Theorem 7, `V2.tex:265-274`)

- **Compiled source statement**: Theorem 7 (`V2.tex:265-274`) states for arbitrary $\alpha_i > 0$
  that $\operatorname{conv}(K_p \cap \mathbb{Z}^d) = \operatorname{conv}(K_\infty \cap \mathbb{Z}^d)$
  for all $p \ge p_0$, where
  $$p_0 = \frac{\ln d}{\min_{i : \alpha_i \notin \mathbb{Z}} \ln(\alpha_i / \lfloor \alpha_i \rfloor)}.$$
- **Note**:
  1. If any coordinate satisfies $\alpha_i \in \mathbb{Z}_{\ge 1}$ while another coordinate satisfies
     $\alpha_j \ge 1$ (for example $d = 2$, $\alpha = (1, 3/2)$), the formula still yields a finite
     positive value $p_0 = \ln 2 / \ln(3/2)$, yet the lattice point $z = (1, 1) \in K_\infty \cap \mathbb{Z}^2$
     satisfies $|z_1/\alpha_1|^p + |z_2/\alpha_2|^p = 1 + (2/3)^p > 1$ for every finite $p \ge 1$, so
     $K_p \cap \mathbb{Z}^2 \ne K_\infty \cap \mathbb{Z}^2$ for all $p \ge 1$.
  2. If $0 < \alpha_i < 1$, then $\lfloor \alpha_i \rfloor = 0$ makes $\alpha_i / \lfloor \alpha_i \rfloor$
     degenerate, whereas every $z \in K_\infty \cap \mathbb{Z}^d$ automatically has $z_i = 0$ and
     contributes $0$ to $\sum_{i=1}^d |z_i / \alpha_i|^p$.
- **Counterexample (`lp_threshold_integer_coord_counterexample` in `Errata.lean`)**: Demonstrates in
  $d = 2$ with $\alpha = (1, 3/2)$ that $i = 1$ is the unique non-integer index giving
  $\ln 2 / \ln(3/2) > 0$, yet $(1, 1) \in (K_\infty \cap \mathbb{Z}^2) \setminus K_p$ for all
  $p \ge 1$.
- **Amended formalization (`LpStability.lean`)**: `convexHull_lpBoxBody_inter_stdLattice_eq` and
  `lpHullThreshold_sharp` establish the threshold theorem and its sharpness for $d \ge 2$ and
  non-integral semi-axes $\alpha_i > 1$, while `lpBoxBody_inter_stdLattice_eq_general` extends the
  result to mixed semi-axes allowing coordinates with $0 < \alpha_i < 1$.

## Source & Attribution

- **Title**: *Quantitative Stability of the Betke-Henk-Wills Conjecture*
- **Author(s)**: Chao Wang
- **Copyright**: Copyright © 2026 Chao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06662 (`arXiv:2602.06662v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Notes

Every formalizable definition, lemma, theorem, and boundary phenomenon in the compiled source
`V2.tex` (Sections 1–6) is formalized inside
`namespace Papers.arxiv_2602_06662` under standard Lean axioms on canonical `Mathlib` and `TauCeti`
carriers (`EuclideanSpace ℝ (Fin d)`, `ConvexBody`, `Submodule ℤ`, `IsZLattice`,
`ZLattice.successiveMin`, `LinearIsometryEquiv`, `convexHull ℝ`):

1. **Open conjecture stated as an explicit `Prop` predicate (`Section 1`, `conj:main`)**: The
   Betke-Henk-Wills conjecture for general $o$-symmetric convex bodies in $\mathbb{R}^d$ remains
   open in dimensions $d \ge 5$ and is defined as `BetkeHenkWillsConjecture : ℕ → Prop` (with
   instance-level predicate `BetkeHenkWillsHolds`).
2. **Amended hypotheses and counterexamples (`## Formalization Notes`)**: Three statements in `V2.tex` omit
   geometric or boundary conditions needed for universal validity:
   - `lem:lipschitz` (`V2.tex:123-128`) requires the geometric aspect ratio $R / r$ of $K$ (where
     $B(0, r) \subseteq K \subseteq B(0, R)$) and the reciprocal factor $(1 + (R/r)\|T - I\|)^{-1}$;
   - Theorem 6 (`V2.tex:230-236`) preserves $G(K_R, \mathbb{Z}^d) \le G(K_0, \mathbb{Z}^d) \le
     \mathcal{R}(K_0, \mathbb{Z}^d)$ for arbitrary positive semi-axes and preserves
     $G(K_R, \mathbb{Z}^d) \le \mathcal{R}(K_R, \mathbb{Z}^d)$ unconditionally for integer boxes
     $\alpha_i \in \mathbb{Z}_{>0}$, while intermediate norm and vertex-drop estimates in the proofs
     of Theorems 5 and 6 fail for non-integer boxes;
   - Theorem 7 (`V2.tex:265-274`) requires non-integral semi-axes $\alpha_i > 1$ (or restricting
     the index set to $\{i : \alpha_i > 1\}$ when the remaining coordinates satisfy $0 < \alpha_i < 1$).
   Both the amended theorems and compiling counterexamples to the unadjusted statements are
   included in the formalization.

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv_2602_06662/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`conj:main`, `V2.tex:91-96`) | `Basic.lean` | `stdLattice`, `latticePointCount`, `bhwBound`, `BetkeHenkWillsHolds`, `BetkeHenkWillsConjecture` |
| Section 2 (`lem:lipschitz`, `V2.tex:123-141`) | `Basic.lean` | `image_subset_smul_of_ball_bounds`, `successiveMin_map_equiv_bounds` |
| Section 3 (`thm:box`, `V2.tex:151-173`) | `Basic.lean` | `boxBody`, `latticePointCount_stdLattice_boxBody`, `successiveMin_stdLattice_boxBody`, `betkeHenkWills_boxBody`, `latticePointCount_boxBody_eq_bhwBound` |
| Section 4 (Theorem 5, `V2.tex:191-196`) | `RotationStability.lean` | `rotatedBoxBody`, `strict_stability_integer_box` |
| Section 5 (Theorem 6, `V2.tex:230-236`) | `RotationStability.lean` | `exteriorBoxDist`, `exteriorBoxDist_le_dist`, `exists_exteriorBoxDist_attained`, `rotatedBoxBody_inter_stdLattice_subset`, `explicit_stability_radius_count`, `explicit_stability_radius_integer_box` |
| Section 6 (Theorem 7, `V2.tex:265-274`) | `LpStability.lean` | `lpBoxBody`, `lpHullThreshold`, `lpHullThreshold_pos`, `lpBoxBody_inter_stdLattice_eq_of_ge`, `convexHull_lpBoxBody_inter_stdLattice_eq`, `latticePointCount_lpBoxBody_eq`, `lpHullThreshold_sharp`, `lpBoxBody_inter_stdLattice_eq_general` |
| Sections 2, 5, 6 (counterexamples) | `Errata.lean` | `lipschitz_unscaled_counterexample`, `explicit_radius_noninteger_counterexample`, `lp_threshold_integer_coord_counterexample` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2602_06662`
- `lake exe axioms --module Papers.arxiv_2602_06662`
