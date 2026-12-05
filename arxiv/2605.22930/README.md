# Sharp Bohr-Type Inequalities for Certain Classes of Close-to-Convex Functions (`arXiv:2605.22930`)

## Formalization Notes

### 1. Defining Differential Condition for $\mathcal{C}_3$ (`main.tex`, Section 1, line 122)

- **Source location**: `main.tex` (`arXiv:2605.22930`), Section 1,
  line 122.
- **Note**: The defining inequality for the Silverman–Telage subclass $\mathcal{C}_3$ is
  printed with the outer factor $z$ placed outside the outer derivative:
  $$\operatorname{Re}\!\left(\frac{z((zf')')'}{(zg')'}\right) > 0 \quad (z \in \mathbb{D}).$$
  Because $z = 0 \in \mathbb{D}$, evaluating the literal expression at $z = 0$ yields numerator
  $0 \cdot ((zf')')'|_{z=0} = 0$, so the literal quotient vanishes at $z = 0$ and its real part is
  $0 \not> 0$ for every pair of functions $(f, g)$ (rendering the literal class empty and excluding
  the extremal function $f_3(z) = \frac{2z}{3(1-z)} - \frac{1}{3}\int_0^z \frac{\log(1-\zeta)}{\zeta}\,d\zeta$
  of Lemma 3.1).
- **Counterexample**: In `Papers/arxiv_2605_22930/ClassC3Radii.lean`,
  `Papers.arxiv_2605_22930.literal_classC3_condition_false_at_zero` proves that for any functions
  $f, g : \mathbb{C} \to \mathbb{C}$, the literal expression at $z = 0 \in \mathbb{D}$ has real part
  $0$, so the literal condition fails for all $(f, g)$ (and in particular for the extremal pair
  $(f_3, f_2)$).
- **Formalized statement**: Following Silverman and Telage (1979) and Silverman (1972),
  the outer factor $z$ belongs inside the outer derivative and the convex
  witness $g$ is normalized ($g(z) = z + b_2 z^2 + \dots$, $b_1 = 1$, i.e.,
  $g \in \text{Complex.IsConvexAnalytic}$):
  $$\operatorname{Re}\!\left(\frac{(z(zf')')'}{(zg')'}\right) > 0 \quad (z \in \mathbb{D}),$$
  formalized in `Papers.arxiv_2605_22930.IsClassC3` (`Papers/arxiv_2605_22930/Basic.lean`). Under
  this definition, `extremalC3` belongs to `IsClassC3` (`isClassC3_extremalC3`), $\mathcal{C}_3
  \subseteq \mathcal{C}_2 \subseteq \mathcal{C}_1$, and all results of Section 3 hold as stated.

### 2. Normalization $b_1 = 1$ of the Convex Witness $g$ in $\mathcal{C}_3$ (`main.tex`, Section 1, lines 109–124 vs. Lemma 3.2, lines 782–800)

- **Source location**: `main.tex` (`arXiv:2605.22930`), Section 1 (eq. (1.4),
  lines 109–124) and Section 3, Lemma 3.2 (eqs. (3.2)–(3.3), lines 782–800).
- **Note**: Section 1 (eq. (1.4)) allows a non-normalized convex witness
  $g(z) = b_1 z + \dots$ with $\operatorname{Re}(b_1) > 0$ (as in Kaplan 1952), whereas Silverman
  (1972) and Silverman–Telage (1979) define $\mathcal{C}_3$ with a normalized convex function
  $g(z) = z + b_2 z^2 + \dots$ ($b_1 = 1$). While $b_1$ cancels in modulus in the coefficient
  estimates of Lemma 3.1 and the upper bounds of Lemma 3.2 (since $p(z) = (z(zf')')'/(zg')'$
  satisfies $p(0) = 1/b_1$ and $|p_k| \le 2\operatorname{Re}(1/b_1) = 2\operatorname{Re}(b_1)/|b_1|^2$),
  the Kaplan radial-preimage projection argument for the sharp lower growth and distortion bounds of
  Lemma 3.2 (eqs. (3.2)–(3.3)) relies on the normalization $b_1 = 1$ (so that $p(0) = 1$ and
  $\operatorname{Re}(p(w)) \ge \frac{1 - |w|}{1 + |w|} > 0$ along the radial preimage of $zg'(z)$).
- **Formalized statement**: `IsClassC3` (`Papers/arxiv_2605_22930/Basic.lean`) requires normalized
  `g ∈ Complex.IsConvexAnalytic` ($b_1 = 1$), matching Silverman (1972).

### 3. Minor Intermediate Display Notes in Section 3 Proofs

- In the proof of Theorem 3.3 (`main.tex`, lines 871–872), the intermediate display prints
  $\frac{2}{3} + \frac{n^2}{3}$ in place of $\frac{2}{3} + \frac{1}{3n^2}$ before returning to
  $\frac{r^n}{3n^2}$ on line 873; the statement of Theorem 3.3 (lines 805–813) is exact.
- In the proofs of Theorems 3.4 and 3.5 (`main.tex`, lines 934 and 995), the boundary integral is
  printed as $\int_0^1 \frac{\log(1-t)}{t}\,dt$ rather than $\int_0^1 \frac{\log(1+t)}{t}\,dt =
  \frac{\pi^2}{12}$; the theorem statements (lines 883–891 and 942–950) use the exact value
  $\frac{1}{3} + \frac{\pi^2}{36}$.

## Source & Attribution

- **Title**: *Sharp Bohr-Type inequalities for certain classes of close-to-convex functions*
- **Author(s)**: Shalini Rana, Naveen Kumar Jain
- **Copyright**: Copyright © 2026 Shalini Rana, Naveen Kumar Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22930 (`arXiv:2605.22930`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository provides a complete Lean 4 formalization of all definitions, background lemmas, main Bohr-type radius theorems, and sharpness witnesses from `arXiv:2605.22930`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, for the three Silverman–Telage subclasses $\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3$ of normalized analytic functions $f(z) = z + \sum_{n=2}^{\infty} a_n z^n$ on the open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ defined with respect to a convex univalent function $g(z) = b_1 z + \dots$ ($\operatorname{Re}(b_1) > 0$), the formalization establishes:

1. **Inclusion chain & univalence**: $\mathcal{C}_3 \subseteq \mathcal{C}_2 \subseteq \mathcal{C}_1 \subseteq \mathcal{S}$, proved via Marx–Strohhäcker bounds, Jack's lemma, and Kaplan's close-to-convexity criterion.
2. **Coefficient, growth, distortion & boundary distance bounds**: sharp Taylor coefficient bounds, upper and lower growth and distortion estimates on $\mathbb{D}$, extremal functions $f_1, f_2, f_3$, and exact Euclidean boundary distances $d(f_1(0), \partial f_1(\mathbb{D})) = 1 - \log 2$, $d(f_2(0), \partial f_2(\mathbb{D})) = 1/2$, and $d(f_3(0), \partial f_3(\mathbb{D})) = 1/3 + \pi^2/36$.
3. **Sharp Bohr-type radii for $\mathcal{C}_1$, $\mathcal{C}_2$, and $\mathcal{C}_3$**: for each class $\mathcal{C}_k$ ($k \in \{1, 2, 3\}$), existence and uniqueness on $(0, 1)$ of the sharp radius $r$ solving the corresponding characteristic equation, validity of the inequality throughout $|z| \le r$, equality at $z = \pm r$ for the extremal function $f_k$, and strict violation for every $|z| \in (r, 1)$:
   - Functional Bohr inequality: $|f(z)| + |f'(z)||z| + \sum_{n=2}^{\infty} |a_n z^n| \le d(f(0), \partial f(\mathbb{D}))$.
   - $p$-power Bohr inequality ($p \ge 1$): $|z| + \sum_{n=2}^{\infty} |a_n z^n| + \sum_{n=2}^{\infty} |a_n|^p |z|^{np} \le d(f(0), \partial f(\mathbb{D}))$.
   - Linear Bohr–Rogosinski inequality ($N \ge 2$): $|f(z)| + \sum_{n=N}^{\infty} |a_n z^n| \le d(f(0), \partial f(\mathbb{D}))$.
   - Quadratic Bohr–Rogosinski inequality ($N \ge 2$): $|f(z)|^2 + \sum_{n=N}^{\infty} |a_n z^n| \le d(f(0), \partial f(\mathbb{D}))$.

All declarations live inside `namespace Papers.arxiv_2605_22930` and are re-exported by [`Papers/arxiv_2605_22930.lean`](Papers/arxiv_2605_22930/). See `## Formalization Notes` for notes on the defining differential operator and normalization of $\mathcal{C}_3$.

## Module & Section Correspondence

| Paper section & results (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (eqs. (1.3)–(1.4), lines 104–124) | [`Basic.lean`](Papers/arxiv_2605_22930/Basic.lean) | `IsConvexUnivalentAtZero`, `IsClassC1`, `IsClassC2`, `IsClassC3`, `boundaryDistAtZero`, `caratheodory_unnorm_bounds`, `norm_taylorCoeffZero_le_one_of_isConvexAnalytic`, `norm_deriv_bounds_of_isConvexAnalytic`, `norm_bounds_of_isConvexAnalytic`, `le_boundaryDistAtZero_of_radial_lower_bound`, `boundaryDistAtZero_eq_of_radial_tendsto` |
| Section 1, Lemmas 1.2–1.3 | [`ClassC1Bounds.lean`](Papers/arxiv_2605_22930/ClassC1Bounds.lean) | `re_quot_pos_of_re_id_deriv_quot_pos`, `IsClassC1.isSchlicht`, `classC1_taylorCoeff_bound`, `classC1_growth_and_distortion`, `extremalC1`, `isClassC1_extremalC1`, `boundaryDistAtZero_extremalC1` |
| Section 1, Theorems 1.4–1.5, 1.7–1.8 | [`ClassC1Radii.lean`](Papers/arxiv_2605_22930/ClassC1Radii.lean) | `bohr_radius_classC1`, `bohr_power_radius_classC1`, `rogosinski_radius_classC1`, `bohr_rogosinski_sq_radius_classC1` |
| Section 2, Lemma 2.1 & Theorems 2.2–2.3, 2.5–2.6 | [`ClassC2.lean`](Papers/arxiv_2605_22930/ClassC2.lean) | `IsClassC2.isClassC1`, `IsClassC2.isSchlicht`, `classC2_bounds`, `extremalC2`, `isClassC2_extremalC2`, `boundaryDistAtZero_extremalC2`, `bohr_radius_classC2`, `bohr_power_radius_classC2`, `rogosinski_radius_classC2`, `bohr_rogosinski_sq_radius_classC2` |
| Section 3, Lemma 3.1 & upper Lemma 3.2 | [`ClassC3Bounds.lean`](Papers/arxiv_2605_22930/ClassC3Bounds.lean) | `IsClassC3.isClassC2`, `IsClassC3.isSchlicht`, `classC3_taylorCoeff_bound`, `negDilogReal`, `posDilogReal`, `posDilogReal_one_eq_pi_sq_div_twelve`, `classC3_upper_growth_and_distortion`, `extremalC3`, `isClassC3_extremalC3` |
| Section 3, starlike radial preimage path lifting (Lemma 3.2) | [`KaplanStarlike.lean`](Papers/arxiv_2605_22930/KaplanStarlike.lean) | `exists_starlike_radial_lift` |
| Section 3, lower Lemma 3.2 & boundary distance | [`ClassC3LowerAndDist.lean`](Papers/arxiv_2605_22930/ClassC3LowerAndDist.lean) | `classC3_lower_growth_and_distortion`, `one_third_add_pi_sq_div_36_le_boundaryDistAtZero_of_isClassC3`, `boundaryDistAtZero_extremalC3` |
| Section 3, Theorems 3.3–3.6 | [`ClassC3Radii.lean`](Papers/arxiv_2605_22930/ClassC3Radii.lean) | `bohr_radius_classC3`, `bohr_power_radius_classC3`, `rogosinski_radius_classC3`, `bohr_rogosinski_sq_radius_classC3`, `literal_classC3_condition_false_at_zero` |
| All sections | [`../arxiv_2605_22930.lean`](Papers/arxiv_2605_22930/) | Top-level umbrella re-exporting all modules of `Papers.arxiv_2605_22930` |
