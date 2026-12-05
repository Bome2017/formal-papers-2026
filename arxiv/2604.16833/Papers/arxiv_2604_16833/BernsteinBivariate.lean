module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Vasudevarao Allu and Shobhit Kumar,
"Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions",
arXiv:2604.16833 (arXiv:2604.16833v1), https://arxiv.org/abs/2604.16833v1.
Original paper copyright (c) 2026 Vasudevarao Allu and Shobhit Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2604_16833/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Bivariate Bernstein Enclosures and $y = 1$ Majorant Bound for $H_3(1)$

This module formalizes the four-variable real polynomial majorants $H(p_1, x, y, t)$ and
$H_1(p_1, x, y, t)$, the $y = 1$ boundary polynomial $G_1(p, x, t) = H_1(p, x, 1, t)$, its
$t$-convexity reduction to the endpoints $G_0(p, x) = G_1(p, x, 0)$ and
$G_{1/2}(p, x) = G_1(p, x, 1 / 2)$, and the bivariate Bernstein subdivision enclosures plus
direct $Q_{11} = [0, 1 / 4]^2$ quadratic estimates establishing $G_1(p, x, t) \le 60$ on
$[0, 1] \times [0, 1] \times [0, 1 / 2]$ in Vasudevarao Allu and Shobhit Kumar, *Sharp Estimates
of Hankel Determinants for certain classes of convex univalent functions* (`arXiv:2604.16833v1`).

## Main declarations

- `Papers.arxiv_2604_16833.bivariate_bernstein_le_of_forall_le`: general bivariate Bernstein
  polynomial enclosure inequality on the unit square $I \times I$ using Mathlib's `bernstein`.
- `Papers.arxiv_2604_16833.hankelThreeMajorant`,
  `Papers.arxiv_2604_16833.hankelThreeQuadMajorant`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeOne`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeZero`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeOneZero`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeOneHalf`: the majorant polynomials $H$, $H_1$, $G_1$,
  $G_2$, $G_0$, and $G_{1/2}$.
- `Papers.arxiv_2604_16833.hankelThreeMajorant_le_quadMajorant`,
  `Papers.arxiv_2604_16833.hankelThreeQuadMajorant_le_max`,
  `Papers.arxiv_2604_16833.secondDeriv_hankelThreeEdgeOne_nonneg`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeOne_le_max_endpoints`: reduction from $H$ to
  $\max(G_0, G_{1/2}, G_2)$.
- `Papers.arxiv_2604_16833.hankelThreeEdgeOneZero_le_sixty`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeOneHalf_le_sixty`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeOne_le_sixty`,
  `Papers.arxiv_2604_16833.hankelThreeEdgeOne_zero_zero`: sharp upper bound
  $G_1(p, x, t) \le 60$ with attainment $G_1(0, 0, t) = 60$.

## Source correspondence

In `GEN_CON_H.tex` (`arXiv:2604.16833v1`):

- Majorants $H$, $H_1$, $G_1$, $G_2$ and $t$-convexity (`GEN_CON_H.tex:1035-1129`):
  `hankelThreeMajorant`, `hankelThreeQuadMajorant`, `hankelThreeEdgeOne`, `hankelThreeEdgeZero`,
  `hankelThreeMajorant_le_quadMajorant`, `hankelThreeQuadMajorant_le_max`,
  `secondDeriv_hankelThreeEdgeOne_nonneg`, `hankelThreeEdgeOne_le_max_endpoints`.
- Bivariate Bernstein enclosures on $[0, 1]^2$, $Q_1, \dots, Q_4$, and $Q_{11}, \dots, Q_{14}$
  plus direct $Q_{11}$ quadratic bounds (`GEN_CON_H.tex:1130-1691`):
  `bivariate_bernstein_le_of_forall_le`, `hankelThreeEdgeOneZero_bounds_summary`,
  `hankelThreeEdgeOneHalf_bounds_summary`, `hankelThreeEdgeOneZero_le_q11_quad`,
  `hankelThreeEdgeOneHalf_le_q11_quad`, `hankelThreeEdgeOneZero_le_sixty`,
  `hankelThreeEdgeOneHalf_le_sixty`, `hankelThreeEdgeOne_le_sixty`,
  `hankelThreeEdgeOne_zero_zero`.

## Formalization Notes

In the proof of the direct $Q_{11} = [0, 1 / 4]^2$ estimate for $G_0$ (`GEN_CON_H.tex:1616`), the
intermediate monomial bound is printed as $36 p^5 x^2 \le \frac{9}{16} p^2$ instead of the
sharper valid bound $36 p^5 x^2 \le 36 (1 / 4)^3 (1 / 4)^2 p^2 = \frac{9}{256} p^2$. With the
exact bound $\frac{9}{256} p^2$, the sum of the bounded positive $p^2$-coefficients is
$-\frac{98837}{1024} p^2 \le -96 p^2$, so the stated quadratic inequality
$G_0(p, x) \le 60 - 96 p^2 - 47 x^2 + 42 p x \le 60 - 75 p^2 - 26 x^2 \le 60$
(`GEN_CON_H.tex:1627-1636`) holds as claimed.
-/

@[expose] public section

namespace Papers.arxiv_2604_16833

open Set
open scoped unitInterval

/-! ### 1. General bivariate Bernstein enclosure inequality -/

section BivariateBernsteinPrinciple

/-- **Bivariate Bernstein enclosure principle**: if every control coefficient `b i j` is at most
`M`, then the bivariate Bernstein polynomial on `I × I` is bounded above by `M`. -/
theorem bivariate_bernstein_le_of_forall_le {m n : ℕ}
    (b : Fin (m + 1) → Fin (n + 1) → ℝ) (M : ℝ) (u v : I)
    (hM : ∀ i j, b i j ≤ M) :
    (∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
      b i j * bernstein m i u * bernstein n j v) ≤ M := by
  have hstep :
      (∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        b i j * bernstein m i u * bernstein n j v) ≤
      ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        M * bernstein m i u * bernstein n j v := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : 0 ≤ bernstein m i u := bernstein_nonneg
    have h2 : 0 ≤ bernstein n j v := bernstein_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i j) h1) h2
  have hprob :
      (∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
        M * bernstein m i u * bernstein n j v) = M := by
    have hinner : ∀ i : Fin (m + 1),
        (∑ j : Fin (n + 1), M * bernstein m i u * bernstein n j v) =
          M * bernstein m i u := fun i ↦ by
      rw [← Finset.mul_sum, bernstein.probability, mul_one]
    simp only [hinner]
    rw [← Finset.mul_sum, bernstein.probability, mul_one]
  exact hstep.trans_eq hprob

/-- Five-entry control row for degree-4 Bernstein expansions. -/
structure BernsteinRowFive where
  /-- Control entry $j = 0$. -/
  c0 : ℝ
  /-- Control entry $j = 1$. -/
  c1 : ℝ
  /-- Control entry $j = 2$. -/
  c2 : ℝ
  /-- Control entry $j = 3$. -/
  c3 : ℝ
  /-- Control entry $j = 4$. -/
  c4 : ℝ

/-- `7 × 5` control grid for bidegree-`(6, 4)` Bernstein expansions. -/
structure BernsteinGrid where
  /-- Control row $i = 0$. -/
  r0 : BernsteinRowFive
  /-- Control row $i = 1$. -/
  r1 : BernsteinRowFive
  /-- Control row $i = 2$. -/
  r2 : BernsteinRowFive
  /-- Control row $i = 3$. -/
  r3 : BernsteinRowFive
  /-- Control row $i = 4$. -/
  r4 : BernsteinRowFive
  /-- Control row $i = 5$. -/
  r5 : BernsteinRowFive
  /-- Control row $i = 6$. -/
  r6 : BernsteinRowFive

/-- Indexing into a `BernsteinRowFive` by `Fin 5`. -/
def bernsteinRowFiveGet (r : BernsteinRowFive) (j : Fin 5) : ℝ :=
  if j.val = 0 then r.c0
  else if j.val = 1 then r.c1
  else if j.val = 2 then r.c2
  else if j.val = 3 then r.c3
  else r.c4

/-- Indexing into a `BernsteinGrid` by `Fin 7` and `Fin 5`. -/
def bernsteinGridGet (g : BernsteinGrid) (i : Fin 7) (j : Fin 5) : ℝ :=
  if i.val = 0 then bernsteinRowFiveGet g.r0 j
  else if i.val = 1 then bernsteinRowFiveGet g.r1 j
  else if i.val = 2 then bernsteinRowFiveGet g.r2 j
  else if i.val = 3 then bernsteinRowFiveGet g.r3 j
  else if i.val = 4 then bernsteinRowFiveGet g.r4 j
  else if i.val = 5 then bernsteinRowFiveGet g.r5 j
  else bernsteinRowFiveGet g.r6 j

/-- Five-entry row upper-bound conjunction for degree-4 Bernstein rows. -/
def bernsteinRowFiveAllLe (r : BernsteinRowFive) (M : ℝ) : Prop :=
  r.c0 ≤ M ∧ r.c1 ≤ M ∧ r.c2 ≤ M ∧ r.c3 ≤ M ∧ r.c4 ≤ M

/-- Unfolding equivalence for `bernsteinRowFiveAllLe`. -/
theorem bernsteinRowFiveAllLe_iff (r : BernsteinRowFive) (M : ℝ) :
    bernsteinRowFiveAllLe r M ↔
      r.c0 ≤ M ∧ r.c1 ≤ M ∧ r.c2 ≤ M ∧ r.c3 ≤ M ∧ r.c4 ≤ M :=
  Iff.rfl

/-- `7 × 5` control-grid upper-bound conjunction for bidegree-`(6, 4)` Bernstein tables. -/
def bernsteinGridAllLe (g : BernsteinGrid) (M : ℝ) : Prop :=
  bernsteinRowFiveAllLe g.r0 M ∧ bernsteinRowFiveAllLe g.r1 M ∧
    bernsteinRowFiveAllLe g.r2 M ∧ bernsteinRowFiveAllLe g.r3 M ∧
    bernsteinRowFiveAllLe g.r4 M ∧ bernsteinRowFiveAllLe g.r5 M ∧
    bernsteinRowFiveAllLe g.r6 M

/-- Unfolding equivalence for `bernsteinGridAllLe`. -/
theorem bernsteinGridAllLe_iff (g : BernsteinGrid) (M : ℝ) :
    bernsteinGridAllLe g M ↔
      bernsteinRowFiveAllLe g.r0 M ∧ bernsteinRowFiveAllLe g.r1 M ∧
        bernsteinRowFiveAllLe g.r2 M ∧ bernsteinRowFiveAllLe g.r3 M ∧
        bernsteinRowFiveAllLe g.r4 M ∧ bernsteinRowFiveAllLe g.r5 M ∧
        bernsteinRowFiveAllLe g.r6 M :=
  Iff.rfl

private lemma forall_of_bernsteinRowFiveAllLe {r : BernsteinRowFive} {M : ℝ}
    (h : bernsteinRowFiveAllLe r M) (j : Fin 5) :
    bernsteinRowFiveGet r j ≤ M := by
  fin_cases j
  · simp only [bernsteinRowFiveGet, ↓reduceIte]
    exact h.1
  · simp only [bernsteinRowFiveGet, one_ne_zero, ↓reduceIte]
    exact h.2.1
  · simp only [bernsteinRowFiveGet, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact h.2.2.1
  · simp only [bernsteinRowFiveGet,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact h.2.2.2.1
  · simp only [bernsteinRowFiveGet,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
    exact h.2.2.2.2

/-- Pointwise extraction from `bernsteinGridAllLe`. -/
theorem forall_of_bernsteinGridAllLe {g : BernsteinGrid} {M : ℝ}
    (h : bernsteinGridAllLe g M) (i : Fin 7) (j : Fin 5) :
    bernsteinGridGet g i j ≤ M := by
  fin_cases i
  · simp only [bernsteinGridGet, ↓reduceIte]
    exact forall_of_bernsteinRowFiveAllLe h.1 j
  · simp only [bernsteinGridGet, one_ne_zero, ↓reduceIte]
    exact forall_of_bernsteinRowFiveAllLe h.2.1 j
  · simp only [bernsteinGridGet, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    exact forall_of_bernsteinRowFiveAllLe h.2.2.1 j
  · simp only [bernsteinGridGet,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact forall_of_bernsteinRowFiveAllLe h.2.2.2.1 j
  · simp only [bernsteinGridGet,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
    exact forall_of_bernsteinRowFiveAllLe h.2.2.2.2.1 j
  · simp only [bernsteinGridGet,
      show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
      show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
      show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
    exact forall_of_bernsteinRowFiveAllLe h.2.2.2.2.2.1 j
  · simp only [bernsteinGridGet,
      show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide,
      show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 3 by decide,
      show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide, ↓reduceIte]
    exact forall_of_bernsteinRowFiveAllLe h.2.2.2.2.2.2 j

/-- Explicit degree-4 Bernstein polynomial generated by a `BernsteinRowFive`. -/
def bernsteinRowPoly (r : BernsteinRowFive) (v : ℝ) : ℝ :=
  r.c0 * (1 - v) ^ 4 + r.c1 * (4 * v * (1 - v) ^ 3) +
    r.c2 * (6 * v ^ 2 * (1 - v) ^ 2) + r.c3 * (4 * v ^ 3 * (1 - v)) + r.c4 * v ^ 4

/-- Monomial expansion of `bernsteinRowPoly`. -/
theorem bernsteinRowPoly_eq (r : BernsteinRowFive) (v : ℝ) :
    bernsteinRowPoly r v =
      r.c0 + (4 * r.c1 - 4 * r.c0) * v + (6 * r.c0 - 12 * r.c1 + 6 * r.c2) * v ^ 2 +
        (-4 * r.c0 + 12 * r.c1 - 12 * r.c2 + 4 * r.c3) * v ^ 3 +
        (r.c0 - 4 * r.c1 + 6 * r.c2 - 4 * r.c3 + r.c4) * v ^ 4 := by
  dsimp [bernsteinRowPoly]
  ring1

/-- Explicit bidegree-`(6, 4)` Bernstein polynomial generated by a `BernsteinGrid`. -/
def bernsteinGridPoly (g : BernsteinGrid) (u v : ℝ) : ℝ :=
  bernsteinRowPoly g.r0 v * (1 - u) ^ 6 +
    bernsteinRowPoly g.r1 v * (6 * u * (1 - u) ^ 5) +
    bernsteinRowPoly g.r2 v * (15 * u ^ 2 * (1 - u) ^ 4) +
    bernsteinRowPoly g.r3 v * (20 * u ^ 3 * (1 - u) ^ 3) +
    bernsteinRowPoly g.r4 v * (15 * u ^ 4 * (1 - u) ^ 2) +
    bernsteinRowPoly g.r5 v * (6 * u ^ 5 * (1 - u)) +
    bernsteinRowPoly g.r6 v * u ^ 6

/-- Definitional evaluation formula for `bernsteinGridPoly`. -/
theorem bernsteinGridPoly_apply (g : BernsteinGrid) (u v : ℝ) :
    bernsteinGridPoly g u v =
      bernsteinRowPoly g.r0 v * (1 - u) ^ 6 +
        bernsteinRowPoly g.r1 v * (6 * u * (1 - u) ^ 5) +
        bernsteinRowPoly g.r2 v * (15 * u ^ 2 * (1 - u) ^ 4) +
        bernsteinRowPoly g.r3 v * (20 * u ^ 3 * (1 - u) ^ 3) +
        bernsteinRowPoly g.r4 v * (15 * u ^ 4 * (1 - u) ^ 2) +
        bernsteinRowPoly g.r5 v * (6 * u ^ 5 * (1 - u)) +
        bernsteinRowPoly g.r6 v * u ^ 6 :=
  rfl

private lemma sum_bernstein_row (r : BernsteinRowFive) (v : I) :
    (∑ j : Fin 5, bernsteinRowFiveGet r j * bernstein 4 j v) = bernsteinRowPoly r (v : ℝ) := by
  rw [Fin.sum_univ_five]
  simp only [bernsteinRowFiveGet, bernstein_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 by rfl, show ((4 : Fin 5) : ℕ) = 4 by rfl]
  norm_num [Nat.choose, bernsteinRowPoly]

/-- Evaluation of the double `Fin` Bernstein sum of `g : BernsteinGrid` as `bernsteinGridPoly`. -/
theorem sum_bernsteinGrid (g : BernsteinGrid) (u v : I) :
    (∑ i : Fin 7, ∑ j : Fin 5, bernsteinGridGet g i j * bernstein 6 i u * bernstein 4 j v) =
      bernsteinGridPoly g (u : ℝ) (v : ℝ) := by
  have hinner : ∀ i : Fin 7,
      (∑ j : Fin 5, bernsteinGridGet g i j * bernstein 6 i u * bernstein 4 j v) =
        (∑ j : Fin 5, bernsteinGridGet g i j * bernstein 4 j v) * bernstein 6 i u := fun i ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring1
  simp only [hinner]
  rw [Fin.sum_univ_seven]
  simp only [bernsteinGridGet, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 7) : ℕ) = 3 by rfl, show ((4 : Fin 7) : ℕ) = 4 by rfl,
    show ((5 : Fin 7) : ℕ) = 5 by rfl, show ((6 : Fin 7) : ℕ) = 6 by rfl,
    ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
    show (2 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
    show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
    show (4 : ℕ) ≠ 3 by decide,
    show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
    show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
    show (6 : ℕ) ≠ 0 by decide, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide,
    show (6 : ℕ) ≠ 3 by decide, show (6 : ℕ) ≠ 4 by decide, show (6 : ℕ) ≠ 5 by decide,
    sum_bernstein_row]
  simp only [bernstein_apply]
  norm_num [Nat.choose, bernsteinGridPoly]

end BivariateBernsteinPrinciple

/-! ### 2. Majorants $H$, $H_1$, $G_1$, $G_2$ and $t$-convexity of $G_1$ -/

section MajorantReduction

/-- Four-variable triangle-inequality majorant $H(p_1, x, y, t)$ for $8640 |H_3(1)|$. -/
def hankelThreeMajorant (p₁ x y t : ℝ) : ℝ :=
  (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6 +
    x * (6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2)) +
    x ^ 2 * (3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
      (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2))) +
    x ^ 3 * (4 * (1 - p₁ ^ 2) *
      (1 + 7 * p₁ ^ 2 + p₁ ^ 4 + 6 * t * (3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4))) +
    x ^ 4 * (12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2) +
    y * (12 * (1 - x ^ 2) * p₁ * (1 - p₁ ^ 2) *
      ((1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * x ^ 2 * (1 - p₁ ^ 2) +
        3 * x * (1 + p₁ ^ 2) + 4 * t * x * (2 + p₁ ^ 2))) +
    y ^ 2 * (12 * (1 - x ^ 2) * (1 - p₁ ^ 2) *
      (5 * (1 - x ^ 2) * (1 - p₁ ^ 2) +
        3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2)) * x)) +
    36 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p₁ ^ 2) *
      ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2))

/-- Definitional evaluation formula for `hankelThreeMajorant`. -/
theorem hankelThreeMajorant_apply (p₁ x y t : ℝ) :
    hankelThreeMajorant p₁ x y t =
      (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6 +
        x * (6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2)) +
        x ^ 2 * (3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
          (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2))) +
        x ^ 3 * (4 * (1 - p₁ ^ 2) *
          (1 + 7 * p₁ ^ 2 + p₁ ^ 4 + 6 * t * (3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4))) +
        x ^ 4 * (12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2) +
        y * (12 * (1 - x ^ 2) * p₁ * (1 - p₁ ^ 2) *
          ((1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * x ^ 2 * (1 - p₁ ^ 2) +
            3 * x * (1 + p₁ ^ 2) + 4 * t * x * (2 + p₁ ^ 2))) +
        y ^ 2 * (12 * (1 - x ^ 2) * (1 - p₁ ^ 2) *
          (5 * (1 - x ^ 2) * (1 - p₁ ^ 2) +
            3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2)) * x)) +
        36 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p₁ ^ 2) *
          ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2)) :=
  rfl

/-- Pure-$y^2$ majorant $H_1(p_1, x, y, t)$ obtained from $H(p_1, x, y, t)$ by replacing the
nonnegative linear-in-$y$ term with its value at $y = 1$. -/
def hankelThreeQuadMajorant (p₁ x y t : ℝ) : ℝ :=
  (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6 +
    6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2) * x +
    3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
      (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2)) * x ^ 2 +
    4 * (1 - p₁ ^ 2) *
      (1 + 7 * p₁ ^ 2 + p₁ ^ 4 + 6 * t * (3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4)) * x ^ 3 +
    12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2 * x ^ 4 +
    12 * (1 - x ^ 2) * p₁ * (1 - p₁ ^ 2) *
      ((1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * x ^ 2 * (1 - p₁ ^ 2) +
        3 * x * (1 + p₁ ^ 2) + 4 * t * x * (2 + p₁ ^ 2)) +
    12 * y ^ 2 * (1 - x ^ 2) * (1 - p₁ ^ 2) *
      (5 * (1 - x ^ 2) * (1 - p₁ ^ 2) +
        3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2)) * x) +
    36 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p₁ ^ 2) *
      ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2))

/-- Definitional evaluation formula for `hankelThreeQuadMajorant`. -/
theorem hankelThreeQuadMajorant_apply (p₁ x y t : ℝ) :
    hankelThreeQuadMajorant p₁ x y t =
      (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6 +
        6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2) * x +
        3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
          (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2)) * x ^ 2 +
        4 * (1 - p₁ ^ 2) *
          (1 + 7 * p₁ ^ 2 + p₁ ^ 4 + 6 * t * (3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4)) * x ^ 3 +
        12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2 * x ^ 4 +
        12 * (1 - x ^ 2) * p₁ * (1 - p₁ ^ 2) *
          ((1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * x ^ 2 * (1 - p₁ ^ 2) +
            3 * x * (1 + p₁ ^ 2) + 4 * t * x * (2 + p₁ ^ 2)) +
        12 * y ^ 2 * (1 - x ^ 2) * (1 - p₁ ^ 2) *
          (5 * (1 - x ^ 2) * (1 - p₁ ^ 2) +
            3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2)) * x) +
        36 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p₁ ^ 2) *
          ((1 - 2 * t) * p₁ ^ 2 + 2 * x * (1 - p₁ ^ 2)) :=
  rfl

/-- Boundary polynomial $G_1(p, x, t) := H_1(p, x, 1, t)$ corresponding to $y = 1$. -/
def hankelThreeEdgeOne (p x t : ℝ) : ℝ :=
  hankelThreeQuadMajorant p x 1 t

/-- Boundary polynomial $G_2(p, x, t) := H_1(p, x, 0, t)$ corresponding to $y = 0$. -/
def hankelThreeEdgeZero (p x t : ℝ) : ℝ :=
  hankelThreeQuadMajorant p x 0 t

/-- Definitional evaluation formula for `hankelThreeEdgeZero`. -/
theorem hankelThreeEdgeZero_apply (p x t : ℝ) :
    hankelThreeEdgeZero p x t = hankelThreeQuadMajorant p x 0 t :=
  rfl

/-- Endpoint polynomial $G_0(p, x) := G_1(p, x, 0)$. -/
def hankelThreeEdgeOneZero (p x : ℝ) : ℝ :=
  hankelThreeEdgeOne p x 0

/-- Endpoint polynomial $G_{1/2}(p, x) := G_1(p, x, 1 / 2)$. -/
noncomputable def hankelThreeEdgeOneHalf (p x : ℝ) : ℝ :=
  hankelThreeEdgeOne p x (1 / 2)

/-- Dominance $H(p_1, x, y, t) \le H_1(p_1, x, y, t)$ throughout
$[0, 1]^3 \times [0, 1 / 2]$. -/
theorem hankelThreeMajorant_le_quadMajorant {p₁ x y t : ℝ}
    (hp0 : 0 ≤ p₁) (hp1 : p₁ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy1 : y ≤ 1) (ht0 : 0 ≤ t) :
    hankelThreeMajorant p₁ x y t ≤ hankelThreeQuadMajorant p₁ x y t := by
  have h1p : 0 ≤ 1 - p₁ ^ 2 := by nlinarith
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1y : 0 ≤ 1 - y := by linarith
  have hqt : 0 < 1 - 3 * t + 12 * t ^ 2 := by
    have hsq : 0 ≤ (3 * t - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hbr : 0 ≤ (1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * x ^ 2 * (1 - p₁ ^ 2) +
      3 * x * (1 + p₁ ^ 2) + 4 * t * x * (2 + p₁ ^ 2) := by positivity
  have hdiff : hankelThreeQuadMajorant p₁ x y t - hankelThreeMajorant p₁ x y t =
      12 * (1 - y) * (1 - x ^ 2) * p₁ * (1 - p₁ ^ 2) *
        ((1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * x ^ 2 * (1 - p₁ ^ 2) +
          3 * x * (1 + p₁ ^ 2) + 4 * t * x * (2 + p₁ ^ 2)) := by
    dsimp [hankelThreeMajorant, hankelThreeQuadMajorant]
    ring
  have hnonneg : 0 ≤ hankelThreeQuadMajorant p₁ x y t - hankelThreeMajorant p₁ x y t := by
    rw [hdiff]
    positivity
  linarith

/-- Convex-combination reduction in $y^2$: for $y \in [-1, 1]$,
$H_1(p, x, y, t) \le \max(G_1(p, x, t), G_2(p, x, t))$. -/
theorem hankelThreeQuadMajorant_le_max {p x y t : ℝ} (hy1 : |y| ≤ 1) :
    hankelThreeQuadMajorant p x y t ≤
      max (hankelThreeEdgeOne p x t) (hankelThreeEdgeZero p x t) := by
  have hy2_0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2_1 : y ^ 2 ≤ 1 := by
    have h := abs_le.mp hy1
    nlinarith
  have hid : hankelThreeQuadMajorant p x y t =
      (1 - y ^ 2) * hankelThreeEdgeZero p x t + y ^ 2 * hankelThreeEdgeOne p x t := by
    dsimp [hankelThreeQuadMajorant, hankelThreeEdgeOne, hankelThreeEdgeZero]
    ring
  rw [hid]
  nlinarith [le_max_left (hankelThreeEdgeOne p x t) (hankelThreeEdgeZero p x t),
    le_max_right (hankelThreeEdgeOne p x t) (hankelThreeEdgeZero p x t)]

/-- Factored positivity of $\partial^2 G_1 / \partial t^2$ on $[0, 1]^2 \times [0, 1 / 2]$. -/
theorem secondDeriv_hankelThreeEdgeOne_nonneg {p x t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (ht0 : 0 ≤ t) :
    0 ≤ 6 * p ^ 2 *
      (8 * (p - 1) ^ 2 * (p + 1) * (p + 7) * x ^ 2 + 20 * p ^ 2 * (1 - p ^ 2) * x +
        p * (4 * p ^ 3 * t + 7 * p ^ 3 - 48 * p ^ 2 + 48)) := by
  have h1p : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hcub : 0 ≤ 4 * p ^ 3 * t + 7 * p ^ 3 - 48 * p ^ 2 + 48 := by
    have hid : 4 * p ^ 3 * t + 7 * p ^ 3 - 48 * p ^ 2 + 48 =
        4 * p ^ 3 * t + 7 * p ^ 3 + 48 * (1 - p ^ 2) := by ring
    rw [hid]
    positivity
  positivity

/-- Endpoint convexity reduction in $t \in [0, 1 / 2]$:
$G_1(p, x, t) \le \max(G_0(p, x), G_{1/2}(p, x))$ on $[0, 1] \times [0, 1]$. -/
theorem hankelThreeEdgeOne_le_max_endpoints {p x t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 ≤ x)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    hankelThreeEdgeOne p x t ≤
      max (hankelThreeEdgeOneZero p x) (hankelThreeEdgeOneHalf p x) := by
  have h1p : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hsec : (1 - 2 * t) * hankelThreeEdgeOneZero p x +
        (2 * t) * hankelThreeEdgeOneHalf p x - hankelThreeEdgeOne p x t =
      t * (1 / 2 - t) *
        (3 * p ^ 2 *
          (8 * (p - 1) ^ 2 * (p + 1) * (p + 7) * x ^ 2 +
            20 * p ^ 2 * (1 - p ^ 2) * x +
            p * (7 * p ^ 3 + 48 * (1 - p ^ 2))) +
          4 * p ^ 6 * (t + 1 / 2)) := by
    dsimp [hankelThreeEdgeOne, hankelThreeEdgeOneZero, hankelThreeEdgeOneHalf,
      hankelThreeQuadMajorant]
    ring
  have hdiff_nonneg : 0 ≤ (1 - 2 * t) * hankelThreeEdgeOneZero p x +
      (2 * t) * hankelThreeEdgeOneHalf p x - hankelThreeEdgeOne p x t := by
    rw [hsec]
    have ht_hi : 0 ≤ 1 / 2 - t := by linarith
    positivity
  have h2t_0 : 0 ≤ 2 * t := by linarith
  have h2t_1 : 0 ≤ 1 - 2 * t := by linarith
  nlinarith [le_max_left (hankelThreeEdgeOneZero p x) (hankelThreeEdgeOneHalf p x),
    le_max_right (hankelThreeEdgeOneZero p x) (hankelThreeEdgeOneHalf p x)]

/-- Origin attainment $G_1(0, 0, t) = 60$ for every $t \in \mathbb{R}$. -/
@[simp]
theorem hankelThreeEdgeOne_zero_zero (t : ℝ) :
    hankelThreeEdgeOne 0 0 t = 60 := by
  dsimp [hankelThreeEdgeOne, hankelThreeQuadMajorant]
  ring

private lemma hankelThreeEdgeOneZero_eq_expanded (p x : ℝ) :
    hankelThreeEdgeOneZero p x =
      60 - 48 * x ^ 2 + 4 * x ^ 3 - 12 * x ^ 4 + 36 * p * x + 24 * p * x ^ 2
        - 36 * p * x ^ 3 - 24 * p * x ^ 4 - 120 * p ^ 2 + 36 * p ^ 2 * x
        + 117 * p ^ 2 * x ^ 2 - 12 * p ^ 2 * x ^ 3 + 36 * p ^ 2 * x ^ 4 + 12 * p ^ 3
        - 60 * p ^ 3 * x ^ 2 + 48 * p ^ 3 * x ^ 4 + 60 * p ^ 4 - 30 * p ^ 4 * x
        - 78 * p ^ 4 * x ^ 2 + 12 * p ^ 4 * x ^ 3 - 36 * p ^ 4 * x ^ 4 - 12 * p ^ 5
        - 36 * p ^ 5 * x + 36 * p ^ 5 * x ^ 2 + 36 * p ^ 5 * x ^ 3 - 24 * p ^ 5 * x ^ 4
        + p ^ 6 - 6 * p ^ 6 * x + 9 * p ^ 6 * x ^ 2 - 4 * p ^ 6 * x ^ 3
        + 12 * p ^ 6 * x ^ 4 := by
  dsimp [hankelThreeEdgeOneZero, hankelThreeEdgeOne, hankelThreeQuadMajorant]
  ring

private lemma hankelThreeEdgeOneHalf_eq_expanded (p x : ℝ) :
    hankelThreeEdgeOneHalf p x =
      60 - 48 * x ^ 2 + 40 * x ^ 3 - 12 * x ^ 4 + 84 * p * x + 24 * p * x ^ 2
        - 84 * p * x ^ 3 - 24 * p * x ^ 4 - 120 * p ^ 2 + 147 * p ^ 2 * x ^ 2
        - 36 * p ^ 2 * x ^ 3 + 36 * p ^ 2 * x ^ 4 + 30 * p ^ 3 - 24 * p ^ 3 * x
        - 78 * p ^ 3 * x ^ 2 + 24 * p ^ 3 * x ^ 3 + 48 * p ^ 3 * x ^ 4 + 60 * p ^ 4
        + 12 * p ^ 4 * x - 120 * p ^ 4 * x ^ 2 + 24 * p ^ 4 * x ^ 3 - 36 * p ^ 4 * x ^ 4
        - 30 * p ^ 5 - 60 * p ^ 5 * x + 54 * p ^ 5 * x ^ 2 + 60 * p ^ 5 * x ^ 3
        - 24 * p ^ 5 * x ^ 4 + (15 / 4 : ℝ) * p ^ 6 - 12 * p ^ 6 * x + 21 * p ^ 6 * x ^ 2
        - 28 * p ^ 6 * x ^ 3 + 12 * p ^ 6 * x ^ 4 := by
  dsimp [hankelThreeEdgeOneHalf, hankelThreeEdgeOne, hankelThreeQuadMajorant]
  ring

end MajorantReduction

/-! ### 3. Bernstein coefficient tables and subdivision bounds for $G_0$ and $G_{1/2}$ -/

section SubdivisionBounds

private noncomputable def coeffG0Whole : BernsteinGrid :=
  ⟨⟨60, 60, 52, 37, 4⟩,
   ⟨60, 123 / 2, 167 / 3, 42, 4⟩,
   ⟨52, 278 / 5, 323 / 6, 89 / 2, 39 / 5⟩,
   ⟨183 / 5, 429 / 10, 233 / 5, 218 / 5, 77 / 5⟩,
   ⟨92 / 5, 55 / 2, 181 / 5, 77 / 2, 22⟩,
   ⟨4, 27 / 2, 23, 53 / 2, 18⟩,
   ⟨1, 1, 1, 1, 1⟩⟩
private lemma le_g0Whole (u v : I) :
    hankelThreeEdgeOneZero (u : ℝ) (v : ℝ) ≤ (123 / 2 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Whole (123 / 2 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Whole]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Whole)
    (123 / 2 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero (u : ℝ) (v : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Whole i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Whole]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q1 : BernsteinGrid :=
  ⟨⟨60, 60, 58, 433 / 8, 191 / 4⟩,
   ⟨60, 483 / 8, 353 / 6, 1773 / 32, 197 / 4⟩,
   ⟨58, 2353 / 40, 27791 / 480, 1103 / 20, 991 / 20⟩,
   ⟨2163 / 40, 2217 / 40, 17681 / 320, 17083 / 320, 973 / 20⟩,
   ⟨971 / 20, 3231 / 64, 49117 / 960, 32193 / 640, 14929 / 320⟩,
   ⟨671 / 16, 5691 / 128, 17663 / 384, 23631 / 512, 2795 / 64⟩,
   ⟨2233 / 64, 9697 / 256, 20543 / 512, 5267 / 128, 5087 / 128⟩⟩
private lemma le_g0Q1 (u v : I) :
    hankelThreeEdgeOneZero ((u : ℝ) / 2) ((v : ℝ) / 2) ≤ (483 / 8 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q1 (483 / 8 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q1]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q1)
    (483 / 8 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((u : ℝ) / 2) ((v : ℝ) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q1 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q1]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q2 : BernsteinGrid :=
  ⟨⟨191 / 4, 331 / 8, 65 / 2, 41 / 2, 4⟩,
   ⟨197 / 4, 1379 / 32, 821 / 24, 87 / 4, 4⟩,
   ⟨991 / 20, 879 / 20, 17039 / 480, 1853 / 80, 99 / 20⟩,
   ⟨973 / 20, 14053 / 320, 11621 / 320, 3949 / 160, 137 / 20⟩,
   ⟨14929 / 320, 27523 / 640, 35107 / 960, 8353 / 320, 47 / 5⟩,
   ⟨2795 / 64, 21089 / 512, 6925 / 192, 1731 / 64, 12⟩,
   ⟨5087 / 128, 4907 / 128, 17663 / 512, 1729 / 64, 223 / 16⟩⟩
private lemma le_g0Q2 (u v : I) :
    hankelThreeEdgeOneZero ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) ≤ (991 / 20 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q2 (991 / 20 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q2]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q2)
    (991 / 20 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q2 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q2]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q3 : BernsteinGrid :=
  ⟨⟨2233 / 64, 9697 / 256, 20543 / 512, 5267 / 128, 5087 / 128⟩,
   ⟨891 / 32, 2003 / 64, 26303 / 768, 18505 / 512, 573 / 16⟩,
   ⟨1629 / 80, 773 / 32, 53119 / 1920, 9689 / 320, 9899 / 320⟩,
   ⟨131 / 10, 2717 / 160, 3319 / 160, 15207 / 640, 4023 / 160⟩,
   ⟨137 / 20, 829 / 80, 277 / 20, 67 / 4, 92 / 5⟩,
   ⟨5 / 2, 39 / 8, 29 / 4, 37 / 4, 21 / 2⟩,
   ⟨1, 1, 1, 1, 1⟩⟩
private lemma le_g0Q3 (u v : I) :
    hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) ≤ (5267 / 128 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q3 (5267 / 128 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q3]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q3)
    (5267 / 128 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q3 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q3]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q4 : BernsteinGrid :=
  ⟨⟨5087 / 128, 4907 / 128, 17663 / 512, 1729 / 64, 223 / 16⟩,
   ⟨573 / 16, 18167 / 512, 25289 / 768, 1727 / 64, 127 / 8⟩,
   ⟨9899 / 320, 10109 / 320, 58159 / 1920, 8313 / 320, 343 / 20⟩,
   ⟨4023 / 160, 16977 / 640, 1051 / 40, 47 / 2, 341 / 20⟩,
   ⟨92 / 5, 401 / 20, 409 / 20, 303 / 16, 59 / 4⟩,
   ⟨21 / 2, 47 / 4, 49 / 4, 93 / 8, 19 / 2⟩,
   ⟨1, 1, 1, 1, 1⟩⟩
private lemma le_g0Q4 (u v : I) :
    hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) ≤ (5087 / 128 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q4 (5087 / 128 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q4]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q4)
    (5087 / 128 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q4 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q4]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q11 : BernsteinGrid :=
  ⟨⟨60, 60, 119 / 2, 3745 / 64, 3649 / 64⟩,
   ⟨60, 1923 / 32, 5731 / 96, 30117 / 512, 14701 / 256⟩,
   ⟨119 / 2, 19103 / 320, 456343 / 7680, 300401 / 5120, 293907 / 5120⟩,
   ⟨18723 / 320, 9411 / 160, 600823 / 10240, 594667 / 10240, 1166459 / 20480⟩,
   ⟨18257 / 320, 117727 / 2048, 235457 / 4096, 4673237 / 81920, 4595849 / 81920⟩,
   ⟨28247 / 512, 456537 / 8192, 915641 / 16384, 7290803 / 131072, 3595905 / 65536⟩,
   ⟨216721 / 4096, 1756493 / 32768, 7067867 / 131072, 14115709 / 262144, 13970539 / 262144⟩⟩
private lemma le_g0Q11 (u v : I) :
    hankelThreeEdgeOneZero ((u : ℝ) / 4) ((v : ℝ) / 4) ≤ (1923 / 32 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q11 (1923 / 32 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q11]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q11)
    (1923 / 32 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((u : ℝ) / 4) ((v : ℝ) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q11 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q11]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q12 : BernsteinGrid :=
  ⟨⟨3649 / 64, 3553 / 64, 107 / 2, 815 / 16, 191 / 4⟩,
   ⟨14701 / 256, 28687 / 512, 20779 / 384, 6609 / 128, 97 / 2⟩,
   ⟨293907 / 5120, 287413 / 5120, 417379 / 7680, 33271 / 640, 979 / 20⟩,
   ⟨1166459 / 20480, 35737 / 640, 555073 / 10240, 266233 / 5120, 491 / 10⟩,
   ⟨4595849 / 81920, 4518461 / 81920, 1099897 / 20480, 1058427 / 20480, 250657 / 5120⟩,
   ⟨3595905 / 65536, 7092817 / 131072, 1732289 / 32768, 1672755 / 32768, 24847 / 512⟩,
   ⟨13970539 / 262144, 13825369 / 262144, 6777527 / 131072, 1642283 / 32768, 391817 / 8192⟩⟩
private lemma le_g0Q12 (u v : I) :
    hankelThreeEdgeOneZero ((u : ℝ) / 4) ((1 + (v : ℝ)) / 4) ≤ (14701 / 256 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q12 (14701 / 256 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q12]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q12)
    (14701 / 256 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((u : ℝ) / 4) ((1 + (v : ℝ)) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q12 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q12]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q13 : BernsteinGrid :=
  ⟨⟨216721 / 4096, 1756493 / 32768, 7067867 / 131072, 14115709 / 262144, 13970539 / 262144⟩,
   ⟨103733 / 2048, 843419 / 16384, 3405303 / 65536, 3412453 / 65536, 6778729 / 131072⟩,
   ⟨245837 / 5120, 401253 / 8192, 1626395 / 32768, 16363463 / 327680, 16317991 / 327680⟩,
   ⟨115337 / 2560, 945367 / 20480, 3849131 / 81920, 121573 / 2560, 7794061 / 163840⟩,
   ⟨53541 / 1280, 441089 / 10240, 1083137 / 24576, 3667901 / 81920, 738539 / 16384⟩,
   ⟨4917 / 128, 40747 / 1024, 503237 / 12288, 171395 / 4096, 347017 / 8192⟩,
   ⟨2233 / 64, 18629 / 512, 77195 / 2048, 158743 / 4096, 161659 / 4096⟩⟩
private lemma le_g0Q13 (u v : I) :
    hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 4) ((v : ℝ) / 4) ≤ (7067867 / 131072 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q13 (7067867 / 131072 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q13]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q13)
    (7067867 / 131072 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 4) ((v : ℝ) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q13 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q13]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffG0Q14 : BernsteinGrid :=
  ⟨⟨13970539 / 262144, 13825369 / 262144, 6777527 / 131072, 1642283 / 32768, 391817 / 8192⟩,
   ⟨6778729 / 131072, 841569 / 16384, 3312949 / 65536, 1611811 / 32768, 193041 / 4096⟩,
   ⟨16317991 / 327680, 16272519 / 327680, 8041031 / 163840, 982247 / 20480, 472639 / 10240⟩,
   ⟨7794061 / 163840, 780745 / 16384, 3875909 / 81920, 380553 / 8192, 45999 / 1024⟩,
   ⟨738539 / 16384, 3717489 / 81920, 5564449 / 122880, 457597 / 10240, 111193 / 2560⟩,
   ⟨347017 / 8192, 87811 / 2048, 528599 / 12288, 87407 / 2048, 10677 / 256⟩,
   ⟨161659 / 4096, 164575 / 4096, 83027 / 2048, 5177 / 128, 5087 / 128⟩⟩
private lemma le_g0Q14 (u v : I) :
    hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 4) ((1 + (v : ℝ)) / 4) ≤ (13970539 / 262144 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffG0Q14 (13970539 / 262144 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffG0Q14]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffG0Q14)
    (13970539 / 262144 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 4) ((1 + (v : ℝ)) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffG0Q14 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffG0Q14]
    rw [hankelThreeEdgeOneZero_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfWhole : BernsteinGrid :=
  ⟨⟨60, 60, 52, 46, 40⟩,
   ⟨60, 127 / 2, 179 / 3, 55, 40⟩,
   ⟨52, 59, 1829 / 30, 603 / 10, 209 / 5⟩,
   ⟨75 / 2, 477 / 10, 1123 / 20, 1217 / 20, 227 / 5⟩,
   ⟨22, 35, 728 / 15, 283 / 5, 234 / 5⟩,
   ⟨10, 23, 36, 43, 38⟩,
   ⟨15 / 4, 15 / 4, 15 / 4, 15 / 4, 15 / 4⟩⟩
private lemma le_ghalfWhole (u v : I) :
    hankelThreeEdgeOneHalf (u : ℝ) (v : ℝ) ≤ (127 / 2 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfWhole (127 / 2 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfWhole]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfWhole)
    (127 / 2 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf (u : ℝ) (v : ℝ) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfWhole i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfWhole]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ1 : BernsteinGrid :=
  ⟨⟨60, 60, 58, 221 / 4, 209 / 4⟩,
   ⟨60, 487 / 8, 359 / 6, 1853 / 32, 221 / 4⟩,
   ⟨58, 239 / 4, 9563 / 160, 1177 / 20, 2273 / 40⟩,
   ⟨867 / 16, 9087 / 160, 37079 / 640, 1861 / 32, 18241 / 320⟩,
   ⟨49, 8389 / 160, 8753 / 160, 3591 / 64, 17909 / 320⟩,
   ⟨1375 / 32, 6035 / 128, 38761 / 768, 27123 / 512, 6891 / 128⟩,
   ⟨9375 / 256, 10581 / 256, 23265 / 512, 12489 / 256, 12921 / 256⟩⟩
private lemma le_ghalfQ1 (u v : I) :
    hankelThreeEdgeOneHalf ((u : ℝ) / 2) ((v : ℝ) / 2) ≤ (487 / 8 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ1 (487 / 8 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ1]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ1)
    (487 / 8 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((u : ℝ) / 2) ((v : ℝ) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ1 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ1]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ2 : BernsteinGrid :=
  ⟨⟨209 / 4, 197 / 4, 46, 43, 40⟩,
   ⟨221 / 4, 1683 / 32, 1181 / 24, 181 / 4, 40⟩,
   ⟨2273 / 40, 274 / 5, 8267 / 160, 3781 / 80, 809 / 20⟩,
   ⟨18241 / 320, 1117 / 20, 34127 / 640, 15671 / 320, 827 / 20⟩,
   ⟨17909 / 320, 17863 / 320, 8661 / 160, 1607 / 32, 849 / 20⟩,
   ⟨6891 / 128, 28005 / 512, 41407 / 768, 6485 / 128, 173 / 4⟩,
   ⟨12921 / 256, 13353 / 256, 26721 / 512, 6357 / 128, 10995 / 256⟩⟩
private lemma le_ghalfQ2 (u v : I) :
    hankelThreeEdgeOneHalf ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) ≤ (18241 / 320 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ2 (18241 / 320 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ2]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ2)
    (18241 / 320 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ2 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ2]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ3 : BernsteinGrid :=
  ⟨⟨9375 / 256, 10581 / 256, 23265 / 512, 12489 / 256, 12921 / 256⟩,
   ⟨3875 / 128, 2273 / 64, 15517 / 384, 22833 / 512, 3015 / 64⟩,
   ⟨1511 / 64, 9333 / 320, 66401 / 1920, 5037 / 128, 3401 / 80⟩,
   ⟨549 / 32, 3627 / 160, 18033 / 640, 4235 / 128, 11693 / 320⟩,
   ⟨183 / 16, 261 / 16, 5093 / 240, 128 / 5, 2303 / 80⟩,
   ⟨55 / 8, 81 / 8, 107 / 8, 65 / 4, 147 / 8⟩,
   ⟨15 / 4, 15 / 4, 15 / 4, 15 / 4, 15 / 4⟩⟩
private lemma le_ghalfQ3 (u v : I) :
    hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) ≤ (12921 / 256 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ3 (12921 / 256 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ3]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ3)
    (12921 / 256 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ3 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ3]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ4 : BernsteinGrid :=
  ⟨⟨12921 / 256, 13353 / 256, 26721 / 512, 6357 / 128, 10995 / 256⟩,
   ⟨3015 / 64, 25407 / 512, 9689 / 192, 6229 / 128, 5459 / 128⟩,
   ⟨3401 / 80, 29231 / 640, 90677 / 1920, 1479 / 32, 13199 / 320⟩,
   ⟨11693 / 320, 25597 / 640, 26877 / 640, 13339 / 320, 6071 / 160⟩,
   ⟨2303 / 80, 1279 / 40, 8153 / 240, 2729 / 80, 2531 / 80⟩,
   ⟨147 / 8, 41 / 2, 175 / 8, 177 / 8, 167 / 8⟩,
   ⟨15 / 4, 15 / 4, 15 / 4, 15 / 4, 15 / 4⟩⟩
private lemma le_ghalfQ4 (u v : I) :
    hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) ≤ (26721 / 512 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ4 (26721 / 512 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ4]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ4)
    (26721 / 512 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ4 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ4]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ11 : BernsteinGrid :=
  ⟨⟨60, 60, 119 / 2, 1877 / 32, 3685 / 64⟩,
   ⟨60, 1927 / 32, 5755 / 96, 30377 / 512, 14965 / 256⟩,
   ⟨119 / 2, 959 / 16, 460049 / 7680, 60951 / 1024, 301427 / 5120⟩,
   ⟨7491 / 128, 151497 / 2560, 1216171 / 20480, 2426941 / 40960, 1205039 / 20480⟩,
   ⟨3655 / 64, 296857 / 5120, 448723 / 7680, 2398229 / 40960, 4783221 / 81920⟩,
   ⟨56635 / 1024, 461947 / 8192, 1870411 / 32768, 7531625 / 131072, 3772097 / 65536⟩,
   ⟨871215 / 16384, 27885 / 512, 7260375 / 131072, 14688015 / 262144, 14781075 / 262144⟩⟩
private lemma le_ghalfQ11 (u v : I) :
    hankelThreeEdgeOneHalf ((u : ℝ) / 4) ((v : ℝ) / 4) ≤ (1927 / 32 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ11 (1927 / 32 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ11]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ11)
    (1927 / 32 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((u : ℝ) / 4) ((v : ℝ) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ11 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ11]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ12 : BernsteinGrid :=
  ⟨⟨3685 / 64, 113 / 2, 883 / 16, 215 / 4, 209 / 4⟩,
   ⟨14965 / 256, 29483 / 512, 21679 / 384, 7061 / 128, 215 / 4⟩,
   ⟨301427 / 5120, 298099 / 5120, 440081 / 7680, 35959 / 640, 8783 / 160⟩,
   ⟨1205039 / 20480, 478643 / 8192, 236489 / 4096, 290929 / 5120, 142553 / 2560⟩,
   ⟨4783221 / 81920, 74531 / 1280, 3550073 / 61440, 146151 / 2560, 287417 / 5120⟩,
   ⟨3772097 / 65536, 7556763 / 131072, 470745 / 8192, 1868191 / 32768, 230457 / 4096⟩,
   ⟨14781075 / 262144, 14874135 / 262144, 7446495 / 131072, 1854975 / 32768, 918825 / 16384⟩⟩
private lemma le_ghalfQ12 (u v : I) :
    hankelThreeEdgeOneHalf ((u : ℝ) / 4) ((1 + (v : ℝ)) / 4) ≤ (301427 / 5120 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ12 (301427 / 5120 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ12]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ12)
    (301427 / 5120 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((u : ℝ) / 4) ((1 + (v : ℝ)) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ12 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ12]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ13 : BernsteinGrid :=
  ⟨⟨871215 / 16384, 27885 / 512, 7260375 / 131072, 14688015 / 262144, 14781075 / 262144⟩,
   ⟨418135 / 8192, 430373 / 8192, 3519553 / 65536, 3578195 / 65536, 7236881 / 131072⟩,
   ⟨198975 / 4096, 514779 / 10240, 25399237 / 491520, 17309657 / 327680, 17596319 / 327680⟩,
   ⟨93879 / 2048, 488691 / 10240, 4043133 / 81920, 1039429 / 20480, 1700161 / 32768⟩,
   ⟨43919 / 1024, 57539 / 1280, 5750513 / 122880, 3967591 / 81920, 4080383 / 81920⟩,
   ⟨20375 / 512, 21513 / 512, 541379 / 12288, 188037 / 4096, 389201 / 8192⟩,
   ⟨9375 / 256, 4989 / 128, 84339 / 2048, 177009 / 4096, 184371 / 4096⟩⟩
private lemma le_ghalfQ13 (u v : I) :
    hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 4) ((v : ℝ) / 4) ≤ (14781075 / 262144 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ13 (14781075 / 262144 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ13]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ13)
    (14781075 / 262144 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 4) ((v : ℝ) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ13 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ13]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

private noncomputable def coeffGhalfQ14 : BernsteinGrid :=
  ⟨⟨14781075 / 262144, 14874135 / 262144, 7446495 / 131072, 1854975 / 32768, 918825 / 16384⟩,
   ⟨7236881 / 131072, 1829343 / 32768, 3680535 / 65536, 1841759 / 32768, 457911 / 8192⟩,
   ⟨17596319 / 327680, 17882981 / 327680, 27119209 / 491520, 142021 / 2560, 1134653 / 20480⟩,
   ⟨1700161 / 32768, 4343089 / 81920, 4413879 / 81920, 2229949 / 40960, 559207 / 10240⟩,
   ⟨4080383 / 81920, 838635 / 16384, 1285453 / 24576, 543941 / 10240, 274061 / 5120⟩,
   ⟨389201 / 8192, 50291 / 1024, 620141 / 12288, 105507 / 2048, 26703 / 512⟩,
   ⟨184371 / 4096, 191733 / 4096, 99063 / 2048, 12705 / 256, 12921 / 256⟩⟩
private lemma le_ghalfQ14 (u v : I) :
    hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 4) ((1 + (v : ℝ)) / 4) ≤ (7446495 / 131072 : ℝ) := by
  have hmax : bernsteinGridAllLe coeffGhalfQ14 (7446495 / 131072 : ℝ) := by
    norm_num [bernsteinGridAllLe, bernsteinRowFiveAllLe, coeffGhalfQ14]
  have hle := bivariate_bernstein_le_of_forall_le (bernsteinGridGet coeffGhalfQ14)
    (7446495 / 131072 : ℝ) u v (forall_of_bernsteinGridAllLe hmax)
  have hid : hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 4) ((1 + (v : ℝ)) / 4) =
      ∑ i : Fin 7, ∑ j : Fin 5,
        bernsteinGridGet coeffGhalfQ14 i j * bernstein 6 i u * bernstein 4 j v := by
    rw [sum_bernsteinGrid]
    dsimp only [bernsteinGridPoly]
    simp only [bernsteinRowPoly_eq]
    dsimp only [coeffGhalfQ14]
    rw [hankelThreeEdgeOneHalf_eq_expanded]
    ring1
  rwa [hid]

/-- Summary of all nine Bernstein upper bounds for $G_0$ recorded in the paper (`[0, 1]^2`,
`Q_1..Q_4`, and `Q_11..Q_14`). -/
theorem hankelThreeEdgeOneZero_bounds_summary (u v : I) :
    hankelThreeEdgeOneZero (u : ℝ) (v : ℝ) ≤ 123 / 2 ∧
      hankelThreeEdgeOneZero ((u : ℝ) / 2) ((v : ℝ) / 2) ≤ 483 / 8 ∧
      hankelThreeEdgeOneZero ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) ≤ 991 / 20 ∧
      hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) ≤ 5267 / 128 ∧
      hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) ≤ 5087 / 128 ∧
      hankelThreeEdgeOneZero ((u : ℝ) / 4) ((v : ℝ) / 4) ≤ 1923 / 32 ∧
      hankelThreeEdgeOneZero ((u : ℝ) / 4) ((1 + (v : ℝ)) / 4) ≤ 14701 / 256 ∧
      hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 4) ((v : ℝ) / 4) ≤ 7067867 / 131072 ∧
      hankelThreeEdgeOneZero ((1 + (u : ℝ)) / 4) ((1 + (v : ℝ)) / 4) ≤ 13970539 / 262144 :=
  ⟨le_g0Whole u v, le_g0Q1 u v, le_g0Q2 u v, le_g0Q3 u v, le_g0Q4 u v,
    le_g0Q11 u v, le_g0Q12 u v, le_g0Q13 u v, le_g0Q14 u v⟩

/-- Summary of all nine Bernstein upper bounds for $G_{1/2}$ recorded in the paper (`[0, 1]^2`,
`Q_1..Q_4`, and `Q_11..Q_14`). -/
theorem hankelThreeEdgeOneHalf_bounds_summary (u v : I) :
    hankelThreeEdgeOneHalf (u : ℝ) (v : ℝ) ≤ 127 / 2 ∧
      hankelThreeEdgeOneHalf ((u : ℝ) / 2) ((v : ℝ) / 2) ≤ 487 / 8 ∧
      hankelThreeEdgeOneHalf ((u : ℝ) / 2) ((1 + (v : ℝ)) / 2) ≤ 18241 / 320 ∧
      hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 2) ((v : ℝ) / 2) ≤ 12921 / 256 ∧
      hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 2) ((1 + (v : ℝ)) / 2) ≤ 26721 / 512 ∧
      hankelThreeEdgeOneHalf ((u : ℝ) / 4) ((v : ℝ) / 4) ≤ 1927 / 32 ∧
      hankelThreeEdgeOneHalf ((u : ℝ) / 4) ((1 + (v : ℝ)) / 4) ≤ 301427 / 5120 ∧
      hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 4) ((v : ℝ) / 4) ≤ 14781075 / 262144 ∧
      hankelThreeEdgeOneHalf ((1 + (u : ℝ)) / 4) ((1 + (v : ℝ)) / 4) ≤ 7446495 / 131072 :=
  ⟨le_ghalfWhole u v, le_ghalfQ1 u v, le_ghalfQ2 u v, le_ghalfQ3 u v, le_ghalfQ4 u v,
    le_ghalfQ11 u v, le_ghalfQ12 u v, le_ghalfQ13 u v, le_ghalfQ14 u v⟩

private lemma pow_two_add_mul_pow_le {p x : ℝ} (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4)
    (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) (a b : ℕ) :
    p ^ (2 + a) * x ^ b ≤ (1 / 4 : ℝ) ^ (a + b) * p ^ 2 := by
  have hp_pow : p ^ a ≤ (1 / 4 : ℝ) ^ a := pow_le_pow_left₀ hp0 hp4 a
  have hx_pow : x ^ b ≤ (1 / 4 : ℝ) ^ b := pow_le_pow_left₀ hx0 hx4 b
  have hprod : p ^ a * x ^ b ≤ (1 / 4 : ℝ) ^ (a + b) := by
    rw [pow_add]
    exact mul_le_mul hp_pow hx_pow (pow_nonneg hx0 b) (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg p)
  have hlhs : p ^ a * x ^ b * p ^ 2 = p ^ (2 + a) * x ^ b := by
    rw [pow_add]
    ring
  rwa [hlhs] at hmul

/-- Direct quadratic bound $G_0(p, x) \le 60 - 75 p^2 - 26 x^2 \le 60$ on
$Q_{11} = [0, 1 / 4] \times [0, 1 / 4]$. -/
theorem hankelThreeEdgeOneZero_le_q11_quad {p x : ℝ}
    (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    hankelThreeEdgeOneZero p x ≤ 60 - 75 * p ^ 2 - 26 * x ^ 2 := by
  rw [hankelThreeEdgeOneZero_eq_expanded]
  have hb1 : 24 * p * x ^ 2 ≤ 6 * p * x := by nlinarith [mul_nonneg hp0 hx0]
  have hb2 : 36 * p ^ 2 * x ≤ 9 * p ^ 2 := by nlinarith [sq_nonneg p]
  have hb3 : 117 * p ^ 2 * x ^ 2 ≤ (117 / 16) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 0 2
    norm_num at h
    linarith
  have hb4 : 4 * x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  have hb5 : 60 * p ^ 4 ≤ (15 / 4) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 2 0
    norm_num at h
    linarith
  have hb6 : 12 * p ^ 3 ≤ 3 * p ^ 2 := by nlinarith [sq_nonneg p]
  have hb7 : 36 * p ^ 5 * x ^ 2 ≤ (9 / 256) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 3 2
    norm_num at h
    linarith
  have hb8 : 36 * p ^ 5 * x ^ 3 ≤ (9 / 1024) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 3 3
    norm_num at h
    linarith
  have hb9 : 12 * p ^ 4 * x ^ 3 ≤ (3 / 256) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 2 3
    norm_num at h
    linarith
  have hb10 : 48 * p ^ 3 * x ^ 4 ≤ (3 / 64) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 1 4
    norm_num at h
    linarith
  have hb11 : 36 * p ^ 2 * x ^ 4 ≤ (9 / 64) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 0 4
    norm_num at h
    linarith
  have hb12 : p ^ 6 ≤ (1 / 256) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 4 0
    norm_num at h
    linarith
  have hb13 : 9 * p ^ 6 * x ^ 2 ≤ (9 / 4096) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 4 2
    norm_num at h
    linarith
  have hb14 : 12 * p ^ 6 * x ^ 4 ≤ (3 / 16384) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 4 4
    norm_num at h
    linarith
  have hneg : 0 ≤ 12 * x ^ 4 + 36 * p * x ^ 3 + 24 * p * x ^ 4 + 12 * p ^ 2 * x ^ 3 +
      60 * p ^ 3 * x ^ 2 + 30 * p ^ 4 * x + 78 * p ^ 4 * x ^ 2 + 36 * p ^ 4 * x ^ 4 +
      12 * p ^ 5 + 36 * p ^ 5 * x + 24 * p ^ 5 * x ^ 4 + 6 * p ^ 6 * x + 4 * p ^ 6 * x ^ 3 := by
    positivity
  have hpx : 42 * p * x ≤ 21 * p ^ 2 + 21 * x ^ 2 := by
    nlinarith [sq_nonneg (p - x)]
  linarith [sq_nonneg p]

/-- Direct quadratic bound $G_{1/2}(p, x) \le 60 - 37 p^2 - \frac{17}{4} x^2 \le 60$ on
$Q_{11} = [0, 1 / 4] \times [0, 1 / 4]$. -/
theorem hankelThreeEdgeOneHalf_le_q11_quad {p x : ℝ}
    (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    hankelThreeEdgeOneHalf p x ≤ 60 - 37 * p ^ 2 - (17 / 4) * x ^ 2 := by
  rw [hankelThreeEdgeOneHalf_eq_expanded]
  have hb1 : 24 * p * x ^ 2 ≤ 6 * p * x := by nlinarith [mul_nonneg hp0 hx0]
  have hb2 : 147 * p ^ 2 * x ^ 2 ≤ (147 / 16) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 0 2
    norm_num at h
    linarith
  have hb3 : 40 * x ^ 3 ≤ 10 * x ^ 2 := by nlinarith [sq_nonneg x]
  have hb4 : 12 * p ^ 4 * x ≤ (3 / 16) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 2 1
    norm_num at h
    linarith
  have hb5 : 60 * p ^ 4 ≤ (15 / 4) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 2 0
    norm_num at h
    linarith
  have hb6 : 30 * p ^ 3 ≤ (15 / 2) * p ^ 2 := by nlinarith [sq_nonneg p]
  have hb7 : 54 * p ^ 5 * x ^ 2 ≤ (27 / 512) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 3 2
    norm_num at h
    linarith
  have hb8 : 60 * p ^ 5 * x ^ 3 ≤ (15 / 1024) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 3 3
    norm_num at h
    linarith
  have hb9 : 24 * p ^ 4 * x ^ 3 ≤ (3 / 128) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 2 3
    norm_num at h
    linarith
  have hb10 : 48 * p ^ 3 * x ^ 4 ≤ (3 / 64) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 1 4
    norm_num at h
    linarith
  have hb11 : 24 * p ^ 3 * x ^ 3 ≤ (3 / 32) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 1 3
    norm_num at h
    linarith
  have hb12 : 36 * p ^ 2 * x ^ 4 ≤ (9 / 64) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 0 4
    norm_num at h
    linarith
  have hb13 : (15 / 4) * p ^ 6 ≤ (15 / 1024) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 4 0
    norm_num at h
    linarith
  have hb14 : 21 * p ^ 6 * x ^ 2 ≤ (21 / 4096) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 4 2
    norm_num at h
    linarith
  have hb15 : 12 * p ^ 6 * x ^ 4 ≤ (3 / 16384) * p ^ 2 := by
    have h := pow_two_add_mul_pow_le hp0 hp4 hx0 hx4 4 4
    norm_num at h
    linarith
  have hneg : 0 ≤ 12 * x ^ 4 + 84 * p * x ^ 3 + 24 * p * x ^ 4 + 36 * p ^ 2 * x ^ 3 +
      24 * p ^ 3 * x + 78 * p ^ 3 * x ^ 2 + 120 * p ^ 4 * x ^ 2 + 36 * p ^ 4 * x ^ 4 +
      30 * p ^ 5 + 60 * p ^ 5 * x + 24 * p ^ 5 * x ^ 4 + 12 * p ^ 6 * x + 28 * p ^ 6 * x ^ 3 := by
    positivity
  have hpx : 90 * p * x ≤ 60 * p ^ 2 + (135 / 4) * x ^ 2 := by
    nlinarith [sq_nonneg (4 * p - 3 * x)]
  linarith [sq_nonneg p]

/-- Global upper bound $G_0(p, x) \le 60$ on $[0, 1] \times [0, 1]$. -/
theorem hankelThreeEdgeOneZero_le_sixty {p x : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hankelThreeEdgeOneZero p x ≤ 60 := by
  by_cases hp2 : p ≤ 1 / 2
  · by_cases hx2 : x ≤ 1 / 2
    · by_cases hp4 : p ≤ 1 / 4
      · by_cases hx4 : x ≤ 1 / 4
        · have h := hankelThreeEdgeOneZero_le_q11_quad hp.1 hp4 hx.1 hx4
          nlinarith [sq_nonneg p, sq_nonneg x]
        · push Not at hx4
          let u : I := ⟨4 * p, by linarith [hp.1], by linarith⟩
          let v : I := ⟨4 * x - 1, by linarith, by linarith⟩
          have h := le_g0Q12 u v
          have hu_eq : ((u : ℝ) / 4) = p := by
            dsimp [u]
            ring
          have hv_eq : ((1 + (v : ℝ)) / 4) = x := by
            dsimp [v]
            ring
          rw [hu_eq, hv_eq] at h
          linarith
      · push Not at hp4
        by_cases hx4 : x ≤ 1 / 4
        · let u : I := ⟨4 * p - 1, by linarith, by linarith⟩
          let v : I := ⟨4 * x, by linarith [hx.1], by linarith⟩
          have h := le_g0Q13 u v
          have hu_eq : ((1 + (u : ℝ)) / 4) = p := by
            dsimp [u]
            ring
          have hv_eq : ((v : ℝ) / 4) = x := by
            dsimp [v]
            ring
          rw [hu_eq, hv_eq] at h
          linarith
        · push Not at hx4
          let u : I := ⟨4 * p - 1, by linarith, by linarith⟩
          let v : I := ⟨4 * x - 1, by linarith, by linarith⟩
          have h := le_g0Q14 u v
          have hu_eq : ((1 + (u : ℝ)) / 4) = p := by
            dsimp [u]
            ring
          have hv_eq : ((1 + (v : ℝ)) / 4) = x := by
            dsimp [v]
            ring
          rw [hu_eq, hv_eq] at h
          linarith
    · push Not at hx2
      let u : I := ⟨2 * p, by linarith [hp.1], by linarith⟩
      let v : I := ⟨2 * x - 1, by linarith, by linarith [hx.2]⟩
      have h := le_g0Q2 u v
      have hu_eq : ((u : ℝ) / 2) = p := by
        dsimp [u]
        ring
      have hv_eq : ((1 + (v : ℝ)) / 2) = x := by
        dsimp [v]
        ring
      rw [hu_eq, hv_eq] at h
      linarith
  · push Not at hp2
    by_cases hx2 : x ≤ 1 / 2
    · let u : I := ⟨2 * p - 1, by linarith, by linarith [hp.2]⟩
      let v : I := ⟨2 * x, by linarith [hx.1], by linarith⟩
      have h := le_g0Q3 u v
      have hu_eq : ((1 + (u : ℝ)) / 2) = p := by
        dsimp [u]
        ring
      have hv_eq : ((v : ℝ) / 2) = x := by
        dsimp [v]
        ring
      rw [hu_eq, hv_eq] at h
      linarith
    · push Not at hx2
      let u : I := ⟨2 * p - 1, by linarith, by linarith [hp.2]⟩
      let v : I := ⟨2 * x - 1, by linarith, by linarith [hx.2]⟩
      have h := le_g0Q4 u v
      have hu_eq : ((1 + (u : ℝ)) / 2) = p := by
        dsimp [u]
        ring
      have hv_eq : ((1 + (v : ℝ)) / 2) = x := by
        dsimp [v]
        ring
      rw [hu_eq, hv_eq] at h
      linarith

/-- Global upper bound $G_{1/2}(p, x) \le 60$ on $[0, 1] \times [0, 1]$. -/
theorem hankelThreeEdgeOneHalf_le_sixty {p x : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hankelThreeEdgeOneHalf p x ≤ 60 := by
  by_cases hp2 : p ≤ 1 / 2
  · by_cases hx2 : x ≤ 1 / 2
    · by_cases hp4 : p ≤ 1 / 4
      · by_cases hx4 : x ≤ 1 / 4
        · have h := hankelThreeEdgeOneHalf_le_q11_quad hp.1 hp4 hx.1 hx4
          nlinarith [sq_nonneg p, sq_nonneg x]
        · push Not at hx4
          let u : I := ⟨4 * p, by linarith [hp.1], by linarith⟩
          let v : I := ⟨4 * x - 1, by linarith, by linarith⟩
          have h := le_ghalfQ12 u v
          have hu_eq : ((u : ℝ) / 4) = p := by
            dsimp [u]
            ring
          have hv_eq : ((1 + (v : ℝ)) / 4) = x := by
            dsimp [v]
            ring
          rw [hu_eq, hv_eq] at h
          linarith
      · push Not at hp4
        by_cases hx4 : x ≤ 1 / 4
        · let u : I := ⟨4 * p - 1, by linarith, by linarith⟩
          let v : I := ⟨4 * x, by linarith [hx.1], by linarith⟩
          have h := le_ghalfQ13 u v
          have hu_eq : ((1 + (u : ℝ)) / 4) = p := by
            dsimp [u]
            ring
          have hv_eq : ((v : ℝ) / 4) = x := by
            dsimp [v]
            ring
          rw [hu_eq, hv_eq] at h
          linarith
        · push Not at hx4
          let u : I := ⟨4 * p - 1, by linarith, by linarith⟩
          let v : I := ⟨4 * x - 1, by linarith, by linarith⟩
          have h := le_ghalfQ14 u v
          have hu_eq : ((1 + (u : ℝ)) / 4) = p := by
            dsimp [u]
            ring
          have hv_eq : ((1 + (v : ℝ)) / 4) = x := by
            dsimp [v]
            ring
          rw [hu_eq, hv_eq] at h
          linarith
    · push Not at hx2
      let u : I := ⟨2 * p, by linarith [hp.1], by linarith⟩
      let v : I := ⟨2 * x - 1, by linarith, by linarith [hx.2]⟩
      have h := le_ghalfQ2 u v
      have hu_eq : ((u : ℝ) / 2) = p := by
        dsimp [u]
        ring
      have hv_eq : ((1 + (v : ℝ)) / 2) = x := by
        dsimp [v]
        ring
      rw [hu_eq, hv_eq] at h
      linarith
  · push Not at hp2
    by_cases hx2 : x ≤ 1 / 2
    · let u : I := ⟨2 * p - 1, by linarith, by linarith [hp.2]⟩
      let v : I := ⟨2 * x, by linarith [hx.1], by linarith⟩
      have h := le_ghalfQ3 u v
      have hu_eq : ((1 + (u : ℝ)) / 2) = p := by
        dsimp [u]
        ring
      have hv_eq : ((v : ℝ) / 2) = x := by
        dsimp [v]
        ring
      rw [hu_eq, hv_eq] at h
      linarith
    · push Not at hx2
      let u : I := ⟨2 * p - 1, by linarith, by linarith [hp.2]⟩
      let v : I := ⟨2 * x - 1, by linarith, by linarith [hx.2]⟩
      have h := le_ghalfQ4 u v
      have hu_eq : ((1 + (u : ℝ)) / 2) = p := by
        dsimp [u]
        ring
      have hv_eq : ((1 + (v : ℝ)) / 2) = x := by
        dsimp [v]
        ring
      rw [hu_eq, hv_eq] at h
      linarith

/-- Sharp global upper bound $G_1(p, x, t) \le 60$ on $[0, 1] \times [0, 1] \times [0, 1 / 2]$. -/
theorem hankelThreeEdgeOne_le_sixty {p x t : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    hankelThreeEdgeOne p x t ≤ 60 := by
  have hmax := hankelThreeEdgeOne_le_max_endpoints hp.1 hp.2 hx.1 ht.1 ht.2
  exact hmax.trans (max_le (hankelThreeEdgeOneZero_le_sixty hp hx)
    (hankelThreeEdgeOneHalf_le_sixty hp hx))

end SubdivisionBounds

end Papers.arxiv_2604_16833
