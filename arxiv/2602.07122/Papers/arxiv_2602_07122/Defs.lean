module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aung Phone Maw, "Revisiting an infinitely
   nested radical", arXiv:2602.07122, https://arxiv.org/abs/2602.07122v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecificLimits.NestedRadical
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Definitions for `arXiv:2602.07122`: Nested Radical Iterations and Specializations

This module defines the step coefficients, partial-sum trajectories, finite nested radical
iterates, and concrete nested radical approximant sequences studied in `arXiv:2602.07122`
(*Revisiting an infinitely nested radical* by Aung Phone Maw), expressed directly on the canonical
shared carriers `Real.nestedSqrt` and `Real.nestedRadical` from
`PaperLib.Analysis.SpecificLimits.NestedRadical`.

In `main.tex`, sequences are written `1`-indexed (`a₁, a₂, …` and
`n₁, n₂, …`). For seamless interoperability with `ℕ`-indexed sequence APIs (`0, 1, 2, …`), we
define both `0`-indexed sequence formulations (`k : ℕ` representing the `(k + 1)`-st radical layer)
and explicit `1`-indexed partial-sum formulas matching the paper's display equations verbatim.

## Main declarations

* `Papers.arxiv_2602_07122.partialSum`: cumulative shift `x + ∑ i ∈ Finset.range k, n i` entering
  the `(k + 1)`-st layer of Propositions 1 and 2.
* `Papers.arxiv_2602_07122.ramanujanConst`, `Papers.arxiv_2602_07122.ramanujanCoeff`,
  `Papers.arxiv_2602_07122.ramanujanIter`: constant term, multiplier coefficient, and depth-`N`
  nested square-root iterate for Identity 1.
* `Papers.arxiv_2602_07122.cubeRootSq`, `Papers.arxiv_2602_07122.degreeThreeConst`,
  `Papers.arxiv_2602_07122.degreeThreeCoeff`, `Papers.arxiv_2602_07122.degreeThreeIter`:
  fractional root `\sqrt[3/2]{u} = u ^ (2 / 3)`, step coefficients, and depth-`N` nested iterate
  for Identity 2.
* `Papers.arxiv_2602_07122.radicandSum`, `Papers.arxiv_2602_07122.shiftedSqrt`,
  `Papers.arxiv_2602_07122.nestedSqrtConst`, `Papers.arxiv_2602_07122.nestedSqrtCoeff`,
  `Papers.arxiv_2602_07122.nestedSqrtIter`: cumulative radicand `x ^ 2 + ∑_{i ≤ k} n i`, square
  root `√(x ^ 2 + ∑_{i ≤ k} n i)`, step coefficients, and depth-`N` nested square-root iterate for
  Identity 3.
* `Papers.arxiv_2602_07122.ramanujan1911Seq`, `Papers.arxiv_2602_07122.oddQuadraticSeq`,
  `Papers.arxiv_2602_07122.evenQuadraticSeq`, `Papers.arxiv_2602_07122.evenQuadraticIntroSeq`,
  `Papers.arxiv_2602_07122.degreeThreeSeq`, `Papers.arxiv_2602_07122.irrationalShiftSeq`:
  zero-terminated approximant sequences for Equations (1.1), (1.3)–(1.6), and Corollaries 4–7.

## Source correspondence

* `main.tex` (`arXiv:2602.07122`):
  - Eq. (1.1) (`\label{exp1}`, lines 49–51): `ramanujan1911Seq`.
  - Eqs. (1.3)–(1.6) (lines 60–72): `oddQuadraticSeq`, `evenQuadraticIntroSeq`, `degreeThreeSeq`,
    `irrationalShiftSeq`.
  - Section 2, Proposition 1 (`\label{identity1}`, lines 75–99): `partialSum`, `ramanujanConst`,
    `ramanujanCoeff`, `ramanujanIter`.
  - Section 2, Proposition 2 (`\label{identity2}`, lines 101–121): `cubeRootSq`,
    `degreeThreeConst`, `degreeThreeCoeff`, `degreeThreeIter`.
  - Section 2, Proposition 3 (`\label{identity3}`, lines 123–142): `radicandSum`, `shiftedSqrt`,
    `nestedSqrtConst`, `nestedSqrtCoeff`, `nestedSqrtIter`.
  - Section 2, Corollaries 4–7 (lines 144–167): `oddQuadraticSeq`, `evenQuadraticSeq`,
    `degreeThreeSeq`, `irrationalShiftSeq`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2602_07122/Identities.lean` for formal
notes on sign/domain conditions and asymptotic tail-insensitivity hypotheses for Propositions 1–3,
as well as the display typo `F(x + n₂)` vs. `F(x + n₁ + n₂)` at line 86.
-/

public section

namespace Papers.arxiv_2602_07122

/-! ### Cumulative trajectories and general nested-radical iterations -/

/-- Cumulative shift `x + ∑ i ∈ Finset.range k, n i` entering layer `k` (`0`-indexed) of the formal
iterations in Propositions 1 and 2 of `arXiv:2602.07122`. -/
def partialSum (x : ℝ) (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  x + ∑ i ∈ Finset.range k, n i

theorem partialSum_def (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    partialSum x n k = x + ∑ i ∈ Finset.range k, n i := by
  rfl

@[simp]
theorem partialSum_zero (x : ℝ) (n : ℕ → ℝ) :
    partialSum x n 0 = x := by
  simp [partialSum]

@[simp]
theorem partialSum_succ (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    partialSum x n (k + 1) = partialSum x n k + n k := by
  simp only [partialSum, Finset.sum_range_succ]
  ring

@[simp]
theorem partialSum_shift (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    partialSum (x + n 0) (fun i ↦ n (i + 1)) k = partialSum x n (k + 1) := by
  rw [partialSum, partialSum, Finset.sum_range_succ']
  ring

/-- Additive term `n_k ^ 2 + a_k * n_k + a_k * (x + ∑_{i < k} n_i)` at layer `k` of Identity 1
(`Proposition 1`). -/
def ramanujanConst (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  n k ^ 2 + a k * n k + a k * partialSum x n k

theorem ramanujanConst_def (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    ramanujanConst a n x k = n k ^ 2 + a k * n k + a k * partialSum x n k := by
  rfl

@[simp]
theorem ramanujanConst_zero (a n : ℕ → ℝ) (x : ℝ) :
    ramanujanConst a n x 0 = n 0 ^ 2 + a 0 * n 0 + a 0 * x := by
  simp [ramanujanConst]

@[simp]
theorem ramanujanConst_shift (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    ramanujanConst (fun i ↦ a (i + 1)) (fun i ↦ n (i + 1)) (x + n 0) k =
      ramanujanConst a n x (k + 1) := by
  simp [ramanujanConst]

/-- Multiplier `(x + ∑_{i < k} n_i) - n_k - a_k` at layer `k` of Identity 1
(`Proposition 1`). -/
def ramanujanCoeff (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  partialSum x n k - n k - a k

theorem ramanujanCoeff_def (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    ramanujanCoeff a n x k = partialSum x n k - n k - a k := by
  rfl

@[simp]
theorem ramanujanCoeff_zero (a n : ℕ → ℝ) (x : ℝ) :
    ramanujanCoeff a n x 0 = x - n 0 - a 0 := by
  simp [ramanujanCoeff]

@[simp]
theorem ramanujanCoeff_shift (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    ramanujanCoeff (fun i ↦ a (i + 1)) (fun i ↦ n (i + 1)) (x + n 0) k =
      ramanujanCoeff a n x (k + 1) := by
  simp [ramanujanCoeff]

/-- Depth-`N` nested square-root radical for Identity 1 with terminal value
`t : ℝ`. In the paper's formal iteration, `t = F(x + ∑_{i < N} n_i)`; in the truncated infinite
radical, `t = 0`. -/
noncomputable def ramanujanIter (a n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  Real.nestedSqrt (ramanujanConst a n x) (ramanujanCoeff a n x) N t

theorem ramanujanIter_def (a n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) :
    ramanujanIter a n x N t =
      Real.nestedSqrt (ramanujanConst a n x) (ramanujanCoeff a n x) N t := by
  rfl

@[simp]
theorem ramanujanIter_zero (a n : ℕ → ℝ) (x t : ℝ) :
    ramanujanIter a n x 0 t = t := by
  simp [ramanujanIter]

@[simp]
theorem ramanujanIter_succ (a n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) :
    ramanujanIter a n x (N + 1) t =
      √(n 0 ^ 2 + a 0 * n 0 + a 0 * x +
        (x - n 0 - a 0) *
          ramanujanIter (fun i ↦ a (i + 1)) (fun i ↦ n (i + 1)) (x + n 0) N t) := by
  simp only [ramanujanIter, Real.nestedSqrt_succ, ramanujanConst_zero, ramanujanCoeff_zero]
  congr 3
  congr 1 <;> ext k <;> simp

/-- The `(3 / 2)`-th root `\sqrt[3/2]{u} = u ^ (2 / 3)` used in Identity 2
and Corollary 6 (Eq. (1.5)). -/
noncomputable def cubeRootSq (u : ℝ) : ℝ :=
  u ^ (2 / 3 : ℝ)

theorem cubeRootSq_def (u : ℝ) :
    cubeRootSq u = u ^ (2 / 3 : ℝ) := by
  rfl

@[simp]
theorem cubeRootSq_zero : cubeRootSq 0 = 0 := by
  rw [cubeRootSq, Real.zero_rpow (by norm_num)]

/-- Additive term `2 * n_k ^ 3 + 3 * n_k ^ 2 * (x + ∑_{i < k} n_i)` at layer `k` of Identity 2
(`Proposition 2`). -/
def degreeThreeConst (n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  2 * n k ^ 3 + 3 * n k ^ 2 * partialSum x n k

theorem degreeThreeConst_def (n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    degreeThreeConst n x k = 2 * n k ^ 3 + 3 * n k ^ 2 * partialSum x n k := by
  rfl

@[simp]
theorem degreeThreeConst_zero (n : ℕ → ℝ) (x : ℝ) :
    degreeThreeConst n x 0 = 2 * n 0 ^ 3 + 3 * n 0 ^ 2 * x := by
  simp [degreeThreeConst]

@[simp]
theorem degreeThreeConst_shift (n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    degreeThreeConst (fun i ↦ n (i + 1)) (x + n 0) k = degreeThreeConst n x (k + 1) := by
  simp [degreeThreeConst]

/-- Multiplier `(x + ∑_{i < k} n_i) - 2 * n_k` at layer `k` of Identity 2
(`Proposition 2`). -/
def degreeThreeCoeff (n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  partialSum x n k - 2 * n k

theorem degreeThreeCoeff_def (n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    degreeThreeCoeff n x k = partialSum x n k - 2 * n k := by
  rfl

@[simp]
theorem degreeThreeCoeff_zero (n : ℕ → ℝ) (x : ℝ) :
    degreeThreeCoeff n x 0 = x - 2 * n 0 := by
  simp [degreeThreeCoeff]

@[simp]
theorem degreeThreeCoeff_shift (n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    degreeThreeCoeff (fun i ↦ n (i + 1)) (x + n 0) k = degreeThreeCoeff n x (k + 1) := by
  simp [degreeThreeCoeff]

/-- Depth-`N` nested `(2 / 3)`-power radical for Identity 2 with terminal
value `t : ℝ`. -/
noncomputable def degreeThreeIter (n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  Real.nestedRadical (2 / 3 : ℝ) (degreeThreeConst n x) (degreeThreeCoeff n x) N t

theorem degreeThreeIter_def (n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) :
    degreeThreeIter n x N t =
      Real.nestedRadical (2 / 3 : ℝ) (degreeThreeConst n x) (degreeThreeCoeff n x) N t := by
  rfl

@[simp]
theorem degreeThreeIter_zero (n : ℕ → ℝ) (x t : ℝ) :
    degreeThreeIter n x 0 t = t := by
  simp [degreeThreeIter]

@[simp]
theorem degreeThreeIter_succ (n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) :
    degreeThreeIter n x (N + 1) t =
      cubeRootSq (2 * n 0 ^ 3 + 3 * n 0 ^ 2 * x +
        (x - 2 * n 0) * degreeThreeIter (fun i ↦ n (i + 1)) (x + n 0) N t) := by
  simp only [degreeThreeIter, Real.nestedRadical_succ, degreeThreeConst_zero,
    degreeThreeCoeff_zero, cubeRootSq]
  congr 3
  congr 1 <;> ext k <;> simp

/-- Cumulative radicand `x ^ 2 + ∑ i ∈ Finset.range (k + 1), n i` inside the inner square roots of
Identity 3 (`Proposition 3`). -/
def radicandSum (x : ℝ) (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  x ^ 2 + ∑ i ∈ Finset.range (k + 1), n i

theorem radicandSum_def (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    radicandSum x n k = x ^ 2 + ∑ i ∈ Finset.range (k + 1), n i := by
  rfl

@[simp]
theorem radicandSum_zero (x : ℝ) (n : ℕ → ℝ) :
    radicandSum x n 0 = x ^ 2 + n 0 := by
  simp [radicandSum]

@[simp]
theorem radicandSum_succ (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    radicandSum x n (k + 1) = radicandSum x n k + n (k + 1) := by
  simp only [radicandSum, Finset.sum_range_succ]
  ring

/-- Shifted square-root term `√(x ^ 2 + ∑_{i ≤ k} n_i)` appearing at layer `k` of Identity 3
(`Proposition 3`). -/
noncomputable def shiftedSqrt (x : ℝ) (n : ℕ → ℝ) (k : ℕ) : ℝ :=
  √(radicandSum x n k)

theorem shiftedSqrt_def (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    shiftedSqrt x n k = √(radicandSum x n k) := by
  rfl

@[simp]
theorem shiftedSqrt_zero (x : ℝ) (n : ℕ → ℝ) :
    shiftedSqrt x n 0 = √(x ^ 2 + n 0) := by
  simp [shiftedSqrt]

/-- Additive term `a_k * √(x ^ 2 + ∑_{i ≤ k} n_i) - n_k` at layer `k` of Identity 3
(`Proposition 3`). -/
noncomputable def nestedSqrtConst (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  a k * shiftedSqrt x n k - n k

theorem nestedSqrtConst_def (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    nestedSqrtConst a n x k = a k * shiftedSqrt x n k - n k := by
  rfl

@[simp]
theorem nestedSqrtConst_zero (a n : ℕ → ℝ) (x : ℝ) :
    nestedSqrtConst a n x 0 = a 0 * √(x ^ 2 + n 0) - n 0 := by
  simp [nestedSqrtConst]

/-- Multiplier `√(x ^ 2 + ∑_{i ≤ k} n_i) - a_k` at layer `k` of Identity 3
(`Proposition 3`). -/
noncomputable def nestedSqrtCoeff (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  shiftedSqrt x n k - a k

theorem nestedSqrtCoeff_def (a n : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    nestedSqrtCoeff a n x k = shiftedSqrt x n k - a k := by
  rfl

@[simp]
theorem nestedSqrtCoeff_zero (a n : ℕ → ℝ) (x : ℝ) :
    nestedSqrtCoeff a n x 0 = √(x ^ 2 + n 0) - a 0 := by
  simp [nestedSqrtCoeff]

/-- Depth-`N` nested square-root radical for Identity 3 with terminal value
`t : ℝ`. -/
noncomputable def nestedSqrtIter (a n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  Real.nestedSqrt (nestedSqrtConst a n x) (nestedSqrtCoeff a n x) N t

theorem nestedSqrtIter_def (a n : ℕ → ℝ) (x : ℝ) (N : ℕ) (t : ℝ) :
    nestedSqrtIter a n x N t =
      Real.nestedSqrt (nestedSqrtConst a n x) (nestedSqrtCoeff a n x) N t := by
  rfl

@[simp]
theorem nestedSqrtIter_zero (a n : ℕ → ℝ) (x t : ℝ) :
    nestedSqrtIter a n x 0 t = t := by
  simp [nestedSqrtIter]

/-! ### Concrete nested radical sequences from Section 1 and Corollaries 4–7 -/

/-- Ramanujan's classical nested radical approximants from Equation (1.1):
`√(1 + 2 √(1 + 3 √(1 + 4 √(1 + ⋯))))`, terminated with `0` at depth `N`. -/
noncomputable def ramanujan1911Seq (N : ℕ) : ℝ :=
  Real.nestedSqrt (fun _ ↦ 1) (fun k ↦ ((k + 2 : ℕ) : ℝ)) N 0

theorem ramanujan1911Seq_def (N : ℕ) :
    ramanujan1911Seq N = Real.nestedSqrt (fun _ ↦ 1) (fun k ↦ ((k + 2 : ℕ) : ℝ)) N 0 := by
  rfl

/-- Approximant sequence for Equation (1.3) and Corollary 4 (lines 60–62, 145–148):
`√(1² + (5 + 1² - 4) √(3² + (5 + 2² - 8) √(⋯ √((2n - 1)² + (5 + n² - 4n) √(⋯)))))`,
where layer `k : ℕ` corresponds to `n = k + 1`. -/
noncomputable def oddQuadraticSeq (N : ℕ) : ℝ :=
  Real.nestedSqrt
    (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2)
    (fun k ↦ 5 + ((k + 1 : ℕ) : ℝ) ^ 2 - 4 * ((k + 1 : ℕ) : ℝ))
    N 0

theorem oddQuadraticSeq_def (N : ℕ) :
    oddQuadraticSeq N =
      Real.nestedSqrt
        (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2)
        (fun k ↦ 5 + ((k + 1 : ℕ) : ℝ) ^ 2 - 4 * ((k + 1 : ℕ) : ℝ))
        N 0 := by
  rfl

/-- Approximant sequence for Equation (1.4) in the Introduction (lines 64–66):
`√(2² + (3 + 1² - 3) √(4² + (3 + 2² - 6) √(6² + (3 + 3² - 9) √(8² + ⋯))))`,
where layer `k : ℕ` corresponds to `n = k + 1`. -/
noncomputable def evenQuadraticIntroSeq (N : ℕ) : ℝ :=
  Real.nestedSqrt
    (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2)
    (fun k ↦ 3 + ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * ((k + 1 : ℕ) : ℝ))
    N 0

theorem evenQuadraticIntroSeq_def (N : ℕ) :
    evenQuadraticIntroSeq N =
      Real.nestedSqrt
        (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2)
        (fun k ↦ 3 + ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * ((k + 1 : ℕ) : ℝ))
        N 0 := by
  rfl

/-- Approximant sequence for Corollary 5 (lines 151–155):
`√(2² + 1² √(4² + (2² - 3) √(⋯ √((2n)² + (n² - 3(n - 1)) √(⋯)))))`,
where layer `k : ℕ` corresponds to `n = k + 1`. -/
noncomputable def evenQuadraticSeq (N : ℕ) : ℝ :=
  Real.nestedSqrt
    (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2)
    (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * (((k + 1 : ℕ) : ℝ) - 1))
    N 0

theorem evenQuadraticSeq_def (N : ℕ) :
    evenQuadraticSeq N =
      Real.nestedSqrt
        (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2)
        (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * (((k + 1 : ℕ) : ℝ) - 1))
        N 0 := by
  rfl

/-- Approximant sequence for Equation (1.5) and Corollary 6 (lines 67–69, 157–161):
`\sqrt[3/2]{8 + 3 + 1 \sqrt[3/2]{8 + 6 + 2 \sqrt[3/2]{⋯ \sqrt[3/2]{8 + 3n + n \sqrt[3/2]{⋯}}}}}`,
where layer `k : ℕ` corresponds to `n = k + 1` and `\sqrt[3/2]{u} = u ^ (2 / 3)`. -/
noncomputable def degreeThreeSeq (N : ℕ) : ℝ :=
  Real.nestedRadical (2 / 3 : ℝ)
    (fun k ↦ 8 + 3 * ((k + 1 : ℕ) : ℝ))
    (fun k ↦ ((k + 1 : ℕ) : ℝ))
    N 0

theorem degreeThreeSeq_def (N : ℕ) :
    degreeThreeSeq N =
      Real.nestedRadical (2 / 3 : ℝ)
        (fun k ↦ 8 + 3 * ((k + 1 : ℕ) : ℝ))
        (fun k ↦ ((k + 1 : ℕ) : ℝ))
        N 0 := by
  rfl

/-- Approximant sequence for Equation (1.6) and Corollary 7 (lines 70–72, 163–167):
`√(√2 - 1 + (√2 - 1) √(√3 - 1 + (√3 - 1) √(√4 - 1 + (√4 - 1) √(⋯))))`,
where layer `k : ℕ` has constant and multiplier `√(k + 2) - 1`. -/
noncomputable def irrationalShiftSeq (N : ℕ) : ℝ :=
  Real.nestedSqrt
    (fun k ↦ √((k + 2 : ℕ) : ℝ) - 1)
    (fun k ↦ √((k + 2 : ℕ) : ℝ) - 1)
    N 0

theorem irrationalShiftSeq_def (N : ℕ) :
    irrationalShiftSeq N =
      Real.nestedSqrt
        (fun k ↦ √((k + 2 : ℕ) : ℝ) - 1)
        (fun k ↦ √((k + 2 : ℕ) : ℝ) - 1)
        N 0 := by
  rfl

end Papers.arxiv_2602_07122
