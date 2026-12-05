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

public import Papers.arxiv_2602_07122.Defs

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 of `arXiv:2602.07122`: Three General Nested-Radical Identities

This module formalizes all algebraic relations, functional equations, exact finite-depth formal
iterations, and analytic infinite-limit theorems for Section 2 (*Three Identities*) of
`arXiv:2602.07122`:

1. **Identity 1 (`\label{identity1}`, Proposition 1)**:
   - Ramanujan's algebraic relation `x ^ 2 = n ^ 2 + a * n + a * x + (x - n - a) * (x + n)`
     (Eq. (1.2)), its sequence form (Eq. (2.1)), and the functional
     recurrence `F(x) ^ 2 = n_i ^ 2 + a_i * n_i + a_i * x + (x - n_i - a_i) * F(x + n_i)` for
     `F(x) = x`.
   - Exact finite-depth formal iteration `ramanujanIter a n x N (partialSum x n N) = x` for every
     `x` with `partialSum x n k ≥ 0`, together with the two-step display formula showing that the
     second terminal argument is `x + n₀ + n₁` (clarifying the display typo `F(x + n₂)` at line 86).
   - Analytic convergence `ramanujanIter a n x N (t N) → x` as `N → ∞` under nonnegativity of the
     coefficients, positivity of the trajectory, and asymptotic tail insensitivity.
2. **Identity 2 (`\label{identity2}`, Proposition 2)**:
   - Cubic relation `x ^ 3 = 2 * n ^ 3 + 3 * n ^ 2 * x + (x - 2 * n) * (x + n) ^ 2` (Eq. (2.3))
     and functional recurrence for `G(x) = x ^ 2`.
   - Exact finite-depth formal iteration `degreeThreeIter n x N ((partialSum x n N) ^ 2) = x ^ 2`
     for every `x` with `partialSum x n k ≥ 0`.
   - Analytic convergence `degreeThreeIter n x N (t N) → x ^ 2` as `N → ∞`.
3. **Identity 3 (`\label{identity3}`, Proposition 3)**:
   - Irrational-shift relation `x ^ 2 = a * √(x ^ 2 + n) - n + (√(x ^ 2 + n) - a) * √(x ^ 2 + n)`
     (Eq. (2.5)) and functional recurrence for `H(x) = x`.
   - Exact finite-depth formal iteration `nestedSqrtIter a n x N (nestedSqrtTrajectory x n N) = x`
     whenever `x ≥ 0` and `radicandSum x n k ≥ 0`.
   - Analytic convergence `nestedSqrtIter a n x N (t N) → x` as `N → ∞`.

Companion sharpness and sign-boundary counterexamples are proved in
`Papers/arxiv_2602_07122/Counterexamples.lean` and documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2602_07122.ramanujan_relation`,
  `Papers.arxiv_2602_07122.ramanujan_seq_relation`,
  `Papers.arxiv_2602_07122.ramanujan_functional_relation`: Eqs. (1.2), (2.1), and line 81.
* `Papers.arxiv_2602_07122.proposition_one_step_two`,
  `Papers.arxiv_2602_07122.proposition_one_exact`,
  `Papers.arxiv_2602_07122.proposition_one_tendsto`,
  `Papers.arxiv_2602_07122.proposition_one_tendsto_zero`: Proposition 1.
* `Papers.arxiv_2602_07122.degree_three_relation`,
  `Papers.arxiv_2602_07122.degree_three_functional_relation`: Eq. (2.3) and line 109.
* `Papers.arxiv_2602_07122.proposition_two_exact`,
  `Papers.arxiv_2602_07122.proposition_two_tendsto`,
  `Papers.arxiv_2602_07122.proposition_two_tendsto_zero`: Proposition 2.
* `Papers.arxiv_2602_07122.nested_sqrt_relation`,
  `Papers.arxiv_2602_07122.nested_sqrt_functional_relation`: Eq. (2.5) and line 131.
* `Papers.arxiv_2602_07122.nestedSqrtTrajectory`,
  `Papers.arxiv_2602_07122.proposition_three_exact`,
  `Papers.arxiv_2602_07122.proposition_three_tendsto`,
  `Papers.arxiv_2602_07122.proposition_three_tendsto_zero`: Proposition 3.

## Source correspondence

* `main.tex` (`arXiv:2602.07122`):
  - Eq. (1.2) (`\label{ramanujanrelation}`, line 55): `ramanujan_relation`.
  - Eq. (2.1) and line 81 (lines 77–83): `ramanujan_seq_relation`, `ramanujan_functional_relation`.
  - Proposition 1 (`\label{identity1}`, lines 84–99): `proposition_one_step_two`,
    `proposition_one_exact`, `proposition_one_tendsto`, `proposition_one_tendsto_zero`.
  - Eq. (2.3) (`\label{relation1}`, line 103) and line 109: `degree_three_relation`,
    `degree_three_functional_relation`.
  - Proposition 2 (`\label{identity2}`, lines 107–121): `proposition_two_exact`,
    `proposition_two_tendsto`, `proposition_two_tendsto_zero`.
  - Eq. (2.5) (`\label{relation2}`, line 126) and line 131: `nested_sqrt_relation`,
    `nested_sqrt_functional_relation`.
  - Proposition 3 (`\label{identity3}`, lines 129–142): `proposition_three_exact`,
    `proposition_three_tendsto`, `proposition_three_tendsto_zero`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2602_07122/Counterexamples.lean` for
formalization notes on sign/domain conditions, display line 86 (`F(x + n₁ + n₂)` vs. `F(x + n₂)`),
and asymptotic tail-insensitivity hypotheses for Propositions 1–3.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2602_07122

/-! ### Identity 1: Ramanujan's quadratic relation and Proposition 1 -/

/-- Ramanujan's algebraic identity (Equation (1.2)):
`x ^ 2 = n ^ 2 + a * n + a * x + (x - n - a) * (x + n)` in any commutative ring. -/
theorem ramanujan_relation {R : Type*} [CommRing R] (x n a : R) :
    x ^ 2 = n ^ 2 + a * n + a * x + (x - n - a) * (x + n) := by
  ring

/-- Sequence form of Ramanujan's relation (Equation (2.1), line 77): for any sequences `a, n` in a
commutative ring, `x ^ 2 = n i ^ 2 + a i * n i + a i * x + (x - n i - a i) * (x + n i)`. -/
theorem ramanujan_seq_relation {R : Type*} [CommRing R] (a n : ℕ → R) (x : R) (i : ℕ) :
    x ^ 2 = n i ^ 2 + a i * n i + a i * x + (x - n i - a i) * (x + n i) := by
  ring

/-- Functional form of Equation (2.1) (lines 80–82): with `F(x) = x`,
`F(x) ^ 2 = n i ^ 2 + a i * n i + a i * x + (x - n i - a i) * F(x + n i)`. -/
theorem ramanujan_functional_relation {R : Type*} [CommRing R] (a n : ℕ → R) (x : R) (i : ℕ) :
    let F : R → R := fun y ↦ y
    F x ^ 2 = n i ^ 2 + a i * n i + a i * x + (x - n i - a i) * F (x + n i) := by
  dsimp only
  ring

/-- Step-by-step square-root recurrence along the cumulative trajectory `partialSum x n`: whenever
`partialSum x n k ≥ 0`, `partialSum x n k` equals
`√(ramanujanConst a n x k + ramanujanCoeff a n x k * partialSum x n (k + 1))`. -/
theorem partialSum_eq_sqrt_ramanujanStep (a n : ℕ → ℝ) (x : ℝ) {k : ℕ}
    (hk : 0 ≤ partialSum x n k) :
    partialSum x n k =
      √(ramanujanConst a n x k + ramanujanCoeff a n x k * partialSum x n (k + 1)) := by
  have hsq :
      ramanujanConst a n x k + ramanujanCoeff a n x k * partialSum x n (k + 1) =
        (partialSum x n k) ^ 2 := by
    rw [ramanujanConst_def, ramanujanCoeff_def, partialSum_succ]
    ring
  rw [hsq, Real.sqrt_sq hk]

/-- Explicit two-layer formal unfolding of Identity 1 (lines 85–86 with cumulative shift
`x + n 0 + n 1`): if `0 ≤ x` and `0 ≤ x + n 0`, expanding two steps recovers `x`. -/
theorem proposition_one_step_two (a n : ℕ → ℝ) {x : ℝ}
    (hx : 0 ≤ x) (hx1 : 0 ≤ x + n 0) :
    √(n 0 ^ 2 + a 0 * n 0 + a 0 * x +
      (x - n 0 - a 0) *
        √(n 1 ^ 2 + a 1 * n 1 + a 1 * (x + n 0) +
          (x + n 0 - n 1 - a 1) * (x + n 0 + n 1))) = x := by
  have hinner :
      n 1 ^ 2 + a 1 * n 1 + a 1 * (x + n 0) + (x + n 0 - n 1 - a 1) * (x + n 0 + n 1) =
        (x + n 0) ^ 2 := by
    ring
  have houter :
      n 0 ^ 2 + a 0 * n 0 + a 0 * x + (x - n 0 - a 0) * (x + n 0) = x ^ 2 := by
    ring
  rw [hinner, Real.sqrt_sq hx1, houter, Real.sqrt_sq hx]

/-- **Proposition 1 (exact formal iteration)**: for any real sequences `a, n`,
depth `N : ℕ`, and `x : ℝ` whose partial-sum trajectory satisfies `0 ≤ partialSum x n k` for all
`k < N`, the depth-`N` nested radical evaluated at `F(partialSum x n N) = partialSum x n N` equals
`x`. -/
theorem proposition_one_exact (a n : ℕ → ℝ) (x : ℝ) (N : ℕ)
    (hpos : ∀ k < N, 0 ≤ partialSum x n k) :
    ramanujanIter a n x N (partialSum x n N) = x := by
  rw [ramanujanIter_def]
  have heq := Real.nestedSqrt_eq_of_fixedPoint
    (a := ramanujanConst a n x) (b := ramanujanCoeff a n x) (x := partialSum x n) (N := N)
    fun k hk ↦ partialSum_eq_sqrt_ramanujanStep a n x (hpos k hk)
  simpa using heq

/-- **Proposition 1 (analytic convergence with general tail)**: if the layer
constants `ramanujanConst a n x k` and multipliers `ramanujanCoeff a n x k` are nonnegative, the
cumulative trajectory `partialSum x n k` is strictly positive, and the normalized inner ratio
`(√(ramanujanConst a n x N) / partialSum x n N) ^ ((1 / 2) ^ N)` tends to `1`, then
`ramanujanIter a n x N (t N) → x` for every tail sequence `0 ≤ t N ≤ partialSum x n N` eventually.
-/
theorem proposition_one_tendsto (a n : ℕ → ℝ) {x : ℝ} {t : ℕ → ℝ}
    (hconst : ∀ k, 0 ≤ ramanujanConst a n x k)
    (hcoeff : ∀ k, 0 ≤ ramanujanCoeff a n x k)
    (hpos : ∀ k, 0 < partialSum x n k)
    (hlim : Tendsto
      (fun N ↦ (√(ramanujanConst a n x N) / partialSum x n N) ^ ((1 / 2 : ℝ) ^ N))
      atTop (𝓝 1))
    (ht : ∀ᶠ N in atTop, 0 ≤ t N ∧ t N ≤ partialSum x n N) :
    Tendsto (fun N ↦ ramanujanIter a n x N (t N)) atTop (𝓝 x) := by
  have h := Real.tendsto_nestedSqrt_of_fixedPoint hconst hcoeff hpos
    (fun k ↦ partialSum_eq_sqrt_ramanujanStep a n x (hpos k).le) hlim ht
  simpa [ramanujanIter_def] using h

/-- **Proposition 1 (zero-terminated analytic convergence)**: under
nonnegativity of `ramanujanConst` and `ramanujanCoeff`, positivity of `partialSum x n`, and the
asymptotic condition `(√(ramanujanConst a n x N) / partialSum x n N) ^ ((1 / 2) ^ N) → 1`, the
zero-terminated nested radicals `ramanujanIter a n x N 0` converge to `x`. -/
theorem proposition_one_tendsto_zero (a n : ℕ → ℝ) {x : ℝ}
    (hconst : ∀ k, 0 ≤ ramanujanConst a n x k)
    (hcoeff : ∀ k, 0 ≤ ramanujanCoeff a n x k)
    (hpos : ∀ k, 0 < partialSum x n k)
    (hlim : Tendsto
      (fun N ↦ (√(ramanujanConst a n x N) / partialSum x n N) ^ ((1 / 2 : ℝ) ^ N))
      atTop (𝓝 1)) :
    Tendsto (fun N ↦ ramanujanIter a n x N 0) atTop (𝓝 x) :=
  proposition_one_tendsto a n hconst hcoeff hpos hlim
    (Eventually.of_forall fun N ↦ ⟨le_rfl, (hpos N).le⟩)

/-! ### Identity 2: Degree-three cubic relation and Proposition 2 -/

/-- Degree-three algebraic relation (Equation (2.3)):
`x ^ 3 = 2 * n ^ 3 + 3 * n ^ 2 * x + (x - 2 * n) * (x + n) ^ 2` in any commutative ring. -/
theorem degree_three_relation {R : Type*} [CommRing R] (x n : R) :
    x ^ 3 = 2 * n ^ 3 + 3 * n ^ 2 * x + (x - 2 * n) * (x + n) ^ 2 := by
  ring

/-- Functional form of Equation (2.3) (lines 105–109): with `G(x) = x ^ 2` and `x ≥ 0`,
`G(x) = cubeRootSq (2 * n ^ 3 + 3 * n ^ 2 * x + (x - 2 * n) * G(x + n))`. -/
theorem degree_three_functional_relation {x : ℝ} (hx : 0 ≤ x) (n : ℝ) :
    let G : ℝ → ℝ := fun y ↦ y ^ 2
    G x = cubeRootSq (2 * n ^ 3 + 3 * n ^ 2 * x + (x - 2 * n) * G (x + n)) := by
  dsimp only
  rw [cubeRootSq_def, ← degree_three_relation x n, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul hx]
  norm_num

/-- Step-by-step `(2 / 3)`-power recurrence along `fun k ↦ (partialSum x n k) ^ 2`: whenever
`partialSum x n k ≥ 0`, `(partialSum x n k) ^ 2` equals
`(degreeThreeConst n x k + degreeThreeCoeff n x k * (partialSum x n (k + 1)) ^ 2) ^ (2 / 3)`. -/
theorem sq_partialSum_eq_rpow_degreeThreeStep (n : ℕ → ℝ) (x : ℝ) {k : ℕ}
    (hk : 0 ≤ partialSum x n k) :
    (partialSum x n k) ^ 2 =
      (degreeThreeConst n x k +
        degreeThreeCoeff n x k * (partialSum x n (k + 1)) ^ 2) ^ (2 / 3 : ℝ) := by
  have hcube :
      degreeThreeConst n x k + degreeThreeCoeff n x k * (partialSum x n (k + 1)) ^ 2 =
        (partialSum x n k) ^ 3 := by
    rw [degreeThreeConst_def, degreeThreeCoeff_def, partialSum_succ]
    ring
  rw [hcube, ← Real.rpow_natCast (partialSum x n k) 3, ← Real.rpow_mul hk]
  norm_num

/-- **Proposition 2 (exact formal iteration)**: for any sequence `n : ℕ → ℝ`,
depth `N : ℕ`, and `x : ℝ` with `0 ≤ partialSum x n k` for all `k < N`, the depth-`N` `(3 / 2)`-th
root iteration evaluated at `G(partialSum x n N) = (partialSum x n N) ^ 2` equals `x ^ 2`. -/
theorem proposition_two_exact (n : ℕ → ℝ) (x : ℝ) (N : ℕ)
    (hpos : ∀ k < N, 0 ≤ partialSum x n k) :
    degreeThreeIter n x N ((partialSum x n N) ^ 2) = x ^ 2 := by
  rw [degreeThreeIter_def]
  have heq := Real.nestedRadical_eq_of_fixedPoint (α := (2 / 3 : ℝ))
    (a := degreeThreeConst n x) (b := degreeThreeCoeff n x)
    (x := fun k ↦ (partialSum x n k) ^ 2) (N := N)
    fun k hk ↦ sq_partialSum_eq_rpow_degreeThreeStep n x (hpos k hk)
  simpa using heq

/-- **Proposition 2 (analytic convergence with general tail)**: if
`degreeThreeConst n x k ≥ 0`, `degreeThreeCoeff n x k ≥ 0`, `partialSum x n k > 0`, and
`((degreeThreeConst n x N) ^ (2 / 3) / (partialSum x n N) ^ 2) ^ ((2 / 3) ^ N) → 1`, then
`degreeThreeIter n x N (t N) → x ^ 2` for every tail sequence
`0 ≤ t N ≤ (partialSum x n N) ^ 2` eventually. -/
theorem proposition_two_tendsto (n : ℕ → ℝ) {x : ℝ} {t : ℕ → ℝ}
    (hconst : ∀ k, 0 ≤ degreeThreeConst n x k)
    (hcoeff : ∀ k, 0 ≤ degreeThreeCoeff n x k)
    (hpos : ∀ k, 0 < partialSum x n k)
    (hlim : Tendsto
      (fun N ↦
        ((degreeThreeConst n x N) ^ (2 / 3 : ℝ) / (partialSum x n N) ^ 2) ^
          ((2 / 3 : ℝ) ^ N))
      atTop (𝓝 1))
    (ht : ∀ᶠ N in atTop, 0 ≤ t N ∧ t N ≤ (partialSum x n N) ^ 2) :
    Tendsto (fun N ↦ degreeThreeIter n x N (t N)) atTop (𝓝 (x ^ 2)) := by
  have hsq_pos : ∀ k, 0 < (partialSum x n k) ^ 2 := fun k ↦ sq_pos_of_pos (hpos k)
  have h := Real.tendsto_nestedRadical_of_fixedPoint (by norm_num : (0 : ℝ) < 2 / 3)
    hconst hcoeff hsq_pos
    (fun k ↦ sq_partialSum_eq_rpow_degreeThreeStep n x (hpos k).le) hlim ht
  simpa [degreeThreeIter_def] using h

/-- **Proposition 2 (zero-terminated analytic convergence)**: under
nonnegativity of `degreeThreeConst` and `degreeThreeCoeff`, positivity of `partialSum x n`, and
`((degreeThreeConst n x N) ^ (2 / 3) / (partialSum x n N) ^ 2) ^ ((2 / 3) ^ N) → 1`, the
zero-terminated iterates `degreeThreeIter n x N 0` converge to `x ^ 2`. -/
theorem proposition_two_tendsto_zero (n : ℕ → ℝ) {x : ℝ}
    (hconst : ∀ k, 0 ≤ degreeThreeConst n x k)
    (hcoeff : ∀ k, 0 ≤ degreeThreeCoeff n x k)
    (hpos : ∀ k, 0 < partialSum x n k)
    (hlim : Tendsto
      (fun N ↦
        ((degreeThreeConst n x N) ^ (2 / 3 : ℝ) / (partialSum x n N) ^ 2) ^
          ((2 / 3 : ℝ) ^ N))
      atTop (𝓝 1)) :
    Tendsto (fun N ↦ degreeThreeIter n x N 0) atTop (𝓝 (x ^ 2)) :=
  proposition_two_tendsto n hconst hcoeff hpos hlim
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, sq_nonneg _⟩)

/-! ### Identity 3: Shifted-radicand square-root relation and Proposition 3 -/

/-- Irrational-shift square-root identity (Equation (2.5)): whenever
`0 ≤ x ^ 2 + n`, `x ^ 2 = a * √(x ^ 2 + n) - n + (√(x ^ 2 + n) - a) * √(x ^ 2 + n)`. -/
theorem nested_sqrt_relation {x n : ℝ} (a : ℝ) (hxn : 0 ≤ x ^ 2 + n) :
    x ^ 2 = a * √(x ^ 2 + n) - n + (√(x ^ 2 + n) - a) * √(x ^ 2 + n) := by
  have hmul : (√(x ^ 2 + n) - a) * √(x ^ 2 + n) = √(x ^ 2 + n) * √(x ^ 2 + n) - a * √(x ^ 2 + n) :=
    sub_mul _ _ _
  rw [hmul, Real.mul_self_sqrt hxn]
  ring

/-- Functional form of Equation (2.5) (lines 128–131): with `H(x) = x`, `0 ≤ x`, and
`0 ≤ x ^ 2 + n`, `H(x) = √(a * √(x ^ 2 + n) - n + (√(x ^ 2 + n) - a) * H(√(x ^ 2 + n)))`. -/
theorem nested_sqrt_functional_relation {x n : ℝ} (a : ℝ) (hx : 0 ≤ x) (hxn : 0 ≤ x ^ 2 + n) :
    let H : ℝ → ℝ := fun y ↦ y
    H x = √(a * √(x ^ 2 + n) - n + (√(x ^ 2 + n) - a) * H √(x ^ 2 + n)) := by
  dsimp only
  rw [← nested_sqrt_relation a hxn, Real.sqrt_sq hx]

/-- Trajectory sequence for Proposition 3 (`0`-indexed): `y 0 = x` and
`y (k + 1) = √(x ^ 2 + ∑_{i ≤ k} n i) = shiftedSqrt x n k`. -/
noncomputable def nestedSqrtTrajectory (x : ℝ) (n : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => shiftedSqrt x n k

theorem nestedSqrtTrajectory_def (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    nestedSqrtTrajectory x n k =
      match k with
      | 0 => x
      | m + 1 => shiftedSqrt x n m := by
  cases k <;> rfl

@[simp]
theorem nestedSqrtTrajectory_zero (x : ℝ) (n : ℕ → ℝ) :
    nestedSqrtTrajectory x n 0 = x := by
  rfl

@[simp]
theorem nestedSqrtTrajectory_succ (x : ℝ) (n : ℕ → ℝ) (k : ℕ) :
    nestedSqrtTrajectory x n (k + 1) = shiftedSqrt x n k := by
  rfl

/-- Step-by-step square-root recurrence along `nestedSqrtTrajectory x n` for Identity 3: if `0 ≤ x`
and `0 ≤ radicandSum x n k` for every step `k`, then `nestedSqrtTrajectory x n k` satisfies
`y k = √(nestedSqrtConst a n x k + nestedSqrtCoeff a n x k * y (k + 1))`. -/
theorem nestedSqrtTrajectory_eq_step (a n : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    {k : ℕ} (hrad : ∀ j ≤ k, 0 ≤ radicandSum x n j) :
    nestedSqrtTrajectory x n k =
      √(nestedSqrtConst a n x k +
        nestedSqrtCoeff a n x k * nestedSqrtTrajectory x n (k + 1)) := by
  cases k with
  | zero =>
    simp only [nestedSqrtTrajectory_zero, nestedSqrtTrajectory_succ, nestedSqrtConst_zero,
      nestedSqrtCoeff_zero, shiftedSqrt_zero]
    rw [← nested_sqrt_relation (a 0) (by simpa using hrad 0 le_rfl), Real.sqrt_sq hx]
  | succ k =>
    simp only [nestedSqrtTrajectory_succ, nestedSqrtConst_def, nestedSqrtCoeff_def, shiftedSqrt_def]
    have hk1 : 0 ≤ radicandSum x n (k + 1) := hrad (k + 1) le_rfl
    have hstep :
        a (k + 1) * √(radicandSum x n (k + 1)) - n (k + 1) +
          (√(radicandSum x n (k + 1)) - a (k + 1)) * √(radicandSum x n (k + 1)) =
        radicandSum x n k := by
      have hmul :
          (√(radicandSum x n (k + 1)) - a (k + 1)) * √(radicandSum x n (k + 1)) =
            √(radicandSum x n (k + 1)) * √(radicandSum x n (k + 1)) -
              a (k + 1) * √(radicandSum x n (k + 1)) :=
        sub_mul _ _ _
      rw [hmul, Real.mul_self_sqrt hk1, radicandSum_succ]
      ring
    rw [hstep]

/-- **Proposition 3 (exact formal iteration)**: for any sequences `a, n`,
depth `N`, and `x ≥ 0` with `0 ≤ radicandSum x n k` for all `k < N`, evaluating the depth-`N`
nested radical at `nestedSqrtTrajectory x n N` (which equals `H(√(x ^ 2 + ∑_{i < N} n i))` for
`N ≥ 1`) recovers `x`. -/
theorem proposition_three_exact (a n : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) (N : ℕ)
    (hrad : ∀ k < N, 0 ≤ radicandSum x n k) :
    nestedSqrtIter a n x N (nestedSqrtTrajectory x n N) = x := by
  rw [nestedSqrtIter_def]
  have heq := Real.nestedSqrt_eq_of_fixedPoint
    (a := nestedSqrtConst a n x) (b := nestedSqrtCoeff a n x)
    (x := nestedSqrtTrajectory x n) (N := N)
    fun k hk ↦ nestedSqrtTrajectory_eq_step a n hx fun j hj ↦ hrad j (lt_of_le_of_lt hj hk)
  simpa using heq

/-- **Proposition 3 (analytic convergence with general tail)**: if `x > 0`,
`radicandSum x n k > 0`, `nestedSqrtConst a n x k ≥ 0`, `nestedSqrtCoeff a n x k ≥ 0`, and
`(√(nestedSqrtConst a n x N) / nestedSqrtTrajectory x n N) ^ ((1 / 2) ^ N) → 1`, then
`nestedSqrtIter a n x N (t N) → x` for every tail sequence
`0 ≤ t N ≤ nestedSqrtTrajectory x n N` eventually. -/
theorem proposition_three_tendsto (a n : ℕ → ℝ) {x : ℝ} {t : ℕ → ℝ}
    (hx : 0 < x)
    (hrad : ∀ k, 0 < radicandSum x n k)
    (hconst : ∀ k, 0 ≤ nestedSqrtConst a n x k)
    (hcoeff : ∀ k, 0 ≤ nestedSqrtCoeff a n x k)
    (hlim : Tendsto
      (fun N ↦
        (√(nestedSqrtConst a n x N) / nestedSqrtTrajectory x n N) ^ ((1 / 2 : ℝ) ^ N))
      atTop (𝓝 1))
    (ht : ∀ᶠ N in atTop, 0 ≤ t N ∧ t N ≤ nestedSqrtTrajectory x n N) :
    Tendsto (fun N ↦ nestedSqrtIter a n x N (t N)) atTop (𝓝 x) := by
  have hy_pos : ∀ k, 0 < nestedSqrtTrajectory x n k := by
    intro k
    cases k with
    | zero => exact hx
    | succ k =>
      rw [nestedSqrtTrajectory_succ, shiftedSqrt_def]
      exact Real.sqrt_pos.mpr (hrad k)
  have h := Real.tendsto_nestedSqrt_of_fixedPoint hconst hcoeff hy_pos
    (fun k ↦ nestedSqrtTrajectory_eq_step a n hx.le fun j _ ↦ (hrad j).le) hlim ht
  simpa [nestedSqrtIter_def] using h

/-- **Proposition 3 (zero-terminated analytic convergence)**: under `x > 0`,
`radicandSum x n k > 0`, nonnegativity of `nestedSqrtConst` and `nestedSqrtCoeff`, and
`(√(nestedSqrtConst a n x N) / nestedSqrtTrajectory x n N) ^ ((1 / 2) ^ N) → 1`, the
zero-terminated nested radicals `nestedSqrtIter a n x N 0` converge to `x`. -/
theorem proposition_three_tendsto_zero (a n : ℕ → ℝ) {x : ℝ}
    (hx : 0 < x)
    (hrad : ∀ k, 0 < radicandSum x n k)
    (hconst : ∀ k, 0 ≤ nestedSqrtConst a n x k)
    (hcoeff : ∀ k, 0 ≤ nestedSqrtCoeff a n x k)
    (hlim : Tendsto
      (fun N ↦
        (√(nestedSqrtConst a n x N) / nestedSqrtTrajectory x n N) ^ ((1 / 2 : ℝ) ^ N))
      atTop (𝓝 1)) :
    Tendsto (fun N ↦ nestedSqrtIter a n x N 0) atTop (𝓝 x) :=
  proposition_three_tendsto a n hx hrad hconst hcoeff hlim
    (Eventually.of_forall fun N ↦ ⟨le_rfl, by
      cases N with
      | zero => exact hx.le
      | succ N =>
        rw [nestedSqrtTrajectory_succ, shiftedSqrt_def]
        exact Real.sqrt_nonneg _⟩)

end Papers.arxiv_2602_07122
