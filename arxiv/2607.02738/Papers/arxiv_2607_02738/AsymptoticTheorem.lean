module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2607_02738.CarmichaelProducts
public import Papers.arxiv_2607_02738.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_02738.IntervalInterpolation

/-!
# Theorems 3, 4, and 1: Asymptotic Lower Bounds for $C_\nu(X, a)$, $C(X, a)$, and $C(X)$

This module completes the formalization of Section 8 (Theorem 3 at lines 573--599, and Theorem 4
`\label{ThmX0}`) and Section 1 of Thomas Wright, *"$(a,a)$-Carmichael
numbers and greatest common divisors of $p-a$"* (`arXiv:2607.02738v2`), under standard Lean axioms.

1. **Integer-parameter theorem (Theorem 3, Section 8, lines 573--599)**:
   `eventually_fixedGcdCarmichaelCount_targetThresholdX_ge` and
   `theorem_3_fixedGcdCarmichaelCount_targetThresholdX` combine the degenerate `a = 0` bound from
   `Defs` with `IntervalInterpolation` at the left endpoint `X₀ = targetThresholdX A z`.
2. **Real-parameter and continuous-threshold theorem (Theorem 4)**:
   `eventually_fixedGcdCarmichaelCount_ge_of_nonzero` interpolates across `[X(y), X(y + 1)]` via
   `eventually_exists_targetThresholdX_mem_Icc`, `exists_targetThresholdXReal_eq_of_le`
   inverts `targetThresholdXReal A` via the intermediate value theorem, and
   `theorem_4_fixedGcdCarmichaelCount_nonint` and `theorem_4_fixedGcdCarmichaelCount` prove the
   bound for non-integer real `z` and arbitrary sufficiently large real `X₀`.
3. **Conjectures 1 & 2 and Theorem 1**:
   `HeathBrownConjectureOne` states paper Conjecture 1 (`p ≪ l (log l)^A` for all `A ≥ 2`),
   implying `Nat.HeathBrownLeastPrimeAPConjectureStrong` and Conjecture 2
   (`Nat.HeathBrownLeastPrimeAPConjecture` from
   `PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture`).
   `main_theorem_fixedGcdCarmichaelCount` (together with variants for the strong and Big-O
   Heath-Brown conjectures) establishes Theorem 1 for `fixedGcdCarmichaelCount`, and
   `carmichaelCount_lower_bound` and `classicalCarmichaelCount_lower_bound` deduce the
   corollaries for `C(X, a)` and `C(X)`.
4. **Standing-hypothesis non-vacuity**: explicit witness theorems jointly inhabiting
   `1 ≤ ν ∧ IsCoprime a (ν : ℤ) ∧ OppositeParity a ν` and certifying positive Carmichael counts on
   `(1, 2)`, `(-1, 4)`, `(-3, 2)`, `(2, 3)`, and `(0, 1)`.

## Main declarations

- `Papers.arxiv_2607_02738.eventually_fixedGcdCarmichaelCount_targetThresholdX_ge`,
  `Papers.arxiv_2607_02738.theorem_3_fixedGcdCarmichaelCount_targetThresholdX`: Theorem 3.
- `Papers.arxiv_2607_02738.eventually_fixedGcdCarmichaelCount_ge_of_nonzero`,
  `Papers.arxiv_2607_02738.exists_targetThresholdXReal_eq_of_le`,
  `Papers.arxiv_2607_02738.theorem_4_fixedGcdCarmichaelCount_nonint`,
  `Papers.arxiv_2607_02738.theorem_4_fixedGcdCarmichaelCount`: Theorem 4.
- `Papers.arxiv_2607_02738.HeathBrownConjectureOne`,
  `Papers.arxiv_2607_02738.leastPrimeAPConjectureStrong_of_conjectureOne`: Conjecture 1 and its
  implication for canonical `PaperLib` Heath-Brown conjectures.
- `Papers.arxiv_2607_02738.main_theorem_fixedGcdCarmichaelCount`,
  `Papers.arxiv_2607_02738.main_theorem_fixedGcdCarmichaelCount_of_leastPrimeAPStrong`,
  `Papers.arxiv_2607_02738.main_theorem_fixedGcdCarmichaelCount_of_conjectureOne`,
  `Papers.arxiv_2607_02738.carmichaelCount_lower_bound`,
  `Papers.arxiv_2607_02738.classicalCarmichaelCount_lower_bound`: Theorem 1 and corollaries.
- `Papers.arxiv_2607_02738.standing_hypotheses_nonvacuous_{one_two,neg_one_four,neg_three_two,
  two_three,zero_one}`: standing-hypothesis non-vacuity witnesses across all shift regimes.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 8 Theorem 3 (lines 573--599):
  `theorem_3_fixedGcdCarmichaelCount_targetThresholdX`.
- Section 8 Theorem 4 (`\label{ThmX0}`, lines 602--625):
  `theorem_4_fixedGcdCarmichaelCount_nonint`, `theorem_4_fixedGcdCarmichaelCount`.
- Section 1 Conjectures 1 & 2 (lines 155--161) and Theorem 1 (`\label{MainTheorem}`,
  lines 175--178): `HeathBrownConjectureOne`, `main_theorem_fixedGcdCarmichaelCount`,
  `carmichaelCount_lower_bound`, `classicalCarmichaelCount_lower_bound`.

## Formalization notes

- Theorem 4 (`\label{ThmX0}`, line 608) relies on the false bound
  `X(y + 1) - X(y) ≤ y^(y^2) * X(y)` (`targetThresholdX_diff_gt_of_three_le`); this module derives
  `theorem_4_fixedGcdCarmichaelCount` and `theorem_4_fixedGcdCarmichaelCount_nonint` from the
  interval interpolation `eventually_fixedGcdCarmichaelCount_interval_ge` in
  `IntervalInterpolation.lean` without that bound.
-/

public section

namespace Papers.arxiv_2607_02738

private lemma natCoprime_of_isCoprime {a : ℤ} {ν : ℕ} (haν : IsCoprime a (ν : ℤ)) :
    Nat.Coprime a.natAbs ν := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def] at haν
  simpa [Nat.coprime_iff_gcd_eq_one] using haν

/-! ### 1. Theorem 3 (Section 8, lines 572--597): Asymptotic Lower Bound at `X(z)` -/

/-- Asymptotic lower bound on `C_ν(X(z), a)` along `z : ℕ`: under `2 ≤ A` and
`HeathBrownWeakBoundAt A l₀`, for any `ν ≥ 1` coprime to `a` with opposite parity (`OppositeParity
a ν`) and any `ε > 0`, eventually for `z : ℕ`,
`targetThresholdX A z ^ (1 - (2 + ε) * iterLogRatio (targetThresholdX A z)) ≤
fixedGcdCarmichaelCount ν (targetThresholdX A z) a`. -/
theorem eventually_fixedGcdCarmichaelCount_targetThresholdX_ge {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (haν : IsCoprime a (ν : ℤ)) (hpar : OppositeParity a ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      let X := targetThresholdX A z
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (fixedGcdCarmichaelCount ν X a : ℝ) := by
  have hA0 : 0 ≤ A := by linarith
  by_cases ha : a = 0
  · subst ha
    have h0 := (tendsto_targetThresholdX_atTop hA0).eventually
      (fixedGcdCarmichaelCount_zero_shift_lower_bound haν hε)
    filter_upwards [h0] with z hz
    exact hz
  · have hcop := natCoprime_of_isCoprime haν
    filter_upwards [eventually_fixedGcdCarmichaelCount_interval_ge hA hHB hν ha hcop hpar hε,
      Filter.eventually_ge_atTop 3] with z hz hz3
    have hz3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hz1_3R : (3 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hle : targetThresholdX A z ≤ targetThresholdX A (z + 1) := by
      rw [targetThresholdX_eq_real, targetThresholdX_eq_real]
      exact (strictMonoOn_targetThresholdXReal hA0).monotoneOn hz3R hz1_3R
        (by push_cast; linarith)
    exact hz (targetThresholdX A z) ⟨le_rfl, hle⟩

/-- Explicit threshold lower bound at `X = targetThresholdX A z` for all `z ≥ z₀` under `2 ≤ A`,
`HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `IsCoprime a (ν : ℤ)`, `OppositeParity a ν`, and `0 < ε`.
-/
theorem theorem_3_fixedGcdCarmichaelCount_targetThresholdX {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (haν : IsCoprime a (ν : ℤ)) (hpar : OppositeParity a ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : ℕ, ∀ z : ℕ, z₀ ≤ z →
      let X := targetThresholdX A z
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (fixedGcdCarmichaelCount ν X a : ℝ) :=
  Filter.eventually_atTop.mp
    (eventually_fixedGcdCarmichaelCount_targetThresholdX_ge hA hHB hν haν hpar hε)

/-! ### 2. Theorem 4: Interpolation to Arbitrary Real Thresholds `X₀` -/

/-- Nonzero-shift asymptotic lower bound for arbitrary sufficiently large real thresholds `X₀ : ℝ`:
assuming `2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`, `Nat.Coprime a.natAbs ν`,
`OppositeParity a ν`, and `0 < ε`, interpolating across `[targetThresholdX A y,
targetThresholdX A (y + 1)]` gives
`X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ fixedGcdCarmichaelCount ν X₀ a` eventually. -/
theorem eventually_fixedGcdCarmichaelCount_ge_of_nonzero {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (hpar : OppositeParity a ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X₀ : ℝ in Filter.atTop,
      X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ (fixedGcdCarmichaelCount ν X₀ a : ℝ) := by
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_fixedGcdCarmichaelCount_interval_ge hA hHB hν ha haν hpar hε)
  filter_upwards [eventually_exists_targetThresholdX_mem_Icc hA0 N] with X₀ hX₀
  obtain ⟨y, hy, hlo, hhi⟩ := hX₀
  exact hN y ((le_max_right 3 N).trans hy) X₀ ⟨hlo, hhi.le⟩

/-- Asymptotic lower bound on `fixedGcdCarmichaelCount ν X₀ a` for arbitrary sufficiently large
real thresholds `X₀ : ℝ` (covering both `a = 0` and `a ≠ 0`) under `2 ≤ A`,
`HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `IsCoprime a (ν : ℤ)`, `OppositeParity a ν`, and
`0 < ε`. -/
theorem theorem_4_fixedGcdCarmichaelCount {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (haν : IsCoprime a (ν : ℤ)) (hpar : OppositeParity a ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X₀ : ℝ in Filter.atTop,
      X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ (fixedGcdCarmichaelCount ν X₀ a : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    exact fixedGcdCarmichaelCount_zero_shift_lower_bound haν hε
  · exact eventually_fixedGcdCarmichaelCount_ge_of_nonzero hA hHB hν ha
      (natCoprime_of_isCoprime haν) hpar hε

/-- Intermediate-value representation of large real thresholds by `targetThresholdXReal A`: for
`0 ≤ A`, every `X₀ ≥ targetThresholdXReal A 3` equals `targetThresholdXReal A z` for a unique
`z ≥ 3`; moreover, if `targetThresholdX A y < X₀ < targetThresholdX A (y + 1)` with `3 ≤ y`, then
`y < z < y + 1` (in particular, `z` is a non-integer). -/
theorem exists_targetThresholdXReal_eq_of_le {A X₀ : ℝ} (hA : 0 ≤ A)
    (hX₀ : targetThresholdXReal A 3 ≤ X₀) :
    (∃! z : ℝ, 3 ≤ z ∧ targetThresholdXReal A z = X₀) ∧
      (∀ y : ℕ, 3 ≤ y → targetThresholdX A y < X₀ → X₀ < targetThresholdX A (y + 1) →
        ∃ z : ℝ, (y : ℝ) < z ∧ z < (y : ℝ) + 1 ∧ (∀ n : ℤ, (n : ℝ) ≠ z) ∧
          targetThresholdXReal A z = X₀) := by
  have hex : ∃ z : ℝ, 3 ≤ z ∧ targetThresholdXReal A z = X₀ := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((tendsto_targetThresholdXReal_atTop hA).eventually (Filter.eventually_ge_atTop X₀))
    set M' : ℝ := max 3 M
    have h3M' : 3 ≤ M' := le_max_left 3 M
    have hXM' : X₀ ≤ targetThresholdXReal A M' := hM M' (le_max_right 3 M)
    have hcont : ContinuousOn (targetThresholdXReal A) (Set.Icc 3 M') :=
      (continuousOn_targetThresholdXReal A).mono fun t ht ↦ ht.1
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc h3M' hcont ⟨hX₀, hXM'⟩
    exact ⟨z, hz_mem.1, hz_eq⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz3, hzeq⟩ := hex
    refine ⟨z, ⟨hz3, hzeq⟩, fun z' ⟨hz'3, hz'eq⟩ ↦ ?_⟩
    exact (strictMonoOn_targetThresholdXReal hA).injOn hz'3 hz3 (hz'eq.trans hzeq.symm)
  · intro y hy3 hlo hhi
    have hy3R : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy3
    have hy1_3R : (3 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hy_le : (y : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (targetThresholdXReal A) (Set.Icc (y : ℝ) ((y + 1 : ℕ) : ℝ)) :=
      (continuousOn_targetThresholdXReal A).mono fun t ht ↦ hy3R.trans ht.1
    rw [targetThresholdX_eq_real] at hlo hhi
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hy_le hcont ⟨hlo.le, hhi.le⟩
    have hz_ne_lo : z ≠ (y : ℝ) := by
      intro heq
      rw [heq] at hz_eq
      linarith
    have hz_ne_hi : z ≠ ((y + 1 : ℕ) : ℝ) := by
      intro heq
      rw [heq] at hz_eq
      linarith
    have hy_lt : (y : ℝ) < z := lt_of_le_of_ne hz_mem.1 hz_ne_lo.symm
    have hz_lt : z < (y : ℝ) + 1 := by
      have : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
      exact this ▸ lt_of_le_of_ne hz_mem.2 hz_ne_hi
    refine ⟨z, hy_lt, hz_lt, fun n hn ↦ ?_, hz_eq⟩
    have hlt1 : (y : ℤ) < n := by
      exact_mod_cast (hn ▸ hy_lt : (y : ℝ) < (n : ℝ))
    have hlt2 : n < (y : ℤ) + 1 := by
      have hn_lt : (n : ℝ) < ((y : ℤ) + 1 : ℤ) := by
        push_cast
        exact hn ▸ hz_lt
      exact_mod_cast hn_lt
    omega

/-- Non-integer parameter lower bound: assuming `2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`,
`IsCoprime a (ν : ℤ)`, `OppositeParity a ν`, and `0 < ε`, there exists `z₀ ≥ 3` such that for
all non-integer real numbers `z ≥ z₀` (`∀ n : ℤ, (n : ℝ) ≠ z`), letting
`X₀ = targetThresholdXReal A z`, we have
`X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ fixedGcdCarmichaelCount ν X₀ a`. -/
theorem theorem_4_fixedGcdCarmichaelCount_nonint {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (haν : IsCoprime a (ν : ℤ)) (hpar : OppositeParity a ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : ℝ, 3 ≤ z₀ ∧ ∀ z : ℝ, z₀ ≤ z → (∀ n : ℤ, (n : ℝ) ≠ z) →
      let X₀ := targetThresholdXReal A z
      X₀ ^ (1 - (2 + ε) * iterLogRatio X₀) ≤ (fixedGcdCarmichaelCount ν X₀ a : ℝ) := by
  have hA0 : 0 ≤ A := by linarith
  by_cases ha : a = 0
  · subst ha
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((tendsto_targetThresholdXReal_atTop hA0).eventually
        (fixedGcdCarmichaelCount_zero_shift_lower_bound haν hε))
    refine ⟨max 3 M, le_max_left 3 M, fun z hz _ ↦ hM z ((le_max_right 3 M).trans hz)⟩
  · have hcop := natCoprime_of_isCoprime haν
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (eventually_fixedGcdCarmichaelCount_interval_ge hA hHB hν ha hcop hpar hε)
    refine ⟨((max 3 N : ℕ) : ℝ), by exact_mod_cast le_max_left 3 N, fun z hz _ ↦ ?_⟩
    have hz_nn : 0 ≤ z := by
      have : (3 : ℝ) ≤ z := (by exact_mod_cast le_max_left 3 N : (3 : ℝ) ≤ _).trans hz
      linarith
    set y : ℕ := ⌊z⌋₊
    have hy_ge : max 3 N ≤ y := Nat.le_floor hz
    have hy3 : 3 ≤ y := (le_max_left 3 N).trans hy_ge
    have hyN : N ≤ y := (le_max_right 3 N).trans hy_ge
    have hy3R : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy3
    have hy_le_z : (y : ℝ) ≤ z := Nat.floor_le hz_nn
    have hz_le_y1 : z ≤ ((y + 1 : ℕ) : ℝ) := by
      have h := (Nat.lt_floor_add_one z).le
      push_cast
      linarith
    have hz3R : (3 : ℝ) ≤ z := hy3R.trans hy_le_z
    have hy1_3R : (3 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmono := (strictMonoOn_targetThresholdXReal hA0).monotoneOn
    have hlo : targetThresholdX A y ≤ targetThresholdXReal A z := by
      rw [targetThresholdX_eq_real]
      exact hmono hy3R hz3R hy_le_z
    have hhi : targetThresholdXReal A z ≤ targetThresholdX A (y + 1) := by
      rw [targetThresholdX_eq_real]
      exact hmono hz3R hy1_3R hz_le_y1
    exact hN y hyN (targetThresholdXReal A z) ⟨hlo, hhi⟩

/-! ### 3. Conjectures 1 & 2 and Theorem 1 -/

/-- Universal-exponent big-`O` Heath-Brown least-prime conjecture for arithmetic progressions:
for every `A ≥ 2`, there exists `C > 0` such that for all `l ≥ 2` and `b` coprime to `l`, some
prime `p ≡ b [MOD l]` satisfies `(p : ℝ) ≤ C * (l : ℝ) * (Real.log (l : ℝ)) ^ A`. -/
def HeathBrownConjectureOne : Prop :=
  ∀ A : ℝ, 2 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l → ∀ b : ℕ, Nat.Coprime b l →
    ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧ (p : ℝ) ≤ C * (l : ℝ) * (Real.log (l : ℝ)) ^ A

/-- Definitional equality for `HeathBrownConjectureOne`. -/
theorem heathBrownConjectureOne_def :
    HeathBrownConjectureOne =
      (∀ A : ℝ, 2 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l → ∀ b : ℕ, Nat.Coprime b l →
        ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
          (p : ℝ) ≤ C * (l : ℝ) * (Real.log (l : ℝ)) ^ A) := by rfl

/-- Logical equivalence unfolding `HeathBrownConjectureOne`. -/
@[simp, grind =]
theorem heathBrownConjectureOne_iff :
    HeathBrownConjectureOne ↔
      ∀ A : ℝ, 2 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l → ∀ b : ℕ, Nat.Coprime b l →
        ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD l] ∧
          (p : ℝ) ≤ C * (l : ℝ) * (Real.log (l : ℝ)) ^ A := by rfl

/-- `HeathBrownConjectureOne` implies `Nat.HeathBrownLeastPrimeAPConjectureStrong`. -/
theorem leastPrimeAPConjectureStrong_of_conjectureOne (hHB : HeathBrownConjectureOne) :
    Nat.HeathBrownLeastPrimeAPConjectureStrong := by
  rw [Nat.heathBrownLeastPrimeAPConjectureStrong_iff]
  intro A hA
  obtain ⟨C, _, hbd⟩ := hHB 2 le_rfl
  have hs : 0 < A - 2 := sub_pos.mpr hA
  have htend : Filter.Tendsto (fun l : ℕ ↦ (Real.log (l : ℝ)) ^ (A - 2))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hs).comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop C)
  refine ⟨max 3 N, le_max_left 3 N, fun l hl b hb ↦ ?_⟩
  have hl3 : 3 ≤ l := (le_max_left 3 N).trans hl
  have hlN : N ≤ l := (le_max_right 3 N).trans hl
  obtain ⟨p, hp, hmod, hle⟩ := hbd l (by omega) b hb
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hlog1 : (1 : ℝ) < Real.log (l : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hl_pos]
    exact (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
      (by exact_mod_cast hl3)
  have hlog_pos : 0 < Real.log (l : ℝ) := zero_lt_one.trans hlog1
  have hC_lt : C < (Real.log (l : ℝ)) ^ (A - 2) := hN l hlN
  have hmul_pos : 0 < (l : ℝ) * (Real.log (l : ℝ)) ^ (2 : ℝ) := by positivity
  have hsplit : (Real.log (l : ℝ)) ^ (A - 2) * ((l : ℝ) * (Real.log (l : ℝ)) ^ (2 : ℝ)) =
      (l : ℝ) * (Real.log (l : ℝ)) ^ A := by
    calc (Real.log (l : ℝ)) ^ (A - 2) * ((l : ℝ) * (Real.log (l : ℝ)) ^ (2 : ℝ))
        = (l : ℝ) * ((Real.log (l : ℝ)) ^ (A - 2) * (Real.log (l : ℝ)) ^ (2 : ℝ)) := by ring
      _ = (l : ℝ) * (Real.log (l : ℝ)) ^ ((A - 2) + 2) := by
            rw [← Real.rpow_add hlog_pos]
      _ = (l : ℝ) * (Real.log (l : ℝ)) ^ A := by ring_nf
  refine ⟨p, hp, hmod, hle.trans_lt ?_⟩
  calc C * (l : ℝ) * (Real.log (l : ℝ)) ^ (2 : ℝ)
      = C * ((l : ℝ) * (Real.log (l : ℝ)) ^ (2 : ℝ)) := by ring
    _ < (Real.log (l : ℝ)) ^ (A - 2) * ((l : ℝ) * (Real.log (l : ℝ)) ^ (2 : ℝ)) :=
        (mul_lt_mul_iff_left₀ hmul_pos).mpr hC_lt
    _ = (l : ℝ) * (Real.log (l : ℝ)) ^ A := hsplit

/-- Asymptotic lower bound on `C_ν(X, a)`: assuming `Nat.HeathBrownLeastPrimeAPConjecture`, for
any `ν ≥ 1` coprime to `a` with opposite parity (`OppositeParity a ν`) and any `ε > 0`, for all
sufficiently large `X : ℝ`, `X ^ (1 - (2 + ε) * iterLogRatio X) ≤ C_ν(X, a)`. -/
theorem main_theorem_fixedGcdCarmichaelCount
    (hHB : Nat.HeathBrownLeastPrimeAPConjecture)
    {ν : ℕ} {a : ℤ} (hν : 1 ≤ ν) (haν : IsCoprime a (ν : ℤ)) (hpar : OppositeParity a ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (fixedGcdCarmichaelCount ν X a : ℝ) := by
  obtain ⟨A, hA, l₀, _, hHB_at⟩ := exists_heathBrownWeakBoundAt_of_leastPrimeAP hHB
  exact theorem_4_fixedGcdCarmichaelCount hA hHB_at hν haν hpar hε

/-- Asymptotic lower bound on `fixedGcdCarmichaelCount ν X a` under
`Nat.HeathBrownLeastPrimeAPConjectureStrong`. -/
theorem main_theorem_fixedGcdCarmichaelCount_of_leastPrimeAPStrong
    (hHB : Nat.HeathBrownLeastPrimeAPConjectureStrong)
    {ν : ℕ} {a : ℤ} (hν : 1 ≤ ν) (haν : IsCoprime a (ν : ℤ)) (hpar : OppositeParity a ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (fixedGcdCarmichaelCount ν X a : ℝ) :=
  main_theorem_fixedGcdCarmichaelCount hHB.to_weak hν haν hpar hε

/-- Asymptotic lower bound on `fixedGcdCarmichaelCount ν X a` under `HeathBrownConjectureOne`. -/
theorem main_theorem_fixedGcdCarmichaelCount_of_conjectureOne
    (hHB : HeathBrownConjectureOne)
    {ν : ℕ} {a : ℤ} (hν : 1 ≤ ν) (haν : IsCoprime a (ν : ℤ)) (hpar : OppositeParity a ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (fixedGcdCarmichaelCount ν X a : ℝ) :=
  main_theorem_fixedGcdCarmichaelCount_of_leastPrimeAPStrong
    (leastPrimeAPConjectureStrong_of_conjectureOne hHB) hν haν hpar hε

/-- Asymptotic lower bound for the total `(a, a)`-Carmichael counting function `C(X, a)`: for
every integer shift `a : ℤ` and `ε > 0`, choosing `ν = 1` when `Even a` and `ν = 2` when `Odd a`
yields `X ^ (1 - (2 + ε) * iterLogRatio X) ≤ C(X, a)` eventually under
`Nat.HeathBrownLeastPrimeAPConjecture`. -/
theorem carmichaelCount_lower_bound
    (hHB : Nat.HeathBrownLeastPrimeAPConjecture) (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (carmichaelCount X a : ℝ) := by
  by_cases ha_even : Even a
  · have hcop : IsCoprime a ((1 : ℕ) : ℤ) := isCoprime_one_right
    have hpar : OppositeParity a 1 := oppositeParity_iff.mpr (Or.inl ⟨ha_even, odd_one⟩)
    filter_upwards [main_theorem_fixedGcdCarmichaelCount hHB le_rfl hcop hpar hε] with X hX
    have hle : (fixedGcdCarmichaelCount 1 X a : ℝ) ≤ (carmichaelCount X a : ℝ) := by
      exact_mod_cast fixedGcdCarmichaelCount_le_carmichaelCount 1 X a
    exact hX.trans hle
  · have ha_odd : Odd a := Int.not_even_iff_odd.mp ha_even
    have hcop : IsCoprime a ((2 : ℕ) : ℤ) := by
      obtain ⟨k, rfl⟩ := ha_odd
      refine ⟨1, -k, ?_⟩
      push_cast
      ring
    have hpar : OppositeParity a 2 := oppositeParity_iff.mpr (Or.inr ⟨ha_odd, even_two⟩)
    filter_upwards [main_theorem_fixedGcdCarmichaelCount hHB (by decide) hcop hpar hε]
      with X hX
    have hle : (fixedGcdCarmichaelCount 2 X a : ℝ) ≤ (carmichaelCount X a : ℝ) := by
      exact_mod_cast fixedGcdCarmichaelCount_le_carmichaelCount 2 X a
    exact hX.trans hle

/-- Classical Carmichael counting bound (`a = 1`): under `Nat.HeathBrownLeastPrimeAPConjecture`,
`X ^ (1 - (2 + ε) * iterLogRatio X) ≤ C(X)` for all sufficiently large `X`. -/
theorem classicalCarmichaelCount_lower_bound
    (hHB : Nat.HeathBrownLeastPrimeAPConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ (1 - (2 + ε) * iterLogRatio X) ≤ (classicalCarmichaelCount X : ℝ) := by
  filter_upwards [carmichaelCount_lower_bound hHB 1 hε] with X hX
  simpa only [classicalCarmichaelCount_eq_carmichaelCount_one] using hX

/-! ### 4. Joint Non-Vacuity Witnesses of Standing Hypotheses Across All Shift Regimes -/

private lemma standing_witness_count_pos {a : ℤ} {n ν : ℕ}
    (hacc : IsAACarmichael a n) (hgcd : shiftedPrimeGcd a n = ν) :
    1 ≤ fixedGcdCarmichaelCount ν (n : ℝ) a := by
  have hcard := card_le_fixedGcdCarmichaelCount (S := {n}) (ν := ν) (X := (n : ℝ)) (a := a)
    fun m hm ↦ by
      rw [Finset.mem_singleton] at hm
      subst hm
      exact ⟨le_rfl, hacc, hgcd⟩
  simpa using hcard

/-- Standing-hypothesis witness for `(a, ν) = (1, 2)` (positive odd shift, `n = 561`):
`1 ≤ 2`, `IsCoprime 1 2`, `OppositeParity 1 2`, and `1 ≤ fixedGcdCarmichaelCount 2 561 1`. -/
theorem standing_hypotheses_nonvacuous_one_two :
    1 ≤ (2 : ℕ) ∧ IsCoprime (1 : ℤ) ((2 : ℕ) : ℤ) ∧ OppositeParity (1 : ℤ) 2 ∧
      1 ≤ fixedGcdCarmichaelCount 2 561 1 := by
  refine ⟨by decide, isCoprime_one_left,
    oppositeParity_iff.mpr (Or.inr ⟨odd_one, even_two⟩), ?_⟩
  exact standing_witness_count_pos isAACarmichael_one_561.1 isAACarmichael_one_561.2

/-- Standing-hypothesis witness for `(a, ν) = (-1, 4)` (negative odd shift `-1`, `n = 399`):
`1 ≤ 4`, `IsCoprime (-1) 4`, `OppositeParity (-1) 4`, and
`1 ≤ fixedGcdCarmichaelCount 4 399 (-1)`. -/
theorem standing_hypotheses_nonvacuous_neg_one_four :
    1 ≤ (4 : ℕ) ∧ IsCoprime (-1 : ℤ) ((4 : ℕ) : ℤ) ∧ OppositeParity (-1 : ℤ) 4 ∧
      1 ≤ fixedGcdCarmichaelCount 4 399 (-1) := by
  refine ⟨by decide, ⟨-1, 0, by norm_num⟩,
    oppositeParity_iff.mpr (Or.inr ⟨⟨-1, by norm_num⟩, by decide⟩), ?_⟩
  exact standing_witness_count_pos isAACarmichael_neg_one_399.1 isAACarmichael_neg_one_399.2

/-- Standing-hypothesis witness for `(a, ν) = (-3, 2)` (negative odd shift with `|a| > 1`,
`n = 165`): `1 ≤ 2`, `IsCoprime (-3) 2`, `OppositeParity (-3) 2`, and
`1 ≤ fixedGcdCarmichaelCount 2 165 (-3)`. -/
theorem standing_hypotheses_nonvacuous_neg_three_two :
    1 ≤ (2 : ℕ) ∧ IsCoprime (-3 : ℤ) ((2 : ℕ) : ℤ) ∧ OppositeParity (-3 : ℤ) 2 ∧
      1 ≤ fixedGcdCarmichaelCount 2 165 (-3) := by
  refine ⟨by decide, ⟨1, 2, by norm_num⟩,
    oppositeParity_iff.mpr (Or.inr ⟨⟨-2, by norm_num⟩, even_two⟩), ?_⟩
  exact standing_witness_count_pos isAACarmichael_neg_three_165.1 isAACarmichael_neg_three_165.2

/-- Standing-hypothesis witness for `(a, ν) = (2, 3)` (nonzero even shift, `n = 1595`):
`1 ≤ 3`, `IsCoprime 2 3`, `OppositeParity 2 3`, and `1 ≤ fixedGcdCarmichaelCount 3 1595 2`. -/
theorem standing_hypotheses_nonvacuous_two_three :
    1 ≤ (3 : ℕ) ∧ IsCoprime (2 : ℤ) ((3 : ℕ) : ℤ) ∧ OppositeParity (2 : ℤ) 3 ∧
      1 ≤ fixedGcdCarmichaelCount 3 1595 2 := by
  refine ⟨by decide, ⟨-1, 1, by norm_num⟩,
    oppositeParity_iff.mpr (Or.inl ⟨even_two, by decide⟩), ?_⟩
  exact standing_witness_count_pos isAACarmichael_two_1595.1 isAACarmichael_two_1595.2

/-- Standing-hypothesis witness for `(a, ν) = (0, 1)` (degenerate zero shift, `n = 6`):
`1 ≤ 1`, `IsCoprime 0 1`, `OppositeParity 0 1`, and `1 ≤ fixedGcdCarmichaelCount 1 6 0`. -/
theorem standing_hypotheses_nonvacuous_zero_one :
    1 ≤ (1 : ℕ) ∧ IsCoprime (0 : ℤ) ((1 : ℕ) : ℤ) ∧ OppositeParity (0 : ℤ) 1 ∧
      1 ≤ fixedGcdCarmichaelCount 1 6 0 := by
  refine ⟨le_rfl, isCoprime_one_right,
    oppositeParity_iff.mpr (Or.inl ⟨Even.zero, odd_one⟩), ?_⟩
  exact standing_witness_count_pos
    (isAACarmichael_zero_two_mul_prime (p := 3) (by decide) le_rfl)
    (shiftedPrimeGcd_zero_two_mul_prime (p := 3) (by decide) le_rfl)

end Papers.arxiv_2607_02738

end
