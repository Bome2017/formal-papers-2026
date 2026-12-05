module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Mackay, "Representation of arbitrary
   rational functions and polynomials by non-Foster resistor-capacitor-inductor networks",
   arXiv:2609.06047 (v1), https://arxiv.org/abs/2609.06047v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.LCRCircuit
public import PaperLib.FieldTheory.RatFunc.RealPartialFractions
public import Papers.arxiv_2609_06047.NonDegenerate
public import Papers.arxiv_2609_06047.ErrataWitnesses

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7 Examples, Halving Chains, and Linear $O(\max(N, M))$ Synthesis

Formalization of Section 7 of Andrew Mackay's *Representation of arbitrary rational functions and
polynomials by non-Foster resistor-capacitor-inductor networks* (`arXiv:2609.06047v1`), together
with a linear-size $O(\max(N, M))$ purely series-parallel realization of arbitrary real rational
functions via polynomial Euclidean division:

1. **Section 7 Example 1**: realizations of
   `((a₁ s + b₁)^3 * (a₂ s + b₂)) / (c₁ s + d₁)^2` via `example1ZbCircuit` (`R₁ + R₂ || (1/(s C))`),
   `example1FormulaCircuit` (`(a₁ s + b₁)(a₂ s + b₂)` load via scaled `Fig. P_quad`), and
   `example1CircuitGeneral` handling all real parameters with `c₁ ≠ 0 ∨ d₁ ≠ 0`.
2. **Section 7 Example 2 (repaired)**: exact two-generation Wheatstone bridge synthesis of
   `((a₁ s^2 + b₁ s + c₁)^3 * (a₂ s + b₂)) / (a₁' s^2 + b₁' s + c₁')^4` when neither quadratic
   has real roots, using `example2Gen1Zb`, `example2Gen2Zb`, and the repaired load
   `example2RepairedZL = (a₂ s + b₂) / (a₁ s^2 + b₁ s + c₁)`.
3. **Section 7 Halving Chains**: symbolic order-reduction chains for `p = 15, 17, 103`, logarithmic
   generation-depth bound `Nat.log 2 p + 1`, and contrast with the `4 ^ k` bridge component-count
   lower bound from `ErrataWitnesses`.
4. **True Linear Series-Parallel Realization**: Euclidean continued-fraction synthesis
   (`euclideanProper`, `euclideanRatCircuit`, `arbitrary_ratFunc_linear_seriesParallel`) realizing
   every `f : RatFunc ℝ` by a purely series-parallel circuit and concrete finite `LCRNetwork` with
   at most `6 * max f.num.natDegree f.denom.natDegree + 1` components.

## Main declarations

- `Papers.arxiv_2609_06047.example1ZbCircuit`, `Papers.arxiv_2609_06047.example1ZLCircuit`,
  `Papers.arxiv_2609_06047.example1FormulaCircuit`,
  `Papers.arxiv_2609_06047.example1CircuitGeneral`: Section 7 Example 1 circuits and realizations.
- `Papers.arxiv_2609_06047.example2Gen1Zb`, `Papers.arxiv_2609_06047.example2Gen2Zb`,
  `Papers.arxiv_2609_06047.example2RepairedZL`,
  `Papers.arxiv_2609_06047.example2RepairedCircuit`: Section 7 Example 2 two-generation repaired
  circuits and realizations.
- `Papers.arxiv_2609_06047.HalvingStep`, `Papers.arxiv_2609_06047.HalvingChain`,
  `Papers.arxiv_2609_06047.halving_p15`, `Papers.arxiv_2609_06047.halving_p17`,
  `Papers.arxiv_2609_06047.halving_p103`, `Papers.arxiv_2609_06047.halving_depth_le_log`,
  `Papers.arxiv_2609_06047.halving_depth_vs_pow_four_count`: Section 7 halving chains and depth
  versus bridge-count analysis.
- `Papers.arxiv_2609_06047.euclideanProper`, `Papers.arxiv_2609_06047.euclideanRatCircuit`,
  `Papers.arxiv_2609_06047.arbitrary_ratFunc_linear_seriesParallel`: Euclidean series-parallel
  synthesis with linear `6 * max N M + 1` component bound.

## Source correspondence

`rational_non_foster.tex` (`arXiv:2609.06047v1`):
- Section 7 (lines 379-387): `example1ZbCircuit` through `example1CircuitGeneral_realizes`.
- Section 7 (lines 389-401): `example2Gen1Zb` through `example2RepairedCircuit_realizes`.
- Section 7 (lines 403-432): `HalvingStep` through `halving_depth_vs_pow_four_count`.
- Section 2 & Section 7 linear-bound correction (lines 134-136, 429-432):
  `euclideanProper` through `arbitrary_ratFunc_linear_seriesParallel`.

## Formalization Notes

Documents the repaired Section 7 Example 2 load `Z_{L,2} = (a₂ s + b₂) / (a₁ s^2 + b₁ s + c₁)`
(replacing the stated denominator quadratic) and contrasts the `O(log p)` Wheatstone halving-tree
depth with the `4 ^ k` lower bound on Wheatstone bridge component count and the true `O(max(N, M))`
series-parallel realization count via Euclidean division.
-/

public section

namespace Papers.arxiv_2609_06047

open ElectricalNetwork
open scoped Polynomial

/-! ### Auxiliary `RatFunc ℝ` and `ℝ[X]` helpers -/

private lemma ratFuncC_ne_zero {a : ℝ} (ha : a ≠ 0) : RatFunc.C a ≠ 0 := by
  rw [← map_zero RatFunc.C]; exact RatFunc.C_injective.ne ha

private lemma ratFunc_linear_ne_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    RatFunc.C a * RatFunc.X + RatFunc.C b ≠ 0 := by
  intro h
  have hpoly :
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C a * Polynomial.X + Polynomial.C b) = 0 := by
    simpa only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have hp : Polynomial.C a * Polynomial.X + Polynomial.C b = 0 :=
    (RatFunc.algebraMap_injective ℝ) (hpoly.trans (map_zero _).symm)
  rcases hab with ha | hb
  · have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at hc1
    exact ha (by simpa using hc1)
  · have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hp
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero] at hc0
    exact hb (by simpa using hc0)

private lemma ratFunc_quad_general_ne_zero {a b c : ℝ} (ha : a ≠ 0) :
    RatFunc.C a * RatFunc.X ^ 2 + RatFunc.C b * RatFunc.X + RatFunc.C c ≠ 0 := by
  intro h
  have hpoly : algebraMap ℝ[X] (RatFunc ℝ)
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) = 0 := by
    simpa only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h
  have hp : Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c =
      0 := (RatFunc.algebraMap_injective ℝ) (hpoly.trans (map_zero _).symm)
  have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, Polynomial.coeff_zero] at hc2
  exact ha (by simpa using hc2)

private lemma quad_disc_div_lt_zero {a b c : ℝ} (ha : a ≠ 0) (hd : b ^ 2 - 4 * a * c < 0) :
    (b / a) ^ 2 - 4 * (c / a) < 0 := by
  have heq : (b / a) ^ 2 - 4 * (c / a) = (b ^ 2 - 4 * a * c) / a ^ 2 := by
    field_simp [ha]
  rw [heq]
  exact div_neg_of_neg_of_pos hd (sq_pos_of_ne_zero ha)

/-! ### Section 7 Example 1: `((a₁ s + b₁)^3 * (a₂ s + b₂)) / (c₁ s + d₁)^2` -/

section Example1

/-- Series-parallel `R₁ + R₂ || (1/(s C))` realization of `Z_b(s) = r₀ * (a₁ s + b₁)/(c₁ s + d₁)`
for `c₁ ≠ 0` and `b₁ * c₁ ≠ a₁ * d₁`, decomposing `Z_b` into `R₁ = r₀ * a₁ / c₁` and
`rcTermCircuit (r₀ * (b₁ * c₁ - a₁ * d₁) / c₁ ^ 2) (-d₁ / c₁)`. -/
noncomputable def example1ZbCircuit (r₀ a₁ b₁ c₁ d₁ : ℝ) (_hc₁ : c₁ ≠ 0)
    (_hdet : b₁ * c₁ ≠ a₁ * d₁) : LCRCircuit ℝ :=
  .series (.elem (.resistor (r₀ * a₁ / c₁)))
    (rcTermCircuit (r₀ * (b₁ * c₁ - a₁ * d₁) / c₁ ^ 2) (-d₁ / c₁))

theorem example1ZbCircuit_def (r₀ a₁ b₁ c₁ d₁ : ℝ) (hc₁ : c₁ ≠ 0)
    (hdet : b₁ * c₁ ≠ a₁ * d₁) :
    example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet =
      .series (.elem (.resistor (r₀ * a₁ / c₁)))
        (rcTermCircuit (r₀ * (b₁ * c₁ - a₁ * d₁) / c₁ ^ 2) (-d₁ / c₁)) := by rfl

/-- Component count of `example1ZbCircuit` is at most `3`. -/
theorem example1ZbCircuit_count_le (r₀ a₁ b₁ c₁ d₁ : ℝ) (hc₁ : c₁ ≠ 0)
    (hdet : b₁ * c₁ ≠ a₁ * d₁) : (example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet).count ≤ 3 := by
  rw [example1ZbCircuit_def, LCRCircuit.count_series, LCRCircuit.count_elem]
  have hrc := rcTermCircuit_count_le (r₀ * (b₁ * c₁ - a₁ * d₁) / c₁ ^ 2) (-d₁ / c₁)
  omega

/-- When `r₀ ≠ 0` and `d₁ ≠ 0`, `example1ZbCircuit` has exactly `3` components
(`R₁ + R₂ || (1/(s C))`). -/
theorem example1ZbCircuit_count_eq {r₀ a₁ b₁ c₁ d₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (hdet : b₁ * c₁ ≠ a₁ * d₁) (hr₀ : r₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    (example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet).count = 3 := by
  rw [example1ZbCircuit_def, LCRCircuit.count_series, LCRCircuit.count_elem]
  have hD : r₀ * (b₁ * c₁ - a₁ * d₁) / c₁ ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hr₀ (sub_ne_zero.mpr hdet)) (pow_ne_zero 2 hc₁)
  have hd : -d₁ / c₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd₁) hc₁
  rw [rcTermCircuit_count_eq hD hd]

/-- Every `example1ZbCircuit` is series-parallel. -/
theorem example1ZbCircuit_isSeriesParallel (r₀ a₁ b₁ c₁ d₁ : ℝ) (hc₁ : c₁ ≠ 0)
    (hdet : b₁ * c₁ ≠ a₁ * d₁) : (example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet).IsSeriesParallel := by
  rw [example1ZbCircuit_def, LCRCircuit.isSeriesParallel_series]
  exact ⟨by simp, rcTermCircuit_isSeriesParallel _ _⟩

/-- Every `example1ZbCircuit` satisfies `ParallelNonzero`. -/
theorem example1ZbCircuit_parallelNonzero (r₀ a₁ b₁ c₁ d₁ : ℝ) (hc₁ : c₁ ≠ 0)
    (hdet : b₁ * c₁ ≠ a₁ * d₁) : (example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet).ParallelNonzero := by
  rw [example1ZbCircuit_def, LCRCircuit.parallelNonzero_series]
  exact ⟨by simp, rcTermCircuit_parallelNonzero _ _⟩

/-- `example1ZbCircuit` realizes `r₀ * (a₁ s + b₁) / (c₁ s + d₁)`. -/
theorem example1ZbCircuit_impedance (r₀ a₁ b₁ c₁ d₁ : ℝ) (hc₁ : c₁ ≠ 0)
    (hdet : b₁ * c₁ ≠ a₁ * d₁) :
    (example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet).impedance =
      RatFunc.C r₀ * (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) /
        (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) := by
  have hc₁C : RatFunc.C c₁ ≠ 0 := ratFuncC_ne_zero hc₁
  have hlin : RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁ ≠ 0 := ratFunc_linear_ne_zero (.inl hc₁)
  have hsub : RatFunc.X - RatFunc.C (-d₁ / c₁) ≠ 0 := by
    have heq : RatFunc.X - RatFunc.C (-d₁ / c₁) =
        (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) / RatFunc.C c₁ := by
      simp only [map_div₀, map_neg]; field_simp [hc₁C]; ring
    rw [heq]; exact div_ne_zero hlin hc₁C
  rw [example1ZbCircuit_def, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_resistor, rcTermCircuit_impedance, add_div' _ _ _ hsub,
    div_eq_div_iff hsub hlin]
  simp only [map_div₀, map_neg, map_sub, map_mul, map_pow]
  field_simp [hc₁C]; ring

/-- When `r₀ ≠ 0` and `a₁ ≠ 0`, `example1ZbCircuit` is invertible. -/
theorem example1ZbCircuit_isInvertible {r₀ a₁ b₁ c₁ d₁ : ℝ} (hc₁ : c₁ ≠ 0)
    (hdet : b₁ * c₁ ≠ a₁ * d₁) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) :
    (example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet).IsInvertible := by
  have hD : r₀ * (b₁ * c₁ - a₁ * d₁) / c₁ ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hr₀ (sub_ne_zero.mpr hdet)) (pow_ne_zero 2 hc₁)
  have himp : (RatFunc.C (r₀ * a₁ / c₁) : RatFunc ℝ) +
      (rcTermCircuit (r₀ * (b₁ * c₁ - a₁ * d₁) / c₁ ^ 2) (-d₁ / c₁)).impedance ≠ 0 := by
    have heq := example1ZbCircuit_impedance r₀ a₁ b₁ c₁ d₁ hc₁ hdet
    rw [example1ZbCircuit_def, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
      LCRElement.impedance_resistor] at heq
    rw [heq]
    exact div_ne_zero (mul_ne_zero (ratFuncC_ne_zero hr₀) (ratFunc_linear_ne_zero (.inl ha₁)))
      (ratFunc_linear_ne_zero (.inl hc₁))
  rw [example1ZbCircuit_def, LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
    LCRElement.isInvertible_resistor_iff, LCRCircuit.impedance_elem, LCRElement.impedance_resistor]
  exact ⟨div_ne_zero (mul_ne_zero hr₀ ha₁) hc₁, rcTermCircuit_isInvertible hD _, himp⟩

/-- Four-component parallel RL realization of `(a₁ s + b₁) * (a₂ s + b₂)` obtained by scaling
the Section 4 circuit `quadPolyCircuit (b₁ / a₁) (b₂ / a₂)` elementwise by `a₁ * a₂`. -/
noncomputable def example1ZLCircuit (a₁ b₁ a₂ b₂ : ℝ) : LCRCircuit ℝ :=
  let α := b₁ / a₁
  let β := b₂ / a₂
  let k := a₁ * a₂
  ((LCRCircuit.elem (.resistor (k * (α * (β - α))))).series
    (.elem (.inductor (k * (β - α))))).parallel
    ((LCRCircuit.elem (.resistor (k * (β * (α - β))))).series
      (.elem (.inductor (k * (α - β)))))

theorem example1ZLCircuit_def (a₁ b₁ a₂ b₂ : ℝ) :
    example1ZLCircuit a₁ b₁ a₂ b₂ =
      ((LCRCircuit.elem (.resistor (a₁ * a₂ * ((b₁ / a₁) * (b₂ / a₂ - b₁ / a₁))))).series
        (.elem (.inductor (a₁ * a₂ * (b₂ / a₂ - b₁ / a₁))))).parallel
        ((LCRCircuit.elem (.resistor (a₁ * a₂ * ((b₂ / a₂) * (b₁ / a₁ - b₂ / a₂))))).series
          (.elem (.inductor (a₁ * a₂ * (b₁ / a₁ - b₂ / a₂))))) := by rfl

/-- Component count of `example1ZLCircuit` is `4`. -/
@[simp] theorem example1ZLCircuit_count (a₁ b₁ a₂ b₂ : ℝ) :
    (example1ZLCircuit a₁ b₁ a₂ b₂).count = 4 := by simp [example1ZLCircuit_def]

/-- Every `example1ZLCircuit` is series-parallel. -/
theorem example1ZLCircuit_isSeriesParallel (a₁ b₁ a₂ b₂ : ℝ) :
    (example1ZLCircuit a₁ b₁ a₂ b₂).IsSeriesParallel := by simp [example1ZLCircuit_def]

private lemma example1ZL_branch_sum {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    let c₁ := LCRCircuit.series
      (.elem (.resistor (a₁ * a₂ * ((b₁ / a₁) * (b₂ / a₂ - b₁ / a₁)))))
      (.elem (.inductor (a₁ * a₂ * (b₂ / a₂ - b₁ / a₁))))
    let c₂ := LCRCircuit.series
      (.elem (.resistor (a₁ * a₂ * ((b₂ / a₂) * (b₁ / a₁ - b₂ / a₂)))))
      (.elem (.inductor (a₁ * a₂ * (b₁ / a₁ - b₂ / a₂))))
    c₁.impedance + c₂.impedance =
      RatFunc.C (-(a₁ * a₂ * (b₁ / a₁ - b₂ / a₂) ^ 2)) := by
  intro c₁ c₂
  simp only [c₁, c₂, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_resistor, LCRElement.impedance_inductor, map_neg, map_pow, map_sub,
    map_mul, map_div₀]
  field_simp [ratFuncC_ne_zero ha₁, ratFuncC_ne_zero ha₂]
  ring

/-- For `a₁ ≠ 0` and `a₂ ≠ 0`, `example1ZLCircuit` is parallel-admissible iff
`a₁ * b₂ ≠ a₂ * b₁`. -/
theorem example1ZLCircuit_parallelNonzero_iff {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    (example1ZLCircuit a₁ b₁ a₂ b₂).ParallelNonzero ↔ a₁ * b₂ ≠ a₂ * b₁ := by
  rw [example1ZLCircuit_def, LCRCircuit.parallelNonzero_parallel, LCRCircuit.parallelNonzero_series,
    LCRCircuit.parallelNonzero_series]
  simp only [LCRCircuit.parallelNonzero_elem, true_and, example1ZL_branch_sum ha₁ ha₂]
  have hne : b₁ / a₁ - b₂ / a₂ ≠ 0 ↔ a₁ * b₂ ≠ a₂ * b₁ := by
    rw [ne_eq, ne_eq, sub_eq_zero, div_eq_div_iff ha₁ ha₂, eq_comm]; simp [mul_comm]
  constructor
  · intro h heq
    apply h
    have hdiff : b₁ / a₁ - b₂ / a₂ = 0 := by
      have := hne.not.mpr (not_not.mpr heq); simpa using this
    rw [hdiff, zero_pow two_ne_zero, mul_zero, neg_zero, map_zero]
  · intro hdet
    exact ratFuncC_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha₁ ha₂) (pow_ne_zero 2 (hne.mpr hdet))))

/-- When `a₁ ≠ 0`, `a₂ ≠ 0`, `b₁ ≠ 0`, `b₂ ≠ 0`, and `a₁ * b₂ ≠ a₂ * b₁`, `example1ZLCircuit`
is invertible. -/
theorem example1ZLCircuit_isInvertible {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hdet : a₁ * b₂ ≠ a₂ * b₁) :
    (example1ZLCircuit a₁ b₁ a₂ b₂).IsInvertible := by
  have hdiff : b₂ / a₂ - b₁ / a₁ ≠ 0 := by
    intro h; apply hdet
    have h1 : b₂ / a₂ = b₁ / a₁ := sub_eq_zero.mp h
    rw [div_eq_div_iff ha₂ ha₁] at h1; linarith
  have hdiff' : b₁ / a₁ - b₂ / a₂ ≠ 0 := fun h ↦ hdiff (by linarith)
  have hsum :
      (LCRCircuit.series
          (LCRCircuit.elem (.resistor (a₁ * a₂ * (b₁ / a₁ * (b₂ / a₂ - b₁ / a₁)))))
          (LCRCircuit.elem (.inductor (a₁ * a₂ * (b₂ / a₂ - b₁ / a₁))))).impedance +
        (LCRCircuit.series
          (LCRCircuit.elem (.resistor (a₁ * a₂ * (b₂ / a₂ * (b₁ / a₁ - b₂ / a₂)))))
          (LCRCircuit.elem (.inductor (a₁ * a₂ * (b₁ / a₁ - b₂ / a₂))))).impedance ≠ 0 := by
    rw [example1ZL_branch_sum ha₁ ha₂]
    exact ratFuncC_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha₁ ha₂) (pow_ne_zero 2 hdiff')))
  have hk : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
  have hb₁' : RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁ ≠ 0 := ratFunc_linear_ne_zero (.inl ha₁)
  have hb₂' : RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂ ≠ 0 := ratFunc_linear_ne_zero (.inl ha₂)
  have hb1_eq : (RatFunc.C (a₁ * a₂ * (b₁ / a₁ * (b₂ / a₂ - b₁ / a₁))) +
      RatFunc.X * RatFunc.C (a₁ * a₂ * (b₂ / a₂ - b₁ / a₁))) =
      RatFunc.C (a₂ * (b₂ / a₂ - b₁ / a₁)) * (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) := by
    simp only [map_mul, map_div₀, map_sub]; field_simp [ratFuncC_ne_zero ha₁]; ring
  have hb2_eq : (RatFunc.C (a₁ * a₂ * (b₂ / a₂ * (b₁ / a₁ - b₂ / a₂))) +
      RatFunc.X * RatFunc.C (a₁ * a₂ * (b₁ / a₁ - b₂ / a₂))) =
      RatFunc.C (a₁ * (b₁ / a₁ - b₂ / a₂)) * (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) := by
    simp only [map_mul, map_div₀, map_sub]; field_simp [ratFuncC_ne_zero ha₂]; ring
  have hsum' :
      RatFunc.C (a₁ * a₂ * (b₁ / a₁ * (b₂ / a₂ - b₁ / a₁))) +
          RatFunc.X * RatFunc.C (a₁ * a₂ * (b₂ / a₂ - b₁ / a₁)) +
        (RatFunc.C (a₁ * a₂ * (b₂ / a₂ * (b₁ / a₁ - b₂ / a₂))) +
          RatFunc.X * RatFunc.C (a₁ * a₂ * (b₁ / a₁ - b₂ / a₂))) ≠ 0 := by
    simpa only [LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
      LCRElement.impedance_resistor, LCRElement.impedance_inductor] using hsum
  rw [example1ZLCircuit_def, LCRCircuit.isInvertible_parallel, LCRCircuit.isInvertible_series,
    LCRCircuit.isInvertible_series]
  simp only [LCRCircuit.isInvertible_elem, LCRElement.isInvertible_resistor_iff,
    LCRElement.isInvertible_inductor_iff, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_resistor, LCRElement.impedance_inductor]
  refine ⟨⟨mul_ne_zero hk (mul_ne_zero (div_ne_zero hb₁ ha₁) hdiff), mul_ne_zero hk hdiff, ?_⟩,
    ⟨mul_ne_zero hk (mul_ne_zero (div_ne_zero hb₂ ha₂) hdiff'), mul_ne_zero hk hdiff', ?_⟩, hsum'⟩
  · rw [hb1_eq]; exact mul_ne_zero (ratFuncC_ne_zero (mul_ne_zero ha₂ hdiff)) hb₁'
  · rw [hb2_eq]; exact mul_ne_zero (ratFuncC_ne_zero (mul_ne_zero ha₁ hdiff')) hb₂'

/-- `example1ZLCircuit` realizes `(a₁ s + b₁) * (a₂ s + b₂)` when `a₁ ≠ 0`, `a₂ ≠ 0`, and
`a₁ * b₂ ≠ a₂ * b₁`. -/
theorem example1ZLCircuit_impedance {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hdet : a₁ * b₂ ≠ a₂ * b₁) :
    (example1ZLCircuit a₁ b₁ a₂ b₂).impedance =
      (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) * (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) := by
  have hdiff : b₁ / a₁ - b₂ / a₂ ≠ 0 := by
    intro h; apply hdet
    have h1 : b₁ / a₁ = b₂ / a₂ := sub_eq_zero.mp h
    rw [div_eq_div_iff ha₁ ha₂] at h1; linarith
  have hden : RatFunc.C (-(a₁ * a₂ * (b₁ / a₁ - b₂ / a₂) ^ 2)) ≠ 0 :=
    ratFuncC_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha₁ ha₂) (pow_ne_zero 2 hdiff)))
  rw [example1ZLCircuit_def, LCRCircuit.impedance_parallel, example1ZL_branch_sum ha₁ ha₂,
    div_eq_iff hden]
  simp only [LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
    LCRElement.impedance_resistor, LCRElement.impedance_inductor, map_neg, map_pow, map_sub,
    map_mul, map_div₀]
  field_simp [ratFuncC_ne_zero ha₁, ratFuncC_ne_zero ha₂]; ring

/-- Section 7 Example 1 circuit using the explicit Wheatstone bridge
`Z_b = r₀ (a₁ s + b₁)/(c₁ s + d₁)` and `Z_L = (a₁ s + b₁)(a₂ s + b₂)` from Section 7 of the
paper. -/
noncomputable def example1FormulaCircuit (r₀ a₁ b₁ a₂ b₂ c₁ d₁ : ℝ) (_hr₀ : r₀ ≠ 0)
    (_ha₁ : a₁ ≠ 0) (_ha₂ : a₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet₁ : b₁ * c₁ ≠ a₁ * d₁)
    (_hdet₂ : a₁ * b₂ ≠ a₂ * b₁) : LCRCircuit ℝ :=
  .wheatstone r₀ _hr₀ (example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet₁)
    (example1ZLCircuit a₁ b₁ a₂ b₂)

/-- Component count of `example1FormulaCircuit` is at most `20`. -/
theorem example1FormulaCircuit_count_le (r₀ a₁ b₁ a₂ b₂ c₁ d₁ : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet₁ : b₁ * c₁ ≠ a₁ * d₁)
    (hdet₂ : a₁ * b₂ ≠ a₂ * b₁) :
    (example1FormulaCircuit r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁ hdet₂).count ≤ 20 := by
  dsimp only [example1FormulaCircuit]
  rw [LCRCircuit.count_wheatstone, example1ZLCircuit_count]
  have hcb := example1ZbCircuit_count_le r₀ a₁ b₁ c₁ d₁ hc₁ hdet₁
  omega

/-- Every `example1FormulaCircuit` satisfies `ParallelNonzero`. -/
theorem example1FormulaCircuit_parallelNonzero (r₀ a₁ b₁ a₂ b₂ c₁ d₁ : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet₁ : b₁ * c₁ ≠ a₁ * d₁)
    (hdet₂ : a₁ * b₂ ≠ a₂ * b₁) :
    (example1FormulaCircuit r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁ hdet₂).ParallelNonzero := by
  dsimp only [example1FormulaCircuit]
  rw [LCRCircuit.parallelNonzero_wheatstone]
  exact ⟨example1ZbCircuit_parallelNonzero _ _ _ _ _ hc₁ hdet₁,
    (example1ZLCircuit_parallelNonzero_iff ha₁ ha₂).mpr hdet₂⟩

/-- When `b₁ ≠ 0` and `b₂ ≠ 0`, `example1FormulaCircuit` is invertible. -/
theorem example1FormulaCircuit_isInvertible (r₀ a₁ b₁ a₂ b₂ c₁ d₁ : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet₁ : b₁ * c₁ ≠ a₁ * d₁)
    (hdet₂ : a₁ * b₂ ≠ a₂ * b₁) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (example1FormulaCircuit r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁ hdet₂).IsInvertible := by
  dsimp only [example1FormulaCircuit]
  rw [LCRCircuit.isInvertible_wheatstone]
  exact ⟨example1ZbCircuit_isInvertible hc₁ hdet₁ hr₀ ha₁,
    example1ZLCircuit_isInvertible ha₁ ha₂ hb₁ hb₂ hdet₂⟩

/-- `example1FormulaCircuit` realizes `((a₁ s + b₁)^3 * (a₂ s + b₂)) / (c₁ s + d₁)^2`. -/
theorem example1FormulaCircuit_impedance (r₀ a₁ b₁ a₂ b₂ c₁ d₁ : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet₁ : b₁ * c₁ ≠ a₁ * d₁)
    (hdet₂ : a₁ * b₂ ≠ a₂ * b₁) :
    (example1FormulaCircuit r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁ hdet₂).impedance =
      (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) ^ 3 * (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
        (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) ^ 2 := by
  dsimp only [example1FormulaCircuit]
  rw [LCRCircuit.impedance_wheatstone, example1ZbCircuit_impedance,
    example1ZLCircuit_impedance ha₁ ha₂ hdet₂]
  have hr₀C : RatFunc.C r₀ ≠ 0 := ratFuncC_ne_zero hr₀
  have hlin : RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁ ≠ 0 := ratFunc_linear_ne_zero (.inl hc₁)
  field_simp [hr₀C, hlin]

/-- `example1FormulaCircuit` is realized by a finite `LCRNetwork` over `ℝ` with `≤ 20` edges. -/
theorem example1FormulaCircuit_realizes (r₀ a₁ b₁ a₂ b₂ c₁ d₁ : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hdet₁ : b₁ * c₁ ≠ a₁ * d₁)
    (hdet₂ : a₁ * b₂ ≠ a₂ * b₁) :
    let c := example1FormulaCircuit r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁ hdet₂
    c.count ≤ 20 ∧ c.ParallelNonzero ∧
      c.impedance = (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) ^ 3 *
          (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
        (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) ^ 2 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ),
        N.HasImpedance ((RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) ^ 3 *
            (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
          (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) ^ 2) := by
  intro c
  have hpn := example1FormulaCircuit_parallelNonzero r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁
    hdet₂
  have himp := example1FormulaCircuit_impedance r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁ hdet₂
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  exact ⟨example1FormulaCircuit_count_le r₀ a₁ b₁ a₂ b₂ c₁ d₁ hr₀ ha₁ ha₂ hc₁ hdet₁ hdet₂,
    hpn, himp, nV, N, himp ▸ hN⟩

private noncomputable def example1ZbGeneral (r₀ a₁ b₁ c₁ d₁ : ℝ) : LCRCircuit ℝ := by
  classical
  exact if hc₁ : c₁ = 0 then
    if a₁ = 0 then .elem (.resistor (r₀ * b₁ / d₁))
    else if b₁ = 0 then .elem (.inductor (r₀ * a₁ / d₁))
    else (LCRCircuit.elem (.inductor (r₀ * a₁ / d₁))).series
      (LCRCircuit.elem (.resistor (r₀ * b₁ / d₁)))
  else if hdet : b₁ * c₁ = a₁ * d₁ then .elem (.resistor (r₀ * a₁ / c₁))
  else if a₁ = 0 then rcTermCircuit (r₀ * b₁ / c₁) (-d₁ / c₁)
  else example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet

private lemma example1ZbGeneral_spec (r₀ : ℝ) (hr₀ : r₀ ≠ 0) (a₁ b₁ c₁ d₁ : ℝ)
    (hcd : c₁ ≠ 0 ∨ d₁ ≠ 0) :
    (example1ZbGeneral r₀ a₁ b₁ c₁ d₁).count ≤ 3 ∧
      (example1ZbGeneral r₀ a₁ b₁ c₁ d₁).IsSeriesParallel ∧
      (example1ZbGeneral r₀ a₁ b₁ c₁ d₁).ParallelNonzero ∧
      (a₁ ≠ 0 ∨ b₁ ≠ 0 → (example1ZbGeneral r₀ a₁ b₁ c₁ d₁).IsInvertible) ∧
      (example1ZbGeneral r₀ a₁ b₁ c₁ d₁).impedance =
        RatFunc.C r₀ * (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) /
          (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) := by
  classical
  by_cases hc₁ : c₁ = 0
  · have hd₁ : d₁ ≠ 0 := hcd.resolve_left (not_not.mpr hc₁)
    have hd₁C : RatFunc.C d₁ ≠ 0 := ratFuncC_ne_zero hd₁
    by_cases ha₁ : a₁ = 0
    · have hdef : example1ZbGeneral r₀ a₁ b₁ c₁ d₁ = .elem (.resistor (r₀ * b₁ / d₁)) := by
        simp [example1ZbGeneral, hc₁, ha₁]
      rw [hdef]
      refine ⟨by simp, by simp, by simp, fun hab ↦ ?_, ?_⟩
      · have hb₁ : b₁ ≠ 0 := hab.resolve_left (not_not.mpr ha₁)
        simp [div_ne_zero (mul_ne_zero hr₀ hb₁) hd₁]
      · simp only [LCRCircuit.impedance_elem, LCRElement.impedance_resistor, hc₁, ha₁, map_zero,
          zero_mul, zero_add, map_div₀, map_mul]
    · by_cases hb₁ : b₁ = 0
      · have hdef : example1ZbGeneral r₀ a₁ b₁ c₁ d₁ = .elem (.inductor (r₀ * a₁ / d₁)) := by
          simp [example1ZbGeneral, hc₁, ha₁, hb₁]
        rw [hdef]
        refine ⟨by simp, by simp, by simp, fun _ ↦ ?_, ?_⟩
        · simp [div_ne_zero (mul_ne_zero hr₀ ha₁) hd₁]
        · simp only [LCRCircuit.impedance_elem, LCRElement.impedance_inductor, hc₁, hb₁, map_zero,
            zero_mul, zero_add, add_zero, map_div₀, map_mul]
          field_simp [hd₁C]
      · have hdef : example1ZbGeneral r₀ a₁ b₁ c₁ d₁ =
            (LCRCircuit.elem (.inductor (r₀ * a₁ / d₁))).series
              (LCRCircuit.elem (.resistor (r₀ * b₁ / d₁))) := by
          simp [example1ZbGeneral, hc₁, ha₁, hb₁]
        rw [hdef]
        have himp : ((LCRCircuit.elem (.inductor (r₀ * a₁ / d₁))).series
              (LCRCircuit.elem (.resistor (r₀ * b₁ / d₁)))).impedance =
            RatFunc.C r₀ * (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) /
              (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) := by
          simp only [LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
            LCRElement.impedance_inductor, LCRElement.impedance_resistor, hc₁, map_zero, zero_mul,
            zero_add, map_div₀, map_mul]
          field_simp [hd₁C]
        refine ⟨by simp, by simp, by simp, fun _ ↦ ?_, himp⟩
        rw [LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
          LCRCircuit.isInvertible_elem, LCRElement.isInvertible_inductor_iff,
          LCRElement.isInvertible_resistor_iff, ← LCRCircuit.impedance_series, himp]
        exact ⟨div_ne_zero (mul_ne_zero hr₀ ha₁) hd₁, div_ne_zero (mul_ne_zero hr₀ hb₁) hd₁,
          div_ne_zero (mul_ne_zero (ratFuncC_ne_zero hr₀) (ratFunc_linear_ne_zero (.inl ha₁)))
            (by simpa [hc₁] using hd₁C)⟩
  · by_cases hdet : b₁ * c₁ = a₁ * d₁
    · have hdef : example1ZbGeneral r₀ a₁ b₁ c₁ d₁ = .elem (.resistor (r₀ * a₁ / c₁)) := by
        simp [example1ZbGeneral, hc₁, hdet]
      rw [hdef]
      refine ⟨by simp, by simp, by simp, fun hab ↦ ?_, ?_⟩
      · have ha₁ : a₁ ≠ 0 := by
          intro ha0; rw [ha0, zero_mul] at hdet
          exact (hab.resolve_left (not_not.mpr ha0)) ((mul_eq_zero.mp hdet).resolve_right hc₁)
        simp [div_ne_zero (mul_ne_zero hr₀ ha₁) hc₁]
      · have hlin : RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁ ≠ 0 := ratFunc_linear_ne_zero (.inl hc₁)
        rw [LCRCircuit.impedance_elem, LCRElement.impedance_resistor, eq_div_iff hlin]
        simp only [map_div₀, map_mul]
        have hdetC : RatFunc.C b₁ * RatFunc.C c₁ = RatFunc.C a₁ * RatFunc.C d₁ := by
          rw [← map_mul, ← map_mul, hdet]
        field_simp [ratFuncC_ne_zero hc₁]; linear_combination -RatFunc.C r₀ * hdetC
    · by_cases ha₁ : a₁ = 0
      · have hdef : example1ZbGeneral r₀ a₁ b₁ c₁ d₁ =
            rcTermCircuit (r₀ * b₁ / c₁) (-d₁ / c₁) := by
          dsimp only [example1ZbGeneral]; split_ifs; rfl
        rw [hdef]
        have hb₁ : b₁ ≠ 0 := by
          intro hb0; apply hdet; rw [ha₁, hb0, zero_mul, zero_mul]
        have hD : r₀ * b₁ / c₁ ≠ 0 := div_ne_zero (mul_ne_zero hr₀ hb₁) hc₁
        refine ⟨(rcTermCircuit_count_le _ _).trans (by norm_num),
          rcTermCircuit_isSeriesParallel _ _, rcTermCircuit_parallelNonzero _ _,
          fun _ ↦ rcTermCircuit_isInvertible hD _, ?_⟩
        rw [rcTermCircuit_impedance, div_eq_div_iff]
        · simp only [ha₁, map_zero, zero_mul, zero_add, map_div₀, map_neg, map_mul]
          field_simp [ratFuncC_ne_zero hc₁]; ring
        · have heq : RatFunc.X - RatFunc.C (-d₁ / c₁) =
              (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) / RatFunc.C c₁ := by
            simp only [map_div₀, map_neg]; field_simp [ratFuncC_ne_zero hc₁]; ring
          rw [heq]; exact div_ne_zero (ratFunc_linear_ne_zero (.inl hc₁)) (ratFuncC_ne_zero hc₁)
        · exact ratFunc_linear_ne_zero (.inl hc₁)
      · have hdef : example1ZbGeneral r₀ a₁ b₁ c₁ d₁ =
            example1ZbCircuit r₀ a₁ b₁ c₁ d₁ hc₁ hdet := by
          simp only [example1ZbGeneral, hc₁, hdet, ha₁, ↓reduceDIte, ↓reduceIte]
        rw [hdef]
        exact ⟨example1ZbCircuit_count_le _ _ _ _ _ hc₁ hdet,
          example1ZbCircuit_isSeriesParallel _ _ _ _ _ hc₁ hdet,
          example1ZbCircuit_parallelNonzero _ _ _ _ _ hc₁ hdet,
          fun _ ↦ example1ZbCircuit_isInvertible hc₁ hdet hr₀ ha₁,
          example1ZbCircuit_impedance _ _ _ _ _ hc₁ hdet⟩

private noncomputable def example1PolyL (a₁ b₁ a₂ b₂ : ℝ) : ℝ[X] :=
  (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁) *
    (Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂)

private lemma example1PolyL_natDegree_le (a₁ b₁ a₂ b₂ : ℝ) :
    (example1PolyL a₁ b₁ a₂ b₂).natDegree ≤ 2 := by
  have h1 : (Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  have h2 : (Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- General Section 7 Example 1 realization covering arbitrary `a₁, b₁, a₂, b₂, c₁, d₁ : ℝ`
with `c₁ ≠ 0 ∨ d₁ ≠ 0`, handling vanishing coefficients, proportional factors, and repeated
zeros without degeneration. -/
noncomputable def example1CircuitGeneral (r₀ : ℝ) (_hr₀ : r₀ ≠ 0) (a₁ b₁ a₂ b₂ c₁ d₁ : ℝ)
    (_hcd : c₁ ≠ 0 ∨ d₁ ≠ 0) : LCRCircuit ℝ :=
  .wheatstone r₀ _hr₀ (example1ZbGeneral r₀ a₁ b₁ c₁ d₁)
    (polySeriesParallelCircuit (example1PolyL a₁ b₁ a₂ b₂))

/-- Component count of `example1CircuitGeneral` is at most `29`. -/
theorem example1CircuitGeneral_count_le (r₀ : ℝ) (hr₀ : r₀ ≠ 0) (a₁ b₁ a₂ b₂ c₁ d₁ : ℝ)
    (hcd : c₁ ≠ 0 ∨ d₁ ≠ 0) :
    (example1CircuitGeneral r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd).count ≤ 29 := by
  dsimp only [example1CircuitGeneral]
  rw [LCRCircuit.count_wheatstone]
  have hzb := (example1ZbGeneral_spec r₀ hr₀ a₁ b₁ c₁ d₁ hcd).1
  have hzl := (polySeriesParallelCircuit_count_le (example1PolyL a₁ b₁ a₂ b₂)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (example1PolyL_natDegree_le a₁ b₁ a₂ b₂)) 1)
  omega

/-- Every `example1CircuitGeneral` satisfies `ParallelNonzero`. -/
theorem example1CircuitGeneral_parallelNonzero (r₀ : ℝ) (hr₀ : r₀ ≠ 0) (a₁ b₁ a₂ b₂ c₁ d₁ : ℝ)
    (hcd : c₁ ≠ 0 ∨ d₁ ≠ 0) :
    (example1CircuitGeneral r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd).ParallelNonzero := by
  dsimp only [example1CircuitGeneral]
  rw [LCRCircuit.parallelNonzero_wheatstone]
  exact ⟨(example1ZbGeneral_spec r₀ hr₀ a₁ b₁ c₁ d₁ hcd).2.2.1,
    polySeriesParallelCircuit_parallelNonzero _⟩

/-- `example1CircuitGeneral` is invertible whenever both numerator factors are nonzero. -/
theorem example1CircuitGeneral_isInvertible (r₀ : ℝ) (hr₀ : r₀ ≠ 0) (a₁ b₁ a₂ b₂ c₁ d₁ : ℝ)
    (hcd : c₁ ≠ 0 ∨ d₁ ≠ 0) (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    (example1CircuitGeneral r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd).IsInvertible := by
  dsimp only [example1CircuitGeneral]
  rw [LCRCircuit.isInvertible_wheatstone]
  have hL : example1PolyL a₁ b₁ a₂ b₂ ≠ 0 := by
    apply mul_ne_zero <;> intro h
    · exact ratFunc_linear_ne_zero h₁ (by
        have heq := congrArg (algebraMap ℝ[X] (RatFunc ℝ)) h
        simpa [map_add, map_mul] using heq)
    · exact ratFunc_linear_ne_zero h₂ (by
        have heq := congrArg (algebraMap ℝ[X] (RatFunc ℝ)) h
        simpa [map_add, map_mul] using heq)
  exact ⟨(example1ZbGeneral_spec r₀ hr₀ a₁ b₁ c₁ d₁ hcd).2.2.2.1 h₁,
    polySeriesParallelCircuit_isInvertible hL⟩

/-- `example1CircuitGeneral` realizes `((a₁ s + b₁)^3 * (a₂ s + b₂)) / (c₁ s + d₁)^2`. -/
theorem example1CircuitGeneral_impedance (r₀ : ℝ) (hr₀ : r₀ ≠ 0) (a₁ b₁ a₂ b₂ c₁ d₁ : ℝ)
    (hcd : c₁ ≠ 0 ∨ d₁ ≠ 0) :
    (example1CircuitGeneral r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd).impedance =
      (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) ^ 3 * (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
        (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) ^ 2 := by
  dsimp only [example1CircuitGeneral]
  rw [LCRCircuit.impedance_wheatstone, (example1ZbGeneral_spec r₀ hr₀ a₁ b₁ c₁ d₁ hcd).2.2.2.2,
    polySeriesParallelCircuit_impedance]
  have hr₀C : RatFunc.C r₀ ≠ 0 := ratFuncC_ne_zero hr₀
  have hlin : RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁ ≠ 0 := ratFunc_linear_ne_zero hcd
  simp only [example1PolyL, map_mul, map_add, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  field_simp [hr₀C, hlin]

/-- `example1CircuitGeneral` is realized by a concrete finite `LCRNetwork` over `ℝ`. -/
theorem example1CircuitGeneral_realizes (r₀ : ℝ) (hr₀ : r₀ ≠ 0) (a₁ b₁ a₂ b₂ c₁ d₁ : ℝ)
    (hcd : c₁ ≠ 0 ∨ d₁ ≠ 0) :
    let c := example1CircuitGeneral r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd
    c.count ≤ 29 ∧ c.ParallelNonzero ∧
      c.impedance = (RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) ^ 3 *
          (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
        (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) ^ 2 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ),
        N.HasImpedance ((RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁) ^ 3 *
            (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
          (RatFunc.C c₁ * RatFunc.X + RatFunc.C d₁) ^ 2) := by
  intro c
  have hpn := example1CircuitGeneral_parallelNonzero r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd
  have himp := example1CircuitGeneral_impedance r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  exact ⟨example1CircuitGeneral_count_le r₀ hr₀ a₁ b₁ a₂ b₂ c₁ d₁ hcd, hpn, himp, nV, N,
    himp ▸ hN⟩

end Example1

/-! ### Section 7 Example 2: Two-Generation Wheatstone Repair -/

section Example2

/-- First-generation Wheatstone bridge arm `Z_{b,1}(s) = r₀ * Q₁ / Q₂` built from a series
resistor `r₀ * (a₁ / a₁')` and (when `Q₁` and `Q₂` are not proportional) an `rrcType2TermCircuit`
for the remaining strictly proper quadratic fraction. -/
noncomputable def example2Gen1Zb (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (_hr₀ : r₀ ≠ 0)
    (_ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) : LCRCircuit ℝ := by
  classical
  let A := r₀ * (b₁ - (a₁ / a₁') * b₁') / a₁'
  let B := r₀ * (c₁ - (a₁ / a₁') * c₁') / a₁'
  exact if A = 0 ∧ B = 0 then .elem (.resistor (r₀ * (a₁ / a₁')))
  else .series (.elem (.resistor (r₀ * (a₁ / a₁'))))
    (rrcType2TermCircuit (b₁' / a₁') (c₁' / a₁') A B (quad_disc_div_lt_zero ha₁' hd₂))

/-- When `Q₁` and `Q₂` are not scalar multiples (`a₁' * b₁ ≠ a₁ * b₁' ∨ a₁' * c₁ ≠ a₁ * c₁'`),
`example2Gen1Zb` equals `.series (.elem (.resistor (r₀ * (a₁ / a₁')))) (rrcType2TermCircuit ...)`.
-/
theorem example2Gen1Zb_eq_series_of_ne {r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ} (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0)
    (hne : a₁' * b₁ ≠ a₁ * b₁' ∨ a₁' * c₁ ≠ a₁ * c₁') :
    ∃ hdisc : (b₁' / a₁') ^ 2 - 4 * (c₁' / a₁') < 0,
      example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂ =
        .series (.elem (.resistor (r₀ * (a₁ / a₁'))))
          (rrcType2TermCircuit (b₁' / a₁') (c₁' / a₁')
            (r₀ * (b₁ - (a₁ / a₁') * b₁') / a₁')
            (r₀ * (c₁ - (a₁ / a₁') * c₁') / a₁') hdisc) := by
  classical
  have hAB : r₀ * (b₁ - (a₁ / a₁') * b₁') / a₁' ≠ 0 ∨
      r₀ * (c₁ - (a₁ / a₁') * c₁') / a₁' ≠ 0 := by
    rcases hne with h | h
    · left; refine div_ne_zero (mul_ne_zero hr₀ fun hs ↦ h ?_) ha₁'
      have heq := sub_eq_zero.mp hs; field_simp [ha₁'] at heq; linarith
    · right; refine div_ne_zero (mul_ne_zero hr₀ fun hs ↦ h ?_) ha₁'
      have heq := sub_eq_zero.mp hs; field_simp [ha₁'] at heq; linarith
  have hnot : ¬ (r₀ * (b₁ - (a₁ / a₁') * b₁') / a₁' = 0 ∧
      r₀ * (c₁ - (a₁ / a₁') * c₁') / a₁' = 0) := fun ⟨h1, h2⟩ ↦ hAB.elim (· h1) (· h2)
  refine ⟨quad_disc_div_lt_zero ha₁' hd₂, ?_⟩
  dsimp only [example2Gen1Zb]; split_ifs; rfl

private lemma example2Gen1Zb_spec (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    let z := example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂
    z.count ≤ 6 ∧ z.IsSeriesParallel ∧ z.ParallelNonzero ∧ z.IsInvertible ∧
      z.impedance = RatFunc.C r₀ *
        (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) /
        (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') := by
  classical
  let A := r₀ * (b₁ - (a₁ / a₁') * b₁') / a₁'
  let B := r₀ * (c₁ - (a₁ / a₁') * c₁') / a₁'
  have hr₀C := ratFuncC_ne_zero hr₀
  have ha₁'C := ratFuncC_ne_zero ha₁'
  have hq₁ := ratFunc_quad_general_ne_zero (b := b₁) (c := c₁) ha₁
  have hq₂ := ratFunc_quad_general_ne_zero (b := b₁') (c := c₁') ha₁'
  have hr_ne : r₀ * (a₁ / a₁') ≠ 0 := mul_ne_zero hr₀ (div_ne_zero ha₁ ha₁')
  by_cases hAB : A = 0 ∧ B = 0
  · have hdef : example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂ =
        .elem (.resistor (r₀ * (a₁ / a₁'))) := by
      dsimp only [example2Gen1Zb]; split_ifs <;> rfl
    have hb₁ : b₁ = (a₁ / a₁') * b₁' := by
      have hA : A = 0 := hAB.1
      have hnum : r₀ * (b₁ - (a₁ / a₁') * b₁') = 0 := (div_eq_zero_iff.mp hA).resolve_right ha₁'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hr₀)
    have hc₁ : c₁ = (a₁ / a₁') * c₁' := by
      have hB : B = 0 := hAB.2
      have hnum : r₀ * (c₁ - (a₁ / a₁') * c₁') = 0 := (div_eq_zero_iff.mp hB).resolve_right ha₁'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hr₀)
    have himp : (LCRCircuit.elem (.resistor (r₀ * (a₁ / a₁')))).impedance =
        RatFunc.C r₀ *
          (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) /
          (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') := by
      rw [LCRCircuit.impedance_elem, LCRElement.impedance_resistor, eq_div_iff hq₂, hb₁, hc₁]
      simp only [map_mul, map_div₀]
      field_simp [ha₁'C]
    rw [hdef]
    exact ⟨by simp, by simp, by simp, by simpa using hr_ne, himp⟩
  · have hdef : example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂ =
        .series (.elem (.resistor (r₀ * (a₁ / a₁'))))
          (rrcType2TermCircuit (b₁' / a₁') (c₁' / a₁') A B
            (quad_disc_div_lt_zero ha₁' hd₂)) := by
      dsimp only [example2Gen1Zb]; split_ifs with h
      · exact absurd h hAB
      · rfl
    have hAB' : A ≠ 0 ∨ B ≠ 0 := by tauto
    have hq₂m : RatFunc.X ^ 2 + RatFunc.C (b₁' / a₁') * RatFunc.X + RatFunc.C (c₁' / a₁') ≠ 0 := by
      have heq : RatFunc.X ^ 2 + RatFunc.C (b₁' / a₁') * RatFunc.X + RatFunc.C (c₁' / a₁') =
          (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') /
            RatFunc.C a₁' := by
        simp only [map_div₀]; field_simp [ha₁'C]
      rw [heq]; exact div_ne_zero hq₂ ha₁'C
    have himp : (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).impedance =
        RatFunc.C r₀ *
          (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) /
          (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') := by
      rw [hdef, LCRCircuit.impedance_series, LCRCircuit.impedance_elem,
        LCRElement.impedance_resistor, rrcType2TermCircuit_impedance, add_div' _ _ _ hq₂m,
        div_eq_div_iff hq₂m hq₂]
      simp only [A, B, map_div₀, map_sub, map_mul]
      field_simp [ha₁'C]; ring
    have hcnt : (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).count ≤ 6 := by
      rw [hdef, LCRCircuit.count_series, LCRCircuit.count_elem]
      have hrc := rrcType2TermCircuit_count_le (b₁' / a₁') (c₁' / a₁') A B
        (quad_disc_div_lt_zero ha₁' hd₂)
      omega
    have hsp : (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).IsSeriesParallel := by
      rw [hdef, LCRCircuit.isSeriesParallel_series]
      exact ⟨by simp, rrcType2TermCircuit_isSeriesParallel _ _ _ _ _⟩
    have hpn : (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).ParallelNonzero := by
      rw [hdef, LCRCircuit.parallelNonzero_series]
      exact ⟨by simp, rrcType2TermCircuit_parallelNonzero _ _ _ _ _⟩
    have hinv : (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).IsInvertible := by
      rw [hdef, LCRCircuit.isInvertible_series, LCRCircuit.isInvertible_elem,
        LCRElement.isInvertible_resistor_iff, ← LCRCircuit.impedance_series, ← hdef, himp]
      exact ⟨hr_ne, rrcType2TermCircuit_isInvertible _ _ _ _ _ hAB',
        div_ne_zero (mul_ne_zero hr₀C hq₁) hq₂⟩
    exact ⟨hcnt, hsp, hpn, hinv, himp⟩

/-- Component count of `example2Gen1Zb` is at most `6`. -/
theorem example2Gen1Zb_count_le (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).count ≤ 6 :=
  (example2Gen1Zb_spec r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).1

/-- Every `example2Gen1Zb` is series-parallel. -/
theorem example2Gen1Zb_isSeriesParallel (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).IsSeriesParallel :=
  (example2Gen1Zb_spec r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).2.1

/-- Every `example2Gen1Zb` satisfies `ParallelNonzero`. -/
theorem example2Gen1Zb_parallelNonzero (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).ParallelNonzero :=
  (example2Gen1Zb_spec r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).2.2.1

/-- Every `example2Gen1Zb` is invertible. -/
theorem example2Gen1Zb_isInvertible (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).IsInvertible :=
  (example2Gen1Zb_spec r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).2.2.2.1

/-- `example2Gen1Zb` realizes `r₀ * Q₁ / Q₂`. -/
theorem example2Gen1Zb_impedance (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).impedance =
      RatFunc.C r₀ *
        (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) /
        (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') :=
  (example2Gen1Zb_spec r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).2.2.2.2

/-- Second-generation bridge arm `Z_{b,2}(s) = r₀ * (Q₁ / Q₂)^2` realized as a Wheatstone
bridge with bridge arm `example2Gen1Zb` and load resistor `r₀`. -/
noncomputable def example2Gen2Zb (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) : LCRCircuit ℝ :=
  .wheatstone r₀ hr₀ (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂)
    (.elem (.resistor r₀))

theorem example2Gen2Zb_def (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    example2Gen2Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂ =
      .wheatstone r₀ hr₀ (example2Gen1Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂)
        (.elem (.resistor r₀)) := by rfl

/-- Component count of `example2Gen2Zb` is at most `29`. -/
theorem example2Gen2Zb_count_le (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen2Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).count ≤ 29 := by
  rw [example2Gen2Zb_def, LCRCircuit.count_wheatstone, LCRCircuit.count_elem]
  have h1 := example2Gen1Zb_count_le r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂
  omega

/-- Every `example2Gen2Zb` satisfies `ParallelNonzero`. -/
theorem example2Gen2Zb_parallelNonzero (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0)
    (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen2Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).ParallelNonzero := by
  rw [example2Gen2Zb_def, LCRCircuit.parallelNonzero_wheatstone]
  exact ⟨example2Gen1Zb_parallelNonzero _ _ _ _ _ _ _ hr₀ ha₁ ha₁' hd₂, by simp⟩

/-- Every `example2Gen2Zb` is invertible. -/
theorem example2Gen2Zb_isInvertible (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen2Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).IsInvertible := by
  rw [example2Gen2Zb_def, LCRCircuit.isInvertible_wheatstone]
  exact ⟨example2Gen1Zb_isInvertible _ _ _ _ _ _ _ hr₀ ha₁ ha₁' hd₂, by simpa using hr₀⟩

/-- `example2Gen2Zb` realizes `r₀ * (Q₁ / Q₂)^2`. -/
theorem example2Gen2Zb_impedance (r₀ a₁ b₁ c₁ a₁' b₁' c₁' : ℝ) (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₁' : a₁' ≠ 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2Gen2Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂).impedance =
      RatFunc.C r₀ *
        ((RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) /
          (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁')) ^ 2 := by
  rw [example2Gen2Zb_def, LCRCircuit.impedance_wheatstone, example2Gen1Zb_impedance,
    LCRCircuit.impedance_elem, LCRElement.impedance_resistor]
  have hr₀C := ratFuncC_ne_zero hr₀
  have hq₂ := ratFunc_quad_general_ne_zero (b := b₁') (c := c₁') ha₁'
  field_simp [hr₀C, hq₂]

/-- Repaired second-generation Wheatstone load `Z_{L,2}(s) = (a₂ s + b₂) / (a₁ s^2 + b₁ s + c₁)`
(scaling the numerator by `a₁⁻¹` in `rrcType2TermCircuit`). -/
noncomputable def example2RepairedZL (a₁ b₁ c₁ a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) : LCRCircuit ℝ :=
  rrcType2TermCircuit (b₁ / a₁) (c₁ / a₁) (a₂ / a₁) (b₂ / a₁) (quad_disc_div_lt_zero ha₁ hd₁)

/-- Component count of `example2RepairedZL` is at most `5`. -/
theorem example2RepairedZL_count_le (a₁ b₁ c₁ a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) :
    (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁).count ≤ 5 :=
  rrcType2TermCircuit_count_le _ _ _ _ _

/-- When `a₂ ≠ 0` and `b₂ ≠ 0`, `example2RepairedZL` has `4` components (`Fig. RRC_type2`). -/
theorem example2RepairedZL_count_eq {a₁ b₁ c₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁).count = 4 :=
  rrcType2TermCircuit_count_eq _ _ _ _ _ (div_ne_zero ha₂ ha₁) (div_ne_zero hb₂ ha₁)

/-- Every `example2RepairedZL` is series-parallel. -/
theorem example2RepairedZL_isSeriesParallel (a₁ b₁ c₁ a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) :
    (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁).IsSeriesParallel :=
  rrcType2TermCircuit_isSeriesParallel _ _ _ _ _

/-- Every `example2RepairedZL` satisfies `ParallelNonzero`. -/
theorem example2RepairedZL_parallelNonzero (a₁ b₁ c₁ a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) :
    (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁).ParallelNonzero :=
  rrcType2TermCircuit_parallelNonzero _ _ _ _ _

/-- `example2RepairedZL` is invertible whenever `a₂ ≠ 0 ∨ b₂ ≠ 0`. -/
theorem example2RepairedZL_isInvertible {a₁ b₁ c₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (ha₂b₂ : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁).IsInvertible :=
  rrcType2TermCircuit_isInvertible _ _ _ _ _
    (ha₂b₂.elim (fun h ↦ .inl (div_ne_zero h ha₁)) (fun h ↦ .inr (div_ne_zero h ha₁)))

/-- `example2RepairedZL` realizes `(a₂ s + b₂) / (a₁ s^2 + b₁ s + c₁)`. -/
theorem example2RepairedZL_impedance (a₁ b₁ c₁ a₂ b₂ : ℝ) (ha₁ : a₁ ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) :
    (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁).impedance =
      (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
        (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) := by
  have ha₁C := ratFuncC_ne_zero ha₁
  have hq₁ := ratFunc_quad_general_ne_zero (b := b₁) (c := c₁) ha₁
  have hq₁m : RatFunc.X ^ 2 + RatFunc.C (b₁ / a₁) * RatFunc.X + RatFunc.C (c₁ / a₁) ≠ 0 := by
    have heq : RatFunc.X ^ 2 + RatFunc.C (b₁ / a₁) * RatFunc.X + RatFunc.C (c₁ / a₁) =
        (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) /
          RatFunc.C a₁ := by
      simp only [map_div₀]; field_simp [ha₁C]
    rw [heq]; exact div_ne_zero hq₁ ha₁C
  dsimp only [example2RepairedZL]
  rw [rrcType2TermCircuit_impedance, div_eq_div_iff hq₁m hq₁]
  simp only [map_div₀]; field_simp [ha₁C]

/-- Repaired two-generation Section 7 Example 2 circuit realizing
`((a₁ s^2 + b₁ s + c₁)^3 * (a₂ s + b₂)) / (a₁' s^2 + b₁' s + c₁')^4`. -/
noncomputable def example2RepairedCircuit (r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' : ℝ)
    (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) : LCRCircuit ℝ :=
  .wheatstone r₀ hr₀ (example2Gen2Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂)
    (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁)

theorem example2RepairedCircuit_def (r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' : ℝ)
    (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    example2RepairedCircuit r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₁ hd₂ =
      .wheatstone r₀ hr₀ (example2Gen2Zb r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂)
        (example2RepairedZL a₁ b₁ c₁ a₂ b₂ ha₁ hd₁) := by rfl

/-- Component count of `example2RepairedCircuit` is at most `125`. -/
theorem example2RepairedCircuit_count_le (r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' : ℝ)
    (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2RepairedCircuit r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₁ hd₂).count ≤ 125 := by
  rw [example2RepairedCircuit_def, LCRCircuit.count_wheatstone]
  have h1 := example2Gen2Zb_count_le r₀ a₁ b₁ c₁ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₂
  have h2 := example2RepairedZL_count_le a₁ b₁ c₁ a₂ b₂ ha₁ hd₁
  omega

/-- Every `example2RepairedCircuit` satisfies `ParallelNonzero`. -/
theorem example2RepairedCircuit_parallelNonzero (r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' : ℝ)
    (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2RepairedCircuit r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₁
      hd₂).ParallelNonzero := by
  rw [example2RepairedCircuit_def, LCRCircuit.parallelNonzero_wheatstone]
  exact ⟨example2Gen2Zb_parallelNonzero _ _ _ _ _ _ _ hr₀ ha₁ ha₁' hd₂,
    example2RepairedZL_parallelNonzero _ _ _ _ _ ha₁ hd₁⟩

/-- `example2RepairedCircuit` is invertible whenever `a₂ ≠ 0 ∨ b₂ ≠ 0`. -/
theorem example2RepairedCircuit_isInvertible (r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' : ℝ)
    (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0)
    (ha₂b₂ : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    (example2RepairedCircuit r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₁ hd₂).IsInvertible := by
  rw [example2RepairedCircuit_def, LCRCircuit.isInvertible_wheatstone]
  exact ⟨example2Gen2Zb_isInvertible _ _ _ _ _ _ _ hr₀ ha₁ ha₁' hd₂,
    example2RepairedZL_isInvertible ha₁ hd₁ ha₂b₂⟩

/-- `example2RepairedCircuit` realizes the target rational function
`((a₁ s^2 + b₁ s + c₁)^3 * (a₂ s + b₂)) / (a₁' s^2 + b₁' s + c₁')^4`. -/
theorem example2RepairedCircuit_impedance (r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' : ℝ)
    (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    (example2RepairedCircuit r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₁ hd₂).impedance =
      (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) ^ 3 *
          (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
        (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') ^ 4 := by
  rw [example2RepairedCircuit_def, LCRCircuit.impedance_wheatstone, example2Gen2Zb_impedance,
    example2RepairedZL_impedance]
  have hr₀C := ratFuncC_ne_zero hr₀
  have hq₁ := ratFunc_quad_general_ne_zero (b := b₁) (c := c₁) ha₁
  have hq₂ := ratFunc_quad_general_ne_zero (b := b₁') (c := c₁') ha₁'
  field_simp [hr₀C, hq₁, hq₂]

/-- `example2RepairedCircuit` is realized by a concrete finite `LCRNetwork` over `ℝ`. -/
theorem example2RepairedCircuit_realizes (r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' : ℝ)
    (hr₀ : r₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₁' : a₁' ≠ 0)
    (hd₁ : b₁ ^ 2 - 4 * a₁ * c₁ < 0) (hd₂ : b₁' ^ 2 - 4 * a₁' * c₁' < 0) :
    let c := example2RepairedCircuit r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₁ hd₂
    c.count ≤ 125 ∧ c.ParallelNonzero ∧
      c.impedance =
        (RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) ^ 3 *
            (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
          (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') ^ 4 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ),
        N.HasImpedance
          ((RatFunc.C a₁ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C c₁) ^ 3 *
              (RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) /
            (RatFunc.C a₁' * RatFunc.X ^ 2 + RatFunc.C b₁' * RatFunc.X + RatFunc.C c₁') ^ 4) := by
  intro c
  have hpn := example2RepairedCircuit_parallelNonzero r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁'
    hd₁ hd₂
  have himp := example2RepairedCircuit_impedance r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁'
    hd₁ hd₂
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork (by norm_num : (2 : ℝ) ≠ 0) hpn
  exact ⟨example2RepairedCircuit_count_le r₀ a₁ b₁ c₁ a₂ b₂ a₁' b₁' c₁' hr₀ ha₁ ha₁' hd₁ hd₂,
    hpn, himp, nV, N, himp ▸ hN⟩

end Example2

/-! ### Section 7 Halving Trees `p = 15, 17, 103` and Depth vs Bridge Count -/

section HalvingTrees

/-- One symbolic degeneracy-halving step: `q = p / 2` when `p` is even, or `q = (p ± 1) / 2`
when `p` is odd. -/
def HalvingStep (p q : ℕ) : Prop :=
  (Even p ∧ q = p / 2) ∨ (Odd p ∧ (q = (p + 1) / 2 ∨ q = (p - 1) / 2))

theorem halvingStep_def (p q : ℕ) :
    HalvingStep p q ↔
      (Even p ∧ q = p / 2) ∨ (Odd p ∧ (q = (p + 1) / 2 ∨ q = (p - 1) / 2)) := by rfl

/-- Valid symbolic order-reduction chain where each consecutive pair satisfies `HalvingStep`. -/
inductive HalvingChain : List ℕ → Prop
  | nil : HalvingChain []
  | single (p : ℕ) : HalvingChain [p]
  | cons {p q : ℕ} {rest : List ℕ} (hstep : HalvingStep p q) (hchain : HalvingChain (q :: rest)) :
      HalvingChain (p :: q :: rest)

@[simp] theorem halvingChain_nil : HalvingChain [] ↔ True := ⟨fun _ ↦ trivial, fun _ ↦ .nil⟩

@[simp] theorem halvingChain_singleton (p : ℕ) : HalvingChain [p] ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ .single p⟩

@[simp] theorem halvingChain_cons_cons (p q : ℕ) (rest : List ℕ) :
    HalvingChain (p :: q :: rest) ↔ HalvingStep p q ∧ HalvingChain (q :: rest) :=
  ⟨fun h ↦ by cases h with | cons hs hc => exact ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ .cons hs hc⟩

private lemma halvingStep_div_two (p : ℕ) : HalvingStep p (p / 2) := by
  rcases Nat.even_or_odd p with he | ho
  · exact .inl ⟨he, rfl⟩
  · refine .inr ⟨ho, .inr ?_⟩
    obtain ⟨k, rfl⟩ := ho
    omega

/-- Section 7 halving chain for `p = 15`: `[15, 8, 4, 2, 1]`. -/
theorem halving_p15 : HalvingChain [15, 8, 4, 2, 1] := by
  refine .cons (.inr ⟨by decide, .inl (by decide)⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) (.single 1)

/-- Section 7 halving chain for `p = 17`: `[17, 8, 4, 2, 1]`. -/
theorem halving_p17 : HalvingChain [17, 8, 4, 2, 1] := by
  refine .cons (.inr ⟨by decide, .inr (by decide)⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) (.single 1)

/-- Section 7 halving chain for `p = 103`: `[103, 51, 26, 13, 6, 3, 1]`. -/
theorem halving_p103 : HalvingChain [103, 51, 26, 13, 6, 3, 1] := by
  refine .cons (.inr ⟨by decide, .inr (by decide)⟩) ?_
  refine .cons (.inr ⟨by decide, .inl (by decide)⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) ?_
  refine .cons (.inr ⟨by decide, .inr (by decide)⟩) ?_
  refine .cons (.inl ⟨by decide, rfl⟩) ?_
  refine .cons (.inr ⟨by decide, .inr (by decide)⟩) (.single 1)

/-- Every `p ≥ 1` admits a `HalvingChain` from `p` down to `1` of length at most `Nat.log 2 p + 1`
(at most `Nat.log 2 p` halving steps), establishing the `O(log p)` depth bound for the Wheatstone
halving tree. -/
theorem halving_depth_le_log : ∀ {p : ℕ}, 1 ≤ p →
    ∃ l : List ℕ, l.head? = some p ∧ l.getLast? = some 1 ∧ HalvingChain l ∧
      l.length ≤ Nat.log 2 p + 1 ∧ l.length - 1 ≤ Nat.log 2 p
  | 0, hp => absurd hp (by omega)
  | 1, _ => ⟨[1], rfl, rfl, .single 1, by simp, by simp⟩
  | p + 2, _ => by
    let q := (p + 2) / 2
    have hq_pos : 1 ≤ q := by omega
    have hq_lt : q < p + 2 := by omega
    obtain ⟨l', hhead, hlast, hchain, hlen, hstep_len⟩ := halving_depth_le_log hq_pos
    cases l' with
    | nil => simp at hhead
    | cons x rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hlog_pos : 1 ≤ Nat.log 2 (p + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
      have hlog_div : Nat.log 2 q = Nat.log 2 (p + 2) - 1 := Nat.log_div_base 2 (p + 2)
      refine ⟨(p + 2) :: q :: rest, rfl, ?_, .cons (halvingStep_div_two (p + 2)) hchain,
        ?_, ?_⟩
      · simpa [List.getLast?_cons_cons] using hlast
      · simp only [List.length_cons] at hlen ⊢; omega
      · simp only [List.length_cons] at hstep_len ⊢; omega
decreasing_by exact hq_lt

/-- Explicit contrast between `O(log p)` Wheatstone generation depth and the `4 ^ k` lower bound on
Wheatstone bridge component count: for `p = 2 ^ k`, there is a halving chain to `1` with `k`
halving steps (`k + 1 ≤ Nat.log 2 (2 ^ k) + 1`), yet any `k`-generation `Z_b`-halving circuit
`c` (such as `halvingPow2Circuit k` realizing `X ^ (2 ^ k)`) satisfies `4 ^ k ≤ c.count`, and no
log-linear bound `C * 2 ^ k * (Nat.log 2 (2 ^ k) + 1)` holds uniformly. -/
theorem halving_depth_vs_pow_four_count (k : ℕ) :
    (∃ l : List ℕ, l.head? = some (2 ^ k) ∧ l.getLast? = some 1 ∧ HalvingChain l ∧
        l.length - 1 ≤ Nat.log 2 (2 ^ k)) ∧
      (∀ c : LCRCircuit ℝ, IsZbHalvingTree k c → (2 ^ k) ^ 2 ≤ c.count ∧ 4 ^ k ≤ c.count) ∧
      (∀ C : ℕ, ∃ m : ℕ,
        C * (2 ^ m) * (Nat.log 2 (2 ^ m) + 1) < (halvingPow2Circuit m).count) := by
  refine ⟨?_, fun c hc ↦ ?_, fun C ↦ ?_⟩
  · obtain ⟨l, hh, hl, hc, _, hstep⟩ := halving_depth_le_log (Nat.one_le_two_pow (n := k))
    exact ⟨l, hh, hl, hc, hstep⟩
  · exact ⟨sq_two_pow_le_count_of_isZbHalvingTree hc, pow_four_le_count_of_isZbHalvingTree hc⟩
  · obtain ⟨m, _, _, _, _, hm⟩ := halvingPow2Circuit_refutes_logLinear_bound C
    exact ⟨m, hm⟩

end HalvingTrees

/-! ### True Linear $O(\max(N, M))$ Series-Parallel Synthesis via Euclidean Division -/

section EuclideanLinearSynthesis

private lemma mod_natDegree_lt {p q : ℝ[X]} (hq : q ≠ 0) (hmod : p % q ≠ 0) :
    (p % q).natDegree < q.natDegree :=
  Polynomial.natDegree_lt_natDegree hmod (Polynomial.degree_mod_lt p hq)

private lemma div_ne_zero_of_natDegree_lt {r q : ℝ[X]} (hr : r ≠ 0)
    (hlt : r.natDegree < q.natDegree) : q / r ≠ 0 := by
  intro hQ
  have hmod : q % r = q := by
    simpa only [hQ, mul_zero, zero_add] using EuclideanDomain.div_add_mod q r
  have hq0 : q ≠ 0 := by intro h; simp [h] at hlt
  have hlt_deg := Polynomial.degree_mod_lt q hr
  rw [hmod, Polynomial.degree_eq_natDegree hq0, Polynomial.degree_eq_natDegree hr] at hlt_deg
  exact not_lt_of_ge (Nat.cast_le.mpr hlt.le) hlt_deg

private lemma natDegree_add_div_eq {p q : ℝ[X]} (hq : q ≠ 0) (hQ : p / q ≠ 0) :
    p.natDegree = q.natDegree + (p / q).natDegree := by
  have hdeg_r : (p % q).degree < (q * (p / q)).degree := by
    refine (Polynomial.degree_mod_lt p hq).trans_le ?_
    rw [Polynomial.degree_mul]
    exact le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hQ)
  have hdeg_p : p.degree = q.degree + (p / q).degree := by
    conv_lhs => rw [← EuclideanDomain.div_add_mod p q]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_r, Polynomial.degree_mul]
  have hp0 : p ≠ 0 := by
    intro h; subst h; rw [Polynomial.degree_zero] at hdeg_p
    exact absurd hdeg_p.symm (WithBot.add_ne_bot.mpr
      ⟨Polynomial.degree_ne_bot.mpr hq, Polynomial.degree_ne_bot.mpr hQ⟩)
  rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hq,
    Polynomial.degree_eq_natDegree hQ, ← Nat.cast_add] at hdeg_p
  exact Nat.cast_injective hdeg_p

private noncomputable def euclideanProperAux (r q : ℝ[X]) (hr : r ≠ 0)
    (hlt : r.natDegree < q.natDegree) :
    { c : LCRCircuit ℝ // c.IsSeriesParallel ∧ c.IsInvertible ∧
      c.impedance = algebraMap ℝ[X] (RatFunc ℝ) r / algebraMap ℝ[X] (RatFunc ℝ) q ∧
      c.count ≤ 6 * q.natDegree } := by
  let Q := q / r
  let r' := q % r
  have hq0 : q ≠ 0 := by intro h; simp [h] at hlt
  have hQ0 : Q ≠ 0 := div_ne_zero_of_natDegree_lt hr hlt
  have hdeg_eq : q.natDegree = r.natDegree + Q.natDegree := natDegree_add_div_eq hr hQ0
  have hQ_pos : 1 ≤ Q.natDegree := by omega
  let cQ := polySeriesParallelCircuit Q
  have hQ_sp : cQ.IsSeriesParallel := polySeriesParallelCircuit_isSeriesParallel Q
  have hQ_inv : cQ.IsInvertible := polySeriesParallelCircuit_isInvertible hQ0
  have hQ_imp : cQ.impedance = algebraMap ℝ[X] (RatFunc ℝ) Q :=
    polySeriesParallelCircuit_impedance Q
  have hQ_cnt : cQ.count ≤ 6 * Q.natDegree := polySeriesParallelCircuit_count_le_of_pos hQ_pos
  have hrC : algebraMap ℝ[X] (RatFunc ℝ) r ≠ 0 := RatFunc.algebraMap_ne_zero hr
  have hqC : algebraMap ℝ[X] (RatFunc ℝ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  have hQC : algebraMap ℝ[X] (RatFunc ℝ) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ0
  by_cases hr'0 : r' = 0
  · have hq_mul : q = r * Q := by
      simpa only [Q, r', hr'0, add_zero] using (EuclideanDomain.div_add_mod q r).symm
    have hd := LCRCircuit.dual_impedance cQ hQ_sp hQ_inv
    refine ⟨cQ.dual hQ_sp hQ_inv, hd.2.1, hd.2.2, ?_, ?_⟩
    · rw [hd.1, hQ_imp, hq_mul, map_mul]
      field_simp [hrC, hQC]
    · rw [LCRCircuit.dual_count]; omega
  · have hr'_lt : r'.natDegree < r.natDegree := mod_natDegree_lt hr hr'0
    let cRec := euclideanProperAux r' r hr'0 hr'_lt
    let cMid := cQ.series cRec.1
    have hcMid_sp : cMid.IsSeriesParallel :=
      (LCRCircuit.isSeriesParallel_series cQ cRec.1).mpr ⟨hQ_sp, cRec.2.1⟩
    have hsplit : algebraMap ℝ[X] (RatFunc ℝ) q =
        algebraMap ℝ[X] (RatFunc ℝ) r * algebraMap ℝ[X] (RatFunc ℝ) Q +
          algebraMap ℝ[X] (RatFunc ℝ) r' := by
      rw [← map_mul, ← map_add, EuclideanDomain.div_add_mod q r]
    have hcMid_imp : cMid.impedance =
        algebraMap ℝ[X] (RatFunc ℝ) q / algebraMap ℝ[X] (RatFunc ℝ) r := by
      simp only [cMid, LCRCircuit.impedance_series, hQ_imp, cRec.2.2.2.1]
      rw [hsplit]
      field_simp [hrC]
    have hcMid_ne : cQ.impedance + cRec.1.impedance ≠ 0 := by
      rw [← LCRCircuit.impedance_series, hcMid_imp]
      exact div_ne_zero hqC hrC
    have hcMid_inv : cMid.IsInvertible :=
      (LCRCircuit.isInvertible_series cQ cRec.1).mpr ⟨hQ_inv, cRec.2.2.1, hcMid_ne⟩
    have hd := LCRCircuit.dual_impedance cMid hcMid_sp hcMid_inv
    refine ⟨cMid.dual hcMid_sp hcMid_inv, hd.2.1, hd.2.2, ?_, ?_⟩
    · rw [hd.1, hcMid_imp, inv_div]
    · rw [LCRCircuit.dual_count]
      simp only [cMid, LCRCircuit.count_series]
      have hrec_cnt := cRec.2.2.2.2
      omega
termination_by r.natDegree

/-- Purely series-parallel continued-fraction realization of a strictly proper rational function
`r / q` (`r ≠ 0`, `r.natDegree < q.natDegree`), using at most `6 * q.natDegree` components. -/
noncomputable def euclideanProper (r q : ℝ[X]) (hr : r ≠ 0) (hlt : r.natDegree < q.natDegree) :
    LCRCircuit ℝ :=
  (euclideanProperAux r q hr hlt).1

/-- Every `euclideanProper` circuit is series-parallel. -/
theorem euclideanProper_isSeriesParallel (r q : ℝ[X]) (hr : r ≠ 0)
    (hlt : r.natDegree < q.natDegree) : (euclideanProper r q hr hlt).IsSeriesParallel :=
  (euclideanProperAux r q hr hlt).2.1

/-- Every `euclideanProper` circuit is invertible. -/
theorem euclideanProper_isInvertible (r q : ℝ[X]) (hr : r ≠ 0)
    (hlt : r.natDegree < q.natDegree) : (euclideanProper r q hr hlt).IsInvertible :=
  (euclideanProperAux r q hr hlt).2.2.1

/-- Every `euclideanProper` circuit satisfies `ParallelNonzero`. -/
theorem euclideanProper_parallelNonzero (r q : ℝ[X]) (hr : r ≠ 0)
    (hlt : r.natDegree < q.natDegree) : (euclideanProper r q hr hlt).ParallelNonzero :=
  (euclideanProper_isInvertible r q hr hlt).parallelNonzero

/-- `euclideanProper r q` realizes `algebraMap r / algebraMap q`. -/
theorem euclideanProper_impedance (r q : ℝ[X]) (hr : r ≠ 0)
    (hlt : r.natDegree < q.natDegree) :
    (euclideanProper r q hr hlt).impedance =
      algebraMap ℝ[X] (RatFunc ℝ) r / algebraMap ℝ[X] (RatFunc ℝ) q :=
  (euclideanProperAux r q hr hlt).2.2.2.1

/-- Component count of `euclideanProper r q` is at most `6 * q.natDegree`. -/
theorem euclideanProper_count_le (r q : ℝ[X]) (hr : r ≠ 0)
    (hlt : r.natDegree < q.natDegree) :
    (euclideanProper r q hr hlt).count ≤ 6 * q.natDegree :=
  (euclideanProperAux r q hr hlt).2.2.2.2

/-- Purely series-parallel LCR realization of an arbitrary rational function `p / q` via polynomial
Euclidean division and `euclideanProper`, using at most `6 * max p.natDegree q.natDegree + 1`
components. -/
noncomputable def euclideanRatCircuit (p q : ℝ[X]) : LCRCircuit ℝ := by
  classical
  exact if _hp : p = 0 then .elem (.resistor 0)
  else if hq : q = 0 then .elem (.resistor 0)
  else if _hr : p % q = 0 then polySeriesParallelCircuit (p / q)
  else if _hQ : p / q = 0 then euclideanProper (p % q) q _hr (mod_natDegree_lt hq _hr)
  else (polySeriesParallelCircuit (p / q)).series
    (euclideanProper (p % q) q _hr (mod_natDegree_lt hq _hr))

private lemma euclideanRatCircuit_spec (p q : ℝ[X]) :
    (euclideanRatCircuit p q).IsSeriesParallel ∧
      (euclideanRatCircuit p q).ParallelNonzero ∧
      (p ≠ 0 → q ≠ 0 → (euclideanRatCircuit p q).IsInvertible) ∧
      (euclideanRatCircuit p q).impedance =
        algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q ∧
      (euclideanRatCircuit p q).count ≤ 6 * max p.natDegree q.natDegree + 1 := by
  classical
  by_cases hp : p = 0
  · have hdef : euclideanRatCircuit p q = .elem (.resistor 0) := by
      simp [euclideanRatCircuit, hp]
    rw [hdef]; refine ⟨by simp, by simp, fun h _ ↦ absurd hp h, by simp [hp], by simp⟩
  · by_cases hq : q = 0
    · have hdef : euclideanRatCircuit p q = .elem (.resistor 0) := by
        simp [euclideanRatCircuit, hp, hq]
      rw [hdef]; refine ⟨by simp, by simp, fun _ h ↦ absurd hq h, by simp [hq], by simp⟩
    · have hpC : algebraMap ℝ[X] (RatFunc ℝ) p ≠ 0 := RatFunc.algebraMap_ne_zero hp
      have hqC : algebraMap ℝ[X] (RatFunc ℝ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
      by_cases hr : p % q = 0
      · have hdef : euclideanRatCircuit p q = polySeriesParallelCircuit (p / q) := by
          simp [euclideanRatCircuit, hp, hq, hr]
        have hp_mul : p = q * (p / q) := by
          simpa only [hr, add_zero] using (EuclideanDomain.div_add_mod p q).symm
        have hQ0 : p / q ≠ 0 := fun h0 ↦ hp (by simpa [h0] using hp_mul)
        have hdeg : (p / q).natDegree ≤ p.natDegree := by
          have := natDegree_add_div_eq hq hQ0; omega
        rw [hdef]
        refine ⟨polySeriesParallelCircuit_isSeriesParallel _,
          polySeriesParallelCircuit_parallelNonzero _,
          fun _ _ ↦ polySeriesParallelCircuit_isInvertible hQ0, ?_, ?_⟩
        · rw [polySeriesParallelCircuit_impedance]; conv_rhs => rw [hp_mul]
          rw [map_mul, mul_div_cancel_left₀ _ hqC]
        · exact (polySeriesParallelCircuit_count_le (p / q)).trans
            (by have := le_max_left p.natDegree q.natDegree; omega)
      · have hlt := mod_natDegree_lt hq hr
        by_cases hQ : p / q = 0
        · have hdef : euclideanRatCircuit p q = euclideanProper (p % q) q hr hlt := by
            simp [euclideanRatCircuit, hp, hq, hr, hQ]
          have hp_eq : p = p % q := by
            simpa only [hQ, mul_zero, zero_add] using (EuclideanDomain.div_add_mod p q).symm
          rw [hdef]
          refine ⟨euclideanProper_isSeriesParallel _ _ _ _,
            euclideanProper_parallelNonzero _ _ _ _,
            fun _ _ ↦ euclideanProper_isInvertible _ _ _ _, ?_, ?_⟩
          · rw [euclideanProper_impedance, ← hp_eq]
          · exact (euclideanProper_count_le _ _ _ _).trans
              (by have := le_max_right p.natDegree q.natDegree; omega)
        · have hdef : euclideanRatCircuit p q =
              (polySeriesParallelCircuit (p / q)).series (euclideanProper (p % q) q hr hlt) := by
            simp [euclideanRatCircuit, hp, hq, hr, hQ]
          have hsplit : algebraMap ℝ[X] (RatFunc ℝ) p =
              algebraMap ℝ[X] (RatFunc ℝ) q * algebraMap ℝ[X] (RatFunc ℝ) (p / q) +
                algebraMap ℝ[X] (RatFunc ℝ) (p % q) := by
            rw [← map_mul, ← map_add, EuclideanDomain.div_add_mod p q]
          have himp : (euclideanRatCircuit p q).impedance =
              algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q := by
            rw [hdef, LCRCircuit.impedance_series, polySeriesParallelCircuit_impedance,
              euclideanProper_impedance, hsplit]
            field_simp [hqC]
          have hsp : (euclideanRatCircuit p q).IsSeriesParallel := by
            rw [hdef, LCRCircuit.isSeriesParallel_series]
            exact ⟨polySeriesParallelCircuit_isSeriesParallel _,
              euclideanProper_isSeriesParallel _ _ _ _⟩
          have hpn : (euclideanRatCircuit p q).ParallelNonzero := by
            rw [hdef, LCRCircuit.parallelNonzero_series]
            exact ⟨polySeriesParallelCircuit_parallelNonzero _,
              euclideanProper_parallelNonzero _ _ _ _⟩
          have hinv : (euclideanRatCircuit p q).IsInvertible := by
            rw [hdef, LCRCircuit.isInvertible_series]
            refine ⟨polySeriesParallelCircuit_isInvertible hQ,
              euclideanProper_isInvertible _ _ _ _, ?_⟩
            rw [← LCRCircuit.impedance_series, ← hdef, himp]
            exact div_ne_zero hpC hqC
          have hcnt : (euclideanRatCircuit p q).count ≤ 6 * max p.natDegree q.natDegree + 1 := by
            have hdeg : p.natDegree = q.natDegree + (p / q).natDegree := natDegree_add_div_eq hq hQ
            rw [hdef, LCRCircuit.count_series]
            have h1 := polySeriesParallelCircuit_count_le (p / q)
            have h2 := euclideanProper_count_le (p % q) q hr hlt
            have hmax := le_max_left p.natDegree q.natDegree
            omega
          exact ⟨hsp, hpn, fun _ _ ↦ hinv, himp, hcnt⟩

/-- Every `euclideanRatCircuit` is series-parallel. -/
theorem euclideanRatCircuit_isSeriesParallel (p q : ℝ[X]) :
    (euclideanRatCircuit p q).IsSeriesParallel := (euclideanRatCircuit_spec p q).1

/-- Every `euclideanRatCircuit` satisfies `ParallelNonzero`. -/
theorem euclideanRatCircuit_parallelNonzero (p q : ℝ[X]) :
    (euclideanRatCircuit p q).ParallelNonzero := (euclideanRatCircuit_spec p q).2.1

/-- `euclideanRatCircuit p q` is invertible whenever `p ≠ 0` and `q ≠ 0`. -/
theorem euclideanRatCircuit_isInvertible {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (euclideanRatCircuit p q).IsInvertible := (euclideanRatCircuit_spec p q).2.2.1 hp hq

/-- `euclideanRatCircuit p q` realizes `algebraMap p / algebraMap q`. -/
theorem euclideanRatCircuit_impedance (p q : ℝ[X]) :
    (euclideanRatCircuit p q).impedance =
      algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q :=
  (euclideanRatCircuit_spec p q).2.2.2.1

/-- Component count of `euclideanRatCircuit p q` is at most `6 * max p.natDegree q.natDegree + 1`.
-/
theorem euclideanRatCircuit_count_le (p q : ℝ[X]) :
    (euclideanRatCircuit p q).count ≤ 6 * max p.natDegree q.natDegree + 1 :=
  (euclideanRatCircuit_spec p q).2.2.2.2

/-- **True Linear $O(\max(N, M))$ Series-Parallel Realization Theorem.** Every rational function
`f : RatFunc ℝ` (regardless of repeated roots in numerator or denominator) is realized by a purely
series-parallel `LCRCircuit ℝ` (with zero Wheatstone bridges) and a concrete finite
`LCRNetwork (Fin nV) (Fin c.count) ℝ` having at most `6 * max f.num.natDegree f.denom.natDegree + 1`
(and hence at most `6 * (f.num.natDegree + f.denom.natDegree) + 1`) components. -/
theorem arbitrary_ratFunc_linear_seriesParallel (f : RatFunc ℝ) :
    ∃ c : LCRCircuit ℝ, c.IsSeriesParallel ∧ c.ParallelNonzero ∧
      (f ≠ 0 → c.IsInvertible) ∧ c.impedance = f ∧
      c.count ≤ 6 * max f.num.natDegree f.denom.natDegree + 1 ∧
      c.count ≤ 6 * (f.num.natDegree + f.denom.natDegree) + 1 ∧
      ∃ (nV : ℕ) (N : LCRNetwork (Fin nV) (Fin c.count) ℝ), N.HasImpedance f := by
  let c := euclideanRatCircuit f.num f.denom
  have hsp := euclideanRatCircuit_isSeriesParallel f.num f.denom
  have hpn := euclideanRatCircuit_parallelNonzero f.num f.denom
  have himp : c.impedance = f :=
    (euclideanRatCircuit_impedance f.num f.denom).trans (RatFunc.num_div_denom f)
  have hcnt1 := euclideanRatCircuit_count_le f.num f.denom
  have hcnt2 : c.count ≤ 6 * (f.num.natDegree + f.denom.natDegree) + 1 := by
    dsimp only [c]
    have := max_le (Nat.le_add_right f.num.natDegree f.denom.natDegree)
      (Nat.le_add_left f.denom.natDegree f.num.natDegree)
    omega
  obtain ⟨nV, N, hN⟩ := LCRCircuit.exists_fin_lcrNetwork_of_isSeriesParallel hpn hsp
  exact ⟨c, hsp, hpn, fun hf ↦ euclideanRatCircuit_isInvertible (RatFunc.num_ne_zero hf)
    (RatFunc.denom_ne_zero f), himp, hcnt1, hcnt2, nV, N, himp ▸ hN⟩

end EuclideanLinearSynthesis

end Papers.arxiv_2609_06047
