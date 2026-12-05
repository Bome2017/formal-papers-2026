module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dudley Stark, "Poisson approximations of
   the number of fixed points in random multiset permutations", arXiv:2608.00710,
   https://arxiv.org/abs/2608.00710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2608_00710.MultisetPerm

import PaperLib.Combinatorics.Derangements.Analytic
import Mathlib.RingTheory.MvPowerSeries.Substitution
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Derangements, Total Variation Distance, and Generating Functions

Formalization of Section 1 of Dudley Stark, *Poisson approximations of the number of fixed points
in random multiset permutations* (`arXiv:2608.00710`):

1. **Ordinary derangements inclusion--exclusion**: specialization to
   `MultisetPerm.derangementCount (fun _ : Fin n ↦ 1)` and `n = 3` counterexamples to the
   printed `1 / j` sum.
2. **Total variation distance on `ℕ`**: event-supremum and $\ell^1$ singleton-sum characterizations
   of `tvDist μ₁ μ₂ / 2` for probability measures on `ℕ`.
3. **Ordinary permutation super-exponential Poisson rate**: point masses of
   `Equiv.Perm.fixedPointCount` under uniform sampling on `Equiv.Perm (Fin n)`, exact `[0, 1]`
   integral remainder formula, `tvDist / 2 ~ 2 ^ n / (n + 1)!`, and transport to
   `MultisetPerm (fun _ : Fin n ↦ 1)`.
4. **Multiset inclusion--exclusion**: alternating binomial-multinomial formula for
   `MultisetPerm.derangementCount a`.
5. **Stanley's multivariate generating function**: formal power series `derangementPowerSeriesInt`
   and `derangementPowerSeries` and Stanley's generating identity `(stanex)`.

## Main declarations

- `Papers.arxiv_2608_00710.MultisetPerm.derangementCount_ones_eq_factorial_mul_altSum_real`,
  `Papers.arxiv_2608_00710.printed_incexc_standard_three_eq`,
  `Papers.arxiv_2608_00710.printed_incexc_standard_three_ne_numDerangements`,
  `Papers.arxiv_2608_00710.printed_incexc_totalized_three_eq`,
  `Papers.arxiv_2608_00710.printed_incexc_totalized_three_ne_numDerangements`.
- `Papers.arxiv_2608_00710.tvDist_div_two_eq_iSup_abs_measureReal`,
  `Papers.arxiv_2608_00710.tvDist_div_two_eq_half_tsum_singleton`,
  `Papers.arxiv_2608_00710.iSup_abs_measureReal_eq_half_tsum_singleton`.
- `Papers.arxiv_2608_00710.instMeasurableSpacePermFin`,
  `Papers.arxiv_2608_00710.instDiscreteMeasurableSpacePermFin`,
  `Papers.arxiv_2608_00710.isProbabilityMeasure_uniformOn_perm`,
  `Papers.arxiv_2608_00710.isProbabilityMeasure_map_fixedPointCount_uniformOn_perm`,
  `Papers.arxiv_2608_00710.map_fixedPointCount_uniformOn_perm_real_singleton`,
  `Papers.arxiv_2608_00710.sum_abs_map_fixedPointCount_sub_poissonMeasure_one`,
  `Papers.arxiv_2608_00710.tendsto_tvDist_perm_fixedPointCount_poissonMeasure_one`,
  `Papers.arxiv_2608_00710.isEquivalent_tvDist_perm_fixedPointCount_poissonMeasure_one`,
  `Papers.arxiv_2608_00710.map_fixedPointCount_uniformOn_multisetPerm_ones`,
  `Papers.arxiv_2608_00710.tendsto_tvDist_multisetPerm_ones_fixedPointCount_poissonMeasure_one`,
  `Papers.arxiv_2608_00710.isEquivalent_tvDist_multisetPerm_ones_fixedPointCount`.
- `Papers.arxiv_2608_00710.derangementCount_eq_sum_piFinset`.
- `Papers.arxiv_2608_00710.derangementPowerSeriesInt`,
  `Papers.arxiv_2608_00710.derangementPowerSeriesInt_def`,
  `Papers.arxiv_2608_00710.derangementPowerSeriesInt_coeff`,
  `Papers.arxiv_2608_00710.derangementPowerSeries`,
  `Papers.arxiv_2608_00710.derangementPowerSeries_def`,
  `Papers.arxiv_2608_00710.derangementPowerSeries_coeff`,
  `Papers.arxiv_2608_00710.derangementPowerSeriesInt_mul_eq_one`,
  `Papers.arxiv_2608_00710.derangementPowerSeries_mul_eq_one`,
  `Papers.arxiv_2608_00710.derangementPowerSeries_eq_inv`.

## Source correspondence

- `multiset_fixed-f2.tex` (`arXiv:2608.00710`):
  - Eq. `\label{incexc}` (`lines 213–218`):
    `Nat.numDerangements_eq_factorial_mul_altSum_real`,
    `Papers.arxiv_2608_00710.MultisetPerm.derangementCount_ones_eq_factorial_mul_altSum_real`.
  - Total variation distance (`lines 224–231`):
    `Papers.arxiv_2608_00710.tvDist_div_two_eq_iSup_abs_measureReal`,
    `Papers.arxiv_2608_00710.tvDist_div_two_eq_half_tsum_singleton`,
    `Papers.arxiv_2608_00710.iSup_abs_measureReal_eq_half_tsum_singleton`.
  - Eq. `\label{fast}` (`lines 237–241`):
    `Papers.arxiv_2608_00710.map_fixedPointCount_uniformOn_perm_real_singleton`,
    `Papers.arxiv_2608_00710.sum_abs_map_fixedPointCount_sub_poissonMeasure_one`,
    `Papers.arxiv_2608_00710.tendsto_tvDist_perm_fixedPointCount_poissonMeasure_one`,
    `Papers.arxiv_2608_00710.isEquivalent_tvDist_perm_fixedPointCount_poissonMeasure_one`,
    `Papers.arxiv_2608_00710.tendsto_tvDist_multisetPerm_ones_fixedPointCount_poissonMeasure_one`,
    `Papers.arxiv_2608_00710.isEquivalent_tvDist_multisetPerm_ones_fixedPointCount`.
  - Eq. `\label{stanex}` (`lines 266–271`):
    `Papers.arxiv_2608_00710.derangementPowerSeries`,
    `Papers.arxiv_2608_00710.derangementPowerSeries_eq_inv`,
    `Papers.arxiv_2608_00710.derangementPowerSeries_mul_eq_one`,
    `Papers.arxiv_2608_00710.derangementPowerSeriesInt_mul_eq_one`.
  - Multiset inclusion--exclusion (`lines 274–278`):
    `Papers.arxiv_2608_00710.derangementCount_eq_sum_piFinset`.

## Formalization Notes

- **Equation `\label{incexc}` (lines 215–218, `arXiv:2608.00710`)**: The printed sum omits the
  factorial in the denominator (`(-1)^j / j` in place of `(-1)^j / j!`). At `n = 3`, this
  yields `1` (under `0! = 1` at `j = 0`) or `-5` (under totalized `1 / 0 = 0`), whereas
  `D(3) = 2` (`Papers.arxiv_2608_00710.printed_incexc_standard_three_ne_numDerangements`,
  `Papers.arxiv_2608_00710.printed_incexc_totalized_three_ne_numDerangements`); we formalize the
  standard formula with `j!` in the denominator.
- Minor notational slips on lines 228 (`A \in \mathbb{Z}^+` for `A \subseteq \mathbb{Z}_+`),
  271 (`[n]` for `[k]`), and 277 (`\sum_{i=0}^k` for `\sum_{i=1}^k`) are formalized in their
  intended mathematical form.
-/

@[expose] public section

namespace Papers.arxiv_2608_00710

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

section OrdinaryIncexc

/-- Corrected inclusion--exclusion identity for ordinary derangements as a specialization of
`MultisetPerm.derangementCount` to multiplicity tuple `(1, ..., 1)`. -/
theorem MultisetPerm.derangementCount_ones_eq_factorial_mul_altSum_real (n : ℕ) :
    (MultisetPerm.derangementCount (fun _ : Fin n ↦ 1) : ℝ) =
      (n.factorial : ℝ) * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [MultisetPerm.derangementCount_ones, Nat.numDerangements_eq_factorial_mul_altSum_real]

/-- Under the standard convention that `j = 0` contributes `1 = 1 / 0!`, the literal printed sum
with `1 / j` for `j ≥ 1` evaluates to `1` at `n = 3`. -/
theorem printed_incexc_standard_three_eq :
    (Nat.factorial 3 : ℝ) * (1 + ∑ j ∈ Finset.Icc (1 : ℕ) 3, (-1 : ℝ) ^ j / (j : ℝ)) = 1 := by
  norm_num [Finset.sum_Icc_succ_top]

/-- Disproof of the literal printed `1 / j` formula at `n = 3` under the `0! = 1` reading at
`j = 0` (`1 ≠ 2 = D(3)`). -/
theorem printed_incexc_standard_three_ne_numDerangements :
    (Nat.factorial 3 : ℝ) * (1 + ∑ j ∈ Finset.Icc (1 : ℕ) 3, (-1 : ℝ) ^ j / (j : ℝ)) ≠
      (numDerangements 3 : ℝ) := by
  rw [printed_incexc_standard_three_eq]
  have hd : (numDerangements 3 : ℝ) = 2 := by norm_num [numDerangements_add_two]
  rw [hd]; norm_num

/-- Under totalized division `1 / 0 = 0`, the literal printed sum `n! ∑_{j=0}^n (-1)^j / j`
evaluates to `-5` at `n = 3`. -/
theorem printed_incexc_totalized_three_eq :
    (Nat.factorial 3 : ℝ) * ∑ j ∈ Finset.range 4, (-1 : ℝ) ^ j / (j : ℝ) = -5 := by
  norm_num [Finset.sum_range_succ]

/-- Disproof of the literal printed `1 / j` formula at `n = 3` under totalized `1 / 0 = 0`
(`-5 ≠ 2 = D(3)`). -/
theorem printed_incexc_totalized_three_ne_numDerangements :
    (Nat.factorial 3 : ℝ) * ∑ j ∈ Finset.range 4, (-1 : ℝ) ^ j / (j : ℝ) ≠
      (numDerangements 3 : ℝ) := by
  rw [printed_incexc_totalized_three_eq]
  have hd : (numDerangements 3 : ℝ) = 2 := by norm_num [numDerangements_add_two]
  rw [hd]; norm_num

end OrdinaryIncexc

section TotalVariationNat

private lemma measureReal_sub_le_tvDist_div_two
    (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (A : Set ℕ) :
    μ₁.real A - μ₂.real A ≤ tvDist μ₁ μ₂ / 2 := by
  have hsup : μ₁ A - μ₂ A ≤ ⨆ (B : Set ℕ) (_ : MeasurableSet B), μ₁ B - μ₂ B :=
    le_iSup₂ (f := fun (B : Set ℕ) (_ : MeasurableSet B) ↦ μ₁ B - μ₂ B) A
      MeasurableSet.of_discrete
  have hmul : 2 * (μ₁ A - μ₂ A) ≤ etvDist μ₁ μ₂ := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp : μ₁ Set.univ = μ₂ Set.univ)]
    exact mul_le_mul_right hsup 2
  have hreal : 2 * (μ₁ A - μ₂ A).toReal ≤ tvDist μ₁ μ₂ := by
    have hto := ENNReal.toReal_mono (etvDist_ne_top μ₁ μ₂) hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ofReal_tvDist μ₁ μ₂,
      ENNReal.toReal_ofReal tvDist_nonneg] at hto
    exact hto
  have hle_toReal : μ₁.real A - μ₂.real A ≤ (μ₁ A - μ₂ A).toReal := by
    by_cases hcmp : μ₂ A ≤ μ₁ A
    · rw [ENNReal.toReal_sub_of_le hcmp (measure_ne_top μ₁ A)]; rfl
    · exact le_trans (sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top μ₂ A)
        (le_of_not_ge hcmp))) ENNReal.toReal_nonneg
  linarith

/-- Total variation distance (normalized to `[0, 1]`) between probability measures on `ℕ` equals
the supremum over subsets `A : Set ℕ` of `|μ₁.real A - μ₂.real A|`. -/
theorem tvDist_div_two_eq_iSup_abs_measureReal
    (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist μ₁ μ₂ / 2 = ⨆ A : Set ℕ, |μ₁.real A - μ₂.real A| := by
  have hbdd : BddAbove (Set.range fun A : Set ℕ ↦ |μ₁.real A - μ₂.real A|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨A, rfl⟩
    have h1 : 0 ≤ μ₁.real A ∧ μ₁.real A ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have h2 : 0 ≤ μ₂.real A ∧ μ₂.real A ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  apply le_antisymm
  · set S : ℝ := ⨆ A : Set ℕ, |μ₁.real A - μ₂.real A|
    have hS0 : 0 ≤ S := by simpa using le_ciSup hbdd ∅
    have hev : ∀ A : Set ℕ, MeasurableSet A → μ₁ A ≤ μ₂ A + ENNReal.ofReal S := fun A _ ↦ by
      have hA : μ₁.real A - μ₂.real A ≤ S := le_trans (le_abs_self _) (le_ciSup hbdd A)
      calc
        μ₁ A = ENNReal.ofReal (μ₁.real A) := (ofReal_measureReal (measure_ne_top μ₁ A)).symm
        _ ≤ ENNReal.ofReal (μ₂.real A + S) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = μ₂ A + ENNReal.ofReal S := by
          rw [ENNReal.ofReal_add measureReal_nonneg hS0, ofReal_measureReal (measure_ne_top μ₂ A)]
    have hetv : etvDist μ₁ μ₂ ≤ 2 * ENNReal.ofReal S :=
      (etvDist_le_two_mul_iff (by simp : μ₁ Set.univ = μ₂ Set.univ)).mpr hev
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hetv
    rw [← ofReal_tvDist μ₁ μ₂, ENNReal.toReal_ofReal tvDist_nonneg, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hS0] at hle
    linarith
  · refine ciSup_le fun A ↦ abs_sub_le_iff.mpr ⟨measureReal_sub_le_tvDist_div_two μ₁ μ₂ A, ?_⟩
    have hc := measureReal_sub_le_tvDist_div_two μ₁ μ₂ Aᶜ
    rw [measureReal_compl MeasurableSet.of_discrete, measureReal_compl MeasurableSet.of_discrete,
      probReal_univ, probReal_univ] at hc
    linarith

/-- Total variation distance (normalized to `[0, 1]`) between probability measures on `ℕ` equals
`(1 / 2) * ∑' j : ℕ, |μ₁.real {j} - μ₂.real {j}|`. -/
theorem tvDist_div_two_eq_half_tsum_singleton
    (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist μ₁ μ₂ / 2 = (1 / 2 : ℝ) * ∑' j : ℕ, |μ₁.real {j} - μ₂.real {j}| := by
  rw [tvDist_eq_tsum_abs_singleton]; ring

/-- Equivalence between the event-supremum and $\ell^1$ singleton-sum formulations of total
variation distance for probability measures on `ℕ`. -/
theorem iSup_abs_measureReal_eq_half_tsum_singleton
    (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ⨆ A : Set ℕ, |μ₁.real A - μ₂.real A| =
      (1 / 2 : ℝ) * ∑' j : ℕ, |μ₁.real {j} - μ₂.real {j}| := by
  rw [← tvDist_div_two_eq_iSup_abs_measureReal, tvDist_div_two_eq_half_tsum_singleton]

end TotalVariationNat

section OrdinaryPermFastRate

/-- Canonical discrete measurable space on `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) :=
  ⊤

/-- `Equiv.Perm (Fin n)` is a discrete measurable space. -/
scoped instance instDiscreteMeasurableSpacePermFin (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

/-- The uniform measure on `Equiv.Perm (Fin n)` is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_perm (n : ℕ) :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) :=
  instIsProbabilityMeasure_uniformOn_univ

/-- The pushforward of the uniform measure on `Equiv.Perm (Fin n)` by
`Equiv.Perm.fixedPointCount` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_map_fixedPointCount_uniformOn_perm (n : ℕ) :
    IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map Equiv.Perm.fixedPointCount) :=
  let _ := isProbabilityMeasure_uniformOn_perm n
  inferInstance

/-- Exact point masses of `Equiv.Perm.fixedPointCount` under uniform sampling on `Fin n`. -/
theorem map_fixedPointCount_uniformOn_perm_real_singleton (n j : ℕ) :
    ((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        Equiv.Perm.fixedPointCount).real {j} =
      if j ≤ n then (n.rencontreNumber j : ℝ) / (n.factorial : ℝ) else 0 := by
  rw [← Finset.coe_univ,
    Finset.measureReal_map_uniformOn_finset_apply _ _ (measurableSet_singleton j)]
  have hcard :
      (Finset.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount ∈ ({j} : Set ℕ))
          Finset.univ).card = n.rencontreNumber j := by
    rw [← Nat.card_rencontres_fin, Equiv.Perm.rencontres_def]
    congr 1
  have hcard' :
      ∀ dec : DecidablePred (fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount ∈ ({j} : Set ℕ)),
        (@Finset.filter _ _ dec Finset.univ).card = n.rencontreNumber j := fun dec ↦ by
    convert hcard
  rw [hcard', Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  split_ifs with hj
  · rfl
  · rw [Nat.rencontreNumber_eq_zero_of_lt (Nat.lt_of_not_ge hj), Nat.cast_zero, zero_div]

private lemma abs_fixedPointCount_sub_poisson_of_le (n j : ℕ) (hj : j ≤ n) :
    |((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        Equiv.Perm.fixedPointCount).real {j} -
      (poissonMeasure 1).real {j}| =
      ((n.choose j : ℝ) / ((n.factorial : ℝ) * Real.exp 1)) *
        ∫ t in (0 : ℝ)..1, Real.exp t * t ^ (n - j) := by
  rw [map_fixedPointCount_uniformOn_perm_real_singleton, ite_eq_left hj,
    Nat.rencontreNumber_eq_choose_mul_numDerangements, poissonMeasure_real_singleton]
  simp only [NNReal.coe_one, Real.exp_neg, one_pow, mul_one]
  have hfac :
      (n.choose j : ℝ) * ((n - j).factorial : ℝ) * (j.factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast (by rw [mul_right_comm]; exact Nat.choose_mul_factorial_mul_factorial hj)
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch0 : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have he0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hsub :
      (n.choose j * numDerangements (n - j) : ℕ) / (n.factorial : ℝ) -
        (Real.exp 1)⁻¹ / (j.factorial : ℝ) =
      -((n.choose j : ℝ) / (n.factorial : ℝ)) *
        (((n - j).factorial : ℝ) / Real.exp 1 - (numDerangements (n - j) : ℝ)) := by
    rw [Nat.cast_mul, ← hfac]; field_simp; ring
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, Real.exp t * t ^ (n - j) :=
    lt_trans (by positivity) (Nat.one_div_succ_lt_integral_exp_mul_pow_zero_one (n - j))
  rw [hsub, Nat.factorial_div_exp_sub_numDerangements_eq_pow_mul_integral (n - j), abs_mul,
    abs_neg, abs_of_nonneg (by positivity), abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (Real.exp_pos 1), abs_of_pos hint_pos]
  ring

/-- Exact unit-interval integral formula for the partial $\ell^1$ error up to `n` between the
fixed-point distribution of a uniform random permutation on `Fin n` and `poissonMeasure 1`. -/
theorem sum_abs_map_fixedPointCount_sub_poissonMeasure_one (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        |((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
            Equiv.Perm.fixedPointCount).real {j} -
          (poissonMeasure 1).real {j}| =
      (1 / ((n.factorial : ℝ) * Real.exp 1)) *
        ∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ n := by
  have hcongr :
      ∑ j ∈ Finset.range (n + 1),
          |((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
              Equiv.Perm.fixedPointCount).real {j} -
            (poissonMeasure 1).real {j}| =
        (1 / ((n.factorial : ℝ) * Real.exp 1)) *
          ∑ j ∈ Finset.range (n + 1),
            ∫ t in (0 : ℝ)..1, (n.choose j : ℝ) * (Real.exp t * t ^ (n - j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [abs_fixedPointCount_sub_poisson_of_le n j (Finset.mem_range_succ_iff.mp hj),
      intervalIntegral.integral_const_mul]
    ring
  rw [hcongr]
  congr 1
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hbin : (1 + t) ^ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ (n - j) := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, one_mul, mul_comm]
    rw [hbin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro j _
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (n.choose j : ℝ) * (Real.exp t * t ^ (n - j))).intervalIntegrable 0 1

private lemma tsum_poissonMeasure_one_add_le (n : ℕ) :
    (∑' i : ℕ, (poissonMeasure 1).real {i + (n + 1)}) ≤ 1 / ((n + 1).factorial : ℝ) := by
  have hterm (i : ℕ) : (poissonMeasure 1).real {i + (n + 1)} ≤
      (1 / ((n + 1).factorial : ℝ)) * (poissonMeasure 1).real {i} := by
    simp only [poissonMeasure_real_singleton, NNReal.coe_one, one_pow, mul_one]
    have hdvd : (n + 1).factorial * i.factorial ≤ (i + (n + 1)).factorial := by
      simpa [add_comm] using Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add (n + 1) i)
    have hle : ((n + 1).factorial : ℝ) * (i.factorial : ℝ) ≤ ((i + (n + 1)).factorial : ℝ) := by
      exact_mod_cast hdvd
    calc
      Real.exp (-1) / ((i + (n + 1)).factorial : ℝ)
          ≤ Real.exp (-1) / (((n + 1).factorial : ℝ) * (i.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hle
      _ = (1 / ((n + 1).factorial : ℝ)) * (Real.exp (-1) / (i.factorial : ℝ)) := by ring
  have hs : Summable (fun i : ℕ ↦ (poissonMeasure 1).real {i}) := by
    simpa [poissonMeasure_real_singleton] using (hasSum_one_poissonMeasure 1).summable
  calc
    ∑' i : ℕ, (poissonMeasure 1).real {i + (n + 1)}
        ≤ ∑' i : ℕ, (1 / ((n + 1).factorial : ℝ)) * (poissonMeasure 1).real {i} :=
      ((summable_nat_add_iff (n + 1)).mpr hs).tsum_le_tsum hterm (hs.mul_left _)
    _ = (1 / ((n + 1).factorial : ℝ)) * ∑' i : ℕ, (poissonMeasure 1).real {i} := tsum_mul_left
    _ = 1 / ((n + 1).factorial : ℝ) := by
      rw [show ∑' i : ℕ, (poissonMeasure 1).real {i} = 1 by
        simpa [poissonMeasure_real_singleton] using (hasSum_one_poissonMeasure 1).tsum_eq, mul_one]

private lemma hasDerivAt_one_add_pow (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (m + 1)) (((m : ℝ) + 1) * (1 + t) ^ m) t := by
  have h : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (1 + t) ^ m * 1) t :=
    (hasDerivAt_pow (m + 1) (1 + t)).comp t ((hasDerivAt_id t).const_add (1 : ℝ))
  convert h using 1
  simp [Nat.cast_add, Nat.cast_one]

private lemma intervalIntegrable_exp_mul_one_add_pow (m : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp t * (1 + t) ^ m) volume 0 1 :=
  (by fun_prop : Continuous fun t : ℝ ↦ Real.exp t * (1 + t) ^ m).intervalIntegrable 0 1

private lemma integral_exp_mul_one_add_pow_ibp (n : ℕ) :
    ((n : ℝ) + 1) * (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ n) +
        (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ (n + 1)) =
      Real.exp 1 * (2 : ℝ) ^ (n + 1) - 1 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.exp x * (1 + x) ^ (n + 1))
        (Real.exp t * (1 + t) ^ (n + 1) + ((n : ℝ) + 1) * (Real.exp t * (1 + t) ^ n)) t := by
    intro t _
    convert (Real.hasDerivAt_exp t).mul (hasDerivAt_one_add_pow n t) using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_exp_mul_one_add_pow (n + 1)).add
      ((intervalIntegrable_exp_mul_one_add_pow n).const_mul ((n : ℝ) + 1)))
  rw [intervalIntegral.integral_add (intervalIntegrable_exp_mul_one_add_pow (n + 1))
      ((intervalIntegrable_exp_mul_one_add_pow n).const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  norm_num at hftc
  linarith

private lemma integral_exp_mul_one_add_pow_le (m : ℕ) :
    0 ≤ (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ m) ∧
      (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ m) ≤
        Real.exp 1 * ((2 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) := by
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ m :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      mul_nonneg (Real.exp_pos t).le (pow_nonneg (by linarith [ht.1]) m)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp 1 * (1 + t) ^ m) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp 1 * (1 + t) ^ m).intervalIntegrable 0 1
  have hle_int := intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_exp_mul_one_add_pow m) hint2 fun t ht ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (pow_nonneg (by linarith [ht.1]) m)
  have hpow_int : ∫ t in (0 : ℝ)..1, Real.exp 1 * (1 + t) ^ m =
      Real.exp 1 * (((2 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (m + 1) / ((m : ℝ) + 1)) ((1 + t) ^ m) t := by
      intro t _
      have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
      convert (hasDerivAt_one_add_pow m t).div_const ((m : ℝ) + 1) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 + t) ^ m).intervalIntegrable 0 1)]
    norm_num; ring
  rw [hpow_int] at hle_int
  refine ⟨hnonneg, le_trans hle_int ?_⟩
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
    (Real.exp_pos 1).le

private lemma tendsto_main_term_fast :
    Filter.Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 1) / (2 * Real.exp 1 * (2 : ℝ) ^ n) *
        ∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ n) Filter.atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦
      ((n : ℝ) + 1) / (2 * Real.exp 1 * (2 : ℝ) ^ n) *
        ∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ n) =
      fun n : ℕ ↦ 1 - 1 / (2 * Real.exp 1 * (2 : ℝ) ^ n) -
        (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ (n + 1)) /
          (2 * Real.exp 1 * (2 : ℝ) ^ n) := by
    funext n
    have hibp := integral_exp_mul_one_add_pow_ibp n
    have hden : (2 * Real.exp 1 * (2 : ℝ) ^ n) ≠ 0 := by positivity
    rw [pow_succ] at hibp; field_simp; linarith
  rw [heq]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * Real.exp 1 * (2 : ℝ) ^ n)) Filter.atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / (2 * Real.exp 1))
    rw [mul_zero] at hpow
    exact hpow.congr fun n ↦ by rw [one_div_pow]; ring
  have h2 : Filter.Tendsto (fun n : ℕ ↦
      (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ (n + 1)) /
        (2 * Real.exp 1 * (2 : ℝ) ^ n)) Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ div_nonneg (integral_exp_mul_one_add_pow_le (n + 1)).1 (by positivity))
      (fun n ↦ ?_)
    have hbound := (integral_exp_mul_one_add_pow_le (n + 1)).2
    refine (div_le_div_of_nonneg_right hbound (by positivity)).trans_eq ?_
    have he0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have h2n0 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
      show n + 1 + 1 = n + 2 by ring, pow_add]
    field_simp
  simpa using (tendsto_const_nhds.sub h1).sub h2

/-- Super-exponential Poisson convergence rate `(fast)` for the number of fixed points of a
uniform random permutation on `Fin n`: `tvDist / 2` divided by `2 ^ n / (n + 1)!` tends to `1`. -/
theorem tendsto_tvDist_perm_fixedPointCount_poissonMeasure_one :
    Filter.Tendsto (fun n : ℕ ↦
      (tvDist ((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
          Equiv.Perm.fixedPointCount) (poissonMeasure 1) / 2) /
        ((2 : ℝ) ^ n / ((n + 1).factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  have hdecomp (n : ℕ) :
      tvDist ((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
          Equiv.Perm.fixedPointCount) (poissonMeasure 1) / 2 =
        (1 / (2 * (n.factorial : ℝ) * Real.exp 1)) *
            (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ n) +
          (1 / 2 : ℝ) * ∑' i : ℕ, (poissonMeasure 1).real {i + (n + 1)} := by
    let _ := isProbabilityMeasure_map_fixedPointCount_uniformOn_perm n
    rw [tvDist_div_two_eq_half_tsum_singleton]
    have hs := summable_abs_measureReal_singleton_sub
      (μ := (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map Equiv.Perm.fixedPointCount)
      (ν := poissonMeasure 1)
    rw [← hs.sum_add_tsum_nat_add (n + 1), mul_add]
    congr 1
    · rw [sum_abs_map_fixedPointCount_sub_poissonMeasure_one]; ring
    · congr 1
      exact tsum_congr fun i ↦ by
        rw [map_fixedPointCount_uniformOn_perm_real_singleton, ite_eq_right (by omega),
          zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg]
  have hratio (n : ℕ) :
      (tvDist ((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
          Equiv.Perm.fixedPointCount) (poissonMeasure 1) / 2) /
        ((2 : ℝ) ^ n / ((n + 1).factorial : ℝ)) =
      ((n : ℝ) + 1) / (2 * Real.exp 1 * (2 : ℝ) ^ n) *
          (∫ t in (0 : ℝ)..1, Real.exp t * (1 + t) ^ n) +
        ((1 / 2 : ℝ) * ∑' i : ℕ, (poissonMeasure 1).real {i + (n + 1)}) /
          ((2 : ℝ) ^ n / ((n + 1).factorial : ℝ)) := by
    rw [hdecomp n, add_div]
    congr 1
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ n
    have hden1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hden2 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hden3 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hfac]; field_simp
  have htail : Filter.Tendsto (fun n : ℕ ↦
      ((1 / 2 : ℝ) * ∑' i : ℕ, (poissonMeasure 1).real {i + (n + 1)}) /
        ((2 : ℝ) ^ n / ((n + 1).factorial : ℝ))) Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ div_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ measureReal_nonneg))
        (by positivity))
      (fun n ↦ ?_)
    have hle := mul_le_mul_of_nonneg_left (tsum_poissonMeasure_one_add_le n)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine (div_le_div_of_nonneg_right hle (by positivity)).trans_eq ?_
    have hfac0 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2n0 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [one_div_pow]; field_simp
  simpa using (tendsto_congr hratio).mpr (tendsto_main_term_fast.add htail)

/-- Asymptotic equivalence formulation of Eq. `(fast)` for `Equiv.Perm (Fin n)`:
`tvDist / 2 ~[atTop] fun n ↦ 2 ^ n / (n + 1)!`. -/
theorem isEquivalent_tvDist_perm_fixedPointCount_poissonMeasure_one :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ tvDist ((uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        Equiv.Perm.fixedPointCount) (poissonMeasure 1) / 2)
      (fun n : ℕ ↦ (2 : ℝ) ^ n / ((n + 1).factorial : ℝ)) :=
  (Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun _ ↦ by positivity)).mpr
    tendsto_tvDist_perm_fixedPointCount_poissonMeasure_one

end OrdinaryPermFastRate

/-- Transport of the uniform fixed-point distribution from `MultisetPerm (fun _ : Fin n ↦ 1)` to
`Equiv.Perm (Fin n)`. -/
theorem map_fixedPointCount_uniformOn_multisetPerm_ones (n : ℕ) :
    (uniformOn (Set.univ : Set (MultisetPerm (fun _ : Fin n ↦ 1)))).map
        MultisetPerm.fixedPointCount =
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map Equiv.Perm.fixedPointCount := by
  have hfun : (MultisetPerm.fixedPointCount : MultisetPerm (fun _ : Fin n ↦ 1) → ℕ) =
      Equiv.Perm.fixedPointCount ∘ multisetPermOnesEquivPerm n := by
    funext w
    exact (MultisetPerm.fixedPointCount_multisetPermOnesEquivPerm n w).symm
  rw [hfun, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    (multisetPermOnesEquivPerm n).map_uniformOn_univ]

/-- Super-exponential Poisson convergence rate `(fast)` transported to
`MultisetPerm (fun _ : Fin n ↦ 1)`. -/
theorem tendsto_tvDist_multisetPerm_ones_fixedPointCount_poissonMeasure_one :
    Filter.Tendsto (fun n : ℕ ↦
      (tvDist ((uniformOn (Set.univ : Set (MultisetPerm (fun _ : Fin n ↦ 1)))).map
          MultisetPerm.fixedPointCount) (poissonMeasure 1) / 2) /
        ((2 : ℝ) ^ n / ((n + 1).factorial : ℝ)))
      Filter.atTop (𝓝 1) := by
  simpa only [map_fixedPointCount_uniformOn_multisetPerm_ones] using
    tendsto_tvDist_perm_fixedPointCount_poissonMeasure_one

/-- Asymptotic equivalence `(fast)` for `MultisetPerm.fixedPointCount` on
`MultisetPerm (fun _ : Fin n ↦ 1)`. -/
theorem isEquivalent_tvDist_multisetPerm_ones_fixedPointCount :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ tvDist ((uniformOn (Set.univ : Set (MultisetPerm (fun _ : Fin n ↦ 1)))).map
        MultisetPerm.fixedPointCount) (poissonMeasure 1) / 2)
      (fun n : ℕ ↦ (2 : ℝ) ^ n / ((n + 1).factorial : ℝ)) :=
  (Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun _ ↦ by positivity)).mpr
    tendsto_tvDist_multisetPerm_ones_fixedPointCount_poissonMeasure_one

section MultisetInclusionExclusion

private noncomputable def complPosEquiv {k : ℕ} {a : Fin k → ℕ} (S : Finset (MultisetPos a)) :
    {p : MultisetPos a // p ∉ S} ≃
      MultisetPos (fun i : Fin k ↦
        a i - (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)).card) :=
  let b : Fin k → ℕ := fun i ↦
    (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)).card
  let eBlock (i : Fin k) :
      {j : Fin (a i) // (⟨i, j⟩ : MultisetPos a) ∉ S} ≃ Fin (a i - b i) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype])
  { toFun := fun p ↦ ⟨p.1.1, eBlock p.1.1 ⟨p.1.2, p.2⟩⟩
    invFun := fun q ↦ ⟨⟨q.1, (eBlock q.1).symm q.2⟩, ((eBlock q.1).symm q.2).2⟩
    left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
      ext
      · rfl
      · simp [(eBlock i).symm_apply_apply ⟨j, hij⟩]
    right_inv := fun ⟨i, r⟩ ↦ by
      ext
      · rfl
      · simp [(eBlock i).apply_symm_apply r] }

private lemma card_filter_block_mem {k : ℕ} {a : Fin k → ℕ} (S : Finset (MultisetPos a))
    (i : Fin k) :
    (Finset.univ.filter (fun p : MultisetPos a ↦ p ∈ S ∧ p.1 = i)).card =
      (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)).card := by
  let emb : Fin (a i) ↪ MultisetPos a := ⟨fun j ↦ ⟨i, j⟩, fun j₁ j₂ h ↦ by cases h; rfl⟩
  have heq : Finset.univ.filter (fun p : MultisetPos a ↦ p ∈ S ∧ p.1 = i) =
      (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)).map emb := by
    ext ⟨i', j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · rintro ⟨hpS, rfl⟩; exact ⟨j', hpS, rfl⟩
    · rintro ⟨j, hj, h⟩; cases h; exact ⟨hj, rfl⟩
  rw [heq, Finset.card_map]

private lemma card_filter_split_compl {k : ℕ} {a : Fin k → ℕ} (S : Finset (MultisetPos a))
    (f : MultisetPos a → Fin k) (hf : ∀ p ∈ S, f p = p.1) (i : Fin k) :
    (Finset.univ.filter (fun p : MultisetPos a ↦ f p = i)).card =
      (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)).card +
        (Finset.univ.filter (fun q ↦ f ((complPosEquiv S).symm q).1 = i)).card := by
  classical
  let e := complPosEquiv S
  let emb : MultisetPos (fun j ↦
      a j - (Finset.univ.filter (fun r : Fin (a j) ↦ (⟨j, r⟩ : MultisetPos a) ∈ S)).card) ↪
      MultisetPos a :=
    ⟨fun q ↦ (e.symm q).1, fun q₁ q₂ h ↦ e.symm.injective (Subtype.ext h)⟩
  have hsplit :
      Finset.univ.filter (fun p : MultisetPos a ↦ f p = i) =
        (Finset.univ.filter (fun p : MultisetPos a ↦ p ∈ S ∧ p.1 = i)) ∪
          (Finset.univ.filter (fun p : MultisetPos a ↦ p ∉ S ∧ f p = i)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hp : p ∈ S
    · simp [hp, hf p hp, eq_comm]
    · simp [hp]
  have hdisj : Disjoint (Finset.univ.filter (fun p : MultisetPos a ↦ p ∈ S ∧ p.1 = i))
      (Finset.univ.filter (fun p : MultisetPos a ↦ p ∉ S ∧ f p = i)) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hC :
      Finset.univ.filter (fun p : MultisetPos a ↦ p ∉ S ∧ f p = i) =
        (Finset.univ.filter (fun q ↦ f (e.symm q).1 = i)).map emb := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · rintro ⟨hp, hw⟩
      refine ⟨e ⟨p, hp⟩, ?_, congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)⟩
      simpa [congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)] using hw
    · rintro ⟨q, hq, rfl⟩; exact ⟨(e.symm q).2, hq⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, card_filter_block_mem, hC, Finset.card_map]

private noncomputable def multisetPermFixEquiv {k : ℕ} {a : Fin k → ℕ}
    (S : Finset (MultisetPos a)) :
    {w : MultisetPerm a // ∀ p ∈ S, w p = p.1} ≃
      MultisetPerm (fun i : Fin k ↦
        a i - (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)).card) := by
  classical
  let e := complPosEquiv S
  refine
    { toFun := fun w ↦
        { toFun := fun q ↦ w.1 (e.symm q).1
          card_filter_eq := fun i ↦ by
            have htot := w.1.card_filter i
            rw [card_filter_split_compl S w.1 w.2 i] at htot
            exact Nat.eq_sub_of_add_eq' htot }
      invFun := fun w' ↦
        ⟨{ toFun := fun p ↦ if hp : p ∈ S then p.1 else w' (e ⟨p, hp⟩)
           card_filter_eq := fun i ↦ by
             have hb_le :
                 (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)).card ≤
                   a i := by
               simpa using Finset.card_le_univ
                 (Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S))
             rw [card_filter_split_compl S _ (fun p hp ↦ dite_eq_left hp) i]
             have heq :
                 Finset.univ.filter (fun q ↦
                     (if hp : (e.symm q).1 ∈ S then (e.symm q).1.1
                       else w' (e ⟨(e.symm q).1, hp⟩)) = i) =
                   Finset.univ.filter (fun q ↦ w' q = i) := by
               ext q
               simp only [Finset.mem_filter, Finset.mem_univ, true_and, dite_eq_right (e.symm q).2]
               have h1 : (⟨(e.symm q).1, (e.symm q).2⟩ : {p // p ∉ S}) = e.symm q := rfl
               rw [h1, e.apply_symm_apply]
             rw [heq, w'.card_filter i, Nat.add_sub_of_le hb_le] },
         fun p hp ↦ by simp [hp]⟩
      left_inv := fun w ↦ by ext p; by_cases hp : p ∈ S <;> simp [hp, e, w.2 p]
      right_inv := fun w' ↦ MultisetPerm.ext fun q ↦ by
        change (if hp : (e.symm q).1 ∈ S then (e.symm q).1.1
          else w' (e ⟨(e.symm q).1, hp⟩)) = w' q
        rw [dite_eq_right (e.symm q).2]
        exact congrArg w' (e.apply_symm_apply q) }

private def finsetMultisetPosEquiv {k : ℕ} (a : Fin k → ℕ) :
    Finset (MultisetPos a) ≃ ((i : Fin k) → Finset (Fin (a i))) where
  toFun S i := Finset.univ.filter (fun j : Fin (a i) ↦ (⟨i, j⟩ : MultisetPos a) ∈ S)
  invFun f := Finset.univ.filter (fun p : MultisetPos a ↦ p.2 ∈ f p.1)
  left_inv S := by ext ⟨i, j⟩; simp
  right_inv f := by ext i j; simp

private lemma card_finsetMultisetPosEquiv {k : ℕ} (a : Fin k → ℕ) (S : Finset (MultisetPos a)) :
    S.card = ∑ i : Fin k, (finsetMultisetPosEquiv a S i).card := by
  have hmaps : Set.MapsTo (fun p : MultisetPos a ↦ p.1) (S : Set (MultisetPos a))
      ((Finset.univ : Finset (Fin k)) : Set (Fin k)) := fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : S.filter (fun p : MultisetPos a ↦ p.1 = i) =
      Finset.univ.filter (fun p : MultisetPos a ↦ p ∈ S ∧ p.1 = i) := by
    ext p; simp [and_comm]
  rw [heq, card_filter_block_mem]; rfl

/-- Inclusion--exclusion formula for the number of multiset derangements `D(a)` of
`{1^{a_1}, ..., k^{a_k}}`. -/
theorem derangementCount_eq_sum_piFinset {k : ℕ} (a : Fin k → ℕ) :
    (MultisetPerm.derangementCount a : ℤ) =
      ∑ b ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (a i)),
        (∏ i : Fin k, ((a i).choose (b i) : ℤ)) * (-1 : ℤ) ^ (∑ i : Fin k, b i) *
          (Nat.multinomial Finset.univ (fun i : Fin k ↦ a i - b i) : ℤ) := by
  classical
  have hpow_sum (S : Finset (MultisetPos a)) :
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = if S = ∅ then 1 else 0 := by
    have hprod := (Finset.prod_one_add (R := ℤ) (f := fun _ ↦ (-1 : ℤ)) S).symm
    simp only [add_neg_cancel, Finset.prod_const] at hprod
    rw [hprod]
    split_ifs with hS
    · simp [hS]
    · simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
  have hcount :
      (MultisetPerm.derangementCount a : ℤ) =
        ∑ S : Finset (MultisetPos a), (-1 : ℤ) ^ S.card *
          ((Finset.univ.filter (fun w : MultisetPerm a ↦ ∀ p ∈ S, w p = p.1)).card : ℤ) := by
    have h1 :
        (MultisetPerm.derangementCount a : ℤ) =
          ∑ w : MultisetPerm a, ∑ S ∈ w.fixedPointFinset.powerset, (-1 : ℤ) ^ S.card := by
      rw [MultisetPerm.derangementCount_def, MultisetPerm.derangementsFinset_def,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w.isDerangement
      · rw [ite_eq_left hw, hpow_sum, ite_eq_left
          (MultisetPerm.isDerangement_iff_fixedPointFinset_eq_empty.mp hw), Nat.cast_one]
      · have hw' : w.fixedPointFinset ≠ ∅ :=
          fun h ↦ hw (MultisetPerm.isDerangement_iff_fixedPointFinset_eq_empty.mpr h)
        rw [ite_eq_right hw, hpow_sum, ite_eq_right hw', Nat.cast_zero]
    rw [h1]
    have hinner (w : MultisetPerm a) :
        ∑ S ∈ w.fixedPointFinset.powerset, (-1 : ℤ) ^ S.card =
          ∑ S : Finset (MultisetPos a), if ∀ p ∈ S, w p = p.1 then (-1 : ℤ) ^ S.card else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S; simp [Finset.mem_powerset, Finset.subset_iff, MultisetPerm.mem_fixedPointFinset_iff]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfib :
      (∑ S : Finset (MultisetPos a), (-1 : ℤ) ^ S.card *
          ((Finset.univ.filter (fun w : MultisetPerm a ↦ ∀ p ∈ S, w p = p.1)).card : ℤ)) =
        ∑ f : (i : Fin k) → Finset (Fin (a i)), (-1 : ℤ) ^ (∑ i : Fin k, (f i).card) *
          (Nat.multinomial Finset.univ (fun i : Fin k ↦ a i - (f i).card) : ℤ) := by
    refine Fintype.sum_equiv (finsetMultisetPosEquiv a) _ _ fun S ↦ ?_
    have hcard_w :
        (Finset.univ.filter (fun w : MultisetPerm a ↦ ∀ p ∈ S, w p = p.1)).card =
          Nat.multinomial Finset.univ
            (fun i : Fin k ↦ a i - (finsetMultisetPosEquiv a S i).card) := by
      rw [← Fintype.card_subtype, Fintype.card_congr (multisetPermFixEquiv S), card_multisetPerm]
      rfl
    rw [card_finsetMultisetPosEquiv a S, hcard_w]
  rw [hcount, hfib]
  have hmaps : Set.MapsTo (fun (f : (i : Fin k) → Finset (Fin (a i))) i ↦ (f i).card)
      ((Finset.univ : Finset ((i : Fin k) → Finset (Fin (a i)))) :
        Set ((i : Fin k) → Finset (Fin (a i))))
      ((Fintype.piFinset fun i : Fin k ↦ Finset.Iic (a i)) : Set (Fin k → ℕ)) := fun f _ ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (by simpa using (f i).card_le_univ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hconst : ∀ f ∈ Finset.univ.filter
      (fun f : (i : Fin k) → Finset (Fin (a i)) ↦ (fun i ↦ (f i).card) = b),
      (-1 : ℤ) ^ (∑ i : Fin k, (f i).card) *
        (Nat.multinomial Finset.univ (fun i : Fin k ↦ a i - (f i).card) : ℤ) =
      (-1 : ℤ) ^ (∑ i : Fin k, b i) *
        (Nat.multinomial Finset.univ (fun i : Fin k ↦ a i - b i) : ℤ) := fun f hf ↦ by
    have hfb : (fun i ↦ (f i).card) = b := (Finset.mem_filter.mp hf).2
    simp_rw [funext_iff] at hfb; simp [hfb]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hfilt_eq :
      Finset.univ.filter (fun f : (i : Fin k) → Finset (Fin (a i)) ↦ (fun i ↦ (f i).card) = b) =
        Fintype.piFinset (fun i : Fin k ↦ Finset.powersetCard (b i) Finset.univ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_powersetCard, Finset.subset_univ, funext_iff]
  rw [hfilt_eq, Fintype.card_piFinset, Nat.cast_prod]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end MultisetInclusionExclusion

section StanleyGeneratingFunction

/-- Formal multivariate power series $\sum_{\mathbf{a} \in \mathbb{Z}_+^k} D(\mathbf{a})
x^{\mathbf{a}}$ over $\mathbb{Z}$. -/
noncomputable def derangementPowerSeriesInt (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  fun a ↦ (MultisetPerm.derangementCount (fun i ↦ a i) : ℤ)

/-- Definitional unfolding of `derangementPowerSeriesInt`. -/
theorem derangementPowerSeriesInt_def (k : ℕ) :
    derangementPowerSeriesInt k =
      fun a ↦ (MultisetPerm.derangementCount (fun i ↦ a i) : ℤ) :=
  rfl

/-- Coefficient extraction for `derangementPowerSeriesInt`. -/
@[simp, grind =]
theorem derangementPowerSeriesInt_coeff (k : ℕ) (a : Fin k →₀ ℕ) :
    MvPowerSeries.coeff a (derangementPowerSeriesInt k) =
      (MultisetPerm.derangementCount (fun i ↦ a i) : ℤ) :=
  rfl

/-- Formal multivariate power series $\sum_{\mathbf{a} \in \mathbb{Z}_+^k} D(\mathbf{a})
x^{\mathbf{a}}$ over $\mathbb{R}$. -/
noncomputable def derangementPowerSeries (k : ℕ) : MvPowerSeries (Fin k) ℝ :=
  fun a ↦ (MultisetPerm.derangementCount (fun i ↦ a i) : ℝ)

/-- Definitional unfolding of `derangementPowerSeries`. -/
theorem derangementPowerSeries_def (k : ℕ) :
    derangementPowerSeries k =
      fun a ↦ (MultisetPerm.derangementCount (fun i ↦ a i) : ℝ) :=
  rfl

/-- Coefficient extraction for `derangementPowerSeries`. -/
@[simp, grind =]
theorem derangementPowerSeries_coeff (k : ℕ) (a : Fin k →₀ ℕ) :
    MvPowerSeries.coeff a (derangementPowerSeries k) =
      (MultisetPerm.derangementCount (fun i ↦ a i) : ℝ) :=
  rfl

private noncomputable def multinomialSeries (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  fun a ↦ (Nat.multinomial Finset.univ (fun i ↦ a i) : ℤ)

private lemma multinomialSeries_mul_one_sub_sum_X (k : ℕ) :
    multinomialSeries k * (1 - ∑ i : Fin k, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) = 1 := by
  ext a
  rw [mul_sub, mul_one, map_sub, Finset.mul_sum, map_sum]
  have hterm (i : Fin k) :
      MvPowerSeries.coeff a (multinomialSeries k * MvPowerSeries.X i) =
        if Finsupp.single i 1 ≤ a then
          (Nat.multinomial Finset.univ (fun j ↦ (a - Finsupp.single i 1 : Fin k →₀ ℕ) j) : ℤ)
        else 0 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, mul_one]; rfl
  simp_rw [hterm]
  by_cases ha : a = 0
  · subst ha
    have h0 : ∀ i : Fin k, ¬ Finsupp.single i 1 ≤ (0 : Fin k →₀ ℕ) := fun i h ↦ by
      have h1 := h i; simp at h1
    simp_rw [ite_eq_right (h0 _)]
    rw [MvPowerSeries.coeff_one, ite_eq_left rfl, Finset.sum_const_zero, sub_zero]
    simp [multinomialSeries, MvPowerSeries.coeff_apply, Nat.multinomial]
  · rw [MvPowerSeries.coeff_one, ite_eq_right ha, sub_eq_zero, eq_comm]
    have hnat :
        (∑ i : Fin k, if Finsupp.single i 1 ≤ a then
            Nat.multinomial Finset.univ (fun j ↦ (a - Finsupp.single i 1 : Fin k →₀ ℕ) j)
          else 0) = Nat.multinomial Finset.univ (fun j ↦ a j) := by
      let P : ℕ := ∏ j : Fin k, (a j).factorial
      have hP : 0 < P := Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
      refine Nat.eq_of_mul_eq_mul_right hP ?_
      rw [Finset.sum_mul]
      have hmul_term (i : Fin k) :
          (if Finsupp.single i 1 ≤ a then
              Nat.multinomial Finset.univ (fun j ↦ (a - Finsupp.single i 1 : Fin k →₀ ℕ) j)
            else 0) * P = a i * ((∑ j : Fin k, a j) - 1).factorial := by
        by_cases hi : Finsupp.single i 1 ≤ a
        · have hai : 1 ≤ a i := by simpa using hi i
          rw [ite_eq_left hi]
          let b : Fin k → ℕ := fun j ↦ (a - Finsupp.single i 1 : Fin k →₀ ℕ) j
          have heq_other : ∀ j ∈ Finset.univ.erase i, b j = a j := fun j hj ↦ by
            simp [b, Finsupp.coe_tsub, Pi.sub_apply,
              Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]
          have hP_eq : P = a i * ∏ j : Fin k, (b j).factorial := by
            have hi_fac : (a i).factorial = a i * (b i).factorial := by
              have hbi : b i = a i - 1 := by simp [b]
              rw [hbi]; exact (Nat.mul_factorial_pred (by omega)).symm
            calc
              P = (a i).factorial * ∏ j ∈ Finset.univ.erase i, (a j).factorial :=
                (Finset.mul_prod_erase Finset.univ (fun j ↦ (a j).factorial)
                  (Finset.mem_univ i)).symm
              _ = a i * (b i).factorial * ∏ j ∈ Finset.univ.erase i, (b j).factorial := by
                rw [hi_fac]; congr 1
                exact Finset.prod_congr rfl fun j hj ↦ congrArg Nat.factorial (heq_other j hj).symm
              _ = a i * ∏ j : Fin k, (b j).factorial := by
                rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun j ↦ (b j).factorial)
                  (Finset.mem_univ i)]
          have hsum_eq : ∑ j : Fin k, b j = (∑ j : Fin k, a j) - 1 := by
            have h1 : ∑ j : Fin k, b j = b i + ∑ j ∈ Finset.univ.erase i, a j := by
              rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i),
                Finset.sum_congr rfl heq_other]
            have h2 : ∑ j : Fin k, a j = a i + ∑ j ∈ Finset.univ.erase i, a j :=
              (Finset.add_sum_erase Finset.univ (fun j ↦ a j) (Finset.mem_univ i)).symm
            have hbi : b i = a i - 1 := by simp [b]
            rw [h1, h2, hbi]; omega
          calc
            Nat.multinomial Finset.univ b * P
                = a i * ((∏ j : Fin k, (b j).factorial) * Nat.multinomial Finset.univ b) := by
                  rw [hP_eq]; ring
            _ = a i * ((∑ j : Fin k, a j) - 1).factorial := by rw [Nat.multinomial_spec, hsum_eq]
        · have hai : a i = 0 := by
            by_contra h0; apply hi; intro j; by_cases hj : j = i
            · subst hj; simpa using Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
            · simp [Finsupp.single_eq_of_ne hj]
          rw [ite_eq_right hi, hai, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hmul_term i, ← Finset.sum_mul]
      have hsum_ne : ∑ j : Fin k, a j ≠ 0 := fun h0 ↦ ha (Finsupp.ext fun j ↦
        Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j))
      rw [Nat.mul_factorial_pred hsum_ne, ← Nat.multinomial_spec Finset.univ (fun j ↦ a j),
        mul_comm P]
    have hc := congrArg (Nat.cast : ℕ → ℤ) hnat
    rw [Nat.cast_sum] at hc
    refine Eq.trans ?_ hc
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

private noncomputable def negBinomSeries {k : ℕ} (i : Fin k) (c : ℕ) : MvPowerSeries (Fin k) ℤ :=
  fun e ↦ if e = Finsupp.single i (e i) then (-1 : ℤ) ^ (e i) * ((c + e i).choose (e i) : ℤ)
    else 0

private lemma eq_single_of_sub_single_eq {k : ℕ} {i : Fin k} {e : Fin k →₀ ℕ} {m : ℕ}
    (hle : Finsupp.single i 1 ≤ e) (h : e - Finsupp.single i 1 = Finsupp.single i m) :
    e = Finsupp.single i (e i) := by
  have heq : e = Finsupp.single i (m + 1) := by
    ext j
    have hsub := congrArg (fun f : Fin k →₀ ℕ ↦ f j) h
    by_cases hj : j = i
    · subst hj; have h1 : 1 ≤ e j := by simpa using hle j
      rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at hsub
      rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hj, tsub_zero,
        Finsupp.single_eq_of_ne hj] at hsub
      rw [Finsupp.single_eq_of_ne hj]; exact hsub
  have hei : e i = m + 1 := by conv_lhs => rw [heq]; simp
  rw [hei]; exact heq

private lemma single_le_and_sub_of_eq_single_pos {k : ℕ} {i : Fin k} {e : Fin k →₀ ℕ}
    (he : e = Finsupp.single i (e i)) (hpos : 0 < e i) :
    Finsupp.single i 1 ≤ e ∧ e - Finsupp.single i 1 = Finsupp.single i (e i - 1) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa using Nat.succ_le_of_lt hpos
    · simp [Finsupp.single_eq_of_ne hj]
  · ext j; by_cases hj : j = i
    · subst hj; simp
    · rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hj, tsub_zero,
        Finsupp.single_eq_of_ne hj]
      conv_lhs => rw [he]; simp [Finsupp.single_eq_of_ne hj]

private lemma coeff_one_add_X_mul_negBinomSeries {k : ℕ} (i : Fin k) (c : ℕ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e ((1 + MvPowerSeries.X i) * negBinomSeries i c) =
      if e = Finsupp.single i (e i) then
        if e i = 0 then 1
        else (-1 : ℤ) ^ (e i) * (((c + e i).choose (e i) : ℤ) -
          ((c + (e i - 1)).choose (e i - 1) : ℤ))
      else 0 := by
  rw [add_mul, one_mul, map_add, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases he : e = Finsupp.single i (e i)
  · rw [ite_eq_left he]
    rcases Nat.eq_zero_or_pos (e i) with h0 | hpos
    · have hnot : ¬ Finsupp.single i 1 ≤ e := fun h ↦ by have := h i; simp [h0] at this
      rw [ite_eq_right hnot, add_zero, ite_eq_left h0, MvPowerSeries.coeff_apply, negBinomSeries,
        ite_eq_left he, h0]
      simp
    · obtain ⟨hle, he_sub⟩ := single_le_and_sub_of_eq_single_pos he hpos
      have hval : (e - Finsupp.single i 1 : Fin k →₀ ℕ) i = e i - 1 := by
        rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      rw [ite_eq_left hle, ite_eq_right hpos.ne', MvPowerSeries.coeff_apply, negBinomSeries,
        ite_eq_left he, MvPowerSeries.coeff_apply, negBinomSeries,
        ite_eq_left (by simpa [hval] using he_sub), hval]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm]; simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ]; ring
  · rw [ite_eq_right he, MvPowerSeries.coeff_apply, negBinomSeries, ite_eq_right he, zero_add]
    split_ifs with hle
    · rw [MvPowerSeries.coeff_apply, negBinomSeries,
        ite_eq_right (fun hs ↦ he (eq_single_of_sub_single_eq hle hs))]
    · rfl

private lemma invOnePlusX_pow_succ {k : ℕ} (i : Fin k) (c : ℕ) :
    (MvPowerSeries.invOfUnit (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1) ^ (c + 1) =
      negBinomSeries i c := by
  let u : MvPowerSeries (Fin k) ℤ := MvPowerSeries.invOfUnit (1 + MvPowerSeries.X i) 1
  have hu : u * (1 + MvPowerSeries.X i) = 1 := MvPowerSeries.invOfUnit_mul _ 1 (by simp)
  have hzero : (1 + MvPowerSeries.X i) * negBinomSeries i 0 = 1 := by
    ext e
    rw [coeff_one_add_X_mul_negBinomSeries]
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [MvPowerSeries.coeff_one, ite_eq_right he0]
      split_ifs with he h0
      · exfalso; exact he0 (he ▸ h0 ▸ Finsupp.single_zero i)
      · simp
      · rfl
  have hsucc (d : ℕ) : (1 + MvPowerSeries.X i) * negBinomSeries i (d + 1) = negBinomSeries i d := by
    ext e
    rw [coeff_one_add_X_mul_negBinomSeries, MvPowerSeries.coeff_apply, negBinomSeries]
    split_ifs with he h0
    · simp [h0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hm]; simp only [Nat.succ_sub_one]
      have hch : (d + 1 + (m + 1)).choose (m + 1) =
          (d + 1 + m).choose m + (d + (m + 1)).choose (m + 1) := by
        simpa [Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm] using
          Nat.choose_succ_succ (d + 1 + m) m
      have hz : ((d + 1 + (m + 1)).choose (m + 1) : ℤ) =
          ((d + 1 + m).choose m : ℤ) + ((d + (m + 1)).choose (m + 1) : ℤ) := by
        exact_mod_cast hch
      simp only [Nat.succ_eq_add_one]
      rw [hz]; ring
    · rfl
  induction c with
  | zero =>
    rw [zero_add, pow_one]
    calc
      u = u * ((1 + MvPowerSeries.X i) * negBinomSeries i 0) := by rw [hzero, mul_one]
      _ = negBinomSeries i 0 := by rw [← mul_assoc, hu, one_mul]
  | succ c ih =>
    rw [pow_succ', ih]
    calc
      u * negBinomSeries i c = u * ((1 + MvPowerSeries.X i) * negBinomSeries i (c + 1)) := by
        rw [hsucc]
      _ = negBinomSeries i (c + 1) := by rw [← mul_assoc, hu, one_mul]

private lemma coeff_prod_single_series {k : ℕ} (f : Fin k → MvPowerSeries (Fin k) ℤ)
    (hf : ∀ i : Fin k, ∀ e : Fin k →₀ ℕ, MvPowerSeries.coeff e (f i) ≠ 0 →
      e = Finsupp.single i (e i)) (a : Fin k →₀ ℕ) :
    MvPowerSeries.coeff a (∏ i : Fin k, f i) =
      ∏ i : Fin k, MvPowerSeries.coeff (Finsupp.single i (a i)) (f i) := by
  classical
  rw [MvPowerSeries.coeff_prod]
  let l0 : Fin k →₀ (Fin k →₀ ℕ) := ∑ i : Fin k, Finsupp.single i (Finsupp.single i (a i))
  have hl0_apply (j : Fin k) : l0 j = Finsupp.single j (a j) := by
    dsimp [l0]; rw [Finset.sum_apply', Finset.sum_eq_single j]
    · simp
    · intro c _ hcj; simp [Finsupp.single_eq_of_ne (Ne.symm hcj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hl0 : l0 ∈ Finset.univ.finsuppAntidiag a := by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
    ext j; simp [hl0_apply]
  rw [Finset.sum_eq_single l0]
  · simp_rw [hl0_apply]
  · intro l hl hne
    by_contra hnz; apply hne
    have hsingle : ∀ i : Fin k, l i = Finsupp.single i ((l i) i) := fun i ↦
      hf i (l i) fun h0 ↦ hnz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hsum : ∑ i : Fin k, l i = a := (Finset.mem_finsuppAntidiag.mp hl).1
    ext i j
    have hi : (∑ m : Fin k, l m) i = a i := by rw [hsum]
    have hsingle_i : (l i) i = a i := by
      rw [← hi, Finset.sum_apply', Finset.sum_eq_single i]
      · intro m _ hmi; rw [hsingle m, Finsupp.single_eq_of_ne (Ne.symm hmi)]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    rw [hl0_apply i, hsingle i, hsingle_i]
  · intro hnot; exact absurd hl0 hnot

private lemma prod_one_add_X_mul_one_sub_sum_y (k : ℕ) :
    (∏ i : Fin k, (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ))) *
        (1 - ∑ i : Fin k,
          (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ) *
            MvPowerSeries.invOfUnit (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1) =
      1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ((S.card : ℤ) - 1) • ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ) := by
  classical
  let P : MvPowerSeries (Fin k) ℤ := ∏ i : Fin k, (1 + MvPowerSeries.X i)
  let u : Fin k → MvPowerSeries (Fin k) ℤ := fun i ↦
    MvPowerSeries.invOfUnit (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1
  have hP_exp : P = ∑ S : Finset (Fin k),
      ∏ j ∈ S, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) := by
    dsimp [P]; rw [Finset.prod_one_add, Finset.powerset_univ]
  have hPy (i : Fin k) :
      P * (MvPowerSeries.X i * u i) =
        ∑ T ∈ (Finset.univ.erase i).powerset,
          ∏ j ∈ insert i T, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) := by
    have hu : (1 + MvPowerSeries.X i) * u i = 1 := MvPowerSeries.mul_invOfUnit _ 1 (by simp)
    have hsplit : P =
        (1 + MvPowerSeries.X i) * ∏ j ∈ Finset.univ.erase i, (1 + MvPowerSeries.X j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (1 + MvPowerSeries.X j))
        (Finset.mem_univ i)).symm
    calc
      P * (MvPowerSeries.X i * u i)
          = ((1 + MvPowerSeries.X i) * u i) * MvPowerSeries.X i *
              ∏ j ∈ Finset.univ.erase i, (1 + MvPowerSeries.X j) := by rw [hsplit]; ring
      _ = MvPowerSeries.X i * ∑ T ∈ (Finset.univ.erase i).powerset,
            ∏ j ∈ T, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) := by
          rw [hu, one_mul, Finset.prod_one_add]
      _ = ∑ T ∈ (Finset.univ.erase i).powerset,
            ∏ j ∈ insert i T, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [Finset.prod_insert fun hm ↦
            (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hm)).1 rfl]
  have hPy_sum :
      (∑ i : Fin k, P * (MvPowerSeries.X i * u i)) =
        ∑ S : Finset (Fin k),
          (S.card : ℤ) • ∏ j ∈ S, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) := by
    have heach (i : Fin k) :
        ∑ T ∈ (Finset.univ.erase i).powerset,
            ∏ j ∈ insert i T, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ i ∈ S),
            ∏ j ∈ S, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) := by
      refine Finset.sum_bij (fun T _ ↦ insert i T)
        (fun T _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩)
        (fun T₁ hT₁ T₂ hT₂ h ↦ ?_)
        (fun S hS ↦ ⟨S.erase i, Finset.mem_powerset.mpr fun j hj ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩,
          Finset.insert_erase (Finset.mem_filter.mp hS).2⟩) (fun _ _ ↦ rfl)
      have hi1 : i ∉ T₁ := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ hm)).1 rfl
      have hi2 : i ∉ T₂ := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ hm)).1 rfl
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using
        congrArg (fun S : Finset (Fin k) ↦ S.erase i) h
    simp_rw [hPy, heach, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      natCast_zsmul]
  rw [mul_sub, mul_one, Finset.mul_sum, hPy_sum]
  change P - ∑ S : Finset (Fin k),
      (S.card : ℤ) • ∏ j ∈ S, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) = _
  rw [hP_exp, ← Finset.sum_sub_distrib]
  have heq_empty :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ ¬ S.Nonempty),
          (∏ j ∈ S, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) -
            (S.card : ℤ) • ∏ j ∈ S, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ))) = 1 := by
    have hfilt : Finset.univ.filter (fun S : Finset (Fin k) ↦ ¬ S.Nonempty) = {∅} := by
      ext S; simp [Finset.not_nonempty_iff_eq_empty]
    rw [hfilt, Finset.sum_singleton]; simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset (Fin k) ↦ S.Nonempty), heq_empty, add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring

private lemma prod_y_pow_eq {k : ℕ} (d : Fin k →₀ ℕ) :
    (d.prod fun i m ↦ ((MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ) *
        MvPowerSeries.invOfUnit (1 + MvPowerSeries.X i) 1) ^ m) =
      MvPowerSeries.monomial d (1 : ℤ) *
        ∏ i : Fin k, (MvPowerSeries.invOfUnit
          (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1) ^ (d i) := by
  let u : Fin k → MvPowerSeries (Fin k) ℤ := fun i ↦
    MvPowerSeries.invOfUnit (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  have hy_pow : (∏ i : Fin k, (MvPowerSeries.X i * u i) ^ (d i)) =
      (∏ i : Fin k, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ) ^ (d i)) *
        ∏ i : Fin k, u i ^ (d i) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [hy_pow]
  congr 1
  have hX_pow : (∏ i : Fin k, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ) ^ (d i)) =
      ∏ i : Fin k, MvPowerSeries.monomial (Finsupp.single i (d i)) (1 : ℤ) :=
    Finset.prod_congr rfl fun i _ ↦ MvPowerSeries.X_pow_eq i (d i)
  rw [hX_pow, MvPowerSeries.prod_monomial, Finset.prod_const_one]
  congr 1; ext j; simp

private lemma coeff_prod_invOnePlusX_mul_y_pow {k : ℕ} (a d : Fin k →₀ ℕ)
    (hd : ∀ i : Fin k, d i ≤ a i) :
    MvPowerSeries.coeff a
        ((∏ i : Fin k, MvPowerSeries.invOfUnit
            (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1) *
          d.prod fun i m ↦ ((MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ) *
            MvPowerSeries.invOfUnit (1 + MvPowerSeries.X i) 1) ^ m) =
      ((-1 : ℤ) ^ (∑ i : Fin k, (a i - d i))) *
        ∏ i : Fin k, ((a i).choose (a i - d i) : ℤ) := by
  let u : Fin k → MvPowerSeries (Fin k) ℤ := fun i ↦
    MvPowerSeries.invOfUnit (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1
  have hfac :
      (∏ i : Fin k, u i) * (d.prod fun i m ↦ (MvPowerSeries.X i * u i) ^ m) =
        ∏ i : Fin k, (MvPowerSeries.monomial (Finsupp.single i (d i)) (1 : ℤ) *
          u i ^ (d i + 1)) := by
    rw [prod_y_pow_eq]
    have hmon : MvPowerSeries.monomial d (1 : ℤ) =
        ∏ i : Fin k, MvPowerSeries.monomial (Finsupp.single i (d i)) (1 : ℤ) := by
      rw [MvPowerSeries.prod_monomial, Finset.prod_const_one]; congr 1; ext j; simp
    rw [hmon, ← Finset.prod_mul_distrib]
    calc
      (∏ i : Fin k, u i) *
          ∏ i : Fin k, (MvPowerSeries.monomial (Finsupp.single i (d i)) (1 : ℤ) * u i ^ (d i))
          = (∏ i : Fin k, MvPowerSeries.monomial (Finsupp.single i (d i)) (1 : ℤ)) *
              ((∏ i : Fin k, u i) * ∏ i : Fin k, u i ^ (d i)) := by
            rw [Finset.prod_mul_distrib]; ring
      _ = (∏ i : Fin k, MvPowerSeries.monomial (Finsupp.single i (d i)) (1 : ℤ)) *
            ∏ i : Fin k, u i ^ (d i + 1) := by
          rw [← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ (pow_succ' _ _).symm
      _ = _ := (Finset.prod_mul_distrib).symm
  rw [hfac, coeff_prod_single_series]
  · have hprod_i (i : Fin k) :
        MvPowerSeries.coeff (Finsupp.single i (a i))
            (MvPowerSeries.monomial (Finsupp.single i (d i)) (1 : ℤ) * u i ^ (d i + 1)) =
          (-1 : ℤ) ^ (a i - d i) * ((a i).choose (a i - d i) : ℤ) := by
      rw [MvPowerSeries.coeff_monomial_mul, ite_eq_left (Finsupp.single_mono (hd i)), one_mul,
        invOnePlusX_pow_succ]
      have hsub : Finsupp.single i (a i) - Finsupp.single i (d i) =
          Finsupp.single i (a i - d i) := by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Finsupp.single_eq_of_ne hj]
      rw [hsub, MvPowerSeries.coeff_apply, negBinomSeries, ite_eq_left (by simp)]
      simp [Nat.add_sub_cancel' (hd i)]
    simp_rw [hprod_i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  · intro i e he_nz
    rw [MvPowerSeries.coeff_monomial_mul] at he_nz
    split_ifs at he_nz with hle
    · rw [invOnePlusX_pow_succ, MvPowerSeries.coeff_apply, negBinomSeries] at he_nz
      split_ifs at he_nz with he_sub
      · ext j; by_cases hj : j = i
        · subst hj; simp
        · have hsub_j : (e - Finsupp.single i (d i) : Fin k →₀ ℕ) j = 0 := by
            rw [he_sub, Finsupp.single_eq_of_ne hj]
          rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hj, tsub_zero] at hsub_j
          simp [hsub_j, Finsupp.single_eq_of_ne hj]
      · exact absurd rfl he_nz
    · exact absurd rfl he_nz

private lemma derangementPowerSeriesInt_eq_prod_inv_mul_subst (k : ℕ) :
    derangementPowerSeriesInt k =
      (∏ i : Fin k, MvPowerSeries.invOfUnit
          (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1) *
        MvPowerSeries.subst (fun i : Fin k ↦ (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ) *
          MvPowerSeries.invOfUnit (1 + MvPowerSeries.X i) 1) (multinomialSeries k) := by
  classical
  let u : Fin k → MvPowerSeries (Fin k) ℤ := fun i ↦
    MvPowerSeries.invOfUnit (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1
  let y : Fin k → MvPowerSeries (Fin k) ℤ := fun i ↦ MvPowerSeries.X i * u i
  have hsub : MvPowerSeries.HasSubst y :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp [y]
  change derangementPowerSeriesInt k =
    (∏ i : Fin k, u i) * MvPowerSeries.subst y (multinomialSeries k)
  ext a
  rw [derangementPowerSeriesInt_coeff, derangementCount_eq_sum_piFinset (fun i ↦ a i),
    MvPowerSeries.coeff_mul]
  have hsubst_coeff (e : Fin k →₀ ℕ) :
      MvPowerSeries.coeff e (MvPowerSeries.subst y (multinomialSeries k)) =
        ∑ᶠ d : Fin k →₀ ℕ, MvPowerSeries.coeff d (multinomialSeries k) *
          MvPowerSeries.coeff e (d.prod fun i m ↦ y i ^ m) := by
    rw [MvPowerSeries.coeff_subst hsub]
    simp_rw [smul_eq_mul]
  simp_rw [hsubst_coeff]
  let s : Finset (Fin k →₀ ℕ) :=
    (Fintype.piFinset fun i : Fin k ↦ Finset.Iic (a i)).map
      ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩
  have hfin_sum (p : (Fin k →₀ ℕ) × (Fin k →₀ ℕ)) (hp : p ∈ Finset.antidiagonal a) :
      (∑ᶠ d : Fin k →₀ ℕ, MvPowerSeries.coeff d (multinomialSeries k) *
          MvPowerSeries.coeff p.2 (d.prod fun i m ↦ y i ^ m)) =
        ∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
          MvPowerSeries.coeff p.2 (d.prod fun i m ↦ y i ^ m) := by
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support, ne_eq] at hd
    have hnz := right_ne_zero_of_mul hd
    rw [prod_y_pow_eq, MvPowerSeries.coeff_monomial_mul] at hnz
    have hd_le_p2 : d ≤ p.2 := by by_contra hnot; exact hnz (ite_eq_right hnot)
    have hp2_le_a : p.2 ≤ a := fun i ↦ by
      have hadd := Finset.mem_antidiagonal.mp hp; rw [← hadd]; exact Nat.le_add_left _ _
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨fun i ↦ d i,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (le_trans (hd_le_p2 i) (hp2_le_a i)),
      by ext i; rfl⟩)
  have hsum_comm :
      (∑ p ∈ Finset.antidiagonal a, MvPowerSeries.coeff p.1 (∏ i : Fin k, u i) *
          ∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
            MvPowerSeries.coeff p.2 (d.prod fun i m ↦ y i ^ m)) =
        ∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
          MvPowerSeries.coeff a ((∏ i : Fin k, u i) * (d.prod fun i m ↦ y i ^ m)) := by
    calc
      _ = ∑ p ∈ Finset.antidiagonal a, ∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
            (MvPowerSeries.coeff p.1 (∏ i : Fin k, u i) *
              MvPowerSeries.coeff p.2 (d.prod fun i m ↦ y i ^ m)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
      _ = ∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
            ∑ p ∈ Finset.antidiagonal a, MvPowerSeries.coeff p.1 (∏ i : Fin k, u i) *
              MvPowerSeries.coeff p.2 (d.prod fun i m ↦ y i ^ m) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun d _ ↦ by rw [← MvPowerSeries.coeff_mul]
  have heq_pi :
      (∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
          MvPowerSeries.coeff a ((∏ i : Fin k, u i) * (d.prod fun i m ↦ y i ^ m))) =
        ∑ d ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (a i)),
          ((∏ i : Fin k, ((a i).choose (a i - d i) : ℤ)) *
            (-1 : ℤ) ^ (∑ i : Fin k, (a i - d i)) * (Nat.multinomial Finset.univ d : ℤ)) := by
    dsimp [s]; rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : ∀ i : Fin k, d i ≤ a i := fun i ↦
      Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hd i)
    have hcoe_d (i : Fin k) : (Finsupp.equivFunOnFinite.symm d : Fin k →₀ ℕ) i = d i := rfl
    rw [Function.Embedding.coeFn_mk,
      coeff_prod_invOnePlusX_mul_y_pow a _ (fun i ↦ by simpa [hcoe_d] using hd_le i)]
    have hM_d : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm d) (multinomialSeries k) =
        (Nat.multinomial Finset.univ d : ℤ) := rfl
    simp_rw [hcoe_d]; rw [hM_d]; ring
  calc
    ∑ b ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (a i)),
        (∏ i : Fin k, ((a i).choose (b i) : ℤ)) * (-1 : ℤ) ^ (∑ i : Fin k, b i) *
          (Nat.multinomial Finset.univ (fun i : Fin k ↦ a i - b i) : ℤ)
        = ∑ d ∈ Fintype.piFinset (fun i : Fin k ↦ Finset.Iic (a i)),
            ((∏ i : Fin k, ((a i).choose (a i - d i) : ℤ)) *
              (-1 : ℤ) ^ (∑ i : Fin k, (a i - d i)) * (Nat.multinomial Finset.univ d : ℤ)) := by
          symm
          refine Finset.sum_bij (fun d _ i ↦ a i - d i)
            (fun d _ ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (Nat.sub_le _ _))
            (fun d₁ hd₁ d₂ hd₂ h ↦ funext fun i ↦ by
              have h1 := Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hd₁ i)
              have h2 := Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hd₂ i)
              have hi := congr_fun h i; omega)
            (fun b hb ↦ ⟨fun i ↦ a i - b i,
              Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (Nat.sub_le _ _),
              funext fun i ↦ Nat.sub_sub_self (Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hb i))⟩)
            (fun d hd ↦ by
              have hsub' : (fun i : Fin k ↦ a i - (a i - d i)) = d := funext fun i ↦
                Nat.sub_sub_self (Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hd i))
              rw [hsub'])
    _ = ∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
          MvPowerSeries.coeff a ((∏ i : Fin k, u i) * (d.prod fun i m ↦ y i ^ m)) := heq_pi.symm
    _ = ∑ p ∈ Finset.antidiagonal a, MvPowerSeries.coeff p.1 (∏ i : Fin k, u i) *
          ∑ d ∈ s, MvPowerSeries.coeff d (multinomialSeries k) *
            MvPowerSeries.coeff p.2 (d.prod fun i m ↦ y i ^ m) := hsum_comm.symm
    _ = ∑ p ∈ Finset.antidiagonal a, MvPowerSeries.coeff p.1 (∏ i : Fin k, u i) *
          ∑ᶠ d : Fin k →₀ ℕ, MvPowerSeries.coeff d (multinomialSeries k) *
            MvPowerSeries.coeff p.2 (d.prod fun i m ↦ y i ^ m) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hfin_sum p hp]

/-- Stanley's Exercise 2.12 generating function identity `(stanex)` in `MvPowerSeries (Fin k) ℤ`. -/
theorem derangementPowerSeriesInt_mul_eq_one (k : ℕ) :
    derangementPowerSeriesInt k *
        (1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
          ((S.card : ℤ) - 1) • ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) = 1 := by
  let u : Fin k → MvPowerSeries (Fin k) ℤ := fun i ↦
    MvPowerSeries.invOfUnit (1 + (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) 1
  let y : Fin k → MvPowerSeries (Fin k) ℤ := fun i ↦ MvPowerSeries.X i * u i
  have hsub : MvPowerSeries.HasSubst y :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp [y]
  have hM : MvPowerSeries.subst y (multinomialSeries k) * (1 - ∑ i : Fin k, y i) = 1 := by
    have h := congrArg (MvPowerSeries.substAlgHom hsub) (multinomialSeries_mul_one_sub_sum_X k)
    simp only [map_mul, map_one, map_sub, map_sum, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_X hsub] at h
    exact h
  have hprod_inv : (∏ i : Fin k, u i) * ∏ i : Fin k, (1 + MvPowerSeries.X i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ MvPowerSeries.invOfUnit_mul _ 1 (by simp)
  rw [derangementPowerSeriesInt_eq_prod_inv_mul_subst, ← prod_one_add_X_mul_one_sub_sum_y]
  calc
    (∏ i : Fin k, u i) * MvPowerSeries.subst y (multinomialSeries k) *
        ((∏ i : Fin k, (1 + MvPowerSeries.X i)) * (1 - ∑ i : Fin k, y i))
        = ((∏ i : Fin k, u i) * ∏ i : Fin k, (1 + MvPowerSeries.X i)) *
            (MvPowerSeries.subst y (multinomialSeries k) * (1 - ∑ i : Fin k, y i)) := by ring
    _ = 1 := by rw [hprod_inv, hM, one_mul]

/-- Stanley's Exercise 2.12 generating function identity `(stanex)` in product-equals-one form
over `ℝ`. -/
theorem derangementPowerSeries_mul_eq_one (k : ℕ) :
    derangementPowerSeries k *
        (1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
          ((S.card : ℝ) - 1) • ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℝ)) = 1 := by
  have hmap := congrArg (MvPowerSeries.map (Int.castRingHom ℝ))
    (derangementPowerSeriesInt_mul_eq_one k)
  have hder : (derangementPowerSeriesInt k).map (Int.castRingHom ℝ) =
      derangementPowerSeries k := by ext a; simp
  have hterm (S : Finset (Fin k)) :
      (MvPowerSeries.map (Int.castRingHom ℝ)) (((S.card : ℤ) - 1) •
          ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)) =
        ((S.card : ℝ) - 1) • ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℝ) := by
    rw [zsmul_eq_mul, ← map_intCast (MvPowerSeries.C : ℤ →+* MvPowerSeries (Fin k) ℤ),
      map_mul, MvPowerSeries.map_C, eq_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      map_prod]
    simp [MvPowerSeries.smul_eq_C_mul]
  have hpoly :
      (1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
          ((S.card : ℤ) - 1) •
            ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℤ)).map (Int.castRingHom ℝ) =
        1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
          ((S.card : ℝ) - 1) • ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℝ) := by
    rw [map_sub, map_one, map_sum]
    congr 1; exact Finset.sum_congr rfl fun S _ ↦ hterm S
  simpa only [map_mul, map_one, hder, hpoly] using hmap

/-- Stanley's Exercise 2.12 generating function identity `(stanex)` in `MvPowerSeries (Fin k) ℝ`:
$\sum_{\mathbf{a} \in \mathbb{Z}_+^k} D(\mathbf{a}) x^{\mathbf{a}} =
(1 - \sum_{S \neq \emptyset} (|S| - 1) \prod_{i \in S} x_i)^{-1}$. -/
theorem derangementPowerSeries_eq_inv (k : ℕ) :
    derangementPowerSeries k =
      (1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ((S.card : ℝ) - 1) • ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℝ))⁻¹ := by
  refine (MvPowerSeries.eq_inv_iff_mul_eq_one ?_).mpr (derangementPowerSeries_mul_eq_one k)
  have hconst : MvPowerSeries.constantCoeff
      (1 - ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
        ((S.card : ℝ) - 1) • ∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin k) ℝ)) = 1 := by
    simp only [map_sub, map_one, map_sum, MvPowerSeries.constantCoeff_smul, map_prod,
      MvPowerSeries.constantCoeff_X]
    have hzero :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S.Nonempty),
          ((S.card : ℝ) - 1) • ∏ _ ∈ S, (0 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hS).2
      rw [Finset.prod_eq_zero hi rfl, smul_zero]
    rw [hzero, sub_zero]
  rw [hconst]; exact one_ne_zero

end StanleyGeneratingFunction

end Papers.arxiv_2608_00710
