module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_22666.Defs

/-!
# Equivalence of Identical and Non-Identical Sampling

Formalization of the equivalence between identically sampled and non-identically sampled
holography for fuzzy Boolean functions $f : \{0, 1\}^n \to [0, 1]$. Any $(k, \varepsilon^2 / 4)$-
holographic fuzzy Boolean function with potentially distinct coordinate sampling measures
$\mu_1, \ldots, \mu_k$ is identically sampled $(r, \varepsilon)$-holographic with respect to the
average measure $\mu = \frac{1}{k} \sum_{\ell=1}^k \mu_\ell$ whenever
$k e^{-r / k} \le \varepsilon^2 / 2$ (and in particular whenever
$r \ge k \log(2 k / \varepsilon^2)$), via a hidden-label coupon-collector coupling and Bayes
posterior averaging of the test functions. Consequently, identically sampled and non-identically
sampled holography are qualitatively equivalent.

## Main declarations

- **Average sampling measure (`BooleanFunction`)**:
  - `BooleanFunction.holographicAvgWeight`, `BooleanFunction.holographicAvgWeight_def`,
    `BooleanFunction.holographicAvgWeight_nonneg`, `BooleanFunction.sum_holographicAvgWeight`.
  - `BooleanFunction.holographicAvgMeasure`, `BooleanFunction.holographicAvgMeasure_def`,
    `BooleanFunction.instIsProbabilityMeasureHolographicAvgMeasure`,
    `BooleanFunction.holographicAvgMeasure_real_singleton`.
- **First-appearance selector and Bayes posterior test functions (`BooleanFunction`)**:
  - `BooleanFunction.firstLabelIdx`, `BooleanFunction.firstLabelIdx_def`,
    `BooleanFunction.firstLabelIdx_apply_eq`, `BooleanFunction.firstLabelIdx_le`,
    `BooleanFunction.injective_firstLabelIdx`.
  - `BooleanFunction.posteriorCoordWeight`, `BooleanFunction.posteriorCoordWeight_def`,
    `BooleanFunction.posteriorCoordWeight_nonneg`, `BooleanFunction.sum_posteriorCoordWeight`,
    `BooleanFunction.holographicAvgWeight_mul_posteriorCoordWeight`.
  - `BooleanFunction.posteriorTupleWeight`, `BooleanFunction.posteriorTupleWeight_def`,
    `BooleanFunction.posteriorTupleWeight_nonneg`, `BooleanFunction.sum_posteriorTupleWeight`,
    `BooleanFunction.prod_holographicAvgMeasure_mul_posteriorTupleWeight`.
  - `BooleanFunction.labelledRecon`, `BooleanFunction.labelledRecon_def`,
    `BooleanFunction.labelledRecon_of_surjective`,
    `BooleanFunction.labelledRecon_of_not_surjective`, `BooleanFunction.labelledRecon_mem_Icc`.
  - `BooleanFunction.holographicPosteriorTest`, `BooleanFunction.holographicPosteriorTest_def`,
    `BooleanFunction.holographicPosteriorTest_mem_Icc`,
    `BooleanFunction.integral_abs_sub_holographicPosteriorTest_le`.
- **Quantitative conversion and qualitative equivalence (`BooleanFunction`)**:
  - `BooleanFunction.pos_of_mul_exp_neg_div_le`: `(k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤
    ε ^ 2 / 2` forces `0 < r` when `0 < k` and `ε ∈ (0, 1)`.
  - `BooleanFunction.IsHolographic.isIdSampledHolographic_of_exp_le`: quantitative conversion under
    `(k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2`.
  - `BooleanFunction.IsHolographic.isIdSampledHolographic_toNat_of_exp_le`: integer-indexed
    formulation for `r : ℤ`.
  - `BooleanFunction.IsHolographic.isIdSampledHolographic_of_log_le`: logarithmic sample-count
    sufficient condition `(k : ℝ) * Real.log (2 * (k : ℝ) / ε ^ 2) ≤ (r : ℝ)`.
  - `BooleanFunction.idSampleCount`, `BooleanFunction.idSampleCount_def`,
    `BooleanFunction.idSampleCount_pos`, `BooleanFunction.IsHolographic.isIdSampledHolographic`.
  - `BooleanFunction.IsHolographic.isIdSampledHolographic_of_zero`: zero-query (`k = 0`) transfer
    in positive dimension `0 < n`.
  - `BooleanFunction.qualitativelyImplies_isIdSampledHolographic_isHolographic`,
    `BooleanFunction.qualitativelyImplies_isHolographic_isIdSampledHolographic`,
    `BooleanFunction.qualitativelyEquivalent_isIdSampledHolographic_isHolographic`.
  - `BooleanFunction.idSampling_benchmark_fin4`: concrete intended-domain check on `Fin 4 → Bool`
    with non-identical sampling measures and zero-mass coordinates.

## Source correspondence

Formalized from Balázs Szegedy, *"Holographic functions and neural networks"*,
`arXiv:2605.22666v1` (`holoarxiv.tex`):

- Section 7 (`\label{sec:idvsnonid}`,
  lines 752–1008):
  - Average measure construction (lines 817–820): `BooleanFunction.holographicAvgWeight`,
    `BooleanFunction.holographicAvgMeasure`.
  - Coupon-collector first-occurrence indices and posterior test functions (lines 834–936):
    `BooleanFunction.firstLabelIdx`, `BooleanFunction.posteriorCoordWeight`,
    `BooleanFunction.posteriorTupleWeight`, `BooleanFunction.labelledRecon`,
    `BooleanFunction.holographicPosteriorTest`,
    `BooleanFunction.integral_abs_sub_holographicPosteriorTest_le`.
  - Quantitative identically sampled holography bounds (lines 771–790, 938–1008):
    `BooleanFunction.pos_of_mul_exp_neg_div_le`,
    `BooleanFunction.IsHolographic.isIdSampledHolographic_of_exp_le`,
    `BooleanFunction.IsHolographic.isIdSampledHolographic_toNat_of_exp_le`,
    `BooleanFunction.IsHolographic.isIdSampledHolographic_of_log_le`,
    `BooleanFunction.idSampleCount`, `BooleanFunction.IsHolographic.isIdSampledHolographic`.
  - Qualitative equivalence of identical and non-identical sampling (lines 791–794):
    `BooleanFunction.qualitativelyImplies_isIdSampledHolographic_isHolographic`,
    `BooleanFunction.qualitativelyImplies_isHolographic_isIdSampledHolographic`,
    `BooleanFunction.qualitativelyEquivalent_isIdSampledHolographic_isHolographic`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace BooleanFunction

open scoped BigOperators

/-! ### Average Sampling Measure -/

section AverageMeasure

private lemma sum_measureReal_singleton_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure ν] :
    ∑ a : α, ν.real {a} = 1 := by
  rw [MeasureTheory.sum_measureReal_singleton (Finset.univ : Finset α)]
  simp

private lemma sum_prod_measureReal_singleton_univ {ι : Type*} [Fintype ι] {α : ι → Type*}
    [Fintype (∀ i, α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (ν : ∀ i, MeasureTheory.Measure (α i)) [∀ i, MeasureTheory.IsProbabilityMeasure (ν i)] :
    ∑ s : ∀ i, α i, ∏ i : ι, (ν i).real {s i} = 1 := by
  simpa using (measureReal_pi_eq_sum ν Set.univ).symm

/-- Average coordinate weight `(k : ℝ)⁻¹ * ∑ l : Fin k, (μ l).real {u}` of a tuple of `k`
coordinate measures on `Fin n`. -/
def holographicAvgWeight {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n)) (u : Fin n) : ℝ :=
  (k : ℝ)⁻¹ * ∑ l : Fin k, (μ l).real {u}

lemma holographicAvgWeight_def {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (u : Fin n) :
    holographicAvgWeight μ u = (k : ℝ)⁻¹ * ∑ l : Fin k, (μ l).real {u} := by rfl

/-- Average coordinate weights are always nonnegative. -/
lemma holographicAvgWeight_nonneg {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (u : Fin n) : 0 ≤ holographicAvgWeight μ u := by
  rw [holographicAvgWeight_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg)

/-- When `0 < k` and each `μ l` is a probability measure on `Fin n`, the average coordinate weights
sum to `1`. -/
lemma sum_holographicAvgWeight {n k : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)] :
    ∑ u : Fin n, holographicAvgWeight μ u = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp_rw [holographicAvgWeight_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ l : Fin k, ∑ u : Fin n, (μ l).real {u} = (k : ℝ) := by
    simp_rw [sum_measureReal_singleton_univ]
    simp
  rw [hsum, inv_mul_cancel₀ hk_ne]

/-- The average probability measure `μ = (1 / k) ∑ l, μ l` on `Fin n` associated to `k > 0`
coordinate sampling probability measures. -/
def holographicAvgMeasure {n k : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)] : MeasureTheory.Measure (Fin n) :=
  probMeasureOfWeights (holographicAvgWeight μ) (holographicAvgWeight_nonneg μ)
    (sum_holographicAvgWeight hk μ)

lemma holographicAvgMeasure_def {n k : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)] :
    holographicAvgMeasure hk μ =
      probMeasureOfWeights (holographicAvgWeight μ) (holographicAvgWeight_nonneg μ)
        (sum_holographicAvgWeight hk μ) := by rfl

/-- `holographicAvgMeasure` is a probability measure on `Fin n`. -/
instance instIsProbabilityMeasureHolographicAvgMeasure {n k : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)] :
    MeasureTheory.IsProbabilityMeasure (holographicAvgMeasure hk μ) := by
  rw [holographicAvgMeasure_def]
  infer_instance

@[simp, grind =]
lemma holographicAvgMeasure_real_singleton {n k : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)] (u : Fin n) :
    (holographicAvgMeasure hk μ).real {u} = (k : ℝ)⁻¹ * ∑ l : Fin k, (μ l).real {u} := by
  rw [holographicAvgMeasure_def, probMeasureOfWeights_real_singleton, holographicAvgWeight_def]

end AverageMeasure

/-! ### First-Appearance Selector and Bayes Posterior Test Functions -/

section PosteriorTest

/-- For a surjective label sequence `i : Fin r → Fin k` and a label `l : Fin k`, the minimum sample
index `j : Fin r` satisfying `i j = l`. -/
def firstLabelIdx {k r : ℕ} {i : Fin r → Fin k} (hi : Function.Surjective i) (l : Fin k) : Fin r :=
  (Finset.univ.filter (fun j : Fin r ↦ i j = l)).min'
    (let ⟨j, hj⟩ := hi l; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

lemma firstLabelIdx_def {k r : ℕ} {i : Fin r → Fin k} (hi : Function.Surjective i) (l : Fin k) :
    firstLabelIdx hi l =
      (Finset.univ.filter (fun j : Fin r ↦ i j = l)).min'
        (let ⟨j, hj⟩ := hi l; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) := by rfl

/-- Evaluating `i` at `firstLabelIdx hi l` recovers `l`. -/
lemma firstLabelIdx_apply_eq {k r : ℕ} {i : Fin r → Fin k} (hi : Function.Surjective i)
    (l : Fin k) : i (firstLabelIdx hi l) = l := by
  let S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ i j = l)
  have hne : S.Nonempty :=
    let ⟨j, hj⟩ := hi l; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hmem : S.min' hne ∈ S := Finset.min'_mem S hne
  rw [firstLabelIdx_def]
  exact (Finset.mem_filter.mp hmem).2

/-- `firstLabelIdx hi l` is less than or equal to every index `j` with `i j = l`. -/
lemma firstLabelIdx_le {k r : ℕ} {i : Fin r → Fin k} (hi : Function.Surjective i)
    (l : Fin k) {j : Fin r} (hj : i j = l) : firstLabelIdx hi l ≤ j := by
  let S : Finset (Fin r) := Finset.univ.filter (fun m : Fin r ↦ i m = l)
  have hne : S.Nonempty :=
    let ⟨m, hm⟩ := hi l; ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  rw [firstLabelIdx_def]
  exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- `firstLabelIdx hi` is injective, as `i` is a left inverse to it. -/
theorem injective_firstLabelIdx {k r : ℕ} {i : Fin r → Fin k} (hi : Function.Surjective i) :
    Function.Injective (firstLabelIdx hi) :=
  Function.LeftInverse.injective (firstLabelIdx_apply_eq hi)

/-- Single-coordinate Bayes posterior weight on label `l : Fin k` given sampled location `u : Fin n`
under uniform hidden label choice and coordinate measures `μ`, defaulting to `(k : ℝ)⁻¹` when
`∑ m, (μ m).real {u} = 0`. -/
def posteriorCoordWeight {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (u : Fin n) (l : Fin k) : ℝ :=
  if ∑ m : Fin k, (μ m).real {u} = 0 then (k : ℝ)⁻¹
  else (μ l).real {u} / ∑ m : Fin k, (μ m).real {u}

lemma posteriorCoordWeight_def {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (u : Fin n) (l : Fin k) :
    posteriorCoordWeight μ u l =
      if ∑ m : Fin k, (μ m).real {u} = 0 then (k : ℝ)⁻¹
      else (μ l).real {u} / ∑ m : Fin k, (μ m).real {u} := by rfl

/-- Single-coordinate posterior weights are nonnegative. -/
lemma posteriorCoordWeight_nonneg {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (u : Fin n) (l : Fin k) : 0 ≤ posteriorCoordWeight μ u l := by
  rw [posteriorCoordWeight_def]
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg k)
  · exact div_nonneg MeasureTheory.measureReal_nonneg
      (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg)

/-- For `0 < k`, the single-coordinate posterior weights over `l : Fin k` sum to `1` at every
coordinate `u : Fin n`. -/
lemma sum_posteriorCoordWeight {n k : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n)) (u : Fin n) :
    ∑ l : Fin k, posteriorCoordWeight μ u l = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp_rw [posteriorCoordWeight_def]
  by_cases h0 : ∑ m : Fin k, (μ m).real {u} = 0
  · simp [h0, hk_ne]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_div, div_self h0]

/-- Single-coordinate Bayes identity: multiplying the average coordinate weight at `u` by the
posterior weight of label `l` recovers the joint weight `(k : ℝ)⁻¹ * (μ l).real {u}` unconditionally
(including when `∑ m, (μ m).real {u} = 0`). -/
theorem holographicAvgWeight_mul_posteriorCoordWeight {n k : ℕ}
    (μ : Fin k → MeasureTheory.Measure (Fin n)) (u : Fin n) (l : Fin k) :
    holographicAvgWeight μ u * posteriorCoordWeight μ u l = (k : ℝ)⁻¹ * (μ l).real {u} := by
  rw [holographicAvgWeight_def, posteriorCoordWeight_def]
  by_cases h0 : ∑ m : Fin k, (μ m).real {u} = 0
  · have hl0 : (μ l).real {u} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ MeasureTheory.measureReal_nonneg)).mp h0 l
        (Finset.mem_univ l)
    simp [h0, hl0]
  · simp only [h0, ↓reduceIte]
    rw [mul_assoc, mul_div_cancel₀ _ h0]

/-- Product posterior weight on label tuples `i : Fin r → Fin k` given sampled coordinate tuple
`t : Fin r → Fin n`. -/
def posteriorTupleWeight {n k r : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (t : Fin r → Fin n) (i : Fin r → Fin k) : ℝ :=
  ∏ j : Fin r, posteriorCoordWeight μ (t j) (i j)

lemma posteriorTupleWeight_def {n k r : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (t : Fin r → Fin n) (i : Fin r → Fin k) :
    posteriorTupleWeight μ t i = ∏ j : Fin r, posteriorCoordWeight μ (t j) (i j) := by rfl

/-- Product posterior tuple weights are nonnegative. -/
lemma posteriorTupleWeight_nonneg {n k r : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (t : Fin r → Fin n) (i : Fin r → Fin k) : 0 ≤ posteriorTupleWeight μ t i := by
  rw [posteriorTupleWeight_def]
  exact Finset.prod_nonneg fun j _ ↦ posteriorCoordWeight_nonneg μ (t j) (i j)

/-- For `0 < k`, the product posterior weights sum to `1` over all label tuples `i : Fin r → Fin k`
at every location tuple `t : Fin r → Fin n`. -/
lemma sum_posteriorTupleWeight {n k r : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n)) (t : Fin r → Fin n) :
    ∑ i : Fin r → Fin k, posteriorTupleWeight μ t i = 1 := by
  simp_rw [posteriorTupleWeight_def]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ sum_posteriorCoordWeight hk μ (t j)

/-- Tuple Bayes identity relating i.i.d. sampling from `holographicAvgMeasure` weighted by
`posteriorTupleWeight` to uniform hidden labels followed by independent conditional sampling from
`μ (i j)`. -/
theorem prod_holographicAvgMeasure_mul_posteriorTupleWeight {n k r : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)]
    (t : Fin r → Fin n) (i : Fin r → Fin k) :
    (∏ j : Fin r, (holographicAvgMeasure hk μ).real {t j}) * posteriorTupleWeight μ t i =
      ((k : ℝ)⁻¹) ^ r * ∏ j : Fin r, (μ (i j)).real {t j} := by
  rw [posteriorTupleWeight_def, ← Finset.prod_mul_distrib]
  have hcongr :
      ∏ j : Fin r, ((holographicAvgMeasure hk μ).real {t j} * posteriorCoordWeight μ (t j) (i j)) =
        ∏ j : Fin r, ((k : ℝ)⁻¹ * (μ (i j)).real {t j}) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [holographicAvgMeasure_real_singleton, ← holographicAvgWeight_def,
      holographicAvgWeight_mul_posteriorCoordWeight]
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Hidden-label test evaluation `Y_i(t, a)`: evaluates `fs` on the first-appearance coordinates
`(t ∘ firstLabelIdx hi)` and bits `(a ∘ firstLabelIdx hi)` when `i` is surjective, and `0`
otherwise. -/
def labelledRecon {n k r : ℕ} (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (i : Fin r → Fin k) (t : Fin r → Fin n) (a : Fin r → Bool) : ℝ :=
  if hi : Function.Surjective i then fs (t ∘ firstLabelIdx hi) (a ∘ firstLabelIdx hi) else 0

lemma labelledRecon_def {n k r : ℕ} (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (i : Fin r → Fin k) (t : Fin r → Fin n) (a : Fin r → Bool) :
    labelledRecon fs i t a =
      if hi : Function.Surjective i then fs (t ∘ firstLabelIdx hi) (a ∘ firstLabelIdx hi)
      else 0 := by rfl

lemma labelledRecon_of_surjective {n k r : ℕ} (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    {i : Fin r → Fin k} (hi : Function.Surjective i) (t : Fin r → Fin n) (a : Fin r → Bool) :
    labelledRecon fs i t a = fs (t ∘ firstLabelIdx hi) (a ∘ firstLabelIdx hi) := by
  rw [labelledRecon_def]
  simp [hi]

lemma labelledRecon_of_not_surjective {n k r : ℕ} (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    {i : Fin r → Fin k} (hi : ¬ Function.Surjective i) (t : Fin r → Fin n) (a : Fin r → Bool) :
    labelledRecon fs i t a = 0 := by
  rw [labelledRecon_def]
  simp [hi]

/-- If `fs` takes values in `[0, 1]`, then `labelledRecon fs i t a` also lies in `[0, 1]`. -/
lemma labelledRecon_mem_Icc {n k r : ℕ} {fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ}
    (hfs : ∀ s b, fs s b ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin r → Fin k) (t : Fin r → Fin n) (a : Fin r → Bool) :
    labelledRecon fs i t a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [labelledRecon_def]
  split_ifs with hi
  · exact hfs _ _
  · exact ⟨le_rfl, zero_le_one⟩

/-- Deterministic posterior-averaged test function `g_t(a) = ∑ i, posteriorTupleWeight μ t i *
labelledRecon fs i t a` depending only on the observed locations `t` and bits `a`. -/
def holographicPosteriorTest {n k r : ℕ}
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (t : Fin r → Fin n) (a : Fin r → Bool) : ℝ :=
  ∑ i : Fin r → Fin k, posteriorTupleWeight μ t i * labelledRecon fs i t a

lemma holographicPosteriorTest_def {n k r : ℕ}
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (t : Fin r → Fin n) (a : Fin r → Bool) :
    holographicPosteriorTest μ fs t a =
      ∑ i : Fin r → Fin k, posteriorTupleWeight μ t i * labelledRecon fs i t a := by rfl

/-- When `0 < k` and `fs` takes values in `[0, 1]`, the posterior-averaged test function
`holographicPosteriorTest μ fs` takes values in `[0, 1]`. -/
theorem holographicPosteriorTest_mem_Icc {n k r : ℕ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    {fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ}
    (hfs : ∀ s b, fs s b ∈ Set.Icc (0 : ℝ) 1)
    (t : Fin r → Fin n) (a : Fin r → Bool) :
    holographicPosteriorTest μ fs t a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [holographicPosteriorTest_def]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (posteriorTupleWeight_nonneg μ t i)
    (labelledRecon_mem_Icc hfs i t a).1, ?_⟩
  calc ∑ i : Fin r → Fin k, posteriorTupleWeight μ t i * labelledRecon fs i t a
      ≤ ∑ i : Fin r → Fin k, posteriorTupleWeight μ t i * 1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (labelledRecon_mem_Icc hfs i t a).2 (posteriorTupleWeight_nonneg μ t i)
    _ = ∑ i : Fin r → Fin k, posteriorTupleWeight μ t i := by simp
    _ = 1 := sum_posteriorTupleWeight hk μ t

end PosteriorTest

/-! ### Marginal Projection, Coupon-Collector Bound, and Conditional-Expectation `L¹` Estimate -/

section L1Estimate

/-- Marginalization over unused coordinates along an injective index map `τ : Fin k → Fin r` on a
finite product of probability measures. -/
private lemma sum_prod_measureReal_comp_of_injective {n k r : ℕ}
    (ν : Fin r → MeasureTheory.Measure (Fin n))
    [∀ j, MeasureTheory.IsProbabilityMeasure (ν j)]
    {τ : Fin k → Fin r} (hτ : Function.Injective τ)
    (φ : (Fin k → Fin n) → ℝ) :
    ∑ t : Fin r → Fin n, (∏ j : Fin r, (ν j).real {t j}) * φ (t ∘ τ) =
      ∑ s : Fin k → Fin n, (∏ l : Fin k, (ν (τ l)).real {s l}) * φ s := by
  classical
  let p : Fin r → Prop := fun j ↦ j ∈ Set.range τ
  let eRange : Fin k ≃ {j : Fin r // p j} := Equiv.ofInjective τ hτ
  let eIdx : Fin k ⊕ {j : Fin r // ¬ p j} ≃ Fin r :=
    (Equiv.sumCongr eRange (Equiv.refl _)).trans (Equiv.sumCompl p)
  have heIdx_inl : ∀ l : Fin k, eIdx (Sum.inl l) = τ l := fun _ ↦ rfl
  have heIdx_inr : ∀ j : {j : Fin r // ¬ p j}, eIdx (Sum.inr j) = j.1 := fun _ ↦ rfl
  let eFun : ((Fin k → Fin n) × ({j : Fin r // ¬ p j} → Fin n)) ≃ (Fin r → Fin n) :=
    (Equiv.sumArrowEquivProdArrow (Fin k) {j : Fin r // ¬ p j} (Fin n)).symm.trans
      (Equiv.arrowCongr eIdx (Equiv.refl (Fin n)))
  have heFun_comp : ∀ su : (Fin k → Fin n) × ({j : Fin r // ¬ p j} → Fin n),
      eFun su ∘ τ = su.1 := by
    intro su
    funext l
    change (Sum.elim su.1 su.2) (eIdx.symm (τ l)) = su.1 l
    rw [← heIdx_inl l, eIdx.symm_apply_apply]
    rfl
  have heFun_prod : ∀ su : (Fin k → Fin n) × ({j : Fin r // ¬ p j} → Fin n),
      ∏ j : Fin r, (ν j).real {eFun su j} =
        (∏ l : Fin k, (ν (τ l)).real {su.1 l}) *
          ∏ j : {j : Fin r // ¬ p j}, (ν j.1).real {su.2 j} := by
    intro su
    rw [← eIdx.prod_comp (fun j ↦ (ν j).real {eFun su j}), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      change (ν (eIdx (Sum.inl l))).real {(Sum.elim su.1 su.2) (eIdx.symm (eIdx (Sum.inl l)))} =
        (ν (τ l)).real {su.1 l}
      rw [eIdx.symm_apply_apply, heIdx_inl]
      rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      change (ν (eIdx (Sum.inr j))).real {(Sum.elim su.1 su.2) (eIdx.symm (eIdx (Sum.inr j)))} =
        (ν j.1).real {su.2 j}
      rw [eIdx.symm_apply_apply, heIdx_inr]
      rfl
  rw [← eFun.sum_comp]
  simp_rw [heFun_comp, heFun_prod]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrest :
      ∑ u : {j : Fin r // ¬ p j} → Fin n, ∏ j : {j : Fin r // ¬ p j}, (ν j.1).real {u j} = 1 :=
    sum_prod_measureReal_singleton_univ (fun j : {j : Fin r // ¬ p j} ↦ ν j.1)
  calc ∑ u : {j : Fin r // ¬ p j} → Fin n,
        ((∏ l : Fin k, (ν (τ l)).real {s l}) *
          ∏ j : {j : Fin r // ¬ p j}, (ν j.1).real {u j}) * φ s
      = ((∏ l : Fin k, (ν (τ l)).real {s l}) * φ s) *
          ∑ u : {j : Fin r // ¬ p j} → Fin n, ∏ j : {j : Fin r // ¬ p j}, (ν j.1).real {u j} := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring
    _ = (∏ l : Fin k, (ν (τ l)).real {s l}) * φ s := by rw [hrest, mul_one]

/-- Expected `L¹` recovery error under `Measure.pi μ` is at most `2 * α` when `f` and `fs` take
values in `[0, 1]` and `|f x - fs s (x ∘ s)| ≤ α` holds with probability at least `1 - α`. -/
private lemma sum_prod_abs_sub_le_two_mul {n k : ℕ} {α : ℝ} {f : (Fin n → Bool) → ℝ}
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (hf : IsFuzzyBoolean f)
    (hfs : ∀ s b, fs s b ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 ≤ α)
    (x : Fin n → Bool)
    (hprob : 1 - α ≤ (MeasureTheory.Measure.pi μ).real
      {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ α}) :
    ∑ s : Fin k → Fin n, (∏ l : Fin k, (μ l).real {s l}) * |fs s (x ∘ s) - f x| ≤ 2 * α := by
  let Good : Set (Fin k → Fin n) := {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ α}
  let w : (Fin k → Fin n) → ℝ := fun s ↦ ∏ l : Fin k, (μ l).real {s l}
  have hw_nonneg : ∀ s : Fin k → Fin n, 0 ≤ w s :=
    fun s ↦ Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
  have hpt : ∀ s : Fin k → Fin n,
      w s * |fs s (x ∘ s) - f x| ≤ α * w s + Goodᶜ.indicator w s := by
    intro s
    rw [abs_sub_comm]
    by_cases hs : s ∈ Good
    · have hle : |f x - fs s (x ∘ s)| ≤ α := hs
      have hind : Goodᶜ.indicator w s = 0 := Set.indicator_of_notMem (not_not.mpr hs) w
      rw [hind, add_zero, mul_comm α (w s)]
      exact mul_le_mul_of_nonneg_left hle (hw_nonneg s)
    · have hle1 : |f x - fs s (x ∘ s)| ≤ 1 := hf.abs_sub_le_one x (hfs s (x ∘ s))
      have hind : Goodᶜ.indicator w s = w s := Set.indicator_of_mem hs w
      rw [hind]
      calc w s * |f x - fs s (x ∘ s)|
          ≤ w s * 1 := mul_le_mul_of_nonneg_left hle1 (hw_nonneg s)
        _ = w s := mul_one _
        _ ≤ α * w s + w s := le_add_of_nonneg_left (mul_nonneg hα (hw_nonneg s))
  have hsum_w : ∑ s : Fin k → Fin n, w s = 1 := sum_prod_measureReal_singleton_univ μ
  have hsum_compl : ∑ s : Fin k → Fin n, Goodᶜ.indicator w s ≤ α := by
    rw [← measureReal_pi_eq_sum μ Goodᶜ,
      MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith
  calc ∑ s : Fin k → Fin n, w s * |fs s (x ∘ s) - f x|
      ≤ ∑ s : Fin k → Fin n, (α * w s + Goodᶜ.indicator w s) :=
        Finset.sum_le_sum fun s _ ↦ hpt s
    _ = α * (∑ s : Fin k → Fin n, w s) + ∑ s : Fin k → Fin n, Goodᶜ.indicator w s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ α * 1 + α := by rw [hsum_w]; linarith
    _ = 2 * α := by ring

/-- Coupon-collector union bound on the uniform probability of non-surjective label sequences
`i : Fin r → Fin k`: `# {i | ¬ Surjective i} * k⁻ʳ ≤ k * exp (- r / k)`. -/
private lemma card_not_surjective_mul_inv_pow_le {k r : ℕ} (hk : 0 < k) :
    ((Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i)).card : ℝ) *
      ((k : ℝ)⁻¹) ^ r ≤ (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let Bad : Finset (Fin r → Fin k) :=
    Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i)
  let Miss : Fin k → Finset (Fin r → Fin k) :=
    fun l ↦ Fintype.piFinset (fun _ : Fin r ↦ Finset.univ.erase l)
  have hsub : Bad ⊆ Finset.univ.biUnion Miss := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hnot : ¬ ∀ l : Fin k, ∃ j : Fin r, i j = l := hi.2
    push Not at hnot
    obtain ⟨l, hl⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_erase.mpr ⟨hl j, Finset.mem_univ _⟩⟩
  have hcard_miss : ∀ l : Fin k, (Miss l).card = (k - 1) ^ r := by
    intro l
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  have hcard_nat : Bad.card ≤ k * (k - 1) ^ r := by
    calc Bad.card
        ≤ (Finset.univ.biUnion Miss).card := Finset.card_le_card hsub
      _ ≤ ∑ l : Fin k, (Miss l).card := Finset.card_biUnion_le
      _ = ∑ _l : Fin k, (k - 1) ^ r := Finset.sum_congr rfl fun l _ ↦ hcard_miss l
      _ = k * (k - 1) ^ r := by simp
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hcard_real : (Bad.card : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) ^ r := by
    have hcast : (Bad.card : ℝ) ≤ ((k * (k - 1) ^ r : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    simpa [Nat.cast_mul, Nat.cast_pow, hk1_cast] using hcast
  have hratio : ((k : ℝ) - 1) * (k : ℝ)⁻¹ = 1 - (k : ℝ)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hk_ne, one_mul]
  have h1_nonneg : 0 ≤ 1 - (k : ℝ)⁻¹ := by
    have hinv_le : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)
    linarith
  have h1_exp : 1 - (k : ℝ)⁻¹ ≤ Real.exp (-(k : ℝ)⁻¹) := by
    have hlin : 1 - (k : ℝ)⁻¹ ≤ - (k : ℝ)⁻¹ + 1 := by ring_nf; exact le_rfl
    exact hlin.trans (Real.add_one_le_exp (-(k : ℝ)⁻¹))
  have hpow_exp : (1 - (k : ℝ)⁻¹) ^ r ≤ Real.exp (-(r : ℝ) / (k : ℝ)) := by
    calc (1 - (k : ℝ)⁻¹) ^ r
        ≤ (Real.exp (-(k : ℝ)⁻¹)) ^ r := pow_le_pow_left₀ h1_nonneg h1_exp r
      _ = Real.exp ((r : ℝ) * (-(k : ℝ)⁻¹)) := (Real.exp_nat_mul _ r).symm
      _ = Real.exp (-(r : ℝ) / (k : ℝ)) := by ring_nf
  calc (Bad.card : ℝ) * ((k : ℝ)⁻¹) ^ r
      ≤ ((k : ℝ) * ((k : ℝ) - 1) ^ r) * ((k : ℝ)⁻¹) ^ r :=
        mul_le_mul_of_nonneg_right hcard_real (pow_nonneg (inv_nonneg.mpr hk_pos.le) r)
    _ = (k : ℝ) * (((k : ℝ) - 1) * (k : ℝ)⁻¹) ^ r := by rw [mul_assoc, ← mul_pow]
    _ = (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ r := by rw [hratio]
    _ ≤ (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_exp hk_pos.le

/-- Finite-sum `L¹` error bound for `holographicPosteriorTest` under `r` i.i.d. samples from
`holographicAvgMeasure`. -/
private lemma sum_prod_abs_sub_holographicPosteriorTest_le {n k r : ℕ} {α : ℝ}
    {f : (Fin n → Bool) → ℝ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (hf : IsFuzzyBoolean f)
    (hfs : ∀ s b, fs s b ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 ≤ α)
    (x : Fin n → Bool)
    (hprob : 1 - α ≤ (MeasureTheory.Measure.pi μ).real
      {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ α}) :
    ∑ t : Fin r → Fin n,
        (∏ j : Fin r, (holographicAvgMeasure hk μ).real {t j}) *
          |holographicPosteriorTest μ fs t (x ∘ t) - f x| ≤
      2 * α + (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hinv_pow_nonneg : 0 ≤ ((k : ℝ)⁻¹) ^ r := pow_nonneg (inv_nonneg.mpr hk_pos.le) r
  let μAvg : MeasureTheory.Measure (Fin n) := holographicAvgMeasure hk μ
  have hjensen : ∀ t : Fin r → Fin n,
      |holographicPosteriorTest μ fs t (x ∘ t) - f x| ≤
        ∑ i : Fin r → Fin k,
          posteriorTupleWeight μ t i * |labelledRecon fs i t (x ∘ t) - f x| := by
    intro t
    have hdiff : holographicPosteriorTest μ fs t (x ∘ t) - f x =
        ∑ i : Fin r → Fin k,
          posteriorTupleWeight μ t i * (labelledRecon fs i t (x ∘ t) - f x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_posteriorTupleWeight hk μ t, one_mul, holographicPosteriorTest_def]
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (posteriorTupleWeight_nonneg μ t i)]
  have hstep1 :
      ∑ t : Fin r → Fin n,
          (∏ j : Fin r, μAvg.real {t j}) * |holographicPosteriorTest μ fs t (x ∘ t) - f x| ≤
        ∑ i : Fin r → Fin k, ((k : ℝ)⁻¹) ^ r *
          ∑ t : Fin r → Fin n,
            (∏ j : Fin r, (μ (i j)).real {t j}) * |labelledRecon fs i t (x ∘ t) - f x| := by
    calc ∑ t : Fin r → Fin n,
          (∏ j : Fin r, μAvg.real {t j}) * |holographicPosteriorTest μ fs t (x ∘ t) - f x|
        ≤ ∑ t : Fin r → Fin n, (∏ j : Fin r, μAvg.real {t j}) *
            ∑ i : Fin r → Fin k,
              posteriorTupleWeight μ t i * |labelledRecon fs i t (x ∘ t) - f x| := by
          refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hjensen t) ?_
          exact Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
      _ = ∑ i : Fin r → Fin k, ∑ t : Fin r → Fin n,
            ((∏ j : Fin r, μAvg.real {t j}) * posteriorTupleWeight μ t i) *
              |labelledRecon fs i t (x ∘ t) - f x| := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ i : Fin r → Fin k, ((k : ℝ)⁻¹) ^ r *
            ∑ t : Fin r → Fin n,
              (∏ j : Fin r, (μ (i j)).real {t j}) * |labelledRecon fs i t (x ∘ t) - f x| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [prod_holographicAvgMeasure_mul_posteriorTupleWeight hk μ t i, mul_assoc]
  let term : (Fin r → Fin k) → ℝ := fun i ↦ ((k : ℝ)⁻¹) ^ r *
    ∑ t : Fin r → Fin n,
      (∏ j : Fin r, (μ (i j)).real {t j}) * |labelledRecon fs i t (x ∘ t) - f x|
  have hsplit : ∑ i : Fin r → Fin k, term i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ Function.Surjective i), term i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i), term i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin r → Fin k ↦ Function.Surjective i) term).symm
  have hsurj_part :
      ∑ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ Function.Surjective i), term i ≤
        2 * α := by
    have hterm_surj : ∀ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ Function.Surjective i),
        term i ≤ ((k : ℝ)⁻¹) ^ r * (2 * α) := by
      intro i hi
      have hsurj : Function.Surjective i := (Finset.mem_filter.mp hi).2
      dsimp only [term]
      refine mul_le_mul_of_nonneg_left ?_ hinv_pow_nonneg
      have hrew : ∀ t : Fin r → Fin n,
          |labelledRecon fs i t (x ∘ t) - f x| =
            |fs (t ∘ firstLabelIdx hsurj) (x ∘ (t ∘ firstLabelIdx hsurj)) - f x| := by
        intro t
        rw [labelledRecon_of_surjective fs hsurj t (x ∘ t), Function.comp_assoc]
      simp_rw [hrew]
      have hmarg := sum_prod_measureReal_comp_of_injective (fun j : Fin r ↦ μ (i j))
        (injective_firstLabelIdx hsurj) (fun s : Fin k → Fin n ↦ |fs s (x ∘ s) - f x|)
      simp_rw [firstLabelIdx_apply_eq] at hmarg
      rw [hmarg]
      exact sum_prod_abs_sub_le_two_mul μ fs hf hfs hα x hprob
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ Function.Surjective i), term i
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ Function.Surjective i),
            ((k : ℝ)⁻¹) ^ r * (2 * α) := Finset.sum_le_sum hterm_surj
      _ ≤ ∑ _i : Fin r → Fin k, ((k : ℝ)⁻¹) ^ r * (2 * α) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg hinv_pow_nonneg (by linarith)
      _ = ((k : ℝ) ^ r) * (((k : ℝ)⁻¹) ^ r * (2 * α)) := by
          simp [Fintype.card_pi, Fintype.card_fin]
      _ = 2 * α := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk_ne, one_pow, one_mul]
  have hbad_part :
      ∑ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i), term i ≤
        (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) := by
    have hterm_bad : ∀ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i),
        term i ≤ ((k : ℝ)⁻¹) ^ r := by
      intro i hi
      have hnsurj : ¬ Function.Surjective i := (Finset.mem_filter.mp hi).2
      dsimp only [term]
      have hfx_le : |0 - f x| ≤ 1 := by
        rw [zero_sub, abs_neg, abs_of_nonneg (hf.nonneg x)]
        exact hf.le_one x
      have hinner : ∑ t : Fin r → Fin n,
          (∏ j : Fin r, (μ (i j)).real {t j}) * |labelledRecon fs i t (x ∘ t) - f x| ≤ 1 := by
        calc ∑ t : Fin r → Fin n,
              (∏ j : Fin r, (μ (i j)).real {t j}) * |labelledRecon fs i t (x ∘ t) - f x|
            = ∑ t : Fin r → Fin n, (∏ j : Fin r, (μ (i j)).real {t j}) * |0 - f x| := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [labelledRecon_of_not_surjective fs hnsurj]
          _ = (∑ t : Fin r → Fin n, ∏ j : Fin r, (μ (i j)).real {t j}) * |0 - f x| :=
              (Finset.sum_mul _ _ _).symm
          _ = 1 * |0 - f x| := by
              rw [sum_prod_measureReal_singleton_univ (fun j : Fin r ↦ μ (i j))]
          _ ≤ 1 := by linarith
      calc ((k : ℝ)⁻¹) ^ r * ∑ t : Fin r → Fin n,
            (∏ j : Fin r, (μ (i j)).real {t j}) * |labelledRecon fs i t (x ∘ t) - f x|
          ≤ ((k : ℝ)⁻¹) ^ r * 1 := mul_le_mul_of_nonneg_left hinner hinv_pow_nonneg
        _ = ((k : ℝ)⁻¹) ^ r := mul_one _
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i), term i
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i),
            ((k : ℝ)⁻¹) ^ r := Finset.sum_le_sum hterm_bad
      _ = ((Finset.univ.filter (fun i : Fin r → Fin k ↦ ¬ Function.Surjective i)).card : ℝ) *
            ((k : ℝ)⁻¹) ^ r := by simp
      _ ≤ (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) := card_not_surjective_mul_inv_pow_le hk
  exact hstep1.trans (by linarith [hsplit, hsurj_part, hbad_part])

/-- Conditional-expectation `L¹` bound for identically sampled posterior recovery: under `r`
independent samples from `holographicAvgMeasure hk μ`, the expected absolute deviation of
`holographicPosteriorTest μ fs t (x ∘ t)` from `f x` is at most
`2 * α + (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ))`. -/
theorem integral_abs_sub_holographicPosteriorTest_le {n k r : ℕ} {α : ℝ}
    {f : (Fin n → Bool) → ℝ} (hk : 0 < k)
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ l, MeasureTheory.IsProbabilityMeasure (μ l)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (hf : IsFuzzyBoolean f)
    (hfs : ∀ s b, fs s b ∈ Set.Icc (0 : ℝ) 1)
    (hα : 0 ≤ α)
    (x : Fin n → Bool)
    (hprob : 1 - α ≤ (MeasureTheory.Measure.pi μ).real
      {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ α}) :
    ∫ t : Fin r → Fin n, |holographicPosteriorTest μ fs t (x ∘ t) - f x|
        ∂(MeasureTheory.Measure.pi (fun _ : Fin r ↦ holographicAvgMeasure hk μ)) ≤
      2 * α + (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) := by
  rw [integral_pi_fintype]
  simp only [smul_eq_mul]
  exact sum_prod_abs_sub_holographicPosteriorTest_le hk μ fs hf hfs hα x hprob

end L1Estimate

/-! ### Quantitative Conversion and Qualitative Equivalence -/

section Equivalence

/-- Any integer `r : ℤ` satisfying `(k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2` for
`0 < k` and `ε ∈ (0, 1)` is strictly positive. -/
theorem pos_of_mul_exp_neg_div_le {k : ℕ} {r : ℤ} {ε : ℝ}
    (hk : 0 < k) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hr : (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2) : 0 < r := by
  by_contra hr_le
  push Not at hr_le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hr_real : (r : ℝ) ≤ 0 := Int.cast_nonpos.mpr hr_le
  have hexp_ge : 1 ≤ Real.exp (-(r : ℝ) / (k : ℝ)) := by
    refine Real.one_le_exp (div_nonneg ?_ (by linarith))
    linarith
  have hge1 : (1 : ℝ) ≤ (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) := by nlinarith
  have hlt1 : ε ^ 2 / 2 < 1 := by nlinarith [hε.1, hε.2]
  linarith

/-- If `0 < k`, `ε ∈ (0, 1)`, and `f : (Fin n → Bool) → ℝ` is a `(k, ε ^ 2 / 4)`-holographic fuzzy
Boolean function, then `f` is identically sampled `(r, ε)`-holographic for every `r : ℕ` satisfying
`(k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2`. -/
theorem IsHolographic.isIdSampledHolographic_of_exp_le
    {n k r : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hk : 0 < k) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hf : IsFuzzyBoolean f)
    (hholo : IsHolographic k (ε ^ 2 / 4) f)
    (hr : (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2) :
    IsIdSampledHolographic r ε f := by
  rw [isHolographic_def] at hholo
  obtain ⟨μ, hμ, fs, hfs, hprob⟩ := hholo
  have : ∀ l : Fin k, MeasureTheory.IsProbabilityMeasure (μ l) := hμ
  rw [isIdSampledHolographic_def]
  let μAvg : MeasureTheory.Measure (Fin n) := holographicAvgMeasure hk μ
  let g : (Fin r → Fin n) → (Fin r → Bool) → ℝ := holographicPosteriorTest μ fs
  refine ⟨μAvg, inferInstance, g, holographicPosteriorTest_mem_Icc hk μ hfs, fun x ↦ ?_⟩
  let P : MeasureTheory.Measure (Fin r → Fin n) := MeasureTheory.Measure.pi (fun _ : Fin r ↦ μAvg)
  let Good : Set (Fin r → Fin n) := {t : Fin r → Fin n | |f x - g t (x ∘ t)| ≤ ε}
  let w : (Fin r → Fin n) → ℝ := fun t ↦ ∏ j : Fin r, μAvg.real {t j}
  have hw_nonneg : ∀ t : Fin r → Fin n, 0 ≤ w t :=
    fun t ↦ Finset.prod_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
  have hmarkov_pt : ∀ t : Fin r → Fin n,
      ε * Goodᶜ.indicator w t ≤ w t * |g t (x ∘ t) - f x| := by
    intro t
    by_cases ht : t ∈ Goodᶜ
    · have hgt : ε < |f x - g t (x ∘ t)| := not_le.mp ht
      rw [Set.indicator_of_mem ht, abs_sub_comm (g t (x ∘ t)) (f x), mul_comm ε (w t)]
      exact mul_le_mul_of_nonneg_left hgt.le (hw_nonneg t)
    · rw [Set.indicator_of_notMem ht, mul_zero]
      exact mul_nonneg (hw_nonneg t) (abs_nonneg _)
  have hl1 : ∑ t : Fin r → Fin n, w t * |g t (x ∘ t) - f x| ≤ ε ^ 2 := by
    have hbound := sum_prod_abs_sub_holographicPosteriorTest_le (r := r) hk μ fs hf hfs
      (by positivity : (0 : ℝ) ≤ ε ^ 2 / 4) x (hprob x)
    linarith
  have hmul_bad : ε * P.real Goodᶜ ≤ ε * ε := by
    calc ε * P.real Goodᶜ
        = ε * ∑ t : Fin r → Fin n, Goodᶜ.indicator w t := by
          rw [measureReal_pi_eq_sum (fun _ : Fin r ↦ μAvg) Goodᶜ]
      _ = ∑ t : Fin r → Fin n, ε * Goodᶜ.indicator w t := Finset.mul_sum _ _ _
      _ ≤ ∑ t : Fin r → Fin n, w t * |g t (x ∘ t) - f x| :=
          Finset.sum_le_sum fun t _ ↦ hmarkov_pt t
      _ ≤ ε ^ 2 := hl1
      _ = ε * ε := sq ε
  have hbad_le : P.real Goodᶜ ≤ ε := le_of_mul_le_mul_left hmul_bad hε.1
  have hcompl : P.real Goodᶜ = 1 - P.real Good :=
    MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete
  linarith

/-- Integer-indexed formulation: for any `r : ℤ` satisfying
`(k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2` (which forces `0 < r`), a
`(k, ε ^ 2 / 4)`-holographic fuzzy Boolean function is identically sampled `(r.toNat, ε)`-
holographic. -/
theorem IsHolographic.isIdSampledHolographic_toNat_of_exp_le
    {n k : ℕ} {r : ℤ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hk : 0 < k) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hf : IsFuzzyBoolean f)
    (hholo : IsHolographic k (ε ^ 2 / 4) f)
    (hr : (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2) :
    IsIdSampledHolographic r.toNat ε f := by
  have hr_pos : 0 < r := pos_of_mul_exp_neg_div_le hk hε hr
  have hr_int : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_pos.le
  have hr_cast : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hr_int
  refine hholo.isIdSampledHolographic_of_exp_le hk hε hf ?_
  rwa [hr_cast]

/-- Logarithmic sample-count bound: if `0 < k`, `ε ∈ (0, 1)`, `f` is a `(k, ε ^ 2 / 4)`-holographic
fuzzy Boolean function, and `(k : ℝ) * Real.log (2 * (k : ℝ) / ε ^ 2) ≤ (r : ℝ)`, then `f` is
identically sampled `(r, ε)`-holographic. -/
theorem IsHolographic.isIdSampledHolographic_of_log_le
    {n k r : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hk : 0 < k) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hf : IsFuzzyBoolean f)
    (hholo : IsHolographic k (ε ^ 2 / 4) f)
    (hr : (k : ℝ) * Real.log (2 * (k : ℝ) / ε ^ 2) ≤ (r : ℝ)) :
    IsIdSampledHolographic r ε f := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hε_pos : 0 < ε := hε.1
  have hlog_le : Real.log (2 * (k : ℝ) / ε ^ 2) ≤ (r : ℝ) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by linarith)
  have hexp_arg : - (r : ℝ) / (k : ℝ) ≤ Real.log (ε ^ 2 / (2 * (k : ℝ))) := by
    have hneg := neg_le_neg hlog_le
    rw [← Real.log_inv (2 * (k : ℝ) / ε ^ 2), inv_div, ← neg_div] at hneg
    exact hneg
  have hexp_le : (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ)) ≤ ε ^ 2 / 2 := by
    calc (k : ℝ) * Real.exp (-(r : ℝ) / (k : ℝ))
        ≤ (k : ℝ) * Real.exp (Real.log (ε ^ 2 / (2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hk_pos.le
      _ = (k : ℝ) * (ε ^ 2 / (2 * (k : ℝ))) := by rw [Real.exp_log (by positivity)]
      _ = ε ^ 2 / 2 := by have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'; field_simp [hk_ne]
  exact hholo.isIdSampledHolographic_of_exp_le hk hε hf hexp_le

/-- Explicit coupon-collector sample-count bound `⌈(k : ℝ) * Real.log (2 * (k : ℝ) / ε ^ 2)⌉₊` for
converting `(k, ε ^ 2 / 4)`-holography into identically sampled `(r, ε)`-holography. -/
def idSampleCount (k : ℕ) (ε : ℝ) : ℕ := ⌈(k : ℝ) * Real.log (2 * (k : ℝ) / ε ^ 2)⌉₊

lemma idSampleCount_def (k : ℕ) (ε : ℝ) :
    idSampleCount k ε = ⌈(k : ℝ) * Real.log (2 * (k : ℝ) / ε ^ 2)⌉₊ := by rfl

/-- When `0 < k` and `ε ∈ (0, 1)`, `idSampleCount k ε` is strictly positive. -/
theorem idSampleCount_pos {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 < idSampleCount k ε := by
  rw [idSampleCount_def]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hε_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hε_lt1 : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
  have hgt1 : 1 < 2 * (k : ℝ) / ε ^ 2 := (one_lt_div hε_pos).mpr (by linarith)
  exact Nat.ceil_pos.mpr (mul_pos (by linarith) (Real.log_pos hgt1))

/-- Every `(k, ε ^ 2 / 4)`-holographic fuzzy Boolean function with `0 < k` and `ε ∈ (0, 1)` is
identically sampled `(idSampleCount k ε, ε)`-holographic. -/
theorem IsHolographic.isIdSampledHolographic {n k : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hk : 0 < k) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hf : IsFuzzyBoolean f)
    (hholo : IsHolographic k (ε ^ 2 / 4) f) :
    IsIdSampledHolographic (idSampleCount k ε) ε f := by
  refine hholo.isIdSampledHolographic_of_log_le hk hε hf ?_
  rw [idSampleCount_def]
  exact Nat.le_ceil _

/-- Zero-query (`k = 0`) transfer in positive dimension `0 < n`: if `f` is `(0, δ)`-holographic
with `δ < 1` and `δ ≤ ε` (`0 ≤ ε`), then `f` is identically sampled `(r, ε)`-holographic for every
`r : ℕ`. -/
theorem IsHolographic.isIdSampledHolographic_of_zero
    {n : ℕ} (hn : 0 < n) (r : ℕ) {δ ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hδ : δ < 1) (hε0 : 0 ≤ ε) (hδε : δ ≤ ε) (hholo : IsHolographic 0 δ f) :
    IsIdSampledHolographic r ε f := by
  rw [isHolographic_def] at hholo
  obtain ⟨μ₀, -, fs, hfs, hprob⟩ := hholo
  let c : ℝ := fs Fin.elim0 Fin.elim0
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := hfs Fin.elim0 Fin.elim0
  have hclose : ∀ x : Fin n → Bool, |f x - c| ≤ ε := by
    intro x
    have hle_δ : |f x - c| ≤ δ := by
      by_contra hnot
      have hempty : {s : Fin 0 → Fin n | |f x - fs s (x ∘ s)| ≤ δ} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [Subsingleton.elim s Fin.elim0, Subsingleton.elim (x ∘ Fin.elim0) Fin.elim0]
        exact hnot
      have hp := hprob x
      rw [hempty, MeasureTheory.measureReal_empty] at hp
      linarith
    exact hle_δ.trans hδε
  rw [isIdSampledHolographic_def]
  refine ⟨MeasureTheory.Measure.dirac ⟨0, hn⟩, inferInstance, fun _ _ ↦ c, fun _ _ ↦ hc_mem,
    fun x ↦ ?_⟩
  have huniv : {t : Fin r → Fin n | |f x - c| ≤ ε} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ hclose x
  rw [huniv, MeasureTheory.probReal_univ]
  linarith

/-- Identically sampled holography qualitatively implies general (non-identically sampled)
holography. -/
theorem qualitativelyImplies_isIdSampledHolographic_isHolographic :
    QualitativelyImplies IsIdSampledHolographic IsHolographic := by
  rw [qualitativelyImplies_def]
  exact fun ε hε ↦ ⟨ε, hε, fun K ↦ ⟨K, fun {_} _ {_} _ hId ↦ hId.isHolographic⟩⟩

/-- General (non-identically sampled) holography qualitatively implies identically sampled
holography. -/
theorem qualitativelyImplies_isHolographic_isIdSampledHolographic :
    QualitativelyImplies IsHolographic IsIdSampledHolographic := by
  rw [qualitativelyImplies_def]
  intro ε hε
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_lt1 : ε₀ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  have hε₀_mem : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₀_pos, hε₀_lt1⟩
  have hε₀_le : ε₀ ≤ ε := min_le_left ε (1 / 2)
  let δ : ℝ := ε₀ ^ 2 / 4
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; nlinarith
  have hδ_le_ε : δ ≤ ε := by dsimp only [δ]; nlinarith
  refine ⟨δ, hδ_pos, fun K ↦ ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨1, fun {_} hn {_} _ hholo ↦
      hholo.isIdSampledHolographic_of_zero hn 1 hδ_lt1 hε.le hδ_le_ε⟩
  · exact ⟨idSampleCount K ε₀, fun {_} _ {_} hf hholo ↦
      (hholo.isIdSampledHolographic hK hε₀_mem hf).mono_eps hε₀_le⟩

/-- Identically sampled holography and general (non-identically sampled) holography are
qualitatively equivalent. -/
theorem qualitativelyEquivalent_isIdSampledHolographic_isHolographic :
    QualitativelyEquivalent IsIdSampledHolographic IsHolographic := by
  rw [qualitativelyEquivalent_def]
  exact ⟨qualitativelyImplies_isIdSampledHolographic_isHolographic,
    qualitativelyImplies_isHolographic_isIdSampledHolographic⟩

end Equivalence

/-! ### Intended-Domain Non-Vacuity Benchmark -/

section Benchmark

/-- Non-degenerate benchmark on `Fin 4 → Bool` with `k = 2` genuinely distinct Dirac coordinate
sampling measures `μ 0 ≠ μ 1` supported on `{0, 1}` (leaving zero-mass coordinates `2, 3`),
verifying `holographicAvgMeasure` and identically sampled `(idSampleCount 2 (1 / 2), 1 / 2)`-
holography of `(boolToReal (x 0) + boolToReal (x 1)) / 2`. -/
theorem idSampling_benchmark_fin4 :
    let f : (Fin 4 → Bool) → ℝ := fun x ↦ (boolToReal (x 0) + boolToReal (x 1)) / 2
    let μ : Fin 2 → MeasureTheory.Measure (Fin 4) :=
      fun l ↦ MeasureTheory.Measure.dirac (Fin.castLE (by decide) l)
    μ 0 ≠ μ 1 ∧
      (holographicAvgMeasure (by decide) μ).real {(0 : Fin 4)} = 1 / 2 ∧
      (holographicAvgMeasure (by decide) μ).real {(2 : Fin 4)} = 0 ∧
      IsFuzzyBoolean f ∧
      IsHolographic 2 ((1 / 2 : ℝ) ^ 2 / 4) f ∧
      IsIdSampledHolographic (idSampleCount 2 (1 / 2)) (1 / 2) f := by
  intro f μ
  have hne : μ 0 ≠ μ 1 := by
    intro heq
    have hval := congr_arg (fun ν : MeasureTheory.Measure (Fin 4) ↦ ν.real {(0 : Fin 4)}) heq
    simp [μ, MeasureTheory.measureReal_def] at hval
  have havg0 : (holographicAvgMeasure (by decide) μ).real {(0 : Fin 4)} = 1 / 2 := by
    rw [holographicAvgMeasure_real_singleton, Fin.sum_univ_two]
    simp [μ, MeasureTheory.measureReal_def]
  have havg2 : (holographicAvgMeasure (by decide) μ).real {(2 : Fin 4)} = 0 := by
    rw [holographicAvgMeasure_real_singleton, Fin.sum_univ_two]
    simp [μ, MeasureTheory.measureReal_def]
  have hf : IsFuzzyBoolean f := by
    rw [isFuzzyBoolean_iff]
    intro x
    have h0 := boolToReal_mem_Icc (x 0)
    have h1 := boolToReal_mem_Icc (x 1)
    exact ⟨by dsimp [f]; linarith [h0.1, h1.1], by dsimp [f]; linarith [h0.2, h1.2]⟩
  have hholo : IsHolographic 2 ((1 / 2 : ℝ) ^ 2 / 4) f := by
    rw [isHolographic_def]
    refine ⟨μ, fun _ ↦ inferInstance, fun _ b ↦ (boolToReal (b 0) + boolToReal (b 1)) / 2, ?_, ?_⟩
    · intro _ b
      have hb0 := boolToReal_mem_Icc (b 0)
      have hb1 := boolToReal_mem_Icc (b 1)
      exact ⟨by linarith [hb0.1, hb1.1], by linarith [hb0.2, hb1.2]⟩
    · intro x
      let s₀ : Fin 2 → Fin 4 := ![0, 1]
      have hs₀_sub : ({s₀} : Set (Fin 2 → Fin 4)) ⊆
          {s : Fin 2 → Fin 4 |
            |f x - (boolToReal ((x ∘ s) 0) + boolToReal ((x ∘ s) 1)) / 2| ≤
              (1 / 2 : ℝ) ^ 2 / 4} := by
        intro s hs
        rw [Set.mem_singleton_iff.mp hs, Set.mem_ofPred_eq]
        dsimp [f, s₀]
        norm_num
      have hs₀_meas : (MeasureTheory.Measure.pi μ).real ({s₀} : Set (Fin 2 → Fin 4)) = 1 := by
        rw [measureReal_pi_singleton, Fin.prod_univ_two]
        simp [μ, s₀, MeasureTheory.measureReal_def]
      calc 1 - (1 / 2 : ℝ) ^ 2 / 4 ≤ 1 := by norm_num
        _ = (MeasureTheory.Measure.pi μ).real ({s₀} : Set (Fin 2 → Fin 4)) := hs₀_meas.symm
        _ ≤ (MeasureTheory.Measure.pi μ).real
              {s : Fin 2 → Fin 4 |
                |f x - (boolToReal ((x ∘ s) 0) + boolToReal ((x ∘ s) 1)) / 2| ≤
                  (1 / 2 : ℝ) ^ 2 / 4} :=
          MeasureTheory.measureReal_mono hs₀_sub
  exact ⟨hne, havg0, havg2, hf, hholo,
    hholo.isIdSampledHolographic (by decide) ⟨by norm_num, by norm_num⟩ hf⟩

end Benchmark

end BooleanFunction

end
