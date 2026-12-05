module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Balázs Szegedy,
"Holographic functions and neural networks", arXiv:2605.22666 (v1),
https://arxiv.org/abs/2605.22666. Original paper copyright (c) 2026 Balázs Szegedy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2605_22666.BoxRegularity
public import Papers.arxiv_2605_22666.Defs

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# From Holography to Polynomials

Formalization of test-function averaging, the coordinate-sensitivity obstruction for holographic
functions, and the implication from `(k, ε)`-holography to the `(K, 3 * ε)`-polynomial property
via simultaneous box regularity.

## Main declarations

- **Averaging holographic tests (`BooleanFunction`)**:
  - `BooleanFunction.holographicAvgTest`, `BooleanFunction.holographicAvgTest_def`,
    `BooleanFunction.holographicAvgTest_eq_sum`, `BooleanFunction.holographicAvgTest_zero`,
    `BooleanFunction.isFuzzyBoolean_holographicAvgTest`.
  - `BooleanFunction.abs_sub_holographicAvgTest_le_two_mul`,
    `BooleanFunction.norm_sub_holographicAvgTest_le_two_mul`,
    `BooleanFunction.IsHolographic.exists_holographicAvgTest_norm_sub_le`.
- **Coordinate-sensitivity obstruction (`BooleanFunction`)**:
  - `BooleanFunction.abs_holographicAvgTest_update_not_sub_le`: single-coordinate flip bound on
    `holographicAvgTest` in terms of coordinate sampling weights.
  - `BooleanFunction.exists_coord_maxSensitivity_le_of_isHolographic`: existence of a coordinate
    whose flips change a `(k, ε)`-holographic fuzzy Boolean function by at most `4 * ε + k / n`.
- **Holography implies polynomial structure (`BooleanFunction`)**:
  - `BooleanFunction.holoPolyBound`, `BooleanFunction.holoPolyBound_def`,
    `BooleanFunction.one_le_holoPolyBound`.
  - `BooleanFunction.IsHolographic.hasPolynomialProperty`: every `(k, ε)`-holographic fuzzy Boolean
    function (`0 < ε`) has the `(holoPolyBound k ε, 3 * ε)`-polynomial property.
  - `BooleanFunction.exists_hasPolynomialProperty_of_isHolographic`: dimension-independent
    complexity bound `K(k, ε)` for `ε ∈ (0, 1)`.
  - `BooleanFunction.holoToPoly_benchmark_fin4`: concrete positive and negative benchmark on
    `Fin 4 → Bool`.

## Source correspondence

Formalized from Balázs Szegedy, *"Holographic functions and neural networks"*,
`arXiv:2605.22666v1` (`holoarxiv.tex`):

- Section 2 (`A non-example`, coordinate-influence obstruction):
  `BooleanFunction.abs_holographicAvgTest_update_not_sub_le`,
  `BooleanFunction.exists_coord_maxSensitivity_le_of_isHolographic`.
- Section 3:
  `BooleanFunction.holographicAvgTest`,
  `BooleanFunction.abs_sub_holographicAvgTest_le_two_mul`,
  `BooleanFunction.norm_sub_holographicAvgTest_le_two_mul`,
  `BooleanFunction.IsHolographic.exists_holographicAvgTest_norm_sub_le`.
- Section 3:
  `BooleanFunction.holoPolyBound`,
  `BooleanFunction.IsHolographic.hasPolynomialProperty`,
  `BooleanFunction.exists_hasPolynomialProperty_of_isHolographic`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace BooleanFunction

open scoped BigOperators

/-! ### Averaging Holographic Tests -/

section TestAverage

/-- Expected holographic test function `F(x) = ∫ s, fs s (x ∘ s) ∂(MeasureTheory.Measure.pi μ)`
associated to coordinate sampling measures `μ` on `Fin n` and test functions `fs`. -/
def holographicAvgTest {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∫ s : Fin k → Fin n, fs s (x ∘ s) ∂(MeasureTheory.Measure.pi μ)

/-- Unfolding lemma for `holographicAvgTest`. -/
lemma holographicAvgTest_def {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ) (x : Fin n → Bool) :
    holographicAvgTest μ fs x =
      ∫ s : Fin k → Fin n, fs s (x ∘ s) ∂(MeasureTheory.Measure.pi μ) := by
  rfl

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure ν] (s : Set α) :
    ν.real s ≤ 1 :=
  (MeasureTheory.measureReal_mono (Set.subset_univ s)).trans_eq MeasureTheory.probReal_univ

/-- On finite coordinate measures, `holographicAvgTest` expands as the weighted finite sum over all
sample tuples `s : Fin k → Fin n`. -/
theorem holographicAvgTest_eq_sum {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ j, MeasureTheory.IsFiniteMeasure (μ j)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ) (x : Fin n → Bool) :
    holographicAvgTest μ fs x =
      ∑ s : Fin k → Fin n, (∏ j : Fin k, (μ j).real {s j}) * fs s (x ∘ s) := by
  rw [holographicAvgTest_def, integral_pi_fintype]
  simp only [smul_eq_mul]

/-- When `k = 0`, `holographicAvgTest μ fs x` evaluates to the unique zero-query test value
`fs Fin.elim0 Fin.elim0`. -/
@[simp]
lemma holographicAvgTest_zero {n : ℕ} (μ : Fin 0 → MeasureTheory.Measure (Fin n))
    (fs : (Fin 0 → Fin n) → (Fin 0 → Bool) → ℝ) (x : Fin n → Bool) :
    holographicAvgTest μ fs x = fs Fin.elim0 Fin.elim0 := by
  have : ∀ j : Fin 0, MeasureTheory.IsFiniteMeasure (μ j) := fun j ↦ Fin.elim0 j
  rw [holographicAvgTest_eq_sum]
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
    one_mul]
  rw [Subsingleton.elim (default : Fin 0 → Fin n) Fin.elim0,
    Subsingleton.elim (x ∘ Fin.elim0) Fin.elim0]

/-- For coordinate probability measures `μ` and `[0, 1]`-valued test functions `fs`, the expected
test function `holographicAvgTest μ fs` is fuzzy Boolean. -/
theorem isFuzzyBoolean_holographicAvgTest {n k : ℕ}
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    {fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ}
    (hfs : ∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1) :
    IsFuzzyBoolean (holographicAvgTest μ fs) := by
  rw [isFuzzyBoolean_iff]
  intro x
  rw [holographicAvgTest_def]
  refine ⟨MeasureTheory.integral_nonneg fun s ↦ (hfs s (x ∘ s)).1, ?_⟩
  calc
    (∫ s : Fin k → Fin n, fs s (x ∘ s) ∂(MeasureTheory.Measure.pi μ))
        ≤ ∫ _s : Fin k → Fin n, (1 : ℝ) ∂(MeasureTheory.Measure.pi μ) :=
      MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
        (MeasureTheory.integrable_const 1) fun s ↦ (hfs s (x ∘ s)).2
    _ = 1 := by simp

/-- Pointwise test-averaging bound: if `[0, 1]`-valued test functions `fs` under independent
coordinate sampling `Measure.pi μ` recover a fuzzy Boolean function `f` within `ε ≥ 0` with
probability at least `1 - ε`, then `|f x - holographicAvgTest μ fs x| ≤ 2 * ε` for every `x`. -/
theorem abs_sub_holographicAvgTest_le_two_mul
    {n k : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (hf : IsFuzzyBoolean f)
    (hfs : ∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε)
    (hprob : ∀ x : Fin n → Bool,
      1 - ε ≤ (MeasureTheory.Measure.pi μ).real
        {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε})
    (x : Fin n → Bool) :
    |f x - holographicAvgTest μ fs x| ≤ 2 * ε := by
  let π : MeasureTheory.Measure (Fin k → Fin n) := MeasureTheory.Measure.pi μ
  let G : Set (Fin k → Fin n) := {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε}
  have hG_meas : MeasurableSet G := MeasurableSet.of_discrete
  have hdiff : f x - holographicAvgTest μ fs x =
      ∫ s : Fin k → Fin n, (f x - fs s (x ∘ s)) ∂π := by
    rw [holographicAvgTest_def,
      MeasureTheory.integral_sub (MeasureTheory.integrable_const _)
        MeasureTheory.Integrable.of_finite]
    simp [π]
  have hpt : ∀ s : Fin k → Fin n,
      |f x - fs s (x ∘ s)| ≤
        G.indicator (fun _ ↦ ε) s + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) s := by
    intro s
    by_cases hs : s ∈ G
    · have hsc : s ∉ Gᶜ := fun h ↦ h hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_notMem hsc, add_zero]
      exact hs
    · have hsc : s ∈ Gᶜ := hs
      rw [Set.indicator_of_notMem hs, Set.indicator_of_mem hsc, zero_add]
      exact hf.abs_sub_le_one x (hfs s (x ∘ s))
  have hint_bound : ∫ s : Fin k → Fin n, |f x - fs s (x ∘ s)| ∂π ≤
      π.real G * ε + π.real Gᶜ := by
    calc
      ∫ s : Fin k → Fin n, |f x - fs s (x ∘ s)| ∂π
          ≤ ∫ s : Fin k → Fin n,
              (G.indicator (fun _ ↦ ε) s + Gᶜ.indicator (fun _ ↦ (1 : ℝ)) s) ∂π :=
        MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
          MeasureTheory.Integrable.of_finite hpt
      _ = (∫ s : Fin k → Fin n, G.indicator (fun _ ↦ ε) s ∂π) +
            ∫ s : Fin k → Fin n, Gᶜ.indicator (fun _ ↦ (1 : ℝ)) s ∂π :=
        MeasureTheory.integral_add MeasureTheory.Integrable.of_finite
          MeasureTheory.Integrable.of_finite
      _ = π.real G * ε + π.real Gᶜ := by
        rw [MeasureTheory.integral_indicator_const ε hG_meas,
          MeasureTheory.integral_indicator_const (1 : ℝ) hG_meas.compl,
          smul_eq_mul, smul_eq_mul, mul_one]
  have hcompl : π.real Gᶜ = 1 - π.real G :=
    MeasureTheory.probReal_compl_eq_one_sub hG_meas
  have hG_le : π.real G * ε ≤ ε := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (measureReal_le_one_of_prob π G) hε
  calc
    |f x - holographicAvgTest μ fs x|
        = ‖∫ s : Fin k → Fin n, (f x - fs s (x ∘ s)) ∂π‖ := by
          rw [hdiff, Real.norm_eq_abs]
    _ ≤ ∫ s : Fin k → Fin n, ‖f x - fs s (x ∘ s)‖ ∂π :=
      MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ s : Fin k → Fin n, |f x - fs s (x ∘ s)| ∂π := by
      simp only [Real.norm_eq_abs]
    _ ≤ π.real G * ε + π.real Gᶜ := hint_bound
    _ = π.real G * ε + (1 - π.real G) := by rw [hcompl]
    _ ≤ ε + ε := add_le_add hG_le (by linarith [hprob x])
    _ = 2 * ε := (two_mul ε).symm

/-- Uniform sup-norm form of test averaging: under the hypotheses of
`abs_sub_holographicAvgTest_le_two_mul`, `‖f - holographicAvgTest μ fs‖ ≤ 2 * ε`. -/
theorem norm_sub_holographicAvgTest_le_two_mul
    {n k : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (hf : IsFuzzyBoolean f)
    (hfs : ∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε)
    (hprob : ∀ x : Fin n → Bool,
      1 - ε ≤ (MeasureTheory.Measure.pi μ).real
        {s : Fin k → Fin n | |f x - fs s (x ∘ s)| ≤ ε}) :
    ‖f - holographicAvgTest μ fs‖ ≤ 2 * ε := by
  rw [norm_sub_le_iff (mul_nonneg zero_le_two hε)]
  exact abs_sub_holographicAvgTest_le_two_mul μ fs hf hfs hε hprob

/-- Every `(k, ε)`-holographic fuzzy Boolean function (`0 ≤ ε`) admits sampling probability
measures `μ` and `[0, 1]`-valued test functions `fs` whose expected test function
`holographicAvgTest μ fs` uniformly approximates `f` within `2 * ε`. -/
theorem IsHolographic.exists_holographicAvgTest_norm_sub_le
    {n k : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : IsFuzzyBoolean f) (hε : 0 ≤ ε) (hholo : IsHolographic k ε f) :
    ∃ (μ : Fin k → MeasureTheory.Measure (Fin n))
      (_ : ∀ j, MeasureTheory.IsProbabilityMeasure (μ j))
      (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ),
      (∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1) ∧
        ‖f - holographicAvgTest μ fs‖ ≤ 2 * ε := by
  rw [isHolographic_def] at hholo
  obtain ⟨μ, hμ, fs, hfs, hprob⟩ := hholo
  exact ⟨μ, hμ, fs, hfs, norm_sub_holographicAvgTest_le_two_mul μ fs hf hfs hε hprob⟩

end TestAverage

/-! ### Coordinate-Influence Obstruction -/

section CoordinateInfluence

/-- Flipping coordinate `i` changes `holographicAvgTest μ fs x` by at most the total sampling
weight `∑ j : Fin k, (μ j).real {i}` assigned to `i` across the `k` query positions. -/
theorem abs_holographicAvgTest_update_not_sub_le
    {n k : ℕ} (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (hfs : ∀ s α, fs s α ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) (i : Fin n) :
    |holographicAvgTest μ fs (Function.update x i (!x i)) - holographicAvgTest μ fs x| ≤
      ∑ j : Fin k, (μ j).real {i} := by
  let π : MeasureTheory.Measure (Fin k → Fin n) := MeasureTheory.Measure.pi μ
  let x' : Fin n → Bool := Function.update x i (!x i)
  have hdiff : holographicAvgTest μ fs x' - holographicAvgTest μ fs x =
      ∫ s : Fin k → Fin n, (fs s (x' ∘ s) - fs s (x ∘ s)) ∂π := by
    rw [holographicAvgTest_def, holographicAvgTest_def,
      ← MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite]
  have hpt : ∀ s : Fin k → Fin n,
      |fs s (x' ∘ s) - fs s (x ∘ s)| ≤
        ∑ j : Fin k, ((fun r : Fin k → Fin n ↦ r j) ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) s := by
    intro s
    by_cases hex : ∃ j : Fin k, s j = i
    · obtain ⟨j₀, hj₀⟩ := hex
      have hle1 : |fs s (x' ∘ s) - fs s (x ∘ s)| ≤ 1 := by
        rw [abs_sub_le_iff]
        have h1 := hfs s (x' ∘ s)
        have h2 := hfs s (x ∘ s)
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hone : (1 : ℝ) ≤
          ∑ j : Fin k, ((fun r : Fin k → Fin n ↦ r j) ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) s := by
        have hmem : s ∈ (fun r : Fin k → Fin n ↦ r j₀) ⁻¹' {i} := by simp [hj₀]
        calc
          (1 : ℝ) = ((fun r : Fin k → Fin n ↦ r j₀) ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) s := by
            rw [Set.indicator_of_mem hmem]
          _ ≤ ∑ j : Fin k,
                ((fun r : Fin k → Fin n ↦ r j) ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) s :=
            Finset.single_le_sum
              (f := fun j : Fin k ↦
                ((fun r : Fin k → Fin n ↦ r j) ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) s)
              (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s) (Finset.mem_univ j₀)
      exact hle1.trans hone
    · push Not at hex
      have hcomp : x' ∘ s = x ∘ s := by
        ext j
        simp [x', Function.update_of_ne (hex j)]
      rw [hcomp, sub_self, abs_zero]
      exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s
  calc
    |holographicAvgTest μ fs x' - holographicAvgTest μ fs x|
        = ‖∫ s : Fin k → Fin n, (fs s (x' ∘ s) - fs s (x ∘ s)) ∂π‖ := by
          rw [hdiff, Real.norm_eq_abs]
    _ ≤ ∫ s : Fin k → Fin n, ‖fs s (x' ∘ s) - fs s (x ∘ s)‖ ∂π :=
      MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ s : Fin k → Fin n, |fs s (x' ∘ s) - fs s (x ∘ s)| ∂π := by
      simp only [Real.norm_eq_abs]
    _ ≤ ∫ s : Fin k → Fin n,
          (∑ j : Fin k,
            ((fun r : Fin k → Fin n ↦ r j) ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) s) ∂π :=
      MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite hpt
    _ = ∑ j : Fin k,
          ∫ s : Fin k → Fin n,
            ((fun r : Fin k → Fin n ↦ r j) ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) s ∂π :=
      MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite
    _ = ∑ j : Fin k, (μ j).real {i} := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul,
        mul_one, MeasureTheory.measureReal_def,
        (MeasureTheory.measurePreserving_eval μ j).measure_preimage
          MeasurableSet.of_discrete.nullMeasurableSet,
        ← MeasureTheory.measureReal_def]

/-- Coordinate-sensitivity obstruction for holographic functions: for `0 < n` and `0 ≤ ε`, every
`(k, ε)`-holographic fuzzy Boolean function `f : (Fin n → Bool) → ℝ` has a coordinate `i : Fin n`
whose bit flip changes `f x` by at most `4 * ε + k / n` uniformly over all `x`. -/
theorem exists_coord_maxSensitivity_le_of_isHolographic
    {n k : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hn : 0 < n) (hε : 0 ≤ ε) (hf : IsFuzzyBoolean f) (hholo : IsHolographic k ε f) :
    ∃ i : Fin n, ∀ x : Fin n → Bool,
      |f (Function.update x i (!x i)) - f x| ≤ 4 * ε + (k : ℝ) / n := by
  rw [isHolographic_def] at hholo
  obtain ⟨μ, hμ, fs, hfs, hprob⟩ := hholo
  have hsum_weights : ∑ i : Fin n, ∑ j : Fin k, (μ j).real {i} = (k : ℝ) := by
    rw [Finset.sum_comm]
    have hcoord : ∀ j : Fin k, ∑ i : Fin n, (μ j).real {i} = 1 := fun j ↦ by
      rw [MeasureTheory.sum_measureReal_singleton]
      simp
    simp [hcoord]
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hex : ∃ i : Fin n, ∑ j : Fin k, (μ j).real {i} ≤ (k : ℝ) / n := by
    by_contra! hgt
    have hlt : ∑ _i : Fin n, ((k : ℝ) / n) < ∑ i : Fin n, ∑ j : Fin k, (μ j).real {i} :=
      Finset.sum_lt_sum_of_nonempty hnonempty fun i _ ↦ hgt i
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlhs : (∑ _i : Fin n, ((k : ℝ) / n)) = (k : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hn_ne]
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun x ↦ ?_⟩
  let x' : Fin n → Bool := Function.update x i (!x i)
  have h1 : |f x' - holographicAvgTest μ fs x'| ≤ 2 * ε :=
    abs_sub_holographicAvgTest_le_two_mul μ fs hf hfs hε hprob x'
  have h2 : |f x - holographicAvgTest μ fs x| ≤ 2 * ε :=
    abs_sub_holographicAvgTest_le_two_mul μ fs hf hfs hε hprob x
  have h3 : |holographicAvgTest μ fs x' - holographicAvgTest μ fs x| ≤
      ∑ j : Fin k, (μ j).real {i} :=
    abs_holographicAvgTest_update_not_sub_le μ fs hfs x i
  have hsplit : f x' - f x =
      (f x' - holographicAvgTest μ fs x') +
        (holographicAvgTest μ fs x' - holographicAvgTest μ fs x) +
        (holographicAvgTest μ fs x - f x) := by
    ring
  calc
    |f x' - f x|
        = |(f x' - holographicAvgTest μ fs x') +
            (holographicAvgTest μ fs x' - holographicAvgTest μ fs x) +
            (holographicAvgTest μ fs x - f x)| := by rw [hsplit]
    _ ≤ |f x' - holographicAvgTest μ fs x'| +
          |holographicAvgTest μ fs x' - holographicAvgTest μ fs x| +
          |holographicAvgTest μ fs x - f x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 2 * ε + (k : ℝ) / n + 2 * ε := by
      rw [abs_sub_comm (holographicAvgTest μ fs x) (f x)]
      linarith [h3.trans hi]
    _ = 4 * ε + (k : ℝ) / n := by ring

end CoordinateInfluence

/-! ### Holography Implies Polynomial Structure -/

section HoloToPoly

/-- Explicit complexity bound `K(k, ε)` in the conversion from `(k, ε)`-holography to the
`(K, 3 * ε)`-polynomial property:
`max 1 (4 ^ k * (MeasureTheory.boxRegularityBound k (2 ^ k) (ε / 2 ^ k)) ^ k)`. -/
def holoPolyBound (k : ℕ) (ε : ℝ) : ℕ :=
  max 1 (4 ^ k * (MeasureTheory.boxRegularityBound k (2 ^ k) (ε / 2 ^ k)) ^ k)

/-- Unfolding lemma for `holoPolyBound`. -/
lemma holoPolyBound_def (k : ℕ) (ε : ℝ) :
    holoPolyBound k ε =
      max 1 (4 ^ k * (MeasureTheory.boxRegularityBound k (2 ^ k) (ε / 2 ^ k)) ^ k) := by
  rfl

/-- `holoPolyBound k ε` is always at least `1`. -/
lemma one_le_holoPolyBound (k : ℕ) (ε : ℝ) : 1 ≤ holoPolyBound k ε := by
  rw [holoPolyBound_def]
  exact le_max_left 1 _

private lemma mul_pow_le_holoPolyBound {k q : ℕ} {ε : ℝ}
    (hq : q ≤ MeasureTheory.boxRegularityBound k (2 ^ k) (ε / 2 ^ k)) :
    4 ^ k * q ^ k ≤ holoPolyBound k ε := by
  rw [holoPolyBound_def]
  exact (Nat.mul_le_mul_left (4 ^ k) (Nat.pow_le_pow_left hq k)).trans (le_max_right 1 _)

private lemma sum_abs_partWeight_le_one {n : ℕ} (ν : MeasureTheory.Measure (Fin n))
    [MeasureTheory.IsProbabilityMeasure ν] (S : Finset (Fin n)) :
    (∑ r : Fin n, |if r ∈ S then ν.real {r} else 0|) ≤ 1 := by
  have hsum : (∑ r : Fin n, |if r ∈ S then ν.real {r} else 0|) = ν.real (S : Set (Fin n)) := by
    calc
      (∑ r : Fin n, |if r ∈ S then ν.real {r} else 0|)
          = ∑ r : Fin n, if r ∈ S then ν.real {r} else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs
            · exact abs_of_nonneg MeasureTheory.measureReal_nonneg
            · exact abs_zero
      _ = ∑ r ∈ S, ν.real {r} := by
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp
      _ = ν.real (S : Set (Fin n)) := MeasureTheory.sum_measureReal_singleton S
  rw [hsum]
  exact measureReal_le_one_of_prob ν (S : Set (Fin n))

private lemma coordLinearForm_partWeight_eq {n : ℕ} (ν : MeasureTheory.Measure (Fin n))
    [MeasureTheory.IsFiniteMeasure ν] (S : Finset (Fin n)) (x : Fin n → Bool) :
    coordLinearForm (fun r : Fin n ↦ if r ∈ S then ν.real {r} else 0) x =
      ν.real ({r : Fin n | x r = true} ∩ (S : Set (Fin n))) := by
  rw [coordLinearForm_def]
  have hfilter : (∑ r : Fin n, (if r ∈ S then ν.real {r} else 0) * boolToReal (x r)) =
      ∑ r ∈ S.filter (fun r ↦ x r = true), ν.real {r} := by
    rw [Finset.sum_filter]
    calc
      (∑ r : Fin n, (if r ∈ S then ν.real {r} else 0) * boolToReal (x r))
          = ∑ r : Fin n, if r ∈ S then (if x r = true then ν.real {r} else 0) else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            by_cases hrS : r ∈ S
            · cases x r <;> simp [hrS]
            · simp [hrS]
      _ = ∑ r ∈ S, if x r = true then ν.real {r} else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext r
        simp
  have hset : ((S.filter (fun r ↦ x r = true) : Finset (Fin n)) : Set (Fin n)) =
      {r : Fin n | x r = true} ∩ (S : Set (Fin n)) := by
    ext r
    simp [and_comm]
  rw [hfilter, MeasureTheory.sum_measureReal_singleton, hset]

private lemma measureReal_sub_coordLinearForm_partWeight_eq {n : ℕ}
    (ν : MeasureTheory.Measure (Fin n)) [MeasureTheory.IsFiniteMeasure ν]
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    ν.real (S : Set (Fin n)) -
        coordLinearForm (fun r : Fin n ↦ if r ∈ S then ν.real {r} else 0) x =
      ν.real ({r : Fin n | x r = false} ∩ (S : Set (Fin n))) := by
  rw [coordLinearForm_partWeight_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun r : Fin n ↦ x r = true)
    (fun r ↦ ν.real {r})
  have hnot : S.filter (fun r : Fin n ↦ ¬ x r = true) = S.filter (fun r ↦ x r = false) := by
    ext r
    simp
  rw [hnot, MeasureTheory.sum_measureReal_singleton, MeasureTheory.sum_measureReal_singleton,
    MeasureTheory.sum_measureReal_singleton] at hsplit
  have htrue : ((S.filter (fun r ↦ x r = true) : Finset (Fin n)) : Set (Fin n)) =
      {r : Fin n | x r = true} ∩ (S : Set (Fin n)) := by
    ext r
    simp [and_comm]
  have hfalse : ((S.filter (fun r ↦ x r = false) : Finset (Fin n)) : Set (Fin n)) =
      {r : Fin n | x r = false} ∩ (S : Set (Fin n)) := by
    ext r
    simp [and_comm]
  rw [htrue, hfalse] at hsplit
  linarith

private def cellBitPoly {m : ℕ} (a : ℝ) (v : Fin m) : Bool → MvPolynomial (Fin m) ℝ
  | true => MvPolynomial.X v
  | false => MvPolynomial.C a - MvPolynomial.X v

private lemma totalDegree_cellBitPoly_le_one {m : ℕ} (a : ℝ) (v : Fin m) (b : Bool) :
    (cellBitPoly a v b).totalDegree ≤ 1 := by
  cases b
  · dsimp only [cellBitPoly]
    have hneg : (-MvPolynomial.X v : MvPolynomial (Fin m) ℝ) = (-1 : ℝ) • MvPolynomial.X v := by
      rw [neg_one_smul]
    rw [sub_eq_add_neg, hneg]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_max]
    exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) (MvPolynomial.X v)).trans_eq
      (MvPolynomial.totalDegree_X v)
  · dsimp only [cellBitPoly]
    rw [MvPolynomial.totalDegree_X]

private lemma mvPolyL1Norm_cellBitPoly_le_two {m : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (v : Fin m) (b : Bool) :
    mvPolyL1Norm (cellBitPoly a v b) ≤ 2 := by
  cases b
  · dsimp only [cellBitPoly]
    calc
      mvPolyL1Norm (MvPolynomial.C a - MvPolynomial.X v)
          ≤ mvPolyL1Norm (MvPolynomial.C a : MvPolynomial (Fin m) ℝ) +
              mvPolyL1Norm (MvPolynomial.X v : MvPolynomial (Fin m) ℝ) :=
        mvPolyL1Norm_sub_le _ _
      _ = |a| + 1 := by rw [mvPolyL1Norm_C, mvPolyL1Norm_X]
      _ ≤ 1 + 1 := by rw [abs_of_nonneg ha.1]; linarith [ha.2]
      _ = 2 := by norm_num
  · dsimp only [cellBitPoly]
    rw [mvPolyL1Norm_X]
    norm_num

private lemma holographicAvgTest_eq_sum_box_integrals {n k : ℕ}
    (μ : Fin k → MeasureTheory.Measure (Fin n))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (fs : (Fin k → Fin n) → (Fin k → Bool) → ℝ)
    (ePat : Fin (2 ^ k) ≃ (Fin k → Bool))
    (x : Fin n → Bool) :
    holographicAvgTest μ fs x =
      ∑ i : Fin (2 ^ k),
        ∫ s : Fin k → Fin n,
          fs s (ePat i) *
            (∏ j : Fin k,
              ({r : Fin n | x r = ePat i j} : Set (Fin n)).indicator (fun _ ↦ (1 : ℝ)) (s j))
          ∂(MeasureTheory.Measure.pi μ) := by
  rw [holographicAvgTest_def,
    ← MeasureTheory.integral_finsetSum _ fun _ _ ↦ MeasureTheory.Integrable.of_finite]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun s ↦ ?_)
  dsimp only
  symm
  rw [Finset.sum_eq_single (ePat.symm (x ∘ s))]
  · rw [ePat.apply_symm_apply]
    have hprod : (∏ j : Fin k,
        ({r : Fin n | x r = (x ∘ s) j} : Set (Fin n)).indicator (fun _ ↦ (1 : ℝ)) (s j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (by simp) _
    rw [hprod, mul_one]
  · intro i _ hi
    have hne : ePat i ≠ x ∘ s := fun heq ↦ hi (by rw [← heq, ePat.symm_apply_apply])
    rw [Function.ne_iff] at hne
    obtain ⟨j₀, hj₀⟩ := hne
    have hnot : s j₀ ∉ ({r : Fin n | x r = ePat i j₀} : Set (Fin n)) := by
      simpa [eq_comm] using hj₀
    have hzero : (∏ j : Fin k,
        ({r : Fin n | x r = ePat i j} : Set (Fin n)).indicator (fun _ ↦ (1 : ℝ)) (s j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hnot _)
    rw [hzero, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma mvPolyL1Norm_stepPoly_le {k q m : ℕ}
    (W : Fin (2 ^ k) → (Fin k → Fin q) → ℝ)
    (hW : ∀ i u, W i u ∈ Set.Icc (0 : ℝ) 1)
    (Cpoly : Fin k → Fin q → Bool → MvPolynomial (Fin m) ℝ)
    (hC : ∀ j u b, mvPolyL1Norm (Cpoly j u b) ≤ 2)
    (ePat : Fin (2 ^ k) ≃ (Fin k → Bool)) :
    mvPolyL1Norm
        (∑ i : Fin (2 ^ k), ∑ u : Fin k → Fin q,
          MvPolynomial.C (W i u) * ∏ j : Fin k, Cpoly j (u j) (ePat i j)) ≤
      ((4 ^ k * q ^ k : ℕ) : ℝ) := by
  refine (mvPolyL1Norm_sum_le _ _).trans ?_
  have hinner : ∀ i : Fin (2 ^ k),
      mvPolyL1Norm (∑ u : Fin k → Fin q,
        MvPolynomial.C (W i u) * ∏ j : Fin k, Cpoly j (u j) (ePat i j)) ≤
        (q : ℝ) ^ k * 2 ^ k := by
    intro i
    refine (mvPolyL1Norm_sum_le _ _).trans ?_
    calc
      (∑ u : Fin k → Fin q,
          mvPolyL1Norm (MvPolynomial.C (W i u) * ∏ j : Fin k, Cpoly j (u j) (ePat i j)))
          ≤ ∑ _u : Fin k → Fin q, (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            calc
              mvPolyL1Norm (MvPolynomial.C (W i u) *
                  ∏ j : Fin k, Cpoly j (u j) (ePat i j))
                  ≤ mvPolyL1Norm (MvPolynomial.C (W i u) : MvPolynomial (Fin m) ℝ) *
                      mvPolyL1Norm (∏ j : Fin k, Cpoly j (u j) (ePat i j)) :=
                mvPolyL1Norm_mul_le _ _
              _ ≤ 1 * ∏ j : Fin k, mvPolyL1Norm (Cpoly j (u j) (ePat i j)) := by
                have hW1 : mvPolyL1Norm (MvPolynomial.C (W i u) : MvPolynomial (Fin m) ℝ) ≤ 1 := by
                  rw [mvPolyL1Norm_C, abs_of_nonneg (hW i u).1]
                  exact (hW i u).2
                exact mul_le_mul hW1 (mvPolyL1Norm_prod_le _ _)
                  (mvPolyL1Norm_nonneg _) zero_le_one
              _ ≤ 1 * ∏ _j : Fin k, (2 : ℝ) := by
                rw [one_mul, one_mul]
                gcongr with j _
                · exact fun _ _ ↦ mvPolyL1Norm_nonneg _
                · exact hC j (u j) (ePat i j)
              _ = (2 : ℝ) ^ k := by simp
      _ = (q : ℝ) ^ k * 2 ^ k := by simp
  calc
    (∑ i : Fin (2 ^ k),
        mvPolyL1Norm (∑ u : Fin k → Fin q,
          MvPolynomial.C (W i u) * ∏ j : Fin k, Cpoly j (u j) (ePat i j)))
        ≤ ∑ _i : Fin (2 ^ k), ((q : ℝ) ^ k * 2 ^ k) :=
      Finset.sum_le_sum fun i _ ↦ hinner i
    _ = ((4 ^ k * q ^ k : ℕ) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num
      calc
        (2 : ℝ) ^ k * ((q : ℝ) ^ k * (2 : ℝ) ^ k)
            = ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (q : ℝ) ^ k := by ring
        _ = (4 : ℝ) ^ k * (q : ℝ) ^ k := by rw [hpow]

/-- Every `(k, ε)`-holographic fuzzy Boolean function (`0 < ε`) satisfies the
`(holoPolyBound k ε, 3 * ε)`-polynomial property. -/
theorem IsHolographic.hasPolynomialProperty
    {n k : ℕ} {ε : ℝ} {f : (Fin n → Bool) → ℝ}
    (hε : 0 < ε) (hf : IsFuzzyBoolean f) (hholo : IsHolographic k ε f) :
    HasPolynomialProperty (holoPolyBound k ε) (3 * ε) f := by
  rw [isHolographic_def] at hholo
  obtain ⟨μ, hμ, fs, hfs, hprob⟩ := hholo
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hasPolynomialProperty_def]
    let c : ℝ := fs Fin.elim0 Fin.elim0
    have hc : c ∈ Set.Icc (0 : ℝ) 1 := hfs Fin.elim0 Fin.elim0
    have hK1 : 1 ≤ holoPolyBound 0 ε := one_le_holoPolyBound 0 ε
    refine ⟨1, ⟨le_rfl, hK1⟩, 0, MvPolynomial.C c, ?_, ?_, ?_, fun x ↦ ?_⟩
    · intro _
      simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
      exact Nat.cast_nonneg _
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [mvPolyL1Norm_C, abs_of_nonneg hc.1]
      exact hc.2.trans (Nat.one_le_cast.mpr hK1)
    · rw [MvPolynomial.eval_C]
      have havg := abs_sub_holographicAvgTest_le_two_mul μ fs hf hfs hε.le hprob x
      rw [holographicAvgTest_zero] at havg
      exact havg.trans (by linarith [hε.le])
  · have hcardPat : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
    let ePat : Fin (2 ^ k) ≃ (Fin k → Bool) := (Fintype.equivFinOfCardEq hcardPat).symm
    let η : ℝ := ε / 2 ^ k
    have hη : 0 < η := by positivity
    let g : Fin (2 ^ k) → (Fin k → Fin n) → ℝ := fun i s ↦ fs s (ePat i)
    have hg : ∀ i s, g i s ∈ Set.Icc (0 : ℝ) 1 := fun i s ↦ hfs s (ePat i)
    obtain ⟨q, T, W, ⟨hq1, hqBound⟩, -, -, hW, hBox⟩ :=
      MeasureTheory.exists_partition_stepArray_box_approx k (2 ^ k) hη μ g hg
    let m : ℕ := k * q
    let eVar : Fin k × Fin q ≃ Fin m := finProdFinEquiv
    have hk_le_four : k ≤ 4 ^ k :=
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by norm_num) k)
    have hq_le_pow : q ≤ q ^ k := by
      simpa only [pow_one] using Nat.pow_le_pow_right hq1 hk
    have h4q_le_K : 4 ^ k * q ^ k ≤ holoPolyBound k ε := mul_pow_le_holoPolyBound hqBound
    have hm1 : 1 ≤ m := Nat.mul_pos hk hq1
    have hm_le_K : m ≤ holoPolyBound k ε :=
      (Nat.mul_le_mul hk_le_four hq_le_pow).trans h4q_le_K
    have hK1 : 1 ≤ holoPolyBound k ε := one_le_holoPolyBound k ε
    let w : Fin m → Fin n → ℝ := fun v r ↦
      if r ∈ T (eVar.symm v).2 then (μ (eVar.symm v).1).real {r} else 0
    let Cpoly : Fin k → Fin q → Bool → MvPolynomial (Fin m) ℝ := fun j u b ↦
      cellBitPoly ((μ j).real (T u : Set (Fin n))) (eVar (j, u)) b
    let P : MvPolynomial (Fin m) ℝ :=
      ∑ i : Fin (2 ^ k), ∑ u : Fin k → Fin q,
        MvPolynomial.C (W i u) * ∏ j : Fin k, Cpoly j (u j) (ePat i j)
    rw [hasPolynomialProperty_def]
    refine ⟨m, ⟨hm1, hm_le_K⟩, w, P, ?_, ?_, ?_, fun x ↦ ?_⟩
    · intro v
      exact (sum_abs_partWeight_le_one (μ (eVar.symm v).1) (T (eVar.symm v).2)).trans
        (Nat.one_le_cast.mpr hK1)
    · have hdegP : P.totalDegree ≤ k := by
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
        refine MvPolynomial.totalDegree_finsetSum_le fun u _ ↦ ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc
          (∑ j : Fin k, (Cpoly j (u j) (ePat i j)).totalDegree)
              ≤ ∑ _j : Fin k, 1 :=
            Finset.sum_le_sum fun j _ ↦ totalDegree_cellBitPoly_le_one _ _ _
          _ = k := by simp
      have hk_le_4q : k ≤ 4 ^ k * q ^ k :=
        hk_le_four.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq1))
      exact hdegP.trans (hk_le_4q.trans h4q_le_K)
    · have hl1P : mvPolyL1Norm P ≤ ((4 ^ k * q ^ k : ℕ) : ℝ) :=
        mvPolyL1Norm_stepPoly_le W hW Cpoly
          (fun j u b ↦ mvPolyL1Norm_cellBitPoly_le_two
            ⟨MeasureTheory.measureReal_nonneg,
              measureReal_le_one_of_prob (μ j) (T u : Set (Fin n))⟩ _ _) ePat
      exact hl1P.trans (Nat.cast_le.mpr h4q_le_K)
    · have hevalC : ∀ (j : Fin k) (u : Fin q) (b : Bool),
          MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) (Cpoly j u b) =
            (μ j).real ({r : Fin n | x r = b} ∩ (T u : Set (Fin n))) := by
        intro j u b
        have hw_ju : w (eVar (j, u)) =
            fun r : Fin n ↦ if r ∈ T u then (μ j).real {r} else 0 := by
          ext r
          dsimp only [w]
          rw [eVar.symm_apply_apply]
        cases b
        · dsimp only [Cpoly, cellBitPoly]
          rw [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, hw_ju]
          exact measureReal_sub_coordLinearForm_partWeight_eq (μ j) (T u) x
        · dsimp only [Cpoly, cellBitPoly]
          rw [MvPolynomial.eval_X, hw_ju]
          exact coordLinearForm_partWeight_eq (μ j) (T u) x
      have hevalP : MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) P =
          ∑ i : Fin (2 ^ k), ∑ u : Fin k → Fin q,
            W i u * ∏ j : Fin k,
              (μ j).real ({r : Fin n | x r = ePat i j} ∩ (T (u j) : Set (Fin n))) := by
        dsimp only [P]
        simp_rw [map_sum, map_mul, MvPolynomial.eval_C, map_prod, hevalC]
      have havg_sub_P : |holographicAvgTest μ fs x -
          MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) P| ≤ ε := by
        rw [holographicAvgTest_eq_sum_box_integrals μ fs ePat x, hevalP, ← Finset.sum_sub_distrib]
        calc
          |∑ i : Fin (2 ^ k),
              ((∫ s : Fin k → Fin n,
                  fs s (ePat i) *
                    (∏ j : Fin k,
                      ({r : Fin n | x r = ePat i j} : Set (Fin n)).indicator
                        (fun _ ↦ (1 : ℝ)) (s j))
                  ∂(MeasureTheory.Measure.pi μ)) -
                ∑ u : Fin k → Fin q,
                  W i u * ∏ j : Fin k,
                    (μ j).real ({r : Fin n | x r = ePat i j} ∩ (T (u j) : Set (Fin n))))|
              ≤ ∑ i : Fin (2 ^ k),
                  |(∫ s : Fin k → Fin n,
                      g i s *
                        (∏ j : Fin k,
                          ({r : Fin n | x r = ePat i j} : Set (Fin n)).indicator
                            (fun _ ↦ (1 : ℝ)) (s j))
                      ∂(MeasureTheory.Measure.pi μ)) -
                    ∑ u : Fin k → Fin q,
                      W i u * ∏ j : Fin k,
                        (μ j).real ({r : Fin n | x r = ePat i j} ∩ (T (u j) : Set (Fin n)))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (2 ^ k), η :=
            Finset.sum_le_sum fun i _ ↦ hBox i (fun j ↦ {r : Fin n | x r = ePat i j})
          _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat, η]
            exact mul_div_cancel₀ ε (by positivity)
      have havg := abs_sub_holographicAvgTest_le_two_mul μ fs hf hfs hε.le hprob x
      have hsplit : f x - MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) P =
          (f x - holographicAvgTest μ fs x) +
            (holographicAvgTest μ fs x -
              MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) P) := by
        ring
      calc
        |f x - MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) P|
            = |(f x - holographicAvgTest μ fs x) +
                (holographicAvgTest μ fs x -
                  MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) P)| := by rw [hsplit]
        _ ≤ |f x - holographicAvgTest μ fs x| +
              |holographicAvgTest μ fs x -
                MvPolynomial.eval (fun v ↦ coordLinearForm (w v) x) P| := abs_add_le _ _
        _ ≤ 2 * ε + ε := add_le_add havg havg_sub_P
        _ = 3 * ε := by ring

/-- Dimension-independent form of holography-to-polynomial conversion: for every `k : ℕ` and
`ε ∈ (0, 1)`, there exists `K : ℕ` such that every `(k, ε)`-holographic fuzzy Boolean function in
any dimension `n` has the `(K, 3 * ε)`-polynomial property. -/
theorem exists_hasPolynomialProperty_of_isHolographic
    (k : ℕ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ K : ℕ, ∀ {n : ℕ} {f : (Fin n → Bool) → ℝ},
      IsFuzzyBoolean f → IsHolographic k ε f → HasPolynomialProperty K (3 * ε) f :=
  ⟨holoPolyBound k ε, fun hf hholo ↦ hholo.hasPolynomialProperty hε.1 hf⟩

end HoloToPoly

/-! ### Concrete Non-Vacuity Benchmark -/

section Benchmark

/-- Non-vacuity benchmark on `Fin 4 → Bool`: (1) the two-coordinate product indicator
`x ↦ boolToReal (x 0 && x 1)` is non-constant, `(2, 1 / 8)`-holographic, and satisfies
`HasPolynomialProperty (holoPolyBound 2 (1 / 8)) (3 / 8)`; (2) the 4-bit parity function
`x ↦ boolToReal ((x 0 != x 1) != (x 2 != x 3))` is fuzzy Boolean yet NOT `(1, 1 / 8)`-holographic
by `exists_coord_maxSensitivity_le_of_isHolographic`. -/
theorem holoToPoly_benchmark_fin4 :
    let fProd : (Fin 4 → Bool) → ℝ := fun x ↦ boolToReal (x 0 && x 1)
    let fPar : (Fin 4 → Bool) → ℝ := fun x ↦ boolToReal ((x 0 != x 1) != (x 2 != x 3))
    (fProd (fun _ ↦ true) ≠ fProd (fun _ ↦ false) ∧
      IsHolographic 2 (1 / 8) fProd ∧
      HasPolynomialProperty (holoPolyBound 2 (1 / 8)) (3 / 8) fProd) ∧
    (IsFuzzyBoolean fPar ∧ ¬ IsHolographic 1 (1 / 8) fPar) := by
  intro fProd fPar
  have hfProd_fuzzy : IsFuzzyBoolean fProd := by
    rw [isFuzzyBoolean_iff]
    exact fun x ↦ boolToReal_mem_Icc _
  have hfProd_holo : IsHolographic 2 (1 / 8) fProd := by
    rw [isHolographic_def]
    let μ : Fin 2 → MeasureTheory.Measure (Fin 4) :=
      ![MeasureTheory.Measure.dirac 0, MeasureTheory.Measure.dirac 1]
    have hμ : ∀ j : Fin 2, MeasureTheory.IsProbabilityMeasure (μ j) := fun j ↦ by
      fin_cases j <;> exact MeasureTheory.Measure.dirac.isProbabilityMeasure
    refine ⟨μ, hμ, fun _ α ↦ boolToReal (α 0 && α 1), fun _ α ↦ boolToReal_mem_Icc _, fun x ↦ ?_⟩
    have hsub : {![0, 1]} ⊆
        {s : Fin 2 → Fin 4 |
          |fProd x - boolToReal ((x ∘ s) 0 && (x ∘ s) 1)| ≤ (1 / 8 : ℝ)} := by
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      simp [fProd]
    have hmass : (MeasureTheory.Measure.pi μ).real ({![0, 1]} : Set (Fin 2 → Fin 4)) = 1 := by
      rw [measureReal_pi_singleton, Fin.prod_univ_two]
      simp [μ, MeasureTheory.measureReal_def]
    calc
      (1 : ℝ) - 1 / 8 ≤ 1 := by norm_num
      _ = (MeasureTheory.Measure.pi μ).real ({![0, 1]} : Set (Fin 2 → Fin 4)) := hmass.symm
      _ ≤ (MeasureTheory.Measure.pi μ).real
            {s : Fin 2 → Fin 4 |
              |fProd x - boolToReal ((x ∘ s) 0 && (x ∘ s) 1)| ≤ (1 / 8 : ℝ)} :=
        MeasureTheory.measureReal_mono hsub
  have hfProd_poly : HasPolynomialProperty (holoPolyBound 2 (1 / 8)) (3 / 8) fProd := by
    simpa only [show (3 : ℝ) * (1 / 8) = 3 / 8 by norm_num] using
      hfProd_holo.hasPolynomialProperty (by norm_num) hfProd_fuzzy
  have hfPar_fuzzy : IsFuzzyBoolean fPar := by
    rw [isFuzzyBoolean_iff]
    exact fun x ↦ boolToReal_mem_Icc _
  have hfPar_not_holo : ¬ IsHolographic 1 (1 / 8) fPar := by
    intro hholo
    obtain ⟨i, hi⟩ :=
      exists_coord_maxSensitivity_le_of_isHolographic (by omega) (by norm_num) hfPar_fuzzy hholo
    have hflip :
        |fPar (Function.update (fun _ ↦ false) i (!false)) - fPar (fun _ ↦ false)| = 1 := by
      fin_cases i <;> norm_num [fPar, Function.update]
    have hbound := hi (fun _ ↦ false)
    rw [hflip] at hbound
    norm_num at hbound
  exact ⟨⟨by simp [fProd], hfProd_holo, hfProd_poly⟩, ⟨hfPar_fuzzy, hfPar_not_holo⟩⟩

end Benchmark

end BooleanFunction
