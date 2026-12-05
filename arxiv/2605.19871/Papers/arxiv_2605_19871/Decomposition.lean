module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Zhang, "Threshold Rules for the
   Classical Prophet Inequality", arXiv:2605.19871, https://arxiv.org/abs/2605.19871. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Threshold/Surplus Decomposition for Prophet Inequalities (`arXiv:2605.19871`, Sections 1–2)

Formalizes the classical single-threshold prophet inequality problem setting and the
threshold/surplus decomposition (`eq:decomposition`) from Sections 1–2 of Jiechen Zhang,
*Threshold Rules for the Classical Prophet Inequality* (`arXiv:2605.19871`).

## Main declarations

* `prophetMax`: prophet payoff $\mathsf{M} := \max_{1 \le i \le n} X_i$ (with empty maximum $0$).
* `stopIndicator`: stopping indicator
  $I_i := \mathbf{1}\{X_i > \tau\} \prod_{j < i} \mathbf{1}\{X_j \le \tau\}$.
* `thresholdAlg`: single-threshold stopping rule payoff $\mathsf{ALG} := \sum_{i=1}^n X_i I_i$.
* `marginalCdf`, `jointProdCdf`, `exceedProb`, `totalSurplus`: marginal CDFs $F_i$, product CDF
  $F(x) = \prod_{i=1}^n F_i(x)$, exceedance probability $p(\tau) = \mathbb{P}(\mathsf{M} > \tau)$,
  and aggregate expected surplus $R(\tau) = \sum_{i=1}^n \mathbb{E}[(X_i - \tau)^+]$.
* `jointProdCdf_eq_cdf_prophetMax`: $F(x) = \mathbb{P}(\mathsf{M} \le x)$ for independent
  nonnegative random variables.
* `thresholdAlg_pointwise_decomposition`, `integral_thresholdAlg_decomposition`: pointwise and
  expected threshold/surplus decomposition (`eq:decomposition`).

## Source correspondence

* `main.tex`:
  * Section 1 (Problem setting, lines 33–49): `prophetMax`, `marginalCdf`, `jointProdCdf`,
    `exceedProb`, `totalSurplus`, `jointProdCdf_eq_cdf_prophetMax`.
  * Section 2 (A common threshold decomposition, lines 50–68):
    `stopIndicator`, `thresholdAlg`, `thresholdAlg_pointwise_decomposition`,
    `integral_thresholdAlg_decomposition`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset

section Definitions

/-- Prophet payoff $\mathsf{M} := \max_{1 \le i \le n} X_i$, taking the empty maximum to be $0$
for nonnegative random variables. -/
def prophetMax {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.fold max 0 (fun i ↦ X i ω) Finset.univ

theorem prophetMax_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) :
    prophetMax X = fun ω ↦ Finset.fold max 0 (fun i ↦ X i ω) Finset.univ :=
  rfl

@[simp]
theorem prophetMax_zero {Ω : Type*} (X : Fin 0 → Ω → ℝ) (ω : Ω) :
    prophetMax X ω = 0 := by
  simp [prophetMax]

/-- Stopping indicator $I_i := \mathbf{1}\{X_i > \tau\} \prod_{j < i} \mathbf{1}\{X_j \le \tau\}$
recording whether the single-threshold rule stops at item $i$. -/
noncomputable def stopIndicator {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (τ : Ω → ℝ) (i : Fin n)
    (ω : Ω) : ℝ :=
  Set.indicator {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'} (fun _ ↦ (1 : ℝ)) ω

theorem stopIndicator_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (τ : Ω → ℝ) (i : Fin n) :
    stopIndicator X τ i =
      Set.indicator {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'} (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Single-threshold stopping rule payoff $\mathsf{ALG} := \sum_{i=1}^n X_i I_i$. -/
noncomputable def thresholdAlg {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (τ : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, X i ω * stopIndicator X τ i ω

theorem thresholdAlg_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (τ : Ω → ℝ) :
    thresholdAlg X τ = fun ω ↦ ∑ i : Fin n, X i ω * stopIndicator X τ i ω :=
  rfl

@[simp]
theorem thresholdAlg_zero {Ω : Type*} (X : Fin 0 → Ω → ℝ) (τ : Ω → ℝ) (ω : Ω) :
    thresholdAlg X τ ω = 0 := by
  simp [thresholdAlg]

/-- Marginal cumulative distribution function $F_i(x) := \mathbb{P}(X_i \le x)$. -/
noncomputable def marginalCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  cdf (P.map (X i)) x

theorem marginalCdf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (i : Fin n) :
    marginalCdf P X i = fun x ↦ cdf (P.map (X i)) x :=
  rfl

/-- Product cumulative distribution function $F(x) := \prod_{i=1}^n F_i(x)$. -/
noncomputable def jointProdCdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (x : ℝ) : ℝ :=
  ∏ i : Fin n, marginalCdf P X i x

theorem jointProdCdf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) :
    jointProdCdf P X = fun x ↦ ∏ i : Fin n, marginalCdf P X i x :=
  rfl

/-- Exceedance probability $p(\tau) := \mathbb{P}(\mathsf{M} > \tau)$. -/
noncomputable def exceedProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (τ : ℝ) : ℝ :=
  P.real {ω | τ < prophetMax X ω}

theorem exceedProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (τ : ℝ) :
    exceedProb P X τ = P.real {ω | τ < prophetMax X ω} :=
  rfl

/-- Aggregate expected surplus $R(\tau) := \sum_{i=1}^n \mathbb{E}[(X_i - \tau)^+]$. -/
noncomputable def totalSurplus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (τ : ℝ) : ℝ :=
  ∑ i : Fin n, ∫ ω, max (X i ω - τ) 0 ∂P

theorem totalSurplus_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) (τ : ℝ) :
    totalSurplus P X τ = ∑ i : Fin n, ∫ ω, max (X i ω - τ) 0 ∂P :=
  rfl

end Definitions

end Papers.arxiv_2605_19871

public section

namespace Papers.arxiv_2605_19871

open MeasureTheory ProbabilityTheory Finset

section PointwiseProperties

/-- Helper characterization of `Finset.fold max 0 f s ≤ c` for `0 ≤ c`. -/
private lemma fold_max_zero_le_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    Finset.fold max 0 f s ≤ c ↔ ∀ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hc]
  | insert a s ha ih =>
    simp [Finset.fold_insert ha, max_le_iff, ih]

/-- Helper existence of the first index `i : Fin n` with `τ < X i`. -/
private lemma exists_first_exceed {n : ℕ} {f : Fin n → ℝ} {t : ℝ} (hex : ∃ i : Fin n, t < f i) :
    ∃ i₀ : Fin n, t < f i₀ ∧ ∀ j < i₀, f j ≤ t := by
  classical
  have hexNat : ∃ k : ℕ, ∃ hk : k < n, t < f ⟨k, hk⟩ := by
    rcases hex with ⟨i, hi⟩
    exact ⟨i.1, i.2, hi⟩
  let k₀ : ℕ := Nat.find hexNat
  obtain ⟨hk₀, hf₀⟩ := Nat.find_spec hexNat
  refine ⟨⟨k₀, hk₀⟩, hf₀, fun j hj ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  exact Nat.find_min hexNat (show j.1 < k₀ from hj) ⟨j.2, hgt⟩

/-- The prophet payoff $\mathsf{M} = \max(0, \max_i X_i)$ is always nonnegative. -/
theorem prophetMax_nonneg {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ prophetMax X ω := by
  dsimp [prophetMax]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

/-- Each item's value is at most the prophet payoff. -/
theorem le_prophetMax {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    X i ω ≤ prophetMax X ω := by
  have hle : Finset.fold max 0 (fun j ↦ X j ω) Finset.univ ≤ prophetMax X ω := le_rfl
  exact (fold_max_zero_le_iff Finset.univ (fun j ↦ X j ω)
    (prophetMax_nonneg X ω)).mp hle i (Finset.mem_univ i)

/-- For $\tau \ge 0$, $\mathsf{M}(\omega) \le \tau$ if and only if $X_i(\omega) \le \tau$
for all $i$. -/
theorem prophetMax_le_iff {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ω : Ω) :
    prophetMax X ω ≤ τ ↔ ∀ i : Fin n, X i ω ≤ τ := by
  dsimp [prophetMax]
  rw [fold_max_zero_le_iff Finset.univ (fun i ↦ X i ω) hτ]
  simp

/-- For $\tau \ge 0$, $\tau < \mathsf{M}(\omega)$ if and only if $\tau < X_i(\omega)$
for some $i$. -/
theorem lt_prophetMax_iff {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (ω : Ω) :
    τ < prophetMax X ω ↔ ∃ i : Fin n, τ < X i ω := by
  rw [← not_iff_not, not_lt, not_exists]
  simp only [not_lt]
  exact prophetMax_le_iff X hτ ω

/-- Product form $I_i = \mathbf{1}\{X_i > \tau\} \prod_{j < i} \mathbf{1}\{X_j \le \tau\}$. -/
theorem stopIndicator_eq_prod {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (τ : Ω → ℝ)
    (i : Fin n) (ω : Ω) :
    stopIndicator X τ i ω =
      Set.indicator {ω' | τ ω' < X i ω'} (fun _ ↦ (1 : ℝ)) ω *
        ∏ j ∈ Finset.Iio i, Set.indicator {ω' | X j ω' ≤ τ ω'} (fun _ ↦ (1 : ℝ)) ω := by
  dsimp [stopIndicator]
  by_cases hi : τ ω < X i ω
  · by_cases hj : ∀ j < i, X j ω ≤ τ ω
    · have hprod :
          ∏ j ∈ Finset.Iio i, Set.indicator {ω' | X j ω' ≤ τ ω'} (fun _ ↦ (1 : ℝ)) ω = 1 :=
        Finset.prod_eq_one fun j hmem ↦
          Set.indicator_of_mem (hj j (Finset.mem_Iio.mp hmem)) _
      rw [Set.indicator_of_mem (show ω ∈ {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'}
            from ⟨hi, hj⟩), Set.indicator_of_mem hi, hprod, mul_one]
    · push Not at hj
      rcases hj with ⟨j₀, hj₀lt, hj₀gt⟩
      have hprod :
          ∏ j ∈ Finset.Iio i, Set.indicator {ω' | X j ω' ≤ τ ω'} (fun _ ↦ (1 : ℝ)) ω = 0 :=
        Finset.prod_eq_zero (Finset.mem_Iio.mpr hj₀lt)
          (Set.indicator_of_notMem (not_le.mpr hj₀gt) _)
      have hnot_all : ω ∉ {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'} := fun h ↦
        not_le.mpr hj₀gt (h.2 j₀ hj₀lt)
      rw [Set.indicator_of_notMem hnot_all, hprod, mul_zero]
  · have hnot_all : ω ∉ {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'} := fun h ↦ hi h.1
    rw [Set.indicator_of_notMem hnot_all, Set.indicator_of_notMem hi, zero_mul]

/-- Sum of stopping indicators equals $\mathbf{1}\{\mathsf{M} > \tau\}$ when $\tau \ge 0$. -/
theorem sum_stopIndicator_eq_indicator {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    {τ : Ω → ℝ} (hτ : ∀ ω, 0 ≤ τ ω) (ω : Ω) :
    ∑ i : Fin n, stopIndicator X τ i ω =
      Set.indicator {ω' | τ ω' < prophetMax X ω'} (fun _ ↦ (1 : ℝ)) ω := by
  by_cases hM : τ ω < prophetMax X ω
  · rw [Set.indicator_of_mem hM]
    have hex : ∃ i : Fin n, τ ω < X i ω := (lt_prophetMax_iff X (hτ ω) ω).mp hM
    obtain ⟨i₀, hi₀, hmin⟩ := exists_first_exceed hex
    have hsum : ∑ i : Fin n, stopIndicator X τ i ω = stopIndicator X τ i₀ ω := by
      refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_univ i₀) h)
      intro i _ hne
      dsimp [stopIndicator]
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨hi, hall⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_lt_of_ge (hmin i hlt) hi
      · exact not_lt_of_ge (hall i₀ hgt) hi₀
    rw [hsum, stopIndicator_def,
      Set.indicator_of_mem (show ω ∈ {ω' | τ ω' < X i₀ ω' ∧ ∀ j < i₀, X j ω' ≤ τ ω'}
        from ⟨hi₀, hmin⟩)]
  · rw [Set.indicator_of_notMem hM]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp [stopIndicator]
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨hi, _⟩
    exact hM ((lt_prophetMax_iff X (hτ ω) ω).mpr ⟨i, hi⟩)

/-- Pointwise threshold/surplus decomposition:
$\mathsf{ALG} = \tau \mathbf{1}\{\mathsf{M} > \tau\} + \sum_{i=1}^n (X_i - \tau)^+ I_i$. -/
theorem thresholdAlg_pointwise_decomposition {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    {τ : Ω → ℝ} (hτ : ∀ ω, 0 ≤ τ ω) (ω : Ω) :
    thresholdAlg X τ ω =
      Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω +
        ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω := by
  have hterm : ∀ i : Fin n,
      X i ω * stopIndicator X τ i ω =
        τ ω * stopIndicator X τ i ω + max (X i ω - τ ω) 0 * stopIndicator X τ i ω := by
    intro i
    dsimp [stopIndicator]
    by_cases h : τ ω < X i ω ∧ ∀ j < i, X j ω ≤ τ ω
    · rw [Set.indicator_of_mem h, max_eq_left (sub_nonneg.mpr (le_of_lt h.1))]
      ring
    · rw [Set.indicator_of_notMem h]
      ring
  dsimp [thresholdAlg]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_stopIndicator_eq_indicator X hτ ω]
  by_cases hM : τ ω < prophetMax X ω
  · rw [Set.indicator_of_mem hM, Set.indicator_of_mem hM, mul_one]
  · rw [Set.indicator_of_notMem hM, Set.indicator_of_notMem hM, mul_zero]

/-- Pointwise bound $\mathsf{ALG}(\omega) \le \mathsf{M}(\omega)$ when all $X_i(\omega) \ge 0$
and $\tau(\omega) \ge 0$. -/
theorem thresholdAlg_le_prophetMax {Ω : Type*} {n : ℕ} {X : Fin n → Ω → ℝ}
    {τ : Ω → ℝ} (hτ : ∀ ω, 0 ≤ τ ω) (ω : Ω) :
    thresholdAlg X τ ω ≤ prophetMax X ω := by
  by_cases hM : τ ω < prophetMax X ω
  · have hex : ∃ i : Fin n, τ ω < X i ω := (lt_prophetMax_iff X (hτ ω) ω).mp hM
    obtain ⟨i₀, hi₀, hmin⟩ := exists_first_exceed hex
    dsimp [thresholdAlg]
    have hsum : ∑ i : Fin n, X i ω * stopIndicator X τ i ω =
        X i₀ ω * stopIndicator X τ i₀ ω := by
      refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_univ i₀) h)
      intro i _ hne
      dsimp [stopIndicator]
      have hnot : ω ∉ {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'} := by
        rintro ⟨hi, hall⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact not_lt_of_ge (hmin i hlt) hi
        · exact not_lt_of_ge (hall i₀ hgt) hi₀
      rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [hsum, stopIndicator_def,
      Set.indicator_of_mem (show ω ∈ {ω' | τ ω' < X i₀ ω' ∧ ∀ j < i₀, X j ω' ≤ τ ω'}
        from ⟨hi₀, hmin⟩), mul_one]
    exact le_prophetMax X i₀ ω
  · dsimp [thresholdAlg]
    have hsum : ∑ i : Fin n, X i ω * stopIndicator X τ i ω = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp [stopIndicator]
      have hnot : ω ∉ {ω' | τ ω' < X i ω' ∧ ∀ j < i, X j ω' ≤ τ ω'} := fun h ↦
        hM ((lt_prophetMax_iff X (hτ ω) ω).mpr ⟨i, h.1⟩)
      rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [hsum]
    exact prophetMax_nonneg X ω

/-- Nonnegativity of `thresholdAlg` when all $X_i(\omega) \ge 0$. -/
theorem thresholdAlg_nonneg {Ω : Type*} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i ω, 0 ≤ X i ω) (τ : Ω → ℝ) (ω : Ω) :
    0 ≤ thresholdAlg X τ ω := by
  dsimp [thresholdAlg]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hX i ω) ?_
  dsimp [stopIndicator]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

end PointwiseProperties

section MeasurabilityAndExpectation

/-- Helper: finite sums of integrable functions are integrable. -/
private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Measurability of `prophetMax`. -/
theorem measurable_prophetMax {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) :
    Measurable (prophetMax X) := by
  rw [prophetMax_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.fold_insert ha]
    exact (hX a).max ih

/-- Measurability of `stopIndicator`. -/
theorem measurable_stopIndicator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {τ : Ω → ℝ} (hτ : Measurable τ) (i : Fin n) :
    Measurable (stopIndicator X τ i) := by
  have hset_eq : {ω | τ ω < X i ω ∧ ∀ j < i, X j ω ≤ τ ω} =
      {ω | τ ω < X i ω ∧ ∀ j ∈ Finset.Iio i, X j ω ≤ τ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_Iio]
  rw [stopIndicator_def, hset_eq]
  refine measurable_const.indicator ?_
  rw [Set.ofPred_and]
  refine (measurableSet_lt hτ (hX i)).inter ?_
  have hset : {ω | ∀ j ∈ Finset.Iio i, X j ω ≤ τ ω} =
      ⋂ j ∈ Finset.Iio i, {ω | X j ω ≤ τ ω} := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ ↦ measurableSet_le (hX j) hτ

/-- Measurability of `thresholdAlg`. -/
theorem measurable_thresholdAlg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {τ : Ω → ℝ} (hτ : Measurable τ) :
    Measurable (thresholdAlg X τ) := by
  rw [thresholdAlg_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (hX i).mul (measurable_stopIndicator hX hτ i)

/-- Marginal CDF identity $F_i(x) = \mathbb{P}(X_i \le x)$. -/
theorem marginalCdf_eq_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (i : Fin n) (x : ℝ) :
    marginalCdf P X i x = P.real {ω | X i ω ≤ x} := by
  have hp : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  dsimp [marginalCdf]
  rw [cdf_eq_real, Measure.real, Measure.map_apply (hX i) measurableSet_Iic]
  rfl

/-- For independent nonnegative random variables $X_1, \dots, X_n$ and $x \ge 0$,
$F(x) = \prod_{i=1}^n F_i(x) = \mathbb{P}(\mathsf{M} \le x) = \mathrm{cdf}(\mathsf{M})(x)$. -/
theorem jointProdCdf_eq_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {x : ℝ} (hx : 0 ≤ x) :
    jointProdCdf P X x = P.real {ω | prophetMax X ω ≤ x} := by
  have hset : {ω | prophetMax X ω ≤ x} = ⋂ i : Fin n, {ω | X i ω ≤ x} := by
    ext ω
    simp [prophetMax_le_iff X hx ω]
  have hmeas_inter : P (⋂ i : Fin n, {ω | X i ω ≤ x}) = ∏ i : Fin n, P {ω | X i ω ≤ x} :=
    hX_indep.meas_iInter fun i ↦ ⟨Set.Iic x, measurableSet_Iic, rfl⟩
  dsimp [jointProdCdf]
  simp_rw [marginalCdf_eq_real hX_meas, Measure.real]
  rw [← ENNReal.toReal_prod, ← hmeas_inter, ← hset]

/-- For independent nonnegative random variables $X_1, \dots, X_n$ and $x \ge 0$,
$F(x) = \mathrm{cdf}(\mathbb{P} \circ \mathsf{M}^{-1})(x)$. -/
theorem jointProdCdf_eq_cdf_prophetMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {x : ℝ} (hx : 0 ≤ x) :
    jointProdCdf P X x = cdf (P.map (prophetMax X)) x := by
  have hp : IsProbabilityMeasure (P.map (prophetMax X)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_prophetMax hX_meas).aemeasurable).mpr
      inferInstance
  rw [jointProdCdf_eq_real hX_meas hX_indep hx, cdf_eq_real]
  simp only [Measure.real, Measure.map_apply (measurable_prophetMax hX_meas) measurableSet_Iic]
  rfl

/-- Exceedance probability relation $p(\tau) = 1 - F(\tau)$ for $\tau \ge 0$. -/
theorem exceedProb_eq_one_sub_jointProdCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {τ : ℝ} (hτ : 0 ≤ τ) :
    exceedProb P X τ = 1 - jointProdCdf P X τ := by
  dsimp [exceedProb]
  rw [jointProdCdf_eq_real hX_meas hX_indep hτ]
  have hcompl : {ω | τ < prophetMax X ω} = (prophetMax X ⁻¹' Set.Iic τ)ᶜ := by
    ext ω
    simp
  rw [hcompl, probReal_compl_eq_one_sub ((measurable_prophetMax hX_meas) measurableSet_Iic)]
  rfl

/-- Integrability of `prophetMax` when each $X_i$ is nonnegative and integrable. -/
theorem integrable_prophetMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) :
    Integrable (prophetMax X) P := by
  refine Integrable.mono' (integrable_sum_finset Finset.univ fun i _ ↦ hX_int i)
    (measurable_prophetMax hX_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (prophetMax_nonneg X ω)]
  dsimp [prophetMax]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha]
    exact max_le (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun i _ ↦ hX_nn i ω))
      (le_add_of_nonneg_of_le (hX_nn a ω) ih)

/-- Integrability of `thresholdAlg` when each $X_i$ is nonnegative and integrable. -/
theorem integrable_thresholdAlg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) :
    Integrable (thresholdAlg X τ) P := by
  refine Integrable.mono' (integrable_prophetMax hX_meas hX_nn hX_int)
    (measurable_thresholdAlg hX_meas hτ_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (thresholdAlg_nonneg hX_nn τ ω)]
  exact thresholdAlg_le_prophetMax hτ_nn ω

/-- Expected threshold/surplus decomposition (`eq:decomposition`, Section 2):
$$\mathbb{E}[\mathsf{ALG}] = \mathbb{E}[\tau \mathbf{1}\{\mathsf{M} > \tau\}]
  + \mathbb{E}\left[\sum_{i=1}^n (X_i - \tau)^+ I_i\right].$$ -/
theorem integral_thresholdAlg_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) P) {τ : Ω → ℝ} (hτ_meas : Measurable τ)
    (hτ_nn : ∀ ω, 0 ≤ τ ω) :
    ∫ ω, thresholdAlg X τ ω ∂P =
      (∫ ω, Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω ∂P) +
        ∫ ω, ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω ∂P := by
  have hint1 : Integrable (Set.indicator {ω' | τ ω' < prophetMax X ω'} τ) P := by
    refine Integrable.mono' (integrable_prophetMax hX_meas hX_nn hX_int)
      (hτ_meas.indicator
        (measurableSet_lt hτ_meas (measurable_prophetMax hX_meas))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hM : τ ω < prophetMax X ω
    · rw [Set.indicator_of_mem hM, Real.norm_of_nonneg (hτ_nn ω)]
      exact le_of_lt hM
    · rw [Set.indicator_of_notMem hM, norm_zero]
      exact prophetMax_nonneg X ω
  have hint2 : Integrable (fun ω ↦ ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) P := by
    have heq : (fun ω ↦ ∑ i : Fin n, max (X i ω - τ ω) 0 * stopIndicator X τ i ω) =
        fun ω ↦ thresholdAlg X τ ω - Set.indicator {ω' | τ ω' < prophetMax X ω'} τ ω := by
      ext ω
      linarith [thresholdAlg_pointwise_decomposition X hτ_nn ω]
    rw [heq]
    exact (integrable_thresholdAlg hX_meas hX_nn hX_int hτ_meas hτ_nn).sub hint1
  simp_rw [thresholdAlg_pointwise_decomposition X hτ_nn]
  exact integral_add hint1 hint2

end MeasurabilityAndExpectation

end Papers.arxiv_2605_19871
