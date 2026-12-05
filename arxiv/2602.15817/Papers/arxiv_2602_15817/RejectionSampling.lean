module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yang Yu, Songyuan Zhang,
   Matthew Cleaveland, Mitchell Black, Chuchu Fan, "Solving Parameter-Robust Avoid Problems with
   Unknown Feasibility using Reinforcement Learning", arXiv:2602.15817 (v1),
   https://arxiv.org/abs/2602.15817. Original paper copyright (c) 2026 the author(s) and
   (c) 2025 Massachusetts Institute of Technology (see camera.tex),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2602_15817.FeasibilityClassifier

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coupled Rejection-Sampling Iterates, Fixed Points, and Worst-Case Policy Bounds

Formalization under standard Lean axioms of the coupled rejection-sampling classifier iterates,
self-consistent threshold fixed-point existence and uniqueness, worst-case policy error bounds,
and intended-domain joint witnesses from Section 4.1 (`camera.tex:302`) and Appendix A.4
(`subtex/proofs.tex:86-187`) of `arXiv:2602.15817v1`.

## Main declarations

- `rejThresholdCandidate`, `rejThresholdCandidate_nonneg`, `rejThresholdCandidate_le`,
  `rejThresholdCandidate_mul_eq`: truncated threshold fixed-point operator.
- `rejSamplerDensity`, `rejCondStep`, `rejSamplerDensity_nonneg`, `rejCondStep_nonneg`,
  `rejCondStep_le`, `rejCondStep_eq_zero_of_eq_zero`: coupled rejection-sampling density and
  conditional update step.
- `rejCondStep_eq_self_iff`, `rejThresholdCandidate_isFixedPt_of_integral_eq`,
  `exists_rejFixedPoint_of_pos`, `rejThresholdFixedPoint_eq_of_ae_nonclip`: exact fixed-point
  characterization, existence/uniqueness via the intermediate value theorem, and non-clipping
  closed form.
- `rejThresholdFixedPoint_worst_policy_z_ge`, `repaired_worst_policy_bound`: repaired worst-case
  policy error bound for canonical threshold fixed points.
- `exists_claimed_rejection_fixedPoint_not_fixedPoint`,
  `exists_claimed_worst_policy_fixedPoint_not_fixedPoint`,
  `exists_absorbing_fixedPoint_violating_worst_policy_bound`: source discrepancy counterexamples.
- `witness_joint_theorems`: joint intended-domain witness on `Fin 2` covering KL optimality,
  false-negative/false-positive bounds, rejection-sampling fixed points, and the repaired
  worst-case policy bound.

## Source correspondence

In `camera.tex` and `subtex/proofs.tex` (`arXiv:2602.15817v1`):
- `camera.tex:302`, Appendix A.4 (`subtex/proofs.tex:86-170`): `rejSamplerDensity`,
  `rejCondStep`, `rejThresholdCandidate`, `rejCondStep_eq_self_iff`,
  `exists_rejFixedPoint_of_pos`, `rejThresholdFixedPoint_eq_of_ae_nonclip`.
- `\label{prop:clsfy_worst_policy_bound}` (`subtex/proofs.tex:174-187`):
  `rejThresholdFixedPoint_worst_policy_z_ge`, `repaired_worst_policy_bound`.

## Formalization notes

In `subtex/proofs.tex` (`arXiv:2602.15817v1`):
1. `subtex/proofs.tex:99-108` (and derivation lines `146-170`) states the rejection-sampling fixed
   point has closed form
   $\max(0, p^\pi(\mathfrak{f}=0 \mid \theta) -
   \alpha \frac{p_{\mathcal{D}_f}(\theta) p^\pi(\mathfrak{f}=0)}{p(\theta)})$
   by substituting the unclipped branch into
   $q^{(\infty)}(\mathfrak{f}=0) =
   \int q^{(\infty)}(\mathfrak{f}=0 \mid \theta) p(\theta)\, d\theta$.
   Whenever truncation at $0$ occurs, this undercounts $q^{(\infty)}(\mathfrak{f}=0)$ and fails to
   yield a fixed point (`exists_claimed_rejection_fixedPoint_not_fixedPoint`, and under the
   worst-case policy $p^\pi(\mathfrak{f}=0 \mid \theta) \equiv 1$ in
   `exists_claimed_worst_policy_fixedPoint_not_fixedPoint`).
2. `subtex/proofs.tex:174-180` (`\label{prop:clsfy_worst_policy_bound}`) states the upper bound
   $q^{(\infty)}(\mathfrak{f}=0 \mid \theta) \le \epsilon$ for arbitrary fixed points of the
   iterates, whereas $0$ is absorbing (`subtex/proofs.tex:114`), allowing fixed points truncated to
   $0$ on part of the space to violate the bound elsewhere
   (`exists_absorbing_fixedPoint_violating_worst_policy_bound`). The bound holds for every
   non-absorbing threshold fixed point (`repaired_worst_policy_bound`).
-/

@[expose] public section

open MeasureTheory InformationTheory

open scoped ENNReal

namespace Papers.arxiv_2602_15817

/-! ### Section 1: Coupled Rejection-Sampling Algebra and Iterates -/

section RejectionAlgebra

variable {Θ : Type*}

/-- Threshold fixed-point candidate `max 0 (pPi₀ θ - (α / (1 - α)) * (pDf θ * z / p θ))`. -/
noncomputable def rejThresholdCandidate (α : ℝ) (p pDf pPi₀ : Θ → ℝ) (z : ℝ) (θ : Θ) : ℝ :=
  max 0 (pPi₀ θ - (α / (1 - α)) * (pDf θ * z / p θ))

theorem rejThresholdCandidate_def (α : ℝ) (p pDf pPi₀ : Θ → ℝ) (z : ℝ) :
    rejThresholdCandidate α p pDf pPi₀ z =
      fun θ ↦ max 0 (pPi₀ θ - (α / (1 - α)) * (pDf θ * z / p θ)) := rfl

@[simp, grind =] lemma rejThresholdCandidate_apply (α : ℝ) (p pDf pPi₀ : Θ → ℝ) (z : ℝ)
    (θ : Θ) :
    rejThresholdCandidate α p pDf pPi₀ z θ =
      max 0 (pPi₀ θ - (α / (1 - α)) * (pDf θ * z / p θ)) := rfl

/-- Nonnegativity of `rejThresholdCandidate α p pDf pPi₀ z θ`. -/
theorem rejThresholdCandidate_nonneg (α : ℝ) (p pDf pPi₀ : Θ → ℝ) (z : ℝ) (θ : Θ) :
    0 ≤ rejThresholdCandidate α p pDf pPi₀ z θ :=
  le_max_left _ _

/-- Upper bound `rejThresholdCandidate α p pDf pPi₀ z θ ≤ pPi₀ θ` for `α ∈ [0, 1)`,
nonnegative `p θ`, `pDf θ`, `z`, and `0 ≤ pPi₀ θ`. -/
theorem rejThresholdCandidate_le {α : ℝ} {p pDf pPi₀ : Θ → ℝ} {z : ℝ} {θ : Θ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hp : 0 ≤ p θ) (hpDf : 0 ≤ pDf θ) (hz : 0 ≤ z)
    (hpPi : 0 ≤ pPi₀ θ) :
    rejThresholdCandidate α p pDf pPi₀ z θ ≤ pPi₀ θ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsub : 0 ≤ (α / (1 - α)) * (pDf θ * z / p θ) := by positivity
  exact max_le hpPi (sub_le_self _ hsub)

/-- Cleared-denominator identity for `rejThresholdCandidate α p pDf pPi₀ z θ * p θ` when
`0 < p θ`. -/
theorem rejThresholdCandidate_mul_eq {α : ℝ} {p pDf pPi₀ : Θ → ℝ} {z : ℝ} {θ : Θ}
    (hp : 0 < p θ) :
    rejThresholdCandidate α p pDf pPi₀ z θ * p θ =
      max 0 (pPi₀ θ * p θ - (α / (1 - α)) * pDf θ * z) := by
  rw [rejThresholdCandidate_apply, max_mul_of_nonneg _ _ hp.le, zero_mul, sub_mul]
  congr 2; field_simp [hp.ne']

end RejectionAlgebra

section RejectionSampling

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Rejection-sampling parameter density `ρ^{(k)}(θ) = q(θ) p(θ) / ∫ q(t) p(t) dμ(t)`. -/
noncomputable def rejSamplerDensity (μ : Measure Θ) (p q : Θ → ℝ) (θ : Θ) : ℝ :=
  (q θ * p θ) / ∫ t, q t * p t ∂μ

theorem rejSamplerDensity_def (μ : Measure Θ) (p q : Θ → ℝ) :
    rejSamplerDensity μ p q = fun θ ↦ (q θ * p θ) / ∫ t, q t * p t ∂μ := rfl

@[simp, grind =] lemma rejSamplerDensity_apply (μ : Measure Θ) (p q : Θ → ℝ) (θ : Θ) :
    rejSamplerDensity μ p q θ = (q θ * p θ) / ∫ t, q t * p t ∂μ := rfl

/-- One coupled rejection-sampling conditional update `q^{(k+1)}(f = 0 | θ)`. -/
noncomputable def rejCondStep (μ : Measure Θ) (α : ℝ) (p pDf pPi₀ q : Θ → ℝ)
    (θ : Θ) : ℝ :=
  pPi₀ θ * (((1 - α) * rejSamplerDensity μ p q θ) /
    (α * pDf θ + (1 - α) * rejSamplerDensity μ p q θ))

theorem rejCondStep_def (μ : Measure Θ) (α : ℝ) (p pDf pPi₀ q : Θ → ℝ) :
    rejCondStep μ α p pDf pPi₀ q = fun θ ↦
      pPi₀ θ * (((1 - α) * rejSamplerDensity μ p q θ) /
        (α * pDf θ + (1 - α) * rejSamplerDensity μ p q θ)) := rfl

@[simp, grind =] lemma rejCondStep_apply (μ : Measure Θ) (α : ℝ) (p pDf pPi₀ q : Θ → ℝ)
    (θ : Θ) :
    rejCondStep μ α p pDf pPi₀ q θ =
      pPi₀ θ * (((1 - α) * rejSamplerDensity μ p q θ) /
        (α * pDf θ + (1 - α) * rejSamplerDensity μ p q θ)) := rfl

/-- Nonnegativity of `rejSamplerDensity μ p q θ` when `p` and `q` are everywhere nonnegative. -/
theorem rejSamplerDensity_nonneg {μ : Measure Θ} {p q : Θ → ℝ} {θ : Θ}
    (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t) : 0 ≤ rejSamplerDensity μ p q θ :=
  div_nonneg (mul_nonneg (hq θ) (hp θ)) (integral_nonneg fun t ↦ mul_nonneg (hq t) (hp t))

/-- Nonnegativity of `rejCondStep μ α p pDf pPi₀ q θ` under `α ∈ [0, 1]` and nonnegative
inputs. -/
theorem rejCondStep_nonneg {μ : Measure Θ} {α : ℝ} {p pDf pPi₀ q : Θ → ℝ} {θ : Θ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (hpDf : 0 ≤ pDf θ) (hpPi : 0 ≤ pPi₀ θ) :
    0 ≤ rejCondStep μ α p pDf pPi₀ q θ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hρ : 0 ≤ rejSamplerDensity μ p q θ := rejSamplerDensity_nonneg hp hq
  exact mul_nonneg hpPi (div_nonneg (mul_nonneg h1α hρ)
    (add_nonneg (mul_nonneg hα0 hpDf) (mul_nonneg h1α hρ)))

/-- Policy-error upper bound `rejCondStep μ α p pDf pPi₀ q θ ≤ pPi₀ θ` for `α ∈ [0, 1)` and
nonnegative inputs. -/
theorem rejCondStep_le {μ : Measure Θ} {α : ℝ} {p pDf pPi₀ q : Θ → ℝ} {θ : Θ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (hpDf : 0 ≤ pDf θ) (hpPi : 0 ≤ pPi₀ θ) :
    rejCondStep μ α p pDf pPi₀ q θ ≤ pPi₀ θ := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hρ : 0 ≤ rejSamplerDensity μ p q θ := rejSamplerDensity_nonneg hp hq
  have hfrac : ((1 - α) * rejSamplerDensity μ p q θ) /
      (α * pDf θ + (1 - α) * rejSamplerDensity μ p q θ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (add_nonneg (mul_nonneg hα0 hpDf) (mul_nonneg h1α hρ))
    linarith [mul_nonneg hα0 hpDf]
  exact mul_le_of_le_one_right hpPi hfrac

/-- Absorption at zero: `q θ = 0` implies `rejCondStep μ α p pDf pPi₀ q θ = 0`. -/
theorem rejCondStep_eq_zero_of_eq_zero {μ : Measure Θ} {α : ℝ} {p pDf pPi₀ q : Θ → ℝ} {θ : Θ}
    (hq : q θ = 0) : rejCondStep μ α p pDf pPi₀ q θ = 0 := by
  simp [rejCondStep_apply, rejSamplerDensity_apply, hq]

private lemma uniform_fin2_integral_eq (f : Fin 2 → ℝ) :
    ∫ t, f t ∂((1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2))) = (f 0 + f 1) / 2 := by
  rw [integral_smul_measure, integral_count, Fin.sum_univ_two, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma uniform_fin2_isProbability :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure (Fin 2))) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ]
  simp only [one_div, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-! ### Section 2: Rejection-Sampling Errata Counterexamples -/

/-- Erratum witness: the claimed closed-form rejection-sampling formula
`max 0 (pPi₀ θ - α * pDf θ * (∫ pPi₀ * p) / p θ)` fails to be a fixed point of `rejCondStep`
when clipping occurs on `Fin 2` with uniform probability measure (`3 / 5 ≠ 13 / 20`), whereas
`![0, 3 / 5]` is the true fixed point. -/
theorem exists_claimed_rejection_fixedPoint_not_fixedPoint :
    ∃ (μ : Measure (Fin 2)) (α : ℝ) (p pDf pPi₀ qClaimed qTrue : Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ θ, 0 < p θ) ∧ (∀ θ, 0 < pDf θ) ∧ (∀ θ, pPi₀ θ ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∫ θ, p θ ∂μ = 1) ∧ (∫ θ, pDf θ ∂μ = 1) ∧
      (∀ θ, qClaimed θ = max 0 (pPi₀ θ - α * pDf θ * (∫ t, pPi₀ t * p t ∂μ) / p θ)) ∧
      qClaimed 1 = 13 / 20 ∧
      rejCondStep μ α p pDf pPi₀ qClaimed 1 = 3 / 5 ∧
      rejCondStep μ α p pDf pPi₀ qClaimed 1 ≠ qClaimed 1 ∧
      (∀ θ, rejCondStep μ α p pDf pPi₀ qTrue θ = qTrue θ) ∧
      qTrue = ![0, 3 / 5] := by
  let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let pDf : Fin 2 → ℝ := fun _ ↦ 1
  let pPi₀ : Fin 2 → ℝ := ![1 / 10, 9 / 10]
  let qClaimed : Fin 2 → ℝ := ![0, 13 / 20]
  let qTrue : Fin 2 → ℝ := ![0, 3 / 5]
  refine ⟨μ, 1 / 2, p, pDf, pPi₀, qClaimed, qTrue, uniform_fin2_isProbability,
    ⟨by norm_num, by norm_num⟩, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun i ↦ by fin_cases i <;> constructor <;> norm_num [pPi₀], ?_, ?_, ?_,
    by norm_num [qClaimed], ?_, ?_, ?_, rfl⟩
  · rw [uniform_fin2_integral_eq]; norm_num [p]
  · rw [uniform_fin2_integral_eq]; norm_num [pDf]
  · intro i
    have hint : ∫ t, pPi₀ t * p t ∂μ = 1 / 2 := by
      rw [uniform_fin2_integral_eq]; norm_num [pPi₀, p]
    fin_cases i <;> rw [hint] <;> norm_num [qClaimed, pPi₀, pDf, p]
  · simp only [rejCondStep_apply, rejSamplerDensity_apply]
    rw [uniform_fin2_integral_eq]
    norm_num [qClaimed, p, pDf, pPi₀]
  · simp only [rejCondStep_apply, rejSamplerDensity_apply]
    rw [uniform_fin2_integral_eq]
    norm_num [qClaimed, p, pDf, pPi₀]
  · intro i
    fin_cases i
    · exact rejCondStep_eq_zero_of_eq_zero (by norm_num [qTrue])
    · simp only [rejCondStep_apply, rejSamplerDensity_apply]
      rw [uniform_fin2_integral_eq]
      norm_num [qTrue, p, pDf, pPi₀]

/-- Erratum witness under the global worst-case policy `pPi₀ ≡ 1`: the claimed rejection-sampling
formula fails to be a fixed point when clipping occurs (`2 / 3 ≠ 13 / 18`). -/
theorem exists_claimed_worst_policy_fixedPoint_not_fixedPoint :
    ∃ (μ : Measure (Fin 2)) (α : ℝ) (p pDf pPi₀ qClaimed : Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ θ, 0 < p θ) ∧ (∀ θ, 0 < pDf θ) ∧ (∀ θ, pPi₀ θ = 1) ∧
      (∫ θ, p θ ∂μ = 1) ∧ (∫ θ, pDf θ ∂μ = 1) ∧
      (∀ θ, qClaimed θ = max 0 (pPi₀ θ - α * pDf θ * (∫ t, pPi₀ t * p t ∂μ) / p θ)) ∧
      qClaimed 0 = 13 / 18 ∧
      rejCondStep μ α p pDf pPi₀ qClaimed 0 = 2 / 3 ∧
      rejCondStep μ α p pDf pPi₀ qClaimed 0 ≠ qClaimed 0 := by
  let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
  let p : Fin 2 → ℝ := ![9 / 5, 1 / 5]
  let pDf : Fin 2 → ℝ := ![1, 1]
  let pPi₀ : Fin 2 → ℝ := fun _ ↦ 1
  let qClaimed : Fin 2 → ℝ := ![13 / 18, 0]
  refine ⟨μ, 1 / 2, p, pDf, pPi₀, qClaimed, uniform_fin2_isProbability,
    ⟨by norm_num, by norm_num⟩, fun i ↦ by fin_cases i <;> norm_num [p],
    fun i ↦ by fin_cases i <;> norm_num [pDf], fun _ ↦ rfl, ?_, ?_, ?_,
    by norm_num [qClaimed], ?_, ?_⟩
  · rw [uniform_fin2_integral_eq]; norm_num [p]
  · rw [uniform_fin2_integral_eq]; norm_num [pDf]
  · intro i
    have hint : ∫ t, pPi₀ t * p t ∂μ = 1 := by
      rw [uniform_fin2_integral_eq]; norm_num [pPi₀, p]
    fin_cases i <;> rw [hint] <;> norm_num [qClaimed, pPi₀, pDf, p]
  · simp only [rejCondStep_apply, rejSamplerDensity_apply]
    rw [uniform_fin2_integral_eq]
    norm_num [qClaimed, p, pDf, pPi₀]
  · simp only [rejCondStep_apply, rejSamplerDensity_apply]
    rw [uniform_fin2_integral_eq]
    norm_num [qClaimed, p, pDf, pPi₀]

/-- Erratum witness for the worst-case policy bound: because `0` is absorbing for `rejCondStep`,
an arbitrary fixed point `q = ![2 / 3, 0]` under the worst-case policy `pPi₀ ≡ 1` can satisfy
`(1 - ε) * (p 0 / pDf 0) ≤ α` while violating `q 0 ≤ ε`. -/
theorem exists_absorbing_fixedPoint_violating_worst_policy_bound :
    ∃ (μ : Measure (Fin 2)) (α ε : ℝ) (p pDf pPi₀ q : Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ θ, 0 < p θ) ∧ (∀ θ, 0 < pDf θ) ∧ (∀ θ, pPi₀ θ = 1) ∧
      (∫ θ, p θ ∂μ = 1) ∧ (∫ θ, pDf θ ∂μ = 1) ∧
      (∀ θ, 0 ≤ q θ) ∧ (∀ θ, rejCondStep μ α p pDf pPi₀ q θ = q θ) ∧
      (1 - ε) * (p 0 / pDf 0) ≤ α ∧ ε < q 0 := by
  let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let pDf : Fin 2 → ℝ := fun _ ↦ 1
  let pPi₀ : Fin 2 → ℝ := fun _ ↦ 1
  let q : Fin 2 → ℝ := ![2 / 3, 0]
  refine ⟨μ, 1 / 2, 11 / 20, p, pDf, pPi₀, q, uniform_fin2_isProbability,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ rfl, ?_, ?_,
    fun i ↦ by fin_cases i <;> norm_num [q], ?_, by norm_num [p, pDf], by norm_num [q]⟩
  · rw [uniform_fin2_integral_eq]; norm_num [p]
  · rw [uniform_fin2_integral_eq]; norm_num [pDf]
  · intro i
    fin_cases i
    · simp only [rejCondStep_apply, rejSamplerDensity_apply]
      rw [uniform_fin2_integral_eq]
      norm_num [q, p, pDf, pPi₀]
    · exact rejCondStep_eq_zero_of_eq_zero (by norm_num [q])

/-! ### Section 3: Fixed-Point Existence, Uniqueness, and Worst-Case Policy Bound -/

/-- Exact fixed-point characterization for `rejCondStep` when `z = ∫ q * p > 0`. -/
theorem rejCondStep_eq_self_iff {μ : Measure Θ} {α : ℝ} {p pDf pPi₀ q : Θ → ℝ} {θ : Θ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < ∫ t, q t * p t ∂μ)
    (hp : 0 < p θ) (hpDf : 0 ≤ pDf θ) (hq : 0 ≤ q θ) :
    rejCondStep μ α p pDf pPi₀ q θ = q θ ↔
      q θ = 0 ∨ q θ = pPi₀ θ - (α / (1 - α)) * (pDf θ * (∫ t, q t * p t ∂μ) / p θ) := by
  set z := ∫ t, q t * p t ∂μ
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rcases eq_or_lt_of_le hq with hq0 | hq_pos
  · constructor
    · intro _; exact Or.inl hq0.symm
    · intro _; rw [rejCondStep_eq_zero_of_eq_zero hq0.symm, hq0]
  · have hρ_pos : 0 < rejSamplerDensity μ p q θ :=
      div_pos (mul_pos hq_pos hp) hz
    have hden : 0 < α * pDf θ + (1 - α) * rejSamplerDensity μ p q θ := by
      linarith [mul_nonneg hα0.le hpDf, mul_pos h1α hρ_pos]
    constructor
    · intro hfix
      right
      rw [rejCondStep_apply, mul_div_assoc', div_eq_iff hden.ne'] at hfix
      rw [rejSamplerDensity_apply] at hfix
      have hdiv : (pPi₀ θ * ((1 - α) * (q θ * p θ / z))) * z =
          (q θ * (α * pDf θ + (1 - α) * (q θ * p θ / z))) * z := by rw [hfix]
      have hcancel : q θ * (pPi₀ θ * (1 - α) * p θ) =
          q θ * (α * pDf θ * z + (1 - α) * q θ * p θ) := by
        calc q θ * (pPi₀ θ * (1 - α) * p θ)
            = (pPi₀ θ * ((1 - α) * (q θ * p θ / z))) * z := by field_simp [hz.ne']
          _ = (q θ * (α * pDf θ + (1 - α) * (q θ * p θ / z))) * z := hdiv
          _ = q θ * (α * pDf θ * z + (1 - α) * q θ * p θ) := by field_simp [hz.ne']
      have hlin := mul_left_cancel₀ hq_pos.ne' hcancel
      field_simp [h1α.ne', hp.ne']; linarith
    · rintro (hq0 | hq_eq)
      · exact absurd hq0 hq_pos.ne'
      · rw [rejCondStep_apply, mul_div_assoc', div_eq_iff hden.ne', rejSamplerDensity_apply]
        have hlin : q θ * ((1 - α) * p θ) =
            pPi₀ θ * ((1 - α) * p θ) - α * pDf θ * z := by
          rw [hq_eq]; field_simp [h1α.ne', hp.ne']
        have hq_mul : q θ * (q θ * ((1 - α) * p θ)) =
            q θ * (pPi₀ θ * ((1 - α) * p θ) - α * pDf θ * z) := congrArg (q θ * ·) hlin
        have hmul_z : q θ * (α * pDf θ * z + (1 - α) * q θ * p θ) =
            pPi₀ θ * ((1 - α) * (q θ * p θ)) := by linarith
        calc pPi₀ θ * ((1 - α) * (q θ * p θ / z))
            = (pPi₀ θ * ((1 - α) * (q θ * p θ))) / z := by ring
          _ = (q θ * (α * pDf θ * z + (1 - α) * q θ * p θ)) / z := by rw [hmul_z]
          _ = q θ * (α * pDf θ + (1 - α) * (q θ * p θ / z)) := by field_simp [hz.ne']

/-- Any positive self-consistent integral `z = ∫ rejThresholdCandidate ... z * p` yields an exact
fixed point of `rejCondStep`. -/
theorem rejThresholdCandidate_isFixedPt_of_integral_eq {μ : Measure Θ} {α z : ℝ}
    {p pDf pPi₀ : Θ → ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz_pos : 0 < z)
    (hz_eq : ∫ t, rejThresholdCandidate α p pDf pPi₀ z t * p t ∂μ = z)
    (hp : ∀ θ, 0 < p θ) (hpDf : ∀ θ, 0 ≤ pDf θ) :
    ∀ θ, rejCondStep μ α p pDf pPi₀ (rejThresholdCandidate α p pDf pPi₀ z) θ =
      rejThresholdCandidate α p pDf pPi₀ z θ := by
  intro θ
  have hz_pos' : 0 < ∫ t, rejThresholdCandidate α p pDf pPi₀ z t * p t ∂μ :=
    hz_eq.symm ▸ hz_pos
  refine (rejCondStep_eq_self_iff hα0 hα1 hz_pos' (hp θ) (hpDf θ)
    (rejThresholdCandidate_nonneg α p pDf pPi₀ z θ)).mpr ?_
  rw [hz_eq, rejThresholdCandidate_apply]
  exact le_total (pPi₀ θ - (α / (1 - α)) * (pDf θ * z / p θ)) 0 |>.imp
    (fun hle ↦ max_eq_left hle) (fun hge ↦ max_eq_right hge)

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_left ha, max_eq_left hb]
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_right ha, max_eq_right hb]

private lemma integrable_max_zero_sub {μ : Measure Θ} {u v : Θ → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun t ↦ max 0 (u t - v t)) μ := by
  have hd : Integrable (fun t ↦ u t - v t) μ := hu.sub hv
  refine hd.norm.mono'
    ((continuous_const.max continuous_id).comp_aestronglyMeasurable hd.aestronglyMeasurable)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  rcases le_total (u t - v t) 0 with hle | hge
  · rw [max_eq_left hle]; exact abs_nonneg _
  · rw [max_eq_right hge]; exact le_abs_self _

private lemma strictAnti_max_zero_sub_integral {μ : Measure Θ} {κ : ℝ} {u pDf : Θ → ℝ}
    (hκ : 0 ≤ κ) (hu : Integrable u μ) (hpDf_int : Integrable pDf μ) (hpDf_nn : ∀ t, 0 ≤ pDf t) :
    StrictAnti (fun z : ℝ ↦ (∫ t, max 0 (u t - κ * pDf t * z) ∂μ) - z) := by
  intro z₁ z₂ hz
  have hint : ∀ z : ℝ, Integrable (fun t ↦ max 0 (u t - κ * pDf t * z)) μ := fun z ↦
    integrable_max_zero_sub hu ((hpDf_int.const_mul κ).mul_const z)
  have hle : ∫ t, max 0 (u t - κ * pDf t * z₂) ∂μ ≤
      ∫ t, max 0 (u t - κ * pDf t * z₁) ∂μ := by
    refine integral_mono (hint z₂) (hint z₁) fun t ↦ max_le_max le_rfl (sub_le_sub_left ?_ _)
    exact mul_le_mul_of_nonneg_left hz.le (mul_nonneg hκ (hpDf_nn t))
  linarith

/-- Existence and uniqueness of a canonical threshold fixed point: using `intermediate_value_Icc`
on `z ↦ ∫ t, max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z) ∂μ - z`, there exists a unique
`zStar > 0` yielding an exact fixed point `qStar = rejThresholdCandidate α p pDf pPi₀ zStar`. -/
theorem exists_rejFixedPoint_of_pos {μ : Measure Θ} {α : ℝ} {p pDf pPi₀ : Θ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp_int : Integrable p μ) (hpDf_int : Integrable pDf μ)
    (hp_pos : ∀ θ, 0 < p θ) (hpDf_nn : ∀ θ, 0 ≤ pDf θ)
    (hpPi_m : AEStronglyMeasurable pPi₀ μ) (hpPi_range : ∀ θ, pPi₀ θ ∈ Set.Icc (0 : ℝ) 1)
    (hc_pos : 0 < ∫ t, pPi₀ t * p t ∂μ) :
    ∃! zStar : ℝ, 0 < zStar ∧
      ∫ t, rejThresholdCandidate α p pDf pPi₀ zStar t * p t ∂μ = zStar ∧
      (∀ θ, rejThresholdCandidate α p pDf pPi₀ zStar θ ∈ Set.Icc 0 (pPi₀ θ)) ∧
      (∀ θ, rejCondStep μ α p pDf pPi₀ (rejThresholdCandidate α p pDf pPi₀ zStar) θ =
        rejThresholdCandidate α p pDf pPi₀ zStar θ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hκ : 0 < α / (1 - α) := div_pos hα0 h1α
  let c : ℝ := ∫ t, pPi₀ t * p t ∂μ
  let F : ℝ → ℝ := fun z ↦ ∫ t, max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z) ∂μ
  let g : ℝ → ℝ := fun z ↦ F z - z
  have hpPi_p_int : Integrable (fun t ↦ pPi₀ t * p t) μ := by
    have hbd : ∀ᵐ t ∂μ, ‖pPi₀ t‖ ≤ (1 : ℝ) := ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpPi_range t).1]
      exact (hpPi_range t).2
    exact hp_int.bdd_mul hpPi_m hbd
  have hF_int : ∀ z : ℝ,
      Integrable (fun t ↦ max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z)) μ := fun z ↦
    integrable_max_zero_sub hpPi_p_int ((hpDf_int.const_mul (α / (1 - α))).mul_const z)
  have hF_lip : ∀ z₁ z₂ : ℝ, |F z₁ - F z₂| ≤ ((α / (1 - α)) * ∫ t, pDf t ∂μ) * |z₁ - z₂| := by
    intro z₁ z₂
    dsimp only [F]
    rw [← integral_sub (hF_int z₁) (hF_int z₂)]
    have hnorm : ‖∫ t, (max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₁) -
        max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₂)) ∂μ‖ ≤
        ∫ t, ‖max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₁) -
          max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₂)‖ ∂μ :=
      norm_integral_le_integral_norm _
    have hpt : ∫ t, ‖max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₁) -
        max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₂)‖ ∂μ ≤
        ∫ t, ((α / (1 - α)) * pDf t * |z₁ - z₂|) ∂μ := by
      refine integral_mono ((hF_int z₁).sub (hF_int z₂)).norm
        ((hpDf_int.const_mul (α / (1 - α))).mul_const |z₁ - z₂|) fun t ↦ ?_
      rw [Real.norm_eq_abs]
      refine (abs_max_zero_sub_max_zero_le _ _).trans_eq ?_
      have hsub : (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₁) -
          (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₂) =
          ((α / (1 - α)) * pDf t) * (z₂ - z₁) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg hκ.le (hpDf_nn t)), abs_sub_comm]
    have hconst : ∫ t, ((α / (1 - α)) * pDf t * |z₁ - z₂|) ∂μ =
        ((α / (1 - α)) * ∫ t, pDf t ∂μ) * |z₁ - z₂| := by
      rw [integral_mul_const, integral_const_mul]
    rw [← Real.norm_eq_abs]
    exact hnorm.trans (hpt.trans_eq hconst)
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    let L : ℝ := (α / (1 - α)) * ∫ t, pDf t ∂μ + 1
    have hL_pos : 0 < L := by
      have hnn : 0 ≤ ∫ t, pDf t ∂μ := integral_nonneg hpDf_nn
      positivity
    refine ⟨ε / L, div_pos hε hL_pos, fun z hz ↦ ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have hle := hF_lip z z₀
    have hL1 : (α / (1 - α)) * ∫ t, pDf t ∂μ < L := lt_add_one _
    calc |F z - F z₀| ≤ ((α / (1 - α)) * ∫ t, pDf t ∂μ) * |z - z₀| := hle
      _ ≤ L * |z - z₀| := mul_le_mul_of_nonneg_right hL1.le (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hz hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  have hg_cont : Continuous g := hF_cont.sub continuous_id
  have hg_anti : StrictAnti g :=
    strictAnti_max_zero_sub_integral hκ.le hpPi_p_int hpDf_int hpDf_nn
  have hg0 : g 0 = c := by
    have hF0 : F 0 = c := by
      dsimp only [F, c]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [max_eq_right (mul_nonneg (hpPi_range t).1 (hp_pos t).le)]
    simp [g, hF0]
  have hgc : g c ≤ 0 := by
    have hFc : F c ≤ c := by
      refine integral_mono (hF_int c) hpPi_p_int fun t ↦ max_le ?_ ?_
      · exact mul_nonneg (hpPi_range t).1 (hp_pos t).le
      · exact sub_le_self _ (mul_nonneg (mul_nonneg hκ.le (hpDf_nn t)) hc_pos.le)
    dsimp only [g]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-g 0) (-g c) := ⟨by linarith [hg0, hc_pos], by linarith [hgc]⟩
  obtain ⟨zStar, -, hz_eq_neg⟩ :=
    intermediate_value_Icc hc_pos.le (hg_cont.neg.continuousOn) h0_mem
  have hz_root : g zStar = 0 := by
    change -(g zStar) = 0 at hz_eq_neg
    linarith
  have hz_F : F zStar = zStar := by dsimp only [g] at hz_root; linarith
  have hz_pos : 0 < zStar := by
    by_contra hle
    have h0le : g zStar ≥ g 0 := hg_anti.antitone (not_lt.mp hle)
    linarith [hg0, hc_pos, hz_root]
  have hz_int_eq : ∫ t, rejThresholdCandidate α p pDf pPi₀ zStar t * p t ∂μ = zStar := by
    calc ∫ t, rejThresholdCandidate α p pDf pPi₀ zStar t * p t ∂μ
        = F zStar := integral_congr_ae (ae_of_all _ fun t ↦ rejThresholdCandidate_mul_eq (hp_pos t))
      _ = zStar := hz_F
  refine ⟨zStar, ⟨hz_pos, hz_int_eq, fun θ ↦ ⟨rejThresholdCandidate_nonneg _ _ _ _ _ θ,
    rejThresholdCandidate_le hα0.le hα1 (hp_pos θ).le (hpDf_nn θ) hz_pos.le
      (hpPi_range θ).1⟩,
    rejThresholdCandidate_isFixedPt_of_integral_eq hα0 hα1 hz_pos hz_int_eq hp_pos hpDf_nn⟩, ?_⟩
  rintro z ⟨-, hz_int, -, -⟩
  have hFz : g z = 0 := by
    have h1 : F z = ∫ t, rejThresholdCandidate α p pDf pPi₀ z t * p t ∂μ :=
      integral_congr_ae (ae_of_all _ fun t ↦ (rejThresholdCandidate_mul_eq (hp_pos t)).symm)
    dsimp only [g]; linarith [hz_int]
  exact hg_anti.injective (hFz.trans hz_root.symm)

/-- Non-clipping exactness: if the linear fixed-point branch is nonnegative `μ`-a.e. at
`z₀ = (1 - α) * ∫ pPi₀ * p` and `∫ pDf = 1`, then `z₀` is the exact canonical fixed-point
integral and `qStar θ = pPi₀ θ - α * (pDf θ * (∫ pPi₀ * p) / p θ)`. -/
theorem rejThresholdFixedPoint_eq_of_ae_nonclip {μ : Measure Θ} {α zStar : ℝ}
    {p pDf pPi₀ : Θ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp_int : Integrable p μ) (hpDf_int : Integrable pDf μ)
    (hp_pos : ∀ θ, 0 < p θ) (hpDf_nn : ∀ θ, 0 ≤ pDf θ)
    (hpPi_m : AEStronglyMeasurable pPi₀ μ) (hpPi_range : ∀ θ, pPi₀ θ ∈ Set.Icc (0 : ℝ) 1)
    (hpDf_norm : ∫ t, pDf t ∂μ = 1)
    (hzStar : ∫ t, rejThresholdCandidate α p pDf pPi₀ zStar t * p t ∂μ = zStar)
    (hnc : ∀ᵐ θ ∂μ,
      (α / (1 - α)) * (pDf θ * ((1 - α) * ∫ t, pPi₀ t * p t ∂μ) / p θ) ≤ pPi₀ θ) :
    zStar = (1 - α) * ∫ t, pPi₀ t * p t ∂μ ∧
      ∀ᵐ θ ∂μ, rejThresholdCandidate α p pDf pPi₀ zStar θ =
        pPi₀ θ - α * (pDf θ * (∫ t, pPi₀ t * p t ∂μ) / p θ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hκ : 0 < α / (1 - α) := div_pos hα0 h1α
  let c : ℝ := ∫ t, pPi₀ t * p t ∂μ
  let z₀ : ℝ := (1 - α) * c
  have hpPi_p_int : Integrable (fun t ↦ pPi₀ t * p t) μ := by
    have hbd : ∀ᵐ t ∂μ, ‖pPi₀ t‖ ≤ (1 : ℝ) := ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpPi_range t).1]
      exact (hpPi_range t).2
    exact hp_int.bdd_mul hpPi_m hbd
  let F : ℝ → ℝ := fun z ↦ ∫ t, max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z) ∂μ
  have hF_eq : ∀ z : ℝ, F z = ∫ t, rejThresholdCandidate α p pDf pPi₀ z t * p t ∂μ := fun z ↦
    integral_congr_ae (ae_of_all _ fun t ↦ (rejThresholdCandidate_mul_eq (hp_pos t)).symm)
  have hF_z₀ : F z₀ = z₀ := by
    have hae : (fun t ↦ max 0 (pPi₀ t * p t - (α / (1 - α)) * pDf t * z₀)) =ᵐ[μ]
        fun t ↦ pPi₀ t * p t - (α / (1 - α)) * pDf t * z₀ := by
      filter_upwards [hnc] with t ht
      have hmul : (α / (1 - α)) * pDf t * z₀ ≤ pPi₀ t * p t := by
        have h1 := mul_le_mul_of_nonneg_right ht (hp_pos t).le
        have hlhs : (α / (1 - α)) * (pDf t * z₀ / p t) * p t = (α / (1 - α)) * pDf t * z₀ := by
          field_simp [(hp_pos t).ne']
        rwa [← hlhs]
      exact max_eq_right (sub_nonneg.mpr hmul)
    dsimp only [F]
    rw [integral_congr_ae hae,
      integral_sub hpPi_p_int ((hpDf_int.const_mul (α / (1 - α))).mul_const z₀),
      integral_mul_const, integral_const_mul, hpDf_norm]
    dsimp only [z₀, c]
    field_simp [h1α.ne']
  have hF_anti : StrictAnti (fun z ↦ F z - z) :=
    strictAnti_max_zero_sub_integral hκ.le hpPi_p_int hpDf_int hpDf_nn
  have hz_eq : zStar = z₀ := by
    apply hF_anti.injective
    have h1 : F zStar - zStar = 0 := by rw [hF_eq zStar, hzStar, sub_self]
    have h2 : F z₀ - z₀ = 0 := by rw [hF_z₀, sub_self]
    exact h1.trans h2.symm
  refine ⟨hz_eq, ?_⟩
  filter_upwards [hnc] with θ hθ
  rw [hz_eq, rejThresholdCandidate_apply]
  have hsimp : (α / (1 - α)) * (pDf θ * ((1 - α) * c) / p θ) = α * (pDf θ * c / p θ) := by
    field_simp [h1α.ne', (hp_pos θ).ne']
  rw [max_eq_right (sub_nonneg.mpr hθ), hsimp]

/-- Lower bound `1 - α ≤ z` for every non-absorbing threshold fixed point under the worst-case
policy `pPi₀ ≡ 1`. -/
theorem rejThresholdFixedPoint_worst_policy_z_ge {μ : Measure Θ} {α z : ℝ} {p pDf : Θ → ℝ}
    (hα1 : α < 1) (hp_int : Integrable p μ) (hpDf_int : Integrable pDf μ)
    (hp_pos : ∀ θ, 0 < p θ) (hp_norm : ∫ t, p t ∂μ = 1) (hpDf_norm : ∫ t, pDf t ∂μ = 1)
    (hz_eq : ∫ t, rejThresholdCandidate α p pDf (fun _ ↦ 1) z t * p t ∂μ = z) :
    1 - α ≤ z := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hq_int : Integrable (fun t ↦ rejThresholdCandidate α p pDf (fun _ ↦ 1) z t * p t) μ := by
    have hmul : (fun t ↦ rejThresholdCandidate α p pDf (fun _ ↦ 1) z t * p t) =
        fun t ↦ max 0 (p t - (α / (1 - α)) * pDf t * z) := by
      ext t
      have heq := rejThresholdCandidate_mul_eq (α := α) (p := p) (pDf := pDf)
        (pPi₀ := fun _ ↦ (1 : ℝ)) (z := z) (hp_pos t)
      simpa only [one_mul] using heq
    rw [hmul]
    exact integrable_max_zero_sub hp_int ((hpDf_int.const_mul (α / (1 - α))).mul_const z)
  have hlin_int : Integrable (fun t ↦ p t - (α / (1 - α)) * pDf t * z) μ :=
    hp_int.sub ((hpDf_int.const_mul (α / (1 - α))).mul_const z)
  have hmono : ∫ t, (p t - (α / (1 - α)) * pDf t * z) ∂μ ≤
      ∫ t, rejThresholdCandidate α p pDf (fun _ ↦ 1) z t * p t ∂μ := by
    refine integral_mono hlin_int hq_int fun t ↦ ?_
    have heq := rejThresholdCandidate_mul_eq (α := α) (p := p) (pDf := pDf)
      (pPi₀ := fun _ ↦ (1 : ℝ)) (z := z) (hp_pos t)
    simp only [one_mul] at heq
    rw [heq]
    exact le_max_right _ _
  rw [integral_sub hp_int ((hpDf_int.const_mul (α / (1 - α))).mul_const z),
    integral_mul_const, integral_const_mul, hp_norm, hpDf_norm, mul_one, hz_eq] at hmono
  have hmul : 1 ≤ (1 + α / (1 - α)) * z := by linarith
  have hsum : 1 + α / (1 - α) = (1 - α)⁻¹ := by field_simp [h1α.ne']; ring
  rw [hsum] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left hmul h1α.le
  rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ h1α.ne', one_mul] at hmul2

/-- Repaired worst-case policy error bound: under the global worst-case policy `pPi₀ ≡ 1` with
`∫ p = 1` and `∫ pDf = 1`, every threshold fixed point `q = rejThresholdCandidate α p pDf 1 z`
satisfying `z = ∫ q * p` satisfies `q θ ≤ ε` whenever `0 < pDf θ` and
`(1 - ε) * (p θ / pDf θ) ≤ α`. -/
theorem repaired_worst_policy_bound {μ : Measure Θ} {α ε z : ℝ} {p pDf : Θ → ℝ} {θ : Θ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 ≤ ε)
    (hp_int : Integrable p μ) (hpDf_int : Integrable pDf μ)
    (hp_pos : ∀ t, 0 < p t) (hp_norm : ∫ t, p t ∂μ = 1) (hpDf_norm : ∫ t, pDf t ∂μ = 1)
    (hz_eq : ∫ t, rejThresholdCandidate α p pDf (fun _ ↦ 1) z t * p t ∂μ = z)
    (hpDf_θ : 0 < pDf θ) (hbound : (1 - ε) * (p θ / pDf θ) ≤ α) :
    rejThresholdCandidate α p pDf (fun _ ↦ 1) z θ ≤ ε := by
  have hz_ge : 1 - α ≤ z :=
    rejThresholdFixedPoint_worst_policy_z_ge hα1 hp_int hpDf_int hp_pos hp_norm hpDf_norm hz_eq
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hp_θ : 0 < p θ := hp_pos θ
  have h1 : α * (pDf θ / p θ) ≤ (α / (1 - α)) * (pDf θ * z / p θ) := by
    have hcoeff : 0 ≤ (α / (1 - α)) * (pDf θ / p θ) := by positivity
    calc α * (pDf θ / p θ)
        = (α / (1 - α)) * (pDf θ / p θ) * (1 - α) := by field_simp [h1α.ne']
      _ ≤ (α / (1 - α)) * (pDf θ / p θ) * z := mul_le_mul_of_nonneg_left hz_ge hcoeff
      _ = (α / (1 - α)) * (pDf θ * z / p θ) := by ring
  have h2 : 1 - ε ≤ α * (pDf θ / p θ) := by
    have hmul := mul_le_mul_of_nonneg_right hbound (div_nonneg hpDf_θ.le hp_θ.le)
    have hlhs : (1 - ε) * (p θ / pDf θ) * (pDf θ / p θ) = 1 - ε := by
      field_simp [hpDf_θ.ne', hp_θ.ne']
    rwa [hlhs] at hmul
  rw [rejThresholdCandidate_apply]
  exact max_le hε0 (by linarith)

/-! ### Section 4: Joint Intended-Domain Witness -/

/-- Joint intended-domain witness on `Fin 2` with uniform probability measure `(1 / 2) • count`
verifying variational KL optimality + uniqueness, false-negative threshold positivity, zero false
positives, canonical rejection-sampling fixed-point existence (with `0`-clipping), and the repaired
worst-case policy bound with `pDf` supported strictly on `ΘStar = {0}`. -/
theorem witness_joint_theorems :
    let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
    let ΘStar : Set (Fin 2) := {0}
    let p : Fin 2 → ℝ := ![9 / 5, 1 / 5]
    let pDf : Fin 2 → ℝ := ![2, 0]
    let ρ : Fin 2 → ℝ := p
    let pPi : Fin 2 → ℝ := ![1 / 2, 0]
    let pPi₀ : Fin 2 → ℝ := ![1 / 10, 1]
    let pPiWorst : Fin 2 → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let β : ℝ := 2 / 3
    IsProbabilityMeasure μ ∧ (∀ θ, 0 < p θ) ∧ (∀ θ, 0 ≤ pDf θ) ∧ (∀ θ ∉ ΘStar, pDf θ = 0) ∧
    ∫ θ, p θ ∂μ = 1 ∧ ∫ θ, pDf θ ∂μ = 1 ∧
    klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α)
      (classifierJointMeasure μ pDf ρ (pMixCond ΘStar pDf ρ pPi α) α) = 0 ∧
    (∀ q : Fin 2 → ℝ, (∀ θ, q θ ∈ Set.Icc 0 1) →
      (klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α) (classifierJointMeasure μ pDf ρ q α) = 0 ↔
        ∀ θ, q θ = pMixCond ΘStar pDf ρ pPi α θ)) ∧
    0 < β - (1 - β) * (zetaRatio ρ pDf α 0)⁻¹ ∧
    β - (1 - β) * (zetaRatio ρ pDf α 0)⁻¹ ≤ pPi 0 ∧
    feasClassifier (pMixCond ΘStar pDf ρ pPi α) β 0 = true ∧
    pMixCond ΘStar pDf ρ pPi α 1 = 0 ∧
    feasClassifier (pMixCond ΘStar pDf ρ pPi α) β 1 = false ∧
    (∃! z : ℝ, 0 < z ∧
      ∫ t, rejThresholdCandidate α p pDf pPi₀ z t * p t ∂μ = z ∧
      (∀ θ, rejCondStep μ α p pDf pPi₀ (rejThresholdCandidate α p pDf pPi₀ z) θ =
        rejThresholdCandidate α p pDf pPi₀ z θ)) ∧
    (∫ t, rejThresholdCandidate α p pDf pPi₀ (1 / 10) t * p t ∂μ = 1 / 10 ∧
      rejThresholdCandidate α p pDf pPi₀ (1 / 10) = ![0, 1]) ∧
    (∃! z : ℝ, 0 < z ∧
      ∫ t, rejThresholdCandidate α p pDf pPiWorst z t * p t ∂μ = z ∧
      (∀ θ, rejCondStep μ α p pDf pPiWorst (rejThresholdCandidate α p pDf pPiWorst z) θ =
        rejThresholdCandidate α p pDf pPiWorst z θ)) ∧
    (∫ t, rejThresholdCandidate α p pDf pPiWorst (1 / 2) t * p t ∂μ = 1 / 2 ∧
      1 - α ≤ (1 / 2 : ℝ) ∧ rejThresholdCandidate α p pDf pPiWorst (1 / 2) = ![4 / 9, 1] ∧
      (1 - 1 / 2) * (p 0 / pDf 0) ≤ α ∧
      rejThresholdCandidate α p pDf pPiWorst (1 / 2) 0 ≤ 1 / 2) := by
  intro μ ΘStar p pDf ρ pPi pPi₀ pPiWorst α β
  have hprob : IsProbabilityMeasure μ := uniform_fin2_isProbability
  have hp_pos : ∀ θ, 0 < p θ := fun i ↦ by fin_cases i <;> norm_num [p]
  have hpDf_nn : ∀ θ, 0 ≤ pDf θ := fun i ↦ by fin_cases i <;> norm_num [pDf]
  have hpDf_supp : ∀ θ ∉ ΘStar, pDf θ = 0 := fun i hi ↦ by
    fin_cases i
    · exact absurd (Set.mem_singleton 0) hi
    · norm_num [pDf]
  have hp_norm : ∫ θ, p θ ∂μ = 1 := by rw [uniform_fin2_integral_eq]; norm_num [p]
  have hpDf_norm : ∫ θ, pDf θ ∂μ = 1 := by rw [uniform_fin2_integral_eq]; norm_num [pDf]
  have hΘ_m : MeasurableSet ΘStar := .of_discrete
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hρ_nn : ∀ θ, 0 ≤ ρ θ := fun θ ↦ (hp_pos θ).le
  have hpPi_range : ∀ θ, pPi θ ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [pPi]
  have hpDf_int : Integrable pDf μ := Integrable.of_finite
  have hρ_int : Integrable ρ μ := Integrable.of_finite
  have hp_int : Integrable p μ := Integrable.of_finite
  have hpPi_m : AEMeasurable pPi μ := Measurable.of_discrete.aemeasurable
  have hkl0 : klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α)
      (classifierJointMeasure μ pDf ρ (pMixCond ΘStar pDf ρ pPi α) α) = 0 :=
    klDiv_mixJoint_classifierJoint_pMixCond hΘ_m hα_Icc hpDf_nn hρ_nn hpPi_range hpDf_int hρ_int
      hpPi_m
  have hkl_uniq : ∀ q : Fin 2 → ℝ, (∀ θ, q θ ∈ Set.Icc 0 1) →
      (klDiv (mixJointMeasure μ ΘStar pDf ρ pPi α) (classifierJointMeasure μ pDf ρ q α) = 0 ↔
        ∀ θ, q θ = pMixCond ΘStar pDf ρ pPi α θ) := by
    intro q hq_range
    rw [klDiv_mixJoint_classifierJoint_eq_zero_iff hΘ_m hα_Icc hpDf_nn hρ_nn hpPi_range
      hpDf_int hρ_int hpPi_m Measurable.of_discrete.aemeasurable hq_range]
    constructor
    · intro hae i
      have hnot : ¬ (μ {i} = 0) := by
        rw [smul_apply, Measure.count_singleton]; norm_num
      have hi_mem : i ∈ {x : Fin 2 | 0 < pMixMarginal pDf ρ α x →
          q x = pMixCond ΘStar pDf ρ pPi α x} := by
        by_contra hnm
        exact hnot (measure_mono_null (Set.singleton_subset_iff.mpr hnm) (ae_iff.mp hae))
      exact hi_mem (pMixMarginal_pos_of_pos_right ⟨by norm_num [α], by norm_num [α]⟩
        (hpDf_nn i) (hp_pos i))
    · intro hall; exact ae_of_all _ fun θ _ ↦ hall θ
  have hthm := thm_ci_clsfy_probs (ΘStar := ΘStar) (pDf := pDf) (ρ := ρ) (pPi := pPi)
    (α := α) (β := β) (by norm_num [α]) (by norm_num [α]) (by norm_num [β])
  have h0_mem : (0 : Fin 2) ∈ ΘStar := Set.mem_singleton 0
  have hpDf0 : 0 < pDf 0 := by norm_num [pDf]
  have h0_thm := hthm.1 0 h0_mem (hp_pos 0) hpDf0
  have h0_zeta_pos : 0 < β - (1 - β) * (zetaRatio ρ pDf α 0)⁻¹ := by
    norm_num [β, zetaRatio_apply, ρ, p, pDf, α]
  have h0_zeta : β - (1 - β) * (zetaRatio ρ pDf α 0)⁻¹ ≤ pPi 0 := by
    norm_num [β, zetaRatio_apply, ρ, p, pDf, α, pPi]
  have h0_feas : feasClassifier (pMixCond ΘStar pDf ρ pPi α) β 0 = true := h0_thm.2.mpr h0_zeta
  have h1_notMem : (1 : Fin 2) ∉ ΘStar := by simp [ΘStar]
  obtain ⟨h1_cond, h1_feas⟩ := hthm.2 1 h1_notMem (by norm_num [pPi])
  have hpPi₀_range : ∀ θ, pPi₀ θ ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [pPi₀]
  have hc_pos : 0 < ∫ t, pPi₀ t * p t ∂μ := by
    rw [uniform_fin2_integral_eq]; norm_num [pPi₀, p]
  obtain ⟨z₁, hz₁_spec, hz₁_uniq⟩ := exists_rejFixedPoint_of_pos (μ := μ) (α := α)
    (p := p) (pDf := pDf) (pPi₀ := pPi₀) (by norm_num [α]) (by norm_num [α]) hp_int hpDf_int
    hp_pos hpDf_nn Measurable.of_discrete.aestronglyMeasurable hpPi₀_range hc_pos
  have hex₁ : ∃! z : ℝ, 0 < z ∧
      ∫ t, rejThresholdCandidate α p pDf pPi₀ z t * p t ∂μ = z ∧
      (∀ θ, rejCondStep μ α p pDf pPi₀ (rejThresholdCandidate α p pDf pPi₀ z) θ =
        rejThresholdCandidate α p pDf pPi₀ z θ) :=
    ⟨z₁, ⟨hz₁_spec.1, hz₁_spec.2.1, hz₁_spec.2.2.2⟩, fun z hz ↦ hz₁_uniq z ⟨hz.1, hz.2.1,
      fun θ ↦ ⟨rejThresholdCandidate_nonneg _ _ _ _ _ θ,
        rejThresholdCandidate_le (by norm_num [α]) (by norm_num [α]) (hp_pos θ).le (hpDf_nn θ)
          hz.1.le (hpPi₀_range θ).1⟩, hz.2.2⟩⟩
  have hq₁_vec : rejThresholdCandidate α p pDf pPi₀ (1 / 10) = ![0, 1] := by
    ext i; fin_cases i <;> simp only [rejThresholdCandidate_apply] <;>
      norm_num [α, pDf, pPi₀, p]
  have hz₁_int : ∫ t, rejThresholdCandidate α p pDf pPi₀ (1 / 10) t * p t ∂μ = 1 / 10 := by
    rw [hq₁_vec, uniform_fin2_integral_eq]; norm_num [p]
  have hpPiW_range : ∀ θ, pPiWorst θ ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hcW_pos : 0 < ∫ t, pPiWorst t * p t ∂μ := by
    rw [uniform_fin2_integral_eq]; norm_num [pPiWorst, p]
  obtain ⟨z₂, hz₂_spec, hz₂_uniq⟩ := exists_rejFixedPoint_of_pos (μ := μ) (α := α)
    (p := p) (pDf := pDf) (pPi₀ := pPiWorst) (by norm_num [α]) (by norm_num [α]) hp_int hpDf_int
    hp_pos hpDf_nn Measurable.of_discrete.aestronglyMeasurable hpPiW_range hcW_pos
  have hex₂ : ∃! z : ℝ, 0 < z ∧
      ∫ t, rejThresholdCandidate α p pDf pPiWorst z t * p t ∂μ = z ∧
      (∀ θ, rejCondStep μ α p pDf pPiWorst (rejThresholdCandidate α p pDf pPiWorst z) θ =
        rejThresholdCandidate α p pDf pPiWorst z θ) :=
    ⟨z₂, ⟨hz₂_spec.1, hz₂_spec.2.1, hz₂_spec.2.2.2⟩, fun z hz ↦ hz₂_uniq z ⟨hz.1, hz.2.1,
      fun θ ↦ ⟨rejThresholdCandidate_nonneg _ _ _ _ _ θ,
        rejThresholdCandidate_le (by norm_num [α]) (by norm_num [α]) (hp_pos θ).le (hpDf_nn θ)
          hz.1.le (hpPiW_range θ).1⟩, hz.2.2⟩⟩
  have hqW_vec : rejThresholdCandidate α p pDf pPiWorst (1 / 2) = ![4 / 9, 1] := by
    ext i; fin_cases i <;> simp only [rejThresholdCandidate_apply] <;>
      norm_num [α, pDf, pPiWorst, p]
  have hzW_int : ∫ t, rejThresholdCandidate α p pDf pPiWorst (1 / 2) t * p t ∂μ = 1 / 2 := by
    rw [hqW_vec, uniform_fin2_integral_eq]; norm_num [p]
  have hzW_ge : 1 - α ≤ (1 / 2 : ℝ) :=
    rejThresholdFixedPoint_worst_policy_z_ge (by norm_num [α]) hp_int hpDf_int
      hp_pos hp_norm hpDf_norm hzW_int
  have hbound0 : (1 - 1 / 2) * (p 0 / pDf 0) ≤ α := by norm_num [p, pDf, α]
  have hqW_bound : rejThresholdCandidate α p pDf pPiWorst (1 / 2) 0 ≤ 1 / 2 :=
    repaired_worst_policy_bound (by norm_num [α]) (by norm_num [α]) (by norm_num) hp_int hpDf_int
      hp_pos hp_norm hpDf_norm hzW_int hpDf0 hbound0
  exact ⟨hprob, hp_pos, hpDf_nn, hpDf_supp, hp_norm, hpDf_norm, hkl0, hkl_uniq, h0_zeta_pos,
    h0_zeta, h0_feas, h1_cond, h1_feas, hex₁, ⟨hz₁_int, hq₁_vec⟩, hex₂,
    ⟨hzW_int, hzW_ge, hqW_vec, hbound0, hqW_bound⟩⟩

end RejectionSampling

end Papers.arxiv_2602_15817
