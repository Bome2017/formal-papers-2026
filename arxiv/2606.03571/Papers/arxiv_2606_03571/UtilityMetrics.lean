module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Chart Utility Metrics: Range Query Error and Quality Loss

Formalization of the range query error and quality loss utility metrics from Sections V.B and V.C
of Passah, de Lamare, and Chorti (`arXiv:2606.03571v1`), proved under standard Lean axioms:

1. **Range Query Error**: empirical range query error `rangeQueryError` and distributional range
   query error `probRangeQueryError`, with unit-interval bounds (`rangeQueryError_mem_Icc`,
   `probRangeQueryError_mem_Icc`), radius antitonicity (`rangeQueryError_antitone`,
   `probRangeQueryError_antitone`), zero-error characterization (`rangeQueryError_eq_zero_iff`),
   pointwise distortion monotonicity (`rangeQueryError_le_of_pointwise_norm_le`), and Markov
   tail upper bounds (`probRangeQueryError_le_div_of_integrable`,
   `probRangeQueryError_le_sq_div_of_integrable`).
2. **Quality Loss**: discrete quality loss `discreteQualityLoss` and continuous expected quality
   loss `expectedQualityLoss`, with nonnegativity (`discreteQualityLoss_nonneg`,
   `expectedQualityLoss_nonneg`), uniform distortion upper bounds (`discreteQualityLoss_le`,
   `expectedQualityLoss_le_of_pointwise`), and constant-distortion evaluation
   (`expectedQualityLoss_const_distortion`).

## Main declarations

- `Papers.arxiv_2606_03571.rangeQueryError`, `Papers.arxiv_2606_03571.rangeQueryError_mem_Icc`,
  `Papers.arxiv_2606_03571.rangeQueryError_antitone`,
  `Papers.arxiv_2606_03571.rangeQueryError_eq_zero_iff`,
  `Papers.arxiv_2606_03571.rangeQueryError_le_of_pointwise_norm_le`
- `Papers.arxiv_2606_03571.probRangeQueryError`,
  `Papers.arxiv_2606_03571.probRangeQueryError_mem_Icc`,
  `Papers.arxiv_2606_03571.probRangeQueryError_antitone`,
  `Papers.arxiv_2606_03571.probRangeQueryError_le_div_of_integrable`,
  `Papers.arxiv_2606_03571.probRangeQueryError_le_sq_div_of_integrable`
- `Papers.arxiv_2606_03571.discreteQualityLoss`,
  `Papers.arxiv_2606_03571.discreteQualityLoss_nonneg`,
  `Papers.arxiv_2606_03571.discreteQualityLoss_le`
- `Papers.arxiv_2606_03571.expectedQualityLoss`,
  `Papers.arxiv_2606_03571.expectedQualityLoss_nonneg`,
  `Papers.arxiv_2606_03571.expectedQualityLoss_const_distortion`,
  `Papers.arxiv_2606_03571.expectedQualityLoss_le_of_pointwise`

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):

- Section V.B, Eq. (32): `rangeQueryError`, `probRangeQueryError`,
  `probRangeQueryError_le_div_of_integrable`, and `probRangeQueryError_le_sq_div_of_integrable`.
- Section V.C, Eq. (33): `discreteQualityLoss` and `expectedQualityLoss`.

## Formalization Notes

None. Standard tacit domain hypotheses ($0 < U$ for empirical averages, $0 < r$ for Markov tail
bounds, and nonnegativity of the prior and transition probability distributions) are stated
explicitly in the theorem signatures.
-/

public section

namespace Papers.arxiv_2606_03571

open MeasureTheory

/-! ### Range Query Error -/

/-- Empirical range query error (RQE) at query radius $r$ for original chart points `z` and
perturbed points `zPert` in $\mathbb{R}^2$. -/
noncomputable def rangeQueryError (U : ℕ) (z zPert : Fin U → EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : ℝ :=
  1 - (1 / (U : ℝ)) * ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0

theorem rangeQueryError_def (U : ℕ) (z zPert : Fin U → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    rangeQueryError U z zPert r =
      1 - (1 / (U : ℝ)) * ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem rangeQueryError_apply (U : ℕ) (z zPert : Fin U → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    rangeQueryError U z zPert r =
      1 - (1 / (U : ℝ)) * ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0 := by
  rfl

/-- Empirical range query error lies in $[0, 1]$ for any positive sample count $U$. -/
theorem rangeQueryError_mem_Icc {U : ℕ} (hU : 0 < U)
    (z zPert : Fin U → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    0 ≤ rangeQueryError U z zPert r ∧ rangeQueryError U z zPert r ≤ 1 := by
  rw [rangeQueryError_def]
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hsum_nonneg :
      0 ≤ ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs <;> norm_num
  have hsum_le :
      (∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) ≤ (U : ℝ) := by
    calc (∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin U, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> norm_num
      _ = (U : ℝ) := by simp
  constructor
  · have hdiv_le :
        (1 / (U : ℝ)) * ∑ i : Fin U, (if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) ≤ 1 := by
      calc (1 / (U : ℝ)) * ∑ i : Fin U, (if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0)
          ≤ (1 / (U : ℝ)) * (U : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hU_pos)
    linarith
  · have hdiv_nonneg :
        0 ≤ (1 / (U : ℝ)) * ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0 :=
      mul_nonneg (by positivity) hsum_nonneg
    linarith

/-- Empirical range query error is antitone in the query radius $r$. -/
theorem rangeQueryError_antitone {U : ℕ}
    (z zPert : Fin U → EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    rangeQueryError U z zPert r₂ ≤ rangeQueryError U z zPert r₁ := by
  rw [rangeQueryError_def, rangeQueryError_def]
  have hsum_le :
      (∑ i : Fin U, if ‖zPert i - z i‖ ≤ r₁ then (1 : ℝ) else 0) ≤
        ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r₂ then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (le_trans h1 hr) h2
    · norm_num
    · exact le_rfl
  have hmul :
      (1 / (U : ℝ)) * ∑ i : Fin U, (if ‖zPert i - z i‖ ≤ r₁ then (1 : ℝ) else 0) ≤
        (1 / (U : ℝ)) * ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r₂ then (1 : ℝ) else 0 :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  linarith

/-- Empirical range query error vanishes if and only if every perturbed point lies within radius
$r$ of its original position. -/
theorem rangeQueryError_eq_zero_iff {U : ℕ} (hU : 0 < U)
    (z zPert : Fin U → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    rangeQueryError U z zPert r = 0 ↔ ∀ i : Fin U, ‖zPert i - z i‖ ≤ r := by
  rw [rangeQueryError_def]
  have hU_ne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hU)
  have hsub :
      (1 - (1 / (U : ℝ)) * ∑ i : Fin U, (if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) = 0) ↔
        (∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) = (U : ℝ) := by
    constructor
    · intro h
      have hmul : (1 / (U : ℝ)) * ∑ i : Fin U, (if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) = 1 :=
        by linarith
      calc (∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0)
          = (U : ℝ) * ((1 / (U : ℝ)) *
              ∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) := by
            rw [← mul_assoc, mul_one_div_cancel hU_ne, one_mul]
        _ = (U : ℝ) := by rw [hmul, mul_one]
    · intro h
      rw [h, one_div_mul_cancel hU_ne, sub_self]
  rw [hsub]
  have hsum_eq :
      ((∑ i : Fin U, if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) = (U : ℝ)) ↔
        ∀ i ∈ (Finset.univ : Finset (Fin U)),
          (if ‖zPert i - z i‖ ≤ r then (1 : ℝ) else 0) = (1 : ℝ) := by
    have hU_sum : (U : ℝ) = ∑ _i : Fin U, (1 : ℝ) := by simp
    rw [hU_sum]
    refine Finset.sum_eq_sum_iff_of_le fun i _ ↦ ?_
    split_ifs <;> norm_num
  rw [hsum_eq]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    split_ifs at hi with hle
    · exact hle
    · norm_num at hi
  · split_ifs with hle
    · rfl
    · exact absurd (h i) hle

/-- Pointwise smaller Euclidean perturbations yield smaller empirical range query error. -/
theorem rangeQueryError_le_of_pointwise_norm_le {U : ℕ}
    (z zPert₁ zPert₂ : Fin U → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (h : ∀ i : Fin U, ‖zPert₁ i - z i‖ ≤ ‖zPert₂ i - z i‖) :
    rangeQueryError U z zPert₁ r ≤ rangeQueryError U z zPert₂ r := by
  rw [rangeQueryError_def, rangeQueryError_def]
  have hsum_le :
      (∑ i : Fin U, if ‖zPert₂ i - z i‖ ≤ r then (1 : ℝ) else 0) ≤
        ∑ i : Fin U, if ‖zPert₁ i - z i‖ ≤ r then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd (le_trans (h i) h2) h1
    · norm_num
    · exact le_rfl
  have hmul :
      (1 / (U : ℝ)) * ∑ i : Fin U, (if ‖zPert₂ i - z i‖ ≤ r then (1 : ℝ) else 0) ≤
        (1 / (U : ℝ)) * ∑ i : Fin U, if ‖zPert₁ i - z i‖ ≤ r then (1 : ℝ) else 0 :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  linarith

/-- Distributional range query error for a Markov perturbation kernel `M` at location `z` and
query radius `r`, defined as the tail probability $M(z)\{z' : \|z' - z\|_2 > r\}$. -/
noncomputable def probRangeQueryError
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (M z).real {z' | r < ‖z' - z‖}

theorem probRangeQueryError_def
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    probRangeQueryError M z r = (M z).real {z' | r < ‖z' - z‖} := by
  rfl

@[simp, grind =]
theorem probRangeQueryError_apply
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    probRangeQueryError M z r = (M z).real {z' | r < ‖z' - z‖} := by
  rfl

/-- Distributional range query error takes values in $[0, 1]$ when `M z` is a probability
measure. -/
theorem probRangeQueryError_mem_Icc
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) [IsProbabilityMeasure (M z)] :
    0 ≤ probRangeQueryError M z r ∧ probRangeQueryError M z r ≤ 1 := by
  rw [probRangeQueryError_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Distributional range query error is antitone in the query radius $r$ when `M z` is a
probability measure. -/
theorem probRangeQueryError_antitone
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) [IsProbabilityMeasure (M z)]
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    probRangeQueryError M z r₂ ≤ probRangeQueryError M z r₁ := by
  rw [probRangeQueryError_def, probRangeQueryError_def]
  refine measureReal_mono fun z' hz' ↦ lt_of_le_of_lt hr hz'

/-- Complement formula expressing `probRangeQueryError` as $1 - \Pr[\|Z' - z\|_2 \le r]$ when
`M z` is a probability measure. -/
theorem probRangeQueryError_eq_one_sub
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) [IsProbabilityMeasure (M z)] :
    probRangeQueryError M z r = 1 - (M z).real {z' | ‖z' - z‖ ≤ r} := by
  rw [probRangeQueryError_def]
  have hs : MeasurableSet {z' : EuclideanSpace ℝ (Fin 2) | ‖z' - z‖ ≤ r} :=
    measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  have hcomp : {z' : EuclideanSpace ℝ (Fin 2) | r < ‖z' - z‖} =
      {z' : EuclideanSpace ℝ (Fin 2) | ‖z' - z‖ ≤ r}ᶜ := by
    ext z'
    simp [not_le]
  rw [hcomp, measureReal_compl hs, probReal_univ]

/-- Markov first-moment upper bound on distributional range query error: for $r > 0$,
$\mathrm{RQE}(M, z, r) \le \frac{1}{r} \int \|z' - z\|_2 \, dM(z)(z')$. -/
theorem probRangeQueryError_le_div_of_integrable
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) [IsFiniteMeasure (M z)]
    (hInt : Integrable (fun z' ↦ ‖z' - z‖) (M z)) :
    probRangeQueryError M z r ≤ (∫ z', ‖z' - z‖ ∂(M z)) / r := by
  rw [probRangeQueryError_def, le_div_iff₀ hr]
  have hmono : (M z).real {z' | r < ‖z' - z‖} ≤ (M z).real {z' | r ≤ ‖z' - z‖} :=
    measureReal_mono fun z' hz' ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz'))
  have hmarkov : r * (M z).real {z' | r ≤ ‖z' - z‖} ≤ ∫ z', ‖z' - z‖ ∂(M z) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z' ↦ norm_nonneg (z' - z)) hInt r
  calc (M z).real {z' | r < ‖z' - z‖} * r
      ≤ (M z).real {z' | r ≤ ‖z' - z‖} * r := mul_le_mul_of_nonneg_right hmono hr.le
    _ = r * (M z).real {z' | r ≤ ‖z' - z‖} := mul_comm _ _
    _ ≤ ∫ z', ‖z' - z‖ ∂(M z) := hmarkov

/-- Markov second-moment upper bound on distributional range query error: for $r > 0$,
$\mathrm{RQE}(M, z, r) \le \frac{1}{r^2} \int \|z' - z\|_2^2 \, dM(z)(z')$. -/
theorem probRangeQueryError_le_sq_div_of_integrable
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) [IsFiniteMeasure (M z)]
    (hInt : Integrable (fun z' ↦ ‖z' - z‖ ^ 2) (M z)) :
    probRangeQueryError M z r ≤ (∫ z', ‖z' - z‖ ^ 2 ∂(M z)) / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [probRangeQueryError_def, le_div_iff₀ hr2]
  have hmono : (M z).real {z' | r < ‖z' - z‖} ≤ (M z).real {z' | r ^ 2 ≤ ‖z' - z‖ ^ 2} :=
    measureReal_mono fun z' hz' ↦ by
      have hzlt : r < ‖z' - z‖ := Set.mem_ofPred_eq.mp hz'
      exact Set.mem_ofPred_eq.mpr (by nlinarith)
  have hmarkov :
      r ^ 2 * (M z).real {z' | r ^ 2 ≤ ‖z' - z‖ ^ 2} ≤ ∫ z', ‖z' - z‖ ^ 2 ∂(M z) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z' ↦ sq_nonneg (‖z' - z‖)) hInt (r ^ 2)
  calc (M z).real {z' | r < ‖z' - z‖} * r ^ 2
      ≤ (M z).real {z' | r ^ 2 ≤ ‖z' - z‖ ^ 2} * r ^ 2 := mul_le_mul_of_nonneg_right hmono hr2.le
    _ = r ^ 2 * (M z).real {z' | r ^ 2 ≤ ‖z' - z‖ ^ 2} := mul_comm _ _
    _ ≤ ∫ z', ‖z' - z‖ ^ 2 ∂(M z) := hmarkov

/-! ### Quality Loss -/

/-- Discrete quality loss (QL) for prior distribution `π`, transition kernel `p`, and
distortion metric `d`. -/
noncomputable def discreteQualityLoss {α : Type*} [Fintype α]
    (π : α → ℝ) (p : α → α → ℝ) (d : α → α → ℝ) : ℝ :=
  ∑ z : α, ∑ z' : α, π z * p z z' * d z z'

theorem discreteQualityLoss_def {α : Type*} [Fintype α]
    (π : α → ℝ) (p : α → α → ℝ) (d : α → α → ℝ) :
    discreteQualityLoss π p d = ∑ z : α, ∑ z' : α, π z * p z z' * d z z' := by
  rfl

@[simp, grind =]
theorem discreteQualityLoss_apply {α : Type*} [Fintype α]
    (π : α → ℝ) (p : α → α → ℝ) (d : α → α → ℝ) :
    discreteQualityLoss π p d = ∑ z : α, ∑ z' : α, π z * p z z' * d z z' := by
  rfl

/-- Discrete quality loss is nonnegative when prior weights, transition probabilities, and
pairwise distortions are nonnegative. -/
theorem discreteQualityLoss_nonneg {α : Type*} [Fintype α]
    {π : α → ℝ} {p : α → α → ℝ} {d : α → α → ℝ}
    (hπ : ∀ z, 0 ≤ π z) (hp : ∀ z z', 0 ≤ p z z') (hd : ∀ z z', 0 ≤ d z z') :
    0 ≤ discreteQualityLoss π p d := by
  rw [discreteQualityLoss_def]
  exact Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun z' _ ↦
    mul_nonneg (mul_nonneg (hπ z) (hp z z')) (hd z z')

/-- Discrete quality loss is bounded above by $M$ when every pairwise distortion is at most $M$
and `π`, `p` are probability distributions. -/
theorem discreteQualityLoss_le {α : Type*} [Fintype α]
    {π : α → ℝ} {p : α → α → ℝ} {d : α → α → ℝ} {M : ℝ}
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_sum : ∑ z, π z = 1)
    (hp_nonneg : ∀ z z', 0 ≤ p z z') (hp_sum : ∀ z, ∑ z', p z z' = 1)
    (hd_le : ∀ z z', d z z' ≤ M) :
    discreteQualityLoss π p d ≤ M := by
  rw [discreteQualityLoss_def]
  calc ∑ z : α, ∑ z' : α, π z * p z z' * d z z'
      ≤ ∑ z : α, ∑ z' : α, π z * p z z' * M := by
        refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hd_le z z') (mul_nonneg (hπ_nonneg z) (hp_nonneg z z'))
    _ = ∑ z : α, π z * (∑ z' : α, p z z') * M := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ z : α, π z) * M := by
        simp_rw [hp_sum, mul_one, ← Finset.sum_mul]
    _ = M := by rw [hπ_sum, one_mul]

/-- Continuous expected quality loss for perturbation kernel `M` and prior measure `prior` on
$\mathbb{R}^2$. -/
noncomputable def expectedQualityLoss
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ z, ∫ z', ‖z' - z‖ ∂(M z) ∂prior

theorem expectedQualityLoss_def
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) :
    expectedQualityLoss M prior = ∫ z, ∫ z', ‖z' - z‖ ∂(M z) ∂prior := by
  rfl

@[simp, grind =]
theorem expectedQualityLoss_apply
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) :
    expectedQualityLoss M prior = ∫ z, ∫ z', ‖z' - z‖ ∂(M z) ∂prior := by
  rfl

/-- Expected quality loss is always nonnegative. -/
theorem expectedQualityLoss_nonneg
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ expectedQualityLoss M prior := by
  rw [expectedQualityLoss_def]
  exact integral_nonneg fun z ↦ integral_nonneg fun z' ↦ norm_nonneg (z' - z)

/-- Expected quality loss equals $C$ whenever `prior` is a probability measure and every point has
conditional expected distortion $C$. -/
theorem expectedQualityLoss_const_distortion
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure prior]
    {C : ℝ} (hC : ∀ z, ∫ z', ‖z' - z‖ ∂(M z) = C) :
    expectedQualityLoss M prior = C := by
  rw [expectedQualityLoss_def]
  simp_rw [hC]
  rw [integral_const, probReal_univ, one_smul]

/-- Expected quality loss is at most $C$ whenever `prior` is a probability measure and every
point has conditional expected distortion at most $C$. -/
theorem expectedQualityLoss_le_of_pointwise
    (M : EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)))
    (prior : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure prior]
    (hInt : ∀ z, Integrable (fun z' ↦ ‖z' - z‖) (M z))
    {C : ℝ} (hC : ∀ z, ∫ z', ‖z' - z‖ ∂(M z) ≤ C) :
    expectedQualityLoss M prior ≤ C := by
  rw [expectedQualityLoss_def]
  have hnonneg : ∀ z, 0 ≤ ∫ z', ‖z' - z‖ ∂(M z) := fun z ↦ by
    simpa only [Pi.zero_apply, integral_zero] using
      integral_mono (integrable_zero _ ℝ (M z)) (hInt z) fun z' ↦ norm_nonneg (z' - z)
  calc ∫ z, ∫ z', ‖z' - z‖ ∂(M z) ∂prior
      ≤ ∫ _z, C ∂prior :=
        integral_mono_of_nonneg (ae_of_all _ hnonneg) (integrable_const C) (ae_of_all _ hC)
    _ = C := by rw [integral_const, probReal_univ, one_smul]

end Papers.arxiv_2606_03571
