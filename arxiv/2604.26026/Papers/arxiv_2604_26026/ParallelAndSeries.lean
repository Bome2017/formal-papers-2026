module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic Ordering of Dependent Systems under Transformation Models and
   Archimedean Copulas", arXiv:2604.26026, https://arxiv.org/abs/2604.26026. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurOstrowski
public import PaperLib.Probability.Copula.Archimedean.Multivariate
public import PaperLib.Probability.Copula.Multivariate.OrderStatistics
public import Papers.arxiv_2604_26026.TransformModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Stochastic Dominance for Parallel and Series Systems under Transformation Models

Formalization of Sections 3.1 and 3.2 (`general.tex`) of Arab, Hadjikyriakou, and Oliveira
(`arXiv:2604.26026`):

1. **System lifetime laws (`eq:maxX`, `eq:minX`)**: parallel (`X_{n:n}`) and series (`X_{1:n}`)
   lifetime probability measures constructed via `TauCeti.orderStatistic` pushforwards of
   `MultivariateCopula.ofArchimedean.jointLaw` and `survivalJointLaw`, together with their
   Archimedean generator evaluations.
2. **Auxiliary functions (`eq:V-inc`, `eq:K2-inc`, `eq:V-inc-min`, `eq:K1-dec`)**: generator ratio
   `K(t) = -ψ(t) / ψ'(t)` and transformation-sensitivity functions `V`, `V^*`, `V̄`, `V̄^*` with
   their exact algebraic identities `V^* = V` and `V̄^* = V̄`.
3. **Parallel systems (`thm:main0`, `thm:main1`, `cor:main1`, `ex:exp`, `cor:boxconst`)**:
   coordinatewise parameter dominance, majorization dominance via Schur-concavity and the
   Schur–Ostrowski criterion, exponential-marginal Clayton specialization, and box-constrained
   simplex extrema.
4. **Series systems (`thm:main0min`, `thm:main1min`, `cor:main1min`, box-constrained corollary)**:
   coordinatewise parameter dominance, majorization dominance via Schur-convexity and
   Schur-concavity, `V̄^*` form, and the repaired box-constrained simplex extrema.

## Main declarations

* `Papers.«arxiv-2604.26026».parallelSystemLaw`,
  `Papers.«arxiv-2604.26026».cdf_parallelSystemLaw`,
  `Papers.«arxiv-2604.26026».cdf_parallelSystemLaw_of_pos`,
  `Papers.«arxiv-2604.26026».seriesSystemLaw`,
  `Papers.«arxiv-2604.26026».survival_seriesSystemLaw`,
  `Papers.«arxiv-2604.26026».survival_seriesSystemLaw_of_lt_one`:
  parallel and series system lifetime laws (`eq:maxX`, `eq:minX`, `general.tex`).
* `Papers.«arxiv-2604.26026».genRatioK`,
  `Papers.«arxiv-2604.26026».parallelV`, `Papers.«arxiv-2604.26026».parallelVStar`,
  `Papers.«arxiv-2604.26026».parallelVStar_eq_parallelV`,
  `Papers.«arxiv-2604.26026».seriesV`, `Papers.«arxiv-2604.26026».seriesVStar`,
  `Papers.«arxiv-2604.26026».seriesVStar_eq_seriesV`:
  generator ratio and transformation-sensitivity functions (`eq:V-inc`, `eq:K2-inc`,
  `eq:V-inc-min`, `eq:K1-dec`, `general.tex`).
* `Papers.«arxiv-2604.26026».parallel_stochDom_of_le_of_monotone`,
  `Papers.«arxiv-2604.26026».parallel_stochDom_of_le_of_antitone`,
  `Papers.«arxiv-2604.26026».monotoneOn_cdf_iff_stochDom_antitoneOn`,
  `Papers.«arxiv-2604.26026».parallel_stochDom_of_majorizedBy`,
  `Papers.«arxiv-2604.26026».parallel_stochDom_of_majorizedBy_VStar`,
  `Papers.«arxiv-2604.26026».parallel_clayton_exp_stochDom_of_le`,
  `Papers.«arxiv-2604.26026».parallel_clayton_exp_stochDom_of_majorizedBy`,
  `Papers.«arxiv-2604.26026».parallel_boxSimplex_extremal`:
  Section 3.1 stochastic dominance results for parallel systems (`thm:main0`, `thm:main1`,
  `cor:main1`, `ex:exp`, `cor:boxconst`, `general.tex`).
* `Papers.«arxiv-2604.26026».series_stochDom_of_le_of_antitone`,
  `Papers.«arxiv-2604.26026».series_stochDom_of_le_of_monotone`,
  `Papers.«arxiv-2604.26026».series_stochDom_of_majorizedBy`,
  `Papers.«arxiv-2604.26026».series_stochDom_of_majorizedBy_monotone_V`,
  `Papers.«arxiv-2604.26026».series_stochDom_of_majorizedBy_VStar`,
  `Papers.«arxiv-2604.26026».series_boxSimplex_extremal_of_antitone_VStar`,
  `Papers.«arxiv-2604.26026».series_boxSimplex_extremal_of_monotone_VStar`:
  Section 3.2 stochastic dominance results for series systems (`thm:main0min`, `thm:main1min`,
  `cor:main1min`, and repaired box-constrained simplex extrema, `general.tex`).
-/

public section

namespace Papers.arxiv_2604_26026

open Filter Majorization MeasureTheory ProbabilityTheory Set TauCeti
open scoped Topology

/-! ### 1. Parallel and Series System Lifetime Laws -/

section SystemLaws

/-- The lifetime probability law of an `n`-component parallel system `X_{n:n} = max_i X_i`
whose components have marginal laws `μ : Fin n → Measure ℝ` coupled by the Archimedean copula
with generator `ψ` (`eq:maxX`, `general.tex:8-13`). -/
noncomputable def parallelSystemLaw {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) : Measure ℝ :=
  ((MultivariateCopula.ofArchimedean n ψ hψ).jointLaw μ).map
    (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)

/-- Definitional unfolding of `parallelSystemLaw`. -/
theorem parallelSystemLaw_def {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) :
    parallelSystemLaw ψ hψ μ =
      ((MultivariateCopula.ofArchimedean n ψ hψ).jointLaw μ).map
        (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) := (rfl)

/-- `parallelSystemLaw ψ hψ μ` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureParallelSystemLaw {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) :
    IsProbabilityMeasure (parallelSystemLaw ψ hψ μ) := by
  rw [parallelSystemLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance

/-- The CDF of `parallelSystemLaw ψ hψ μ` equals the `n`-dimensional Archimedean copula
evaluated at the marginal CDFs `cdf (μ i) x` (`eq:maxX`, `general.tex:11`). -/
theorem cdf_parallelSystemLaw {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf (parallelSystemLaw ψ hψ μ) x =
      (MultivariateCopula.ofArchimedean n ψ hψ)
        (fun i ↦ ⟨ProbabilityTheory.cdf (μ i) x, cdf_nonneg (μ i) x, cdf_le_one (μ i) x⟩) :=
  (MultivariateCopula.ofArchimedean n ψ hψ).cdf_map_orderStatistic_max_jointLaw μ x

/-- Generator formula `F_{n:n}(x) = ψ (∑ i, ψ⁻¹(F_{X_i}(x)))` when every marginal CDF is
strictly positive at `x` (`eq:maxX`, `general.tex:11`). -/
theorem cdf_parallelSystemLaw_of_pos {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) {x : ℝ}
    (hx : ∀ i, 0 < ProbabilityTheory.cdf (μ i) x) :
    ProbabilityTheory.cdf (parallelSystemLaw ψ hψ μ) x =
      ψ (∑ i, archimedeanInv ψ (ProbabilityTheory.cdf (μ i) x)) := by
  rw [cdf_parallelSystemLaw, MultivariateCopula.ofArchimedean_apply_of_pos hψ hx]

/-- The lifetime probability law of an `n`-component series system `X_{1:n} = min_i X_i`
whose components have marginal laws `μ : Fin n → Measure ℝ` and joint survival copula generated
by `ψ` (`eq:minX`, `general.tex:151-156`). -/
noncomputable def seriesSystemLaw {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) : Measure ℝ :=
  ((MultivariateCopula.ofArchimedean n ψ hψ).survivalJointLaw μ).map
    (TauCeti.orderStatistic 0)

/-- Definitional unfolding of `seriesSystemLaw`. -/
theorem seriesSystemLaw_def {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) :
    seriesSystemLaw ψ hψ μ =
      ((MultivariateCopula.ofArchimedean n ψ hψ).survivalJointLaw μ).map
        (TauCeti.orderStatistic 0) := (rfl)

/-- `seriesSystemLaw ψ hψ μ` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSeriesSystemLaw {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) :
    IsProbabilityMeasure (seriesSystemLaw ψ hψ μ) := by
  rw [seriesSystemLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic 0).aemeasurable).mpr inferInstance

/-- The survival function `1 - F_{1:n}(x)` of `seriesSystemLaw ψ hψ μ` equals the `n`-dimensional
Archimedean copula evaluated at the marginal survival functions `1 - cdf (μ i) x`
(`eq:minX`, `general.tex:154`). -/
theorem survival_seriesSystemLaw {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) (x : ℝ) :
    1 - ProbabilityTheory.cdf (seriesSystemLaw ψ hψ μ) x =
      (MultivariateCopula.ofArchimedean n ψ hψ)
        (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μ i) x,
          sub_nonneg.mpr (cdf_le_one (μ i) x), sub_le_self 1 (cdf_nonneg (μ i) x)⟩) :=
  (MultivariateCopula.ofArchimedean n ψ hψ).one_sub_cdf_map_orderStatistic_zero_survivalJointLaw μ x

/-- Generator formula `1 - F_{1:n}(x) = ψ (∑ i, ψ⁻¹(1 - F_{X_i}(x)))` when every marginal CDF
is strictly less than `1` at `x` (`eq:minX`, `general.tex:154`). -/
theorem survival_seriesSystemLaw_of_lt_one {n : ℕ} [NeZero n] (ψ : ℝ → ℝ)
    (hψ : IsArchimedeanGenerator n ψ) (μ : Fin n → Measure ℝ) {x : ℝ}
    (hx : ∀ i, ProbabilityTheory.cdf (μ i) x < 1) :
    1 - ProbabilityTheory.cdf (seriesSystemLaw ψ hψ μ) x =
      ψ (∑ i, archimedeanInv ψ (1 - ProbabilityTheory.cdf (μ i) x)) := by
  rw [survival_seriesSystemLaw,
    MultivariateCopula.ofArchimedean_apply_of_pos hψ fun i ↦ sub_pos.mpr (hx i)]

end SystemLaws

/-! ### 2. Generator Ratio `K` and Transformation-Sensitivity Functions `V`, `V^*`, `V̄`, `V̄^*` -/

section AuxiliaryFunctions

/-- The generator ratio `K(t) = -ψ(t) / ψ'(t)` (`cor:main1`, `general.tex:84`). -/
noncomputable def genRatioK (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -ψ t / deriv ψ t

/-- Definitional unfolding of `genRatioK`. -/
theorem genRatioK_def (ψ : ℝ → ℝ) (t : ℝ) :
    genRatioK ψ t = -ψ t / deriv ψ t := (rfl)

/-- Pointwise evaluation of `genRatioK`. -/
@[simp]
theorem genRatioK_apply (ψ : ℝ → ℝ) (t : ℝ) :
    genRatioK ψ t = -ψ t / deriv ψ t := (rfl)

/-- The parallel transformation-sensitivity function
`V(β) = (∂T/∂β)(β, F)(x) / ψ'(ψ⁻¹(T(β, F)(x)))` (`eq:V-inc`, `general.tex:61`). -/
noncomputable def parallelV (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ)
    (x β : ℝ) : ℝ :=
  deriv (fun b ↦ T b F x) β / deriv ψ (archimedeanInv ψ (T β F x))

/-- Definitional unfolding of `parallelV`. -/
theorem parallelV_def (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    parallelV ψ T F x β =
      deriv (fun b ↦ T b F x) β / deriv ψ (archimedeanInv ψ (T β F x)) := (rfl)

/-- Pointwise evaluation of `parallelV`. -/
@[simp]
theorem parallelV_apply (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    parallelV ψ T F x β =
      deriv (fun b ↦ T b F x) β / deriv ψ (archimedeanInv ψ (T β F x)) := (rfl)

/-- The alternative parallel transformation-sensitivity function
`V^*(β) = (-K(ψ⁻¹(T(β, F)(x))) / T(β, F)(x)) * (∂T/∂β)(β, F)(x)`
(`eq:K2-inc`, `general.tex:88`). -/
noncomputable def parallelVStar (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ)
    (x β : ℝ) : ℝ :=
  (-genRatioK ψ (archimedeanInv ψ (T β F x)) / T β F x) * deriv (fun b ↦ T b F x) β

/-- Definitional unfolding of `parallelVStar`. -/
theorem parallelVStar_def (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    parallelVStar ψ T F x β =
      (-genRatioK ψ (archimedeanInv ψ (T β F x)) / T β F x) *
        deriv (fun b ↦ T b F x) β := (rfl)

/-- Pointwise evaluation of `parallelVStar`. -/
@[simp]
theorem parallelVStar_apply (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    parallelVStar ψ T F x β =
      (-genRatioK ψ (archimedeanInv ψ (T β F x)) / T β F x) *
        deriv (fun b ↦ T b F x) β := (rfl)

/-- The series transformation-sensitivity function
`V̄(β) = (∂(1 - T)/∂β)(β, F)(x) / ψ'(ψ⁻¹(1 - T(β, F)(x)))`
(`eq:V-inc-min`, `general.tex:181`). -/
noncomputable def seriesV (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ)
    (x β : ℝ) : ℝ :=
  deriv (fun b ↦ 1 - T b F x) β / deriv ψ (archimedeanInv ψ (1 - T β F x))

/-- Definitional unfolding of `seriesV`. -/
theorem seriesV_def (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    seriesV ψ T F x β =
      deriv (fun b ↦ 1 - T b F x) β / deriv ψ (archimedeanInv ψ (1 - T β F x)) := (rfl)

/-- Pointwise evaluation of `seriesV`. -/
@[simp]
theorem seriesV_apply (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    seriesV ψ T F x β =
      deriv (fun b ↦ 1 - T b F x) β / deriv ψ (archimedeanInv ψ (1 - T β F x)) := (rfl)

/-- The alternative series transformation-sensitivity function
`V̄^*(β) = (-K(ψ⁻¹(1 - T(β, F)(x))) / (1 - T(β, F)(x))) * (∂(1 - T)/∂β)(β, F)(x)`
(`eq:K1-dec`, `general.tex:220`). -/
noncomputable def seriesVStar (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ)
    (x β : ℝ) : ℝ :=
  (-genRatioK ψ (archimedeanInv ψ (1 - T β F x)) / (1 - T β F x)) *
    deriv (fun b ↦ 1 - T b F x) β

/-- Definitional unfolding of `seriesVStar`. -/
theorem seriesVStar_def (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    seriesVStar ψ T F x β =
      (-genRatioK ψ (archimedeanInv ψ (1 - T β F x)) / (1 - T β F x)) *
        deriv (fun b ↦ 1 - T b F x) β := (rfl)

/-- Pointwise evaluation of `seriesVStar`. -/
@[simp]
theorem seriesVStar_apply (ψ : ℝ → ℝ) (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) (x β : ℝ) :
    seriesVStar ψ T F x β =
      (-genRatioK ψ (archimedeanInv ψ (1 - T β F x)) / (1 - T β F x)) *
        deriv (fun b ↦ 1 - T b F x) β := (rfl)

private lemma neg_genRatioK_div_eq_inv_deriv {d : ℕ} {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator d ψ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    -genRatioK ψ (archimedeanInv ψ u) / u = (deriv ψ (archimedeanInv ψ u))⁻¹ := by
  rw [genRatioK_apply, apply_archimedeanInv hψ ⟨hu.1, hu.2.le⟩]
  have hu_ne : u ≠ 0 := hu.1.ne'
  calc
    -(-u / deriv ψ (archimedeanInv ψ u)) / u
        = (u / deriv ψ (archimedeanInv ψ u)) / u := by ring
    _ = (deriv ψ (archimedeanInv ψ u))⁻¹ := by
        rw [div_div, mul_comm, ← div_div, div_self hu_ne, one_div]

/-- Algebraic identity `V^*(β) = V(β)` whenever `T(β, F)(x) ∈ (0, 1)`
(`cor:main1`, `general.tex:81-93`). -/
theorem parallelVStar_eq_parallelV {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) {x β : ℝ} (hT : T β F x ∈ Ioo (0 : ℝ) 1) :
    parallelVStar ψ T F x β = parallelV ψ T F x β := by
  rw [parallelVStar_apply, parallelV_apply, neg_genRatioK_div_eq_inv_deriv hψ hT,
    inv_mul_eq_div]

/-- Algebraic identity `V̄^*(β) = V̄(β)` whenever `1 - T(β, F)(x) ∈ (0, 1)`
(`cor:main1min`, `general.tex:213-222`). -/
theorem seriesVStar_eq_seriesV {d : ℕ} {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator d ψ)
    (T : ℝ → (ℝ → ℝ) → ℝ → ℝ) (F : ℝ → ℝ) {x β : ℝ} (hT : 1 - T β F x ∈ Ioo (0 : ℝ) 1) :
    seriesVStar ψ T F x β = seriesV ψ T F x β := by
  rw [seriesVStar_apply, seriesV_apply, neg_genRatioK_div_eq_inv_deriv hψ hT,
    inv_mul_eq_div]

end AuxiliaryFunctions

/-! ### 3. Section 3.1: Stochastic Dominance Between Parallel Systems -/

section ParallelSystems

/-- **Coordinatewise stochastic ordering for parallel systems, part 1 (`thm:main0`,
`general.tex:21`)**: if `α i ≤ β i` for every `i`, `T` is nondecreasing in its first argument on
`A`, and `ψ₂⁻¹ ∘ ψ₁` is super-additive on `[0, ∞)`, then `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem parallel_stochDom_of_le_of_monotone {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    {μX μY : Fin n → Measure ℝ} {A : Set ℝ} {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    {α β : Fin n → ℝ} (hα : ∀ i, α i ∈ A) (hβ : ∀ i, β i ∈ A) (hαβ : ∀ i, α i ≤ β i)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hT : ∀ x, MonotoneOn (fun a ↦ T a F x) A)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ μY) (parallelSystemLaw ψ₁ hψ₁ μX) := by
  rw [isStochasticallyDominated_iff_cdf_ge]
  intro x
  rw [cdf_parallelSystemLaw, cdf_parallelSystemLaw]
  have hcop := MultivariateCopula.ofArchimedean_le_of_superadditive hψ₁ hψ₂ hsup
  let uX : Fin n → unitInterval := fun i ↦
    ⟨ProbabilityTheory.cdf (μX i) x, cdf_nonneg (μX i) x, cdf_le_one (μX i) x⟩
  let uY : Fin n → unitInterval := fun i ↦
    ⟨ProbabilityTheory.cdf (μY i) x, cdf_nonneg (μY i) x, cdf_le_one (μY i) x⟩
  have huXY : uX ≤ uY := fun i ↦ by
    change ProbabilityTheory.cdf (μX i) x ≤ ProbabilityTheory.cdf (μY i) x
    rw [hμX i x, hμY i x]
    exact hT x (hα i) (hβ i) (hαβ i)
  exact (hcop uX).trans ((MultivariateCopula.ofArchimedean n ψ₂ hψ₂).mono huXY)

/-- **Coordinatewise stochastic ordering for parallel systems, part 2 (`thm:main0`,
`general.tex:23`)**: if `α i ≤ β i` for every `i`, `T` is nonincreasing in its first argument on
`A`, and `ψ₁⁻¹ ∘ ψ₂` is super-additive on `[0, ∞)`, then `X_{n:n}(α) ≤_{st} Y_{n:n}(β)`. -/
theorem parallel_stochDom_of_le_of_antitone {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    {μX μY : Fin n → Measure ℝ} {A : Set ℝ} {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    {α β : Fin n → ℝ} (hα : ∀ i, α i ∈ A) (hβ : ∀ i, β i ∈ A) (hαβ : ∀ i, α i ≤ β i)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hT : ∀ x, AntitoneOn (fun a ↦ T a F x) A)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₁ ∘ ψ₂)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₁ hψ₁ μX) (parallelSystemLaw ψ₂ hψ₂ μY) := by
  rw [isStochasticallyDominated_iff_cdf_ge]
  intro x
  rw [cdf_parallelSystemLaw, cdf_parallelSystemLaw]
  have hcop := MultivariateCopula.ofArchimedean_le_of_superadditive hψ₂ hψ₁ hsup
  let uX : Fin n → unitInterval := fun i ↦
    ⟨ProbabilityTheory.cdf (μX i) x, cdf_nonneg (μX i) x, cdf_le_one (μX i) x⟩
  let uY : Fin n → unitInterval := fun i ↦
    ⟨ProbabilityTheory.cdf (μY i) x, cdf_nonneg (μY i) x, cdf_le_one (μY i) x⟩
  have huYX : uY ≤ uX := fun i ↦ by
    change ProbabilityTheory.cdf (μY i) x ≤ ProbabilityTheory.cdf (μX i) x
    rw [hμY i x, hμX i x]
    exact hT x (hα i) (hβ i) (hαβ i)
  exact (hcop uY).trans ((MultivariateCopula.ofArchimedean n ψ₁ hψ₁).mono huYX)

/-- **Remark (`general.tex:34-36`)**: for a parametric family of probability measures `ν a` with
CDFs `T a F`, `a ↦ T a F x` is nondecreasing on `A` for all `x` if and only if
`a ≤ b → IsStochasticallyDominated (ν b) (ν a)` on `A`. -/
theorem monotoneOn_cdf_iff_stochDom_antitoneOn {A : Set ℝ} {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} (ν : ℝ → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)]
    (hν : ∀ a ∈ A, ∀ x, ProbabilityTheory.cdf (ν a) x = T a F x) :
    (∀ x, MonotoneOn (fun a ↦ T a F x) A) ↔
      ∀ ⦃a b : ℝ⦄, a ∈ A → b ∈ A → a ≤ b →
        ProbabilityTheory.IsStochasticallyDominated (ν b) (ν a) := by
  constructor
  · intro hT a b ha hb hab
    rw [isStochasticallyDominated_iff_cdf_ge]
    intro x
    rw [hν a ha x, hν b hb x]
    exact hT x ha hb hab
  · intro hdom x a ha b hb hab
    dsimp only
    rw [← hν a ha x, ← hν b hb x]
    exact (isStochasticallyDominated_iff_cdf_ge (ν b) (ν a)).mp (hdom ha hb hab) x

private lemma differentiableAt_archimedeanSum {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator d ψ) (hd : 3 ≤ d) {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mem : ∀ a ∈ J, g a ∈ Ioo (0 : ℝ) 1)
    (hg_diff : ∀ a ∈ J, DifferentiableAt ℝ g a)
    {v : Fin n → ℝ} (hv : v ∈ Set.pi Set.univ fun _ : Fin n ↦ J) :
    DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ ψ (∑ i, archimedeanInv ψ (g (w i)))) v := by
  have hvJ : ∀ i, v i ∈ J := fun i ↦ hv i (Set.mem_univ i)
  have hterm : ∀ i : Fin n,
      DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ archimedeanInv ψ (g (w i))) v := fun i ↦ by
    have h1 : DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ g (w i)) v :=
      (hg_diff (v i) (hvJ i)).comp v (differentiableAt_apply i v)
    have h2 : DifferentiableAt ℝ (archimedeanInv ψ) (g (v i)) :=
      (hasDerivAt_archimedeanInv hψ hd (hg_mem (v i) (hvJ i))).differentiableAt
    exact h2.comp v h1
  have hsum : DifferentiableAt ℝ (fun w : Fin n → ℝ ↦ ∑ i, archimedeanInv ψ (g (w i))) v :=
    DifferentiableAt.fun_sum fun i _ ↦ hterm i
  have hs_pos : 0 < ∑ i, archimedeanInv ψ (g (v i)) :=
    Finset.sum_pos
      (fun i _ ↦ archimedeanInv_pos hψ (hg_mem (v i) (hvJ i))) Finset.univ_nonempty
  have hψ_diff : DifferentiableAt ℝ ψ (∑ i, archimedeanInv ψ (g (v i))) :=
    ((hψ.isDMonotoneOn.differentiableOn_iteratedDeriv (i := 0) (by omega)) _
      hs_pos).differentiableAt (isOpen_Ioi.mem_nhds hs_pos)
  exact hψ_diff.comp v hsum

private lemma coordDeriv_archimedeanSum {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator d ψ) (hd : 3 ≤ d) {J : Set ℝ} {g : ℝ → ℝ}
    (hg_mem : ∀ a ∈ J, g a ∈ Ioo (0 : ℝ) 1)
    (hg_diff : ∀ a ∈ J, DifferentiableAt ℝ g a)
    {v : Fin n → ℝ} (hv : v ∈ Set.pi Set.univ fun _ : Fin n ↦ J) (i : Fin n) :
    Majorization.coordDeriv (fun w : Fin n → ℝ ↦ ψ (∑ r, archimedeanInv ψ (g (w r)))) i v =
      deriv ψ (∑ r, archimedeanInv ψ (g (v r))) *
        (deriv g (v i) / deriv ψ (archimedeanInv ψ (g (v i)))) := by
  have hvJ : ∀ r, v r ∈ J := fun r ↦ hv r (Set.mem_univ r)
  have hs_pos : 0 < ∑ r, archimedeanInv ψ (g (v r)) :=
    Finset.sum_pos (fun r _ ↦ archimedeanInv_pos hψ (hg_mem (v r) (hvJ r))) Finset.univ_nonempty
  have hψ_diff : DifferentiableAt ℝ ψ (∑ r, archimedeanInv ψ (g (v r))) :=
    ((hψ.isDMonotoneOn.differentiableOn_iteratedDeriv (i := 0) (by omega)) _
      hs_pos).differentiableAt (isOpen_Ioi.mem_nhds hs_pos)
  have hg_inv : HasDerivAt (fun t : ℝ ↦ archimedeanInv ψ (g t))
      ((deriv ψ (archimedeanInv ψ (g (v i))))⁻¹ * deriv g (v i)) (v i) :=
    (hasDerivAt_archimedeanInv hψ hd (hg_mem (v i) (hvJ i))).comp (v i)
      (hg_diff (v i) (hvJ i)).hasDerivAt
  let C : ℝ := ∑ r ∈ Finset.univ.erase i, archimedeanInv ψ (g (v r))
  have hsum_eq : (fun t : ℝ ↦ ∑ r, archimedeanInv ψ (g (Function.update v i t r))) =
      fun t : ℝ ↦ archimedeanInv ψ (g t) + C := by
    ext t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have hinner : HasDerivAt (fun t : ℝ ↦ ∑ r, archimedeanInv ψ (g (Function.update v i t r)))
      ((deriv ψ (archimedeanInv ψ (g (v i))))⁻¹ * deriv g (v i)) (v i) := by
    rw [hsum_eq]
    exact hg_inv.add_const C
  have hψ_at : HasDerivAt ψ (deriv ψ (∑ r, archimedeanInv ψ (g (v r))))
      (∑ r, archimedeanInv ψ (g (Function.update v i (v i) r))) := by
    simpa [Function.update_eq_self] using hψ_diff.hasDerivAt
  have houter : HasDerivAt (fun t : ℝ ↦ ψ (∑ r, archimedeanInv ψ (g (Function.update v i t r))))
      (deriv ψ (∑ r, archimedeanInv ψ (g (v r))) *
        ((deriv ψ (archimedeanInv ψ (g (v i))))⁻¹ * deriv g (v i))) (v i) :=
    hψ_at.comp (v i) hinner
  rw [houter.coordDeriv_eq, inv_mul_eq_div]

private lemma isSchurConcaveOn_archimedeanSum {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator d ψ) (hd : 3 ≤ d) {J : Set ℝ} (hJ : Convex ℝ J) {g : ℝ → ℝ}
    (hg_mem : ∀ a ∈ J, g a ∈ Ioo (0 : ℝ) 1)
    (hg_diff : ∀ a ∈ J, DifferentiableAt ℝ g a)
    (hV_mono : MonotoneOn (fun a ↦ deriv g a / deriv ψ (archimedeanInv ψ (g a))) J) :
    Majorization.IsSchurConcaveOn (Set.pi Set.univ fun _ : Fin n ↦ J)
      (fun w : Fin n → ℝ ↦ ψ (∑ i, archimedeanInv ψ (g (w i)))) := by
  refine isSchurConcaveOn_pi_of_coordDeriv hJ ?_ ?_ ?_
  · refine isSymmetricOn_def.mpr fun w _ σ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Equiv.sum_comp σ fun i ↦ archimedeanInv ψ (g (w i))]
  · intro w hw
    exact differentiableAt_archimedeanSum hψ hd hg_mem hg_diff hw
  · intro i j _ w hw
    have hwJ : ∀ r, w r ∈ J := fun r ↦ hw r (Set.mem_univ r)
    rw [coordDeriv_archimedeanSum hψ hd hg_mem hg_diff hw i,
      coordDeriv_archimedeanSum hψ hd hg_mem hg_diff hw j]
    have hs_pos : 0 < ∑ r, archimedeanInv ψ (g (w r)) :=
      Finset.sum_pos (fun r _ ↦ archimedeanInv_pos hψ (hg_mem (w r) (hwJ r))) Finset.univ_nonempty
    have hψ_nonpos : deriv ψ (∑ r, archimedeanInv ψ (g (w r))) ≤ 0 :=
      hψ.isDMonotoneOn.deriv_nonpos hd hs_pos
    have hdiff_nonneg : 0 ≤ (w i - w j) *
        (deriv g (w i) / deriv ψ (archimedeanInv ψ (g (w i))) -
          deriv g (w j) / deriv ψ (archimedeanInv ψ (g (w j)))) := by
      rcases le_total (w i) (w j) with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij)
          (sub_nonpos.mpr (hV_mono (hwJ i) (hwJ j) hij))
      · exact mul_nonneg (sub_nonneg.mpr hji) (sub_nonneg.mpr (hV_mono (hwJ j) (hwJ i) hji))
    calc
      (w i - w j) *
          (deriv ψ (∑ r, archimedeanInv ψ (g (w r))) *
              (deriv g (w i) / deriv ψ (archimedeanInv ψ (g (w i)))) -
            deriv ψ (∑ r, archimedeanInv ψ (g (w r))) *
              (deriv g (w j) / deriv ψ (archimedeanInv ψ (g (w j)))))
          = deriv ψ (∑ r, archimedeanInv ψ (g (w r))) *
              ((w i - w j) *
                (deriv g (w i) / deriv ψ (archimedeanInv ψ (g (w i))) -
                  deriv g (w j) / deriv ψ (archimedeanInv ψ (g (w j))))) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hψ_nonpos hdiff_nonneg

private lemma isSchurConvexOn_archimedeanSum {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator d ψ) (hd : 3 ≤ d) {J : Set ℝ} (hJ : Convex ℝ J) {g : ℝ → ℝ}
    (hg_mem : ∀ a ∈ J, g a ∈ Ioo (0 : ℝ) 1)
    (hg_diff : ∀ a ∈ J, DifferentiableAt ℝ g a)
    (hV_anti : AntitoneOn (fun a ↦ deriv g a / deriv ψ (archimedeanInv ψ (g a))) J) :
    Majorization.IsSchurConvexOn (Set.pi Set.univ fun _ : Fin n ↦ J)
      (fun w : Fin n → ℝ ↦ ψ (∑ i, archimedeanInv ψ (g (w i)))) := by
  refine isSchurConvexOn_pi_of_coordDeriv hJ ?_ ?_ ?_
  · refine isSymmetricOn_def.mpr fun w _ σ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Equiv.sum_comp σ fun i ↦ archimedeanInv ψ (g (w i))]
  · intro w hw
    exact differentiableAt_archimedeanSum hψ hd hg_mem hg_diff hw
  · intro i j _ w hw
    have hwJ : ∀ r, w r ∈ J := fun r ↦ hw r (Set.mem_univ r)
    rw [coordDeriv_archimedeanSum hψ hd hg_mem hg_diff hw i,
      coordDeriv_archimedeanSum hψ hd hg_mem hg_diff hw j]
    have hs_pos : 0 < ∑ r, archimedeanInv ψ (g (w r)) :=
      Finset.sum_pos (fun r _ ↦ archimedeanInv_pos hψ (hg_mem (w r) (hwJ r))) Finset.univ_nonempty
    have hψ_nonpos : deriv ψ (∑ r, archimedeanInv ψ (g (w r))) ≤ 0 :=
      hψ.isDMonotoneOn.deriv_nonpos hd hs_pos
    have hdiff_nonpos : (w i - w j) *
        (deriv g (w i) / deriv ψ (archimedeanInv ψ (g (w i))) -
          deriv g (w j) / deriv ψ (archimedeanInv ψ (g (w j)))) ≤ 0 := by
      rcases le_total (w i) (w j) with hij | hji
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hij)
          (sub_nonneg.mpr (hV_anti (hwJ i) (hwJ j) hij))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hji)
          (sub_nonpos.mpr (hV_anti (hwJ j) (hwJ i) hji))
    calc
      0 ≤ deriv ψ (∑ r, archimedeanInv ψ (g (w r))) *
            ((w i - w j) *
              (deriv g (w i) / deriv ψ (archimedeanInv ψ (g (w i))) -
                deriv g (w j) / deriv ψ (archimedeanInv ψ (g (w j))))) :=
          mul_nonneg_of_nonpos_of_nonpos hψ_nonpos hdiff_nonpos
      _ = (w i - w j) *
            (deriv ψ (∑ r, archimedeanInv ψ (g (w r))) *
                (deriv g (w i) / deriv ψ (archimedeanInv ψ (g (w i)))) -
              deriv ψ (∑ r, archimedeanInv ψ (g (w r))) *
                (deriv g (w j) / deriv ψ (archimedeanInv ψ (g (w j))))) := by ring

/-- Same-copula parallel majorization comparison (`thm:main1` with `ψ₁ = ψ₂ = ψ`,
`general.tex:56-64`): when `ψ` is `d`-monotone (`3 ≤ d`), `V` is nondecreasing on `J`, and
`β ≺ α` (`α ⪰^m β`), we have `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem parallel_stochDom_of_majorizedBy_same {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (parallelV ψ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ hψ μY) (parallelSystemLaw ψ hψ μX) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  rw [isStochasticallyDominated_iff_cdf_ge]
  intro x
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hV⟩
  · rw [cdf_parallelSystemLaw, cdf_parallelSystemLaw]
    have h0X : (fun i ↦ ⟨ProbabilityTheory.cdf (μX i) x,
        cdf_nonneg (μX i) x, cdf_le_one (μX i) x⟩) = (0 : Fin n → unitInterval) := by
      ext i
      change ProbabilityTheory.cdf (μX i) x = 0
      rw [hμX i x]
      exact h0 (α i) (hα i)
    have h0Y : (fun i ↦ ⟨ProbabilityTheory.cdf (μY i) x,
        cdf_nonneg (μY i) x, cdf_le_one (μY i) x⟩) = (0 : Fin n → unitInterval) := by
      ext i
      change ProbabilityTheory.cdf (μY i) x = 0
      rw [hμY i x]
      exact h0 (β i) (hβ i)
    rw [h0X, h0Y, MultivariateCopula.map_zero]
  · rw [cdf_parallelSystemLaw, cdf_parallelSystemLaw]
    have h1X : (fun i ↦ ⟨ProbabilityTheory.cdf (μX i) x,
        cdf_nonneg (μX i) x, cdf_le_one (μX i) x⟩) = (1 : Fin n → unitInterval) := by
      ext i
      change ProbabilityTheory.cdf (μX i) x = 1
      rw [hμX i x]
      exact h1 (α i) (hα i)
    have h1Y : (fun i ↦ ⟨ProbabilityTheory.cdf (μY i) x,
        cdf_nonneg (μY i) x, cdf_le_one (μY i) x⟩) = (1 : Fin n → unitInterval) := by
      ext i
      change ProbabilityTheory.cdf (μY i) x = 1
      rw [hμY i x]
      exact h1 (β i) (hβ i)
    rw [h1X, h1Y, MultivariateCopula.map_one]
  · have hposX : ∀ i, 0 < ProbabilityTheory.cdf (μX i) x := fun i ↦ by
      rw [hμX i x]; exact (hmem (α i) (hα i)).1
    have hposY : ∀ i, 0 < ProbabilityTheory.cdf (μY i) x := fun i ↦ by
      rw [hμY i x]; exact (hmem (β i) (hβ i)).1
    rw [cdf_parallelSystemLaw_of_pos ψ hψ μX hposX, cdf_parallelSystemLaw_of_pos ψ hψ μY hposY]
    simp_rw [hμX _ x, hμY _ x]
    have hsc := isSchurConcaveOn_archimedeanSum (n := n) hψ_gen_d hd hJ hmem hdiff hV
    exact isSchurConcaveOn_def.mp hsc (fun i _ ↦ hβ i) (fun i _ ↦ hα i) hmaj

/-- Positive-support generalization of `parallel_stochDom_of_majorizedBy` (`thm:main1`),
accommodating non-strict `d`-monotone generators such as negative-parameter Clayton: requiring
super-additivity of `ψ₂⁻¹ ∘ ψ₁` only on `{x, y ≥ 0 | 0 < ψ₁ (x + y)}` suffices to conclude
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem parallel_stochDom_of_majorizedBy_on_pos {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₂_d : IsDMonotoneOn d (Ioi 0) ψ₂)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ₁ (x + y) →
      archimedeanInv ψ₂ (ψ₁ x) + archimedeanInv ψ₂ (ψ₁ y) ≤ archimedeanInv ψ₂ (ψ₁ (x + y)))
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (parallelV ψ₂ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ μY) (parallelSystemLaw ψ₁ hψ₁ μX) := by
  have hstep1 : ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ μX) (parallelSystemLaw ψ₁ hψ₁ μX) := by
    rw [isStochasticallyDominated_iff_cdf_ge]
    intro x
    rw [cdf_parallelSystemLaw, cdf_parallelSystemLaw]
    exact MultivariateCopula.ofArchimedean_le_of_superadditive_on_pos hψ₁ hψ₂ hsup _
  have hstep2 : ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ μY) (parallelSystemLaw ψ₂ hψ₂ μX) :=
    parallel_stochDom_of_majorizedBy_same hψ₂ hd hψ₂_d hJ hα hβ hmaj hμX hμY hreg
  exact hstep2.trans hstep1

/-- **Majorization stochastic dominance for parallel systems (`thm:main1`,
`general.tex:56-64`)**: if `ψ₂⁻¹ ∘ ψ₁` is super-additive on `[0, ∞)`, `ψ₂` is `d`-monotone with
`3 ≤ d`, `β ≺ α` (`α ⪰^m β`), and `V` is nondecreasing on `J`, then
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem parallel_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₂_d : IsDMonotoneOn d (Ioi 0) ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (parallelV ψ₂ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ μY) (parallelSystemLaw ψ₁ hψ₁ μX) :=
  parallel_stochDom_of_majorizedBy_on_pos hψ₁ hψ₂ hd hψ₂_d
    (fun _ _ hx hy _ ↦ isSuperadditiveOnIci_iff.mp hsup hx hy) hJ hα hβ hmaj hμX hμY hreg

/-- **Corollary in `V^*` form for parallel systems (`cor:main1`, `general.tex:81-93`)**:
replacing monotonicity of `V` by monotonicity of `V^*` yields `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem parallel_stochDom_of_majorizedBy_VStar {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₂_d : IsDMonotoneOn d (Ioi 0) ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (parallelVStar ψ₂ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ μY) (parallelSystemLaw ψ₁ hψ₁ μX) := by
  have hψ₂_gen_d : IsArchimedeanGenerator d ψ₂ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ₂.continuousOn, hψ₂.map_zero, hψ₂.tendsto_atTop, hψ₂_d⟩
  refine parallel_stochDom_of_majorizedBy hψ₁ hψ₂ hd hψ₂_d hsup hJ hα hβ hmaj hμX hμY fun x ↦ ?_
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hVStar⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · refine Or.inr (Or.inr ⟨hmem, hdiff, fun a ha b hb hab ↦ ?_⟩)
    rw [← parallelVStar_eq_parallelV hψ₂_gen_d T F (hmem a ha),
      ← parallelVStar_eq_parallelV hψ₂_gen_d T F (hmem b hb)]
    exact hVStar ha hb hab

/-- Same-copula corollary in `V^*` form (`cor:main1` with `ψ₁ = ψ₂ = ψ`,
`general.tex:81-93`). -/
theorem parallel_stochDom_of_majorizedBy_VStar_same {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, T a F x = 0) ∨ (∀ a ∈ J, T a F x = 1) ∨
      ((∀ a ∈ J, T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (parallelVStar ψ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ hψ μY) (parallelSystemLaw ψ hψ μX) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  refine parallel_stochDom_of_majorizedBy_same hψ hd hψ_d hJ hα hβ hmaj hμX hμY fun x ↦ ?_
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hVStar⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · refine Or.inr (Or.inr ⟨hmem, hdiff, fun a ha b hb hab ↦ ?_⟩)
    rw [← parallelVStar_eq_parallelV hψ_gen_d T F (hmem a ha),
      ← parallelVStar_eq_parallelV hψ_gen_d T F (hmem b hb)]
    exact hVStar ha hb hab

private lemma boxSimplex_coords_mem {n : ℕ} [NeZero n] {a b c : ℝ} {J : Set ℝ}
    (hab : a < b) (hc : c ∈ Ico ((n : ℝ) * a) ((n : ℝ) * b)) (hsub : Icc a b ⊆ J)
    {α : Fin n → ℝ} (hα : α ∈ boxSimplexSet n a b c) :
    boxSimplexExtreme n a b c ∈ boxSimplexSet n a b c ∧
      boxSimplexCenter n c ∈ boxSimplexSet n a b c ∧
      (∀ i, α i ∈ J) ∧
      (∀ i, boxSimplexExtreme n a b c i ∈ J) ∧
      (∀ i, boxSimplexCenter n c i ∈ J) :=
  ⟨boxSimplexExtreme_mem hab hc, boxSimplexCenter_mem hc,
    fun i ↦ hsub ((mem_boxSimplexSet_iff.mp hα).1 i),
    fun i ↦ hsub ((mem_boxSimplexSet_iff.mp (boxSimplexExtreme_mem hab hc)).1 i),
    fun i ↦ hsub ((mem_boxSimplexSet_iff.mp (boxSimplexCenter_mem hc)).1 i)⟩

/-- **Box-constrained simplex extremal comparison for parallel systems (`cor:boxconst`,
`general.tex:106-122`)**: on `A_{a,b,c} = boxSimplexSet n a b c` with `a < b` and
`c ∈ [n a, n b)`, when `V` is nondecreasing on `J ⊇ [a, b]`, the intermediate value
`η = boxSimplexMidVal n a b c` lies in `[a, b)`, both `α^* = boxSimplexExtreme n a b c` and
`ᾱ = boxSimplexCenter n c` belong to `A_{a,b,c}`, and every `α ∈ A_{a,b,c}` satisfies
`X_{n:n}(ᾱ) ≤_{st} X_{n:n}(α) ≤_{st} X_{n:n}(α^*)`. -/
theorem parallel_boxSimplex_extremal {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {a b c : ℝ} (hab : a < b) (hc : c ∈ Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {J : Set ℝ} (hJ : Convex ℝ J) (hsub : Icc a b ⊆ J)
    {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    {α : Fin n → ℝ} (hα : α ∈ boxSimplexSet n a b c)
    {μX μStar μBar : Fin n → Measure ℝ}
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμStar : ∀ i x, ProbabilityTheory.cdf (μStar i) x = T (boxSimplexExtreme n a b c i) F x)
    (hμBar : ∀ i x, ProbabilityTheory.cdf (μBar i) x = T (boxSimplexCenter n c i) F x)
    (hreg : ∀ x : ℝ, (∀ u ∈ J, T u F x = 0) ∨ (∀ u ∈ J, T u F x = 1) ∨
      ((∀ u ∈ J, T u F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ u ∈ J, DifferentiableAt ℝ (fun w ↦ T w F x) u) ∧
        MonotoneOn (parallelV ψ T F x) J)) :
    boxSimplexMidVal n a b c ∈ Ico a b ∧
      boxSimplexExtreme n a b c ∈ boxSimplexSet n a b c ∧
      boxSimplexCenter n c ∈ boxSimplexSet n a b c ∧
      ProbabilityTheory.IsStochasticallyDominated
        (parallelSystemLaw ψ hψ μX) (parallelSystemLaw ψ hψ μStar) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (parallelSystemLaw ψ hψ μBar) (parallelSystemLaw ψ hψ μX) := by
  rcases boxSimplex_coords_mem hab hc hsub hα with ⟨hstar_mem, hbar_mem, hα_J, hstar_J, hbar_J⟩
  refine ⟨boxSimplexMidVal_mem_Ico hab hc, hstar_mem, hbar_mem, ?_, ?_⟩
  · exact parallel_stochDom_of_majorizedBy_same hψ hd hψ_d hJ hstar_J hα_J
      (majorizedBy_boxSimplexExtreme hab hc hα) hμStar hμX hreg
  · exact parallel_stochDom_of_majorizedBy_same hψ hd hψ_d hJ hα_J hbar_J
      (majorizedBy_boxSimplexCenter hα) hμX hμBar hreg

end ParallelSystems

/-! ### 4. Example `ex:exp`: Exponential Marginals under Clayton Copulas -/

section ExponentialClaytonExample

private lemma claytonGen_superadditive_of_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (claytonGen γ₂) ∘ claytonGen γ₁) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
  let p : ℝ := γ₂ / γ₁
  let g : ℝ → ℝ := fun s ↦ ((1 + γ₁ * s) ^ p - 1) / γ₂
  have hg_eq : ∀ s : ℝ, 0 ≤ s →
      (archimedeanInv (claytonGen γ₂) ∘ claytonGen γ₁) s = g s := fun s hs ↦ by
    have hmem := (isStrictLaplaceGenerator_claytonGen hγ₁).apply_mem_Ioc hs
    rw [Function.comp_apply, archimedeanInv_eq_strictLaplaceInv,
      strictLaplaceInv_claytonGen hγ₂ hmem, claytonGen_apply,
      ← Real.rpow_mul (by nlinarith : 0 ≤ 1 + γ₁ * s),
      show (-1 / γ₁) * (-γ₂) = p by dsimp [p]; field_simp [hγ₁.ne']]
  have hp1 : 1 ≤ p := (one_le_div hγ₁).mpr hγ₁₂
  have hg_conv : ConvexOn ℝ (Ici 0) g := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    rw [show 1 + γ₁ * (a * x + b * y) = a * (1 + γ₁ * x) + b * (1 + γ₁ * y) by
      rw [show a = 1 - b by linarith]; ring]
    have hx_nn : 0 ≤ 1 + γ₁ * x := by nlinarith [mem_Ici.mp hx]
    have hy_nn : 0 ≤ 1 + γ₁ * y := by nlinarith [mem_Ici.mp hy]
    have hrpow := (convexOn_rpow hp1).2 hx_nn hy_nn ha hb hab
    simp only [smul_eq_mul] at hrpow
    have hdiv := div_le_div_of_nonneg_right (a := (a * (1 + γ₁ * x) + b * (1 + γ₁ * y)) ^ p - 1)
      (b := a * ((1 + γ₁ * x) ^ p - 1) + b * ((1 + γ₁ * y) ^ p - 1))
      (by linarith) hγ₂.le
    exact hdiv.trans_eq (by ring)
  have hsup_g := isSuperadditiveOnIci_of_convexOn hg_conv (by simp [g, Real.one_rpow])
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [hg_eq x hx, hg_eq y hy, hg_eq (x + y) (add_nonneg hx hy)]
  exact isSuperadditiveOnIci_iff.mp hsup_g hx hy

private lemma deriv_claytonGen_apply {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    deriv (claytonGen γ) t = -(1 + γ * t) ^ (-1 / γ - 1) := by
  have hpos : 0 < 1 + γ * t := by nlinarith
  have haff : HasDerivAt (fun s : ℝ ↦ 1 + γ * s) γ t := by
    simpa using ((hasDerivAt_id t).const_mul γ).const_add (1 : ℝ)
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 + γ * s) ^ (-1 / γ))
      ((-1 / γ) * (1 + γ * t) ^ (-1 / γ - 1) * γ) t := by
    convert haff.rpow_const (p := -1 / γ) (Or.inl hpos.ne') using 1
    ring
  have hfn : claytonGen γ = fun s : ℝ ↦ (1 + γ * s) ^ (-1 / γ) := by
    ext s
    exact claytonGen_apply γ s
  rw [hfn, hpow.deriv]
  field_simp [hγ.ne']

private lemma deriv_claytonGen_archimedeanInv {γ u : ℝ} (hγ : 0 < γ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (claytonGen γ) (archimedeanInv (claytonGen γ) u) = -(u ^ (1 + γ)) := by
  have hgen := isArchimedeanGenerator_claytonGen (d := 2) le_rfl hγ
  have hinv_pos : 0 < archimedeanInv (claytonGen γ) u := archimedeanInv_pos hgen hu
  have hinv_eq : archimedeanInv (claytonGen γ) u = (u ^ (-γ) - 1) / γ := by
    rw [archimedeanInv_eq_strictLaplaceInv, strictLaplaceInv_claytonGen hγ ⟨hu.1, hu.2.le⟩]
  rw [deriv_claytonGen_apply hγ hinv_pos, hinv_eq, mul_div_cancel₀ _ hγ.ne', add_sub_cancel,
    ← Real.rpow_mul hu.1.le]
  congr 1
  congr 1
  field_simp [hγ.ne']
  ring

private lemma parallelV_clayton_phr_exp {γ x β : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hβ : 0 < β) :
    parallelV (claytonGen γ) phrTransform (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1))
        x β =
      -x * Real.exp (-β * x) / (1 - Real.exp (-β * x)) ^ (1 + γ) := by
  have hF_mem : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x ∈ Ioo (0 : ℝ) 1 := by
    rw [cdf_expMeasure_one, ite_eq_left hx.le]
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
      sub_lt_self 1 (Real.exp_pos _)⟩
  have hT_mem : phrTransform β (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x ∈
      Ioo (0 : ℝ) 1 := phrTransform_mem_Ioo hβ hF_mem
  have h1F : 1 - ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x = Real.exp (-x) := by
    rw [cdf_expMeasure_one, ite_eq_left hx.le, sub_sub_cancel]
  have hpow : (1 - ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x) ^ β =
      Real.exp (-β * x) := by
    rw [h1F, ← Real.exp_mul]
    congr 1
    ring
  rw [parallelV_apply, (hasDerivAt_phrTransform hF_mem β).deriv,
    deriv_claytonGen_archimedeanInv hγ hT_mem, phrTransform_apply, hpow, h1F,
    Real.log_exp]
  ring

/-- **Example (`ex:exp`, `general.tex:95-102`)**: for heterogeneous exponential lifetimes
`X_i ~ Exp(α_i)` and `Y_i ~ Exp(β_i)` coupled by Clayton copulas with parameters `0 < γ₁ ≤ γ₂`,
coordinatewise ordering `α i ≤ β i` implies `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem parallel_clayton_exp_stochDom_of_le {n : ℕ} [NeZero n] {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hn : 2 ≤ n) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hαβ : ∀ i, α i ≤ β i) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (claytonGen γ₂)
        (isArchimedeanGenerator_claytonGen hn (hγ₁.trans_le hγ₁₂))
        (fun i ↦ ProbabilityTheory.expMeasure (β i)))
      (parallelSystemLaw (claytonGen γ₁)
        (isArchimedeanGenerator_claytonGen hn hγ₁)
        (fun i ↦ ProbabilityTheory.expMeasure (α i))) := by
  refine parallel_stochDom_of_le_of_monotone
    (isArchimedeanGenerator_claytonGen hn hγ₁)
    (isArchimedeanGenerator_claytonGen hn (hγ₁.trans_le hγ₁₂))
    hα hβ hαβ
    (fun i x ↦ by
      rw [← phrLaw_expMeasure_one (α i) (hα i), cdf_phrLaw (α i) (hα i)])
    (fun i x ↦ by
      rw [← phrLaw_expMeasure_one (β i) (hβ i), cdf_phrLaw (β i) (hβ i)])
    (fun x ↦ monotoneOn_phrTransform
      ⟨cdf_nonneg (ProbabilityTheory.expMeasure 1) x,
        cdf_le_one (ProbabilityTheory.expMeasure 1) x⟩)
    (claytonGen_superadditive_of_le hγ₁ hγ₁₂)

private lemma monotoneOn_parallelV_clayton_phr_exp {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    MonotoneOn
      (parallelV (claytonGen γ) phrTransform
        (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)) x)
      (Ioi (0 : ℝ)) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  rw [parallelV_clayton_phr_exp hγ hx (mem_Ioi.mp hβ₁),
    parallelV_clayton_phr_exp hγ hx (mem_Ioi.mp hβ₂)]
  have hexp_le : Real.exp (-β₂ * x) ≤ Real.exp (-β₁ * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1_pos : 0 < 1 - Real.exp (-β₁ * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mem_Ioi.mp hβ₁]))
  have h2_pos : 0 < 1 - Real.exp (-β₂ * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mem_Ioi.mp hβ₂]))
  have hpow_le : (1 - Real.exp (-β₁ * x)) ^ (1 + γ) ≤ (1 - Real.exp (-β₂ * x)) ^ (1 + γ) :=
    Real.rpow_le_rpow h1_pos.le (by linarith) (by linarith)
  have hfrac : Real.exp (-β₂ * x) / (1 - Real.exp (-β₂ * x)) ^ (1 + γ) ≤
      Real.exp (-β₁ * x) / (1 - Real.exp (-β₁ * x)) ^ (1 + γ) := by
    calc
      Real.exp (-β₂ * x) / (1 - Real.exp (-β₂ * x)) ^ (1 + γ)
          ≤ Real.exp (-β₁ * x) / (1 - Real.exp (-β₂ * x)) ^ (1 + γ) :=
        div_le_div_of_nonneg_right hexp_le (Real.rpow_pos_of_pos h2_pos (1 + γ)).le
      _ ≤ Real.exp (-β₁ * x) / (1 - Real.exp (-β₁ * x)) ^ (1 + γ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le
          (Real.rpow_pos_of_pos h1_pos (1 + γ)) hpow_le
  have hmul : -x * (Real.exp (-β₁ * x) / (1 - Real.exp (-β₁ * x)) ^ (1 + γ)) ≤
      -x * (Real.exp (-β₂ * x) / (1 - Real.exp (-β₂ * x)) ^ (1 + γ)) := by
    nlinarith
  simpa only [mul_div_assoc] using hmul

/-- **Example (`ex:exp`, `general.tex:95-102`)**: for heterogeneous exponential lifetimes
`X_i ~ Exp(α_i)` and `Y_i ~ Exp(β_i)` coupled by Clayton copulas with parameters `0 < γ₁ ≤ γ₂`,
majorization `β ≺ α` (`α ⪰^m β`) implies `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem parallel_clayton_exp_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hn : 2 ≤ n) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (claytonGen γ₂)
        (isArchimedeanGenerator_claytonGen hn (hγ₁.trans_le hγ₁₂))
        (fun i ↦ ProbabilityTheory.expMeasure (β i)))
      (parallelSystemLaw (claytonGen γ₁)
        (isArchimedeanGenerator_claytonGen hn hγ₁)
        (fun i ↦ ProbabilityTheory.expMeasure (α i))) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
  refine parallel_stochDom_of_majorizedBy
    (isArchimedeanGenerator_claytonGen hn hγ₁)
    (isArchimedeanGenerator_claytonGen hn hγ₂)
    (d := 3) (by omega)
    (isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi (by omega)
      (isContinuousCompletelyMonotoneOnIoi_claytonGen hγ₂).isCompletelyMonotoneOnIoi)
    (claytonGen_superadditive_of_le hγ₁ hγ₁₂)
    (convex_Ioi (0 : ℝ)) hα hβ hmaj
    (fun i x ↦ by
      rw [← phrLaw_expMeasure_one (α i) (hα i), cdf_phrLaw (α i) (hα i)])
    (fun i x ↦ by
      rw [← phrLaw_expMeasure_one (β i) (hβ i), cdf_phrLaw (β i) (hβ i)])
    (fun x ↦ ?_)
  by_cases hx : x ≤ 0
  · refine Or.inl fun a _ ↦ phrTransform_zero ?_
    rw [cdf_expMeasure_one]
    split_ifs with hx0
    · have hxeq : x = 0 := le_antisymm hx hx0
      simp [hxeq]
    · rfl
  · push Not at hx
    have hF_mem : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x ∈ Ioo (0 : ℝ) 1 := by
      rw [cdf_expMeasure_one, ite_eq_left hx.le]
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
        sub_lt_self 1 (Real.exp_pos _)⟩
    exact Or.inr (Or.inr
      ⟨fun a ha ↦ phrTransform_mem_Ioo (mem_Ioi.mp ha) hF_mem,
       fun a _ ↦ (hasDerivAt_phrTransform hF_mem a).differentiableAt,
       monotoneOn_parallelV_clayton_phr_exp hγ₂ hx⟩)

end ExponentialClaytonExample

/-! ### 5. Section 3.2: Stochastic Dominance Between Series Systems -/

section SeriesSystems

/-- **Coordinatewise stochastic ordering for series systems, part 1 (`thm:main0min`,
`general.tex:167`)**: if `α i ≤ β i` for every `i`, `T` is nonincreasing in its first argument on
`A`, and `ψ₂⁻¹ ∘ ψ₁` is super-additive on `[0, ∞)`, then `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem series_stochDom_of_le_of_antitone {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    {μX μY : Fin n → Measure ℝ} {A : Set ℝ} {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    {α β : Fin n → ℝ} (hα : ∀ i, α i ∈ A) (hβ : ∀ i, β i ∈ A) (hαβ : ∀ i, α i ≤ β i)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hT : ∀ x, AntitoneOn (fun a ↦ T a F x) A)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μX) (seriesSystemLaw ψ₂ hψ₂ μY) := by
  rw [isStochasticallyDominated_iff_survival_le]
  intro x
  rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
  have hcop := MultivariateCopula.ofArchimedean_le_of_superadditive hψ₁ hψ₂ hsup
  let sX : Fin n → unitInterval := fun i ↦
    ⟨1 - ProbabilityTheory.cdf (μX i) x,
      sub_nonneg.mpr (cdf_le_one (μX i) x), sub_le_self 1 (cdf_nonneg (μX i) x)⟩
  let sY : Fin n → unitInterval := fun i ↦
    ⟨1 - ProbabilityTheory.cdf (μY i) x,
      sub_nonneg.mpr (cdf_le_one (μY i) x), sub_le_self 1 (cdf_nonneg (μY i) x)⟩
  have hsXY : sX ≤ sY := fun i ↦ by
    change 1 - ProbabilityTheory.cdf (μX i) x ≤ 1 - ProbabilityTheory.cdf (μY i) x
    rw [hμX i x, hμY i x]
    exact sub_le_sub_left (hT x (hα i) (hβ i) (hαβ i)) 1
  exact (hcop sX).trans ((MultivariateCopula.ofArchimedean n ψ₂ hψ₂).mono hsXY)

/-- **Coordinatewise stochastic ordering for series systems, part 2 (`thm:main0min`,
`general.tex:169`)**: if `α i ≤ β i` for every `i`, `T` is nondecreasing in its first argument on
`A`, and `ψ₁⁻¹ ∘ ψ₂` is super-additive on `[0, ∞)`, then `Y_{1:n}(β) ≤_{st} X_{1:n}(α)`. -/
theorem series_stochDom_of_le_of_monotone {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    {μX μY : Fin n → Measure ℝ} {A : Set ℝ} {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    {α β : Fin n → ℝ} (hα : ∀ i, α i ∈ A) (hβ : ∀ i, β i ∈ A) (hαβ : ∀ i, α i ≤ β i)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hT : ∀ x, MonotoneOn (fun a ↦ T a F x) A)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₁ ∘ ψ₂)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₂ hψ₂ μY) (seriesSystemLaw ψ₁ hψ₁ μX) := by
  rw [isStochasticallyDominated_iff_survival_le]
  intro x
  rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
  have hcop := MultivariateCopula.ofArchimedean_le_of_superadditive hψ₂ hψ₁ hsup
  let sX : Fin n → unitInterval := fun i ↦
    ⟨1 - ProbabilityTheory.cdf (μX i) x,
      sub_nonneg.mpr (cdf_le_one (μX i) x), sub_le_self 1 (cdf_nonneg (μX i) x)⟩
  let sY : Fin n → unitInterval := fun i ↦
    ⟨1 - ProbabilityTheory.cdf (μY i) x,
      sub_nonneg.mpr (cdf_le_one (μY i) x), sub_le_self 1 (cdf_nonneg (μY i) x)⟩
  have hsYX : sY ≤ sX := fun i ↦ by
    change 1 - ProbabilityTheory.cdf (μY i) x ≤ 1 - ProbabilityTheory.cdf (μX i) x
    rw [hμY i x, hμX i x]
    exact sub_le_sub_left (hT x (hα i) (hβ i) (hαβ i)) 1
  exact (hcop sY).trans ((MultivariateCopula.ofArchimedean n ψ₁ hψ₁).mono hsYX)

/-- Same-copula series majorization comparison (`thm:main1min` with `ψ₁ = ψ₂ = ψ`,
`general.tex:176-184`): when `ψ` is `d`-monotone (`3 ≤ d`), `V̄` is nonincreasing on `J`, and
`α ≺ β` (`β ⪰^m α`), we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem series_stochDom_of_majorizedBy_same {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy α β)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        AntitoneOn (seriesV ψ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ hψ μX) (seriesSystemLaw ψ hψ μY) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  rw [isStochasticallyDominated_iff_survival_le]
  intro x
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hV⟩
  · rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
    have h0X : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μX i) x,
        sub_nonneg.mpr (cdf_le_one (μX i) x), sub_le_self 1 (cdf_nonneg (μX i) x)⟩) =
        (0 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μX i) x = 0
      rw [hμX i x]
      exact h0 (α i) (hα i)
    have h0Y : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μY i) x,
        sub_nonneg.mpr (cdf_le_one (μY i) x), sub_le_self 1 (cdf_nonneg (μY i) x)⟩) =
        (0 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μY i) x = 0
      rw [hμY i x]
      exact h0 (β i) (hβ i)
    rw [h0X, h0Y, MultivariateCopula.map_zero]
  · rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
    have h1X : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μX i) x,
        sub_nonneg.mpr (cdf_le_one (μX i) x), sub_le_self 1 (cdf_nonneg (μX i) x)⟩) =
        (1 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μX i) x = 1
      rw [hμX i x]
      exact h1 (α i) (hα i)
    have h1Y : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μY i) x,
        sub_nonneg.mpr (cdf_le_one (μY i) x), sub_le_self 1 (cdf_nonneg (μY i) x)⟩) =
        (1 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μY i) x = 1
      rw [hμY i x]
      exact h1 (β i) (hβ i)
    rw [h1X, h1Y, MultivariateCopula.map_one]
  · have hltX : ∀ i, ProbabilityTheory.cdf (μX i) x < 1 := fun i ↦ by
      rw [hμX i x]
      linarith [(hmem (α i) (hα i)).1]
    have hltY : ∀ i, ProbabilityTheory.cdf (μY i) x < 1 := fun i ↦ by
      rw [hμY i x]
      linarith [(hmem (β i) (hβ i)).1]
    rw [survival_seriesSystemLaw_of_lt_one ψ hψ μX hltX,
      survival_seriesSystemLaw_of_lt_one ψ hψ μY hltY]
    simp_rw [hμX _ x, hμY _ x]
    have hg_diff : ∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ 1 - T b F x) a := fun a ha ↦
      (differentiableAt_const (1 : ℝ)).sub (hdiff a ha)
    have hsc := isSchurConvexOn_archimedeanSum (n := n) hψ_gen_d hd hJ hmem hg_diff hV
    exact (isSchurConvexOn_def _ _).mp hsc (fun i _ ↦ hα i) (fun i _ ↦ hβ i) hmaj

/-- Positive-support generalization of `series_stochDom_of_majorizedBy` (`thm:main1min`),
accommodating non-strict `d`-monotone generators such as negative-parameter Clayton: requiring
super-additivity of `ψ₂⁻¹ ∘ ψ₁` only on `{x, y ≥ 0 | 0 < ψ₁ (x + y)}` suffices to conclude
`X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem series_stochDom_of_majorizedBy_on_pos {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₁_d : IsDMonotoneOn d (Ioi 0) ψ₁)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < ψ₁ (x + y) →
      archimedeanInv ψ₂ (ψ₁ x) + archimedeanInv ψ₂ (ψ₁ y) ≤ archimedeanInv ψ₂ (ψ₁ (x + y)))
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy α β)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        AntitoneOn (seriesV ψ₁ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μX) (seriesSystemLaw ψ₂ hψ₂ μY) := by
  have hstep1 : ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μX) (seriesSystemLaw ψ₁ hψ₁ μY) :=
    series_stochDom_of_majorizedBy_same hψ₁ hd hψ₁_d hJ hα hβ hmaj hμX hμY hreg
  have hstep2 : ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μY) (seriesSystemLaw ψ₂ hψ₂ μY) := by
    rw [isStochasticallyDominated_iff_survival_le]
    intro x
    rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
    exact MultivariateCopula.ofArchimedean_le_of_superadditive_on_pos hψ₁ hψ₂ hsup _
  exact hstep1.trans hstep2

/-- **Majorization stochastic dominance for series systems (`thm:main1min`,
`general.tex:176-184`)**: if `ψ₂⁻¹ ∘ ψ₁` is super-additive on `[0, ∞)`, `ψ₁` is `d`-monotone with
`3 ≤ d`, `α ≺ β` (`β ⪰^m α`), and `V̄` is nonincreasing on `J`, then
`X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem series_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₁_d : IsDMonotoneOn d (Ioi 0) ψ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy α β)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        AntitoneOn (seriesV ψ₁ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μX) (seriesSystemLaw ψ₂ hψ₂ μY) :=
  series_stochDom_of_majorizedBy_on_pos hψ₁ hψ₂ hd hψ₁_d
    (fun _ _ hx hy _ ↦ isSuperadditiveOnIci_iff.mp hsup hx hy) hJ hα hβ hmaj hμX hμY hreg

/-- Same-copula Schur-concave dual of `thm:main1min`: when `ψ` is `d`-monotone (`3 ≤ d`), `V̄` is
nondecreasing on `J`, and `β ≺ α` (`α ⪰^m β`), we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem series_stochDom_of_majorizedBy_monotone_V_same {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (seriesV ψ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ hψ μX) (seriesSystemLaw ψ hψ μY) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  rw [isStochasticallyDominated_iff_survival_le]
  intro x
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hV⟩
  · rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
    have h0X : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μX i) x,
        sub_nonneg.mpr (cdf_le_one (μX i) x), sub_le_self 1 (cdf_nonneg (μX i) x)⟩) =
        (0 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μX i) x = 0
      rw [hμX i x]
      exact h0 (α i) (hα i)
    have h0Y : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μY i) x,
        sub_nonneg.mpr (cdf_le_one (μY i) x), sub_le_self 1 (cdf_nonneg (μY i) x)⟩) =
        (0 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μY i) x = 0
      rw [hμY i x]
      exact h0 (β i) (hβ i)
    rw [h0X, h0Y, MultivariateCopula.map_zero]
  · rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
    have h1X : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μX i) x,
        sub_nonneg.mpr (cdf_le_one (μX i) x), sub_le_self 1 (cdf_nonneg (μX i) x)⟩) =
        (1 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μX i) x = 1
      rw [hμX i x]
      exact h1 (α i) (hα i)
    have h1Y : (fun i ↦ ⟨1 - ProbabilityTheory.cdf (μY i) x,
        sub_nonneg.mpr (cdf_le_one (μY i) x), sub_le_self 1 (cdf_nonneg (μY i) x)⟩) =
        (1 : Fin n → unitInterval) := by
      ext i
      change 1 - ProbabilityTheory.cdf (μY i) x = 1
      rw [hμY i x]
      exact h1 (β i) (hβ i)
    rw [h1X, h1Y, MultivariateCopula.map_one]
  · have hltX : ∀ i, ProbabilityTheory.cdf (μX i) x < 1 := fun i ↦ by
      rw [hμX i x]
      linarith [(hmem (α i) (hα i)).1]
    have hltY : ∀ i, ProbabilityTheory.cdf (μY i) x < 1 := fun i ↦ by
      rw [hμY i x]
      linarith [(hmem (β i) (hβ i)).1]
    rw [survival_seriesSystemLaw_of_lt_one ψ hψ μX hltX,
      survival_seriesSystemLaw_of_lt_one ψ hψ μY hltY]
    simp_rw [hμX _ x, hμY _ x]
    have hg_diff : ∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ 1 - T b F x) a := fun a ha ↦
      (differentiableAt_const (1 : ℝ)).sub (hdiff a ha)
    have hsc := isSchurConcaveOn_archimedeanSum (n := n) hψ_gen_d hd hJ hmem hg_diff hV
    exact isSchurConcaveOn_def.mp hsc (fun i _ ↦ hβ i) (fun i _ ↦ hα i) hmaj

/-- **Schur-concave majorization stochastic dominance for series systems**: if `ψ₂⁻¹ ∘ ψ₁` is
super-additive on `[0, ∞)`, `ψ₁` is `d`-monotone with `3 ≤ d`, `β ≺ α` (`α ⪰^m β`), and `V̄`
is nondecreasing on `J`, then `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem series_stochDom_of_majorizedBy_monotone_V {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₁_d : IsDMonotoneOn d (Ioi 0) ψ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (seriesV ψ₁ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μX) (seriesSystemLaw ψ₂ hψ₂ μY) := by
  have hstep1 : ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μX) (seriesSystemLaw ψ₁ hψ₁ μY) :=
    series_stochDom_of_majorizedBy_monotone_V_same hψ₁ hd hψ₁_d hJ hα hβ hmaj hμX hμY hreg
  have hstep2 : ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μY) (seriesSystemLaw ψ₂ hψ₂ μY) := by
    rw [isStochasticallyDominated_iff_survival_le]
    intro x
    rw [survival_seriesSystemLaw, survival_seriesSystemLaw]
    exact MultivariateCopula.ofArchimedean_le_of_superadditive hψ₁ hψ₂ hsup _
  exact hstep1.trans hstep2

/-- **Corollary in `V̄^*` form for series systems (`cor:main1min`, `general.tex:213-222`)**:
replacing antitonicity of `V̄` by antitonicity of `V̄^*` yields `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem series_stochDom_of_majorizedBy_VStar {n d : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hd : 3 ≤ d) (hψ₁_d : IsDMonotoneOn d (Ioi 0) ψ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy α β)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        AntitoneOn (seriesVStar ψ₁ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₁ hψ₁ μX) (seriesSystemLaw ψ₂ hψ₂ μY) := by
  have hψ₁_gen_d : IsArchimedeanGenerator d ψ₁ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ₁.continuousOn, hψ₁.map_zero, hψ₁.tendsto_atTop, hψ₁_d⟩
  refine series_stochDom_of_majorizedBy hψ₁ hψ₂ hd hψ₁_d hsup hJ hα hβ hmaj hμX hμY fun x ↦ ?_
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hVStar⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · refine Or.inr (Or.inr ⟨hmem, hdiff, fun a ha b hb hab ↦ ?_⟩)
    rw [← seriesVStar_eq_seriesV hψ₁_gen_d T F (hmem a ha),
      ← seriesVStar_eq_seriesV hψ₁_gen_d T F (hmem b hb)]
    exact hVStar ha hb hab

/-- Same-copula corollary in `V̄^*` form when `V̄^*` is nonincreasing on `J`. -/
theorem series_stochDom_of_majorizedBy_VStar_same {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy α β)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        AntitoneOn (seriesVStar ψ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ hψ μX) (seriesSystemLaw ψ hψ μY) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  refine series_stochDom_of_majorizedBy_same hψ hd hψ_d hJ hα hβ hmaj hμX hμY fun x ↦ ?_
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hVStar⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · refine Or.inr (Or.inr ⟨hmem, hdiff, fun a ha b hb hab ↦ ?_⟩)
    rw [← seriesVStar_eq_seriesV hψ_gen_d T F (hmem a ha),
      ← seriesVStar_eq_seriesV hψ_gen_d T F (hmem b hb)]
    exact hVStar ha hb hab

/-- Same-copula corollary in `V̄^*` form when `V̄^*` is nondecreasing on `J`. -/
theorem series_stochDom_of_majorizedBy_monotone_VStar_same {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {μX μY : Fin n → Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {F : ℝ → ℝ}
    {T : ℝ → (ℝ → ℝ) → ℝ → ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i, α i ∈ J) (hβ : ∀ i, β i ∈ J) (hmaj : TauCeti.MajorizedBy β α)
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμY : ∀ i x, ProbabilityTheory.cdf (μY i) x = T (β i) F x)
    (hreg : ∀ x : ℝ, (∀ a ∈ J, 1 - T a F x = 0) ∨ (∀ a ∈ J, 1 - T a F x = 1) ∨
      ((∀ a ∈ J, 1 - T a F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ J, DifferentiableAt ℝ (fun b ↦ T b F x) a) ∧
        MonotoneOn (seriesVStar ψ T F x) J)) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ hψ μX) (seriesSystemLaw ψ hψ μY) := by
  have hψ_gen_d : IsArchimedeanGenerator d ψ :=
    isArchimedeanGenerator_iff.mpr ⟨hψ.continuousOn, hψ.map_zero, hψ.tendsto_atTop, hψ_d⟩
  refine series_stochDom_of_majorizedBy_monotone_V_same hψ hd hψ_d hJ hα hβ hmaj hμX hμY fun x ↦ ?_
  rcases hreg x with h0 | h1 | ⟨hmem, hdiff, hVStar⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · refine Or.inr (Or.inr ⟨hmem, hdiff, fun a ha b hb hab ↦ ?_⟩)
    rw [← seriesVStar_eq_seriesV hψ_gen_d T F (hmem a ha),
      ← seriesVStar_eq_seriesV hψ_gen_d T F (hmem b hb)]
    exact hVStar ha hb hab

/-- **Repaired box-constrained simplex extremal comparison for series systems
(`general.tex:226-243`, decreasing `V̄^*` case)**: on `A_{a,b,c} = boxSimplexSet n a b c` with
`a < b` and `c ∈ [n a, n b)`, when `V̄^*` is nonincreasing on `J ⊇ [a, b]`, every
`α ∈ A_{a,b,c}` satisfies `X_{1:n}(ᾱ) ≤_{st} X_{1:n}(α) ≤_{st} X_{1:n}(α^*)` (repairing the
reversed inequality in the source statement). -/
theorem series_boxSimplex_extremal_of_antitone_VStar {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {a b c : ℝ} (hab : a < b) (hc : c ∈ Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {J : Set ℝ} (hJ : Convex ℝ J) (hsub : Icc a b ⊆ J)
    {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    {α : Fin n → ℝ} (hα : α ∈ boxSimplexSet n a b c)
    {μX μStar μBar : Fin n → Measure ℝ}
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμStar : ∀ i x, ProbabilityTheory.cdf (μStar i) x = T (boxSimplexExtreme n a b c i) F x)
    (hμBar : ∀ i x, ProbabilityTheory.cdf (μBar i) x = T (boxSimplexCenter n c i) F x)
    (hreg : ∀ x : ℝ, (∀ u ∈ J, 1 - T u F x = 0) ∨ (∀ u ∈ J, 1 - T u F x = 1) ∨
      ((∀ u ∈ J, 1 - T u F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ u ∈ J, DifferentiableAt ℝ (fun w ↦ T w F x) u) ∧
        AntitoneOn (seriesVStar ψ T F x) J)) :
    boxSimplexMidVal n a b c ∈ Ico a b ∧
      boxSimplexExtreme n a b c ∈ boxSimplexSet n a b c ∧
      boxSimplexCenter n c ∈ boxSimplexSet n a b c ∧
      ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw ψ hψ μBar) (seriesSystemLaw ψ hψ μX) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw ψ hψ μX) (seriesSystemLaw ψ hψ μStar) := by
  rcases boxSimplex_coords_mem hab hc hsub hα with ⟨hstar_mem, hbar_mem, hα_J, hstar_J, hbar_J⟩
  refine ⟨boxSimplexMidVal_mem_Ico hab hc, hstar_mem, hbar_mem, ?_, ?_⟩
  · exact series_stochDom_of_majorizedBy_VStar_same hψ hd hψ_d hJ hbar_J hα_J
      (majorizedBy_boxSimplexCenter hα) hμBar hμX hreg
  · exact series_stochDom_of_majorizedBy_VStar_same hψ hd hψ_d hJ hα_J hstar_J
      (majorizedBy_boxSimplexExtreme hab hc hα) hμX hμStar hreg

/-- **Box-constrained simplex extremal comparison for series systems (`general.tex:226-243`,
increasing `V̄^*` case)**: when `V̄^*` is nondecreasing on `J ⊇ [a, b]`, every `α ∈ A_{a,b,c}`
satisfies `X_{1:n}(α^*) ≤_{st} X_{1:n}(α) ≤_{st} X_{1:n}(ᾱ)`. -/
theorem series_boxSimplex_extremal_of_monotone_VStar {n d : ℕ} [NeZero n] {ψ : ℝ → ℝ}
    (hψ : IsArchimedeanGenerator n ψ) (hd : 3 ≤ d) (hψ_d : IsDMonotoneOn d (Ioi 0) ψ)
    {a b c : ℝ} (hab : a < b) (hc : c ∈ Ico ((n : ℝ) * a) ((n : ℝ) * b))
    {J : Set ℝ} (hJ : Convex ℝ J) (hsub : Icc a b ⊆ J)
    {F : ℝ → ℝ} {T : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    {α : Fin n → ℝ} (hα : α ∈ boxSimplexSet n a b c)
    {μX μStar μBar : Fin n → Measure ℝ}
    (hμX : ∀ i x, ProbabilityTheory.cdf (μX i) x = T (α i) F x)
    (hμStar : ∀ i x, ProbabilityTheory.cdf (μStar i) x = T (boxSimplexExtreme n a b c i) F x)
    (hμBar : ∀ i x, ProbabilityTheory.cdf (μBar i) x = T (boxSimplexCenter n c i) F x)
    (hreg : ∀ x : ℝ, (∀ u ∈ J, 1 - T u F x = 0) ∨ (∀ u ∈ J, 1 - T u F x = 1) ∨
      ((∀ u ∈ J, 1 - T u F x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ u ∈ J, DifferentiableAt ℝ (fun w ↦ T w F x) u) ∧
        MonotoneOn (seriesVStar ψ T F x) J)) :
    boxSimplexMidVal n a b c ∈ Ico a b ∧
      boxSimplexExtreme n a b c ∈ boxSimplexSet n a b c ∧
      boxSimplexCenter n c ∈ boxSimplexSet n a b c ∧
      ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw ψ hψ μStar) (seriesSystemLaw ψ hψ μX) ∧
      ProbabilityTheory.IsStochasticallyDominated
        (seriesSystemLaw ψ hψ μX) (seriesSystemLaw ψ hψ μBar) := by
  rcases boxSimplex_coords_mem hab hc hsub hα with ⟨hstar_mem, hbar_mem, hα_J, hstar_J, hbar_J⟩
  refine ⟨boxSimplexMidVal_mem_Ico hab hc, hstar_mem, hbar_mem, ?_, ?_⟩
  · exact series_stochDom_of_majorizedBy_monotone_VStar_same hψ hd hψ_d hJ hstar_J hα_J
      (majorizedBy_boxSimplexExtreme hab hc hα) hμStar hμX hreg
  · exact series_stochDom_of_majorizedBy_monotone_VStar_same hψ hd hψ_d hJ hα_J hbar_J
      (majorizedBy_boxSimplexCenter hα) hμX hμBar hreg

end SeriesSystems

end Papers.arxiv_2604_26026
