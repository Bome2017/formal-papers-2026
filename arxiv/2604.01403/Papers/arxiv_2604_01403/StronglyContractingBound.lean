module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01403.DeterministicContraction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp

/-!
# Sharpened Trajectory-Level Concentration for Strongly Contracting Systems

This module formalizes Section IV-B of
Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin Chen,
*Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
(`arXiv:2604.01403v1`):

1. **Subinterval discretization and sharpened probabilistic tube radius (`subintervalCount`,
   `subintervalIndex`, `subintervalStart`, `subintervalEnd`, `segmentDiffusionEnergy`,
   `stronglyContractingTubeRadius`)**:
   partitioning `[0, T]` into `N = max(1, ⌈T / Δt⌉)` subintervals of step size `Δt > 0` (matching
   `N = T / Δt` whenever `T = N Δt` with `N ≥ 1`, and extending to arbitrary `Δt > 0` per
   Footnote 2), with floor-clamped index `k = min(N - 1, ⌊t / Δt⌋)`, segment diffusion energy
   `Ψ_t^{Δt} = ∫_{t_k}^{t_{k+1}} σ̄_τ² exp(-2 ψ_τ) dτ`, and sharpened tube radius
   `r̄_{δ, t} = (√(exp(2 ψ_t) Ψ_t) + √(Ψ_t^{Δt})) √(ε₁ n + ε₂ log(2 N / δ))`.
2. **Sharpened trajectory concentration for strongly contracting systems
   (`stronglyContracting_trajectory_bound`, `stronglyContracting_trajectory_bound_divisible`)**:
   combining `singleTime_concentration_bound` at grid anchors `t_k`, deterministic contraction
   `\label{eq: xt'-xt}`, and `reanchored_segment_concentration_bound` on `[t_k, t_{k+1}]` with a
   `2 N`-event union bound yields `P(∀ t ≤ T, ‖X_t - x_t‖_{M_t} ≤ r̄_{δ, t}) ≥ 1 - δ`.
3. **Genuine Wiener-space counterexamples for the two statement repairs
   (`stronglyContracting_literal_unrounded_ratio_counterexample`,
   `stronglyContracting_literal_ceil_index_counterexample`)**:
   proving on canonical product Wiener space that (a) replacing `2 N / δ` (`N = max(1, ⌈T / Δt⌉)`)
   by the unrounded ratio `2 T / (δ Δt)` fails when `Δt > 0` exceeds `2 T / δ`, and (b) replacing
   the floor-clamped subinterval index `k = min(N - 1, ⌊t / Δt⌋)` by the ceiling `k = ⌈t / Δt⌉`
   fails even when `N = T / Δt = 2 ∈ ℕ`.

## Main declarations

* `Papers.arxiv_2604_01403.subintervalCount`,
  `Papers.arxiv_2604_01403.subintervalIndex`,
  `Papers.arxiv_2604_01403.subintervalStart`,
  `Papers.arxiv_2604_01403.subintervalEnd`,
  `Papers.arxiv_2604_01403.segmentDiffusionEnergy`,
  `Papers.arxiv_2604_01403.stronglyContractingTubeRadius`.
* `Papers.arxiv_2604_01403.stronglyContracting_trajectory_bound`,
  `Papers.arxiv_2604_01403.stronglyContracting_trajectory_bound_divisible`.
* `Papers.arxiv_2604_01403.stronglyContracting_literal_unrounded_ratio_counterexample`,
  `Papers.arxiv_2604_01403.stronglyContracting_literal_ceil_index_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  Section IV-B, Theorem 3 (`\label{thm: traj c<0}`, lines 324–381).

## Formalization Notes

* In `main.tex` Theorem 3 (`\label{thm: traj c<0}`, line 328), the statement writes
  `k = \lceil t / \Delta t \rceil` whereas the proof (line 349) places `t` in the `k`-th segment
  `[k \Delta t, (k + 1) \Delta t]` for `k = 0, \dots, N - 1` (i.e.,
  `k = \min(N - 1, \lfloor t / \Delta t \rfloor)`).
  `stronglyContracting_literal_ceil_index_counterexample` proves that literal
  `k = \lceil t / \Delta t \rceil` violates the claimed `1 - \delta` bound even when
  `T / \Delta t = 2 \in \mathbb{N}`.
* In `main.tex` Theorem 3 (`\label{eq: r traj c<0}`, line 331, and Footnote 2, line 340), the
  statement allows arbitrary `\Delta t > 0` while writing `\log(2 T / (\delta \Delta t))` in place
  of the proof's union-bound count `\log(2 N / \delta)` (`N = \max(1, \lceil T / \Delta t \rceil)`).
  `stronglyContracting_literal_unrounded_ratio_counterexample` proves that literal
  `2 T / (\delta \Delta t)` violates the claimed `1 - \delta` bound at `\Delta t = 16 / 3 > 0`
  (`T = 1, \delta = 1/2, \varepsilon = 1/2, n = 2`, where `2 T / (\delta \Delta t) = 3 / 4 > 0`
  and the radicand equals `0`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal Topology

namespace Papers.arxiv_2604_01403

/-! ### 1. Subinterval Discretization and Sharpened Tube Radius -/

/-- Number of discretization subintervals `N = max(1, ⌈T / Δt⌉₊)` covering `[0, T]` with step size
`Δt > 0`. -/
def subintervalCount (T Δt : ℝ) : ℕ :=
  max 1 ⌈T / Δt⌉₊

/-- Definitional unfolding of `subintervalCount`. -/
lemma subintervalCount_def (T Δt : ℝ) :
    subintervalCount T Δt = max 1 ⌈T / Δt⌉₊ := by
  rfl

/-- At least one subinterval is always present: `1 ≤ subintervalCount T Δt`. -/
lemma one_le_subintervalCount (T Δt : ℝ) : 1 ≤ subintervalCount T Δt :=
  le_max_left 1 _

/-- Strict positivity `0 < subintervalCount T Δt`. -/
lemma subintervalCount_pos (T Δt : ℝ) : 0 < subintervalCount T Δt :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_subintervalCount T Δt)

/-- Floor-clamped subinterval index `k = min(N - 1, ⌊t / Δt⌋₊) ∈ {0, ..., N - 1}`. -/
def subintervalIndex (T Δt t : ℝ) : ℕ :=
  min (subintervalCount T Δt - 1) ⌊t / Δt⌋₊

/-- Definitional unfolding of `subintervalIndex`. -/
lemma subintervalIndex_def (T Δt t : ℝ) :
    subintervalIndex T Δt t = min (subintervalCount T Δt - 1) ⌊t / Δt⌋₊ := by
  rfl

/-- Every `subintervalIndex` is strictly less than `subintervalCount`. -/
lemma subintervalIndex_lt (T Δt t : ℝ) :
    subintervalIndex T Δt t < subintervalCount T Δt := by
  rw [subintervalIndex_def]
  have hpos := subintervalCount_pos T Δt
  exact (min_le_left _ _).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)

/-- Left endpoint `t_k = min(T, k Δt)` of the subinterval containing `t`. -/
def subintervalStart (T Δt t : ℝ) : ℝ :=
  min T ((subintervalIndex T Δt t : ℝ) * Δt)

/-- Definitional unfolding of `subintervalStart`. -/
lemma subintervalStart_def (T Δt t : ℝ) :
    subintervalStart T Δt t = min T ((subintervalIndex T Δt t : ℝ) * Δt) := by
  rfl

/-- Right endpoint `t_{k+1} = min(T, (k + 1) Δt)` of the subinterval containing `t`. -/
def subintervalEnd (T Δt t : ℝ) : ℝ :=
  min T (((subintervalIndex T Δt t + 1 : ℕ) : ℝ) * Δt)

/-- Definitional unfolding of `subintervalEnd`. -/
lemma subintervalEnd_def (T Δt t : ℝ) :
    subintervalEnd T Δt t = min T (((subintervalIndex T Δt t + 1 : ℕ) : ℝ) * Δt) := by
  rfl

/-- Segment scaled diffusion energy `Ψ_t^{Δt} = ∫_{t_k}^{t_{k+1}} σ̄_τ² exp(-2 ψ_τ) dτ`. -/
def segmentDiffusionEnergy {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (Δt T t : ℝ) : ℝ :=
  ∫ τ in (subintervalStart T Δt t)..(subintervalEnd T Δt t),
    effectiveDiffusionBound M σ τ ^ 2 * Real.exp (-2 * cumulativeContractionRate c τ)

/-- Definitional unfolding of `segmentDiffusionEnergy`. -/
lemma segmentDiffusionEnergy_def {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (Δt T t : ℝ) :
    segmentDiffusionEnergy M σ c Δt T t =
      ∫ τ in (subintervalStart T Δt t)..(subintervalEnd T Δt t),
        effectiveDiffusionBound M σ τ ^ 2 * Real.exp (-2 * cumulativeContractionRate c τ) := by
  rfl

/-- Sharpened probabilistic tube radius for strongly contracting systems:
`r̄_{δ, t} = (√(exp(2 ψ_t) Ψ_t) + √(Ψ_t^{Δt})) √(ε₁ n + ε₂ log(2 N / δ))` with
`N = subintervalCount T Δt`. -/
def stronglyContractingTubeRadius {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (δ ε Δt T t : ℝ) : ℝ :=
  (Real.sqrt (Real.exp (2 * cumulativeContractionRate c t) * scaledDiffusionEnergy M σ c t) +
      Real.sqrt (segmentDiffusionEnergy M σ c Δt T t)) *
    Real.sqrt (epsOne ε * (n : ℝ) +
      epsTwo ε * Real.log (2 * (subintervalCount T Δt : ℝ) / δ))

/-- Definitional unfolding of `stronglyContractingTubeRadius`. -/
lemma stronglyContractingTubeRadius_def {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (δ ε Δt T t : ℝ) :
    stronglyContractingTubeRadius M σ c δ ε Δt T t =
      (Real.sqrt (Real.exp (2 * cumulativeContractionRate c t) * scaledDiffusionEnergy M σ c t) +
          Real.sqrt (segmentDiffusionEnergy M σ c Δt T t)) *
        Real.sqrt (epsOne ε * (n : ℝ) +
          epsTwo ε * Real.log (2 * (subintervalCount T Δt : ℝ) / δ)) := by
  rfl

section SubintervalLemmas

/-- Every `t ∈ [0, T]` lies in `[subintervalStart T Δt t, subintervalEnd T Δt t] ⊆ [0, T]`. -/
lemma subinterval_bounds {T Δt t : ℝ} (hΔt : 0 < Δt) (ht : t ∈ Set.Icc 0 T) :
    0 ≤ subintervalStart T Δt t ∧
      subintervalStart T Δt t ≤ t ∧
      t ≤ subintervalEnd T Δt t ∧
      subintervalEnd T Δt t ≤ T := by
  have hT_nn : 0 ≤ T := ht.1.trans ht.2
  rw [subintervalStart_def, subintervalEnd_def]
  refine ⟨le_min hT_nn (by positivity), ?_, ?_, min_le_left _ _⟩
  · by_cases hle : subintervalCount T Δt - 1 ≤ ⌊t / Δt⌋₊
    · have hk : subintervalIndex T Δt t = subintervalCount T Δt - 1 := by
        rw [subintervalIndex_def, min_eq_left hle]
      rw [hk]
      have hcast : ((subintervalCount T Δt - 1 : ℕ) : ℝ) ≤ (⌊t / Δt⌋₊ : ℝ) := by
        exact_mod_cast hle
      have hfloor : ((subintervalCount T Δt - 1 : ℕ) : ℝ) ≤ t / Δt :=
        hcast.trans (Nat.floor_le (div_nonneg ht.1 hΔt.le))
      exact (min_le_right _ _).trans ((le_div_iff₀ hΔt).mp hfloor)
    · have hk : subintervalIndex T Δt t = ⌊t / Δt⌋₊ := by
        rw [subintervalIndex_def, min_eq_right (le_of_not_ge hle)]
      rw [hk]
      exact (min_le_right _ _).trans
        ((le_div_iff₀ hΔt).mp (Nat.floor_le (div_nonneg ht.1 hΔt.le)))
  · refine le_min ht.2 ?_
    by_cases hlt_T : t < T
    · have hfloor_lt : ⌊t / Δt⌋₊ < subintervalCount T Δt := by
        have h1 : (⌊t / Δt⌋₊ : ℝ) < (subintervalCount T Δt : ℝ) := by
          calc (⌊t / Δt⌋₊ : ℝ) ≤ t / Δt := Nat.floor_le (div_nonneg ht.1 hΔt.le)
            _ < T / Δt := div_lt_div_of_pos_right hlt_T hΔt
            _ ≤ (⌈T / Δt⌉₊ : ℝ) := Nat.le_ceil _
            _ ≤ (subintervalCount T Δt : ℝ) := by
              rw [subintervalCount_def]
              exact_mod_cast le_max_right 1 ⌈T / Δt⌉₊
        exact_mod_cast h1
      have hfloor_le : ⌊t / Δt⌋₊ ≤ subintervalCount T Δt - 1 :=
        Nat.le_sub_one_of_lt hfloor_lt
      have hk : subintervalIndex T Δt t = ⌊t / Δt⌋₊ := by
        rw [subintervalIndex_def, min_eq_right hfloor_le]
      rw [hk]
      have hlt_succ : t < ((⌊t / Δt⌋₊ : ℝ) + 1) * Δt :=
        (div_lt_iff₀ hΔt).mp (Nat.lt_floor_add_one (t / Δt))
      exact hlt_succ.le.trans_eq (by push_cast; ring)
    · have ht_eq : t = T := le_antisymm ht.2 (le_of_not_gt hlt_T)
      subst ht_eq
      rcases hT_nn.eq_or_lt with rfl | hT_pos
      · positivity
      · have hceil_pos : 1 ≤ ⌈t / Δt⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hT_pos hΔt)).ne'
        have hcount_eq : subintervalCount t Δt = ⌈t / Δt⌉₊ := by
          rw [subintervalCount_def, max_eq_right hceil_pos]
        have hpred_lt : ((subintervalCount t Δt - 1 : ℕ) : ℝ) < t / Δt := by
          rw [hcount_eq]
          exact Nat.lt_ceil.mp (Nat.sub_lt hceil_pos Nat.zero_lt_one)
        have hpred_le_floor : subintervalCount t Δt - 1 ≤ ⌊t / Δt⌋₊ :=
          Nat.le_floor hpred_lt.le
        have hk : subintervalIndex t Δt t = subintervalCount t Δt - 1 := by
          rw [subintervalIndex_def, min_eq_left hpred_le_floor]
        rw [hk, Nat.sub_add_cancel (one_le_subintervalCount t Δt), hcount_eq]
        exact (div_le_iff₀ hΔt).mp (Nat.le_ceil (t / Δt))

/-- When `T = N * Δt` with `1 ≤ N` and `Δt > 0`, `subintervalCount T Δt = N`. -/
lemma subintervalCount_of_mul {N : ℕ} (hN : 1 ≤ N) {Δt : ℝ} (hΔt : 0 < Δt) :
    subintervalCount ((N : ℝ) * Δt) Δt = N := by
  rw [subintervalCount_def, mul_div_cancel_right₀ (N : ℝ) hΔt.ne', Nat.ceil_natCast,
    max_eq_right hN]

/-- When `T = N * Δt` with `1 ≤ N` and `Δt > 0`, `subintervalStart T Δt t = k * Δt` and
`subintervalEnd T Δt t = (k + 1) * Δt`. -/
lemma subintervalStart_end_of_mul {N : ℕ} (hN : 1 ≤ N) {Δt : ℝ} (hΔt : 0 < Δt) (t : ℝ) :
    subintervalStart ((N : ℝ) * Δt) Δt t =
      (subintervalIndex ((N : ℝ) * Δt) Δt t : ℝ) * Δt ∧
    subintervalEnd ((N : ℝ) * Δt) Δt t =
      ((subintervalIndex ((N : ℝ) * Δt) Δt t + 1 : ℕ) : ℝ) * Δt := by
  have hlt := subintervalIndex_lt ((N : ℝ) * Δt) Δt t
  rw [subintervalCount_of_mul hN hΔt] at hlt
  have hle_succ : subintervalIndex ((N : ℝ) * Δt) Δt t + 1 ≤ N := hlt
  have hle_k : (subintervalIndex ((N : ℝ) * Δt) Δt t : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hlt.le
  have hle_k1 : ((subintervalIndex ((N : ℝ) * Δt) Δt t + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hle_succ
  rw [subintervalStart_def, subintervalEnd_def]
  exact ⟨min_eq_right (mul_le_mul_of_nonneg_right hle_k hΔt.le),
    min_eq_right (mul_le_mul_of_nonneg_right hle_k1 hΔt.le)⟩

end SubintervalLemmas

/-! ### 2. Sharpened Trajectory-Level Concentration Bound -/

section Theorem3Helpers

private lemma weightedNorm_sub_triangle {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (u v w : EuclideanSpace ℝ (Fin n)) :
    A.weightedNorm (u - w) ≤ A.weightedNorm (u - v) + A.weightedNorm (v - w) := by
  rw [hA.weightedNorm_eq_norm_sqrt, hA.weightedNorm_eq_norm_sqrt, hA.weightedNorm_eq_norm_sqrt]
  have hsub : (CFC.sqrt A).toEuclideanLin (u - w) =
      (CFC.sqrt A).toEuclideanLin (u - v) + (CFC.sqrt A).toEuclideanLin (v - w) := by
    rw [← map_add]
    congr 1
    abel
  rw [hsub]
  exact norm_add_le _ _

private lemma measurable_weightedNorm_sub_of_sm {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : Fin n → ℝ≥0 → Ω → ℝ}
    (hX_adap : ∀ i : Fin n, StronglyAdapted ℱ (X i))
    (A : Matrix (Fin n) (Fin n) ℝ) {y_fn : Ω → EuclideanSpace ℝ (Fin n)}
    (hy_sm : StronglyMeasurable y_fn) (t : ℝ≥0) :
    Measurable (fun ω ↦ A.weightedNorm (stateAt X t ω - y_fn ω)) := by
  have hsum_eq : (fun ω ↦ stateAt X t ω) =
      ∑ i : Fin n, fun ω ↦ X i t ω • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j
    simp [stateAt_apply, EuclideanSpace.single, Pi.single_apply]
  have hstate_sm : StronglyMeasurable (fun ω ↦ stateAt X t ω) := by
    rw [hsum_eq]
    exact Finset.univ.stronglyMeasurable_sum fun i _ ↦
      ((hX_adap i t).mono (ℱ.le t)).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hdiff_sm : StronglyMeasurable (fun ω ↦ stateAt X t ω - y_fn ω) :=
    hstate_sm.sub hy_sm
  let clmA : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hwn_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ A.weightedNorm v) := by
    have heq : (fun v : EuclideanSpace ℝ (Fin n) ↦ A.weightedNorm v) =
        fun v ↦ Real.sqrt ⟪v, clmA v⟫_ℝ := by
      ext v
      exact Matrix.weightedNorm_def A v
    rw [heq]
    exact Real.continuous_sqrt.comp (continuous_id.inner clmA.continuous)
  exact (hwn_cont.comp_stronglyMeasurable hdiff_sm).measurable

private lemma prob_compl_le_of_probReal_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hprob : IsProbabilityMeasure P) {S : Set Ω} (hS : MeasurableSet S) {η : ℝ}
    (hle : 1 - η ≤ P.real S) :
    P Sᶜ ≤ ENNReal.ofReal η := by
  have hsum : P S + P Sᶜ = 1 := by
    rw [measure_add_measure_compl hS, hprob.measure_univ]
  have hfin_S : P S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (Set.subset_univ S))
      (by rw [hprob.measure_univ]; exact ENNReal.one_lt_top)).ne
  have hfin_Sc : P Sᶜ ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (Set.subset_univ Sᶜ))
      (by rw [hprob.measure_univ]; exact ENNReal.one_lt_top)).ne
  have hreal_sum : P.real S + P.real Sᶜ = 1 := by
    rw [Measure.real_def, Measure.real_def, ← ENNReal.toReal_add hfin_S hfin_Sc, hsum,
      ENNReal.toReal_one]
  have hSc_le : P.real Sᶜ ≤ η := by linarith
  calc P Sᶜ = ENNReal.ofReal (P.real Sᶜ) := by
        rw [Measure.real_def, ENNReal.ofReal_toReal hfin_Sc]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hSc_le

private lemma continuousOn_weightedNorm_diff {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ≥0}
    (hM_cont : ContinuousOn M (Set.Icc (a : ℝ) (b : ℝ)))
    {X_ω : Fin n → ℝ≥0 → ℝ} (hX_cont : ∀ i : Fin n, Continuous (X_ω i))
    {y_ω : ℝ → EuclideanSpace ℝ (Fin n)} (hy_cont : ContinuousOn y_ω (Set.Icc (a : ℝ) (b : ℝ))) :
    ContinuousOn (fun t : ℝ≥0 ↦
      (M (t : ℝ)).weightedNorm
        ((WithLp.toLp 2 fun i : Fin n ↦ X_ω i t) - y_ω (t : ℝ))) (Set.Icc a b) := by
  have hcoe_maps : Set.MapsTo (fun t : ℝ≥0 ↦ (t : ℝ)) (Set.Icc a b) (Set.Icc (a : ℝ) (b : ℝ)) :=
    fun _ ht ↦ ⟨NNReal.coe_le_coe.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩
  have hvec_eq : (fun t : ℝ≥0 ↦ (WithLp.toLp 2 fun i : Fin n ↦ X_ω i t)) =
      fun t ↦ ∑ i : Fin n, X_ω i t • EuclideanSpace.single i (1 : ℝ) := by
    ext t j
    simp [EuclideanSpace.single, Pi.single_apply]
  have hvec_cont : Continuous (fun t : ℝ≥0 ↦ (WithLp.toLp 2 fun i : Fin n ↦ X_ω i t)) := by
    rw [hvec_eq]
    refine Finset.induction_on Finset.univ continuous_const fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]
    exact Continuous.add ((hX_cont i).smul continuous_const) ih
  have hdiff_cont : ContinuousOn
      (fun t : ℝ≥0 ↦ (WithLp.toLp 2 fun i : Fin n ↦ X_ω i t) - y_ω (t : ℝ)) (Set.Icc a b) :=
    hvec_cont.continuousOn.sub (hy_cont.comp NNReal.continuous_coe.continuousOn hcoe_maps)
  let clmMat : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext x i; simp [map_add]
        map_smul' := fun _ _ ↦ by ext x i; simp [map_smul] }
  have hM_clm : ContinuousOn (fun t : ℝ≥0 ↦ clmMat (M (t : ℝ))) (Set.Icc a b) :=
    clmMat.continuous.comp_continuousOn
      (hM_cont.comp NNReal.continuous_coe.continuousOn hcoe_maps)
  have heq : (fun t : ℝ≥0 ↦
      (M (t : ℝ)).weightedNorm ((WithLp.toLp 2 fun i : Fin n ↦ X_ω i t) - y_ω (t : ℝ))) =
      fun t ↦ Real.sqrt
        ⟪(WithLp.toLp 2 fun i : Fin n ↦ X_ω i t) - y_ω (t : ℝ),
          clmMat (M (t : ℝ)) ((WithLp.toLp 2 fun i : Fin n ↦ X_ω i t) - y_ω (t : ℝ))⟫_ℝ := by
    ext t
    exact Matrix.weightedNorm_def _ _
  rw [heq]
  exact Real.continuous_sqrt.comp_continuousOn
    (hdiff_cont.inner (hM_clm.clm_apply hdiff_cont))

end Theorem3Helpers

/-- Sharpened trajectory-level concentration bound for strongly contracting stochastic systems:
under `AssociatedTrajectories`, `HasUniformDiffusionBound`, and `IsStronglyContracting`, for any
`[NeZero n]`, `Δt > 0`, `δ ∈ (0, 1)`, and `ε ∈ (0, 1)`,
`P(∀ t ≤ T, ‖X_t - x_t‖_{M_t} ≤ stronglyContractingTubeRadius M σ c δ ε Δt T t) ≥ 1 - δ`. -/
theorem stronglyContracting_trajectory_bound {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories sde ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hstrong : IsStronglyContracting sde T c M Mdot Jf)
    {Δt : ℝ} (hΔt : 0 < Δt)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
      stronglyContractingTubeRadius (n := n) M σ c δ ε Δt (T : ℝ) (t : ℝ)} := by
  have hstrong_orig := hstrong
  rw [isStronglyContracting_iff] at hstrong
  rcases hstrong with ⟨hcon, _⟩
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hprob : IsProbabilityMeasure P :=
    (hassoc.ito_coord i₀).isFilteredIndepPreBrownian.isProbabilityMeasure
  have hne_top (S : Set Ω) : P S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (Set.subset_univ S))
      (by rw [hprob.measure_univ]; exact ENNReal.one_lt_top)).ne
  have hX_adap (i : Fin n) : StronglyAdapted ℱ (X i) :=
    (hassoc.ito_coord i).stronglyAdapted_X
  let N : ℕ := subintervalCount (T : ℝ) Δt
  have hN_one : 1 ≤ N := one_le_subintervalCount (T : ℝ) Δt
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (subintervalCount_pos (T : ℝ) Δt)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_one
  let δ' : ℝ := δ / (2 * (N : ℝ))
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := by
    have h2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hle : δ / (2 * (N : ℝ)) ≤ δ / 2 :=
      div_le_div_of_nonneg_left hδ0.le (by norm_num) h2N
    dsimp only [δ']
    linarith
  have hinv_δ' : 1 / δ' = 2 * (N : ℝ) / δ := by
    dsimp only [δ']
    field_simp [hδ0.ne', hN_pos_real.ne']
  let Kfac : ℝ := epsOne ε * (n : ℝ) + epsTwo ε * Real.log (2 * (N : ℝ) / δ)
  have hKfac_nn : 0 ≤ Kfac := by
    have h1 : 1 ≤ 2 * (N : ℝ) / δ := by
      rw [← hinv_δ']
      exact one_le_one_div hδ'0 hδ'1.le
    have hl : 0 ≤ Real.log (2 * (N : ℝ) / δ) := Real.log_nonneg h1
    have he1 := (epsOne_pos hε0 hε1).le
    have he2 := (epsTwo_pos hε0).le
    dsimp only [Kfac]
    positivity
  let aNN (k : Fin N) : ℝ≥0 := min T (Real.toNNReal (((k : ℕ) : ℝ) * Δt))
  let bNN (k : Fin N) : ℝ≥0 := min T (Real.toNNReal ((((k : ℕ) + 1 : ℕ) : ℝ) * Δt))
  have ha_le_b (k : Fin N) : aNN k ≤ bNN k := by
    refine min_le_min le_rfl (Real.toNNReal_mono ?_)
    have hk : ((k : ℕ) : ℝ) ≤ (((k : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k : ℕ)
    exact mul_le_mul_of_nonneg_right hk hΔt.le
  have hb_le_T (k : Fin N) : bNN k ≤ T := min_le_left _ _
  have ha_coe (k : Fin N) : (aNN k : ℝ) = min (T : ℝ) (((k : ℕ) : ℝ) * Δt) := by
    rw [NNReal.coe_min, Real.coe_toNNReal _ (by positivity)]
  have hb_coe (k : Fin N) : (bNN k : ℝ) = min (T : ℝ) ((((k : ℕ) + 1 : ℕ) : ℝ) * Δt) := by
    rw [NNReal.coe_min, Real.coe_toNNReal _ (by positivity)]
  have hseg_ex (k : Fin N) :=
    reanchored_segment_concentration_bound hassoc hg hstrong_orig (ha_le_b k) (hb_le_T k)
      hδ'0 hδ'1 hε0 hε1
  let yk (k : Fin N) : Ω → ℝ → EuclideanSpace ℝ (Fin n) := (hseg_ex k).choose
  have hyk_init (k : Fin N) : ∀ ω, yk k ω (aNN k : ℝ) = stateAt X (aNN k) ω :=
    (hseg_ex k).choose_spec.1
  have hyk_deriv (k : Fin N) : ∀ ω, ∀ t ∈ Set.Icc (aNN k : ℝ) (bNN k : ℝ),
      HasDerivAt (yk k ω) (sde.f t (yk k ω t) (sde.u t)) t :=
    (hseg_ex k).choose_spec.2.1
  have hyk_sm (k : Fin N) : ∀ t ∈ Set.Icc (aNN k : ℝ) (bNN k : ℝ),
      StronglyMeasurable (fun ω ↦ yk k ω t) :=
    (hseg_ex k).choose_spec.2.2.1
  have hyk_prob (k : Fin N) := (hseg_ex k).choose_spec.2.2.2
  have hae_cont : ∀ᵐ ω ∂P, ∀ i : Fin n, Continuous (fun t ↦ X i t ω) :=
    eventually_all.mpr fun i ↦ (hassoc.ito_coord i).ae_continuous_X
  obtain ⟨N_null, hN_null_sub, hN_null_meas, hN_null_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hae_cont)
  let Ak (k : Fin N) : Set Ω :=
    {ω | (M (aNN k : ℝ)).weightedNorm (stateAt X (aNN k) ω - x (aNN k : ℝ)) ≤
      singleTimeRadius (n := n) M σ c δ' ε (aNN k : ℝ)}
  have hAk_meas (k : Fin N) : MeasurableSet (Ak k) :=
    measurableSet_le
      (measurable_weightedNorm_sub_of_sm hX_adap (M (aNN k : ℝ)) stronglyMeasurable_const (aNN k))
      measurable_const
  have hAk_compl (k : Fin N) : P (Ak k)ᶜ ≤ ENNReal.ofReal δ' := by
    have hst := singleTime_concentration_bound hassoc hg hcon
      ((ha_le_b k).trans (hb_le_T k)) hδ'0 hδ'1 hε0 hε1
    rw [isSingleTimeConcentrationBound_iff] at hst
    exact prob_compl_le_of_probReal_ge hprob (hAk_meas k) hst
  let Rseg (k : Fin N) : ℝ :=
    Real.sqrt ((∫ τ in (aNN k : ℝ)..(bNN k : ℝ),
        effectiveDiffusionBound M σ τ ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c τ)) * Kfac)
  let Bpt (k : Fin N) (t : ℝ≥0) : Set Ω :=
    {ω | (M (t : ℝ)).weightedNorm (stateAt X t ω - yk k ω (t : ℝ)) ≤ Rseg k}
  have hBpt_meas (k : Fin N) {t : ℝ≥0} (ht : t ∈ Set.Icc (aNN k) (bNN k)) :
      MeasurableSet (Bpt k t) :=
    measurableSet_le
      (measurable_weightedNorm_sub_of_sm hX_adap (M (t : ℝ))
        (hyk_sm k (t : ℝ) ⟨NNReal.coe_le_coe.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩) t)
      measurable_const
  let Bk_rat (k : Fin N) : Set Ω :=
    Bpt k (aNN k) ∩ Bpt k (bNN k) ∩
      ⋂ (q : ℚ) (_ : aNN k ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ bNN k),
        Bpt k (Real.toNNReal q)
  have hBk_meas (k : Fin N) : MeasurableSet (Bk_rat k) := by
    refine ((hBpt_meas k ⟨le_rfl, ha_le_b k⟩).inter (hBpt_meas k ⟨ha_le_b k, le_rfl⟩)).inter ?_
    refine MeasurableSet.iInter fun q ↦ ?_
    by_cases hq : aNN k ≤ Real.toNNReal q ∧ Real.toNNReal q ≤ bNN k
    · simpa [hq] using hBpt_meas k hq
    · simp [hq]
  have hBk_compl (k : Fin N) : P (Bk_rat k)ᶜ ≤ ENNReal.ofReal δ' := by
    have hsub_rat : {ω | ∀ t : ℝ≥0, aNN k ≤ t → t ≤ bNN k →
        (M (t : ℝ)).weightedNorm (stateAt X t ω - yk k ω (t : ℝ)) ≤
          Real.sqrt ((∫ τ in (aNN k : ℝ)..(bNN k : ℝ),
              effectiveDiffusionBound M σ τ ^ 2 *
                Real.exp (-2 * cumulativeContractionRate c τ)) *
            (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ')))} ⊆ Bk_rat k := by
      intro ω hω
      have hR_eq : Real.sqrt ((∫ τ in (aNN k : ℝ)..(bNN k : ℝ),
            effectiveDiffusionBound M σ τ ^ 2 *
              Real.exp (-2 * cumulativeContractionRate c τ)) *
          (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ'))) = Rseg k := by
        dsimp only [Rseg, Kfac]
        rw [hinv_δ']
      refine ⟨⟨?_, ?_⟩, Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun hq ↦ ?_⟩
      · change (M (aNN k : ℝ)).weightedNorm (stateAt X (aNN k) ω - yk k ω (aNN k : ℝ)) ≤ Rseg k
        rw [← hR_eq]
        exact hω (aNN k) le_rfl (ha_le_b k)
      · change (M (bNN k : ℝ)).weightedNorm (stateAt X (bNN k) ω - yk k ω (bNN k : ℝ)) ≤ Rseg k
        rw [← hR_eq]
        exact hω (bNN k) (ha_le_b k) le_rfl
      · change (M (Real.toNNReal q : ℝ)).weightedNorm
            (stateAt X (Real.toNNReal q) ω - yk k ω (Real.toNNReal q : ℝ)) ≤ Rseg k
        rw [← hR_eq]
        exact hω (Real.toNNReal q) hq.1 hq.2
    have hprob_ge : 1 - δ' ≤ P.real (Bk_rat k) :=
      (hyk_prob k).trans (measureReal_mono (h₂ := hne_top _) hsub_rat)
    exact prob_compl_le_of_probReal_ge hprob (hBk_meas k) hprob_ge
  have hBk_dense (k : Fin N) {ω : Ω} (hω_cont : ω ∈ N_nullᶜ) (hω_rat : ω ∈ Bk_rat k)
      {t : ℝ≥0} (ht : t ∈ Set.Icc (aNN k) (bNN k)) :
      (M (t : ℝ)).weightedNorm (stateAt X t ω - yk k ω (t : ℝ)) ≤ Rseg k := by
    rcases eq_or_lt_of_le ht.1 with rfl | ha_lt
    · exact hω_rat.1.1
    · rcases eq_or_lt_of_le ht.2 with rfl | hb_lt
      · exact hω_rat.1.2
      · have hcont_X : ∀ i : Fin n, Continuous (fun s ↦ X i s ω) := by
          by_contra hnc
          exact hω_cont (hN_null_sub hnc)
        have hM_sub : Set.Icc (aNN k : ℝ) (bNN k : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
          fun r hr ↦ ⟨(aNN k).coe_nonneg.trans hr.1,
            hr.2.trans (NNReal.coe_le_coe.mpr (hb_le_T k))⟩
        have hM_c : ContinuousOn M (Set.Icc (aNN k : ℝ) (bNN k : ℝ)) :=
          fun r hr ↦ (hcon.metric_hasDerivAt r (hM_sub hr)).continuousAt.continuousWithinAt
        have hy_c : ContinuousOn (yk k ω) (Set.Icc (aNN k : ℝ) (bNN k : ℝ)) :=
          fun r hr ↦ (hyk_deriv k ω r hr).continuousAt.continuousWithinAt
        have hfn_c := continuousOn_weightedNorm_diff hM_c hcont_X hy_c
        have ha_lt_r : (aNN k : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr ha_lt
        have hb_lt_r : (t : ℝ) < (bNN k : ℝ) := NNReal.coe_lt_coe.mpr hb_lt
        let lSeq (j : ℕ) : ℝ := max (aNN k : ℝ) ((t : ℝ) - 1 / ((j : ℝ) + 1))
        let uSeq (j : ℕ) : ℝ := min (bNN k : ℝ) ((t : ℝ) + 1 / ((j : ℝ) + 1))
        have hlu (j : ℕ) : lSeq j < uSeq j := by
          have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          exact max_lt (ha_lt_r.trans (lt_min hb_lt_r (by linarith)))
            (lt_min (by linarith) (by linarith))
        let qSeq (j : ℕ) : ℚ := (exists_rat_btwn (hlu j)).choose
        have hq_spec (j : ℕ) := (exists_rat_btwn (hlu j)).choose_spec
        let tSeq (j : ℕ) : ℝ≥0 := Real.toNNReal (qSeq j)
        have hq_nn (j : ℕ) : (0 : ℝ) ≤ (qSeq j : ℝ) :=
          ((aNN k).coe_nonneg.trans (le_max_left _ _)).trans (hq_spec j).1.le
        have htSeq_coe (j : ℕ) : (tSeq j : ℝ) = (qSeq j : ℝ) :=
          Real.coe_toNNReal _ (hq_nn j)
        have htSeq_mem (j : ℕ) : tSeq j ∈ Set.Icc (aNN k) (bNN k) := by
          refine ⟨?_, ?_⟩
          · rw [← NNReal.coe_le_coe, htSeq_coe]
            exact (le_max_left _ _).trans (hq_spec j).1.le
          · rw [← NNReal.coe_le_coe, htSeq_coe]
            exact (hq_spec j).2.le.trans (min_le_left _ _)
        have htSeq_tendsto : Filter.Tendsto tSeq Filter.atTop (𝓝 t) := by
          rw [← NNReal.tendsto_coe]
          have hinv0 : Filter.Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) Filter.atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hlow_lim : Filter.Tendsto (fun j : ℕ ↦ (t : ℝ) - 1 / ((j : ℝ) + 1))
              Filter.atTop (𝓝 (t : ℝ)) := by
            simpa using tendsto_const_nhds.sub hinv0
          have hhigh_lim : Filter.Tendsto (fun j : ℕ ↦ (t : ℝ) + 1 / ((j : ℝ) + 1))
              Filter.atTop (𝓝 (t : ℝ)) := by
            simpa using tendsto_const_nhds.add hinv0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hhigh_lim
            (fun j ↦ ?_) (fun j ↦ ?_)
          · rw [htSeq_coe]
            exact (le_max_right _ _).trans (hq_spec j).1.le
          · rw [htSeq_coe]
            exact (hq_spec j).2.le.trans (min_le_right _ _)
        have htSeq_nhdsWithin : Filter.Tendsto tSeq Filter.atTop (𝓝[Set.Icc (aNN k) (bNN k)] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htSeq_tendsto
            (.of_forall htSeq_mem)
        have hval_tendsto := (hfn_c t ht).tendsto.comp htSeq_nhdsWithin
        have hle_seq (j : ℕ) :
            (M (tSeq j : ℝ)).weightedNorm
              ((WithLp.toLp 2 fun i : Fin n ↦ X i (tSeq j) ω) - yk k ω (tSeq j : ℝ)) ≤
              Rseg k := by
          have hmem_bpt : (M (tSeq j : ℝ)).weightedNorm
              (stateAt X (tSeq j) ω - yk k ω (tSeq j : ℝ)) ≤ Rseg k :=
            Set.mem_iInter.mp (Set.mem_iInter.mp hω_rat.2 (qSeq j)) (htSeq_mem j)
          simpa only [stateAt_def] using hmem_bpt
        have hlim := le_of_tendsto hval_tendsto (.of_forall hle_seq)
        simpa only [stateAt_def] using hlim
  let Good : Set Ω := N_nullᶜ ∩ ⋂ k : Fin N, (Ak k ∩ Bk_rat k)
  have hGood_meas : MeasurableSet Good :=
    hN_null_meas.compl.inter
      (MeasurableSet.iInter fun k ↦ (hAk_meas k).inter (hBk_meas k))
  have hGood_compl_le : P Goodᶜ ≤ ENNReal.ofReal δ := by
    have hcompl_eq : Goodᶜ = N_null ∪ ⋃ k : Fin N, ((Ak k)ᶜ ∪ (Bk_rat k)ᶜ) := by
      ext ω
      simp [Good]
    rw [hcompl_eq]
    calc P (N_null ∪ ⋃ k : Fin N, ((Ak k)ᶜ ∪ (Bk_rat k)ᶜ))
        ≤ P N_null + P (⋃ k : Fin N, ((Ak k)ᶜ ∪ (Bk_rat k)ᶜ)) := measure_union_le _ _
      _ ≤ 0 + ∑ k : Fin N, P ((Ak k)ᶜ ∪ (Bk_rat k)ᶜ) := by
          rw [hN_null_zero]
          exact add_le_add le_rfl (measure_iUnion_fintype_le P _)
      _ ≤ ∑ k : Fin N, (P (Ak k)ᶜ + P (Bk_rat k)ᶜ) := by
          rw [zero_add]
          exact Finset.sum_le_sum fun k _ ↦ measure_union_le _ _
      _ ≤ ∑ _ : Fin N, (ENNReal.ofReal δ' + ENNReal.ofReal δ') :=
          Finset.sum_le_sum fun k _ ↦ add_le_add (hAk_compl k) (hBk_compl k)
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_add hδ'0.le hδ'0.le, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1
          dsimp only [δ']
          field_simp [hN_pos_real.ne']
          ring
  have hGood_real : 1 - δ ≤ P.real Good := by
    have hsum : P Good + P Goodᶜ = 1 := by
      rw [measure_add_measure_compl hGood_meas, hprob.measure_univ]
    have hreal_sum : P.real Good + P.real Goodᶜ = 1 := by
      rw [Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (hne_top Good) (hne_top Goodᶜ), hsum, ENNReal.toReal_one]
    have hGc_real : P.real Goodᶜ ≤ δ := by
      calc P.real Goodᶜ = (P Goodᶜ).toReal := Measure.real_def P Goodᶜ
        _ ≤ (ENNReal.ofReal δ).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hGood_compl_le
        _ = δ := ENNReal.toReal_ofReal hδ0.le
    linarith
  refine hGood_real.trans (measureReal_mono (h₂ := hne_top _) fun ω hω t ht ↦ ?_)
  have ht_Icc : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  obtain ⟨ha_nn, ha_le_t, ht_le_b, hb_le_T_r⟩ := subinterval_bounds hΔt ht_Icc
  let k : Fin N := ⟨subintervalIndex (T : ℝ) Δt (t : ℝ),
    subintervalIndex_lt (T : ℝ) Δt (t : ℝ)⟩
  have ha_eq : (aNN k : ℝ) = subintervalStart (T : ℝ) Δt (t : ℝ) := by
    rw [ha_coe, subintervalStart_def]
  have hb_eq : (bNN k : ℝ) = subintervalEnd (T : ℝ) Δt (t : ℝ) := by
    rw [hb_coe, subintervalEnd_def]
  have ht_seg : t ∈ Set.Icc (aNN k) (bNN k) := by
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, ha_eq]; exact ha_le_t
    · rw [← NNReal.coe_le_coe, hb_eq]; exact ht_le_b
  have hω_k : ω ∈ Ak k ∩ Bk_rat k := Set.mem_iInter.mp hω.2 k
  have hseg_bound : (M (t : ℝ)).weightedNorm (stateAt X t ω - yk k ω (t : ℝ)) ≤ Rseg k :=
    hBk_dense k hω.1 hω_k.2 ht_seg
  have hdet_con : (M (t : ℝ)).weightedNorm (yk k ω (t : ℝ) - x (t : ℝ)) ≤
      Real.exp (∫ τ in (aNN k : ℝ)..(t : ℝ), c τ) *
        (M (aNN k : ℝ)).weightedNorm (stateAt X (aNN k) ω - x (aNN k : ℝ)) := by
    have hd_x : ∀ s ∈ Set.Icc (aNN k : ℝ) (bNN k : ℝ),
        HasDerivAt x (sde.f s (x s) (sde.u s)) s :=
      fun s hs ↦ hassoc.det_deriv s
        ⟨(aNN k).coe_nonneg.trans hs.1, hs.2.trans (hb_eq ▸ hb_le_T_r)⟩
    have h1 := deterministic_contraction_weightedNorm_le hcon (aNN k).coe_nonneg
      (hb_eq ▸ hb_le_T_r) (NNReal.coe_le_coe.mpr (ha_le_b k)) (hyk_deriv k ω) hd_x
      ⟨NNReal.coe_le_coe.mpr ht_seg.1, NNReal.coe_le_coe.mpr ht_seg.2⟩
    rwa [hyk_init k ω] at h1
  have hpsd_t : (M (t : ℝ)).PosSemidef := (hcon.metric_posDef (t : ℝ) ht_Icc).posSemidef
  have htri := weightedNorm_sub_triangle hpsd_t (stateAt X t ω) (yk k ω (t : ℝ)) (x (t : ℝ))
  have hsub_0a : Set.Icc (0 : ℝ) (aNN k : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
    fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ((ha_eq ▸ ha_le_t).trans ht_Icc.2)⟩
  have hsub_at : Set.Icc (aNN k : ℝ) (t : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
    fun τ hτ ↦ ⟨(aNN k).coe_nonneg.trans hτ.1, hτ.2.trans ht_Icc.2⟩
  have hψ_diff : ∫ τ in (aNN k : ℝ)..(t : ℝ), c τ =
      cumulativeContractionRate c (t : ℝ) - cumulativeContractionRate c (aNN k : ℝ) := by
    rw [cumulativeContractionRate_def, cumulativeContractionRate_def]
    have h1 : IntervalIntegrable c MeasureTheory.volume 0 (aNN k : ℝ) :=
      (hcon.rate_cont.mono hsub_0a).intervalIntegrable_of_Icc (aNN k).coe_nonneg
    have h2 : IntervalIntegrable c MeasureTheory.volume (aNN k : ℝ) (t : ℝ) :=
      (hcon.rate_cont.mono hsub_at).intervalIntegrable_of_Icc (ha_eq ▸ ha_le_t)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  have hΨ_mono : scaledDiffusionEnergy M σ c (aNN k : ℝ) ≤
      scaledDiffusionEnergy M σ c (t : ℝ) := by
    rw [scaledDiffusionEnergy_def, scaledDiffusionEnergy_def]
    have hint_cont : ContinuousOn
        (fun τ : ℝ ↦ effectiveDiffusionBound M σ τ ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c τ))
        (Set.Icc 0 (T : ℝ)) := by
      have hM_c : ContinuousOn M (Set.Icc 0 (T : ℝ)) :=
        fun s hs ↦ (hcon.metric_hasDerivAt s hs).continuousAt.continuousWithinAt
      have hc_u : ContinuousOn c (Set.uIcc 0 (T : ℝ)) := by
        rw [Set.uIcc_of_le T.coe_nonneg]
        exact hcon.rate_cont
      have hψ_c : ContinuousOn (cumulativeContractionRate c) (Set.Icc 0 (T : ℝ)) := by
        have hprim := intervalIntegral.continuousOn_primitive_interval
          (hc_u.integrableOn_uIcc (μ := MeasureTheory.volume))
        have hfeq : cumulativeContractionRate c = fun x ↦ ∫ τ in (0 : ℝ)..x, c τ :=
          funext (cumulativeContractionRate_def c)
        rw [hfeq, ← Set.uIcc_of_le T.coe_nonneg]
        exact hprim
      have hnorm_c : ContinuousOn
          (fun s : ℝ ↦ ‖M s‖ * σ ^ 2 * Real.exp (-2 * cumulativeContractionRate c s))
          (Set.Icc 0 (T : ℝ)) :=
        ((continuous_norm.comp_continuousOn hM_c).mul continuousOn_const).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_c))
      refine hnorm_c.congr fun s hs ↦ ?_
      dsimp only
      have hpsd_s : (M s).PosSemidef := (hcon.metric_posDef s hs).posSemidef
      rw [effectiveDiffusionBound_def, mul_pow, Real.sq_sqrt hpsd_s.lambdaMax_nonneg,
        hpsd_s.lambdaMax_eq_norm]
    have hi1 : IntervalIntegrable
        (fun τ : ℝ ↦ effectiveDiffusionBound M σ τ ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c τ))
        MeasureTheory.volume 0 (aNN k : ℝ) :=
      (hint_cont.mono hsub_0a).intervalIntegrable_of_Icc (aNN k).coe_nonneg
    have hi2 : IntervalIntegrable
        (fun τ : ℝ ↦ effectiveDiffusionBound M σ τ ^ 2 *
          Real.exp (-2 * cumulativeContractionRate c τ))
        MeasureTheory.volume (aNN k : ℝ) (t : ℝ) :=
      (hint_cont.mono hsub_at).intervalIntegrable_of_Icc (ha_eq ▸ ha_le_t)
    have hrest_nn : 0 ≤ ∫ τ in (aNN k : ℝ)..(t : ℝ),
        effectiveDiffusionBound M σ τ ^ 2 * Real.exp (-2 * cumulativeContractionRate c τ) :=
      intervalIntegral.integral_nonneg (ha_eq ▸ ha_le_t) fun τ _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    linarith
  have hΨ_ak_nn : 0 ≤ scaledDiffusionEnergy M σ c (aNN k : ℝ) := by
    rw [scaledDiffusionEnergy_def]
    exact intervalIntegral.integral_nonneg (aNN k).coe_nonneg fun τ _ ↦
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hfirst_term : Real.exp (∫ τ in (aNN k : ℝ)..(t : ℝ), c τ) *
      (M (aNN k : ℝ)).weightedNorm (stateAt X (aNN k) ω - x (aNN k : ℝ)) ≤
      Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
        scaledDiffusionEnergy M σ c (t : ℝ)) * Real.sqrt Kfac := by
    have hak_le : (M (aNN k : ℝ)).weightedNorm (stateAt X (aNN k) ω - x (aNN k : ℝ)) ≤
        singleTimeRadius (n := n) M σ c δ' ε (aNN k : ℝ) := hω_k.1
    calc Real.exp (∫ τ in (aNN k : ℝ)..(t : ℝ), c τ) *
          (M (aNN k : ℝ)).weightedNorm (stateAt X (aNN k) ω - x (aNN k : ℝ))
        ≤ Real.exp (∫ τ in (aNN k : ℝ)..(t : ℝ), c τ) *
            singleTimeRadius (n := n) M σ c δ' ε (aNN k : ℝ) :=
          mul_le_mul_of_nonneg_left hak_le (Real.exp_pos _).le
      _ = Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
            scaledDiffusionEnergy M σ c (aNN k : ℝ)) * Real.sqrt Kfac := by
          rw [hψ_diff, singleTimeRadius_def, hinv_δ']
          have hK_eq : epsOne ε * (n : ℝ) + epsTwo ε * Real.log (2 * (N : ℝ) / δ) = Kfac := rfl
          rw [hK_eq, Real.sqrt_mul (mul_nonneg (Real.exp_pos _).le hΨ_ak_nn), ← mul_assoc]
          congr 1
          rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul (Real.exp_pos _).le]
          have hexp_sq (r : ℝ) : Real.sqrt (Real.exp (2 * r)) = Real.exp r := by
            have hsq : Real.exp (2 * r) = (Real.exp r) ^ 2 := by
              rw [← Real.exp_nat_mul]; simp
            rw [hsq, Real.sqrt_sq (Real.exp_pos r).le]
          rw [hexp_sq, hexp_sq, ← mul_assoc, ← Real.exp_add]
          congr 1
          congr 1
          ring
      _ ≤ Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
            scaledDiffusionEnergy M σ c (t : ℝ)) * Real.sqrt Kfac :=
          mul_le_mul_of_nonneg_right
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΨ_mono (Real.exp_pos _).le))
            (Real.sqrt_nonneg _)
  have hsecond_term : Rseg k =
      Real.sqrt (segmentDiffusionEnergy M σ c Δt (T : ℝ) (t : ℝ)) * Real.sqrt Kfac := by
    have hseg_nn : 0 ≤ segmentDiffusionEnergy M σ c Δt (T : ℝ) (t : ℝ) := by
      rw [segmentDiffusionEnergy_def]
      exact intervalIntegral.integral_nonneg (ha_le_t.trans ht_le_b) fun τ _ ↦
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    dsimp only [Rseg]
    rw [ha_eq, hb_eq, ← segmentDiffusionEnergy_def, Real.sqrt_mul hseg_nn]
  calc (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ))
      ≤ (M (t : ℝ)).weightedNorm (stateAt X t ω - yk k ω (t : ℝ)) +
          (M (t : ℝ)).weightedNorm (yk k ω (t : ℝ) - x (t : ℝ)) := htri
    _ ≤ Rseg k + Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
          scaledDiffusionEnergy M σ c (t : ℝ)) * Real.sqrt Kfac :=
        add_le_add hseg_bound (hdet_con.trans hfirst_term)
    _ = stronglyContractingTubeRadius (n := n) M σ c δ ε Δt (T : ℝ) (t : ℝ) := by
        rw [hsecond_term, stronglyContractingTubeRadius_def]
        dsimp only [Kfac, N]
        ring

/-- Divisible-horizon specialization (`T = N * Δt`, `1 ≤ N`): under the same hypotheses,
`2 N / δ = 2 T / (δ Δt)` and `Ψ_t^{Δt} = ∫_{k Δt}^{(k + 1) Δt} σ̄_τ² exp(-2 ψ_τ) dτ`. -/
theorem stronglyContracting_trajectory_bound_divisible {n p m : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {sde : ControlledItoSDE n p m}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {T : ℝ≥0} {X₀ : EuclideanSpace ℝ (Fin n)} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hassoc : AssociatedTrajectories sde ℱ B P T X₀ X x)
    {σ : ℝ} (hg : HasUniformDiffusionBound sde T σ)
    {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ}
    (hstrong : IsStronglyContracting sde T c M Mdot Jf)
    {N : ℕ} (hN : 1 ≤ N) {Δt : ℝ} (hΔt : 0 < Δt) (hT : (T : ℝ) = (N : ℝ) * Δt)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
      (Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
          scaledDiffusionEnergy M σ c (t : ℝ)) +
        Real.sqrt (∫ τ in ((subintervalIndex (T : ℝ) Δt (t : ℝ) : ℝ) * Δt)..
            (((subintervalIndex (T : ℝ) Δt (t : ℝ) + 1 : ℕ) : ℝ) * Δt),
          effectiveDiffusionBound M σ τ ^ 2 * Real.exp (-2 * cumulativeContractionRate c τ))) *
      Real.sqrt (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (2 * (T : ℝ) / (δ * Δt)))} := by
  have hmain := stronglyContracting_trajectory_bound hassoc hg hstrong hΔt hδ0 hδ1 hε0 hε1
  have hset : {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
        stronglyContractingTubeRadius (n := n) M σ c δ ε Δt (T : ℝ) (t : ℝ)} =
      {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
        (Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
            scaledDiffusionEnergy M σ c (t : ℝ)) +
          Real.sqrt (∫ τ in ((subintervalIndex (T : ℝ) Δt (t : ℝ) : ℝ) * Δt)..
              (((subintervalIndex (T : ℝ) Δt (t : ℝ) + 1 : ℕ) : ℝ) * Δt),
            effectiveDiffusionBound M σ τ ^ 2 * Real.exp (-2 * cumulativeContractionRate c τ))) *
        Real.sqrt (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (2 * (T : ℝ) / (δ * Δt)))} := by
    ext ω
    refine forall₂_congr fun t _ ↦ ?_
    obtain ⟨hstart, hend⟩ := subintervalStart_end_of_mul hN hΔt (t : ℝ)
    have harg : 2 * ((N : ℝ) * Δt) / (δ * Δt) = 2 * (N : ℝ) / δ := by
      field_simp [hδ0.ne', hΔt.ne']
    rw [stronglyContractingTubeRadius_def, segmentDiffusionEnergy_def, hT,
      subintervalCount_of_mul hN hΔt, hstart, hend, harg]
  rwa [hset] at hmain

/-! ### 3. Genuine Wiener-Space Counterexamples for Statement Repairs -/

/-- Genuine two-dimensional Wiener-space counterexample demonstrating that replacing the rounded
subinterval count `2 N / δ` (`N = max(1, ⌈T / Δt⌉)`) by the unrounded ratio `2 T / (δ Δt)` fails
for large `Δt > 0`: for `dX_t = -X_t dt + exp(-t) dW_t` on `[0, 1]` (`n = 2`, `c_t = -1 < 0`,
`M_t = I_2`, `σ = 1`, `X_0 = x_0 = 0`), at `δ = 1 / 2`, `ε = 1 / 2`, and `Δt = 16 / 3 > 0`, the
ratio `2 T / (δ Δt) = 3 / 4 > 0` makes the radicand `ε₁ n + ε₂ log(2 T / (δ Δt))` equal to exact
`0`, collapsing the unrounded tube radius to `0` whereas `P(∀ t ≤ 1, ‖X_t‖ ≤ 0) = 0 < 1 - δ`. -/
theorem stronglyContracting_literal_unrounded_ratio_counterexample :
    let P := multiWienerMeasure (Fin 2)
    let ℱ := multiWienerFiltration (Fin 2)
    let B := multiWienerCoord (κ := Fin 2)
    let sde : ControlledItoSDE 2 1 2 :=
      { f := fun _ y _ ↦ -y
        g := fun t _ ↦ Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        u := fun _ ↦ 0 }
    let X : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun i t ω ↦ Real.exp (-1 * (t : ℝ)) * B i t ω
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Mdot : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let c : ℝ → ℝ := fun _ ↦ -1
    let Jf : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) →
        Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ ↦ -1
    let T : ℝ≥0 := 1
    let σ : ℝ := 1
    let δ : ℝ := 1 / 2
    let ε : ℝ := 1 / 2
    let Δt : ℝ := 16 / 3
    AssociatedTrajectories sde ℱ B P T 0 X x ∧
      HasUniformDiffusionBound sde T σ ∧
      IsStronglyContracting sde T c M Mdot Jf ∧
      0 < Δt ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
      0 < 2 * (T : ℝ) / (δ * Δt) ∧
      epsOne ε * (2 : ℝ) + epsTwo ε * Real.log (2 * (T : ℝ) / (δ * Δt)) = 0 ∧
      ¬ (1 - δ ≤ P.real {ω | ∀ t ≤ T,
          (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
            (Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
                scaledDiffusionEnergy M σ c (t : ℝ)) +
              Real.sqrt (segmentDiffusionEnergy M σ c Δt (T : ℝ) (t : ℝ))) *
            Real.sqrt (epsOne ε * (2 : ℝ) + epsTwo ε * Real.log (2 * (T : ℝ) / (δ * Δt)))}) := by
  intro P ℱ B sde X x M Mdot c Jf T σ δ ε Δt
  have hB : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWienerCoord
  have hcB : ∀ i : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    fun i ↦ .of_forall (continuous_multiWienerCoord i)
  have hB_pred (i : Fin 2) : IsStronglyPredictable ℱ (B i) :=
    (adapted_multiWienerCoord i).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord i)
  have hX_ito (i : Fin 2) :
      IsFilteredMultiItoProcess ℱ B P (X i) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) i)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j) := by
    have hexp := (IsFilteredMultiItoProcess.of_brownian hB hcB (hB_pred i)).exp_mul (-1)
    have hf_pred : IsStronglyPredictable ℱ
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i) := by
      have hf_eq : (fun (t : ℝ≥0) ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i) =
          fun (t : ℝ≥0) ω ↦ -1 * (Real.exp (-1 * (t : ℝ)) * B i t ω) := by
        ext t ω
        change -(stateAt X t ω i) = _
        rw [stateAt_apply]
        dsimp only [X]
        ring
      rw [hf_eq]
      exact (hexp.smul (-1)).isStronglyPredictable_X
    have hg_pred (j : Fin 2) : IsStronglyPredictable ℱ
        (fun t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j) := by
      have hg_eq : (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
            sde.g (t : ℝ) (stateAt X t ω) i j) =
          fun (t : ℝ≥0) _ ↦ Real.exp (-(t : ℝ)) * (if i = j then (1 : ℝ) else 0) := by
        ext t ω
        simp [sde, Matrix.one_apply]
      rw [hg_eq]
      exact (IsFilteredMultiItoProcess.of_hasDerivAt hB hcB
        (fun r : ℝ ↦ Real.exp (-r) * (if i = j then (1 : ℝ) else 0))
        (fun r : ℝ ↦ -Real.exp (-r) * (if i = j then (1 : ℝ) else 0))
        (fun r ↦ (((hasDerivAt_id r).neg.exp).mul_const
          (if i = j then (1 : ℝ) else 0)).congr_deriv (by simp))
        ((Real.continuous_exp.comp continuous_neg).neg.mul
          continuous_const)).isStronglyPredictable_X
    refine hexp.congr_ae hexp.isStronglyPredictable_X hf_pred hg_pred
      (.of_forall fun _ _ ↦ rfl)
      (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
        change Real.exp (-1 * (t : ℝ)) * (-1 * B i t ω + 0) = -(stateAt X t ω i)
        rw [stateAt_apply]
        dsimp only [X]
        ring)
      (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun t ↦ by
        simp only [sde, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, neg_one_mul, eq_comm])
  have hassoc : AssociatedTrajectories sde ℱ B P T 0 X x :=
    { ito_coord := hX_ito
      det_init := rfl
      det_deriv := fun t _ ↦ by
        simpa [sde, x] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
      det_deriv_cont := by simpa [sde, x] using continuousOn_const }
  have hg : HasUniformDiffusionBound sde T σ :=
    { sigma_pos := by norm_num [σ]
      diffusion_le := fun t ht _ ↦ by
        simp only [sde, σ, one_pow, one_smul, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.mul_smul, mul_one, smul_smul]
        have hexp_le : Real.exp (-t) * Real.exp (-t) ≤ 1 := by
          rw [← Real.exp_add]
          exact Real.exp_le_one_iff.mpr (by linarith [ht.1])
        rw [Matrix.le_iff]
        have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            (Real.exp (-t) * Real.exp (-t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (1 - Real.exp (-t) * Real.exp (-t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; simp [sub_mul]
        rw [hsub]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hexp_le) }
  have hcon : IsTimeVaryingContracting sde T c M Mdot Jf :=
    { metric_posDef := fun _ _ ↦ Matrix.PosDef.one
      metric_hasDerivAt := fun t _ ↦ hasDerivAt_const t 1
      metric_deriv_cont := continuousOn_const
      rate_cont := continuousOn_const
      drift_cont := continuous_snd.neg.continuousOn
      drift_hasFDerivAt := fun _ _ y ↦ by
        have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z)
            (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
          (hasFDerivAt_id y).neg
        refine hid.congr_fderiv ?_
        ext v i
        simp [Jf, sde]
      jacobian_cont := continuousOn_const
      contraction_lmi := fun t _ y ↦ by
        rw [Matrix.le_iff]
        have hz : (2 * c t) • M t -
            ((Jf t y (sde.u t))ᵀ * M t + M t * Jf t y (sde.u t) + Mdot t) = 0 := by
          ext i j
          simp [Jf, M, Mdot, c]
          ring
        rw [hz]
        exact Matrix.PosSemidef.zero }
  have hstrong : IsStronglyContracting sde T c M Mdot Jf := by
    rw [isStronglyContracting_iff]
    exact ⟨hcon, fun _ _ ↦ by norm_num [c]⟩
  have hrat_eq : 2 * (T : ℝ) / (δ * Δt) = 3 / 4 := by norm_num [T, δ, Δt]
  have hrad_zero : epsOne ε * (2 : ℝ) + epsTwo ε * Real.log (2 * (T : ℝ) / (δ * Δt)) = 0 := by
    rw [hrat_eq, epsOne_def, epsTwo_def]
    have hε : 1 / (1 - ε ^ 2) = 4 / 3 := by norm_num [ε]
    have hinv : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
    rw [hε, hinv, Real.log_inv]
    norm_num [ε]
    ring
  refine ⟨hassoc, hg, hstrong, by norm_num [Δt], by norm_num [δ], by norm_num [δ],
    by norm_num [ε], by norm_num [ε], by rw [hrat_eq]; norm_num, hrad_zero, ?_⟩
  simp only [hrad_zero, Real.sqrt_zero, mul_zero]
  have hsub_zero : {ω : MultiWienerSpace (Fin 2) |
      ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ 0} ⊆
      {ω | B 0 1 ω - B 0 0 ω = 0} := by
    intro ω hω
    have h1 := hω 1 (le_rfl : (1 : ℝ≥0) ≤ T)
    have hwn0 : (1 : Matrix (Fin 2) (Fin 2) ℝ).weightedNorm (stateAt X 1 ω - 0) = 0 :=
      le_antisymm h1 (Matrix.weightedNorm_nonneg _ _)
    have hvec0 : stateAt X 1 ω = 0 := by
      simpa using (Matrix.PosDef.one.weightedNorm_eq_zero_iff (stateAt X 1 ω - 0)).mp hwn0
    have hc0 : stateAt X 1 ω 0 = 0 := by rw [hvec0]; rfl
    simp only [stateAt_apply, X, mul_eq_zero] at hc0
    have hb1 : B 0 1 ω = 0 := hc0.resolve_left (Real.exp_ne_zero _)
    simp [B, hb1, multiWienerCoord_zero]
  have hlaw := hasLaw_sub_multiWienerCoord (κ := Fin 2) 0 (zero_le : (0 : ℝ≥0) ≤ 1)
  have hmeas_diff : Measurable (B 0 1 - B 0 0) :=
    ((adapted_multiWienerCoord 0 1).mono (ℱ.le 1) le_rfl).sub
      ((adapted_multiWienerCoord 0 0).mono (ℱ.le 0) le_rfl)
  have hmeas0 : P {ω | B 0 1 ω - B 0 0 ω = 0} = 0 := by
    have hpre : {ω | B 0 1 ω - B 0 0 ω = 0} = (B 0 1 - B 0 0) ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply hmeas_diff (measurableSet_singleton 0),
      hlaw.map_eq, tsub_zero, gaussianReal_apply_eq_integral 0 one_ne_zero ({0} : Set ℝ),
      MeasureTheory.setIntegral_measure_zero _ Real.volume_singleton, ENNReal.ofReal_zero]
  have hP0 : P {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ 0} = 0 :=
    le_antisymm ((measure_mono hsub_zero).trans_eq hmeas0) zero_le
  rw [Measure.real_def, hP0, ENNReal.toReal_zero]
  norm_num [δ]

section CeilCounterexampleHelpers

private lemma gaussianReal_std_probReal_Icc_lt_one (R : ℝ) (hR : 0 ≤ R) :
    (gaussianReal 0 1).real (Set.Icc (-R) R) < 1 := by
  have hpos_tail : 0 < gaussianReal 0 1 (Set.Icc (R + 1) (R + 2)) := by
    rw [gaussianReal_apply 0 one_ne_zero (Set.Icc (R + 1) (R + 2))]
    have hmin_pos : 0 < gaussianPDF 0 1 (R + 2) := gaussianPDF_pos 0 one_ne_zero (R + 2)
    have hmono : ∀ x ∈ Set.Icc (R + 1) (R + 2), gaussianPDF 0 1 (R + 2) ≤ gaussianPDF 0 1 x := by
      intro x hx
      rw [gaussianPDF_def]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [gaussianPDFReal_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hx_nn : 0 ≤ x := by linarith [hx.1]
      have hsq : x ^ 2 ≤ (R + 2) ^ 2 := by nlinarith [hx.2]
      linarith
    have hvol : MeasureTheory.volume (Set.Icc (R + 1) (R + 2)) = 1 := by
      rw [Real.volume_Icc]
      norm_num
    calc (0 : ℝ≥0∞) < gaussianPDF 0 1 (R + 2) * 1 := by simp [hmin_pos]
      _ = ∫⁻ _ in Set.Icc (R + 1) (R + 2), gaussianPDF 0 1 (R + 2) := by
          rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ x in Set.Icc (R + 1) (R + 2), gaussianPDF 0 1 x :=
          setLIntegral_mono (measurable_gaussianPDF 0 1) hmono
  have hdisj : Disjoint (Set.Icc (-R) R) (Set.Icc (R + 1) (R + 2)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hunion : gaussianReal 0 1 (Set.Icc (-R) R) + gaussianReal 0 1 (Set.Icc (R + 1) (R + 2)) ≤
      1 := by
    rw [← measure_union hdisj measurableSet_Icc]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hlt1 : gaussianReal 0 1 (Set.Icc (-R) R) < 1 := by
    by_contra hge
    have h1 : (1 : ℝ≥0∞) ≤ gaussianReal 0 1 (Set.Icc (-R) R) := le_of_not_gt hge
    have hsum_gt : (1 : ℝ≥0∞) < gaussianReal 0 1 (Set.Icc (-R) R) +
        gaussianReal 0 1 (Set.Icc (R + 1) (R + 2)) :=
      (ENNReal.lt_add_right ENNReal.one_ne_top hpos_tail.ne').trans_le (add_le_add h1 le_rfl)
    exact not_lt_of_ge hunion hsum_gt
  rw [Measure.real_def]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt1

private lemma wiener_increment_prob_Icc {s t : ℝ≥0} (hst : s < t) (R : ℝ) :
    multiWienerMeasure (Fin 1)
        {ω | |multiWienerCoord 0 t ω - multiWienerCoord 0 s ω| ≤
          R * Real.sqrt ((t : ℝ) - (s : ℝ))} =
      gaussianReal 0 1 (Set.Icc (-R) R) := by
  let v : ℝ≥0 := t - s
  have hv_pos : 0 < (v : ℝ) := by
    rw [NNReal.coe_sub hst.le]
    exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hlaw := hasLaw_sub_multiWienerCoord (κ := Fin 1) 0 hst.le
  let scale : ℝ := (Real.sqrt (v : ℝ))⁻¹
  have hscale_pos : 0 < scale := inv_pos.mpr hsqrt_pos
  have hmap_std : Measure.map (fun x : ℝ ↦ scale * x) (gaussianReal 0 v) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul scale]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, scale, inv_pow, Real.sq_sqrt hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne', NNReal.coe_one]
  have hset_eq : {ω : MultiWienerSpace (Fin 1) |
        |multiWienerCoord 0 t ω - multiWienerCoord 0 s ω| ≤ R * Real.sqrt ((t : ℝ) - (s : ℝ))} =
      ((fun x : ℝ ↦ scale * x) ∘ (multiWienerCoord 0 t - multiWienerCoord 0 s)) ⁻¹'
        Set.Icc (-R) R := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Pi.sub_apply,
      Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hscale_pos]
    have hcoe : (t : ℝ) - (s : ℝ) = (v : ℝ) := (NNReal.coe_sub hst.le).symm
    rw [hcoe]
    constructor <;> intro h
    · calc scale * |multiWienerCoord 0 t ω - multiWienerCoord 0 s ω|
          ≤ scale * (R * Real.sqrt (v : ℝ)) := mul_le_mul_of_nonneg_left h hscale_pos.le
        _ = R := by simp only [scale]; field_simp [hsqrt_pos.ne']
    · calc |multiWienerCoord 0 t ω - multiWienerCoord 0 s ω|
          = (scale * |multiWienerCoord 0 t ω - multiWienerCoord 0 s ω|) * Real.sqrt (v : ℝ) := by
            simp only [scale]; field_simp [hsqrt_pos.ne']
        _ ≤ R * Real.sqrt (v : ℝ) := mul_le_mul_of_nonneg_right h hsqrt_pos.le
  have hmeas_coord (u : ℝ≥0) : Measurable (multiWienerCoord (κ := Fin 1) 0 u) :=
    (adapted_multiWienerCoord (κ := Fin 1) 0 u).mono
      ((multiWienerFiltration (Fin 1)).le u) le_rfl
  have hmeas_sub :
      Measurable (multiWienerCoord (κ := Fin 1) 0 t - multiWienerCoord (κ := Fin 1) 0 s) :=
    (hmeas_coord t).sub (hmeas_coord s)
  rw [hset_eq, ← Measure.map_apply ((measurable_const_mul scale).comp hmeas_sub)
      measurableSet_Icc,
    ← Measure.map_map (measurable_const_mul scale) hmeas_sub,
    hlaw.map_eq, hmap_std]

private lemma wiener_increments_iInter_prob {sSeq : ℕ → ℝ≥0}
    (hs_lt : ∀ k : ℕ, sSeq k < sSeq (k + 1)) (R : ℝ) (K : ℕ) :
    multiWienerMeasure (Fin 1)
        (⋂ k ∈ Finset.range K,
          {ω : MultiWienerSpace (Fin 1) |
            |multiWienerCoord 0 (sSeq (k + 1)) ω - multiWienerCoord 0 (sSeq k) ω| ≤
              R * Real.sqrt ((sSeq (k + 1) : ℝ) - (sSeq k : ℝ))}) =
      (gaussianReal 0 1 (Set.Icc (-R) R)) ^ K := by
  have hs_mono : StrictMono sSeq := strictMono_nat_of_lt_succ hs_lt
  let Ek (k : ℕ) : Set (MultiWienerSpace (Fin 1)) :=
    {ω | |multiWienerCoord 0 (sSeq (k + 1)) ω - multiWienerCoord 0 (sSeq k) ω| ≤
      R * Real.sqrt ((sSeq (k + 1) : ℝ) - (sSeq k : ℝ))}
  have hEk_fil (k m : ℕ) (hkm : k + 1 ≤ m) :
      MeasurableSet[multiWienerFiltration (Fin 1) (sSeq m)] (Ek k) := by
    have hle1 : sSeq (k + 1) ≤ sSeq m := hs_mono.monotone hkm
    have hle0 : sSeq k ≤ sSeq m := (hs_lt k).le.trans hle1
    have hm1 : Measurable[multiWienerFiltration (Fin 1) (sSeq m)]
        (multiWienerCoord (κ := Fin 1) 0 (sSeq (k + 1))) :=
      (adapted_multiWienerCoord 0 (sSeq (k + 1))).mono
        ((multiWienerFiltration (Fin 1)).mono hle1) le_rfl
    have hm0 : Measurable[multiWienerFiltration (Fin 1) (sSeq m)]
        (multiWienerCoord (κ := Fin 1) 0 (sSeq k)) :=
      (adapted_multiWienerCoord 0 (sSeq k)).mono
        ((multiWienerFiltration (Fin 1)).mono hle0) le_rfl
    have habs : Measurable[multiWienerFiltration (Fin 1) (sSeq m)]
        (fun ω ↦ |multiWienerCoord (κ := Fin 1) 0 (sSeq (k + 1)) ω -
          multiWienerCoord (κ := Fin 1) 0 (sSeq k) ω|) :=
      continuous_abs.measurable.comp (hm1.sub hm0)
    exact measurableSet_le habs measurable_const
  induction K with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : (⋂ k ∈ Finset.range (m + 1), Ek k) =
        Ek m ∩ (⋂ k ∈ Finset.range m, Ek k) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨h m (Nat.lt_succ_self m), fun k hk ↦ h k (Nat.lt_succ_of_lt hk)⟩
      · rintro ⟨hm, hprev⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hprev k hlt
        · exact hm
    have hind := indep_iSup_comap_sub_multiWienerFiltration (κ := Fin 1) (hs_lt m).le
    have hEm_comap : MeasurableSet[⨆ i : Fin 1, MeasurableSpace.comap
        (multiWienerCoord i (sSeq (m + 1)) - multiWienerCoord i (sSeq m)) inferInstance]
        (Ek m) := by
      let B_rad : ℝ := R * Real.sqrt ((sSeq (m + 1) : ℝ) - (sSeq m : ℝ))
      have hpre : Ek m = (multiWienerCoord (κ := Fin 1) 0 (sSeq (m + 1)) -
          multiWienerCoord (κ := Fin 1) 0 (sSeq m)) ⁻¹' Set.Icc (-B_rad) B_rad := by
        ext ω
        simp [Ek, B_rad, abs_le]
      have hcomap0 : MeasurableSet[MeasurableSpace.comap
          (multiWienerCoord (κ := Fin 1) 0 (sSeq (m + 1)) -
            multiWienerCoord (κ := Fin 1) 0 (sSeq m)) inferInstance] (Ek m) :=
        ⟨Set.Icc (-B_rad) B_rad, measurableSet_Icc, hpre.symm⟩
      exact le_iSup
        (fun i : Fin 1 ↦ MeasurableSpace.comap
          (multiWienerCoord i (sSeq (m + 1)) - multiWienerCoord i (sSeq m)) inferInstance)
        0 _ hcomap0
    have hprev_fil : MeasurableSet[multiWienerFiltration (Fin 1) (sSeq m)]
        (⋂ k ∈ Finset.range m, Ek k) :=
      Finset.measurableSet_biInter (Finset.range m) fun k hk ↦
        hEk_fil k m (Finset.mem_range.mp hk)
    rw [hsplit, (Indep_iff _ _ _).mp hind _ _ hEm_comap hprev_fil,
      wiener_increment_prob_Icc (hs_lt m) R, ih, pow_succ']

end CeilCounterexampleHelpers

/-- Genuine one-dimensional Wiener-space counterexample demonstrating that even when
`N = T / Δt = 2 ∈ ℕ` (`T = 2`, `Δt = 1`, so `2 T / (δ Δt) = 2 N / δ`), replacing the floor-clamped
subinterval index `k = min(N - 1, ⌊t / Δt⌋)` by the ceiling `k = ⌈t / Δt⌉` violates the claimed
`1 - δ` bound under all standing and local hypotheses (`f = 0`, `g = 1`, `σ = 1`, `c_t = -1 < 0`,
`M_t = exp(-2 (1 + A) t) I_1`, `X_0 = x_0 = 0`, `δ = 1 / 2`, `ε = 1 / 2`). -/
theorem stronglyContracting_literal_ceil_index_counterexample :
    ∃ (sde : ControlledItoSDE 1 1 1)
      (X : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1))
      (M Mdot : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (c : ℝ → ℝ)
      (Jf : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      let P := multiWienerMeasure (Fin 1)
      let ℱ := multiWienerFiltration (Fin 1)
      let B := multiWienerCoord (κ := Fin 1)
      let T : ℝ≥0 := 2
      let Δt : ℝ := 1
      let σ : ℝ := 1
      let δ : ℝ := 1 / 2
      let ε : ℝ := 1 / 2
      (T : ℝ) = (2 : ℕ) * Δt ∧
      AssociatedTrajectories sde ℱ B P T 0 X x ∧
      HasUniformDiffusionBound sde T σ ∧
      IsStronglyContracting sde T c M Mdot Jf ∧
      0 < Δt ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
      ¬ (1 - δ ≤ P.real {ω | ∀ t ≤ T,
          (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
            (Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
                scaledDiffusionEnergy M σ c (t : ℝ)) +
              Real.sqrt (∫ τ in ((⌈(t : ℝ) / Δt⌉₊ : ℝ) * Δt)..
                  (((⌈(t : ℝ) / Δt⌉₊ + 1 : ℕ) : ℝ) * Δt),
                effectiveDiffusionBound M σ τ ^ 2 *
                  Real.exp (-2 * cumulativeContractionRate c τ))) *
            Real.sqrt (epsOne ε * (1 : ℝ) + epsTwo ε * Real.log (2 * (T : ℝ) / (δ * Δt)))}) := by
  let P := multiWienerMeasure (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1)
  let B := multiWienerCoord (κ := Fin 1)
  let T : ℝ≥0 := 2
  let Δt : ℝ := 1
  let σ : ℝ := 1
  let δ : ℝ := 1 / 2
  let ε : ℝ := 1 / 2
  let C : ℝ := Real.sqrt (epsOne ε * (1 : ℝ) + epsTwo ε * Real.log (2 * (T : ℝ) / (δ * Δt)))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  let q : ℝ := (gaussianReal 0 1).real (Set.Icc (-(12 * C)) (12 * C))
  have hq_nn : 0 ≤ q := measureReal_nonneg
  have hq_lt_1 : q < 1 := gaussianReal_std_probReal_Icc_lt_one (12 * C) (by positivity)
  obtain ⟨K, hK_lt⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hq_lt_1
  let A : ℝ := 4 * (K : ℝ) + 4
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let sde : ControlledItoSDE 1 1 1 :=
    { f := fun _ _ _ ↦ 0
      g := fun _ _ ↦ 1
      u := fun _ ↦ 0 }
  let X : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := fun i t ω ↦ B i t ω
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let M (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
    Real.exp (-2 * (1 + A) * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Mdot (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
    (-2 * (1 + A) * Real.exp (-2 * (1 + A) * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let c : ℝ → ℝ := fun _ ↦ -1
  let Jf : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  refine ⟨sde, X, x, M, Mdot, c, Jf, ?_⟩
  have hB : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWienerCoord
  have hcB : ∀ i : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    fun i ↦ .of_forall (continuous_multiWienerCoord i)
  have hB_pred (i : Fin 1) : IsStronglyPredictable ℱ (B i) :=
    (adapted_multiWienerCoord i).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord i)
  have hX_ito (i : Fin 1) :
      IsFilteredMultiItoProcess ℱ B P (X i) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) i)
        (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
        (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j) := by
    have hbr := IsFilteredMultiItoProcess.of_brownian hB hcB (hB_pred i)
    refine hbr.congr_ae hbr.isStronglyPredictable_X stronglyMeasurable_const
      (fun j ↦ (IsFilteredMultiItoProcess.const hB hcB
        (stronglyMeasurable_const : StronglyMeasurable[ℱ 0]
          (fun _ : MultiWienerSpace (Fin 1) ↦
            (1 : Matrix (Fin 1) (Fin 1) ℝ) i j))).isStronglyPredictable_X)
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
      (fun j _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        fin_cases i; fin_cases j; simp [sde])
  have hassoc : AssociatedTrajectories sde ℱ B P T 0 X x :=
    { ito_coord := hX_ito
      det_init := rfl
      det_deriv := fun t _ ↦ hasDerivAt_const t 0
      det_deriv_cont := continuousOn_const }
  have hg : HasUniformDiffusionBound sde T σ :=
    { sigma_pos := by norm_num [σ]
      diffusion_le := fun _ _ _ ↦ by simp [sde, σ] }
  have hcon : IsTimeVaryingContracting sde T c M Mdot Jf :=
    { metric_posDef := fun _ _ ↦ Matrix.PosDef.one.smul (Real.exp_pos _)
      metric_hasDerivAt := fun t _ ↦ by
        refine ((((hasDerivAt_id' t).const_mul (-2 * (1 + A))).exp).smul_const
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv ?_
        ext i j; fin_cases i; fin_cases j
        simp only [Mdot, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
      metric_deriv_cont :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).smul continuous_const).continuousOn
      rate_cont := continuousOn_const
      drift_cont := continuousOn_const
      drift_hasFDerivAt := fun _ _ y ↦ by
        simpa [sde, Jf] using hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 1)) y
      jacobian_cont := continuousOn_const
      contraction_lmi := fun t _ _ ↦ by
        simp only [Jf, M, Mdot, c, Matrix.transpose_zero, zero_mul, mul_zero, add_zero, zero_add]
        rw [Matrix.le_iff]
        have hsub : (2 * (-1 : ℝ)) •
              (Real.exp (-2 * (1 + A) * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) -
            (-2 * (1 + A) * Real.exp (-2 * (1 + A) * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
            (2 * A * Real.exp (-2 * (1 + A) * t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; simp; ring
        rw [hsub]
        exact Matrix.PosSemidef.one.smul (by positivity) }
  have hstrong : IsStronglyContracting sde T c M Mdot Jf :=
    isStronglyContracting_iff.mpr ⟨hcon, fun _ _ ↦ by norm_num [c]⟩
  refine ⟨by norm_num [T, Δt], hassoc, hg, hstrong, by norm_num [Δt], by norm_num [δ],
    by norm_num [δ], by norm_num [ε], by norm_num [ε], ?_⟩
  let denom : ℝ := (4 : ℝ) ^ K * (2 * (1 + A))
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let sReal (k : ℕ) : ℝ := (4 : ℝ) ^ k / denom
  have hsReal_pos (k : ℕ) : 0 < sReal k := by dsimp only [sReal]; positivity
  let sNN (k : ℕ) : ℝ≥0 := Real.toNNReal (sReal k)
  have hsNN_coe (k : ℕ) : (sNN k : ℝ) = sReal k := Real.coe_toNNReal _ (hsReal_pos k).le
  have hsNN_lt (k : ℕ) : sNN k < sNN (k + 1) := by
    rw [← NNReal.coe_lt_coe, hsNN_coe, hsNN_coe]
    refine div_lt_div_of_pos_right ?_ hdenom_pos
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 4) k]
  have hsReal_le_inv {k : ℕ} (hk : k ≤ K) : sReal k ≤ 1 / (2 * (1 + A)) := by
    dsimp only [sReal, denom]
    calc (4 : ℝ) ^ k / ((4 : ℝ) ^ K * (2 * (1 + A)))
        ≤ (4 : ℝ) ^ K / ((4 : ℝ) ^ K * (2 * (1 + A))) :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = 1 / (2 * (1 + A)) := by field_simp
  have hsReal_lt_one {k : ℕ} (hk : k ≤ K) : sReal k < 1 :=
    (hsReal_le_inv hk).trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hexp_2A_ge : denom ≤ Real.exp (2 * A) := by
    rw [show 2 * A = 4 * (K : ℝ) + 2 * (2 * (K : ℝ) + 4) by dsimp only [A]; ring, Real.exp_add]
    have he4 : (4 : ℝ) ^ K ≤ Real.exp (4 * (K : ℝ)) := by
      calc (4 : ℝ) ^ K ≤ (Real.exp 4) ^ K :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 4]) K
        _ = Real.exp (4 * (K : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have he_lin : 2 * (1 + A) ≤ Real.exp (2 * (2 * (K : ℝ) + 4)) := by
      have hsq : Real.exp (2 * (2 * (K : ℝ) + 4)) = (Real.exp (2 * (K : ℝ) + 4)) ^ 2 := by
        rw [← Real.exp_nat_mul]; simp
      rw [hsq]
      have hbase : 2 * (K : ℝ) + 5 ≤ Real.exp (2 * (K : ℝ) + 4) := by
        linarith [Real.add_one_le_exp (2 * (K : ℝ) + 4)]
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      dsimp only [A]; nlinarith
    exact mul_le_mul he4 he_lin (by positivity) (Real.exp_pos _).le
  have hexp_neg2A_le {k : ℕ} (_ : k ≤ K) : Real.exp (-2 * A) ≤ sReal k := by
    have h0 : Real.exp (-2 * A) ≤ sReal 0 := by
      rw [show -2 * A = -(2 * A) by ring, Real.exp_neg]
      simpa only [sReal, pow_zero, one_div] using inv_anti₀ hdenom_pos hexp_2A_ge
    exact h0.trans (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hdenom_pos.le)
  have hintegrand_eq (τ : ℝ) :
      effectiveDiffusionBound M σ τ ^ 2 * Real.exp (-2 * cumulativeContractionRate c τ) =
        Real.exp (-2 * A * τ) := by
    let r : ℝ := Real.exp (-2 * (1 + A) * τ)
    have hpsd : (M τ).PosSemidef := (Matrix.PosDef.one.smul (Real.exp_pos _)).posSemidef
    have hlam_le : (M τ).lambdaMax ≤ r :=
      (hpsd.isHermitian.lambdaMax_le_iff_le_smul_one r).mpr le_rfl
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hlam_ge : r ≤ (M τ).lambdaMax := by
      have hsq := hpsd.sq_weightedNorm_le_lambdaMax_mul_sq e₀
      have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
        simp [e₀, EuclideanSpace.single]
      have hinner : (M τ).weightedNorm e₀ ^ 2 = r := by
        rw [hpsd.sq_weightedNorm_eq_inner]
        have hd := Matrix.inner_toEuclideanCLM (M τ) e₀ e₀
        rw [Matrix.toEuclideanCLM_apply] at hd
        rw [hd]
        simp [M, r, e₀, dotProduct, Matrix.mulVec, EuclideanSpace.single]
      linarith [show (M τ).lambdaMax * ‖e₀‖ ^ 2 = (M τ).lambdaMax by rw [he₀_sq, mul_one]]
    have hlam : (M τ).lambdaMax = r := le_antisymm hlam_le hlam_ge
    have hpsi : cumulativeContractionRate c τ = -τ := by simp [cumulativeContractionRate_def, c]
    rw [effectiveDiffusionBound_def, mul_pow, Real.sq_sqrt hpsd.lambdaMax_nonneg, hlam, hpsi]
    simp only [r, σ, one_pow, mul_one, ← Real.exp_add]; congr 1; ring
  let Ek (k : ℕ) : Set (MultiWienerSpace (Fin 1)) :=
    {ω | |B 0 (sNN (k + 1)) ω - B 0 (sNN k) ω| ≤
      (12 * C) * Real.sqrt ((sNN (k + 1) : ℝ) - (sNN k : ℝ))}
  have hsub_good :
      {ω : MultiWienerSpace (Fin 1) | ∀ t ≤ T,
        (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
          (Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
              scaledDiffusionEnergy M σ c (t : ℝ)) +
            Real.sqrt (∫ τ in ((⌈(t : ℝ) / Δt⌉₊ : ℝ) * Δt)..
                (((⌈(t : ℝ) / Δt⌉₊ + 1 : ℕ) : ℝ) * Δt),
              effectiveDiffusionBound M σ τ ^ 2 *
                Real.exp (-2 * cumulativeContractionRate c τ))) * C} ⊆
      ⋂ k ∈ Finset.range K, Ek k := by
    intro ω hω
    have hB_bound {k : ℕ} (hk : k ≤ K) : |B 0 (sNN k) ω| ≤ 4 * C * Real.sqrt (sReal k) := by
      have hs_le_T : sNN k ≤ T := by
        rw [← NNReal.coe_le_coe, hsNN_coe]; exact (hsReal_lt_one hk).le.trans (by norm_num [T])
      have hpt := hω (sNN k) hs_le_T
      have hceil_eq : ⌈(sNN k : ℝ) / Δt⌉₊ = 1 := by
        have hdiv : (sNN k : ℝ) / Δt = sReal k := by rw [hsNN_coe]; simp [Δt]
        rw [hdiv]
        exact (Nat.ceil_eq_iff one_ne_zero).mpr
          ⟨by norm_num; exact hsReal_pos k, by exact_mod_cast (hsReal_lt_one hk).le⟩
      rw [hceil_eq] at hpt
      have hterm1 : Real.exp (2 * cumulativeContractionRate c (sNN k : ℝ)) *
          scaledDiffusionEnergy M σ c (sNN k : ℝ) ≤ sReal k := by
        have hpsi : cumulativeContractionRate c (sNN k : ℝ) = -sReal k := by
          rw [hsNN_coe]; simp [cumulativeContractionRate_def, c]
        have hexp1 : Real.exp (2 * cumulativeContractionRate c (sNN k : ℝ)) ≤ 1 := by
          rw [hpsi]; exact Real.exp_le_one_iff.mpr (by linarith [hsReal_pos k])
        have hΨ_le : scaledDiffusionEnergy M σ c (sNN k : ℝ) ≤ sReal k := by
          rw [scaledDiffusionEnergy_def, hsNN_coe,
            intervalIntegral.integral_congr fun τ _ ↦ hintegrand_eq τ]
          have hint : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-2 * A * τ))
              MeasureTheory.volume 0 (sReal k) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
          simpa using intervalIntegral.integral_mono_on (hsReal_pos k).le hint
            intervalIntegrable_const
            fun τ hτ ↦ Real.exp_le_one_iff.mpr (by nlinarith [hτ.1, hA_pos])
        have hΨ_nn : 0 ≤ scaledDiffusionEnergy M σ c (sNN k : ℝ) := by
          rw [scaledDiffusionEnergy_def]
          exact intervalIntegral.integral_nonneg (sNN k).coe_nonneg fun _ _ ↦
            mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
        exact (mul_le_of_le_one_left hΨ_nn hexp1).trans hΨ_le
      have hterm2 : ∫ τ in ((1 : ℕ) * Δt)..(((1 + 1 : ℕ) : ℝ) * Δt),
          effectiveDiffusionBound M σ τ ^ 2 *
            Real.exp (-2 * cumulativeContractionRate c τ) ≤ sReal k := by
        have hends : ((1 : ℕ) : ℝ) * Δt = 1 ∧ (((1 + 1 : ℕ) : ℝ) * Δt) = 2 := by norm_num [Δt]
        rw [hends.1, hends.2, intervalIntegral.integral_congr fun τ _ ↦ hintegrand_eq τ]
        have hint : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-2 * A * τ))
            MeasureTheory.volume 1 2 :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
        have hle_exp := intervalIntegral.integral_mono_on (by norm_num) hint
          (intervalIntegrable_const (c := Real.exp (-2 * A)))
          fun τ hτ ↦ Real.exp_le_exp.mpr (by nlinarith [hτ.1, hA_pos])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_exp
        exact (by linarith : ∫ τ in (1 : ℝ)..2, Real.exp (-2 * A * τ) ≤
          Real.exp (-2 * A)).trans (hexp_neg2A_le hk)
      have hrhs_le :
          (Real.sqrt (Real.exp (2 * cumulativeContractionRate c (sNN k : ℝ)) *
              scaledDiffusionEnergy M σ c (sNN k : ℝ)) +
            Real.sqrt (∫ τ in (((1 : ℕ) : ℝ) * Δt)..(((1 + 1 : ℕ) : ℝ) * Δt),
              effectiveDiffusionBound M σ τ ^ 2 *
                Real.exp (-2 * cumulativeContractionRate c τ))) * C ≤
          2 * C * Real.sqrt (sReal k) := by
        nlinarith [Real.sqrt_le_sqrt hterm1, Real.sqrt_le_sqrt hterm2]
      have hlhs_ge : (1 / 2 : ℝ) * |B 0 (sNN k) ω| ≤
          (M (sNN k : ℝ)).weightedNorm (stateAt X (sNN k) ω - x (sNN k : ℝ)) := by
        rw [Matrix.weightedNorm_def]
        have hdot := Matrix.inner_toEuclideanCLM (M (sNN k : ℝ))
          (stateAt X (sNN k) ω - x (sNN k : ℝ)) (stateAt X (sNN k) ω - x (sNN k : ℝ))
        rw [Matrix.toEuclideanCLM_apply] at hdot
        have hinner : ⟪stateAt X (sNN k) ω - x (sNN k : ℝ),
            (M (sNN k : ℝ)).toEuclideanLin (stateAt X (sNN k) ω - x (sNN k : ℝ))⟫_ℝ =
            (Real.exp (-(1 + A) * sReal k) * |B 0 (sNN k) ω|) ^ 2 := by
          rw [hdot, hsNN_coe]
          have hv0 : (stateAt X (sNN k) ω - x (sReal k)).ofLp 0 = B 0 (sNN k) ω := by
            change stateAt X (sNN k) ω 0 - 0 = _
            rw [stateAt_apply, sub_zero]
          simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.smul_apply,
            Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, hv0, mul_pow, sq_abs,
            ← Real.exp_nat_mul]
          ring_nf
        rw [hinner, Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
        have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 + A) * sReal k) := by
          have hprod_le : (1 + A) * sReal k ≤ 1 / 2 := by
            calc (1 + A) * sReal k ≤ (1 + A) * (1 / (2 * (1 + A))) :=
                  mul_le_mul_of_nonneg_left (hsReal_le_inv hk) (by positivity)
              _ = 1 / 2 := by field_simp [show (1 + A) ≠ 0 by positivity]
          linarith [Real.add_one_le_exp (-(1 + A) * sReal k)]
        exact mul_le_mul_of_nonneg_right hexp_ge (abs_nonneg _)
      linarith [hlhs_ge.trans (hpt.trans hrhs_le)]
    refine Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hk_mem ↦ ?_
    have hk_lt : k < K := Finset.mem_range.mp hk_mem
    have hb_succ := hB_bound hk_lt
    have hb_cur := hB_bound hk_lt.le
    have hs_rel : sReal (k + 1) = 4 * sReal k := by dsimp only [sReal]; rw [pow_succ]; ring
    have hsqrt_rel : Real.sqrt (sReal (k + 1)) = 2 * Real.sqrt (sReal k) := by
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs_rel, Real.sqrt_mul (by norm_num), hsqrt4]
    have hsqrt_diff : Real.sqrt (sReal (k + 1)) ≤
        2 * Real.sqrt ((sNN (k + 1) : ℝ) - (sNN k : ℝ)) := by
      have hdiff : (sNN (k + 1) : ℝ) - (sNN k : ℝ) = 3 * sReal k := by
        rw [hsNN_coe, hsNN_coe, hs_rel]; ring
      rw [hdiff, hsqrt_rel]
      linarith [Real.sqrt_le_sqrt (by linarith [hsReal_pos k] : sReal k ≤ 3 * sReal k)]
    have htri : |B 0 (sNN (k + 1)) ω - B 0 (sNN k) ω| ≤
        |B 0 (sNN (k + 1)) ω| + |B 0 (sNN k) ω| := abs_sub _ _
    dsimp only [Ek]
    simp only [Set.mem_ofPred_eq]
    nlinarith
  have hiInter_prob := wiener_increments_iInter_prob hsNN_lt (12 * C) K
  have hreal_iInter : P.real (⋂ k ∈ Finset.range K, Ek k) = q ^ K := by
    rw [Measure.real_def, hiInter_prob, ENNReal.toReal_pow]; rfl
  have hle_good : P.real {ω : MultiWienerSpace (Fin 1) | ∀ t ≤ T,
      (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤
        (Real.sqrt (Real.exp (2 * cumulativeContractionRate c (t : ℝ)) *
            scaledDiffusionEnergy M σ c (t : ℝ)) +
          Real.sqrt (∫ τ in ((⌈(t : ℝ) / Δt⌉₊ : ℝ) * Δt)..
              (((⌈(t : ℝ) / Δt⌉₊ + 1 : ℕ) : ℝ) * Δt),
            effectiveDiffusionBound M σ τ ^ 2 *
              Real.exp (-2 * cumulativeContractionRate c τ))) * C} ≤ q ^ K :=
    (measureReal_mono hsub_good).trans_eq hreal_iInter
  intro hcontra
  have hd : (1 : ℝ) - δ = 1 / 2 := by norm_num [δ]
  dsimp only [P, T, Δt, σ, δ, ε, C] at hle_good hK_lt hd hcontra
  linarith

end Papers.arxiv_2604_01403
