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

public import PaperLib.Optimization.OnlineConvex.FTRL
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Convex.Function
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensitivity Toy, Bilinear Game Dynamics, and Coverage Metrics

Formalization under standard Lean axioms of Appendices H–I (`subtex/convergence_toy.tex`,
`camera.tex`, Figures `f/cvg_fn.pdf`, `f/bilinear_plot.pdf`, `f/bilinear_iterates.pdf`) and
Appendix G.1 (`subtex/experiments.tex`, `\label{app:coverage_metrics}`) of `arXiv:2602.15817v1`.

## Main declarations

- **Polynomial sensitivity game**: `sensBox`, `sensPoly`, `sensObj`,
  `sensPoly_eq_completed_square`, `sensPoly_nonpos_of_mem`, `isSaddlePointOn_sensObj_iff`,
  `isSaddlePointOn_sensObj_of_mem`, `maximinValue_sensObj`, `minimaxValue_sensObj`,
  `sensObj_neg_half_neg_one`, `sensObj_half_one`, `not_convexOn_sensObj_slice`,
  `not_concaveOn_sensObj_slice`.
- **Bilinear game (GDA divergence vs. FTRL convergence)**: `bilinearPayoff`,
  `isSaddlePointOn_bilinearPayoff_iff`, `maximinValue_bilinearPayoff`,
  `minimaxValue_bilinearPayoff`, `gdaStep`, `gdaIter`, `gdaIter_normSq`,
  `tendsto_gdaIter_normSq_atTop`, `not_tendsto_gdaIter_zero`, `not_tendsto_gdaIter_fst_zero`,
  `isMinOn_bilinearPayoff_iff`, `isMaxOn_bilinearPayoff_iff`,
  `isMinOn_ftrlObj_halfSq_bilinear_iff`, `saddlePointDualityGap_bilinearPayoff`,
  `ftrl_bilinear_average_converges`, `ftrl_bilinear_maxmin_average_converges`.
- **Coverage evaluation metrics**: `safeAny`, `safetyRate`, `covGain`, `covLoss`,
  `uniqueCovRaw`, `uniqueCov`, `[0, 1]` bounds, pairwise disjointness of unique-coverage regions,
  sum bounds `sum_uniqueCovRaw_le_one` and `sum_uniqueCov_eq_one`, exact `0`/`1`
  characterizations (`safetyRate_eq_one_iff`, `safetyRate_eq_zero_iff`, `covGain_eq_one_iff`,
  `covGain_eq_zero_iff`, `covGain_eq_one_iff_ae_eq_of_ae_le`, `covLoss_eq_one_iff`,
  `covLoss_eq_zero_iff`, `uniqueCov_eq_zero_iff`, `uniqueCov_eq_one_of_superset`),
  `exists_uniqueCov_eq_one_not_superset`, and `coverageMetrics_fin4_witness`.

## Source correspondence

- `subtex/convergence_toy.tex:9-45` (`\label{eq:saddle_point_sense}`,
  Figure `f/cvg_fn.pdf`): `sensBox`, `sensPoly`, `sensObj`, `sensPoly_nonpos_of_mem`,
  `isSaddlePointOn_sensObj_iff`, `isSaddlePointOn_sensObj_of_mem`, `maximinValue_sensObj`,
  `minimaxValue_sensObj`, `not_convexOn_sensObj_slice`, `not_concaveOn_sensObj_slice`.
- `subtex/convergence_toy.tex:48-63` and `camera.tex:322-352`
  (Figures `f/bilinear_plot.pdf`, `f/bilinear_iterates.pdf`): `bilinearPayoff`,
  `isSaddlePointOn_bilinearPayoff_iff`, `gdaStep`, `gdaIter`, `gdaIter_normSq`,
  `not_tendsto_gdaIter_zero`, `isMinOn_bilinearPayoff_iff`, `ftrl_bilinear_average_converges`,
  `ftrl_bilinear_maxmin_average_converges`.
- `subtex/experiments.tex:3-50` (`\label{app:coverage_metrics}`):
  `safetyRate`, `covGain`, `covLoss`, `uniqueCovRaw`, `uniqueCov`, exact `0`/`1` characterizations,
  and the finite probability witnesses `exists_uniqueCov_eq_one_not_superset` and
  `coverageMetrics_fin4_witness`.

## Formalization notes

In `subtex/experiments.tex` (`arXiv:2602.15817v1`):
1. `subtex/experiments.tex:28` interprets `\mathrm{CovGain}_m = 1` as
   `\mathfrak{s}_m = \mathfrak{s}_{\mathrm{any}}`, i.e., every feasible parameter safe for some
   method is safe for `m`. This equivalence holds under the additional condition that `m` does not
   lose coverage relative to DR (`safeDRUnion ≤ᵐ[μ] safeSet m`, i.e., `covLoss = 0` when
   `μ safeDRUnion ≠ 0`, see `covGain_eq_one_iff_ae_eq_of_ae_le`); without it, `covGain = 1` can
   occur alongside positive `covLoss` (`coverageMetrics_fin4_witness`).
2. `subtex/experiments.tex:46` interprets `\mathrm{UniqueCov}_m = 1` as `safeSet m` being a
   superset of the safe set for all other methods. While this holds for two methods (and conversely
   every superset with positive unique coverage attains `1`, `uniqueCov_eq_one_of_superset`), with
   three or more methods `uniqueCov = 1` only requires every other method to have zero *unique*
   coverage, allowing two other methods to share a positive-measure safe region disjoint from
   `safeSet m` (`exists_uniqueCov_eq_one_not_superset`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2602_15817

/-! ### Section 1: Nonconvex-Nonconcave Polynomial Sensitivity Game -/

section SensitivityGame

/-- Symmetric compact strategy box `[-1, 1] ⊆ ℝ`. -/
def sensBox : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Definitional equality for `sensBox`. -/
theorem sensBox_def : sensBox = Set.Icc (-1 : ℝ) 1 := rfl

/-- Membership characterization for `sensBox`. -/
@[simp, grind =]
theorem mem_sensBox_iff {x : ℝ} : x ∈ sensBox ↔ -1 ≤ x ∧ x ≤ 1 := Iff.rfl

private lemma zero_mem_sensBox : (0 : ℝ) ∈ sensBox := ⟨by norm_num, by norm_num⟩
private lemma one_mem_sensBox : (1 : ℝ) ∈ sensBox := ⟨by norm_num, by norm_num⟩
private lemma neg_one_mem_sensBox : (-1 : ℝ) ∈ sensBox := ⟨by norm_num, by norm_num⟩

/-- Underlying polynomial `h(π, θ)` defining the nonconvex-nonconcave sensitivity toy game. -/
def sensPoly (π θ : ℝ) : ℝ :=
  -1296 * π ^ 4 + 36 * π ^ 2 - 216 * π ^ 2 * θ + 2592 * π ^ 3 * θ - 4

/-- Definitional equality for `sensPoly`. -/
theorem sensPoly_def :
    sensPoly = fun π θ : ℝ ↦
      -1296 * π ^ 4 + 36 * π ^ 2 - 216 * π ^ 2 * θ + 2592 * π ^ 3 * θ - 4 := rfl

/-- Pointwise evaluation formula for `sensPoly`. -/
@[simp, grind =]
theorem sensPoly_apply (π θ : ℝ) :
    sensPoly π θ = -1296 * π ^ 4 + 36 * π ^ 2 - 216 * π ^ 2 * θ + 2592 * π ^ 3 * θ - 4 := rfl

/-- Indicator objective `J(π, θ) = 1{h(π, θ) > 0}` on `ℝ × ℝ`. -/
noncomputable def sensObj (π θ : ℝ) : ℝ :=
  if 0 < sensPoly π θ then 1 else 0

/-- Definitional equality for `sensObj`. -/
theorem sensObj_def :
    sensObj = fun π θ : ℝ ↦ if 0 < sensPoly π θ then 1 else 0 := rfl

/-- Pointwise evaluation formula for `sensObj`. -/
@[simp, grind =]
theorem sensObj_apply (π θ : ℝ) :
    sensObj π θ = if 0 < sensPoly π θ then 1 else 0 := rfl

/-- `sensObj` takes values strictly in `{0, 1}`. -/
theorem sensObj_mem_zero_one (π θ : ℝ) : sensObj π θ = 0 ∨ sensObj π θ = 1 := by
  rw [sensObj_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Nonnegativity of `sensObj`. -/
theorem sensObj_nonneg (π θ : ℝ) : 0 ≤ sensObj π θ := by
  rcases sensObj_mem_zero_one π θ with h | h <;> linarith

/-- Upper bound `sensObj π θ ≤ 1`. -/
theorem sensObj_le_one (π θ : ℝ) : sensObj π θ ≤ 1 := by
  rcases sensObj_mem_zero_one π θ with h | h <;> linarith

/-- `sensObj π θ = 0` if and only if `sensPoly π θ ≤ 0`. -/
theorem sensObj_eq_zero_iff {π θ : ℝ} : sensObj π θ = 0 ↔ sensPoly π θ ≤ 0 := by
  rw [sensObj_apply]
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h2 ↦ absurd h h2.not_gt⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

/-- `sensObj π θ = 1` if and only if `0 < sensPoly π θ`. -/
theorem sensObj_eq_one_iff {π θ : ℝ} : sensObj π θ = 1 ↔ 0 < sensPoly π θ := by
  rw [sensObj_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hpos ↦ absurd hpos h⟩

/-- Completed-square decomposition of `sensPoly π θ`. -/
theorem sensPoly_eq_completed_square (π θ : ℝ) :
    sensPoly π θ = -(36 * π ^ 2 - 1 / 2) ^ 2 - 15 / 4 + 216 * π ^ 2 * (12 * π - 1) * θ := by
  rw [sensPoly_apply]
  ring

/-- Strictly negative upper bound on `sensPoly` over the strip `[-1 / 12, 1 / 8] × [-1, 1]`. -/
theorem sensPoly_neg_of_mem {π θ : ℝ}
    (hπ : π ∈ Set.Icc (-1 / 12 : ℝ) (1 / 8)) (hθ : θ ∈ sensBox) :
    sensPoly π θ < 0 := by
  rw [sensPoly_eq_completed_square]
  have hθ_abs : |θ| ≤ 1 := abs_le.mpr hθ
  have hsq : 0 ≤ (36 * π ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
  have hterm : 216 * π ^ 2 * (12 * π - 1) * θ < 15 / 4 := by
    have hle_abs : 216 * π ^ 2 * (12 * π - 1) * θ ≤ |216 * π ^ 2 * (12 * π - 1) * θ| :=
      le_abs_self _
    have habs_eq : |216 * π ^ 2 * (12 * π - 1) * θ| = 216 * π ^ 2 * |12 * π - 1| * |θ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 216 * π ^ 2)]
    have hmul_θ : 216 * π ^ 2 * |12 * π - 1| * |θ| ≤ 216 * π ^ 2 * |12 * π - 1| := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hθ_abs
        (by positivity : 0 ≤ 216 * π ^ 2 * |12 * π - 1|)
    rcases le_or_gt π 0 with hπ0 | hπ0
    · have hπ2 : π ^ 2 ≤ 1 / 144 := by nlinarith [hπ.1]
      have hlin : |12 * π - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hπ.1], by linarith⟩
      have hbd : 216 * π ^ 2 * |12 * π - 1| ≤ 3 := by nlinarith [sq_nonneg π]
      linarith
    · have hπ2 : π ^ 2 ≤ 1 / 64 := by nlinarith [hπ.2]
      have hlin : |12 * π - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hπ.2]⟩
      have hbd : 216 * π ^ 2 * |12 * π - 1| ≤ 27 / 8 := by nlinarith [sq_nonneg π]
      linarith
  linarith

/-- Nonpositivity of `sensPoly` on `[-1 / 12, 1 / 8] × [-1, 1]`. -/
theorem sensPoly_nonpos_of_mem :
    ∀ π ∈ Set.Icc (-1 / 12 : ℝ) (1 / 8), ∀ θ ∈ sensBox, sensPoly π θ ≤ 0 :=
  fun _ hπ _ hθ ↦ (sensPoly_neg_of_mem hπ hθ).le

/-- On the saddle strip `[-1 / 12, 1 / 8] × [-1, 1]`, `sensObj` vanishes identically. -/
theorem sensObj_eq_zero_of_mem {π θ : ℝ}
    (hπ : π ∈ Set.Icc (-1 / 12 : ℝ) (1 / 8)) (hθ : θ ∈ sensBox) :
    sensObj π θ = 0 :=
  sensObj_eq_zero_iff.mpr (sensPoly_nonpos_of_mem π hπ θ hθ)

/-- Saddle-point characterization for `sensObj` on `sensBox × sensBox`: `(πStar, θStar)` is a
saddle point on `sensBox × sensBox` if and only if `sensPoly πStar θ ≤ 0` for all `θ ∈ sensBox`. -/
theorem isSaddlePointOn_sensObj_iff (πStar θStar : ℝ) :
    IsSaddlePointOn sensBox sensBox sensObj πStar θStar ↔ ∀ θ ∈ sensBox, sensPoly πStar θ ≤ 0 := by
  constructor
  · intro hsaddle θ hθ
    have hle : sensObj πStar θ ≤ sensObj 0 θStar := hsaddle 0 zero_mem_sensBox θ hθ
    have h0 : sensObj 0 θStar = 0 := by rw [sensObj_eq_zero_iff, sensPoly_apply]; norm_num
    rw [h0] at hle
    exact sensObj_eq_zero_iff.mp (le_antisymm hle (sensObj_nonneg πStar θ))
  · intro hnonpos π _ θ hθ
    rw [sensObj_eq_zero_iff.mpr (hnonpos θ hθ)]
    exact sensObj_nonneg π θStar

/-- Every pair `(πStar, θStar) ∈ [-1 / 12, 1 / 8] × [-1, 1]` lies in `sensBox × sensBox` and is a
saddle point of `sensObj` on `sensBox × sensBox`. -/
theorem isSaddlePointOn_sensObj_of_mem {πStar θStar : ℝ}
    (hπ : πStar ∈ Set.Icc (-1 / 12 : ℝ) (1 / 8)) (hθ : θStar ∈ sensBox) :
    πStar ∈ sensBox ∧ θStar ∈ sensBox ∧ IsSaddlePointOn sensBox sensBox sensObj πStar θStar :=
  ⟨⟨by linarith [hπ.1], by linarith [hπ.2]⟩, hθ,
    (isSaddlePointOn_sensObj_iff πStar θStar).mpr (sensPoly_nonpos_of_mem πStar hπ)⟩

/-- The maximin lower value of `sensObj` on `sensBox × sensBox` is `0`. -/
theorem maximinValue_sensObj : GameTheory.maximinValue sensBox sensBox sensObj = 0 := by
  have hsaddle : IsSaddlePointOn sensBox sensBox sensObj 0 0 :=
    (isSaddlePointOn_sensObj_of_mem ⟨by norm_num, by norm_num⟩ zero_mem_sensBox).2.2
  have hval := GameTheory.maximinValue_eq_of_isSaddlePointOn zero_mem_sensBox zero_mem_sensBox
    hsaddle fun θ _ ↦ ⟨0, by rintro _ ⟨π, -, rfl⟩; exact sensObj_nonneg π θ⟩
  have h00 : sensObj 0 0 = 0 := by rw [sensObj_eq_zero_iff, sensPoly_apply]; norm_num
  exact hval.trans h00

/-- The minimax upper value of `sensObj` on `sensBox × sensBox` is `0`. -/
theorem minimaxValue_sensObj : GameTheory.minimaxValue sensBox sensBox sensObj = 0 := by
  have hsaddle : IsSaddlePointOn sensBox sensBox sensObj 0 0 :=
    (isSaddlePointOn_sensObj_of_mem ⟨by norm_num, by norm_num⟩ zero_mem_sensBox).2.2
  have hval := GameTheory.minimaxValue_eq_of_isSaddlePointOn zero_mem_sensBox zero_mem_sensBox
    hsaddle fun π _ ↦ ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact sensObj_le_one π θ⟩
  have h00 : sensObj 0 0 = 0 := by rw [sensObj_eq_zero_iff, sensPoly_apply]; norm_num
  exact hval.trans h00

/-- Witness in the lower-left active region `sensObj = 1`: `sensObj (-1 / 2) (-1) = 1`. -/
theorem sensObj_neg_half_neg_one : sensObj (-1 / 2) (-1) = 1 := by
  rw [sensObj_eq_one_iff, sensPoly_apply]; norm_num

/-- Witness in the upper-right active region `sensObj = 1`: `sensObj (1 / 2) 1 = 1`. -/
theorem sensObj_half_one : sensObj (1 / 2) 1 = 1 := by
  rw [sensObj_eq_one_iff, sensPoly_apply]; norm_num

/-- Non-convexity of `π ↦ sensObj π (3 / 10)` on `sensBox`, witnessed at `0, 1 / 2, 1`. -/
theorem not_convexOn_sensObj_slice : ¬ ConvexOn ℝ sensBox (fun π ↦ sensObj π (3 / 10)) := by
  intro hconv
  have h := hconv.2 zero_mem_sensBox one_mem_sensBox (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have h0 : sensObj 0 (3 / 10) = 0 := by rw [sensObj_eq_zero_iff, sensPoly_apply]; norm_num
  have h1 : sensObj 1 (3 / 10) = 0 := by rw [sensObj_eq_zero_iff, sensPoly_apply]; norm_num
  have hm : sensObj (1 / 2) (3 / 10) = 1 := by rw [sensObj_eq_one_iff, sensPoly_apply]; norm_num
  have hmid : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2 := by norm_num
  rw [hmid, h0, h1, hm] at h
  linarith

/-- Non-concavity of `θ ↦ sensObj (1 / 2) θ` on `sensBox`, witnessed at `0, 1 / 4, 1` with weights
`3 / 4, 1 / 4`. -/
theorem not_concaveOn_sensObj_slice : ¬ ConcaveOn ℝ sensBox (fun θ ↦ sensObj (1 / 2) θ) := by
  intro hconc
  have h := hconc.2 zero_mem_sensBox one_mem_sensBox (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  simp only [smul_eq_mul] at h
  have h0 : sensObj (1 / 2) 0 = 0 := by rw [sensObj_eq_zero_iff, sensPoly_apply]; norm_num
  have h1 : sensObj (1 / 2) 1 = 1 := sensObj_half_one
  have hm : sensObj (1 / 2) (1 / 4) = 0 := by rw [sensObj_eq_zero_iff, sensPoly_apply]; norm_num
  have hmid : (3 / 4 : ℝ) * 0 + (1 / 4 : ℝ) * 1 = 1 / 4 := by norm_num
  rw [hmid, h0, h1, hm] at h
  linarith

end SensitivityGame

/-! ### Section 2: Bilinear Game — GDA Divergence vs. FTRL Convergence -/

section BilinearGame

/-- Bilinear two-player payoff kernel `π * θ`. -/
def bilinearPayoff (π θ : ℝ) : ℝ := π * θ

/-- Definitional equality for `bilinearPayoff`. -/
theorem bilinearPayoff_def : bilinearPayoff = fun π θ : ℝ ↦ π * θ := rfl

/-- Pointwise evaluation formula for `bilinearPayoff`. -/
@[simp, grind =]
theorem bilinearPayoff_apply (π θ : ℝ) : bilinearPayoff π θ = π * θ := rfl

/-- Uniqueness of the saddle point `(0, 0)` for `bilinearPayoff` on `sensBox × sensBox`. -/
theorem isSaddlePointOn_bilinearPayoff_iff (π θ : ℝ) :
    IsSaddlePointOn sensBox sensBox bilinearPayoff π θ ↔ π = 0 ∧ θ = 0 := by
  constructor
  · intro hsaddle
    have hπ1 : π * 1 ≤ 0 * θ := hsaddle 0 zero_mem_sensBox 1 one_mem_sensBox
    have hπ2 : π * (-1) ≤ 0 * θ := hsaddle 0 zero_mem_sensBox (-1) neg_one_mem_sensBox
    have hθ1 : π * 0 ≤ 1 * θ := hsaddle 1 one_mem_sensBox 0 zero_mem_sensBox
    have hθ2 : π * 0 ≤ (-1) * θ := hsaddle (-1) neg_one_mem_sensBox 0 zero_mem_sensBox
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩ x _ y _
    simp

/-- Maximin value of `bilinearPayoff` on `sensBox × sensBox` is `0`. -/
theorem maximinValue_bilinearPayoff :
    GameTheory.maximinValue sensBox sensBox bilinearPayoff = 0 :=
  Optimization.ftrl_bilinear_saddlePoint_witness.2.1

/-- Minimax value of `bilinearPayoff` on `sensBox × sensBox` is `0`. -/
theorem minimaxValue_bilinearPayoff :
    GameTheory.minimaxValue sensBox sensBox bilinearPayoff = 0 :=
  Optimization.ftrl_bilinear_saddlePoint_witness.2.2.1

/-- Simultaneous Gradient Descent-Ascent step with step size `η` on the bilinear game:
`p ↦ (p.1 + η * p.2, p.2 - η * p.1)`. -/
def gdaStep (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + η * p.2, p.2 - η * p.1)

/-- Definitional equality for `gdaStep`. -/
theorem gdaStep_def (η : ℝ) :
    gdaStep η = fun p : ℝ × ℝ ↦ (p.1 + η * p.2, p.2 - η * p.1) := rfl

/-- Evaluation formula for `gdaStep`. -/
@[simp, grind =]
theorem gdaStep_apply (η : ℝ) (p : ℝ × ℝ) :
    gdaStep η p = (p.1 + η * p.2, p.2 - η * p.1) := rfl

/-- `k`-step iterate of simultaneous GDA starting from `p₀`. -/
def gdaIter (η : ℝ) (p₀ : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  (gdaStep η)^[k] p₀

/-- Definitional equality for `gdaIter`. -/
theorem gdaIter_def (η : ℝ) (p₀ : ℝ × ℝ) :
    gdaIter η p₀ = fun k : ℕ ↦ (gdaStep η)^[k] p₀ := rfl

/-- Base step `gdaIter η p₀ 0 = p₀`. -/
@[simp, grind =]
theorem gdaIter_zero (η : ℝ) (p₀ : ℝ × ℝ) : gdaIter η p₀ 0 = p₀ := rfl

/-- Recurrence relation `gdaIter η p₀ (k + 1) = gdaStep η (gdaIter η p₀ k)`. -/
@[simp, grind =]
theorem gdaIter_succ (η : ℝ) (p₀ : ℝ × ℝ) (k : ℕ) :
    gdaIter η p₀ (k + 1) = gdaStep η (gdaIter η p₀ k) :=
  Function.iterate_succ_apply' (gdaStep η) k p₀

/-- One-step squared Euclidean norm expansion under `gdaStep`. -/
theorem gdaStep_normSq (η : ℝ) (p : ℝ × ℝ) :
    (gdaStep η p).1 ^ 2 + (gdaStep η p).2 ^ 2 = (1 + η ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
  simp only [gdaStep_apply]
  ring

/-- Exact exponential norm-squared growth along simultaneous GDA iterates:
`‖gdaIter η p₀ k‖₂² = (1 + η ^ 2) ^ k * ‖p₀‖₂²`. -/
theorem gdaIter_normSq (η : ℝ) (p₀ : ℝ × ℝ) (k : ℕ) :
    (gdaIter η p₀ k).1 ^ 2 + (gdaIter η p₀ k).2 ^ 2 =
      (1 + η ^ 2) ^ k * (p₀.1 ^ 2 + p₀.2 ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [gdaIter_succ, gdaStep_normSq, ih]; ring

/-- Whenever `η ≠ 0` and `p₀ ≠ (0, 0)`, the squared norm of simultaneous GDA iterates diverges to
`+∞`. -/
theorem tendsto_gdaIter_normSq_atTop {η : ℝ} {p₀ : ℝ × ℝ} (hη : η ≠ 0) (hp₀ : p₀ ≠ (0, 0)) :
    Tendsto (fun k : ℕ ↦ (gdaIter η p₀ k).1 ^ 2 + (gdaIter η p₀ k).2 ^ 2) atTop atTop := by
  have hbase : 1 < 1 + η ^ 2 := by linarith [sq_pos_of_ne_zero hη]
  have hnorm0 : 0 < p₀.1 ^ 2 + p₀.2 ^ 2 := by
    by_contra hle
    have hle' : p₀.1 ^ 2 + p₀.2 ^ 2 ≤ 0 := not_lt.mp hle
    exact hp₀ (Prod.ext (by nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2])
      (by nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2]))
  simpa only [gdaIter_normSq] using
    (tendsto_pow_atTop_atTop_of_one_lt hbase).atTop_mul_const hnorm0

/-- Whenever `η ≠ 0` and `p₀ ≠ (0, 0)`, simultaneous GDA iterates fail to converge to `(0, 0)`. -/
theorem not_tendsto_gdaIter_zero {η : ℝ} {p₀ : ℝ × ℝ} (hη : η ≠ 0) (hp₀ : p₀ ≠ (0, 0)) :
    ¬ Tendsto (gdaIter η p₀) atTop (𝓝 (0, 0)) := by
  intro htend
  have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have h0 : Tendsto (fun k : ℕ ↦ (gdaIter η p₀ k).1 ^ 2 + (gdaIter η p₀ k).2 ^ 2)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hcont.tendsto (0, 0)).comp htend
  exact not_tendsto_atTop_of_tendsto_nhds h0 (tendsto_gdaIter_normSq_atTop hη hp₀)

/-- Whenever `η ≠ 0` and `p₀ ≠ (0, 0)`, even the first coordinate `(gdaIter η p₀ k).1` fails to
converge to `0`. -/
theorem not_tendsto_gdaIter_fst_zero {η : ℝ} {p₀ : ℝ × ℝ} (hη : η ≠ 0) (hp₀ : p₀ ≠ (0, 0)) :
    ¬ Tendsto (fun k : ℕ ↦ (gdaIter η p₀ k).1) atTop (𝓝 0) := by
  intro hfst
  have hshift : Tendsto (fun k : ℕ ↦ (gdaIter η p₀ (k + 1)).1) atTop (𝓝 0) :=
    hfst.comp (tendsto_add_atTop_nat 1)
  have hsnd_eq : (fun k : ℕ ↦ (gdaIter η p₀ k).2) =
      fun k : ℕ ↦ η⁻¹ * ((gdaIter η p₀ (k + 1)).1 - (gdaIter η p₀ k).1) := by
    ext k; rw [gdaIter_succ, gdaStep_apply]; field_simp [hη]; ring
  have hsnd : Tendsto (fun k : ℕ ↦ (gdaIter η p₀ k).2) atTop (𝓝 0) := by
    rw [hsnd_eq]
    simpa using (tendsto_const_nhds.mul (hshift.sub hfst))
  exact not_tendsto_gdaIter_zero hη hp₀ (hfst.prodMk_nhds hsnd)

private lemma abs_mul_le_of_mem_sensBox (a : ℝ) {b : ℝ} (hb : b ∈ sensBox) :
    |a * b| ≤ |a| := by
  calc |a * b| = |a| * |b| := abs_mul a b
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hb) (abs_nonneg a)
    _ = |a| := mul_one _

/-- Characterization of best-response minimizers `θ ∈ argmin_{θ' ∈ [-1, 1]} π * θ'`. -/
theorem isMinOn_bilinearPayoff_iff {π θ : ℝ} (hθ : θ ∈ sensBox) :
    IsMinOn (bilinearPayoff π) sensBox θ ↔ π * θ = -|π| := by
  constructor
  · intro hmin
    have hneg : π * θ ≤ -π := by simpa using hmin neg_one_mem_sensBox
    have hpos : π * θ ≤ π := by simpa using hmin one_mem_sensBox
    have hupp : π * θ ≤ -|π| := by
      rcases le_or_gt 0 π with h0 | h0
      · rw [abs_of_nonneg h0]; exact hneg
      · rw [abs_of_neg h0]; linarith
    exact le_antisymm hupp (abs_le.mp (abs_mul_le_of_mem_sensBox π hθ)).1
  · intro heq y hy
    simpa [bilinearPayoff_apply, heq] using (abs_le.mp (abs_mul_le_of_mem_sensBox π hy)).1

/-- Characterization of best-response maximizers `θ ∈ argmax_{θ' ∈ [-1, 1]} π * θ'`. -/
theorem isMaxOn_bilinearPayoff_iff {π θ : ℝ} (hθ : θ ∈ sensBox) :
    IsMaxOn (bilinearPayoff π) sensBox θ ↔ π * θ = |π| := by
  constructor
  · intro hmax
    have hpos : π ≤ π * θ := by simpa using hmax one_mem_sensBox
    have hneg : -π ≤ π * θ := by simpa using hmax neg_one_mem_sensBox
    have hlow : |π| ≤ π * θ := by
      rcases le_or_gt 0 π with h0 | h0
      · rw [abs_of_nonneg h0]; exact hpos
      · rw [abs_of_neg h0]; linarith
    exact le_antisymm (abs_le.mp (abs_mul_le_of_mem_sensBox π hθ)).2 hlow
  · intro heq y hy
    simpa [bilinearPayoff_apply, heq] using (abs_le.mp (abs_mul_le_of_mem_sensBox π hy)).2

/-- Closed-form projection formula for the quadratic-regularized FTRL update on `sensBox` against
linear bilinear losses `x ↦ bilinearPayoff x (θ s)`. -/
theorem isMinOn_ftrlObj_halfSq_bilinear_iff {θ : ℕ → ℝ} {η : ℝ} (hη : 0 < η) {t : ℕ}
    {π : ℝ} (hπ : π ∈ sensBox) :
    IsMinOn (Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
        (fun s x ↦ bilinearPayoff x (θ s)) t) sensBox π ↔
      π = max (-1 : ℝ) (min 1 (-(η * ∑ s ∈ Finset.range t, θ s))) := by
  let S : ℝ := ∑ s ∈ Finset.range t, θ s
  let πStar : ℝ := max (-1 : ℝ) (min 1 (-(η * S)))
  have hπStar_mem : πStar ∈ sensBox := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcomplete : ∀ z : ℝ,
      Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η (fun s x ↦ bilinearPayoff x (θ s)) t z =
        η⁻¹ / 2 * (z + η * S) ^ 2 - η * S ^ 2 / 2 := fun z ↦ by
    rw [Optimization.ftrlObj_apply]
    have hsum : ∑ s ∈ Finset.range t, bilinearPayoff z (θ s) = z * S := by
      simp [bilinearPayoff_apply, S, Finset.mul_sum]
    rw [hsum]
    field_simp [hη.ne']
    ring
  have hπStar_sq : ∀ z ∈ sensBox, (πStar + η * S) ^ 2 ≤ (z + η * S) ^ 2 := fun z hz ↦ by
    rcases le_total (-(η * S)) (-1 : ℝ) with hlow | hlow
    · have hval : πStar = -1 := by
        simp only [πStar, min_eq_right (by linarith : -(η * S) ≤ 1), max_eq_left hlow]
      rw [hval]
      exact pow_le_pow_left₀ (by linarith) (by linarith [hz.1]) 2
    · rcases le_total 1 (-(η * S)) with hhigh | hhigh
      · have hval : πStar = 1 := by
          simp only [πStar, min_eq_left hhigh, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        rw [hval]
        have h0 : 0 ≤ -(1 + η * S) := by linarith
        have h1 : -(1 + η * S) ≤ -(z + η * S) := by linarith [hz.2]
        calc (1 + η * S) ^ 2 = (-(1 + η * S)) ^ 2 := (neg_sq _).symm
          _ ≤ (-(z + η * S)) ^ 2 := pow_le_pow_left₀ h0 h1 2
          _ = (z + η * S) ^ 2 := neg_sq _
      · have hval : πStar = -(η * S) := by
          simp only [πStar, min_eq_right hhigh, max_eq_right hlow]
        rw [hval, neg_add_cancel, zero_pow (by norm_num)]
        exact sq_nonneg _
  have hπStar_min : IsMinOn (Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
      (fun s x ↦ bilinearPayoff x (θ s)) t) sensBox πStar := fun z hz ↦ by
    change Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
        (fun s x ↦ bilinearPayoff x (θ s)) t πStar ≤
      Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η (fun s x ↦ bilinearPayoff x (θ s)) t z
    rw [hcomplete πStar, hcomplete z]
    linarith [mul_le_mul_of_nonneg_left (hπStar_sq z hz) (by positivity : 0 ≤ η⁻¹ / 2)]
  constructor
  · intro hmin
    have h1 : Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
        (fun s x ↦ bilinearPayoff x (θ s)) t π ≤
      Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
        (fun s x ↦ bilinearPayoff x (θ s)) t πStar := hmin hπStar_mem
    have h2 : Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
        (fun s x ↦ bilinearPayoff x (θ s)) t πStar ≤
      Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
        (fun s x ↦ bilinearPayoff x (θ s)) t π := hπStar_min hπ
    rw [hcomplete π, hcomplete πStar] at h1 h2
    have hfac : 0 < η⁻¹ / 2 := by positivity
    have hsq_eq : (π + η * S) ^ 2 = (πStar + η * S) ^ 2 := by nlinarith
    rcases mul_eq_zero.mp (by linarith : (π - πStar) * (π + πStar + 2 * (η * S)) = 0) with
        hzero | hsum0
    · linarith
    · have hmid_min : Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
          (fun s x ↦ bilinearPayoff x (θ s)) t πStar ≤
        Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0 η
          (fun s x ↦ bilinearPayoff x (θ s)) t ((π + πStar) / 2) :=
        hπStar_min ⟨by linarith [hπ.1, hπStar_mem.1], by linarith [hπ.2, hπStar_mem.2]⟩
      rw [hcomplete ((π + πStar) / 2), hcomplete πStar] at hmid_min
      have hsq_mid : ((π + πStar) / 2 + η * S) ^ 2 = 0 := by
        rw [show (π + πStar) / 2 + η * S = 0 by linarith, zero_pow (by norm_num)]
      have hsq_star : (πStar + η * S) ^ 2 = 0 := by
        have hle : (πStar + η * S) ^ 2 ≤ ((π + πStar) / 2 + η * S) ^ 2 := by nlinarith
        rw [hsq_mid] at hle
        exact le_antisymm hle (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hsq_star]
  · intro h
    simpa [h] using hπStar_min

/-- Exact duality-gap formula for `bilinearPayoff` on `sensBox × sensBox`:
`saddlePointDualityGap sensBox sensBox bilinearPayoff x y = |x| + |y|`. -/
theorem saddlePointDualityGap_bilinearPayoff (x y : ℝ) :
    Optimization.saddlePointDualityGap sensBox sensBox bilinearPayoff x y = |x| + |y| := by
  have hsup : sSup ((fun v ↦ bilinearPayoff x v) '' sensBox) = |x| := by
    have hle : ∀ v ∈ sensBox, x * v ≤ |x| := fun v hv ↦
      (abs_le.mp (abs_mul_le_of_mem_sensBox x hv)).2
    refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_sensBox⟩)
      (by rintro _ ⟨v, hv, rfl⟩; exact hle v hv)) ?_
    have hbdd : BddAbove ((fun v ↦ bilinearPayoff x v) '' sensBox) :=
      ⟨|x|, by rintro _ ⟨v, hv, rfl⟩; exact hle v hv⟩
    rcases le_or_gt 0 x with hx | hx
    · simpa [abs_of_nonneg hx] using le_csSup hbdd ⟨1, one_mem_sensBox, rfl⟩
    · simpa [abs_of_neg hx] using le_csSup hbdd ⟨-1, neg_one_mem_sensBox, rfl⟩
  have hinf : sInf ((fun u ↦ bilinearPayoff u y) '' sensBox) = -|y| := by
    have hge : ∀ u ∈ sensBox, -|y| ≤ u * y := fun u hu ↦ by
      have h := (abs_le.mp (abs_mul_le_of_mem_sensBox y hu)).1
      linarith [mul_comm u y]
    refine le_antisymm ?_ (le_csInf (Set.Nonempty.image _ ⟨0, zero_mem_sensBox⟩)
      (by rintro _ ⟨u, hu, rfl⟩; exact hge u hu))
    have hbdd : BddBelow ((fun u ↦ bilinearPayoff u y) '' sensBox) :=
      ⟨-|y|, by rintro _ ⟨u, hu, rfl⟩; exact hge u hu⟩
    rcases le_or_gt 0 y with hy | hy
    · simpa [abs_of_nonneg hy] using csInf_le hbdd ⟨-1, neg_one_mem_sensBox, rfl⟩
    · simpa [abs_of_neg hy] using csInf_le hbdd ⟨1, one_mem_sensBox, rfl⟩
  rw [Optimization.saddlePointDualityGap_apply, hsup, hinf]
  ring

/-- Bridge to `Optimization.ftrl_bilinear_saddlePoint_witness`: there exists a quadratic-regularized
FTRL + best-response trajectory `(π, θ)` on `sensBox × sensBox` whose average-iterate duality gap
and average iterates converge to `0` at the unique saddle point `(0, 0)`. -/
theorem ftrl_bilinear_average_converges :
    ∃ (π θ : ℕ → ℝ),
      (∀ t, π t ∈ sensBox ∧
        IsMinOn (Optimization.ftrlObj (fun x : ℝ ↦ x ^ 2 / 2) 0
          (Optimization.ftrlSqrtStep 1 1 1 t) (fun s x ↦ bilinearPayoff x (θ s)) t)
          sensBox (π t)) ∧
      (∀ t, θ t ∈ sensBox ∧ IsMaxOn (bilinearPayoff (π t)) sensBox (θ t)) ∧
      Tendsto (fun T : ℕ ↦ Optimization.saddlePointDualityGap sensBox sensBox bilinearPayoff
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, π t) ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ t))
        atTop (𝓝 0) ∧
      Tendsto (fun T : ℕ ↦
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, π t, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ t))
        atTop (𝓝 (0, 0)) := by
  obtain ⟨_, _, _, π, θ, hπ, hθ, htend⟩ := Optimization.ftrl_bilinear_saddlePoint_witness
  have htend' : Tendsto (fun T : ℕ ↦ Optimization.saddlePointDualityGap sensBox sensBox
      bilinearPayoff ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, π t)
      ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ t)) atTop (𝓝 0) := by
    simpa only [smul_eq_mul, sensBox_def, bilinearPayoff_def] using htend
  have hgap : Tendsto (fun T : ℕ ↦
      |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, π t| + |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ t|)
      atTop (𝓝 0) := by
    simpa only [saddlePointDualityGap_bilinearPayoff] using htend'
  have hfst : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, π t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
      (fun _ ↦ abs_nonneg _) (fun _ ↦ le_add_of_nonneg_right (abs_nonneg _))
  have hsnd : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
      (fun _ ↦ abs_nonneg _) (fun _ ↦ le_add_of_nonneg_left (abs_nonneg _))
  exact ⟨π, θ, hπ, hθ, htend', hfst.prodMk_nhds hsnd⟩

/-- Maximin formulation (`max_{π ∈ [-1, 1]} min_{θ ∈ [-1, 1]} π * θ`): there exists an FTRL-ascent
policy sequence `π` paired with best-response minimizers `θ t ∈ argmin_{θ' ∈ [-1, 1]} π t * θ'`
whose average iterates converge to `(0, 0)`. -/
theorem ftrl_bilinear_maxmin_average_converges :
    ∃ (π θ : ℕ → ℝ),
      (∀ t, π t ∈ sensBox ∧
        IsMaxOn (fun x : ℝ ↦ -(Optimization.ftrlSqrtStep 1 1 1 t)⁻¹ * (x ^ 2 / 2) +
            ∑ s ∈ Finset.range t, bilinearPayoff x (θ s))
          sensBox (π t)) ∧
      (∀ t, θ t ∈ sensBox ∧ IsMinOn (bilinearPayoff (π t)) sensBox (θ t)) ∧
      Tendsto (fun T : ℕ ↦
          ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, π t, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ t))
        atTop (𝓝 (0, 0)) := by
  obtain ⟨π, θ, hπ, hθ, _, htend⟩ := ftrl_bilinear_average_converges
  let θ' : ℕ → ℝ := fun t ↦ -(θ t)
  refine ⟨π, θ', fun t ↦ ⟨(hπ t).1, fun x hx ↦ ?_⟩, fun t ↦ ⟨?_, fun y hy ↦ ?_⟩, ?_⟩
  · have hmin_obj : Optimization.ftrlObj (fun z : ℝ ↦ z ^ 2 / 2) 0
        (Optimization.ftrlSqrtStep 1 1 1 t) (fun s z ↦ bilinearPayoff z (θ s)) t (π t) ≤
      Optimization.ftrlObj (fun z : ℝ ↦ z ^ 2 / 2) 0
        (Optimization.ftrlSqrtStep 1 1 1 t) (fun s z ↦ bilinearPayoff z (θ s)) t x :=
      (hπ t).2 hx
    have hmin : (Optimization.ftrlSqrtStep 1 1 1 t)⁻¹ * (π t ^ 2 / 2) +
        ∑ s ∈ Finset.range t, bilinearPayoff (π t) (θ s) ≤
        (Optimization.ftrlSqrtStep 1 1 1 t)⁻¹ * (x ^ 2 / 2) +
          ∑ s ∈ Finset.range t, bilinearPayoff x (θ s) := by
      simpa only [Optimization.ftrlObj_apply, sub_zero] using hmin_obj
    have hsum_eq : ∀ z : ℝ,
        ∑ s ∈ Finset.range t, bilinearPayoff z (θ' s) =
          -(∑ s ∈ Finset.range t, bilinearPayoff z (θ s)) := fun z ↦ by
      simp [θ', bilinearPayoff_apply, Finset.sum_neg_distrib]
    change -(Optimization.ftrlSqrtStep 1 1 1 t)⁻¹ * (x ^ 2 / 2) +
        ∑ s ∈ Finset.range t, bilinearPayoff x (θ' s) ≤
      -(Optimization.ftrlSqrtStep 1 1 1 t)⁻¹ * (π t ^ 2 / 2) +
        ∑ s ∈ Finset.range t, bilinearPayoff (π t) (θ' s)
    rw [hsum_eq x, hsum_eq (π t)]
    linarith
  · exact ⟨by linarith [(hθ t).1.2], by linarith [(hθ t).1.1]⟩
  · have hmax : π t * (-y) ≤ π t * θ t :=
      (hθ t).2 (⟨by linarith [hy.2], by linarith [hy.1]⟩ : -y ∈ sensBox)
    change π t * θ' t ≤ π t * y
    dsimp only [θ']
    linarith
  · have hfst : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, π t) atTop (𝓝 0) :=
      (continuous_fst.tendsto (0, 0)).comp htend
    have hsnd : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ' t) atTop (𝓝 0) := by
      have hsnd0 := (continuous_snd.tendsto (0, 0)).comp htend
      rw [show (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ' t) =
          fun T : ℕ ↦ -((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, θ t) by
        ext T; simp [θ', Finset.sum_neg_distrib]]
      simpa using hsnd0.neg
    exact hfst.prodMk_nhds hsnd

end BilinearGame

/-! ### Section 3: Coverage Evaluation Metrics -/

section CoverageMetrics

/-- Union of safe parameter sets over all evaluated methods `m : M`. -/
def safeAny {Θ M : Type*} (safeSet : M → Set Θ) : Set Θ :=
  ⋃ m : M, safeSet m

/-- Definitional equality for `safeAny`. -/
theorem safeAny_def {Θ M : Type*} (safeSet : M → Set Θ) :
    safeAny safeSet = ⋃ m : M, safeSet m := rfl

/-- Membership characterization for `safeAny`. -/
@[simp, grind =]
theorem mem_safeAny_iff {Θ M : Type*} (safeSet : M → Set Θ) (θ : Θ) :
    θ ∈ safeAny safeSet ↔ ∃ m : M, θ ∈ safeSet m :=
  Set.mem_iUnion

/-- Safety Rate of method `m`: conditional probability that `m` is safe given at least one method
is safe. -/
noncomputable def safetyRate {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) : ℝ :=
  (μ[safeSet m | ⋃ m' : M, safeSet m']).toReal

/-- Definitional equality for `safetyRate`. -/
theorem safetyRate_def {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) :
    safetyRate μ safeSet m = (μ[safeSet m | ⋃ m' : M, safeSet m']).toReal := rfl

/-- Pointwise evaluation formula for `safetyRate`. -/
@[simp, grind =]
theorem safetyRate_apply {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) :
    safetyRate μ safeSet m = (μ[safeSet m | ⋃ m' : M, safeSet m']).toReal := rfl

/-- Coverage Gain vs DR of method `m`: conditional probability that `m` is safe given some
method is safe and DR is unsafe across all seeds. -/
noncomputable def covGain {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) : ℝ :=
  (μ[safeSet m | (⋃ m' : M, safeSet m') \ safeDRUnion]).toReal

/-- Definitional equality for `covGain`. -/
theorem covGain_def {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) :
    covGain μ safeSet safeDRUnion m =
      (μ[safeSet m | (⋃ m' : M, safeSet m') \ safeDRUnion]).toReal := rfl

/-- Pointwise evaluation formula for `covGain`. -/
@[simp, grind =]
theorem covGain_apply {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) :
    covGain μ safeSet safeDRUnion m =
      (μ[safeSet m | (⋃ m' : M, safeSet m') \ safeDRUnion]).toReal := rfl

/-- Coverage Loss vs DR of method `m`: conditional probability that `m` is unsafe given DR is safe
for at least one seed. -/
noncomputable def covLoss {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) : ℝ :=
  (μ[(safeSet m)ᶜ | safeDRUnion]).toReal

/-- Definitional equality for `covLoss`. -/
theorem covLoss_def {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) :
    covLoss μ safeSet safeDRUnion m = (μ[(safeSet m)ᶜ | safeDRUnion]).toReal := rfl

/-- Pointwise evaluation formula for `covLoss`. -/
@[simp, grind =]
theorem covLoss_apply {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) :
    covLoss μ safeSet safeDRUnion m = (μ[(safeSet m)ᶜ | safeDRUnion]).toReal := rfl

/-- Unnormalized unique coverage of method `m`: probability mass of parameters kept safe by `m`
and unsafe for every other method `m' ≠ m`. -/
noncomputable def uniqueCovRaw {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) : ℝ :=
  μ.real (safeSet m \ ⋃ (m' : M) (_ : m' ≠ m), safeSet m')

/-- Definitional equality for `uniqueCovRaw`. -/
theorem uniqueCovRaw_def {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) :
    uniqueCovRaw μ safeSet m = μ.real (safeSet m \ ⋃ (m' : M) (_ : m' ≠ m), safeSet m') := rfl

/-- Pointwise evaluation formula for `uniqueCovRaw`. -/
@[simp, grind =]
theorem uniqueCovRaw_apply {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) :
    uniqueCovRaw μ safeSet m = μ.real (safeSet m \ ⋃ (m' : M) (_ : m' ≠ m), safeSet m') := rfl

/-- Normalized unique coverage share of method `m` across the finite family `M`. -/
noncomputable def uniqueCov {Θ M : Type*} [MeasurableSpace Θ] [Fintype M] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) : ℝ :=
  uniqueCovRaw μ safeSet m / ∑ m' : M, uniqueCovRaw μ safeSet m'

/-- Definitional equality for `uniqueCov`. -/
theorem uniqueCov_def {Θ M : Type*} [MeasurableSpace Θ] [Fintype M] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) :
    uniqueCov μ safeSet m = uniqueCovRaw μ safeSet m / ∑ m' : M, uniqueCovRaw μ safeSet m' := rfl

/-- Pointwise evaluation formula for `uniqueCov`. -/
@[simp, grind =]
theorem uniqueCov_apply {Θ M : Type*} [MeasurableSpace Θ] [Fintype M] (μ : Measure Θ)
    (safeSet : M → Set Θ) (m : M) :
    uniqueCov μ safeSet m = uniqueCovRaw μ safeSet m / ∑ m' : M, uniqueCovRaw μ safeSet m' := rfl

private lemma toReal_cond_mem_Icc {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (A B : Set Θ) : (μ[B | A]).toReal ∈ Set.Icc 0 1 :=
  ⟨ENNReal.toReal_nonneg, measureReal_le_one (μ := μ[|A]) (s := B)⟩

private lemma toReal_cond_eq_div {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    {A B : Set Θ} (hB : MeasurableSet B) :
    (μ[B | A]).toReal = μ.real (A ∩ B) / μ.real A := by
  rw [ProbabilityTheory.cond_apply' hB, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, div_eq_inv_mul]

private lemma toReal_cond_eq_one_iff {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {A B : Set Θ} (hB : MeasurableSet B) (hA : μ A ≠ 0) :
    (μ[B | A]).toReal = 1 ↔ μ (A \ B) = 0 := by
  have hA_real : μ.real A ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ A)).mpr hA
  have hadd : μ.real (A ∩ B) + μ.real (A \ B) = μ.real A := by
    have h := congrArg ENNReal.toReal (measure_inter_add_sdiff (μ := μ) A hB)
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h
  rw [toReal_cond_eq_div μ hB, div_eq_one_iff_eq hA_real,
    ← measureReal_eq_zero_iff (measure_ne_top μ _)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma toReal_cond_eq_zero_iff {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {A B : Set Θ} (hB : MeasurableSet B) (hA : μ A ≠ 0) :
    (μ[B | A]).toReal = 0 ↔ μ (A ∩ B) = 0 := by
  have hA_real : μ.real A ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ A)).mpr hA
  rw [toReal_cond_eq_div μ hB, div_eq_zero_iff, or_iff_left hA_real,
    measureReal_eq_zero_iff (measure_ne_top μ _)]

/-- The unique-coverage sets `safeSet m \ ⋃ m' ≠ m, safeSet m'` are pairwise disjoint. -/
theorem pairwise_disjoint_uniqueSafeSet {Θ M : Type*} (safeSet : M → Set Θ) :
    Pairwise (Function.onFun Disjoint fun m : M ↦
      safeSet m \ ⋃ (m' : M) (_ : m' ≠ m), safeSet m') := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro θ h₁ h₂
  exact h₂.2 (Set.mem_iUnion₂.mpr ⟨m₁, hne, h₁.1⟩)

section BoundsAndDisjointness

variable {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ)

/-- `safetyRate` always lies in `[0, 1]`. -/
theorem safetyRate_mem_Icc (safeSet : M → Set Θ) (m : M) :
    safetyRate μ safeSet m ∈ Set.Icc 0 1 :=
  toReal_cond_mem_Icc μ _ _

/-- `covGain` always lies in `[0, 1]`. -/
theorem covGain_mem_Icc (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) :
    covGain μ safeSet safeDRUnion m ∈ Set.Icc 0 1 :=
  toReal_cond_mem_Icc μ _ _

/-- `covLoss` always lies in `[0, 1]`. -/
theorem covLoss_mem_Icc (safeSet : M → Set Θ) (safeDRUnion : Set Θ) (m : M) :
    covLoss μ safeSet safeDRUnion m ∈ Set.Icc 0 1 :=
  toReal_cond_mem_Icc μ _ _

/-- `uniqueCovRaw` is always nonnegative. -/
theorem uniqueCovRaw_nonneg (safeSet : M → Set Θ) (m : M) :
    0 ≤ uniqueCovRaw μ safeSet m :=
  measureReal_nonneg

/-- `uniqueCov` always lies in `[0, 1]`. -/
theorem uniqueCov_mem_Icc [Fintype M] (safeSet : M → Set Θ) (m : M) :
    uniqueCov μ safeSet m ∈ Set.Icc 0 1 := by
  rw [uniqueCov_apply]
  have hsum_nn : 0 ≤ ∑ m' : M, uniqueCovRaw μ safeSet m' :=
    Finset.sum_nonneg fun m' _ ↦ uniqueCovRaw_nonneg μ safeSet m'
  refine ⟨div_nonneg (uniqueCovRaw_nonneg μ safeSet m) hsum_nn, div_le_one_of_le₀ ?_ hsum_nn⟩
  exact Finset.single_le_sum (fun m' _ ↦ uniqueCovRaw_nonneg μ safeSet m') (Finset.mem_univ m)

/-- Under a probability measure, the raw unique coverages of measurable safe sets sum to at most
`1`. -/
theorem sum_uniqueCovRaw_le_one [IsProbabilityMeasure μ] [Fintype M]
    {safeSet : M → Set Θ} (hsafe : ∀ m : M, MeasurableSet (safeSet m)) :
    ∑ m : M, uniqueCovRaw μ safeSet m ≤ 1 := by
  let U : M → Set Θ := fun m ↦ safeSet m \ ⋃ (m' : M) (_ : m' ≠ m), safeSet m'
  have hU_meas : ∀ m : M, MeasurableSet (U m) := fun m ↦
    (hsafe m).diff (MeasurableSet.iUnion fun m' ↦ MeasurableSet.iUnion fun _ ↦ hsafe m')
  have hdisj : Set.Pairwise (Finset.univ : Finset M) (Function.onFun Disjoint U) :=
    fun _ _ _ _ hne ↦ pairwise_disjoint_uniqueSafeSet safeSet hne
  have hsum : ∑ m : M, μ.real (U m) = μ.real (⋃ m ∈ (Finset.univ : Finset M), U m) :=
    (measureReal_biUnion_finset hdisj fun m _ ↦ hU_meas m).symm
  calc ∑ m : M, uniqueCovRaw μ safeSet m
      = μ.real (⋃ m ∈ (Finset.univ : Finset M), U m) := hsum
    _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp [Measure.real]

/-- When the total raw unique coverage is strictly positive, normalized unique coverages sum to
`1`. -/
theorem sum_uniqueCov_eq_one [Fintype M] {safeSet : M → Set Θ}
    (hpos : 0 < ∑ m' : M, uniqueCovRaw μ safeSet m') :
    ∑ m : M, uniqueCov μ safeSet m = 1 := by
  simp only [uniqueCov_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- When total raw unique coverage is positive, `uniqueCov μ safeSet m = 0` iff
`uniqueCovRaw μ safeSet m = 0`. -/
theorem uniqueCov_eq_zero_iff [Fintype M] {safeSet : M → Set Θ} {m : M}
    (hpos : 0 < ∑ m' : M, uniqueCovRaw μ safeSet m') :
    uniqueCov μ safeSet m = 0 ↔ uniqueCovRaw μ safeSet m = 0 := by
  rw [uniqueCov_apply, div_eq_zero_iff]
  exact or_iff_left hpos.ne'

/-- Exact characterization of `uniqueCov μ safeSet m = 1` when total raw unique coverage is
positive: all other methods `m' ≠ m` have zero raw unique coverage. -/
theorem uniqueCov_eq_one_iff [Fintype M] {safeSet : M → Set Θ} {m : M}
    (hpos : 0 < ∑ m' : M, uniqueCovRaw μ safeSet m') :
    uniqueCov μ safeSet m = 1 ↔ ∀ m' ≠ m, uniqueCovRaw μ safeSet m' = 0 := by
  classical
  rw [uniqueCov_apply, div_eq_one_iff_eq hpos.ne']
  have hsum : ∑ m' : M, uniqueCovRaw μ safeSet m' =
      uniqueCovRaw μ safeSet m + ∑ m' ∈ Finset.univ.erase m, uniqueCovRaw μ safeSet m' := by
    rw [← Finset.add_sum_erase Finset.univ (uniqueCovRaw μ safeSet) (Finset.mem_univ m)]
  constructor
  · intro heq m' hm'
    have hrem : ∑ x ∈ Finset.univ.erase m, uniqueCovRaw μ safeSet x = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ uniqueCovRaw_nonneg μ safeSet x)] at hrem
    exact hrem m' (Finset.mem_erase.mpr ⟨hm', Finset.mem_univ m'⟩)
  · intro hzero
    rw [hsum]
    have hrem : ∑ x ∈ Finset.univ.erase m, uniqueCovRaw μ safeSet x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hzero x (Finset.mem_erase.mp hx).1
    linarith

end BoundsAndDisjointness

section Characterizations

variable {Θ M : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]

/-- `safetyRate μ safeSet m = 1` iff `safeAny safeSet \ safeSet m` has measure `0` (when
`μ (safeAny safeSet) ≠ 0`). -/
theorem safetyRate_eq_one_iff {safeSet : M → Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m)) (hpos : μ (⋃ m' : M, safeSet m') ≠ 0) :
    safetyRate μ safeSet m = 1 ↔ μ ((⋃ m' : M, safeSet m') \ safeSet m) = 0 :=
  toReal_cond_eq_one_iff μ hm hpos

/-- `safetyRate μ safeSet m = 1` iff `safeSet m =ᵐ[μ] safeAny safeSet` (when
`μ (safeAny safeSet) ≠ 0`). -/
theorem safetyRate_eq_one_iff_ae_eq {safeSet : M → Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m)) (hpos : μ (⋃ m' : M, safeSet m') ≠ 0) :
    safetyRate μ safeSet m = 1 ↔ safeSet m =ᵐ[μ] ⋃ m' : M, safeSet m' := by
  rw [safetyRate_eq_one_iff μ hm hpos, ae_eq_set]
  have hsub : safeSet m \ (⋃ m' : M, safeSet m') = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.subset_iUnion safeSet m)
  simp [hsub]

/-- `safetyRate μ safeSet m = 0` iff `safeAny safeSet ∩ safeSet m` has measure `0` (when
`μ (safeAny safeSet) ≠ 0`). -/
theorem safetyRate_eq_zero_iff {safeSet : M → Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m)) (hpos : μ (⋃ m' : M, safeSet m') ≠ 0) :
    safetyRate μ safeSet m = 0 ↔ μ ((⋃ m' : M, safeSet m') ∩ safeSet m) = 0 :=
  toReal_cond_eq_zero_iff μ hm hpos

/-- `covGain μ safeSet safeDRUnion m = 1` iff `(safeAny safeSet \ safeDRUnion) \ safeSet m` has
measure `0` (when `μ (safeAny safeSet \ safeDRUnion) ≠ 0`). -/
theorem covGain_eq_one_iff {safeSet : M → Set Θ} {safeDRUnion : Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m))
    (hpos : μ ((⋃ m' : M, safeSet m') \ safeDRUnion) ≠ 0) :
    covGain μ safeSet safeDRUnion m = 1 ↔
      μ (((⋃ m' : M, safeSet m') \ safeDRUnion) \ safeSet m) = 0 :=
  toReal_cond_eq_one_iff μ hm hpos

/-- `covGain μ safeSet safeDRUnion m = 0` iff `(safeAny safeSet \ safeDRUnion) ∩ safeSet m` has
measure `0` (when `μ (safeAny safeSet \ safeDRUnion) ≠ 0`). -/
theorem covGain_eq_zero_iff {safeSet : M → Set Θ} {safeDRUnion : Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m))
    (hpos : μ ((⋃ m' : M, safeSet m') \ safeDRUnion) ≠ 0) :
    covGain μ safeSet safeDRUnion m = 0 ↔
      μ (((⋃ m' : M, safeSet m') \ safeDRUnion) ∩ safeSet m) = 0 :=
  toReal_cond_eq_zero_iff μ hm hpos

/-- When DR's safe set is a.e. contained in `safeSet m` (`safeDRUnion ≤ᵐ[μ] safeSet m`),
`covGain μ safeSet safeDRUnion m = 1` holds iff `safeSet m =ᵐ[μ] safeAny safeSet`. -/
theorem covGain_eq_one_iff_ae_eq_of_ae_le {safeSet : M → Set Θ} {safeDRUnion : Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m))
    (hpos : μ ((⋃ m' : M, safeSet m') \ safeDRUnion) ≠ 0)
    (hDR : safeDRUnion ≤ᵐ[μ] safeSet m) :
    covGain μ safeSet safeDRUnion m = 1 ↔ safeSet m =ᵐ[μ] ⋃ m' : M, safeSet m' := by
  rw [covGain_eq_one_iff μ hm hpos, ae_eq_set]
  have hsub_empty : safeSet m \ (⋃ m' : M, safeSet m') = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.subset_iUnion safeSet m)
  have hDR_null : μ (safeDRUnion \ safeSet m) = 0 := ae_subset.mp hDR
  constructor
  · intro hgain
    refine ⟨by simp [hsub_empty], measure_mono_null (fun θ hθ ↦ ?_)
      (measure_union_null hgain hDR_null)⟩
    by_cases hmem : θ ∈ safeDRUnion
    · exact Or.inr ⟨hmem, hθ.2⟩
    · exact Or.inl ⟨⟨hθ.1, hmem⟩, hθ.2⟩
  · rintro ⟨_, hfull⟩
    exact measure_mono_null
      (fun θ hθ ↦ show θ ∈ (⋃ m' : M, safeSet m') \ safeSet m from ⟨hθ.1.1, hθ.2⟩) hfull

/-- `covLoss μ safeSet safeDRUnion m = 1` iff `safeDRUnion ∩ safeSet m` has measure `0` (when
`μ safeDRUnion ≠ 0`). -/
theorem covLoss_eq_one_iff {safeSet : M → Set Θ} {safeDRUnion : Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m)) (hpos : μ safeDRUnion ≠ 0) :
    covLoss μ safeSet safeDRUnion m = 1 ↔ μ (safeDRUnion ∩ safeSet m) = 0 := by
  have heq : safeDRUnion \ (safeSet m)ᶜ = safeDRUnion ∩ safeSet m := by ext θ; simp
  simpa only [covLoss_apply, heq] using toReal_cond_eq_one_iff μ hm.compl hpos

/-- `covLoss μ safeSet safeDRUnion m = 0` iff `safeDRUnion \ safeSet m` has measure `0` (when
`μ safeDRUnion ≠ 0`). -/
theorem covLoss_eq_zero_iff {safeSet : M → Set Θ} {safeDRUnion : Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m)) (hpos : μ safeDRUnion ≠ 0) :
    covLoss μ safeSet safeDRUnion m = 0 ↔ μ (safeDRUnion \ safeSet m) = 0 := by
  have heq : safeDRUnion ∩ (safeSet m)ᶜ = safeDRUnion \ safeSet m := rfl
  simpa only [covLoss_apply, heq] using toReal_cond_eq_zero_iff μ hm.compl hpos

/-- `covLoss μ safeSet safeDRUnion m = 0` iff `safeDRUnion ≤ᵐ[μ] safeSet m` (when
`μ safeDRUnion ≠ 0`). -/
theorem covLoss_eq_zero_iff_ae_le {safeSet : M → Set Θ} {safeDRUnion : Set Θ} {m : M}
    (hm : MeasurableSet (safeSet m)) (hpos : μ safeDRUnion ≠ 0) :
    covLoss μ safeSet safeDRUnion m = 0 ↔ safeDRUnion ≤ᵐ[μ] safeSet m :=
  (covLoss_eq_zero_iff μ hm hpos).trans ae_subset.symm

/-- When total raw unique coverage is positive, `uniqueCov μ safeSet m = 0` iff
`safeSet m ≤ᵐ[μ] ⋃ m' ≠ m, safeSet m'`. -/
theorem uniqueCov_eq_zero_iff_ae_le [Fintype M] {safeSet : M → Set Θ} {m : M}
    (hpos : 0 < ∑ m' : M, uniqueCovRaw μ safeSet m') :
    uniqueCov μ safeSet m = 0 ↔ safeSet m ≤ᵐ[μ] ⋃ (m' : M) (_ : m' ≠ m), safeSet m' := by
  rw [uniqueCov_eq_zero_iff μ hpos, uniqueCovRaw_apply,
    measureReal_eq_zero_iff (measure_ne_top μ _), ae_subset]

/-- If `safeSet m` is an a.e. superset of `safeSet m'` for every `m' ≠ m` and has positive raw
unique coverage, then `uniqueCov μ safeSet m = 1`. -/
theorem uniqueCov_eq_one_of_superset [Fintype M] {safeSet : M → Set Θ} {m : M}
    (hsup : ∀ m' ≠ m, safeSet m' ≤ᵐ[μ] safeSet m) (hpos : 0 < uniqueCovRaw μ safeSet m) :
    uniqueCov μ safeSet m = 1 := by
  have hsum_pos : 0 < ∑ m' : M, uniqueCovRaw μ safeSet m' :=
    lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun m' _ ↦ uniqueCovRaw_nonneg μ safeSet m') (Finset.mem_univ m))
  refine (uniqueCov_eq_one_iff μ hsum_pos).mpr fun m' hm' ↦ ?_
  rw [uniqueCovRaw_apply, measureReal_eq_zero_iff (measure_ne_top μ _)]
  have hsub : safeSet m' \ ⋃ (m'' : M) (_ : m'' ≠ m'), safeSet m'' ⊆ safeSet m' \ safeSet m :=
    fun θ ⟨hθ₁, hθ₂⟩ ↦ ⟨hθ₁, fun hm_mem ↦ hθ₂ (Set.mem_iUnion₂.mpr ⟨m, hm'.symm, hm_mem⟩)⟩
  exact measure_mono_null hsub (ae_subset.mp (hsup m' hm'))

end Characterizations

/-! ### Section 4: Concrete Finite-Space Witnesses -/

section ConcreteWitnesses

/-- Uniform probability mass function on `Fin 4`. -/
noncomputable def fin4UniformPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Definitional equality for `fin4UniformPMF`. -/
theorem fin4UniformPMF_def :
    fin4UniformPMF = PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)) := rfl

/-- Pointwise mass formula for `fin4UniformPMF`. -/
@[simp, grind =]
theorem fin4UniformPMF_apply (x : Fin 4) : fin4UniformPMF x = (4 : ℝ≥0∞)⁻¹ := rfl

/-- Uniform probability measure on `Fin 4`. -/
noncomputable def fin4UniformMeasure : Measure (Fin 4) :=
  fin4UniformPMF.toMeasure

/-- Definitional equality for `fin4UniformMeasure`. -/
theorem fin4UniformMeasure_def : fin4UniformMeasure = fin4UniformPMF.toMeasure := rfl

private instance : IsProbabilityMeasure fin4UniformMeasure := by
  rw [fin4UniformMeasure_def]
  infer_instance

private lemma fin4UniformMeasure_real (s : Set (Fin 4)) :
    fin4UniformMeasure.real s =
      ∑ x : Fin 4, s.indicator (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) x := by
  classical
  rw [Measure.real, fin4UniformMeasure_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  · intro x _
    by_cases hx : x ∈ s <;> simp [hx]

private lemma fin4UniformMeasure_cond_toReal (A B : Set (Fin 4)) :
    (fin4UniformMeasure[B | A]).toReal =
      fin4UniformMeasure.real (A ∩ B) / fin4UniformMeasure.real A := by
  rw [ProbabilityTheory.cond_apply (DiscreteMeasurableSpace.forall_measurableSet _),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, div_eq_inv_mul]

private lemma fin4UniformMeasure_singleton_ne_zero (x : Fin 4) :
    fin4UniformMeasure ({x} : Set (Fin 4)) ≠ 0 := by
  rw [fin4UniformMeasure_def,
    fin4UniformPMF.toMeasure_apply_singleton x (measurableSet_singleton x), fin4UniformPMF_apply]
  norm_num

private lemma fin4_not_ae_le_of_mem {s t : Set (Fin 4)} {x : Fin 4} (hx : x ∈ s) (hnx : x ∉ t) :
    ¬ (s ≤ᵐ[fin4UniformMeasure] t) := by
  rw [ae_subset]
  have hsub : ({x} : Set (Fin 4)) ⊆ s \ t := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hx, hnx⟩
  exact fun h0 ↦ fin4UniformMeasure_singleton_ne_zero x (measure_mono_null hsub h0)

/-- With three methods (`Fin 3`), `uniqueCov μ safeSet m = 1` does not imply that `safeSet m`
is an a.e. superset of every other method's safe set: if methods `1` and `2` share the same
positive-measure region `{1, 2}` disjoint from `safeSet 0 = {0}`, neither `1` nor `2` contributes
any unique coverage, so `uniqueCov μ safeSet 0 = 1`. -/
theorem exists_uniqueCov_eq_one_not_superset :
    ∃ (safeSet : Fin 3 → Set (Fin 4)),
      (∀ m, MeasurableSet (safeSet m)) ∧
      0 < uniqueCovRaw fin4UniformMeasure safeSet 0 ∧
      uniqueCov fin4UniformMeasure safeSet 0 = 1 ∧
      ¬ (safeSet 1 ≤ᵐ[fin4UniformMeasure] safeSet 0) ∧
      ¬ (safeSet 2 ≤ᵐ[fin4UniformMeasure] safeSet 0) := by
  let safeSet : Fin 3 → Set (Fin 4) := ![{0}, {1, 2}, {1, 2}]
  have hU0 : safeSet 0 \ ⋃ (m' : Fin 3) (_ : m' ≠ 0), safeSet m' = {0} := by
    ext x; fin_cases x <;> simp [safeSet, Fin.forall_fin_succ]
  have hU1 : safeSet 1 \ ⋃ (m' : Fin 3) (_ : m' ≠ 1), safeSet m' = ∅ := by
    ext x; fin_cases x <;> simp [safeSet, Fin.exists_fin_succ]
  have hU2 : safeSet 2 \ ⋃ (m' : Fin 3) (_ : m' ≠ 2), safeSet m' = ∅ := by
    ext x; fin_cases x <;> simp [safeSet, Fin.exists_fin_succ]
  have hr0 : uniqueCovRaw fin4UniformMeasure safeSet 0 = 1 / 4 := by
    rw [uniqueCovRaw_apply, hU0, fin4UniformMeasure_real, Fin.sum_univ_four]
    simp
  refine ⟨safeSet, fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _, by linarith, ?_, ?_, ?_⟩
  · simp only [uniqueCov_apply, Fin.sum_univ_three, hr0]
    simp only [uniqueCovRaw_apply, hU1, hU2, measureReal_empty, add_zero]
    norm_num
  · exact fin4_not_ae_le_of_mem (x := 1) (by simp [safeSet]) (by simp [safeSet])
  · exact fin4_not_ae_le_of_mem (x := 1) (by simp [safeSet]) (by simp [safeSet])

/-- Concrete `Fin 3` methods on the `Fin 4` uniform probability measure verifying exact rational
values for `safetyRate`, `covGain`, `covLoss`, `uniqueCovRaw`, and `uniqueCov`, together with
`∑ m, uniqueCovRaw = 3 / 4 ≤ 1`, `∑ m, uniqueCov = 1`, and a `covGain = 1` method with
`covLoss = 1 ≠ 0` and `¬ (safeSet 2 =ᵐ[μ] safeAny safeSet)`. -/
theorem coverageMetrics_fin4_witness :
    let safeSet : Fin 3 → Set (Fin 4) := ![{0}, {0, 1}, {2, 3}]
    let safeDRUnion : Set (Fin 4) := {0, 1}
    let μ := fin4UniformMeasure
    safetyRate μ safeSet 0 = 1 / 4 ∧
      safetyRate μ safeSet 1 = 1 / 2 ∧
      safetyRate μ safeSet 2 = 1 / 2 ∧
      covGain μ safeSet safeDRUnion 0 = 0 ∧
      covGain μ safeSet safeDRUnion 1 = 0 ∧
      covGain μ safeSet safeDRUnion 2 = 1 ∧
      covLoss μ safeSet safeDRUnion 0 = 1 / 2 ∧
      covLoss μ safeSet safeDRUnion 1 = 0 ∧
      covLoss μ safeSet safeDRUnion 2 = 1 ∧
      uniqueCovRaw μ safeSet 0 = 0 ∧
      uniqueCovRaw μ safeSet 1 = 1 / 4 ∧
      uniqueCovRaw μ safeSet 2 = 1 / 2 ∧
      ∑ m : Fin 3, uniqueCovRaw μ safeSet m = 3 / 4 ∧
      uniqueCov μ safeSet 0 = 0 ∧
      uniqueCov μ safeSet 1 = 1 / 3 ∧
      uniqueCov μ safeSet 2 = 2 / 3 ∧
      ∑ m : Fin 3, uniqueCov μ safeSet m = 1 ∧
      ¬ (safeSet 2 =ᵐ[μ] safeAny safeSet) := by
  intro safeSet safeDRUnion μ
  have hAny : (⋃ m' : Fin 3, safeSet m') = Set.univ := by
    ext x; fin_cases x <;> simp [safeSet, Fin.exists_fin_succ]
  have hDiff : (⋃ m' : Fin 3, safeSet m') \ safeDRUnion = {2, 3} := by
    rw [hAny]; ext x; fin_cases x <;> simp [safeDRUnion]
  have hU0 : safeSet 0 \ ⋃ (m' : Fin 3) (_ : m' ≠ 0), safeSet m' = ∅ := by
    ext x; fin_cases x <;> simp [safeSet, Fin.exists_fin_succ]
  have hU1 : safeSet 1 \ ⋃ (m' : Fin 3) (_ : m' ≠ 1), safeSet m' = {1} := by
    ext x; fin_cases x <;> simp [safeSet, Fin.forall_fin_succ]
  have hU2 : safeSet 2 \ ⋃ (m' : Fin 3) (_ : m' ≠ 2), safeSet m' = {2, 3} := by
    ext x; fin_cases x <;> simp [safeSet, Fin.forall_fin_succ]
  have hr0 : uniqueCovRaw μ safeSet 0 = 0 := by simp [uniqueCovRaw_apply, hU0]
  have hr1 : uniqueCovRaw μ safeSet 1 = 1 / 4 := by
    rw [uniqueCovRaw_apply, hU1, fin4UniformMeasure_real, Fin.sum_univ_four]; simp
  have hr2 : uniqueCovRaw μ safeSet 2 = 1 / 2 := by
    rw [uniqueCovRaw_apply, hU2, fin4UniformMeasure_real, Fin.sum_univ_four]; simp; norm_num
  have hsum_raw : ∑ m : Fin 3, uniqueCovRaw μ safeSet m = 3 / 4 := by
    rw [Fin.sum_univ_three, hr0, hr1, hr2]; norm_num
  have h_univ : μ.real Set.univ = 1 := by simp [Measure.real]
  have h_0 : μ.real ({0} : Set (Fin 4)) = 1 / 4 := by
    rw [fin4UniformMeasure_real, Fin.sum_univ_four]; simp
  have h_1 : μ.real ({1} : Set (Fin 4)) = 1 / 4 := by
    rw [fin4UniformMeasure_real, Fin.sum_univ_four]; simp
  have h_01 : μ.real ({0, 1} : Set (Fin 4)) = 1 / 2 := by
    rw [fin4UniformMeasure_real, Fin.sum_univ_four]; simp; norm_num
  have h_23 : μ.real ({2, 3} : Set (Fin 4)) = 1 / 2 := by
    rw [fin4UniformMeasure_real, Fin.sum_univ_four]; simp; norm_num
  have hs0 : safetyRate μ safeSet 0 = 1 / 4 := by
    rw [safetyRate_apply, hAny, fin4UniformMeasure_cond_toReal, Set.univ_inter, h_univ]
    simpa [safeSet] using h_0
  have hs1 : safetyRate μ safeSet 1 = 1 / 2 := by
    rw [safetyRate_apply, hAny, fin4UniformMeasure_cond_toReal, Set.univ_inter, h_univ]
    simpa [safeSet] using h_01
  have hs2 : safetyRate μ safeSet 2 = 1 / 2 := by
    rw [safetyRate_apply, hAny, fin4UniformMeasure_cond_toReal, Set.univ_inter, h_univ]
    simpa [safeSet] using h_23
  have hg0 : covGain μ safeSet safeDRUnion 0 = 0 := by
    rw [covGain_apply, hDiff, fin4UniformMeasure_cond_toReal,
      show ({2, 3} : Set (Fin 4)) ∩ safeSet 0 = ∅ by ext x; fin_cases x <;> simp [safeSet]]
    simp
  have hg1 : covGain μ safeSet safeDRUnion 1 = 0 := by
    rw [covGain_apply, hDiff, fin4UniformMeasure_cond_toReal,
      show ({2, 3} : Set (Fin 4)) ∩ safeSet 1 = ∅ by ext x; fin_cases x <;> simp [safeSet]]
    simp
  have hg2 : covGain μ safeSet safeDRUnion 2 = 1 := by
    rw [covGain_apply, hDiff, fin4UniformMeasure_cond_toReal,
      show ({2, 3} : Set (Fin 4)) ∩ safeSet 2 = {2, 3} by ext x; fin_cases x <;> simp [safeSet],
      h_23]
    norm_num
  have hl0 : covLoss μ safeSet safeDRUnion 0 = 1 / 2 := by
    rw [covLoss_apply, fin4UniformMeasure_cond_toReal,
      show safeDRUnion ∩ (safeSet 0)ᶜ = {1} by ext x; fin_cases x <;> simp [safeDRUnion, safeSet],
      h_1, show safeDRUnion = ({0, 1} : Set (Fin 4)) from rfl, h_01]
    norm_num
  have hl1 : covLoss μ safeSet safeDRUnion 1 = 0 := by
    rw [covLoss_apply, fin4UniformMeasure_cond_toReal,
      show safeDRUnion ∩ (safeSet 1)ᶜ = ∅ by ext x; fin_cases x <;> simp [safeDRUnion, safeSet]]
    simp
  have hl2 : covLoss μ safeSet safeDRUnion 2 = 1 := by
    rw [covLoss_apply, fin4UniformMeasure_cond_toReal,
      show safeDRUnion ∩ (safeSet 2)ᶜ = {0, 1} by
        ext x; fin_cases x <;> simp [safeDRUnion, safeSet],
      show safeDRUnion = ({0, 1} : Set (Fin 4)) from rfl, h_01]
    norm_num
  have hu0 : uniqueCov μ safeSet 0 = 0 := by rw [uniqueCov_apply, hr0, hsum_raw]; norm_num
  have hu1 : uniqueCov μ safeSet 1 = 1 / 3 := by rw [uniqueCov_apply, hr1, hsum_raw]; norm_num
  have hu2 : uniqueCov μ safeSet 2 = 2 / 3 := by rw [uniqueCov_apply, hr2, hsum_raw]; norm_num
  have hsum_u : ∑ m : Fin 3, uniqueCov μ safeSet m = 1 :=
    sum_uniqueCov_eq_one μ (by rw [hsum_raw]; norm_num)
  have hnot_ae : ¬ (safeSet 2 =ᵐ[μ] safeAny safeSet) := fun heq ↦
    fin4_not_ae_le_of_mem (x := 0) (by rw [safeAny_def, hAny]; exact Set.mem_univ (0 : Fin 4))
      (by simp [safeSet]) (ae_subset.mpr (ae_eq_set.mp heq).2)
  exact ⟨hs0, hs1, hs2, hg0, hg1, hg2, hl0, hl1, hl2, hr0, hr1, hr2, hsum_raw, hu0, hu1, hu2,
    hsum_u, hnot_ae⟩

end ConcreteWitnesses

end CoverageMetrics

end Papers.arxiv_2602_15817
