module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Alfarano, Eshika Saxena, Emily
   Wenger, François Charton, Kristin Lauter, "Improving ML Attacks on LWE with Data Repetition
   and Stepwise Regression", arXiv:2604.03903, https://arxiv.org/abs/2604.03903. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Angular Embedding Bias and Origin Collapse

Formalization of the analytical theory of angular embeddings, MSE origin collapse, and radial
penalties from Section 3 (`main.tex:145-150`) and Appendix D (`\label{app:collapse}`,
`main.tex:919-937`) of Alfarano–Saxena–Wenger–Charton–Lauter (`arXiv:2604.03903`).

## Main definitions

* `Papers.arxiv_2604_03903.polarPoint`: point `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2604_03903.angularEmbedding`: unit-circle encoding `B_i` of `i : ZMod q`.
* `Papers.arxiv_2604_03903.circleAngleDist`: geodesic circular angular distance
  `arccos (cos (θ - φ)) ∈ [0, π]`.
* `Papers.arxiv_2604_03903.angularMseLoss`: squared Euclidean loss `‖P(r, θ) - (1, 0)‖²`.
* `Papers.arxiv_2604_03903.cluelessLoss`: circle-averaged MSE loss `L(r)` for random angles.
* `Papers.arxiv_2604_03903.localAngularLoss`: uniform-error MSE loss `L_ε(r)` on `[-ε, ε]`.
* `Papers.arxiv_2604_03903.radiusPenalty` and `penalizedCluelessLoss`: radial penalty
  `α r² + β / r²` and penalized clueless loss `L_{α,β}(r)`.

## Main results

* `dist_polarPoint_unit_sq` and `angularMseLoss_eq`: rotation-invariant MSE formula
  `1 + r² - 2 r cos(θ - φ)` (`main.tex:924`).
* `dist_polarPoint_le_iff_circleAngleDist_le` and `dist_polarPoint_le_iff_abs_sub_le`: exact
  closest-point decoding equivalences, plus `naive_abs_angle_wraparound_counterexample` documenting
  why `main.tex:921` requires circular (modulo-`2π`) angular distance.
* `cluelessLoss_eq`, `cluelessLoss_unique_minimizer`, `angularMseLoss_zero_indep`: clueless model
  average loss equals `1 + r²`, collapses uniquely to `r = 0`, and becomes target-independent at
  the origin (`main.tex:926-928`).
* `localAngularLoss_eq`, `localAngularLoss_unique_minimizer`, `tendsto_localAngularLoss_minimizer`:
  partially trained uniform-error loss `1 + r² - 2 r sin(ε)/ε` has unique positive minimizer
  `sin(ε)/ε → 1` (`main.tex:930-932`).
* `expectedAngularLoss_unique_minimizer` and `integral_cos_pos_of_symmetric_unimodal`: general
  measure-theoretic and symmetric unimodal density proof confirming `main.tex:932`.
* `penalizedCluelessLoss_eq`, `hasDerivAt_penalizedCluelessLoss`,
  `penalizedCluelessLoss_unique_minimizer`: unique positive optimal radius `(β / (1 + α))^(1/4)`
  under `P(r) = α r² + β / r²` (`main.tex:934-937`).
-/

public section

namespace Papers.arxiv_2604_03903

open MeasureTheory Filter
open scoped Real Topology

/-- Point `(r cos θ, r sin θ)` in the Euclidean plane `ℝ²` (`main.tex:921`). -/
noncomputable def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![r * Real.cos θ, r * Real.sin θ]

/-- Coordinate 0 of `polarPoint r θ` is `r * cos θ`. -/
@[simp]
lemma polarPoint_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := by rfl

/-- Coordinate 1 of `polarPoint r θ` is `r * sin θ`. -/
@[simp]
lemma polarPoint_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := by rfl

/-- The Euclidean norm squared of `polarPoint r θ` equals `r ^ 2`. -/
lemma norm_polarPoint_sq (r θ : ℝ) : ‖polarPoint r θ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, polarPoint_zero, polarPoint_one, Real.norm_eq_abs, sq_abs]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- The Euclidean norm of `polarPoint r θ` equals `|r|`. -/
lemma norm_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  have hsq := norm_polarPoint_sq r θ
  have h1 : 0 ≤ ‖polarPoint r θ‖ := norm_nonneg _
  have h2 : 0 ≤ |r| := abs_nonneg r
  nlinarith [sq_abs r]

/-- Angular embedding of `i : ZMod q` onto the unit circle:
`B_i = (cos(2π i / q), sin(2π i / q))` (`main.tex:145, 921`). -/
noncomputable def angularEmbedding (q : ℕ) (i : ZMod q) : EuclideanSpace ℝ (Fin 2) :=
  polarPoint 1 (2 * π * (i.val : ℝ) / (q : ℝ))

/-- Every angular embedding point lies on the unit circle. -/
lemma norm_angularEmbedding (q : ℕ) (i : ZMod q) : ‖angularEmbedding q i‖ = 1 := by
  unfold angularEmbedding
  rw [norm_polarPoint, abs_one]

/-- Squared Euclidean distance between `polarPoint r θ` and a unit-circle point `polarPoint 1 φ`
equals `1 + r² - 2 r cos(θ - φ)` (`main.tex:923-924`). -/
theorem dist_polarPoint_unit_sq (r θ φ : ℝ) :
    dist (polarPoint r θ) (polarPoint 1 φ) ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (θ - φ) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, polarPoint_zero, polarPoint_one,
    Real.norm_eq_abs, sq_abs, one_mul]
  rw [Real.cos_sub]
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  nlinarith

/-- Squared MSE loss between a predicted point `polarPoint r θ` and the canonical unit target
`B = (1, 0) = polarPoint 1 0` (`main.tex:923-924`). -/
noncomputable def angularMseLoss (r θ : ℝ) : ℝ :=
  dist (polarPoint r θ) (polarPoint 1 0) ^ 2

/-- Explicit formula `l(r, θ) = (1 - r cos θ)² + (r sin θ)² = 1 + r² - 2 r cos θ`
(`main.tex:924`). -/
theorem angularMseLoss_eq (r θ : ℝ) :
    angularMseLoss r θ = 1 + r ^ 2 - 2 * r * Real.cos θ := by
  unfold angularMseLoss
  simpa using dist_polarPoint_unit_sq r θ 0

/-- Expanded coordinate form `l(r, θ) = (1 - r cos θ)² + (r sin θ)²` (`main.tex:924`). -/
theorem angularMseLoss_eq_coord (r θ : ℝ) :
    angularMseLoss r θ = (1 - r * Real.cos θ) ^ 2 + r ^ 2 * Real.sin θ ^ 2 := by
  rw [angularMseLoss_eq]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- At the origin `r = 0`, the squared loss to any unit-circle target `polarPoint 1 φ` is
identically `1`, independent of both `θ` and `φ` (`main.tex:150, 928`). -/
theorem angularMseLoss_zero_indep (θ φ : ℝ) :
    dist (polarPoint 0 θ) (polarPoint 1 φ) ^ 2 = 1 := by
  rw [dist_polarPoint_unit_sq]
  ring

/-- Geodesic circular angular distance in `[0, π]` between angles `θ` and `φ`. -/
noncomputable def circleAngleDist (θ φ : ℝ) : ℝ :=
  Real.arccos (Real.cos (θ - φ))

/-- `circleAngleDist θ φ` lies in `[0, π]`. -/
lemma circleAngleDist_mem_Icc (θ φ : ℝ) : circleAngleDist θ φ ∈ Set.Icc 0 π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- When `|θ - φ| ≤ π`, `circleAngleDist θ φ` coincides with the real absolute difference
`|θ - φ|`. -/
lemma circleAngleDist_eq_abs_sub {θ φ : ℝ} (h : |θ - φ| ≤ π) :
    circleAngleDist θ φ = |θ - φ| := by
  unfold circleAngleDist
  rw [← Real.cos_abs (θ - φ)]
  exact Real.arccos_cos (abs_nonneg _) h

/-- For `r > 0`, comparing Euclidean distances from `polarPoint r θ` to two unit-circle points
is globally equivalent to comparing their circular angular distances (`main.tex:921`). -/
theorem dist_polarPoint_le_iff_circleAngleDist_le {r θ φ₁ φ₂ : ℝ} (hr : 0 < r) :
    dist (polarPoint r θ) (polarPoint 1 φ₁) ≤ dist (polarPoint r θ) (polarPoint 1 φ₂) ↔
      circleAngleDist θ φ₁ ≤ circleAngleDist θ φ₂ := by
  have hd1 : 0 ≤ dist (polarPoint r θ) (polarPoint 1 φ₁) := dist_nonneg
  have hd2 : 0 ≤ dist (polarPoint r θ) (polarPoint 1 φ₂) := dist_nonneg
  have hsq :
      dist (polarPoint r θ) (polarPoint 1 φ₁) ≤ dist (polarPoint r θ) (polarPoint 1 φ₂) ↔
        dist (polarPoint r θ) (polarPoint 1 φ₁) ^ 2 ≤
          dist (polarPoint r θ) (polarPoint 1 φ₂) ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq, dist_polarPoint_unit_sq, dist_polarPoint_unit_sq]
  have hcos :
      1 + r ^ 2 - 2 * r * Real.cos (θ - φ₁) ≤ 1 + r ^ 2 - 2 * r * Real.cos (θ - φ₂) ↔
        Real.cos (θ - φ₂) ≤ Real.cos (θ - φ₁) := by
    constructor <;> intro h <;> nlinarith
  rw [hcos]
  unfold circleAngleDist
  constructor
  · intro h
    exact Real.arccos_le_arccos h
  · intro h
    have h1 : Real.cos (Real.arccos (Real.cos (θ - φ₁))) = Real.cos (θ - φ₁) :=
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)
    have h2 : Real.cos (Real.arccos (Real.cos (θ - φ₂))) = Real.cos (θ - φ₂) :=
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)
    rw [← h1, ← h2]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h

/-- Local form of `main.tex:921`: when both angles lie within `π` of `θ` and `r > 0`, minimizing
Euclidean distance is equivalent to minimizing `|θ - φ|`. -/
theorem dist_polarPoint_le_iff_abs_sub_le {r θ φ₁ φ₂ : ℝ} (hr : 0 < r)
    (h₁ : |θ - φ₁| ≤ π) (h₂ : |θ - φ₂| ≤ π) :
    dist (polarPoint r θ) (polarPoint 1 φ₁) ≤ dist (polarPoint r θ) (polarPoint 1 φ₂) ↔
      |θ - φ₁| ≤ |θ - φ₂| := by
  rw [dist_polarPoint_le_iff_circleAngleDist_le hr,
    circleAngleDist_eq_abs_sub h₁, circleAngleDist_eq_abs_sub h₂]

/-- Closest-point decoding on `ZMod q` (`main.tex:921`): for `r > 0`, `i₀ : ZMod q` minimizes
Euclidean distance to `polarPoint r θ` iff it minimizes circular angular distance
`circleAngleDist θ (2π i / q)`. -/
theorem angularEmbedding_isMin_dist_iff {q : ℕ} {r θ : ℝ} (hr : 0 < r) (i₀ : ZMod q) :
    (∀ i : ZMod q, dist (polarPoint r θ) (angularEmbedding q i₀) ≤
      dist (polarPoint r θ) (angularEmbedding q i)) ↔
    (∀ i : ZMod q, circleAngleDist θ (2 * π * (i₀.val : ℝ) / (q : ℝ)) ≤
      circleAngleDist θ (2 * π * (i.val : ℝ) / (q : ℝ))) := by
  constructor <;> intro h i
  · exact (dist_polarPoint_le_iff_circleAngleDist_le hr).mp (h i)
  · exact (dist_polarPoint_le_iff_circleAngleDist_le hr).mpr (h i)

/-- Wraparound counterexample to interpreting `argmin_i |θ - 2π i / q|` in `main.tex:921` using
raw real absolute value without modulo-`2π` reduction: for `q = 4`, `r = 1`, and `θ = -3π/8`,
`B_3 = (0, -1)` is strictly closer to `polarPoint 1 (-3π/8)` than `B_0 = (1, 0)`, yet
`|θ - 2π·0/4| < |θ - 2π·3/4|`. -/
theorem naive_abs_angle_wraparound_counterexample :
    let θ : ℝ := -(3 * π / 8)
    let φ₀ : ℝ := 2 * π * ((0 : ZMod 4).val : ℝ) / (4 : ℝ)
    let φ₃ : ℝ := 2 * π * ((3 : ZMod 4).val : ℝ) / (4 : ℝ)
    dist (polarPoint 1 θ) (angularEmbedding 4 3) <
      dist (polarPoint 1 θ) (angularEmbedding 4 0) ∧
    |θ - φ₀| < |θ - φ₃| := by
  intro θ φ₀ φ₃
  have hpi : 0 < π := Real.pi_pos
  have hv3 : (3 : ZMod 4).val = 3 := by decide
  have hφ0 : φ₀ = 0 := by simp [φ₀]
  have hφ3 : φ₃ = 3 * π / 2 := by simp [φ₃, hv3]; ring
  constructor
  · have hcos3 : Real.cos (θ - φ₃) = Real.cos (π / 8) := by
      have heq : θ - φ₃ = π / 8 - 2 * π := by simp only [θ, hφ3]; ring
      rw [heq, Real.cos_sub_two_pi]
    have hcos0 : Real.cos (θ - φ₀) = Real.cos (3 * π / 8) := by
      have heq : θ - φ₀ = -(3 * π / 8) := by simp only [θ, hφ0]; ring
      rw [heq, Real.cos_neg]
    have hlt_cos : Real.cos (3 * π / 8) < Real.cos (π / 8) := by
      apply Real.strictAntiOn_cos
      · constructor <;> linarith
      · constructor <;> linarith
      · linarith
    have hsq3 : dist (polarPoint 1 θ) (angularEmbedding 4 3) ^ 2 =
        2 - 2 * Real.cos (π / 8) := by
      unfold angularEmbedding
      have harg : 2 * π * ((3 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℝ) = φ₃ := by
        simp [φ₃]
      rw [harg, dist_polarPoint_unit_sq, hcos3]; ring
    have hsq0 : dist (polarPoint 1 θ) (angularEmbedding 4 0) ^ 2 =
        2 - 2 * Real.cos (3 * π / 8) := by
      unfold angularEmbedding
      have harg : 2 * π * ((0 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℝ) = φ₀ := by
        simp [φ₀]
      rw [harg, dist_polarPoint_unit_sq, hcos0]; ring
    have hd3 : 0 ≤ dist (polarPoint 1 θ) (angularEmbedding 4 3) := dist_nonneg
    have hd0 : 0 ≤ dist (polarPoint 1 θ) (angularEmbedding 4 0) := dist_nonneg
    nlinarith
  · rw [hφ0, hφ3]
    have h1 : |θ - 0| = 3 * π / 8 := by
      have : θ - 0 = -(3 * π / 8) := by simp only [θ]; ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
    have h2 : |θ - 3 * π / 2| = 15 * π / 8 := by
      have : θ - 3 * π / 2 = -(15 * π / 8) := by simp only [θ]; ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
    rw [h1, h2]
    linarith

/-- Circle-averaged MSE loss `L(r) = (1 / (2π)) ∫_{-π}^{π} l(r, θ) dθ` of a clueless model
predicting uniformly around the circle of radius `r` (`main.tex:926`). -/
noncomputable def cluelessLoss (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in -π..π, angularMseLoss r θ

/-- Closed-form clueless loss `L(r) = 1 + r²` (`main.tex:926`). -/
theorem cluelessLoss_eq (r : ℝ) : cluelessLoss r = 1 + r ^ 2 := by
  unfold cluelessLoss
  have hfun : (fun θ ↦ angularMseLoss r θ) = fun θ ↦ (1 + r ^ 2) - (2 * r) * Real.cos θ := by
    ext θ
    exact angularMseLoss_eq r θ
  rw [hfun]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ 1 + r ^ 2) volume (-π) π :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (2 * r) * Real.cos θ) volume (-π) π :=
    (Real.continuous_cos.const_mul (2 * r)).intervalIntegrable (-π) π
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    integral_cos]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, sub_self, mul_zero, sub_zero, smul_eq_mul]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Arc-length integral form from `main.tex:926`: for `r ≠ 0`,
`(1 / (2π r)) ∫_{-π}^{π} (1 + r² - 2 r cos θ) r dθ = 1 + r²`. -/
theorem cluelessLoss_arc_integral_eq {r : ℝ} (hr : r ≠ 0) :
    (2 * π * r)⁻¹ * ∫ θ in -π..π, angularMseLoss r θ * r = 1 + r ^ 2 := by
  rw [intervalIntegral.integral_mul_const]
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hcl := cluelessLoss_eq r
  unfold cluelessLoss at hcl
  calc
    (2 * π * r)⁻¹ * ((∫ θ in -π..π, angularMseLoss r θ) * r)
        = (2 * π)⁻¹ * (∫ θ in -π..π, angularMseLoss r θ) := by field_simp
    _ = 1 + r ^ 2 := hcl

/-- Origin collapse (`main.tex:928`): `r = 0` is the unique global minimizer of `cluelessLoss`,
with `cluelessLoss 0 = 1`. -/
theorem cluelessLoss_unique_minimizer :
    cluelessLoss 0 = 1 ∧
      (∀ r : ℝ, cluelessLoss 0 ≤ cluelessLoss r) ∧
      (∀ r : ℝ, cluelessLoss r = cluelessLoss 0 ↔ r = 0) := by
  refine ⟨by rw [cluelessLoss_eq]; ring, ?_, ?_⟩
  · intro r
    rw [cluelessLoss_eq, cluelessLoss_eq]
    nlinarith
  · intro r
    rw [cluelessLoss_eq, cluelessLoss_eq]
    constructor
    · intro h
      have hsq : r ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    · intro hr
      subst hr
      ring

/-- Average MSE loss `L_ε(r) = (1 / (2ε)) ∫_{-ε}^{ε} l(r, θ) dθ` when predicted angles are
uniformly distributed on `[-ε, ε]` (`main.tex:930-931`). -/
noncomputable def localAngularLoss (ε r : ℝ) : ℝ :=
  (2 * ε)⁻¹ * ∫ θ in -ε..ε, angularMseLoss r θ

/-- Closed-form partially trained loss `L_ε(r) = 1 + r² - 2 r sin(ε)/ε` (`main.tex:931`). -/
theorem localAngularLoss_eq {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    localAngularLoss ε r = 1 + r ^ 2 - 2 * r * (Real.sin ε / ε) := by
  unfold localAngularLoss
  have hfun : (fun θ ↦ angularMseLoss r θ) = fun θ ↦ (1 + r ^ 2) - (2 * r) * Real.cos θ := by
    ext θ
    exact angularMseLoss_eq r θ
  rw [hfun]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ 1 + r ^ 2) volume (-ε) ε :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ (2 * r) * Real.cos θ) volume (-ε) ε :=
    (Real.continuous_cos.const_mul (2 * r)).intervalIntegrable (-ε) ε
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    integral_cos]
  simp only [Real.sin_neg, sub_neg_eq_add, smul_eq_mul]
  field_simp
  ring

/-- Shifted-square form `L_ε(r) = (r - 1)² + 2 r (1 - sin(ε)/ε)` (`main.tex:931`). -/
theorem localAngularLoss_eq_shifted {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    localAngularLoss ε r = (r - 1) ^ 2 + 2 * r * (1 - Real.sin ε / ε) := by
  rw [localAngularLoss_eq hε r]
  ring

/-- Unique minimizer of `localAngularLoss ε`: `r* = sin(ε)/ε`, which is strictly positive (no
collapse to the origin) for every `ε ∈ (0, π)` (`main.tex:931-932`). -/
theorem localAngularLoss_unique_minimizer {ε : ℝ} (hε : 0 < ε) :
    (∀ r : ℝ, localAngularLoss ε (Real.sin ε / ε) ≤ localAngularLoss ε r) ∧
      (∀ r : ℝ, localAngularLoss ε r = localAngularLoss ε (Real.sin ε / ε) ↔
        r = Real.sin ε / ε) ∧
      (ε < π → 0 < Real.sin ε / ε ∧ Real.sin ε / ε < 1) := by
  have hε0 : ε ≠ 0 := hε.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [localAngularLoss_eq hε0, localAngularLoss_eq hε0]
    nlinarith [sq_nonneg (r - Real.sin ε / ε)]
  · intro r
    rw [localAngularLoss_eq hε0, localAngularLoss_eq hε0]
    constructor
    · intro h
      have hsq : (r - Real.sin ε / ε) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro hr
      rw [hr]
  · intro hlt
    refine ⟨div_pos (Real.sin_pos_of_pos_of_lt_pi hε hlt) hε, ?_⟩
    rw [div_lt_one hε]
    exact Real.sin_lt hε

/-- As the angular error radius `ε → 0⁺`, the optimal radius `sin(ε)/ε` converges to `1`
(the unit circle). -/
theorem tendsto_localAngularLoss_minimizer :
    Tendsto (fun ε : ℝ ↦ Real.sin ε / ε) (𝓝[≠] 0) (𝓝 1) := by
  have hderiv : HasDerivAt Real.sin 1 0 := by
    simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hslope := hderiv.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp [smul_eq_mul, div_eq_inv_mul]

/-- General measure-theoretic expected MSE loss `E_{θ ∼ μ}[l(r, θ)] = 1 + r² - 2 r E[cos θ]`
for any probability measure `μ` on `ℝ` (`main.tex:932`). -/
theorem expectedAngularLoss_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    ∫ θ, angularMseLoss r θ ∂μ = 1 + r ^ 2 - 2 * r * ∫ θ, Real.cos θ ∂μ := by
  have hfun : (fun θ ↦ angularMseLoss r θ) = fun θ ↦ (1 + r ^ 2) - (2 * r) * Real.cos θ := by
    ext θ
    exact angularMseLoss_eq r θ
  rw [hfun]
  have hint_cos : Integrable Real.cos μ :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ ↦ by simpa using Real.abs_cos_le_one θ)
  rw [integral_sub (integrable_const _) (hint_cos.const_mul (2 * r)),
    integral_const, integral_const_mul, probReal_univ, one_smul]

/-- For any probability measure `μ` on `ℝ`, the expected angular MSE loss is uniquely minimized at
`r* = ∫ cos θ dμ`; in particular, predictions avoid origin collapse (`r* > 0`) iff
`∫ cos θ dμ > 0` (`main.tex:932`). -/
theorem expectedAngularLoss_unique_minimizer (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let rStar : ℝ := ∫ θ, Real.cos θ ∂μ
    (∀ r : ℝ, ∫ θ, angularMseLoss rStar θ ∂μ ≤ ∫ θ, angularMseLoss r θ ∂μ) ∧
      (∀ r : ℝ, ∫ θ, angularMseLoss r θ ∂μ = ∫ θ, angularMseLoss rStar θ ∂μ ↔ r = rStar) := by
  intro rStar
  constructor
  · intro r
    rw [expectedAngularLoss_eq μ rStar, expectedAngularLoss_eq μ r]
    nlinarith [sq_nonneg (r - rStar)]
  · intro r
    rw [expectedAngularLoss_eq μ rStar, expectedAngularLoss_eq μ r]
    constructor
    · intro h
      have hsq : (r - rStar) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro hr
      rw [hr]

/-- Unimodal symmetry theorem (`main.tex:932`): for any even continuous density `f` on `[-π, π]`
that is unimodal (`AntitoneOn f [0, π]`) and strictly decreasing from `0` to `π` (`f π < f 0`),
the cosine moment `∫_{-π}^{π} f(θ) cos θ dθ` is strictly positive (so the optimal prediction
radius stays strictly positive rather than collapsing to `0`). -/
theorem integral_cos_pos_of_symmetric_unimodal {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (-π) π))
    (heven : ∀ θ ∈ Set.Icc (-π) π, f (-θ) = f θ)
    (hanti : AntitoneOn f (Set.Icc 0 π))
    (hstrict : f π < f 0) :
    0 < ∫ θ in -π..π, f θ * Real.cos θ := by
  have hpi : 0 < π := Real.pi_pos
  have hcont_prod : ContinuousOn (fun θ ↦ f θ * Real.cos θ) (Set.Icc (-π) π) :=
    hcont.mul Real.continuous_cos.continuousOn
  have hcont_neg : ContinuousOn (fun θ ↦ f θ * Real.cos θ) (Set.Icc (-π) 0) :=
    hcont_prod.mono (Set.Icc_subset_Icc_right hpi.le)
  have hcont_pos : ContinuousOn (fun θ ↦ f θ * Real.cos θ) (Set.Icc 0 π) :=
    hcont_prod.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr hpi.le))
  have hint_neg : IntervalIntegrable (fun θ ↦ f θ * Real.cos θ) volume (-π) 0 :=
    hcont_neg.intervalIntegrable_of_Icc (neg_nonpos.mpr hpi.le)
  have hint_pos : IntervalIntegrable (fun θ ↦ f θ * Real.cos θ) volume 0 π :=
    hcont_pos.intervalIntegrable_of_Icc hpi.le
  -- Step 1: fold `[-π, 0]` onto `[0, π]` by evenness.
  have hfold_even :
      ∫ θ in -π..0, f θ * Real.cos θ = ∫ θ in 0..π, f θ * Real.cos θ := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun θ ↦ f θ * Real.cos θ)
      (a := -π) (b := 0)
    simp only [neg_zero, neg_neg] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (neg_nonpos.mpr hpi.le)] at hθ
    have hmem : θ ∈ Set.Icc (-π) π := ⟨hθ.1, by linarith [hθ.2]⟩
    rw [heven θ hmem, Real.cos_neg]
  have hsplit_zero :
      ∫ θ in -π..π, f θ * Real.cos θ = 2 * ∫ θ in 0..π, f θ * Real.cos θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, hfold_even]
    ring
  -- Step 2: fold `[π/2, π]` onto `[0, π/2]` via `u ↦ π - u`.
  have hcont_left : ContinuousOn (fun θ ↦ f θ * Real.cos θ) (Set.Icc 0 (π / 2)) :=
    hcont_pos.mono (Set.Icc_subset_Icc_right (by linarith))
  have hcont_right : ContinuousOn (fun θ ↦ f θ * Real.cos θ) (Set.Icc (π / 2) π) :=
    hcont_pos.mono (Set.Icc_subset_Icc_left (by linarith))
  have hint_left : IntervalIntegrable (fun θ ↦ f θ * Real.cos θ) volume 0 (π / 2) :=
    hcont_left.intervalIntegrable_of_Icc (by linarith)
  have hint_right : IntervalIntegrable (fun θ ↦ f θ * Real.cos θ) volume (π / 2) π :=
    hcont_right.intervalIntegrable_of_Icc (by linarith)
  have hfold_half :
      ∫ θ in (π / 2)..π, f θ * Real.cos θ =
        -∫ u in 0..(π / 2), f (π - u) * Real.cos u := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun θ ↦ f θ * Real.cos θ) (d := π) (a := 0) (b := π / 2)
    have hsub_bounds : π - π / 2 = π / 2 := by ring
    rw [sub_zero, hsub_bounds] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Real.cos_pi_sub]
    ring
  have hcont_shifted : ContinuousOn (fun u ↦ f (π - u) * Real.cos u) (Set.Icc 0 (π / 2)) := by
    refine ContinuousOn.mul ?_ Real.continuous_cos.continuousOn
    refine (hcont.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr hpi.le))).comp
      (continuous_const.sub continuous_id).continuousOn ?_
    intro u hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hint_shifted : IntervalIntegrable (fun u ↦ f (π - u) * Real.cos u) volume 0 (π / 2) :=
    hcont_shifted.intervalIntegrable_of_Icc (by linarith)
  have hdiff_eq :
      ∫ θ in 0..π, f θ * Real.cos θ =
        ∫ u in 0..(π / 2), (f u - f (π - u)) * Real.cos u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hfold_half,
      ← sub_eq_add_neg, ← intervalIntegral.integral_sub hint_left hint_shifted]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [hsplit_zero, hdiff_eq]
  -- Step 3: integrand `(f u - f (π - u)) * cos u` is continuous, nonnegative on `[0, π/2]`,
  -- and strictly positive at `0`.
  have hcont_g : ContinuousOn (fun u ↦ (f u - f (π - u)) * Real.cos u) (Set.Icc 0 (π / 2)) := by
    have h1 : ContinuousOn f (Set.Icc 0 (π / 2)) :=
      hcont.mono (Set.Icc_subset_Icc (by linarith) (by linarith))
    have h2 : ContinuousOn (fun u ↦ f (π - u)) (Set.Icc 0 (π / 2)) := by
      refine (hcont.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr hpi.le))).comp
        (continuous_const.sub continuous_id).continuousOn ?_
      intro u hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact (h1.sub h2).mul Real.continuous_cos.continuousOn
  have hnonneg : ∀ u ∈ Set.Icc 0 (π / 2), 0 ≤ (f u - f (π - u)) * Real.cos u := by
    intro u hu
    have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩
    have hf : f (π - u) ≤ f u :=
      hanti ⟨hu.1, by linarith [hu.2]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith [hu.2])
    exact mul_nonneg (sub_nonneg.mpr hf) hcos
  have hpos_int : 0 < ∫ u in 0..(π / 2), (f u - f (π - u)) * Real.cos u := by
    refine intervalIntegral.integral_pos (by linarith) hcont_g
      (fun u hu ↦ hnonneg u ⟨hu.1.le, hu.2⟩) ?_
    refine ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
    simp only [sub_zero, Real.cos_zero, mul_one]
    linarith
  linarith

/-- Non-degenerate witness for `integral_cos_pos_of_symmetric_unimodal`: the triangular
symmetric unimodal density `f(θ) = (1 - |θ| / π) / π` on `[-π, π]` satisfies all hypotheses
and has strictly positive cosine moment. -/
theorem symmetric_unimodal_triangular_witness :
    let f : ℝ → ℝ := fun θ ↦ (1 - |θ| / π) / π
    ContinuousOn f (Set.Icc (-π) π) ∧
      (∀ θ ∈ Set.Icc (-π) π, f (-θ) = f θ) ∧
      AntitoneOn f (Set.Icc 0 π) ∧
      f π < f 0 ∧
      0 < ∫ θ in -π..π, f θ * Real.cos θ := by
  intro f
  have hpi : 0 < π := Real.pi_pos
  have hcont : ContinuousOn f (Set.Icc (-π) π) :=
    ((continuous_const.sub (continuous_abs.div_const π)).div_const π).continuousOn
  have heven : ∀ θ ∈ Set.Icc (-π) π, f (-θ) = f θ := by
    intro θ _
    simp [f, abs_neg]
  have hanti : AntitoneOn f (Set.Icc 0 π) := by
    intro x hx y hy hxy
    simp only [f, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    have hdiv : x / π ≤ y / π := div_le_div_of_nonneg_right hxy hpi.le
    exact div_le_div_of_nonneg_right (by linarith) hpi.le
  have hstrict : f π < f 0 := by
    simp only [f, abs_of_pos hpi, abs_zero, zero_div, sub_zero, div_self hpi.ne', sub_self,
      zero_div]
    positivity
  exact ⟨hcont, heven, hanti, hstrict,
    integral_cos_pos_of_symmetric_unimodal hcont heven hanti hstrict⟩

/-- Radial penalty `P(r) = α r² + β / r²` added to MSE loss to prevent origin collapse
(`main.tex:150, 934`). -/
noncomputable def radiusPenalty (α β r : ℝ) : ℝ :=
  α * r ^ 2 + β / r ^ 2

/-- Penalized clueless-model average loss `L_{α,β}(r) = L(r) + P(r)` (`main.tex:934`). -/
noncomputable def penalizedCluelessLoss (α β r : ℝ) : ℝ :=
  cluelessLoss r + radiusPenalty α β r

/-- Explicit formula `L_{α,β}(r) = 1 + (1 + α) r² + β / r²` (`main.tex:934`). -/
theorem penalizedCluelessLoss_eq (α β r : ℝ) :
    penalizedCluelessLoss α β r = 1 + (1 + α) * r ^ 2 + β / r ^ 2 := by
  unfold penalizedCluelessLoss radiusPenalty
  rw [cluelessLoss_eq]
  ring

/-- Derivative `L'_{α,β}(r) = 2 (1 + α) r - 2 β / r³` for `r ≠ 0` (`main.tex:935`). -/
theorem hasDerivAt_penalizedCluelessLoss (α β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (penalizedCluelessLoss α β) (2 * (1 + α) * r - 2 * β / r ^ 3) r := by
  have hfun : penalizedCluelessLoss α β = fun x ↦ 1 + (1 + α) * x ^ 2 + β * (x ^ 2)⁻¹ := by
    ext x
    rw [penalizedCluelessLoss_eq, div_eq_mul_inv]
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 r := hasDerivAt_const r 1
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + α) * x ^ 2) ((1 + α) * (2 * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul (1 + α)
  have h3 : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r ^ (2 - 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
  have h4 := (h1.add h2).add (h3.const_mul β)
  convert h4 using 1
  field_simp
  ring

/-- Stationary-point equation on `(0, ∞)` (`main.tex:935`):
`2 (1 + α) r - 2 β / r³ = 0 ↔ r⁴ = β / (1 + α)`. -/
theorem penalizedCluelessLoss_deriv_eq_zero_iff {α β r : ℝ} (hα : -1 < α) (hr : 0 < r) :
    2 * (1 + α) * r - 2 * β / r ^ 3 = 0 ↔ r ^ 4 = β / (1 + α) := by
  have hα' : 1 + α ≠ 0 := by linarith
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  constructor <;> intro h
  · have h1 : 2 * (1 + α) * r ^ 4 = 2 * β := by
      have : (2 * (1 + α) * r - 2 * β / r ^ 3) * r ^ 3 = 0 := by rw [h, zero_mul]
      field_simp at this
      linarith
    field_simp
    linarith
  · have h1 : (1 + α) * r ^ 4 = β := by
      have := congrArg (fun x ↦ (1 + α) * x) h
      field_simp at this
      linarith
    field_simp
    linarith

/-- Unique positive global minimizer of `penalizedCluelessLoss` (`main.tex:935`):
for `α > -1` and `β > 0`, `r* = (β / (1 + α))^(1/4)` satisfies `r*^4 = β / (1 + α)`,
achieves minimum `1 + 2 √((1 + α) β)`, and strictly minimizes `penalizedCluelessLoss α β` over
all `r > 0`. -/
theorem penalizedCluelessLoss_unique_minimizer {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) :
    let rStar : ℝ := (β / (1 + α)) ^ ((1 : ℝ) / 4)
    0 < rStar ∧
      rStar ^ 4 = β / (1 + α) ∧
      penalizedCluelessLoss α β rStar = 1 + 2 * Real.sqrt ((1 + α) * β) ∧
      (∀ r : ℝ, 0 < r → penalizedCluelessLoss α β rStar ≤ penalizedCluelessLoss α β r) ∧
      (∀ r : ℝ, 0 < r →
        (penalizedCluelessLoss α β r = penalizedCluelessLoss α β rStar ↔ r = rStar)) := by
  intro rStar
  have hαpos : 0 < 1 + α := by linarith
  have hquot : 0 < β / (1 + α) := div_pos hβ hαpos
  have hrStar_pos : 0 < rStar := Real.rpow_pos_of_pos hquot _
  have hrStar_pow4 : rStar ^ 4 = β / (1 + α) := by
    dsimp only [rStar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hquot.le]
    norm_num
  have hrStar_sq : rStar ^ 2 = Real.sqrt (β / (1 + α)) := by
    have hsq_nonneg : 0 ≤ rStar ^ 2 := sq_nonneg rStar
    rw [← Real.sqrt_sq hsq_nonneg]
    congr 1
    calc
      (rStar ^ 2) ^ 2 = rStar ^ 4 := by ring
      _ = β / (1 + α) := hrStar_pow4
  have hval_star : penalizedCluelessLoss α β rStar = 1 + 2 * Real.sqrt ((1 + α) * β) := by
    rw [penalizedCluelessLoss_eq, hrStar_sq]
    have hs1 : 0 < Real.sqrt (1 + α) := Real.sqrt_pos.mpr hαpos
    have hs2 : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    rw [Real.sqrt_div hβ.le, Real.sqrt_mul hαpos.le]
    have hsq1 : Real.sqrt (1 + α) ^ 2 = 1 + α := Real.sq_sqrt hαpos.le
    have hsq2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
    field_simp
    nlinarith
  have hdiff : ∀ r : ℝ, 0 < r →
      penalizedCluelessLoss α β r - penalizedCluelessLoss α β rStar =
        (Real.sqrt (1 + α) * r - Real.sqrt β / r) ^ 2 := by
    intro r hr
    rw [penalizedCluelessLoss_eq, hval_star, Real.sqrt_mul hαpos.le]
    have hsq1 : Real.sqrt (1 + α) ^ 2 = 1 + α := Real.sq_sqrt hαpos.le
    have hsq2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    calc
      r ^ 2 * (1 + (1 + α) * r ^ 2) + β - r ^ 2 * (1 + 2 * Real.sqrt (1 + α) * Real.sqrt β)
          = r ^ 4 * Real.sqrt (1 + α) ^ 2 - 2 * r ^ 2 * Real.sqrt (1 + α) * Real.sqrt β +
              Real.sqrt β ^ 2 := by rw [hsq1, hsq2]; ring
      _ = (r ^ 2 * Real.sqrt (1 + α) - Real.sqrt β) ^ 2 := by ring
  refine ⟨hrStar_pos, hrStar_pow4, hval_star, ?_, ?_⟩
  · intro r hr
    have hd := hdiff r hr
    nlinarith [sq_nonneg (Real.sqrt (1 + α) * r - Real.sqrt β / r)]
  · intro r hr
    constructor
    · intro heq
      have h0 : (Real.sqrt (1 + α) * r - Real.sqrt β / r) ^ 2 = 0 := by
        linarith [hdiff r hr]
      have hsub : Real.sqrt (1 + α) * r = Real.sqrt β / r := by
        linarith [sq_eq_zero_iff.mp h0]
      have hsq_eq : Real.sqrt (1 + α) * r ^ 2 = Real.sqrt β := by
        have hr0 : r ≠ 0 := hr.ne'
        have := congrArg (fun x ↦ x * r) hsub
        field_simp at this
        linarith
      have hr4 : r ^ 4 = β / (1 + α) := by
        have hsq2 : (Real.sqrt (1 + α) * r ^ 2) ^ 2 = Real.sqrt β ^ 2 := by rw [hsq_eq]
        rw [mul_pow, Real.sq_sqrt hαpos.le, Real.sq_sqrt hβ.le] at hsq2
        have hα0 : 1 + α ≠ 0 := hαpos.ne'
        field_simp
        nlinarith
      have hpow_eq : r ^ 4 = rStar ^ 4 := hr4.trans hrStar_pow4.symm
      have hsq_r : r ^ 2 = rStar ^ 2 := by
        nlinarith [sq_nonneg r, sq_nonneg rStar]
      nlinarith
    · intro hr_eq
      rw [hr_eq]

/-- Paper's first penalty choice (`main.tex:937`): for `α = 0` and `β = 1`, the unique optimal
clueless-model radius lies exactly on the unit circle `r* = 1`, with minimum penalized loss `3`. -/
theorem penalizedCluelessLoss_unit_circle_setting :
    (∀ r : ℝ, 0 < r → penalizedCluelessLoss 0 1 1 ≤ penalizedCluelessLoss 0 1 r) ∧
      (∀ r : ℝ, 0 < r → (penalizedCluelessLoss 0 1 r = penalizedCluelessLoss 0 1 1 ↔ r = 1)) ∧
      penalizedCluelessLoss 0 1 1 = 3 := by
  have ⟨_, _, _, hle, heq⟩ :=
    penalizedCluelessLoss_unique_minimizer (α := 0) (β := 1) (by norm_num) (by norm_num)
  have hr : ((1 : ℝ) / (1 + 0)) ^ ((1 : ℝ) / 4) = 1 := by norm_num
  rw [hr] at hle heq
  exact ⟨hle, heq, by rw [penalizedCluelessLoss_eq]; norm_num⟩

/-- Paper's second penalty choice (`main.tex:937`, inherited from Saxena et al. 2025):
for `α = 0.1` and `β = 0.1`, the unique optimal radius `r*` satisfies `r*^4 = 1/11 ∈ (0, 1)`. -/
theorem penalizedCluelessLoss_saxena_setting :
    let rStar : ℝ := ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ ((1 : ℝ) / 4)
    0 < rStar ∧ rStar < 1 ∧ rStar ^ 4 = 1 / 11 ∧
      ∀ r : ℝ, 0 < r → penalizedCluelessLoss (1 / 10) (1 / 10) rStar ≤
        penalizedCluelessLoss (1 / 10) (1 / 10) r := by
  intro rStar
  have ⟨hpos, h4, _, hle, _⟩ := penalizedCluelessLoss_unique_minimizer (α := 1 / 10) (β := 1 / 10)
    (by norm_num) (by norm_num)
  have hpow : rStar ^ 4 = 1 / 11 := by
    dsimp only [rStar]
    rw [h4]
    norm_num
  have hlt1 : rStar < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ^ 4 ≤ rStar ^ 4 := by gcongr
    norm_num at h1
    linarith
  exact ⟨hpos, hlt1, hpow, hle⟩

end Papers.arxiv_2604_03903
