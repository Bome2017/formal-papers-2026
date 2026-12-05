module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BanachSmoothness
public import Papers.arxiv_2603_09952.NeuralNet

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Width-Scaling and Width-Independent Smoothness Bounds (`arXiv:2603.09952v1`)

Formalization of the directional-Hessian `L`-smoothness criterion,
the mean-normalized width-scaling exponent `smoothWidthExp p q = max 0 (2 / q - 1 / p)`, explicit
recursive second-order directional Fréchet derivative bounds across hidden and output layers, the
main neural-network `L`-smoothness theorem in both dimension-free
(`σ 0 = 0`, `‖x‖₁ ≤ C`) and hidden-width-free (arbitrary `σ 0`, `‖x‖₂ ≤ C`) forms,
width-independent specializations when `2 * p ≤ q` and `O(√w)` scaling under Muon
`(2, mean) → (2, mean)` geometry, Banach-space steepest-descent decrease bounds, and a
non-degenerate joint-satisfiability example under standard
Lean axioms.

## Main declarations

- `isLSmoothOn_of_directional_hessian_bound`,
  `isLSmoothOn_weightBall_of_directional_hessian_bound`: directional-Hessian `L`-smoothness
  criterion on convex sets and `Ω_C`.
- `smoothWidthExp`, `one_le_rpow_smoothWidthExp`, `smoothWidthExp_eq_zero_of_two_mul_le`,
  `smoothWidthExp_two_two`: width-scaling exponent `max 0 (2 / q - 1 / p)`, width-independent
  regime `2 * p ≤ q`, and Muon `1 / 2` exponent.
- `d2ActCoeff`, `d2PreActCoeff`, `norm_d2PreActHidden_and_d2ActHidden_le`,
  `abs_fderiv2_preActLast_le`, `abs_fderiv2_evalNet_le`, `abs_fderiv2_netLoss_le`: recursive
  second-order directional derivative bounds.
- `smoothConstDimFree`, `smoothConstHiddenFree`, `isLSmoothOn_netLoss_dimFree`,
  `isLSmoothOn_netLoss_hiddenWidthFree`: main neural-network `L`-smoothness bounds.
- `isLSmoothOn_netLoss_widthIndependent_of_two_mul_le`,
  `isLSmoothOn_netLoss_hiddenWidthFree_of_two_mul_le`,
  `isLSmoothOn_netLoss_muon_sqrt_width`: width-independent (`2 * p ≤ q`) and Muon `O(√w)`
  smoothness corollaries.
- `netLoss_steepestDescent_decrease`, `netLoss_optimal_steepestDescent_decrease`: steepest-descent
  objective decrease and optimal step-size bounds.
- `joint_satisfiability_isLSmoothOn_netLoss`: explicit non-degenerate multi-layer neural-network
  example jointly satisfying all standing assumptions.

## Source correspondence

- `\label{lem:directional_hessian}`: `isLSmoothOn_of_directional_hessian_bound`,
  `isLSmoothOn_weightBall_of_directional_hessian_bound`
- `\label{eq:goal-dir-hessian-bound}`: `abs_fderiv2_netLoss_chain_le`, `abs_fderiv2_netLoss_le`
- `\label{theorem:Lsmooth}`: `smoothConstDimFree`, `smoothConstHiddenFree`,
  `isLSmoothOn_netLoss_dimFree`, `isLSmoothOn_netLoss_hiddenWidthFree`
- `\label{subsection:selectpq}`: `smoothWidthExp`, `smoothWidthExp_eq_zero_of_two_mul_le`,
  `isLSmoothOn_netLoss_widthIndependent_of_two_mul_le`, `isLSmoothOn_netLoss_muon_sqrt_width`,
  `netLoss_steepestDescent_decrease`, `netLoss_optimal_steepestDescent_decrease`

## Formalization Notes

See `README.md#formalization-notes` for the input-dimension `√d` factor under `‖x‖₂ ≤ C` (`W₁` uses
`1 → (q, mean)` in
`\label{eq:block_norm}`) and the activation-centering condition `σ(0) = 0` (positive hidden width
`[NeZero w]` is treated as a standard tacit dimension convention when folding `O(1)` Hessian
blocks into `w ^ max(0, 2/q - 1/p)`).
-/

public section

open Filter Finset Matrix
open scoped ENNReal

namespace Papers.arxiv_2603_09952

/-! ### Directional-Hessian smoothness criterion -/

section DirectionalHessianCriterion

private theorem opNorm_le_of_unit_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {M : ℝ} (hM0 : 0 ≤ M)
    (hT : ∀ v : E, ‖v‖ ≤ 1 → ‖T v‖ ≤ M) : ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM0 fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have hTv := hT (‖v‖⁻¹ • v) hunit
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
      inv_mul_le_iff₀ hv_pos] at hTv
    simpa [mul_comm] using hTv

/-- Directional-Hessian `L`-smoothness bound on a convex set:
if `s` is convex, `fderiv ℝ f` is differentiable on `s`, and
`|fderiv ℝ (fderiv ℝ f) z Δ₂ Δ₁| ≤ L` for all `z ∈ s` and unit-ball perturbations `‖Δ₁‖ ≤ 1`,
`‖Δ₂‖ ≤ 1`, then `f` is `L`-smooth on `s`. -/
theorem isLSmoothOn_of_directional_hessian_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {L : ℝ} {f : E → ℝ}
    (hs : Convex ℝ s) (hf' : ∀ z ∈ s, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hL : ∀ z ∈ s, ∀ Δ₁ Δ₂ : E, ‖Δ₁‖ ≤ 1 → ‖Δ₂‖ ≤ 1 →
      |fderiv ℝ (fderiv ℝ f) z Δ₂ Δ₁| ≤ L) :
    Optimization.IsLSmoothOn s L f := by
  rw [Optimization.isLSmoothOn_iff]
  intro x hx y hy
  have hL0 : 0 ≤ L := by simpa using hL x hx 0 0 (by norm_num) (by norm_num)
  have hnorm : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L := fun z hz ↦
    opNorm_le_of_unit_le _ hL0 fun Δ₂ hΔ₂ ↦
      opNorm_le_of_unit_le _ hL0 fun Δ₁ hΔ₁ ↦ by
        simpa only [Real.norm_eq_abs] using hL z hz Δ₁ Δ₂ hΔ₁ hΔ₂
  simpa only [norm_sub_rev x y] using
    hs.norm_image_sub_le_of_norm_fderiv_le hf' hnorm hy hx

/-- Specialization of `\label{lem:directional_hessian}` to the bounded parameter ball
`Ω_C = weightBall p q h d w C`. -/
theorem isLSmoothOn_weightBall_of_directional_hessian_bound {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ} {C L : ℝ}
    {f : NetWeights p q h d w → ℝ}
    (hf' : ∀ z ∈ weightBall p q h d w C, DifferentiableAt ℝ (fderiv ℝ f) z)
    (hL : ∀ Θ ∈ weightBall p q h d w C, ∀ Δ₁ Δ₂ : NetWeights p q h d w,
      ‖Δ₁‖ ≤ 1 → ‖Δ₂‖ ≤ 1 → |fderiv ℝ (fderiv ℝ f) Θ Δ₂ Δ₁| ≤ L) :
    Optimization.IsLSmoothOn (weightBall p q h d w C) L f :=
  isLSmoothOn_of_directional_hessian_bound (convex_weightBall p q h d w C) hf' hL

end DirectionalHessianCriterion

/-! ### Width-scaling exponent under `(p, mean) → (q, mean)` geometry -/

section SmoothWidthExponent

/-- Width-scaling exponent `max(0, 2 / q - 1 / p)` governing the `L`-smoothness constant under the
`(p, mean) → (q, mean)` geometry. -/
noncomputable def smoothWidthExp (p q : ℝ≥0∞) : ℝ :=
  max 0 (2 / q.toReal - 1 / p.toReal)

/-- Unfolding equation for `smoothWidthExp`. -/
theorem smoothWidthExp_def :
    smoothWidthExp = fun p q : ℝ≥0∞ ↦ max 0 (2 / q.toReal - 1 / p.toReal) := by rfl

@[simp, grind =]
theorem smoothWidthExp_apply (p q : ℝ≥0∞) :
    smoothWidthExp p q = max 0 (2 / q.toReal - 1 / p.toReal) := by rfl

/-- The width-scaling exponent `smoothWidthExp p q` is always nonnegative. -/
theorem smoothWidthExp_nonneg (p q : ℝ≥0∞) : 0 ≤ smoothWidthExp p q := by
  rw [smoothWidthExp_apply]
  exact le_max_left 0 _

/-- For positive hidden width `w ≥ 1` (`[NeZero w]`), `1 ≤ w ^ smoothWidthExp p q`. -/
theorem one_le_rpow_smoothWidthExp {w : ℕ} [NeZero w] (p q : ℝ≥0∞) :
    (1 : ℝ) ≤ (w : ℝ) ^ smoothWidthExp p q := by
  have hw : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr (NeZero.one_le)
  exact Real.one_le_rpow hw (smoothWidthExp_nonneg p q)

/-- Width-independent regime: whenever `1 ≤ p` and `2 * p ≤ q` in
`ℝ≥0∞`, `smoothWidthExp p q = 0`. -/
theorem smoothWidthExp_eq_zero_of_two_mul_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : 2 * p ≤ q) :
    smoothWidthExp p q = 0 := by
  rw [smoothWidthExp_apply, max_eq_left_iff]
  rcases eq_or_ne q ⊤ with rfl | hqTop
  · have hp_nonneg : 0 ≤ 1 / p.toReal := one_div_nonneg.mpr ENNReal.toReal_nonneg
    simp only [ENNReal.toReal_top, div_zero, zero_sub, neg_nonpos]
    exact hp_nonneg
  · have h2pTop : 2 * p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hqTop)).ne
    have hpTop : p ≠ ⊤ := fun h ↦ h2pTop (by simp [h])
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpTop
    have hle_real : 2 * p.toReal ≤ q.toReal := by
      have hm := ENNReal.toReal_mono hqTop hpq
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hm
    have hdiv : 2 / q.toReal ≤ 1 / p.toReal := by
      calc 2 / q.toReal
          ≤ 2 / (2 * p.toReal) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hle_real
        _ = 1 / p.toReal := by field_simp
    linarith

/-- Whenever `1 ≤ p` and `2 * p ≤ q`, the width factor `w ^ smoothWidthExp p q` equals `1`. -/
theorem rpow_smoothWidthExp_eq_one_of_two_mul_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : 2 * p ≤ q)
    (w : ℕ) : (w : ℝ) ^ smoothWidthExp p q = 1 := by
  rw [smoothWidthExp_eq_zero_of_two_mul_le hp hpq, Real.rpow_zero]

/-- Under `(1, mean) → (q, mean)` geometry with `2 ≤ q`, `smoothWidthExp 1 q = 0`. -/
theorem smoothWidthExp_one_of_two_le {q : ℝ≥0∞} (hq : 2 ≤ q) :
    smoothWidthExp 1 q = 0 :=
  smoothWidthExp_eq_zero_of_two_mul_le le_rfl (by simpa using hq)

/-- Under `(1, mean) → (q, mean)` geometry with `2 ≤ q`, `w ^ smoothWidthExp 1 q = 1`. -/
theorem rpow_smoothWidthExp_one_of_two_le {q : ℝ≥0∞} (hq : 2 ≤ q) (w : ℕ) :
    (w : ℝ) ^ smoothWidthExp 1 q = 1 := by
  rw [smoothWidthExp_one_of_two_le hq, Real.rpow_zero]

/-- Under `(p, mean) → ∞` geometry, `smoothWidthExp p ⊤ = 0`. -/
theorem smoothWidthExp_top_right (p : ℝ≥0∞) : smoothWidthExp p ⊤ = 0 := by
  rw [smoothWidthExp_apply, max_eq_left_iff]
  have hp_nonneg : 0 ≤ 1 / p.toReal := one_div_nonneg.mpr ENNReal.toReal_nonneg
  simp only [ENNReal.toReal_top, div_zero, zero_sub, neg_nonpos]
  exact hp_nonneg

/-- Under `(p, mean) → ∞` geometry, `w ^ smoothWidthExp p ⊤ = 1`. -/
theorem rpow_smoothWidthExp_top_right (p : ℝ≥0∞) (w : ℕ) :
    (w : ℝ) ^ smoothWidthExp p ⊤ = 1 := by
  rw [smoothWidthExp_top_right, Real.rpow_zero]

/-- Under `(1, mean) → ∞` geometry, `smoothWidthExp 1 ⊤ = 0`. -/
theorem smoothWidthExp_one_top : smoothWidthExp 1 ⊤ = 0 :=
  smoothWidthExp_top_right 1

/-- Under `(1, mean) → ∞` geometry, `w ^ smoothWidthExp 1 ⊤ = 1`. -/
theorem rpow_smoothWidthExp_one_top (w : ℕ) :
    (w : ℝ) ^ smoothWidthExp 1 ⊤ = 1 :=
  rpow_smoothWidthExp_top_right 1 w

/-- Under Muon `(2, mean) → (2, mean)` geometry, `smoothWidthExp 2 2 = 1 / 2`. -/
theorem smoothWidthExp_two_two : smoothWidthExp 2 2 = 1 / 2 := by
  rw [smoothWidthExp_apply]
  norm_num

/-- Under Muon `(2, mean) → (2, mean)` geometry, `w ^ smoothWidthExp 2 2 = √w`. -/
theorem rpow_smoothWidthExp_two_two (w : ℕ) :
    (w : ℝ) ^ smoothWidthExp 2 2 = Real.sqrt w := by
  rw [smoothWidthExp_two_two, Real.sqrt_eq_rpow]

end SmoothWidthExponent

/-! ### Recursive second-order directional derivative bounds -/

section SecondOrderRecursionBounds

/-- Width-independent recursive coefficient bounding `‖d2ActHidden σ x k hk Θ Δ₁ Δ₂‖_{(p, mean)}`
up to the width factor `w ^ smoothWidthExp p q`. -/
def d2ActCoeff (B_x C Lσ Mσ A₀ : ℝ) : ℕ → ℝ
  | 0 => Mσ * (dPreActBound B_x C Lσ A₀ 0) ^ 2
  | k + 1 =>
      Mσ * (dPreActBound B_x C Lσ A₀ (k + 1)) ^ 2 +
        Lσ * (2 * dActBound B_x C Lσ A₀ k + C * d2ActCoeff B_x C Lσ Mσ A₀ k)

/-- Width-independent recursive coefficient bounding
`‖d2PreActHidden σ x k hk Θ Δ₁ Δ₂‖_{(q, mean)}` up to `w ^ smoothWidthExp p q`. -/
def d2PreActCoeff (B_x C Lσ Mσ A₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * dActBound B_x C Lσ A₀ k + C * d2ActCoeff B_x C Lσ Mσ A₀ k

/-- Width-independent coefficient for the output pre-activation second directional derivative. -/
def preActLastHessianCoeff (B_x C Lσ Mσ A₀ : ℝ) (h : ℕ) : ℝ :=
  2 * dActBound B_x C Lσ A₀ h + C * d2ActCoeff B_x C Lσ Mσ A₀ h

/-- Width-independent coefficient for the network output second directional derivative. -/
def evalHessianCoeff (B_x C Lσ Mσ A₀ : ℝ) (h : ℕ) : ℝ :=
  Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2 + Lσ * preActLastHessianCoeff B_x C Lσ Mσ A₀ h

/-- Width-independent coefficient for the loss objective second directional derivative. -/
def netLossHessianCoeff (B_x C Lσ Mσ LJ MJ A₀ : ℝ) (h : ℕ) : ℝ :=
  MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2 + LJ * evalHessianCoeff B_x C Lσ Mσ A₀ h

@[simp]
theorem d2ActCoeff_zero (B_x C Lσ Mσ A₀ : ℝ) :
    d2ActCoeff B_x C Lσ Mσ A₀ 0 = Mσ * (dPreActBound B_x C Lσ A₀ 0) ^ 2 := by rfl

@[simp]
theorem d2ActCoeff_succ (B_x C Lσ Mσ A₀ : ℝ) (k : ℕ) :
    d2ActCoeff B_x C Lσ Mσ A₀ (k + 1) =
      Mσ * (dPreActBound B_x C Lσ A₀ (k + 1)) ^ 2 +
        Lσ * (2 * dActBound B_x C Lσ A₀ k + C * d2ActCoeff B_x C Lσ Mσ A₀ k) := by rfl

@[simp]
theorem d2PreActCoeff_zero (B_x C Lσ Mσ A₀ : ℝ) :
    d2PreActCoeff B_x C Lσ Mσ A₀ 0 = 0 := by rfl

@[simp]
theorem d2PreActCoeff_succ (B_x C Lσ Mσ A₀ : ℝ) (k : ℕ) :
    d2PreActCoeff B_x C Lσ Mσ A₀ (k + 1) =
      2 * dActBound B_x C Lσ A₀ k + C * d2ActCoeff B_x C Lσ Mσ A₀ k := by rfl

theorem preActLastHessianCoeff_def :
    preActLastHessianCoeff = fun B_x C Lσ Mσ A₀ h ↦
      2 * dActBound B_x C Lσ A₀ h + C * d2ActCoeff B_x C Lσ Mσ A₀ h := by rfl

@[simp]
theorem preActLastHessianCoeff_apply (B_x C Lσ Mσ A₀ : ℝ) (h : ℕ) :
    preActLastHessianCoeff B_x C Lσ Mσ A₀ h =
      2 * dActBound B_x C Lσ A₀ h + C * d2ActCoeff B_x C Lσ Mσ A₀ h := by rfl

theorem evalHessianCoeff_def :
    evalHessianCoeff = fun B_x C Lσ Mσ A₀ h ↦
      Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2 +
        Lσ * preActLastHessianCoeff B_x C Lσ Mσ A₀ h := by rfl

@[simp]
theorem evalHessianCoeff_apply (B_x C Lσ Mσ A₀ : ℝ) (h : ℕ) :
    evalHessianCoeff B_x C Lσ Mσ A₀ h =
      Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2 +
        Lσ * preActLastHessianCoeff B_x C Lσ Mσ A₀ h := by rfl

theorem netLossHessianCoeff_def :
    netLossHessianCoeff = fun B_x C Lσ Mσ LJ MJ A₀ h ↦
      MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2 + LJ * evalHessianCoeff B_x C Lσ Mσ A₀ h := by rfl

@[simp]
theorem netLossHessianCoeff_apply (B_x C Lσ Mσ LJ MJ A₀ : ℝ) (h : ℕ) :
    netLossHessianCoeff B_x C Lσ Mσ LJ MJ A₀ h =
      MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2 + LJ * evalHessianCoeff B_x C Lσ Mσ A₀ h := by rfl

theorem d2ActCoeff_nonneg {B_x C Lσ Mσ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C) (hL : 0 ≤ Lσ)
    (hM : 0 ≤ Mσ) (hA : 0 ≤ A₀) (k : ℕ) :
    0 ≤ d2ActCoeff B_x C Lσ Mσ A₀ k := by
  induction k with
  | zero =>
    rw [d2ActCoeff_zero]
    positivity
  | succ k ih =>
    rw [d2ActCoeff_succ, dActBound_apply]
    have hd := dPreActBound_nonneg hBx hC hL hA k
    positivity

theorem d2PreActCoeff_nonneg {B_x C Lσ Mσ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C) (hL : 0 ≤ Lσ)
    (hM : 0 ≤ Mσ) (hA : 0 ≤ A₀) (k : ℕ) :
    0 ≤ d2PreActCoeff B_x C Lσ Mσ A₀ k := by
  cases k with
  | zero =>
    rw [d2PreActCoeff_zero]
  | succ k =>
    rw [d2PreActCoeff_succ, dActBound_apply]
    have hd := dPreActBound_nonneg hBx hC hL hA k
    have hd2 := d2ActCoeff_nonneg hBx hC hL hM hA k
    positivity

theorem preActLastHessianCoeff_nonneg {B_x C Lσ Mσ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C)
    (hL : 0 ≤ Lσ) (hM : 0 ≤ Mσ) (hA : 0 ≤ A₀) (h : ℕ) :
    0 ≤ preActLastHessianCoeff B_x C Lσ Mσ A₀ h := by
  rw [preActLastHessianCoeff_apply, dActBound_apply]
  have hd := dPreActBound_nonneg hBx hC hL hA h
  have hd2 := d2ActCoeff_nonneg hBx hC hL hM hA h
  positivity

theorem evalHessianCoeff_pos {B_x C Lσ Mσ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C)
    (hL : 0 < Lσ) (hM : 0 < Mσ) (hA : 0 ≤ A₀) (h : ℕ) :
    0 < evalHessianCoeff B_x C Lσ Mσ A₀ h := by
  rw [evalHessianCoeff_apply, preActLastDerivBound_apply, dActBound_apply]
  have hf := forwardBound_nonneg hBx hC hL.le hA h
  have hd := dPreActBound_nonneg hBx hC hL.le hA h
  have hp := preActLastHessianCoeff_nonneg hBx hC hL.le hM.le hA h
  have hbase : 0 < forwardBound B_x C Lσ A₀ h + C * (Lσ * dPreActBound B_x C Lσ A₀ h) + 1 := by
    positivity
  positivity

theorem netLossHessianCoeff_pos {B_x C Lσ Mσ LJ MJ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C)
    (hLσ : 0 < Lσ) (hMσ : 0 < Mσ) (hLJ : 0 < LJ) (hMJ : 0 < MJ) (hA : 0 ≤ A₀) (h : ℕ) :
    0 < netLossHessianCoeff B_x C Lσ Mσ LJ MJ A₀ h := by
  rw [netLossHessianCoeff_apply, evalDerivBound_apply, preActLastDerivBound_apply,
    dActBound_apply]
  have hf := forwardBound_nonneg hBx hC hLσ.le hA h
  have hd := dPreActBound_nonneg hBx hC hLσ.le hA h
  have he := evalHessianCoeff_pos hBx hC hLσ hMσ hA h
  positivity

private theorem norm_d2ActHidden_step_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ}
    {σ : ℝ → ℝ} {Lσ Mσ A₀ B_x C B_pre2 : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hL : ∀ z, |deriv σ z| ≤ Lσ) (hM : ∀ z, |deriv (deriv σ) z| ≤ Mσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ₁ Δ₂ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΔ₁ : ‖Δ₁‖ ≤ 1) (hΔ₂ : ‖Δ₂‖ ≤ 1) (k : ℕ) (hk : k ≤ h)
    (hpre2 : ‖toMeanLp q (d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖ ≤
      B_pre2 * (w : ℝ) ^ smoothWidthExp p q) :
    ‖toMeanLp p (d2ActHidden σ x k hk Θ Δ₁ Δ₂)‖ ≤
      (Mσ * (dPreActBound B_x C Lσ A₀ k) ^ 2 + Lσ * B_pre2) * (w : ℝ) ^ smoothWidthExp p q := by
  have hp : 1 ≤ p := Fact.out
  have hq : 1 ≤ q := Fact.out
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  have hM0 : 0 ≤ Mσ := (abs_nonneg _).trans (hM 0)
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans hA
  have hBx0 : 0 ≤ B_x := (norm_nonneg _).trans hx
  have hd1 := norm_dPreActHidden_le hpq hσ hL hA hC hx hΘ hΔ₁ k hk
  have hd2 := norm_dPreActHidden_le hpq hσ hL hA hC hx hΘ hΔ₂ k hk
  have hd_nonneg := dPreActBound_nonneg hBx0 hC hL0 hA0 k
  have hw_nonneg : 0 ≤ (w : ℝ) ^ smoothWidthExp p q := Real.rpow_nonneg (Nat.cast_nonneg w) _
  rw [d2ActHidden_eq hσ, map_add]
  have hquad :
      ‖toMeanLp p ((fun r ↦ deriv (deriv σ) (preActHidden σ x Θ k hk r)) *
          (dPreActHidden σ x k hk Θ Δ₂ * dPreActHidden σ x k hk Θ Δ₁))‖ ≤
        Mσ * (dPreActBound B_x C Lσ A₀ k) ^ 2 * (w : ℝ) ^ smoothWidthExp p q := by
    have hstep1 := norm_toMeanLp_mul_le_const hp hM0
      (fun r ↦ deriv (deriv σ) (preActHidden σ x Θ k hk r))
      (dPreActHidden σ x k hk Θ Δ₂ * dPreActHidden σ x k hk Θ Δ₁) fun r ↦ hM _
    have hstep2 := norm_toMeanLp_mul_le hp hq
      (dPreActHidden σ x k hk Θ Δ₂) (dPreActHidden σ x k hk Θ Δ₁)
    rw [← smoothWidthExp_apply] at hstep2
    have hprod : ‖toMeanLp q (dPreActHidden σ x k hk Θ Δ₂)‖ *
          ‖toMeanLp q (dPreActHidden σ x k hk Θ Δ₁)‖ ≤
        dPreActBound B_x C Lσ A₀ k * dPreActBound B_x C Lσ A₀ k :=
      mul_le_mul hd2 hd1 (norm_nonneg _) hd_nonneg
    calc ‖toMeanLp p ((fun r ↦ deriv (deriv σ) (preActHidden σ x Θ k hk r)) *
            (dPreActHidden σ x k hk Θ Δ₂ * dPreActHidden σ x k hk Θ Δ₁))‖
        ≤ Mσ * ‖toMeanLp p (dPreActHidden σ x k hk Θ Δ₂ * dPreActHidden σ x k hk Θ Δ₁)‖ := hstep1
      _ ≤ Mσ * ((w : ℝ) ^ smoothWidthExp p q *
            (‖toMeanLp q (dPreActHidden σ x k hk Θ Δ₂)‖ *
              ‖toMeanLp q (dPreActHidden σ x k hk Θ Δ₁)‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          simpa only [mul_assoc] using hstep2
      _ ≤ Mσ * ((w : ℝ) ^ smoothWidthExp p q *
            (dPreActBound B_x C Lσ A₀ k * dPreActBound B_x C Lσ A₀ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hw_nonneg) hM0
      _ = Mσ * (dPreActBound B_x C Lσ A₀ k) ^ 2 * (w : ℝ) ^ smoothWidthExp p q := by ring
  have hlin :
      ‖toMeanLp p ((fun r ↦ deriv σ (preActHidden σ x Θ k hk r)) *
          d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖ ≤
        Lσ * B_pre2 * (w : ℝ) ^ smoothWidthExp p q := by
    calc ‖toMeanLp p ((fun r ↦ deriv σ (preActHidden σ x Θ k hk r)) *
            d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖
        ≤ Lσ * ‖toMeanLp p (d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖ :=
          norm_toMeanLp_mul_le_const hp hL0 _ _ fun r ↦ hL _
      _ ≤ Lσ * ‖toMeanLp q (d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖ :=
          mul_le_mul_of_nonneg_left (norm_toMeanLp_mono hp hpq _) hL0
      _ ≤ Lσ * (B_pre2 * (w : ℝ) ^ smoothWidthExp p q) :=
          mul_le_mul_of_nonneg_left hpre2 hL0
      _ = Lσ * B_pre2 * (w : ℝ) ^ smoothWidthExp p q := by ring
  calc ‖toMeanLp p ((fun r ↦ deriv (deriv σ) (preActHidden σ x Θ k hk r)) *
            (dPreActHidden σ x k hk Θ Δ₂ * dPreActHidden σ x k hk Θ Δ₁)) +
          toMeanLp p ((fun r ↦ deriv σ (preActHidden σ x Θ k hk r)) *
            d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖
      ≤ Mσ * (dPreActBound B_x C Lσ A₀ k) ^ 2 * (w : ℝ) ^ smoothWidthExp p q +
          Lσ * B_pre2 * (w : ℝ) ^ smoothWidthExp p q :=
        (norm_add_le _ _).trans (add_le_add hquad hlin)
    _ = (Mσ * (dPreActBound B_x C Lσ A₀ k) ^ 2 + Lσ * B_pre2) *
          (w : ℝ) ^ smoothWidthExp p q := by ring

/-- Simultaneous recursive bounds on `‖d2PreActHidden‖_{(q, mean)}` and
`‖d2ActHidden‖_{(p, mean)}` across hidden layers `k ≤ h`, scaling as
`w ^ smoothWidthExp p q`. -/
theorem norm_d2PreActHidden_and_d2ActHidden_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ : ℝ → ℝ} {Lσ Mσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hL : ∀ z, |deriv σ z| ≤ Lσ) (hM : ∀ z, |deriv (deriv σ) z| ≤ Mσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ₁ Δ₂ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΔ₁ : ‖Δ₁‖ ≤ 1) (hΔ₂ : ‖Δ₂‖ ≤ 1) (k : ℕ) (hk : k ≤ h) :
    ‖toMeanLp q (d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖ ≤
        d2PreActCoeff B_x C Lσ Mσ A₀ k * (w : ℝ) ^ smoothWidthExp p q ∧
      ‖toMeanLp p (d2ActHidden σ x k hk Θ Δ₁ Δ₂)‖ ≤
        d2ActCoeff B_x C Lσ Mσ A₀ k * (w : ℝ) ^ smoothWidthExp p q := by
  have hp : 1 ≤ p := Fact.out
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans hA
  have hBx0 : 0 ≤ B_x := (norm_nonneg _).trans hx
  have hΘ_norm : ‖Θ‖ ≤ C := mem_weightBall_iff.mp hΘ
  have hw1 : (1 : ℝ) ≤ (w : ℝ) ^ smoothWidthExp p q := one_le_rpow_smoothWidthExp p q
  induction k with
  | zero =>
    have hpre0 : ‖toMeanLp q (d2PreActHidden σ x 0 hk Θ Δ₁ Δ₂)‖ ≤
        d2PreActCoeff B_x C Lσ Mσ A₀ 0 * (w : ℝ) ^ smoothWidthExp p q := by
      rw [d2PreActHidden_zero_eq, map_zero, norm_zero, d2PreActCoeff_zero, zero_mul]
    refine ⟨hpre0, ?_⟩
    have hact0 := norm_d2ActHidden_step_le hpq hσ hL hM hA hC hx hΘ hΔ₁ hΔ₂ 0 hk hpre0
    simpa only [d2PreActCoeff_zero, mul_zero, add_zero, d2ActCoeff_zero] using hact0
  | succ k ih =>
    have hk' : k ≤ h := Nat.le_of_succ_le hk
    have hd2Act_prev := (ih hk').2
    have hdAct1 := norm_dActHidden_le hpq hσ hL hA hC hx hΘ hΔ₁ k hk'
    have hdAct2 := norm_dActHidden_le hpq hσ hL hA hC hx hΘ hΔ₂ k hk'
    have hdAct_nonneg : 0 ≤ dActBound B_x C Lσ A₀ k := by
      rw [dActBound_apply]
      exact mul_nonneg hL0 (dPreActBound_nonneg hBx0 hC hL0 hA0 k)
    have hpre : ‖toMeanLp q (d2PreActHidden σ x (k + 1) hk Θ Δ₁ Δ₂)‖ ≤
        d2PreActCoeff B_x C Lσ Mσ A₀ (k + 1) * (w : ℝ) ^ smoothWidthExp p q := by
      rw [d2PreActHidden_succ_eq hσ, map_add, map_add, d2PreActCoeff_succ]
      have ht1 : ‖toMeanLp q ((Δ₁.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₂)‖ ≤
          dActBound B_x C Lσ A₀ k * (w : ℝ) ^ smoothWidthExp p q := by
        calc ‖toMeanLp q ((Δ₁.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₂)‖
            ≤ meanOpNorm p q (Δ₁.wMid ⟨k, hk⟩) * ‖toMeanLp p (dActHidden σ x k hk' Θ Δ₂)‖ :=
              meanOpNorm_mul_vec_le p q _ _
          _ ≤ 1 * ‖toMeanLp q (dActHidden σ x k hk' Θ Δ₂)‖ :=
              mul_le_mul ((meanOpNorm_wMid_le Δ₁ ⟨k, hk⟩).trans hΔ₁)
                (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) zero_le_one
          _ ≤ dActBound B_x C Lσ A₀ k * 1 := by linarith
          _ ≤ dActBound B_x C Lσ A₀ k * (w : ℝ) ^ smoothWidthExp p q :=
              mul_le_mul_of_nonneg_left hw1 hdAct_nonneg
      have ht2 : ‖toMeanLp q ((Δ₂.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₁)‖ ≤
          dActBound B_x C Lσ A₀ k * (w : ℝ) ^ smoothWidthExp p q := by
        calc ‖toMeanLp q ((Δ₂.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₁)‖
            ≤ meanOpNorm p q (Δ₂.wMid ⟨k, hk⟩) * ‖toMeanLp p (dActHidden σ x k hk' Θ Δ₁)‖ :=
              meanOpNorm_mul_vec_le p q _ _
          _ ≤ 1 * ‖toMeanLp q (dActHidden σ x k hk' Θ Δ₁)‖ :=
              mul_le_mul ((meanOpNorm_wMid_le Δ₂ ⟨k, hk⟩).trans hΔ₂)
                (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) zero_le_one
          _ ≤ dActBound B_x C Lσ A₀ k * 1 := by linarith
          _ ≤ dActBound B_x C Lσ A₀ k * (w : ℝ) ^ smoothWidthExp p q :=
              mul_le_mul_of_nonneg_left hw1 hdAct_nonneg
      have ht3 : ‖toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ d2ActHidden σ x k hk' Θ Δ₁ Δ₂)‖ ≤
          C * (d2ActCoeff B_x C Lσ Mσ A₀ k * (w : ℝ) ^ smoothWidthExp p q) := by
        calc ‖toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ d2ActHidden σ x k hk' Θ Δ₁ Δ₂)‖
            ≤ meanOpNorm p q (Θ.wMid ⟨k, hk⟩) *
                ‖toMeanLp p (d2ActHidden σ x k hk' Θ Δ₁ Δ₂)‖ :=
              meanOpNorm_mul_vec_le p q _ _
          _ ≤ C * (d2ActCoeff B_x C Lσ Mσ A₀ k * (w : ℝ) ^ smoothWidthExp p q) :=
              mul_le_mul ((meanOpNorm_wMid_le Θ ⟨k, hk⟩).trans hΘ_norm)
                hd2Act_prev (norm_nonneg _) hC
      calc ‖toMeanLp q ((Δ₁.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₂) +
              toMeanLp q ((Δ₂.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₁) +
              toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ d2ActHidden σ x k hk' Θ Δ₁ Δ₂)‖
          ≤ (‖toMeanLp q ((Δ₁.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₂)‖ +
              ‖toMeanLp q ((Δ₂.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k hk' Θ Δ₁)‖) +
              ‖toMeanLp q ((Θ.wMid ⟨k, hk⟩) *ᵥ d2ActHidden σ x k hk' Θ Δ₁ Δ₂)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (dActBound B_x C Lσ A₀ k * (w : ℝ) ^ smoothWidthExp p q +
              dActBound B_x C Lσ A₀ k * (w : ℝ) ^ smoothWidthExp p q) +
              C * (d2ActCoeff B_x C Lσ Mσ A₀ k * (w : ℝ) ^ smoothWidthExp p q) :=
            add_le_add (add_le_add ht1 ht2) ht3
        _ = (2 * dActBound B_x C Lσ A₀ k + C * d2ActCoeff B_x C Lσ Mσ A₀ k) *
              (w : ℝ) ^ smoothWidthExp p q := by ring
    refine ⟨hpre, ?_⟩
    have hact := norm_d2ActHidden_step_le hpq hσ hL hM hA hC hx hΘ hΔ₁ hΔ₂ (k + 1) hk hpre
    simpa only [d2PreActCoeff_succ, d2ActCoeff_succ] using hact

theorem norm_d2PreActHidden_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ : ℝ → ℝ} {Lσ Mσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hL : ∀ z, |deriv σ z| ≤ Lσ) (hM : ∀ z, |deriv (deriv σ) z| ≤ Mσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ₁ Δ₂ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΔ₁ : ‖Δ₁‖ ≤ 1) (hΔ₂ : ‖Δ₂‖ ≤ 1) (k : ℕ) (hk : k ≤ h) :
    ‖toMeanLp q (d2PreActHidden σ x k hk Θ Δ₁ Δ₂)‖ ≤
      d2PreActCoeff B_x C Lσ Mσ A₀ k * (w : ℝ) ^ smoothWidthExp p q :=
  (norm_d2PreActHidden_and_d2ActHidden_le hpq hσ hL hM hA hC hx hΘ hΔ₁ hΔ₂ k hk).1

theorem norm_d2ActHidden_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ : ℝ → ℝ} {Lσ Mσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hL : ∀ z, |deriv σ z| ≤ Lσ) (hM : ∀ z, |deriv (deriv σ) z| ≤ Mσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ₁ Δ₂ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΔ₁ : ‖Δ₁‖ ≤ 1) (hΔ₂ : ‖Δ₂‖ ≤ 1) (k : ℕ) (hk : k ≤ h) :
    ‖toMeanLp p (d2ActHidden σ x k hk Θ Δ₁ Δ₂)‖ ≤
      d2ActCoeff B_x C Lσ Mσ A₀ k * (w : ℝ) ^ smoothWidthExp p q :=
  (norm_d2PreActHidden_and_d2ActHidden_le hpq hσ hL hM hA hC hx hΘ hΔ₁ hΔ₂ k hk).2

/-- Second-order directional derivative bound on the output pre-activation `preActLast`. -/
theorem abs_fderiv2_preActLast_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ : ℝ → ℝ} {Lσ Mσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hL : ∀ z, |deriv σ z| ≤ Lσ) (hM : ∀ z, |deriv (deriv σ) z| ≤ Mσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ₁ Δ₂ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΔ₁ : ‖Δ₁‖ ≤ 1) (hΔ₂ : ‖Δ₂‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (preActLast σ x)) Θ Δ₂ Δ₁| ≤
      preActLastHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by
  have hp : 1 ≤ p := Fact.out
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans hA
  have hBx0 : 0 ≤ B_x := (norm_nonneg _).trans hx
  have hΘ_norm : ‖Θ‖ ≤ C := mem_weightBall_iff.mp hΘ
  have hw1 : (1 : ℝ) ≤ (w : ℝ) ^ smoothWidthExp p q := one_le_rpow_smoothWidthExp p q
  have hdAct1 := norm_dActHidden_le hpq hσ hL hA hC hx hΘ hΔ₁ h le_rfl
  have hdAct2 := norm_dActHidden_le hpq hσ hL hA hC hx hΘ hΔ₂ h le_rfl
  have hd2Act := norm_d2ActHidden_le hpq hσ hL hM hA hC hx hΘ hΔ₁ hΔ₂ h le_rfl
  have hdAct_nonneg : 0 ≤ dActBound B_x C Lσ A₀ h := by
    rw [dActBound_apply]
    exact mul_nonneg hL0 (dPreActBound_nonneg hBx0 hC hL0 hA0 h)
  rw [fderiv2_preActLast_apply hσ, preActLastHessianCoeff_apply]
  have ht1 : |(Δ₁.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₂) 0| ≤
      dActBound B_x C Lσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by
    calc |(Δ₁.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₂) 0|
        ≤ meanOpNorm p ⊤ Δ₁.wLast * ‖toMeanLp p (dActHidden σ x h le_rfl Θ Δ₂)‖ :=
          abs_mulVec_fin_one_le _ _
      _ ≤ 1 * ‖toMeanLp q (dActHidden σ x h le_rfl Θ Δ₂)‖ :=
          mul_le_mul ((meanOpNorm_wLast_le Δ₁).trans hΔ₁)
            (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) zero_le_one
      _ ≤ dActBound B_x C Lσ A₀ h * 1 := by linarith
      _ ≤ dActBound B_x C Lσ A₀ h * (w : ℝ) ^ smoothWidthExp p q :=
          mul_le_mul_of_nonneg_left hw1 hdAct_nonneg
  have ht2 : |(Δ₂.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₁) 0| ≤
      dActBound B_x C Lσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by
    calc |(Δ₂.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₁) 0|
        ≤ meanOpNorm p ⊤ Δ₂.wLast * ‖toMeanLp p (dActHidden σ x h le_rfl Θ Δ₁)‖ :=
          abs_mulVec_fin_one_le _ _
      _ ≤ 1 * ‖toMeanLp q (dActHidden σ x h le_rfl Θ Δ₁)‖ :=
          mul_le_mul ((meanOpNorm_wLast_le Δ₂).trans hΔ₂)
            (norm_toMeanLp_mono hp hpq _) (norm_nonneg _) zero_le_one
      _ ≤ dActBound B_x C Lσ A₀ h * 1 := by linarith
      _ ≤ dActBound B_x C Lσ A₀ h * (w : ℝ) ^ smoothWidthExp p q :=
          mul_le_mul_of_nonneg_left hw1 hdAct_nonneg
  have ht3 : |(Θ.wLast *ᵥ d2ActHidden σ x h le_rfl Θ Δ₁ Δ₂) 0| ≤
      C * (d2ActCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q) := by
    calc |(Θ.wLast *ᵥ d2ActHidden σ x h le_rfl Θ Δ₁ Δ₂) 0|
        ≤ meanOpNorm p ⊤ Θ.wLast * ‖toMeanLp p (d2ActHidden σ x h le_rfl Θ Δ₁ Δ₂)‖ :=
          abs_mulVec_fin_one_le _ _
      _ ≤ C * (d2ActCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q) :=
          mul_le_mul ((meanOpNorm_wLast_le Θ).trans hΘ_norm) hd2Act (norm_nonneg _) hC
  calc |(Δ₁.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₂) 0 +
          (Δ₂.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₁) 0 +
          (Θ.wLast *ᵥ d2ActHidden σ x h le_rfl Θ Δ₁ Δ₂) 0|
      ≤ (|(Δ₁.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₂) 0| +
          |(Δ₂.wLast *ᵥ dActHidden σ x h le_rfl Θ Δ₁) 0|) +
          |(Θ.wLast *ᵥ d2ActHidden σ x h le_rfl Θ Δ₁ Δ₂) 0| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (dActBound B_x C Lσ A₀ h * (w : ℝ) ^ smoothWidthExp p q +
          dActBound B_x C Lσ A₀ h * (w : ℝ) ^ smoothWidthExp p q) +
          C * (d2ActCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q) :=
        add_le_add (add_le_add ht1 ht2) ht3
    _ = (2 * dActBound B_x C Lσ A₀ h + C * d2ActCoeff B_x C Lσ Mσ A₀ h) *
          (w : ℝ) ^ smoothWidthExp p q := by ring

/-- Second-order directional derivative bound on the scalar network output `evalNet`. -/
theorem abs_fderiv2_evalNet_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ : ℝ → ℝ} {Lσ Mσ A₀ B_x C : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hL : ∀ z, |deriv σ z| ≤ Lσ) (hM : ∀ z, |deriv (deriv σ) z| ≤ Mσ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ₁ Δ₂ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΔ₁ : ‖Δ₁‖ ≤ 1) (hΔ₂ : ‖Δ₂‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (evalNet σ x)) Θ Δ₂ Δ₁| ≤
      evalHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by
  have hL0 : 0 ≤ Lσ := (abs_nonneg _).trans (hL 0)
  have hM0 : 0 ≤ Mσ := (abs_nonneg _).trans (hM 0)
  have hw1 : (1 : ℝ) ≤ (w : ℝ) ^ smoothWidthExp p q := one_le_rpow_smoothWidthExp p q
  have hd1 := abs_fderiv_preActLast_le hpq hσ hL hA hC hx hΘ hΔ₁
  have hd2 := abs_fderiv_preActLast_le hpq hσ hL hA hC hx hΘ hΔ₂
  have hd2_last := abs_fderiv2_preActLast_le hpq hσ hL hM hA hC hx hΘ hΔ₁ hΔ₂
  have hpb_nonneg : 0 ≤ preActLastDerivBound B_x C Lσ A₀ h := (abs_nonneg _).trans hd1
  rw [fderiv2_evalNet_apply hσ, evalHessianCoeff_apply]
  have hquad : |deriv (deriv σ) (preActLast σ x Θ) *
        fderiv ℝ (preActLast σ x) Θ Δ₂ * fderiv ℝ (preActLast σ x) Θ Δ₁| ≤
      Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2 * (w : ℝ) ^ smoothWidthExp p q := by
    rw [abs_mul, abs_mul]
    have hprod : |fderiv ℝ (preActLast σ x) Θ Δ₂| * |fderiv ℝ (preActLast σ x) Θ Δ₁| ≤
        preActLastDerivBound B_x C Lσ A₀ h * preActLastDerivBound B_x C Lσ A₀ h :=
      mul_le_mul hd2 hd1 (abs_nonneg _) hpb_nonneg
    calc |deriv (deriv σ) (preActLast σ x Θ)| *
            |fderiv ℝ (preActLast σ x) Θ Δ₂| * |fderiv ℝ (preActLast σ x) Θ Δ₁|
        ≤ Mσ * (preActLastDerivBound B_x C Lσ A₀ h * preActLastDerivBound B_x C Lσ A₀ h) := by
          rw [mul_assoc]
          exact mul_le_mul (hM _) hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM0
      _ = (Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2) * 1 := by ring
      _ ≤ (Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2) * (w : ℝ) ^ smoothWidthExp p q :=
          mul_le_mul_of_nonneg_left hw1 (by positivity)
  have hlin : |deriv σ (preActLast σ x Θ) * fderiv ℝ (fderiv ℝ (preActLast σ x)) Θ Δ₂ Δ₁| ≤
      Lσ * preActLastHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by
    rw [abs_mul]
    calc |deriv σ (preActLast σ x Θ)| * |fderiv ℝ (fderiv ℝ (preActLast σ x)) Θ Δ₂ Δ₁|
        ≤ Lσ * (preActLastHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q) :=
          mul_le_mul (hL _) hd2_last (abs_nonneg _) hL0
      _ = Lσ * preActLastHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by ring
  calc |deriv (deriv σ) (preActLast σ x Θ) *
            fderiv ℝ (preActLast σ x) Θ Δ₂ * fderiv ℝ (preActLast σ x) Θ Δ₁ +
          deriv σ (preActLast σ x Θ) * fderiv ℝ (fderiv ℝ (preActLast σ x)) Θ Δ₂ Δ₁|
      ≤ Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2 * (w : ℝ) ^ smoothWidthExp p q +
          Lσ * preActLastHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q :=
        (abs_add_le _ _).trans (add_le_add hquad hlin)
    _ = (Mσ * (preActLastDerivBound B_x C Lσ A₀ h) ^ 2 +
          Lσ * preActLastHessianCoeff B_x C Lσ Mσ A₀ h) * (w : ℝ) ^ smoothWidthExp p q := by ring

/-- Second-order chain-rule inequality reducing the directional Hessian of `netLoss` to first and
second directional derivatives of `evalNet`. -/
theorem abs_fderiv2_netLoss_chain_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ loss : ℝ → ℝ} {LJ MJ : ℝ} (hσ : ContDiff ℝ 2 σ) (hloss : ContDiff ℝ 2 loss)
    (hLJ : ∀ z, |deriv loss z| ≤ LJ) (hMJ : ∀ z, |deriv (deriv loss) z| ≤ MJ)
    (x : Fin d → ℝ) (Θ Δ₁ Δ₂ : NetWeights p q h d w) :
    |fderiv ℝ (fderiv ℝ (netLoss σ loss x)) Θ Δ₂ Δ₁| ≤
      MJ * |fderiv ℝ (evalNet σ x) Θ Δ₁| * |fderiv ℝ (evalNet σ x) Θ Δ₂| +
        LJ * |fderiv ℝ (fderiv ℝ (evalNet σ x)) Θ Δ₂ Δ₁| := by
  have hLJ0 : 0 ≤ LJ := (abs_nonneg _).trans (hLJ 0)
  have hMJ0 : 0 ≤ MJ := (abs_nonneg _).trans (hMJ 0)
  rw [fderiv2_netLoss_apply hσ hloss]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul]
    calc |deriv (deriv loss) (evalNet σ x Θ)| *
            |fderiv ℝ (evalNet σ x) Θ Δ₂| * |fderiv ℝ (evalNet σ x) Θ Δ₁|
        ≤ MJ * |fderiv ℝ (evalNet σ x) Θ Δ₂| * |fderiv ℝ (evalNet σ x) Θ Δ₁| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hMJ _) (abs_nonneg _)) (abs_nonneg _)
      _ = MJ * |fderiv ℝ (evalNet σ x) Θ Δ₁| * |fderiv ℝ (evalNet σ x) Θ Δ₂| := by ring
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hLJ _) (abs_nonneg _)

/-- Uniform directional-Hessian bound on `netLoss` over `Θ ∈ Ω_C` and unit-ball directions
`‖Δ₁‖ ≤ 1`, `‖Δ₂‖ ≤ 1`. -/
theorem abs_fderiv2_netLoss_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ A₀ B_x C : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hloss : ContDiff ℝ 2 loss)
    (hLσ : ∀ z, |deriv σ z| ≤ Lσ) (hMσ : ∀ z, |deriv (deriv σ) z| ≤ Mσ)
    (hLJ : ∀ z, |deriv loss z| ≤ LJ) (hMJ : ∀ z, |deriv (deriv loss) z| ≤ MJ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ₁ Δ₂ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΔ₁ : ‖Δ₁‖ ≤ 1) (hΔ₂ : ‖Δ₂‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ (netLoss σ loss x)) Θ Δ₂ Δ₁| ≤
      netLossHessianCoeff B_x C Lσ Mσ LJ MJ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by
  have hLJ0 : 0 ≤ LJ := (abs_nonneg _).trans (hLJ 0)
  have hMJ0 : 0 ≤ MJ := (abs_nonneg _).trans (hMJ 0)
  have hw1 : (1 : ℝ) ≤ (w : ℝ) ^ smoothWidthExp p q := one_le_rpow_smoothWidthExp p q
  have hd1 := abs_fderiv_evalNet_le hpq hσ hLσ hA hC hx hΘ hΔ₁
  have hd2 := abs_fderiv_evalNet_le hpq hσ hLσ hA hC hx hΘ hΔ₂
  have hd2_eval := abs_fderiv2_evalNet_le hpq hσ hLσ hMσ hA hC hx hΘ hΔ₁ hΔ₂
  have heb_nonneg : 0 ≤ evalDerivBound B_x C Lσ A₀ h := (abs_nonneg _).trans hd1
  have hchain := abs_fderiv2_netLoss_chain_le hσ hloss hLJ hMJ x Θ Δ₁ Δ₂
  have hprod : |fderiv ℝ (evalNet σ x) Θ Δ₁| * |fderiv ℝ (evalNet σ x) Θ Δ₂| ≤
      evalDerivBound B_x C Lσ A₀ h * evalDerivBound B_x C Lσ A₀ h :=
    mul_le_mul hd1 hd2 (abs_nonneg _) heb_nonneg
  have hquad : MJ * |fderiv ℝ (evalNet σ x) Θ Δ₁| * |fderiv ℝ (evalNet σ x) Θ Δ₂| ≤
      MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2 * (w : ℝ) ^ smoothWidthExp p q := by
    calc MJ * |fderiv ℝ (evalNet σ x) Θ Δ₁| * |fderiv ℝ (evalNet σ x) Θ Δ₂|
        = MJ * (|fderiv ℝ (evalNet σ x) Θ Δ₁| * |fderiv ℝ (evalNet σ x) Θ Δ₂|) := by ring
      _ ≤ MJ * (evalDerivBound B_x C Lσ A₀ h * evalDerivBound B_x C Lσ A₀ h) :=
          mul_le_mul_of_nonneg_left hprod hMJ0
      _ = (MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2) * 1 := by ring
      _ ≤ (MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2) * (w : ℝ) ^ smoothWidthExp p q :=
          mul_le_mul_of_nonneg_left hw1 (by positivity)
  have hlin : LJ * |fderiv ℝ (fderiv ℝ (evalNet σ x)) Θ Δ₂ Δ₁| ≤
      LJ * evalHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by
    calc LJ * |fderiv ℝ (fderiv ℝ (evalNet σ x)) Θ Δ₂ Δ₁|
        ≤ LJ * (evalHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q) :=
          mul_le_mul_of_nonneg_left hd2_eval hLJ0
      _ = LJ * evalHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q := by ring
  rw [netLossHessianCoeff_apply]
  calc |fderiv ℝ (fderiv ℝ (netLoss σ loss x)) Θ Δ₂ Δ₁|
      ≤ MJ * |fderiv ℝ (evalNet σ x) Θ Δ₁| * |fderiv ℝ (evalNet σ x) Θ Δ₂| +
          LJ * |fderiv ℝ (fderiv ℝ (evalNet σ x)) Θ Δ₂ Δ₁| := hchain
    _ ≤ MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2 * (w : ℝ) ^ smoothWidthExp p q +
          LJ * evalHessianCoeff B_x C Lσ Mσ A₀ h * (w : ℝ) ^ smoothWidthExp p q :=
        add_le_add hquad hlin
    _ = (MJ * (evalDerivBound B_x C Lσ A₀ h) ^ 2 + LJ * evalHessianCoeff B_x C Lσ Mσ A₀ h) *
          (w : ℝ) ^ smoothWidthExp p q := by ring

end SecondOrderRecursionBounds

/-! ### Main `L`-smoothness theorems and geometry specializations -/

section NetworkSmoothnessTheorems

/-- Dimension-free base smoothness constant `L_net(C, h, Lσ, Mσ, LJ, MJ)` for centered activations
(`σ 0 = 0`) and `ℓ_1`-bounded inputs (`‖x‖₁ ≤ C`), depending only on `C`, `h`, and the derivative
constants. -/
def smoothConstDimFree (C : ℝ) (h : ℕ) (Lσ Mσ LJ MJ : ℝ) : ℝ :=
  netLossHessianCoeff C C Lσ Mσ LJ MJ 0 h

/-- Hidden-width-free base smoothness constant `L_net(C, h, d, Lσ, Mσ, LJ, MJ, A₀)` for arbitrary
`σ 0` (`|σ 0| ≤ A₀`) and `ℓ_2`-bounded inputs (`‖x‖₂ ≤ C`), completely independent of hidden width
`w` and geometry exponents `p, q`. -/
noncomputable def smoothConstHiddenFree (C : ℝ) (h d : ℕ) (Lσ Mσ LJ MJ A₀ : ℝ) : ℝ :=
  netLossHessianCoeff (Real.sqrt d * C) C Lσ Mσ LJ MJ A₀ h

theorem smoothConstDimFree_def :
    smoothConstDimFree = fun C h Lσ Mσ LJ MJ ↦
      netLossHessianCoeff C C Lσ Mσ LJ MJ 0 h := by rfl

@[simp]
theorem smoothConstDimFree_apply (C : ℝ) (h : ℕ) (Lσ Mσ LJ MJ : ℝ) :
    smoothConstDimFree C h Lσ Mσ LJ MJ = netLossHessianCoeff C C Lσ Mσ LJ MJ 0 h := by rfl

theorem smoothConstHiddenFree_def :
    smoothConstHiddenFree = fun C h (d : ℕ) Lσ Mσ LJ MJ A₀ ↦
      netLossHessianCoeff (Real.sqrt d * C) C Lσ Mσ LJ MJ A₀ h := by rfl

@[simp]
theorem smoothConstHiddenFree_apply (C : ℝ) (h d : ℕ) (Lσ Mσ LJ MJ A₀ : ℝ) :
    smoothConstHiddenFree C h d Lσ Mσ LJ MJ A₀ =
      netLossHessianCoeff (Real.sqrt d * C) C Lσ Mσ LJ MJ A₀ h := by rfl

/-- Strict positivity of `smoothConstDimFree` under positive radius and derivative bounds. -/
theorem smoothConstDimFree_pos {C Lσ Mσ LJ MJ : ℝ} (hC : 0 < C) (hLσ : 0 < Lσ) (hMσ : 0 < Mσ)
    (hLJ : 0 < LJ) (hMJ : 0 < MJ) (h : ℕ) :
    0 < smoothConstDimFree C h Lσ Mσ LJ MJ := by
  rw [smoothConstDimFree_apply]
  exact netLossHessianCoeff_pos hC.le hC.le hLσ hMσ hLJ hMJ le_rfl h

/-- Strict positivity of `smoothConstHiddenFree` under positive radius and derivative bounds. -/
theorem smoothConstHiddenFree_pos {C Lσ Mσ LJ MJ A₀ : ℝ} (hC : 0 < C) (hLσ : 0 < Lσ)
    (hMσ : 0 < Mσ) (hLJ : 0 < LJ) (hMJ : 0 < MJ) (hA₀ : 0 ≤ A₀) (h d : ℕ) :
    0 < smoothConstHiddenFree C h d Lσ Mσ LJ MJ A₀ := by
  rw [smoothConstHiddenFree_apply]
  exact netLossHessianCoeff_pos (mul_nonneg (Real.sqrt_nonneg d) hC.le) hC.le
    hLσ hMσ hLJ hMJ hA₀ h

private theorem norm_piLp_one_le_sqrt_mul_two {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 1 x‖ ≤ Real.sqrt d * ‖WithLp.toLp 2 x‖ := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hx0 : (WithLp.toLp 1 x : PiLp 1 (fun _ : Fin 0 ↦ ℝ)) = 0 := Subsingleton.elim _ _
    rw [hx0, norm_zero]
    positivity
  · have : NeZero d := ⟨hd⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    calc ‖WithLp.toLp 1 x‖
        = (d : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal) * ‖toMeanLp 1 x‖ :=
          norm_piLp_eq_rpow_mul_meanLp x
      _ ≤ (d : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal) * ‖toMeanLp 2 x‖ :=
          mul_le_mul_of_nonneg_left (norm_toMeanLp_mono le_rfl (by norm_num) x)
            (Real.rpow_nonneg hd_pos.le _)
      _ = (d : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal) *
            ((d : ℝ) ^ (-(2 : ℝ≥0∞).toReal⁻¹) * ‖WithLp.toLp 2 x‖) := by
          rw [norm_toMeanLp_eq_mul_piLp]
      _ = Real.sqrt d * ‖WithLp.toLp 2 x‖ := by
          rw [← mul_assoc, ← Real.rpow_add hd_pos, Real.sqrt_eq_rpow]
          congr 2
          norm_num

/-- General `L`-smoothness bound on `weightBall p q h d w C` parameterized by an `ℓ_1` input bound
`B_x` and `|σ 0| ≤ A₀`. -/
theorem isLSmoothOn_netLoss_of_lp_one_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ A₀ B_x C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x) :
    Optimization.IsLSmoothOn (weightBall p q h d w C)
      (netLossHessianCoeff B_x C Lσ Mσ LJ MJ A₀ h * (w : ℝ) ^ smoothWidthExp p q)
      (netLoss σ loss x) := by
  rcases hasBoundedActivationDeriv_iff.mp hσ with ⟨hσ_cd, _, _, hLσ, hMσ⟩
  rcases hasBoundedLossDeriv_iff.mp hloss with ⟨hloss_cd, _, _, hLJ, hMJ⟩
  have hf' : Differentiable ℝ
      (fderiv ℝ (netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp
      (contDiff_netLoss hσ_cd hloss_cd x)).2.2.differentiable one_ne_zero
  exact isLSmoothOn_weightBall_of_directional_hessian_bound (fun z _ ↦ hf' z)
    fun Θ hΘ Δ₁ Δ₂ hΔ₁ hΔ₂ ↦
      abs_fderiv2_netLoss_le hpq hσ_cd hloss_cd hLσ hMσ hLJ hMJ hA hC hx hΘ hΔ₁ hΔ₂

/-- Fully dimension-free `L`-smoothness bound (`\label{theorem:Lsmooth}` under centered activation
`σ 0 = 0` and `‖x‖₁ ≤ C`): `netLoss` is `(smoothConstDimFree C h Lσ Mσ LJ MJ *
w ^ smoothWidthExp p q)`-smooth on `Ω_C`, where `smoothConstDimFree` is independent of both `w`
and `d`. -/
theorem isLSmoothOn_netLoss_dimFree {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall p q h d w C)
      (smoothConstDimFree C h Lσ Mσ LJ MJ * (w : ℝ) ^ smoothWidthExp p q)
      (netLoss σ loss x) := by
  rw [smoothConstDimFree_apply]
  have hA : |σ 0| ≤ 0 := by simp [hσ0]
  exact isLSmoothOn_netLoss_of_lp_one_le hpq hσ hloss hA (zero_le_one.trans hC.le) hx

/-- Hidden-width-free `L`-smoothness bound (`\label{theorem:Lsmooth}` under the stated `ℓ_2` input
hypothesis `‖x‖₂ ≤ C` and arbitrary `σ 0`): `netLoss` is
`(smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| * w ^ smoothWidthExp p q)`-smooth on `Ω_C`, with
base constant completely independent of hidden width `w` and exponents `p, q`. -/
theorem isLSmoothOn_netLoss_hiddenWidthFree {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall p q h d w C)
      (smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| * (w : ℝ) ^ smoothWidthExp p q)
      (netLoss σ loss x) := by
  rw [smoothConstHiddenFree_apply]
  have hx1 : ‖WithLp.toLp 1 x‖ ≤ Real.sqrt d * C :=
    (norm_piLp_one_le_sqrt_mul_two x).trans
      (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg d))
  exact isLSmoothOn_netLoss_of_lp_one_le hpq hσ hloss le_rfl (zero_le_one.trans hC.le) hx1

/-- Width-independent `L`-smoothness corollary when `2 * p ≤ q`
(dimension-free form): the smoothness constant `smoothConstDimFree C h Lσ Mσ LJ MJ` is completely
independent of `w` and `d`. -/
theorem isLSmoothOn_netLoss_widthIndependent_of_two_mul_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h2pq : 2 * p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall p q h d w C)
      (smoothConstDimFree C h Lσ Mσ LJ MJ) (netLoss σ loss x) := by
  have hp : 1 ≤ p := Fact.out
  have hpq : p ≤ q := (le_mul_of_one_le_left (zero_le : 0 ≤ p) (by norm_num)).trans h2pq
  have hs := isLSmoothOn_netLoss_dimFree (h := h) (w := w) hpq hσ hloss hσ0 hC hx
  rwa [rpow_smoothWidthExp_eq_one_of_two_mul_le hp h2pq w, mul_one] at hs

/-- Width-independent `L`-smoothness corollary when `2 * p ≤ q`
(hidden-width-free form under `‖x‖₂ ≤ C` and arbitrary `σ 0`). -/
theorem isLSmoothOn_netLoss_hiddenWidthFree_of_two_mul_le {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h2pq : 2 * p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall p q h d w C)
      (smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0|) (netLoss σ loss x) := by
  have hp : 1 ≤ p := Fact.out
  have hpq : p ≤ q := (le_mul_of_one_le_left (zero_le : 0 ≤ p) (by norm_num)).trans h2pq
  have hs := isLSmoothOn_netLoss_hiddenWidthFree (h := h) (w := w) hpq hσ hloss hC hx
  rwa [rpow_smoothWidthExp_eq_one_of_two_mul_le hp h2pq w, mul_one] at hs

/-- Width-independent smoothness under `(1, mean) → (q, mean)` geometry with `2 ≤ q`
(dimension-free form). -/
theorem isLSmoothOn_netLoss_one_q_dimFree {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)]
    {h d w : ℕ} [NeZero w] {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall 1 q h d w C)
      (smoothConstDimFree C h Lσ Mσ LJ MJ) (netLoss σ loss x) :=
  isLSmoothOn_netLoss_widthIndependent_of_two_mul_le (by simpa using hq) hσ hloss hσ0 hC hx

/-- Width-independent smoothness under `(1, mean) → (q, mean)` geometry with `2 ≤ q`
(hidden-width-free form). -/
theorem isLSmoothOn_netLoss_one_q_hiddenWidthFree {q : ℝ≥0∞} (hq : 2 ≤ q) [Fact (1 ≤ q)]
    {h d w : ℕ} [NeZero w] {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall 1 q h d w C)
      (smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0|) (netLoss σ loss x) :=
  isLSmoothOn_netLoss_hiddenWidthFree_of_two_mul_le (by simpa using hq) hσ hloss hC hx

/-- Width-independent smoothness under `(p, mean) → ∞` geometry for any `1 ≤ p`
(dimension-free form). -/
theorem isLSmoothOn_netLoss_top_right_dimFree {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {h d w : ℕ} [NeZero w] {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall p ⊤ h d w C)
      (smoothConstDimFree C h Lσ Mσ LJ MJ) (netLoss σ loss x) :=
  isLSmoothOn_netLoss_widthIndependent_of_two_mul_le le_top hσ hloss hσ0 hC hx

/-- Width-independent smoothness under `(p, mean) → ∞` geometry for any `1 ≤ p`
(hidden-width-free form). -/
theorem isLSmoothOn_netLoss_top_right_hiddenWidthFree {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {h d w : ℕ} [NeZero w] {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall p ⊤ h d w C)
      (smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0|) (netLoss σ loss x) :=
  isLSmoothOn_netLoss_hiddenWidthFree_of_two_mul_le le_top hσ hloss hC hx

/-- Width-independent smoothness under `(1, mean) → ∞` (Adam / SignSGD) geometry
(dimension-free form). -/
theorem isLSmoothOn_netLoss_one_top_dimFree {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall 1 ⊤ h d w C)
      (smoothConstDimFree C h Lσ Mσ LJ MJ) (netLoss σ loss x) :=
  isLSmoothOn_netLoss_top_right_dimFree hσ hloss hσ0 hC hx

/-- Width-independent smoothness under `(1, mean) → ∞` (Adam / SignSGD) geometry
(hidden-width-free form). -/
theorem isLSmoothOn_netLoss_one_top_hiddenWidthFree {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall 1 ⊤ h d w C)
      (smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0|) (netLoss σ loss x) :=
  isLSmoothOn_netLoss_top_right_hiddenWidthFree hσ hloss hC hx

/-- Muon `(2, mean) → (2, mean)` `O(√w)` smoothness bound (`\label{subsection:selectpq}`,
dimension-free form). -/
theorem isLSmoothOn_netLoss_muon_sqrt_width {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall 2 2 h d w C)
      (smoothConstDimFree C h Lσ Mσ LJ MJ * Real.sqrt w) (netLoss σ loss x) := by
  have hs := isLSmoothOn_netLoss_dimFree (p := 2) (q := 2) (h := h) (w := w)
    le_rfl hσ hloss hσ0 hC hx
  rwa [rpow_smoothWidthExp_two_two w] at hs

/-- Muon `(2, mean) → (2, mean)` `O(√w)` smoothness bound (`\label{subsection:selectpq}`,
hidden-width-free form). -/
theorem isLSmoothOn_netLoss_muon_sqrt_width_hiddenWidthFree {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C) :
    Optimization.IsLSmoothOn (weightBall 2 2 h d w C)
      (smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| * Real.sqrt w) (netLoss σ loss x) := by
  have hs := isLSmoothOn_netLoss_hiddenWidthFree (p := 2) (q := 2) (h := h) (w := w)
    le_rfl hσ hloss hC hx
  rwa [rpow_smoothWidthExp_two_two w] at hs

end NetworkSmoothnessTheorems

/-! ### Steepest-descent decrease and optimal step size -/

section SteepestDescentDecrease

/-- Steepest-descent one-step decrease bound on `Ω_C` for `netLoss` under the hypotheses of
`\label{theorem:Lsmooth}` (`‖x‖₂ ≤ C`). -/
theorem netLoss_steepestDescent_decrease {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C η : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C)
    {Θ D : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΘ_step : Θ + η • D ∈ weightBall p q h d w C) (hη : 0 ≤ η)
    (hD_norm : ‖D‖ ≤ 1)
    (hD_dir : fderiv ℝ (netLoss σ loss x) Θ D = -‖fderiv ℝ (netLoss σ loss x) Θ‖) :
    let L := smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| * (w : ℝ) ^ smoothWidthExp p q
    netLoss σ loss x (Θ + η • D) ≤
      netLoss σ loss x Θ - η * ‖fderiv ℝ (netLoss σ loss x) Θ‖ + (L / 2) * η ^ 2 := by
  rcases hasBoundedActivationDeriv_iff.mp hσ with ⟨hσ_cd, hLσ, hMσ, _, _⟩
  rcases hasBoundedLossDeriv_iff.mp hloss with ⟨hloss_cd, hLJ, hMJ, _, _⟩
  have hdiff : Differentiable ℝ (netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x) :=
    (contDiff_netLoss hσ_cd hloss_cd x).differentiable (by norm_num)
  have hL_pos : 0 < smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| *
      (w : ℝ) ^ smoothWidthExp p q :=
    mul_pos (smoothConstHiddenFree_pos (zero_lt_one.trans hC) hLσ hMσ hLJ hMJ (abs_nonneg _) h d)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos w)) _)
  exact Optimization.steepestDescent_step_le_of_isLSmoothOn
    (convex_weightBall p q h d w C) hdiff hL_pos.le
    (isLSmoothOn_netLoss_hiddenWidthFree hpq hσ hloss hC hx)
    hΘ hΘ_step hη hD_norm hD_dir

/-- Optimal steepest-descent step-size decrease bound on `Ω_C` for `netLoss` at learning rate
`η = ‖∇ f(Θ)‖_* / L` under `\label{theorem:Lsmooth}` (`‖x‖₂ ≤ C`). -/
theorem netLoss_optimal_steepestDescent_decrease {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C)
    {Θ D : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΘ_step :
      Θ + (‖fderiv ℝ (netLoss σ loss x) Θ‖ /
        (smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| * (w : ℝ) ^ smoothWidthExp p q)) • D ∈
          weightBall p q h d w C)
    (hD_norm : ‖D‖ ≤ 1)
    (hD_dir : fderiv ℝ (netLoss σ loss x) Θ D = -‖fderiv ℝ (netLoss σ loss x) Θ‖) :
    let L := smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| * (w : ℝ) ^ smoothWidthExp p q
    netLoss σ loss x (Θ + (‖fderiv ℝ (netLoss σ loss x) Θ‖ / L) • D) ≤
      netLoss σ loss x Θ - ‖fderiv ℝ (netLoss σ loss x) Θ‖ ^ 2 / (2 * L) := by
  rcases hasBoundedActivationDeriv_iff.mp hσ with ⟨hσ_cd, hLσ, hMσ, _, _⟩
  rcases hasBoundedLossDeriv_iff.mp hloss with ⟨hloss_cd, hLJ, hMJ, _, _⟩
  have hdiff : Differentiable ℝ (netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x) :=
    (contDiff_netLoss hσ_cd hloss_cd x).differentiable (by norm_num)
  have hL_pos : 0 < smoothConstHiddenFree C h d Lσ Mσ LJ MJ |σ 0| *
      (w : ℝ) ^ smoothWidthExp p q :=
    mul_pos (smoothConstHiddenFree_pos (zero_lt_one.trans hC) hLσ hMσ hLJ hMJ (abs_nonneg _) h d)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos w)) _)
  exact Optimization.optimal_steepestDescent_step_le_of_isLSmoothOn
    (convex_weightBall p q h d w C) hdiff hL_pos
    (isLSmoothOn_netLoss_hiddenWidthFree hpq hσ hloss hC hx)
    hΘ hΘ_step hD_norm hD_dir

/-- Width- and dimension-independent optimal steepest-descent decrease bound when `2 * p ≤ q`,
`σ 0 = 0`, and `‖x‖₁ ≤ C`: both the optimal step size `‖∇ f(Θ)‖_* / L` and the per-step decrease
are governed by `L = smoothConstDimFree C h Lσ Mσ LJ MJ`, independent of `w` and `d`. -/
theorem netLoss_optimal_steepestDescent_decrease_widthIndependent {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h2pq : 2 * p ≤ q) {h d w : ℕ} [NeZero w]
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C)
    {Θ D : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C)
    (hΘ_step :
      Θ + (‖fderiv ℝ (netLoss σ loss x) Θ‖ / smoothConstDimFree C h Lσ Mσ LJ MJ) • D ∈
        weightBall p q h d w C)
    (hD_norm : ‖D‖ ≤ 1)
    (hD_dir : fderiv ℝ (netLoss σ loss x) Θ D = -‖fderiv ℝ (netLoss σ loss x) Θ‖) :
    let L := smoothConstDimFree C h Lσ Mσ LJ MJ
    netLoss σ loss x (Θ + (‖fderiv ℝ (netLoss σ loss x) Θ‖ / L) • D) ≤
      netLoss σ loss x Θ - ‖fderiv ℝ (netLoss σ loss x) Θ‖ ^ 2 / (2 * L) := by
  rcases hasBoundedActivationDeriv_iff.mp hσ with ⟨hσ_cd, hLσ, hMσ, _, _⟩
  rcases hasBoundedLossDeriv_iff.mp hloss with ⟨hloss_cd, hLJ, hMJ, _, _⟩
  have hdiff : Differentiable ℝ (netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x) :=
    (contDiff_netLoss hσ_cd hloss_cd x).differentiable (by norm_num)
  have hL_pos : 0 < smoothConstDimFree C h Lσ Mσ LJ MJ :=
    smoothConstDimFree_pos (zero_lt_one.trans hC) hLσ hMσ hLJ hMJ h
  exact Optimization.optimal_steepestDescent_step_le_of_isLSmoothOn
    (convex_weightBall p q h d w C) hdiff hL_pos
    (isLSmoothOn_netLoss_widthIndependent_of_two_mul_le h2pq hσ hloss hσ0 hC hx)
    hΘ hΘ_step hD_norm hD_dir

end SteepestDescentDecrease

/-! ### Non-degenerate joint satisfiability example -/

section JointSatisfiability

private theorem hasBoundedActivationDeriv_sin : HasBoundedActivationDeriv Real.sin 1 1 := by
  rw [hasBoundedActivationDeriv_iff]
  refine ⟨Real.contDiff_sin, zero_lt_one, zero_lt_one, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [Real.deriv_sin]
    exact Real.abs_cos_le_one z
  · rw [Real.deriv_sin, (Real.hasDerivAt_cos z).deriv, abs_neg]
    exact Real.abs_sin_le_one z

private theorem hasBoundedLossDeriv_one_sub_cos :
    HasBoundedLossDeriv (fun y : ℝ ↦ 1 - Real.cos y) 1 1 := by
  rw [hasBoundedLossDeriv_iff]
  have hd1 : deriv (fun y : ℝ ↦ 1 - Real.cos y) = Real.sin := by
    ext z
    have h := (hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_cos z)
    exact h.deriv.trans (by simp)
  refine ⟨contDiff_const.sub Real.contDiff_cos, zero_lt_one, zero_lt_one,
    fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hd1]
    exact Real.abs_sin_le_one z
  · rw [hd1, Real.deriv_sin]
    exact Real.abs_cos_le_one z

/-- Explicit non-degenerate 3-layer (`h = 1, K = 3`), width-2 (`w = 2`), 2D-input (`d = 2`)
example under `(1, mean) → (2, mean)` geometry (`p = 1, q = 2, 2 * p ≤ q`) with `σ = Real.sin`,
`loss y = 1 - Real.cos y`, radius `C = 2`, nonzero input `x ≠ 0`, and distinct parameter points
`Θ₁ ≠ Θ₂ ∈ weightBall 1 2 1 2 2 2` jointly satisfying all hypotheses of
`isLSmoothOn_netLoss_dimFree`, `isLSmoothOn_netLoss_hiddenWidthFree`, and
`isLSmoothOn_netLoss_widthIndependent_of_two_mul_le`. -/
theorem joint_satisfiability_isLSmoothOn_netLoss :
    ∃ (x : Fin 2 → ℝ) (Θ₁ Θ₂ : NetWeights 1 2 1 2 2),
      x ≠ 0 ∧
      ‖WithLp.toLp 1 x‖ ≤ 2 ∧
      ‖WithLp.toLp 2 x‖ ≤ 2 ∧
      Θ₁ ∈ weightBall 1 2 1 2 2 2 ∧
      Θ₂ ∈ weightBall 1 2 1 2 2 2 ∧
      Θ₁ ≠ Θ₂ ∧
      Optimization.IsLSmoothOn (weightBall 1 2 1 2 2 2)
        (smoothConstDimFree 2 1 1 1 1 1)
        (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) ∧
      Optimization.IsLSmoothOn (weightBall 1 2 1 2 2 2)
        (smoothConstHiddenFree 2 1 2 1 1 1 1 |Real.sin 0|)
        (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) ∧
      ‖fderiv ℝ (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) Θ₁ -
          fderiv ℝ (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) Θ₂‖ ≤
        smoothConstDimFree 2 1 1 1 1 1 * ‖Θ₁ - Θ₂‖ := by
  let x : Fin 2 → ℝ := Pi.single 0 1
  let Θ₁ : NetWeights 1 2 1 2 2 := 0
  let WLast : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let Θ₂ : NetWeights 1 2 1 2 2 :=
    NetWeights.mkRaw 1 (fun _ ↦ 1) WLast (fun _ ↦ 1) (fun _ _ ↦ 1) 1
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 : x 0 = 0 := congrFun h 0
    simp [x] at h0
  have hx1 : ‖WithLp.toLp 1 x‖ ≤ 2 := by
    rw [PiLp.norm_eq_sum (by norm_num)]
    simp [x, Fin.sum_univ_two]
  have hx2 : ‖WithLp.toLp 2 x‖ ≤ 2 := by
    rw [PiLp.norm_eq_sum (by norm_num)]
    simp [x, Fin.sum_univ_two]
  have hΘ₁_mem : Θ₁ ∈ weightBall 1 2 1 2 2 2 := by
    rw [mem_weightBall_iff]
    simp [Θ₁]
  have hΘ₂_mem : Θ₂ ∈ weightBall 1 2 1 2 2 2 := by
    rw [mem_weightBall_iff, norm_netWeights_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [NetWeights.w₁_mkRaw]
      refine lpToMeanOpNorm_le_of_forall 1 2 1 (by norm_num) fun v ↦ ?_
      rw [Matrix.one_mulVec]
      calc ‖toMeanLp 2 v‖
          ≤ ‖WithLp.toLp ⊤ v‖ := norm_toMeanLp_le_top (by norm_num) v
        _ ≤ 1 * ‖WithLp.toLp 1 v‖ := by
            rw [one_mul, PiLp.norm_eq_ciSup, PiLp.norm_eq_sum (by norm_num)]
            refine ciSup_le fun i ↦ ?_
            fin_cases i <;> simp [Fin.sum_univ_two]
        _ ≤ 2 * ‖WithLp.toLp 1 v‖ :=
            mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
    · intro i
      rw [NetWeights.wMid_mkRaw]
      refine meanOpNorm_le_of_forall 1 2 1 (by norm_num) fun v ↦ ?_
      rw [Matrix.one_mulVec]
      have hcmp := norm_toMeanLp_le_rpow_mul (p := 2) (q := 1) (by norm_num) le_rfl v
      have hexp : max (0 : ℝ) (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 / 2 := by
        norm_num
      have hrpow : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [hexp] at hcmp
      exact hcmp.trans (mul_le_mul_of_nonneg_right hrpow (norm_nonneg _))
    · rw [NetWeights.wLast_mkRaw]
      refine meanOpNorm_le_of_forall 1 ⊤ WLast (by norm_num) fun v ↦ ?_
      rw [norm_toMeanLp_top, norm_toMeanLp_one, PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      fin_cases i
      have hmul : (WLast *ᵥ v) 0 = (1 / 2 : ℝ) * v 0 + (1 / 2 : ℝ) * v 1 := by
        simp [WLast, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have habs : |(WLast *ᵥ v) 0| ≤ (1 / 2 : ℝ) * (|v 0| + |v 1|) := by
        rw [hmul]
        linarith [abs_add_le ((1 / 2 : ℝ) * v 0) ((1 / 2 : ℝ) * v 1),
          abs_mul (1 / 2 : ℝ) (v 0), abs_mul (1 / 2 : ℝ) (v 1),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc ‖(WithLp.toLp ⊤ (WLast *ᵥ v)).ofLp 0‖
          = |(WLast *ᵥ v) 0| := by rfl
        _ ≤ (1 / 2 : ℝ) * (|v 0| + |v 1|) := habs
        _ ≤ 2 * ((2 : ℝ)⁻¹ * ∑ j : Fin 2, |v j|) := by
            rw [Fin.sum_univ_two]
            linarith [abs_nonneg (v 0), abs_nonneg (v 1)]
    · rw [NetWeights.b₁_mkRaw, PiLp.norm_eq_ciSup]
      exact ciSup_le fun _ ↦ by norm_num
    · intro i
      rw [NetWeights.bMid_mkRaw, PiLp.norm_eq_ciSup]
      exact ciSup_le fun _ ↦ by norm_num
    · rw [NetWeights.bLast_mkRaw]
      norm_num
  have hne : Θ₁ ≠ Θ₂ := fun h ↦ by
    have hb : Θ₁.bLast = Θ₂.bLast := congrArg NetWeights.bLast h
    simp [Θ₁, Θ₂] at hb
  have hsmooth_dim :
      Optimization.IsLSmoothOn (weightBall 1 2 1 2 2 2)
        (smoothConstDimFree 2 1 1 1 1 1)
        (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) :=
    isLSmoothOn_netLoss_widthIndependent_of_two_mul_le (by norm_num)
      hasBoundedActivationDeriv_sin hasBoundedLossDeriv_one_sub_cos
      Real.sin_zero (by norm_num) hx1
  have hsmooth_hid :
      Optimization.IsLSmoothOn (weightBall 1 2 1 2 2 2)
        (smoothConstHiddenFree 2 1 2 1 1 1 1 |Real.sin 0|)
        (netLoss Real.sin (fun y ↦ 1 - Real.cos y) x) :=
    isLSmoothOn_netLoss_hiddenWidthFree_of_two_mul_le (by norm_num)
      hasBoundedActivationDeriv_sin hasBoundedLossDeriv_one_sub_cos
      (by norm_num) hx2
  have hgrad_lip := (Optimization.isLSmoothOn_iff.mp hsmooth_dim) Θ₁ hΘ₁_mem Θ₂ hΘ₂_mem
  exact ⟨x, Θ₁, Θ₂, hx_ne, hx1, hx2, hΘ₁_mem, hΘ₂_mem, hne, hsmooth_dim, hsmooth_hid, hgrad_lip⟩

end JointSatisfiability

end Papers.arxiv_2603_09952
