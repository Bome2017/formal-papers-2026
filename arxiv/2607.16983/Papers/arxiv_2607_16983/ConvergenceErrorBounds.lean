module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v1),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_16983.SystemModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases

/-!
# Regularity, OTA De-Normalization, and Aggregation Error Bounds

Formalization of gradient heterogeneity, coordinate-free `L`-smoothness (via
`TauCeti.HasLipschitzGrad`), over-the-air (OTA) gradient de-normalization, and the expected
squared aggregation error bound relative to instantaneous MSE from Xiaoyan Ma, Shahryar Zehtabi,
Yinan Zou, Taejoon Kim, and Christopher G. Brinton, "Transmit Coefficients and Receive Combining
Vector Design for OTA-FL with Imperfect CSI", `arXiv:2607.16983v1`.

## Main declarations

* `HasBoundedGradHeterogeneity`, `hasBoundedGradHeterogeneity_def`,
  `hasBoundedGradHeterogeneity_iff`, `hasBoundedGradHeterogeneity_zero_of_eq`: uniform squared
  gradient divergence predicate across devices.
* `IsLSmooth`, `isLSmooth_def`, `isLSmooth_iff`, `isLSmooth_of_differentiable`,
  `IsLSmooth.nonneg`, `IsLSmooth.differentiable`, `IsLSmooth.lipschitz`,
  `IsLSmooth.continuous_gradient`, `IsLSmooth.descent_ineq`: coordinate-free `L`-smoothness
  predicate wrapping `TauCeti.HasLipschitzGrad` together with differentiability and descent bounds.
* `differentiable_globalLoss`, `gradient_globalLoss`, `isLSmooth_globalLoss`: regularity and
  gradient representation of the global objective `globalLoss F`.
* `denormAggGrad`, `aggGradError`, `lemma3_aggGradError_sq_le`,
  `lemma3_expected_aggGradError_le`, `lemma3_expected_aggGradError_le_instMSEFormula`:
  de-normalized aggregate gradient, aggregation error vector, pointwise and expected squared
  aggregation error bounds, and specialization to `instMSEFormula`.
* `integrable_avgAggGrad`, `integrable_gradient_comp`, `integrable_combinedSignal_receivedSignal`,
  `integrable_denormAggGrad_and_aggGradError`: Bochner integrability API for downstream drift and
  convergence proofs.
* `exists_lemma3_literal_counterexample`: finite probability-space counterexample refuting the
  literal Appendix A Lemma 3 definition `e(t) = sHat(t) - s(t)` under all standing assumptions
  while confirming the repaired inequality on `aggGradError`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16983v1`):
* Section III-A (Definition 1 and Assumptions 1–4): `HasBoundedGradHeterogeneity`, `IsLSmooth`,
  `isLSmooth_globalLoss`.
* Appendix A (Lemma 3): `denormAggGrad`, `aggGradError`, `lemma3_aggGradError_sq_le`,
  `lemma3_expected_aggGradError_le`, `lemma3_expected_aggGradError_le_instMSEFormula`, and
  `exists_lemma3_literal_counterexample`.

## Formalization Notes

* Appendix A, Lemma 3 (`main.tex:1150–1156`, `arXiv:2607.16983v1`):
  The compiled text writes `e^T(t) = sHat^T(t) - s^T(t)` while stating
  `E[‖e(t)‖^2] ≤ (Gamma / K^2) * MSE(t)`. Because Eq. (11) (`main.tex:291–295`) defines
  `MSE(t) = E[‖sHat^T(t) - s^T(t)‖^2]`, the literal statement yields
  `MSE(t) ≤ (Gamma / K^2) * MSE(t)`, which fails under all standing assumptions whenever `K ≥ 2`,
  `0 ≤ Gamma < K^2`, and `MSE(t) > 0` (witnessed by `exists_lemma3_literal_counterexample`). The
  proof of Theorem 1 (`main.tex:1165`) instead treats `e(t)` as the de-normalized gradient
  aggregation error, formalized here as `aggGradError` and proved in
  `lemma3_expected_aggGradError_le_instMSEFormula`. See `README.md#formalization-notes`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators ComplexConjugate InnerProductSpace MeasureTheory ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_16983

/-! ### 1. Regularity Conditions and Global Loss Smoothness -/

section Regularity

/-- Uniform upper bound `sigmaD2` on squared Euclidean deviation between each local gradient
`gradient (F k) w` and the global gradient `gradient (globalLoss F) w`. -/
def HasBoundedGradHeterogeneity {K N : ℕ}
    (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (sigmaD2 : ℝ) : Prop :=
  ∀ (k : Fin K) (w : EuclideanSpace ℝ (Fin N)),
    ‖gradient (F k) w - gradient (globalLoss F) w‖ ^ 2 ≤ sigmaD2

/-- Definitional unfolding of `HasBoundedGradHeterogeneity`. -/
theorem hasBoundedGradHeterogeneity_def {K N : ℕ}
    (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (sigmaD2 : ℝ) :
    HasBoundedGradHeterogeneity F sigmaD2 =
      (∀ (k : Fin K) (w : EuclideanSpace ℝ (Fin N)),
        ‖gradient (F k) w - gradient (globalLoss F) w‖ ^ 2 ≤ sigmaD2) := by
  rfl

/-- Characterization of `HasBoundedGradHeterogeneity`. -/
@[simp, grind =]
theorem hasBoundedGradHeterogeneity_iff {K N : ℕ}
    (F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (sigmaD2 : ℝ) :
    HasBoundedGradHeterogeneity F sigmaD2 ↔
      ∀ (k : Fin K) (w : EuclideanSpace ℝ (Fin N)),
        ‖gradient (F k) w - gradient (globalLoss F) w‖ ^ 2 ≤ sigmaD2 :=
  Iff.rfl

/-- When `0 < K` and all local objectives coincide, gradient heterogeneity vanishes (`0`). -/
theorem hasBoundedGradHeterogeneity_zero_of_eq {K N : ℕ} (hK : 0 < K)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} (hEq : ∀ k j : Fin K, F k = F j) :
    HasBoundedGradHeterogeneity F 0 := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  intro k w
  have hGlob : globalLoss F = F k := by
    ext x
    rw [globalLoss_def]
    simp_rw [fun j ↦ congr_fun (hEq j k) x]
    simp [hK_ne]
  rw [hGlob, sub_self, norm_zero, sq, mul_zero]

/-- Coordinate-free `L`-smoothness (`0 ≤ L`, Fréchet differentiability with Euclidean gradient
`gradient f`, and global `L`-Lipschitz continuity of `gradient f`), defined via
`TauCeti.HasLipschitzGrad`. -/
def IsLSmooth {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L f (gradient f)

/-- Definitional unfolding of `IsLSmooth`. -/
theorem isLSmooth_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) :
    IsLSmooth f L = TauCeti.HasLipschitzGrad L f (gradient f) := by
  rfl

/-- Characterization of `IsLSmooth` in terms of nonnegativity of `L`, differentiability of `f`,
and Lipschitz continuity of `gradient f`. -/
@[simp, grind =]
theorem isLSmooth_iff {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) :
    IsLSmooth f L ↔
      0 ≤ L ∧ Differentiable ℝ f ∧
        ∀ w w' : EuclideanSpace ℝ (Fin N), ‖gradient f w - gradient f w'‖ ≤ L * ‖w - w'‖ := by
  rw [isLSmooth_def, TauCeti.hasLipschitzGrad_iff]
  constructor
  · rintro ⟨hL, hfd, hlip⟩
    exact ⟨hL, fun w ↦ (hfd w).differentiableAt, hlip⟩
  · rintro ⟨hL, hdiff, hlip⟩
    exact ⟨hL, fun w ↦ (hdiff w).hasGradientAt, hlip⟩

/-- Constructor for `IsLSmooth` from `0 ≤ L`, global differentiability, and Lipschitz continuity
of the Euclidean gradient. -/
theorem isLSmooth_of_differentiable {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hdiff : Differentiable ℝ f)
    (hlip : ∀ w w' : EuclideanSpace ℝ (Fin N),
      ‖gradient f w - gradient f w'‖ ≤ L * ‖w - w'‖) :
    IsLSmooth f L :=
  (isLSmooth_iff f L).mpr ⟨hL, hdiff, hlip⟩

/-- Nonnegativity of the smoothness constant `L` for an `IsLSmooth` function. -/
theorem IsLSmooth.nonneg {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) : 0 ≤ L :=
  ((isLSmooth_iff f L).mp hf).1

/-- Global differentiability of an `IsLSmooth` function. -/
theorem IsLSmooth.differentiable {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) : Differentiable ℝ f :=
  ((isLSmooth_iff f L).mp hf).2.1

/-- Global `L`-Lipschitz bound on the gradient of an `IsLSmooth` function. -/
theorem IsLSmooth.lipschitz {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) (w w' : EuclideanSpace ℝ (Fin N)) :
    ‖gradient f w - gradient f w'‖ ≤ L * ‖w - w'‖ :=
  ((isLSmooth_iff f L).mp hf).2.2 w w'

/-- Continuity of the gradient of an `IsLSmooth` function. -/
theorem IsLSmooth.continuous_gradient {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) : Continuous (gradient f) :=
  hf.continuous_grad

/-- Quadratic upper bound (descent inequality) for an `L`-smooth function on
`EuclideanSpace ℝ (Fin N)`. -/
theorem IsLSmooth.descent_ineq {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) (w w' : EuclideanSpace ℝ (Fin N)) :
    f w' ≤ f w + ⟪gradient f w, w' - w⟫_ℝ + (L / 2) * ‖w' - w‖ ^ 2 :=
  hf.apply_le_add_inner_add_div_norm_sq w w'

/-- Differentiability of `globalLoss F` when every local objective `F k` is differentiable. -/
theorem differentiable_globalLoss {K N : ℕ} {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hDiff : ∀ k : Fin K, Differentiable ℝ (F k)) : Differentiable ℝ (globalLoss F) := fun w ↦
  (DifferentiableAt.fun_sum fun k _ ↦ hDiff k w).const_mul (K : ℝ)⁻¹

/-- Euclidean gradient of `globalLoss F` as the unweighted average of local gradients. -/
theorem gradient_globalLoss {K N : ℕ} {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hDiff : ∀ k : Fin K, Differentiable ℝ (F k)) (w : EuclideanSpace ℝ (Fin N)) :
    gradient (globalLoss F) w = (K : ℝ)⁻¹ • ∑ k : Fin K, gradient (F k) w := by
  apply ext_inner_right ℝ
  intro y
  have hFD : HasFDerivAt (globalLoss F) ((K : ℝ)⁻¹ • ∑ k : Fin K, fderiv ℝ (F k) w) w := by
    rw [show globalLoss F = fun x ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, F k x from
      funext (globalLoss_def F)]
    exact (HasFDerivAt.fun_sum fun k _ ↦ (hDiff k w).hasFDerivAt).const_mul (K : ℝ)⁻¹
  rw [inner_gradient_left, hFD.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    real_inner_smul_left, sum_inner, inner_gradient_left]

/-- Smoothness of `globalLoss F` with constant `L` when `0 < K` and every local objective `F k`
is `L`-smooth. -/
theorem isLSmooth_globalLoss {K N : ℕ} (hK : 0 < K)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ}
    (hSmooth : ∀ k : Fin K, IsLSmooth (F k) L) : IsLSmooth (globalLoss F) L := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hL : 0 ≤ L := (hSmooth ⟨0, hK⟩).nonneg
  have hDiff : ∀ k : Fin K, Differentiable ℝ (F k) := fun k ↦ (hSmooth k).differentiable
  refine isLSmooth_of_differentiable hL (differentiable_globalLoss hDiff) fun w w' ↦ ?_
  rw [gradient_globalLoss hDiff w, gradient_globalLoss hDiff w', ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ ↦ (hSmooth k).lipschitz w w')) (by positivity)).trans
    (by simp [hK_ne])

end Regularity

/-! ### 2. OTA De-Normalization and Aggregation Error Bound -/

section DenormalizationAndErrorBound

private lemma piLp_sum_apply_real {N : ℕ} {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    (∑ a ∈ s, f a) n = ∑ a ∈ s, f a n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Parameter-server de-normalized real gradient vector recovered from the receive-combined
complex slot vector `sHat : Fin N → ℂ` and empirical statistics of `thetaLocal`. -/
noncomputable def denormAggGrad {K N : ℕ}
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n : Fin N ↦
    (Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) * (sHat n).re +
      globalCoordMean thetaLocal)

/-- Definitional unfolding of `denormAggGrad`. -/
theorem denormAggGrad_def {K N : ℕ}
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) :
    denormAggGrad thetaLocal sHat =
      WithLp.toLp 2 (fun n : Fin N ↦
        (Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) * (sHat n).re +
          globalCoordMean thetaLocal) := by
  rfl

/-- Coordinate evaluation of `denormAggGrad`. -/
@[simp, grind =]
theorem denormAggGrad_apply {K N : ℕ}
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) (n : Fin N) :
    denormAggGrad thetaLocal sHat n =
      (Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) * (sHat n).re +
        globalCoordMean thetaLocal := by
  rfl

/-- Real model-aggregation error vector `denormAggGrad thetaLocal sHat - avgAggGrad thetaLocal`
between the OTA-recovered gradient and the exact average of accumulated local gradients. -/
noncomputable def aggGradError {K N : ℕ}
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) :
    EuclideanSpace ℝ (Fin N) :=
  denormAggGrad thetaLocal sHat - avgAggGrad thetaLocal

/-- Definitional unfolding of `aggGradError`. -/
theorem aggGradError_def {K N : ℕ}
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) :
    aggGradError thetaLocal sHat = denormAggGrad thetaLocal sHat - avgAggGrad thetaLocal := by
  rfl

/-- Coordinate evaluation of `aggGradError`. -/
@[simp, grind =]
theorem aggGradError_apply {K N : ℕ}
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) (n : Fin N) :
    aggGradError thetaLocal sHat n =
      denormAggGrad thetaLocal sHat n - avgAggGrad thetaLocal n := by
  rfl

/-- Pointwise upper bound on the squared norm of `aggGradError` in terms of the coordinate
variance cap `Gamma` and squared complex slot error. -/
theorem lemma3_aggGradError_sq_le {K N : ℕ} (hK : 0 < K)
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) {Gamma : ℝ}
    (hGamma : ∀ k : Fin K, coordVar (thetaLocal k) ≤ Gamma) :
    ‖aggGradError thetaLocal sHat‖ ^ 2 ≤
      (Gamma / (K : ℝ) ^ 2) * ∑ n : Fin N,
        ‖sHat n - ∑ k : Fin K, (normalizedSignal thetaLocal k n : ℂ)‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp [EuclideanSpace.norm_sq_eq]
  · have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hV0 := globalCoordVar_nonneg thetaLocal
    have hVL := globalCoordVar_le_of_forall_le hK thetaLocal hGamma
    rcases eq_or_lt_of_le hV0 with hZ | hPos
    · have hCV0 : ∀ k : Fin K, coordVar (thetaLocal k) = 0 := fun k ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ coordVar_nonneg (thetaLocal j))).mp
          (by
            have hE := hZ.symm
            rw [globalCoordVar_def, mul_eq_zero, inv_eq_zero] at hE
            exact hE.resolve_left hK_ne) k (Finset.mem_univ k)
      have hConst : ∀ (k : Fin K) (n : Fin N), thetaLocal k n = coordMean (thetaLocal k) :=
        fun k n ↦ by
          have hS : ∑ m : Fin N, (thetaLocal k m - coordMean (thetaLocal k)) ^ 2 = 0 := by
            have hE := hCV0 k
            rw [coordVar_def, mul_eq_zero, inv_eq_zero] at hE
            exact hE.resolve_left hN_ne
          linarith [sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
            fun _ _ ↦ sq_nonneg _).mp hS n (Finset.mem_univ n))]
      have hErr0 : aggGradError thetaLocal sHat = 0 := by
        ext n
        rw [aggGradError_apply, denormAggGrad_apply, avgAggGrad_apply, ← hZ,
          Real.sqrt_zero, zero_div, zero_mul, zero_add, globalCoordMean_def]
        simp_rw [hConst _ n]
        simp
      rw [hErr0, norm_zero, sq, zero_mul]
      exact mul_nonneg (div_nonneg (hZ ▸ hVL) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hSqrtNe : Real.sqrt (globalCoordVar thetaLocal) ≠ 0 := Real.sqrt_ne_zero'.mpr hPos
      have hAvgEq : ∀ n : Fin N, avgAggGrad thetaLocal n =
          (Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) *
            (∑ k : Fin K, normalizedSignal thetaLocal k n) + globalCoordMean thetaLocal :=
        fun n ↦ by
          have hS := congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v n)
            (sum_normalizedSignal_eq hK thetaLocal hPos)
          rw [piLp_sum_apply_real] at hS
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hS
          have hM : (Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) *
              (∑ k : Fin K, normalizedSignal thetaLocal k n) =
              avgAggGrad thetaLocal n - globalCoordMean thetaLocal := by
            rw [hS]
            field_simp
          linarith
      rw [EuclideanSpace.norm_sq_eq]
      have hCoord : ∀ n : Fin N, ‖aggGradError thetaLocal sHat n‖ ^ 2 ≤
          (globalCoordVar thetaLocal / (K : ℝ) ^ 2) *
            ‖sHat n - ∑ k : Fin K, (normalizedSignal thetaLocal k n : ℂ)‖ ^ 2 := fun n ↦ by
        rw [Real.norm_eq_abs, sq_abs, aggGradError_apply, denormAggGrad_apply, hAvgEq n,
          show ((Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) * (sHat n).re +
              globalCoordMean thetaLocal) -
              ((Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) *
                (∑ k : Fin K, normalizedSignal thetaLocal k n) + globalCoordMean thetaLocal) =
              (Real.sqrt (globalCoordVar thetaLocal) / (K : ℝ)) *
                (sHat n - ∑ k : Fin K, (normalizedSignal thetaLocal k n : ℂ)).re by
            simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re]
            ring,
          mul_pow, div_pow, Real.sq_sqrt hV0]
        exact mul_le_mul_of_nonneg_left (by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
          (div_nonneg hV0 (sq_nonneg _))
      have hSumC : ∑ n : Fin N, ‖aggGradError thetaLocal sHat n‖ ^ 2 ≤
          (globalCoordVar thetaLocal / (K : ℝ) ^ 2) * ∑ n : Fin N,
            ‖sHat n - ∑ k : Fin K, (normalizedSignal thetaLocal k n : ℂ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ ↦ hCoord n
      exact hSumC.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hVL (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Expected squared aggregation error bound across probability space `Ω`. -/
theorem lemma3_expected_aggGradError_le {Ω : Type*} [MeasureSpace Ω]
    {K N : ℕ} (hK : 0 < K)
    (thetaLocal : Ω → Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Ω → Fin N → ℂ) {Gamma : ℝ}
    (hGamma : ∀ ω (k : Fin K), coordVar (thetaLocal ω k) ≤ Gamma)
    (hIntErr : Integrable (fun ω ↦ ‖aggGradError (thetaLocal ω) (sHat ω)‖ ^ 2))
    (hIntMSE : Integrable (fun ω ↦ ∑ n : Fin N,
      ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (thetaLocal ω) k n : ℂ)‖ ^ 2)) :
    ∫ ω, ‖aggGradError (thetaLocal ω) (sHat ω)‖ ^ 2 ≤
      (Gamma / (K : ℝ) ^ 2) * ∫ ω, ∑ n : Fin N,
        ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (thetaLocal ω) k n : ℂ)‖ ^ 2 := by
  rw [← integral_const_mul]
  exact integral_mono hIntErr (hIntMSE.const_mul _) fun ω ↦
    lemma3_aggGradError_sq_le hK (thetaLocal ω) (sHat ω) (hGamma ω)

@[fun_prop]
private lemma measurable_euclid_apply {𝕜 : Type*} {M : ℕ} [MeasurableSpace 𝕜] (m : Fin M) :
    Measurable (fun v : EuclideanSpace 𝕜 (Fin M) ↦ v m) :=
  (measurable_pi_apply m).comp (WithLp.measurable_ofLp 2 (Fin M → 𝕜))

private lemma aestronglyMeasurable_finsetSum {Ω α E : Type*} [MeasureSpace Ω]
    [NormedAddCommGroup E] (s : Finset α) (f : α → Ω → E)
    (hf : ∀ a ∈ s, AEStronglyMeasurable (f a)) :
    AEStronglyMeasurable (fun ω ↦ ∑ a ∈ s, f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aestronglyMeasurable_const (b := (0 : E)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma aestronglyMeasurable_globalStats {Ω : Type*} [MeasureSpace Ω] {K N : ℕ}
    {θ : Ω → Fin K → EuclideanSpace ℝ (Fin N)}
    (hθ : ∀ k : Fin K, AEStronglyMeasurable (fun ω ↦ θ ω k)) :
    (∀ k n, AEStronglyMeasurable (fun ω ↦ θ ω k n)) ∧
      AEStronglyMeasurable (fun ω ↦ globalCoordMean (θ ω)) ∧
      AEStronglyMeasurable (fun ω ↦ globalCoordVar (θ ω)) := by
  have hC : ∀ k n, AEStronglyMeasurable (fun ω ↦ θ ω k n) := fun k n ↦
    ((measurable_euclid_apply n).comp_aemeasurable (hθ k).aemeasurable).aestronglyMeasurable
  have hM : ∀ k, AEStronglyMeasurable (fun ω ↦ coordMean (θ ω k)) := fun k ↦
    (aestronglyMeasurable_finsetSum Finset.univ _ fun n _ ↦ hC k n).const_mul _
  have hV : ∀ k, AEStronglyMeasurable (fun ω ↦ coordVar (θ ω k)) := fun k ↦
    (aestronglyMeasurable_finsetSum Finset.univ _ fun n _ ↦
      ((hC k n).sub (hM k)).pow 2).const_mul _
  exact ⟨hC, (aestronglyMeasurable_finsetSum Finset.univ _ fun k _ ↦ hM k).const_mul _,
    (aestronglyMeasurable_finsetSum Finset.univ _ fun k _ ↦ hV k).const_mul _⟩

private lemma integrable_norm_add_sq {Ω E : Type*} [MeasureSpace Ω] [NormedAddCommGroup E]
    {f g : Ω → E} (hf_m : AEStronglyMeasurable f) (hg_m : AEStronglyMeasurable g)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2)) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) := by
  refine ((hf.add hg).const_mul 2).mono' (((hf_m.add hg_m).norm).pow 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) (g ω)) 2
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma integrable_norm_sub_sq {Ω E : Type*} [MeasureSpace Ω] [NormedAddCommGroup E]
    {f g : Ω → E} (hf_m : AEStronglyMeasurable f) (hg_m : AEStronglyMeasurable g)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2)) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) := by
  simpa [sub_eq_add_neg] using integrable_norm_add_sq hf_m hg_m.neg hf (by simpa using hg)

private lemma integrable_norm_finsetSum_sq {Ω α E : Type*} [MeasureSpace Ω]
    [NormedAddCommGroup E] (s : Finset α) {f : α → Ω → E}
    (hf_m : ∀ a ∈ s, AEStronglyMeasurable (f a))
    (hf_sq : ∀ a ∈ s, Integrable (fun ω ↦ ‖f a ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖∑ a ∈ s, f a ω‖ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact integrable_norm_add_sq (hf_m a (Finset.mem_insert_self a s))
      (aestronglyMeasurable_finsetSum s f fun b hb ↦ hf_m b (Finset.mem_insert_of_mem hb))
      (hf_sq a (Finset.mem_insert_self a s))
      (ih (fun b hb ↦ hf_m b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hf_sq b (Finset.mem_insert_of_mem hb)))

/-- First- and second-moment integrability of each OTA receive-combined signal coordinate
`combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n`. -/
theorem integrable_combinedSignal_receivedSignal {Ω : Type*} [MeasureSpace Ω] {K M N : ℕ}
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (b : EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    (hErr : Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (s : Ω → Fin K → EuclideanSpace ℝ (Fin N)) (Z : Ω → Fin M → Fin N → ℂ)
    (hs_int : ∀ k n, Integrable (fun ω ↦ s ω k n))
    (hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m))
    (hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖s ω k n‖ ^ 2))
    (hhErr_sq : ∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2))
    (hZ_sq : ∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2))
    (hIndep1 : ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω)) s) (n : Fin N) :
    Integrable (fun ω ↦
      combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n) ∧
    Integrable (fun ω ↦
      ‖combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω)) n‖ ^ 2) := by
  have hErrInd : hErr ⟂ᵢ[volume] s := hIndep1.comp measurable_fst measurable_id
  have hRecv : ∀ m : Fin M, Integrable (fun ω ↦
      receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω) m n) ∧
    Integrable (fun ω ↦
      ‖receivedSignal (fun k ↦ hHat k - hErr ω k) mu (s ω) (Z ω) m n‖ ^ 2) := fun m ↦ by
    have hTerm : ∀ k : Fin K,
        Integrable (fun ω ↦ (hHat k - hErr ω k) m * mu k * (s ω k n : ℂ)) ∧
        Integrable (fun ω ↦ ‖(hHat k - hErr ω k) m * mu k * (s ω k n : ℂ)‖ ^ 2) := fun k ↦ by
      have hsC := Complex.ofRealCLM.integrable_comp (hs_int k n)
      have hsCSq : Integrable (fun ω ↦ ‖(s ω k n : ℂ)‖ ^ 2) := by
        simpa [Complex.norm_real] using hs_sq k n
      have hP1 := (hErrInd.comp
        (by fun_prop : Measurable fun f : Fin K → EuclideanSpace ℂ (Fin M) ↦ f k m)
        (by fun_prop : Measurable fun x : Fin K → EuclideanSpace ℝ (Fin N) ↦ (x k n : ℂ)))
        |>.integrable_mul (hhErr_int k m) hsC
      have hP2 : Integrable (fun ω ↦ ‖hErr ω k m * (s ω k n : ℂ)‖ ^ 2) := by
        have hM := (hErrInd.comp
          (by fun_prop : Measurable fun f : Fin K → EuclideanSpace ℂ (Fin M) ↦ ‖f k m‖ ^ 2)
          (by fun_prop : Measurable fun x : Fin K → EuclideanSpace ℝ (Fin N) ↦ ‖x k n‖ ^ 2))
          |>.integrable_mul (hhErr_sq k m) (hs_sq k n)
        rwa [show (fun ω ↦ ‖hErr ω k m * (s ω k n : ℂ)‖ ^ 2) =
          ((fun f ↦ ‖f k m‖ ^ 2) ∘ hErr) * ((fun x ↦ ‖x k n‖ ^ 2) ∘ s) from
          funext fun ω ↦ by simp [Pi.mul_apply, mul_pow, Complex.norm_real]]
      have hA := hsC.const_mul (hHat k m * mu k)
      have hB := hP1.const_mul (mu k)
      have hASq : Integrable (fun ω ↦ ‖(hHat k m * mu k) * (s ω k n : ℂ)‖ ^ 2) := by
        convert hsCSq.const_mul (‖hHat k m * mu k‖ ^ 2) using 2 with ω
        simp [mul_pow]
      have hBSq : Integrable (fun ω ↦ ‖mu k * (hErr ω k m * (s ω k n : ℂ))‖ ^ 2) := by
        convert hP2.const_mul (‖mu k‖ ^ 2) using 2 with ω
        simp [mul_pow]
      simp_rw [show ∀ ω, (hHat k - hErr ω k) m * mu k * (s ω k n : ℂ) =
        (hHat k m * mu k) * (s ω k n : ℂ) - mu k * (hErr ω k m * (s ω k n : ℂ)) from
        fun ω ↦ by change (hHat k m - hErr ω k m) * mu k * (s ω k n : ℂ) = _; ring]
      exact ⟨hA.sub hB,
        integrable_norm_sub_sq hA.aestronglyMeasurable hB.aestronglyMeasurable hASq hBSq⟩
    simp_rw [receivedSignal_def]
    have hS1 := integrable_finsetSum Finset.univ fun k _ ↦ (hTerm k).1
    have hS2 := integrable_norm_finsetSum_sq Finset.univ
      (fun k _ ↦ (hTerm k).1.aestronglyMeasurable) (fun k _ ↦ (hTerm k).2)
    exact ⟨hS1.add (hZ_int m n), integrable_norm_add_sq hS1.aestronglyMeasurable
      (hZ_int m n).aestronglyMeasurable hS2 (hZ_sq m n)⟩
  simp_rw [combinedSignal_def]
  refine ⟨integrable_finsetSum _ fun m _ ↦ (hRecv m).1.const_mul _,
    integrable_norm_finsetSum_sq _
      (fun m _ ↦ ((hRecv m).1.const_mul _).aestronglyMeasurable) fun m _ ↦ ?_⟩
  convert (hRecv m).2.const_mul (‖star (b m)‖ ^ 2) using 2 with ω
  simp [mul_pow]

/-- Expected squared aggregation error bound specialized to the analytical OTA instantaneous
MSE formula under the uplink channel and signal statistics of a communication round. -/
theorem lemma3_expected_aggGradError_le_instMSEFormula
    {Ω : Type*} [MeasureSpace Ω] {K M N : ℕ} (hK : 0 < K)
    (thetaLocal : Ω → Fin K → EuclideanSpace ℝ (Fin N))
    (hHat : Fin K → EuclideanSpace ℂ (Fin M)) (b : EuclideanSpace ℂ (Fin M)) (mu : Fin K → ℂ)
    {Gamma sigmaH2 sigma02 : ℝ}
    (hErr : Ω → Fin K → EuclideanSpace ℂ (Fin M)) (Z : Ω → Fin M → Fin N → ℂ)
    (hGamma : ∀ ω (k : Fin K), coordVar (thetaLocal ω k) ≤ Gamma)
    (hThetaMeas : ∀ k : Fin K, AEStronglyMeasurable (fun ω ↦ thetaLocal ω k))
    (hs_int : ∀ k n, Integrable (fun ω ↦ normalizedSignal (thetaLocal ω) k n))
    (hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m))
    (hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n))
    (hs_sq : ∀ k n, Integrable (fun ω ↦ ‖normalizedSignal (thetaLocal ω) k n‖ ^ 2))
    (hhErr_sq : ∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2))
    (hZ_sq : ∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2))
    (hIndep1 : ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω))
      (fun ω ↦ normalizedSignal (thetaLocal ω)))
    (hIndep2 : ProbabilityTheory.IndepFun hErr Z)
    (hs_mean : ∀ k n, ∫ ω, normalizedSignal (thetaLocal ω) k n = 0)
    (hhErr_mean : ∀ k m, ∫ ω, hErr ω k m = 0)
    (hZ_mean : ∀ m n, ∫ ω, Z ω m n = 0)
    (hs_cov : ∀ k j n,
      ∫ ω, normalizedSignal (thetaLocal ω) k n * normalizedSignal (thetaLocal ω) j n =
        if k = j then 1 else 0)
    (hhErr_cov : ∀ k j m m',
      ∫ ω, star (hErr ω k m) * hErr ω j m' = if k = j ∧ m = m' then (sigmaH2 : ℂ) else 0)
    (hZ_cov : ∀ m m' n,
      ∫ ω, star (Z ω m n) * Z ω m' n = if m = m' then (sigma02 : ℂ) else 0) :
    ∫ ω, ‖aggGradError (thetaLocal ω)
        (combinedSignal b (receivedSignal (fun k ↦ hHat k - hErr ω k) mu
          (normalizedSignal (thetaLocal ω)) (Z ω)))‖ ^ 2 ≤
      (Gamma / (K : ℝ) ^ 2) * instMSEFormula N b hHat mu sigmaH2 sigma02 := by
  let sHat : Ω → Fin N → ℂ := fun ω ↦ combinedSignal b
    (receivedSignal (fun k ↦ hHat k - hErr ω k) mu (normalizedSignal (thetaLocal ω)) (Z ω))
  have hsHat := integrable_combinedSignal_receivedSignal hHat b mu hErr
    (fun ω ↦ normalizedSignal (thetaLocal ω)) Z
    hs_int hhErr_int hZ_int hs_sq hhErr_sq hZ_sq hIndep1
  have hIntMSE : Integrable (fun ω ↦ ∑ n : Fin N,
      ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (thetaLocal ω) k n : ℂ)‖ ^ 2) :=
    integrable_finsetSum _ fun n _ ↦ integrable_norm_sub_sq (hsHat n).1.aestronglyMeasurable
      (aestronglyMeasurable_finsetSum Finset.univ
        (fun (k : Fin K) ω ↦ (normalizedSignal (thetaLocal ω) k n : ℂ))
        fun k _ ↦ (Complex.ofRealCLM.integrable_comp (hs_int k n)).aestronglyMeasurable)
      (hsHat n).2 (integrable_norm_finsetSum_sq Finset.univ
        (fun k _ ↦ (Complex.ofRealCLM.integrable_comp (hs_int k n)).aestronglyMeasurable)
        (fun k _ ↦ by simpa only [Complex.norm_real] using hs_sq k n))
  have hSt := aestronglyMeasurable_globalStats hThetaMeas
  have hErrM : AEStronglyMeasurable (fun ω ↦ ‖aggGradError (thetaLocal ω) (sHat ω)‖ ^ 2) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    refine aestronglyMeasurable_finsetSum Finset.univ _ fun n _ ↦ ?_
    have hDen : AEStronglyMeasurable (fun ω ↦ denormAggGrad (thetaLocal ω) (sHat ω) n) := by
      simp_rw [denormAggGrad_apply, div_eq_inv_mul]
      exact (((Real.continuous_sqrt.comp_aestronglyMeasurable hSt.2.2).const_mul _).mul
        (Complex.continuous_re.comp_aestronglyMeasurable (hsHat n).1.aestronglyMeasurable)).add
        hSt.2.1
    have hAvg : AEStronglyMeasurable (fun ω ↦ avgAggGrad (thetaLocal ω) n) := by
      simp_rw [avgAggGrad_apply]
      exact (aestronglyMeasurable_finsetSum Finset.univ _ fun k _ ↦ hSt.1 k n).const_mul _
    exact ((hDen.sub hAvg).norm).pow 2
  have hIntErr : Integrable (fun ω ↦ ‖aggGradError (thetaLocal ω) (sHat ω)‖ ^ 2) :=
    (hIntMSE.const_mul (Gamma / (K : ℝ) ^ 2)).mono' hErrM (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact lemma3_aggGradError_sq_le hK (thetaLocal ω) (sHat ω) (hGamma ω))
  have hB := lemma3_expected_aggGradError_le hK thetaLocal sHat hGamma hIntErr hIntMSE
  rwa [instMSEFormula_eq_exact hHat b mu sigmaH2 sigma02 hErr
    (fun ω ↦ normalizedSignal (thetaLocal ω)) Z hs_int hhErr_int hZ_int hs_sq hhErr_sq hZ_sq
    hIndep1 hIndep2 hs_mean hhErr_mean hZ_mean hs_cov hhErr_cov hZ_cov] at hB

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ a ∈ s, g a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, g a ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
    push_cast
    by_cases hs : s.card = 0
    · rw [Finset.card_eq_zero.mp hs]; simp
    · have : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      nlinarith [sq_nonneg ((s.card : ℝ) * g b - ∑ a ∈ s, g a)]

private lemma sum_normalizedSignal_sq_le {K N : ℕ} (hK : 0 < K)
    (theta : Fin K → EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, ‖∑ k : Fin K, (normalizedSignal theta k n : ℂ)‖ ^ 2 ≤ (K : ℝ) ^ 2 * (N : ℝ) := by
  by_cases hN : N = 0
  · subst hN; simp
  · rcases eq_or_lt_of_le (globalCoordVar_nonneg theta) with hZero | hPos
    · have hZ : ∀ k n, normalizedSignal theta k n = 0 := fun k n ↦ by
        rw [normalizedSignal_apply, ← hZero, Real.sqrt_zero, div_zero]
      simp_rw [hZ]
      simp only [Complex.ofReal_zero, sum_const_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hSum : ∀ n : Fin N, ∑ k : Fin K, normalizedSignal theta k n =
          ((K : ℝ) / Real.sqrt (globalCoordVar theta)) *
            (avgAggGrad theta n - globalCoordMean theta) := fun n ↦ by
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v n)
          (sum_normalizedSignal_eq hK theta hPos)
        rw [piLp_sum_apply_real] at h
        simpa [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] using h
      have hRW : ∀ n : Fin N, ‖∑ k : Fin K, (normalizedSignal theta k n : ℂ)‖ ^ 2 =
          ((K : ℝ) ^ 2 / globalCoordVar theta) *
            (avgAggGrad theta n - globalCoordMean theta) ^ 2 := fun n ↦ by
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, hSum n,
          mul_pow, div_pow, Real.sq_sqrt hPos.le]
      simp_rw [hRW, ← Finset.mul_sum]
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hCS : ∀ n : Fin N, (avgAggGrad theta n - globalCoordMean theta) ^ 2 ≤
          (K : ℝ)⁻¹ * ∑ k : Fin K, (theta k n - coordMean (theta k)) ^ 2 := fun n ↦ by
        rw [avgAggGrad_apply, globalCoordMean_def, ← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
        have hSq := sq_sum_le_card_mul_sum_sq Finset.univ
          (fun k : Fin K ↦ theta k n - coordMean (theta k))
        rw [Finset.card_univ, Fintype.card_fin] at hSq
        exact (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)).trans (by field_simp; rfl)
      have hAvg : ∑ n : Fin N, (avgAggGrad theta n - globalCoordMean theta) ^ 2 ≤
          (N : ℝ) * globalCoordVar theta :=
        (Finset.sum_le_sum fun n _ ↦ hCS n).trans (by
          rw [← Finset.mul_sum, Finset.sum_comm, globalCoordVar_def]
          have hIn : ∀ k : Fin K, ∑ n : Fin N, (theta k n - coordMean (theta k)) ^ 2 =
              (N : ℝ) * coordVar (theta k) := fun k ↦ by
            rw [coordVar_def, ← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
          simp_rw [hIn, ← Finset.mul_sum]
          ring_nf
          rfl)
      exact (mul_le_mul_of_nonneg_left hAvg (div_nonneg (sq_nonneg _) hPos.le)).trans
        (by field_simp [hPos.ne']; rfl)

/-- First- and second-moment integrability of `gradient f (u ω)` for an `L`-smooth function
`f` evaluated at a square-integrable random parameter vector `u`. -/
theorem integrable_gradient_comp {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ} (hf : IsLSmooth f L)
    {u : Ω → EuclideanSpace ℝ (Fin N)} (hu_int : Integrable u)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2)) :
    Integrable (fun ω ↦ gradient f (u ω)) ∧ Integrable (fun ω ↦ ‖gradient f (u ω)‖ ^ 2) := by
  have hL : 0 ≤ L := hf.nonneg
  have hM := hf.continuous_gradient.comp_aestronglyMeasurable hu_int.aestronglyMeasurable
  have hLe : ∀ ω, ‖gradient f (u ω)‖ ≤ L * ‖u ω‖ + ‖gradient f 0‖ := fun ω ↦ by
    have h1 := norm_add_le (gradient f (u ω) - gradient f 0) (gradient f 0)
    simp only [sub_add_cancel] at h1
    have h2 := hf.lipschitz (u ω) 0
    rw [sub_zero] at h2
    linarith
  refine ⟨((hu_int.norm.const_mul L).add (integrable_const ‖gradient f 0‖)).mono' hM
    (Filter.Eventually.of_forall hLe),
    ((hu_sq.const_mul (2 * L ^ 2)).add (integrable_const (2 * ‖gradient f 0‖ ^ 2))).mono'
      ((hM.norm).pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (norm_nonneg _) (hLe ω) 2
  nlinarith [sq_nonneg (L * ‖u ω‖ - ‖gradient f 0‖)]

/-- First- and second-moment integrability of `avgAggGrad (fun k ↦ aggLocalGrad I (g ω k))`. -/
theorem integrable_avgAggGrad {Ω : Type*} [MeasureSpace Ω] {K N I : ℕ}
    {g : Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)}
    (hg_int : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g ω k i))
    (hg_sq : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g ω k i‖ ^ 2)) :
    Integrable (fun ω ↦ avgAggGrad (fun k ↦ aggLocalGrad I (g ω k))) ∧
      Integrable (fun ω ↦ ‖avgAggGrad (fun k ↦ aggLocalGrad I (g ω k))‖ ^ 2) := by
  simp_rw [avgAggGrad_def, aggLocalGrad_def]
  refine ⟨(integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun i hi ↦ hg_int k i hi).smul (K : ℝ)⁻¹, ?_⟩
  simp_rw [norm_smul, mul_pow]
  exact (integrable_norm_finsetSum_sq _
    (fun k _ ↦ (integrable_finsetSum _ fun i hi ↦ hg_int k i hi).aestronglyMeasurable)
    (fun k _ ↦ integrable_norm_finsetSum_sq _
      (fun i hi ↦ (hg_int k i hi).aestronglyMeasurable) (fun i hi ↦ hg_sq k i hi))).const_mul _

/-- Integrability of the de-normalized aggregate gradient, aggregation error norm squared, and
complex slot squared error under bounded coordinate variance. -/
theorem integrable_denormAggGrad_and_aggGradError {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {K N I : ℕ} (hK : 0 < K)
    {g : Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)} {sHat : Ω → Fin N → ℂ} {Gamma : ℝ}
    (hg_int : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g ω k i))
    (hg_sq : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g ω k i‖ ^ 2))
    (hsHat_int : ∀ n : Fin N, Integrable (fun ω ↦ sHat ω n))
    (hsHat_sq : ∀ n : Fin N, Integrable (fun ω ↦ ‖sHat ω n‖ ^ 2))
    (hGamma : ∀ ω (k : Fin K), coordVar (aggLocalGrad I (g ω k)) ≤ Gamma) :
    Integrable (fun ω ↦ denormAggGrad (fun k ↦ aggLocalGrad I (g ω k)) (sHat ω)) ∧
      Integrable (fun ω ↦ ‖denormAggGrad (fun k ↦ aggLocalGrad I (g ω k)) (sHat ω)‖ ^ 2) ∧
      Integrable (fun ω ↦ ‖aggGradError (fun k ↦ aggLocalGrad I (g ω k)) (sHat ω)‖ ^ 2) ∧
      Integrable (fun ω ↦ ∑ n : Fin N,
        ‖sHat ω n - ∑ k : Fin K,
          (normalizedSignal (fun j ↦ aggLocalGrad I (g ω j)) k n : ℂ)‖ ^ 2) := by
  let θLoc : Ω → Fin K → EuclideanSpace ℝ (Fin N) := fun ω k ↦ aggLocalGrad I (g ω k)
  let proj : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun n ↦
    (ContinuousLinearMap.proj (R := ℝ) n).comp
      (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hθInt : ∀ k : Fin K, Integrable (fun ω ↦ θLoc ω k) := fun k ↦ by
    simp_rw [θLoc, aggLocalGrad_def]
    exact integrable_finsetSum _ fun i hi ↦ hg_int k i hi
  have hθSq : ∀ k : Fin K, Integrable (fun ω ↦ ‖θLoc ω k‖ ^ 2) := fun k ↦ by
    simp_rw [θLoc, aggLocalGrad_def]
    exact integrable_norm_finsetSum_sq _
      (fun i hi ↦ (hg_int k i hi).aestronglyMeasurable) (fun i hi ↦ hg_sq k i hi)
  have hAvg := integrable_avgAggGrad hg_int hg_sq
  have hCInt : ∀ k n, Integrable (fun ω ↦ θLoc ω k n) :=
    fun k n ↦ (proj n).integrable_comp (hθInt k)
  have hCSq : ∀ k n, Integrable (fun ω ↦ ‖θLoc ω k n‖ ^ 2) := fun k n ↦
    (hθSq k).mono' (((hCInt k n).aestronglyMeasurable.norm).pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (θLoc ω k) n) 2)
  have hMInt : ∀ k, Integrable (fun ω ↦ coordMean (θLoc ω k)) := fun k ↦ by
    simp_rw [coordMean_def]
    exact (integrable_finsetSum _ fun n _ ↦ hCInt k n).const_mul _
  have hMSq : ∀ k, Integrable (fun ω ↦ ‖coordMean (θLoc ω k)‖ ^ 2) := fun k ↦ by
    simp_rw [coordMean_def, norm_mul, mul_pow]
    exact (integrable_norm_finsetSum_sq _
      (fun n _ ↦ (hCInt k n).aestronglyMeasurable) (fun n _ ↦ hCSq k n)).const_mul _
  have hGMInt : Integrable (fun ω ↦ globalCoordMean (θLoc ω)) := by
    simp_rw [globalCoordMean_def]
    exact (integrable_finsetSum _ fun k _ ↦ hMInt k).const_mul _
  have hGMSq : Integrable (fun ω ↦ ‖globalCoordMean (θLoc ω)‖ ^ 2) := by
    simp_rw [globalCoordMean_def, norm_mul, mul_pow]
    exact (integrable_norm_finsetSum_sq _
      (fun k _ ↦ (hMInt k).aestronglyMeasurable) (fun k _ ↦ hMSq k)).const_mul _
  have hSt := aestronglyMeasurable_globalStats (fun k ↦ (hθInt k).aestronglyMeasurable)
  let C : ℝ := Real.sqrt (max Gamma 0) / (K : ℝ)
  have hSqrtLe : ∀ ω, Real.sqrt (globalCoordVar (θLoc ω)) / (K : ℝ) ≤ C := fun ω ↦
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      ((globalCoordVar_le_of_forall_le hK (θLoc ω) (hGamma ω)).trans (le_max_left Gamma 0)))
      (Nat.cast_nonneg K)
  have hDC : ∀ n : Fin N, Integrable (fun ω ↦ denormAggGrad (θLoc ω) (sHat ω) n) ∧
      Integrable (fun ω ↦ ‖denormAggGrad (θLoc ω) (sHat ω) n‖ ^ 2) := fun n ↦ by
    have hM : AEStronglyMeasurable (fun ω ↦ denormAggGrad (θLoc ω) (sHat ω) n) := by
      simp_rw [denormAggGrad_apply, div_eq_inv_mul]
      exact (((Real.continuous_sqrt.comp_aestronglyMeasurable hSt.2.2).const_mul _).mul
        (Complex.continuous_re.comp_aestronglyMeasurable (hsHat_int n).aestronglyMeasurable)).add
        hGMInt.aestronglyMeasurable
    have hPt : ∀ ω, ‖denormAggGrad (θLoc ω) (sHat ω) n‖ ≤
        C * ‖sHat ω n‖ + ‖globalCoordMean (θLoc ω)‖ := fun ω ↦ by
      rw [denormAggGrad_apply]
      have h1 := norm_add_le ((Real.sqrt (globalCoordVar (θLoc ω)) / (K : ℝ)) * (sHat ω n).re)
        (globalCoordMean (θLoc ω))
      have h2 : ‖(Real.sqrt (globalCoordVar (θLoc ω)) / (K : ℝ)) * (sHat ω n).re‖ ≤
          C * ‖sHat ω n‖ := by
        rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg K)),
          Real.norm_eq_abs]
        exact mul_le_mul (hSqrtLe ω) (Complex.abs_re_le_norm (sHat ω n)) (abs_nonneg _)
          (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg K))
      linarith
    refine ⟨(((hsHat_int n).norm.const_mul C).add hGMInt.norm).mono' hM
        (Filter.Eventually.of_forall hPt),
      (((hsHat_sq n).const_mul (2 * C ^ 2)).add (hGMSq.const_mul 2)).mono'
        ((hM.norm).pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (norm_nonneg _) (hPt ω) 2
    nlinarith [sq_nonneg (C * ‖sHat ω n‖ - ‖globalCoordMean (θLoc ω)‖)]
  have hDenInt : Integrable (fun ω ↦ denormAggGrad (θLoc ω) (sHat ω)) := by
    rw [show (fun ω ↦ denormAggGrad (θLoc ω) (sHat ω)) =
      fun ω ↦ ∑ n : Fin N, (denormAggGrad (θLoc ω) (sHat ω) n) •
        (WithLp.toLp 2 (Pi.single n (1 : ℝ)) : EuclideanSpace ℝ (Fin N)) by
      ext ω n
      rw [piLp_sum_apply_real]
      simp_rw [show ∀ m : Fin N, ((denormAggGrad (θLoc ω) (sHat ω) m) •
        (WithLp.toLp 2 (Pi.single m (1 : ℝ)) : EuclideanSpace ℝ (Fin N))) n =
        if n = m then denormAggGrad (θLoc ω) (sHat ω) m else 0 from fun m ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> ring,
        Finset.sum_ite_eq, Finset.mem_univ, reduceIte]]
    exact integrable_finsetSum _ fun n _ ↦ (hDC n).1.smul_const _
  have hDenSq : Integrable (fun ω ↦ ‖denormAggGrad (θLoc ω) (sHat ω)‖ ^ 2) := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    exact integrable_finsetSum _ fun n _ ↦ (hDC n).2
  have hErrSq : Integrable (fun ω ↦ ‖aggGradError (θLoc ω) (sHat ω)‖ ^ 2) := by
    simp_rw [aggGradError_def]
    exact integrable_norm_sub_sq hDenInt.aestronglyMeasurable hAvg.1.aestronglyMeasurable
      hDenSq hAvg.2
  have hMSE : Integrable (fun ω ↦ ∑ n : Fin N,
      ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2) := by
    have hM : AEStronglyMeasurable (fun ω ↦ ∑ n : Fin N,
        ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2) :=
      aestronglyMeasurable_finsetSum Finset.univ _ fun n _ ↦
        (((hsHat_int n).aestronglyMeasurable.sub
          (aestronglyMeasurable_finsetSum Finset.univ
            (fun (k : Fin K) ω ↦ (normalizedSignal (θLoc ω) k n : ℂ)) fun k _ ↦ by
              simp_rw [normalizedSignal_apply]
              exact Complex.continuous_ofReal.comp_aestronglyMeasurable
                (((hSt.1 k n).sub hSt.2.1).mul (measurable_inv.comp_aemeasurable
                  (Real.continuous_sqrt.comp_aestronglyMeasurable
                    hSt.2.2).aemeasurable).aestronglyMeasurable))).norm).pow 2
    refine ((integrable_finsetSum Finset.univ fun n _ ↦ (hsHat_sq n).const_mul 2).add
      (integrable_const (2 * ((K : ℝ) ^ 2 * (N : ℝ))))).mono' hM
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hSlot : ∀ n : Fin N, ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2 ≤
        2 * ‖sHat ω n‖ ^ 2 + 2 * ‖∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2 :=
      fun n ↦ by
        have := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (sHat ω n) (∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ))) 2
        nlinarith [sq_nonneg (‖sHat ω n‖ - ‖∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖)]
    calc ∑ n : Fin N, ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2
        ≤ ∑ n : Fin N, (2 * ‖sHat ω n‖ ^ 2 +
            2 * ‖∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hSlot n
      _ = 2 * ∑ n : Fin N, ‖sHat ω n‖ ^ 2 +
            2 * ∑ n : Fin N, ‖∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (∑ n : Fin N, 2 * ‖sHat ω n‖ ^ 2) + 2 * ((K : ℝ) ^ 2 * (N : ℝ)) := by
          rw [← Finset.mul_sum]
          linarith [sum_normalizedSignal_sq_le hK (θLoc ω)]
  exact ⟨hDenInt, hDenSq, hErrSq, hMSE⟩

end DenormalizationAndErrorBound

/-! ### 3. Counterexample to Literal Appendix A Lemma 3 -/

section ErrataCounterexample

private def errataWalsh4Int (k : Fin 2) (w : Fin 4) : ℤ :=
  if k = 0 then (if w.val < 2 then 1 else -1)
  else (if w.val % 2 = 0 then 1 else -1)

private def errataWalsh8Int (idx : Fin 4) (u : Fin 8) : ℤ :=
  if idx.val = 0 then (if u.val % 2 = 0 then 1 else -1)
  else if idx.val = 1 then (if (u.val / 2) % 2 = 0 then 1 else -1)
  else if idx.val = 2 then (if (u.val / 4) % 2 = 0 then 1 else -1)
  else (if (u.val % 2 == 0) == ((u.val / 2) % 2 == 0) then 1 else -1)

private lemma errataWalsh4Int_sum (k : Fin 2) : ∑ w : Fin 4, errataWalsh4Int k w = 0 := by
  fin_cases k <;> simp [errataWalsh4Int, Fin.sum_univ_four]

private lemma errataWalsh4Int_mul_sum (k j : Fin 2) :
    ∑ w : Fin 4, errataWalsh4Int k w * errataWalsh4Int j w = if k = j then 4 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [errataWalsh4Int, Fin.sum_univ_four]

private lemma errataWalsh8Int_sum (idx : Fin 4) : ∑ u : Fin 8, errataWalsh8Int idx u = 0 := by
  fin_cases idx <;> simp [errataWalsh8Int, Fin.sum_univ_eight]

private lemma errataWalsh8Int_mul_sum (idx₁ idx₂ : Fin 4) :
    ∑ u : Fin 8, errataWalsh8Int idx₁ u * errataWalsh8Int idx₂ u =
      if idx₁ = idx₂ then 8 else 0 := by
  fin_cases idx₁ <;> fin_cases idx₂ <;> simp [errataWalsh8Int, Fin.sum_univ_eight]

private noncomputable def errataHErr0 (u : Fin 8) (k : Fin 2) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun m : Fin 2 ↦
    (((1 / 2 : ℝ) * (errataWalsh8Int ⟨2 * k.val + m.val, by omega⟩ u : ℝ) : ℝ) : ℂ))

private noncomputable def errataZ0 (v : Fin 4) (m _n : Fin 2) : ℂ :=
  (((1 / 3 : ℝ) * (errataWalsh4Int m v : ℝ) : ℝ) : ℂ)

private noncomputable def errataTheta0 (w : Fin 4) (k : Fin 2) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun n : Fin 2 ↦
    (errataWalsh4Int k w : ℝ) * (if n = 0 then 1 else -1))

private lemma errataTheta0_coordMean (w : Fin 4) (k : Fin 2) :
    coordMean (errataTheta0 w k) = 0 := by
  rw [coordMean_def, Fin.sum_univ_two]
  simp [errataTheta0]

private lemma errataTheta0_coordVar (w : Fin 4) (k : Fin 2) :
    coordVar (errataTheta0 w k) = 1 := by
  rw [coordVar_def, errataTheta0_coordMean, Fin.sum_univ_two]
  simp only [sub_zero, errataTheta0, PiLp.toLp_apply]
  fin_cases k <;> fin_cases w <;> norm_num [errataWalsh4Int]

private lemma errataTheta0_globalCoordMean (w : Fin 4) :
    globalCoordMean (errataTheta0 w) = 0 := by
  simp [globalCoordMean_def, errataTheta0_coordMean]

private lemma errataTheta0_globalCoordVar (w : Fin 4) :
    globalCoordVar (errataTheta0 w) = 1 := by
  simp [globalCoordVar_def, errataTheta0_coordVar]

private lemma errataTheta0_normalizedSignal (w : Fin 4) (k n : Fin 2) :
    normalizedSignal (errataTheta0 w) k n =
      (errataWalsh4Int k w : ℝ) * (if n = 0 then 1 else -1) := by
  rw [normalizedSignal_apply, errataTheta0_globalCoordMean, errataTheta0_globalCoordVar]
  simp [errataTheta0]

private noncomputable def errataUniformFin (n : ℕ) : Measure (Fin n) :=
  Measure.uniformOfFinset Finset.univ

private lemma isProbabilityMeasure_errataUniformFin (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (errataUniformFin n) := by
  rw [errataUniformFin]
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

private structure ErrataOmega where
  toProd : (Fin 8 × Fin 4) × Fin 4

private instance : Fintype ErrataOmega :=
  Fintype.ofEquiv ((Fin 8 × Fin 4) × Fin 4)
    { toFun := ErrataOmega.mk
      invFun := ErrataOmega.toProd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance : MeasurableSpace ErrataOmega := ⊤

private instance : MeasurableSingletonClass ErrataOmega := ⟨fun _ ↦ trivial⟩

private noncomputable def errataBaseMeasure : Measure ((Fin 8 × Fin 4) × Fin 4) :=
  ((errataUniformFin 8).prod (errataUniformFin 4)).prod (errataUniformFin 4)

private lemma isProbabilityMeasure_errataBase : IsProbabilityMeasure errataBaseMeasure := by
  have h8 : IsProbabilityMeasure (errataUniformFin 8) := isProbabilityMeasure_errataUniformFin 8
  have h4 : IsProbabilityMeasure (errataUniformFin 4) := isProbabilityMeasure_errataUniformFin 4
  rw [errataBaseMeasure]
  infer_instance

private noncomputable instance : MeasureSpace ErrataOmega where
  volume := errataBaseMeasure.map ErrataOmega.mk

private instance : IsProbabilityMeasure (volume : Measure ErrataOmega) := by
  change IsProbabilityMeasure (errataBaseMeasure.map ErrataOmega.mk)
  have hBase : IsProbabilityMeasure errataBaseMeasure := isProbabilityMeasure_errataBase
  exact ⟨by
    rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

private lemma integral_errataOmega {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ErrataOmega → E) :
    ∫ ω : ErrataOmega, f ω = ∫ z : (Fin 8 × Fin 4) × Fin 4, f ⟨z⟩ ∂errataBaseMeasure := by
  change ∫ ω : ErrataOmega, f ω ∂(errataBaseMeasure.map ErrataOmega.mk) = _
  exact integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable

private lemma integral_errataUniformFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) [NeZero n] (f : Fin n → E) :
    ∫ u : Fin n, f u ∂errataUniformFin n = ∑ u : Fin n, ((n : ℝ)⁻¹) • f u := by
  have hn : IsProbabilityMeasure (errataUniformFin n) := isProbabilityMeasure_errataUniformFin n
  have hFin : IsFiniteMeasure (errataUniformFin n) := inferInstance
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [errataUniformFin, Measure.real_def, Measure.uniformOfFinset_apply_singleton]

private lemma errata_integral_prod_fst_of_finite {α β E : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : α → E) :
    ∫ z : α × β, f z.1 ∂(μ.prod ν) = ∫ x : α, f x ∂μ := by
  rw [integral_prod _ .of_finite]
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma errata_integral_prod_snd_of_finite {α β E : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : β → E) :
    ∫ z : α × β, f z.2 ∂(μ.prod ν) = ∫ y : β, f y ∂ν := by
  rw [integral_prod_symm _ .of_finite]
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma integral_errata_fst_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : Fin 8 → E) :
    ∫ ω : ErrataOmega, f ω.toProd.1.1 = ∑ u : Fin 8, (1 / 8 : ℝ) • f u := by
  have h8 : IsProbabilityMeasure (errataUniformFin 8) := isProbabilityMeasure_errataUniformFin 8
  have h4 : IsProbabilityMeasure (errataUniformFin 4) := isProbabilityMeasure_errataUniformFin 4
  rw [integral_errataOmega]
  change ∫ z : (Fin 8 × Fin 4) × Fin 4, f z.1.1
    ∂(((errataUniformFin 8).prod (errataUniformFin 4)).prod (errataUniformFin 4)) = _
  rw [errata_integral_prod_fst_of_finite _ _ (fun p : Fin 8 × Fin 4 ↦ f p.1),
    errata_integral_prod_fst_of_finite, integral_errataUniformFin]
  norm_num

private lemma integral_errata_fst_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : Fin 4 → E) :
    ∫ ω : ErrataOmega, f ω.toProd.1.2 = ∑ v : Fin 4, (1 / 4 : ℝ) • f v := by
  have h8 : IsProbabilityMeasure (errataUniformFin 8) := isProbabilityMeasure_errataUniformFin 8
  have h4 : IsProbabilityMeasure (errataUniformFin 4) := isProbabilityMeasure_errataUniformFin 4
  rw [integral_errataOmega]
  change ∫ z : (Fin 8 × Fin 4) × Fin 4, f z.1.2
    ∂(((errataUniformFin 8).prod (errataUniformFin 4)).prod (errataUniformFin 4)) = _
  rw [errata_integral_prod_fst_of_finite _ _ (fun p : Fin 8 × Fin 4 ↦ f p.2),
    errata_integral_prod_snd_of_finite, integral_errataUniformFin]
  norm_num

private lemma integral_errata_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : Fin 4 → E) :
    ∫ ω : ErrataOmega, f ω.toProd.2 = ∑ w : Fin 4, (1 / 4 : ℝ) • f w := by
  have h8 : IsProbabilityMeasure (errataUniformFin 8) := isProbabilityMeasure_errataUniformFin 8
  have h4 : IsProbabilityMeasure (errataUniformFin 4) := isProbabilityMeasure_errataUniformFin 4
  rw [integral_errataOmega]
  change ∫ z : (Fin 8 × Fin 4) × Fin 4, f z.2
    ∂(((errataUniformFin 8).prod (errataUniformFin 4)).prod (errataUniformFin 4)) = _
  rw [errata_integral_prod_snd_of_finite, integral_errataUniformFin]
  norm_num

private lemma errata_indepFun_map_comp {Ω₀ Ω₁ β γ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace β] [MeasurableSpace γ]
    {μ₀ : Measure Ω₀} {e : Ω₀ → Ω₁} (he : Measurable e)
    {f : Ω₁ → β} {g : Ω₁ → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : (f ∘ e) ⟂ᵢ[μ₀] (g ∘ e)) :
    f ⟂ᵢ[μ₀.map e] g := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  have hInter : e ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) = (f ∘ e) ⁻¹' s ∩ (g ∘ e) ⁻¹' t := rfl
  rw [Measure.map_apply he ((hs.preimage hf).inter (ht.preimage hg)),
    Measure.map_apply he (hs.preimage hf), Measure.map_apply he (ht.preimage hg),
    hInter, hfg s t hs ht]
  rfl

private lemma errata_indepFun_comp_fst {Ω₁ Ω₂ β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β] [MeasurableSpace γ]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {f : Ω₁ → β} {g : Ω₁ → γ} (hf : Measurable f) (hg : Measurable g) (hfg : f ⟂ᵢ[μ₁] g) :
    (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⟂ᵢ[μ₁.prod μ₂] (fun ω : Ω₁ × Ω₂ ↦ g ω.1) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  have hmp : MeasurePreserving Prod.fst (μ₁.prod μ₂) μ₁ := measurePreserving_fst
  have h1 : (fun ω : Ω₁ × Ω₂ ↦ f ω.1) ⁻¹' s ∩ (fun ω : Ω₁ × Ω₂ ↦ g ω.1) ⁻¹' t =
      Prod.fst ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  rw [h1, hmp.measure_preimage ((hs.preimage hf).inter (ht.preimage hg)).nullMeasurableSet,
    hfg s t hs ht, ← hmp.measure_preimage (hs.preimage hf).nullMeasurableSet,
    ← hmp.measure_preimage (ht.preimage hg).nullMeasurableSet]
  rfl

/-- Concrete finite probability space counterexample (`K = 2`, `M = 2`, `N = 2`, `Gamma = 1`,
`sigmaH2 = 1 / 4`, `sigma02 = 1 / 9`) satisfying all standing hypotheses of Appendix A
Lemma 3 and Eq. (11) (`0 < globalCoordVar`, `coordVar ≤ Gamma < K ^ 2`, zero-mean/unit-variance
`normalizedSignal`, `IndepFun`, zero-mean uncorrelated `hErr` and `Z`, and `0 < instMSEFormula`),
showing that the literal Appendix A Lemma 3 definition `e(t) = sHat(t) - s(t)` violates
`E[‖e(t)‖^2] ≤ (Gamma / K ^ 2) * MSE(t)` (`11 / 36 < 11 / 9`), while the de-normalized
aggregation error `aggGradError` satisfies the repaired bound
`lemma3_expected_aggGradError_le_instMSEFormula`. -/
theorem exists_lemma3_literal_counterexample :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : Fintype Ω)
      (_ : IsProbabilityMeasure (volume : Measure Ω))
      (hHat : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (b : EuclideanSpace ℂ (Fin 2)) (mu : Fin 2 → ℂ)
      (thetaLocal : Ω → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (hErr : Ω → Fin 2 → EuclideanSpace ℂ (Fin 2))
      (Z : Ω → Fin 2 → Fin 2 → ℂ),
      (∀ ω, 0 < globalCoordVar (thetaLocal ω)) ∧
      (∀ ω (k : Fin 2), coordVar (thetaLocal ω k) ≤ 1) ∧
      (∀ k : Fin 2, AEStronglyMeasurable (fun ω ↦ thetaLocal ω k)) ∧
      (∀ k n, Integrable (fun ω ↦ normalizedSignal (thetaLocal ω) k n)) ∧
      (∀ k m, Integrable (fun ω ↦ hErr ω k m)) ∧
      (∀ m n, Integrable (fun ω ↦ Z ω m n)) ∧
      (∀ k n, Integrable (fun ω ↦ ‖normalizedSignal (thetaLocal ω) k n‖ ^ 2)) ∧
      (∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2)) ∧
      (∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2)) ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω))
        (fun ω ↦ normalizedSignal (thetaLocal ω)) ∧
      ProbabilityTheory.IndepFun hErr Z ∧
      (∀ k n, ∫ ω, normalizedSignal (thetaLocal ω) k n = 0) ∧
      (∀ k m, ∫ ω, hErr ω k m = 0) ∧
      (∀ m n, ∫ ω, Z ω m n = 0) ∧
      (∀ k j n,
        ∫ ω, normalizedSignal (thetaLocal ω) k n * normalizedSignal (thetaLocal ω) j n =
          if k = j then 1 else 0) ∧
      (∀ k j m m',
        ∫ ω, star (hErr ω k m) * hErr ω j m' =
          if k = j ∧ m = m' then ((1 / 4 : ℝ) : ℂ) else 0) ∧
      (∀ m m' n,
        ∫ ω, star (Z ω m n) * Z ω m' n =
          if m = m' then ((1 / 9 : ℝ) : ℂ) else 0) ∧
      0 < instMSEFormula 2 b hHat mu (1 / 4) (1 / 9) ∧
      ((1 : ℝ) / (2 : ℝ) ^ 2) * instMSEFormula 2 b hHat mu (1 / 4) (1 / 9) <
        ∫ ω, ∑ n : Fin 2,
          ‖combinedSignal b
            (receivedSignal (fun k ↦ hHat k - hErr ω k) mu
              (normalizedSignal (thetaLocal ω)) (Z ω)) n -
            ∑ k : Fin 2, (normalizedSignal (thetaLocal ω) k n : ℂ)‖ ^ 2 ∧
      ∫ ω, ‖aggGradError (thetaLocal ω)
          (combinedSignal b
            (receivedSignal (fun k ↦ hHat k - hErr ω k) mu
              (normalizedSignal (thetaLocal ω)) (Z ω)))‖ ^ 2 ≤
        ((1 : ℝ) / (2 : ℝ) ^ 2) * instMSEFormula 2 b hHat mu (1 / 4) (1 / 9) := by
  let hHat : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)
  let b : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0)
  let mu : Fin 2 → ℂ := fun _ ↦ 1
  let thetaLocal : ErrataOmega → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ errataTheta0 ω.toProd.2
  let hErr : ErrataOmega → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    fun ω ↦ errataHErr0 ω.toProd.1.1
  let Z : ErrataOmega → Fin 2 → Fin 2 → ℂ :=
    fun ω ↦ errataZ0 ω.toProd.1.2
  have hGlobalVar : ∀ ω : ErrataOmega, 0 < globalCoordVar (thetaLocal ω) := fun ω ↦ by
    dsimp only [thetaLocal]
    rw [errataTheta0_globalCoordVar]
    norm_num
  have hGamma : ∀ (ω : ErrataOmega) (k : Fin 2), coordVar (thetaLocal ω k) ≤ 1 := fun ω k ↦ by
    dsimp only [thetaLocal]
    rw [errataTheta0_coordVar]
  have hThetaMeas : ∀ k : Fin 2, AEStronglyMeasurable (fun ω ↦ thetaLocal ω k) := fun _ ↦
    (measurable_of_finite _).aestronglyMeasurable
  have hs_int : ∀ k n, Integrable (fun ω ↦ normalizedSignal (thetaLocal ω) k n) :=
    fun _ _ ↦ .of_finite
  have hhErr_int : ∀ k m, Integrable (fun ω ↦ hErr ω k m) := fun _ _ ↦ .of_finite
  have hZ_int : ∀ m n, Integrable (fun ω ↦ Z ω m n) := fun _ _ ↦ .of_finite
  have hs_sq : ∀ k n, Integrable (fun ω ↦ ‖normalizedSignal (thetaLocal ω) k n‖ ^ 2) :=
    fun _ _ ↦ .of_finite
  have hhErr_sq : ∀ k m, Integrable (fun ω ↦ ‖hErr ω k m‖ ^ 2) := fun _ _ ↦ .of_finite
  have hZ_sq : ∀ m n, Integrable (fun ω ↦ ‖Z ω m n‖ ^ 2) := fun _ _ ↦ .of_finite
  have h8 : IsProbabilityMeasure (errataUniformFin 8) := isProbabilityMeasure_errataUniformFin 8
  have h4 : IsProbabilityMeasure (errataUniformFin 4) := isProbabilityMeasure_errataUniformFin 4
  have h84 : IsProbabilityMeasure ((errataUniformFin 8).prod (errataUniformFin 4)) :=
    Measure.prod.instIsProbabilityMeasure (errataUniformFin 8) (errataUniformFin 4)
  have hIndep1 : ProbabilityTheory.IndepFun (fun ω ↦ (hErr ω, Z ω))
      (fun ω ↦ normalizedSignal (thetaLocal ω)) := by
    refine errata_indepFun_map_comp (measurable_of_finite _)
      (measurable_of_finite _) (measurable_of_finite _) ?_
    exact ProbabilityTheory.indepFun_prod
      (μ := (errataUniformFin 8).prod (errataUniformFin 4)) (ν := errataUniformFin 4)
      (X := fun p : Fin 8 × Fin 4 ↦ (errataHErr0 p.1, errataZ0 p.2))
      (Y := fun w ↦ normalizedSignal (errataTheta0 w))
      (measurable_of_finite _) (measurable_of_finite _)
  have hIndep2 : ProbabilityTheory.IndepFun hErr Z := by
    refine errata_indepFun_map_comp (measurable_of_finite _)
      (measurable_of_finite _) (measurable_of_finite _) ?_
    have hBase : (fun p : Fin 8 × Fin 4 ↦ errataHErr0 p.1)
        ⟂ᵢ[(errataUniformFin 8).prod (errataUniformFin 4)]
        (fun p : Fin 8 × Fin 4 ↦ errataZ0 p.2) :=
      ProbabilityTheory.indepFun_prod (measurable_of_finite _) (measurable_of_finite _)
    exact errata_indepFun_comp_fst (measurable_of_finite _) (measurable_of_finite _) hBase
  have hs_mean : ∀ k n, ∫ ω, normalizedSignal (thetaLocal ω) k n = 0 := by
    intro k n
    rw [integral_errata_snd (fun w ↦ normalizedSignal (errataTheta0 w) k n)]
    simp_rw [errataTheta0_normalizedSignal]
    simp only [smul_eq_mul, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul, ← Int.cast_sum,
      errataWalsh4Int_sum, Int.cast_zero, zero_mul, mul_zero]
  have hhErr_mean : ∀ k m, ∫ ω, hErr ω k m = 0 := by
    intro k m
    rw [integral_errata_fst_fst (fun u ↦ errataHErr0 u k m)]
    have hTerm : ∀ u : Fin 8,
        (1 / 8 : ℝ) • errataHErr0 u k m =
          (((1 / 16 : ℝ) *
            (errataWalsh8Int ⟨2 * k.val + m.val, by omega⟩ u : ℝ) : ℝ) : ℂ) := by
      intro u
      simp only [errataHErr0, PiLp.toLp_apply, Complex.real_smul]
      push_cast
      ring
    simp_rw [hTerm, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum,
      errataWalsh8Int_sum]
    simp
  have hZ_mean : ∀ m n, ∫ ω, Z ω m n = 0 := by
    intro m n
    rw [integral_errata_fst_snd (fun v ↦ errataZ0 v m n)]
    have hTerm : ∀ v : Fin 4,
        (1 / 4 : ℝ) • errataZ0 v m n =
          (((1 / 12 : ℝ) * (errataWalsh4Int m v : ℝ) : ℝ) : ℂ) := by
      intro v
      simp only [errataZ0, Complex.real_smul]
      push_cast
      ring
    simp_rw [hTerm, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum,
      errataWalsh4Int_sum]
    simp
  have hs_cov : ∀ k j n,
      ∫ ω, normalizedSignal (thetaLocal ω) k n * normalizedSignal (thetaLocal ω) j n =
        if k = j then 1 else 0 := by
    intro k j n
    rw [integral_errata_snd
      (fun w ↦ normalizedSignal (errataTheta0 w) k n * normalizedSignal (errataTheta0 w) j n)]
    simp_rw [errataTheta0_normalizedSignal]
    have hSignSq : (if n = (0 : Fin 2) then (1 : ℝ) else -1) *
        (if n = (0 : Fin 2) then (1 : ℝ) else -1) = 1 := by
      fin_cases n <;> norm_num
    have hTerm : ∀ w : Fin 4,
        (1 / 4 : ℝ) • (((errataWalsh4Int k w : ℝ) * (if n = 0 then 1 else -1)) *
          ((errataWalsh4Int j w : ℝ) * (if n = 0 then 1 else -1))) =
          (1 / 4 : ℝ) * ((errataWalsh4Int k w * errataWalsh4Int j w : ℤ) : ℝ) := fun w ↦ by
      rw [smul_eq_mul]
      calc (1 / 4 : ℝ) * (((errataWalsh4Int k w : ℝ) * (if n = 0 then 1 else -1)) *
            ((errataWalsh4Int j w : ℝ) * (if n = 0 then 1 else -1)))
          = (1 / 4 : ℝ) * ((errataWalsh4Int k w : ℝ) * (errataWalsh4Int j w : ℝ) *
              ((if n = (0 : Fin 2) then (1 : ℝ) else -1) *
                (if n = (0 : Fin 2) then (1 : ℝ) else -1))) := by ring
        _ = (1 / 4 : ℝ) * ((errataWalsh4Int k w * errataWalsh4Int j w : ℤ) : ℝ) := by
            rw [hSignSq, mul_one, Int.cast_mul]
    simp_rw [hTerm, ← Finset.mul_sum, ← Int.cast_sum, errataWalsh4Int_mul_sum]
    split_ifs <;> norm_num
  have hhErr_cov : ∀ k j m m',
      ∫ ω, star (hErr ω k m) * hErr ω j m' =
        if k = j ∧ m = m' then ((1 / 4 : ℝ) : ℂ) else 0 := by
    intro k j m m'
    rw [integral_errata_fst_fst (fun u ↦ star (errataHErr0 u k m) * errataHErr0 u j m')]
    have hProd : ∀ u : Fin 8,
        (1 / 8 : ℝ) • (star (errataHErr0 u k m) * errataHErr0 u j m') =
          (((1 / 32 : ℝ) *
            ((errataWalsh8Int ⟨2 * k.val + m.val, by omega⟩ u *
              errataWalsh8Int ⟨2 * j.val + m'.val, by omega⟩ u : ℤ) : ℝ) : ℝ) : ℂ) := by
      intro u
      simp only [errataHErr0, PiLp.toLp_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.real_smul]
      push_cast
      ring
    simp_rw [hProd, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum,
      errataWalsh8Int_mul_sum]
    split_ifs with h1 h2 h3
    · norm_num
    · exfalso
      apply h2
      simp only [Fin.ext_iff] at h1 ⊢
      omega
    · exfalso
      apply h1
      rcases h3 with ⟨rfl, rfl⟩
      rfl
    · norm_num
  have hZ_cov : ∀ m m' n,
      ∫ ω, star (Z ω m n) * Z ω m' n =
        if m = m' then ((1 / 9 : ℝ) : ℂ) else 0 := by
    intro m m' n
    rw [integral_errata_fst_snd (fun v ↦ star (errataZ0 v m n) * errataZ0 v m' n)]
    have hProd : ∀ v : Fin 4,
        (1 / 4 : ℝ) • (star (errataZ0 v m n) * errataZ0 v m' n) =
          (((1 / 36 : ℝ) *
            ((errataWalsh4Int m v * errataWalsh4Int m' v : ℤ) : ℝ) : ℝ) : ℂ) := by
      intro v
      simp only [errataZ0, Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
      push_cast
      ring
    simp_rw [hProd, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Int.cast_sum,
      errataWalsh4Int_mul_sum]
    split_ifs <;> norm_num
  have hBNorm : ‖b‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq, b]
  have hB1 : ‖b‖ = 1 := by nlinarith [norm_nonneg b, hBNorm]
  have hInner : ∀ k : Fin 2, ⟪b, hHat k⟫_ℂ = 1 := fun k ↦ by
    rw [show hHat k = b from rfl, inner_self_eq_norm_sq_to_K, hB1]
    simp
  have hMSE_val : instMSEFormula 2 b hHat mu (1 / 4) (1 / 9) = 11 / 9 := by
    rw [instMSEFormula_def, roundMSE_def]
    simp [hInner, mu, hBNorm]
    norm_num
  have hMSE_eq := instMSEFormula_eq_exact hHat b mu (1 / 4) (1 / 9) hErr
    (fun ω ↦ normalizedSignal (thetaLocal ω)) Z hs_int hhErr_int hZ_int
    hs_sq hhErr_sq hZ_sq hIndep1 hIndep2 hs_mean hhErr_mean hZ_mean
    hs_cov hhErr_cov hZ_cov
  have hRepaired := lemma3_expected_aggGradError_le_instMSEFormula
    (by norm_num : 0 < (2 : ℕ)) thetaLocal hHat b mu hErr Z hGamma hThetaMeas
    hs_int hhErr_int hZ_int hs_sq hhErr_sq hZ_sq hIndep1 hIndep2
    hs_mean hhErr_mean hZ_mean hs_cov hhErr_cov hZ_cov
  refine ⟨ErrataOmega, inferInstance, inferInstance, inferInstance, hHat, b, mu,
    thetaLocal, hErr, Z, hGlobalVar, hGamma, hThetaMeas,
    hs_int, hhErr_int, hZ_int, hs_sq, hhErr_sq, hZ_sq,
    hIndep1, hIndep2, hs_mean, hhErr_mean, hZ_mean,
    hs_cov, hhErr_cov, hZ_cov, ?_, ?_, hRepaired⟩
  · rw [hMSE_val]
    norm_num
  · rw [hMSE_eq, hMSE_val]
    norm_num

end ErrataCounterexample

end Papers.arxiv_2607_16983
