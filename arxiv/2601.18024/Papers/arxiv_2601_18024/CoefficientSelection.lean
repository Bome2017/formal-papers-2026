module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Thomas L. Howarth, Ben
   Adcock, "Fourier extensions for matrix-function block encodings with error-independent
   subnormalization bounds", arXiv:2601.18024, https://arxiv.org/abs/2601.18024. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_18024.BlockEncoding

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coefficient Selection: Least Squares, Regularized Optimization, and Limit Subnormalization

This module formalizes Section 4 of `arXiv:2601.18024` (staged `main.tex`, titled
*Linear combination of unitaries with exponential convergence*):

- Subsection 4.1 (`sec:exp_conv_lsq`, Eq. (15) `eq:least_squares`, Eqs. (18)–(19) `eq:eta_star`):
  the continuous `L²` Fourier-extension least-squares problem on `[-π/η, π/η]`, positive
  definiteness of the sine Gram matrix `G(η)`, existence and uniqueness of `a^{LS}` characterized
  by the normal equations `G(η) a = b(η)`, the optimality condition
  `η⋆ S_m'(η⋆) / S_m(η⋆) = (2 - η⋆) / (η⋆ - 1)`, and the derivative of `S_m(η) = ∑ |a_k(η)|`.
- Subsection 4.2 (`sec:subnorm_opt`, Eq. (20) `eq:lasso`, `main.tex:210-250`):
  - **Lemma 1** (`regLossOpt_antitone`, `main.tex:210-233`): existence of global minimizers and
    monotonic non-increase of the optimal regularized cost `J_m⋆(λ; η)` for `λ > 0`, `η > 1`.
  - Pareto optimality of minimizers of `J_m(a; λ, η)` (`main.tex:250`).
  - **Corollary 1** (`alphaStar_antitone`, `cor:monalpha`, `main.tex:237-242`): monotonic
    non-increase of the fixed-error-budget minimum subnormalization `α_m⋆(ε; η)` (in `ℝ≥0∞` with
    standard convex-optimization convention `inf ∅ = ∞`, plus the real-valued version on feasible
    `m`).
  - **Uniform & `L²` Fourier-extension approximation** (`exists_sineSeries_uniform_approx`,
    `exists_feasible_of_pos`): density of finite sine series for `τ ↦ τ` on `[-π/η, π/η]` when
    `η > 1`, proving eventual feasibility for every `ε > 0` (together with sharpness at `ε = 0`).
  - **Corollary 2** (`exists_limit_alphaStar`, `main.tex:243-248`): convergence of
    `{α_m⋆(ε; η)}` to a finite limit `α_∞⋆ ∈ [0, ∞)` as `m → ∞` for fixed `ε > 0` and `η > 1`.
  - End-to-end existence of `(α, n_a, ε)`-block-encodings for every nonzero `n`-qubit operator `A`
    and every `ε > 0`, `η > 1`.
-/

public section

namespace Papers.arxiv_2601_18024

open MeasureTheory Filter
open scoped Topology ENNReal Matrix Matrix.Norms.L2Operator

private theorem intervalIntegral_sum {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun τ ↦ ∑ j ∈ s, f j τ) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext τ
      simp
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

section L2ErrorAndPadding

/-- Squared `L²` error of the sine series on `[-π/η, π/η]`:
`∫_{-π/η}^{π/η} (τ - ∑_{k=1}^m a_k sin(k τ))² dτ` (Eq. (15), `eq:least_squares`). -/
noncomputable def l2ErrorSq {m : ℕ} (η : ℝ) (a : Fin m → ℝ) : ℝ :=
  ∫ τ in (-(Real.pi / η))..(Real.pi / η), (τ - sineSeries a τ) ^ 2

/-- `L²` error `‖τ - Φ_m a‖₂` on `[-π/η, π/η]` (Eq. (20), `eq:lasso`). -/
noncomputable def l2Error {m : ℕ} (η : ℝ) (a : Fin m → ℝ) : ℝ :=
  Real.sqrt (l2ErrorSq η a)

/-- `l2ErrorSq η a ≥ 0` whenever `η > 0`. -/
theorem l2ErrorSq_nonneg {m : ℕ} {η : ℝ} (hη : 0 < η) (a : Fin m → ℝ) :
    0 ≤ l2ErrorSq η a := by
  unfold l2ErrorSq
  have hle : -(Real.pi / η) ≤ Real.pi / η := by
    have hpos : 0 < Real.pi / η := div_pos Real.pi_pos hη
    linarith
  exact intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _

/-- `l2Error η a ≥ 0`. -/
theorem l2Error_nonneg {m : ℕ} (η : ℝ) (a : Fin m → ℝ) : 0 ≤ l2Error η a :=
  Real.sqrt_nonneg _

/-- `(l2Error η a) ^ 2 = l2ErrorSq η a` whenever `η > 0`. -/
theorem l2Error_sq {m : ℕ} {η : ℝ} (hη : 0 < η) (a : Fin m → ℝ) :
    l2Error η a ^ 2 = l2ErrorSq η a :=
  Real.sq_sqrt (l2ErrorSq_nonneg hη a)

/-- `l2Error` agrees with the genuine `MeasureTheory.eLpNorm` `L²`-norm on
`Ioc (-(π/η)) (π/η)`. -/
theorem l2Error_eq_eLpNorm_toReal {m : ℕ} {η : ℝ} (hη : 0 < η) (a : Fin m → ℝ) :
    l2Error η a =
      (eLpNorm (fun τ : ℝ ↦ τ - sineSeries a τ) 2
        (volume.restrict (Set.Ioc (-(Real.pi / η)) (Real.pi / η)))).toReal := by
  set lo := -(Real.pi / η)
  set hi := Real.pi / η
  have hle : lo ≤ hi := by
    have hpos : 0 < Real.pi / η := div_pos Real.pi_pos hη
    dsimp [lo, hi]; linarith
  have hcont : Continuous (fun τ : ℝ ↦ τ - sineSeries a τ) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ τ - sineSeries a τ)
      (volume.restrict (Set.Ioc lo hi)) := hcont.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hp2]
  have hint_sq : IntegrableOn (fun τ : ℝ ↦ (τ - sineSeries a τ) ^ 2) (Set.Ioc lo hi) volume := by
    have hcsq : Continuous fun τ : ℝ ↦ (τ - sineSeries a τ) ^ 2 := by fun_prop
    exact hcsq.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hlint : ∫⁻ τ in Set.Ioc lo hi, ‖τ - sineSeries a τ‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (∫ τ in Set.Ioc lo hi, (τ - sineSeries a τ) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq
      (Filter.Eventually.of_forall fun τ ↦ sq_nonneg _)]
    refine lintegral_congr fun τ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hnonneg_int : 0 ≤ ∫ τ in Set.Ioc lo hi, (τ - sineSeries a τ) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg hnonneg_int (by positivity : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg_int _), ← Real.sqrt_eq_rpow]
  unfold l2Error l2ErrorSq
  rw [intervalIntegral.integral_of_le hle]

/-- Zero-padding `a ∈ ℝ^m` to `[a, 0]ᵀ ∈ ℝ^{m+1}` (Lemma 1 & Corollary 1 proofs,
`main.tex:216-220,241`). -/
def padZero {m : ℕ} (a : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc a 0

/-- Padding by zero leaves the sine series unchanged:
`Φ_{m+1} [a, 0]ᵀ = Φ_m a` (`main.tex:225,241`). -/
theorem sineSeries_padZero {m : ℕ} (a : Fin m → ℝ) (τ : ℝ) :
    sineSeries (padZero a) τ = sineSeries a τ := by
  rw [sineSeries_eq_sum, sineSeries_eq_sum, Fin.sum_univ_castSucc]
  simp [padZero, Fin.snoc_castSucc, Fin.snoc_last]

/-- Padding by zero preserves `l2ErrorSq`. -/
theorem l2ErrorSq_padZero {m : ℕ} (η : ℝ) (a : Fin m → ℝ) :
    l2ErrorSq η (padZero a) = l2ErrorSq η a := by
  unfold l2ErrorSq
  simp_rw [sineSeries_padZero]

/-- Padding by zero preserves `l2Error`. -/
theorem l2Error_padZero {m : ℕ} (η : ℝ) (a : Fin m → ℝ) :
    l2Error η (padZero a) = l2Error η a := by
  unfold l2Error
  rw [l2ErrorSq_padZero]

/-- Padding by zero preserves the coefficient `L¹` norm:
`‖[a, 0]ᵀ‖₁ = ‖a‖₁` (`main.tex:225,241`). -/
theorem coeffL1Norm_padZero {m : ℕ} (a : Fin m → ℝ) :
    coeffL1Norm (padZero a) = coeffL1Norm a := by
  rw [coeffL1Norm_eq_sum, coeffL1Norm_eq_sum, Fin.sum_univ_castSucc]
  simp [padZero, Fin.snoc_castSucc, Fin.snoc_last]

end L2ErrorAndPadding

section LeastSquaresAndEtaStar

/-- The `m × m` Fourier-extension sine Gram matrix `G(η)` on `[-π/η, π/η]`
(`main.tex:198`): `G_{jk}(η) = ∫_{-π/η}^{π/η} sin((j+1) τ) sin((k+1) τ) dτ`. -/
noncomputable def fourierGramMatrix (m : ℕ) (η : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦
    ∫ τ in (-(Real.pi / η))..(Real.pi / η),
      Real.sin (((j : ℕ) + 1 : ℝ) * τ) * Real.sin (((k : ℕ) + 1 : ℝ) * τ)

/-- The right-hand-side vector `b(η)` of the continuous least-squares normal equations
(`main.tex:198`): `b_k(η) = ∫_{-π/η}^{π/η} τ sin((k+1) τ) dτ`. -/
noncomputable def fourierRhsVec (m : ℕ) (η : ℝ) : Fin m → ℝ :=
  fun k ↦ ∫ τ in (-(Real.pi / η))..(Real.pi / η), τ * Real.sin (((k : ℕ) + 1 : ℝ) * τ)

/-- The Fourier Gram matrix is symmetric (Hermitian over `ℝ`). -/
theorem fourierGramMatrix_isHermitian (m : ℕ) (η : ℝ) :
    (fourierGramMatrix m η).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, star_trivial, fourierGramMatrix, Matrix.of_apply,
    mul_comm]

/-- Quadratic form identity `vᵀ G(η) v = ∫_{-π/η}^{π/η} (Φ_m v(τ))² dτ`. -/
theorem dotProduct_fourierGramMatrix_mulVec {m : ℕ} (η : ℝ) (v : Fin m → ℝ) :
    dotProduct v (fourierGramMatrix m η *ᵥ v) =
      ∫ τ in (-(Real.pi / η))..(Real.pi / η), (sineSeries v τ) ^ 2 := by
  have hsq : ∀ τ : ℝ, (sineSeries v τ) ^ 2 =
      ∑ j : Fin m, ∑ k : Fin m,
        (v j * v k) * (Real.sin (((j : ℕ) + 1 : ℝ) * τ) * Real.sin (((k : ℕ) + 1 : ℝ) * τ)) := by
    intro τ
    rw [sq, sineSeries_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hsq]
  rw [intervalIntegral_sum]
  · simp only [dotProduct, Matrix.mulVec, fourierGramMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Exact quadratic expansion of `l2ErrorSq` in terms of `G(η)` and `b(η)`. -/
theorem l2ErrorSq_eq_quadratic {m : ℕ} (η : ℝ) (a : Fin m → ℝ) :
    l2ErrorSq η a =
      (∫ τ in (-(Real.pi / η))..(Real.pi / η), τ ^ 2) -
        2 * dotProduct (fourierRhsVec m η) a +
        dotProduct a (fourierGramMatrix m η *ᵥ a) := by
  unfold l2ErrorSq
  have hexp : ∀ τ : ℝ, (τ - sineSeries a τ) ^ 2 =
      τ ^ 2 - 2 * (τ * sineSeries a τ) + (sineSeries a τ) ^ 2 := fun τ ↦ by ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun τ : ℝ ↦ τ ^ 2) volume (-(Real.pi / η)) (Real.pi / η) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun τ : ℝ ↦ 2 * (τ * sineSeries a τ)) volume
      (-(Real.pi / η)) (Real.pi / η) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable (fun τ : ℝ ↦ (sineSeries a τ) ^ 2) volume
      (-(Real.pi / η)) (Real.pi / η) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, ← dotProduct_fourierGramMatrix_mulVec]
  have hcross : ∫ τ in (-(Real.pi / η))..(Real.pi / η), τ * sineSeries a τ =
      dotProduct (fourierRhsVec m η) a := by
    have hmid : ∀ τ : ℝ, τ * sineSeries a τ =
        ∑ k : Fin m, a k * (τ * Real.sin (((k : ℕ) + 1 : ℝ) * τ)) := by
      intro τ
      rw [sineSeries_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hmid]
    rw [intervalIntegral_sum]
    · simp only [dotProduct, fourierRhsVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_comm]
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hcross]

/-- `l2ErrorSq η` is continuous in the coefficient vector `a : Fin m → ℝ`. -/
@[fun_prop]
theorem continuous_l2ErrorSq {m : ℕ} (η : ℝ) : Continuous (l2ErrorSq (m := m) η) := by
  have heq : l2ErrorSq (m := m) η = fun a ↦
      (∫ τ in (-(Real.pi / η))..(Real.pi / η), τ ^ 2) -
        2 * (∑ k : Fin m, fourierRhsVec m η k * a k) +
        (∑ j : Fin m, a j * ∑ k : Fin m, fourierGramMatrix m η j k * a k) := by
    funext a
    rw [l2ErrorSq_eq_quadratic]
    simp [dotProduct, Matrix.mulVec]
  rw [heq]
  fun_prop

/-- `l2Error η` is continuous in the coefficient vector `a : Fin m → ℝ`. -/
@[fun_prop]
theorem continuous_l2Error {m : ℕ} (η : ℝ) : Continuous (l2Error (m := m) η) := by
  unfold l2Error
  fun_prop

private theorem integral_cos_nat_mul_neg_pi_pi {n : ℕ} (hn : n ≠ 0) :
    ∫ τ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * τ) = 0 := by
  have hderiv : ∀ τ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x : ℝ ↦ Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * τ)) τ := by
    intro τ _
    have hmul : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) τ := by
      simpa using (hasDerivAt_id τ).const_mul (n : ℝ)
    have hsin := (Real.hasDerivAt_sin ((n : ℝ) * τ)).comp τ hmul
    have hdiv := hsin.div_const (n : ℝ)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simpa [mul_div_cancel_right₀ _ hn'] using hdiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi n
  simp [h1]

private theorem integral_sin_mul_sin_neg_pi_pi {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    ∫ τ in (-Real.pi)..Real.pi, Real.sin ((j : ℝ) * τ) * Real.sin ((k : ℝ) * τ) =
      if j = k then Real.pi else 0 := by
  have hprod : ∀ τ : ℝ, Real.sin ((j : ℝ) * τ) * Real.sin ((k : ℝ) * τ) =
      (Real.cos (((j : ℝ) - (k : ℝ)) * τ) - Real.cos (((j : ℝ) + (k : ℝ)) * τ)) / 2 := by
    intro τ
    have h1 := Real.cos_sub ((j : ℝ) * τ) ((k : ℝ) * τ)
    have h2 := Real.cos_add ((j : ℝ) * τ) ((k : ℝ) * τ)
    have ha : ((j : ℝ) - (k : ℝ)) * τ = (j : ℝ) * τ - (k : ℝ) * τ := by ring
    have hb : ((j : ℝ) + (k : ℝ)) * τ = (j : ℝ) * τ + (k : ℝ) * τ := by ring
    rw [ha, hb, h1, h2]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsum_zero : ∫ τ in (-Real.pi)..Real.pi, Real.cos (((j : ℝ) + (k : ℝ)) * τ) = 0 := by
    have hcast : ∀ τ : ℝ, ((j : ℝ) + (k : ℝ)) * τ = (((j + k : ℕ) : ℝ)) * τ := fun τ ↦ by
      push_cast; rfl
    simp_rw [hcast]
    exact integral_cos_nat_mul_neg_pi_pi (by omega)
  rw [hsum_zero, sub_zero]
  split_ifs with hjk
  · subst hjk
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · have hdiff_zero : ∫ τ in (-Real.pi)..Real.pi, Real.cos (((j : ℝ) - (k : ℝ)) * τ) = 0 := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hcast : ∀ τ : ℝ, Real.cos (((j : ℝ) - (k : ℝ)) * τ) =
            Real.cos (((k - j : ℕ) : ℝ) * τ) := by
          intro τ
          have hsub : ((j : ℝ) - (k : ℝ)) * τ = -(((k - j : ℕ) : ℝ) * τ) := by
            rw [Nat.cast_sub hlt.le]; ring
          rw [hsub, Real.cos_neg]
        simp_rw [hcast]
        exact integral_cos_nat_mul_neg_pi_pi (by omega)
      · have hcast : ∀ τ : ℝ, Real.cos (((j : ℝ) - (k : ℝ)) * τ) =
            Real.cos (((j - k : ℕ) : ℝ) * τ) := by
          intro τ
          rw [Nat.cast_sub hgt.le]
        simp_rw [hcast]
        exact integral_cos_nat_mul_neg_pi_pi (by omega)
    rw [hdiff_zero, zero_div]

private theorem analyticOnNhd_sineSeries {m : ℕ} (v : Fin m → ℝ) :
    AnalyticOnNhd ℝ (sineSeries v) Set.univ := by
  have heq : sineSeries v = fun τ : ℝ ↦ ∑ k : Fin m, v k * Real.sin (((k : ℕ) + 1 : ℝ) * τ) := by
    funext τ; exact sineSeries_eq_sum v τ
  rw [heq]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun k _ ↦ ?_
  refine (analyticOnNhd_const (v := v k)).mul ?_
  have hlin : AnalyticOnNhd ℝ (fun τ : ℝ ↦ ((k : ℕ) + 1 : ℝ) * τ) Set.univ :=
    (analyticOnNhd_const (v := ((k : ℕ) + 1 : ℝ))).mul analyticOnNhd_id
  exact Real.analyticOnNhd_sin.comp hlin (Set.mapsTo_univ _ _)

private theorem eq_zero_on_Icc_of_integral_sq_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hzero : ∫ τ in a..b, (f τ) ^ 2 = 0) :
    ∀ τ ∈ Set.Icc a b, f τ = 0 := by
  intro τ hτ
  by_contra hne
  have hpos : 0 < ∫ x in a..b, (f x) ^ 2 :=
    intervalIntegral.integral_pos hab
      (Continuous.continuousOn (by fun_prop))
      (fun _ _ ↦ sq_nonneg _)
      ⟨τ, hτ, sq_pos_of_ne_zero hne⟩
  linarith

/-- The sine Gram matrix `G(η)` is symmetric positive definite for every `η > 0` and `m : ℕ`
(hence the continuous least-squares problem Eq. (15) has a unique minimizer for every `m`). -/
theorem fourierGramMatrix_posDef {m : ℕ} {η : ℝ} (hη : 0 < η) :
    (fourierGramMatrix m η).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fourierGramMatrix_isHermitian m η, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_fourierGramMatrix_mulVec]
  set a := Real.pi / η
  have ha : 0 < a := div_pos Real.pi_pos hη
  have hlt : -a < a := by linarith
  have hnonneg : 0 ≤ ∫ τ in (-a)..a, (sineSeries v τ) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro heq0
  have hzero_Icc : ∀ τ ∈ Set.Icc (-a) a, sineSeries v τ = 0 :=
    eq_zero_on_Icc_of_integral_sq_eq_zero hlt (continuous_sineSeries v) heq0.symm
  have hev0 : sineSeries v =ᶠ[𝓝 (0 : ℝ)] 0 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr ha) ha) fun τ hτ ↦ ?_
    exact hzero_Icc τ (Set.Ioo_subset_Icc_self hτ)
  have hall : ∀ τ : ℝ, sineSeries v τ = 0 := fun τ ↦
    (analyticOnNhd_sineSeries v).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) hev0 (Set.mem_univ τ)
  apply hv
  funext j
  have h0 : ∫ τ in (-Real.pi)..Real.pi,
      sineSeries v τ * Real.sin (((j : ℕ) + 1 : ℝ) * τ) = 0 := by
    simp [hall]
  have hcalc : ∫ τ in (-Real.pi)..Real.pi,
      sineSeries v τ * Real.sin (((j : ℕ) + 1 : ℝ) * τ) = v j * Real.pi := by
    have hexpand : ∀ τ : ℝ, sineSeries v τ * Real.sin (((j : ℕ) + 1 : ℝ) * τ) =
        ∑ k : Fin m, v k * (Real.sin (((k : ℕ) + 1 : ℝ) * τ) *
          Real.sin (((j : ℕ) + 1 : ℝ) * τ)) := by
      intro τ
      rw [sineSeries_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hexpand]
    rw [intervalIntegral_sum]
    · have hterm : ∀ k : Fin m,
          (∫ τ in (-Real.pi)..Real.pi,
            v k * (Real.sin (((k : ℕ) + 1 : ℝ) * τ) * Real.sin (((j : ℕ) + 1 : ℝ) * τ))) =
          if k = j then v j * Real.pi else 0 := by
        intro k
        rw [intervalIntegral.integral_const_mul]
        have hortho := integral_sin_mul_sin_neg_pi_pi (j := k.1 + 1) (k := j.1 + 1)
          (Nat.succ_pos _) (Nat.succ_pos _)
        have hcast : ∀ τ : ℝ, Real.sin (((k : ℕ) + 1 : ℝ) * τ) *
            Real.sin (((j : ℕ) + 1 : ℝ) * τ) =
            Real.sin (((k.1 + 1 : ℕ) : ℝ) * τ) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * τ) := by
          intro τ; push_cast; rfl
        simp_rw [hcast]
        rw [hortho]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
          simp [hkj, hne]
      simp_rw [hterm]
      simp
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hvpi : v j * Real.pi = 0 := hcalc.symm.trans h0
  exact (mul_eq_zero.mp hvpi).resolve_right Real.pi_ne_zero

/-- Completing the square for the continuous least-squares objective around any solution of
the normal equations `G(η) a⋆ = b(η)`. -/
theorem l2ErrorSq_completing_square {m : ℕ} (η : ℝ) {aStar : Fin m → ℝ}
    (hnorm : fourierGramMatrix m η *ᵥ aStar = fourierRhsVec m η) (a : Fin m → ℝ) :
    l2ErrorSq η a =
      l2ErrorSq η aStar + dotProduct (a - aStar) (fourierGramMatrix m η *ᵥ (a - aStar)) := by
  have hsymm : ∀ j k : Fin m, fourierGramMatrix m η j k = fourierGramMatrix m η k j := by
    intro j k
    have h := congrFun (congrFun (fourierGramMatrix_isHermitian m η).eq k) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using h
  rw [l2ErrorSq_eq_quadratic η a, l2ErrorSq_eq_quadratic η aStar]
  have hcross : dotProduct aStar (fourierGramMatrix m η *ᵥ a) =
      dotProduct a (fourierGramMatrix m η *ᵥ aStar) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsymm k j]
    ring
  have hquad : dotProduct (a - aStar) (fourierGramMatrix m η *ᵥ (a - aStar)) =
      dotProduct a (fourierGramMatrix m η *ᵥ a) -
      2 * dotProduct a (fourierGramMatrix m η *ᵥ aStar) +
      dotProduct aStar (fourierGramMatrix m η *ᵥ aStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcross]
    ring
  rw [hquad, ← hnorm, dotProduct_comm (fourierGramMatrix m η *ᵥ aStar) a,
    dotProduct_comm (fourierGramMatrix m η *ᵥ aStar) aStar]
  ring

/-- Normal-equation characterization of continuous least-squares minimizers (Eq. (15),
`eq:least_squares`, and `main.tex:198`): for `η > 0`, `aStar` minimizes `l2ErrorSq η` over `ℝ^m`
if and only if `G(η) aStar = b(η)`. -/
theorem isMinOn_l2ErrorSq_iff_normal_eq {m : ℕ} {η : ℝ} (hη : 0 < η) (aStar : Fin m → ℝ) :
    (∀ a : Fin m → ℝ, l2ErrorSq η aStar ≤ l2ErrorSq η a) ↔
      fourierGramMatrix m η *ᵥ aStar = fourierRhsVec m η := by
  have hpd : (fourierGramMatrix m η).PosDef := fourierGramMatrix_posDef (m := m) hη
  have hdet : IsUnit (fourierGramMatrix m η).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  constructor
  · intro hmin
    let u : Fin m → ℝ := (fourierGramMatrix m η)⁻¹ *ᵥ fourierRhsVec m η
    have hu_norm : fourierGramMatrix m η *ᵥ u = fourierRhsVec m η := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hcomp := l2ErrorSq_completing_square η hu_norm aStar
    have hle : l2ErrorSq η aStar ≤ l2ErrorSq η u := hmin u
    have hq_le : dotProduct (aStar - u) (fourierGramMatrix m η *ᵥ (aStar - u)) ≤ 0 := by linarith
    have heq : aStar = u := by
      by_contra hne
      have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
      simp only [star_trivial] at hpos
      linarith
    rw [heq, hu_norm]
  · intro hnorm a
    rw [l2ErrorSq_completing_square η hnorm a]
    have hq : 0 ≤ dotProduct (a - aStar) (fourierGramMatrix m η *ᵥ (a - aStar)) := by
      by_cases h0 : a - aStar = 0
      · simp [h0]
      · exact le_of_lt (by simpa using hpd.dotProduct_mulVec_pos h0)
    linarith

/-- Existence and uniqueness of the continuous least-squares Fourier extension coefficients
`a^{LS}` (Eq. (15), `eq:least_squares`). -/
theorem existsUnique_isMinOn_l2ErrorSq {m : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃! aStar : Fin m → ℝ, ∀ a : Fin m → ℝ, l2ErrorSq η aStar ≤ l2ErrorSq η a := by
  have hpd : (fourierGramMatrix m η).PosDef := fourierGramMatrix_posDef (m := m) hη
  have hdet : IsUnit (fourierGramMatrix m η).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  let aLS : Fin m → ℝ := (fourierGramMatrix m η)⁻¹ *ᵥ fourierRhsVec m η
  have hnorm : fourierGramMatrix m η *ᵥ aLS = fourierRhsVec m η := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨aLS, (isMinOn_l2ErrorSq_iff_normal_eq hη aLS).mpr hnorm, fun a ha ↦ ?_⟩
  have ha_norm := (isMinOn_l2ErrorSq_iff_normal_eq hη a).mp ha
  have hdiff : fourierGramMatrix m η *ᵥ (a - aLS) = 0 := by
    rw [Matrix.mulVec_sub, ha_norm, hnorm, sub_self]
  by_contra hne
  have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hdiff, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Buffer-zone thickness `δ(η) = π - π / η` (Section 4.1, `main.tex:181`). -/
noncomputable def bufferThickness (η : ℝ) : ℝ :=
  Real.pi - Real.pi / η

/-- First-order stationarity equation for minimizing the LCU cost factor `η S_m(η) / δ(η)`
(Eq. (18), `eq:eta_star`, `main.tex:189-193`):
for `η⋆ > 1`, differentiable `S_m` at `η⋆` with `S_m(η⋆) > 0`,
`d/dη [η S_m(η) / (π - π/η)] |_{η=η⋆} = 0 ↔ η⋆ S_m'(η⋆) / S_m(η⋆) = (2 - η⋆) / (η⋆ - 1)`. -/
theorem etaStar_stationarity_iff {S : ℝ → ℝ} {ηstar S' : ℝ}
    (hη : 1 < ηstar) (hS : 0 < S ηstar) (hderiv : HasDerivAt S S' ηstar) :
    deriv (fun η ↦ η * S η / bufferThickness η) ηstar = 0 ↔
      ηstar * (S' / S ηstar) = (2 - ηstar) / (ηstar - 1) := by
  have hη0 : ηstar ≠ 0 := by linarith
  have hη1 : ηstar - 1 ≠ 0 := by linarith
  have hδ_pos : 0 < bufferThickness ηstar := by
    unfold bufferThickness
    have hlt : Real.pi / ηstar < Real.pi :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])
    linarith
  have hnum : HasDerivAt (fun η ↦ η * S η) (1 * S ηstar + ηstar * S') ηstar :=
    (hasDerivAt_id ηstar).mul hderiv
  have hden : HasDerivAt bufferThickness (Real.pi / ηstar ^ 2) ηstar := by
    unfold bufferThickness
    have hinv : HasDerivAt (fun η : ℝ ↦ Real.pi / η) (-(Real.pi / ηstar ^ 2)) ηstar := by
      have hd := (hasDerivAt_inv hη0).const_mul Real.pi
      simpa [div_eq_mul_inv, neg_div] using hd
    simpa using hinv.const_sub Real.pi
  have hquot : HasDerivAt (fun η ↦ η * S η / bufferThickness η)
      (((1 * S ηstar + ηstar * S') * bufferThickness ηstar -
        ηstar * S ηstar * (Real.pi / ηstar ^ 2)) / bufferThickness ηstar ^ 2) ηstar :=
    hnum.div hden hδ_pos.ne'
  rw [hquot.deriv]
  have hδ_eq : bufferThickness ηstar = Real.pi * (ηstar - 1) / ηstar := by
    unfold bufferThickness
    field_simp [hη0]
  rw [div_eq_zero_iff]
  have hden2 : bufferThickness ηstar ^ 2 ≠ 0 := pow_ne_zero 2 hδ_pos.ne'
  simp only [hden2, or_false]
  rw [hδ_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    field_simp [hη0, hη1, hS.ne']
    have hmul' : ((S ηstar + ηstar * S') * (ηstar - 1) - S ηstar) * Real.pi = 0 := by
      have h2 := congrArg (· * ηstar) h
      have h3 : ((1 * S ηstar + ηstar * S') * (Real.pi * (ηstar - 1) / ηstar) -
          ηstar * S ηstar * (Real.pi / ηstar ^ 2)) * ηstar =
          ((S ηstar + ηstar * S') * (ηstar - 1) - S ηstar) * Real.pi := by
        field_simp [hη0]
      rw [h3, zero_mul] at h2
      exact h2
    have hzero : (S ηstar + ηstar * S') * (ηstar - 1) - S ηstar = 0 :=
      (mul_eq_zero.mp hmul').resolve_right hpi
    nlinarith
  · intro h
    have hzero : ηstar * S' * (ηstar - 1) = (2 - ηstar) * S ηstar := by
      have h1 := h
      field_simp [hη1, hS.ne'] at h1
      linarith
    have hfact : (1 * S ηstar + ηstar * S') * (Real.pi * (ηstar - 1) / ηstar) -
        ηstar * S ηstar * (Real.pi / ηstar ^ 2) =
        (Real.pi / ηstar) * (ηstar * S' * (ηstar - 1) - (2 - ηstar) * S ηstar) := by
      field_simp [hη0]; ring
    rw [hfact, hzero, sub_self, mul_zero]

/-- Derivative of `S_m(η) = ∑_{k=1}^m |a_k(η)|` at a point where every coefficient is nonzero
(Eq. (19), `main.tex:196`): `S_m'(η₀) = ∑_{k=1}^m sgn(a_k(η₀)) a_k'(η₀)`. -/
theorem hasDerivAt_coeffL1Norm {m : ℕ} {a : Fin m → ℝ → ℝ} {a' : Fin m → ℝ} {η₀ : ℝ}
    (hderiv : ∀ k : Fin m, HasDerivAt (a k) (a' k) η₀)
    (hne : ∀ k : Fin m, a k η₀ ≠ 0) :
    HasDerivAt (fun η ↦ coeffL1Norm fun k ↦ a k η)
      (∑ k : Fin m, Real.sign (a k η₀) * a' k) η₀ := by
  have heq : (fun η ↦ coeffL1Norm fun k ↦ a k η) = fun η ↦ ∑ k : Fin m, |a k η| := by
    funext η; exact coeffL1Norm_eq_sum _
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  rcases lt_or_gt_of_ne (hne k) with hlt | hgt
  · have hev : (fun η ↦ |a k η|) =ᶠ[𝓝 η₀] fun η ↦ -(a k η) := by
      have hlt_ev : ∀ᶠ η in 𝓝 η₀, a k η < 0 :=
        (hderiv k).continuousAt.eventually (Iio_mem_nhds hlt)
      exact hlt_ev.mono fun η hη ↦ abs_of_neg hη
    have hd : HasDerivAt (fun η ↦ -(a k η)) (-(a' k)) η₀ := (hderiv k).neg
    have hsign : Real.sign (a k η₀) = -1 := Real.sign_of_neg hlt
    rw [hsign, neg_one_mul]
    exact hd.congr_of_eventuallyEq hev
  · have hev : (fun η ↦ |a k η|) =ᶠ[𝓝 η₀] fun η ↦ a k η := by
      have hgt_ev : ∀ᶠ η in 𝓝 η₀, 0 < a k η :=
        (hderiv k).continuousAt.eventually (Ioi_mem_nhds hgt)
      exact hgt_ev.mono fun η hη ↦ abs_of_pos hη
    have hsign : Real.sign (a k η₀) = 1 := Real.sign_of_pos hgt
    rw [hsign, one_mul]
    exact (hderiv k).congr_of_eventuallyEq hev

end LeastSquaresAndEtaStar

section RegularizedOptimizationAndMainResults

/-- Unit-scale LCU subnormalization `α(a; η) = (2 η / π) ‖a‖₁` (Section 4, `main.tex:181,206`). -/
noncomputable def unitSubnorm {m : ℕ} (η : ℝ) (a : Fin m → ℝ) : ℝ :=
  (2 * η / Real.pi) * coeffL1Norm a

/-- `unitSubnorm η a ≥ 0` for `η ≥ 0`. -/
theorem unitSubnorm_nonneg {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (a : Fin m → ℝ) :
    0 ≤ unitSubnorm η a := by
  unfold unitSubnorm
  exact mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le) (coeffL1Norm_nonneg a)

/-- Continuity of `unitSubnorm η` on `ℝ^m`. -/
@[fun_prop]
theorem continuous_unitSubnorm {m : ℕ} (η : ℝ) : Continuous (unitSubnorm (m := m) η) := by
  unfold unitSubnorm
  fun_prop

/-- Padding by zero preserves `unitSubnorm`. -/
theorem unitSubnorm_padZero {m : ℕ} (η : ℝ) (a : Fin m → ℝ) :
    unitSubnorm η (padZero a) = unitSubnorm η a := by
  unfold unitSubnorm
  rw [coeffL1Norm_padZero]

/-- Regularized joint loss functional (Eq. (20), `eq:lasso`, `main.tex:206`):
`J_m(a; λ, η) = ‖τ - Φ_m a‖₂ + λ (2 η / π) ‖a‖₁`. -/
noncomputable def regLoss {m : ℕ} (lam η : ℝ) (a : Fin m → ℝ) : ℝ :=
  l2Error η a + lam * unitSubnorm η a

/-- Continuity of `regLoss lam η` on `ℝ^m`. -/
@[fun_prop]
theorem continuous_regLoss {m : ℕ} (lam η : ℝ) : Continuous (regLoss (m := m) lam η) := by
  unfold regLoss
  fun_prop

/-- Padding by zero preserves `regLoss`:
`J_{m+1}([a, 0]ᵀ; λ, η) = J_m(a; λ, η)` (`main.tex:227`). -/
theorem regLoss_padZero {m : ℕ} (lam η : ℝ) (a : Fin m → ℝ) :
    regLoss lam η (padZero a) = regLoss lam η a := by
  unfold regLoss
  rw [l2Error_padZero, unitSubnorm_padZero]

/-- `regLoss lam η a ≥ 0` whenever `0 ≤ lam` and `0 ≤ η`. -/
theorem regLoss_nonneg {m : ℕ} {lam η : ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η) (a : Fin m → ℝ) :
    0 ≤ regLoss lam η a :=
  add_nonneg (l2Error_nonneg η a) (mul_nonneg hlam (unitSubnorm_nonneg hη a))

/-- Optimal regularized loss `J_m⋆(λ; η) = inf_{a ∈ ℝ^m} J_m(a; λ, η)`
(Lemma 1, `main.tex:210-212`). -/
noncomputable def regLossOpt (m : ℕ) (lam η : ℝ) : ℝ :=
  sInf (Set.range (regLoss (m := m) lam η))

/-- Existence of a global minimizer `a_m⋆ ∈ ℝ^m` attaining `J_m⋆(λ; η)` for `λ > 0` and `η > 0`
(justifies the existence of `a_m⋆` in Lemma 1, `main.tex:211`). -/
theorem exists_isMinOn_regLoss (m : ℕ) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    ∃ aStar : Fin m → ℝ,
      (∀ a : Fin m → ℝ, regLoss lam η aStar ≤ regLoss lam η a) ∧
      regLoss lam η aStar = regLossOpt m lam η := by
  set c := lam * (2 * η / Real.pi)
  have hc : 0 < c := by positivity
  set R : ℝ := regLoss lam η (0 : Fin m → ℝ) / c
  have hR : 0 ≤ R := div_nonneg (regLoss_nonneg hlam.le hη.le 0) hc.le
  have hcomp : IsCompact (Metric.closedBall (0 : Fin m → ℝ) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : Fin m → ℝ) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR⟩
  obtain ⟨aStar, haStar_mem, haStar_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_regLoss lam η).continuousOn
  have hglobal : ∀ a : Fin m → ℝ, regLoss lam η aStar ≤ regLoss lam η a := by
    intro a
    by_cases ha : a ∈ Metric.closedBall (0 : Fin m → ℝ) R
    · exact haStar_min ha
    · have h0_mem : (0 : Fin m → ℝ) ∈ Metric.closedBall (0 : Fin m → ℝ) R :=
        Metric.mem_closedBall_self hR
      have hle0 : regLoss lam η aStar ≤ regLoss lam η (0 : Fin m → ℝ) := haStar_min h0_mem
      have hnorm_gt : R < ‖a‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using ha
      have hnorm_le_l1 : ‖a‖ ≤ coeffL1Norm a := norm_le_coeffL1Norm a
      have ha_gt : regLoss lam η (0 : Fin m → ℝ) < regLoss lam η a := by
        have h1 : regLoss lam η (0 : Fin m → ℝ) = c * R := by
          dsimp [R]; field_simp [hc.ne']
        have h2 : c * coeffL1Norm a ≤ regLoss lam η a := by
          unfold regLoss unitSubnorm
          have hmul : c * coeffL1Norm a = lam * ((2 * η / Real.pi) * coeffL1Norm a) := by
            dsimp [c]; ring
          linarith [l2Error_nonneg η a]
        nlinarith
      linarith
  refine ⟨aStar, hglobal, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨regLoss lam η aStar, aStar, rfl⟩ ?_
    rintro _ ⟨a, rfl⟩
    exact hglobal a
  · refine csInf_le ⟨0, ?_⟩ ⟨aStar, rfl⟩
    rintro _ ⟨a, rfl⟩
    exact regLoss_nonneg hlam.le hη.le a

/-- One-step monotonicity `J_{m+1}⋆(λ; η) ≤ J_m⋆(λ; η)` (Lemma 1, `main.tex:210-233`). -/
theorem regLossOpt_succ_le (m : ℕ) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    regLossOpt (m + 1) lam η ≤ regLossOpt m lam η := by
  obtain ⟨aStar, _, haStar_eq⟩ := exists_isMinOn_regLoss m hlam hη
  rw [← haStar_eq, ← regLoss_padZero lam η aStar]
  refine csInf_le ⟨0, ?_⟩ ⟨padZero aStar, rfl⟩
  rintro _ ⟨a, rfl⟩
  exact regLoss_nonneg hlam.le hη.le a

/-- **Lemma 1 (Monotonicity of the joint functional `J`)** (`main.tex:210-233`):
for fixed regularization parameter `λ > 0` and extension parameter `η > 1`, the sequence of
optimal regularized costs `{J_m⋆(λ; η)}` is monotonically non-increasing. -/
theorem regLossOpt_antitone {lam η : ℝ} (hlam : 0 < lam) (hη : 1 < η) :
    Antitone (fun m : ℕ ↦ regLossOpt m lam η) :=
  antitone_nat_of_succ_le fun m ↦ regLossOpt_succ_le m hlam (by linarith)

/-- `J_m⋆(λ; η)` is bounded below by `0` and converges to a finite limit as `m → ∞`. -/
theorem exists_limit_regLossOpt {lam η : ℝ} (hlam : 0 < lam) (hη : 1 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun m : ℕ ↦ regLossOpt m lam η) atTop (𝓝 L) := by
  have hanti := regLossOpt_antitone hlam hη
  have hbdd : BddBelow (Set.range fun m : ℕ ↦ regLossOpt m lam η) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨aStar, _, haStar_eq⟩ := exists_isMinOn_regLoss m hlam (by linarith)
    dsimp only
    rw [← haStar_eq]
    exact regLoss_nonneg hlam.le (by linarith) aStar
  refine ⟨⨅ m : ℕ, regLossOpt m lam η, ?_, tendsto_atTop_ciInf hanti hbdd⟩
  refine le_ciInf fun m ↦ ?_
  obtain ⟨aStar, _, haStar_eq⟩ := exists_isMinOn_regLoss m hlam (by linarith)
  rw [← haStar_eq]
  exact regLoss_nonneg hlam.le (by linarith) aStar

/-- **Pareto optimality of regularized minimizers** (`main.tex:250`):
if `aStar` minimizes `J_m(a; λ, η) = ε(a) + λ α(a)` with `λ > 0`, then no coefficient vector `a`
can reduce `l2Error` without increasing `unitSubnorm`, nor reduce `unitSubnorm` without increasing
`l2Error`. -/
theorem isParetoOptimal_of_isMinOn_regLoss {m : ℕ} {lam η : ℝ} (hlam : 0 < lam)
    {aStar : Fin m → ℝ} (hmin : ∀ a : Fin m → ℝ, regLoss lam η aStar ≤ regLoss lam η a)
    (a : Fin m → ℝ) :
    ¬ (l2Error η a ≤ l2Error η aStar ∧ unitSubnorm η a ≤ unitSubnorm η aStar ∧
      (l2Error η a < l2Error η aStar ∨ unitSubnorm η a < unitSubnorm η aStar)) := by
  rintro ⟨he, ha, hstrict⟩
  have hle := hmin a
  unfold regLoss at hle
  rcases hstrict with hlt | hlt
  · nlinarith
  · nlinarith

/-- Feasible set `F_m(ε; η) = {a ∈ ℝ^m : ‖τ - Φ_m a‖₂ ≤ ε}` for fixed error budget `ε`
(Corollary 1 proof, `main.tex:241`). -/
def feasibleSet (m : ℕ) (ε η : ℝ) : Set (Fin m → ℝ) :=
  {a | l2Error η a ≤ ε}

/-- Zero-padding maps `F_m(ε; η)` into `F_{m+1}(ε; η)` (`main.tex:241`). -/
theorem padZero_mem_feasibleSet {m : ℕ} {ε η : ℝ} {a : Fin m → ℝ}
    (ha : a ∈ feasibleSet m ε η) :
    padZero a ∈ feasibleSet (m + 1) ε η := by
  change l2Error η (padZero a) ≤ ε
  rw [l2Error_padZero]
  exact ha

/-- Minimum LCU subnormalization `α_m⋆(ε; η)` required to achieve `‖τ - Φ_m a‖₂ ≤ ε` using a
dictionary of size `m`, valued in `ℝ≥0∞` (`inf ∅ = ∞` when `F_m(ε; η)` is empty; Corollaries 1–2,
`main.tex:237-248`). -/
noncomputable def alphaStar (m : ℕ) (ε η : ℝ) : ℝ≥0∞ :=
  ⨅ a ∈ feasibleSet m ε η, ENNReal.ofReal (unitSubnorm η a)

/-- Whenever `F_m(ε; η)` is nonempty and `η > 0`, `unitSubnorm η` attains its minimum on
`F_m(ε; η)`, and `α_m⋆(ε; η)` is finite and equals that minimum. -/
theorem exists_isMinOn_unitSubnorm_feasible {m : ℕ} {ε η : ℝ} (hη : 0 < η)
    (hne : (feasibleSet m ε η).Nonempty) :
    ∃ aStar ∈ feasibleSet m ε η,
      (∀ a ∈ feasibleSet m ε η, unitSubnorm η aStar ≤ unitSubnorm η a) ∧
      alphaStar m ε η = ENNReal.ofReal (unitSubnorm η aStar) := by
  obtain ⟨a₀, ha₀⟩ := hne
  set R : ℝ := coeffL1Norm a₀
  have hclosed : IsClosed (feasibleSet m ε η) :=
    isClosed_le (continuous_l2Error η) continuous_const
  have hcomp : IsCompact (feasibleSet m ε η ∩ Metric.closedBall (0 : Fin m → ℝ) R) :=
    (isCompact_closedBall (0 : Fin m → ℝ) R).inter_left hclosed
  have ha₀_ball : a₀ ∈ Metric.closedBall (0 : Fin m → ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_coeffL1Norm a₀
  obtain ⟨aStar, ⟨haStar_feas, _⟩, haStar_min⟩ :=
    hcomp.exists_isMinOn ⟨a₀, ha₀, ha₀_ball⟩ (continuous_unitSubnorm η).continuousOn
  have hmin_all : ∀ a ∈ feasibleSet m ε η, unitSubnorm η aStar ≤ unitSubnorm η a := by
    intro a ha
    by_cases hball : a ∈ Metric.closedBall (0 : Fin m → ℝ) R
    · exact haStar_min ⟨ha, hball⟩
    · have hle0 : unitSubnorm η aStar ≤ unitSubnorm η a₀ := haStar_min ⟨ha₀, ha₀_ball⟩
      have hnorm_gt : R < ‖a‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hball
      have hnorm_le_l1 : ‖a‖ ≤ coeffL1Norm a := norm_le_coeffL1Norm a
      have hc : 0 < 2 * η / Real.pi := by positivity
      have ha₀_lt : unitSubnorm η a₀ < unitSubnorm η a := by
        unfold unitSubnorm
        exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hnorm_gt hnorm_le_l1) hc
      linarith
  refine ⟨aStar, haStar_feas, hmin_all, le_antisymm ?_ ?_⟩
  · exact iInf₂_le aStar haStar_feas
  · refine le_iInf₂ fun a ha ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hmin_all a ha)

/-- **Corollary 1 (Monotonicity of `α⋆` for a fixed error budget)** (`cor:monalpha`,
`main.tex:237-242`): for any fixed error budget `ε` and extension factor `η`, the sequence
`{α_m⋆(ε; η)}` is monotonically non-increasing in `ℝ≥0∞`. -/
theorem alphaStar_antitone (ε η : ℝ) :
    Antitone (fun m : ℕ ↦ alphaStar m ε η) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  unfold alphaStar
  refine le_iInf₂ fun a ha ↦ ?_
  rw [← unitSubnorm_padZero η a]
  exact iInf₂_le (padZero a) (padZero_mem_feasibleSet ha)

/-- Real-valued monotonicity of `(α_m⋆(ε; η)).toReal` on the feasible regime: whenever
`F_{m₁}(ε; η)` is nonempty and `m₁ ≤ m₂`, both `α_{m₁}⋆` and `α_{m₂}⋆` are finite and
`(α_{m₂}⋆).toReal ≤ (α_{m₁}⋆).toReal`. -/
theorem alphaStar_toReal_antitone_of_nonempty {m₁ m₂ : ℕ} {ε η : ℝ} (hη : 0 < η)
    (hm : m₁ ≤ m₂) (hne : (feasibleSet m₁ ε η).Nonempty) :
    (alphaStar m₂ ε η).toReal ≤ (alphaStar m₁ ε η).toReal := by
  obtain ⟨a₁, _, _, h1⟩ := exists_isMinOn_unitSubnorm_feasible hη hne
  have hle : alphaStar m₂ ε η ≤ alphaStar m₁ ε η := alphaStar_antitone ε η hm
  have hfin1 : alphaStar m₁ ε η ≠ ⊤ := by rw [h1]; exact ENNReal.ofReal_ne_top
  exact ENNReal.toReal_mono hfin1 hle

private theorem fourier_two_pi_sub_neg (k : ℤ) (τ : ℝ) :
    fourier (T := 2 * Real.pi) k (τ : AddCircle (2 * Real.pi)) -
      fourier (T := 2 * Real.pi) k ((-τ : ℝ) : AddCircle (2 * Real.pi)) =
      2 * Complex.I * (Real.sin ((k : ℝ) * τ) : ℂ) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (τ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * τ : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]
  have harg2 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((-τ : ℝ) : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) =
      ((-((k : ℝ) * τ) : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]
  rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_sin]
  push_cast
  ring

/-- **Uniform Fourier-extension approximation of `f(τ) = τ` on `[-π/η, π/η]`** (Section 2 &
Section 4): for every extension factor `η > 1` and tolerance `δ > 0`, there exist `m ≥ 1` and
coefficients `a : Fin m → ℝ` such that `|τ - ∑_{k=1}^m a_k sin(k τ)| ≤ δ` for all
`τ ∈ [-π/η, π/η]`. -/
theorem exists_sineSeries_uniform_approx {η δ : ℝ} (hη : 1 < η) (hδ : 0 < δ) :
    ∃ (m : ℕ) (a : Fin m → ℝ), 1 ≤ m ∧
      ∀ τ ∈ Set.Icc (-(Real.pi / η)) (Real.pi / η), |τ - sineSeries a τ| ≤ δ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set L : ℝ := Real.pi / η
  have hL_pos : 0 < L := div_pos Real.pi_pos (by linarith)
  have hL_lt : L < Real.pi := by
    dsimp [L]
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])
  let g : ℝ → ℝ := fun τ ↦
    if τ ≤ -L then -L * (Real.pi + τ) / (Real.pi - L)
    else if τ ≤ L then τ
    else L * (Real.pi - τ) / (Real.pi - L)
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun τ : ℝ ↦ -L * (Real.pi + τ) / (Real.pi - L)) := by fun_prop
    have h2 : Continuous (fun τ : ℝ ↦ τ) := continuous_id
    have h3 : Continuous (fun τ : ℝ ↦ L * (Real.pi - τ) / (Real.pi - L)) := by fun_prop
    have h23 : Continuous (fun τ : ℝ ↦ if τ ≤ L then τ else L * (Real.pi - τ) / (Real.pi - L)) :=
      Continuous.if_le h2 h3 continuous_id continuous_const (fun τ hτ ↦ by
        rw [hτ]
        have hne : Real.pi - L ≠ 0 := sub_ne_zero.mpr hL_lt.ne'
        field_simp [hne])
    exact Continuous.if_le h1 h23 continuous_id continuous_const (fun τ hτ ↦ by
      rw [hτ]
      have hle : -L ≤ L := by linarith
      simp only [hle, ↓reduceIte]
      have hne : Real.pi - L ≠ 0 := sub_ne_zero.mpr hL_lt.ne'
      field_simp [hne]
      ring)
  have hg_end : g (-Real.pi) = g (-Real.pi + 2 * Real.pi) := by
    have hneg : -Real.pi ≤ -L := by linarith
    have hpos1 : ¬ (-Real.pi + 2 * Real.pi ≤ -L) := by linarith
    have hpos2 : ¬ (-Real.pi + 2 * Real.pi ≤ L) := by linarith
    simp only [g, hneg, ↓reduceIte, hpos1, hpos2]
    ring_nf
  have hg_id : ∀ τ ∈ Set.Icc (-L) L, g τ = τ := by
    intro τ ⟨hlo, hhi⟩
    dsimp [g]
    split_ifs with h1
    · have hEq : τ = -L := le_antisymm h1 hlo
      rw [hEq]
      have hne : Real.pi - L ≠ 0 := sub_ne_zero.mpr hL_lt.ne'
      field_simp [hne]; ring
    · rfl
  let gC : ℝ → ℂ := fun τ ↦ (g τ : ℂ)
  have hgC_cont : ContinuousOn gC (Set.Icc (-Real.pi) (-Real.pi + 2 * Real.pi)) :=
    (Complex.continuous_ofReal.comp hg_cont).continuousOn
  have hgC_end : gC (-Real.pi) = gC (-Real.pi + 2 * Real.pi) := by
    dsimp [gC]; rw [hg_end]
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) (-Real.pi) gC,
      AddCircle.liftIco_continuous hgC_end hgC_cont⟩
  have hdense : G ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨P, hP_mem, hGP⟩ := Metric.mem_closure_iff.mp hdense δ hδ
  change P ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))) at hP_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP_mem
  obtain ⟨c, hcP⟩ := hP_mem
  set m : ℕ := max 1 (c.support.sup Int.natAbs)
  have hm1 : 1 ≤ m := le_max_left _ _
  let a : Fin m → ℝ := fun j ↦
    (c (-(((j : ℕ) + 1 : ℕ) : ℤ))).im - (c ((((j : ℕ) + 1 : ℕ) : ℤ))).im
  refine ⟨m, a, hm1, fun τ hτ ↦ ?_⟩
  have hodd_P : ((P (τ : AddCircle (2 * Real.pi)) - P ((-τ : ℝ) : AddCircle (2 * Real.pi))) /
      (2 : ℂ)).re = sineSeries a τ := by
    have hP_eval : ∀ x : AddCircle (2 * Real.pi),
        P x = ∑ k ∈ c.support, c k * fourier (T := 2 * Real.pi) k x := by
      intro x
      rw [← hcP]
      simp [Finsupp.sum]
    rw [hP_eval, hP_eval, ← Finset.sum_sub_distrib, Finset.sum_div, Complex.re_sum]
    have hterm : ∀ k ∈ c.support,
        ((c k * fourier (T := 2 * Real.pi) k (τ : AddCircle (2 * Real.pi)) -
          c k * fourier (T := 2 * Real.pi) k ((-τ : ℝ) : AddCircle (2 * Real.pi))) / (2 : ℂ)).re =
        -(c k).im * Real.sin ((k : ℝ) * τ) := by
      intro k _
      rw [← mul_sub, fourier_two_pi_sub_neg]
      have hsimp : c k * (2 * Complex.I * (Real.sin ((k : ℝ) * τ) : ℂ)) / (2 : ℂ) =
          c k * Complex.I * (Real.sin ((k : ℝ) * τ) : ℂ) := by ring
      rw [hsimp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.mul_re, Complex.I_re, Complex.I_im]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hsub : c.support ⊆ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      intro k hk
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ m := le_trans (Finset.le_sup hk) (le_max_right _ _)
      have h1 : -(m : ℤ) ≤ k := by omega
      have h2 : k ≤ (m : ℤ) := by omega
      exact ⟨h1, h2⟩
    rw [Finset.sum_subset hsub (fun k _ hk ↦ by
      have h0 : c k = 0 := Finsupp.notMem_support_iff.mp hk
      simp [h0])]
    have hsplit : ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), -(c k).im * Real.sin ((k : ℝ) * τ) =
        ∑ j : Fin m,
          ((-(c ((((j : ℕ) + 1 : ℕ) : ℤ))).im * Real.sin ((((j : ℕ) + 1 : ℕ) : ℝ) * τ)) +
            (-(c (-(((j : ℕ) + 1 : ℕ) : ℤ))).im *
              Real.sin ((-(((j : ℕ) + 1 : ℕ) : ℤ) : ℝ) * τ))) := by
      clear hterm hsub hP_eval hcP hGP hdense G hgC_end hgC_cont gC hg_id hg_end hg_cont g
      induction m with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert ((n + 1 : ℕ) : ℤ)
              (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
          Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        push_cast
        ring
    rw [hsplit, sineSeries_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [a]
    push_cast
    have hneg : (-(↑(j : ℕ) + 1) : ℝ) * τ = -(((j : ℕ) + 1 : ℝ) * τ) := by ring
    rw [hneg, Real.sin_neg]
    ring
  have hG_pos : G (τ : AddCircle (2 * Real.pi)) = (τ : ℂ) := by
    have hmem : τ ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    change AddCircle.liftIco (2 * Real.pi) (-Real.pi) gC (τ : AddCircle (2 * Real.pi)) = (τ : ℂ)
    rw [AddCircle.liftIco_coe_apply hmem]
    dsimp [gC]
    rw [hg_id τ hτ]
  have hG_neg : G ((-τ : ℝ) : AddCircle (2 * Real.pi)) = (-τ : ℂ) := by
    have hτ_neg : -τ ∈ Set.Icc (-L) L := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hmem : -τ ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
      ⟨by linarith [hτ_neg.1], by linarith [hτ_neg.2]⟩
    change AddCircle.liftIco (2 * Real.pi) (-Real.pi) gC
      ((-τ : ℝ) : AddCircle (2 * Real.pi)) = (-τ : ℂ)
    rw [AddCircle.liftIco_coe_apply hmem]
    dsimp [gC]
    rw [hg_id (-τ) hτ_neg, Complex.ofReal_neg]
  have hodd_G : ((G (τ : AddCircle (2 * Real.pi)) - G ((-τ : ℝ) : AddCircle (2 * Real.pi))) /
      (2 : ℂ)).re = τ := by
    rw [hG_pos, hG_neg]
    have hsimp : ((τ : ℂ) - (-τ : ℂ)) / (2 : ℂ) = (τ : ℂ) := by ring
    rw [hsimp, Complex.ofReal_re]
  have hsub_eq : τ - sineSeries a τ =
      (((G (τ : AddCircle (2 * Real.pi)) - G ((-τ : ℝ) : AddCircle (2 * Real.pi))) / 2) -
        ((P (τ : AddCircle (2 * Real.pi)) - P ((-τ : ℝ) : AddCircle (2 * Real.pi))) / 2)).re := by
    rw [Complex.sub_re, hodd_G, hodd_P]
  rw [hsub_eq]
  have h1 : ‖G (τ : AddCircle (2 * Real.pi)) - P (τ : AddCircle (2 * Real.pi))‖ ≤ dist G P := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  have h2 : ‖G ((-τ : ℝ) : AddCircle (2 * Real.pi)) -
      P ((-τ : ℝ) : AddCircle (2 * Real.pi))‖ ≤ dist G P := by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _
  calc |(((G (τ : AddCircle (2 * Real.pi)) - G ((-τ : ℝ) : AddCircle (2 * Real.pi))) / 2) -
          ((P (τ : AddCircle (2 * Real.pi)) - P ((-τ : ℝ) : AddCircle (2 * Real.pi))) / 2)).re|
      ≤ ‖((G (τ : AddCircle (2 * Real.pi)) - G ((-τ : ℝ) : AddCircle (2 * Real.pi))) / 2) -
          ((P (τ : AddCircle (2 * Real.pi)) - P ((-τ : ℝ) : AddCircle (2 * Real.pi))) / 2)‖ :=
        Complex.abs_re_le_norm _
    _ = ‖((G (τ : AddCircle (2 * Real.pi)) - P (τ : AddCircle (2 * Real.pi))) -
          (G ((-τ : ℝ) : AddCircle (2 * Real.pi)) - P ((-τ : ℝ) : AddCircle (2 * Real.pi)))) /
          (2 : ℂ)‖ := by congr 1; ring
    _ = ‖(G (τ : AddCircle (2 * Real.pi)) - P (τ : AddCircle (2 * Real.pi))) -
          (G ((-τ : ℝ) : AddCircle (2 * Real.pi)) - P ((-τ : ℝ) : AddCircle (2 * Real.pi)))‖ /
          2 := by rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖G (τ : AddCircle (2 * Real.pi)) - P (τ : AddCircle (2 * Real.pi))‖ +
          ‖G ((-τ : ℝ) : AddCircle (2 * Real.pi)) -
            P ((-τ : ℝ) : AddCircle (2 * Real.pi))‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (dist G P + dist G P) / 2 := by gcongr
    _ = dist G P := by ring
    _ ≤ δ := le_of_lt hGP

/-- Eventual feasibility of `F_m(ε; η)` for every positive error budget `ε > 0` and extension
factor `η > 1`: there exists `m₀ ≥ 1` such that `F_m(ε; η)` is nonempty (and `α_m⋆(ε; η) < ∞`)
for all `m ≥ m₀`. -/
theorem exists_feasible_of_pos {ε η : ℝ} (hε : 0 < ε) (hη : 1 < η) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, (feasibleSet m ε η).Nonempty ∧ alphaStar m ε η ≠ ⊤ := by
  have hη_pos : 0 < η := by linarith
  set L : ℝ := Real.pi / η
  have hL_pos : 0 < L := div_pos Real.pi_pos hη_pos
  set δ : ℝ := ε / Real.sqrt (2 * L)
  have hδ_pos : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨m₀, a₀, hm₀, happrox⟩ := exists_sineSeries_uniform_approx hη hδ_pos
  have ha₀_feas : a₀ ∈ feasibleSet m₀ ε η := by
    change l2Error η a₀ ≤ ε
    unfold l2Error l2ErrorSq
    refine Real.sqrt_le_iff.mpr ⟨hε.le, ?_⟩
    have hle : -L ≤ L := by linarith
    calc ∫ τ in (-L)..L, (τ - sineSeries a₀ τ) ^ 2
        ≤ ∫ _τ in (-L)..L, δ ^ 2 := by
          refine intervalIntegral.integral_mono_on hle
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable continuous_const _ _) fun τ hτ ↦ ?_
          have habs : |τ - sineSeries a₀ τ| ≤ δ := happrox τ hτ
          nlinarith [sq_abs (τ - sineSeries a₀ τ), abs_nonneg (τ - sineSeries a₀ τ)]
      _ = (2 * L) * δ ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = ε ^ 2 := by
          dsimp [δ]
          rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * L)]
          have h2L : (2 * L) ≠ 0 := by positivity
          field_simp [h2L]
  refine ⟨m₀, hm₀, fun m hm ↦ ?_⟩
  have hne : (feasibleSet m ε η).Nonempty := by
    induction hm with
    | refl => exact ⟨a₀, ha₀_feas⟩
    | step _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨padZero a, padZero_mem_feasibleSet ha⟩
  obtain ⟨aStar, _, _, hEq⟩ := exists_isMinOn_unitSubnorm_feasible hη_pos hne
  exact ⟨hne, by rw [hEq]; exact ENNReal.ofReal_ne_top⟩

/-- **Corollary 2 (Existence of `α_∞⋆`)** (`main.tex:243-248`):
for a fixed error budget `ε > 0` and extension parameter `η > 1`, the sequence `{α_m⋆(ε; η)}`
converges to a finite non-negative real limit `α_∞⋆` as `m → ∞` (both in `ℝ≥0∞` and, via
`ENNReal.toReal`, in `ℝ`). -/
theorem exists_limit_alphaStar {ε η : ℝ} (hε : 0 < ε) (hη : 1 < η) :
    ∃ α_inf : ℝ, 0 ≤ α_inf ∧
      Tendsto (fun m : ℕ ↦ alphaStar m ε η) atTop (𝓝 (ENNReal.ofReal α_inf)) ∧
      Tendsto (fun m : ℕ ↦ (alphaStar m ε η).toReal) atTop (𝓝 α_inf) := by
  have hanti : Antitone (fun m : ℕ ↦ alphaStar m ε η) := alphaStar_antitone ε η
  have htend : Tendsto (fun m : ℕ ↦ alphaStar m ε η) atTop (𝓝 (⨅ m : ℕ, alphaStar m ε η)) :=
    tendsto_atTop_iInf hanti
  obtain ⟨m₀, _, hm₀⟩ := exists_feasible_of_pos hε hη
  have hne_top : (⨅ m : ℕ, alphaStar m ε η) ≠ ⊤ := by
    have hle : (⨅ m : ℕ, alphaStar m ε η) ≤ alphaStar m₀ ε η := iInf_le _ m₀
    exact ne_top_of_le_ne_top (hm₀ m₀ le_rfl).2 hle
  refine ⟨(⨅ m : ℕ, alphaStar m ε η).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
  · rwa [ENNReal.ofReal_toReal hne_top]
  · exact (ENNReal.continuousAt_toReal hne_top).tendsto.comp htend

/-- Sharpness of `ε > 0` in Corollary 2: for `ε = 0` and any `η > 0`, no finite sine series
matches `τ ↦ τ` in `L²([-π/η, π/η])`, so `F_m(0; η) = ∅` and `α_m⋆(0; η) = ∞`. -/
theorem feasibleSet_zero_eq_empty (m : ℕ) {η : ℝ} (hη : 0 < η) :
    feasibleSet m 0 η = ∅ ∧ alphaStar m 0 η = ⊤ := by
  have hempty : feasibleSet m 0 η = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hle0 : l2Error η a ≤ 0 := ha
    have heq0 : l2ErrorSq η a = 0 := by
      have hsq : l2Error η a = 0 := le_antisymm hle0 (l2Error_nonneg η a)
      rw [← l2Error_sq hη a, hsq, zero_pow two_ne_zero]
    set L : ℝ := Real.pi / η
    have hL : 0 < L := div_pos Real.pi_pos hη
    have hzero_Icc : ∀ τ ∈ Set.Icc (-L) L, τ - sineSeries a τ = 0 :=
      eq_zero_on_Icc_of_integral_sq_eq_zero (by linarith) (by fun_prop) heq0
    have hanal : AnalyticOnNhd ℝ (fun τ : ℝ ↦ τ - sineSeries a τ) Set.univ :=
      analyticOnNhd_id.sub (analyticOnNhd_sineSeries a)
    have hev0 : (fun τ : ℝ ↦ τ - sineSeries a τ) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hL) hL) fun τ hτ ↦
        hzero_Icc τ (Set.Ioo_subset_Icc_self hτ)
    have h2pi := hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) hev0 (Set.mem_univ (2 * Real.pi))
    have hper : sineSeries a (2 * Real.pi) = 0 := by
      have := sineSeries_periodic a 0
      simpa using this
    simp only [hper, sub_zero, Pi.zero_apply] at h2pi
    linarith [Real.pi_pos]
  refine ⟨hempty, ?_⟩
  unfold alphaStar
  simp [hempty]

/-- **End-to-end existence of Fourier-LCU block encodings**: for every nonzero `n`-qubit operator
`A`, every error budget `ε > 0`, and every extension factor `η > 1`, there exist `m ≥ 1`,
coefficients `a : Fin m → ℝ`, ancilla count `n_a`, subnormalization `α > 0`, and an
`(n_a + n)`-qubit unitary `U` which is an `(α, n_a, ε)`-block-encoding of `A`. -/
theorem exists_fourierLCU_blockEncoding_of_pos {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A ≠ 0)
    {ε η : ℝ} (hε : 0 < ε) (hη : 1 < η) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (n_a : ℕ) (α : ℝ)
      (U : Matrix.unitaryGroup (Fin (n_a + n) → Bool) ℂ),
      1 ≤ m ∧ 4 * m ≤ 2 ^ n_a ∧
      α = (2 * η / Real.pi) * max ‖hermitianPart A‖ ‖antiHermitianPart A‖ * coeffL1Norm a ∧
      IsBlockEncoding A α n_a ε U := by
  have hη_pos : 0 < η := by linarith
  set scale := max ‖hermitianPart A‖ ‖antiHermitianPart A‖
  have hscale_pos : 0 < scale := by
    have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
    linarith [norm_le_two_mul_max_hermitian_parts A]
  set δ := min (Real.pi / (2 * η)) (ε / ((2 * η / Real.pi) * scale))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨m, a, hm1, happrox⟩ := exists_sineSeries_uniform_approx hη hδ_pos
  have ha_pos : 0 < coeffL1Norm a := by
    by_contra hle
    push Not at hle
    have ha0 : ∀ k : Fin m, a k = 0 := by
      intro k
      have hk : |a k| = 0 := le_antisymm ((abs_le_coeffL1Norm a k).trans hle) (abs_nonneg _)
      exact abs_eq_zero.mp hk
    have hs0 : sineSeries a (Real.pi / η) = 0 := sineSeries_eq_zero_of_forall_zero ha0 _
    have hmem : Real.pi / η ∈ Set.Icc (-(Real.pi / η)) (Real.pi / η) := by
      have hpos : 0 < Real.pi / η := div_pos Real.pi_pos hη_pos
      exact ⟨by linarith, le_rfl⟩
    have herr := happrox (Real.pi / η) hmem
    rw [hs0, sub_zero, abs_of_pos (div_pos Real.pi_pos hη_pos)] at herr
    have hδ_le : δ ≤ Real.pi / (2 * η) := min_le_left _ _
    have hpi_pos : 0 < Real.pi / η := div_pos Real.pi_pos hη_pos
    have hhalf : Real.pi / (2 * η) = (Real.pi / η) / 2 := by ring
    linarith
  set n_a := 4 * m
  have hanc : 4 * m ≤ 2 ^ n_a := le_of_lt (Nat.lt_two_pow_self)
  obtain ⟨U, hU⟩ := exists_fourierLCU_blockEncoding_optimalTau hanc a hη_pos hδ_pos.le ha_pos hA
    happrox
  refine ⟨m, a, n_a, (2 * η / Real.pi) * scale * coeffL1Norm a, U, hm1, hanc, rfl, ?_⟩
  refine hU.mono_eps ?_
  have hδ_le : δ ≤ ε / ((2 * η / Real.pi) * scale) := min_le_right _ _
  have hfac_pos : 0 < (2 * η / Real.pi) * scale := by positivity
  calc (2 * η / Real.pi) * scale * δ
      ≤ (2 * η / Real.pi) * scale * (ε / ((2 * η / Real.pi) * scale)) := by gcongr
    _ = ε := mul_div_cancel₀ ε hfac_pos.ne'

end RegularizedOptimizationAndMainResults

end Papers.arxiv_2601_18024
