module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.CompactCalculus
public import Papers.arxiv_2605_09717.Framework

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Spectral Regularisers, Tikhonov Regularisation, and Landweber Iteration

Formalization of Section 2.2.1–2.2.2 and Appendix B (`\eqref{eq alpha}`) of Gilles Germain,
*The general regularisation scheme applied to conditional density estimation*
(`arXiv:2605.09717v1`, `paper_CDE.tex`), under standard Lean
axioms:

1. **Regularisers and qualification (Definition 2.1)**: `IsRegulariser` on `[0, κ²]`, derived
   operator-norm bounds for `compactFunCalc`, `HasQualification`, interpolation of qualification
   to intermediate exponents `r ∈ (0, ν]`, residual fractional-power norm bounds
   `HasQualification.opNorm_one_sub_comp_rpow_le`, the GRS estimator `grsEstimator`
   (`\eqref{def estimator}`), and the kernel expansion ansatz `grsAnsatz` (`\eqref{eq fGRS}`).
2. **Tikhonov regularisation (Section 2.2.1 and Appendix B)**: `tikhonovFilter`, proof that it is
   a regulariser with `B = D = γ = 1` and qualification `ν ∈ (0, 1]` with `γ_ν = 1`,
   identification with the empirical resolvent, strict global optimality for
   `empObjective + λ * ‖f‖ ^ 2`, and the repaired Representer-Theorem formula (`β = (nV * λ)⁻¹`,
   `α = -λ⁻¹ • (K + (nZ * λ) I)⁻¹ B̂`).
3. **Landweber iteration (Section 2.2.2)**: `landweberReg`, proof that it is a regulariser with
   `B = κ⁻²`, `D = γ = 1` and infinite qualification (for uniformly positive step sizes
   `0 < δ_min ≤ δ_i ≤ κ⁻²`), operator gradient-descent recursion `landweberIterate`, repaired
   coefficient recurrence (`β^{(t)} = nV⁻¹ ∑ δ_i`), and empirical/population bias decay `t^(-ν)`.

## Main declarations

* `Papers.arxiv_2605_09717.IsRegulariser`, `Papers.arxiv_2605_09717.HasQualification`,
  `Papers.arxiv_2605_09717.HasQualification.mono_exponent`,
  `Papers.arxiv_2605_09717.HasQualification.opNorm_one_sub_comp_rpow_le`,
  `Papers.arxiv_2605_09717.grsEstimator`, `Papers.arxiv_2605_09717.grsAnsatz`.
* `Papers.arxiv_2605_09717.tikhonovFilter`, `Papers.arxiv_2605_09717.isRegulariser_tikhonov`,
  `Papers.arxiv_2605_09717.hasQualification_tikhonov`,
  `Papers.arxiv_2605_09717.not_hasQualification_tikhonov_of_one_lt`,
  `Papers.arxiv_2605_09717.grsEstimator_tikhonov_eq_empiricalResolvent`,
  `Papers.arxiv_2605_09717.grsEstimator_tikhonov_isLeast`,
  `Papers.arxiv_2605_09717.grsEstimator_tikhonov_eq_grsAnsatz`.
* `Papers.arxiv_2605_09717.landweberReg`, `Papers.arxiv_2605_09717.isRegulariser_landweber`,
  `Papers.arxiv_2605_09717.landweber_qualification_t`,
  `Papers.arxiv_2605_09717.hasQualification_landweber`,
  `Papers.arxiv_2605_09717.landweberIterate`,
  `Papers.arxiv_2605_09717.landweberIterate_eq`,
  `Papers.arxiv_2605_09717.landweberAlpha`, `Papers.arxiv_2605_09717.landweberBeta`,
  `Papers.arxiv_2605_09717.landweberIterate_eq_grsAnsatz`,
  `Papers.arxiv_2605_09717.norm_one_sub_landweber_empiricalCovOp_apply_rpow_le`,
  `Papers.arxiv_2605_09717.norm_one_sub_landweber_integralOpL2_apply_rpow_le`.

## Source correspondence

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Section 2.2.1–2.2.2 and Appendix B.

## Formalization Notes

* Definition 2.1 (line 459) writes strict inequalities `< D`, `< B / λ`, and `< γ` for suprema
  over `0 < σ ≤ κ²`; with `B = D = γ = 1` (Tikhonov, line 526) or `B = κ⁻², D = γ = 1`
  (Landweber, lines 555–556), the suprema equal `1` or `1 / λ` and strict `<` fails.
  `IsRegulariser` uses the repaired non-strict inequalities `≤` on `[0, κ²]` (counterexample
  `erratum_def21_strict_inequalities` in `Errata.lean`).
* `\eqref{eq alpha}` (lines 531–536, Appendix B lines 1327–1335) omits the factor `2` in the
  gradient of `λ ‖f‖ ^ 2`, yielding `(L̂ + (λ/2) I)⁻¹ b̂` instead of `(L̂ + λ I)⁻¹ b̂`.
* Section 2.2.2 (lines 555–556) allows `δ_i = 0` and omits the dependence on `κ²` and `δ_min`
  in `γ_ν`; for `δ_i ∈ [δ_min, κ⁻²]` (`0 < δ_min`), `HasQualification` holds for every `ν > 0`
  with constant `max ((κ ^ 2) ^ ν) ((2 * ν / (e * δ_min)) ^ ν)`.
* Section 2.2.2 (lines 570–575) has a sign error `-2 / n` in `β^{(t)}` and a factor-of-2 mismatch
  with `f̂_t = (I - L̂ g_t(L̂)) f_0 + g_t(L̂) b̂`.
* Section 2.2.2 (line 568) writes `‖(I - L̂ g_t(L̂)) L^ν u‖_Z ≤ ‖u‖_Z γ_ν t^(-ν)` for the
  empirical operator `L̂` applied to `L^ν u`; the bound holds for `(I - L g_t(L)) L^ν u` in
  `L²(Z)` (and for `(I - L̂ g_t(L̂)) L̂^ν u` in `H`), for `0 < t`.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Regularisers, Qualification, and GRS Estimator -/

section RegulariserDef

/-- A family of filter functions `g : ℝ → ℝ → ℝ` (`g_λ(σ)`) is a **regulariser** on `[0, κ²]`
with constants `B, D, γ > 0` (repaired Definition 2.1, `paper_CDE.tex` line 459; see
`erratum_def21_strict_inequalities` and `README.md#formalization-notes` item #7) if for every
`λ ∈ (0, κ²]` and
`σ ∈ [0, κ²]`, `|σ * g λ σ| ≤ D`, `|g λ σ| ≤ B / λ`, and `|1 - σ * g λ σ| ≤ γ`. -/
def IsRegulariser (κ : ℝ) (g : ℝ → ℝ → ℝ) (B D γ : ℝ) : Prop :=
  0 < B ∧ 0 < D ∧ 0 < γ ∧
    ∀ lam ∈ Set.Ioc 0 (κ ^ 2), ∀ σ ∈ Set.Icc 0 (κ ^ 2),
      |σ * g lam σ| ≤ D ∧ |g lam σ| ≤ B / lam ∧ |1 - σ * g lam σ| ≤ γ

/-- Unfolding equivalence for `IsRegulariser`. -/
@[simp, grind =]
theorem isRegulariser_iff (κ : ℝ) (g : ℝ → ℝ → ℝ) (B D γ : ℝ) :
    IsRegulariser κ g B D γ ↔
      0 < B ∧ 0 < D ∧ 0 < γ ∧
        ∀ lam ∈ Set.Ioc 0 (κ ^ 2), ∀ σ ∈ Set.Icc 0 (κ ^ 2),
          |σ * g lam σ| ≤ D ∧ |g lam σ| ≤ B / lam ∧ |1 - σ * g lam σ| ≤ γ :=
  Iff.rfl

/-- Uniform eigenvalue bound for `g lam` on a nonnegative operator `A` with `‖A‖ ≤ κ ^ 2`
derived from `IsRegulariser`. -/
theorem IsRegulariser.filter_bound_on_eigenvalues {κ : ℝ} {g : ℝ → ℝ → ℝ} {B D γ : ℝ}
    (hreg : IsRegulariser κ g B D γ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} (hA : 0 ≤ A) (hAM : ‖A‖ ≤ κ ^ 2) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 (κ ^ 2)) :
    ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ H) μ → |g lam μ| ≤ C := by
  rw [isRegulariser_iff] at hreg
  exact ContinuousLinearMap.exists_bound_on_eigenvalues_of_nonneg hA hAM (C := B / lam)
    fun σ hσ ↦ (hreg.2.2.2 lam hlam σ hσ).2.1

/-- Uniform eigenvalue bound for the residual `σ ↦ 1 - σ * g lam σ` on a nonnegative operator `A`
with `‖A‖ ≤ κ ^ 2` derived from `IsRegulariser`. -/
theorem IsRegulariser.residual_bound_on_eigenvalues {κ : ℝ} {g : ℝ → ℝ → ℝ} {B D γ : ℝ}
    (hreg : IsRegulariser κ g B D γ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} (hA : 0 ≤ A) (hAM : ‖A‖ ≤ κ ^ 2) {lam : ℝ}
    (hlam : lam ∈ Set.Ioc 0 (κ ^ 2)) :
    ∃ C : ℝ, ∀ μ : ℝ,
      Module.End.HasEigenvalue (A : Module.End ℝ H) μ → |1 - μ * g lam μ| ≤ C := by
  rw [isRegulariser_iff] at hreg
  exact ContinuousLinearMap.exists_bound_on_eigenvalues_of_nonneg hA hAM (C := γ)
    fun σ hσ ↦ (hreg.2.2.2 lam hlam σ hσ).2.2

/-- Operator norm bound `‖g_λ(A)‖ ≤ B / λ` from `IsRegulariser`. -/
theorem IsRegulariser.opNorm_compactFunCalc_le {κ : ℝ} {g : ℝ → ℝ → ℝ} {B D γ : ℝ}
    (hreg : IsRegulariser κ g B D γ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hA : 0 ≤ A) (hAM : ‖A‖ ≤ κ ^ 2) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 (κ ^ 2))
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ H) μ →
        |g lam μ| ≤ C :=
      hreg.filter_bound_on_eigenvalues hA hAM hlam) :
    ‖compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd‖ ≤ B / lam := by
  rw [isRegulariser_iff] at hreg
  exact ContinuousLinearMap.opNorm_compactFunCalc_le_of_nonneg hAc hA hAM
    (div_nonneg hreg.1.le hlam.1.le) (fun σ hσ ↦ (hreg.2.2.2 lam hlam σ hσ).2.1) hbd

/-- Operator norm bound `‖A ∘ g_λ(A)‖ ≤ D` from `IsRegulariser`. -/
theorem IsRegulariser.opNorm_comp_compactFunCalc_le {κ : ℝ} {g : ℝ → ℝ → ℝ} {B D γ : ℝ}
    (hreg : IsRegulariser κ g B D γ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hA : 0 ≤ A) (hAM : ‖A‖ ≤ κ ^ 2) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 (κ ^ 2))
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ H) μ →
        |g lam μ| ≤ C :=
      hreg.filter_bound_on_eigenvalues hA hAM hlam) :
    ‖A.comp (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)‖ ≤ D := by
  rw [isRegulariser_iff] at hreg
  have hD : 0 ≤ D := hreg.2.1.le
  calc ‖A.comp (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)‖
      = ‖(compactFunCalc A hAc hA.isSelfAdjoint id _).comp
          (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)‖ := by
        rw [ContinuousLinearMap.compactFunCalc_id hAc hA.isSelfAdjoint]
    _ = ‖compactFunCalc A hAc hA.isSelfAdjoint (fun σ ↦ id σ * g lam σ) _‖ := by
        rw [ContinuousLinearMap.compactFunCalc_comp hAc hA.isSelfAdjoint]
    _ ≤ D := ContinuousLinearMap.opNorm_compactFunCalc_le_of_nonneg hAc hA hAM hD
        (fun σ hσ ↦ (hreg.2.2.2 lam hlam σ hσ).1) _

/-- Half-step interpolation norm bound `‖√A ∘ g_λ(A)‖ ≤ √(D * B / λ)` from `IsRegulariser`. -/
theorem IsRegulariser.opNorm_cfcSqrt_comp_compactFunCalc_le {κ : ℝ} {g : ℝ → ℝ → ℝ}
    {B D γ : ℝ} (hreg : IsRegulariser κ g B D γ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hA : 0 ≤ A) (hAM : ‖A‖ ≤ κ ^ 2) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 (κ ^ 2))
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ H) μ →
        |g lam μ| ≤ C :=
      hreg.filter_bound_on_eigenvalues hA hAM hlam) :
    ‖(CFC.sqrt A).comp (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)‖ ≤
      Real.sqrt (D * B / lam) := by
  have hreg' := hreg
  rw [isRegulariser_iff] at hreg'
  have h1 := ContinuousLinearMap.opNorm_cfcSqrt_comp_compactFunCalc_le hAc hA hbd hreg'.2.1.le
    (div_nonneg hreg'.1.le hlam.1.le)
    (hreg.opNorm_comp_compactFunCalc_le hAc hA hAM hlam hbd)
    (hreg.opNorm_compactFunCalc_le hAc hA hAM hlam hbd)
  rwa [mul_div_assoc'] at h1

/-- Residual operator norm bound `‖I - A ∘ g_λ(A)‖ ≤ γ` from `IsRegulariser`. -/
theorem IsRegulariser.opNorm_one_sub_comp_compactFunCalc_le {κ : ℝ} {g : ℝ → ℝ → ℝ}
    {B D γ : ℝ} (hreg : IsRegulariser κ g B D γ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hA : 0 ≤ A) (hAM : ‖A‖ ≤ κ ^ 2) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 (κ ^ 2))
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ H) μ →
        |g lam μ| ≤ C :=
      hreg.filter_bound_on_eigenvalues hA hAM hlam) :
    ‖(1 : H →L[ℝ] H) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)‖ ≤ γ := by
  have hreg' := hreg
  rw [isRegulariser_iff] at hreg'
  calc ‖(1 : H →L[ℝ] H) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)‖
      = ‖compactFunCalc A hAc hA.isSelfAdjoint (fun _ ↦ (1 : ℝ)) _ -
          (compactFunCalc A hAc hA.isSelfAdjoint id _).comp
            (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)‖ := by
        rw [ContinuousLinearMap.compactFunCalc_one hAc hA.isSelfAdjoint,
          ContinuousLinearMap.compactFunCalc_id hAc hA.isSelfAdjoint]
    _ = ‖compactFunCalc A hAc hA.isSelfAdjoint (fun σ ↦ 1 - id σ * g lam σ) _‖ := by
        rw [ContinuousLinearMap.compactFunCalc_comp hAc hA.isSelfAdjoint,
          ContinuousLinearMap.compactFunCalc_sub hAc hA.isSelfAdjoint]
    _ ≤ γ := ContinuousLinearMap.opNorm_compactFunCalc_le_of_nonneg hAc hA hAM hreg'.2.2.1.le
        (fun σ hσ ↦ (hreg'.2.2.2 lam hlam σ hσ).2.2) _

/-- A filter family `g` has **qualification at least `ν > 0`** with constant `γν > 0` on
`(0, κ²]` if `|1 - σ * g lam σ| * σ ^ ν ≤ γν * lam ^ ν` for all `lam ∈ (0, κ²)` and
`σ ∈ (0, κ²]`. -/
def HasQualification (κ : ℝ) (g : ℝ → ℝ → ℝ) (ν γν : ℝ) : Prop :=
  0 < ν ∧ 0 < γν ∧
    ∀ lam ∈ Set.Ioo 0 (κ ^ 2), ∀ σ ∈ Set.Ioc 0 (κ ^ 2),
      |1 - σ * g lam σ| * σ ^ ν ≤ γν * lam ^ ν

/-- Unfolding equivalence for `HasQualification`. -/
@[simp, grind =]
theorem hasQualification_iff (κ : ℝ) (g : ℝ → ℝ → ℝ) (ν γν : ℝ) :
    HasQualification κ g ν γν ↔
      0 < ν ∧ 0 < γν ∧
        ∀ lam ∈ Set.Ioo 0 (κ ^ 2), ∀ σ ∈ Set.Ioc 0 (κ ^ 2),
          |1 - σ * g lam σ| * σ ^ ν ≤ γν * lam ^ ν :=
  Iff.rfl

/-- **Qualification interpolation**: if `g` is a regulariser with residual bound `γ` and has
qualification `ν` with constant `γν`, then `g` also satisfies the qualification inequality for
every intermediate exponent `r ∈ (0, ν]` with constant `γ ^ (1 - r / ν) * γν ^ (r / ν)`. -/
theorem HasQualification.mono_exponent {κ : ℝ} {g : ℝ → ℝ → ℝ} {B D γ ν γν : ℝ}
    (hreg : IsRegulariser κ g B D γ) (hqual : HasQualification κ g ν γν)
    {r : ℝ} (hr0 : 0 < r) (hrν : r ≤ ν) :
    HasQualification κ g r (γ ^ (1 - r / ν) * γν ^ (r / ν)) := by
  rw [isRegulariser_iff] at hreg
  rw [hasQualification_iff] at hqual ⊢
  rcases hreg with ⟨_, _, hγ, hreg_bd⟩
  rcases hqual with ⟨hν, hγν, hqual_bd⟩
  have hθ0 : 0 < r / ν := div_pos hr0 hν
  have hθ1 : r / ν ≤ 1 := (div_le_one hν).mpr hrν
  have h1θ : 0 ≤ 1 - r / ν := sub_nonneg.mpr hθ1
  refine ⟨hr0, mul_pos (Real.rpow_pos_of_pos hγ _) (Real.rpow_pos_of_pos hγν _), ?_⟩
  intro lam hlam σ hσ
  have hgam : |1 - σ * g lam σ| ≤ γ :=
    (hreg_bd lam ⟨hlam.1, hlam.2.le⟩ σ ⟨hσ.1.le, hσ.2⟩).2.2
  have hq : |1 - σ * g lam σ| * σ ^ ν ≤ γν * lam ^ ν := hqual_bd lam hlam σ hσ
  have hres_nn : 0 ≤ |1 - σ * g lam σ| := abs_nonneg _
  have hsplit : |1 - σ * g lam σ| * σ ^ r =
      |1 - σ * g lam σ| ^ (1 - r / ν) * (|1 - σ * g lam σ| * σ ^ ν) ^ (r / ν) := by
    rw [Real.mul_rpow hres_nn (Real.rpow_nonneg hσ.1.le ν), ← mul_assoc,
      ← Real.rpow_add' hres_nn (by linarith : (1 - r / ν) + r / ν ≠ 0), sub_add_cancel,
      Real.rpow_one, ← Real.rpow_mul hσ.1.le, mul_div_cancel₀ r hν.ne']
  have h1 : |1 - σ * g lam σ| ^ (1 - r / ν) ≤ γ ^ (1 - r / ν) :=
    Real.rpow_le_rpow hres_nn hgam h1θ
  have h2 : (|1 - σ * g lam σ| * σ ^ ν) ^ (r / ν) ≤ (γν * lam ^ ν) ^ (r / ν) :=
    Real.rpow_le_rpow (mul_nonneg hres_nn (Real.rpow_nonneg hσ.1.le ν)) hq hθ0.le
  have hrhs : (γν * lam ^ ν) ^ (r / ν) = γν ^ (r / ν) * lam ^ r := by
    rw [Real.mul_rpow hγν.le (Real.rpow_nonneg hlam.1.le ν), ← Real.rpow_mul hlam.1.le,
      mul_div_cancel₀ r hν.ne']
  calc |1 - σ * g lam σ| * σ ^ r
      = |1 - σ * g lam σ| ^ (1 - r / ν) * (|1 - σ * g lam σ| * σ ^ ν) ^ (r / ν) := hsplit
    _ ≤ γ ^ (1 - r / ν) * (γν * lam ^ ν) ^ (r / ν) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (mul_nonneg hres_nn (Real.rpow_nonneg hσ.1.le ν)) _)
          (Real.rpow_nonneg hγ.le _)
    _ = γ ^ (1 - r / ν) * γν ^ (r / ν) * lam ^ r := by rw [hrhs]; ring

/-- At `σ = 0`, `|1 - 0 * g lam 0| * 0 ^ r ≤ C * (max lam 0) ^ r` whenever `0 ≤ r` and `1 ≤ C`.
-/
theorem residual_rpow_le_at_zero {g : ℝ → ℝ → ℝ} {lam C r : ℝ} (hr : 0 ≤ r) (hC : 1 ≤ C) :
    |1 - 0 * g lam 0| * (0 : ℝ) ^ r ≤ C * (max lam 0) ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr0
  · simp [hC]
  · simp [Real.zero_rpow hr0.ne', mul_nonneg (le_trans zero_le_one hC)
      (Real.rpow_nonneg (le_max_right lam 0) r)]

/-- Qualification residual operator-norm bound: if `g` has qualification `ν` with constant `γν`,
`0 ≤ A`, `‖A‖ ≤ κ ^ 2`, and `lam ∈ (0, κ²)`, then
`‖(1 - A ∘ g_λ(A)) ∘ A ^ ν‖ ≤ γν * lam ^ ν`. -/
theorem HasQualification.opNorm_one_sub_comp_rpow_le {κ : ℝ} {g : ℝ → ℝ → ℝ} {ν γν : ℝ}
    (hqual : HasQualification κ g ν γν) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hA : 0 ≤ A) (hAM : ‖A‖ ≤ κ ^ 2) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (κ ^ 2))
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ H) μ →
      |g lam μ| ≤ C) :
    ‖((1 : H →L[ℝ] H) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)).comp
        (A ^ ν)‖ ≤ γν * lam ^ ν := by
  rw [hasQualification_iff] at hqual
  rcases hqual with ⟨hν, hγν, hqual_bd⟩
  have hbound : ∀ σ ∈ Set.Icc 0 (κ ^ 2), |(1 - id σ * g lam σ) * σ ^ ν| ≤ γν * lam ^ ν := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with rfl | hσ0
    · simp only [id_eq, zero_mul, sub_zero, one_mul, Real.zero_rpow hν.ne', abs_zero]
      exact mul_nonneg hγν.le (Real.rpow_nonneg hlam.1.le ν)
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hσ0.le ν)]
      exact hqual_bd lam hlam σ ⟨hσ0, hσ.2⟩
  calc ‖((1 : H →L[ℝ] H) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)).comp
          (A ^ ν)‖
      = ‖(compactFunCalc A hAc hA.isSelfAdjoint (fun _ ↦ (1 : ℝ)) _ -
            (compactFunCalc A hAc hA.isSelfAdjoint id _).comp
              (compactFunCalc A hAc hA.isSelfAdjoint (g lam) hbd)).comp
          (compactFunCalc A hAc hA.isSelfAdjoint (fun σ ↦ σ ^ ν) _)‖ := by
        rw [ContinuousLinearMap.compactFunCalc_one hAc hA.isSelfAdjoint,
          ContinuousLinearMap.compactFunCalc_id hAc hA.isSelfAdjoint,
          ContinuousLinearMap.compactFunCalc_rpow hAc hA hν]
    _ = ‖compactFunCalc A hAc hA.isSelfAdjoint
          (fun σ ↦ (1 - id σ * g lam σ) * σ ^ ν) _‖ := by
        rw [ContinuousLinearMap.compactFunCalc_comp hAc hA.isSelfAdjoint,
          ContinuousLinearMap.compactFunCalc_sub hAc hA.isSelfAdjoint,
          ContinuousLinearMap.compactFunCalc_comp hAc hA.isSelfAdjoint]
    _ ≤ γν * lam ^ ν := ContinuousLinearMap.opNorm_compactFunCalc_le_of_nonneg hAc hA hAM
        (mul_nonneg hγν.le (Real.rpow_nonneg hlam.1.le ν)) hbound _

end RegulariserDef

section GRSEstimator

variable {𝒱 𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H 𝒵 ℝ]

variable (H) in
/-- **GRS estimator (`\eqref{def estimator}`)**: `f̂_λ = g_λ(L̂) b̂`. -/
def grsEstimator (g : ℝ → ℝ → ℝ) (lam : ℝ) (ℓ : 𝒱 → H) {nZ nV : ℕ}
    (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ,
      Module.End.HasEigenvalue (RKHS.empiricalCovOp H zSample : Module.End ℝ H) μ →
        |g lam μ| ≤ C) : H :=
  compactFunCalc (RKHS.empiricalCovOp H zSample) (RKHS.isCompactOperator_empiricalCovOp H zSample)
    (RKHS.isSelfAdjoint_empiricalCovOp H zSample) (g lam) hbd (empRHS ℓ vSample)

/-- Unfolding formula for `grsEstimator`. -/
theorem grsEstimator_def (g : ℝ → ℝ → ℝ) (lam : ℝ) (ℓ : 𝒱 → H) {nZ nV : ℕ}
    (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ,
      Module.End.HasEigenvalue (RKHS.empiricalCovOp H zSample : Module.End ℝ H) μ →
        |g lam μ| ≤ C) :
    grsEstimator H g lam ℓ zSample vSample hbd =
      compactFunCalc (RKHS.empiricalCovOp H zSample)
        (RKHS.isCompactOperator_empiricalCovOp H zSample)
        (RKHS.isSelfAdjoint_empiricalCovOp H zSample) (g lam) hbd (empRHS ℓ vSample) := by rfl

variable (H) in
/-- Kernel expansion ansatz (`\eqref{eq fGRS}`):
`f₀ + ∑ i, α i • k(·, z_i) + β * nV • b̂`. -/
def grsAnsatz (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱)
    (f₀ : H) (α : Fin nZ → ℝ) (β : ℝ) : H :=
  f₀ + (∑ i : Fin nZ, α i • RKHS.scalarKerVec H (zSample i)) +
    (β * (nV : ℝ)) • empRHS ℓ vSample

/-- Unfolding formula for `grsAnsatz`. -/
theorem grsAnsatz_def (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱)
    (f₀ : H) (α : Fin nZ → ℝ) (β : ℝ) :
    grsAnsatz H ℓ zSample vSample f₀ α β =
      f₀ + (∑ i : Fin nZ, α i • RKHS.scalarKerVec H (zSample i)) +
        (β * (nV : ℝ)) • empRHS ℓ vSample := by rfl

/-- Pointwise evaluation of `grsAnsatz`. -/
@[simp, grind =]
theorem grsAnsatz_apply (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱)
    (f₀ : H) (α : Fin nZ → ℝ) (β : ℝ) (z : 𝒵) :
    grsAnsatz H ℓ zSample vSample f₀ α β z =
      f₀ z + (∑ i : Fin nZ, α i * RKHS.scalarKernel H z (zSample i)) +
        (β * (nV : ℝ)) * empRHS ℓ vSample z := by
  rw [grsAnsatz_def, RKHS.coe_add, Pi.add_apply, RKHS.coe_add, Pi.add_apply, RKHS.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  congr 1
  rw [← RKHS.eval_apply (H := H) z, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, RKHS.eval_apply, smul_eq_mul, RKHS.scalarKerVec_apply]

end GRSEstimator

/-! ### 2. Tikhonov Regularisation -/

section Tikhonov

/-- Tikhonov filter function `g_λ(σ) = (σ + λ)⁻¹` (Section 2.2.1). -/
def tikhonovFilter (lam σ : ℝ) : ℝ := (σ + lam)⁻¹

/-- Unapplied unfolding formula for `tikhonovFilter`. -/
theorem tikhonovFilter_def (lam : ℝ) : tikhonovFilter lam = fun σ ↦ (σ + lam)⁻¹ := by rfl

/-- Pointwise evaluation of `tikhonovFilter`. -/
@[simp, grind =]
theorem tikhonovFilter_apply (lam σ : ℝ) : tikhonovFilter lam σ = (σ + lam)⁻¹ := by rfl

/-- The Tikhonov filter is a regulariser on `[0, κ²]` with `B = D = γ = 1`. -/
theorem isRegulariser_tikhonov (κ : ℝ) : IsRegulariser κ tikhonovFilter 1 1 1 := by
  rw [isRegulariser_iff]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun lam hlam σ hσ ↦ ?_⟩
  have hlam0 : 0 < lam := hlam.1
  have hσ0 : 0 ≤ σ := hσ.1
  have hpos : 0 < σ + lam := add_pos_of_nonneg_of_pos hσ0 hlam0
  refine ⟨?_, ?_, ?_⟩
  · rw [tikhonovFilter_apply, abs_of_nonneg (mul_nonneg hσ0 (inv_nonneg.mpr hpos.le)),
      ← div_eq_mul_inv, div_le_one hpos]
    linarith
  · rw [tikhonovFilter_apply, abs_of_pos (inv_pos.mpr hpos), one_div]
    exact inv_anti₀ hlam0 (by linarith)
  · have heq : 1 - σ * (σ + lam)⁻¹ = lam / (σ + lam) := by
      field_simp
      ring
    rw [tikhonovFilter_apply, heq, abs_of_nonneg (div_nonneg hlam0.le hpos.le), div_le_one hpos]
    linarith

/-- The Tikhonov filter has qualification `ν` with constant `γ_ν = 1` for every `ν ∈ (0, 1]`. -/
theorem hasQualification_tikhonov (κ : ℝ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    HasQualification κ tikhonovFilter ν 1 := by
  rw [hasQualification_iff]
  refine ⟨hν0, zero_lt_one, fun lam hlam σ hσ ↦ ?_⟩
  have hlam0 : 0 < lam := hlam.1
  have hσ0 : 0 < σ := hσ.1
  have hpos : 0 < σ + lam := add_pos hσ0 hlam0
  have heq : 1 - σ * tikhonovFilter lam σ = lam / (σ + lam) := by
    rw [tikhonovFilter_apply]
    field_simp
    ring
  rw [heq, abs_of_nonneg (div_nonneg hlam0.le hpos.le), one_mul]
  have h1 : (σ / (σ + lam)) ^ ν ≤ 1 :=
    Real.rpow_le_one (div_nonneg hσ0.le hpos.le) ((div_le_one hpos).mpr (by linarith)) hν0.le
  have h2 : (lam / (σ + lam)) ^ (1 - ν) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hlam0.le hpos.le) ((div_le_one hpos).mpr (by linarith))
      (sub_nonneg.mpr hν1)
  have hmul : (σ / (σ + lam)) ^ ν * (lam / (σ + lam)) ^ (1 - ν) ≤ 1 := by
    nlinarith [Real.rpow_nonneg (div_nonneg hσ0.le hpos.le) ν,
      Real.rpow_nonneg (div_nonneg hlam0.le hpos.le) (1 - ν)]
  have hpow : (lam / (σ + lam)) * σ ^ ν =
      ((σ / (σ + lam)) ^ ν * (lam / (σ + lam)) ^ (1 - ν)) * lam ^ ν := by
    rw [Real.div_rpow hσ0.le hpos.le, Real.div_rpow hlam0.le hpos.le]
    have hsum : (σ + lam) ^ ν * (σ + lam) ^ (1 - ν) = σ + lam := by
      rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    have hlam_sum : lam ^ (1 - ν) * lam ^ ν = lam := by
      rw [← Real.rpow_add hlam0, sub_add_cancel, Real.rpow_one]
    calc (lam / (σ + lam)) * σ ^ ν
        = (lam ^ (1 - ν) * lam ^ ν) * σ ^ ν / ((σ + lam) ^ ν * (σ + lam) ^ (1 - ν)) := by
            rw [hsum, hlam_sum]; ring
      _ = (σ ^ ν / (σ + lam) ^ ν * (lam ^ (1 - ν) / (σ + lam) ^ (1 - ν))) * lam ^ ν := by
            ring
  rw [hpow]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hlam0.le ν) hmul

/-- Optimality of Tikhonov qualification `ν = 1`: for any `κ > 0`, `ν > 1`, and `γ_ν : ℝ`,
`tikhonovFilter` does not have qualification `ν` with constant `γ_ν` on `(0, κ²]`. -/
theorem not_hasQualification_tikhonov_of_one_lt {κ ν : ℝ} (hκ : 0 < κ) (hν : 1 < ν) (γν : ℝ) :
    ¬ HasQualification κ tikhonovFilter ν γν := by
  intro hq
  rw [hasQualification_iff] at hq
  rcases hq with ⟨_, hγν, hbd⟩
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  let c : ℝ := (κ ^ 2) ^ ν / (4 * κ ^ 2 * γν)
  have hc_pos : 0 < c := by positivity
  let lam : ℝ := min (κ ^ 2 / 2) (c ^ (1 / (ν - 1)))
  have hlam_pos : 0 < lam := lt_min (by positivity) (Real.rpow_pos_of_pos hc_pos _)
  have hlam_lt : lam < κ ^ 2 := (min_le_left _ _).trans_lt (by linarith)
  have hσ_mem : κ ^ 2 ∈ Set.Ioc 0 (κ ^ 2) := ⟨hκ2, le_rfl⟩
  have hq_inst := hbd lam ⟨hlam_pos, hlam_lt⟩ (κ ^ 2) hσ_mem
  have heq : 1 - κ ^ 2 * tikhonovFilter lam (κ ^ 2) = lam / (κ ^ 2 + lam) := by
    rw [tikhonovFilter_apply]
    have hne : κ ^ 2 + lam ≠ 0 := (add_pos hκ2 hlam_pos).ne'
    field_simp [hne]
    ring
  rw [heq, abs_of_nonneg (div_nonneg hlam_pos.le (add_pos hκ2 hlam_pos).le)] at hq_inst
  have hden : κ ^ 2 + lam ≤ 2 * κ ^ 2 := by linarith
  have hleft : lam * (κ ^ 2) ^ ν / (2 * κ ^ 2) ≤ lam / (κ ^ 2 + lam) * (κ ^ 2) ^ ν := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (add_pos hκ2 hlam_pos) hden
  have hcomb : lam * ((κ ^ 2) ^ ν / (2 * κ ^ 2)) ≤ γν * lam ^ ν := by
    calc lam * ((κ ^ 2) ^ ν / (2 * κ ^ 2)) = lam * (κ ^ 2) ^ ν / (2 * κ ^ 2) := by ring
      _ ≤ lam / (κ ^ 2 + lam) * (κ ^ 2) ^ ν := hleft
      _ ≤ γν * lam ^ ν := hq_inst
  have hdiv_lam : (κ ^ 2) ^ ν / (2 * κ ^ 2 * γν) ≤ lam ^ (ν - 1) := by
    have hmul_pow : lam * lam ^ (ν - 1) = lam ^ ν := by
      nth_rw 1 [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam_pos, add_sub_cancel]
    have hmul_le : lam * ((κ ^ 2) ^ ν / (2 * κ ^ 2 * γν)) ≤ lam * lam ^ (ν - 1) := by
      calc lam * ((κ ^ 2) ^ ν / (2 * κ ^ 2 * γν)) =
            (lam * ((κ ^ 2) ^ ν / (2 * κ ^ 2))) / γν := by ring
        _ ≤ (γν * lam ^ ν) / γν := div_le_div_of_nonneg_right hcomb hγν.le
        _ = lam ^ ν := by field_simp [hγν.ne']
        _ = lam * lam ^ (ν - 1) := hmul_pow.symm
    exact le_of_mul_le_mul_left hmul_le hlam_pos
  have hlam_rpow : lam ^ (ν - 1) ≤ c := by
    have hle_c : lam ≤ c ^ (1 / (ν - 1)) := min_le_right _ _
    have h1 : lam ^ (ν - 1) ≤ (c ^ (1 / (ν - 1))) ^ (ν - 1) :=
      Real.rpow_le_rpow hlam_pos.le hle_c (sub_nonneg.mpr hν.le)
    have h2 : (c ^ (1 / (ν - 1))) ^ (ν - 1) = c := by
      rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel (sub_ne_zero.mpr hν.ne'), Real.rpow_one]
    exact h1.trans_eq h2
  have hc_lt : c < (κ ^ 2) ^ ν / (2 * κ ^ 2 * γν) := by
    have hnum_pos : 0 < (κ ^ 2) ^ ν := Real.rpow_pos_of_pos hκ2 ν
    dsimp only [c]
    have hden_lt : 2 * κ ^ 2 * γν < 4 * κ ^ 2 * γν := by
      have hp : 0 < κ ^ 2 * γν := mul_pos hκ2 hγν
      linarith
    exact div_lt_div_of_pos_left hnum_pos (by positivity) hden_lt
  linarith

variable {𝒱 𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H 𝒵 ℝ]

/-- Uniform eigenvalue bound for the Tikhonov filter `tikhonovFilter lam` on `empiricalCovOp`. -/
theorem tikhonovFilter_bound_on_eigenvalues {nZ : ℕ} (zSample : Fin nZ → 𝒵)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ μ : ℝ,
      Module.End.HasEigenvalue (RKHS.empiricalCovOp H zSample : Module.End ℝ H) μ →
        |tikhonovFilter lam μ| ≤ C :=
  exists_bound_on_eigenvalues_of_nonneg (RKHS.nonneg_empiricalCovOp H zSample)
    (le_refl ‖RKHS.empiricalCovOp H zSample‖) (C := lam⁻¹) fun σ hσ ↦ by
      have hpos : 0 < σ + lam := by linarith [hσ.1]
      rw [tikhonovFilter_apply, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_anti₀ hlam (by linarith [hσ.1])

/-- The Tikhonov GRS estimator equals
`(RKHS.empiricalResolvent H zSample hlam).symm (empRHS ℓ vSample)`. -/
theorem grsEstimator_tikhonov_eq_empiricalResolvent (ℓ : 𝒱 → H) {nZ nV : ℕ}
    (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱) {lam : ℝ} (hlam : 0 < lam) :
    grsEstimator H tikhonovFilter lam ℓ zSample vSample
        (tikhonovFilter_bound_on_eigenvalues zSample hlam) =
      (RKHS.empiricalResolvent H zSample hlam).symm (empRHS ℓ vSample) := by
  rw [grsEstimator_def]
  have hop := compactFunCalc_tikhonov (RKHS.isCompactOperator_empiricalCovOp H zSample)
    (RKHS.nonneg_empiricalCovOp H zSample) hlam
  have heq : compactFunCalc (RKHS.empiricalCovOp H zSample)
      (RKHS.isCompactOperator_empiricalCovOp H zSample)
      (RKHS.isSelfAdjoint_empiricalCovOp H zSample) (tikhonovFilter lam)
      (tikhonovFilter_bound_on_eigenvalues zSample hlam) =
      compactFunCalc (RKHS.empiricalCovOp H zSample)
        (RKHS.isCompactOperator_empiricalCovOp H zSample)
        (RKHS.isSelfAdjoint_empiricalCovOp H zSample) (fun σ ↦ (σ + lam)⁻¹)
        (exists_bound_on_eigenvalues_of_nonneg (RKHS.nonneg_empiricalCovOp H zSample)
          (le_refl ‖RKHS.empiricalCovOp H zSample‖) (C := lam⁻¹) fun σ hσ ↦ by
            have hpos : 0 < σ + lam := by linarith [hσ.1]
            rw [abs_of_pos (inv_pos.mpr hpos)]
            exact inv_anti₀ hlam (by linarith [hσ.1])) :=
    compactFunCalc_congr _ _ _ _ fun _ _ ↦ rfl
  rw [heq, hop]
  apply (RKHS.empiricalResolvent H zSample hlam).injective
  rw [ContinuousLinearEquiv.coe_coe,
    (RKHS.empiricalResolvent H zSample hlam).apply_symm_apply, RKHS.empiricalResolvent_apply,
    ← posAddSmulEquiv_apply (RKHS.empiricalCovOp H zSample)
      (nonneg_iff_isPositive.mp (RKHS.nonneg_empiricalCovOp H zSample)) hlam]
  exact (posAddSmulEquiv (RKHS.empiricalCovOp H zSample)
    (nonneg_iff_isPositive.mp (RKHS.nonneg_empiricalCovOp H zSample)) hlam).apply_symm_apply _

/-- Variational optimality of the Tikhonov GRS estimator: for `0 < lam`,
`grsEstimator H tikhonovFilter lam ℓ zSample vSample _` is the unique global minimizer of
`f ↦ empObjective H ℓ zSample vSample f + lam * ‖f‖ ^ 2`. -/
theorem grsEstimator_tikhonov_isLeast (ℓ : 𝒱 → H) {nZ nV : ℕ}
    (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱) {lam : ℝ} (hlam : 0 < lam) :
    let fHat := grsEstimator H tikhonovFilter lam ℓ zSample vSample
      (tikhonovFilter_bound_on_eigenvalues zSample hlam)
    IsLeast (Set.range fun f : H ↦ empObjective H ℓ zSample vSample f + lam * ‖f‖ ^ 2)
      (empObjective H ℓ zSample vSample fHat + lam * ‖fHat‖ ^ 2) ∧
      ∀ f : H, f ≠ fHat →
        empObjective H ℓ zSample vSample fHat + lam * ‖fHat‖ ^ 2 <
          empObjective H ℓ zSample vSample f + lam * ‖f‖ ^ 2 := by
  intro fHat
  set R := RKHS.empiricalResolvent H zSample hlam
  set bHat := empRHS ℓ vSample
  have hfHat : fHat = R.symm bHat :=
    grsEstimator_tikhonov_eq_empiricalResolvent ℓ zSample vSample hlam
  have hnorm : RKHS.empiricalCovOp H zSample fHat + lam • fHat = bHat := by
    have hap := R.apply_symm_apply bHat
    rwa [← hfHat, RKHS.empiricalResolvent_apply] at hap
  have hexcess (f : H) :
      (empObjective H ℓ zSample vSample f + lam * ‖f‖ ^ 2) -
          (empObjective H ℓ zSample vSample fHat + lam * ‖fHat‖ ^ 2) =
        ⟪RKHS.empiricalCovOp H zSample (f - fHat), f - fHat⟫_ℝ + lam * ‖f - fHat‖ ^ 2 := by
    set L := RKHS.empiricalCovOp H zSample
    have hL_sym : ∀ u v : H, ⟪L u, v⟫_ℝ = ⟪u, L v⟫_ℝ :=
      (RKHS.isSelfAdjoint_empiricalCovOp H zSample).isSymmetric
    have he1 : ⟪L f, f⟫_ℝ - ⟪L fHat, fHat⟫_ℝ =
        ⟪L (f - fHat), f - fHat⟫_ℝ + 2 * ⟪L fHat, f - fHat⟫_ℝ := by
      have hsplit : f = fHat + (f - fHat) := by abel
      conv_lhs => lhs; rw [hsplit]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hL_sym (f - fHat) fHat,
        real_inner_comm (f - fHat) (L fHat)]
      ring
    have he2 : ‖f‖ ^ 2 - ‖fHat‖ ^ 2 = 2 * ⟪fHat, f - fHat⟫_ℝ + ‖f - fHat‖ ^ 2 := by
      have hsplit : f = fHat + (f - fHat) := by abel
      conv_lhs => lhs; rw [hsplit]
      rw [norm_add_sq_real]
      ring
    have horth : ⟪L fHat, f - fHat⟫_ℝ + lam * ⟪fHat, f - fHat⟫_ℝ = ⟪bHat, f - fHat⟫_ℝ := by
      rw [← real_inner_smul_left, ← inner_add_left, hnorm]
    have hsub : ⟪f, bHat⟫_ℝ - ⟪fHat, bHat⟫_ℝ = ⟪bHat, f - fHat⟫_ℝ := by
      rw [← inner_sub_left, real_inner_comm]
    rw [empObjective_eq_inner, empObjective_eq_inner]
    change (⟪L f, f⟫_ℝ - 2 * ⟪f, bHat⟫_ℝ + lam * ‖f‖ ^ 2) -
        (⟪L fHat, fHat⟫_ℝ - 2 * ⟪fHat, bHat⟫_ℝ + lam * ‖fHat‖ ^ 2) = _
    linear_combination he1 - 2 * hsub + lam * he2 + 2 * horth
  refine ⟨⟨⟨fHat, rfl⟩, ?_⟩, fun f hne ↦ ?_⟩
  · rintro _ ⟨f, rfl⟩
    have hnn1 := RKHS.inner_empiricalCovOp_nonneg H zSample (f - fHat)
    have hnn2 : 0 ≤ lam * ‖f - fHat‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith [hexcess f]
  · have hnn1 := RKHS.inner_empiricalCovOp_nonneg H zSample (f - fHat)
    have hpos : 0 < lam * ‖f - fHat‖ ^ 2 :=
      mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    linarith [hexcess f]

/-- **Repaired Tikhonov representer formula (`\eqref{eq alpha}`)**: for `0 < nZ`, `0 < nV`, and
`0 < lam`, the Tikhonov estimator `grsEstimator H tikhonovFilter lam ℓ zSample vSample _` equals
`grsAnsatz H ℓ zSample vSample 0 α β` with `β = ((nV : ℝ) * lam)⁻¹` and
`α = (-lam⁻¹) • (K + ((nZ : ℝ) * lam) • 1)⁻¹ *ᵥ B̂`, where `K_{ij} = k(z_i, z_j)` and
`B̂_i = b̂(z_i)`. (In `paper_CDE.tex` lines 531–536, omitting the factor `2` in
`∇(λ ‖f‖ ^ 2)` gave `β = 2 / (n λ)` and `2 K + n_z λ I`, solving `(L̂ + (λ / 2) I) f = b̂`
instead of `(L̂ + λ I) f = b̂`.) -/
theorem grsEstimator_tikhonov_eq_grsAnsatz (ℓ : 𝒱 → H) {nZ nV : ℕ}
    (hnZ : 0 < nZ) (hnV : 0 < nV) (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱)
    {lam : ℝ} (hlam : 0 < lam) :
    let K : Matrix (Fin nZ) (Fin nZ) ℝ :=
      Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
    let B_hat : Fin nZ → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
    let M : Matrix (Fin nZ) (Fin nZ) ℝ :=
      K + ((nZ : ℝ) * lam) • (1 : Matrix (Fin nZ) (Fin nZ) ℝ)
    let α : Fin nZ → ℝ := (-lam⁻¹) • (M⁻¹ *ᵥ B_hat)
    let β : ℝ := ((nV : ℝ) * lam)⁻¹
    grsEstimator H tikhonovFilter lam ℓ zSample vSample
        (tikhonovFilter_bound_on_eigenvalues zSample hlam) =
      grsAnsatz H ℓ zSample vSample 0 α β := by
  intro K B_hat M α β
  have hnZ_pos : (0 : ℝ) < (nZ : ℝ) := Nat.cast_pos.mpr hnZ
  have hnV_pos : (0 : ℝ) < (nV : ℝ) := Nat.cast_pos.mpr hnV
  have hK_psd : K.PosSemidef := by
    have hK_eq : K = Matrix.gram ℝ (fun i ↦ RKHS.scalarKerVec H (zSample i)) := by
      ext i j
      dsimp only [K]
      rw [Matrix.of_apply, Matrix.gram_apply, RKHS.inner_scalarKerVec_scalarKerVec,
        RKHS.scalarKernel_symm]
    rw [hK_eq]
    exact Matrix.posSemidef_gram ℝ _
  have hM_pd : M.PosDef :=
    ((Matrix.PosDef.one).smul (mul_pos hnZ_pos hlam)).posSemidef_add hK_psd
  have hM_mul : M *ᵥ α = (-lam⁻¹) • B_hat := by
    dsimp only [α]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne'), Matrix.one_mulVec]
  rw [grsEstimator_tikhonov_eq_empiricalResolvent ℓ zSample vSample hlam]
  apply (RKHS.empiricalResolvent H zSample hlam).injective
  rw [(RKHS.empiricalResolvent H zSample hlam).apply_symm_apply, RKHS.empiricalResolvent_apply]
  set fAns := grsAnsatz H ℓ zSample vSample 0 α β
  have hfAns : fAns = (∑ i : Fin nZ, α i • RKHS.scalarKerVec H (zSample i)) +
      lam⁻¹ • empRHS ℓ vSample := by
    dsimp only [fAns]
    rw [grsAnsatz_def, zero_add]
    congr 1
    dsimp only [β]
    rw [show ((nV : ℝ) * lam)⁻¹ * (nV : ℝ) = lam⁻¹ by field_simp [hnV_pos.ne']]
  have hf_eval (i : Fin nZ) : fAns (zSample i) =
      (K *ᵥ α) i + lam⁻¹ * empRHS ℓ vSample (zSample i) := by
    rw [hfAns, RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [← RKHS.eval_apply (H := H) (zSample i), map_sum]
    simp only [Matrix.mulVec, dotProduct, K, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, RKHS.eval_apply, smul_eq_mul, RKHS.scalarKerVec_apply,
      RKHS.scalarKernel_symm, mul_comm]
  have hM_row (i : Fin nZ) : (K *ᵥ α) i + ((nZ : ℝ) * lam) * α i = -lam⁻¹ * B_hat i := by
    have hi := congrFun hM_mul i
    simpa only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] using hi
  have hcov : RKHS.empiricalCovOp H zSample fAns =
      (nZ : ℝ)⁻¹ • ∑ i : Fin nZ, (fAns (zSample i)) • RKHS.scalarKerVec H (zSample i) := by
    rw [RKHS.empiricalCovOp_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact RKHS.kerFun_apply_eq_smul_scalarKerVec H (zSample i) (fAns (zSample i))
  have hcov_rhs : RKHS.empiricalCovOp H zSample fAns + lam • fAns = empRHS ℓ vSample := by
    have hcoeff (i : Fin nZ) : (nZ : ℝ)⁻¹ * fAns (zSample i) + lam * α i = 0 := by
      have hr := hM_row i
      rw [hf_eval i]
      have h1 : (nZ : ℝ)⁻¹ * ((K *ᵥ α) i + lam⁻¹ * B_hat i) + lam * α i =
          (nZ : ℝ)⁻¹ * ((K *ᵥ α) i + ((nZ : ℝ) * lam) * α i + lam⁻¹ * B_hat i) := by
        field_simp [hnZ_pos.ne']
        ring
      rw [h1, hr]
      simp [B_hat]
    calc RKHS.empiricalCovOp H zSample fAns + lam • fAns
        = ((nZ : ℝ)⁻¹ • ∑ i : Fin nZ, fAns (zSample i) • RKHS.scalarKerVec H (zSample i)) +
            lam • ((∑ i : Fin nZ, α i • RKHS.scalarKerVec H (zSample i)) +
              lam⁻¹ • empRHS ℓ vSample) := by rw [hcov, hfAns]
      _ = (∑ i : Fin nZ, ((nZ : ℝ)⁻¹ * fAns (zSample i) + lam * α i) •
              RKHS.scalarKerVec H (zSample i)) +
            (lam * lam⁻¹) • empRHS ℓ vSample := by
          rw [Finset.smul_sum, smul_add, Finset.smul_sum, smul_smul, ← add_assoc,
            ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, smul_smul, add_smul]
      _ = empRHS ℓ vSample := by
          simp only [hcoeff, zero_smul, Finset.sum_const_zero, zero_add,
            mul_inv_cancel₀ hlam.ne', one_smul]
  exact hcov_rhs.symm

end Tikhonov

/-! ### 3. Landweber Iteration -/

section Landweber

private lemma prod_Icc_zero_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha]
    refine ⟨mul_nonneg ha'.1 ih'.1, ?_⟩
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha'.2 ih'.2 ih'.1 zero_le_one
      _ = 1 := one_mul 1

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hf a (Finset.mem_insert_self a s)
    have ha1 := hfg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul ha1 ih' hs0 (ha0.trans ha1)

/-- Landweber regulariser filter `g_λ(σ) = landweberFilter δ ⌊1 / λ⌋ σ` (Section 2.2.2). -/
def landweberReg (δ : ℕ → ℝ) (lam σ : ℝ) : ℝ :=
  ContinuousLinearMap.landweberFilter δ (Nat.floor (1 / lam)) σ

/-- Unapplied unfolding formula for `landweberReg`. -/
theorem landweberReg_def (δ : ℕ → ℝ) (lam : ℝ) :
    landweberReg δ lam = ContinuousLinearMap.landweberFilter δ (Nat.floor (1 / lam)) := by rfl

/-- Pointwise evaluation of `landweberReg`. -/
@[simp, grind =]
theorem landweberReg_apply (δ : ℕ → ℝ) (lam σ : ℝ) :
    landweberReg δ lam σ = ContinuousLinearMap.landweberFilter δ (Nat.floor (1 / lam)) σ := by rfl

/-- The Landweber filter `landweberReg δ` is a regulariser on `[0, κ²]` with constants
`B = (κ ^ 2)⁻¹`, `D = 1`, and `γ = 1` whenever `0 < κ` and `0 ≤ δ i ≤ (κ ^ 2)⁻¹` for all `i`.
-/
theorem isRegulariser_landweber {κ : ℝ} (hκ : 0 < κ) {δ : ℕ → ℝ} (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ1 : ∀ i, δ i ≤ (κ ^ 2)⁻¹) :
    IsRegulariser κ (landweberReg δ) (κ ^ 2)⁻¹ 1 1 := by
  rw [isRegulariser_iff]
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  refine ⟨inv_pos.mpr hκ2, zero_lt_one, zero_lt_one, fun lam hlam σ hσ ↦ ?_⟩
  set t : ℕ := Nat.floor (1 / lam)
  have hfac : ∀ j : ℕ, 0 ≤ 1 - δ j * σ ∧ 1 - δ j * σ ≤ 1 := fun j ↦ by
    have hnn : 0 ≤ δ j * σ := mul_nonneg (hδ0 j) hσ.1
    have hle : δ j * σ ≤ 1 := by
      calc δ j * σ ≤ (κ ^ 2)⁻¹ * κ ^ 2 :=
            mul_le_mul (hδ1 j) hσ.2 hσ.1 (inv_nonneg.mpr hκ2.le)
        _ = 1 := inv_mul_cancel₀ hκ2.ne'
    exact ⟨sub_nonneg.mpr hle, sub_le_self 1 hnn⟩
  have hprod_bounds : ∀ s : Finset ℕ,
      0 ≤ ∏ j ∈ s, (1 - δ j * σ) ∧ ∏ j ∈ s, (1 - δ j * σ) ≤ 1 := fun s ↦
    prod_Icc_zero_one s fun j _ ↦ hfac j
  have hprod_t := hprod_bounds (Finset.range t)
  refine ⟨?_, ?_, ?_⟩
  · rw [landweberReg_apply, ContinuousLinearMap.mul_landweberFilter]
    exact abs_le.mpr ⟨by linarith [hprod_t.2], by linarith [hprod_t.1]⟩
  · rw [landweberReg_apply, ContinuousLinearMap.landweberFilter_def]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range t,
        δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hδ0 i) (hprod_bounds (Finset.Ico (i + 1) t)).1
    have hsum_le : ∑ i ∈ Finset.range t,
        δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ) ≤ (κ ^ 2)⁻¹ / lam := by
      have hterm : ∀ i ∈ Finset.range t,
          δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ) ≤ (κ ^ 2)⁻¹ := fun i _ ↦ by
        calc δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ)
            ≤ δ i * 1 := mul_le_mul_of_nonneg_left
                (hprod_bounds (Finset.Ico (i + 1) t)).2 (hδ0 i)
          _ = δ i := mul_one _
          _ ≤ (κ ^ 2)⁻¹ := hδ1 i
      calc ∑ i ∈ Finset.range t, δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ)
          ≤ ∑ _i ∈ Finset.range t, (κ ^ 2)⁻¹ := Finset.sum_le_sum hterm
        _ = (t : ℝ) * (κ ^ 2)⁻¹ := by simp
        _ ≤ (1 / lam) * (κ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right
            (Nat.floor_le (div_nonneg zero_le_one hlam.1.le)) (inv_nonneg.mpr hκ2.le)
        _ = (κ ^ 2)⁻¹ / lam := by ring
    rwa [abs_of_nonneg hsum_nn]
  · rw [landweberReg_apply, ContinuousLinearMap.mul_landweberFilter, sub_sub_cancel]
    exact abs_le.mpr ⟨by linarith [hprod_t.1], hprod_t.2⟩

/-- Explicit `t^(-ν)` residual decay bound for `t` steps of Landweber iteration whenever
`0 < δmin ≤ δ i ≤ (κ ^ 2)⁻¹` for all `i`, `0 < ν`, `0 < t`, and `σ ∈ (0, κ²]`. -/
theorem landweber_qualification_t {κ δmin : ℝ} (hκ : 0 < κ) (hmin : 0 < δmin)
    {δ : ℕ → ℝ} (hδ0 : ∀ i, δmin ≤ δ i) (hδ1 : ∀ i, δ i ≤ (κ ^ 2)⁻¹)
    {ν : ℝ} (hν : 0 < ν) {t : ℕ} (ht : 0 < t) {σ : ℝ} (hσ : σ ∈ Set.Ioc 0 (κ ^ 2)) :
    |1 - σ * ContinuousLinearMap.landweberFilter δ t σ| * σ ^ ν ≤
      (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := by
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hσ0 : 0 < σ := hσ.1
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hfac_nn : ∀ j : ℕ, 0 ≤ 1 - δ j * σ := fun j ↦ by
    have hle : δ j * σ ≤ 1 := by
      calc δ j * σ ≤ (κ ^ 2)⁻¹ * κ ^ 2 :=
            mul_le_mul (hδ1 j) hσ.2 hσ0.le (inv_nonneg.mpr hκ2.le)
        _ = 1 := inv_mul_cancel₀ hκ2.ne'
    linarith
  have hfac_le : ∀ j : ℕ, 1 - δ j * σ ≤ Real.exp (-(δmin * σ)) := fun j ↦ by
    calc 1 - δ j * σ ≤ 1 - δmin * σ := by
          linarith [mul_le_mul_of_nonneg_right (hδ0 j) hσ0.le]
      _ = -(δmin * σ) + 1 := by ring
      _ ≤ Real.exp (-(δmin * σ)) := Real.add_one_le_exp _
  have hres_le : |1 - σ * ContinuousLinearMap.landweberFilter δ t σ| ≤
      Real.exp (-((t : ℝ) * δmin * σ)) := by
    rw [ContinuousLinearMap.mul_landweberFilter, sub_sub_cancel]
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range t, (1 - δ j * σ) :=
      Finset.prod_nonneg fun j _ ↦ hfac_nn j
    rw [abs_of_nonneg hprod_nn]
    calc ∏ j ∈ Finset.range t, (1 - δ j * σ)
        ≤ ∏ _j ∈ Finset.range t, Real.exp (-(δmin * σ)) :=
          prod_le_prod_real (Finset.range t) (fun j _ ↦ hfac_nn j) (fun j _ ↦ hfac_le j)
      _ = (Real.exp (-(δmin * σ))) ^ t := by simp
      _ = Real.exp ((t : ℝ) * -(δmin * σ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((t : ℝ) * δmin * σ)) := by ring_nf
  set x : ℝ := (t : ℝ) * δmin * σ
  have hx : 0 < x := mul_pos (mul_pos ht_pos hmin) hσ0
  have hexp_bound : Real.exp (-x) * x ^ ν ≤ (ν / Real.exp 1) ^ ν := by
    have h1 : x / ν ≤ Real.exp (x / ν - 1) := by
      have h := Real.add_one_le_exp (x / ν - 1)
      linarith
    have h2 : x ≤ (ν / Real.exp 1) * Real.exp (x / ν) := by
      rw [Real.exp_sub] at h1
      have h3 := (div_le_iff₀ hν).mp h1
      calc x ≤ Real.exp (x / ν) / Real.exp 1 * ν := h3
        _ = (ν / Real.exp 1) * Real.exp (x / ν) := by ring
    have h3 : x ^ ν ≤ ((ν / Real.exp 1) * Real.exp (x / ν)) ^ ν :=
      Real.rpow_le_rpow hx.le h2 hν.le
    have h4 : ((ν / Real.exp 1) * Real.exp (x / ν)) ^ ν =
        (ν / Real.exp 1) ^ ν * Real.exp x := by
      rw [Real.mul_rpow (div_nonneg hν.le (Real.exp_pos 1).le) (Real.exp_pos _).le,
        ← Real.exp_mul, div_mul_cancel₀ x hν.ne']
    rw [h4] at h3
    calc Real.exp (-x) * x ^ ν
        ≤ Real.exp (-x) * ((ν / Real.exp 1) ^ ν * Real.exp x) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = (ν / Real.exp 1) ^ ν * (Real.exp (-x) * Real.exp x) := by ring
      _ = (ν / Real.exp 1) ^ ν := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have htd : 0 < (t : ℝ) * δmin := mul_pos ht_pos hmin
  have hsplit_x : x ^ ν = ((t : ℝ) ^ ν * δmin ^ ν) * σ ^ ν := by
    dsimp only [x]
    rw [Real.mul_rpow htd.le hσ0.le, Real.mul_rpow ht_pos.le hmin.le]
  have hrhs_eq : (ν / Real.exp 1) ^ ν * ((t : ℝ) ^ ν * δmin ^ ν)⁻¹ =
      (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := by
    rw [Real.div_rpow hν.le (Real.exp_pos 1).le,
      Real.div_rpow hν.le (mul_pos (Real.exp_pos 1) hmin).le,
      Real.mul_rpow (Real.exp_pos 1).le hmin.le, Real.rpow_neg ht_pos.le]
    ring
  calc |1 - σ * ContinuousLinearMap.landweberFilter δ t σ| * σ ^ ν
      ≤ Real.exp (-x) * σ ^ ν :=
        mul_le_mul_of_nonneg_right hres_le (Real.rpow_nonneg hσ0.le ν)
    _ = (Real.exp (-x) * x ^ ν) * ((t : ℝ) ^ ν * δmin ^ ν)⁻¹ := by
        rw [hsplit_x]
        have hpos : (t : ℝ) ^ ν * δmin ^ ν ≠ 0 :=
          (mul_pos (Real.rpow_pos_of_pos ht_pos ν) (Real.rpow_pos_of_pos hmin ν)).ne'
        field_simp [hpos]
    _ ≤ (ν / Real.exp 1) ^ ν * ((t : ℝ) ^ ν * δmin ^ ν)⁻¹ :=
        mul_le_mul_of_nonneg_right hexp_bound
          (inv_nonneg.mpr
            (mul_nonneg (Real.rpow_nonneg ht_pos.le ν) (Real.rpow_nonneg hmin.le ν)))
    _ = (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := hrhs_eq

/-- Infinite qualification of Landweber iteration: for every `ν > 0` and uniformly positive
step sizes `0 < δmin ≤ δ i ≤ (κ ^ 2)⁻¹`, `landweberReg δ` has qualification `ν` on `(0, κ²]`
with constant `max ((κ ^ 2) ^ ν) ((2 * ν / (Real.exp 1 * δmin)) ^ ν)`. -/
theorem hasQualification_landweber {κ δmin : ℝ} (hκ : 0 < κ) (hmin : 0 < δmin)
    {δ : ℕ → ℝ} (hδ0 : ∀ i, δmin ≤ δ i) (hδ1 : ∀ i, δ i ≤ (κ ^ 2)⁻¹)
    {ν : ℝ} (hν : 0 < ν) :
    HasQualification κ (landweberReg δ) ν
      (max ((κ ^ 2) ^ ν) ((2 * ν / (Real.exp 1 * δmin)) ^ ν)) := by
  rw [hasQualification_iff]
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  refine ⟨hν, lt_max_of_lt_left (Real.rpow_pos_of_pos hκ2 ν), fun lam hlam σ hσ ↦ ?_⟩
  set t : ℕ := Nat.floor (1 / lam)
  rcases Nat.eq_zero_or_pos t with ht0 | ht
  · have h1_lt_lam : 1 < lam := by
      have hlt : 1 / lam < 1 := Nat.floor_eq_zero.mp ht0
      exact (div_lt_one hlam.1).mp hlt
    have hlam_rpow : 1 ≤ lam ^ ν := Real.one_le_rpow h1_lt_lam.le hν.le
    have hσ_rpow : σ ^ ν ≤ (κ ^ 2) ^ ν := Real.rpow_le_rpow hσ.1.le hσ.2 hν.le
    rw [landweberReg_apply]
    change |1 - σ * ContinuousLinearMap.landweberFilter δ t σ| * σ ^ ν ≤ _
    rw [ht0, ContinuousLinearMap.landweberFilter_zero, mul_zero, sub_zero, abs_one, one_mul]
    calc σ ^ ν = σ ^ ν * 1 := (mul_one _).symm
      _ ≤ (κ ^ 2) ^ ν * lam ^ ν :=
          mul_le_mul hσ_rpow hlam_rpow zero_le_one (Real.rpow_nonneg hκ2.le ν)
      _ ≤ max ((κ ^ 2) ^ ν) ((2 * ν / (Real.exp 1 * δmin)) ^ ν) * lam ^ ν :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam.1.le ν)
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have h1_le_t : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    have hinv_le : (t : ℝ)⁻¹ ≤ 2 * lam := by
      have hlt : 1 / lam < (t : ℝ) + 1 := Nat.lt_floor_add_one (1 / lam)
      have hlt2 : 1 / lam < 2 * (t : ℝ) := by linarith
      have hmul : 1 < 2 * (t : ℝ) * lam := by
        have h := (div_lt_iff₀ hlam.1).mp hlt2
        linarith
      calc (t : ℝ)⁻¹ = (2 * lam) * (2 * (t : ℝ) * lam)⁻¹ := by
            field_simp [ht_pos.ne', hlam.1.ne']
        _ ≤ (2 * lam) * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hmul.le)
              (mul_pos zero_lt_two hlam.1).le
        _ = 2 * lam := mul_one _
    have ht_neg_le : (t : ℝ) ^ (-ν) ≤ 2 ^ ν * lam ^ ν := by
      rw [Real.rpow_neg ht_pos.le, ← Real.inv_rpow ht_pos.le,
        ← Real.mul_rpow zero_le_two hlam.1.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr ht_pos.le) hinv_le hν.le
    have hqt := landweber_qualification_t hκ hmin hδ0 hδ1 hν ht hσ
    have hconst_nn : 0 ≤ (ν / (Real.exp 1 * δmin)) ^ ν :=
      Real.rpow_nonneg (div_nonneg hν.le (mul_pos (Real.exp_pos 1) hmin).le) ν
    have hmul_const : (ν / (Real.exp 1 * δmin)) ^ ν * 2 ^ ν =
        (2 * ν / (Real.exp 1 * δmin)) ^ ν := by
      rw [← Real.mul_rpow (div_nonneg hν.le (mul_pos (Real.exp_pos 1) hmin).le) zero_le_two]
      congr 1
      ring
    rw [landweberReg_apply]
    calc |1 - σ * ContinuousLinearMap.landweberFilter δ t σ| * σ ^ ν
        ≤ (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := hqt
      _ ≤ (ν / (Real.exp 1 * δmin)) ^ ν * (2 ^ ν * lam ^ ν) :=
          mul_le_mul_of_nonneg_left ht_neg_le hconst_nn
      _ = (2 * ν / (Real.exp 1 * δmin)) ^ ν * lam ^ ν := by
          rw [← mul_assoc, hmul_const]
      _ ≤ max ((κ ^ 2) ^ ν) ((2 * ν / (Real.exp 1 * δmin)) ^ ν) * lam ^ ν :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlam.1.le ν)

section LandweberIterate

variable {𝒱 𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H 𝒵 ℝ]

variable (H) in
/-- Landweber operator gradient-descent recursion on `H`:
`f₀` at `t = 0`, and `f_{t+1} = f_t - δ t • (L̂ f_t - b̂)`. -/
def landweberIterate (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H) : ℕ → H
  | 0 => f₀
  | t + 1 =>
    let f := landweberIterate ℓ zSample vSample δ f₀ t
    f - δ t • (RKHS.empiricalCovOp H zSample f - empRHS ℓ vSample)

/-- Initial step of `landweberIterate`. -/
@[simp, grind =]
theorem landweberIterate_zero (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H) :
    landweberIterate H ℓ zSample vSample δ f₀ 0 = f₀ := by rfl

/-- Step recurrence for `landweberIterate`. -/
theorem landweberIterate_succ (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H) (t : ℕ) :
    landweberIterate H ℓ zSample vSample δ f₀ (t + 1) =
      landweberIterate H ℓ zSample vSample δ f₀ t -
        δ t • (RKHS.empiricalCovOp H zSample (landweberIterate H ℓ zSample vSample δ f₀ t) -
          empRHS ℓ vSample) := by rfl

/-- Closed-form spectral representation of `landweberIterate`:
`f̂_t = (I - L̂ g_t(L̂)) f₀ + g_t(L̂) b̂`. -/
theorem landweberIterate_eq (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H) (t : ℕ)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ,
        Module.End.HasEigenvalue (RKHS.empiricalCovOp H zSample : Module.End ℝ H) μ →
          |ContinuousLinearMap.landweberFilter δ t μ| ≤ C :=
      ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous _
        (ContinuousLinearMap.continuous_landweberFilter δ t)) :
    landweberIterate H ℓ zSample vSample δ f₀ t =
      ((1 : H →L[ℝ] H) - (RKHS.empiricalCovOp H zSample).comp
        (compactFunCalc (RKHS.empiricalCovOp H zSample)
          (RKHS.isCompactOperator_empiricalCovOp H zSample)
          (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
          (ContinuousLinearMap.landweberFilter δ t) hbd)) f₀ +
        compactFunCalc (RKHS.empiricalCovOp H zSample)
          (RKHS.isCompactOperator_empiricalCovOp H zSample)
          (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
          (ContinuousLinearMap.landweberFilter δ t) hbd (empRHS ℓ vSample) := by
  induction t with
  | zero =>
    rw [landweberIterate_zero,
      ContinuousLinearMap.compactFunCalc_landweberFilter_zero
        (RKHS.isCompactOperator_empiricalCovOp H zSample)
        (RKHS.isSelfAdjoint_empiricalCovOp H zSample) δ hbd]
    simp
  | succ k ih =>
    set Lhat := RKHS.empiricalCovOp H zSample
    have hLc := RKHS.isCompactOperator_empiricalCovOp H zSample
    have hLs := RKHS.isSelfAdjoint_empiricalCovOp H zSample
    have hbd0 := ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous Lhat
      (ContinuousLinearMap.continuous_landweberFilter δ k)
    have hih := ih hbd0
    set Gt := compactFunCalc Lhat hLc hLs (ContinuousLinearMap.landweberFilter δ k) hbd0
    set Gt1 := compactFunCalc Lhat hLc hLs (ContinuousLinearMap.landweberFilter δ (k + 1)) hbd
    have hGt1 : Gt1 = ((1 : H →L[ℝ] H) - δ k • Lhat).comp Gt + δ k • (1 : H →L[ℝ] H) :=
      ContinuousLinearMap.compactFunCalc_landweberFilter_succ hLc hLs δ k hbd hbd0
    have hstep : landweberIterate H ℓ zSample vSample δ f₀ (k + 1) =
        ((1 : H →L[ℝ] H) - δ k • Lhat) (landweberIterate H ℓ zSample vSample δ f₀ k) +
          δ k • empRHS ℓ vSample := by
      rw [landweberIterate_succ, sub_apply, one_apply_eq_self, smul_apply]
      module
    have hprod_k : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (Lhat : Module.End ℝ H) μ →
        |∏ j ∈ Finset.range k, (1 - δ j * μ)| ≤ C :=
      ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous Lhat
        (continuous_finsetProd _ fun _ _ ↦
          continuous_const.sub (continuous_const.mul continuous_id))
    have hprod_k1 : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (Lhat : Module.End ℝ H) μ →
        |∏ j ∈ Finset.range (k + 1), (1 - δ j * μ)| ≤ C :=
      ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous Lhat
        (continuous_finsetProd _ fun _ _ ↦
          continuous_const.sub (continuous_const.mul continuous_id))
    have hres_eq : ((1 : H →L[ℝ] H) - δ k • Lhat).comp ((1 : H →L[ℝ] H) - Lhat.comp Gt) =
        (1 : H →L[ℝ] H) - Lhat.comp Gt1 := by
      rw [ContinuousLinearMap.one_sub_comp_compactFunCalc_landweberFilter
          hLc hLs δ k hbd0 hprod_k,
        ContinuousLinearMap.one_sub_comp_compactFunCalc_landweberFilter hLc hLs δ (k + 1)
          hbd hprod_k1]
      calc (1 - δ k • Lhat).comp
              (compactFunCalc Lhat hLc hLs (fun σ ↦ ∏ j ∈ Finset.range k, (1 - δ j * σ)) hprod_k)
          = (compactFunCalc Lhat hLc hLs (fun _ ↦ (1 : ℝ)) _ -
              δ k • compactFunCalc Lhat hLc hLs id _).comp
              (compactFunCalc Lhat hLc hLs
                (fun σ ↦ ∏ j ∈ Finset.range k, (1 - δ j * σ)) hprod_k) := by
            rw [ContinuousLinearMap.compactFunCalc_one hLc hLs,
              ContinuousLinearMap.compactFunCalc_id hLc hLs]
        _ = compactFunCalc Lhat hLc hLs
              (fun σ ↦ (1 - δ k * id σ) * ∏ j ∈ Finset.range k, (1 - δ j * σ)) _ := by
            rw [ContinuousLinearMap.compactFunCalc_smul hLc hLs (δ k),
              ContinuousLinearMap.compactFunCalc_sub hLc hLs,
              ContinuousLinearMap.compactFunCalc_comp hLc hLs]
        _ = compactFunCalc Lhat hLc hLs
              (fun σ ↦ ∏ j ∈ Finset.range (k + 1), (1 - δ j * σ)) hprod_k1 := by
            refine ContinuousLinearMap.compactFunCalc_congr hLc hLs _ hprod_k1 fun μ _ ↦ ?_
            rw [id_eq, Finset.prod_range_succ, mul_comm]
    rw [hstep, hih, map_add, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, hres_eq, add_assoc]
    congr 1
    rw [hGt1, add_apply, smul_apply, one_apply_eq_self]

/-- Repaired scalar ansatz coefficient `β^{(t)} = nV⁻¹ * ∑ i ∈ Finset.range t, δ i` for
Landweber iteration (Section 2.2.2). -/
def landweberBeta (nV : ℕ) (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (nV : ℝ)⁻¹ * ∑ i ∈ Finset.range t, δ i

/-- Unfolding formula for `landweberBeta`. -/
theorem landweberBeta_def (nV : ℕ) (δ : ℕ → ℝ) (t : ℕ) :
    landweberBeta nV δ t = (nV : ℝ)⁻¹ * ∑ i ∈ Finset.range t, δ i := by rfl

variable (H) in
/-- Repaired kernel-vector ansatz coefficients `α^{(t)}` for Landweber iteration
(Section 2.2.2): `α^{(0)} = 0` and
`α^{(t+1)} = α^{(t)} - (δ t / nZ) • (F₀ + K *ᵥ α^{(t)} + (nV * β^{(t)}) • B̂)`. -/
def landweberAlpha (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H) : ℕ → Fin nZ → ℝ
  | 0 => 0
  | t + 1 =>
    let K : Matrix (Fin nZ) (Fin nZ) ℝ :=
      Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
    let F₀ : Fin nZ → ℝ := fun i ↦ f₀ (zSample i)
    let B_hat : Fin nZ → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
    let α := landweberAlpha ℓ zSample vSample δ f₀ t
    α - (δ t / (nZ : ℝ)) • (F₀ + K *ᵥ α + ((nV : ℝ) * landweberBeta nV δ t) • B_hat)

/-- Initial step of `landweberAlpha`. -/
@[simp, grind =]
theorem landweberAlpha_zero (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H) :
    landweberAlpha H ℓ zSample vSample δ f₀ 0 = 0 := by rfl

/-- Recurrence relation for `landweberAlpha`. -/
theorem landweberAlpha_succ (ℓ : 𝒱 → H) {nZ nV : ℕ} (zSample : Fin nZ → 𝒵)
    (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H) (t : ℕ) :
    let K : Matrix (Fin nZ) (Fin nZ) ℝ :=
      Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
    let F₀ : Fin nZ → ℝ := fun i ↦ f₀ (zSample i)
    let B_hat : Fin nZ → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
    landweberAlpha H ℓ zSample vSample δ f₀ (t + 1) =
      landweberAlpha H ℓ zSample vSample δ f₀ t -
        (δ t / (nZ : ℝ)) • (F₀ + K *ᵥ landweberAlpha H ℓ zSample vSample δ f₀ t +
          ((nV : ℝ) * landweberBeta nV δ t) • B_hat) := by rfl

/-- **Repaired Landweber representer formula (`\eqref{eq fGRS}`)**: for `0 < nZ` and `0 < nV`,
`landweberIterate H ℓ zSample vSample δ f₀ t` equals
`grsAnsatz H ℓ zSample vSample f₀ (landweberAlpha ...) (landweberBeta ...)`. -/
theorem landweberIterate_eq_grsAnsatz (ℓ : 𝒱 → H) {nZ nV : ℕ} (_hnZ : 0 < nZ)
    (hnV : 0 < nV) (zSample : Fin nZ → 𝒵) (vSample : Fin nV → 𝒱) (δ : ℕ → ℝ) (f₀ : H)
    (t : ℕ) :
    landweberIterate H ℓ zSample vSample δ f₀ t =
      grsAnsatz H ℓ zSample vSample f₀
        (landweberAlpha H ℓ zSample vSample δ f₀ t) (landweberBeta nV δ t) := by
  have hnV_pos : (0 : ℝ) < (nV : ℝ) := Nat.cast_pos.mpr hnV
  induction t with
  | zero =>
    rw [landweberIterate_zero, grsAnsatz_def, landweberAlpha_zero, landweberBeta_def]
    simp
  | succ k ih =>
    set K : Matrix (Fin nZ) (Fin nZ) ℝ :=
      Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
    set F₀ : Fin nZ → ℝ := fun i ↦ f₀ (zSample i)
    set B_hat : Fin nZ → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
    set α := landweberAlpha H ℓ zSample vSample δ f₀ k
    set β := landweberBeta nV δ k
    set f := landweberIterate H ℓ zSample vSample δ f₀ k
    have hf_eval (i : Fin nZ) : f (zSample i) =
        (F₀ + K *ᵥ α + ((nV : ℝ) * β) • B_hat) i := by
      rw [ih, grsAnsatz_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F₀, B_hat, Matrix.mulVec, dotProduct,
        K, Matrix.of_apply]
      have hsum : (∑ x : Fin nZ, α x * RKHS.scalarKernel H (zSample i) (zSample x)) =
          ∑ x : Fin nZ, RKHS.scalarKernel H (zSample i) (zSample x) * α x :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hsum]
      ring
    have hcov : RKHS.empiricalCovOp H zSample f =
        (nZ : ℝ)⁻¹ • ∑ i : Fin nZ, (f (zSample i)) • RKHS.scalarKerVec H (zSample i) := by
      rw [RKHS.empiricalCovOp_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact RKHS.kerFun_apply_eq_smul_scalarKerVec H (zSample i) (f (zSample i))
    have hβ_succ : landweberBeta nV δ (k + 1) * (nV : ℝ) = β * (nV : ℝ) + δ k := by
      rw [landweberBeta_def, Finset.sum_range_succ, mul_add, add_mul]
      have h1 : (nV : ℝ)⁻¹ * (∑ i ∈ Finset.range k, δ i) * (nV : ℝ) = β * (nV : ℝ) := by rfl
      have h2 : (nV : ℝ)⁻¹ * δ k * (nV : ℝ) = δ k := by field_simp [hnV_pos.ne']
      rw [h1, h2]
    have hker_eq : (∑ i : Fin nZ, α i • RKHS.scalarKerVec H (zSample i)) -
          δ k • ((nZ : ℝ)⁻¹ • ∑ i : Fin nZ, f (zSample i) • RKHS.scalarKerVec H (zSample i)) =
        ∑ i : Fin nZ,
          (α - (δ k / (nZ : ℝ)) • (F₀ + K *ᵥ α + ((nV : ℝ) * β) • B_hat)) i •
            RKHS.scalarKerVec H (zSample i) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_smul, hf_eval i, sub_smul]
      congr 1
      ring_nf
    calc landweberIterate H ℓ zSample vSample δ f₀ (k + 1)
        = f - δ k • (RKHS.empiricalCovOp H zSample f - empRHS ℓ vSample) :=
            landweberIterate_succ ℓ zSample vSample δ f₀ k
      _ = (f₀ + (∑ i : Fin nZ, α i • RKHS.scalarKerVec H (zSample i)) +
              (β * (nV : ℝ)) • empRHS ℓ vSample) -
            δ k • ((nZ : ℝ)⁻¹ • ∑ i : Fin nZ, f (zSample i) • RKHS.scalarKerVec H (zSample i)) +
            δ k • empRHS ℓ vSample := by
          rw [hcov, ih, grsAnsatz_def, smul_sub, sub_sub_eq_add_sub]
          abel
      _ = f₀ + ((∑ i : Fin nZ, α i • RKHS.scalarKerVec H (zSample i)) -
              δ k • ((nZ : ℝ)⁻¹ •
                ∑ i : Fin nZ, f (zSample i) • RKHS.scalarKerVec H (zSample i))) +
            (β * (nV : ℝ) + δ k) • empRHS ℓ vSample := by
          rw [add_smul]
          abel
      _ = grsAnsatz H ℓ zSample vSample f₀ (landweberAlpha H ℓ zSample vSample δ f₀ (k + 1))
            (landweberBeta nV δ (k + 1)) := by
          rw [grsAnsatz_def, landweberAlpha_succ, hβ_succ, hker_eq]

end LandweberIterate

section LandweberBias

private lemma norm_one_sub_landweber_apply_rpow_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hAc : IsCompactOperator A)
    (hA : 0 ≤ A) {κ δmin : ℝ} (hκ : 0 < κ) (hAM : ‖A‖ ≤ κ ^ 2) (hmin : 0 < δmin)
    {δ : ℕ → ℝ} (hδ0 : ∀ i, δmin ≤ δ i) (hδ1 : ∀ i, δ i ≤ (κ ^ 2)⁻¹)
    {ν : ℝ} (hν : 0 < ν) {t : ℕ} (ht : 0 < t) (u : E)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ E) μ →
      |ContinuousLinearMap.landweberFilter δ t μ| ≤ C) :
    ‖((1 : E →L[ℝ] E) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint
        (ContinuousLinearMap.landweberFilter δ t) hbd)) ((A ^ ν) u)‖ ≤
      ‖u‖ * (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hconst_nn : 0 ≤ (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hν.le (mul_pos (Real.exp_pos 1) hmin).le) ν)
      (Real.rpow_nonneg ht_pos.le _)
  have hprod : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ E) μ →
      |∏ j ∈ Finset.range t, (1 - δ j * μ)| ≤ C :=
    ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous A
      (continuous_finsetProd _ fun _ _ ↦
        continuous_const.sub (continuous_const.mul continuous_id))
  have hrpow : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ E) μ →
      |μ ^ ν| ≤ C :=
    ContinuousLinearMap.exists_bound_on_eigenvalues_of_nonneg hA (le_refl ‖A‖) (C := ‖A‖ ^ ν)
      fun σ hσ ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg hσ.1 ν)]
        exact Real.rpow_le_rpow hσ.1 hσ.2 hν.le
  have hbound : ∀ σ ∈ Set.Icc 0 (κ ^ 2),
      |(∏ j ∈ Finset.range t, (1 - δ j * σ)) * σ ^ ν| ≤
        (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with rfl | hσ0
    · simp only [mul_zero, sub_zero, Finset.prod_const_one, Real.zero_rpow hν.ne', abs_zero]
      exact hconst_nn
    · have hres : ∏ j ∈ Finset.range t, (1 - δ j * σ) =
          1 - σ * ContinuousLinearMap.landweberFilter δ t σ := by
        rw [ContinuousLinearMap.mul_landweberFilter, sub_sub_cancel]
      rw [hres, abs_mul, abs_of_nonneg (Real.rpow_nonneg hσ0.le ν)]
      exact landweber_qualification_t hκ hmin hδ0 hδ1 hν ht ⟨hσ0, hσ.2⟩
  have hcomp_bd : ∃ C : ℝ, ∀ μ : ℝ, Module.End.HasEigenvalue (A : Module.End ℝ E) μ →
      |(∏ j ∈ Finset.range t, (1 - δ j * μ)) * μ ^ ν| ≤ C :=
    ContinuousLinearMap.exists_bound_on_eigenvalues_of_nonneg hA hAM hbound
  have hop_eq : ((1 : E →L[ℝ] E) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint
        (ContinuousLinearMap.landweberFilter δ t) hbd)).comp (A ^ ν) =
      compactFunCalc A hAc hA.isSelfAdjoint
        (fun σ ↦ (∏ j ∈ Finset.range t, (1 - δ j * σ)) * σ ^ ν) hcomp_bd := by
    rw [ContinuousLinearMap.one_sub_comp_compactFunCalc_landweberFilter hAc hA.isSelfAdjoint δ t
        hbd hprod,
      ← ContinuousLinearMap.compactFunCalc_rpow hAc hA hν hrpow,
      ContinuousLinearMap.compactFunCalc_comp hAc hA.isSelfAdjoint hprod hrpow hcomp_bd]
  have hop_norm : ‖((1 : E →L[ℝ] E) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint
        (ContinuousLinearMap.landweberFilter δ t) hbd)).comp (A ^ ν)‖ ≤
      (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := by
    rw [hop_eq]
    exact ContinuousLinearMap.opNorm_compactFunCalc_le_of_nonneg hAc hA hAM hconst_nn hbound
      hcomp_bd
  calc ‖((1 : E →L[ℝ] E) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint
          (ContinuousLinearMap.landweberFilter δ t) hbd)) ((A ^ ν) u)‖
      = ‖(((1 : E →L[ℝ] E) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint
          (ContinuousLinearMap.landweberFilter δ t) hbd)).comp (A ^ ν)) u‖ := rfl
    _ ≤ ‖((1 : E →L[ℝ] E) - A.comp (compactFunCalc A hAc hA.isSelfAdjoint
          (ContinuousLinearMap.landweberFilter δ t) hbd)).comp (A ^ ν)‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ u
    _ ≤ ((ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν)) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hop_norm (norm_nonneg u)
    _ = ‖u‖ * (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) := by ring

/-- **Repaired empirical Landweber bias decay**: for `L̂ = RKHS.empiricalCovOp H zSample`
under `k(z, z) ≤ κ ^ 2` (`0 < κ`), uniformly positive step sizes `0 < δmin ≤ δ i ≤ (κ ^ 2)⁻¹`,
`ν > 0`, and `t > 0`, `‖(I - L̂ g_t(L̂)) (L̂ ^ ν u)‖ ≤ ‖u‖ * (ν / (e * δmin)) ^ ν * t ^ (-ν)`.
-/
theorem norm_one_sub_landweber_empiricalCovOp_apply_rpow_le {𝒵 H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] {κ δmin : ℝ} (hκ : 0 < κ)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2) (hmin : 0 < δmin) {δ : ℕ → ℝ}
    (hδ0 : ∀ i, δmin ≤ δ i) (hδ1 : ∀ i, δ i ≤ (κ ^ 2)⁻¹) {ν : ℝ} (hν : 0 < ν)
    {t : ℕ} (ht : 0 < t) {nZ : ℕ} (zSample : Fin nZ → 𝒵) (u : H)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ,
        Module.End.HasEigenvalue (RKHS.empiricalCovOp H zSample : Module.End ℝ H) μ →
          |ContinuousLinearMap.landweberFilter δ t μ| ≤ C :=
      ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous _
        (ContinuousLinearMap.continuous_landweberFilter δ t)) :
    ‖((1 : H →L[ℝ] H) - (RKHS.empiricalCovOp H zSample).comp
        (compactFunCalc (RKHS.empiricalCovOp H zSample)
          (RKHS.isCompactOperator_empiricalCovOp H zSample)
          (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
          (ContinuousLinearMap.landweberFilter δ t) hbd))
        (((RKHS.empiricalCovOp H zSample) ^ ν) u)‖ ≤
      ‖u‖ * (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) :=
  norm_one_sub_landweber_apply_rpow_le (RKHS.isCompactOperator_empiricalCovOp H zSample)
    (RKHS.nonneg_empiricalCovOp H zSample) hκ (RKHS.opNorm_empiricalCovOp_le zSample hbound) hmin
    hδ0 hδ1 hν ht u hbd

/-- **Repaired population `L²(Z)` Landweber bias decay**: for
`L_{L2} = RKHS.integralOpL2 H μZ hκ.le hbound hmeas` assumed compact (`IsCompactOperator L_{L2}`),
under `k(z, z) ≤ κ ^ 2` (`0 < κ`), uniformly positive step sizes `0 < δmin ≤ δ i ≤ (κ ^ 2)⁻¹`,
`ν > 0`, and `t > 0`,
`‖(I - L_{L2} g_t(L_{L2})) (L_{L2} ^ ν u)‖ ≤ ‖u‖ * (ν / (e * δmin)) ^ ν * t ^ (-ν)`. -/
theorem norm_one_sub_landweber_integralOpL2_apply_rpow_le {𝒵 H : Type*} [MeasurableSpace 𝒵]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {κ δmin : ℝ} (hκ : 0 < κ)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    (hLc : IsCompactOperator (RKHS.integralOpL2 H μZ hκ.le hbound hmeas))
    (hmin : 0 < δmin) {δ : ℕ → ℝ} (hδ0 : ∀ i, δmin ≤ δ i) (hδ1 : ∀ i, δ i ≤ (κ ^ 2)⁻¹)
    {ν : ℝ} (hν : 0 < ν) {t : ℕ} (ht : 0 < t) (u : Lp ℝ 2 μZ)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ,
        Module.End.HasEigenvalue
            (RKHS.integralOpL2 H μZ hκ.le hbound hmeas : Module.End ℝ (Lp ℝ 2 μZ)) μ →
          |ContinuousLinearMap.landweberFilter δ t μ| ≤ C :=
      ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous _
        (ContinuousLinearMap.continuous_landweberFilter δ t)) :
    ‖((1 : Lp ℝ 2 μZ →L[ℝ] Lp ℝ 2 μZ) -
        (RKHS.integralOpL2 H μZ hκ.le hbound hmeas).comp
          (compactFunCalc (RKHS.integralOpL2 H μZ hκ.le hbound hmeas) hLc
            (RKHS.isSelfAdjoint_integralOpL2 hκ.le hbound hmeas)
            (ContinuousLinearMap.landweberFilter δ t) hbd))
        (((RKHS.integralOpL2 H μZ hκ.le hbound hmeas) ^ ν) u)‖ ≤
      ‖u‖ * (ν / (Real.exp 1 * δmin)) ^ ν * (t : ℝ) ^ (-ν) :=
  norm_one_sub_landweber_apply_rpow_le hLc (RKHS.nonneg_integralOpL2 hκ.le hbound hmeas) hκ
    (RKHS.opNorm_integralOpL2_le hκ.le hbound hmeas) hmin hδ0 hδ1 hν ht u hbd

end LandweberBias

end Landweber

end Papers.arxiv_2605_09717
