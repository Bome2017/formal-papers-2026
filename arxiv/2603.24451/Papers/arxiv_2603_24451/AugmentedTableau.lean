module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Driscoll, Sigal Gottlieb, Zachary J.
   Grant, César Herrera, Tej Sai Kakumanu, Michael H. Sawicki, Monica Stephens, "Stable
   corrections for perturbed diagonally implicit Runge--Kutta methods", arXiv:2603.24451,
   https://arxiv.org/abs/2603.24451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2603_24451.ConcreteSchemes
public import Papers.arxiv_2603_24451.GeneralErrorBound
public import Papers.arxiv_2603_24451.StabilizedIterations

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Concrete Constant Specialization, Augmented Butcher Tableau, and Stabilized Order Bounds

Closed-form specialization of `stageK`, `stageC`, `errorTheta`, and `errorOmega` to IMR and
SDIRK3, stage-defect vector perturbation bounds, stacked `(s * (m + 1))`-stage Butcher tableau for
stabilized-corrected DIRK methods, exact block collapse of propagation constants, single-step and
final-time `O(dt^p)` perturbation bounds, and stiff non-vacuity under standard Lean axioms.

## Source correspondence & errata
- `main.tex` (`arXiv:2603.24451`, `main.tex:454-621, 1380-1436`).
- Errata: None in this module.
-/

public section
namespace Papers.arxiv_2603_24451
open scoped Matrix

section ConcreteConstantBridge
/-- The stage propagation matrix of `implicitMidpointTableau` vanishes identically. -/
@[simp, grind =] theorem stagePropMatrix_implicitMidpointTableau :
    stagePropMatrix implicitMidpointTableau = 0 := by
  ext i j; exact stagePropMatrix_eq_zero_of_le implicitMidpointTableau_isDiagonallyImplicit
    implicitMidpointTableau_hasPositiveDiag (le_of_eq (Subsingleton.elim i j))
/-- Initial-error amplification constant `K_0 = 1` for `implicitMidpointTableau`. -/
@[simp, grind =] theorem stageK_implicitMidpointTableau :
    stageK implicitMidpointTableau 0 = 1 := by simp [stageK_apply]
/-- Stage perturbation constant `C_0 = (1 / 2) * hBound 0` for `implicitMidpointTableau`. -/
@[simp, grind =] theorem stageC_implicitMidpointTableau (hBound : Fin 1 → ℝ) :
    stageC implicitMidpointTableau hBound 0 = (1 / 2) * hBound 0 := by simp [stageC_apply]
/-- Linear error growth factor `Θ = (1 / 2) * ε₁` for `implicitMidpointTableau`. -/
@[simp] theorem errorTheta_implicitMidpointTableau (ε₁ : ℝ) :
    errorTheta implicitMidpointTableau (fun _ ↦ ε₁) = (1 / 2) * ε₁ := by
  rw [errorTheta_def, Fin.sum_univ_one]; simp; ring
/-- Quadratic error growth factor `Ω = (1 / 4) * ε₁ ^ 2` for `implicitMidpointTableau`. -/
@[simp] theorem errorOmega_implicitMidpointTableau (ε₁ : ℝ) :
    errorOmega implicitMidpointTableau (fun _ ↦ ε₁) (fun _ ↦ ε₁) = (1 / 4) * ε₁ ^ 2 := by
  rw [errorOmega_def, Fin.sum_univ_one]; simp; ring
/-- Stiff step-size threshold `2 Ω / (L Θ^2) = 2 / L` for `implicitMidpointTableau`. -/
theorem threshold_implicitMidpointTableau {ε₁ L : ℝ} (hε : ε₁ ≠ 0) (hL : L ≠ 0) :
    2 * errorOmega implicitMidpointTableau (fun _ ↦ ε₁) (fun _ ↦ ε₁) /
      (L * errorTheta implicitMidpointTableau (fun _ ↦ ε₁) ^ 2) = 2 / L := by
  rw [errorOmega_implicitMidpointTableau, errorTheta_implicitMidpointTableau]; field_simp; ring
private lemma sdirk3_dirk : sdirk3Tableau.IsDiagonallyImplicit :=
  sdirk3Tableau_hasPerturbedDIRKCoeffs.isDiagonallyImplicit
private lemma sdirk3Tableau_matrix_inv_zero_zero :
    sdirk3Tableau.matrix⁻¹ 0 0 = sdirk3Gamma⁻¹ := by
  have h00 := congr_fun (congr_fun (Matrix.mul_nonsing_inv sdirk3Tableau.matrix
    (sdirk3Tableau_hasPositiveDiag.isUnit_det sdirk3_dirk)) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, sdirk3Tableau_matrix_zero_zero,
    sdirk3Tableau_matrix_zero_one, zero_mul, add_zero, Matrix.one_apply_eq] at h00
  exact eq_inv_of_mul_eq_one_right h00
/-- Entry `(0, 0)` of `stagePropMatrix sdirk3Tableau` vanishes. -/
@[simp, grind =] theorem stagePropMatrix_sdirk3Tableau_zero_zero :
    stagePropMatrix sdirk3Tableau 0 0 = 0 :=
  stagePropMatrix_eq_zero_of_le sdirk3_dirk sdirk3Tableau_hasPositiveDiag le_rfl
/-- Entry `(0, 1)` of `stagePropMatrix sdirk3Tableau` vanishes. -/
@[simp, grind =] theorem stagePropMatrix_sdirk3Tableau_zero_one :
    stagePropMatrix sdirk3Tableau 0 1 = 0 :=
  stagePropMatrix_eq_zero_of_le sdirk3_dirk sdirk3Tableau_hasPositiveDiag (by decide)
/-- Entry `(1, 1)` of `stagePropMatrix sdirk3Tableau` vanishes. -/
@[simp, grind =] theorem stagePropMatrix_sdirk3Tableau_one_one :
    stagePropMatrix sdirk3Tableau 1 1 = 0 :=
  stagePropMatrix_eq_zero_of_le sdirk3_dirk sdirk3Tableau_hasPositiveDiag le_rfl
/-- Subdiagonal entry `(1, 0)` of `stagePropMatrix sdirk3Tableau` equals `(2 γ - 1) / γ`. -/
@[simp, grind =] theorem stagePropMatrix_sdirk3Tableau_one_zero :
    stagePropMatrix sdirk3Tableau 1 0 = (2 * sdirk3Gamma - 1) / sdirk3Gamma := by
  rw [stagePropMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, diagMatrixPart_apply, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte,
    sub_zero, sub_self, zero_mul, add_zero, sdirk3Tableau_matrix_one_zero,
    sdirk3Tableau_matrix_inv_zero_zero, ← div_eq_mul_inv, abs_div, abs_one_sub_two_sdirk3Gamma,
    abs_of_pos sdirk3Gamma_pos]
/-- First-stage initial-error amplification factor `K_0 = 1` for `sdirk3Tableau`. -/
@[simp, grind =] theorem stageK_sdirk3Tableau_zero : stageK sdirk3Tableau 0 = 1 := by
  rw [stageK_apply, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Second-stage initial-error amplification factor `K_1 = (5 γ - 2) / γ` for `sdirk3Tableau`. -/
@[simp, grind =] theorem stageK_sdirk3Tableau_one :
    stageK sdirk3Tableau 1 = (5 * sdirk3Gamma - 2) / sdirk3Gamma := by
  have hne := sdirk3Gamma_pos.ne'
  rw [stageK_apply, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stagePropMatrix_sdirk3Tableau_one_zero,
    stagePropMatrix_sdirk3Tableau_one_one, onesVec_apply, mul_one, add_zero]; field_simp; ring
/-- First-stage perturbation constant `C_0 = γ * hBound 0` for `sdirk3Tableau`. -/
@[simp, grind =] theorem stageC_sdirk3Tableau_zero (hBound : Fin 2 → ℝ) :
    stageC sdirk3Tableau hBound 0 = sdirk3Gamma * hBound 0 := by
  rw [stageC_apply, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Second-stage perturbation constant `C_1 = (4 γ - 2) * hBound 0 + γ * hBound 1` for
SDIRK3. -/
@[simp, grind =] theorem stageC_sdirk3Tableau_one (hBound : Fin 2 → ℝ) :
    stageC sdirk3Tableau hBound 1 =
      (4 * sdirk3Gamma - 2) * hBound 0 + sdirk3Gamma * hBound 1 := by
  have hne := sdirk3Gamma_pos.ne'
  rw [stageC_apply, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  simp only [sdirk3Tableau_matrix_one_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    stagePropMatrix_sdirk3Tableau_one_zero, stagePropMatrix_sdirk3Tableau_one_one,
    diagMatrixPart_apply, ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1),
    sdirk3Tableau_matrix_zero_zero, zero_mul, add_zero]; field_simp; ring
/-- Linear error growth factor `Θ = (3 γ - 1) * ε_max` for `sdirk3Tableau`. -/
@[simp] theorem errorTheta_sdirk3Tableau (ε_max : ℝ) :
    errorTheta sdirk3Tableau (fun _ ↦ ε_max) = (3 * sdirk3Gamma - 1) * ε_max := by
  have hne := sdirk3Gamma_pos.ne'; rw [errorTheta_def, Fin.sum_univ_two]
  simp only [sdirk3Tableau_weights_apply, sdirk3Tableau_matrix_zero_zero,
    sdirk3Tableau_matrix_one_one, stageK_sdirk3Tableau_zero, stageK_sdirk3Tableau_one]
  field_simp; ring
/-- Quadratic error growth factor `Ω = γ * (3 γ - 1) * ε_max ^ 2` for `sdirk3Tableau`. -/
@[simp] theorem errorOmega_sdirk3Tableau (ε_max : ℝ) :
    errorOmega sdirk3Tableau (fun _ ↦ ε_max) (fun _ ↦ ε_max) =
      sdirk3Gamma * (3 * sdirk3Gamma - 1) * ε_max ^ 2 := by
  rw [errorOmega_def, Fin.sum_univ_two]
  simp only [sdirk3Tableau_weights_apply, sdirk3Tableau_matrix_zero_zero,
    sdirk3Tableau_matrix_one_one, stageC_sdirk3Tableau_zero, stageC_sdirk3Tableau_one]; ring
/-- Stiff step-size threshold `2 Ω / (L Θ^2) = 2 γ / ((3 γ - 1) L)` for `sdirk3Tableau`. -/
theorem threshold_sdirk3Tableau {ε_max L : ℝ} (hε : ε_max ≠ 0) (hL : L ≠ 0) :
    2 * errorOmega sdirk3Tableau (fun _ ↦ ε_max) (fun _ ↦ ε_max) /
      (L * errorTheta sdirk3Tableau (fun _ ↦ ε_max) ^ 2) =
      2 * sdirk3Gamma / ((3 * sdirk3Gamma - 1) * L) := by
  have h3γ := three_sdirk3Gamma_sub_one_pos.ne'
  rw [errorOmega_sdirk3Tableau, errorTheta_sdirk3Tableau]; field_simp
end ConcreteConstantBridge

section StageDefectVector
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Perturbed DIRK internal stage equations with an indexed stage-defect vector `hVec`. -/
def IsPerturbedStageVector (T : ButcherTableau N) (f : E → E) (dt : ℝ) (y_n : E)
    (yStage hVec : Fin N → E) : Prop :=
  ∀ u, yStage u = y_n + dt • (∑ v ∈ Finset.Iic u, T.matrix u v • f (yStage v)) -
    (dt * T.matrix u u) • hVec u
/-- Definitional unfolding of `IsPerturbedStageVector`. -/
lemma isPerturbedStageVector_def (T : ButcherTableau N) (f : E → E) (dt : ℝ) (y_n : E)
    (yStage hVec : Fin N → E) : IsPerturbedStageVector T f dt y_n yStage hVec =
      ∀ u, yStage u = y_n + dt • (∑ v ∈ Finset.Iic u, T.matrix u v • f (yStage v)) -
        (dt * T.matrix u u) • hVec u := by rfl
@[simp, grind =] lemma isPerturbedStageVector_iff {T : ButcherTableau N} {f : E → E} {dt : ℝ}
    {y_n : E} {yStage hVec : Fin N → E} : IsPerturbedStageVector T f dt y_n yStage hVec ↔
      ∀ u, yStage u = y_n + dt • (∑ v ∈ Finset.Iic u, T.matrix u v • f (yStage v)) -
        (dt * T.matrix u u) • hVec u := by rfl
/-- Every state-dependent `IsMPDIRKStageSolution` induces `IsPerturbedStageVector`. -/
theorem IsMPDIRKStageSolution.isPerturbedStageVector {T : ButcherTableau N} {f fApprox : E → E}
    {dt : ℝ} {y_n : E} {yStage : Fin N → E}
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage) :
    IsPerturbedStageVector T f dt y_n yStage (fun u ↦ perturbation f fApprox (yStage u)) :=
  hy.stage_eq_sum_Iic_sub_perturbation
private lemma stage_error_eq_sum_univ_of_stageVector {T : ButcherTableau N}
    (hdirk : T.IsDiagonallyImplicit) {f : E → E} {dt : ℝ} {z_n y_n : E}
    {zStage yStage hVec : Fin N → E} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsPerturbedStageVector T f dt y_n yStage hVec) (u : Fin N) :
    zStage u - yStage u = (z_n - y_n) +
      ∑ v, T.matrix u v • (dt • (f (zStage v) - f (yStage v))) +
        (dt * T.matrix u u) • hVec u := by
  have hzu := (ButcherTableau.isStageSolution_iff_forall.mp hz u).symm
  have hyu := isPerturbedStageVector_iff.mp hy u
  rw [Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
    rw [ButcherTableau.isDiagonallyImplicit_iff.mp hdirk u v (not_le.mp (by simpa using hv)),
      zero_smul]] at hyu
  have hsum : dt • (∑ v, T.matrix u v • f (zStage v)) - dt • (∑ v, T.matrix u v • f (yStage v)) =
      ∑ v, T.matrix u v • (dt • (f (zStage v) - f (yStage v))) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_sub, smul_comm]
  rw [← hsum]; nth_rw 1 [hzu, hyu]; abel

section InnerProductBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ButcherTableau N}
  {f : H → H} {L dt : ℝ} {ε hBound : Fin N → ℝ} {z_n y_n : H} {zStage yStage hVec : Fin N → H}
/-- Single-step squared norm perturbation error bound for `IsPerturbedStageVector`. -/
theorem norm_step_error_sq_le_of_stageVector (hdirk : T.IsDiagonallyImplicit)
    (hdiag : ∀ u, 0 ≤ T.matrix u u) (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hz : T.IsStageSolution f dt z_n zStage) (hy : IsPerturbedStageVector T f dt y_n yStage hVec)
    (hpert : ∀ u, ‖hVec u‖ ≤ ε u) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 ≤ ‖z_n - y_n‖ ^ 2 +
      2 * dt ^ 2 * L * ∑ u, ε u * T.weights u * T.matrix u u * ‖zStage u - yStage u‖ := by
  let d0 : H := z_n - y_n; let ψ : Fin N → H := fun u ↦ dt • (f (zStage u) - f (yStage u))
  have hd0 : ∀ u, d0 = ((zStage u - yStage u) - (dt * T.matrix u u) • hVec u) -
      ∑ v, T.matrix u v • ψ v := fun u ↦ by
    rw [stage_error_eq_sum_univ_of_stageVector hdirk hz hy u]; dsimp only [d0, ψ]; abel
  have hpol : ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 =
      ‖d0‖ ^ 2 - (∑ u, ∑ v, T.burrageButcherMatrix u v * @inner ℝ H _ (ψ u) (ψ v)) +
        2 * ∑ u, T.weights u *
          @inner ℝ H _ (ψ u) ((zStage u - yStage u) - (dt * T.matrix u u) • hVec u) := by
    rw [show T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage = d0 + ∑ u, T.weights u • ψ u
        by rw [step_error_eq, Finset.smul_sum]; simp_rw [smul_comm dt]; rfl,
      @norm_add_sq_real H, ← real_inner_self_eq_norm_sq (∑ u, T.weights u • ψ u), inner_sum]
    simp_rw [real_inner_smul_right]
    have hterm : ∀ u, T.weights u * @inner ℝ H _ d0 (ψ u) =
        T.weights u * @inner ℝ H _ (ψ u) ((zStage u - yStage u) - (dt * T.matrix u u) • hVec u) -
          ∑ v, T.weights u * T.matrix u v * @inner ℝ H _ (ψ u) (ψ v) := fun u ↦ by
      nth_rw 1 [hd0 u]; rw [inner_sub_left, real_inner_comm _ (ψ u), sum_inner]
      simp_rw [real_inner_smul_left, real_inner_comm _ (ψ u), mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap : (∑ u, ∑ v, T.weights v * T.matrix v u * @inner ℝ H _ (ψ u) (ψ v)) =
        ∑ u, ∑ v, T.weights u * T.matrix u v * @inner ℝ H _ (ψ u) (ψ v) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]
    have hquad : @inner ℝ H _ (∑ u, T.weights u • ψ u) (∑ u, T.weights u • ψ u) =
        ∑ u, ∑ v, (T.weights u * T.weights v) * @inner ℝ H _ (ψ u) (ψ v) := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]; rw [hquad]
    simp_rw [ButcherTableau.burrageButcherMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hswap]; ring
  rw [hpol]; have halg' := ButcherTableau.isAlgebraicallyStable_iff.mp halg
  have hM := halg'.2.sum_inner_nonneg ψ
  have hsum_le : (∑ u, T.weights u *
        @inner ℝ H _ (ψ u) ((zStage u - yStage u) - (dt * T.matrix u u) • hVec u)) ≤
      dt ^ 2 * L * ∑ u, ε u * T.weights u * T.matrix u u * ‖zStage u - yStage u‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
    have hb_u := halg'.1 u; have ha_u := hdiag u; dsimp only [ψ]
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
    have hdiss := mul_nonpos_of_nonneg_of_nonpos hdt
      (hcontr.inner_sub_left_le_zero (zStage u) (yStage u))
    have hcs := ((neg_le_abs _).trans (abs_real_inner_le_norm (f (zStage u) - f (yStage u))
      (hVec u))).trans (mul_le_mul (hlip (zStage u) (yStage u)) (hpert u) (norm_nonneg _)
        (mul_nonneg hL (norm_nonneg _)))
    linarith [mul_nonpos_of_nonneg_of_nonpos hb_u hdiss, mul_le_mul_of_nonneg_left hcs
      (show 0 ≤ T.weights u * dt * (dt * T.matrix u u) by positivity)]
  dsimp only [d0] at hM ⊢; linarith
/-- Internal stage error bound for `IsPerturbedStageVector` under `HasPositiveDiag T`. -/
theorem norm_stage_error_le_of_stageVector (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (hcontr : IsContractive f) (hdt : 0 ≤ dt)
    (hz : T.IsStageSolution f dt z_n zStage) (hy : IsPerturbedStageVector T f dt y_n yStage hVec)
    (hpert : ∀ u, ‖hVec u‖ ≤ hBound u) (u : Fin N) :
    ‖zStage u - yStage u‖ ≤ stageK T u * ‖z_n - y_n‖ + dt * stageC T hBound u := by
  let d0 : H := z_n - y_n; let eStage : Fin N → H := fun k ↦ zStage k - yStage k
  let ψ : Fin N → H := fun k ↦ dt • (f (zStage k) - f (yStage k))
  let q : Fin N → H := fun k ↦ (dt * T.matrix k k) • hVec k
  let R := (T.matrix - diagMatrixPart T.matrix) * T.matrix⁻¹; let P := stagePropMatrix T
  have heq : ∀ k, (∑ j, T.matrix k j • ψ j) = eStage k - d0 - q k := fun k ↦ by
    dsimp only [eStage, d0, q]; rw [stage_error_eq_sum_univ_of_stageVector hdirk hz hy k]; abel
  have hRA : ∀ k, (∑ j, (T.matrix k j - diagMatrixPart T.matrix k j) • ψ j) =
      ∑ m, R k m • (eStage m - d0 - q m) := fun k ↦ by
    have hmul : R * T.matrix = T.matrix - diagMatrixPart T.matrix := by
      dsimp only [R]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hpos.isUnit_det hdirk), Matrix.mul_one]
    have hentry : ∀ j, T.matrix k j - diagMatrixPart T.matrix k j = ∑ m, R k m * T.matrix m j :=
      fun j ↦ by simpa [Matrix.sub_apply, Matrix.mul_apply] using
        (congr_fun (congr_fun hmul k) j).symm
    simp_rw [hentry, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.smul_sum, heq m]
  have hcomp : ∀ k, ‖eStage k‖ ≤ ((1 + P) *ᵥ onesVec N) k * ‖d0‖ + (P *ᵥ fun m ↦ ‖eStage m‖) k +
      dt * ((1 + P) *ᵥ (diagMatrixPart T.matrix *ᵥ hBound)) k := fun k ↦ by
    have hmon := prop1_norm_sub_le_of_isContractive hcontr
      (mul_nonneg hdt (hpos.diag_nonneg k)) (yStage k) (zStage k)
    have hident : eStage k - (dt * T.matrix k k) • (f (zStage k) - f (yStage k)) =
        ∑ m, ((1 - R) k m • (d0 + q m) + R k m • eStage m) := by
      have hpsi_k : (dt * T.matrix k k) • (f (zStage k) - f (yStage k)) =
          ∑ j, diagMatrixPart T.matrix k j • ψ j := by
        simp [diagMatrixPart_apply, ψ, smul_smul, mul_comm dt]
      have hcomb : (∑ j, T.matrix k j • ψ j) - ∑ j, diagMatrixPart T.matrix k j • ψ j =
          ∑ m, R k m • (eStage m - d0 - q m) := by
        rw [← Finset.sum_sub_distrib]; simp_rw [← sub_smul]; exact hRA k
      have hrhs : (∑ m, ((1 - R) k m • (d0 + q m) + R k m • eStage m)) =
          d0 + q k + ∑ m, R k m • (eStage m - d0 - q m) := by
        simp only [Finset.sum_add_distrib, Matrix.sub_apply, sub_smul, Matrix.one_apply, ite_smul,
          one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, smul_add, smul_sub]; abel
      rw [hrhs, ← hcomb, hpsi_k, heq k]; abel
    have h1R_abs : ∀ m, |(1 - R) k m| = (1 + P) k m :=
      abs_one_sub_sub_diagMatrixPart_mul_inv_apply hdirk hpos k
    have hterm_le : ∀ m, ‖(1 - R) k m • (d0 + q m) + R k m • eStage m‖ ≤
        (1 + P) k m * ‖d0‖ + P k m * ‖eStage m‖ +
          dt * ((1 + P) k m * (diagMatrixPart T.matrix *ᵥ hBound) m) := fun m ↦ by
      have hqm : ‖q m‖ ≤ dt * (diagMatrixPart T.matrix *ᵥ hBound) m := by
        rw [diagMatrixPart_mulVec_apply, ← mul_assoc]; dsimp only [q]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdt (hpos.diag_nonneg m))]
        exact mul_le_mul_of_nonneg_left (hpert m) (mul_nonneg hdt (hpos.diag_nonneg m))
      have ha := norm_add_le ((1 - R) k m • (d0 + q m)) (R k m • eStage m)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h1R_abs m,
        ← stagePropMatrix_apply] at ha
      nlinarith [ha, mul_le_mul_of_nonneg_left ((norm_add_le d0 (q m)).trans
        (add_le_add_right hqm ‖d0‖)) (h1R_abs m ▸ abs_nonneg _)]
    have hsum_le := ((hident ▸ hmon).trans (norm_sum_le Finset.univ _)).trans
      (Finset.sum_le_sum fun m _ ↦ hterm_le m)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.mulVec,
      dotProduct, onesVec_apply, mul_one] at hsum_le ⊢
    exact hsum_le
  let M_sum := ∑ ℓ ∈ Finset.range N, P ^ ℓ; let w : Fin N → ℝ := fun m ↦ ‖eStage m‖
  let rhs : Fin N → ℝ := fun k ↦
    ((1 + P) *ᵥ onesVec N) k * ‖d0‖ + dt * ((1 + P) *ᵥ (diagMatrixPart T.matrix *ᵥ hBound)) k
  have h1Pw : ∀ k, ((1 - P) *ᵥ w) k ≤ rhs k := fun k ↦ by
    have hk := hcomp k; simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, w, rhs]
    linarith
  have hmul_le : (M_sum *ᵥ ((1 - P) *ᵥ w)) u ≤ (M_sum *ᵥ rhs) u := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h1Pw k) (by
      simp only [M_sum, Matrix.sum_apply]
      exact Finset.sum_nonneg fun ℓ _ ↦ stagePropMatrix_pow_nonneg T ℓ u k)
  have hlhs : (M_sum *ᵥ ((1 - P) *ᵥ w)) u = ‖zStage u - yStage u‖ := by
    rw [Matrix.mulVec_mulVec, geom_sum_stagePropMatrix_mul_one_sub hdirk hpos, Matrix.one_mulVec]
  have hrhs : (M_sum *ᵥ rhs) u = stageK T u * ‖d0‖ + dt * stageC T hBound u := by
    rw [show rhs = ‖d0‖ • ((1 + P) *ᵥ onesVec N) + dt • ((1 + P) *ᵥ
        (diagMatrixPart T.matrix *ᵥ hBound)) by ext k; simp [rhs, mul_comm],
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, geom_sum_stagePropMatrix_mul_one_add hdirk hpos]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, onesVec_apply, diagMatrixPart_mulVec_apply, stageK_apply, stageC_apply]
    ring
  rwa [hlhs, hrhs] at hmul_le
private lemma norm_step_error_sq_combined_stageVector (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hz : T.IsStageSolution f dt z_n zStage) (hy : IsPerturbedStageVector T f dt y_n yStage hVec)
    (hε : ∀ u, ‖hVec u‖ ≤ ε u) (hh : ∀ u, ‖hVec u‖ ≤ hBound u) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ^ 2 ≤
      (‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε) ^ 2 +
        dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) := by
  have h1 := norm_step_error_sq_le_of_stageVector hdirk hpos.diag_nonneg halg hdt hL hcontr hlip
    hz hy hε
  have halg' := ButcherTableau.isAlgebraicallyStable_iff.mp halg
  have hsum : (∑ u, ε u * T.weights u * T.matrix u u * ‖zStage u - yStage u‖) ≤
      errorTheta T ε * ‖z_n - y_n‖ + dt * errorOmega T ε hBound :=
    (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
      (norm_stage_error_le_of_stageVector hdirk hpos hcontr hdt hz hy hh u)
      (mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hε u)) (halg'.1 u))
        (hpos.diag_nonneg u))).trans_eq <| by
      simp only [errorTheta_def, errorOmega_def, Finset.sum_mul, Finset.mul_sum, mul_add]
      rw [Finset.sum_add_distrib]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * dt ^ 2 * L by positivity),
    show ‖z_n - y_n‖ ^ 2 + 2 * dt ^ 2 * L * (errorTheta T ε * ‖z_n - y_n‖ +
      dt * errorOmega T ε hBound) = (‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε) ^ 2 +
      dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) by ring]
/-- Unconditional single-step perturbation error bound for `IsPerturbedStageVector`. -/
theorem norm_step_error_le_of_stageVector (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hz : T.IsStageSolution f dt z_n zStage) (hy : IsPerturbedStageVector T f dt y_n yStage hVec)
    (hε : ∀ u, ‖hVec u‖ ≤ ε u) (hh : ∀ u, ‖hVec u‖ ≤ hBound u) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε +
        dt * Real.sqrt (2 * errorOmega T ε hBound * L * dt) := by
  have hcomb := norm_step_error_sq_combined_stageVector hdirk hpos halg hdt hL hcontr hlip hz hy
    hε hh
  have halg' := ButcherTableau.isAlgebraicallyStable_iff.mp halg
  have hθ := errorTheta_nonneg T (fun u ↦ (norm_nonneg _).trans (hε u)) halg'.1 hpos.diag_nonneg
  have hω := errorOmega_nonneg T (fun u ↦ (norm_nonneg _).trans (hε u)) halg'.1 hpos.diag_nonneg
    (fun u ↦ (norm_nonneg _).trans (hh u))
  have hrt : 0 ≤ dt * Real.sqrt (2 * errorOmega T ε hBound * L * dt) := by positivity
  have hA : 0 ≤ ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε := by positivity
  refine (abs_le_of_sq_le_sq' ?_ (add_nonneg hA hrt)).2
  have hsq : (dt * Real.sqrt (2 * errorOmega T ε hBound * L * dt)) ^ 2 =
      2 * dt ^ 3 * L * errorOmega T ε hBound := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith [hsq, mul_nonneg hA hrt, show 0 ≤ dt ^ 4 * L ^ 2 * errorTheta T ε ^ 2 by positivity]
/-- Stiff single-step perturbation error bound for `IsPerturbedStageVector`. -/
theorem norm_step_error_le_of_mul_le_stageVector (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hmul : 2 * errorOmega T ε hBound ≤ dt * L * errorTheta T ε ^ 2)
    (hz : T.IsStageSolution f dt z_n zStage) (hy : IsPerturbedStageVector T f dt y_n yStage hVec)
    (hε : ∀ u, ‖hVec u‖ ≤ ε u) (hh : ∀ u, ‖hVec u‖ ≤ hBound u) :
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + dt ^ 2 * L * errorTheta T ε := by
  have hcomb := norm_step_error_sq_combined_stageVector hdirk hpos halg hdt hL hcontr hlip hz hy
    hε hh
  have hθ := errorTheta_nonneg T (fun u ↦ (norm_nonneg _).trans (hε u))
    (ButcherTableau.isAlgebraicallyStable_iff.mp halg).1 hpos.diag_nonneg
  have hrem : dt ^ 3 * L * (2 * errorOmega T ε hBound - dt * L * errorTheta T ε ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
end InnerProductBounds
end StageDefectVector

section AugmentedButcherTableau
variable {s m : ℕ}
/-- Lexicographic flattened stage-sweep index `finProdFinEquiv (i, k) : Fin (s * (m + 1))`. -/
def augIndex (i : Fin s) (k : Fin (m + 1)) : Fin (s * (m + 1)) := finProdFinEquiv (i, k)
/-- Definitional unfolding of `augIndex`. -/
lemma augIndex_def (i : Fin s) (k : Fin (m + 1)) :
    augIndex i k = finProdFinEquiv (i, k) := by rfl
/-- Underlying `ℕ`-value of `augIndex i k`. -/
lemma val_augIndex (i : Fin s) (k : Fin (m + 1)) :
    (augIndex i k).1 = k.1 + (m + 1) * i.1 := by rfl
/-- Inverse equivalence evaluation `finProdFinEquiv.symm (augIndex i k) = (i, k)`. -/
lemma finProdFinEquiv_symm_augIndex (i : Fin s) (k : Fin (m + 1)) :
    finProdFinEquiv.symm (augIndex i k) = (i, k) := finProdFinEquiv.symm_apply_apply (i, k)
/-- Inverse evaluation `augIndex (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = u`. -/
lemma augIndex_symm (u : Fin (s * (m + 1))) :
    augIndex (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = u := by
  rw [augIndex_def, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
/-- Canonical `divNat`/`modNat` inverse identity for `augIndex`. -/
@[simp, grind =] lemma augIndex_divNat_modNat (u : Fin (s * (m + 1))) :
    augIndex u.divNat u.modNat = u := by
  simpa using augIndex_symm u
@[simp] lemma augIndex_inj {i j : Fin s} {k r : Fin (m + 1)} :
    augIndex i k = augIndex j r ↔ i = j ∧ k = r := by
  rw [augIndex_def, augIndex_def, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]
private lemma forall_augIndex {P : Fin (s * (m + 1)) → Prop} :
    (∀ u, P u) ↔ ∀ (i : Fin s) (k : Fin (m + 1)), P (augIndex i k) :=
  ⟨fun h i k ↦ h (augIndex i k), fun h u ↦ augIndex_symm u ▸ h _ _⟩
private lemma augIndex_lt_iff {i j : Fin s} {k r : Fin (m + 1)} :
    augIndex i k < augIndex j r ↔ i < j ∨ (i = j ∧ k < r) := by
  rw [Fin.lt_def, val_augIndex, val_augIndex]; refine ⟨fun hlt ↦ ?_, ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl hij
    · exact Or.inr ⟨rfl, Fin.lt_def.mpr (by omega)⟩
    · have hmul := Nat.mul_le_mul_left (m + 1) hji; rw [Nat.mul_succ] at hmul; omega
  · rintro (hij | ⟨rfl, hkr⟩)
    · have hmul := Nat.mul_le_mul_left (m + 1) hij; rw [Nat.mul_succ] at hmul; omega
    · have _ : k.1 < r.1 := hkr; omega
private lemma sum_augIndex {M : Type*} [AddCommMonoid M] (g : Fin (s * (m + 1)) → M) :
    (∑ u, g u) = ∑ i : Fin s, ∑ k : Fin (m + 1), g (augIndex i k) := by
  rw [← Equiv.sum_comp finProdFinEquiv g, Fintype.sum_prod_type]; rfl
/-- Flattens a doubly-indexed stage-sweep family `X : Fin s → Fin (m + 1) → α` along
`augIndex`. -/
def augFlatten {α : Type*} (X : Fin s → Fin (m + 1) → α) (u : Fin (s * (m + 1))) : α :=
  X (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
/-- Definitional unfolding of `augFlatten`. -/
lemma augFlatten_def {α : Type*} (X : Fin s → Fin (m + 1) → α) :
    augFlatten X = fun u ↦ X (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by rfl
@[simp, grind =] lemma augFlatten_augIndex {α : Type*} (X : Fin s → Fin (m + 1) → α)
    (i : Fin s) (k : Fin (m + 1)) : augFlatten X (augIndex i k) = X i k := by
  rw [augFlatten_def]; dsimp only; rw [finProdFinEquiv_symm_augIndex]
/-- Stacked `(s * (m + 1))`-stage Butcher tableau for `m` correction sweeps per stage. -/
def augmentedTableau (T : ButcherTableau s) (m : ℕ) : ButcherTableau (s * (m + 1)) :=
  ⟨Matrix.of fun u v ↦
    let ik := finProdFinEquiv.symm u; let jr := finProdFinEquiv.symm v
    if jr.1 < ik.1 ∧ jr.2 = Fin.last m then T.matrix ik.1 jr.1
    else if ik.1 = jr.1 ∧ ik.2 = jr.2 then T.matrix ik.1 ik.1 else 0,
   fun u ↦ if (finProdFinEquiv.symm u).2 = Fin.last m then
     T.weights (finProdFinEquiv.symm u).1 else 0,
   fun u ↦ T.nodes (finProdFinEquiv.symm u).1⟩
/-- Definitional unfolding of `augmentedTableau`. -/
lemma augmentedTableau_def (T : ButcherTableau s) (m : ℕ) : augmentedTableau T m =
    ⟨Matrix.of fun u v ↦
      let ik := finProdFinEquiv.symm u; let jr := finProdFinEquiv.symm v
      if jr.1 < ik.1 ∧ jr.2 = Fin.last m then T.matrix ik.1 jr.1
      else if ik.1 = jr.1 ∧ ik.2 = jr.2 then T.matrix ik.1 ik.1 else 0,
     fun u ↦ if (finProdFinEquiv.symm u).2 = Fin.last m then
       T.weights (finProdFinEquiv.symm u).1 else 0,
     fun u ↦ T.nodes (finProdFinEquiv.symm u).1⟩ := by rfl
@[simp, grind =] lemma augmentedTableau_matrix_augIndex (T : ButcherTableau s) (m : ℕ)
    (i j : Fin s) (k r : Fin (m + 1)) :
    (augmentedTableau T m).matrix (augIndex i k) (augIndex j r) =
      if j < i ∧ r = Fin.last m then T.matrix i j
      else if i = j ∧ k = r then T.matrix i i else 0 := by
  rw [augmentedTableau_def]; dsimp only [Matrix.of_apply]
  rw [finProdFinEquiv_symm_augIndex, finProdFinEquiv_symm_augIndex]
@[simp, grind =] lemma augmentedTableau_weights_augIndex (T : ButcherTableau s) (m : ℕ)
    (i : Fin s) (k : Fin (m + 1)) : (augmentedTableau T m).weights (augIndex i k) =
      if k = Fin.last m then T.weights i else 0 := by
  rw [augmentedTableau_def]; dsimp only; rw [finProdFinEquiv_symm_augIndex]
@[simp, grind =] lemma augmentedTableau_nodes_augIndex (T : ButcherTableau s) (m : ℕ)
    (i : Fin s) (k : Fin (m + 1)) : (augmentedTableau T m).nodes (augIndex i k) = T.nodes i := by
  rw [augmentedTableau_def]; dsimp only; rw [finProdFinEquiv_symm_augIndex]
private lemma augmentedTableau_matrix_last_last {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (m : ℕ) (i j : Fin s) :
    (augmentedTableau T m).matrix (augIndex i (Fin.last m)) (augIndex j (Fin.last m)) =
      T.matrix i j := by
  rw [augmentedTableau_matrix_augIndex]; rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji]
  · simp
  · simp [not_lt_of_gt hij, hij.ne, ButcherTableau.isDiagonallyImplicit_iff.mp hdirk i j hij]
/-- `augmentedTableau T m` is diagonally implicit for every Butcher tableau `T` and sweep `m`. -/
theorem augmentedTableau_isDiagonallyImplicit (T : ButcherTableau s) (m : ℕ) :
    (augmentedTableau T m).IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff, forall_augIndex]; intro i k
  rw [forall_augIndex]; intro j r huv; rw [augmentedTableau_matrix_augIndex]
  rcases augIndex_lt_iff.mp huv with hij | ⟨rfl, hkr⟩
  · simp [not_lt_of_gt hij, hij.ne]
  · simp [hkr.ne]
/-- `augmentedTableau T m` preserves strict positivity of diagonal entries `HasPositiveDiag`. -/
theorem augmentedTableau_hasPositiveDiag {T : ButcherTableau s} (hpos : HasPositiveDiag T)
    (m : ℕ) : HasPositiveDiag (augmentedTableau T m) := by
  rw [hasPositiveDiag_iff, forall_augIndex]; intro i _
  simpa using hasPositiveDiag_iff.mp hpos i
private lemma sum_augmentedTableau_row_block {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (m : ℕ) (i j : Fin s) (k : Fin (m + 1)) :
    (∑ r, (augmentedTableau T m).matrix (augIndex i k) (augIndex j r)) = T.matrix i j := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [augmentedTableau_matrix_augIndex, hji, hji.ne']
  · simp [augmentedTableau_matrix_augIndex]
  · simp [augmentedTableau_matrix_augIndex, not_lt_of_gt hij, hij.ne,
      ButcherTableau.isDiagonallyImplicit_iff.mp hdirk i j hij]
/-- `augmentedTableau T m` preserves row-sum node consistency for diagonally implicit `T`. -/
theorem augmentedTableau_isNodeConsistent {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit)
    (hcons : T.IsNodeConsistent) (m : ℕ) : (augmentedTableau T m).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff, forall_augIndex]; intro i k
  rw [augmentedTableau_nodes_augIndex, sum_augIndex]
  simp_rw [sum_augmentedTableau_row_block hdirk]
  exact ButcherTableau.isNodeConsistent_iff.mp hcons i
/-- Block-sparse structure of the Burrage–Butcher matrix of `augmentedTableau T m`. -/
theorem augmentedTableau_burrageButcherMatrix_augIndex {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (m : ℕ) (i j : Fin s) (k r : Fin (m + 1)) :
    (augmentedTableau T m).burrageButcherMatrix (augIndex i k) (augIndex j r) =
      if k = Fin.last m ∧ r = Fin.last m then T.burrageButcherMatrix i j else 0 := by
  rw [ButcherTableau.burrageButcherMatrix_apply]
  by_cases hk : k = Fin.last m <;> by_cases hr : r = Fin.last m
  · subst hk hr
    simp [augmentedTableau_matrix_last_last hdirk, ButcherTableau.burrageButcherMatrix_apply]
  · subst hk; simp [hr, Ne.symm hr]
  · subst hr; simp [hk, Ne.symm hk]
  · simp [hk, hr]
/-- `augmentedTableau T m` preserves algebraic stability for diagonally implicit `T`. -/
theorem augmentedTableau_isAlgebraicallyStable {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (halg : T.IsAlgebraicallyStable) (m : ℕ) :
    (augmentedTableau T m).IsAlgebraicallyStable := by
  have halg' := ButcherTableau.isAlgebraicallyStable_iff.mp halg
  rw [ButcherTableau.isAlgebraicallyStable_iff]
  refine ⟨forall_augIndex.mpr fun i k ↦ by by_cases hk : k = Fin.last m <;> simp [hk, halg'.1 i],
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(augmentedTableau T m).isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩⟩
  let xLast : Fin s → ℝ := fun i ↦ x (augIndex i (Fin.last m))
  have hquad : star x ⬝ᵥ ((augmentedTableau T m).burrageButcherMatrix *ᵥ x) =
      star xLast ⬝ᵥ (T.burrageButcherMatrix *ᵥ xLast) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
    rw [sum_augIndex]; simp_rw [sum_augIndex, augmentedTableau_burrageButcherMatrix_augIndex hdirk]
    have hinner : ∀ (i : Fin s) (k : Fin (m + 1)),
        (∑ j, ∑ r,
          (if k = Fin.last m ∧ r = Fin.last m then T.burrageButcherMatrix i j else 0) *
          x (augIndex j r)) =
        if k = Fin.last m then ∑ j, T.burrageButcherMatrix i j * xLast j else 0 := fun i k ↦ by
      by_cases hk : k = Fin.last m <;> simp [hk, xLast]
    simp_rw [hinner, mul_ite, mul_zero]; simp [xLast]
  rw [hquad]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp halg'.2).2 xLast
private def augProjMat (s m : ℕ) : Matrix (Fin s) (Fin (s * (m + 1))) ℝ :=
  Matrix.of fun i v ↦ if v = augIndex i (Fin.last m) then 1 else 0
private lemma augmentedTableau_matrix_inv_last {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ)
    (a j : Fin s) (r : Fin (m + 1)) :
    (augmentedTableau T m).matrix⁻¹ (augIndex a (Fin.last m)) (augIndex j r) =
      if r = Fin.last m then T.matrix⁻¹ a j else 0 := by
  have hcomm : augProjMat s m * (augmentedTableau T m).matrix = T.matrix * augProjMat s m := by
    ext i v; rw [← augIndex_symm v]
    set b := (finProdFinEquiv.symm v).1; set q := (finProdFinEquiv.symm v).2
    rw [show (augProjMat s m * (augmentedTableau T m).matrix) i (augIndex b q) =
        (augmentedTableau T m).matrix (augIndex i (Fin.last m)) (augIndex b q) by
      simp [Matrix.mul_apply, augProjMat], Matrix.mul_apply]
    by_cases hq : q = Fin.last m
    · rw [hq, augmentedTableau_matrix_last_last hdirk]; simp [augProjMat, augIndex_inj, eq_comm]
    · simp [augmentedTableau_matrix_augIndex, hq, Ne.symm hq, augProjMat, augIndex_inj]
  have hinv : augProjMat s m * (augmentedTableau T m).matrix⁻¹ = T.matrix⁻¹ * augProjMat s m := by
    have hdet := hpos.isUnit_det hdirk
    have hdet' := (augmentedTableau_hasPositiveDiag hpos m).isUnit_det
      (augmentedTableau_isDiagonallyImplicit T m)
    calc augProjMat s m * (augmentedTableau T m).matrix⁻¹
      _ = (T.matrix⁻¹ * T.matrix) * (augProjMat s m * (augmentedTableau T m).matrix⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = T.matrix⁻¹ * (augProjMat s m *
            ((augmentedTableau T m).matrix * (augmentedTableau T m).matrix⁻¹)) := by
          simp only [← Matrix.mul_assoc, hcomm]
      _ = T.matrix⁻¹ * augProjMat s m := by rw [Matrix.mul_nonsing_inv _ hdet', Matrix.mul_one]
  have hentry := congr_fun (congr_fun hinv a) (augIndex j r)
  simp only [Matrix.mul_apply, augProjMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, augIndex_inj] at hentry
  rw [hentry]; split_ifs <;> simp [*]
private lemma stagePropMatrix_augmentedTableau_augIndex {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ)
    (i j : Fin s) (k r : Fin (m + 1)) :
    stagePropMatrix (augmentedTableau T m) (augIndex i k) (augIndex j r) =
      if r = Fin.last m then stagePropMatrix T i j else 0 := by
  rw [stagePropMatrix_apply, Matrix.mul_apply, sum_augIndex]
  have hsub : ∀ (a : Fin s) (q : Fin (m + 1)),
      ((augmentedTableau T m).matrix - diagMatrixPart (augmentedTableau T m).matrix)
        (augIndex i k) (augIndex a q) =
      if q = Fin.last m then (T.matrix - diagMatrixPart T.matrix) i a else 0 := fun a q ↦ by
    simp only [Matrix.sub_apply, diagMatrixPart_apply, augIndex_inj,
      augmentedTableau_matrix_augIndex]
    rcases lt_trichotomy a i with hai | rfl | hia
    · by_cases hq : q = Fin.last m <;> simp [hai, hai.ne', hq]
    · by_cases hkq : k = q <;> by_cases hq : q = Fin.last m <;> simp [hkq, hq]
    · simp [not_lt_of_gt hia, hia.ne, ButcherTableau.isDiagonallyImplicit_iff.mp hdirk i a hia]
  simp only [hsub, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    augmentedTableau_matrix_inv_last hdirk hpos]
  by_cases hr : r = Fin.last m
  · simp only [hr, ↓reduceIte, ← Matrix.mul_apply, ← stagePropMatrix_apply]
  · simp [hr]
private lemma stagePropMatrix_augmentedTableau_pow_augIndex {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ) :
    ∀ (d : ℕ) (i j : Fin s) (k r : Fin (m + 1)),
      (stagePropMatrix (augmentedTableau T m) ^ (d + 1)) (augIndex i k) (augIndex j r) =
        if r = Fin.last m then (stagePropMatrix T ^ (d + 1)) i j else 0
  | 0, i, j, k, r => by simp [stagePropMatrix_augmentedTableau_augIndex hdirk hpos]
  | d + 1, i, j, k, r => by
    rw [pow_succ (stagePropMatrix (augmentedTableau T m)) (d + 1), Matrix.mul_apply, sum_augIndex]
    simp only [stagePropMatrix_augmentedTableau_pow_augIndex hdirk hpos m d,
      stagePropMatrix_augmentedTableau_augIndex hdirk hpos, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    by_cases hr : r = Fin.last m <;> simp [hr, ← Matrix.mul_apply, ← pow_succ]
private lemma sum_Ico_stagePropMatrix_augmentedTableau_augIndex {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ)
    (i j : Fin s) (k r : Fin (m + 1)) :
    (∑ ℓ ∈ Finset.Ico 1 (s * (m + 1)), stagePropMatrix (augmentedTableau T m) ^ ℓ)
      (augIndex i k) (augIndex j r) =
      if r = Fin.last m then (∑ ℓ ∈ Finset.Ico 1 s, stagePropMatrix T ^ ℓ) i j else 0 := by
  have hsub : Finset.Ico 1 s ⊆ Finset.Ico 1 (s * (m + 1)) :=
    Finset.Ico_subset_Ico_right (Nat.le_mul_of_pos_right s (Nat.succ_pos m))
  rw [Matrix.sum_apply, ← Finset.sum_subset hsub fun ℓ hℓ₁ hℓ₂ ↦ by
    have h1 := (Finset.mem_Ico.mp hℓ₁).1
    have hs : s ≤ ℓ := by simp only [Finset.mem_Ico, not_and, not_lt] at hℓ₂; exact hℓ₂ h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [stagePropMatrix_augmentedTableau_pow_augIndex hdirk hpos m d,
      stagePropMatrix_pow_eq_zero_of_le hdirk hpos hs]; simp]
  have hterm : ∀ ℓ ∈ Finset.Ico 1 s,
      (stagePropMatrix (augmentedTableau T m) ^ ℓ) (augIndex i k) (augIndex j r) =
        if r = Fin.last m then (stagePropMatrix T ^ ℓ) i j else 0 := fun ℓ hℓ ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hℓ).1
    exact stagePropMatrix_augmentedTableau_pow_augIndex hdirk hpos m d i j k r
  rw [Finset.sum_congr rfl hterm, Matrix.sum_apply]; split_ifs <;> simp
/-- Every sub-stage `(i, k)` of `augmentedTableau T m` has initial-error factor `stageK T i`. -/
theorem stageK_augmentedTableau {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ) (i : Fin s)
    (k : Fin (m + 1)) : stageK (augmentedTableau T m) (augIndex i k) = stageK T i := by
  rw [stageK_apply, stageK_apply]; congr 2
  rw [Matrix.mulVec, dotProduct, sum_augIndex, Matrix.mulVec, dotProduct]
  simp [sum_Ico_stagePropMatrix_augmentedTableau_augIndex hdirk hpos, onesVec_apply]
/-- At `Fin.last m`, `stageC (augmentedTableau T m) hAug` collapses to `stageC T`. -/
theorem stageC_augmentedTableau_last {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ)
    (hAug : Fin (s * (m + 1)) → ℝ) (i : Fin s) :
    stageC (augmentedTableau T m) hAug (augIndex i (Fin.last m)) =
      stageC T (fun j ↦ hAug (augIndex j (Fin.last m))) i := by
  rw [stageC_apply, stageC_apply, show (augmentedTableau T m).matrix (augIndex i (Fin.last m))
    (augIndex i (Fin.last m)) = T.matrix i i by simp]; congr 2
  rw [Matrix.mulVec, dotProduct, sum_augIndex, Matrix.mulVec, dotProduct]
  simp [sum_Ico_stagePropMatrix_augmentedTableau_augIndex hdirk hpos, diagMatrixPart_mulVec_apply]
/-- Exact collapse of `errorTheta` on `augmentedTableau T m` to `errorTheta T` on
`Fin.last m`. -/
theorem errorTheta_augmentedTableau {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ)
    (εAug : Fin (s * (m + 1)) → ℝ) : errorTheta (augmentedTableau T m) εAug =
      errorTheta T (fun i ↦ εAug (augIndex i (Fin.last m))) := by
  rw [errorTheta_def, errorTheta_def, sum_augIndex]; simp [stageK_augmentedTableau hdirk hpos]
/-- Exact collapse of `errorOmega` on `augmentedTableau T m` to `errorOmega T` on
`Fin.last m`. -/
theorem errorOmega_augmentedTableau {T : ButcherTableau s}
    (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T) (m : ℕ)
    (εAug hAug : Fin (s * (m + 1)) → ℝ) : errorOmega (augmentedTableau T m) εAug hAug =
      errorOmega T (fun i ↦ εAug (augIndex i (Fin.last m)))
        (fun i ↦ hAug (augIndex i (Fin.last m))) := by
  rw [errorOmega_def, errorOmega_def, sum_augIndex]; simp [stageC_augmentedTableau_last hdirk hpos]
end AugmentedButcherTableau

section StabilizedOrderBounds
variable {s m : ℕ}
/-- `stageOut` of `augmentedTableau T m` on `augFlatten X` equals `T.stageOut` on `Fin.last m`. -/
theorem augmentedTableau_stageOut_augFlatten {E : Type*} [AddCommGroup E]
    [Module ℝ E] (T : ButcherTableau s) (m : ℕ) (f : E → E) (dt : ℝ) (y_n : E)
    (X : Fin s → Fin (m + 1) → E) :
    (augmentedTableau T m).stageOut f dt y_n (augFlatten X) =
      T.stageOut f dt y_n (fun i ↦ X i (Fin.last m)) := by
  rw [ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply, sum_augIndex]; simp
/-- Repeating an exact DIRK stage solution `zStage` produces a stage solution of
`augmentedTableau T m`. -/
theorem augmentedTableau_isStageSolution_augFlatten {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} (hdirk : T.IsDiagonallyImplicit) {f : E → E} {dt : ℝ} {z_n : E}
    {zStage : Fin s → E} (hz : T.IsStageSolution f dt z_n zStage) (m : ℕ) :
    (augmentedTableau T m).IsStageSolution f dt z_n (augFlatten fun i _ ↦ zStage i) := by
  rw [ButcherTableau.isStageSolution_iff_forall, forall_augIndex]; intro i k
  rw [augFlatten_augIndex, sum_augIndex]
  simp_rw [augFlatten_augIndex, ← Finset.sum_smul, sum_augmentedTableau_row_block hdirk]
  exact ButcherTableau.isStageSolution_iff_forall.mp hz i
/-- Flattening `IsStabilizedCorrectedDIRK` yields `IsPerturbedStageVector` on
`augmentedTableau T m`. -/
theorem IsStabilizedCorrectedDIRK.isPerturbedStageVector_augmentedTableau {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s} {f fApprox : E → E}
    {J : Fin s → Fin m → E →L[ℝ] E} {dt : ℝ} {y_n : E} {yIter : Fin s → Fin (m + 1) → E}
    (hy : IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter) :
    IsPerturbedStageVector (augmentedTableau T m) f dt y_n (augFlatten yIter)
      (augFlatten (correctedPerturbation f fApprox J yIter)) := by
  rw [isPerturbedStageVector_iff, forall_augIndex]; intro i k
  rw [Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
    rw [ButcherTableau.isDiagonallyImplicit_iff.mp (augmentedTableau_isDiagonallyImplicit T m)
      (augIndex i k) v (not_le.mp (by simpa using hv)), zero_smul],
    augFlatten_augIndex, augFlatten_augIndex, sum_augIndex,
    show (augmentedTableau T m).matrix (augIndex i k) (augIndex i k) = T.matrix i i by simp]
  have hblock : ∀ j : Fin s, (∑ r, (augmentedTableau T m).matrix (augIndex i k) (augIndex j r) •
        f (augFlatten yIter (augIndex j r))) =
      if j < i then T.matrix i j • f (yIter j (Fin.last m))
      else if j = i then T.matrix i i • f (yIter i k) else 0 := fun j ↦ by
    simp_rw [augFlatten_augIndex, augmentedTableau_matrix_augIndex]
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [hji, hji.ne']
    · simp
    · simp [not_lt_of_gt hij, hij.ne', hij.ne]
  have hsplit : (∑ j, if j < i then T.matrix i j • f (yIter j (Fin.last m))
      else if j = i then T.matrix i i • f (yIter i k) else 0) =
      (∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
        T.matrix i i • f (yIter i k) := by
    rw [← Finset.sum_subset (s₁ := insert i (Finset.Iio i)) (Finset.subset_univ _) fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_Iio, not_or] at hj; simp [hj.1, hj.2],
      Finset.sum_insert (by simp : i ∉ Finset.Iio i)]
    simp only [lt_irrefl, ↓reduceIte]; rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_Iio.mp hj]
  simp_rw [hblock]; rw [hsplit, smul_add, smul_smul, ← add_assoc]
  exact hy.stage_eq_sub_correctedPerturbation i k
/-- Scalar homogeneity of `errorTheta T`. -/
theorem errorTheta_const_mul (T : ButcherTableau s) (c : ℝ) (δ : Fin s → ℝ) :
    errorTheta T (fun i ↦ c * δ i) = c * errorTheta T δ := by
  rw [errorTheta_def, errorTheta_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Scalar homogeneity of `stageC T`. -/
theorem stageC_const_mul (T : ButcherTableau s) (c : ℝ) (δ : Fin s → ℝ) (i : Fin s) :
    stageC T (fun j ↦ c * δ j) i = c * stageC T δ i := by
  rw [stageC_apply, stageC_apply, show (fun j ↦ c * δ j) = c • δ by rfl, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Bilinear scalar homogeneity of `errorOmega T`. -/
theorem errorOmega_const_mul (T : ButcherTableau s) (c₁ c₂ : ℝ) (δ₁ δ₂ : Fin s → ℝ) :
    errorOmega T (fun i ↦ c₁ * δ₁ i) (fun i ↦ c₂ * δ₂ i) = (c₁ * c₂) * errorOmega T δ₁ δ₂ := by
  rw [errorOmega_def, errorOmega_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [stageC_const_mul]; ring
/-- Stage-wise perturbation prefactor `(L + M_J) * (1 + a_{ii} * dt) * a_{ii}^{r + 1} * ε_i`. -/
def correctedStagePrefactor (T : ButcherTableau s) (r : ℕ) (L M_J dt : ℝ)
    (ε : Fin s → ℝ) (i : Fin s) : ℝ :=
  (L + M_J) * (1 + T.matrix i i * dt) * T.matrix i i ^ (r + 1) * ε i
/-- Definitional unfolding of `correctedStagePrefactor`. -/
lemma correctedStagePrefactor_def (T : ButcherTableau s) (r : ℕ) (L M_J dt : ℝ) (ε : Fin s → ℝ) :
    correctedStagePrefactor T r L M_J dt ε =
      fun i ↦ (L + M_J) * (1 + T.matrix i i * dt) * T.matrix i i ^ (r + 1) * ε i := by rfl
@[simp, grind =] lemma correctedStagePrefactor_apply (T : ButcherTableau s) (r : ℕ)
    (L M_J dt : ℝ) (ε : Fin s → ℝ) (i : Fin s) :
    correctedStagePrefactor T r L M_J dt ε i =
      (L + M_J) * (1 + T.matrix i i * dt) * T.matrix i i ^ (r + 1) * ε i := by rfl
/-- Stabilized-corrected DIRK step with `r + 1` damped corrections (`p = r + 2` sweeps),
combining `IsStabilizedCorrectedDIRK`, `‖J i (Fin.last r)‖ ≤ M_J`, initial perturbation bound
`ε`, and the secant damping condition around exact stage fixed points. -/
def IsDampedStabilizedDIRK {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) (r : ℕ) (f fApprox : E → E) (J : Fin s → Fin (r + 1) → E →L[ℝ] E)
    (M_J dt : ℝ) (ε : Fin s → ℝ) (y_n : E) (yIter : Fin s → Fin (r + 2) → E) : Prop :=
  IsStabilizedCorrectedDIRK T (r + 1) f fApprox J dt y_n yIter ∧
    ∀ i, ‖J i (Fin.last r)‖ ≤ M_J ∧ ‖perturbation f fApprox (yIter i 0)‖ ≤ ε i ∧
      ∃ (yStar : E) (Φ : Fin (r + 1) → E ≃L[ℝ] E) (Q : Fin (r + 1) → E →L[ℝ] E),
        yStar = (y_n + dt • ∑ j ∈ Finset.Iio i,
          T.matrix i j • f (yIter j (Fin.last (r + 1)))) + (T.matrix i i * dt) • f yStar ∧
        (∀ k, ((Φ k).symm : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ E - (T.matrix i i * dt) • J i k) ∧
        (∀ k, Q k (yIter i k.castSucc - yStar) = f (yIter i k.castSucc) - f yStar) ∧
        (∀ k, ‖Φ k ((Q k - J i k) (yIter i k.castSucc - yStar))‖ ≤ ‖yIter i k.castSucc - yStar‖)
/-- Definitional unfolding of `IsDampedStabilizedDIRK`. -/
lemma isDampedStabilizedDIRK_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) (r : ℕ) (f fApprox : E → E) (J : Fin s → Fin (r + 1) → E →L[ℝ] E)
    (M_J dt : ℝ) (ε : Fin s → ℝ) (y_n : E) (yIter : Fin s → Fin (r + 2) → E) :
    IsDampedStabilizedDIRK T r f fApprox J M_J dt ε y_n yIter =
      (IsStabilizedCorrectedDIRK T (r + 1) f fApprox J dt y_n yIter ∧
        ∀ i, ‖J i (Fin.last r)‖ ≤ M_J ∧ ‖perturbation f fApprox (yIter i 0)‖ ≤ ε i ∧
          ∃ (yStar : E) (Φ : Fin (r + 1) → E ≃L[ℝ] E) (Q : Fin (r + 1) → E →L[ℝ] E),
            yStar = (y_n + dt • ∑ j ∈ Finset.Iio i,
              T.matrix i j • f (yIter j (Fin.last (r + 1)))) + (T.matrix i i * dt) • f yStar ∧
            (∀ k, ((Φ k).symm : E →L[ℝ] E) =
              ContinuousLinearMap.id ℝ E - (T.matrix i i * dt) • J i k) ∧
            (∀ k, Q k (yIter i k.castSucc - yStar) = f (yIter i k.castSucc) - f yStar) ∧
            (∀ k, ‖Φ k ((Q k - J i k) (yIter i k.castSucc - yStar))‖ ≤
              ‖yIter i k.castSucc - yStar‖)) := by rfl
@[simp, grind =] lemma isDampedStabilizedDIRK_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} {r : ℕ} {f fApprox : E → E}
    {J : Fin s → Fin (r + 1) → E →L[ℝ] E} {M_J dt : ℝ} {ε : Fin s → ℝ} {y_n : E}
    {yIter : Fin s → Fin (r + 2) → E} :
    IsDampedStabilizedDIRK T r f fApprox J M_J dt ε y_n yIter ↔
      IsStabilizedCorrectedDIRK T (r + 1) f fApprox J dt y_n yIter ∧
        ∀ i, ‖J i (Fin.last r)‖ ≤ M_J ∧ ‖perturbation f fApprox (yIter i 0)‖ ≤ ε i ∧
          ∃ (yStar : E) (Φ : Fin (r + 1) → E ≃L[ℝ] E) (Q : Fin (r + 1) → E →L[ℝ] E),
            yStar = (y_n + dt • ∑ j ∈ Finset.Iio i,
              T.matrix i j • f (yIter j (Fin.last (r + 1)))) + (T.matrix i i * dt) • f yStar ∧
            (∀ k, ((Φ k).symm : E →L[ℝ] E) =
              ContinuousLinearMap.id ℝ E - (T.matrix i i * dt) • J i k) ∧
            (∀ k, Q k (yIter i k.castSucc - yStar) = f (yIter i k.castSucc) - f yStar) ∧
            (∀ k, ‖Φ k ((Q k - J i k) (yIter i k.castSucc - yStar))‖ ≤
              ‖yIter i k.castSucc - yStar‖) := by rfl

section HilbertOrderBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ButcherTableau s}
  {r N : ℕ} {f fApprox : H → H} {J : Fin s → Fin (r + 1) → H →L[ℝ] H} {L M_J dt : ℝ}
  {ε : Fin s → ℝ} {z_n y_n : H} {zStage : Fin s → H} {yIter : Fin s → Fin (r + 2) → H}
  {zSeq ySeq : ℕ → H}
/-- Final-sweep `O(ε_i dt^{r + 1})` effective perturbation bound at `Fin.last (r + 1)`. -/
theorem norm_correctedPerturbation_last_le {Φ : Fin (r + 1) → H ≃L[ℝ] H}
    {Q : Fin (r + 1) → H →L[ℝ] H} {yStar : H} {i : Fin s}
    (hy : IsStabilizedCorrectedDIRK T (r + 1) f fApprox J dt y_n yIter) (hcontr : IsContractive f)
    (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (hdt : 0 ≤ dt)
    (hdiag : 0 ≤ T.matrix i i) (hJ : ‖J i (Fin.last r)‖ ≤ M_J)
    (hyStar : yStar = (y_n + dt • ∑ j ∈ Finset.Iio i,
      T.matrix i j • f (yIter j (Fin.last (r + 1)))) + (T.matrix i i * dt) • f yStar)
    (hpert : ‖perturbation f fApprox (yIter i 0)‖ ≤ ε i)
    (hΦ : ∀ k, ((Φ k).symm : H →L[ℝ] H) =
      ContinuousLinearMap.id ℝ H - (T.matrix i i * dt) • J i k)
    (hQ : ∀ k, Q k (yIter i k.castSucc - yStar) = f (yIter i k.castSucc) - f yStar)
    (hcond : ∀ k, ‖Φ k ((Q k - J i k) (yIter i k.castSucc - yStar))‖ ≤
      ‖yIter i k.castSucc - yStar‖) :
    ‖correctedPerturbation f fApprox J yIter i (Fin.last (r + 1))‖ ≤
      dt ^ (r + 1) * correctedStagePrefactor T r L M_J dt ε i := by
  have hsucc := norm_correctedPerturbation_succ_le hy hcontr hL hlip hdt hdiag hyStar hpert hΦ
    hQ hcond (Fin.last r)
  rw [Fin.succ_last, Fin.val_last, mul_assoc, mul_assoc] at hsucc
  have hε_i : 0 ≤ ε i := (norm_nonneg _).trans hpert
  have hfac : 0 ≤ (1 + T.matrix i i * dt) * ((T.matrix i i * dt) ^ (r + 1) * ε i) := by
    positivity
  exact (hsucc.trans (mul_le_mul_of_nonneg_right (by linarith : L + ‖J i (Fin.last r)‖ ≤ L + M_J)
    hfac)).trans_eq (by rw [correctedStagePrefactor_apply, mul_pow]; ring)
/-- Explicit `O(ε dt^{r + 1})` scaling identity for `errorTheta` on
`augmentedTableau T (r + 1)`. -/
theorem errorTheta_augmentedTableau_scaling (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (r : ℕ) (L M_J dt : ℝ) (ε : Fin s → ℝ)
    (εInit : Fin s → Fin (r + 2) → ℝ) :
    errorTheta (augmentedTableau T (r + 1)) (augFlatten fun i k ↦
      if k = Fin.last (r + 1) then dt ^ (r + 1) * correctedStagePrefactor T r L M_J dt ε i
      else εInit i k) = dt ^ (r + 1) * errorTheta T (correctedStagePrefactor T r L M_J dt ε) := by
  rw [errorTheta_augmentedTableau hdirk hpos]
  simp only [augFlatten_augIndex, ↓reduceIte]; exact errorTheta_const_mul T _ _
/-- Explicit `O(ε^2 dt^{2(r + 1)})` scaling identity for `errorOmega`. -/
theorem errorOmega_augmentedTableau_scaling (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (r : ℕ) (L M_J dt : ℝ) (ε : Fin s → ℝ)
    (εInit hInit : Fin s → Fin (r + 2) → ℝ) :
    errorOmega (augmentedTableau T (r + 1))
      (augFlatten fun i k ↦ if k = Fin.last (r + 1) then
        dt ^ (r + 1) * correctedStagePrefactor T r L M_J dt ε i else εInit i k)
      (augFlatten fun i k ↦ if k = Fin.last (r + 1) then
        dt ^ (r + 1) * correctedStagePrefactor T r L M_J dt ε i else hInit i k) =
      dt ^ (2 * (r + 1)) * errorOmega T (correctedStagePrefactor T r L M_J dt ε)
        (correctedStagePrefactor T r L M_J dt ε) := by
  rw [errorOmega_augmentedTableau hdirk hpos]
  simp only [augFlatten_augIndex, ↓reduceIte]; rw [errorOmega_const_mul, ← pow_add, two_mul]
private noncomputable def dampedStageBound (T : ButcherTableau s) (r : ℕ) (f fApprox : H → H)
    (J : Fin s → Fin (r + 1) → H →L[ℝ] H) (L M_J dt : ℝ) (ε : Fin s → ℝ)
    (yIter : Fin s → Fin (r + 2) → H) : Fin (s * (r + 2)) → ℝ :=
  augFlatten fun i k ↦ if k = Fin.last (r + 1) then
    dt ^ (r + 1) * correctedStagePrefactor T r L M_J dt ε i
    else ‖correctedPerturbation f fApprox J yIter i k‖
private lemma norm_augFlatten_le_of_damped (hpos : HasPositiveDiag T) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hy : IsDampedStabilizedDIRK T r f fApprox J M_J dt ε y_n yIter) (u : Fin (s * (r + 2))) :
    ‖augFlatten (correctedPerturbation f fApprox J yIter) u‖ ≤
      dampedStageBound T r f fApprox J L M_J dt ε yIter u := by
  revert u; rw [forall_augIndex]; intro i k; rcases eq_or_ne k (Fin.last (r + 1)) with rfl | hk
  · simp only [dampedStageBound, augFlatten_augIndex, ↓reduceIte]
    obtain ⟨hy0, hst⟩ := isDampedStabilizedDIRK_iff.mp hy
    obtain ⟨hJ, hpert, yStar, Φ, Q, hyStar, hΦ, hQ, hcond⟩ := hst i
    exact norm_correctedPerturbation_last_le hy0 hcontr hL hlip hdt (hpos.diag_nonneg i) hJ hyStar
      hpert hΦ hQ hcond
  · simp [dampedStageBound, augFlatten_augIndex, hk]
private lemma correctedStagePrefactor_nonneg (hpos : HasPositiveDiag T) (hdt : 0 ≤ dt)
    (hL : 0 ≤ L) (hy : IsDampedStabilizedDIRK T r f fApprox J M_J dt ε y_n yIter) (i : Fin s) :
    0 ≤ correctedStagePrefactor T r L M_J dt ε i := by
  obtain ⟨_, hst⟩ := isDampedStabilizedDIRK_iff.mp hy; obtain ⟨hJ, hpert, _⟩ := hst i
  have hM : 0 ≤ L + M_J := by linarith [norm_nonneg (J i (Fin.last r))]
  have hε_i : 0 ≤ ε i := (norm_nonneg _).trans hpert
  have ha_i := hpos.diag_nonneg i; rw [correctedStagePrefactor_apply]; positivity
/-- Unconditional single-step perturbation error bound for `r + 1` stabilized corrections. -/
theorem norm_stabilized_step_error_le (hdirk : T.IsDiagonallyImplicit) (hpos : HasPositiveDiag T)
    (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L) (hcontr : IsContractive f)
    (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖) (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsDampedStabilizedDIRK T r f fApprox J M_J dt ε y_n yIter) :
    let δ := correctedStagePrefactor T r L M_J dt ε
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n (fun i ↦ yIter i (Fin.last (r + 1)))‖ ≤
      ‖z_n - y_n‖ + L * errorTheta T δ * dt ^ (r + 3) +
        dt ^ (r + 2) * Real.sqrt (2 * errorOmega T δ δ * L * dt) := by
  intro δ; obtain ⟨hy0, _⟩ := isDampedStabilizedDIRK_iff.mp hy
  have hb := norm_augFlatten_le_of_damped hpos hdt hL hcontr hlip hy
  have hstep := norm_step_error_le_of_stageVector (augmentedTableau_isDiagonallyImplicit T (r + 1))
    (augmentedTableau_hasPositiveDiag hpos (r + 1))
    (augmentedTableau_isAlgebraicallyStable hdirk halg (r + 1)) hdt hL hcontr hlip
    (augmentedTableau_isStageSolution_augFlatten hdirk hz (r + 1))
    hy0.isPerturbedStageVector_augmentedTableau hb hb
  dsimp only [dampedStageBound] at hstep
  rw [augmentedTableau_stageOut_augFlatten, augmentedTableau_stageOut_augFlatten,
    errorTheta_augmentedTableau_scaling hdirk hpos,
    errorOmega_augmentedTableau_scaling hdirk hpos] at hstep
  have hω := errorOmega_nonneg T (correctedStagePrefactor_nonneg hpos hdt hL hy)
    (ButcherTableau.isAlgebraicallyStable_iff.mp halg).1 hpos.diag_nonneg
    (correctedStagePrefactor_nonneg hpos hdt hL hy)
  have hsqrt : Real.sqrt (2 * (dt ^ (2 * (r + 1)) * errorOmega T δ δ) * L * dt) =
      dt ^ (r + 1) * Real.sqrt (2 * errorOmega T δ δ * L * dt) := by
    rw [show 2 * (dt ^ (2 * (r + 1)) * errorOmega T δ δ) * L * dt =
      (dt ^ (r + 1)) ^ 2 * (2 * errorOmega T δ δ * L * dt) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hdt _)]
  dsimp only [δ] at hsqrt; rw [hsqrt] at hstep; exact hstep.trans_eq (by dsimp only [δ]; ring)
/-- Stiff-regime single-step perturbation error bound under `2 * Ω_r ≤ dt * L * Θ_r ^ 2`. -/
theorem norm_stabilized_step_error_le_of_mul_le (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hmul : 2 * errorOmega T (correctedStagePrefactor T r L M_J dt ε)
        (correctedStagePrefactor T r L M_J dt ε) ≤
      dt * L * errorTheta T (correctedStagePrefactor T r L M_J dt ε) ^ 2)
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsDampedStabilizedDIRK T r f fApprox J M_J dt ε y_n yIter) :
    let δ := correctedStagePrefactor T r L M_J dt ε
    ‖T.stageOut f dt z_n zStage - T.stageOut f dt y_n (fun i ↦ yIter i (Fin.last (r + 1)))‖ ≤
      ‖z_n - y_n‖ + L * errorTheta T δ * dt ^ (r + 3) := by
  intro δ; obtain ⟨hy0, _⟩ := isDampedStabilizedDIRK_iff.mp hy
  have hb := norm_augFlatten_le_of_damped hpos hdt hL hcontr hlip hy
  have hmul_aug : 2 * errorOmega (augmentedTableau T (r + 1))
        (dampedStageBound T r f fApprox J L M_J dt ε yIter)
        (dampedStageBound T r f fApprox J L M_J dt ε yIter) ≤
      dt * L * errorTheta (augmentedTableau T (r + 1))
        (dampedStageBound T r f fApprox J L M_J dt ε yIter) ^ 2 := by
    dsimp only [dampedStageBound]
    rw [errorTheta_augmentedTableau_scaling hdirk hpos,
      errorOmega_augmentedTableau_scaling hdirk hpos, mul_comm 2 (r + 1), pow_mul]
    nlinarith [sq_nonneg (dt ^ (r + 1))]
  have hstep := norm_step_error_le_of_mul_le_stageVector
    (augmentedTableau_isDiagonallyImplicit T (r + 1))
    (augmentedTableau_hasPositiveDiag hpos (r + 1))
    (augmentedTableau_isAlgebraicallyStable hdirk halg (r + 1)) hdt hL hcontr hlip hmul_aug
    (augmentedTableau_isStageSolution_augFlatten hdirk hz (r + 1))
    hy0.isPerturbedStageVector_augmentedTableau hb hb
  dsimp only [dampedStageBound] at hstep
  rw [augmentedTableau_stageOut_augFlatten, augmentedTableau_stageOut_augFlatten,
    errorTheta_augmentedTableau_scaling hdirk hpos] at hstep
  exact hstep.trans_eq (by dsimp only [δ]; ring)
/-- Unconditional final-time (`T_f = N * dt`) rollout perturbation error bound across `N`
steps. -/
theorem norm_stabilized_rollout_error_le (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hinit : zSeq 0 = ySeq 0)
    (hsteps : ∀ n < N, ∃ zSt J yIt, T.IsStageSolution f dt (zSeq n) zSt ∧
      zSeq (n + 1) = T.stageOut f dt (zSeq n) zSt ∧
      IsDampedStabilizedDIRK T r f fApprox J M_J dt ε (ySeq n) yIt ∧
      ySeq (n + 1) = T.stageOut f dt (ySeq n) (fun i ↦ yIt i (Fin.last (r + 1)))) :
    let δ := correctedStagePrefactor T r L M_J dt ε
    ‖zSeq N - ySeq N‖ ≤ ((N : ℝ) * dt) * (L * errorTheta T δ * dt ^ (r + 2) +
      dt ^ (r + 1) * Real.sqrt (2 * errorOmega T δ δ * L * dt)) := by
  intro δ; refine norm_rollout_sub_le_of_step (dt := dt) hinit fun n hn ↦ ?_
  obtain ⟨zSt, J, yIt, hz, hz_out, hy, hy_out⟩ := hsteps n hn; rw [hz_out, hy_out]
  exact (norm_stabilized_step_error_le hdirk hpos halg hdt hL hcontr hlip hz hy).trans_eq
    (by dsimp only [δ]; ring)
/-- Final-time (`T_f = N * dt`) order-`dt^{r + 2}` (`O(ε T_f L dt^p)` with `p = r + 2`) rollout
error bound under `2 * Ω_r ≤ dt * L * Θ_r ^ 2`. -/
theorem norm_stabilized_rollout_error_le_of_mul_le (hdirk : T.IsDiagonallyImplicit)
    (hpos : HasPositiveDiag T) (halg : T.IsAlgebraicallyStable) (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hcontr : IsContractive f) (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖)
    (hmul : 2 * errorOmega T (correctedStagePrefactor T r L M_J dt ε)
        (correctedStagePrefactor T r L M_J dt ε) ≤
      dt * L * errorTheta T (correctedStagePrefactor T r L M_J dt ε) ^ 2)
    (hinit : zSeq 0 = ySeq 0)
    (hsteps : ∀ n < N, ∃ zSt J yIt, T.IsStageSolution f dt (zSeq n) zSt ∧
      zSeq (n + 1) = T.stageOut f dt (zSeq n) zSt ∧
      IsDampedStabilizedDIRK T r f fApprox J M_J dt ε (ySeq n) yIt ∧
      ySeq (n + 1) = T.stageOut f dt (ySeq n) (fun i ↦ yIt i (Fin.last (r + 1)))) :
    ‖zSeq N - ySeq N‖ ≤
      ((N : ℝ) * dt) * L * errorTheta T (correctedStagePrefactor T r L M_J dt ε) * dt ^ (r + 2) :=
  (norm_rollout_sub_le_of_step (dt := dt)
    (c := L * errorTheta T (correctedStagePrefactor T r L M_J dt ε) * dt ^ (r + 2)) hinit
    fun n hn ↦ by
      obtain ⟨zSt, J, yIt, hz, hz_out, hy, hy_out⟩ := hsteps n hn; rw [hz_out, hy_out]
      exact (norm_stabilized_step_error_le_of_mul_le hdirk hpos halg hdt hL hcontr hlip hmul
        hz hy).trans_eq (by ring)).trans_eq (by ring)
end HilbertOrderBounds
end StabilizedOrderBounds

section NonVacuity
/-- Non-degenerate stiff-regime witness on `EuclideanSpace ℝ (Fin 2)` instantiating
`IsDampedStabilizedDIRK` on `implicitMidpointTableau` with `r = 0` (`p = 2` sweeps), `L = 10`,
`dt = 1` (`a_{00} dt L = 5 > 1`), `J 0 0 = (-9) • I ≠ 0`, `M_J = 9`, and `J 0 0 ≠ f'(0)`. -/
theorem exists_nondegenerate_stabilized_imr_instance :
    ∃ (f fApprox : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (J : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (dt : ℝ) (ε : Fin 1 → ℝ) (z_n y_n : EuclideanSpace ℝ (Fin 2))
      (zStage : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (yIter : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsContractive f ∧ HasBoundedDerivative f 10 ∧ 0 < dt ∧
      1 < implicitMidpointTableau.matrix 0 0 * dt * 10 ∧ z_n ≠ y_n ∧ fApprox ≠ f ∧
      J 0 0 ≠ 0 ∧ J 0 0 ≠ fderiv ℝ f 0 ∧
      correctedPerturbation f fApprox J yIter 0 (Fin.last 1) ≠ 0 ∧
      implicitMidpointTableau.IsStageSolution f dt z_n zStage ∧
      IsDampedStabilizedDIRK implicitMidpointTableau 0 f fApprox J 9 dt ε y_n yIter ∧
      2 * errorOmega implicitMidpointTableau
          (correctedStagePrefactor implicitMidpointTableau 0 10 9 dt ε)
          (correctedStagePrefactor implicitMidpointTableau 0 10 9 dt ε) ≤
        dt * 10 * errorTheta implicitMidpointTableau
          (correctedStagePrefactor implicitMidpointTableau 0 10 9 dt ε) ^ 2 ∧
      ‖implicitMidpointTableau.stageOut f dt z_n zStage -
          implicitMidpointTableau.stageOut f dt y_n (fun i ↦ yIter i (Fin.last 1))‖ ≤
        ‖z_n - y_n‖ + 10 * errorTheta implicitMidpointTableau
          (correctedStagePrefactor implicitMidpointTableau 0 10 9 dt ε) * dt ^ 3 := by
  let H2 := EuclideanSpace ℝ (Fin 2); let v0 : H2 := EuclideanSpace.single 0 1
  have hv0 : ‖v0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hne : ∀ {c : ℝ}, c ≠ 0 → c • v0 ≠ 0 := fun hc h ↦ by
    simpa [norm_smul, hv0, hc] using congr_arg norm h
  let fCLM : H2 →L[ℝ] H2 := (-10 : ℝ) • ContinuousLinearMap.id ℝ H2
  let J : Fin 1 → Fin 1 → H2 →L[ℝ] H2 := fun _ _ ↦ (-9 : ℝ) • ContinuousLinearMap.id ℝ H2
  let f : H2 → H2 := fun u ↦ (-10 : ℝ) • u
  let fApprox : H2 → H2 := fun u ↦ (-10 : ℝ) • u - (12 : ℝ) • v0
  let ε : Fin 1 → ℝ := fun _ ↦ 12; let z_n : H2 := (6 : ℝ) • v0; let y_n : H2 := 0
  let zStage : Fin 1 → H2 := fun _ ↦ v0
  let yIter : Fin 1 → Fin 2 → H2 := fun _ ↦ ![-v0, (1 / 11 : ℝ) • v0]
  have hcontr : IsContractive f := by
    simpa [f, neg_smul] using isContractive_neg_smul_id (H := H2) (by norm_num : (0 : ℝ) ≤ 10)
  have hf_eq : f = ⇑fCLM := by ext u i; simp [f, fCLM]
  have hf_deriv : HasBoundedDerivative f 10 := by
    rw [hf_eq, hasBoundedDerivative_iff]; refine ⟨fCLM.differentiable, fun _ ↦ ?_⟩
    rw [fCLM.fderiv]; dsimp only [fCLM]; rw [norm_smul, Real.norm_eq_abs]
    nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H2),
      show |(-10 : ℝ)| = 10 by norm_num]
  have hstiff : 1 < implicitMidpointTableau.matrix 0 0 * 1 * 10 := by simp; norm_num
  have hfApprox_ne : fApprox ≠ f := fun h ↦
    hne (c := -12) (by norm_num) (by simpa [fApprox, f, neg_smul] using congr_fun h 0)
  have hJ0 : J 0 0 ≠ 0 := fun h ↦
    hne (c := -9) (by norm_num) (by simpa [J] using congr_arg (· v0) h)
  have hJ_ne : J 0 0 ≠ fderiv ℝ f 0 := by
    rw [hf_eq, fCLM.fderiv]; intro h
    exact hne (c := 1) (by norm_num) (by
      have hv := congr_arg (· v0) h
      simp only [J, fCLM, smul_apply, ContinuousLinearMap.id_apply] at hv
      rw [show (1 : ℝ) • v0 = (-9 : ℝ) • v0 - (-10 : ℝ) • v0 by module, hv, sub_self])
  have hcpert_eq :
      correctedPerturbation f fApprox J yIter 0 (Fin.last 1) = (-12 / 11 : ℝ) • v0 := by
    rw [show Fin.last 1 = (0 : Fin 1).succ by rfl, correctedPerturbation_succ]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, yIter, Matrix.cons_val_zero,
      Matrix.cons_val_one, f, J, smul_apply, ContinuousLinearMap.id_apply]; module
  have hz_sol : implicitMidpointTableau.IsStageSolution f 1 z_n zStage := by
    rw [ButcherTableau.isStageSolution_iff_forall]; intro _
    simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, one_smul, f, z_n, zStage]
    module
  have hy_sol : IsStabilizedCorrectedDIRK implicitMidpointTableau 1 f fApprox J 1 y_n yIter := by
    rw [isStabilizedCorrectedDIRK_iff]; refine ⟨fun i ↦ ?_, fun i k ↦ ?_⟩
    · rw [Subsingleton.elim i 0, show Finset.Iio (0 : Fin 1) = ∅ by ext j; simp]
      simp only [Finset.sum_empty, zero_add, one_smul, implicitMidpointTableau_matrix_apply,
        yIter, Matrix.cons_val_zero, fApprox, y_n]; module
    · rw [Subsingleton.elim i 0, Subsingleton.elim k 0,
        show Finset.Iio (0 : Fin 1) = ∅ by ext j; simp]
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Finset.sum_empty, smul_zero, add_zero,
        implicitMidpointTableau_matrix_apply, mul_one, yIter, Matrix.cons_val_zero,
        Matrix.cons_val_one, f, y_n, J, smul_apply, ContinuousLinearMap.id_apply]; module
  let Φ0 : H2 ≃L[ℝ] H2 :=
    { toLinearEquiv :=
        { toFun := fun x ↦ (2 / 11 : ℝ) • x, invFun := fun x ↦ (11 / 2 : ℝ) • x
          map_add' := fun x y ↦ by simp [smul_add]
          map_smul' := fun c x ↦ by simp [smul_comm c]
          left_inv := fun x ↦ by simp [smul_smul], right_inv := fun x ↦ by simp [smul_smul] }
      continuous_toFun := continuous_const_smul (2 / 11 : ℝ)
      continuous_invFun := continuous_const_smul (11 / 2 : ℝ) }
  have hy_damped :
      IsDampedStabilizedDIRK implicitMidpointTableau 0 f fApprox J 9 1 ε y_n yIter := by
    rw [isDampedStabilizedDIRK_iff]; refine ⟨hy_sol, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0]; refine ⟨?_, ?_, 0, fun _ ↦ Φ0, fun _ ↦ fCLM, ?_, ?_, ?_, ?_⟩
    · dsimp only [J]; rw [norm_smul, Real.norm_eq_abs]
      nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H2),
        show |(-9 : ℝ)| = 9 by norm_num]
    · rw [show perturbation f fApprox (yIter 0 0) = (12 : ℝ) • v0 by
        simp only [perturbation_apply, f, fApprox]; module, norm_smul, Real.norm_eq_abs, hv0]
      norm_num [ε]
    · rw [show Finset.Iio (0 : Fin 1) = ∅ by ext j; simp]; simp [y_n, f]
    · intro _; apply ContinuousLinearMap.ext; intro x
      simp only [ContinuousLinearEquiv.coe_coe, sub_apply, ContinuousLinearMap.id_apply,
        smul_apply]
      change (11 / 2 : ℝ) • x = x - ((1 / 2 : ℝ) * 1) • (-9 : ℝ) • x; module
    · intro _; simp [f, fCLM]
    · intro k; change ‖(2 / 11 : ℝ) • ((fCLM - J 0 k) (yIter 0 k.castSucc - 0))‖ ≤ _
      rw [show (fCLM - J 0 k) (yIter 0 k.castSucc - 0) = (-1 : ℝ) • (yIter 0 k.castSucc - 0) by
        simp [fCLM, J]; module, smul_smul, norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg (yIter 0 k.castSucc - 0), show |(2 / 11 : ℝ) * -1| ≤ 1 by norm_num]
  let δ := correctedStagePrefactor implicitMidpointTableau 0 10 9 1 ε
  have hmul : 2 * errorOmega implicitMidpointTableau δ δ ≤
      1 * 10 * errorTheta implicitMidpointTableau δ ^ 2 := by
    rw [show δ = fun _ ↦ δ 0 by ext i; rw [Subsingleton.elim i 0],
      errorOmega_implicitMidpointTableau, errorTheta_implicitMidpointTableau]
    nlinarith [sq_nonneg (δ 0)]
  have hstep := norm_stabilized_step_error_le_of_mul_le
    implicitMidpointTableau_isDiagonallyImplicit implicitMidpointTableau_hasPositiveDiag
    implicitMidpointTableau_isAlgebraicallyStable zero_le_one (by norm_num)
    hcontr hf_deriv.norm_sub_le hmul hz_sol hy_damped
  exact ⟨f, fApprox, J, 1, ε, z_n, y_n, zStage, yIter, hcontr, hf_deriv, one_pos, hstiff,
    hne (by norm_num), hfApprox_ne, hJ0, hJ_ne, hcpert_eq ▸ hne (by norm_num), hz_sol, hy_damped,
    hmul, hstep⟩
end NonVacuity

end Papers.arxiv_2603_24451
end
