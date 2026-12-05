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

public import Papers.arxiv_2603_24451.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Concrete SDIRK Schemes and Stage-Eliminated Perturbation Bounds

Concrete singly diagonally implicit Runge–Kutta (SDIRK) schemes of orders two, three, and four,
verification of their diagonally implicit algebraic $B$-stability conditions under standard Lean
axioms, and explicit stage-eliminated single-step perturbation error bounds for the implicit
midpoint rule (SDIRK2) and Nørsett's two-stage third-order scheme (SDIRK3).

## Main declarations

- `Papers.arxiv_2603_24451.implicitMidpointTableau_hasPerturbedDIRKCoeffs`,
  `Papers.arxiv_2603_24451.imr_norm_stage_error_le`,
  `Papers.arxiv_2603_24451.imr_norm_step_error_sq_le`,
  `Papers.arxiv_2603_24451.imr_norm_step_error_le`,
  `Papers.arxiv_2603_24451.imr_norm_step_error_le_of_large_dt`: IMR / SDIRK2 coefficient
  verification and unconditional and stiff single-step perturbation bounds.
- `Papers.arxiv_2603_24451.sdirk3Gamma`, `Papers.arxiv_2603_24451.sdirk3Tableau`,
  `Papers.arxiv_2603_24451.sdirk3Tableau_hasPerturbedDIRKCoeffs`,
  `Papers.arxiv_2603_24451.sdirk3Tableau_isOrderThree`,
  `Papers.arxiv_2603_24451.dirk2_norm_stage_one_error_le`,
  `Papers.arxiv_2603_24451.sdirk3_norm_step_error_le`,
  `Papers.arxiv_2603_24451.sdirk3_norm_step_error_le_of_large_dt`: Nørsett SDIRK3 tableau,
  general 2-stage DIRK stage elimination, and unconditional and stiff step error bounds.
- `Papers.arxiv_2603_24451.sdirk4Alpha`, `Papers.arxiv_2603_24451.sdirk4Alpha_cubic`,
  `Papers.arxiv_2603_24451.one_lt_sdirk4Alpha`, `Papers.arxiv_2603_24451.sdirk4Tableau`,
  `Papers.arxiv_2603_24451.sdirk4Tableau_hasPerturbedDIRKCoeffs`,
  `Papers.arxiv_2603_24451.sdirk4Tableau_order_four_conditions`: Crouzeix 3-stage 4th-order
  SDIRK4 tableau, trigonometric cubic root, algebraic $B$-stability, and order-4 tree identities.

## Source correspondence

- `main.tex` (`arXiv:2603.24451`, Section 2.1, `main.tex:407-649`):
  - `\label{IMR}`, `\label{MPIMR}` (`main.tex:407-493`):
    `implicitMidpointTableau_hasPerturbedDIRKCoeffs`, `implicitMidpointTableau_hasPositiveDiag`,
    `implicitMidpoint_isStageSolution_iff`, `implicitMidpoint_isMPDIRKStageSolution_iff`,
    `imr_norm_stage_error_le`, `imr_norm_step_error_sq_le_of_lipschitz`,
    `imr_norm_step_error_sq_le`, `imr_norm_step_error_le`, `imr_norm_step_error_le_of_large_dt`.
  - `\label{SDIRK3}`, `\label{SDIRKbound2}`
    (`main.tex:498-622`): `sdirk3Gamma`, `sdirk3Tableau`, `sdirk3Tableau_hasPerturbedDIRKCoeffs`,
    `sdirk3Tableau_hasPositiveDiag`, `sdirk3Tableau_isOrderThree`, `sdirk3_isStageSolution_iff`,
    `sdirk3_isMPDIRKStageSolution_iff`, `dirk2_norm_stage_zero_error_le`,
    `dirk2_norm_stage_one_error_le`, `sdirk3_norm_stage_zero_error_le`,
    `sdirk3_norm_stage_one_error_le`, `sdirk3_norm_stage_one_error_le_simplified`,
    `sdirk3_norm_step_error_sq_le`, `sdirk3_norm_step_error_le`,
    `sdirk3_norm_step_error_le_of_large_dt`.
  - `\label{SDIRK4}`, `\label{MPSDIRK4}` (`main.tex:624-648`): `sdirk4Alpha`, `sdirk4Alpha_cubic`,
    `one_lt_sdirk4Alpha`, `sdirk4Tableau`, `sdirk4Tableau_hasPerturbedDIRKCoeffs`,
    `sdirk4Tableau_hasPositiveDiag`, `sdirk4Tableau_isOrderThree`,
    `sdirk4Tableau_order_four_conditions`, `sdirk4_isStageSolution_iff`,
    `sdirk4_isMPDIRKStageSolution_iff`.

## Formalization Notes

None in this module.
-/

public section
namespace Papers.arxiv_2603_24451
open scoped Matrix

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]; rfl

/-! ### Implicit Midpoint Rule (SDIRK2) -/
section ImplicitMidpoint
/-- Strict positivity `a_{00} = 1 / 2 > 0` of the diagonal entry of `implicitMidpointTableau`. -/
theorem implicitMidpointTableau_hasPositiveDiag : HasPositiveDiag implicitMidpointTableau := by
  rw [hasPositiveDiag_iff]; intro _; simp
/-- Verification of `HasPerturbedDIRKCoeffs` for `implicitMidpointTableau`. -/
theorem implicitMidpointTableau_hasPerturbedDIRKCoeffs :
    HasPerturbedDIRKCoeffs implicitMidpointTableau := by
  rw [hasPerturbedDIRKCoeffs_iff]
  exact ⟨implicitMidpointTableau_isDiagonallyImplicit,
    implicitMidpointTableau_hasPositiveDiag.diag_nonneg, fun _ ↦ by simp,
    implicitMidpointTableau_isNodeConsistent, fun i j _ ↦ Subsingleton.elim i j,
    implicitMidpointTableau_isAlgebraicallyStable.2⟩

section StageFormulation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Equivalence between `ButcherTableau.IsStageSolution` for `implicitMidpointTableau` and the
single-stage implicit midpoint equation `z^{(0)} = z_n + (dt / 2) • f(z^{(0)})`. -/
theorem implicitMidpoint_isStageSolution_iff {f : E → E} {dt : ℝ} {z_n : E}
    {zStage : Fin 1 → E} :
    implicitMidpointTableau.IsStageSolution f dt z_n zStage ↔
      zStage 0 = z_n + (dt / 2) • f (zStage 0) := by
  rw [ButcherTableau.isStageSolution_iff_forall, Fin.forall_fin_one]
  simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, smul_smul]
  rw [show dt * (1 / 2 : ℝ) = dt / 2 by ring, eq_comm]
/-- Equivalence between `IsMPDIRKStageSolution` for `implicitMidpointTableau` and the perturbed
single-stage implicit midpoint equation `y^{(0)} = y_n + (dt / 2) • fApprox(y^{(0)})`. -/
theorem implicitMidpoint_isMPDIRKStageSolution_iff {f fApprox : E → E} {dt : ℝ} {y_n : E}
    {yStage : Fin 1 → E} :
    IsMPDIRKStageSolution implicitMidpointTableau f fApprox dt y_n yStage ↔
      yStage 0 = y_n + (dt / 2) • fApprox (yStage 0) := by
  rw [isMPDIRKStageSolution_iff, Fin.forall_fin_one]
  have hIio : Finset.Iio (0 : Fin 1) = ∅ := by ext j; simp
  simp only [hIio, Finset.sum_empty, zero_add, implicitMidpointTableau_matrix_apply, smul_smul]
  rw [show dt * (1 / 2 : ℝ) = dt / 2 by ring]
end StageFormulation

section IMRBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma dirk_norm_stage_zero_error_le {s : ℕ} {T : ButcherTableau (s + 1)}
    (hdirk : T.IsDiagonallyImplicit) (ha00 : 0 ≤ T.matrix 0 0) {f fApprox : H → H} {dt ε₀ : ℝ}
    (hcontr : IsContractive f) (hdt : 0 ≤ dt) {z_n y_n : H} {zStage yStage : Fin (s + 1) → H}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hpert : ‖perturbation f fApprox (yStage 0)‖ ≤ ε₀) :
    ‖zStage 0 - yStage 0‖ ≤ ‖z_n - y_n‖ + (dt * T.matrix 0 0) * ε₀ := by
  have herr := stage_error_eq hdirk hz hy 0
  have hIic : Finset.Iic (0 : Fin (s + 1)) = {0} := by ext j; simp
  rw [hIic, Finset.sum_singleton, smul_smul] at herr
  have hδ : 0 ≤ dt * T.matrix 0 0 := mul_nonneg hdt ha00
  have hmon := prop1_norm_sub_le_of_isContractive hcontr hδ (yStage 0) (zStage 0)
  rw [show (zStage 0 - yStage 0) - (dt * T.matrix 0 0) • (f (zStage 0) - f (yStage 0)) =
      (z_n - y_n) + (dt * T.matrix 0 0) • perturbation f fApprox (yStage 0) by
    rw [herr]; abel] at hmon
  have htri := norm_add_le (z_n - y_n) ((dt * T.matrix 0 0) • perturbation f fApprox (yStage 0))
  rw [norm_smul, Real.norm_of_nonneg hδ] at htri
  linarith [mul_le_mul_of_nonneg_left hpert hδ]
/-- Stage perturbation error bound for the implicit midpoint rule under contractive `f`:
`‖z^{(0)} - y^{(0)}‖ ≤ ‖z_n - y_n‖ + (1 / 2) * dt * ε₁`. -/
theorem imr_norm_stage_error_le {f fApprox : H → H} {dt ε₁ : ℝ}
    (hcontr : IsContractive f) (hdt : 0 ≤ dt) {z_n y_n : H} {zStage yStage : Fin 1 → H}
    (hz : implicitMidpointTableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution implicitMidpointTableau f fApprox dt y_n yStage)
    (hpert : ‖perturbation f fApprox (yStage 0)‖ ≤ ε₁) :
    ‖zStage 0 - yStage 0‖ ≤ ‖z_n - y_n‖ + (1 / 2) * dt * ε₁ := by
  have h0 := dirk_norm_stage_zero_error_le implicitMidpointTableau_isDiagonallyImplicit
    (implicitMidpointTableau_hasPositiveDiag.diag_nonneg 0) hcontr hdt hz hy hpert
  simpa [mul_assoc, mul_left_comm, mul_comm] using h0
/-- Completed-square single-step squared error bound for mixed-accuracy implicit midpoint under
contractive and `L`-Lipschitz `f`. -/
theorem imr_norm_step_error_sq_le_of_lipschitz {f fApprox : H → H} {L dt ε₁ : ℝ}
    (hdt : 0 ≤ dt) (hL : 0 ≤ L) (hcontr : IsContractive f)
    (hlip : ∀ z y : H, ‖f z - f y‖ ≤ L * ‖z - y‖) {z_n y_n : H} {zStage yStage : Fin 1 → H}
    (hz : implicitMidpointTableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution implicitMidpointTableau f fApprox dt y_n yStage)
    (hpert : ‖perturbation f fApprox (yStage 0)‖ ≤ ε₁) :
    ‖implicitMidpointTableau.stageOut f dt z_n zStage -
        implicitMidpointTableau.stageOut f dt y_n yStage‖ ^ 2 ≤
      (‖z_n - y_n‖ + (1 / 2) * dt ^ 2 * L * ε₁) ^ 2 +
        (1 / 2 - (1 / 4) * dt * L) * dt ^ 3 * L * ε₁ ^ 2 := by
  have hε : 0 ≤ ε₁ := le_trans (norm_nonneg _) hpert
  have hstep := norm_step_error_sq_le_of_lipschitz implicitMidpointTableau_isDiagonallyImplicit
    implicitMidpointTableau_hasPositiveDiag.diag_nonneg
    implicitMidpointTableau_isAlgebraicallyStable hdt hL hcontr hlip hz hy
    (ε := fun _ ↦ ε₁) (fun i ↦ by rw [Subsingleton.elim i 0]; exact hpert)
  simp only [Fin.sum_univ_one, implicitMidpointTableau_weights_apply,
    implicitMidpointTableau_matrix_apply] at hstep
  have hmul := mul_le_mul_of_nonneg_left (imr_norm_stage_error_le hcontr hdt hz hy hpert)
    (show 0 ≤ dt ^ 2 * L * ε₁ by positivity)
  linarith
/-- Completed-square single-step squared error bound for mixed-accuracy implicit midpoint under
contractive `f` with `HasBoundedDerivative f L`. -/
theorem imr_norm_step_error_sq_le {f fApprox : H → H} {L dt ε₁ : ℝ}
    (hdt : 0 ≤ dt) (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    {z_n y_n : H} {zStage yStage : Fin 1 → H}
    (hz : implicitMidpointTableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution implicitMidpointTableau f fApprox dt y_n yStage)
    (hpert : ‖perturbation f fApprox (yStage 0)‖ ≤ ε₁) :
    ‖implicitMidpointTableau.stageOut f dt z_n zStage -
        implicitMidpointTableau.stageOut f dt y_n yStage‖ ^ 2 ≤
      (‖z_n - y_n‖ + (1 / 2) * dt ^ 2 * L * ε₁) ^ 2 +
        (1 / 2 - (1 / 4) * dt * L) * dt ^ 3 * L * ε₁ ^ 2 := by
  exact imr_norm_step_error_sq_le_of_lipschitz hdt hf.nonneg hcontr hf.norm_sub_le hz hy hpert
/-- Unconditional single-step perturbation error bound for mixed-accuracy implicit midpoint under
contractive `f` with `HasBoundedDerivative f L`. -/
theorem imr_norm_step_error_le {f fApprox : H → H} {L dt ε₁ : ℝ}
    (hdt : 0 ≤ dt) (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    {z_n y_n : H} {zStage yStage : Fin 1 → H}
    (hz : implicitMidpointTableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution implicitMidpointTableau f fApprox dt y_n yStage)
    (hpert : ‖perturbation f fApprox (yStage 0)‖ ≤ ε₁) :
    ‖implicitMidpointTableau.stageOut f dt z_n zStage -
        implicitMidpointTableau.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + (1 / 2) * ε₁ * dt ^ 2 * L + ε₁ * dt * Real.sqrt (dt * L / 2) := by
  have hL : 0 ≤ L := hf.nonneg
  have hε : 0 ≤ ε₁ := le_trans (norm_nonneg _) hpert
  have hsq := imr_norm_step_error_sq_le hdt hcontr hf hz hy hpert
  let A : ℝ := ‖z_n - y_n‖ + (1 / 2) * ε₁ * dt ^ 2 * L
  let B : ℝ := ε₁ * dt * Real.sqrt (dt * L / 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBsq : B ^ 2 = (1 / 2) * dt ^ 3 * L * ε₁ ^ 2 := by
    dsimp only [B]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hneg : 0 ≤ (1 / 4) * dt ^ 4 * L ^ 2 * ε₁ ^ 2 := by positivity
  have hcross : 0 ≤ 2 * A * B := by positivity
  rw [show ‖z_n - y_n‖ + (1 / 2) * dt ^ 2 * L * ε₁ = A by dsimp only [A]; ring] at hsq
  exact (abs_le_of_sq_le_sq' (by linarith [hsq, hBsq]) (add_nonneg hA hB)).2
/-- Stiff-regime single-step perturbation error bound for mixed-accuracy implicit midpoint under
`0 < L`, `2 / L ≤ dt`, contractive `f`, and `HasBoundedDerivative f L`. -/
theorem imr_norm_step_error_le_of_large_dt {f fApprox : H → H} {L dt ε₁ : ℝ}
    (hL : 0 < L) (hdt_large : 2 / L ≤ dt) (hcontr : IsContractive f)
    (hf : HasBoundedDerivative f L) {z_n y_n : H} {zStage yStage : Fin 1 → H}
    (hz : implicitMidpointTableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution implicitMidpointTableau f fApprox dt y_n yStage)
    (hpert : ‖perturbation f fApprox (yStage 0)‖ ≤ ε₁) :
    ‖implicitMidpointTableau.stageOut f dt z_n zStage -
        implicitMidpointTableau.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + (1 / 2) * ε₁ * dt ^ 2 * L := by
  have hdt : 0 ≤ dt := le_trans (by positivity) hdt_large
  have hε : 0 ≤ ε₁ := le_trans (norm_nonneg _) hpert
  have hsq := imr_norm_step_error_sq_le hdt hcontr hf hz hy hpert
  have h2le : 2 ≤ dt * L := (div_le_iff₀ hL).mp hdt_large
  have hrem : (1 / 2 - (1 / 4) * dt * L) * (dt ^ 3 * L * ε₁ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have heq : (‖z_n - y_n‖ + (1 / 2) * dt ^ 2 * L * ε₁) ^ 2 =
      (‖z_n - y_n‖ + (1 / 2) * ε₁ * dt ^ 2 * L) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
end IMRBounds
end ImplicitMidpoint

/-! ### Two-Stage Third-Order SDIRK3 -/
section SDIRK3
/-- Diagonal parameter `γ = (√3 + 3) / 6` of Nørsett's two-stage third-order SDIRK3 method. -/
noncomputable def sdirk3Gamma : ℝ := (Real.sqrt 3 + 3) / 6
/-- Definitional unfolding of `sdirk3Gamma`. -/
lemma sdirk3Gamma_def : sdirk3Gamma = (Real.sqrt 3 + 3) / 6 := by rfl
/-- Lower bound `1 / 2 < sdirk3Gamma`. -/
theorem sdirk3Gamma_gt_half : 1 / 2 < sdirk3Gamma := by
  rw [sdirk3Gamma_def]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
/-- Strict positivity `0 < sdirk3Gamma`. -/
theorem sdirk3Gamma_pos : 0 < sdirk3Gamma := by linarith [sdirk3Gamma_gt_half]
/-- Defining quadratic polynomial identity `γ^2 - γ + 1 / 6 = 0` for `sdirk3Gamma`. -/
theorem sdirk3Gamma_sq : sdirk3Gamma ^ 2 - sdirk3Gamma + 1 / 6 = 0 := by
  rw [sdirk3Gamma_def]
  linear_combination (1 / 36 : ℝ) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
/-- Sign-resolved absolute value `|1 - 2 γ| = 2 γ - 1` for the subdiagonal entry of SDIRK3. -/
theorem abs_one_sub_two_sdirk3Gamma : |1 - 2 * sdirk3Gamma| = 2 * sdirk3Gamma - 1 := by
  rw [abs_of_neg (by linarith [sdirk3Gamma_gt_half])]; ring
/-- Strict positivity `0 < 3 γ - 1` of the SDIRK3 stiff error growth factor. -/
theorem three_sdirk3Gamma_sub_one_pos : 0 < 3 * sdirk3Gamma - 1 := by
  linarith [sdirk3Gamma_gt_half]
/-- Nørsett's 2-stage 3rd-order SDIRK3 Butcher tableau with `A = [[γ, 0], [1 - 2γ, γ]]`,
`b = [1 / 2, 1 / 2]`, and `c = [γ, 1 - γ]`. -/
noncomputable def sdirk3Tableau : ButcherTableau 2 :=
  ⟨!![sdirk3Gamma, 0; 1 - 2 * sdirk3Gamma, sdirk3Gamma], fun _ ↦ 1 / 2,
    ![sdirk3Gamma, 1 - sdirk3Gamma]⟩
/-- Definitional unfolding of `sdirk3Tableau`. -/
lemma sdirk3Tableau_def :
    sdirk3Tableau = ⟨!![sdirk3Gamma, 0; 1 - 2 * sdirk3Gamma, sdirk3Gamma], fun _ ↦ 1 / 2,
      ![sdirk3Gamma, 1 - sdirk3Gamma]⟩ := by rfl
/-- Entry `(0, 0)` of `sdirk3Tableau.matrix`. -/
@[simp, grind =] lemma sdirk3Tableau_matrix_zero_zero :
    sdirk3Tableau.matrix 0 0 = sdirk3Gamma := by rfl
/-- Entry `(0, 1)` of `sdirk3Tableau.matrix`. -/
@[simp, grind =] lemma sdirk3Tableau_matrix_zero_one : sdirk3Tableau.matrix 0 1 = 0 := by rfl
/-- Entry `(1, 0)` of `sdirk3Tableau.matrix`. -/
@[simp, grind =] lemma sdirk3Tableau_matrix_one_zero :
    sdirk3Tableau.matrix 1 0 = 1 - 2 * sdirk3Gamma := by rfl
/-- Entry `(1, 1)` of `sdirk3Tableau.matrix`. -/
@[simp, grind =] lemma sdirk3Tableau_matrix_one_one :
    sdirk3Tableau.matrix 1 1 = sdirk3Gamma := by rfl
/-- Uniform quadrature weights `b_i = 1 / 2` of `sdirk3Tableau`. -/
@[simp, grind =] lemma sdirk3Tableau_weights_apply (i : Fin 2) :
    sdirk3Tableau.weights i = 1 / 2 := by rfl
/-- First stage abscissa `c_0 = γ` of `sdirk3Tableau`. -/
@[simp, grind =] lemma sdirk3Tableau_nodes_zero : sdirk3Tableau.nodes 0 = sdirk3Gamma := by rfl
/-- Second stage abscissa `c_1 = 1 - γ` of `sdirk3Tableau`. -/
@[simp, grind =] lemma sdirk3Tableau_nodes_one :
    sdirk3Tableau.nodes 1 = 1 - sdirk3Gamma := by rfl
/-- Strict positivity `a_{ii} = γ > 0` of the diagonal entries of `sdirk3Tableau`. -/
theorem sdirk3Tableau_hasPositiveDiag : HasPositiveDiag sdirk3Tableau := by
  rw [hasPositiveDiag_iff, Fin.forall_fin_two]; simp [sdirk3Gamma_pos]
/-- Verification of `HasPerturbedDIRKCoeffs` for `sdirk3Tableau`. -/
theorem sdirk3Tableau_hasPerturbedDIRKCoeffs : HasPerturbedDIRKCoeffs sdirk3Tableau := by
  rw [hasPerturbedDIRKCoeffs_iff]
  have hdirk : sdirk3Tableau.IsDiagonallyImplicit := by
    rw [ButcherTableau.isDiagonallyImplicit_iff, Fin.forall_fin_two]
    constructor <;> (rw [Fin.forall_fin_two]; simp)
  have hcons : sdirk3Tableau.IsNodeConsistent := by
    rw [ButcherTableau.isNodeConsistent_iff, Fin.forall_fin_two]
    exact ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]; ring⟩
  have hinj : Function.Injective sdirk3Tableau.nodes := by
    change ∀ i j : Fin 2, sdirk3Tableau.nodes i = sdirk3Tableau.nodes j → i = j
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;>
      simp only [sdirk3Tableau_nodes_zero, sdirk3Tableau_nodes_one] <;>
      refine ⟨?_, ?_⟩ <;> intro _ <;> try trivial
    all_goals linarith [sdirk3Gamma_gt_half]
  have hpsd : sdirk3Tableau.burrageButcherMatrix.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨sdirk3Tableau.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩
    rw [show star x ⬝ᵥ (sdirk3Tableau.burrageButcherMatrix *ᵥ x) =
        (sdirk3Gamma - 1 / 4) * (x 0 - x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    exact mul_nonneg (by linarith [sdirk3Gamma_gt_half]) (sq_nonneg _)
  exact ⟨hdirk, sdirk3Tableau_hasPositiveDiag.diag_nonneg, fun _ ↦ by simp, hcons, hinj, hpsd⟩
/-- Verification of all classical third-order Butcher conditions `IsOrderThree` for
`sdirk3Tableau`. -/
theorem sdirk3Tableau_isOrderThree : sdirk3Tableau.IsOrderThree := by
  have hsq := sdirk3Gamma_sq
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨by simp, by simp [Fin.sum_univ_two]; ring⟩, ?_, ?_⟩ <;>
    (simp [Fin.sum_univ_two]; grind)

section StageFormulation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Equivalence between `ButcherTableau.IsStageSolution` for `sdirk3Tableau` and the coupled
two-stage SDIRK3 equations. -/
theorem sdirk3_isStageSolution_iff {f : E → E} {dt : ℝ} {z_n : E} {zStage : Fin 2 → E} :
    sdirk3Tableau.IsStageSolution f dt z_n zStage ↔
      zStage 0 = z_n + (sdirk3Gamma * dt) • f (zStage 0) ∧
        zStage 1 = z_n + ((1 - 2 * sdirk3Gamma) * dt) • f (zStage 0) +
          (sdirk3Gamma * dt) • f (zStage 1) := by
  rw [ButcherTableau.isStageSolution_iff_forall, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, sdirk3Tableau_matrix_zero_zero, sdirk3Tableau_matrix_zero_one,
    sdirk3Tableau_matrix_one_zero, sdirk3Tableau_matrix_one_one, zero_smul, add_zero, smul_add,
    smul_smul, add_assoc]
  rw [mul_comm dt sdirk3Gamma, mul_comm dt (1 - 2 * sdirk3Gamma)]
  exact and_congr eq_comm eq_comm
/-- Equivalence between `IsMPDIRKStageSolution` for `sdirk3Tableau` and the mixed-accuracy
two-stage SDIRK3 equations. -/
theorem sdirk3_isMPDIRKStageSolution_iff {f fApprox : E → E} {dt : ℝ} {y_n : E}
    {yStage : Fin 2 → E} :
    IsMPDIRKStageSolution sdirk3Tableau f fApprox dt y_n yStage ↔
      yStage 0 = y_n + (sdirk3Gamma * dt) • fApprox (yStage 0) ∧
        yStage 1 = y_n + ((1 - 2 * sdirk3Gamma) * dt) • f (yStage 0) +
          (sdirk3Gamma * dt) • fApprox (yStage 1) := by
  rw [isMPDIRKStageSolution_iff, Fin.forall_fin_two]
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by ext j; simp
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
  simp only [hIio0, Finset.sum_empty, zero_add, hIio1, Finset.sum_singleton,
    sdirk3Tableau_matrix_zero_zero, sdirk3Tableau_matrix_one_zero, sdirk3Tableau_matrix_one_one,
    smul_add, smul_smul, add_assoc]
  rw [mul_comm dt sdirk3Gamma, mul_comm dt (1 - 2 * sdirk3Gamma)]
end StageFormulation

section TwoStageAndSDIRK3Bounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- General first-stage perturbation error bound for any 2-stage diagonally implicit tableau with
`0 ≤ a_{00}` and contractive `f`. -/
theorem dirk2_norm_stage_zero_error_le {T : ButcherTableau 2} (hdirk : T.IsDiagonallyImplicit)
    (ha00 : 0 ≤ T.matrix 0 0) {f fApprox : H → H} {dt ε₀ : ℝ}
    (hcontr : IsContractive f) (hdt : 0 ≤ dt) {z_n y_n : H} {zStage yStage : Fin 2 → H}
    (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hpert : ‖perturbation f fApprox (yStage 0)‖ ≤ ε₀) :
    ‖zStage 0 - yStage 0‖ ≤ ‖z_n - y_n‖ + T.matrix 0 0 * ε₀ * dt := by
  linarith [dirk_norm_stage_zero_error_le hdirk ha00 hcontr hdt hz hy hpert]
/-- General second-stage perturbation error bound for any 2-stage diagonally implicit tableau with
`0 < a_{00}`, `0 ≤ a_{11}`, and contractive `f`. -/
theorem dirk2_norm_stage_one_error_le {T : ButcherTableau 2} (hdirk : T.IsDiagonallyImplicit)
    (ha00 : 0 < T.matrix 0 0) (ha11 : 0 ≤ T.matrix 1 1) {f fApprox : H → H} {dt : ℝ}
    {ε : Fin 2 → ℝ} (hcontr : IsContractive f) (hdt : 0 ≤ dt) {z_n y_n : H}
    {zStage yStage : Fin 2 → H} (hz : T.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution T f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin 2, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) :
    ‖zStage 1 - yStage 1‖ ≤
      (1 + 2 * |T.matrix 1 0| / T.matrix 0 0) * ‖z_n - y_n‖ +
        dt * (2 * |T.matrix 1 0| * ε 0 + T.matrix 1 1 * ε 1) := by
  let r : ℝ := T.matrix 1 0 / T.matrix 0 0
  let d₀ : H := z_n - y_n
  let e₀ : H := zStage 0 - yStage 0
  let p₀ : H := perturbation f fApprox (yStage 0)
  let p₁ : H := perturbation f fApprox (yStage 1)
  have hIic0 : Finset.Iic (0 : Fin 2) = {0} := by ext j; simp
  have hIic1 : Finset.Iic (1 : Fin 2) = Finset.univ := by ext j; fin_cases j <;> simp
  have herr0 := stage_error_eq hdirk hz hy 0
  rw [hIic0, Finset.sum_singleton, smul_smul] at herr0
  have herr1 := stage_error_eq hdirk hz hy 1
  rw [hIic1, Fin.sum_univ_two, smul_add, smul_smul, smul_smul] at herr1
  have hne : T.matrix 0 0 ≠ 0 := ha00.ne'
  have hdf0 : (dt * T.matrix 0 0) • (f (zStage 0) - f (yStage 0)) =
      e₀ - d₀ - (dt * T.matrix 0 0) • p₀ := by dsimp only [e₀, d₀, p₀]; rw [herr0]; abel
  have hscale : (dt * T.matrix 1 0) • (f (zStage 0) - f (yStage 0)) =
      r • (e₀ - d₀ - (dt * T.matrix 0 0) • p₀) := by
    rw [← hdf0, smul_smul]; dsimp only [r]; congr 1; field_simp
  have hm0 : r • ((dt * T.matrix 0 0) • p₀) = (dt * T.matrix 1 0) • p₀ := by
    rw [smul_smul]; dsimp only [r]; congr 1; field_simp
  have hmon := prop1_norm_sub_le_of_isContractive hcontr (mul_nonneg hdt ha11)
    (yStage 1) (zStage 1)
  rw [show (zStage 1 - yStage 1) - (dt * T.matrix 1 1) • (f (zStage 1) - f (yStage 1)) =
      (d₀ - r • d₀) + r • e₀ - (dt * T.matrix 1 0) • p₀ + (dt * T.matrix 1 1) • p₁ by
    rw [show (zStage 1 - yStage 1) - (dt * T.matrix 1 1) • (f (zStage 1) - f (yStage 1)) =
      d₀ + (dt * T.matrix 1 0) • (f (zStage 0) - f (yStage 0)) + (dt * T.matrix 1 1) • p₁ by
      dsimp only [d₀, p₁]; rw [herr1]; abel, hscale, smul_sub, smul_sub, hm0]; abel] at hmon
  have ht1 := norm_add_le ((d₀ - r • d₀) + r • e₀ - (dt * T.matrix 1 0) • p₀)
    ((dt * T.matrix 1 1) • p₁)
  have ht2 := norm_sub_le ((d₀ - r • d₀) + r • e₀) ((dt * T.matrix 1 0) • p₀)
  have ht3 := norm_add_le (d₀ - r • d₀) (r • e₀)
  have ht4 := norm_sub_le d₀ (r • d₀)
  dsimp only [r] at ht1 ht2 ht3 ht4
  simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ha00, abs_of_nonneg hdt,
    abs_of_nonneg ha11] at ht1 ht2 ht3 ht4
  have hst0 := dirk2_norm_stage_zero_error_le hdirk ha00.le hcontr hdt hz hy (hpert 0)
  have hst0_mul : (|T.matrix 1 0| / T.matrix 0 0) * ‖e₀‖ ≤
      (|T.matrix 1 0| / T.matrix 0 0) * ‖d₀‖ + |T.matrix 1 0| * ε 0 * dt := by
    calc (|T.matrix 1 0| / T.matrix 0 0) * ‖e₀‖
      ≤ (|T.matrix 1 0| / T.matrix 0 0) * (‖d₀‖ + T.matrix 0 0 * ε 0 * dt) :=
        mul_le_mul_of_nonneg_left hst0 (div_nonneg (abs_nonneg _) ha00.le)
      _ = (|T.matrix 1 0| / T.matrix 0 0) * ‖d₀‖ + |T.matrix 1 0| * ε 0 * dt := by field_simp
  have hp0 := mul_le_mul_of_nonneg_left (hpert 0) (show 0 ≤ dt * |T.matrix 1 0| by positivity)
  have hp1 := mul_le_mul_of_nonneg_left (hpert 1) (show 0 ≤ dt * T.matrix 1 1 by positivity)
  have hexp : ‖d₀‖ + (|T.matrix 1 0| / T.matrix 0 0) * ‖d₀‖ +
      ((|T.matrix 1 0| / T.matrix 0 0) * ‖d₀‖ + |T.matrix 1 0| * ε 0 * dt) +
      (dt * |T.matrix 1 0|) * ε 0 + (dt * T.matrix 1 1) * ε 1 =
      (1 + 2 * |T.matrix 1 0| / T.matrix 0 0) * ‖d₀‖ +
        dt * (2 * |T.matrix 1 0| * ε 0 + T.matrix 1 1 * ε 1) := by ring
  dsimp only [d₀, e₀, p₀, p₁] at ht1 ht2 ht3 ht4 hst0_mul hexp
  linarith
/-- First-stage perturbation error bound for `sdirk3Tableau`. -/
theorem sdirk3_norm_stage_zero_error_le {f fApprox : H → H} {dt : ℝ} {ε : Fin 2 → ℝ}
    (hcontr : IsContractive f) (hdt : 0 ≤ dt) {z_n y_n : H} {zStage yStage : Fin 2 → H}
    (hz : sdirk3Tableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution sdirk3Tableau f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin 2, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) :
    ‖zStage 0 - yStage 0‖ ≤ ‖z_n - y_n‖ + sdirk3Gamma * ε 0 * dt := by
  simpa using dirk2_norm_stage_zero_error_le
    sdirk3Tableau_hasPerturbedDIRKCoeffs.isDiagonallyImplicit sdirk3Gamma_pos.le hcontr hdt hz hy
    (hpert 0)
/-- Second-stage perturbation error bound for `sdirk3Tableau` in absolute-value form. -/
theorem sdirk3_norm_stage_one_error_le {f fApprox : H → H} {dt : ℝ} {ε : Fin 2 → ℝ}
    (hcontr : IsContractive f) (hdt : 0 ≤ dt) {z_n y_n : H} {zStage yStage : Fin 2 → H}
    (hz : sdirk3Tableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution sdirk3Tableau f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin 2, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) :
    ‖zStage 1 - yStage 1‖ ≤
      (1 + 2 * |1 - 2 * sdirk3Gamma| / sdirk3Gamma) * ‖z_n - y_n‖ +
        dt * (2 * |1 - 2 * sdirk3Gamma| * ε 0 + sdirk3Gamma * ε 1) := by
  simpa using dirk2_norm_stage_one_error_le
    sdirk3Tableau_hasPerturbedDIRKCoeffs.isDiagonallyImplicit sdirk3Gamma_pos sdirk3Gamma_pos.le
    hcontr hdt hz hy hpert
/-- Simplified second-stage perturbation error bound for `sdirk3Tableau` after resolving
`|1 - 2 γ| = 2 γ - 1`. -/
theorem sdirk3_norm_stage_one_error_le_simplified {f fApprox : H → H} {dt : ℝ} {ε : Fin 2 → ℝ}
    (hcontr : IsContractive f) (hdt : 0 ≤ dt) {z_n y_n : H} {zStage yStage : Fin 2 → H}
    (hz : sdirk3Tableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution sdirk3Tableau f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin 2, ‖perturbation f fApprox (yStage i)‖ ≤ ε i) :
    ‖zStage 1 - yStage 1‖ ≤
      ((5 * sdirk3Gamma - 2) / sdirk3Gamma) * ‖z_n - y_n‖ +
        dt * ((4 * sdirk3Gamma - 2) * ε 0 + sdirk3Gamma * ε 1) := by
  have h1 := sdirk3_norm_stage_one_error_le hcontr hdt hz hy hpert
  have hne : sdirk3Gamma ≠ 0 := sdirk3Gamma_pos.ne'
  rw [abs_one_sub_two_sdirk3Gamma, show 1 + 2 * (2 * sdirk3Gamma - 1) / sdirk3Gamma =
    (5 * sdirk3Gamma - 2) / sdirk3Gamma by field_simp; ring] at h1
  linarith
/-- Completed-square single-step squared error bound for `sdirk3Tableau` under uniform stage
perturbation bound `ε_max`, contractive `f`, and `HasBoundedDerivative f L`. -/
theorem sdirk3_norm_step_error_sq_le {f fApprox : H → H} {L dt ε_max : ℝ}
    (hdt : 0 ≤ dt) (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    {z_n y_n : H} {zStage yStage : Fin 2 → H}
    (hz : sdirk3Tableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution sdirk3Tableau f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin 2, ‖perturbation f fApprox (yStage i)‖ ≤ ε_max) :
    ‖sdirk3Tableau.stageOut f dt z_n zStage - sdirk3Tableau.stageOut f dt y_n yStage‖ ^ 2 ≤
      (‖z_n - y_n‖ + dt ^ 2 * L * ε_max * (3 * sdirk3Gamma - 1)) ^ 2 +
        dt ^ 3 * L * ε_max ^ 2 * (3 * sdirk3Gamma - 1) *
          (2 * sdirk3Gamma - dt * L * (3 * sdirk3Gamma - 1)) := by
  have hL : 0 ≤ L := hf.nonneg
  have hε : 0 ≤ ε_max := le_trans (norm_nonneg _) (hpert 0)
  have hγ : 0 < sdirk3Gamma := sdirk3Gamma_pos
  have hne : sdirk3Gamma ≠ 0 := hγ.ne'
  have hstep := lemma1_norm_step_error_sq_le sdirk3Tableau_hasPerturbedDIRKCoeffs hdt hcontr hf hz
    hy (ε := fun _ ↦ ε_max) hpert
  simp only [Fin.sum_univ_two, sdirk3Tableau_weights_apply, sdirk3Tableau_matrix_zero_zero,
    sdirk3Tableau_matrix_one_one] at hstep
  have h0 := sdirk3_norm_stage_zero_error_le hcontr hdt hz hy (ε := fun _ ↦ ε_max) hpert
  have h1 := sdirk3_norm_stage_one_error_le_simplified hcontr hdt hz hy (ε := fun _ ↦ ε_max) hpert
  have hm0 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ sdirk3Gamma * dt ^ 2 * L * ε_max by positivity)
  have hm1 : sdirk3Gamma * dt ^ 2 * L * ε_max * ‖zStage 1 - yStage 1‖ ≤
      dt ^ 2 * L * ε_max * ((5 * sdirk3Gamma - 2) * ‖z_n - y_n‖ +
        sdirk3Gamma * dt * ((4 * sdirk3Gamma - 2) * ε_max + sdirk3Gamma * ε_max)) := by
    calc sdirk3Gamma * dt ^ 2 * L * ε_max * ‖zStage 1 - yStage 1‖
      ≤ sdirk3Gamma * dt ^ 2 * L * ε_max *
          (((5 * sdirk3Gamma - 2) / sdirk3Gamma) * ‖z_n - y_n‖ +
            dt * ((4 * sdirk3Gamma - 2) * ε_max + sdirk3Gamma * ε_max)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = dt ^ 2 * L * ε_max * ((5 * sdirk3Gamma - 2) * ‖z_n - y_n‖ +
          sdirk3Gamma * dt * ((4 * sdirk3Gamma - 2) * ε_max + sdirk3Gamma * ε_max)) := by field_simp
  linarith
/-- Unconditional single-step perturbation error bound for `sdirk3Tableau` under uniform stage
perturbation bound `ε_max`, contractive `f`, and `HasBoundedDerivative f L`. -/
theorem sdirk3_norm_step_error_le {f fApprox : H → H} {L dt ε_max : ℝ}
    (hdt : 0 ≤ dt) (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    {z_n y_n : H} {zStage yStage : Fin 2 → H}
    (hz : sdirk3Tableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution sdirk3Tableau f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin 2, ‖perturbation f fApprox (yStage i)‖ ≤ ε_max) :
    ‖sdirk3Tableau.stageOut f dt z_n zStage - sdirk3Tableau.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + ε_max * dt ^ 2 * L * (3 * sdirk3Gamma - 1) +
        ε_max * dt * Real.sqrt (dt * L) * Real.sqrt (6 * sdirk3Gamma ^ 2 - 2 * sdirk3Gamma) := by
  have hL : 0 ≤ L := hf.nonneg
  have hε : 0 ≤ ε_max := le_trans (norm_nonneg _) (hpert 0)
  have hγ : 0 < sdirk3Gamma := sdirk3Gamma_pos
  have h3γ : 0 < 3 * sdirk3Gamma - 1 := three_sdirk3Gamma_sub_one_pos
  have h6γ : 0 ≤ 6 * sdirk3Gamma ^ 2 - 2 * sdirk3Gamma := by nlinarith
  have hsq := sdirk3_norm_step_error_sq_le hdt hcontr hf hz hy hpert
  let A : ℝ := ‖z_n - y_n‖ + ε_max * dt ^ 2 * L * (3 * sdirk3Gamma - 1)
  let B : ℝ := ε_max * dt * Real.sqrt (dt * L) * Real.sqrt (6 * sdirk3Gamma ^ 2 - 2 * sdirk3Gamma)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBsq : B ^ 2 = dt ^ 3 * L * ε_max ^ 2 * (3 * sdirk3Gamma - 1) * (2 * sdirk3Gamma) := by
    dsimp only [B]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h6γ]; ring
  have hneg : 0 ≤ (dt ^ 2 * L * ε_max * (3 * sdirk3Gamma - 1)) ^ 2 := sq_nonneg _
  have hcross : 0 ≤ 2 * A * B := by positivity
  rw [show ‖z_n - y_n‖ + dt ^ 2 * L * ε_max * (3 * sdirk3Gamma - 1) = A by
    dsimp only [A]; ring] at hsq
  exact (abs_le_of_sq_le_sq' (by linarith [hsq, hBsq]) (add_nonneg hA hB)).2
/-- Stiff-regime single-step perturbation error bound for `sdirk3Tableau` under `0 < L`,
`2 γ / ((3 γ - 1) L) ≤ dt`, contractive `f`, and `HasBoundedDerivative f L`. -/
theorem sdirk3_norm_step_error_le_of_large_dt {f fApprox : H → H} {L dt ε_max : ℝ}
    (hL : 0 < L) (hdt_large : 2 * sdirk3Gamma / ((3 * sdirk3Gamma - 1) * L) ≤ dt)
    (hcontr : IsContractive f) (hf : HasBoundedDerivative f L)
    {z_n y_n : H} {zStage yStage : Fin 2 → H}
    (hz : sdirk3Tableau.IsStageSolution f dt z_n zStage)
    (hy : IsMPDIRKStageSolution sdirk3Tableau f fApprox dt y_n yStage)
    (hpert : ∀ i : Fin 2, ‖perturbation f fApprox (yStage i)‖ ≤ ε_max) :
    ‖sdirk3Tableau.stageOut f dt z_n zStage - sdirk3Tableau.stageOut f dt y_n yStage‖ ≤
      ‖z_n - y_n‖ + ε_max * dt ^ 2 * L * (3 * sdirk3Gamma - 1) := by
  have hγ : 0 < sdirk3Gamma := sdirk3Gamma_pos
  have h3γ : 0 < 3 * sdirk3Gamma - 1 := three_sdirk3Gamma_sub_one_pos
  have hdt : 0 ≤ dt := le_trans (by positivity) hdt_large
  have hε : 0 ≤ ε_max := le_trans (norm_nonneg _) (hpert 0)
  have hsq := sdirk3_norm_step_error_sq_le hdt hcontr hf hz hy hpert
  have h2γ_le : 2 * sdirk3Gamma ≤ dt * ((3 * sdirk3Gamma - 1) * L) :=
    (div_le_iff₀ (mul_pos h3γ hL)).mp hdt_large
  have hrem : (dt ^ 3 * L * ε_max ^ 2 * (3 * sdirk3Gamma - 1)) *
      (2 * sdirk3Gamma - dt * L * (3 * sdirk3Gamma - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have heq : (‖z_n - y_n‖ + dt ^ 2 * L * ε_max * (3 * sdirk3Gamma - 1)) ^ 2 =
      (‖z_n - y_n‖ + ε_max * dt ^ 2 * L * (3 * sdirk3Gamma - 1)) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
end TwoStageAndSDIRK3Bounds
end SDIRK3

/-! ### Three-Stage Fourth-Order SDIRK4 -/
section SDIRK4
/-- Trigonometric root `α = (2 / √3) cos(π / 18)` parameterizing Crouzeix's three-stage
fourth-order SDIRK4 method. -/
noncomputable def sdirk4Alpha : ℝ := (2 / Real.sqrt 3) * Real.cos (Real.pi / 18)
/-- Definitional unfolding of `sdirk4Alpha`. -/
lemma sdirk4Alpha_def : sdirk4Alpha = (2 / Real.sqrt 3) * Real.cos (Real.pi / 18) := by rfl
/-- Cubic polynomial identity `3 α^3 - 3 α - 1 = 0` satisfied by `sdirk4Alpha`. -/
theorem sdirk4Alpha_cubic : 3 * sdirk4Alpha ^ 3 - 3 * sdirk4Alpha - 1 = 0 := by
  have hs_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsa : Real.sqrt 3 * sdirk4Alpha = 2 * Real.cos (Real.pi / 18) := by
    rw [sdirk4Alpha_def]; field_simp
  have hc3 : 4 * Real.cos (Real.pi / 18) ^ 3 - 3 * Real.cos (Real.pi / 18) = Real.sqrt 3 / 2 := by
    have htri := Real.cos_three_mul (Real.pi / 18)
    rw [show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.cos_pi_div_six] at htri
    exact htri.symm
  have hmul : Real.sqrt 3 * (3 * sdirk4Alpha ^ 3 - 3 * sdirk4Alpha - 1) = 0 := by
    linear_combination
      -Real.sqrt 3 * sdirk4Alpha ^ 3 * hs2 +
        ((Real.sqrt 3 * sdirk4Alpha) ^ 2 +
          2 * Real.cos (Real.pi / 18) * (Real.sqrt 3 * sdirk4Alpha) +
          4 * Real.cos (Real.pi / 18) ^ 2 - 3) * hsa + 2 * hc3
  exact (mul_eq_zero.mp hmul).resolve_left hs_ne
/-- Strict lower bound `1 < sdirk4Alpha` from strict antitone monotonicity of `cos` on `[0, π]`. -/
theorem one_lt_sdirk4Alpha : 1 < sdirk4Alpha := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_lt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 18) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.cos_pi_div_six] at hcos_lt
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := hs_pos.ne'
  have hprod : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) < sdirk4Alpha := by
    rw [sdirk4Alpha_def]; exact mul_lt_mul_of_pos_left hcos_lt (by positivity)
  have hone : (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 := by field_simp
  linarith
/-- Strict positivity `0 < sdirk4Alpha`. -/
theorem sdirk4Alpha_pos : 0 < sdirk4Alpha := by linarith [one_lt_sdirk4Alpha]
/-- Crouzeix's 3-stage 4th-order SDIRK4 Butcher tableau with
`A = [[(1 + α)/2, 0, 0], [-α/2, (1 + α)/2, 0], [1 + α, -(1 + 2α), (1 + α)/2]]`,
`b = [1/(6α^2), (6α^2 - 2)/(6α^2), 1/(6α^2)]`, and `c = [(1 + α)/2, 1/2, (1 - α)/2]`. -/
noncomputable def sdirk4Tableau : ButcherTableau 3 :=
  ⟨!![(1 + sdirk4Alpha) / 2, 0, 0; -sdirk4Alpha / 2, (1 + sdirk4Alpha) / 2, 0;
      1 + sdirk4Alpha, -(1 + 2 * sdirk4Alpha), (1 + sdirk4Alpha) / 2],
   ![1 / (6 * sdirk4Alpha ^ 2), (6 * sdirk4Alpha ^ 2 - 2) / (6 * sdirk4Alpha ^ 2),
     1 / (6 * sdirk4Alpha ^ 2)],
   ![(1 + sdirk4Alpha) / 2, 1 / 2, (1 - sdirk4Alpha) / 2]⟩
/-- Definitional unfolding of `sdirk4Tableau`. -/
lemma sdirk4Tableau_def :
    sdirk4Tableau =
      ⟨!![(1 + sdirk4Alpha) / 2, 0, 0; -sdirk4Alpha / 2, (1 + sdirk4Alpha) / 2, 0;
          1 + sdirk4Alpha, -(1 + 2 * sdirk4Alpha), (1 + sdirk4Alpha) / 2],
       ![1 / (6 * sdirk4Alpha ^ 2), (6 * sdirk4Alpha ^ 2 - 2) / (6 * sdirk4Alpha ^ 2),
         1 / (6 * sdirk4Alpha ^ 2)],
       ![(1 + sdirk4Alpha) / 2, 1 / 2, (1 - sdirk4Alpha) / 2]⟩ := by rfl
/-- Entry `(0, 0)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_zero_zero :
    sdirk4Tableau.matrix 0 0 = (1 + sdirk4Alpha) / 2 := by rfl
/-- Entry `(0, 1)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_zero_one : sdirk4Tableau.matrix 0 1 = 0 := by rfl
/-- Entry `(0, 2)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_zero_two : sdirk4Tableau.matrix 0 2 = 0 := by rfl
/-- Entry `(1, 0)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_one_zero :
    sdirk4Tableau.matrix 1 0 = -sdirk4Alpha / 2 := by rfl
/-- Entry `(1, 1)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_one_one :
    sdirk4Tableau.matrix 1 1 = (1 + sdirk4Alpha) / 2 := by rfl
/-- Entry `(1, 2)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_one_two : sdirk4Tableau.matrix 1 2 = 0 := by rfl
/-- Entry `(2, 0)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_two_zero :
    sdirk4Tableau.matrix 2 0 = 1 + sdirk4Alpha := by rfl
/-- Entry `(2, 1)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_two_one :
    sdirk4Tableau.matrix 2 1 = -(1 + 2 * sdirk4Alpha) := by rfl
/-- Entry `(2, 2)` of `sdirk4Tableau.matrix`. -/
@[simp, grind =] lemma sdirk4Tableau_matrix_two_two :
    sdirk4Tableau.matrix 2 2 = (1 + sdirk4Alpha) / 2 := by rfl
/-- First quadrature weight `b_0` of `sdirk4Tableau`. -/
@[simp, grind =] lemma sdirk4Tableau_weights_zero :
    sdirk4Tableau.weights 0 = 1 / (6 * sdirk4Alpha ^ 2) := by rfl
/-- Second quadrature weight `b_1` of `sdirk4Tableau`. -/
@[simp, grind =] lemma sdirk4Tableau_weights_one :
    sdirk4Tableau.weights 1 = (6 * sdirk4Alpha ^ 2 - 2) / (6 * sdirk4Alpha ^ 2) := by rfl
/-- Third quadrature weight `b_2` of `sdirk4Tableau`. -/
@[simp, grind =] lemma sdirk4Tableau_weights_two :
    sdirk4Tableau.weights 2 = 1 / (6 * sdirk4Alpha ^ 2) := by rfl
/-- First stage abscissa `c_0` of `sdirk4Tableau`. -/
@[simp, grind =] lemma sdirk4Tableau_nodes_zero :
    sdirk4Tableau.nodes 0 = (1 + sdirk4Alpha) / 2 := by rfl
/-- Second stage abscissa `c_1` of `sdirk4Tableau`. -/
@[simp, grind =] lemma sdirk4Tableau_nodes_one : sdirk4Tableau.nodes 1 = 1 / 2 := by rfl
/-- Third stage abscissa `c_2` of `sdirk4Tableau`. -/
@[simp, grind =] lemma sdirk4Tableau_nodes_two :
    sdirk4Tableau.nodes 2 = (1 - sdirk4Alpha) / 2 := by rfl
/-- Strict positivity `a_{ii} = (1 + α) / 2 > 0` of all diagonal entries of `sdirk4Tableau`. -/
theorem sdirk4Tableau_hasPositiveDiag : HasPositiveDiag sdirk4Tableau := by
  rw [hasPositiveDiag_iff, forall_fin_three]
  have hpos : 0 < (1 + sdirk4Alpha) / 2 := by linarith [one_lt_sdirk4Alpha]
  simp [hpos]
/-- Verification of `HasPerturbedDIRKCoeffs` for `sdirk4Tableau`. -/
theorem sdirk4Tableau_hasPerturbedDIRKCoeffs : HasPerturbedDIRKCoeffs sdirk4Tableau := by
  rw [hasPerturbedDIRKCoeffs_iff]
  have hα_gt : 1 < sdirk4Alpha := one_lt_sdirk4Alpha
  have hα_pos : 0 < sdirk4Alpha := sdirk4Alpha_pos
  have hα_ne : sdirk4Alpha ≠ 0 := hα_pos.ne'
  have hcub := sdirk4Alpha_cubic
  have hdirk : sdirk4Tableau.IsDiagonallyImplicit := by
    rw [ButcherTableau.isDiagonallyImplicit_iff, forall_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [forall_fin_three]; simp)
  have hw_nonneg : ∀ i : Fin 3, 0 ≤ sdirk4Tableau.weights i := by
    rw [forall_fin_three]
    have hsq_gt : 1 < sdirk4Alpha ^ 2 := by nlinarith
    simp only [sdirk4Tableau_weights_zero, sdirk4Tableau_weights_one, sdirk4Tableau_weights_two]
    exact ⟨by positivity, div_nonneg (by linarith) (by positivity), by positivity⟩
  have hcons : sdirk4Tableau.IsNodeConsistent := by
    rw [ButcherTableau.isNodeConsistent_iff, forall_fin_three]
    exact ⟨by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three]; ring,
      by simp [Fin.sum_univ_three]; ring⟩
  have hinj : Function.Injective sdirk4Tableau.nodes := by
    change ∀ i j : Fin 3, sdirk4Tableau.nodes i = sdirk4Tableau.nodes j → i = j
    rw [forall_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three] <;>
      simp only [sdirk4Tableau_nodes_zero, sdirk4Tableau_nodes_one, sdirk4Tableau_nodes_two] <;>
      refine ⟨?_, ?_, ?_⟩ <;> intro _ <;> try trivial
    all_goals linarith
  have hpsd : sdirk4Tableau.burrageButcherMatrix.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨sdirk4Tableau.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩
    let m₀ : ℝ := (6 * sdirk4Alpha ^ 2 + 6 * sdirk4Alpha + 1) / (36 * sdirk4Alpha ^ 4)
    rw [show star x ⬝ᵥ (sdirk4Tableau.burrageButcherMatrix *ᵥ x) =
        m₀ * (x 0 - 2 * x 1 + x 2) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, m₀]; field_simp; grind]
    exact mul_nonneg (by dsimp only [m₀]; positivity) (sq_nonneg _)
  exact ⟨hdirk, sdirk4Tableau_hasPositiveDiag.diag_nonneg, hw_nonneg, hcons, hinj, hpsd⟩
/-- Verification of all classical third-order Butcher conditions `IsOrderThree` for
`sdirk4Tableau`. -/
theorem sdirk4Tableau_isOrderThree : sdirk4Tableau.IsOrderThree := by
  have hα_ne : sdirk4Alpha ≠ 0 := sdirk4Alpha_pos.ne'
  have hcub := sdirk4Alpha_cubic
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (simp [Fin.sum_univ_three]; field_simp; grind)
/-- Verification of all four classical fourth-order rooted-tree Butcher conditions for
`sdirk4Tableau`. -/
theorem sdirk4Tableau_order_four_conditions :
    (∑ i : Fin 3, sdirk4Tableau.weights i * sdirk4Tableau.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, sdirk4Tableau.weights i * sdirk4Tableau.nodes i *
        sdirk4Tableau.matrix i j * sdirk4Tableau.nodes j) = 1 / 8 ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        sdirk4Tableau.weights i * sdirk4Tableau.matrix i j * sdirk4Tableau.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, sdirk4Tableau.weights i *
        sdirk4Tableau.matrix i j * sdirk4Tableau.matrix j k * sdirk4Tableau.nodes k) = 1 / 24 := by
  have hα_ne : sdirk4Alpha ≠ 0 := sdirk4Alpha_pos.ne'
  have hcub := sdirk4Alpha_cubic
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp [Fin.sum_univ_three]; field_simp; grind)
section StageFormulation
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Equivalence between `ButcherTableau.IsStageSolution` for `sdirk4Tableau` and the coupled
three-stage SDIRK4 equations. -/
theorem sdirk4_isStageSolution_iff {f : E → E} {dt : ℝ} {z_n : E} {zStage : Fin 3 → E} :
    sdirk4Tableau.IsStageSolution f dt z_n zStage ↔
      zStage 0 = z_n + ((1 + sdirk4Alpha) / 2 * dt) • f (zStage 0) ∧
        zStage 1 = z_n + (-sdirk4Alpha / 2 * dt) • f (zStage 0) +
          ((1 + sdirk4Alpha) / 2 * dt) • f (zStage 1) ∧
        zStage 2 = z_n + ((1 + sdirk4Alpha) * dt) • f (zStage 0) +
          (-(1 + 2 * sdirk4Alpha) * dt) • f (zStage 1) +
          ((1 + sdirk4Alpha) / 2 * dt) • f (zStage 2) := by
  rw [ButcherTableau.isStageSolution_iff_forall, forall_fin_three]
  simp only [Fin.sum_univ_three, sdirk4Tableau_matrix_zero_zero, sdirk4Tableau_matrix_zero_one,
    sdirk4Tableau_matrix_zero_two, sdirk4Tableau_matrix_one_zero, sdirk4Tableau_matrix_one_one,
    sdirk4Tableau_matrix_one_two, sdirk4Tableau_matrix_two_zero, sdirk4Tableau_matrix_two_one,
    sdirk4Tableau_matrix_two_two, zero_smul, add_zero, smul_add, smul_smul, add_assoc]
  rw [mul_comm dt ((1 + sdirk4Alpha) / 2), mul_comm dt (-sdirk4Alpha / 2),
    mul_comm dt (1 + sdirk4Alpha), mul_comm dt (-(1 + 2 * sdirk4Alpha))]
  exact and_congr eq_comm (and_congr eq_comm eq_comm)
/-- Equivalence between `IsMPDIRKStageSolution` for `sdirk4Tableau` and the mixed-accuracy
three-stage SDIRK4 equations. -/
theorem sdirk4_isMPDIRKStageSolution_iff {f fApprox : E → E} {dt : ℝ} {y_n : E}
    {yStage : Fin 3 → E} :
    IsMPDIRKStageSolution sdirk4Tableau f fApprox dt y_n yStage ↔
      yStage 0 = y_n + ((1 + sdirk4Alpha) / 2 * dt) • fApprox (yStage 0) ∧
        yStage 1 = y_n + (-sdirk4Alpha / 2 * dt) • f (yStage 0) +
          ((1 + sdirk4Alpha) / 2 * dt) • fApprox (yStage 1) ∧
        yStage 2 = y_n + ((1 + sdirk4Alpha) * dt) • f (yStage 0) +
          (-(1 + 2 * sdirk4Alpha) * dt) • f (yStage 1) +
          ((1 + sdirk4Alpha) / 2 * dt) • fApprox (yStage 2) := by
  rw [isMPDIRKStageSolution_iff, forall_fin_three]
  have h0 : Finset.Iio (0 : Fin 3) = ∅ := by ext j; simp
  have h1 : Finset.Iio (1 : Fin 3) = {0} := by ext j; fin_cases j <;> simp
  have h2 : Finset.Iio (2 : Fin 3) = {0, 1} := by ext j; fin_cases j <;> simp
  simp only [h0, Finset.sum_empty, zero_add, h1, Finset.sum_singleton, h2,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), sdirk4Tableau_matrix_zero_zero,
    sdirk4Tableau_matrix_one_zero, sdirk4Tableau_matrix_one_one, sdirk4Tableau_matrix_two_zero,
    sdirk4Tableau_matrix_two_one, sdirk4Tableau_matrix_two_two, smul_add, smul_smul, add_assoc]
  rw [mul_comm dt ((1 + sdirk4Alpha) / 2), mul_comm dt (-sdirk4Alpha / 2),
    mul_comm dt (1 + sdirk4Alpha), mul_comm dt (-(1 + 2 * sdirk4Alpha))]
end StageFormulation
end SDIRK4

end Papers.arxiv_2603_24451
end
