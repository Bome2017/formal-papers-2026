module

/- Source paper attribution (adapted work):
P. N. Vabishchevich, "Computational homogenization of unsteady flows in a periodic porous medium",
arXiv:2604.25722 (v1, 2026-04-28), https://arxiv.org/abs/2604.25722v1.
Copyright © 2026 P. N. Vabishchevich. Licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2604_25722.Permeability

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient

/-!
# Test Problem Geometry, Reflection Symmetries, Steady Filtration, and Harmonic Filtering

Formalizes the mathematical constructions and analytical theorems of Section 5 of
P. N. Vabishchevich, *"Computational homogenization of unsteady flows in a periodic porous medium"*
(`arXiv:2604.25722v1`): the macroscale rectangle $\Omega = (0, 2) \times (0, 1)$, the
$45^\circ$-rotated elliptical solid inclusion of area $\pi / 12$ and semi-axis ratio
$1 \le \gamma \le 4$, cell reflection symmetries of the steady permeability tensor, exact
anisotropy characterization of the linear horizontal pressure profile for the steady macroscale
filtration problem, and harmonic threshold filtering error and positive-definiteness estimates.

## Main declarations

- **Macroscale rectangle**: `testDomain`, `coe_testDomain`, `mem_testDomain`, `volume_testDomain`,
  `isBounded_testDomain`, `isFiniteMeasure_restrict_testDomain`, `nonempty_testDomain`.
- **Elliptical pore cell & reflection symmetries**: `cellCenter`, `ellipseCoordU`, `ellipseCoordV`,
  `ellipticalSolid`, `isClosed_ellipticalSolid`, `ellipticalPoreCell`,
  `ellipticalSolid_subset_unitPeriodCell`, `isWellFormed_ellipticalPoreCell`,
  `volume_ellipticalSolid`, `volume_ellipticalFluid`, `ellipticalSolid_one_eq_closedBall`,
  `diagReflect`, `diagReflect_preimage_ellipticalSolid`, `diagReflect_preimage_ellipticalFluid`,
  `steadyPermeabilityFromCell_ellipticalPoreCell_diag_eq`,
  `steadyPermeabilityFromCell_ellipticalPoreCell_offDiag_eq`, `horizLinearReflect`, `horizReflect`,
  `horizReflect_preimage_ellipticalSolid_one`, `horizReflect_preimage_ellipticalFluid_one`,
  `steadyPermeabilityFromCell_ellipticalPoreCell_one_zero_one`,
  `steadyPermeabilityFromCell_ellipticalPoreCell_one_one_zero`,
  `steadyPermeabilityFromCell_ellipticalPoreCell_one_eq_smul_one`.
- **Steady macroscale filtration**: `SatisfiesSteadyTestFiltration`, `linearTestPressure`,
  `contDiff_linearTestPressure`, `gradient_linearTestPressure`,
  `exists_sobolevH1_linearTestPressure`, `satisfiesSteadyTestFiltration_linearTestPressure_iff`,
  `satisfiesSteadyTestFiltration_linearTestPressure_iff_of_isSymm`,
  `satisfiesSteadyTestFiltration_smul_one_linearTestPressure`,
  `satisfiesSteadyTestFiltration_ellipticalPoreCell_one_linearTestPressure`.
- **Harmonic threshold filtering & non-vacuity**: `filteredModeFinset`, `mem_filteredModeFinset`,
  `filteredModeFinset_subset_range`, `abs_scaledModalOuterMatrix_le_of_notMem_filteredModeFinset`,
  `cellFilteredPermeability`, `cellFilteredResidualPermeability`,
  `posSemidef_cellFilteredResidualPermeability_sub`,
  `posDef_cellFilteredResidualPermeability_of_posDef`,
  `abs_cellFilteredResidualPermeability_sub_apply_le`,
  `abs_cellFilteredResidualPermeability_sub_apply_le_mul`,
  `setIntegral_Ioi_abs_cellTruncPermeability_sub_cellFilteredPermeability_le`,
  `setIntegral_Ioi_abs_cellTruncPermeability_sub_cellFilteredPermeability_le_mul`,
  `isWellFormed_ellipticalPoreCell_three`, `volume_ellipticalSolid_three`,
  `volume_ellipticalFluid_three`,
  `exists_orthonormal_posDef_cellFilteredResidualPermeability_three`.

## Source correspondence

- `arXiv:2604.25722v1` (`filtrMem.tex`), §5: rectangle
  $\Omega = (0, 2) \times (0, 1)$ (`testDomain`), steady problem `\label{5.1}`–`\label{5.2}`
  (`SatisfiesSteadyTestFiltration`, `linearTestPressure`,
  `satisfiesSteadyTestFiltration_linearTestPressure_iff`), $45^\circ$-rotated elliptical cell of
  area $\pi / 12$ and ratio $\gamma$ (`ellipticalPoreCell`, `volume_ellipticalSolid`, symmetries),
  and threshold filtering $|\widetilde{D}^k_{ij}| \le \varepsilon$ (`filteredModeFinset`,
  `cellFilteredPermeability`, `cellFilteredResidualPermeability`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2604_25722

open InnerProductSpace Matrix MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace

/-! ### 1. Macroscale Rectangular Domain $\Omega = (0, 2) \times (0, 1)$ -/

section MacroRectangle
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-- Open two-dimensional macroscale computational rectangle $\Omega = (0, 2) \times (0, 1)$. -/
def testDomain : Opens Euc2 :=
  ⟨{x : Euc2 | x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (0 : ℝ) 1}, by
    convert isOpen_coordBox (d := 2) ![0, 0] ![2, 1] using 1
    ext x; simp [Fin.forall_fin_two]⟩
theorem coe_testDomain :
    (testDomain : Set Euc2) = {x : Euc2 | x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (0 : ℝ) 1} := rfl
@[simp, grind =] theorem mem_testDomain {x : Euc2} :
    x ∈ testDomain ↔ x 0 ∈ Ioo (0 : ℝ) 2 ∧ x 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

/-- Exact two-dimensional Lebesgue area $|\Omega| = 2$ of `testDomain`. -/
theorem volume_testDomain : volume (testDomain : Set Euc2) = 2 := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (univ.pi fun i : Fin 2 ↦ Ioo (![0, 0] i) (![2, 1] i)) = (testDomain : Set Euc2) := by
    ext x; simp [coe_testDomain, Fin.forall_fin_two]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi,
    Fin.prod_univ_two]
  simp [Real.volume_Ioo]

/-- Boundedness of the macroscale computational rectangle $\Omega = (0, 2) \times (0, 1)$. -/
theorem isBounded_testDomain : Bornology.IsBounded (testDomain : Set Euc2) := by
  refine (Metric.isBounded_closedBall (x := (0 : Euc2)) (r := 3)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  nlinarith [norm_nonneg x]

/-- Lebesgue measure restricted to `testDomain` is a finite measure. -/
theorem isFiniteMeasure_restrict_testDomain :
    IsFiniteMeasure (volume.restrict (testDomain : Set Euc2)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_testDomain]; exact ENNReal.ofNat_lt_top⟩

/-- Nonemptiness of the macroscale computational rectangle $\Omega = (0, 2) \times (0, 1)$. -/
theorem nonempty_testDomain : (testDomain : Set Euc2).Nonempty :=
  ⟨WithLp.toLp 2 ![1, 1 / 2], by simp; norm_num⟩
end MacroRectangle

/-! ### 2. $45^\circ$-Rotated Elliptical Pore Cell and Reflection Symmetries -/

section EllipticalCell
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation "Vec2" => EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)

/-- Center $(1/2, 1/2)$ of the unit periodicity cell $Y = (0, 1)^2$. -/
def cellCenter : Euc2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
theorem cellCenter_def : cellCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl
@[simp, grind =] theorem cellCenter_apply_zero : cellCenter 0 = 1 / 2 := rfl
@[simp, grind =] theorem cellCenter_apply_one : cellCenter 1 = 1 / 2 := rfl

/-- Major-axis coordinate $u(y) = ((y_0 - 1/2) + (y_1 - 1/2)) / \sqrt{2}$ rotated by $45^\circ$. -/
def ellipseCoordU (y : Euc2) : ℝ := ((y 0 - 1 / 2) + (y 1 - 1 / 2)) / Real.sqrt 2
theorem ellipseCoordU_def (y : Euc2) :
    ellipseCoordU y = ((y 0 - 1 / 2) + (y 1 - 1 / 2)) / Real.sqrt 2 := rfl

/-- Minor-axis coordinate $v(y) = (-(y_0 - 1/2) + (y_1 - 1/2)) / \sqrt{2}$ rotated by $45^\circ$. -/
def ellipseCoordV (y : Euc2) : ℝ := (-(y 0 - 1 / 2) + (y 1 - 1 / 2)) / Real.sqrt 2
theorem ellipseCoordV_def (y : Euc2) :
    ellipseCoordV y = (-(y 0 - 1 / 2) + (y 1 - 1 / 2)) / Real.sqrt 2 := rfl

/-- Closed $45^\circ$-rotated elliptical solid inclusion $Y_s(\gamma)$ of area $\pi / 12$ and
semi-axis ratio $\gamma$, centered at $(1/2, 1/2)$. -/
def ellipticalSolid (γ : ℝ) : Set Euc2 :=
  {y : Euc2 | 12 * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) ≤ 1}
theorem ellipticalSolid_def (γ : ℝ) : ellipticalSolid γ =
    {y : Euc2 | 12 * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) ≤ 1} := rfl
@[simp, grind =] theorem mem_ellipticalSolid {γ : ℝ} {y : Euc2} :
    y ∈ ellipticalSolid γ ↔ 12 * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) ≤ 1 := Iff.rfl

/-- Equivalence between `mem_ellipticalSolid` and the canonical semi-axis form
$u(y)^2 / a^2 + v(y)^2 / b^2 \le 1$ with $a^2 = \gamma / 12$ and $b^2 = 1 / (12 \gamma)$. -/
theorem mem_ellipticalSolid_iff_semiAxes {γ : ℝ} (hγ : 0 < γ) {y : Euc2} : y ∈ ellipticalSolid γ ↔
    ellipseCoordU y ^ 2 / (γ / 12) + ellipseCoordV y ^ 2 / (1 / (12 * γ)) ≤ 1 := by
  rw [mem_ellipticalSolid]
  have heq : 12 * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) =
      ellipseCoordU y ^ 2 / (γ / 12) + ellipseCoordV y ^ 2 / (1 / (12 * γ)) := by
    field_simp [hγ.ne']
  rw [heq]

/-- The elliptical solid inclusion `ellipticalSolid γ` is closed for every $\gamma$. -/
theorem isClosed_ellipticalSolid (γ : ℝ) : IsClosed (ellipticalSolid γ) := by
  have h0 : Continuous fun y : Euc2 ↦ y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun y : Euc2 ↦ y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hU : Continuous ellipseCoordU := by unfold ellipseCoordU; fun_prop
  have hV : Continuous ellipseCoordV := by unfold ellipseCoordV; fun_prop
  exact isClosed_Iic.preimage (by fun_prop : Continuous fun y : Euc2 ↦
    12 * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2))

/-- Periodic porous cell with $45^\circ$-rotated elliptical solid inclusion of area $\pi / 12$ and
semi-axis ratio $\gamma$. -/
def ellipticalPoreCell (γ : ℝ) : PeriodicPorousCell 2 :=
  let Yf : Opens Euc2 := ⟨(unitPeriodCell 2 : Set Euc2) \ ellipticalSolid γ,
    (unitPeriodCell 2).isOpen.sdiff (isClosed_ellipticalSolid γ)⟩
  ⟨Yf, ellipticalSolid γ, frontier (Yf : Set Euc2) ∩ closure (ellipticalSolid γ)⟩
theorem coe_ellipticalPoreCell_fluidPart (γ : ℝ) :
    ((ellipticalPoreCell γ).fluidPart : Set Euc2) =
      (unitPeriodCell 2 : Set Euc2) \ ellipticalSolid γ := rfl
theorem ellipticalPoreCell_solidPart (γ : ℝ) :
    (ellipticalPoreCell γ).solidPart = ellipticalSolid γ := rfl

private lemma sq_sub_half_le_of_mem_ellipticalSolid {γ : ℝ} (hγ : 0 < γ) {y : Euc2}
    (hy : y ∈ ellipticalSolid γ) :
    (y 0 - 1 / 2) ^ 2 ≤ (γ + 1 / γ) / 24 ∧ (y 1 - 1 / 2) ^ 2 ≤ (γ + 1 / γ) / 24 := by
  have hq : ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2 ≤ 1 / 12 := by
    have h := (mem_ellipticalSolid (γ := γ) (y := y)).mp hy; linarith
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have h0 : 2 * (y 0 - 1 / 2) ^ 2 = (ellipseCoordU y - ellipseCoordV y) ^ 2 := by
    rw [ellipseCoordU_def, ellipseCoordV_def]; field_simp [hsqrt]; rw [hsq2]; ring
  have h1 : 2 * (y 1 - 1 / 2) ^ 2 = (ellipseCoordU y + ellipseCoordV y) ^ 2 := by
    rw [ellipseCoordU_def, ellipseCoordV_def]; field_simp [hsqrt]; rw [hsq2]; ring
  have hcs0 : (ellipseCoordU y - ellipseCoordV y) ^ 2 ≤
      (γ + 1 / γ) * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) := by
    have hd : (γ + 1 / γ) * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) -
        (ellipseCoordU y - ellipseCoordV y) ^ 2 =
        (ellipseCoordU y / γ + γ * ellipseCoordV y) ^ 2 := by field_simp [hγ.ne']; ring
    linarith [sq_nonneg (ellipseCoordU y / γ + γ * ellipseCoordV y)]
  have hcs1 : (ellipseCoordU y + ellipseCoordV y) ^ 2 ≤
      (γ + 1 / γ) * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) := by
    have hd : (γ + 1 / γ) * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) -
        (ellipseCoordU y + ellipseCoordV y) ^ 2 =
        (ellipseCoordU y / γ - γ * ellipseCoordV y) ^ 2 := by field_simp [hγ.ne']; ring
    linarith [sq_nonneg (ellipseCoordU y / γ - γ * ellipseCoordV y)]
  have hpos : 0 ≤ γ + 1 / γ := by positivity
  constructor <;> nlinarith

/-- For $1 \le \gamma \le 4$, the elliptical solid inclusion lies strictly inside $Y = (0, 1)^2$. -/
theorem ellipticalSolid_subset_unitPeriodCell {γ : ℝ} (hγ₁ : 1 ≤ γ) (hγ₄ : γ ≤ 4) :
    ellipticalSolid γ ⊆ (unitPeriodCell 2 : Set Euc2) := by
  intro y hy
  have hγ : 0 < γ := by linarith
  have hinv : 1 / γ ≤ 1 := by rw [div_le_one hγ]; exact hγ₁
  obtain ⟨h0, h1⟩ := sq_sub_half_le_of_mem_ellipticalSolid hγ hy
  have hlt0 : (y 0 - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
  have hlt1 : (y 1 - 1 / 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
  rw [coe_unitPeriodCell, mem_ofPred_eq, Fin.forall_fin_two]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- For $1 \le \gamma \le 4$, `ellipticalPoreCell γ` is a well-formed periodic porous cell. -/
theorem isWellFormed_ellipticalPoreCell {γ : ℝ} (hγ₁ : 1 ≤ γ) (hγ₄ : γ ≤ 4) :
    (ellipticalPoreCell γ).IsWellFormed where
  fluidPart_subset := sdiff_subset
  solidPart_subset := ellipticalSolid_subset_unitPeriodCell hγ₁ hγ₄
  unitPeriodCell_subset y hy := by
    by_cases h : y ∈ ellipticalSolid γ
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl ⟨hy, h⟩)
  fluidPart_nonempty := by
    refine ⟨WithLp.toLp 2 ![1 / 8, 7 / 8], ?_, ?_⟩
    · rw [coe_unitPeriodCell, mem_ofPred_eq, Fin.forall_fin_two]; norm_num
    · rw [mem_ellipticalSolid, ellipseCoordU_def, ellipseCoordV_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hval : 12 * (((((1 / 8 : ℝ) - 1 / 2) + ((7 / 8 : ℝ) - 1 / 2)) / Real.sqrt 2) ^ 2 / γ +
          γ * ((-((1 / 8 : ℝ) - 1 / 2) + ((7 / 8 : ℝ) - 1 / 2)) / Real.sqrt 2) ^ 2) =
          (27 / 8 : ℝ) * γ := by rw [div_pow, div_pow, hsq2]; ring
      linarith
  disjoint_fluidPart_solidPart := disjoint_sdiff_self_left
  interface_eq := rfl

private def ellipseMatrix (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.sqrt (12 / γ) / Real.sqrt 2
    | 0, 1 => Real.sqrt (12 / γ) / Real.sqrt 2
    | 1, 0 => -(Real.sqrt (12 * γ) / Real.sqrt 2)
    | 1, 1 => Real.sqrt (12 * γ) / Real.sqrt 2

private lemma det_ellipseMatrix {γ : ℝ} (hγ : 0 < γ) : (ellipseMatrix γ).det = 12 := by
  rw [Matrix.det_fin_two]
  simp only [ellipseMatrix, Matrix.of_apply]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul : Real.sqrt (12 / γ) * Real.sqrt (12 * γ) = 12 := by
    rw [← Real.sqrt_mul (by positivity),
      show 12 / γ * (12 * γ) = 12 ^ 2 by field_simp [hγ.ne'], Real.sqrt_sq (by norm_num)]
  calc
    Real.sqrt (12 / γ) / Real.sqrt 2 * (Real.sqrt (12 * γ) / Real.sqrt 2) -
        Real.sqrt (12 / γ) / Real.sqrt 2 * -(Real.sqrt (12 * γ) / Real.sqrt 2)
      = 2 * (Real.sqrt (12 / γ) * Real.sqrt (12 * γ)) / (Real.sqrt 2 * Real.sqrt 2) := by ring
    _ = 12 := by rw [hmul, hsq2]; ring

private def ellipseScaleMap (γ : ℝ) : Euc2 →ₗ[ℝ] Euc2 :=
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] Euc2 := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  (e : (Fin 2 → ℝ) →ₗ[ℝ] Euc2) ∘ₗ Matrix.toLin' (ellipseMatrix γ) ∘ₗ
    (e.symm : Euc2 →ₗ[ℝ] (Fin 2 → ℝ))

private lemma ellipticalSolid_eq_preimage_closedBall {γ : ℝ} (hγ : 0 < γ) : ellipticalSolid γ =
    (fun y : Euc2 ↦ y - cellCenter) ⁻¹' (ellipseScaleMap γ ⁻¹' Metric.closedBall (0 : Euc2) 1) := by
  ext y
  rw [mem_ellipticalSolid, mem_preimage, mem_preimage, Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖ellipseScaleMap γ (y - cellCenter)‖ ^ 2 =
      12 * (ellipseCoordU y ^ 2 / γ + γ * ellipseCoordV y ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have happly : ∀ i : Fin 2, (ellipseScaleMap γ (y - cellCenter)) i =
        (ellipseMatrix γ *ᵥ (y - cellCenter).ofLp) i := fun _ ↦ rfl
    have h0 : (ellipseScaleMap γ (y - cellCenter)) 0 = Real.sqrt (12 / γ) * ellipseCoordU y := by
      rw [happly 0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [ellipseMatrix, Matrix.of_apply, PiLp.sub_apply, cellCenter_apply_zero,
        cellCenter_apply_one, ellipseCoordU_def]
      ring
    have h1 : (ellipseScaleMap γ (y - cellCenter)) 1 = Real.sqrt (12 * γ) * ellipseCoordV y := by
      rw [happly 1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [ellipseMatrix, Matrix.of_apply, PiLp.sub_apply, cellCenter_apply_zero,
        cellCenter_apply_one, ellipseCoordV_def]
      ring
    rw [h0, h1, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  constructor <;> intro hle <;> nlinarith [norm_nonneg (ellipseScaleMap γ (y - cellCenter))]

/-- Exact Lebesgue area $|Y_s(\gamma)| = \pi / 12$ of the $45^\circ$-rotated elliptical solid
inclusion for every $\gamma > 0$. -/
theorem volume_ellipticalSolid {γ : ℝ} (hγ : 0 < γ) :
    volume (ellipticalSolid γ) = ENNReal.ofReal (Real.pi / 12) := by
  rw [ellipticalSolid_eq_preimage_closedBall hγ]
  have htrans : volume ((fun y : Euc2 ↦ y - cellCenter) ⁻¹'
      (ellipseScaleMap γ ⁻¹' Metric.closedBall (0 : Euc2) 1)) =
      volume (ellipseScaleMap γ ⁻¹' Metric.closedBall (0 : Euc2) 1) := by
    simp [sub_eq_add_neg]
  have hdet : LinearMap.det (ellipseScaleMap γ) = 12 := by
    rw [ellipseScaleMap, LinearMap.det_conj, LinearMap.det_toLin', det_ellipseMatrix hγ]
  rw [htrans, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; norm_num),
    hdet, EuclideanSpace.volume_closedBall_fin_two, abs_of_pos (by norm_num)]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_mul (by norm_num), div_eq_inv_mul]

/-- Exact fluid porosity $|Y_f(\gamma)| = 1 - \pi / 12$ for every $1 \le \gamma \le 4$. -/
theorem volume_ellipticalFluid {γ : ℝ} (hγ₁ : 1 ≤ γ) (hγ₄ : γ ≤ 4) :
    volume ((ellipticalPoreCell γ).fluidPart : Set Euc2) = ENNReal.ofReal (1 - Real.pi / 12) := by
  rw [coe_ellipticalPoreCell_fluidPart,
    measure_sdiff (ellipticalSolid_subset_unitPeriodCell hγ₁ hγ₄)
      (isClosed_ellipticalSolid γ).nullMeasurableSet
      (by rw [volume_ellipticalSolid (by linarith)]; exact ENNReal.ofReal_ne_top),
    volume_unitPeriodCell, volume_ellipticalSolid (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)]

/-- At unit aspect ratio $\gamma = 1$, the elliptical solid inclusion reduces to the Euclidean
closed disk of radius $1 / \sqrt{12}$ centered at $(1/2, 1/2)$. -/
theorem ellipticalSolid_one_eq_closedBall :
    ellipticalSolid 1 = Metric.closedBall cellCenter (1 / Real.sqrt 12) := by
  ext y
  rw [mem_ellipticalSolid, Metric.mem_closedBall, dist_eq_norm]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : ellipseCoordU y ^ 2 / 1 + 1 * ellipseCoordV y ^ 2 = ‖y - cellCenter‖ ^ 2 := by
    rw [ellipseCoordU_def, ellipseCoordV_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, cellCenter_apply_zero,
      cellCenter_apply_one]
    rw [div_pow, div_pow, hsq2]; ring
  have hrad_pos : 0 < 1 / Real.sqrt 12 := by positivity
  have hrad_sq : (1 / Real.sqrt 12) ^ 2 = 1 / 12 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hsum]; constructor <;> intro hle <;> nlinarith [norm_nonneg (y - cellCenter)]

/-- Diagonal reflection isometry $(y_0, y_1) \mapsto (y_1, y_0)$ across the $+45^\circ$ diagonal. -/
def diagReflect : Euc2 ≃ₗᵢ[ℝ] Euc2 where
  toFun y := WithLp.toLp 2 ![y 1, y 0]
  invFun y := WithLp.toLp 2 ![y 1, y 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c y := by ext i; fin_cases i <;> simp
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' y := by
    change ‖WithLp.toLp 2 ![y 1, y 0]‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ![y 1, y 0]‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [add_comm]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![y 1, y 0]), norm_nonneg y]
@[simp, grind =] theorem diagReflect_apply_zero (y : Euc2) : diagReflect y 0 = y 1 := rfl
@[simp, grind =] theorem diagReflect_apply_one (y : Euc2) : diagReflect y 1 = y 0 := rfl
@[simp, grind =] theorem diagReflect_diagReflect (y : Euc2) : diagReflect (diagReflect y) = y :=
  diagReflect.left_inv y

/-- Diagonal reflection swaps the two standard unit basis vectors of $\mathbb{R}^2$. -/
theorem diagReflect_single (i : Fin 2) :
    diagReflect (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single (Equiv.swap 0 1 i) (1 : ℝ) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp

/-- Diagonal reflection preserves the unit periodicity cell $Y = (0, 1)^2$. -/
theorem diagReflect_preimage_unitPeriodCell :
    diagReflect ⁻¹' (unitPeriodCell 2 : Set Euc2) = (unitPeriodCell 2 : Set Euc2) := by
  ext y; simp [coe_unitPeriodCell, Fin.forall_fin_two, and_comm]

/-- Diagonal reflection leaves the elliptical solid inclusion invariant for all $\gamma$. -/
theorem diagReflect_preimage_ellipticalSolid (γ : ℝ) :
    diagReflect ⁻¹' ellipticalSolid γ = ellipticalSolid γ := by
  ext y
  have hu : ellipseCoordU (diagReflect y) = ellipseCoordU y := by
    rw [ellipseCoordU_def, ellipseCoordU_def, diagReflect_apply_zero, diagReflect_apply_one]; ring
  have hv : ellipseCoordV (diagReflect y) = -ellipseCoordV y := by
    rw [ellipseCoordV_def, ellipseCoordV_def, diagReflect_apply_zero, diagReflect_apply_one]; ring
  simp [mem_ellipticalSolid, hu, hv]

/-- Diagonal reflection leaves the fluid pore region of `ellipticalPoreCell γ` invariant. -/
theorem diagReflect_preimage_ellipticalFluid (γ : ℝ) :
    diagReflect ⁻¹' ((ellipticalPoreCell γ).fluidPart : Set Euc2) =
      ((ellipticalPoreCell γ).fluidPart : Set Euc2) := by
  rw [coe_ellipticalPoreCell_fluidPart, preimage_sdiff, diagReflect_preimage_unitPeriodCell,
    diagReflect_preimage_ellipticalSolid]

/-- Diagonal covariance of steady cell velocities yields index-swap invariance of the steady
permeability tensor on `ellipticalPoreCell γ`. -/
theorem steadyPermeabilityFromCell_ellipticalPoreCell_swap (γ : ℝ) {w0 : Fin 2 → Vec2}
    (hw : ∀ j y, w0 (Equiv.swap 0 1 j) (diagReflect y) = diagReflect (w0 j y)) (i j : Fin 2) :
    steadyPermeabilityFromCell (ellipticalPoreCell γ) w0 (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) =
      steadyPermeabilityFromCell (ellipticalPoreCell γ) w0 i j := by
  rw [steadyPermeabilityFromCell_apply, steadyPermeabilityFromCell_apply]
  have hmp : MeasurePreserving diagReflect volume volume := diagReflect.measurePreserving
  have hemb : MeasurableEmbedding diagReflect := diagReflect.toHomeomorph.measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb _ ((ellipticalPoreCell γ).fluidPart : Set Euc2),
    diagReflect_preimage_ellipticalFluid]
  refine setIntegral_congr_fun (ellipticalPoreCell γ).fluidPart.isOpen.measurableSet fun y _ ↦ ?_
  rw [hw j y, ← diagReflect_single i, diagReflect.inner_map_map]

/-- Diagonal reflection covariance implies $\bar{K}_{00} = \bar{K}_{11}$ on
`ellipticalPoreCell γ`. -/
theorem steadyPermeabilityFromCell_ellipticalPoreCell_diag_eq (γ : ℝ) {w0 : Fin 2 → Vec2}
    (hw : ∀ j y, w0 (Equiv.swap 0 1 j) (diagReflect y) = diagReflect (w0 j y)) :
    steadyPermeabilityFromCell (ellipticalPoreCell γ) w0 0 0 =
      steadyPermeabilityFromCell (ellipticalPoreCell γ) w0 1 1 := by
  simpa using (steadyPermeabilityFromCell_ellipticalPoreCell_swap γ hw 0 0).symm

/-- Diagonal reflection covariance implies $\bar{K}_{01} = \bar{K}_{10}$ on
`ellipticalPoreCell γ`. -/
theorem steadyPermeabilityFromCell_ellipticalPoreCell_offDiag_eq (γ : ℝ) {w0 : Fin 2 → Vec2}
    (hw : ∀ j y, w0 (Equiv.swap 0 1 j) (diagReflect y) = diagReflect (w0 j y)) :
    steadyPermeabilityFromCell (ellipticalPoreCell γ) w0 0 1 =
      steadyPermeabilityFromCell (ellipticalPoreCell γ) w0 1 0 := by
  simpa using (steadyPermeabilityFromCell_ellipticalPoreCell_swap γ hw 0 1).symm

/-- Linear horizontal sign reflection $(x_0, x_1) \mapsto (-x_0, x_1)$ on $\mathbb{R}^2$. -/
def horizLinearReflect : Euc2 ≃ₗᵢ[ℝ] Euc2 where
  toFun y := WithLp.toLp 2 ![-y 0, y 1]
  invFun y := WithLp.toLp 2 ![-y 0, y 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c y := by ext i; fin_cases i <;> simp
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' y := by
    change ‖WithLp.toLp 2 ![-y 0, y 1]‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ![-y 0, y 1]‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-y 0, y 1]), norm_nonneg y]
@[simp, grind =] theorem horizLinearReflect_apply_zero (y : Euc2) :
    horizLinearReflect y 0 = -y 0 := rfl
@[simp, grind =] theorem horizLinearReflect_apply_one (y : Euc2) :
    horizLinearReflect y 1 = y 1 := rfl
theorem horizLinearReflect_single_zero :
    horizLinearReflect (EuclideanSpace.single 0 (1 : ℝ)) = -EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp
theorem horizLinearReflect_single_one :
    horizLinearReflect (EuclideanSpace.single 1 (1 : ℝ)) = EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Affine reflection $(y_0, y_1) \mapsto (1 - y_0, y_1)$ across the midline $y_0 = 1/2$. -/
def horizReflect (y : Euc2) : Euc2 := WithLp.toLp 2 ![1 - y 0, y 1]
theorem horizReflect_def (y : Euc2) : horizReflect y = WithLp.toLp 2 ![1 - y 0, y 1] := rfl
@[simp, grind =] theorem horizReflect_apply_zero (y : Euc2) : horizReflect y 0 = 1 - y 0 := rfl
@[simp, grind =] theorem horizReflect_apply_one (y : Euc2) : horizReflect y 1 = y 1 := rfl
@[simp, grind =] theorem horizReflect_horizReflect (y : Euc2) :
    horizReflect (horizReflect y) = y := by ext i; fin_cases i <;> simp

private lemma horizReflect_eq_add_linear :
    horizReflect = (fun z : Euc2 ↦ WithLp.toLp 2 ![1, 0] + z) ∘ horizLinearReflect := by
  ext y i; fin_cases i <;> simp [sub_eq_add_neg]

private lemma measurePreserving_horizReflect : MeasurePreserving horizReflect volume volume := by
  rw [horizReflect_eq_add_linear]
  exact (measurePreserving_add_left volume (WithLp.toLp 2 ![1, 0])).comp
    horizLinearReflect.measurePreserving

private lemma measurableEmbedding_horizReflect : MeasurableEmbedding horizReflect := by
  have hcont : Continuous horizReflect := by
    rw [horizReflect_eq_add_linear]
    exact (continuous_const.add continuous_id).comp horizLinearReflect.continuous
  exact (Homeomorph.mk
    ⟨horizReflect, horizReflect, horizReflect_horizReflect, horizReflect_horizReflect⟩
    hcont hcont).measurableEmbedding

/-- Horizontal reflection across $y_0 = 1/2$ preserves the unit periodicity cell $Y = (0, 1)^2$. -/
theorem horizReflect_preimage_unitPeriodCell :
    horizReflect ⁻¹' (unitPeriodCell 2 : Set Euc2) = (unitPeriodCell 2 : Set Euc2) := by
  ext y
  simp only [mem_preimage, coe_unitPeriodCell, mem_ofPred_eq, Fin.forall_fin_two,
    horizReflect_apply_zero, horizReflect_apply_one, mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> refine ⟨⟨by linarith, by linarith⟩, h3, h4⟩

/-- Horizontal reflection across $y_0 = 1/2$ leaves `ellipticalSolid 1` invariant. -/
theorem horizReflect_preimage_ellipticalSolid_one :
    horizReflect ⁻¹' ellipticalSolid 1 = ellipticalSolid 1 := by
  ext y
  rw [mem_preimage, ellipticalSolid_one_eq_closedBall, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_eq_norm, dist_eq_norm]
  have hnorm : ‖horizReflect y - cellCenter‖ = ‖y - cellCenter‖ := by
    have hsq : ‖horizReflect y - cellCenter‖ ^ 2 = ‖y - cellCenter‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, horizReflect_apply_zero,
        horizReflect_apply_one, cellCenter_apply_zero, cellCenter_apply_one]; ring
    nlinarith [norm_nonneg (horizReflect y - cellCenter), norm_nonneg (y - cellCenter)]
  rw [hnorm]

/-- Horizontal reflection across $y_0 = 1/2$ leaves `(ellipticalPoreCell 1).fluidPart` invariant. -/
theorem horizReflect_preimage_ellipticalFluid_one :
    horizReflect ⁻¹' ((ellipticalPoreCell 1).fluidPart : Set Euc2) =
      ((ellipticalPoreCell 1).fluidPart : Set Euc2) := by
  rw [coe_ellipticalPoreCell_fluidPart, preimage_sdiff, horizReflect_preimage_unitPeriodCell,
    horizReflect_preimage_ellipticalSolid_one]

/-- At $\gamma = 1$, horizontal reflection covariance of $w^0_1$ forces $\bar{K}_{01} = 0$. -/
theorem steadyPermeabilityFromCell_ellipticalPoreCell_one_zero_one {w0 : Fin 2 → Vec2}
    (hw1 : ∀ y, w0 1 (horizReflect y) = horizLinearReflect (w0 1 y)) :
    steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 0 1 = 0 := by
  have hneg : steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 0 1 =
      -steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 0 1 := by
    calc
      steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 0 1
        = ∫ y in horizReflect ⁻¹' ((ellipticalPoreCell 1).fluidPart : Set Euc2),
            ⟪w0 1 (horizReflect y), EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
          rw [steadyPermeabilityFromCell_apply,
            ← measurePreserving_horizReflect.setIntegral_preimage_emb
              measurableEmbedding_horizReflect]
      _ = ∫ y in ((ellipticalPoreCell 1).fluidPart : Set Euc2),
            -⟪w0 1 y, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
          rw [horizReflect_preimage_ellipticalFluid_one]
          refine setIntegral_congr_fun
            (ellipticalPoreCell 1).fluidPart.isOpen.measurableSet fun y _ ↦ ?_
          have he0 : EuclideanSpace.single 0 (1 : ℝ) =
              -horizLinearReflect (EuclideanSpace.single 0 (1 : ℝ)) := by
            rw [horizLinearReflect_single_zero, neg_neg]
          rw [hw1 y]; nth_rw 1 [he0]
          rw [inner_neg_right, horizLinearReflect.inner_map_map]
      _ = -steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 0 1 := by
          rw [integral_neg, steadyPermeabilityFromCell_apply]
  linarith

/-- At $\gamma = 1$, horizontal reflection anti-covariance of $w^0_0$ forces $\bar{K}_{10} = 0$. -/
theorem steadyPermeabilityFromCell_ellipticalPoreCell_one_one_zero {w0 : Fin 2 → Vec2}
    (hw0 : ∀ y, w0 0 (horizReflect y) = -horizLinearReflect (w0 0 y)) :
    steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 1 0 = 0 := by
  have hneg : steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 1 0 =
      -steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 1 0 := by
    calc
      steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 1 0
        = ∫ y in horizReflect ⁻¹' ((ellipticalPoreCell 1).fluidPart : Set Euc2),
            ⟪w0 0 (horizReflect y), EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ := by
          rw [steadyPermeabilityFromCell_apply,
            ← measurePreserving_horizReflect.setIntegral_preimage_emb
              measurableEmbedding_horizReflect]
      _ = ∫ y in ((ellipticalPoreCell 1).fluidPart : Set Euc2),
            -⟪w0 0 y, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ := by
          rw [horizReflect_preimage_ellipticalFluid_one]
          refine setIntegral_congr_fun
            (ellipticalPoreCell 1).fluidPart.isOpen.measurableSet fun y _ ↦ ?_
          rw [hw0 y, inner_neg_left]
          nth_rw 1 [← horizLinearReflect_single_one]
          rw [horizLinearReflect.inner_map_map]
      _ = -steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 1 0 := by
          rw [integral_neg, steadyPermeabilityFromCell_apply]
  linarith

/-- At $\gamma = 1$, combined diagonal and horizontal reflection covariance forces a scalar
isotropic permeability tensor $\bar{K} = \bar{K}_{00} I_2$. -/
theorem steadyPermeabilityFromCell_ellipticalPoreCell_one_eq_smul_one {w0 : Fin 2 → Vec2}
    (hdiag : ∀ j y, w0 (Equiv.swap 0 1 j) (diagReflect y) = diagReflect (w0 j y))
    (hw0 : ∀ y, w0 0 (horizReflect y) = -horizLinearReflect (w0 0 y))
    (hw1 : ∀ y, w0 1 (horizReflect y) = horizLinearReflect (w0 1 y)) :
    steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 =
      steadyPermeabilityFromCell (ellipticalPoreCell 1) w0 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h00 := steadyPermeabilityFromCell_ellipticalPoreCell_diag_eq 1 hdiag
  have h01 := steadyPermeabilityFromCell_ellipticalPoreCell_one_zero_one hw1
  have h10 := steadyPermeabilityFromCell_ellipticalPoreCell_one_one_zero hw0
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_one, mul_zero]
  · exact h01
  · exact h10
  · exact h00.symm
end EllipticalCell

/-! ### 3. Steady Macroscale Filtration Problem and Linear Profile Characterization -/

section SteadyTestFiltration
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℝ

/-- Classical solution predicate for the steady macroscale filtration problem on
$\Omega = (0, 2) \times (0, 1)$ with unit horizontal pressure drop and zero normal flux on
$x_2 \in \{0, 1\}$. -/
def SatisfiesSteadyTestFiltration (Kbar : Mat2) (p0 : Euc2 → ℝ) : Prop :=
  (∀ x ∈ testDomain, ContDiffAt ℝ 2 p0 x ∧
    pointwiseDiv (fun y ↦ WithLp.toLp 2 (Kbar *ᵥ (∇ p0 y).ofLp)) x = 0) ∧
  (∀ x₂ ∈ Icc (0 : ℝ) 1, p0 (WithLp.toLp 2 ![0, x₂]) = 0 ∧ p0 (WithLp.toLp 2 ![2, x₂]) = 1) ∧
  (∀ x₁ ∈ Ioo (0 : ℝ) 2, ∀ x₂ ∈ ({0, 1} : Set ℝ),
    DifferentiableAt ℝ p0 (WithLp.toLp 2 ![x₁, x₂]) ∧
    ⟪WithLp.toLp 2 (Kbar *ᵥ (∇ p0 (WithLp.toLp 2 ![x₁, x₂])).ofLp),
      EuclideanSpace.single 1 1⟫_ℝ = 0)

@[grind =] theorem satisfiesSteadyTestFiltration_iff {Kbar : Mat2} {p0 : Euc2 → ℝ} :
    SatisfiesSteadyTestFiltration Kbar p0 ↔
      (∀ x ∈ testDomain, ContDiffAt ℝ 2 p0 x ∧
        pointwiseDiv (fun y ↦ WithLp.toLp 2 (Kbar *ᵥ (∇ p0 y).ofLp)) x = 0) ∧
      (∀ x₂ ∈ Icc (0 : ℝ) 1, p0 (WithLp.toLp 2 ![0, x₂]) = 0 ∧ p0 (WithLp.toLp 2 ![2, x₂]) = 1) ∧
      (∀ x₁ ∈ Ioo (0 : ℝ) 2, ∀ x₂ ∈ ({0, 1} : Set ℝ),
        DifferentiableAt ℝ p0 (WithLp.toLp 2 ![x₁, x₂]) ∧
        ⟪WithLp.toLp 2 (Kbar *ᵥ (∇ p0 (WithLp.toLp 2 ![x₁, x₂])).ofLp),
          EuclideanSpace.single 1 1⟫_ℝ = 0) := Iff.rfl

/-- Horizontal linear pressure profile $p_0(x_1, x_2) = x_1 / 2$ across $\Omega$. -/
def linearTestPressure (x : Euc2) : ℝ := x 0 / 2
theorem linearTestPressure_def (x : Euc2) : linearTestPressure x = x 0 / 2 := rfl
@[simp, grind =] theorem linearTestPressure_apply (x : Euc2) : linearTestPressure x = x 0 / 2 := rfl

private def linearTestPressureCLM : StrongDual ℝ Euc2 :=
  InnerProductSpace.toDual ℝ Euc2 ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma linearTestPressure_eq_clm :
    linearTestPressure = (linearTestPressureCLM : Euc2 → ℝ) := by
  ext x
  rw [linearTestPressure_apply, linearTestPressureCLM, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp; ring

/-- The horizontal linear pressure profile `linearTestPressure` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_linearTestPressure : ContDiff ℝ (⊤ : ℕ∞) linearTestPressure := by
  rw [linearTestPressure_eq_clm]; exact linearTestPressureCLM.contDiff

/-- Exact constant gradient $\nabla p_0(x) = \frac{1}{2} e_0$ of `linearTestPressure`. -/
theorem gradient_linearTestPressure (x : Euc2) :
    ∇ linearTestPressure x = (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [linearTestPressure_eq_clm, gradient, linearTestPressureCLM.fderiv, linearTestPressureCLM,
    LinearIsometryEquiv.symm_apply_apply]

/-- Realization of `linearTestPressure` in $H^1(\Omega)$ with constant weak gradient
$\frac{1}{2} e_0$. -/
theorem exists_sobolevH1_linearTestPressure :
    ∃ u : SobolevH1 testDomain,
      TauCeti.W1p.value u =ᵐ[volume.restrict (testDomain : Set Euc2)] linearTestPressure ∧
      TauCeti.W1p.gradient u =ᵐ[volume.restrict (testDomain : Set Euc2)]
        fun _ ↦ (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  obtain ⟨u, hval, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2)
      isBounded_testDomain linearTestPressureCLM
  exact ⟨u, by simpa only [linearTestPressure_eq_clm] using hval,
    by simpa only [linearTestPressureCLM, LinearIsometryEquiv.symm_apply_apply] using hgrad⟩

/-- Exact anisotropy characterization: the horizontal linear pressure profile solves the steady
macroscale filtration problem if and only if $\bar{K}_{10} = 0$. -/
theorem satisfiesSteadyTestFiltration_linearTestPressure_iff (Kbar : Mat2) :
    SatisfiesSteadyTestFiltration Kbar linearTestPressure ↔ Kbar 1 0 = 0 := by
  have hflux : ∀ x : Euc2,
      ⟪WithLp.toLp 2 (Kbar *ᵥ (∇ linearTestPressure x).ofLp),
        EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ = Kbar 1 0 / 2 := fun x ↦ by
    rw [gradient_linearTestPressure, EuclideanSpace.inner_single_right]
    simp only [one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    norm_num; ring
  constructor
  · intro hsol; have hneu := (hsol.2.2 1 (by norm_num) 0 (by simp)).2; rw [hflux] at hneu; linarith
  · intro hK10
    refine ⟨fun x _ ↦ ⟨(contDiff_linearTestPressure.of_le (by simp)).contDiffAt, ?_⟩,
      fun x₂ _ ↦ by simp [linearTestPressure_apply],
      fun x₁ _ x₂ _ ↦ ⟨contDiff_linearTestPressure.differentiable (by simp) _,
        by rw [hflux, hK10, zero_div]⟩⟩
    have hconst : (fun y : Euc2 ↦ WithLp.toLp 2 (Kbar *ᵥ (∇ linearTestPressure y).ofLp)) =
        fun _ : Euc2 ↦ WithLp.toLp 2
          (Kbar *ᵥ ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp) := by
      ext y i; rw [gradient_linearTestPressure]
    rw [hconst]; exact pointwiseDiv_const _ x

/-- For symmetric permeability tensors $\bar{K}$, `linearTestPressure` solves the steady macroscale
filtration problem if and only if $\bar{K}_{01} = 0$. -/
theorem satisfiesSteadyTestFiltration_linearTestPressure_iff_of_isSymm {Kbar : Mat2}
    (hK : Kbar.IsSymm) : SatisfiesSteadyTestFiltration Kbar linearTestPressure ↔ Kbar 0 1 = 0 := by
  rw [satisfiesSteadyTestFiltration_linearTestPressure_iff, ← hK.apply 0 1]

/-- Every scalar isotropic permeability tensor $c I_2$ admits `linearTestPressure` as a classical
steady filtration solution. -/
theorem satisfiesSteadyTestFiltration_smul_one_linearTestPressure (c : ℝ) :
    SatisfiesSteadyTestFiltration (c • (1 : Mat2)) linearTestPressure := by
  rw [satisfiesSteadyTestFiltration_linearTestPressure_iff]; simp

/-- For `ellipticalPoreCell 1` with reflection-covariant steady cell velocities,
`linearTestPressure` solves the macroscale steady filtration problem. -/
theorem satisfiesSteadyTestFiltration_ellipticalPoreCell_one_linearTestPressure
    {w0 : Fin 2 → Euc2 → Euc2} (hw0 : ∀ y, w0 0 (horizReflect y) = -horizLinearReflect (w0 0 y)) :
    SatisfiesSteadyTestFiltration (steadyPermeabilityFromCell (ellipticalPoreCell 1) w0)
      linearTestPressure :=
  (satisfiesSteadyTestFiltration_linearTestPressure_iff _).mpr
    (steadyPermeabilityFromCell_ellipticalPoreCell_one_one_zero hw0)
end SteadyTestFiltration

/-! ### 4. Harmonic Threshold Filtering -/

section HarmonicFiltering
variable {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Cell" => PeriodicPorousCell d
local notation "mCoeff" => cellModalCoeff

/-- Active harmonic mode set retaining all modes $k < m$ with at least one entry of
$\widetilde{D}^k$ strictly exceeding the threshold $\varepsilon$. -/
def filteredModeFinset (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.range m).filter fun k ↦ ∃ i j : Fin d, ε < |scaledModalOuterMatrix a lam k i j|
theorem filteredModeFinset_def (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ) (ε : ℝ) :
    filteredModeFinset a lam m ε =
      (Finset.range m).filter fun k ↦ ∃ i j : Fin d, ε < |scaledModalOuterMatrix a lam k i j| := rfl
@[simp, grind =] theorem mem_filteredModeFinset {a : ℕ → Fin d → ℝ} {lam : ℕ → ℝ} {m k : ℕ}
    {ε : ℝ} : k ∈ filteredModeFinset a lam m ε ↔
      k < m ∧ ∃ i j : Fin d, ε < |scaledModalOuterMatrix a lam k i j| := by
  simp [filteredModeFinset_def]

/-- Every retained mode index in `filteredModeFinset` lies in `Finset.range m`. -/
theorem filteredModeFinset_subset_range (a : ℕ → Fin d → ℝ) (lam : ℕ → ℝ) (m : ℕ) (ε : ℝ) :
    filteredModeFinset a lam m ε ⊆ Finset.range m := Finset.filter_subset _ _

/-- Every discarded mode satisfies $|\widetilde{D}^k_{ij}| \le \varepsilon$ for all $(i, j)$. -/
theorem abs_scaledModalOuterMatrix_le_of_notMem_filteredModeFinset {a : ℕ → Fin d → ℝ}
    {lam : ℕ → ℝ} {m k : ℕ} {ε : ℝ}
    (hk : k ∈ Finset.range m \ filteredModeFinset a lam m ε) (i j : Fin d) :
    |scaledModalOuterMatrix a lam k i j| ≤ ε := by
  rw [Finset.mem_sdiff, Finset.mem_range, mem_filteredModeFinset] at hk
  exact not_lt.mp fun hlt ↦ hk.2 ⟨hk.1, i, j, hlt⟩

/-- Threshold-filtered dynamic permeability kernel $K^{(\varepsilon)}(t)$ on a well-formed cell. -/
def cellFilteredPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) (lam : ℕ → ℝ)
    (m : ℕ) (ε t : ℝ) : Mat :=
  Matrix.expFilteredKernel (mCoeff c hc φ) lam (filteredModeFinset (mCoeff c hc φ) lam m ε) t
theorem cellFilteredPermeability_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) (ε t : ℝ) : cellFilteredPermeability c hc φ lam m ε t =
      Matrix.expFilteredKernel (mCoeff c hc φ) lam
        (filteredModeFinset (mCoeff c hc φ) lam m ε) t := rfl
@[simp, grind =] theorem cellFilteredPermeability_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (m : ℕ) (ε t : ℝ) (i j : Fin d) :
    cellFilteredPermeability c hc φ lam m ε t i j =
      ∑ k ∈ filteredModeFinset (mCoeff c hc φ) lam m ε,
        mCoeff c hc φ k i * mCoeff c hc φ k j * Real.exp (-lam k * t) :=
  Matrix.expFilteredKernel_apply _ _ _ _ _ _

/-- Threshold-filtered residual steady-state permeability tensor $\widetilde{K}^{(\varepsilon)}$. -/
def cellFilteredResidualPermeability (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) (ε : ℝ) : Mat :=
  Matrix.expFilteredResidualTensor (mCoeff c hc φ) lam (filteredModeFinset (mCoeff c hc φ) lam m ε)
theorem cellFilteredResidualPermeability_def (c : Cell) (hc : c.IsWellFormed) (φ : ℕ → CellL2 c)
    (lam : ℕ → ℝ) (m : ℕ) (ε : ℝ) : cellFilteredResidualPermeability c hc φ lam m ε =
      Matrix.expFilteredResidualTensor (mCoeff c hc φ) lam
        (filteredModeFinset (mCoeff c hc φ) lam m ε) := rfl
@[simp, grind =] theorem cellFilteredResidualPermeability_apply (c : Cell) (hc : c.IsWellFormed)
    (φ : ℕ → CellL2 c) (lam : ℕ → ℝ) (m : ℕ) (ε : ℝ) (i j : Fin d) :
    cellFilteredResidualPermeability c hc φ lam m ε i j = cellSteadyPermeability c hc φ lam i j -
      ∑ k ∈ filteredModeFinset (mCoeff c hc φ) lam m ε,
        mCoeff c hc φ k i * mCoeff c hc φ k j / lam k :=
  Matrix.expFilteredResidualTensor_apply _ _ _ _ _

/-- Loewner monotonicity of harmonic threshold filtering: $\widetilde{K}^{(\varepsilon)} -
\widetilde{K}^m \succeq 0$. -/
theorem posSemidef_cellFilteredResidualPermeability_sub {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) (ε : ℝ) :
    (cellFilteredResidualPermeability c hc φ lam m ε -
      cellResidualPermeability c hc φ lam m).PosSemidef :=
  Matrix.posSemidef_expFilteredResidualTensor_sub_expResidualTensor
    (summable_sq_cellModalCoeff hc hφ) hlam₀ (fun k ↦ hmono (Nat.zero_le k))
    (filteredModeFinset_subset_range _ _ _ _)

/-- Strict positive-definiteness preservation under harmonic threshold filtering. -/
theorem posDef_cellFilteredResidualPermeability_of_posDef {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) (ε : ℝ)
    (hres : (cellResidualPermeability c hc φ lam m).PosDef) :
    (cellFilteredResidualPermeability c hc φ lam m ε).PosDef :=
  Matrix.posDef_expFilteredResidualTensor_of_posDef_expResidualTensor
    (summable_sq_cellModalCoeff hc hφ) hlam₀ (fun k ↦ hmono (Nat.zero_le k))
    (filteredModeFinset_subset_range _ _ _ _) hres

private lemma abs_mul_div_le_of_notMem_filteredModeFinset {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0) (hmono : Monotone lam) {m k : ℕ}
    {ε : ℝ} (hk : k ∈ Finset.range m \ filteredModeFinset (mCoeff c hc φ) lam m ε) (i j : Fin d) :
    |mCoeff c hc φ k i * mCoeff c hc φ k j| / lam k ≤ ε := by
  have hpos : 0 < lam k := lt_of_lt_of_le hlam₀ (hmono (Nat.zero_le k))
  have hle := abs_scaledModalOuterMatrix_le_of_notMem_filteredModeFinset hk i j
  rwa [scaledModalOuterMatrix_apply, abs_div, abs_of_pos hpos] at hle

/-- Steady-state entrywise harmonic threshold filtering error bound. -/
theorem abs_cellFilteredResidualPermeability_sub_apply_le {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) (ε : ℝ) (i j : Fin d) :
    |cellFilteredResidualPermeability c hc φ lam m ε i j -
        cellResidualPermeability c hc φ lam m i j| ≤
      ((Finset.range m \ filteredModeFinset (mCoeff c hc φ) lam m ε).card : ℝ) * ε :=
  Matrix.abs_expFilteredResidualTensor_sub_expResidualTensor_apply_le
    (summable_sq_cellModalCoeff hc hφ) hlam₀ (fun k ↦ hmono (Nat.zero_le k))
    (filteredModeFinset_subset_range _ _ _ _)
    fun _ hk ↦ abs_mul_div_le_of_notMem_filteredModeFinset hc hlam₀ hmono hk i j

/-- Coarse $m \varepsilon$ steady-state entrywise harmonic threshold filtering bound. -/
theorem abs_cellFilteredResidualPermeability_sub_apply_le_mul {c : Cell} (hc : c.IsWellFormed)
    {φ : ℕ → CellL2 c} (hφ : Orthonormal ℝ φ) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (i j : Fin d) :
    |cellFilteredResidualPermeability c hc φ lam m ε i j -
        cellResidualPermeability c hc φ lam m i j| ≤ (m : ℝ) * ε := by
  refine (abs_cellFilteredResidualPermeability_sub_apply_le hc hφ hlam₀ hmono m ε i j).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hε₀
  exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range m)

/-- Dynamic $L^1(0, \infty)$ harmonic threshold filtering error bound. -/
theorem setIntegral_Ioi_abs_cellTruncPermeability_sub_cellFilteredPermeability_le {c : Cell}
    (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) (ε : ℝ) (i j : Fin d) :
    ∫ t in Ioi (0 : ℝ), |cellTruncPermeability c hc φ lam m t i j -
        cellFilteredPermeability c hc φ lam m ε t i j| ≤
      ((Finset.range m \ filteredModeFinset (mCoeff c hc φ) lam m ε).card : ℝ) * ε :=
  Matrix.setIntegral_Ioi_abs_expTruncKernel_sub_expFilteredKernel_le
    hlam₀ (fun k ↦ hmono (Nat.zero_le k)) (filteredModeFinset_subset_range _ _ _ _)
    fun _ hk ↦ abs_mul_div_le_of_notMem_filteredModeFinset hc hlam₀ hmono hk i j

/-- Coarse $m \varepsilon$ dynamic $L^1(0, \infty)$ harmonic threshold filtering error bound. -/
theorem setIntegral_Ioi_abs_cellTruncPermeability_sub_cellFilteredPermeability_le_mul {c : Cell}
    (hc : c.IsWellFormed) (φ : ℕ → CellL2 c) {lam : ℕ → ℝ} (hlam₀ : 0 < lam 0)
    (hmono : Monotone lam) (m : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (i j : Fin d) :
    ∫ t in Ioi (0 : ℝ), |cellTruncPermeability c hc φ lam m t i j -
        cellFilteredPermeability c hc φ lam m ε t i j| ≤ (m : ℝ) * ε :=
  Matrix.setIntegral_Ioi_abs_expTruncKernel_sub_expFilteredKernel_le_mul
    hlam₀ (fun k ↦ hmono (Nat.zero_le k)) (filteredModeFinset_subset_range _ _ _ _) hε₀
    fun _ hk ↦ abs_mul_div_le_of_notMem_filteredModeFinset hc hlam₀ hmono hk i j
end HarmonicFiltering

/-! ### 5. Concrete Non-Vacuity Verification on `ellipticalPoreCell 3` -/

section NonVacuityThree
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-- Well-formedness of the primary test cell `ellipticalPoreCell 3` ($\gamma = 3$). -/
theorem isWellFormed_ellipticalPoreCell_three : (ellipticalPoreCell 3).IsWellFormed :=
  isWellFormed_ellipticalPoreCell (by norm_num) (by norm_num)

/-- Exact solid area $\pi / 12$ on the primary test cell `ellipticalPoreCell 3`. -/
theorem volume_ellipticalSolid_three :
    volume (ellipticalSolid 3) = ENNReal.ofReal (Real.pi / 12) :=
  volume_ellipticalSolid (by norm_num)

/-- Exact fluid porosity $1 - \pi / 12$ on the primary test cell `ellipticalPoreCell 3`. -/
theorem volume_ellipticalFluid_three :
    volume ((ellipticalPoreCell 3).fluidPart : Set Euc2) = ENNReal.ofReal (1 - Real.pi / 12) :=
  volume_ellipticalFluid (by norm_num) (by norm_num)

private def poreStrip (k : ℕ) : Set Euc2 :=
  {y : Euc2 | y 0 ∈ Ioo (1 / (8 * (k + 2 : ℝ))) (1 / (8 * (k + 1 : ℝ))) ∧ y 1 ∈ Ioo (7 / 8 : ℝ) 1}

private lemma isOpen_poreStrip (k : ℕ) : IsOpen (poreStrip k) := by
  convert isOpen_coordBox (d := 2) ![1 / (8 * (k + 2 : ℝ)), 7 / 8]
    ![1 / (8 * (k + 1 : ℝ)), 1] using 1
  ext y; simp [poreStrip, Fin.forall_fin_two]

private lemma poreStrip_subset_fluid_three (k : ℕ) :
    poreStrip k ⊆ ((ellipticalPoreCell 3).fluidPart : Set Euc2) := by
  intro y hy
  have hhi : 1 / (8 * (k + 1 : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hy0_pos : 0 < y 0 := lt_trans (by positivity) hy.1.1
  have hy0_lt : y 0 < 1 / 8 := lt_of_lt_of_le hy.1.2 hhi
  refine ⟨by rw [coe_unitPeriodCell, mem_ofPred_eq, Fin.forall_fin_two]; exact
    ⟨⟨hy0_pos, by linarith⟩, ⟨by linarith [hy.2.1], hy.2.2⟩⟩, ?_⟩
  rw [mem_ellipticalSolid]
  have hv_gt : 3 / (4 * Real.sqrt 2) < ellipseCoordV y := by
    rw [ellipseCoordV_def, show (3 : ℝ) / (4 * Real.sqrt 2) = (3 / 4) / Real.sqrt 2 by ring]
    exact div_lt_div_of_pos_right (by linarith [hy.2.1]) (by positivity)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlhs : (3 / (4 * Real.sqrt 2)) ^ 2 = 9 / 32 := by rw [div_pow, mul_pow, hsq2]; ring
  have hv_sq : 9 / 32 < ellipseCoordV y ^ 2 := by
    nlinarith [show (0 : ℝ) < 3 / (4 * Real.sqrt 2) by positivity]
  have hu_nn : 0 ≤ ellipseCoordU y ^ 2 / 3 := by positivity
  linarith

private lemma pairwise_disjoint_poreStrip :
    Pairwise fun k l ↦ Disjoint (poreStrip k) (poreStrip l) := by
  intro k l hne; rw [Set.disjoint_left]; intro y hyk hyl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkl : (k + 2 : ℝ) ≤ (l + 1 : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ l + 1)
    have hle : 1 / (8 * (l + 1 : ℝ)) ≤ 1 / (8 * (k + 2 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [hyk.1.1, hyl.1.2]
  · have hlk : (l + 2 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : l + 2 ≤ k + 1)
    have hle : 1 / (8 * (k + 1 : ℝ)) ≤ 1 / (8 * (l + 2 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith [hyl.1.1, hyk.1.2]

private lemma poreStrip_vol_pos_and_lt_top (k : ℕ) :
    0 < volume (poreStrip k) ∧ volume (poreStrip k) < ⊤ := by
  have hne : (poreStrip k).Nonempty := by
    refine ⟨WithLp.toLp 2 ![((1 / (8 * (k + 2 : ℝ)) + 1 / (8 * (k + 1 : ℝ))) / 2), 15 / 16], ?_⟩
    have hlt : 1 / (8 * (k + 2 : ℝ)) < 1 / (8 * (k + 1 : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    dsimp only [poreStrip, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨⟨by linarith, by linarith⟩, by norm_num⟩
  exact ⟨(isOpen_poreStrip k).measure_pos volume hne,
    (measure_mono (poreStrip_subset_fluid_three k)).trans_lt
      (volume_fluidPart_lt_top isWellFormed_ellipticalPoreCell_three)⟩

private def stripBasisIndex (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt k (by norm_num)⟩

private def poreStripModeFun (k : ℕ) (y : Euc2) : Euc2 :=
  (poreStrip k).indicator (fun _ ↦ ((volume (poreStrip k)).toReal)⁻¹.sqrt •
    EuclideanSpace.single (stripBasisIndex k) (1 : ℝ)) y

private lemma memLp_poreStripModeFun (k : ℕ) :
    MemLp (poreStripModeFun k) 2
      (volume.restrict ((ellipticalPoreCell 3).fluidPart : Set Euc2)) := by
  have hfin : IsFiniteMeasure (volume.restrict ((ellipticalPoreCell 3).fluidPart : Set Euc2)) :=
    isFiniteMeasure_restrict_fluidPart isWellFormed_ellipticalPoreCell_three
  exact (memLp_const _).indicator (isOpen_poreStrip k).measurableSet.nullMeasurableSet

private def poreStripMode (k : ℕ) : CellL2 (ellipticalPoreCell 3) :=
  (memLp_poreStripModeFun k).toLp (poreStripModeFun k)

private lemma orthonormal_poreStripMode : Orthonormal ℝ poreStripMode := by
  rw [orthonormal_iff_ite]; intro k l; rw [L2.inner_def]
  have hae : ∀ᵐ y ∂volume.restrict ((ellipticalPoreCell 3).fluidPart : Set Euc2),
      ⟪poreStripMode k y, poreStripMode l y⟫_ℝ =
        ⟪poreStripModeFun k y, poreStripModeFun l y⟫_ℝ := by
    filter_upwards [(memLp_poreStripModeFun k).coeFn_toLp,
      (memLp_poreStripModeFun l).coeFn_toLp] with y hk hl
    change ⟪(memLp_poreStripModeFun k).toLp _ y, (memLp_poreStripModeFun l).toLp _ y⟫_ℝ = _
    rw [hk, hl]
  rw [integral_congr_ae hae]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    have hvol := poreStrip_vol_pos_and_lt_top k
    have hvol_pos : 0 < (volume (poreStrip k)).toReal := ENNReal.toReal_pos hvol.1.ne' hvol.2.ne
    have hcongr : (fun y : Euc2 ↦ ⟪poreStripModeFun k y, poreStripModeFun k y⟫_ℝ) =
        (poreStrip k).indicator fun _ ↦ (volume (poreStrip k)).toReal⁻¹ := by
      ext y; by_cases hy : y ∈ poreStrip k
      · simp only [poreStripModeFun, indicator_of_mem hy, real_inner_self_eq_norm_sq, norm_smul,
          PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr hvol_pos.le)]
      · simp [poreStripModeFun, indicator_of_notMem hy]
    rw [hcongr, integral_indicator (isOpen_poreStrip k).measurableSet, Measure.restrict_restrict
      (isOpen_poreStrip k).measurableSet, inter_eq_left.mpr (poreStrip_subset_fluid_three k),
      setIntegral_const, Measure.real, smul_eq_mul, mul_inv_cancel₀ hvol_pos.ne']
  · simp only [hkl, ↓reduceIte]
    have hzero : ∀ y : Euc2, ⟪poreStripModeFun k y, poreStripModeFun l y⟫_ℝ = 0 := fun y ↦ by
      by_cases hy : y ∈ poreStrip k
      · have hnot : y ∉ poreStrip l := Set.disjoint_left.mp (pairwise_disjoint_poreStrip hkl) hy
        simp [poreStripModeFun, indicator_of_notMem hnot]
      · simp [poreStripModeFun, indicator_of_notMem hy]
    simp [hzero]

private lemma cellModalCoeff_poreStripMode (k : ℕ) (i : Fin 2) :
    cellModalCoeff (ellipticalPoreCell 3) isWellFormed_ellipticalPoreCell_three poreStripMode k i =
      if i = stripBasisIndex k then Real.sqrt (volume (poreStrip k)).toReal else 0 := by
  rw [cellModalCoeff_eq_setIntegral]
  have hae : ∀ᵐ y ∂volume.restrict ((ellipticalPoreCell 3).fluidPart : Set Euc2),
      ⟪EuclideanSpace.single i (1 : ℝ), poreStripMode k y⟫_ℝ =
        ⟪EuclideanSpace.single i (1 : ℝ), poreStripModeFun k y⟫_ℝ := by
    filter_upwards [(memLp_poreStripModeFun k).coeFn_toLp] with y hy
    change ⟪EuclideanSpace.single i (1 : ℝ), (memLp_poreStripModeFun k).toLp _ y⟫_ℝ = _; rw [hy]
  rw [integral_congr_ae hae]
  have hvol := poreStrip_vol_pos_and_lt_top k
  have hvol_pos : 0 < (volume (poreStrip k)).toReal := ENNReal.toReal_pos hvol.1.ne' hvol.2.ne
  by_cases hi : i = stripBasisIndex k
  · simp only [hi, ↓reduceIte]
    have hcongr : (fun y : Euc2 ↦ ⟪EuclideanSpace.single (stripBasisIndex k) (1 : ℝ),
        poreStripModeFun k y⟫_ℝ) =
        (poreStrip k).indicator fun _ ↦ ((volume (poreStrip k)).toReal)⁻¹.sqrt := by
      ext y; by_cases hy : y ∈ poreStrip k
      · simp [poreStripModeFun, indicator_of_mem hy, EuclideanSpace.inner_single_left]
      · simp [poreStripModeFun, indicator_of_notMem hy]
    rw [hcongr, integral_indicator (isOpen_poreStrip k).measurableSet, Measure.restrict_restrict
      (isOpen_poreStrip k).measurableSet, inter_eq_left.mpr (poreStrip_subset_fluid_three k),
      setIntegral_const, Measure.real, smul_eq_mul, Real.sqrt_inv]
    have hsq : Real.sqrt (volume (poreStrip k)).toReal ≠ 0 := by positivity
    field_simp [hsq]; rw [Real.sq_sqrt hvol_pos.le]
  · simp only [hi, ↓reduceIte]
    have hzero : ∀ y : Euc2, ⟪EuclideanSpace.single i (1 : ℝ), poreStripModeFun k y⟫_ℝ = 0 := by
      intro y; by_cases hy : y ∈ poreStrip k
      · simp [poreStripModeFun, indicator_of_mem hy, EuclideanSpace.inner_single_left, Ne.symm hi]
      · simp [poreStripModeFun, indicator_of_notMem hy]
    simp [hzero]

/-- Concrete non-vacuity sanity check on `ellipticalPoreCell 3`: there exist an orthonormal sequence
in $L^2(Y_f; \mathbb{R}^2)$ and positive monotone eigenvalues $\lambda_k = k + 1$ such that for
every truncation order $m$ and threshold $\varepsilon$, both $\widetilde{K}^m$ and
$\widetilde{K}^{(\varepsilon)}$ are strictly positive definite. -/
theorem exists_orthonormal_posDef_cellFilteredResidualPermeability_three :
    ∃ (φ : ℕ → CellL2 (ellipticalPoreCell 3)) (lam : ℕ → ℝ),
      Orthonormal ℝ φ ∧ 0 < lam 0 ∧ Monotone lam ∧ ∀ (m : ℕ) (ε : ℝ),
        (cellResidualPermeability (ellipticalPoreCell 3)
          isWellFormed_ellipticalPoreCell_three φ lam m).PosDef ∧
        (cellFilteredResidualPermeability (ellipticalPoreCell 3)
          isWellFormed_ellipticalPoreCell_three φ lam m ε).PosDef := by
  let hc := isWellFormed_ellipticalPoreCell_three
  let lam : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)
  have hlam₀ : 0 < lam 0 := by norm_num [lam]
  have hmono : Monotone lam := fun a b hab ↦ by
    dsimp [lam]; exact_mod_cast Nat.add_le_add_right hab 1
  refine ⟨poreStripMode, lam, orthonormal_poreStripMode, hlam₀, hmono, fun m ε ↦ ?_⟩
  have hres : (cellResidualPermeability (ellipticalPoreCell 3) hc poreStripMode lam m).PosDef := by
    let M := cellResidualPermeability (ellipticalPoreCell 3) hc poreStripMode lam m
    have hoff : ∀ i j : Fin 2, i ≠ j → M i j = 0 := by
      intro i j hij
      dsimp only [M]; rw [cellResidualPermeability_apply]
      have hterm : (fun k ↦ cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k) i *
          cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k) j / lam (m + k)) =
          fun _ ↦ (0 : ℝ) := funext fun k ↦ by
        rw [cellModalCoeff_poreStripMode, cellModalCoeff_poreStripMode]
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hij
        · simp
        · simp
        · simp
      rw [hterm, tsum_zero]
    have hdiag_pos : ∀ i : Fin 2, 0 < M i i := by
      intro i
      dsimp only [M]; rw [cellResidualPermeability_apply]
      have hsumm : Summable fun k ↦
          cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k) i *
            cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k) i / lam (m + k) := by
        have ha : ∀ j, Summable fun k ↦
            (cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k) j) ^ 2 := fun j ↦ by
          simpa only [Nat.add_comm m] using
            (summable_nat_add_iff m).mpr (summable_sq_cellModalCoeff hc orthonormal_poreStripMode j)
        exact Matrix.summable_expSteadyTensor_term ha hlam₀
          (fun k ↦ hmono (Nat.zero_le (m + k))) i i
      have hnn : ∀ k, 0 ≤ cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k) i *
          cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k) i / lam (m + k) := fun k ↦
        div_nonneg (mul_self_nonneg _) (lt_of_lt_of_le hlam₀ (hmono (Nat.zero_le _))).le
      let k0 : ℕ := m + i.val
      have hidx : stripBasisIndex (m + k0) = i := by
        ext; dsimp [stripBasisIndex, k0]
        have hadd : m + (m + i.val) = 2 * m + i.val := by omega
        rw [hadd, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.isLt
      have hvol := poreStrip_vol_pos_and_lt_top (m + k0)
      have hvol_pos : 0 < (volume (poreStrip (m + k0))).toReal :=
        ENNReal.toReal_pos hvol.1.ne' hvol.2.ne
      have hterm_pos : 0 < cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k0) i *
          cellModalCoeff (ellipticalPoreCell 3) hc poreStripMode (m + k0) i / lam (m + k0) := by
        simp only [cellModalCoeff_poreStripMode, hidx, ↓reduceIte, Real.mul_self_sqrt hvol_pos.le]
        exact div_pos hvol_pos (lt_of_lt_of_le hlam₀ (hmono (Nat.zero_le _)))
      exact lt_of_lt_of_le hterm_pos (hsumm.le_tsum k0 fun k _ ↦ hnn k)
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_cellResidualPermeability (ellipticalPoreCell 3) hc poreStripMode lam m),
      fun x hx ↦ ?_⟩
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
        x 0 ^ 2 * M 0 0 + x 1 ^ 2 * M 1 1 := by
      have hfin : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
          ∑ i : Fin 2, ∑ j : Fin 2, x i * M i j * x j := by
        simp only [Finsupp.sum, star_trivial]
        rw [Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_subset (Finset.subset_univ _)]
          intro j _ hj; simp [Finsupp.notMem_support_iff.mp hj]
        · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
      rw [hfin, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        hoff 0 1 (by decide), hoff 1 0 (by decide)]; ring
    rw [hsum]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero h0) (hdiag_pos 0))
        (mul_nonneg (sq_nonneg _) (hdiag_pos 1).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hdiag_pos 0).le)
        (mul_pos (sq_pos_of_ne_zero h1) (hdiag_pos 1))
  exact ⟨hres,
    posDef_cellFilteredResidualPermeability_of_posDef hc orthonormal_poreStripMode hlam₀ hmono
      m ε hres⟩
end NonVacuityThree

end Papers.arxiv_2604_25722
