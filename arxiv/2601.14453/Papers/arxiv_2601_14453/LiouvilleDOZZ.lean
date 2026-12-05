module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, Aaron
   Mutchler, "Universality of Neural Network Field Theory", arXiv:2601.14453 (v1),
   https://arxiv.org/abs/2601.14453. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14453.Defs
public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Upsilon
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianMultiplicativeChaos
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Liouville Conformal Field Theory Parameters and the DOZZ Three-Point Function

This module formalizes the Liouville conformal field theory parameters, the DOZZ structure
constant, the spherical three-point correlation function, and their structural properties for
`arXiv:2601.14453v1` (*Universality of Neural Network Field Theory* by Christian Ferko, James
Halverson, and Aaron Mutchler), using canonical `PaperLib` and `Mathlib` special functions
(`Real.doubleGammaQ`, `Real.upsilonB`, `Real.Gamma`, and `ProbabilityTheory` LQG parameters) under
standard Lean axioms.

## Main declarations

- Conformal parameters and LQG dictionary: `backgroundCharge`, `conformalWeight`, `centralCharge`,
  `deltaCombination`, `exponentS`, `backgroundCharge_eq_lqgBackgroundCharge`, and
  `centralCharge_eq_lqgCentralCharge`.
- Gamma ratio, DOZZ structure constant, and three-point function: `gammaRatio`, `dozzPrefactor`,
  `dozzUpsilonFactor`, `dozzStructureConstant`, `liouvilleThreePointPrefactor`, and
  `liouvilleThreePoint`.
- Structural theorems: strip logarithmic integral `log_upsilonB_eq_integral`, permutation symmetry
  in `(α₁, α₂, α₃)`, strict positivity on the Seiberg and convergence region, `b ↔ b⁻¹` duality,
  Seiberg-bound saturation vanishing (`dozzUpsilonFactor_eq_zero_of_seiberg_*`,
  `dozzStructureConstant_eq_zero_of_seiberg_*`,
  `dozzStructureConstant_eq_zero_of_seiberg_lt_one_*`) with boundary denominator positivity
  (`dozzUpsilonFactor_denom_pos_of_seiberg_le_*`), and non-vacuity witnesses
  (`nonVacuity_selfDual_one`, `nonVacuity_interior_half`, `nonVacuity_seibergBoundary_half`,
  `nonVacuity_seibergBoundary_all_half`).

## Source correspondence

Source file: `letter.tex` (`arXiv:2601.14453v1`).

- Section : `backgroundCharge`,
  `conformalWeight`, `deltaCombination`, `exponentS`, `liouvilleThreePointPrefactor`,
  `liouvilleThreePoint`.
- Appendix : `centralCharge`, `gammaRatio`, `dozzPrefactor`,
  `dozzUpsilonFactor`, `dozzStructureConstant`, `log_upsilonB_eq_integral`.
- Appendix : Seiberg-bound positivity,
  saturation vanishing, boundary denominator positivity, and interior/boundary witnesses.
-/

public section

namespace Papers.arxiv_2601_14453

section ConformalParameters

/-- Liouville background charge `Q = b + b⁻¹`, represented via `Real.doubleGammaQ`. -/
noncomputable def backgroundCharge (b : ℝ) : ℝ := Real.doubleGammaQ b

/-- Definitional expansion of `backgroundCharge`. -/
theorem backgroundCharge_def : backgroundCharge = Real.doubleGammaQ := by rfl

@[simp, grind =]
theorem backgroundCharge_apply (b : ℝ) : backgroundCharge b = Real.doubleGammaQ b := by rfl

/-- Explicit rational formula `backgroundCharge b = b + b⁻¹`. -/
theorem backgroundCharge_eq_add_inv (b : ℝ) : backgroundCharge b = b + b⁻¹ :=
  Real.doubleGammaQ_def b

/-- Self-duality of the background charge under `b ↦ b⁻¹`. -/
theorem backgroundCharge_inv (b : ℝ) : backgroundCharge b⁻¹ = backgroundCharge b :=
  Real.doubleGammaQ_inv b

/-- At the self-dual coupling `b = 1`, the background charge equals `2`. -/
theorem backgroundCharge_one : backgroundCharge 1 = 2 := Real.doubleGammaQ_one

/-- Lower bound `2 ≤ backgroundCharge b` for positive coupling `0 < b`. -/
theorem two_le_backgroundCharge {b : ℝ} (hb : 0 < b) : 2 ≤ backgroundCharge b :=
  Real.two_le_doubleGammaQ hb

/-- Positivity of the background charge for `0 < b`. -/
theorem backgroundCharge_pos {b : ℝ} (hb : 0 < b) : 0 < backgroundCharge b :=
  Real.doubleGammaQ_pos hb

/-- Conformal weight `Δ_α = α * (Q - α)` of a Liouville vertex operator. -/
noncomputable def conformalWeight (b α : ℝ) : ℝ := α * (backgroundCharge b - α)

/-- Definitional expansion of `conformalWeight`. -/
theorem conformalWeight_def : conformalWeight = fun b α ↦ α * (backgroundCharge b - α) := by rfl

@[simp, grind =]
theorem conformalWeight_apply (b α : ℝ) :
    conformalWeight b α = α * (backgroundCharge b - α) := by rfl

/-- Reflection symmetry `Δ_{Q - α} = Δ_α` of the Liouville conformal weight. -/
theorem conformalWeight_symm (b α : ℝ) :
    conformalWeight b (backgroundCharge b - α) = conformalWeight b α := by
  simp only [conformalWeight_apply]; ring

/-- Positivity of the conformal weight `0 < Δ_α` for `α ∈ (0, Q)`. -/
theorem conformalWeight_pos_of_mem_Ioo {b α : ℝ} (hα : α ∈ Set.Ioo 0 (backgroundCharge b)) :
    0 < conformalWeight b α := by
  rw [conformalWeight_apply]; exact mul_pos hα.1 (sub_pos.mpr hα.2)

/-- Liouville central charge `c_L = 1 + 6 * Q ^ 2`. -/
noncomputable def centralCharge (b : ℝ) : ℝ := 1 + 6 * backgroundCharge b ^ 2

/-- Definitional expansion of `centralCharge`. -/
theorem centralCharge_def : centralCharge = fun b ↦ 1 + 6 * backgroundCharge b ^ 2 := by rfl

@[simp, grind =]
theorem centralCharge_apply (b : ℝ) : centralCharge b = 1 + 6 * backgroundCharge b ^ 2 := by rfl

/-- Duality invariance `centralCharge b⁻¹ = centralCharge b`. -/
theorem centralCharge_inv (b : ℝ) : centralCharge b⁻¹ = centralCharge b := by
  simp only [centralCharge_apply, backgroundCharge_apply, Real.doubleGammaQ_inv]

/-- At `b = 1`, the Liouville central charge equals `25`. -/
theorem centralCharge_one : centralCharge 1 = 25 := by
  simp only [centralCharge_apply, backgroundCharge_apply, Real.doubleGammaQ_one]; norm_num

/-- Lower bound `25 ≤ centralCharge b` for `0 < b`. -/
theorem twenty_five_le_centralCharge {b : ℝ} (hb : 0 < b) : 25 ≤ centralCharge b := by
  have hQ : 2 ≤ backgroundCharge b := two_le_backgroundCharge hb
  rw [centralCharge_apply]; nlinarith

/-- Bridge identifying `backgroundCharge b` with `ProbabilityTheory.lqgBackgroundCharge (2 * b)`
for `0 < b`. -/
theorem backgroundCharge_eq_lqgBackgroundCharge {b : ℝ} (hb : 0 < b) :
    backgroundCharge b = ProbabilityTheory.lqgBackgroundCharge (2 * b) := by
  rw [backgroundCharge_eq_add_inv, ProbabilityTheory.lqgBackgroundCharge_def]
  field_simp [hb.ne']; ring

/-- Bridge identifying `centralCharge b` with `ProbabilityTheory.lqgCentralCharge (2 * b)` for
`0 < b`. -/
theorem centralCharge_eq_lqgCentralCharge {b : ℝ} (hb : 0 < b) :
    centralCharge b = ProbabilityTheory.lqgCentralCharge (2 * b) := by
  rw [centralCharge_apply, ProbabilityTheory.lqgCentralCharge_def,
    backgroundCharge_eq_lqgBackgroundCharge hb]

/-- Characterization `centralCharge b = 25 ↔ b = 1` for `0 < b`. -/
theorem centralCharge_eq_twenty_five_iff {b : ℝ} (hb : 0 < b) : centralCharge b = 25 ↔ b = 1 := by
  rw [centralCharge_eq_lqgCentralCharge hb,
    ProbabilityTheory.lqgCentralCharge_eq_twenty_five_iff (mul_pos zero_lt_two hb)]
  constructor <;> intro h <;> linarith

/-- Conformal weight combination `Δ₁₂₃ = Δ_{α₁} + Δ_{α₂} - Δ_{α₃}`. -/
noncomputable def deltaCombination (b α₁ α₂ α₃ : ℝ) : ℝ :=
  conformalWeight b α₁ + conformalWeight b α₂ - conformalWeight b α₃

/-- Definitional expansion of `deltaCombination`. -/
theorem deltaCombination_def : deltaCombination = fun b α₁ α₂ α₃ ↦
    conformalWeight b α₁ + conformalWeight b α₂ - conformalWeight b α₃ := by rfl

@[simp, grind =]
theorem deltaCombination_apply (b α₁ α₂ α₃ : ℝ) : deltaCombination b α₁ α₂ α₃ =
    conformalWeight b α₁ + conformalWeight b α₂ - conformalWeight b α₃ := by rfl

/-- Zero-mode convergence exponent `s = (α₁ + α₂ + α₃ - Q) / b`. -/
noncomputable def exponentS (b α₁ α₂ α₃ : ℝ) : ℝ := (α₁ + α₂ + α₃ - backgroundCharge b) / b

/-- Definitional expansion of `exponentS`. -/
theorem exponentS_def :
    exponentS = fun b α₁ α₂ α₃ ↦ (α₁ + α₂ + α₃ - backgroundCharge b) / b := by rfl

@[simp, grind =]
theorem exponentS_apply (b α₁ α₂ α₃ : ℝ) :
    exponentS b α₁ α₂ α₃ = (α₁ + α₂ + α₃ - backgroundCharge b) / b := by rfl

/-- For `0 < b`, `0 < exponentS b α₁ α₂ α₃` holds iff `backgroundCharge b < α₁ + α₂ + α₃`. -/
theorem exponentS_pos_iff {b α₁ α₂ α₃ : ℝ} (hb : 0 < b) :
    0 < exponentS b α₁ α₂ α₃ ↔ backgroundCharge b < α₁ + α₂ + α₃ := by
  rw [exponentS_apply, div_pos_iff_of_pos_right hb, sub_pos]

/-- Transformation of `exponentS` under `b ↦ b⁻¹` for `b ≠ 0`. -/
theorem exponentS_inv {b : ℝ} (hb : b ≠ 0) (α₁ α₂ α₃ : ℝ) :
    exponentS b⁻¹ α₁ α₂ α₃ = b ^ 2 * exponentS b α₁ α₂ α₃ := by
  simp only [exponentS_apply, backgroundCharge_inv]; rw [div_inv_eq_mul]; field_simp [hb]

end ConformalParameters

section DOZZDefinitions

/-- The Gamma ratio `γ(x) = Γ(x) / Γ(1 - x)`. -/
noncomputable def gammaRatio (x : ℝ) : ℝ := Real.Gamma x / Real.Gamma (1 - x)

/-- Definitional expansion of `gammaRatio`. -/
theorem gammaRatio_def : gammaRatio = fun x ↦ Real.Gamma x / Real.Gamma (1 - x) := by rfl

@[simp, grind =]
theorem gammaRatio_apply (x : ℝ) : gammaRatio x = Real.Gamma x / Real.Gamma (1 - x) := by rfl

/-- Strict positivity `0 < γ(x)` on the open unit interval `x ∈ (0, 1)`. -/
theorem gammaRatio_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < gammaRatio x := by
  rw [gammaRatio_apply]
  exact div_pos (Real.Gamma_pos_of_pos hx.1) (Real.Gamma_pos_of_pos (sub_pos.mpr hx.2))

/-- Reciprocal identity `γ(x) * γ(1 - x) = 1` away from poles and zeros of `Γ`. -/
theorem gammaRatio_mul_one_sub {x : ℝ} (hx1 : Real.Gamma x ≠ 0) (hx2 : Real.Gamma (1 - x) ≠ 0) :
    gammaRatio x * gammaRatio (1 - x) = 1 := by
  rw [gammaRatio_apply, gammaRatio_apply, sub_sub_cancel]; field_simp [hx1, hx2]

/-- Coupling-dependent prefactor `(π * μ * γ(b ^ 2) * b ^ (2 - 2 * b ^ 2)) ^ (-s)` in the DOZZ
formula. -/
noncomputable def dozzPrefactor (b μ α₁ α₂ α₃ : ℝ) : ℝ :=
  (Real.pi * μ * gammaRatio (b ^ 2) * b ^ (2 - 2 * b ^ 2)) ^ (-exponentS b α₁ α₂ α₃)

/-- Definitional expansion of `dozzPrefactor`. -/
theorem dozzPrefactor_def : dozzPrefactor = fun b μ α₁ α₂ α₃ ↦
    (Real.pi * μ * gammaRatio (b ^ 2) * b ^ (2 - 2 * b ^ 2)) ^ (-exponentS b α₁ α₂ α₃) := by rfl

@[simp, grind =]
theorem dozzPrefactor_apply (b μ α₁ α₂ α₃ : ℝ) : dozzPrefactor b μ α₁ α₂ α₃ =
    (Real.pi * μ * gammaRatio (b ^ 2) * b ^ (2 - 2 * b ^ 2)) ^ (-exponentS b α₁ α₂ α₃) := by rfl

/-- Ratio of Zamolodchikov `Υ_b` functions entering the DOZZ three-point structure constant. -/
noncomputable def dozzUpsilonFactor (b α₁ α₂ α₃ : ℝ) : ℝ :=
  (deriv (Real.upsilonB b) 0 * Real.upsilonB b (2 * α₁) * Real.upsilonB b (2 * α₂) *
    Real.upsilonB b (2 * α₃)) / (Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) *
    Real.upsilonB b (α₁ + α₂ - α₃) * Real.upsilonB b (α₂ + α₃ - α₁) *
    Real.upsilonB b (α₁ + α₃ - α₂))

/-- Definitional expansion of `dozzUpsilonFactor`. -/
theorem dozzUpsilonFactor_def : dozzUpsilonFactor = fun b α₁ α₂ α₃ ↦
    (deriv (Real.upsilonB b) 0 * Real.upsilonB b (2 * α₁) * Real.upsilonB b (2 * α₂) *
      Real.upsilonB b (2 * α₃)) / (Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) *
      Real.upsilonB b (α₁ + α₂ - α₃) * Real.upsilonB b (α₂ + α₃ - α₁) *
      Real.upsilonB b (α₁ + α₃ - α₂)) := by rfl

@[simp, grind =]
theorem dozzUpsilonFactor_apply (b α₁ α₂ α₃ : ℝ) : dozzUpsilonFactor b α₁ α₂ α₃ =
    (deriv (Real.upsilonB b) 0 * Real.upsilonB b (2 * α₁) * Real.upsilonB b (2 * α₂) *
      Real.upsilonB b (2 * α₃)) / (Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) *
      Real.upsilonB b (α₁ + α₂ - α₃) * Real.upsilonB b (α₂ + α₃ - α₁) *
      Real.upsilonB b (α₁ + α₃ - α₂)) := by rfl

/-- The DOZZ three-point structure constant `C(α₁, α₂, α₃)`. -/
noncomputable def dozzStructureConstant (b μ α₁ α₂ α₃ : ℝ) : ℝ :=
  dozzPrefactor b μ α₁ α₂ α₃ * dozzUpsilonFactor b α₁ α₂ α₃

/-- Definitional expansion of `dozzStructureConstant`. -/
theorem dozzStructureConstant_def : dozzStructureConstant =
    fun b μ α₁ α₂ α₃ ↦ dozzPrefactor b μ α₁ α₂ α₃ * dozzUpsilonFactor b α₁ α₂ α₃ := by rfl

@[simp, grind =]
theorem dozzStructureConstant_apply (b μ α₁ α₂ α₃ : ℝ) : dozzStructureConstant b μ α₁ α₂ α₃ =
    dozzPrefactor b μ α₁ α₂ α₃ * dozzUpsilonFactor b α₁ α₂ α₃ := by rfl

/-- Spatial conformal-covariance prefactor
`(|x₁ - x₂| ^ (2 Δ₁₂₃) |x₁ - x₃| ^ (2 Δ₁₃₂) |x₂ - x₃| ^ (2 Δ₂₃₁))⁻¹` for the Liouville
three-point function on any normed additive commutative group. -/
noncomputable def liouvilleThreePointPrefactor {E : Type*} [NormedAddCommGroup E]
    (b α₁ α₂ α₃ : ℝ) (x₁ x₂ x₃ : E) : ℝ :=
  (‖x₁ - x₂‖ ^ (2 * deltaCombination b α₁ α₂ α₃) *
    ‖x₁ - x₃‖ ^ (2 * deltaCombination b α₁ α₃ α₂) *
    ‖x₂ - x₃‖ ^ (2 * deltaCombination b α₂ α₃ α₁))⁻¹

/-- Definitional expansion of `liouvilleThreePointPrefactor`. -/
theorem liouvilleThreePointPrefactor_def {E : Type*} [NormedAddCommGroup E] :
    (liouvilleThreePointPrefactor (E := E)) = fun b α₁ α₂ α₃ x₁ x₂ x₃ ↦
      (‖x₁ - x₂‖ ^ (2 * deltaCombination b α₁ α₂ α₃) *
        ‖x₁ - x₃‖ ^ (2 * deltaCombination b α₁ α₃ α₂) *
        ‖x₂ - x₃‖ ^ (2 * deltaCombination b α₂ α₃ α₁))⁻¹ := by rfl

@[simp, grind =]
theorem liouvilleThreePointPrefactor_apply {E : Type*} [NormedAddCommGroup E]
    (b α₁ α₂ α₃ : ℝ) (x₁ x₂ x₃ : E) : liouvilleThreePointPrefactor b α₁ α₂ α₃ x₁ x₂ x₃ =
      (‖x₁ - x₂‖ ^ (2 * deltaCombination b α₁ α₂ α₃) *
        ‖x₁ - x₃‖ ^ (2 * deltaCombination b α₁ α₃ α₂) *
        ‖x₂ - x₃‖ ^ (2 * deltaCombination b α₂ α₃ α₁))⁻¹ := by rfl

/-- Liouville three-point function `⟨V_{α₁}(x₁) V_{α₂}(x₂) V_{α₃}(x₃)⟩` governed by the DOZZ
structure constant. -/
noncomputable def liouvilleThreePoint {E : Type*} [NormedAddCommGroup E]
    (b μ α₁ α₂ α₃ : ℝ) (x₁ x₂ x₃ : E) : ℝ :=
  dozzStructureConstant b μ α₁ α₂ α₃ * liouvilleThreePointPrefactor b α₁ α₂ α₃ x₁ x₂ x₃

/-- Definitional expansion of `liouvilleThreePoint`. -/
theorem liouvilleThreePoint_def {E : Type*} [NormedAddCommGroup E] :
    (liouvilleThreePoint (E := E)) = fun b μ α₁ α₂ α₃ x₁ x₂ x₃ ↦
      dozzStructureConstant b μ α₁ α₂ α₃ *
        liouvilleThreePointPrefactor b α₁ α₂ α₃ x₁ x₂ x₃ := by rfl

@[simp, grind =]
theorem liouvilleThreePoint_apply {E : Type*} [NormedAddCommGroup E]
    (b μ α₁ α₂ α₃ : ℝ) (x₁ x₂ x₃ : E) : liouvilleThreePoint b μ α₁ α₂ α₃ x₁ x₂ x₃ =
      dozzStructureConstant b μ α₁ α₂ α₃ *
        liouvilleThreePointPrefactor b α₁ α₂ α₃ x₁ x₂ x₃ := by rfl

/-- Division form of `liouvilleThreePoint`. -/
theorem liouvilleThreePoint_eq_div {E : Type*} [NormedAddCommGroup E]
    (b μ α₁ α₂ α₃ : ℝ) (x₁ x₂ x₃ : E) :
    liouvilleThreePoint b μ α₁ α₂ α₃ x₁ x₂ x₃ = dozzStructureConstant b μ α₁ α₂ α₃ /
      (‖x₁ - x₂‖ ^ (2 * deltaCombination b α₁ α₂ α₃) *
        ‖x₁ - x₃‖ ^ (2 * deltaCombination b α₁ α₃ α₂) *
        ‖x₂ - x₃‖ ^ (2 * deltaCombination b α₂ α₃ α₁)) := by
  rw [liouvilleThreePoint_apply, liouvilleThreePointPrefactor_apply, div_eq_mul_inv]

/-- Translation invariance of the Liouville three-point function. -/
theorem liouvilleThreePoint_add {E : Type*} [NormedAddCommGroup E]
    (b μ α₁ α₂ α₃ : ℝ) (x₁ x₂ x₃ v : E) :
    liouvilleThreePoint b μ α₁ α₂ α₃ (x₁ + v) (x₂ + v) (x₃ + v) =
      liouvilleThreePoint b μ α₁ α₂ α₃ x₁ x₂ x₃ := by
  simp only [liouvilleThreePoint_apply, liouvilleThreePointPrefactor_apply,
    add_sub_add_right_eq_sub]

end DOZZDefinitions

section StructuralTheorems

/-- Zamolodchikov strip logarithmic integral representation for `Real.upsilonB` on
`0 < x < backgroundCharge b`. -/
theorem log_upsilonB_eq_integral {b x : ℝ} (hb : 0 < b) (hx0 : 0 < x)
    (hxQ : x < backgroundCharge b) :
    Real.log (Real.upsilonB b x) =
      ∫ t in Set.Ioi (0 : ℝ), Real.upsilonBIntegrand b x t := by
  rw [backgroundCharge_apply] at hxQ
  rw [Real.log_upsilonB_eq_upsilonBLog hb hx0 hxQ, Real.upsilonBLog_def,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hb, hx0, hxQ⟩)]

/-- Symmetry of `exponentS` under swapping the first two vertex parameters `α₁ ↔ α₂`. -/
theorem exponentS_swap_left (b α₁ α₂ α₃ : ℝ) :
    exponentS b α₂ α₁ α₃ = exponentS b α₁ α₂ α₃ := by simp only [exponentS_apply]; ring_nf

/-- Cyclic symmetry of `exponentS` under `(α₁, α₂, α₃) ↦ (α₂, α₃, α₁)`. -/
theorem exponentS_cycle (b α₁ α₂ α₃ : ℝ) :
    exponentS b α₂ α₃ α₁ = exponentS b α₁ α₂ α₃ := by simp only [exponentS_apply]; ring_nf

/-- Symmetry of `dozzPrefactor` under swapping `α₁ ↔ α₂`. -/
theorem dozzPrefactor_swap_left (b μ α₁ α₂ α₃ : ℝ) :
    dozzPrefactor b μ α₂ α₁ α₃ = dozzPrefactor b μ α₁ α₂ α₃ := by
  simp only [dozzPrefactor_apply, exponentS_swap_left]

/-- Cyclic symmetry of `dozzPrefactor` under `(α₁, α₂, α₃) ↦ (α₂, α₃, α₁)`. -/
theorem dozzPrefactor_cycle (b μ α₁ α₂ α₃ : ℝ) :
    dozzPrefactor b μ α₂ α₃ α₁ = dozzPrefactor b μ α₁ α₂ α₃ := by
  simp only [dozzPrefactor_apply, exponentS_cycle]

/-- Symmetry of `dozzPrefactor` under swapping `α₂ ↔ α₃`. -/
theorem dozzPrefactor_swap_right (b μ α₁ α₂ α₃ : ℝ) :
    dozzPrefactor b μ α₁ α₃ α₂ = dozzPrefactor b μ α₁ α₂ α₃ := by
  rw [← dozzPrefactor_cycle b μ α₁ α₃ α₂, dozzPrefactor_swap_left,
    dozzPrefactor_cycle, dozzPrefactor_cycle]

/-- Symmetry of `dozzUpsilonFactor` under swapping `α₁ ↔ α₂`. -/
theorem dozzUpsilonFactor_swap_left (b α₁ α₂ α₃ : ℝ) :
    dozzUpsilonFactor b α₂ α₁ α₃ = dozzUpsilonFactor b α₁ α₂ α₃ := by
  simp only [dozzUpsilonFactor_apply]
  rw [show α₂ + α₁ + α₃ - backgroundCharge b = α₁ + α₂ + α₃ - backgroundCharge b by ring,
    show α₂ + α₁ - α₃ = α₁ + α₂ - α₃ by ring]
  ring

/-- Cyclic symmetry of `dozzUpsilonFactor` under `(α₁, α₂, α₃) ↦ (α₂, α₃, α₁)`. -/
theorem dozzUpsilonFactor_cycle (b α₁ α₂ α₃ : ℝ) :
    dozzUpsilonFactor b α₂ α₃ α₁ = dozzUpsilonFactor b α₁ α₂ α₃ := by
  simp only [dozzUpsilonFactor_apply]
  rw [show α₂ + α₃ + α₁ - backgroundCharge b = α₁ + α₂ + α₃ - backgroundCharge b by ring,
    show α₃ + α₁ - α₂ = α₁ + α₃ - α₂ by ring, show α₂ + α₁ - α₃ = α₁ + α₂ - α₃ by ring]
  ring

/-- Symmetry of `dozzUpsilonFactor` under swapping `α₂ ↔ α₃`. -/
theorem dozzUpsilonFactor_swap_right (b α₁ α₂ α₃ : ℝ) :
    dozzUpsilonFactor b α₁ α₃ α₂ = dozzUpsilonFactor b α₁ α₂ α₃ := by
  rw [← dozzUpsilonFactor_cycle b α₁ α₃ α₂, dozzUpsilonFactor_swap_left,
    dozzUpsilonFactor_cycle, dozzUpsilonFactor_cycle]

/-- Symmetry of `dozzStructureConstant` under swapping `α₁ ↔ α₂`. -/
theorem dozzStructureConstant_swap_left (b μ α₁ α₂ α₃ : ℝ) :
    dozzStructureConstant b μ α₂ α₁ α₃ = dozzStructureConstant b μ α₁ α₂ α₃ := by
  simp only [dozzStructureConstant_apply, dozzPrefactor_swap_left, dozzUpsilonFactor_swap_left]

/-- Cyclic symmetry of `dozzStructureConstant` under `(α₁, α₂, α₃) ↦ (α₂, α₃, α₁)`. -/
theorem dozzStructureConstant_cycle (b μ α₁ α₂ α₃ : ℝ) :
    dozzStructureConstant b μ α₂ α₃ α₁ = dozzStructureConstant b μ α₁ α₂ α₃ := by
  simp only [dozzStructureConstant_apply, dozzPrefactor_cycle, dozzUpsilonFactor_cycle]

/-- Symmetry of `dozzStructureConstant` under swapping `α₂ ↔ α₃`. -/
theorem dozzStructureConstant_swap_right (b μ α₁ α₂ α₃ : ℝ) :
    dozzStructureConstant b μ α₁ α₃ α₂ = dozzStructureConstant b μ α₁ α₂ α₃ := by
  rw [← dozzStructureConstant_cycle b μ α₁ α₃ α₂, dozzStructureConstant_swap_left,
    dozzStructureConstant_cycle, dozzStructureConstant_cycle]

/-- Every one of the seven `Real.upsilonB` arguments in `dozzUpsilonFactor` lies strictly inside
the strip `(0, backgroundCharge b)` whenever the strict Seiberg bounds `0 < αᵢ < Q / 2` and the
convergence bound `Q < α₁ + α₂ + α₃` hold. -/
theorem dozzUpsilon_args_mem_Ioo {b α₁ α₂ α₃ : ℝ}
    (h₁₀ : 0 < α₁) (h₁Q : α₁ < backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ < backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    2 * α₁ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      2 * α₂ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      2 * α₃ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₁ + α₂ + α₃ - backgroundCharge b ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₁ + α₂ - α₃ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₂ + α₃ - α₁ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₁ + α₃ - α₂ ∈ Set.Ioo 0 (backgroundCharge b) := by
  refine ⟨⟨mul_pos two_pos h₁₀, by linarith only [h₁Q]⟩,
    ⟨mul_pos two_pos h₂₀, by linarith only [h₂Q]⟩,
    ⟨mul_pos two_pos h₃₀, by linarith only [h₃Q]⟩,
    ⟨sub_pos.mpr hsum, by linarith only [h₁₀, h₁Q, h₂Q, h₃Q]⟩,
    ⟨by linarith only [hsum, h₃Q], by linarith only [h₁Q, h₂Q, h₃₀]⟩,
    ⟨by linarith only [hsum, h₁Q], by linarith only [h₂Q, h₃Q, h₁₀]⟩,
    ⟨by linarith only [hsum, h₂Q], by linarith only [h₁Q, h₃Q, h₂₀]⟩⟩

/-- Strict positivity of `dozzUpsilonFactor` in the interior Seiberg and convergence region. -/
theorem dozzUpsilonFactor_pos {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ < backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ < backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < dozzUpsilonFactor b α₁ α₂ α₃ := by
  obtain ⟨ha₁, ha₂, ha₃, hs, h₁₂, h₂₃, h₁₃⟩ :=
    dozzUpsilon_args_mem_Ioo h₁₀ h₁Q h₂₀ h₂Q h₃₀ h₃Q hsum
  simp only [backgroundCharge_apply] at ha₁ ha₂ ha₃ hs h₁₂ h₂₃ h₁₃
  rw [dozzUpsilonFactor_apply, backgroundCharge_apply]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (Real.deriv_upsilonB_zero_pos hb)
      (Real.upsilonB_pos_of_mem_Ioo hb ha₁)) (Real.upsilonB_pos_of_mem_Ioo hb ha₂))
      (Real.upsilonB_pos_of_mem_Ioo hb ha₃))
    (mul_pos (mul_pos (mul_pos (Real.upsilonB_pos_of_mem_Ioo hb hs)
      (Real.upsilonB_pos_of_mem_Ioo hb h₁₂)) (Real.upsilonB_pos_of_mem_Ioo hb h₂₃))
      (Real.upsilonB_pos_of_mem_Ioo hb h₁₃))

/-- Strict positivity of `dozzPrefactor` for `0 < b`, `0 < μ`, and `0 < gammaRatio (b ^ 2)`. -/
theorem dozzPrefactor_pos {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hγ : 0 < gammaRatio (b ^ 2))
    (α₁ α₂ α₃ : ℝ) : 0 < dozzPrefactor b μ α₁ α₂ α₃ := by
  have hbase : 0 < Real.pi * μ * gammaRatio (b ^ 2) * b ^ (2 - 2 * b ^ 2) :=
    mul_pos (mul_pos (mul_pos Real.pi_pos hμ) hγ) (Real.rpow_pos_of_pos hb _)
  rw [dozzPrefactor_apply]
  exact Real.rpow_pos_of_pos hbase _

/-- Strict positivity of `dozzStructureConstant` for general `0 < b`, `0 < μ`, and
`0 < gammaRatio (b ^ 2)` in the interior Seiberg and convergence region. -/
theorem dozzStructureConstant_pos {b μ α₁ α₂ α₃ : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hγ : 0 < gammaRatio (b ^ 2))
    (h₁₀ : 0 < α₁) (h₁Q : α₁ < backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ < backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < dozzStructureConstant b μ α₁ α₂ α₃ := by
  rw [dozzStructureConstant_apply]
  exact mul_pos (dozzPrefactor_pos hb hμ hγ α₁ α₂ α₃)
    (dozzUpsilonFactor_pos hb h₁₀ h₁Q h₂₀ h₂Q h₃₀ h₃Q hsum)

/-- Strict positivity of `dozzStructureConstant` for `0 < b < 1` and `0 < μ` in the interior
Seiberg and convergence region. -/
theorem dozzStructureConstant_pos_of_lt_one {b μ α₁ α₂ α₃ : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1)
    (hμ : 0 < μ)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ < backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ < backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < dozzStructureConstant b μ α₁ α₂ α₃ := by
  have hb2 : b ^ 2 ∈ Set.Ioo 0 1 := ⟨sq_pos_of_pos hb₀, by nlinarith⟩
  exact dozzStructureConstant_pos hb₀ hμ (gammaRatio_pos_of_mem_Ioo hb2)
    h₁₀ h₁Q h₂₀ h₂Q h₃₀ h₃Q hsum

/-- Strict positivity of `liouvilleThreePointPrefactor` for pairwise distinct insertion points. -/
theorem liouvilleThreePointPrefactor_pos {E : Type*} [NormedAddCommGroup E]
    (b α₁ α₂ α₃ : ℝ) {x₁ x₂ x₃ : E} (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃) :
    0 < liouvilleThreePointPrefactor b α₁ α₂ α₃ x₁ x₂ x₃ := by
  rw [liouvilleThreePointPrefactor_apply, inv_pos]
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr h₁₂) _)
      (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr h₁₃) _))
    (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr h₂₃) _)

/-- Strict positivity of `liouvilleThreePoint` for `0 < b < 1`, `0 < μ`, pairwise distinct
points, and vertex momenta in the interior Seiberg and convergence region. -/
theorem liouvilleThreePoint_pos_of_lt_one {E : Type*} [NormedAddCommGroup E]
    {b μ α₁ α₂ α₃ : ℝ} (hb₀ : 0 < b) (hb₁ : b < 1) (hμ : 0 < μ)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ < backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ < backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃)
    {x₁ x₂ x₃ : E} (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃) :
    0 < liouvilleThreePoint b μ α₁ α₂ α₃ x₁ x₂ x₃ := by
  rw [liouvilleThreePoint_apply]
  exact mul_pos
    (dozzStructureConstant_pos_of_lt_one hb₀ hb₁ hμ h₁₀ h₁Q h₂₀ h₂Q h₃₀ h₃Q hsum)
    (liouvilleThreePointPrefactor_pos b α₁ α₂ α₃ h₁₂ h₁₃ h₂₃)

/-- Invariance of `deriv (Real.upsilonB b) 0` under the duality `b ↦ b⁻¹`. -/
theorem deriv_upsilonB_inv_zero {b : ℝ} (hb : 0 < b) :
    deriv (Real.upsilonB b⁻¹) 0 = deriv (Real.upsilonB b) 0 := by
  rw [Real.deriv_upsilonB_zero (inv_pos.mpr hb), Real.deriv_upsilonB_zero hb,
    Real.doubleGamma_inv, Real.doubleGammaQ_inv]

/-- Invariance of `dozzUpsilonFactor` under the duality `b ↦ b⁻¹`. -/
theorem dozzUpsilonFactor_inv {b : ℝ} (hb : 0 < b) (α₁ α₂ α₃ : ℝ) :
    dozzUpsilonFactor b⁻¹ α₁ α₂ α₃ = dozzUpsilonFactor b α₁ α₂ α₃ := by
  simp only [dozzUpsilonFactor_apply, deriv_upsilonB_inv_zero hb, Real.upsilonB_inv,
    backgroundCharge_inv]

/-- Duality of `dozzPrefactor` under `b ↦ b⁻¹` and the Zamolodchikov dual cosmological constant
relation. -/
theorem dozzPrefactor_duality {b μ μDual : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hγ : 0 < gammaRatio (b ^ 2))
    (hdual :
      Real.pi * μDual * gammaRatio (b⁻¹ ^ 2) = (Real.pi * μ * gammaRatio (b ^ 2)) ^ (b⁻¹ ^ 2))
    (α₁ α₂ α₃ : ℝ) : dozzPrefactor b⁻¹ μDual α₁ α₂ α₃ = dozzPrefactor b μ α₁ α₂ α₃ := by
  have hb_ne : b ≠ 0 := hb.ne'
  have hbase₁ : 0 < Real.pi * μ * gammaRatio (b ^ 2) := mul_pos (mul_pos Real.pi_pos hμ) hγ
  have hbase₂ : 0 < b ^ (2 - 2 * b ^ 2) := Real.rpow_pos_of_pos hb _
  have hbase : 0 < Real.pi * μ * gammaRatio (b ^ 2) * b ^ (2 - 2 * b ^ 2) :=
    mul_pos hbase₁ hbase₂
  have hpow_b : b⁻¹ ^ (2 - 2 * b⁻¹ ^ 2) = (b ^ (2 - 2 * b ^ 2)) ^ (b⁻¹ ^ 2) := by
    rw [Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, ← Real.rpow_mul hb.le]
    congr 1; field_simp [hb_ne]; ring
  have hbase_dual : Real.pi * μDual * gammaRatio (b⁻¹ ^ 2) * b⁻¹ ^ (2 - 2 * b⁻¹ ^ 2) =
      (Real.pi * μ * gammaRatio (b ^ 2) * b ^ (2 - 2 * b ^ 2)) ^ (b⁻¹ ^ 2) := by
    rw [hdual, hpow_b, ← Real.mul_rpow hbase₁.le hbase₂.le]
  rw [dozzPrefactor_apply, dozzPrefactor_apply, hbase_dual, exponentS_inv hb_ne,
    ← Real.rpow_mul hbase.le]
  congr 1; field_simp [hb_ne]

/-- Self-duality of the DOZZ structure constant `C_b(α₁, α₂, α₃)` under `b ↦ b⁻¹` and the
Zamolodchikov dual cosmological constant relation. -/
theorem dozzStructureConstant_duality {b μ μDual : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hγ : 0 < gammaRatio (b ^ 2))
    (hdual :
      Real.pi * μDual * gammaRatio (b⁻¹ ^ 2) = (Real.pi * μ * gammaRatio (b ^ 2)) ^ (b⁻¹ ^ 2))
    (α₁ α₂ α₃ : ℝ) :
    dozzStructureConstant b⁻¹ μDual α₁ α₂ α₃ = dozzStructureConstant b μ α₁ α₂ α₃ := by
  rw [dozzStructureConstant_apply, dozzStructureConstant_apply,
    dozzPrefactor_duality hb hμ hγ hdual, dozzUpsilonFactor_inv hb]

private theorem dozzDenom_swap_left (b α₁ α₂ α₃ : ℝ) :
    Real.upsilonB b (α₂ + α₁ + α₃ - backgroundCharge b) * Real.upsilonB b (α₂ + α₁ - α₃) *
        Real.upsilonB b (α₁ + α₃ - α₂) * Real.upsilonB b (α₂ + α₃ - α₁) =
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  rw [show α₂ + α₁ + α₃ - backgroundCharge b = α₁ + α₂ + α₃ - backgroundCharge b by ring,
    show α₂ + α₁ - α₃ = α₁ + α₂ - α₃ by ring]
  ring

private theorem dozzDenom_swap_right (b α₁ α₂ α₃ : ℝ) :
    Real.upsilonB b (α₁ + α₃ + α₂ - backgroundCharge b) * Real.upsilonB b (α₁ + α₃ - α₂) *
        Real.upsilonB b (α₃ + α₂ - α₁) * Real.upsilonB b (α₁ + α₂ - α₃) =
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  rw [show α₁ + α₃ + α₂ - backgroundCharge b = α₁ + α₂ + α₃ - backgroundCharge b by ring,
    show α₃ + α₂ - α₁ = α₂ + α₃ - α₁ by ring]
  ring

/-- Vanishing of `dozzUpsilonFactor` when `α₁` saturates the Seiberg bound `α₁ = Q / 2` and the
DOZZ denominator is nonzero. -/
theorem dozzUpsilonFactor_eq_zero_of_eq_half_left {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hα₁ : α₁ = backgroundCharge b / 2)
    (hdenom :
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) ≠ 0) :
    dozzUpsilonFactor b α₁ α₂ α₃ = 0 := by
  apply mul_right_cancel₀ hdenom
  rw [dozzUpsilonFactor_apply, div_mul_cancel₀ _ hdenom, zero_mul, hα₁]
  have htwo : 2 * (backgroundCharge b / 2) = Real.doubleGammaQ b := by
    rw [backgroundCharge_apply]; ring
  rw [htwo, Real.upsilonB_Q hb, mul_zero, zero_mul, zero_mul]

/-- Vanishing of `dozzUpsilonFactor` when `α₂` saturates the Seiberg bound `α₂ = Q / 2` and the
DOZZ denominator is nonzero. -/
theorem dozzUpsilonFactor_eq_zero_of_eq_half_middle {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hα₂ : α₂ = backgroundCharge b / 2)
    (hdenom :
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) ≠ 0) :
    dozzUpsilonFactor b α₁ α₂ α₃ = 0 := by
  rw [← dozzUpsilonFactor_swap_left]
  exact dozzUpsilonFactor_eq_zero_of_eq_half_left hb hα₂ (by rwa [dozzDenom_swap_left])

/-- Vanishing of `dozzUpsilonFactor` when `α₃` saturates the Seiberg bound `α₃ = Q / 2` and the
DOZZ denominator is nonzero. -/
theorem dozzUpsilonFactor_eq_zero_of_eq_half_right {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hα₃ : α₃ = backgroundCharge b / 2)
    (hdenom :
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) ≠ 0) :
    dozzUpsilonFactor b α₁ α₂ α₃ = 0 := by
  rw [← dozzUpsilonFactor_swap_right]
  exact dozzUpsilonFactor_eq_zero_of_eq_half_middle hb hα₃ (by rwa [dozzDenom_swap_right])

/-- Vanishing of `dozzStructureConstant` with positive `dozzPrefactor` when `α₁ = Q / 2`,
`0 < b`, `0 < μ`, `0 < gammaRatio (b ^ 2)`, and the DOZZ denominator is nonzero. -/
theorem dozzStructureConstant_eq_zero_of_eq_half_left {b μ α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hγ : 0 < gammaRatio (b ^ 2)) (hα₁ : α₁ = backgroundCharge b / 2)
    (hdenom :
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) ≠ 0) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧ 0 < dozzPrefactor b μ α₁ α₂ α₃ := by
  refine ⟨?_, dozzPrefactor_pos hb hμ hγ α₁ α₂ α₃⟩
  rw [dozzStructureConstant_apply, dozzUpsilonFactor_eq_zero_of_eq_half_left hb hα₁ hdenom,
    mul_zero]

/-- Vanishing of `dozzStructureConstant` with positive `dozzPrefactor` when `α₂ = Q / 2`,
`0 < b`, `0 < μ`, `0 < gammaRatio (b ^ 2)`, and the DOZZ denominator is nonzero. -/
theorem dozzStructureConstant_eq_zero_of_eq_half_middle {b μ α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hγ : 0 < gammaRatio (b ^ 2)) (hα₂ : α₂ = backgroundCharge b / 2)
    (hdenom :
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) ≠ 0) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧ 0 < dozzPrefactor b μ α₁ α₂ α₃ := by
  rw [← dozzStructureConstant_swap_left, ← dozzPrefactor_swap_left]
  exact dozzStructureConstant_eq_zero_of_eq_half_left hb hμ hγ hα₂ (by rwa [dozzDenom_swap_left])

/-- Vanishing of `dozzStructureConstant` with positive `dozzPrefactor` when `α₃ = Q / 2`,
`0 < b`, `0 < μ`, `0 < gammaRatio (b ^ 2)`, and the DOZZ denominator is nonzero. -/
theorem dozzStructureConstant_eq_zero_of_eq_half_right {b μ α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hγ : 0 < gammaRatio (b ^ 2)) (hα₃ : α₃ = backgroundCharge b / 2)
    (hdenom :
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) ≠ 0) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧ 0 < dozzPrefactor b μ α₁ α₂ α₃ := by
  rw [← dozzStructureConstant_swap_right, ← dozzPrefactor_swap_right]
  exact dozzStructureConstant_eq_zero_of_eq_half_middle hb hμ hγ hα₃ (by rwa [dozzDenom_swap_right])

/-- Non-degenerate Seiberg boundary denominator strip membership: when `α₁ = Q / 2`,
`0 < α₂ < Q / 2`, `0 < α₃ < Q / 2`, and `Q < α₁ + α₂ + α₃`, all four denominator arguments of
`dozzUpsilonFactor` lie strictly in `(0, Q)`. -/
theorem dozzUpsilonFactor_denom_args_mem_Ioo_of_seiberg_left {b α₁ α₂ α₃ : ℝ}
    (hα₁ : α₁ = backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ < backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    α₁ + α₂ + α₃ - backgroundCharge b ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₁ + α₂ - α₃ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₂ + α₃ - α₁ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₁ + α₃ - α₂ ∈ Set.Ioo 0 (backgroundCharge b) := by
  subst hα₁
  refine ⟨⟨sub_pos.mpr hsum, by linarith only [h₂Q, h₃Q, h₂₀]⟩,
    ⟨by linarith only [h₂₀, h₃Q], by linarith only [h₂Q, h₃₀]⟩,
    ⟨by linarith only [hsum], by linarith only [h₂Q, h₃Q, h₂₀]⟩,
    ⟨by linarith only [h₃₀, h₂Q], by linarith only [h₃Q, h₂₀]⟩⟩

/-- Non-degenerate Seiberg boundary denominator positivity: when `α₁ = Q / 2`, `0 < α₂ < Q / 2`,
`0 < α₃ < Q / 2`, and `Q < α₁ + α₂ + α₃`, the four denominator `Real.upsilonB` factors in
`dozzUpsilonFactor` are strictly positive, so the Seiberg-bound zero is genuine. -/
theorem dozzUpsilonFactor_denom_pos_of_seiberg_left {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hα₁ : α₁ = backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ < backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
      Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  obtain ⟨hs, h₁₂, h₂₃, h₁₃⟩ :=
    dozzUpsilonFactor_denom_args_mem_Ioo_of_seiberg_left hα₁ h₂₀ h₂Q h₃₀ h₃Q hsum
  simp only [backgroundCharge_apply] at hs h₁₂ h₂₃ h₁₃ ⊢
  exact mul_pos (mul_pos (mul_pos (Real.upsilonB_pos_of_mem_Ioo hb hs)
    (Real.upsilonB_pos_of_mem_Ioo hb h₁₂)) (Real.upsilonB_pos_of_mem_Ioo hb h₂₃))
    (Real.upsilonB_pos_of_mem_Ioo hb h₁₃)

/-- Non-degenerate Seiberg boundary denominator positivity when `α₃ = Q / 2`, `0 < α₁ < Q / 2`,
`0 < α₂ < Q / 2`, and `Q < α₁ + α₂ + α₃`. -/
theorem dozzUpsilonFactor_denom_pos_of_seiberg_right {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ < backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ < backgroundCharge b / 2)
    (hα₃ : α₃ = backgroundCharge b / 2) (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
      Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_left hb hα₃ h₁₀ h₁Q h₂₀ h₂Q
    (by linarith only [hsum])
  have hrew : Real.upsilonB b (α₃ + α₁ + α₂ - backgroundCharge b) *
        Real.upsilonB b (α₃ + α₁ - α₂) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₃ + α₂ - α₁) =
      Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
    rw [show α₃ + α₁ + α₂ - backgroundCharge b = α₁ + α₂ + α₃ - backgroundCharge b by ring,
      show α₃ + α₁ - α₂ = α₁ + α₃ - α₂ by ring, show α₃ + α₂ - α₁ = α₂ + α₃ - α₁ by ring]
    ring
  rwa [hrew] at hpos

/-- Generalized Seiberg boundary denominator strip membership allowing non-strict saturation
`α₂ ≤ Q / 2` and `α₃ ≤ Q / 2` alongside `α₁ = Q / 2`, `0 < α₂`, `0 < α₃`, and
`Q < α₁ + α₂ + α₃`. -/
theorem dozzUpsilonFactor_denom_args_mem_Ioo_of_seiberg_le_left {b α₁ α₂ α₃ : ℝ}
    (hα₁ : α₁ = backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    α₁ + α₂ + α₃ - backgroundCharge b ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₁ + α₂ - α₃ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₂ + α₃ - α₁ ∈ Set.Ioo 0 (backgroundCharge b) ∧
      α₁ + α₃ - α₂ ∈ Set.Ioo 0 (backgroundCharge b) := by
  subst hα₁
  refine ⟨⟨sub_pos.mpr hsum, by linarith only [h₂₀, h₂Q, h₃Q]⟩,
    ⟨by linarith only [h₂₀, h₃Q], by linarith only [h₂Q, h₃₀]⟩,
    ⟨by linarith only [hsum], by linarith only [h₂₀, h₂Q, h₃Q]⟩,
    ⟨by linarith only [h₃₀, h₂Q], by linarith only [h₃Q, h₂₀]⟩⟩

/-- Generalized Seiberg boundary denominator positivity when `α₁ = Q / 2`, `0 < α₂ ≤ Q / 2`,
`0 < α₃ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`. -/
theorem dozzUpsilonFactor_denom_pos_of_seiberg_le_left {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hα₁ : α₁ = backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
      Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  obtain ⟨hs, h₁₂, h₂₃, h₁₃⟩ :=
    dozzUpsilonFactor_denom_args_mem_Ioo_of_seiberg_le_left hα₁ h₂₀ h₂Q h₃₀ h₃Q hsum
  simp only [backgroundCharge_apply] at hs h₁₂ h₂₃ h₁₃ ⊢
  exact mul_pos (mul_pos (mul_pos (Real.upsilonB_pos_of_mem_Ioo hb hs)
    (Real.upsilonB_pos_of_mem_Ioo hb h₁₂)) (Real.upsilonB_pos_of_mem_Ioo hb h₂₃))
    (Real.upsilonB_pos_of_mem_Ioo hb h₁₃)

/-- Generalized Seiberg boundary denominator positivity when `α₂ = Q / 2`, `0 < α₁ ≤ Q / 2`,
`0 < α₃ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`. -/
theorem dozzUpsilonFactor_denom_pos_of_seiberg_le_middle {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (hα₂ : α₂ = backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
      Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_left hb hα₂ h₁₀ h₁Q h₃₀ h₃Q
    (by linarith only [hsum])
  rwa [dozzDenom_swap_left] at hpos

/-- Generalized Seiberg boundary denominator positivity when `α₃ = Q / 2`, `0 < α₁ ≤ Q / 2`,
`0 < α₂ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`. -/
theorem dozzUpsilonFactor_denom_pos_of_seiberg_le_right {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (hα₃ : α₃ = backgroundCharge b / 2) (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
      Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_middle hb h₁₀ h₁Q hα₃ h₂₀ h₂Q
    (by linarith only [hsum])
  rwa [dozzDenom_swap_right] at hpos

/-- Genuine Seiberg-boundary vanishing of `dozzUpsilonFactor` when `α₁ = Q / 2`, `0 < α₂ ≤ Q / 2`,
`0 < α₃ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`, together with strict positivity of the denominator. -/
theorem dozzUpsilonFactor_eq_zero_of_seiberg_left {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hα₁ : α₁ = backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzUpsilonFactor b α₁ α₂ α₃ = 0 ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_left hb hα₁ h₂₀ h₂Q h₃₀ h₃Q hsum
  exact ⟨dozzUpsilonFactor_eq_zero_of_eq_half_left hb hα₁ hpos.ne', hpos⟩

/-- Genuine Seiberg-boundary vanishing of `dozzUpsilonFactor` when `α₂ = Q / 2`, `0 < α₁ ≤ Q / 2`,
`0 < α₃ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`, together with strict positivity of the denominator. -/
theorem dozzUpsilonFactor_eq_zero_of_seiberg_middle {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (hα₂ : α₂ = backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzUpsilonFactor b α₁ α₂ α₃ = 0 ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_middle hb h₁₀ h₁Q hα₂ h₃₀ h₃Q hsum
  exact ⟨dozzUpsilonFactor_eq_zero_of_eq_half_middle hb hα₂ hpos.ne', hpos⟩

/-- Genuine Seiberg-boundary vanishing of `dozzUpsilonFactor` when `α₃ = Q / 2`, `0 < α₁ ≤ Q / 2`,
`0 < α₂ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`, together with strict positivity of the denominator. -/
theorem dozzUpsilonFactor_eq_zero_of_seiberg_right {b α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (hα₃ : α₃ = backgroundCharge b / 2) (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzUpsilonFactor b α₁ α₂ α₃ = 0 ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_right hb h₁₀ h₁Q h₂₀ h₂Q hα₃ hsum
  exact ⟨dozzUpsilonFactor_eq_zero_of_eq_half_right hb hα₃ hpos.ne', hpos⟩

/-- Genuine Seiberg-boundary vanishing of `dozzStructureConstant` with positive `dozzPrefactor`
and denominator when `α₁ = Q / 2`, `0 < α₂ ≤ Q / 2`, `0 < α₃ ≤ Q / 2`, `Q < α₁ + α₂ + α₃`,
`0 < b`, `0 < μ`, and `0 < gammaRatio (b ^ 2)`. -/
theorem dozzStructureConstant_eq_zero_of_seiberg_left {b μ α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hγ : 0 < gammaRatio (b ^ 2))
    (hα₁ : α₁ = backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧
      0 < dozzPrefactor b μ α₁ α₂ α₃ ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_left hb hα₁ h₂₀ h₂Q h₃₀ h₃Q hsum
  have hsc := dozzStructureConstant_eq_zero_of_eq_half_left hb hμ hγ hα₁ hpos.ne'
  exact ⟨hsc.1, hsc.2, hpos⟩

/-- Genuine Seiberg-boundary vanishing of `dozzStructureConstant` with positive `dozzPrefactor`
and denominator when `α₂ = Q / 2`, `0 < α₁ ≤ Q / 2`, `0 < α₃ ≤ Q / 2`, `Q < α₁ + α₂ + α₃`,
`0 < b`, `0 < μ`, and `0 < gammaRatio (b ^ 2)`. -/
theorem dozzStructureConstant_eq_zero_of_seiberg_middle {b μ α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hγ : 0 < gammaRatio (b ^ 2))
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (hα₂ : α₂ = backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧
      0 < dozzPrefactor b μ α₁ α₂ α₃ ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_middle hb h₁₀ h₁Q hα₂ h₃₀ h₃Q hsum
  have hsc := dozzStructureConstant_eq_zero_of_eq_half_middle hb hμ hγ hα₂ hpos.ne'
  exact ⟨hsc.1, hsc.2, hpos⟩

/-- Genuine Seiberg-boundary vanishing of `dozzStructureConstant` with positive `dozzPrefactor`
and denominator when `α₃ = Q / 2`, `0 < α₁ ≤ Q / 2`, `0 < α₂ ≤ Q / 2`, `Q < α₁ + α₂ + α₃`,
`0 < b`, `0 < μ`, and `0 < gammaRatio (b ^ 2)`. -/
theorem dozzStructureConstant_eq_zero_of_seiberg_right {b μ α₁ α₂ α₃ : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hγ : 0 < gammaRatio (b ^ 2))
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (hα₃ : α₃ = backgroundCharge b / 2) (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧
      0 < dozzPrefactor b μ α₁ α₂ α₃ ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hpos := dozzUpsilonFactor_denom_pos_of_seiberg_le_right hb h₁₀ h₁Q h₂₀ h₂Q hα₃ hsum
  have hsc := dozzStructureConstant_eq_zero_of_eq_half_right hb hμ hγ hα₃ hpos.ne'
  exact ⟨hsc.1, hsc.2, hpos⟩

/-- Genuine Seiberg-boundary vanishing of `dozzStructureConstant` with positive `dozzPrefactor`
and denominator for `0 < b < 1` and `0 < μ` when `α₁ = Q / 2`, `0 < α₂ ≤ Q / 2`,
`0 < α₃ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`. -/
theorem dozzStructureConstant_eq_zero_of_seiberg_lt_one_left {b μ α₁ α₂ α₃ : ℝ} (hb₀ : 0 < b)
    (hb₁ : b < 1) (hμ : 0 < μ)
    (hα₁ : α₁ = backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧
      0 < dozzPrefactor b μ α₁ α₂ α₃ ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hb2 : b ^ 2 ∈ Set.Ioo 0 1 := ⟨sq_pos_of_pos hb₀, by nlinarith⟩
  exact dozzStructureConstant_eq_zero_of_seiberg_left hb₀ hμ (gammaRatio_pos_of_mem_Ioo hb2)
    hα₁ h₂₀ h₂Q h₃₀ h₃Q hsum

/-- Genuine Seiberg-boundary vanishing of `dozzStructureConstant` with positive `dozzPrefactor`
and denominator for `0 < b < 1` and `0 < μ` when `α₂ = Q / 2`, `0 < α₁ ≤ Q / 2`,
`0 < α₃ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`. -/
theorem dozzStructureConstant_eq_zero_of_seiberg_lt_one_middle {b μ α₁ α₂ α₃ : ℝ} (hb₀ : 0 < b)
    (hb₁ : b < 1) (hμ : 0 < μ)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (hα₂ : α₂ = backgroundCharge b / 2)
    (h₃₀ : 0 < α₃) (h₃Q : α₃ ≤ backgroundCharge b / 2)
    (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧
      0 < dozzPrefactor b μ α₁ α₂ α₃ ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hb2 : b ^ 2 ∈ Set.Ioo 0 1 := ⟨sq_pos_of_pos hb₀, by nlinarith⟩
  exact dozzStructureConstant_eq_zero_of_seiberg_middle hb₀ hμ (gammaRatio_pos_of_mem_Ioo hb2)
    h₁₀ h₁Q hα₂ h₃₀ h₃Q hsum

/-- Genuine Seiberg-boundary vanishing of `dozzStructureConstant` with positive `dozzPrefactor`
and denominator for `0 < b < 1` and `0 < μ` when `α₃ = Q / 2`, `0 < α₁ ≤ Q / 2`,
`0 < α₂ ≤ Q / 2`, and `Q < α₁ + α₂ + α₃`. -/
theorem dozzStructureConstant_eq_zero_of_seiberg_lt_one_right {b μ α₁ α₂ α₃ : ℝ} (hb₀ : 0 < b)
    (hb₁ : b < 1) (hμ : 0 < μ)
    (h₁₀ : 0 < α₁) (h₁Q : α₁ ≤ backgroundCharge b / 2)
    (h₂₀ : 0 < α₂) (h₂Q : α₂ ≤ backgroundCharge b / 2)
    (hα₃ : α₃ = backgroundCharge b / 2) (hsum : backgroundCharge b < α₁ + α₂ + α₃) :
    dozzStructureConstant b μ α₁ α₂ α₃ = 0 ∧
      0 < dozzPrefactor b μ α₁ α₂ α₃ ∧
      0 < Real.upsilonB b (α₁ + α₂ + α₃ - backgroundCharge b) * Real.upsilonB b (α₁ + α₂ - α₃) *
        Real.upsilonB b (α₂ + α₃ - α₁) * Real.upsilonB b (α₁ + α₃ - α₂) := by
  have hb2 : b ^ 2 ∈ Set.Ioo 0 1 := ⟨sq_pos_of_pos hb₀, by nlinarith⟩
  exact dozzStructureConstant_eq_zero_of_seiberg_right hb₀ hμ (gammaRatio_pos_of_mem_Ioo hb2)
    h₁₀ h₁Q h₂₀ h₂Q hα₃ hsum

end StructuralTheorems

section NonVacuity

/-- Non-vacuity witness at the self-dual point `b = 1`: `Q = 2`, `c_L = 25`,
`deriv (Real.upsilonB 1) 0 = 1`, and strict positivity of
`dozzUpsilonFactor 1 (3 / 4) (3 / 4) (3 / 4)`. -/
theorem nonVacuity_selfDual_one :
    backgroundCharge 1 = 2 ∧
      centralCharge 1 = 25 ∧
      deriv (Real.upsilonB 1) 0 = 1 ∧
      0 < dozzUpsilonFactor 1 (3 / 4) (3 / 4) (3 / 4) := by
  have hlt : (3 : ℝ) / 4 < backgroundCharge 1 / 2 := by rw [backgroundCharge_one]; norm_num
  have hsum : backgroundCharge 1 < 3 / 4 + 3 / 4 + 3 / 4 := by
    rw [backgroundCharge_one]; norm_num
  exact ⟨backgroundCharge_one, centralCharge_one, Real.deriv_upsilonB_one_zero,
    dozzUpsilonFactor_pos zero_lt_one (by norm_num) hlt (by norm_num) hlt (by norm_num) hlt hsum⟩

/-- Non-vacuity witness at an interior point `(b, μ, α₁, α₂, α₃) = (1 / 2, 1, 1, 1, 1)`:
`0 < dozzStructureConstant (1 / 2) 1 1 1 1`. -/
theorem nonVacuity_interior_half : 0 < dozzStructureConstant (1 / 2) 1 1 1 1 := by
  have hQ : backgroundCharge (1 / 2) = 5 / 2 := by rw [backgroundCharge_eq_add_inv]; norm_num
  refine dozzStructureConstant_pos_of_lt_one (by norm_num) (by norm_num) one_pos
    one_pos (by rw [hQ]; norm_num) one_pos (by rw [hQ]; norm_num)
    one_pos (by rw [hQ]; norm_num) (by rw [hQ]; norm_num)

/-- Non-vacuity witness at the Seiberg boundary point
`(b, μ, α₁, α₂, α₃) = (1 / 2, 1, 1, 1, 5 / 4)`: the DOZZ Upsilon factor and structure constant
vanish genuinely with a strictly positive denominator. -/
theorem nonVacuity_seibergBoundary_half :
    dozzUpsilonFactor (1 / 2) 1 1 (5 / 4) = 0 ∧
      dozzStructureConstant (1 / 2) 1 1 1 (5 / 4) = 0 ∧
      0 < Real.upsilonB (1 / 2) (1 + 1 + 5 / 4 - backgroundCharge (1 / 2)) *
        Real.upsilonB (1 / 2) (1 + 1 - 5 / 4) *
        Real.upsilonB (1 / 2) (1 + 5 / 4 - 1) *
        Real.upsilonB (1 / 2) (1 + 5 / 4 - 1) := by
  have hb₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hb₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hQ : backgroundCharge (1 / 2) = 5 / 2 := by rw [backgroundCharge_eq_add_inv]; norm_num
  have hsat : (5 : ℝ) / 4 = backgroundCharge (1 / 2) / 2 := by rw [hQ]; norm_num
  have hup := dozzUpsilonFactor_eq_zero_of_seiberg_right hb₀ one_pos (by rw [hQ]; norm_num)
    one_pos (by rw [hQ]; norm_num) hsat (by rw [hQ]; norm_num)
  have hsc := dozzStructureConstant_eq_zero_of_seiberg_lt_one_right hb₀ hb₁ one_pos one_pos
    (by rw [hQ]; norm_num) one_pos (by rw [hQ]; norm_num) hsat (by rw [hQ]; norm_num)
  exact ⟨hup.1, hsc.1, hsc.2.2⟩

/-- Non-vacuity witness where all three couplings simultaneously saturate the Seiberg bound at
`(b, μ, α₁, α₂, α₃) = (1 / 2, 1, 5 / 4, 5 / 4, 5 / 4)`: `5 / 4 = Q / 2`, the DOZZ Upsilon
factor and structure constant vanish, and both `dozzPrefactor` and the DOZZ denominator are
strictly positive. -/
theorem nonVacuity_seibergBoundary_all_half :
    (5 : ℝ) / 4 = backgroundCharge (1 / 2) / 2 ∧
      dozzUpsilonFactor (1 / 2) (5 / 4) (5 / 4) (5 / 4) = 0 ∧
      dozzStructureConstant (1 / 2) 1 (5 / 4) (5 / 4) (5 / 4) = 0 ∧
      0 < dozzPrefactor (1 / 2) 1 (5 / 4) (5 / 4) (5 / 4) ∧
      0 < Real.upsilonB (1 / 2) (5 / 4 + 5 / 4 + 5 / 4 - backgroundCharge (1 / 2)) *
        Real.upsilonB (1 / 2) (5 / 4 + 5 / 4 - 5 / 4) *
        Real.upsilonB (1 / 2) (5 / 4 + 5 / 4 - 5 / 4) *
        Real.upsilonB (1 / 2) (5 / 4 + 5 / 4 - 5 / 4) := by
  have hb₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hb₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hQ : backgroundCharge (1 / 2) = 5 / 2 := by rw [backgroundCharge_eq_add_inv]; norm_num
  have hsat : (5 : ℝ) / 4 = backgroundCharge (1 / 2) / 2 := by rw [hQ]; norm_num
  have hup := dozzUpsilonFactor_eq_zero_of_seiberg_left hb₀ hsat (by norm_num) hsat.le
    (by norm_num) hsat.le (by rw [hQ]; norm_num)
  have hsc := dozzStructureConstant_eq_zero_of_seiberg_lt_one_left hb₀ hb₁ one_pos hsat
    (by norm_num) hsat.le (by norm_num) hsat.le (by rw [hQ]; norm_num)
  exact ⟨hsat, hup.1, hsc.1, hsc.2.1, hsc.2.2⟩

end NonVacuity

end Papers.arxiv_2601_14453

