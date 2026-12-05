module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.HilbertBernstein
public import Papers.arxiv_2605_09717.Framework

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularity Conditions, Effective Dimension, and Hilbert-Space Concentration Bounds

Formalization of Section 2.3 preliminaries (index functions, operator monotonicity, Hölder source
condition `(A5)`, effective dimension `𝒩(λ)`), Appendix B (`‖L_H‖ = ‖L_{L2}‖ ≤ κ²`), Lemma 2.2
(`lem 1`), and Lemma 2.3 (`lem 2`) under Settings `(S1)` and `(S2)` of Gilles Germain,
*The general regularisation scheme applied to conditional density estimation*
(`arXiv:2605.09717v1`, `paper_CDE.tex`), under standard Lean
axioms:

1. **Regularity definitions and effective dimension (Section 2.3, Remark 2.5)**:
   `IsIndexFunction`, `IsOperatorMonotoneOn`, `HasHolderSourceCond`, and `effectiveDimension`
   with unfolding APIs, power index functions `t ^ r`, identity operator monotonicity,
   inner-product Loewner-order characterization, nonnegativity, and finite-dimensional trace
   formula.
2. **Integral-operator compactness, self-adjointness, and norm identity (Appendix B)**:
   `integralOp_compact_selfAdjoint_opNorm_eq` bundling compactness and self-adjointness of `L_H`
   and `L_{L2}`, `‖L_H‖ = ‖L_{L2}‖ ≤ κ²`, and `‖I_k f‖ = ‖CFC.sqrt L_H f‖`.
3. **Right-hand-side concentration (Lemma 2.2 / `lem 1`)**: `empRHS_concentration` and
   `empRHS_concentration_half` giving `1 - η` (with `log (2 / η)`) and `1 - η / 2` (with
   `log (4 / η)`) high-probability bounds on `‖b̂ - b‖_H`.
4. **Empirical covariance concentration (Lemma 2.3 / `lem 2`)**: `empCov_concentration_S1`,
   `empCov_concentration_S1_half`, `empCov_concentration_S2`, and `empCov_concentration_S2_half`
   giving operator-norm concentration bounds for `L̂ - L_H` under Settings `(S1)` and `(S2)`.

## Main declarations

* `Papers.arxiv_2605_09717.IsIndexFunction`,
  `Papers.arxiv_2605_09717.isIndexFunction_iff`,
  `Papers.arxiv_2605_09717.isIndexFunction_rpow`.
* `Papers.arxiv_2605_09717.IsOperatorMonotoneOn`,
  `Papers.arxiv_2605_09717.isOperatorMonotoneOn_iff`,
  `Papers.arxiv_2605_09717.isOperatorMonotoneOn_id`,
  `Papers.arxiv_2605_09717.loewner_le_iff_inner_sub_nonpos`.
* `Papers.arxiv_2605_09717.HasHolderSourceCond`,
  `Papers.arxiv_2605_09717.hasHolderSourceCond_iff`.
* `Papers.arxiv_2605_09717.effectiveDimension`,
  `Papers.arxiv_2605_09717.effectiveDimension_def`,
  `Papers.arxiv_2605_09717.effectiveDimension_nonneg`,
  `Papers.arxiv_2605_09717.effectiveDimension_eq_trace`,
  `Papers.arxiv_2605_09717.effectiveDimension_eq_trace_left`.
* `Papers.arxiv_2605_09717.integralOp_compact_selfAdjoint_opNorm_eq`.
* `Papers.arxiv_2605_09717.empRHS_concentration`,
  `Papers.arxiv_2605_09717.empRHS_concentration_half`.
* `Papers.arxiv_2605_09717.empCov_concentration_S1`,
  `Papers.arxiv_2605_09717.empCov_concentration_S1_half`,
  `Papers.arxiv_2605_09717.empCov_concentration_S2`,
  `Papers.arxiv_2605_09717.empCov_concentration_S2_half`.

## Source correspondence

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Section 2.3 (lines 669–761: `(A5)`, `𝒩(λ)`) and
  Appendix B (lines 1309–1315, 1355–1428).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace lp

/-! ### 1. Regularity Definitions and Effective Dimension (Section 2.3) -/

section RegularityAndEffectiveDim

/-- An **index function** on `[0, T]` (`paper_CDE.tex`, Section 2.3): `φ : ℝ → ℝ` is continuous
and strictly increasing on `Set.Icc 0 T` with `φ 0 = 0`. -/
def IsIndexFunction (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc 0 T) ∧ StrictMonoOn φ (Set.Icc 0 T) ∧ φ 0 = 0

/-- Unfolding equivalence for `IsIndexFunction`. -/
@[simp, grind =]
theorem isIndexFunction_iff (T : ℝ) (φ : ℝ → ℝ) :
    IsIndexFunction T φ ↔
      ContinuousOn φ (Set.Icc 0 T) ∧ StrictMonoOn φ (Set.Icc 0 T) ∧ φ 0 = 0 :=
  Iff.rfl

/-- Every positive power `t ↦ t ^ r` (`0 < r`) is an index function on `[0, T]` (`0 < T`). -/
theorem isIndexFunction_rpow {T r : ℝ} (_hT : 0 < T) (hr : 0 < r) :
    IsIndexFunction T (fun t : ℝ ↦ t ^ r) := by
  refine ⟨?_, ?_, Real.zero_rpow hr.ne'⟩
  · exact continuousOn_id.rpow_const fun x _ ↦ Or.inr hr.le
  · intro x hx y hy hxy
    exact Real.rpow_lt_rpow hx.1 hxy hr

/-- **Operator monotonicity** on `[0, T]` (`paper_CDE.tex`, Section 2.3): `φ : ℝ → ℝ` is operator
monotone on `[0, T]` over `H` if `cfc φ U ≤ cfc φ V` whenever `U, V : H →L[ℝ] H` are self-adjoint
with `spectrum ℝ U ⊆ Set.Icc 0 T`, `spectrum ℝ V ⊆ Set.Icc 0 T`, and `U ≤ V`. -/
def IsOperatorMonotoneOn (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ U V : H →L[ℝ] H,
    IsSelfAdjoint U → IsSelfAdjoint V →
    spectrum ℝ U ⊆ Set.Icc 0 T → spectrum ℝ V ⊆ Set.Icc 0 T →
    U ≤ V → cfc φ U ≤ cfc φ V

/-- Unfolding equivalence for `IsOperatorMonotoneOn`. -/
@[simp, grind =]
theorem isOperatorMonotoneOn_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : ℝ) (φ : ℝ → ℝ) :
    IsOperatorMonotoneOn H T φ ↔
      ∀ U V : H →L[ℝ] H,
        IsSelfAdjoint U → IsSelfAdjoint V →
        spectrum ℝ U ⊆ Set.Icc 0 T → spectrum ℝ V ⊆ Set.Icc 0 T →
        U ≤ V → cfc φ U ≤ cfc φ V :=
  Iff.rfl

/-- The identity function `id : ℝ → ℝ` is operator monotone on `[0, T]`. -/
theorem isOperatorMonotoneOn_id (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : ℝ) : IsOperatorMonotoneOn H T id := by
  intro U V hU hV _ _ hUV
  rwa [cfc_id ℝ U hU, cfc_id ℝ V hV]

/-- Equivalence between Lean's Loewner order `U ≤ V` on self-adjoint bounded operators and the
paper's quadratic-form condition `∀ h : H, ⟪(U - V) h, h⟫_ℝ ≤ 0`. -/
theorem loewner_le_iff_inner_sub_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {U V : H →L[ℝ] H} (hU : IsSelfAdjoint U) (hV : IsSelfAdjoint V) :
    U ≤ V ↔ ∀ h : H, ⟪(U - V) h, h⟫_ℝ ≤ 0 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff',
    and_iff_right (hV.sub hU)]
  constructor
  · intro h h_vec
    have hnn := h h_vec
    rw [sub_apply, inner_sub_left] at hnn ⊢
    linarith
  · intro h h_vec
    have hnp := h h_vec
    rw [sub_apply, inner_sub_left] at hnp ⊢
    linarith

/-- **Hölder source condition `(A5)`** (`paper_CDE.tex`, Section 2.3): `fH : H` satisfies a Hölder
source condition of order `r > 0` with respect to `L : H →L[ℝ] H` when `fH = (L ^ r) u` for some
`u : H`. -/
def HasHolderSourceCond {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] H) (r : ℝ) (fH : H) : Prop :=
  0 < r ∧ ∃ u : H, fH = (L ^ r) u

/-- Unfolding equivalence for `HasHolderSourceCond`. -/
@[simp, grind =]
theorem hasHolderSourceCond_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] H) (r : ℝ) (fH : H) :
    HasHolderSourceCond L r fH ↔ 0 < r ∧ ∃ u : H, fH = (L ^ r) u :=
  Iff.rfl

/-- **Effective dimension** `𝒩(λ) = Tr((L + λ I)⁻¹ L)` (`paper_CDE.tex`, Remark 2.5), defined
for a positive bounded operator `L : H →L[ℝ] H` and `lam > 0` via the nuclear
approximation-number gauge `ContinuousLinearMap.effectiveDim`. -/
def effectiveDimension {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] H) (hL : L.IsPositive) {lam : ℝ} (hlam : 0 < lam) : ℝ :=
  ContinuousLinearMap.effectiveDim L hL hlam

/-- Unfolding formula for `effectiveDimension`. -/
theorem effectiveDimension_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] H) (hL : L.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    effectiveDimension L hL hlam = ContinuousLinearMap.effectiveDim L hL hlam := by
  rfl

/-- Effective dimension is nonnegative. -/
theorem effectiveDimension_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (L : H →L[ℝ] H) (hL : L.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ effectiveDimension L hL hlam := by
  rw [effectiveDimension_def]
  exact ContinuousLinearMap.effectiveDim_nonneg L hL hlam

/-- On a finite-dimensional real Hilbert space, `effectiveDimension L hL hlam` equals the
linear-algebraic trace `LinearMap.trace ℝ H (L ∘ (L + lam • 1)⁻¹)`. -/
theorem effectiveDimension_eq_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] (L : H →L[ℝ] H) (hL : L.IsPositive) {lam : ℝ}
    (hlam : 0 < lam) :
    effectiveDimension L hL hlam =
      LinearMap.trace ℝ H
        ((L.comp (ContinuousLinearMap.posAddSmulEquiv L hL hlam).symm.toContinuousLinearMap :
            H →L[ℝ] H) :
          H →ₗ[ℝ] H) := by
  rw [effectiveDimension_def]
  exact ContinuousLinearMap.effectiveDim_eq_trace L hL hlam

/-- Commuted finite-dimensional trace identity `effectiveDimension L hL hlam =`
`LinearMap.trace ℝ H ((L + lam • 1)⁻¹ ∘ L)`, matching the paper's `Tr((L_k + λ I)⁻¹ L_k)`. -/
theorem effectiveDimension_eq_trace_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (L : H →L[ℝ] H) (hL : L.IsPositive) {lam : ℝ} (hlam : 0 < lam) :
    effectiveDimension L hL hlam =
      LinearMap.trace ℝ H
        (((ContinuousLinearMap.posAddSmulEquiv L hL hlam).symm.toContinuousLinearMap.comp L :
            H →L[ℝ] H) :
          H →ₗ[ℝ] H) := by
  rw [effectiveDimension_eq_trace L hL hlam,
    ContinuousLinearMap.comp_posAddSmulEquiv_symm_comm L hL hlam]

end RegularityAndEffectiveDim

/-! ### 2. Appendix B Integral-Operator Package (`‖L_H‖ = ‖L_{L2}‖ ≤ κ²`) -/

section AppendixB

/-- **Appendix B (`paper_CDE.tex`, lines 1309–1315)**: on a separable Borel scalar RKHS `H` with
bounded diagonal kernel `scalarKernel H z z ≤ κ ^ 2` (`0 ≤ κ`) and `AEMeasurable` kernel feature
map `scalarKerVec H`, the integral operators `L_H = integralOpH H μZ hκ hbound hmeas` and
`L_{L2} = integralOpL2 H μZ hκ hbound hmeas` are compact and self-adjoint with
`‖L_H‖ = ‖L_{L2}‖ ≤ κ ^ 2`, and `‖I_k f‖ = ‖CFC.sqrt L_H f‖` for all `f : H`. -/
theorem integralOp_compact_selfAdjoint_opNorm_eq {𝒵 H : Type*} [MeasurableSpace 𝒵]
    {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : AEMeasurable (RKHS.scalarKerVec H) μZ)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ) :
    IsCompactOperator (RKHS.integralOpH H μZ hκ hbound hmeas) ∧
      IsCompactOperator (RKHS.integralOpL2 H μZ hκ hbound hmeas) ∧
      IsSelfAdjoint (RKHS.integralOpH H μZ hκ hbound hmeas) ∧
      IsSelfAdjoint (RKHS.integralOpL2 H μZ hκ hbound hmeas) ∧
      ‖RKHS.integralOpH H μZ hκ hbound hmeas‖ = ‖RKHS.integralOpL2 H μZ hκ hbound hmeas‖ ∧
      ‖RKHS.integralOpH H μZ hκ hbound hmeas‖ ≤ κ ^ 2 ∧
      ∀ f : H,
        ‖RKHS.inclusionL2 H μZ hκ hbound hmeas f‖ =
          ‖CFC.sqrt (RKHS.integralOpH H μZ hκ hbound hmeas) f‖ :=
  ⟨RKHS.isCompactOperator_integralOpH hκ hbound hker hmeas,
    RKHS.isCompactOperator_integralOpL2 hκ hbound hmeas,
    RKHS.isSelfAdjoint_integralOpH hκ hbound hmeas,
    RKHS.isSelfAdjoint_integralOpL2 hκ hbound hmeas,
    RKHS.opNorm_integralOpH_eq_opNorm_integralOpL2 hκ hbound hmeas,
    RKHS.opNorm_integralOpH_le hκ hbound hmeas,
    fun f ↦ (RKHS.norm_cfcSqrt_integralOpH_apply hκ hbound hmeas f).symm⟩

end AppendixB

/-! ### 3. Right-Hand-Side Concentration (Lemma 2.2 / `lem 1`) -/

section EmpRHSConcentration

/-- **Lemma 2.2 (`paper_CDE.tex`, Lemma `lem 1`, `log (2 / η)` bound)**: under Assumption `(A4)`
(`‖ℓ v‖ ≤ C`), for an i.i.d. sample `V : Fin n → Ω → 𝒱` (`n ≥ 1`) with common law `μV` and
every `η ∈ (0, 1)`, `‖empRHS ℓ (fun i ↦ V i ω) - popRHS ℓ μV‖ ≤ (6 * C / √n) * log (2 / η)`
holds with probability at least `1 - η`. -/
theorem empRHS_concentration {Ω 𝒱 H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace 𝒱] {μV : Measure 𝒱}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {ℓ : 𝒱 → H} (hℓ_meas : Measurable ℓ) {C : ℝ} (hC : 0 ≤ C) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    {n : ℕ} (hn : 0 < n) {V : Fin n → Ω → 𝒱}
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, P.map (V i) = μV) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η ≤ P.real {ω |
      ‖empRHS ℓ (fun i ↦ V i ω) - popRHS ℓ μV‖ ≤
        (6 * C / Real.sqrt n) * Real.log (2 / η)} := by
  let ξ : Fin n → Ω → H := fun i ω ↦ ℓ (V i ω)
  have hξ_indep : iIndepFun ξ P := hV_indep.comp (fun _ ↦ ℓ) (fun _ ↦ hℓ_meas)
  have hξ_meas : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (hℓ_meas.comp (hV_meas i)).aemeasurable
  have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = popRHS ℓ μV := fun i ↦ by
    dsimp only [ξ]
    have hmap := integral_map (hV_meas i).aemeasurable hℓ_meas.aestronglyMeasurable (μ := P)
    rw [hV_law i] at hmap
    exact hmap.symm.trans (popRHS_def ℓ μV).symm
  have hξ_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ hℓ_bound (V i ω)
  simpa only [ξ, empRHS_def] using
    hξ_indep.measureReal_norm_average_sub_mean_le_log_two_ge hn hξ_meas hξ_mean hC hξ_bound
      hη₀ hη₁

/-- **Lemma 2.2 (`paper_CDE.tex`, Lemma `lem 1`, `log (4 / η)` half-tail bound)**: under the
hypotheses of `empRHS_concentration`,
`‖empRHS ℓ (fun i ↦ V i ω) - popRHS ℓ μV‖ ≤ (6 * C / √n) * log (4 / η)` holds with probability
at least `1 - η / 2`. -/
theorem empRHS_concentration_half {Ω 𝒱 H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace 𝒱] {μV : Measure 𝒱}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {ℓ : 𝒱 → H} (hℓ_meas : Measurable ℓ) {C : ℝ} (hC : 0 ≤ C) (hℓ_bound : ∀ v : 𝒱, ‖ℓ v‖ ≤ C)
    {n : ℕ} (hn : 0 < n) {V : Fin n → Ω → 𝒱}
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, P.map (V i) = μV) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η / 2 ≤ P.real {ω |
      ‖empRHS ℓ (fun i ↦ V i ω) - popRHS ℓ μV‖ ≤
        (6 * C / Real.sqrt n) * Real.log (4 / η)} := by
  let ξ : Fin n → Ω → H := fun i ω ↦ ℓ (V i ω)
  have hξ_indep : iIndepFun ξ P := hV_indep.comp (fun _ ↦ ℓ) (fun _ ↦ hℓ_meas)
  have hξ_meas : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (hℓ_meas.comp (hV_meas i)).aemeasurable
  have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = popRHS ℓ μV := fun i ↦ by
    dsimp only [ξ]
    have hmap := integral_map (hV_meas i).aemeasurable hℓ_meas.aestronglyMeasurable (μ := P)
    rw [hV_law i] at hmap
    exact hmap.symm.trans (popRHS_def ℓ μV).symm
  have hξ_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ C := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ hℓ_bound (V i ω)
  simpa only [ξ, empRHS_def] using
    hξ_indep.measureReal_norm_average_sub_mean_le_log_four_ge hn hξ_meas hξ_mean hC hξ_bound
      hη₀ hη₁

end EmpRHSConcentration

/-! ### 4. Empirical Covariance Concentration (Lemma 2.3 / `lem 2`) -/

section EmpCovConcentration

/-- **Lemma 2.3, Setting `(S1)` (`paper_CDE.tex`, Lemma `lem 2`, `log (2 / η)` bound)**: on a
separable Borel scalar RKHS `H` with `scalarKernel H z z ≤ κ ^ 2` (`0 ≤ κ`), for an i.i.d. sample
`Z : Fin nZ → Ω → 𝒵` (`nZ ≥ 1`) with common law `μZ` and every `η ∈ (0, 1)`,
`‖empiricalCovOp H (fun i ↦ Z i ω) - integralOpH H μZ hκ hbound hmeas‖ ≤`
`(6 * κ ^ 2 / √nZ) * log (2 / η)` with probability at least `1 - η`. -/
theorem empCov_concentration_S1 {Ω 𝒵 H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒵] {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    {nZ : ℕ} (hnZ : 0 < nZ) {Z : Fin nZ → Ω → 𝒵}
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, P.map (Z i) = μZ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η ≤ P.real {ω |
      ‖RKHS.empiricalCovOp H (fun i ↦ Z i ω) -
        RKHS.integralOpH H μZ hκ hbound hmeas‖ ≤
        (6 * κ ^ 2 / Real.sqrt nZ) * Real.log (2 / η)} := by
  obtain ⟨ι, _, b, _, _, _, _, _, _⟩ :=
    RKHS.exists_separable_hilbertBasis_column_repr hκ hbound hker.aemeasurable hmeas
  have hcol_meas : Measurable (RKHS.rankOneKerCols b) := by
    have heq : RKHS.rankOneKerCols b = (RKHS.rankOneCols b) ∘ (RKHS.scalarKerVec H) :=
      funext fun z ↦ RKHS.rankOneKerCols_def b z
    rw [heq]
    exact (RKHS.continuous_rankOneCols b).measurable.comp hker
  let ξ : Fin nZ → Ω → ℓ²(ι, H) := fun i ω ↦ RKHS.rankOneKerCols b (Z i ω)
  have hξ_indep : iIndepFun ξ P :=
    hZ_indep.comp (fun _ ↦ RKHS.rankOneKerCols b) (fun _ ↦ hcol_meas)
  have hξ_meas : ∀ i, AEMeasurable (ξ i) P :=
    fun i ↦ (hcol_meas.comp (hZ_meas i)).aemeasurable
  have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = ∫ z, RKHS.rankOneKerCols b z ∂μZ := fun i ↦ by
    dsimp only [ξ]
    have hmap := integral_map (hZ_meas i).aemeasurable hcol_meas.aestronglyMeasurable (μ := P)
    rw [hZ_law i] at hmap
    exact hmap.symm
  have hξ_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ κ ^ 2 := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ RKHS.norm_rankOneKerCols_le b hbound (Z i ω)
  have hconc := hξ_indep.measureReal_norm_average_sub_mean_le_log_two_ge hnZ hξ_meas hξ_mean
    (sq_nonneg κ) hξ_bound hη₀ hη₁
  refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
  exact (RKHS.opNorm_empiricalCovOp_sub_integralOpH_le b hκ hbound hker.aemeasurable hmeas
    (fun i ↦ Z i ω)).trans hω

/-- **Lemma 2.3, Setting `(S1)` (`paper_CDE.tex`, Lemma `lem 2`, `log (4 / η)` half-tail bound)**:
under the hypotheses of `empCov_concentration_S1`,
`‖empiricalCovOp H (fun i ↦ Z i ω) - integralOpH H μZ hκ hbound hmeas‖ ≤`
`(6 * κ ^ 2 / √nZ) * log (4 / η)` holds with probability at least `1 - η / 2`. -/
theorem empCov_concentration_S1_half {Ω 𝒵 H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒵] {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ)
    {nZ : ℕ} (hnZ : 0 < nZ) {Z : Fin nZ → Ω → 𝒵}
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, P.map (Z i) = μZ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η / 2 ≤ P.real {ω |
      ‖RKHS.empiricalCovOp H (fun i ↦ Z i ω) -
        RKHS.integralOpH H μZ hκ hbound hmeas‖ ≤
        (6 * κ ^ 2 / Real.sqrt nZ) * Real.log (4 / η)} := by
  obtain ⟨ι, _, b, _, _, _, _, _, _⟩ :=
    RKHS.exists_separable_hilbertBasis_column_repr hκ hbound hker.aemeasurable hmeas
  have hcol_meas : Measurable (RKHS.rankOneKerCols b) := by
    have heq : RKHS.rankOneKerCols b = (RKHS.rankOneCols b) ∘ (RKHS.scalarKerVec H) :=
      funext fun z ↦ RKHS.rankOneKerCols_def b z
    rw [heq]
    exact (RKHS.continuous_rankOneCols b).measurable.comp hker
  let ξ : Fin nZ → Ω → ℓ²(ι, H) := fun i ω ↦ RKHS.rankOneKerCols b (Z i ω)
  have hξ_indep : iIndepFun ξ P :=
    hZ_indep.comp (fun _ ↦ RKHS.rankOneKerCols b) (fun _ ↦ hcol_meas)
  have hξ_meas : ∀ i, AEMeasurable (ξ i) P :=
    fun i ↦ (hcol_meas.comp (hZ_meas i)).aemeasurable
  have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = ∫ z, RKHS.rankOneKerCols b z ∂μZ := fun i ↦ by
    dsimp only [ξ]
    have hmap := integral_map (hZ_meas i).aemeasurable hcol_meas.aestronglyMeasurable (μ := P)
    rw [hZ_law i] at hmap
    exact hmap.symm
  have hξ_bound : ∀ i, ∀ᵐ ω ∂P, ‖ξ i ω‖ ≤ κ ^ 2 := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ RKHS.norm_rankOneKerCols_le b hbound (Z i ω)
  have hconc := hξ_indep.measureReal_norm_average_sub_mean_le_log_four_ge hnZ hξ_meas hξ_mean
    (sq_nonneg κ) hξ_bound hη₀ hη₁
  refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
  exact (RKHS.opNorm_empiricalCovOp_sub_integralOpH_le b hκ hbound hker.aemeasurable hmeas
    (fun i ↦ Z i ω)).trans hω

/-- **Lemma 2.3, Setting `(S2)` (`paper_CDE.tex`, Lemma `lem 2`, `1 - η / 2` half-tail bound)**:
for mutually independent i.i.d. samples `X : Fin n → Ω → 𝒳` (`n ≥ 1`, law `μX`) and
`U : Fin nU → Ω → 𝒰` (`nU ≥ 1`, law `μU`), the flattened product-grid empirical covariance
operator satisfies
`‖empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) -`
`  integralOpH H (μX.prod μU) hκ hbound hmeas‖ ≤`
`(6 * κ ^ 2 / √n + 6 * κ ^ 2 / √nU) * log (4 / η)`
with probability at least `1 - η / 2`. -/
theorem empCov_concentration_S2_half {Ω 𝒳 𝒰 H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳} [IsProbabilityMeasure μX]
    [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z) (μX.prod μU))
    {n nU : ℕ} (hn : 0 < n) (hnU : 0 < nU)
    {X : Fin n → Ω → 𝒳} {U : Fin nU → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU_indep : iIndepFun U P) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η / 2 ≤ P.real {ω |
      ‖RKHS.empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) -
        RKHS.integralOpH H (μX.prod μU) hκ hbound hmeas‖ ≤
        (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt nU) * Real.log (4 / η)} := by
  obtain ⟨ι, _, b, _, _, _, _, _, hcol_repr⟩ :=
    RKHS.exists_separable_hilbertBasis_column_repr hκ hbound hker.aemeasurable hmeas
  let Φ : 𝒳 → 𝒰 → ℓ²(ι, H) := fun x u ↦ RKHS.rankOneKerCols b (x, u)
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have heq : Function.uncurry Φ = (RKHS.rankOneCols b) ∘ (RKHS.scalarKerVec H) := by
      funext ⟨x, u⟩
      exact RKHS.rankOneKerCols_def b (x, u)
    rw [heq]
    exact (RKHS.continuous_rankOneCols b).measurable.comp hker
  have hΦ_bound : ∀ x u, ‖Φ x u‖ ≤ κ ^ 2 :=
    fun x u ↦ RKHS.norm_rankOneKerCols_le b hbound (x, u)
  have hconc := measureReal_norm_productGridAverage_sub_mean_le_ge_half hΦ_meas (sq_nonneg κ)
    hΦ_bound hn hnU hX_meas hU_meas hX_indep hX_law hU_indep hU_law hXU_indep hη₀ hη₁
  refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
  have h_emp :
      RKHS.empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) =
        b.columnOperator (((n * nU : ℕ) : ℝ)⁻¹ •
          ∑ i : Fin n, ∑ j : Fin nU, Φ (X i ω) (U j ω)) := by
    rw [empiricalCovOp_productGridSample, Nat.cast_mul, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (RKHS.columnOperator_rankOneKerCols b (X i ω, U j ω)).symm
  have h_le :
      ‖RKHS.empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) -
        RKHS.integralOpH H (μX.prod μU) hκ hbound hmeas‖ ≤
        ‖(((n * nU : ℕ) : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin nU, Φ (X i ω) (U j ω)) -
          ∫ p : 𝒳 × 𝒰, Φ p.1 p.2 ∂(μX.prod μU)‖ := by
    rw [h_emp, ← hcol_repr, ← map_sub]
    exact b.norm_columnOperator_apply_le _
  exact h_le.trans hω

/-- **Lemma 2.3, Setting `(S2)` (`paper_CDE.tex`, Lemma `lem 2`, `1 - η` bound)**: under the
hypotheses of `empCov_concentration_S2_half`,
`‖empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) -`
`  integralOpH H (μX.prod μU) hκ hbound hmeas‖ ≤`
`(6 * κ ^ 2 / √n + 6 * κ ^ 2 / √nU) * log (4 / η)`
with probability at least `1 - η`. -/
theorem empCov_concentration_S2 {Ω 𝒳 𝒰 H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {μX : Measure 𝒳} [IsProbabilityMeasure μX]
    [MeasurableSpace 𝒰] {μU : Measure 𝒰} [IsProbabilityMeasure μU]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (𝒳 × 𝒰) ℝ]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒳 × 𝒰, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hker : Measurable (RKHS.scalarKerVec H))
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒳 × 𝒰 ↦ f z) (μX.prod μU))
    {n nU : ℕ} (hn : 0 < n) (hnU : 0 < nU)
    {X : Fin n → Ω → 𝒳} {U : Fin nU → Ω → 𝒰}
    (hX_meas : ∀ i, Measurable (X i)) (hU_meas : ∀ j, Measurable (U j))
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, P.map (X i) = μX)
    (hU_indep : iIndepFun U P) (hU_law : ∀ j, P.map (U j) = μU)
    (hXU_indep : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ U j ω) P)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    1 - η ≤ P.real {ω |
      ‖RKHS.empiricalCovOp H (productGridSample (fun i ↦ X i ω) (fun j ↦ U j ω)) -
        RKHS.integralOpH H (μX.prod μU) hκ hbound hmeas‖ ≤
        (6 * κ ^ 2 / Real.sqrt n + 6 * κ ^ 2 / Real.sqrt nU) * Real.log (4 / η)} := by
  have h_half := empCov_concentration_S2_half hκ hbound hker hmeas hn hnU hX_meas hU_meas
    hX_indep hX_law hU_indep hU_law hXU_indep hη₀ hη₁
  linarith

end EmpCovConcentration

end Papers.arxiv_2605_09717
