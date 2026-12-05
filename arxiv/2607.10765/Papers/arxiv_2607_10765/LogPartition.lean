module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_10765.Defs
public import Papers.arxiv_2607_10765.LeeYangZeroFree
public import Papers.arxiv_2607_10765.SuzukiFisher

import PaperLib.Analysis.Complex.BorelCaratheodory
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2607_10765.HolderMoments
import Papers.arxiv_2607_10765.OperatorNorms
import Papers.arxiv_2607_10765.PauliAlgebra
import Papers.arxiv_2607_10765.TrotterBounds
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Holomorphic Polydisc Logarithm, Reflection Identities, and Log-Partition Bounds

This module formalizes the canonical holomorphic polydisc logarithm, the sign-flip reflection
identities for the Trotterized two-point correlator (`lem:log_derivative`), the correlator
log-difference reduction (`lem:correlator_reduction`), and the Borel-Carathéodory modulus bound on
`log Z_ε(y)` (`lem:logZ_modulus`) for Chaithanya Rayudu and Jun Takahashi, *"Spectral gap of
Lee-Yang Hamiltonians"* (`arXiv:2607.10765v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10765.polydiscLog`, `polydiscLog_zero`, `exp_polydiscLog`,
  `differentiableOn_polydiscLog`, `polydiscLog_mul`, `polydiscLog_eq_of_dependsOn`: canonical
  holomorphic logarithm along radial segments in the open unit polydisc `openPolydisc ι`.
* `Papers.arxiv_2607_10765.equivMatVar`, `trotterLogPartFn`,
  `differentiableOn_trotterPartFn_pair`, `exp_trotterLogPartFn`, `trotterLogPartFn_zero`,
  `differentiableOn_trotterLogPartFn`: specialization of `polydiscLog` to `trotterPartFn`.
* `Papers.arxiv_2607_10765.yStar`, `yStarVec`, `fieldStepOp_eq_smul_diagLayerOp`,
  `fieldStepOp_mul_pauliZProd_eq`, `trotterPartFn_yStarVec_eq`, `trotterCorr_eq_trotterPartFn`:
  representation of `f_{S,ε}(k)` via sign-flip reflections at `y⋆` (`lem:log_derivative`).
* `Papers.arxiv_2607_10765.trotterCorrLogDiff`, `trotterCorr_eq_mul_exp_sub_one`,
  `norm_trotterCorr_le_two_mul_logDiff`: correlator reduction through `u_k`
  (`lem:correlator_reduction`; see also `norm_trotterCorr_le` in `HolderMoments`).
* `Papers.arxiv_2607_10765.norm_trotterLogPartFn_le`: uniform modulus bound
  `‖trotterLogPartFn sys ε M y‖ ≤ 16 C_* / (ε h)` for `‖y i m‖ ≤ exp(-ε h / 2)`
  (`lem:logZ_modulus`).

## Source correspondence

* `lem:log_derivative` (`main.tex:125-146`): `trotterPartFn_yStarVec_eq`,
  `trotterPartFn_reflectionMask_yStarVec_eq`, `trotterPartFn_reflectionMask_two_yStarVec_eq`,
  `trotterCorr_eq_trotterPartFn`.
* `lem:correlator_reduction` (`main.tex:150-164`): `trotterCorrLogDiff`,
  `trotterCorr_eq_mul_exp_sub_one`, `norm_trotterCorr_le_two_mul_logDiff`.
* `lem:logZ_modulus` (`main.tex:199-213`): `norm_trotterLogPartFn_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology intervalIntegral

namespace Papers.arxiv_2607_10765

/-! ### Part 1: Canonical Holomorphic Polydisc Logarithm -/

section PolydiscLog

/-- Canonical branch of `log F` on the open unit polydisc `openPolydisc ι`, defined by radial
integration from `0`: `Complex.log (F 0) + ∫ t in 0..1, deriv (s ↦ F (s • y)) t / F (t • y)`. -/
noncomputable def polydiscLog {ι : Type*} (F : (ι → ℂ) → ℂ) (y : ι → ℂ) : ℂ :=
  Complex.log (F 0) +
    ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ ↦ F ((s : ℂ) • y)) t / F ((t : ℂ) • y)

/-- Definitional unfolding of `polydiscLog`. -/
theorem polydiscLog_def {ι : Type*} (F : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    polydiscLog F y = Complex.log (F 0) +
      ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ ↦ F ((s : ℂ) • y)) t / F ((t : ℂ) • y) := by
  rw [polydiscLog]

/-- At the origin `y = 0`, `polydiscLog F 0 = Complex.log (F 0)`. -/
theorem polydiscLog_zero {ι : Type*} (F : (ι → ℂ) → ℂ) :
    polydiscLog F 0 = Complex.log (F 0) := by
  rw [polydiscLog_def]
  have h0 : ∀ t : ℝ, deriv (fun s : ℝ ↦ F ((s : ℂ) • (0 : ι → ℂ))) t /
      F ((t : ℂ) • (0 : ι → ℂ)) = 0 := by
    intro t
    simp only [smul_zero, deriv_const', zero_div]
  simp_rw [h0]
  simp

private def radialSet {ι : Type*} (y : ι → ℂ) : Set ℝ :=
  {t : ℝ | (t : ℂ) • y ∈ openPolydisc ι}

private lemma mem_radialSet_iff {ι : Type*} {y : ι → ℂ} {t : ℝ} :
    t ∈ radialSet y ↔ (t : ℂ) • y ∈ openPolydisc ι :=
  Iff.rfl

private lemma zero_mem_radialSet {ι : Type*} (y : ι → ℂ) : (0 : ℝ) ∈ radialSet y := by
  rw [mem_radialSet_iff, Complex.ofReal_zero, zero_smul]
  exact zero_mem_openPolydisc ι

private lemma smul_mem_openPolydisc {ι : Type*} {y : ι → ℂ} (hy : y ∈ openPolydisc ι)
    {t : ℝ} (ht : |t| ≤ 1) : (t : ℂ) • y ∈ openPolydisc ι := by
  rw [mem_openPolydisc] at hy ⊢
  intro i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (hy i)

private lemma icc_subset_radialSet {ι : Type*} {y : ι → ℂ} (hy : y ∈ openPolydisc ι) :
    Set.Icc (0 : ℝ) 1 ⊆ radialSet y := fun t ht ↦
  smul_mem_openPolydisc hy (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)

private lemma one_mem_radialSet {ι : Type*} {y : ι → ℂ} (hy : y ∈ openPolydisc ι) :
    (1 : ℝ) ∈ radialSet y :=
  icc_subset_radialSet hy ⟨zero_le_one, le_rfl⟩

private lemma isOpen_radialSet {ι : Type*} [Finite ι] (y : ι → ℂ) :
    IsOpen (radialSet y) := by
  have hcont : Continuous fun t : ℝ ↦ (t : ℂ) • y :=
    Complex.continuous_ofReal.smul continuous_const
  exact (isOpen_openPolydisc ι).preimage hcont

private lemma convex_radialSet {ι : Type*} (y : ι → ℂ) : Convex ℝ (radialSet y) := by
  intro s hs t ht a b ha hb hab
  rw [mem_radialSet_iff, mem_openPolydisc] at hs ht ⊢
  intro i
  have hsmul : ((a * s + b * t : ℝ) : ℂ) • y =
      (a : ℂ) • ((s : ℂ) • y) + (b : ℂ) • ((t : ℂ) • y) := by
    ext j
    simp [add_mul, mul_assoc]
  simp only [smul_eq_mul]
  rw [hsmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa [norm_smul] using ht i
  · have h1 : a * ‖((s : ℂ) • y) i‖ < a * 1 := mul_lt_mul_of_pos_left (hs i) ha_pos
    have h2 : b * ‖((t : ℂ) • y) i‖ ≤ b * 1 := mul_le_mul_of_nonneg_left (ht i).le hb
    calc
      ‖(a : ℂ) * ((s : ℂ) • y) i + (b : ℂ) * ((t : ℂ) • y) i‖
          ≤ ‖(a : ℂ) * ((s : ℂ) • y) i‖ + ‖(b : ℂ) * ((t : ℂ) • y) i‖ := norm_add_le _ _
      _ = a * ‖((s : ℂ) • y) i‖ + b * ‖((t : ℂ) • y) i‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
              abs_of_nonneg hb]
      _ < a * 1 + b * 1 := add_lt_add_of_lt_of_le h1 h2
      _ = 1 := by linarith

private lemma hasDerivAt_real_smul {ι : Type*} [Finite ι] (y : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) • y) y t := by
  let : Fintype ι := Fintype.ofFinite ι
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
    (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const y

private lemma hasDerivAt_radialSlice {ι : Type*} [Finite ι] {F : (ι → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openPolydisc ι)) {y : ι → ℂ} {t : ℝ}
    (ht : t ∈ radialSet y) :
    HasDerivAt (fun s : ℝ ↦ F ((s : ℂ) • y)) (fderiv ℂ F ((t : ℂ) • y) y) t := by
  let : Fintype ι := Fintype.ofFinite ι
  have hF_at : DifferentiableAt ℂ F ((t : ℂ) • y) :=
    hF_diff.differentiableAt ((isOpen_openPolydisc ι).mem_nhds ht)
  exact (hF_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hasDerivAt_real_smul y t)

private lemma deriv_radialSlice_eq {ι : Type*} [Finite ι] {F : (ι → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openPolydisc ι)) {y : ι → ℂ} {t : ℝ}
    (ht : t ∈ radialSet y) :
    deriv (fun s : ℝ ↦ F ((s : ℂ) • y)) t = fderiv ℂ F ((t : ℂ) • y) y :=
  (hasDerivAt_radialSlice hF_diff ht).deriv

/-- Exponentiation recovers `F`: `Complex.exp (polydiscLog F y) = F y` on `openPolydisc ι`. -/
theorem exp_polydiscLog {ι : Type*} [Finite ι] {F : (ι → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openPolydisc ι))
    (hF_nz : ∀ y ∈ openPolydisc ι, F y ≠ 0)
    {y : ι → ℂ} (hy : y ∈ openPolydisc ι) :
    Complex.exp (polydiscLog F y) = F y := by
  let : Fintype ι := Fintype.ofFinite ι
  have hF_ana : AnalyticOnNhd ℂ F (openPolydisc ι) :=
    hF_diff.analyticOnNhd_of_finiteDimensional (isOpen_openPolydisc ι)
  let g : ℝ → ℂ := fun t ↦ deriv (fun s : ℝ ↦ F ((s : ℂ) • y)) t / F ((t : ℂ) • y)
  have hg_eq : Set.EqOn g (fun t ↦ fderiv ℂ F ((t : ℂ) • y) y / F ((t : ℂ) • y))
      (radialSet y) := fun t ht ↦ by
    dsimp only [g]
    rw [deriv_radialSlice_eq hF_diff ht]
  have hcont_smul : Continuous fun t : ℝ ↦ (t : ℂ) • y :=
    Complex.continuous_ofReal.smul continuous_const
  have hg_cont : ContinuousOn g (radialSet y) := by
    refine ContinuousOn.congr ?_ hg_eq
    have hnum : ContinuousOn (fun t : ℝ ↦ fderiv ℂ F ((t : ℂ) • y) y) (radialSet y) :=
      ((hF_ana.fderiv.continuousOn).comp hcont_smul.continuousOn fun t ht ↦ ht).clm_apply
        continuousOn_const
    have hden : ContinuousOn (fun t : ℝ ↦ F ((t : ℂ) • y)) (radialSet y) :=
      hF_diff.continuousOn.comp hcont_smul.continuousOn fun t ht ↦ ht
    exact hnum.div hden fun t ht ↦ hF_nz _ ht
  let J : ℝ → ℂ := fun u ↦ Complex.log (F 0) + ∫ t in (0 : ℝ)..u, g t
  have hJ_deriv : ∀ u ∈ radialSet y, HasDerivAt J (g u) u := by
    intro u hu
    have huIcc : Set.uIcc (0 : ℝ) u ⊆ radialSet y :=
      (convex_radialSet y).ordConnected.uIcc_subset (zero_mem_radialSet y) hu
    have hint : IntervalIntegrable g MeasureTheory.volume 0 u :=
      (hg_cont.mono huIcc).intervalIntegrable
    have hca : ContinuousAt g u := hg_cont.continuousAt ((isOpen_radialSet y).mem_nhds hu)
    simpa [J] using (intervalIntegral.integral_hasDerivAt_right hint
      (hg_cont.stronglyMeasurableAtFilter (isOpen_radialSet y) u hu) hca).const_add
      (Complex.log (F 0))
  let Φ : ℝ → ℂ := fun u ↦ F ((u : ℂ) • y) * Complex.exp (-J u)
  have hΦ_deriv : ∀ u ∈ radialSet y, HasDerivAt Φ 0 u := by
    intro u hu
    have h1 := hasDerivAt_radialSlice hF_diff hu
    have h2 := ((hJ_deriv u hu).neg).cexp
    have hzero : fderiv ℂ F ((u : ℂ) • y) y * Complex.exp (-J u) +
        F ((u : ℂ) • y) * (Complex.exp (-J u) * -g u) = 0 := by
      have hgu : g u = fderiv ℂ F ((u : ℂ) • y) y / F ((u : ℂ) • y) := hg_eq hu
      have hFu : F ((u : ℂ) • y) ≠ 0 := hF_nz _ hu
      rw [hgu]
      field_simp [hFu]
      ring
    convert h1.mul h2 using 1
    exact hzero.symm
  have hΦ_diff : DifferentiableOn ℝ Φ (radialSet y) :=
    fun u hu ↦ (hΦ_deriv u hu).differentiableAt.differentiableWithinAt
  have hΦ_eq_zero : Set.EqOn (deriv Φ) 0 (radialSet y) :=
    fun u hu ↦ (hΦ_deriv u hu).deriv
  have hconst : Φ 1 = Φ 0 :=
    (isOpen_radialSet y).is_const_of_deriv_eq_zero (convex_radialSet y).isPreconnected
      hΦ_diff hΦ_eq_zero (one_mem_radialSet hy) (zero_mem_radialSet y)
  have hΦ0 : Φ 0 = 1 := by
    have hF0 : F 0 ≠ 0 := hF_nz 0 (zero_mem_openPolydisc ι)
    simp only [Φ, J, Complex.ofReal_zero, zero_smul, intervalIntegral.integral_same, add_zero,
      Complex.exp_neg, Complex.exp_log hF0, mul_inv_cancel₀ hF0]
  have hΦ1 : Φ 1 = F y * Complex.exp (-polydiscLog F y) := by
    simp [Φ, J, polydiscLog_def, g]
  rw [hΦ1, hΦ0, Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at hconst
  exact hconst.symm

private lemma continuousOn_smul_pair {ι : Type*} :
    ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ (p.2 : ℂ) • p.1)
      (openPolydisc ι ×ˢ Set.uIcc (0 : ℝ) 1) :=
  ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_fst).continuousOn

private lemma mapsTo_smul_pair {ι : Type*} :
    Set.MapsTo (fun p : (ι → ℂ) × ℝ ↦ (p.2 : ℂ) • p.1)
      (openPolydisc ι ×ˢ Set.uIcc (0 : ℝ) 1) (openPolydisc ι) := by
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact icc_subset_radialSet hy ht

private lemma hasFDerivAt_radialIntegrand {ι : Type*} [Finite ι] {F : (ι → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openPolydisc ι))
    (hF_nz : ∀ y ∈ openPolydisc ι, F y ≠ 0) {y : ι → ℂ} (hy : y ∈ openPolydisc ι)
    {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    let DF := fderiv ℂ F ((t : ℂ) • y)
    let D2F := fderiv ℂ (fderiv ℂ F) ((t : ℂ) • y)
    let L_t : (ι → ℂ) →L[ℂ] (ι → ℂ) := (t : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)
    let N' : (ι → ℂ) →L[ℂ] ℂ :=
      DF.comp (ContinuousLinearMap.id ℂ (ι → ℂ)) + (D2F.comp L_t).flip y
    let D' : (ι → ℂ) →L[ℂ] ℂ := DF.comp L_t
    HasFDerivAt (fun y' : ι → ℂ ↦ fderiv ℂ F ((t : ℂ) • y') y' * (F ((t : ℂ) • y'))⁻¹)
      ((F ((t : ℂ) • y))⁻¹ • N' +
        (fderiv ℂ F ((t : ℂ) • y) y) • ((-(F ((t : ℂ) • y) ^ 2)⁻¹) • D')) y := by
  intro DF D2F L_t N' D'
  let : Fintype ι := Fintype.ofFinite ι
  have hF_ana : AnalyticOnNhd ℂ F (openPolydisc ι) :=
    hF_diff.analyticOnNhd_of_finiteDimensional (isOpen_openPolydisc ι)
  have hty : (t : ℂ) • y ∈ openPolydisc ι :=
    mapsTo_smul_pair (⟨hy, ht⟩ : (y, t) ∈ openPolydisc ι ×ˢ Set.uIcc (0 : ℝ) 1)
  have hsmul : HasFDerivAt (fun y' : ι → ℂ ↦ (t : ℂ) • y') L_t y :=
    (hasFDerivAt_id y).const_smul (t : ℂ)
  have hF_at : HasFDerivAt F DF ((t : ℂ) • y) :=
    (hF_diff.differentiableAt ((isOpen_openPolydisc ι).mem_nhds hty)).hasFDerivAt
  have hDF_at : HasFDerivAt (fderiv ℂ F) D2F ((t : ℂ) • y) :=
    (hF_ana.fderiv.differentiableOn.differentiableAt
      ((isOpen_openPolydisc ι).mem_nhds hty)).hasFDerivAt
  have hN : HasFDerivAt (fun y' : ι → ℂ ↦ fderiv ℂ F ((t : ℂ) • y') y') N' y :=
    (hDF_at.comp y hsmul).clm_apply (hasFDerivAt_id y)
  have hD : HasFDerivAt (fun y' : ι → ℂ ↦ F ((t : ℂ) • y')) D' y := hF_at.comp y hsmul
  have hDinv_raw : HasFDerivAt (fun y' : ι → ℂ ↦ (F ((t : ℂ) • y'))⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(F ((t : ℂ) • y) ^ 2)⁻¹)).comp D') y :=
    (hasFDerivAt_inv (hF_nz _ hty)).comp y hD
  have hDinv : HasFDerivAt (fun y' : ι → ℂ ↦ (F ((t : ℂ) • y'))⁻¹)
      ((-(F ((t : ℂ) • y) ^ 2)⁻¹) • D') y := by
    convert hDinv_raw using 1
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  convert hN.mul hDinv using 1
  rw [add_comm]

/-- `polydiscLog F` is complex differentiable on `openPolydisc ι`. -/
theorem differentiableOn_polydiscLog {ι : Type*} [Finite ι] {F : (ι → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (openPolydisc ι))
    (hF_nz : ∀ y ∈ openPolydisc ι, F y ≠ 0) :
    DifferentiableOn ℂ (polydiscLog F) (openPolydisc ι) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hF_ana : AnalyticOnNhd ℂ F (openPolydisc ι) :=
    hF_diff.analyticOnNhd_of_finiteDimensional (isOpen_openPolydisc ι)
  let G₁ : (ι → ℂ) → ℝ → ℂ :=
    fun y t ↦ fderiv ℂ F ((t : ℂ) • y) y * (F ((t : ℂ) • y))⁻¹
  let S := openPolydisc ι ×ˢ Set.uIcc (0 : ℝ) 1
  have hS_maps : Set.MapsTo (fun p : (ι → ℂ) × ℝ ↦ (p.2 : ℂ) • p.1) S (openPolydisc ι) :=
    mapsTo_smul_pair
  have hS_smul : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ (p.2 : ℂ) • p.1) S :=
    continuousOn_smul_pair
  have hDF_cont : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ fderiv ℂ F ((p.2 : ℂ) • p.1)) S :=
    hF_ana.fderiv.continuousOn.comp hS_smul hS_maps
  have hD2F_cont :
      ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ fderiv ℂ (fderiv ℂ F) ((p.2 : ℂ) • p.1)) S :=
    hF_ana.fderiv.fderiv.continuousOn.comp hS_smul hS_maps
  have hF_cont : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ F ((p.2 : ℂ) • p.1)) S :=
    hF_diff.continuousOn.comp hS_smul hS_maps
  have hN_cont : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ fderiv ℂ F ((p.2 : ℂ) • p.1) p.1) S :=
    hDF_cont.clm_apply continuousOn_fst
  have hF_inv_cont : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ (F ((p.2 : ℂ) • p.1))⁻¹) S :=
    hF_cont.inv₀ fun p hp ↦ hF_nz _ (hS_maps hp)
  have hF₁ : ContinuousOn G₁.uncurry S := by
    change ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ G₁ p.1 p.2) S
    exact hN_cont.mul hF_inv_cont
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      DifferentiableOn ℂ (fun y ↦ G₁ y t) (openPolydisc ι) := fun t ht y hy ↦
    (hasFDerivAt_radialIntegrand hF_diff hF_nz hy ht).differentiableAt.differentiableWithinAt
  let L_fun : (ι → ℂ) × ℝ → (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    fun p ↦ (p.2 : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)
  have hL_cont : ContinuousOn L_fun S :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul continuousOn_const
  let G₁' : (ι → ℂ) × ℝ → (ι → ℂ) →L[ℂ] ℂ := fun p ↦
    (F ((p.2 : ℂ) • p.1))⁻¹ •
        ((fderiv ℂ F ((p.2 : ℂ) • p.1)).comp (ContinuousLinearMap.id ℂ (ι → ℂ)) +
          ((fderiv ℂ (fderiv ℂ F) ((p.2 : ℂ) • p.1)).comp (L_fun p)).flip p.1) +
      (fderiv ℂ F ((p.2 : ℂ) • p.1) p.1) •
        ((-(F ((p.2 : ℂ) • p.1) ^ 2)⁻¹) • ((fderiv ℂ F ((p.2 : ℂ) • p.1)).comp (L_fun p)))
  have hG₁'_cont : ContinuousOn G₁' S := by
    have hcomp_D2 : ContinuousOn
        (fun p : (ι → ℂ) × ℝ ↦ (fderiv ℂ (fderiv ℂ F) ((p.2 : ℂ) • p.1)).comp (L_fun p)) S :=
      hD2F_cont.clm_comp hL_cont
    have hflip : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦
        ((fderiv ℂ (fderiv ℂ F) ((p.2 : ℂ) • p.1)).comp (L_fun p)).flip p.1) S :=
      ((ContinuousLinearMap.flipₗᵢ ℂ (ι → ℂ) (ι → ℂ) ℂ).continuous.continuousOn.comp
        hcomp_D2 (Set.mapsTo_univ _ _)).clm_apply continuousOn_fst
    have hN'_cont : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦
        (fderiv ℂ F ((p.2 : ℂ) • p.1)).comp (ContinuousLinearMap.id ℂ (ι → ℂ)) +
          ((fderiv ℂ (fderiv ℂ F) ((p.2 : ℂ) • p.1)).comp (L_fun p)).flip p.1) S :=
      (hDF_cont.clm_comp continuousOn_const).add hflip
    have hD'_cont : ContinuousOn
        (fun p : (ι → ℂ) × ℝ ↦ (fderiv ℂ F ((p.2 : ℂ) • p.1)).comp (L_fun p)) S :=
      hDF_cont.clm_comp hL_cont
    have hinv2 : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ -(F ((p.2 : ℂ) • p.1) ^ 2)⁻¹) S :=
      ((hF_cont.pow 2).inv₀ fun p hp ↦ pow_ne_zero 2 (hF_nz _ (hS_maps hp))).neg
    exact (hF_inv_cont.smul hN'_cont).add (hN_cont.smul (hinv2.smul hD'_cont))
  have hF₃ : ContinuousOn (fun p : (ι → ℂ) × ℝ ↦ fderiv ℂ (fun y ↦ G₁ y p.2) p.1) S := by
    refine hG₁'_cont.congr fun p hp ↦ ?_
    exact (hasFDerivAt_radialIntegrand hF_diff hF_nz hp.1 hp.2).fderiv
  intro y₀ hy₀
  have hint_diff :
      DifferentiableAt ℂ (fun y ↦ Complex.log (F 0) + ∫ t in (0 : ℝ)..1, G₁ y t) y₀ :=
    ((intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ)
      ((isOpen_openPolydisc ι).mem_nhds hy₀) hF₁ hF₂ hF₃).differentiableAt).const_add _
  have heq : polydiscLog F =ᶠ[𝓝 y₀] fun y ↦ Complex.log (F 0) + ∫ t in (0 : ℝ)..1, G₁ y t := by
    filter_upwards [(isOpen_openPolydisc ι).mem_nhds hy₀] with y hy
    rw [polydiscLog_def]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only [G₁]
    rw [deriv_radialSlice_eq hF_diff (icc_subset_radialSet hy ht), div_eq_mul_inv]
  exact (hint_diff.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Multiplicativity of `polydiscLog` when `F₁ 0` is positive real and both functions are
holomorphic and zero-free on `openPolydisc ι`. -/
theorem polydiscLog_mul {ι : Type*} [Finite ι] {F₁ F₂ : (ι → ℂ) → ℂ}
    (hF₁_diff : DifferentiableOn ℂ F₁ (openPolydisc ι))
    (hF₁_nz : ∀ y ∈ openPolydisc ι, F₁ y ≠ 0)
    (hF₁_im : (F₁ 0).im = 0) (hF₁_re : 0 < (F₁ 0).re)
    (hF₂_diff : DifferentiableOn ℂ F₂ (openPolydisc ι))
    (hF₂_nz : ∀ y ∈ openPolydisc ι, F₂ y ≠ 0)
    {y : ι → ℂ} (hy : y ∈ openPolydisc ι) :
    polydiscLog (fun z ↦ F₁ z * F₂ z) y = polydiscLog F₁ y + polydiscLog F₂ y := by
  let : Fintype ι := Fintype.ofFinite ι
  have hF₁_eq : F₁ 0 = ((F₁ 0).re : ℂ) := Complex.ext rfl hF₁_im
  have hF₂_ne : F₂ 0 ≠ 0 := hF₂_nz 0 (zero_mem_openPolydisc ι)
  have hlog_mul : Complex.log (F₁ 0 * F₂ 0) = Complex.log (F₁ 0) + Complex.log (F₂ 0) := by
    have hc₁ : Complex.log (((F₁ 0).re : ℂ)) = (Real.log (F₁ 0).re : ℂ) := by
      simpa using Complex.log_ofReal_mul hF₁_re (x := (1 : ℂ)) one_ne_zero
    rw [hF₁_eq, Complex.log_ofReal_mul hF₁_re hF₂_ne, hc₁]
  have hF₁_ana : AnalyticOnNhd ℂ F₁ (openPolydisc ι) :=
    hF₁_diff.analyticOnNhd_of_finiteDimensional (isOpen_openPolydisc ι)
  have hF₂_ana : AnalyticOnNhd ℂ F₂ (openPolydisc ι) :=
    hF₂_diff.analyticOnNhd_of_finiteDimensional (isOpen_openPolydisc ι)
  let g₁ : ℝ → ℂ := fun t ↦ deriv (fun s : ℝ ↦ F₁ ((s : ℂ) • y)) t / F₁ ((t : ℂ) • y)
  let g₂ : ℝ → ℂ := fun t ↦ deriv (fun s : ℝ ↦ F₂ ((s : ℂ) • y)) t / F₂ ((t : ℂ) • y)
  have hcont_smul : Continuous fun t : ℝ ↦ (t : ℂ) • y :=
    Complex.continuous_ofReal.smul continuous_const
  have hg₁_int : IntervalIntegrable g₁ MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hc₁ : ContinuousOn (fun t : ℝ ↦ fderiv ℂ F₁ ((t : ℂ) • y) y / F₁ ((t : ℂ) • y))
        (Set.Icc 0 1) :=
      (((hF₁_ana.fderiv.continuousOn).comp hcont_smul.continuousOn
        (icc_subset_radialSet hy)).clm_apply continuousOn_const).div
        (hF₁_diff.continuousOn.comp hcont_smul.continuousOn (icc_subset_radialSet hy))
        fun t ht ↦ hF₁_nz _ (icc_subset_radialSet hy ht)
    exact hc₁.congr fun t ht ↦ by
      dsimp only [g₁]
      rw [deriv_radialSlice_eq hF₁_diff (icc_subset_radialSet hy ht)]
  have hg₂_int : IntervalIntegrable g₂ MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hc₂ : ContinuousOn (fun t : ℝ ↦ fderiv ℂ F₂ ((t : ℂ) • y) y / F₂ ((t : ℂ) • y))
        (Set.Icc 0 1) :=
      (((hF₂_ana.fderiv.continuousOn).comp hcont_smul.continuousOn
        (icc_subset_radialSet hy)).clm_apply continuousOn_const).div
        (hF₂_diff.continuousOn.comp hcont_smul.continuousOn (icc_subset_radialSet hy))
        fun t ht ↦ hF₂_nz _ (icc_subset_radialSet hy ht)
    exact hc₂.congr fun t ht ↦ by
      dsimp only [g₂]
      rw [deriv_radialSlice_eq hF₂_diff (icc_subset_radialSet hy ht)]
  have hint_eq :
      (∫ t in (0 : ℝ)..1, deriv (fun s : ℝ ↦ F₁ ((s : ℂ) • y) * F₂ ((s : ℂ) • y)) t /
          (F₁ ((t : ℂ) • y) * F₂ ((t : ℂ) • y))) =
        (∫ t in (0 : ℝ)..1, g₁ t) + ∫ t in (0 : ℝ)..1, g₂ t := by
    rw [← intervalIntegral.integral_add hg₁_int hg₂_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hty : (t : ℂ) • y ∈ openPolydisc ι := icc_subset_radialSet hy ht
    have hd₁ : DifferentiableAt ℝ (fun s : ℝ ↦ F₁ ((s : ℂ) • y)) t :=
      (hasDerivAt_radialSlice hF₁_diff hty).differentiableAt
    have hd₂ : DifferentiableAt ℝ (fun s : ℝ ↦ F₂ ((s : ℂ) • y)) t :=
      (hasDerivAt_radialSlice hF₂_diff hty).differentiableAt
    have hnz₁ : F₁ ((t : ℂ) • y) ≠ 0 := hF₁_nz _ hty
    have hnz₂ : F₂ ((t : ℂ) • y) ≠ 0 := hF₂_nz _ hty
    rw [deriv_fun_mul hd₁ hd₂]
    dsimp only [g₁, g₂]
    field_simp [hnz₁, hnz₂]
  rw [polydiscLog_def, polydiscLog_def, polydiscLog_def, hlog_mul, hint_eq]
  ring

/-- Coordinate-dependence invariance for `polydiscLog`: if `F` depends only on coordinates in `s`,
`polydiscLog F y` equals `polydiscLog F` evaluated on the projection supported on `s`. -/
theorem polydiscLog_eq_of_dependsOn {ι : Type*} (F : (ι → ℂ) → ℂ) (s : Set ι)
    [DecidablePred (· ∈ s)]
    (hF : ∀ z₁ z₂ : ι → ℂ, (∀ i ∈ s, z₁ i = z₂ i) → F z₁ = F z₂)
    (y : ι → ℂ) :
    polydiscLog F y = polydiscLog F (fun i ↦ if i ∈ s then y i else 0) := by
  let y' : ι → ℂ := fun i ↦ if i ∈ s then y i else 0
  change polydiscLog F y = polydiscLog F y'
  have hslice : (fun r : ℝ ↦ F ((r : ℂ) • y)) = fun r : ℝ ↦ F ((r : ℂ) • y') := by
    ext r
    refine hF _ _ fun i hi ↦ ?_
    simp [y', hi]
  have hval : ∀ t : ℝ, F ((t : ℂ) • y) = F ((t : ℂ) • y') :=
    fun t ↦ congrFun hslice t
  rw [polydiscLog_def, polydiscLog_def]
  simp_rw [hslice, hval]

end PolydiscLog

/-! ### Part 2: Specialization to `trotterLogPartFn` -/

section TrotterLog

variable {n : ℕ}

/-- Coordinate equivalence between `Fin n → Fin M → ℂ` and `Fin n × Fin M → ℂ`. -/
@[expose] def equivMatVar (n M : ℕ) : (Fin n → Fin M → ℂ) ≃ (Fin n × Fin M → ℂ) where
  toFun y p := y p.1 p.2
  invFun z i m := z (i, m)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `equivMatVar`. -/
@[simp]
theorem equivMatVar_apply (n M : ℕ) (y : Fin n → Fin M → ℂ) (p : Fin n × Fin M) :
    equivMatVar n M y p = y p.1 p.2 :=
  rfl

/-- Inverse application of `equivMatVar`. -/
@[simp]
theorem equivMatVar_symm_apply (n M : ℕ) (z : Fin n × Fin M → ℂ) (i : Fin n) (m : Fin M) :
    (equivMatVar n M).symm z i m = z (i, m) :=
  rfl

/-- Canonical holomorphic logarithm `log Z_ε(y)` on the zero-free open polydisc. -/
noncomputable def trotterLogPartFn (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ)
    (y : Fin n → Fin M → ℂ) : ℂ :=
  polydiscLog (fun z : Fin n × Fin M → ℂ ↦ trotterPartFn sys ε M (fun i m ↦ z (i, m)))
    (fun p ↦ y p.1 p.2)

/-- Definitional unfolding of `trotterLogPartFn`. -/
theorem trotterLogPartFn_def (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ) (y : Fin n → Fin M → ℂ) :
    trotterLogPartFn sys ε M y =
      polydiscLog (fun z : Fin n × Fin M → ℂ ↦ trotterPartFn sys ε M (fun i m ↦ z (i, m)))
        (fun p ↦ y p.1 p.2) := by
  rw [trotterLogPartFn]

private lemma differentiable_finset_prod {𝕜 E 𝔸 ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {s : Finset ι} {f : ι → E → 𝔸} (hf : ∀ i ∈ s, Differentiable 𝕜 (f i)) :
    Differentiable 𝕜 (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Differentiable 𝕜 (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using hf_a.fun_mul (ih hf_s)

/-- The flattened Trotterized partition function `z ↦ Z_ε(z)` is entire on
`Fin n × Fin M → ℂ`. -/
theorem differentiableOn_trotterPartFn_pair (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ) :
    Differentiable ℂ (fun z : Fin n × Fin M → ℂ ↦ trotterPartFn sys ε M (fun i m ↦ z (i, m))) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hconst : (fun z : Fin n × Fin 0 → ℂ ↦ trotterPartFn sys ε 0 (fun i m ↦ z (i, m))) =
        fun _ ↦ (1 : QubitMat n).trace := by
      ext z
      rw [trotterPartFn_def]
      simp
    rw [hconst]
    exact differentiable_const _
  · have heq : (fun z : Fin n × Fin M → ℂ ↦ trotterPartFn sys ε M (fun i m ↦ z (i, m))) =
        fun z ↦ ∑ x : Fin M → (Fin n → Bool), ∏ m : Fin M,
          (((trotterHalfStep sys ε)ᴴ * trotterHalfStep sys ε)
            (x m) (x ⟨(m.val + 1) % M, Nat.mod_lt _ hM⟩)) *
            ∏ j : Fin n, if x m j then z (j, m) else 1 := by
      ext z
      exact trotterPartFn_eq_sum_prod hM (fun i m ↦ z (i, m))
        (trotterHalfStep_mul_inv sys ε) (trotterHalfStepInv_mul sys ε)
    rw [heq]
    refine Differentiable.fun_sum fun x _ ↦ differentiable_finset_prod fun m _ ↦ ?_
    refine (differentiable_finset_prod fun j _ ↦ ?_).const_mul _
    by_cases hxmj : x m j = true
    · simp only [hxmj, ↓reduceIte]
      exact differentiable_apply (j, m)
    · simp only [hxmj, Bool.false_eq_true, ↓reduceIte]
      exact differentiable_const 1

/-- `exp (trotterLogPartFn sys ε M y) = trotterPartFn sys ε M y` on the open unit polydisc. -/
theorem exp_trotterLogPartFn {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε : ℝ} (hε : 0 ≤ ε) (M : ℕ) {y : Fin n → Fin M → ℂ} (hy : ∀ i m, ‖y i m‖ < 1) :
    Complex.exp (trotterLogPartFn sys ε M y) = trotterPartFn sys ε M y := by
  rw [trotterLogPartFn_def]
  exact exp_polydiscLog
    (differentiableOn_trotterPartFn_pair sys ε M).differentiableOn
    (fun z hz ↦ trotterPartFn_ne_zero hsys hε M fun i m ↦ (mem_openPolydisc.mp hz) (i, m))
    (mem_openPolydisc.mpr fun p ↦ hy p.1 p.2)

/-- At `y = 0`, `trotterLogPartFn sys ε M 0 = Complex.log (trotterPartFn sys ε M 0)`. -/
theorem trotterLogPartFn_zero (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ) :
    trotterLogPartFn sys ε M 0 = Complex.log (trotterPartFn sys ε M 0) := by
  rw [trotterLogPartFn_def]
  exact polydiscLog_zero
    (fun z : Fin n × Fin M → ℂ ↦ trotterPartFn sys ε M (fun i m ↦ z (i, m)))

/-- `trotterLogPartFn` is complex differentiable on `openPolydisc (Fin n × Fin M)`. -/
theorem differentiableOn_trotterLogPartFn {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε : ℝ} (hε : 0 ≤ ε) (M : ℕ) :
    DifferentiableOn ℂ
      (fun z : Fin n × Fin M → ℂ ↦ trotterLogPartFn sys ε M (fun i m ↦ z (i, m)))
      (openPolydisc (Fin n × Fin M)) := by
  have heq : (fun z : Fin n × Fin M → ℂ ↦ trotterLogPartFn sys ε M (fun i m ↦ z (i, m))) =
      polydiscLog (fun z : Fin n × Fin M → ℂ ↦ trotterPartFn sys ε M (fun i m ↦ z (i, m))) := by
    ext z
    rw [trotterLogPartFn_def]
  rw [heq]
  exact differentiableOn_polydiscLog
    (differentiableOn_trotterPartFn_pair sys ε M).differentiableOn
    (fun z hz ↦ trotterPartFn_ne_zero hsys hε M fun i m ↦ (mem_openPolydisc.mp hz) (i, m))

end TrotterLog

/-! ### Part 3: Sign-Flip Identities and Correlator Reduction -/

section ReflectionAndCorrelator

variable {n : ℕ}

/-- Scalar fugacity evaluation point `y⋆ := exp(-2 ε h)` (`lem:log_derivative`). -/
noncomputable def yStar (ε h : ℝ) : ℂ :=
  (Real.exp (-2 * ε * h) : ℂ)

/-- Definitional unfolding of `yStar`. -/
theorem yStar_def (ε h : ℝ) : yStar ε h = (Real.exp (-2 * ε * h) : ℂ) := by
  rw [yStar]

/-- Constant fugacity array `y⋆ = (yStar ε h)_{i,m}` (`lem:log_derivative`). -/
noncomputable def yStarVec (n M : ℕ) (ε h : ℝ) : Fin n → Fin M → ℂ :=
  fun _ _ ↦ yStar ε h

/-- Definitional unfolding of `yStarVec`. -/
theorem yStarVec_def (n M : ℕ) (ε h : ℝ) : yStarVec n M ε h = fun _ _ ↦ yStar ε h := by
  ext i m
  rw [yStarVec]

/-- Coordinate evaluation of `yStarVec`. -/
@[simp]
theorem yStarVec_apply (n M : ℕ) (ε h : ℝ) (i : Fin n) (m : Fin M) :
    yStarVec n M ε h i m = yStar ε h := by
  rw [yStarVec_def]

private lemma norm_yStar_lt_one {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    ‖yStar ε h‖ < 1 := by
  rw [yStar_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_lt_one_iff]
  nlinarith

private lemma norm_pow_l2_le {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    ∀ k : ℕ, ‖A ^ k‖ ≤ ‖A‖ ^ k
  | 0 => by simpa using Matrix.l2_opNorm_one_le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_l2_le A k) (norm_nonneg A))

private lemma exp_diagonal_l2Op {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun x ↦ Complex.exp (d x)) := by
  let : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix α α ℂ) := TauCeti.normedAlgebraRatOfReal
  let D : Matrix α α ℂ := Matrix.diagonal d
  have hsum_real : Summable fun m : ℕ ↦ ‖D‖ ^ m / (m.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖D‖
  have hsum_mat : Summable fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ : ℝ) • D ^ m := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_real
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_l2_le D m) (by positivity)
  have hexp_mat : NormedSpace.exp D = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ : ℝ) • D ^ m := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  ext a b
  let entry : Matrix α α ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun A ↦ by
      change ‖A a b‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm A a b
  have hentry : ∀ A : Matrix α α ℂ, entry A = A a b := fun _ ↦ rfl
  change entry (NormedSpace.exp D) = Matrix.diagonal (fun x ↦ Complex.exp (d x)) a b
  rw [hexp_mat, entry.map_tsum hsum_mat]
  simp_rw [hentry, D, Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Pi.pow_apply, Complex.exp_eq_exp_ℂ]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  · simp [hab]

/-- Exponential longitudinal field factor expressed as a rescaled diagonal layer operator:
`exp (ε h ∑_j Z_j) = exp (n ε h) • diagLayerOp (fun _ ↦ yStar ε h)`. -/
theorem fieldStepOp_eq_smul_diagLayerOp (n : ℕ) (ε h : ℝ) :
    fieldStepOp n ε h =
      (Real.exp ((n : ℝ) * ε * h) : ℂ) • diagLayerOp (fun _ ↦ yStar ε h) := by
  have hsmul : (ε * h : ℂ) • totalZ n =
      Matrix.diagonal (fun x : Fin n → Bool ↦
        ∑ i : Fin n, (ε * h : ℂ) * (QuantumInformation.bitSpin (x i) : ℂ)) := by
    rw [totalZ_eq_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Finset.mul_sum]
    · simp [hab]
  rw [fieldStepOp_def, hsmul, exp_diagonal_l2Op, diagLayerOp_def]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Complex.exp_sum]
    have hsite : ∀ i : Fin n,
        Complex.exp ((ε * h : ℂ) * (QuantumInformation.bitSpin (a i) : ℂ)) =
          (Real.exp (ε * h) : ℂ) * (if a i then yStar ε h else 1) := by
      intro i
      cases a i
      · simp [Complex.ofReal_exp]
      · simp only [QuantumInformation.bitSpin_true, ↓reduceIte, yStar_def]
        push_cast
        rw [← Complex.exp_add]
        congr 1
        ring
    simp_rw [hsite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  · simp [hab]

private lemma diagLayerOp_mul_pauliZProd (S : Finset (Fin n)) (y : Fin n → ℂ) :
    diagLayerOp y * pauliZProd S = diagLayerOp (fun i ↦ if i ∈ S then -y i else y i) := by
  rw [diagLayerOp_def, pauliZProd_def, diagLayerOp_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext x
  have hprod : (∏ i ∈ S, (QuantumInformation.bitSpin (x i) : ℂ)) =
      ∏ i : Fin n, if i ∈ S then (QuantumInformation.bitSpin (x i) : ℂ) else 1 := by
    rw [← Finset.univ_inter S, Finset.prod_ite_mem]
    simp only [Finset.univ_inter]
  rw [hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> cases x i <;> simp [hi]

/-- Insertion field factor `exp (ε h ∑_j Z_j) Z_S` expressed as a reflected diagonal layer
operator. -/
theorem fieldStepOp_mul_pauliZProd_eq (S : Finset (Fin n)) (ε h : ℝ) :
    fieldStepOp n ε h * pauliZProd S =
      (Real.exp ((n : ℝ) * ε * h) : ℂ) •
        diagLayerOp (fun i ↦ if i ∈ S then -yStar ε h else yStar ε h) := by
  rw [fieldStepOp_eq_smul_diagLayerOp, smul_mul_assoc, diagLayerOp_mul_pauliZProd]

private lemma trotterStep_eq_smul_layer (sys : TwoQubitSystem n) (ε h : ℝ) :
    trotterStep sys ε h = (Real.exp ((n : ℝ) * ε * h) : ℂ) •
      (trotterHalfStep sys ε * diagLayerOp (fun _ ↦ yStar ε h) * (trotterHalfStep sys ε)ᴴ) := by
  rw [trotterStep_def, fieldStepOp_eq_smul_diagLayerOp, mul_smul_comm, smul_mul_assoc]

private lemma trotterInsertStep_eq_smul_layer (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) :
    trotterInsertStep sys S ε h = (Real.exp ((n : ℝ) * ε * h) : ℂ) •
      (trotterHalfStep sys ε *
        diagLayerOp (fun i ↦ if i ∈ S then -yStar ε h else yStar ε h) *
        (trotterHalfStep sys ε)ᴴ) := by
  rw [trotterInsertStep_def, fieldStepOp_mul_pauliZProd_eq, mul_smul_comm, smul_mul_assoc]

private lemma finRange_split_one {M : ℕ} (m₀ : Fin M) :
    List.finRange M =
      (List.finRange m₀.val).map (fun j ↦ ⟨j.val, by omega⟩) ++ [m₀] ++
        (List.finRange (M - m₀.val - 1)).map (fun j ↦ ⟨m₀.val + 1 + j.val, by omega⟩) := by
  rcases m₀ with ⟨k₀, hk₀⟩
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  have hiM : i < M := by simpa using hi
  simp only [List.getElem_append, List.getElem_map, List.getElem_finRange, List.length_append,
    List.length_map, List.length_finRange, List.length_singleton, List.getElem_singleton]
  split_ifs
  · exact Fin.ext (by simp only [Fin.val_cast])
  · exact Fin.ext (by simp only [Fin.val_cast]; omega)
  · exact Fin.ext (by simp only [Fin.val_cast]; omega)

private lemma finRange_split_two {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    let m0 : Fin M := ⟨0, by omega⟩
    let mk : Fin M := ⟨k, by omega⟩
    List.finRange M =
      [m0] ++ (List.finRange (k - 1)).map (fun j ↦ ⟨j.val + 1, by omega⟩) ++ [mk] ++
        (List.finRange (M - k - 1)).map (fun j ↦ ⟨k + 1 + j.val, by omega⟩) := by
  intro m0 mk
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  have hiM : i < M := by simpa using hi
  simp only [List.getElem_append, List.getElem_map, List.getElem_finRange, List.length_append,
    List.length_map, List.length_finRange, List.length_singleton, List.getElem_singleton]
  split_ifs <;> exact Fin.ext (by dsimp [m0, mk]; omega)

private lemma prod_map_finRange_const {α : Type*} [Monoid α] (m : ℕ) (a : α) :
    ((List.finRange m).map fun _ ↦ a).prod = a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    exact congrArg (a * ·) ih |>.trans (pow_succ' a m).symm

/-- `Tr [S_ε^M] = exp (M n ε h) Z_ε(y⋆)` (`main.tex:138`). -/
theorem trotterPartFn_yStarVec_eq (sys : TwoQubitSystem n) (ε h : ℝ) (M : ℕ) :
    (trotterStep sys ε h ^ M).trace =
      (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) *
        trotterPartFn sys ε M (yStarVec n M ε h) := by
  let c : ℂ := (Real.exp ((n : ℝ) * ε * h) : ℂ)
  let A : QubitMat n :=
    trotterHalfStep sys ε * diagLayerOp (fun _ ↦ yStar ε h) * (trotterHalfStep sys ε)ᴴ
  have hc : c ^ M = (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [trotterStep_eq_smul_layer, smul_pow, Matrix.trace_smul, smul_eq_mul, hc, trotterPartFn_def]
  congr 1
  have hmap : ((List.finRange M).map fun m ↦
      trotterHalfStep sys ε * diagLayerOp (fun i ↦ yStarVec n M ε h i m) *
        (trotterHalfStep sys ε)ᴴ) =
      (List.finRange M).map fun _ ↦ A := by
    refine List.map_congr_left fun m _ ↦ ?_
    simp [A]
  rw [hmap, prod_map_finRange_const]

/-- Single-insertion reflection identity (`main.tex:142`): for any layer `m₀ : Fin M`,
`Tr [S_ε^(S) S_ε^(M - 1)] = exp (M n ε h) Z_ε(σ_{m₀} y⋆)`. -/
theorem trotterPartFn_reflectionMask_yStarVec_eq (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) {M : ℕ} (m₀ : Fin M) :
    (trotterInsertStep sys S ε h * trotterStep sys ε h ^ (M - 1)).trace =
      (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) *
        trotterPartFn sys ε M (reflectionMask S m₀ (yStarVec n M ε h)) := by
  let c : ℂ := (Real.exp ((n : ℝ) * ε * h) : ℂ)
  let A : QubitMat n :=
    trotterHalfStep sys ε * diagLayerOp (fun _ ↦ yStar ε h) * (trotterHalfStep sys ε)ᴴ
  let B : QubitMat n :=
    trotterHalfStep sys ε * diagLayerOp (fun i ↦ if i ∈ S then -yStar ε h else yStar ε h) *
      (trotterHalfStep sys ε)ᴴ
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 m₀)
  have hc : c ^ M = (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hc_split : c * c ^ (M - 1) = c ^ M := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  have hlhs : (trotterInsertStep sys S ε h * trotterStep sys ε h ^ (M - 1)).trace =
      c ^ M * (B * A ^ (M - 1)).trace := by
    rw [trotterInsertStep_eq_smul_layer, trotterStep_eq_smul_layer, smul_pow, smul_mul_smul_comm,
      Matrix.trace_smul, smul_eq_mul, hc_split]
  have hrhs : trotterPartFn sys ε M (reflectionMask S m₀ (yStarVec n M ε h)) =
      (B * A ^ (M - 1)).trace := by
    rw [trotterPartFn_def]
    let f : Fin M → QubitMat n := fun m ↦
      trotterHalfStep sys ε * diagLayerOp (fun i ↦ reflectionMask S m₀ (yStarVec n M ε h) i m) *
        (trotterHalfStep sys ε)ᴴ
    have hf_eq : f m₀ = B := by
      refine congrArg
        (fun D ↦ trotterHalfStep sys ε * diagLayerOp D * (trotterHalfStep sys ε)ᴴ)
        (funext fun i ↦ ?_)
      simp
    have hf_ne : ∀ m : Fin M, m ≠ m₀ → f m = A := fun m hm ↦ by
      refine congrArg
        (fun D ↦ trotterHalfStep sys ε * diagLayerOp D * (trotterHalfStep sys ε)ᴴ)
        (funext fun i ↦ ?_)
      simp [hm]
    have hsplit := finRange_split_one m₀
    change ((List.finRange M).map f).prod.trace = (B * A ^ (M - 1)).trace
    rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, hf_eq]
    have hpre : ((List.finRange m₀.val).map (fun j ↦ (⟨j.val, by omega⟩ : Fin M)) |>.map f).prod =
        A ^ m₀.val := by
      rw [List.map_map]
      have hm : (List.finRange m₀.val).map (f ∘ fun j : Fin m₀.val ↦ ⟨j.val, by omega⟩) =
          (List.finRange m₀.val).map fun _ ↦ A := by
        refine List.map_congr_left fun j _ ↦ ?_
        dsimp only [Function.comp_apply]
        refine hf_ne _ fun heq ↦ ?_
        have hv : j.val = m₀.val := congrArg Fin.val heq
        omega
      rw [hm, prod_map_finRange_const]
    have hpost : ((List.finRange (M - m₀.val - 1)).map
          (fun j ↦ (⟨m₀.val + 1 + j.val, by omega⟩ : Fin M)) |>.map f).prod =
        A ^ (M - m₀.val - 1) := by
      rw [List.map_map]
      have hm : (List.finRange (M - m₀.val - 1)).map
            (f ∘ fun j : Fin (M - m₀.val - 1) ↦ ⟨m₀.val + 1 + j.val, by omega⟩) =
          (List.finRange (M - m₀.val - 1)).map fun _ ↦ A := by
        refine List.map_congr_left fun j _ ↦ ?_
        dsimp only [Function.comp_apply]
        refine hf_ne _ fun heq ↦ ?_
        have hv : m₀.val + 1 + j.val = m₀.val := congrArg Fin.val heq
        omega
      rw [hm, prod_map_finRange_const]
    rw [hpre, hpost, Matrix.trace_mul_comm, ← mul_assoc, ← pow_add,
      show M - m₀.val - 1 + m₀.val = M - 1 by omega, Matrix.trace_mul_comm]
  rw [hlhs, hrhs, hc]

/-- Two-insertion reflection identity (`main.tex:143`): for `1 ≤ k ≤ M - 1`,
`Tr [S_ε^(S) S_ε^(k - 1) S_ε^(S) S_ε^(M - k - 1)] = exp (M n ε h) Z_ε(σ_0 σ_k y⋆)`. -/
theorem trotterPartFn_reflectionMask_two_yStarVec_eq (sys : TwoQubitSystem n)
    (S : Finset (Fin n)) (ε h : ℝ) {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    let y0 := yStarVec n M ε h
    let m0 : Fin M := ⟨0, by omega⟩
    let mk : Fin M := ⟨k, by omega⟩
    (trotterInsertStep sys S ε h * trotterStep sys ε h ^ (k - 1) *
      trotterInsertStep sys S ε h * trotterStep sys ε h ^ (M - k - 1)).trace =
      (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) *
        trotterPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) := by
  intro y0 m0 mk
  let c : ℂ := (Real.exp ((n : ℝ) * ε * h) : ℂ)
  let A : QubitMat n :=
    trotterHalfStep sys ε * diagLayerOp (fun _ ↦ yStar ε h) * (trotterHalfStep sys ε)ᴴ
  let B : QubitMat n :=
    trotterHalfStep sys ε * diagLayerOp (fun i ↦ if i ∈ S then -yStar ε h else yStar ε h) *
      (trotterHalfStep sys ε)ᴴ
  have hc : c ^ M = (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hc_split : c * c ^ (k - 1) * c * c ^ (M - k - 1) = c ^ M := by
    rw [← pow_succ', Nat.sub_add_cancel hk1, mul_assoc, ← pow_succ', ← pow_add]
    congr 1
    omega
  have hlhs : (trotterInsertStep sys S ε h * trotterStep sys ε h ^ (k - 1) *
      trotterInsertStep sys S ε h * trotterStep sys ε h ^ (M - k - 1)).trace =
      c ^ M * (B * A ^ (k - 1) * B * A ^ (M - k - 1)).trace := by
    rw [trotterInsertStep_eq_smul_layer, trotterStep_eq_smul_layer, smul_pow, smul_pow,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      hc_split]
  have hrhs : trotterPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) =
      (B * A ^ (k - 1) * B * A ^ (M - k - 1)).trace := by
    rw [trotterPartFn_def]
    let f : Fin M → QubitMat n := fun m ↦
      trotterHalfStep sys ε *
        diagLayerOp (fun i ↦ reflectionMask S m0 (reflectionMask S mk y0) i m) *
        (trotterHalfStep sys ε)ᴴ
    have hm0k : m0 ≠ mk := fun heq ↦ by
      have hv : (0 : ℕ) = k := congrArg Fin.val heq
      omega
    have hf0 : f m0 = B := by
      refine congrArg
        (fun D ↦ trotterHalfStep sys ε * diagLayerOp D * (trotterHalfStep sys ε)ᴴ)
        (funext fun i ↦ ?_)
      simp [y0, hm0k]
    have hfk : f mk = B := by
      refine congrArg
        (fun D ↦ trotterHalfStep sys ε * diagLayerOp D * (trotterHalfStep sys ε)ᴴ)
        (funext fun i ↦ ?_)
      simp [y0, hm0k.symm]
    have hf_ne : ∀ m : Fin M, m ≠ m0 → m ≠ mk → f m = A := fun m hm0 hm1 ↦ by
      refine congrArg
        (fun D ↦ trotterHalfStep sys ε * diagLayerOp D * (trotterHalfStep sys ε)ᴴ)
        (funext fun i ↦ ?_)
      simp [y0, hm0, hm1]
    have hsplit := finRange_split_two hk1 hkM
    change ((List.finRange M).map f).prod.trace = (B * A ^ (k - 1) * B * A ^ (M - k - 1)).trace
    rw [hsplit, List.map_append, List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hf0, hfk]
    have hmid : ((List.finRange (k - 1)).map (fun j ↦ (⟨j.val + 1, by omega⟩ : Fin M)) |>.map
          f).prod = A ^ (k - 1) := by
      rw [List.map_map]
      have hm : (List.finRange (k - 1)).map (f ∘ fun j : Fin (k - 1) ↦ ⟨j.val + 1, by omega⟩) =
          (List.finRange (k - 1)).map fun _ ↦ A := by
        refine List.map_congr_left fun j _ ↦ ?_
        dsimp only [Function.comp_apply]
        refine hf_ne _ ?_ ?_
        · intro heq; have hv := congrArg Fin.val heq; simp [m0] at hv
        · intro heq; have hv := congrArg Fin.val heq; simp [mk] at hv; omega
      rw [hm, prod_map_finRange_const]
    have hpost : ((List.finRange (M - k - 1)).map
          (fun j ↦ (⟨k + 1 + j.val, by omega⟩ : Fin M)) |>.map f).prod = A ^ (M - k - 1) := by
      rw [List.map_map]
      have hm : (List.finRange (M - k - 1)).map
            (f ∘ fun j : Fin (M - k - 1) ↦ ⟨k + 1 + j.val, by omega⟩) =
          (List.finRange (M - k - 1)).map fun _ ↦ A := by
        refine List.map_congr_left fun j _ ↦ ?_
        dsimp only [Function.comp_apply]
        refine hf_ne _ ?_ ?_
        · intro heq; have hv := congrArg Fin.val heq; simp [m0] at hv
        · intro heq; have hv := congrArg Fin.val heq; simp [mk] at hv; omega
      rw [hm, prod_map_finRange_const]
    rw [hmid, hpost]
  rw [hlhs, hrhs, hc]

private lemma trotterPartFn_reflectionMask_div_eq (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) {M : ℕ} (m₀ : Fin M) :
    trotterPartFn sys ε M (reflectionMask S m₀ (yStarVec n M ε h)) /
        trotterPartFn sys ε M (yStarVec n M ε h) =
      trotterMomentOne sys S ε h M := by
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 m₀
  have h3 : trotterStep sys ε h * trotterStep sys ε h ^ (M - 1) = trotterStep sys ε h ^ M := by
    rw [← pow_succ', Nat.sub_add_cancel hM1]
  have hce : (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [trotterMomentOne_def, ← mul_div_mul_left _ _ hce,
    ← trotterPartFn_reflectionMask_yStarVec_eq sys S ε h m₀, ← trotterPartFn_yStarVec_eq sys ε h M,
    trotterInsertStep_eq_conjPauliZProd_mul_trotterStep, mul_assoc, h3]

/-- **Lemma (`lem:log_derivative`)**: for `1 ≤ k ≤ M - 1`, `f_{S,ε}(k)` equals the sign-flip
partition ratio evaluated at `y⋆`. -/
theorem trotterCorr_eq_trotterPartFn (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ)
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    let y0 := yStarVec n M ε h
    let m0 : Fin M := ⟨0, by omega⟩
    let mk : Fin M := ⟨k, by omega⟩
    trotterCorr sys S ε h M k =
      trotterPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) /
          trotterPartFn sys ε M y0 -
        (trotterPartFn sys ε M (reflectionMask S m0 y0) / trotterPartFn sys ε M y0) *
          (trotterPartFn sys ε M (reflectionMask S mk y0) / trotterPartFn sys ε M y0) := by
  intro y0 m0 mk
  have hce : (Real.exp ((M : ℝ) * (n : ℝ) * ε * h) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hm0_mk : trotterPartFn sys ε M (reflectionMask S m0 y0) / trotterPartFn sys ε M y0 =
      trotterPartFn sys ε M (reflectionMask S mk y0) / trotterPartFn sys ε M y0 := by
    rw [trotterPartFn_reflectionMask_div_eq sys S ε h m0,
      trotterPartFn_reflectionMask_div_eq sys S ε h mk]
  have hsq : ((trotterInsertStep sys S ε h * trotterStep sys ε h ^ (M - 1)).trace /
        (trotterStep sys ε h ^ M).trace) ^ 2 =
      (trotterPartFn sys ε M (reflectionMask S m0 y0) / trotterPartFn sys ε M y0) *
        (trotterPartFn sys ε M (reflectionMask S mk y0) / trotterPartFn sys ε M y0) := by
    rw [trotterPartFn_reflectionMask_yStarVec_eq sys S ε h m0,
      trotterPartFn_yStarVec_eq sys ε h M, mul_div_mul_left _ _ hce, sq, ← hm0_mk]
  rw [trotterCorr_def, hsq, trotterPartFn_reflectionMask_two_yStarVec_eq sys S ε h hk1 hkM,
    trotterPartFn_yStarVec_eq sys ε h M, mul_div_mul_left _ _ hce]

/-- Log-partition difference `u_k := Φ(σ_0 σ_k y⋆) + Φ(y⋆) - Φ(σ_0 y⋆) - Φ(σ_k y⋆)`
(`eq:u_k_def`), set to `0` when `¬ (k < M)`. -/
noncomputable def trotterCorrLogDiff (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ)
    (M k : ℕ) : ℂ :=
  if hk : k < M then
    let y0 := yStarVec n M ε h
    let m0 : Fin M := ⟨0, Nat.zero_lt_of_lt hk⟩
    let mk : Fin M := ⟨k, hk⟩
    trotterLogPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) +
      trotterLogPartFn sys ε M y0 -
      trotterLogPartFn sys ε M (reflectionMask S m0 y0) -
      trotterLogPartFn sys ε M (reflectionMask S mk y0)
  else 0

/-- Definitional unfolding of `trotterCorrLogDiff`. -/
theorem trotterCorrLogDiff_def (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ)
    (M k : ℕ) :
    trotterCorrLogDiff sys S ε h M k =
      if hk : k < M then
        let y0 := yStarVec n M ε h
        let m0 : Fin M := ⟨0, Nat.zero_lt_of_lt hk⟩
        let mk : Fin M := ⟨k, hk⟩
        trotterLogPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) +
          trotterLogPartFn sys ε M y0 -
          trotterLogPartFn sys ε M (reflectionMask S m0 y0) -
          trotterLogPartFn sys ε M (reflectionMask S mk y0)
      else 0 := by
  rw [trotterCorrLogDiff]

/-- Explicit four-term expression for `trotterCorrLogDiff` when `k < M`. -/
theorem trotterCorrLogDiff_eq (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ)
    {M k : ℕ} (hk : k < M) :
    let y0 := yStarVec n M ε h
    let m0 : Fin M := ⟨0, Nat.zero_lt_of_lt hk⟩
    let mk : Fin M := ⟨k, hk⟩
    trotterCorrLogDiff sys S ε h M k =
      trotterLogPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) +
        trotterLogPartFn sys ε M y0 -
        trotterLogPartFn sys ε M (reflectionMask S m0 y0) -
        trotterLogPartFn sys ε M (reflectionMask S mk y0) := by
  simp [trotterCorrLogDiff_def, hk]

/-- **Lemma (`lem:correlator_reduction`, factor identity)**:
`f_{S,ε}(k) = A (exp u_k - 1)` for a factor `A` with `‖A‖ ≤ 1`. -/
theorem trotterCorr_eq_mul_exp_sub_one {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    ∃ A : ℂ, ‖A‖ ≤ 1 ∧
      trotterCorr sys S ε h M k = A * (Complex.exp (trotterCorrLogDiff sys S ε h M k) - 1) := by
  have hk : k < M := by omega
  let y0 := yStarVec n M ε h
  let m0 : Fin M := ⟨0, by omega⟩
  let mk : Fin M := ⟨k, hk⟩
  let A : ℂ :=
    (trotterPartFn sys ε M (reflectionMask S m0 y0) / trotterPartFn sys ε M y0) *
      (trotterPartFn sys ε M (reflectionMask S mk y0) / trotterPartFn sys ε M y0)
  have hy0 : ∀ i m, ‖y0 i m‖ < 1 := fun i m ↦ by
    simpa [y0] using norm_yStar_lt_one hε hh
  have hy0_m0 : ∀ i m, ‖reflectionMask S m0 y0 i m‖ < 1 := fun i m ↦ by
    rw [norm_reflectionMask]; exact hy0 i m
  have hy0_mk : ∀ i m, ‖reflectionMask S mk y0 i m‖ < 1 := fun i m ↦ by
    rw [norm_reflectionMask]; exact hy0 i m
  have hy0_m0k : ∀ i m, ‖reflectionMask S m0 (reflectionMask S mk y0) i m‖ < 1 := fun i m ↦ by
    rw [norm_reflectionMask, norm_reflectionMask]; exact hy0 i m
  have hZ0_nz : trotterPartFn sys ε M y0 ≠ 0 := trotterPartFn_ne_zero hsys hε.le M hy0
  have hZm0_nz : trotterPartFn sys ε M (reflectionMask S m0 y0) ≠ 0 :=
    trotterPartFn_ne_zero hsys hε.le M hy0_m0
  have hZmk_nz : trotterPartFn sys ε M (reflectionMask S mk y0) ≠ 0 :=
    trotterPartFn_ne_zero hsys hε.le M hy0_mk
  have hA_norm : ‖A‖ ≤ 1 := by
    dsimp only [A]
    rw [trotterPartFn_reflectionMask_div_eq sys S ε h m0,
      trotterPartFn_reflectionMask_div_eq sys S ε h mk, norm_mul]
    have h1 := norm_trotterMomentOne_le sys S ε h (by omega : 1 ≤ M)
    exact (mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hu_eq : trotterCorrLogDiff sys S ε h M k =
      trotterLogPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) +
        trotterLogPartFn sys ε M y0 -
        trotterLogPartFn sys ε M (reflectionMask S m0 y0) -
        trotterLogPartFn sys ε M (reflectionMask S mk y0) :=
    trotterCorrLogDiff_eq sys S ε h hk
  have hexp_uk : Complex.exp (trotterCorrLogDiff sys S ε h M k) =
      (trotterPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) *
          trotterPartFn sys ε M y0) /
        (trotterPartFn sys ε M (reflectionMask S m0 y0) *
          trotterPartFn sys ε M (reflectionMask S mk y0)) := by
    rw [hu_eq, Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
      exp_trotterLogPartFn hsys hε.le M hy0_m0k, exp_trotterLogPartFn hsys hε.le M hy0,
      exp_trotterLogPartFn hsys hε.le M hy0_m0, exp_trotterLogPartFn hsys hε.le M hy0_mk,
      div_div]
  have hcorr_eq : trotterCorr sys S ε h M k =
      trotterPartFn sys ε M (reflectionMask S m0 (reflectionMask S mk y0)) /
          trotterPartFn sys ε M y0 -
        (trotterPartFn sys ε M (reflectionMask S m0 y0) / trotterPartFn sys ε M y0) *
          (trotterPartFn sys ε M (reflectionMask S mk y0) / trotterPartFn sys ε M y0) :=
    trotterCorr_eq_trotterPartFn sys S ε h hk1 hkM
  refine ⟨A, hA_norm, ?_⟩
  rw [hcorr_eq, hexp_uk]
  dsimp only [A]
  field_simp [hZ0_nz, hZm0_nz, hZmk_nz]

/-- **Lemma (`lem:correlator_reduction`, linear bound)**: whenever `‖u_k‖ ≤ 1`,
`‖f_{S,ε}(k)‖ ≤ 2 * ‖u_k‖`. (See also `norm_trotterCorr_le` in `HolderMoments` for `≤ 2`.) -/
theorem norm_trotterCorr_le_two_mul_logDiff {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) (hu : ‖trotterCorrLogDiff sys S ε h M k‖ ≤ 1) :
    ‖trotterCorr sys S ε h M k‖ ≤ 2 * ‖trotterCorrLogDiff sys S ε h M k‖ := by
  obtain ⟨A, hA, hcorr⟩ := trotterCorr_eq_mul_exp_sub_one hsys S hε hh hk1 hkM
  rw [hcorr, norm_mul]
  calc
    ‖A‖ * ‖Complex.exp (trotterCorrLogDiff sys S ε h M k) - 1‖
        ≤ 1 * (2 * ‖trotterCorrLogDiff sys S ε h M k‖) :=
          mul_le_mul hA (Complex.norm_exp_sub_one_le hu) (norm_nonneg _) zero_le_one
    _ = 2 * ‖trotterCorrLogDiff sys S ε h M k‖ := one_mul _

end ReflectionAndCorrelator

/-! ### Part 4: Borel-Carathéodory Modulus Bound on `log Z_ε(y)` -/

section LogModulusBound

variable {n : ℕ}

private lemma half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hprod : 1 ≤ (1 + x + x ^ 2 / 2) * (1 - x / 2) := by
    have h3 : 0 ≤ x * (2 - x ^ 2) / 4 := by nlinarith
    linarith
  have hmul : 1 ≤ Real.exp x * (1 - x / 2) :=
    hprod.trans (mul_le_mul_of_nonneg_right hsum (by linarith))
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hinv : Real.exp (-x) ≤ 1 - x / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexp_pos]
    simpa [mul_comm] using hmul
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2
    _ = 1 := Real.log_exp 1

/-- **Lemma (`lem:logZ_modulus`)**: for `ε h ≤ 2` and `∀ i m, ‖y i m‖ ≤ exp(-ε h / 2)`,
`‖trotterLogPartFn sys ε M y‖ ≤ 16 C_* / (ε h)` where `C_* = max n (6 M ε W)`. -/
theorem norm_trotterLogPartFn_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) {M : ℕ} (hM : 0 < M) (hεh : ε * h ≤ 2)
    {y : Fin n → Fin M → ℂ} (hy : ∀ i m, ‖y i m‖ ≤ Real.exp (-ε * h / 2)) :
    ‖trotterLogPartFn sys ε M y‖ ≤ 16 * constCStar sys ((M : ℝ) * ε) / (ε * h) := by
  let r : ℝ := Real.exp (-ε * h)
  let R : ℝ := Real.exp (-ε * h / 2)
  let μ : ℝ := 1 - R
  have hr0 : 0 < r := Real.exp_pos _
  have hR0 : 0 < R := Real.exp_pos _
  have hεh_pos : 0 < ε * h := mul_pos hε hh
  have hrR : r < R := Real.exp_lt_exp.mpr (by linarith)
  have hR1 : R < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hμ_pos : 0 < μ := sub_pos.mpr hR1
  let f : ℂ → ℂ := fun ζ ↦
    trotterLogPartFn sys ε M (fun i m ↦ ζ * (Real.exp (ε * h) : ℂ) * y i m)
  have hball_polydisc : ∀ w ∈ Metric.ball (0 : ℂ) R,
      ∀ i m, ‖w * (Real.exp (ε * h) : ℂ) * y i m‖ < 1 := by
    intro w hw i m
    have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
    have hprod_le : Real.exp (ε * h) * ‖y i m‖ ≤ R⁻¹ := by
      have h1 : Real.exp (ε * h) * ‖y i m‖ ≤ Real.exp (ε * h) * Real.exp (-ε * h / 2) :=
        mul_le_mul_of_nonneg_left (hy i m) (Real.exp_pos _).le
      have h2 : Real.exp (ε * h) * Real.exp (-ε * h / 2) = R⁻¹ := by
        dsimp only [R]
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1
        ring
      exact h1.trans_eq h2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_assoc]
    calc
      ‖w‖ * (Real.exp (ε * h) * ‖y i m‖) ≤ ‖w‖ * R⁻¹ :=
            mul_le_mul_of_nonneg_left hprod_le (norm_nonneg w)
      _ < R * R⁻¹ := mul_lt_mul_of_pos_right hwR (inv_pos.mpr hR0)
      _ = 1 := mul_inv_cancel₀ hR0.ne'
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    let L : ℂ → Fin n × Fin M → ℂ := fun ζ p ↦ ζ * (Real.exp (ε * h) : ℂ) * y p.1 p.2
    have hL_diff : Differentiable ℂ L :=
      differentiable_pi.mpr fun p ↦ (differentiable_id.mul_const _).mul_const _
    have hmaps : Set.MapsTo L (Metric.ball (0 : ℂ) R) (openPolydisc (Fin n × Fin M)) :=
      fun w hw ↦ mem_openPolydisc.mpr fun p ↦ hball_polydisc w hw p.1 p.2
    exact (differentiableOn_trotterLogPartFn hsys hε.le M).comp hL_diff.differentiableOn hmaps
  let M_re : ℝ := (n : ℝ) * Real.log 2 + 3 * ((M : ℝ) * ε) * sys.bondWeight
  have hf_re : ∀ w ∈ Metric.ball (0 : ℂ) R, (f w).re ≤ M_re := by
    intro w hw
    have hball := hball_polydisc w hw
    have hexp_eq : Complex.exp (f w) =
        trotterPartFn sys ε M (fun i m ↦ w * (Real.exp (ε * h) : ℂ) * y i m) :=
      exp_trotterLogPartFn hsys hε.le M hball
    have hnorm_le := norm_trotterPartFn_le hsys hε.le hM (fun i m ↦ (hball i m).le)
    rw [← hexp_eq, Complex.norm_exp] at hnorm_le
    have hM_eq : (2 : ℝ) ^ n * Real.exp (3 * ((M : ℝ) * ε) * sys.bondWeight) = Real.exp M_re := by
      dsimp only [M_re]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log zero_lt_two]
    rw [hM_eq] at hnorm_le
    exact Real.exp_le_exp.mp hnorm_le
  have hz_mem : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hbc := Complex.norm_le_borelCaratheodory_closedBall hr0.le hrR hf_diff hf_re hz_mem
  have hfz : f (r : ℂ) = trotterLogPartFn sys ε M y := by
    dsimp only [f, r]
    congr 1
    ext i m
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hf0 : ‖f 0‖ ≤ 3 * ((M : ℝ) * ε) * sys.bondWeight := by
    have h0 : f 0 = trotterLogPartFn sys ε M 0 := by
      dsimp only [f]
      simp
      rfl
    rw [h0, trotterLogPartFn_zero]
    exact abs_log_trotterPartFn_zero_le hsys hε.le hM
  have hM_re_nn : 0 ≤ M_re := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hW : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
    positivity
  have hRr_pos : 0 < R - r := sub_pos.mpr hrR
  have hRr_eq : R - r = R * μ := by
    dsimp only [μ, R, r]
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have hr_eq : r = R * R := by
    dsimp only [R, r]
    rw [← Real.exp_add]
    congr 1
    ring
  have hterm1 : 2 * r / (R - r) * M_re ≤ 2 * M_re / μ := by
    have hcoef : 2 * r / (R - r) ≤ 2 / μ := by
      rw [hRr_eq, hr_eq, show 2 * (R * R) = R * (2 * R) by ring, mul_div_mul_left _ _ hR0.ne']
      exact div_le_div_of_nonneg_right (by linarith) hμ_pos.le
    calc
      2 * r / (R - r) * M_re ≤ (2 / μ) * M_re :=
            mul_le_mul_of_nonneg_right hcoef hM_re_nn
      _ = 2 * M_re / μ := by ring
  have hterm2 : (R + r) / (R - r) * ‖f 0‖ ≤ 2 * (3 * ((M : ℝ) * ε) * sys.bondWeight) / μ := by
    have hcoef : (R + r) / (R - r) ≤ 2 / μ := by
      rw [hRr_eq, hr_eq, show R + R * R = R * (1 + R) by ring, mul_div_mul_left _ _ hR0.ne']
      exact div_le_div_of_nonneg_right (by linarith) hμ_pos.le
    have hf0_mul : (R + r) / (R - r) * ‖f 0‖ ≤
        (R + r) / (R - r) * (3 * ((M : ℝ) * ε) * sys.bondWeight) :=
      mul_le_mul_of_nonneg_left hf0 (div_nonneg (by positivity) hRr_pos.le)
    have hW : 0 ≤ sys.bondWeight := hsys.bondWeight_nonneg
    have hprod_pos : 0 ≤ 3 * ((M : ℝ) * ε) * sys.bondWeight := by positivity
    calc
      (R + r) / (R - r) * ‖f 0‖
          ≤ (R + r) / (R - r) * (3 * ((M : ℝ) * ε) * sys.bondWeight) := hf0_mul
      _ ≤ (2 / μ) * (3 * ((M : ℝ) * ε) * sys.bondWeight) :=
            mul_le_mul_of_nonneg_right hcoef hprod_pos
      _ = 2 * (3 * ((M : ℝ) * ε) * sys.bondWeight) / μ := by ring
  have hC_ge : M_re + 3 * ((M : ℝ) * ε) * sys.bondWeight ≤
      2 * constCStar sys ((M : ℝ) * ε) := by
    rw [constCStar_def]
    have hn_le : (n : ℝ) * Real.log 2 ≤ (n : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg n) log_two_le_one
    have hn_max : (n : ℝ) ≤ max (n : ℝ) (6 * ((M : ℝ) * ε) * sys.bondWeight) := le_max_left _ _
    have hW_max : 6 * ((M : ℝ) * ε) * sys.bondWeight ≤
        max (n : ℝ) (6 * ((M : ℝ) * ε) * sys.bondWeight) := le_max_right _ _
    dsimp only [M_re]
    linarith
  have hμ_ge : ε * h / 4 ≤ μ := by
    have h_half := half_le_one_sub_exp_neg (x := ε * h / 2) (by linarith) (by linarith)
    dsimp only [μ, R]
    rwa [show -(ε * h / 2) = -ε * h / 2 by ring,
      show (ε * h / 2) / 2 = ε * h / 4 by ring] at h_half
  have hC_nn : 0 ≤ constCStar sys ((M : ℝ) * ε) := by
    rw [constCStar_def]
    exact le_trans (Nat.cast_nonneg n) (le_max_left _ _)
  rw [hfz] at hbc
  calc
    ‖trotterLogPartFn sys ε M y‖
        ≤ 2 * r / (R - r) * M_re + (R + r) / (R - r) * ‖f 0‖ := hbc
    _ ≤ 2 * M_re / μ + 2 * (3 * ((M : ℝ) * ε) * sys.bondWeight) / μ :=
          add_le_add hterm1 hterm2
    _ = 2 * (M_re + 3 * ((M : ℝ) * ε) * sys.bondWeight) / μ := by ring
    _ ≤ 2 * (2 * constCStar sys ((M : ℝ) * ε)) / μ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC_ge zero_le_two) hμ_pos.le
    _ = 4 * constCStar sys ((M : ℝ) * ε) / μ := by ring
    _ ≤ 4 * constCStar sys ((M : ℝ) * ε) / (ε * h / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hμ_ge
    _ = 16 * constCStar sys ((M : ℝ) * ε) / (ε * h) := by ring

end LogModulusBound

end Papers.arxiv_2607_10765
