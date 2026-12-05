module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakhar Godara, Pang Shiang Tay, Marcelo G.
   Mattar, "Beyond DSA: Conjugacy-based Comparison of Dynamical Systems", arXiv:2607.04493 (v1),
   https://arxiv.org/abs/2607.04493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2607_04493.ConjugacyKoopman
public import Papers.arxiv_2607_04493.PopulationAndCompleteLimit

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unitary Operators vs. Composition Operators (Appendices A and C)

This module formalizes Appendix A (`\label{app:unitary_not_composition}`) and Appendix C
(`\label{app:when_is_P_unitary?}`) of Godara, Tay, and Mattar, *"Beyond DSA: Conjugacy-based
Comparison of Dynamical Systems"* (`arXiv:2607.04493v1`).

## Main declarations

* `Papers.«arxiv-2607.04493».symmIccLebesgue`, `Papers.«arxiv-2607.04493».unitIccLebesgue`:
  Lebesgue measure restricted to $[-1, 1]$ and $[0, 1]$.
* `Papers.«arxiv-2607.04493».legendreE1`, `Papers.«arxiv-2607.04493».legendreE2`,
  `Papers.«arxiv-2607.04493».e1L2`, `Papers.«arxiv-2607.04493».e2L2`,
  `Papers.«arxiv-2607.04493».legendreV`, `Papers.«arxiv-2607.04493».basisV`,
  `Papers.«arxiv-2607.04493».unitarySwapV`, `Papers.«arxiv-2607.04493».unitarySwapMatrix`,
  `Papers.«arxiv-2607.04493».not_exists_compOp_eq_unitarySwap`: Appendix A witness showing a
  unitary swap on $\mathrm{span}\{1, x\} \subset L^2([-1, 1])$ fails product preservation and is
  induced by no map $h : \mathbb{R} \to \mathbb{R}$.
* `Papers.«arxiv-2607.04493».conjTranspose_mul_toMatrix_eq_one_iff`,
  `Papers.«arxiv-2607.04493».rowMatrix_mul_conjTranspose_eq_one_iff`,
  `Papers.«arxiv-2607.04493».toMatrix_mem_unitaryGroup_iff`,
  `Papers.«arxiv-2607.04493».inner_map_map_iff_hilbertBasis`: matrix and Hilbert-basis
  characterizations of operator isometry and unitarity.
* `Papers.«arxiv-2607.04493».measurePreserving_iff_forall_memLp_sq_integral`,
  `Papers.«arxiv-2607.04493».inner_compositionCLMOfHasBoundedPullback_iff_measurePreserving`,
  `Papers.«arxiv-2607.04493».isometry_compositionCLMOfHasBoundedPullback_iff_measurePreserving`,
  `Papers.«arxiv-2607.04493».unitary_compositionCLMOfHasBoundedPullback_iff_measurePreserving`:
  $L^2$ pullback isometry/unitarity iff $h_\# \mu_X = \mu_Y$.
* `Papers.«arxiv-2607.04493».measurePreserving_restrict_iff_abs_det_fderiv_ae_eq_one`,
  `Papers.«arxiv-2607.04493».measurePreserving_restrict_iff_abs_deriv_ae_eq_one`:
  Lebesgue Jacobian characterization $|\det Dh(x)| = 1$ a.e.
* `Papers.«arxiv-2607.04493».measurePreserving_affineMap1D_iff`,
  `Papers.«arxiv-2607.04493».affinePullbackCLM_mem_unitary_iff`,
  `Papers.«arxiv-2607.04493».bijOn_sinePerturb`,
  `Papers.«arxiv-2607.04493».measurePreserving_sinePerturb_iff`,
  `Papers.«arxiv-2607.04493».sinePerturbPullbackCLM_mem_unitary_iff`,
  `Papers.«arxiv-2607.04493».mirrorCompEquiv`,
  `Papers.«arxiv-2607.04493».mirrorCompCLM_mem_unitary`,
  `Papers.«arxiv-2607.04493».mirrorCompEquiv_matrix_reflected_eq_one`,
  `Papers.«arxiv-2607.04493».mirrorCompEquiv_matrix_parity_eq_diagonal`: the three Appendix C
  examples (affine, sine-perturbed, and mirror reflection).

## Source correspondence

* Appendix A (`\label{app:unitary_not_composition}`) $\leftrightarrow$ Section 1.
* Appendix C (`\label{app:when_is_P_unitary?}`) $\leftrightarrow$ Sections 2–5.
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Matrix ENNReal ComplexConjugate

namespace Papers.arxiv_2607_04493

/-! ### 1. Appendix A: A Unitary Operator on $L^2([-1, 1])$ That Is Not a Composition Operator -/

section AppendixA

/-- Lebesgue measure restricted to the symmetric interval $[-1, 1]$. -/
noncomputable def symmIccLebesgue : Measure ℝ :=
  volume.restrict (Set.Icc (-1 : ℝ) 1)

theorem symmIccLebesgue_def : symmIccLebesgue = volume.restrict (Set.Icc (-1 : ℝ) 1) := by
  rfl

local instance instIsFiniteMeasureSymmIccLebesgue : IsFiniteMeasure symmIccLebesgue := by
  rw [symmIccLebesgue_def]; infer_instance

theorem isFiniteMeasure_symmIccLebesgue : IsFiniteMeasure symmIccLebesgue := inferInstance

private lemma integral_symmIccLebesgue (f : ℝ → ℝ) :
    ∫ x, f x ∂symmIccLebesgue = ∫ x in (-1 : ℝ)..1, f x := by
  rw [symmIccLebesgue_def, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- First orthonormal basis function $e_1(x) = 1 / \sqrt{2}$ on $[-1, 1]$. -/
noncomputable def legendreE1 (_x : ℝ) : ℝ := 1 / Real.sqrt 2

theorem legendreE1_def (x : ℝ) : legendreE1 x = 1 / Real.sqrt 2 := by rfl

@[simp, grind =]
theorem legendreE1_apply (x : ℝ) : legendreE1 x = 1 / Real.sqrt 2 := by rfl

/-- Second orthonormal basis function $e_2(x) = \sqrt{3 / 2}\, x$ on $[-1, 1]$. -/
noncomputable def legendreE2 (x : ℝ) : ℝ := Real.sqrt (3 / 2) * x

theorem legendreE2_def (x : ℝ) : legendreE2 x = Real.sqrt (3 / 2) * x := by rfl

@[simp, grind =]
theorem legendreE2_apply (x : ℝ) : legendreE2 x = Real.sqrt (3 / 2) * x := by rfl

private lemma memLp_of_continuous_symmIcc {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 symmIccLebesgue := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable ‖f x₀‖ ?_
  rw [symmIccLebesgue_def, ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun x hx ↦ hx₀ hx

theorem memLp_legendreE1 : MemLp legendreE1 2 symmIccLebesgue := memLp_const (1 / Real.sqrt 2)

theorem memLp_legendreE2 : MemLp legendreE2 2 symmIccLebesgue :=
  memLp_of_continuous_symmIcc (continuous_const.mul continuous_id)

theorem memLp_legendreE1_mul_legendreE2 : MemLp (legendreE1 * legendreE2) 2 symmIccLebesgue :=
  memLp_of_continuous_symmIcc (continuous_const.mul (continuous_const.mul continuous_id))

/-- The class of $e_1$ in $L^2([-1, 1])$. -/
noncomputable def e1L2 : Lp ℝ 2 symmIccLebesgue := memLp_legendreE1.toLp legendreE1

/-- The class of $e_2$ in $L^2([-1, 1])$. -/
noncomputable def e2L2 : Lp ℝ 2 symmIccLebesgue := memLp_legendreE2.toLp legendreE2

/-- The class of $e_1 e_2$ in $L^2([-1, 1])$. -/
noncomputable def e1MulE2L2 : Lp ℝ 2 symmIccLebesgue :=
  memLp_legendreE1_mul_legendreE2.toLp (legendreE1 * legendreE2)

/-- The $L^2([-1, 1])$ class of the constant observable $1$. -/
noncomputable def oneSymmIccL2 : Lp ℝ 2 symmIccLebesgue := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)

/-- The $L^2([-1, 1])$ class of the coordinate observable $x \mapsto x$. -/
noncomputable def idSymmIccL2 : Lp ℝ 2 symmIccLebesgue :=
  (memLp_of_continuous_symmIcc continuous_id).toLp id

theorem coeFn_e1L2 : ⇑e1L2 =ᵐ[symmIccLebesgue] legendreE1 := memLp_legendreE1.coeFn_toLp

theorem coeFn_e2L2 : ⇑e2L2 =ᵐ[symmIccLebesgue] legendreE2 := memLp_legendreE2.coeFn_toLp

theorem coeFn_e1MulE2L2 : ⇑e1MulE2L2 =ᵐ[symmIccLebesgue] (legendreE1 * legendreE2) :=
  memLp_legendreE1_mul_legendreE2.coeFn_toLp

private lemma integral_symm_id : ∫ x in (-1 : ℝ)..1, x = 0 := by
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
  norm_num

private lemma integral_symm_sq : ∫ x in (-1 : ℝ)..1, x ^ 2 = 2 / 3 := by
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
    fun x _ ↦ by convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.pow 2).intervalIntegrable _ _)]
  norm_num

/-- Normalization of $e_1$: $\langle e_1, e_1 \rangle_{L^2([-1, 1])} = 1$. -/
theorem inner_e1L2_e1L2 : ⟪e1L2, e1L2⟫_ℝ = 1 := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪(e1L2 : ℝ → ℝ) x, (e1L2 : ℝ → ℝ) x⟫_ℝ) =ᵐ[symmIccLebesgue]
      fun x ↦ legendreE1 x * legendreE1 x := by
    filter_upwards [coeFn_e1L2] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
  rw [integral_congr_ae hcongr, integral_symmIccLebesgue]
  have hfn : (fun x ↦ legendreE1 x * legendreE1 x) = fun _ ↦ (1 / 2 : ℝ) := by
    ext x
    simp only [legendreE1_apply, one_div, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hfn, intervalIntegral.integral_const]
  norm_num

/-- Orthogonality of $e_1$ and $e_2$: $\langle e_1, e_2 \rangle_{L^2([-1, 1])} = 0$. -/
@[simp]
theorem inner_e1L2_e2L2 : ⟪e1L2, e2L2⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪(e1L2 : ℝ → ℝ) x, (e2L2 : ℝ → ℝ) x⟫_ℝ) =ᵐ[symmIccLebesgue]
      fun x ↦ legendreE1 x * legendreE2 x := by
    filter_upwards [coeFn_e1L2, coeFn_e2L2] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, integral_symmIccLebesgue]
  have hfn : (fun x ↦ legendreE1 x * legendreE2 x) =
      fun x ↦ (1 / Real.sqrt 2 * Real.sqrt (3 / 2)) * x := by
    ext x; simp only [legendreE1_apply, legendreE2_apply]; ring
  rw [hfn, intervalIntegral.integral_const_mul, integral_symm_id, mul_zero]

@[simp]
theorem inner_e2L2_e1L2 : ⟪e2L2, e1L2⟫_ℝ = 0 := by rw [real_inner_comm, inner_e1L2_e2L2]

/-- Normalization of $e_2$: $\langle e_2, e_2 \rangle_{L^2([-1, 1])} = 1$. -/
theorem inner_e2L2_e2L2 : ⟪e2L2, e2L2⟫_ℝ = 1 := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪(e2L2 : ℝ → ℝ) x, (e2L2 : ℝ → ℝ) x⟫_ℝ) =ᵐ[symmIccLebesgue]
      fun x ↦ legendreE2 x * legendreE2 x := by
    filter_upwards [coeFn_e2L2] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
  rw [integral_congr_ae hcongr, integral_symmIccLebesgue]
  have hfn : (fun x ↦ legendreE2 x * legendreE2 x) = fun x ↦ (3 / 2 : ℝ) * x ^ 2 := by
    ext x
    simp only [legendreE2_apply]
    calc
      Real.sqrt (3 / 2) * x * (Real.sqrt (3 / 2) * x)
        = (Real.sqrt (3 / 2) * Real.sqrt (3 / 2)) * x ^ 2 := by ring
      _ = (3 / 2 : ℝ) * x ^ 2 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  rw [hfn, intervalIntegral.integral_const_mul, integral_symm_sq]
  norm_num

@[simp]
theorem norm_e1L2 : ‖e1L2‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), inner_e1L2_e1L2, RCLike.re_to_real, Real.sqrt_one]

@[simp]
theorem norm_e2L2 : ‖e2L2‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), inner_e2L2_e2L2, RCLike.re_to_real, Real.sqrt_one]

/-- The two-dimensional subspace $V = \mathrm{span}\{1, x\} = \mathrm{span}\{e_1, e_2\}$
inside $L^2([-1, 1])$. -/
noncomputable def legendreV : Submodule ℝ (Lp ℝ 2 symmIccLebesgue) :=
  Submodule.span ℝ {e1L2, e2L2}

theorem legendreV_def : legendreV = Submodule.span ℝ {e1L2, e2L2} := by rfl

theorem oneSymmIccL2_eq_smul_e1L2 : oneSymmIccL2 = Real.sqrt 2 • e1L2 := by
  refine Lp.ext ?_
  have hc : ⇑oneSymmIccL2 =ᵐ[symmIccLebesgue] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [hc, Lp.coeFn_smul (Real.sqrt 2) e1L2, coeFn_e1L2] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, legendreE1_apply, smul_eq_mul,
    mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]

theorem idSymmIccL2_eq_smul_e2L2 : idSymmIccL2 = Real.sqrt (2 / 3) • e2L2 := by
  refine Lp.ext ?_
  have hc : ⇑idSymmIccL2 =ᵐ[symmIccLebesgue] id :=
    (memLp_of_continuous_symmIcc continuous_id).coeFn_toLp
  filter_upwards [hc, Lp.coeFn_smul (Real.sqrt (2 / 3)) e2L2, coeFn_e2L2] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, legendreE2_apply, smul_eq_mul, id_eq, ← mul_assoc,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num

theorem legendreV_eq_span_one_x :
    legendreV = Submodule.span ℝ {oneSymmIccL2, idSymmIccL2} := by
  apply le_antisymm
  · rw [legendreV_def, Submodule.span_le]
    rintro v (rfl | rfl)
    · have h1 : e1L2 = (1 / Real.sqrt 2) • oneSymmIccL2 := by
        rw [oneSymmIccL2_eq_smul_e1L2, smul_smul,
          one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)), one_smul]
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have h2 : e2L2 = Real.sqrt (3 / 2) • idSymmIccL2 := by
        rw [idSymmIccL2_eq_smul_e2L2, smul_smul,
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        norm_num
      rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · rw [oneSymmIccL2_eq_smul_e1L2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [idSymmIccL2_eq_smul_e2L2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- $e_1$ viewed as an element of $V$. -/
noncomputable def e1V : legendreV := ⟨e1L2, Submodule.subset_span (by simp)⟩

/-- $e_2$ viewed as an element of $V$. -/
noncomputable def e2V : legendreV := ⟨e2L2, Submodule.subset_span (by simp)⟩

@[simp]
theorem coe_e1V : (e1V : Lp ℝ 2 symmIccLebesgue) = e1L2 := by rfl

@[simp]
theorem coe_e2V : (e2V : Lp ℝ 2 symmIccLebesgue) = e2L2 := by rfl

theorem orthonormal_e1V_e2V : Orthonormal ℝ ![e1V, e2V] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Submodule.coe_inner]

theorem span_e1V_e2V_eq_top : ⊤ ≤ Submodule.span ℝ (Set.range ![e1V, e2V]) := by
  rintro ⟨v, hv⟩ _
  have hv' := hv
  rw [legendreV_def, Submodule.mem_span_pair] at hv'
  rcases hv' with ⟨a, b, rfl⟩
  have hmem : a • e1V + b • e2V ∈ Submodule.span ℝ (Set.range ![e1V, e2V]) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
  have heq : (⟨a • e1L2 + b • e2L2, hv⟩ : legendreV) = a • e1V + b • e2V := Subtype.ext rfl
  exact heq ▸ hmem

/-- The orthonormal basis $\{e_1, e_2\}$ of $V = \mathrm{span}\{1, x\}$. -/
noncomputable def basisV : OrthonormalBasis (Fin 2) ℝ legendreV :=
  OrthonormalBasis.mk orthonormal_e1V_e2V span_e1V_e2V_eq_top

local instance instFiniteDimensionalLegendreV : FiniteDimensional ℝ legendreV :=
  Module.Finite.of_basis basisV.toBasis

local instance instCompleteSpaceLegendreV : CompleteSpace legendreV :=
  FiniteDimensional.completeSpace ℝ legendreV

@[simp]
theorem basisV_zero : basisV 0 = e1V := by simp [basisV]

@[simp]
theorem basisV_one : basisV 1 = e2V := by simp [basisV]

private noncomputable def euclideanSwapFinTwo :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ x (Equiv.swap (0 : Fin 2) 1 i))
  invFun x := WithLp.toLp 2 (fun i ↦ x (Equiv.swap (0 : Fin 2) 1 i))
  left_inv x := by ext i; simp [Equiv.swap_apply_self]
  right_inv x := by ext i; simp [Equiv.swap_apply_self]
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.swap (0 : Fin 2) 1) _ _ fun _ ↦ rfl

/-- The unitary swap operator $U : V \to V$ defined by $U e_1 = e_2$ and $U e_2 = e_1$
(`\label{app:unitary_not_composition}`). -/
noncomputable def unitarySwapV : legendreV ≃ₗᵢ[ℝ] legendreV :=
  basisV.repr.trans (euclideanSwapFinTwo.trans basisV.repr.symm)

@[simp]
theorem unitarySwapV_e1V : unitarySwapV e1V = e2V := by
  rw [← basisV_zero, ← basisV_one]
  simp only [unitarySwapV, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self]
  have hs : euclideanSwapFinTwo (EuclideanSpace.single 0 (1 : ℝ)) =
      EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanSwapFinTwo, PiLp.single_apply]
  rw [hs, OrthonormalBasis.repr_symm_single]

@[simp]
theorem unitarySwapV_e2V : unitarySwapV e2V = e1V := by
  rw [← basisV_zero, ← basisV_one]
  simp only [unitarySwapV, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self]
  have hs : euclideanSwapFinTwo (EuclideanSpace.single 1 (1 : ℝ)) =
      EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [euclideanSwapFinTwo, PiLp.single_apply]
  rw [hs, OrthonormalBasis.repr_symm_single]

theorem unitarySwapV_mem_unitary :
    (unitarySwapV : legendreV →L[ℝ] legendreV) ∈ unitary (legendreV →L[ℝ] legendreV) :=
  (Unitary.linearIsometryEquiv.symm unitarySwapV).property

theorem unitarySwapV_involutive (v : legendreV) : unitarySwapV (unitarySwapV v) = v := by
  have hv := basisV.sum_repr v
  rw [← hv]
  simp only [Fin.sum_univ_two, basisV_zero, basisV_one, map_add, map_smul,
    unitarySwapV_e1V, unitarySwapV_e2V]

theorem unitarySwapV_sq : (unitarySwapV : legendreV →L[ℝ] legendreV) ^ 2 = 1 := by
  ext1 v
  change unitarySwapV (unitarySwapV v) = v
  exact unitarySwapV_involutive v

/-- The matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ representing $U$ in the basis
$\{e_1, e_2\}$. -/
def unitarySwapMatrix : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]

theorem unitarySwapMatrix_def : unitarySwapMatrix = ![![0, 1], ![1, 0]] := by rfl

theorem toMatrixOrthonormal_unitarySwapV :
    LinearMap.toMatrixOrthonormal basisV (unitarySwapV : legendreV →ₗ[ℝ] legendreV) =
      unitarySwapMatrix := by
  ext i j
  rw [LinearMap.toMatrixOrthonormal_apply_apply]
  fin_cases i <;> fin_cases j <;> simp [unitarySwapMatrix, Submodule.coe_inner]

theorem unitarySwapMatrix_mem_orthogonalGroup :
    unitarySwapMatrix ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [unitarySwapMatrix]

@[simp]
theorem unitarySwapMatrix_sq : unitarySwapMatrix ^ 2 = 1 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [unitarySwapMatrix]

/-- Pointwise product identity $e_1 e_2 = \frac{1}{\sqrt{2}} e_2$
(`\label{app:unitary_not_composition}`). -/
theorem legendreE1_mul_legendreE2 :
    legendreE1 * legendreE2 = (1 / Real.sqrt 2) • legendreE2 := by
  ext x; rfl

theorem e1MulE2L2_eq : e1MulE2L2 = (1 / Real.sqrt 2) • e2L2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_e1MulE2L2, Lp.coeFn_smul (1 / Real.sqrt 2) e2L2, coeFn_e2L2] with
    x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]; rfl

/-- $e_1 e_2$ viewed as an element of $V$. -/
noncomputable def e1MulE2V : legendreV :=
  ⟨e1MulE2L2, by rw [e1MulE2L2_eq]; exact Submodule.smul_mem _ _ e2V.2⟩

@[simp]
theorem coe_e1MulE2V : (e1MulE2V : Lp ℝ 2 symmIccLebesgue) = e1MulE2L2 := by rfl

theorem unitarySwapV_e1MulE2V : unitarySwapV e1MulE2V = (1 / Real.sqrt 2) • e1V := by
  have heq : e1MulE2V = (1 / Real.sqrt 2) • e2V := Subtype.ext e1MulE2L2_eq
  rw [heq, map_smul, unitarySwapV_e2V]

theorem smul_e1L2_ne_smul_e2L2 : (1 / Real.sqrt 2) • e1L2 ≠ (1 / Real.sqrt 2) • e2L2 := by
  intro h
  have hin := congrArg (fun v : Lp ℝ 2 symmIccLebesgue ↦ ⟪e1L2, v⟫_ℝ) h
  simp only [inner_smul_right, inner_e1L2_e1L2, inner_e1L2_e2L2, mul_one, mul_zero] at hin
  exact one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) hin

/-- Failure of multiplicativity: $U(e_1 e_2) = \frac{1}{\sqrt{2}} e_1$ differs from
$(U e_1)(U e_2) = \frac{1}{\sqrt{2}} e_2$ in $L^2([-1, 1])$. -/
theorem unitarySwapV_not_mul_preserving :
    (unitarySwapV e1MulE2V : Lp ℝ 2 symmIccLebesgue) ≠ (1 / Real.sqrt 2) • e2L2 := by
  rw [unitarySwapV_e1MulE2V]; exact smul_e1L2_ne_smul_e2L2

/-- **Appendix A main theorem** (`\label{app:unitary_not_composition}`): NO map
$h : \mathbb{R} \to \mathbb{R}$ (measurable or otherwise) can realize `unitarySwapV` as a
composition operator $u \mapsto u \circ h$ on $\{e_1, e_2, e_1 e_2\}$ in $L^2([-1, 1])$. -/
theorem not_exists_compOp_eq_unitarySwap :
    ¬ ∃ h : ℝ → ℝ,
      (compOp h legendreE1 =ᵐ[symmIccLebesgue] ⇑(unitarySwapV e1V : Lp ℝ 2 symmIccLebesgue)) ∧
      (compOp h legendreE2 =ᵐ[symmIccLebesgue] ⇑(unitarySwapV e2V : Lp ℝ 2 symmIccLebesgue)) ∧
      (compOp h (legendreE1 * legendreE2) =ᵐ[symmIccLebesgue]
        ⇑(unitarySwapV e1MulE2V : Lp ℝ 2 symmIccLebesgue)) := by
  rintro ⟨h, h1, h2, h12⟩
  have hmul : compOp h (legendreE1 * legendreE2) =ᵐ[symmIccLebesgue]
      ⇑((1 / Real.sqrt 2) • e2L2) := by
    rw [compOp_mul]
    have h1' : compOp h legendreE1 =ᵐ[symmIccLebesgue] ⇑e2L2 := by
      simpa only [unitarySwapV_e1V, coe_e2V] using h1
    have h2' : compOp h legendreE2 =ᵐ[symmIccLebesgue] ⇑e1L2 := by
      simpa only [unitarySwapV_e2V, coe_e1V] using h2
    filter_upwards [h1', h2', coeFn_e2L2, coeFn_e1L2,
      Lp.coeFn_smul (1 / Real.sqrt 2) e2L2] with x hx1 hx2 hxe2 hxe1 hxsmul
    rw [Pi.mul_apply, hx1, hx2, hxe2, hxe1, hxsmul, Pi.smul_apply, hxe2, smul_eq_mul, mul_comm]
    rfl
  have h12' : compOp h (legendreE1 * legendreE2) =ᵐ[symmIccLebesgue]
      ⇑((1 / Real.sqrt 2) • e1L2) := by
    simpa only [unitarySwapV_e1MulE2V, SetLike.val_smul, coe_e1V] using h12
  exact smul_e1L2_ne_smul_e2L2 (Lp.ext (h12'.symm.trans hmul))

/-- No quasi-measure-preserving map $h : \mathbb{R} \to \mathbb{R}$ on $[-1, 1]$ can make $L^2$
pullback agree with `unitarySwapV` on $V$. -/
theorem not_exists_quasiMeasurePreserving_eq_unitarySwap :
    ¬ ∃ h : ℝ → ℝ, QuasiMeasurePreserving h symmIccLebesgue symmIccLebesgue ∧
      (∀ (v : legendreV) (f : ℝ → ℝ),
        ⇑(v : Lp ℝ 2 symmIccLebesgue) =ᵐ[symmIccLebesgue] f →
        compOp h f =ᵐ[symmIccLebesgue] ⇑(unitarySwapV v : Lp ℝ 2 symmIccLebesgue)) := by
  rintro ⟨h, _, hh⟩
  exact not_exists_compOp_eq_unitarySwap
    ⟨h, hh e1V legendreE1 coeFn_e1L2, hh e2V legendreE2 coeFn_e2L2,
      hh e1MulE2V (legendreE1 * legendreE2) coeFn_e1MulE2L2⟩

end AppendixA

/-! ### 2. Appendix C: Matrix, Hilbert-Basis, and Operator Unitarity Characterizations -/

section OperatorUnitarity

/-- Entry formula for the column-basis matrix `LinearMap.toMatrix bY.toBasis bX.toBasis C`
in finite-dimensional orthonormal bases. -/
theorem toMatrix_orthonormalBasis_apply {𝕜 H_X H_Y ιX ιY : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y]
    [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (bX : OrthonormalBasis ιX 𝕜 H_X) (bY : OrthonormalBasis ιY 𝕜 H_Y)
    (C : H_Y →ₗ[𝕜] H_X) (i : ιX) (j : ιY) :
    LinearMap.toMatrix bY.toBasis bX.toBasis C i j = ⟪bX i, C (bY j)⟫_𝕜 := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, bX.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]

/-- The Gram matrix $M^* M$ of the column-basis matrix $M$ representing $C$ records the inner
products $\langle C \psi_j, C \psi_k \rangle_{\mathcal{H}_X}$. -/
theorem conjTranspose_mul_toMatrix_apply {𝕜 H_X H_Y ιX ιY : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y]
    [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (bX : OrthonormalBasis ιX 𝕜 H_X) (bY : OrthonormalBasis ιY 𝕜 H_Y)
    (C : H_Y →ₗ[𝕜] H_X) (j k : ιY) :
    ((LinearMap.toMatrix bY.toBasis bX.toBasis C)ᴴ *
      LinearMap.toMatrix bY.toBasis bX.toBasis C) j k = ⟪C (bY j), C (bY k)⟫_𝕜 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ i : ιX,
      (LinearMap.toMatrix bY.toBasis bX.toBasis C)ᴴ j i *
        LinearMap.toMatrix bY.toBasis bX.toBasis C i k =
        ⟪C (bY j), bX i⟫_𝕜 * ⟪bX i, C (bY k)⟫_𝕜 := fun i ↦ by
    rw [Matrix.conjTranspose_apply, toMatrix_orthonormalBasis_apply,
      toMatrix_orthonormalBasis_apply, RCLike.star_def, inner_conj_symm]
  simp_rw [hterm]
  exact bX.sum_inner_mul_inner (C (bY j)) (C (bY k))

/-- **Appendix C matrix characterization (column convention)** (`\label{app:when_is_P_unitary?}`):
for a matrix $M$ representing $C : \mathcal{H}_Y \to \mathcal{H}_X$ in orthonormal bases,
$M^* M = I$ if and only if $\langle C u, C v \rangle_X = \langle u, v \rangle_Y$ for all
$u, v$. -/
theorem conjTranspose_mul_toMatrix_eq_one_iff {𝕜 H_X H_Y ιX ιY : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y]
    [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (bX : OrthonormalBasis ιX 𝕜 H_X) (bY : OrthonormalBasis ιY 𝕜 H_Y)
    (C : H_Y →ₗ[𝕜] H_X) :
    (LinearMap.toMatrix bY.toBasis bX.toBasis C)ᴴ *
      LinearMap.toMatrix bY.toBasis bX.toBasis C = 1 ↔
      ∀ u v : H_Y, ⟪C u, C v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  constructor
  · intro hM u v
    have hu := bY.sum_repr' u
    have hv := bY.sum_repr' v
    conv_lhs => rw [← hu, ← hv]
    conv_rhs => rw [← hu, ← hv]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hjk := congrFun (congrFun hM k) j
    rw [conjTranspose_mul_toMatrix_apply, Matrix.one_apply] at hjk
    rw [hjk, bY.inner_eq_ite]
  · intro hinner
    ext j k
    rw [conjTranspose_mul_toMatrix_apply, hinner (bY j) (bY k), bY.inner_eq_ite, Matrix.one_apply]

/-- Row-convention matrix representation matching Section 2.4 (`C ψ_j = ∑ i, P j i • ϕ_i`):
$P P^* = I$ if and only if $\langle C u, C v \rangle_X = \langle u, v \rangle_Y$. -/
theorem rowMatrix_mul_conjTranspose_eq_one_iff {𝕜 H_X H_Y ιX ιY : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y]
    [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (bX : OrthonormalBasis ιX 𝕜 H_X) (bY : OrthonormalBasis ιY 𝕜 H_Y)
    (C : H_Y →ₗ[𝕜] H_X) (P : Matrix ιY ιX 𝕜)
    (hP : ∀ j : ιY, C (bY j) = ∑ i : ιX, P j i • bX i) :
    P * Pᴴ = 1 ↔ ∀ u v : H_Y, ⟪C u, C v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  classical
  have hP_eq : P = (LinearMap.toMatrix bY.toBasis bX.toBasis C)ᵀ := by
    ext j i
    rw [Matrix.transpose_apply, toMatrix_orthonormalBasis_apply, hP j, inner_sum]
    simp only [inner_smul_right, bX.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let M := LinearMap.toMatrix bY.toBasis bX.toBasis C
  have hrel : P * Pᴴ = 1 ↔ Mᴴ * M = 1 := by
    rw [hP_eq]
    constructor <;> intro h <;> ext j k <;>
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, mul_comm, Matrix.one_apply, apply_ite star,
        star_one, star_zero] using congrArg star (congrFun (congrFun h j) k)
  exact hrel.trans (conjTranspose_mul_toMatrix_eq_one_iff bX bY C)

/-- In matched finite dimensions (`OrthonormalBasis ι 𝕜 H_X`, `OrthonormalBasis ι 𝕜 H_Y`), the
coordinate matrix belongs to `Matrix.unitaryGroup ι 𝕜` iff $C$ preserves inner products. -/
theorem toMatrix_mem_unitaryGroup_iff {𝕜 H_X H_Y ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y]
    [Fintype ι] [DecidableEq ι]
    (bX : OrthonormalBasis ι 𝕜 H_X) (bY : OrthonormalBasis ι 𝕜 H_Y)
    (C : H_Y →ₗ[𝕜] H_X) :
    LinearMap.toMatrix bY.toBasis bX.toBasis C ∈ Matrix.unitaryGroup ι 𝕜 ↔
      ∀ u v : H_Y, ⟪C u, C v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    conjTranspose_mul_toMatrix_eq_one_iff bX bY C]

/-- In matched finite dimensions, an inner-product-preserving linear map $C : H_Y \to H_X$ is
surjective and induces a linear isometric equivalence `H_Y ≃ₗᵢ[𝕜] H_X`. -/
noncomputable def linearIsometryEquivOfInnerPreserving {𝕜 H_X H_Y ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y]
    [Fintype ι] [DecidableEq ι]
    (bX : OrthonormalBasis ι 𝕜 H_X) (bY : OrthonormalBasis ι 𝕜 H_Y)
    (C : H_Y →ₗ[𝕜] H_X) (hinner : ∀ u v : H_Y, ⟪C u, C v⟫_𝕜 = ⟪u, v⟫_𝕜) :
    H_Y ≃ₗᵢ[𝕜] H_X := by
  let M := LinearMap.toMatrix bY.toBasis bX.toBasis C
  have hM : Mᴴ * M = 1 := (conjTranspose_mul_toMatrix_eq_one_iff bX bY C).mpr hinner
  have hMM : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
  let Cinv : H_X →ₗ[𝕜] H_Y := (LinearMap.toMatrix bX.toBasis bY.toBasis).symm Mᴴ
  have hlinv : Cinv.comp C = LinearMap.id := by
    apply (LinearMap.toMatrix bY.toBasis bY.toBasis).injective
    rw [LinearMap.toMatrix_comp bY.toBasis bX.toBasis bY.toBasis, LinearEquiv.apply_symm_apply,
      LinearMap.toMatrix_id]
    exact hM
  have hrinv : C.comp Cinv = LinearMap.id := by
    apply (LinearMap.toMatrix bX.toBasis bX.toBasis).injective
    rw [LinearMap.toMatrix_comp bX.toBasis bY.toBasis bX.toBasis, LinearEquiv.apply_symm_apply,
      LinearMap.toMatrix_id]
    exact hMM
  exact LinearEquiv.isometryOfInner
    { C with
      invFun := Cinv
      left_inv := fun u ↦ LinearMap.congr_fun hlinv u
      right_inv := fun v ↦ LinearMap.congr_fun hrinv v }
    hinner

/-- On inner product spaces with a `HilbertBasis`, a bounded linear operator
$C : \mathcal{H}_Y \toL[\mathbb{k}] \mathcal{H}_X$ preserves all inner products iff the image of
the Hilbert basis `bY` is orthonormal. -/
theorem inner_map_map_iff_hilbertBasis {𝕜 H_X H_Y ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_X] [InnerProductSpace 𝕜 H_X]
    [NormedAddCommGroup H_Y] [InnerProductSpace 𝕜 H_Y]
    (bY : HilbertBasis ι 𝕜 H_Y) (C : H_Y →L[𝕜] H_X) :
    (∀ u v : H_Y, ⟪C u, C v⟫_𝕜 = ⟪u, v⟫_𝕜) ↔ Orthonormal 𝕜 (fun i ↦ C (bY i)) := by
  classical
  constructor
  · intro hinner
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner (bY i) (bY j)]
    exact orthonormal_iff_ite.mp bY.orthonormal i j
  · intro hortho u v
    have hCu : HasSum (fun i ↦ bY.repr u i • C (bY i)) (C u) := by
      simpa only [map_smul] using (bY.hasSum_repr u).mapL C
    have hCv : HasSum (fun j ↦ bY.repr v j • C (bY j)) (C v) := by
      simpa only [map_smul] using (bY.hasSum_repr v).mapL C
    have hin : HasSum (fun i ↦ ⟪bY.repr u i • C (bY i), C v⟫_𝕜) ⟪C u, C v⟫_𝕜 :=
      hCu.mapL (innerSLFlip 𝕜 (C v))
    have hin_simp : HasSum (fun i ↦ star (bY.repr u i) * bY.repr v i) ⟪C u, C v⟫_𝕜 := by
      refine hin.congr_fun fun i ↦ ?_
      rw [inner_smul_left]
      have hterm : HasSum (fun j ↦ ⟪C (bY i), bY.repr v j • C (bY j)⟫_𝕜)
          ⟪C (bY i), C v⟫_𝕜 := hCv.mapL (innerSL 𝕜 (C (bY i)))
      have hterm_single : HasSum (fun j ↦ if j = i then bY.repr v j else 0)
          ⟪C (bY i), C v⟫_𝕜 := by
        refine hterm.congr_fun fun j ↦ ?_
        rw [inner_smul_right, orthonormal_iff_ite.mp hortho i j]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      have hsum_single : HasSum (fun j ↦ if j = i then bY.repr v j else 0) (bY.repr v i) := by
        convert hasSum_ite_eq i (bY.repr v i) using 2 with j
        by_cases hji : j = i <;> simp [hji]
      rw [hterm_single.unique hsum_single, starRingEnd_apply]
    have hY_sum : HasSum (fun i ↦ star (bY.repr u i) * bY.repr v i) ⟪u, v⟫_𝕜 := by
      refine (bY.hasSum_inner_mul_inner u v).congr_fun fun i ↦ ?_
      rw [bY.repr_apply_apply, bY.repr_apply_apply, RCLike.star_def, inner_conj_symm]
    exact hin_simp.unique hY_sum

/-- A bounded endomorphism $C : \mathcal{H} \toL[\mathbb{k}] \mathcal{H}$ on a Hilbert space is
unitary iff it preserves inner products and is surjective. -/
theorem mem_unitary_iff_inner_and_surjective {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (C : H →L[𝕜] H) :
    C ∈ unitary (H →L[𝕜] H) ↔
      (∀ u v : H, ⟪C u, C v⟫_𝕜 = ⟪u, v⟫_𝕜) ∧ Function.Surjective C := by
  constructor
  · intro hC
    let e := Unitary.linearIsometryEquiv ⟨C, hC⟩
    have he : (e : H →L[𝕜] H) = C := Unitary.coe_linearIsometryEquiv_apply ⟨C, hC⟩
    refine ⟨fun u v ↦ by rw [← he]; exact e.inner_map_map u v, fun y ↦ ?_⟩
    exact ⟨e.symm y, by rw [← he]; exact e.apply_symm_apply y⟩
  · rintro ⟨hinner, hsurj⟩
    have hnorm : ∀ z : H, ‖C z‖ = ‖z‖ := (LinearMap.norm_map_iff_inner_map_map C).mpr hinner
    have hinj : Function.Injective C := fun x y hxy ↦
      sub_eq_zero.mp (norm_eq_zero.mp
        (by rw [← hnorm (x - y), map_sub, hxy, sub_self, norm_zero]))
    let eIso : H ≃ₗᵢ[𝕜] H :=
      LinearEquiv.isometryOfInner (LinearEquiv.ofBijective C.toLinearMap ⟨hinj, hsurj⟩) hinner
    have he : (eIso : H →L[𝕜] H) = C := by ext; rfl
    have hmem := (Unitary.linearIsometryEquiv.symm eIso).property
    rwa [Unitary.coe_symm_linearIsometryEquiv_apply, he] at hmem

end OperatorUnitarity

/-! ### 3. Appendix C: $L^2$ Pullback Isometry $\iff$ Measure-Preserving -/

section L2MeasurePreserving

private theorem measure_lt_top_of_memLp_indicator_one {𝕜 X : Type*} [RCLike 𝕜]
    [MeasurableSpace X] {μ : Measure X} {t : Set X} (ht : MeasurableSet t)
    (hm : MemLp (t.indicator (fun _ ↦ (1 : 𝕜))) 2 μ) : μ t < ⊤ := by
  have helt : eLpNorm (t.indicator (fun _ ↦ (1 : 𝕜))) 2 μ < ⊤ := hm.eLpNorm_lt_top
  rw [eLpNorm_indicator_const ht.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top,
    show ‖(1 : 𝕜)‖ₑ = 1 by simp, one_mul,
    show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at helt
  by_contra hge
  rw [top_unique (not_lt.mp hge), ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at helt
  exact lt_irrefl ⊤ helt

private theorem measurePreserving_of_preimage_eq_of_lt_top {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y} [SigmaFinite μY]
    {h : X → Y} (hhm : Measurable h)
    (hfin : ∀ s : Set Y, MeasurableSet s → μY s < ⊤ → μX (h ⁻¹' s) = μY s) :
    MeasurePreserving h μX μY := by
  refine ⟨hhm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hhm hs]
  have hs_eq : s = ⋃ i : ℕ, s ∩ spanningSets μY i := by
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  have hpre_eq : h ⁻¹' s = ⋃ i : ℕ, h ⁻¹' (s ∩ spanningSets μY i) := by
    conv_lhs => rw [hs_eq]
    exact Set.preimage_iUnion
  have hmono1 : Monotone fun i : ℕ ↦ s ∩ spanningSets μY i :=
    fun i j hij ↦ Set.inter_subset_inter_right s (spanningSets_mono hij)
  have hmono2 : Monotone fun i : ℕ ↦ h ⁻¹' (s ∩ spanningSets μY i) :=
    fun i j hij ↦ Set.preimage_mono (hmono1 hij)
  rw [hpre_eq, hmono2.measure_iUnion]
  conv_rhs => rw [hs_eq, hmono1.measure_iUnion]
  refine congrArg iSup (funext fun i ↦ hfin _ (hs.inter (measurableSet_spanningSets μY i)) ?_)
  exact (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μY i)

/-- **Appendix C equivalence (`[RCLike 𝕜]`)**: for measurable $h : X \to Y$ with $\sigma$-finite
target measure $\mu_Y$, the pullback $u \mapsto u \circ h$ preserves $L^2$ membership and $L^2$
norm squared iff $h_\# \mu_X = \mu_Y$. -/
theorem measurePreserving_iff_forall_memLp_norm_sq_integral {𝕜 X Y : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [MeasurableSpace Y] (μX : Measure X) (μY : Measure Y) [SigmaFinite μY]
    {h : X → Y} (hhm : Measurable h) :
    (∀ u : Y → 𝕜, MemLp u 2 μY →
      MemLp (u ∘ h) 2 μX ∧ ∫ x, ‖u (h x)‖ ^ 2 ∂μX = ∫ y, ‖u y‖ ^ 2 ∂μY) ↔
      MeasurePreserving h μX μY := by
  constructor
  · intro H
    refine measurePreserving_of_preimage_eq_of_lt_top hhm fun s hs hlt ↦ ?_
    let u : Y → 𝕜 := s.indicator (fun _ ↦ 1)
    have hu : MemLp u 2 μY := memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hlt.ne)
    obtain ⟨huh, hint⟩ := H u hu
    have hcomp : (u ∘ h) = (h ⁻¹' s).indicator (fun _ ↦ (1 : 𝕜)) := by
      ext x; by_cases hx : h x ∈ s <;> simp [u, hx]
    have hpre_lt : μX (h ⁻¹' s) < ⊤ :=
      measure_lt_top_of_memLp_indicator_one (hhm hs) (hcomp ▸ huh)
    have hlhs : ∫ x, ‖u (h x)‖ ^ 2 ∂μX = μX.real (h ⁻¹' s) := by
      have hfn : (fun x ↦ ‖u (h x)‖ ^ 2) = (h ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : h x ∈ s <;> simp [u, hx]
      rw [hfn]; exact integral_indicator_one (hhm hs)
    have hrhs : ∫ y, ‖u y‖ ^ 2 ∂μY = μY.real s := by
      have hfn : (fun y ↦ ‖u y‖ ^ 2) = s.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : y ∈ s <;> simp [u, hy]
      rw [hfn]; exact integral_indicator_one hs
    rw [hlhs, hrhs] at hint
    exact (ENNReal.toReal_eq_toReal_iff' hpre_lt.ne hlt.ne).mp hint
  · intro hh u hu
    have hu_meas : AEStronglyMeasurable u (μX.map h) := hh.map_eq.symm ▸ hu.aestronglyMeasurable
    have huh : MemLp (u ∘ h) 2 μX :=
      (memLp_map_measure_iff hu_meas hhm.aemeasurable).mp (hh.map_eq.symm ▸ hu)
    refine ⟨huh, ?_⟩
    have hint_meas : AEStronglyMeasurable (fun y ↦ ‖u y‖ ^ 2) (μX.map h) :=
      hh.map_eq.symm ▸ (hu.aestronglyMeasurable.norm.pow 2)
    rw [← hh.map_eq]
    exact (integral_map hhm.aemeasurable hint_meas).symm

/-- Real-valued version of `measurePreserving_iff_forall_memLp_norm_sq_integral`:
$\int_X u(h(x))^2\,d\mu_X(x) = \int_Y u(y)^2\,d\mu_Y(y)$ for all $u \in L^2(\mu_Y)$ iff
$h_\# \mu_X = \mu_Y$. -/
theorem measurePreserving_iff_forall_memLp_sq_integral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μX : Measure X) (μY : Measure Y) [SigmaFinite μY]
    {h : X → Y} (hhm : Measurable h) :
    (∀ u : Y → ℝ, MemLp u 2 μY →
      MemLp (u ∘ h) 2 μX ∧ ∫ x, (u (h x)) ^ 2 ∂μX = ∫ y, u y ^ 2 ∂μY) ↔
      MeasurePreserving h μX μY := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    measurePreserving_iff_forall_memLp_norm_sq_integral (𝕜 := ℝ) μX μY hhm

/-- For a bounded composition operator $\mathcal{C}_h : L^2(Y, \mu_Y) \to L^2(X, \mu_X)$ coming
from `HasBoundedPullback`, $\mathcal{C}_h$ preserves inner products iff $h_\# \mu_X = \mu_Y$. -/
theorem inner_compositionCLMOfHasBoundedPullback_iff_measurePreserving {𝕜 X Y : Type*}
    [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    [SigmaFinite μY] {h : X → Y} {C : ℝ} (hh : HasBoundedPullback μX μY h C) :
    (∀ u v : Lp 𝕜 2 μY,
      ⟪compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u,
        compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh v⟫_𝕜 = ⟪u, v⟫_𝕜) ↔
      MeasurePreserving h μX μY := by
  constructor
  · intro hinner
    refine measurePreserving_of_preimage_eq_of_lt_top hh.measurable fun s hs hlt ↦ ?_
    let u : Lp 𝕜 2 μY := indicatorConstLp 2 hs hlt.ne (1 : 𝕜)
    let Chu := compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u
    have hcomp : ⇑Chu =ᵐ[μX] (h ⁻¹' s).indicator (fun _ ↦ (1 : 𝕜)) := by
      have hae1 := coeFn_compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u
      have hae2 := hh.quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (μ := μY) (hs := hs) (hμs := hlt.ne) (c := (1 : 𝕜)))
      filter_upwards [hae1, hae2] with x hx1 hx2
      change Chu x = (h ⁻¹' s).indicator (fun _ ↦ (1 : 𝕜)) x
      have hx2' : u (h x) = s.indicator (fun _ ↦ (1 : 𝕜)) (h x) := hx2
      rw [hx1, hx2']
      by_cases hx : h x ∈ s <;> simp [hx]
    have hmem : MemLp ((h ⁻¹' s).indicator (fun _ ↦ (1 : 𝕜))) 2 μX :=
      (Lp.memLp Chu).ae_eq hcomp
    have hpre_lt : μX (h ⁻¹' s) < ⊤ :=
      measure_lt_top_of_memLp_indicator_one (hh.measurable hs) hmem
    have hnorm_sq : ‖Chu‖ ^ 2 = ‖u‖ ^ 2 := by
      have hnorm := (LinearMap.norm_map_iff_inner_map_map
        (compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh)).mpr hinner u
      exact congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    have hChu_norm : ‖Chu‖ ^ 2 = μX.real (h ⁻¹' s) := by
      have hChu_eq : Chu = hmem.toLp ((h ⁻¹' s).indicator (fun _ ↦ (1 : 𝕜))) :=
        Lp.ext (hcomp.trans hmem.coeFn_toLp.symm)
      rw [hChu_eq, hmem.norm_toLp_sq]
      have hfn : (fun x ↦ ‖(h ⁻¹' s).indicator (fun _ ↦ (1 : 𝕜)) x‖ ^ 2) =
          (h ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : h x ∈ s <;> simp [hx]
      rw [hfn]; exact integral_indicator_one (hh.measurable hs)
    have hu_norm : ‖u‖ ^ 2 = μY.real s := by
      have hu_mem : MemLp (s.indicator (fun _ ↦ (1 : 𝕜))) 2 μY :=
        memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hlt.ne)
      have hu_eq : u = hu_mem.toLp (s.indicator (fun _ ↦ (1 : 𝕜))) :=
        Lp.ext ((indicatorConstLp_coeFn (p := 2) (μ := μY) (hs := hs) (hμs := hlt.ne)
          (c := (1 : 𝕜))).trans hu_mem.coeFn_toLp.symm)
      rw [hu_eq, hu_mem.norm_toLp_sq]
      have hfn : (fun y ↦ ‖s.indicator (fun _ ↦ (1 : 𝕜)) y‖ ^ 2) =
          s.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : y ∈ s <;> simp [hy]
      rw [hfn]; exact integral_indicator_one hs
    rw [hChu_norm, hu_norm] at hnorm_sq
    exact (ENNReal.toReal_eq_toReal_iff' hpre_lt.ne hlt.ne).mp hnorm_sq
  · intro hmp u v
    let Ciso : Lp 𝕜 2 μY →ₗᵢ[𝕜] Lp 𝕜 2 μX := Lp.compMeasurePreservingₗᵢ 𝕜 h hmp
    have hCeq : compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u = Ciso u :=
      Lp.ext ((coeFn_compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u).trans
        (Lp.coeFn_compMeasurePreserving u hmp).symm)
    have hCeqv : compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh v = Ciso v :=
      Lp.ext ((coeFn_compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh v).trans
        (Lp.coeFn_compMeasurePreserving v hmp).symm)
    rw [hCeq, hCeqv, Ciso.inner_map_map]

/-- For a bounded composition operator $\mathcal{C}_h : L^2(Y, \mu_Y) \to L^2(X, \mu_X)$ coming
from `HasBoundedPullback`, $\mathcal{C}_h$ is an isometry iff $h_\# \mu_X = \mu_Y$. -/
theorem isometry_compositionCLMOfHasBoundedPullback_iff_measurePreserving {𝕜 X Y : Type*}
    [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    [SigmaFinite μY] {h : X → Y} {C : ℝ} (hh : HasBoundedPullback μX μY h C) :
    Isometry (compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh) ↔
      MeasurePreserving h μX μY := by
  let Ch := compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh
  have hiso : Isometry Ch ↔ ∀ u v : Lp 𝕜 2 μY, ⟪Ch u, Ch v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
    rw [isometry_iff_dist_eq]
    constructor
    · intro hdist u v
      exact (LinearMap.norm_map_iff_inner_map_map Ch).mp
        (fun x ↦ by simpa [dist_zero_right] using hdist x 0) u v
    · intro hinner u v
      have hnorm := (LinearMap.norm_map_iff_inner_map_map Ch).mpr hinner
      simp only [dist_eq_norm, ← map_sub, hnorm]
  exact hiso.trans (inner_compositionCLMOfHasBoundedPullback_iff_measurePreserving (𝕜 := 𝕜) hh)

/-- For a measurable equivalence $h : X \simeqᵐ Y$, `MeasurePreserving` yields a surjective linear
isometric equivalence `Lp 𝕜 2 μY ≃ₗᵢ[𝕜] Lp 𝕜 2 μX`. -/
noncomputable def compMeasurePreservingEquivOfMeasurableEquiv (𝕜 : Type*) [RCLike 𝕜]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    (h : X ≃ᵐ Y) (hh : MeasurePreserving h μX μY) : Lp 𝕜 2 μY ≃ₗᵢ[𝕜] Lp 𝕜 2 μX :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜 hh (hh.symm h) (Eventually.of_forall h.apply_symm_apply)

/-- For a measurable self-equivalence $h : X \simeqᵐ X$ with `HasBoundedPullback μ μ h C` and
$\sigma$-finite $\mu$, $\mathcal{C}_h \in \mathrm{unitary}(L^2(\mu))$ iff $h$ is
measure-preserving. -/
theorem unitary_compositionCLMOfHasBoundedPullback_iff_measurePreserving {𝕜 X : Type*}
    [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {h : X ≃ᵐ X} {C : ℝ} (hh : HasBoundedPullback μ μ h C) :
    compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh ∈ unitary (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) ↔
      MeasurePreserving h μ μ := by
  constructor
  · intro hunit
    rw [← inner_compositionCLMOfHasBoundedPullback_iff_measurePreserving (𝕜 := 𝕜) hh]
    intro u v
    exact Unitary.inner_map_map ⟨_, hunit⟩ u v
  · intro hmp
    let e := compMeasurePreservingEquivOfMeasurableEquiv 𝕜 h hmp
    have he : (e : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) = compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh := by
      ext1 u
      exact Lp.ext ((Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 hmp (hmp.symm h)
        (Eventually.of_forall h.apply_symm_apply) u).trans
        (coeFn_compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) hh u).symm)
    have hmem := (Unitary.linearIsometryEquiv.symm e).property
    rwa [Unitary.coe_symm_linearIsometryEquiv_apply, he] at hmem

end L2MeasurePreserving

/-! ### 4. Appendix C: Lebesgue Jacobian Condition $|\det Dh(x)| = 1$ a.e. -/

section LebesgueJacobian

/-- **Appendix C Jacobian characterization on $\mathbb{R}^d$** (`\label{app:when_is_P_unitary?}`):
if $h : E \to E$ is measurable, injective on a measurable set $s \subseteq E$, and Fréchet
differentiable on $s$ with derivative $Dh(x)$, then $h$ pushes forward `μ.restrict s` to
`μ.restrict (h '' s)` iff $|\det Dh(x)| = 1$ a.e. on $s$. -/
theorem measurePreserving_restrict_iff_abs_det_fderiv_ae_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {s : Set E} (hs : MeasurableSet s) {h : E → E} {Dh : E → E →L[ℝ] E}
    (hhm : Measurable h) (hf' : ∀ x ∈ s, HasFDerivWithinAt h (Dh x) s x)
    (hinj : InjOn h s) :
    MeasurePreserving h (μ.restrict s) (μ.restrict (h '' s)) ↔
      (fun x ↦ |(Dh x).det|) =ᵐ[μ.restrict s] 1 := by
  constructor
  · intro hmp
    have h_ae : (fun x ↦ ENNReal.ofReal |(Dh x).det|) =ᵐ[μ.restrict s] fun _ ↦ 1 := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
        (aemeasurable_ofReal_abs_det_fderivWithin μ hs hf') aemeasurable_const fun t ht _ ↦ ?_
      rw [Measure.restrict_restrict ht,
        lintegral_abs_det_fderiv_eq_addHaar_image μ (ht.inter hs)
          (fun x hx ↦ (hf' x hx.2).mono Set.inter_subset_right)
          (hinj.mono Set.inter_subset_right),
        setLIntegral_one (t ∩ s)]
      have himg_sub : h '' (t ∩ s) ⊆ h '' s := Set.image_mono Set.inter_subset_right
      have himg_meas : MeasurableSet (h '' (t ∩ s)) :=
        measurable_image_of_fderivWithin (ht.inter hs)
          (fun x hx ↦ (hf' x hx.2).mono Set.inter_subset_right)
          (hinj.mono Set.inter_subset_right)
      have hpre_eq : h ⁻¹' (h '' (t ∩ s)) ∩ s = t ∩ s := by
        ext x
        constructor
        · rintro ⟨⟨y, hy, hyx⟩, hxs⟩
          exact hinj hy.2 hxs hyx ▸ hy
        · exact fun hx ↦ ⟨⟨x, hx, rfl⟩, hx.2⟩
      calc
        μ (h '' (t ∩ s)) = (μ.restrict (h '' s)) (h '' (t ∩ s)) := by
          rw [Measure.restrict_apply himg_meas, Set.inter_eq_self_of_subset_left himg_sub]
        _ = (Measure.map h (μ.restrict s)) (h '' (t ∩ s)) := by rw [← hmp.map_eq]
        _ = (μ.restrict s) (h ⁻¹' (h '' (t ∩ s))) := Measure.map_apply hhm himg_meas
        _ = μ (h ⁻¹' (h '' (t ∩ s)) ∩ s) := Measure.restrict_apply (hhm himg_meas)
        _ = μ (t ∩ s) := by rw [hpre_eq]
    filter_upwards [h_ae] with x hx
    exact ENNReal.ofReal_eq_one.mp hx
  · intro hdet
    refine ⟨hhm, ?_⟩
    have hwd : (μ.restrict s).withDensity (fun x ↦ ENNReal.ofReal |(Dh x).det|) =
        μ.restrict s := by
      have hcongr : (fun x ↦ ENNReal.ofReal |(Dh x).det|) =ᵐ[μ.restrict s] 1 := by
        filter_upwards [hdet] with x hx; simp [hx]
      rw [withDensity_congr_ae hcongr, withDensity_one]
    rw [← hwd]
    exact map_withDensity_abs_det_fderiv_eq_addHaar μ hs.nullMeasurableSet hf' hinj

/-- Global (`Set.univ`) specialization of
`measurePreserving_restrict_iff_abs_det_fderiv_ae_eq_one` for surjective maps $h : E \to E$. -/
theorem measurePreserving_iff_abs_det_fderiv_ae_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {h : E → E} {Dh : E → E →L[ℝ] E} (hhm : Measurable h)
    (hf' : ∀ x, HasFDerivAt h (Dh x) x) (hinj : Function.Injective h)
    (hsurj : Function.Surjective h) :
    MeasurePreserving h μ μ ↔ (fun x ↦ |(Dh x).det|) =ᵐ[μ] 1 := by
  have himg : h '' Set.univ = Set.univ := Set.image_univ.trans hsurj.range_eq
  simpa only [Measure.restrict_univ, himg] using
    measurePreserving_restrict_iff_abs_det_fderiv_ae_eq_one μ MeasurableSet.univ hhm
      (fun x _ ↦ (hf' x).hasFDerivWithinAt) hinj.injOn

/-- One-dimensional Lebesgue Jacobian characterization (`deriv`): for measurable
$h : \mathbb{R} \to \mathbb{R}$, injective and differentiable on measurable
$s \subseteq \mathbb{R}$, `MeasurePreserving` holds between `volume.restrict s` and
`volume.restrict (h '' s)` iff $|h'(x)| = 1$ a.e. on $s$. -/
theorem measurePreserving_restrict_iff_abs_deriv_ae_eq_one
    {s : Set ℝ} (hs : MeasurableSet s) {h h' : ℝ → ℝ}
    (hhm : Measurable h) (hf' : ∀ x ∈ s, HasDerivWithinAt h (h' x) s x)
    (hinj : InjOn h s) :
    MeasurePreserving h (volume.restrict s) (volume.restrict (h '' s)) ↔
      (fun x ↦ |h' x|) =ᵐ[volume.restrict s] 1 := by
  let Dh : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (h' x)
  have hF' : ∀ x ∈ s, HasFDerivWithinAt h (Dh x) s x := fun x hx ↦ (hf' x hx).hasFDerivWithinAt
  have hdet : ∀ x, (Dh x).det = h' x := fun x ↦ ContinuousLinearMap.det_toSpanSingleton (h' x)
  simpa only [hdet] using
    measurePreserving_restrict_iff_abs_det_fderiv_ae_eq_one volume hs hhm hF' hinj

/-- Global 1D Jacobian characterization for bijective differentiable maps
$\mathbb{R} \to \mathbb{R}$. -/
theorem measurePreserving_iff_abs_deriv_ae_eq_one
    {h h' : ℝ → ℝ} (hhm : Measurable h) (hf' : ∀ x, HasDerivAt h (h' x) x)
    (hinj : Function.Injective h) (hsurj : Function.Surjective h) :
    MeasurePreserving h volume volume ↔ (fun x ↦ |h' x|) =ᵐ[volume] 1 := by
  have himg : h '' Set.univ = Set.univ := Set.image_univ.trans hsurj.range_eq
  simpa only [Measure.restrict_univ, himg] using
    measurePreserving_restrict_iff_abs_deriv_ae_eq_one MeasurableSet.univ hhm
      (fun x _ ↦ (hf' x).hasDerivWithinAt) hinj.injOn

end LebesgueJacobian

/-! ### 5. Appendix C: Concrete Examples (Affine, Sine-Perturbed, and Mirror Reflection) -/

section ConcreteExamples

/-- Lebesgue measure restricted to the unit interval $[0, 1]$. -/
noncomputable def unitIccLebesgue : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIccLebesgue_def : unitIccLebesgue = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

local instance instIsFiniteMeasureUnitIccLebesgue : IsFiniteMeasure unitIccLebesgue := by
  rw [unitIccLebesgue_def]; infer_instance

theorem isFiniteMeasure_unitIccLebesgue : IsFiniteMeasure unitIccLebesgue := inferInstance

/-! #### Example 1: Affine Map $h(x) = a x + b$ on $\mathbb{R}$ -/

/-- The 1D affine transformation $h(x) = a x + b$. -/
def affineMap1D (a b x : ℝ) : ℝ := a * x + b

theorem affineMap1D_def (a b x : ℝ) : affineMap1D a b x = a * x + b := by rfl

@[simp, grind =]
theorem affineMap1D_apply (a b x : ℝ) : affineMap1D a b x = a * x + b := by rfl

theorem hasDerivAt_affineMap1D (a b x : ℝ) : HasDerivAt (affineMap1D a b) a x := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hmul : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) x := hid.const_mul a
  rw [mul_one] at hmul
  exact hmul.add_const b

theorem map_volume_affineMap1D {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    Measure.map (affineMap1D a b) volume = ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
  have hcomp : affineMap1D a b = (fun y : ℝ ↦ y + b) ∘ (fun x : ℝ ↦ a * x) := rfl
  have hm1 : Measurable (fun y : ℝ ↦ y + b) := (continuous_id.add continuous_const).measurable
  have hm2 : Measurable (fun x : ℝ ↦ a * x) := measurable_const_mul a
  rw [hcomp, ← Measure.map_map hm1 hm2, Real.map_volume_mul_left ha,
    Measure.map_smul _ hm1.aemeasurable,
    (measurePreserving_add_right (volume : Measure ℝ) b).map_eq]

/-- **Appendix C Example 1** (`\label{app:when_is_P_unitary?}`): $h(x) = ax + b$ preserves
Lebesgue measure on $\mathbb{R}$ iff $|a| = 1$. -/
theorem measurePreserving_affineMap1D_iff (a b : ℝ) :
    MeasurePreserving (affineMap1D a b) volume volume ↔ |a| = 1 := by
  constructor
  · intro hmp
    by_cases ha : a = 0
    · subst ha
      have h0 := hmp.measure_preimage
        (measurableSet_Icc : MeasurableSet (Set.Icc (b + 1) (b + 2))).nullMeasurableSet
      have hpre : affineMap1D 0 b ⁻¹' Set.Icc (b + 1) (b + 2) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Icc, affineMap1D_apply, zero_mul, zero_add,
          Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, _⟩; linarith
      rw [hpre, measure_empty, Real.volume_Icc] at h0
      simp at h0
    · have hmap := hmp.map_eq
      rw [map_volume_affineMap1D b ha] at hmap
      have hIcc := congrArg (fun m : Measure ℝ ↦ m (Set.Icc (0 : ℝ) 1)) hmap
      simp only [smul_apply, smul_eq_mul, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one] at hIcc
      have hinv : |a⁻¹| = 1 := ENNReal.ofReal_eq_one.mp hIcc
      rwa [abs_inv, inv_eq_one] at hinv
  · intro ha
    have ha0 : a ≠ 0 := abs_pos.mp (by rw [ha]; exact zero_lt_one)
    refine ⟨(continuous_const.mul continuous_id |>.add continuous_const).measurable, ?_⟩
    rw [map_volume_affineMap1D b ha0, abs_inv, ha, inv_one, ENNReal.ofReal_one, one_smul]

/-- `HasBoundedPullback` for any non-degenerate affine map $h(x) = a x + b$ ($a \neq 0$) on
$L^2(\mathbb{R})$, with pullback bound $\sqrt{|a|^{-1}}$. -/
theorem hasBoundedPullback_affineMap1D {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    HasBoundedPullback volume volume (affineMap1D a b) (Real.sqrt |a⁻¹|) := by
  refine hasBoundedPullback_of_map_le (Real.sqrt_nonneg _)
    (continuous_const.mul continuous_id |>.add continuous_const).measurable ?_
  rw [map_volume_affineMap1D b ha, Real.sq_sqrt (abs_nonneg _)]

/-- Bounded $L^2(\mathbb{R})$ composition operator $\mathcal{C}_{ax+b}$ for $a \neq 0$. -/
noncomputable def affinePullbackCLM (𝕜 : Type*) [RCLike 𝕜] {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    Lp 𝕜 2 (volume : Measure ℝ) →L[𝕜] Lp 𝕜 2 (volume : Measure ℝ) :=
  compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) (hasBoundedPullback_affineMap1D b ha)

theorem affinePullbackCLM_def (𝕜 : Type*) [RCLike 𝕜] {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    affinePullbackCLM 𝕜 b ha =
      compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) (hasBoundedPullback_affineMap1D b ha) := by
  rfl

@[simp, grind =]
theorem affinePullbackCLM_apply (𝕜 : Type*) [RCLike 𝕜] {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    (u : Lp 𝕜 2 (volume : Measure ℝ)) :
    affinePullbackCLM 𝕜 b ha u =
      compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) (hasBoundedPullback_affineMap1D b ha) u := by
  rfl

private noncomputable def affineHomeomorph1D {a : ℝ} (b : ℝ) (ha : a ≠ 0) : ℝ ≃ₜ ℝ where
  toFun := affineMap1D a b
  invFun y := a⁻¹ * (y - b)
  left_inv x := by simp only [affineMap1D_apply, add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  right_inv y := by
    simp only [affineMap1D_apply, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
  continuous_toFun := (continuous_const.mul continuous_id).add continuous_const
  continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const)

/-- For $a \neq 0$, $\mathcal{C}_{ax+b}$ is an $L^2(\mathbb{R})$ isometry iff $|a| = 1$. -/
theorem affinePullbackCLM_isometry_iff (𝕜 : Type*) [RCLike 𝕜] {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    Isometry (affinePullbackCLM 𝕜 b ha) ↔ |a| = 1 := by
  rw [affinePullbackCLM_def, isometry_compositionCLMOfHasBoundedPullback_iff_measurePreserving,
    measurePreserving_affineMap1D_iff]

/-- For $a \neq 0$, $\mathcal{C}_{ax+b}$ is unitary on $L^2(\mathbb{R})$ iff $|a| = 1$. -/
theorem affinePullbackCLM_mem_unitary_iff (𝕜 : Type*) [RCLike 𝕜] {a : ℝ} (b : ℝ) (ha : a ≠ 0) :
    affinePullbackCLM 𝕜 b ha ∈
      unitary (Lp 𝕜 2 (volume : Measure ℝ) →L[𝕜] Lp 𝕜 2 (volume : Measure ℝ)) ↔ |a| = 1 := by
  let e : ℝ ≃ᵐ ℝ := (affineHomeomorph1D b ha).toMeasurableEquiv
  have he : (e : ℝ → ℝ) = affineMap1D a b := rfl
  let hh' : HasBoundedPullback (volume : Measure ℝ) (volume : Measure ℝ) e (Real.sqrt |a⁻¹|) :=
    hasBoundedPullback_affineMap1D b ha
  have hiff : affinePullbackCLM 𝕜 b ha ∈
      unitary (Lp 𝕜 2 (volume : Measure ℝ) →L[𝕜] Lp 𝕜 2 (volume : Measure ℝ)) ↔
      MeasurePreserving (e : ℝ → ℝ) volume volume :=
    unitary_compositionCLMOfHasBoundedPullback_iff_measurePreserving (𝕜 := 𝕜) hh'
  rw [hiff, he, measurePreserving_affineMap1D_iff]

/-! #### Example 2: Sine-Perturbed Map $h_\theta(x) = x + \theta \sin(\pi x)$ on $[0, 1]$ -/

/-- The perturbed map $h_\theta(x) = x + \theta \sin(\pi x)$. -/
noncomputable def sinePerturb (θ x : ℝ) : ℝ := x + θ * Real.sin (Real.pi * x)

theorem sinePerturb_def (θ x : ℝ) : sinePerturb θ x = x + θ * Real.sin (Real.pi * x) := by rfl

@[simp, grind =]
theorem sinePerturb_apply (θ x : ℝ) : sinePerturb θ x = x + θ * Real.sin (Real.pi * x) := by rfl

@[simp]
theorem sinePerturb_zero_left : sinePerturb 0 = id := by ext x; simp

theorem continuous_sinePerturb (θ : ℝ) : Continuous (sinePerturb θ) :=
  continuous_id.add
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

theorem hasDerivAt_sinePerturb (θ x : ℝ) :
    HasDerivAt (sinePerturb θ) (1 + θ * Real.pi * Real.cos (Real.pi * x)) x := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) (Real.pi * 1) x := hid.const_mul Real.pi
  rw [mul_one] at h1
  have h2 : HasDerivAt (fun t : ℝ ↦ θ * Real.sin (Real.pi * t))
      (θ * (Real.cos (Real.pi * x) * Real.pi)) x :=
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x h1).const_mul θ
  have h3 : HasDerivAt (fun t : ℝ ↦ t + θ * Real.sin (Real.pi * t))
      (1 + θ * (Real.cos (Real.pi * x) * Real.pi)) x := hid.add h2
  have hlin : 1 + θ * (Real.cos (Real.pi * x) * Real.pi) =
      1 + θ * Real.pi * Real.cos (Real.pi * x) := by ring
  rwa [hlin] at h3

theorem deriv_sinePerturb_pos {θ : ℝ} (hθ : |θ| < 1 / Real.pi) (x : ℝ) :
    0 < 1 + θ * Real.pi * Real.cos (Real.pi * x) := by
  have hcos : |Real.cos (Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbd : |θ * Real.pi * Real.cos (Real.pi * x)| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hpi]
    calc
      |θ| * Real.pi * |Real.cos (Real.pi * x)| ≤ |θ| * Real.pi * 1 := by gcongr
      _ = |θ| * Real.pi := mul_one _
      _ < (1 / Real.pi) * Real.pi := by gcongr
      _ = 1 := one_div_mul_cancel hpi.ne'
  linarith [neg_abs_le (θ * Real.pi * Real.cos (Real.pi * x))]

theorem strictMonoOn_sinePerturb {θ : ℝ} (hθ : |θ| < 1 / Real.pi) :
    StrictMonoOn (sinePerturb θ) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_sinePerturb θ).continuousOn
    fun x _ ↦ ?_
  rw [(hasDerivAt_sinePerturb θ x).deriv]
  exact deriv_sinePerturb_pos hθ x

theorem bijOn_sinePerturb {θ : ℝ} (hθ : |θ| < 1 / Real.pi) :
    Set.BijOn (sinePerturb θ) (Set.Icc 0 1) (Set.Icc 0 1) := by
  have hmono := strictMonoOn_sinePerturb hθ
  have h0 : sinePerturb θ 0 = 0 := by simp
  have h1 : sinePerturb θ 1 = 1 := by simp
  refine ⟨fun x hx ↦ ⟨h0 ▸ hmono.monotoneOn (by norm_num) hx hx.1,
      h1 ▸ hmono.monotoneOn hx (by norm_num) hx.2⟩, hmono.injOn, fun y hy ↦ ?_⟩
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (continuous_sinePerturb θ).continuousOn
  rw [h0, h1] at hivt
  exact hivt hy

/-- **Appendix C Example 2** (`\label{app:when_is_P_unitary?}`): for $|\theta| < 1 / \pi$,
$h_\theta(x) = x + \theta \sin(\pi x)$ is a bijection on $[0, 1]$, yet preserves Lebesgue measure
on $[0, 1]$ iff $\theta = 0$. -/
theorem measurePreserving_sinePerturb_iff {θ : ℝ} (hθ : |θ| < 1 / Real.pi) :
    MeasurePreserving (sinePerturb θ) unitIccLebesgue unitIccLebesgue ↔ θ = 0 := by
  have hbij := bijOn_sinePerturb hθ
  have himg : sinePerturb θ '' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := hbij.image_eq
  constructor
  · intro hmp
    have hmp' : MeasurePreserving (sinePerturb θ) (volume.restrict (Set.Icc 0 1))
        (volume.restrict (sinePerturb θ '' Set.Icc 0 1)) := by
      simpa only [unitIccLebesgue_def, himg] using hmp
    have hae : (fun x ↦ |1 + θ * Real.pi * Real.cos (Real.pi * x)|) =ᵐ[unitIccLebesgue] 1 :=
      (measurePreserving_restrict_iff_abs_deriv_ae_eq_one measurableSet_Icc
        (continuous_sinePerturb θ).measurable
        (fun x _ ↦ (hasDerivAt_sinePerturb θ x).hasDerivWithinAt) hbij.injOn).mp hmp'
    by_contra hne
    let g : ℝ → ℝ := fun x ↦ |1 + θ * Real.pi * Real.cos (Real.pi * x)|
    have hg0 : g 0 ≠ 1 := by
      have hpos0 : 0 < 1 + θ * Real.pi := by simpa using deriv_sinePerturb_pos hθ 0
      simp only [g, mul_zero, Real.cos_zero, mul_one, abs_of_pos hpos0, ne_eq,
        add_eq_left, mul_eq_zero, Real.pi_ne_zero, or_false]
      exact hne
    have hgcont : Continuous g :=
      (continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).abs
    have hopen : IsOpen {x : ℝ | g x ≠ 1} := isOpen_ne.preimage hgcont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen 0 hg0
    let ε := min δ 1
    have hε_pos : 0 < ε := lt_min hδ_pos zero_lt_one
    have hsub : Set.Ioo 0 ε ⊆ {x : ℝ | g x ≠ 1} ∩ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨hδ ?_, ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_left _ _)
    have hzero : unitIccLebesgue {x : ℝ | g x ≠ 1} = 0 := ae_iff.mp hae
    have hvol_zero : volume (Set.Ioo (0 : ℝ) ε) = 0 := by
      rw [← nonpos_iff_eq_zero, ← hzero, unitIccLebesgue_def,
        Measure.restrict_apply hopen.measurableSet]
      exact measure_mono hsub
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) ε) := by
      simp [Real.volume_Ioo, hε_pos]
    exact hvol_pos.ne' hvol_zero
  · rintro rfl
    simp only [sinePerturb_zero_left]
    exact MeasurePreserving.id unitIccLebesgue

/-- `HasBoundedPullback` for $h_\theta$ on $L^2([0, 1])$ when $|\theta| < 1 / \pi$. -/
theorem hasBoundedPullback_sinePerturb {θ : ℝ} (hθ : |θ| < 1 / Real.pi) :
    HasBoundedPullback unitIccLebesgue unitIccLebesgue (sinePerturb θ)
      (Real.sqrt ((1 - |θ| * Real.pi)⁻¹)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 1 - |θ| * Real.pi := by
    have h1 : |θ| * Real.pi < (1 / Real.pi) * Real.pi := by gcongr
    rw [one_div_mul_cancel hpi.ne'] at h1; linarith
  have hbij := bijOn_sinePerturb hθ
  refine hasBoundedPullback_of_map_le (Real.sqrt_nonneg _)
    (continuous_sinePerturb θ).measurable (Measure.le_iff.mpr fun t ht ↦ ?_)
  rw [Measure.map_apply (continuous_sinePerturb θ).measurable ht, unitIccLebesgue_def,
    smul_apply, smul_eq_mul, Real.sq_sqrt (inv_nonneg.mpr hc_pos.le),
    Measure.restrict_apply (ht.preimage (continuous_sinePerturb θ).measurable),
    Measure.restrict_apply ht]
  let u := sinePerturb θ ⁻¹' t ∩ Set.Icc (0 : ℝ) 1
  have hu_meas : MeasurableSet u :=
    (ht.preimage (continuous_sinePerturb θ).measurable).inter measurableSet_Icc
  have himg_sub : sinePerturb θ '' u ⊆ t ∩ Set.Icc (0 : ℝ) 1 := by
    rintro y ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨hx1, hbij.mapsTo hx2⟩
  have hlin : volume (sinePerturb θ '' u) =
      ∫⁻ x in u, ENNReal.ofReal |1 + θ * Real.pi * Real.cos (Real.pi * x)| := by
    rw [← setLIntegral_one (sinePerturb θ '' u)]
    simpa using lintegral_image_eq_lintegral_abs_deriv_mul hu_meas
      (fun x _ ↦ (hasDerivAt_sinePerturb θ x).hasDerivWithinAt)
      (hbij.injOn.mono Set.inter_subset_right) 1
  have hlow : ENNReal.ofReal (1 - |θ| * Real.pi) * volume u ≤ volume (sinePerturb θ '' u) := by
    rw [hlin, ← setLIntegral_const u (ENNReal.ofReal (1 - |θ| * Real.pi))]
    refine setLIntegral_mono' hu_meas fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hcos : |θ * Real.pi * Real.cos (Real.pi * x)| ≤ |θ| * Real.pi := by
      rw [abs_mul, abs_mul, abs_of_pos hpi]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg θ) hpi.le) (Real.abs_cos_le_one _)
    have hsub : 1 - |θ| * Real.pi ≤ 1 + θ * Real.pi * Real.cos (Real.pi * x) := by
      linarith [neg_abs_le (θ * Real.pi * Real.cos (Real.pi * x))]
    exact hsub.trans (le_abs_self _)
  calc
    volume u = ENNReal.ofReal (1 - |θ| * Real.pi)⁻¹ *
        (ENNReal.ofReal (1 - |θ| * Real.pi) * volume u) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
        inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (1 - |θ| * Real.pi)⁻¹ * volume (sinePerturb θ '' u) := by gcongr
    _ ≤ ENNReal.ofReal (1 - |θ| * Real.pi)⁻¹ * volume (t ∩ Set.Icc (0 : ℝ) 1) := by gcongr

/-- Bounded composition operator $\mathcal{C}_{h_\theta} : L^2([0, 1]) \to L^2([0, 1])$ for
$|\theta| < 1 / \pi$. -/
noncomputable def sinePerturbPullbackCLM (𝕜 : Type*) [RCLike 𝕜] {θ : ℝ}
    (hθ : |θ| < 1 / Real.pi) : Lp 𝕜 2 unitIccLebesgue →L[𝕜] Lp 𝕜 2 unitIccLebesgue :=
  compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) (hasBoundedPullback_sinePerturb hθ)

theorem sinePerturbPullbackCLM_def (𝕜 : Type*) [RCLike 𝕜] {θ : ℝ}
    (hθ : |θ| < 1 / Real.pi) :
    sinePerturbPullbackCLM 𝕜 hθ =
      compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) (hasBoundedPullback_sinePerturb hθ) := by
  rfl

@[simp, grind =]
theorem sinePerturbPullbackCLM_apply (𝕜 : Type*) [RCLike 𝕜] {θ : ℝ}
    (hθ : |θ| < 1 / Real.pi) (u : Lp 𝕜 2 unitIccLebesgue) :
    sinePerturbPullbackCLM 𝕜 hθ u =
      compositionCLMOfHasBoundedPullback (𝕜 := 𝕜) (hasBoundedPullback_sinePerturb hθ) u := by
  rfl

/-- For $|\theta| < 1 / \pi$, $\mathcal{C}_{h_\theta}$ is an $L^2([0, 1])$ isometry iff
$\theta = 0$. -/
theorem sinePerturbPullbackCLM_isometry_iff (𝕜 : Type*) [RCLike 𝕜] {θ : ℝ}
    (hθ : |θ| < 1 / Real.pi) :
    Isometry (sinePerturbPullbackCLM 𝕜 hθ) ↔ θ = 0 := by
  rw [sinePerturbPullbackCLM_def,
    isometry_compositionCLMOfHasBoundedPullback_iff_measurePreserving,
    measurePreserving_sinePerturb_iff hθ]

/-- For $|\theta| < 1 / \pi$, $\mathcal{C}_{h_\theta}$ is unitary on $L^2([0, 1])$ iff
$\theta = 0$. -/
theorem sinePerturbPullbackCLM_mem_unitary_iff (𝕜 : Type*) [RCLike 𝕜] {θ : ℝ}
    (hθ : |θ| < 1 / Real.pi) :
    sinePerturbPullbackCLM 𝕜 hθ ∈
      unitary (Lp 𝕜 2 unitIccLebesgue →L[𝕜] Lp 𝕜 2 unitIccLebesgue) ↔ θ = 0 := by
  constructor
  · intro hunit
    exact (sinePerturbPullbackCLM_isometry_iff 𝕜 hθ).mp
      (AddMonoidHomClass.isometry_of_norm _ fun u ↦ Unitary.norm_map ⟨_, hunit⟩ u)
  · rintro rfl
    have hid : sinePerturbPullbackCLM 𝕜 hθ = ContinuousLinearMap.id 𝕜 _ := by
      ext1 u
      rw [sinePerturbPullbackCLM_apply]
      refine Lp.ext ?_
      filter_upwards [coeFn_compositionCLMOfHasBoundedPullback (𝕜 := 𝕜)
        (hasBoundedPullback_sinePerturb hθ) u] with x hx
      simpa only [sinePerturb_zero_left, id_eq, ContinuousLinearMap.id_apply] using hx
    rw [hid]
    exact Submonoid.one_mem _

/-! #### Example 3: Mirror Reflection $h(x) = -x$ on $[-1, 1]$ -/

private theorem measurePreserving_neg_real :
    MeasurePreserving (fun x : ℝ ↦ -x) volume volume := by
  have heq : (fun x : ℝ ↦ -x) = fun x : ℝ ↦ (-1 : ℝ) * x := by ext x; ring
  refine ⟨continuous_neg.measurable, ?_⟩
  rw [heq, Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

/-- Mirror reflection $x \mapsto -x$ preserves `symmIccLebesgue`
(`\label{app:when_is_P_unitary?}`). -/
theorem measurePreserving_neg_symmIccLebesgue :
    MeasurePreserving (fun x : ℝ ↦ -x) symmIccLebesgue symmIccLebesgue := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hres := measurePreserving_neg_real.restrict_preimage
    (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1))
  rwa [hpre, ← symmIccLebesgue_def] at hres

/-- The $L^2([-1, 1])$ composition equivalence induced by mirror reflection $h(x) = -x$. -/
noncomputable def mirrorCompEquiv (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 symmIccLebesgue ≃ₗᵢ[𝕜] Lp 𝕜 2 symmIccLebesgue :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜
    measurePreserving_neg_symmIccLebesgue
    measurePreserving_neg_symmIccLebesgue
    (Eventually.of_forall neg_neg)

/-- `mirrorCompEquiv` bundled as a continuous linear operator $\mathcal{C}_h$. -/
noncomputable def mirrorCompCLM (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 symmIccLebesgue →L[𝕜] Lp 𝕜 2 symmIccLebesgue :=
  (mirrorCompEquiv 𝕜 : Lp 𝕜 2 symmIccLebesgue →L[𝕜] Lp 𝕜 2 symmIccLebesgue)

theorem mirrorCompCLM_def (𝕜 : Type*) [RCLike 𝕜] :
    mirrorCompCLM 𝕜 =
      (mirrorCompEquiv 𝕜 : Lp 𝕜 2 symmIccLebesgue →L[𝕜] Lp 𝕜 2 symmIccLebesgue) := by
  rfl

@[simp, grind =]
theorem mirrorCompCLM_apply (𝕜 : Type*) [RCLike 𝕜] (u : Lp 𝕜 2 symmIccLebesgue) :
    mirrorCompCLM 𝕜 u = mirrorCompEquiv 𝕜 u := by rfl

theorem coeFn_mirrorCompEquiv (𝕜 : Type*) [RCLike 𝕜] (u : Lp 𝕜 2 symmIccLebesgue) :
    ⇑(mirrorCompEquiv 𝕜 u) =ᵐ[symmIccLebesgue] fun x ↦ u (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜
    measurePreserving_neg_symmIccLebesgue
    measurePreserving_neg_symmIccLebesgue
    (Eventually.of_forall neg_neg) u

theorem norm_mirrorCompEquiv_sq (𝕜 : Type*) [RCLike 𝕜] (u : Lp 𝕜 2 symmIccLebesgue) :
    ‖mirrorCompEquiv 𝕜 u‖ ^ 2 = ‖u‖ ^ 2 := by rw [(mirrorCompEquiv 𝕜).norm_map]

theorem integral_comp_neg_symmIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) :
    ∫ x, u (-x) ∂symmIccLebesgue = ∫ y, u y ∂symmIccLebesgue :=
  measurePreserving_neg_symmIccLebesgue.integral_comp
    (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding u

theorem mirrorCompCLM_mem_unitary (𝕜 : Type*) [RCLike 𝕜] :
    mirrorCompCLM 𝕜 ∈ unitary (Lp 𝕜 2 symmIccLebesgue →L[𝕜] Lp 𝕜 2 symmIccLebesgue) :=
  (Unitary.linearIsometryEquiv.symm (mirrorCompEquiv 𝕜)).property

theorem mirrorCompEquiv_involutive (𝕜 : Type*) [RCLike 𝕜] (u : Lp 𝕜 2 symmIccLebesgue) :
    mirrorCompEquiv 𝕜 (mirrorCompEquiv 𝕜 u) = u := by
  refine Lp.ext ?_
  have h1 := coeFn_mirrorCompEquiv 𝕜 (mirrorCompEquiv 𝕜 u)
  have h2 := measurePreserving_neg_symmIccLebesgue.quasiMeasurePreserving.ae_eq_comp
    (coeFn_mirrorCompEquiv 𝕜 u)
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Function.comp_apply, neg_neg] at hx2
  exact hx1.trans hx2

theorem mirrorCompCLM_sq (𝕜 : Type*) [RCLike 𝕜] : mirrorCompCLM 𝕜 ^ 2 = 1 := by
  ext1 u
  change mirrorCompCLM 𝕜 (mirrorCompCLM 𝕜 u) = u
  rw [mirrorCompCLM_apply, mirrorCompCLM_apply]
  exact mirrorCompEquiv_involutive 𝕜 u

/-- **Reflected-basis matrix** (`\label{app:when_is_P_unitary?}`): if
$\phi_i = \mathcal{C}_h \psi_i$ for an orthonormal family $\{\psi_i\}$, the matrix entries
$\langle \phi_i, \mathcal{C}_h \psi_j \rangle$ equal the identity $\delta_{ij}$. -/
theorem mirrorCompEquiv_matrix_reflected_eq_one {𝕜 ι : Type*} [RCLike 𝕜]
    [DecidableEq ι] (ψ : ι → Lp 𝕜 2 symmIccLebesgue) (hψ : Orthonormal 𝕜 ψ) (i j : ι) :
    ⟪mirrorCompEquiv 𝕜 (ψ i), mirrorCompEquiv 𝕜 (ψ j)⟫_𝕜 = (1 : Matrix ι ι 𝕜) i j := by
  rw [(mirrorCompEquiv 𝕜).inner_map_map, orthonormal_iff_ite.mp hψ i j, Matrix.one_apply]

/-- Finite-dimensional `Matrix.of` form of `mirrorCompEquiv_matrix_reflected_eq_one`: the matrix
$P_{ij} = \langle \phi_i, \mathcal{C}_h \psi_j \rangle$ with $\phi_i = \mathcal{C}_h \psi_i$ is
`1`. -/
theorem mirrorCompEquiv_matrixOf_reflected_eq_one {𝕜 ι : Type*} [RCLike 𝕜]
    [DecidableEq ι] (ψ : ι → Lp 𝕜 2 symmIccLebesgue) (hψ : Orthonormal 𝕜 ψ) :
    Matrix.of (fun i j ↦ ⟪mirrorCompEquiv 𝕜 (ψ i), mirrorCompEquiv 𝕜 (ψ j)⟫_𝕜) =
      (1 : Matrix ι ι 𝕜) := by
  ext i j
  exact mirrorCompEquiv_matrix_reflected_eq_one ψ hψ i j

/-- **Definite-parity matrix** (`\label{app:when_is_P_unitary?}`): if $\{\psi_i\}$ is an
orthonormal family of definite parity ($\mathcal{C}_h \psi_i = \varepsilon_i \psi_i$ with
$\varepsilon_i \in \{1, -1\}$), then the matrix of $\mathcal{C}_h$ in $\{\psi_i\}$ is diagonal
with entries $\pm 1$ (and unitary/orthogonal in the finite-index case). -/
theorem mirrorCompEquiv_matrix_parity_eq_diagonal {𝕜 ι : Type*} [RCLike 𝕜]
    [DecidableEq ι] (ψ : ι → Lp 𝕜 2 symmIccLebesgue) (hψ : Orthonormal 𝕜 ψ)
    (ε : ι → ℝ) (hpar : ∀ j, mirrorCompEquiv 𝕜 (ψ j) = (ε j : 𝕜) • ψ j) (i j : ι) :
    ⟪ψ i, mirrorCompEquiv 𝕜 (ψ j)⟫_𝕜 = Matrix.diagonal (fun k ↦ (ε k : 𝕜)) i j := by
  rw [hpar j, inner_smul_right, orthonormal_iff_ite.mp hψ i j, mul_ite, mul_one, mul_zero,
    Matrix.diagonal_apply]
  split_ifs with hij <;> simp [hij]

/-- Pointwise a.e. parity version (`ψ_j (-x) = ε_j * ψ_j x` a.e. on `[-1, 1]`): the matrix
$P_{ij} = \langle \psi_i, \mathcal{C}_h \psi_j \rangle$ over $\mathbb{R}$ equals
`Matrix.diagonal ε`. -/
theorem mirrorCompEquiv_matrixOf_ae_parity_eq_diagonal {ι : Type*} [DecidableEq ι]
    (ψ : ι → Lp ℝ 2 symmIccLebesgue) (hψ : Orthonormal ℝ ψ) (ε : ι → ℝ)
    (hpar : ∀ j, (fun x ↦ ψ j (-x)) =ᵐ[symmIccLebesgue] fun x ↦ ε j * ψ j x) :
    Matrix.of (fun i j ↦ ⟪ψ i, mirrorCompEquiv ℝ (ψ j)⟫_ℝ) = Matrix.diagonal ε := by
  have hparL2 : ∀ j, mirrorCompEquiv ℝ (ψ j) = ε j • ψ j := fun j ↦ by
    refine Lp.ext ?_
    filter_upwards [coeFn_mirrorCompEquiv ℝ (ψ j), hpar j, Lp.coeFn_smul (ε j) (ψ j)] with
      x hx1 hx2 hx3
    rw [hx1, hx2, hx3, Pi.smul_apply, smul_eq_mul]
  ext i j
  simpa using mirrorCompEquiv_matrix_parity_eq_diagonal ψ hψ ε hparL2 i j

theorem parity_diagonal_mem_unitaryGroup {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (ε : ι → ℝ) (hε : ∀ i, ε i ∈ ({1, -1} : Set ℝ)) :
    Matrix.diagonal (fun i ↦ (ε i : 𝕜)) ∈ Matrix.unitaryGroup ι 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
  ext i
  rcases Set.mem_insert_iff.mp (hε i) with h | h
  · simp [h]
  · rw [Set.mem_singleton_iff] at h
    simp [h]

theorem parity_diagonal_mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (hε : ∀ i, ε i ∈ ({1, -1} : Set ℝ)) :
    Matrix.diagonal ε ∈ Matrix.orthogonalGroup ι ℝ :=
  parity_diagonal_mem_unitaryGroup (𝕜 := ℝ) ε hε

/-- Specialization to $\{e_1, e_2\} \subset L^2([-1, 1])$: mirror reflection acts on $V$ by
$\mathrm{diag}(1, -1)$. -/
theorem mirrorCompEquiv_e1L2_e2L2 :
    mirrorCompEquiv ℝ e1L2 = (1 : ℝ) • e1L2 ∧
      mirrorCompEquiv ℝ e2L2 = (-1 : ℝ) • e2L2 := by
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [coeFn_mirrorCompEquiv ℝ e1L2,
      measurePreserving_neg_symmIccLebesgue.quasiMeasurePreserving.ae_eq_comp coeFn_e1L2,
      coeFn_e1L2] with x hx1 hx2 hx3
    have hx2' : e1L2 (-x) = legendreE1 (-x) := hx2
    rw [one_smul, hx1, hx2', hx3]; rfl
  · filter_upwards [coeFn_mirrorCompEquiv ℝ e2L2,
      measurePreserving_neg_symmIccLebesgue.quasiMeasurePreserving.ae_eq_comp coeFn_e2L2,
      Lp.coeFn_smul (-1 : ℝ) e2L2, coeFn_e2L2] with x hx1 hx2 hx3 hx4
    have hx2' : e2L2 (-x) = legendreE2 (-x) := hx2
    rw [hx1, hx2', hx3, Pi.smul_apply, hx4, smul_eq_mul]
    simp [legendreE2_apply]

end ConcreteExamples

end Papers.arxiv_2607_04493
