/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Cissé, "Structural Compatibility and
   Uniform Stability of Temporally Degenerate Parabolic Systems", arXiv:2609.03136 (v1),
   https://arxiv.org/abs/2609.03136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.CompactInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2609_03136.Compatibility
public import Papers.arxiv_2609_03136.Defs
public import Papers.arxiv_2609_03136.RegularEvolution
public import Papers.arxiv_2609_03136.SpectralDecomp
public import Papers.arxiv_2609_03136.StabilityCertificate
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Infinite-Dimensional Joint Non-Vacuity Witness (Section 9)

Concrete infinite-dimensional parabolic control system on `ℓ²(ℕ, ℝ)` with `harmonicMulOp` as
the unbounded principal operator `A₀`, Section 9.1 degenerate temporal coefficients `α(t) = t` and
`β(t) = t (1 + (1 / 5) sin(t / 2))`, unstable low-frequency reaction `Aᵣ = -3 P₂`, nontrivial
compatible singular reaction `A₁ = B K₀ C`, and stabilizing static output feedback `K₁ = -5 I₂`.

## Main declarations

* `Papers.arxiv_2609_03136.exampleAlpha`, `Papers.arxiv_2609_03136.exampleBeta`,
  `Papers.arxiv_2609_03136.exampleTrajectory`,
  `Papers.arxiv_2609_03136.isAdmissibleTemporal_example`,
  `Papers.arxiv_2609_03136.isStrongTemporalDegeneracy_example`
* `Papers.arxiv_2609_03136.exampleBasis`, `Papers.arxiv_2609_03136.exampleEigenval`,
  `Papers.arxiv_2609_03136.not_finiteDimensional_exampleSpace`,
  `Papers.arxiv_2609_03136.isPrincipalOperator_harmonicMulOp`,
  `Papers.arxiv_2609_03136.harmonicMulOp_exampleBasis`
* `Papers.arxiv_2609_03136.exampleB`, `Papers.arxiv_2609_03136.exampleC`,
  `Papers.arxiv_2609_03136.exampleAr`, `Papers.arxiv_2609_03136.exampleK0`,
  `Papers.arxiv_2609_03136.exampleA1`, `Papers.arxiv_2609_03136.exampleK1`,
  `Papers.arxiv_2609_03136.compatibilityDefect_example_eq_zero`,
  `Papers.arxiv_2609_03136.frozenOpenLoop_one_unstable_eigval`,
  `Papers.arxiv_2609_03136.frozenOpenLoop_one_semigroup_unstable`
* `Papers.arxiv_2609_03136.exampleWeight`,
  `Papers.arxiv_2609_03136.isCriticalWeight_example`,
  `Papers.arxiv_2609_03136.satisfiesCriticalLMI_example`,
  `Papers.arxiv_2609_03136.residualMargin_example_eq`,
  `Papers.arxiv_2609_03136.smallGain_example_lt`,
  `Papers.arxiv_2609_03136.infinite_dim_parabolic_joint_witness`

## Source correspondence

Corresponds to Section 9.1 of
`sn-article.tex` (`arXiv:2609.03136v1`), jointly instantiating the
hypotheses of , , ,
, ,
, and frozen closed-loop semigroup generation on `ℓ²(ℕ, ℝ)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter MeasureTheory Module Submodule Topology
open scoped InnerProductSpace LinearPMap

/-! ### Section 9.1 temporal coefficients and strong degeneracy -/

section TemporalWitness

/-- Example degenerate temporal factor `α(t) = t`. -/
def exampleAlpha (t : ℝ) : ℝ := t

@[simp]
theorem exampleAlpha_apply (t : ℝ) : exampleAlpha t = t := by rfl

/-- Example modulated diffusion coefficient `β(t) = t (1 + (1 / 5) sin(t / 2))`. -/
def exampleBeta (t : ℝ) : ℝ := t * (1 + (1 / 5 : ℝ) * Real.sin ((1 / 2 : ℝ) * t))

@[simp]
theorem exampleBeta_apply (t : ℝ) :
    exampleBeta t = t * (1 + (1 / 5 : ℝ) * Real.sin ((1 / 2 : ℝ) * t)) := by rfl

/-- Desingularized diffusion coefficient `d(t) = 1 + (1 / 5) sin(t / 2)` in `[4 / 5, 6 / 5]`. -/
def exampleTrajectory (t : ℝ) : ℝ := 1 + (1 / 5 : ℝ) * Real.sin ((1 / 2 : ℝ) * t)

@[simp]
theorem exampleTrajectory_apply (t : ℝ) :
    exampleTrajectory t = 1 + (1 / 5 : ℝ) * Real.sin ((1 / 2 : ℝ) * t) := by rfl

/-- Pointwise bounds `4 / 5 ≤ exampleTrajectory t ≤ 6 / 5`. -/
theorem exampleTrajectory_mem_Icc (t : ℝ) : exampleTrajectory t ∈ Set.Icc (4 / 5 : ℝ) (6 / 5) := by
  have h1 : -1 ≤ Real.sin ((1 / 2 : ℝ) * t) := Real.neg_one_le_sin _
  have h2 : Real.sin ((1 / 2 : ℝ) * t) ≤ 1 := Real.sin_le_one _
  rw [exampleTrajectory_apply]
  constructor <;> linarith

/-- Away from `0`, `temporalRatio exampleAlpha exampleBeta` equals `exampleTrajectory`. -/
theorem temporalRatio_example_eq {t : ℝ} (ht : t ≠ 0) :
    temporalRatio exampleAlpha exampleBeta t = exampleTrajectory t := by
  rw [temporalRatio_apply, exampleAlpha_apply, exampleBeta_apply, exampleTrajectory_apply]
  exact mul_div_cancel_left₀ _ ht

/-- `exampleTrajectory` is an admissible parameter trajectory in `[4 / 5, 6 / 5]`. -/
theorem isAdmissibleTrajectory_example :
    IsAdmissibleTrajectory (4 / 5) (6 / 5) exampleTrajectory := by
  rw [isAdmissibleTrajectory_def]
  refine ⟨?_, fun t _ ↦ exampleTrajectory_mem_Icc t⟩
  have hfun : exampleTrajectory = fun t : ℝ ↦ 1 + (1 / 5 : ℝ) * Real.sin ((1 / 2 : ℝ) * t) :=
    funext exampleTrajectory_apply
  have hcont : Continuous exampleTrajectory := by
    rw [hfun]
    exact continuous_const.add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  exact hcont.measurable

/-- On any `[0, T]` (`T > 0`), `(exampleAlpha, exampleBeta)` satisfies `IsAdmissibleTemporal`. -/
theorem isAdmissibleTemporal_example {T : ℝ} (hT : 0 < T) :
    IsAdmissibleTemporal T exampleAlpha exampleBeta (4 / 5) (6 / 5) := by
  rw [isAdmissibleTemporal_def]
  have hca : ContDiff ℝ 1 exampleAlpha := (funext exampleAlpha_apply) ▸ contDiff_id
  have hcb : ContDiff ℝ 1 exampleBeta := by
    have hfun : exampleBeta = fun t : ℝ ↦ t * (1 + (1 / 5 : ℝ) * Real.sin ((1 / 2 : ℝ) * t)) :=
      funext exampleBeta_apply
    exact hfun ▸ contDiff_id.mul (contDiff_const.add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  refine ⟨hT, hca.contDiffOn, hcb.contDiffOn, fun t ht ↦ exampleAlpha_apply t ▸ ht.1,
    fun t ht ↦ ?_, exampleAlpha_apply 0, by norm_num, fun t ht ↦ ?_⟩
  · have hpos : 0 < exampleTrajectory t := by linarith [(exampleTrajectory_mem_Icc t).1]
    rw [exampleBeta_apply, ← exampleTrajectory_apply]
    exact mul_pos ht.1 hpos
  · exact (temporalRatio_example_eq ht.1.ne') ▸ exampleTrajectory_mem_Icc t

/-- On any `[0, T]` (`T > 0`), `exampleAlpha(t) = t` satisfies `IsStrongTemporalDegeneracy`. -/
theorem isStrongTemporalDegeneracy_example {T : ℝ} (hT : 0 < T) :
    IsStrongTemporalDegeneracy T exampleAlpha := by
  rw [isStrongTemporalDegeneracy_def]
  have hca : ContDiff ℝ 1 exampleAlpha := (funext exampleAlpha_apply) ▸ contDiff_id
  refine ⟨hT, hca.continuous.continuousOn, hca.contDiffOn, fun t ht ↦ exampleAlpha_apply t ▸ ht.1,
    exampleAlpha_apply 0, fun δ hδ hint ↦ ?_⟩
  have hfun : (fun t ↦ (exampleAlpha t)⁻¹) = fun t : ℝ ↦ t⁻¹ := by funext t; rw [exampleAlpha_apply]
  have h_iv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.1.le).mpr (hfun ▸ hint)
  rw [_root_.intervalIntegrable_inv_iff] at h_iv
  exact h_iv.elim hδ.1.ne (fun hnot ↦ hnot Set.left_mem_uIcc)

end TemporalWitness

/-! ### Infinite-dimensional state space and principal operator -/

section PrincipalWitness

/-- Standard orthonormal Hilbert basis `eₙ = lp.single 2 n 1` of `ℓ²(ℕ, ℝ)`. -/
def exampleBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

theorem exampleBasis_apply (n : ℕ) :
    exampleBasis n = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
  change (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) n = _
  rw [← HilbertBasis.repr_symm_single]
  rfl

theorem exampleBasis_repr_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ⟪exampleBasis n, x⟫_ℝ = x n := by
  rw [← exampleBasis.repr_apply_apply]
  change (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).repr x n = x n
  rfl

/-- Increasing eigenvalue sequence `λₙ = n + 1` (`0`-indexed) of `LinearPMap.harmonicMulOp`. -/
def exampleEigenval (n : ℕ) : ℝ := (n : ℝ) + 1

@[simp]
theorem exampleEigenval_apply (n : ℕ) : exampleEigenval n = (n : ℝ) + 1 := by rfl

/-- `exampleEigenval` is strictly increasing. -/
theorem exampleEigenval_strictMono : StrictMono exampleEigenval := fun _ _ hmn ↦ by
  simp only [exampleEigenval_apply]; gcongr

/-- `exampleEigenval` is monotone nondecreasing. -/
theorem exampleEigenval_mono : Monotone exampleEigenval := exampleEigenval_strictMono.monotone

/-- `exampleEigenval` diverges to `+∞`. -/
theorem tendsto_exampleEigenval_atTop : Tendsto exampleEigenval atTop atTop :=
  (funext exampleEigenval_apply) ▸ tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- The Hilbert space `ℓ²(ℕ, ℝ)` is infinite-dimensional. -/
theorem not_finiteDimensional_exampleSpace : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa [Cardinal.mk_nat] using exampleBasis.orthonormal.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- `LinearPMap.harmonicMulOp` satisfies `IsPrincipalOperator` on `ℓ²(ℕ, ℝ)`. -/
theorem isPrincipalOperator_harmonicMulOp :
    IsPrincipalOperator (LinearPMap.harmonicMulOp :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  rw [isPrincipalOperator_def]
  exact ⟨LinearPMap.isSelfAdjoint_harmonicMulOp.dense_domain,
    LinearPMap.isSelfAdjoint_harmonicMulOp, LinearPMap.isPositiveDefinite_harmonicMulOp,
    LinearPMap.hasCompactInverse_harmonicMulOp.hasCompactResolvent⟩

/-- Every `exampleBasis n` is an eigenvector of `harmonicMulOp` with eigenvalue `n + 1`. -/
theorem harmonicMulOp_exampleBasis (n : ℕ) :
    ∃ hn : exampleBasis n ∈ LinearPMap.harmonicMulOp.domain,
      LinearPMap.harmonicMulOp ⟨exampleBasis n, hn⟩ = exampleEigenval n • exampleBasis n := by
  have hmem : exampleBasis n ∈ LinearPMap.harmonicMulOp.domain := by
    rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff]
    refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
    rw [exampleBasis_apply, lp.single_apply,
      Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hk), mul_zero, zero_pow two_ne_zero]
  refine ⟨hmem, ?_⟩
  ext k
  rw [LinearPMap.harmonicMulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    exampleEigenval_apply]
  change ((k : ℝ) + 1) * (exampleBasis n) k = ((n : ℝ) + 1) * (exampleBasis n) k
  rw [exampleBasis_apply, lp.single_apply]
  by_cases hkn : k = n <;> simp [hkn, Pi.single_eq_of_ne]

end PrincipalWitness

/-! ### Actuators, sensors, unstable reaction, compatibility, and open-loop instability -/

section ControlSystemWitness

/-- Distributed actuator operator `B : ℝ² →L[ℝ] ℓ²(ℕ, ℝ)` mapping `u ↦ u 0 • e₀ + u 1 • e₁`. -/
def exampleB : EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ({ toFun := fun u ↦ u 0 • exampleBasis 0 + u 1 • exampleBasis 1
     map_add' := fun u v ↦ by simp only [PiLp.add_apply, add_smul]; abel
     map_smul' := fun c u ↦ by
       simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] } :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).toContinuousLinearMap

@[simp]
theorem exampleB_apply (u : EuclideanSpace ℝ (Fin 2)) :
    exampleB u = u 0 • exampleBasis 0 + u 1 • exampleBasis 1 := by rfl

/-- Collocated sensor operator `C : ℓ²(ℕ, ℝ) →L[ℝ] ℝ²` mapping `z ↦ (z 0, z 1)`. -/
def exampleC : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ z (i : ℕ))
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext i; simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext i; simp }
    1 fun z ↦ by
      rw [one_mul]
      change ‖WithLp.toLp 2 (fun i : Fin 2 ↦ z (i : ℕ))‖ ≤ ‖z‖
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ z (i : ℕ))‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have hlhs : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ z (i : ℕ))‖ ^ 2 =
            ∑ n ∈ ({0, 1} : Finset ℕ), ‖z n‖ ^ 2 := by
          simpa [Fin.sum_univ_two, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] using
            EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun i : Fin 2 ↦ z (i : ℕ)))
        have hhas : HasSum (fun n : ℕ ↦ ‖z n‖ ^ 2) (‖z‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.hasSum_norm (p := 2) (by norm_num) z
        rw [hlhs, ← hhas.tsum_eq]
        exact Summable.sum_le_tsum {0, 1} (fun _ _ ↦ sq_nonneg _) hhas.summable
      simpa only [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq

@[simp]
theorem exampleC_apply (z : lp (fun _ : ℕ ↦ ℝ) 2) (i : Fin 2) :
    exampleC z i = z (i : ℕ) := by rfl

/-- Unstable low-frequency reaction operator `Aᵣ = -3 P₂` on `ℓ²(ℕ, ℝ)`. -/
def exampleAr : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (-3 : ℝ) • criticalProj exampleBasis 2

theorem exampleAr_def : exampleAr = (-3 : ℝ) • criticalProj exampleBasis 2 := by rfl

/-- Singular compatibility gain `K₀ = I₂ : ℝ² →L[ℝ] ℝ²`. -/
def exampleK0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

theorem exampleK0_def : exampleK0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Compatible singular perturbation operator `A₁ = B K₀ C`. -/
def exampleA1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  exampleB.comp (exampleK0.comp exampleC)

theorem exampleA1_def : exampleA1 = exampleB.comp (exampleK0.comp exampleC) := by rfl

/-- Stabilizing static output feedback gain `K₁ = -5 I₂ : ℝ² →L[ℝ] ℝ²`. -/
def exampleK1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

theorem exampleK1_def :
    exampleK1 = (-5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by rfl

private lemma criticalProj_basis_zero :
    criticalProj exampleBasis 2 (exampleBasis 0) = exampleBasis 0 := by
  rw [criticalProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr
    (basis_mem_criticalSubspace exampleBasis (by norm_num))

/-- Identity `B C = P₂`, where `P₂` is the orthogonal projection onto `span {e₀, e₁}`. -/
theorem exampleB_comp_exampleC : exampleB.comp exampleC = criticalProj exampleBasis 2 := by
  ext1 z
  rw [ContinuousLinearMap.comp_apply, exampleB_apply,
    criticalProj_eq_finiteProjection exampleBasis (by norm_num : 1 ≤ 2),
    HilbertBasis.finiteProjection_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, HilbertBasis.repr_apply_apply,
    exampleBasis_repr_apply, exampleC_apply]

/-- `exampleA1` coincides with the critical projection `P₂`. -/
theorem exampleA1_eq_criticalProj : exampleA1 = criticalProj exampleBasis 2 := by
  rw [exampleA1_def, exampleK0_def, ContinuousLinearMap.id_comp, exampleB_comp_exampleC]

/-- The actuator operator `exampleB` is nonzero. -/
theorem exampleB_ne_zero : exampleB ≠ 0 := by
  intro h0
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
    T (EuclideanSpace.single 0 (1 : ℝ))) h0
  exact exampleBasis.orthonormal.ne_zero 0 (by simpa [exampleB_apply] using h)

/-- The sensor operator `exampleC` is nonzero. -/
theorem exampleC_ne_zero : exampleC ≠ 0 := by
  intro h0
  have h := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    T (exampleBasis 0) 0) h0
  simp [exampleC_apply, exampleBasis_apply, lp.single_apply] at h

/-- The open-loop reaction operator `exampleAr` is nonzero. -/
theorem exampleAr_ne_zero : exampleAr ≠ 0 := by
  intro h0
  have h := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
    ⟪exampleBasis 0, T (exampleBasis 0)⟫_ℝ) h0
  rw [exampleAr_def, smul_apply, criticalProj_basis_zero, zero_apply, inner_zero_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, exampleBasis.orthonormal.1 0] at h
  norm_num at h

/-- The singular perturbation operator `exampleA1` is nonzero. -/
theorem exampleA1_ne_zero : exampleA1 ≠ 0 := by
  intro h0
  have h := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 ↦
    T (exampleBasis 0)) h0
  rw [exampleA1_eq_criticalProj, criticalProj_basis_zero, zero_apply] at h
  exact exampleBasis.orthonormal.ne_zero 0 h

/-- The compatibility defect vanishes identically (`D = A₁ - B K₀ C = 0`). -/
theorem compatibilityDefect_example_eq_zero :
    compatibilityDefect exampleA1 exampleB exampleC exampleK0 = 0 :=
  (compatibilityDefect_eq_zero_iff exampleA1 exampleB exampleC exampleK0).mpr exampleA1_def

/-- The operator factorization conditions `ker C ≤ ker A₁` and `range A₁ ≤ range B` hold. -/
theorem factorization_example :
    LinearMap.ker (exampleC : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≤
        LinearMap.ker (exampleA1 : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      LinearMap.range (exampleA1 : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ≤
        LinearMap.range (exampleB : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
  (operator_factorization_iff exampleA1 exampleB exampleC).mp ⟨exampleK0, exampleA1_def⟩

/-- `exampleA1` has finite rank at most `min 2 2 = 2`. -/
theorem finite_rank_exampleA1 :
    (exampleA1 : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).HasFiniteRange ∧
      Module.finrank ℝ
        (LinearMap.range (exampleA1 : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) ≤ 2 :=
  finite_rank_of_compatibility ⟨exampleK0, exampleA1_def⟩

/-- Closed-form identity `L_K = Aᵣ - B K₁ C = 2 P₂`. -/
theorem regularFeedbackOp_example_eq :
    regularFeedbackOp exampleAr exampleB exampleC exampleK1 =
      (2 : ℝ) • criticalProj exampleBasis 2 := by
  rw [regularFeedbackOp_def, exampleAr_def, exampleK1_def]
  have hcomp : exampleB.comp
      (((-5 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).comp exampleC) =
      (-5 : ℝ) • criticalProj exampleBasis 2 := by
    ext1 z; simp [exampleB_comp_exampleC]
  rw [hcomp, ← sub_smul]
  norm_num

/-- At `d = 1 ∈ [4 / 5, 6 / 5]`, `frozenOpenLoop harmonicMulOp exampleAr 1` has positive
unstable eigenvalue `2 > 0` on `e₀`. -/
theorem frozenOpenLoop_one_unstable_eigval :
    ∃ hn : exampleBasis 0 ∈ (frozenOpenLoop (LinearPMap.harmonicMulOp :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) exampleAr 1).domain,
      frozenOpenLoop (LinearPMap.harmonicMulOp :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) exampleAr 1 ⟨exampleBasis 0, hn⟩ =
          (2 : ℝ) • exampleBasis 0 := by
  obtain ⟨hdom, hA0⟩ := harmonicMulOp_exampleBasis 0
  have hdom' : exampleBasis 0 ∈ (frozenOpenLoop (LinearPMap.harmonicMulOp :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) exampleAr 1).domain :=
    (frozenOpenLoop_domain _ exampleAr 1).symm ▸ hdom
  refine ⟨hdom', ?_⟩
  have happ := frozenOpenLoop_apply (LinearPMap.harmonicMulOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) exampleAr 1 ⟨exampleBasis 0, hdom⟩
  change frozenOpenLoop (LinearPMap.harmonicMulOp :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) exampleAr 1
      ⟨exampleBasis 0, (frozenOpenLoop_domain _ exampleAr 1).symm ▸ hdom⟩ = _
  rw [happ]
  change -exampleAr (exampleBasis 0) -
      (1 : ℝ) • LinearPMap.harmonicMulOp ⟨exampleBasis 0, hdom⟩ = (2 : ℝ) • exampleBasis 0
  rw [hA0, one_smul, exampleEigenval_apply, Nat.cast_zero, zero_add, one_smul, exampleAr_def,
    smul_apply, criticalProj_basis_zero]
  module

/-- The frozen open-loop `C₀`-semigroup at `d = 1` grows like `exp (2 * t)` along `e₀`, so the
open-loop system is genuinely unstable. -/
theorem frozenOpenLoop_one_semigroup_unstable :
    ∃ S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2),
      S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp exampleAr 1 ∧
      (∀ t : ℝ, 0 ≤ t → S_ol.realOperator t (exampleBasis 0) = Real.exp (2 * t) • exampleBasis 0) ∧
      ¬ ∃ (M ω : ℝ), 0 < M ∧ 0 < ω ∧
        ∀ t : ℝ, 0 ≤ t → ‖S_ol.realOperator t‖ ≤ M * Real.exp (-ω * t) := by
  obtain ⟨S_ol, hS_ol, -⟩ :=
    exists_frozenOpenLoop_semigroup isPrincipalOperator_harmonicMulOp exampleAr one_pos
  obtain ⟨hdom, heig⟩ := frozenOpenLoop_one_unstable_eigval
  have hSdom : exampleBasis 0 ∈ S_ol.generator.domain := hS_ol ▸ hdom
  have hSeig : S_ol.generator ⟨exampleBasis 0, hSdom⟩ = (2 : ℝ) • exampleBasis 0 :=
    (LinearPMap.congr_fun hS_ol hSdom hdom).trans heig
  let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ Real.exp (2 * t) • exampleBasis 0
  let u' : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ (2 * Real.exp (2 * t)) • exampleBasis 0
  have hclass : TauCeti.Semigroups.IsClassicalSolution S_ol.generator (exampleBasis 0) u := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨by simp [u], u', (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).smul continuous_const |>.continuousOn, fun t _ ↦ ?_⟩
    have hut : u t ∈ S_ol.generator.domain := S_ol.generator.domain.smul_mem _ hSdom
    refine ⟨hut, ?_, ?_⟩
    · have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * τ)) (2 * Real.exp (2 * t)) t := by
        simpa only [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)
      exact (hexp.smul_const (exampleBasis 0)).hasDerivWithinAt
    · have hsub : (⟨u t, hut⟩ : S_ol.generator.domain) =
          Real.exp (2 * t) • ⟨exampleBasis 0, hSdom⟩ := rfl
      rw [hsub, S_ol.generator.map_smul, hSeig, smul_smul, mul_comm]
  have horbit : ∀ t : ℝ, 0 ≤ t →
      S_ol.realOperator t (exampleBasis 0) = Real.exp (2 * t) • exampleBasis 0 := fun t ht ↦
    (hclass.eq_realOperator ht).symm
  refine ⟨S_ol, hS_ol, horbit, fun ⟨M, ω, hM, hω, hbound⟩ ↦ ?_⟩
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ M * Real.exp (-ω * t) := fun t ht ↦ by
    have hnorm : ‖S_ol.realOperator t (exampleBasis 0)‖ = Real.exp (2 * t) := by
      rw [horbit t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        exampleBasis.orthonormal.1 0, mul_one]
    have hle := ((S_ol.realOperator t).le_opNorm (exampleBasis 0)).trans
      (by simpa [exampleBasis.orthonormal.1 0] using hbound t ht)
    rw [hnorm] at hle
    simpa only [neg_mul] using (Real.one_le_exp (by positivity : 0 ≤ 2 * t)).trans hle
  have htend : Tendsto (fun t : ℝ ↦ M * Real.exp (-ω * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (-ω) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul M
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_atTop.2 ⟨(0 : ℝ), h1⟩)]

end ControlSystemWitness

/-! ### Critical LMI, residual margin, small-gain verification, and joint certificate -/

section StabilityWitness

/-- Critical quadratic Lyapunov weight `P = I_{X_c}` on `criticalSubspace exampleBasis 2`. -/
def exampleWeight : criticalSubspace exampleBasis 2 →L[ℝ] criticalSubspace exampleBasis 2 :=
  ContinuousLinearMap.id ℝ (criticalSubspace exampleBasis 2)

@[simp]
theorem exampleWeight_apply (x : criticalSubspace exampleBasis 2) : exampleWeight x = x := by rfl

/-- `exampleWeight = I_{X_c}` satisfies `IsCriticalWeight`. -/
theorem isCriticalWeight_example : IsCriticalWeight exampleBasis 2 exampleWeight := by
  rw [isCriticalWeight_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (fun _ _ ↦ rfl), fun x hx ↦ ?_⟩
  rw [exampleWeight_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

private lemma coe_criticalSubspace_two_eq (x : criticalSubspace exampleBasis 2) :
    (x : lp (fun _ : ℕ ↦ ℝ) 2) =
      ⟪exampleBasis 0, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ • exampleBasis 0 +
        ⟪exampleBasis 1, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ • exampleBasis 1 := by
  have hp : criticalProj exampleBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2) =
      (x : lp (fun _ : ℕ ↦ ℝ) 2) :=
    criticalProj_def exampleBasis 2 ▸ Submodule.starProjection_eq_self_iff.mpr x.property
  conv_lhs =>
    rw [← hp, criticalProj_eq_finiteProjection exampleBasis (by norm_num : 1 ≤ 2),
      HilbertBasis.finiteProjection_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, HilbertBasis.repr_apply_apply]

private lemma exampleBasis_inner_eq (i j : ℕ) :
    ⟪exampleBasis i, exampleBasis j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [exampleBasis.orthonormal.1 i]
  · simp [hij, exampleBasis.orthonormal.2 hij]

private lemma norm_sq_criticalSubspace_two (x : criticalSubspace exampleBasis 2) :
    ‖x‖ ^ 2 =
      ⟪exampleBasis 0, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ 2 +
        ⟪exampleBasis 1, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ 2 := by
  have hcoe : ‖x‖ = ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ := rfl
  rw [hcoe, ← real_inner_self_eq_norm_sq]
  conv_lhs => rw [coe_criticalSubspace_two_eq x]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, exampleBasis_inner_eq]
  norm_num; ring

private lemma inner_criticalPrincipalOp_two (x : criticalSubspace exampleBasis 2) :
    ⟪(criticalPrincipalOp exampleBasis exampleEigenval 2 x : lp (fun _ : ℕ ↦ ℝ) 2),
        (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ =
      ⟪exampleBasis 0, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ 2 +
        2 * ⟪exampleBasis 1, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ 2 := by
  rw [criticalPrincipalOp_apply, Fin.sum_univ_two]
  conv_lhs => arg 2; rw [coe_criticalSubspace_two_eq x]
  simp only [Fin.val_zero, Fin.val_one, exampleEigenval_apply, Nat.cast_zero, Nat.cast_one,
    zero_add, one_mul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, exampleBasis_inner_eq]
  norm_num; ring

/-- The closed-loop critical subsystem satisfies the common quadratic LMI on `[4 / 5, 6 / 5]` with
`P = I_{X_c}` and decay margin `μ_c = 14 / 5`. -/
theorem satisfiesCriticalLMI_example :
    SatisfiesCriticalLMI exampleBasis exampleEigenval
      (regularFeedbackOp exampleAr exampleB exampleC exampleK1)
      (4 / 5) (6 / 5) 2 exampleWeight (14 / 5) := by
  rw [satisfiesCriticalLMI_iff_inner]
  refine ⟨isCriticalWeight_example, by norm_num, fun d hd x ↦ ?_⟩
  rw [exampleWeight_apply, exampleWeight_apply, Submodule.coe_inner, Submodule.coe_inner,
    coe_blockGcc_apply, regularFeedbackOp_example_eq]
  have hpx : criticalProj exampleBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2) =
      (x : lp (fun _ : ℕ ↦ ℝ) 2) :=
    criticalProj_def exampleBasis 2 ▸ Submodule.starProjection_eq_self_iff.mpr x.property
  have hLx : ((2 : ℝ) • criticalProj exampleBasis 2) (x : lp (fun _ : ℕ ↦ ℝ) 2) =
      (2 : ℝ) • (x : lp (fun _ : ℕ ↦ ℝ) 2) := by rw [smul_apply, hpx]
  rw [hLx, ContinuousLinearMap.map_smul, hpx, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, inner_criticalPrincipalOp_two]
  have hge : ‖x‖ ^ 2 ≤
      ⟪exampleBasis 0, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ 2 +
        2 * ⟪exampleBasis 1, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ 2 := by
    rw [norm_sq_criticalSubspace_two]
    nlinarith [sq_nonneg (⟪exampleBasis 1, (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ)]
  have hsub : ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 = ‖x‖ ^ 2 := rfl
  rw [hsub]
  nlinarith [hd.1, sq_nonneg ‖x‖]

private lemma regularFeedbackOp_example_apply_residual (x : residualSubspace exampleBasis 2) :
    regularFeedbackOp exampleAr exampleB exampleC exampleK1 (x : lp (fun _ : ℕ ↦ ℝ) 2) = 0 := by
  rw [regularFeedbackOp_example_eq, smul_apply, criticalProj_def]
  have hmem : (x : lp (fun _ : ℕ ↦ ℝ) 2) ∈ (criticalSubspace exampleBasis 2)ᗮ :=
    (residualSubspace_def exampleBasis 2) ▸ x.property
  rw [(Submodule.starProjection_apply_eq_zero_iff (criticalSubspace exampleBasis 2)).mpr hmem,
    smul_zero]

/-- On `N = 2`, the residual antidissipative constant vanishes (`ℓ_s = 0`). -/
theorem residualAntidissip_example_eq_zero :
    residualAntidissip exampleBasis
      (regularFeedbackOp exampleAr exampleB exampleC exampleK1) 2 = 0 := by
  rw [residualAntidissip_def]
  let S : Set ℝ := {r : ℝ | ∃ x : residualSubspace exampleBasis 2,
    ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 ∧
    r = ⟪-(residualProj exampleBasis 2 (regularFeedbackOp exampleAr exampleB exampleC exampleK1
      (residualProj exampleBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2)))),
      (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ}
  have hzero : ∀ r ∈ S, r = 0 := by
    rintro r ⟨x, -, rfl⟩
    have hrx : residualProj exampleBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2) =
        (x : lp (fun _ : ℕ ↦ ℝ) 2) :=
      residualProj_def exampleBasis 2 ▸ Submodule.starProjection_eq_self_iff.mpr x.property
    rw [hrx, regularFeedbackOp_example_apply_residual x, map_zero, neg_zero, inner_zero_left]
  have hne : S.Nonempty :=
    ⟨_, ⟨exampleBasis 2, basis_mem_residualSubspace exampleBasis le_rfl⟩,
      exampleBasis.orthonormal.1 2, rfl⟩
  have hsup : sSup S ≤ 0 := csSup_le hne fun y hy ↦ (hzero y hy).le
  obtain ⟨r, hr⟩ := hne
  exact le_antisymm hsup ((hzero r hr) ▸ le_csSup ⟨0, fun y hy ↦ (hzero y hy).le⟩ hr)

/-- On `N = 2`, the residual dissipation margin equals `μ_s = (4 / 5) * 3 = 12 / 5 > 0`. -/
theorem residualMargin_example_eq :
    residualMargin exampleBasis exampleEigenval
      (regularFeedbackOp exampleAr exampleB exampleC exampleK1) (4 / 5) 2 = 12 / 5 := by
  rw [residualMargin_def, residualAntidissip_example_eq_zero, exampleEigenval_apply]
  norm_num

/-- On `N = 2`, the weighted critical-from-residual spillover constant vanishes (`γ_{cs} = 0`). -/
theorem weightedGammaCS_example_eq_zero :
    weightedGammaCS (regularFeedbackOp exampleAr exampleB exampleC exampleK1)
      isCriticalWeight_example = 0 := by
  have hzero :
      blockGcs exampleBasis (regularFeedbackOp exampleAr exampleB exampleC exampleK1) 2 = 0 := by
    ext1 x; apply Subtype.ext
    rw [coe_blockGcs_apply, regularFeedbackOp_example_apply_residual x, map_zero, neg_zero,
      zero_apply, Submodule.coe_zero]
  rw [weightedGammaCS_def, hzero, ContinuousLinearMap.comp_zero, norm_zero]

/-- On `N = 2`, the weighted residual-from-critical spillover constant vanishes (`γ_{sc} = 0`). -/
theorem weightedGammaSC_example_eq_zero :
    weightedGammaSC (regularFeedbackOp exampleAr exampleB exampleC exampleK1)
      isCriticalWeight_example = 0 := by
  have hzero :
      blockGsc exampleBasis (regularFeedbackOp exampleAr exampleB exampleC exampleK1) 2 = 0 := by
    ext1 x; apply Subtype.ext
    rw [coe_blockGsc_apply, regularFeedbackOp_example_eq, smul_apply,
      ContinuousLinearMap.map_smul, zero_apply, Submodule.coe_zero]
    have hpc : criticalProj exampleBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2) =
        (x : lp (fun _ : ℕ ↦ ℝ) 2) :=
      criticalProj_def exampleBasis 2 ▸ Submodule.starProjection_eq_self_iff.mpr x.property
    have hqr : residualProj exampleBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2) = 0 := by
      rw [residualProj_def, Submodule.starProjection_apply_eq_zero_iff,
        residualSubspace_def, Submodule.orthogonal_orthogonal]
      exact x.property
    rw [hpc, hqr, smul_zero, neg_zero]
  rw [weightedGammaSC_def, hzero, ContinuousLinearMap.zero_comp, norm_zero]

/-- Strict small-gain inequality `γ_{cs} γ_{sc} < μ_c μ_s` holds on `N = 2`. -/
theorem smallGain_example_lt :
    weightedGammaCS (regularFeedbackOp exampleAr exampleB exampleC exampleK1)
        satisfiesCriticalLMI_example.isCriticalWeight *
      weightedGammaSC (regularFeedbackOp exampleAr exampleB exampleC exampleK1)
        satisfiesCriticalLMI_example.isCriticalWeight <
      (14 / 5 : ℝ) *
        residualMargin exampleBasis exampleEigenval
          (regularFeedbackOp exampleAr exampleB exampleC exampleK1) (4 / 5) 2 := by
  rw [weightedGammaCS_example_eq_zero, weightedGammaSC_example_eq_zero, residualMargin_example_eq]
  norm_num

/-- **Infinite-Dimensional Joint Non-Vacuity Witness (Section 9)**:
on `ℓ²(ℕ, ℝ)` with `A₀ = harmonicMulOp`, `(exampleAlpha, exampleBeta)` satisfies
`IsAdmissibleTemporal` and `IsStrongTemporalDegeneracy`, `exampleTrajectory` is an admissible
trajectory in `[4 / 5, 6 / 5]`, `(exampleAr, exampleA1, exampleB, exampleC, exampleK0, exampleK1)`
are nontrivial with zero compatibility defect, the open-loop system at `d = 1` has unstable
eigenvalue `2 > 0` and an exponentially growing semigroup, and `explicit_small_gain_criterion`
yields trajectory-independent `(M, ω)` uniformly exponentially stabilizing every regular closed-loop
evolution family and every frozen closed-loop `C₀`-semigroup for `d₀ ∈ [4 / 5, 6 / 5]`. -/
theorem infinite_dim_parabolic_joint_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    IsPrincipalOperator (LinearPMap.harmonicMulOp :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
    (∀ T : ℝ, 0 < T →
      IsAdmissibleTemporal T exampleAlpha exampleBeta (4 / 5) (6 / 5) ∧
        IsStrongTemporalDegeneracy T exampleAlpha) ∧
    IsAdmissibleTrajectory (4 / 5) (6 / 5) exampleTrajectory ∧
    exampleB ≠ 0 ∧ exampleC ≠ 0 ∧ exampleAr ≠ 0 ∧ exampleA1 ≠ 0 ∧
    compatibilityDefect exampleA1 exampleB exampleC exampleK0 = 0 ∧
    (∃ hn : exampleBasis 0 ∈ (frozenOpenLoop (LinearPMap.harmonicMulOp :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) exampleAr 1).domain,
      frozenOpenLoop (LinearPMap.harmonicMulOp :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) exampleAr 1 ⟨exampleBasis 0, hn⟩ =
          (2 : ℝ) • exampleBasis 0) ∧
    (∃ S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2),
      S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp exampleAr 1 ∧
      ¬ ∃ (M ω : ℝ), 0 < M ∧ 0 < ω ∧
        ∀ t : ℝ, 0 ≤ t → ‖S_ol.realOperator t‖ ≤ M * Real.exp (-ω * t)) ∧
    ∃ M ω : ℝ, 1 ≤ M ∧ 0 < ω ∧
      (∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2},
        IsAdmissibleTrajectory (4 / 5) (6 / 5) d →
        IsRegularEvolutionFamily d LinearPMap.harmonicMulOp
          (regularFeedbackOp exampleAr exampleB exampleC exampleK1) 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s))) ∧
      (∀ d₀ ∈ Set.Icc (4 / 5 : ℝ) (6 / 5),
        ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2),
          S.generator = frozenClosedLoop LinearPMap.harmonicMulOp exampleAr exampleB exampleC
            exampleK1 d₀ ∧
          ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (-ω * t)) := by
  have hμs : 0 < residualMargin exampleBasis exampleEigenval
      (regularFeedbackOp exampleAr exampleB exampleC exampleK1) (4 / 5) 2 := by
    rw [residualMargin_example_eq]; norm_num
  obtain ⟨M, ω, hM, hω, hstab⟩ := explicit_small_gain_criterion isPrincipalOperator_harmonicMulOp
    exampleEigenval_mono harmonicMulOp_exampleBasis (by norm_num : (0 : ℝ) < 4 / 5)
    satisfiesCriticalLMI_example hμs smallGain_example_lt
  obtain ⟨S_ol, hS_ol, _, hS_ol_unstab⟩ := frozenOpenLoop_one_semigroup_unstable
  refine ⟨not_finiteDimensional_exampleSpace, isPrincipalOperator_harmonicMulOp,
    fun _ hT ↦ ⟨isAdmissibleTemporal_example hT, isStrongTemporalDegeneracy_example hT⟩,
    isAdmissibleTrajectory_example, exampleB_ne_zero, exampleC_ne_zero, exampleAr_ne_zero,
    exampleA1_ne_zero, compatibilityDefect_example_eq_zero, frozenOpenLoop_one_unstable_eigval,
    ⟨S_ol, hS_ol, hS_ol_unstab⟩, M, ω, hM, hω, hstab, fun d₀ hd₀ ↦ ?_⟩
  obtain ⟨S, hS, -⟩ := exists_frozenClosedLoop_semigroup isPrincipalOperator_harmonicMulOp
    exampleAr exampleB exampleC exampleK1 (lt_of_lt_of_le (by norm_num) hd₀.1)
  refine ⟨S, hS, fun t ht ↦ ?_⟩
  have hgen : S.generator =
      ((-regularFeedbackOp exampleAr exampleB exampleC exampleK1 :
          lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :
        lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) +ᵥ
        (-(d₀ • (LinearPMap.harmonicMulOp :
          lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2))) :=
    (frozenClosedLoop_def LinearPMap.harmonicMulOp exampleAr exampleB exampleC exampleK1 d₀) ▸ hS
  simpa only [sub_zero] using hstab (isAdmissibleTrajectory_const hd₀)
    (isRegularEvolutionFamily_of_generator_eq hgen) 0 t le_rfl ht

end StabilityWitness

end Papers.arxiv_2609_03136

end
