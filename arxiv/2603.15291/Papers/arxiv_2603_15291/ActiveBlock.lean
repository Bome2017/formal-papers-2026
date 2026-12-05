module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian,
   "Classification in Active Dimension 2 for Weighted Residual Dynamics",
   arXiv:2603.15291 (v1), https://arxiv.org/abs/2603.15291v1.
   Original paper copyright (c) 2026 James Tian, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2603_15291.Defs
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Finite-Dimensional Support Stabilization and Reduction to the Active Block

This module formalizes kernel growth, support shrinkage, finite-dimensional support stabilization,
reducing block decomposition onto the stabilized active subspace, the induced compressed weighted
residual recursion, and the stationarity-versus-determinant-decay dichotomy for weighted residual
dynamics on complex Hilbert spaces from Section 2 of James Tian, *Classification in Active
Dimension 2 for Weighted Residual Dynamics*, `arXiv:2603.15291v1`.

Along the weighted residual iteration `R_0 = R`, `R_{n+1} = weightedResidual W R_n` for `W ≤ 1` and
`0 ≤ R`, the kernels `ker R_n` form a monotone increasing chain on any Hilbert space, and in finite
dimension the ranges `E_n = range R_n = (ker R_n)ᗮ` form an antitone chain that stabilizes at
`E = stabilizedSupport W R = ⨅ n, range R_n` from step `N = stabilizedSupportStep W R` onward. For
every `n ≥ N`, the subspace `E` reduces `R_n`, decomposing `R_n = 0 ⊕ T_n` relative to
`H = Eᗮ ⊕ E` where `T_n = activeBlockIter W R n` is strictly positive on `E`. When
`W = rankOne ℂ u u` with `‖u‖ = 1`, the active blocks satisfy the compressed weighted recursion
`T_{n+1} = weightedResidual (rankOne ℂ u_E u_E) T_n` driven by `u_E = activeDefectVec u R`: either
`u_E = 0` and `(T_n)_{n ≥ N}` is stationary, or `u_E ≠ 0`, `0 < ‖u_E‖ < 1`, and `det T_n` decays
geometrically at rate `1 - ‖u_E‖ ^ 2` toward `0`.

## Main declarations

* `Papers.arxiv_2603_15291.range_toLinearMap_eq_ker_orthogonal`,
  `Papers.arxiv_2603_15291.ker_weightedResidual_le`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_le_succ`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_mono`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_succ_le`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_anti`: orthogonal complement duality between
  kernel and range in finite dimension, kernel growth on general Hilbert spaces, and support
  shrinkage in finite dimension (with rank-one projection specializations).
* `Papers.arxiv_2603_15291.stabilizedSupport`, `Papers.arxiv_2603_15291.stabilizedSupportStep`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_eq_stabilizedSupport`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_eq_stabilizedSupport_orthogonal`,
  `Papers.arxiv_2603_15291.exists_stabilized_range_weightedResidualIter`: the intersection support
  subspace `E = ⨅ n, range R_n`, the minimal finite-dimensional stabilization threshold `N`, and
  eventual stabilization of ranges and kernels.
* `Papers.arxiv_2603_15291.activeBlockIter`,
  `Papers.arxiv_2603_15291.isReducing_stabilizedSupport_weightedResidualIter`,
  `Papers.arxiv_2603_15291.coe_activeBlockIter_apply`,
  `Papers.arxiv_2603_15291.conj_stabilizedSupport_weightedResidualIter`,
  `Papers.arxiv_2603_15291.conj_orthogonal_stabilizedSupport_weightedResidualIter`,
  `Papers.arxiv_2603_15291.isStrictlyPositive_activeBlockIter`: the compressed active-block
  iterates
  `T_n` on `↥(stabilizedSupport W R)`, reducing block decomposition `R_n = 0 ⊕ T_n` relative to
  `Eᗮ ⊕ E`, and strict positivity of `T_n` for `n ≥ N`.
* `Papers.arxiv_2603_15291.activeDefectVec`,
  `Papers.arxiv_2603_15291.activeBlockIter_succ`,
  `Papers.arxiv_2603_15291.activeBlockIter_rankOne_succ`,
  `Papers.arxiv_2603_15291.activeBlockIter_rankOne_eq_weightedResidualIter`: the projected defect
  vector `u_E = P_E u` and the induced weighted residual recursion on the stabilized active block.
* `Papers.arxiv_2603_15291.det_one_sub_rankOne`,
  `Papers.arxiv_2603_15291.det_weightedResidual_rankOne`,
  `Papers.arxiv_2603_15291.det_ne_zero_of_isStrictlyPositive`,
  `Papers.arxiv_2603_15291.activeBlockIter_succ_of_activeDefectVec_eq_zero`,
  `Papers.arxiv_2603_15291.activeBlockIter_eq_of_activeDefectVec_eq_zero`,
  `Papers.arxiv_2603_15291.norm_activeDefectVec_mem_Ioo`,
  `Papers.arxiv_2603_15291.not_isStarProjection_rankOne_activeDefectVec`,
  `Papers.arxiv_2603_15291.det_activeBlockIter_succ`,
  `Papers.arxiv_2603_15291.det_activeBlockIter_eq_pow_mul`,
  `Papers.arxiv_2603_15291.tendsto_det_activeBlockIter_zero`: determinant multiplicative identity
  for
  rank-one weighted residuals, stationarity when `u_E = 0`, strict contraction `0 < ‖u_E‖ < 1` when
  `u_E ≠ 0`, and geometric decay `det T_n → 0`.
* `Papers.arxiv_2603_15291.exists_support_drop_and_det_decay_finThree`,
  `Papers.arxiv_2603_15291.exists_stationary_activeBlock_finTwo`: concrete non-vacuity witnesses
  on
  `EuclideanSpace ℂ (Fin 3)` and `EuclideanSpace ℂ (Fin 2)` exhibiting both strict initial support
  drop with geometric determinant decay and nontrivial stationarity when `u_E = 0`.

## Source correspondence

Corresponds to `arXiv:2603.15291v1` (`wr-limit.tex`):
* `\label{prop:2-3}`, preamble & item (1) (lines 330–339, 385–387):
  `Papers.arxiv_2603_15291.range_toLinearMap_eq_ker_orthogonal`,
  `Papers.arxiv_2603_15291.range_toLinearMap_eq_ker_orthogonal_of_nonneg`,
  `Papers.arxiv_2603_15291.ker_weightedResidual_le`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_le_succ`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_mono`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_rankOne_le_succ`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_rankOne_mono`,
  `Papers.arxiv_2603_15291.range_weightedResidual_le`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_succ_le`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_anti`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_rankOne_succ_le`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_rankOne_anti`.
* `\label{prop:2-3}`, item (2) (lines 340–343, 389–391):
  `Papers.arxiv_2603_15291.stabilizedSupport`,
  `Papers.arxiv_2603_15291.stabilizedSupportStep`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_eq_stabilizedSupport`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_eq_stabilizedSupport_orthogonal`,
  `Papers.arxiv_2603_15291.range_weightedResidualIter_rankOne_eq_stabilizedSupport`,
  `Papers.arxiv_2603_15291.ker_weightedResidualIter_rankOne_eq_stabilizedSupport_orthogonal`,
  `Papers.arxiv_2603_15291.exists_stabilized_range_weightedResidualIter`.
* `\label{prop:2-3}`, item (3) (lines 344–356, 393–401):
  `Papers.arxiv_2603_15291.activeBlockIter`,
  `Papers.arxiv_2603_15291.activeBlockIter_nonneg`,
  `Papers.arxiv_2603_15291.isReducing_stabilizedSupport_weightedResidualIter`,
  `Papers.arxiv_2603_15291.coe_activeBlockIter_apply`,
  `Papers.arxiv_2603_15291.conj_stabilizedSupport_weightedResidualIter`,
  `Papers.arxiv_2603_15291.conj_orthogonal_stabilizedSupport_weightedResidualIter`,
  `Papers.arxiv_2603_15291.ker_activeBlockIter_eq_bot`,
  `Papers.arxiv_2603_15291.isUnit_activeBlockIter`,
  `Papers.arxiv_2603_15291.isStrictlyPositive_activeBlockIter`,
  `Papers.arxiv_2603_15291.isReducing_stabilizedSupport_weightedResidualIter_rankOne`,
  `Papers.arxiv_2603_15291.conj_orthogonal_stabilizedSupport_weightedResidualIter_rankOne`,
  `Papers.arxiv_2603_15291.isStrictlyPositive_activeBlockIter_rankOne`.
* `\label{prop:2-3}`, item (4) and `\label{eq:2-1}` (lines 357–360, 403–418, 457–468):
  `Papers.arxiv_2603_15291.activeDefectVec`,
  `Papers.arxiv_2603_15291.activeBlockIter_succ`,
  `Papers.arxiv_2603_15291.activeBlockIter_rankOne_succ`,
  `Papers.arxiv_2603_15291.activeBlockIter_rankOne_eq_weightedResidualIter`,
  `Papers.arxiv_2603_15291.not_isStarProjection_rankOne_activeDefectVec`.
* `\label{prop:2-3}`, item (5) (lines 361–380, 420–454):
  `Papers.arxiv_2603_15291.det_one_sub_rankOne`,
  `Papers.arxiv_2603_15291.det_weightedResidual_rankOne`,
  `Papers.arxiv_2603_15291.det_ne_zero_of_isStrictlyPositive`,
  `Papers.arxiv_2603_15291.activeBlockIter_succ_of_activeDefectVec_eq_zero`,
  `Papers.arxiv_2603_15291.activeBlockIter_eq_of_activeDefectVec_eq_zero`,
  `Papers.arxiv_2603_15291.norm_activeDefectVec_mem_Ioo`,
  `Papers.arxiv_2603_15291.det_activeBlockIter_succ`,
  `Papers.arxiv_2603_15291.det_activeBlockIter_eq_pow_mul`,
  `Papers.arxiv_2603_15291.tendsto_det_activeBlockIter_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_15291

open Filter InnerProductSpace Topology
open ContinuousLinearMap Submodule
open scoped InnerProductSpace InnerProduct

/-! ### Section 1: Kernel Growth and Finite-Dimensional Support Shrinkage -/

section KernelGrowth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For any bounded operator `W` and nonnegative operator `R` on a complex Hilbert space, the
kernel of `R` is contained in the kernel of `weightedResidual W R`. -/
theorem ker_weightedResidual_le (W : H →L[ℂ] H) {R : H →L[ℂ] H} (hR : 0 ≤ R) :
    LinearMap.ker R.toLinearMap ≤ LinearMap.ker (weightedResidual W R).toLinearMap := by
  intro x hx
  rw [LinearMap.mem_ker, coe_coe] at hx ⊢
  have hsqrt : CFC.sqrt R x = 0 := by
    rw [← posSqrt_eq_sqrt hR]
    exact LinearMap.mem_ker.mp ((ker_posSqrt hR).symm ▸ LinearMap.mem_ker.mpr hx)
  rw [weightedResidual_def, comp_apply, comp_apply, hsqrt, map_zero, map_zero]

/-- When `W ≤ 1` and `0 ≤ R`, the kernels of `weightedResidualIter W R` grow at each step:
`ker R_n ≤ ker R_{n+1}`. -/
theorem ker_weightedResidualIter_le_succ {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    LinearMap.ker (weightedResidualIter W R n).toLinearMap ≤
      LinearMap.ker (weightedResidualIter W R (n + 1)).toLinearMap :=
  ker_weightedResidual_le W (weightedResidualIter_nonneg hW hR n)

/-- When `W ≤ 1` and `0 ≤ R`, the kernel sequence `n ↦ ker (weightedResidualIter W R n)` is
monotone increasing. -/
theorem ker_weightedResidualIter_mono {W R : H →L[ℂ] H} (hW : W ≤ 1) (hR : 0 ≤ R) :
    Monotone fun n ↦ LinearMap.ker (weightedResidualIter W R n).toLinearMap :=
  monotone_nat_of_le_succ (ker_weightedResidualIter_le_succ hW hR)

/-- For a unit vector `u` and nonnegative operator `R`, the kernels along the rank-one projection
iteration `weightedResidualIter (rankOne ℂ u u) R` satisfy `ker R_n ≤ ker R_{n+1}`. -/
theorem ker_weightedResidualIter_rankOne_le_succ {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (n : ℕ) :
    LinearMap.ker (weightedResidualIter (rankOne ℂ u u) R n).toLinearMap ≤
      LinearMap.ker (weightedResidualIter (rankOne ℂ u u) R (n + 1)).toLinearMap :=
  ker_weightedResidualIter_le_succ (rankOne_self_le_one hu.le) hR n

/-- For a unit vector `u` and nonnegative operator `R`, the kernel sequence along
`weightedResidualIter (rankOne ℂ u u) R` is monotone increasing. -/
theorem ker_weightedResidualIter_rankOne_mono {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    Monotone fun n ↦ LinearMap.ker (weightedResidualIter (rankOne ℂ u u) R n).toLinearMap :=
  ker_weightedResidualIter_mono (rankOne_self_le_one hu.le) hR

end KernelGrowth

section SupportShrinkage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- On a finite-dimensional complex Hilbert space, the range of any self-adjoint operator `A`
equals the orthogonal complement of its kernel. -/
theorem range_toLinearMap_eq_ker_orthogonal {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    LinearMap.range A.toLinearMap = (LinearMap.ker A.toLinearMap)ᗮ := by
  have horth : (LinearMap.range A.toLinearMap)ᗮ = LinearMap.ker A.toLinearMap := by
    ext y
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, coe_coe, LinearMap.mem_ker]
    refine ⟨fun hy ↦ ext_inner_left ℂ fun x ↦ ?_, fun hy x ↦ ?_⟩
    · rw [inner_zero_right, ← hA.adjoint_eq, adjoint_inner_right A x y, hy x]
    · rw [← adjoint_inner_right A x y, hA.adjoint_eq, hy, inner_zero_right]
  have : CompleteSpace ↥(LinearMap.range A.toLinearMap) :=
    (LinearMap.range A.toLinearMap).isClosed_of_finiteDimensional.completeSpace_coe
  rw [← horth, Submodule.orthogonal_orthogonal]

/-- On a finite-dimensional complex Hilbert space, the range of any nonnegative operator `A` equals
the orthogonal complement of its kernel. -/
theorem range_toLinearMap_eq_ker_orthogonal_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    LinearMap.range A.toLinearMap = (LinearMap.ker A.toLinearMap)ᗮ :=
  range_toLinearMap_eq_ker_orthogonal (nonneg_iff_isPositive.mp hA).isSelfAdjoint

/-- On a finite-dimensional complex Hilbert space, when `W ≤ 1` and `0 ≤ R`, the range of
`weightedResidual W R` is contained in the range of `R`. -/
theorem range_weightedResidual_le {W R : H →L[ℂ] H} (hW : W ≤ 1) (hR : 0 ≤ R) :
    LinearMap.range (weightedResidual W R).toLinearMap ≤ LinearMap.range R.toLinearMap := by
  rw [range_toLinearMap_eq_ker_orthogonal_of_nonneg (weightedResidual_nonneg hW),
    range_toLinearMap_eq_ker_orthogonal_of_nonneg hR]
  exact Submodule.orthogonal_le (ker_weightedResidual_le W hR)

/-- On a finite-dimensional complex Hilbert space, when `W ≤ 1` and `0 ≤ R`, the support subspaces
shrink at each step: `range R_{n+1} ≤ range R_n`. -/
theorem range_weightedResidualIter_succ_le {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    LinearMap.range (weightedResidualIter W R (n + 1)).toLinearMap ≤
      LinearMap.range (weightedResidualIter W R n).toLinearMap :=
  range_weightedResidual_le hW (weightedResidualIter_nonneg hW hR n)

/-- On a finite-dimensional complex Hilbert space, when `W ≤ 1` and `0 ≤ R`, the support sequence
`n ↦ range (weightedResidualIter W R n)` is antitone. -/
theorem range_weightedResidualIter_anti {W R : H →L[ℂ] H} (hW : W ≤ 1) (hR : 0 ≤ R) :
    Antitone fun n ↦ LinearMap.range (weightedResidualIter W R n).toLinearMap :=
  antitone_nat_of_succ_le (range_weightedResidualIter_succ_le hW hR)

/-- On a finite-dimensional complex Hilbert space, for `‖u‖ = 1` and `0 ≤ R`, the support subspaces
along `weightedResidualIter (rankOne ℂ u u) R` satisfy `range R_{n+1} ≤ range R_n`. -/
theorem range_weightedResidualIter_rankOne_succ_le {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (n : ℕ) :
    LinearMap.range (weightedResidualIter (rankOne ℂ u u) R (n + 1)).toLinearMap ≤
      LinearMap.range (weightedResidualIter (rankOne ℂ u u) R n).toLinearMap :=
  range_weightedResidualIter_succ_le (rankOne_self_le_one hu.le) hR n

/-- On a finite-dimensional complex Hilbert space, for `‖u‖ = 1` and `0 ≤ R`, the support sequence
along `weightedResidualIter (rankOne ℂ u u) R` is antitone. -/
theorem range_weightedResidualIter_rankOne_anti {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    Antitone fun n ↦ LinearMap.range (weightedResidualIter (rankOne ℂ u u) R n).toLinearMap :=
  range_weightedResidualIter_anti (rankOne_self_le_one hu.le) hR

end SupportShrinkage

/-! ### Section 2: Stabilized Support Subspace and Finite-Dimensional Stabilization Step -/

section StabilizedSupportComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **stabilized support** `E = ⨅ n, range (R_n)` of the weighted residual iteration
`weightedResidualIter W R`. In finite dimension, the antitone chain of iterate ranges stabilizes at
`stabilizedSupport W R` after finitely many steps. -/
noncomputable def stabilizedSupport (W R : H →L[ℂ] H) : Submodule ℂ H :=
  ⨅ n : ℕ, LinearMap.range (weightedResidualIter W R n).toLinearMap

/-- Unfolds `Papers.arxiv_2603_15291.stabilizedSupport`. -/
theorem stabilizedSupport_def (W R : H →L[ℂ] H) :
    stabilizedSupport W R =
      ⨅ n : ℕ, LinearMap.range (weightedResidualIter W R n).toLinearMap := rfl

/-- `stabilizedSupport W R` is contained in the range of every iterate
`weightedResidualIter W R n`. -/
theorem stabilizedSupport_le_range_weightedResidualIter (W R : H →L[ℂ] H) (n : ℕ) :
    stabilizedSupport W R ≤ LinearMap.range (weightedResidualIter W R n).toLinearMap :=
  iInf_le _ n

/-- The stabilized support of `0` under any weight `W` is the trivial submodule `⊥`. -/
@[simp, grind =]
theorem stabilizedSupport_zero_right (W : H →L[ℂ] H) :
    stabilizedSupport W 0 = ⊥ := by
  simp [stabilizedSupport_def]

/-- When `W = 0` and `0 ≤ R`, `stabilizedSupport 0 R` equals the initial range `range R`. -/
theorem stabilizedSupport_zero_left {R : H →L[ℂ] H} (hR : 0 ≤ R) :
    stabilizedSupport 0 R = LinearMap.range R.toLinearMap := by
  simp [stabilizedSupport_def, weightedResidualIter_zero_left hR]

/-- The **stabilization step** of `weightedResidualIter W R` on a complex Hilbert space, defined as
the least index `N` from which `range (weightedResidualIter W R n)` equals `stabilizedSupport W R`
for all `n ≥ N` (and `0` if no such threshold exists). -/
noncomputable def stabilizedSupportStep (W R : H →L[ℂ] H) : ℕ := by
  classical
  exact if h : ∃ N, ∀ n ≥ N,
      LinearMap.range (weightedResidualIter W R n).toLinearMap = stabilizedSupport W R
    then Nat.find h else 0

/-- Unfolds `Papers.arxiv_2603_15291.stabilizedSupportStep`. -/
theorem stabilizedSupportStep_def (W R : H →L[ℂ] H) :
    stabilizedSupportStep W R =
      @dite _ (∃ N, ∀ n ≥ N,
          LinearMap.range (weightedResidualIter W R n).toLinearMap = stabilizedSupport W R)
        (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h)
        (fun _ ↦ 0) := rfl

/-- Minimality of `stabilizedSupportStep W R`: if the iterate ranges equal `stabilizedSupport W R`
for all `n ≥ M`, then `stabilizedSupportStep W R ≤ M`. -/
theorem stabilizedSupportStep_le_of_forall_eq {W R : H →L[ℂ] H} {M : ℕ}
    (hM : ∀ n ≥ M,
      LinearMap.range (weightedResidualIter W R n).toLinearMap = stabilizedSupport W R) :
    stabilizedSupportStep W R ≤ M := by
  classical
  rw [stabilizedSupportStep_def]
  split_ifs with hex
  · exact Nat.find_min' hex hM
  · exact absurd ⟨M, hM⟩ hex

end StabilizedSupportComplete

section AntitoneSubmoduleHelper

private lemma exists_stabilized_of_antitone_submodule {H : Type*} [AddCommGroup H] [Module ℂ H]
    [FiniteDimensional ℂ H] {f : ℕ → Submodule ℂ H} (hf : Antitone f) :
    ∃ N : ℕ, ∀ n ≥ N, f n = ⨅ m : ℕ, f m := by
  let S : Set ℕ := Set.range fun n ↦ Module.finrank ℂ (f n)
  have hS : S.Nonempty := ⟨Module.finrank ℂ (f 0), 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.sInf_mem hS
  dsimp only at hN
  have hconst : ∀ n ≥ N, f n = f N := fun n hn ↦ by
    have hle : f n ≤ f N := hf hn
    have hdim_le : Module.finrank ℂ (f n) ≤ Module.finrank ℂ (f N) :=
      Submodule.finrank_mono hle
    have hdim_ge : Module.finrank ℂ (f N) ≤ Module.finrank ℂ (f n) := by
      rw [hN]; exact Nat.sInf_le ⟨n, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hdim_le hdim_ge)
  have hiInf : (⨅ m : ℕ, f m) = f N := by
    refine le_antisymm (iInf_le f N) (le_iInf fun m ↦ ?_)
    rcases le_or_gt m N with hm | hm
    · exact hf hm
    · exact (hconst m hm.le).symm.le
  exact ⟨N, fun n hn ↦ (hconst n hn).trans hiInf.symm⟩

end AntitoneSubmoduleHelper

section StabilizedSupportFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- On a finite-dimensional complex Hilbert space, for `W ≤ 1`, `0 ≤ R`, and every
`n ≥ stabilizedSupportStep W R`, the range of `weightedResidualIter W R n` equals
`stabilizedSupport W R`. -/
theorem range_weightedResidualIter_eq_stabilizedSupport {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    LinearMap.range (weightedResidualIter W R n).toLinearMap = stabilizedSupport W R := by
  classical
  have hex : ∃ N, ∀ m ≥ N,
      LinearMap.range (weightedResidualIter W R m).toLinearMap = stabilizedSupport W R := by
    rw [stabilizedSupport_def]
    exact exists_stabilized_of_antitone_submodule (range_weightedResidualIter_anti hW hR)
  rw [stabilizedSupportStep_def, dite_eq_left_of_eq_true (eq_true hex)] at hn
  exact @Nat.find_spec _ (Classical.decPred _) hex n hn

/-- On a finite-dimensional complex Hilbert space, for `W ≤ 1`, `0 ≤ R`, and every
`n ≥ stabilizedSupportStep W R`, the kernel of `weightedResidualIter W R n` equals
`(stabilizedSupport W R)ᗮ`. -/
theorem ker_weightedResidualIter_eq_stabilizedSupport_orthogonal {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    LinearMap.ker (weightedResidualIter W R n).toLinearMap = (stabilizedSupport W R)ᗮ := by
  have hran := range_weightedResidualIter_eq_stabilizedSupport hW hR hn
  rw [range_toLinearMap_eq_ker_orthogonal_of_nonneg (weightedResidualIter_nonneg hW hR n)] at hran
  have : CompleteSpace ↥(LinearMap.ker (weightedResidualIter W R n).toLinearMap) :=
    (LinearMap.ker (weightedResidualIter W R n).toLinearMap).isClosed_of_finiteDimensional
      |>.completeSpace_coe
  calc LinearMap.ker (weightedResidualIter W R n).toLinearMap
      = (LinearMap.ker (weightedResidualIter W R n).toLinearMap)ᗮᗮ :=
        (Submodule.orthogonal_orthogonal _).symm
    _ = (stabilizedSupport W R)ᗮ := congrArg Submodule.orthogonal hran

/-- Rank-one projection specialization: for `‖u‖ = 1`, `0 ≤ R`, and
`n ≥ stabilizedSupportStep (rankOne ℂ u u) R`, `range R_n = stabilizedSupport (rankOne ℂ u u) R`. -/
theorem range_weightedResidualIter_rankOne_eq_stabilizedSupport {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) {n : ℕ}
    (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    LinearMap.range (weightedResidualIter (rankOne ℂ u u) R n).toLinearMap =
      stabilizedSupport (rankOne ℂ u u) R :=
  range_weightedResidualIter_eq_stabilizedSupport (rankOne_self_le_one hu.le) hR hn

/-- Rank-one projection specialization: for `‖u‖ = 1`, `0 ≤ R`, and
`n ≥ stabilizedSupportStep (rankOne ℂ u u) R`,
`ker R_n = (stabilizedSupport (rankOne ℂ u u) R)ᗮ`. -/
theorem ker_weightedResidualIter_rankOne_eq_stabilizedSupport_orthogonal {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) {n : ℕ}
    (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    LinearMap.ker (weightedResidualIter (rankOne ℂ u u) R n).toLinearMap =
      (stabilizedSupport (rankOne ℂ u u) R)ᗮ :=
  ker_weightedResidualIter_eq_stabilizedSupport_orthogonal (rankOne_self_le_one hu.le) hR hn

/-- On a finite-dimensional complex Hilbert space, for any unit vector `u` and nonnegative operator
`R`, there exist a threshold `N : ℕ` and a subspace `E : Submodule ℂ H` such that
`range (weightedResidualIter (rankOne ℂ u u) R n) = E` for all `n ≥ N`. -/
theorem exists_stabilized_range_weightedResidualIter {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) :
    ∃ (N : ℕ) (E : Submodule ℂ H),
      ∀ n ≥ N, LinearMap.range (weightedResidualIter (rankOne ℂ u u) R n).toLinearMap = E :=
  ⟨stabilizedSupportStep (rankOne ℂ u u) R, stabilizedSupport (rankOne ℂ u u) R,
    fun _ hn ↦ range_weightedResidualIter_rankOne_eq_stabilizedSupport hu hR hn⟩

end StabilizedSupportFiniteDim

/-! ### Section 3: Reducing Decomposition and Strict Positivity on the Active Block -/

section ActiveBlock

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- On a finite-dimensional complex Hilbert space, `↥(stabilizedSupport W R)` is complete. -/
instance instCompleteSpaceStabilizedSupport (W R : H →L[ℂ] H) :
    CompleteSpace ↥(stabilizedSupport W R) :=
  (stabilizedSupport W R).isClosed_of_finiteDimensional.completeSpace_coe

/-- The **active-block iterate** `T_n` on `↥(stabilizedSupport W R)`, defined as the `(1, 1)`
subspace compression `(weightedResidualIter W R n).subspaceBlock11 (stabilizedSupport W R)`. Once
`n ≥ stabilizedSupportStep W R`, `stabilizedSupport W R` reduces `weightedResidualIter W R n` and
`activeBlockIter W R n` coincides with the restriction of `weightedResidualIter W R n` to
`stabilizedSupport W R`. -/
noncomputable def activeBlockIter (W R : H →L[ℂ] H) (n : ℕ) :
    ↥(stabilizedSupport W R) →L[ℂ] ↥(stabilizedSupport W R) :=
  (weightedResidualIter W R n).subspaceBlock11 (stabilizedSupport W R)

/-- Unfolds `Papers.arxiv_2603_15291.activeBlockIter`. -/
theorem activeBlockIter_def (W R : H →L[ℂ] H) (n : ℕ) :
    activeBlockIter W R n =
      (weightedResidualIter W R n).subspaceBlock11 (stabilizedSupport W R) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2603_15291.activeBlockIter`. -/
@[simp, grind =]
theorem activeBlockIter_apply (W R : H →L[ℂ] H) (n : ℕ) (x : ↥(stabilizedSupport W R)) :
    activeBlockIter W R n x =
      (stabilizedSupport W R).orthogonalProjectionOnto (weightedResidualIter W R n x) :=
  subspaceBlock11_apply (weightedResidualIter W R n) (stabilizedSupport W R) x

/-- When `W ≤ 1` and `0 ≤ R`, every `activeBlockIter W R n` is nonnegative in the Loewner order. -/
theorem activeBlockIter_nonneg {W R : H →L[ℂ] H} (hW : W ≤ 1) (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ activeBlockIter W R n := by
  rw [activeBlockIter_def, subspaceBlock11_def, nonneg_iff_isPositive]
  exact (nonneg_iff_isPositive.mp (weightedResidualIter_nonneg hW hR n)).adjoint_conj
    (stabilizedSupport W R).subtypeL

private lemma mapsTo_stabilizedSupport_weightedResidualIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    ∀ x ∈ stabilizedSupport W R, weightedResidualIter W R n x ∈ stabilizedSupport W R := by
  intro x _
  rw [← range_weightedResidualIter_eq_stabilizedSupport hW hR hn]
  exact ⟨x, rfl⟩

private lemma apply_eq_zero_of_mem_stabilizedSupport_orthogonal {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n)
    {x : H} (hx : x ∈ (stabilizedSupport W R)ᗮ) :
    weightedResidualIter W R n x = 0 := by
  rw [← ker_weightedResidualIter_eq_stabilizedSupport_orthogonal hW hR hn] at hx
  exact LinearMap.mem_ker.mp hx

/-- For `W ≤ 1`, `0 ≤ R`, and `n ≥ stabilizedSupportStep W R`, the stabilized support
`stabilizedSupport W R` reduces `weightedResidualIter W R n`. -/
theorem isReducing_stabilizedSupport_weightedResidualIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    (stabilizedSupport W R).IsReducing (weightedResidualIter W R n : Module.End ℂ H) := by
  rw [Submodule.isReducing_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨mapsTo_stabilizedSupport_weightedResidualIter hW hR hn, fun x hx ↦ ?_⟩
  change weightedResidualIter W R n x ∈ (stabilizedSupport W R)ᗮ
  rw [apply_eq_zero_of_mem_stabilizedSupport_orthogonal hW hR hn hx]
  exact (stabilizedSupport W R)ᗮ.zero_mem

/-- For `W ≤ 1`, `0 ≤ R`, and `n ≥ stabilizedSupportStep W R`, `activeBlockIter W R n` acts as the
direct restriction of `weightedResidualIter W R n` to `stabilizedSupport W R`. -/
theorem coe_activeBlockIter_apply {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n)
    (x : ↥(stabilizedSupport W R)) :
    (activeBlockIter W R n x : H) = weightedResidualIter W R n x := by
  rw [activeBlockIter_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_eq_self_iff]
  exact mapsTo_stabilizedSupport_weightedResidualIter hW hR hn x.1 x.2

/-- Relative to `H = E ⊕ Eᗮ` for `E = stabilizedSupport W R`, each stabilized iterate
`weightedResidualIter W R n` (`n ≥ stabilizedSupportStep W R`) conjugates to
`blockOp (activeBlockIter W R n) 0 0 0`. -/
theorem conj_stabilizedSupport_weightedResidualIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    ((stabilizedSupport W R).orthogonalDecomposition :
        H →L[ℂ] WithLp 2 (↥(stabilizedSupport W R) × ↥(stabilizedSupport W R)ᗮ)) ∘L
        weightedResidualIter W R n ∘L
        ((stabilizedSupport W R).orthogonalDecomposition.symm :
          WithLp 2 (↥(stabilizedSupport W R) × ↥(stabilizedSupport W R)ᗮ) →L[ℂ] H) =
      blockOp (activeBlockIter W R n) 0 0 0 := by
  have hred := isReducing_stabilizedSupport_weightedResidualIter hW hR hn
  have hzero := (isReducing_iff_subspaceBlock_eq_zero (weightedResidualIter W R n)
    (stabilizedSupport W R)).mp hred
  rw [conj_orthogonalDecomposition_eq_blockOp, ← activeBlockIter_def, hzero.1, hzero.2,
    blockOp_eq_iff]
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext v
  rw [subspaceBlock22_apply, zero_apply,
    apply_eq_zero_of_mem_stabilizedSupport_orthogonal hW hR hn v.2, map_zero]

/-- Relative to the orthogonal decomposition `H ≃ₗᵢ[ℂ] Eᗮ ⊕ E` for `E = stabilizedSupport W R`,
each stabilized iterate `weightedResidualIter W R n` (`n ≥ stabilizedSupportStep W R`) conjugates to
`0 ⊕ T_n = blockOp 0 0 0 (activeBlockIter W R n)`. -/
theorem conj_orthogonal_stabilizedSupport_weightedResidualIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    (((stabilizedSupport W R).orthogonalDecomposition.trans
        (LinearIsometryEquiv.withLpProdComm 2 ℂ
          ↥(stabilizedSupport W R) ↥(stabilizedSupport W R)ᗮ) :
          H ≃ₗᵢ[ℂ] WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R))) :
        H →L[ℂ] WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R))) ∘L
        weightedResidualIter W R n ∘L
        (((stabilizedSupport W R).orthogonalDecomposition.trans
          (LinearIsometryEquiv.withLpProdComm 2 ℂ
            ↥(stabilizedSupport W R) ↥(stabilizedSupport W R)ᗮ)).symm :
          WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R)) →L[ℂ] H) =
      blockOp 0 0 0 (activeBlockIter W R n) := by
  let S := LinearIsometryEquiv.withLpProdComm 2 ℂ
    ↥(stabilizedSupport W R) ↥(stabilizedSupport W R)ᗮ
  have htrans :
      (((stabilizedSupport W R).orthogonalDecomposition.trans S :
          H ≃ₗᵢ[ℂ] WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R))) :
          H →L[ℂ] WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R))) ∘L
        weightedResidualIter W R n ∘L
        (((stabilizedSupport W R).orthogonalDecomposition.trans S).symm :
          WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R)) →L[ℂ] H) =
      (S : WithLp 2 (↥(stabilizedSupport W R) × ↥(stabilizedSupport W R)ᗮ) →L[ℂ]
          WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R))) ∘L
        (((stabilizedSupport W R).orthogonalDecomposition : H →L[ℂ] _) ∘L
          weightedResidualIter W R n ∘L
          ((stabilizedSupport W R).orthogonalDecomposition.symm : _ →L[ℂ] H)) ∘L
        (S.symm : WithLp 2 (↥(stabilizedSupport W R)ᗮ × ↥(stabilizedSupport W R)) →L[ℂ]
          WithLp 2 (↥(stabilizedSupport W R) × ↥(stabilizedSupport W R)ᗮ)) := by
    ext p; simp
  rw [htrans, conj_stabilizedSupport_weightedResidualIter hW hR hn]
  ext p
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_ <;> simp [S]

/-- For `W ≤ 1`, `0 ≤ R`, and `n ≥ stabilizedSupportStep W R`, `activeBlockIter W R n` has trivial
kernel on `↥(stabilizedSupport W R)`. -/
theorem ker_activeBlockIter_eq_bot {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    LinearMap.ker (activeBlockIter W R n).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, coe_coe] at hx
  have hxH : weightedResidualIter W R n (x : H) = 0 := by
    rw [← coe_activeBlockIter_apply hW hR hn x, hx, Submodule.coe_zero]
  have hx_orth : (x : H) ∈ (stabilizedSupport W R)ᗮ := by
    rw [← ker_weightedResidualIter_eq_stabilizedSupport_orthogonal hW hR hn]
    exact LinearMap.mem_ker.mpr hxH
  have hx_zero : (x : H) = 0 := by
    have hmem : (x : H) ∈ stabilizedSupport W R ⊓ (stabilizedSupport W R)ᗮ := ⟨x.2, hx_orth⟩
    rwa [(stabilizedSupport W R).inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
  exact Subtype.ext hx_zero

/-- For `W ≤ 1`, `0 ≤ R`, and `n ≥ stabilizedSupportStep W R`, `activeBlockIter W R n` is an
invertible unit in `↥(stabilizedSupport W R) →L[ℂ] ↥(stabilizedSupport W R)`. -/
theorem isUnit_activeBlockIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    IsUnit (activeBlockIter W R n) := by
  have hinj : Function.Injective (activeBlockIter W R n).toLinearMap :=
    LinearMap.ker_eq_bot.mp (ker_activeBlockIter_eq_bot hW hR hn)
  have hbij : Function.Bijective (activeBlockIter W R n).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : ↥(stabilizedSupport W R) ≃L[ℂ] ↥(stabilizedSupport W R) :=
    (LinearEquiv.ofBijective (activeBlockIter W R n).toLinearMap hbij).toContinuousLinearEquiv
  refine ⟨⟨(e : _ →L[ℂ] _), (e.symm : _ →L[ℂ] _), ?_, ?_⟩, ?_⟩
  · exact ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
  · exact ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x
  · exact ContinuousLinearMap.ext fun _ ↦ rfl

/-- For `W ≤ 1`, `0 ≤ R`, and `n ≥ stabilizedSupportStep W R`, `activeBlockIter W R n` is strictly
positive on `↥(stabilizedSupport W R)`. -/
theorem isStrictlyPositive_activeBlockIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    IsStrictlyPositive (activeBlockIter W R n) :=
  IsStrictlyPositive.iff_of_unital.mpr
    ⟨activeBlockIter_nonneg hW hR n, isUnit_activeBlockIter hW hR hn⟩

/-- Rank-one projection specialization: for `‖u‖ = 1`, `0 ≤ R`, and
`n ≥ stabilizedSupportStep (rankOne ℂ u u) R`, `stabilizedSupport (rankOne ℂ u u) R` reduces
`weightedResidualIter (rankOne ℂ u u) R n`. -/
theorem isReducing_stabilizedSupport_weightedResidualIter_rankOne {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) {n : ℕ}
    (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    (stabilizedSupport (rankOne ℂ u u) R).IsReducing
      (weightedResidualIter (rankOne ℂ u u) R n : Module.End ℂ H) :=
  isReducing_stabilizedSupport_weightedResidualIter (rankOne_self_le_one hu.le) hR hn

/-- Rank-one projection specialization: relative to `H ≃ₗᵢ[ℂ] Eᗮ ⊕ E` for
`E = stabilizedSupport (rankOne ℂ u u) R`, each stabilized iterate
`weightedResidualIter (rankOne ℂ u u) R n` conjugates to
`blockOp 0 0 0 (activeBlockIter (rankOne ℂ u u) R n)`. -/
theorem conj_orthogonal_stabilizedSupport_weightedResidualIter_rankOne {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) {n : ℕ}
    (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    (((stabilizedSupport (rankOne ℂ u u) R).orthogonalDecomposition.trans
        (LinearIsometryEquiv.withLpProdComm 2 ℂ
          ↥(stabilizedSupport (rankOne ℂ u u) R) ↥(stabilizedSupport (rankOne ℂ u u) R)ᗮ) :
          H ≃ₗᵢ[ℂ] WithLp 2
            (↥(stabilizedSupport (rankOne ℂ u u) R)ᗮ ×
              ↥(stabilizedSupport (rankOne ℂ u u) R))) :
        H →L[ℂ] WithLp 2
          (↥(stabilizedSupport (rankOne ℂ u u) R)ᗮ ×
            ↥(stabilizedSupport (rankOne ℂ u u) R))) ∘L
        weightedResidualIter (rankOne ℂ u u) R n ∘L
        (((stabilizedSupport (rankOne ℂ u u) R).orthogonalDecomposition.trans
          (LinearIsometryEquiv.withLpProdComm 2 ℂ
            ↥(stabilizedSupport (rankOne ℂ u u) R) ↥(stabilizedSupport (rankOne ℂ u u) R)ᗮ)).symm :
          WithLp 2
            (↥(stabilizedSupport (rankOne ℂ u u) R)ᗮ ×
              ↥(stabilizedSupport (rankOne ℂ u u) R)) →L[ℂ] H) =
      blockOp 0 0 0 (activeBlockIter (rankOne ℂ u u) R n) :=
  conj_orthogonal_stabilizedSupport_weightedResidualIter (rankOne_self_le_one hu.le) hR hn

/-- Rank-one projection specialization: for `‖u‖ = 1`, `0 ≤ R`, and
`n ≥ stabilizedSupportStep (rankOne ℂ u u) R`, `activeBlockIter (rankOne ℂ u u) R n` is strictly
positive on `↥(stabilizedSupport (rankOne ℂ u u) R)`. -/
theorem isStrictlyPositive_activeBlockIter_rankOne {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) {n : ℕ}
    (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    IsStrictlyPositive (activeBlockIter (rankOne ℂ u u) R n) :=
  isStrictlyPositive_activeBlockIter (rankOne_self_le_one hu.le) hR hn

end ActiveBlock

/-! ### Section 4: Induced Weighted Recursion on the Stabilized Active Block -/

section InducedRecursion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- The **active defect vector** `u_E = P_E u`, defined as the orthogonal projection of `u` onto
the stabilized support `stabilizedSupport (rankOne ℂ u u) R`. -/
noncomputable def activeDefectVec (u : H) (R : H →L[ℂ] H) :
    ↥(stabilizedSupport (rankOne ℂ u u) R) :=
  (stabilizedSupport (rankOne ℂ u u) R).orthogonalProjectionOnto u

/-- Unfolds `Papers.arxiv_2603_15291.activeDefectVec`. -/
theorem activeDefectVec_def (u : H) (R : H →L[ℂ] H) :
    activeDefectVec u R =
      (stabilizedSupport (rankOne ℂ u u) R).orthogonalProjectionOnto u := rfl

/-- Coercion of `activeDefectVec u R` to `H` equals
`(stabilizedSupport (rankOne ℂ u u) R).starProjection u`. -/
@[simp, grind =]
theorem coe_activeDefectVec (u : H) (R : H →L[ℂ] H) :
    (activeDefectVec u R : H) = (stabilizedSupport (rankOne ℂ u u) R).starProjection u := rfl

/-- Orthogonal projection onto the stabilized support does not increase the norm:
`‖activeDefectVec u R‖ ≤ ‖u‖`. -/
theorem norm_activeDefectVec_le (u : H) (R : H →L[ℂ] H) :
    ‖activeDefectVec u R‖ ≤ ‖u‖ := by
  rw [← Submodule.norm_coe, coe_activeDefectVec]
  exact Submodule.norm_starProjection_apply_le _ u

private lemma subtypeL_comp_activeBlockIter_comp_adjoint {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    (stabilizedSupport W R).subtypeL ∘L activeBlockIter W R n ∘L
        (stabilizedSupport W R).subtypeL.adjoint =
      weightedResidualIter W R n := by
  set E : Submodule ℂ H := stabilizedSupport W R
  have : CompleteSpace ↥E := E.isClosed_of_finiteDimensional.completeSpace_coe
  ext z
  rw [← E.starProjection_add_starProjection_orthogonal z, map_add, map_add]
  have hz_orth : Eᗮ.starProjection z ∈ Eᗮ := Eᗮ.starProjection_apply_mem z
  have h1 : (E.subtypeL ∘L activeBlockIter W R n ∘L E.subtypeL.adjoint) (Eᗮ.starProjection z) =
      0 := by
    simp only [comp_apply, Submodule.adjoint_subtypeL]
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hz_orth, map_zero, map_zero]
  have h2 : weightedResidualIter W R n (Eᗮ.starProjection z) = 0 :=
    apply_eq_zero_of_mem_stabilizedSupport_orthogonal hW hR hn hz_orth
  rw [h1, h2, add_zero, add_zero]
  let x : ↥E := E.orthogonalProjectionOnto z
  have hx : (x : H) = E.starProjection z := rfl
  rw [← hx]
  simp only [comp_apply, Submodule.adjoint_subtypeL, Submodule.subtypeL_apply]
  have hproj : E.orthogonalProjectionOnto (x : H) = x := by ext; simp
  rw [hproj, coe_activeBlockIter_apply hW hR hn x]

private lemma cfcSqrt_weightedResidualIter_eq_lift_activeBlockIter {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    CFC.sqrt (weightedResidualIter W R n) =
      (stabilizedSupport W R).subtypeL ∘L CFC.sqrt (activeBlockIter W R n) ∘L
        (stabilizedSupport W R).subtypeL.adjoint := by
  set E : Submodule ℂ H := stabilizedSupport W R
  have : CompleteSpace ↥E := E.isClosed_of_finiteDimensional.completeSpace_coe
  set T := activeBlockIter W R n
  set S : H →L[ℂ] H := E.subtypeL ∘L CFC.sqrt T ∘L E.subtypeL.adjoint
  have hS_nonneg : 0 ≤ S := by
    rw [nonneg_iff_isPositive]
    exact (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg T)).conj_adjoint E.subtypeL
  have hid : E.subtypeL.adjoint ∘L E.subtypeL = 1 := by
    ext x; simp [Submodule.adjoint_subtypeL]
  have hsq : CFC.sqrt T ∘L CFC.sqrt T = T :=
    CFC.sqrt_mul_sqrt_self T (activeBlockIter_nonneg hW hR n)
  have hS_sq : S * S = weightedResidualIter W R n := by
    change S ∘L S = weightedResidualIter W R n
    calc (E.subtypeL ∘L CFC.sqrt T ∘L E.subtypeL.adjoint) ∘L
          (E.subtypeL ∘L CFC.sqrt T ∘L E.subtypeL.adjoint)
        = E.subtypeL ∘L CFC.sqrt T ∘L (E.subtypeL.adjoint ∘L E.subtypeL) ∘L
            CFC.sqrt T ∘L E.subtypeL.adjoint := by simp only [comp_assoc]
      _ = E.subtypeL ∘L (CFC.sqrt T ∘L CFC.sqrt T) ∘L E.subtypeL.adjoint := by
          rw [hid, one_def, id_comp]; simp only [comp_assoc]
      _ = E.subtypeL ∘L T ∘L E.subtypeL.adjoint := by rw [hsq]
      _ = weightedResidualIter W R n := subtypeL_comp_activeBlockIter_comp_adjoint hW hR hn
  exact CFC.sqrt_unique hS_sq hS_nonneg

/-- For `W ≤ 1`, `0 ≤ R`, and `n ≥ stabilizedSupportStep W R`, the active-block iterates satisfy the
compressed weighted residual recursion driven by `W.subspaceBlock11 (stabilizedSupport W R)`. -/
theorem activeBlockIter_succ {W R : H →L[ℂ] H}
    (hW : W ≤ 1) (hR : 0 ≤ R) {n : ℕ} (hn : stabilizedSupportStep W R ≤ n) :
    activeBlockIter W R (n + 1) =
      weightedResidual (W.subspaceBlock11 (stabilizedSupport W R)) (activeBlockIter W R n) := by
  set E : Submodule ℂ H := stabilizedSupport W R
  have : CompleteSpace ↥E := E.isClosed_of_finiteDimensional.completeSpace_coe
  set T := activeBlockIter W R n
  have hid : E.subtypeL.adjoint ∘L E.subtypeL = 1 := by
    ext x; simp [Submodule.adjoint_subtypeL]
  have hsub : E.subtypeL.adjoint ∘L (1 - W) ∘L E.subtypeL = 1 - W.subspaceBlock11 E := by
    rw [sub_comp, comp_sub, one_def, id_comp, hid, subspaceBlock11_def]
  rw [activeBlockIter_def, subspaceBlock11_def, weightedResidualIter_succ, weightedResidual_def,
    cfcSqrt_weightedResidualIter_eq_lift_activeBlockIter hW hR hn, weightedResidual_def]
  calc E.subtypeL.adjoint ∘L
        ((E.subtypeL ∘L CFC.sqrt T ∘L E.subtypeL.adjoint) ∘L (1 - W) ∘L
          (E.subtypeL ∘L CFC.sqrt T ∘L E.subtypeL.adjoint)) ∘L E.subtypeL
      = (E.subtypeL.adjoint ∘L E.subtypeL) ∘L CFC.sqrt T ∘L
          (E.subtypeL.adjoint ∘L (1 - W) ∘L E.subtypeL) ∘L
          CFC.sqrt T ∘L (E.subtypeL.adjoint ∘L E.subtypeL) := by simp only [comp_assoc]
    _ = CFC.sqrt T ∘L (1 - W.subspaceBlock11 E) ∘L CFC.sqrt T := by
        rw [hid, hsub, one_def, id_comp, comp_id]

/-- **Induced weighted residual recursion on the stabilized active block.** For `‖u‖ = 1`, `0 ≤ R`,
and `n ≥ stabilizedSupportStep (rankOne ℂ u u) R`, the active-block iterates `T_n` satisfy
`T_{n+1} = weightedResidual (rankOne ℂ u_E u_E) T_n`, where `u_E = activeDefectVec u R`. -/
theorem activeBlockIter_rankOne_succ {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) {n : ℕ}
    (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    activeBlockIter (rankOne ℂ u u) R (n + 1) =
      weightedResidual (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R))
        (activeBlockIter (rankOne ℂ u u) R n) := by
  have hcomp :
      (rankOne ℂ u u).subspaceBlock11 (stabilizedSupport (rankOne ℂ u u) R) =
        rankOne ℂ (activeDefectVec u R) (activeDefectVec u R) :=
    subtypeL_adjoint_comp_rankOne_comp_subtypeL (stabilizedSupport (rankOne ℂ u u) R) u
  exact (activeBlockIter_succ (rankOne_self_le_one hu.le) hR hn).trans
    (congrArg (weightedResidual · (activeBlockIter (rankOne ℂ u u) R n)) hcomp)

/-- For `‖u‖ = 1`, `0 ≤ R`, and `n ≥ N := stabilizedSupportStep (rankOne ℂ u u) R`,
`activeBlockIter (rankOne ℂ u u) R n` equals the `(n - N)`-th iterate of the induced weighted
recursion starting from `T_N = activeBlockIter (rankOne ℂ u u) R N`. -/
theorem activeBlockIter_rankOne_eq_weightedResidualIter {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) {n : ℕ}
    (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    activeBlockIter (rankOne ℂ u u) R n =
      weightedResidualIter (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R))
        (activeBlockIter (rankOne ℂ u u) R (stabilizedSupportStep (rankOne ℂ u u) R))
        (n - stabilizedSupportStep (rankOne ℂ u u) R) := by
  have key : ∀ k : ℕ,
      activeBlockIter (rankOne ℂ u u) R
          (stabilizedSupportStep (rankOne ℂ u u) R + k) =
        weightedResidualIter (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R))
          (activeBlockIter (rankOne ℂ u u) R
            (stabilizedSupportStep (rankOne ℂ u u) R)) k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (activeBlockIter_rankOne_succ hu hR (Nat.le_add_right _ k)).trans
        (congrArg
          (weightedResidual (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R))) ih)
  have hk : stabilizedSupportStep (rankOne ℂ u u) R +
      (n - stabilizedSupportStep (rankOne ℂ u u) R) = n := Nat.add_sub_of_le hn
  exact (congrArg (activeBlockIter (rankOne ℂ u u) R) hk.symm).trans
    (key (n - stabilizedSupportStep (rankOne ℂ u u) R))

end InducedRecursion

/-! ### Section 5: Determinant Multiplicativity, Stationarity, and Geometric Determinant Decay -/

section DetStrictlyPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Every strictly positive operator on a complex inner product space has nonzero determinant. -/
theorem det_ne_zero_of_isStrictlyPositive {T : E →L[ℂ] E} (hT : IsStrictlyPositive T) :
    LinearMap.det T.toLinearMap ≠ 0 := by
  obtain ⟨u, hu⟩ := (IsStrictlyPositive.iff_of_unital.mp hT).2
  have hmul : T.toLinearMap ∘ₗ (↑u⁻¹ : E →L[ℂ] E).toLinearMap = LinearMap.id := by
    have h1 : T ∘L (↑u⁻¹ : E →L[ℂ] E) = 1 := by rw [← hu]; exact u.mul_inv
    exact congrArg ContinuousLinearMap.toLinearMap h1
  have hdet : LinearMap.det T.toLinearMap * LinearMap.det (↑u⁻¹ : E →L[ℂ] E).toLinearMap = 1 := by
    rw [← LinearMap.det_comp, hmul, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hdet

end DetStrictlyPositive

section DeterminantHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- On a finite-dimensional complex Hilbert space `E`, for any vector `w : E`, the determinant of
`1 - rankOne ℂ w w` equals `1 - ‖w‖ ^ 2`. -/
theorem det_one_sub_rankOne (w : E) :
    LinearMap.det (1 - rankOne ℂ w w).toLinearMap = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have h0 : rankOne ℂ (0 : E) (0 : E) = 0 := rankOne_eq_zero.mpr (Or.inl rfl)
    rw [h0, sub_zero, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Complex.ofReal_one]
    exact LinearMap.det_id
  · set M : Submodule ℂ E := ℂ ∙ w
    have : CompleteSpace ↥M := M.isClosed_of_finiteDimensional.completeSpace_coe
    let e : (↥M × ↥Mᗮ) ≃ₗ[ℂ] E := M.prodEquivOfIsCompl Mᗮ M.isCompl_orthogonal
    let D : (↥M × ↥Mᗮ) →ₗ[ℂ] (↥M × ↥Mᗮ) :=
      LinearMap.prodMap (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) • (LinearMap.id : ↥M →ₗ[ℂ] ↥M))
        (LinearMap.id : ↥Mᗮ →ₗ[ℂ] ↥Mᗮ)
    have hconj :
        (1 - rankOne ℂ w w).toLinearMap =
          (e : (↥M × ↥Mᗮ) →ₗ[ℂ] E) ∘ₗ D ∘ₗ (e.symm : E →ₗ[ℂ] (↥M × ↥Mᗮ)) := by
      refine LinearMap.ext fun z ↦ ?_
      set p : ↥M × ↥Mᗮ := e.symm z
      have hz : z = (p.1 : E) + (p.2 : E) := by
        simpa [e, p] using (e.apply_symm_apply z).symm
      have hp1 : (1 - rankOne ℂ w w) (p.1 : E) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) • (p.1 : E) := by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp p.1.2
        rw [← hc, sub_apply, one_apply_eq_self, rankOne_apply, inner_smul_right,
          inner_self_eq_norm_sq_to_K, smul_smul, ← sub_smul]
        refine congrArg (· • w) ?_
        simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow]
        ring
      have hp2 : (1 - rankOne ℂ w w) (p.2 : E) = (p.2 : E) := by
        have horth : ⟪w, (p.2 : E)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal M p.2.1).mp p.2.2 w (Submodule.mem_span_singleton_self w)
        rw [sub_apply, one_apply_eq_self, rankOne_apply, horth, zero_smul, sub_zero]
      have hrhs :
          ((e : (↥M × ↥Mᗮ) →ₗ[ℂ] E) ∘ₗ D ∘ₗ (e.symm : E →ₗ[ℂ] (↥M × ↥Mᗮ))) z =
            ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) • (p.1 : E) + (p.2 : E) := by
        change e (D p) = _
        simp [e, D]
      rw [hrhs]
      conv_lhs => rw [hz]
      change (1 - rankOne ℂ w w) ((p.1 : E) + (p.2 : E)) = _
      rw [map_add, hp1, hp2]
    have hdim : Module.finrank ℂ ↥M = 1 := finrank_span_singleton hw
    rw [hconj, LinearMap.det_conj D e, LinearMap.det_prodMap, LinearMap.det_smul,
      LinearMap.det_id, LinearMap.det_id, hdim, pow_one, mul_one, mul_one]

/-- On a finite-dimensional complex Hilbert space `E`, for any nonnegative operator `T` and vector
`w : E`, `det (weightedResidual (rankOne ℂ w w) T) = (1 - ‖w‖ ^ 2) * det T`. -/
theorem det_weightedResidual_rankOne {T : E →L[ℂ] E} (hT : 0 ≤ T) (w : E) :
    LinearMap.det (weightedResidual (rankOne ℂ w w) T).toLinearMap =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * LinearMap.det T.toLinearMap := by
  have hcomp :
      (weightedResidual (rankOne ℂ w w) T).toLinearMap =
        (CFC.sqrt T).toLinearMap ∘ₗ (1 - rankOne ℂ w w).toLinearMap ∘ₗ (CFC.sqrt T).toLinearMap :=
    rfl
  have hsq : (CFC.sqrt T).toLinearMap ∘ₗ (CFC.sqrt T).toLinearMap = T.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (CFC.sqrt_mul_sqrt_self T hT)
  rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, det_one_sub_rankOne]
  calc LinearMap.det (CFC.sqrt T).toLinearMap *
        (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * LinearMap.det (CFC.sqrt T).toLinearMap)
      = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) *
          (LinearMap.det (CFC.sqrt T).toLinearMap * LinearMap.det (CFC.sqrt T).toLinearMap) := by
        ring
    _ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * LinearMap.det T.toLinearMap := by
        rw [← LinearMap.det_comp, hsq]

end DeterminantHelpers

section DichotomyAndDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- If `activeDefectVec u R = 0`, then for `‖u‖ = 1`, `0 ≤ R`, and every
`n ≥ stabilizedSupportStep (rankOne ℂ u u) R`, `T_{n+1} = T_n`. -/
theorem activeBlockIter_succ_of_activeDefectVec_eq_zero {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (huE : activeDefectVec u R = 0)
    {n : ℕ} (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    activeBlockIter (rankOne ℂ u u) R (n + 1) = activeBlockIter (rankOne ℂ u u) R n := by
  have h0 : rankOne ℂ (activeDefectVec u R) (activeDefectVec u R) = 0 :=
    rankOne_eq_zero.mpr (Or.inl huE)
  rw [activeBlockIter_rankOne_succ hu hR hn, h0,
    weightedResidual_zero_left (activeBlockIter_nonneg (rankOne_self_le_one hu.le) hR n)]

/-- If `activeDefectVec u R = 0`, then for `‖u‖ = 1` and `0 ≤ R`, the active-block sequence is
stationary from `N = stabilizedSupportStep (rankOne ℂ u u) R` onward: `T_n = T_N` for all
`n ≥ N`. -/
theorem activeBlockIter_eq_of_activeDefectVec_eq_zero {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (huE : activeDefectVec u R = 0)
    {n : ℕ} (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    activeBlockIter (rankOne ℂ u u) R n =
      activeBlockIter (rankOne ℂ u u) R (stabilizedSupportStep (rankOne ℂ u u) R) := by
  set N := stabilizedSupportStep (rankOne ℂ u u) R
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => rw [Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, activeBlockIter_succ_of_activeDefectVec_eq_zero hu hR huE
      (Nat.le_add_right N k), ih]

/-- One-step determinant identity on the stabilized active block: for `‖u‖ = 1`, `0 ≤ R`, and
`n ≥ stabilizedSupportStep (rankOne ℂ u u) R`,
`det T_{n+1} = (1 - ‖activeDefectVec u R‖ ^ 2) * det T_n`. -/
theorem det_activeBlockIter_succ {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    {n : ℕ} (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    LinearMap.det (activeBlockIter (rankOne ℂ u u) R (n + 1)).toLinearMap =
      ((1 - ‖activeDefectVec u R‖ ^ 2 : ℝ) : ℂ) *
        LinearMap.det (activeBlockIter (rankOne ℂ u u) R n).toLinearMap := by
  rw [activeBlockIter_rankOne_succ hu hR hn,
    det_weightedResidual_rankOne (activeBlockIter_nonneg (rankOne_self_le_one hu.le) hR n)]

/-- If `‖u‖ = 1`, `0 ≤ R`, and `activeDefectVec u R ≠ 0`, then `0 < ‖activeDefectVec u R‖ < 1`. -/
theorem norm_activeDefectVec_mem_Ioo {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (huE : activeDefectVec u R ≠ 0) :
    0 < ‖activeDefectVec u R‖ ∧ ‖activeDefectVec u R‖ < 1 := by
  refine ⟨norm_pos_iff.mpr huE, ?_⟩
  have hle : ‖activeDefectVec u R‖ ≤ 1 := (norm_activeDefectVec_le u R).trans_eq hu
  refine lt_of_le_of_ne hle fun hnorm1 ↦ ?_
  let N := stabilizedSupportStep (rankOne ℂ u u) R
  have hdet_succ := det_activeBlockIter_succ hu hR (le_refl N)
  rw [hnorm1, one_pow, sub_self, Complex.ofReal_zero, zero_mul] at hdet_succ
  exact det_ne_zero_of_isStrictlyPositive
    (isStrictlyPositive_activeBlockIter_rankOne hu hR (Nat.le_succ N)) hdet_succ

/-- When `‖u‖ = 1`, `0 ≤ R`, and `activeDefectVec u R ≠ 0`, the compressed rank-one operator
`rankOne ℂ (activeDefectVec u R) (activeDefectVec u R)` is not a star projection on the stabilized
support. -/
theorem not_isStarProjection_rankOne_activeDefectVec {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (huE : activeDefectVec u R ≠ 0) :
    ¬ IsStarProjection (rankOne ℂ (activeDefectVec u R) (activeDefectVec u R)) := by
  intro hproj
  let w := activeDefectVec u R
  obtain ⟨hw_pos, hw_lt⟩ := norm_activeDefectVec_mem_Ioo hu hR huE
  change 0 < ‖w‖ at hw_pos
  change ‖w‖ < 1 at hw_lt
  have hidem : rankOne ℂ w w (rankOne ℂ w w w) = rankOne ℂ w w w :=
    congr($(hproj.isIdempotentElem.eq) w)
  simp only [rankOne_apply, inner_self_eq_norm_sq_to_K, inner_smul_right,
    RCLike.ofReal_eq_complex_ofReal] at hidem
  have hscalar : ((‖w‖ : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 - (‖w‖ : ℂ) ^ 2) • w = 0 := by
    rw [sub_smul, hidem, sub_self]
  rcases smul_eq_zero.mp hscalar with hcoef | hw0
  · have hre : ‖w‖ ^ 2 * ‖w‖ ^ 2 - ‖w‖ ^ 2 = 0 := by
      have hcast : (((‖w‖ ^ 2 * ‖w‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) = 0 := by
        simpa [← Complex.ofReal_pow] using hcoef
      exact Complex.ofReal_eq_zero.mp hcast
    have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
    have hw2_lt : ‖w‖ ^ 2 < 1 := by nlinarith
    nlinarith [mul_pos hw2_pos (sub_pos.mpr hw2_lt)]
  · exact huE hw0

/-- Geometric determinant formula on the stabilized active block: for `‖u‖ = 1`, `0 ≤ R`, and
`n ≥ N := stabilizedSupportStep (rankOne ℂ u u) R`,
`det T_n = (1 - ‖activeDefectVec u R‖ ^ 2) ^ (n - N) * det T_N`. -/
theorem det_activeBlockIter_eq_pow_mul {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    {n : ℕ} (hn : stabilizedSupportStep (rankOne ℂ u u) R ≤ n) :
    LinearMap.det (activeBlockIter (rankOne ℂ u u) R n).toLinearMap =
      (((1 - ‖activeDefectVec u R‖ ^ 2) ^
          (n - stabilizedSupportStep (rankOne ℂ u u) R) : ℝ) : ℂ) *
        LinearMap.det
          (activeBlockIter (rankOne ℂ u u) R
            (stabilizedSupportStep (rankOne ℂ u u) R)).toLinearMap := by
  let N := stabilizedSupportStep (rankOne ℂ u u) R
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  clear hn
  induction k with
  | zero => rw [Nat.add_zero, pow_zero, Complex.ofReal_one, one_mul]
  | succ k ih =>
    rw [Nat.add_succ, det_activeBlockIter_succ hu hR (Nat.le_add_right N k), ih, pow_succ']
    push_cast
    ring

/-- When `‖u‖ = 1`, `0 ≤ R`, and `activeDefectVec u R ≠ 0`, the determinants of the active-block
iterates converge to `0` as `n → ∞`. -/
theorem tendsto_det_activeBlockIter_zero {u : H} {R : H →L[ℂ] H}
    (hu : ‖u‖ = 1) (hR : 0 ≤ R) (huE : activeDefectVec u R ≠ 0) :
    Tendsto (fun n ↦ LinearMap.det (activeBlockIter (rankOne ℂ u u) R n).toLinearMap)
      atTop (𝓝 0) := by
  let N := stabilizedSupportStep (rankOne ℂ u u) R
  obtain ⟨hw_pos, hw_lt⟩ := norm_activeDefectVec_mem_Ioo hu hR huE
  have hq0 : 0 ≤ 1 - ‖activeDefectVec u R‖ ^ 2 := by nlinarith
  have hq1 : 1 - ‖activeDefectVec u R‖ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hw_pos]
  let q : ℝ := 1 - ‖activeDefectVec u R‖ ^ 2
  rw [← Filter.tendsto_add_atTop_iff_nat N]
  have heq : (fun k ↦ LinearMap.det (activeBlockIter (rankOne ℂ u u) R (k + N)).toLinearMap) =
      fun k ↦ ((q ^ k : ℝ) : ℂ) *
        LinearMap.det (activeBlockIter (rankOne ℂ u u) R N).toLinearMap := by
    ext k
    rw [Nat.add_comm k N, det_activeBlockIter_eq_pow_mul hu hR (Nat.le_add_right N k),
      Nat.add_sub_cancel_left]
  rw [heq]
  have hpow_real : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hpow_complex : Tendsto (fun k : ℕ ↦ ((q ^ k : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hpow_real
  simpa only [zero_mul] using
    hpow_complex.mul_const (LinearMap.det (activeBlockIter (rankOne ℂ u u) R N).toLinearMap)

end DichotomyAndDecay

/-! ### Section 6: Concrete Non-Vacuity Witnesses on `EuclideanSpace ℂ (Fin 3)` and `Fin 2` -/

section NonVacuityWitnesses

private lemma selfAdjoint_comp_rankOne_comp_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (y : H) :
    S ∘L rankOne ℂ y y ∘L S = rankOne ℂ (S y) (S y) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [comp_apply, rankOne_apply, map_smul]
  have hsym : ⟪y, S x⟫_ℂ = ⟪S y, x⟫_ℂ := by
    conv_lhs => rw [← hS.adjoint_eq]
    exact adjoint_inner_right S y x
  rw [hsym]

/-- Concrete witness on `EuclideanSpace ℂ (Fin 3)` exhibiting strict initial support drop from
dimension `3` (`range R = ⊤`) to a nontrivial proper stabilized support (`E ≠ ⊤` and `E ≠ ⊥`,
of dimension `2`), nonzero active defect vector `u_E` with `0 < ‖u_E‖ < 1`, and geometric
determinant decay `det T_n → 0`. -/
theorem exists_support_drop_and_det_decay_finThree :
    ∃ (u : EuclideanSpace ℂ (Fin 3))
      (R : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      ‖u‖ = 1 ∧ 0 ≤ R ∧ LinearMap.range R.toLinearMap = ⊤ ∧
        stabilizedSupport (rankOne ℂ u u) R ≠ ⊤ ∧
        stabilizedSupport (rankOne ℂ u u) R ≠ ⊥ ∧
        activeDefectVec u R ≠ 0 ∧
        (0 < ‖activeDefectVec u R‖ ∧ ‖activeDefectVec u R‖ < 1) ∧
        Tendsto (fun n ↦ LinearMap.det (activeBlockIter (rankOne ℂ u u) R n).toLinearMap)
          atTop (𝓝 0) := by
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he2_norm : ‖e2‖ = 1 := by simp [e2]
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫_ℂ = 1 := by simp [e1]
  have he22 : ⟪e2, e2⟫_ℂ = 1 := by simp [e2]
  have he01 : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he02 : ⟪e0, e2⟫_ℂ = 0 := by simp [e0, e2, EuclideanSpace.inner_single_left]
  have he20 : ⟪e2, e0⟫_ℂ = 0 := by simp [e0, e2, EuclideanSpace.inner_single_left]
  have he12 : ⟪e1, e2⟫_ℂ = 0 := by simp [e1, e2, EuclideanSpace.inner_single_left]
  have he21 : ⟪e2, e1⟫_ℂ = 0 := by simp [e1, e2, EuclideanSpace.inner_single_left]
  have hdecomp : ∀ x : EuclideanSpace ℂ (Fin 3),
      x = x.ofLp 0 • e0 + x.ofLp 1 • e1 + x.ofLp 2 • e2 := fun x ↦ by
    ext i
    fin_cases i <;> simp [e0, e1, e2]
  have ext_finThree : ∀ {A B : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)},
      A e0 = B e0 → A e1 = B e1 → A e2 = B e2 → A = B := fun {A B} h0 h1 h2 ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [hdecomp x]
    simp only [map_add, map_smul, h0, h1, h2]
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2_sq : s2 * s2 = 1 / 2 := by
    dsimp [s2]
    rw [← mul_inv, ← Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by norm_num)]
    ring
  have hs2_sq_C : (s2 : ℂ) * (s2 : ℂ) = 1 / 2 := by
    calc (s2 : ℂ) * (s2 : ℂ) = ((s2 * s2 : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 / 2 := by rw [hs2_sq]; push_cast; rfl
  let u : EuclideanSpace ℂ (Fin 3) := s2 • e0 + s2 • e1
  have huu : ⟪u, u⟫_ℂ = 1 := by
    simp only [u, ← Complex.coe_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, he00, he11, he01, he10]
    linear_combination 2 * hs2_sq_C
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, huu, RCLike.one_re]
    nlinarith [norm_nonneg u]
  let P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := rankOne ℂ u u
  let R : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    rankOne ℂ e0 e0 + (4 : ℝ) • rankOne ℂ e1 e1 + rankOne ℂ e2 e2
  have hR_nonneg : 0 ≤ R :=
    add_nonneg (add_nonneg (rankOne_self_nonneg e0)
      (smul_nonneg (by norm_num) (rankOne_self_nonneg e1))) (rankOne_self_nonneg e2)
  have hRe0 : R e0 = e0 := by simp [R, rankOne_apply, he0_norm, he10, he20]
  have hRe1 : R e1 = (4 : ℝ) • e1 := by simp [R, rankOne_apply, he01, he1_norm, he21]
  have hRe2 : R e2 = e2 := by simp [R, rankOne_apply, he02, he12, he2_norm]
  have hR_range : LinearMap.range R.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    refine ⟨x.ofLp 0 • e0 + (x.ofLp 1 / 4) • e1 + x.ofLp 2 • e2, ?_⟩
    change R (x.ofLp 0 • e0 + (x.ofLp 1 / 4) • e1 + x.ofLp 2 • e2) = x
    rw [map_add, map_add, map_smul, map_smul, map_smul, hRe0, hRe1, hRe2,
      ← Complex.coe_smul, smul_smul]
    conv_rhs => rw [hdecomp x]
    congr 2
    refine congrArg (· • e1) ?_
    push_cast; ring
  let S0 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    rankOne ℂ e0 e0 + (2 : ℝ) • rankOne ℂ e1 e1 + rankOne ℂ e2 e2
  have hS0_nonneg : 0 ≤ S0 :=
    add_nonneg (add_nonneg (rankOne_self_nonneg e0)
      (smul_nonneg (by norm_num) (rankOne_self_nonneg e1))) (rankOne_self_nonneg e2)
  have hS0e0 : S0 e0 = e0 := by simp [S0, rankOne_apply, he0_norm, he10, he20]
  have hS0e1 : S0 e1 = (2 : ℝ) • e1 := by simp [S0, rankOne_apply, he01, he1_norm, he21]
  have hS0e2 : S0 e2 = e2 := by simp [S0, rankOne_apply, he02, he12, he2_norm]
  have hsqrtR : CFC.sqrt R = S0 := by
    refine CFC.sqrt_unique ?_ hS0_nonneg
    refine ext_finThree ?_ ?_ ?_
    · change S0 (S0 e0) = R e0; rw [hS0e0, hS0e0, hRe0]
    · change S0 (S0 e1) = R e1
      rw [hS0e1, map_smul_of_tower, hS0e1, hRe1, smul_smul]; norm_num
    · change S0 (S0 e2) = R e2; rw [hS0e2, hS0e2, hRe2]
  let w : EuclideanSpace ℂ (Fin 3) := s2 • e0 - s2 • e1
  have hone_sub_P : 1 - P = rankOne ℂ w w + rankOne ℂ e2 e2 := by
    refine ext_finThree ?_ ?_ ?_
    · simp only [P, u, w, sub_apply, add_apply, one_apply_eq_self, rankOne_apply,
        ← Complex.coe_smul, inner_add_left, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, he00, he10, he20, smul_add, smul_sub, smul_smul]
      simp only [mul_one, mul_zero, add_zero, sub_zero, zero_smul, hs2_sq_C]
      module
    · simp only [P, u, w, sub_apply, add_apply, one_apply_eq_self, rankOne_apply,
        ← Complex.coe_smul, inner_add_left, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, he01, he11, he21, smul_add, smul_sub, smul_smul]
      simp only [mul_one, mul_zero, zero_add, zero_sub, add_zero, zero_smul, neg_mul, hs2_sq_C]
      module
    · simp [P, u, w, rankOne_apply, ← Complex.coe_smul, he02, he12, he2_norm]
  let z : EuclideanSpace ℂ (Fin 3) := s2 • e0 - (2 * s2) • e1
  have hS0w : S0 w = z := by
    simp only [w, z, map_sub, map_smul_of_tower, hS0e0, hS0e1, smul_smul]
    congr 1; rw [mul_comm]
  have hzz : ⟪z, z⟫_ℂ = 5 / 2 := by
    simp only [z, ← Complex.coe_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, he00, he11, he01, he10]
    push_cast
    linear_combination 5 * hs2_sq_C
  have hzw : ⟪z, w⟫_ℂ = 3 / 2 := by
    simp only [z, w, ← Complex.coe_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, he00, he11, he01, he10]
    push_cast
    linear_combination 3 * hs2_sq_C
  have hzu : ⟪z, u⟫_ℂ = -1 / 2 := by
    simp only [z, u, ← Complex.coe_smul, inner_sub_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, he00, he11, he01, he10]
    push_cast
    linear_combination -1 * hs2_sq_C
  have hze2 : ⟪z, e2⟫_ℂ = 0 := by
    simp [z, ← Complex.coe_smul, inner_sub_left, inner_smul_left, he02, he12]
  have he2z : ⟪e2, z⟫_ℂ = 0 := by
    simp [z, ← Complex.coe_smul, inner_sub_right, inner_smul_right, he20, he21]
  have he2w : ⟪e2, w⟫_ℂ = 0 := by
    simp [w, ← Complex.coe_smul, inner_sub_right, inner_smul_right, he20, he21]
  let Qz : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (2 / 5 : ℝ) • rankOne ℂ z z
  let Q2 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := rankOne ℂ e2 e2
  have hQz_nonneg : 0 ≤ Qz := smul_nonneg (by norm_num) (rankOne_self_nonneg z)
  have hQ2_nonneg : 0 ≤ Q2 := rankOne_self_nonneg e2
  have hQzz : Qz z = z := by
    simp only [Qz, smul_apply, rankOne_apply, hzz, ← Complex.coe_smul, smul_smul]
    norm_num
  have hQze2 : Qz e2 = 0 := by simp [Qz, rankOne_apply, hze2]
  have hQ2z : Q2 z = 0 := by simp [Q2, rankOne_apply, he2z]
  have hQ2e2 : Q2 e2 = e2 := by simp [Q2, rankOne_apply, he2_norm]
  have hQzw : Qz w = (3 / 5 : ℝ) • z := by
    simp only [Qz, smul_apply, rankOne_apply, hzw, ← Complex.coe_smul, smul_smul]
    refine congrArg (· • z) ?_; norm_num
  have hQ2w : Q2 w = 0 := by simp [Q2, rankOne_apply, he2w]
  have hQz_idem : Qz ∘L Qz = Qz := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [Qz, comp_apply, smul_apply, rankOne_apply, map_smul, hzz, ← Complex.coe_smul,
      smul_smul]
    refine congrArg (· • z) ?_
    push_cast; ring
  have hQ2_idem : Q2 ∘L Q2 = Q2 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [Q2, rankOne_apply, he2_norm]
  have hQzQ2 : Qz ∘L Q2 = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [Qz, Q2, rankOne_apply, hze2]
  have hQ2Qz : Q2 ∘L Qz = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [Qz, Q2, rankOne_apply, he2z]
  have hR1 : weightedResidual P R = (5 / 2 : ℝ) • Qz + Q2 := by
    have hS0_sa : IsSelfAdjoint S0 := (nonneg_iff_isPositive.mp hS0_nonneg).isSelfAdjoint
    have hdistrib : S0 ∘L (rankOne ℂ w w + Q2) ∘L S0 =
        (S0 ∘L rankOne ℂ w w ∘L S0) + (S0 ∘L Q2 ∘L S0) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_; simp
    rw [weightedResidual_def, hsqrtR, hone_sub_P]
    change S0 ∘L (rankOne ℂ w w + Q2) ∘L S0 = _
    rw [hdistrib, selfAdjoint_comp_rankOne_comp_self hS0_sa w,
      selfAdjoint_comp_rankOne_comp_self hS0_sa e2, hS0w, hS0e2]
    congr 1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [Qz, smul_apply, rankOne_apply, ← Complex.coe_smul, smul_smul]
    refine congrArg (· • z) ?_; norm_num
  have hstep : ∀ c : ℝ, 0 ≤ c →
      weightedResidual P (c • Qz + Q2) = (c * (9 / 10) : ℝ) • Qz + Q2 := fun c hc ↦ by
    let Sc : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := Real.sqrt c • Qz + Q2
    have hSc_nonneg : 0 ≤ Sc := add_nonneg (smul_nonneg (Real.sqrt_nonneg c) hQz_nonneg) hQ2_nonneg
    have hsqrt_c : CFC.sqrt (c • Qz + Q2) = Sc := by
      refine CFC.sqrt_unique ?_ hSc_nonneg
      change (Real.sqrt c • Qz + Q2) ∘L (Real.sqrt c • Qz + Q2) = c • Qz + Q2
      have hexp : (Real.sqrt c • Qz + Q2) ∘L (Real.sqrt c • Qz + Q2) =
          (Real.sqrt c * Real.sqrt c) • (Qz ∘L Qz) +
            Real.sqrt c • (Qz ∘L Q2) + Real.sqrt c • (Q2 ∘L Qz) + (Q2 ∘L Q2) := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simp only [comp_apply, add_apply, smul_apply, map_add, map_smul_of_tower, smul_smul]
        abel
      rw [hexp, Real.mul_self_sqrt hc, hQz_idem, hQzQ2, hQ2Qz, hQ2_idem, smul_zero,
        add_zero, add_zero]
    have hSc_sa : IsSelfAdjoint Sc := (nonneg_iff_isPositive.mp hSc_nonneg).isSelfAdjoint
    have hSc_w : Sc w = (Real.sqrt c * (3 / 5) : ℝ) • z := by
      simp [Sc, hQzw, hQ2w, smul_smul]
    have hSc_e2 : Sc e2 = e2 := by simp [Sc, hQze2, hQ2e2]
    have hdistrib : Sc ∘L (rankOne ℂ w w + Q2) ∘L Sc =
        (Sc ∘L rankOne ℂ w w ∘L Sc) + (Sc ∘L Q2 ∘L Sc) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_; simp
    rw [weightedResidual_def, hsqrt_c, hone_sub_P]
    change Sc ∘L (rankOne ℂ w w + Q2) ∘L Sc = _
    rw [hdistrib, selfAdjoint_comp_rankOne_comp_self hSc_sa w,
      selfAdjoint_comp_rankOne_comp_self hSc_sa e2, hSc_w, hSc_e2]
    congr 1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [Qz, smul_apply, rankOne_apply, ← Complex.coe_smul, inner_smul_left,
      Complex.conj_ofReal, smul_smul]
    refine congrArg (· • z) ?_
    have hrc : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast Real.sq_sqrt hc
    push_cast
    linear_combination (9 / 25 : ℂ) * ⟪z, x⟫_ℂ * hrc
  have hiter : ∀ k : ℕ,
      weightedResidualIter P R (k + 1) =
        ((5 / 2) * (9 / 10) ^ k : ℝ) • Qz + Q2 := fun k ↦ by
    induction k with
    | zero => simpa using hR1
    | succ k ih =>
      rw [weightedResidualIter_succ, ih, hstep _ (by positivity), pow_succ, mul_assoc]
  set E : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := (ℂ ∙ z) ⊔ (ℂ ∙ e2)
  have hrange_succ : ∀ k : ℕ,
      LinearMap.range (weightedResidualIter P R (k + 1)).toLinearMap = E := fun k ↦ by
    set ck : ℝ := (5 / 2) * (9 / 10) ^ k
    have hck : 0 < ck := by dsimp [ck]; positivity
    rw [hiter k]
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      change (ck • Qz + Q2) x ∈ E
      simp only [Qz, Q2, add_apply, smul_apply, rankOne_apply, ← Complex.coe_smul, smul_smul]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
        (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(ck⁻¹ : ℝ) • z, ?_⟩
      change (ck • Qz + Q2) ((ck⁻¹ : ℝ) • z) = z
      rw [add_apply, smul_apply, map_smul_of_tower, map_smul_of_tower, hQzz, hQ2z, smul_zero,
        add_zero, smul_smul, mul_inv_cancel₀ hck.ne', one_smul]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨e2, ?_⟩
      change (ck • Qz + Q2) e2 = e2
      rw [add_apply, smul_apply, hQze2, hQ2e2, smul_zero, zero_add]
  have hE_eq : stabilizedSupport P R = E := by
    rw [stabilizedSupport_def]
    refine le_antisymm ?_ (le_iInf fun n ↦ ?_)
    · simpa only [hrange_succ 0] using
        iInf_le (fun n : ℕ ↦ LinearMap.range (weightedResidualIter P R n).toLinearMap) 1
    · rcases n with _ | k
      · simp [hR_range]
      · exact (hrange_succ k).ge
  have hE_ne_top : stabilizedSupport P R ≠ ⊤ := by
    rw [hE_eq]
    intro htop
    let q : EuclideanSpace ℂ (Fin 3) := (2 : ℝ) • e0 + e1
    have hqz : ⟪z, q⟫_ℂ = 0 := by
      simp only [z, q, ← Complex.coe_smul, inner_sub_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, he00, he11, he01, he10]
      push_cast; ring
    have hqe2 : ⟪e2, q⟫_ℂ = 0 := by
      simp [q, ← Complex.coe_smul, inner_add_right, inner_smul_right, he20, he21]
    have hq_orth : q ∈ Eᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hy1
      obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hy2
      rw [inner_add_left, inner_smul_left, inner_smul_left, hqz, hqe2, mul_zero, mul_zero,
        add_zero]
    have hq_mem : q ∈ E := htop ▸ Submodule.mem_top
    have hq0 : q = 0 := by
      have hm : q ∈ E ⊓ Eᗮ := ⟨hq_mem, hq_orth⟩
      rwa [E.inf_orthogonal_eq_bot, Submodule.mem_bot] at hm
    have hq_coord : q.ofLp 1 = 1 := by simp [q, e0, e1]
    rw [hq0] at hq_coord
    exact one_ne_zero hq_coord.symm
  have hE_ne_bot : stabilizedSupport P R ≠ ⊥ := by
    rw [hE_eq]
    intro hbot
    have he2_mem : e2 ∈ E := Submodule.mem_sup_right (Submodule.mem_span_singleton_self e2)
    rw [hbot, Submodule.mem_bot] at he2_mem
    rw [he2_mem, norm_zero] at he2_norm
    norm_num at he2_norm
  have huE_ne : activeDefectVec u R ≠ 0 := by
    intro huE0
    have hz_mem : z ∈ stabilizedSupport P R :=
      hE_eq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self z)
    have hinner : ⟪z, (activeDefectVec u R : EuclideanSpace ℂ (Fin 3))⟫_ℂ = ⟪z, u⟫_ℂ := by
      rw [coe_activeDefectVec]
      have horth : u - (stabilizedSupport P R).starProjection u ∈ (stabilizedSupport P R)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal u
      have hsub0 : ⟪z, u - (stabilizedSupport P R).starProjection u⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp horth z hz_mem
      rw [inner_sub_right, sub_eq_zero] at hsub0
      exact hsub0.symm
    rw [huE0, Submodule.coe_zero, inner_zero_right, hzu] at hinner
    norm_num at hinner
  exact ⟨u, R, hu_norm, hR_nonneg, hR_range, hE_ne_top, hE_ne_bot, huE_ne,
    norm_activeDefectVec_mem_Ioo hu_norm hR_nonneg huE_ne,
    tendsto_det_activeBlockIter_zero hu_norm hR_nonneg huE_ne⟩

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for the stationary branch (`u_E = 0`) on a
nontrivial active block: for `u = e₀` and `R = rankOne ℂ e₁ e₁`, `stabilizedSupport` is nonzero,
`activeDefectVec u R = 0`, and `activeBlockIter` is stationary for all `n`. -/
theorem exists_stationary_activeBlock_finTwo :
    ∃ (u : EuclideanSpace ℂ (Fin 2))
      (R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ‖u‖ = 1 ∧ 0 ≤ R ∧
        stabilizedSupport (rankOne ℂ u u) R ≠ ⊥ ∧
        activeDefectVec u R = 0 ∧
        ∀ n, activeBlockIter (rankOne ℂ u u) R n = activeBlockIter (rankOne ℂ u u) R 0 := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e0 e0
  let R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e1 e1
  have hR_nonneg : 0 ≤ R := rankOne_self_nonneg e1
  have hP_proj : IsStarProjection P := InnerProductSpace.isStarProjection_rankOne_self he0_norm
  have hcomm : P ∘L R = R ∘L P := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [P, R, rankOne_apply, he01, he10]
  have hcomp : (1 - P) ∘L R ∘L (1 - P) = R := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [P, R, rankOne_apply, he01, he10]
  have hiter_const : ∀ n, weightedResidualIter P R n = R := fun n ↦ by
    rcases n with _ | k
    · rfl
    · rw [weightedResidualIter_of_commute_isStarProjection hP_proj hR_nonneg hcomm (by omega),
        hcomp]
  have he1_ne : e1 ≠ 0 := by intro h0; rw [h0, norm_zero] at he1_norm; norm_num at he1_norm
  have hE_eq : stabilizedSupport P R = ℂ ∙ e1 := by
    simp [stabilizedSupport_def, hiter_const, R, range_rankOne_self he1_ne]
  have hE_ne_bot : stabilizedSupport P R ≠ ⊥ := by
    rw [hE_eq]
    intro hbot
    have hm : e1 ∈ (ℂ ∙ e1 : Submodule ℂ _) := Submodule.mem_span_singleton_self e1
    rw [hbot, Submodule.mem_bot] at hm
    exact he1_ne hm
  have he0_orth : e0 ∈ (stabilizedSupport P R)ᗮ := by
    rw [hE_eq, Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_smul_left, he10, mul_zero]
  have huE0 : activeDefectVec e0 R = 0 := by
    rw [activeDefectVec_def]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal he0_orth
  refine ⟨e0, R, he0_norm, hR_nonneg, hE_ne_bot, huE0, fun n ↦ ?_⟩
  rw [activeBlockIter_def, activeBlockIter_def, hiter_const n, weightedResidualIter_zero]

end NonVacuityWitnesses

end Papers.arxiv_2603_15291
