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
public import Papers.arxiv_2609_03136.Defs
public import Papers.arxiv_2609_03136.RegularEvolution
public import Papers.arxiv_2609_03136.StabilityCertificate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Counterexample to Literal Persistence and Dynamic Obstruction

Concrete infinite-dimensional counterexample on `ℓ²(ℕ, ℝ)` showing that the literal statements of
Theorem  and Corollary  in
`arXiv:2609.03136v1` fail under the weak domain-intersection invariance condition
`IsCommonInvisibleSubspace`.

Specifically, choosing `A₀ = harmonicMulOp`, `Aᵣ = -(3/2) I`, `B u = u₀ e₀`,
`C z = (z₀ - 2 z₁) e₀^{(1)}`, and the closed 1-dimensional subspace `𝒱 = span {v}` spanned by
`v n = (n + 1)⁻¹ ∉ D(A₀)` yields `D(A₀) ∩ 𝒱 = {0}` while `𝒱 ⊆ ker C` and `Aᵣ 𝒱 ⊆ 𝒱`.
Thus `IsCommonInvisibleSubspace` holds literally (whereas `IsCommonInvisibleReducingSubspace`
fails), yet at `d₀ = 1 ∈ [1, 2]` the open-loop semigroup grows like `e^{t/2}` along `e₀` on `v`,
neither semigroup preserves `𝒱`, and the feedback `K₁ = -2 I` uniformly exponentially stabilizes
every regular closed-loop evolution family across all admissible trajectories `d : [0, ∞) → [1, 2]`
by `explicit_small_gain_criterion`.

## Main declarations

* `Papers.arxiv_2609_03136.errata_isPrincipalOperator_harmonicMulOp`,
  `Papers.arxiv_2609_03136.errataBasis`, `Papers.arxiv_2609_03136.errataEigval`,
  `Papers.arxiv_2609_03136.errataInvisibleVec`,
  `Papers.arxiv_2609_03136.errataInvisibleSubspace`
* `Papers.arxiv_2609_03136.errataAr`, `Papers.arxiv_2609_03136.errataB`,
  `Papers.arxiv_2609_03136.errataC`, `Papers.arxiv_2609_03136.errataK1`,
  `Papers.arxiv_2609_03136.isCommonInvisibleSubspace_errata`,
  `Papers.arxiv_2609_03136.not_isCommonInvisibleReducingSubspace_errata`
* `Papers.arxiv_2609_03136.errataOpenLoop_not_exp_decay`,
  `Papers.arxiv_2609_03136.errataWeight`, `Papers.arxiv_2609_03136.errataP`,
  `Papers.arxiv_2609_03136.satisfiesCriticalLMI_errata`,
  `Papers.arxiv_2609_03136.errataClosedLoop_uniform_exp_stable`
* `Papers.arxiv_2609_03136.counterexample_literal_persistence`,
  `Papers.arxiv_2609_03136.counterexample_literal_dynamic_obstruction`

## Source correspondence

Counterexample to the literal statements of  and
 under  in
`sn-article.tex` (`arXiv:2609.03136v1`, lines 1140–1280).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter Module Submodule Topology
open scoped InnerProductSpace LinearPMap

/-! ### Principal operator, eigenbasis, invisible vector, and system operators -/

section CounterexampleSystem

private lemma lp_single_inner_left (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ), x⟫_ℝ = x n := by
  rw [lp.inner_single_left, Real.inner_apply, one_mul]

/-- The harmonic multiplication operator `LinearPMap.harmonicMulOp` on `ℓ²(ℕ, ℝ)` satisfies
`IsPrincipalOperator`. -/
theorem errata_isPrincipalOperator_harmonicMulOp :
    IsPrincipalOperator LinearPMap.harmonicMulOp := by
  rw [isPrincipalOperator_def]
  exact ⟨LinearPMap.isSelfAdjoint_harmonicMulOp.dense_domain,
    LinearPMap.isSelfAdjoint_harmonicMulOp,
    LinearPMap.isPositiveDefinite_harmonicMulOp,
    LinearPMap.hasCompactInverse_harmonicMulOp.hasCompactResolvent⟩

private lemma orthonormal_errataUnitVec :
    Orthonormal ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · rw [lp.norm_single (by norm_num), norm_one]
  · dsimp only
    rw [lp_single_inner_left, lp.single_apply, Pi.single_eq_of_ne hmn]

private lemma span_errataUnitVec_orth :
    (Submodule.span ℝ (Set.range (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))))ᗮ =
      ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  apply lp.ext
  funext n
  have h0 : ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ), y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ y).mp hy _ (Submodule.subset_span ⟨n, rfl⟩)
  rwa [lp_single_inner_left] at h0

/-- The canonical coordinate Hilbert basis `e_n = lp.single 2 n 1` of `ℓ²(ℕ, ℝ)`. -/
def errataBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_errataUnitVec span_errataUnitVec_orth

@[simp]
theorem errataBasis_apply (n : ℕ) :
    errataBasis n = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
  change (HilbertBasis.mkOfOrthogonalEqBot orthonormal_errataUnitVec span_errataUnitVec_orth) n = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem inner_errataBasis_left (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪errataBasis n, x⟫_ℝ = x n := by
  rw [errataBasis_apply, lp_single_inner_left]

theorem inner_errataBasis_right (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    ⟪x, errataBasis n⟫_ℝ = x n := by
  rw [real_inner_comm, inner_errataBasis_left]

/-- Eigenvalue sequence `λₙ = n + 1` of `LinearPMap.harmonicMulOp`. -/
def errataEigval : ℕ → ℝ := fun n ↦ (n : ℝ) + 1

@[simp]
theorem errataEigval_apply (n : ℕ) : errataEigval n = (n : ℝ) + 1 := by rfl

theorem errataEigval_mono : Monotone errataEigval := by
  intro m n hmn
  dsimp only [errataEigval]
  gcongr

theorem errataBasis_mem_domain (n : ℕ) :
    errataBasis n ∈ LinearPMap.harmonicMulOp.domain := by
  rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff]
  refine summable_of_ne_finset_zero (s := {n}) fun k hk ↦ ?_
  rw [errataBasis_apply, lp.single_apply, Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hk),
    mul_zero, zero_pow two_ne_zero]

theorem apply_errataBasis (n : ℕ) :
    ∃ hn : errataBasis n ∈ LinearPMap.harmonicMulOp.domain,
      LinearPMap.harmonicMulOp ⟨errataBasis n, hn⟩ = errataEigval n • errataBasis n := by
  refine ⟨errataBasis_mem_domain n, ?_⟩
  ext k
  rw [LinearPMap.harmonicMulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    errataEigval_apply]
  change ((k : ℝ) + 1) * (errataBasis n) k = ((n : ℝ) + 1) * (errataBasis n) k
  rw [errataBasis_apply, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [Pi.single_eq_of_ne hkn]

/-- Non-domain invisible vector `v n = (n + 1)⁻¹` in `ℓ²(ℕ, ℝ)`. -/
def errataInvisibleVec : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, memℓp_gen (by
    refine ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun n ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_pow, Nat.cast_add, Nat.cast_one])⟩

@[simp]
theorem errataInvisibleVec_apply (n : ℕ) :
    errataInvisibleVec n = ((n : ℝ) + 1)⁻¹ := by rfl

theorem errataInvisibleVec_ne_zero : errataInvisibleVec ≠ 0 := by
  intro h0
  have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h0
  simp at hcoord

theorem errataInvisibleVec_not_mem_domain :
    errataInvisibleVec ∉ LinearPMap.harmonicMulOp.domain := by
  intro hx
  rw [LinearPMap.harmonicMulOp_domain, LinearPMap.mem_harmonicMulDomain_iff] at hx
  have h1 : (fun n : ℕ ↦ (((n : ℝ) + 1) * errataInvisibleVec n) ^ 2) = fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    rw [errataInvisibleVec_apply, mul_inv_cancel₀ (by positivity), one_pow]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h1 ▸ hx).tendsto_atTop_zero)

/-- The 1-dimensional subspace `𝒱 = span {errataInvisibleVec} ⊆ ℓ²(ℕ, ℝ)`. -/
def errataInvisibleSubspace : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ {errataInvisibleVec}

theorem errataInvisibleSubspace_def :
    errataInvisibleSubspace = Submodule.span ℝ {errataInvisibleVec} := by rfl

instance instFiniteDimensionalErrataInvisibleSubspace :
    FiniteDimensional ℝ errataInvisibleSubspace := by
  rw [errataInvisibleSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)

instance instCompleteSpaceErrataInvisibleSubspace :
    CompleteSpace errataInvisibleSubspace :=
  FiniteDimensional.completeSpace ℝ errataInvisibleSubspace

instance instHasOrthogonalProjectionErrataInvisibleSubspace :
    errataInvisibleSubspace.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace errataInvisibleSubspace

theorem isClosed_errataInvisibleSubspace :
    IsClosed (errataInvisibleSubspace : Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  errataInvisibleSubspace.isClosed_of_finiteDimensional

theorem errataInvisibleVec_mem_errataInvisibleSubspace :
    errataInvisibleVec ∈ errataInvisibleSubspace :=
  Submodule.subset_span (Set.mem_singleton errataInvisibleVec)

theorem errataInvisibleSubspace_ne_bot : errataInvisibleSubspace ≠ ⊥ := by
  intro hbot
  have hmem := errataInvisibleVec_mem_errataInvisibleSubspace
  rw [hbot, Submodule.mem_bot] at hmem
  exact errataInvisibleVec_ne_zero hmem

theorem eq_zero_of_mem_domain_of_mem_errataInvisibleSubspace
    (x : LinearPMap.harmonicMulOp.domain)
    (hx : (x : lp (fun _ : ℕ ↦ ℝ) 2) ∈ errataInvisibleSubspace) :
    (x : lp (fun _ : ℕ ↦ ℝ) 2) = 0 := by
  rw [errataInvisibleSubspace_def, Submodule.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  by_cases hc0 : c = 0
  · simpa [hc0] using hc.symm
  · exfalso
    apply errataInvisibleVec_not_mem_domain
    have hvec : errataInvisibleVec = c⁻¹ • (x : lp (fun _ : ℕ ↦ ℝ) 2) := by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hvec]
    exact LinearPMap.harmonicMulOp.domain.smul_mem c⁻¹ x.2

/-- Bounded reaction operator `Aᵣ = -(3/2) I`. -/
def errataAr : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (-(3 / 2 : ℝ)) • ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)

@[simp]
theorem errataAr_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    errataAr x = (-(3 / 2 : ℝ)) • x := by rfl

/-- Bounded actuation operator `B : ℝ¹ → ℓ²(ℕ, ℝ)` mapping `u ↦ u₀ e₀`. -/
def errataB : EuclideanSpace ℝ (Fin 1) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).smulRight
    (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ))

@[simp]
theorem errataB_apply (u : EuclideanSpace ℝ (Fin 1)) :
    errataB u = (u 0) • errataBasis 0 := by
  change ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), u⟫_ℝ •
      lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) = _
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, errataBasis_apply]

/-- Bounded observation operator `C : ℓ²(ℕ, ℝ) → ℝ¹` mapping `z ↦ (z₀ - 2 z₁) e₀^{(1)}`. -/
def errataC : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (innerSL ℝ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) -
      (2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ))).smulRight
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

@[simp]
theorem errataC_apply (z : lp (fun _ : ℕ ↦ ℝ) 2) :
    errataC z = (z 0 - 2 * z 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  change ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) -
      (2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ), z⟫_ℝ •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = _
  rw [inner_sub_left, real_inner_smul_left, lp_single_inner_left, lp_single_inner_left]

/-- Stabilizing output feedback gain `K₁ = -2 I` on `ℝ¹`. -/
def errataK1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

@[simp]
theorem errataK1_apply (y : EuclideanSpace ℝ (Fin 1)) :
    errataK1 y = (-2 : ℝ) • y := by rfl

theorem errataFeedbackOp_apply (z : lp (fun _ : ℕ ↦ ℝ) 2) :
    regularFeedbackOp errataAr errataB errataC errataK1 z =
      (-(3 / 2 : ℝ)) • z + (2 * (z 0 - 2 * z 1)) • errataBasis 0 := by
  rw [regularFeedbackOp_apply, errataAr_apply, errataC_apply, errataK1_apply, errataB_apply]
  have h0 : (((-2 : ℝ) • ((z 0 - 2 * z 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
      EuclideanSpace ℝ (Fin 1)) 0 = -2 * (z 0 - 2 * z 1) := by
    simp
  rw [h0, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- `errataInvisibleSubspace` literally satisfies `IsCommonInvisibleSubspace` because `D(A₀) ∩ 𝒱
= {0}`. -/
theorem isCommonInvisibleSubspace_errata :
    IsCommonInvisibleSubspace LinearPMap.harmonicMulOp errataAr errataC
      errataInvisibleSubspace := by
  rw [isCommonInvisibleSubspace_def]
  refine ⟨isClosed_errataInvisibleSubspace, ?_, ?_, ?_⟩
  · intro x hx
    rw [errataInvisibleSubspace_def, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [LinearMap.mem_ker]
    change errataC (c • errataInvisibleVec) = 0
    rw [errataC.map_smul, errataC_apply]
    have h01 : errataInvisibleVec 0 - 2 * errataInvisibleVec 1 = 0 := by
      simp [errataInvisibleVec_apply]; norm_num
    rw [h01, zero_smul, smul_zero]
  · intro x hx
    rw [errataAr_apply]
    exact errataInvisibleSubspace.smul_mem _ hx
  · intro x hx
    have hx0 := eq_zero_of_mem_domain_of_mem_errataInvisibleSubspace x hx
    have hxsub : x = 0 := Subtype.ext hx0
    rw [hxsub]
    change LinearPMap.harmonicMulOp.toFun 0 ∈ errataInvisibleSubspace
    rw [map_zero]
    exact errataInvisibleSubspace.zero_mem

/-- `errataInvisibleSubspace` fails the repaired reducing-subspace condition
`IsCommonInvisibleReducingSubspace`. -/
theorem not_isCommonInvisibleReducingSubspace_errata :
    ¬ IsCommonInvisibleReducingSubspace LinearPMap.harmonicMulOp errataAr errataC
        errataInvisibleSubspace := by
  intro hred
  rw [isCommonInvisibleReducingSubspace_def] at hred
  obtain ⟨hPdom, -⟩ := hred.2 ⟨errataBasis 0, errataBasis_mem_domain 0⟩
  have hP0 : errataInvisibleSubspace.starProjection (errataBasis 0) = 0 :=
    eq_zero_of_mem_domain_of_mem_errataInvisibleSubspace
      ⟨errataInvisibleSubspace.starProjection (errataBasis 0), hPdom⟩
      (Submodule.starProjection_apply_mem _ _)
  have hinner : ⟪errataInvisibleVec,
      errataInvisibleSubspace.starProjection (errataBasis 0)⟫_ℝ = 1 := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr errataInvisibleVec_mem_errataInvisibleSubspace,
      inner_errataBasis_right, errataInvisibleVec_apply]
    norm_num
  rw [hP0, inner_zero_right] at hinner
  exact one_ne_zero hinner.symm

end CounterexampleSystem

/-! ### Exact coordinate dynamics for the frozen open-loop and closed-loop semigroups -/

section OpenAndClosedLoopCoordinates

private lemma semigroup_inner_eq_exp_mul
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    {w : lp (fun _ : ℕ ↦ ℝ) 2} {a : ℝ}
    (hw : ∀ y : S.generator.domain,
      ⟪S.generator y, w⟫_ℝ = a * ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), w⟫_ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪S.realOperator t x, w⟫_ℝ = Real.exp (a * t) * ⟪x, w⟫_ℝ := by
  have hdom : ∀ x₀ ∈ S.domain,
      ⟪S.realOperator t x₀, w⟫_ℝ = Real.exp (a * t) * ⟪x₀, w⟫_ℝ := by
    intro x₀ hx₀
    obtain ⟨_, u', _, hu'_sol⟩ :=
      TauCeti.Semigroups.isClassicalSolution_iff.mp (S.isClassicalSolution_realOperator ⟨x₀, hx₀⟩)
    let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun τ ↦ S.realOperator τ x₀
    let f : ℝ → ℝ := fun τ ↦ (innerSL ℝ w) (u τ)
    have hf_deriv : ∀ τ : ℝ, 0 ≤ τ → HasDerivWithinAt f (a * f τ) (Set.Ici 0) τ := by
      intro τ hτ
      obtain ⟨huτ, hdτ, heqτ⟩ := hu'_sol τ hτ
      have hfd : HasDerivWithinAt f ((innerSL ℝ w) (u' τ)) (Set.Ici 0) τ :=
        (innerSL ℝ w).hasFDerivAt.comp_hasDerivWithinAt τ hdτ
      rw [innerSL_apply_apply] at hfd
      have hval : ⟪w, u' τ⟫_ℝ = a * f τ := by
        change ⟪w, u' τ⟫_ℝ = a * ⟪w, u τ⟫_ℝ
        conv_lhs => rw [real_inner_comm]
        conv_rhs => arg 2; rw [real_inner_comm]
        rw [heqτ, hw ⟨u τ, huτ⟩]
      rw [hval] at hfd
      exact hfd
    let g : ℝ → ℝ := fun τ ↦ Real.exp (-a * τ) * f τ
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
      have hc1 : Continuous (fun τ : ℝ ↦ Real.exp (-a * τ)) := by fun_prop
      have hc2 : Continuous f := (innerSL ℝ w).continuous.comp (S.continuous_realOperator_apply x₀)
      exact (hc1.mul hc2).continuousOn
    have hg_deriv : ∀ τ ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici τ) τ := by
      intro τ hτ
      have hlin : HasDerivAt (fun r : ℝ ↦ -a * r) (-a) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-a)
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r)) (-a * Real.exp (-a * τ)) τ := by
        simpa [mul_comm] using hlin.exp
      have hf' := (hf_deriv τ hτ.1).mono (Set.Ici_subset_Ici.mpr hτ.1)
      refine ((hexp.hasDerivWithinAt (s := Set.Ici τ)).mul hf').congr_deriv ?_
      ring
    have hg_eq := constant_of_has_deriv_right_zero hg_cont hg_deriv t (Set.right_mem_Icc.mpr ht)
    have hf0 : f 0 = ⟪x₀, w⟫_ℝ := by
      simp only [f, u, S.realOperator_zero_apply, innerSL_apply_apply]
      rw [real_inner_comm]
    have hgt : Real.exp (-a * t) * f t = ⟪x₀, w⟫_ℝ := by simpa only [g, mul_zero,
      Real.exp_zero, one_mul, hf0] using hg_eq
    have hmul := congrArg (fun r ↦ Real.exp (a * t) * r) hgt
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hex : a * t + -a * t = 0 := by ring
    rw [hex, Real.exp_zero, one_mul] at hmul
    simpa only [f, u, innerSL_apply_apply, real_inner_comm w (S.realOperator t x₀)] using hmul
  have hclosed : IsClosed {z : lp (fun _ : ℕ ↦ ℝ) 2 |
      (innerSL ℝ w) (S.realOperator t z) = Real.exp (a * t) * (innerSL ℝ w) z} :=
    isClosed_eq ((innerSL ℝ w).continuous.comp (S.realOperator t).continuous)
      (continuous_const.mul (innerSL ℝ w).continuous)
  have hmem := hclosed.closure_subset (S.dense_domain.closure_eq ▸ Set.mem_univ x |> fun h ↦
    closure_mono (fun y hy ↦ by
      simpa only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm w] using hdom y hy) h)
  simpa only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm w] using hmem

private lemma frozenOpenLoop_one_inner_basis (k : ℕ)
    {S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_ol : S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1)
    (y : S_ol.generator.domain) :
    ⟪S_ol.generator y, errataBasis k⟫_ℝ =
      ((1 / 2 : ℝ) - (k : ℝ)) * ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), errataBasis k⟫_ℝ := by
  let y0 : lp (fun _ : ℕ ↦ ℝ) 2 := (y : lp (fun _ : ℕ ↦ ℝ) 2)
  have hy_A0 : y0 ∈ LinearPMap.harmonicMulOp.domain := by
    have hy' : y0 ∈ S_ol.generator.domain := y.2
    rw [hS_ol, frozenOpenLoop_domain] at hy'
    exact hy'
  let x : LinearPMap.harmonicMulOp.domain := ⟨y0, hy_A0⟩
  have hgen : S_ol.generator y =
      frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1
        ⟨(x : lp (fun _ : ℕ ↦ ℝ) 2),
          (frozenOpenLoop_domain LinearPMap.harmonicMulOp errataAr 1).symm ▸ x.2⟩ :=
    LinearPMap.congr_fun hS_ol y.2 _
  rw [hgen, frozenOpenLoop_apply, errataAr_apply]
  simp only [inner_sub_left, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_errataBasis_right, LinearPMap.harmonicMulOp_apply]
  change -(-(3 / 2 : ℝ) * y0 k) - 1 * (((k : ℝ) + 1) * y0 k) = ((1 / 2 : ℝ) - (k : ℝ)) * y0 k
  ring

theorem errataOpenLoop_inner_basis0
    {S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_ol : S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1)
    {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪S_ol.realOperator t x, errataBasis 0⟫_ℝ =
      Real.exp ((1 / 2 : ℝ) * t) * ⟪x, errataBasis 0⟫_ℝ := by
  have hw : ∀ y : S_ol.generator.domain,
      ⟪S_ol.generator y, errataBasis 0⟫_ℝ =
        (1 / 2 : ℝ) * ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), errataBasis 0⟫_ℝ := fun y ↦ by
    have h := frozenOpenLoop_one_inner_basis 0 hS_ol y
    simpa only [Nat.cast_zero, sub_zero] using h
  exact semigroup_inner_eq_exp_mul hw ht x

theorem errataOpenLoop_inner_basis1
    {S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_ol : S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1)
    {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪S_ol.realOperator t x, errataBasis 1⟫_ℝ =
      Real.exp (-(1 / 2 : ℝ) * t) * ⟪x, errataBasis 1⟫_ℝ := by
  have hw : ∀ y : S_ol.generator.domain,
      ⟪S_ol.generator y, errataBasis 1⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), errataBasis 1⟫_ℝ := fun y ↦ by
    have h := frozenOpenLoop_one_inner_basis 1 hS_ol y
    simpa only [Nat.cast_one] using (by linarith : ⟪S_ol.generator y, errataBasis 1⟫_ℝ = _)
  exact semigroup_inner_eq_exp_mul hw ht x

theorem errataOpenLoop_norm_ge_exp
    {S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_ol : S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1)
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((1 / 2 : ℝ) * t) ≤ ‖S_ol.realOperator t errataInvisibleVec‖ := by
  have hinner := errataOpenLoop_inner_basis0 hS_ol ht errataInvisibleVec
  have hv0 : ⟪errataInvisibleVec, errataBasis 0⟫_ℝ = 1 := by
    rw [inner_errataBasis_right, errataInvisibleVec_apply]
    norm_num
  rw [hv0, mul_one] at hinner
  have hcs := real_inner_le_norm (S_ol.realOperator t errataInvisibleVec) (errataBasis 0)
  have hnorm : ‖errataBasis 0‖ = 1 := errataBasis.orthonormal.1 0
  rw [hinner, hnorm, mul_one] at hcs
  exact hcs

/-- At `d₀ = 1 ∈ [1, 2]`, the frozen open-loop semigroup `S_ol` fails exponential decay on
`errataInvisibleVec ∈ errataInvisibleSubspace`. -/
theorem errataOpenLoop_not_exp_decay
    {S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_ol : S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1) :
    ¬ ∃ (M ω : ℝ), 0 < M ∧ 0 < ω ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖S_ol.realOperator t errataInvisibleVec‖ ≤
          M * Real.exp (-ω * t) * ‖errataInvisibleVec‖ := by
  rintro ⟨M, ω, _, hω, hbound⟩
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ M * ‖errataInvisibleVec‖ * Real.exp (-ω * t) := fun t ht ↦ by
    have hexp1 : 1 ≤ Real.exp ((1 / 2 : ℝ) * t) := Real.one_le_exp (by positivity)
    have hlow := errataOpenLoop_norm_ge_exp hS_ol ht
    have hup := hbound t ht
    linarith
  have htend : Tendsto (fun t : ℝ ↦ M * ‖errataInvisibleVec‖ * Real.exp (-ω * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (-ω) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hω) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (M * ‖errataInvisibleVec‖)
  have hle0 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_atTop.2 ⟨(0 : ℝ), h1⟩)
  linarith

private lemma frozenClosedLoop_one_inner_basis1
    {S_cl : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_cl : S_cl.generator =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1)
    (y : S_cl.generator.domain) :
    ⟪S_cl.generator y, errataBasis 1⟫_ℝ =
      -(1 / 2 : ℝ) * ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), errataBasis 1⟫_ℝ := by
  let y0 : lp (fun _ : ℕ ↦ ℝ) 2 := (y : lp (fun _ : ℕ ↦ ℝ) 2)
  have hy_A0 : y0 ∈ LinearPMap.harmonicMulOp.domain := by
    have hy' : y0 ∈ S_cl.generator.domain := y.2
    rw [hS_cl, frozenClosedLoop_domain] at hy'
    exact hy'
  let x : LinearPMap.harmonicMulOp.domain := ⟨y0, hy_A0⟩
  have hgen : S_cl.generator y =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1
        ⟨(x : lp (fun _ : ℕ ↦ ℝ) 2),
          (frozenClosedLoop_domain LinearPMap.harmonicMulOp errataAr errataB errataC
            errataK1 1).symm ▸ x.2⟩ :=
    LinearPMap.congr_fun hS_cl y.2 _
  rw [hgen, frozenClosedLoop_apply, errataAr_apply, errataC_apply, errataK1_apply, errataB_apply]
  have h0 : (((-2 : ℝ) • ((y0 0 - 2 * y0 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
      EuclideanSpace ℝ (Fin 1)) 0 = -2 * (y0 0 - 2 * y0 1) := by
    simp
  change ⟪-(1 : ℝ) • LinearPMap.harmonicMulOp x - (-(3 / 2 : ℝ)) • y0 +
      (((-2 : ℝ) • ((y0 0 - 2 * y0 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 1)) 0 • errataBasis 0, errataBasis 1⟫_ℝ = _
  rw [h0]
  have horth : ⟪errataBasis 0, errataBasis 1⟫_ℝ = 0 := errataBasis.orthonormal.2 (by decide)
  simp only [inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_errataBasis_right, LinearPMap.harmonicMulOp_apply, horth]
  dsimp only [x, y0]
  norm_num
  ring

theorem errataClosedLoop_inner_basis1
    {S_cl : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_cl : S_cl.generator =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1)
    {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪S_cl.realOperator t x, errataBasis 1⟫_ℝ =
      Real.exp (-(1 / 2 : ℝ) * t) * ⟪x, errataBasis 1⟫_ℝ :=
  semigroup_inner_eq_exp_mul (frozenClosedLoop_one_inner_basis1 hS_cl) ht x

private lemma frozenClosedLoop_one_inner_basis0
    {S_cl : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_cl : S_cl.generator =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1)
    (y : S_cl.generator.domain) :
    ⟪S_cl.generator y, errataBasis 0⟫_ℝ =
      -(3 / 2 : ℝ) * ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), errataBasis 0⟫_ℝ +
        4 * ⟪(y : lp (fun _ : ℕ ↦ ℝ) 2), errataBasis 1⟫_ℝ := by
  let y0 : lp (fun _ : ℕ ↦ ℝ) 2 := (y : lp (fun _ : ℕ ↦ ℝ) 2)
  have hy_A0 : y0 ∈ LinearPMap.harmonicMulOp.domain := by
    have hy' : y0 ∈ S_cl.generator.domain := y.2
    rw [hS_cl, frozenClosedLoop_domain] at hy'
    exact hy'
  let x : LinearPMap.harmonicMulOp.domain := ⟨y0, hy_A0⟩
  have hgen : S_cl.generator y =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1
        ⟨(x : lp (fun _ : ℕ ↦ ℝ) 2),
          (frozenClosedLoop_domain LinearPMap.harmonicMulOp errataAr errataB errataC
            errataK1 1).symm ▸ x.2⟩ :=
    LinearPMap.congr_fun hS_cl y.2 _
  rw [hgen, frozenClosedLoop_apply, errataAr_apply, errataC_apply, errataK1_apply, errataB_apply]
  have h0 : (((-2 : ℝ) • ((y0 0 - 2 * y0 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
      EuclideanSpace ℝ (Fin 1)) 0 = -2 * (y0 0 - 2 * y0 1) := by
    simp
  change ⟪-(1 : ℝ) • LinearPMap.harmonicMulOp x - (-(3 / 2 : ℝ)) • y0 +
      (((-2 : ℝ) • ((y0 0 - 2 * y0 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
        EuclideanSpace ℝ (Fin 1)) 0 • errataBasis 0, errataBasis 0⟫_ℝ = _
  rw [h0]
  have hself : ⟪errataBasis 0, errataBasis 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, errataBasis.orthonormal.1 0, one_pow]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_errataBasis_right, LinearPMap.harmonicMulOp_apply, hself]
  dsimp only [x, y0]
  norm_num
  ring

theorem errataClosedLoop_inner_basis0
    {S_cl : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_cl : S_cl.generator =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1)
    {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⟪S_cl.realOperator t x, errataBasis 0⟫_ℝ =
      Real.exp (-(3 / 2 : ℝ) * t) *
        (⟪x, errataBasis 0⟫_ℝ + 4 * (Real.exp t - 1) * ⟪x, errataBasis 1⟫_ℝ) := by
  have hdom : ∀ x₀ ∈ S_cl.domain,
      ⟪S_cl.realOperator t x₀, errataBasis 0⟫_ℝ =
        Real.exp (-(3 / 2 : ℝ) * t) *
          (⟪x₀, errataBasis 0⟫_ℝ + 4 * (Real.exp t - 1) * ⟪x₀, errataBasis 1⟫_ℝ) := by
    intro x₀ hx₀
    obtain ⟨_, u', _, hu'_sol⟩ := TauCeti.Semigroups.isClassicalSolution_iff.mp
      (S_cl.isClassicalSolution_realOperator ⟨x₀, hx₀⟩)
    let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun τ ↦ S_cl.realOperator τ x₀
    let f : ℝ → ℝ := fun τ ↦ (innerSL ℝ (errataBasis 0)) (u τ)
    have hf_deriv : ∀ τ : ℝ, 0 ≤ τ →
        HasDerivWithinAt f
          (-(3 / 2 : ℝ) * f τ + 4 * Real.exp (-(1 / 2 : ℝ) * τ) * ⟪x₀, errataBasis 1⟫_ℝ)
          (Set.Ici 0) τ := by
      intro τ hτ
      obtain ⟨huτ, hdτ, heqτ⟩ := hu'_sol τ hτ
      have hfd : HasDerivWithinAt f ((innerSL ℝ (errataBasis 0)) (u' τ)) (Set.Ici 0) τ :=
        (innerSL ℝ (errataBasis 0)).hasFDerivAt.comp_hasDerivWithinAt τ hdτ
      rw [innerSL_apply_apply] at hfd
      have hval : ⟪errataBasis 0, u' τ⟫_ℝ =
          -(3 / 2 : ℝ) * f τ + 4 * Real.exp (-(1 / 2 : ℝ) * τ) * ⟪x₀, errataBasis 1⟫_ℝ := by
        change ⟪errataBasis 0, u' τ⟫_ℝ =
          -(3 / 2 : ℝ) * ⟪errataBasis 0, u τ⟫_ℝ +
            4 * Real.exp (-(1 / 2 : ℝ) * τ) * ⟪x₀, errataBasis 1⟫_ℝ
        conv_lhs => rw [real_inner_comm]
        conv_rhs => arg 1; arg 2; rw [real_inner_comm]
        rw [heqτ, frozenClosedLoop_one_inner_basis0 hS_cl ⟨u τ, huτ⟩,
          errataClosedLoop_inner_basis1 hS_cl hτ x₀]
        ring
      rw [hval] at hfd
      exact hfd
    let h : ℝ → ℝ := fun τ ↦
      Real.exp ((3 / 2 : ℝ) * τ) * f τ - 4 * Real.exp τ * ⟪x₀, errataBasis 1⟫_ℝ
    have hh_cont : ContinuousOn h (Set.Icc 0 t) := by
      have hc1 : Continuous (fun τ : ℝ ↦ Real.exp ((3 / 2 : ℝ) * τ)) := by fun_prop
      have hc2 : Continuous f :=
        (innerSL ℝ (errataBasis 0)).continuous.comp (S_cl.continuous_realOperator_apply x₀)
      have hc3 : Continuous (fun τ : ℝ ↦ 4 * Real.exp τ * ⟪x₀, errataBasis 1⟫_ℝ) := by fun_prop
      exact ((hc1.mul hc2).sub hc3).continuousOn
    have hh_deriv : ∀ τ ∈ Set.Ico 0 t, HasDerivWithinAt h 0 (Set.Ici τ) τ := by
      intro τ hτ
      have hlin : HasDerivAt (fun r : ℝ ↦ (3 / 2 : ℝ) * r) (3 / 2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (3 / 2 : ℝ)
      have hexp1 : HasDerivAt (fun r : ℝ ↦ Real.exp ((3 / 2 : ℝ) * r))
          ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * τ)) τ := by
        simpa [mul_comm] using hlin.exp
      have hexp2 : HasDerivAt (fun r : ℝ ↦ 4 * Real.exp r * ⟪x₀, errataBasis 1⟫_ℝ)
          (4 * Real.exp τ * ⟪x₀, errataBasis 1⟫_ℝ) τ := by
        simpa [mul_assoc] using
          ((Real.hasDerivAt_exp τ).const_mul 4).mul_const ⟪x₀, errataBasis 1⟫_ℝ
      have hf' := (hf_deriv τ hτ.1).mono (Set.Ici_subset_Ici.mpr hτ.1)
      have hsub := ((hexp1.hasDerivWithinAt (s := Set.Ici τ)).mul hf').sub
        (hexp2.hasDerivWithinAt (s := Set.Ici τ))
      refine hsub.congr_deriv ?_
      have hexp_comb : Real.exp ((3 / 2 : ℝ) * τ) * Real.exp (-(1 / 2 : ℝ) * τ) = Real.exp τ := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * τ) * f τ +
            Real.exp ((3 / 2 : ℝ) * τ) *
              (-(3 / 2 : ℝ) * f τ + 4 * Real.exp (-(1 / 2 : ℝ) * τ) * ⟪x₀, errataBasis 1⟫_ℝ) -
            4 * Real.exp τ * ⟪x₀, errataBasis 1⟫_ℝ
          = 4 * (Real.exp ((3 / 2 : ℝ) * τ) * Real.exp (-(1 / 2 : ℝ) * τ)) *
              ⟪x₀, errataBasis 1⟫_ℝ - 4 * Real.exp τ * ⟪x₀, errataBasis 1⟫_ℝ := by ring
        _ = 0 := by rw [hexp_comb]; ring
    have hh_eq := constant_of_has_deriv_right_zero hh_cont hh_deriv t (Set.right_mem_Icc.mpr ht)
    have hf0 : f 0 = ⟪x₀, errataBasis 0⟫_ℝ := by
      simp only [f, u, S_cl.realOperator_zero_apply, innerSL_apply_apply]
      rw [real_inner_comm]
    have hht : Real.exp ((3 / 2 : ℝ) * t) * f t - 4 * Real.exp t * ⟪x₀, errataBasis 1⟫_ℝ =
        ⟪x₀, errataBasis 0⟫_ℝ - 4 * ⟪x₀, errataBasis 1⟫_ℝ := by
      simpa only [h, mul_zero, Real.exp_zero, one_mul, mul_one, hf0] using hh_eq
    have hht' : Real.exp ((3 / 2 : ℝ) * t) * f t =
        ⟪x₀, errataBasis 0⟫_ℝ + 4 * (Real.exp t - 1) * ⟪x₀, errataBasis 1⟫_ℝ := by linarith
    have hmul := congrArg (fun r ↦ Real.exp (-(3 / 2 : ℝ) * t) * r) hht'
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have hex : -(3 / 2 : ℝ) * t + (3 / 2 : ℝ) * t = 0 := by ring
    rw [hex, Real.exp_zero, one_mul] at hmul
    simpa only [f, u, innerSL_apply_apply, real_inner_comm (errataBasis 0)] using hmul
  have hclosed : IsClosed {z : lp (fun _ : ℕ ↦ ℝ) 2 |
      (innerSL ℝ (errataBasis 0)) (S_cl.realOperator t z) =
        Real.exp (-(3 / 2 : ℝ) * t) *
          ((innerSL ℝ (errataBasis 0)) z +
            4 * (Real.exp t - 1) * (innerSL ℝ (errataBasis 1)) z)} :=
    isClosed_eq ((innerSL ℝ (errataBasis 0)).continuous.comp (S_cl.realOperator t).continuous)
      (continuous_const.mul ((innerSL ℝ (errataBasis 0)).continuous.add
        (continuous_const.mul (innerSL ℝ (errataBasis 1)).continuous)))
  have hmem := hclosed.closure_subset (S_cl.dense_domain.closure_eq ▸ Set.mem_univ x |> fun h ↦
    closure_mono (fun y hy ↦ by
      simpa only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm (errataBasis 0),
        real_inner_comm (errataBasis 1)] using hdom y hy) h)
  simpa only [Set.mem_ofPred_eq, innerSL_apply_apply, real_inner_comm (errataBasis 0),
    real_inner_comm (errataBasis 1)] using hmem

theorem errataOpenLoop_not_mem_errataInvisibleSubspace
    {S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_ol : S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1) :
    S_ol.realOperator 1 errataInvisibleVec ∉ errataInvisibleSubspace := by
  intro hmem
  rw [errataInvisibleSubspace_def, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hv0 : ⟪errataInvisibleVec, errataBasis 0⟫_ℝ = 1 := by
    rw [inner_errataBasis_right, errataInvisibleVec_apply]; norm_num
  have hv1 : ⟪errataInvisibleVec, errataBasis 1⟫_ℝ = 1 / 2 := by
    rw [inner_errataBasis_right, errataInvisibleVec_apply]; norm_num
  have h0 : ⟪S_ol.realOperator 1 errataInvisibleVec, errataBasis 0⟫_ℝ = c := by
    rw [← hc, real_inner_smul_left, hv0, mul_one]
  have h1 : ⟪S_ol.realOperator 1 errataInvisibleVec, errataBasis 1⟫_ℝ = c / 2 := by
    rw [← hc, real_inner_smul_left, hv1]; ring
  have he0 := errataOpenLoop_inner_basis0 hS_ol zero_le_one errataInvisibleVec
  have he1 := errataOpenLoop_inner_basis1 hS_ol zero_le_one errataInvisibleVec
  rw [hv0, mul_one, mul_one] at he0
  rw [hv1, mul_one] at he1
  have heq : Real.exp (1 / 2 : ℝ) = Real.exp (-1 / 2 : ℝ) := by linarith
  have hne : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  exact (Real.exp_strictMono hne).ne' heq

theorem errataClosedLoop_not_mem_errataInvisibleSubspace
    {S_cl : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_cl : S_cl.generator =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1) :
    S_cl.realOperator 1 errataInvisibleVec ∉ errataInvisibleSubspace := by
  intro hmem
  rw [errataInvisibleSubspace_def, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hv0 : ⟪errataInvisibleVec, errataBasis 0⟫_ℝ = 1 := by
    rw [inner_errataBasis_right, errataInvisibleVec_apply]; norm_num
  have hv1 : ⟪errataInvisibleVec, errataBasis 1⟫_ℝ = 1 / 2 := by
    rw [inner_errataBasis_right, errataInvisibleVec_apply]; norm_num
  have h0 : ⟪S_cl.realOperator 1 errataInvisibleVec, errataBasis 0⟫_ℝ = c := by
    rw [← hc, real_inner_smul_left, hv0, mul_one]
  have h1 : ⟪S_cl.realOperator 1 errataInvisibleVec, errataBasis 1⟫_ℝ = c / 2 := by
    rw [← hc, real_inner_smul_left, hv1]; ring
  have he0 := errataClosedLoop_inner_basis0 hS_cl zero_le_one errataInvisibleVec
  have he1 := errataClosedLoop_inner_basis1 hS_cl zero_le_one errataInvisibleVec
  rw [hv0, hv1, mul_one] at he0
  rw [hv1, mul_one] at he1
  have hexp : Real.exp (-(3 / 2 : ℝ)) * (1 + 4 * (Real.exp 1 - 1) * (1 / 2)) =
      2 * Real.exp (-(1 / 2 : ℝ)) - Real.exp (-(3 / 2 : ℝ)) := by
    have hmul : Real.exp (-(3 / 2 : ℝ)) * Real.exp 1 = Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    linarith
  have heq : Real.exp (-(3 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) := by linarith
  have hlt : -(3 / 2 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  exact (Real.exp_strictMono hlt).ne heq

theorem errataClosedLoop_ne_errataOpenLoop
    {S_cl S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hS_cl : S_cl.generator =
      frozenClosedLoop LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1)
    (hS_ol : S_ol.generator = frozenOpenLoop LinearPMap.harmonicMulOp errataAr 1) :
    S_cl.realOperator 1 errataInvisibleVec ≠ S_ol.realOperator 1 errataInvisibleVec := by
  intro heq
  have hv0 : ⟪errataInvisibleVec, errataBasis 0⟫_ℝ = 1 := by
    rw [inner_errataBasis_right, errataInvisibleVec_apply]; norm_num
  have hv1 : ⟪errataInvisibleVec, errataBasis 1⟫_ℝ = 1 / 2 := by
    rw [inner_errataBasis_right, errataInvisibleVec_apply]; norm_num
  have hinner := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ⟪z, errataBasis 0⟫_ℝ) heq
  have hcl := errataClosedLoop_inner_basis0 hS_cl zero_le_one errataInvisibleVec
  have hol := errataOpenLoop_inner_basis0 hS_ol zero_le_one errataInvisibleVec
  rw [hv0, hv1, mul_one] at hcl
  rw [hv0, mul_one, mul_one] at hol
  have hval : Real.exp (1 / 2 : ℝ) =
      Real.exp (-(3 / 2 : ℝ)) * (1 + 4 * (Real.exp 1 - 1) * (1 / 2)) := by
    linarith
  have hmul := congrArg (fun r ↦ r * Real.exp (1 / 2 : ℝ)) hval
  have h1 : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have h2 : Real.exp (-(3 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = Real.exp (-1 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have h3 : Real.exp (-(3 / 2 : ℝ)) * (1 + 4 * (Real.exp 1 - 1) * (1 / 2)) *
      Real.exp (1 / 2 : ℝ) = 2 - Real.exp (-1 : ℝ) := by
    have h3a : Real.exp (-(3 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) * (2 * Real.exp 1 - 1) =
        2 * (Real.exp (-1 : ℝ) * Real.exp 1) - Real.exp (-1 : ℝ) := by
      rw [h2]; ring
    have hcancel : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hcancel] at h3a
    linarith
  rw [h1, h3] at hmul
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_pos : (0 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_pos (-1)
  linarith

end OpenAndClosedLoopCoordinates

/-! ### Uniform closed-loop exponential stabilization via `explicit_small_gain_criterion` -/

section UniformClosedLoopStabilization

/-- Diagonal critical Lyapunov weight coefficients `w 0 = 1`, `w 1 = 100`. -/
def errataWeight : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 100

theorem errataWeight_apply (n : ℕ) :
    errataWeight n = if n = 0 then 1 else 100 := by rfl

/-- Positive-definite critical Lyapunov weight `P x = x₀ e₀ + 100 x₁ e₁` on
`X_c = span {e₀, e₁}`. -/
def errataP :
    criticalSubspace errataBasis 2 →L[ℝ] criticalSubspace errataBasis 2 :=
  criticalPrincipalOp errataBasis errataWeight 2

theorem errataP_def :
    errataP = criticalPrincipalOp errataBasis errataWeight 2 := by rfl

private lemma criticalSubspace_two_repr (x : criticalSubspace errataBasis 2) :
    (x : lp (fun _ : ℕ ↦ ℝ) 2) =
      ((x : lp (fun _ : ℕ ↦ ℝ) 2) 0) • errataBasis 0 +
        ((x : lp (fun _ : ℕ ↦ ℝ) 2) 1) • errataBasis 1 := by
  have hp : criticalProj errataBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2) = (x : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [criticalProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr x.property
  rw [criticalProj_eq_finiteProjection errataBasis (by omega),
    HilbertBasis.finiteProjection_apply, Fin.sum_univ_two] at hp
  have hr (i : ℕ) : errataBasis.repr (x : lp (fun _ : ℕ ↦ ℝ) 2) i =
      (x : lp (fun _ : ℕ ↦ ℝ) 2) i := by
    rw [errataBasis.repr_apply_apply, inner_errataBasis_left]
  change (errataBasis.repr (x : lp (fun _ : ℕ ↦ ℝ) 2) 0) • errataBasis 0 +
      (errataBasis.repr (x : lp (fun _ : ℕ ↦ ℝ) 2) 1) • errataBasis 1 =
      (x : lp (fun _ : ℕ ↦ ℝ) 2) at hp
  rw [hr 0, hr 1] at hp
  exact hp.symm

@[simp]
theorem coe_errataP_apply (x : criticalSubspace errataBasis 2) :
    (errataP x : lp (fun _ : ℕ ↦ ℝ) 2) =
      ((x : lp (fun _ : ℕ ↦ ℝ) 2) 0) • errataBasis 0 +
        (100 * (x : lp (fun _ : ℕ ↦ ℝ) 2) 1) • errataBasis 1 := by
  rw [errataP, criticalPrincipalOp_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, errataWeight, ↓reduceIte, one_ne_zero, one_mul,
    inner_errataBasis_left]

private lemma inner_criticalSubspace_two (u v : criticalSubspace errataBasis 2) :
    ⟪u, v⟫_ℝ =
      (u : lp (fun _ : ℕ ↦ ℝ) 2) 0 * (v : lp (fun _ : ℕ ↦ ℝ) 2) 0 +
        (u : lp (fun _ : ℕ ↦ ℝ) 2) 1 * (v : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  change ⟪(u : lp (fun _ : ℕ ↦ ℝ) 2), (v : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = _
  conv_lhs => rw [criticalSubspace_two_repr u]
  simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    inner_errataBasis_left]

private lemma inner_errataP_apply (x y : criticalSubspace errataBasis 2) :
    ⟪errataP x, y⟫_ℝ =
      (x : lp (fun _ : ℕ ↦ ℝ) 2) 0 * (y : lp (fun _ : ℕ ↦ ℝ) 2) 0 +
        100 * (x : lp (fun _ : ℕ ↦ ℝ) 2) 1 * (y : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  rw [inner_criticalSubspace_two, coe_errataP_apply]
  have he00 : errataBasis 0 0 = 1 := by rw [errataBasis_apply, lp.single_apply]; simp
  have he01 : errataBasis 0 1 = 0 := by rw [errataBasis_apply, lp.single_apply]; simp
  have he10 : errataBasis 1 0 = 0 := by rw [errataBasis_apply, lp.single_apply]; simp
  have he11 : errataBasis 1 1 = 1 := by rw [errataBasis_apply, lp.single_apply]; simp
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    he00, he01, he10, he11]
  ring

theorem isCriticalWeight_errataP : IsCriticalWeight errataBasis 2 errataP := by
  rw [isCriticalWeight_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · change ⟪errataP x, y⟫_ℝ = ⟪x, errataP y⟫_ℝ
    conv_rhs => rw [real_inner_comm]
    rw [inner_errataP_apply, inner_errataP_apply]
    ring
  · rw [inner_errataP_apply]
    by_contra hle
    push Not at hle
    have hx0 : (x : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := by
      have hsq : (x : lp (fun _ : ℕ ↦ ℝ) 2) 0 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ((x : lp (fun _ : ℕ ↦ ℝ) 2) 1)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hx1 : (x : lp (fun _ : ℕ ↦ ℝ) 2) 1 = 0 := by
      have hsq : (x : lp (fun _ : ℕ ↦ ℝ) 2) 1 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ((x : lp (fun _ : ℕ ↦ ℝ) 2) 0)]
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    have hcoe : (x : lp (fun _ : ℕ ↦ ℝ) 2) = 0 := by
      rw [criticalSubspace_two_repr x, hx0, hx1, zero_smul, zero_smul, add_zero]
    exact hx (Subtype.ext hcoe)

private lemma errataFeedbackOp_mem_criticalSubspace (x : criticalSubspace errataBasis 2) :
    regularFeedbackOp errataAr errataB errataC errataK1 (x : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      criticalSubspace errataBasis 2 := by
  rw [errataFeedbackOp_apply]
  exact (criticalSubspace errataBasis 2).add_mem
    ((criticalSubspace errataBasis 2).smul_mem _ x.property)
    ((criticalSubspace errataBasis 2).smul_mem _
      (basis_mem_criticalSubspace errataBasis (i := 0) (by decide)))

theorem satisfiesCriticalLMI_errata :
    SatisfiesCriticalLMI errataBasis errataEigval
      (regularFeedbackOp errataAr errataB errataC errataK1) 1 2 2 errataP (1 / 4) := by
  rw [satisfiesCriticalLMI_iff_inner]
  refine ⟨isCriticalWeight_errataP, by norm_num, fun d hd x_c ↦ ?_⟩
  let L_K := regularFeedbackOp errataAr errataB errataC errataK1
  have hproj : criticalProj errataBasis 2 (L_K (x_c : lp (fun _ : ℕ ↦ ℝ) 2)) =
      L_K (x_c : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [criticalProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr (errataFeedbackOp_mem_criticalSubspace x_c)
  have hGcc_coe : (blockGcc errataBasis errataEigval L_K 2 d x_c : lp (fun _ : ℕ ↦ ℝ) 2) =
      -d • (criticalPrincipalOp errataBasis errataEigval 2 x_c : lp (fun _ : ℕ ↦ ℝ) 2) -
        L_K (x_c : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [coe_blockGcc_apply, hproj]
  have he00 : errataBasis 0 0 = 1 := by rw [errataBasis_apply, lp.single_apply]; simp
  have he01 : errataBasis 0 1 = 0 := by rw [errataBasis_apply, lp.single_apply]; simp
  have he10 : errataBasis 1 0 = 0 := by rw [errataBasis_apply, lp.single_apply]; simp
  have he11 : errataBasis 1 1 = 1 := by rw [errataBasis_apply, lp.single_apply]; simp
  have hG0 : (blockGcc errataBasis errataEigval L_K 2 d x_c : lp (fun _ : ℕ ↦ ℝ) 2) 0 =
      (-d - 1 / 2) * (x_c : lp (fun _ : ℕ ↦ ℝ) 2) 0 +
        4 * (x_c : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [hGcc_coe, criticalPrincipalOp_apply, Fin.sum_univ_two]
    simp only [L_K, errataFeedbackOp_apply, Fin.val_zero, Fin.val_one, errataEigval_apply,
      inner_errataBasis_left, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he00, he10]
    ring
  have hG1 : (blockGcc errataBasis errataEigval L_K 2 d x_c : lp (fun _ : ℕ ↦ ℝ) 2) 1 =
      (-2 * d + 3 / 2) * (x_c : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [hGcc_coe, criticalPrincipalOp_apply, Fin.sum_univ_two]
    simp only [L_K, errataFeedbackOp_apply, Fin.val_zero, Fin.val_one, errataEigval_apply,
      inner_errataBasis_left, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he01, he11]
    ring
  rw [inner_errataP_apply, inner_errataP_apply, hG0, hG1]
  have hd1 : 1 ≤ d := hd.1
  let x₀ := (x_c : lp (fun _ : ℕ ↦ ℝ) 2) 0
  let x₁ := (x_c : lp (fun _ : ℕ ↦ ℝ) 2) 1
  change 2 * (((-d - 1 / 2) * x₀ + 4 * x₁) * x₀ + 100 * ((-2 * d + 3 / 2) * x₁) * x₁) ≤
    -2 * (1 / 4) * (x₀ * x₀ + 100 * x₁ * x₁)
  nlinarith [hd1, sq_nonneg (x₀ - 2 * x₁), sq_nonneg x₀, sq_nonneg x₁]

theorem blockGcs_errata_eq_zero :
    blockGcs errataBasis (regularFeedbackOp errataAr errataB errataC errataK1) 2 = 0 := by
  refine ContinuousLinearMap.ext fun x_s ↦ Subtype.ext ?_
  have hxs : (x_s : lp (fun _ : ℕ ↦ ℝ) 2) ∈ (criticalSubspace errataBasis 2)ᗮ := by
    rw [← residualSubspace_def]
    exact x_s.property
  have hx0 : (x_s : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := by
    rw [← inner_errataBasis_left]
    exact (Submodule.mem_orthogonal _ _).mp hxs _
      (basis_mem_criticalSubspace errataBasis (N := 2) (i := 0) (by decide))
  have hx1 : (x_s : lp (fun _ : ℕ ↦ ℝ) 2) 1 = 0 := by
    rw [← inner_errataBasis_left]
    exact (Submodule.mem_orthogonal _ _).mp hxs _
      (basis_mem_criticalSubspace errataBasis (N := 2) (i := 1) (by decide))
  have hL : regularFeedbackOp errataAr errataB errataC errataK1
      (x_s : lp (fun _ : ℕ ↦ ℝ) 2) =
      (-(3 / 2 : ℝ)) • (x_s : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [errataFeedbackOp_apply, hx0, hx1]
    simp
  have hmem_orth : regularFeedbackOp errataAr errataB errataC errataK1
      (x_s : lp (fun _ : ℕ ↦ ℝ) 2) ∈ (criticalSubspace errataBasis 2)ᗮ := by
    rw [hL]
    exact (criticalSubspace errataBasis 2)ᗮ.smul_mem _ hxs
  have hproj0 : criticalProj errataBasis 2
      (regularFeedbackOp errataAr errataB errataC errataK1
        (x_s : lp (fun _ : ℕ ↦ ℝ) 2)) = 0 := by
    rw [criticalProj_def, Submodule.starProjection_apply_eq_zero_iff]
    exact fun w hw ↦ (Submodule.mem_orthogonal _ _).mp hmem_orth w hw
  change (blockGcs errataBasis (regularFeedbackOp errataAr errataB errataC errataK1) 2 x_s :
    lp (fun _ : ℕ ↦ ℝ) 2) = 0
  rw [coe_blockGcs_apply, hproj0, neg_zero]

theorem blockGsc_errata_eq_zero :
    blockGsc errataBasis (regularFeedbackOp errataAr errataB errataC errataK1) 2 = 0 := by
  refine ContinuousLinearMap.ext fun x_c ↦ Subtype.ext ?_
  have hproj0 : residualProj errataBasis 2
      (regularFeedbackOp errataAr errataB errataC errataK1
        (x_c : lp (fun _ : ℕ ↦ ℝ) 2)) = 0 := by
    rw [residualProj_eq_id_sub, sub_apply, ContinuousLinearMap.id_apply,
      criticalProj_def, Submodule.starProjection_eq_self_iff.mpr
        (errataFeedbackOp_mem_criticalSubspace x_c), sub_self]
  change (blockGsc errataBasis (regularFeedbackOp errataAr errataB errataC errataK1) 2 x_c :
    lp (fun _ : ℕ ↦ ℝ) 2) = 0
  rw [coe_blockGsc_apply, hproj0, neg_zero]

theorem weightedGammaCS_errata_eq_zero :
    weightedGammaCS (regularFeedbackOp errataAr errataB errataC errataK1)
      isCriticalWeight_errataP = 0 := by
  rw [weightedGammaCS_def, blockGcs_errata_eq_zero, ContinuousLinearMap.comp_zero, norm_zero]

theorem weightedGammaSC_errata_eq_zero :
    weightedGammaSC (regularFeedbackOp errataAr errataB errataC errataK1)
      isCriticalWeight_errataP = 0 := by
  rw [weightedGammaSC_def, blockGsc_errata_eq_zero, ContinuousLinearMap.zero_comp, norm_zero]

theorem residualAntidissip_errata_le :
    residualAntidissip errataBasis (regularFeedbackOp errataAr errataB errataC errataK1) 2 ≤
      (3 / 2 : ℝ) := by
  rw [residualAntidissip_def]
  have hne : {r : ℝ | ∃ x : residualSubspace errataBasis 2, ‖(x : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 ∧
      r = ⟪-(residualProj errataBasis 2 (regularFeedbackOp errataAr errataB errataC errataK1
        (residualProj errataBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2)))),
        (x : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ}.Nonempty :=
    ⟨_, ⟨errataBasis 2, basis_mem_residualSubspace errataBasis le_rfl⟩,
      errataBasis.orthonormal.1 2, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨x, hx1, rfl⟩
  have hxs : (x : lp (fun _ : ℕ ↦ ℝ) 2) ∈ (criticalSubspace errataBasis 2)ᗮ := by
    rw [← residualSubspace_def]
    exact x.property
  have hx0 : (x : lp (fun _ : ℕ ↦ ℝ) 2) 0 = 0 := by
    rw [← inner_errataBasis_left]
    exact (Submodule.mem_orthogonal _ _).mp hxs _
      (basis_mem_criticalSubspace errataBasis (N := 2) (i := 0) (by decide))
  have hx1c : (x : lp (fun _ : ℕ ↦ ℝ) 2) 1 = 0 := by
    rw [← inner_errataBasis_left]
    exact (Submodule.mem_orthogonal _ _).mp hxs _
      (basis_mem_criticalSubspace errataBasis (N := 2) (i := 1) (by decide))
  have hQx : residualProj errataBasis 2 (x : lp (fun _ : ℕ ↦ ℝ) 2) =
      (x : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [residualProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr x.property
  have hLx : regularFeedbackOp errataAr errataB errataC errataK1
      (x : lp (fun _ : ℕ ↦ ℝ) 2) =
      (-(3 / 2 : ℝ)) • (x : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [errataFeedbackOp_apply, hx0, hx1c]
    simp
  have hQLx : residualProj errataBasis 2 ((-(3 / 2 : ℝ)) • (x : lp (fun _ : ℕ ↦ ℝ) 2)) =
      (-(3 / 2 : ℝ)) • (x : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [ContinuousLinearMap.map_smul, hQx]
  rw [hQx, hLx, hQLx, neg_smul, neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hx1, one_pow, mul_one]

theorem residualMargin_errata_pos :
    0 < residualMargin errataBasis errataEigval
      (regularFeedbackOp errataAr errataB errataC errataK1) 1 2 := by
  rw [residualMargin_def, errataEigval_apply]
  have hle := residualAntidissip_errata_le
  norm_num at hle ⊢
  linarith

/-- The feedback `errataK1` uniformly exponentially stabilizes every regular closed-loop evolution
family across all admissible trajectories `d : [0, ∞) → [1, 2]`. -/
theorem errataClosedLoop_uniform_exp_stable :
    ∃ (M ω : ℝ), 1 ≤ M ∧ 0 < ω ∧
      ∀ {d : ℝ → ℝ} {𝒰 : ℝ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2},
        IsAdmissibleTrajectory 1 2 d →
        IsRegularEvolutionFamily d LinearPMap.harmonicMulOp
          (regularFeedbackOp errataAr errataB errataC errataK1) 𝒰 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  have hsg : weightedGammaCS (regularFeedbackOp errataAr errataB errataC errataK1)
        satisfiesCriticalLMI_errata.isCriticalWeight *
      weightedGammaSC (regularFeedbackOp errataAr errataB errataC errataK1)
        satisfiesCriticalLMI_errata.isCriticalWeight <
      (1 / 4 : ℝ) * residualMargin errataBasis errataEigval
        (regularFeedbackOp errataAr errataB errataC errataK1) 1 2 := by
    rw [weightedGammaCS_errata_eq_zero, weightedGammaSC_errata_eq_zero, mul_zero]
    exact mul_pos (by norm_num) residualMargin_errata_pos
  exact explicit_small_gain_criterion errata_isPrincipalOperator_harmonicMulOp errataEigval_mono
    apply_errataBasis (by norm_num) satisfiesCriticalLMI_errata residualMargin_errata_pos hsg

end UniformClosedLoopStabilization

/-! ### Counterexample theorems refuting literal `thm:persistence` and `cor:dynamic-obstruction` -/

section RefutationTheorems

/-- Refutation of the literal statement of Theorem  under
`IsCommonInvisibleSubspace`: there exist a principal operator
`A₀`, bounded operators `Aᵣ`, `B`, `C`, `K₁`, a closed subspace `𝒱` satisfying
`IsCommonInvisibleSubspace`, an initial datum `z₀ ∈ 𝒱 \ {0}`, and frozen
closed-loop/open-loop `C₀`-semigroups `S_cl`, `S_ol` at `d₀ = 1` (yielding regular evolution
families for `d(t) ≡ 1`) such that neither semigroup preserves `𝒱` and the closed-loop
trajectory differs from the open-loop trajectory at `t = 1`. -/
theorem counterexample_literal_persistence :
    ∃ (A₀ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (Aᵣ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (C : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (𝒱 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (K₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (S_cl S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2))
      (z₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      IsPrincipalOperator A₀ ∧
      IsCommonInvisibleSubspace A₀ Aᵣ C 𝒱 ∧
      z₀ ∈ 𝒱 ∧ z₀ ≠ 0 ∧
      S_cl.generator = frozenClosedLoop A₀ Aᵣ B C K₁ 1 ∧
      S_ol.generator = frozenOpenLoop A₀ Aᵣ 1 ∧
      IsRegularEvolutionFamily (fun _ ↦ 1) A₀ (regularFeedbackOp Aᵣ B C K₁)
        (fun t s ↦ S_cl.realOperator (t - s)) ∧
      IsRegularEvolutionFamily (fun _ ↦ 1) A₀ Aᵣ (fun t s ↦ S_ol.realOperator (t - s)) ∧
      ∃ t : ℝ, 0 ≤ t ∧
        S_cl.realOperator t z₀ ∉ 𝒱 ∧
        S_ol.realOperator t z₀ ∉ 𝒱 ∧
        S_cl.realOperator t z₀ ≠ S_ol.realOperator t z₀ := by
  obtain ⟨S_cl, hS_cl, -⟩ :=
    exists_frozenClosedLoop_semigroup errata_isPrincipalOperator_harmonicMulOp errataAr errataB
      errataC errataK1 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨S_ol, hS_ol, -⟩ :=
    exists_frozenOpenLoop_semigroup errata_isPrincipalOperator_harmonicMulOp errataAr
      (by norm_num : (0 : ℝ) < 1)
  refine ⟨LinearPMap.harmonicMulOp, errataAr, errataB, errataC, errataInvisibleSubspace, errataK1,
    S_cl, S_ol, errataInvisibleVec,
    errata_isPrincipalOperator_harmonicMulOp, isCommonInvisibleSubspace_errata,
    errataInvisibleVec_mem_errataInvisibleSubspace, errataInvisibleVec_ne_zero,
    hS_cl, hS_ol, ?_, ?_, 1, zero_le_one,
    errataClosedLoop_not_mem_errataInvisibleSubspace hS_cl,
    errataOpenLoop_not_mem_errataInvisibleSubspace hS_ol,
    errataClosedLoop_ne_errataOpenLoop hS_cl hS_ol⟩
  · exact isRegularEvolutionFamily_of_generator_eq
      ((frozenClosedLoop_def LinearPMap.harmonicMulOp errataAr errataB errataC errataK1 1).symm
        |>.trans hS_cl.symm).symm
  · exact isRegularEvolutionFamily_of_generator_eq
      ((frozenOpenLoop_def LinearPMap.harmonicMulOp errataAr 1).symm.trans hS_ol.symm).symm

/-- Refutation of the literal statement of Corollary  under
`IsCommonInvisibleSubspace`: there exist a principal operator
`A₀`, bounded operators `Aᵣ`, `B`, `C`, a nontrivial closed subspace `𝒱` satisfying
`IsCommonInvisibleSubspace`, `z₀ ∈ 𝒱 \ {0}`, and a frozen open-loop semigroup `S_ol` at
`d₀ = 1 ∈ [1, 2]` failing exponential decay on `z₀`, yet `errataK1` uniformly exponentially
stabilizes every regular closed-loop evolution family across all admissible trajectories
`d : [0, ∞) → [1, 2]`. -/
theorem counterexample_literal_dynamic_obstruction :
    ∃ (A₀ : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (Aᵣ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (C : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (𝒱 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (S_ol : TauCeti.Semigroups.StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℝ) 2))
      (z₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      IsPrincipalOperator A₀ ∧
      IsCommonInvisibleSubspace A₀ Aᵣ C 𝒱 ∧
      𝒱 ≠ ⊥ ∧
      z₀ ∈ 𝒱 ∧ z₀ ≠ 0 ∧
      (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 ∧
      S_ol.generator = frozenOpenLoop A₀ Aᵣ 1 ∧
      (¬ ∃ (M ω : ℝ), 0 < M ∧ 0 < ω ∧
        ∀ t : ℝ, 0 ≤ t → ‖S_ol.realOperator t z₀‖ ≤ M * Real.exp (-ω * t) * ‖z₀‖) ∧
      ∃ (K₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (M ω : ℝ),
        1 ≤ M ∧ 0 < ω ∧
        ∀ (d : ℝ → ℝ) (𝒰 : ℝ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
          IsAdmissibleTrajectory 1 2 d →
          IsRegularEvolutionFamily d A₀ (regularFeedbackOp Aᵣ B C K₁) 𝒰 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖𝒰 t s‖ ≤ M * Real.exp (-ω * (t - s)) := by
  obtain ⟨S_ol, hS_ol, -⟩ :=
    exists_frozenOpenLoop_semigroup errata_isPrincipalOperator_harmonicMulOp errataAr
      (by norm_num : (0 : ℝ) < 1)
  obtain ⟨M, ω, hM, hω, hstab⟩ := errataClosedLoop_uniform_exp_stable
  exact ⟨LinearPMap.harmonicMulOp, errataAr, errataB, errataC, errataInvisibleSubspace, S_ol,
    errataInvisibleVec, errata_isPrincipalOperator_harmonicMulOp, isCommonInvisibleSubspace_errata,
    errataInvisibleSubspace_ne_bot, errataInvisibleVec_mem_errataInvisibleSubspace,
    errataInvisibleVec_ne_zero, ⟨le_rfl, by norm_num⟩, hS_ol, errataOpenLoop_not_exp_decay hS_ol,
    errataK1, M, ω, hM, hω, fun _ _ hd h𝒰 ↦ hstab hd h𝒰⟩

end RefutationTheorems

end Papers.arxiv_2609_03136

end
