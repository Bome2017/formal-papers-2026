module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.PositiveTrace
public import Papers.arxiv_2601_00349.EnergyTree

/-!
# Trace-Class Heredity and Spectral Atoms on the WR Energy Tree

This module formalizes Section 6.1 of James Tian, *Random Frame Decompositions from Weighted
Residual Flows* (`arXiv:2601.00349`), establishing trace-class heredity along the weighted residual
(WR) energy tree and constructing the countable spectral atom decomposition of each branch
dissipated operator `Δ_k(ω)`:

1. **Trace-class predicate and WR tree closure**: `Papers.arxiv_2601_00349.IsTraceClassOp`
   packages membership in the trace-class ideal
   `((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule`, and proves
   via Loewner domination (`0 ≤ S ≤ R₀`) that every WR residual `wrResidual`, dissipated piece
   `wrDissipated`, branch residual `wrBranchResidual`, branch dissipated operator
   `wrBranchDissipated`, and boundary limit `wrLimit` is trace class whenever `R₀` is positive
   and trace class; in particular, `wrBranchDissipated` is compact.
2. **Spectral atoms of dissipated operators**: `Papers.arxiv_2601_00349.wrAtomIndex`,
   `Papers.arxiv_2601_00349.instCountable_wrAtomIndex`,
   `Papers.arxiv_2601_00349.wrEigenvector`, `Papers.arxiv_2601_00349.wrEigenvalue`, and
   `Papers.arxiv_2601_00349.wrAtom` package the countable orthonormal spectral decomposition of
   `wrBranchDissipated R₀ P ω k` (defaulting to `PEmpty` outside the positive trace-class regime),
   giving operator-norm rank-one convergence, scalar quadratic-form Parseval sums against
   `wrScalarDiss`, strong vector expansions, eigenvalue summability and trace identity
   `∑' r, λ_{k,r}(ω) = RCLike.re (Δ_k(ω)).operatorTrace`, and support containment in
   `(wrBranchResidual R₀ P ω (k - 1)).posSqrt.range` and `wrInitialSupport R₀`.
3. **Combined branch atom family**: `Papers.arxiv_2601_00349.wrBranchAtom` indexes the family
   `(k, r) ↦ φ_{k+1, r}(ω)` over `Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω` and places all branch
   atoms inside `wrInitialSupport R₀`.

## Main declarations

* `Papers.arxiv_2601_00349.IsTraceClassOp`, `Papers.arxiv_2601_00349.isTraceClassOp_def`,
  `Papers.arxiv_2601_00349.isTraceClassOp_iff`,
  `Papers.arxiv_2601_00349.isTraceClassOp_wrResidual`,
  `Papers.arxiv_2601_00349.isTraceClassOp_wrDissipated`,
  `Papers.arxiv_2601_00349.isTraceClassOp_wrBranchResidual`,
  `Papers.arxiv_2601_00349.isTraceClassOp_wrBranchDissipated`,
  `Papers.arxiv_2601_00349.isTraceClassOp_wrLimit`,
  `Papers.arxiv_2601_00349.isCompactOperator_wrBranchDissipated`.
* `Papers.arxiv_2601_00349.wrAtomIndex`,
  `Papers.arxiv_2601_00349.instCountable_wrAtomIndex`,
  `Papers.arxiv_2601_00349.wrEigenvector`, `Papers.arxiv_2601_00349.wrEigenvalue`,
  `Papers.arxiv_2601_00349.wrAtom`, `Papers.arxiv_2601_00349.wrAtom_def`,
  `Papers.arxiv_2601_00349.orthonormal_wrEigenvector`,
  `Papers.arxiv_2601_00349.wrEigenvalue_pos`,
  `Papers.arxiv_2601_00349.tendsto_wrEigenvalue_cofinite`,
  `Papers.arxiv_2601_00349.wrBranchDissipated_apply_wrEigenvector`,
  `Papers.arxiv_2601_00349.hasSum_wrBranchDissipated_rankOne`,
  `Papers.arxiv_2601_00349.hasSum_wrAtom_rankOne`,
  `Papers.arxiv_2601_00349.hasSum_norm_inner_wrAtom_sq`,
  `Papers.arxiv_2601_00349.tsum_norm_inner_wrAtom_sq`,
  `Papers.arxiv_2601_00349.hasSum_inner_smul_wrAtom`,
  `Papers.arxiv_2601_00349.summable_wrEigenvalue`,
  `Papers.arxiv_2601_00349.tsum_wrEigenvalue_eq_re_operatorTrace`,
  `Papers.arxiv_2601_00349.wrAtom_mem_range_posSqrt_wrBranchResidual`,
  `Papers.arxiv_2601_00349.wrAtom_mem_wrInitialSupport`.
* `Papers.arxiv_2601_00349.wrBranchAtom`, `Papers.arxiv_2601_00349.wrBranchAtom_def`,
  `Papers.arxiv_2601_00349.wrBranchAtom_mem_wrInitialSupport`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`):
*  (, lines 1158--1170): `IsTraceClassOp`,
  `isTraceClassOp_def`, `isTraceClassOp_iff`, `isTraceClassOp_wrResidual`,
  `isTraceClassOp_wrDissipated`, `isTraceClassOp_wrBranchResidual`,
  `isTraceClassOp_wrBranchDissipated`, `isTraceClassOp_wrLimit`,
  `isCompactOperator_wrBranchDissipated`.
* Section 6.1 (lines 1172--1198): `wrAtomIndex`, `instCountable_wrAtomIndex`, `wrEigenvector`,
  `wrEigenvalue`, `wrAtom`, `wrAtom_def`, `orthonormal_wrEigenvector`, `wrEigenvalue_pos`,
  `tendsto_wrEigenvalue_cofinite`, `wrBranchDissipated_apply_wrEigenvector`,
  `hasSum_wrBranchDissipated_rankOne`, `hasSum_wrAtom_rankOne`, `hasSum_norm_inner_wrAtom_sq`,
  `tsum_norm_inner_wrAtom_sq`, `hasSum_inner_smul_wrAtom`, `summable_wrEigenvalue`,
  `tsum_wrEigenvalue_eq_re_operatorTrace`, `wrAtom_mem_range_posSqrt_wrBranchResidual`,
  `wrAtom_mem_wrInitialSupport`, `wrBranchAtom`, `wrBranchAtom_def`,
  `wrBranchAtom_mem_wrInitialSupport`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00349

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe v

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Trace-class predicate and WR tree closure -/

section TraceClassOp

/-- Trace-class predicate for bounded linear endomorphisms on a complex Hilbert space `H`. -/
@[expose]
def IsTraceClassOp (T : H →L[ℂ] H) : Prop :=
  T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

/-- Definitional unfolding of `Papers.arxiv_2601_00349.IsTraceClassOp`. -/
theorem isTraceClassOp_def (T : H →L[ℂ] H) :
    IsTraceClassOp T =
      (T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :=
  rfl

/-- Characterization of `Papers.arxiv_2601_00349.IsTraceClassOp`. -/
@[simp, grind =]
theorem isTraceClassOp_iff (T : H →L[ℂ] H) :
    IsTraceClassOp T ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  Iff.rfl

end TraceClassOp

section TraceClassTree

variable {m : ℕ}

private lemma wrBranchDissipated_le_init {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (ω : ℕ → Fin m) (k : ℕ) :
    wrBranchDissipated R₀ P ω k ≤ R₀ := by
  cases k with
  | zero =>
    rw [wrBranchDissipated_zero]
    exact hR₀
  | succ k =>
    rw [wrBranchDissipated_succ]
    exact (wrDissipated_le hR₀ hP _ _).trans (wrResidual_le_init hR₀ hP _)

/-- Every WR residual operator `wrResidual R₀ P w` is trace class whenever `0 ≤ R₀`, each `P j` is
a star projection, and `R₀` is trace class. -/
theorem isTraceClassOp_wrResidual {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (w : List (Fin m)) : IsTraceClassOp (wrResidual R₀ P w) := by
  rw [isTraceClassOp_iff] at hTr ⊢
  exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
    (wrResidual_nonneg hR₀ hP w) (wrResidual_le_init hR₀ hP w) hTr

/-- Every edge dissipated operator `wrDissipated R₀ P w j` is trace class whenever `0 ≤ R₀`, each
`P j` is a star projection, and `R₀` is trace class. -/
theorem isTraceClassOp_wrDissipated {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (w : List (Fin m)) (j : Fin m) : IsTraceClassOp (wrDissipated R₀ P w j) := by
  rw [isTraceClassOp_iff] at hTr ⊢
  exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
    (wrDissipated_nonneg R₀ w (hP j))
    ((wrDissipated_le hR₀ hP w j).trans (wrResidual_le_init hR₀ hP w)) hTr

/-- Every branch residual operator `wrBranchResidual R₀ P ω n` is trace class whenever `0 ≤ R₀`,
each `P j` is a star projection, and `R₀` is trace class. -/
theorem isTraceClassOp_wrBranchResidual {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (ω : ℕ → Fin m) (n : ℕ) : IsTraceClassOp (wrBranchResidual R₀ P ω n) := by
  rw [wrBranchResidual_def]
  exact isTraceClassOp_wrResidual hR₀ hP hTr _

/-- Every branch dissipated operator `wrBranchDissipated R₀ P ω k` is trace class whenever `0 ≤ R₀`,
each `P j` is a star projection, and `R₀` is trace class. -/
theorem isTraceClassOp_wrBranchDissipated {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (ω : ℕ → Fin m) (k : ℕ) : IsTraceClassOp (wrBranchDissipated R₀ P ω k) := by
  rw [isTraceClassOp_iff] at hTr ⊢
  exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
    (wrBranchDissipated_nonneg hP ω k) (wrBranchDissipated_le_init hR₀ hP ω k) hTr

/-- The boundary residual operator `wrLimit R₀ P ω` is trace class whenever `0 ≤ R₀`, each `P j`
is a star projection, and `R₀` is trace class. -/
theorem isTraceClassOp_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (ω : ℕ → Fin m) : IsTraceClassOp (wrLimit R₀ P ω) := by
  rw [isTraceClassOp_iff] at hTr ⊢
  exact ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
    (wrLimit_nonneg hR₀ hP ω) (wrLimit_le_init hR₀ hP ω) hTr

/-- Every branch dissipated operator `wrBranchDissipated R₀ P ω k` is compact whenever `0 ≤ R₀`,
each `P j` is a star projection, and `R₀` is trace class. -/
theorem isCompactOperator_wrBranchDissipated {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (ω : ℕ → Fin m) (k : ℕ) : IsCompactOperator (wrBranchDissipated R₀ P ω k) := by
  rw [isTraceClassOp_iff] at hTr
  exact ContinuousLinearMap.isCompactOperator_of_nonneg_of_le_traceClass
    (wrBranchDissipated_nonneg hP ω k) (wrBranchDissipated_le_init hR₀ hP ω k) hTr

end TraceClassTree

/-! ### 2. Spectral atoms of the dissipated operators -/

section SpectralAtoms

variable {m : ℕ}

private lemma exists_wrBranchDissipated_spectral
    {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    ∃ (ι : Type v) (u : ι → H) (ev : ι → ℝ),
      Countable ι ∧
      Orthonormal ℂ u ∧
      (∀ r, 0 < ev r) ∧
      Tendsto ev cofinite (𝓝 0) ∧
      (∀ r, wrBranchDissipated R₀ P ω k (u r) = (ev r : ℂ) • u r) ∧
      (∀ r, u r ∈ LinearMap.range (wrBranchDissipated R₀ P ω k : H →ₗ[ℂ] H)) ∧
      HasSum (fun r ↦ (ev r : ℂ) • InnerProductSpace.rankOne ℂ (u r) (u r))
        (wrBranchDissipated R₀ P ω k) ∧
      (∀ x, HasSum (fun r ↦ ‖⟪x, (√(ev r) : ℂ) • u r⟫_ℂ‖ ^ 2)
        (RCLike.re ⟪x, wrBranchDissipated R₀ P ω k x⟫_ℂ)) ∧
      (∀ x, HasSum (fun r ↦ ⟪(√(ev r) : ℂ) • u r, x⟫_ℂ • ((√(ev r) : ℂ) • u r))
        (wrBranchDissipated R₀ P ω k x)) :=
  ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg
    (wrBranchDissipated_nonneg h.2.1 ω k)
    (isCompactOperator_wrBranchDissipated h.1 h.2.1 h.2.2 ω k)

private noncomputable def wrSpecIdx {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) : Type v :=
  (exists_wrBranchDissipated_spectral h k ω).choose

private noncomputable def wrSpecVec {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) : wrSpecIdx h k ω → H :=
  (exists_wrBranchDissipated_spectral h k ω).choose_spec.choose

private noncomputable def wrSpecVal {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) : wrSpecIdx h k ω → ℝ :=
  (exists_wrBranchDissipated_spectral h k ω).choose_spec.choose_spec.choose

private lemma wrSpec_props {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    Countable (wrSpecIdx h k ω) ∧
      Orthonormal ℂ (wrSpecVec h k ω) ∧
      (∀ r, 0 < wrSpecVal h k ω r) ∧
      Tendsto (wrSpecVal h k ω) cofinite (𝓝 0) ∧
      (∀ r, wrBranchDissipated R₀ P ω k (wrSpecVec h k ω r) =
        (wrSpecVal h k ω r : ℂ) • wrSpecVec h k ω r) ∧
      (∀ r, wrSpecVec h k ω r ∈
        LinearMap.range (wrBranchDissipated R₀ P ω k : H →ₗ[ℂ] H)) ∧
      HasSum (fun r ↦ (wrSpecVal h k ω r : ℂ) •
        InnerProductSpace.rankOne ℂ (wrSpecVec h k ω r) (wrSpecVec h k ω r))
        (wrBranchDissipated R₀ P ω k) ∧
      (∀ x, HasSum (fun r ↦ ‖⟪x, (√(wrSpecVal h k ω r) : ℂ) • wrSpecVec h k ω r⟫_ℂ‖ ^ 2)
        (RCLike.re ⟪x, wrBranchDissipated R₀ P ω k x⟫_ℂ)) ∧
      (∀ x, HasSum (fun r ↦ ⟪(√(wrSpecVal h k ω r) : ℂ) • wrSpecVec h k ω r, x⟫_ℂ •
        ((√(wrSpecVal h k ω r) : ℂ) • wrSpecVec h k ω r))
        (wrBranchDissipated R₀ P ω k x)) :=
  (exists_wrBranchDissipated_spectral h k ω).choose_spec.choose_spec.choose_spec

/-- Countable index type `ℛ_k(ω)` for the strictly positive spectral atoms of
`wrBranchDissipated R₀ P ω k` (defaulting to `PEmpty` outside the positive trace-class regime). -/
noncomputable def wrAtomIndex (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (k : ℕ) (ω : ℕ → Fin m) : Type v := by
  classical
  exact if h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ then
    wrSpecIdx h k ω
  else PEmpty.{v + 1}

private noncomputable def wrAtomEquiv {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    wrAtomIndex R₀ P k ω ≃ wrSpecIdx h k ω :=
  Equiv.cast (by
    classical
    rw [wrAtomIndex]
    exact dite_eq_left h)

/-- Unconditional countability of the spectral atom index type `wrAtomIndex R₀ P k ω`. -/
instance instCountable_wrAtomIndex (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (k : ℕ) (ω : ℕ → Fin m) : Countable (wrAtomIndex R₀ P k ω) := by
  classical
  by_cases h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀
  · exact (wrAtomEquiv h k ω).countable_iff.mpr (wrSpec_props h k ω).1
  · have heq : wrAtomIndex R₀ P k ω = PEmpty.{v + 1} := by
      rw [wrAtomIndex]
      exact dite_eq_right h
    exact (Equiv.cast heq).countable_iff.mpr inferInstance

/-- Orthonormal spectral eigenvectors `u_{k,r}(ω)` of `wrBranchDissipated R₀ P ω k`
(defaulting to `0` outside the positive trace-class regime). -/
noncomputable def wrEigenvector (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (k : ℕ) (ω : ℕ → Fin m) : wrAtomIndex R₀ P k ω → H := by
  classical
  exact fun r ↦
    if h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ then
      wrSpecVec h k ω (wrAtomEquiv h k ω r)
    else 0

/-- Positive spectral eigenvalues `λ_{k,r}(ω)` of `wrBranchDissipated R₀ P ω k`
(defaulting to `0` outside the positive trace-class regime). -/
noncomputable def wrEigenvalue (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (k : ℕ) (ω : ℕ → Fin m) : wrAtomIndex R₀ P k ω → ℝ := by
  classical
  exact fun r ↦
    if h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ then
      wrSpecVal h k ω (wrAtomEquiv h k ω r)
    else 0

/-- Spectral rank-one atom `φ_{k,r}(ω) := λ_{k,r}(ω)^{1/2} u_{k,r}(ω)` of
`wrBranchDissipated R₀ P ω k`. -/
@[expose]
noncomputable def wrAtom (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (k : ℕ) (ω : ℕ → Fin m) (r : wrAtomIndex R₀ P k ω) : H :=
  (√(wrEigenvalue R₀ P k ω r) : ℂ) • wrEigenvector R₀ P k ω r

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrAtom`. -/
theorem wrAtom_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (k : ℕ) (ω : ℕ → Fin m) (r : wrAtomIndex R₀ P k ω) :
    wrAtom R₀ P k ω r = (√(wrEigenvalue R₀ P k ω r) : ℂ) • wrEigenvector R₀ P k ω r :=
  rfl

private lemma wrEigenvector_eq_comp {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    wrEigenvector R₀ P k ω = wrSpecVec h k ω ∘ wrAtomEquiv h k ω := by
  classical
  ext r
  rw [wrEigenvector, dite_eq_left h]
  rfl

private lemma wrEigenvalue_eq_comp {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    wrEigenvalue R₀ P k ω = wrSpecVal h k ω ∘ wrAtomEquiv h k ω := by
  classical
  ext r
  rw [wrEigenvalue, dite_eq_left h]
  rfl

/-- Orthonormality of the spectral eigenvectors `wrEigenvector R₀ P k ω`. -/
theorem orthonormal_wrEigenvector {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) : Orthonormal ℂ (wrEigenvector R₀ P k ω) := by
  have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
  rw [wrEigenvector_eq_comp h k ω]
  exact (wrSpec_props h k ω).2.1.comp _ (wrAtomEquiv h k ω).injective

/-- Positivity of every spectral eigenvalue `wrEigenvalue R₀ P k ω r`. -/
theorem wrEigenvalue_pos {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) : ∀ r, 0 < wrEigenvalue R₀ P k ω r := by
  have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
  rw [wrEigenvalue_eq_comp h k ω]
  exact fun r ↦ (wrSpec_props h k ω).2.2.1 (wrAtomEquiv h k ω r)

/-- The spectral eigenvalues `wrEigenvalue R₀ P k ω` tend to `0` along `Filter.cofinite`. -/
theorem tendsto_wrEigenvalue_cofinite {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    Tendsto (wrEigenvalue R₀ P k ω) cofinite (𝓝 0) := by
  have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
  rw [wrEigenvalue_eq_comp h k ω]
  exact (wrSpec_props h k ω).2.2.2.1.comp (wrAtomEquiv h k ω).injective.tendsto_cofinite

/-- Eigenvector equation `wrBranchDissipated R₀ P ω k (u_{k,r}(ω)) = λ_{k,r}(ω) • u_{k,r}(ω)`. -/
theorem wrBranchDissipated_apply_wrEigenvector {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) (r : wrAtomIndex R₀ P k ω) :
    wrBranchDissipated R₀ P ω k (wrEigenvector R₀ P k ω r) =
      (wrEigenvalue R₀ P k ω r : ℂ) • wrEigenvector R₀ P k ω r := by
  have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
  rw [wrEigenvector_eq_comp h k ω, wrEigenvalue_eq_comp h k ω]
  exact (wrSpec_props h k ω).2.2.2.2.1 (wrAtomEquiv h k ω r)

/-- Operator-norm rank-one spectral expansion of `wrBranchDissipated R₀ P ω k` in terms of
eigenvectors and eigenvalues. -/
theorem hasSum_wrBranchDissipated_rankOne {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    HasSum (fun r ↦ (wrEigenvalue R₀ P k ω r : ℂ) •
      InnerProductSpace.rankOne ℂ (wrEigenvector R₀ P k ω r) (wrEigenvector R₀ P k ω r))
      (wrBranchDissipated R₀ P ω k) := by
  have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
  have hsum := ((wrAtomEquiv h k ω).hasSum_iff (f := fun i ↦
    (wrSpecVal h k ω i : ℂ) •
      InnerProductSpace.rankOne ℂ (wrSpecVec h k ω i) (wrSpecVec h k ω i))).mpr
    (wrSpec_props h k ω).2.2.2.2.2.2.1
  refine hsum.congr_fun fun r ↦ ?_
  simp only [wrEigenvector_eq_comp h k ω, wrEigenvalue_eq_comp h k ω, Function.comp_apply]

/-- Operator-norm rank-one atomic expansion `Δ_k(ω) = ∑' r, |φ_{k,r}(ω)⟩⟨φ_{k,r}(ω)|`. -/
theorem hasSum_wrAtom_rankOne {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    HasSum (fun r ↦ InnerProductSpace.rankOne ℂ (wrAtom R₀ P k ω r) (wrAtom R₀ P k ω r))
      (wrBranchDissipated R₀ P ω k) := by
  refine (hasSum_wrBranchDissipated_rankOne hR₀ hP hTr k ω).congr_fun fun r ↦ ?_
  ext x
  simp only [wrAtom_def, smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
    Complex.conj_ofReal, smul_smul]
  have hsq : (√(wrEigenvalue R₀ P k ω r) : ℂ) * (√(wrEigenvalue R₀ P k ω r) : ℂ) =
      (wrEigenvalue R₀ P k ω r : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (wrEigenvalue_pos hR₀ hP hTr k ω r).le
  rw [mul_right_comm _ ⟪_, x⟫_ℂ _, hsq, mul_comm (wrEigenvalue R₀ P k ω r : ℂ)]

/-- Quadratic-form spectral atom identity `HasSum (fun r ↦ ‖⟪x, φ_{k,r}(ω)⟫‖²) (A_k(ω))`. -/
theorem hasSum_norm_inner_wrAtom_sq {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    ∀ x, HasSum (fun r ↦ ‖⟪x, wrAtom R₀ P k ω r⟫_ℂ‖ ^ 2) (wrScalarDiss R₀ P x ω k) := by
  intro x
  have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
  rw [wrScalarDiss_def]
  have hsum := ((wrAtomEquiv h k ω).hasSum_iff (f := fun i ↦
    ‖⟪x, (√(wrSpecVal h k ω i) : ℂ) • wrSpecVec h k ω i⟫_ℂ‖ ^ 2)).mpr
    ((wrSpec_props h k ω).2.2.2.2.2.2.2.1 x)
  refine hsum.congr_fun fun r ↦ ?_
  simp only [wrAtom_def, wrEigenvector_eq_comp h k ω, wrEigenvalue_eq_comp h k ω,
    Function.comp_apply]

/-- Series identity `∑' r, ‖⟪x, φ_{k,r}(ω)⟫‖² = wrScalarDiss R₀ P x ω k`. -/
theorem tsum_norm_inner_wrAtom_sq {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    ∀ x, ∑' r, ‖⟪x, wrAtom R₀ P k ω r⟫_ℂ‖ ^ 2 = wrScalarDiss R₀ P x ω k :=
  fun x ↦ (hasSum_norm_inner_wrAtom_sq hR₀ hP hTr k ω x).tsum_eq

/-- Vector spectral atom expansion `Δ_k(ω) x = ∑' r, ⟪φ_{k,r}(ω), x⟫ • φ_{k,r}(ω)`. -/
theorem hasSum_inner_smul_wrAtom {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    ∀ x, HasSum (fun r ↦ ⟪wrAtom R₀ P k ω r, x⟫_ℂ • wrAtom R₀ P k ω r)
      (wrBranchDissipated R₀ P ω k x) := by
  intro x
  have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
  have hsum := ((wrAtomEquiv h k ω).hasSum_iff (f := fun i ↦
    ⟪(√(wrSpecVal h k ω i) : ℂ) • wrSpecVec h k ω i, x⟫_ℂ •
      ((√(wrSpecVal h k ω i) : ℂ) • wrSpecVec h k ω i))).mpr
    ((wrSpec_props h k ω).2.2.2.2.2.2.2.2 x)
  refine hsum.congr_fun fun r ↦ ?_
  simp only [wrAtom_def, wrEigenvector_eq_comp h k ω, wrEigenvalue_eq_comp h k ω,
    Function.comp_apply]

/-- Summability of the spectral eigenvalues `wrEigenvalue R₀ P k ω`. -/
theorem summable_wrEigenvalue {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) : Summable (wrEigenvalue R₀ P k ω) :=
  ContinuousLinearMap.summable_eigenvalues_of_hasSum_rankOne
    (orthonormal_wrEigenvector hR₀ hP hTr k ω)
    (hasSum_wrBranchDissipated_rankOne hR₀ hP hTr k ω)
    ((isTraceClassOp_iff _).mp (isTraceClassOp_wrBranchDissipated hR₀ hP hTr ω k))

/-- Exact trace equality `∑' r, λ_{k,r}(ω) = RCLike.re (Δ_k(ω)).operatorTrace`. -/
theorem tsum_wrEigenvalue_eq_re_operatorTrace {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) :
    ∑' r, wrEigenvalue R₀ P k ω r =
      RCLike.re (wrBranchDissipated R₀ P ω k).operatorTrace :=
  ContinuousLinearMap.tsum_eigenvalues_eq_re_operatorTrace_of_hasSum_rankOne
    (orthonormal_wrEigenvector hR₀ hP hTr k ω)
    (hasSum_wrBranchDissipated_rankOne hR₀ hP hTr k ω)
    ((isTraceClassOp_iff _).mp (isTraceClassOp_wrBranchDissipated hR₀ hP hTr ω k))

/-- For `k ≥ 1`, every spectral atom `φ_{k,r}(ω)` lies in the range of
`(wrBranchResidual R₀ P ω (k - 1)).posSqrt`. -/
theorem wrAtom_mem_range_posSqrt_wrBranchResidual {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (hk : 1 ≤ k) (ω : ℕ → Fin m) (r : wrAtomIndex R₀ P k ω) :
    wrAtom R₀ P k ω r ∈ (wrBranchResidual R₀ P ω (k - 1)).posSqrt.range := by
  cases k with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h : 0 ≤ R₀ ∧ (∀ j, IsStarProjection (P j)) ∧ IsTraceClassOp R₀ := ⟨hR₀, hP, hTr⟩
    obtain ⟨z, hz⟩ := (wrSpec_props h (n + 1) ω).2.2.2.2.2.1 (wrAtomEquiv h (n + 1) ω r)
    have hu_mem : wrEigenvector R₀ P (n + 1) ω r ∈
        (wrBranchResidual R₀ P ω n).posSqrt.range := by
      rw [wrEigenvector_eq_comp h (n + 1) ω, Function.comp_apply, ← hz,
        wrBranchDissipated_succ, wrDissipated_def, ← wrBranchResidual_def]
      exact ⟨P (ω n) ((wrBranchResidual R₀ P ω n).posSqrt z), rfl⟩
    rw [wrAtom_def]
    exact Submodule.smul_mem _ _ hu_mem

/-- Every spectral atom `φ_{k,r}(ω)` lies in the initial support subspace `wrInitialSupport R₀`
(at `k = 0`, `wrAtomIndex R₀ P 0 ω` is empty). -/
theorem wrAtom_mem_wrInitialSupport {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (k : ℕ) (ω : ℕ → Fin m) (r : wrAtomIndex R₀ P k ω) :
    wrAtom R₀ P k ω r ∈ wrInitialSupport R₀ := by
  cases k with
  | zero =>
    exfalso
    have heq := wrBranchDissipated_apply_wrEigenvector hR₀ hP hTr 0 ω r
    rw [wrBranchDissipated_zero, zero_apply] at heq
    have hnorm := congrArg norm heq.symm
    have horth := (orthonormal_wrEigenvector hR₀ hP hTr 0 ω).1 r
    have hpos := wrEigenvalue_pos hR₀ hP hTr 0 ω r
    rw [norm_smul, horth, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      norm_zero] at hnorm
    exact hpos.ne' hnorm
  | succ n =>
    obtain ⟨y, hy⟩ :=
      wrAtom_mem_range_posSqrt_wrBranchResidual hR₀ hP hTr (n + 1) (Nat.le_add_left 1 n) ω r
    simp only [Nat.add_sub_cancel] at hy
    rw [← hy, wrBranchResidual_def]
    exact wrResidual_posSqrt_apply_mem_wrInitialSupport hR₀ hP (ProbabilityTheory.prefixList n ω) y

end SpectralAtoms

/-! ### 3. Combined branch atom family -/

section BranchAtoms

variable {m : ℕ}

/-- Combined countable branch atom family `(k, r) ↦ φ_{k+1, r}(ω)` along an infinite branch `ω`. -/
@[expose]
noncomputable def wrBranchAtom (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) : H :=
  wrAtom R₀ P (p.1 + 1) ω p.2

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrBranchAtom`. -/
theorem wrBranchAtom_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (ω : ℕ → Fin m) (p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) :
    wrBranchAtom R₀ P ω p = wrAtom R₀ P (p.1 + 1) ω p.2 :=
  rfl

/-- Every combined branch atom `wrBranchAtom R₀ P ω p` lies in `wrInitialSupport R₀`. -/
theorem wrBranchAtom_mem_wrInitialSupport {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (hTr : IsTraceClassOp R₀)
    (ω : ℕ → Fin m) (p : Σ k : ℕ, wrAtomIndex R₀ P (k + 1) ω) :
    wrBranchAtom R₀ P ω p ∈ wrInitialSupport R₀ :=
  wrAtom_mem_wrInitialSupport hR₀ hP hTr (p.1 + 1) ω p.2

end BranchAtoms

end Papers.arxiv_2601_00349
