module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan, "On feasibility problems
   with spectral constraints", arXiv:2607.09254, https://arxiv.org/abs/2607.09254. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.VonNeumannTrace

/-!
# Spectral Sets, von Neumann's Trace Inequality, and the Spectral Projection Identity

Formalizes the problem setup and spectral projection theory for real rectangular matrices under
singular-value constraints inside `namespace Papers.arxiv_2607_09254`:

1. **Ordered nonnegative cone, sorting, and admissible spectral sets**: `orderedNonnegCone r`
   (polyhedrality, closedness, convexity, completeness, nonemptiness), descending tuple sorting
   `sortDesc`, permutation invariance `IsPermInvariantOnNonneg`, admissible spectral sets
   `IsAdmissibleSpectralSet`, and Euclidean vector projection `specProj`.
2. **Singular value vector and spectral matrix sets**: `sigmaVec` (Parseval–Frobenius norm
   identity, bilateral orthogonal invariance, `1`-Lipschitz continuity) and
   `spectralMatrixSet m n S`.
3. **von Neumann's trace inequality and simultaneous SVD**: `vonNeumann_trace_ineq`,
   `trace_transpose_mul_le_sigmaVec`, `HasSimultaneousFullSVD`, `HasSimultaneousThinSVD`, and
   `vonNeumann_trace_eq_iff_simultaneous_svd`.
4. **Spectral projection identity, minimizer characterization, and uniqueness**:
   `spectralMatrixProj`, `spectralProjectionIdentity`, `spectralProj_minimizer_iff`,
   `spectralProj_strict_suboptimal_of_not_simultaneous_svd`, `spectralProj_unique_spectrum`,
   `spectralProj_unique_matrix_of_strictAnti_pos`, and Footnote 1 non-uniqueness counterexample
   `footnote1_counterexample_zero_singular_value`.

## Main declarations

* `orderedNonnegCone`, `isConvexPolyhedron_orderedNonnegCone`, `isClosed_orderedNonnegCone`,
  `convex_orderedNonnegCone`, `isComplete_orderedNonnegCone`, `orderedNonnegCone_nonempty`.
* `sortDesc`, `sortDesc_antitone`, `sortDesc_nonneg`, `sortDesc_eq_self_of_antitone`,
  `sortDesc_comp_perm`, `IsPermInvariantOnNonneg`, `IsAdmissibleSpectralSet`,
  `isAdmissibleSpectralSet_iff`, `specProj`, `specProj_mem`, `norm_sub_specProj_eq_iInf`,
  `inner_specProj_le_zero`, `eq_specProj_iff`, `specProj_eq_self`, `specProj_idem`,
  `lipschitzWith_one_specProj`.
* `sigmaVec`, `sigmaVec_mem_orderedNonnegCone`, `norm_sigmaVec_sq_eq_frobenius_sq`,
  `norm_sigmaVec_eq_frobenius`, `sigmaVec_orthogonal_equiv`, `frobenius_norm_orthogonal_equiv`,
  `lipschitzWith_one_sigmaVec`, `spectralMatrixSet`, `spectralMatrixSet_orthogonal_invariant`,
  `isClosed_spectralMatrixSet`, `spectralMatrixSet_nonempty`.
* `vonNeumann_trace_ineq`, `trace_transpose_mul_le_sigmaVec`, `HasSimultaneousFullSVD`,
  `HasSimultaneousThinSVD`, `hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD`,
  `vonNeumann_trace_eq_iff_simultaneous_svd`, `vonNeumann_trace_eq_iff_simultaneous_thin_svd`,
  `half_frobenius_norm_sub_sq_eq`, `half_sigmaVec_norm_sub_sq_le_frobenius`,
  `half_sigmaVec_norm_sub_sq_eq_iff`, `spectralMatrixProj`, `spectralProjectionIdentity`,
  `spectralMatrixProj_mem`, `sigmaVec_spectralMatrixProj`, `norm_sub_spectralMatrixProj_le`,
  `spectralMatrixProj_eq_self`, `spectralMatrixProj_idem`, `spectralProj_minimizer_iff`,
  `spectralProj_strict_suboptimal_of_not_simultaneous_svd`, `spectralProj_unique_spectrum`,
  `spectralProj_unique_matrix_of_strictAnti_pos`,
  `footnote1_counterexample_zero_singular_value`, `exists_admissibleSpectralSet_fin_two`,
  `exists_spectralMatrixProj_witness_fin_two`.

## Source correspondence

Anchored to `paper.tex`, Section 2:
* Subsection 2.1–2.2: `orderedNonnegCone`, `sortDesc`,
  `IsPermInvariantOnNonneg`, `IsAdmissibleSpectralSet`, `specProj`, `sigmaVec`,
  `spectralMatrixSet`, `spectralMatrixSet_orthogonal_invariant`.
* Theorem 1: `vonNeumann_trace_ineq`,
  `trace_transpose_mul_le_sigmaVec`, `HasSimultaneousFullSVD`, `HasSimultaneousThinSVD`,
  `vonNeumann_trace_eq_iff_simultaneous_svd`.
* Theorem 2: `spectralMatrixProj`,
  `spectralProjectionIdentity`.
* Remark 3, Method summary, and Footnote 1: `spectralProj_minimizer_iff`,
  `spectralProj_strict_suboptimal_of_not_simultaneous_svd`, `spectralProj_unique_spectrum`,
  `spectralProj_unique_matrix_of_strictAnti_pos`, `footnote1_counterexample_zero_singular_value`.

## Formalization Notes

* Footnote 1 of `paper.tex` states that matrix uniqueness of the
  spectral projection holds whenever the singular values of `A` are distinct. When `r = min m n`
  is positive, `σ_{r-1}(A) = 0` can occur with distinct singular values and positive projected
  smallest singular value, yielding distinct minimizers
  (`footnote1_counterexample_zero_singular_value`). Adding strict positivity `∀ i, 0 < σ_i(A)`
  restores uniqueness (`spectralProj_unique_matrix_of_strictAnti_pos`).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_09254

/-! ### 1. Ordered Nonnegative Cone, Sorting, Admissible Sets, and Vector Projection -/

section OrderedConeAndSorting

/-- The ordered nonnegative cone in `EuclideanSpace ℝ (Fin r)`: vectors `s` with nonnegative
coordinates arranged in nonincreasing order `s 0 ≥ s 1 ≥ ⋯ ≥ s (r - 1) ≥ 0`. -/
@[expose, nolint defsWithUnderscore]
def orderedNonnegCone (r : ℕ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {s | (∀ i, 0 ≤ s i) ∧ Antitone s.ofLp}

@[simp, grind =]
theorem mem_orderedNonnegCone_iff {r : ℕ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ orderedNonnegCone r ↔ (∀ i, 0 ≤ s i) ∧ Antitone s.ofLp := Iff.rfl

private noncomputable def orderedNonnegConeIneq (r : ℕ) :
    Fin r ⊕ {p : Fin r × Fin r // p.1 ≤ p.2} → (EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ)
  | Sum.inl i => (-EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).toContinuousAffineMap
  | Sum.inr p =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) p.1.2 -
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) p.1.1).toContinuousAffineMap

/-- The ordered nonnegative cone `orderedNonnegCone r` is a convex polyhedron. -/
theorem isConvexPolyhedron_orderedNonnegCone (r : ℕ) :
    TauCeti.IsConvexPolyhedron (orderedNonnegCone r) := by
  have hset : orderedNonnegCone r = {s | ∀ idx, orderedNonnegConeIneq r idx s ≤ 0} := by
    ext s; rw [mem_orderedNonnegCone_iff, Set.mem_ofPred_eq, Sum.forall]
    exact and_congr (forall_congr' fun i ↦ by simp [orderedNonnegConeIneq])
      ⟨fun h ⟨⟨i, j⟩, hij⟩ ↦ by simpa [orderedNonnegConeIneq] using h hij,
       fun h i j hij ↦ by simpa [orderedNonnegConeIneq] using h ⟨⟨i, j⟩, hij⟩⟩
  rw [hset]; exact TauCeti.isConvexPolyhedron_setOf_forall (orderedNonnegConeIneq r)

/-- The ordered nonnegative cone `orderedNonnegCone r` is closed in `EuclideanSpace ℝ (Fin r)`. -/
theorem isClosed_orderedNonnegCone (r : ℕ) : IsClosed (orderedNonnegCone r) :=
  (isConvexPolyhedron_orderedNonnegCone r).isClosed

/-- The ordered nonnegative cone `orderedNonnegCone r` is convex. -/
theorem convex_orderedNonnegCone (r : ℕ) : Convex ℝ (orderedNonnegCone r) :=
  (isConvexPolyhedron_orderedNonnegCone r).convex

/-- The ordered nonnegative cone `orderedNonnegCone r` is complete. -/
theorem isComplete_orderedNonnegCone (r : ℕ) : IsComplete (orderedNonnegCone r) :=
  (isClosed_orderedNonnegCone r).isComplete

/-- The ordered nonnegative cone `orderedNonnegCone r` is nonempty, containing `0`. -/
theorem orderedNonnegCone_nonempty (r : ℕ) : (orderedNonnegCone r).Nonempty :=
  ⟨0, fun _ ↦ le_rfl, antitone_const⟩

/-- Sort a finite real tuple `s : Fin r → ℝ` in descending (nonincreasing) order. -/
@[nolint defsWithUnderscore]
noncomputable def sortDesc {r : ℕ} (s : Fin r → ℝ) : Fin r → ℝ := s ∘ Tuple.sortDesc s

@[simp, grind =]
theorem sortDesc_apply {r : ℕ} (s : Fin r → ℝ) (i : Fin r) :
    sortDesc s i = s (Tuple.sortDesc s i) := by rfl

/-- `sortDesc s` is antitone (nonincreasing). -/
theorem sortDesc_antitone {r : ℕ} (s : Fin r → ℝ) : Antitone (sortDesc s) :=
  Tuple.antitone_sortDesc s

/-- `sortDesc s` preserves entrywise nonnegativity. -/
theorem sortDesc_nonneg {r : ℕ} {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) (i : Fin r) :
    0 ≤ sortDesc s i := hs (Tuple.sortDesc s i)

/-- Sorting an already antitone tuple in descending order leaves it unchanged. -/
theorem sortDesc_eq_self_of_antitone {r : ℕ} {s : Fin r → ℝ} (hs : Antitone s) : sortDesc s = s :=
  Tuple.unique_antitone (Tuple.antitone_sortDesc s)
    (show Antitone (s ∘ ⇑(Equiv.refl (Fin r))) from by simpa using hs)

/-- Permuting the entries of `s` does not change `sortDesc s`. -/
theorem sortDesc_comp_perm {r : ℕ} (s : Fin r → ℝ) (σ : Equiv.Perm (Fin r)) :
    sortDesc (s ∘ σ) = sortDesc s := Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- For any nonnegative `s : Fin r → ℝ`, `WithLp.toLp 2 (sortDesc s)` lies in
`orderedNonnegCone r`. -/
theorem toLp_sortDesc_mem_orderedNonnegCone {r : ℕ} {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) :
    WithLp.toLp 2 (sortDesc s) ∈ orderedNonnegCone r := ⟨sortDesc_nonneg hs, sortDesc_antitone s⟩

/-- A subset `S` of `EuclideanSpace ℝ (Fin r)` is permutation invariant on the nonnegative orthant
if for every nonnegative `s : Fin r → ℝ` and every permutation `σ`, the sorted vector of `s` lies in
`S` if and only if the sorted vector of `s ∘ σ` lies in `S`. -/
@[nolint defsWithUnderscore]
def IsPermInvariantOnNonneg {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) : Prop :=
  ∀ (s : Fin r → ℝ) (σ : Equiv.Perm (Fin r)), (∀ i, 0 ≤ s i) →
    (WithLp.toLp 2 (sortDesc s) ∈ S ↔ WithLp.toLp 2 (sortDesc (s ∘ σ)) ∈ S)

/-- Every subset `S` of `EuclideanSpace ℝ (Fin r)` is automatically permutation invariant on the
nonnegative orthant after sorting. -/
theorem isPermInvariantOnNonneg_univ {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) :
    IsPermInvariantOnNonneg S := fun s σ _ ↦ by rw [sortDesc_comp_perm s σ]

/-- A spectral constraint set `S ⊆ EuclideanSpace ℝ (Fin r)` is admissible if it is closed,
convex, contained in `orderedNonnegCone r`, and permutation invariant on the nonnegative orthant. -/
@[expose, nolint defsWithUnderscore]
def IsAdmissibleSpectralSet {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) : Prop :=
  IsClosed S ∧ Convex ℝ S ∧ S ⊆ orderedNonnegCone r ∧ IsPermInvariantOnNonneg S

theorem isAdmissibleSpectralSet_iff {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) :
    IsAdmissibleSpectralSet S ↔ IsClosed S ∧ Convex ℝ S ∧ S ⊆ orderedNonnegCone r :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2, isPermInvariantOnNonneg_univ S⟩⟩

/-- Euclidean projection onto a nonempty admissible spectral set `S ⊆ EuclideanSpace ℝ (Fin r)`. -/
@[nolint defsWithUnderscore]
noncomputable def specProj {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
  GameTheory.hilbertProjection S hne hS.1.isComplete hS.2.1

/-- Definitional expansion of `specProj`. -/
theorem specProj_def {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (z : EuclideanSpace ℝ (Fin r)) :
    specProj S hne hS z = GameTheory.hilbertProjection S hne hS.1.isComplete hS.2.1 z := by rfl

/-- The spectral vector projection `specProj S hne hS z` belongs to `S`. -/
theorem specProj_mem {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (z : EuclideanSpace ℝ (Fin r)) :
    specProj S hne hS z ∈ S := GameTheory.hilbertProjection_mem S hne hS.1.isComplete hS.2.1 z

/-- `specProj S hne hS z` attains the infimum Euclidean distance from `z` to `S`. -/
theorem norm_sub_specProj_eq_iInf {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (z : EuclideanSpace ℝ (Fin r)) :
    ‖z - specProj S hne hS z‖ = ⨅ w : ↥S, ‖z - w.1‖ :=
  GameTheory.norm_sub_hilbertProjection_eq_iInf S hne hS.1.isComplete hS.2.1 z

/-- Obtuse-angle variational characterization of `specProj`. -/
theorem inner_specProj_le_zero {r : ℕ} {S : Set (EuclideanSpace ℝ (Fin r))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (z : EuclideanSpace ℝ (Fin r))
    {y : EuclideanSpace ℝ (Fin r)} (hy : y ∈ S) :
    inner ℝ (z - specProj S hne hS z) (y - specProj S hne hS z) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hne hS.1.isComplete hS.2.1 z hy

theorem eq_specProj_iff {r : ℕ} {S : Set (EuclideanSpace ℝ (Fin r))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) {z p : EuclideanSpace ℝ (Fin r)} :
    p = specProj S hne hS z ↔ p ∈ S ∧ ∀ y ∈ S, inner ℝ (z - p) (y - p) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hne hS.1.isComplete hS.2.1

@[simp] theorem specProj_eq_self {r : ℕ} {S : Set (EuclideanSpace ℝ (Fin r))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) {z : EuclideanSpace ℝ (Fin r)} (hz : z ∈ S) :
    specProj S hne hS z = z := GameTheory.hilbertProjection_eq_self hne hS.1.isComplete hS.2.1 hz

@[simp] theorem specProj_idem {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (z : EuclideanSpace ℝ (Fin r)) :
    specProj S hne hS (specProj S hne hS z) = specProj S hne hS z :=
  GameTheory.hilbertProjection_idem S hne hS.1.isComplete hS.2.1 z

/-- Firm non-expansiveness of `specProj`. -/
theorem norm_specProj_sub_sq_le_inner {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r)))
    (hne : S.Nonempty) (hS : IsAdmissibleSpectralSet S) (z₁ z₂ : EuclideanSpace ℝ (Fin r)) :
    ‖specProj S hne hS z₁ - specProj S hne hS z₂‖ ^ 2 ≤
      inner ℝ (z₁ - z₂) (specProj S hne hS z₁ - specProj S hne hS z₂) :=
  GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hS.1.isComplete hS.2.1 z₁ z₂

/-- Global `1`-Lipschitz continuity (non-expansiveness) of `specProj`. -/
theorem lipschitzWith_one_specProj {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) : LipschitzWith 1 (specProj S hne hS) :=
  GameTheory.lipschitzWith_one_hilbertProjection S hne hS.1.isComplete hS.2.1

/-- Continuity of `specProj`. -/
theorem continuous_specProj {r : ℕ} (S : Set (EuclideanSpace ℝ (Fin r))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) : Continuous (specProj S hne hS) :=
  GameTheory.continuous_hilbertProjection S hne hS.1.isComplete hS.2.1

/-- Uniqueness of the distance-minimizing point in `S`: any `t ∈ S` whose squared distance to `z`
is at most that of `specProj S hne hS z` equals `specProj S hne hS z`. -/
theorem eq_specProj_of_norm_sq_le {r : ℕ} {S : Set (EuclideanSpace ℝ (Fin r))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) {z t : EuclideanSpace ℝ (Fin r)} (ht : t ∈ S)
    (hle : ‖t - z‖ ^ 2 ≤ ‖specProj S hne hS z - z‖ ^ 2) : t = specProj S hne hS z := by
  set p := specProj S hne hS z
  have hvi := inner_specProj_le_zero hne hS z ht
  have hexp : ‖t - z‖ ^ 2 = ‖t - p‖ ^ 2 - 2 * inner ℝ (z - p) (t - p) + ‖p - z‖ ^ 2 := by
    rw [show t - z = (t - p) + (p - z) by abel, norm_add_sq_real,
      show p - z = -(z - p) by abel, inner_neg_right, real_inner_comm]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))))

end OrderedConeAndSorting

/-! ### 2. Singular Value Vector and Spectral Matrix Set -/

section SingularValueAndMatrixSet

/-- The ordered vector of singular values `σ(X) ∈ EuclideanSpace ℝ (Fin (min m n))` of a real
matrix `X : Matrix (Fin m) (Fin n) ℝ`. -/
@[nolint defsWithUnderscore] noncomputable def sigmaVec {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin (min m n)) :=
  WithLp.toLp 2 fun i : Fin (min m n) ↦ (Matrix.toEuclideanLin X).singularValues i

@[simp, grind =]
theorem sigmaVec_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    sigmaVec X i = (Matrix.toEuclideanLin X).singularValues i := by rfl

/-- The ordered singular-value vector `sigmaVec X` lies in `orderedNonnegCone (min m n)`. -/
theorem sigmaVec_mem_orderedNonnegCone {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    sigmaVec X ∈ orderedNonnegCone (min m n) :=
  ⟨fun i ↦ (Matrix.toEuclideanLin X).singularValues_nonneg i,
    fun _ _ hij ↦ (Matrix.toEuclideanLin X).singularValues_antitone hij⟩

/-- Parseval–Frobenius identity: `‖sigmaVec X‖ ^ 2 = ‖X‖ ^ 2`. -/
theorem norm_sigmaVec_sq_eq_frobenius_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖sigmaVec X‖ ^ 2 = ‖X‖ ^ 2 := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD X
  rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_congr rfl fun i _ ↦ by
      have hs := hD.singularValues_eq i
      rw [sigmaVec_apply, ← hs]]
  simp_rw [← sq]
  exact hD.1.sum_sq_eq_sum_sq_entries

/-- Norm equality `‖sigmaVec X‖ = ‖X‖` between the singular-value vector and Frobenius norm. -/
theorem norm_sigmaVec_eq_frobenius {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖sigmaVec X‖ = ‖X‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sigmaVec_sq_eq_frobenius_sq X)

/-- Bilateral orthogonal invariance of singular values: `sigmaVec (Q.1 * X * R.1) = sigmaVec X`. -/
theorem sigmaVec_orthogonal_equiv {m n : ℕ} (Q : Matrix.orthogonalGroup (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    sigmaVec (Q.1 * X * R.1) = sigmaVec X := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD X
  let D := Matrix.canonicalThinSVD X
  let D' : Matrix.CompactSVD m n (min m n) := ⟨Q.1 * D.U, D.s, (R.1)ᵀ * D.V⟩
  have hU' : D'.U.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    simp only [D', Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q.1ᵀ,
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp Q.2, Matrix.one_mul,
      Matrix.isOrthonormalCols_iff.mp hD.1.1]
  have hV' : D'.V.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    simp only [D', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.1,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2, Matrix.one_mul,
      Matrix.isOrthonormalCols_iff.mp hD.1.2.1]
  have heval : Q.1 * X * R.1 = D'.eval := by
    rw [Matrix.CompactSVD.eval_def, hD.1.2.2.2, Matrix.CompactSVD.eval_def]
    simp only [D', D, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hD' : D'.IsOrderedThinSVD (Q.1 * X * R.1) := ⟨⟨hU', hV', hD.1.2.2.1, heval⟩, hD.2⟩
  ext i
  have hs1 := hD'.singularValues_eq i
  have hs2 := hD.singularValues_eq i
  rw [sigmaVec_apply, sigmaVec_apply, ← hs1, ← hs2]

/-- Bilateral orthogonal invariance of the Frobenius norm: `‖Q.1 * X * R.1‖ = ‖X‖`. -/
theorem frobenius_norm_orthogonal_equiv {m n : ℕ} (Q : Matrix.orthogonalGroup (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖Q.1 * X * R.1‖ = ‖X‖ := by
  rw [← norm_sigmaVec_eq_frobenius, sigmaVec_orthogonal_equiv, norm_sigmaVec_eq_frobenius]

/-- Mirsky–Hoffman–Wielandt `1`-Lipschitz continuity of `sigmaVec` with respect to the Frobenius
norm. -/
theorem lipschitzWith_one_sigmaVec (m n : ℕ) :
    LipschitzWith 1 (sigmaVec (m := m) (n := n)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro X Y; simp only [NNReal.coe_one, one_mul]
  have hDX := Matrix.isOrderedThinSVD_canonicalThinSVD X
  have hDY := Matrix.isOrderedThinSVD_canonicalThinSVD Y
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [EuclideanSpace.dist_sq_eq, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_congr rfl fun i _ ↦ by
      have hsX := hDX.singularValues_eq i
      have hsY := hDY.singularValues_eq i
      rw [Real.dist_eq, sq_abs, sigmaVec_apply, sigmaVec_apply, ← hsX, ← hsY]]
  simp_rw [Matrix.sub_apply, ← sq]
  exact hDX.sum_sq_sub_le_sum_sq_entries hDY

/-- Continuity of `sigmaVec`. -/
theorem continuous_sigmaVec (m n : ℕ) : Continuous (sigmaVec (m := m) (n := n)) :=
  (lipschitzWith_one_sigmaVec m n).continuous

/-- The spectral matrix constraint set `{X : Matrix (Fin m) (Fin n) ℝ | sigmaVec X ∈ S}`
induced by a spectral set `S ⊆ EuclideanSpace ℝ (Fin (min m n))`. -/
@[nolint defsWithUnderscore]
def spectralMatrixSet (m n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (min m n)))) :
    Set (Matrix (Fin m) (Fin n) ℝ) := {X | sigmaVec X ∈ S}

@[simp, grind =]
theorem mem_spectralMatrixSet_iff {m n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (min m n)))}
    {X : Matrix (Fin m) (Fin n) ℝ} : X ∈ spectralMatrixSet m n S ↔ sigmaVec X ∈ S := Iff.rfl

/-- Bilateral orthogonal invariance of `spectralMatrixSet`: if `X ∈ spectralMatrixSet m n S`, then
`Q.1 * X * R.1 ∈ spectralMatrixSet m n S` for all orthogonal matrices `Q` and `R`. -/
theorem spectralMatrixSet_orthogonal_invariant {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))}
    (Q : Matrix.orthogonalGroup (Fin m) ℝ) (R : Matrix.orthogonalGroup (Fin n) ℝ)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ spectralMatrixSet m n S) :
    Q.1 * X * R.1 ∈ spectralMatrixSet m n S := by
  rwa [mem_spectralMatrixSet_iff, sigmaVec_orthogonal_equiv]

/-- Bilateral orthogonal equivalence for membership in `spectralMatrixSet`. -/
theorem mem_spectralMatrixSet_orthogonal_equiv_iff {m n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (min m n))))
    (Q : Matrix.orthogonalGroup (Fin m) ℝ) (R : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Q.1 * X * R.1 ∈ spectralMatrixSet m n S ↔ X ∈ spectralMatrixSet m n S := by
  rw [mem_spectralMatrixSet_iff, mem_spectralMatrixSet_iff, sigmaVec_orthogonal_equiv]

/-- If `S` is closed in `EuclideanSpace ℝ (Fin (min m n))`, then `spectralMatrixSet m n S` is
closed in `Matrix (Fin m) (Fin n) ℝ`. -/
theorem isClosed_spectralMatrixSet {m n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (min m n)))}
    (hS : IsClosed S) : IsClosed (spectralMatrixSet m n S) := hS.preimage (continuous_sigmaVec m n)

/-- If `S` is nonempty and contained in `orderedNonnegCone (min m n)`, then
`spectralMatrixSet m n S` is nonempty. -/
theorem spectralMatrixSet_nonempty {m n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (min m n)))}
    (hne : S.Nonempty) (hsub : S ⊆ orderedNonnegCone (min m n)) :
    (spectralMatrixSet m n S).Nonempty := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨hs_nn, hs_anti⟩ := (mem_orderedNonnegCone_iff).mp (hsub hs)
  let D : Matrix.FullSVD m n := ⟨1, s.ofLp, 1⟩
  have hD : D.IsFullSVD D.eval :=
    ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, hs_nn, hs_anti, rfl⟩
  have hsig : sigmaVec D.eval = s := by
    ext i; rw [sigmaVec_apply]; exact (hD.singularValues_eq i).symm
  exact ⟨D.eval, by rwa [mem_spectralMatrixSet_iff, hsig]⟩

end SingularValueAndMatrixSet

/-! ### 3. von Neumann's Trace Inequality and Simultaneous SVD -/

section VonNeumannAndSimultaneousSVD

/-- **von Neumann's trace inequality (Frobenius inner product form)**: for all real matrices
`X, A : Matrix (Fin m) (Fin n) ℝ`, `⟪X, A⟫_ℝ ≤ ⟪sigmaVec X, sigmaVec A⟫_ℝ`. -/
theorem vonNeumann_trace_ineq {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    ⟪X, A⟫_ℝ ≤ ⟪sigmaVec X, sigmaVec A⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, EuclideanSpace.inner_eq_star_dotProduct]
  simpa [dotProduct, mul_comm] using Matrix.trace_transpose_mul_le_sum_mul_singularValues_fin X A

/-- **von Neumann's trace inequality (matrix trace form)**: for all real matrices
`X, A : Matrix (Fin m) (Fin n) ℝ`,
`(Xᵀ * A).trace ≤ ∑ i : Fin (min m n), sigmaVec X i * sigmaVec A i`. -/
theorem trace_transpose_mul_le_sigmaVec {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    (Xᵀ * A).trace ≤ ∑ i : Fin (min m n), sigmaVec X i * sigmaVec A i := by
  have h := vonNeumann_trace_ineq X A
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct, mul_comm] using h

/-- Absolute-value Frobenius inner product bound by singular values:
`|⟪X, A⟫_ℝ| ≤ ⟪sigmaVec X, sigmaVec A⟫_ℝ`. -/
theorem abs_frobenius_inner_le_sigmaVec {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    |⟪X, A⟫_ℝ| ≤ ⟪sigmaVec X, sigmaVec A⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, EuclideanSpace.inner_eq_star_dotProduct]
  simpa [dotProduct, mul_comm] using
    Matrix.abs_trace_transpose_mul_le_sum_mul_singularValues_fin X A

/-- Predicate asserting that `X, A : Matrix (Fin m) (Fin n) ℝ` admit a simultaneous full
orthogonal singular value decomposition `X = U * diag(σ(X)) * Vᵀ` and
`A = U * diag(σ(A)) * Vᵀ`. -/
@[nolint defsWithUnderscore]
def HasSimultaneousFullSVD {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ),
    X = U.1 * Matrix.rectDiagMatrix (sigmaVec X).ofLp * (V.1)ᵀ ∧
    A = U.1 * Matrix.rectDiagMatrix (sigmaVec A).ofLp * (V.1)ᵀ

/-- Definitional expansion of `HasSimultaneousFullSVD`. -/
theorem hasSimultaneousFullSVD_def {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    HasSimultaneousFullSVD X A ↔
      ∃ (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ),
        X = U.1 * Matrix.rectDiagMatrix (sigmaVec X).ofLp * (V.1)ᵀ ∧
        A = U.1 * Matrix.rectDiagMatrix (sigmaVec A).ofLp * (V.1)ᵀ := Iff.rfl

/-- Predicate asserting that `X, A : Matrix (Fin m) (Fin n) ℝ` admit a simultaneous thin
singular value decomposition `X = U * diagonal(σ(X)) * Vᵀ` and `A = U * diagonal(σ(A)) * Vᵀ`
with orthonormal-column factors `U` and `V`. -/
@[nolint defsWithUnderscore]
def HasSimultaneousThinSVD {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ),
    U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧
    X = U * Matrix.diagonal (sigmaVec X).ofLp * Vᵀ ∧
    A = U * Matrix.diagonal (sigmaVec A).ofLp * Vᵀ

/-- Definitional expansion of `HasSimultaneousThinSVD`. -/
theorem hasSimultaneousThinSVD_def {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    HasSimultaneousThinSVD X A ↔
      ∃ (U : Matrix (Fin m) (Fin (min m n)) ℝ) (V : Matrix (Fin n) (Fin (min m n)) ℝ),
        U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧
        X = U * Matrix.diagonal (sigmaVec X).ofLp * Vᵀ ∧
        A = U * Matrix.diagonal (sigmaVec A).ofLp * Vᵀ := Iff.rfl

private lemma isOrthonormalCols_submatrix_castLE {p q : ℕ} (hqp : q ≤ p)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (Q.submatrix id (Fin.castLE hqp)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b
  have hab := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ)
    (Fin.castLE hqp a)) (Fin.castLE hqp b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hqp).eq_iff] using hab

private lemma exists_orthogonalGroup_extension_of_isOrthonormalCols {m r : ℕ} (hr : r ≤ m)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    ∃ Q : Matrix.orthogonalGroup (Fin m) ℝ, Q.1.submatrix id (Fin.castLE hr) = U := by
  let s : Set (Fin m) := {i : Fin m | i.1 < r}
  let v : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ if h : i.1 < r then WithLp.toLp 2 (fun k ↦ U k ⟨i.1, h⟩) else 0
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.1 < r := hi; have hj' : j.1 < r := hj
    simp only [Set.domRestrict_apply, v, dite_eq_left hi', dite_eq_left hj',
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct]
    have hgram := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU) ⟨j.1, hj'⟩) ⟨i.1, hi'⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hgram
    by_cases hij : i = j
    · subst hij; simpa using hgram
    · rw [ite_eq_right (fun h : (⟨j.1, hj'⟩ : Fin r) = ⟨i.1, hi'⟩ ↦
          hij (Fin.ext (congrArg Fin.val h).symm))] at hgram
      rw [ite_eq_right (fun h : (⟨i, hi⟩ : s) = ⟨j, hj⟩ ↦ hij (congrArg Subtype.val h))]
      exact hgram
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace, Fintype.card_fin])
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  refine ⟨⟨e.toBasis.toMatrix b.toBasis, e.toMatrix_orthonormalBasis_mem_orthogonal b⟩, ?_⟩
  ext i j; simp only [Matrix.submatrix_apply, id_eq]
  change (b (Fin.castLE hr j)) i = U i j; rw [hb (Fin.castLE hr j) j.2]; simp [v, j.2]

/-- Simultaneous full SVD and simultaneous thin SVD are equivalent for all matrices `X` and `A`. -/
theorem hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD {m n : ℕ}
    (X A : Matrix (Fin m) (Fin n) ℝ) : HasSimultaneousFullSVD X A ↔ HasSimultaneousThinSVD X A := by
  refine ⟨fun ⟨U, V, hX, hA⟩ ↦ ?_, fun ⟨U, V, hU, hV, hX, hA⟩ ↦ ?_⟩
  · let DX : Matrix.FullSVD m n := ⟨U.1, (sigmaVec X).ofLp, V.1⟩
    refine ⟨DX.toThin.U, DX.toThin.V, isOrthonormalCols_submatrix_castLE (min_le_left m n) U.2,
      isOrthonormalCols_submatrix_castLE (min_le_right m n) V.2, ?_, ?_⟩
    · have h1 := DX.toThin_eval; rw [Matrix.FullSVD.eval_def, Matrix.CompactSVD.eval_def] at h1
      exact hX.trans h1.symm
    · have h2 := (⟨U.1, (sigmaVec A).ofLp, V.1⟩ : Matrix.FullSVD m n).toThin_eval
      rw [Matrix.FullSVD.eval_def, Matrix.CompactSVD.eval_def] at h2; exact hA.trans h2.symm
  · obtain ⟨Q, hQ⟩ := exists_orthogonalGroup_extension_of_isOrthonormalCols (min_le_left m n) hU
    obtain ⟨R, hR⟩ := exists_orthogonalGroup_extension_of_isOrthonormalCols (min_le_right m n) hV
    have h1 := (⟨Q.1, (sigmaVec X).ofLp, R.1⟩ : Matrix.FullSVD m n).toThin_eval
    have h2 := (⟨Q.1, (sigmaVec A).ofLp, R.1⟩ : Matrix.FullSVD m n).toThin_eval
    rw [Matrix.FullSVD.eval_def, Matrix.CompactSVD.eval_def, Matrix.FullSVD.toThin_U,
      Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_V, hQ, hR] at h1 h2
    exact ⟨Q, R, hX.trans h1, hA.trans h2⟩

private lemma transpose_mem_orthogonalGroup {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr <| by
    simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ

private lemma frobenius_inner_orthogonal_equiv {m n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin m) ℝ) (R : Matrix.orthogonalGroup (Fin n) ℝ)
    (X A : Matrix (Fin m) (Fin n) ℝ) : ⟪Q.1 * X * R.1, Q.1 * A * R.1⟫_ℝ = ⟪X, A⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    show (Q.1 * X * R.1)ᵀ * (Q.1 * A * R.1) = R.1ᵀ * (Xᵀ * A) * R.1 by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q.1ᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp Q.2,
        Matrix.one_mul],
    Matrix.trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2, Matrix.one_mul]

private lemma split_antitone_prefix {r : ℕ} (h0 : 0 < r) {σ : Fin r → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i)
    (hσ : Antitone σ) {p : Fin r} (hσ0 : 0 < σ ⟨0, h0⟩) (hp_eq : ∀ i ≤ p, σ i = σ ⟨0, h0⟩)
    (hp_lt : ∀ i, p < i → σ i < σ ⟨0, h0⟩) :
    ∃ (δ : ℝ) (σ₁ σ₂ : Fin r → ℝ), 0 < δ ∧
      (∀ i, σ i = σ₁ i + σ₂ i) ∧ (∀ i, σ₁ i = if i ≤ p then δ else 0) ∧
      (∀ i, 0 ≤ σ₁ i) ∧ Antitone σ₁ ∧ (∀ i, 0 ≤ σ₂ i) ∧ Antitone σ₂ := by
  let δ : ℝ := if h : p.1 + 1 < r then σ ⟨0, h0⟩ - σ ⟨p.1 + 1, h⟩ else σ ⟨0, h0⟩
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · exact sub_pos.mpr (hp_lt _ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.1)))
    · exact hσ0
  let σ₁ : Fin r → ℝ := fun i ↦ if i ≤ p then δ else 0
  let σ₂ : Fin r → ℝ := fun i ↦ σ i - σ₁ i
  refine ⟨δ, σ₁, σ₂, hδ, fun i ↦ (add_sub_cancel _ _).symm, fun _ ↦ rfl,
    fun i ↦ by dsimp only [σ₁]; split_ifs <;> [exact hδ.le; exact le_rfl],
    fun i j hij ↦ by
      dsimp only [σ₁]; by_cases hip : i ≤ p
      · by_cases hjp : j ≤ p
        · simp only [hip, hjp, ↓reduceIte]; exact le_rfl
        · simp only [hip, hjp, ↓reduceIte]; exact hδ.le
      · by_cases hjp : j ≤ p
        · exact absurd (hij.trans hjp) hip
        · simp only [hip, hjp, ↓reduceIte]; exact le_rfl,
    fun i ↦ by
      dsimp only [σ₂, σ₁]; by_cases hip : i ≤ p
      · simp only [hip, ↓reduceIte]; rw [hp_eq i hip]; dsimp only [δ]; split_ifs with h
        · linarith [hσ_nn ⟨p.1 + 1, h⟩]
        · simp
      · simp only [hip, ↓reduceIte]; linarith [hσ_nn i],
    fun i j hij ↦ by
      dsimp only [σ₂, σ₁]; by_cases hip : i ≤ p
      · by_cases hjp : j ≤ p
        · simp only [hip, hjp, ↓reduceIte]; rw [hp_eq i hip, hp_eq j hjp]
        · simp only [hip, hjp, ↓reduceIte, sub_zero]; rw [hp_eq i hip]
          have hpj : p < j := lt_of_not_ge hjp
          have hlt : p.1 + 1 < r := by omega
          dsimp only [δ]; rw [dite_eq_left hlt]
          linarith [@hσ ⟨p.1 + 1, hlt⟩ j (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hpj))]
      · by_cases hjp : j ≤ p
        · exact absurd (hij.trans hjp) hip
        · simp only [hip, hjp, ↓reduceIte, sub_zero]; exact hσ hij⟩

private lemma block_sat_of_doublySubstochastic_eq {r : ℕ} (h0 : 0 < r) {σ γ : Fin r → ℝ}
    (hσ_nn : ∀ i, 0 ≤ σ i) (hσ : Antitone σ) (hγ_nn : ∀ j, 0 ≤ γ j) (hγ : Antitone γ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : W.IsDoublySubstochastic)
    (heq : ∑ i : Fin r, ∑ j : Fin r, σ i * γ j * W i j = ∑ k : Fin r, σ k * γ k)
    {p q : Fin r} (hσ0 : 0 < σ ⟨0, h0⟩) (hp_eq : ∀ i ≤ p, σ i = σ ⟨0, h0⟩)
    (hp_lt : ∀ i, p < i → σ i < σ ⟨0, h0⟩) (hγ0 : 0 < γ ⟨0, h0⟩)
    (hq_eq : ∀ j ≤ q, γ j = γ ⟨0, h0⟩) (hq_lt : ∀ j, q < j → γ j < γ ⟨0, h0⟩) :
    ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j =
      min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) := by
  obtain ⟨δσ, σ₁, σ₂, hδσ, hσ_sum, hσ₁_def, hσ₁_nn, hσ₁_anti, hσ₂_nn, hσ₂_anti⟩ :=
    split_antitone_prefix h0 hσ_nn hσ hσ0 hp_eq hp_lt
  obtain ⟨δγ, γ₁, γ₂, hδγ, hγ_sum, hγ₁_def, hγ₁_nn, hγ₁_anti, hγ₂_nn, hγ₂_anti⟩ :=
    split_antitone_prefix h0 hγ_nn hγ hγ0 hq_eq hq_lt
  have h11_eq : ∑ i, ∑ j, σ₁ i * γ₁ j * W i j = ∑ k, σ₁ k * γ₁ k := by
    have hL : ∑ i, ∑ j, σ i * γ j * W i j = (∑ i, ∑ j, σ₁ i * γ₁ j * W i j) +
        (∑ i, ∑ j, σ₁ i * γ₂ j * W i j) + (∑ i, ∑ j, σ₂ i * γ₁ j * W i j) +
        (∑ i, ∑ j, σ₂ i * γ₂ j * W i j) := by
      simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [hσ_sum i, hγ_sum j]; ring
    have hR : ∑ k, σ k * γ k = (∑ k, σ₁ k * γ₁ k) + (∑ k, σ₁ k * γ₂ k) +
        (∑ k, σ₂ k * γ₁ k) + (∑ k, σ₂ k * γ₂ k) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hσ_sum k, hγ_sum k]; ring
    linarith [Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hσ₁_nn hσ₁_anti hγ₁_nn hγ₁_anti hW,
      Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hσ₁_nn hσ₁_anti hγ₂_nn hγ₂_anti hW,
      Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hσ₂_nn hσ₂_anti hγ₁_nn hγ₁_anti hW,
      Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hσ₂_nn hσ₂_anti hγ₂_nn hγ₂_anti hW]
  have hL : (δσ * δγ) *
      ∑ i ∈ Finset.univ.filter (· ≤ p), ∑ j ∈ Finset.univ.filter (· ≤ q), W i j =
      ∑ i : Fin r, ∑ j : Fin r, σ₁ i * γ₁ j * W i j := by
    rw [Finset.mul_sum]; simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσ₁_def i]; by_cases hip : i ≤ p
    · simp only [hip, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hγ₁_def j]; split_ifs <;> ring
    · simp [hip]
  have hR : ∑ k : Fin r, σ₁ k * γ₁ k = (δσ * δγ) * min (p.1 + 1 : ℝ) (q.1 + 1 : ℝ) := by
    simp_rw [show ∀ k : Fin r, σ₁ k * γ₁ k =
        if k.1 < min (p.1 + 1) (q.1 + 1) then δσ * δγ else 0 from fun k ↦ by
        rw [hσ₁_def k, hγ₁_def k]
        by_cases hkp : k ≤ p <;> by_cases hkq : k ≤ q <;> simp [hkp, hkq],
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt]
    rw [min_eq_right (le_trans (min_le_left _ _) p.2)]; push_cast [Nat.cast_min]; ring
  rw [← hL, hR] at h11_eq; exact mul_left_cancel₀ (mul_pos hδσ hδγ).ne' h11_eq

private lemma norm_col_toLp_eq_one {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (j : Fin r) : ‖WithLp.toLp 2 (fun a ↦ U a j)‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, EuclideanSpace.real_norm_sq_eq]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hU j) j

private lemma col_eq_sum_of_block_row_sum_eq_one {m r : ℕ}
    {U₁ U₂ : Matrix (Fin m) (Fin r) ℝ} (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (i₀ q : Fin r) (hsum : ∑ j ∈ Finset.univ.filter (· ≤ q), ((U₁ᵀ * U₂) i₀ j) ^ 2 = 1) :
    (∀ j : Fin r, ¬ j ≤ q → (U₁ᵀ * U₂) i₀ j = 0) ∧
    (∀ a : Fin m, U₁ a i₀ = ∑ j ∈ Finset.univ.filter (· ≤ q), (U₁ᵀ * U₂) i₀ j * U₂ a j) := by
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun a ↦ U₁ a i₀)
  let v : Fin r → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun a ↦ U₂ a j)
  let w : EuclideanSpace ℝ (Fin m) := ∑ j ∈ Finset.univ.filter (· ≤ q), (U₁ᵀ * U₂) i₀ j • v j
  have hv_ortho : ∀ j₁ j₂, ⟪v j₁, v j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
    have h := congrFun (congrFun hU₂ j₁) j₂; rw [Matrix.one_apply] at h
    simpa [v, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm] using h
  have huv : ∀ j, ⟪u, v j⟫_ℝ = (U₁ᵀ * U₂) i₀ j := fun j ↦ by
    simp [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, mul_comm]
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_congr rfl fun _ hx ↦ ?_, hsum]
    rw [real_inner_smul_left, inner_sum]
    simp_rw [real_inner_smul_right, hv_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      ite_eq_left hx, sq]
  have hu_eq_w : u = w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [norm_sub_sq_real, norm_col_toLp_eq_one hU₁ i₀, one_pow,
      show ⟪u, w⟫_ℝ = 1 by rw [inner_sum]; simp_rw [real_inner_smul_right, huv, ← sq]; exact hsum,
      hw_norm]; norm_num)))
  refine ⟨fun j hj ↦ ?_, fun a ↦ ?_⟩
  · rw [← huv j, hu_eq_w, sum_inner]; refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    rw [real_inner_smul_left, hv_ortho j' j,
      ite_eq_right (fun h ↦ hj (by cases h; exact (Finset.mem_filter.mp hj').2)), mul_zero]
  · simpa [u, w, v] using congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x a) hu_eq_w

private lemma exists_shared_top_singular_pair_of_le {m n : ℕ} (h0 : 0 < min m n)
    (X A : Matrix (Fin m) (Fin n) ℝ) (heq : ⟪X, A⟫_ℝ = ⟪sigmaVec X, sigmaVec A⟫_ℝ)
    (hX0 : 0 < sigmaVec X ⟨0, h0⟩) (hA0 : 0 < sigmaVec A ⟨0, h0⟩)
    {p q : Fin (min m n)} (hpq : p.1 ≤ q.1)
    (hp_eq : ∀ i ≤ p, sigmaVec X i = sigmaVec X ⟨0, h0⟩)
    (hp_lt : ∀ i, p < i → sigmaVec X i < sigmaVec X ⟨0, h0⟩)
    (hq_eq : ∀ j ≤ q, sigmaVec A j = sigmaVec A ⟨0, h0⟩)
    (hq_lt : ∀ j, q < j → sigmaVec A j < sigmaVec A ⟨0, h0⟩) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)),
      ‖u₀‖ = 1 ∧ ‖v₀‖ = 1 ∧ X *ᵥ v₀.ofLp = sigmaVec X ⟨0, h0⟩ • u₀.ofLp ∧
      Xᵀ *ᵥ u₀.ofLp = sigmaVec X ⟨0, h0⟩ • v₀.ofLp ∧
      A *ᵥ v₀.ofLp = sigmaVec A ⟨0, h0⟩ • u₀.ofLp ∧
      Aᵀ *ᵥ u₀.ofLp = sigmaVec A ⟨0, h0⟩ • v₀.ofLp := by
  set DX := Matrix.canonicalThinSVD X
  set DY := Matrix.canonicalThinSVD A
  have hDX : DX.IsOrderedThinSVD X := Matrix.isOrderedThinSVD_canonicalThinSVD X
  have hDY : DY.IsOrderedThinSVD A := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hDY1 : DY.IsCompactSVD A := hDY.1
  have hU₁ : DX.Uᵀ * DX.U = 1 := Matrix.isOrthonormalCols_iff.mp hDX.1.1
  have hV₁ : DX.Vᵀ * DX.V = 1 := Matrix.isOrthonormalCols_iff.mp hDX.1.2.1
  have hU₂ : DY.Uᵀ * DY.U = 1 := Matrix.isOrthonormalCols_iff.mp hDY1.1
  have hV₂ : DY.Vᵀ * DY.V = 1 := Matrix.isOrthonormalCols_iff.mp hDY1.2.1
  have hsX : ∀ i, DX.s i = sigmaVec X i := fun i ↦ hDX.singularValues_eq i
  have hsY : ∀ j, DY.s j = sigmaVec A j := fun j ↦ hDY.singularValues_eq j
  have htr_svd :
      ((DX.U * Matrix.diagonal DX.s * DX.Vᵀ)ᵀ * (DY.U * Matrix.diagonal DY.s * DY.Vᵀ)).trace =
        ∑ k : Fin (min (min m n) (min m n)),
          DX.s (k.castLE (min_le_left _ _)) * DY.s (k.castLE (min_le_right _ _)) := by
    rw [← Matrix.CompactSVD.eval_def, ← Matrix.CompactSVD.eval_def, ← hDX.1.2.2.2, ← hDY1.2.2.2,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, heq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp_rw [dotProduct, star_trivial, hsX, hsY, mul_comm]
    exact (Fintype.sum_equiv (Fin.castOrderIso (min_self (min m n))).toEquiv _ _ fun _ ↦ rfl).symm
  let W : Matrix (Fin (min m n)) (Fin (min m n)) ℝ := Matrix.of fun i j ↦ ((DX.Uᵀ * DY.U) i j) ^ 2
  have hW : W.IsDoublySubstochastic := Matrix.isDoublySubstochastic_sq_transpose_mul hU₁ hU₂
  have hW_eq : ∑ i, ∑ j, DX.s i * DY.s j * W i j = ∑ k, DX.s k * DY.s k := by
    have hgap := Matrix.trace_transpose_mul_svd_gap DX.U DX.V DX.s DY.U DY.V DY.s
    have hsum_cast :
        (∑ k : Fin (min (min m n) (min m n)),
          DX.s (k.castLE (min_le_left _ _)) * DY.s (k.castLE (min_le_right _ _))) =
          ∑ k : Fin (min m n), DX.s k * DY.s k :=
      Fintype.sum_equiv (Fin.castOrderIso (min_self (min m n))).toEquiv _ _ fun _ ↦ rfl
    rw [htr_svd, hsum_cast] at hgap
    have hnn1 : 0 ≤ ∑ i, ∑ j, DX.s i * DY.s j * ((DX.Uᵀ * DY.U) i j - (DX.Vᵀ * DY.V) i j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hDX.1.2.2.1 i) (hDY1.2.2.1 j)) (sq_nonneg _)
    have hleU := Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq
      hDX.1.2.2.1 hDX.2 hDY1.2.2.1 hDY.2 hW
    have hleV := Matrix.sum_mul_mul_le_of_isDoublySubstochastic_eq hDX.1.2.2.1 hDX.2
      hDY1.2.2.1 hDY.2 (Matrix.isDoublySubstochastic_sq_transpose_mul hV₁ hV₂)
    have hnn2 : 0 ≤ ∑ k, DX.s k * DY.s k - ∑ i, ∑ j, DX.s i * DY.s j * ((DX.Uᵀ * DY.U) i j) ^ 2 :=
      sub_nonneg.mpr (by simpa [W] using hleU)
    have hnn3 : 0 ≤ ∑ k, DX.s k * DY.s k - ∑ i, ∑ j, DX.s i * DY.s j * ((DX.Vᵀ * DY.V) i j) ^ 2 :=
      sub_nonneg.mpr (by simpa using hleV)
    have hW_eq' : ∑ i, ∑ j, DX.s i * DY.s j * ((DX.Uᵀ * DY.U) i j) ^ 2 = ∑ k, DX.s k * DY.s k := by
      linarith
    simpa [W] using hW_eq'
  have hblk := block_sat_of_doublySubstochastic_eq h0 hDX.1.2.2.1 hDX.2 hDY1.2.2.1 hDY.2 hW hW_eq
    (by rwa [hsX]) (fun i hi ↦ by rw [hsX, hp_eq i hi, hsX])
    (fun i hi ↦ by rw [hsX, hsX]; exact hp_lt i hi) (by rwa [hsY])
    (fun j hj ↦ by rw [hsY, hq_eq j hj, hsY]) (fun j hj ↦ by rw [hsY, hsY]; exact hq_lt j hj)
  rw [min_eq_left (by exact_mod_cast Nat.succ_le_succ hpq : (p.1 + 1 : ℝ) ≤ q.1 + 1)] at hblk
  have hrow0 : ∑ j ∈ Finset.univ.filter (· ≤ q), ((DX.Uᵀ * DY.U) ⟨0, h0⟩ j) ^ 2 = 1 := by
    let f : Fin (min m n) → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (· ≤ q), ((DX.Uᵀ * DY.U) i j) ^ 2
    have hcard_p : (Finset.univ.filter (· ≤ p)).card = p.1 + 1 := by
      have heq_f : Finset.univ.filter (· ≤ p) =
          Finset.univ.filter fun i : Fin (min m n) ↦ i.1 < p.1 + 1 := by ext i; simp
      rw [heq_f, Fin.card_filter_val_lt, min_eq_right p.2]
    have hsum0 : ∑ i ∈ Finset.univ.filter (· ≤ p), (1 - f i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_p, nsmul_eq_mul, mul_one]; push_cast
      linarith [show ∑ i ∈ Finset.univ.filter (· ≤ p), f i = p.1 + 1 by simpa [f, W] using hblk]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr
      ((Finset.sum_le_univ_sum_of_nonneg (fun j ↦ sq_nonneg ((DX.Uᵀ * DY.U) i j))).trans
        (hW.sum_row_le i))).mp hsum0 ⟨0, h0⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le p.1⟩)]
  have hUV_eq : ∀ j ≤ q, (DX.Uᵀ * DY.U) ⟨0, h0⟩ j = (DX.Vᵀ * DY.V) ⟨0, h0⟩ j := fun j hj ↦
    Matrix.svd_trace_eq_imp_inner_eq hU₁ hV₁ hU₂ hV₂ hDX.1.2.2.1 hDX.2 hDY1.2.2.1 hDY.2
      htr_svd (by rwa [hsX]) (by rw [hsY, hq_eq j hj]; exact hA0)
  obtain ⟨hU_zero, hU_sum⟩ := col_eq_sum_of_block_row_sum_eq_one hU₁ hU₂ ⟨0, h0⟩ q hrow0
  have hrow0V : ∑ j ∈ Finset.univ.filter (· ≤ q), ((DX.Vᵀ * DY.V) ⟨0, h0⟩ j) ^ 2 = 1 :=
    hrow0 ▸ Finset.sum_congr rfl fun j hj ↦ by rw [hUV_eq j (Finset.mem_filter.mp hj).2]
  obtain ⟨hV_zero, hV_sum⟩ := col_eq_sum_of_block_row_sum_eq_one hV₁ hV₂ ⟨0, h0⟩ q hrow0V
  let u₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun a ↦ DX.U a ⟨0, h0⟩)
  let v₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun b ↦ DX.V b ⟨0, h0⟩)
  have hmulVec_svd : ∀ {p q' : ℕ} {M : Matrix (Fin p) (Fin q') ℝ}
      {D : Matrix.CompactSVD p q' (min m n)} (_ : M = D.eval)
      (u : EuclideanSpace ℝ (Fin p)) (v : EuclideanSpace ℝ (Fin q')) (w : Fin (min m n) → ℝ)
      (_ : ∀ j, (∑ b, D.V b j * v b) = w j) (_ : ∀ j, ¬ j ≤ q → w j = 0)
      (_ : ∀ a, u a = ∑ j ∈ Finset.univ.filter (· ≤ q), w j * D.U a j)
      (_ : ∀ j ≤ q, D.s j = sigmaVec A ⟨0, h0⟩),
      M *ᵥ v.ofLp = sigmaVec A ⟨0, h0⟩ • u.ofLp := fun {p q'} M D hM u v w hw hV0 hU hs ↦ by
    ext a
    have h1 : (M *ᵥ v.ofLp) a = ∑ j : Fin (min m n), D.s j * (w j * D.U a j) := by
      rw [hM, D.eval_eq_sum_vecMulVec]; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hw j, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ q),
      Finset.sum_eq_zero (s := Finset.univ.filter fun x ↦ ¬ x ≤ q)
        (fun j hj ↦ by rw [hV0 j (Finset.mem_filter.mp hj).2, zero_mul, mul_zero]),
      add_zero, Finset.sum_congr rfl (fun j hj ↦
        congrArg (· * (w j * D.U a j)) (hs j (Finset.mem_filter.mp hj).2)), ← Finset.mul_sum,
      ← hU a]; rfl
  exact ⟨u₀, v₀, norm_col_toLp_eq_one hU₁ ⟨0, h0⟩, norm_col_toLp_eq_one hV₁ ⟨0, h0⟩,
    by have h := hDX.1.mulVec_col_V ⟨0, h0⟩; rwa [hsX ⟨0, h0⟩] at h,
    by have h := hDX.1.transpose_mulVec_col_U ⟨0, h0⟩; rwa [hsX ⟨0, h0⟩] at h,
    hmulVec_svd hDY1.2.2.2 u₀ v₀ ((DX.Vᵀ * DY.V) ⟨0, h0⟩)
      (fun j ↦ by simp [v₀, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]) hV_zero
      (fun a ↦ (hU_sum a).trans
        (Finset.sum_congr rfl fun j hj ↦ by rw [hUV_eq j (Finset.mem_filter.mp hj).2]))
      (fun j hj ↦ by rw [hsY j, hq_eq j hj]),
    hmulVec_svd hDY1.transpose.2.2.2 v₀ u₀ ((DX.Uᵀ * DY.U) ⟨0, h0⟩)
      (fun j ↦ by simp [u₀, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]) hU_zero
      (fun a ↦ (hV_sum a).trans
        (Finset.sum_congr rfl fun j hj ↦ by rw [← hUV_eq j (Finset.mem_filter.mp hj).2]; rfl))
      (fun j hj ↦ show DY.s j = sigmaVec A ⟨0, h0⟩ by rw [hsY j, hq_eq j hj])⟩

private lemma eq_zero_of_top_sigmaVec_eq_zero {m n : ℕ} (h0 : 0 < min m n)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : sigmaVec M ⟨0, h0⟩ = 0) : M = 0 := by
  rw [← norm_eq_zero, ← norm_sigmaVec_eq_frobenius, ← sq_eq_zero_iff,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have := (sigmaVec_mem_orderedNonnegCone M).2
      (show (⟨0, h0⟩ : Fin (min m n)) ≤ i from Nat.zero_le i.1)
    have := (sigmaVec_mem_orderedNonnegCone M).1 i
    rw [show sigmaVec M i = 0 by linarith, zero_pow two_ne_zero]

private lemma exists_max_eq_top {r : ℕ} (h0 : 0 < r) (s : EuclideanSpace ℝ (Fin r))
    (hs_anti : Antitone s.ofLp) :
    ∃ p : Fin r, (∀ i ≤ p, s i = s ⟨0, h0⟩) ∧ (∀ i, p < i → s i < s ⟨0, h0⟩) := by
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ s i = s ⟨0, h0⟩
  have hS : S.Nonempty := ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let p := S.max' hS
  have hp_mem : s p = s ⟨0, h0⟩ := (Finset.mem_filter.mp (S.max'_mem hS)).2
  exact ⟨p, fun i hi ↦ le_antisymm (hs_anti (Nat.zero_le i.1)) (hp_mem ▸ hs_anti hi), fun i hi ↦
    lt_of_le_of_ne (hs_anti (Nat.zero_le i.1))
      fun he ↦ (not_le_of_gt hi) (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))⟩

private lemma exists_unit_singular_pair {m n : ℕ} (h0 : 0 < min m n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)),
      ‖u₀‖ = 1 ∧ ‖v₀‖ = 1 ∧ M *ᵥ v₀.ofLp = sigmaVec M ⟨0, h0⟩ • u₀.ofLp ∧
      Mᵀ *ᵥ u₀.ofLp = sigmaVec M ⟨0, h0⟩ • v₀.ofLp := by
  let DM := Matrix.canonicalThinSVD M; have hDM := Matrix.isOrderedThinSVD_canonicalThinSVD M
  exact ⟨WithLp.toLp 2 (fun a ↦ DM.U a ⟨0, h0⟩), WithLp.toLp 2 (fun b ↦ DM.V b ⟨0, h0⟩),
    norm_col_toLp_eq_one (Matrix.isOrthonormalCols_iff.mp hDM.1.1) ⟨0, h0⟩,
    norm_col_toLp_eq_one (Matrix.isOrthonormalCols_iff.mp hDM.1.2.1) ⟨0, h0⟩,
    by have h := hDM.1.mulVec_col_V ⟨0, h0⟩; rwa [hDM.singularValues_eq ⟨0, h0⟩] at h,
    by have h := hDM.1.transpose_mulVec_col_U ⟨0, h0⟩; rwa [hDM.singularValues_eq ⟨0, h0⟩] at h⟩

private lemma exists_shared_top_singular_pair {m n : ℕ} (h0 : 0 < min m n)
    (X A : Matrix (Fin m) (Fin n) ℝ) (heq : ⟪X, A⟫_ℝ = ⟪sigmaVec X, sigmaVec A⟫_ℝ) :
    ∃ (u₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)),
      ‖u₀‖ = 1 ∧ ‖v₀‖ = 1 ∧
      X *ᵥ v₀.ofLp = sigmaVec X ⟨0, h0⟩ • u₀.ofLp ∧
      Xᵀ *ᵥ u₀.ofLp = sigmaVec X ⟨0, h0⟩ • v₀.ofLp ∧
      A *ᵥ v₀.ofLp = sigmaVec A ⟨0, h0⟩ • u₀.ofLp ∧
      Aᵀ *ᵥ u₀.ofLp = sigmaVec A ⟨0, h0⟩ • v₀.ofLp := by
  rcases ((sigmaVec_mem_orderedNonnegCone X).1 ⟨0, h0⟩).eq_or_lt with hX0 | hXpos
  · obtain ⟨u₀, v₀, hu₀, hv₀, hAv, hAu⟩ := exists_unit_singular_pair h0 A
    have hXz := eq_zero_of_top_sigmaVec_eq_zero h0 hX0.symm
    exact ⟨u₀, v₀, hu₀, hv₀, by simp [hXz], by simp [hXz], hAv, hAu⟩
  · rcases ((sigmaVec_mem_orderedNonnegCone A).1 ⟨0, h0⟩).eq_or_lt with hA0 | hApos
    · obtain ⟨u₀, v₀, hu₀, hv₀, hXv, hXu⟩ := exists_unit_singular_pair h0 X
      have hAz := eq_zero_of_top_sigmaVec_eq_zero h0 hA0.symm
      exact ⟨u₀, v₀, hu₀, hv₀, hXv, hXu, by simp [hAz], by simp [hAz]⟩
    · obtain ⟨p, hp_eq, hp_lt⟩ :=
        exists_max_eq_top h0 (sigmaVec X) (sigmaVec_mem_orderedNonnegCone X).2
      obtain ⟨q, hq_eq, hq_lt⟩ :=
        exists_max_eq_top h0 (sigmaVec A) (sigmaVec_mem_orderedNonnegCone A).2
      rcases le_total p.1 q.1 with hpq | hqp
      · exact exists_shared_top_singular_pair_of_le
          h0 X A heq hXpos hApos hpq hp_eq hp_lt hq_eq hq_lt
      · obtain ⟨u₀, v₀, hu₀, hv₀, hAv, hAu, hXv, hXu⟩ :=
          exists_shared_top_singular_pair_of_le h0 A X
            (by rw [real_inner_comm, heq, real_inner_comm]) hApos hXpos hqp hq_eq hq_lt hp_eq hp_lt
        exact ⟨u₀, v₀, hu₀, hv₀, hXv, hXu, hAv, hAu⟩

private lemma exists_orthogonalGroup_firstCol {p : ℕ} (u : EuclideanSpace ℝ (Fin (p + 1)))
    (hu : ‖u‖ = 1) : ∃ Q : Matrix.orthogonalGroup (Fin (p + 1)) ℝ, ∀ i, Q.1 i 0 = u i := by
  let U₁ : Matrix (Fin (p + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  have hU₁ : U₁.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    ext a b; fin_cases a; fin_cases b
    simpa [U₁, Matrix.mul_apply, Matrix.transpose_apply, sq] using
      (by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow] : ∑ i, u i ^ 2 = 1)
  obtain ⟨Q, hQ⟩ := exists_orthogonalGroup_extension_of_isOrthonormalCols (Nat.succ_pos p) hU₁
  exact ⟨Q, fun i ↦ by simpa [U₁] using congrFun (congrFun hQ i) 0⟩

private def blockDiagOne {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin (p + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases c (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

@[simp] private lemma blockDiagOne_zero_zero {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    blockDiagOne c M 0 0 = c := rfl
@[simp] private lemma blockDiagOne_zero_succ {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (j : Fin q) : blockDiagOne c M 0 j.succ = 0 := rfl
@[simp] private lemma blockDiagOne_succ_zero {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) : blockDiagOne c M i.succ 0 = 0 := rfl
@[simp] private lemma blockDiagOne_succ_succ {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) (j : Fin q) : blockDiagOne c M i.succ j.succ = M i j := rfl

private lemma blockDiagOne_isOrthonormalCols {p q : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) : (blockDiagOne 1 U).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hU ⊢; ext a b
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ b' =>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
        (Fin.succ_ne_zero b').symm]
  | succ a' => cases b using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ b' =>
      have hab := congrFun (congrFun hU a') b'; rw [Matrix.one_apply] at hab ⊢
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_inj] using hab

private lemma isOrthonormalCols_submatrix_equiv {p q r : ℕ} {U : Matrix (Fin p) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (e : Fin r ≃ Fin q) : (U.submatrix id e).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hU ⊢; ext a b
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun hU (e a)) (e b)

private lemma blockDiagOne_mul_diagonal_mul_transpose {p q k : ℕ}
    (U : Matrix (Fin p) (Fin k) ℝ) (V : Matrix (Fin q) (Fin k) ℝ) (c : ℝ) (s : Fin k → ℝ) :
    blockDiagOne 1 U * Matrix.diagonal (Fin.cons c s) * (blockDiagOne 1 V)ᵀ =
      blockDiagOne c (U * Matrix.diagonal s * Vᵀ) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => simp [Fin.sum_univ_succ]
    | succ j' => simp [Fin.sum_univ_succ, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _).symm]
  | succ i' => cases j using Fin.cases with
    | zero => simp [Fin.sum_univ_succ]
    | succ j' => simp [Fin.sum_univ_succ, Matrix.mul_apply, Matrix.diagonal_apply]

private lemma eq_blockDiagOne_of_firstCol {p q : ℕ} (M : Matrix (Fin (p + 1)) (Fin (q + 1)) ℝ)
    (c : ℝ) (h00 : M 0 0 = c) (h0s : ∀ j : Fin q, M 0 j.succ = 0)
    (hs0 : ∀ i : Fin p, M i.succ 0 = 0) :
    M = blockDiagOne c (Matrix.of fun i j ↦ M i.succ j.succ) := by
  ext i j; cases i using Fin.cases with
  | zero => cases j using Fin.cases with | zero => exact h00 | succ j' => exact h0s j'
  | succ i' => cases j using Fin.cases with | zero => exact hs0 i' | succ j' => rfl

private lemma inner_blockDiagOne {p q : ℕ} (c₁ c₂ : ℝ) (M₁ M₂ : Matrix (Fin p) (Fin q) ℝ) :
    ⟪blockDiagOne c₁ M₁, blockDiagOne c₂ M₂⟫_ℝ = c₁ * c₂ + ⟪M₁, M₂⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul]; rw [Fin.sum_univ_succ]
  exact congrArg₂ (· + ·) (by simp [Fin.sum_univ_succ])
    (Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.sum_univ_succ])

private lemma conj_eq_blockDiagOne {m' n' : ℕ}
    (Q₀ : Matrix.orthogonalGroup (Fin (m' + 1)) ℝ)
    (R₀ : Matrix.orthogonalGroup (Fin (n' + 1)) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin (m' + 1))) (v₀ : EuclideanSpace ℝ (Fin (n' + 1)))
    (hu₀ : ‖u₀‖ = 1) (hQ₀ : ∀ i, Q₀.1 i 0 = u₀ i) (hR₀ : ∀ j, R₀.1 j 0 = v₀ j)
    (M : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ) (c : ℝ)
    (hMv : M *ᵥ v₀.ofLp = c • u₀.ofLp) (hMu : Mᵀ *ᵥ u₀.ofLp = c • v₀.ofLp) :
    let M' := Q₀.1ᵀ * M * R₀.1
    M' = blockDiagOne c (Matrix.of fun i j ↦ M' i.succ j.succ) := by
  intro M'
  refine eq_blockDiagOne_of_firstCol M' c ?_ ?_ ?_
  · calc M' 0 0 = ∑ i, u₀.ofLp i * (M *ᵥ v₀.ofLp) i := by
          simp only [M', Matrix.mul_apply, Matrix.transpose_apply, hQ₀, hR₀, Matrix.mulVec,
            dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * ∑ i, u₀.ofLp i ^ 2 := by
          simp only [hMv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c := by rw [← EuclideanSpace.real_norm_sq_eq, hu₀, one_pow, mul_one]
  · intro j
    calc M' 0 j.succ = ∑ l, (Mᵀ *ᵥ u₀.ofLp) l * R₀.1 l j.succ := by
          simp only [M', Matrix.mul_apply, Matrix.transpose_apply, hQ₀, Matrix.mulVec,
            dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * (R₀.1ᵀ * R₀.1) 0 j.succ := by
          simp only [hMu, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            hR₀, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin (n' + 1)) ℝ).mp R₀.2,
            Matrix.one_apply_ne (Fin.succ_ne_zero j).symm, mul_zero]
  · intro i
    calc M' i.succ 0 = ∑ l, Q₀.1 l i.succ * (M *ᵥ v₀.ofLp) l := by
          simp only [M', Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, hR₀,
            Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * (Q₀.1ᵀ * Q₀.1) i.succ 0 := by
          simp only [hMv, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
            hQ₀, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin (m' + 1)) ℝ).mp Q₀.2,
            Matrix.one_apply_ne (Fin.succ_ne_zero i), mul_zero]

private lemma isOrthonormalCols_mul_submatrix_blockDiagOne {p q r : ℕ}
    (Q : Matrix.orthogonalGroup (Fin (p + 1)) ℝ)
    {U : Matrix (Fin p) (Fin q) ℝ} (hU : U.IsOrthonormalCols) (e : Fin r ≃ Fin (q + 1)) :
    (Q.1 * (blockDiagOne 1 U).submatrix id e).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hQ : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (p + 1)) ℝ).mp Q.2
  have hB := Matrix.isOrthonormalCols_iff.mp
    (isOrthonormalCols_submatrix_equiv (blockDiagOne_isOrthonormalCols hU) e)
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.1ᵀ, hQ, Matrix.one_mul, hB]

private lemma sigmaVec_sub_le_blockDiagOne_top {m' n' : ℕ} (h0 : 0 < min (m' + 1) (n' + 1))
    (M' : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ) (Msub : Matrix (Fin m') (Fin n') ℝ)
    (c : ℝ) (hM' : M' = blockDiagOne c Msub) (j : Fin (min m' n')) :
    sigmaVec Msub j ≤ sigmaVec M' ⟨0, h0⟩ := by
  by_cases hsub_pos : 0 < min m' n'
  · refine ((sigmaVec_mem_orderedNonnegCone Msub).2
      (show (⟨0, hsub_pos⟩ : Fin (min m' n')) ≤ j from Nat.zero_le j.1)).trans ?_
    have hDM' := Matrix.isOrderedThinSVD_canonicalThinSVD M'
    have hDMsub := Matrix.isOrderedThinSVD_canonicalThinSVD Msub
    rw [sigmaVec_apply Msub ⟨0, hsub_pos⟩, ← hDMsub.singularValues_eq ⟨0, hsub_pos⟩,
      hDMsub.singularValues_zero_eq_l2_opNorm hsub_pos, sigmaVec_apply M' ⟨0, h0⟩,
      ← hDM'.singularValues_eq ⟨0, h0⟩, hDM'.singularValues_zero_eq_l2_opNorm h0]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    let w' : EuclideanSpace ℝ (Fin (n' + 1)) := WithLp.toLp 2 (Fin.cons 0 w.ofLp)
    have hw' : ‖w'‖ = ‖w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, w']
    have hMw : ‖Msub.toEuclideanLin w‖ = ‖M'.toEuclideanLin w'‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Matrix.toEuclideanLin,
          Matrix.mulVec, dotProduct, hM', w']
    change ‖Msub.toEuclideanLin w‖ ≤ ‖M'.toEuclideanLin.toContinuousLinearMap‖ * ‖w‖
    rw [hMw, ← hw']; exact (M'.toEuclideanLin.toContinuousLinearMap).le_opNorm w'
  · exact Fin.elim0 ⟨j.1, by omega⟩

private lemma sigmaVec_blockDiagOne_cons {m' n' : ℕ}
    (M' : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ) (Msub : Matrix (Fin m') (Fin n') ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hM' : M' = blockDiagOne c Msub)
    (hle : ∀ j : Fin (min m' n'), sigmaVec Msub j ≤ c)
    (e : Fin (min (m' + 1) (n' + 1)) ≃o Fin (min m' n' + 1)) (i : Fin (min (m' + 1) (n' + 1))) :
    sigmaVec M' i = Fin.cons (α := fun _ ↦ ℝ) c (sigmaVec Msub).ofLp (e i) := by
  have hDMsub := Matrix.isOrderedThinSVD_canonicalThinSVD Msub
  let Dsub := Matrix.canonicalThinSVD Msub
  let D' : Matrix.CompactSVD (m' + 1) (n' + 1) (min (m' + 1) (n' + 1)) :=
    ⟨(blockDiagOne 1 Dsub.U).submatrix id e, (Fin.cons (α := fun _ ↦ ℝ) c Dsub.s) ∘ e,
      (blockDiagOne 1 Dsub.V).submatrix id e⟩
  have hD'_anti : Antitone ((Fin.cons (α := fun _ ↦ ℝ) c Dsub.s) ∘ e) := by
    intro a b hab
    have heab : (e a).1 ≤ (e b).1 := e.map_rel_iff.mpr hab
    dsimp only [Function.comp_apply]
    cases ha : e a using Fin.cases with
    | zero => cases hb : e b using Fin.cases with
      | zero => exact le_rfl
      | succ jb => rw [Fin.cons_zero, Fin.cons_succ, hDMsub.singularValues_eq jb]; exact hle jb
    | succ ja => cases hb : e b using Fin.cases with
      | zero => exact absurd (by rw [ha, hb]; exact Nat.succ_pos ja.1) (not_lt_of_ge heab)
      | succ jb => exact @hDMsub.2 ja jb
                    (Fin.mk_le_mk.mpr (by rw [ha, hb] at heab; exact Nat.succ_le_succ_iff.mp heab))
  have hD' : D'.IsOrderedThinSVD M' := ⟨⟨
    isOrthonormalCols_submatrix_equiv (blockDiagOne_isOrthonormalCols hDMsub.1.1) e.toEquiv,
    isOrthonormalCols_submatrix_equiv (blockDiagOne_isOrthonormalCols hDMsub.1.2.1) e.toEquiv,
    fun a ↦ by
      dsimp only [D', Function.comp_apply]
      cases e a using Fin.cases with | zero => exact hc | succ j => exact hDMsub.1.2.2.1 j,
    by
      rw [hM', hDMsub.1.2.2.2, Matrix.CompactSVD.eval_def,
        ← blockDiagOne_mul_diagonal_mul_transpose Dsub.U Dsub.V c Dsub.s]
      ext r s; rw [Matrix.CompactSVD.eval_def, Matrix.mul_apply, Matrix.mul_apply]
      exact (Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by simp [D']).symm⟩, hD'_anti⟩
  rw [sigmaVec_apply, ← hD'.singularValues_eq i]; dsimp only [D', Function.comp_apply]
  cases e i using Fin.cases with | zero => rfl | succ j => exact hDMsub.singularValues_eq j

private lemma exists_simultaneousThinSVD_of_inner_eq :
    ∀ (r m n : ℕ), min m n = r → ∀ (X A : Matrix (Fin m) (Fin n) ℝ),
      ⟪X, A⟫_ℝ = ⟪sigmaVec X, sigmaVec A⟫_ℝ → HasSimultaneousThinSVD X A
  | 0, m, n, hmin, X, A, _ => by
    refine ⟨Matrix.of (fun _ k ↦ Fin.elim0 (hmin ▸ k)),
      Matrix.of (fun _ k ↦ Fin.elim0 (hmin ▸ k)),
      (Matrix.isOrthonormalCols_iff).mpr (by ext i _; exact Fin.elim0 (hmin ▸ i)),
      (Matrix.isOrthonormalCols_iff).mpr (by ext i _; exact Fin.elim0 (hmin ▸ i)), ?_, ?_⟩
    all_goals ext i j; rcases (by omega : m = 0 ∨ n = 0) with rfl | rfl <;>
      first | exact Fin.elim0 i | exact Fin.elim0 j
  | k + 1, m, n, hmin, X, A, heq => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hk : min m' n' = k := by omega
    have h0 : 0 < min (m' + 1) (n' + 1) := by omega
    obtain ⟨u₀, v₀, hu₀, hv₀, hXv, hXu, hAv, hAu⟩ := exists_shared_top_singular_pair h0 X A heq
    obtain ⟨Q₀, hQ₀⟩ := exists_orthogonalGroup_firstCol u₀ hu₀
    obtain ⟨R₀, hR₀⟩ := exists_orthogonalGroup_firstCol v₀ hv₀
    let Q₀T : Matrix.orthogonalGroup (Fin (m' + 1)) ℝ := ⟨Q₀.1ᵀ, transpose_mem_orthogonalGroup Q₀.2⟩
    let X' := Q₀T.1 * X * R₀.1; let A' := Q₀T.1 * A * R₀.1
    let σ₀ := sigmaVec X ⟨0, h0⟩; let γ₀ := sigmaVec A ⟨0, h0⟩
    let Xsub : Matrix (Fin m') (Fin n') ℝ := Matrix.of fun i j ↦ X' i.succ j.succ
    let Asub : Matrix (Fin m') (Fin n') ℝ := Matrix.of fun i j ↦ A' i.succ j.succ
    have hX'_blk := conj_eq_blockDiagOne Q₀ R₀ u₀ v₀ hu₀ hQ₀ hR₀ X σ₀ hXv hXu
    have hA'_blk := conj_eq_blockDiagOne Q₀ R₀ u₀ v₀ hu₀ hQ₀ hR₀ A γ₀ hAv hAu
    have hsigX' := sigmaVec_orthogonal_equiv Q₀T X R₀
    have hsigA' := sigmaVec_orthogonal_equiv Q₀T A R₀
    let e : Fin (min (m' + 1) (n' + 1)) ≃o Fin (min m' n' + 1) := Fin.castOrderIso (by omega)
    have hsigX'_eq := sigmaVec_blockDiagOne_cons X' Xsub σ₀
      ((sigmaVec_mem_orderedNonnegCone X).1 ⟨0, h0⟩) hX'_blk (fun j ↦
        (sigmaVec_sub_le_blockDiagOne_top h0 X' Xsub σ₀ hX'_blk j).trans_eq
          (congrFun (congrArg WithLp.ofLp hsigX') ⟨0, h0⟩)) e
    have hsigA'_eq := sigmaVec_blockDiagOne_cons A' Asub γ₀
      ((sigmaVec_mem_orderedNonnegCone A).1 ⟨0, h0⟩) hA'_blk (fun j ↦
        (sigmaVec_sub_le_blockDiagOne_top h0 A' Asub γ₀ hA'_blk j).trans_eq
          (congrFun (congrArg WithLp.ofLp hsigA') ⟨0, h0⟩)) e
    have heq_sub : ⟪Xsub, Asub⟫_ℝ = ⟪sigmaVec Xsub, sigmaVec Asub⟫_ℝ := by
      have hL : ⟪X, A⟫_ℝ = σ₀ * γ₀ + ⟪Xsub, Asub⟫_ℝ := by
        rw [← frobenius_inner_orthogonal_equiv Q₀T R₀ X A, hX'_blk, hA'_blk, inner_blockDiagOne]
      have hR : ⟪sigmaVec X, sigmaVec A⟫_ℝ = σ₀ * γ₀ + ⟪sigmaVec Xsub, sigmaVec Asub⟫_ℝ := by
        rw [← hsigX', ← hsigA', EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fintype.sum_equiv e.toEquiv _ (fun x ↦ Fin.cons (α := fun _ ↦ ℝ) γ₀
            (sigmaVec Asub).ofLp x * Fin.cons (α := fun _ ↦ ℝ) σ₀ (sigmaVec Xsub).ofLp x)
            (fun i ↦ by rw [star_trivial, hsigA'_eq i, hsigX'_eq i]; rfl), Fin.sum_univ_succ]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
      linarith
    obtain ⟨Usub, Vsub, hUsub, hVsub, hXsub, hAsub⟩ :=
      exists_simultaneousThinSVD_of_inner_eq k m' n' hk Xsub Asub heq_sub
    let U := Q₀.1 * (blockDiagOne 1 Usub).submatrix id e.toEquiv
    let V := R₀.1 * (blockDiagOne 1 Vsub).submatrix id e.toEquiv
    have hrecon : ∀ (M M' : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ)
        (Msub : Matrix (Fin m') (Fin n') ℝ) (c : ℝ), M' = Q₀T.1 * M * R₀.1 →
        (∀ i, sigmaVec M i = Fin.cons (α := fun _ ↦ ℝ) c (sigmaVec Msub).ofLp (e i)) →
        M' = blockDiagOne c Msub → Msub = Usub * Matrix.diagonal (sigmaVec Msub).ofLp * Vsubᵀ →
        M = U * Matrix.diagonal (sigmaVec M).ofLp * Vᵀ := fun M M' Msub c hdef hs hM' hMs ↦ by
      have hmid : (blockDiagOne 1 Usub).submatrix id e.toEquiv * Matrix.diagonal (sigmaVec M).ofLp *
          ((blockDiagOne 1 Vsub).submatrix id e.toEquiv)ᵀ = M' := by
        rw [hM', hMs, ← blockDiagOne_mul_diagonal_mul_transpose Usub Vsub c (sigmaVec Msub).ofLp,
          congrArg Matrix.diagonal (funext hs)]
        ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ by simp
      calc M = (Q₀.1 * Q₀.1ᵀ) * M * (R₀.1 * R₀.1ᵀ) := by
            rw [(Matrix.mem_orthogonalGroup_iff (Fin (m' + 1)) ℝ).mp Q₀.2,
              (Matrix.mem_orthogonalGroup_iff (Fin (n' + 1)) ℝ).mp R₀.2,
              Matrix.one_mul, Matrix.mul_one]
        _ = Q₀.1 * M' * R₀.1ᵀ := by simp only [hdef, Q₀T, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (sigmaVec M).ofLp * Vᵀ := by
            rw [← hmid]; simp only [U, V, Matrix.transpose_mul, Matrix.mul_assoc]
    exact ⟨U, V, isOrthonormalCols_mul_submatrix_blockDiagOne Q₀ hUsub e.toEquiv,
      isOrthonormalCols_mul_submatrix_blockDiagOne R₀ hVsub e.toEquiv,
      hrecon X X' Xsub σ₀ rfl (fun i ↦ by rw [← hsigX', hsigX'_eq i]) hX'_blk hXsub,
      hrecon A A' Asub γ₀ rfl (fun i ↦ by rw [← hsigA', hsigA'_eq i]) hA'_blk hAsub⟩

/-- **von Neumann equality characterization (thin SVD form)**: for all matrices
`X, A : Matrix (Fin m) (Fin n) ℝ`, `⟪X, A⟫_ℝ = ⟪sigmaVec X, sigmaVec A⟫_ℝ` if and only if
`X` and `A` admit a simultaneous thin singular value decomposition. -/
theorem vonNeumann_trace_eq_iff_simultaneous_thin_svd {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    ⟪X, A⟫_ℝ = ⟪sigmaVec X, sigmaVec A⟫_ℝ ↔ HasSimultaneousThinSVD X A := by
  refine ⟨exists_simultaneousThinSVD_of_inner_eq (min m n) m n rfl X A, ?_⟩
  rintro ⟨U, V, hU, hV, hX, hA⟩
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  nth_rw 1 [hX, hA]
  rw [Matrix.trace_transpose_mul_eq_of_simultaneous_svd (Matrix.isOrthonormalCols_iff.mp hU)
      (Matrix.isOrthonormalCols_iff.mp hV), EuclideanSpace.inner_eq_star_dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [star_trivial, mul_comm]

/-- **von Neumann equality characterization (full orthogonal SVD form)**: for all matrices
`X, A : Matrix (Fin m) (Fin n) ℝ`, `⟪X, A⟫_ℝ = ⟪sigmaVec X, sigmaVec A⟫_ℝ` if and only if
`X` and `A` admit a simultaneous full orthogonal singular value decomposition. -/
theorem vonNeumann_trace_eq_iff_simultaneous_svd {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    ⟪X, A⟫_ℝ = ⟪sigmaVec X, sigmaVec A⟫_ℝ ↔ HasSimultaneousFullSVD X A :=
  (vonNeumann_trace_eq_iff_simultaneous_thin_svd X A).trans
    (hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD X A).symm

end VonNeumannAndSimultaneousSVD

/-! ### 4. Spectral Projection Identity, Minimizer Characterization, and Uniqueness -/

section SpectralProjectionSection

/-- Quadratic expansion of the squared Frobenius distance:
`(1 / 2) * ‖X - A‖ ^ 2 = (1 / 2) * ‖X‖ ^ 2 + (1 / 2) * ‖A‖ ^ 2 - ⟪X, A⟫_ℝ`. -/
theorem half_frobenius_norm_sub_sq_eq {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / 2 : ℝ) * ‖X - A‖ ^ 2 = (1 / 2 : ℝ) * ‖X‖ ^ 2 + (1 / 2 : ℝ) * ‖A‖ ^ 2 - ⟪X, A⟫_ℝ := by
  rw [norm_sub_sq_real]; ring

/-- Singular-value lower bound on Frobenius distance:
`(1 / 2) * ‖sigmaVec X - sigmaVec A‖ ^ 2 ≤ (1 / 2) * ‖X - A‖ ^ 2`. -/
theorem half_sigmaVec_norm_sub_sq_le_frobenius {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / 2 : ℝ) * ‖sigmaVec X - sigmaVec A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖X - A‖ ^ 2 := by
  rw [norm_sub_sq_real, half_frobenius_norm_sub_sq_eq, norm_sigmaVec_sq_eq_frobenius_sq X,
    norm_sigmaVec_sq_eq_frobenius_sq A]
  linarith [vonNeumann_trace_ineq X A]

/-- Equality of singular-value distance and Frobenius distance holds if and only if `X` and `A`
admit a simultaneous full orthogonal SVD. -/
theorem half_sigmaVec_norm_sub_sq_eq_iff {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / 2 : ℝ) * ‖sigmaVec X - sigmaVec A‖ ^ 2 = (1 / 2 : ℝ) * ‖X - A‖ ^ 2 ↔
      HasSimultaneousFullSVD X A := by
  rw [← vonNeumann_trace_eq_iff_simultaneous_svd, norm_sub_sq_real,
    half_frobenius_norm_sub_sq_eq, norm_sigmaVec_sq_eq_frobenius_sq X,
    norm_sigmaVec_sq_eq_frobenius_sq A]
  constructor <;> intro h <;> linarith

/-- Equality of singular-value distance and Frobenius distance holds if and only if `X` and `A`
admit a simultaneous thin SVD. -/
theorem half_sigmaVec_norm_sub_sq_eq_iff_thin {m n : ℕ} (X A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / 2 : ℝ) * ‖sigmaVec X - sigmaVec A‖ ^ 2 = (1 / 2 : ℝ) * ‖X - A‖ ^ 2 ↔
      HasSimultaneousThinSVD X A :=
  (half_sigmaVec_norm_sub_sq_eq_iff X A).trans
    (hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD X A)

/-- Canonical spectral projection of `A : Matrix (Fin m) (Fin n) ℝ` onto `spectralMatrixSet m n S`
constructed via the canonical ordered thin SVD of `A`. -/
@[nolint defsWithUnderscore] noncomputable def spectralMatrixProj {m n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (min m n)))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let D := Matrix.canonicalThinSVD A
  D.U * Matrix.diagonal (specProj S hne hS (sigmaVec A)).ofLp * D.Vᵀ

/-- Definitional expansion of `spectralMatrixProj`. -/
theorem spectralMatrixProj_def {m n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin (min m n)))) (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralMatrixProj S hne hS A =
      (Matrix.canonicalThinSVD A).U * Matrix.diagonal (specProj S hne hS (sigmaVec A)).ofLp *
        (Matrix.canonicalThinSVD A).Vᵀ := by rfl

/-- **Spectral Projection Identity**: for any nonempty admissible spectral set `S` and any
ordered thin SVD `hD : D.IsOrderedThinSVD A`, the matrix
`Xopt = D.U * Matrix.diagonal (specProj S hne hS (sigmaVec A)).ofLp * D.Vᵀ` lies in
`spectralMatrixSet m n S`, has singular value vector `specProj S hne hS (sigmaVec A)`, minimizes
both `(1 / 2) * ‖X - A‖ ^ 2` and `‖X - A‖` over `X ∈ spectralMatrixSet m n S`, and attains
`(1 / 2) * ‖Xopt - A‖ ^ 2 = (1 / 2) * ‖specProj S hne hS (sigmaVec A) - sigmaVec A‖ ^ 2`. -/
theorem spectralProjectionIdentity {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.CompactSVD m n (min m n)} (hD : D.IsOrderedThinSVD A) :
    let Xopt := D.U * Matrix.diagonal (specProj S hne hS (sigmaVec A)).ofLp * D.Vᵀ
    Xopt ∈ spectralMatrixSet m n S ∧
    sigmaVec Xopt = specProj S hne hS (sigmaVec A) ∧
    (∀ X ∈ spectralMatrixSet m n S, (1 / 2 : ℝ) * ‖Xopt - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖X - A‖ ^ 2) ∧
    (∀ X ∈ spectralMatrixSet m n S, ‖Xopt - A‖ ≤ ‖X - A‖) ∧
    (1 / 2 : ℝ) * ‖Xopt - A‖ ^ 2 =
      (1 / 2 : ℝ) * ‖specProj S hne hS (sigmaVec A) - sigmaVec A‖ ^ 2 := by
  obtain ⟨topt, htopt⟩ : ∃ t, t = specProj S hne hS (sigmaVec A) := ⟨_, rfl⟩
  rw [← htopt]; intro Xopt
  have ht_mem : topt ∈ S := htopt ▸ specProj_mem S hne hS (sigmaVec A)
  obtain ⟨ht_nn, ht_anti⟩ := (mem_orderedNonnegCone_iff).mp (hS.2.2.1 ht_mem)
  have hDopt : (⟨D.U, topt.ofLp, D.V⟩ : Matrix.CompactSVD m n (min m n)).IsOrderedThinSVD Xopt :=
    ⟨⟨hD.1.1, hD.1.2.1, ht_nn, rfl⟩, ht_anti⟩
  have hsigma : sigmaVec Xopt = topt := by ext i; rw [sigmaVec_apply, ← hDopt.singularValues_eq i]
  have hdist_eq : (1 / 2 : ℝ) * ‖Xopt - A‖ ^ 2 = (1 / 2 : ℝ) * ‖topt - sigmaVec A‖ ^ 2 := by
    rw [← (half_sigmaVec_norm_sub_sq_eq_iff_thin Xopt A).mpr ⟨D.U, D.V, hD.1.1, hD.1.2.1,
      by rw [hsigma], (funext fun i ↦ (hD.singularValues_eq i).symm : (sigmaVec A).ofLp = D.s) ▸
        hD.1.2.2.2⟩, hsigma]
  have hmin_sq :
      ∀ X ∈ spectralMatrixSet m n S, (1 / 2 : ℝ) * ‖Xopt - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖X - A‖ ^ 2 := by
    intro X hX; rw [hdist_eq]
    have hvec : ‖topt - sigmaVec A‖ ≤ ‖sigmaVec X - sigmaVec A‖ := by
      rw [htopt, norm_sub_rev (specProj S hne hS (sigmaVec A)) (sigmaVec A),
        norm_sub_rev (sigmaVec X) (sigmaVec A), norm_sub_specProj_eq_iInf S hne hS (sigmaVec A)]
      exact @ciInf_le ℝ (↥S) _ (fun w : ↥S ↦ ‖sigmaVec A - w.1‖)
        ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ ⟨sigmaVec X, hX⟩
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hvec)
      (by norm_num)).trans (half_sigmaVec_norm_sub_sq_le_frobenius X A)
  exact ⟨by rwa [mem_spectralMatrixSet_iff, hsigma], hsigma, hmin_sq, fun X hX ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [hmin_sq X hX]), hdist_eq⟩

/-- `spectralMatrixProj S hne hS A` lies in `spectralMatrixSet m n S`. -/
theorem spectralMatrixProj_mem {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralMatrixProj S hne hS A ∈ spectralMatrixSet m n S :=
  (spectralProjectionIdentity hne hS (Matrix.isOrderedThinSVD_canonicalThinSVD A)).1

/-- The singular-value vector of `spectralMatrixProj S hne hS A` equals
`specProj S hne hS (sigmaVec A)`. -/
theorem sigmaVec_spectralMatrixProj {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ) :
    sigmaVec (spectralMatrixProj S hne hS A) = specProj S hne hS (sigmaVec A) :=
  (spectralProjectionIdentity hne hS (Matrix.isOrderedThinSVD_canonicalThinSVD A)).2.1

/-- Distance identity for `spectralMatrixProj S hne hS A`. -/
theorem half_norm_sub_spectralMatrixProj_sq_eq {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / 2 : ℝ) * ‖spectralMatrixProj S hne hS A - A‖ ^ 2 =
      (1 / 2 : ℝ) * ‖specProj S hne hS (sigmaVec A) - sigmaVec A‖ ^ 2 :=
  (spectralProjectionIdentity hne hS (Matrix.isOrderedThinSVD_canonicalThinSVD A)).2.2.2.2

/-- Global Frobenius distance optimality of `spectralMatrixProj S hne hS A`. -/
theorem norm_sub_spectralMatrixProj_le {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ∈ spectralMatrixSet m n S) :
    ‖spectralMatrixProj S hne hS A - A‖ ≤ ‖X - A‖ :=
  (spectralProjectionIdentity hne hS (Matrix.isOrderedThinSVD_canonicalThinSVD A)).2.2.2.1 X hX

/-- Any matrix already in `spectralMatrixSet m n S` is fixed by `spectralMatrixProj`. -/
theorem spectralMatrixProj_eq_self {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ∈ spectralMatrixSet m n S) : spectralMatrixProj S hne hS A = A := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [spectralMatrixProj_def, specProj_eq_self hne hS hA,
    show (sigmaVec A).ofLp = (Matrix.canonicalThinSVD A).s from
      funext fun i ↦ (hD.singularValues_eq i).symm]
  exact hD.1.2.2.2.symm

/-- Idempotence of `spectralMatrixProj`:
`spectralMatrixProj S hne hS (spectralMatrixProj S hne hS A) = spectralMatrixProj S hne hS A`. -/
theorem spectralMatrixProj_idem {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ) :
    spectralMatrixProj S hne hS (spectralMatrixProj S hne hS A) = spectralMatrixProj S hne hS A :=
  spectralMatrixProj_eq_self hne hS (spectralMatrixProj_mem hne hS A)

/-- Necessary and sufficient characterization of all Frobenius-distance minimizers onto
`spectralMatrixSet m n S`: `X` minimizes `(1 / 2) * ‖Y - A‖ ^ 2` over `Y ∈ spectralMatrixSet m n S`
if and only if `sigmaVec X = specProj S hne hS (sigmaVec A)` and `X` and `A` admit a simultaneous
full orthogonal SVD. -/
theorem spectralProj_minimizer_iff {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A X : Matrix (Fin m) (Fin n) ℝ) :
    (X ∈ spectralMatrixSet m n S ∧
      ∀ Y ∈ spectralMatrixSet m n S, (1 / 2 : ℝ) * ‖X - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - A‖ ^ 2) ↔
      sigmaVec X = specProj S hne hS (sigmaVec A) ∧ HasSimultaneousFullSVD X A := by
  have hId := (spectralProjectionIdentity hne hS (Matrix.isOrderedThinSVD_canonicalThinSVD A)).2.2.1
  refine ⟨fun ⟨hX, hmin⟩ ↦ ?_, fun ⟨hsig, hsim⟩ ↦ ⟨by
      rw [mem_spectralMatrixSet_iff, hsig]; exact specProj_mem S hne hS (sigmaVec A),
    fun Y hY ↦ by
      rw [← (half_sigmaVec_norm_sub_sq_eq_iff X A).mpr hsim, hsig,
        ← half_norm_sub_spectralMatrixProj_sq_eq hne hS A]; exact hId Y hY⟩⟩
  have h1 := half_sigmaVec_norm_sub_sq_le_frobenius X A
  have h2 : (1 / 2 : ℝ) * ‖sigmaVec X - sigmaVec A‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖specProj S hne hS (sigmaVec A) - sigmaVec A‖ ^ 2 :=
    h1.trans ((hmin _ (spectralMatrixProj_mem hne hS A)).trans_eq
      (half_norm_sub_spectralMatrixProj_sq_eq hne hS A))
  have hsig := eq_specProj_of_norm_sq_le hne hS hX (by linarith)
  have h4 : (1 / 2 : ℝ) * ‖X - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖sigmaVec X - sigmaVec A‖ ^ 2 := by
    calc (1 / 2 : ℝ) * ‖X - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖spectralMatrixProj S hne hS A - A‖ ^ 2 :=
          hmin _ (spectralMatrixProj_mem hne hS A)
      _ = (1 / 2 : ℝ) * ‖specProj S hne hS (sigmaVec A) - sigmaVec A‖ ^ 2 :=
          half_norm_sub_spectralMatrixProj_sq_eq hne hS A
      _ = (1 / 2 : ℝ) * ‖sigmaVec X - sigmaVec A‖ ^ 2 := by rw [← hsig]
  exact ⟨hsig, (half_sigmaVec_norm_sub_sq_eq_iff X A).mp (le_antisymm h1 h4)⟩

/-- Strict suboptimality without simultaneous SVD: any `X ∈ spectralMatrixSet m n S` that does
not admit a simultaneous full SVD with `A` has strictly larger Frobenius distance to `A` than
`spectralMatrixProj S hne hS A`. -/
theorem spectralProj_strict_suboptimal_of_not_simultaneous_svd {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A X : Matrix (Fin m) (Fin n) ℝ)
    (hX : X ∈ spectralMatrixSet m n S) (hnot : ¬ HasSimultaneousFullSVD X A) :
    (1 / 2 : ℝ) * ‖spectralMatrixProj S hne hS A - A‖ ^ 2 < (1 / 2 : ℝ) * ‖X - A‖ ^ 2 := by
  have hId := (spectralProjectionIdentity hne hS (Matrix.isOrderedThinSVD_canonicalThinSVD A)).2.2.1
  refine lt_of_le_of_ne (hId X hX) fun heq ↦
    hnot ((spectralProj_minimizer_iff hne hS A X).mp ⟨hX, fun Y hY ↦ heq ▸ hId Y hY⟩).2

/-- Uniqueness of the singular value vector across all Frobenius-distance minimizers onto
`spectralMatrixSet m n S`. -/
theorem spectralProj_unique_spectrum {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A X₁ X₂ : Matrix (Fin m) (Fin n) ℝ)
    (h₁ : X₁ ∈ spectralMatrixSet m n S ∧
      ∀ Y ∈ spectralMatrixSet m n S, (1 / 2 : ℝ) * ‖X₁ - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - A‖ ^ 2)
    (h₂ : X₂ ∈ spectralMatrixSet m n S ∧
      ∀ Y ∈ spectralMatrixSet m n S, (1 / 2 : ℝ) * ‖X₂ - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - A‖ ^ 2) :
    sigmaVec X₁ = sigmaVec X₂ :=
  ((spectralProj_minimizer_iff hne hS A X₁).mp h₁).1.trans
    ((spectralProj_minimizer_iff hne hS A X₂).mp h₂).1.symm

/-- Matrix uniqueness of the spectral projection when `A` has strictly decreasing, strictly
positive singular values (`StrictAnti (sigmaVec A).ofLp` and `∀ i, 0 < sigmaVec A i`). -/
theorem spectralProj_unique_matrix_of_strictAnti_pos {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (min m n)))} (hne : S.Nonempty)
    (hS : IsAdmissibleSpectralSet S) (A : Matrix (Fin m) (Fin n) ℝ)
    (hstrict : StrictAnti (sigmaVec A).ofLp) (hpos : ∀ i, 0 < sigmaVec A i)
    (X₁ X₂ : Matrix (Fin m) (Fin n) ℝ)
    (h₁ : X₁ ∈ spectralMatrixSet m n S ∧
      ∀ Y ∈ spectralMatrixSet m n S, (1 / 2 : ℝ) * ‖X₁ - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - A‖ ^ 2)
    (h₂ : X₂ ∈ spectralMatrixSet m n S ∧
      ∀ Y ∈ spectralMatrixSet m n S, (1 / 2 : ℝ) * ‖X₂ - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - A‖ ^ 2) :
    X₁ = X₂ := by
  obtain ⟨hσ₁, hsim₁⟩ := (spectralProj_minimizer_iff hne hS A X₁).mp h₁
  obtain ⟨hσ₂, hsim₂⟩ := (spectralProj_minimizer_iff hne hS A X₂).mp h₂
  obtain ⟨U₁, V₁, hU₁, hV₁, hX₁, hA₁⟩ :=
    (hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD X₁ A).mp hsim₁
  obtain ⟨U₂, V₂, hU₂, hV₂, hX₂, hA₂⟩ :=
    (hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD X₂ A).mp hsim₂
  have hD₁ : (⟨U₁, (sigmaVec A).ofLp, V₁⟩ : Matrix.CompactSVD m n (min m n)).IsOrderedThinSVD A :=
    ⟨⟨hU₁, hV₁, (sigmaVec_mem_orderedNonnegCone A).1, hA₁⟩, (sigmaVec_mem_orderedNonnegCone A).2⟩
  have hD₂ : (⟨U₂, (sigmaVec A).ofLp, V₂⟩ : Matrix.CompactSVD m n (min m n)).IsOrderedThinSVD A :=
    ⟨⟨hU₂, hV₂, (sigmaVec_mem_orderedNonnegCone A).1, hA₂⟩, (sigmaVec_mem_orderedNonnegCone A).2⟩
  let topt := specProj S hne hS (sigmaVec A)
  rw [show X₁ = (⟨U₁, topt.ofLp, V₁⟩ : Matrix.CompactSVD m n (min m n)).eval from by
      rw [hX₁, hσ₁]; rfl,
    show X₂ = (⟨U₂, topt.ofLp, V₂⟩ : Matrix.CompactSVD m n (min m n)).eval from by
      rw [hX₂, hσ₂]; rfl,
    Matrix.CompactSVD.eval_eq_sum_vecMulVec, Matrix.CompactSVD.eval_eq_sum_vecMulVec]
  exact Finset.sum_congr rfl fun k _ ↦
    congrArg (topt.ofLp k • ·) (hD₁.vecMulVec_col_eq_of_strictAnti hD₂ hstrict k (hpos k)).symm

private lemma sigmaVec_diagonal_of_ordered {r : ℕ} {s : Fin r → ℝ}
    (hnn : ∀ i, 0 ≤ s i) (hanti : Antitone s) :
    sigmaVec (Matrix.diagonal s) =
      WithLp.toLp 2 (s ∘ (Fin.castOrderIso (min_self r)).toEquiv) := by
  let e : Fin (min r r) ≃o Fin r := Fin.castOrderIso (min_self r)
  let I : Matrix (Fin r) (Fin (min r r)) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ).submatrix id e
  have h1 : I.IsOrthonormalCols :=
    isOrthonormalCols_submatrix_equiv ((Matrix.isOrthonormalCols_iff).mpr (by simp)) e.toEquiv
  have heval : Matrix.diagonal s = (⟨I, s ∘ e, I⟩ : Matrix.CompactSVD r r (min r r)).eval := by
    ext i j
    simp only [Matrix.CompactSVD.eval_def, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, I, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
      Function.comp_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
    symm
    refine (Fintype.sum_equiv e.toEquiv _
      (fun x : Fin r ↦ if j = x then if i = x then s x else 0 else 0) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_ite_eq]
    split_ifs with h <;> simp [h]
  have hD : (⟨I, s ∘ e, I⟩ : Matrix.CompactSVD r r (min r r)).IsOrderedThinSVD
      (Matrix.diagonal s) :=
    ⟨⟨h1, h1, fun a ↦ hnn (e a), heval⟩, fun a b hab ↦ hanti (e.monotone hab)⟩
  ext i; rw [sigmaVec_apply, ← hD.singularValues_eq i]; rfl

private lemma isAdmissibleSpectralSet_cone_inter {r : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin r))} (hTc : IsClosed T) (hTv : Convex ℝ T) :
    IsAdmissibleSpectralSet (orderedNonnegCone r ∩ T) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨(isClosed_orderedNonnegCone r).inter hTc,
      (convex_orderedNonnegCone r).inter hTv, Set.inter_subset_left⟩

private lemma mem_orderedNonnegCone_two {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    WithLp.toLp 2 ![a, b] ∈ orderedNonnegCone 2 :=
  ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Footnote 1 counterexample: distinct singular values with `σ_1(A) = 0` allow distinct
minimizers. -/
theorem footnote1_counterexample_zero_singular_value :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (hne : S.Nonempty) (hS : IsAdmissibleSpectralSet S)
      (A X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ),
      StrictAnti (sigmaVec A).ofLp ∧ sigmaVec A ⟨1, by decide⟩ = 0 ∧
      0 < specProj S hne hS (sigmaVec A) 1 ∧
      X₁ ∈ spectralMatrixSet 2 2 S ∧ X₂ ∈ spectralMatrixSet 2 2 S ∧ X₁ ≠ X₂ ∧
      (∀ Y ∈ spectralMatrixSet 2 2 S, (1 / 2 : ℝ) * ‖X₁ - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - A‖ ^ 2) ∧
      (∀ Y ∈ spectralMatrixSet 2 2 S, (1 / 2 : ℝ) * ‖X₂ - A‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖Y - A‖ ^ 2) := by
  let L₁ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := orderedNonnegCone 2 ∩ {s | (1 : ℝ) ≤ L₁ s}
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hp_cone := mem_orderedNonnegCone_two (a := 2) (b := 1) (by norm_num) (by norm_num)
  have hpS : p ∈ S := ⟨hp_cone, by norm_num [p, L₁]⟩
  let hne : S.Nonempty := ⟨p, hpS⟩
  have hconv1 : Convex ℝ {s : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≤ L₁ s} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢; nlinarith
  have hS : IsAdmissibleSpectralSet S := isAdmissibleSpectralSet_cone_inter
    (isClosed_le continuous_const L₁.continuous) hconv1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  have hA_sig : sigmaVec A = WithLp.toLp 2 ![2, 0] := by
    have hAc := mem_orderedNonnegCone_two (a := 2) (b := 0) (by norm_num) (by norm_num)
    rw [sigmaVec_diagonal_of_ordered hAc.1 hAc.2]; ext i; fin_cases i <;> rfl
  have hp_proj : p = specProj S hne hS (sigmaVec A) := by
    rw [eq_specProj_iff hne hS]; refine ⟨hpS, fun y hy ↦ ?_⟩
    have hy1 : (1 : ℝ) ≤ y 1 := by simpa [L₁] using hy.2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, PiLp.sub_apply, hA_sig, p]; norm_num; linarith
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
  let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let V₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := Matrix.diagonal ![1, -1]
  have hI₂ : I₂.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr (by simp [I₂])
  have hV₂ : V₂.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V₂, Matrix.mul_apply, Matrix.diagonal_apply]
  have hD₂e : (⟨I₂, ![2, 1], V₂⟩ : Matrix.CompactSVD 2 2 (min 2 2)).eval = X₂ := by
    rw [Matrix.CompactSVD.eval_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, I₂, V₂, X₂]
  have hX₁s : sigmaVec X₁ = p := by
    rw [sigmaVec_diagonal_of_ordered hp_cone.1 hp_cone.2]; ext i; fin_cases i <;> rfl
  have hX₂s : sigmaVec X₂ = p := by
    have hD₂ : (⟨I₂, ![2, 1], V₂⟩ : Matrix.CompactSVD 2 2 (min 2 2)).IsOrderedThinSVD X₂ :=
      ⟨⟨hI₂, hV₂, hp_cone.1, hD₂e.symm⟩, hp_cone.2⟩
    ext i; rw [sigmaVec_apply, ← hD₂.singularValues_eq i]
  have hmin₁ := (spectralProj_minimizer_iff hne hS A X₁).mpr ⟨hX₁s.trans hp_proj,
    (hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD X₁ A).mpr ⟨I₂, I₂, hI₂, hI₂,
      by rw [hX₁s]; simp [I₂, X₁, p], by rw [hA_sig]; simp [I₂, A]⟩⟩
  have hmin₂ := (spectralProj_minimizer_iff hne hS A X₂).mpr ⟨hX₂s.trans hp_proj,
    (hasSimultaneousFullSVD_iff_hasSimultaneousThinSVD X₂ A).mpr ⟨I₂, V₂, hI₂, hV₂,
      by rw [hX₂s]; exact hD₂e.symm, by
        rw [hA_sig]; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, I₂, V₂, A]⟩⟩
  exact ⟨S, hne, hS, A, X₁, X₂,
    fun i j hij ↦ by rw [hA_sig]; fin_cases i <;> fin_cases j <;> simp_all,
    by rw [hA_sig]; rfl, by rw [← hp_proj]; norm_num [p], hmin₁.1, hmin₂.1,
    fun h ↦ by have h11 := congrFun (congrFun h 1) 1; norm_num [X₁, X₂] at h11, hmin₁.2, hmin₂.2⟩

/-- Non-vacuity witness: a nontrivial nonempty admissible spectral set strictly inside the cone. -/
theorem exists_admissibleSpectralSet_fin_two :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
      S.Nonempty ∧ IsAdmissibleSpectralSet S ∧ S ≠ orderedNonnegCone 2 := by
  let L₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hconv0 : Convex ℝ {s : EuclideanSpace ℝ (Fin 2) | L₀ s ≤ 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢; nlinarith
  refine ⟨orderedNonnegCone 2 ∩ {s | L₀ s ≤ 1},
    ⟨0, ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩, by simp [L₀]⟩,
    isAdmissibleSpectralSet_cone_inter (isClosed_le L₀.continuous continuous_const) hconv0,
    fun heq ↦ ?_⟩
  have h20 := mem_orderedNonnegCone_two (a := 2) (b := 0) (by norm_num) (by norm_num)
  rw [← heq] at h20
  have hw0 : (2 : ℝ) ≤ 1 := by simpa [L₀] using h20.2
  norm_num at hw0

/-- Non-vacuity witness: a nontrivial matrix projection onto a proper admissible spectral set. -/
theorem exists_spectralMatrixProj_witness_fin_two :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2))) (hne : S.Nonempty) (hS : IsAdmissibleSpectralSet S)
      (A : Matrix (Fin 2) (Fin 2) ℝ),
      A ∉ spectralMatrixSet 2 2 S ∧
      spectralMatrixProj S hne hS A ∈ spectralMatrixSet 2 2 S ∧
      spectralMatrixProj S hne hS A ≠ A := by
  obtain ⟨S, hne, hS, hne_cone⟩ := exists_admissibleSpectralSet_fin_two
  obtain ⟨s, hs_cone, hs_not⟩ : ∃ s ∈ orderedNonnegCone 2, s ∉ S := by
    by_contra! hall; exact hne_cone (Set.Subset.antisymm hS.2.2.1 hall)
  obtain ⟨hs_nn, hs_anti⟩ := (mem_orderedNonnegCone_iff).mp hs_cone
  have hA_not : Matrix.diagonal s.ofLp ∉ spectralMatrixSet 2 2 S := by
    rw [mem_spectralMatrixSet_iff]
    simpa using (sigmaVec_diagonal_of_ordered hs_nn hs_anti).symm ▸ hs_not
  have hproj_mem := spectralMatrixProj_mem hne hS (Matrix.diagonal s.ofLp)
  exact ⟨S, hne, hS, Matrix.diagonal s.ofLp, hA_not, hproj_mem, fun heq ↦ hA_not (heq ▸ hproj_mem)⟩

end SpectralProjectionSection

end Papers.arxiv_2607_09254
