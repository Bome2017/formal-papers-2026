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

public import Papers.arxiv_2607_09254.SpectralProjection
public import TauCeti.Analysis.InnerProductSpace.KyFan

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Polyhedral Spectral Constraint Sets and Matrix Convexity Dichotomy

This module formalizes the seven concrete polyhedral spectral constraint sets in
`EuclideanSpace ℝ (Fin r)` and the convexity versus non-convexity dichotomy for their induced
matrix constraint sets `spectralMatrixSet m n S` inside `namespace Papers.arxiv_2607_09254`:

1. **Seven polyhedral spectral sets**: condition number `condNumSpectralSet`, spectral spread
   `spreadSpectralSet`, two-sided singular value box `boxSpectralSet` and `uniformBoxSpectralSet`,
   weighted nuclear-norm cap `weightedCapSpectralSet` (specializing to `nuclearNormSpectralSet`
   and `kyFanSpectralSet`), general linear inequalities `polyhedralSpectralSet`, Lipschitz
   successive-gap cap `lipschitzSpectralSet`, and spectral simplex `simplexSpectralSet`.
2. **Polyhedrality, admissibility, and nonemptiness**: every one of the seven sets is a convex
   polyhedron (`TauCeti.IsConvexPolyhedron`), closed, convex, contained in `orderedNonnegCone r`,
   admissible (`IsAdmissibleSpectralSet`), and nonempty under natural parameter hypotheses.
3. **Matrix convexity dichotomy**:
   * **Convexity for upper-bound constraints**: Ky Fan `k`-norm balls, nuclear norm balls, and
     weighted nuclear-norm balls with nonincreasing nonnegative weights (`Antitone w`) induce
     convex matrix sets (`convex_spectralMatrixSet_kyFan`,
     `convex_spectralMatrixSet_weightedCap_of_antitone`, `convex_spectralMatrixSet_nuclearNorm`).
   * **Necessary and sufficient weighted-cap characterization**: for `2 ≤ min m n`, `0 < c`, and
     strictly positive weights `∀ i, 0 < w i`, `spectralMatrixSet m n (weightedCapSpectralSet w c)`
     is convex if and only if `Antitone w` (`convex_spectralMatrixSet_weightedCap_iff`).
   * **Non-convexity for lower-bound constraints**: for `2 ≤ min m n`, the matrix sets induced by
     condition number (`1 ≤ κ`), uniform box (`0 < ℓ ≤ u`), spectral spread (`0 ≤ δ`), Lipschitz
     spectrum (`0 ≤ δ`), and spectral simplex (`0 < z`) are all non-convex.

## Main declarations

* `condNumSpectralSet`, `isConvexPolyhedron_condNumSpectralSet`,
  `isAdmissibleSpectralSet_condNumSpectralSet`, `condNumSpectralSet_nonempty`.
* `spreadSpectralSet`, `isConvexPolyhedron_spreadSpectralSet`,
  `isAdmissibleSpectralSet_spreadSpectralSet`, `spreadSpectralSet_nonempty`.
* `boxSpectralSet`, `uniformBoxSpectralSet`, `isConvexPolyhedron_boxSpectralSet`,
  `isAdmissibleSpectralSet_boxSpectralSet`, `boxSpectralSet_nonempty`,
  `uniformBoxSpectralSet_nonempty`.
* `weightedCapSpectralSet`, `nuclearNormSpectralSet`, `kyFanSpectralSet`,
  `isConvexPolyhedron_weightedCapSpectralSet`, `isAdmissibleSpectralSet_weightedCapSpectralSet`,
  `weightedCapSpectralSet_nonempty`.
* `polyhedralSpectralSet`, `isConvexPolyhedron_polyhedralSpectralSet`,
  `isAdmissibleSpectralSet_polyhedralSpectralSet`, `polyhedralSpectralSet_nonempty`.
* `lipschitzSpectralSet`, `mem_lipschitzSpectralSet_iff_abs`,
  `isConvexPolyhedron_lipschitzSpectralSet`, `isAdmissibleSpectralSet_lipschitzSpectralSet`,
  `lipschitzSpectralSet_nonempty`.
* `simplexSpectralSet`, `isConvexPolyhedron_simplexSpectralSet`,
  `isAdmissibleSpectralSet_simplexSpectralSet`, `simplexSpectralSet_nonempty`.
* `kyFanSum_toEuclideanLin_eq`, `convex_spectralMatrixSet_kyFan`,
  `convex_spectralMatrixSet_weightedCap_of_antitone`, `convex_spectralMatrixSet_nuclearNorm`,
  `convex_spectralMatrixSet_weightedCap_iff`, `not_convex_spectralMatrixSet_condNum`,
  `not_convex_spectralMatrixSet_uniformBox`, `not_convex_spectralMatrixSet_spread`,
  `not_convex_spectralMatrixSet_lipschitz`, `not_convex_spectralMatrixSet_simplex`.

## Source correspondence

Anchored to `paper.tex`:
* Section 3, items 1–7: `condNumSpectralSet`, `spreadSpectralSet`,
  `boxSpectralSet`, `weightedCapSpectralSet`, `nuclearNormSpectralSet`, `polyhedralSpectralSet`,
  `lipschitzSpectralSet`, `mem_lipschitzSpectralSet_iff_abs`, `simplexSpectralSet`.
* Section 1 ("A convexity caveat") and Appendix A: `kyFanSum_toEuclideanLin_eq`,
  `convex_spectralMatrixSet_kyFan`, `convex_spectralMatrixSet_weightedCap_of_antitone`,
  `convex_spectralMatrixSet_nuclearNorm`, `convex_spectralMatrixSet_weightedCap_iff`,
  `not_convex_spectralMatrixSet_condNum`, `not_convex_spectralMatrixSet_uniformBox`,
  `not_convex_spectralMatrixSet_spread`, `not_convex_spectralMatrixSet_lipschitz`,
  `not_convex_spectralMatrixSet_simplex`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2607_09254

/-! ### 1. The Seven Polyhedral Spectral Constraint Sets -/

section ConditionNumber

/-- The condition-number spectral set `{s ∈ orderedNonnegCone r | s_0 ≤ κ * s_{r-1}}`. -/
@[nolint defsWithUnderscore]
def condNumSpectralSet (r : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {s ∈ orderedNonnegCone r | ∀ (h0 : 0 < r), s ⟨0, h0⟩ ≤ κ * s ⟨r - 1, Nat.sub_lt h0 zero_lt_one⟩}

/-- Definitional expansion of `condNumSpectralSet`. -/
theorem condNumSpectralSet_def (r : ℕ) (κ : ℝ) :
    condNumSpectralSet r κ =
      {s ∈ orderedNonnegCone r |
        ∀ (h0 : 0 < r), s ⟨0, h0⟩ ≤ κ * s ⟨r - 1, Nat.sub_lt h0 zero_lt_one⟩} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `condNumSpectralSet`. -/
@[simp, grind =]
theorem mem_condNumSpectralSet_iff {r : ℕ} {κ : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ condNumSpectralSet r κ ↔
      s ∈ orderedNonnegCone r ∧
        ∀ (h0 : 0 < r), s ⟨0, h0⟩ ≤ κ * s ⟨r - 1, Nat.sub_lt h0 zero_lt_one⟩ := Iff.rfl

/-- `condNumSpectralSet r κ` is contained in `orderedNonnegCone r`. -/
theorem condNumSpectralSet_subset_orderedNonnegCone (r : ℕ) (κ : ℝ) :
    condNumSpectralSet r κ ⊆ orderedNonnegCone r := fun _ hs ↦ hs.1

private lemma sum_smul_proj_apply {r : ℕ} (w : Fin r → ℝ) (s : EuclideanSpace ℝ (Fin r)) :
    (∑ i : Fin r, w i • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).toContinuousAffineMap s =
      ∑ i : Fin r, w i * s i := by
  change (∑ i : Fin r, w i • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i) s = _
  simp [PiLp.proj_apply]

private noncomputable def condNumAffine (r : ℕ) (κ : ℝ) (h0 : PLift (0 < r)) :
    EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) ⟨0, h0.down⟩ -
    κ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r)
      ⟨r - 1, Nat.sub_lt h0.down zero_lt_one⟩).toContinuousAffineMap

/-- `condNumSpectralSet r κ` is a convex polyhedron. -/
theorem isConvexPolyhedron_condNumSpectralSet (r : ℕ) (κ : ℝ) :
    TauCeti.IsConvexPolyhedron (condNumSpectralSet r κ) := by
  have hset : condNumSpectralSet r κ =
      orderedNonnegCone r ∩ {s | ∀ h0 : PLift (0 < r), condNumAffine r κ h0 s ≤ 0} := by
    ext s
    simp only [mem_condNumSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h0 ↦ sub_nonpos.mpr (h2 h0.down)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h0 ↦ sub_nonpos.mp (h2 (PLift.up h0))⟩⟩
  rw [hset]
  exact (isConvexPolyhedron_orderedNonnegCone r).inter
    (TauCeti.isConvexPolyhedron_setOf_forall (condNumAffine r κ))

/-- `condNumSpectralSet r κ` is closed. -/
theorem isClosed_condNumSpectralSet (r : ℕ) (κ : ℝ) : IsClosed (condNumSpectralSet r κ) :=
  (isConvexPolyhedron_condNumSpectralSet r κ).isClosed

/-- `condNumSpectralSet r κ` is convex. -/
theorem convex_condNumSpectralSet (r : ℕ) (κ : ℝ) : Convex ℝ (condNumSpectralSet r κ) :=
  (isConvexPolyhedron_condNumSpectralSet r κ).convex

/-- `condNumSpectralSet r κ` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_condNumSpectralSet (r : ℕ) (κ : ℝ) :
    IsAdmissibleSpectralSet (condNumSpectralSet r κ) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨isClosed_condNumSpectralSet r κ, convex_condNumSpectralSet r κ,
      condNumSpectralSet_subset_orderedNonnegCone r κ⟩

/-- `condNumSpectralSet r κ` is nonempty, containing `0`. -/
theorem condNumSpectralSet_nonempty (r : ℕ) (κ : ℝ) : (condNumSpectralSet r κ).Nonempty :=
  ⟨0, ⟨fun _ ↦ le_rfl, antitone_const⟩, fun _ ↦ by simp⟩

end ConditionNumber

section SpectralSpread

/-- The spectral-spread set `{s ∈ orderedNonnegCone r | s_0 - s_{r-1} ≤ δ}`. -/
@[nolint defsWithUnderscore]
def spreadSpectralSet (r : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {s ∈ orderedNonnegCone r | ∀ (h0 : 0 < r), s ⟨0, h0⟩ - s ⟨r - 1, Nat.sub_lt h0 zero_lt_one⟩ ≤ δ}

/-- Definitional expansion of `spreadSpectralSet`. -/
theorem spreadSpectralSet_def (r : ℕ) (δ : ℝ) :
    spreadSpectralSet r δ =
      {s ∈ orderedNonnegCone r |
        ∀ (h0 : 0 < r), s ⟨0, h0⟩ - s ⟨r - 1, Nat.sub_lt h0 zero_lt_one⟩ ≤ δ} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `spreadSpectralSet`. -/
@[simp, grind =]
theorem mem_spreadSpectralSet_iff {r : ℕ} {δ : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ spreadSpectralSet r δ ↔
      s ∈ orderedNonnegCone r ∧
        ∀ (h0 : 0 < r), s ⟨0, h0⟩ - s ⟨r - 1, Nat.sub_lt h0 zero_lt_one⟩ ≤ δ := Iff.rfl

/-- `spreadSpectralSet r δ` is contained in `orderedNonnegCone r`. -/
theorem spreadSpectralSet_subset_orderedNonnegCone (r : ℕ) (δ : ℝ) :
    spreadSpectralSet r δ ⊆ orderedNonnegCone r := fun _ hs ↦ hs.1

private noncomputable def spreadAffine (r : ℕ) (δ : ℝ) (h0 : PLift (0 < r)) :
    EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) ⟨0, h0.down⟩ -
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r)
      ⟨r - 1, Nat.sub_lt h0.down zero_lt_one⟩).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) δ

/-- `spreadSpectralSet r δ` is a convex polyhedron. -/
theorem isConvexPolyhedron_spreadSpectralSet (r : ℕ) (δ : ℝ) :
    TauCeti.IsConvexPolyhedron (spreadSpectralSet r δ) := by
  have hset : spreadSpectralSet r δ =
      orderedNonnegCone r ∩ {s | ∀ h0 : PLift (0 < r), spreadAffine r δ h0 s ≤ 0} := by
    ext s
    simp only [mem_spreadSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h0 ↦ sub_nonpos.mpr (h2 h0.down)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h0 ↦ sub_nonpos.mp (h2 (PLift.up h0))⟩⟩
  rw [hset]
  exact (isConvexPolyhedron_orderedNonnegCone r).inter
    (TauCeti.isConvexPolyhedron_setOf_forall (spreadAffine r δ))

/-- `spreadSpectralSet r δ` is closed. -/
theorem isClosed_spreadSpectralSet (r : ℕ) (δ : ℝ) : IsClosed (spreadSpectralSet r δ) :=
  (isConvexPolyhedron_spreadSpectralSet r δ).isClosed

/-- `spreadSpectralSet r δ` is convex. -/
theorem convex_spreadSpectralSet (r : ℕ) (δ : ℝ) : Convex ℝ (spreadSpectralSet r δ) :=
  (isConvexPolyhedron_spreadSpectralSet r δ).convex

/-- `spreadSpectralSet r δ` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_spreadSpectralSet (r : ℕ) (δ : ℝ) :
    IsAdmissibleSpectralSet (spreadSpectralSet r δ) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨isClosed_spreadSpectralSet r δ, convex_spreadSpectralSet r δ,
      spreadSpectralSet_subset_orderedNonnegCone r δ⟩

/-- For `0 ≤ δ`, `spreadSpectralSet r δ` is nonempty, containing `0`. -/
theorem spreadSpectralSet_nonempty {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (spreadSpectralSet r δ).Nonempty :=
  ⟨0, ⟨fun _ ↦ le_rfl, antitone_const⟩, fun _ ↦ by simpa using hδ⟩

end SpectralSpread

section SingularValueBox

/-- The two-sided singular-value box `{s ∈ orderedNonnegCone r | ∀ i, ℓ i ≤ s i ∧ s i ≤ u i}`. -/
@[nolint defsWithUnderscore]
def boxSpectralSet {r : ℕ} (ℓ u : Fin r → ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {s ∈ orderedNonnegCone r | ∀ i, ℓ i ≤ s i ∧ s i ≤ u i}

/-- Definitional expansion of `boxSpectralSet`. -/
theorem boxSpectralSet_def {r : ℕ} (ℓ u : Fin r → ℝ) :
    boxSpectralSet ℓ u = {s ∈ orderedNonnegCone r | ∀ i, ℓ i ≤ s i ∧ s i ≤ u i} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `boxSpectralSet`. -/
@[simp, grind =]
theorem mem_boxSpectralSet_iff {r : ℕ} {ℓ u : Fin r → ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ boxSpectralSet ℓ u ↔ s ∈ orderedNonnegCone r ∧ ∀ i, ℓ i ≤ s i ∧ s i ≤ u i := Iff.rfl

/-- The uniform singular-value box `{s ∈ orderedNonnegCone r | ∀ i, ℓ ≤ s i ∧ s i ≤ u}`. -/
@[nolint defsWithUnderscore]
def uniformBoxSpectralSet (r : ℕ) (ℓ u : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  boxSpectralSet (fun _ ↦ ℓ) (fun _ ↦ u)

/-- Definitional expansion of `uniformBoxSpectralSet`. -/
theorem uniformBoxSpectralSet_def (r : ℕ) (ℓ u : ℝ) :
    uniformBoxSpectralSet r ℓ u = boxSpectralSet (fun _ ↦ ℓ) (fun _ ↦ u) :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `uniformBoxSpectralSet`. -/
@[simp, grind =]
theorem mem_uniformBoxSpectralSet_iff {r : ℕ} {ℓ u : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ uniformBoxSpectralSet r ℓ u ↔ s ∈ orderedNonnegCone r ∧ ∀ i, ℓ ≤ s i ∧ s i ≤ u := Iff.rfl

/-- `boxSpectralSet ℓ u` is contained in `orderedNonnegCone r`. -/
theorem boxSpectralSet_subset_orderedNonnegCone {r : ℕ} (ℓ u : Fin r → ℝ) :
    boxSpectralSet ℓ u ⊆ orderedNonnegCone r := fun _ hs ↦ hs.1

private noncomputable def boxAffine {r : ℕ} (ℓ u : Fin r → ℝ) :
    Fin r ⊕ Fin r → (EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ)
  | Sum.inl i =>
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) (ℓ i) -
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).toContinuousAffineMap
  | Sum.inr i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) (u i)

/-- `boxSpectralSet ℓ u` is a convex polyhedron. -/
theorem isConvexPolyhedron_boxSpectralSet {r : ℕ} (ℓ u : Fin r → ℝ) :
    TauCeti.IsConvexPolyhedron (boxSpectralSet ℓ u) := by
  have hset : boxSpectralSet ℓ u =
      orderedNonnegCone r ∩ {s | ∀ idx, boxAffine ℓ u idx s ≤ 0} := by
    ext s
    simp only [mem_boxSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.forall,
      forall_and]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · refine forall_congr' fun i ↦ ?_
      change ℓ i ≤ s i ↔ ℓ i - s i ≤ 0
      exact sub_nonpos.symm
    · refine forall_congr' fun i ↦ ?_
      change s i ≤ u i ↔ s i - u i ≤ 0
      exact sub_nonpos.symm
  rw [hset]
  exact (isConvexPolyhedron_orderedNonnegCone r).inter
    (TauCeti.isConvexPolyhedron_setOf_forall (boxAffine ℓ u))

/-- `boxSpectralSet ℓ u` is closed. -/
theorem isClosed_boxSpectralSet {r : ℕ} (ℓ u : Fin r → ℝ) : IsClosed (boxSpectralSet ℓ u) :=
  (isConvexPolyhedron_boxSpectralSet ℓ u).isClosed

/-- `boxSpectralSet ℓ u` is convex. -/
theorem convex_boxSpectralSet {r : ℕ} (ℓ u : Fin r → ℝ) : Convex ℝ (boxSpectralSet ℓ u) :=
  (isConvexPolyhedron_boxSpectralSet ℓ u).convex

/-- `boxSpectralSet ℓ u` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_boxSpectralSet {r : ℕ} (ℓ u : Fin r → ℝ) :
    IsAdmissibleSpectralSet (boxSpectralSet ℓ u) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨isClosed_boxSpectralSet ℓ u, convex_boxSpectralSet ℓ u,
      boxSpectralSet_subset_orderedNonnegCone ℓ u⟩

/-- `boxSpectralSet ℓ u` is nonempty whenever `u` is nonnegative, antitone, and dominates `ℓ`. -/
theorem boxSpectralSet_nonempty {r : ℕ} {ℓ u : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hlu : ∀ i, ℓ i ≤ u i) (hanti : Antitone u) : (boxSpectralSet ℓ u).Nonempty :=
  ⟨WithLp.toLp 2 u, ⟨hu, hanti⟩, fun i ↦ ⟨hlu i, le_rfl⟩⟩

/-- `uniformBoxSpectralSet r ℓ u` is a convex polyhedron. -/
theorem isConvexPolyhedron_uniformBoxSpectralSet (r : ℕ) (ℓ u : ℝ) :
    TauCeti.IsConvexPolyhedron (uniformBoxSpectralSet r ℓ u) :=
  isConvexPolyhedron_boxSpectralSet _ _

/-- `uniformBoxSpectralSet r ℓ u` is closed. -/
theorem isClosed_uniformBoxSpectralSet (r : ℕ) (ℓ u : ℝ) : IsClosed (uniformBoxSpectralSet r ℓ u) :=
  isClosed_boxSpectralSet _ _

/-- `uniformBoxSpectralSet r ℓ u` is convex. -/
theorem convex_uniformBoxSpectralSet (r : ℕ) (ℓ u : ℝ) : Convex ℝ (uniformBoxSpectralSet r ℓ u) :=
  convex_boxSpectralSet _ _

/-- `uniformBoxSpectralSet r ℓ u` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_uniformBoxSpectralSet (r : ℕ) (ℓ u : ℝ) :
    IsAdmissibleSpectralSet (uniformBoxSpectralSet r ℓ u) :=
  isAdmissibleSpectralSet_boxSpectralSet _ _

/-- `uniformBoxSpectralSet r ℓ u` is nonempty whenever `0 ≤ u` and `ℓ ≤ u`. -/
theorem uniformBoxSpectralSet_nonempty (r : ℕ) {ℓ u : ℝ} (hu : 0 ≤ u) (hlu : ℓ ≤ u) :
    (uniformBoxSpectralSet r ℓ u).Nonempty :=
  boxSpectralSet_nonempty (fun _ ↦ hu) (fun _ ↦ hlu) antitone_const

end SingularValueBox

section WeightedCap

/-- The weighted nuclear-norm cap `{s ∈ orderedNonnegCone r | ∑ i, w i * s i ≤ c}`. -/
@[nolint defsWithUnderscore]
def weightedCapSpectralSet {r : ℕ} (w : Fin r → ℝ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {s ∈ orderedNonnegCone r | ∑ i, w i * s i ≤ c}

/-- Definitional expansion of `weightedCapSpectralSet`. -/
theorem weightedCapSpectralSet_def {r : ℕ} (w : Fin r → ℝ) (c : ℝ) :
    weightedCapSpectralSet w c = {s ∈ orderedNonnegCone r | ∑ i, w i * s i ≤ c} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `weightedCapSpectralSet`. -/
@[simp, grind =]
theorem mem_weightedCapSpectralSet_iff {r : ℕ} {w : Fin r → ℝ} {c : ℝ}
    {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ weightedCapSpectralSet w c ↔ s ∈ orderedNonnegCone r ∧ ∑ i, w i * s i ≤ c := Iff.rfl

/-- The nuclear-norm spectral ball `{s ∈ orderedNonnegCone r | ∑ i, s i ≤ c}`. -/
@[nolint defsWithUnderscore]
def nuclearNormSpectralSet (r : ℕ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  weightedCapSpectralSet (fun _ : Fin r ↦ (1 : ℝ)) c

/-- Definitional expansion of `nuclearNormSpectralSet`. -/
theorem nuclearNormSpectralSet_def (r : ℕ) (c : ℝ) :
    nuclearNormSpectralSet r c = weightedCapSpectralSet (fun _ : Fin r ↦ (1 : ℝ)) c :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `nuclearNormSpectralSet`. -/
@[simp, grind =]
theorem mem_nuclearNormSpectralSet_iff {r : ℕ} {c : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ nuclearNormSpectralSet r c ↔ s ∈ orderedNonnegCone r ∧ ∑ i, s i ≤ c := by
  simp [nuclearNormSpectralSet_def]

/-- The Ky Fan `k`-norm spectral ball `{s ∈ orderedNonnegCone r | ∑_{i < k} s i ≤ c}`. -/
@[nolint defsWithUnderscore]
def kyFanSpectralSet (r k : ℕ) (c : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  weightedCapSpectralSet (fun i : Fin r ↦ if i.1 < k then (1 : ℝ) else 0) c

/-- Definitional expansion of `kyFanSpectralSet`. -/
theorem kyFanSpectralSet_def (r k : ℕ) (c : ℝ) :
    kyFanSpectralSet r k c =
      weightedCapSpectralSet (fun i : Fin r ↦ if i.1 < k then (1 : ℝ) else 0) c :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `kyFanSpectralSet`. -/
@[simp, grind =]
theorem mem_kyFanSpectralSet_iff {r k : ℕ} {c : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ kyFanSpectralSet r k c ↔
      s ∈ orderedNonnegCone r ∧ (∑ i : Fin r, if i.1 < k then s i else 0) ≤ c := by
  simp [kyFanSpectralSet_def, ite_mul]

/-- `weightedCapSpectralSet w c` is contained in `orderedNonnegCone r`. -/
theorem weightedCapSpectralSet_subset_orderedNonnegCone {r : ℕ} (w : Fin r → ℝ) (c : ℝ) :
    weightedCapSpectralSet w c ⊆ orderedNonnegCone r := fun _ hs ↦ hs.1

private noncomputable def weightedCapAffine {r : ℕ} (w : Fin r → ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ :=
  (∑ i : Fin r, w i • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) c

/-- `weightedCapSpectralSet w c` is a convex polyhedron. -/
theorem isConvexPolyhedron_weightedCapSpectralSet {r : ℕ} (w : Fin r → ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron (weightedCapSpectralSet w c) := by
  have hset : weightedCapSpectralSet w c =
      orderedNonnegCone r ∩ {s | weightedCapAffine w c s ≤ 0} := by
    ext s
    simp only [mem_weightedCapSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      weightedCapAffine, ContinuousAffineMap.sub_apply, sum_smul_proj_apply]
    exact and_congr_right fun _ ↦ sub_nonpos.symm
  rw [hset]
  exact (isConvexPolyhedron_orderedNonnegCone r).inter
    (TauCeti.isConvexPolyhedron_setOf_le (weightedCapAffine w c))

/-- `weightedCapSpectralSet w c` is closed. -/
theorem isClosed_weightedCapSpectralSet {r : ℕ} (w : Fin r → ℝ) (c : ℝ) :
    IsClosed (weightedCapSpectralSet w c) :=
  (isConvexPolyhedron_weightedCapSpectralSet w c).isClosed

/-- `weightedCapSpectralSet w c` is convex. -/
theorem convex_weightedCapSpectralSet {r : ℕ} (w : Fin r → ℝ) (c : ℝ) :
    Convex ℝ (weightedCapSpectralSet w c) :=
  (isConvexPolyhedron_weightedCapSpectralSet w c).convex

/-- `weightedCapSpectralSet w c` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_weightedCapSpectralSet {r : ℕ} (w : Fin r → ℝ) (c : ℝ) :
    IsAdmissibleSpectralSet (weightedCapSpectralSet w c) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨isClosed_weightedCapSpectralSet w c, convex_weightedCapSpectralSet w c,
      weightedCapSpectralSet_subset_orderedNonnegCone w c⟩

/-- For `0 ≤ c`, `weightedCapSpectralSet w c` is nonempty, containing `0`. -/
theorem weightedCapSpectralSet_nonempty {r : ℕ} (w : Fin r → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (weightedCapSpectralSet w c).Nonempty :=
  ⟨0, ⟨fun _ ↦ le_rfl, antitone_const⟩, by simpa using hc⟩

/-- `nuclearNormSpectralSet r c` is a convex polyhedron. -/
theorem isConvexPolyhedron_nuclearNormSpectralSet (r : ℕ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron (nuclearNormSpectralSet r c) :=
  isConvexPolyhedron_weightedCapSpectralSet _ c

/-- `nuclearNormSpectralSet r c` is closed. -/
theorem isClosed_nuclearNormSpectralSet (r : ℕ) (c : ℝ) : IsClosed (nuclearNormSpectralSet r c) :=
  isClosed_weightedCapSpectralSet _ c

/-- `nuclearNormSpectralSet r c` is convex. -/
theorem convex_nuclearNormSpectralSet (r : ℕ) (c : ℝ) : Convex ℝ (nuclearNormSpectralSet r c) :=
  convex_weightedCapSpectralSet _ c

/-- `nuclearNormSpectralSet r c` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_nuclearNormSpectralSet (r : ℕ) (c : ℝ) :
    IsAdmissibleSpectralSet (nuclearNormSpectralSet r c) :=
  isAdmissibleSpectralSet_weightedCapSpectralSet _ c

/-- For `0 ≤ c`, `nuclearNormSpectralSet r c` is nonempty, containing `0`. -/
theorem nuclearNormSpectralSet_nonempty (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (nuclearNormSpectralSet r c).Nonempty :=
  weightedCapSpectralSet_nonempty _ hc

/-- `kyFanSpectralSet r k c` is a convex polyhedron. -/
theorem isConvexPolyhedron_kyFanSpectralSet (r k : ℕ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron (kyFanSpectralSet r k c) :=
  isConvexPolyhedron_weightedCapSpectralSet _ c

/-- `kyFanSpectralSet r k c` is closed. -/
theorem isClosed_kyFanSpectralSet (r k : ℕ) (c : ℝ) : IsClosed (kyFanSpectralSet r k c) :=
  isClosed_weightedCapSpectralSet _ c

/-- `kyFanSpectralSet r k c` is convex. -/
theorem convex_kyFanSpectralSet (r k : ℕ) (c : ℝ) : Convex ℝ (kyFanSpectralSet r k c) :=
  convex_weightedCapSpectralSet _ c

/-- `kyFanSpectralSet r k c` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_kyFanSpectralSet (r k : ℕ) (c : ℝ) :
    IsAdmissibleSpectralSet (kyFanSpectralSet r k c) :=
  isAdmissibleSpectralSet_weightedCapSpectralSet _ c

/-- For `0 ≤ c`, `kyFanSpectralSet r k c` is nonempty, containing `0`. -/
theorem kyFanSpectralSet_nonempty (r k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (kyFanSpectralSet r k c).Nonempty :=
  weightedCapSpectralSet_nonempty _ hc

end WeightedCap

section ArbitraryPolyhedron

/-- The general polyhedral spectral set `{s ∈ orderedNonnegCone r | ∀ j, (L *ᵥ s) j ≤ b j}`. -/
@[nolint defsWithUnderscore]
def polyhedralSpectralSet {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ) (b : Fin p → ℝ) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  {s ∈ orderedNonnegCone r | ∀ j, (L *ᵥ s.ofLp) j ≤ b j}

/-- Definitional expansion of `polyhedralSpectralSet`. -/
theorem polyhedralSpectralSet_def {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ) (b : Fin p → ℝ) :
    polyhedralSpectralSet L b = {s ∈ orderedNonnegCone r | ∀ j, (L *ᵥ s.ofLp) j ≤ b j} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `polyhedralSpectralSet`. -/
@[simp, grind =]
theorem mem_polyhedralSpectralSet_iff {p r : ℕ} {L : Matrix (Fin p) (Fin r) ℝ} {b : Fin p → ℝ}
    {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ polyhedralSpectralSet L b ↔ s ∈ orderedNonnegCone r ∧ ∀ j, (L *ᵥ s.ofLp) j ≤ b j := Iff.rfl

/-- `polyhedralSpectralSet L b` is contained in `orderedNonnegCone r`. -/
theorem polyhedralSpectralSet_subset_orderedNonnegCone {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ)
    (b : Fin p → ℝ) : polyhedralSpectralSet L b ⊆ orderedNonnegCone r := fun _ hs ↦ hs.1

private noncomputable def polyhedralRowAffine {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ)
    (b : Fin p → ℝ) (j : Fin p) : EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ :=
  (∑ i : Fin r, L j i • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) (b j)

/-- `polyhedralSpectralSet L b` is a convex polyhedron. -/
theorem isConvexPolyhedron_polyhedralSpectralSet {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ)
    (b : Fin p → ℝ) : TauCeti.IsConvexPolyhedron (polyhedralSpectralSet L b) := by
  have hset : polyhedralSpectralSet L b =
      orderedNonnegCone r ∩ {s | ∀ j : Fin p, polyhedralRowAffine L b j s ≤ 0} := by
    ext s
    simp only [mem_polyhedralSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      polyhedralRowAffine, ContinuousAffineMap.sub_apply, sum_smul_proj_apply,
      Matrix.mulVec, dotProduct]
    exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ sub_nonpos.symm
  rw [hset]
  exact (isConvexPolyhedron_orderedNonnegCone r).inter
    (TauCeti.isConvexPolyhedron_setOf_forall (polyhedralRowAffine L b))

/-- `polyhedralSpectralSet L b` is closed. -/
theorem isClosed_polyhedralSpectralSet {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ) (b : Fin p → ℝ) :
    IsClosed (polyhedralSpectralSet L b) :=
  (isConvexPolyhedron_polyhedralSpectralSet L b).isClosed

/-- `polyhedralSpectralSet L b` is convex. -/
theorem convex_polyhedralSpectralSet {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ) (b : Fin p → ℝ) :
    Convex ℝ (polyhedralSpectralSet L b) :=
  (isConvexPolyhedron_polyhedralSpectralSet L b).convex

/-- `polyhedralSpectralSet L b` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_polyhedralSpectralSet {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ)
    (b : Fin p → ℝ) : IsAdmissibleSpectralSet (polyhedralSpectralSet L b) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨isClosed_polyhedralSpectralSet L b, convex_polyhedralSpectralSet L b,
      polyhedralSpectralSet_subset_orderedNonnegCone L b⟩

/-- When `∀ j, 0 ≤ b j`, `polyhedralSpectralSet L b` is nonempty, containing `0`. -/
theorem polyhedralSpectralSet_nonempty {p r : ℕ} (L : Matrix (Fin p) (Fin r) ℝ) {b : Fin p → ℝ}
    (hb : ∀ j, 0 ≤ b j) : (polyhedralSpectralSet L b).Nonempty :=
  ⟨0, ⟨fun _ ↦ le_rfl, antitone_const⟩, fun j ↦ by simpa using hb j⟩

end ArbitraryPolyhedron

section LipschitzSpectrum

/-- The Lipschitz-spectrum set `{s ∈ orderedNonnegCone r | ∀ i, i + 1 < r → s_i - s_{i+1} ≤ δ}`. -/
@[nolint defsWithUnderscore]
def lipschitzSpectralSet (r : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {s ∈ orderedNonnegCone r |
    ∀ (i : ℕ) (hi : i + 1 < r), s ⟨i, Nat.lt_of_succ_lt hi⟩ - s ⟨i + 1, hi⟩ ≤ δ}

/-- Definitional expansion of `lipschitzSpectralSet`. -/
theorem lipschitzSpectralSet_def (r : ℕ) (δ : ℝ) :
    lipschitzSpectralSet r δ =
      {s ∈ orderedNonnegCone r |
        ∀ (i : ℕ) (hi : i + 1 < r), s ⟨i, Nat.lt_of_succ_lt hi⟩ - s ⟨i + 1, hi⟩ ≤ δ} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `lipschitzSpectralSet`. -/
@[simp, grind =]
theorem mem_lipschitzSpectralSet_iff {r : ℕ} {δ : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ lipschitzSpectralSet r δ ↔
      s ∈ orderedNonnegCone r ∧
        ∀ (i : ℕ) (hi : i + 1 < r), s ⟨i, Nat.lt_of_succ_lt hi⟩ - s ⟨i + 1, hi⟩ ≤ δ := Iff.rfl

/-- On `orderedNonnegCone r`, successive gaps `s_i - s_{i+1}` are nonnegative, so
`lipschitzSpectralSet r δ` equals `{s ∈ orderedNonnegCone r | ∀ i, |s_i - s_{i+1}| ≤ δ}`. -/
theorem mem_lipschitzSpectralSet_iff_abs {r : ℕ} {δ : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ lipschitzSpectralSet r δ ↔
      s ∈ orderedNonnegCone r ∧
        ∀ (i : ℕ) (hi : i + 1 < r), |s ⟨i, Nat.lt_of_succ_lt hi⟩ - s ⟨i + 1, hi⟩| ≤ δ := by
  rw [mem_lipschitzSpectralSet_iff]
  refine and_congr_right fun hs ↦ forall₂_congr fun i hi ↦ ?_
  have hdiff : 0 ≤ s ⟨i, Nat.lt_of_succ_lt hi⟩ - s ⟨i + 1, hi⟩ :=
    sub_nonneg.mpr (hs.2 (Fin.le_iff_val_le_val.mpr (Nat.le_succ i)))
  rw [abs_of_nonneg hdiff]

/-- `lipschitzSpectralSet r δ` is contained in `orderedNonnegCone r`. -/
theorem lipschitzSpectralSet_subset_orderedNonnegCone (r : ℕ) (δ : ℝ) :
    lipschitzSpectralSet r δ ⊆ orderedNonnegCone r := fun _ hs ↦ hs.1

private noncomputable def lipschitzGapAffine (r : ℕ) (δ : ℝ) (idx : {i : ℕ // i + 1 < r}) :
    EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) ⟨idx.1, Nat.lt_of_succ_lt idx.2⟩ -
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) ⟨idx.1 + 1, idx.2⟩).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) δ

/-- `lipschitzSpectralSet r δ` is a convex polyhedron. -/
theorem isConvexPolyhedron_lipschitzSpectralSet (r : ℕ) (δ : ℝ) :
    TauCeti.IsConvexPolyhedron (lipschitzSpectralSet r δ) := by
  have : Finite {i : ℕ // i + 1 < r} :=
    Finite.of_injective
      (fun idx : {i : ℕ // i + 1 < r} ↦ (⟨idx.1, Nat.lt_of_succ_lt idx.2⟩ : Fin r))
      fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)
  have hset : lipschitzSpectralSet r δ =
      orderedNonnegCone r ∩
        {s | ∀ idx : {i : ℕ // i + 1 < r}, lipschitzGapAffine r δ idx s ≤ 0} := by
    ext s
    simp only [mem_lipschitzSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    refine ⟨fun h idx ↦ sub_nonpos.mpr (h idx.1 idx.2),
      fun h i hi ↦ sub_nonpos.mp (h ⟨i, hi⟩)⟩
  rw [hset]
  exact (isConvexPolyhedron_orderedNonnegCone r).inter
    (TauCeti.isConvexPolyhedron_setOf_forall (lipschitzGapAffine r δ))

/-- `lipschitzSpectralSet r δ` is closed. -/
theorem isClosed_lipschitzSpectralSet (r : ℕ) (δ : ℝ) : IsClosed (lipschitzSpectralSet r δ) :=
  (isConvexPolyhedron_lipschitzSpectralSet r δ).isClosed

/-- `lipschitzSpectralSet r δ` is convex. -/
theorem convex_lipschitzSpectralSet (r : ℕ) (δ : ℝ) : Convex ℝ (lipschitzSpectralSet r δ) :=
  (isConvexPolyhedron_lipschitzSpectralSet r δ).convex

/-- `lipschitzSpectralSet r δ` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_lipschitzSpectralSet (r : ℕ) (δ : ℝ) :
    IsAdmissibleSpectralSet (lipschitzSpectralSet r δ) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨isClosed_lipschitzSpectralSet r δ, convex_lipschitzSpectralSet r δ,
      lipschitzSpectralSet_subset_orderedNonnegCone r δ⟩

/-- For `0 ≤ δ`, `lipschitzSpectralSet r δ` is nonempty, containing `0`. -/
theorem lipschitzSpectralSet_nonempty {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (lipschitzSpectralSet r δ).Nonempty :=
  ⟨0, ⟨fun _ ↦ le_rfl, antitone_const⟩, fun _ _ ↦ by simpa using hδ⟩

end LipschitzSpectrum

section SpectralSimplex

/-- The spectral simplex `{s ∈ orderedNonnegCone r | ∑ i, s i = z}`. -/
@[nolint defsWithUnderscore]
def simplexSpectralSet (r : ℕ) (z : ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {s ∈ orderedNonnegCone r | ∑ i, s i = z}

/-- Definitional expansion of `simplexSpectralSet`. -/
theorem simplexSpectralSet_def (r : ℕ) (z : ℝ) :
    simplexSpectralSet r z = {s ∈ orderedNonnegCone r | ∑ i, s i = z} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `simplexSpectralSet`. -/
@[simp, grind =]
theorem mem_simplexSpectralSet_iff {r : ℕ} {z : ℝ} {s : EuclideanSpace ℝ (Fin r)} :
    s ∈ simplexSpectralSet r z ↔ s ∈ orderedNonnegCone r ∧ ∑ i, s i = z := Iff.rfl

/-- `simplexSpectralSet r z` is contained in `orderedNonnegCone r`. -/
theorem simplexSpectralSet_subset_orderedNonnegCone (r : ℕ) (z : ℝ) :
    simplexSpectralSet r z ⊆ orderedNonnegCone r := fun _ hs ↦ hs.1

private noncomputable def simplexSumAffine (r : ℕ) (z : ℝ) :
    EuclideanSpace ℝ (Fin r) →ᴬ[ℝ] ℝ :=
  (∑ i : Fin r, (1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin r) i).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) z

/-- `simplexSpectralSet r z` is a convex polyhedron. -/
theorem isConvexPolyhedron_simplexSpectralSet (r : ℕ) (z : ℝ) :
    TauCeti.IsConvexPolyhedron (simplexSpectralSet r z) := by
  have hset : simplexSpectralSet r z =
      (orderedNonnegCone r ∩ {s | simplexSumAffine r z s ≤ 0}) ∩
        {s | (-simplexSumAffine r z) s ≤ 0} := by
    ext s
    simp only [mem_simplexSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      simplexSumAffine, ContinuousAffineMap.sub_apply, ContinuousAffineMap.neg_apply,
      sum_smul_proj_apply, one_mul]
    change s ∈ orderedNonnegCone r ∧ ∑ x, s.ofLp x = z ↔
      (s ∈ orderedNonnegCone r ∧ ∑ x, s.ofLp x - z ≤ 0) ∧ -(∑ x, s.ofLp x - z) ≤ 0
    rw [sub_nonpos, neg_nonpos, sub_nonneg, le_antisymm_iff]
    tauto
  rw [hset]
  exact ((isConvexPolyhedron_orderedNonnegCone r).inter
    (TauCeti.isConvexPolyhedron_setOf_le (simplexSumAffine r z))).inter
    (TauCeti.isConvexPolyhedron_setOf_le (-simplexSumAffine r z))

/-- `simplexSpectralSet r z` is closed. -/
theorem isClosed_simplexSpectralSet (r : ℕ) (z : ℝ) : IsClosed (simplexSpectralSet r z) :=
  (isConvexPolyhedron_simplexSpectralSet r z).isClosed

/-- `simplexSpectralSet r z` is convex. -/
theorem convex_simplexSpectralSet (r : ℕ) (z : ℝ) : Convex ℝ (simplexSpectralSet r z) :=
  (isConvexPolyhedron_simplexSpectralSet r z).convex

/-- `simplexSpectralSet r z` is an admissible spectral set. -/
theorem isAdmissibleSpectralSet_simplexSpectralSet (r : ℕ) (z : ℝ) :
    IsAdmissibleSpectralSet (simplexSpectralSet r z) :=
  (isAdmissibleSpectralSet_iff _).mpr
    ⟨isClosed_simplexSpectralSet r z, convex_simplexSpectralSet r z,
      simplexSpectralSet_subset_orderedNonnegCone r z⟩

/-- `simplexSpectralSet r z` is nonempty when `r = 0 ∧ z = 0` or `0 < r ∧ 0 ≤ z`. -/
theorem simplexSpectralSet_nonempty {r : ℕ} {z : ℝ} (hrz : (r = 0 ∧ z = 0) ∨ (0 < r ∧ 0 ≤ z)) :
    (simplexSpectralSet r z).Nonempty := by
  rcases hrz with ⟨rfl, rfl⟩ | ⟨hr, hz⟩
  · exact ⟨0, ⟨fun i ↦ Fin.elim0 i, antitone_const⟩, by simp⟩
  · refine ⟨WithLp.toLp 2 (fun i : Fin r ↦ if i = ⟨0, hr⟩ then z else 0),
      ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact hz
      · exact le_rfl
    · intro i j hij
      dsimp only
      split_ifs with hj hi hi
      · exact le_rfl
      · exfalso
        have h0 : i ≤ ⟨0, hr⟩ := hij.trans (le_of_eq hj)
        exact hi (Fin.ext (Nat.eq_zero_of_le_zero h0))
      · exact hz
      · exact le_rfl
    · simp

end SpectralSimplex

/-! ### 2. Convexity of Induced Matrix Sets for Upper-Bound Constraints -/

section MatrixConvexity

/-- The Ky Fan `k`-sum of `Matrix.toEuclideanLin X` equals the sum of the top `k` components of
`sigmaVec X`. -/
theorem kyFanSum_toEuclideanLin_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (Matrix.toEuclideanLin X).kyFanSum k =
      ∑ i : Fin (min m n), if i.1 < k then sigmaVec X i else 0 := by
  simp_rw [sigmaVec_apply]
  rw [LinearMap.kyFanSum_def, Fin.sum_univ_eq_sum_range
    (fun i ↦ if i < k then (Matrix.toEuclideanLin X).singularValues i else 0) (min m n)]
  rcases le_or_gt k (min m n) with hk | hk
  · have hL : (∑ i ∈ Finset.range k, (Matrix.toEuclideanLin X).singularValues i) =
        ∑ i ∈ Finset.range k,
          if i < k then (Matrix.toEuclideanLin X).singularValues i else 0 :=
      Finset.sum_congr rfl fun i hi ↦ (ite_eq_left (Finset.mem_range.mp hi)).symm
    rw [hL]
    refine Finset.sum_subset (Finset.range_mono hk) fun i _ hni ↦ ?_
    rw [Finset.mem_range, not_lt] at hni
    exact ite_eq_right (not_lt.mpr hni)
  · have hR : (∑ i ∈ Finset.range (min m n),
        if i < k then (Matrix.toEuclideanLin X).singularValues i else 0) =
        ∑ i ∈ Finset.range (min m n), (Matrix.toEuclideanLin X).singularValues i :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left (lt_trans (Finset.mem_range.mp hi) hk)
    rw [hR]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_of_lt hk)) fun i _ hni ↦ ?_
    rw [Finset.mem_range, not_lt, min_le_iff] at hni
    rcases hni with hm | hn
    · exact (Matrix.toEuclideanLin X).singularValues_of_finrank_le_right (by simpa using hm)
    · rw [← LinearMap.singularValues_adjoint]
      exact (LinearMap.adjoint (Matrix.toEuclideanLin X)).singularValues_of_finrank_le_right
        (by simpa using hn)

/-- For every `m`, `n`, `k`, and `c`, the Ky Fan `k`-norm matrix ball
`spectralMatrixSet m n (kyFanSpectralSet (min m n) k c)` is convex. -/
theorem convex_spectralMatrixSet_kyFan (m n k : ℕ) (c : ℝ) :
    Convex ℝ (spectralMatrixSet m n (kyFanSpectralSet (min m n) k c)) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_spectralMatrixSet_iff, mem_kyFanSpectralSet_iff] at hX hY ⊢
  refine ⟨sigmaVec_mem_orderedNonnegCone _, ?_⟩
  rw [← kyFanSum_toEuclideanLin_eq, map_add, map_smul, map_smul]
  calc
    (a • Matrix.toEuclideanLin X + b • Matrix.toEuclideanLin Y).kyFanSum k
      ≤ (a • Matrix.toEuclideanLin X).kyFanSum k + (b • Matrix.toEuclideanLin Y).kyFanSum k :=
        LinearMap.kyFanSum_add_le _ _ k
    _ = a * (Matrix.toEuclideanLin X).kyFanSum k + b * (Matrix.toEuclideanLin Y).kyFanSum k := by
        rw [LinearMap.kyFanSum_smul, LinearMap.kyFanSum_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb]
    _ ≤ a * c + b * c := by
        rw [kyFanSum_toEuclideanLin_eq, kyFanSum_toEuclideanLin_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left hX.2 ha) (mul_le_mul_of_nonneg_left hY.2 hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private theorem sum_diff_tail_eq {r : ℕ} (w : Fin r → ℝ) :
    ∀ (d : ℕ) (i : Fin r), i.1 + d < r →
      (∑ k : Fin r,
        if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + d then
          (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
        else 0) =
      if h : i.1 + d + 1 < r then w i - w ⟨i.1 + d + 1, h⟩ else w i
  | 0, i, _ => by
      have hcongr :
          (∑ k : Fin r,
            if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + 0 then
              (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
            else 0) =
          ∑ k : Fin r,
            if k = i then
              (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
            else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i
        · subst hk; simp
        · have hne : ¬(i ≤ k ∧ k ≤ i) := fun h ↦ hk (le_antisymm h.2 h.1)
          simp [hk, hne]
      rw [hcongr, Finset.sum_ite_eq']
      simp
  | d + 1, i, hid => by
      have hid1 : i.1 + d < r := Nat.lt_of_succ_lt hid
      let klast : Fin r := ⟨i.1 + (d + 1), hid⟩
      have hsplit :
          (∑ k : Fin r,
            if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (d + 1) then
              (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
            else 0) =
          (∑ k : Fin r,
            if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + d then
              (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
            else 0) +
          (∑ k : Fin r,
            if k = klast then
              (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcond : (i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (d + 1)) ↔
            (i.1 ≤ k.1 ∧ k.1 ≤ i.1 + d) ∨ k = klast := by
          simp only [klast, Fin.ext_iff]; omega
        have hdisj : ¬((i.1 ≤ k.1 ∧ k.1 ≤ i.1 + d) ∧ k = klast) := by
          simp only [klast, Fin.ext_iff]; omega
        by_cases h1 : i.1 ≤ k.1 ∧ k.1 ≤ i.1 + d
        · have h2 : k ≠ klast := fun h ↦ hdisj ⟨h1, h⟩
          have h3 : i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (d + 1) := hcond.mpr (Or.inl h1)
          rw [ite_eq_left h3, ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : k = klast
          · have h3 : i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (d + 1) := hcond.mpr (Or.inr h2)
            rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, zero_add]
          · have h3 : ¬(i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (d + 1)) := fun h ↦
              (hcond.mp h).elim h1 h2
            rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, add_zero]
      rw [hsplit, sum_diff_tail_eq w d i hid1, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      have h1 : i.1 + d + 1 < r := by omega
      have hklast : klast = ⟨i.1 + d + 1, h1⟩ := Fin.ext (by dsimp [klast]; omega)
      rw [dite_eq_left h1, hklast]
      by_cases h2 : i.1 + d + 1 + 1 < r
      · have h3 : i.1 + (d + 1) + 1 < r := by omega
        rw [dite_eq_left h2, dite_eq_left h3]
        have heq : (⟨i.1 + d + 1 + 1, h2⟩ : Fin r) = ⟨i.1 + (d + 1) + 1, h3⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
        ring
      · have h3 : ¬(i.1 + (d + 1) + 1 < r) := by omega
        rw [dite_eq_right h2, dite_eq_right h3]
        ring

private theorem sum_mul_eq_sum_diff_mul_kyFan {r : ℕ} (w s : Fin r → ℝ) :
    ∑ i : Fin r, w i * s i =
      ∑ k : Fin r,
        (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k) *
          (∑ i : Fin r, if i.1 < k.1 + 1 then s i else 0) := by
  have hswap :
      (∑ k : Fin r,
        (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k) *
          (∑ i : Fin r, if i.1 < k.1 + 1 then s i else 0)) =
      ∑ i : Fin r,
        (∑ k : Fin r,
          if i.1 < k.1 + 1 then
            (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
          else 0) * s i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hid : i.1 + (r - 1 - i.1) < r := by omega
  have hcongr :
      (∑ k : Fin r,
        if i.1 < k.1 + 1 then
          (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
        else 0) =
      ∑ k : Fin r,
        if i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (r - 1 - i.1) then
          (if hk : k.1 + 1 < r then w k - w ⟨k.1 + 1, hk⟩ else w k)
        else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : i.1 < k.1 + 1 ↔ i.1 ≤ k.1 ∧ k.1 ≤ i.1 + (r - 1 - i.1) := by
      have hk := k.2; omega
    simp [hiff]
  rw [hcongr, sum_diff_tail_eq w (r - 1 - i.1) i hid, dite_eq_right (by omega)]

/-- If the weights `w : Fin (min m n) → ℝ` are nonincreasing (`Antitone w`) and nonnegative, then
the weighted nuclear-norm cap `spectralMatrixSet m n (weightedCapSpectralSet w c)` is convex. -/
theorem convex_spectralMatrixSet_weightedCap_of_antitone {m n : ℕ}
    {w : Fin (min m n) → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ i, 0 ≤ w i) (c : ℝ) :
    Convex ℝ (spectralMatrixSet m n (weightedCapSpectralSet w c)) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_spectralMatrixSet_iff, mem_weightedCapSpectralSet_iff] at hX hY ⊢
  refine ⟨sigmaVec_mem_orderedNonnegCone _, ?_⟩
  let d : Fin (min m n) → ℝ := fun k ↦ if hk : k.1 + 1 < min m n then w k - w ⟨k.1 + 1, hk⟩ else w k
  have hd_nonneg : ∀ k : Fin (min m n), 0 ≤ d k := by
    intro k
    dsimp only [d]
    split_ifs with hk
    · exact sub_nonneg.mpr (hw_anti (Fin.le_iff_val_le_val.mpr (Nat.le_succ k.1)))
    · exact hw_nonneg k
  rw [sum_mul_eq_sum_diff_mul_kyFan]
  simp_rw [← kyFanSum_toEuclideanLin_eq]
  have hstep :
      (∑ k : Fin (min m n), d k * (Matrix.toEuclideanLin (a • X + b • Y)).kyFanSum (k.1 + 1)) ≤
        a * (∑ k : Fin (min m n), d k * (Matrix.toEuclideanLin X).kyFanSum (k.1 + 1)) +
        b * (∑ k : Fin (min m n), d k * (Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [map_add, map_smul, map_smul]
    have hkf :
        (a • Matrix.toEuclideanLin X + b • Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1) ≤
          a * (Matrix.toEuclideanLin X).kyFanSum (k.1 + 1) +
          b * (Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1) := by
      calc
        (a • Matrix.toEuclideanLin X + b • Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1)
          ≤ (a • Matrix.toEuclideanLin X).kyFanSum (k.1 + 1) +
            (b • Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1) :=
              LinearMap.kyFanSum_add_le _ _ (k.1 + 1)
        _ = a * (Matrix.toEuclideanLin X).kyFanSum (k.1 + 1) +
            b * (Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1) := by
              rw [LinearMap.kyFanSum_smul, LinearMap.kyFanSum_smul, Real.norm_of_nonneg ha,
                Real.norm_of_nonneg hb]
    calc
      d k * (a • Matrix.toEuclideanLin X + b • Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1)
        ≤ d k * (a * (Matrix.toEuclideanLin X).kyFanSum (k.1 + 1) +
            b * (Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1)) :=
          mul_le_mul_of_nonneg_left hkf (hd_nonneg k)
      _ = a * (d k * (Matrix.toEuclideanLin X).kyFanSum (k.1 + 1)) +
          b * (d k * (Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1)) := by ring
  calc
    (∑ k : Fin (min m n), d k * (Matrix.toEuclideanLin (a • X + b • Y)).kyFanSum (k.1 + 1))
      ≤ a * (∑ k : Fin (min m n), d k * (Matrix.toEuclideanLin X).kyFanSum (k.1 + 1)) +
        b * (∑ k : Fin (min m n), d k * (Matrix.toEuclideanLin Y).kyFanSum (k.1 + 1)) := hstep
    _ = a * (∑ i, w i * sigmaVec X i) + b * (∑ i, w i * sigmaVec Y i) := by
        simp_rw [kyFanSum_toEuclideanLin_eq]
        rw [← sum_mul_eq_sum_diff_mul_kyFan, ← sum_mul_eq_sum_diff_mul_kyFan]
    _ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hX.2 ha) (mul_le_mul_of_nonneg_left hY.2 hb)
    _ = c := by rw [← add_mul, hab, one_mul]

/-- The nuclear-norm matrix ball `spectralMatrixSet m n (nuclearNormSpectralSet (min m n) c)`
is convex for every `m`, `n`, and `c`. -/
theorem convex_spectralMatrixSet_nuclearNorm (m n : ℕ) (c : ℝ) :
    Convex ℝ (spectralMatrixSet m n (nuclearNormSpectralSet (min m n) c)) :=
  convex_spectralMatrixSet_weightedCap_of_antitone antitone_const (fun _ ↦ zero_le_one) c

end MatrixConvexity

/-! ### 3. Non-Convexity of Induced Matrix Sets and the Weighted-Cap Dichotomy -/

section NonConvexity

private noncomputable def diagEmbed (m n : ℕ) (d : Fin (min m n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (⟨1, d, 1⟩ : Matrix.FullSVD m n).sigmaMatrix

private theorem diagEmbed_apply (m n : ℕ) (d : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    diagEmbed m n d i j =
      if h : i.1 = j.1 then d ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 :=
  Matrix.FullSVD.sigmaMatrix_apply ⟨1, d, 1⟩ i j

private theorem sigmaVec_diagEmbed {m n : ℕ} {d : Fin (min m n) → ℝ}
    (hnn : ∀ i, 0 ≤ d i) (hanti : Antitone d) :
    sigmaVec (diagEmbed m n d) = WithLp.toLp 2 d := by
  let D : Matrix.FullSVD m n := ⟨1, d, 1⟩
  have hD : D.IsFullSVD (diagEmbed m n d) := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨OneMemClass.one_mem _, OneMemClass.one_mem _, hnn, hanti, ?_⟩
    simp [D, diagEmbed, Matrix.FullSVD.eval_def]
  ext i
  rw [sigmaVec_apply, ← hD.singularValues_eq i]

private theorem smul_add_smul_diagEmbed {m n : ℕ} (a b : ℝ) (d₁ d₂ : Fin (min m n) → ℝ) :
    a • diagEmbed m n d₁ + b • diagEmbed m n d₂ = diagEmbed m n (a • d₁ + b • d₂) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, diagEmbed_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  split_ifs <;> ring

private theorem permMatrix_mul_diagEmbed_mul_permMatrix {m n : ℕ} (d : Fin (min m n) → ℝ)
    (a b : Fin (min m n)) :
    (Equiv.swap (⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_left m n)⟩ : Fin m)
        ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_left m n)⟩).permMatrix ℝ *
      diagEmbed m n d *
      (Equiv.swap (⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_right m n)⟩ : Fin n)
        ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_right m n)⟩).permMatrix ℝ =
    diagEmbed m n (d ∘ Equiv.swap a b) := by
  let σm : Equiv.Perm (Fin m) :=
    Equiv.swap ⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_left m n)⟩
      ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_left m n)⟩
  let σn : Equiv.Perm (Fin n) :=
    Equiv.swap ⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_right m n)⟩
      ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_right m n)⟩
  ext i j
  change (σm.permMatrix ℝ * diagEmbed m n d * σn.permMatrix ℝ) i j =
    diagEmbed m n (d ∘ Equiv.swap a b) i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (σm i)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σn j)]
    · have hpm : σm.permMatrix ℝ i (σm i) = 1 := by
        simp [Equiv.Perm.permMatrix]
      have hpn : σn.permMatrix ℝ (σn j) j = 1 := by
        simp [Equiv.Perm.permMatrix, σn]
      rw [hpm, hpn, one_mul, mul_one, diagEmbed_apply, diagEmbed_apply]
      have hval_m : (σm i).1 = if i.1 = a.1 then b.1 else if i.1 = b.1 then a.1 else i.1 := by
        dsimp only [σm]
        by_cases hia : i = ⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_left m n)⟩
        · rw [hia, Equiv.swap_apply_left]; simp
        · by_cases hib : i = ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_left m n)⟩
          · rw [hib, Equiv.swap_apply_right]; simp [eq_comm]
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
            have hia' : i.1 ≠ a.1 := fun h ↦ hia (Fin.ext h)
            have hib' : i.1 ≠ b.1 := fun h ↦ hib (Fin.ext h)
            simp [hia', hib']
      have hval_n : (σn j).1 = if j.1 = a.1 then b.1 else if j.1 = b.1 then a.1 else j.1 := by
        dsimp only [σn]
        by_cases hja : j = ⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_right m n)⟩
        · rw [hja, Equiv.swap_apply_left]; simp
        · by_cases hjb : j = ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_right m n)⟩
          · rw [hjb, Equiv.swap_apply_right]; simp [eq_comm]
          · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
            have hja' : j.1 ≠ a.1 := fun h ↦ hja (Fin.ext h)
            have hjb' : j.1 ≠ b.1 := fun h ↦ hjb (Fin.ext h)
            simp [hja', hjb']
      have heq_iff : (σm i).1 = (σn j).1 ↔ i.1 = j.1 := by
        rw [hval_m, hval_n]
        split_ifs <;> omega
      by_cases hij : i.1 = j.1
      · have hσij : (σm i).1 = (σn j).1 := heq_iff.mpr hij
        rw [dite_eq_left hσij, dite_eq_left hij]
        dsimp only [Function.comp_apply]
        congr 1
        ext
        rw [hval_m]
        by_cases hka : (⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ : Fin (min m n)) = a
        · rw [hka, Equiv.swap_apply_left]
          have hka' : i.1 = a.1 := congrArg Fin.val hka
          simp [hka']
        · by_cases hkb : (⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ : Fin (min m n)) = b
          · rw [hkb, Equiv.swap_apply_right]
            have hkb' : i.1 = b.1 := congrArg Fin.val hkb
            simp [hkb', eq_comm]
          · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
            have hka' : i.1 ≠ a.1 := fun h ↦ hka (Fin.ext h)
            have hkb' : i.1 ≠ b.1 := fun h ↦ hkb (Fin.ext h)
            simp [hka', hkb']
      · have hσij : (σm i).1 ≠ (σn j).1 := fun h ↦ hij (heq_iff.mp h)
        rw [dite_eq_right hσij, dite_eq_right hij]
    · intro l _ hl
      have hpn : σn.permMatrix ℝ l j = 0 := by
        simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq]
        refine ite_eq_right fun hlj ↦ hl ?_
        rw [← hlj]
        dsimp only [σn]
        exact (Equiv.swap_apply_self _ _ l).symm
      rw [hpn, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk
    have hpm : σm.permMatrix ℝ i k = 0 := by
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      exact ite_eq_right (Ne.symm hk)
    rw [hpm, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem sigmaVec_diagEmbed_comp_swap {m n : ℕ} {d : Fin (min m n) → ℝ}
    (hnn : ∀ i, 0 ≤ d i) (hanti : Antitone d) (a b : Fin (min m n)) :
    sigmaVec (diagEmbed m n (d ∘ Equiv.swap a b)) = WithLp.toLp 2 d := by
  let Q : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨(Equiv.swap (⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_left m n)⟩ : Fin m)
        ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_left m n)⟩).permMatrix ℝ,
      Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩
  let R : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(Equiv.swap (⟨a.1, Nat.lt_of_lt_of_le a.2 (min_le_right m n)⟩ : Fin n)
        ⟨b.1, Nat.lt_of_lt_of_le b.2 (min_le_right m n)⟩).permMatrix ℝ,
      Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩
  rw [← permMatrix_mul_diagEmbed_mul_permMatrix d a b]
  change sigmaVec (Q.1 * diagEmbed m n d * R.1) = WithLp.toLp 2 d
  rw [sigmaVec_orthogonal_equiv, sigmaVec_diagEmbed hnn hanti]

private theorem exists_midpoint_drop_last_singularValue {m n : ℕ} (hr : 2 ≤ min m n)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ X Y : Matrix (Fin m) (Fin n) ℝ,
      sigmaVec X = WithLp.toLp 2 (fun _ : Fin (min m n) ↦ c) ∧
      sigmaVec Y = WithLp.toLp 2 (fun _ : Fin (min m n) ↦ c) ∧
      sigmaVec ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) =
        WithLp.toLp 2 (fun i : Fin (min m n) ↦ if i.1 + 1 < min m n then c else 0) := by
  let X : Matrix (Fin m) (Fin n) ℝ := diagEmbed m n (fun _ ↦ c)
  have hm1 : 1 < m := lt_of_lt_of_le Nat.one_lt_two (le_trans hr (min_le_left m n))
  let Q : Matrix.orthogonalGroup (Fin m) ℝ := TauCeti.orthogonalDiagonalReflection ℝ ⟨1, hm1⟩
  let Y : Matrix (Fin m) (Fin n) ℝ := Q.1 * X * (1 : Matrix.orthogonalGroup (Fin n) ℝ).1
  have hX : sigmaVec X = WithLp.toLp 2 (fun _ : Fin (min m n) ↦ c) :=
    sigmaVec_diagEmbed (fun _ ↦ hc) antitone_const
  have hY : sigmaVec Y = WithLp.toLp 2 (fun _ : Fin (min m n) ↦ c) := by
    rw [sigmaVec_orthogonal_equiv, hX]
  refine ⟨X, Y, hX, hY, ?_⟩
  let d_drop : Fin (min m n) → ℝ := fun i ↦ if i.1 + 1 < min m n then c else 0
  have hd_nn : ∀ i, 0 ≤ d_drop i := fun i ↦ by
    dsimp only [d_drop]; split_ifs <;> [exact hc; exact le_rfl]
  have hd_anti : Antitone d_drop := by
    intro i j hij
    dsimp only [d_drop]
    split_ifs with hj hi hi
    · exact le_rfl
    · exfalso; exact hi (lt_of_le_of_lt (Nat.add_le_add_right hij 1) hj)
    · exact hc
    · exact le_rfl
  let a : Fin (min m n) := ⟨1, lt_of_lt_of_le Nat.one_lt_two hr⟩
  let b : Fin (min m n) := ⟨min m n - 1, Nat.sub_lt (lt_of_lt_of_le zero_lt_two hr) zero_lt_one⟩
  have hmid : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y = diagEmbed m n (d_drop ∘ Equiv.swap a b) := by
    ext i j
    have hY_eq : Y = Q.1 * X := by
      dsimp only [Y]
      rw [show (1 : Matrix.orthogonalGroup (Fin n) ℝ).1 = 1 from rfl, Matrix.mul_one]
    rw [hY_eq]
    simp only [X, Q, Matrix.add_apply, Matrix.smul_apply,
      TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul, Function.update_apply,
      Pi.one_apply, diagEmbed_apply, smul_eq_mul]
    by_cases hij : i.1 = j.1
    · have himin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩
      rw [dite_eq_left hij, dite_eq_left hij]
      dsimp only [Function.comp_apply, d_drop]
      have h1 : (i = ⟨1, hm1⟩) ↔ i.1 = 1 := Fin.ext_iff
      by_cases hi1 : i.1 = 1
      · rw [ite_eq_left (h1.mpr hi1)]
        have hidx : (⟨i.1, himin⟩ : Fin (min m n)) = a := Fin.ext hi1
        rw [hidx, Equiv.swap_apply_left]
        have hb1 : b.1 = min m n - 1 := rfl
        rw [ite_eq_right (by omega)]
        ring
      · rw [ite_eq_right (fun h ↦ hi1 (h1.mp h))]
        have hne_a : (⟨i.1, himin⟩ : Fin (min m n)) ≠ a :=
          fun h ↦ hi1 (Fin.ext_iff.mp h)
        by_cases hib : i.1 = min m n - 1
        · have hidx : (⟨i.1, himin⟩ : Fin (min m n)) = b := Fin.ext hib
          rw [hidx, Equiv.swap_apply_right]
          have ha1 : a.1 = 1 := rfl
          rw [ite_eq_left (by omega)]
          ring
        · have hne_b : (⟨i.1, himin⟩ : Fin (min m n)) ≠ b :=
            fun h ↦ hib (Fin.ext_iff.mp h)
          rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
          dsimp only
          rw [ite_eq_left (by omega)]
          ring
    · rw [dite_eq_right hij, dite_eq_right hij]
      ring
  rw [hmid, sigmaVec_diagEmbed_comp_swap hd_nn hd_anti a b]

/-- Necessary and sufficient convexity criterion for the weighted nuclear-norm matrix set:
when `0 < c` and `∀ i, 0 < w i`, `spectralMatrixSet m n (weightedCapSpectralSet w c)` is convex
if and only if the weight vector `w` is nonincreasing (`Antitone w`). -/
theorem convex_spectralMatrixSet_weightedCap_iff {m n : ℕ}
    {w : Fin (min m n) → ℝ} (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 < c) :
    Convex ℝ (spectralMatrixSet m n (weightedCapSpectralSet w c)) ↔ Antitone w := by
  refine ⟨fun hconv ↦ ?_, fun hanti ↦
    convex_spectralMatrixSet_weightedCap_of_antitone hanti (fun i ↦ le_of_lt (hw i)) c⟩
  by_contra hnot
  have hex : ∃ (k : ℕ) (hk1 : k + 1 < min m n),
      w ⟨k, Nat.lt_of_succ_lt hk1⟩ < w ⟨k + 1, hk1⟩ := by
    by_contra hall
    push Not at hall
    apply hnot
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
        have hji : j = i := Fin.ext (by omega)
        subst hji; exact le_rfl
    | succ d ih =>
        have hk1 : i.1 + d + 1 < min m n := by omega
        let mid : Fin (min m n) := ⟨i.1 + d, Nat.lt_of_succ_lt hk1⟩
        have hle1 : w ⟨i.1 + d + 1, hk1⟩ ≤ w mid := hall (i.1 + d) hk1
        have hle2 : w mid ≤ w i := ih (Fin.le_iff_val_le_val.mpr (Nat.le_add_right i.1 d)) rfl
        have hjeq : j = ⟨i.1 + d + 1, hk1⟩ := Fin.ext (by omega)
        rw [hjeq]
        exact le_trans hle1 hle2
  obtain ⟨k, hk1, hwk⟩ := hex
  let a : Fin (min m n) := ⟨k, Nat.lt_of_succ_lt hk1⟩
  let b : Fin (min m n) := ⟨k + 1, hk1⟩
  let W : ℝ := ∑ i : Fin (min m n), if i.1 ≤ k then w i else 0
  have hW_pos : 0 < W := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · split_ifs
      · exact le_of_lt (hw i)
      · exact le_rfl
    · simp [a, hw a]
  let α : ℝ := c / W
  have hα_pos : 0 < α := div_pos hc hW_pos
  let d : Fin (min m n) → ℝ := fun i ↦ if i.1 ≤ k then α else 0
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d]; split_ifs <;> [exact le_of_lt hα_pos; exact le_rfl]
  have hd_anti : Antitone d := by
    intro i j hij
    dsimp only [d]
    split_ifs with hj hi hi
    · exact le_rfl
    · exfalso; exact hi (le_trans hij hj)
    · exact le_of_lt hα_pos
    · exact le_rfl
  have hsum_d : ∑ i : Fin (min m n), w i * d i = c := by
    have hcongr : (∑ i : Fin (min m n), w i * d i) = α * W := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [d]
      split_ifs <;> ring
    rw [hcongr, div_mul_cancel₀ _ (ne_of_gt hW_pos)]
  let X : Matrix (Fin m) (Fin n) ℝ := diagEmbed m n d
  let Y : Matrix (Fin m) (Fin n) ℝ := diagEmbed m n (d ∘ Equiv.swap a b)
  have hX_mem : X ∈ spectralMatrixSet m n (weightedCapSpectralSet w c) := by
    rw [mem_spectralMatrixSet_iff, mem_weightedCapSpectralSet_iff, sigmaVec_diagEmbed hd_nn hd_anti]
    exact ⟨⟨hd_nn, hd_anti⟩, by simpa using le_of_eq hsum_d⟩
  have hY_mem : Y ∈ spectralMatrixSet m n (weightedCapSpectralSet w c) := by
    rw [mem_spectralMatrixSet_iff, mem_weightedCapSpectralSet_iff,
      sigmaVec_diagEmbed_comp_swap hd_nn hd_anti a b]
    exact ⟨⟨hd_nn, hd_anti⟩, by simpa using le_of_eq hsum_d⟩
  have hmid_mem := hconv hX_mem hY_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_spectralMatrixSet_iff, mem_weightedCapSpectralSet_iff] at hmid_mem
  let d_mid : Fin (min m n) → ℝ := (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • (d ∘ Equiv.swap a b)
  have hd_mid_nn : ∀ i, 0 ≤ d_mid i := fun i ↦ by
    dsimp only [d_mid, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    nlinarith [hd_nn i, hd_nn (Equiv.swap a b i)]
  have hd_mid_val : ∀ i : Fin (min m n),
      d_mid i = if i.1 < k then α else if i.1 ≤ k + 1 then α / 2 else 0 := by
    intro i
    dsimp only [d_mid, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    by_cases hia : i = a
    · subst hia
      rw [Equiv.swap_apply_left]
      dsimp only [d, a, b]
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_right (lt_irrefl k),
        ite_eq_left (Nat.le_succ k)]
      ring
    · by_cases hib : i = b
      · subst hib
        rw [Equiv.swap_apply_right]
        dsimp only [d, a, b]
        rw [ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega),
          ite_eq_left le_rfl]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
        have hne_k : i.1 ≠ k := fun h ↦ hia (Fin.ext h)
        have hne_k1 : i.1 ≠ k + 1 := fun h ↦ hib (Fin.ext h)
        dsimp only [d]
        by_cases hik : i.1 < k
        · rw [ite_eq_left (le_of_lt hik), ite_eq_left hik]
          ring
        · rw [ite_eq_right (by omega), ite_eq_right hik, ite_eq_right (by omega)]
          ring
  have hd_mid_anti : Antitone d_mid := by
    intro i j hij
    rw [hd_mid_val j, hd_mid_val i]
    split_ifs <;> first | linarith | omega
  have hmid_eq : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y = diagEmbed m n d_mid :=
    smul_add_smul_diagEmbed (1 / 2) (1 / 2) d (d ∘ Equiv.swap a b)
  rw [hmid_eq, sigmaVec_diagEmbed hd_mid_nn hd_mid_anti] at hmid_mem
  have hsum_mid : ∑ i : Fin (min m n), w i * d_mid i = c + (α / 2) * (w b - w a) := by
    have hdiff_sum :
        (∑ i : Fin (min m n), w i * d_mid i) - ∑ i : Fin (min m n), w i * d i =
          (α / 2) * (w b - w a) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin (min m n),
          w i * d_mid i - w i * d i =
            (if i = a then -(α / 2) * w a else 0) + (if i = b then (α / 2) * w b else 0) := by
        intro i
        dsimp only [d_mid, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        by_cases hia : i = a
        · subst hia
          rw [Equiv.swap_apply_left]
          have hab : a ≠ b := fun h ↦ by have := Fin.ext_iff.mp h; dsimp [a, b] at this; omega
          rw [ite_eq_left rfl, ite_eq_right hab]
          dsimp only [d, a, b]
          rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
          ring
        · by_cases hib : i = b
          · subst hib
            rw [Equiv.swap_apply_right, ite_eq_right hia, ite_eq_left rfl]
            dsimp only [d, a, b]
            rw [ite_eq_right (by omega), ite_eq_left le_rfl]
            ring
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib, ite_eq_right hia, ite_eq_right hib]
            ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    linarith
  have hle : ∑ i : Fin (min m n), w i * d_mid i ≤ c := by simpa using hmid_mem.2
  have hpos_prod : 0 < (α / 2) * (w b - w a) := mul_pos (half_pos hα_pos) (sub_pos.mpr hwk)
  linarith

/-- For `2 ≤ min m n` and `1 ≤ κ`, the condition-number matrix set
`spectralMatrixSet m n (condNumSpectralSet (min m n) κ)` is not convex. -/
theorem not_convex_spectralMatrixSet_condNum {m n : ℕ} (hr : 2 ≤ min m n) {κ : ℝ} (hκ : 1 ≤ κ) :
    ¬ Convex ℝ (spectralMatrixSet m n (condNumSpectralSet (min m n) κ)) := by
  intro hconv
  obtain ⟨X, Y, hX, hY, hmid⟩ := exists_midpoint_drop_last_singularValue hr zero_le_one
  have hr0 : 0 < min m n := lt_of_lt_of_le zero_lt_two hr
  have hsub : min m n - 1 + 1 = min m n := by omega
  have hX_mem : X ∈ spectralMatrixSet m n (condNumSpectralSet (min m n) κ) := by
    rw [mem_spectralMatrixSet_iff, mem_condNumSpectralSet_iff, hX]
    exact ⟨⟨fun _ ↦ zero_le_one, antitone_const⟩, fun _ ↦ by simpa using hκ⟩
  have hY_mem : Y ∈ spectralMatrixSet m n (condNumSpectralSet (min m n) κ) := by
    rw [mem_spectralMatrixSet_iff, mem_condNumSpectralSet_iff, hY]
    exact ⟨⟨fun _ ↦ zero_le_one, antitone_const⟩, fun _ ↦ by simpa using hκ⟩
  have hmid_mem := hconv hX_mem hY_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_spectralMatrixSet_iff, mem_condNumSpectralSet_iff, hmid] at hmid_mem
  have hcond := hmid_mem.2 hr0
  change (if (0 : ℕ) + 1 < min m n then (1 : ℝ) else 0) ≤
    κ * (if min m n - 1 + 1 < min m n then (1 : ℝ) else 0) at hcond
  simp only [show (0 : ℕ) + 1 < min m n by omega, ite_true, hsub, lt_irrefl, ite_false,
    mul_zero] at hcond
  linarith

/-- For `2 ≤ min m n` and `0 < ℓ ≤ u`, the uniform singular-value box matrix set
`spectralMatrixSet m n (uniformBoxSpectralSet (min m n) ℓ u)` is not convex. -/
theorem not_convex_spectralMatrixSet_uniformBox {m n : ℕ} (hr : 2 ≤ min m n)
    {ℓ u : ℝ} (hℓ : 0 < ℓ) (hℓu : ℓ ≤ u) :
    ¬ Convex ℝ (spectralMatrixSet m n (uniformBoxSpectralSet (min m n) ℓ u)) := by
  intro hconv
  obtain ⟨X, Y, hX, hY, hmid⟩ := exists_midpoint_drop_last_singularValue hr (le_of_lt hℓ)
  have hr0 : 0 < min m n := lt_of_lt_of_le zero_lt_two hr
  have hsub : min m n - 1 + 1 = min m n := by omega
  have hX_mem : X ∈ spectralMatrixSet m n (uniformBoxSpectralSet (min m n) ℓ u) := by
    rw [mem_spectralMatrixSet_iff, mem_uniformBoxSpectralSet_iff, hX]
    exact ⟨⟨fun _ ↦ le_of_lt hℓ, antitone_const⟩, fun _ ↦ ⟨le_rfl, hℓu⟩⟩
  have hY_mem : Y ∈ spectralMatrixSet m n (uniformBoxSpectralSet (min m n) ℓ u) := by
    rw [mem_spectralMatrixSet_iff, mem_uniformBoxSpectralSet_iff, hY]
    exact ⟨⟨fun _ ↦ le_of_lt hℓ, antitone_const⟩, fun _ ↦ ⟨le_rfl, hℓu⟩⟩
  have hmid_mem := hconv hX_mem hY_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_spectralMatrixSet_iff, mem_uniformBoxSpectralSet_iff, hmid] at hmid_mem
  have hlast := (hmid_mem.2 ⟨min m n - 1, Nat.sub_lt hr0 zero_lt_one⟩).1
  change ℓ ≤ (if min m n - 1 + 1 < min m n then ℓ else 0) at hlast
  simp only [hsub, lt_irrefl, ite_false] at hlast
  linarith

/-- For `2 ≤ min m n` and `0 ≤ δ`, the spectral-spread matrix set
`spectralMatrixSet m n (spreadSpectralSet (min m n) δ)` is not convex. -/
theorem not_convex_spectralMatrixSet_spread {m n : ℕ} (hr : 2 ≤ min m n) {δ : ℝ} (hδ : 0 ≤ δ) :
    ¬ Convex ℝ (spectralMatrixSet m n (spreadSpectralSet (min m n) δ)) := by
  intro hconv
  obtain ⟨X, Y, hX, hY, hmid⟩ :=
    exists_midpoint_drop_last_singularValue (m := m) (n := n) hr (show (0 : ℝ) ≤ δ + 1 by linarith)
  have hr0 : 0 < min m n := lt_of_lt_of_le zero_lt_two hr
  have hsub : min m n - 1 + 1 = min m n := by omega
  have hX_mem : X ∈ spectralMatrixSet m n (spreadSpectralSet (min m n) δ) := by
    rw [mem_spectralMatrixSet_iff, mem_spreadSpectralSet_iff, hX]
    exact ⟨⟨fun _ ↦ by linarith, antitone_const⟩, fun _ ↦ by simp; linarith⟩
  have hY_mem : Y ∈ spectralMatrixSet m n (spreadSpectralSet (min m n) δ) := by
    rw [mem_spectralMatrixSet_iff, mem_spreadSpectralSet_iff, hY]
    exact ⟨⟨fun _ ↦ by linarith, antitone_const⟩, fun _ ↦ by simp; linarith⟩
  have hmid_mem := hconv hX_mem hY_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_spectralMatrixSet_iff, mem_spreadSpectralSet_iff, hmid] at hmid_mem
  have hsp := hmid_mem.2 hr0
  change (if (0 : ℕ) + 1 < min m n then δ + 1 else 0) -
    (if min m n - 1 + 1 < min m n then δ + 1 else 0) ≤ δ at hsp
  simp only [show (0 : ℕ) + 1 < min m n by omega, ite_true, hsub, lt_irrefl, ite_false,
    sub_zero] at hsp
  linarith

/-- For `2 ≤ min m n` and `0 ≤ δ`, the Lipschitz-spectrum matrix set
`spectralMatrixSet m n (lipschitzSpectralSet (min m n) δ)` is not convex. -/
theorem not_convex_spectralMatrixSet_lipschitz {m n : ℕ} (hr : 2 ≤ min m n) {δ : ℝ} (hδ : 0 ≤ δ) :
    ¬ Convex ℝ (spectralMatrixSet m n (lipschitzSpectralSet (min m n) δ)) := by
  intro hconv
  let c : ℝ := (min m n : ℝ) * (δ + 1)
  have hc : 0 ≤ c := by positivity
  obtain ⟨X, Y, hX, hY, hmid⟩ := exists_midpoint_drop_last_singularValue hr hc
  have hr0 : 0 < min m n := lt_of_lt_of_le zero_lt_two hr
  have hX_mem : X ∈ spectralMatrixSet m n (lipschitzSpectralSet (min m n) δ) := by
    rw [mem_spectralMatrixSet_iff, mem_lipschitzSpectralSet_iff, hX]
    exact ⟨⟨fun _ ↦ hc, antitone_const⟩, fun _ _ ↦ by simpa using hδ⟩
  have hY_mem : Y ∈ spectralMatrixSet m n (lipschitzSpectralSet (min m n) δ) := by
    rw [mem_spectralMatrixSet_iff, mem_lipschitzSpectralSet_iff, hY]
    exact ⟨⟨fun _ ↦ hc, antitone_const⟩, fun _ _ ↦ by simpa using hδ⟩
  have hmid_mem := hconv hX_mem hY_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_spectralMatrixSet_iff, mem_lipschitzSpectralSet_iff, hmid] at hmid_mem
  have hgap := hmid_mem.2 (min m n - 2) (by omega)
  change (if min m n - 2 + 1 < min m n then c else 0) -
    (if min m n - 2 + 1 + 1 < min m n then c else 0) ≤ δ at hgap
  simp only [show min m n - 2 + 1 < min m n by omega, ite_true,
    show ¬(min m n - 2 + 1 + 1 < min m n) by omega, ite_false, sub_zero] at hgap
  have hr_cast : (2 : ℝ) ≤ (min m n : ℝ) := by exact_mod_cast hr
  nlinarith

/-- For `2 ≤ min m n` and `0 < z`, the spectral-simplex matrix set
`spectralMatrixSet m n (simplexSpectralSet (min m n) z)` is not convex. -/
theorem not_convex_spectralMatrixSet_simplex {m n : ℕ} (hr : 2 ≤ min m n) {z : ℝ} (hz : 0 < z) :
    ¬ Convex ℝ (spectralMatrixSet m n (simplexSpectralSet (min m n) z)) := by
  intro hconv
  have hr0 : 0 < min m n := lt_of_lt_of_le zero_lt_two hr
  have hsub : min m n - 1 + 1 = min m n := by omega
  have hr_pos : (0 : ℝ) < (min m n : ℝ) := by exact_mod_cast hr0
  let c : ℝ := z / (min m n : ℝ)
  have hc : 0 < c := div_pos hz hr_pos
  obtain ⟨X, Y, hX, hY, hmid⟩ := exists_midpoint_drop_last_singularValue hr (le_of_lt hc)
  have hsum_c : (∑ _ : Fin (min m n), c) = z := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_min, c]
    exact mul_div_cancel₀ z (ne_of_gt hr_pos)
  have hX_mem : X ∈ spectralMatrixSet m n (simplexSpectralSet (min m n) z) := by
    rw [mem_spectralMatrixSet_iff, mem_simplexSpectralSet_iff, hX]
    exact ⟨⟨fun _ ↦ le_of_lt hc, antitone_const⟩, hsum_c⟩
  have hY_mem : Y ∈ spectralMatrixSet m n (simplexSpectralSet (min m n) z) := by
    rw [mem_spectralMatrixSet_iff, mem_simplexSpectralSet_iff, hY]
    exact ⟨⟨fun _ ↦ le_of_lt hc, antitone_const⟩, hsum_c⟩
  have hmid_mem := hconv hX_mem hY_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [mem_spectralMatrixSet_iff, mem_simplexSpectralSet_iff, hmid] at hmid_mem
  have hsum_mid : (∑ i : Fin (min m n), if i.1 + 1 < min m n then c else 0) = z := hmid_mem.2
  have hlt : (∑ i : Fin (min m n), if i.1 + 1 < min m n then c else 0) <
      ∑ _ : Fin (min m n), c := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_)
      ⟨⟨min m n - 1, Nat.sub_lt hr0 zero_lt_one⟩, Finset.mem_univ _, ?_⟩
    · split_ifs <;> [exact le_rfl; exact le_of_lt hc]
    · simp only [hsub, lt_irrefl, ite_false]; exact hc
  linarith

end NonConvexity

end Papers.arxiv_2607_09254
