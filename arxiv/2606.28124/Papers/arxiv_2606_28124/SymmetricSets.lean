module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.SlackProjection
public import PaperLib.Optimization.SparseSphere.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sparse Symmetric Sets and Support Restrictions

Foundational Euclidean geometry for cardinality-constrained optimization over closed, convex,
symmetric sets (`arXiv:2606.28124`, Sections 1.1, 2.1, and 4.2):

1. **Sparsity sets and supports**: `sparseSet n s`, `activeSupport x`, `inactiveSupport x`,
   `IsFullSupport s x`, and `IsSuperSupport s x L`, together with closedness of `sparseSet n s`.
2. **Coordinate permutations and symmetry classes**: `permVec π x`, `IsSortingPerm x π`,
   `IsType1Symmetric`, `IsNonnegSet`, `IsNonnegType1Symmetric`, `IsType2Symmetric`,
   `SymmetryKind`, `IsSymmetricConstraint`, `symmMap`, and the symmetry-aware BFS score `bfsScore`.
3. **Support embeddings and restricted convex sets**: the canonical isometric embedding
   `embedSupport T`, coordinate restriction `restrictSupport T`, restricted convex set
   `restrictedSet C T`, and lifted fixed-support feasible set `liftedFixedSupport C T`.

## Main declarations

- `Papers.arxiv_2606_28124.sparseSet`, `Papers.arxiv_2606_28124.isClosed_sparseSet`,
  `Papers.arxiv_2606_28124.activeSupport`, `Papers.arxiv_2606_28124.inactiveSupport`,
  `Papers.arxiv_2606_28124.IsFullSupport`, `Papers.arxiv_2606_28124.IsSuperSupport`.
- `Papers.arxiv_2606_28124.permVec`, `Papers.arxiv_2606_28124.IsSortingPerm`,
  `Papers.arxiv_2606_28124.exists_isSortingPerm`, `Papers.arxiv_2606_28124.SymmetryKind`,
  `Papers.arxiv_2606_28124.IsType1Symmetric`, `Papers.arxiv_2606_28124.IsNonnegSet`,
  `Papers.arxiv_2606_28124.IsNonnegType1Symmetric`,
  `Papers.arxiv_2606_28124.IsType2Symmetric`,
  `Papers.arxiv_2606_28124.IsSymmetricConstraint`,
  `Papers.arxiv_2606_28124.symmMap`, `Papers.arxiv_2606_28124.bfsScore`.
- `Papers.arxiv_2606_28124.embedSupport`, `Papers.arxiv_2606_28124.restrictSupport`,
  `Papers.arxiv_2606_28124.restrictedSet`,
  `Papers.arxiv_2606_28124.liftedFixedSupport`,
  `Papers.arxiv_2606_28124.convex_liftedFixedSupport`,
  `Papers.arxiv_2606_28124.isClosed_liftedFixedSupport`.

## Source correspondence

- Eq. (1), Eq. (2): `sparseSet`, `activeSupport`, `inactiveSupport`,
  `IsFullSupport`, `IsSuperSupport`.
- Section 2.1, Eq. (4): `permVec`, `IsSortingPerm`,
  `SymmetryKind`, `IsType1Symmetric`, `IsNonnegSet`, `IsNonnegType1Symmetric`,
  `IsType2Symmetric`, `IsSymmetricConstraint`, `symmMap`, `bfsScore`.
- Eq. (42), Eq. (43): `embedSupport`,
  `restrictSupport`, `restrictedSet`, `liftedFixedSupport`.

## Formalization Notes

None.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2606_28124

/-! ### 1. Sparse sets and coordinate supports -/

section Supports

variable {n : ℕ}

/-- The cardinality-constrained sparse set $C_s = \{x \in \mathbb{R}^n : \|x\|_0 \le s\}$. -/
@[expose, nolint defsWithUnderscore]
def sparseSet (n s : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | EuclideanSpace.l0Norm x ≤ s}

/-- Definitional unfolding of `sparseSet`. -/
theorem sparseSet_def (n s : ℕ) :
    sparseSet n s = {x : EuclideanSpace ℝ (Fin n) | EuclideanSpace.l0Norm x ≤ s} := rfl

/-- Membership characterization for `sparseSet`. -/
@[simp, grind =]
theorem mem_sparseSet_iff {s : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sparseSet n s ↔ EuclideanSpace.l0Norm x ≤ s := Iff.rfl

/-- Active index support $I_1(x) = \{i \in \mathrm{Fin}\, n : x_i \ne 0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def activeSupport (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional unfolding of `activeSupport`. -/
theorem activeSupport_def (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ x i ≠ 0] :
    activeSupport x = Finset.univ.filter fun i ↦ x i ≠ 0 := by
  classical simp [activeSupport]

/-- Membership characterization for `activeSupport`. -/
@[simp, grind =]
theorem mem_activeSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeSupport x ↔ x i ≠ 0 := by
  classical simp [activeSupport]

/-- The cardinality of `activeSupport x` equals `EuclideanSpace.l0Norm x`. -/
@[simp, grind =]
theorem card_activeSupport_eq_l0Norm (x : EuclideanSpace ℝ (Fin n)) :
    (activeSupport x).card = EuclideanSpace.l0Norm x := by
  classical rw [activeSupport_def, EuclideanSpace.l0Norm_def]

/-- Active support of `0` is empty. -/
@[simp, grind =]
theorem activeSupport_zero : activeSupport (0 : EuclideanSpace ℝ (Fin n)) = ∅ := by
  ext i; simp

/-- Active support of negation equals the active support. -/
@[simp, grind =]
theorem activeSupport_neg (x : EuclideanSpace ℝ (Fin n)) :
    activeSupport (-x) = activeSupport x := by
  ext i; simp

/-- Inactive index set $I_0(x) = \{i \in \mathrm{Fin}\, n : x_i = 0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def inactiveSupport (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i = 0

/-- Definitional unfolding of `inactiveSupport`. -/
theorem inactiveSupport_def (x : EuclideanSpace ℝ (Fin n))
    [DecidablePred fun i : Fin n ↦ x i = 0] :
    inactiveSupport x = Finset.univ.filter fun i ↦ x i = 0 := by
  classical simp [inactiveSupport]

/-- Membership characterization for `inactiveSupport`. -/
@[simp, grind =]
theorem mem_inactiveSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ inactiveSupport x ↔ x i = 0 := by
  classical simp [inactiveSupport]

/-- `activeSupport x` and `inactiveSupport x` are disjoint. -/
theorem disjoint_activeSupport_inactiveSupport (x : EuclideanSpace ℝ (Fin n)) :
    Disjoint (activeSupport x) (inactiveSupport x) := by
  rw [Finset.disjoint_left]
  intro i h1 h0
  exact (mem_activeSupport_iff.mp h1) (mem_inactiveSupport_iff.mp h0)

/-- `activeSupport x` and `inactiveSupport x` partition `Finset.univ`. -/
@[simp]
theorem activeSupport_union_inactiveSupport (x : EuclideanSpace ℝ (Fin n)) :
    activeSupport x ∪ inactiveSupport x = Finset.univ := by
  ext i
  by_cases hx0 : x i = 0 <;> simp [hx0]

/-- Cardinality of `inactiveSupport x` is `n - l0Norm x`. -/
theorem card_inactiveSupport_eq (x : EuclideanSpace ℝ (Fin n)) :
    (inactiveSupport x).card = n - EuclideanSpace.l0Norm x := by
  have hc := Finset.card_union_of_disjoint (disjoint_activeSupport_inactiveSupport x)
  rw [activeSupport_union_inactiveSupport, Finset.card_univ, Fintype.card_fin,
    card_activeSupport_eq_l0Norm] at hc
  omega

/-- Complement of `activeSupport x` equals `inactiveSupport x`. -/
theorem activeSupport_compl_eq (x : EuclideanSpace ℝ (Fin n)) :
    (activeSupport x)ᶜ = inactiveSupport x := by
  ext i; simp

/-- `x` has full (saturated) sparse support at level `s` when $\|x\|_0 = s$. -/
@[expose, nolint defsWithUnderscore]
def IsFullSupport (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  EuclideanSpace.l0Norm x = s

/-- Definitional unfolding of `IsFullSupport`. -/
theorem isFullSupport_def (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsFullSupport s x = (EuclideanSpace.l0Norm x = s) := rfl

/-- Simplification characterization for `IsFullSupport`. -/
@[simp, grind =]
theorem isFullSupport_iff {s : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    IsFullSupport s x ↔ EuclideanSpace.l0Norm x = s := Iff.rfl

/-- `L` is a super support of `x` at cardinality `s` when $|L| = s$ and $I_1(x) \subseteq L$. -/
@[expose, nolint defsWithUnderscore]
def IsSuperSupport (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) (L : Finset (Fin n)) : Prop :=
  L.card = s ∧ activeSupport x ⊆ L

/-- Definitional unfolding of `IsSuperSupport`. -/
theorem isSuperSupport_def (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) (L : Finset (Fin n)) :
    IsSuperSupport s x L = (L.card = s ∧ activeSupport x ⊆ L) := rfl

/-- Simplification characterization for `IsSuperSupport`. -/
@[simp, grind =]
theorem isSuperSupport_iff {s : ℕ} {x : EuclideanSpace ℝ (Fin n)} {L : Finset (Fin n)} :
    IsSuperSupport s x L ↔ L.card = s ∧ activeSupport x ⊆ L := Iff.rfl

/-- Any super support of `x` at level `s` has `l0Norm x ≤ s`. -/
theorem l0Norm_le_of_isSuperSupport {s : ℕ} {x : EuclideanSpace ℝ (Fin n)} {L : Finset (Fin n)}
    (hL : IsSuperSupport s x L) : EuclideanSpace.l0Norm x ≤ s := by
  rw [← card_activeSupport_eq_l0Norm, ← hL.1]
  exact Finset.card_le_card hL.2

/-- For a full-support vector `x`, its unique super support at level `s` is `activeSupport x`. -/
theorem isSuperSupport_iff_eq_activeSupport {s : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hfull : IsFullSupport s x) {L : Finset (Fin n)} :
    IsSuperSupport s x L ↔ L = activeSupport x := by
  constructor
  · intro ⟨hcard, hsub⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [card_activeSupport_eq_l0Norm, hfull, hcard])).symm
  · rintro rfl
    exact ⟨by rw [card_activeSupport_eq_l0Norm, hfull], Finset.Subset.rfl⟩

private lemma isClosed_activeSupport_subset (T : Finset (Fin n)) :
    IsClosed {x : EuclideanSpace ℝ (Fin n) | activeSupport x ⊆ T} := by
  have hsub : {x : EuclideanSpace ℝ (Fin n) | activeSupport x ⊆ T} =
      ⋂ (i : Fin n) (_ : i ∉ T), {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.subset_iff, mem_activeSupport_iff]
    exact ⟨fun h i hi ↦ not_not.mp fun hne ↦ hi (h hne),
      fun h i hne ↦ not_not.mp fun hi ↦ hne (h i hi)⟩
  rw [hsub]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq ?_ continuous_const
  exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)

/-- The sparse set `sparseSet n s` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_sparseSet (n s : ℕ) : IsClosed (sparseSet n s) := by
  have heq : sparseSet n s =
      ⋃ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun T ↦ T.card ≤ s),
        {x : EuclideanSpace ℝ (Fin n) | activeSupport x ⊆ T} := by
    ext x
    simp only [mem_sparseSet_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hx ↦ ⟨activeSupport x, by simpa [card_activeSupport_eq_l0Norm] using hx,
      Finset.Subset.rfl⟩, fun ⟨T, hTc, hxT⟩ ↦
      by rw [← card_activeSupport_eq_l0Norm]; exact (Finset.card_le_card hxT).trans hTc⟩
  rw [heq]
  exact isClosed_biUnion_finset fun T _ ↦ isClosed_activeSupport_subset T

end Supports

/-! ### 2. Coordinate permutations, sorting permutations, and symmetry classes -/

section Symmetry

variable {n : ℕ}

/-- Permuted vector $x^\pi$ with components $(x^\pi)_i = x_{\pi(i)}$. -/
@[expose, nolint defsWithUnderscore]
def permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ x (π i)

/-- Definitional unfolding of `permVec`. -/
theorem permVec_def (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permVec π x = WithLp.toLp 2 fun i ↦ x (π i) := rfl

/-- Coordinate evaluation of `permVec`. -/
@[simp, grind =]
theorem permVec_apply (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permVec π x i = x (π i) := rfl

/-- Identity permutation fixes `x`. -/
@[simp, grind =]
theorem permVec_one (x : EuclideanSpace ℝ (Fin n)) : permVec (1 : Equiv.Perm (Fin n)) x = x := by
  ext i; simp

/-- Composition law for `permVec`: `(x^σ)^π = x^(σ * π)`. -/
@[simp]
theorem permVec_mul (π σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    permVec π (permVec σ x) = permVec (σ * π) x := by
  ext i; simp [Equiv.Perm.mul_apply]

/-- Permuting coordinates preserves the Euclidean norm. -/
@[simp, grind =]
theorem norm_permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖permVec π x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa [permVec_apply] using Equiv.sum_comp π (fun i ↦ (x i) ^ 2)

/-- Permuting coordinates preserves the $\ell_0$ cardinality. -/
@[simp, grind =]
theorem l0Norm_permVec (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.l0Norm (permVec π x) = EuclideanSpace.l0Norm x := by
  rw [← card_activeSupport_eq_l0Norm, ← card_activeSupport_eq_l0Norm]
  refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun i _ j _ h ↦ π.injective h)
    (fun j hj ↦ ⟨π.symm j, ?_, by simp⟩)
  · simpa [permVec_apply] using hi
  · simpa [permVec_apply] using hj

/-- Active support of `permVec π x` is the preimage of `activeSupport x` under `π`. -/
theorem mem_activeSupport_permVec_iff (π : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : i ∈ activeSupport (permVec π x) ↔ π i ∈ activeSupport x := by
  simp

/-- Sorting permutation $\pi \in \widetilde{\mathfrak{S}}(x)$:
$x_{\pi(0)} \ge \cdots \ge x_{\pi(n-1)}$. -/
@[expose, nolint defsWithUnderscore]
def IsSortingPerm (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  Antitone fun i : Fin n ↦ x (π i)

/-- Definitional unfolding of `IsSortingPerm`. -/
theorem isSortingPerm_def (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)) :
    IsSortingPerm x π = Antitone (fun i : Fin n ↦ x (π i)) := rfl

/-- Simplification characterization of `IsSortingPerm`. -/
@[simp, grind =]
theorem isSortingPerm_iff {x : EuclideanSpace ℝ (Fin n)} {π : Equiv.Perm (Fin n)} :
    IsSortingPerm x π ↔ Antitone fun i : Fin n ↦ x (π i) := Iff.rfl

/-- Every vector $x \in \mathbb{R}^n$ admits at least one sorting permutation. -/
theorem exists_isSortingPerm (x : EuclideanSpace ℝ (Fin n)) : ∃ π, IsSortingPerm x π := by
  refine ⟨Tuple.sort (OrderDual.toDual ∘ fun i ↦ x i), fun i j hij ↦ ?_⟩
  have hmono := Tuple.monotone_sort (OrderDual.toDual ∘ fun k ↦ x k) hij
  exact OrderDual.toDual_le_toDual.mp hmono

/-- A set $C \subseteq \mathbb{R}^n$ is type-1 symmetric if it is invariant under coordinate
permutations `permVec π`. -/
@[expose, nolint defsWithUnderscore]
def IsType1Symmetric (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)), x ∈ C → permVec π x ∈ C

/-- Definitional unfolding of `IsType1Symmetric`. -/
theorem isType1Symmetric_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsType1Symmetric C =
      ∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)), x ∈ C → permVec π x ∈ C := rfl

/-- Simplification characterization of `IsType1Symmetric`. -/
@[simp, grind =]
theorem isType1Symmetric_iff {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsType1Symmetric C ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)), x ∈ C → permVec π x ∈ C :=
  Iff.rfl

/-- A set $C \subseteq \mathbb{R}^n$ is nonnegative if every member has nonnegative coordinates. -/
@[expose, nolint defsWithUnderscore]
def IsNonnegSet (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ C, ∀ i : Fin n, 0 ≤ x i

/-- Definitional unfolding of `IsNonnegSet`. -/
theorem isNonnegSet_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsNonnegSet C = ∀ x ∈ C, ∀ i : Fin n, 0 ≤ x i := rfl

/-- Simplification characterization of `IsNonnegSet`. -/
@[simp, grind =]
theorem isNonnegSet_iff {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsNonnegSet C ↔ ∀ x ∈ C, ∀ i : Fin n, 0 ≤ x i := Iff.rfl

/-- A set is nonnegative type-1 symmetric if it is type-1 symmetric and nonnegative. -/
@[expose, nolint defsWithUnderscore]
def IsNonnegType1Symmetric (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsType1Symmetric C ∧ IsNonnegSet C

/-- Definitional unfolding of `IsNonnegType1Symmetric`. -/
theorem isNonnegType1Symmetric_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsNonnegType1Symmetric C = (IsType1Symmetric C ∧ IsNonnegSet C) := rfl

/-- Simplification characterization of `IsNonnegType1Symmetric`. -/
@[simp, grind =]
theorem isNonnegType1Symmetric_iff {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsNonnegType1Symmetric C ↔ IsType1Symmetric C ∧ IsNonnegSet C := Iff.rfl

/-- A set $C \subseteq \mathbb{R}^n$ is type-2 symmetric if it is type-1 symmetric and invariant
under all coordinatewise sign flips $y \in \{-1, 1\}^n$. -/
@[expose, nolint defsWithUnderscore]
def IsType2Symmetric (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsType1Symmetric C ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (y : Fin n → ℝ),
      (∀ i, y i = 1 ∨ y i = -1) → x ∈ C → BoxProjection.signFlip y x ∈ C

/-- Definitional unfolding of `IsType2Symmetric`. -/
theorem isType2Symmetric_def (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsType2Symmetric C =
      (IsType1Symmetric C ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (y : Fin n → ℝ),
          (∀ i, y i = 1 ∨ y i = -1) → x ∈ C → BoxProjection.signFlip y x ∈ C) := rfl

/-- Simplification characterization of `IsType2Symmetric`. -/
@[simp, grind =]
theorem isType2Symmetric_iff {C : Set (EuclideanSpace ℝ (Fin n))} :
    IsType2Symmetric C ↔
      IsType1Symmetric C ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (y : Fin n → ℝ),
          (∀ i, y i = 1 ∨ y i = -1) → x ∈ C → BoxProjection.signFlip y x ∈ C := Iff.rfl

/-- The two symmetric constraint classes considered in `arXiv:2606.28124` (nonnegative type-1
symmetric and type-2 symmetric). -/
inductive SymmetryKind : Type
  | nonnegType1
  | type2

/-- Decidable equality on `SymmetryKind`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqSymmetryKind : DecidableEq SymmetryKind
  | .nonnegType1, .nonnegType1 => isTrue rfl
  | .nonnegType1, .type2 => isFalse (by intro h; cases h)
  | .type2, .nonnegType1 => isFalse (by intro h; cases h)
  | .type2, .type2 => isTrue rfl

/-- Closedness, convexity, and the designated symmetry property for `C` under `kind`. -/
@[expose, nolint defsWithUnderscore]
def IsSymmetricConstraint (kind : SymmetryKind) (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧
    match kind with
    | .nonnegType1 => IsNonnegType1Symmetric C
    | .type2 => IsType2Symmetric C

/-- Definitional unfolding of `IsSymmetricConstraint`. -/
theorem isSymmetricConstraint_def (kind : SymmetryKind)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsSymmetricConstraint kind C =
      (IsClosed C ∧ Convex ℝ C ∧
        match kind with
        | .nonnegType1 => IsNonnegType1Symmetric C
        | .type2 => IsType2Symmetric C) := rfl

/-- Every `IsSymmetricConstraint` set is closed. -/
theorem IsSymmetricConstraint.isClosed {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) : IsClosed C := hC.1

/-- Every `IsSymmetricConstraint` set is convex. -/
theorem IsSymmetricConstraint.convex {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) : Convex ℝ C := hC.2.1

/-- Every `IsSymmetricConstraint` set is type-1 symmetric. -/
theorem IsSymmetricConstraint.isType1Symmetric {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C) :
    IsType1Symmetric C := by
  cases kind with
  | nonnegType1 => exact hC.2.2.1
  | type2 => exact hC.2.2.1

/-- Every point in a nonnegative type-1 symmetric constraint set has nonnegative coordinates. -/
theorem IsSymmetricConstraint.nonneg_of_nonnegType1 {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C)
    (hkind : kind = .nonnegType1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (i : Fin n) :
    0 ≤ x i := by
  subst hkind
  exact hC.2.2.2 x hx i

/-- A type-2 symmetric constraint set is closed under coordinatewise sign flips. -/
theorem IsSymmetricConstraint.signFlip_mem {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C)
    (hkind : kind = .type2) {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    BoxProjection.signFlip y x ∈ C := by
  subst hkind
  exact hC.2.2.2 x y hy hx

/-- Unified symmetry map $\mathbf{p}(x)$: equals $x$ for nonnegative type-1 symmetric sets and
$|x|$ (componentwise absolute value) for type-2 symmetric sets. -/
@[expose, nolint defsWithUnderscore]
def symmMap (kind : SymmetryKind) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  match kind with
  | .nonnegType1 => x
  | .type2 => WithLp.toLp 2 fun i ↦ |x i|

/-- Definitional unfolding of `symmMap`. -/
theorem symmMap_def (kind : SymmetryKind) (x : EuclideanSpace ℝ (Fin n)) :
    symmMap kind x =
      match kind with
      | .nonnegType1 => x
      | .type2 => WithLp.toLp 2 fun i ↦ |x i| := rfl

/-- Evaluation of `symmMap` in the nonnegative type-1 case. -/
@[simp, grind =]
theorem symmMap_nonnegType1 (x : EuclideanSpace ℝ (Fin n)) :
    symmMap .nonnegType1 x = x := rfl

/-- Evaluation of `symmMap` in the type-2 case at coordinate `i`. -/
@[simp, grind =]
theorem symmMap_type2_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    symmMap .type2 x i = |x i| := rfl

/-- Coordinatewise nonnegativity of `symmMap kind x` when `x ∈ C` under `IsSymmetricConstraint`. -/
theorem symmMap_nonneg_of_mem {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSymmetricConstraint kind C) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (i : Fin n) :
    0 ≤ symmMap kind x i := by
  cases kind with
  | nonnegType1 => exact hC.nonneg_of_nonnegType1 rfl hx i
  | type2 => simp [abs_nonneg]

/-- Componentwise relation `symmMap kind x i = |x i|` whenever `x ∈ C` under
`IsSymmetricConstraint`. -/
theorem symmMap_apply_eq_abs_of_mem {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSymmetricConstraint kind C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (i : Fin n) :
    symmMap kind x i = |x i| := by
  cases kind with
  | nonnegType1 => exact (abs_of_nonneg (hC.nonneg_of_nonnegType1 rfl hx i)).symm
  | type2 => rfl

/-- Symmetry-aware BFS ranking score $\sigma_i(x) = \mathbf{p}_i(-g(x))$. -/
@[expose, nolint defsWithUnderscore]
def bfsScore (kind : SymmetryKind)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  symmMap kind (-g x) i

/-- Definitional unfolding of `bfsScore`. -/
theorem bfsScore_def (kind : SymmetryKind)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bfsScore kind g x i = symmMap kind (-g x) i := rfl

/-- In the nonnegative type-1 case, `bfsScore` equals `-g x i`. -/
@[simp, grind =]
theorem bfsScore_nonnegType1 (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bfsScore .nonnegType1 g x i = -(g x i) := rfl

/-- In the type-2 case, `bfsScore` equals `|g x i|`. -/
@[simp, grind =]
theorem bfsScore_type2 (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    bfsScore .type2 g x i = |g x i| := by
  simp [bfsScore_def, abs_neg]

end Symmetry

/-! ### 3. Support restrictions, embeddings, and restricted feasible sets -/

section SupportRestriction

variable {n : ℕ}

/-- Canonical isometric embedding $U_T : \mathbb{R}^{|T|} \to \mathbb{R}^n$ onto coordinates in
`T : Finset (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def embedSupport (T : Finset (Fin n)) :
    EuclideanSpace ℝ T →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w := WithLp.toLp 2 fun i ↦ if hi : i ∈ T then w ⟨i, hi⟩ else 0
  map_add' u v := by
    ext i
    by_cases hi : i ∈ T <;> simp [hi]
  map_smul' c u := by
    ext i
    by_cases hi : i ∈ T <;> simp [hi]
  norm_map' w := by
    classical
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin n, (if hi : i ∈ T then w ⟨i, hi⟩ else 0) ^ 2 =
        ∑ i ∈ T, (if hi : i ∈ T then w ⟨i, hi⟩ else 0) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hiT ↦ ?_).symm
      simp [hiT]
    change ∑ i : Fin n, (if hi : i ∈ T then w ⟨i, hi⟩ else 0) ^ 2 = ∑ j : T, (w j) ^ 2
    rw [hsum, ← Finset.sum_coe_sort T (fun i ↦ (if hi : i ∈ T then w ⟨i, hi⟩ else 0) ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.2]

/-- Coordinate evaluation of `embedSupport T w` at `i ∈ T`. -/
@[simp, grind =]
theorem embedSupport_apply_mem {T : Finset (Fin n)} (w : EuclideanSpace ℝ T) {i : Fin n}
    (hi : i ∈ T) : embedSupport T w i = w ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Coordinate evaluation of `embedSupport T w` at `i ∉ T`. -/
@[simp, grind =]
theorem embedSupport_apply_notMem {T : Finset (Fin n)} (w : EuclideanSpace ℝ T) {i : Fin n}
    (hi : i ∉ T) : embedSupport T w i = 0 :=
  dite_eq_right hi

/-- Any embedded vector `embedSupport T w` has active support contained in `T`. -/
theorem activeSupport_embedSupport_subset (T : Finset (Fin n)) (w : EuclideanSpace ℝ T) :
    activeSupport (embedSupport T w) ⊆ T := by
  intro i hi
  by_contra hiT
  exact (mem_activeSupport_iff.mp hi) (embedSupport_apply_notMem w hiT)

/-- Any embedded vector `embedSupport T w` has $\ell_0$ norm at most `T.card`. -/
theorem l0Norm_embedSupport_le (T : Finset (Fin n)) (w : EuclideanSpace ℝ T) :
    EuclideanSpace.l0Norm (embedSupport T w) ≤ T.card := by
  rw [← card_activeSupport_eq_l0Norm]
  exact Finset.card_le_card (activeSupport_embedSupport_subset T w)

/-- Canonical coordinate restriction $x \mapsto x_T$ (`U_T^\top`) as a continuous linear map. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictSupport (T : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ T where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j : T ↦ x j.1
      map_add' := fun x y ↦ by ext j; rfl
      map_smul' := fun c x ↦ by ext j; rfl }
  cont := by
    refine Continuous.comp (PiLp.continuous_toLp 2 fun _ : T ↦ ℝ) ?_
    exact continuous_pi fun j ↦
      (continuous_apply j.1).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)

/-- Coordinate evaluation of `restrictSupport T x`. -/
@[simp, grind =]
theorem restrictSupport_apply (T : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : T) :
    restrictSupport T x j = x j.1 := rfl

/-- `restrictSupport T` is a left inverse to `embedSupport T` (`U_T^\top U_T = I`). -/
@[simp, grind =]
theorem restrictSupport_embedSupport (T : Finset (Fin n)) (w : EuclideanSpace ℝ T) :
    restrictSupport T (embedSupport T w) = w := by
  ext j
  simp [j.2]

/-- Vectors supported in `T` are recovered by `embedSupport T ∘ restrictSupport T`. -/
theorem embedSupport_restrictSupport_of_subset {T : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : activeSupport x ⊆ T) :
    embedSupport T (restrictSupport T x) = x := by
  ext i
  by_cases hi : i ∈ T
  · simp [hi]
  · have hx0 : x i = 0 := by
      by_contra hne
      exact hi (hx (mem_activeSupport_iff.mpr hne))
    simp [hi, hx0]

/-- Adjoint identity $\langle U_T w, y \rangle = \langle w, y_T \rangle$. -/
theorem inner_embedSupport_eq_inner_restrictSupport (T : Finset (Fin n))
    (w : EuclideanSpace ℝ T) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪embedSupport T w, y⟫_ℝ = ⟪w, restrictSupport T y⟫_ℝ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsub : ∑ i : Fin n, y i * embedSupport T w i =
      ∑ i ∈ T, y i * embedSupport T w i := by
    refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hiT ↦ ?_).symm
    simp [hiT]
  change ∑ i : Fin n, y i * embedSupport T w i = ∑ j : T, restrictSupport T y j * w j
  rw [hsub, ← Finset.sum_coe_sort T (fun i ↦ y i * embedSupport T w i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2]

/-- Symmetric adjoint identity $\langle y, U_T w \rangle = \langle y_T, w \rangle$. -/
theorem inner_eq_inner_restrictSupport (T : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ T) :
    ⟪y, embedSupport T w⟫_ℝ = ⟪restrictSupport T y, w⟫_ℝ := by
  rw [real_inner_comm, inner_embedSupport_eq_inner_restrictSupport, real_inner_comm]

/-- Nonexpansiveness of `restrictSupport T`. -/
theorem norm_restrictSupport_le (T : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖restrictSupport T x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  change ∑ j : T, (x j.1) ^ 2 ≤ ∑ i : Fin n, (x i) ^ 2
  rw [Finset.sum_coe_sort T (fun i ↦ (x i) ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)

/-- Restricted feasible set $C_T = \{w \in \mathbb{R}^{|T|} : U_T w \in C\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def restrictedSet (C : Set (EuclideanSpace ℝ (Fin n))) (T : Finset (Fin n)) :
    Set (EuclideanSpace ℝ T) :=
  embedSupport T ⁻¹' C

/-- Definitional unfolding of `restrictedSet`. -/
theorem restrictedSet_def (C : Set (EuclideanSpace ℝ (Fin n))) (T : Finset (Fin n)) :
    restrictedSet C T = embedSupport T ⁻¹' C := rfl

/-- Membership characterization for `restrictedSet`. -/
@[simp, grind =]
theorem mem_restrictedSet_iff {C : Set (EuclideanSpace ℝ (Fin n))} {T : Finset (Fin n)}
    {w : EuclideanSpace ℝ T} :
    w ∈ restrictedSet C T ↔ embedSupport T w ∈ C := Iff.rfl

/-- If `C` is closed, then `restrictedSet C T` is closed. -/
theorem isClosed_restrictedSet {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C)
    (T : Finset (Fin n)) : IsClosed (restrictedSet C T) :=
  hC.preimage (embedSupport T).continuous

/-- If `C` is convex, then `restrictedSet C T` is convex. -/
theorem convex_restrictedSet {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (T : Finset (Fin n)) : Convex ℝ (restrictedSet C T) :=
  hC.linear_preimage (embedSupport T).toLinearMap

/-- If `x ∈ C` and `activeSupport x ⊆ T`, then `restrictSupport T x ∈ restrictedSet C T`. -/
theorem restrictSupport_mem_restrictedSet {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C)
    (hsupp : activeSupport x ⊆ T) :
    restrictSupport T x ∈ restrictedSet C T := by
  rwa [mem_restrictedSet_iff, embedSupport_restrictSupport_of_subset hsupp]

/-- If `C` contains a vector supported in `T`, then `restrictedSet C T` is nonempty. -/
theorem restrictedSet_nonempty_of_subset {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C)
    (hsupp : activeSupport x ⊆ T) : (restrictedSet C T).Nonempty :=
  ⟨restrictSupport T x, restrictSupport_mem_restrictedSet hx hsupp⟩

/-- Lifted fixed-support feasible set $\mathcal{M}_T = \{x \in C : I_1(x) \subseteq T\}$. -/
@[expose, nolint defsWithUnderscore]
def liftedFixedSupport (C : Set (EuclideanSpace ℝ (Fin n))) (T : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | activeSupport x ⊆ T}

/-- Definitional unfolding of `liftedFixedSupport`. -/
theorem liftedFixedSupport_def (C : Set (EuclideanSpace ℝ (Fin n))) (T : Finset (Fin n)) :
    liftedFixedSupport C T = {x ∈ C | activeSupport x ⊆ T} := rfl

/-- Membership characterization for `liftedFixedSupport`. -/
@[simp, grind =]
theorem mem_liftedFixedSupport_iff {C : Set (EuclideanSpace ℝ (Fin n))} {T : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ liftedFixedSupport C T ↔ x ∈ C ∧ activeSupport x ⊆ T := Iff.rfl

/-- Embedding equivalence between `restrictedSet C T` and `liftedFixedSupport C T`. -/
theorem mem_liftedFixedSupport_iff_exists {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ liftedFixedSupport C T ↔ ∃ w ∈ restrictedSet C T, x = embedSupport T w := by
  constructor
  · rintro ⟨hxC, hsupp⟩
    exact ⟨restrictSupport T x, restrictSupport_mem_restrictedSet hxC hsupp,
      (embedSupport_restrictSupport_of_subset hsupp).symm⟩
  · rintro ⟨w, hwC, rfl⟩
    exact ⟨mem_restrictedSet_iff.mp hwC, activeSupport_embedSupport_subset T w⟩

/-- When `T.card ≤ s`, every point in `liftedFixedSupport C T` lies in `C ∩ sparseSet n s`. -/
theorem liftedFixedSupport_subset_sparse {C : Set (EuclideanSpace ℝ (Fin n))}
    {T : Finset (Fin n)} {s : ℕ} (hcard : T.card ≤ s) :
    liftedFixedSupport C T ⊆ C ∩ sparseSet n s := by
  intro x ⟨hxC, hsupp⟩
  refine ⟨hxC, ?_⟩
  rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
  exact (Finset.card_le_card hsupp).trans hcard

/-- If `C` is convex, then `liftedFixedSupport C T` is convex. -/
theorem convex_liftedFixedSupport {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (T : Finset (Fin n)) : Convex ℝ (liftedFixedSupport C T) := by
  have heq : liftedFixedSupport C T = (embedSupport T).toLinearMap '' restrictedSet C T := by
    ext x
    rw [mem_liftedFixedSupport_iff_exists]
    exact ⟨fun ⟨w, hw, hx⟩ ↦ ⟨w, hw, hx.symm⟩, fun ⟨w, hw, hx⟩ ↦ ⟨w, hw, hx.symm⟩⟩
  rw [heq]
  exact (convex_restrictedSet hC T).linear_image (embedSupport T).toLinearMap

/-- If `C` is closed, then `liftedFixedSupport C T` is closed. -/
theorem isClosed_liftedFixedSupport {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C)
    (T : Finset (Fin n)) : IsClosed (liftedFixedSupport C T) :=
  hC.inter (isClosed_activeSupport_subset T)

end SupportRestriction

end Papers.arxiv_2606_28124
