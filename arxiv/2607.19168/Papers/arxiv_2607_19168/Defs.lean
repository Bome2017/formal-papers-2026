module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omran Ahmadi, Hassan Norouzi, "On the Slice
   Rank of Tensors in P-Echelon Form", arXiv:2607.19168, https://arxiv.org/abs/2607.19168.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PolynomialMethod.TensorSliceRank
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder

/-!
# Definitions for Tensors in `P`-Echelon Form

This module defines the basic objects used in the study of slice rank of tensors in `P`-echelon
form on `[d]`:

1. **Hasse Diagrams and Diagonal Tensors**:
   - `hasseDiagram P`: the Hasse diagram of a partial order `P` on `Fin d` (`hasseDiagram_def`,
     `hasseDiagram_adj`).
   - `diagTuple d a` and `diagSet d A`: the constant diagonal tuple `(a, ..., a)` and the diagonal
     subset of `Fin d → A` (`diagTuple_apply`, `diagTuple_injective`, `diagSet_def`, `mem_diagSet`).
   - `IsDiagonalTensor T`: predicate stating that `T x ≠ 0` implies all coordinates of `x` are
     equal (`isDiagonalTensor_def`, `isDiagonalTensor_iff`).
2. **`P`-Echelon Tuples, `P`-Echelon Tensors, and Coordinate Orientations**:
   - `IsPEchelon P x`: tuple `x : Fin d → A` satisfying `P.le r s → x r ≤ x s` (`isPEchelon_def`,
     `isPEchelon_iff`, `isPEchelon_diagTuple`).
   - `IsTensorPEchelon P T`: tensor `T : (Fin d → A) → F` whose support consists of `P`-echelon
     tuples (`isTensorPEchelon_def`, `isTensorPEchelon_iff`,
     `isTensorPEchelon_iff_mem_tensorSupport`).
   - `orientedRel rev u v`, `OrientedCoord A rev`, and `orientedCoordEquiv A rev`: coordinatewise
     selection between the original order on `A` and its dual order (`orientedRel_def`,
     `orientedRel_false`, `orientedRel_true`, `orientedCoordEquiv_false`,
     `orientedCoordEquiv_true`, `orientedRel_iff_orientedCoord_le`).

## Main declarations

* `Papers.arxiv_2607_19168.hasseDiagram`, `Papers.arxiv_2607_19168.hasseDiagram_def`,
  `Papers.arxiv_2607_19168.hasseDiagram_adj`
* `Papers.arxiv_2607_19168.diagTuple`, `Papers.arxiv_2607_19168.diagTuple_apply`,
  `Papers.arxiv_2607_19168.diagTuple_injective`, `Papers.arxiv_2607_19168.diagSet`,
  `Papers.arxiv_2607_19168.diagSet_def`, `Papers.arxiv_2607_19168.mem_diagSet`
* `Papers.arxiv_2607_19168.IsDiagonalTensor`, `Papers.arxiv_2607_19168.isDiagonalTensor_def`,
  `Papers.arxiv_2607_19168.isDiagonalTensor_iff`
* `Papers.arxiv_2607_19168.IsPEchelon`, `Papers.arxiv_2607_19168.isPEchelon_def`,
  `Papers.arxiv_2607_19168.isPEchelon_iff`, `Papers.arxiv_2607_19168.isPEchelon_diagTuple`
* `Papers.arxiv_2607_19168.IsTensorPEchelon`, `Papers.arxiv_2607_19168.isTensorPEchelon_def`,
  `Papers.arxiv_2607_19168.isTensorPEchelon_iff`,
  `Papers.arxiv_2607_19168.isTensorPEchelon_iff_mem_tensorSupport`
* `Papers.arxiv_2607_19168.orientedRel`, `Papers.arxiv_2607_19168.orientedRel_def`,
  `Papers.arxiv_2607_19168.orientedRel_false`, `Papers.arxiv_2607_19168.orientedRel_true`,
  `Papers.arxiv_2607_19168.OrientedCoord`, `Papers.arxiv_2607_19168.orientedCoordEquiv`,
  `Papers.arxiv_2607_19168.orientedCoordEquiv_false`,
  `Papers.arxiv_2607_19168.orientedCoordEquiv_true`,
  `Papers.arxiv_2607_19168.orientedRel_iff_orientedCoord_le`

## Source correspondence

* Ahmadi and Norouzi (2026), *On the Slice Rank of Tensors in `P`-Echelon Form*
  (`arXiv:2607.19168`): Section 1 (slice rank and diagonal tensors) and Section 2 (`P`-echelon
  tuples, `P`-echelon tensors, diagonal tuples, and coordinate order orientations).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_19168

/-! ### 1. Hasse Diagrams and Diagonal Tensors -/

/-- The Hasse diagram of a partial order `P` on `Fin d`, whose edges are covering pairs in `P`. -/
def hasseDiagram {d : ℕ} (P : PartialOrder (Fin d)) : SimpleGraph (Fin d) :=
  @SimpleGraph.hasse (Fin d) P.toPreorder

/-- Definitional expansion of `hasseDiagram`. -/
theorem hasseDiagram_def {d : ℕ} (P : PartialOrder (Fin d)) :
    hasseDiagram P = @SimpleGraph.hasse (Fin d) P.toPreorder :=
  rfl

/-- Adjacency in `hasseDiagram P` is symmetric covering in `P`. -/
@[simp]
theorem hasseDiagram_adj {d : ℕ} (P : PartialOrder (Fin d)) (r s : Fin d) :
    (hasseDiagram P).Adj r s ↔ @CovBy (Fin d) P.toLT r s ∨ @CovBy (Fin d) P.toLT s r :=
  Iff.rfl

/-- The constant diagonal tuple `(a, ..., a)` in `Fin d → A`. -/
def diagTuple (d : ℕ) {A : Type*} (a : A) : Fin d → A :=
  fun _ ↦ a

/-- Coordinate evaluation of `diagTuple`. -/
@[simp]
theorem diagTuple_apply (d : ℕ) {A : Type*} (a : A) (i : Fin d) :
    diagTuple d a i = a :=
  rfl

/-- For `1 ≤ d`, `diagTuple d` is injective. -/
theorem diagTuple_injective {d : ℕ} (hd : 1 ≤ d) {A : Type*} :
    Function.Injective (diagTuple d (A := A)) :=
  fun _ _ hab ↦ congrFun hab ⟨0, by omega⟩

/-- The diagonal subset `Diag(A ^ d) = {diagTuple d a | a ∈ A}` of `Fin d → A`. -/
noncomputable def diagSet (d : ℕ) (A : Type*) [Fintype A] : Finset (Fin d → A) := by
  classical
  exact Finset.univ.image (diagTuple d)

/-- Definitional expansion of `diagSet`. -/
theorem diagSet_def (d : ℕ) (A : Type*) [Fintype A] :
    diagSet d A = by classical exact Finset.univ.image (diagTuple d) :=
  rfl

/-- Membership characterization of `diagSet`. -/
@[simp, grind =]
theorem mem_diagSet {d : ℕ} {A : Type*} [Fintype A] (x : Fin d → A) :
    x ∈ diagSet d A ↔ ∃ a : A, diagTuple d a = x := by
  classical
  simp [diagSet]

/-- A `d`-tensor `T : (Fin d → A) → F` is *diagonal* if `T x ≠ 0` implies all coordinates
of `x` are equal. -/
def IsDiagonalTensor {d : ℕ} {A F : Type*} [Zero F] (T : (Fin d → A) → F) : Prop :=
  ∀ x : Fin d → A, T x ≠ 0 → ∀ i j : Fin d, x i = x j

/-- Definitional characterization of `IsDiagonalTensor`. -/
theorem isDiagonalTensor_def {d : ℕ} {A F : Type*} [Zero F] (T : (Fin d → A) → F) :
    IsDiagonalTensor T ↔ ∀ x : Fin d → A, T x ≠ 0 → ∀ i j : Fin d, x i = x j :=
  Iff.rfl

/-- Characterization of `IsDiagonalTensor` via coordinate equality on the support. -/
@[simp, grind =]
theorem isDiagonalTensor_iff {d : ℕ} {A F : Type*} [Zero F] (T : (Fin d → A) → F) :
    IsDiagonalTensor T ↔ ∀ x : Fin d → A, T x ≠ 0 → ∀ i j : Fin d, x i = x j :=
  Iff.rfl

/-! ### 2. `P`-Echelon Tuples, `P`-Echelon Tensors, and Coordinate Orientations -/

/-- A tuple `x : Fin d → A` is in *`P`-echelon form* if `P.le r s` implies `x r ≤ x s`. -/
def IsPEchelon {d : ℕ} (P : PartialOrder (Fin d)) {A : Type*} [Preorder A]
    (x : Fin d → A) : Prop :=
  ∀ r s : Fin d, P.le r s → x r ≤ x s

/-- Definitional characterization of `IsPEchelon`. -/
theorem isPEchelon_def {d : ℕ} (P : PartialOrder (Fin d)) {A : Type*} [Preorder A]
    (x : Fin d → A) :
    IsPEchelon P x ↔ ∀ r s : Fin d, P.le r s → x r ≤ x s :=
  Iff.rfl

/-- Characterization of `IsPEchelon`. -/
@[simp, grind =]
theorem isPEchelon_iff {d : ℕ} (P : PartialOrder (Fin d)) {A : Type*} [Preorder A]
    (x : Fin d → A) :
    IsPEchelon P x ↔ ∀ r s : Fin d, P.le r s → x r ≤ x s :=
  Iff.rfl

/-- Every constant diagonal tuple `diagTuple d a` is in `P`-echelon form. -/
theorem isPEchelon_diagTuple {d : ℕ} (P : PartialOrder (Fin d)) {A : Type*} [Preorder A]
    (a : A) :
    IsPEchelon P (diagTuple d a) :=
  fun _ _ _ ↦ le_rfl

/-- A `d`-tensor `T : (Fin d → A) → F` is in *`P`-echelon form* if every tuple in its support
is in `P`-echelon form. -/
def IsTensorPEchelon {d : ℕ} (P : PartialOrder (Fin d)) {A F : Type*} [Preorder A] [Zero F]
    (T : (Fin d → A) → F) : Prop :=
  ∀ x : Fin d → A, T x ≠ 0 → IsPEchelon P x

/-- Definitional characterization of `IsTensorPEchelon`. -/
theorem isTensorPEchelon_def {d : ℕ} (P : PartialOrder (Fin d)) {A F : Type*} [Preorder A]
    [Zero F] (T : (Fin d → A) → F) :
    IsTensorPEchelon P T ↔ ∀ x : Fin d → A, T x ≠ 0 → IsPEchelon P x :=
  Iff.rfl

/-- Characterization of `IsTensorPEchelon`. -/
@[simp, grind =]
theorem isTensorPEchelon_iff {d : ℕ} (P : PartialOrder (Fin d)) {A F : Type*} [Preorder A]
    [Zero F] (T : (Fin d → A) → F) :
    IsTensorPEchelon P T ↔ ∀ x : Fin d → A, T x ≠ 0 → IsPEchelon P x :=
  Iff.rfl

/-- A tensor `T` is in `P`-echelon form if and only if every element of `tensorSupport T` is in
`P`-echelon form. -/
theorem isTensorPEchelon_iff_mem_tensorSupport {d : ℕ} (P : PartialOrder (Fin d))
    {A F : Type*} [Preorder A] [Zero F] [Fintype A] (T : (Fin d → A) → F) :
    IsTensorPEchelon P T ↔ ∀ x ∈ tensorSupport T, IsPEchelon P x := by
  simp [IsTensorPEchelon, mem_tensorSupport]

/-- Coordinatewise order relation on `A` selected by `rev : Bool` (`false` for the original order
`≤`, `true` for the reverse order `≥`). -/
def orientedRel {A : Type*} [LE A] (rev : Bool) (u v : A) : Prop :=
  if rev then v ≤ u else u ≤ v

/-- Definitional characterization of `orientedRel`. -/
theorem orientedRel_def {A : Type*} [LE A] (rev : Bool) (u v : A) :
    orientedRel rev u v ↔ if rev then v ≤ u else u ≤ v :=
  Iff.rfl

/-- With `rev = false`, `orientedRel` is the original order `≤`. -/
@[simp]
theorem orientedRel_false {A : Type*} [LE A] (u v : A) :
    orientedRel false u v ↔ u ≤ v :=
  Iff.rfl

/-- With `rev = true`, `orientedRel` is the reverse order `≥`. -/
@[simp]
theorem orientedRel_true {A : Type*} [LE A] (u v : A) :
    orientedRel true u v ↔ v ≤ u :=
  Iff.rfl

/-- Coordinate type carrying either the original linear order (`false`) or the dual linear order
(`true`) on `A`. -/
abbrev OrientedCoord (A : Type*) : Bool → Type _
  | false => A
  | true => Aᵒᵈ

/-- `Fintype` instance on `OrientedCoord A b`. -/
instance instFintypeOrientedCoord (A : Type*) [Fintype A] :
    ∀ b : Bool, Fintype (OrientedCoord A b)
  | false => ‹Fintype A›
  | true => inferInstanceAs (Fintype Aᵒᵈ)

/-- `LinearOrder` instance on `OrientedCoord A b`. -/
instance instLinearOrderOrientedCoord (A : Type*) [LinearOrder A] :
    ∀ b : Bool, LinearOrder (OrientedCoord A b)
  | false => ‹LinearOrder A›
  | true => inferInstanceAs (LinearOrder Aᵒᵈ)

/-- Canonical equivalence between `A` and `OrientedCoord A b`. -/
def orientedCoordEquiv (A : Type*) : ∀ b : Bool, A ≃ OrientedCoord A b
  | false => Equiv.refl A
  | true => OrderDual.toDual

/-- At `false`, `orientedCoordEquiv A false` is `Equiv.refl A`. -/
@[simp]
theorem orientedCoordEquiv_false (A : Type*) :
    orientedCoordEquiv A false = Equiv.refl A :=
  rfl

/-- At `true`, `orientedCoordEquiv A true` is `OrderDual.toDual`. -/
@[simp]
theorem orientedCoordEquiv_true (A : Type*) :
    orientedCoordEquiv A true = OrderDual.toDual :=
  rfl

/-- The relation `orientedRel b u v` coincides with `≤` in `OrientedCoord A b`. -/
theorem orientedRel_iff_orientedCoord_le {A : Type*} [LinearOrder A] :
    ∀ (b : Bool) (u v : A),
      orientedRel b u v ↔ orientedCoordEquiv A b u ≤ orientedCoordEquiv A b v
  | false, _, _ => Iff.rfl
  | true, _, _ => Iff.rfl

end Papers.arxiv_2607_19168

end
