module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Box-Delaunay graphs of
   large chromatic number", arXiv:2609.01439 (v1), https://arxiv.org/abs/2609.01439v1. Original
   paper copyright (c) 2026 István Tomon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.GraphImmersion.Clique
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Box-Delaunay Graphs, Two-Dimensional Posets, and Permutation Hasse Diagrams

Foundational geometric and order-theoretic infrastructure for István Tomon,
*Box-Delaunay graphs of large chromatic number* (`arXiv:2609.01439v1`):

1. **Planar partial orders and two-dimensional posets**:
   - `PlanarSecond`: a planar subset `S : Set (ℝ × ℝ)` equipped with the second coordinate
     order `(x₁, y₁) ≤₂ (x₂, y₂) ↔ x₁ ≤ x₂ ∧ y₂ ≤ y₁`, together with its equivalence `toSubtype`
     and `le_iff`, `lt_iff`, `covBy_iff` characterizations.
   - `IsTwoDimensionalPoset`: posets order-isomorphic to `(S, ≤₁)` or `(S, ≤₂)` for some
     planar subset `S ⊆ ℝ × ℝ`, equivalence with `∃ S, Nonempty (P ≃o S)` via vertical reflection
     `(x, y) ↦ (x, -y)`, invariance under `OrderIso`, and benchmark witnesses (`Fin n`).
2. **Box-Delaunay graphs and Hasse decomposition**:
   - `planarSecondHasse`: Hasse diagram of `PlanarSecond S` on `S`.
   - `boxDelaunayGraph`: box-Delaunay (rectangle-visibility) graph on a finite planar
     point set `P : Finset (ℝ × ℝ)`, equivalent formulations via minimal closed bounding boxes
     `Set.uIcc`, positive-area closed rectangles, and open axis-parallel rectangles `Set.Ioo`,
     the decomposition `boxDelaunayGraph P = hasse P ⊔ planarSecondHasse P`, and the resulting
     independence-number, chromatic-number, and color-class bounds.
   - `boxDelaunayGraphEucl` and `boxDelaunayGraphEuclIso`: Euclidean
     `L²`-plane (`EuclideanSpace ℝ (Fin 2)`) box-Delaunay graph and canonical graph isomorphism.
3. **Permutation dominance posets, Hasse diagrams, slices, and direct-sum truncation**:
   - `DominancePoset`, `permHasseGraph`, `permPointSet`, and
     `permPointSetEucl`: dominance poset on `Fin n`, permutation Hasse diagram,
     planar embedding `P_π = {(i, π(i))}`, graph isomorphism `permHasseGraphIsoPointSet`, and
     comparison bounds for `indepNum` and `chromaticNumber` against `boxDelaunayGraph`.
   - Exact benchmark invariants: `permHasseGraph_one`,
     `indepNum_pathGraph`, `toNat_chromaticNumber_pathGraph`,
     `permHasseGraph_revPerm`, and `indepNum_permHasseGraph_revPerm`.
   - `permHasseGraphInduceSliceIso` and `permHasseGraph_induce_slice_iso`:
     induced-subgraph isomorphism for order-isolated slices inside order-convex intervals.
   - `directSumRepeat` and `directSumTrunc`: iterated direct sum and
     prefix-truncated permutation construction reducing general `n` to dyadic block sizes `n₀` via
     `indepNum_permHasseGraph_directSumTrunc_le`.

## Main declarations

- `PlanarSecond`, `PlanarSecond.toSubtype`, `PlanarSecond.ofSubtype`,
  `PlanarSecond.orderIsoPreimageNegSnd`, `IsTwoDimensionalPoset`,
  `isTwoDimensionalPoset_iff_exists_orderIso`, `isTwoDimensionalPoset_fin`.
- `planarSecondHasse`, `boxDelaunayGraph`,
  `boxDelaunayGraph_adj_iff_uIcc`, `boxDelaunayGraph_adj_iff_pos_Icc`,
  `boxDelaunayGraph_adj_iff_Ioo`, `boxDelaunayGraph_eq_hasse_sup`,
  `indepNum_boxDelaunayGraph_le_hasse`,
  `chromaticNumber_hasse_le_boxDelaunayGraph`,
  `toNat_chromaticNumber_hasse_le_boxDelaunayGraph`,
  `boxDelaunayGraphEucl`, `boxDelaunayGraphEuclIso`.
- `DominancePoset`, `isTwoDimensionalPoset_dominancePoset`,
  `permHasseGraph`, `permHasseGraph_adj`,
  `permHasseGraph_adj_of_lt`, `permPointSet`,
  `permPointSetEucl`, `permHasseGraphIsoPointSet`,
  `indepNum_boxDelaunayGraph_permPointSet_le`,
  `toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraph`,
  `indepNum_boxDelaunayGraphEucl_permPointSetEucl_le`,
  `toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraphEucl`,
  `permHasseGraph_one`, `indepNum_pathGraph`,
  `toNat_chromaticNumber_pathGraph`, `permHasseGraph_revPerm`,
  `indepNum_permHasseGraph_revPerm`, `permHasseGraphInduceSliceIso`,
  `permHasseGraph_induce_slice_iso`, `directSumRepeat`,
  `directSumTrunc`, `indepNum_permHasseGraph_directSumTrunc_le`.

## Source correspondence

Corresponds to `delaunay.tex`:
- Section 1 (lines 70–85): `boxDelaunayGraph`, `boxDelaunayGraphEucl`,
  `PlanarSecond`, `IsTwoDimensionalPoset`, `planarSecondHasse`,
  `boxDelaunayGraph_eq_hasse_sup`, `indepNum_boxDelaunayGraph_le_hasse`,
  `toNat_chromaticNumber_hasse_le_boxDelaunayGraph`, `permPointSet`,
  `permHasseGraphIsoPointSet`, and chromatic–independence reductions supporting
  `\label{thm:main1}` and `\label{thm:main}`.
- Section 2 (lines 94–97, 159–162): `permHasseGraph`, `permHasseGraph_adj`,
  `directSumTrunc`, `indepNum_permHasseGraph_directSumTrunc_le`,
  `permHasseGraphInduceSliceIso`, and `permHasseGraph_induce_slice_iso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01439

/-! ### 1. Planar Partial Orders and Two-Dimensional Posets -/

/-- Type synonym equipping a planar subset `S : Set (ℝ × ℝ)` with the second planar partial order
`≼₂`, defined by `(x₁, y₁) ≤ (x₂, y₂)` iff `x₁ ≤ x₂` and `y₂ ≤ y₁`. -/
def PlanarSecond (S : Set (ℝ × ℝ)) : Type := S

namespace PlanarSecond

section Basic

variable {S : Set (ℝ × ℝ)}

/-- Canonical equivalence from `PlanarSecond S` to the underlying subtype `S`. -/
def toSubtype : PlanarSecond S ≃ S := Equiv.refl _

/-- Canonical equivalence from the subtype `S` to `PlanarSecond S`. -/
def ofSubtype : S ≃ PlanarSecond S := Equiv.refl _

@[simp, grind =] theorem toSubtype_symm_eq : (toSubtype (S := S)).symm = ofSubtype := rfl
@[simp, grind =] theorem ofSubtype_symm_eq : (ofSubtype (S := S)).symm = toSubtype := rfl
@[simp, grind =] theorem toSubtype_ofSubtype (x : S) : toSubtype (ofSubtype x) = x := rfl
@[simp, grind =] theorem ofSubtype_toSubtype (a : PlanarSecond S) : ofSubtype (toSubtype a) = a :=
  rfl

/-- Transfer `Nonempty` from `S` to `PlanarSecond S`. -/
instance instNonempty [h : Nonempty S] : Nonempty (PlanarSecond S) := h

/-- Transfer `Subsingleton` from `S` to `PlanarSecond S`. -/
instance instSubsingleton [h : Subsingleton S] : Subsingleton (PlanarSecond S) := h

/-- Transfer `Finite` from `S` to `PlanarSecond S`. -/
instance instFinite [h : Finite S] : Finite (PlanarSecond S) := h

/-- Transfer `Fintype` from `S` to `PlanarSecond S`. -/
instance instFintype [h : Fintype S] : Fintype (PlanarSecond S) := h

/-- Transfer `DecidableEq` from `S` to `PlanarSecond S`. -/
noncomputable instance instDecidableEq : DecidableEq (PlanarSecond S) :=
  toSubtype.decidableEq

/-- The second planar partial order on `S : Set (ℝ × ℝ)`: `(x₁, y₁) ≤ (x₂, y₂)` holds iff
`x₁ ≤ x₂` and `y₂ ≤ y₁`. -/
instance instPartialOrder : PartialOrder (PlanarSecond S) where
  le a b := (toSubtype a).1.1 ≤ (toSubtype b).1.1 ∧ (toSubtype b).1.2 ≤ (toSubtype a).1.2
  le_refl a := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩
  le_antisymm a b hab hba := toSubtype.injective <| Subtype.ext <|
    Prod.ext (le_antisymm hab.1 hba.1) (le_antisymm hba.2 hab.2)

@[simp, grind =] theorem le_iff {a b : PlanarSecond S} :
    a ≤ b ↔ (toSubtype a).1.1 ≤ (toSubtype b).1.1 ∧ (toSubtype b).1.2 ≤ (toSubtype a).1.2 :=
  Iff.rfl

@[simp, grind =] theorem lt_iff {a b : PlanarSecond S} :
    a < b ↔ (toSubtype a).1.1 ≤ (toSubtype b).1.1 ∧
      (toSubtype b).1.2 ≤ (toSubtype a).1.2 ∧ a ≠ b := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  refine ⟨fun ⟨hab, hnba⟩ ↦ ⟨hab.1, hab.2, fun heq ↦ hnba (heq ▸ hab)⟩, fun ⟨hx, hy, hne⟩ ↦
    ⟨⟨hx, hy⟩, fun ⟨hx', hy'⟩ ↦ hne (toSubtype.injective <| Subtype.ext <|
      Prod.ext (le_antisymm hx hx') (le_antisymm hy' hy))⟩⟩

@[simp, grind =] theorem covBy_iff {a b : PlanarSecond S} :
    a ⋖ b ↔ (toSubtype a).1.1 ≤ (toSubtype b).1.1 ∧
      (toSubtype b).1.2 ≤ (toSubtype a).1.2 ∧ a ≠ b ∧
      ∀ z ∈ S, (toSubtype a).1.1 ≤ z.1 → z.1 ≤ (toSubtype b).1.1 →
        (toSubtype b).1.2 ≤ z.2 → z.2 ≤ (toSubtype a).1.2 →
        z = (toSubtype a).1 ∨ z = (toSubtype b).1 := by
  rw [covBy_iff_wcovBy_and_lt, wcovBy_iff_le_and_eq_or_eq, lt_iff, le_iff]
  refine ⟨fun ⟨⟨_, hall⟩, hx, hy, hne⟩ ↦ ⟨hx, hy, hne, fun z hz h1 h2 h3 h4 ↦ ?_⟩,
    fun ⟨hx, hy, hne, hall⟩ ↦ ⟨⟨⟨hx, hy⟩, fun c h1 h2 ↦ ?_⟩, hx, hy, hne⟩⟩
  · rcases hall (ofSubtype ⟨z, hz⟩) ⟨h1, h4⟩ ⟨h2, h3⟩ with hca | hcb
    · exact Or.inl (congrArg (Subtype.val ∘ toSubtype) hca)
    · exact Or.inr (congrArg (Subtype.val ∘ toSubtype) hcb)
  · rcases hall (toSubtype c).1 (toSubtype c).2 h1.1 h2.1 h2.2 h1.2 with hca | hcb
    · exact Or.inl (toSubtype.injective (Subtype.ext hca))
    · exact Or.inr (toSubtype.injective (Subtype.ext hcb))

/-- Vertical reflection `(x, y) ↦ (x, -y)` identifies `PlanarSecond S` order-isomorphically with
the preimage subset `((fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' S)` under the standard product order. -/
def orderIsoPreimageNegSnd (S : Set (ℝ × ℝ)) :
    PlanarSecond S ≃o ((fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' S : Set (ℝ × ℝ)) where
  toFun a := ⟨((toSubtype a).1.1, -(toSubtype a).1.2), by
    simpa only [Set.mem_preimage, neg_neg] using (toSubtype a).2⟩
  invFun q := ofSubtype ⟨(q.1.1, -q.1.2), q.2⟩
  left_inv a := by
    apply toSubtype.injective
    ext <;> simp
  right_inv q := by
    ext <;> simp
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, Prod.mk_le_mk, neg_le_neg_iff, le_iff]

@[simp, grind =] theorem coe_orderIsoPreimageNegSnd_apply (a : PlanarSecond S) :
    ((orderIsoPreimageNegSnd S a : ((fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' S : Set (ℝ × ℝ))) : ℝ × ℝ) =
      ((toSubtype a).1.1, -(toSubtype a).1.2) :=
  rfl

@[simp, grind =] theorem toSubtype_orderIsoPreimageNegSnd_symm_apply
    (q : ((fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' S : Set (ℝ × ℝ))) :
    (toSubtype ((orderIsoPreimageNegSnd S).symm q) : ℝ × ℝ) = (q.1.1, -q.1.2) :=
  rfl

end Basic

end PlanarSecond

/-- A poset `P` is *two-dimensional* if it is order-isomorphic either to `(S, ≤₁)` or to
`PlanarSecond S` (`(S, ≤₂)`) for some planar point set `S : Set (ℝ × ℝ)`. -/
def IsTwoDimensionalPoset (P : Type*) [PartialOrder P] : Prop :=
  ∃ S : Set (ℝ × ℝ), Nonempty (P ≃o S) ∨ Nonempty (P ≃o PlanarSecond S)

theorem isTwoDimensionalPoset_def (P : Type*) [PartialOrder P] :
    IsTwoDimensionalPoset P ↔
      ∃ S : Set (ℝ × ℝ), Nonempty (P ≃o S) ∨ Nonempty (P ≃o PlanarSecond S) :=
  Iff.rfl

/-- Reflecting the second coordinate `(x, y) ↦ (x, -y)` shows that `P` is a two-dimensional poset
if and only if `P` is order-isomorphic to a subset of `ℝ × ℝ` under the standard product order. -/
theorem isTwoDimensionalPoset_iff_exists_orderIso {P : Type*} [PartialOrder P] :
    IsTwoDimensionalPoset P ↔ ∃ S : Set (ℝ × ℝ), Nonempty (P ≃o S) := by
  refine ⟨?_, fun ⟨S, hS⟩ ↦ ⟨S, Or.inl hS⟩⟩
  rintro ⟨S, h1 | h2⟩
  · exact ⟨S, h1⟩
  · obtain ⟨e⟩ := h2
    exact ⟨(fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹' S, ⟨e.trans (PlanarSecond.orderIsoPreimageNegSnd S)⟩⟩

/-- Every planar subset `S : Set (ℝ × ℝ)` under the product order is a two-dimensional poset. -/
theorem isTwoDimensionalPoset_subtype (S : Set (ℝ × ℝ)) : IsTwoDimensionalPoset S :=
  ⟨S, Or.inl ⟨OrderIso.refl S⟩⟩

/-- Every `PlanarSecond S` poset is a two-dimensional poset. -/
theorem isTwoDimensionalPoset_planarSecond (S : Set (ℝ × ℝ)) :
    IsTwoDimensionalPoset (PlanarSecond S) :=
  ⟨S, Or.inr ⟨OrderIso.refl (PlanarSecond S)⟩⟩

/-- Two-dimensionality of posets transfers across order isomorphisms. -/
theorem IsTwoDimensionalPoset.of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (hP : IsTwoDimensionalPoset P) (e : P ≃o Q) : IsTwoDimensionalPoset Q := by
  rw [isTwoDimensionalPoset_iff_exists_orderIso] at hP ⊢
  obtain ⟨S, ⟨f⟩⟩ := hP
  exact ⟨S, ⟨e.symm.trans f⟩⟩

/-- Order-isomorphic posets are simultaneously two-dimensional. -/
theorem isTwoDimensionalPoset_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : IsTwoDimensionalPoset P ↔ IsTwoDimensionalPoset Q :=
  ⟨fun h ↦ h.of_orderIso e, fun h ↦ h.of_orderIso e.symm⟩

/-- Every finite linear chain `Fin n` is a two-dimensional poset via the diagonal embedding
`i ↦ (i, i)`. -/
theorem isTwoDimensionalPoset_fin (n : ℕ) : IsTwoDimensionalPoset (Fin n) := by
  rw [isTwoDimensionalPoset_iff_exists_orderIso]
  let f : Fin n → ℝ × ℝ := fun i ↦ ((i.val : ℝ), (i.val : ℝ))
  have hf : StrictMono f := fun i j hij ↦ by
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    exact lt_of_le_of_ne ⟨hlt.le, hlt.le⟩ (fun h ↦ hlt.ne (Prod.mk.inj h).1)
  exact ⟨Set.range f, ⟨(OrderEmbedding.ofStrictMono f hf).orderIso⟩⟩

/-! ### 2. Box-Delaunay Graphs and Hasse Diagram Decomposition -/

/-- Hasse diagram of the second planar partial order `PlanarSecond S`, transported to the
vertex subtype `S`. -/
def planarSecondHasse (S : Set (ℝ × ℝ)) : SimpleGraph S :=
  (SimpleGraph.hasse (PlanarSecond S)).comap PlanarSecond.ofSubtype

theorem planarSecondHasse_def (S : Set (ℝ × ℝ)) :
    planarSecondHasse S =
      (SimpleGraph.hasse (PlanarSecond S)).comap PlanarSecond.ofSubtype :=
  rfl

/-- Canonical graph isomorphism between `planarSecondHasse S` and `hasse (PlanarSecond S)`. -/
def planarSecondHasseIso (S : Set (ℝ × ℝ)) :
    planarSecondHasse S ≃g SimpleGraph.hasse (PlanarSecond S) :=
  SimpleGraph.Iso.comap PlanarSecond.ofSubtype (SimpleGraph.hasse (PlanarSecond S))

@[simp, grind =] theorem planarSecondHasseIso_apply {S : Set (ℝ × ℝ)} (x : S) :
    planarSecondHasseIso S x = PlanarSecond.ofSubtype x :=
  rfl

@[simp, grind =] theorem planarSecondHasseIso_symm_apply {S : Set (ℝ × ℝ)}
    (a : PlanarSecond S) :
    (planarSecondHasseIso S).symm a = PlanarSecond.toSubtype a :=
  rfl

@[simp, grind =] theorem planarSecondHasse_adj {S : Set (ℝ × ℝ)} {x y : S} :
    (planarSecondHasse S).Adj x y ↔
      PlanarSecond.ofSubtype x ⋖ PlanarSecond.ofSubtype y ∨
        PlanarSecond.ofSubtype y ⋖ PlanarSecond.ofSubtype x :=
  Iff.rfl

/-- Explicit coordinate characterization of adjacency in `planarSecondHasse S`. -/
theorem planarSecondHasse_adj_iff {S : Set (ℝ × ℝ)} {x y : S} :
    (planarSecondHasse S).Adj x y ↔
      (x.1.1 ≤ y.1.1 ∧ y.1.2 ≤ x.1.2 ∧ x ≠ y ∧
        ∀ z ∈ S, x.1.1 ≤ z.1 → z.1 ≤ y.1.1 → y.1.2 ≤ z.2 → z.2 ≤ x.1.2 → z = x.1 ∨ z = y.1) ∨
      (y.1.1 ≤ x.1.1 ∧ x.1.2 ≤ y.1.2 ∧ y ≠ x ∧
        ∀ z ∈ S, y.1.1 ≤ z.1 → z.1 ≤ x.1.1 → x.1.2 ≤ z.2 → z.2 ≤ y.1.2 → z = y.1 ∨ z = x.1) := by
  simp only [planarSecondHasse_adj, PlanarSecond.covBy_iff,
    PlanarSecond.toSubtype_ofSubtype, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- The *box-Delaunay graph* (or *rectangle-visibility graph*) `D_box(P)` on a finite planar point
set `P : Finset (ℝ × ℝ)`: distinct points `x, y ∈ P` are adjacent if and only if some closed
axis-parallel rectangle `[a₁, b₁] × [a₂, b₂]` contains `x` and `y` and no other point of `P`. -/
def boxDelaunayGraph (P : Finset (ℝ × ℝ)) : SimpleGraph P where
  Adj x y :=
    x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      x.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
      y.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
      ∀ z ∈ P, z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1
  symm.symm := by
    rintro x y ⟨hne, a₁, b₁, a₂, b₂, hb₁, hb₂, hx, hy, hz⟩
    exact ⟨hne.symm, a₁, b₁, a₂, b₂, hb₁, hb₂, hy, hx, fun z hzP hmem ↦ (hz z hzP hmem).symm⟩
  loopless := ⟨fun x ⟨hne, _⟩ ↦ hne rfl⟩

theorem boxDelaunayGraph_def (P : Finset (ℝ × ℝ)) :
    (boxDelaunayGraph P).Adj = fun x y ↦
      x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
        x.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
        y.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
        ∀ z ∈ P, z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1 :=
  rfl

@[simp, grind =] theorem boxDelaunayGraph_adj {P : Finset (ℝ × ℝ)} {x y : P} :
    (boxDelaunayGraph P).Adj x y ↔
      x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
        x.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
        y.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
        ∀ z ∈ P, z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1 :=
  Iff.rfl

/-- Thickening helper: when the minimal closed bounding box of `x, y ∈ P` contains no other point
of the finite set `P`, thickening by a positive margin `δ > 0` yields an open rectangle
`(a₁, b₁) × (a₂, b₂)` containing `x` and `y` whose closure `[a₁, b₁] × [a₂, b₂]` still avoids
every point of `P \ {x, y}`. -/
private theorem exists_thickened_box_of_uIcc {P : Finset (ℝ × ℝ)} {x y : P}
    (h : ∀ z ∈ P, z ∈ Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2 → z = x.1 ∨ z = y.1) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < b₁ ∧ a₂ < b₂ ∧
      x.1 ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ∧
      y.1 ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ∧
      ∀ z ∈ P, z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1 := by
  classical
  let gap : ℝ × ℝ → ℝ := fun z ↦
    max (max (min x.1.1 y.1.1 - z.1) (z.1 - max x.1.1 y.1.1))
      (max (min x.1.2 y.1.2 - z.2) (z.2 - max x.1.2 y.1.2))
  let Q : Finset (ℝ × ℝ) := P.filter fun z ↦ z ≠ x.1 ∧ z ≠ y.1
  have hgap_pos : ∀ z ∈ Q, 0 < gap z := fun z hzQ ↦ by
    have hz := Finset.mem_filter.mp hzQ
    have hnot : z ∉ Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2 := fun hmem ↦ by
      rcases h z hz.1 hmem with rfl | rfl
      · exact hz.2.1 rfl
      · exact hz.2.2 rfl
    simp only [Set.mem_prod, Set.uIcc, Set.mem_Icc, not_and_or, not_le] at hnot
    dsimp only [gap]
    simp only [lt_max_iff, sub_pos]
    rcases hnot with (h1 | h1) | (h2 | h2)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  obtain ⟨δ, hδpos, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Q, δ < gap z := by
    by_cases hQ : Q.Nonempty
    · let m := (Q.image gap).min' (hQ.image gap)
      have hmpos : 0 < m := (Finset.lt_min'_iff _ _).mpr fun v hv ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        exact hgap_pos z hz
      refine ⟨m / 2, half_pos hmpos, fun z hz ↦ (half_lt_self hmpos).trans_le ?_⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem gap hz)
    · rw [Finset.not_nonempty_iff_eq_empty] at hQ
      exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hQ] at hz⟩
  refine ⟨min x.1.1 y.1.1 - δ, max x.1.1 y.1.1 + δ, min x.1.2 y.1.2 - δ, max x.1.2 y.1.2 + δ,
    by linarith [min_le_max (a := x.1.1) (b := y.1.1)],
    by linarith [min_le_max (a := x.1.2) (b := y.1.2)], ?_, ?_, ?_⟩
  · simp only [Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith [min_le_left x.1.1 y.1.1], by linarith [le_max_left x.1.1 y.1.1]⟩,
      ⟨by linarith [min_le_left x.1.2 y.1.2], by linarith [le_max_left x.1.2 y.1.2]⟩⟩
  · simp only [Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith [min_le_right x.1.1 y.1.1], by linarith [le_max_right x.1.1 y.1.1]⟩,
      ⟨by linarith [min_le_right x.1.2 y.1.2], by linarith [le_max_right x.1.2 y.1.2]⟩⟩
  · intro z hzP hzmem
    by_contra hne
    push Not at hne
    have hlt := hδlt z (Finset.mem_filter.mpr ⟨hzP, hne⟩)
    simp only [gap, lt_max_iff] at hlt
    simp only [Set.mem_prod, Set.mem_Icc] at hzmem
    rcases hlt with (h1 | h1) | (h2 | h2) <;> linarith

/-- Two points `x, y ∈ P` are adjacent in `boxDelaunayGraph P` if and only if `x ≠ y` and their
minimal closed bounding box `Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2` contains no other
element of `P`. -/
theorem boxDelaunayGraph_adj_iff_uIcc {P : Finset (ℝ × ℝ)} {x y : P} :
    (boxDelaunayGraph P).Adj x y ↔
      x ≠ y ∧ ∀ z ∈ P, z ∈ Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2 → z = x.1 ∨ z = y.1 := by
  rw [boxDelaunayGraph_adj]
  refine ⟨fun ⟨hne, a₁, b₁, a₂, b₂, _, _, hx, hy, hz⟩ ↦ ⟨hne, fun z hzP hzu ↦ hz z hzP ?_⟩,
    fun ⟨hne, hu⟩ ↦ ⟨hne, min x.1.1 y.1.1, max x.1.1 y.1.1, min x.1.2 y.1.2, max x.1.2 y.1.2,
      min_le_max, min_le_max,
      ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩, ⟨Set.right_mem_uIcc, Set.right_mem_uIcc⟩, hu⟩⟩
  exact ⟨Set.uIcc_subset_Icc hx.1 hy.1 hzu.1, Set.uIcc_subset_Icc hx.2 hy.2 hzu.2⟩

/-- Adjacency in `boxDelaunayGraph P` is equivalent to the existence of a positive-area closed
axis-parallel rectangle `[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁` and `a₂ < b₂`) containing `x` and `y`
and no other element of `P`. -/
theorem boxDelaunayGraph_adj_iff_pos_Icc {P : Finset (ℝ × ℝ)} {x y : P} :
    (boxDelaunayGraph P).Adj x y ↔
      x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < b₁ ∧ a₂ < b₂ ∧
        x.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
        y.1 ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ∧
        ∀ z ∈ P, z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1 := by
  refine ⟨fun hadj ↦ ?_, fun ⟨hne, a₁, b₁, a₂, b₂, h1, h2, hx, hy, hz⟩ ↦
    ⟨hne, a₁, b₁, a₂, b₂, h1.le, h2.le, hx, hy, hz⟩⟩
  obtain ⟨hne, hu⟩ := boxDelaunayGraph_adj_iff_uIcc.mp hadj
  obtain ⟨a₁, b₁, a₂, b₂, h1, h2, hx, hy, hz⟩ := exists_thickened_box_of_uIcc hu
  exact ⟨hne, a₁, b₁, a₂, b₂, h1, h2,
    ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩,
    ⟨Set.Ioo_subset_Icc_self hy.1, Set.Ioo_subset_Icc_self hy.2⟩, hz⟩

/-- Adjacency in `boxDelaunayGraph P` is equivalent to the existence of an open axis-parallel
rectangle `(a₁, b₁) × (a₂, b₂)` (`a₁ < b₁` and `a₂ < b₂`) containing `x` and `y` and no other
element of `P`. -/
theorem boxDelaunayGraph_adj_iff_Ioo {P : Finset (ℝ × ℝ)} {x y : P} :
    (boxDelaunayGraph P).Adj x y ↔
      x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < b₁ ∧ a₂ < b₂ ∧
        x.1 ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ∧
        y.1 ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ∧
        ∀ z ∈ P, z ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ → z = x.1 ∨ z = y.1 := by
  rw [boxDelaunayGraph_adj_iff_uIcc]
  refine ⟨fun ⟨hne, hu⟩ ↦ ?_, fun ⟨hne, a₁, b₁, a₂, b₂, _, _, hx, hy, hz⟩ ↦ ⟨hne, fun z hzP hzu ↦
    hz z hzP
      ⟨⟨(lt_min hx.1.1 hy.1.1).trans_le hzu.1.1, hzu.1.2.trans_lt (max_lt hx.1.2 hy.1.2)⟩,
       ⟨(lt_min hx.2.1 hy.2.1).trans_le hzu.2.1, hzu.2.2.trans_lt (max_lt hx.2.2 hy.2.2)⟩⟩⟩⟩
  obtain ⟨a₁, b₁, a₂, b₂, h1, h2, hx, hy, hz⟩ := exists_thickened_box_of_uIcc hu
  exact ⟨hne, a₁, b₁, a₂, b₂, h1, h2, hx, hy, fun z hzP hmem ↦
    hz z hzP ⟨Set.Ioo_subset_Icc_self hmem.1, Set.Ioo_subset_Icc_self hmem.2⟩⟩

private theorem covBy_finset_planar_iff {P : Finset (ℝ × ℝ)} {x y : P} :
    x ⋖ y ↔ x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 ∧ x ≠ y ∧
      ∀ z ∈ P, x.1.1 ≤ z.1 → z.1 ≤ y.1.1 → x.1.2 ≤ z.2 → z.2 ≤ y.1.2 → z = x.1 ∨ z = y.1 := by
  rw [covBy_iff_wcovBy_and_lt, wcovBy_iff_le_and_eq_or_eq, lt_iff_le_and_ne]
  refine ⟨fun ⟨⟨_, hall⟩, ⟨hx, hy⟩, hne⟩ ↦ ⟨hx, hy, hne, fun z hz h1 h2 h3 h4 ↦ ?_⟩,
    fun ⟨hx, hy, hne, hall⟩ ↦ ⟨⟨⟨hx, hy⟩, fun c h1 h2 ↦ ?_⟩, ⟨hx, hy⟩, hne⟩⟩
  · rcases hall ⟨z, hz⟩ ⟨h1, h3⟩ ⟨h2, h4⟩ with hcx | hcy
    · exact Or.inl (congrArg Subtype.val hcx)
    · exact Or.inr (congrArg Subtype.val hcy)
  · rcases hall c.1 c.2 h1.1 h2.1 h1.2 h2.2 with hcx | hcy
    · exact Or.inl (Subtype.ext hcx)
    · exact Or.inr (Subtype.ext hcy)

/-- The box-Delaunay graph of a finite planar point set `P` equals the union of the Hasse diagrams
of the two planar coordinate partial orders `(P, ≤₁)` and `(P, ≤₂)`. -/
theorem boxDelaunayGraph_eq_hasse_sup (P : Finset (ℝ × ℝ)) :
    boxDelaunayGraph P = SimpleGraph.hasse P ⊔ planarSecondHasse (P : Set (ℝ × ℝ)) := by
  ext x y
  rw [boxDelaunayGraph_adj_iff_uIcc, SimpleGraph.sup_adj, SimpleGraph.hasse_adj,
    planarSecondHasse_adj_iff, covBy_finset_planar_iff, covBy_finset_planar_iff]
  simp only [Finset.mem_coe]
  rcases le_total x.1.1 y.1.1 with hx | hx <;> rcases le_total x.1.2 y.1.2 with hy | hy
  · have hu : Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2 =
        Set.Icc x.1.1 y.1.1 ×ˢ Set.Icc x.1.2 y.1.2 := by
      rw [Set.uIcc_of_le hx, Set.uIcc_of_le hy]
    rw [hu]
    refine ⟨fun ⟨hne, hz⟩ ↦ Or.inl (Or.inl ⟨hx, hy, hne, fun z hzP h1 h2 h3 h4 ↦
      hz z hzP ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩), ?_⟩
    rintro ((⟨_, _, hne, hz⟩ | ⟨hx', hy', hne, hz⟩) | (⟨_, hy', hne, hz⟩ | ⟨hx', _, hne, hz⟩))
    · exact ⟨hne, fun z hzP h ↦ hz z hzP h.1.1 h.1.2 h.2.1 h.2.2⟩
    · exact absurd (Subtype.ext (Prod.ext (le_antisymm hx hx') (le_antisymm hy hy'))) hne.symm
    · have heqy : x.1.2 = y.1.2 := le_antisymm hy hy'
      exact ⟨hne, fun z hzP h ↦ hz z hzP h.1.1 h.1.2 (heqy ▸ h.2.1) (heqy ▸ h.2.2)⟩
    · have heqx : x.1.1 = y.1.1 := le_antisymm hx hx'
      exact ⟨hne.symm, fun z hzP h ↦ (hz z hzP (heqx ▸ h.1.1) (heqx ▸ h.1.2) h.2.1 h.2.2).symm⟩
  · have hu : Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2 =
        Set.Icc x.1.1 y.1.1 ×ˢ Set.Icc y.1.2 x.1.2 := by
      rw [Set.uIcc_of_le hx, Set.uIcc_of_ge hy]
    rw [hu]
    refine ⟨fun ⟨hne, hz⟩ ↦ Or.inr (Or.inl ⟨hx, hy, hne, fun z hzP h1 h2 h3 h4 ↦
      hz z hzP ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩), ?_⟩
    rintro ((⟨_, hy', hne, hz⟩ | ⟨hx', _, hne, hz⟩) | (⟨_, _, hne, hz⟩ | ⟨hx', hy', hne, hz⟩))
    · have heqy : x.1.2 = y.1.2 := le_antisymm hy' hy
      exact ⟨hne, fun z hzP h ↦ hz z hzP h.1.1 h.1.2 (heqy.symm ▸ h.2.1) (heqy.symm ▸ h.2.2)⟩
    · have heqx : x.1.1 = y.1.1 := le_antisymm hx hx'
      exact ⟨hne.symm, fun z hzP h ↦ (hz z hzP (heqx ▸ h.1.1) (heqx ▸ h.1.2) h.2.1 h.2.2).symm⟩
    · exact ⟨hne, fun z hzP h ↦ hz z hzP h.1.1 h.1.2 h.2.1 h.2.2⟩
    · exact absurd (Subtype.ext (Prod.ext (le_antisymm hx hx') (le_antisymm hy' hy))) hne.symm
  · have hu : Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2 =
        Set.Icc y.1.1 x.1.1 ×ˢ Set.Icc x.1.2 y.1.2 := by
      rw [Set.uIcc_of_ge hx, Set.uIcc_of_le hy]
    rw [hu]
    refine ⟨fun ⟨hne, hz⟩ ↦ Or.inr (Or.inr ⟨hx, hy, hne.symm, fun z hzP h1 h2 h3 h4 ↦
      (hz z hzP ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩).symm⟩), ?_⟩
    rintro ((⟨hx', _, hne, hz⟩ | ⟨_, hy', hne, hz⟩) | (⟨hx', hy', hne, hz⟩ | ⟨_, _, hne, hz⟩))
    · have heqx : x.1.1 = y.1.1 := le_antisymm hx' hx
      exact ⟨hne, fun z hzP h ↦ hz z hzP (heqx.symm ▸ h.1.1) (heqx.symm ▸ h.1.2) h.2.1 h.2.2⟩
    · have heqy : x.1.2 = y.1.2 := le_antisymm hy hy'
      exact ⟨hne.symm, fun z hzP h ↦ (hz z hzP h.1.1 h.1.2 (heqy ▸ h.2.1) (heqy ▸ h.2.2)).symm⟩
    · exact absurd (Subtype.ext (Prod.ext (le_antisymm hx' hx) (le_antisymm hy hy'))) hne
    · exact ⟨hne.symm, fun z hzP h ↦ (hz z hzP h.1.1 h.1.2 h.2.1 h.2.2).symm⟩
  · have hu : Set.uIcc x.1.1 y.1.1 ×ˢ Set.uIcc x.1.2 y.1.2 =
        Set.Icc y.1.1 x.1.1 ×ˢ Set.Icc y.1.2 x.1.2 := by
      rw [Set.uIcc_of_ge hx, Set.uIcc_of_ge hy]
    rw [hu]
    refine ⟨fun ⟨hne, hz⟩ ↦ Or.inl (Or.inr ⟨hx, hy, hne.symm, fun z hzP h1 h2 h3 h4 ↦
      (hz z hzP ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩).symm⟩), ?_⟩
    rintro ((⟨hx', hy', hne, hz⟩ | ⟨_, _, hne, hz⟩) | (⟨hx', _, hne, hz⟩ | ⟨_, hy', hne, hz⟩))
    · exact absurd (Subtype.ext (Prod.ext (le_antisymm hx' hx) (le_antisymm hy' hy))) hne
    · exact ⟨hne.symm, fun z hzP h ↦ (hz z hzP h.1.1 h.1.2 h.2.1 h.2.2).symm⟩
    · have heqx : x.1.1 = y.1.1 := le_antisymm hx' hx
      exact ⟨hne, fun z hzP h ↦ hz z hzP (heqx.symm ▸ h.1.1) (heqx.symm ▸ h.1.2) h.2.1 h.2.2⟩
    · have heqy : x.1.2 = y.1.2 := le_antisymm hy' hy
      exact ⟨hne.symm, fun z hzP h ↦
        (hz z hzP h.1.1 h.1.2 (heqy.symm ▸ h.2.1) (heqy.symm ▸ h.2.2)).symm⟩

/-- The independence number of `boxDelaunayGraph P` is at most the independence number of the
Hasse diagram `hasse P` of `(P, ≤₁)`. -/
theorem indepNum_boxDelaunayGraph_le_hasse (P : Finset (ℝ × ℝ)) :
    (boxDelaunayGraph P).indepNum ≤ (SimpleGraph.hasse P).indepNum := by
  rw [boxDelaunayGraph_eq_hasse_sup]
  exact SimpleGraph.indepNum_anti le_sup_left

/-- The independence number of `boxDelaunayGraph P` is also at most the independence number of
`planarSecondHasse P`. -/
theorem indepNum_boxDelaunayGraph_le_planarSecondHasse (P : Finset (ℝ × ℝ)) :
    (boxDelaunayGraph P).indepNum ≤ (planarSecondHasse (P : Set (ℝ × ℝ))).indepNum := by
  rw [boxDelaunayGraph_eq_hasse_sup]
  exact SimpleGraph.indepNum_anti le_sup_right

/-- The chromatic number of `hasse P` is at most the chromatic number of `boxDelaunayGraph P`. -/
theorem chromaticNumber_hasse_le_boxDelaunayGraph (P : Finset (ℝ × ℝ)) :
    (SimpleGraph.hasse P).chromaticNumber ≤ (boxDelaunayGraph P).chromaticNumber := by
  rw [boxDelaunayGraph_eq_hasse_sup]
  exact SimpleGraph.chromaticNumber_mono _ le_sup_left

/-- Natural-number chromatic number monotonicity between `hasse P` and `boxDelaunayGraph P`. -/
theorem toNat_chromaticNumber_hasse_le_boxDelaunayGraph (P : Finset (ℝ × ℝ)) :
    (SimpleGraph.hasse P).chromaticNumber.toNat ≤ (boxDelaunayGraph P).chromaticNumber.toNat := by
  have hfin : (boxDelaunayGraph P).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (boxDelaunayGraph P).chromaticNumber_le_card
  exact ENat.toNat_le_toNat (chromaticNumber_hasse_le_boxDelaunayGraph P) hfin

/-- Color-class cardinality inequality `|P| ≤ α(D_box(P)) · χ(D_box(P))` for
`boxDelaunayGraph P`. -/
theorem card_le_indepNum_mul_toNat_chromaticNumber_boxDelaunayGraph (P : Finset (ℝ × ℝ)) :
    P.card ≤ (boxDelaunayGraph P).indepNum * (boxDelaunayGraph P).chromaticNumber.toNat := by
  simpa only [Fintype.card_coe] using
    SimpleGraph.card_le_indepNum_mul_toNat_chromaticNumber (boxDelaunayGraph P)

/-- Box-Delaunay graph on a finite point set `P` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`
with respect to closed axis-parallel rectangles `{p | p 0 ∈ [a₁, b₁] ∧ p 1 ∈ [a₂, b₂]}`. -/
def boxDelaunayGraphEucl (P : Finset (EuclideanSpace ℝ (Fin 2))) : SimpleGraph P where
  Adj x y :=
    x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      (x.1 0 ∈ Set.Icc a₁ b₁ ∧ x.1 1 ∈ Set.Icc a₂ b₂) ∧
      (y.1 0 ∈ Set.Icc a₁ b₁ ∧ y.1 1 ∈ Set.Icc a₂ b₂) ∧
      ∀ z ∈ P, z 0 ∈ Set.Icc a₁ b₁ ∧ z 1 ∈ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1
  symm.symm := by
    rintro x y ⟨hne, a₁, b₁, a₂, b₂, hb₁, hb₂, hx, hy, hz⟩
    exact ⟨hne.symm, a₁, b₁, a₂, b₂, hb₁, hb₂, hy, hx, fun z hzP hmem ↦ (hz z hzP hmem).symm⟩
  loopless := ⟨fun x ⟨hne, _⟩ ↦ hne rfl⟩

theorem boxDelaunayGraphEucl_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (boxDelaunayGraphEucl P).Adj = fun x y ↦
      x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
        (x.1 0 ∈ Set.Icc a₁ b₁ ∧ x.1 1 ∈ Set.Icc a₂ b₂) ∧
        (y.1 0 ∈ Set.Icc a₁ b₁ ∧ y.1 1 ∈ Set.Icc a₂ b₂) ∧
        ∀ z ∈ P, z 0 ∈ Set.Icc a₁ b₁ ∧ z 1 ∈ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1 :=
  rfl

@[simp, grind =] theorem boxDelaunayGraphEucl_adj {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {x y : P} :
    (boxDelaunayGraphEucl P).Adj x y ↔
      x ≠ y ∧ ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
        (x.1 0 ∈ Set.Icc a₁ b₁ ∧ x.1 1 ∈ Set.Icc a₂ b₂) ∧
        (y.1 0 ∈ Set.Icc a₁ b₁ ∧ y.1 1 ∈ Set.Icc a₂ b₂) ∧
        ∀ z ∈ P, z 0 ∈ Set.Icc a₁ b₁ ∧ z 1 ∈ Set.Icc a₂ b₂ → z = x.1 ∨ z = y.1 :=
  Iff.rfl

/-- Canonical graph isomorphism between `boxDelaunayGraphEucl P` on `EuclideanSpace ℝ (Fin 2)` and
`boxDelaunayGraph` on its coordinate image `P.image fun p ↦ (p 0, p 1)` in `ℝ × ℝ`. -/
noncomputable def boxDelaunayGraphEuclIso (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    boxDelaunayGraphEucl P ≃g boxDelaunayGraph (P.image fun p ↦ (p 0, p 1)) :=
  have hinj : Function.Injective (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) := fun p q hpq ↦ by
    obtain ⟨h0, h1⟩ := Prod.mk.inj hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  let e : P ≃ (P.image fun p ↦ (p 0, p 1)) := Equiv.ofBijective
    (fun x : P ↦ ⟨(x.1 0, x.1 1), Finset.mem_image_of_mem _ x.2⟩)
    ⟨fun x y hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)),
     fun ⟨_, hq⟩ ↦ by
       obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
       exact ⟨⟨p, hp⟩, rfl⟩⟩
  { toEquiv := e
    map_rel_iff' := fun {x y} ↦ by
      change (boxDelaunayGraph (P.image fun p ↦ (p 0, p 1))).Adj (e x) (e y) ↔
        (boxDelaunayGraphEucl P).Adj x y
      rw [boxDelaunayGraph_adj, boxDelaunayGraphEucl_adj, e.injective.ne_iff]
      have hex : ((e x : P.image fun p ↦ (p 0, p 1)) : ℝ × ℝ) = (x.1 0, x.1 1) := rfl
      have hey : ((e y : P.image fun p ↦ (p 0, p 1)) : ℝ × ℝ) = (y.1 0, y.1 1) := rfl
      refine and_congr_right fun _ ↦ exists₄_congr fun a₁ b₁ a₂ b₂ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [hex, hey, Set.mem_prod, Set.mem_prod]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun hz z hzP hmem ↦ ?_, fun hz q hq hmem ↦ ?_⟩
      · rcases hz (z 0, z 1) (Finset.mem_image_of_mem _ hzP) hmem with hzx | hzy
        · exact Or.inl (hinj hzx)
        · exact Or.inr (hinj hzy)
      · obtain ⟨z, hzP, rfl⟩ := Finset.mem_image.mp hq
        rcases hz z hzP hmem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl }

@[simp, grind =] theorem coe_boxDelaunayGraphEuclIso_apply
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (x : P) :
    ((boxDelaunayGraphEuclIso P x : P.image fun p ↦ (p 0, p 1)) : ℝ × ℝ) = (x.1 0, x.1 1) :=
  rfl

@[simp, grind =] theorem boxDelaunayGraphEuclIso_symm_apply_apply
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (x : P) :
    (boxDelaunayGraphEuclIso P).symm ⟨(x.1 0, x.1 1), Finset.mem_image_of_mem _ x.2⟩ = x :=
  (boxDelaunayGraphEuclIso P).symm_apply_apply x

/-- Color-class cardinality inequality `|P| ≤ α(D_box^Eucl(P)) · χ(D_box^Eucl(P))` for
`boxDelaunayGraphEucl P`. -/
theorem card_le_indepNum_mul_toNat_chromaticNumber_boxDelaunayGraphEucl
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    P.card ≤ (boxDelaunayGraphEucl P).indepNum *
      (boxDelaunayGraphEucl P).chromaticNumber.toNat := by
  simpa only [Fintype.card_coe] using
    SimpleGraph.card_le_indepNum_mul_toNat_chromaticNumber (boxDelaunayGraphEucl P)

/-! ### 3. Permutation Dominance Posets, Hasse Diagrams, Slices, and Direct-Sum Truncation -/

/-- Wrapper equipping `Fin n` with the dominance partial order of a permutation
`π : Equiv.Perm (Fin n)`, defined by `i ≤ j` iff `i.val ≤ j.val` and `(π i).val ≤ (π j).val`. -/
structure DominancePoset {n : ℕ} (π : Equiv.Perm (Fin n)) : Type where
  /-- Construct an element of `DominancePoset π` from an index in `Fin n`. -/
  mk (π) ::
  /-- Underlying index in `Fin n` of an element of `DominancePoset π`. -/
  val : Fin n

namespace DominancePoset

section Basic

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- Canonical equivalence from `DominancePoset π` to `Fin n`. -/
def toFin : DominancePoset π ≃ Fin n where
  toFun := val
  invFun := mk π
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence from `Fin n` to `DominancePoset π`. -/
def ofFin : Fin n ≃ DominancePoset π := toFin.symm

@[simp, grind =] theorem toFin_symm_eq : (toFin (π := π)).symm = ofFin := rfl
@[simp, grind =] theorem ofFin_symm_eq : (ofFin (π := π)).symm = toFin := rfl
@[simp, grind =] theorem toFin_ofFin (i : Fin n) : toFin (ofFin (π := π) i) = i := rfl
@[simp, grind =] theorem ofFin_toFin (a : DominancePoset π) : ofFin (toFin a) = a := rfl

/-- Computable `Fintype` instance on `DominancePoset π`. -/
instance instFintype : Fintype (DominancePoset π) :=
  Fintype.ofEquiv (Fin n) ofFin

/-- Computable `DecidableEq` instance on `DominancePoset π`. -/
instance instDecidableEq : DecidableEq (DominancePoset π) :=
  toFin.decidableEq

/-- `DominancePoset π` is nonempty whenever `NeZero n`. -/
instance instNonempty [NeZero n] : Nonempty (DominancePoset π) :=
  ⟨ofFin 0⟩

/-- Dominance partial order on `DominancePoset π`: `a ≤ b` iff `(toFin a).val ≤ (toFin b).val`
and `(π (toFin a)).val ≤ (π (toFin b)).val`. -/
instance instPartialOrder : PartialOrder (DominancePoset π) where
  le a b := (toFin a).val ≤ (toFin b).val ∧ (π (toFin a)).val ≤ (π (toFin b)).val
  le_refl a := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  le_antisymm a b hab hba := toFin.injective (Fin.ext (le_antisymm hab.1 hba.1))

@[simp, grind =] theorem le_iff {a b : DominancePoset π} :
    a ≤ b ↔ (toFin a).val ≤ (toFin b).val ∧ (π (toFin a)).val ≤ (π (toFin b)).val :=
  Iff.rfl

/-- Computable decidability of `≤` on `DominancePoset π`. -/
instance instDecidableLE : DecidableRel (@LE.le (DominancePoset π) _) :=
  fun _ _ ↦ decidable_of_iff' _ le_iff

@[simp, grind =] theorem lt_iff {a b : DominancePoset π} :
    a < b ↔ toFin a < toFin b ∧ π (toFin a) < π (toFin b) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hnba⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le⟩, fun ⟨h1', _⟩ ↦
    not_lt_of_ge h1' h1⟩⟩
  have hne : toFin a ≠ toFin b := fun heq ↦ hnba ⟨(congrArg Fin.val heq).ge,
    (congrArg (Fin.val ∘ π) heq).ge⟩
  exact ⟨lt_of_le_of_ne h1 hne, lt_of_le_of_ne h2 (π.injective.ne hne)⟩

/-- Computable decidability of `<` on `DominancePoset π`. -/
instance instDecidableLT : DecidableRel (@LT.lt (DominancePoset π) _) :=
  fun _ _ ↦ decidable_of_iff' _ lt_iff

@[simp, grind =] theorem covBy_iff {a b : DominancePoset π} :
    a ⋖ b ↔ toFin a < toFin b ∧ π (toFin a) < π (toFin b) ∧
      ¬ ∃ ℓ : Fin n, toFin a < ℓ ∧ ℓ < toFin b ∧ π (toFin a) < π ℓ ∧ π ℓ < π (toFin b) := by
  rw [CovBy, lt_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hall⟩ ↦ ⟨h1, h2, fun ⟨ℓ, hℓ1, hℓ2, hπ1, hπ2⟩ ↦
    hall (c := ofFin ℓ) (lt_iff.mpr ⟨by simpa using hℓ1, by simpa using hπ1⟩)
      (lt_iff.mpr ⟨by simpa using hℓ2, by simpa using hπ2⟩)⟩,
    fun ⟨h1, h2, hno⟩ ↦ ⟨⟨h1, h2⟩, fun c hac hcb ↦ hno ?_⟩⟩
  rw [lt_iff] at hac hcb
  exact ⟨toFin c, hac.1, hcb.1, hac.2, hcb.2⟩

end Basic

end DominancePoset

/-- Planar point set `P_π = {(i, π(i)) : i ∈ [n]}` in `ℝ × ℝ` associated with a permutation
`π : Equiv.Perm (Fin n)`. -/
noncomputable def permPointSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (ℝ × ℝ) :=
  Finset.univ.image fun i : Fin n ↦ ((i.val : ℝ), ((π i).val : ℝ))

theorem permPointSet_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permPointSet π = Finset.univ.image fun i : Fin n ↦ ((i.val : ℝ), ((π i).val : ℝ)) :=
  rfl

@[simp, grind =] theorem mem_permPointSet {n : ℕ} {π : Equiv.Perm (Fin n)} {p : ℝ × ℝ} :
    p ∈ permPointSet π ↔ ∃ i : Fin n, ((i.val : ℝ), ((π i).val : ℝ)) = p := by
  simp [permPointSet]

private theorem permPointMap_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (fun i : Fin n ↦ ((i.val : ℝ), ((π i).val : ℝ))) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_injective (Prod.mk.inj h).1)

@[simp, grind =] theorem card_permPointSet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permPointSet π).card = n := by
  rw [permPointSet, Finset.card_image_of_injective _ (permPointMap_injective π), Finset.card_fin]

/-- Euclidean planar point set `P_π` in `EuclideanSpace ℝ (Fin 2)` associated with a permutation
`π : Equiv.Perm (Fin n)`. -/
noncomputable def permPointSetEucl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image fun i : Fin n ↦ WithLp.toLp 2 ![(i.val : ℝ), ((π i).val : ℝ)]

theorem permPointSetEucl_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permPointSetEucl π =
      Finset.univ.image fun i : Fin n ↦ WithLp.toLp 2 ![(i.val : ℝ), ((π i).val : ℝ)] :=
  rfl

@[simp, grind =] theorem mem_permPointSetEucl {n : ℕ} {π : Equiv.Perm (Fin n)}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ permPointSetEucl π ↔
      ∃ i : Fin n, WithLp.toLp 2 ![(i.val : ℝ), ((π i).val : ℝ)] = p := by
  simp [permPointSetEucl]

private theorem permPointEuclMap_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (fun i : Fin n ↦ (WithLp.toLp 2 ![(i.val : ℝ), ((π i).val : ℝ)] :
      EuclideanSpace ℝ (Fin 2))) := by
  intro i j hij
  have h0 : ((WithLp.toLp 2 ![(i.val : ℝ), ((π i).val : ℝ)] :
      EuclideanSpace ℝ (Fin 2)) 0) =
      ((WithLp.toLp 2 ![(j.val : ℝ), ((π j).val : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
  exact Fin.ext (by simpa using h0)

@[simp, grind =] theorem card_permPointSetEucl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permPointSetEucl π).card = n := by
  rw [permPointSetEucl, Finset.card_image_of_injective _ (permPointEuclMap_injective π),
    Finset.card_fin]

@[simp, grind =] theorem image_coords_permPointSetEucl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permPointSetEucl π).image (fun p ↦ (p 0, p 1)) = permPointSet π := by
  rw [permPointSetEucl, Finset.image_image, permPointSet]
  rfl

/-- Canonical order isomorphism from `DominancePoset π` onto the planar point set `permPointSet π`
ordered coordinatewise in `ℝ × ℝ`. -/
noncomputable def dominancePosetOrderIsoPointSet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    DominancePoset π ≃o permPointSet π :=
  let e : DominancePoset π ≃ permPointSet π := Equiv.ofBijective
    (fun a : DominancePoset π ↦
      ⟨(((DominancePoset.toFin a).val : ℝ), ((π (DominancePoset.toFin a)).val : ℝ)),
        mem_permPointSet.mpr ⟨DominancePoset.toFin a, rfl⟩⟩)
    ⟨fun a b hab ↦ DominancePoset.toFin.injective
      (Fin.ext (Nat.cast_injective (Prod.mk.inj (congrArg Subtype.val hab)).1)),
     fun ⟨p, hp⟩ ↦ by
       obtain ⟨i, rfl⟩ := mem_permPointSet.mp hp
       exact ⟨DominancePoset.ofFin i, rfl⟩⟩
  { toEquiv := e
    map_rel_iff' := fun {a b} ↦ by
      change (e a : ℝ × ℝ) ≤ (e b : ℝ × ℝ) ↔ a ≤ b
      change (((DominancePoset.toFin a).val : ℝ), ((π (DominancePoset.toFin a)).val : ℝ)) ≤
        (((DominancePoset.toFin b).val : ℝ), ((π (DominancePoset.toFin b)).val : ℝ)) ↔ _
      simp only [Prod.mk_le_mk, Nat.cast_le, DominancePoset.le_iff] }

/-- Every permutation dominance poset `DominancePoset π` is a two-dimensional poset. -/
theorem isTwoDimensionalPoset_dominancePoset {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsTwoDimensionalPoset (DominancePoset π) :=
  ⟨permPointSet π, Or.inl ⟨dominancePosetOrderIsoPointSet π⟩⟩

/-- The *Hasse diagram* of a permutation `π : Equiv.Perm (Fin n)`, defined on vertex set `Fin n`
by transporting `SimpleGraph.hasse (DominancePoset π)` along `DominancePoset.toFin`. -/
def permHasseGraph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  (SimpleGraph.hasse (DominancePoset π)).comap DominancePoset.ofFin

theorem permHasseGraph_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHasseGraph π = (SimpleGraph.hasse (DominancePoset π)).comap DominancePoset.ofFin :=
  rfl

/-- Computable decidability of adjacency in `permHasseGraph π`. -/
instance instDecidableRelPermHasseGraphAdj {n : ℕ} (π : Equiv.Perm (Fin n)) :
    DecidableRel (permHasseGraph π).Adj :=
  inferInstanceAs <| DecidableRel
    ((SimpleGraph.hasse (DominancePoset π)).comap DominancePoset.ofFin).Adj

/-- Graph isomorphism between `permHasseGraph π` and `SimpleGraph.hasse (DominancePoset π)`. -/
def permHasseGraphIsoDominance {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHasseGraph π ≃g SimpleGraph.hasse (DominancePoset π) :=
  SimpleGraph.Iso.comap DominancePoset.ofFin (SimpleGraph.hasse (DominancePoset π))

@[simp, grind =] theorem permHasseGraph_adj {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n} :
    (permHasseGraph π).Adj i j ↔
      (i < j ∧ π i < π j ∧ ¬∃ ℓ : Fin n, i < ℓ ∧ ℓ < j ∧ π i < π ℓ ∧ π ℓ < π j) ∨
      (j < i ∧ π j < π i ∧ ¬∃ ℓ : Fin n, j < ℓ ∧ ℓ < i ∧ π j < π ℓ ∧ π ℓ < π i) := by
  simp only [permHasseGraph, SimpleGraph.comap_adj, SimpleGraph.hasse_adj,
    DominancePoset.covBy_iff, DominancePoset.toFin_ofFin]

/-- For `i < j`, `i` and `j` are adjacent in `permHasseGraph π` if and only if `π i < π j` and no
intermediate index `ℓ` satisfies `i < ℓ < j` and `π i < π ℓ < π j`. -/
theorem permHasseGraph_adj_of_lt {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n} (hij : i < j) :
    (permHasseGraph π).Adj i j ↔
      π i < π j ∧ ¬∃ ℓ : Fin n, i < ℓ ∧ ℓ < j ∧ π i < π ℓ ∧ π ℓ < π j := by
  rw [permHasseGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.2.1, h1.2.2⟩) (fun h2 ↦ absurd h2.1 (lt_asymm hij)),
    fun h ↦ Or.inl ⟨hij, h.1, h.2⟩⟩

/-- Canonical graph isomorphism between `permHasseGraph π` on `Fin n` and the Hasse diagram
`SimpleGraph.hasse (permPointSet π)` of the planar point set `P_π`. -/
noncomputable def permHasseGraphIsoPointSet {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHasseGraph π ≃g SimpleGraph.hasse (permPointSet π) where
  toEquiv := DominancePoset.ofFin.trans (dominancePosetOrderIsoPointSet π).toEquiv
  map_rel_iff' {i j} := by
    let e := dominancePosetOrderIsoPointSet π
    have hcov : ∀ a b : DominancePoset π, e a ⋖ e b ↔ a ⋖ b := fun a b ↦ by
      rw [CovBy, CovBy, e.lt_iff_lt]
      exact and_congr_right fun _ ↦ ⟨fun h c hac hcb ↦ h (e.lt_iff_lt.mpr hac)
        (e.lt_iff_lt.mpr hcb), fun h q haq hqb ↦ by
          obtain ⟨c, rfl⟩ := e.surjective q
          exact h (e.lt_iff_lt.mp haq) (e.lt_iff_lt.mp hqb)⟩
    change (SimpleGraph.hasse (permPointSet π)).Adj
        (e (DominancePoset.ofFin i)) (e (DominancePoset.ofFin j)) ↔
      (permHasseGraph π).Adj i j
    rw [SimpleGraph.hasse_adj, hcov, hcov]
    rfl

@[simp, grind =] theorem coe_permHasseGraphIsoPointSet_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (i : Fin n) :
    ((permHasseGraphIsoPointSet π i : permPointSet π) : ℝ × ℝ) = ((i.val : ℝ), ((π i).val : ℝ)) :=
  rfl

/-- The independence number of the box-Delaunay graph of `permPointSet π` is at most the
independence number of `permHasseGraph π`. -/
theorem indepNum_boxDelaunayGraph_permPointSet_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (boxDelaunayGraph (permPointSet π)).indepNum ≤ (permHasseGraph π).indepNum :=
  (indepNum_boxDelaunayGraph_le_hasse (permPointSet π)).trans
    (SimpleGraph.indepNum_eq_of_iso (permHasseGraphIsoPointSet π).symm).le

/-- The independence number of the Euclidean box-Delaunay graph of `permPointSetEucl π` is at most
the independence number of `permHasseGraph π`. -/
theorem indepNum_boxDelaunayGraphEucl_permPointSetEucl_le {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (boxDelaunayGraphEucl (permPointSetEucl π)).indepNum ≤
      (permHasseGraph π).indepNum := by
  rw [SimpleGraph.indepNum_eq_of_iso (boxDelaunayGraphEuclIso (permPointSetEucl π)),
    image_coords_permPointSetEucl]
  exact indepNum_boxDelaunayGraph_permPointSet_le π

/-- The chromatic number of `permHasseGraph π` is at most the chromatic number of
`boxDelaunayGraph (permPointSet π)`. -/
theorem chromaticNumber_permHasseGraph_le_boxDelaunayGraph {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permHasseGraph π).chromaticNumber ≤
      (boxDelaunayGraph (permPointSet π)).chromaticNumber :=
  ((permHasseGraph π).chromaticNumber_mono_of_hom (permHasseGraphIsoPointSet π).toHom).trans
    (chromaticNumber_hasse_le_boxDelaunayGraph (permPointSet π))

/-- Natural-number chromatic number inequality `χ(Hasse(π)) ≤ χ(D_box(P_π))`. -/
theorem toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraph {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permHasseGraph π).chromaticNumber.toNat ≤
      (boxDelaunayGraph (permPointSet π)).chromaticNumber.toNat := by
  have hfin : (boxDelaunayGraph (permPointSet π)).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (boxDelaunayGraph (permPointSet π)).chromaticNumber_le_card
  exact ENat.toNat_le_toNat (chromaticNumber_permHasseGraph_le_boxDelaunayGraph π) hfin

/-- The chromatic number of `permHasseGraph π` is at most the chromatic number of
`boxDelaunayGraphEucl (permPointSetEucl π)`. -/
theorem chromaticNumber_permHasseGraph_le_boxDelaunayGraphEucl {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permHasseGraph π).chromaticNumber ≤
      (boxDelaunayGraphEucl (permPointSetEucl π)).chromaticNumber := by
  have heq : (boxDelaunayGraph (permPointSet π)).chromaticNumber =
      (boxDelaunayGraphEucl (permPointSetEucl π)).chromaticNumber := by
    rw [← image_coords_permPointSetEucl π]
    exact le_antisymm
      (SimpleGraph.chromaticNumber_mono_of_hom
        (boxDelaunayGraphEuclIso (permPointSetEucl π)).symm.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom
        (boxDelaunayGraphEuclIso (permPointSetEucl π)).toHom)
  exact heq ▸ chromaticNumber_permHasseGraph_le_boxDelaunayGraph π

/-- Natural-number chromatic number inequality `χ(Hasse(π)) ≤ χ(D_box^Eucl(P_π))`. -/
theorem toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraphEucl {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    (permHasseGraph π).chromaticNumber.toNat ≤
      (boxDelaunayGraphEucl (permPointSetEucl π)).chromaticNumber.toNat := by
  have hfin : (boxDelaunayGraphEucl (permPointSetEucl π)).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (boxDelaunayGraphEucl (permPointSetEucl π)).chromaticNumber_le_card
  exact ENat.toNat_le_toNat (chromaticNumber_permHasseGraph_le_boxDelaunayGraphEucl π) hfin

/-- Color-class inequality `n ≤ α(Hasse(π)) · χ(Hasse(π))` for `permHasseGraph π`. -/
theorem le_indepNum_mul_toNat_chromaticNumber_permHasseGraph {n : ℕ} (π : Equiv.Perm (Fin n)) :
    n ≤ (permHasseGraph π).indepNum * (permHasseGraph π).chromaticNumber.toNat := by
  simpa only [Fintype.card_fin] using
    SimpleGraph.card_le_indepNum_mul_toNat_chromaticNumber (permHasseGraph π)

/-- Combined reduction `n ≤ α(Hasse(π)) · χ(D_box(P_π))` bounding the box-Delaunay chromatic
number directly from the permutation Hasse independence number. -/
theorem le_indepNum_permHasseGraph_mul_toNat_chromaticNumber_boxDelaunayGraph {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    n ≤ (permHasseGraph π).indepNum *
      (boxDelaunayGraph (permPointSet π)).chromaticNumber.toNat :=
  (le_indepNum_mul_toNat_chromaticNumber_permHasseGraph π).trans
    (Nat.mul_le_mul_left _ (toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraph π))

/-- Euclidean counterpart `n ≤ α(Hasse(π)) · χ(D_box^Eucl(P_π))`. -/
theorem le_indepNum_permHasseGraph_mul_toNat_chromaticNumber_boxDelaunayGraphEucl {n : ℕ}
    (π : Equiv.Perm (Fin n)) :
    n ≤ (permHasseGraph π).indepNum *
      (boxDelaunayGraphEucl (permPointSetEucl π)).chromaticNumber.toNat :=
  (le_indepNum_mul_toNat_chromaticNumber_permHasseGraph π).trans
    (Nat.mul_le_mul_left _ (toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraphEucl π))

/-! #### Benchmark Invariants: Identity Permutation and Path Graphs -/

/-- The Hasse diagram of the identity permutation `1 : Equiv.Perm (Fin n)` equals the path graph
`SimpleGraph.pathGraph n`. -/
@[simp, grind =] theorem permHasseGraph_one (n : ℕ) :
    permHasseGraph (1 : Equiv.Perm (Fin n)) = SimpleGraph.pathGraph n := by
  ext i j
  rw [permHasseGraph_adj, SimpleGraph.pathGraph, SimpleGraph.hasse_adj, CovBy, CovBy]
  simp only [Equiv.Perm.coe_one, id_eq, not_exists]
  refine or_congr ?_ ?_ <;>
    exact ⟨fun ⟨h, _, hall⟩ ↦ ⟨h, fun ℓ hiℓ hℓj ↦ hall ℓ ⟨hiℓ, hℓj, hiℓ, hℓj⟩⟩,
      fun ⟨h, hall⟩ ↦ ⟨h, h, fun ℓ ⟨hiℓ, hℓj, _, _⟩ ↦ hall hiℓ hℓj⟩⟩

/-- The independence number of the path graph `SimpleGraph.pathGraph n` equals `(n + 1) / 2`. -/
@[simp, grind =] theorem indepNum_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph n).indepNum = (n + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (SimpleGraph.pathGraph n).exists_isNIndepSet_indepNum
    let halfMap : Fin n → Fin ((n + 1) / 2) := fun i ↦ ⟨i.val / 2, by omega⟩
    have hinj : Set.InjOn halfMap (I : Set (Fin n)) := fun u hu v hv heq ↦ by
      by_contra hne
      have hdiv : u.val / 2 = v.val / 2 := congrArg Fin.val heq
      have huv_val : u.val ≠ v.val := Fin.val_ne_of_ne hne
      have hadj : (SimpleGraph.pathGraph n).Adj u v :=
        SimpleGraph.pathGraph_adj.mpr (by omega)
      exact hI.isIndepSet hu hv hne hadj
    calc (SimpleGraph.pathGraph n).indepNum = I.card := hI.card_eq.symm
      _ = (I.image halfMap).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin ((n + 1) / 2)) := Finset.card_le_univ _
      _ = (n + 1) / 2 := Fintype.card_fin _
  · let evenEmb : Fin ((n + 1) / 2) ↪ Fin n :=
      ⟨fun k ↦ ⟨2 * k.val, by omega⟩, fun a b h ↦ Fin.ext (by
        have hv : 2 * a.val = 2 * b.val := congrArg Fin.val h
        omega)⟩
    let S : Finset (Fin n) := Finset.univ.map evenEmb
    have hind : (SimpleGraph.pathGraph n).IsIndepSet (S : Set (Fin n)) := by
      intro u hu v hv _ hadj
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
      rw [SimpleGraph.pathGraph_adj] at hadj
      change 2 * a.val + 1 = 2 * b.val ∨ 2 * b.val + 1 = 2 * a.val at hadj
      omega
    simpa only [S, Finset.card_map, Finset.card_fin] using hind.card_le_indepNum

/-- For `2 ≤ n`, the natural-number chromatic number of `SimpleGraph.pathGraph n` equals `2`. -/
theorem toNat_chromaticNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).chromaticNumber.toNat = 2 := by
  rw [SimpleGraph.chromaticNumber_pathGraph n hn]
  rfl

/-- The Hasse diagram of the order-reversing permutation `Fin.revPerm : Equiv.Perm (Fin n)` is the
edgeless graph `⊥` (its dominance poset is an antichain). -/
@[simp, grind =] theorem permHasseGraph_revPerm (n : ℕ) :
    permHasseGraph (Fin.revPerm : Equiv.Perm (Fin n)) = ⊥ := by
  ext i j
  rw [permHasseGraph_adj, SimpleGraph.bot_adj, iff_false, not_or]
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ lt_asymm h1 h2, fun ⟨h1, h2, _⟩ ↦ lt_asymm h1 h2⟩

/-- The Hasse diagram of `Fin.revPerm : Equiv.Perm (Fin n)` has independence number `n`. -/
theorem indepNum_permHasseGraph_revPerm (n : ℕ) :
    (permHasseGraph (Fin.revPerm : Equiv.Perm (Fin n))).indepNum = n := by
  rw [permHasseGraph_revPerm, SimpleGraph.indepNum_bot, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! #### Slice Induced-Subgraph Isomorphism -/

private theorem permHasseGraph_induce_slice_adj_of_lt {n m : ℕ} {π : Equiv.Perm (Fin n)}
    {J K : Set (Fin n)} (hKJ : K ⊆ J)
    (hJ : ∀ ⦃x y z : Fin n⦄, x ∈ J → z ∈ J → x < y → y < z → y ∈ J)
    (hK : ∀ ⦃x y z : Fin n⦄, x ∈ K → z ∈ K → y ∈ J → π x < π y → π y < π z → y ∈ K)
    (e : K ≃o Fin m) {β : Equiv.Perm (Fin m)}
    (hβ : IsOrderIsomorphic (fun t : Fin m ↦ π (e.symm t)) β)
    {u v : K} (huv : u < v) :
    (permHasseGraph β).Adj (e u) (e v) ↔ (permHasseGraph π).Adj u.1 v.1 := by
  have heuv : e u < e v := e.lt_iff_lt.mpr huv
  have huv_val : u.1 < v.1 := huv
  rw [permHasseGraph_adj_of_lt heuv, permHasseGraph_adj_of_lt huv_val]
  have hval_cmp : ∀ a b : K, π a.1 < π b.1 ↔ β (e a) < β (e b) := fun a b ↦ by
    simpa only [OrderIso.symm_apply_apply] using hβ (e a) (e b)
  refine and_congr (hval_cmp u v).symm (not_congr ⟨?_, ?_⟩)
  · rintro ⟨t, h1, h2, h3, h4⟩
    let w : K := e.symm t
    have hew : e w = t := e.apply_symm_apply t
    refine ⟨w.1, e.lt_iff_lt.mp (hew.symm ▸ h1), e.lt_iff_lt.mp (hew.symm ▸ h2), ?_, ?_⟩
    · exact (hval_cmp u w).mpr (hew.symm ▸ h3)
    · exact (hval_cmp w v).mpr (hew.symm ▸ h4)
  · rintro ⟨ℓ, h1, h2, h3, h4⟩
    have hℓJ : ℓ ∈ J := hJ (hKJ u.2) (hKJ v.2) h1 h2
    have hℓK : ℓ ∈ K := hK u.2 v.2 hℓJ h3 h4
    let w : K := ⟨ℓ, hℓK⟩
    exact ⟨e w, e.lt_iff_lt.mpr h1, e.lt_iff_lt.mpr h2,
      (hval_cmp u w).mp h3, (hval_cmp w v).mp h4⟩

/-- Induced-subgraph isomorphism for an order-isolated slice `K` inside an order-convex set `J`:
if `K ⊆ J`, `J` is order-convex in `Fin n`, `π '' K` is order-isolated inside `π '' J`, and
`β : Equiv.Perm (Fin m)` is order-isomorphic to `π` along `e : K ≃o Fin m`, then `e` induces a
graph isomorphism `(permHasseGraph π).induce K ≃g permHasseGraph β`. -/
def permHasseGraphInduceSliceIso {n m : ℕ} {π : Equiv.Perm (Fin n)}
    {J K : Set (Fin n)} (hKJ : K ⊆ J)
    (hJ : ∀ ⦃x y z : Fin n⦄, x ∈ J → z ∈ J → x < y → y < z → y ∈ J)
    (hK : ∀ ⦃x y z : Fin n⦄, x ∈ K → z ∈ K → y ∈ J → π x < π y → π y < π z → y ∈ K)
    (e : K ≃o Fin m) {β : Equiv.Perm (Fin m)}
    (hβ : IsOrderIsomorphic (fun t : Fin m ↦ π (e.symm t)) β) :
    (permHasseGraph π).induce K ≃g permHasseGraph β where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    change (permHasseGraph β).Adj (e u) (e v) ↔ (permHasseGraph π).Adj u.1 v.1
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact permHasseGraph_induce_slice_adj_of_lt hKJ hJ hK e hβ huv
    · simp only [SimpleGraph.irrefl]
    · rw [SimpleGraph.adj_comm (permHasseGraph β), SimpleGraph.adj_comm (permHasseGraph π)]
      exact permHasseGraph_induce_slice_adj_of_lt hKJ hJ hK e hβ hvu

@[simp, grind =] theorem permHasseGraphInduceSliceIso_apply {n m : ℕ} {π : Equiv.Perm (Fin n)}
    {J K : Set (Fin n)} (hKJ : K ⊆ J)
    (hJ : ∀ ⦃x y z : Fin n⦄, x ∈ J → z ∈ J → x < y → y < z → y ∈ J)
    (hK : ∀ ⦃x y z : Fin n⦄, x ∈ K → z ∈ K → y ∈ J → π x < π y → π y < π z → y ∈ K)
    (e : K ≃o Fin m) {β : Equiv.Perm (Fin m)}
    (hβ : IsOrderIsomorphic (fun t : Fin m ↦ π (e.symm t)) β) (u : K) :
    permHasseGraphInduceSliceIso hKJ hJ hK e hβ u = e u :=
  rfl

@[simp, grind =] theorem permHasseGraphInduceSliceIso_symm_apply {n m : ℕ}
    {π : Equiv.Perm (Fin n)} {J K : Set (Fin n)} (hKJ : K ⊆ J)
    (hJ : ∀ ⦃x y z : Fin n⦄, x ∈ J → z ∈ J → x < y → y < z → y ∈ J)
    (hK : ∀ ⦃x y z : Fin n⦄, x ∈ K → z ∈ K → y ∈ J → π x < π y → π y < π z → y ∈ K)
    (e : K ≃o Fin m) {β : Equiv.Perm (Fin m)}
    (hβ : IsOrderIsomorphic (fun t : Fin m ↦ π (e.symm t)) β) (t : Fin m) :
    (permHasseGraphInduceSliceIso hKJ hJ hK e hβ).symm t = e.symm t :=
  rfl

@[simp, grind =] theorem permHasseGraphInduceSliceIso_toEquiv {n m : ℕ}
    {π : Equiv.Perm (Fin n)} {J K : Set (Fin n)} (hKJ : K ⊆ J)
    (hJ : ∀ ⦃x y z : Fin n⦄, x ∈ J → z ∈ J → x < y → y < z → y ∈ J)
    (hK : ∀ ⦃x y z : Fin n⦄, x ∈ K → z ∈ K → y ∈ J → π x < π y → π y < π z → y ∈ K)
    (e : K ≃o Fin m) {β : Equiv.Perm (Fin m)}
    (hβ : IsOrderIsomorphic (fun t : Fin m ↦ π (e.symm t)) β) :
    (permHasseGraphInduceSliceIso hKJ hJ hK e hβ).toEquiv = e.toEquiv :=
  rfl

/-- Existential graph-isomorphism form of `permHasseGraphInduceSliceIso`: an order-isolated slice
`K` inside an order-convex subset `J` induces a subgraph of `permHasseGraph π` isomorphic via
`e.toEquiv` to `permHasseGraph β`. -/
theorem permHasseGraph_induce_slice_iso {n m : ℕ} {π : Equiv.Perm (Fin n)}
    {J K : Set (Fin n)} (hKJ : K ⊆ J)
    (hJ : ∀ ⦃x y z : Fin n⦄, x ∈ J → z ∈ J → x < y → y < z → y ∈ J)
    (hK : ∀ ⦃x y z : Fin n⦄, x ∈ K → z ∈ K → y ∈ J → π x < π y → π y < π z → y ∈ K)
    (e : K ≃o Fin m) {β : Equiv.Perm (Fin m)}
    (hβ : IsOrderIsomorphic (fun t : Fin m ↦ π (e.symm t)) β) :
    ∃ φ : (permHasseGraph π).induce K ≃g permHasseGraph β, φ.toEquiv = e.toEquiv :=
  ⟨permHasseGraphInduceSliceIso hKJ hJ hK e hβ, rfl⟩

/-! #### Iterated Direct Sum and Prefix-Truncated Permutations -/

/-- The `N`-fold direct sum `ρ₀ ⊕ ⋯ ⊕ ρ₀` on `Fin (N * n₀)` via `finProdFinEquiv`, sending each
block index `q * n₀ + r` (`q : Fin N`, `r : Fin n₀`) to `q * n₀ + ρ₀ r`. -/
def directSumRepeat {n₀ : ℕ} (ρ₀ : Equiv.Perm (Fin n₀)) (N : ℕ) : Equiv.Perm (Fin (N * n₀)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin N)) ρ₀).trans finProdFinEquiv)

theorem directSumRepeat_def {n₀ : ℕ} (ρ₀ : Equiv.Perm (Fin n₀)) (N : ℕ) :
    directSumRepeat ρ₀ N = finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl (Fin N)) ρ₀).trans finProdFinEquiv) :=
  rfl

@[simp, grind =] theorem directSumRepeat_finProdFinEquiv {n₀ : ℕ} (ρ₀ : Equiv.Perm (Fin n₀))
    (N : ℕ) (q : Fin N) (r : Fin n₀) :
    directSumRepeat ρ₀ N (finProdFinEquiv (q, r)) = finProdFinEquiv (q, ρ₀ r) := by
  simp [directSumRepeat]

@[grind =] theorem val_directSumRepeat_finProdFinEquiv {n₀ : ℕ} (ρ₀ : Equiv.Perm (Fin n₀))
    (N : ℕ) (q : Fin N) (r : Fin n₀) :
    (directSumRepeat ρ₀ N (finProdFinEquiv (q, r))).val = (ρ₀ r).val + n₀ * q.val := by
  rw [directSumRepeat_finProdFinEquiv]
  rfl

/-- Arithmetic ceiling bound `n ≤ ((n + n₀ - 1) / n₀) * n₀` for every `0 < n₀` and `n : ℕ`. -/
theorem le_ceilDiv_mul {n₀ : ℕ} (hn₀ : 0 < n₀) (n : ℕ) :
    n ≤ ((n + n₀ - 1) / n₀) * n₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hdiv := Nat.div_add_mod (n + n₀ - 1) n₀
    have hmod : (n + n₀ - 1) % n₀ < n₀ := Nat.mod_lt _ hn₀
    have hcomm : n₀ * ((n + n₀ - 1) / n₀) = ((n + n₀ - 1) / n₀) * n₀ := Nat.mul_comm _ _
    omega

/-- Prefix-truncated direct sum of `ρ₀ : Equiv.Perm (Fin n₀)` (`0 < n₀`) of target length `n`:
standardizes the first `n` entries of the `⌈n / n₀⌉`-fold direct sum of `ρ₀`, so every full block
`[q * n₀, (q + 1) * n₀)` carries a shifted copy of `ρ₀` and the final partial block
`[(n / n₀) * n₀, n)` carries the standardization of `ρ₀` restricted to `Fin (n % n₀)`. -/
def directSumTrunc {n₀ : ℕ} (hn₀ : 0 < n₀) (ρ₀ : Equiv.Perm (Fin n₀)) (n : ℕ) :
    Equiv.Perm (Fin n) :=
  if hn : 0 < n then
    (PatternPerm.ofTuple hn
      (fun i : Fin n ↦ directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)
        (Fin.castLE (le_ceilDiv_mul hn₀ n) i))
      ((directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)).injective.comp
        (Fin.castLE_injective (le_ceilDiv_mul hn₀ n)))).perm
  else
    1

theorem directSumTrunc_def {n₀ : ℕ} (hn₀ : 0 < n₀) (ρ₀ : Equiv.Perm (Fin n₀)) (n : ℕ) :
    directSumTrunc hn₀ ρ₀ n =
      if hn : 0 < n then
        (PatternPerm.ofTuple hn
          (fun i : Fin n ↦ directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)
            (Fin.castLE (le_ceilDiv_mul hn₀ n) i))
          ((directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)).injective.comp
            (Fin.castLE_injective (le_ceilDiv_mul hn₀ n)))).perm
      else
        1 :=
  rfl

@[simp, grind =] theorem directSumTrunc_zero {n₀ : ℕ} (hn₀ : 0 < n₀)
    (ρ₀ : Equiv.Perm (Fin n₀)) :
    directSumTrunc hn₀ ρ₀ 0 = 1 := by
  simp [directSumTrunc]

/-- `directSumTrunc hn₀ ρ₀ n` is order-isomorphic to the `Fin n` prefix of the `⌈n / n₀⌉`-fold
direct sum `directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)`. -/
theorem isOrderIsomorphic_directSumTrunc {n₀ : ℕ} (hn₀ : 0 < n₀) (ρ₀ : Equiv.Perm (Fin n₀))
    (n : ℕ) :
    IsOrderIsomorphic (directSumTrunc hn₀ ρ₀ n)
      (fun i : Fin n ↦ directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)
        (Fin.castLE (le_ceilDiv_mul hn₀ n) i)) := by
  by_cases hn : 0 < n
  · have heq : directSumTrunc hn₀ ρ₀ n =
        (PatternPerm.ofTuple hn
          (fun i : Fin n ↦ directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)
            (Fin.castLE (le_ceilDiv_mul hn₀ n) i))
          ((directSumRepeat ρ₀ ((n + n₀ - 1) / n₀)).injective.comp
            (Fin.castLE_injective (le_ceilDiv_mul hn₀ n)))).perm :=
      dite_eq_left_iff.mpr fun h ↦ (h hn).elim
    rw [heq]
    exact PatternPerm.isOrderIsomorphic_ofTuple hn _ _
  · intro i
    exact (hn (Nat.zero_le i.val |>.trans_lt i.isLt)).elim

private theorem finProdFinEquiv_lt_iff_lex {N n₀ : ℕ} (a b : Fin N × Fin n₀) :
    finProdFinEquiv a < finProdFinEquiv b ↔
      a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  rcases a with ⟨qa, ra⟩
  rcases b with ⟨qb, rb⟩
  change ra.val + n₀ * qa.val < rb.val + n₀ * qb.val ↔
    qa.val < qb.val ∨ (qa = qb ∧ ra.val < rb.val)
  rcases lt_trichotomy qa.val qb.val with hlt | heq | hgt
  · refine ⟨fun _ ↦ Or.inl hlt, fun _ ↦ ?_⟩
    have hle : (qa.val + 1) * n₀ ≤ qb.val * n₀ := Nat.mul_le_mul_right n₀ hlt
    have hra := ra.isLt
    calc ra.val + n₀ * qa.val < n₀ + n₀ * qa.val := Nat.add_lt_add_right hra _
      _ = (qa.val + 1) * n₀ := by ring
      _ ≤ qb.val * n₀ := hle
      _ ≤ rb.val + n₀ * qb.val := by ring_nf; omega
  · have hfeq : qa = qb := Fin.ext heq
    subst hfeq
    simp
  · refine ⟨fun h ↦ absurd h (not_lt_of_gt ?_), fun h ↦ ?_⟩
    · have hle : (qb.val + 1) * n₀ ≤ qa.val * n₀ := Nat.mul_le_mul_right n₀ hgt
      have hrb := rb.isLt
      calc rb.val + n₀ * qb.val < n₀ + n₀ * qb.val := Nat.add_lt_add_right hrb _
        _ = (qb.val + 1) * n₀ := by ring
        _ ≤ qa.val * n₀ := hle
        _ ≤ ra.val + n₀ * qa.val := by ring_nf; omega
    · rcases h with h1 | ⟨h1, _⟩
      · omega
      · exact absurd (congrArg Fin.val h1) (by omega)

private theorem card_filter_val_lt_fin {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun y : Fin m ↦ y.val < k).card = k := by
  let emb : Fin k ↪ Fin m := Fin.castLEEmb hk
  have heq : (Finset.univ.filter fun y : Fin m ↦ y.val < k) = Finset.univ.map emb := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Fin.castLEEmb_apply]
    exact ⟨fun hy ↦ ⟨⟨y.val, hy⟩, rfl⟩, fun ⟨t, ht⟩ ↦ ht ▸ t.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private theorem card_filter_perm_lt {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦ σ j < σ x).card = (σ x).val := by
  have hbij : (Finset.univ.filter fun j : Fin m ↦ σ j < σ x) =
      (Finset.univ.filter fun y : Fin m ↦ y.val < (σ x).val).map σ.symm.toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Fin.lt_def]
    exact ⟨fun h ↦ ⟨σ j, h, σ.symm_apply_apply j⟩,
      fun ⟨y, hy, hj⟩ ↦ by subst hj; simpa using hy⟩
  rw [hbij, Finset.card_map, card_filter_val_lt_fin (σ x).isLt.le]

/-- On every full block `[q * n₀, (q + 1) * n₀)` (`(q + 1) * n₀ ≤ n`), `directSumTrunc hn₀ ρ₀ n`
acts as the shifted copy `q * n₀ + r ↦ q * n₀ + ρ₀ r`. -/
theorem val_directSumTrunc_of_block_lt {n₀ : ℕ} (hn₀ : 0 < n₀) (ρ₀ : Equiv.Perm (Fin n₀))
    {n q r : ℕ} (hq : (q + 1) * n₀ ≤ n) (hr : r < n₀) :
    (directSumTrunc hn₀ ρ₀ n ⟨q * n₀ + r, by
      calc q * n₀ + r < q * n₀ + n₀ := Nat.add_lt_add_left hr _
        _ = (q + 1) * n₀ := by ring
        _ ≤ n := hq⟩).val = q * n₀ + (ρ₀ ⟨r, hr⟩).val := by
  let N := (n + n₀ - 1) / n₀
  have hN : n ≤ N * n₀ := le_ceilDiv_mul hn₀ n
  have hqN : q < N := by
    have hmul : (q + 1) * n₀ ≤ N * n₀ := hq.trans hN
    exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right hmul hn₀)
  let idx : Fin n := ⟨q * n₀ + r, by
    calc q * n₀ + r < q * n₀ + n₀ := Nat.add_lt_add_left hr _
      _ = (q + 1) * n₀ := by ring
      _ ≤ n := hq⟩
  have hcast_eq : Fin.castLE hN idx = finProdFinEquiv (⟨q, hqN⟩, ⟨r, hr⟩) :=
    Fin.ext (by change q * n₀ + r = r + n₀ * q; ring)
  let π := directSumTrunc hn₀ ρ₀ n
  have hiso := isOrderIsomorphic_directSumTrunc hn₀ ρ₀ n
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ π j < π idx
  let shiftFun : Fin n₀ → Fin n := fun s ↦ ⟨q * n₀ + s.val, by
    calc q * n₀ + s.val < q * n₀ + n₀ := Nat.add_lt_add_left s.isLt _
      _ = (q + 1) * n₀ := by ring
      _ ≤ n := hq⟩
  have hshift_inj : Function.Injective shiftFun := fun a b h ↦ Fin.ext <| by
    have hv : q * n₀ + a.val = q * n₀ + b.val := congrArg Fin.val h
    omega
  let shiftEmb : Fin n₀ ↪ Fin n := ⟨shiftFun, hshift_inj⟩
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < q * n₀
  let B : Finset (Fin n) :=
    (Finset.univ.filter fun s : Fin n₀ ↦ ρ₀ s < ρ₀ ⟨r, hr⟩).map shiftEmb
  have hST : S = A ∪ B := by
    ext j
    simp only [S, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_map]
    rw [hiso j idx]
    change directSumRepeat ρ₀ N (Fin.castLE hN j) <
        directSumRepeat ρ₀ N (Fin.castLE hN idx) ↔
      j.val < q * n₀ ∨ ∃ s : Fin n₀, ρ₀ s < ρ₀ ⟨r, hr⟩ ∧ shiftEmb s = j
    rw [hcast_eq, directSumRepeat_finProdFinEquiv]
    obtain ⟨⟨qj, rj⟩, hqr⟩ := finProdFinEquiv.surjective (Fin.castLE hN j)
    have hj_val : j.val = rj.val + n₀ * qj.val := by
      simpa using (congrArg Fin.val hqr).symm
    rw [← hqr, directSumRepeat_finProdFinEquiv, finProdFinEquiv_lt_iff_lex]
    refine ⟨?_, ?_⟩
    · rintro (hqlt | ⟨hqeq, hrlt⟩)
      · left
        change qj.val < q at hqlt
        have hle : (qj.val + 1) * n₀ ≤ q * n₀ := Nat.mul_le_mul_right n₀ hqlt
        have hstep : n₀ * qj.val + n₀ = (qj.val + 1) * n₀ := by ring
        have hrj := rj.isLt
        omega
      · right
        have hqval : qj.val = q := congrArg Fin.val hqeq
        refine ⟨rj, hrlt, Fin.ext ?_⟩
        change q * n₀ + rj.val = j.val
        rw [hj_val, hqval]
        ring
    · rintro (hjlt | ⟨s, hslt, rfl⟩)
      · left
        change qj.val < q
        by_contra hge
        have hle : q * n₀ ≤ qj.val * n₀ := Nat.mul_le_mul_right n₀ (Nat.le_of_not_lt hge)
        have hmul_comm : qj.val * n₀ = n₀ * qj.val := Nat.mul_comm _ _
        omega
      · have hpair : (qj, rj) = (⟨q, hqN⟩, s) := finProdFinEquiv.injective
          (hqr.trans (Fin.ext (by change q * n₀ + s.val = s.val + n₀ * q; ring)))
        cases hpair
        exact Or.inr ⟨rfl, hslt⟩
  have hdisj : _root_.Disjoint A B := by
    refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj2
    have hjlt := (Finset.mem_filter.mp hj1).2
    change q * n₀ + s.val < q * n₀ at hjlt
    omega
  have hqn : q * n₀ ≤ n := (Nat.mul_le_mul_right n₀ (Nat.le_succ q)).trans hq
  calc (π idx).val = S.card := (card_filter_perm_lt π idx).symm
    _ = (A ∪ B).card := congrArg Finset.card hST
    _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
    _ = q * n₀ + (ρ₀ ⟨r, hr⟩).val := by
      rw [card_filter_val_lt_fin hqn, Finset.card_map, card_filter_perm_lt ρ₀ ⟨r, hr⟩]

/-- Any remainder offset `r < n % n₀` satisfies `(n / n₀) * n₀ + r < n`. -/
theorem div_mul_add_lt_of_lt_mod {n n₀ r : ℕ} (hr : r < n % n₀) : (n / n₀) * n₀ + r < n := by
  have hdiv := Nat.div_add_mod n n₀
  have hcomm : (n / n₀) * n₀ = n₀ * (n / n₀) := Nat.mul_comm _ _
  omega

/-- On the final partial block `[(n / n₀) * n₀, n)`, `directSumTrunc hn₀ ρ₀ n` is order-isomorphic
to the restriction of `ρ₀` to `Fin (n % n₀)`. -/
theorem isOrderIsomorphic_directSumTrunc_rem {n₀ : ℕ} (hn₀ : 0 < n₀) (ρ₀ : Equiv.Perm (Fin n₀))
    (n : ℕ) :
    IsOrderIsomorphic
      (fun r : Fin (n % n₀) ↦
        directSumTrunc hn₀ ρ₀ n ⟨(n / n₀) * n₀ + r.val, div_mul_add_lt_of_lt_mod r.isLt⟩)
      (fun r : Fin (n % n₀) ↦ ρ₀ (Fin.castLE (Nat.mod_lt n hn₀).le r)) := by
  intro r₁ r₂
  let N := (n + n₀ - 1) / n₀
  have hN : n ≤ N * n₀ := le_ceilDiv_mul hn₀ n
  have hqN : n / n₀ < N := by
    have hlt_n : (n / n₀) * n₀ + r₁.val < N * n₀ :=
      (div_mul_add_lt_of_lt_mod r₁.isLt).trans_le hN
    by_contra hge
    have hle : N * n₀ ≤ (n / n₀) * n₀ := Nat.mul_le_mul_right n₀ (Nat.le_of_not_lt hge)
    omega
  have hiso := isOrderIsomorphic_directSumTrunc hn₀ ρ₀ n
    ⟨(n / n₀) * n₀ + r₁.val, div_mul_add_lt_of_lt_mod r₁.isLt⟩
    ⟨(n / n₀) * n₀ + r₂.val, div_mul_add_lt_of_lt_mod r₂.isLt⟩
  have hc1 : Fin.castLE hN ⟨(n / n₀) * n₀ + r₁.val, div_mul_add_lt_of_lt_mod r₁.isLt⟩ =
      finProdFinEquiv (⟨n / n₀, hqN⟩, Fin.castLE (Nat.mod_lt n hn₀).le r₁) :=
    Fin.ext (by change (n / n₀) * n₀ + r₁.val = r₁.val + n₀ * (n / n₀); ring)
  have hc2 : Fin.castLE hN ⟨(n / n₀) * n₀ + r₂.val, div_mul_add_lt_of_lt_mod r₂.isLt⟩ =
      finProdFinEquiv (⟨n / n₀, hqN⟩, Fin.castLE (Nat.mod_lt n hn₀).le r₂) :=
    Fin.ext (by change (n / n₀) * n₀ + r₂.val = r₂.val + n₀ * (n / n₀); ring)
  rw [hiso]
  change directSumRepeat ρ₀ N
      (Fin.castLE hN ⟨(n / n₀) * n₀ + r₁.val, div_mul_add_lt_of_lt_mod r₁.isLt⟩) <
    directSumRepeat ρ₀ N
      (Fin.castLE hN ⟨(n / n₀) * n₀ + r₂.val, div_mul_add_lt_of_lt_mod r₂.isLt⟩) ↔ _
  rw [hc1, hc2, directSumRepeat_finProdFinEquiv, directSumRepeat_finProdFinEquiv,
    finProdFinEquiv_lt_iff_lex]
  simp

private theorem indepNum_permHasseGraph_directSumRepeat_le {n₀ : ℕ} (ρ₀ : Equiv.Perm (Fin n₀))
    (N : ℕ) :
    (permHasseGraph (directSumRepeat ρ₀ N)).indepNum ≤ N * (permHasseGraph ρ₀).indepNum := by
  let blockEquiv : (Σ _ : Fin N, Fin n₀) ≃ Fin (N * n₀) :=
    (Equiv.sigmaEquivProd (Fin N) (Fin n₀)).trans finProdFinEquiv
  let H : SimpleGraph (Fin (N * n₀)) :=
    (SimpleGraph.disjointUnion (fun _ : Fin N ↦ permHasseGraph ρ₀)).comap blockEquiv.symm
  have hH_iso : H ≃g SimpleGraph.disjointUnion (fun _ : Fin N ↦ permHasseGraph ρ₀) :=
    SimpleGraph.Iso.comap blockEquiv.symm _
  have hle : H ≤ permHasseGraph (directSumRepeat ρ₀ N) := by
    intro u v hadj
    obtain ⟨⟨qu, ru⟩, rfl⟩ := blockEquiv.surjective u
    obtain ⟨⟨qv, rv⟩, rfl⟩ := blockEquiv.surjective v
    simp only [H, SimpleGraph.comap_adj, Equiv.symm_apply_apply,
      SimpleGraph.disjointUnion_adj] at hadj
    obtain ⟨hq, hadj⟩ := hadj
    cases hq
    change (permHasseGraph (directSumRepeat ρ₀ N)).Adj
      (finProdFinEquiv (qu, ru)) (finProdFinEquiv (qu, rv))
    have hadj_block : ∀ {a b : Fin n₀}, a < b → (permHasseGraph ρ₀).Adj a b →
        (permHasseGraph (directSumRepeat ρ₀ N)).Adj
          (finProdFinEquiv (qu, a)) (finProdFinEquiv (qu, b)) := by
      intro a b hab hr_adj
      have hlt_ab : finProdFinEquiv (qu, a) < finProdFinEquiv (qu, b) :=
        (finProdFinEquiv_lt_iff_lex (qu, a) (qu, b)).mpr (Or.inr ⟨rfl, hab⟩)
      obtain ⟨hρab, hno_mid⟩ := (permHasseGraph_adj_of_lt hab).mp hr_adj
      rw [permHasseGraph_adj_of_lt hlt_ab, directSumRepeat_finProdFinEquiv,
        directSumRepeat_finProdFinEquiv]
      refine ⟨(finProdFinEquiv_lt_iff_lex _ _).mpr (Or.inr ⟨rfl, hρab⟩), ?_⟩
      rintro ⟨ℓ, hℓ1, hℓ2, hσ1, hσ2⟩
      obtain ⟨⟨qℓ, rℓ⟩, rfl⟩ := finProdFinEquiv.surjective ℓ
      rw [directSumRepeat_finProdFinEquiv] at hσ1 hσ2
      rw [finProdFinEquiv_lt_iff_lex] at hℓ1 hℓ2 hσ1 hσ2
      have hqeq : qℓ = qu := by
        rcases hℓ1 with h1 | ⟨h1, _⟩ <;> rcases hℓ2 with h2 | ⟨h2, _⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact absurd (h2 ▸ h1) (lt_irrefl _)
        · exact absurd (h1 ▸ h2) (lt_irrefl _)
        · exact h2
      subst hqeq
      have hal : a < rℓ := hℓ1.resolve_left (lt_irrefl _) |>.2
      have hlb : rℓ < b := hℓ2.resolve_left (lt_irrefl _) |>.2
      have hρal : ρ₀ a < ρ₀ rℓ := hσ1.resolve_left (lt_irrefl _) |>.2
      have hρlb : ρ₀ rℓ < ρ₀ b := hσ2.resolve_left (lt_irrefl _) |>.2
      exact hno_mid ⟨rℓ, hal, hlb, hρal, hρlb⟩
    rcases lt_trichotomy ru rv with hlt | rfl | hgt
    · exact hadj_block hlt hadj
    · exact absurd hadj (SimpleGraph.irrefl _)
    · exact (hadj_block hgt hadj.symm).symm
  calc (permHasseGraph (directSumRepeat ρ₀ N)).indepNum
      ≤ H.indepNum := SimpleGraph.indepNum_anti hle
    _ = (SimpleGraph.disjointUnion (fun _ : Fin N ↦ permHasseGraph ρ₀)).indepNum :=
        SimpleGraph.indepNum_eq_of_iso hH_iso
    _ = ∑ _ : Fin N, (permHasseGraph ρ₀).indepNum :=
        SimpleGraph.indepNum_disjointUnion _
    _ = N * (permHasseGraph ρ₀).indepNum := by simp

/-- Deleting the final `⌈n / n₀⌉ · n₀ - n` elements of the `⌈n / n₀⌉`-fold direct sum of `ρ₀`
yields a permutation `directSumTrunc hn₀ ρ₀ n` of `Fin n` whose Hasse diagram has independence
number at most `⌈n / n₀⌉ · α(Hasse(ρ₀))`. -/
theorem indepNum_permHasseGraph_directSumTrunc_le {n₀ : ℕ} (hn₀ : 0 < n₀)
    (ρ₀ : Equiv.Perm (Fin n₀)) (n : ℕ) :
    (permHasseGraph (directSumTrunc hn₀ ρ₀ n)).indepNum ≤
      ((n + n₀ - 1) / n₀) * (permHasseGraph ρ₀).indepNum := by
  let N := (n + n₀ - 1) / n₀
  have hN : n ≤ N * n₀ := le_ceilDiv_mul hn₀ n
  let σ := directSumRepeat ρ₀ N
  let K : Set (Fin (N * n₀)) := Set.range (Fin.castLE hN)
  have hK_conv : ∀ ⦃x y z : Fin (N * n₀)⦄, x ∈ K → z ∈ K → x < y → y < z → y ∈ K := by
    rintro x y z _ ⟨c, rfl⟩ _ hyz
    exact ⟨⟨y.val, lt_trans hyz c.isLt⟩, rfl⟩
  let e : K ≃o Fin n := (Fin.castLEOrderEmb hN).orderIso.symm
  have he_symm : ∀ t : Fin n, (e.symm t : Fin (N * n₀)) = Fin.castLE hN t := fun _ ↦ rfl
  have hβ : IsOrderIsomorphic (fun t : Fin n ↦ σ (e.symm t)) (directSumTrunc hn₀ ρ₀ n) := by
    simpa only [he_symm] using (isOrderIsomorphic_directSumTrunc hn₀ ρ₀ n).symm
  let sliceIso := permHasseGraphInduceSliceIso Set.Subset.rfl hK_conv
    (fun _ _ _ _ _ hy _ _ ↦ hy) e hβ
  let emb : permHasseGraph (directSumTrunc hn₀ ρ₀ n) ↪g permHasseGraph σ :=
    sliceIso.symm.toEmbedding.trans (SimpleGraph.Embedding.induce K)
  exact (SimpleGraph.indepNum_mono_embedding emb).trans
    (indepNum_permHasseGraph_directSumRepeat_le ρ₀ N)

end Papers.arxiv_2609_01439
