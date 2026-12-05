module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Mukherjee, Pritam Chandra Pramanik,
   Arundhati Rakshit, "The number of Pfaffian orientations on punctured polygonally cellulated
   surfaces", arXiv:2605.23548v1, https://arxiv.org/abs/2605.23548v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# Punctured Polygonally Cellulated Surfaces and Incidence Matrices

This module develops the foundational definitions and Section 2 incidence-matrix theory for
*The number of Pfaffian orientations on punctured polygonally cellulated surfaces*
(`arXiv:2605.23548`), built on `TauCeti.SurfaceModel` and
`PaperLib.Combinatorics.SurfaceEmbedding`:

1. **Polygonally cellulated orientable surfaces and Pfaffian orientations**:
   `HasDistinctFaceEdges` (no face traverses a geometric edge twice, so every edge of a closed
   surface model separates two distinct faces), `IsCoherentOrientation`, `PuncturedFace`,
   `IsInternalEdge`, `IsExternalEdge`, and `IsPfaffianOrientation` (parity of edges oriented
   opposite to the induced face orientation).
2. **Dual connectivity and edge-face multiplicity**:
   `two_distinct_faces_of_geomEdge` (each edge lies in two distinct faces) and
   `dualGraph_connected` (any two faces are joined by a sequence of shared edges).
3. **Incidence numbers and linear independence (`\label{li}`)**:
   `incidenceNumber`, `incidenceMatrix`, `puncturedIncidenceMatrix`, column linear independence
   over arbitrary nontrivial commutative rings (`linearIndependent_puncturedIncidenceMatrix`),
   rank `p - 1` over fields (`rank_puncturedIncidenceMatrix`), and existence of an invertible
   `(p - 1) × (p - 1)` row-basis submatrix (`exists_rowBasis_puncturedIncidenceMatrix`).

## Main declarations

* `Papers.«arxiv-2605.23548».HasDistinctFaceEdges`,
  `Papers.«arxiv-2605.23548».IsCoherentOrientation`,
  `Papers.«arxiv-2605.23548».PuncturedFace`,
  `Papers.«arxiv-2605.23548».IsInternalEdge`,
  `Papers.«arxiv-2605.23548».IsExternalEdge`,
  `Papers.«arxiv-2605.23548».IsPfaffianOrientation`.
* `Papers.«arxiv-2605.23548».two_distinct_faces_of_geomEdge`,
  `Papers.«arxiv-2605.23548».dualGraph`,
  `Papers.«arxiv-2605.23548».dualGraph_connected`.
* `Papers.«arxiv-2605.23548».incidenceNumber`,
  `Papers.«arxiv-2605.23548».puncturedIncidenceMatrix`,
  `Papers.«arxiv-2605.23548».linearIndependent_puncturedIncidenceMatrix`,
  `Papers.«arxiv-2605.23548».rank_puncturedIncidenceMatrix`,
  `Papers.«arxiv-2605.23548».exists_rowBasis_puncturedIncidenceMatrix`.

## Source correspondence

* Section 1 Definition (`pfaff.tex:187-189`): `IsPfaffianOrientation`.
* Section 2 Properties (a), (b) (`pfaff.tex:210-217`): `two_distinct_faces_of_geomEdge`,
  `dualGraph_connected`.
* Section 2 Internal/external edges (`pfaff.tex:219`): `IsInternalEdge`, `IsExternalEdge`.
* Section 2 Definitions (`pfaff.tex:221-237`): `incidenceNumber`, `incidenceMatrix`,
  `puncturedIncidenceMatrix`.
* Section 2 Lemma `\label{li}` (`pfaff.tex:241-252`): `linearIndependent_puncturedIncidenceMatrix`,
  `rank_puncturedIncidenceMatrix`, `exists_rowBasis_puncturedIncidenceMatrix`.
-/

public section

universe u v w

namespace Papers.arxiv_2605_23548

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section CellulationPredicates

variable (S : SurfaceModel.{u, v, w})

/-- A polygonal surface model has distinct face edges if no face traverses the same geometric
edge more than once, i.e. distinct corners on the same geometric edge belong to distinct faces. -/
def HasDistinctFaceEdges : Prop :=
  ∀ c c' : S.Corner, c ≠ c' →
    S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') → c.1 ≠ c'.1

theorem hasDistinctFaceEdges_def :
    HasDistinctFaceEdges S =
      (∀ c c' : S.Corner, c ≠ c' →
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') → c.1 ≠ c'.1) :=
  (rfl)

variable {S} in
@[simp, grind =]
theorem hasDistinctFaceEdges_iff :
    HasDistinctFaceEdges S ↔
      ∀ c c' : S.Corner, c ≠ c' →
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') → c.1 ≠ c'.1 :=
  Iff.rfl

variable {S} in
/-- Equivalence of `HasDistinctFaceEdges` with injectivity of geometric edges along each face. -/
theorem hasDistinctFaceEdges_iff_forall_injective :
    HasDistinctFaceEdges S ↔
      ∀ f : S.Face, Function.Injective fun i : Fin (S.sides f) ↦
        S.graph.toGeomEdge (S.side f i) := by
  constructor
  · intro h f i j hij
    by_contra hne
    have hc : (⟨f, i⟩ : S.Corner) ≠ ⟨f, j⟩ := fun hc ↦
      hne (eq_of_heq (Sigma.mk.inj_iff.mp hc).2)
    have hij' : S.graph.toGeomEdge (S.outgoing ⟨f, i⟩) =
        S.graph.toGeomEdge (S.outgoing ⟨f, j⟩) := by
      rw [S.outgoing_def, S.outgoing_def]
      exact hij
    exact h ⟨f, i⟩ ⟨f, j⟩ hc hij' rfl
  · intro h c₁ c₂ hne heq hf
    rcases c₁ with ⟨f₁, i₁⟩
    rcases c₂ with ⟨f₂, i₂⟩
    dsimp only at hf
    subst hf
    rw [S.outgoing_def, S.outgoing_def] at heq
    exact hne (congrArg (Sigma.mk f₁) (h f₁ heq))

/-- A boolean face-orientation assignment `σ` is coherent on `S` if whenever two distinct corners
lie on the same geometric edge, their oriented sides traverse that edge in opposite directions. -/
def IsCoherentOrientation (σ : S.Face → Bool) : Prop :=
  ∀ c c' : S.Corner, c ≠ c' →
    S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
      S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c)

theorem isCoherentOrientation_def (σ : S.Face → Bool) :
    IsCoherentOrientation S σ =
      (∀ c c' : S.Corner, c ≠ c' →
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
          S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c)) :=
  (rfl)

variable {S} in
@[simp, grind =]
theorem isCoherentOrientation_iff (σ : S.Face → Bool) :
    IsCoherentOrientation S σ ↔
      ∀ c c' : S.Corner, c ≠ c' →
        S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
          S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c) :=
  Iff.rfl

variable {S} in
theorem isOrientable_iff_exists_coherent :
    S.IsOrientable ↔ ∃ σ : S.Face → Bool, IsCoherentOrientation S σ :=
  S.isOrientable_iff

end CellulationPredicates

section SimpleGraphBridge

/-- Every strong closed 2-cell surface embedding of a simple graph has distinct face edges. -/
theorem isStrong_hasDistinctFaceEdges {V : Type u} {G : SimpleGraph V}
    {Φ : G.SurfaceEmbedding.{u, w}} (hstrong : Φ.IsStrong) :
    HasDistinctFaceEdges Φ.toSurfaceModel := by
  rw [hasDistinctFaceEdges_iff_forall_injective]
  intro (f : Φ.Face) (i : Fin (Φ.sides f)) (j : Fin (Φ.sides f)) hij
  obtain ⟨hlen, hinj⟩ := (SimpleGraph.SurfaceEmbedding.isStrong_iff Φ).mp hstrong f
  change G.toSerreGraph.toGeomEdge (Φ.side f i) = G.toSerreGraph.toGeomEdge (Φ.side f j) at hij
  rcases G.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff.mp hij with heq | hrev
  · have hfst : Φ.faceVertex f j = Φ.faceVertex f i := by
      rw [Φ.faceVertex_def, Φ.faceVertex_def]
      exact congrArg (fun d : G.Dart ↦ d.fst) heq
    exact (hinj hfst).symm
  · exfalso
    have h1 : Φ.faceVertex f j = Φ.faceVertex f (finRotate (Φ.sides f) i) := by
      rw [Φ.faceVertex_def, Φ.faceVertex_def, ← Φ.tgt_side f i]
      exact congrArg (fun d : G.Dart ↦ d.fst) hrev
    have h2 : Φ.faceVertex f i = Φ.faceVertex f (finRotate (Φ.sides f) j) := by
      rw [Φ.faceVertex_def, Φ.faceVertex_def, ← Φ.tgt_side f j]
      exact (congrArg (fun d : G.Dart ↦ d.snd) hrev).symm
    have hj1 : j = finRotate (Φ.sides f) i := hinj h1
    have hi1 : i = finRotate (Φ.sides f) j := hinj h2
    have hrot : finRotate (Φ.sides f) (finRotate (Φ.sides f) i) = i := by
      rw [← hj1, ← hi1]
    have _ : NeZero (Φ.sides f) := ⟨(Φ.sides_pos f).ne'⟩
    have hstep : ∀ x : Fin (Φ.sides f),
        (finRotate (Φ.sides f) x : ℕ) = (x.1 + 1) % Φ.sides f := fun x ↦ by
      rw [finRotate_apply, Fin.val_add, Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < Φ.sides f)]
    have hv := congrArg Fin.val hrot
    rw [hstep, hstep, Nat.mod_add_mod] at hv
    rcases Nat.lt_trichotomy (i.1 + 2) (Φ.sides f) with hlt | heq | hgt
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [heq, Nat.mod_self] at hv; omega
    · have hlt2 : i.1 + 2 - Φ.sides f < Φ.sides f := by omega
      have hmod : (i.1 + 2) % Φ.sides f = i.1 + 2 - Φ.sides f := by
        conv_lhs => rw [show i.1 + 2 = (i.1 + 2 - Φ.sides f) + Φ.sides f by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod] at hv; omega

end SimpleGraphBridge

section PuncturedFacesAndEdges

variable (S : SurfaceModel.{u, v, w})

/-- The faces of the punctured surface obtained by removing `f₀`. -/
abbrev PuncturedFace (f₀ : S.Face) : Type w := {f : S.Face // f ≠ f₀}

/-- The set of geometric edges lying on the boundary of face `f`. -/
def faceGeomEdges (f : S.Face) : Set S.graph.GeomEdge :=
  Set.range fun i : Fin (S.sides f) ↦ S.graph.toGeomEdge (S.side f i)

theorem faceGeomEdges_def (f : S.Face) :
    faceGeomEdges S f =
      Set.range fun i : Fin (S.sides f) ↦ S.graph.toGeomEdge (S.side f i) :=
  (rfl)

variable {S} in
@[simp, grind =]
theorem mem_faceGeomEdges_iff {f : S.Face} {e : S.graph.GeomEdge} :
    e ∈ faceGeomEdges S f ↔
      ∃ i : Fin (S.sides f), S.graph.toGeomEdge (S.side f i) = e :=
  Iff.rfl

/-- An edge of `S` is internal to the punctured surface `S \ {f₀}` if it does not lie on `f₀`. -/
def IsInternalEdge (f₀ : S.Face) (e : S.graph.GeomEdge) : Prop :=
  e ∉ faceGeomEdges S f₀

theorem isInternalEdge_def (f₀ : S.Face) (e : S.graph.GeomEdge) :
    IsInternalEdge S f₀ e = (e ∉ faceGeomEdges S f₀) :=
  (rfl)

variable {S} in
@[simp, grind =]
theorem isInternalEdge_iff {f₀ : S.Face} {e : S.graph.GeomEdge} :
    IsInternalEdge S f₀ e ↔ e ∉ faceGeomEdges S f₀ :=
  Iff.rfl

/-- An edge of `S` is external to the punctured surface `S \ {f₀}` if it lies on `f₀`. -/
def IsExternalEdge (f₀ : S.Face) (e : S.graph.GeomEdge) : Prop :=
  e ∈ faceGeomEdges S f₀

theorem isExternalEdge_def (f₀ : S.Face) (e : S.graph.GeomEdge) :
    IsExternalEdge S f₀ e = (e ∈ faceGeomEdges S f₀) :=
  (rfl)

variable {S} in
@[simp, grind =]
theorem isExternalEdge_iff {f₀ : S.Face} {e : S.graph.GeomEdge} :
    IsExternalEdge S f₀ e ↔ e ∈ faceGeomEdges S f₀ :=
  Iff.rfl

/-- Every Serre graph admits at least one orientation choosing one dart per geometric edge. -/
theorem exists_isOrientation (Γ : SerreGraph.{u, v}) :
    ∃ O : Set Γ.E, Γ.IsOrientation O := by
  classical
  let s : Γ.GeomEdge → Γ.E := Function.surjInv Γ.toGeomEdge_surjective
  have hs : ∀ x : Γ.GeomEdge, Γ.toGeomEdge (s x) = x :=
    Function.surjInv_eq Γ.toGeomEdge_surjective
  refine ⟨Set.range s, (Γ.isOrientation_iff _).mpr fun e ↦ ?_⟩
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, hy⟩
    have hxy : x = y := by
      calc
        x = Γ.toGeomEdge (s x) := (hs x).symm
        _ = Γ.toGeomEdge (Γ.rev (s x)) := (Γ.toGeomEdge_rev _).symm
        _ = Γ.toGeomEdge (s y) := congrArg Γ.toGeomEdge hy.symm
        _ = y := hs y
    subst hxy
    exact Γ.rev_ne (s x) hy.symm
  · intro hnot
    rcases Γ.toGeomEdge_eq_toGeomEdge_iff.mp (hs (Γ.toGeomEdge e)) with h | h
    · exact ⟨Γ.toGeomEdge e, h.symm⟩
    · exfalso
      exact hnot ⟨Γ.toGeomEdge e, by conv_rhs => rw [h, Γ.rev_rev]⟩

/-- An edge orientation `O` is Pfaffian on `S \ {f₀}` (with coherent face orientation `σ`) if
for every unpunctured face `f ≠ f₀`, the number of sides of `f` oriented opposite to the induced
orientation of `f` is odd. -/
def IsPfaffianOrientation (σ : S.Face → Bool) (f₀ : S.Face) (O : Set S.graph.E) : Prop :=
  S.graph.IsOrientation O ∧
    ∀ f : PuncturedFace S f₀,
      Odd (Nat.card {i : Fin (S.sides f.1) // S.orientedSide σ ⟨f.1, i⟩ ∉ O})

theorem isPfaffianOrientation_def (σ : S.Face → Bool) (f₀ : S.Face) (O : Set S.graph.E) :
    IsPfaffianOrientation S σ f₀ O =
      (S.graph.IsOrientation O ∧
        ∀ f : PuncturedFace S f₀,
          Odd (Nat.card {i : Fin (S.sides f.1) // S.orientedSide σ ⟨f.1, i⟩ ∉ O})) :=
  (rfl)

variable {S} in
@[simp, grind =]
theorem isPfaffianOrientation_iff {σ : S.Face → Bool} {f₀ : S.Face} {O : Set S.graph.E} :
    IsPfaffianOrientation S σ f₀ O ↔
      S.graph.IsOrientation O ∧
        ∀ f : PuncturedFace S f₀,
          Odd (Nat.card {i : Fin (S.sides f.1) // S.orientedSide σ ⟨f.1, i⟩ ∉ O}) :=
  Iff.rfl

/-- Under `HasDistinctFaceEdges`, the side-count condition in `IsPfaffianOrientation` agrees with
counting geometric edges `e ∈ faceGeomEdges S f.1` oriented opposite to the face orientation. -/
theorem isPfaffianOrientation_iff_geomEdge {σ : S.Face → Bool} {f₀ : S.Face} {O : Set S.graph.E}
    (hdist : HasDistinctFaceEdges S) :
    IsPfaffianOrientation S σ f₀ O ↔
      S.graph.IsOrientation O ∧
        ∀ f : PuncturedFace S f₀,
          Odd (Nat.card {e : S.graph.GeomEdge //
            ∃ i : Fin (S.sides f.1),
              S.graph.toGeomEdge (S.side f.1 i) = e ∧ S.orientedSide σ ⟨f.1, i⟩ ∉ O}) := by
  classical
  have hinj := (hasDistinctFaceEdges_iff_forall_injective.mp hdist)
  refine and_congr Iff.rfl (forall_congr' fun f ↦ ?_)
  let eqv : {i : Fin (S.sides f.1) // S.orientedSide σ ⟨f.1, i⟩ ∉ O} ≃
      {e : S.graph.GeomEdge // ∃ i : Fin (S.sides f.1),
        S.graph.toGeomEdge (S.side f.1 i) = e ∧ S.orientedSide σ ⟨f.1, i⟩ ∉ O} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨S.graph.toGeomEdge (S.side f.1 i), i, rfl, hi⟩
      invFun := fun ⟨_, he⟩ ↦ ⟨he.choose, he.choose_spec.2⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        apply Subtype.ext
        exact hinj f.1 (Exists.choose_spec (⟨i, rfl, hi⟩ : ∃ j : Fin (S.sides f.1),
          S.graph.toGeomEdge (S.side f.1 j) = S.graph.toGeomEdge (S.side f.1 i) ∧
            S.orientedSide σ ⟨f.1, j⟩ ∉ O)).1
      right_inv := fun ⟨_, he⟩ ↦ by
        apply Subtype.ext
        exact he.choose_spec.1 }
  rw [Nat.card_congr eqv]

end PuncturedFacesAndEdges

section EdgeIncidenceAndDualConnectivity

variable {S : SurfaceModel.{u, v, w}}

/-- Every geometric edge of a closed surface model with distinct face edges belongs to exactly two
distinct faces. -/
theorem two_distinct_faces_of_geomEdge (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (e : S.graph.GeomEdge) :
    ∃ f₁ f₂ : S.Face, f₁ ≠ f₂ ∧ e ∈ faceGeomEdges S f₁ ∧ e ∈ faceGeomEdges S f₂ ∧
      ∀ f : S.Face, e ∈ faceGeomEdges S f → f = f₁ ∨ f = f₂ := by
  classical
  have hcard : Nat.card {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = e} = 2 :=
    card_corners_on_geomEdge S hS e
  have _ : Finite S.Corner := inferInstanceAs (Finite (Σ f : S.Face, Fin (S.sides f)))
  have _ : Fintype {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = e} := Fintype.ofFinite _
  have hucard :
      (Finset.univ : Finset {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = e}).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, hne, huniv⟩ := Finset.card_eq_two.mp hucard
  have hcne : c₁ ≠ c₂ := fun h ↦ hne (Subtype.ext h)
  have hfne : c₁.1 ≠ c₂.1 := hdist c₁ c₂ hcne (hc₁.trans hc₂.symm)
  have hc₁' : S.graph.toGeomEdge (S.side c₁.1 c₁.2) = e := by
    rw [← S.outgoing_def]; exact hc₁
  have hc₂' : S.graph.toGeomEdge (S.side c₂.1 c₂.2) = e := by
    rw [← S.outgoing_def]; exact hc₂
  refine ⟨c₁.1, c₂.1, hfne, ⟨c₁.2, hc₁'⟩, ⟨c₂.2, hc₂'⟩, fun f ⟨i, hi⟩ ↦ ?_⟩
  have hi' : S.graph.toGeomEdge (S.outgoing ⟨f, i⟩) = e := by
    rw [S.outgoing_def]; exact hi
  have hmem : (⟨⟨f, i⟩, hi'⟩ : {c : S.Corner // S.graph.toGeomEdge (S.outgoing c) = e}) ∈
      ({⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩} : Finset _) := by
    rw [← huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact .inl (congrArg (fun x ↦ x.1.1) h)
  · exact .inr (congrArg (fun x ↦ x.1.1) h)

/-- Every closed surface model with distinct face edges has at least two faces. -/
theorem two_le_natCard_face (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) :
    2 ≤ Nat.card S.Face := by
  classical
  obtain ⟨d⟩ := (inferInstance : Nonempty S.graph.E)
  obtain ⟨f₁, f₂, hne, -, -, -⟩ :=
    two_distinct_faces_of_geomEdge hS hdist (S.graph.toGeomEdge d)
  have _ : Fintype S.Face := Fintype.ofFinite S.Face
  have h1 : 1 < Fintype.card S.Face := Fintype.one_lt_card_iff.mpr ⟨f₁, f₂, hne⟩
  rw [Nat.card_eq_fintype_card]
  omega

/-- A punctured closed surface model with distinct face edges has at least one unpunctured face. -/
theorem nonempty_puncturedFace (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) (f₀ : S.Face) :
    Nonempty (PuncturedFace S f₀) := by
  classical
  have htwo := two_le_natCard_face hS hdist
  have _ : Fintype S.Face := Fintype.ofFinite S.Face
  rw [Nat.card_eq_fintype_card] at htwo
  have h1 : 1 < Fintype.card S.Face := by omega
  obtain ⟨f₁, f₂, hne⟩ := Fintype.one_lt_card_iff.mp h1
  by_cases h1 : f₁ = f₀
  · subst h1; exact ⟨⟨f₂, hne.symm⟩⟩
  · exact ⟨⟨f₁, h1⟩⟩

/-- Every closed surface model has at least one vertex. -/
theorem one_le_natCard_vertex (S : SurfaceModel.{u, v, w}) : 1 ≤ Nat.card S.graph.V := by
  classical
  obtain ⟨⟨v₀⟩, -⟩ := S.graph.connected_iff.mp S.connected
  have _ : Nonempty S.graph.V := ⟨v₀⟩
  exact Nat.card_pos

/-- In `S \ {f₀}`, every geometric edge of `S` still belongs to at least one unpunctured face. -/
theorem exists_puncturedFace_mem_faceGeomEdges (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (f₀ : S.Face) (e : S.graph.GeomEdge) :
    ∃ f : PuncturedFace S f₀, e ∈ faceGeomEdges S f.1 := by
  obtain ⟨f₁, f₂, hne, hf₁, hf₂, -⟩ := two_distinct_faces_of_geomEdge hS hdist e
  by_cases h1 : f₁ = f₀
  · subst h1; exact ⟨⟨f₂, hne.symm⟩, hf₂⟩
  · exact ⟨⟨f₁, h1⟩, hf₁⟩

/-- In `S \ {f₀}`, every internal edge belongs to exactly two faces of `PuncturedFace S f₀`. -/
theorem internalEdge_two_faces (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) {f₀ : S.Face}
    {e : S.graph.GeomEdge} (he : IsInternalEdge S f₀ e) :
    ∃ f₁ f₂ : PuncturedFace S f₀, f₁ ≠ f₂ ∧
      e ∈ faceGeomEdges S f₁.1 ∧ e ∈ faceGeomEdges S f₂.1 ∧
      ∀ f : PuncturedFace S f₀, e ∈ faceGeomEdges S f.1 → f = f₁ ∨ f = f₂ := by
  obtain ⟨f₁, f₂, hne, hf₁, hf₂, hall⟩ := two_distinct_faces_of_geomEdge hS hdist e
  have h1 : f₁ ≠ f₀ := fun h ↦ he (h ▸ hf₁)
  have h2 : f₂ ≠ f₀ := fun h ↦ he (h ▸ hf₂)
  refine ⟨⟨f₁, h1⟩, ⟨f₂, h2⟩, fun h ↦ hne (congrArg Subtype.val h), hf₁, hf₂, fun f hf ↦ ?_⟩
  rcases hall f.1 hf with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (Subtype.ext h)

/-- In `S \ {f₀}`, every external edge belongs to a unique face of `PuncturedFace S f₀`. -/
theorem externalEdge_existsUnique_face (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    {f₀ : S.Face} {e : S.graph.GeomEdge} (he : IsExternalEdge S f₀ e) :
    ∃! f : PuncturedFace S f₀, e ∈ faceGeomEdges S f.1 := by
  obtain ⟨f₁, f₂, hne, hf₁, hf₂, hall⟩ := two_distinct_faces_of_geomEdge hS hdist e
  rcases hall f₀ (isExternalEdge_iff.mp he) with rfl | rfl
  · refine ⟨⟨f₂, hne.symm⟩, hf₂, fun f hf ↦ ?_⟩
    rcases hall f.1 hf with h | h
    · exact absurd h f.2
    · exact Subtype.ext h
  · refine ⟨⟨f₁, hne⟩, hf₁, fun f hf ↦ ?_⟩
    rcases hall f.1 hf with h | h
    · exact Subtype.ext h
    · exact absurd h f.2

/-- The dual simple graph on `S.Face`, joining two distinct faces that share a geometric edge. -/
def dualGraph (S : SurfaceModel.{u, v, w}) : SimpleGraph S.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ e : S.graph.GeomEdge, e ∈ faceGeomEdges S f₁ ∧ e ∈ faceGeomEdges S f₂
  symm := ⟨fun _ _ ⟨hne, e, h1, h2⟩ ↦ ⟨hne.symm, e, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem dualGraph_def (S : SurfaceModel.{u, v, w}) :
    dualGraph S =
      { Adj := fun f₁ f₂ ↦
          f₁ ≠ f₂ ∧ ∃ e : S.graph.GeomEdge, e ∈ faceGeomEdges S f₁ ∧ e ∈ faceGeomEdges S f₂
        symm := ⟨fun _ _ ⟨hne, e, h1, h2⟩ ↦ ⟨hne.symm, e, h2, h1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  (rfl)

@[simp, grind =]
theorem dualGraph_adj (f₁ f₂ : S.Face) :
    (dualGraph S).Adj f₁ f₂ ↔
      f₁ ≠ f₂ ∧ ∃ e : S.graph.GeomEdge, e ∈ faceGeomEdges S f₁ ∧ e ∈ faceGeomEdges S f₂ :=
  Iff.rfl

/-- Property (b) of Section 2 (`pfaff.tex:213-216`): the dual graph on faces of any closed
polygonal surface model is connected (every two faces are linked by shared edges). -/
theorem dualGraph_connected (S : SurfaceModel.{u, v, w}) : (dualGraph S).Connected := by
  have hsame : ∀ c₁ c₂ : S.Corner,
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) →
      (dualGraph S).Reachable c₁.1 c₂.1 := fun c₁ c₂ heq ↦ by
    by_cases hf : c₁.1 = c₂.1
    · rw [hf]
    · exact SimpleGraph.Adj.reachable ⟨hf, S.graph.toGeomEdge (S.outgoing c₁),
        ⟨c₁.2, congrArg S.graph.toGeomEdge (S.outgoing_def c₁).symm⟩,
        ⟨c₂.2, (congrArg S.graph.toGeomEdge (S.outgoing_def c₂).symm).trans heq.symm⟩⟩
  have hlink : ∀ (v : S.graph.V) (a b : (S.vertexLink v).V)
      (p : (S.vertexLink v).Path a b) (ca cb : S.Corner),
      S.graph.toGeomEdge (S.outgoing ca) = S.graph.toGeomEdge a.1 →
      S.graph.toGeomEdge (S.outgoing cb) = S.graph.toGeomEdge b.1 →
      (dualGraph S).Reachable ca.1 cb.1 := by
    intro v a b p
    induction p with
    | nil => intro ca cb ha hb; exact hsame ca cb (ha.trans hb.symm)
    | @cons x y p d ih =>
      intro ca cb ha hb
      obtain ⟨⟨⟨c, hc⟩, b0⟩, hsrc, htgt⟩ := d
      have hsrc' : ((S.vertexLink v).src (⟨c, hc⟩, b0)).1 = x.1 := congrArg Subtype.val hsrc
      have htgt' : ((S.vertexLink v).src (⟨c, hc⟩, !b0)).1 = y.1 := congrArg Subtype.val htgt
      cases b0
      · simp only [vertexLink_src_false, Bool.not_false, vertexLink_src_true] at hsrc' htgt'
        have hx : S.graph.toGeomEdge (S.outgoing (S.prevCorner c)) = S.graph.toGeomEdge x.1 := by
          rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, hsrc']
        have hy : S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge y.1 := by rw [htgt']
        exact (ih ca (S.prevCorner c) ha hx).trans
          ((S.prevCorner_fst c) ▸ hsame c cb (hy.trans hb.symm))
      · simp only [vertexLink_src_true, Bool.not_true, vertexLink_src_false] at hsrc' htgt'
        have hy : S.graph.toGeomEdge (S.outgoing (S.prevCorner c)) = S.graph.toGeomEdge y.1 := by
          rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, htgt']
        exact (ih ca c ha (by rw [hsrc'])).trans
          ((S.prevCorner_fst c).symm ▸ hsame (S.prevCorner c) cb (hy.trans hb.symm))
  have hsame_src : ∀ (v : S.graph.V) (e₁ e₂ : S.graph.E),
      S.graph.src e₁ = v → S.graph.src e₂ = v →
      ∀ c₁ c₂ : S.Corner,
        S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge e₁ →
        S.graph.toGeomEdge (S.outgoing c₂) = S.graph.toGeomEdge e₂ →
        (dualGraph S).Reachable c₁.1 c₂.1 := by
    intro v e₁ e₂ h1 h2 c₁ c₂ hc₁ hc₂
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre ⟨e₁, h1⟩ ⟨e₂, h2⟩
    exact hlink v ⟨e₁, h1⟩ ⟨e₂, h2⟩ p c₁ c₂ hc₁ hc₂
  have hgraph_path : ∀ {u v : S.graph.V} (p : S.graph.Path u v) (eu ev : S.graph.E)
      (cu cv : S.Corner), S.graph.src eu = u → S.graph.src ev = v →
      S.graph.toGeomEdge (S.outgoing cu) = S.graph.toGeomEdge eu →
      S.graph.toGeomEdge (S.outgoing cv) = S.graph.toGeomEdge ev →
      (dualGraph S).Reachable cu.1 cv.1 := by
    intro u v p
    induction p with
    | nil => intro eu ev cu cv hu hv hcu hcv; exact hsame_src u eu ev hu hv cu cv hcu hcv
    | @cons x y p d ih =>
      intro eu ev cu cv hu hv hcu hcv
      obtain ⟨cd, hcd | hcd⟩ := S.exists_outgoing_eq d.1
      · exact (ih eu d.1 cu cd hu d.2.1 hcu (by rw [hcd])).trans
          (hsame_src y (S.graph.rev d.1) ev (by simp [d.2.2]) hv cd cv
            (by rw [hcd, S.graph.toGeomEdge_rev]) hcv)
      · exact (ih eu d.1 cu cd hu d.2.1 hcu (by rw [hcd, S.graph.toGeomEdge_rev])).trans
          (hsame_src y (S.graph.rev d.1) ev (by simp [d.2.2]) hv cd cv (by rw [hcd]) hcv)
  have hpre : (dualGraph S).Preconnected := fun f₁ f₂ ↦ by
    let c₁ : S.Corner := ⟨f₁, ⟨0, S.sides_pos f₁⟩⟩
    let c₂ : S.Corner := ⟨f₂, ⟨0, S.sides_pos f₂⟩⟩
    obtain ⟨-, hpreG⟩ := S.graph.connected_iff.mp S.connected
    obtain ⟨p⟩ := S.graph.preconnected_iff.mp hpreG (S.graph.src (S.outgoing c₁))
      (S.graph.src (S.outgoing c₂))
    exact hgraph_path p (S.outgoing c₁) (S.outgoing c₂) c₁ c₂ rfl rfl rfl rfl
  have hne : Nonempty S.Face := by
    obtain ⟨d⟩ := (inferInstance : Nonempty S.graph.E)
    obtain ⟨c, -⟩ := S.exists_outgoing_eq d
    exact ⟨c.1⟩
  exact ⟨hpre⟩

end EdgeIncidenceAndDualConnectivity

section IncidenceNumberAndMatrix

variable (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) (O₀ : Set S.graph.E)

/-- The incidence number `⟨f, e⟩ ∈ {0, 1, -1}` of geometric edge `e` with respect to face `f`
under face orientation `σ` and reference edge orientation `O₀`. -/
noncomputable def incidenceNumber (f : S.Face) (e : S.graph.GeomEdge) : ℤ := by
  classical
  exact if h : ∃ i : Fin (S.sides f), S.graph.toGeomEdge (S.side f i) = e then
    if S.orientedSide σ ⟨f, h.choose⟩ ∈ O₀ then 1 else -1
  else 0

theorem incidenceNumber_def (f : S.Face) (e : S.graph.GeomEdge) :
    incidenceNumber S σ O₀ f e = by
      classical
      exact if h : ∃ i : Fin (S.sides f), S.graph.toGeomEdge (S.side f i) = e then
        if S.orientedSide σ ⟨f, h.choose⟩ ∈ O₀ then 1 else -1
      else 0 :=
  (rfl)

variable {S σ O₀}

@[simp]
theorem incidenceNumber_eq_zero_of_notMem {f : S.Face} {e : S.graph.GeomEdge}
    (h : e ∉ faceGeomEdges S f) :
    incidenceNumber S σ O₀ f e = 0 := by
  classical
  rw [incidenceNumber_def]
  exact dite_eq_right_iff.mpr fun hx ↦ absurd (mem_faceGeomEdges_iff.mpr hx) h

theorem incidenceNumber_eq_one_or_neg_one {f : S.Face} {e : S.graph.GeomEdge}
    (h : e ∈ faceGeomEdges S f) :
    incidenceNumber S σ O₀ f e = 1 ∨ incidenceNumber S σ O₀ f e = -1 := by
  classical
  have hx := mem_faceGeomEdges_iff.mp h
  rw [incidenceNumber_def, dite_eq_left_of_eq_true (eq_true hx)]
  split_ifs <;> simp

theorem incidenceNumber_sq_eq_one {f : S.Face} {e : S.graph.GeomEdge}
    (h : e ∈ faceGeomEdges S f) :
    incidenceNumber S σ O₀ f e * incidenceNumber S σ O₀ f e = 1 := by
  rcases incidenceNumber_eq_one_or_neg_one (σ := σ) (O₀ := O₀) h with h1 | h1 <;> simp [h1]

theorem incidenceNumber_ne_zero_iff {f : S.Face} {e : S.graph.GeomEdge} :
    incidenceNumber S σ O₀ f e ≠ 0 ↔ e ∈ faceGeomEdges S f := by
  refine ⟨fun hne ↦ by_contra fun hnot ↦ hne (incidenceNumber_eq_zero_of_notMem hnot),
    fun hmem ↦ ?_⟩
  rcases incidenceNumber_eq_one_or_neg_one (σ := σ) (O₀ := O₀) hmem with h1 | h1 <;> simp [h1]

theorem incidenceNumber_eq_of_side {f : S.Face} {e : S.graph.GeomEdge}
    (hdist : HasDistinctFaceEdges S) {i : Fin (S.sides f)}
    (hi : S.graph.toGeomEdge (S.side f i) = e) :
    incidenceNumber S σ O₀ f e =
      by classical exact if S.orientedSide σ ⟨f, i⟩ ∈ O₀ then 1 else -1 := by
  classical
  have hex : ∃ j : Fin (S.sides f), S.graph.toGeomEdge (S.side f j) = e := ⟨i, hi⟩
  have hcho : hex.choose = i :=
    (hasDistinctFaceEdges_iff_forall_injective.mp hdist) f (hex.choose_spec.trans hi.symm)
  rw [incidenceNumber_def, dite_eq_left_of_eq_true (eq_true hex), hcho]

/-- If `f₁ ≠ f₂` share geometric edge `e` under a coherent orientation `σ`, their incidence numbers
at `e` are opposite: `⟨f₁, e⟩ = -⟨f₂, e⟩`. -/
theorem incidenceNumber_neg_of_ne (hdist : HasDistinctFaceEdges S)
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀)
    {f₁ f₂ : S.Face} (hne : f₁ ≠ f₂) {e : S.graph.GeomEdge}
    (h1 : e ∈ faceGeomEdges S f₁) (h2 : e ∈ faceGeomEdges S f₂) :
    incidenceNumber S σ O₀ f₁ e = - incidenceNumber S σ O₀ f₂ e := by
  classical
  obtain ⟨i₁, hi₁⟩ := mem_faceGeomEdges_iff.mp h1
  obtain ⟨i₂, hi₂⟩ := mem_faceGeomEdges_iff.mp h2
  rw [incidenceNumber_eq_of_side hdist hi₁, incidenceNumber_eq_of_side hdist hi₂]
  have hcne : (⟨f₁, i₁⟩ : S.Corner) ≠ ⟨f₂, i₂⟩ := fun h ↦ hne (congrArg Sigma.fst h)
  have hgeom : S.graph.toGeomEdge (S.outgoing ⟨f₁, i₁⟩) =
      S.graph.toGeomEdge (S.outgoing ⟨f₂, i₂⟩) := by
    rw [S.outgoing_def, S.outgoing_def]
    exact hi₁.trans hi₂.symm
  have hrev := hσ ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ hcne hgeom
  have hiff : S.orientedSide σ ⟨f₂, i₂⟩ ∈ O₀ ↔ S.orientedSide σ ⟨f₁, i₁⟩ ∉ O₀ := by
    rw [hrev]
    simpa [S.graph.rev_rev] using
      (S.graph.isOrientation_iff O₀).mp hO₀ (S.graph.rev (S.orientedSide σ ⟨f₁, i₁⟩))
  by_cases hm : S.orientedSide σ ⟨f₁, i₁⟩ ∈ O₀
  · have hm2 : S.orientedSide σ ⟨f₂, i₂⟩ ∉ O₀ := mt hiff.mp (not_not.mpr hm)
    simp [hm, hm2]
  · have hm2 : S.orientedSide σ ⟨f₂, i₂⟩ ∈ O₀ := hiff.mpr hm
    simp [hm, hm2]

/-- Mod `2`, the incidence number `⟨f, e⟩` reduces to the `0/1` edge-face incidence indicator. -/
@[simp]
theorem incidenceNumber_cast_zmod2 (f : S.Face) (e : S.graph.GeomEdge) :
    ((incidenceNumber S σ O₀ f e : ℤ) : ZMod 2) =
      by classical exact if e ∈ faceGeomEdges S f then 1 else 0 := by
  classical
  by_cases he : e ∈ faceGeomEdges S f
  · simp only [he, ↓reduceIte]
    rcases incidenceNumber_eq_one_or_neg_one (σ := σ) (O₀ := O₀) he with h | h <;>
      rw [h] <;> decide
  · simp [he]

variable (S σ O₀)

/-- The incidence matrix `[∂(K)]` of `S`, indexed by geometric edges (rows) and faces (columns). -/
noncomputable def incidenceMatrix : Matrix S.graph.GeomEdge S.Face ℤ :=
  fun e f ↦ incidenceNumber S σ O₀ f e

theorem incidenceMatrix_def :
    incidenceMatrix S σ O₀ = fun e f ↦ incidenceNumber S σ O₀ f e :=
  (rfl)

@[simp]
theorem incidenceMatrix_apply (e : S.graph.GeomEdge) (f : S.Face) :
    incidenceMatrix S σ O₀ e f = incidenceNumber S σ O₀ f e :=
  (rfl)

/-- The incidence matrix `[∂(K')]` of the punctured surface `S \ {f₀}`. -/
noncomputable def puncturedIncidenceMatrix (f₀ : S.Face) :
    Matrix S.graph.GeomEdge (PuncturedFace S f₀) ℤ :=
  fun e f ↦ incidenceNumber S σ O₀ f.1 e

theorem puncturedIncidenceMatrix_def (f₀ : S.Face) :
    puncturedIncidenceMatrix S σ O₀ f₀ = fun e f ↦ incidenceNumber S σ O₀ f.1 e :=
  (rfl)

@[simp]
theorem puncturedIncidenceMatrix_apply (f₀ : S.Face) (e : S.graph.GeomEdge)
    (f : PuncturedFace S f₀) :
    puncturedIncidenceMatrix S σ O₀ f₀ e f = incidenceNumber S σ O₀ f.1 e :=
  (rfl)

/-- Lemma `\label{li}` (`pfaff.tex:241-252`) over any commutative ring `R`: the columns of
`[∂(K')]` are `R`-linearly independent. -/
theorem linearIndependent_puncturedIncidenceMatrix (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (hσ : IsCoherentOrientation S σ)
    (hO₀ : S.graph.IsOrientation O₀) (f₀ : S.Face) (R : Type*) [CommRing R] :
    LinearIndependent R
      (fun (f : PuncturedFace S f₀) (e : S.graph.GeomEdge) ↦
        (puncturedIncidenceMatrix S σ O₀ f₀ e f : R)) := by
  classical
  have _ : Fintype S.Face := Fintype.ofFinite S.Face
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c' : S.Face → R := fun f ↦ if h : f = f₀ then 0 else c ⟨f, h⟩
  have hconst_adj : ∀ {f₁ f₂ : S.Face}, (dualGraph S).Adj f₁ f₂ → c' f₁ = c' f₂ := by
    rintro f₁ f₂ ⟨hne, e, h1, h2⟩
    have hrow := congrFun hc e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      puncturedIncidenceMatrix_apply] at hrow
    have honly : ∀ f : PuncturedFace S f₀,
        c f * (incidenceNumber S σ O₀ f.1 e : R) ≠ 0 → f.1 = f₁ ∨ f.1 = f₂ := by
      intro f hf
      have hne0 : incidenceNumber S σ O₀ f.1 e ≠ 0 := fun h0 ↦ hf (by simp [h0])
      obtain ⟨fa, fb, -, -, -, hall⟩ := two_distinct_faces_of_geomEdge hS hdist e
      have hmem := incidenceNumber_ne_zero_iff.mp hne0
      rcases hall f₁ h1 with rfl | rfl <;> rcases hall f₂ h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hall f.1 hmem
      · exact (hall f.1 hmem).symm
      · exact absurd rfl hne
    have hsum2 : c' f₁ * (incidenceNumber S σ O₀ f₁ e : R) +
        c' f₂ * (incidenceNumber S σ O₀ f₂ e : R) = 0 := by
      have hsplit : (∑ f : PuncturedFace S f₀, c f * (incidenceNumber S σ O₀ f.1 e : R)) =
          c' f₁ * (incidenceNumber S σ O₀ f₁ e : R) +
          c' f₂ * (incidenceNumber S σ O₀ f₂ e : R) := by
        by_cases hf1 : f₁ = f₀
        · have hf2 : f₂ ≠ f₀ := fun h ↦ hne (hf1.trans h.symm)
          have hzero1 : c' f₁ = 0 := by simp [c', hf1]
          have hval2 : c' f₂ = c ⟨f₂, hf2⟩ := by simp [c', hf2]
          rw [hzero1, zero_mul, zero_add, hval2]
          exact Finset.sum_eq_single (⟨f₂, hf2⟩ : PuncturedFace S f₀)
            (fun f _ hne2 ↦ by
              by_contra hnz
              rcases honly f hnz with ha | ha
              · exact f.2 (ha.trans hf1)
              · exact hne2 (Subtype.ext ha))
            (fun h ↦ absurd (Finset.mem_univ _) h)
        · by_cases hf2 : f₂ = f₀
          · have hzero2 : c' f₂ = 0 := by simp [c', hf2]
            have hval1 : c' f₁ = c ⟨f₁, hf1⟩ := by simp [c', hf1]
            rw [hzero2, zero_mul, add_zero, hval1]
            exact Finset.sum_eq_single (⟨f₁, hf1⟩ : PuncturedFace S f₀)
              (fun f _ hne1 ↦ by
                by_contra hnz
                rcases honly f hnz with ha | ha
                · exact hne1 (Subtype.ext ha)
                · exact f.2 (ha.trans hf2))
              (fun h ↦ absurd (Finset.mem_univ _) h)
          · have hval1 : c' f₁ = c ⟨f₁, hf1⟩ := by simp [c', hf1]
            have hval2 : c' f₂ = c ⟨f₂, hf2⟩ := by simp [c', hf2]
            rw [hval1, hval2]
            have hpair : ({⟨f₁, hf1⟩, ⟨f₂, hf2⟩} : Finset (PuncturedFace S f₀)) ⊆ Finset.univ :=
              Finset.subset_univ _
            rw [← Finset.sum_subset hpair]
            · exact Finset.sum_pair fun h ↦ hne (congrArg Subtype.val h)
            · intro f _ hnot
              by_contra hnz
              rcases honly f hnz with ha | ha
              · exact hnot (Finset.mem_insert.mpr (.inl (Subtype.ext ha)))
              · exact hnot
                  (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Subtype.ext ha))))
      exact hsplit.symm.trans hrow
    have hneg := incidenceNumber_neg_of_ne hdist hσ hO₀ hne h1 h2
    have hsq : ((incidenceNumber S σ O₀ f₁ e : ℤ) : R) *
        ((incidenceNumber S σ O₀ f₁ e : ℤ) : R) = 1 := by
      have hi := congrArg (Int.cast (R := R))
        (incidenceNumber_sq_eq_one (σ := σ) (O₀ := O₀) h1)
      simpa using hi
    have hdiff : (c' f₁ - c' f₂) * (incidenceNumber S σ O₀ f₁ e : R) = 0 := by
      have hcalc : (c' f₁ - c' f₂) * (incidenceNumber S σ O₀ f₁ e : R) =
          c' f₁ * (incidenceNumber S σ O₀ f₁ e : R) +
            c' f₂ * (incidenceNumber S σ O₀ f₂ e : R) := by
        rw [hneg, Int.cast_neg, mul_neg]
        ring
      exact hcalc.trans hsum2
    have hdiff0 : c' f₁ - c' f₂ = 0 := by
      calc
        c' f₁ - c' f₂ = (c' f₁ - c' f₂) * 1 := (mul_one _).symm
        _ = (c' f₁ - c' f₂) * ((incidenceNumber S σ O₀ f₁ e : R) *
            (incidenceNumber S σ O₀ f₁ e : R)) := by rw [hsq]
        _ = ((c' f₁ - c' f₂) * (incidenceNumber S σ O₀ f₁ e : R)) *
            (incidenceNumber S σ O₀ f₁ e : R) := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hdiff, zero_mul]
    exact sub_eq_zero.mp hdiff0
  have hconst_walk : ∀ {f₁ f₂ : S.Face} (p : (dualGraph S).Walk f₁ f₂), c' f₁ = c' f₂ := by
    intro f₁ f₂ p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hconst_adj h).trans ih
  intro f
  obtain ⟨p⟩ := (dualGraph_connected S).preconnected f.1 f₀
  have hcf := hconst_walk p
  have hcf0 : c' f₀ = 0 := by simp [c']
  rw [hcf0] at hcf
  have hval : c' f.1 = c f := by simp [c', f.2]
  exact hval.symm.trans hcf

/-- Over any field `K`, the matrix `[∂(K')]` has rank `p - 1 = Nat.card (PuncturedFace S f₀)`. -/
theorem rank_puncturedIncidenceMatrix (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀) (f₀ : S.Face)
    [Fintype (PuncturedFace S f₀)] (K : Type*) [Field K] :
    ((puncturedIncidenceMatrix S σ O₀ f₀).map (Int.castRingHom K)).rank =
      Nat.card (PuncturedFace S f₀) := by
  let M : Matrix S.graph.GeomEdge (PuncturedFace S f₀) K :=
    (puncturedIncidenceMatrix S σ O₀ f₀).map (Int.castRingHom K)
  have hli := linearIndependent_puncturedIncidenceMatrix S σ O₀ hS hdist hσ hO₀ f₀ K
  have hrank : M.rank = Fintype.card (PuncturedFace S f₀) := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hli
  exact hrank.trans (Nat.card_eq_fintype_card (α := PuncturedFace S f₀)).symm

/-- Since the `p - 1` columns of `[∂(K')]` are linearly independent in `d`-space, `p - 1 ≤ d`. -/
theorem natCard_puncturedFace_le_geomEdge (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀) (f₀ : S.Face) :
    Nat.card (PuncturedFace S f₀) ≤ Nat.card S.graph.GeomEdge := by
  classical
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  have _ : Fintype S.graph.GeomEdge := Fintype.ofFinite _
  let M : Matrix S.graph.GeomEdge (PuncturedFace S f₀) ℚ :=
    (puncturedIncidenceMatrix S σ O₀ f₀).map (Int.castRingHom ℚ)
  have hrank : M.rank = Nat.card (PuncturedFace S f₀) :=
    rank_puncturedIncidenceMatrix S σ O₀ hS hdist hσ hO₀ f₀ ℚ
  have hle : M.rank ≤ Nat.card S.graph.GeomEdge := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have hsp := finrank_span_le_ncard (R := ℚ) (Set.range M.transpose.col) (Set.finite_range _)
    have himg : (Set.range M.transpose.col).ncard ≤ Nat.card S.graph.GeomEdge := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ S.graph.GeomEdge)
    exact hsp.trans himg
  rwa [hrank] at hle

/-- In particular, `Nat.card S.Face - 1 ≤ Nat.card S.graph.GeomEdge`. -/
theorem natCard_face_sub_one_le_geomEdge (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀) :
    Nat.card S.Face - 1 ≤ Nat.card S.graph.GeomEdge := by
  classical
  obtain ⟨d⟩ := (inferInstance : Nonempty S.graph.E)
  obtain ⟨c, -⟩ := S.exists_outgoing_eq d
  have h := natCard_puncturedFace_le_geomEdge S σ O₀ hS hdist hσ hO₀ c.1
  have _ : Fintype S.Face := Fintype.ofFinite S.Face
  have hcard : Nat.card (PuncturedFace S c.1) = Nat.card S.Face - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    simp
  rwa [hcard] at h

/-- Existence of a row basis `R` of `[∂(K')]`: a `Finset S.graph.GeomEdge` of size `p - 1` whose
rows form a nonsingular `(p - 1) × (p - 1)` integral submatrix `∂_R` (`det ∂_R ≠ 0`). -/
theorem exists_rowBasis_puncturedIncidenceMatrix (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (hσ : IsCoherentOrientation S σ)
    (hO₀ : S.graph.IsOrientation O₀) (f₀ : S.Face) :
    ∃ R : Finset S.graph.GeomEdge, R.card = Nat.card (PuncturedFace S f₀) ∧
      ∀ (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀),
        ((puncturedIncidenceMatrix S σ O₀ f₀).submatrix
          (fun i ↦ (eR i).1) (fun j ↦ eF j)).det ≠ 0 := by
  classical
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  have _ : Fintype S.graph.GeomEdge := Fintype.ofFinite _
  let M : Matrix S.graph.GeomEdge (PuncturedFace S f₀) ℚ :=
    (puncturedIncidenceMatrix S σ O₀ f₀).map (Int.castRingHom ℚ)
  have hrank : M.rank = Fintype.card (PuncturedFace S f₀) :=
    (rank_puncturedIncidenceMatrix S σ O₀ hS hdist hσ hO₀ f₀ ℚ).trans
      Nat.card_eq_fintype_card
  have hspan : Submodule.span ℚ (Set.range fun e : S.graph.GeomEdge ↦ M e) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrange : Module.finrank ℚ (Submodule.span ℚ (Set.range fun e ↦ M e)) = M.rank := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
      rfl
    rw [hrange, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨b, hbsub, hbspan, hbli⟩ :=
    exists_linearIndependent ℚ (Set.range fun e : S.graph.GeomEdge ↦ M e)
  have hb_fin : b.Finite := Set.Finite.subset (Set.finite_range _) hbsub
  have _ : Fintype b := hb_fin.fintype
  have hb_basis : Module.Basis b ℚ (PuncturedFace S f₀ → ℚ) :=
    Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  have hb_card : hb_fin.toFinset.card = Fintype.card (PuncturedFace S f₀) := by
    have hfr := Module.finrank_eq_card_basis hb_basis
    rw [Module.finrank_fintype_fun_eq_card, ← Set.Finite.card_toFinset hb_fin] at hfr
    exact hfr.symm
  have hpick : ∀ v : hb_fin.toFinset, ∃ e : S.graph.GeomEdge, M e = v.1 := by
    intro ⟨v, hv⟩
    exact hbsub ((Set.Finite.mem_toFinset hb_fin).mp hv)
  choose g hg using hpick
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    apply Subtype.ext
    rw [← hg x, ← hg y, hxy]
  let R : Finset S.graph.GeomEdge := Finset.univ.image g
  have hRcard : R.card = Nat.card (PuncturedFace S f₀) := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe, hb_card,
      Nat.card_eq_fintype_card]
  refine ⟨R, hRcard, fun eR eF hdet0 ↦ ?_⟩
  let subM : Matrix (Fin R.card) (Fin R.card) ℚ :=
    M.submatrix (fun i ↦ (eR i).1) (fun j ↦ eF j)
  have hdetQ : subM.det = 0 := by
    have hm := congrArg (Int.castRingHom ℚ) hdet0
    rw [RingHom.map_det_submatrix, map_zero] at hm
    exact hm
  have hdetT : subM.transpose.det = 0 := by
    rw [Matrix.det_transpose]
    exact hdetQ
  obtain ⟨v, hv0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hrow_li : LinearIndependent ℚ (fun i : Fin R.card ↦ M (eR i).1) := by
    have hcomp : (fun i : Fin R.card ↦ M (eR i).1) =
        (fun v : b ↦ v.1) ∘ (fun i ↦
          let x : hb_fin.toFinset :=
            ⟨M (eR i).1, by
              obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (eR i).2
              rw [← hk, hg k]
              exact k.2⟩
          ⟨x.1, (Set.Finite.mem_toFinset hb_fin).mp x.2⟩) := rfl
    rw [hcomp]
    refine hbli.comp _ fun i j hij ↦ eR.injective (Subtype.ext ?_)
    have hv : M (eR i).1 = M (eR j).1 := congrArg Subtype.val hij
    obtain ⟨ki, _, hki⟩ := Finset.mem_image.mp (eR i).2
    obtain ⟨kj, _, hkj⟩ := Finset.mem_image.mp (eR j).2
    have hkg : ki = kj := Subtype.ext (by rw [← hg ki, ← hg kj, hki, hkj, hv])
    rw [← hki, ← hkj, hkg]
  apply hv0
  refine funext (Fintype.linearIndependent_iff.mp hrow_li v (funext fun f ↦ ?_))
  have hj := congrFun hmul (eF.symm f)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, subM, Matrix.submatrix_apply,
    M, Matrix.map_apply, eF.apply_symm_apply, Pi.zero_apply] at hj ⊢
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj

end IncidenceNumberAndMatrix

end Papers.arxiv_2605_23548
