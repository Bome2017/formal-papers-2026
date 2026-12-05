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

public import Papers.arxiv_2605_23548.CellulatedSurface
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# The Pfaffian Linear System over `ZMod 2`, Block Reduction, and Solution Count

This module formalizes the binary linear system `AX = 1` for Pfaffian orientations on a punctured
polygonally cellulated orientable surface from Section 3 (`\label{sec1}`) of *The number of
Pfaffian orientations on punctured polygonally cellulated surfaces* (`arXiv:2605.23548`), under
standard Lean axioms:

1. **System `AX = 1` and variable counting (`pfaff.tex:268-290`, eqns `\label{eqn1}`,
   `\label{eqn2}`)**:
   `InternalEdge`, `ExternalEdge`, `PfaffianVar`, the binary Pfaffian coefficient matrix
   `pfaffianMatrix`, the orientation-to-variable map `orientationToVar`, and the explicit
   decomposition `pfaffianVarEquiv` proving `|PfaffianVar| = d + l`.
2. **Bijection between Pfaffian orientations and solutions (`\label{count}`,
   `pfaff.tex:384-386`)**:
   `pfaffianOrientationEquivSolution` and `natCard_pfaffianOrientation_eq_natCard_solution`.
3. **Block-diagonal reduction (`\label{pfaf}`, `pfaff.tex:393-474`)**:
   `pfaffianMatrix_equiv_fromBlocks` reduces `pfaffianMatrix` via explicit invertible shears to
   `Matrix.fromBlocks (puncturedIncidenceMatrixᵀ mod 2) 0 0 1`.
4. **Rank, nullity, and exact counting (`\label{nullity}`, `pfaff.tex:478-498`)**:
   `rank_pfaffianMatrix` (`p - 1 + l`), `finrank_ker_pfaffianMatrix` (`d - p + 1`), and
   `natCard_pfaffianOrientation_of_nonempty` (`2 ^ (d - (p - 1))` when nonempty).

## Main declarations

* `Papers.«arxiv-2605.23548».InternalEdge`, `Papers.«arxiv-2605.23548».ExternalEdge`,
  `Papers.«arxiv-2605.23548».PfaffianVar`.
* `Papers.«arxiv-2605.23548».pfaffianMatrix`,
  `Papers.«arxiv-2605.23548».orientationToVar`,
  `Papers.«arxiv-2605.23548».pfaffianVarEquiv`,
  `Papers.«arxiv-2605.23548».natCard_pfaffianVar_eq`.
* `Papers.«arxiv-2605.23548».pfaffianOrientationEquivSolution`,
  `Papers.«arxiv-2605.23548».natCard_pfaffianOrientation_eq_natCard_solution`.
* `Papers.«arxiv-2605.23548».pfaffianMatrix_equiv_fromBlocks`,
  `Papers.«arxiv-2605.23548».rank_pfaffianMatrix`,
  `Papers.«arxiv-2605.23548».finrank_ker_pfaffianMatrix`,
  `Papers.«arxiv-2605.23548».natCard_pfaffianOrientation_of_nonempty`.

## Source correspondence

* Section 3.1 (`pfaff.tex:268-290`, eqns `\label{eqn1}`, `\label{eqn2}`): `InternalEdge`,
  `ExternalEdge`, `PfaffianVar`, `pfaffianMatrix`, `orientationToVar`, `pfaffianVarEquiv`,
  `natCard_pfaffianVar_eq`.
* Section 3.1 Lemma `\label{count}` (`pfaff.tex:384-386`): `pfaffianOrientationEquivSolution`,
  `natCard_pfaffianOrientation_eq_natCard_solution`.
* Section 3.2 Proposition `\label{pfaf}` (`pfaff.tex:393-474`):
  `pfaffianMatrix_equiv_fromBlocks`.
* Section 3.2 Lemma `\label{nullity}` (`pfaff.tex:478-498`): `rank_pfaffianMatrix`,
  `finrank_ker_pfaffianMatrix`, `natCard_pfaffianOrientation_of_nonempty`.
-/

public section

universe u v w

namespace Papers.arxiv_2605_23548

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section PfaffianSystem

variable (S : SurfaceModel.{u, v, w})

/-- An internal geometric edge of the punctured surface `S \ {f₀}`. -/
abbrev InternalEdge (f₀ : S.Face) : Type v :=
  {e : S.graph.GeomEdge // IsInternalEdge S f₀ e}

/-- An external geometric edge of the punctured surface `S \ {f₀}`. -/
abbrev ExternalEdge (f₀ : S.Face) : Type v :=
  {e : S.graph.GeomEdge // IsExternalEdge S f₀ e}

/-- An edge-face incidence variable `x(f, e)` for `f ∈ PuncturedFace S f₀` and `e ⊆ f`. -/
abbrev PfaffianVar (f₀ : S.Face) : Type (max v w) :=
  {p : PuncturedFace S f₀ × S.graph.GeomEdge // p.2 ∈ faceGeomEdges S p.1.1}

/-- The binary Pfaffian coefficient matrix `A` over `ZMod 2`, whose top rows encode the face
equations and whose bottom rows encode the internal-edge coherence equations. -/
noncomputable def pfaffianMatrix (f₀ : S.Face) :
    Matrix (PuncturedFace S f₀ ⊕ InternalEdge S f₀) (PfaffianVar S f₀) (ZMod 2) :=
  fun r v ↦ by
    classical
    exact match r with
    | Sum.inl f => if v.1.1 = f then 1 else 0
    | Sum.inr e => if v.1.2 = e.1 then 1 else 0

/-- Definitional formula for `pfaffianMatrix`. -/
theorem pfaffianMatrix_def (f₀ : S.Face) :
    pfaffianMatrix S f₀ = fun r v ↦ by
      classical
      exact match r with
      | Sum.inl f => if v.1.1 = f then 1 else 0
      | Sum.inr e => if v.1.2 = e.1 then 1 else 0 :=
  (rfl)

/-- Face-equation row entries of `pfaffianMatrix`. -/
@[simp]
theorem pfaffianMatrix_inl (f₀ : S.Face) (f : PuncturedFace S f₀) (v : PfaffianVar S f₀) :
    pfaffianMatrix S f₀ (Sum.inl f) v = by classical exact if v.1.1 = f then 1 else 0 :=
  (rfl)

/-- Edge-equation row entries of `pfaffianMatrix`. -/
@[simp]
theorem pfaffianMatrix_inr (f₀ : S.Face) (e : InternalEdge S f₀) (v : PfaffianVar S f₀) :
    pfaffianMatrix S f₀ (Sum.inr e) v = by classical exact if v.1.2 = e.1 then 1 else 0 :=
  (rfl)

/-- Binary variable assignment `x(f, e)` induced by an edge orientation `O`: `1` when
`⟨f, e⟩ = -1` and `0` otherwise. -/
noncomputable def orientationToVar (σ : S.Face → Bool) (f₀ : S.Face) (O : Set S.graph.E)
    (v : PfaffianVar S f₀) : ZMod 2 := by
  classical
  exact if incidenceNumber S σ O v.1.1.1 v.1.2 = -1 then 1 else 0

/-- Definitional formula for `orientationToVar`. -/
theorem orientationToVar_def (σ : S.Face → Bool) (f₀ : S.Face) (O : Set S.graph.E) :
    orientationToVar S σ f₀ O = fun v ↦ by
      classical
      exact if incidenceNumber S σ O v.1.1.1 v.1.2 = -1 then 1 else 0 :=
  (rfl)

/-- Entrywise formula for `orientationToVar`. -/
@[simp]
theorem orientationToVar_apply (σ : S.Face → Bool) (f₀ : S.Face) (O : Set S.graph.E)
    (v : PfaffianVar S f₀) :
    orientationToVar S σ f₀ O v =
      by classical exact if incidenceNumber S σ O v.1.1.1 v.1.2 = -1 then 1 else 0 :=
  (rfl)

section VarCounting

variable {S}

private noncomputable def firstPuncturedFace (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (f₀ : S.Face) (g : S.graph.GeomEdge) :
    PuncturedFace S f₀ :=
  (exists_puncturedFace_mem_faceGeomEdges hS hdist f₀ g).choose

private theorem firstPuncturedFace_mem (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (f₀ : S.Face) (g : S.graph.GeomEdge) :
    g ∈ faceGeomEdges S (firstPuncturedFace hS hdist f₀ g).1 :=
  (exists_puncturedFace_mem_faceGeomEdges hS hdist f₀ g).choose_spec

private theorem exists_secondPuncturedFace (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {f₀ : S.Face} (e : InternalEdge S f₀) :
    ∃ f : PuncturedFace S f₀,
      f ≠ firstPuncturedFace hS hdist f₀ e.1 ∧ e.1 ∈ faceGeomEdges S f.1 := by
  obtain ⟨f₁, f₂, hne, hf₁, hf₂, hall⟩ := internalEdge_two_faces hS hdist e.2
  rcases hall (firstPuncturedFace hS hdist f₀ e.1)
      (firstPuncturedFace_mem hS hdist f₀ e.1) with h | h
  · exact ⟨f₂, by rw [h]; exact hne.symm, hf₂⟩
  · exact ⟨f₁, by rw [h]; exact hne, hf₁⟩

private noncomputable def secondPuncturedFace (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {f₀ : S.Face} (e : InternalEdge S f₀) :
    PuncturedFace S f₀ :=
  (exists_secondPuncturedFace hS hdist e).choose

private theorem secondPuncturedFace_ne (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {f₀ : S.Face} (e : InternalEdge S f₀) :
    secondPuncturedFace hS hdist e ≠ firstPuncturedFace hS hdist f₀ e.1 :=
  (exists_secondPuncturedFace hS hdist e).choose_spec.1

private theorem secondPuncturedFace_mem (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {f₀ : S.Face} (e : InternalEdge S f₀) :
    e.1 ∈ faceGeomEdges S (secondPuncturedFace hS hdist e).1 :=
  (exists_secondPuncturedFace hS hdist e).choose_spec.2

private theorem isInternalEdge_of_two_puncturedFaces (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {f₀ : S.Face} {f₁ f₂ : PuncturedFace S f₀}
    (hne : f₁ ≠ f₂) {g : S.graph.GeomEdge} (h1 : g ∈ faceGeomEdges S f₁.1)
    (h2 : g ∈ faceGeomEdges S f₂.1) : IsInternalEdge S f₀ g := by
  rw [isInternalEdge_iff]
  intro hext
  obtain ⟨f, -, huniq⟩ := externalEdge_existsUnique_face hS hdist (isExternalEdge_iff.mpr hext)
  exact hne ((huniq f₁ h1).trans (huniq f₂ h2).symm)

private theorem eq_secondPuncturedFace_of_ne (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {f₀ : S.Face} (e : InternalEdge S f₀)
    {f : PuncturedFace S f₀} (hf : e.1 ∈ faceGeomEdges S f.1)
    (hne : f ≠ firstPuncturedFace hS hdist f₀ e.1) :
    f = secondPuncturedFace hS hdist e := by
  obtain ⟨f₁, f₂, -, -, -, hall⟩ := internalEdge_two_faces hS hdist e.2
  have hmem₁ := firstPuncturedFace_mem hS hdist f₀ e.1
  have hmem₂ := secondPuncturedFace_mem hS hdist e
  have hne₂ := secondPuncturedFace_ne hS hdist e
  rcases hall f hf with rfl | rfl <;>
    rcases hall (firstPuncturedFace hS hdist f₀ e.1) hmem₁ with h1 | h1 <;>
    rcases hall (secondPuncturedFace hS hdist e) hmem₂ with h2 | h2
  · exact absurd h1.symm hne
  · exact absurd h1.symm hne
  · exact h2.symm
  · exact absurd (h1.trans h2.symm) hne₂.symm
  · exact absurd (h1.trans h2.symm) hne₂.symm
  · exact h2.symm
  · exact absurd h1.symm hne
  · exact absurd h1.symm hne

/-- Explicit equivalence partitioning the Pfaffian variables `x(f, e)` into one primary
occurrence per geometric edge `e` and one secondary occurrence per internal edge `e`. -/
noncomputable def pfaffianVarEquiv (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (f₀ : S.Face) : (S.graph.GeomEdge ⊕ InternalEdge S f₀) ≃ PfaffianVar S f₀ where
  toFun x := match x with
    | Sum.inl g => ⟨(firstPuncturedFace hS hdist f₀ g, g), firstPuncturedFace_mem hS hdist f₀ g⟩
    | Sum.inr e => ⟨(secondPuncturedFace hS hdist e, e.1), secondPuncturedFace_mem hS hdist e⟩
  invFun v := by
    classical
    exact if h : v.1.1 = firstPuncturedFace hS hdist f₀ v.1.2 then
      Sum.inl v.1.2
    else
      Sum.inr ⟨v.1.2, isInternalEdge_of_two_puncturedFaces hS hdist h v.2
        (firstPuncturedFace_mem hS hdist f₀ v.1.2)⟩
  left_inv x := by
    classical
    cases x with
    | inl g => simp
    | inr e =>
      dsimp only
      split_ifs with h
      · exact absurd h (secondPuncturedFace_ne hS hdist e)
      · rfl
  right_inv v := by
    classical
    rcases v with ⟨⟨f, g⟩, hg⟩
    dsimp only
    split_ifs with h
    · apply Subtype.ext
      exact Prod.ext h.symm rfl
    · apply Subtype.ext
      let hint : IsInternalEdge S f₀ g := isInternalEdge_of_two_puncturedFaces hS hdist h hg
        (firstPuncturedFace_mem hS hdist f₀ g)
      exact Prod.ext
        (eq_secondPuncturedFace_of_ne hS hdist ⟨g, hint⟩ hg h).symm rfl

/-- Geometric edge projection of `pfaffianVarEquiv` on primary variables. -/
@[simp]
theorem pfaffianVarEquiv_inl_snd (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (f₀ : S.Face) (g : S.graph.GeomEdge) :
    (pfaffianVarEquiv hS hdist f₀ (Sum.inl g)).1.2 = g := by
  rfl

/-- Geometric edge projection of `pfaffianVarEquiv` on secondary internal-edge variables. -/
@[simp]
theorem pfaffianVarEquiv_inr_snd (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (f₀ : S.Face) (e : InternalEdge S f₀) :
    (pfaffianVarEquiv hS hdist f₀ (Sum.inr e)).1.2 = e.1 := by
  rfl

/-- Primary and secondary faces assigned by `pfaffianVarEquiv` to an internal edge are distinct.
-/
theorem pfaffianVarEquiv_inl_fst_ne_inr_fst (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (f₀ : S.Face) (e : InternalEdge S f₀) :
    (pfaffianVarEquiv hS hdist f₀ (Sum.inr e)).1.1 ≠
      (pfaffianVarEquiv hS hdist f₀ (Sum.inl e.1)).1.1 := by
  exact secondPuncturedFace_ne hS hdist e

/-- Variable count identity: `|PfaffianVar| = |GeomEdge| + |InternalEdge|`. -/
theorem natCard_pfaffianVar_eq (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (f₀ : S.Face) :
    Nat.card (PfaffianVar S f₀) = Nat.card S.graph.GeomEdge + Nat.card (InternalEdge S f₀) := by
  have _ : Finite S.graph.GeomEdge := inferInstance
  have _ : Finite (InternalEdge S f₀) := inferInstance
  rw [← Nat.card_congr (pfaffianVarEquiv hS hdist f₀), Nat.card_sum]

end VarCounting

end PfaffianSystem

section SolutionBijection

variable {S : SurfaceModel.{u, v, w}} {σ : S.Face → Bool}

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl

private theorem zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private theorem odd_iff_natCast_zmod2_eq_one (n : ℕ) :
    Odd n ↔ (n : ZMod 2) = 1 := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
  rcases zmod2_eq_zero_or_one (n : ZMod 2) with h | h
  · simp [h]
  · simp [h]

private theorem toGeomEdge_orientedSide (σ : S.Face → Bool) (c : S.Corner) :
    S.graph.toGeomEdge (S.orientedSide σ c) = S.graph.toGeomEdge (S.side c.1 c.2) := by
  cases h : σ c.1
  · rw [S.orientedSide_of_eq_false h, S.graph.toGeomEdge_rev, S.outgoing_def]
  · rw [S.orientedSide_of_eq_true h, S.outgoing_def]

private theorem sum_pfaffianMatrix_inl (hdist : HasDistinctFaceEdges S) {f₀ : S.Face}
    (f : PuncturedFace S f₀) [Fintype (PfaffianVar S f₀)] (X : PfaffianVar S f₀ → ZMod 2) :
    ((pfaffianMatrix S f₀).mulVec X) (Sum.inl f) =
      ∑ i : Fin (S.sides f.1),
        X ⟨(f, S.graph.toGeomEdge (S.side f.1 i)), mem_faceGeomEdges_iff.mpr ⟨i, rfl⟩⟩ := by
  classical
  have hinj := (hasDistinctFaceEdges_iff_forall_injective.mp hdist) f.1
  simp only [Matrix.mulVec, dotProduct, pfaffianMatrix_inl, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun i _ ↦ (⟨(f, S.graph.toGeomEdge (S.side f.1 i)),
      mem_faceGeomEdges_iff.mpr ⟨i, rfl⟩⟩ : PfaffianVar S f₀))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun i _ j _ hij ↦ hinj (congrArg (fun v : PfaffianVar S f₀ ↦ v.1.2) hij))
    (fun v hv ↦ ?_)
    (fun i _ ↦ rfl)
  have hf : v.1.1 = f := (Finset.mem_filter.mp hv).2
  have hvmem : v.1.2 ∈ faceGeomEdges S f.1 := hf ▸ v.2
  obtain ⟨i, hi⟩ := mem_faceGeomEdges_iff.mp hvmem
  refine ⟨i, Finset.mem_univ _, Subtype.ext (Prod.ext hf.symm hi)⟩

private theorem sum_pfaffianMatrix_inr (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    {f₀ : S.Face} (e : InternalEdge S f₀) {f₁ f₂ : PuncturedFace S f₀} (hne : f₁ ≠ f₂)
    (h1 : e.1 ∈ faceGeomEdges S f₁.1) (h2 : e.1 ∈ faceGeomEdges S f₂.1)
    [Fintype (PfaffianVar S f₀)] (X : PfaffianVar S f₀ → ZMod 2) :
    ((pfaffianMatrix S f₀).mulVec X) (Sum.inr e) = X ⟨(f₁, e.1), h1⟩ + X ⟨(f₂, e.1), h2⟩ := by
  classical
  let v₁ : PfaffianVar S f₀ := ⟨(f₁, e.1), h1⟩
  let v₂ : PfaffianVar S f₀ := ⟨(f₂, e.1), h2⟩
  have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg (fun v : PfaffianVar S f₀ ↦ v.1.1) h)
  have honly : ∀ v : PfaffianVar S f₀, v.1.2 = e.1 → v = v₁ ∨ v = v₂ := by
    intro v hve
    obtain ⟨fa, fb, _, hfa, hfb, hall⟩ := internalEdge_two_faces hS hdist e.2
    have hvmem : e.1 ∈ faceGeomEdges S v.1.1.1 := hve ▸ v.2
    rcases hall f₁ h1 with rfl | rfl <;> rcases hall f₂ h2 with rfl | rfl
    · exact absurd rfl hne
    · rcases hall v.1.1 hvmem with rfl | rfl
      · exact .inl (Subtype.ext (Prod.ext rfl hve))
      · exact .inr (Subtype.ext (Prod.ext rfl hve))
    · rcases hall v.1.1 hvmem with rfl | rfl
      · exact .inr (Subtype.ext (Prod.ext rfl hve))
      · exact .inl (Subtype.ext (Prod.ext rfl hve))
    · exact absurd rfl hne
  simp only [Matrix.mulVec, dotProduct, pfaffianMatrix_inr, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hsub : ({v₁, v₂} : Finset (PfaffianVar S f₀)) ⊆
      Finset.univ.filter (fun v : PfaffianVar S f₀ ↦ v.1.2 = e.1) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_pair hvne
  · intro v hv hnot
    exfalso
    rcases honly v (Finset.mem_filter.mp hv).2 with rfl | rfl
    · exact hnot (Finset.mem_insert_self _ _)
    · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private noncomputable def reconstructOrientation (σ : S.Face → Bool) (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (f₀ : S.Face) (X : PfaffianVar S f₀ → ZMod 2) :
    Set S.graph.E :=
  {d : S.graph.E |
    let e := S.graph.toGeomEdge d
    let f := firstPuncturedFace hS hdist f₀ e
    let hf := firstPuncturedFace_mem hS hdist f₀ e
    let i := (mem_faceGeomEdges_iff.mp hf).choose
    let s := S.orientedSide σ ⟨f.1, i⟩
    (d = s ∧ X ⟨(f, e), hf⟩ = 0) ∨ (d = S.graph.rev s ∧ X ⟨(f, e), hf⟩ = 1)}

private theorem mem_reconstructOrientation_of_eq (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {f₀ : S.Face} (X : PfaffianVar S f₀ → ZMod 2)
    (e : S.graph.GeomEdge) {d : S.graph.E} (hd : S.graph.toGeomEdge d = e) :
    let f := firstPuncturedFace hS hdist f₀ e
    let hf := firstPuncturedFace_mem hS hdist f₀ e
    let i := (mem_faceGeomEdges_iff.mp hf).choose
    let s := S.orientedSide σ ⟨f.1, i⟩
    d ∈ reconstructOrientation σ hS hdist f₀ X ↔
      (d = s ∧ X ⟨(f, e), hf⟩ = 0) ∨ (d = S.graph.rev s ∧ X ⟨(f, e), hf⟩ = 1) := by
  subst hd
  exact Iff.rfl

private theorem reconstructOrientation_isOrientation (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (f₀ : S.Face) (X : PfaffianVar S f₀ → ZMod 2) :
    S.graph.IsOrientation (reconstructOrientation σ hS hdist f₀ X) := by
  rw [S.graph.isOrientation_iff]
  intro d
  let e := S.graph.toGeomEdge d
  let f := firstPuncturedFace hS hdist f₀ e
  let hf := firstPuncturedFace_mem hS hdist f₀ e
  let i := (mem_faceGeomEdges_iff.mp hf).choose
  have hi : S.graph.toGeomEdge (S.side f.1 i) = e := (mem_faceGeomEdges_iff.mp hf).choose_spec
  let s := S.orientedSide σ ⟨f.1, i⟩
  have hs_geom : S.graph.toGeomEdge s = S.graph.toGeomEdge d :=
    (toGeomEdge_orientedSide σ ⟨f.1, i⟩).trans hi
  have hd : d = s ∨ d = S.graph.rev s := S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hs_geom
  have hne : S.graph.rev s ≠ s := S.graph.rev_ne s
  have hm1 := mem_reconstructOrientation_of_eq (σ := σ) hS hdist X e rfl
  have hm2 := mem_reconstructOrientation_of_eq (σ := σ) hS hdist X e (S.graph.toGeomEdge_rev d)
  change d ∈ reconstructOrientation σ hS hdist f₀ X ↔
    (d = s ∧ X ⟨(f, e), hf⟩ = 0) ∨ (d = S.graph.rev s ∧ X ⟨(f, e), hf⟩ = 1) at hm1
  change S.graph.rev d ∈ reconstructOrientation σ hS hdist f₀ X ↔
    (S.graph.rev d = s ∧ X ⟨(f, e), hf⟩ = 0) ∨
      (S.graph.rev d = S.graph.rev s ∧ X ⟨(f, e), hf⟩ = 1) at hm2
  rw [hm1, hm2]
  rcases hd with hds | hds <;> rcases zmod2_eq_zero_or_one (X ⟨(f, e), hf⟩) with hx | hx
  · simp [hds, hx, hne, hne.symm]
  · simp [hds, hx, hne, hne.symm]
  · simp [hds, hx, hne, hne.symm, S.graph.rev_rev]
  · simp [hds, hx, hne, hne.symm, S.graph.rev_rev]

private theorem orientedSide_firstPuncturedFace_mem_reconstructOrientation_iff
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) {f₀ : S.Face}
    (X : PfaffianVar S f₀ → ZMod 2) (e : S.graph.GeomEdge) :
    let f := firstPuncturedFace hS hdist f₀ e
    let hf := firstPuncturedFace_mem hS hdist f₀ e
    let i := (mem_faceGeomEdges_iff.mp hf).choose
    S.orientedSide σ ⟨f.1, i⟩ ∈ reconstructOrientation σ hS hdist f₀ X ↔
      X ⟨(f, e), hf⟩ = 0 := by
  intro f hf i
  let s := S.orientedSide σ ⟨f.1, i⟩
  have hi : S.graph.toGeomEdge (S.side f.1 i) = e := (mem_faceGeomEdges_iff.mp hf).choose_spec
  have hge : S.graph.toGeomEdge s = e := (toGeomEdge_orientedSide σ ⟨f.1, i⟩).trans hi
  have hne : s ≠ S.graph.rev s := (S.graph.rev_ne s).symm
  have hm := mem_reconstructOrientation_of_eq (σ := σ) hS hdist X e hge
  change s ∈ reconstructOrientation σ hS hdist f₀ X ↔
    (s = s ∧ X ⟨(f, e), hf⟩ = 0) ∨ (s = S.graph.rev s ∧ X ⟨(f, e), hf⟩ = 1) at hm
  rw [hm]
  simp [hne]

private theorem mem_reconstructOrientation_orientedSide_iff (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (hσ : IsCoherentOrientation S σ) (f₀ : S.Face)
    {X : PfaffianVar S f₀ → ZMod 2} [Fintype (PfaffianVar S f₀)]
    (hX : (pfaffianMatrix S f₀).mulVec X = fun _ ↦ 1)
    {f' : PuncturedFace S f₀} {i' : Fin (S.sides f'.1)}
    (hf' : S.graph.toGeomEdge (S.side f'.1 i') ∈ faceGeomEdges S f'.1) :
    S.orientedSide σ ⟨f'.1, i'⟩ ∈ reconstructOrientation σ hS hdist f₀ X ↔
      X ⟨(f', S.graph.toGeomEdge (S.side f'.1 i')), hf'⟩ = 0 := by
  classical
  let e := S.graph.toGeomEdge (S.side f'.1 i')
  let f := firstPuncturedFace hS hdist f₀ e
  let hf := firstPuncturedFace_mem hS hdist f₀ e
  let i := (mem_faceGeomEdges_iff.mp hf).choose
  have hi : S.graph.toGeomEdge (S.side f.1 i) = e := (mem_faceGeomEdges_iff.mp hf).choose_spec
  let s := S.orientedSide σ ⟨f.1, i⟩
  let s' := S.orientedSide σ ⟨f'.1, i'⟩
  have hO := reconstructOrientation_isOrientation (σ := σ) hS hdist f₀ X
  have hs_mem : s ∈ reconstructOrientation σ hS hdist f₀ X ↔ X ⟨(f, e), hf⟩ = 0 :=
    orientedSide_firstPuncturedFace_mem_reconstructOrientation_iff hS hdist X e
  by_cases hff : f' = f
  · have hc : (⟨f'.1, i'⟩ : S.Corner) = ⟨f.1, i⟩ := by
      by_contra hcne
      exact (hasDistinctFaceEdges_iff.mp hdist) ⟨f'.1, i'⟩ ⟨f.1, i⟩ hcne
        (by rw [S.outgoing_def, S.outgoing_def]; exact hi.symm)
        (congrArg Subtype.val hff)
    have hs_eq : s' = s := congrArg (S.orientedSide σ) hc
    have hv_eq : (⟨(f', e), hf'⟩ : PfaffianVar S f₀) = ⟨(f, e), hf⟩ :=
      Subtype.ext (Prod.ext hff rfl)
    change s' ∈ reconstructOrientation σ hS hdist f₀ X ↔ X ⟨(f', e), hf'⟩ = 0
    rw [hs_eq, hv_eq]
    exact hs_mem
  · have hint : IsInternalEdge S f₀ e :=
      isInternalEdge_of_two_puncturedFaces hS hdist hff hf' hf
    have hrow := congrFun hX (Sum.inr ⟨e, hint⟩)
    rw [sum_pfaffianMatrix_inr hS hdist ⟨e, hint⟩ (Ne.symm hff) hf hf' X] at hrow
    have hcne : (⟨f.1, i⟩ : S.Corner) ≠ ⟨f'.1, i'⟩ :=
      fun h ↦ hff (Subtype.ext (congrArg Sigma.fst h)).symm
    have hgeom : S.graph.toGeomEdge (S.outgoing ⟨f.1, i⟩) =
        S.graph.toGeomEdge (S.outgoing ⟨f'.1, i'⟩) := by
      rw [S.outgoing_def, S.outgoing_def]
      exact hi
    have hs'_eq : s' = S.graph.rev s :=
      (isCoherentOrientation_iff σ).mp hσ ⟨f.1, i⟩ ⟨f'.1, i'⟩ hcne hgeom
    change s' ∈ reconstructOrientation σ hS hdist f₀ X ↔ X ⟨(f', e), hf'⟩ = 0
    rw [hs'_eq, hO.mem_rev_iff, hs_mem]
    rcases zmod2_eq_zero_or_one (X ⟨(f, e), hf⟩) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (X ⟨(f', e), hf'⟩) with h2 | h2
    · rw [h1, h2] at hrow; simp at hrow
    · simp [h1, h2]
    · simp [h1, h2]
    · rw [h1, h2] at hrow; contradiction

/-- Bijection between Pfaffian orientations on `S \ {f₀}` and solutions of `AX = 1` over `ZMod 2`.
-/
noncomputable def pfaffianOrientationEquivSolution (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (hσ : IsCoherentOrientation S σ) (f₀ : S.Face)
    [Fintype (PfaffianVar S f₀)] :
    {O : Set S.graph.E // IsPfaffianOrientation S σ f₀ O} ≃
      {X : PfaffianVar S f₀ → ZMod 2 // (pfaffianMatrix S f₀).mulVec X = fun _ ↦ 1} where
  toFun O := ⟨orientationToVar S σ f₀ O.1, by
    classical
    obtain ⟨hO_orient, hO_odd⟩ := isPfaffianOrientation_iff.mp O.2
    ext r
    cases r with
    | inl f =>
      rw [sum_pfaffianMatrix_inl hdist f (orientationToVar S σ f₀ O.1)]
      have hterm : ∀ i : Fin (S.sides f.1),
          orientationToVar S σ f₀ O.1
              ⟨(f, S.graph.toGeomEdge (S.side f.1 i)), mem_faceGeomEdges_iff.mpr ⟨i, rfl⟩⟩ =
            if S.orientedSide σ ⟨f.1, i⟩ ∉ O.1 then (1 : ZMod 2) else 0 := fun i ↦ by
        rw [orientationToVar_apply]
        dsimp only
        rw [incidenceNumber_eq_of_side hdist rfl]
        by_cases hm : S.orientedSide σ ⟨f.1, i⟩ ∈ O.1
        · simp [hm]
        · simp [hm]
      simp_rw [hterm]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter fun i : Fin (S.sides f.1) ↦
          S.orientedSide σ ⟨f.1, i⟩ ∉ O.1).card =
          Nat.card {i : Fin (S.sides f.1) // S.orientedSide σ ⟨f.1, i⟩ ∉ O.1} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard]
      exact (odd_iff_natCast_zmod2_eq_one _).mp (hO_odd f)
    | inr e =>
      obtain ⟨f₁, f₂, hne, hf₁, hf₂, -⟩ := internalEdge_two_faces hS hdist e.2
      rw [sum_pfaffianMatrix_inr hS hdist e hne hf₁ hf₂ (orientationToVar S σ f₀ O.1)]
      simp only [orientationToVar_apply]
      have hneg := incidenceNumber_neg_of_ne hdist hσ hO_orient (fun h ↦ hne (Subtype.ext h))
        hf₁ hf₂
      rcases incidenceNumber_eq_one_or_neg_one (σ := σ) (O₀ := O.1) hf₁ with h1 | h1
      · have h2 : incidenceNumber S σ O.1 f₂.1 e.1 = -1 := by
          rw [h1] at hneg
          exact neg_eq_iff_eq_neg.mp hneg.symm
        simp [h1, h2]
      · have h2 : incidenceNumber S σ O.1 f₂.1 e.1 = 1 := by
          rw [h1] at hneg
          simpa using hneg.symm
        simp [h1, h2]⟩
  invFun X := ⟨reconstructOrientation σ hS hdist f₀ X.1, by
    classical
    refine isPfaffianOrientation_iff.mpr
      ⟨reconstructOrientation_isOrientation (σ := σ) hS hdist f₀ X.1, fun f ↦ ?_⟩
    have hrow := congrFun X.2 (Sum.inl f)
    rw [sum_pfaffianMatrix_inl hdist f X.1] at hrow
    have hterm : ∀ i : Fin (S.sides f.1),
        X.1 ⟨(f, S.graph.toGeomEdge (S.side f.1 i)), mem_faceGeomEdges_iff.mpr ⟨i, rfl⟩⟩ =
          if S.orientedSide σ ⟨f.1, i⟩ ∉ reconstructOrientation σ hS hdist f₀ X.1 then
            (1 : ZMod 2)
          else 0 := fun i ↦ by
      have hiff := mem_reconstructOrientation_orientedSide_iff hS hdist hσ f₀ X.2
        (f' := f) (i' := i) (mem_faceGeomEdges_iff.mpr ⟨i, rfl⟩)
      rcases zmod2_eq_zero_or_one (X.1 ⟨(f, S.graph.toGeomEdge (S.side f.1 i)),
          mem_faceGeomEdges_iff.mpr ⟨i, rfl⟩⟩) with hx | hx
      · have hm : S.orientedSide σ ⟨f.1, i⟩ ∈ reconstructOrientation σ hS hdist f₀ X.1 :=
          hiff.mpr hx
        simp [hx, hm]
      · have hm : S.orientedSide σ ⟨f.1, i⟩ ∉ reconstructOrientation σ hS hdist f₀ X.1 := by
          intro hmem
          have hz := hiff.mp hmem
          rw [hx] at hz
          contradiction
        simp [hx, hm]
    simp_rw [hterm, Finset.sum_boole] at hrow
    have hcard : (Finset.univ.filter fun i : Fin (S.sides f.1) ↦
        S.orientedSide σ ⟨f.1, i⟩ ∉ reconstructOrientation σ hS hdist f₀ X.1).card =
        Nat.card {i : Fin (S.sides f.1) //
          S.orientedSide σ ⟨f.1, i⟩ ∉ reconstructOrientation σ hS hdist f₀ X.1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard] at hrow
    exact (odd_iff_natCast_zmod2_eq_one _).mpr hrow⟩
  left_inv O := by
    classical
    apply Subtype.ext
    ext d
    change d ∈ reconstructOrientation σ hS hdist f₀ (orientationToVar S σ f₀ O.1) ↔ d ∈ O.1
    let e := S.graph.toGeomEdge d
    let f := firstPuncturedFace hS hdist f₀ e
    let hf := firstPuncturedFace_mem hS hdist f₀ e
    let i := (mem_faceGeomEdges_iff.mp hf).choose
    have hi : S.graph.toGeomEdge (S.side f.1 i) = e := (mem_faceGeomEdges_iff.mp hf).choose_spec
    let s := S.orientedSide σ ⟨f.1, i⟩
    have hs_geom : S.graph.toGeomEdge s = S.graph.toGeomEdge d :=
      (toGeomEdge_orientedSide σ ⟨f.1, i⟩).trans hi
    have hO₁ := (isPfaffianOrientation_iff.mp O.2).1
    have hO₂ := reconstructOrientation_isOrientation (σ := σ) hS hdist f₀
      (orientationToVar S σ f₀ O.1)
    have hiff_s : s ∈ reconstructOrientation σ hS hdist f₀ (orientationToVar S σ f₀ O.1) ↔
        s ∈ O.1 := by
      have hm1 := orientedSide_firstPuncturedFace_mem_reconstructOrientation_iff
        (σ := σ) hS hdist (orientationToVar S σ f₀ O.1) e
      dsimp only at hm1
      rw [hm1, orientationToVar_apply]
      dsimp only
      rw [incidenceNumber_eq_of_side hdist hi]
      by_cases hm : s ∈ O.1
      · simp [s, hm]
      · simp [s, hm]
    rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hs_geom with hds | hds
    · rw [hds]; exact hiff_s
    · rw [hds, hO₂.mem_rev_iff, hO₁.mem_rev_iff, hiff_s]
  right_inv X := by
    classical
    apply Subtype.ext
    funext ⟨⟨f', e⟩, hf'⟩
    change orientationToVar S σ f₀ (reconstructOrientation σ hS hdist f₀ X.1) ⟨(f', e), hf'⟩ =
      X.1 ⟨(f', e), hf'⟩
    obtain ⟨i', hi'⟩ := mem_faceGeomEdges_iff.mp hf'
    rw [orientationToVar_apply]
    dsimp only
    rw [incidenceNumber_eq_of_side hdist hi']
    have hiff := mem_reconstructOrientation_orientedSide_iff hS hdist hσ f₀ X.2
      (f' := f') (i' := i') (hi'.symm ▸ hf')
    have hpt : (⟨(f', S.graph.toGeomEdge (S.side f'.1 i')), hi'.symm ▸ hf'⟩ :
        PfaffianVar S f₀) = ⟨(f', e), hf'⟩ :=
      Subtype.ext (Prod.ext rfl hi')
    rw [hpt] at hiff
    rcases zmod2_eq_zero_or_one (X.1 ⟨(f', e), hf'⟩) with hx | hx
    · have hm := hiff.mpr hx
      simp [hm, hx]
    · have hm : S.orientedSide σ ⟨f'.1, i'⟩ ∉ reconstructOrientation σ hS hdist f₀ X.1 := by
        intro hmem
        have hz := hiff.mp hmem
        rw [hx] at hz
        contradiction
      simp [hm, hx]

/-- Cardinality bridge between Pfaffian orientations and solutions of `AX = 1` over `ZMod 2`. -/
theorem natCard_pfaffianOrientation_eq_natCard_solution (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) (hσ : IsCoherentOrientation S σ) (f₀ : S.Face)
    [Fintype (PfaffianVar S f₀)] :
    Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₀ O} =
      Nat.card {X : PfaffianVar S f₀ → ZMod 2 // (pfaffianMatrix S f₀).mulVec X = fun _ ↦ 1} :=
  Nat.card_congr (pfaffianOrientationEquivSolution hS hdist hσ f₀)

end SolutionBijection

section BlockReductionAndCounting

variable {S : SurfaceModel.{u, v, w}}

/-- Block-diagonal reduction of the Pfaffian matrix via invertible row and column shears. -/
theorem pfaffianMatrix_equiv_fromBlocks (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    (σ : S.Face → Bool) (O₀ : Set S.graph.E) (f₀ : S.Face)
    [Fintype (PuncturedFace S f₀)] [Fintype (InternalEdge S f₀)] [Fintype S.graph.GeomEdge]
    [DecidableEq (PuncturedFace S f₀)] [DecidableEq (InternalEdge S f₀)]
    [DecidableEq S.graph.GeomEdge] :
    ∃ (P : (Matrix (PuncturedFace S f₀ ⊕ InternalEdge S f₀)
              (PuncturedFace S f₀ ⊕ InternalEdge S f₀) (ZMod 2))ˣ)
      (Q : (Matrix (S.graph.GeomEdge ⊕ InternalEdge S f₀)
              (S.graph.GeomEdge ⊕ InternalEdge S f₀) (ZMod 2))ˣ),
      P.val * ((pfaffianMatrix S f₀).reindex (Equiv.refl _)
          (pfaffianVarEquiv hS hdist f₀).symm) * Q.val =
        Matrix.fromBlocks
          (((puncturedIncidenceMatrix S σ O₀ f₀).map (Int.castRingHom (ZMod 2))).transpose)
          0 0 1 := by
  classical
  let e := pfaffianVarEquiv hS hdist f₀
  let A_reidx : Matrix (PuncturedFace S f₀ ⊕ InternalEdge S f₀)
      (S.graph.GeomEdge ⊕ InternalEdge S f₀) (ZMod 2) :=
    (pfaffianMatrix S f₀).reindex (Equiv.refl _) e.symm
  let A₁₁ : Matrix (PuncturedFace S f₀) S.graph.GeomEdge (ZMod 2) :=
    fun f g ↦ A_reidx (Sum.inl f) (Sum.inl g)
  let D : Matrix (PuncturedFace S f₀) (InternalEdge S f₀) (ZMod 2) :=
    fun f i ↦ A_reidx (Sum.inl f) (Sum.inr i)
  let L : Matrix (InternalEdge S f₀) S.graph.GeomEdge (ZMod 2) :=
    fun i g ↦ A_reidx (Sum.inr i) (Sum.inl g)
  have hA₂₂ : (fun i j : InternalEdge S f₀ ↦ A_reidx (Sum.inr i) (Sum.inr j)) =
      (1 : Matrix (InternalEdge S f₀) (InternalEdge S f₀) (ZMod 2)) := by
    ext i j
    simp only [e, A_reidx, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm, pfaffianMatrix_inr, pfaffianVarEquiv_inr_snd,
      Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : j.1 ≠ i.1 := fun heq ↦ h (Subtype.ext heq.symm)
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
  have hsplit : A_reidx = Matrix.fromBlocks A₁₁ D L 1 := by
    rw [← hA₂₂]
    ext r c
    rcases r with f | i <;> rcases c with g | j <;> rfl
  let P := Matrix.blockUpperShearUnit (-D)
  let Q := Matrix.blockLowerShearUnit L
  refine ⟨P, Q, ?_⟩
  change P.val * A_reidx * Q.val = _
  rw [hsplit, Matrix.coe_blockUpperShearUnit, Matrix.coe_blockLowerShearUnit,
    Matrix.blockUpperShear_def, Matrix.blockLowerShear_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    add_neg_cancel]
  have hQ21 : L + L = 0 := by
    ext i g
    simp [zmod2_add_self]
  have hTL : A₁₁ + -D * L =
      ((puncturedIncidenceMatrix S σ O₀ f₀).map (Int.castRingHom (ZMod 2))).transpose := by
    ext f g
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.map_apply, puncturedIncidenceMatrix_apply, eq_intCast,
      incidenceNumber_cast_zmod2]
    have hA11_val : A₁₁ f g =
        if (e (Sum.inl g)).1.1 = f then (1 : ZMod 2) else 0 := by
      simp only [A₁₁, A_reidx, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.symm_symm, pfaffianMatrix_inl]
      by_cases h : (e (Sum.inl g)).1.1 = f
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    have hD_val : ∀ i : InternalEdge S f₀, D f i =
        if (e (Sum.inr i)).1.1 = f then (1 : ZMod 2) else 0 := fun i ↦ by
      simp only [D, A_reidx, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.symm_symm, pfaffianMatrix_inl]
      by_cases h : (e (Sum.inr i)).1.1 = f
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    have hL_val : ∀ i : InternalEdge S f₀, L i g =
        if g = i.1 then (1 : ZMod 2) else 0 := fun i ↦ by
      simp only [e, L, A_reidx, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.symm_symm, pfaffianMatrix_inr, pfaffianVarEquiv_inl_snd]
    rw [hA11_val]
    by_cases hg : IsInternalEdge S f₀ g
    · let eg : InternalEdge S f₀ := ⟨g, hg⟩
      have hsum : (∑ i : InternalEdge S f₀, -(D f i) * L i g) = D f eg := by
        rw [Finset.sum_eq_single eg]
        · rw [hL_val eg, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, zmod2_neg_eq]
        · intro i _ hne
          have hne' : g ≠ i.1 := fun heq ↦ hne (Subtype.ext heq.symm)
          rw [hL_val i, ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
        · intro h; exact absurd (Finset.mem_univ eg) h
      rw [hsum, hD_val eg]
      let f₁ := (e (Sum.inl g)).1.1
      let f₂ := (e (Sum.inr eg)).1.1
      have hne12 : f₁ ≠ f₂ := (pfaffianVarEquiv_inl_fst_ne_inr_fst hS hdist f₀ eg).symm
      have hmem1 : g ∈ faceGeomEdges S f₁.1 := (e (Sum.inl g)).2
      have hmem2 : g ∈ faceGeomEdges S f₂.1 := (e (Sum.inr eg)).2
      obtain ⟨fa, fb, -, -, -, hall⟩ := internalEdge_two_faces hS hdist hg
      by_cases hf1 : f₁ = f
      · subst hf1
        have hf2 : f₂ ≠ f₁ := hne12.symm
        simp [f₁, f₂, hf2, hmem1]
      · by_cases hf2 : f₂ = f
        · subst hf2
          simp [f₁, f₂, hf1, hmem2]
        · have hnot : g ∉ faceGeomEdges S f.1 := by
            intro hmem
            rcases hall f₁ hmem1 with h1 | h1 <;> rcases hall f₂ hmem2 with h2 | h2
            · exact hne12 (h1.trans h2.symm)
            · rcases hall f hmem with h3 | h3
              · exact hf1 (h1.trans h3.symm)
              · exact hf2 (h2.trans h3.symm)
            · rcases hall f hmem with h3 | h3
              · exact hf2 (h2.trans h3.symm)
              · exact hf1 (h1.trans h3.symm)
            · exact hne12 (h1.trans h2.symm)
          simp [f₁, f₂, hf1, hf2, hnot]
    · have hsum : (∑ i : InternalEdge S f₀, -(D f i) * L i g) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : g ≠ i.1 := fun heq ↦ hg (heq ▸ i.2)
        rw [hL_val i, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      rw [hsum, add_zero]
      have hext : IsExternalEdge S f₀ g := by
        rw [isExternalEdge_iff]
        rw [isInternalEdge_iff] at hg
        exact not_not.mp hg
      obtain ⟨fu, hfu, huniq⟩ := externalEdge_existsUnique_face hS hdist hext
      have he_eq : (e (Sum.inl g)).1.1 = fu := huniq _ (e (Sum.inl g)).2
      rw [he_eq]
      by_cases hfu_eq : fu = f
      · subst hfu_eq
        simp [hfu]
      · have hnot : g ∉ faceGeomEdges S f.1 := fun hmem ↦ hfu_eq (huniq f hmem).symm
        simp [hfu_eq, hnot]
  rw [hTL, hQ21]

/-- Rank of `pfaffianMatrix` over `ZMod 2`: `rk(A) = (p - 1) + l`. -/
theorem rank_pfaffianMatrix (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    {σ : S.Face → Bool} (hσ : IsCoherentOrientation S σ) (f₀ : S.Face)
    [Fintype (PfaffianVar S f₀)] :
    (pfaffianMatrix S f₀).rank =
      Nat.card (PuncturedFace S f₀) + Nat.card (InternalEdge S f₀) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  have _ : Fintype (InternalEdge S f₀) := Fintype.ofFinite _
  have _ : Fintype S.graph.GeomEdge := Fintype.ofFinite _
  obtain ⟨O₀, hO₀⟩ := exists_isOrientation S.graph
  obtain ⟨P, Q, hPQ⟩ := pfaffianMatrix_equiv_fromBlocks hS hdist σ O₀ f₀
  have hP : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit
  have hQ : IsUnit Q.val.det := (Matrix.isUnit_iff_isUnit_det Q.val).mp Q.isUnit
  have hr := congrArg Matrix.rank hPQ
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP,
    Matrix.rank_reindex, Matrix.rank_fromBlocks_zero, Matrix.rank_transpose,
    rank_puncturedIncidenceMatrix S σ O₀ hS hdist hσ hO₀ f₀ (ZMod 2),
    Matrix.rank_one, ← Nat.card_eq_fintype_card (α := InternalEdge S f₀)] at hr
  exact hr

/-- Nullity of `pfaffianMatrix` over `ZMod 2`: `nullity(A) = d - (p - 1)`. -/
theorem finrank_ker_pfaffianMatrix (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S)
    {σ : S.Face → Bool} (hσ : IsCoherentOrientation S σ) (f₀ : S.Face)
    [Fintype (PfaffianVar S f₀)] :
    Module.finrank (ZMod 2) (LinearMap.ker (pfaffianMatrix S f₀).mulVecLin) =
      Nat.card S.graph.GeomEdge - Nat.card (PuncturedFace S f₀) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨O₀, hO₀⟩ := exists_isOrientation S.graph
  have hle := natCard_puncturedFace_le_geomEdge S σ O₀ hS hdist hσ hO₀ f₀
  have hrk := LinearMap.finrank_range_add_finrank_ker (pfaffianMatrix S f₀).mulVecLin
  have hrange : Module.finrank (ZMod 2) (LinearMap.range (pfaffianMatrix S f₀).mulVecLin) =
      (pfaffianMatrix S f₀).rank := rfl
  have hdom : Module.finrank (ZMod 2) (PfaffianVar S f₀ → ZMod 2) =
      Nat.card (PfaffianVar S f₀) := by
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  rw [hrange, hdom, rank_pfaffianMatrix hS hdist hσ f₀, natCard_pfaffianVar_eq hS hdist f₀] at hrk
  omega

/-- Exact count of Pfaffian orientations on `S \ {f₀}` whenever at least one exists:
`|Pfaffian(S \ {f₀})| = 2 ^ (d - (p - 1))`. -/
theorem natCard_pfaffianOrientation_of_nonempty (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {σ : S.Face → Bool} (hσ : IsCoherentOrientation S σ)
    (f₀ : S.Face) (hex : ∃ O : Set S.graph.E, IsPfaffianOrientation S σ f₀ O) :
    Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₀ O} =
      2 ^ (Nat.card S.graph.GeomEdge - Nat.card (PuncturedFace S f₀)) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fintype (PfaffianVar S f₀) := Fintype.ofFinite _
  rw [natCard_pfaffianOrientation_eq_natCard_solution hS hdist hσ f₀]
  obtain ⟨O₀, hO₀⟩ := hex
  let X₀ := pfaffianOrientationEquivSolution hS hdist hσ f₀ ⟨O₀, hO₀⟩
  let eAff : {X : PfaffianVar S f₀ → ZMod 2 // (pfaffianMatrix S f₀).mulVec X = fun _ ↦ 1} ≃
      LinearMap.ker (pfaffianMatrix S f₀).mulVecLin :=
    { toFun := fun X ↦ ⟨X.1 - X₀.1, by
        simp [LinearMap.mem_ker, Matrix.mulVec_sub, X.2, X₀.2]⟩
      invFun := fun Y ↦ ⟨Y.1 + X₀.1, by
        have hY := Y.2
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hY
        simp [Matrix.mulVec_add, hY, X₀.2]⟩
      left_inv := fun X ↦ Subtype.ext (sub_add_cancel X.1 X₀.1)
      right_inv := fun Y ↦ Subtype.ext (add_sub_cancel_right Y.1 X₀.1) }
  rw [Nat.card_congr eAff, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_eq_fintype_card, ZMod.card, finrank_ker_pfaffianMatrix hS hdist hσ f₀]

end BlockReductionAndCounting

end Papers.arxiv_2605_23548
