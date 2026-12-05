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

public import Papers.arxiv_2605_23548.PfaffianMatrix
public import Papers.arxiv_2605_23548.BipartiteMatching
public import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import PaperLib.Combinatorics.SurfaceEmbedding.TorusWitness

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# Main Enumeration Theorems, Errata Counterexamples, and Surface Witnesses

This module proves the headline counting theorem and planar/sphere corollary of
*The number of Pfaffian orientations on punctured polygonally cellulated surfaces*
(`arXiv:2605.23548`), instantiates them on closed 2-cell graph embeddings
(`SimpleGraph.SurfaceEmbedding`), and verifies the two statement-discrepancy witnesses under
standard Lean axioms:

1. **Main enumeration theorem (`\label{main}`, `pfaff.tex:198-201`) and independence
   (`pfaff.tex:207`)**: `card_pfaffianOrientations_eq`,
   `card_pfaffianOrientations_of_isOrientable`, `card_pfaffianOrientations_indep_face`,
   `card_pfaffianOrientations_indep`, and `surfaceEmbedding_card_pfaffianOrientations`.
2. **Sphere / planar corollary (`\label{cor}`, `pfaff.tex:203-205`)**:
   `card_pfaffianOrientations_genus_zero`, `card_pfaffianOrientations_sphere_of_eulerChar_eq_two`,
   and `surfaceEmbedding_sphere_card_pfaffianOrientations`.
3. **Counterexample to literal Observation `\label{deg}`(a) (`pfaff.tex:537`)**:
   `obs_deg_a_counterexample_of_rowBasis` proves that on *every* punctured closed orientable
   cellulated surface, *every* row basis `R` of `[∂(K')]` contains an external edge `v ∈ R` where
   `inDegree_{G_M}(v) = 0 ≠ 1`; `obs_deg_a_counterexample_k4` instantiates this on the
   tetrahedral $K_4$ sphere (`completeGraphFin4SurfaceEmbedding`).
4. **Concrete witnesses and `Example 1` (`pfaff.tex:291-381`, `Figure \ref{torus}`)**:
   `torus3x3Graph` ($C_3 \square C_3$) and `torus3x3Embedding` (`genus = 1`), proving the exact
   Pfaffian matrix dimension `22 × 32` (correcting `14*32` at `pfaff.tex:354`) and `2 ^ 10 = 1024`
   Pfaffian orientations, together with `K_4` (`2 ^ 3 = 8`) and `K_{3,3}` (`2 ^ 7 = 128`).

## Main declarations

* `Papers.«arxiv-2605.23548».card_pfaffianOrientations_eq`,
  `Papers.«arxiv-2605.23548».card_pfaffianOrientations_of_isOrientable`,
  `Papers.«arxiv-2605.23548».card_pfaffianOrientations_indep_face`,
  `Papers.«arxiv-2605.23548».card_pfaffianOrientations_genus_zero`,
  `Papers.«arxiv-2605.23548».card_pfaffianOrientations_sphere_of_eulerChar_eq_two`.
* `Papers.«arxiv-2605.23548».surfaceEmbedding_card_pfaffianOrientations`,
  `Papers.«arxiv-2605.23548».surfaceEmbedding_card_pfaffianOrientations_of_isOrientable`,
  `Papers.«arxiv-2605.23548».surfaceEmbedding_sphere_card_pfaffianOrientations`.
* `Papers.«arxiv-2605.23548».obs_deg_a_counterexample_of_rowBasis`,
  `Papers.«arxiv-2605.23548».obs_deg_a_counterexample_k4`.
* `Papers.«arxiv-2605.23548».torus3x3Graph`, `Papers.«arxiv-2605.23548».torus3x3Embedding`,
  `Papers.«arxiv-2605.23548».torus3x3_pfaffianMatrix_dims`,
  `Papers.«arxiv-2605.23548».torus3x3_card_pfaffianOrientations`,
  `Papers.«arxiv-2605.23548».k4_card_pfaffianOrientations`,
  `Papers.«arxiv-2605.23548».k33_card_pfaffianOrientations`.

## Source correspondence

* Section 1 Theorem `\label{main}` (`pfaff.tex:198-201`) & Section 3.2 proof (`pfaff.tex:589-591`):
  `card_pfaffianOrientations_eq`, `card_pfaffianOrientations_of_isOrientable`.
* Section 1 Corollary `\label{cor}` (`pfaff.tex:203-205`) & `pfaff.tex:593`:
  `card_pfaffianOrientations_genus_zero`, `card_pfaffianOrientations_sphere_of_eulerChar_eq_two`.
* Section 1 independence remark (`pfaff.tex:207`): `card_pfaffianOrientations_indep_face`.
* Section 3.2 Observation `\label{deg}`(a) (`pfaff.tex:537`):
  `obs_deg_a_counterexample_of_rowBasis`, `obs_deg_a_counterexample_k4`.
* Section 3.1 Example 1 & `Figure \ref{torus}` (`pfaff.tex:291-381`): `torus3x3Graph`,
  `torus3x3Embedding`, `torus3x3_pfaffianMatrix_dims`, `torus3x3_card_pfaffianOrientations`.

## Formalization notes

* Observation 1(a) (`pfaff.tex:537`): `\indeg_{G_M}(v) = 1` fails on external edges
  `v ∈ R`, where `\indeg_{G_M}(v) = 0`; moreover, every row basis `R` of `[∂(K')]` contains at
  least one external edge (`obs_deg_a_counterexample_of_rowBasis`, `obs_deg_a_counterexample_k4`).
* Example 1 (`pfaff.tex:354`): the $3 \times 3$ punctured torus Pfaffian matrix has `8` face rows
  and `14` internal-edge rows, so its dimension is `22 × 32`, not `14*32`
  (`torus3x3_pfaffianMatrix_dims`).
-/

public section

universe u v w

namespace Papers.arxiv_2605_23548

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section MainEnumerationTheorems

private lemma natCard_puncturedFace_eq (S : SurfaceModel.{u, v, w}) (f₀ : S.Face) :
    Nat.card (PuncturedFace S f₀) = Nat.card S.Face - 1 := by
  classical
  have _ : Fintype S.Face := Fintype.ofFinite S.Face
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

private lemma natCard_geomEdge_sub_puncturedFace_eq {S : SurfaceModel.{u, v, w}}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) {σ : S.Face → Bool}
    (hσ : IsCoherentOrientation S σ) (f₀ : S.Face) :
    Nat.card S.graph.GeomEdge - Nat.card (PuncturedFace S f₀) =
      Nat.card S.graph.V - 1 + 2 * S.genus := by
  obtain ⟨O₀, hO₀⟩ := exists_isOrientation S.graph
  have hv : 1 ≤ Nat.card S.graph.V := one_le_natCard_vertex S
  have hf : 2 ≤ Nat.card S.Face := two_le_natCard_face hS hdist
  have hp : Nat.card (PuncturedFace S f₀) = Nat.card S.Face - 1 :=
    natCard_puncturedFace_eq S f₀
  have hle : Nat.card (PuncturedFace S f₀) ≤ Nat.card S.graph.GeomEdge :=
    natCard_puncturedFace_le_geomEdge S σ O₀ hS hdist hσ hO₀ f₀
  have hχ₁ : S.eulerChar =
      (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face :=
    PolygonalComplex.eulerChar_def _
  have hχ₂ : S.eulerChar = 2 - 2 * (S.genus : ℤ) :=
    S.eulerChar_eq_two_sub_two_mul_genus hS ((isOrientable_iff_exists_coherent).mpr ⟨σ, hσ⟩)
  omega

/-- Theorem `\label{main}` (`pfaff.tex:198-201`, proof `pfaff.tex:589-591`): on any closed
orientable cellulated surface `S` with distinct face edges, coherent face orientation `σ`, and
punctured face `f₀`, the number of Pfaffian orientations on `S \ {f₀}` is
`2 ^ (|V(S)| - 1 + 2 * genus(S))`. -/
theorem card_pfaffianOrientations_eq {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {σ : S.Face → Bool} (hσ : IsCoherentOrientation S σ)
    (f₀ : S.Face) :
    Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₀ O} =
      2 ^ (Nat.card S.graph.V - 1 + 2 * S.genus) := by
  rw [natCard_pfaffianOrientation_of_nonempty hS hdist hσ f₀
        (exists_pfaffianOrientation hS hdist hσ f₀),
    natCard_geomEdge_sub_puncturedFace_eq hS hdist hσ f₀]

/-- Existential formulation of Theorem `\label{main}` starting from `S.IsOrientable`. -/
theorem card_pfaffianOrientations_of_isOrientable {S : SurfaceModel.{u, v, w}}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) (ho : S.IsOrientable) :
    ∃ σ : S.Face → Bool, IsCoherentOrientation S σ ∧
      ∀ f₀ : S.Face,
        Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₀ O} =
          2 ^ (Nat.card S.graph.V - 1 + 2 * S.genus) := by
  obtain ⟨σ, hσ⟩ := (isOrientable_iff_exists_coherent).mp ho
  exact ⟨σ, hσ, fun f₀ ↦ card_pfaffianOrientations_eq hS hdist hσ f₀⟩

/-- Independence of the punctured face (`pfaff.tex:207`): removing any two faces `f₁, f₂` yields
the same number of Pfaffian orientations. -/
theorem card_pfaffianOrientations_indep_face {S : SurfaceModel.{u, v, w}}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) {σ : S.Face → Bool}
    (hσ : IsCoherentOrientation S σ) (f₁ f₂ : S.Face) :
    Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₁ O} =
      Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₂ O} := by
  rw [card_pfaffianOrientations_eq hS hdist hσ f₁, card_pfaffianOrientations_eq hS hdist hσ f₂]

/-- Independence of both the coherent face orientation and the punctured face. -/
theorem card_pfaffianOrientations_indep {S : SurfaceModel.{u, v, w}}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) {σ₁ σ₂ : S.Face → Bool}
    (hσ₁ : IsCoherentOrientation S σ₁) (hσ₂ : IsCoherentOrientation S σ₂) (f₁ f₂ : S.Face) :
    Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ₁ f₁ O} =
      Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ₂ f₂ O} := by
  rw [card_pfaffianOrientations_eq hS hdist hσ₁ f₁, card_pfaffianOrientations_eq hS hdist hσ₂ f₂]

/-- Corollary `\label{cor}` (`pfaff.tex:203-205`): on a genus-`0` closed orientable cellulated
surface (a cellulated 2-sphere), the number of Pfaffian orientations on `S \ {f₀}` is
`2 ^ (|V(S)| - 1)`. -/
theorem card_pfaffianOrientations_genus_zero {S : SurfaceModel.{u, v, w}}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) {σ : S.Face → Bool}
    (hσ : IsCoherentOrientation S σ) (hg : S.genus = 0) (f₀ : S.Face) :
    Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₀ O} =
      2 ^ (Nat.card S.graph.V - 1) := by
  rw [card_pfaffianOrientations_eq hS hdist hσ f₀, hg, mul_zero, add_zero]

/-- Corollary `\label{cor}` in Euler-characteristic form: any closed cellulated surface with
`S.eulerChar = 2` is automatically orientable of genus `0`, with `2 ^ (|V(S)| - 1)` Pfaffian
orientations on `S \ {f₀}`. -/
theorem card_pfaffianOrientations_sphere_of_eulerChar_eq_two {S : SurfaceModel.{u, v, w}}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) (hχ : S.eulerChar = 2) :
    ∃ σ : S.Face → Bool, IsCoherentOrientation S σ ∧
      ∀ f₀ : S.Face,
        Nat.card {O : Set S.graph.E // IsPfaffianOrientation S σ f₀ O} =
          2 ^ (Nat.card S.graph.V - 1) := by
  have ho : S.IsOrientable := S.isOrientable_of_eulerChar_eq_two hS hχ
  have h2g := S.eulerChar_eq_two_sub_two_mul_genus hS ho
  rw [hχ] at h2g
  have hg : S.genus = 0 := by omega
  obtain ⟨σ, hσ⟩ := (isOrientable_iff_exists_coherent).mp ho
  exact ⟨σ, hσ, fun f₀ ↦ card_pfaffianOrientations_genus_zero hS hdist hσ hg f₀⟩

/-- Theorem `\label{main}` instantiated on a strong closed 2-cell simple-graph surface embedding
`Φ : G.SurfaceEmbedding`. -/
theorem surfaceEmbedding_card_pfaffianOrientations {V : Type u} {G : SimpleGraph V}
    {Φ : G.SurfaceEmbedding.{u, w}} (hstrong : Φ.IsStrong)
    {σ : Φ.Face → Bool} (hσ : IsCoherentOrientation Φ.toSurfaceModel σ) (f₀ : Φ.Face) :
    Nat.card {O : Set G.Dart // IsPfaffianOrientation Φ.toSurfaceModel σ f₀ O} =
      2 ^ (Nat.card V - 1 + 2 * Φ.genus) := by
  rw [Φ.genus_def]
  exact card_pfaffianOrientations_eq Φ.toSurfaceModel_isClosed
    (isStrong_hasDistinctFaceEdges hstrong) hσ f₀

/-- Existential formulation of Theorem `\label{main}` for `SimpleGraph.SurfaceEmbedding`. -/
theorem surfaceEmbedding_card_pfaffianOrientations_of_isOrientable {V : Type u}
    {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}} (hstrong : Φ.IsStrong)
    (ho : Φ.IsOrientable) :
    ∃ σ : Φ.Face → Bool, IsCoherentOrientation Φ.toSurfaceModel σ ∧
      ∀ f₀ : Φ.Face,
        Nat.card {O : Set G.Dart // IsPfaffianOrientation Φ.toSurfaceModel σ f₀ O} =
          2 ^ (Nat.card V - 1 + 2 * Φ.genus) := by
  obtain ⟨σ, hσ⟩ := (isOrientable_iff_exists_coherent).mp (Φ.isOrientable_iff.mp ho)
  exact ⟨σ, hσ, fun f₀ ↦ surfaceEmbedding_card_pfaffianOrientations hstrong hσ f₀⟩

/-- Corollary `\label{cor}` instantiated on a genus-`0` strong closed 2-cell simple-graph surface
embedding `Φ : G.SurfaceEmbedding`. -/
theorem surfaceEmbedding_sphere_card_pfaffianOrientations {V : Type u} {G : SimpleGraph V}
    {Φ : G.SurfaceEmbedding.{u, w}} (hstrong : Φ.IsStrong)
    {σ : Φ.Face → Bool} (hσ : IsCoherentOrientation Φ.toSurfaceModel σ)
    (hg : Φ.genus = 0) (f₀ : Φ.Face) :
    Nat.card {O : Set G.Dart // IsPfaffianOrientation Φ.toSurfaceModel σ f₀ O} =
      2 ^ (Nat.card V - 1) := by
  rw [Φ.genus_def] at hg
  exact card_pfaffianOrientations_genus_zero Φ.toSurfaceModel_isClosed
    (isStrong_hasDistinctFaceEdges hstrong) hσ hg f₀

end MainEnumerationTheorems

section ObservationDegCounterexample

private lemma sum_incidenceNumber_internal_eq_zero {S : SurfaceModel.{u, v, w}}
    (hS : S.IsClosed) (hdist : HasDistinctFaceEdges S) {σ : S.Face → Bool}
    {O₀ : Set S.graph.E} (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀)
    {f₀ : S.Face} {e : S.graph.GeomEdge} (he : IsInternalEdge S f₀ e)
    [Fintype (PuncturedFace S f₀)] :
    (∑ f : PuncturedFace S f₀, incidenceNumber S σ O₀ f.1 e) = 0 := by
  classical
  obtain ⟨f₁, f₂, hne, hf₁, hf₂, hall⟩ := internalEdge_two_faces hS hdist he
  have hneg := incidenceNumber_neg_of_ne hdist hσ hO₀ (Subtype.coe_ne_coe.mpr hne) hf₁ hf₂
  have hpair : ({f₁, f₂} : Finset (PuncturedFace S f₀)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair, Finset.sum_pair hne, hneg, neg_add_cancel]
  intro f _ hnot
  apply incidenceNumber_eq_zero_of_notMem
  intro hmem
  rcases hall f hmem with rfl | rfl
  · exact hnot (Finset.mem_insert_self _ _)
  · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private lemma rowBasis_of_det_ne_zero {S : SurfaceModel.{u, v, w}}
    {σ : S.Face → Bool} {O₀ : Set S.graph.E} {f₀ : S.Face}
    {R : Finset S.graph.GeomEdge} (hRcard : R.card = Nat.card (PuncturedFace S f₀))
    (hdet : ∀ (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀),
      ((puncturedIncidenceMatrix S σ O₀ f₀).submatrix
        (fun i ↦ (eR i).1) (fun j ↦ eF j)).det ≠ 0) :
    LinearIndependent ℚ
        (fun (r : ↥R) (f : PuncturedFace S f₀) ↦
          (puncturedIncidenceMatrix S σ O₀ f₀ r.1 f : ℚ)) ∧
      Submodule.span ℚ
        (Set.range fun (r : ↥R) (f : PuncturedFace S f₀) ↦
          (puncturedIncidenceMatrix S σ O₀ f₀ r.1 f : ℚ)) = ⊤ := by
  classical
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  let eR : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eF : Fin R.card ≃ PuncturedFace S f₀ :=
    (Fintype.equivFinOfCardEq (by rw [hRcard, Nat.card_eq_fintype_card])).symm
  let subZ : Matrix (Fin R.card) (Fin R.card) ℤ :=
    (puncturedIncidenceMatrix S σ O₀ f₀).submatrix (fun i ↦ (eR i).1) (fun j ↦ eF j)
  let subQ : Matrix (Fin R.card) (Fin R.card) ℚ := subZ.map (Int.castRingHom ℚ)
  have hdetQ : subQ.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    have hmap : subQ.det = (subZ.det : ℚ) := by
      simpa [subQ] using (RingHom.map_det (Int.castRingHom ℚ) subZ).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr (hdet eR eF)
  have hli_fin : LinearIndependent ℚ (fun i : Fin R.card ↦ subQ i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hc0
    have hc0' : c ≠ 0 := fun h ↦ hc0 fun i ↦ congrFun h i
    apply hdetQ
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc0', funext fun j ↦ ?_⟩
    have hj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    rw [← hj]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hreidx :
      (fun (r : ↥R) (f : PuncturedFace S f₀) ↦ (puncturedIncidenceMatrix S σ O₀ f₀ r.1 f : ℚ)) =
        (LinearEquiv.funCongrLeft ℚ ℚ eF.symm) ∘ (fun i : Fin R.card ↦ subQ i) ∘ eR.symm := by
    ext r f
    simp [subQ, subZ, eR, eF]
  have hli : LinearIndependent ℚ
      (fun (r : ↥R) (f : PuncturedFace S f₀) ↦
        (puncturedIncidenceMatrix S σ O₀ f₀ r.1 f : ℚ)) := by
    rw [hreidx]
    exact ((hli_fin.map' (LinearEquiv.funCongrLeft ℚ ℚ eF.symm).toLinearMap
      (LinearEquiv.ker _)).comp _ eR.symm.injective)
  refine ⟨hli, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [finrank_span_eq_card hli, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hRcard,
    Nat.card_eq_fintype_card]

/-- Sharp structural obstruction behind the discrepancy in Observation 1(a)
(`pfaff.tex:537`): on *any* closed orientable cellulated surface with distinct face edges, *every*
row basis `R` of `[∂(K')]` contains at least one external edge `v ∈ R`, and for every perfect
matching `M` of `G(K')` that edge satisfies `inDegree_{G_M}(v) = 0 ≠ 1`. -/
theorem obs_deg_a_counterexample_of_rowBasis {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hdist : HasDistinctFaceEdges S) {σ : S.Face → Bool} {O₀ : Set S.graph.E}
    (hσ : IsCoherentOrientation S σ) (hO₀ : S.graph.IsOrientation O₀) (f₀ : S.Face)
    {R : Finset S.graph.GeomEdge} (hRcard : R.card = Nat.card (PuncturedFace S f₀))
    (hdet : ∀ (eR : Fin R.card ≃ ↥R) (eF : Fin R.card ≃ PuncturedFace S f₀),
      ((puncturedIncidenceMatrix S σ O₀ f₀).submatrix
        (fun i ↦ (eR i).1) (fun j ↦ eF j)).det ≠ 0)
    (M : PerfectMatching S f₀ R) [Fintype (PuncturedFace S f₀)] :
    ∃ v : ↥R, IsExternalEdge S f₀ v.1 ∧
      (modifiedDigraph S f₀ R M).inDegree (Sum.inl v) = 0 ∧
      (modifiedDigraph S f₀ R M).inDegree (Sum.inl v) ≠ 1 := by
  classical
  have hex_ext : ∃ v : ↥R, IsExternalEdge S f₀ v.1 := by
    by_contra hno
    push Not at hno
    let eR : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
    let eF : Fin R.card ≃ PuncturedFace S f₀ :=
      (Fintype.equivFinOfCardEq (by rw [hRcard, Nat.card_eq_fintype_card])).symm
    let subZ : Matrix (Fin R.card) (Fin R.card) ℤ :=
      (puncturedIncidenceMatrix S σ O₀ f₀).submatrix (fun i ↦ (eR i).1) (fun j ↦ eF j)
    let subQ : Matrix (Fin R.card) (Fin R.card) ℚ := subZ.map (Int.castRingHom ℚ)
    have _ : Nonempty (PuncturedFace S f₀) := nonempty_puncturedFace hS hdist f₀
    have _ : Nonempty (Fin R.card) := ⟨eF.symm (Classical.arbitrary _)⟩
    have hmul : subQ.mulVec (fun _ ↦ 1) = 0 := funext fun i ↦ by
      have hnot_ext : (eR i).1 ∉ faceGeomEdges S f₀ := fun hm ↦
        hno (eR i) (isExternalEdge_iff.mpr hm)
      have hint : IsInternalEdge S f₀ (eR i).1 := isInternalEdge_iff.mpr hnot_ext
      have hsumZ := sum_incidenceNumber_internal_eq_zero hS hdist hσ hO₀ hint
      have hsumQ : (∑ j : Fin R.card, subQ i j) = 0 := by
        simp only [subQ, subZ, Matrix.map_apply, Matrix.submatrix_apply,
          puncturedIncidenceMatrix_apply, eq_intCast]
        rw [Fintype.sum_equiv eF _ (fun f ↦ (incidenceNumber S σ O₀ f.1 (eR i).1 : ℚ))
          (fun _ ↦ rfl), ← Int.cast_sum, hsumZ, Int.cast_zero]
      simpa [Matrix.mulVec, dotProduct] using hsumQ
    have hne0 : (fun _ : Fin R.card ↦ (1 : ℚ)) ≠ 0 := fun h ↦ by
      have h1 := congrFun h (Classical.arbitrary _)
      simp at h1
    have hdet0 : subQ.det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ ↦ 1, hne0, hmul⟩
    have hmap : subQ.det = (subZ.det : ℚ) := by
      simpa [subQ] using (RingHom.map_det (Int.castRingHom ℚ) subZ).symm
    rw [hmap, Int.cast_eq_zero] at hdet0
    exact hdet eR eF hdet0
  obtain ⟨v, hv⟩ := hex_ext
  have h0 : (modifiedDigraph S f₀ R M).inDegree (Sum.inl v) = 0 :=
    modifiedDigraph_inDegree_inl_of_external hS hdist M hv
  exact ⟨v, hv, h0, by omega⟩

/-- Counterexample to literal Observation 1(a) (`pfaff.tex:537`) on the
tetrahedral $K_4$ sphere (`completeGraphFin4SurfaceEmbedding`): under all standing hypotheses
(closed, distinct face edges, coherent `σ`, orientation `O₀`, row basis `R` of `[∂(K')]` over `ℚ`
with nonsingular submatrix `∂_R`, and perfect matching `M`), there exists `v ∈ R` with
`inDegree_{G_M}(v) = 0 ≠ 1`. -/
theorem obs_deg_a_counterexample_k4 :
    ∃ (σ : SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel.Face → Bool)
      (O₀ : Set SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel.graph.E)
      (f₀ : SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel.Face)
      (R : Finset SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel.graph.GeomEdge)
      (M : PerfectMatching SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel f₀ R),
      SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel.IsClosed ∧
        HasDistinctFaceEdges SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel ∧
        IsCoherentOrientation SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel σ ∧
        SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel.graph.IsOrientation O₀ ∧
        LinearIndependent ℚ
          (fun (r : ↥R)
            (f : PuncturedFace SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel f₀) ↦
            (puncturedIncidenceMatrix SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel
              σ O₀ f₀ r.1 f : ℚ)) ∧
        Submodule.span ℚ
          (Set.range fun (r : ↥R)
            (f : PuncturedFace SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel f₀) ↦
            (puncturedIncidenceMatrix SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel
              σ O₀ f₀ r.1 f : ℚ)) = ⊤ ∧
        R.card = Nat.card
          (PuncturedFace SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel f₀) ∧
        (∀ (eR : Fin R.card ≃ ↥R)
          (eF : Fin R.card ≃
            PuncturedFace SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel f₀),
          ((puncturedIncidenceMatrix SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel
            σ O₀ f₀).submatrix (fun i ↦ (eR i).1) (fun j ↦ eF j)).det ≠ 0) ∧
        ∀ [Fintype (PuncturedFace SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel f₀)],
          ∃ v : ↥R,
            (modifiedDigraph SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel
              f₀ R M).inDegree (Sum.inl v) = 0 ∧
            (modifiedDigraph SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel
              f₀ R M).inDegree (Sum.inl v) ≠ 1 := by
  classical
  let S := SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel
  have hS : S.IsClosed :=
    SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel_isClosed
  have hdist : HasDistinctFaceEdges S :=
    isStrong_hasDistinctFaceEdges SimpleGraph.isStrong_completeGraphFin4SurfaceEmbedding
  obtain ⟨σ, hσ⟩ := (isOrientable_iff_exists_coherent).mp
    (SimpleGraph.completeGraphFin4SurfaceEmbedding.isOrientable_iff.mp
      SimpleGraph.isOrientable_completeGraphFin4SurfaceEmbedding)
  obtain ⟨O₀, hO₀⟩ := exists_isOrientation S.graph
  obtain ⟨d⟩ := (inferInstance : Nonempty S.graph.E)
  obtain ⟨c, -⟩ := S.exists_outgoing_eq d
  let f₀ : S.Face := c.1
  obtain ⟨R, hRcard, hdet⟩ := exists_rowBasis_puncturedIncidenceMatrix S σ O₀ hS hdist hσ hO₀ f₀
  have _ : Fintype (PuncturedFace S f₀) := Fintype.ofFinite _
  let eR : Fin R.card ≃ ↥R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let eF : Fin R.card ≃ PuncturedFace S f₀ :=
    (Fintype.equivFinOfCardEq (by rw [hRcard, Nat.card_eq_fintype_card])).symm
  obtain ⟨M⟩ := nonempty_perfectMatching S σ O₀ f₀ R eR eF (hdet eR eF)
  obtain ⟨hli, hsp⟩ := rowBasis_of_det_ne_zero hRcard hdet
  refine ⟨σ, O₀, f₀, R, M, hS, hdist, hσ, hO₀, hli, hsp, hRcard, hdet, ?_⟩
  intro _
  obtain ⟨v, _, h0, hne⟩ := obs_deg_a_counterexample_of_rowBasis hS hdist hσ hO₀ f₀ hRcard hdet M
  exact ⟨v, h0, hne⟩

end ObservationDegCounterexample

section ConcreteWitnesses

/-- The $3 \times 3$ toroidal grid graph $C_3 \square C_3$ on `Fin 3 × Fin 3`, matching the
1-skeleton of `Figure \ref{torus}` (`pfaff.tex:294-351`). -/
def torus3x3Graph : SimpleGraph (Fin 3 × Fin 3) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ u.1 ≠ v.1)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ .inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 rfl) (fun h1 ↦ h1.2 rfl)⟩

instance : DecidableRel torus3x3Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ u.1 ≠ v.1)))

@[simp, grind =]
theorem torus3x3Graph_adj_iff (u v : Fin 3 × Fin 3) :
    torus3x3Graph.Adj u v ↔ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ u.1 ≠ v.1) :=
  Iff.rfl

private lemma fin3_ne_add_one (x : Fin 3) : x ≠ x + 1 := by
  fin_cases x <;> decide

private lemma fin3_ne_add_two (x : Fin 3) : x ≠ x + 2 := by
  fin_cases x <;> decide

private lemma fin3_ne_add_one_add_one (x : Fin 3) : x ≠ x + 1 + 1 := by
  fin_cases x <;> decide

private lemma fin3_add_two_add_one (x : Fin 3) : x + 2 + 1 = x := by
  fin_cases x <;> rfl

private lemma fin3_add_one_add_two (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> rfl

private lemma fin3_eq_add_two_of_eq_add_one {a b : Fin 3} (h : b = a + 1) : a = b + 2 := by
  fin_cases a <;> fin_cases b <;> first | rfl | cases h

private lemma fin3_ne_cases {x y : Fin 3} (h : x ≠ y) : y = x + 1 ∨ x = y + 1 := by
  fin_cases x <;> fin_cases y <;> first | exact (h rfl).elim | exact .inl rfl | exact .inr rfl

private def t3MkD (a b : Fin 3 × Fin 3) (h : torus3x3Graph.Adj a b) : torus3x3Graph.Dart :=
  ⟨(a, b), h⟩

private def t3SideFn : Fin 3 × Fin 3 → Fin 4 → torus3x3Graph.Dart
  | (a, b), 0 => t3MkD (a, b) (a + 1, b) (Or.inr ⟨rfl, fin3_ne_add_one a⟩)
  | (a, b), 1 => t3MkD (a + 1, b) (a + 1, b + 1) (Or.inl ⟨rfl, fin3_ne_add_one b⟩)
  | (a, b), 2 => t3MkD (a + 1, b + 1) (a, b + 1) (Or.inr ⟨rfl, (fin3_ne_add_one a).symm⟩)
  | (a, b), 3 => t3MkD (a, b + 1) (a, b) (Or.inl ⟨rfl, (fin3_ne_add_one b).symm⟩)

private def t3Complex : PolygonalComplex.{0, 0, 0} where
  graph := torus3x3Graph.toSerreGraph
  Face := Fin 3 × Fin 3
  sides := fun _ ↦ 4
  sides_pos := fun _ ↦ by decide
  side := t3SideFn
  tgt_side := fun f k ↦ by
    rcases f with ⟨a, b⟩
    fin_cases k <;> rfl

private lemma t3Complex_bijective_outgoing : Function.Bijective t3Complex.outgoing := by
  let mk (a b : Fin 3) (k : Fin 4) : t3Complex.Corner := ⟨(a, b), k⟩
  let inv (d : torus3x3Graph.Dart) : t3Complex.Corner :=
    if d.fst.2 = d.snd.2 then
      if d.snd.1 = d.fst.1 + 1 then mk d.fst.1 d.fst.2 0
      else mk d.snd.1 (d.snd.2 + 2) 2
    else
      if d.snd.2 = d.fst.2 + 1 then mk (d.fst.1 + 2) d.fst.2 1
      else mk d.snd.1 d.snd.2 3
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, k⟩
    rw [t3Complex.outgoing_def]
    fin_cases k
    · change inv (t3SideFn (a, b) 0) = mk a b 0
      simp only [Fin.isValue, t3SideFn, t3MkD, ↓reduceIte, inv]
    · change inv (t3SideFn (a, b) 1) = mk a b 1
      simp only [Fin.isValue, t3SideFn, t3MkD, left_eq_add, one_ne_zero, ↓reduceIte, inv]
      rw [fin3_add_one_add_two]
    · change inv (t3SideFn (a, b) 2) = mk a b 2
      simp only [Fin.isValue, t3SideFn, t3MkD, ↓reduceIte, fin3_ne_add_one_add_one, inv]
      rw [fin3_add_one_add_two]
    · change inv (t3SideFn (a, b) 3) = mk a b 3
      simp [inv, t3SideFn, t3MkD, mk, (fin3_ne_add_one b).symm, fin3_ne_add_one_add_one]
  · rintro ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩, hadj⟩
    rw [t3Complex.outgoing_def]
    rcases (torus3x3Graph_adj_iff (u₁, u₂) (v₁, v₂)).mp hadj with ⟨hu₁, hu₂⟩ | ⟨hu₂, hu₁⟩
    · dsimp only at hu₁ hu₂; subst hu₁
      rcases fin3_ne_cases hu₂ with h | h
      · subst h
        simp only [t3Complex, Fin.isValue, left_eq_add, one_ne_zero, ↓reduceIte, t3SideFn, t3MkD,
          fin3_add_two_add_one, inv, mk]
      · subst h
        simp only [t3Complex, Fin.isValue, (fin3_ne_add_one v₂).symm, fin3_ne_add_one_add_one,
          ↓reduceIte, t3SideFn, t3MkD, inv, mk]
    · dsimp only at hu₂ hu₁; subst hu₂
      rcases fin3_ne_cases hu₁ with h | h
      · subst h
        simp only [t3Complex, Fin.isValue, ↓reduceIte, t3SideFn, t3MkD, inv, mk]
      · subst h
        simp only [t3Complex, Fin.isValue, fin3_ne_add_one_add_one, ↓reduceIte, t3SideFn, t3MkD,
          fin3_add_two_add_one, inv, mk]

private lemma t3SideFn_injective {f₁ f₂ : Fin 3 × Fin 3} {k₁ k₂ : Fin 4}
    (h : t3SideFn f₁ k₁ = t3SideFn f₂ k₂) : f₁ = f₂ ∧ k₁ = k₂ := by
  have hc : (⟨f₁, k₁⟩ : t3Complex.Corner) = ⟨f₂, k₂⟩ :=
    t3Complex_bijective_outgoing.1
      (by rw [t3Complex.outgoing_def, t3Complex.outgoing_def]; exact h)
  have hf : f₁ = f₂ := congrArg Sigma.fst hc
  subst hf
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj_iff.mp hc).2⟩

/-- The orientable strong closed 2-cell toroidal embedding of `torus3x3Graph` ($C_3 \square C_3$)
with 9 quadrilateral faces (`Figure \ref{torus}`, `pfaff.tex:294-351`). -/
def torus3x3Embedding : torus3x3Graph.SurfaceEmbedding.{0, 0} :=
  have hfinFace : Finite t3Complex.Face := inferInstanceAs (Finite (Fin 3 × Fin 3))
  have hsc : ∀ d : t3Complex.graph.E, t3Complex.sideCount d = 1 := fun d ↦ by
    rw [t3Complex.sideCount_def]
    obtain ⟨c, hc⟩ := t3Complex_bijective_outgoing.2 d
    have _ : Unique {x : t3Complex.Corner // t3Complex.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (t3Complex_bijective_outgoing.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  have hlink : ∀ v : t3Complex.graph.V, t3Complex.HasSurfaceLink v := fun v ↦ by
    have _ : Finite t3Complex.Corner := inferInstance
    rw [t3Complex.hasSurfaceLink_iff]
    refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
      rw [t3Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc]⟩
    let vf : Fin 3 × Fin 3 := v
    change (t3Complex.vertexLink vf).Connected
    rcases vf with ⟨x, y⟩
    have step {a b : (t3Complex.vertexLink (x, y)).V} (f : Fin 3 × Fin 3) (k : Fin 4)
        (hc : (t3Complex.side f k).fst = (x, y)) (ha : a.1 = t3Complex.side f k)
        (hb : b.1 = (t3Complex.side f ((finRotate 4).symm k)).symm) :
        Nonempty ((t3Complex.vertexLink (x, y)).Path a b) :=
      t3Complex.nonempty_vertexLink_path
        ⟨(⟨f, k⟩ : t3Complex.Corner), (t3Complex.src_outgoing ⟨f, k⟩).symm.trans
          ((congrArg t3Complex.graph.src (t3Complex.outgoing_def ⟨f, k⟩)).trans hc)⟩
        (ha.trans (t3Complex.outgoing_def ⟨f, k⟩).symm)
        (hb.trans (congrArg t3Complex.graph.rev (t3Complex.incoming_def ⟨f, k⟩).symm))
    let d₀ : (t3Complex.vertexLink (x, y)).V :=
      ⟨t3MkD (x, y) (x + 1, y) (Or.inr ⟨rfl, fin3_ne_add_one x⟩), rfl⟩
    let d₁ : (t3Complex.vertexLink (x, y)).V :=
      ⟨t3MkD (x, y) (x, y + 1) (Or.inl ⟨rfl, fin3_ne_add_one y⟩), rfl⟩
    let d₂ : (t3Complex.vertexLink (x, y)).V :=
      ⟨t3MkD (x, y) (x + 2, y) (Or.inr ⟨rfl, fin3_ne_add_two x⟩), rfl⟩
    let d₃ : (t3Complex.vertexLink (x, y)).V :=
      ⟨t3MkD (x, y) (x, y + 2) (Or.inl ⟨rfl, fin3_ne_add_two y⟩), rfl⟩
    have p01 : Nonempty ((t3Complex.vertexLink (x, y)).Path d₀ d₁) :=
      step (x, y) 0 rfl rfl rfl
    have p12 : Nonempty ((t3Complex.vertexLink (x, y)).Path d₁ d₂) := by
      refine step (x + 2, y) 1 ?_ ?_ ?_
      · change (x + 2 + 1, y) = (x, y); simp [fin3_add_two_add_one]
      · refine SimpleGraph.Dart.ext _ _ ?_
        simp [d₁, t3Complex, t3SideFn, t3MkD, fin3_add_two_add_one]
      · refine SimpleGraph.Dart.ext _ _ ?_
        simp [d₂, t3Complex, t3SideFn, t3MkD, fin3_add_two_add_one]
    have p23 : Nonempty ((t3Complex.vertexLink (x, y)).Path d₂ d₃) := by
      refine step (x + 2, y + 2) 2 ?_ ?_ ?_
      · change (x + 2 + 1, y + 2 + 1) = (x, y); simp [fin3_add_two_add_one]
      · refine SimpleGraph.Dart.ext _ _ ?_
        simp [d₂, t3Complex, t3SideFn, t3MkD, fin3_add_two_add_one]
      · refine SimpleGraph.Dart.ext _ _ ?_
        simp [d₃, t3Complex, t3SideFn, t3MkD, fin3_add_two_add_one]
    refine ((t3Complex.vertexLink (x, y)).connected_iff).2 ⟨⟨d₀⟩,
      (t3Complex.vertexLink (x, y)).preconnected_of_forall_nonempty_path d₀ fun w ↦ ?_⟩
    rcases w with ⟨⟨⟨u, z⟩, hadj⟩, hu⟩
    have hux : u = (x, y) := hu
    subst hux
    rcases (torus3x3Graph_adj_iff (x, y) z).mp hadj with ⟨hz₁, hz₂⟩ | ⟨hz₂, hz₁⟩
    · dsimp only at hz₁ hz₂
      rcases fin3_ne_cases hz₂ with h | h
      · have hw : (⟨⟨⟨(x, y), z⟩, hadj⟩, hu⟩ : (t3Complex.vertexLink (x, y)).V) = d₁ :=
          Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext hz₁.symm h)))
        exact hw ▸ p01
      · have hz₂' : z.2 = y + 2 := fin3_eq_add_two_of_eq_add_one h
        have hw : (⟨⟨⟨(x, y), z⟩, hadj⟩, hu⟩ : (t3Complex.vertexLink (x, y)).V) = d₃ :=
          Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext hz₁.symm hz₂')))
        exact hw ▸ ⟨(p01.some.comp p12.some).comp p23.some⟩
    · dsimp only at hz₂ hz₁
      rcases fin3_ne_cases hz₁ with h | h
      · have hw : (⟨⟨⟨(x, y), z⟩, hadj⟩, hu⟩ : (t3Complex.vertexLink (x, y)).V) = d₀ :=
          Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext h hz₂.symm)))
        rw [hw]
        exact ⟨@Quiver.Path.nil _ (t3Complex.vertexLink (x, y)).toQuiver d₀⟩
      · have hz₁' : z.1 = x + 2 := fin3_eq_add_two_of_eq_add_one h
        have hw : (⟨⟨⟨(x, y), z⟩, hadj⟩, hu⟩ : (t3Complex.vertexLink (x, y)).V) = d₂ :=
          Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Prod.ext hz₁' hz₂.symm)))
        exact hw ▸ ⟨p01.some.comp p12.some⟩
  { Face := Fin 3 × Fin 3
    sides := fun _ ↦ 4
    sides_pos := fun _ ↦ by decide
    side := t3SideFn
    tgt_side := t3Complex.tgt_side
    connected := by
      let Γ := torus3x3Graph.toSerreGraph
      let _ : Quiver Γ.V := Γ.toQuiver
      refine Γ.connected_iff.mpr ⟨⟨(0, 0)⟩,
        Γ.preconnected_of_forall_nonempty_path (0, 0) fun ⟨x, y⟩ ↦ ?_⟩
      by_cases hx : (0 : Fin 3) = x <;> by_cases hy : (0 : Fin 3) = y
      · subst hx hy; exact ⟨.nil⟩
      · subst hx; exact ⟨(Γ.dart (t3MkD (0, 0) (0, y) (Or.inl ⟨rfl, hy⟩))).toPath⟩
      · subst hy; exact ⟨(Γ.dart (t3MkD (0, 0) (x, 0) (Or.inr ⟨rfl, hx⟩))).toPath⟩
      · exact ⟨(Γ.dart (t3MkD (0, 0) (x, 0) (Or.inr ⟨rfl, hx⟩))).toPath.comp
          (Γ.dart (t3MkD (x, 0) (x, y) (Or.inl ⟨rfl, hy⟩))).toPath⟩
    hasSurfaceLink := hlink
    isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ by
      have _ : Finite t3Complex.Corner := inferInstance
      let e' : t3Complex.graph.E := e
      change t3Complex.linkDegree e' = 2
      rw [t3Complex.linkDegree_eq_sideCount_rev_add_sideCount, hsc, hsc] }

/-- All faces of `torus3x3Embedding` are quadrilaterals (`sides = 4`). -/
@[simp, grind =]
theorem sides_torus3x3Embedding (f : torus3x3Embedding.Face) :
    torus3x3Embedding.sides f = 4 :=
  (rfl)

/-- `torus3x3Embedding` is orientable (`σ := fun _ ↦ true`). -/
theorem isOrientable_torus3x3Embedding : torus3x3Embedding.IsOrientable := by
  rw [SimpleGraph.SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  refine ⟨fun _ ↦ true,
    fun ⟨(f₁ : Fin 3 × Fin 3), (k₁ : Fin 4)⟩ ⟨(f₂ : Fin 3 × Fin 3), (k₂ : Fin 4)⟩ hne hgeom ↦ ?_⟩
  rw [orientedSide_of_eq_true _ rfl, orientedSide_of_eq_true _ rfl]
  rw [SerreGraph.toGeomEdge_eq_toGeomEdge_iff] at hgeom
  rcases hgeom with heq | hrev
  · rw [torus3x3Embedding.toSurfaceModel.outgoing_def,
      torus3x3Embedding.toSurfaceModel.outgoing_def] at heq
    obtain ⟨rfl, rfl⟩ := t3SideFn_injective (heq : t3SideFn f₂ k₂ = t3SideFn f₁ k₁)
    exact (hne rfl).elim
  · exact hrev

/-- `torus3x3Embedding` is strong (every face is a 4-cycle). -/
theorem isStrong_torus3x3Embedding : torus3x3Embedding.IsStrong := by
  rw [SimpleGraph.SurfaceEmbedding.isStrong_iff]
  rintro ⟨a, b⟩
  refine ⟨by change 3 ≤ 4; decide, fun (i j : Fin 4) hij ↦ ?_⟩
  have h : (t3SideFn (a, b) i).fst = (t3SideFn (a, b) j).fst := hij
  fin_cases i <;> fin_cases j <;> simp only [t3SideFn, t3MkD] at h
  · rfl
  · exact absurd (congrArg Prod.fst h) (fin3_ne_add_one a)
  · exact absurd (congrArg Prod.fst h) (fin3_ne_add_one a)
  · exact absurd (congrArg Prod.snd h) (fin3_ne_add_one b)
  · exact absurd (congrArg Prod.fst h).symm (fin3_ne_add_one a)
  · rfl
  · exact absurd (congrArg Prod.snd h) (fin3_ne_add_one b)
  · exact absurd (congrArg Prod.fst h).symm (fin3_ne_add_one a)
  · exact absurd (congrArg Prod.fst h).symm (fin3_ne_add_one a)
  · exact absurd (congrArg Prod.snd h).symm (fin3_ne_add_one b)
  · rfl
  · exact absurd (congrArg Prod.fst h).symm (fin3_ne_add_one a)
  · exact absurd (congrArg Prod.snd h).symm (fin3_ne_add_one b)
  · exact absurd (congrArg Prod.fst h) (fin3_ne_add_one a)
  · exact absurd (congrArg Prod.fst h) (fin3_ne_add_one a)
  · rfl

/-- `torus3x3Embedding` has Euler characteristic `0`. -/
@[simp, grind =]
theorem eulerChar_torus3x3Embedding : torus3x3Embedding.eulerChar = 0 := by
  rw [SimpleGraph.SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
  have hsum := torus3x3Embedding.sum_sides_eq_two_mul_edgeCard
  have hV : Nat.card torus3x3Graph.toSerreGraph.V = 9 := by
    change Nat.card (Fin 3 × Fin 3) = 9
    rw [Nat.card_prod, Nat.card_fin]
  have hF : Nat.card torus3x3Embedding.Face = 9 := by
    change Nat.card (Fin 3 × Fin 3) = 9
    rw [Nat.card_prod, Nat.card_fin]
  have hE : Nat.card torus3x3Graph.toSerreGraph.GeomEdge = 18 := by
    rw [SimpleGraph.SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet]
    have h36 : (∑ᶠ f : torus3x3Embedding.Face, torus3x3Embedding.sides f) = 36 := by
      change (∑ᶠ _f : Fin 3 × Fin 3, 4) = 36
      rw [finsum_eq_sum_of_fintype]; decide
    omega
  change (Nat.card torus3x3Graph.toSerreGraph.V : ℤ) -
    Nat.card torus3x3Graph.toSerreGraph.GeomEdge + Nat.card torus3x3Embedding.Face = 0
  rw [hV, hE, hF]; decide

/-- `torus3x3Embedding` has genus `1`. -/
@[simp, grind =]
theorem genus_torus3x3Embedding : torus3x3Embedding.genus = 1 := by
  have h := torus3x3Embedding.eulerChar_eq_two_sub_two_mul_genus isOrientable_torus3x3Embedding
  rw [eulerChar_torus3x3Embedding] at h
  omega

/-- Dimension audit for `Example 1` (`pfaff.tex:354`): on the punctured $3 \times 3$ torus
`torus3x3Embedding \ {f₀}`, there are `8` face equations and `14` internal-edge equations, so the
Pfaffian matrix has `22` rows (`≠ 14`) and `32` columns (`22 × 32`, not `14*32`). -/
theorem torus3x3_pfaffianMatrix_dims (f₀ : torus3x3Embedding.Face) :
    Nat.card (PuncturedFace torus3x3Embedding.toSurfaceModel f₀) = 8 ∧
      Nat.card (InternalEdge torus3x3Embedding.toSurfaceModel f₀) = 14 ∧
      Nat.card (PuncturedFace torus3x3Embedding.toSurfaceModel f₀ ⊕
        InternalEdge torus3x3Embedding.toSurfaceModel f₀) = 22 ∧
      Nat.card (PuncturedFace torus3x3Embedding.toSurfaceModel f₀ ⊕
        InternalEdge torus3x3Embedding.toSurfaceModel f₀) ≠ 14 ∧
      Nat.card (PfaffianVar torus3x3Embedding.toSurfaceModel f₀) = 32 := by
  classical
  have hS : torus3x3Embedding.toSurfaceModel.IsClosed := torus3x3Embedding.toSurfaceModel_isClosed
  have hdist : HasDistinctFaceEdges torus3x3Embedding.toSurfaceModel :=
    isStrong_hasDistinctFaceEdges isStrong_torus3x3Embedding
  have hPF : Nat.card (PuncturedFace torus3x3Embedding.toSurfaceModel f₀) = 8 := by
    rw [natCard_puncturedFace_eq torus3x3Embedding.toSurfaceModel f₀]
    change Nat.card (Fin 3 × Fin 3) - 1 = 8
    rw [Nat.card_prod, Nat.card_fin]
  have hExt : Nat.card (ExternalEdge torus3x3Embedding.toSurfaceModel f₀) = 4 := by
    have hinj : Function.Injective fun i : Fin (torus3x3Embedding.sides f₀) ↦
        torus3x3Embedding.toSurfaceModel.graph.toGeomEdge (torus3x3Embedding.side f₀ i) :=
      (hasDistinctFaceEdges_iff_forall_injective.mp hdist) f₀
    let hex (e : ExternalEdge torus3x3Embedding.toSurfaceModel f₀) :
        ∃ i : Fin (torus3x3Embedding.sides f₀),
          torus3x3Embedding.toSurfaceModel.graph.toGeomEdge
            (torus3x3Embedding.toSurfaceModel.side f₀ i) = e.1 :=
      mem_faceGeomEdges_iff.mp (isExternalEdge_iff.mp e.2)
    let eqv : Fin (torus3x3Embedding.sides f₀) ≃
        ExternalEdge torus3x3Embedding.toSurfaceModel f₀ :=
      { toFun := fun i ↦
          ⟨torus3x3Embedding.toSurfaceModel.graph.toGeomEdge (torus3x3Embedding.side f₀ i),
            isExternalEdge_iff.mpr (mem_faceGeomEdges_iff.mpr ⟨i, rfl⟩)⟩
        invFun := fun e ↦ (hex e).choose
        left_inv := fun i ↦ hinj (hex _).choose_spec
        right_inv := fun e ↦ Subtype.ext (hex e).choose_spec }
    rw [← Nat.card_congr eqv, Nat.card_fin]
    rfl
  have hGE : Nat.card torus3x3Embedding.toSurfaceModel.graph.GeomEdge = 18 := by
    have hsum := torus3x3Embedding.sum_sides_eq_two_mul_edgeCard
    change Nat.card torus3x3Graph.toSerreGraph.GeomEdge = 18
    rw [SimpleGraph.SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet]
    have h36 : (∑ᶠ f : torus3x3Embedding.Face, torus3x3Embedding.sides f) = 36 := by
      change (∑ᶠ _f : Fin 3 × Fin 3, 4) = 36
      rw [finsum_eq_sum_of_fintype]; decide
    omega
  have hIntExt : Nat.card (InternalEdge torus3x3Embedding.toSurfaceModel f₀ ⊕
      ExternalEdge torus3x3Embedding.toSurfaceModel f₀) =
      Nat.card torus3x3Embedding.toSurfaceModel.graph.GeomEdge := by
    refine Nat.card_congr
      { toFun := fun x ↦ x.elim Subtype.val Subtype.val
        invFun := fun e ↦
          if h : e ∈ faceGeomEdges torus3x3Embedding.toSurfaceModel f₀ then
            .inr ⟨e, isExternalEdge_iff.mpr h⟩
          else .inl ⟨e, isInternalEdge_iff.mpr h⟩
        left_inv := fun x ↦ by
          cases x with
          | inl e =>
            have hn := isInternalEdge_iff.mp e.2
            simp [hn]
          | inr e =>
            have hy := isExternalEdge_iff.mp e.2
            simp [hy]
        right_inv := fun e ↦ by
          by_cases h : e ∈ faceGeomEdges torus3x3Embedding.toSurfaceModel f₀ <;> simp [h] }
  have hInt : Nat.card (InternalEdge torus3x3Embedding.toSurfaceModel f₀) = 14 := by
    rw [Nat.card_sum] at hIntExt
    omega
  have hVar : Nat.card (PfaffianVar torus3x3Embedding.toSurfaceModel f₀) = 32 := by
    rw [natCard_pfaffianVar_eq hS hdist f₀, hGE, hInt]
  have _ : Finite (PuncturedFace torus3x3Embedding.toSurfaceModel f₀) := inferInstance
  have _ : Finite (InternalEdge torus3x3Embedding.toSurfaceModel f₀) := inferInstance
  have hRow : Nat.card (PuncturedFace torus3x3Embedding.toSurfaceModel f₀ ⊕
      InternalEdge torus3x3Embedding.toSurfaceModel f₀) = 22 := by
    rw [Nat.card_sum, hPF, hInt]
  have hRowNe : Nat.card (PuncturedFace torus3x3Embedding.toSurfaceModel f₀ ⊕
      InternalEdge torus3x3Embedding.toSurfaceModel f₀) ≠ 14 := by
    rw [hRow]; decide
  exact ⟨hPF, hInt, hRow, hRowNe, hVar⟩

/-- On the punctured $3 \times 3$ torus `torus3x3Embedding \ {f₀}` (`Example 1`,
`pfaff.tex:291-381`), the number of Pfaffian orientations is `2 ^ 10 = 1024`. -/
theorem torus3x3_card_pfaffianOrientations :
    ∃ σ : torus3x3Embedding.Face → Bool,
      IsCoherentOrientation torus3x3Embedding.toSurfaceModel σ ∧
      ∀ f₀ : torus3x3Embedding.Face,
        Nat.card {O : Set torus3x3Graph.Dart //
          IsPfaffianOrientation torus3x3Embedding.toSurfaceModel σ f₀ O} = 2 ^ 10 := by
  obtain ⟨σ, hσ, h⟩ := surfaceEmbedding_card_pfaffianOrientations_of_isOrientable
    isStrong_torus3x3Embedding isOrientable_torus3x3Embedding
  refine ⟨σ, hσ, fun f₀ ↦ ?_⟩
  rw [h f₀, genus_torus3x3Embedding]
  have hV : Nat.card (Fin 3 × Fin 3) = 9 := by rw [Nat.card_prod, Nat.card_fin]
  rw [hV]

/-- On the punctured tetrahedral $K_4$ sphere (`completeGraphFin4SurfaceEmbedding`), the number of
Pfaffian orientations is `2 ^ 3 = 8`. -/
theorem k4_card_pfaffianOrientations :
    ∃ σ : SimpleGraph.completeGraphFin4SurfaceEmbedding.Face → Bool,
      IsCoherentOrientation SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel σ ∧
      ∀ f₀ : SimpleGraph.completeGraphFin4SurfaceEmbedding.Face,
        Nat.card {O : Set (⊤ : SimpleGraph (Fin 4)).Dart //
          IsPfaffianOrientation
            SimpleGraph.completeGraphFin4SurfaceEmbedding.toSurfaceModel σ f₀ O} = 2 ^ 3 := by
  obtain ⟨σ, hσ, h⟩ := surfaceEmbedding_card_pfaffianOrientations_of_isOrientable
    SimpleGraph.isStrong_completeGraphFin4SurfaceEmbedding
    SimpleGraph.isOrientable_completeGraphFin4SurfaceEmbedding
  refine ⟨σ, hσ, fun f₀ ↦ ?_⟩
  rw [h f₀, SimpleGraph.genus_completeGraphFin4SurfaceEmbedding, Nat.card_fin 4]

/-- On the punctured toroidal embedding of $K_{3,3}$ (`k33TorusEmbedding`), the number of Pfaffian
orientations is `2 ^ 7 = 128`. -/
theorem k33_card_pfaffianOrientations :
    ∃ σ : SimpleGraph.k33TorusEmbedding.Face → Bool,
      IsCoherentOrientation SimpleGraph.k33TorusEmbedding.toSurfaceModel σ ∧
      ∀ f₀ : SimpleGraph.k33TorusEmbedding.Face,
        Nat.card {O : Set SimpleGraph.k33Graph.Dart //
          IsPfaffianOrientation SimpleGraph.k33TorusEmbedding.toSurfaceModel σ f₀ O} = 2 ^ 7 := by
  obtain ⟨σ, hσ, h⟩ := surfaceEmbedding_card_pfaffianOrientations_of_isOrientable
    SimpleGraph.isStrong_k33TorusEmbedding
    SimpleGraph.isOrientable_k33TorusEmbedding
  refine ⟨σ, hσ, fun f₀ ↦ ?_⟩
  rw [h f₀, SimpleGraph.genus_k33TorusEmbedding, Nat.card_fin 6]

end ConcreteWitnesses

end Papers.arxiv_2605_23548
