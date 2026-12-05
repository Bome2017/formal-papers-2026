module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "On The Number of
   Irreducible FAT Colorings", arXiv:2606.22374, https://arxiv.org/abs/2606.22374v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22374.IsolatedClique
public import Papers.arxiv_2606_22374.SmallCases

/-!
# Existence of Graphs with Any Prescribed Positive Number of Irreducible FAT Colorings

This module formalizes Section 3 (Question 1 and Theorem 1) of Saeed Shaebani,
*On The Number of Irreducible FAT Colorings* (`arXiv:2606.22374`), assembling the three case
constructions (`completeGraph (Fin 2)` for `s = 1`, `cycleGraph 6` for `s = 2`, and
`completePlusIsolated s` for `s ≥ 3`) along with graph-isomorphism invariance of FAT and
irreducible FAT colorings to settle the question of Beers and Mulas affirmatively under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22374.mapPartition`: order isomorphism on `Finpartition (Set.univ : Set V)`
  induced by a vertex equivalence `V ≃ W`.
* `Papers.arxiv_2606_22374.isIrreducibleFatColoring_mapPartition_iff`: invariance of irreducible
  FAT colorings under graph isomorphism `G ≃g H`.
* `Papers.arxiv_2606_22374.witnessVertexCount`, `witnessGraph`: explicit finite nonempty simple
  graph family achieving `s` irreducible FAT colorings (`K_2` for `s = 1`, `C_6` for `s = 2`, and
  `K_{s-1} ∪ K_1` for `s ≥ 3`).
* `Papers.arxiv_2606_22374.ncard_irreducibleFatColorings_witnessGraph`: for every `s > 0`,
  `witnessGraph s` possesses `s` irreducible FAT colorings.
* `Papers.arxiv_2606_22374.exists_graph_ncard_irreducibleFatColorings_eq`: main theorem settling
  the question of Beers and Mulas — for every positive integer `s`, there exists a finite nonempty
  simple graph possessing `s` irreducible FAT colorings.
* `Papers.arxiv_2606_22374.exists_graph_natCard_maximal_fatColoring_eq`: equivalent poset
  formulation in terms of maximal elements of `FatColoring G`.

## Source correspondence

* `Irreducible.tex`, Lines 178–180 (Question 1) and Lines 184–186
  (Theorem 1): `witnessVertexCount`, `witnessGraph`,
  `ncard_irreducibleFatColorings_witnessGraph`,
  `exists_graph_ncard_irreducibleFatColorings_eq`,
  `exists_graph_natCard_maximal_fatColoring_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_22374

open Finset SimpleGraph

/-! ### Graph-isomorphism invariance of FAT and irreducible FAT colorings -/

section IsoTransfer

variable {V W : Type*}

private def setOrderIso (e : V ≃ W) : Set V ≃o Set W where
  toFun A := e '' A
  invFun B := e ⁻¹' B
  left_inv A := Set.preimage_image_eq A e.injective
  right_inv B := Set.image_preimage_eq B e.surjective
  map_rel_iff' := Set.image_subset_image_iff e.injective

@[simp]
private theorem setOrderIso_apply (e : V ≃ W) (A : Set V) :
    setOrderIso e A = e '' A :=
  rfl

private theorem mapPartition_univ_eq (e : V ≃ W) :
    setOrderIso e Set.univ = Set.univ := by
  simp [Set.image_univ, e.range_eq_univ]

@[simp]
private theorem setOrderIso_symm_apply (e : V ≃ W) (B : Set W) :
    (setOrderIso e).symm B = e ⁻¹' B :=
  rfl

/-- Order isomorphism between `Finpartition (Set.univ : Set V)` and
`Finpartition (Set.univ : Set W)` induced by a bijection `e : V ≃ W`. -/
def mapPartition (e : V ≃ W) :
    Finpartition (Set.univ : Set V) ≃o Finpartition (Set.univ : Set W) where
  toFun P := (P.map (setOrderIso e)).copy (mapPartition_univ_eq e)
  invFun Q := (Q.map (setOrderIso e.symm)).copy (mapPartition_univ_eq e.symm)
  left_inv P := by
    refine Finpartition.ext (Finset.ext fun U ↦ ?_)
    dsimp only
    rw [Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map_equiv,
      Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map_equiv]
    have h : (setOrderIso e : Set V ≃ Set W).symm
        ((setOrderIso e.symm : Set W ≃ Set V).symm U) = U := by
      ext x; change e.symm (e x) ∈ U ↔ x ∈ U; simp
    rw [h]
  right_inv Q := by
    refine Finpartition.ext (Finset.ext fun U ↦ ?_)
    dsimp only
    rw [Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map_equiv,
      Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map_equiv]
    have h : (setOrderIso e.symm : Set W ≃ Set V).symm
        ((setOrderIso e : Set V ≃ Set W).symm U) = U := by
      ext y; change e (e.symm y) ∈ U ↔ y ∈ U; simp
    rw [h]
  map_rel_iff' {P₁ P₂} := by
    change (∀ b ∈ ((P₁.map (setOrderIso e)).copy (mapPartition_univ_eq e)).parts,
        ∃ c ∈ ((P₂.map (setOrderIso e)).copy (mapPartition_univ_eq e)).parts, b ≤ c) ↔ P₁ ≤ P₂
    simp only [Finpartition.le_def, Finpartition.copy_parts, Finpartition.parts_map,
      Finset.mem_map_equiv]
    constructor
    · intro h U₁ hU₁
      have hmem₁ : (setOrderIso e : Set V ≃ Set W).symm (setOrderIso e U₁) ∈ P₁.parts := by
        change e ⁻¹' (e '' U₁) ∈ P₁.parts
        rwa [Set.preimage_image_eq _ e.injective]
      obtain ⟨c, hc, hle⟩ := h (setOrderIso e U₁) hmem₁
      exact ⟨(setOrderIso e).symm c, hc, (setOrderIso e).le_symm_apply.mpr hle⟩
    · intro h b hb
      obtain ⟨U₂, hU₂, hle⟩ := h ((setOrderIso e).symm b) hb
      have hmem₂ : (setOrderIso e : Set V ≃ Set W).symm (setOrderIso e U₂) ∈ P₂.parts := by
        change e ⁻¹' (e '' U₂) ∈ P₂.parts
        rwa [Set.preimage_image_eq _ e.injective]
      exact ⟨setOrderIso e U₂, hmem₂, (setOrderIso e).symm_apply_le.mp hle⟩

@[simp]
theorem mem_parts_mapPartition {e : V ≃ W} {P : Finpartition (Set.univ : Set V)} {U : Set W} :
    U ∈ (mapPartition e P).parts ↔ e ⁻¹' U ∈ P.parts := by
  change U ∈ ((P.map (setOrderIso e)).copy (mapPartition_univ_eq e)).parts ↔ e ⁻¹' U ∈ P.parts
  rw [Finpartition.copy_parts, Finpartition.parts_map, Finset.mem_map_equiv]
  rfl

private theorem ncard_neighborSet_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (v : V) : ((H.neighborSet (φ v)).ncard) = (G.neighborSet v).ncard := by
  have himg : φ '' G.neighborSet v = H.neighborSet (φ v) := by
    ext w
    simp only [Set.mem_image, mem_neighborSet]
    refine ⟨fun ⟨u, huv, huw⟩ ↦ huw ▸ φ.map_rel_iff.mpr huv, fun hvw ↦ ?_⟩
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    exact φ.map_rel_iff.mp (by simpa using hvw)
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private theorem edgeCount_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (v : V) (U : Set W) :
    edgeCount H (φ v) U = edgeCount G v (φ ⁻¹' U) := by
  rw [edgeCount_def, edgeCount_def]
  have himg : φ '' (G.neighborSet v ∩ φ ⁻¹' U) = H.neighborSet (φ v) ∩ U := by
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, mem_neighborSet, Set.mem_preimage]
    refine ⟨fun ⟨u, ⟨huv, huU⟩, huw⟩ ↦ huw ▸ ⟨φ.map_rel_iff.mpr huv, huU⟩, fun ⟨hvw, hwU⟩ ↦ ?_⟩
    refine ⟨φ.symm w, ⟨?_, by simpa using hwU⟩, φ.apply_symm_apply w⟩
    exact φ.map_rel_iff.mp (by simpa using hvw)
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

/-- Graph isomorphisms preserve `IsFatColoringWith` with identical parameters `α, β`. -/
theorem isFatColoringWith_mapPartition_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {P : Finpartition (Set.univ : Set V)} {α β : ℝ} :
    IsFatColoringWith H (mapPartition φ.toEquiv P) α β ↔ IsFatColoringWith G P α β := by
  simp only [isFatColoringWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h v U hU ↦ ?_, fun h w U hU ↦ ?_⟩
  · have hpre_img : (φ : V → W) ⁻¹' ((φ : V → W) '' U) = U :=
      Set.preimage_image_eq U φ.injective
    have hU' : (φ : V → W) '' U ∈ (mapPartition φ.toEquiv P).parts := by
      rw [mem_parts_mapPartition]
      change (φ : V → W) ⁻¹' ((φ : V → W) '' U) ∈ P.parts
      rwa [hpre_img]
    have hw := h (φ v) ((φ : V → W) '' U) hU'
    rw [edgeCount_iso φ v ((φ : V → W) '' U), hpre_img, ncard_neighborSet_iso φ v] at hw
    have hmem : φ v ∈ (φ : V → W) '' U ↔ v ∈ U := φ.injective.mem_set_image
    exact ⟨fun hv ↦ hw.1 (hmem.mpr hv), fun hv ↦ hw.2 (mt hmem.mp hv)⟩
  · have hpre : (φ : V → W) ⁻¹' U ∈ P.parts := mem_parts_mapPartition.mp hU
    obtain ⟨v, rfl⟩ := φ.surjective w
    have hv := h v ((φ : V → W) ⁻¹' U) hpre
    rw [edgeCount_iso φ v U, ncard_neighborSet_iso φ v]
    exact hv

theorem isFatColoring_mapPartition_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {P : Finpartition (Set.univ : Set V)} :
    IsFatColoring H (mapPartition φ.toEquiv P) ↔ IsFatColoring G P := by
  simp only [isFatColoring_iff, isFatColoringWith_mapPartition_iff φ]

/-- Graph isomorphisms preserve irreducible FAT colorings via `mapPartition`. -/
theorem isIrreducibleFatColoring_mapPartition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {P : Finpartition (Set.univ : Set V)} :
    IsIrreducibleFatColoring H (mapPartition φ.toEquiv P) ↔ IsIrreducibleFatColoring G P := by
  simp only [isIrreducibleFatColoring_iff, isFatColoring_mapPartition_iff φ, coarsens_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ hQP ↦ ?_, fun h Q' hQ' hQ'P ↦ ?_⟩
  · apply (mapPartition φ.toEquiv).injective
    exact h (mapPartition φ.toEquiv Q) ((isFatColoring_mapPartition_iff φ).mpr hQ)
      ((mapPartition φ.toEquiv).map_rel_iff.mpr hQP)
  · obtain ⟨Q, rfl⟩ := (mapPartition φ.toEquiv).surjective Q'
    rw [isFatColoring_mapPartition_iff φ] at hQ'
    rw [(mapPartition φ.toEquiv).map_rel_iff] at hQ'P
    exact congrArg (mapPartition φ.toEquiv) (h Q hQ' hQ'P)

/-- Isomorphic graphs possess the same number of irreducible FAT colorings. -/
theorem ncard_irreducibleFatColorings_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) :
    {Q : Finpartition (Set.univ : Set W) | IsIrreducibleFatColoring H Q}.ncard =
      {P : Finpartition (Set.univ : Set V) | IsIrreducibleFatColoring G P}.ncard := by
  have himg : mapPartition φ.toEquiv '' {P | IsIrreducibleFatColoring G P} =
      {Q | IsIrreducibleFatColoring H Q} := by
    ext Q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨P, hP, hPQ⟩ ↦ hPQ ▸ (isIrreducibleFatColoring_mapPartition_iff φ).mpr hP,
      fun hQ ↦ ?_⟩
    obtain ⟨P, rfl⟩ := (mapPartition φ.toEquiv).surjective Q
    exact ⟨P, (isIrreducibleFatColoring_mapPartition_iff φ).mp hQ, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (mapPartition φ.toEquiv).injective]

end IsoTransfer

/-! ### Explicit witness family and proof of the main theorem -/

/-- Vertex count of the explicit graph constructed for a positive integer `s`: `2` when `s = 1`,
`6` when `s = 2`, and `s` when `s ≥ 3`. -/
def witnessVertexCount (s : ℕ) : ℕ :=
  if s = 1 then 2 else if s = 2 then 6 else s

theorem witnessVertexCount_def (s : ℕ) :
    witnessVertexCount s = if s = 1 then 2 else if s = 2 then 6 else s := by
  rfl

theorem two_le_witnessVertexCount {s : ℕ} (hs : 0 < s) : 2 ≤ witnessVertexCount s := by
  rw [witnessVertexCount_def]
  split_ifs <;> omega

/-- Explicit simple graph realizing `s` irreducible FAT colorings: `completeGraph (Fin 2)` (`K_2`)
for `s = 1`, `cycleGraph 6` (`C_6`) for `s = 2`, and `completePlusIsolated s` (`K_{s-1} ∪ K_1`)
for `s ≥ 3`. -/
def witnessGraph (s : ℕ) : SimpleGraph (Fin (witnessVertexCount s)) :=
  if h1 : s = 1 then
    (completeGraph (Fin 2)).map (finCongr (by simp [witnessVertexCount, h1])).toEmbedding
  else if h2 : s = 2 then
    (cycleGraph 6).map (finCongr (by simp [witnessVertexCount, h2])).toEmbedding
  else
    (completePlusIsolated s).map (finCongr (by simp [witnessVertexCount, h1, h2])).toEmbedding

/-- For every positive integer `s`, `witnessGraph s` possesses `s` irreducible FAT colorings. -/
theorem ncard_irreducibleFatColorings_witnessGraph {s : ℕ} (hs : 0 < s) :
    {P : Finpartition (Set.univ : Set (Fin (witnessVertexCount s))) |
      IsIrreducibleFatColoring (witnessGraph s) P}.ncard = s := by
  by_cases h1 : s = 1
  · subst h1
    have hiso : completeGraph (Fin 2) ≃g witnessGraph 1 := by
      dsimp [witnessGraph]
      exact Iso.map (finCongr rfl) (completeGraph (Fin 2))
    rw [← ncard_irreducibleFatColorings_congr hiso.symm]
    exact ncard_irreducibleFatColorings_completeGraph_fin (by omega)
  · by_cases h2 : s = 2
    · subst h2
      have hiso : cycleGraph 6 ≃g witnessGraph 2 := by
        dsimp [witnessGraph]
        exact Iso.map (finCongr rfl) (cycleGraph 6)
      rw [← ncard_irreducibleFatColorings_congr hiso.symm]
      exact ncard_irreducibleFatColorings_cycleGraph_six
    · have hs3 : 3 ≤ s := by omega
      have hiso : completePlusIsolated s ≃g witnessGraph s := by
        simp only [witnessGraph, h1, h2, ↓reduceDIte]
        exact Iso.map (finCongr (by simp [witnessVertexCount, h1, h2])) (completePlusIsolated s)
      rw [← ncard_irreducibleFatColorings_congr hiso.symm]
      exact ncard_irreducibleFatColorings_completePlusIsolated hs3

universe u

/-- Affirmative answer to the question of Beers and Mulas: for every positive integer `s`, there
exists a finite nonempty simple graph possessing `s` irreducible FAT colorings. -/
theorem exists_graph_ncard_irreducibleFatColorings_eq {s : ℕ} (hs : 0 < s) :
    ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      {P : Finpartition (Set.univ : Set V) | IsIrreducibleFatColoring G P}.ncard = s := by
  let n := witnessVertexCount s
  have hn : 2 ≤ n := two_le_witnessVertexCount hs
  let V : Type u := ULift.{u} (Fin n)
  have hne : Nonempty V := ⟨ULift.up ⟨0, by omega⟩⟩
  let G : SimpleGraph V := (witnessGraph s).comap Equiv.ulift
  have hiso : G ≃g witnessGraph s :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  refine ⟨V, inferInstance, hne, G, ?_⟩
  rw [ncard_irreducibleFatColorings_congr hiso.symm]
  exact ncard_irreducibleFatColorings_witnessGraph hs

/-- Equivalent formulation in terms of the coarsening poset `FatColoring G`: for every positive
integer `s`, there exists a finite nonempty simple graph `G` whose poset of FAT colorings has `s`
maximal elements. -/
theorem exists_graph_natCard_maximal_fatColoring_eq {s : ℕ} (hs : 0 < s) :
    ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      Nat.card {X : FatColoring G // IsMax X} = s := by
  obtain ⟨V, hfin, hne, G, hcard⟩ := exists_graph_ncard_irreducibleFatColorings_eq.{u} hs
  refine ⟨V, hfin, hne, G, ?_⟩
  rw [← hcard, Set.ncard_def]
  refine Nat.card_congr
    { toFun := fun X ↦ ⟨X.1.partition,
        (FatColoring.isMax_iff_isIrreducibleFatColoring X.1).mp X.2⟩
      invFun := fun P ↦ ⟨⟨P.1, (isIrreducibleFatColoring_iff.mp P.2).1⟩,
        (FatColoring.isMax_iff_isIrreducibleFatColoring _).mpr P.2⟩
      left_inv := fun X ↦ Subtype.ext (FatColoring.ext rfl)
      right_inv := fun P ↦ Subtype.ext rfl }

end Papers.arxiv_2606_22374
