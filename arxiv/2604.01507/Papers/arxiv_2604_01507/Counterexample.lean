module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SpectralGraph.GroverSpectrum
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Counterexample to Quantum Walk Spectral Completeness for Prime-Order SRGs

Constructs an explicit pair of non-isomorphic strongly regular graphs on `Fin 29` with parameters
`(29, 14, 6, 7)` that share the same Grover quantum walk characteristic polynomial:

1. **Explicit `srg(29, 14, 6, 7)` graphs (`paley29Graph`, `nonVT29Graph`)**: the Paley graph of
   prime order `29` and a non-vertex-transitive strongly regular graph of order `29` with the same
   parameters `(29, 14, 6, 7)`, defined via explicit 29-bit adjacency row masks (`paley29Mask`,
   `nonVT29Mask`).
2. **Non-vertex-transitivity and non-isomorphism**: using the graph-invariant vertex property
   `hasZeroCommonNonNbrEdge`, proves that `nonVT29Graph` is not vertex-transitive, is not
   isomorphic to any circulant graph over `ZMod 29`, and is not isomorphic to `paley29Graph`
   (which is isomorphic to the Paley circulant graph over `ZMod 29`).
3. **Equal Grover quantum walk characteristic polynomials**: via the spectral theory of strongly
   regular graphs (`SimpleGraph.IsSRGWith.hasThreeEigenvalues`) and the Grover Spectral Mapping
   Theorem (`SimpleGraph.Connected.roots_charpoly_groverMatrix`), proves that `paley29Graph` and
   `nonVT29Graph` have equal Grover walk characteristic polynomials
   `paley29Graph.groverMatrix.charpoly = nonVT29Graph.groverMatrix.charpoly`.

## Main declarations

- `Papers.arxiv_2604_01507.paley29Mask`, `Papers.arxiv_2604_01507.paley29Graph`,
  `Papers.arxiv_2604_01507.paley29Graph_adj`, `Papers.arxiv_2604_01507.paley29Graph_isSRGWith`.
- `Papers.arxiv_2604_01507.nonVT29Mask`, `Papers.arxiv_2604_01507.nonVT29Graph`,
  `Papers.arxiv_2604_01507.nonVT29Graph_adj`, `Papers.arxiv_2604_01507.nonVT29Graph_isSRGWith`.
- `Papers.arxiv_2604_01507.hasZeroCommonNonNbrEdge`,
  `Papers.arxiv_2604_01507.Iso.hasZeroCommonNonNbrEdge_iff`,
  `Papers.arxiv_2604_01507.not_isVertexTransitive_nonVT29Graph`,
  `Papers.arxiv_2604_01507.not_exists_circulant_iso_nonVT29Graph`,
  `Papers.arxiv_2604_01507.paley29GraphIsoCirculant`,
  `Papers.arxiv_2604_01507.paley29Graph_isVertexTransitive`,
  `Papers.arxiv_2604_01507.isEmpty_iso_paley29Graph_nonVT29Graph`.
- `Papers.arxiv_2604_01507.groverMatrix_charpoly_paley29Graph_eq`,
  `Papers.arxiv_2604_01507.counterexample_preliminaries_circulant`,
  `Papers.arxiv_2604_01507.counterexample_thm_main`.

## Source correspondence

Refutes two claims in `arXiv:2604.01507v1`:
- Section 2.1 (Preliminaries): the claim that every strongly regular graph of prime order `p` is
  isomorphic to a circulant graph over `ℤ/pℤ` (refuted by `nonVT29Graph` at `p = 29`).
- Theorem 1.1: the claim that two strongly regular graphs of prime order `p`
  and common degree `k ≥ 6` are isomorphic if and only if they have the same quantum walk
  characteristic polynomial (refuted by `paley29Graph` and `nonVT29Graph` at `p = 29`, `k = 14`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2604_01507

open Finset Matrix Polynomial

/-! ### 1. Explicit Bitmask Definitions of `paley29Graph` and `nonVT29Graph` -/

/-- Adjacency row bitmask of `paley29Graph` at vertex `u : Fin 29`, where bit `v` is set if and
only if `v - u` is a nonzero quadratic residue modulo `29`. -/
def paley29Mask (u : Fin 29) : ℕ :=
  (#[332473074, 128075237, 256150474, 512300948, 487730985, 438591059, 340311207, 143751503,
    287503006, 38135101, 76270202, 152540404, 305080808, 73290705, 146581410, 293162820,
    49454729, 98909458, 197818916, 395637832, 254404753, 508809506, 480748101, 424625291,
    312379671, 87888431, 175776862, 351553724, 166236537] : Array ℕ)[u.1]'u.2

/-- Definitional expansion of `paley29Mask`. -/
theorem paley29Mask_def (u : Fin 29) :
    paley29Mask u =
      (#[332473074, 128075237, 256150474, 512300948, 487730985, 438591059, 340311207, 143751503,
        287503006, 38135101, 76270202, 152540404, 305080808, 73290705, 146581410, 293162820,
        49454729, 98909458, 197818916, 395637832, 254404753, 508809506, 480748101, 424625291,
        312379671, 87888431, 175776862, 351553724, 166236537] : Array ℕ)[u.1]'u.2 :=
  rfl

private lemma paley29Mask_symm {u v : Fin 29}
    (h : (paley29Mask u).testBit v.1 = true) : (paley29Mask v).testBit u.1 = true := by
  revert u v h; decide

private lemma paley29Mask_loopless (u : Fin 29) : ¬ ((paley29Mask u).testBit u.1 = true) := by
  revert u; decide

/-- The Paley graph of prime order `29`, a strongly regular graph with parameters `(29, 14, 6, 7)`.
-/
def paley29Graph : SimpleGraph (Fin 29) where
  Adj u v := (paley29Mask u).testBit v.1 = true
  symm := ⟨fun _ _ h ↦ by exact paley29Mask_symm h⟩
  loopless := ⟨by exact paley29Mask_loopless⟩

/-- Definitional expansion of `paley29Graph`. -/
theorem paley29Graph_def :
    paley29Graph =
      { Adj := fun u v ↦ (paley29Mask u).testBit v.1 = true
        symm := ⟨fun _ _ h ↦ by exact paley29Mask_symm h⟩
        loopless := ⟨by exact paley29Mask_loopless⟩ } :=
  rfl

/-- Adjacency characterization for `paley29Graph` in terms of `paley29Mask`. -/
@[simp, grind =]
theorem paley29Graph_adj (u v : Fin 29) :
    paley29Graph.Adj u v ↔ (paley29Mask u).testBit v.1 = true :=
  Iff.rfl

instance : DecidableRel paley29Graph.Adj :=
  fun u v ↦ Bool.decEq ((paley29Mask u).testBit v.1) true

/-- Adjacency row bitmask of `nonVT29Graph` at vertex `u : Fin 29`, defining a non-vertex-transitive
strongly regular graph with parameters `(29, 14, 6, 7)`. -/
def nonVT29Mask (u : Fin 29) : ℕ :=
  (#[257354496, 367752448, 194982112, 486048736, 304475616, 330220060, 144273180, 510931996,
    141533275, 16145513, 237656786, 324638289, 166039174, 66077143, 495199859, 262215993,
    345413974, 104662823, 407065525, 457313646, 354626253, 18003898, 311180171, 104985198,
    406386727, 80391349, 445891723, 84727245, 89999546] : Array ℕ)[u.1]'u.2

/-- Definitional expansion of `nonVT29Mask`. -/
theorem nonVT29Mask_def (u : Fin 29) :
    nonVT29Mask u =
      (#[257354496, 367752448, 194982112, 486048736, 304475616, 330220060, 144273180, 510931996,
        141533275, 16145513, 237656786, 324638289, 166039174, 66077143, 495199859, 262215993,
        345413974, 104662823, 407065525, 457313646, 354626253, 18003898, 311180171, 104985198,
        406386727, 80391349, 445891723, 84727245, 89999546] : Array ℕ)[u.1]'u.2 :=
  rfl

private lemma nonVT29Mask_symm {u v : Fin 29}
    (h : (nonVT29Mask u).testBit v.1 = true) : (nonVT29Mask v).testBit u.1 = true := by
  revert u v h; decide

private lemma nonVT29Mask_loopless (u : Fin 29) : ¬ ((nonVT29Mask u).testBit u.1 = true) := by
  revert u; decide

/-- A non-vertex-transitive strongly regular graph of prime order `29` with parameters
`(29, 14, 6, 7)`, cospectral with `paley29Graph` but non-isomorphic to it. -/
def nonVT29Graph : SimpleGraph (Fin 29) where
  Adj u v := (nonVT29Mask u).testBit v.1 = true
  symm := ⟨fun _ _ h ↦ by exact nonVT29Mask_symm h⟩
  loopless := ⟨by exact nonVT29Mask_loopless⟩

/-- Definitional expansion of `nonVT29Graph`. -/
theorem nonVT29Graph_def :
    nonVT29Graph =
      { Adj := fun u v ↦ (nonVT29Mask u).testBit v.1 = true
        symm := ⟨fun _ _ h ↦ by exact nonVT29Mask_symm h⟩
        loopless := ⟨by exact nonVT29Mask_loopless⟩ } :=
  rfl

/-- Adjacency characterization for `nonVT29Graph` in terms of `nonVT29Mask`. -/
@[simp, grind =]
theorem nonVT29Graph_adj (u v : Fin 29) :
    nonVT29Graph.Adj u v ↔ (nonVT29Mask u).testBit v.1 = true :=
  Iff.rfl

instance : DecidableRel nonVT29Graph.Adj :=
  fun u v ↦ Bool.decEq ((nonVT29Mask u).testBit v.1) true

/-! ### 2. Strong Regularity Verification -/

private def countBits29 (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countBits29 n k + if n.testBit k then 1 else 0

private lemma countBits29_eq_card_filter (n k : ℕ) :
    countBits29 n k = ((Finset.range k).filter fun i ↦ n.testBit i = true).card := by
  induction k with
  | zero => simp [countBits29]
  | succ k ih =>
    rw [countBits29, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

private lemma countBits29_29_eq_card_univ_filter (n : ℕ) :
    countBits29 n 29 = (Finset.univ.filter fun w : Fin 29 ↦ n.testBit w.1 = true).card := by
  rw [countBits29_eq_card_filter]
  refine Finset.card_bij (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
    (fun i₁ _ i₂ _ h ↦ Fin.mk.inj h)
    (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.2,
      (Finset.mem_filter.mp hw).2⟩, rfl⟩)

private lemma degree_eq_countBits29 {G : SimpleGraph (Fin 29)} [DecidableRel G.Adj]
    {mask : Fin 29 → ℕ} (hadj : ∀ u v : Fin 29, G.Adj u v ↔ (mask u).testBit v.1 = true)
    (u : Fin 29) :
    G.degree u = countBits29 (mask u) 29 := by
  rw [← G.card_neighborFinset_eq_degree, countBits29_29_eq_card_univ_filter]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset, hadj u w]

private lemma card_commonNeighbors_eq_countBits29 {G : SimpleGraph (Fin 29)} [DecidableRel G.Adj]
    {mask : Fin 29 → ℕ} (hadj : ∀ u v : Fin 29, G.Adj u v ↔ (mask u).testBit v.1 = true)
    (u v : Fin 29) :
    Fintype.card (G.commonNeighbors u v) = countBits29 (mask u &&& mask v) 29 := by
  rw [Fintype.card_of_subtype (Finset.univ.filter fun w : Fin 29 ↦ w ∈ G.commonNeighbors u v)
      (fun w ↦ by simp),
    countBits29_29_eq_card_univ_filter]
  congr 1
  ext w
  simp [SimpleGraph.mem_commonNeighbors, hadj, Nat.testBit_and]

private lemma isSRGWith_of_mask {G : SimpleGraph (Fin 29)} [DecidableRel G.Adj]
    (mask : Fin 29 → ℕ) (hadj : ∀ u v : Fin 29, G.Adj u v ↔ (mask u).testBit v.1 = true)
    (hdeg : ∀ u : Fin 29, countBits29 (mask u) 29 = 14)
    (hcn : ∀ u v : Fin 29, u ≠ v →
      countBits29 (mask u &&& mask v) 29 = if (mask u).testBit v.1 then 6 else 7) :
    G.IsSRGWith 29 14 6 7 where
  card := Fintype.card_fin 29
  regular u := by rw [degree_eq_countBits29 hadj u, hdeg u]
  of_adj u v huv := by
    rw [card_commonNeighbors_eq_countBits29 hadj u v, hcn u v huv.ne, (hadj u v).mp huv]
    rfl
  of_not_adj u v huv hnuv := by
    rw [card_commonNeighbors_eq_countBits29 hadj u v, hcn u v huv]
    have hf : (mask u).testBit v.1 = false :=
      Bool.eq_false_iff.mpr (mt (hadj u v).mpr hnuv)
    rw [hf]
    rfl

private lemma paley29Mask_deg : ∀ u : Fin 29, countBits29 (paley29Mask u) 29 = 14 := by
  decide

private lemma paley29Mask_cn (u v : Fin 29) (huv : u ≠ v) :
    countBits29 (paley29Mask u &&& paley29Mask v) 29 =
      if (paley29Mask u).testBit v.1 then 6 else 7 := by
  revert v huv
  fin_cases u <;> decide

private lemma nonVT29Mask_deg : ∀ u : Fin 29, countBits29 (nonVT29Mask u) 29 = 14 := by
  decide

private lemma nonVT29Mask_cn (u v : Fin 29) (huv : u ≠ v) :
    countBits29 (nonVT29Mask u &&& nonVT29Mask v) 29 =
      if (nonVT29Mask u).testBit v.1 then 6 else 7 := by
  revert v huv
  fin_cases u <;> decide

/-- `paley29Graph` is a strongly regular graph with parameters `(29, 14, 6, 7)`. -/
theorem paley29Graph_isSRGWith : paley29Graph.IsSRGWith 29 14 6 7 :=
  isSRGWith_of_mask paley29Mask paley29Graph_adj paley29Mask_deg paley29Mask_cn

/-- `nonVT29Graph` is a strongly regular graph with parameters `(29, 14, 6, 7)`. -/
theorem nonVT29Graph_isSRGWith : nonVT29Graph.IsSRGWith 29 14 6 7 :=
  isSRGWith_of_mask nonVT29Mask nonVT29Graph_adj nonVT29Mask_deg nonVT29Mask_cn

/-! ### 3. Graph-Invariant Vertex Property, Non-Transitivity, and Non-Isomorphism -/

/-- A vertex `v` of a simple graph `G` satisfies `hasZeroCommonNonNbrEdge G v` if there exists an
edge `{u, w}` in the non-neighborhood of `v` whose common neighbors in `G` all lie in the
neighborhood of `v`. -/
def hasZeroCommonNonNbrEdge {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u w : V, u ≠ v ∧ w ≠ v ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w ∧ G.Adj u w ∧
    ∀ x : V, G.Adj u x → G.Adj w x → G.Adj v x

/-- Definitional expansion of `hasZeroCommonNonNbrEdge`. -/
theorem hasZeroCommonNonNbrEdge_def {V : Type*} (G : SimpleGraph V) (v : V) :
    hasZeroCommonNonNbrEdge G v =
      (∃ u w : V, u ≠ v ∧ w ≠ v ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w ∧ G.Adj u w ∧
        ∀ x : V, G.Adj u x → G.Adj w x → G.Adj v x) :=
  rfl

/-- Logical characterization of `hasZeroCommonNonNbrEdge`. -/
@[simp, grind =]
theorem hasZeroCommonNonNbrEdge_iff {V : Type*} (G : SimpleGraph V) (v : V) :
    hasZeroCommonNonNbrEdge G v ↔
      ∃ u w : V, u ≠ v ∧ w ≠ v ∧ ¬ G.Adj v u ∧ ¬ G.Adj v w ∧ G.Adj u w ∧
        ∀ x : V, G.Adj u x → G.Adj w x → G.Adj v x :=
  Iff.rfl

private lemma iso_hasZeroCommonNonNbrEdge {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {v : V} (hv : hasZeroCommonNonNbrEdge G v) :
    hasZeroCommonNonNbrEdge G' (e v) := by
  rw [hasZeroCommonNonNbrEdge_iff] at hv ⊢
  obtain ⟨u, w, huv, hwv, hnvu, hnvw, huw, hcov⟩ := hv
  refine ⟨e u, e w, e.injective.ne huv, e.injective.ne hwv, mt e.map_rel_iff.mp hnvu,
    mt e.map_rel_iff.mp hnvw, e.map_rel_iff.mpr huw, fun y huy hwy ↦ ?_⟩
  have hux : G.Adj u (e.symm y) := by
    rw [← e.apply_symm_apply y] at huy
    exact e.map_rel_iff.mp huy
  have hwx : G.Adj w (e.symm y) := by
    rw [← e.apply_symm_apply y] at hwy
    exact e.map_rel_iff.mp hwy
  rw [← e.apply_symm_apply y]
  exact e.map_rel_iff.mpr (hcov (e.symm y) hux hwx)

/-- Graph isomorphisms preserve and reflect `hasZeroCommonNonNbrEdge`. -/
theorem Iso.hasZeroCommonNonNbrEdge_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (v : V) :
    hasZeroCommonNonNbrEdge G v ↔ hasZeroCommonNonNbrEdge G' (e v) :=
  ⟨iso_hasZeroCommonNonNbrEdge e, fun h ↦ by
    have h' := iso_hasZeroCommonNonNbrEdge e.symm h
    rwa [e.symm_apply_apply] at h'⟩

/-- Vertex `9` of `nonVT29Graph` satisfies `hasZeroCommonNonNbrEdge`, witnessed by the adjacent pair
`(2, 16)` in its non-neighborhood. -/
theorem hasZeroCommonNonNbrEdge_nonVT29Graph_nine :
    hasZeroCommonNonNbrEdge nonVT29Graph 9 := by
  rw [hasZeroCommonNonNbrEdge_iff]
  refine ⟨2, 16, by decide, by decide, by decide, by decide, by decide, ?_⟩
  decide

/-- Vertex `0` of `nonVT29Graph` does not satisfy `hasZeroCommonNonNbrEdge`. -/
theorem not_hasZeroCommonNonNbrEdge_nonVT29Graph_zero :
    ¬ hasZeroCommonNonNbrEdge nonVT29Graph 0 := by
  rw [hasZeroCommonNonNbrEdge_iff]
  decide

/-- `nonVT29Graph` is not vertex-transitive, since vertex `9` satisfies `hasZeroCommonNonNbrEdge`
while vertex `0` does not. -/
theorem not_isVertexTransitive_nonVT29Graph : ¬ nonVT29Graph.IsVertexTransitive := by
  intro hvt
  obtain ⟨φ, hφ⟩ := hvt 9 0
  have h0 : hasZeroCommonNonNbrEdge nonVT29Graph 0 := by
    rw [← hφ]
    exact (Iso.hasZeroCommonNonNbrEdge_iff φ 9).mp hasZeroCommonNonNbrEdge_nonVT29Graph_nine
  exact not_hasZeroCommonNonNbrEdge_nonVT29Graph_zero h0

/-- `nonVT29Graph` is not isomorphic to any circulant graph over `ZMod 29` with `Set` connection
set. -/
theorem not_exists_circulant_set_iso_nonVT29Graph :
    ¬ ∃ S : Set (ZMod 29), Nonempty (nonVT29Graph ≃g SimpleGraph.circulantGraph S) := by
  rintro ⟨S, ⟨e⟩⟩
  exact not_isVertexTransitive_nonVT29Graph
    ((SimpleGraph.Iso.isVertexTransitive_iff e).mpr
      (SimpleGraph.circulantGraph_isVertexTransitive S))

/-- `nonVT29Graph` is not isomorphic to any circulant graph over `ZMod 29` with `Finset` connection
set. -/
theorem not_exists_circulant_iso_nonVT29Graph :
    ¬ ∃ S : Finset (ZMod 29),
      Nonempty (nonVT29Graph ≃g SimpleGraph.circulantGraph (S : Set (ZMod 29))) := by
  rintro ⟨S, he⟩
  exact not_exists_circulant_set_iso_nonVT29Graph ⟨(S : Set (ZMod 29)), he⟩

/-- Adjacency equivalence between `paley29Graph` and the Paley circulant graph on `ZMod 29` via
`ZMod.finEquiv 29`. -/
theorem paley29Graph_adj_iff_circulant (u v : Fin 29) :
    paley29Graph.Adj u v ↔
      (SimpleGraph.circulantGraph {x : ZMod 29 | x ≠ 0 ∧ IsSquare x}).Adj
        (ZMod.finEquiv 29 u) (ZMod.finEquiv 29 v) := by
  simp only [SimpleGraph.circulantGraph_adj, Set.mem_ofPred_eq, IsSquare]
  revert u v
  decide

/-- Explicit graph isomorphism between `paley29Graph` and the Paley circulant graph on `ZMod 29`
whose connection set consists of nonzero quadratic residues modulo `29`. -/
def paley29GraphIsoCirculant :
    paley29Graph ≃g SimpleGraph.circulantGraph {x : ZMod 29 | x ≠ 0 ∧ IsSquare x} where
  toEquiv := (ZMod.finEquiv 29).toEquiv
  map_rel_iff' := fun {u v} ↦ (paley29Graph_adj_iff_circulant u v).symm

/-- `paley29Graph` is vertex-transitive. -/
theorem paley29Graph_isVertexTransitive : paley29Graph.IsVertexTransitive :=
  (SimpleGraph.Iso.isVertexTransitive_iff paley29GraphIsoCirculant).mpr
    (SimpleGraph.circulantGraph_isVertexTransitive _)

private lemma not_hasZeroCommonNonNbrEdge_paley29Graph_zero :
    ¬ hasZeroCommonNonNbrEdge paley29Graph 0 := by
  rw [hasZeroCommonNonNbrEdge_iff]
  decide

/-- No vertex of `paley29Graph` satisfies `hasZeroCommonNonNbrEdge`. -/
theorem not_hasZeroCommonNonNbrEdge_paley29Graph (v : Fin 29) :
    ¬ hasZeroCommonNonNbrEdge paley29Graph v := by
  intro hv
  obtain ⟨φ, hφ⟩ := paley29Graph_isVertexTransitive v 0
  have h0 : hasZeroCommonNonNbrEdge paley29Graph 0 := by
    rw [← hφ]
    exact (Iso.hasZeroCommonNonNbrEdge_iff φ v).mp hv
  exact not_hasZeroCommonNonNbrEdge_paley29Graph_zero h0

/-- `paley29Graph` and `nonVT29Graph` are not isomorphic. -/
theorem isEmpty_iso_paley29Graph_nonVT29Graph : IsEmpty (paley29Graph ≃g nonVT29Graph) :=
  ⟨fun e ↦ not_hasZeroCommonNonNbrEdge_paley29Graph (e.symm 9)
    ((Iso.hasZeroCommonNonNbrEdge_iff e.symm 9).mp hasZeroCommonNonNbrEdge_nonVT29Graph_nine)⟩

/-! ### 4. Equal Grover Quantum Walk Characteristic Polynomials -/

private lemma finrank_ker_toEuclideanLin_add_id_eq_count_roots {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin A + LinearMap.id)) =
      A.charpoly.roots.count (-1) := by
  have heq : LinearMap.ker (Matrix.toEuclideanLin A + LinearMap.id) =
      Module.End.eigenspace (Matrix.toEuclideanLin A) (-1) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
      Module.End.mem_eigenspace_iff, neg_one_smul]
  rw [heq,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
      finrank_euclideanSpace (-1),
    hA.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma symNormAdjMatrix_charpoly_eq_of_adjMatrix_charpoly_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k : ℕ} (hk : 0 < k) (hreg₁ : G₁.IsRegularOfDegree k) (hreg₂ : G₂.IsRegularOfDegree k)
    (hadj : (G₁.adjMatrix ℝ).charpoly = (G₂.adjMatrix ℝ).charpoly) :
    G₁.symNormAdjMatrix.charpoly = G₂.symNormAdjMatrix.charpoly := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let hA₁ := Matrix.isHermitian_iff_isSymm.mpr (G₁.isSymm_adjMatrix (α := ℝ))
  let hA₂ := Matrix.isHermitian_iff_isSymm.mpr (G₂.isSymm_adjMatrix (α := ℝ))
  have heig₀_A : hA₁.eigenvalues₀ = hA₂.eigenvalues₀ :=
    List.ofFn_inj.mp (hA₁.sort_roots_charpoly_eq_eigenvalues₀.symm.trans
      (by rw [hadj]; exact hA₂.sort_roots_charpoly_eq_eigenvalues₀))
  have heig₀_N :
      (G₁.isHermitian_normAdjMatrix (k : ℝ)).eigenvalues₀ =
        (G₂.isHermitian_normAdjMatrix (k : ℝ)).eigenvalues₀ := by
    ext i
    rw [G₁.eigenvalues₀_normAdjMatrix_eq hk_pos i, G₂.eigenvalues₀_normAdjMatrix_eq hk_pos i]
    exact congrArg (· / (k : ℝ)) (congrFun heig₀_A i)
  have heig_N :
      (G₁.isHermitian_normAdjMatrix (k : ℝ)).eigenvalues =
        (G₂.isHermitian_normAdjMatrix (k : ℝ)).eigenvalues := by
    unfold Matrix.IsHermitian.eigenvalues
    rw [heig₀_N]
  have hchar_N :
      (G₁.normAdjMatrix (k : ℝ)).charpoly = (G₂.normAdjMatrix (k : ℝ)).charpoly :=
    ((G₁.isHermitian_normAdjMatrix (k : ℝ)).eigenvalues_eq_eigenvalues_iff
      (hB := G₂.isHermitian_normAdjMatrix (k : ℝ))).mp heig_N
  rwa [G₁.symNormAdjMatrix_eq_normAdjMatrix hreg₁, G₂.symNormAdjMatrix_eq_normAdjMatrix hreg₂]

private lemma card_edgeFinset_eq_of_regular {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {k : ℕ} (hreg₁ : G₁.IsRegularOfDegree k) (hreg₂ : G₂.IsRegularOfDegree k) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  have h1 : 2 * G₁.edgeFinset.card = ∑ _v : V, k := by
    rw [← G₁.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun v _ ↦ hreg₁.degree_eq v
  have h2 : 2 * G₂.edgeFinset.card = ∑ _v : V, k := by
    rw [← G₂.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun v _ ↦ hreg₂.degree_eq v
  omega

private theorem groverMatrix_charpoly_eq_of_isSRGWith {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {n k ℓ μ : ℕ}
    (hG₁ : G₁.IsSRGWith n k ℓ μ) (hG₂ : G₂.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    G₁.groverMatrix.charpoly = G₂.groverMatrix.charpoly := by
  have hconn₁ := hG₁.connected hμ hkn
  have hconn₂ := hG₂.connected hμ hkn
  have hk_pos := hG₁.k_pos hμ hkn
  have h2 : 2 ≤ Fintype.card V := by rw [hG₁.card]; omega
  have ht₁ := hG₁.hasThreeEigenvalues hμ hkn
  have ht₂ := hG₂.hasThreeEigenvalues hμ hkn
  have hf :
      G₁.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) =
        G₂.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) := by
    apply Nat.cast_injective (R := ℝ)
    rw [hG₁.eigenvalueMultiplicity_srgEigPos_eq hμ hkn,
      hG₂.eigenvalueMultiplicity_srgEigPos_eq hμ hkn]
  have hg :
      G₁.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) =
        G₂.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) := by
    apply Nat.cast_injective (R := ℝ)
    rw [hG₁.eigenvalueMultiplicity_srgEigNeg_eq hμ hkn,
      hG₂.eigenvalueMultiplicity_srgEigNeg_eq hμ hkn]
  have hadj : (G₁.adjMatrix ℝ).charpoly = (G₂.adjMatrix ℝ).charpoly := by
    rw [ht₁.charpoly_eq, ht₂.charpoly_eq, hf, hg]
  have hT : G₁.symNormAdjMatrix.charpoly = G₂.symNormAdjMatrix.charpoly :=
    symNormAdjMatrix_charpoly_eq_of_adjMatrix_charpoly_eq hk_pos hG₁.regular hG₂.regular hadj
  have hedg : G₁.edgeFinset.card = G₂.edgeFinset.card :=
    card_edgeFinset_eq_of_regular hG₁.regular hG₂.regular
  have hker :
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin G₁.symNormAdjMatrix + LinearMap.id)) =
        Module.finrank ℝ
          (LinearMap.ker (Matrix.toEuclideanLin G₂.symNormAdjMatrix + LinearMap.id)) := by
    rw [finrank_ker_toEuclideanLin_add_id_eq_count_roots G₁.isHermitian_symNormAdjMatrix,
      finrank_ker_toEuclideanLin_add_id_eq_count_roots G₂.isHermitian_symNormAdjMatrix, hT]
  have hroots : G₁.groverMatrix.charpoly.roots = G₂.groverMatrix.charpoly.roots := by
    rw [hconn₁.roots_charpoly_groverMatrix h2, hconn₂.roots_charpoly_groverMatrix h2,
      hT, hedg, hker]
  rw [(IsAlgClosed.splits G₁.groverMatrix.charpoly).eq_prod_roots_of_monic
      (Matrix.charpoly_monic G₁.groverMatrix),
    (IsAlgClosed.splits G₂.groverMatrix.charpoly).eq_prod_roots_of_monic
      (Matrix.charpoly_monic G₂.groverMatrix),
    hroots]

/-- `paley29Graph` and `nonVT29Graph` have identical Grover quantum walk characteristic polynomials.
-/
theorem groverMatrix_charpoly_paley29Graph_eq :
    paley29Graph.groverMatrix.charpoly = nonVT29Graph.groverMatrix.charpoly :=
  groverMatrix_charpoly_eq_of_isSRGWith paley29Graph_isSRGWith nonVT29Graph_isSRGWith
    (by decide) (by decide)

/-- Counterexample to the Preliminaries claim in `arXiv:2604.01507v1`: `nonVT29Graph` is a strongly
regular graph of prime order `29` (`srg(29, 14, 6, 7)`) that is neither vertex-transitive nor
isomorphic to any circulant graph over `ZMod 29`. -/
theorem counterexample_preliminaries_circulant :
    Nat.Prime 29 ∧ nonVT29Graph.IsSRGWith 29 14 6 7 ∧ ¬ nonVT29Graph.IsVertexTransitive ∧
      ¬ ∃ S : Finset (ZMod 29),
        Nonempty (nonVT29Graph ≃g SimpleGraph.circulantGraph (S : Set (ZMod 29))) :=
  ⟨by decide, nonVT29Graph_isSRGWith, not_isVertexTransitive_nonVT29Graph,
    not_exists_circulant_iso_nonVT29Graph⟩

/-- Counterexample to the main theorem of `arXiv:2604.01507v1`: `paley29Graph` and `nonVT29Graph`
are strongly regular graphs of prime order `29` and common degree `14 ≥ 6` having equal Grover
quantum walk characteristic polynomials, yet they are not isomorphic. -/
theorem counterexample_thm_main :
    Nat.Prime 29 ∧ 6 ≤ 14 ∧ paley29Graph.IsSRGWith 29 14 6 7 ∧
      nonVT29Graph.IsSRGWith 29 14 6 7 ∧
      paley29Graph.groverMatrix.charpoly = nonVT29Graph.groverMatrix.charpoly ∧
      IsEmpty (paley29Graph ≃g nonVT29Graph) :=
  ⟨by decide, by decide, paley29Graph_isSRGWith, nonVT29Graph_isSRGWith,
    groverMatrix_charpoly_paley29Graph_eq, isEmpty_iso_paley29Graph_nonVT29Graph⟩

end Papers.arxiv_2604_01507
