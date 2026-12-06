module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_14882.StarAndPendant

/-!
# Remark 1.5(b) and Counterexample to Literal Shifting Strictness

This module formalizes two results in standard Lean axioms:
1. **Remark 1.5(b)**: the connected `3`-graph `remark15G` on `5` vertices and the infinite family
   `remark15Family k m` (`𝒢_m^{(k)}`, `k ≥ 3`) of connected `k`-graphs that are not isomorphic to
   their `(u, v)`-shifts yet have identical matching polynomials and largest matching roots.
2. **Counterexample to literal Theorem 1.4 (`moreover`), Theorem 3.7 (`moreover`), Corollary 1.6,
   and the literal edge-deletion identity `𝕊_{uv}(H \ e) = 𝕊_{uv}(H) \ e`**: a connected `3`-graph
   `shiftCounterexample` on `Fin 7` satisfying every hypothesis of those literal statements while
   having `μ(𝕊_{01}(H), x) = μ(H, x) = x^7 - 5 x^4 + 2 x` and `λ(𝕊_{01}(H)) = λ(H)`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2605.14882»`:
- **Remark 1.5(b)**: `remark15G`, `isKGraph_remark15G`, `isConnected_remark15G`,
  `not_iso_shift_remark15G`, `matchingPoly_remark15G`, `matchingPoly_shift_remark15G`,
  `largestMatchingRoot_shift_remark15G`, `remark15BaseEdge`, `remark15PendantEdge`,
  `remark15Family`, `isKGraph_remark15Family`, `isConnected_remark15Family`,
  `not_iso_shift_remark15Family`, `matchingPoly_shift_remark15Family`,
  `largestMatchingRoot_shift_remark15Family`, `remark_1_5_b_family`.
- **`Fin 7` counterexample & refutations**: `shiftCounterexample`, `shiftCounterexampleE`,
  `shiftCounterexampleF`, `isKGraph_shiftCounterexample`, `isConnected_shiftCounterexample`,
  `not_iso_shift_shiftCounterexample`, `shiftCounterexample_e_mem`, `shiftCounterexample_f_mem`,
  `shiftCounterexample_disjoint`, `shiftCounterexample_shift_f_notMem`,
  `shiftCounterexample_deleteEdgeVerts_proper`, `matchingPoly_shiftCounterexample`,
  `matchingPoly_shift_shiftCounterexample`, `largestMatchingRoot_shift_shiftCounterexample`,
  `not_literal_thm_1_4_moreover`, `not_literal_thm_3_7_moreover`, `not_literal_cor_1_6`,
  `not_literal_cor_1_6_strong`, `not_literal_eq_shift_deleteEdge`.

## Source correspondence

- `arXiv:2605.14882v1`, Remark 1.5(b) (lines 744–766); Theorem 1.4 `moreover` (lines 723–725);
  Corollary 1.6 (lines 823–834); Theorem 3.7 `moreover` and equation at line 1296 (lines
  1273–1338).

## Formalization notes

- Refutes literal Theorem 1.4 (`moreover`), literal Theorem 3.7 (`moreover`), literal Corollary
  1.6, and the unguarded identity `𝕊_{uv}(H \ e) = 𝕊_{uv}(H) \ e` (line 1296) on the connected
  `3`-graph `shiftCounterexample` on `Fin 7`; see `README.md`.
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section SharedHelpers

variable {V : Type*}

private lemma matchingCount_eq_zero_of_forall_mem {H : Hypergraph V} {c : V}
    (hc : ∀ e ∈ E(H), c ∈ e) {r : ℕ} (hr : 2 ≤ r) : matchingCount H r = 0 := by
  have heq : {M | IsRMatching H r M} = ∅ := Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hM
    obtain ⟨hmatch, hfin, hcard⟩ := isRMatching_iff.mp hM
    obtain ⟨hsub, hpd⟩ := isMatching_iff.mp hmatch
    have hpos : 0 < M.ncard := by omega
    obtain ⟨e₁, he₁⟩ := (Set.ncard_pos hfin).mp hpos
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr he₁) hfin
    rw [Set.ncard_singleton, hcard] at hdiff
    have hpos₂ : 0 < (M \ {e₁}).ncard := by omega
    obtain ⟨e₂, he₂M, he₂ne⟩ := (Set.ncard_pos hfin.sdiff).mp hpos₂
    have hdisj : Disjoint e₁ e₂ := hpd he₁ he₂M (Ne.symm he₂ne)
    exact Set.disjoint_left.mp hdisj (hc e₁ (hsub he₁)) (hc e₂ (hsub he₂M))
  rw [matchingCount_def, heq, Set.ncard_empty]

private lemma matchingPoly_eq_of_forall_mem {k : ℕ} {H : Hypergraph V} {c : V}
    (hk : 1 ≤ k) (hord : k ≤ H.order) (hc : ∀ e ∈ E(H), c ∈ e) :
    matchingPoly k H = X ^ H.order - C (H.size : ℝ) * X ^ (H.order - k) := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (H.order + 1) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [matchingPoly_def, ← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
    simp only [matchingCount_zero, matchingCount_one, mul_zero, Nat.sub_zero, mul_one,
      Nat.zero_le, hord, ↓reduceIte, pow_zero, pow_one, Nat.cast_one, one_mul, map_one,
      neg_mul, map_neg]
    ring
  · intro r _ hrnot
    have hr2 : 2 ≤ r := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot; omega
    simp [matchingCount_eq_zero_of_forall_mem hc hr2]

private lemma matchingPoly_shift_eq_of_forall_mem {k : ℕ} {H : Hypergraph V} {u v c : V}
    (hcv : c ≠ v) (hc : ∀ e ∈ E(H), c ∈ e) :
    matchingPoly k (shiftHypergraph H u v) = matchingPoly k H := by
  have hcS : ∀ f ∈ E(shiftHypergraph H u v), c ∈ f := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_shiftHypergraph_edgeSet.mp hf
    classical
    rw [shiftEdge_def]; split_ifs
    · exact Or.inl ⟨hc e he, hcv⟩
    · exact hc e he
  have hmc : ∀ r : ℕ, matchingCount (shiftHypergraph H u v) r = matchingCount H r := fun r ↦ by
    match r with
    | 0 => simp
    | 1 => simp
    | r + 2 =>
      rw [matchingCount_eq_zero_of_forall_mem hcS (by omega),
        matchingCount_eq_zero_of_forall_mem hc (by omega)]
  rw [matchingPoly_def, matchingPoly_def, shiftHypergraph_order]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hmc r]

private lemma not_iso_of_two_ge_three_deg {G H : Hypergraph V} {a b c : V} (hab : a ≠ b)
    (ha : a ∈ V(H)) (hb : b ∈ V(H)) (hda : 3 ≤ H.degree a) (hdb : 3 ≤ H.degree b)
    (hG : ∀ x, x ≠ c → G.degree x ≤ 2) : ¬ Nonempty (G.Iso H) := by
  rintro ⟨φ⟩
  let x : V := φ.symm.apply ⟨a, ha⟩
  let y : V := φ.symm.apply ⟨b, hb⟩
  have hdx : 3 ≤ G.degree x := by simpa [x, Iso.degree_eq φ.symm ⟨a, ha⟩] using hda
  have hdy : 3 ≤ G.degree y := by simpa [y, Iso.degree_eq φ.symm ⟨b, hb⟩] using hdb
  have hxc : x = c := by_contra fun hne ↦ by linarith [hG x hne]
  have hyc : y = c := by_contra fun hne ↦ by linarith [hG y hne]
  have hxy : φ.symm.toEquiv ⟨a, ha⟩ = φ.symm.toEquiv ⟨b, hb⟩ :=
    Subtype.ext (hxc.trans hyc.symm)
  exact hab (congrArg Subtype.val (φ.symm.toEquiv.injective hxy))

private lemma ncard_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]

private lemma ncard_four_le {α : Type*} {a b c d : α} (s : Set α) (hs : s.Finite)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ s.ncard := by
  have hsub : ({a, b, c, d} : Set α) ⊆ s := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Set α).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]) (Set.toFinite _),
      ncard_triple hbc hbd hcd]
  exact hcard ▸ Set.ncard_le_ncard hsub hs

private lemma ncard_three_le {α : Type*} {a b c : α} (s : Set α) (hs : s.Finite)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ s.ncard := by
  have hsub : ({a, b, c} : Set α) ⊆ s := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact ncard_triple hab hac hbc ▸ Set.ncard_le_ncard hsub hs

private lemma not_disjoint_of_mem {α : Type*} {s t : Set α} (x : α) (hs : x ∈ s) (ht : x ∈ t) :
    ¬ Disjoint s t := fun hd ↦ Set.disjoint_left.mp hd hs ht

private lemma ne_of_mem_notMem {α : Type*} {s t : Set α} (x : α) (hs : x ∈ s) (ht : x ∉ t) :
    s ≠ t := fun h ↦ ht (h ▸ hs)

end SharedHelpers

section Remark15

/-- The `3`-graph `𝒢` from Remark 1.5(b) on `Fin 5`, with hyperedges
`{0, 1, 2}`, `{0, 1, 3}`, `{0, 2, 4}` (representing `{1, 2, 3}`, `{1, 2, 4}`, `{1, 3, 5}`). -/
@[nolint defsWithUnderscore]
def remark15G : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma remark15G_def :
    V(remark15G) = Set.univ ∧ E(remark15G) = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}} :=
  ⟨by rfl, by rfl⟩

@[simp] theorem remark15G_vertexSet : V(remark15G) = Set.univ := by rfl
@[simp] theorem remark15G_edgeSet : E(remark15G) = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}} := by rfl

private lemma remark15G_zero_mem : ∀ e ∈ E(remark15G), (0 : Fin 5) ∈ e := by
  rintro e (rfl | rfl | rfl) <;> simp

/-- `remark15G` is a finite `3`-uniform hypergraph (`3`-graph). -/
theorem isKGraph_remark15G : IsKGraph 3 remark15G := by
  refine isKGraph_iff.mpr ⟨Set.finite_univ, ?_⟩
  rw [isUniform_def]
  rintro e (rfl | rfl | rfl) <;> exact ⟨Set.toFinite _, ncard_triple (by decide) (by decide)
    (by decide)⟩

/-- `remark15G` is connected. -/
theorem isConnected_remark15G : remark15G.IsConnected := by
  refine ⟨⟨0, Set.mem_univ _⟩, fun x _ y _ ↦ ?_⟩
  have hreach : ∀ z : Fin 5, remark15G.VertReachable 0 z := fun z ↦ by
    fin_cases z
    · exact VertReachable.refl (Set.mem_univ _)
    · exact VertReachable.of_mem_edgeSet (e := {0, 1, 2}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 1, 2}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 1, 3}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 2, 4}) (by simp) (by simp) (by simp)
  exact (hreach x).symm.trans (hreach y)

private lemma shiftEdge_remark15G_e3 :
    shiftEdge remark15G 1 2 ({0, 2, 4} : Set (Fin 5)) = {0, 1, 4} := by
  have hnot : (({0, 2, 4} : Set (Fin 5)) \ {2}) ∪ {1} ∉ E(remark15G) := by
    rintro (h | h | h)
    · have h4 : (4 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) := h ▸ Or.inl ⟨by simp, by decide⟩
      simp at h4
    · have h4 : (4 : Fin 5) ∈ ({0, 1, 3} : Set (Fin 5)) := h ▸ Or.inl ⟨by simp, by decide⟩
      simp at h4
    · have h1 : (1 : Fin 5) ∈ ({0, 2, 4} : Set (Fin 5)) := h ▸ Or.inr rfl
      simp at h1
  rw [shiftEdge_def]
  split_ifs with hc
  · ext x; fin_cases x <;> simp
  · exact (hc ⟨Set.mem_univ _, by simp, by simp, hnot⟩).elim

/-- `remark15G` is not isomorphic to its `(1, 2)`-shift (representing `𝕊_{23}(𝒢)`). -/
theorem not_iso_shift_remark15G :
    ¬ Nonempty (remark15G.Iso (shiftHypergraph remark15G 1 2)) := by
  let S := shiftHypergraph remark15G 1 2
  have he1 : ({0, 1, 2} : Set (Fin 5)) ∈ E(S) :=
    mem_shiftHypergraph_edgeSet.mpr ⟨{0, 1, 2}, by simp, shiftEdge_of_mem_left (by simp)⟩
  have he2 : ({0, 1, 3} : Set (Fin 5)) ∈ E(S) :=
    mem_shiftHypergraph_edgeSet.mpr ⟨{0, 1, 3}, by simp, shiftEdge_of_mem_left (by simp)⟩
  have he3 : ({0, 1, 4} : Set (Fin 5)) ∈ E(S) :=
    mem_shiftHypergraph_edgeSet.mpr ⟨{0, 2, 4}, by simp, shiftEdge_remark15G_e3⟩
  have h12 : ({0, 1, 2} : Set (Fin 5)) ≠ {0, 1, 3} :=
    ne_of_mem_notMem (2 : Fin 5) (by simp) (by simp)
  have h13 : ({0, 1, 2} : Set (Fin 5)) ≠ {0, 1, 4} :=
    ne_of_mem_notMem (2 : Fin 5) (by simp) (by simp)
  have h23 : ({0, 1, 3} : Set (Fin 5)) ≠ {0, 1, 4} :=
    ne_of_mem_notMem (3 : Fin 5) (by simp) (by simp)
  have hd0 : 3 ≤ S.degree 0 := ncard_three_le _ (Set.toFinite _) ⟨he1, by simp⟩ ⟨he2, by simp⟩
    ⟨he3, by simp⟩ h12 h13 h23
  have hd1 : 3 ≤ S.degree 1 := ncard_three_le _ (Set.toFinite _) ⟨he1, by simp⟩ ⟨he2, by simp⟩
    ⟨he3, by simp⟩ h12 h13 h23
  refine not_iso_of_two_ge_three_deg (a := (0 : Fin 5)) (b := 1) (c := 0) (by decide)
    (by simp) (by simp) hd0 hd1 fun x hx ↦ ?_
  have hsub : remark15G.incEdges x ⊆ {{0, 1, 2}, {0, 1, 3}} ∨
      remark15G.incEdges x ⊆ {{0, 1, 2}, {0, 2, 4}} := by
    fin_cases x
    · exact (hx rfl).elim
    · left; rintro e ⟨rfl | rfl | rfl, hmem⟩ <;> simp at hmem ⊢
    · right; rintro e ⟨rfl | rfl | rfl, hmem⟩ <;> simp at hmem ⊢
    · left; rintro e ⟨rfl | rfl | rfl, hmem⟩ <;> simp at hmem ⊢
    · right; rintro e ⟨rfl | rfl | rfl, hmem⟩ <;> simp at hmem ⊢
  rw [degree_def]
  rcases hsub with hs | hs <;> exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
    (Set.ncard_insert_le _ _ |>.trans (by simp))

/-- The matching polynomial of `remark15G` is `X^5 - 3 X^2`. -/
theorem matchingPoly_remark15G :
    matchingPoly 3 remark15G = X ^ 5 - C 3 * X ^ 2 := by
  have hord : remark15G.order = 5 := by simp [order_def]
  have hsize : remark15G.size = 3 := by
    rw [size_def, remark15G_edgeSet]
    exact ncard_triple (ne_of_mem_notMem (2 : Fin 5) (by simp) (by simp))
      (ne_of_mem_notMem (1 : Fin 5) (by simp) (by simp))
      (ne_of_mem_notMem (1 : Fin 5) (by simp) (by simp))
  rw [matchingPoly_eq_of_forall_mem (c := (0 : Fin 5)) (by omega) (by omega) remark15G_zero_mem,
    hord, hsize]
  norm_num

/-- The `(1, 2)`-shift of `remark15G` has the same matching polynomial `X^5 - 3 X^2`. -/
theorem matchingPoly_shift_remark15G :
    matchingPoly 3 (shiftHypergraph remark15G 1 2) = X ^ 5 - C 3 * X ^ 2 := by
  rw [matchingPoly_shift_eq_of_forall_mem (c := (0 : Fin 5)) (by decide) remark15G_zero_mem,
    matchingPoly_remark15G]

/-- `remark15G` and its `(1, 2)`-shift have the same largest matching root. -/
theorem largestMatchingRoot_shift_remark15G :
    largestMatchingRoot 3 (shiftHypergraph remark15G 1 2) = largestMatchingRoot 3 remark15G := by
  rw [largestMatchingRoot_def, largestMatchingRoot_def, matchingPoly_shift_remark15G,
    matchingPoly_remark15G]

private def remark15Core : Fin 3 → Set (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 3}
  | 2 => {0, 2, 4}

/-- Vertex type for the infinite Remark 1.5(b) family `𝒢_m^{(k)}`. -/
@[nolint defsWithUnderscore]
abbrev Remark15Vert (k m : ℕ) : Type :=
  Fin 5 ⊕ (Fin 3 × Fin (k - 3)) ⊕ (Fin m × Fin (k - 1))

/-- The `i`-th expanded base edge of `remark15Family k m`, obtained from the `i`-th edge of
`remark15G` by adding `k - 3` new degree-`1` vertices. -/
@[nolint defsWithUnderscore]
def remark15BaseEdge (k m : ℕ) (i : Fin 3) : Set (Remark15Vert k m) :=
  (Sum.inl '' remark15Core i) ∪ Set.range (fun j : Fin (k - 3) ↦ Sum.inr (Sum.inl (i, j)))

private lemma remark15BaseEdge_eq_core (k m : ℕ) (i : Fin 3) :
    remark15BaseEdge k m i =
      (Sum.inl '' remark15Core i) ∪ Set.range (fun j : Fin (k - 3) ↦ Sum.inr (Sum.inl (i, j))) :=
  rfl

lemma remark15BaseEdge_def (k m : ℕ) (i : Fin 3) :
    remark15BaseEdge k m i =
      (Sum.inl '' (match i with
        | 0 => ({0, 1, 2} : Set (Fin 5))
        | 1 => {0, 1, 3}
        | 2 => {0, 2, 4})) ∪
        Set.range (fun j : Fin (k - 3) ↦ Sum.inr (Sum.inl (i, j))) := by
  fin_cases i <;> rfl

/-- The `p`-th pendant edge of `remark15Family k m` attached at `Sum.inl 0`. -/
@[nolint defsWithUnderscore]
def remark15PendantEdge (k m : ℕ) (p : Fin m) : Set (Remark15Vert k m) :=
  insert (Sum.inl 0) (Set.range (fun j : Fin (k - 1) ↦ Sum.inr (Sum.inr (p, j))))

lemma remark15PendantEdge_def (k m : ℕ) (p : Fin m) :
    remark15PendantEdge k m p =
      insert (Sum.inl 0) (Set.range (fun j : Fin (k - 1) ↦ Sum.inr (Sum.inr (p, j)))) := by rfl

/-- The infinite family `𝒢_m^{(k)}` of connected `k`-graphs from Remark 1.5(b) (`k ≥ 3`),
obtained from `remark15G` by adding `k - 3` new vertices to each of the `3` base edges and
attaching `m` pendant edges at vertex `Sum.inl 0`. -/
@[nolint defsWithUnderscore]
def remark15Family (k m : ℕ) : Hypergraph (Remark15Vert k m) where
  vertexSet := Set.univ
  edgeSet := Set.range (remark15BaseEdge k m) ∪ Set.range (remark15PendantEdge k m)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma remark15Family_def (k m : ℕ) :
    V(remark15Family k m) = Set.univ ∧
      E(remark15Family k m) =
        Set.range (remark15BaseEdge k m) ∪ Set.range (remark15PendantEdge k m) := ⟨by rfl, by rfl⟩

@[simp] theorem remark15Family_vertexSet (k m : ℕ) : V(remark15Family k m) = Set.univ := by rfl
@[simp] theorem remark15Family_edgeSet (k m : ℕ) :
    E(remark15Family k m) =
      Set.range (remark15BaseEdge k m) ∪ Set.range (remark15PendantEdge k m) := by rfl

private lemma mem_remark15BaseEdge_inl (k m : ℕ) (i : Fin 3) (x : Fin 5) :
    (Sum.inl x : Remark15Vert k m) ∈ remark15BaseEdge k m i ↔ x ∈ remark15Core i := by
  simp [remark15BaseEdge_eq_core]

private lemma mem_remark15PendantEdge_inl (k m : ℕ) (p : Fin m) (x : Fin 5) :
    (Sum.inl x : Remark15Vert k m) ∈ remark15PendantEdge k m p ↔ x = 0 := by
  simp [remark15PendantEdge_def]

private lemma remark15Family_zero_mem (k m : ℕ) :
    ∀ e ∈ E(remark15Family k m), (Sum.inl 0 : Remark15Vert k m) ∈ e := by
  rintro _ (⟨i, rfl⟩ | ⟨p, rfl⟩)
  · rw [mem_remark15BaseEdge_inl]; fin_cases i <;> simp [remark15Core]
  · exact (mem_remark15PendantEdge_inl k m p 0).mpr rfl

/-- For `3 ≤ k`, `remark15Family k m` is a `k`-graph. -/
theorem isKGraph_remark15Family {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    IsKGraph k (remark15Family k m) := by
  refine isKGraph_iff.mpr ⟨Set.finite_univ, ?_⟩
  rw [isUniform_def]
  rintro _ (⟨i, rfl⟩ | ⟨p, rfl⟩)
  · refine ⟨Set.toFinite _, ?_⟩
    rw [remark15BaseEdge_eq_core]
    have hdisj : Disjoint (Sum.inl '' remark15Core i : Set (Remark15Vert k m))
        (Set.range (fun j : Fin (k - 3) ↦ Sum.inr (Sum.inl (i, j)))) := by
      rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩; cases h
    have hinj : Function.Injective (fun j : Fin (k - 3) ↦
        (Sum.inr (Sum.inl (i, j)) : Remark15Vert k m)) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inl_injective (Sum.inr_injective h))).2
    have hcore : (remark15Core i).ncard = 3 := by
      fin_cases i <;> exact ncard_triple (by decide) (by decide) (by decide)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective, hcore,
      Set.ncard_range_of_injective hinj, Nat.card_fin]
    omega
  · refine ⟨Set.toFinite _, ?_⟩
    rw [remark15PendantEdge_def]
    have hinj : Function.Injective (fun j : Fin (k - 1) ↦
        (Sum.inr (Sum.inr (p, j)) : Remark15Vert k m)) :=
      fun _ _ h ↦ (Prod.mk.inj (Sum.inr_injective (Sum.inr_injective h))).2
    rw [Set.ncard_insert_of_notMem (by rintro ⟨_, h⟩; cases h) (Set.toFinite _),
      Set.ncard_range_of_injective hinj, Nat.card_fin]
    omega

/-- `remark15Family k m` is connected for all `k, m : ℕ`. -/
theorem isConnected_remark15Family (k m : ℕ) : (remark15Family k m).IsConnected := by
  refine ⟨⟨Sum.inl 0, Set.mem_univ _⟩, fun x _ y _ ↦ ?_⟩
  have hreach : ∀ z : Remark15Vert k m, (remark15Family k m).VertReachable (Sum.inl 0) z := by
    rintro (a | ⟨i, j⟩ | ⟨p, j⟩)
    · fin_cases a
      · exact VertReachable.refl (Set.mem_univ _)
      · exact VertReachable.of_mem_edgeSet (e := remark15BaseEdge k m 0)
          (Or.inl ⟨0, rfl⟩) ((mem_remark15BaseEdge_inl k m 0 0).mpr (by simp [remark15Core]))
          ((mem_remark15BaseEdge_inl k m 0 1).mpr (by simp [remark15Core]))
      · exact VertReachable.of_mem_edgeSet (e := remark15BaseEdge k m 0)
          (Or.inl ⟨0, rfl⟩) ((mem_remark15BaseEdge_inl k m 0 0).mpr (by simp [remark15Core]))
          ((mem_remark15BaseEdge_inl k m 0 2).mpr (by simp [remark15Core]))
      · exact VertReachable.of_mem_edgeSet (e := remark15BaseEdge k m 1)
          (Or.inl ⟨1, rfl⟩) ((mem_remark15BaseEdge_inl k m 1 0).mpr (by simp [remark15Core]))
          ((mem_remark15BaseEdge_inl k m 1 3).mpr (by simp [remark15Core]))
      · exact VertReachable.of_mem_edgeSet (e := remark15BaseEdge k m 2)
          (Or.inl ⟨2, rfl⟩) ((mem_remark15BaseEdge_inl k m 2 0).mpr (by simp [remark15Core]))
          ((mem_remark15BaseEdge_inl k m 2 4).mpr (by simp [remark15Core]))
    · exact VertReachable.of_mem_edgeSet (e := remark15BaseEdge k m i) (Or.inl ⟨i, rfl⟩)
        (remark15Family_zero_mem k m _ (Or.inl ⟨i, rfl⟩)) (Or.inr ⟨j, rfl⟩)
    · exact VertReachable.of_mem_edgeSet (e := remark15PendantEdge k m p) (Or.inr ⟨p, rfl⟩)
        (remark15Family_zero_mem k m _ (Or.inr ⟨p, rfl⟩)) (Or.inr ⟨j, rfl⟩)
  exact (hreach x).symm.trans (hreach y)

/-- `remark15Family k m` is not isomorphic to its `(Sum.inl 1, Sum.inl 2)`-shift. -/
theorem not_iso_shift_remark15Family (k m : ℕ) :
    ¬ Nonempty ((remark15Family k m).Iso
      (shiftHypergraph (remark15Family k m) (Sum.inl 1) (Sum.inl 2))) := by
  let H := remark15Family k m
  let S := shiftHypergraph H (Sum.inl 1) (Sum.inl 2)
  let e₀ := remark15BaseEdge k m 0
  let e₁ := remark15BaseEdge k m 1
  let e₂ := remark15BaseEdge k m 2
  let e₂' := (e₂ \ {Sum.inl 2}) ∪ {Sum.inl 1}
  have he₂_shift : shiftEdge H (Sum.inl 1) (Sum.inl 2) e₂ = e₂' := by
    have hnot : e₂' ∉ E(H) := by
      rintro (⟨i, hi⟩ | ⟨p, hp⟩)
      · have h1 : (Sum.inl 1 : Remark15Vert k m) ∈ remark15BaseEdge k m i :=
          hi ▸ Or.inr rfl
        have h4 : (Sum.inl 4 : Remark15Vert k m) ∈ remark15BaseEdge k m i :=
          hi ▸ Or.inl ⟨(mem_remark15BaseEdge_inl k m 2 4).mpr (by simp [remark15Core]), by simp⟩
        rw [mem_remark15BaseEdge_inl] at h1 h4
        fin_cases i <;> simp [remark15Core] at h1 h4
      · have h1 : (Sum.inl 1 : Remark15Vert k m) ∈ remark15PendantEdge k m p :=
          hp ▸ Or.inr rfl
        rw [mem_remark15PendantEdge_inl] at h1
        exact absurd h1 (by decide)
    classical
    rw [shiftEdge_def]
    refine ite_eq_left_iff.mpr fun hc ↦ (hc ⟨Set.mem_univ _,
      (mem_remark15BaseEdge_inl k m 2 2).mpr (by simp [remark15Core]),
      fun h1 ↦ by simp [e₂, mem_remark15BaseEdge_inl, remark15Core] at h1, hnot⟩).elim
  have hS0 : e₀ ∈ E(S) := mem_shiftHypergraph_edgeSet.mpr ⟨e₀, Or.inl ⟨0, rfl⟩,
    shiftEdge_of_mem_left ((mem_remark15BaseEdge_inl k m 0 1).mpr (by simp [remark15Core]))⟩
  have hS1 : e₁ ∈ E(S) := mem_shiftHypergraph_edgeSet.mpr ⟨e₁, Or.inl ⟨1, rfl⟩,
    shiftEdge_of_mem_left ((mem_remark15BaseEdge_inl k m 1 1).mpr (by simp [remark15Core]))⟩
  have hS2 : e₂' ∈ E(S) := mem_shiftHypergraph_edgeSet.mpr ⟨e₂, Or.inl ⟨2, rfl⟩, he₂_shift⟩
  have h01 : e₀ ≠ e₁ := fun h ↦ by
    have : (Sum.inl 2 : Remark15Vert k m) ∈ e₁ :=
      h ▸ (mem_remark15BaseEdge_inl k m 0 2).mpr (by simp [remark15Core])
    simp [e₁, mem_remark15BaseEdge_inl, remark15Core] at this
  have h02 : e₀ ≠ e₂' := fun h ↦ by
    have : (Sum.inl 4 : Remark15Vert k m) ∈ e₀ :=
      h.symm ▸ Or.inl ⟨(mem_remark15BaseEdge_inl k m 2 4).mpr (by simp [remark15Core]), by simp⟩
    simp [e₀, mem_remark15BaseEdge_inl, remark15Core] at this
  have h12 : e₁ ≠ e₂' := fun h ↦ by
    have : (Sum.inl 4 : Remark15Vert k m) ∈ e₁ :=
      h.symm ▸ Or.inl ⟨(mem_remark15BaseEdge_inl k m 2 4).mpr (by simp [remark15Core]), by simp⟩
    simp [e₁, mem_remark15BaseEdge_inl, remark15Core] at this
  have h0_mem : (Sum.inl 0 : Remark15Vert k m) ∈ e₀ ∧ (Sum.inl 0 : Remark15Vert k m) ∈ e₁ ∧
      (Sum.inl 0 : Remark15Vert k m) ∈ e₂' :=
    ⟨remark15Family_zero_mem k m _ (Or.inl ⟨0, rfl⟩),
      remark15Family_zero_mem k m _ (Or.inl ⟨1, rfl⟩),
      Or.inl ⟨remark15Family_zero_mem k m _ (Or.inl ⟨2, rfl⟩), by simp⟩⟩
  have h1_mem : (Sum.inl 1 : Remark15Vert k m) ∈ e₀ ∧ (Sum.inl 1 : Remark15Vert k m) ∈ e₁ ∧
      (Sum.inl 1 : Remark15Vert k m) ∈ e₂' :=
    ⟨(mem_remark15BaseEdge_inl k m 0 1).mpr (by simp [remark15Core]),
      (mem_remark15BaseEdge_inl k m 1 1).mpr (by simp [remark15Core]), Or.inr rfl⟩
  have hd0 : 3 ≤ S.degree (Sum.inl 0) :=
    ncard_three_le _ (Set.toFinite _) ⟨hS0, h0_mem.1⟩ ⟨hS1, h0_mem.2.1⟩ ⟨hS2, h0_mem.2.2⟩
      h01 h02 h12
  have hd1 : 3 ≤ S.degree (Sum.inl 1) :=
    ncard_three_le _ (Set.toFinite _) ⟨hS0, h1_mem.1⟩ ⟨hS1, h1_mem.2.1⟩ ⟨hS2, h1_mem.2.2⟩
      h01 h02 h12
  refine not_iso_of_two_ge_three_deg (a := (Sum.inl 0 : Remark15Vert k m))
    (b := Sum.inl 1) (c := Sum.inl 0) (by simp) (by simp) (by simp) hd0 hd1 ?_
  rintro (a | ⟨i, j⟩ | ⟨p, j⟩) hx
  · have hsub : H.incEdges (Sum.inl a) ⊆ {e₀, e₁} ∨ H.incEdges (Sum.inl a) ⊆ {e₀, e₂} := by
      fin_cases a
      · exact (hx rfl).elim
      · left; rintro _ ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, hmem⟩
        · rw [mem_remark15BaseEdge_inl] at hmem
          fin_cases i <;> simp [remark15Core, e₀, e₁] at hmem ⊢
        · rw [mem_remark15PendantEdge_inl] at hmem; exact absurd hmem (by decide)
      · right; rintro _ ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, hmem⟩
        · rw [mem_remark15BaseEdge_inl] at hmem
          fin_cases i <;> simp [remark15Core, e₀, e₂] at hmem ⊢
        · rw [mem_remark15PendantEdge_inl] at hmem; exact absurd hmem (by decide)
      · left; rintro _ ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, hmem⟩
        · rw [mem_remark15BaseEdge_inl] at hmem
          fin_cases i <;> simp [remark15Core, e₀, e₁] at hmem ⊢
        · rw [mem_remark15PendantEdge_inl] at hmem; exact absurd hmem (by decide)
      · right; rintro _ ⟨⟨i, rfl⟩ | ⟨p, rfl⟩, hmem⟩
        · rw [mem_remark15BaseEdge_inl] at hmem
          fin_cases i <;> simp [remark15Core, e₀, e₂] at hmem ⊢
        · rw [mem_remark15PendantEdge_inl] at hmem; exact absurd hmem (by decide)
    rw [degree_def]
    rcases hsub with hs | hs <;> exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _ |>.trans (by simp))
  · have hsub : H.incEdges (Sum.inr (Sum.inl (i, j))) ⊆ {remark15BaseEdge k m i} := by
      rintro _ ⟨⟨i', rfl⟩ | ⟨p, rfl⟩, hmem⟩
      · rcases hmem with ⟨_, _, h⟩ | ⟨_, h⟩
        · cases h
        · obtain rfl := (Prod.mk.inj (Sum.inl_injective (Sum.inr_injective h))).1; rfl
      · rcases hmem with h | ⟨_, h⟩ <;> cases h
    rw [degree_def]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · have hsub : H.incEdges (Sum.inr (Sum.inr (p, j))) ⊆ {remark15PendantEdge k m p} := by
      rintro _ ⟨⟨i, rfl⟩ | ⟨p', rfl⟩, hmem⟩
      · rcases hmem with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      · rcases hmem with h | ⟨_, h⟩
        · cases h
        · obtain rfl := (Prod.mk.inj (Sum.inr_injective (Sum.inr_injective h))).1; rfl
    rw [degree_def]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)

/-- `remark15Family k m` and its `(Sum.inl 1, Sum.inl 2)`-shift have identical matching
polynomials. -/
theorem matchingPoly_shift_remark15Family (k m : ℕ) :
    matchingPoly k (shiftHypergraph (remark15Family k m) (Sum.inl 1) (Sum.inl 2)) =
      matchingPoly k (remark15Family k m) :=
  matchingPoly_shift_eq_of_forall_mem (c := (Sum.inl 0 : Remark15Vert k m))
    (by simp) (remark15Family_zero_mem k m)

/-- `remark15Family k m` and its `(Sum.inl 1, Sum.inl 2)`-shift have equal largest matching
roots. -/
theorem largestMatchingRoot_shift_remark15Family (k m : ℕ) :
    largestMatchingRoot k (shiftHypergraph (remark15Family k m) (Sum.inl 1) (Sum.inl 2)) =
      largestMatchingRoot k (remark15Family k m) := by
  rw [largestMatchingRoot_def, largestMatchingRoot_def, matchingPoly_shift_remark15Family k m]

/-- Bundled Remark 1.5(b) infinite family statement for `3 ≤ k` and `m : ℕ`: `remark15Family k m`
is a connected `k`-graph that is non-isomorphic to its `(Sum.inl 1, Sum.inl 2)`-shift yet shares
the same matching polynomial and largest matching root. -/
theorem remark_1_5_b_family {k : ℕ} (hk : 3 ≤ k) (m : ℕ) :
    IsKGraph k (remark15Family k m) ∧
      (remark15Family k m).IsConnected ∧
      ¬ Nonempty ((remark15Family k m).Iso
        (shiftHypergraph (remark15Family k m) (Sum.inl 1) (Sum.inl 2))) ∧
      matchingPoly k (shiftHypergraph (remark15Family k m) (Sum.inl 1) (Sum.inl 2)) =
        matchingPoly k (remark15Family k m) ∧
      largestMatchingRoot k (shiftHypergraph (remark15Family k m) (Sum.inl 1) (Sum.inl 2)) =
        largestMatchingRoot k (remark15Family k m) :=
  ⟨isKGraph_remark15Family hk m, isConnected_remark15Family k m,
    not_iso_shift_remark15Family k m, matchingPoly_shift_remark15Family k m,
    largestMatchingRoot_shift_remark15Family k m⟩

end Remark15

section ShiftingCounterexample

/-- Connected `3`-graph on `Fin 7` with edges `{0, 3, 4}`, `{1, 3, 4}`, `{0, 5, 6}`, `{1, 2, 5}`,
and `{0, 1, 2}`, refuting the literal `moreover` clauses of Theorem 1.4 and Theorem 3.7, literal
Corollary 1.6, and the unguarded deletion-shift identity. -/
@[nolint defsWithUnderscore]
def shiftCounterexample : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {{0, 3, 4}, {1, 3, 4}, {0, 5, 6}, {1, 2, 5}, {0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma shiftCounterexample_def :
    V(shiftCounterexample) = Set.univ ∧
      E(shiftCounterexample) = {{0, 3, 4}, {1, 3, 4}, {0, 5, 6}, {1, 2, 5}, {0, 1, 2}} :=
  ⟨by rfl, by rfl⟩

@[simp] theorem shiftCounterexample_vertexSet : V(shiftCounterexample) = Set.univ := by rfl
@[simp] theorem shiftCounterexample_edgeSet :
    E(shiftCounterexample) = {{0, 3, 4}, {1, 3, 4}, {0, 5, 6}, {1, 2, 5}, {0, 1, 2}} := by rfl

/-- The witness edge `e = {0, 3, 4} ∈ E_H(0) \ E_H(1)` in `shiftCounterexample`. -/
@[nolint defsWithUnderscore]
def shiftCounterexampleE : Set (Fin 7) := {0, 3, 4}
lemma shiftCounterexample_e_def : shiftCounterexampleE = {0, 3, 4} := by rfl

/-- The witness edge `f = {1, 2, 5} ∈ E_H(1) \ E_H(0)` in `shiftCounterexample`. -/
@[nolint defsWithUnderscore]
def shiftCounterexampleF : Set (Fin 7) := {1, 2, 5}
lemma shiftCounterexample_f_def : shiftCounterexampleF = {1, 2, 5} := by rfl

/-- `shiftCounterexample` is a finite `3`-uniform hypergraph (`3`-graph). -/
theorem isKGraph_shiftCounterexample : IsKGraph 3 shiftCounterexample := by
  refine isKGraph_iff.mpr ⟨Set.finite_univ, ?_⟩
  rw [isUniform_def]
  rintro e (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨Set.toFinite _, ncard_triple (by decide) (by decide) (by decide)⟩

/-- `shiftCounterexample` is connected. -/
theorem isConnected_shiftCounterexample : shiftCounterexample.IsConnected := by
  refine ⟨⟨0, Set.mem_univ _⟩, fun x _ y _ ↦ ?_⟩
  have hreach : ∀ z : Fin 7, shiftCounterexample.VertReachable 0 z := fun z ↦ by
    fin_cases z
    · exact VertReachable.refl (Set.mem_univ _)
    · exact VertReachable.of_mem_edgeSet (e := {0, 1, 2}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 1, 2}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 3, 4}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 3, 4}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 5, 6}) (by simp) (by simp) (by simp)
    · exact VertReachable.of_mem_edgeSet (e := {0, 5, 6}) (by simp) (by simp) (by simp)
  exact (hreach x).symm.trans (hreach y)

private lemma shiftEdge_counter_e2 :
    shiftEdge shiftCounterexample 0 1 ({1, 3, 4} : Set (Fin 7)) = {1, 3, 4} := by
  have hmem : (({1, 3, 4} : Set (Fin 7)) \ {1}) ∪ {0} ∈ E(shiftCounterexample) := by
    have heq : (({1, 3, 4} : Set (Fin 7)) \ {1}) ∪ {0} = {0, 3, 4} := by
      ext x; fin_cases x <;> simp
    rw [heq]; simp
  rw [shiftEdge_def]
  split_ifs with h
  · exact (h.2.2.2 hmem).elim
  · rfl

private lemma shiftEdge_counter_f :
    shiftEdge shiftCounterexample 0 1 shiftCounterexampleF = {0, 2, 5} := by
  have heq : (({1, 2, 5} : Set (Fin 7)) \ {1}) ∪ {0} = {0, 2, 5} := by
    ext x; fin_cases x <;> simp
  have hnot : (({1, 2, 5} : Set (Fin 7)) \ {1}) ∪ {0} ∉ E(shiftCounterexample) := by
    rw [heq]; rintro (h | h | h | h | h)
    · exact ne_of_mem_notMem (2 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (2 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (5 : Fin 7) (by simp) (by simp) h
  rw [shiftCounterexample_f_def, shiftEdge_def]
  split_ifs with hc
  · exact heq
  · exact (hc ⟨Set.mem_univ _, by simp, by simp, hnot⟩).elim

private lemma shiftCounterexample_shift_edgeSet :
    E(shiftHypergraph shiftCounterexample 0 1) =
      {{0, 3, 4}, {1, 3, 4}, {0, 5, 6}, {0, 2, 5}, {0, 1, 2}} := by
  ext f
  simp only [mem_shiftHypergraph_edgeSet, shiftCounterexample_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · left; exact shiftEdge_of_mem_left (by simp)
    · right; left; exact shiftEdge_counter_e2
    · right; right; left; exact shiftEdge_of_mem_left (by simp)
    · right; right; right; left; exact shiftEdge_counter_f
    · right; right; right; right; exact shiftEdge_of_mem_left (by simp)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{0, 3, 4}, Or.inl rfl, shiftEdge_of_mem_left (by simp)⟩
    · exact ⟨{1, 3, 4}, Or.inr (Or.inl rfl), shiftEdge_counter_e2⟩
    · exact ⟨{0, 5, 6}, Or.inr (Or.inr (Or.inl rfl)), shiftEdge_of_mem_left (by simp)⟩
    · exact ⟨{1, 2, 5}, Or.inr (Or.inr (Or.inr (Or.inl rfl))), shiftEdge_counter_f⟩
    · exact ⟨{0, 1, 2}, Or.inr (Or.inr (Or.inr (Or.inr rfl))), shiftEdge_of_mem_left (by simp)⟩

/-- `shiftCounterexample` is not isomorphic to its `(0, 1)`-shift: vertex `0` has degree `4`
after shifting, whereas every vertex of `shiftCounterexample` has degree at most `3`. -/
theorem not_iso_shift_shiftCounterexample :
    ¬ Nonempty (shiftCounterexample.Iso (shiftHypergraph shiftCounterexample 0 1)) := by
  let S := shiftHypergraph shiftCounterexample 0 1
  have hne1 : ({0, 3, 4} : Set (Fin 7)) ≠ {0, 5, 6} :=
    ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp)
  have hne2 : ({0, 3, 4} : Set (Fin 7)) ≠ {0, 2, 5} :=
    ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp)
  have hne3 : ({0, 3, 4} : Set (Fin 7)) ≠ {0, 1, 2} :=
    ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp)
  have hne4 : ({0, 5, 6} : Set (Fin 7)) ≠ {0, 2, 5} :=
    ne_of_mem_notMem (6 : Fin 7) (by simp) (by simp)
  have hne5 : ({0, 5, 6} : Set (Fin 7)) ≠ {0, 1, 2} :=
    ne_of_mem_notMem (6 : Fin 7) (by simp) (by simp)
  have hne6 : ({0, 2, 5} : Set (Fin 7)) ≠ {0, 1, 2} :=
    ne_of_mem_notMem (5 : Fin 7) (by simp) (by simp)
  have hd0 : 4 ≤ S.degree 0 := by
    rw [degree_def]
    refine ncard_four_le _ (Set.toFinite _) ?_ ?_ ?_ ?_ hne1 hne2 hne3 hne4 hne5 hne6 <;>
      exact ⟨by simp [S, shiftCounterexample_shift_edgeSet], by simp⟩
  have hmax : ∀ x : Fin 7, shiftCounterexample.degree x ≤ 3 := fun x ↦ by
    have hsub : shiftCounterexample.incEdges x ⊆ {{0, 3, 4}, {0, 5, 6}, {0, 1, 2}} ∨
        shiftCounterexample.incEdges x ⊆ {{1, 3, 4}, {1, 2, 5}, {0, 1, 2}} ∨
        shiftCounterexample.incEdges x ⊆ {{0, 3, 4}, {1, 3, 4}} ∨
        shiftCounterexample.incEdges x ⊆ {{0, 5, 6}, {1, 2, 5}} := by
      fin_cases x
      · left; rintro e ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · right; left; rintro e ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · right; left; rintro e ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · right; right; left; rintro e ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · right; right; left; rintro e ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · right; right; right; rintro e ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
      · right; right; right; rintro e ⟨rfl | rfl | rfl | rfl | rfl, h⟩ <;> simp at h ⊢
    rw [degree_def]
    rcases hsub with hs | hs | hs | hs
    · exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by
          have := Set.ncard_insert_le ({0, 5, 6} : Set (Fin 7)) {{0, 1, 2}}
          simp at this; omega))
    · exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by
          have := Set.ncard_insert_le ({1, 2, 5} : Set (Fin 7)) {{0, 1, 2}}
          simp at this; omega))
    · exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
    · exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
  rintro ⟨φ⟩
  have h0S : (0 : Fin 7) ∈ V(S) := by simp [S]
  have hdeg : S.degree 0 = shiftCounterexample.degree (φ.symm.apply ⟨0, h0S⟩) :=
    (Iso.degree_eq φ.symm ⟨0, h0S⟩).symm
  have hle := hmax (φ.symm.apply ⟨0, h0S⟩)
  omega

/-- `shiftCounterexampleE` is incident to `0` and not incident to `1`. -/
theorem shiftCounterexample_e_mem :
    shiftCounterexampleE ∈ shiftCounterexample.incEdges 0 ∧
      shiftCounterexampleE ∉ shiftCounterexample.incEdges 1 := by
  simp [shiftCounterexample_e_def, mem_incEdges_iff]

/-- `shiftCounterexampleF` is incident to `1` and not incident to `0`. -/
theorem shiftCounterexample_f_mem :
    shiftCounterexampleF ∈ shiftCounterexample.incEdges 1 ∧
      shiftCounterexampleF ∉ shiftCounterexample.incEdges 0 := by
  simp [shiftCounterexample_f_def, mem_incEdges_iff]

/-- `shiftCounterexampleE` and `shiftCounterexampleF` are vertex-disjoint. -/
theorem shiftCounterexample_disjoint : Disjoint shiftCounterexampleE shiftCounterexampleF := by
  rw [shiftCounterexample_e_def, shiftCounterexample_f_def, Set.disjoint_left]
  intro x hx; fin_cases x <;> simp at hx ⊢

/-- The shifted edge `shiftEdge shiftCounterexample 0 1 shiftCounterexampleF = {0, 2, 5}` is not
an edge of `shiftCounterexample`. -/
theorem shiftCounterexample_shift_f_notMem :
    shiftEdge shiftCounterexample 0 1 shiftCounterexampleF ∉ E(shiftCounterexample) := by
  rw [shiftEdge_counter_f]
  rintro (h | h | h | h | h)
  · exact ne_of_mem_notMem (2 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (2 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (5 : Fin 7) (by simp) (by simp) h

/-- `𝕊_{01}(H) - e` is a proper spanning subhypergraph of `H - e` for `H = shiftCounterexample`
and `e = {0, 3, 4}`. -/
theorem shiftCounterexample_deleteEdgeVerts_proper :
    IsProperSpanningSubhypergraph
      (deleteEdgeVerts (shiftHypergraph shiftCounterexample 0 1) shiftCounterexampleE)
      (deleteEdgeVerts shiftCounterexample shiftCounterexampleE) := by
  refine isProperSpanningSubhypergraph_iff.mpr
    ⟨isSpanningSubhypergraph_deleteEdgeVerts_shiftHypergraph (by simp [shiftCounterexample_e_def]),
      fun heq ↦ ?_⟩
  have hf_in :
      shiftCounterexampleF ∈ E(deleteEdgeVerts shiftCounterexample shiftCounterexampleE) :=
    mem_deleteEdgeVerts_edgeSet_iff.mpr ⟨shiftCounterexample_f_mem.1.1,
      shiftCounterexample_disjoint.symm⟩
  have hf_shift : shiftCounterexampleF ∈
      E(deleteEdgeVerts (shiftHypergraph shiftCounterexample 0 1) shiftCounterexampleE) :=
    heq ▸ hf_in
  obtain ⟨hfE, _⟩ := mem_deleteEdgeVerts_edgeSet_iff.mp hf_shift
  rw [shiftCounterexample_shift_edgeSet, shiftCounterexample_f_def] at hfE
  rcases hfE with h | h | h | h | h
  · exact ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (2 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp) h
  · exact ne_of_mem_notMem (5 : Fin 7) (by simp) (by simp) h

private lemma shiftCounterexample_size : shiftCounterexample.size = 5 := by
  rw [size_def, shiftCounterexample_edgeSet]
  have h1 : ({0, 3, 4} : Set (Fin 7)) ∉
      ({{1, 3, 4}, {0, 5, 6}, {1, 2, 5}, {0, 1, 2}} : Set (Set (Fin 7))) := by
    rintro (h | h | h | h)
    · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp) h
  have h2 : ({1, 3, 4} : Set (Fin 7)) ∉
      ({{0, 5, 6}, {1, 2, 5}, {0, 1, 2}} : Set (Set (Fin 7))) := by
    rintro (h | h | h)
    · exact ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp) h
    · exact ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp) h
  have h34 : ({0, 5, 6} : Set (Fin 7)) ≠ {1, 2, 5} :=
    ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp)
  have h35 : ({0, 5, 6} : Set (Fin 7)) ≠ {0, 1, 2} :=
    ne_of_mem_notMem (5 : Fin 7) (by simp) (by simp)
  have h45 : ({1, 2, 5} : Set (Fin 7)) ≠ {0, 1, 2} :=
    ne_of_mem_notMem (5 : Fin 7) (by simp) (by simp)
  rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
    Set.ncard_insert_of_notMem h2 (Set.toFinite _), ncard_triple h34 h35 h45]

private lemma matchingCount_two_shiftCounterexample :
    matchingCount shiftCounterexample 2 = 2 := by
  let M₁ : Set (Set (Fin 7)) := {{0, 3, 4}, {1, 2, 5}}
  let M₂ : Set (Set (Fin 7)) := {{1, 3, 4}, {0, 5, 6}}
  have hd₁ : Disjoint ({0, 3, 4} : Set (Fin 7)) {1, 2, 5} := shiftCounterexample_disjoint
  have hd₂ : Disjoint ({1, 3, 4} : Set (Fin 7)) {0, 5, 6} := by
    rw [Set.disjoint_left]; intro x hx; fin_cases x <;> simp at hx ⊢
  have hneM : M₁ ≠ M₂ := fun h ↦ by
    have : ({0, 3, 4} : Set (Fin 7)) ∈ M₂ := h ▸ by simp [M₁]
    rcases this with h' | h'
    · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h'
    · exact ne_of_mem_notMem (3 : Fin 7) (by simp) (by simp) h'
  have hset : {M | IsRMatching shiftCounterexample 2 M} = {M₁, M₂} := Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hM
      obtain ⟨hmatch, _, hcard⟩ := isRMatching_iff.mp hM
      obtain ⟨hsub, hpd⟩ := isMatching_iff.mp hmatch
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard
      have ha : a ∈ E(shiftCounterexample) := hsub (by simp)
      have hb : b ∈ E(shiftCounterexample) := hsub (by simp)
      have hd : Disjoint a b := hpd (by simp) (by simp) hab
      rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact (not_disjoint_of_mem (3 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (0 : Fin 7) (by simp) (by simp) hd).elim
      · left; rfl
      · exact (not_disjoint_of_mem (0 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (3 : Fin 7) (by simp) (by simp) hd).elim
      · exact (hab rfl).elim
      · right; rfl
      · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (0 : Fin 7) (by simp) (by simp) hd).elim
      · right; exact Set.pair_comm _ _
      · exact (hab rfl).elim
      · exact (not_disjoint_of_mem (5 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (0 : Fin 7) (by simp) (by simp) hd).elim
      · left; exact Set.pair_comm _ _
      · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (5 : Fin 7) (by simp) (by simp) hd).elim
      · exact (hab rfl).elim
      · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (0 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (0 : Fin 7) (by simp) (by simp) hd).elim
      · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
      · exact (hab rfl).elim
    · rintro (rfl | rfl)
      · rw [isRMatching_iff, isMatching_iff]
        have hne : ({0, 3, 4} : Set (Fin 7)) ≠ {1, 2, 5} :=
          ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp)
        refine ⟨⟨?_, ?_⟩, Set.toFinite _, Set.ncard_pair hne⟩
        · rintro e (rfl | rfl) <;> simp
        · rintro e (rfl | rfl) f (rfl | rfl) h <;> first | exact (h rfl).elim | exact hd₁ |
            exact hd₁.symm
      · rw [isRMatching_iff, isMatching_iff]
        have hne : ({1, 3, 4} : Set (Fin 7)) ≠ {0, 5, 6} :=
          ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp)
        refine ⟨⟨?_, ?_⟩, Set.toFinite _, Set.ncard_pair hne⟩
        · rintro e (rfl | rfl) <;> simp
        · rintro e (rfl | rfl) f (rfl | rfl) h <;> first | exact (h rfl).elim | exact hd₂ |
            exact hd₂.symm
  rw [matchingCount_def, hset, Set.ncard_pair hneM]

private lemma matchingCount_two_shift_shiftCounterexample :
    matchingCount (shiftHypergraph shiftCounterexample 0 1) 2 = 2 := by
  let S := shiftHypergraph shiftCounterexample 0 1
  let M₁ : Set (Set (Fin 7)) := {{1, 3, 4}, {0, 5, 6}}
  let M₂ : Set (Set (Fin 7)) := {{1, 3, 4}, {0, 2, 5}}
  have hd₁ : Disjoint ({1, 3, 4} : Set (Fin 7)) {0, 5, 6} := by
    rw [Set.disjoint_left]; intro x hx; fin_cases x <;> simp at hx ⊢
  have hd₂ : Disjoint ({1, 3, 4} : Set (Fin 7)) {0, 2, 5} := by
    rw [Set.disjoint_left]; intro x hx; fin_cases x <;> simp at hx ⊢
  have hneM : M₁ ≠ M₂ := fun h ↦ by
    have : ({0, 5, 6} : Set (Fin 7)) ∈ M₂ := h ▸ by simp [M₁]
    rcases this with h' | h'
    · exact ne_of_mem_notMem (0 : Fin 7) (by simp) (by simp) h'
    · exact ne_of_mem_notMem (6 : Fin 7) (by simp) (by simp) h'
  have hzero : ∀ e ∈ E(S), e = {1, 3, 4} ∨ (0 : Fin 7) ∈ e := by
    intro e he; rw [shiftCounterexample_shift_edgeSet] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  have hset : {M | IsRMatching S 2 M} = {M₁, M₂} := Set.ext fun M ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hM
      obtain ⟨hmatch, _, hcard⟩ := isRMatching_iff.mp hM
      obtain ⟨hsub, hpd⟩ := isMatching_iff.mp hmatch
      obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hcard
      have ha : a ∈ E(S) := hsub (by simp)
      have hb : b ∈ E(S) := hsub (by simp)
      have hd : Disjoint a b := hpd (by simp) (by simp) hab
      rcases hzero a ha with rfl | ha0
      · rw [shiftCounterexample_shift_edgeSet] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact (not_disjoint_of_mem (3 : Fin 7) (by simp) (by simp) hd).elim
        · exact (hab rfl).elim
        · left; rfl
        · right; rfl
        · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
      · rcases hzero b hb with rfl | hb0
        · rw [shiftCounterexample_shift_edgeSet] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact (not_disjoint_of_mem (3 : Fin 7) (by simp) (by simp) hd).elim
          · exact (hab rfl).elim
          · left; exact Set.pair_comm _ _
          · right; exact Set.pair_comm _ _
          · exact (not_disjoint_of_mem (1 : Fin 7) (by simp) (by simp) hd).elim
        · exact (not_disjoint_of_mem (0 : Fin 7) ha0 hb0 hd).elim
    · rintro (rfl | rfl)
      · rw [isRMatching_iff, isMatching_iff]
        have hne : ({1, 3, 4} : Set (Fin 7)) ≠ {0, 5, 6} :=
          ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp)
        refine ⟨⟨?_, ?_⟩, Set.toFinite _, Set.ncard_pair hne⟩
        · rintro e (rfl | rfl) <;> simp [S, shiftCounterexample_shift_edgeSet]
        · rintro e (rfl | rfl) f (rfl | rfl) h <;> first | exact (h rfl).elim | exact hd₁ |
            exact hd₁.symm
      · rw [isRMatching_iff, isMatching_iff]
        have hne : ({1, 3, 4} : Set (Fin 7)) ≠ {0, 2, 5} :=
          ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp)
        refine ⟨⟨?_, ?_⟩, Set.toFinite _, Set.ncard_pair hne⟩
        · rintro e (rfl | rfl) <;> simp [S, shiftCounterexample_shift_edgeSet]
        · rintro e (rfl | rfl) f (rfl | rfl) h <;> first | exact (h rfl).elim | exact hd₂ |
            exact hd₂.symm
  rw [matchingCount_def, hset, Set.ncard_pair hneM]

/-- The matching polynomial of `shiftCounterexample` is `X^7 - 5 X^4 + 2 X`. -/
theorem matchingPoly_shiftCounterexample :
    matchingPoly 3 shiftCounterexample = X ^ 7 - C 5 * X ^ 4 + C 2 * X := by
  have hord : shiftCounterexample.order = 7 := by simp [order_def]
  rw [matchingPoly_eq_sum_div (by omega : 1 ≤ 3), hord]
  change ∑ r ∈ Finset.range 3, _ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [matchingCount_zero, matchingCount_one, shiftCounterexample_size,
    matchingCount_two_shiftCounterexample]
  norm_num
  ring

/-- The `(0, 1)`-shift of `shiftCounterexample` has the exact same matching polynomial
`X^7 - 5 X^4 + 2 X`. -/
theorem matchingPoly_shift_shiftCounterexample :
    matchingPoly 3 (shiftHypergraph shiftCounterexample 0 1) = X ^ 7 - C 5 * X ^ 4 + C 2 * X := by
  have hord : (shiftHypergraph shiftCounterexample 0 1).order = 7 := by
    rw [shiftHypergraph_order]; simp [order_def]
  have hsize : (shiftHypergraph shiftCounterexample 0 1).size = 5 := by
    rw [shiftHypergraph_size, shiftCounterexample_size]
  rw [matchingPoly_eq_sum_div (by omega : 1 ≤ 3), hord]
  change ∑ r ∈ Finset.range 3, _ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [matchingCount_zero, matchingCount_one, hsize,
    matchingCount_two_shift_shiftCounterexample]
  norm_num
  ring

/-- `shiftCounterexample` and its `(0, 1)`-shift have the same largest matching root. -/
theorem largestMatchingRoot_shift_shiftCounterexample :
    largestMatchingRoot 3 (shiftHypergraph shiftCounterexample 0 1) =
      largestMatchingRoot 3 shiftCounterexample := by
  rw [largestMatchingRoot_def, largestMatchingRoot_def, matchingPoly_shift_shiftCounterexample,
    matchingPoly_shiftCounterexample]

/-- Refutation of the literal `moreover` clause of Theorem 1.4 (`arXiv:2605.14882v1`, lines
723–725): `shiftCounterexample` is a connected `3`-graph on `Fin 7` that is non-isomorphic to its
`(0, 1)`-shift and admits `e ∈ E_H(0) \ E_H(1)` with `𝕊_{01}(H) - e` a proper subhypergraph of
`H - e`, yet `λ(H) = λ(𝕊_{01}(H))`. -/
theorem not_literal_thm_1_4_moreover :
    ¬ (∀ (H : Hypergraph (Fin 7)) (u v : Fin 7),
        IsKGraph 3 H → H.IsConnected → u ∈ V(H) → v ∈ V(H) →
        ¬ Nonempty (H.Iso (shiftHypergraph H u v)) →
        (∃ e ∈ H.incEdges u, e ∉ H.incEdges v ∧
          IsProperSubhypergraph (deleteEdgeVerts (shiftHypergraph H u v) e)
            (deleteEdgeVerts H e)) →
        largestMatchingRoot 3 H < largestMatchingRoot 3 (shiftHypergraph H u v)) := by
  intro hall
  have hlt := hall shiftCounterexample 0 1 isKGraph_shiftCounterexample
    isConnected_shiftCounterexample (Set.mem_univ _) (Set.mem_univ _)
    not_iso_shift_shiftCounterexample
    ⟨shiftCounterexampleE, shiftCounterexample_e_mem.1, shiftCounterexample_e_mem.2,
      shiftCounterexample_deleteEdgeVerts_proper.isProperSubhypergraph⟩
  rw [largestMatchingRoot_shift_shiftCounterexample] at hlt
  exact lt_irrefl _ hlt

/-- Refutation of the literal `moreover` clause of Theorem 3.7 (`arXiv:2605.14882v1`, line 1277),
even with `IsProperSpanningSubhypergraph`: `shiftCounterexample` satisfies all hypotheses while
`μ(𝕊_{01}(H), x) = μ(H, x)` for all `x`. -/
theorem not_literal_thm_3_7_moreover :
    ¬ (∀ (H : Hypergraph (Fin 7)) (u v : Fin 7),
        IsKGraph 3 H → H.IsConnected → u ∈ V(H) → v ∈ V(H) →
        ¬ Nonempty (H.Iso (shiftHypergraph H u v)) →
        (∃ e ∈ H.incEdges u, e ∉ H.incEdges v ∧
          IsProperSpanningSubhypergraph (deleteEdgeVerts (shiftHypergraph H u v) e)
            (deleteEdgeVerts H e)) →
        ∀ x : ℝ, largestMatchingRoot 3 (shiftHypergraph H u v) ≤ x →
          (matchingPoly 3 (shiftHypergraph H u v)).eval x < (matchingPoly 3 H).eval x) := by
  intro hall
  have hlt := hall shiftCounterexample 0 1 isKGraph_shiftCounterexample
    isConnected_shiftCounterexample (Set.mem_univ _) (Set.mem_univ _)
    not_iso_shift_shiftCounterexample
    ⟨shiftCounterexampleE, shiftCounterexample_e_mem.1, shiftCounterexample_e_mem.2,
      shiftCounterexample_deleteEdgeVerts_proper⟩
    (largestMatchingRoot 3 (shiftHypergraph shiftCounterexample 0 1)) le_rfl
  rw [matchingPoly_shift_shiftCounterexample, matchingPoly_shiftCounterexample] at hlt
  exact lt_irrefl _ hlt

/-- Refutation of strengthened literal Corollary 1.6 (with `𝕊_{uv}(f) ∉ E(H)`). -/
theorem not_literal_cor_1_6_strong :
    ¬ (∀ (H : Hypergraph (Fin 7)) (u v : Fin 7),
        IsKGraph 3 H → H.IsConnected → u ∈ V(H) → v ∈ V(H) →
        ¬ Nonempty (H.Iso (shiftHypergraph H u v)) →
        (∃ e ∈ H.incEdges u, ∃ f ∈ H.incEdges v,
          Disjoint e f ∧ shiftEdge H u v f ∉ E(H)) →
        largestMatchingRoot 3 H < largestMatchingRoot 3 (shiftHypergraph H u v)) := by
  intro hall
  have hlt := hall shiftCounterexample 0 1 isKGraph_shiftCounterexample
    isConnected_shiftCounterexample (Set.mem_univ _) (Set.mem_univ _)
    not_iso_shift_shiftCounterexample
    ⟨shiftCounterexampleE, shiftCounterexample_e_mem.1,
      shiftCounterexampleF, shiftCounterexample_f_mem.1,
      shiftCounterexample_disjoint, shiftCounterexample_shift_f_notMem⟩
  rw [largestMatchingRoot_shift_shiftCounterexample] at hlt
  exact lt_irrefl _ hlt

/-- Refutation of literal Corollary 1.6 (`arXiv:2605.14882v1`, lines 823–834). -/
theorem not_literal_cor_1_6 :
    ¬ (∀ (H : Hypergraph (Fin 7)) (u v : Fin 7),
        IsKGraph 3 H → H.IsConnected → u ∈ V(H) → v ∈ V(H) →
        ¬ Nonempty (H.Iso (shiftHypergraph H u v)) →
        (∃ e ∈ H.incEdges u, ∃ f ∈ H.incEdges v,
          Disjoint e f ∧ shiftEdge H u v f ∉ H.incEdges u) →
        largestMatchingRoot 3 H < largestMatchingRoot 3 (shiftHypergraph H u v)) := by
  intro hall
  exact not_literal_cor_1_6_strong fun H u v hK hC hu hv hni ⟨e, he, f, hf, hd, hnot⟩ ↦
    hall H u v hK hC hu hv hni ⟨e, he, f, hf, hd, fun hm ↦ hnot hm.1⟩

/-- Refutation of the unguarded edge-deletion/shift commutation identity
`𝕊_{uv}(H \ e) = 𝕊_{uv}(H) \ e` for `e ∈ E_H(u) \ E_H(v)` (`arXiv:2605.14882v1`, line 1296):
when `(e \ {u}) ∪ {v} ∈ E(H)`, deleting `e` allows `(e \ {u}) ∪ {v}` to shift into `e`. -/
theorem not_literal_eq_shift_deleteEdge :
    ¬ (∀ (H : Hypergraph (Fin 7)) (u v : Fin 7) (e : Set (Fin 7)),
        IsKGraph 3 H → H.IsConnected → u ∈ V(H) → v ∈ V(H) →
        ¬ Nonempty (H.Iso (shiftHypergraph H u v)) →
        e ∈ H.incEdges u → e ∉ H.incEdges v →
        shiftHypergraph (H.deleteEdge e) u v = (shiftHypergraph H u v).deleteEdge e) := by
  intro hall
  have heq := hall shiftCounterexample 0 1 shiftCounterexampleE
    isKGraph_shiftCounterexample isConnected_shiftCounterexample
    (Set.mem_univ _) (Set.mem_univ _) not_iso_shift_shiftCounterexample
    shiftCounterexample_e_mem.1 shiftCounterexample_e_mem.2
  have h134_del : ({1, 3, 4} : Set (Fin 7)) ∈ E(shiftCounterexample.deleteEdge
      shiftCounterexampleE) := by
    refine mem_deleteEdge_edgeSet_iff.mpr ⟨by simp, fun h ↦ ?_⟩
    rw [shiftCounterexample_e_def] at h
    exact ne_of_mem_notMem (1 : Fin 7) (by simp) (by simp) h
  have hshift_back : shiftEdge (shiftCounterexample.deleteEdge shiftCounterexampleE) 0 1
      ({1, 3, 4} : Set (Fin 7)) = shiftCounterexampleE := by
    have hset : (({1, 3, 4} : Set (Fin 7)) \ {1}) ∪ {0} = shiftCounterexampleE := by
      rw [shiftCounterexample_e_def]; ext x; fin_cases x <;> simp
    have hnot : (({1, 3, 4} : Set (Fin 7)) \ {1}) ∪ {0} ∉
        E(shiftCounterexample.deleteEdge shiftCounterexampleE) := by
      rw [hset, mem_deleteEdge_edgeSet_iff]; exact fun h ↦ h.2 rfl
    rw [shiftEdge_def]
    split_ifs with hc
    · exact hset
    · exact (hc ⟨Set.mem_univ _, by simp, by simp, hnot⟩).elim
  have hmem_lhs : shiftCounterexampleE ∈
      E(shiftHypergraph (shiftCounterexample.deleteEdge shiftCounterexampleE) 0 1) :=
    mem_shiftHypergraph_edgeSet.mpr ⟨{1, 3, 4}, h134_del, hshift_back⟩
  have hmem_rhs : shiftCounterexampleE ∈
      E((shiftHypergraph shiftCounterexample 0 1).deleteEdge shiftCounterexampleE) :=
    heq ▸ hmem_lhs
  exact (mem_deleteEdge_edgeSet_iff.mp hmem_rhs).2 rfl

end ShiftingCounterexample

end Papers.arxiv_2605_14882
