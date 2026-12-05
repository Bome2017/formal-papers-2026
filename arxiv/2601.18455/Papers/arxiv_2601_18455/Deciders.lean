module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.GadgetDefs

import Mathlib.Tactic.FinCases

/-!
# Computable Decision Procedures for Small $3$-Uniform Hypergraphs

This module provides kernel-computable `Bool` decision procedures and finite-vertex gadget
$\mathcal{T}$ attachment constructors for `UniformHypergraph 3 (Fin n)` (`arXiv:2601.18455v1`),
bridged by equivalence theorems to the canonical `Prop` predicates of
`Papers.arxiv_2601_18455.Defs` and `Papers.arxiv_2601_18455.GadgetDefs` under standard Lean
axioms.

## Main declarations

- **Triple-list constructor & enumeration**:
  `Papers.arxiv_2601_18455.mkHypergraphFromTriples`,
  `Papers.arxiv_2601_18455.allTripleCoords`, `Papers.arxiv_2601_18455.allTriplesList`,
  `Papers.arxiv_2601_18455.edgeList`.
- **Computable Berge-$K_4$ & saturation checkers**:
  `Papers.arxiv_2601_18455.hasPairMatching`,
  `Papers.arxiv_2601_18455.decideContainsBergeK4`,
  `Papers.arxiv_2601_18455.decideBergeK4Free`, `Papers.arxiv_2601_18455.decideGoodPair`,
  `Papers.arxiv_2601_18455.decideBadPair`, `Papers.arxiv_2601_18455.decideBergeK4Saturated`,
  `Papers.arxiv_2601_18455.addTFin`, `Papers.arxiv_2601_18455.addTFinIso`,
  `Papers.arxiv_2601_18455.decideCanAddT`, together with `_eq_true_iff` bridge theorems.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 2 (`Lemma: Add T`, `Construction: even n`),
  Section 4 (`alg:is_berge_k4_free`, `alg:is_berge_k4_saturated`), and Appendix A
  (`Table: Extremal hypergraphs`).
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Construction from triple lists -/

section TripleConstructor

/-- Construct a `3`-uniform hypergraph on `Fin n` from a list of vertex triples whose
coordinates are pairwise distinct. -/
@[expose] def mkHypergraphFromTriples {n : ℕ} (triples : List (Fin n × Fin n × Fin n))
    (hdistinct : triples.all (fun t ↦
      decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true) :
    UniformHypergraph 3 (Fin n) where
  edges := (triples.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))).toFinset
  edge_card e he := by
    rw [List.mem_toFinset, List.mem_map] at he
    rcases he with ⟨t, ht, rfl⟩
    have h := of_decide_eq_true (List.all_eq_true.mp hdistinct t ht)
    rw [card_insert_of_notMem (by simp [h.1, h.2.1]), card_pair h.2.2]

/-- Definitional unfolding of `(mkHypergraphFromTriples triples hdistinct).edges`. -/
lemma mkHypergraphFromTriples_def {n : ℕ} (triples : List (Fin n × Fin n × Fin n))
    (hdistinct : triples.all (fun t ↦
      decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true) :
    (mkHypergraphFromTriples triples hdistinct).edges =
      (triples.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))).toFinset := rfl

/-- Membership characterization of `(mkHypergraphFromTriples triples hdistinct).edges`. -/
@[simp, grind =] lemma mem_mkHypergraphFromTriples_edges_iff {n : ℕ}
    {triples : List (Fin n × Fin n × Fin n)} {hdistinct} {e : Finset (Fin n)} :
    e ∈ (mkHypergraphFromTriples triples hdistinct).edges ↔
      ∃ t ∈ triples, ({t.1, t.2.1, t.2.2} : Finset (Fin n)) = e := by
  rw [mkHypergraphFromTriples_def, List.mem_toFinset, List.mem_map]

/-- If the mapped `3`-element finsets of `triples` have no duplicates,
`mkHypergraphFromTriples triples hdistinct` has `triples.length` hyperedges. -/
theorem card_edges_mkHypergraphFromTriples {n : ℕ} {triples : List (Fin n × Fin n × Fin n)}
    {hdistinct} (hnodup : (triples.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))).Nodup) :
    #(mkHypergraphFromTriples triples hdistinct).edges = triples.length := by
  rw [mkHypergraphFromTriples_def, List.toFinset_card_of_nodup hnodup, List.length_map]

end TripleConstructor

/-! ### Canonical triple and hyperedge enumeration -/

section EdgeEnumeration

/-- Ordered list of all coordinate triples `(a, b, c)` in `Fin n` with `a < b < c`. -/
@[expose] def allTripleCoords (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun a ↦
    ((List.finRange n).filter (a < ·)).flatMap fun b ↦
      ((List.finRange n).filter (b < ·)).map fun c ↦ (a, b, c)

/-- Definitional unfolding of `allTripleCoords n`. -/
lemma allTripleCoords_def (n : ℕ) :
    allTripleCoords n =
      (List.finRange n).flatMap fun a ↦
        ((List.finRange n).filter (a < ·)).flatMap fun b ↦
          ((List.finRange n).filter (b < ·)).map fun c ↦ (a, b, c) := rfl

/-- Membership characterization of `allTripleCoords n`. -/
@[simp, grind =] lemma mem_allTripleCoords_iff {n : ℕ} {a b c : Fin n} :
    (a, b, c) ∈ allTripleCoords n ↔ a < b ∧ b < c := by
  simp [allTripleCoords_def]

/-- Ordered duplicate-free list of all `3`-element subsets `{a, b, c}` of `Fin n`. -/
@[expose] def allTriplesList (n : ℕ) : List (Finset (Fin n)) :=
  (allTripleCoords n).map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))

/-- Definitional unfolding of `allTriplesList n`. -/
lemma allTriplesList_def (n : ℕ) :
    allTriplesList n = (allTripleCoords n).map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) :=
  rfl

private lemma triple_finset_eq_iff_of_lt {n : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (hab₁ : a₁ < b₁) (hbc₁ : b₁ < c₁) (hab₂ : a₂ < b₂) (hbc₂ : b₂ < c₂) :
    ({a₁, b₁, c₁} : Finset (Fin n)) = {a₂, b₂, c₂} ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  have ha₁ : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := hEq ▸ by simp
  have ha₂ : a₂ ∈ ({a₁, b₁, c₁} : Finset (Fin n)) := hEq.symm ▸ by simp
  have hc₁ : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := hEq ▸ by simp
  have hc₂ : c₂ ∈ ({a₁, b₁, c₁} : Finset (Fin n)) := hEq.symm ▸ by simp
  have hb₁ : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := hEq ▸ by simp
  simp only [mem_insert, mem_singleton] at ha₁ ha₂ hc₁ hc₂ hb₁
  exact ⟨le_antisymm (by rcases ha₂ with h | h | h <;> omega)
      (by rcases ha₁ with h | h | h <;> omega),
    by rcases hb₁ with h | h | h <;> omega,
    le_antisymm (by rcases hc₁ with h | h | h <;> omega)
      (by rcases hc₂ with h | h | h <;> omega)⟩

private lemma sorted_triple_of_ne {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : Fin n, x < y ∧ y < z ∧ ({x, y, z} : Finset (Fin n)) = {a, b, c} := by
  let s : List (Fin n) := [a, b, c].mergeSort (· ≤ ·)
  have hperm : List.Perm s [a, b, c] := List.mergeSort_perm _ _
  have hlt : s.SortedLT :=
    (List.sortedLE_mergeSort).sortedLT_of_nodup (hperm.nodup_iff.mpr (by simp [hab, hac, hbc]))
  have hlen : s.length = 3 := by simp [s, hperm.length_eq]
  match hs : s, hlen, hlt with
  | [x, y, z], _, hlt' =>
    refine ⟨x, y, z, (List.pairwise_cons.mp hlt'.pairwise).1 y (by simp),
      (List.pairwise_cons.mp (List.sortedLT_cons.mp hlt').2.pairwise).1 z (by simp), ?_⟩
    ext w; have hmem : w ∈ [x, y, z] ↔ w ∈ [a, b, c] := hperm.mem_iff
    simpa [or_assoc] using hmem

private lemma allTripleCoords_nodup (n : ℕ) : (allTripleCoords n).Nodup := by
  rw [allTripleCoords_def, List.nodup_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ ↦ ((List.nodup_finRange n).filter _).map fun c₁ c₂ h ↦ by simpa using h, ?_⟩
    refine ((List.nodup_finRange n).filter _).pairwise_of_forall_ne fun b₁ _ b₂ _ hne ↦ ?_
    dsimp only [Function.onFun]; rw [List.disjoint_left]; intro t ht₁ ht₂
    simp only [List.mem_map, List.mem_filter, List.mem_finRange] at ht₁ ht₂
    rcases ht₁ with ⟨_, _, rfl⟩; rcases ht₂ with ⟨_, _, hEq⟩
    exact hne (congrArg (fun x ↦ x.2.1) hEq).symm
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun a₁ _ a₂ _ hne ↦ ?_
    dsimp only [Function.onFun]; rw [List.disjoint_left]; intro t ht₁ ht₂
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange] at ht₁ ht₂
    rcases ht₁ with ⟨_, _, _, _, rfl⟩; rcases ht₂ with ⟨_, _, _, _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm

/-- `allTriplesList n` has no duplicate elements. -/
lemma allTriplesList_nodup (n : ℕ) : (allTriplesList n).Nodup := by
  rw [allTriplesList_def]; refine (allTripleCoords_nodup n).map_on ?_
  rintro ⟨a₁, b₁, c₁⟩ ht₁ ⟨a₂, b₂, c₂⟩ ht₂ hEq
  rcases mem_allTripleCoords_iff.mp ht₁ with ⟨hab₁, hbc₁⟩
  rcases mem_allTripleCoords_iff.mp ht₂ with ⟨hab₂, hbc₂⟩
  rcases (triple_finset_eq_iff_of_lt hab₁ hbc₁ hab₂ hbc₂).mp hEq with ⟨rfl, rfl, rfl⟩; rfl

/-- `e ∈ allTriplesList n` iff `#e = 3`. -/
@[simp, grind =] lemma mem_allTriplesList_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ allTriplesList n ↔ #e = 3 := by
  rw [allTriplesList_def, List.mem_map]
  constructor
  · rintro ⟨⟨a, b, c⟩, ht, rfl⟩; rcases mem_allTripleCoords_iff.mp ht with ⟨hab, hbc⟩
    rw [card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]), card_pair hbc.ne]
  · intro he; rcases card_eq_three.mp he with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    rcases sorted_triple_of_ne hxy hxz hyz with ⟨a, b, c, hab, hbc, hset⟩
    exact ⟨(a, b, c), mem_allTripleCoords_iff.mpr ⟨hab, hbc⟩, hset⟩

/-- Duplicate-free list of hyperedges of `H : UniformHypergraph 3 (Fin n)`, avoiding
`Quot.lift` so kernel `decide` reduces cleanly. -/
@[expose] def edgeList {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : List (Finset (Fin n)) :=
  (allTriplesList n).filter (· ∈ H.edges)

/-- Definitional unfolding of `edgeList H`. -/
lemma edgeList_def {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    edgeList H = (allTriplesList n).filter (· ∈ H.edges) := rfl

/-- `e ∈ edgeList H` iff `e ∈ H.edges`. -/
@[simp, grind =] lemma mem_edgeList_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {e : Finset (Fin n)} : e ∈ edgeList H ↔ e ∈ H.edges := by
  rw [edgeList_def, List.mem_filter, decide_eq_true_eq, mem_allTriplesList_iff]
  exact ⟨And.right, fun he ↦ ⟨H.edge_card e he, he⟩⟩

/-- `edgeList H` has no duplicates. -/
lemma edgeList_nodup {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : (edgeList H).Nodup :=
  (allTriplesList_nodup n).filter _

/-- The length of `edgeList H` equals `#H.edges`. -/
@[simp] theorem length_edgeList {n : ℕ} (H : UniformHypergraph 3 (Fin n)) :
    (edgeList H).length = #H.edges := by
  have hset : (edgeList H).toFinset = H.edges := by ext e; simp
  rw [← hset, List.toFinset_card_of_nodup (edgeList_nodup H)]

/-- `edgeList` is preserved up to permutation under hypergraph isomorphisms. -/
lemma map_edgeList_perm_of_iso {n : ℕ} {H₁ H₂ : UniformHypergraph 3 (Fin n)} (eH : H₁.Iso H₂) :
    List.Perm ((edgeList H₁).map (Finset.map eH.toEquiv.toEmbedding)) (edgeList H₂) := by
  refine (List.perm_ext_iff_of_nodup
    ((edgeList_nodup H₁).map (Finset.map_injective eH.toEquiv.toEmbedding))
    (edgeList_nodup H₂)).mpr fun f ↦ ?_
  simp only [List.mem_map, mem_edgeList_iff]
  refine ⟨fun ⟨e, he, hEq⟩ ↦ hEq ▸ eH.map_mem_edges_iff.mpr he, fun hf ↦
    ⟨f.map eH.symm.toEquiv.toEmbedding, eH.symm.map_mem_edges_iff.mpr hf, ?_⟩⟩
  rw [Iso.symm_toEquiv, Finset.map_map]; ext x
  simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Equiv.apply_symm_apply, exists_eq_right]

end EdgeEnumeration

/-! ### Pair matching and computable Berge-$K_4$ / saturation checkers -/

section Deciders

/-- Decide whether a list of vertex pairs `ps` can be covered by pairwise distinct hyperedges
chosen from `es`. -/
@[expose] def hasPairMatching {n : ℕ} : List (Fin n × Fin n) → List (Finset (Fin n)) → Bool
  | [], _ => true
  | (a, b) :: ps, es =>
    es.any fun e ↦ decide (a ∈ e ∧ b ∈ e) && hasPairMatching ps (es.erase e)

/-- When `es` is duplicate-free, `hasPairMatching ps es = true` iff there exists an injection
`f : Fin ps.length → Finset (Fin n)` into `es` covering every pair `ps[i]`. -/
theorem hasPairMatching_eq_true_iff {n : ℕ} {ps : List (Fin n × Fin n)}
    {es : List (Finset (Fin n))} (hnodup : es.Nodup) :
    hasPairMatching ps es = true ↔
      ∃ f : Fin ps.length → Finset (Fin n),
        Function.Injective f ∧ ∀ i : Fin ps.length, f i ∈ es ∧ ps[i].1 ∈ f i ∧ ps[i].2 ∈ f i := by
  induction ps generalizing es with
  | nil =>
    simp only [hasPairMatching, List.length_nil, true_iff]
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [hasPairMatching, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.length_cons]
    constructor
    · rintro ⟨e, he, ⟨ha, hb⟩, hrec⟩
      rcases (ih (hnodup.erase e)).mp hrec with ⟨f', hfinj, hf'⟩
      refine ⟨Fin.cases e f', fun i j hEq ↦ ?_, fun i ↦ Fin.cases ⟨he, ha, hb⟩ (fun i' ↦
        ⟨List.mem_of_mem_erase (hf' i').1, (hf' i').2.1, (hf' i').2.2⟩) i⟩
      refine Fin.cases (fun hEq' ↦ ?_) (fun i' hEq' ↦ ?_) i hEq
      · refine Fin.cases (fun _ ↦ rfl) (fun j' hEq'' ↦ ?_) j hEq'
        exact absurd hEq''.symm (hnodup.mem_erase_iff.mp (hf' j').1).1
      · refine Fin.cases (fun hEq'' ↦ ?_) (fun j' hEq'' ↦ ?_) j hEq'
        · exact absurd hEq'' (hnodup.mem_erase_iff.mp (hf' i').1).1
        · exact congrArg Fin.succ (hfinj hEq'')
    · rintro ⟨f, hfinj, hf⟩
      refine ⟨f 0, (hf 0).1, ⟨(hf 0).2.1, (hf 0).2.2⟩,
        (ih (hnodup.erase (f 0))).mpr ⟨fun i ↦ f i.succ, hfinj.comp (Fin.succ_injective _),
          fun i ↦ ⟨(List.mem_erase_of_ne (hfinj.ne (Fin.succ_ne_zero i))).mpr (hf i.succ).1,
            (hf i.succ).2.1, (hf i.succ).2.2⟩⟩⟩

/-- Decide whether `H : UniformHypergraph 3 (Fin n)` contains a Berge-$K_4$. -/
@[expose] def decideContainsBergeK4 {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  let es := edgeList H
  let adj (a b : Fin n) : Bool := es.any fun e ↦ decide (a ∈ e ∧ b ∈ e)
  (List.finRange n).any fun v₀ ↦
    ((List.finRange n).filter (fun v₁ ↦ decide (v₀ < v₁) && adj v₀ v₁)).any fun v₁ ↦
      ((List.finRange n).filter (fun v₂ ↦
        decide (v₁ < v₂) && adj v₀ v₂ && adj v₁ v₂)).any fun v₂ ↦
        ((List.finRange n).filter (fun v₃ ↦
          decide (v₂ < v₃) && adj v₀ v₃ && adj v₁ v₃ && adj v₂ v₃)).any fun v₃ ↦
          hasPairMatching [(v₀, v₁), (v₀, v₂), (v₀, v₃), (v₁, v₂), (v₁, v₃), (v₂, v₃)] es

/-- `decideContainsBergeK4 H = true` iff `H.ContainsBerge bergeK4Graph`. -/
theorem decideContainsBergeK4_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    decideContainsBergeK4 H = true ↔ H.ContainsBerge bergeK4Graph := by
  dsimp only [decideContainsBergeK4]
  simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v₀, v₁, ⟨h₀₁, _⟩, v₂, ⟨⟨h₁₂, _⟩, _⟩, v₃, ⟨⟨⟨h₂₃, _⟩, _⟩, _⟩, hmatch⟩
    rcases (hasPairMatching_eq_true_iff (edgeList_nodup H)).mp hmatch with ⟨f, hfinj, hf⟩
    let g : Fin 6 → H.edges := fun i ↦ ⟨f i, mem_edgeList_iff.mp (hf i).1⟩
    have hg : Function.Injective g := fun i j hEq ↦ hfinj (congrArg Subtype.val hEq)
    refine containsBerge_bergeK4Graph_iff_exists_core.mpr
      ⟨v₀, v₁, v₂, v₃, h₀₁.ne, (h₀₁.trans h₁₂).ne, ((h₀₁.trans h₁₂).trans h₂₃).ne,
        h₁₂.ne, (h₁₂.trans h₂₃).ne, h₂₃.ne, g 0, g 1, g 2, g 3, g 4, g 5,
        hg.ne (by decide), hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
        hg.ne (by decide), hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
        hg.ne (by decide), hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
        hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
        (hf 0).2.1, (hf 0).2.2, (hf 1).2.1, (hf 1).2.2, (hf 2).2.1, (hf 2).2.2,
        (hf 3).2.1, (hf 3).2.2, (hf 4).2.1, (hf 4).2.2, (hf 5).2.1, (hf 5).2.2⟩
  · intro h; rcases containsBerge_iff.mp h with ⟨b⟩
    let s : List (Fin n) := ((List.finRange 4).map b.toVert).mergeSort (· ≤ ·)
    have hperm : List.Perm s ((List.finRange 4).map b.toVert) := List.mergeSort_perm _ _
    have hlt : s.SortedLT := (List.sortedLE_mergeSort).sortedLT_of_nodup
      (hperm.nodup_iff.mpr ((List.nodup_finRange 4).map b.toVert.injective))
    have hlen : s.length = 4 := by simp [s, hperm.length_eq]
    match hs : s, hlen, hlt with
    | [v₀, v₁, v₂, v₃], _, hlt' =>
      have h₀₁ : v₀ < v₁ := (List.pairwise_cons.mp hlt'.pairwise).1 v₁ (by simp)
      have hlt1 : ([v₁, v₂, v₃] : List (Fin n)).SortedLT := (List.sortedLT_cons.mp hlt').2
      have h₁₂ : v₁ < v₂ := (List.pairwise_cons.mp hlt1.pairwise).1 v₂ (by simp)
      have hlt2 : ([v₂, v₃] : List (Fin n)).SortedLT := (List.sortedLT_cons.mp hlt1).2
      have h₂₃ : v₂ < v₃ := (List.pairwise_cons.mp hlt2.pairwise).1 v₃ (by simp)
      have hmem_v : ∀ v ∈ [v₀, v₁, v₂, v₃], ∃ i : Fin 4, b.toVert i = v := fun v hv ↦ by
        rcases List.mem_map.mp (hperm.mem_iff.mp hv) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
      rcases hmem_v v₀ (by simp) with ⟨i₀, hi₀⟩
      rcases hmem_v v₁ (by simp) with ⟨i₁, hi₁⟩
      rcases hmem_v v₂ (by simp) with ⟨i₂, hi₂⟩
      rcases hmem_v v₃ (by simp) with ⟨i₃, hi₃⟩
      have hi_ne : Function.Injective ![i₀, i₁, i₂, i₃] := fun k l hEq ↦ by
        have hb_eq : ∀ m : Fin 4, b.toVert (![i₀, i₁, i₂, i₃] m) = ![v₀, v₁, v₂, v₃] m :=
          fun m ↦ by fin_cases m <;> assumption
        have hvv : ![v₀, v₁, v₂, v₃] k = ![v₀, v₁, v₂, v₃] l := by
          rw [← hb_eq k, ← hb_eq l, hEq]
        fin_cases k <;> fin_cases l <;>
          first
          | rfl | exact absurd hvv h₀₁.ne | exact absurd hvv.symm h₀₁.ne
          | exact absurd hvv (h₀₁.trans h₁₂).ne | exact absurd hvv.symm (h₀₁.trans h₁₂).ne
          | exact absurd hvv ((h₀₁.trans h₁₂).trans h₂₃).ne
          | exact absurd hvv.symm ((h₀₁.trans h₁₂).trans h₂₃).ne
          | exact absurd hvv h₁₂.ne | exact absurd hvv.symm h₁₂.ne
          | exact absurd hvv (h₁₂.trans h₂₃).ne | exact absurd hvv.symm (h₁₂.trans h₂₃).ne
          | exact absurd hvv h₂₃.ne | exact absurd hvv.symm h₂₃.ne
      let g : Fin 4 ↪ Fin 4 := ⟨![i₀, i₁, i₂, i₃], hi_ne⟩
      let ep (a c : Fin 4) (hac : a ≠ c) : bergeK4Graph.edgeSet :=
        ⟨s(g a, g c), bergeK4Graph.mem_edgeSet.mpr (bergeK4Graph_adj.mpr (g.injective.ne hac))⟩
      let ps : List (Fin n × Fin n) :=
        [(v₀, v₁), (v₀, v₂), (v₀, v₃), (v₁, v₂), (v₁, v₃), (v₂, v₃)]
      let f : Fin ps.length → Finset (Fin n) :=
        ![(b.toEdge (ep 0 1 (by decide))).1, (b.toEdge (ep 0 2 (by decide))).1,
          (b.toEdge (ep 0 3 (by decide))).1, (b.toEdge (ep 1 2 (by decide))).1,
          (b.toEdge (ep 1 3 (by decide))).1, (b.toEdge (ep 2 3 (by decide))).1]
      have hf_inj : Function.Injective f := fun a c hEq ↦ by
        fin_cases a <;> fin_cases c <;>
          first
          | rfl
          | exact absurd (b.toEdge.injective (Subtype.ext hEq)) (fun hE ↦ by
              have hv := congrArg Subtype.val hE; simp only [ep, Sym2.eq_iff] at hv
              rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                first | exact absurd (g.injective h1) (by decide)
                      | exact absurd (g.injective h2) (by decide))
      have hf_mem : ∀ k : Fin ps.length, f k ∈ edgeList H := fun k ↦ by
        fin_cases k <;> exact mem_edgeList_iff.mpr (b.toEdge _).2
      have hm (a c : Fin 4) (hac : a ≠ c) (hva : b.toVert (g a) = ![v₀, v₁, v₂, v₃] a)
          (hvc : b.toVert (g c) = ![v₀, v₁, v₂, v₃] c) :
          ![v₀, v₁, v₂, v₃] a ∈ (b.toEdge (ep a c hac)).1 ∧
          ![v₀, v₁, v₂, v₃] c ∈ (b.toEdge (ep a c hac)).1 :=
        ⟨hva ▸ b.mem_toEdge _ (Sym2.mem_mk_left _ _),
          hvc ▸ b.mem_toEdge _ (Sym2.mem_mk_right _ _)⟩
      have hf_cov : ∀ k : Fin ps.length, ps[k].1 ∈ f k ∧ ps[k].2 ∈ f k := fun k ↦ by
        fin_cases k <;> dsimp only [ps, f] <;>
          first
          | exact hm 0 1 (by decide) hi₀ hi₁ | exact hm 0 2 (by decide) hi₀ hi₂
          | exact hm 0 3 (by decide) hi₀ hi₃ | exact hm 1 2 (by decide) hi₁ hi₂
          | exact hm 1 3 (by decide) hi₁ hi₃ | exact hm 2 3 (by decide) hi₂ hi₃
      refine ⟨v₀, v₁, ⟨h₀₁, f 0, hf_mem 0, hf_cov 0⟩, v₂,
        ⟨⟨h₁₂, f 1, hf_mem 1, hf_cov 1⟩, f 3, hf_mem 3, hf_cov 3⟩, v₃,
        ⟨⟨⟨h₂₃, f 2, hf_mem 2, hf_cov 2⟩, f 4, hf_mem 4, hf_cov 4⟩, f 5, hf_mem 5, hf_cov 5⟩,
        (hasPairMatching_eq_true_iff (edgeList_nodup H)).mpr
          ⟨f, hf_inj, fun k ↦ ⟨hf_mem k, hf_cov k⟩⟩⟩

/-- Decide whether `H : UniformHypergraph 3 (Fin n)` is Berge-$K_4$-free. -/
@[expose] def decideBergeK4Free {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  !decideContainsBergeK4 H

/-- `decideBergeK4Free H = true` iff `H.IsBergeFree bergeK4Graph`. -/
theorem decideBergeK4Free_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    decideBergeK4Free H = true ↔ H.IsBergeFree bergeK4Graph := by
  rw [decideBergeK4Free, Bool.not_eq_true', isBergeFree_iff, ← decideContainsBergeK4_eq_true_iff]
  cases decideContainsBergeK4 H <;> simp

/-- Decide whether `(u, v)` is a good pair in `H : UniformHypergraph 3 (Fin n)`. -/
@[expose] def decideGoodPair {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) : Bool :=
  let es := edgeList H
  let adj (a b : Fin n) : Bool := es.any fun e ↦ decide (a ∈ e ∧ b ∈ e)
  let cands := (List.finRange n).filter fun z ↦
    decide (z ≠ u ∧ z ≠ v) && adj u z && adj v z
  decide (u ≠ v) &&
    cands.any fun x ↦
      (cands.filter (fun y ↦ decide (x < y) && adj x y)).any fun y ↦
        hasPairMatching [(u, x), (u, y), (v, x), (v, y), (x, y)] es

private lemma decideGoodPair_of_lt {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {u v x y : Fin n}
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy : x < y)
    {e₁₃ e₁₄ e₂₃ e₂₄ e₃₄ : H.edges}
    (d₁ : e₁₃ ≠ e₁₄) (d₂ : e₁₃ ≠ e₂₃) (d₃ : e₁₃ ≠ e₂₄) (d₄ : e₁₃ ≠ e₃₄)
    (d₅ : e₁₄ ≠ e₂₃) (d₆ : e₁₄ ≠ e₂₄) (d₇ : e₁₄ ≠ e₃₄)
    (d₈ : e₂₃ ≠ e₂₄) (d₉ : e₂₃ ≠ e₃₄) (d₁₀ : e₂₄ ≠ e₃₄)
    (m₁ : u ∈ e₁₃.1) (m₂ : x ∈ e₁₃.1) (m₃ : u ∈ e₁₄.1) (m₄ : y ∈ e₁₄.1)
    (m₅ : v ∈ e₂₃.1) (m₆ : x ∈ e₂₃.1) (m₇ : v ∈ e₂₄.1) (m₈ : y ∈ e₂₄.1)
    (m₉ : x ∈ e₃₄.1) (m₁₀ : y ∈ e₃₄.1) : decideGoodPair H u v = true := by
  dsimp only [decideGoodPair]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_filter,
    List.mem_finRange, true_and]
  let f₅ : Fin 5 → Finset (Fin n) := ![e₁₃.1, e₁₄.1, e₂₃.1, e₂₄.1, e₃₄.1]
  have hf_inj₅ : Function.Injective f₅ := fun i j hEq ↦ by
    have hEq' : (![e₁₃, e₁₄, e₂₃, e₂₄, e₃₄] i : H.edges) = ![e₁₃, e₁₄, e₂₃, e₂₄, e₃₄] j :=
      Subtype.ext (by fin_cases i <;> fin_cases j <;> exact hEq)
    fin_cases i <;> fin_cases j <;>
      first
      | rfl | exact absurd hEq' d₁ | exact absurd hEq'.symm d₁
      | exact absurd hEq' d₂ | exact absurd hEq'.symm d₂
      | exact absurd hEq' d₃ | exact absurd hEq'.symm d₃
      | exact absurd hEq' d₄ | exact absurd hEq'.symm d₄
      | exact absurd hEq' d₅ | exact absurd hEq'.symm d₅
      | exact absurd hEq' d₆ | exact absurd hEq'.symm d₆
      | exact absurd hEq' d₇ | exact absurd hEq'.symm d₇
      | exact absurd hEq' d₈ | exact absurd hEq'.symm d₈
      | exact absurd hEq' d₉ | exact absurd hEq'.symm d₉
      | exact absurd hEq' d₁₀ | exact absurd hEq'.symm d₁₀
  let ps : List (Fin n × Fin n) := [(u, x), (u, y), (v, x), (v, y), (x, y)]
  let f : Fin ps.length → Finset (Fin n) := f₅
  have hf_mem : ∀ i : Fin ps.length, f i ∈ edgeList H := fun i ↦ by
    fin_cases i <;> exact mem_edgeList_iff.mpr (Subtype.property _)
  have hf_cov : ∀ i : Fin ps.length, ps[i].1 ∈ f i ∧ ps[i].2 ∈ f i := fun i ↦ by
    fin_cases i <;>
      first
      | exact ⟨m₁, m₂⟩ | exact ⟨m₃, m₄⟩ | exact ⟨m₅, m₆⟩ | exact ⟨m₇, m₈⟩ | exact ⟨m₉, m₁₀⟩
  exact ⟨huv, x, ⟨⟨⟨hxu, hxv⟩, f 0, hf_mem 0, hf_cov 0⟩, f 2, hf_mem 2, hf_cov 2⟩,
    y, ⟨⟨⟨⟨hyu, hyv⟩, f 1, hf_mem 1, hf_cov 1⟩, f 3, hf_mem 3, hf_cov 3⟩,
      hxy, f 4, hf_mem 4, hf_cov 4⟩,
    (hasPairMatching_eq_true_iff (edgeList_nodup H)).mpr
      ⟨f, hf_inj₅, fun i ↦ ⟨hf_mem i, hf_cov i⟩⟩⟩

/-- `decideGoodPair H u v = true` iff `IsGoodPair H u v`. -/
theorem decideGoodPair_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {u v : Fin n} :
    decideGoodPair H u v = true ↔ IsGoodPair H u v := by
  constructor
  · intro h; dsimp only [decideGoodPair] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_filter,
      List.mem_finRange, true_and] at h
    rcases h with ⟨huv, x, ⟨⟨⟨hxu, hxv⟩, _⟩, _⟩, y, ⟨⟨⟨⟨hyu, hyv⟩, _⟩, _⟩, hxy, _⟩, hmatch⟩
    rcases (hasPairMatching_eq_true_iff (edgeList_nodup H)).mp hmatch with ⟨f, hfinj, hf⟩
    let g : Fin 5 → H.edges := fun i ↦ ⟨f i, mem_edgeList_iff.mp (hf i).1⟩
    have hg : Function.Injective g := fun i j hEq ↦ hfinj (congrArg Subtype.val hEq)
    refine isGoodPair_iff_explicit.mpr ⟨huv, x, y, hxu, hxv, hyu, hyv, hxy.ne,
      g 0, g 1, g 2, g 3, g 4, hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
      hg.ne (by decide), hg.ne (by decide), hg.ne (by decide), hg.ne (by decide),
      hg.ne (by decide), hg.ne (by decide), hg.ne (by decide), (hf 0).2.1, (hf 0).2.2,
      (hf 1).2.1, (hf 1).2.2, (hf 2).2.1, (hf 2).2.2, (hf 3).2.1, (hf 3).2.2,
      (hf 4).2.1, (hf 4).2.2⟩
  · intro hgood
    rcases isGoodPair_iff_explicit.mp hgood with
      ⟨huv, x, y, hxu, hxv, hyu, hyv, hxy, e₁₃, e₁₄, e₂₃, e₂₄, e₃₄,
        d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀⟩
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact decideGoodPair_of_lt huv hxu hxv hyu hyv hlt
        d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ d₁₀ m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀
    · exact decideGoodPair_of_lt huv hyu hyv hxu hxv hlt
        d₁.symm d₆ d₅ d₇ d₃ d₂ d₄ d₈.symm d₁₀ d₉ m₃ m₄ m₁ m₂ m₇ m₈ m₅ m₆ m₁₀ m₉

/-- Decide whether `(u, v)` is a bad pair in `H : UniformHypergraph 3 (Fin n)`. -/
@[expose] def decideBadPair {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) : Bool :=
  decide (u ≠ v) && !decideGoodPair H u v

/-- `decideBadPair H u v = true` iff `IsBadPair H u v`. -/
theorem decideBadPair_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {u v : Fin n} :
    decideBadPair H u v = true ↔ IsBadPair H u v := by
  rw [decideBadPair, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', isBadPair_iff,
    ← decideGoodPair_eq_true_iff]
  cases decideGoodPair H u v <;> simp

/-- Decide whether `H : UniformHypergraph 3 (Fin n)` is Berge-$K_4$-saturated by precomputing
the good-pair table and checking all non-edge triples. -/
@[expose] def decideBergeK4Saturated {n : ℕ} (H : UniformHypergraph 3 (Fin n)) : Bool :=
  decideBergeK4Free H &&
    let goodPairs : List (Fin n × Fin n) :=
      (List.finRange n).flatMap fun a ↦
        ((List.finRange n).filter fun b ↦ decide (a < b) && decideGoodPair H a b).map
          fun b ↦ (a, b)
    (allTripleCoords n).all fun (a, b, c) ↦
      decide ({a, b, c} ∈ H.edges) ||
        (decide ((a, b) ∈ goodPairs) || decide ((b, c) ∈ goodPairs) ||
          decide ((a, c) ∈ goodPairs))

private lemma isGoodPair_of_mem_triple {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {a b c x y : V} (hx : x ∈ ({a, b, c} : Finset V)) (hy : y ∈ ({a, b, c} : Finset V))
    (hg : IsGoodPair H x y) : IsGoodPair H a b ∨ IsGoodPair H b c ∨ IsGoodPair H a c := by
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hg.ne | exact Or.inl hg | exact Or.inl hg.symm
    | exact Or.inr (Or.inl hg) | exact Or.inr (Or.inl hg.symm)
    | exact Or.inr (Or.inr hg) | exact Or.inr (Or.inr hg.symm)

/-- `decideBergeK4Saturated H = true` iff `H.IsBergeSaturated bergeK4Graph`. -/
theorem decideBergeK4Saturated_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} :
    decideBergeK4Saturated H = true ↔ H.IsBergeSaturated bergeK4Graph := by
  dsimp only [decideBergeK4Saturated]
  have hgp : ∀ (a b : Fin n), (a, b) ∈ ((List.finRange n).flatMap fun x ↦
      ((List.finRange n).filter fun y ↦ decide (x < y) && decideGoodPair H x y).map
        fun y ↦ (x, y)) ↔ a < b ∧ IsGoodPair H a b := fun a b ↦ by
    simp [decideGoodPair_eq_true_iff, and_assoc]
  rw [Bool.and_eq_true, decideBergeK4Free_eq_true_iff, List.all_eq_true,
    isBergeSaturated_bergeK4Graph_iff]
  refine and_congr Iff.rfl ⟨fun hall a b c hab hbc hac hnot ↦ ?_, fun hsat ⟨a, b, c⟩ ht ↦ ?_⟩
  · rcases sorted_triple_of_ne hab hac hbc with ⟨x, y, z, hxy, hyz, hset⟩
    have hxyz := hall (x, y, z) (mem_allTripleCoords_iff.mpr ⟨hxy, hyz⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq, hgp] at hxyz
    rcases hxyz with hmem | ((⟨_, hg⟩ | ⟨_, hg⟩) | ⟨_, hg⟩)
    · exact absurd (hset ▸ hmem) hnot
    · exact isGoodPair_of_mem_triple (hset ▸ by simp) (hset ▸ by simp) hg
    · exact isGoodPair_of_mem_triple (hset ▸ by simp) (hset ▸ by simp) hg
    · exact isGoodPair_of_mem_triple (hset ▸ by simp) (hset ▸ by simp) hg
  · rcases mem_allTripleCoords_iff.mp ht with ⟨hab, hbc⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, hgp]
    by_cases hmem : ({a, b, c} : Finset (Fin n)) ∈ H.edges
    · exact Or.inl hmem
    · rcases hsat a b c hab.ne hbc.ne (hab.trans hbc).ne hmem with hg | hg | hg
      · exact Or.inr (Or.inl (Or.inl ⟨hab, hg⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hbc, hg⟩))
      · exact Or.inr (Or.inr ⟨hab.trans hbc, hg⟩)

/-- Computable `Fin (n + 2)` realization of attaching one copy of $\mathcal{T}$ on `(u, v)`
to `H : UniformHypergraph 3 (Fin n)`. -/
@[expose] def addTFin {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) (_huv : u ≠ v) :
    UniformHypergraph 3 (Fin (n + 2)) where
  edges :=
    ({Fin.castAdd 2 u, Fin.natAdd n 0, Fin.natAdd n 1} ::
      {Fin.castAdd 2 v, Fin.natAdd n 0, Fin.natAdd n 1} ::
      (edgeList H).map (·.map ⟨Fin.castAdd 2, Fin.castAdd_injective n 2⟩)).toFinset
  edge_card e he := by
    rw [List.mem_toFinset, List.mem_cons, List.mem_cons, List.mem_map] at he
    rcases he with rfl | rfl | ⟨e₀, he₀, rfl⟩
    · rw [card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        card_pair (Fin.ne_of_val_ne (by simp))]
    · rw [card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        card_pair (Fin.ne_of_val_ne (by simp))]
    · rw [card_map]; exact H.edge_card e₀ (mem_edgeList_iff.mp he₀)

/-- Definitional unfolding of `(addTFin H u v huv).edges`. -/
lemma addTFin_def {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) (huv : u ≠ v) :
    (addTFin H u v huv).edges =
      ({Fin.castAdd 2 u, Fin.natAdd n 0, Fin.natAdd n 1} ::
        {Fin.castAdd 2 v, Fin.natAdd n 0, Fin.natAdd n 1} ::
        (edgeList H).map (·.map ⟨Fin.castAdd 2, Fin.castAdd_injective n 2⟩)).toFinset := rfl

/-- Membership characterization of `(addTFin H u v huv).edges`. -/
@[simp, grind =] lemma mem_addTFin_edges_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)}
    {u v : Fin n} (huv : u ≠ v) {e : Finset (Fin (n + 2))} :
    e ∈ (addTFin H u v huv).edges ↔
      (∃ e₀ ∈ H.edges, e₀.map ⟨Fin.castAdd 2, Fin.castAdd_injective n 2⟩ = e) ∨
        e = {Fin.castAdd 2 u, Fin.natAdd n 0, Fin.natAdd n 1} ∨
        e = {Fin.castAdd 2 v, Fin.natAdd n 0, Fin.natAdd n 1} := by
  rw [addTFin_def, List.mem_toFinset, List.mem_cons, List.mem_cons, List.mem_map]
  simp only [mem_edgeList_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1))
    (fun h2 ↦ h2.elim (fun h3 ↦ Or.inr (Or.inr h3)) Or.inl),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inr h1))
      (fun h2 ↦ h2.elim Or.inl (fun h3 ↦ Or.inr (Or.inl h3)))⟩

/-- Canonical isomorphism `(addT H u v huv).Iso (addTFin H u v huv)` via `finSumFinEquiv`. -/
def addTFinIso {n : ℕ} (H : UniformHypergraph 3 (Fin n)) {u v : Fin n} (huv : u ≠ v) :
    (addT H u v huv).Iso (addTFin H u v huv) where
  toEquiv := finSumFinEquiv
  mem_edges_iff e _ := by
    rw [mem_addT_edges_iff, mem_addTFin_edges_iff]
    have hinl : ∀ e₀ : Finset (Fin n),
        (e₀.map Function.Embedding.inl).map finSumFinEquiv.toEmbedding =
          e₀.map ⟨Fin.castAdd 2, Fin.castAdd_injective n 2⟩ := fun e₀ ↦ by
      ext x
      simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨Sum.inl y, ⟨y, hy, rfl⟩, rfl⟩
    have hpair : ∀ w : Fin n, ({Sum.inl w, Sum.inr 0, Sum.inr 1} : Finset (Fin n ⊕ Fin 2)).map
        finSumFinEquiv.toEmbedding = {Fin.castAdd 2 w, Fin.natAdd n 0, Fin.natAdd n 1} :=
      fun w ↦ by ext x; simp
    constructor
    · rintro (⟨e₀, he₀, rfl⟩ | rfl | rfl)
      · exact Or.inl ⟨e₀, he₀, (hinl e₀).symm⟩
      · exact Or.inr (Or.inl (hpair u))
      · exact Or.inr (Or.inr (hpair v))
    · rintro (⟨e₀, he₀, hEq⟩ | hEq | hEq)
      · exact Or.inl ⟨e₀, he₀, Finset.map_injective finSumFinEquiv.toEmbedding (hinl e₀ ▸ hEq)⟩
      · exact Or.inr (Or.inl (Finset.map_injective finSumFinEquiv.toEmbedding (hpair u ▸ hEq)))
      · exact Or.inr (Or.inr (Finset.map_injective finSumFinEquiv.toEmbedding (hpair v ▸ hEq)))

/-- Decide whether `CanAddT H u v` holds on `H : UniformHypergraph 3 (Fin n)`. -/
@[expose] def decideCanAddT {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (u v : Fin n) : Bool :=
  if huv : u = v then false else decideBergeK4Saturated (addTFin H u v huv)

/-- `decideCanAddT H u v = true` iff `CanAddT H u v`. -/
theorem decideCanAddT_eq_true_iff {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {u v : Fin n} :
    decideCanAddT H u v = true ↔ CanAddT H u v := by
  rw [canAddT_def, decideCanAddT]
  split_ifs with huv
  · subst huv; simp
  · rw [decideBergeK4Saturated_eq_true_iff, ← (addTFinIso H huv).isBergeSaturated_iff]
    exact ⟨fun h ↦ ⟨huv, h⟩, fun ⟨_, h⟩ ↦ h⟩

end Deciders

end Papers.arxiv_2601_18455
