module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.Defs

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Section 3: Hardness Reductions from Unary Bin Packing

This module formalizes Section 3 of arXiv:2602.00644:

* **Theorem 1 (`thm:distF`)**: For any graph class `ℱ` containing a connected graph on `s`
  vertices for every `s ≥ 1`, the explicit polynomial-size reduction from **Unary Bin Packing**
  produces an equivalent instance `(G, k, h)` of `T_{h+1}`-Free Edge Deletion whose vertex
  deletion distance to disjoint unions of graphs in `ℱ` is at most the number of bins `t`.
* **Corollary 2 (`cor:masterF`)**: Specializing `ℱ` to cliques, paths, and stars yields
  parameterized reductions with `clusterVertexDeletionNumber ≤ t`,
  `distanceToClass IsPathForest ≤ t`, `distanceToClass IsStarForest ≤ t`, and
  `twinCoverNumber ≤ t`.
* **Corollary 3**: Further parameter bounds `treedepth ≤ t + 2`,
  `clusterVertexDeletionNumber ≤ t`, and `modularWidth ≤ 2 * t + 1`.

## Main results

* `Papers.arxiv_2602_00644.unaryBinPacking_iff_hasTFreeEdgeDeletion` (Theorem 1)
* `Papers.arxiv_2602_00644.binPackGraph_distanceToClass_le` (Theorem 1 modulator bound)
* `Papers.arxiv_2602_00644.binPackGraph_cliques_cvd_le` (Corollary 2(i))
* `Papers.arxiv_2602_00644.binPackGraph_paths_distance_le` (Corollary 2(ii))
* `Papers.arxiv_2602_00644.binPackGraph_stars_distance_le` (Corollary 2(iii))
* `Papers.arxiv_2602_00644.binPackGraph_cliques_twinCoverNumber_le` (Corollary 2, twin cover)
* `Papers.arxiv_2602_00644.binPackGraph_stars_treedepth_le` (Corollary 3, treedepth)
* `Papers.arxiv_2602_00644.binPackGraph_cliques_modularWidth_le` (Corollary 3, modular width)
-/

public section

namespace Papers.arxiv_2602_00644

open SimpleGraph Finset

section ReductionConstruction

/-- Edge-deletion budget `k := a * (t - 1)` in Theorem 1. -/
@[expose]
def binPackK (I : UnaryBinPackingInstance) : ℕ :=
  I.totalSize * (I.t - 1)

/-- Component size bound `h := 10 * C + k` in Theorem 1. -/
@[expose]
def binPackH (I : UnaryBinPackingInstance) : ℕ :=
  10 * I.C + binPackK I

/-- Padding gadget size `h' := h - C - 1` in Theorem 1. -/
@[expose]
def binPackH' (I : UnaryBinPackingInstance) : ℕ :=
  binPackH I - I.C - 1

/-- Vertex type of the graph `G` constructed in Theorem 1:
- `bin j`: vertex `v_j ∈ X` (`j ∈ Fin t`)
- `item i u`: `u`-th vertex of item gadget `A_i` (`i ∈ Fin N`, `u ∈ Fin a_i`)
- `pad j u`: `u`-th vertex of padding gadget `H_j` (`j ∈ Fin t`, `u ∈ Fin h'`). -/
inductive BinPackVertex (I : UnaryBinPackingInstance) : Type
  | bin (j : Fin I.t)
  | item (i : Fin I.n) (u : Fin (I.sizes i))
  | pad (j : Fin I.t) (u : Fin (binPackH' I))
  deriving DecidableEq

/-- Explicit equivalence of `BinPackVertex I` with a finite sum/sigma type. -/
@[expose]
def binPackVertexEquiv (I : UnaryBinPackingInstance) :
    BinPackVertex I ≃
      Fin I.t ⊕ (Σ i : Fin I.n, Fin (I.sizes i)) ⊕ (Fin I.t × Fin (binPackH' I)) where
  toFun
    | .bin j => .inl j
    | .item i u => .inr (.inl ⟨i, u⟩)
    | .pad j u => .inr (.inr (j, u))
  invFun
    | .inl j => .bin j
    | .inr (.inl ⟨i, u⟩) => .item i u
    | .inr (.inr (j, u)) => .pad j u
  left_inv := fun v ↦ by cases v <;> rfl
  right_inv := fun v ↦ by rcases v with j | ⟨i, u⟩ | ⟨j, u⟩ <;> rfl

instance instFintypeBinPackVertex (I : UnaryBinPackingInstance) :
    Fintype (BinPackVertex I) :=
  Fintype.ofEquiv _ (binPackVertexEquiv I).symm

/-- Exact vertex count of `BinPackVertex I`, polynomial in the unary input size. -/
theorem card_binPackVertex (I : UnaryBinPackingInstance) :
    Fintype.card (BinPackVertex I) = I.t + I.totalSize + I.t * binPackH' I := by
  rw [Fintype.card_congr (binPackVertexEquiv I), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp only [Fintype.card_fin, UnaryBinPackingInstance.totalSize_eq]
  omega

/-- The graph `G` constructed in Theorem 1 from a `UnaryBinPackingInstance` and a family
`gen : (s : ℕ) → SimpleGraph (Fin s)` of graphs in `ℱ`. -/
@[expose]
def binPackGraph (I : UnaryBinPackingInstance) (gen : (s : ℕ) → SimpleGraph (Fin s)) :
    SimpleGraph (BinPackVertex I) where
  Adj u v :=
    match u, v with
    | .bin _, .item _ _ => True
    | .item _ _, .bin _ => True
    | .bin j, .pad j' _ => j = j'
    | .pad j' _, .bin j => j' = j
    | .item i a, .item i' b => ∃ h : i = i', (gen (I.sizes i)).Adj a (h ▸ b)
    | .pad j a, .pad j' b => j = j' ∧ (gen (binPackH' I)).Adj a b
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u with
    | bin j =>
      cases v with
      | bin j' => exact False.elim h
      | item i a => trivial
      | pad j' a => exact h.symm
    | item i a =>
      cases v with
      | bin j => trivial
      | item i' b =>
        obtain ⟨rfl, hadj⟩ := h
        exact ⟨rfl, hadj.symm⟩
      | pad j a => exact False.elim h
    | pad j a =>
      cases v with
      | bin j' => exact h.symm
      | item i b => exact False.elim h
      | pad j' b => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | bin j => exact False.elim h
    | item i a =>
      obtain ⟨_, hadj⟩ := h
      exact (gen _).loopless.irrefl _ hadj
    | pad j a => exact (gen _).loopless.irrefl _ h.2⟩

/-- The modulator set `X = {v_1, ..., v_t}` of size `t`. -/
@[expose]
def binPackModulator (I : UnaryBinPackingInstance) : Set (BinPackVertex I) :=
  {v | ∃ j : Fin I.t, v = .bin j}

/-- Exact cardinality of `binPackModulator I`. -/
theorem ncard_binPackModulator (I : UnaryBinPackingInstance) :
    (binPackModulator I).ncard = I.t := by
  have heq : binPackModulator I = Set.range BinPackVertex.bin := by
    ext v; simp [binPackModulator, eq_comm]
  rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ BinPackVertex.bin.inj h),
    Nat.card_eq_fintype_card, Fintype.card_fin]

end ReductionConstruction

section Theorem1Proof

/-- Arithmetic identity `1 + h' + C = h` for valid instances. -/
private lemma one_add_binPackH'_add_C {I : UnaryBinPackingInstance} (hI : I.Valid) :
    1 + binPackH' I + I.C = binPackH I := by
  unfold binPackH' binPackH
  have hC := hI.2.2
  omega

/-- Positivity `1 ≤ binPackH' I` for valid instances. -/
private lemma one_le_binPackH' {I : UnaryBinPackingInstance} (hI : I.Valid) :
    1 ≤ binPackH' I := by
  unfold binPackH' binPackH
  have hC := hI.2.2
  omega

/-- Key inequality `h < 2 + 2 * h' - k` used in Theorem 1's backward direction. -/
private lemma binPackH_lt_two_add_two_mul_H'_sub_K {I : UnaryBinPackingInstance} (hI : I.Valid) :
    binPackH I + binPackK I < 2 + 2 * binPackH' I := by
  unfold binPackH' binPackH
  have hC := hI.2.2
  omega

/-- **Theorem 1 (`thm:distF`), Instance Equivalence**: For any valid Unary Bin Packing instance `I`
and any family `gen` of connected graphs on `Fin s` (`s ≥ 1`), `I` is a yes-instance if and only if
`(binPackGraph I gen, binPackK I, binPackH I)` is a yes-instance of `T_{h+1}`-Free Edge
Deletion. -/
theorem unaryBinPacking_iff_hasTFreeEdgeDeletion {I : UnaryBinPackingInstance}
    (hI : I.Valid) {gen : (s : ℕ) → SimpleGraph (Fin s)}
    (hgen : ∀ s, 1 ≤ s → (gen s).Connected) :
    UnaryBinPackingYes I ↔
      HasTFreeEdgeDeletion (binPackGraph I gen) (binPackK I) (binPackH I) := by
  classical
  let G := binPackGraph I gen
  have hpos := hI.1
  have ht := hI.2.1
  have hC := hI.2.2
  constructor
  · -- Forward direction
    rintro ⟨γ, hγ⟩
    let itemPairs : Finset (Σ i : Fin I.n, Fin (I.sizes i)) := Finset.univ
    let edgeOf (p : (Σ i : Fin I.n, Fin (I.sizes i)) × Fin I.t) : Sym2 (BinPackVertex I) :=
      s(BinPackVertex.item p.1.1 p.1.2, BinPackVertex.bin p.2)
    let delPairs := Finset.univ.filter
      (fun p : (Σ i : Fin I.n, Fin (I.sizes i)) × Fin I.t ↦ p.2 ≠ γ p.1.1)
    let F : Finset (Sym2 (BinPackVertex I)) := delPairs.image edgeOf
    have hFsub : (F : Set (Sym2 (BinPackVertex I))) ⊆ G.edgeSet := by
      intro e he
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      simp [G, binPackGraph, edgeOf]
    have hFcard : F.card ≤ binPackK I := by
      refine (Finset.card_image_le).trans ?_
      have hcard_del : delPairs.card = I.totalSize * (I.t - 1) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        calc
          ∑ p : Σ i : Fin I.n, Fin (I.sizes i),
              ∑ j : Fin I.t, (if j ≠ γ p.1 then 1 else 0)
            = ∑ p : Σ i : Fin I.n, Fin (I.sizes i), (I.t - 1) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.card_filter]
              have hfilt : (Finset.univ.filter fun j : Fin I.t ↦ j ≠ γ p.1) =
                  Finset.univ.erase (γ p.1) := by
                ext j; simp
              rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          _ = (Fintype.card (Σ i : Fin I.n, Fin (I.sizes i))) * (I.t - 1) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = I.totalSize * (I.t - 1) := by
              simp [Fintype.card_sigma, UnaryBinPackingInstance.totalSize_eq]
      exact hcard_del.le
    refine ⟨F, ⟨hFsub, ?_⟩, hFcard⟩
    -- Assign each vertex a group in `Fin I.t` preserved by every edge of `G \ F`
    let grp : BinPackVertex I → Fin I.t
      | .bin j => j
      | .item i _ => γ i
      | .pad j _ => j
    have hadj_grp : ∀ {u v : BinPackVertex I},
        (G.deleteEdges (F : Set (Sym2 (BinPackVertex I)))).Adj u v → grp u = grp v := by
      intro u v hdel
      obtain ⟨hadj, hnotF⟩ := deleteEdges_adj.mp hdel
      cases u with
      | bin j =>
        cases v with
        | bin j' => exact False.elim hadj
        | item i a =>
          by_contra hne
          apply hnotF
          rw [Finset.mem_coe]
          refine Finset.mem_image.mpr ⟨(⟨i, a⟩, j), ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          · exact Sym2.eq_swap
        | pad j' a => exact hadj
      | item i a =>
        cases v with
        | bin j =>
          by_contra hne
          apply hnotF
          rw [Finset.mem_coe]
          refine Finset.mem_image.mpr ⟨(⟨i, a⟩, j), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩
        | item i' b =>
          obtain ⟨rfl, _⟩ := hadj
          rfl
        | pad j a => exact False.elim hadj
      | pad j a =>
        cases v with
        | bin j' => exact hadj
        | item i b => exact False.elim hadj
        | pad j' b => exact hadj.1
    have hreach_grp : ∀ {u v : BinPackVertex I},
        (G.deleteEdges (F : Set (Sym2 (BinPackVertex I)))).Reachable u v → grp u = grp v := by
      intro u v ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hadj_grp h).trans ih
    rw [hasBoundedComponents_iff_card_filter]
    intro v
    have hsub : (Finset.univ.filter fun w ↦
        (G.deleteEdges (F : Set (Sym2 (BinPackVertex I)))).Reachable v w) ⊆
        Finset.univ.filter fun w ↦ grp w = grp v := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact (hreach_grp hw).symm
    refine (Finset.card_le_card hsub).trans ?_
    set j₀ := grp v
    have hcard_grp : (Finset.univ.filter fun w : BinPackVertex I ↦ grp w = j₀).card =
        1 + binPackH' I + ∑ i ∈ Finset.univ.filter (fun i : Fin I.n ↦ γ i = j₀), I.sizes i := by
      let S := Finset.univ.filter fun w : BinPackVertex I ↦ grp w = j₀
      let S_bin : Finset (BinPackVertex I) := {.bin j₀}
      let S_pad : Finset (BinPackVertex I) :=
        Finset.univ.image (fun u : Fin (binPackH' I) ↦ BinPackVertex.pad j₀ u)
      let S_item : Finset (BinPackVertex I) :=
        (Finset.univ.filter fun i : Fin I.n ↦ γ i = j₀).biUnion fun i ↦
          Finset.univ.image (fun u : Fin (I.sizes i) ↦ BinPackVertex.item i u)
      have hSeq : S = S_bin ∪ S_pad ∪ S_item := by
        ext w
        simp only [S, S_bin, S_pad, S_item, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_biUnion]
        cases w with
        | bin j =>
          simp [grp]
        | item i a =>
          simp only [grp, reduceCtorEq, false_or, exists_false]
          constructor
          · intro h; exact ⟨i, h, a, rfl⟩
          · rintro ⟨i', hi', a', heq⟩
            obtain ⟨rfl, _⟩ := BinPackVertex.item.inj heq
            exact hi'
        | pad j a =>
          simp only [grp, reduceCtorEq, false_or]
          constructor
          · intro h; subst h; exact .inl ⟨a, rfl⟩
          · rintro (⟨a', heq⟩ | ⟨_, _, _, heq⟩)
            · exact (BinPackVertex.pad.inj heq).1.symm
            · cases heq
      have hd1 : Disjoint S_bin S_pad := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_singleton] at hx1; subst hx1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
        cases h
      have hd2 : Disjoint (S_bin ∪ S_pad) S_item := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        rcases Finset.mem_union.mp hx1 with h1 | h2
        · rw [Finset.mem_singleton] at h1; cases h1
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
      change S.card = _
      rw [hSeq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      have hc_bin : S_bin.card = 1 := Finset.card_singleton _
      have hc_pad : S_pad.card = binPackH' I := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (BinPackVertex.pad.inj h).2),
          Finset.card_fin]
      have hc_item : S_item.card =
          ∑ i ∈ Finset.univ.filter (fun i : Fin I.n ↦ γ i = j₀), I.sizes i := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by
            have := BinPackVertex.item.inj h
            exact eq_of_heq this.2), Finset.card_fin]
        · intro i₁ _ i₂ _ hne
          exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨a₂, _, h⟩ := Finset.mem_image.mp hx2
            exact hne (BinPackVertex.item.inj h).1.symm
      rw [hc_bin, hc_pad, hc_item]
    rw [hcard_grp]
    have hγj := hγ j₀
    have h1 := one_add_binPackH'_add_C hI
    omega
  · -- Backward direction
    rintro ⟨F, ⟨hFsub, hFbnd⟩, hFcard⟩
    let G' := G.deleteEdges (F : Set (Sym2 (BinPackVertex I)))
    -- Step 1: No component of G' contains two distinct bin vertices
    have hno_two_bins : ∀ j₁ j₂ : Fin I.t, j₁ ≠ j₂ → ¬ G'.Reachable (.bin j₁) (.bin j₂) := by
      intro j₁ j₂ hne hreach
      let C := Finset.univ.filter fun w : BinPackVertex I ↦ G'.Reachable (.bin j₁) w
      have hCcard : C.card ≤ binPackH I := (hasBoundedComponents_iff_card_filter.mp hFbnd) (.bin j₁)
      let padAll : Finset (BinPackVertex I) :=
        (Finset.univ.image fun u : Fin (binPackH' I) ↦ BinPackVertex.pad j₁ u) ∪
        (Finset.univ.image fun u : Fin (binPackH' I) ↦ BinPackVertex.pad j₂ u)
      have hpad_disj : Disjoint
          (Finset.univ.image fun u : Fin (binPackH' I) ↦ BinPackVertex.pad j₁ u)
          (Finset.univ.image fun u : Fin (binPackH' I) ↦ BinPackVertex.pad j₂ u) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨b, _, h⟩ := Finset.mem_image.mp hx2
        exact hne (BinPackVertex.pad.inj h).1.symm
      have hpad_card : padAll.card = 2 * binPackH' I := by
        rw [Finset.card_union_of_disjoint hpad_disj,
          Finset.card_image_of_injective _ (fun _ _ h ↦ (BinPackVertex.pad.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h ↦ (BinPackVertex.pad.inj h).2),
          Finset.card_fin, two_mul]
      let padMiss := padAll \ C
      -- Every missing pad vertex witnesses a distinct edge in F
      let witnessEdge (w : BinPackVertex I) : Sym2 (BinPackVertex I) :=
        match w with
        | .pad j u => s(.bin j, .pad j u)
        | _ => s(w, w)
      have hmiss_in_F : ∀ w ∈ padMiss, witnessEdge w ∈ F := by
        intro w hw
        obtain ⟨hwP, hwC⟩ := Finset.mem_sdiff.mp hw
        rcases Finset.mem_union.mp hwP with h1 | h2
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
          by_contra hnot
          apply hwC
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Adj.reachable (deleteEdges_adj.mpr ⟨rfl, fun hm ↦ hnot (Finset.mem_coe.mp hm)⟩)
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
          by_contra hnot
          apply hwC
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hreach.trans
            (Adj.reachable (deleteEdges_adj.mpr ⟨rfl, fun hm ↦ hnot (Finset.mem_coe.mp hm)⟩))
      have hmiss_inj : Set.InjOn witnessEdge (padMiss : Set (BinPackVertex I)) := by
        intro x hx y hy heq
        have hxP := (Finset.mem_sdiff.mp hx).1
        have hyP := (Finset.mem_sdiff.mp hy).1
        have isPad : ∀ w ∈ padAll, ∃ j u, w = .pad j u := by
          intro w hw
          rcases Finset.mem_union.mp hw with h1 | h2
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1; exact ⟨j₁, u, rfl⟩
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2; exact ⟨j₂, u, rfl⟩
        obtain ⟨jx, ux, rfl⟩ := isPad x hxP
        obtain ⟨jy, uy, rfl⟩ := isPad y hyP
        dsimp only [witnessEdge] at heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · cases h1
      have hmiss_le : padMiss.card ≤ F.card := by
        calc
          padMiss.card = (padMiss.image witnessEdge).card :=
            (Finset.card_image_of_injOn hmiss_inj).symm
          _ ≤ F.card := Finset.card_le_card fun e he ↦ by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
            exact hmiss_in_F w hw
      have htwo_sub : ({BinPackVertex.bin j₁, BinPackVertex.bin j₂} ∪ (padAll ∩ C)) ⊆ C := by
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases h1 with rfl | rfl
          · exact Reachable.refl _
          · exact hreach
        · exact (Finset.mem_inter.mp h2).2
      have hdisj_bins_pad : Disjoint ({BinPackVertex.bin j₁, BinPackVertex.bin j₂} :
          Finset (BinPackVertex I)) (padAll ∩ C) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hwP := (Finset.mem_inter.mp hw2).1
        rcases Finset.mem_union.mp hwP with h1 | h2 <;>
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ‹_›
          simp at hw1
      have hC_ge : 2 + (padAll ∩ C).card ≤ C.card := by
        have h1 := Finset.card_le_card htwo_sub
        rw [Finset.card_union_of_disjoint hdisj_bins_pad,
          Finset.card_pair (fun h ↦ hne (BinPackVertex.bin.inj h))] at h1
        exact h1
      have hpad_split : (padAll ∩ C).card + padMiss.card = padAll.card :=
        Finset.card_inter_add_card_sdiff padAll C
      have hbad := binPackH_lt_two_add_two_mul_H'_sub_K hI
      omega
    -- Step 2: Count edges in F between A and X
    let isAX (e : Sym2 (BinPackVertex I)) : Prop :=
      ∃ (i : Fin I.n) (u : Fin (I.sizes i)) (j : Fin I.t), e = s(.item i u, .bin j)
    let F_AX := F.filter isAX
    let F_for (p : Σ i : Fin I.n, Fin (I.sizes i)) : Finset (Sym2 (BinPackVertex I)) :=
      (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∈ F).image
        fun j ↦ s(BinPackVertex.item p.1 p.2, .bin j)
    have hF_for_card : ∀ p : Σ i : Fin I.n, Fin (I.sizes i), I.t - 1 ≤ (F_for p).card := by
      intro p
      have hinj : Function.Injective (fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j)) := by
        intro j₁ j₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact BinPackVertex.bin.inj h2
        · cases h1
      rw [Finset.card_image_of_injective _ hinj]
      let missing := Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∉ F
      have hmiss_le_one : missing.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
        have h1 : G'.Adj (.item p.1 p.2) (.bin j₁) := deleteEdges_adj.mpr
          ⟨trivial, fun hm ↦ (Finset.mem_filter.mp hj₁).2 (Finset.mem_coe.mp hm)⟩
        have h2 : G'.Adj (.item p.1 p.2) (.bin j₂) := deleteEdges_adj.mpr
          ⟨trivial, fun hm ↦ (Finset.mem_filter.mp hj₂).2 (Finset.mem_coe.mp hm)⟩
        exact hno_two_bins j₁ j₂ hne (h1.symm.reachable.trans h2.reachable)
      have hsum : (Finset.univ.filter fun j : Fin I.t ↦
          s(BinPackVertex.item p.1 p.2, .bin j) ∈ F).card + missing.card = I.t := by
        have hdisj : Disjoint
            (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∈ F)
            missing := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
        have hunion : (Finset.univ.filter fun j : Fin I.t ↦
            s(BinPackVertex.item p.1 p.2, .bin j) ∈ F) ∪ missing = Finset.univ := by
          ext j; simp only [missing, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (Classical.em _)
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      omega
    have hF_AX_eq : F_AX = Finset.univ.biUnion F_for := by
      ext e
      simp only [F_AX, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, F_for,
        Finset.mem_image, isAX]
      constructor
      · rintro ⟨heF, i, u, j, rfl⟩
        exact ⟨⟨i, u⟩, j, heF, rfl⟩
      · rintro ⟨⟨i, u⟩, j, heF, rfl⟩
        exact ⟨heF, i, u, j, rfl⟩
    have hF_for_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Σ i : Fin I.n, Fin (I.sizes i)))
        F_for := by
      rintro ⟨i₁, u₁⟩ _ ⟨i₂, u₂⟩ _ hne
      exact Finset.disjoint_left.mpr fun e he1 he2 ↦ by
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨j₂, _, h2⟩ := Finset.mem_image.mp he2
        rcases Sym2.eq_iff.mp h2 with ⟨hitem, _⟩ | ⟨hbad, _⟩
        · obtain ⟨rfl, hu⟩ := BinPackVertex.item.inj hitem
          exact hne (Sigma.ext rfl hu.symm)
        · cases hbad
    have hF_AX_ge : binPackK I ≤ F_AX.card := by
      rw [hF_AX_eq, Finset.card_biUnion hF_for_disj]
      calc
        binPackK I = I.totalSize * (I.t - 1) := rfl
        _ = ∑ _p : Σ i : Fin I.n, Fin (I.sizes i), (I.t - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_sigma]
          simp [UnaryBinPackingInstance.totalSize_eq]
        _ ≤ ∑ p : Σ i : Fin I.n, Fin (I.sizes i), (F_for p).card :=
          Finset.sum_le_sum fun p _ ↦ hF_for_card p
    have hF_AX_sub : F_AX ⊆ F := Finset.filter_subset _ _
    have hF_eq_AX : F = F_AX :=
      (Finset.eq_of_subset_of_card_le hF_AX_sub (hFcard.trans hF_AX_ge)).symm
    have hF_for_eq : ∀ p : Σ i : Fin I.n, Fin (I.sizes i), (F_for p).card = I.t - 1 := by
      intro p
      by_contra hne
      have hgt : I.t - 1 < (F_for p).card := lt_of_le_of_ne (hF_for_card p) (Ne.symm hne)
      have hlt : binPackK I < F_AX.card := by
        rw [hF_AX_eq, Finset.card_biUnion hF_for_disj]
        have htot : binPackK I = ∑ _q : Σ i : Fin I.n, Fin (I.sizes i), (I.t - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_sigma]
          simp [binPackK, UnaryBinPackingInstance.totalSize_eq]
        rw [htot]
        exact Finset.sum_lt_sum (fun q _ ↦ hF_for_card q) ⟨p, Finset.mem_univ p, hgt⟩
      have hle : F_AX.card ≤ binPackK I := (Finset.card_le_card hF_AX_sub).trans hFcard
      omega
    -- Every item vertex keeps an edge to some bin vertex in G'
    have hex_bin : ∀ (i : Fin I.n) (u : Fin (I.sizes i)),
        ∃ j : Fin I.t, G'.Adj (.item i u) (.bin j) := by
      intro i u
      let p : Σ i : Fin I.n, Fin (I.sizes i) := ⟨i, u⟩
      have hinj : Function.Injective (fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j)) := by
        intro j₁ j₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact BinPackVertex.bin.inj h2
        · cases h1
      have hcard := hF_for_eq p
      rw [Finset.card_image_of_injective _ hinj] at hcard
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∈ F)
          (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∉ F) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
      have hunion :
          (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∈ F) ∪
          (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∉ F) =
          Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (Classical.em _)
      have hsum :
          (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∈ F).card +
          (Finset.univ.filter fun j : Fin I.t ↦ s(BinPackVertex.item p.1 p.2, .bin j) ∉ F).card =
          I.t := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
      have hpos_rem : 0 < (Finset.univ.filter fun j : Fin I.t ↦
          s(BinPackVertex.item p.1 p.2, .bin j) ∉ F).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_rem
      exact ⟨j, deleteEdges_adj.mpr ⟨trivial, fun hm ↦
        (Finset.mem_filter.mp hj).2 (Finset.mem_coe.mp hm)⟩⟩
    -- No internal A_i edge or bin-pad edge belongs to F
    have hno_pad_F : ∀ (j : Fin I.t) (u : Fin (binPackH' I)),
        G'.Adj (.bin j) (.pad j u) := by
      intro j u
      refine deleteEdges_adj.mpr ⟨rfl, fun hm ↦ ?_⟩
      have hmem : s(BinPackVertex.bin j, .pad j u) ∈ F_AX := hF_eq_AX ▸ (Finset.mem_coe.mp hm)
      obtain ⟨_, i, a, j', heq⟩ := Finset.mem_filter.mp hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases h1
      · cases h2
    have hitem_conn : ∀ (i : Fin I.n) (u v : Fin (I.sizes i)),
        G'.Reachable (.item i u) (.item i v) := by
      intro i u v
      obtain ⟨w⟩ := (hgen (I.sizes i) (hpos i)).preconnected u v
      induction w with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : G'.Adj (.item i a) (.item i b) := by
          refine deleteEdges_adj.mpr ⟨⟨rfl, hab⟩, fun hm ↦ ?_⟩
          have hmem : s(BinPackVertex.item i a, .item i b) ∈ F_AX :=
            hF_eq_AX ▸ (Finset.mem_coe.mp hm)
          obtain ⟨_, i', a', j', heq⟩ := Finset.mem_filter.mp hmem
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · cases h2
          · cases h1
        exact hstep.reachable.trans ih
    -- Define γ(i) via the first vertex of A_i
    let γ : Fin I.n → Fin I.t := fun i ↦ (hex_bin i ⟨0, hpos i⟩).choose
    have hγ_reach : ∀ (i : Fin I.n) (u : Fin (I.sizes i)),
        G'.Reachable (.bin (γ i)) (.item i u) := by
      intro i u
      have h0 : G'.Adj (.item i ⟨0, hpos i⟩) (.bin (γ i)) := (hex_bin i ⟨0, hpos i⟩).choose_spec
      exact h0.symm.reachable.trans (hitem_conn i ⟨0, hpos i⟩ u)
    refine ⟨γ, fun j ↦ ?_⟩
    -- Count vertices in the component of `.bin j` in G'
    let C := Finset.univ.filter fun w : BinPackVertex I ↦ G'.Reachable (.bin j) w
    have hCle : C.card ≤ binPackH I := (hasBoundedComponents_iff_card_filter.mp hFbnd) (.bin j)
    let S_bin : Finset (BinPackVertex I) := {.bin j}
    let S_pad : Finset (BinPackVertex I) :=
      Finset.univ.image (fun u : Fin (binPackH' I) ↦ BinPackVertex.pad j u)
    let S_item : Finset (BinPackVertex I) :=
      (Finset.univ.filter fun i : Fin I.n ↦ γ i = j).biUnion fun i ↦
        Finset.univ.image (fun u : Fin (I.sizes i) ↦ BinPackVertex.item i u)
    have hsub : S_bin ∪ S_pad ∪ S_item ⊆ C := by
      intro w hw
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp hw with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rw [Finset.mem_singleton] at h1; subst h1; exact Reachable.refl _
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2; exact (hno_pad_F j u).reachable
      · obtain ⟨i, hi, hw'⟩ := Finset.mem_biUnion.mp h3
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw'
        have hγi : γ i = j := (Finset.mem_filter.mp hi).2
        rw [← hγi]
        exact hγ_reach i u
    have hd1 : Disjoint S_bin S_pad := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_singleton] at hx1; subst hx1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
      cases h
    have hd2 : Disjoint (S_bin ∪ S_pad) S_item := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp hx1 with h1 | h2
      · rw [Finset.mem_singleton] at h1; cases h1
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hcard_union : (S_bin ∪ S_pad ∪ S_item).card =
        1 + binPackH' I + ∑ i ∈ Finset.univ.filter (fun i : Fin I.n ↦ γ i = j), I.sizes i := by
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (BinPackVertex.pad.inj h).2),
        Finset.card_fin, Finset.card_biUnion]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun a b h ↦ eq_of_heq (BinPackVertex.item.inj h).2),
          Finset.card_fin]
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨a₂, _, h⟩ := Finset.mem_image.mp hx2
          exact hne (BinPackVertex.item.inj h).1.symm
    have hle := (Finset.card_le_card hsub).trans hCle
    rw [hcard_union] at hle
    have h1 := one_add_binPackH'_add_C hI
    omega

/-- **Theorem 1 (`thm:distF`), Modulator Property**: Deleting `X = {v_1, ..., v_t}` leaves a
disjoint union of the connected graphs `A_1, ..., A_N, H_1, ..., H_t`. -/
theorem binPackGraph_isModulator {I : UnaryBinPackingInstance} (hI : I.Valid)
    {ℱ : ∀ {W : Type}, SimpleGraph W → Prop}
    (hiso : ∀ {W₁ W₂ : Type} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      (K₁ ≃g K₂) → ℱ K₁ → ℱ K₂)
    {gen : (s : ℕ) → SimpleGraph (Fin s)}
    (hgen_conn : ∀ s, 1 ≤ s → (gen s).Connected)
    (hgen_mem : ∀ s, 1 ≤ s → ℱ (gen s)) :
    IsModulator (DisjointUnionOf ℱ) (binPackGraph I gen) (binPackModulator I) := by
  intro C
  induction C using ConnectedComponent.ind with
  | _ v_sub =>
    rcases v_sub with ⟨v, hv⟩
    cases v with
    | bin j => exact (hv ⟨j, rfl⟩).elim
    | item i a =>
      have hsupp : ∀ w : ((binPackModulator I)ᶜ : Set (BinPackVertex I)),
          ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Reachable ⟨.item i a, hv⟩ w ↔
            ∃ b : Fin (I.sizes i), w.1 = .item i b := by
        intro ⟨w, hw⟩
        constructor
        · rintro ⟨p⟩
          have step : ∀ {x y : ((binPackModulator I)ᶜ : Set (BinPackVertex I))},
              ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Walk x y →
              (∃ b, x.1 = .item i b) → ∃ b, y.1 = .item i b := by
            intro x y q
            induction q with
            | nil => exact id
            | @cons u₁ u₂ u₃ hu₁₂ _ ih =>
              rintro ⟨b, hxb⟩
              apply ih
              rcases u₁ with ⟨u₁v, hu₁⟩
              rcases u₂ with ⟨u₂v, hu₂⟩
              dsimp only at hxb hu₁₂
              subst hxb
              cases u₂v with
              | bin j => exact (hu₂ ⟨j, rfl⟩).elim
              | item i' b' =>
                obtain ⟨rfl, _⟩ := hu₁₂
                exact ⟨b', rfl⟩
              | pad j b' => exact False.elim hu₁₂
          exact step p ⟨a, rfl⟩
        · rintro ⟨b, rfl⟩
          obtain ⟨q⟩ := (hgen_conn (I.sizes i) (hI.1 i)).preconnected a b
          have lift : ∀ {x y : Fin (I.sizes i)}, (gen (I.sizes i)).Walk x y →
              ∀ (hx : BinPackVertex.item i x ∈ (binPackModulator I)ᶜ)
                (hy : BinPackVertex.item i y ∈ (binPackModulator I)ᶜ),
              ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Reachable
                ⟨.item i x, hx⟩ ⟨.item i y, hy⟩ := by
            intro x y q
            induction q with
            | nil => intro hx hy; exact Reachable.refl _
            | @cons x y z hxy _ ih =>
              intro hx hz
              have hy : (BinPackVertex.item i y) ∈ (binPackModulator I)ᶜ := by
                rintro ⟨_, h⟩; cases h
              have hadj : ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Adj
                  ⟨.item i x, hx⟩ ⟨.item i y, hy⟩ := ⟨rfl, hxy⟩
              exact hadj.reachable.trans (ih hy hz)
          exact lift q hv hw
      set C₀ := ((binPackGraph I gen).induce (binPackModulator I)ᶜ).connectedComponentMk
        ⟨.item i a, hv⟩
      let e : (gen (I.sizes i)) ≃g C₀.toSimpleGraph :=
        { toFun := fun b ↦ ⟨⟨.item i b, by rintro ⟨_, h⟩; cases h⟩, by
            change _ ∈ C₀.supp
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
            exact ((hsupp _).mpr ⟨b, rfl⟩).symm⟩
          invFun := fun x ↦ by
            have hx : x.1 ∈ C₀.supp := x.2
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx
            exact ((hsupp x.1).mp hx.symm).choose
          left_inv := fun b ↦ by
            dsimp only
            have hspec := ((hsupp ⟨.item i b, by rintro ⟨_, h⟩; cases h⟩).mp
              ((hsupp _).mpr ⟨b, rfl⟩)).choose_spec
            exact eq_of_heq (BinPackVertex.item.inj hspec).2.symm
          right_inv := fun x ↦ by
            apply Subtype.ext; apply Subtype.ext
            have hx : x.1 ∈ C₀.supp := x.2
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx
            exact ((hsupp x.1).mp hx.symm).choose_spec.symm
          map_rel_iff' := fun {b₁ b₂} ↦ by
            simp only [ConnectedComponent.toSimpleGraph_adj, induce_adj, Equiv.coe_fn_mk]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩ }
      exact hiso e (hgen_mem (I.sizes i) (hI.1 i))
    | pad j a =>
      have hsupp : ∀ w : ((binPackModulator I)ᶜ : Set (BinPackVertex I)),
          ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Reachable ⟨.pad j a, hv⟩ w ↔
            ∃ b : Fin (binPackH' I), w.1 = .pad j b := by
        intro ⟨w, hw⟩
        constructor
        · rintro ⟨p⟩
          have step : ∀ {x y : ((binPackModulator I)ᶜ : Set (BinPackVertex I))},
              ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Walk x y →
              (∃ b, x.1 = .pad j b) → ∃ b, y.1 = .pad j b := by
            intro x y q
            induction q with
            | nil => exact id
            | @cons u₁ u₂ u₃ hu₁₂ _ ih =>
              rintro ⟨b, hxb⟩
              apply ih
              rcases u₁ with ⟨u₁v, hu₁⟩
              rcases u₂ with ⟨u₂v, hu₂⟩
              dsimp only at hxb hu₁₂
              subst hxb
              cases u₂v with
              | bin j' => exact (hu₂ ⟨j', rfl⟩).elim
              | item i' b' => exact False.elim hu₁₂
              | pad j' b' =>
                obtain ⟨rfl, _⟩ := hu₁₂
                exact ⟨b', rfl⟩
          exact step p ⟨a, rfl⟩
        · rintro ⟨b, rfl⟩
          obtain ⟨q⟩ := (hgen_conn (binPackH' I) (one_le_binPackH' hI)).preconnected a b
          have lift : ∀ {x y : Fin (binPackH' I)}, (gen (binPackH' I)).Walk x y →
              ∀ (hx : BinPackVertex.pad j x ∈ (binPackModulator I)ᶜ)
                (hy : BinPackVertex.pad j y ∈ (binPackModulator I)ᶜ),
              ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Reachable
                ⟨.pad j x, hx⟩ ⟨.pad j y, hy⟩ := by
            intro x y q
            induction q with
            | nil => intro hx hy; exact Reachable.refl _
            | @cons x y z hxy _ ih =>
              intro hx hz
              have hy : (BinPackVertex.pad j y) ∈ (binPackModulator I)ᶜ := by
                rintro ⟨_, h⟩; cases h
              have hadj : ((binPackGraph I gen).induce (binPackModulator I)ᶜ).Adj
                  ⟨.pad j x, hx⟩ ⟨.pad j y, hy⟩ := ⟨rfl, hxy⟩
              exact hadj.reachable.trans (ih hy hz)
          exact lift q hv hw
      set C₀ := ((binPackGraph I gen).induce (binPackModulator I)ᶜ).connectedComponentMk
        ⟨.pad j a, hv⟩
      let e : (gen (binPackH' I)) ≃g C₀.toSimpleGraph :=
        { toFun := fun b ↦ ⟨⟨.pad j b, by rintro ⟨_, h⟩; cases h⟩, by
            change _ ∈ C₀.supp
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
            exact ((hsupp _).mpr ⟨b, rfl⟩).symm⟩
          invFun := fun x ↦ by
            have hx : x.1 ∈ C₀.supp := x.2
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx
            exact ((hsupp x.1).mp hx.symm).choose
          left_inv := fun b ↦ by
            dsimp only
            have hspec := ((hsupp ⟨.pad j b, by rintro ⟨_, h⟩; cases h⟩).mp
              ((hsupp _).mpr ⟨b, rfl⟩)).choose_spec
            exact (BinPackVertex.pad.inj hspec).2.symm
          right_inv := fun x ↦ by
            apply Subtype.ext; apply Subtype.ext
            have hx : x.1 ∈ C₀.supp := x.2
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx
            exact ((hsupp x.1).mp hx.symm).choose_spec.symm
          map_rel_iff' := fun {b₁ b₂} ↦ by
            simp only [ConnectedComponent.toSimpleGraph_adj, induce_adj, Equiv.coe_fn_mk]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩ }
      exact hiso e (hgen_mem (binPackH' I) (one_le_binPackH' hI))

/-- **Theorem 1 (`thm:distF`), Modulator Bound**: Deleting `X = {v_1, ..., v_t}` leaves a disjoint
union of the connected graphs `A_1, ..., A_N, H_1, ..., H_t`, so
`distanceToClass (DisjointUnionOf ℱ) (binPackGraph I gen) ≤ I.t`. -/
theorem binPackGraph_distanceToClass_le {I : UnaryBinPackingInstance} (hI : I.Valid)
    {ℱ : ∀ {W : Type}, SimpleGraph W → Prop}
    (hiso : ∀ {W₁ W₂ : Type} {K₁ : SimpleGraph W₁} {K₂ : SimpleGraph W₂},
      (K₁ ≃g K₂) → ℱ K₁ → ℱ K₂)
    {gen : (s : ℕ) → SimpleGraph (Fin s)}
    (hgen_conn : ∀ s, 1 ≤ s → (gen s).Connected)
    (hgen_mem : ∀ s, 1 ≤ s → ℱ (gen s)) :
    distanceToClass (DisjointUnionOf ℱ) (binPackGraph I gen) ≤ I.t := by
  have hmod := binPackGraph_isModulator hI hiso hgen_conn hgen_mem
  exact (hmod.distanceToClass_le (Set.toFinite _)).trans (ncard_binPackModulator I).le

end Theorem1Proof

section Corollaries2And3

/-- **Corollary 2 (twin cover)**: Choosing all gadgets `A_i` and `H_j` to be cliques makes
`X = binPackModulator I` a twin cover of size `t`, so `twinCoverNumber ≤ t`. -/
theorem binPackGraph_cliques_isTwinCover (I : UnaryBinPackingInstance) :
    IsTwinCover (binPackGraph I (fun _ ↦ ⊤)) (binPackModulator I) := by
  intro u v hadj
  cases u with
  | bin j => exact .inl ⟨j, rfl⟩
  | item i a =>
    cases v with
    | bin j => exact .inr (.inl ⟨j, rfl⟩)
    | item i' b =>
      obtain ⟨rfl, hab⟩ := hadj
      refine .inr (.inr ⟨⟨rfl, hab⟩, fun w hwu hwv ↦ ?_⟩)
      cases w with
      | bin j => exact Iff.rfl
      | item i'' c =>
        simp only [binPackGraph]
        constructor
        · rintro ⟨rfl, hac⟩
          refine ⟨rfl, fun hbc ↦ hwv ?_⟩
          congr; exact hbc.symm
        · rintro ⟨rfl, hbc⟩
          refine ⟨rfl, fun hac ↦ hwu ?_⟩
          congr; exact hac.symm
      | pad j c => exact Iff.rfl
    | pad j b => exact False.elim hadj
  | pad j a =>
    cases v with
    | bin j' => exact .inr (.inl ⟨j', rfl⟩)
    | item i b => exact False.elim hadj
    | pad j' b =>
      obtain ⟨rfl, hab⟩ := hadj
      refine .inr (.inr ⟨⟨rfl, hab⟩, fun w hwu hwv ↦ ?_⟩)
      cases w with
      | bin j'' => exact Iff.rfl
      | item i c => exact Iff.rfl
      | pad j'' c =>
        simp only [binPackGraph]
        constructor
        · rintro ⟨rfl, _⟩
          exact ⟨rfl, fun hbc ↦ hwv (by rw [hbc])⟩
        · rintro ⟨rfl, _⟩
          exact ⟨rfl, fun hac ↦ hwu (by rw [hac])⟩

/-- **Corollary 2 (twin cover number bound)**: `twinCoverNumber ≤ t` for the clique reduction. -/
theorem binPackGraph_cliques_twinCoverNumber_le (I : UnaryBinPackingInstance) :
    twinCoverNumber (binPackGraph I (fun _ ↦ ⊤)) ≤ I.t := by
  classical
  let Xfin : Finset (BinPackVertex I) := Finset.univ.image BinPackVertex.bin
  have hXcoe : (Xfin : Set (BinPackVertex I)) = binPackModulator I := by
    ext v; simp [Xfin, binPackModulator, eq_comm]
  have hXcard : Xfin.card = I.t := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ BinPackVertex.bin.inj h), Finset.card_fin]
  refine (Nat.sInf_le ⟨Xfin, hXcoe ▸ binPackGraph_cliques_isTwinCover I, hXcard⟩)

/-- **Corollary 2(i) & Corollary 3 (CVD)**: `clusterVertexDeletionNumber ≤ t` for the clique
reduction. -/
theorem binPackGraph_cliques_cvd_le (I : UnaryBinPackingInstance) :
    clusterVertexDeletionNumber (binPackGraph I (fun _ ↦ ⊤)) ≤ I.t :=
  (clusterVertexDeletionNumber_le_twinCoverNumber _).trans
    (binPackGraph_cliques_twinCoverNumber_le I)

/-- **Corollary 2(ii) (paths)**: `distanceToClass IsPathForest ≤ t` for the path reduction. -/
theorem binPackGraph_paths_distance_le {I : UnaryBinPackingInstance} (hI : I.Valid) :
    distanceToClass IsPathForest (binPackGraph I pathGraph) ≤ I.t := by
  have heq : @IsPathForest = @DisjointUnionOf (@IsPathGraph) := rfl
  rw [heq]
  exact binPackGraph_distanceToClass_le hI
    (fun e ⟨n, ⟨e'⟩⟩ ↦ ⟨n, ⟨e.symm.trans e'⟩⟩)
    (fun _ hs ↦ connected_pathGraph hs)
    (fun s _ ↦ ⟨s, ⟨Iso.refl⟩⟩)

/-- **Corollary 2(iii) (stars)**: `distanceToClass IsStarForest ≤ t` for the star reduction. -/
theorem binPackGraph_stars_distance_le {I : UnaryBinPackingInstance} (hI : I.Valid) :
    distanceToClass IsStarForest (binPackGraph I starGraph) ≤ I.t := by
  have heq : @IsStarForest = @DisjointUnionOf (@IsStarGraph) := rfl
  rw [heq]
  exact binPackGraph_distanceToClass_le hI
    (fun e ⟨n, ⟨e'⟩⟩ ↦ ⟨n, ⟨e.symm.trans e'⟩⟩)
    (fun _ hs ↦ connected_starGraph hs)
    (fun s _ ↦ ⟨s, ⟨Iso.refl⟩⟩)

/-- **Corollary 3 (treedepth)**: `treedepth ≤ t + 2` for the star reduction. -/
theorem binPackGraph_stars_treedepth_le {I : UnaryBinPackingInstance} (hI : I.Valid) :
    treedepth (binPackGraph I starGraph) ≤ I.t + 2 := by
  classical
  have hstar : IsStarForest ((binPackGraph I starGraph).induce (binPackModulator I)ᶜ) :=
    binPackGraph_isModulator hI
      (fun e ⟨n, ⟨e'⟩⟩ ↦ ⟨n, ⟨e.symm.trans e'⟩⟩)
      (fun _ hs ↦ connected_starGraph hs)
      (fun s _ ↦ ⟨s, ⟨Iso.refl⟩⟩)
  let Xfin : Finset (BinPackVertex I) := Finset.univ.image BinPackVertex.bin
  have hXcoe : (Xfin : Set (BinPackVertex I)) = binPackModulator I := by
    ext v; simp [Xfin, binPackModulator, eq_comm]
  have hXcard : Xfin.card = I.t := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ BinPackVertex.bin.inj h), Finset.card_fin]
  have htd2 : HasTreedepthLe ((binPackGraph I starGraph).induce (Xfin : Set (BinPackVertex I))ᶜ)
      2 := by
    rw [hXcoe]
    exact hstar.hasTreedepthLe_two
  have htd := hasTreedepthLe_add_card_of_induce_compl Xfin htd2
  rw [hXcard, Nat.add_comm] at htd
  exact htd.treedepth_le

/-- Every cluster graph is `P₄`-free (a cograph). -/
private lemma isCograph_of_isClusterGraph {W : Type*} {G : SimpleGraph W}
    (h : IsClusterGraph G) : G.IsCograph :=
  ⟨fun f ↦ by
    have h01 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by rw [pathGraph_adj]; decide)
    have h12 : G.Adj (f 1) (f 2) := f.map_rel_iff.mpr (by rw [pathGraph_adj]; decide)
    have h02 : ¬ G.Adj (f 0) (f 2) := fun h' ↦ by
      have := f.map_rel_iff.mp h'
      rw [pathGraph_adj] at this
      omega
    exact h02 (h h01 h12 (f.injective.ne (by decide)))⟩

/-- Helper: a finite graph partitioned by a surjection `f : V → Fin p` whose induced fibers are
cluster graphs and whose cross-fiber adjacency agrees with a quotient graph
`Q : SimpleGraph (Fin p)` has modular width at most `p`. -/
private lemma modularWidth_le_of_clusterFiberPartition {V : Type*} [Finite V] {p : ℕ} (hp : 0 < p)
    {G : SimpleGraph V} (Q : SimpleGraph (Fin p)) (f : V → Fin p)
    (hsurj : Function.Surjective f)
    (hclust : ∀ a : Fin p, IsClusterGraph (G.induce {v : V | f v = a}))
    (hcross : ∀ u v : V, f u ≠ f v → (G.Adj u v ↔ Q.Adj (f u) (f v))) :
    G.modularWidth ≤ p := by
  let H : ∀ a : Fin p, SimpleGraph {v : V // f v = a} := fun a ↦ G.induce {v : V | f v = a}
  have hH0 : ∀ a : Fin p, (H a).HasModularWidth 0 := fun a ↦ by
    obtain ⟨v, hv⟩ := hsurj a
    have : Nonempty {v : V // f v = a} := ⟨⟨v, hv⟩⟩
    exact hasModularWidth_zero_iff_isCograph.mpr (isCograph_of_isClusterGraph (hclust a))
  have hsubst : (Q.subst H).HasModularWidth p := by
    have h := HasModularWidth.subst hp Q H hH0
    simpa using h
  have hsigma : ∀ {a b : Fin p} (hab : a = b) (y : V) (hy : f y = b),
      (⟨b, ⟨y, hy⟩⟩ : Σ c : Fin p, {w : V // f w = c}) = ⟨a, ⟨y, hy.trans hab.symm⟩⟩ := by
    rintro _ _ rfl _ _; rfl
  let iso : G ≃g Q.subst H :=
    { toEquiv := (Equiv.sigmaFiberEquiv f).symm
      map_rel_iff' := fun {u v} ↦ by
        change (Q.subst H).Adj ⟨f u, ⟨u, rfl⟩⟩ ⟨f v, ⟨v, rfl⟩⟩ ↔ G.Adj u v
        by_cases hfg : f u = f v
        · rw [hsigma hfg v rfl, subst_adj_mk_same]
          rfl
        · rw [subst_adj_mk_of_ne hfg]
          exact (hcross u v hfg).symm }
  exact ((Iso.hasModularWidth_iff iso).mpr hsubst).modularWidth_le

/-- **Corollary 3 (modular width)**: For the clique reduction, `modularWidth ≤ 2 * t + 1`. -/
theorem binPackGraph_cliques_modularWidth_le {I : UnaryBinPackingInstance} (hI : I.Valid) :
    (binPackGraph I (fun _ ↦ ⊤)).modularWidth ≤ 2 * I.t + 1 := by
  have ht := hI.2.1
  have hH' := one_le_binPackH' hI
  by_cases hn : I.n = 0
  · let p := 2 * I.t
    have hp : 0 < p := by omega
    let Q : SimpleGraph (Fin p) :=
      { Adj := fun a b ↦ (a.val < I.t ∧ b.val = a.val + I.t) ∨ (b.val < I.t ∧ a.val = b.val + I.t)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun a h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩ }
    let f : BinPackVertex I → Fin p
      | .bin j => ⟨j.val, by omega⟩
      | .pad j _ => ⟨j.val + I.t, by omega⟩
      | .item i _ => Fin.elim0 (hn ▸ i)
    have hle : (binPackGraph I (fun _ ↦ ⊤)).modularWidth ≤ p := by
      refine modularWidth_le_of_clusterFiberPartition hp Q f ?_ ?_ ?_
      · intro a
        by_cases ha : a.val < I.t
        · exact ⟨.bin ⟨a.val, ha⟩, Fin.ext rfl⟩
        · exact ⟨.pad ⟨a.val - I.t, by omega⟩ ⟨0, hH'⟩, Fin.ext (by dsimp [f]; omega)⟩
      · intro a x y z hxy hyz hxz
        rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩; rcases z with ⟨zv, hzv⟩
        cases xv with
        | item i _ => exact Fin.elim0 (hn ▸ i)
        | bin jx =>
          cases yv with
          | item i _ => exact Fin.elim0 (hn ▸ i)
          | bin _ => exact False.elim hxy
          | pad jy _ => have := congrArg Fin.val (hxv.trans hyv.symm); dsimp [f] at this; omega
        | pad jx ux =>
          cases zv with
          | item i _ => exact Fin.elim0 (hn ▸ i)
          | bin _ => have := congrArg Fin.val (hxv.trans hzv.symm); dsimp [f] at this; omega
          | pad jz uz =>
            have hj : jx = jz := Fin.ext (by
              have := congrArg Fin.val (hxv.trans hzv.symm); dsimp [f] at this; omega)
            subst hj
            refine ⟨rfl, fun hu ↦ hxz (Subtype.ext (by rw [hu]))⟩
      · intro u v hne
        cases u with
        | item i _ => exact Fin.elim0 (hn ▸ i)
        | bin j₁ =>
          cases v with
          | item i _ => exact Fin.elim0 (hn ▸ i)
          | bin j₂ =>
            simp only [binPackGraph, Q, f, false_iff]
            rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
          | pad j₂ _ =>
            simp only [binPackGraph, Q, f]
            constructor
            · rintro rfl; exact .inl ⟨j₁.isLt, rfl⟩
            · rintro (⟨_, h⟩ | ⟨_, h⟩)
              · exact Fin.ext (by omega)
              · omega
        | pad j₁ _ =>
          cases v with
          | item i _ => exact Fin.elim0 (hn ▸ i)
          | bin j₂ =>
            simp only [binPackGraph, Q, f]
            constructor
            · rintro rfl; exact .inr ⟨j₁.isLt, rfl⟩
            · rintro (⟨_, h⟩ | ⟨_, h⟩)
              · omega
              · exact Fin.ext (by omega)
          | pad j₂ _ =>
            simp only [binPackGraph, Q, f]
            constructor
            · rintro ⟨rfl, _⟩; exact (hne rfl).elim
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
    exact hle.trans (by omega)
  · let p := 2 * I.t + 1
    have hp : 0 < p := by omega
    let Q : SimpleGraph (Fin p) :=
      { Adj := fun a b ↦
          (a.val < I.t ∧ b.val = a.val + I.t) ∨ (b.val < I.t ∧ a.val = b.val + I.t) ∨
          (a.val < I.t ∧ b.val = 2 * I.t) ∨ (b.val < I.t ∧ a.val = 2 * I.t)
        symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
        loopless := ⟨fun a h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩ }
    let f : BinPackVertex I → Fin p
      | .bin j => ⟨j.val, by omega⟩
      | .pad j _ => ⟨j.val + I.t, by omega⟩
      | .item _ _ => ⟨2 * I.t, by omega⟩
    refine modularWidth_le_of_clusterFiberPartition hp Q f ?_ ?_ ?_
    · intro a
      by_cases ha : a.val < I.t
      · exact ⟨.bin ⟨a.val, ha⟩, Fin.ext rfl⟩
      · by_cases ha2 : a.val < 2 * I.t
        · exact ⟨.pad ⟨a.val - I.t, by omega⟩ ⟨0, hH'⟩, Fin.ext (by dsimp [f]; omega)⟩
        · have hnpos : 0 < I.n := Nat.pos_of_ne_zero hn
          exact ⟨.item ⟨0, hnpos⟩ ⟨0, hI.1 ⟨0, hnpos⟩⟩,
            Fin.ext (by dsimp [f]; have := a.isLt; omega)⟩
    · intro a x y z hxy hyz hxz
      rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩; rcases z with ⟨zv, hzv⟩
      cases xv with
      | bin jx =>
        cases yv with
        | bin _ => exact False.elim hxy
        | pad _ _ => have := congrArg Fin.val (hxv.trans hyv.symm); dsimp [f] at this; omega
        | item _ _ => have := congrArg Fin.val (hxv.trans hyv.symm); dsimp [f] at this; omega
      | pad jx ux =>
        cases zv with
        | bin _ => have := congrArg Fin.val (hxv.trans hzv.symm); dsimp [f] at this; omega
        | item _ _ => have := congrArg Fin.val (hxv.trans hzv.symm); dsimp [f] at this; omega
        | pad jz uz =>
          have hj : jx = jz := Fin.ext (by
            have := congrArg Fin.val (hxv.trans hzv.symm); dsimp [f] at this; omega)
          subst hj
          refine ⟨rfl, fun hu ↦ hxz (Subtype.ext (by rw [hu]))⟩
      | item ix ux =>
        cases yv with
        | bin _ => have := congrArg Fin.val (hxv.trans hyv.symm); dsimp [f] at this; omega
        | pad _ _ => have := congrArg Fin.val (hxv.trans hyv.symm); dsimp [f] at this; omega
        | item iy uy =>
          cases zv with
          | bin _ => have := congrArg Fin.val (hxv.trans hzv.symm); dsimp [f] at this; omega
          | pad _ _ => have := congrArg Fin.val (hxv.trans hzv.symm); dsimp [f] at this; omega
          | item iz uz =>
            obtain ⟨rfl, _⟩ := hxy
            obtain ⟨rfl, _⟩ := hyz
            refine ⟨rfl, fun hu ↦ hxz (Subtype.ext (by rw [hu]))⟩
    · intro u v hne
      cases u with
      | bin j₁ =>
        cases v with
        | bin j₂ =>
          simp only [binPackGraph, Q, f, false_iff]
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
        | pad j₂ _ =>
          simp only [binPackGraph, Q, f]
          constructor
          · rintro rfl; exact .inl ⟨j₁.isLt, rfl⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
            · exact Fin.ext (by omega)
            · omega
            · omega
            · omega
        | item _ _ =>
          simp only [binPackGraph, Q, f, true_iff]
          exact .inr (.inr (.inl ⟨j₁.isLt, trivial⟩))
      | pad j₁ _ =>
        cases v with
        | bin j₂ =>
          simp only [binPackGraph, Q, f]
          constructor
          · rintro rfl; exact .inr (.inl ⟨j₁.isLt, rfl⟩)
          · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
            · omega
            · exact Fin.ext (by omega)
            · omega
            · omega
        | pad j₂ _ =>
          simp only [binPackGraph, Q, f]
          constructor
          · rintro ⟨rfl, _⟩; exact (hne rfl).elim
          · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
        | item _ _ =>
          simp only [binPackGraph, Q, f, false_iff]
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
      | item _ _ =>
        cases v with
        | bin j₂ =>
          simp only [binPackGraph, Q, f, true_iff]
          exact .inr (.inr (.inr ⟨j₂.isLt, trivial⟩))
        | pad _ _ =>
          simp only [binPackGraph, Q, f, false_iff]
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> omega
        | item _ _ => exact (hne rfl).elim

end Corollaries2And3

end Papers.arxiv_2602_00644
