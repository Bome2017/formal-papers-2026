module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2602_23801.ForestDefs

import Mathlib.Tactic.Linarith
import Papers.arxiv_2602_23801.SplitJoinConstruction

/-!
# Bipartite Block Graph and Non-Extendable Matching Construction

Explicit balanced bipartite graph construction, horizontal matching overlap upper bounds, sharp
involutive perfect matching realization, and finite benchmarks for Proposition
`\label{Prop:construction2}` in Sections 1.1 and 4 of `arXiv:2602.23801v1` (*Colour diversity in
spanning structures under Dirac-type conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang,
and Zhifei Yan).

## Main declarations

- **Bipartite block graph**: `Papers.arxiv_2602_23801.bipartiteBlockGraph`,
  `Papers.arxiv_2602_23801.isBalancedBipartite_bipartiteBlockGraph`,
  `Papers.arxiv_2602_23801.degree_bipartiteBlockGraph_inl_of_lt`,
  `Papers.arxiv_2602_23801.degree_bipartiteBlockGraph_inl_of_le`,
  `Papers.arxiv_2602_23801.le_degree_bipartiteBlockGraph`.
- **Matching obstruction & sharpness**:
  `Papers.arxiv_2602_23801.bipartiteBlockMatching`,
  `Papers.arxiv_2602_23801.isMatching_bipartiteBlockMatching`,
  `Papers.arxiv_2602_23801.ncard_edgeSet_bipartiteBlockMatching`,
  `Papers.arxiv_2602_23801.ncard_inter_bipartiteBlockMatching_le`,
  `Papers.arxiv_2602_23801.bipartiteBlockSharpPerm`,
  `Papers.arxiv_2602_23801.bipartiteBlockSharpMatching`,
  `Papers.arxiv_2602_23801.isPerfectMatching_bipartiteBlockSharpMatching`,
  `Papers.arxiv_2602_23801.ncard_inter_bipartiteBlockSharpMatching_eq`,
  `Papers.arxiv_2602_23801.exists_balancedBipartite_matching_inter_le`.
- **Benchmark**: `Papers.arxiv_2602_23801.bipartiteBlockGraph_five_three_benchmark`.

## Source correspondence

- Section 1.1 and Section 4 (`\label{sec:badconstruction}`, proof
  of `\ref{Prop:construction2}`): `bipartiteBlockGraph`, `bipartiteBlockMatching`,
  `ncard_inter_bipartiteBlockMatching_le`, `bipartiteBlockSharpMatching`,
  `exists_balancedBipartite_matching_inter_le`.

## Formalization Notes

In `arXiv:2602.23801v1`, `\label{Prop:construction2}` states exact real-valued edge counts `c n` for
arbitrary `1 / 2 < c < 1`, whereas `c n` need not be an integer. Taking `b = ⌈c n⌉₊` on
`bipartiteBlockGraph n ⌈c n⌉₊` realizes a matching of size `⌈c n⌉₊ ≥ c n` sharing at most
`2 ⌈c n⌉₊ - n < (2 c - 1) n + 2` edges with any perfect matching (reducing to `(2 c - 1) n`
whenever `c n ∈ ℕ`).
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Bipartite Block Graph -/

section BipartiteBlockGraph

/-- The balanced bipartite block graph on `Fin n ⊕ Fin n` with threshold `b`: `Sum.inl i` and
`Sum.inr j` are adjacent iff `i.val < b` or `j.val < b`, with no edges inside either part. -/
def bipartiteBlockGraph (n b : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    ∃ i j : Fin n, ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)) ∧
      (i.val < b ∨ j.val < b)
  symm.symm _ _ := fun ⟨i, j, hside, hlt⟩ ↦
    ⟨i, j, hside.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩), hlt⟩
  loopless.irrefl _ := fun ⟨_, _, hside, _⟩ ↦
    hside.elim (fun h ↦ by cases h.1.symm.trans h.2)
      (fun h ↦ by cases h.1.symm.trans h.2)

lemma bipartiteBlockGraph_def (n b : ℕ) : bipartiteBlockGraph n b =
    SimpleGraph.mk
      (fun u v : Fin n ⊕ Fin n ↦
        ∃ i j : Fin n, ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)) ∧
          (i.val < b ∨ j.val < b))
      ⟨fun _ _ ⟨i, j, hside, hlt⟩ ↦
        ⟨i, j, hside.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩), hlt⟩⟩
      ⟨fun _ ⟨_, _, hside, _⟩ ↦
        hside.elim (fun h ↦ by cases h.1.symm.trans h.2)
          (fun h ↦ by cases h.1.symm.trans h.2)⟩ := (rfl)

@[simp, grind =]
theorem bipartiteBlockGraph_adj {n b : ℕ} {u v : Fin n ⊕ Fin n} :
    (bipartiteBlockGraph n b).Adj u v ↔
      ∃ i j : Fin n, ((u = .inl i ∧ v = .inr j) ∨ (u = .inr j ∧ v = .inl i)) ∧
        (i.val < b ∨ j.val < b) := Iff.rfl

/-- Decidable adjacency on `bipartiteBlockGraph`. -/
instance instDecidableRelBipartiteBlockGraph (n b : ℕ) :
    DecidableRel (bipartiteBlockGraph n b).Adj := fun u v ↦
  match u, v with
  | .inl i, .inr j => decidable_of_iff (i.val < b ∨ j.val < b) (by simp)
  | .inr j, .inl i => decidable_of_iff (i.val < b ∨ j.val < b) (by simp)
  | .inl _, .inl _ => isFalse (by simp)
  | .inr _, .inr _ => isFalse (by simp)

/-- `bipartiteBlockGraph n b` is a balanced bipartite graph with parts of size `n`. -/
theorem isBalancedBipartite_bipartiteBlockGraph (n b : ℕ) :
    IsBalancedBipartite (bipartiteBlockGraph n b) n := by
  rw [isBalancedBipartite_iff]
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext x; rcases x with i | j
    · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ .inl ⟨i, rfl⟩⟩
    · exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ .inr ⟨j, rfl⟩⟩
  · exact Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ by cases hi.trans hj.symm
  · intro u v hadj
    rw [bipartiteBlockGraph_adj] at hadj
    obtain ⟨i, j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ := hadj
    · exact .inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · exact .inr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]

private def bipartiteBlockSwapIso (n b : ℕ) :
    bipartiteBlockGraph n b ≃g bipartiteBlockGraph n b where
  toEquiv := Equiv.sumComm (Fin n) (Fin n)
  map_rel_iff' {u v} := by rcases u with i | i <;> rcases v with j | j <;> simp [or_comm]

/-- In `bipartiteBlockGraph n b`, `Sum.inl i` has degree `n` when `i.val < b`. -/
theorem degree_bipartiteBlockGraph_inl_of_lt {n b : ℕ} {i : Fin n} (hi : i.val < b) :
    (bipartiteBlockGraph n b).degree (.inl i) = n := by
  have hEq : (bipartiteBlockGraph n b).neighborFinset (.inl i) = Finset.univ.image Sum.inr := by
    ext v; rcases v with k | j <;> simp [mem_neighborFinset, hi]
  rw [← card_neighborFinset_eq_degree, hEq,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]

/-- For `b ≤ n`, `Sum.inl i` has degree `b` in `bipartiteBlockGraph n b` when `b ≤ i.val`. -/
theorem degree_bipartiteBlockGraph_inl_of_le {n b : ℕ} (hbn : b ≤ n) {i : Fin n}
    (hi : b ≤ i.val) :
    (bipartiteBlockGraph n b).degree (.inl i) = b := by
  have hEq : (bipartiteBlockGraph n b).neighborFinset (.inl i) =
      Finset.univ.image (fun k : Fin b ↦ (Sum.inr (Fin.castLE hbn k) : Fin n ⊕ Fin n)) := by
    ext v
    rcases v with k | j
    · simp [mem_neighborFinset]
    · simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · rw [bipartiteBlockGraph_adj] at h
        obtain ⟨i', j', ⟨hi', hj'⟩ | ⟨hi', _⟩, hlt⟩ := h
        · obtain rfl := Sum.inl.inj hi'
          obtain rfl := Sum.inr.inj hj'
          exact ⟨⟨j.val, hlt.elim (fun h' ↦ absurd h' (Nat.not_lt.mpr hi)) id⟩, rfl⟩
        · cases hi'
      · exact ⟨i, j, .inl ⟨rfl, rfl⟩, .inr (Sum.inr.inj hk ▸ k.isLt)⟩
  rw [← card_neighborFinset_eq_degree, hEq,
    Finset.card_image_of_injective _
      (fun (a c : Fin b) hij ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) (Sum.inr.inj hij))),
    Finset.card_fin]

/-- For `b ≤ n`, every vertex of `bipartiteBlockGraph n b` has degree at least `b`. -/
theorem le_degree_bipartiteBlockGraph {n b : ℕ} (hbn : b ≤ n) (v : Fin n ⊕ Fin n) :
    b ≤ (bipartiteBlockGraph n b).degree v := by
  have hInl : ∀ i : Fin n, b ≤ (bipartiteBlockGraph n b).degree (.inl i) := fun i ↦ by
    by_cases hi : i.val < b
    · rw [degree_bipartiteBlockGraph_inl_of_lt hi]; exact hbn
    · rw [degree_bipartiteBlockGraph_inl_of_le hbn (Nat.not_lt.mp hi)]
  rcases v with i | j
  · exact hInl i
  · rw [← (bipartiteBlockSwapIso n b).degree_eq (.inr j)]; exact hInl j

/-! ### 2. Horizontal Matching and Overlap Upper Bound -/

/-- The horizontal matching in `bipartiteBlockGraph n b` pairing `Sum.inl i` with `Sum.inr i`
for all `i : Fin n` with `i.val < b`. -/
def bipartiteBlockMatching (n b : ℕ) : (bipartiteBlockGraph n b).Subgraph where
  verts := {v : Fin n ⊕ Fin n | ∃ i : Fin n, i.val < b ∧ (v = .inl i ∨ v = .inr i)}
  Adj u v :=
    ∃ i : Fin n, i.val < b ∧ ((u = .inl i ∧ v = .inr i) ∨ (u = .inr i ∧ v = .inl i))
  adj_sub := fun ⟨i, hi, hside⟩ ↦ bipartiteBlockGraph_adj.mpr ⟨i, i, hside, .inl hi⟩
  edge_vert := fun ⟨i, hi, hside⟩ ↦
    ⟨i, hi, hside.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)⟩
  symm.symm _ _ := fun ⟨i, hi, hside⟩ ↦
    ⟨i, hi, hside.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)⟩

lemma bipartiteBlockMatching_def (n b : ℕ) : bipartiteBlockMatching n b =
    { verts := {v : Fin n ⊕ Fin n | ∃ i : Fin n, i.val < b ∧ (v = .inl i ∨ v = .inr i)}
      Adj := fun u v ↦
        ∃ i : Fin n, i.val < b ∧ ((u = .inl i ∧ v = .inr i) ∨ (u = .inr i ∧ v = .inl i))
      adj_sub := fun ⟨i, hi, hside⟩ ↦ bipartiteBlockGraph_adj.mpr ⟨i, i, hside, .inl hi⟩
      edge_vert := fun ⟨i, hi, hside⟩ ↦
        ⟨i, hi, hside.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)⟩
      symm := ⟨fun _ _ ⟨i, hi, hside⟩ ↦
        ⟨i, hi, hside.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)⟩⟩ } := (rfl)

@[simp]
theorem bipartiteBlockMatching_verts (n b : ℕ) :
    (bipartiteBlockMatching n b).verts =
      {v : Fin n ⊕ Fin n | ∃ i : Fin n, i.val < b ∧ (v = .inl i ∨ v = .inr i)} := (rfl)

@[simp, grind =]
theorem bipartiteBlockMatching_adj {n b : ℕ} {u v : Fin n ⊕ Fin n} :
    (bipartiteBlockMatching n b).Adj u v ↔
      ∃ i : Fin n, i.val < b ∧ ((u = .inl i ∧ v = .inr i) ∨ (u = .inr i ∧ v = .inl i)) := Iff.rfl

/-- `bipartiteBlockMatching n b` is a matching in `bipartiteBlockGraph n b`. -/
theorem isMatching_bipartiteBlockMatching (n b : ℕ) :
    (bipartiteBlockMatching n b).IsMatching := by
  rintro v ⟨i, hi, rfl | rfl⟩
  · refine ⟨.inr i, ⟨i, hi, .inl ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
    obtain ⟨k, _, ⟨hk, rfl⟩ | ⟨hk, _⟩⟩ := hw
    · exact congrArg Sum.inr (Sum.inl.inj hk).symm
    · cases hk
  · refine ⟨.inl i, ⟨i, hi, .inr ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
    obtain ⟨k, _, ⟨hk, _⟩ | ⟨hk, rfl⟩⟩ := hw
    · cases hk
    · exact congrArg Sum.inl (Sum.inr.inj hk).symm

private def bipartiteBlockMatchingEdge {n b : ℕ} (hbn : b ≤ n) (k : Fin b) :
    Sym2 (Fin n ⊕ Fin n) :=
  s(.inl (Fin.castLE hbn k), .inr (Fin.castLE hbn k))

private lemma bipartiteBlockMatchingEdge_injective {n b : ℕ} (hbn : b ≤ n) :
    Function.Injective (bipartiteBlockMatchingEdge hbn) := fun k₁ k₂ heq ↦ by
  dsimp [bipartiteBlockMatchingEdge] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (Sum.inl.inj h1))
  · cases h1

private lemma range_bipartiteBlockMatchingEdge {n b : ℕ} (hbn : b ≤ n) :
    Set.range (bipartiteBlockMatchingEdge hbn) = (bipartiteBlockMatching n b).edgeSet := by
  ext e
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun he ↦ ?_⟩
  · subst hk
    rw [bipartiteBlockMatchingEdge, Subgraph.mem_edgeSet, bipartiteBlockMatching_adj]
    exact ⟨Fin.castLE hbn k, k.isLt, .inl ⟨rfl, rfl⟩⟩
  · induction e using Sym2.ind with | h u v =>
    rw [Subgraph.mem_edgeSet, bipartiteBlockMatching_adj] at he
    obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
    · exact ⟨⟨i.val, hi⟩, rfl⟩
    · exact ⟨⟨i.val, hi⟩, Sym2.eq_swap⟩

/-- For `b ≤ n`, `bipartiteBlockMatching n b` has exactly `b` edges. -/
theorem ncard_edgeSet_bipartiteBlockMatching {n b : ℕ} (hbn : b ≤ n) :
    (bipartiteBlockMatching n b).edgeSet.ncard = b := by
  rw [← range_bipartiteBlockMatchingEdge hbn,
    Set.ncard_range_of_injective (bipartiteBlockMatchingEdge_injective hbn), Nat.card_fin]

/-- For `b ≤ n`, if `bipartiteBlockGraph n b` admits a perfect matching `M₁`, then
`(M₁.edgeSet ∩ (bipartiteBlockMatching n b).edgeSet).ncard ≤ 2 * b - n`. -/
theorem ncard_inter_bipartiteBlockMatching_le {n b : ℕ} (hbn : b ≤ n)
    {M₁ : (bipartiteBlockGraph n b).Subgraph} (hM₁ : M₁.IsPerfectMatching) :
    (M₁.edgeSet ∩ (bipartiteBlockMatching n b).edgeSet).ncard ≤ 2 * b - n := by
  let I : Set (Fin b) := {k : Fin b | bipartiteBlockMatchingEdge hbn k ∈ M₁.edgeSet}
  have hImgI : bipartiteBlockMatchingEdge hbn '' I =
      M₁.edgeSet ∩ (bipartiteBlockMatching n b).edgeSet := by
    ext e
    refine ⟨fun ⟨k, hkI, hkEq⟩ ↦ ?_, fun ⟨he₁, he₂⟩ ↦ ?_⟩
    · subst hkEq
      exact ⟨hkI, range_bipartiteBlockMatchingEdge hbn ▸ Set.mem_range_self k⟩
    · obtain ⟨k, rfl⟩ := (range_bipartiteBlockMatchingEdge hbn).symm ▸ he₂
      exact ⟨k, he₁, rfl⟩
  have hCardInter : (M₁.edgeSet ∩ (bipartiteBlockMatching n b).edgeSet).ncard = I.ncard := by
    rw [← hImgI, Set.ncard_image_of_injective _ (bipartiteBlockMatchingEdge_injective hbn)]
  have hMatchX₂ : ∀ t : Fin (n - b), ∃ k : Fin b,
      M₁.Adj (.inl ⟨b + t.val, by have := t.isLt; omega⟩) (.inr (Fin.castLE hbn k)) ∧
        k ∉ I := fun t ↦ by
    obtain ⟨w, hw, _⟩ := Subgraph.isPerfectMatching_iff.mp hM₁
      (.inl ⟨b + t.val, by have := t.isLt; omega⟩)
    have hadjG := M₁.adj_sub hw
    rcases w with k' | j
    · simp at hadjG
    · rw [bipartiteBlockGraph_adj] at hadjG
      obtain ⟨i', j', ⟨hi', hj'⟩ | ⟨hi', _⟩, hlt⟩ := hadjG
      · obtain rfl := Sum.inr.inj hj'
        have hiVal := congrArg (Fin.val : Fin n → ℕ) (Sum.inl.inj hi')
        dsimp at hiVal
        have hj : j.val < b := hlt.elim (fun h ↦ by omega) id
        refine ⟨⟨j.val, hj⟩, hw, fun hkI ↦ ?_⟩
        change s(.inl j, .inr j) ∈ M₁.edgeSet at hkI
        rw [Subgraph.mem_edgeSet] at hkI
        have hEq := hM₁.1.eq_of_adj_right hw hkI
        have hVal := congrArg (Fin.val : Fin n → ℕ) (Sum.inl.inj hEq)
        dsimp at hVal; omega
      · cases hi'
  choose partner hPartnerAdj hPartnerNotMem using hMatchX₂
  have hPartnerInj : Function.Injective partner := fun t₁ t₂ hEq ↦ by
    have h1 := hPartnerAdj t₁
    have h2 := hEq ▸ hPartnerAdj t₂
    have hInl := hM₁.1.eq_of_adj_right h1 h2
    have hVal := congrArg (Fin.val : Fin n → ℕ) (Sum.inl.inj hInl)
    exact Fin.ext (by dsimp at hVal; omega)
  have hRangeSub : Set.range partner ⊆ Iᶜ := fun _ ⟨t, ht⟩ ↦ ht ▸ hPartnerNotMem t
  have hRangeCard : (Set.range partner).ncard = n - b := by
    rw [Set.ncard_range_of_injective hPartnerInj, Nat.card_fin]
  have hComplLe : n - b ≤ Iᶜ.ncard := hRangeCard ▸ Set.ncard_le_ncard hRangeSub (Set.toFinite _)
  have hSum : I.ncard + Iᶜ.ncard = b := by
    have := Set.ncard_add_ncard_compl I
    rwa [Nat.card_fin] at this
  rw [hCardInter]; omega

/-! ### 3. Sharp Perfect Matching, Main Obstruction Theorem, and Benchmark -/

/-- Involutive index permutation on `Fin n` (`b ≤ n ≤ 2 * b`) fixing `[0, 2 * b - n)` and
exchanging `[2 * b - n, b)` with `[b, n)` by a translation of `n - b`. -/
def bipartiteBlockSharpPerm {n b : ℕ} (hbn : b ≤ n) (h2b : n ≤ 2 * b)
    (i : Fin n) : Fin n :=
  if _ : i.val < 2 * b - n then i
  else if _ : i.val < b then ⟨i.val + (n - b), by have := i.isLt; omega⟩
  else ⟨i.val - (n - b), by have := i.isLt; omega⟩

lemma bipartiteBlockSharpPerm_def {n b : ℕ} (hbn : b ≤ n) (h2b : n ≤ 2 * b) (i : Fin n) :
    bipartiteBlockSharpPerm hbn h2b i =
      if _ : i.val < 2 * b - n then i
      else if _ : i.val < b then ⟨i.val + (n - b), by have := i.isLt; omega⟩
      else ⟨i.val - (n - b), by have := i.isLt; omega⟩ := (rfl)

/-- `bipartiteBlockSharpPerm` is an involution on `Fin n`. -/
theorem bipartiteBlockSharpPerm_involutive {n b : ℕ} (hbn : b ≤ n) (h2b : n ≤ 2 * b) :
    Function.Involutive (bipartiteBlockSharpPerm hbn h2b) := fun i ↦ by
  have hiLt := i.isLt
  apply Fin.ext
  by_cases h1 : i.val < 2 * b - n
  · have hEq : bipartiteBlockSharpPerm hbn h2b i = i := by
      rw [bipartiteBlockSharpPerm_def, dite_eq_left h1]
    rw [hEq, hEq]
  · by_cases h2 : i.val < b
    · have hEq : bipartiteBlockSharpPerm hbn h2b i = ⟨i.val + (n - b), by omega⟩ := by
        rw [bipartiteBlockSharpPerm_def, dite_eq_right h1, dite_eq_left h2]
      rw [hEq, bipartiteBlockSharpPerm_def,
        dite_eq_right (show ¬ (i.val + (n - b) < 2 * b - n) by omega),
        dite_eq_right (show ¬ (i.val + (n - b) < b) by omega)]
      dsimp; omega
    · have hEq : bipartiteBlockSharpPerm hbn h2b i = ⟨i.val - (n - b), by omega⟩ := by
        rw [bipartiteBlockSharpPerm_def, dite_eq_right h1, dite_eq_right h2]
      rw [hEq, bipartiteBlockSharpPerm_def,
        dite_eq_right (show ¬ (i.val - (n - b) < 2 * b - n) by omega),
        dite_eq_left (show i.val - (n - b) < b by omega)]
      dsimp; omega

/-- Every index `i : Fin n` is adjacent across `bipartiteBlockGraph n b` to
`bipartiteBlockSharpPerm hbn h2b i`. -/
theorem bipartiteBlockSharpPerm_adj {n b : ℕ} (hbn : b ≤ n) (h2b : n ≤ 2 * b)
    (i : Fin n) :
    (bipartiteBlockGraph n b).Adj (.inl i) (.inr (bipartiteBlockSharpPerm hbn h2b i)) := by
  have hiLt := i.isLt
  refine ⟨i, bipartiteBlockSharpPerm hbn h2b i, .inl ⟨rfl, rfl⟩, ?_⟩
  by_cases h1 : i.val < 2 * b - n
  · exact .inl (by omega)
  · by_cases h2 : i.val < b
    · exact .inl h2
    · rw [bipartiteBlockSharpPerm_def, dite_eq_right h1, dite_eq_right h2]
      exact .inr (by dsimp; omega)

/-- Fixed points of `bipartiteBlockSharpPerm hbn h2b` are precisely `i.val < 2 * b - n`. -/
theorem bipartiteBlockSharpPerm_eq_self_iff {n b : ℕ} (hbn : b ≤ n) (h2b : n ≤ 2 * b)
    (i : Fin n) :
    bipartiteBlockSharpPerm hbn h2b i = i ↔ i.val < 2 * b - n := by
  have hiLt := i.isLt
  by_cases h1 : i.val < 2 * b - n
  · rw [bipartiteBlockSharpPerm_def, dite_eq_left h1]; simp [h1]
  · by_cases h2 : i.val < b
    · rw [bipartiteBlockSharpPerm_def, dite_eq_right h1, dite_eq_left h2, Fin.ext_iff]
      dsimp; omega
    · rw [bipartiteBlockSharpPerm_def, dite_eq_right h1, dite_eq_right h2, Fin.ext_iff]
      dsimp; omega

/-- Explicit perfect matching in `bipartiteBlockGraph n b` (`b ≤ n ≤ 2 * b`) that keeps the first
`2 * b - n` horizontal edges of `bipartiteBlockMatching n b` and shifts `[2 * b - n, b)` onto
`[b, n)`. -/
def bipartiteBlockSharpMatching (n b : ℕ) (hbn : b ≤ n) (h2b : n ≤ 2 * b) :
    (bipartiteBlockGraph n b).Subgraph where
  verts := Set.univ
  Adj u v :=
    ∃ i : Fin n,
      (u = .inl i ∧ v = .inr (bipartiteBlockSharpPerm hbn h2b i)) ∨
        (u = .inr (bipartiteBlockSharpPerm hbn h2b i) ∧ v = .inl i)
  adj_sub := fun ⟨i, hside⟩ ↦
    hside.elim (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ bipartiteBlockSharpPerm_adj hbn h2b i)
      (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ (bipartiteBlockSharpPerm_adj hbn h2b i).symm)
  edge_vert _ := Set.mem_univ _
  symm.symm _ _ := fun ⟨i, hside⟩ ↦
    ⟨i, hside.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)⟩

lemma bipartiteBlockSharpMatching_def (n b : ℕ) (hbn : b ≤ n) (h2b : n ≤ 2 * b) :
    bipartiteBlockSharpMatching n b hbn h2b =
      { verts := Set.univ
        Adj := fun u v ↦
          ∃ i : Fin n,
            (u = .inl i ∧ v = .inr (bipartiteBlockSharpPerm hbn h2b i)) ∨
              (u = .inr (bipartiteBlockSharpPerm hbn h2b i) ∧ v = .inl i)
        adj_sub := fun ⟨i, hside⟩ ↦
          hside.elim (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ bipartiteBlockSharpPerm_adj hbn h2b i)
            (fun ⟨hu, hv⟩ ↦ hu ▸ hv ▸ (bipartiteBlockSharpPerm_adj hbn h2b i).symm)
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ ⟨i, hside⟩ ↦
          ⟨i, hside.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)⟩⟩ } := (rfl)

@[simp]
theorem bipartiteBlockSharpMatching_verts {n b : ℕ} (hbn : b ≤ n) (h2b : n ≤ 2 * b) :
    (bipartiteBlockSharpMatching n b hbn h2b).verts = Set.univ := (rfl)

@[simp, grind =]
theorem bipartiteBlockSharpMatching_adj {n b : ℕ} (hbn : b ≤ n)
    (h2b : n ≤ 2 * b) {u v : Fin n ⊕ Fin n} :
    (bipartiteBlockSharpMatching n b hbn h2b).Adj u v ↔
      ∃ i : Fin n,
        (u = .inl i ∧ v = .inr (bipartiteBlockSharpPerm hbn h2b i)) ∨
          (u = .inr (bipartiteBlockSharpPerm hbn h2b i) ∧ v = .inl i) := Iff.rfl

/-- `bipartiteBlockSharpMatching n b hbn h2b` is a perfect matching in
`bipartiteBlockGraph n b`. -/
theorem isPerfectMatching_bipartiteBlockSharpMatching {n b : ℕ} (hbn : b ≤ n)
    (h2b : n ≤ 2 * b) :
    (bipartiteBlockSharpMatching n b hbn h2b).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro v
  rcases v with i | j
  · refine ⟨.inr (bipartiteBlockSharpPerm hbn h2b i), ⟨i, .inl ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
    obtain ⟨k, ⟨hk, rfl⟩ | ⟨hk, _⟩⟩ := hw
    · rw [Sum.inl.inj hk]
    · cases hk
  · refine ⟨.inl (bipartiteBlockSharpPerm hbn h2b j),
      ⟨bipartiteBlockSharpPerm hbn h2b j,
        .inr ⟨by rw [bipartiteBlockSharpPerm_involutive hbn h2b], rfl⟩⟩,
      fun w hw ↦ ?_⟩
    obtain ⟨k, ⟨hk, _⟩ | ⟨hk, rfl⟩⟩ := hw
    · cases hk
    · have hkj := congrArg (bipartiteBlockSharpPerm hbn h2b) (Sum.inr.inj hk)
      rw [bipartiteBlockSharpPerm_involutive hbn h2b] at hkj
      exact congrArg Sum.inl hkj.symm

/-- `bipartiteBlockSharpMatching n b hbn h2b` attains the upper bound `2 * b - n` on intersection
with `bipartiteBlockMatching n b`. -/
theorem ncard_inter_bipartiteBlockSharpMatching_eq {n b : ℕ} (hbn : b ≤ n) (h2b : n ≤ 2 * b) :
    ((bipartiteBlockSharpMatching n b hbn h2b).edgeSet ∩
        (bipartiteBlockMatching n b).edgeSet).ncard = 2 * b - n := by
  let g : Fin (2 * b - n) → Sym2 (Fin n ⊕ Fin n) :=
    fun r ↦ bipartiteBlockMatchingEdge hbn ⟨r.val, by have := r.isLt; omega⟩
  have hgInj : Function.Injective g := fun r₁ r₂ heq ↦
    Fin.ext (congrArg (Fin.val : Fin b → ℕ) (bipartiteBlockMatchingEdge_injective hbn heq))
  have hRange : Set.range g =
      (bipartiteBlockSharpMatching n b hbn h2b).edgeSet ∩
        (bipartiteBlockMatching n b).edgeSet := by
    ext e
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨he₁, he₂⟩ ↦ ?_⟩
    · subst hr
      have hrLt := r.isLt
      dsimp [g, bipartiteBlockMatchingEdge]
      rw [Set.mem_inter_iff, Subgraph.mem_edgeSet, Subgraph.mem_edgeSet]
      refine ⟨⟨⟨r.val, by omega⟩, .inl ⟨rfl, ?_⟩⟩,
        ⟨⟨r.val, by omega⟩, by dsimp; omega, .inl ⟨rfl, rfl⟩⟩⟩
      exact congrArg Sum.inr
        ((bipartiteBlockSharpPerm_eq_self_iff hbn h2b ⟨r.val, by omega⟩).mpr r.isLt).symm
    · obtain ⟨k, rfl⟩ := (range_bipartiteBlockMatchingEdge hbn).symm ▸ he₂
      dsimp [bipartiteBlockMatchingEdge] at he₁ ⊢
      rw [Subgraph.mem_edgeSet] at he₁
      obtain ⟨i, ⟨hi₁, hi₂⟩ | ⟨hi₁, _⟩⟩ := he₁
      · obtain rfl := Sum.inl.inj hi₁
        have hFix := (Sum.inr.inj hi₂).symm
        have hkLt : k.val < 2 * b - n :=
          (bipartiteBlockSharpPerm_eq_self_iff hbn h2b (Fin.castLE hbn k)).mp hFix
        exact ⟨⟨k.val, hkLt⟩, rfl⟩
      · cases hi₁
  rw [← hRange, Set.ncard_range_of_injective hgInj, Nat.card_fin]

/-- For `1 / 2 < c < 1` and all sufficiently large `n`, `G := bipartiteBlockGraph n ⌈c * n⌉₊` and
`M := bipartiteBlockMatching n ⌈c * n⌉₊` form a balanced bipartite graph on `2 * n` vertices with
`δ(G) ≥ c * n`, admitting a perfect matching, such that `M` is a matching of size `⌈c * n⌉₊ ≥ c * n`
and every perfect matching `M₁` in `G` shares at most `2 * ⌈c * n⌉₊ - n` edges with `M` (and when
`c * n` is an integer, `|E(M)| = c * n` and `|E(M₁) ∩ E(M)| ≤ (2 * c - 1) * n` literally). -/
theorem exists_balancedBipartite_matching_inter_le {c : ℝ} (hc1 : 1 / 2 < c) (hc2 : c < 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let G := bipartiteBlockGraph n ⌈c * (n : ℝ)⌉₊
      let M := bipartiteBlockMatching n ⌈c * (n : ℝ)⌉₊
      IsBalancedBipartite G n ∧
        (∀ v : Fin n ⊕ Fin n, c * (n : ℝ) ≤ (G.degree v : ℝ)) ∧
        (∃ M₁ : G.Subgraph, M₁.IsPerfectMatching) ∧
        M.IsMatching ∧
        M.edgeSet.ncard = ⌈c * (n : ℝ)⌉₊ ∧
        c * (n : ℝ) ≤ (M.edgeSet.ncard : ℝ) ∧
        (∀ M₁ : G.Subgraph, M₁.IsPerfectMatching →
          ((M₁.edgeSet ∩ M.edgeSet).ncard : ℝ) ≤ 2 * (⌈c * (n : ℝ)⌉₊ : ℝ) - (n : ℝ) ∧
            ((M₁.edgeSet ∩ M.edgeSet).ncard : ℝ) < (2 * c - 1) * (n : ℝ) + 2) ∧
        ((∃ k : ℕ, c * (n : ℝ) = (k : ℝ)) →
          (M.edgeSet.ncard : ℝ) = c * (n : ℝ) ∧
            ∀ M₁ : G.Subgraph, M₁.IsPerfectMatching →
              ((M₁.edgeSet ∩ M.edgeSet).ncard : ℝ) ≤ (2 * c - 1) * (n : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ceil_bounds hc1 hc2
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨_, _, hbLt, hnLt2b, hbCeilLt⟩ := hn₀ n hn
  let b := ⌈c * (n : ℝ)⌉₊
  have hMCard : (bipartiteBlockMatching n b).edgeSet.ncard = b :=
    ncard_edgeSet_bipartiteBlockMatching hbLt.le
  have hBound : ∀ M₁ : (bipartiteBlockGraph n b).Subgraph, M₁.IsPerfectMatching →
      (((M₁.edgeSet ∩ (bipartiteBlockMatching n b).edgeSet).ncard : ℝ) ≤
          2 * (b : ℝ) - (n : ℝ)) := fun M₁ hM₁ ↦ by
    have hNat := ncard_inter_bipartiteBlockMatching_le hbLt.le hM₁
    have hCast : ((2 * b - n : ℕ) : ℝ) = 2 * (b : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub hnLt2b.le, Nat.cast_mul, Nat.cast_ofNat]
    exact hCast ▸ (by exact_mod_cast hNat)
  refine ⟨isBalancedBipartite_bipartiteBlockGraph n b,
    fun v ↦ (Nat.le_ceil _).trans (by exact_mod_cast le_degree_bipartiteBlockGraph hbLt.le v),
    ⟨bipartiteBlockSharpMatching n b hbLt.le hnLt2b.le,
      isPerfectMatching_bipartiteBlockSharpMatching hbLt.le hnLt2b.le⟩,
    isMatching_bipartiteBlockMatching n b, hMCard,
    by rw [hMCard]; exact Nat.le_ceil _,
    fun M₁ hM₁ ↦ ⟨hBound M₁ hM₁, (hBound M₁ hM₁).trans_lt (by dsimp [b]; linarith)⟩,
    fun ⟨k, hk⟩ ↦ ?_⟩
  have hbEq : (b : ℝ) = c * (n : ℝ) := by
    dsimp [b]; rw [hk, Nat.ceil_natCast]
  exact ⟨by rw [hMCard, hbEq], fun M₁ hM₁ ↦ (hBound M₁ hM₁).trans_eq (by linarith)⟩

end BipartiteBlockGraph

/-! ### 4. Concrete Finite Benchmark -/

/-- Concrete `n = 5, b = 3` (`c = 3 / 5`) benchmark for `bipartiteBlockGraph`: a `3`-edge matching
whose maximum overlap with any perfect matching is `1` (attained by
`bipartiteBlockSharpMatching`). -/
theorem bipartiteBlockGraph_five_three_benchmark :
    IsBalancedBipartite (bipartiteBlockGraph 5 3) 5 ∧
      (bipartiteBlockMatching 5 3).edgeSet.ncard = 3 ∧
      (∃ M₁ : (bipartiteBlockGraph 5 3).Subgraph, M₁.IsPerfectMatching ∧
        (M₁.edgeSet ∩ (bipartiteBlockMatching 5 3).edgeSet).ncard = 1) ∧
      ∀ M₁ : (bipartiteBlockGraph 5 3).Subgraph, M₁.IsPerfectMatching →
        (M₁.edgeSet ∩ (bipartiteBlockMatching 5 3).edgeSet).ncard ≤ 1 :=
  ⟨isBalancedBipartite_bipartiteBlockGraph 5 3,
    ncard_edgeSet_bipartiteBlockMatching (by decide),
    ⟨bipartiteBlockSharpMatching 5 3 (by decide) (by decide),
      isPerfectMatching_bipartiteBlockSharpMatching (by decide) (by decide),
      ncard_inter_bipartiteBlockSharpMatching_eq (by decide) (by decide)⟩,
    fun _ hM₁ ↦ ncard_inter_bipartiteBlockMatching_le (by decide) hM₁⟩

end Papers.arxiv_2602_23801
