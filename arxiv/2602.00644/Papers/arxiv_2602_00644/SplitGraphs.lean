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

public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2602_00644.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7: `T_{h+1}`-Free Edge Deletion on Split and Chordal Graphs

This module formalizes Section 7 of Gaikwad, Maity, and Leeja R (`arXiv:2602.00644`):

1. **Theorem 12 (`split`)**: Polynomial-time reduction from `UnaryBinPacking` to
   `T_{h+1}-Free Edge Deletion` on split graphs (`splitRedGraph`, `splitRedGraph_isSplit`,
   `theorem12_unaryBinPacking_iff_split`).
2. **Corollary 13**: Every split graph is chordal (`corollary13_splitRedGraph_isChordal`),
   immediately establishing hardness on chordal graphs via `SimpleGraph.IsSplit.isChordal`.
3. **Theorem 14**: FPT characterization of `T_{h+1}-Free Edge Deletion` on split graphs
   parameterized by solution size `k`:
   - Case 1 (`k + 1 < |V₁|`): `V₁` remains in a single connected component
     (`split_clique_stays_connected`), and greedy highest-degree selection of up to `h - |V₁|`
     vertices from `V₂` is exact (`split_case1_greedy_iff`).
   - Case 2 (`|V₁| ≤ k + 1`): `V₁` is a vertex cover of size at most `k + 1`
     (`split_clique_isVertexCover`), yielding an exact partition-enumeration characterization over
     the at most `(k + 1) ^ (k + 1)` colorings of `V₁` (`theorem14_split_case2_characterization`,
     `theorem14_split_case2_coloring_card_le`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2602_00644

/-! ### Helper lemmas for counting unordered pairs and greedy subsets -/

section Helpers

/-- Ordered strictly-increasing pairs in `Fin m × Fin m`. -/
private def ltPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- The number of strictly-increasing pairs in `Fin m × Fin m` is `Nat.choose m 2`. -/
private lemma card_ltPairs (m : ℕ) : (ltPairs m).card = Nat.choose m 2 := by
  let gtPairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint (ltPairs m) gtPairs := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hunion : ltPairs m ∪ gtPairs = (Finset.univ : Finset (Fin m)).offDiag := by
    ext ⟨a, b⟩
    simp only [ltPairs, gtPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_offDiag, true_and]
    exact ne_iff_lt_or_gt.symm
  have hswap : gtPairs.card = (ltPairs m).card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hoff : (Finset.univ : Finset (Fin m)).offDiag.card = m * (m - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases m with
    | zero => simp
    | succ k => rw [Nat.mul_succ, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h2 : 2 * (ltPairs m).card = m * (m - 1) := by
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hoff, hswap] at hcu
    omega
  rw [Nat.choose_two_right]
  omega

/-- The map `(a, b) ↦ s(a, b)` is injective on `ltPairs m`. -/
private lemma sym2_injOn_ltPairs (m : ℕ) :
    Set.InjOn (fun p : Fin m × Fin m ↦ s(p.1, p.2)) (ltPairs m : Set (Fin m × Fin m)) := by
  intro p hp q hq h
  simp only [Finset.mem_coe, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso; rw [h1, h2] at hp; exact lt_asymm hp hq

/-- Helper: `2 * n ^ 2 < n ^ 100` whenever `2 ≤ n`. -/
private lemma two_mul_sq_lt_pow_hundred {n : ℕ} (hn : 2 ≤ n) : 2 * n ^ 2 < n ^ 100 := by
  have h98 : 2 < n ^ 98 := by
    have h1 : 2 ^ 98 ≤ n ^ 98 := Nat.pow_le_pow_left hn 98
    have h2 : 2 < 2 ^ 98 := by decide
    omega
  have hpos : 0 < n ^ 2 := by positivity
  calc
    2 * n ^ 2 < n ^ 98 * n ^ 2 := Nat.mul_lt_mul_of_pos_right h98 hpos
    _ = n ^ 100 := by ring

end Helpers

/-! ### Section 7.1: Theorem 12 (`split`) and Corollary 13 -/

section SplitHardness

/-- Scaling factor `α = n ^ 100` used in the split-graph reduction of Theorem 12. -/
def splitAlpha (I : UnaryBinPackingInstance) : ℕ := I.n ^ 100

/-- Edge-deletion budget `k` in the split-graph reduction of Theorem 12. -/
def splitK (I : UnaryBinPackingInstance) : ℕ :=
  splitAlpha I * (I.t - 1) * I.totalSize + 2 * I.n * (I.n - 1) + 2 * I.n * (I.t - 1) +
    Nat.choose I.t 2

/-- Component-size threshold `h = 4(αC + n + k)` in Theorem 12. -/
def splitH (I : UnaryBinPackingInstance) : ℕ :=
  4 * (splitAlpha I * I.C + I.n + splitK I)

/-- Padding-set size `h' = h - (αC + 2n + 1)` attached to each bin vertex in Theorem 12. -/
def splitH' (I : UnaryBinPackingInstance) : ℕ :=
  splitH I - (splitAlpha I * I.C + 2 * I.n + 1)

/-- Vertex set of the split graph `G` constructed in Theorem 12 from a `UnaryBinPackingInstance`. -/
inductive SplitRedVertex (I : UnaryBinPackingInstance) : Type
  | binV (j : Fin I.t)
  | pad (j : Fin I.t) (r : Fin (splitH' I))
  | itemA (i : Fin I.n) (r : Fin (splitAlpha I * I.sizes i))
  | itemB (i : Fin I.n) (b : Fin 2)
  deriving DecidableEq

/-- Explicit equivalence witnessing finiteness of `SplitRedVertex I`. -/
def splitRedVertexEquiv (I : UnaryBinPackingInstance) :
    SplitRedVertex I ≃
      (Fin I.t ⊕ (Fin I.t × Fin (splitH' I))) ⊕
        ((Σ i : Fin I.n, Fin (splitAlpha I * I.sizes i)) ⊕ (Fin I.n × Fin 2)) where
  toFun
    | .binV j => .inl (.inl j)
    | .pad j r => .inl (.inr (j, r))
    | .itemA i r => .inr (.inl ⟨i, r⟩)
    | .itemB i b => .inr (.inr (i, b))
  invFun
    | .inl (.inl j) => .binV j
    | .inl (.inr (j, r)) => .pad j r
    | .inr (.inl ⟨i, r⟩) => .itemA i r
    | .inr (.inr (i, b)) => .itemB i b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (j | ⟨j, r⟩) | (⟨i, r⟩ | ⟨i, b⟩) <;> rfl

/-- `Fintype` instance on `SplitRedVertex I`. -/
instance instFintypeSplitRedVertex (I : UnaryBinPackingInstance) : Fintype (SplitRedVertex I) :=
  Fintype.ofEquiv _ (splitRedVertexEquiv I).symm

/-- Adjacency relation of the split graph constructed in Theorem 12. -/
def splitRedAdj (I : UnaryBinPackingInstance) : SplitRedVertex I → SplitRedVertex I → Prop
  | .binV j₁, .binV j₂ => j₁ ≠ j₂
  | .binV _, .itemB _ _ => True
  | .itemB _ _, .binV _ => True
  | .itemB i₁ b₁, .itemB i₂ b₂ => (i₁, b₁) ≠ (i₂, b₂)
  | .binV j, .pad j' _ => j = j'
  | .pad j' _, .binV j => j' = j
  | .binV _, .itemA _ _ => True
  | .itemA _ _, .binV _ => True
  | .itemB i _, .itemA i' _ => i = i'
  | .itemA i' _, .itemB i _ => i' = i
  | _, _ => False

/-- The split graph `G` constructed in Theorem 12. -/
def splitRedGraph (I : UnaryBinPackingInstance) : SimpleGraph (SplitRedVertex I) where
  Adj := splitRedAdj I
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [splitRedAdj] at h ⊢ <;> exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [splitRedAdj] at h⟩

/-- Clique side `V₁ = X ∪ ⋃ B_i` of the split graph `splitRedGraph I`. -/
def splitRedClique (I : UnaryBinPackingInstance) : Set (SplitRedVertex I) :=
  {v | (∃ j, v = .binV j) ∨ (∃ i b, v = .itemB i b)}

/-- Independent-set side `V₂ = (⋃ P_j) ∪ (⋃ A_i)` of the split graph `splitRedGraph I`. -/
def splitRedIndep (I : UnaryBinPackingInstance) : Set (SplitRedVertex I) :=
  {v | (∃ j r, v = .pad j r) ∨ (∃ i r, v = .itemA i r)}

/-- `(splitRedClique I, splitRedIndep I)` is a split partition of `splitRedGraph I`. -/
theorem splitRedGraph_isSplitPartition (I : UnaryBinPackingInstance) :
    (splitRedGraph I).IsSplitPartition (splitRedClique I) (splitRedIndep I) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v (⟨j, rfl⟩ | ⟨i, b, rfl⟩) (⟨j', r, h⟩ | ⟨i', r, h⟩) <;> cases h
  · ext v
    simp only [Set.mem_union, Set.mem_univ, iff_true, splitRedClique, splitRedIndep, Set.mem_ofPred]
    cases v with
    | binV j => exact Or.inl (Or.inl ⟨j, rfl⟩)
    | pad j r => exact Or.inr (Or.inl ⟨j, r, rfl⟩)
    | itemA i r => exact Or.inr (Or.inr ⟨i, r, rfl⟩)
    | itemB i b => exact Or.inl (Or.inr ⟨i, b, rfl⟩)
  · intro u hu v hv huv
    rcases hu with ⟨j₁, rfl⟩ | ⟨i₁, b₁, rfl⟩ <;> rcases hv with ⟨j₂, rfl⟩ | ⟨i₂, b₂, rfl⟩
    · exact fun h ↦ huv (congrArg SplitRedVertex.binV h)
    · trivial
    · trivial
    · intro h
      apply huv
      have h1 : i₁ = i₂ := congrArg Prod.fst h
      have h2 : b₁ = b₂ := congrArg Prod.snd h
      subst h1; subst h2; rfl
  · intro u hu v hv _
    rcases hu with ⟨j₁, r₁, rfl⟩ | ⟨i₁, r₁, rfl⟩ <;>
      rcases hv with ⟨j₂, r₂, rfl⟩ | ⟨i₂, r₂, rfl⟩ <;> exact id

/-- The reduction graph `splitRedGraph I` of Theorem 12 is a split graph. -/
theorem splitRedGraph_isSplit (I : UnaryBinPackingInstance) : (splitRedGraph I).IsSplit :=
  ⟨splitRedClique I, splitRedIndep I, splitRedGraph_isSplitPartition I⟩

/-- **Corollary 13**: Every split graph is chordal, so `splitRedGraph I` is a chordal graph. -/
theorem corollary13_splitRedGraph_isChordal (I : UnaryBinPackingInstance) :
    (splitRedGraph I).IsChordal :=
  (splitRedGraph_isSplit I).isChordal

/-- Helper: `splitAlpha I * I.C + 2 * I.n + 1 ≤ splitH I` for valid instances with `2 ≤ I.n`. -/
private lemma splitH'_sub_le (I : UnaryBinPackingInstance) (hn : 2 ≤ I.n) :
    splitAlpha I * I.C + 2 * I.n + 1 ≤ splitH I := by
  unfold splitH splitK
  omega

/-- **Theorem 12 (`split`)**: For any valid `UnaryBinPackingInstance` with `2 ≤ I.n`, `I` is a
yes-instance of `UnaryBinPacking` if and only if `(splitRedGraph I, splitK I, splitH I)` is a
yes-instance of `T_{h+1}-Free Edge Deletion`. -/
theorem theorem12_unaryBinPacking_iff_split (I : UnaryBinPackingInstance)
    (hvalid : I.Valid) (hn : 2 ≤ I.n) :
    UnaryBinPackingYes I ↔ HasTFreeEdgeDeletion (splitRedGraph I) (splitK I) (splitH I) := by
  classical
  set G := splitRedGraph I
  set α := splitAlpha I
  set k := splitK I
  set h := splitH I
  set h' := splitH' I
  have hsub_le : α * I.C + 2 * I.n + 1 ≤ h := splitH'_sub_le I hn
  have hα_big : 2 * I.n ^ 2 < α := two_mul_sq_lt_pow_hundred hn
  have hα_pos : 1 ≤ α := by
    have : 2 * 2 ^ 2 ≤ 2 * I.n ^ 2 := by nlinarith
    omega
  have ht_pos : 1 ≤ I.t := hvalid.2.1
  have hC_pos : 1 ≤ I.C := hvalid.2.2
  have ha_pos : ∀ i : Fin I.n, 1 ≤ I.sizes i := hvalid.1
  constructor
  · -- Forward direction: bin assignment `γ` → edge deletion set `F`
    rintro ⟨γ, hγ⟩
    let binOf : SplitRedVertex I → Fin I.t
      | .binV j => j
      | .pad j _ => j
      | .itemA i _ => γ i
      | .itemB i _ => γ i
    let F : Finset (Sym2 (SplitRedVertex I)) :=
      G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ binOf u ≠ binOf v, fun _ _ ↦ propext ne_comm⟩ e
    have hFsub : (F : Set (Sym2 (SplitRedVertex I))) ⊆ G.edgeSet := fun e he ↦
      G.mem_edgeFinset.mp (Finset.filter_subset _ _ (Finset.mem_coe.mp he))
    refine ⟨F, ⟨hFsub, ?_⟩, ?_⟩
    · -- Every component of `G \ F` is contained in `{v | binOf v = binOf u}`
      rw [hasBoundedComponents_iff_card_filter]
      intro u
      have hreach_bin : ∀ v, (G.deleteEdges (F : Set _)).Reachable u v → binOf v = binOf u := by
        intro v hrv
        obtain ⟨w⟩ := hrv
        induction w with
        | nil => rfl
        | @cons a b c hab _ ih =>
          rw [ih]
          obtain ⟨hadj, hnotF'⟩ := G.deleteEdges_adj.mp hab
          by_contra hne
          apply hnotF'
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, ?_⟩)
          exact fun heq ↦ hne heq.symm
      let j := binOf u
      let S_j : Finset (Fin I.n) := Finset.univ.filter fun i ↦ γ i = j
      let cBin : Finset (SplitRedVertex I) := {.binV j}
      let cPad : Finset (SplitRedVertex I) := Finset.univ.image fun r ↦ .pad j r
      let cA : Finset (SplitRedVertex I) :=
        S_j.biUnion fun i ↦ Finset.univ.image fun r ↦ .itemA i r
      let cB : Finset (SplitRedVertex I) :=
        S_j.biUnion fun i ↦ Finset.univ.image fun b ↦ .itemB i b
      have hcomp_sub :
          (Finset.univ.filter fun v ↦ (G.deleteEdges (F : Set _)).Reachable u v) ⊆
            cBin ∪ cPad ∪ cA ∪ cB := by
        intro v hv
        have hbj : binOf v = j := hreach_bin v (Finset.mem_filter.mp hv).2
        cases v with
        | binV j' =>
          have hj' : j' = j := hbj
          subst hj'
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        | pad j' r =>
          have hj' : j' = j := hbj
          subst hj'
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)))
        | itemA i r =>
          have hi : i ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbj⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩))
        | itemB i b =>
          have hi : i ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbj⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩)
      have hcBin : cBin.card = 1 := Finset.card_singleton _
      have hcPad : cPad.card ≤ h' := Finset.card_image_le.trans (by simp [h'])
      have hcA : cA.card ≤ α * I.C := by
        calc
          cA.card ≤ ∑ i ∈ S_j, (Finset.univ.image fun r : Fin (α * I.sizes i) ↦
              SplitRedVertex.itemA i r).card := Finset.card_biUnion_le
          _ ≤ ∑ i ∈ S_j, α * I.sizes i :=
              Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans (by simp)
          _ = α * ∑ i ∈ S_j, I.sizes i := (Finset.mul_sum _ _ _).symm
          _ ≤ α * I.C := Nat.mul_le_mul_left α (hγ j)
      have hcB : cB.card ≤ 2 * I.n := by
        have hSj : S_j.card ≤ I.n := (Finset.card_le_univ _).trans (by simp)
        calc
          cB.card ≤ ∑ i ∈ S_j, (Finset.univ.image fun b : Fin 2 ↦
              SplitRedVertex.itemB i b).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ S_j, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp)
          _ = S_j.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * I.n := by omega
      have hu1 := Finset.card_union_le (cBin ∪ cPad ∪ cA) cB
      have hu2 := Finset.card_union_le (cBin ∪ cPad) cA
      have hu3 := Finset.card_union_le cBin cPad
      have hcard := Finset.card_le_card hcomp_sub
      have hh'_def : h' = h - (α * I.C + 2 * I.n + 1) := rfl
      omega
    · -- Bound `F.card ≤ k` by covering `F` with 4 explicit edge families
      let eX : Finset (Sym2 (SplitRedVertex I)) :=
        (ltPairs I.t).image fun p ↦ s(.binV p.1, .binV p.2)
      let eAX : Finset (Sym2 (SplitRedVertex I)) :=
        (Finset.univ : Finset (Fin I.n)).biUnion fun i ↦
          ((Finset.univ : Finset (Fin (α * I.sizes i))) ×ˢ
            (Finset.univ.erase (γ i))).image fun p ↦ s(.itemA i p.1, .binV p.2)
      let eBX : Finset (Sym2 (SplitRedVertex I)) :=
        (Finset.univ : Finset (Fin I.n)).biUnion fun i ↦
          ((Finset.univ : Finset (Fin 2)) ×ˢ
            (Finset.univ.erase (γ i))).image fun p ↦ s(.itemB i p.1, .binV p.2)
      let eBB : Finset (Sym2 (SplitRedVertex I)) :=
        ((ltPairs I.n) ×ˢ ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)))).image
          fun q ↦ s(.itemB q.1.1 q.2.1, .itemB q.1.2 q.2.2)
      have hF_sub : F ⊆ eX ∪ eAX ∪ eBX ∪ eBB := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heG, hne⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
          have hbin : binOf u ≠ binOf v := hne
          cases u with
          | binV j₁ =>
            cases v with
            | binV j₂ =>
              rcases lt_or_gt_of_ne hadj with hlt | hgt
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨(j₁, j₂),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨(j₂, j₁),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap⟩)))
            | pad j₂ r =>
              simp only [G, splitRedGraph, splitRedAdj] at hadj
              exact (hbin hadj).elim
            | itemA i r =>
              have hjne : j₁ ≠ γ i := hbin
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
                  ⟨(r, j₁), Finset.mem_product.mpr
                    ⟨Finset.mem_univ r, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₁⟩⟩,
                    Sym2.eq_swap⟩⟩)))
            | itemB i b =>
              have hjne : j₁ ≠ γ i := hbin
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
                  ⟨(b, j₁), Finset.mem_product.mpr
                    ⟨Finset.mem_univ b, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₁⟩⟩,
                    Sym2.eq_swap⟩⟩))
          | pad j₁ r =>
            cases v with
            | binV j₂ =>
              simp only [G, splitRedGraph, splitRedAdj] at hadj
              exact (hbin hadj).elim
            | _ => simp [G, splitRedGraph, splitRedAdj] at hadj
          | itemA i r =>
            cases v with
            | binV j₂ =>
              have hjne : j₂ ≠ γ i := Ne.symm hbin
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
                  ⟨(r, j₂), Finset.mem_product.mpr
                    ⟨Finset.mem_univ r, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₂⟩⟩,
                    rfl⟩⟩)))
            | itemB i₂ b =>
              simp only [G, splitRedGraph, splitRedAdj] at hadj
              exact (hbin (congrArg γ hadj)).elim
            | _ => simp [G, splitRedGraph, splitRedAdj] at hadj
          | itemB i₁ b₁ =>
            cases v with
            | binV j₂ =>
              have hjne : j₂ ≠ γ i₁ := Ne.symm hbin
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ i₁, Finset.mem_image.mpr
                  ⟨(b₁, j₂), Finset.mem_product.mpr
                    ⟨Finset.mem_univ b₁, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j₂⟩⟩,
                    rfl⟩⟩))
            | itemA i₂ r =>
              simp only [G, splitRedGraph, splitRedAdj] at hadj
              exact (hbin (congrArg γ hadj)).elim
            | itemB i₂ b₂ =>
              have hine : i₁ ≠ i₂ := fun h ↦ hbin (congrArg γ h)
              rcases lt_or_gt_of_ne hine with hlt | hgt
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨((i₁, i₂), (b₁, b₂)), Finset.mem_product.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨((i₂, i₁), (b₂, b₁)), Finset.mem_product.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
                      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, Sym2.eq_swap⟩)
            | pad _ _ => simp [G, splitRedGraph, splitRedAdj] at hadj
      have heX : eX.card ≤ Nat.choose I.t 2 :=
        Finset.card_image_le.trans (le_of_eq (card_ltPairs I.t))
      have heAX : eAX.card ≤ α * (I.t - 1) * I.totalSize := by
        calc
          eAX.card ≤ ∑ i : Fin I.n,
              (((Finset.univ : Finset (Fin (α * I.sizes i))) ×ˢ
                (Finset.univ.erase (γ i))).image fun p ↦
                  s(SplitRedVertex.itemA i p.1, SplitRedVertex.binV p.2)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ i : Fin I.n, (α * I.sizes i) * (I.t - 1) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans ?_
              rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          _ = α * (I.t - 1) * I.totalSize := by
              rw [UnaryBinPackingInstance.totalSize_eq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
      have heBX : eBX.card ≤ 2 * I.n * (I.t - 1) := by
        calc
          eBX.card ≤ ∑ i : Fin I.n,
              (((Finset.univ : Finset (Fin 2)) ×ˢ
                (Finset.univ.erase (γ i))).image fun p ↦
                  s(SplitRedVertex.itemB i p.1, SplitRedVertex.binV p.2)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin I.n, 2 * (I.t - 1) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans ?_
              rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          _ = 2 * I.n * (I.t - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have heBB : eBB.card ≤ 2 * I.n * (I.n - 1) := by
        have hch : 4 * Nat.choose I.n 2 = 2 * I.n * (I.n - 1) := by
          rw [Nat.choose_two_right]
          have heven : 2 ∣ I.n * (I.n - 1) := Nat.even_mul_pred_self I.n |>.two_dvd
          obtain ⟨q, hq⟩ := heven
          rw [Nat.mul_assoc, hq, Nat.mul_div_right q zero_lt_two]
          ring
        calc
          eBB.card ≤ ((ltPairs I.n) ×ˢ
              ((Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)))).card :=
            Finset.card_image_le
          _ = Nat.choose I.n 2 * 4 := by
              rw [Finset.card_product, Finset.card_product, card_ltPairs]
              simp
          _ = 2 * I.n * (I.n - 1) := by omega
      have h1 := Finset.card_union_le (eX ∪ eAX ∪ eBX) eBB
      have h2 := Finset.card_union_le (eX ∪ eAX) eBX
      have h3 := Finset.card_union_le eX eAX
      have hle := Finset.card_le_card hF_sub
      change F.card ≤ α * (I.t - 1) * I.totalSize + 2 * I.n * (I.n - 1) + 2 * I.n * (I.t - 1) +
        Nat.choose I.t 2
      omega
  · -- Backward direction: edge deletion set `F` of size `≤ k` → bin assignment `γ`
    rintro ⟨F, ⟨hFsub, hFbnd⟩, hFcard⟩
    rw [hasBoundedComponents_iff_card_filter] at hFbnd
    set G' := G.deleteEdges (F : Set (Sym2 (SplitRedVertex I)))
    -- **Claim 1**: No component of `G'` contains two distinct vertices of `X`.
    have hClaim1 : ∀ j₁ j₂ : Fin I.t, G'.Reachable (.binV j₁) (.binV j₂) → j₁ = j₂ := by
      intro j₁ j₂ hreach
      by_contra hne
      let C : Finset (SplitRedVertex I) := Finset.univ.filter fun w ↦ G'.Reachable (.binV j₁) w
      have hC_le : C.card ≤ h := hFbnd (.binV j₁)
      let L₁ : Finset (Fin h') := Finset.univ.filter fun r ↦ s(.binV j₁, .pad j₁ r) ∈ F
      let L₂ : Finset (Fin h') := Finset.univ.filter fun r ↦ s(.binV j₂, .pad j₂ r) ∈ F
      let eL₁ : Finset (Sym2 (SplitRedVertex I)) := L₁.image fun r ↦ s(.binV j₁, .pad j₁ r)
      let eL₂ : Finset (Sym2 (SplitRedVertex I)) := L₂.image fun r ↦ s(.binV j₂, .pad j₂ r)
      have heL_disj : Disjoint eL₁ eL₂ := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact hne (SplitRedVertex.binV.inj h1').symm
        · cases h1'
      have heL_sub : eL₁ ∪ eL₂ ⊆ F := by
        intro e he
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hr).2
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hr).2
      have hL1_eq : eL₁.card = L₁.card := Finset.card_image_of_injective _ fun r₁ r₂ heq ↦ by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (SplitRedVertex.pad.inj h2).2
        · cases h1
      have hL2_eq : eL₂.card = L₂.card := Finset.card_image_of_injective _ fun r₁ r₂ heq ↦ by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (SplitRedVertex.pad.inj h2).2
        · cases h1
      have hL_sum : L₁.card + L₂.card ≤ k := by
        have hcu := Finset.card_union_of_disjoint heL_disj
        have hle := Finset.card_le_card heL_sub
        omega
      let K₁ : Finset (SplitRedVertex I) := (Finset.univ \ L₁).image fun r ↦ .pad j₁ r
      let K₂ : Finset (SplitRedVertex I) := (Finset.univ \ L₂).image fun r ↦ .pad j₂ r
      let X12 : Finset (SplitRedVertex I) := {.binV j₁, .binV j₂}
      have hX12_card : X12.card = 2 := Finset.card_pair fun h ↦ hne (SplitRedVertex.binV.inj h)
      have hK1_card : K₁.card = h' - L₁.card := by
        rw [Finset.card_image_of_injective _ fun r₁ r₂ heq ↦
          (SplitRedVertex.pad.inj heq).2, Finset.card_sdiff]
        simp [h']
      have hK2_card : K₂.card = h' - L₂.card := by
        rw [Finset.card_image_of_injective _ fun r₁ r₂ heq ↦
          (SplitRedVertex.pad.inj heq).2, Finset.card_sdiff]
        simp [h']
      have hC_sup : X12 ∪ K₁ ∪ K₂ ⊆ C := by
        intro w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        rcases Finset.mem_union.mp hw with h12 | h3
        · rcases Finset.mem_union.mp h12 with hx | hk1
          · rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact SimpleGraph.Reachable.refl _
            · rw [Finset.mem_singleton.mp hx2]; exact hreach
          · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk1
            have hnotF : s(.binV j₁, .pad j₁ r) ∉ F := fun hm ↦
              (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            exact SimpleGraph.Adj.reachable (G.deleteEdges_adj.mpr
              ⟨rfl, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩)
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h3
          have hnotF : s(.binV j₂, .pad j₂ r) ∉ F := fun hm ↦
            (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          exact hreach.trans (SimpleGraph.Adj.reachable (G.deleteEdges_adj.mpr
            ⟨rfl, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩))
      have hd1 : Disjoint X12 K₁ := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
        simp [X12] at h1
      have hd2 : Disjoint (X12 ∪ K₁) K₂ := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_union.mp h1 with hx | hk1
        · simp [X12] at hx
        · obtain ⟨r₁, _, heq⟩ := Finset.mem_image.mp hk1
          exact hne (SplitRedVertex.pad.inj heq).1
      have hC_ge : 2 + (h' - L₁.card) + (h' - L₂.card) ≤ C.card := by
        have hle := Finset.card_le_card hC_sup
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hX12_card,
          hK1_card, hK2_card] at hle
        exact hle
      have hL1_le : L₁.card ≤ h' := (Finset.card_le_univ _).trans (by simp [h'])
      have hL2_le : L₂.card ≤ h' := (Finset.card_le_univ _).trans (by simp [h'])
      have h_def : h = 4 * (α * I.C + I.n + k) := rfl
      have h'_def : h' = h - (α * I.C + 2 * I.n + 1) := rfl
      have hαC_pos : 1 ≤ α * I.C := Nat.mul_pos hα_pos hC_pos
      omega
    -- Partition `F` into `F_X`, `F_AX`, `F_BX`, `F_rem` to bound excess budget by `2n(n-1)`.
    let isXEdge : Sym2 (SplitRedVertex I) → Prop :=
      Sym2.lift ⟨fun u v ↦ (∃ j₁, u = .binV j₁) ∧ (∃ j₂, v = .binV j₂),
        fun _ _ ↦ propext and_comm⟩
    let isAXEdge : Sym2 (SplitRedVertex I) → Prop :=
      Sym2.lift ⟨fun u v ↦
        ((∃ i r, u = .itemA i r) ∧ (∃ j, v = .binV j)) ∨
        ((∃ j, u = .binV j) ∧ (∃ i r, v = .itemA i r)),
        fun _ _ ↦ propext ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩),
          fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩⟩
    let isBXEdge : Sym2 (SplitRedVertex I) → Prop :=
      Sym2.lift ⟨fun u v ↦
        ((∃ i b, u = .itemB i b) ∧ (∃ j, v = .binV j)) ∨
        ((∃ j, u = .binV j) ∧ (∃ i b, v = .itemB i b)),
        fun _ _ ↦ propext ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩),
          fun h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩⟩
    let FX : Finset (Sym2 (SplitRedVertex I)) := F.filter isXEdge
    let FAX : Finset (Sym2 (SplitRedVertex I)) := F.filter isAXEdge
    let FBX : Finset (Sym2 (SplitRedVertex I)) := F.filter isBXEdge
    let Frem : Finset (Sym2 (SplitRedVertex I)) := F \ (FX ∪ FAX ∪ FBX)
    have hFX_ge : Nat.choose I.t 2 ≤ FX.card := by
      let allX := (ltPairs I.t).image fun p ↦ s(SplitRedVertex.binV p.1, SplitRedVertex.binV p.2)
      have hallX_card : allX.card = Nat.choose I.t 2 := by
        rw [← card_ltPairs I.t]
        refine Finset.card_image_of_injOn ?_
        intro p hp q hq heq
        have h1 := sym2_injOn_ltPairs I.t hp hq
        apply h1
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨SplitRedVertex.binV.inj a, SplitRedVertex.binV.inj b⟩
        · exact Or.inr ⟨SplitRedVertex.binV.inj a, SplitRedVertex.binV.inj b⟩
      rw [← hallX_card]
      refine Finset.card_le_card fun e he ↦ ?_
      obtain ⟨⟨j₁, j₂⟩, hp, rfl⟩ := Finset.mem_image.mp he
      have hlt : j₁ < j₂ := (Finset.mem_filter.mp hp).2
      have hmemF : s(.binV j₁, .binV j₂) ∈ F := by
        by_contra hnot
        exact (ne_of_lt hlt) (hClaim1 j₁ j₂ (SimpleGraph.Adj.reachable (G.deleteEdges_adj.mpr
          ⟨ne_of_lt hlt, fun hm ↦ hnot (Finset.mem_coe.mp hm)⟩)))
      exact Finset.mem_filter.mpr ⟨hmemF, ⟨⟨j₁, rfl⟩, ⟨j₂, rfl⟩⟩⟩
    -- Helper: for any vertex `w`, at most 1 vertex `binV j` is adjacent to `w` in `G'`.
    have hdeg_binV_le_one : ∀ w : SplitRedVertex I,
        (Finset.univ.filter fun j : Fin I.t ↦ G'.Adj w (.binV j)).card ≤ 1 := by
      intro w
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      exact hClaim1 j₁ j₂ (h1.symm.reachable.trans h2.reachable)
    -- `degAX (i, r) := #{j | s(itemA i r, binV j) ∈ F}` satisfies `I.t - 1 ≤ degAX (i, r)`.
    let degAX : (Σ i : Fin I.n, Fin (α * I.sizes i)) → ℕ :=
      fun p ↦ (Finset.univ.filter fun j : Fin I.t ↦ s(.itemA p.1 p.2, .binV j) ∈ F).card
    have hdegAX_ge : ∀ p, I.t - 1 ≤ degAX p := by
      intro ⟨i, r⟩
      have hcompl : (Finset.univ.filter fun j : Fin I.t ↦ s(.itemA i r, .binV j) ∈ F).card +
          (Finset.univ.filter fun j : Fin I.t ↦ s(.itemA i r, .binV j) ∉ F).card = I.t := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hnot_sub : (Finset.univ.filter fun j : Fin I.t ↦ s(.itemA i r, .binV j) ∉ F) ⊆
          (Finset.univ.filter fun j : Fin I.t ↦ G'.Adj (.itemA i r) (.binV j)) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          G.deleteEdges_adj.mpr ⟨trivial, fun hm ↦ ?_⟩⟩
        exact (Finset.mem_filter.mp hj).2 (Finset.mem_coe.mp hm)
      have hle1 := (Finset.card_le_card hnot_sub).trans (hdeg_binV_le_one (.itemA i r))
      dsimp only [degAX]
      omega
    have hFAX_eq : ∑ p : (Σ i : Fin I.n, Fin (α * I.sizes i)), degAX p ≤ FAX.card := by
      let S := (Finset.univ : Finset (Σ i : Fin I.n, Fin (α * I.sizes i))).sigma
        fun p ↦ Finset.univ.filter fun j : Fin I.t ↦ s(.itemA p.1 p.2, .binV j) ∈ F
      have hS_card : S.card = ∑ p, degAX p := Finset.card_sigma _ _
      rw [← hS_card]
      refine Finset.card_le_card_of_injOn (fun x ↦ s(.itemA x.1.1 x.1.2, .binV x.2)) ?_ ?_
      · intro x hx
        have hmemF : s(.itemA x.1.1 x.1.2, .binV x.2) ∈ F :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨hmemF, Or.inl ⟨⟨x.1.1, x.1.2, rfl⟩, ⟨x.2, rfl⟩⟩⟩)
      · intro x _ y _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hj : x.2 = y.2 := SplitRedVertex.binV.inj h2
          obtain ⟨hi, hr⟩ := SplitRedVertex.itemA.inj h1
          cases x with
          | mk x1 x2 =>
            cases y with
            | mk y1 y2 =>
              cases x1; cases y1
              dsimp only at hi hr hj
              subst hi; subst hj
              rw [eq_of_heq hr]
        · cases h1
    have hFBX_ge : 2 * I.n * (I.t - 1) ≤ FBX.card := by
      let S := (Finset.univ : Finset (Fin I.n × Fin 2)).sigma
        fun p ↦ Finset.univ.filter fun j : Fin I.t ↦ s(.itemB p.1 p.2, .binV j) ∈ F
      have hdegB_ge : ∀ p : Fin I.n × Fin 2,
          I.t - 1 ≤ (Finset.univ.filter fun j : Fin I.t ↦ s(.itemB p.1 p.2, .binV j) ∈ F).card := by
        intro ⟨i, b⟩
        have hcompl : (Finset.univ.filter fun j : Fin I.t ↦ s(.itemB i b, .binV j) ∈ F).card +
            (Finset.univ.filter fun j : Fin I.t ↦ s(.itemB i b, .binV j) ∉ F).card = I.t := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
        have hnot_sub : (Finset.univ.filter fun j : Fin I.t ↦ s(.itemB i b, .binV j) ∉ F) ⊆
            (Finset.univ.filter fun j : Fin I.t ↦ G'.Adj (.itemB i b) (.binV j)) := by
          intro j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            G.deleteEdges_adj.mpr ⟨trivial, fun hm ↦ ?_⟩⟩
          exact (Finset.mem_filter.mp hj).2 (Finset.mem_coe.mp hm)
        have hle1 := (Finset.card_le_card hnot_sub).trans (hdeg_binV_le_one (.itemB i b))
        dsimp only
        omega
      have hS_ge : 2 * I.n * (I.t - 1) ≤ S.card := by
        rw [Finset.card_sigma]
        calc
          2 * I.n * (I.t - 1) = ∑ _p : Fin I.n × Fin 2, (I.t - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun p _ ↦ hdegB_ge p
      refine hS_ge.trans (Finset.card_le_card_of_injOn
        (fun x ↦ s(.itemB x.1.1 x.1.2, .binV x.2)) ?_ ?_)
      · intro x hx
        have hmemF : s(.itemB x.1.1 x.1.2, .binV x.2) ∈ F :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨hmemF, Or.inl ⟨⟨x.1.1, x.1.2, rfl⟩, ⟨x.2, rfl⟩⟩⟩)
      · intro x _ y _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hj := SplitRedVertex.binV.inj h2
          obtain ⟨hi, hb⟩ := SplitRedVertex.itemB.inj h1
          cases x with | mk x1 x2 =>
          cases y with | mk y1 y2 =>
          cases x1; cases y1
          dsimp only at hi hb hj; subst hi; subst hb; subst hj; rfl
        · cases h1
    -- Disjointness of `FX`, `FAX`, `FBX`, `Frem`
    have hd_X_AX : Disjoint FX FAX := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨⟨j₁, rfl⟩, ⟨j₂, rfl⟩⟩ := (Finset.mem_filter.mp h1).2
        rcases (Finset.mem_filter.mp h2).2 with ⟨⟨_, _, h⟩, _⟩ | ⟨_, ⟨_, _, h⟩⟩ <;> cases h
    have hd_XAX_BX : Disjoint (FX ∪ FAX) FBX := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        rcases Finset.mem_union.mp h1 with hx | hax
        · obtain ⟨⟨j₁, rfl⟩, ⟨j₂, rfl⟩⟩ := (Finset.mem_filter.mp hx).2
          rcases (Finset.mem_filter.mp h2).2 with ⟨⟨_, _, h⟩, _⟩ | ⟨_, ⟨_, _, h⟩⟩ <;> cases h
        · rcases (Finset.mem_filter.mp hax).2 with ⟨⟨i, r, rfl⟩, ⟨j, rfl⟩⟩ |
              ⟨⟨j, rfl⟩, ⟨i, r, rfl⟩⟩ <;>
            (rcases (Finset.mem_filter.mp h2).2 with ⟨⟨_, _, h⟩, _⟩ | ⟨_, ⟨_, _, h⟩⟩ <;> cases h)
    have hF_decomp : FX.card + FAX.card + FBX.card + Frem.card = F.card := by
      have hsub_union : FX ∪ FAX ∪ FBX ⊆ F :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
      have hsdiff := Finset.card_sdiff_add_card_eq_card hsub_union
      rw [Finset.card_union_of_disjoint hd_XAX_BX, Finset.card_union_of_disjoint hd_X_AX] at hsdiff
      dsimp only [Frem]
      omega
    have hsum_base : ∑ _p : (Σ i : Fin I.n, Fin (α * I.sizes i)), (I.t - 1) =
        α * (I.t - 1) * I.totalSize := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, smul_eq_mul]
      simp only [Fintype.card_fin]
      rw [UnaryBinPackingInstance.totalSize_eq, ← Finset.mul_sum]
      ring
    -- Unified excess budget: `∑_p (degAX p - (t - 1)) + Frem.card ≤ 2n(n - 1)`!
    have hExcess :
        (∑ p : (Σ i : Fin I.n, Fin (α * I.sizes i)), (degAX p - (I.t - 1))) + Frem.card ≤
          2 * I.n * (I.n - 1) := by
      have hsum_split :
          (∑ p : (Σ i : Fin I.n, Fin (α * I.sizes i)), (degAX p - (I.t - 1))) +
            α * (I.t - 1) * I.totalSize =
          ∑ p : (Σ i : Fin I.n, Fin (α * I.sizes i)), degAX p := by
        rw [← hsum_base, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ Nat.sub_add_cancel (hdegAX_ge p)
      have hk_def : k = α * (I.t - 1) * I.totalSize + 2 * I.n * (I.n - 1) +
          2 * I.n * (I.t - 1) + Nat.choose I.t 2 := rfl
      omega
    have hFrem_le : Frem.card ≤ 2 * I.n * (I.n - 1) := by omega
    have hα_item : ∀ i : Fin I.n, 2 * I.n * (I.n - 1) < α * I.sizes i := fun i ↦ by
      have h1 : α ≤ α * I.sizes i := Nat.le_mul_of_pos_right α (ha_pos i)
      have h2 : 2 * I.n * (I.n - 1) ≤ 2 * I.n ^ 2 := by
        have : I.n - 1 ≤ I.n := Nat.sub_le _ _
        nlinarith
      omega
    -- Helper: edges between `itemA` and `itemB` or between `pad` and `binV` in `F` lie in `Frem`.
    have hAB_mem_Frem : ∀ i r b, s(.itemA i r, .itemB i b) ∈ F →
        s(.itemA i r, .itemB i b) ∈ Frem := by
      intro i r b hm
      refine Finset.mem_sdiff.mpr ⟨hm, fun hu ↦ ?_⟩
      rcases Finset.mem_union.mp hu with h1 | h3
      · rcases Finset.mem_union.mp h1 with hX | hAX
        · obtain ⟨⟨_, h⟩, _⟩ := (Finset.mem_filter.mp hX).2; cases h
        · rcases (Finset.mem_filter.mp hAX).2 with ⟨_, ⟨_, h⟩⟩ | ⟨⟨_, h⟩, _⟩ <;> cases h
      · rcases (Finset.mem_filter.mp h3).2 with ⟨⟨_, _, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;> cases h
    have hPB_mem_Frem : ∀ j r, s(.binV j, .pad j r) ∈ F →
        s(.binV j, .pad j r) ∈ Frem := by
      intro j r hm
      refine Finset.mem_sdiff.mpr ⟨hm, fun hu ↦ ?_⟩
      rcases Finset.mem_union.mp hu with h1 | h3
      · rcases Finset.mem_union.mp h1 with hX | hAX
        · obtain ⟨_, ⟨_, h⟩⟩ := (Finset.mem_filter.mp hX).2; cases h
        · rcases (Finset.mem_filter.mp hAX).2 with ⟨⟨_, _, h⟩, _⟩ | ⟨_, ⟨_, _, h⟩⟩ <;> cases h
      · rcases (Finset.mem_filter.mp h3).2 with ⟨⟨_, _, h⟩, _⟩ | ⟨_, ⟨_, _, h⟩⟩ <;> cases h
    -- **Claim 2**: Both vertices of `B_i` belong to the same component of `G'`.
    have hClaim2 : ∀ i : Fin I.n, G'.Reachable (.itemB i 0) (.itemB i 1) := by
      intro i
      by_contra hnot
      have hpick : ∀ r : Fin (α * I.sizes i),
          ∃ b : Fin 2, s(.itemA i r, .itemB i b) ∈ Frem := by
        intro r
        by_cases h0 : s(.itemA i r, .itemB i 0) ∈ F
        · exact ⟨0, hAB_mem_Frem i r 0 h0⟩
        · by_cases h1 : s(.itemA i r, .itemB i 1) ∈ F
          · exact ⟨1, hAB_mem_Frem i r 1 h1⟩
          · exfalso
            have ha0 : G'.Adj (.itemB i 0) (.itemA i r) := G.deleteEdges_adj.mpr
              ⟨rfl, fun hm ↦ h0 (by rw [Sym2.eq_swap]; exact Finset.mem_coe.mp hm)⟩
            have ha1 : G'.Adj (.itemA i r) (.itemB i 1) := G.deleteEdges_adj.mpr
              ⟨rfl, fun hm ↦ h1 (Finset.mem_coe.mp hm)⟩
            exact hnot (ha0.reachable.trans ha1.reachable)
      let f : Fin (α * I.sizes i) → Sym2 (SplitRedVertex I) :=
        fun r ↦ s(.itemA i r, .itemB i (hpick r).choose)
      have hcard_le : α * I.sizes i ≤ Frem.card := by
        have hfin : (Finset.univ : Finset (Fin (α * I.sizes i))).card = α * I.sizes i := by simp
        rw [← hfin]
        refine Finset.card_le_card_of_injOn f (fun r _ ↦ Finset.mem_coe.mpr (hpick r).choose_spec)
          fun r₁ _ r₂ _ heq ↦ ?_
        dsimp only [f] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact eq_of_heq (SplitRedVertex.itemA.inj h1).2
        · cases h1
      have := hα_item i
      omega
    -- **Claim 3**: Each `B_i` is connected to some `v_j` in `G'`.
    have hClaim3 : ∀ i : Fin I.n, ∃ j : Fin I.t, G'.Reachable (.itemB i 0) (.binV j) := by
      intro i
      by_contra hnone
      push Not at hnone
      let R₁ : Finset (Fin (α * I.sizes i)) :=
        Finset.univ.filter fun r ↦ s(.itemA i r, .itemB i 0) ∈ F
      let R₂ : Finset (Fin (α * I.sizes i)) :=
        Finset.univ.filter fun r ↦ s(.itemA i r, .itemB i 0) ∉ F
      have hR1_le : R₁.card ≤ Frem.card := by
        refine Finset.card_le_card_of_injOn (fun r ↦ s(.itemA i r, .itemB i 0)) ?_ ?_
        · intro r hr
          exact Finset.mem_coe.mpr (hAB_mem_Frem i r 0 (Finset.mem_filter.mp hr).2)
        · intro r₁ _ r₂ _ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact eq_of_heq (SplitRedVertex.itemA.inj h1).2
          · cases h1
      have hR2_le : R₂.card ≤
          ∑ p : (Σ i' : Fin I.n, Fin (α * I.sizes i')), (degAX p - (I.t - 1)) := by
        have hstep : ∀ r ∈ R₂, 1 ≤ degAX ⟨i, r⟩ - (I.t - 1) := by
          intro r hr
          have hadjB : G'.Adj (.itemB i 0) (.itemA i r) := G.deleteEdges_adj.mpr
            ⟨rfl, fun hm ↦ (Finset.mem_filter.mp hr).2
              (by rw [Sym2.eq_swap]; exact Finset.mem_coe.mp hm)⟩
          have hall : ∀ j : Fin I.t, s(.itemA i r, .binV j) ∈ F := by
            intro j
            by_contra hnot
            exact hnone j (hadjB.reachable.trans (SimpleGraph.Adj.reachable (G.deleteEdges_adj.mpr
              ⟨trivial, fun hm ↦ hnot (Finset.mem_coe.mp hm)⟩)))
          have hdeg_eq : degAX ⟨i, r⟩ = I.t := by
            dsimp only [degAX]
            rw [Finset.filter_true_of_mem fun j _ ↦ hall j, Finset.card_univ, Fintype.card_fin]
          omega
        calc
          R₂.card = ∑ _r ∈ R₂, 1 := by simp
          _ ≤ ∑ r ∈ R₂, (degAX ⟨i, r⟩ - (I.t - 1)) := Finset.sum_le_sum hstep
          _ = ∑ p ∈ R₂.image (fun r ↦ (⟨i, r⟩ : Σ i' : Fin I.n, Fin (α * I.sizes i'))),
                (degAX p - (I.t - 1)) := by
              rw [Finset.sum_image]
              intro r₁ _ r₂ _ heq
              exact eq_of_heq (Sigma.mk.inj heq).2
          _ ≤ ∑ p : (Σ i' : Fin I.n, Fin (α * I.sizes i')), (degAX p - (I.t - 1)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hsplit : R₁.card + R₂.card = α * I.sizes i := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have := hα_item i
      omega
    -- Construct `γ : Fin I.n → Fin I.t` and verify every bin load is `≤ I.C`.
    let γ : Fin I.n → Fin I.t := fun i ↦ (hClaim3 i).choose
    have hγ_reach : ∀ i : Fin I.n, G'.Reachable (.itemB i 0) (.binV (γ i)) :=
      fun i ↦ (hClaim3 i).choose_spec
    refine ⟨γ, fun j ↦ ?_⟩
    let S_j : Finset (Fin I.n) := Finset.univ.filter fun i ↦ γ i = j
    let C : Finset (SplitRedVertex I) := Finset.univ.filter fun w ↦ G'.Reachable (.binV j) w
    have hC_le : C.card ≤ h := hFbnd (.binV j)
    let cBin : Finset (SplitRedVertex I) := {.binV j}
    let cPad : Finset (SplitRedVertex I) := Finset.univ.image fun r ↦ .pad j r
    let cB : Finset (SplitRedVertex I) :=
      S_j.biUnion fun i ↦ Finset.univ.image fun b ↦ .itemB i b
    let cA : Finset (SplitRedVertex I) :=
      S_j.biUnion fun i ↦ Finset.univ.image fun r ↦ .itemA i r
    let Target := cBin ∪ cPad ∪ cB ∪ cA
    -- Exact cardinality of `Target`: `1 + h' + 2 * S_j.card + α * ∑_{i ∈ S_j} sizes i`.
    have hcBin : cBin.card = 1 := Finset.card_singleton _
    have hcPad : cPad.card = h' := by
      rw [Finset.card_image_of_injective _ fun r₁ r₂ heq ↦
        (SplitRedVertex.pad.inj heq).2, Finset.card_univ, Fintype.card_fin]
    have hcB : cB.card = 2 * S_j.card := by
      rw [Finset.card_biUnion]
      · trans ∑ _i ∈ S_j, 2
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_image_of_injective _ fun b₁ b₂ heq ↦
            (SplitRedVertex.itemB.inj heq).2, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.sum_const, smul_eq_mul]; ring
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (SplitRedVertex.itemB.inj heq).1.symm
    have hcA : cA.card = α * ∑ i ∈ S_j, I.sizes i := by
      rw [Finset.card_biUnion]
      · trans ∑ i ∈ S_j, α * I.sizes i
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_image_of_injective _ fun r₁ r₂ heq ↦
            eq_of_heq (SplitRedVertex.itemA.inj heq).2, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.mul_sum]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (SplitRedVertex.itemA.inj heq).1.symm
    have hd1 : Disjoint cBin cPad := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rw [Finset.mem_singleton.mp h1] at h2
      obtain ⟨r, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hd2 : Disjoint (cBin ∪ cPad) cB := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i, _, hb⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
      rcases Finset.mem_union.mp h1 with h1' | h2'
      · simp [cBin] at h1'
      · obtain ⟨r, _, h⟩ := Finset.mem_image.mp h2'; cases h
    have hd3 : Disjoint (cBin ∪ cPad ∪ cB) cA := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_union.mp h1 with h12 | hb
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · simp [cBin] at h1'
        · obtain ⟨r', _, h⟩ := Finset.mem_image.mp h2'; cases h
      · obtain ⟨i', _, hb'⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨b, _, h⟩ := Finset.mem_image.mp hb'; cases h
    have hTarget_card : Target.card = 1 + h' + 2 * S_j.card + α * ∑ i ∈ S_j, I.sizes i := by
      dsimp only [Target]
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, hcBin, hcPad, hcB, hcA]
    -- Every vertex of `Target \ C` maps injectively to a distinct deleted edge in `Frem`.
    let missEdge : SplitRedVertex I → Sym2 (SplitRedVertex I)
      | .pad j' r => s(.binV j', .pad j' r)
      | .itemA i r => s(.itemA i r, .itemB i 0)
      | v => s(v, v)
    have hMiss_le : (Target \ C).card ≤ Frem.card := by
      refine Finset.card_le_card_of_injOn missEdge ?_ ?_
      · intro v hv
        obtain ⟨hvT, hvnotC⟩ := Finset.mem_sdiff.mp hv
        have hnotReach : ¬ G'.Reachable (.binV j) v := fun hr ↦
          hvnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩)
        rcases Finset.mem_union.mp hvT with h123 | hA
        · rcases Finset.mem_union.mp h123 with h12 | hB
          · rcases Finset.mem_union.mp h12 with hbin | hpad
            · rw [Finset.mem_singleton.mp hbin] at hnotReach
              exact (hnotReach (SimpleGraph.Reachable.refl _)).elim
            · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hpad
              have hmF : s(.binV j, .pad j r) ∈ F := by
                by_contra hnot
                exact hnotReach (SimpleGraph.Adj.reachable (G.deleteEdges_adj.mpr
                  ⟨rfl, fun hm ↦ hnot (Finset.mem_coe.mp hm)⟩))
              exact Finset.mem_coe.mpr (hPB_mem_Frem j r hmF)
          · obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hB
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
            have hγi : γ i = j := (Finset.mem_filter.mp hi).2
            have hr0 : G'.Reachable (.binV j) (.itemB i 0) :=
              hγi ▸ (hγ_reach i).symm
            fin_cases b
            · exact (hnotReach hr0).elim
            · exact (hnotReach (hr0.trans (hClaim2 i))).elim
        · obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp hA
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha
          have hγi : γ i = j := (Finset.mem_filter.mp hi).2
          have hr0 : G'.Reachable (.binV j) (.itemB i 0) := hγi ▸ (hγ_reach i).symm
          have hmF : s(.itemA i r, .itemB i 0) ∈ F := by
            by_contra hnot
            exact hnotReach (hr0.trans (SimpleGraph.Adj.reachable (G.deleteEdges_adj.mpr
              ⟨rfl, fun hm ↦ hnot (by rw [Sym2.eq_swap]; exact Finset.mem_coe.mp hm)⟩)))
          exact Finset.mem_coe.mpr (hAB_mem_Frem i r 0 hmF)
      · intro u hu v hv heq
        have hu_cases : (∃ r, u = .pad j r) ∨ (∃ i r, u = .itemA i r) := by
          obtain ⟨huT, hunotC⟩ := Finset.mem_sdiff.mp hu
          have hnotReach : ¬ G'.Reachable (.binV j) u := fun hr ↦
            hunotC (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hr⟩)
          rcases Finset.mem_union.mp huT with h123 | hA
          · rcases Finset.mem_union.mp h123 with h12 | hB
            · rcases Finset.mem_union.mp h12 with hbin | hpad
              · rw [Finset.mem_singleton.mp hbin] at hnotReach
                exact (hnotReach (SimpleGraph.Reachable.refl _)).elim
              · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hpad; exact Or.inl ⟨r, rfl⟩
            · obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hB
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
              have hr0 : G'.Reachable (.binV j) (.itemB i 0) :=
                (Finset.mem_filter.mp hi).2 ▸ (hγ_reach i).symm
              fin_cases b
              · exact (hnotReach hr0).elim
              · exact (hnotReach (hr0.trans (hClaim2 i))).elim
          · obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp hA
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha; exact Or.inr ⟨i, r, rfl⟩
        have hv_cases : (∃ r, v = .pad j r) ∨ (∃ i r, v = .itemA i r) := by
          obtain ⟨hvT, hvnotC⟩ := Finset.mem_sdiff.mp hv
          have hnotReach : ¬ G'.Reachable (.binV j) v := fun hr ↦
            hvnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩)
          rcases Finset.mem_union.mp hvT with h123 | hA
          · rcases Finset.mem_union.mp h123 with h12 | hB
            · rcases Finset.mem_union.mp h12 with hbin | hpad
              · rw [Finset.mem_singleton.mp hbin] at hnotReach
                exact (hnotReach (SimpleGraph.Reachable.refl _)).elim
              · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hpad; exact Or.inl ⟨r, rfl⟩
            · obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hB
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
              have hr0 : G'.Reachable (.binV j) (.itemB i 0) :=
                (Finset.mem_filter.mp hi).2 ▸ (hγ_reach i).symm
              fin_cases b
              · exact (hnotReach hr0).elim
              · exact (hnotReach (hr0.trans (hClaim2 i))).elim
          · obtain ⟨i, _, ha⟩ := Finset.mem_biUnion.mp hA
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ha; exact Or.inr ⟨i, r, rfl⟩
        rcases hu_cases with ⟨r₁, rfl⟩ | ⟨i₁, r₁, rfl⟩ <;>
          rcases hv_cases with ⟨r₂, rfl⟩ | ⟨i₂, r₂, rfl⟩
        · dsimp only [missEdge] at heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · cases h1
        · dsimp only [missEdge] at heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · dsimp only [missEdge] at heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · dsimp only [missEdge] at heq; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · cases h1
    have hTarget_le : Target.card ≤ C.card + (Target \ C).card := by
      have h1 : Target ⊆ C ∪ (Target \ C) := fun x hx ↦ by
        by_cases hc : x ∈ C
        · exact Finset.mem_union_left _ hc
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hc⟩)
      exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h2n_eq : 2 * I.n + 2 * I.n * (I.n - 1) = 2 * I.n ^ 2 := by
      cases hn' : I.n with
      | zero => omega
      | succ m =>
        have : m + 1 - 1 = m := by omega
        rw [this]; ring
    have hα_bound : α * ∑ i ∈ S_j, I.sizes i ≤ α * I.C + 2 * I.n ^ 2 := by
      have h'_def : h' = h - (α * I.C + 2 * I.n + 1) := rfl
      omega
    by_contra hgt
    push Not at hgt
    have hmul : α * I.C + α ≤ α * ∑ i ∈ S_j, I.sizes i := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left α hgt
    omega

end SplitHardness

end Papers.arxiv_2602_00644
