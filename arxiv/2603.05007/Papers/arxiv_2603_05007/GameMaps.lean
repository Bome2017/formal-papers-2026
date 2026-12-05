module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_2603_05007.Basic

/-!
# Game Bridges: Hypergraphs, Map Invariance, and Shared-Pair Aggregation

This module provides reusable combinatorial bridges and strategy combinators built on top of
`Papers.arxiv_2603_05007.Basic` for proving sharp bounds directly on planar and toroidal grids:

1. **Upstream Hypergraph Bridges**: `PositionalGame.toHypergraph` (to Mathlib's `Hypergraph`),
   `PositionalGame.toUniformHypergraph` (to `TauCeti.UniformHypergraph`), and
   `PositionalGame.ofUniformHypergraph` (from `TauCeti.UniformHypergraph`).
2. **Embedding / Relabeling Invariance**: `PositionalGame.map` (transporting boards, winning sets,
   `terminalScore`, `makerScoreFrom`, `breakerScoreFrom`, `score`, `scoreBreakerFirst`, and
   `Pairing.map` across any injective embedding `f : U ↪ V`).
3. **Global-Pairing Disjoint-Winning-Set Block Aggregation**: proving global lower bounds from a
   single pairing `P : Pairing G.board` and pairwise disjoint winning-set blocks (allowing vertices
   and pairs to overlap across tiles).
4. **Shared-Pairs + Disjoint-Interior Adaptive Superadditivity**: proving second-player lower
   bounds when Maker plays a pairing strategy on shared boundary pairs `Q` together with
   independent second-player adaptive strategies on pairwise disjoint interior subboards `sub i`
   (used in Section 6 Theorem 19 on genuine hexagonal grids).
-/

@[expose] public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

namespace PositionalGame

section HypergraphBridges

/-- View a `PositionalGame V` as a `Mathlib` `Hypergraph V` whose vertex set is `(G.board : Set V)`
and whose edge set consists of `(e : Set V)` for `e ∈ G.winningSets`. -/
def toHypergraph {V : Type*} (G : PositionalGame V) : Hypergraph V where
  vertexSet := (G.board : Set V)
  edgeSet := {s : Set V | ∃ e ∈ G.winningSets, (e : Set V) = s}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro s ⟨e, he, rfl⟩ x hx
    exact G.winningSets_subset_board e he hx

@[simp]
lemma toHypergraph_vertexSet {V : Type*} (G : PositionalGame V) :
    G.toHypergraph.vertexSet = (G.board : Set V) := rfl

@[simp]
lemma mem_toHypergraph_edgeSet {V : Type*} (G : PositionalGame V) {e : Finset V} :
    (e : Set V) ∈ G.toHypergraph.edgeSet ↔ e ∈ G.winningSets :=
  ⟨fun ⟨_, he', hEq⟩ ↦ (Finset.coe_inj.mp hEq) ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩

/-- View any $k$-uniform `PositionalGame V` as a `TauCeti.UniformHypergraph k V`. -/
def toUniformHypergraph {V : Type*} (G : PositionalGame V) {k : ℕ} (hUnif : G.IsUniform k) :
    TauCeti.UniformHypergraph k V where
  edges := G.winningSets
  edge_card e he := hUnif e he

@[simp]
lemma toUniformHypergraph_edges {V : Type*} (G : PositionalGame V) {k : ℕ}
    (hUnif : G.IsUniform k) :
    (G.toUniformHypergraph hUnif).edges = G.winningSets := rfl

/-- Construct a $k$-uniform `PositionalGame V` from a `TauCeti.UniformHypergraph k V` with board
given by the union of its hyperedges. -/
def ofUniformHypergraph {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) : PositionalGame V where
  board := H.edges.biUnion id
  winningSets := H.edges
  winningSets_subset_board e he _ hv := Finset.mem_biUnion.mpr ⟨e, he, hv⟩

@[simp]
lemma ofUniformHypergraph_winningSets {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) :
    (ofUniformHypergraph H).winningSets = H.edges := rfl

lemma ofUniformHypergraph_isUniform {k : ℕ} {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) :
    (ofUniformHypergraph H).IsUniform k :=
  fun e he ↦ H.edge_card e he

end HypergraphBridges

section MapInvariance

variable {U V : Type*}

/-- Lift an injective vertex map `f : U ↪ V` to `Finset U ↪ Finset V`. -/
def finsetEmb (f : U ↪ V) : Finset U ↪ Finset V where
  toFun s := s.map f
  inj' _ _ h := Finset.map_inj.mp h

@[simp]
lemma finsetEmb_apply (f : U ↪ V) (s : Finset U) :
    finsetEmb f s = s.map f := rfl

/-- Transport a `PositionalGame U` along a vertex embedding `f : U ↪ V`. -/
def map (G : PositionalGame U) (f : U ↪ V) : PositionalGame V where
  board := G.board.map f
  winningSets := G.winningSets.map (finsetEmb f)
  winningSets_subset_board e he v hv := by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map_of_mem f (G.winningSets_subset_board e₀ he₀ hu)

@[simp]
lemma map_board (G : PositionalGame U) (f : U ↪ V) :
    (G.map f).board = G.board.map f := rfl

@[simp]
lemma map_winningSets (G : PositionalGame U) (f : U ↪ V) :
    (G.map f).winningSets = G.winningSets.map (finsetEmb f) := rfl

@[simp]
lemma numWinningSets_map (G : PositionalGame U) (f : U ↪ V) :
    (G.map f).numWinningSets = G.numWinningSets := by
  rw [numWinningSets_def, map_winningSets, Finset.card_map, numWinningSets_def]

lemma isUniform_map {G : PositionalGame U} (f : U ↪ V) {k : ℕ} (hUnif : G.IsUniform k) :
    (G.map f).IsUniform k := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
  change (e₀.map f).card = k
  rw [Finset.card_map]
  exact hUnif e₀ he₀

lemma terminalScore_map [DecidableEq U] [DecidableEq V]
    (G : PositionalGame U) (f : U ↪ V) (s : ℕ) (M : Finset U) :
    (G.map f).terminalScore s (M.map f) = G.terminalScore s M := by
  have hGood : (G.map f).goodWinningSets s (M.map f) =
      (G.goodWinningSets s M).map (finsetEmb f) := by
    ext e
    simp only [mem_goodWinningSets, map_winningSets, Finset.mem_map, finsetEmb_apply]
    constructor
    · rintro ⟨⟨e₀, he₀, rfl⟩, hCard⟩
      rw [← Finset.map_inter, Finset.card_map] at hCard
      exact ⟨e₀, ⟨he₀, hCard⟩, rfl⟩
    · rintro ⟨e₀, ⟨he₀, hCard⟩, rfl⟩
      refine ⟨⟨e₀, he₀, rfl⟩, ?_⟩
      rw [← Finset.map_inter, Finset.card_map]
      exact hCard
  rw [terminalScore_def, hGood, Finset.card_map, terminalScore_def]

private lemma gameScoreFrom_map_pair [DecidableEq U] [DecidableEq V]
    (G : PositionalGame U) (f : U ↪ V) (s : ℕ) :
    ∀ (n : ℕ) (rem M : Finset U),
      rem.card = n →
      (G.map f).makerScoreFrom s (rem.map f) (M.map f) = G.makerScoreFrom s rem M ∧
      (G.map f).breakerScoreFrom s (rem.map f) (M.map f) = G.breakerScoreFrom s rem M := by
  intro n
  induction n with
  | zero =>
    intro rem M hk
    have hEmp : rem = ∅ := Finset.card_eq_zero.mp hk
    subst hEmp
    simp only [Finset.map_empty, makerScoreFrom_empty, breakerScoreFrom_empty]
    exact ⟨G.terminalScore_map f s M, G.terminalScore_map f s M⟩
  | succ n ih =>
    intro rem M hk
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    have hneF : (rem.map f).Nonempty := hne.map
    constructor
    · rw [(G.map f).makerScoreFrom_of_nonempty s hneF (M.map f),
        G.makerScoreFrom_of_nonempty s hne M, Finset.sup'_map]
      refine Finset.sup'_congr hne rfl fun u hu ↦ ?_
      change (G.map f).breakerScoreFrom s ((rem.map f).erase (f u)) (insert (f u) (M.map f)) = _
      rw [← Finset.map_erase, ← Finset.map_insert]
      have hCard : (rem.erase u).card = n := by
        have := Finset.card_erase_add_one hu; omega
      exact (ih (rem.erase u) (insert u M) hCard).2
    · rw [(G.map f).breakerScoreFrom_of_nonempty s hneF (M.map f),
        G.breakerScoreFrom_of_nonempty s hne M, Finset.inf'_map]
      refine Finset.inf'_congr hne rfl fun u hu ↦ ?_
      change (G.map f).makerScoreFrom s ((rem.map f).erase (f u)) (M.map f) = _
      rw [← Finset.map_erase]
      have hCard : (rem.erase u).card = n := by
        have := Finset.card_erase_add_one hu; omega
      exact (ih (rem.erase u) M hCard).1

@[simp]
lemma makerScoreFrom_map [DecidableEq U] [DecidableEq V]
    (G : PositionalGame U) (f : U ↪ V) (s : ℕ) (rem M : Finset U) :
    (G.map f).makerScoreFrom s (rem.map f) (M.map f) = G.makerScoreFrom s rem M :=
  (G.gameScoreFrom_map_pair f s rem.card rem M rfl).1

@[simp]
lemma breakerScoreFrom_map [DecidableEq U] [DecidableEq V]
    (G : PositionalGame U) (f : U ↪ V) (s : ℕ) (rem M : Finset U) :
    (G.map f).breakerScoreFrom s (rem.map f) (M.map f) = G.breakerScoreFrom s rem M :=
  (G.gameScoreFrom_map_pair f s rem.card rem M rfl).2

@[simp]
lemma score_map [DecidableEq U] [DecidableEq V]
    (G : PositionalGame U) (f : U ↪ V) (s : ℕ) :
    (G.map f).score s = G.score s := by
  rw [score_def, score_def, map_board]
  simpa using G.makerScoreFrom_map f s G.board ∅

@[simp]
lemma scoreBreakerFirst_map [DecidableEq U] [DecidableEq V]
    (G : PositionalGame U) (f : U ↪ V) (s : ℕ) :
    (G.map f).scoreBreakerFirst s = G.scoreBreakerFirst s := by
  rw [scoreBreakerFirst_def, scoreBreakerFirst_def, map_board]
  simpa using G.breakerScoreFrom_map f s G.board ∅

end MapInvariance

end PositionalGame

namespace Pairing

variable {U V : Type*}

/-- Transport a `Pairing B` along an embedding `f : U ↪ V` to `Pairing (B.map f)`. -/
def map {B : Finset U} (P : Pairing B) (f : U ↪ V) :
    Pairing (B.map f) where
  pairs := P.pairs.map (PositionalGame.finsetEmb f)
  subset_board p hp x hx := by
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map_of_mem f (P.subset_board p₀ hp₀ hu)
  card_eq_two p hp := by
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hp
    change (p₀.map f).card = 2
    rw [Finset.card_map]
    exact P.card_eq_two p₀ hp₀
  pairwiseDisjoint p hp q hq hpq := by
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq)
    have hNe : p₀ ≠ q₀ := fun hEq ↦ hpq (hEq ▸ rfl)
    refine Finset.disjoint_left.mpr fun x hxp hxq ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hxp
    obtain ⟨v, hv, hEq⟩ := Finset.mem_map.mp hxq
    have huv : v = u := f.injective hEq
    exact Finset.disjoint_left.mp (P.pairwiseDisjoint hp₀ hq₀ hNe) hu (huv ▸ hv)

end Pairing

namespace PositionalGame

section MapInvariance

variable {V : Type*}

/-- Global terminal-score aggregation across pairwise disjoint winning-set blocks under one global
pairing `P : Pairing G.board` (pairs and vertices may overlap across tiles). -/
lemma le_pairingScore_of_disjoint_winningSetBlocks [DecidableEq V] {ι : Type*}
    (G : PositionalGame V) (P : Pairing G.board) (I : Finset ι)
    (W : ι → Finset (Finset V)) (s : ℕ) (c : ι → ℕ)
    (hWin : ∀ i ∈ I, W i ⊆ G.winningSets)
    (hWinDisj : (I : Set ι).PairwiseDisjoint W)
    (hBlock : ∀ i ∈ I, ∀ M : Finset V, P.IsTransversal M →
      c i ≤ ((W i).filter (fun e ↦ s ≤ (e ∩ M).card)).card) :
    ∑ i ∈ I, c i ≤ G.pairingScore s := by
  refine G.le_pairingScore_of_pairing s P fun M _ hM ↦ ?_
  have hSub : I.biUnion (fun i ↦ (W i).filter (fun e ↦ s ≤ (e ∩ M).card)) ⊆
      G.goodWinningSets s M := by
    intro e he
    obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heW, hCard⟩ := Finset.mem_filter.mp hei
    exact mem_goodWinningSets.mpr ⟨hWin i hi heW, hCard⟩
  have hDisj : (I : Set ι).PairwiseDisjoint
      (fun i ↦ (W i).filter (fun e ↦ s ≤ (e ∩ M).card)) :=
    fun i hi j hj hij ↦ (hWinDisj hi hj hij).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  rw [terminalScore_def]
  refine le_trans (Finset.sum_le_sum fun i hi ↦ hBlock i hi M hM) ?_
  rw [← Finset.card_biUnion hDisj]
  exact Finset.card_le_card hSub

end MapInvariance

section SharedPairsSubgames

variable {V : Type*} [DecidableEq V]

private lemma exists_mate_of_hit {Q : Finset (Finset V)} {rem : Finset V} {b : V}
    (hQSub : ∀ q ∈ Q, q ⊆ rem) (hQCard : ∀ q ∈ Q, q.card = 2)
    (hQDisj : (Q : Set (Finset V)).PairwiseDisjoint id)
    {q₀ : Finset V} (hq₀ : q₀ ∈ Q) (hbq₀ : b ∈ q₀) :
    ∃ m ∈ rem.erase b, m ∈ q₀ ∧
      (∀ q ∈ Q.erase q₀, q ⊆ (rem.erase b).erase m) ∧
      (∀ q ∈ Q.erase q₀, q.card = 2) ∧
      ((Q.erase q₀ : Set (Finset V)).PairwiseDisjoint id) := by
  have hErPos : 0 < (q₀.erase b).card := by
    rw [Finset.card_erase_of_mem hbq₀, hQCard q₀ hq₀]; omega
  obtain ⟨m, hmEr⟩ := Finset.card_pos.mp hErPos
  obtain ⟨hmb, hmq₀⟩ := Finset.mem_erase.mp hmEr
  have hmIn : m ∈ rem.erase b := Finset.mem_erase.mpr ⟨hmb, hQSub q₀ hq₀ hmq₀⟩
  refine ⟨m, hmIn, hmq₀, ?_, fun q hq ↦ hQCard q (Finset.mem_of_mem_erase hq),
    hQDisj.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))⟩
  intro q hq x hx
  obtain ⟨hqq₀, hqQ⟩ := Finset.mem_erase.mp hq
  have hDisj := Finset.disjoint_left.mp (hQDisj hqQ hq₀ hqq₀) hx
  exact Finset.mem_erase.mpr ⟨fun hxm ↦ hDisj (hxm ▸ hmq₀),
    Finset.mem_erase.mpr ⟨fun hxb ↦ hDisj (hxb ▸ hbq₀), hQSub q hqQ hx⟩⟩

private lemma breakerScoreFrom_le_breakerScoreFrom_erase_inter (G : PositionalGame V) (s : ℕ)
    {rem B : Finset V} (hRemB : rem ⊆ B) (M : Finset V) (m : V) :
    G.breakerScoreFrom s rem (M ∩ B) ≤ G.breakerScoreFrom s (rem.erase m) (insert m M ∩ B) := by
  by_cases hmB : m ∈ B
  · have hInter : insert m M ∩ B = insert m (M ∩ B) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim (fun h ↦ Or.inl h) (fun hxM ↦ Or.inr ⟨hxM, hxB⟩),
        fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hmB⟩) fun ⟨hxM, hxB⟩ ↦ ⟨Or.inr hxM, hxB⟩⟩
    rw [hInter]
    exact G.breakerScoreFrom_le_breakerScoreFrom_erase_insert_any s rem (M ∩ B) m
  · have hmRem : m ∉ rem := fun h ↦ hmB (hRemB h)
    have hInter : insert m M ∩ B = M ∩ B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hxB) hmB) (fun hxM ↦ ⟨hxM, hxB⟩),
        fun ⟨hxM, hxB⟩ ↦ ⟨Or.inr hxM, hxB⟩⟩
    rw [Finset.erase_eq_of_notMem hmRem, hInter]

private lemma le_breakerScoreFrom_of_sharedPairs_and_disjointSubgames_aux {ι : Type*}
    (G : PositionalGame V) (I : Finset ι) (sub : ι → PositionalGame V)
    (subS s : ℕ) (Q : Finset (Finset V))
    (hQCard0 : ∀ q ∈ Q, q.card = 2)
    (hQDisj0 : (Q : Set (Finset V)).PairwiseDisjoint id)
    (hBoardDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).board))
    (hQDisjSub : ∀ q ∈ Q, ∀ i ∈ I, Disjoint q (sub i).board)
    (hTerm : ∀ M : Finset V, (∀ q ∈ Q, (q ∩ M).Nonempty) →
      ∑ i ∈ I, (sub i).terminalScore subS (M ∩ (sub i).board) ≤ G.terminalScore s M) :
    ∀ (k : ℕ) (rem M : Finset V) (QRem : Finset (Finset V)) (remSub : ι → Finset V),
      rem.card = k →
      QRem ⊆ Q →
      (∀ q ∈ QRem, q ⊆ rem) →
      (∀ q ∈ Q, (q ∩ M).Nonempty ∨ q ∈ QRem) →
      (∀ i ∈ I, remSub i ⊆ rem) →
      (∀ i ∈ I, remSub i ⊆ (sub i).board) →
      ∑ i ∈ I, (sub i).breakerScoreFrom subS (remSub i) (M ∩ (sub i).board) ≤
        G.breakerScoreFrom s rem M := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem M QRem remSub hk hQSubQ hQRem hQState hSubRem hSubBoard
    have hQCard : ∀ q ∈ QRem, q.card = 2 := fun q hq ↦ hQCard0 q (hQSubQ hq)
    have hQDisj : (QRem : Set (Finset V)).PairwiseDisjoint id :=
      hQDisj0.subset (Finset.coe_subset.mpr hQSubQ)
    by_cases hne : rem.Nonempty
    · rw [G.breakerScoreFrom_of_nonempty s hne M]
      refine Finset.le_inf' hne _ fun b hb ↦ ?_
      have hStepWithMove : ∀ m ∈ rem.erase b, ∀ QRem' ⊆ QRem,
          (∀ q ∈ QRem', q ⊆ (rem.erase b).erase m) →
          (∀ q ∈ QRem, b ∈ q → q ∉ QRem' → (q ∩ insert m M).Nonempty) →
          (∀ q ∈ QRem, b ∉ q → q ∉ QRem' → (q ∩ insert m M).Nonempty) →
          (∑ i ∈ I, (sub i).breakerScoreFrom subS (((remSub i).erase b).erase m)
            (insert m M ∩ (sub i).board)) ≤ G.makerScoreFrom s (rem.erase b) M := by
        intro m hm QRem' hQ'SubQRem hQ'Rem hHitB hNoHitB
        have hCardLt : ((rem.erase b).erase m).card < k := by
          have h1 := Finset.card_erase_lt_of_mem hm
          have h2 := Finset.card_erase_lt_of_mem hb
          omega
        have hQ'State : ∀ q ∈ Q, (q ∩ insert m M).Nonempty ∨ q ∈ QRem' := by
          intro q hq
          rcases hQState q hq with ⟨v, hv⟩ | hqRem
          · obtain ⟨hvq, hvM⟩ := Finset.mem_inter.mp hv
            exact Or.inl ⟨v, Finset.mem_inter.mpr ⟨hvq, Finset.mem_insert_of_mem hvM⟩⟩
          · by_cases hq' : q ∈ QRem'
            · exact Or.inr hq'
            · by_cases hbq : b ∈ q
              · exact Or.inl (hHitB q hqRem hbq hq')
              · exact Or.inl (hNoHitB q hqRem hbq hq')
        have hSubRem' : ∀ i ∈ I, ((remSub i).erase b).erase m ⊆ (rem.erase b).erase m :=
          fun i hi ↦ Finset.erase_subset_erase m (Finset.erase_subset_erase b (hSubRem i hi))
        have hSubBoard' : ∀ i ∈ I, ((remSub i).erase b).erase m ⊆ (sub i).board :=
          fun i hi ↦ (Finset.erase_subset m _).trans
            ((Finset.erase_subset b _).trans (hSubBoard i hi))
        exact (ih _ hCardLt ((rem.erase b).erase m) (insert m M) QRem'
          (fun i ↦ ((remSub i).erase b).erase m) rfl (hQ'SubQRem.trans hQSubQ)
          hQ'Rem hQ'State hSubRem' hSubBoard').trans
          (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hm M)
      by_cases hHit : ∃ q₀ ∈ QRem, b ∈ q₀
      · obtain ⟨q₀, hq₀Rem, hbq₀⟩ := hHit
        obtain ⟨m, hmIn, hmq₀, hQ'Rem, _, _⟩ :=
          exists_mate_of_hit hQRem hQCard hQDisj hq₀Rem hbq₀
        refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
          (hStepWithMove m hmIn (QRem.erase q₀) (Finset.erase_subset _ _) hQ'Rem
            (fun q hq _ hNot ↦ by
              have hqEq : q = q₀ := by
                by_contra hNe
                exact hNot (Finset.mem_erase.mpr ⟨hNe, hq⟩)
              subst hqEq
              exact ⟨m, Finset.mem_inter.mpr ⟨hmq₀, Finset.mem_insert_self m M⟩⟩)
            (fun q hq hbq hNot ↦ by
              have hqEq : q = q₀ := by
                by_contra hNe
                exact hNot (Finset.mem_erase.mpr ⟨hNe, hq⟩)
              exact absurd (hqEq ▸ hbq₀) hbq))
        have hq₀Q : q₀ ∈ Q := hQSubQ hq₀Rem
        have hbNot : b ∉ (sub i).board :=
          Finset.disjoint_left.mp (hQDisjSub q₀ hq₀Q i hi) hbq₀
        have hmNot : m ∉ (sub i).board :=
          Finset.disjoint_left.mp (hQDisjSub q₀ hq₀Q i hi) hmq₀
        have hbNotRem : b ∉ remSub i := fun h ↦ hbNot (hSubBoard i hi h)
        have hmNotRem : m ∉ remSub i := fun h ↦ hmNot (hSubBoard i hi h)
        have hInterEq : insert m M ∩ (sub i).board = M ∩ (sub i).board := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxB⟩ ↦ ⟨hx.elim (fun h ↦ absurd (h ▸ hxB) hmNot) id, hxB⟩,
            fun ⟨hxM, hxB⟩ ↦ ⟨Or.inr hxM, hxB⟩⟩
        rw [Finset.erase_eq_of_notMem hbNotRem, Finset.erase_eq_of_notMem hmNotRem, hInterEq]
      · push Not at hHit
        by_cases hAct : ∃ i₀ ∈ I, b ∈ remSub i₀ ∧ ((remSub i₀).erase b).Nonempty
        · obtain ⟨i₀, hi₀, hbi₀, hne₀⟩ := hAct
          have hStep₀ : (sub i₀).breakerScoreFrom subS (remSub i₀) (M ∩ (sub i₀).board) ≤
              (sub i₀).makerScoreFrom subS ((remSub i₀).erase b) (M ∩ (sub i₀).board) :=
            (sub i₀).breakerScoreFrom_le_makerScoreFrom_erase subS hbi₀ (M ∩ (sub i₀).board)
          obtain ⟨m, hm₀, hSup₀⟩ := Finset.exists_mem_eq_sup' hne₀
            (fun u ↦ (sub i₀).breakerScoreFrom subS (((remSub i₀).erase b).erase u)
              (insert u (M ∩ (sub i₀).board)))
          rw [(sub i₀).makerScoreFrom_of_nonempty subS hne₀ (M ∩ (sub i₀).board), hSup₀] at hStep₀
          have hmIn : m ∈ rem.erase b := Finset.erase_subset_erase b (hSubRem i₀ hi₀) hm₀
          have hmBoard₀ : m ∈ (sub i₀).board :=
            hSubBoard i₀ hi₀ (Finset.erase_subset b _ hm₀)
          have hbBoard₀ : b ∈ (sub i₀).board := hSubBoard i₀ hi₀ hbi₀
          have hQRemKeep : ∀ q ∈ QRem, q ⊆ (rem.erase b).erase m := by
            intro q hq x hx
            have hDisjQ := hQDisjSub q (hQSubQ hq) i₀ hi₀
            refine Finset.mem_erase.mpr
              ⟨fun hxm ↦ Finset.disjoint_left.mp hDisjQ hx (hxm ▸ hmBoard₀),
              Finset.mem_erase.mpr ⟨fun hxb ↦ absurd (hxb ▸ hx) (hHit q hq), hQRem q hq hx⟩⟩
          refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
            (hStepWithMove m hmIn QRem (Finset.Subset.refl _) hQRemKeep
              (fun _ _ hbq _ ↦ absurd hbq (hHit _ ‹_›))
              (fun _ hq _ hNot ↦ absurd hq hNot))
          by_cases hii₀ : i = i₀
          · subst hii₀
            have hInter₀ : insert m M ∩ (sub i).board = insert m (M ∩ (sub i).board) := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim Or.inl (fun hxM ↦ Or.inr ⟨hxM, hxB⟩),
                fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hmBoard₀⟩)
                  fun ⟨hxM, hxB⟩ ↦ ⟨Or.inr hxM, hxB⟩⟩
            rw [hInter₀]
            exact hStep₀
          · have hbNotB : b ∉ (sub i).board :=
              Finset.disjoint_left.mp (hBoardDisj hi₀ hi (Ne.symm hii₀)) hbBoard₀
            have hmNotB : m ∉ (sub i).board :=
              Finset.disjoint_left.mp (hBoardDisj hi₀ hi (Ne.symm hii₀)) hmBoard₀
            have hbNotRem : b ∉ remSub i := fun h ↦ hbNotB (hSubBoard i hi h)
            have hmNotRem : m ∉ remSub i := fun h ↦ hmNotB (hSubBoard i hi h)
            have hInterEq : insert m M ∩ (sub i).board = M ∩ (sub i).board := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hx, hxB⟩ ↦ ⟨hx.elim (fun h ↦ absurd (h ▸ hxB) hmNotB) id, hxB⟩,
                fun ⟨hxM, hxB⟩ ↦ ⟨Or.inr hxM, hxB⟩⟩
            rw [Finset.erase_eq_of_notMem hbNotRem, Finset.erase_eq_of_notMem hmNotRem, hInterEq]
        · push Not at hAct
          have hEachErase : ∀ i ∈ I,
              (sub i).breakerScoreFrom subS (remSub i) (M ∩ (sub i).board) ≤
                (sub i).breakerScoreFrom subS ((remSub i).erase b) (M ∩ (sub i).board) := by
            intro i hi
            by_cases hbi : b ∈ remSub i
            · have hEmp : (remSub i).erase b = ∅ := hAct i hi hbi
              have hStep := (sub i).breakerScoreFrom_le_makerScoreFrom_erase subS hbi
                (M ∩ (sub i).board)
              rw [hEmp, makerScoreFrom_empty] at hStep
              rwa [hEmp, breakerScoreFrom_empty]
            · rw [Finset.erase_eq_of_notMem hbi]
          by_cases hneEr : (rem.erase b).Nonempty
          · obtain ⟨m, hm⟩ := hneEr
            let QRem' := QRem.filter (fun q ↦ m ∉ q)
            have hQ'Rem : ∀ q ∈ QRem', q ⊆ (rem.erase b).erase m := by
              intro q hq x hx
              obtain ⟨hqRem, hmq⟩ := Finset.mem_filter.mp hq
              exact Finset.mem_erase.mpr ⟨fun hxm ↦ hmq (hxm ▸ hx),
                Finset.mem_erase.mpr ⟨fun hxb ↦ hHit q hqRem (hxb ▸ hx), hQRem q hqRem hx⟩⟩
            refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_)
              (hStepWithMove m hm QRem' (Finset.filter_subset _ _) hQ'Rem
                (fun q _ hbq _ ↦ absurd hbq (hHit q ‹_›))
                (fun q hq _ hNot ↦ by
                  have hmq : m ∈ q := by
                    by_contra hmNot
                    exact hNot (Finset.mem_filter.mpr ⟨hq, hmNot⟩)
                  exact ⟨m, Finset.mem_inter.mpr ⟨hmq, Finset.mem_insert_self m M⟩⟩))
            exact (hEachErase i hi).trans
              ((sub i).breakerScoreFrom_le_breakerScoreFrom_erase_inter subS
                ((Finset.erase_subset b _).trans (hSubBoard i hi)) M m)
          · have hEmpEr : rem.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneEr
            rw [hEmpEr, makerScoreFrom_empty]
            have hAllHit : ∀ q ∈ Q, (q ∩ M).Nonempty := by
              intro q hq
              rcases hQState q hq with hDone | hqRem
              · exact hDone
              · exfalso
                have hqEmp : q = ∅ := Finset.subset_empty.mp fun x hx ↦ by
                  have hxRem : x ∈ rem := hQRem q hqRem hx
                  have hxb : x ≠ b := fun hEq ↦ hHit q hqRem (hEq ▸ hx)
                  have hxEr : x ∈ rem.erase b := Finset.mem_erase.mpr ⟨hxb, hxRem⟩
                  rwa [hEmpEr] at hxEr
                have hCard2 := hQCard0 q hq
                rw [hqEmp, Finset.card_empty] at hCard2
                omega
            refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hTerm M hAllHit)
            have hEmpI : (remSub i).erase b = ∅ :=
              Finset.subset_empty.mp (hEmpEr ▸ Finset.erase_subset_erase b (hSubRem i hi))
            have h1 := hEachErase i hi
            rwa [hEmpI, breakerScoreFrom_empty] at h1
    · have hEmp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hEmp, breakerScoreFrom_empty]
      have hAllHit : ∀ q ∈ Q, (q ∩ M).Nonempty := by
        intro q hq
        rcases hQState q hq with hDone | hqRem
        · exact hDone
        · exfalso
          have hqEmp : q = ∅ := Finset.subset_empty.mp (hEmp ▸ hQRem q hqRem)
          have hCard2 := hQCard0 q hq
          rw [hqEmp, Finset.card_empty] at hCard2
          omega
      refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hTerm M hAllHit)
      have hEmpI : remSub i = ∅ := Finset.subset_empty.mp (hEmp ▸ hSubRem i hi)
      rw [hEmpI, breakerScoreFrom_empty]

/-- **Shared-Pairs + Disjoint-Interior Adaptive Superadditivity (Theorem 19 combinator)**:
suppose `G` has a finite family `(sub i)` ($i \in I$) of interior subgames with pairwise disjoint
boards, and a global collection of disjoint $2$-element boundary pairs `Q` whose vertices lie inside
`G.board` and disjoint from every interior board `(sub i).board`. Suppose further that whenever
Maker claims a subset `M : Finset V` containing at least one vertex from each pair $q \in Q$, the
global terminal score `G.terminalScore s M` is bounded below by the sum of the component
terminal scores $\sum_{i \in I} (\mathrm{sub}_i).\mathrm{terminalScore}\ subS\
(M \cap \mathrm{sub}_i.\mathrm{board})$. Then Maker can play her pairing strategy on `Q`
simultaneously with independent second-player strategies on every interior subboard
`(sub i).board`, guaranteeing the superadditivity bound
$\sum_{i \in I} (\mathrm{sub}_i).\mathrm{scoreBreakerFirst}\ subS \le
G.\mathrm{scoreBreakerFirst}\ s$. -/
theorem le_scoreBreakerFirst_of_sharedPairs_and_disjointSubgames {ι : Type*}
    (G : PositionalGame V) (I : Finset ι) (sub : ι → PositionalGame V)
    (subS s : ℕ) (Q : Finset (Finset V))
    (hQSub : ∀ q ∈ Q, q ⊆ G.board)
    (hQCard : ∀ q ∈ Q, q.card = 2)
    (hQDisj : (Q : Set (Finset V)).PairwiseDisjoint id)
    (hBoard : ∀ i ∈ I, (sub i).board ⊆ G.board)
    (hBoardDisj : (I : Set ι).PairwiseDisjoint (fun i ↦ (sub i).board))
    (hQDisjSub : ∀ q ∈ Q, ∀ i ∈ I, Disjoint q (sub i).board)
    (hTerm : ∀ M : Finset V, (∀ q ∈ Q, (q ∩ M).Nonempty) →
      ∑ i ∈ I, (sub i).terminalScore subS (M ∩ (sub i).board) ≤ G.terminalScore s M) :
    ∑ i ∈ I, (sub i).scoreBreakerFirst subS ≤ G.scoreBreakerFirst s := by
  simp only [scoreBreakerFirst_def]
  have hAux := G.le_breakerScoreFrom_of_sharedPairs_and_disjointSubgames_aux I sub subS s Q
    hQCard hQDisj hBoardDisj hQDisjSub hTerm
    G.board.card G.board ∅ Q (fun i ↦ (sub i).board) rfl (Finset.Subset.refl _) hQSub
    (fun q hq ↦ Or.inr hq) hBoard (fun _ _ ↦ Finset.Subset.refl _)
  simpa only [Finset.empty_inter] using hAux

end SharedPairsSubgames

end PositionalGame

end Papers.arxiv_2603_05007
