module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodasakshari Vidya, Chandan Anand, Prasad
   Krishnan, "Weak Private Information Retrieval for Graph-based Storage", arXiv:2607.21014
   (v1), https://arxiv.org/abs/2607.21014. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sequential Independent-Set Graph Partitions

This module formalizes the sequential independent-set partition of a finite simple storage graph
$\mathcal{G} = (\mathcal{V}, \mathcal{E})$ into $\kappa$ disjoint nonempty independent sets
$\mathcal{V} = \bigsqcup_{s=1}^{\kappa} \mathcal{I}_s$, together with the largest-independent-set
construction, downstream and upstream neighborhoods, degrees, upstream edge partition, and
partition-monotone vertex-ordering bounds for weak private information retrieval over graph-based
storage (`arXiv:2607.21014v1`). All results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.SeqIndepPartition`: sequential independent-set partition of a finite
  simple graph `G`, with sequential maximality across later parts.
* `Papers.arxiv_2607_21014.SeqIndepPartition.firstPart`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.lastPart`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.partIdx`: first and last independent sets and the
  unique part index of each vertex.
* `Papers.arxiv_2607_21014.SeqIndepPartition.IsLargest`,
  `Papers.arxiv_2607_21014.exists_largestSeqIndepPartition`,
  `Papers.arxiv_2607_21014.largestSeqIndepPartition`: largest sequential independent-set
  partitions and constructive existence for every finite simple graph.
* `Papers.arxiv_2607_21014.SeqIndepPartition.downstreamNeighbors`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.upstreamNeighbors`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.downstreamDeg`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.upstreamDeg`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.upstreamEdges`: downstream and upstream neighbors,
  degrees, and the bijection between disjoint per-vertex upstream edge sets and `G.edgeFinset`.
* `Papers.arxiv_2607_21014.SeqIndepPartition.vertexOrderEquiv`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.exists_vertexOrderEquiv`: partition-monotone
  enumeration of vertices satisfying `P.upstreamDeg (e i) ≤ i.val`.

## Source correspondence

* Subsection II-C1 (`subsec:preliminaryindepsetsandquerynotation`) and Footnote 1 of
  `main.tex`: sequential independent-set decomposition, maximal vs.
  largest independent sets (`|ℐ₁| ≤ α(𝒢)` with equality under `IsLargest`), downstream/upstream
  degrees, `d_n^↑ ≥ 1` for `n ∉ ℐ₁`, and upstream edge indexing.
* Subsection IV-A (`subsec:rate_biased`, Corollary 1 `cor:rate_lb`): edge-nonempty cardinality
  bounds and partition-respecting vertex ordering with `U_{v_i} ≤ i`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21014

/-- A sequential independent-set partition $\mathcal{V} = \bigsqcup_{s=1}^{\kappa} \mathcal{I}_s$
of a finite simple graph `G` into nonempty, pairwise disjoint independent sets such that each part
$\mathcal{I}_s$ is maximal inside $\bigcup_{t \ge s} \mathcal{I}_t$. -/
structure SeqIndepPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  /-- Number of sequential independent sets $\kappa$. -/
  numParts : ℕ
  /-- The indexed family of independent sets $\mathcal{I}_s$ ($s \in \mathrm{Fin}\ \kappa$). -/
  parts : Fin numParts → Finset V
  /-- Each part in the sequential decomposition is nonempty. -/
  parts_nonempty : ∀ s, (parts s).Nonempty
  /-- Distinct parts are disjoint. -/
  pairwise_disjoint : Pairwise fun s t ↦ Disjoint (parts s) (parts t)
  /-- The parts cover the entire vertex set $V$. -/
  biUnion_eq_univ : Finset.univ.biUnion parts = Finset.univ
  /-- Every part is an independent set of $G$. -/
  isIndepSet_parts : ∀ s, G.IsIndepSet (parts s : Set V)
  /-- Sequential maximality: each $\mathcal{I}_s$ is maximal in $\bigcup_{t \ge s} \mathcal{I}_t$,
  so every vertex in a later part $\mathcal{I}_t$ ($t > s$) has a neighbor in $\mathcal{I}_s$. -/
  exists_adj_of_lt : ∀ ⦃s t : Fin numParts⦄, s < t → ∀ v ∈ parts t, ∃ u ∈ parts s, G.Adj u v

namespace SeqIndepPartition

section PartitionAPI

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- On a nonempty vertex set, a sequential independent-set partition has at least one part. -/
theorem numParts_pos [Nonempty V] (P : SeqIndepPartition G) : 0 < P.numParts := by
  by_contra h
  have hzero : P.numParts = 0 := Nat.eq_zero_of_not_pos h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : v ∈ Finset.univ.biUnion P.parts := by
    rw [P.biUnion_eq_univ]
    exact Finset.mem_univ v
  obtain ⟨s, -, -⟩ := Finset.mem_biUnion.mp hv
  exact Fin.elim0 (hzero ▸ s)

/-- On an empty vertex set, a sequential independent-set partition has zero parts. -/
theorem numParts_eq_zero_of_isEmpty [IsEmpty V] (P : SeqIndepPartition G) :
    P.numParts = 0 := by
  by_contra h
  have hpos : 0 < P.numParts := Nat.pos_of_ne_zero h
  obtain ⟨v, -⟩ := P.parts_nonempty ⟨0, hpos⟩
  exact isEmptyElim v

/-- The sum of part cardinalities equals the total number of vertices. -/
theorem sum_card_parts (P : SeqIndepPartition G) :
    (∑ s : Fin P.numParts, (P.parts s).card) = Fintype.card V := by
  rw [← Finset.card_biUnion (fun s _ t _ hne ↦ P.pairwise_disjoint hne), P.biUnion_eq_univ,
    Finset.card_univ]

/-- Decomposition of a sum over all vertices along the parts of `P`. -/
theorem sum_univ_eq_sum_parts {M : Type*} [AddCommMonoid M] (P : SeqIndepPartition G)
    (f : V → M) : (∑ v : V, f v) = ∑ s : Fin P.numParts, ∑ v ∈ P.parts s, f v := by
  conv_lhs => rw [← P.biUnion_eq_univ]
  exact Finset.sum_biUnion fun s _ t _ hne ↦ P.pairwise_disjoint hne

/-- The first independent set $\mathcal{I}_1$ in the sequential decomposition (or `∅` if
`V` is empty). -/
def firstPart (P : SeqIndepPartition G) : Finset V :=
  if h : 0 < P.numParts then P.parts ⟨0, h⟩ else ∅

theorem firstPart_def (P : SeqIndepPartition G) :
    P.firstPart = if h : 0 < P.numParts then P.parts ⟨0, h⟩ else ∅ := by
  rfl

@[simp]
theorem firstPart_of_pos (P : SeqIndepPartition G) (h : 0 < P.numParts) :
    P.firstPart = P.parts ⟨0, h⟩ := by
  rw [firstPart_def]
  split_ifs
  rfl

theorem firstPart_eq_parts_zero [Nonempty V] (P : SeqIndepPartition G) :
    P.firstPart = P.parts ⟨0, P.numParts_pos⟩ := by
  exact P.firstPart_of_pos P.numParts_pos

theorem firstPart_nonempty [Nonempty V] (P : SeqIndepPartition G) :
    P.firstPart.Nonempty := by
  rw [P.firstPart_eq_parts_zero]
  exact P.parts_nonempty _

theorem isIndepSet_firstPart (P : SeqIndepPartition G) :
    G.IsIndepSet (P.firstPart : Set V) := by
  rw [firstPart_def]
  split_ifs with h
  · exact P.isIndepSet_parts ⟨0, h⟩
  · simp

/-- The last independent set $\mathcal{I}_\kappa$ in the sequential decomposition (or `∅` if
`V` is empty). -/
def lastPart (P : SeqIndepPartition G) : Finset V :=
  if h : 0 < P.numParts then P.parts ⟨P.numParts - 1, Nat.sub_lt h zero_lt_one⟩ else ∅

theorem lastPart_def (P : SeqIndepPartition G) :
    P.lastPart =
      if h : 0 < P.numParts then P.parts ⟨P.numParts - 1, Nat.sub_lt h zero_lt_one⟩ else ∅ := by
  rfl

@[simp]
theorem lastPart_of_pos (P : SeqIndepPartition G) (h : 0 < P.numParts) :
    P.lastPart = P.parts ⟨P.numParts - 1, Nat.sub_lt h zero_lt_one⟩ := by
  rw [lastPart_def]
  split_ifs
  rfl

theorem lastPart_eq_parts_last [Nonempty V] (P : SeqIndepPartition G) :
    P.lastPart = P.parts ⟨P.numParts - 1, Nat.sub_lt P.numParts_pos zero_lt_one⟩ := by
  exact P.lastPart_of_pos P.numParts_pos

theorem lastPart_nonempty [Nonempty V] (P : SeqIndepPartition G) :
    P.lastPart.Nonempty := by
  rw [P.lastPart_eq_parts_last]
  exact P.parts_nonempty _

theorem isIndepSet_lastPart (P : SeqIndepPartition G) :
    G.IsIndepSet (P.lastPart : Set V) := by
  rw [lastPart_def]
  split_ifs with h
  · exact P.isIndepSet_parts _
  · simp

theorem disjoint_firstPart_lastPart (P : SeqIndepPartition G) (h : 2 ≤ P.numParts) :
    Disjoint P.firstPart P.lastPart := by
  have hpos : 0 < P.numParts := by omega
  rw [P.firstPart_of_pos hpos, P.lastPart_of_pos hpos]
  apply P.pairwise_disjoint
  intro heq
  have hval : (0 : ℕ) = P.numParts - 1 := congrArg Fin.val heq
  omega

/-- Every vertex belongs to a unique part of a sequential independent-set partition. -/
theorem existsUnique_mem_parts (P : SeqIndepPartition G) (v : V) :
    ∃! s : Fin P.numParts, v ∈ P.parts s := by
  have hv : v ∈ Finset.univ.biUnion P.parts := by
    rw [P.biUnion_eq_univ]
    exact Finset.mem_univ v
  obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp hv
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) ht hs

/-- The unique part index `s : Fin P.numParts` such that `v ∈ P.parts s`. -/
noncomputable def partIdx (P : SeqIndepPartition G) (v : V) : Fin P.numParts :=
  (P.existsUnique_mem_parts v).choose

@[simp]
theorem mem_parts_partIdx (P : SeqIndepPartition G) (v : V) :
    v ∈ P.parts (P.partIdx v) := by
  exact (P.existsUnique_mem_parts v).choose_spec.1

theorem partIdx_eq_iff (P : SeqIndepPartition G) (v : V) (s : Fin P.numParts) :
    P.partIdx v = s ↔ v ∈ P.parts s := by
  constructor
  · rintro rfl
    exact P.mem_parts_partIdx v
  · intro hv
    exact ((P.existsUnique_mem_parts v).choose_spec.2 s hv).symm

theorem partIdx_eq_of_mem (P : SeqIndepPartition G) {v : V} {s : Fin P.numParts}
    (hv : v ∈ P.parts s) : P.partIdx v = s := by
  exact (P.partIdx_eq_iff v s).mpr hv

theorem parts_eq_filter_partIdx (P : SeqIndepPartition G) (s : Fin P.numParts) :
    P.parts s = Finset.univ.filter fun v ↦ P.partIdx v = s := by
  ext v
  simp [P.partIdx_eq_iff]

theorem mem_firstPart_iff_partIdx_val_eq_zero (P : SeqIndepPartition G) (v : V) :
    v ∈ P.firstPart ↔ (P.partIdx v).val = 0 := by
  have : Nonempty V := ⟨v⟩
  have hpos : 0 < P.numParts := P.numParts_pos
  rw [P.firstPart_of_pos hpos, ← P.partIdx_eq_iff, Fin.ext_iff]

theorem mem_lastPart_iff_partIdx_val_eq_pred (P : SeqIndepPartition G) (v : V) :
    v ∈ P.lastPart ↔ (P.partIdx v).val = P.numParts - 1 := by
  have : Nonempty V := ⟨v⟩
  have hpos : 0 < P.numParts := P.numParts_pos
  rw [P.lastPart_of_pos hpos, ← P.partIdx_eq_iff, Fin.ext_iff]

/-- Adjacent vertices lie in distinct parts of any sequential independent-set partition. -/
theorem partIdx_ne_of_adj (P : SeqIndepPartition G) {u v : V} (h : G.Adj u v) :
    P.partIdx u ≠ P.partIdx v := by
  intro heq
  have hu : u ∈ P.parts (P.partIdx u) := P.mem_parts_partIdx u
  have hv : v ∈ P.parts (P.partIdx u) := heq ▸ P.mem_parts_partIdx v
  exact P.isIndepSet_parts (P.partIdx u) hu hv h.ne h

/-- Predicate asserting that each part $\mathcal{I}_s$ has maximum cardinality among all
independent sets contained in $\bigcup_{t \ge s} \mathcal{I}_t$. -/
def IsLargest (P : SeqIndepPartition G) : Prop :=
  ∀ (s : Fin P.numParts) (S : Finset V),
    G.IsIndepSet (S : Set V) → (∀ v ∈ S, s ≤ P.partIdx v) → S.card ≤ (P.parts s).card

theorem isLargest_def (P : SeqIndepPartition G) :
    P.IsLargest =
      ∀ (s : Fin P.numParts) (S : Finset V),
        G.IsIndepSet (S : Set V) → (∀ v ∈ S, s ≤ P.partIdx v) → S.card ≤ (P.parts s).card := by
  rfl

@[simp]
theorem isLargest_iff (P : SeqIndepPartition G) :
    P.IsLargest ↔
      ∀ (s : Fin P.numParts) (S : Finset V),
        G.IsIndepSet (S : Set V) → (∀ v ∈ S, s ≤ P.partIdx v) → S.card ≤ (P.parts s).card := by
  rfl

/-- The cardinality of the first part is bounded above by the independence number of `G`. -/
theorem card_firstPart_le_indepNum (P : SeqIndepPartition G) :
    P.firstPart.card ≤ G.indepNum := by
  exact P.isIndepSet_firstPart.card_le_indepNum

/-- For a largest sequential independent-set partition on a nonempty graph, the first part achieves
the independence number `G.indepNum`. -/
theorem IsLargest.card_firstPart_eq_indepNum [Nonempty V] {P : SeqIndepPartition G}
    (hP : P.IsLargest) : P.firstPart.card = G.indepNum := by
  refine le_antisymm P.card_firstPart_le_indepNum ?_
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hpos : 0 < P.numParts := P.numParts_pos
  rw [← hS.card_eq, P.firstPart_of_pos hpos]
  exact P.isLargest_iff.mp hP ⟨0, hpos⟩ S hS.isIndepSet fun _ _ ↦ Nat.zero_le _

end PartitionAPI

end SeqIndepPartition

section Existence

private def listUnion {V : Type*} [DecidableEq V] (L : List (Finset V)) : Finset V :=
  L.foldr (· ∪ ·) ∅

private theorem mem_listUnion_iff {V : Type*} [DecidableEq V] {L : List (Finset V)} {v : V} :
    v ∈ listUnion L ↔ ∃ S ∈ L, v ∈ S := by
  induction L with
  | nil => simp [listUnion]
  | cons S L ih =>
    simp only [listUnion, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

private theorem getElem_subset_listUnion_drop {V : Type*} [DecidableEq V] {L : List (Finset V)}
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[j] ⊆ listUnion (L.drop i) := by
  intro v hv
  rw [mem_listUnion_iff]
  refine ⟨L[j], ?_, hv⟩
  have hlt : j - i < (L.drop i).length := by
    rw [List.length_drop]
    omega
  have hget : (L.drop i)[j - i] = L[j] := by
    rw [List.getElem_drop]
    congr 1
    omega
  rw [← hget]
  exact List.getElem_mem hlt

private theorem exists_largestIndepList {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (R : Finset V), R.card = n →
      ∃ L : List (Finset V),
        (∀ S ∈ L, S.Nonempty) ∧
        L.Pairwise Disjoint ∧
        listUnion L = R ∧
        (∀ S ∈ L, G.IsIndepSet (S : Set V)) ∧
        (∀ (i : ℕ) (hi : i < L.length) (T : Finset V),
          G.IsIndepSet (T : Set V) → T ⊆ listUnion (L.drop i) → T.card ≤ L[i].card) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R hcard
    rcases R.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · refine ⟨[], ?_, List.Pairwise.nil, rfl, ?_, ?_⟩
      · intro S hS; cases hS
      · intro S hS; cases hS
      · intro i hi; simp at hi
    · let cands : Finset (Finset V) := R.powerset.filter fun S ↦ G.IsIndepSet (S : Set V)
      have hv₀_mem : ({v₀} : Finset V) ∈ cands := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.singleton_subset_iff.mpr hv₀, by simp [SimpleGraph.IsIndepSet]⟩
      obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cands Finset.card ⟨{v₀}, hv₀_mem⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hS_mem
      obtain ⟨hSR, hS_indep⟩ := hS_mem
      have hS_pos : 1 ≤ S.card := by
        simpa using hS_max {v₀} hv₀_mem
      have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hwS⟩ := hS_nonempty
      have hlt_card : (R \ S).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro heq
        have hw : w ∈ R := hSR hwS
        rw [← heq] at hw
        exact (Finset.mem_sdiff.mp hw).2 hwS
      obtain ⟨L', hne', hdisj', hunion', hindep', hmax'⟩ := ih (R \ S).card hlt_card (R \ S) rfl
      have hUL : listUnion (S :: L') = R := by
        change S ∪ listUnion L' = R
        rw [hunion', Finset.union_sdiff_of_subset hSR]
      refine ⟨S :: L', ?_, ?_, hUL, ?_, ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact ⟨w, hwS⟩
        · exact hne' T hT'
      · rw [List.pairwise_cons]
        refine ⟨fun T hT ↦ ?_, hdisj'⟩
        have hTR : T ⊆ R \ S := by
          intro x hx
          rw [← hunion', mem_listUnion_iff]
          exact ⟨T, hT, hx⟩
        exact Disjoint.mono_right hTR disjoint_sdiff_self_right
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact hS_indep
        · exact hindep' T hT'
      · intro i hi T hT_indep hT_sub
        cases i with
        | zero =>
          change T ⊆ listUnion (S :: L') at hT_sub
          rw [hUL] at hT_sub
          exact hS_max T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_sub, hT_indep⟩)
        | succ k =>
          have hk : k < L'.length := by
            simp only [List.length_cons] at hi
            omega
          exact hmax' k hk T hT_indep hT_sub

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite simple graph admits a sequential independent-set partition satisfying
`SeqIndepPartition.IsLargest`. -/
theorem exists_largestSeqIndepPartition (G : SimpleGraph V) :
    ∃ P : SeqIndepPartition G, P.IsLargest := by
  obtain ⟨L, hne, hdisj, hunion, hindep, hmax⟩ :=
    exists_largestIndepList G (Finset.univ : Finset V).card Finset.univ rfl
  let P : SeqIndepPartition G :=
    { numParts := L.length
      parts := fun s ↦ L[s.val]
      parts_nonempty := fun s ↦ hne L[s.val] (List.getElem_mem s.isLt)
      pairwise_disjoint := fun s t hst ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hst) with hlt | hlt
        · exact List.pairwise_iff_getElem.mp hdisj s.val t.val s.isLt t.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hdisj t.val s.val t.isLt s.isLt hlt).symm
      biUnion_eq_univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        have hv : v ∈ listUnion L := by
          rw [hunion]
          exact Finset.mem_univ v
        obtain ⟨S, hS, hvS⟩ := mem_listUnion_iff.mp hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hS
        exact ⟨⟨i, hi⟩, hvS⟩
      isIndepSet_parts := fun s ↦ hindep L[s.val] (List.getElem_mem s.isLt)
      exists_adj_of_lt := fun s t hst v hv ↦ by
        by_contra hno
        push Not at hno
        have hdisj_st : Disjoint L[s.val] L[t.val] :=
          List.pairwise_iff_getElem.mp hdisj s.val t.val s.isLt t.isLt hst
        have hv_not_mem : v ∉ L[s.val] := Finset.disjoint_right.mp hdisj_st hv
        have hins_indep : G.IsIndepSet ((insert v L[s.val] : Finset V) : Set V) := by
          rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
          exact ⟨hindep L[s.val] (List.getElem_mem s.isLt),
            fun u hu _ ↦ ⟨fun hadj ↦ hno u hu hadj.symm, hno u hu⟩⟩
        have hins_sub : insert v L[s.val] ⊆ listUnion (L.drop s.val) := by
          refine Finset.insert_subset ?_ (getElem_subset_listUnion_drop (le_refl _) s.isLt)
          exact getElem_subset_listUnion_drop (le_of_lt hst) t.isLt hv
        have hcard_le := hmax s.val s.isLt (insert v L[s.val]) hins_indep hins_sub
        rw [Finset.card_insert_of_notMem hv_not_mem] at hcard_le
        omega }
  refine ⟨P, P.isLargest_iff.mpr fun s S hS_indep hS_le ↦ ?_⟩
  refine hmax s.val s.isLt S hS_indep fun v hvS ↦ ?_
  have hv_part : v ∈ L[(P.partIdx v).val] := P.mem_parts_partIdx v
  exact getElem_subset_listUnion_drop (hS_le v hvS) (P.partIdx v).isLt hv_part

/-- Canonical choice of a largest sequential independent-set partition of `G`. -/
noncomputable def largestSeqIndepPartition (G : SimpleGraph V) : SeqIndepPartition G :=
  (exists_largestSeqIndepPartition G).choose

/-- The canonical partition `largestSeqIndepPartition G` satisfies `IsLargest`. -/
theorem largestSeqIndepPartition_isLargest (G : SimpleGraph V) :
    (largestSeqIndepPartition G).IsLargest := by
  exact (exists_largestSeqIndepPartition G).choose_spec

end Existence

/-- Any graph with at least one edge has at least two vertices. -/
theorem two_le_card_verts {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) : 2 ≤ Fintype.card V := by
  classical
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := by simpa using he
    have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair hadj.ne
    calc
      2 = ({u, v} : Finset V).card := hcard.symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ

namespace SeqIndepPartition

section OrderingAndDegrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Canonical partition-monotone vertex equivalence `Fin (Fintype.card V) ≃ V` obtained by sorting
vertices according to `P.partIdx`. -/
noncomputable def vertexOrderEquiv (P : SeqIndepPartition G) : Fin (Fintype.card V) ≃ V :=
  (Tuple.sort fun i ↦ P.partIdx ((Fintype.equivFin V).symm i)).trans (Fintype.equivFin V).symm

theorem monotone_partIdx_vertexOrderEquiv (P : SeqIndepPartition G) :
    Monotone fun i ↦ P.partIdx (P.vertexOrderEquiv i) := by
  exact Tuple.monotone_sort fun i ↦ P.partIdx ((Fintype.equivFin V).symm i)

theorem partIdx_vertexOrderEquiv_le_of_le (P : SeqIndepPartition G)
    {i j : Fin (Fintype.card V)} (hij : i ≤ j) :
    P.partIdx (P.vertexOrderEquiv i) ≤ P.partIdx (P.vertexOrderEquiv j) := by
  exact P.monotone_partIdx_vertexOrderEquiv hij

theorem vertexOrderEquiv_zero_mem_firstPart [Nonempty V] (P : SeqIndepPartition G) :
    P.vertexOrderEquiv ⟨0, Fintype.card_pos⟩ ∈ P.firstPart := by
  obtain ⟨u, hu⟩ := P.firstPart_nonempty
  have hu0 : (P.partIdx u).val = 0 := (P.mem_firstPart_iff_partIdx_val_eq_zero u).mp hu
  let j : Fin (Fintype.card V) := P.vertexOrderEquiv.symm u
  let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  change P.vertexOrderEquiv i0 ∈ P.firstPart
  have hle : P.partIdx (P.vertexOrderEquiv i0) ≤ P.partIdx (P.vertexOrderEquiv j) :=
    P.partIdx_vertexOrderEquiv_le_of_le (Nat.zero_le _)
  rw [Equiv.apply_symm_apply] at hle
  have hval : (P.partIdx (P.vertexOrderEquiv i0)).val ≤ (P.partIdx u).val := hle
  rw [P.mem_firstPart_iff_partIdx_val_eq_zero]
  omega

theorem vertexOrderEquiv_last_mem_lastPart [Nonempty V] (P : SeqIndepPartition G) :
    P.vertexOrderEquiv ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ∈
      P.lastPart := by
  obtain ⟨w, hw⟩ := P.lastPart_nonempty
  have hw_last : (P.partIdx w).val = P.numParts - 1 :=
    (P.mem_lastPart_iff_partIdx_val_eq_pred w).mp hw
  let j : Fin (Fintype.card V) := P.vertexOrderEquiv.symm w
  let ilast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  change P.vertexOrderEquiv ilast ∈ P.lastPart
  have hj_le : j ≤ ilast := by
    change j.val ≤ Fintype.card V - 1
    have hj_lt : j.val < Fintype.card V := j.isLt
    omega
  have hle : P.partIdx (P.vertexOrderEquiv j) ≤ P.partIdx (P.vertexOrderEquiv ilast) :=
    P.partIdx_vertexOrderEquiv_le_of_le hj_le
  rw [Equiv.apply_symm_apply] at hle
  have hval : (P.partIdx w).val ≤ (P.partIdx (P.vertexOrderEquiv ilast)).val := hle
  have hlt : (P.partIdx (P.vertexOrderEquiv ilast)).val < P.numParts :=
    (P.partIdx (P.vertexOrderEquiv ilast)).isLt
  rw [P.mem_lastPart_iff_partIdx_val_eq_pred]
  omega

section DecidableAdj

variable [DecidableRel G.Adj]

/-- Downstream neighbors of `n`: neighbors lying in strictly later parts
(`partIdx n < partIdx m`). -/
noncomputable def downstreamNeighbors (P : SeqIndepPartition G) (n : V) : Finset V :=
  (G.neighborFinset n).filter fun m ↦ P.partIdx n < P.partIdx m

/-- Upstream neighbors of `n`: neighbors lying in strictly earlier parts
(`partIdx m < partIdx n`). -/
noncomputable def upstreamNeighbors (P : SeqIndepPartition G) (n : V) : Finset V :=
  (G.neighborFinset n).filter fun m ↦ P.partIdx m < P.partIdx n

/-- Downstream degree $d_n^{\downarrow}$ of vertex `n`. -/
noncomputable def downstreamDeg (P : SeqIndepPartition G) (n : V) : ℕ :=
  (P.downstreamNeighbors n).card

/-- Upstream degree $d_n^{\uparrow} = U_n$ of vertex `n`. -/
noncomputable def upstreamDeg (P : SeqIndepPartition G) (n : V) : ℕ :=
  (P.upstreamNeighbors n).card

theorem downstreamNeighbors_def (P : SeqIndepPartition G) (n : V) :
    P.downstreamNeighbors n = (G.neighborFinset n).filter fun m ↦ P.partIdx n < P.partIdx m := by
  rfl

theorem upstreamNeighbors_def (P : SeqIndepPartition G) (n : V) :
    P.upstreamNeighbors n = (G.neighborFinset n).filter fun m ↦ P.partIdx m < P.partIdx n := by
  rfl

theorem downstreamDeg_def (P : SeqIndepPartition G) (n : V) :
    P.downstreamDeg n = (P.downstreamNeighbors n).card := by
  rfl

theorem upstreamDeg_def (P : SeqIndepPartition G) (n : V) :
    P.upstreamDeg n = (P.upstreamNeighbors n).card := by
  rfl

@[simp]
theorem mem_downstreamNeighbors_iff (P : SeqIndepPartition G) {n m : V} :
    m ∈ P.downstreamNeighbors n ↔ G.Adj n m ∧ P.partIdx n < P.partIdx m := by
  simp [downstreamNeighbors]

@[simp]
theorem mem_upstreamNeighbors_iff (P : SeqIndepPartition G) {n m : V} :
    m ∈ P.upstreamNeighbors n ↔ G.Adj n m ∧ P.partIdx m < P.partIdx n := by
  simp [upstreamNeighbors]

theorem disjoint_downstreamNeighbors_upstreamNeighbors (P : SeqIndepPartition G) (n : V) :
    Disjoint (P.downstreamNeighbors n) (P.upstreamNeighbors n) := by
  refine Finset.disjoint_left.mpr fun m hdown hup ↦ ?_
  exact lt_asymm (P.mem_downstreamNeighbors_iff.mp hdown).2
    (P.mem_upstreamNeighbors_iff.mp hup).2

theorem downstreamNeighbors_union_upstreamNeighbors (P : SeqIndepPartition G) (n : V) :
    P.downstreamNeighbors n ∪ P.upstreamNeighbors n = G.neighborFinset n := by
  ext m
  simp only [Finset.mem_union, mem_downstreamNeighbors_iff, mem_upstreamNeighbors_iff,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases lt_or_gt_of_ne (P.partIdx_ne_of_adj h) with hlt | hgt
    · exact Or.inl ⟨h, hlt⟩
    · exact Or.inr ⟨h, hgt⟩

theorem downstreamDeg_add_upstreamDeg_eq_degree (P : SeqIndepPartition G) (n : V) :
    P.downstreamDeg n + P.upstreamDeg n = G.degree n := by
  rw [downstreamDeg_def, upstreamDeg_def,
    ← Finset.card_union_of_disjoint (P.disjoint_downstreamNeighbors_upstreamNeighbors n),
    P.downstreamNeighbors_union_upstreamNeighbors n, SimpleGraph.degree]

theorem upstreamNeighbors_eq_empty_of_mem_firstPart (P : SeqIndepPartition G) {n : V}
    (hn : n ∈ P.firstPart) : P.upstreamNeighbors n = ∅ := by
  have hn0 : (P.partIdx n).val = 0 := (P.mem_firstPart_iff_partIdx_val_eq_zero n).mp hn
  ext m
  simp only [mem_upstreamNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hlt
  change (P.partIdx m).val < (P.partIdx n).val at hlt
  omega

theorem upstreamDeg_eq_zero_of_mem_firstPart (P : SeqIndepPartition G) {n : V}
    (hn : n ∈ P.firstPart) : P.upstreamDeg n = 0 := by
  rw [upstreamDeg_def, P.upstreamNeighbors_eq_empty_of_mem_firstPart hn, Finset.card_empty]

theorem downstreamDeg_eq_degree_of_mem_firstPart (P : SeqIndepPartition G) {n : V}
    (hn : n ∈ P.firstPart) : P.downstreamDeg n = G.degree n := by
  have hsum := P.downstreamDeg_add_upstreamDeg_eq_degree n
  rw [P.upstreamDeg_eq_zero_of_mem_firstPart hn, add_zero] at hsum
  exact hsum

theorem downstreamNeighbors_eq_empty_of_mem_lastPart (P : SeqIndepPartition G) {n : V}
    (hn : n ∈ P.lastPart) : P.downstreamNeighbors n = ∅ := by
  have hnl : (P.partIdx n).val = P.numParts - 1 :=
    (P.mem_lastPart_iff_partIdx_val_eq_pred n).mp hn
  ext m
  simp only [mem_downstreamNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hlt
  change (P.partIdx n).val < (P.partIdx m).val at hlt
  have hm : (P.partIdx m).val < P.numParts := (P.partIdx m).isLt
  omega

theorem downstreamDeg_eq_zero_of_mem_lastPart (P : SeqIndepPartition G) {n : V}
    (hn : n ∈ P.lastPart) : P.downstreamDeg n = 0 := by
  rw [downstreamDeg_def, P.downstreamNeighbors_eq_empty_of_mem_lastPart hn, Finset.card_empty]

theorem upstreamDeg_eq_degree_of_mem_lastPart (P : SeqIndepPartition G) {n : V}
    (hn : n ∈ P.lastPart) : P.upstreamDeg n = G.degree n := by
  have hsum := P.downstreamDeg_add_upstreamDeg_eq_degree n
  rw [P.downstreamDeg_eq_zero_of_mem_lastPart hn, zero_add] at hsum
  exact hsum

/-- Every vertex outside the first part has at least one upstream neighbor, hence upstream degree
at least `1`. -/
theorem one_le_upstreamDeg_of_not_mem_firstPart (P : SeqIndepPartition G) {n : V}
    (hn : n ∉ P.firstPart) : 1 ≤ P.upstreamDeg n := by
  have : Nonempty V := ⟨n⟩
  have hpos : 0 < P.numParts := P.numParts_pos
  have hne0 : (P.partIdx n).val ≠ 0 :=
    mt (P.mem_firstPart_iff_partIdx_val_eq_zero n).mpr hn
  have hlt : (⟨0, hpos⟩ : Fin P.numParts) < P.partIdx n := by
    change 0 < (P.partIdx n).val
    omega
  obtain ⟨u, hu_mem, hadj⟩ := P.exists_adj_of_lt hlt n (P.mem_parts_partIdx n)
  have hu_up : u ∈ P.upstreamNeighbors n := by
    rw [P.mem_upstreamNeighbors_iff, P.partIdx_eq_of_mem hu_mem]
    exact ⟨hadj.symm, hlt⟩
  exact Finset.one_le_card.mpr ⟨u, hu_up⟩

/-- The set of upstream edges $\mathcal{U}_n \subseteq \mathcal{E}$ incident on vertex `n`,
connecting `n` to an upstream neighbor `m` in an earlier part. -/
noncomputable def upstreamEdges (P : SeqIndepPartition G) (n : V) : Finset (Sym2 V) :=
  (P.upstreamNeighbors n).image fun m ↦ s(m, n)

theorem upstreamEdges_def (P : SeqIndepPartition G) (n : V) :
    P.upstreamEdges n = (P.upstreamNeighbors n).image fun m ↦ s(m, n) := by
  rfl

@[simp]
theorem mem_upstreamEdges_iff (P : SeqIndepPartition G) {n : V} {e : Sym2 V} :
    e ∈ P.upstreamEdges n ↔ ∃ m ∈ P.upstreamNeighbors n, s(m, n) = e := by
  simp [upstreamEdges]

theorem upstreamEdges_subset_edgeFinset (P : SeqIndepPartition G) (n : V) :
    P.upstreamEdges n ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := P.mem_upstreamEdges_iff.mp he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (P.mem_upstreamNeighbors_iff.mp hm).1.symm

@[simp]
theorem card_upstreamEdges (P : SeqIndepPartition G) (n : V) :
    (P.upstreamEdges n).card = P.upstreamDeg n := by
  rw [upstreamEdges_def, upstreamDeg_def]
  refine Finset.card_image_of_injective _ fun m₁ m₂ h ↦ ?_
  rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pairwise_disjoint_upstreamEdges (P : SeqIndepPartition G) :
    Pairwise fun n₁ n₂ ↦ Disjoint (P.upstreamEdges n₁) (P.upstreamEdges n₂) := by
  intro n₁ n₂ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  obtain ⟨m₁, hm₁, rfl⟩ := P.mem_upstreamEdges_iff.mp he₁
  obtain ⟨m₂, hm₂, heq⟩ := P.mem_upstreamEdges_iff.mp he₂
  have hlt₁ := (P.mem_upstreamNeighbors_iff.mp hm₁).2
  have hlt₂ := (P.mem_upstreamNeighbors_iff.mp hm₂).2
  rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne rfl
  · exact lt_asymm hlt₁ hlt₂

theorem biUnion_upstreamEdges_eq_edgeFinset (P : SeqIndepPartition G) :
    Finset.univ.biUnion P.upstreamEdges = G.edgeFinset := by
  apply Finset.Subset.antisymm
  · exact Finset.biUnion_subset.mpr fun n _ ↦ P.upstreamEdges_subset_edgeFinset n
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := by simpa using he
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne (P.partIdx_ne_of_adj hadj) with hlt | hgt
      · refine ⟨v, Finset.mem_univ v, P.mem_upstreamEdges_iff.mpr ⟨u, ?_, rfl⟩⟩
        exact P.mem_upstreamNeighbors_iff.mpr ⟨hadj.symm, hlt⟩
      · refine ⟨u, Finset.mem_univ u, P.mem_upstreamEdges_iff.mpr ⟨v, ?_, Sym2.eq_swap⟩⟩
        exact P.mem_upstreamNeighbors_iff.mpr ⟨hadj, hgt⟩

/-- Every edge of `G` belongs to the upstream edge set of a unique vertex. -/
theorem existsUnique_mem_upstreamEdges_of_mem_edgeFinset (P : SeqIndepPartition G)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : ∃! n : V, e ∈ P.upstreamEdges n := by
  rw [← P.biUnion_upstreamEdges_eq_edgeFinset, Finset.mem_biUnion] at he
  obtain ⟨n, -, hn⟩ := he
  refine ⟨n, hn, fun n' hn' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwise_disjoint_upstreamEdges hne) hn' hn

/-- The sum of upstream degrees over all vertices equals the number of edges of `G`. -/
theorem sum_upstreamDeg_eq_card_edgeFinset (P : SeqIndepPartition G) :
    (∑ n : V, P.upstreamDeg n) = G.edgeFinset.card := by
  rw [← P.biUnion_upstreamEdges_eq_edgeFinset,
    Finset.card_biUnion (fun n₁ _ n₂ _ hne ↦ P.pairwise_disjoint_upstreamEdges hne)]
  simp [card_upstreamEdges]

/-- At every vertex, the upstream degree is at most the total number of edges of `G`. -/
theorem upstreamDeg_le_card_edgeFinset (P : SeqIndepPartition G) (n : V) :
    P.upstreamDeg n ≤ G.edgeFinset.card := by
  rw [← P.card_upstreamEdges n]
  exact Finset.card_le_card (P.upstreamEdges_subset_edgeFinset n)

/-- On any graph with at least one edge, every sequential independent-set partition has at least
two parts. -/
theorem two_le_numParts (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) :
    2 ≤ P.numParts := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := by simpa using he
    have hne : (P.partIdx u).val ≠ (P.partIdx v).val :=
      Fin.val_ne_of_ne (P.partIdx_ne_of_adj hadj)
    have hu : (P.partIdx u).val < P.numParts := (P.partIdx u).isLt
    have hv : (P.partIdx v).val < P.numParts := (P.partIdx v).isLt
    omega

/-- On any graph with at least one edge, the first independent set is a proper subset of `V`. -/
theorem card_firstPart_lt_card_verts (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) :
    P.firstPart.card < Fintype.card V := by
  have h2 : 2 ≤ P.numParts := P.two_le_numParts hE
  have h0 : 0 < P.numParts := by omega
  have h1 : 1 < P.numParts := by omega
  obtain ⟨v, hv⟩ := P.parts_nonempty ⟨1, h1⟩
  have hdisj : Disjoint (P.parts ⟨0, h0⟩) (P.parts ⟨1, h1⟩) :=
    P.pairwise_disjoint (fun h ↦ by simp at h)
  have hv_not_first : v ∉ P.firstPart := by
    rw [P.firstPart_of_pos h0]
    exact Finset.disjoint_right.mp hdisj hv
  rw [← Finset.card_univ]
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ hv_not_first (heq ▸ Finset.mem_univ v)⟩)

/-- Under the partition-monotone vertex enumeration `P.vertexOrderEquiv`, the `i`-th vertex has at
most `i` upstream neighbors. -/
theorem upstreamDeg_vertexOrderEquiv_le (P : SeqIndepPartition G) (i : Fin (Fintype.card V)) :
    P.upstreamDeg (P.vertexOrderEquiv i) ≤ i.val := by
  rw [upstreamDeg_def]
  let idxOf : V → ℕ := fun m ↦ (P.vertexOrderEquiv.symm m).val
  have hinj : Function.Injective idxOf :=
    Fin.val_injective.comp P.vertexOrderEquiv.symm.injective
  have hsub : (P.upstreamNeighbors (P.vertexOrderEquiv i)).image idxOf ⊆ Finset.range i.val := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    change P.vertexOrderEquiv.symm m < i
    by_contra hnot_lt
    have hij : i ≤ P.vertexOrderEquiv.symm m := le_of_not_gt hnot_lt
    have hle := P.partIdx_vertexOrderEquiv_le_of_le hij
    rw [Equiv.apply_symm_apply] at hle
    exact not_lt_of_ge hle (P.mem_upstreamNeighbors_iff.mp hm).2
  calc
    (P.upstreamNeighbors (P.vertexOrderEquiv i)).card
        = ((P.upstreamNeighbors (P.vertexOrderEquiv i)).image idxOf).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.range i.val).card := Finset.card_le_card hsub
    _ = i.val := Finset.card_range i.val

/-- Existence of a vertex enumeration `e : Fin (Fintype.card V) ≃ V` nondecreasing in `P.partIdx`
such that `e 0 ∈ P.firstPart` and `e (N - 1) ∈ P.lastPart` whenever `V` is nonempty, and
`P.upstreamDeg (e i) ≤ i.val` for every `i`. -/
theorem exists_vertexOrderEquiv (P : SeqIndepPartition G) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      (∀ i j, i ≤ j → P.partIdx (e i) ≤ P.partIdx (e j)) ∧
      (∀ h : 0 < Fintype.card V,
        e ⟨0, h⟩ ∈ P.firstPart ∧
        e ⟨Fintype.card V - 1, Nat.sub_lt h zero_lt_one⟩ ∈ P.lastPart) ∧
      (∀ i : Fin (Fintype.card V), P.upstreamDeg (e i) ≤ i.val) := by
  refine ⟨P.vertexOrderEquiv, fun i j hij ↦ P.partIdx_vertexOrderEquiv_le_of_le hij, ?_,
    P.upstreamDeg_vertexOrderEquiv_le⟩
  intro h
  have : Nonempty V := Fintype.card_pos_iff.mp h
  exact ⟨P.vertexOrderEquiv_zero_mem_firstPart, P.vertexOrderEquiv_last_mem_lastPart⟩

end DecidableAdj

end OrderingAndDegrees

end SeqIndepPartition

end Papers.arxiv_2607_21014
