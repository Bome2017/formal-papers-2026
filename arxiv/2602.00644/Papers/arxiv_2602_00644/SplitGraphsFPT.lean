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

import Mathlib.Tactic.Linarith

/-!
# Section 7.2: Theorem 14 — FPT Algorithm for `T_{h+1}`-Free Edge Deletion on Split Graphs

This module formalizes Theorem 14 of Gaikwad, Maity, and Leeja R (`arXiv:2602.00644`):
given a split graph `G` with split partition `(K, I)` (clique `K`, independent set `I`) and
solution-size parameter `k`:

1. **Case 1 (`k + 1 < K.card`)**:
   - Deleting at most `k` edges cannot disconnect `K` (`split_clique_stays_connected`).
   - If `h < K.card`, `(G, k, h)` is a no-instance (`split_case1_no_of_lt`).
   - If `K.card ≤ h`, `(G, k, h)` is a yes-instance if and only if selecting any greedy top-`r`
     subset `S₀ ⊆ I` (`r = min I.card (h - K.card)`) by degree into `K` leaves at most `k` edges
     between `I \ S₀` and `K` (`split_case1_iff_subset`, `split_case1_greedy_iff`).
2. **Case 2 (`K.card ≤ k + 1`)**:
   - `K` is a vertex cover of `G` (`split_clique_isVertexCover`) of size at most `k + 1`.
   - `HasTFreeEdgeDeletion G k h` is characterized by a partition `(c, a)` of `K` and `I`
     (`theorem14_split_case2_characterization`), where the number of colorings of `K` is bounded
     by `(k + 1) ^ (k + 1)` (`theorem14_split_case2_coloring_card_le`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2602_00644

section SplitFPTGeneral

variable {V : Type*}

/-- **Theorem 14 (Case 1, connectivity of the clique)**: If `K` is a clique in `G` with
`k + 1 < K.card`, then deleting at most `k` edges cannot disconnect `K`. -/
theorem split_clique_stays_connected (G : SimpleGraph V) (K : Finset V) (k : ℕ)
    (hK : G.IsClique (K : Set V)) (hk : k + 1 < K.card)
    (F : Finset (Sym2 V)) (hFcard : F.card ≤ k) :
    ∀ u ∈ K, ∀ v ∈ K, (G.deleteEdges (F : Set (Sym2 V))).Reachable u v := by
  classical
  intro u hu v hv
  by_contra hnot
  let G' := G.deleteEdges (F : Set (Sym2 V))
  let A : Finset V := K.filter fun w ↦ G'.Reachable u w
  let B : Finset V := K \ A
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl u⟩
  have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hv, fun hm ↦ hnot (Finset.mem_filter.mp hm).2⟩
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, huA⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hvB⟩
  have hAB_sum : A.card + B.card = K.card := by
    have hsub : A ⊆ K := Finset.filter_subset _ K
    have := Finset.card_sdiff_add_card_eq_card hsub
    dsimp only [B]
    omega
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
  have hprod_le : A.card * B.card ≤ F.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p : V × V ↦ s(p.1, p.2)) ?_ ?_
    · intro ⟨a, b⟩ hp
      obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hp
      have haK : a ∈ K := (Finset.mem_filter.mp haA).1
      have hbK : b ∈ K := (Finset.mem_sdiff.mp hbB).1
      have hab_ne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB_disj haA (h ▸ hbB)
      have hadj : G.Adj a b := hK haK hbK hab_ne
      refine Finset.mem_coe.mpr ?_
      by_contra hnotF
      have hr : G'.Reachable a b := SimpleGraph.Adj.reachable
        (G.deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩)
      exact (Finset.mem_sdiff.mp hbB).2 (Finset.mem_filter.mpr
        ⟨hbK, (Finset.mem_filter.mp haA).2.trans hr⟩)
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      obtain ⟨ha1, _⟩ := Finset.mem_product.mp h1
      obtain ⟨_, hb2⟩ := Finset.mem_product.mp h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (Finset.disjoint_left.mp hAB_disj ha1 hb2).elim
  have hmul_ge : A.card + B.card - 1 ≤ A.card * B.card := by
    cases hA : A.card with
    | zero => omega
    | succ a =>
      cases hB : B.card with
      | zero => omega
      | succ b => nlinarith
  omega

/-- Degree of a vertex `v` into the clique `K`. -/
noncomputable def degInto (G : SimpleGraph V) (K : Finset V) (v : V) : ℕ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  (K.filter fun u ↦ G.Adj v u).card

/-- A subset `S₀ ⊆ I` is a *greedy top-`r` subset* with respect to a weight function `w : V → ℕ` if
`S₀.card = r` and every element of `S₀` has weight at least every element of `I \ S₀`. -/
def IsGreedyTopSubset (I : Finset V) (w : V → ℕ) (r : ℕ) (S₀ : Finset V) : Prop :=
  let _ := Classical.decEq V
  S₀ ⊆ I ∧ S₀.card = r ∧ ∀ u ∈ S₀, ∀ v ∈ I \ S₀, w v ≤ w u

/-- Every finite set `I` of cardinality `≥ r` admits a greedy top-`r` subset with respect to any
weight function `w : V → ℕ`. -/
theorem exists_isGreedyTopSubset (I : Finset V) (w : V → ℕ) :
    ∀ r ≤ I.card, ∃ S₀, IsGreedyTopSubset I w r S₀ := by
  classical
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, fun _ hu ↦ by simp at hu⟩
  | succ r ih =>
    intro hr
    obtain ⟨S, hSI, hScard, hSgreed⟩ := ih (by omega)
    have hrem_ne : (I \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff]
      have : (S ∩ I).card = S.card := by rw [Finset.inter_eq_left.mpr hSI]
      omega
    obtain ⟨x, hxrem, hxmax⟩ := Finset.exists_max_image (I \ S) w hrem_ne
    have hxI : x ∈ I := (Finset.mem_sdiff.mp hxrem).1
    have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hxrem).2
    refine ⟨insert x S, Finset.insert_subset_iff.mpr ⟨hxI, hSI⟩,
      by rw [Finset.card_insert_of_notMem hxnotS, hScard], ?_⟩
    intro u hu v hv
    have hvrem : v ∈ I \ S := by
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, fun h ↦ ?_⟩
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact hxmax v hvrem
    · exact hSgreed u huS v hvrem

/-- Exchange optimality of a greedy top-`r` subset: any `S ⊆ I` of size `≤ r` has total weight
at most that of any greedy top-`r` subset `S₀`. -/
theorem sum_le_of_isGreedyTopSubset {I S₀ S : Finset V} {w : V → ℕ} {r : ℕ}
    (hgreed : IsGreedyTopSubset I w r S₀) (hSI : S ⊆ I) (hScard : S.card ≤ r) :
    ∑ v ∈ S, w v ≤ ∑ v ∈ S₀, w v := by
  classical
  rcases hgreed with ⟨_, hS₀card, htop⟩
  have h1 : ∑ v ∈ S, w v = ∑ v ∈ S \ S₀, w v + ∑ v ∈ S ∩ S₀, w v := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S S₀), Finset.sdiff_union_inter]
  have h2 : ∑ v ∈ S₀, w v = ∑ v ∈ S₀ \ S, w v + ∑ v ∈ S ∩ S₀, w v := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S₀ S),
      Finset.sdiff_union_inter]
  rw [h1, h2]
  refine Nat.add_le_add_right ?_ _
  by_cases hne : (S \ S₀).Nonempty
  · have hcard_le : (S \ S₀).card ≤ (S₀ \ S).card := by
      have hs1 := Finset.card_sdiff_add_card_inter S S₀
      have hs2 := Finset.card_sdiff_add_card_inter S₀ S
      rw [Finset.inter_comm] at hs2
      omega
    obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image (S \ S₀) w hne
    have hm_in_rem : m ∈ I \ S₀ :=
      Finset.mem_sdiff.mpr ⟨hSI (Finset.mem_sdiff.mp hm).1, (Finset.mem_sdiff.mp hm).2⟩
    have hleft : ∑ v ∈ S \ S₀, w v ≤ (S \ S₀).card * w m := by
      calc
        ∑ v ∈ S \ S₀, w v ≤ ∑ _v ∈ S \ S₀, w m := Finset.sum_le_sum fun v hv ↦ hmmax v hv
        _ = (S \ S₀).card * w m := by rw [Finset.sum_const, smul_eq_mul]
    have hright : (S₀ \ S).card * w m ≤ ∑ v ∈ S₀ \ S, w v := by
      calc
        (S₀ \ S).card * w m = ∑ _v ∈ S₀ \ S, w m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ S₀ \ S, w v :=
          Finset.sum_le_sum fun u hu ↦ htop u (Finset.mem_sdiff.mp hu).1 m hm_in_rem
    exact hleft.trans ((Nat.mul_le_mul_right (w m) hcard_le).trans hright)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le _

/-- **Theorem 14 (Case 2, vertex cover)**: In any split partition `(K, I)` of `G`, the clique `K`
is a vertex cover of `G`. -/
theorem split_clique_isVertexCover (G : SimpleGraph V) (K I : Finset V)
    (hsplit : G.IsSplitPartition (K : Set V) (I : Set V)) :
    ∀ u v : V, G.Adj u v → u ∈ K ∨ v ∈ K := by
  intro u v hadj
  rcases hsplit.mem_or_mem u with hu | hu
  · exact Or.inl hu
  · rcases hsplit.mem_or_mem v with hv | hv
    · exact Or.inr hv
    · exact (hsplit.isIndepSet hu hv hadj.ne hadj).elim

/-- **Theorem 14 (Case 2, partition count bound)**: When `K.card ≤ k + 1`, the number of colorings
`K → Fin K.card` is at most `(k + 1) ^ (k + 1)`. -/
theorem theorem14_split_case2_coloring_card_le (K : Finset V) (k : ℕ) (hk : K.card ≤ k + 1) :
    Nat.card ({u // u ∈ K} → Fin K.card) ≤ (k + 1) ^ (k + 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  calc
    K.card ^ K.card ≤ (k + 1) ^ K.card := Nat.pow_le_pow_left hk K.card
    _ ≤ (k + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) hk

end SplitFPTGeneral

section SplitFPTFinite

variable {V : Type*} [Finite V]

/-- **Theorem 14 (Case 1, immediate rejection)**: If `k + 1 < K.card` and `h < K.card`, then
`(G, k, h)` is a no-instance. -/
theorem split_case1_no_of_lt (G : SimpleGraph V) (K : Finset V) (k h : ℕ)
    (hK : G.IsClique (K : Set V)) (hk : k + 1 < K.card) (hh : h < K.card) :
    ¬ HasTFreeEdgeDeletion G k h := by
  cases nonempty_fintype V
  classical
  rintro ⟨F, ⟨_, hFbnd⟩, hFcard⟩
  rw [hasBoundedComponents_iff_card_filter] at hFbnd
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have hsub : K ⊆ Finset.univ.filter fun w ↦ (G.deleteEdges (F : Set (Sym2 V))).Reachable u w :=
    fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, split_clique_stays_connected G K k hK hk F hFcard u hu v hv⟩
  have := (Finset.card_le_card hsub).trans (hFbnd u)
  omega

/-- **Theorem 14 (Case 1, subset characterization)**: For a split graph `G` with split partition
`(K, I)` satisfying `k + 1 < K.card` and `K.card ≤ h`, `(G, k, h)` is a yes-instance if and only if
some subset `S ⊆ I` of size `≤ h - K.card` has total cut weight `∑_{v ∈ I \ S} deg_K(v) ≤ k`. -/
theorem split_case1_iff_subset [DecidableEq V] (G : SimpleGraph V) (K I : Finset V) (k h : ℕ)
    (hsplit : G.IsSplitPartition (K : Set V) (I : Set V))
    (hk : k + 1 < K.card) (hh : K.card ≤ h) :
    HasTFreeEdgeDeletion G k h ↔
      ∃ S ⊆ I, S.card ≤ h - K.card ∧ (∑ v ∈ I \ S, degInto G K v) ≤ k := by
  cases nonempty_fintype V
  classical
  have hdisj : Disjoint K I := Finset.disjoint_coe.mp hsplit.disjoint
  have hcov : ∀ v : V, v ∈ K ∨ v ∈ I := fun v ↦ hsplit.mem_or_mem v
  constructor
  · rintro ⟨F, ⟨_, hFbnd⟩, hFcard⟩
    rw [hasBoundedComponents_iff_card_filter] at hFbnd
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    let G' := G.deleteEdges (F : Set (Sym2 V))
    let C : Finset V := Finset.univ.filter fun w ↦ G'.Reachable u₀ w
    let S : Finset V := I.filter fun v ↦ G'.Reachable u₀ v
    have hKC : K ⊆ C := fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      split_clique_stays_connected G K k hsplit.isClique hk F hFcard u₀ hu₀ u hu⟩
    have hSC : S ⊆ C := fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
    have hKS_disj : Disjoint K S := hdisj.mono_right (Finset.filter_subset _ _)
    have hScard : S.card ≤ h - K.card := by
      have h1 := Finset.card_le_card (Finset.union_subset hKC hSC)
      rw [Finset.card_union_of_disjoint hKS_disj] at h1
      have h2 : C.card ≤ h := hFbnd u₀
      omega
    refine ⟨S, Finset.filter_subset _ _, hScard, ?_⟩
    let pairs := (I \ S).sigma fun v ↦ K.filter fun u ↦ G.Adj v u
    have hpairs_card : pairs.card = ∑ v ∈ I \ S, degInto G K v := by
      rw [Finset.card_sigma]; rfl
    rw [← hpairs_card]
    refine (Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_).trans hFcard
    · intro ⟨v, u⟩ hp
      obtain ⟨hv, hu⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hvI, hvnotS⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨huK, hadj⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_coe.mpr ?_
      by_contra hnotF
      have hr : G'.Reachable u v := SimpleGraph.Adj.reachable
        (G.deleteEdges_adj.mpr ⟨hadj.symm, fun hm ↦
          hnotF (by dsimp only; rw [Sym2.eq_swap]; exact Finset.mem_coe.mp hm)⟩)
      exact hvnotS (Finset.mem_filter.mpr ⟨hvI, (Finset.mem_filter.mp (hKC huK)).2.trans hr⟩)
    · intro ⟨v₁, u₁⟩ h1 ⟨v₂, u₂⟩ h2 heq
      have hu1 : u₁ ∈ K := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1
      have hv2 : v₂ ∈ I := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h2).1).1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (Finset.disjoint_left.mp hdisj hu1 hv2).elim
  · rintro ⟨S, _, hScard, hcut⟩
    let pairs := (I \ S).sigma fun v ↦ K.filter fun u ↦ G.Adj v u
    let F : Finset (Sym2 V) := pairs.image fun p ↦ s(p.1, p.2)
    have hFsub : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      obtain ⟨⟨v, u⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact G.mem_edgeSet.mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hFcard : F.card ≤ k := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_sigma]
      exact hcut
    refine ⟨F, ⟨hFsub, ?_⟩, hFcard⟩
    rw [hasBoundedComponents_iff_card_filter]
    intro x
    let G' := G.deleteEdges (F : Set (Sym2 V))
    have hno_cross : ∀ v ∈ I \ S, ∀ w, ¬ G'.Adj v w := by
      intro v hv w hadj
      obtain ⟨hadjG, hnotF⟩ := G.deleteEdges_adj.mp hadj
      have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
      rcases hcov w with hwK | hwI
      · apply hnotF
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨v, w⟩, Finset.mem_sigma.mpr ⟨hv, Finset.mem_filter.mpr ⟨hwK, hadjG⟩⟩, rfl⟩)
      · exact hsplit.isIndepSet hvI hwI hadjG.ne hadjG
    by_cases hx : x ∈ I \ S
    · have hsub : (Finset.univ.filter fun w ↦ G'.Reachable x w) ⊆ {x} := by
        intro w hw
        obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
        cases p with
        | nil => exact Finset.mem_singleton_self x
        | cons hadj _ => exact (hno_cross x hx _ hadj).elim
      calc
        (Finset.univ.filter fun w ↦ G'.Reachable x w).card ≤ ({x} : Finset V).card :=
          Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton x
        _ ≤ h := by omega
    · have hwalk_KS : ∀ {a c : V}, G'.Walk a c → a ∈ K ∪ S → c ∈ K ∪ S := by
        intro a c p
        induction p with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro _
          apply ih
          by_contra hbnot
          have hbrem : b ∈ I \ S := by
            rcases hcov b with hbK | hbI
            · exact (hbnot (Finset.mem_union_left _ hbK)).elim
            · exact Finset.mem_sdiff.mpr ⟨hbI, fun h ↦ hbnot (Finset.mem_union_right _ h)⟩
          exact hno_cross b hbrem a hab.symm
      have hxKS : x ∈ K ∪ S := by
        rcases hcov x with hxK | hxI
        · exact Finset.mem_union_left _ hxK
        · exact Finset.mem_union_right _
            (by_contra fun hnot ↦ hx (Finset.mem_sdiff.mpr ⟨hxI, hnot⟩))
      have hsub : (Finset.univ.filter fun w ↦ G'.Reachable x w) ⊆ K ∪ S := fun w hw ↦ by
        obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
        exact hwalk_KS p hxKS
      calc
        (Finset.univ.filter fun w ↦ G'.Reachable x w).card ≤ (K ∪ S).card :=
          Finset.card_le_card hsub
        _ ≤ K.card + S.card := Finset.card_union_le _ _
        _ ≤ h := by omega

/-- **Theorem 14 (Case 1, exact greedy optimality)**: For a split graph `G` with split partition
`(K, I)` satisfying `k + 1 < K.card` and `K.card ≤ h`, let `S₀ ⊆ I` be any greedy top-`r` subset
with `r = min I.card (h - K.card)` ordered by `degInto G K`. Then `(G, k, h)` is a yes-instance if
and only if `∑_{v ∈ I \ S₀} degInto G K v ≤ k`. -/
theorem split_case1_greedy_iff [DecidableEq V] (G : SimpleGraph V) (K I S₀ : Finset V) (k h : ℕ)
    (hsplit : G.IsSplitPartition (K : Set V) (I : Set V))
    (hk : k + 1 < K.card) (hh : K.card ≤ h)
    (hgreed : IsGreedyTopSubset I (degInto G K) (min I.card (h - K.card)) S₀) :
    HasTFreeEdgeDeletion G k h ↔ (∑ v ∈ I \ S₀, degInto G K v) ≤ k := by
  classical
  rw [split_case1_iff_subset G K I k h hsplit hk hh]
  constructor
  · rintro ⟨S, hSI, hScard, hcut⟩
    have hS_le_r : S.card ≤ min I.card (h - K.card) :=
      le_min (Finset.card_le_card hSI) hScard
    have hsum_le := sum_le_of_isGreedyTopSubset hgreed hSI hS_le_r
    have htot1 : ∑ v ∈ I \ S, degInto G K v + ∑ v ∈ S, degInto G K v =
        ∑ v ∈ I, degInto G K v := Finset.sum_sdiff hSI
    have htot2 : ∑ v ∈ I \ S₀, degInto G K v + ∑ v ∈ S₀, degInto G K v =
        ∑ v ∈ I, degInto G K v := Finset.sum_sdiff hgreed.1
    omega
  · intro hcut
    exact ⟨S₀, hgreed.1, hgreed.2.1.le.trans (min_le_right _ _), hcut⟩

end SplitFPTFinite

section SplitFPTCase2

variable {V : Type*} [Fintype V]

/-- Predicate characterizing edges cut by a split-graph vertex-cover partition `(c, a)`. -/
def splitPartitionCrosses (K I : Finset V)
    (c : {u // u ∈ K} → Fin K.card) (a : {v // v ∈ I} → Option (Fin K.card))
    (e : Sym2 V) : Prop :=
  let _ := Classical.decEq V
  Sym2.lift ⟨fun u v ↦
    if hu : u ∈ K then
      if hv : v ∈ K then c ⟨u, hu⟩ ≠ c ⟨v, hv⟩
      else if hvI : v ∈ I then a ⟨v, hvI⟩ ≠ some (c ⟨u, hu⟩) else False
    else if huI : u ∈ I then
      if hv : v ∈ K then a ⟨u, huI⟩ ≠ some (c ⟨v, hv⟩) else False
    else False,
    fun u v ↦ by
      by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;>
        by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I <;>
        simp [hu, hv, huI, hvI, ne_comm]⟩ e

/-- Set of edges cut by a split-graph vertex-cover partition `(c, a)`. -/
noncomputable def splitPartitionEdges (G : SimpleGraph V) (K I : Finset V)
    (c : {u // u ∈ K} → Fin K.card) (a : {v // v ∈ I} → Option (Fin K.card)) : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidablePred (splitPartitionCrosses K I c a) := Classical.decPred _
  G.edgeFinset.filter (splitPartitionCrosses K I c a)

/-- Cost of a split-graph vertex-cover partition `(c, a)` where `c : K → Fin K.card` partitions
the clique `K` and `a : I → Option (Fin K.card)` either isolates an independent vertex (`none`) or
attaches it to one part of `K` (`some p`). -/
noncomputable def splitPartitionCost (G : SimpleGraph V) (K I : Finset V)
    (c : {u // u ∈ K} → Fin K.card) (a : {v // v ∈ I} → Option (Fin K.card)) : ℕ :=
  (splitPartitionEdges G K I c a).card

/-- Feasibility of a split-graph vertex-cover partition `(c, a)`: every part `p : Fin K.card` has
total size (clique vertices colored `p` plus independent vertices assigned `some p`) at most `h`,
and the total cut cost is at most `k`. -/
def SplitPartitionFeasible (G : SimpleGraph V) (K I : Finset V) (k h : ℕ)
    (c : {u // u ∈ K} → Fin K.card) (a : {v // v ∈ I} → Option (Fin K.card)) : Prop :=
  (1 ≤ h ∨ I = ∅) ∧
  (∀ p : Fin K.card,
    (Finset.univ.filter fun u : {u // u ∈ K} ↦ c u = p).card +
      (Finset.univ.filter fun v : {v // v ∈ I} ↦ a v = some p).card ≤ h) ∧
  splitPartitionCost G K I c a ≤ k

/-- **Theorem 14 (Case 2, exact vertex-cover partition characterization)**: For any split graph `G`
with split partition `(K, I)` and `1 ≤ h`, `HasTFreeEdgeDeletion G k h` holds if and only if there
exists a feasible partition `(c, a)` of `K` and `I`. -/
theorem theorem14_split_case2_characterization (G : SimpleGraph V) (K I : Finset V) (k h : ℕ)
    (hsplit : G.IsSplitPartition (K : Set V) (I : Set V)) (hh : 1 ≤ h) :
    HasTFreeEdgeDeletion G k h ↔
      ∃ (c : {u // u ∈ K} → Fin K.card) (a : {v // v ∈ I} → Option (Fin K.card)),
        SplitPartitionFeasible G K I k h c a := by
  classical
  have hdisj : Disjoint K I := Finset.disjoint_coe.mp hsplit.disjoint
  have hcov : ∀ v : V, v ∈ K ∨ v ∈ I := fun v ↦ hsplit.mem_or_mem v
  constructor
  · rintro ⟨F, ⟨_, hFbnd⟩, hFcard⟩
    rw [hasBoundedComponents_iff_card_filter] at hFbnd
    let G' := G.deleteEdges (F : Set (Sym2 V))
    let comps : Finset (Finset V) :=
      K.image fun u ↦ Finset.univ.filter fun w ↦ G'.Reachable u w
    have hcomps_le : comps.card ≤ K.card := Finset.card_image_le
    let eComp : Fin comps.card ≃ {C // C ∈ comps} := (Finset.equivFinOfCardEq rfl).symm
    let idxOf : {C // C ∈ comps} → Fin K.card :=
      fun C ↦ ⟨(eComp.symm C).val, (eComp.symm C).isLt.trans_le hcomps_le⟩
    have hidx_inj : Function.Injective idxOf := fun C₁ C₂ heq ↦ by
      have hval : (idxOf C₁).val = (idxOf C₂).val := congrArg Fin.val heq
      dsimp only [idxOf] at hval
      exact eComp.symm.injective (Fin.ext hval)
    let compOf (u : V) : Finset V := Finset.univ.filter fun w ↦ G'.Reachable u w
    have hcomp_eq : ∀ u w, G'.Reachable u w → compOf u = compOf w := fun u w hr ↦ by
      ext z
      simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hr.symm.trans h, fun h ↦ hr.trans h⟩
    let c : {u // u ∈ K} → Fin K.card :=
      fun u ↦ idxOf ⟨compOf u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩
    let a : {v // v ∈ I} → Option (Fin K.card) := fun v ↦
      if hv : compOf v.1 ∈ comps then some (idxOf ⟨compOf v.1, hv⟩) else none
    refine ⟨c, a, Or.inl hh, ?_, ?_⟩
    · intro p
      by_cases hp : ∃ C : {C // C ∈ comps}, idxOf C = p
      · obtain ⟨⟨C, hC⟩, rfl⟩ := hp
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hC
        let K_p := (Finset.univ.filter fun u : {u // u ∈ K} ↦ c u = idxOf ⟨compOf u₀, hC⟩).image
          Subtype.val
        let I_p :=
          (Finset.univ.filter fun v : {v // v ∈ I} ↦ a v = some (idxOf ⟨compOf u₀, hC⟩)).image
            Subtype.val
        have hKp_card : K_p.card =
            (Finset.univ.filter fun u : {u // u ∈ K} ↦ c u = idxOf ⟨compOf u₀, hC⟩).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hIp_card : I_p.card =
            (Finset.univ.filter fun v : {v // v ∈ I} ↦ a v = some (idxOf ⟨compOf u₀, hC⟩)).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        have hKp_sub : K_p ⊆ compOf u₀ := by
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          have hceq := hidx_inj (Finset.mem_filter.mp hu).2
          have hcomp : compOf u.1 = compOf u₀ := congrArg Subtype.val hceq
          rw [← hcomp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
        have hIp_sub : I_p ⊆ compOf u₀ := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          have hav := (Finset.mem_filter.mp hv).2
          dsimp only [a] at hav
          split_ifs at hav with hv'
          have hceq := hidx_inj (Option.some.inj hav)
          have hcomp : compOf v.1 = compOf u₀ := congrArg Subtype.val hceq
          rw [← hcomp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
        have hKI_disj : Disjoint K_p I_p := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hx2
          exact Finset.disjoint_left.mp hdisj u.2 (hveq ▸ v.2)
        have hle := Finset.card_le_card (Finset.union_subset hKp_sub hIp_sub)
        rw [Finset.card_union_of_disjoint hKI_disj, hKp_card, hIp_card] at hle
        exact hle.trans (hFbnd u₀)
      · have hK0 : (Finset.univ.filter fun u : {u // u ∈ K} ↦ c u = p) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          exact hp ⟨⟨compOf u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩, (Finset.mem_filter.mp hu).2⟩
        have hI0 : (Finset.univ.filter fun v : {v // v ∈ I} ↦ a v = some p) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have hav := (Finset.mem_filter.mp hv).2
          dsimp only [a] at hav
          split_ifs at hav with hv'
          exact hp ⟨⟨compOf v.1, hv'⟩, Option.some.inj hav⟩
        have hc1 : (Finset.univ.filter fun u : {u // u ∈ K} ↦ c u = p).card = 0 :=
          Finset.card_eq_zero.mpr hK0
        have hc2 : (Finset.univ.filter fun v : {v // v ∈ I} ↦ a v = some p).card = 0 :=
          Finset.card_eq_zero.mpr hI0
        omega
    · unfold splitPartitionCost splitPartitionEdges
      refine (Finset.card_le_card ?_).trans hFcard
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hcross⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp heG
        by_contra hnotF
        have hr : G'.Reachable u v := SimpleGraph.Adj.reachable
          (G.deleteEdges_adj.mpr ⟨hadj, fun hm ↦ hnotF (Finset.mem_coe.mp hm)⟩)
        have hceq : compOf u = compOf v := hcomp_eq u v hr
        unfold splitPartitionCrosses at hcross
        simp only [Sym2.lift_mk] at hcross
        by_cases hu : u ∈ K
        · by_cases hv : v ∈ K
          · simp only [hu, hv, ↓reduceDIte] at hcross
            apply hcross
            dsimp only [c]
            exact congrArg idxOf (Subtype.ext hceq)
          · have hvI : v ∈ I := (hcov v).resolve_left hv
            simp only [hu, hv, hvI, ↓reduceDIte] at hcross
            apply hcross
            have hvcomp : compOf v ∈ comps := hceq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
            dsimp only [a, c]
            simp only [hvcomp, ↓reduceDIte]
            exact congrArg (fun x ↦ some (idxOf x)) (Subtype.ext hceq.symm)
        · have huI : u ∈ I := (hcov u).resolve_left hu
          by_cases hv : v ∈ K
          · simp only [hu, huI, hv, ↓reduceDIte] at hcross
            apply hcross
            have hucomp : compOf u ∈ comps := hceq.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
            dsimp only [a, c]
            simp only [hucomp, ↓reduceDIte]
            exact congrArg (fun x ↦ some (idxOf x)) (Subtype.ext hceq)
          · simp only [hu, huI, hv, ↓reduceDIte] at hcross
  · rintro ⟨c, a, _, hsz, hcost⟩
    let F : Finset (Sym2 V) := splitPartitionEdges G K I c a
    have hmemF : ∀ e, e ∈ F ↔ e ∈ G.edgeSet ∧ splitPartitionCrosses K I c a e := fun e ↦ by
      simp [F, splitPartitionEdges, G.mem_edgeFinset]
    have hFsub : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
      ((hmemF e).mp (Finset.mem_coe.mp he)).1
    refine ⟨F, ⟨hFsub, ?_⟩, hcost⟩
    rw [hasBoundedComponents_iff_card_filter]
    let G' := G.deleteEdges (F : Set (Sym2 V))
    let label : V → Option (Fin K.card) := fun x ↦
      if hx : x ∈ K then some (c ⟨x, hx⟩)
      else if hxI : x ∈ I then a ⟨x, hxI⟩
      else none
    have hadj_label : ∀ u v, G'.Adj u v →
        ∃ p : Fin K.card, label u = some p ∧ label v = some p := by
      intro u v hab
      obtain ⟨hadj, hnotF'⟩ := G.deleteEdges_adj.mp hab
      have hnotF : s(u, v) ∉ F := fun hm ↦ hnotF' (Finset.mem_coe.mpr hm)
      have hnotCross : ¬ (
          if hu : u ∈ K then
            if hv : v ∈ K then c ⟨u, hu⟩ ≠ c ⟨v, hv⟩
            else if hvI : v ∈ I then a ⟨v, hvI⟩ ≠ some (c ⟨u, hu⟩) else False
          else if huI : u ∈ I then
            if hv : v ∈ K then a ⟨u, huI⟩ ≠ some (c ⟨v, hv⟩) else False
          else False) := fun hc ↦
        hnotF ((hmemF _).mpr ⟨G.mem_edgeSet.mpr hadj, by
          unfold splitPartitionCrosses; simpa using hc⟩)
      by_cases hu : u ∈ K
      · by_cases hv : v ∈ K
        · simp only [hu, hv, ↓reduceDIte, not_not] at hnotCross
          exact ⟨c ⟨u, hu⟩, by simp [label, hu], by simp [label, hv, hnotCross]⟩
        · have hvI : v ∈ I := (hcov v).resolve_left hv
          simp only [hu, hv, hvI, ↓reduceDIte, not_not] at hnotCross
          exact ⟨c ⟨u, hu⟩, by simp [label, hu], by simp [label, hv, hvI, hnotCross]⟩
      · have huI : u ∈ I := (hcov u).resolve_left hu
        have hv : v ∈ K := (split_clique_isVertexCover G K I hsplit u v hadj).resolve_left hu
        simp only [hu, huI, hv, ↓reduceDIte, not_not] at hnotCross
        exact ⟨c ⟨v, hv⟩, by simp [label, hu, huI, hnotCross], by simp [label, hv]⟩
    intro x
    cases hlab : label x with
    | none =>
      have hsub : (Finset.univ.filter fun w ↦ G'.Reachable x w) ⊆ {x} := by
        intro w hw
        obtain ⟨p⟩ := (Finset.mem_filter.mp hw).2
        cases p with
        | nil => exact Finset.mem_singleton_self x
        | cons hab _ =>
          obtain ⟨p, hp, _⟩ := hadj_label _ _ hab
          rw [hlab] at hp; cases hp
      exact ((Finset.card_le_card hsub).trans (by simp)).trans hh
    | some p =>
      have hwalk_eq : ∀ {u w : V}, G'.Walk u w → label u = some p → label w = some p := by
        intro u w walk
        induction walk with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro ha
          obtain ⟨q, hqa, hqb⟩ := hadj_label a b hab
          have hqp : q = p := Option.some.inj (hqa.symm.trans ha)
          exact ih (hqb.trans (congrArg some hqp))
      let K_p := (Finset.univ.filter fun u : {u // u ∈ K} ↦ c u = p).image Subtype.val
      let I_p := (Finset.univ.filter fun v : {v // v ∈ I} ↦ a v = some p).image Subtype.val
      have hsub : (Finset.univ.filter fun w ↦ G'.Reachable x w) ⊆ K_p ∪ I_p := by
        intro w hw
        obtain ⟨walk⟩ := (Finset.mem_filter.mp hw).2
        have hlw : label w = some p := hwalk_eq walk hlab
        by_cases hwK : w ∈ K
        · simp only [label, hwK, ↓reduceDIte, Option.some.injEq] at hlw
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨w, hwK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlw⟩, rfl⟩)
        · have hwI : w ∈ I := (hcov w).resolve_left hwK
          simp only [label, hwK, hwI, ↓reduceDIte] at hlw
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨w, hwI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlw⟩, rfl⟩)
      calc
        (Finset.univ.filter fun w ↦ G'.Reachable x w).card ≤ (K_p ∪ I_p).card :=
          Finset.card_le_card hsub
        _ ≤ K_p.card + I_p.card := Finset.card_union_le _ _
        _ ≤ (Finset.univ.filter fun u : {u // u ∈ K} ↦ c u = p).card +
            (Finset.univ.filter fun v : {v // v ∈ I} ↦ a v = some p).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ h := hsz p

end SplitFPTCase2

end Papers.arxiv_2602_00644
