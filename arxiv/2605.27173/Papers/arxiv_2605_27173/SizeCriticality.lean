module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SeparatedPartition
public import PaperLib.Combinatorics.GraphFactor.FactorCriticality
public import Papers.arxiv_2605_27173.ExtremalEdgeBounds
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size Sufficient Condition for Fractional $k$-Factor-Critical Graphs (Theorem 1.3)

This module formalizes Section 3 and Theorem 1.3 of Zhong and Lu
(`arXiv:2605.27173`):

- `add_one_le_minDegree_of_isVertexConnected`: a `(k + 1)`-vertex-connected finite simple graph has
  at least `k + 2` vertices and minimum degree `δ(G) ≥ k + 1`.
- `exists_separatedPartition_of_not_isKFactorCritical`: shared structural reduction for
  `(k + 1)`-connected fractional `k`-factor-critical graphs that fail to be `k`-factor-critical,
  producing a separator `S` (`|S| = s ≥ k + 1`) and an antitone `(s - k + 2)`-part separated
  complement partition `P` with `(P 1).card ≥ 3` and `(P i).card ≥ δ(G) + 1 - s`.
- `card_edgeFinset_joinCliqueWithTriangle_le_extremalCriticalGraph_of_gt` (Case 1, `s ≥ δ + 1`) and
  `card_edgeFinset_caseThree_lt_extremalCriticalGraph` (Case 3, `k + 2 ≤ s ≤ δ - 1` via the
  cubic polynomial `f(x)` on `[k + 2, δ - 1]`).
- `isKFactorCritical_or_iso_extremalCriticalGraph_of_card_edgeFinset_ge` (**Theorem 1.3**):
  if `G` is `(k + 1)`-connected, fractional `k`-factor-critical, `n ≡ k (mod 2)`,
  `n ≥ max { 6δ - 5k + 8, δ^2 / 6 - (k/3 - 3/2)δ + k^2 / 6 - k/2 + 4 }`, and
  `|E(G)| ≥ |E(K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1))|`, then `G` is `k`-factor-critical
  unless `G ≃g K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1)`.
- `theorem_1_3_extremal_witness`: concrete joint non-vacuity witness on
  `extremalCriticalGraph 15 2 1`.

## Main declarations

- `add_one_le_minDegree_of_isVertexConnected`
- `exists_separatedPartition_of_not_isKFactorCritical`
- `card_edgeFinset_joinCliqueWithTriangle_le_extremalCriticalGraph_of_gt`
- `card_edgeFinset_caseThree_lt_extremalCriticalGraph`
- `isKFactorCritical_or_iso_extremalCriticalGraph_of_card_edgeFinset_ge` (Theorem 1.3)
- `case1_edge_equality_witness`
- `theorem_1_3_extremal_witness`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 3: all declarations in this module.

## Formalization Notes

- Section 3, Theorem 1.3 Case 1 proof step (`fractional.tex:380-387`): the paper claims
  `|E(G_δ)| - |E(G'')| ≥ (s - δ)(n - 6δ + 5k - 8) / 4 > 0` and `|E(G_δ)| > |E(G'')|` under
  `n ≥ 2s - k + 6` and `n ≥ 6δ - 5k + 8`. When `n = 6δ - 5k + 8` and `s = (n + k - 6)/2`
  (smallest example `(n, δ, k, s) = (15, 2, 1, 5)`, `case1_edge_equality_witness`), equality
  holds (`|E(G'')| = |E(G_δ)| = 66`). Replacing `>` with `≥` suffices for Theorem 1.3 because
  `G ≇ G''` (minimum degree `δ < s`), yielding `|E(G)| < |E(G')| ≤ |E(G'')| ≤ |E(G_δ)|`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph

/-! ### Connectivity Degree Bound and Shared Separated-Partition Reduction -/

section StructuralReduction

/-- A `(k + 1)`-vertex-connected finite simple graph has order at least `k + 2` and minimum
degree at least `k + 1`. -/
theorem add_one_le_minDegree_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.IsVertexConnected (k + 1)) :
    k + 2 ≤ Fintype.card V ∧ k + 1 ≤ G.minDegree := by
  classical
  have hcard : k + 2 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    dsimp at h
    have h' : k + 1 + 1 ≤ Fintype.card V := by exact_mod_cast h
    omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨hcard, le_minDegree_of_forall_le_degree G (k + 1) fun v ↦ ?_⟩
  by_contra hdeg
  have hdeg_le : G.degree v ≤ k := by omega
  let s : Set V := (G.neighborFinset v : Set V)
  have hs_encard : s.encard < ((k + 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, card_neighborFinset_eq_degree]
    exact_mod_cast (by omega : G.degree v < k + 1)
  have hsub_ne : insert v (G.neighborFinset v) ≠ Finset.univ := by
    intro heq
    have hc : (insert v (G.neighborFinset v)).card = Fintype.card V := by
      rw [heq, Finset.card_univ]
    have hle := Finset.card_insert_le v (G.neighborFinset v)
    rw [card_neighborFinset_eq_degree] at hle
    omega
  obtain ⟨w, hw_not⟩ := Finset.not_subset.mp fun hsub ↦
    hsub_ne (Finset.eq_univ_of_forall fun x ↦ hsub (Finset.mem_univ x))
  simp only [Finset.mem_univ, Finset.mem_insert, not_or] at hw_not
  have hv_not_s : v ∉ s := by
    simp [s]
  have hw_not_s : w ∉ s := fun hmem ↦ hw_not.2.2 (Finset.mem_coe.mp hmem)
  have hreach : (G.induce sᶜ).Reachable ⟨v, hv_not_s⟩ ⟨w, hw_not_s⟩ :=
    (isVertexConnected_iff.mp hconn).2 (by simpa using hs_encard) _ _
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp hreach
  cases p with
  | nil => exact hw_not.2.1 rfl
  | @cons _ u _ hadj q =>
    have hu_mem : u ∈ (Walk.cons hadj q).support := by simp
    have hu_not_s : u ∈ sᶜ := hp u hu_mem
    have hu_nbr : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj
    exact hu_not_s hu_nbr

/-- Shared structural reduction of Sections 3 and 4: if `G` is `(k + 1)`-connected, fractional
`k`-factor-critical, satisfies `n ≡ k (mod 2)`, and is not `k`-factor-critical, then
there exist a separator `S` of size `s ≥ k + 1` and an antitone `(s - k + 2)`-part separated
complement partition `P` with `(P 1).card ≥ 3`, `(P i).card ≥ δ(G) + 1 - s`, and
`2s - k + 6 ≤ n`. -/
theorem exists_separatedPartition_of_not_isKFactorCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.IsVertexConnected (k + 1)) (hfrac : G.IsFractionalKFactorCritical k)
    (heven : Even (Fintype.card V - k)) (hnotfc : ¬ G.IsKFactorCritical k) :
    ∃ (S : Finset V) (P : Fin (S.card - k + 2) → Finset V),
      k + 1 ≤ S.card ∧
      G.IsSeparatedComplementPartition S P ∧
      Antitone (fun i ↦ (P i).card) ∧
      3 ≤ (P 1).card ∧
      (∀ i, G.minDegree + 1 - S.card ≤ (P i).card) ∧
      (∀ i, 1 ≤ (P i).card) ∧
      2 * S.card + 6 ≤ Fintype.card V + k := by
  classical
  obtain ⟨hkn2, _⟩ := add_one_le_minDegree_of_isVertexConnected hconn
  rw [isKFactorCritical_iff_forall_oddComponents_le G (by omega : k < Fintype.card V)] at hnotfc
  push Not at hnotfc
  obtain ⟨S, hSk, hodd_gt⟩ := hnotfc heven
  let H : SimpleGraph (Sᶜ : Set V) := G.induce (Sᶜ : Set V)
  have hverts_eq : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts = (Sᶜ : Set V) := by
    ext v; simp
  have hdel_iso : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe ≃g H :=
    { toEquiv := Equiv.subtypeEquivRight fun v ↦ by rw [hverts_eq]
      map_rel_iff' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
          Subgraph.verts_top, Set.mem_univ, true_and, Equiv.subtypeEquivRight_apply, comap_adj,
          Function.Embedding.coe_subtype, H]
        rw [hverts_eq] at ha hb
        exact ⟨fun h ↦ ⟨ha, hb, h⟩, fun h ↦ h.2.2⟩ }
  have hodd_gt' : S.card - k < H.oddComponents.ncard := by
    rwa [← hdel_iso.oddComponents_ncard_eq]
  have hcomp_sum :
      ∑ C : H.ConnectedComponent, Fintype.card C.supp = Fintype.card V - S.card := by
    have h1 : Fintype.card (Sᶜ : Set V) = ∑ C : H.ConnectedComponent, Fintype.card C.supp := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv H.connectedComponentMk).symm
    simp only [Fintype.card_compl_set, Finset.coe_sort_coe, Fintype.card_coe] at h1
    exact h1.symm
  let OFin : Finset H.ConnectedComponent :=
    Finset.univ.filter fun C : H.ConnectedComponent ↦ Odd (Fintype.card C.supp)
  have hOFin_eq : OFin.card = H.oddComponents.ncard := by
    have hset : (OFin : Set H.ConnectedComponent) = H.oddComponents := by
      ext C
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, OFin,
        oddComponents, Set.mem_ofPred_eq]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← Set.ncard_coe_finset, hset]
  have hpar : Even ((Fintype.card V - S.card) + H.oddComponents.ncard) := by
    rw [← hcomp_sum, ← hOFin_eq]
    have hsum_even :
        Even (∑ C : H.ConnectedComponent,
          (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0)) := by
      refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
        fun C _ ↦ ?_
      by_cases hC : Odd (Fintype.card C.supp)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hC h]
        exact hC.add_odd odd_one
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hC, add_zero]
        exact Nat.not_odd_iff_even.mp hC
    have hsplit :
        ∑ C : H.ConnectedComponent,
          (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0) =
        (∑ C : H.ConnectedComponent, Fintype.card C.supp) + OFin.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, OFin]
    rwa [hsplit] at hsum_even
  have hS_le_V : S.card ≤ Fintype.card V := S.card_le_univ
  have hr_ge : S.card - k + 2 ≤ H.oddComponents.ncard := by
    obtain ⟨m, hm⟩ := heven
    obtain ⟨q, hq⟩ := hpar
    omega
  have hS_ge_k1 : k + 1 ≤ S.card := by
    by_contra hSk_le
    have hSk_eq : S.card = k := by omega
    obtain ⟨C₁, _, C₂, _, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < OFin.card)
    have hs_enc : (S : Set V).encard < ((k + 1 : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (by omega : S.card < k + 1)
    have hpre : H.Preconnected := (isVertexConnected_iff.mp hconn).2 hs_enc
    obtain ⟨x₁, hx₁⟩ := Quot.exists_rep C₁
    obtain ⟨x₂, hx₂⟩ := Quot.exists_rep C₂
    have heq12 : C₁ = C₂ := by
      rw [← hx₁, ← hx₂]
      exact ConnectedComponent.sound (hpre x₁ x₂)
    exact hne heq12
  let r : ℕ := OFin.card
  have hr_ge' : S.card - k + 2 ≤ r := by
    dsimp only [r]; omega
  let eO : Fin r ≃ OFin := OFin.equivFin.symm
  let σ : Equiv.Perm (Fin r) := Tuple.sort fun j : Fin r ↦ Fintype.card (eO j).1.supp
  let Q : Fin r → Finset V := fun m ↦
    Finset.univ.filter fun v : V ↦ ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = (eO (σ m)).1
  have hQ_card : ∀ m : Fin r, (Q m).card = Fintype.card (eO (σ m)).1.supp := by
    intro m
    let emb : (eO (σ m)).1.supp ↪ V :=
      ⟨fun x ↦ x.1.1, fun x y h ↦ Subtype.ext (Subtype.ext h)⟩
    have hfil : Q m = Finset.univ.image emb := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Q, emb]
      constructor
      · rintro ⟨hv, hmk⟩
        exact ⟨⟨⟨v, hv⟩, hmk⟩, rfl⟩
      · rintro ⟨⟨⟨v, hv⟩, hmk⟩, rfl⟩
        exact ⟨hv, hmk⟩
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
  have hQ_mono : Monotone fun m : Fin r ↦ (Q m).card := by
    intro m₁ m₂ hm
    dsimp only
    rw [hQ_card, hQ_card]
    exact Tuple.monotone_sort (fun j : Fin r ↦ Fintype.card (eO j).1.supp) hm
  have hQ_odd : ∀ m : Fin r, Odd (Q m).card := by
    intro m
    rw [hQ_card]
    exact (Finset.mem_filter.mp (eO (σ m)).2).2
  have hQ_pos : ∀ m : Fin r, 1 ≤ (Q m).card := fun m ↦ (hQ_odd m).pos
  have hQ_disjS : ∀ m : Fin r, Disjoint S (Q m) := by
    intro m
    rw [Finset.disjoint_left]
    intro v hvS hvQ
    rcases (Finset.mem_filter.mp hvQ).2 with ⟨hvnotS, _⟩
    exact hvnotS hvS
  have hQ_pair : Pairwise fun m₁ m₂ : Fin r ↦ Disjoint (Q m₁) (Q m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases (Finset.mem_filter.mp hv₁).2 with ⟨_, h1⟩
    rcases (Finset.mem_filter.mp hv₂).2 with ⟨_, h2⟩
    have heq : eO (σ m₁) = eO (σ m₂) := Subtype.ext (h1.symm.trans h2)
    exact hne (σ.injective (eO.injective heq))
  let idx1 : Fin r := ⟨S.card - k, by omega⟩
  have hQ_idx1_ge3 : 3 ≤ (Q idx1).card := by
    by_contra hlt3
    have hidx1_eq1 : (Q idx1).card = 1 := by
      obtain ⟨q, hq⟩ := hQ_odd idx1
      omega
    have hlow_eq1 : ∀ j : Fin (S.card - k + 1), (Q ⟨j.val, by omega⟩).card = 1 := by
      intro j
      have hle := hQ_mono (show (⟨j.val, by omega⟩ : Fin r) ≤ idx1 from
        Fin.mk_le_mk.mpr (by omega))
      have hpos := hQ_pos ⟨j.val, by omega⟩
      dsimp only at hle
      omega
    have hex_iso : ∀ j : Fin (S.card - k + 1), ∃ x : (Sᶜ : Set V),
        x.1 ∈ Q ⟨j.val, by omega⟩ ∧ x ∈ H.isolatedVerts := by
      intro j
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hlow_eq1 j)
      have hvQ : v ∈ Q ⟨j.val, by omega⟩ := by rw [hv]; exact Finset.mem_singleton_self v
      rcases (Finset.mem_filter.mp hvQ).2 with ⟨hvS, hmk⟩
      refine ⟨⟨v, hvS⟩, hvQ, ?_⟩
      rw [mem_isolatedVerts_iff]
      intro y hadj
      have hyQ : y.1 ∈ Q ⟨j.val, by omega⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
          (ConnectedComponent.sound (Adj.reachable hadj.symm)).trans hmk⟩
      rw [hv, Finset.mem_singleton] at hyQ
      have hy_eq : y = ⟨v, hvS⟩ := Subtype.ext hyQ
      exact H.loopless.irrefl ⟨v, hvS⟩ (hy_eq ▸ hadj)
    choose f hfQ hfiso using hex_iso
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      have hdisj := hQ_pair (show (⟨j₁.val, by omega⟩ : Fin r) ≠ ⟨j₂.val, by omega⟩ from
        fun h ↦ hne (Fin.ext (Fin.mk.inj h)))
      exact Finset.disjoint_left.mp hdisj (hfQ j₁) (heq ▸ hfQ j₂)
    have hiso_ge : S.card - k + 1 ≤ H.isolatedVertsCard := by
      have himg : Set.range f ⊆ H.isolatedVerts := by
        rintro _ ⟨j, rfl⟩
        exact hfiso j
      have hle := Set.ncard_le_ncard himg (Set.toFinite _)
      rwa [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have hfrac_le :=
      (isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le G hkn2).mp hfrac S
        (by omega)
    change H.isolatedVertsCard ≤ S.card - k at hfrac_le
    omega
  let lowUnion : Finset V :=
    Finset.univ.biUnion fun j : Fin (S.card - k + 1) ↦ Q ⟨j.val, by omega⟩
  let P : Fin (S.card - k + 2) → Finset V :=
    Fin.cases ((Finset.univ \ S) \ lowUnion)
      (Fin.cases (Q idx1) (fun j : Fin (S.card - k) ↦ Q ⟨S.card - k - 1 - j.val, by omega⟩))
  have hP0 : P 0 = (Finset.univ \ S) \ lowUnion := rfl
  have hP1 : P 1 = Q idx1 := rfl
  have hPtail : ∀ j : Fin (S.card - k), P j.succ.succ = Q ⟨S.card - k - 1 - j.val, by omega⟩ :=
    fun _ ↦ rfl
  have hQ_next_sub : Q ⟨S.card - k + 1, by omega⟩ ⊆ P 0 := by
    intro v hv
    rw [hP0, Finset.mem_sdiff, Finset.mem_sdiff]
    refine ⟨⟨Finset.mem_univ v, Finset.disjoint_right.mp (hQ_disjS _) hv⟩, ?_⟩
    rw [Finset.mem_biUnion]
    rintro ⟨j, _, hvj⟩
    have hne : (⟨S.card - k + 1, by omega⟩ : Fin r) ≠ ⟨j.val, by omega⟩ := by
      intro h
      have hval := congrArg Fin.val h
      simp only at hval
      omega
    exact Finset.disjoint_left.mp (hQ_pair hne) hv hvj
  have hP0_ge : (Q idx1).card ≤ (P 0).card :=
    (hQ_mono (Fin.mk_le_mk.mpr (by omega))).trans
      (Finset.card_le_card hQ_next_sub)
  have hP_disj_left : ∀ i : Fin (S.card - k + 2), Disjoint S (P i) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [hP0, Finset.disjoint_left]
      intro v hvS hv0
      simp only [Finset.mem_sdiff] at hv0
      exact hv0.1.2 hvS
    | succ i' =>
      induction i' using Fin.cases with
      | zero => exact hQ_disjS idx1
      | succ j => exact hQ_disjS _
  have hP_pair : Pairwise fun i₁ i₂ : Fin (S.card - k + 2) ↦ Disjoint (P i₁) (P i₂) := by
    intro i₁ i₂ hne
    have hdisj_zero : ∀ i' : Fin (S.card - k + 1), Disjoint (P 0) (P i'.succ) := by
      intro i'
      rw [hP0, Finset.disjoint_left]
      intro v hv0 hvi
      have hv_not_low : v ∉ lowUnion := (Finset.mem_sdiff.mp hv0).2
      refine hv_not_low (Finset.mem_biUnion.mpr ?_)
      induction i' using Fin.cases with
      | zero => exact ⟨⟨S.card - k, by omega⟩, Finset.mem_univ _, hvi⟩
      | succ j => exact ⟨⟨S.card - k - 1 - j.val, by omega⟩, Finset.mem_univ _, hvi⟩
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => exact absurd rfl hne
      | succ i₂' => exact hdisj_zero i₂'
    | succ i₁' =>
      induction i₂ using Fin.cases with
      | zero => exact (hdisj_zero i₁').symm
      | succ i₂' =>
        induction i₁' using Fin.cases with
        | zero =>
          induction i₂' using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j₂ =>
            refine hQ_pair fun h ↦ ?_
            have hv := congrArg Fin.val h
            change S.card - k = S.card - k - 1 - j₂.val at hv
            omega
        | succ j₁ =>
          induction i₂' using Fin.cases with
          | zero =>
            refine hQ_pair fun h ↦ ?_
            have hv := congrArg Fin.val h
            change S.card - k - 1 - j₁.val = S.card - k at hv
            omega
          | succ j₂ =>
            refine hQ_pair fun h ↦ hne ?_
            have hv := congrArg Fin.val h
            change S.card - k - 1 - j₁.val = S.card - k - 1 - j₂.val at hv
            have hj : j₁ = j₂ := Fin.ext (by omega)
            subst hj
            rfl
  have hP_sep : G.IsSeparatedComplementPartition S P := by
    refine ⟨hP_disj_left, hP_pair, ?_, ?_⟩
    · ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · right
        by_cases hvlow : v ∈ lowUnion
        · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvlow
          by_cases hjk : j.val = S.card - k
          · refine ⟨1, ?_⟩
            rw [hP1]
            have hjeq : (⟨j.val, by omega⟩ : Fin r) = idx1 := Fin.ext hjk
            rwa [hjeq] at hvj
          · let m : Fin (S.card - k) := ⟨S.card - k - 1 - j.val, by omega⟩
            refine ⟨m.succ.succ, ?_⟩
            rw [hPtail]
            have hjeq : (⟨j.val, by omega⟩ : Fin r) = ⟨S.card - k - 1 - m.val, by omega⟩ :=
              Fin.ext (by dsimp [m]; omega)
            rwa [hjeq] at hvj
        · refine ⟨0, ?_⟩
          rw [hP0, Finset.mem_sdiff, Finset.mem_sdiff]
          exact ⟨⟨Finset.mem_univ v, hvS⟩, hvlow⟩
    · intro i₁ i₂ hne u hu v hv hadj
      have hsame_comp : ∀ (a b : V) (ha : a ∉ S) (hb : b ∉ S),
          G.Adj a b → H.connectedComponentMk ⟨a, ha⟩ = H.connectedComponentMk ⟨b, hb⟩ :=
        fun _ _ _ _ hab ↦ ConnectedComponent.sound (Adj.reachable hab)
      have huS : u ∉ S := Finset.disjoint_right.mp (hP_disj_left i₁) hu
      have hvS : v ∉ S := Finset.disjoint_right.mp (hP_disj_left i₂) hv
      have hcomp := hsame_comp u v huS hvS hadj
      have hmem_iff : ∀ (i : Fin (S.card - k + 2)) (w : V) (hwS : w ∉ S),
          w ∈ P i → ∀ z : V, (hzS : z ∉ S) →
            H.connectedComponentMk ⟨w, hwS⟩ = H.connectedComponentMk ⟨z, hzS⟩ → z ∈ P i := by
        intro i w hwS hwi z hzS hcz
        induction i using Fin.cases with
        | zero =>
          rw [hP0, Finset.mem_sdiff, Finset.mem_sdiff] at hwi ⊢
          refine ⟨⟨Finset.mem_univ z, hzS⟩, fun hzlow ↦ hwi.2 ?_⟩
          obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hzlow
          rcases (Finset.mem_filter.mp hzj).2 with ⟨_, hmkz⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hcz.trans hmkz⟩⟩
        | succ i' =>
          induction i' using Fin.cases with
          | zero =>
            rw [Fin.succ_zero_eq_one, hP1] at hwi ⊢
            rcases (Finset.mem_filter.mp hwi).2 with ⟨_, hmkw⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hcz.symm.trans hmkw⟩
          | succ j =>
            rw [hPtail] at hwi ⊢
            rcases (Finset.mem_filter.mp hwi).2 with ⟨_, hmkw⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hcz.symm.trans hmkw⟩
      have hv_in_i1 : v ∈ P i₁ := hmem_iff i₁ u huS hu v hvS hcomp
      exact Finset.disjoint_left.mp (hP_pair hne) hv_in_i1 hv
  have hP_eq : ∀ i : Fin (S.card - k + 2),
      (P i).card =
        if i.val = 0 then (P 0).card else (Q ⟨S.card - k + 1 - i.val, by omega⟩).card := by
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i' =>
      induction i' using Fin.cases with
      | zero =>
        rw [Fin.succ_zero_eq_one, hP1]
        rfl
      | succ j =>
        rw [hPtail]
        dsimp
        congr 2
        ext; simp; omega
  have hP_anti : Antitone fun i : Fin (S.card - k + 2) ↦ (P i).card := by
    intro i₁ i₂ hle
    dsimp only
    rw [hP_eq i₁, hP_eq i₂]
    by_cases h1_zero : i₁.val = 0
    · simp only [h1_zero, ↓reduceIte]
      by_cases h2_zero : i₂.val = 0
      · simp [h2_zero]
      · simp only [h2_zero, ↓reduceIte]
        exact (hQ_mono (Fin.mk_le_mk.mpr (by omega))).trans hP0_ge
    · have h2_ne : i₂.val ≠ 0 := by
        have : i₁.val ≤ i₂.val := hle
        omega
      simp only [h1_zero, h2_ne, ↓reduceIte]
      have : i₁.val ≤ i₂.val := hle
      exact hQ_mono (Fin.mk_le_mk.mpr (by omega))
  have hP1_ge3 : 3 ≤ (P 1).card := hQ_idx1_ge3
  have hP_pos : ∀ i : Fin (S.card - k + 2), 1 ≤ (P i).card := by
    intro i
    have hle := hP_anti (Fin.le_last i)
    have hlast : (P (Fin.last (S.card - k + 1))).card = (Q ⟨0, by omega⟩).card := by
      rw [hP_eq (Fin.last (S.card - k + 1))]
      simp only [Fin.val_last, show S.card - k + 1 ≠ 0 by omega, ↓reduceIte]
      congr 1
      ext
      simp only [Nat.sub_self]
    have hq0 := hQ_pos ⟨0, by omega⟩
    dsimp only at hle
    omega
  have hP_deg : ∀ i : Fin (S.card - k + 2), G.minDegree + 1 - S.card ≤ (P i).card := by
    intro i
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hP_pos i)
    exact hP_sep.le_card_of_le_degree hv (minDegree_le_degree G v)
  have hcard_bound : 2 * S.card + 6 ≤ Fintype.card V + k := by
    have htot := hP_sep.card_add_sum_eq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at htot
    simp only [Fin.succ_zero_eq_one] at htot
    have htail_ge : S.card - k ≤ ∑ j : Fin (S.card - k), (P j.succ.succ).card := by
      calc S.card - k = ∑ _ : Fin (S.card - k), 1 := by simp
        _ ≤ ∑ j : Fin (S.card - k), (P j.succ.succ).card :=
            Finset.sum_le_sum fun j _ ↦ hP_pos _
    have h0_ge3 : 3 ≤ (P 0).card := hP1_ge3.trans (hP_anti (Fin.zero_le 1))
    omega
  exact ⟨S, P, hS_ge_k1, hP_sep, hP_anti, hP1_ge3, hP_deg, hP_pos, hcard_bound⟩

end StructuralReduction

/-! ### Case 1 and Case 3 Edge Comparisons for Theorem 1.3 -/

section SizeCases

/-- **Case 1 edge comparison** (`s ≥ δ + 1`, Section 3): when `n ≥ 2s - k + 6` and
`n ≥ 6δ - 5k + 8`, `|E(K_s ∨ (K_{n - 2s + k - 3} ∪ K_3 ∪ (s - k)K_1))| ≤ |E(G_δ)|`. -/
theorem card_edgeFinset_joinCliqueWithTriangle_le_extremalCriticalGraph_of_gt
    {n δ k s : ℕ} (hk : 1 ≤ k) (hδ : k + 1 ≤ δ) (hs : δ + 1 ≤ s)
    (hn_s : 2 * s + 6 ≤ n + k) (hn_δ : 6 * δ - 5 * k + 8 ≤ n) :
    (joinCliqueWithTriangle s (n + k - 2 * s - 3) (s - k) 1).edgeFinset.card ≤
      (extremalCriticalGraph n δ k).edgeFinset.card := by
  have hGδ : (extremalCriticalGraph n δ k).edgeFinset.card =
      (n + k - δ - 3).choose 2 + δ * (δ - k) + 3 * δ + 3 :=
    card_edgeFinset_extremalCriticalGraph (by omega) (by omega)
  have hG'' : (joinCliqueWithTriangle s (n + k - 2 * s - 3) (s - k) 1).edgeFinset.card =
      (n + k - s - 3).choose 2 + s * (s - k) + 3 * s + 3 := by
    rw [card_edgeFinset_joinCliqueWithTriangle]
    have h1 : (1 : ℕ).choose 2 = 0 := by decide
    rw [h1, mul_one, mul_zero, add_zero]
    have hsplit : n + k - s - 3 = s + (n + k - 2 * s - 3) := by omega
    have hchoose : (s + (n + k - 2 * s - 3)).choose 2 =
        s.choose 2 + s * (n + k - 2 * s - 3) + (n + k - 2 * s - 3).choose 2 := by
      have h2 : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := by
        intro x
        cases x with
        | zero => simp
        | succ m =>
          rw [Nat.choose_two_right]
          obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (m + 1)
          simp only [Nat.add_sub_cancel] at hr ⊢
          omega
      have ha := h2 (s + (n + k - 2 * s - 3))
      have hb := h2 s
      have hc := h2 (n + k - 2 * s - 3)
      zify [show 1 ≤ s + (n + k - 2 * s - 3) by omega, show 1 ≤ s by omega,
        show 1 ≤ n + k - 2 * s - 3 by omega] at ha hb hc ⊢
      linarith
    rw [hsplit, hchoose]
    have hrem : n + k - 2 * s - 3 + 3 + (s - k) = (n + k - 2 * s - 3) + (3 + (s - k)) := by omega
    rw [hrem, Nat.mul_add]
    ring
  have h2 : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := by
    intro x
    cases x with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right]
      obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (m + 1)
      simp only [Nat.add_sub_cancel] at hr ⊢
      omega
  have hc1 := h2 (n + k - δ - 3)
  have hc2 := h2 (n + k - s - 3)
  rw [hGδ, hG'']
  zify [show 1 ≤ n + k - δ - 3 by omega, show 1 ≤ n + k - s - 3 by omega,
    show δ + 3 ≤ n + k by omega, show s + 3 ≤ n + k by omega,
    show k ≤ δ by omega, show k ≤ s by omega] at hc1 hc2 ⊢
  have hdiff_id : 2 * ((((n + k - δ - 3).choose 2 : ℤ) + (δ : ℤ) * ((δ : ℤ) - (k : ℤ)) +
      3 * (δ : ℤ) + 3) -
      (((n + k - s - 3).choose 2 : ℤ) + (s : ℤ) * ((s : ℤ) - (k : ℤ)) +
      3 * (s : ℤ) + 3)) =
      ((s : ℤ) - (δ : ℤ)) * (2 * (n : ℤ) - 3 * (s : ℤ) - 3 * (δ : ℤ) + 4 * (k : ℤ) - 13) := by
    have h1 : 2 * ((n + k - δ - 3).choose 2 : ℤ) =
        ((n : ℤ) + (k : ℤ) - (δ : ℤ) - 3) * ((n : ℤ) + (k : ℤ) - (δ : ℤ) - 4) := by
      rw [hc1, Nat.cast_sub (by omega : 3 ≤ n + k - δ), Nat.cast_sub (by omega : δ ≤ n + k),
        Nat.cast_add]; push_cast; ring
    have h2' : 2 * ((n + k - s - 3).choose 2 : ℤ) =
        ((n : ℤ) + (k : ℤ) - (s : ℤ) - 3) * ((n : ℤ) + (k : ℤ) - (s : ℤ) - 4) := by
      rw [hc2, Nat.cast_sub (by omega : 3 ≤ n + k - s), Nat.cast_sub (by omega : s ≤ n + k),
        Nat.cast_add]; push_cast; ring
    calc
      2 * ((((n + k - δ - 3).choose 2 : ℤ) + (δ : ℤ) * ((δ : ℤ) - (k : ℤ)) +
          3 * (δ : ℤ) + 3) -
          (((n + k - s - 3).choose 2 : ℤ) + (s : ℤ) * ((s : ℤ) - (k : ℤ)) +
          3 * (s : ℤ) + 3))
        = 2 * ((n + k - δ - 3).choose 2 : ℤ) - 2 * ((n + k - s - 3).choose 2 : ℤ) +
          2 * ((δ : ℤ) * ((δ : ℤ) - (k : ℤ)) + 3 * (δ : ℤ) + 3 -
            ((s : ℤ) * ((s : ℤ) - (k : ℤ)) + 3 * (s : ℤ) + 3)) := by ring
      _ = ((s : ℤ) - (δ : ℤ)) *
            (2 * (n : ℤ) - 3 * (s : ℤ) - 3 * (δ : ℤ) + 4 * (k : ℤ) - 13) := by
          rw [h1, h2']; ring
  have hsδ : 0 ≤ (s : ℤ) - (δ : ℤ) := by omega
  have hnn : 0 ≤ 2 * (n : ℤ) - 3 * (s : ℤ) - 3 * (δ : ℤ) + 4 * (k : ℤ) - 13 := by omega
  nlinarith

/-- **Case 3 edge comparison** (`k + 2 ≤ s ≤ δ - 1`, Section 3): when
`n ≥ max { 6δ - 5k + 8, δ^2 / 6 - (k/3 - 3/2)δ + k^2 / 6 - k/2 + 4 }`,
`|E(K_s ∨ (K_{n - s - (s - k)(δ + 1 - s) - 3} ∪ K_3 ∪ (s - k)K_{δ + 1 - s}))| < |E(G_δ)|`. -/
theorem card_edgeFinset_caseThree_lt_extremalCriticalGraph
    {n δ k s : ℕ} (hk : 1 ≤ k) (hs_lo : k + 2 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hn_big : (s - k) * (δ + 1 - s) + s + 3 ≤ n)
    (hn_lin : 6 * δ - 5 * k + 8 ≤ n)
    (hn_quad : (δ : ℝ) ^ 2 / 6 - ((k : ℝ) / 3 - 3 / 2) * (δ : ℝ) +
      (k : ℝ) ^ 2 / 6 - (k : ℝ) / 2 + 4 ≤ (n : ℝ)) :
    (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
        (s - k) (δ + 1 - s)).edgeFinset.card <
      (extremalCriticalGraph n δ k).edgeFinset.card := by
  have hGδ : (extremalCriticalGraph n δ k).edgeFinset.card =
      (n + k - δ - 3).choose 2 + δ * (δ - k) + 3 * δ + 3 :=
    card_edgeFinset_extremalCriticalGraph (by omega) (by omega)
  have hGs : (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
        (s - k) (δ + 1 - s)).edgeFinset.card =
      s.choose 2 + s * (n - s) + (n - s - (s - k) * (δ + 1 - s) - 3).choose 2 +
        3 + (s - k) * (δ + 1 - s).choose 2 := by
    rw [card_edgeFinset_joinCliqueWithTriangle]
    have hrem : n - s - (s - k) * (δ + 1 - s) - 3 + 3 + (s - k) * (δ + 1 - s) = n - s := by
      omega
    rw [hrem]
  have h2 : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := by
    intro x
    cases x with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right]
      obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (m + 1)
      simp only [Nat.add_sub_cancel] at hr ⊢
      omega
  let nr : ℝ := (n : ℝ)
  let δr : ℝ := (δ : ℝ)
  let kr : ℝ := (k : ℝ)
  let sr : ℝ := (s : ℝ)
  let f : ℝ → ℝ := fun x ↦
    x ^ 3 + (-2 * kr - δr - 3) * x ^ 2 +
      (2 * nr + kr ^ 2 + 2 * kr * δr + 5 * kr - δr - 5) * x -
      2 * (kr + 1) * nr + δr * (-kr ^ 2 + kr + 3) - 2 * kr ^ 2 + 4 * kr + 13
  have hf_mono : f (kr + 2) ≤ f sr := by
    have hle : kr + 2 ≤ sr := by
      dsimp [kr, sr]
      exact_mod_cast hs_lo
    have hquad : 0 ≤ 6 * nr - δr ^ 2 + 2 * kr * δr - 9 * δr - kr ^ 2 + 3 * kr - 24 := by
      dsimp [nr, δr, kr] at hn_quad ⊢
      linarith
    have hdiff_f : 12 * (f sr - f (kr + 2)) =
        (sr - (kr + 2)) *
          (3 * (2 * sr + kr + 2 - 2 * kr - δr - 3) ^ 2 +
           (3 * (kr + 2) - 2 * kr - δr - 3) ^ 2 +
           4 * (6 * nr - δr ^ 2 + 2 * kr * δr - 9 * δr - kr ^ 2 + 3 * kr - 24)) := by
      dsimp [f]
      ring
    have hsq1 : 0 ≤ 3 * (2 * sr + kr + 2 - 2 * kr - δr - 3) ^ 2 := by positivity
    have hsq2 : 0 ≤ (3 * (kr + 2) - 2 * kr - δr - 3) ^ 2 := by positivity
    have hsub_nn : 0 ≤ sr - (kr + 2) := sub_nonneg.mpr hle
    nlinarith
  have hfk2_pos : 0 < f (kr + 2) := by
    have heval : f (kr + 2) = 2 * nr + kr - 3 * δr - 1 := by
      dsimp [f]; ring
    have hlin_r : (6 * (δ : ℝ) - 5 * (k : ℝ) + 8) ≤ (n : ℝ) := by
      zify [show 5 * k ≤ 6 * δ by omega] at hn_lin
      exact_mod_cast hn_lin
    have hδ_r : (k : ℝ) + 1 ≤ (δ : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ δ)
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [heval]
    dsimp [nr, kr, δr]
    linarith
  have hfs_pos : 0 < f sr := lt_of_lt_of_le hfk2_pos hf_mono
  have h2r : ∀ x : ℕ, 2 * (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) := by
    intro x
    have hx := h2 x
    cases x with
    | zero => simp
    | succ d =>
      zify at hx
      have hcast := congrArg (Int.cast : ℤ → ℝ) hx
      push_cast at hcast ⊢
      linarith
  have hdiff_id :
      2 * (((extremalCriticalGraph n δ k).edgeFinset.card : ℝ) -
        ((joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
          (s - k) (δ + 1 - s)).edgeFinset.card : ℝ)) =
      (δr - sr) * f sr := by
    have hc_δ' : 2 * ((n + k - δ - 3).choose 2 : ℝ) = (nr + kr - δr - 3) * (nr + kr - δr - 4) := by
      have h0 := h2r (n + k - δ - 3)
      have hsub : ((n + k - δ - 3 : ℕ) : ℝ) = nr + kr - δr - 3 := by
        rw [Nat.cast_sub (show 3 ≤ n + k - δ by omega), Nat.cast_sub (show δ ≤ n + k by omega),
          Nat.cast_add, Nat.cast_ofNat]
      rw [h0, hsub]
      ring
    have hc_s' : 2 * (s.choose 2 : ℝ) = sr * (sr - 1) := h2r s
    have hc_a' : 2 * ((n - s - (s - k) * (δ + 1 - s) - 3).choose 2 : ℝ) =
        (nr - sr - (sr - kr) * (δr + 1 - sr) - 3) *
          (nr - sr - (sr - kr) * (δr + 1 - sr) - 4) := by
      have h0 := h2r (n - s - (s - k) * (δ + 1 - s) - 3)
      have hsub : ((n - s - (s - k) * (δ + 1 - s) - 3 : ℕ) : ℝ) =
          nr - sr - (sr - kr) * (δr + 1 - sr) - 3 := by
        rw [Nat.cast_sub (show 3 ≤ n - s - (s - k) * (δ + 1 - s) by omega),
          Nat.cast_sub (show (s - k) * (δ + 1 - s) ≤ n - s by omega),
          Nat.cast_sub (show s ≤ n by omega), Nat.cast_mul,
          Nat.cast_sub (show k ≤ s by omega), Nat.cast_sub (show s ≤ δ + 1 by omega),
          Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      rw [h0, hsub]
      ring
    have hc_p' : 2 * ((δ + 1 - s).choose 2 : ℝ) = (δr + 1 - sr) * (δr - sr) := by
      have h0 := h2r (δ + 1 - s)
      have hsub : ((δ + 1 - s : ℕ) : ℝ) = δr + 1 - sr := by
        rw [Nat.cast_sub (show s ≤ δ + 1 by omega), Nat.cast_add, Nat.cast_one]
      rw [h0, hsub]
      ring
    have hcp_mul : 2 * ((s - k : ℕ) : ℝ) * ((δ + 1 - s).choose 2 : ℝ) =
        ((s - k : ℕ) : ℝ) * ((δr + 1 - sr) * (δr - sr)) := by
      rw [mul_right_comm, hc_p', mul_comm ((δr + 1 - sr) * (δr - sr))]
    calc
      2 * (((extremalCriticalGraph n δ k).edgeFinset.card : ℝ) -
        ((joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
          (s - k) (δ + 1 - s)).edgeFinset.card : ℝ))
        = 2 * ((n + k - δ - 3).choose 2 : ℝ) - 2 * (s.choose 2 : ℝ) -
          2 * ((n - s - (s - k) * (δ + 1 - s) - 3).choose 2 : ℝ) -
          2 * ((s - k : ℕ) : ℝ) * ((δ + 1 - s).choose 2 : ℝ) +
          2 * (((δ : ℝ) * ((δ : ℝ) - (k : ℝ)) + 3 * (δ : ℝ) + 3) -
            ((s : ℝ) * ((n : ℝ) - (s : ℝ)) + 3)) := by
          rw [hGδ, hGs]
          push_cast
          rw [Nat.cast_sub (by omega : k ≤ δ), Nat.cast_sub (by omega : s ≤ n),
            Nat.cast_sub (by omega : k ≤ s)]
          ring
      _ = (δr - sr) * f sr := by
          rw [hc_δ', hc_s', hc_a', hcp_mul, Nat.cast_sub (by omega : k ≤ s)]
          dsimp [f, δr, sr, kr, nr]
          ring
  have hδs_pos : 0 < δr - sr := by
    dsimp [δr, sr]
    have : (s : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : s < δ)
    linarith
  have hprod_pos : 0 < (δr - sr) * f sr := mul_pos hδs_pos hfs_pos
  have hlt_real :
      ((joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
        (s - k) (δ + 1 - s)).edgeFinset.card : ℝ) <
      ((extremalCriticalGraph n δ k).edgeFinset.card : ℝ) := by
    linarith
  exact Nat.cast_lt.mp hlt_real

end SizeCases

/-! ### Theorem 1.3 and Joint Non-Vacuity Witness -/

section MainTheorem13

/-- Graph isomorphism `joinCliqueUnion s₁ ns₁ ≃g joinCliqueUnion s₂ ns₂` from equal center
sizes and equal component sizes along a `Fin` reindexing `hm : m₁ = m₂`. -/
def isoJoinCliqueUnionCongr {m₁ m₂ s₁ s₂ : ℕ} {ns₁ : Fin m₁ → ℕ} {ns₂ : Fin m₂ → ℕ}
    (hs : s₁ = s₂) (hm : m₁ = m₂) (hns : ∀ i : Fin m₁, ns₁ i = ns₂ (finCongr hm i)) :
    joinCliqueUnion s₁ ns₁ ≃g joinCliqueUnion s₂ ns₂ := by
  subst hs
  subst hm
  have hns' : ns₁ = ns₂ := funext hns
  subst hns'
  exact SimpleGraph.Iso.refl

/-- **Theorem 1.3**: Let `G` be a `(k + 1)`-connected graph with fractional
`k`-factor-criticality of order
`n ≥ max { 6δ - 5k + 8, δ^2 / 6 - (k/3 - 3/2)δ + k^2 / 6 - k/2 + 4 }`,
where `δ = G.minDegree`, `k ≥ 1`, and `n ≡ k (mod 2)`. If
`|E(G)| ≥ |E(K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1))|`, then `G` is `k`-factor-critical
unless `G ≃g K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1)`. -/
theorem isKFactorCritical_or_iso_extremalCriticalGraph_of_card_edgeFinset_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hconn : G.IsVertexConnected (k + 1))
    (hfrac : G.IsFractionalKFactorCritical k) (heven : Even (Fintype.card V - k))
    (hn : max ((6 * G.minDegree - 5 * k + 8 : ℕ) : ℝ)
        ((G.minDegree : ℝ) ^ 2 / 6 - ((k : ℝ) / 3 - 3 / 2) * (G.minDegree : ℝ) +
          (k : ℝ) ^ 2 / 6 - (k : ℝ) / 2 + 4) ≤ (Fintype.card V : ℝ))
    (hedge : (extremalCriticalGraph (Fintype.card V) G.minDegree k).edgeFinset.card ≤
      G.edgeFinset.card) :
    G.IsKFactorCritical k ∨
      Nonempty (G ≃g extremalCriticalGraph (Fintype.card V) G.minDegree k) := by
  classical
  by_cases hfc : G.IsKFactorCritical k
  · exact Or.inl hfc
  · right
    obtain ⟨_, hδ⟩ := add_one_le_minDegree_of_isVertexConnected hconn
    have hn_lin : 6 * G.minDegree - 5 * k + 8 ≤ Fintype.card V := by
      exact_mod_cast (le_max_left _ _).trans hn
    have hn_quad : (G.minDegree : ℝ) ^ 2 / 6 - ((k : ℝ) / 3 - 3 / 2) * (G.minDegree : ℝ) +
        (k : ℝ) ^ 2 / 6 - (k : ℝ) / 2 + 4 ≤ (Fintype.card V : ℝ) :=
      (le_max_right _ _).trans hn
    obtain ⟨S, P, hs_lo, hP_sep, hP_anti, hP1_ge3, hP_deg, hP_pos, hn_s⟩ :=
      exists_separatedPartition_of_not_isKFactorCritical hconn hfrac heven hfc
    let n : ℕ := Fintype.card V
    let δ : ℕ := G.minDegree
    let s : ℕ := S.card
    let ns : Fin (s - k + 2) → ℕ := fun i ↦ (P i).card
    have hedge' : (extremalCriticalGraph n δ k).edgeFinset.card ≤ G.edgeFinset.card := hedge
    have hn_lin' : 6 * δ - 5 * k + 8 ≤ n := hn_lin
    have hns_sum : ∑ i : Fin (s - k + 2), ns i + s = n := by
      have h := hP_sep.card_add_sum_eq
      dsimp only [s, ns, n]
      omega
    have hns10 : ns 1 ≤ ns 0 := hP_anti (Fin.zero_le 1)
    have hG_le_G' : G.edgeFinset.card ≤ (joinCliqueUnion s ns).edgeFinset.card :=
      hP_sep.card_edgeFinset_le_joinCliqueUnion
    rcases lt_trichotomy s δ with hs_lt_δ | hs_eq_δ | hs_gt_δ
    · -- Case 3: k + 1 ≤ s ≤ δ - 1
      have hG'_le_Gs : (joinCliqueUnion s ns).edgeFinset.card ≤
          (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
            (s - k) (δ + 1 - s)).edgeFinset.card :=
        card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle
          hns_sum hns10 hP1_ge3 hP_deg
      by_cases hs_k1 : s = k + 1
      · have h_sub : (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
            (s - k) (δ + 1 - s)).edgeFinset.card <
            (extremalCriticalGraph n δ k).edgeFinset.card := by
          have hcard_eq : (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
              (s - k) (δ + 1 - s)).edgeFinset.card =
              (joinCliqueWithTriangle (k + 1) (n - δ - 4) 1 (δ - k)).edgeFinset.card := by
            rw [card_edgeFinset_joinCliqueWithTriangle, card_edgeFinset_joinCliqueWithTriangle,
              hs_k1]
            have ha_eq : n - (k + 1) - (k + 1 - k) * (δ + 1 - (k + 1)) - 3 = n - δ - 4 := by
              have h1 : k + 1 - k = 1 := by omega
              rw [h1, one_mul]
              omega
            have hb_eq : k + 1 - k = 1 := by omega
            have hp_eq : δ + 1 - (k + 1) = δ - k := by omega
            rw [ha_eq, hb_eq, hp_eq]
          rw [hcard_eq]
          have hk2_δ : k + 2 ≤ δ := by
            dsimp only [s, δ] at hs_lt_δ hs_k1 ⊢
            omega
          have hn_lin2 : 6 * δ + 8 ≤ n + 5 * k := by
            have := hn_lin
            dsimp only [n, δ] at this ⊢
            omega
          exact card_edgeFinset_kPlusOne_lt_extremalCriticalGraph hk hk2_δ hn_lin2
        exact False.elim (not_le_of_gt ((hG_le_G'.trans hG'_le_Gs).trans_lt h_sub) hedge')
      · have hn_big : (s - k) * (δ + 1 - s) + s + 3 ≤ n := by
          have hsum_split : ∑ i : Fin (s - k + 2), ns i =
              ns 0 + ns 1 + ∑ j : Fin (s - k), ns j.succ.succ := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp [Fin.succ_zero_eq_one]
            ring
          have htail_ge : (s - k) * (δ + 1 - s) ≤ ∑ j : Fin (s - k), ns j.succ.succ := by
            calc (s - k) * (δ + 1 - s) = ∑ _ : Fin (s - k), (δ + 1 - s) := by simp
              _ ≤ ∑ j : Fin (s - k), ns j.succ.succ := Finset.sum_le_sum fun j _ ↦ hP_deg _
          have h0_ge3 : 3 ≤ ns 0 := hP1_ge3.trans hns10
          omega
        have h_sub := card_edgeFinset_caseThree_lt_extremalCriticalGraph hk (by omega)
          (by omega) hn_big hn_lin hn_quad
        omega
    · -- Case 2: s = δ
      have hG'_le_Gδ : (joinCliqueUnion s ns).edgeFinset.card ≤
          (extremalCriticalGraph n δ k).edgeFinset.card := by
        have h1 : (joinCliqueUnion s ns).edgeFinset.card ≤
            (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).edgeFinset.card :=
          card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle
            hns_sum hns10 hP1_ge3 hP_pos
        have h2 : (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).edgeFinset.card =
            (extremalCriticalGraph n δ k).edgeFinset.card := by
          rw [card_edgeFinset_joinCliqueWithTriangle,
            card_edgeFinset_extremalCriticalGraph (by omega) (by omega)]
          have h1c : (1 : ℕ).choose 2 = 0 := by decide
          rw [h1c, mul_one, mul_zero, add_zero]
          have hsplit : n + k - δ - 3 = δ + (n + k - 2 * δ - 3) := by omega
          have hchoose : (δ + (n + k - 2 * δ - 3)).choose 2 =
              δ.choose 2 + δ * (n + k - 2 * δ - 3) + (n + k - 2 * δ - 3).choose 2 := by
            have h2c : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := by
              intro x
              cases x with
              | zero => simp
              | succ m =>
                rw [Nat.choose_two_right]
                obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (m + 1)
                simp only [Nat.add_sub_cancel] at hr ⊢
                omega
            have ha := h2c (δ + (n + k - 2 * δ - 3))
            have hb := h2c δ
            have hc := h2c (n + k - 2 * δ - 3)
            zify [show 1 ≤ δ + (n + k - 2 * δ - 3) by omega, show 1 ≤ δ by omega,
              show 1 ≤ n + k - 2 * δ - 3 by omega] at ha hb hc ⊢
            linarith
          rw [hsplit, hchoose]
          have hrem : n - s - (s - k) - 3 + 3 + (s - k) = (n + k - 2 * δ - 3) + (3 + (δ - k)) := by
            omega
          have hsame : n - s - (s - k) - 3 = n + k - 2 * δ - 3 := by omega
          rw [hrem, hsame, Nat.mul_add, hs_eq_δ]
          ring
        omega
      have hG_eq_G' : G.edgeFinset.card = (joinCliqueUnion s ns).edgeFinset.card := by omega
      have hG'_eq_Gδ : (joinCliqueUnion s ns).edgeFinset.card =
          (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).edgeFinset.card := by
        have h1 : (joinCliqueUnion s ns).edgeFinset.card ≤
            (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).edgeFinset.card :=
          card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle
            hns_sum hns10 hP1_ge3 hP_pos
        have h2 : (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).edgeFinset.card =
            (extremalCriticalGraph n δ k).edgeFinset.card := by
          rw [card_edgeFinset_joinCliqueWithTriangle,
            card_edgeFinset_extremalCriticalGraph (by omega) (by omega)]
          have h1c : (1 : ℕ).choose 2 = 0 := by decide
          rw [h1c, mul_one, mul_zero, add_zero]
          have hsplit : n + k - δ - 3 = δ + (n + k - 2 * δ - 3) := by omega
          have hchoose : (δ + (n + k - 2 * δ - 3)).choose 2 =
              δ.choose 2 + δ * (n + k - 2 * δ - 3) + (n + k - 2 * δ - 3).choose 2 := by
            have h2c : ∀ x : ℕ, 2 * x.choose 2 = x * (x - 1) := by
              intro x
              cases x with
              | zero => simp
              | succ m =>
                rw [Nat.choose_two_right]
                obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (m + 1)
                simp only [Nat.add_sub_cancel] at hr ⊢
                omega
            have ha := h2c (δ + (n + k - 2 * δ - 3))
            have hb := h2c δ
            have hc := h2c (n + k - 2 * δ - 3)
            zify [show 1 ≤ δ + (n + k - 2 * δ - 3) by omega, show 1 ≤ δ by omega,
              show 1 ≤ n + k - 2 * δ - 3 by omega] at ha hb hc ⊢
            linarith
          rw [hsplit, hchoose]
          have hrem : n - s - (s - k) - 3 + 3 + (s - k) = (n + k - 2 * δ - 3) + (3 + (δ - k)) := by
            omega
          have hsame : n - s - (s - k) - 3 = n + k - 2 * δ - 3 := by omega
          rw [hrem, hsame, Nat.mul_add, hs_eq_δ]
          ring
        omega
      obtain ⟨e₁⟩ : Nonempty (G ≃g joinCliqueUnion s ns) :=
        hP_sep.card_edgeFinset_eq_joinCliqueUnion_iff.mp hG_eq_G'
      have hns_prof := (card_edgeFinset_joinCliqueUnion_eq_joinCliqueWithTriangle_iff
        hns_sum hP_anti hP1_ge3 hP_pos).mp hG'_eq_Gδ
      have hm_eq : s - k + 2 = δ - k + 2 := by omega
      have hG'_iso : joinCliqueUnion s ns ≃g extremalCriticalGraph n δ k := by
        refine isoJoinCliqueUnionCongr hs_eq_δ hm_eq fun i ↦ ?_
        rw [hns_prof]
        induction i using Fin.cases with
        | zero =>
          have h0 : finCongr hm_eq 0 = 0 := rfl
          rw [h0, triangleProfile_zero, triangleProfile_zero]
          omega
        | succ i' =>
          induction i' using Fin.cases with
          | zero =>
            have h1 : finCongr hm_eq (Fin.succ 0) = Fin.succ 0 := rfl
            rw [h1]
            change triangleProfile (n - s - (s - k) * 1 - 3) (s - k) 1 1 =
              triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 1
            rw [triangleProfile_one, triangleProfile_one]
          | succ j =>
            have hj : finCongr hm_eq j.succ.succ =
                (finCongr (by omega : s - k = δ - k) j).succ.succ := rfl
            rw [hj, triangleProfile_succ_succ, triangleProfile_succ_succ]
      exact ⟨e₁.trans hG'_iso⟩
    · -- Case 1: s ≥ δ + 1
      have hG'_le_G'' : (joinCliqueUnion s ns).edgeFinset.card ≤
          (joinCliqueWithTriangle s (n + k - 2 * s - 3) (s - k) 1).edgeFinset.card := by
        have hrew : n - s - (s - k) * 1 - 3 = n + k - 2 * s - 3 := by omega
        rw [← hrew]
        exact card_edgeFinset_joinCliqueUnion_le_joinCliqueWithTriangle
          hns_sum hns10 hP1_ge3 hP_pos
      have hG''_le_Gδ :
          (joinCliqueWithTriangle s (n + k - 2 * s - 3) (s - k) 1).edgeFinset.card ≤
            (extremalCriticalGraph n δ k).edgeFinset.card :=
        card_edgeFinset_joinCliqueWithTriangle_le_extremalCriticalGraph_of_gt
          hk hδ (by omega) hn_s hn_lin
      have hG_lt_G' : G.edgeFinset.card < (joinCliqueUnion s ns).edgeFinset.card := by
        refine lt_of_le_of_ne hG_le_G' fun heq ↦ ?_
        obtain ⟨e⟩ : Nonempty (G ≃g joinCliqueUnion s ns) :=
          hP_sep.card_edgeFinset_eq_joinCliqueUnion_iff.mp heq
        have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        have hmin_ge : s ≤ G.minDegree := by
          refine le_minDegree_of_forall_le_degree G s fun v ↦ ?_
          rw [← e.degree_eq]
          rcases hev : e v with u | ⟨i, x⟩
          · have hsub : (Finset.univ.erase u).image (Sum.inl : Fin s → _) ∪
                Finset.univ.image (Sum.inr : (Σ j : Fin (s - k + 2), Fin (ns j)) → _) ⊆
                (joinCliqueUnion s ns).neighborFinset (.inl u) := by
              intro w hw
              rw [mem_neighborFinset]
              rcases Finset.mem_union.mp hw with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨u', hu', rfl⟩
                exact joinCliqueUnion_adj_inl.mpr (Finset.ne_of_mem_erase hu').symm
              · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
                exact joinCliqueUnion_adj_inl_inr u p
            have hdisj : Disjoint
                ((Finset.univ.erase u).image (Sum.inl : Fin s → _))
                (Finset.univ.image (Sum.inr : (Σ j : Fin (s - k + 2), Fin (ns j)) → _)) := by
              rw [Finset.disjoint_left]
              intro w hw1 hw2
              rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hw2 with ⟨_, _, h⟩
              cases h
            have hc := Finset.card_le_card hsub
            rw [card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_image_of_injective _ Sum.inr_injective,
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
              Finset.card_univ, Fintype.card_sigma] at hc
            simp only [Fintype.card_fin] at hc
            omega
          · have hsub : Finset.univ.image (Sum.inl : Fin s → _) ⊆
                (joinCliqueUnion s ns).neighborFinset (.inr ⟨i, x⟩) := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
              rw [mem_neighborFinset]
              exact joinCliqueUnion_adj_inr_inl ⟨i, x⟩ u
            have hc := Finset.card_le_card hsub
            rw [card_neighborFinset_eq_degree, Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_univ, Fintype.card_fin] at hc
            exact hc
        omega
      omega

/-- Counterexample witness (`(n, δ, k, s) = (15, 2, 1, 5)`) showing that in Section 3 Case 1
(`fractional.tex:380-387`), the bound `(s - δ)(n - 6δ + 5k - 8)/4` vanishes and
`|E(G'')| = |E(G_δ)| = 66` while all standing hypotheses (`k ≥ 1`, `δ ≥ k + 1`, `s ≥ δ + 1`,
`n ≥ 2s - k + 6`, `n ≥ 6δ - 5k + 8`, `n ≡ k (mod 2)`) hold. -/
theorem case1_edge_equality_witness :
    (1 : ℕ) ≤ 1 ∧ 1 + 1 ≤ 2 ∧ 2 + 1 ≤ 5 ∧
    2 * 5 + 6 ≤ 15 + 1 ∧ 6 * 2 - 5 * 1 + 8 ≤ 15 ∧ Even (15 - 1) ∧
    (joinCliqueWithTriangle 5 (15 + 1 - 2 * 5 - 3) (5 - 1) 1).edgeFinset.card = 66 ∧
    (extremalCriticalGraph 15 2 1).edgeFinset.card = 66 := by
  refine ⟨le_rfl, by omega, by omega, by omega, by omega, ⟨7, by omega⟩, ?_, ?_⟩
  · rw [card_edgeFinset_joinCliqueWithTriangle]
    have h5 : (5 : ℕ).choose 2 = 10 := by decide
    simp [h5]
  · rw [card_edgeFinset_extremalCriticalGraph (by omega) (by omega)]
    have h11 : (11 : ℕ).choose 2 = 55 := by decide
    simp [h11]

/-- Joint non-vacuity witness for **Theorem 1.3**: for `n = 15`, `δ = 2`, `k = 1`, the extremal
graph `G = extremalCriticalGraph 15 2 1` satisfies every hypothesis of Theorem 1.3 (`2`-connected,
fractional `1`-factor-critical, `n = 15 ≥ max { 15, 19/3 }`, `n - k = 14` even, and
`|E(G)| ≥ |E(G_δ)|`) while failing `IsKFactorCritical 1`. -/
theorem theorem_1_3_extremal_witness :
    let V := Fin 2 ⊕ Σ i : Fin (2 - 1 + 2),
      Fin (triangleProfile (15 + 1 - 2 * 2 - 3) (2 - 1) 1 i)
    let G : SimpleGraph V := extremalCriticalGraph 15 2 1
    G.IsVertexConnected 2 ∧
    G.IsFractionalKFactorCritical 1 ∧
    Even (Fintype.card V - 1) ∧
    max ((6 * G.minDegree - 5 * 1 + 8 : ℕ) : ℝ)
        ((G.minDegree : ℝ) ^ 2 / 6 - ((1 : ℝ) / 3 - 3 / 2) * (G.minDegree : ℝ) +
          (1 : ℝ) ^ 2 / 6 - (1 : ℝ) / 2 + 4) ≤ (Fintype.card V : ℝ) ∧
    (extremalCriticalGraph (Fintype.card V) G.minDegree 1).edgeFinset.card ≤ G.edgeFinset.card ∧
    ¬ G.IsKFactorCritical 1 := by
  dsimp only
  have hcard : Fintype.card (Fin 2 ⊕ Σ i : Fin (2 - 1 + 2),
      Fin (triangleProfile (15 + 1 - 2 * 2 - 3) (2 - 1) 1 i)) = 15 :=
    card_extremalCriticalGraph_verts (by omega) (by omega)
  have hdeg : (extremalCriticalGraph 15 2 1).minDegree = 2 :=
    minDegree_extremalCriticalGraph (by omega) (by omega) (by omega)
  refine ⟨isVertexConnected_extremalCriticalGraph (by omega) (by omega),
    isFractionalKFactorCritical_extremalCriticalGraph (by omega) (by omega),
    ?_, ?_, ?_,
    not_isKFactorCritical_extremalCriticalGraph (by omega) (by omega) ⟨7, by omega⟩⟩
  · rw [hcard]; exact ⟨7, by omega⟩
  · rw [hcard, hdeg]
    norm_num
  · rw [hcard, hdeg]

end MainTheorem13

end Papers.arxiv_2605_27173
