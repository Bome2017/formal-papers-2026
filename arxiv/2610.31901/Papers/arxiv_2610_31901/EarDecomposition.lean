module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.MvPolynomial.MonomialIntegralClosure
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Card

/-!
# Maximal-Ideal Associated-Prime Indices and Generalized Ear Decompositions

This module defines the maximal-ideal associated-prime appearance indices (`\iota_{\mathrm{ord}}`,
`\iota_{\mathrm{int}}`), strong non-bipartiteness, leaf vertices, and generalized ear
decompositions for `arXiv:2610.31901`, and proves the bridge walk lemma (`lem_bridge_edge`).

## Main declarations

- `ordinaryMaximalIndex`, `integralMaximalIndex`: least `t ≥ 1` at which `idealOfVars V k` is an
  associated prime of `S ⧸ I(G)^t` and `S ⧸ \overline{I(G)^t}`, respectively.
- `IsStronglyNonBipartite`: strong non-bipartiteness.
- `isCycle_notMem_support_of_isLeaf`: no cycle passes through a `SimpleGraph.IsLeaf`.
- `GeneralizedEarDecomposition`, `GeneralizedEarDecomposition.IsOddBeginning`,
  `GeneralizedEarDecomposition.evenWalkCount`: generalized ear decompositions.
- `lem_bridge_edge`: every generalized ear decomposition of a connected graph contains the closed
  walk of length two along every bridge.

## Source correspondence

Formalizes Section 2, Section 3, and the bridge lemma of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):

- Section 2 (`VnumberIntegralClosures.tex:197`): `IsStronglyNonBipartite`.
- Section 3 (`VnumberIntegralClosures.tex:363-373`): `GeneralizedEarDecomposition`,
  `IsOddBeginning`, `evenWalkCount`.
- `\label{lem_bridge_edge}` (`VnumberIntegralClosures.tex:377-379`): `lem_bridge_edge`.
- Section 3 (`VnumberIntegralClosures.tex:420-425`): `ordinaryMaximalIndex`, `integralMaximalIndex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. First-Appearance Indices of the Homogeneous Maximal Ideal -/

section MaximalIdealIndices

variable {V k : Type*}

/-- The least power `t ≥ 1` for which the homogeneous maximal ideal `idealOfVars V k` is an
associated prime of `S ⧸ G.edgeIdeal k ^ t`. -/
noncomputable def ordinaryMaximalIndex [CommRing k] (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t)}

/-- Definitional unfolding of `ordinaryMaximalIndex`. -/
theorem ordinaryMaximalIndex_def [CommRing k] (G : SimpleGraph V) :
    ordinaryMaximalIndex (k := k) G = sInf {t : ℕ | 1 ≤ t ∧
      idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.edgeIdeal k ^ t)} := by
  rw [ordinaryMaximalIndex]

/-- The least power `t ≥ 1` for which the homogeneous maximal ideal `idealOfVars V k` is an
associated prime of `S ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal`. -/
noncomputable def integralMaximalIndex [CommRing k] (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧
    idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
      (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal)}

/-- Definitional unfolding of `integralMaximalIndex`. -/
theorem integralMaximalIndex_def [CommRing k] (G : SimpleGraph V) :
    integralMaximalIndex (k := k) G = sInf {t : ℕ | 1 ≤ t ∧
      idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal)} := by
  rw [integralMaximalIndex]

/-- Any witness `1 ≤ t` with `idealOfVars V k ∈ Ass(S ⧸ I(G)^t)` upper-bounds
`ordinaryMaximalIndex`. -/
theorem ordinaryMaximalIndex_le [CommRing k] {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (hmem : idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t)) :
    ordinaryMaximalIndex (k := k) G ≤ t := by
  rw [ordinaryMaximalIndex_def]
  exact Nat.sInf_le ⟨ht, hmem⟩

/-- A lower bound `n ≤ t` for all `t ≥ 1` with `idealOfVars V k ∈ Ass(S ⧸ I(G)^t)`, together with
existence of at least one such `t`, yields `n ≤ ordinaryMaximalIndex`. -/
theorem le_ordinaryMaximalIndex [CommRing k] {G : SimpleGraph V} {n : ℕ}
    (hex : ∃ t : ℕ, 1 ≤ t ∧ idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t))
    (hle : ∀ t : ℕ, 1 ≤ t → idealOfVars V k ∈
      associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ t) → n ≤ t) :
    n ≤ ordinaryMaximalIndex (k := k) G := by
  rw [ordinaryMaximalIndex_def]
  have hne : {t : ℕ | 1 ≤ t ∧
      idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ G.edgeIdeal k ^ t)}.Nonempty := hex
  have hmem := Nat.sInf_mem hne
  exact hle _ hmem.1 hmem.2

/-- Any witness `1 ≤ t` with `idealOfVars V k ∈ Ass(S ⧸ \overline{I(G)^t})` upper-bounds
`integralMaximalIndex`. -/
theorem integralMaximalIndex_le [CommRing k] {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (hmem : idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
      (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal)) :
    integralMaximalIndex (k := k) G ≤ t := by
  rw [integralMaximalIndex_def]
  exact Nat.sInf_le ⟨ht, hmem⟩

/-- A lower bound `n ≤ t` for all `t ≥ 1` with `idealOfVars V k ∈ Ass(S ⧸ \overline{I(G)^t})`,
together with existence of at least one such `t`, yields `n ≤ integralMaximalIndex`. -/
theorem le_integralMaximalIndex [CommRing k] {G : SimpleGraph V} {n : ℕ}
    (hex : ∃ t : ℕ, 1 ≤ t ∧ idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
      (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal))
    (hle : ∀ t : ℕ, 1 ≤ t → idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
      (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal) → n ≤ t) :
    n ≤ integralMaximalIndex (k := k) G := by
  rw [integralMaximalIndex_def]
  have hne : {t : ℕ | 1 ≤ t ∧
      idealOfVars V k ∈ associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal)}.Nonempty := hex
  have hmem := Nat.sInf_mem hne
  exact hle _ hmem.1 hmem.2

end MaximalIdealIndices

/-! ### 2. Strongly Non-Bipartite Graphs and Leaves -/

section StronglyNonBipartite

variable {V : Type*}

/-- A graph `G` is strongly non-bipartite if every connected component of `G` is non-bipartite. -/
def IsStronglyNonBipartite (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, ¬ (G.induce C.supp).IsBipartite

/-- Unfolding characterization for `IsStronglyNonBipartite`. -/
theorem isStronglyNonBipartite_iff (G : SimpleGraph V) :
    IsStronglyNonBipartite G ↔ ∀ C : G.ConnectedComponent, ¬ (G.induce C.supp).IsBipartite :=
  Iff.rfl

/-- A strongly non-bipartite graph on a nonempty vertex set is non-bipartite. -/
theorem IsStronglyNonBipartite.not_isBipartite [Nonempty V] {G : SimpleGraph V}
    (hG : IsStronglyNonBipartite G) : ¬ G.IsBipartite := by
  intro hbip
  obtain ⟨v₀⟩ := ‹Nonempty V›
  apply hG (G.connectedComponentMk v₀)
  obtain ⟨U, W, hUW⟩ := hbip.exists_isBipartiteWith
  refine IsBipartiteWith.isBipartite (G := G.induce (G.connectedComponentMk v₀).supp)
    (s := {x | x.1 ∈ U}) (t := {x | x.1 ∈ W}) ⟨?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hxU hxW ↦ hUW.disjoint.notMem_of_mem_left hxU hxW
  · intro x y hxy
    exact (hUW.mem_of_adj hxy).imp (fun h ↦ ⟨h.1, h.2⟩) (fun h ↦ ⟨h.1, h.2⟩)

/-- A connected graph is strongly non-bipartite if and only if it is non-bipartite. -/
theorem isStronglyNonBipartite_iff_not_isBipartite_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) : IsStronglyNonBipartite G ↔ ¬ G.IsBipartite := by
  have : Nonempty V := hconn.nonempty
  constructor
  · exact fun h ↦ h.not_isBipartite
  · intro hnb C hbip
    apply hnb
    have hsupp : C.supp = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true, ConnectedComponent.mem_supp_iff]
      obtain ⟨u, hu⟩ := C.nonempty_supp
      rw [ConnectedComponent.mem_supp_iff] at hu
      exact (ConnectedComponent.eq.mpr (hconn v u)).trans hu
    obtain ⟨U, W, hUW⟩ := hbip.exists_isBipartiteWith
    refine IsBipartiteWith.isBipartite (G := G)
      (s := Subtype.val '' U) (t := Subtype.val '' W) ⟨?_, ?_⟩
    · exact Set.disjoint_left.mpr fun x ⟨a, haU, hax⟩ ⟨b, hbW, hbx⟩ ↦
        hUW.disjoint.notMem_of_mem_left haU ((Subtype.ext (hax.trans hbx.symm)) ▸ hbW)
    · intro u v huv
      have hu : u ∈ C.supp := hsupp ▸ Set.mem_univ u
      have hv : v ∈ C.supp := hsupp ▸ Set.mem_univ v
      have hadj : (G.induce C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      rcases hUW.mem_of_adj hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩
      · exact Or.inr ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩

/-- Every vertex in a strongly non-bipartite graph has at least one neighbor (no isolated
vertices). -/
theorem IsStronglyNonBipartite.exists_adj {G : SimpleGraph V} (hG : IsStronglyNonBipartite G)
    (v : V) : ∃ u : V, G.Adj v u := by
  by_contra! hno
  apply hG (G.connectedComponentMk v)
  refine IsBipartiteWith.isBipartite (G := G.induce (G.connectedComponentMk v).supp)
    (s := Set.univ) (t := ∅) ⟨Set.disjoint_empty _, ?_⟩
  intro x y hxy
  have hreach_eq : ∀ {w : V} (p : G.Walk v w), v = w := by
    intro w p
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim (hno _ hadj)
  have hreach : G.Reachable v x.1 :=
    ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp x.2).symm
  obtain ⟨p⟩ := hreach
  have hxy' : G.Adj x.1 y.1 := hxy
  rw [← hreach_eq p] at hxy'
  exact False.elim (hno y.1 hxy')

/-- No cycle in `G` can pass through a leaf `w`. -/
theorem isCycle_notMem_support_of_isLeaf {G : SimpleGraph V} {w a : V} (hw : G.IsLeaf w)
    {c : G.Walk a a} (hc : c.IsCycle) : w ∉ c.support := by
  classical
  intro hmem
  let c' := c.rotate w hmem
  have hc' : c'.IsCycle := hc.rotate hmem
  obtain ⟨u, _, hu_uniq⟩ := hw
  have hsnd : c'.snd = u := hu_uniq c'.snd (c'.adj_snd hc'.not_nil)
  have hpen : c'.penultimate = u := by
    have hadj : G.Adj c'.penultimate w := Walk.adj_penultimate hc'.not_nil
    exact hu_uniq c'.penultimate hadj.symm
  exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)

end StronglyNonBipartite

/-! ### 3. Generalized Ear Decompositions and Bridge Lemma -/

section GeneralizedEar

variable {V : Type*}

/-- A generalized ear decomposition of a graph `G`: a non-nil closed initial walk `firstWalk`
together with a list `rest` of non-nil walks whose endpoints belong to earlier walks, such that
every vertex of `G` appears exactly once as an inner point. -/
structure GeneralizedEarDecomposition (G : SimpleGraph V) where
  /-- Base vertex of the initial closed walk. -/
  base : V
  /-- The initial closed walk. -/
  firstWalk : G.Walk base base
  /-- The initial walk has positive length. -/
  firstWalk_not_nil : ¬ firstWalk.Nil
  /-- Subsequent walks `(a, b, w)` in the ear decomposition. -/
  rest : List (Σ a b : V, G.Walk a b)
  /-- Each subsequent walk has positive length. -/
  rest_not_nil : ∀ w ∈ rest, ¬ w.2.2.Nil
  /-- Both endpoints of each subsequent walk belong to earlier walks. -/
  endpoints_earlier : ∀ i : Fin rest.length,
    let w := rest[i]
    (w.1 ∈ firstWalk.support ∨
      ∃ j : Fin i, w.1 ∈ (rest[j.1]'(Nat.lt_trans j.2 i.2)).2.2.support) ∧
    (w.2.1 ∈ firstWalk.support ∨
      ∃ j : Fin i, w.2.1 ∈ (rest[j.1]'(Nat.lt_trans j.2 i.2)).2.2.support)
  /-- All inner points across the decomposition are pairwise distinct. -/
  inner_nodup : (firstWalk.support.dropLast ++
    (rest.flatMap fun w ↦ w.2.2.support.tail.dropLast)).Nodup
  /-- Every vertex of `G` appears as an inner point. -/
  inner_cover : ∀ v : V, v ∈ firstWalk.support.dropLast ++
    (rest.flatMap fun w ↦ w.2.2.support.tail.dropLast)

/-- A generalized ear decomposition is odd-beginning if its initial walk is an odd cycle. -/
def GeneralizedEarDecomposition.IsOddBeginning {G : SimpleGraph V}
    (E : GeneralizedEarDecomposition G) : Prop :=
  E.firstWalk.IsCycle ∧ Odd E.firstWalk.length

/-- Unfolding characterization for `IsOddBeginning`. -/
theorem GeneralizedEarDecomposition.isOddBeginning_iff {G : SimpleGraph V}
    (E : GeneralizedEarDecomposition G) :
    E.IsOddBeginning ↔ E.firstWalk.IsCycle ∧ Odd E.firstWalk.length :=
  Iff.rfl

/-- The number of even-length walks in a generalized ear decomposition `E`. -/
def GeneralizedEarDecomposition.evenWalkCount {G : SimpleGraph V}
    (E : GeneralizedEarDecomposition G) : ℕ :=
  (if Even E.firstWalk.length then 1 else 0) +
    (E.rest.countP fun w ↦ decide (Even w.2.2.length))

/-- Definitional unfolding of `evenWalkCount`. -/
theorem GeneralizedEarDecomposition.evenWalkCount_def {G : SimpleGraph V}
    (E : GeneralizedEarDecomposition G) :
    E.evenWalkCount = (if Even E.firstWalk.length then 1 else 0) +
      (E.rest.countP fun w ↦ decide (Even w.2.2.length)) := by
  rw [GeneralizedEarDecomposition.evenWalkCount]

private lemma walk_length_pos_of_not_nil {G : SimpleGraph V} {a b : V}
    {w : G.Walk a b} (hw : ¬ w.Nil) : 0 < w.length := by
  cases w with
  | nil => exact False.elim (hw Walk.Nil.nil)
  | cons _ _ => simp

private lemma closed_walk_mem_dropLast {G : SimpleGraph V} {a b : V} (hab : a = b)
    (w : G.Walk a b) (hw : ¬ w.Nil) : a ∈ w.support.dropLast := by
  cases w with
  | nil => exact False.elim (hw Walk.Nil.nil)
  | cons hadj q =>
    cases q with
    | nil => exact False.elim (G.ne_of_adj hadj hab)
    | cons _ r =>
      rw [Walk.support_cons, Walk.support_cons, List.dropLast_cons_of_ne_nil]
      · exact List.mem_cons_self
      · simp

private lemma walk_eq_of_nil {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.Nil) :
    a = b := by
  cases hp
  rfl

private lemma walk_support_eq_cons_inner_snoc {G : SimpleGraph V} {a b : V}
    {w : G.Walk a b} (hw : ¬ w.Nil) :
    w.support = a :: (w.support.tail.dropLast ++ [b]) := by
  cases w with
  | nil => exact False.elim (hw Walk.Nil.nil)
  | cons hadj q =>
    rw [Walk.support_cons, List.tail_cons]
    have hne := Walk.support_ne_nil q
    conv_lhs => rw [← List.dropLast_append_getLast hne, Walk.getLast_support q]

private def prefixInner {G : SimpleGraph V} (E : GeneralizedEarDecomposition G) (k : ℕ) : List V :=
  E.firstWalk.support.dropLast ++
    ((E.rest.take k).flatMap fun w ↦ w.2.2.support.tail.dropLast)

private lemma mem_firstWalk_support_iff_dropLast {G : SimpleGraph V}
    (E : GeneralizedEarDecomposition G) {x : V} :
    x ∈ E.firstWalk.support ↔ x ∈ E.firstWalk.support.dropLast := by
  have hcons : E.firstWalk.support = E.firstWalk.support.dropLast ++ [E.base] := by
    have hne : E.firstWalk.support ≠ [] := Walk.support_ne_nil _
    have hlast : E.firstWalk.support.getLast hne = E.base := Walk.getLast_support _
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  have hbase : E.base ∈ E.firstWalk.support.dropLast :=
    closed_walk_mem_dropLast rfl E.firstWalk E.firstWalk_not_nil
  conv_lhs => rw [hcons]
  rw [List.mem_append, List.mem_singleton]
  exact ⟨fun hx ↦ hx.elim id fun h ↦ h ▸ hbase, Or.inl⟩

private lemma prefixInner_mono {G : SimpleGraph V} (E : GeneralizedEarDecomposition G)
    {j k : ℕ} (hjk : j ≤ k) : ∀ {x}, x ∈ prefixInner E j → x ∈ prefixInner E k := by
  intro x hx
  simp only [prefixInner, List.mem_append, List.mem_flatMap] at hx ⊢
  rcases hx with hx | ⟨w, hw, hx⟩
  · exact Or.inl hx
  · refine Or.inr ⟨w, ?_, hx⟩
    exact List.IsPrefix.mem hw (List.take_prefix_take_left hjk)

private lemma mem_support_of_walk_mem_prefixInner {G : SimpleGraph V}
    (E : GeneralizedEarDecomposition G) (k : ℕ) :
    (∀ x ∈ E.firstWalk.support, x ∈ prefixInner E k) ∧
      ∀ (j : Fin E.rest.length), j.1 < k →
        ∀ x ∈ E.rest[j].2.2.support, x ∈ prefixInner E k := by
  induction k with
  | zero =>
    refine ⟨fun x hx ↦ ?_, fun j hj ↦ False.elim (Nat.not_lt_zero _ hj)⟩
    exact List.mem_append_left _ ((mem_firstWalk_support_iff_dropLast E).mp hx)
  | succ k ih =>
    refine ⟨fun x hx ↦ prefixInner_mono E (Nat.le_succ k) (ih.1 x hx), fun j hj x hx ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact prefixInner_mono E (Nat.le_succ k) (ih.2 j hlt x hx)
    · have hw_nil : ¬ (E.rest[j]).2.2.Nil := E.rest_not_nil _ (List.getElem_mem j.2)
      have hdecomp := walk_support_eq_cons_inner_snoc hw_nil
      rw [hdecomp, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx | rfl
      · rcases (E.endpoints_earlier j).1 with h1 | ⟨j', hj'⟩
        · exact prefixInner_mono E (Nat.le_succ k) (ih.1 _ h1)
        · exact prefixInner_mono E (Nat.le_succ k)
            (ih.2 ⟨j'.1, Nat.lt_trans j'.2 j.2⟩ (Nat.lt_of_lt_of_eq j'.2 heq) _ hj')
      · simp only [prefixInner, List.mem_append, List.mem_flatMap]
        refine Or.inr ⟨E.rest[j], ?_, hx⟩
        rw [List.mem_iff_getElem]
        refine ⟨j.1, ?_, ?_⟩
        · simp only [List.length_take, lt_inf_iff]
          exact ⟨hj, j.2⟩
        · simp [List.getElem_take]
      · rcases (E.endpoints_earlier j).2 with h1 | ⟨j', hj'⟩
        · exact prefixInner_mono E (Nat.le_succ k) (ih.1 _ h1)
        · exact prefixInner_mono E (Nat.le_succ k)
            (ih.2 ⟨j'.1, Nat.lt_trans j'.2 j.2⟩ (Nat.lt_of_lt_of_eq j'.2 heq) _ hj')

private lemma prefixInner_disjoint_getElem {G : SimpleGraph V}
    (E : GeneralizedEarDecomposition G) (i : Fin E.rest.length) :
    List.Disjoint (prefixInner E i.1) (E.rest[i]).2.2.support.tail.dropLast := by
  have htake_split : E.rest = E.rest.take i.1 ++ E.rest[i] :: E.rest.drop (i.1 + 1) := by
    have h := (List.take_append_drop i.1 E.rest).symm
    rwa [← List.getElem_cons_drop i.2] at h
  have hnodup := E.inner_nodup
  rw [htake_split, List.flatMap_append, List.flatMap_cons] at hnodup
  rw [← List.append_assoc, List.nodup_append] at hnodup
  have h2 := hnodup.2.2
  intro x hx1 hx2
  exact h2 x hx1 x (List.mem_append_left _ hx2) rfl

private lemma walk_mem_A_of_edges_notMem {G : SimpleGraph V} {e : Sym2 V} {A : Set V}
    (hA : ∀ x y, G.Adj x y → s(x, y) ≠ e → (x ∈ A ↔ y ∈ A))
    {x y : V} (p : G.Walk x y) (hp : e ∉ p.edges) (hx : x ∈ A) :
    ∀ z ∈ p.support, z ∈ A := by
  induction p with
  | nil => simp [hx]
  | @cons u v w hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hp
    simp only [Walk.support_cons, List.mem_cons]
    have hv : v ∈ A := (hA u v hadj (Ne.symm hp.1)).mp hx
    rintro z (rfl | hz)
    · exact hx
    · exact ih hp.2 hv z hz

private lemma walk_decompose_crossing {G : SimpleGraph V} {A : Set V}
    {u v : V} (huv : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∉ A) → x = u ∧ y = v)
    (hvu : ∀ x y, G.Adj x y → (x ∉ A ∧ y ∈ A) → x = v ∧ y = u)
    {x y : V} (p : G.Walk x y) (hx : x ∈ A) (hy : y ∈ A)
    (hnot : ∃ z ∈ p.support, z ∉ A) :
    ∃ (p₁ : G.Walk x u) (h₁ : G.Adj u v) (q : G.Walk v v) (h₂ : G.Adj v u)
      (p₂ : G.Walk u y),
      p = p₁.append (Walk.cons h₁ (q.append (Walk.cons h₂ p₂))) ∧ ∀ z ∈ q.support, z ∉ A := by
  classical
  have hex_step : ∀ {a b : V} (r : G.Walk a b), a ∈ A → (∃ z ∈ r.support, z ∉ A) →
      ∃ (a' b' : V) (r₁ : G.Walk a a') (h : G.Adj a' b') (r₂ : G.Walk b' b),
        r = r₁.append (Walk.cons h r₂) ∧ a' ∈ A ∧ b' ∉ A := by
    intro a b r ha hr
    induction r with
    | nil =>
      obtain ⟨z, hz, hzn⟩ := hr
      rw [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact False.elim (hzn ha)
    | @cons c d w hadj q ih =>
      by_cases hd : d ∈ A
      · obtain ⟨z, hz, hzn⟩ := hr
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact False.elim (hzn ha)
        · obtain ⟨a', b', r₁, h, r₂, hq, ha', hb'⟩ := ih hd ⟨z, hz, hzn⟩
          exact ⟨a', b', Walk.cons hadj r₁, h, r₂, by rw [hq, Walk.cons_append], ha', hb'⟩
      · exact ⟨c, d, .nil, hadj, q, by simp, ha, hd⟩
  have hex_return : ∀ {a b : V} (r : G.Walk a b), a ∉ A → b ∈ A →
      ∃ (a' b' : V) (r₁ : G.Walk a a') (h : G.Adj a' b') (r₂ : G.Walk b' b),
        r = r₁.append (Walk.cons h r₂) ∧ (∀ z ∈ r₁.support, z ∉ A) ∧ a' ∉ A ∧ b' ∈ A := by
    intro a b r ha hb
    induction r with
    | nil => exact False.elim (ha hb)
    | @cons c d w hadj q ih =>
      by_cases hd : d ∈ A
      · exact ⟨c, d, .nil, hadj, q, by simp, by simp [ha], ha, hd⟩
      · obtain ⟨a', b', r₁, h, r₂, hq, hr₁, ha', hb'⟩ := ih hd hb
        refine ⟨a', b', Walk.cons hadj r₁, h, r₂, by rw [hq, Walk.cons_append], ?_, ha', hb'⟩
        intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact hr₁ z hz
  obtain ⟨a₁, b₁, p₁, h₁, pRest, hp_eq, ha₁, hb₁⟩ := hex_step p hx hnot
  obtain ⟨rfl, rfl⟩ := huv a₁ b₁ h₁ ⟨ha₁, hb₁⟩
  obtain ⟨a₂, b₂, q, h₂, p₂, hpRest_eq, hq_out, ha₂, hb₂⟩ := hex_return pRest hb₁ hy
  obtain ⟨rfl, rfl⟩ := hvu a₂ b₂ h₂ ⟨ha₂, hb₂⟩
  exact ⟨p₁, h₁, q, h₂, p₂, by rw [hp_eq, hpRest_eq], hq_out⟩

private lemma support_bridge_crossing {G : SimpleGraph V} {x u v y : V}
    (p₁ : G.Walk x u) (h₁ : G.Adj u v) (q : G.Walk v v) (h₂ : G.Adj v u) (p₂ : G.Walk u y) :
    (p₁.append (Walk.cons h₁ (q.append (Walk.cons h₂ p₂)))).support =
      p₁.support ++ q.support ++ p₂.support := by
  rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_append,
    Walk.support_cons, List.tail_cons, List.append_assoc]

private lemma tail_dropLast_bridge_crossing {G : SimpleGraph V} {x u v y : V}
    (p₁ : G.Walk x u) (h₁ : G.Adj u v) (q : G.Walk v v) (h₂ : G.Adj v u) (p₂ : G.Walk u y) :
    (p₁.append (Walk.cons h₁ (q.append (Walk.cons h₂ p₂)))).support.tail.dropLast =
      p₁.support.tail ++ q.support ++ p₂.support.dropLast := by
  rw [support_bridge_crossing]
  have hp1 : p₁.support ≠ [] := Walk.support_ne_nil p₁
  have hp2 : p₂.support ≠ [] := Walk.support_ne_nil p₂
  rw [List.append_assoc, List.tail_append_of_ne_nil hp1, ← List.append_assoc,
    List.dropLast_append_of_ne_nil hp2]

private lemma count_ge_two_of_non_nil_closed {G : SimpleGraph V} [DecidableEq V] {v : V}
    {q : G.Walk v v} (hq : ¬ q.Nil) : 2 ≤ q.support.count v := by
  cases q with
  | nil => exact False.elim (hq Walk.Nil.nil)
  | cons hadj r =>
    rw [Walk.support_cons, List.count_cons_self]
    have hv : v ∈ r.support := Walk.end_mem_support r
    have h1 : 1 ≤ r.support.count v := List.count_pos_iff.mpr hv
    omega

private lemma mem_tail_of_not_nil {G : SimpleGraph V} {x u : V} {p : G.Walk x u} (hp : ¬ p.Nil) :
    u ∈ p.support.tail := by
  cases p with
  | nil => exact False.elim (hp Walk.Nil.nil)
  | cons hadj q =>
    rw [Walk.support_cons, List.tail_cons]
    exact Walk.end_mem_support q

private lemma mem_dropLast_of_not_nil {G : SimpleGraph V} {u y : V} {p : G.Walk u y}
    (hp : ¬ p.Nil) : u ∈ p.support.dropLast := by
  cases p with
  | nil => exact False.elim (hp Walk.Nil.nil)
  | cons hadj q =>
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]
    exact List.mem_cons_self

private lemma bridge_partition_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {e : Sym2 V} (he : G.IsBridge e) (base : V) :
    ∃ (u v : V), e = s(u, v) ∧ G.Adj u v ∧
      (G.deleteEdges {e}).Reachable base u ∧ ¬ (G.deleteEdges {e}).Reachable base v := by
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := (he.reachable_iff_adj).mp (hconn a b)
  have hno : ¬ (G.deleteEdges {s(a, b)}).Reachable a b := isBridge_iff.mp he
  let A : Set V := {x | (G.deleteEdges {s(a, b)}).Reachable base x}
  have hclosed : ∀ x y, G.Adj x y → s(x, y) ≠ s(a, b) → (x ∈ A ↔ y ∈ A) := by
    intro x y hxy hne
    have hadj_del : (G.deleteEdges {s(a, b)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, hne⟩
    exact ⟨fun hx ↦ hx.trans hadj_del.reachable, fun hy ↦ hy.trans hadj_del.symm.reachable⟩
  have hnot_both : ¬ (a ∈ A ∧ b ∈ A) := by
    rintro ⟨ha, hb⟩
    exact hno (ha.symm.trans hb)
  have hor : a ∈ A ∨ b ∈ A := by
    by_contra! hneither
    obtain ⟨p⟩ := hconn base a
    have hmem : a ∈ A := by
      clear hnot_both
      have hex : ∃ z ∈ p.support, z ∉ A := ⟨a, Walk.end_mem_support p, hneither.1⟩
      have step : ∀ {x y : V} (r : G.Walk x y), x ∈ A → (∃ z ∈ r.support, z ∉ A) →
          ∃ x' y', G.Adj x' y' ∧ x' ∈ A ∧ y' ∉ A := by
        intro x y r hx hr
        induction r with
        | nil =>
          obtain ⟨z, hz, hzn⟩ := hr
          rw [Walk.support_nil, List.mem_singleton] at hz
          exact False.elim (hzn (hz ▸ hx))
        | @cons u v w hadj q ih =>
          by_cases hv : v ∈ A
          · obtain ⟨z, hz, hzn⟩ := hr
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact False.elim (hzn hx)
            · exact ih hv ⟨z, hz, hzn⟩
          · exact ⟨u, v, hadj, hx, hv⟩
      obtain ⟨x', y', hxy, hx', hy'⟩ := step p (SimpleGraph.Reachable.refl base) hex
      have hne_s : s(x', y') = s(a, b) := by
        by_contra hne
        exact hy' ((hclosed x' y' hxy hne).mp hx')
      rw [Sym2.eq_iff] at hne_s
      rcases hne_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hneither.1 hx')
      · exact False.elim (hneither.2 hx')
    exact hneither.1 hmem
  rcases hor with ha | hb
  · exact ⟨a, b, rfl, hab, ha, fun hb ↦ hnot_both ⟨ha, hb⟩⟩
  · exact ⟨b, a, Sym2.eq_swap, hab.symm, hb, fun ha ↦ hnot_both ⟨ha, hb⟩⟩

/-- **Bridge Lemma**:
In a connected graph `G`, every generalized ear decomposition contains the closed walk of length two
along every bridge `e`. -/
theorem lem_bridge_edge {G : SimpleGraph V} (hconn : G.Connected) {e : Sym2 V}
    (he : G.IsBridge e) (E : GeneralizedEarDecomposition G) :
    (E.firstWalk.length = 2 ∧ e ∈ E.firstWalk.edges) ∨
      ∃ w ∈ E.rest, w.1 = w.2.1 ∧ w.2.2.length = 2 ∧ e ∈ w.2.2.edges := by
  classical
  obtain ⟨u, v, rfl, huv, huA, hvA⟩ := bridge_partition_of_connected hconn he E.base
  let H := G.deleteEdges {s(u, v)}
  let A : Set V := {x | H.Reachable E.base x}
  have hclosed : ∀ x y, G.Adj x y → s(x, y) ≠ s(u, v) → (x ∈ A ↔ y ∈ A) := by
    intro x y hxy hne
    have hadj_del : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, hne⟩
    exact ⟨fun hx ↦ hx.trans hadj_del.reachable, fun hy ↦ hy.trans hadj_del.symm.reachable⟩
  have hcross_uv : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∉ A) → x = u ∧ y = v := by
    intro x y hxy ⟨hx, hy⟩
    have heq : s(x, y) = s(u, v) := by
      by_contra hne
      exact hy ((hclosed x y hxy hne).mp hx)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hy huA)
  have hcross_vu : ∀ x y, G.Adj x y → (x ∉ A ∧ y ∈ A) → x = v ∧ y = u := by
    intro x y hxy ⟨hx, hy⟩
    have heq : s(x, y) = s(u, v) := by
      by_contra hne
      exact hx ((hclosed x y hxy hne).mpr hy)
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hx huA)
    · exact ⟨rfl, rfl⟩
  by_cases hfirst : s(u, v) ∈ E.firstWalk.edges
  · refine Or.inl ⟨?_, hfirst⟩
    rcases Nat.lt_trichotomy E.firstWalk.length 2 with hlt | heq | hgt
    · have hpos : 0 < E.firstWalk.length := walk_length_pos_of_not_nil E.firstWalk_not_nil
      have hlen1 : E.firstWalk.length = 1 := by omega
      cases hfw : E.firstWalk with
      | nil => simp [hfw] at hpos
      | cons hadj r =>
        rw [hfw, Walk.length_cons] at hlen1
        cases r with
        | nil => exact False.elim (G.ne_of_adj hadj rfl)
        | cons _ _ => simp at hlen1
    · exact heq
    · have hpath : E.firstWalk.dropLast.IsPath := by
        rw [Walk.isPath_def, Walk.support_dropLast]
        · exact E.inner_nodup.sublist (List.sublist_append_left _ _)
        · exact E.firstWalk_not_nil
      have hcyc : E.firstWalk.IsCycle :=
        Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hpath, hgt⟩
      exact False.elim (he.notMem_edges_of_isCycle hcyc hfirst)
  · right
    have hfirst_A : ∀ z ∈ E.firstWalk.support, z ∈ A :=
      walk_mem_A_of_edges_notMem hclosed E.firstWalk hfirst (SimpleGraph.Reachable.refl E.base)
    have hex_i : ∃ i : Fin E.rest.length, s(u, v) ∈ E.rest[i].2.2.edges := by
      by_contra! hnone
      have hall_A : ∀ k (j : Fin E.rest.length), j.1 < k →
          ∀ z ∈ E.rest[j].2.2.support, z ∈ A := by
        intro k
        induction k with
        | zero => intro j hj; exact False.elim (Nat.not_lt_zero _ hj)
        | succ k ih =>
          intro j hj z hz
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact ih j hlt z hz
          · have hstart : E.rest[j].1 ∈ A := by
              rcases (E.endpoints_earlier j).1 with h1 | ⟨j', hj'⟩
              · exact hfirst_A _ h1
              · exact ih ⟨j'.1, Nat.lt_trans j'.2 j.2⟩ (Nat.lt_of_lt_of_eq j'.2 heq) _ hj'
            exact walk_mem_A_of_edges_notMem hclosed E.rest[j].2.2 (hnone j) hstart z hz
      have hv_in := E.inner_cover v
      rw [List.mem_append, List.mem_flatMap] at hv_in
      rcases hv_in with hv1 | ⟨w, hw, hvw⟩
      · exact hvA (hfirst_A v (List.dropLast_subset _ hv1))
      · obtain ⟨i, hi_lt, hi⟩ := List.mem_iff_getElem.mp hw
        subst hi
        exact hvA (hall_A E.rest.length ⟨i, hi_lt⟩ hi_lt v
          (List.tail_subset _ (List.dropLast_subset _ hvw)))
    have hex_n : ∃ n : ℕ, ∃ h : n < E.rest.length, s(u, v) ∈ (E.rest[n]'h).2.2.edges := by
      obtain ⟨i, hi⟩ := hex_i
      exact ⟨i.1, i.2, hi⟩
    let i₀ := Nat.find hex_n
    have hi₀_spec := Nat.find_spec hex_n
    let hlen : i₀ < E.rest.length := hi₀_spec.1
    let W := E.rest[i₀]'hlen
    have hW_edge : s(u, v) ∈ W.2.2.edges := hi₀_spec.2
    have hlt_not : ∀ j : ℕ, ∀ hj : j < i₀,
        s(u, v) ∉ (E.rest[j]'(Nat.lt_trans hj hlen)).2.2.edges := fun j hj hmem ↦
      Nat.find_min hex_n hj ⟨Nat.lt_trans hj hlen, hmem⟩
    have hearlier_A : ∀ k : ℕ, (hk : k ≤ i₀) → ∀ j : ℕ, ∀ hj : j < k,
        ∀ z ∈ (E.rest[j]'(Nat.lt_trans (Nat.lt_of_lt_of_le hj hk) hlen)).2.2.support,
          z ∈ A := by
      intro k hk
      induction k with
      | zero => intro j hj; exact False.elim (Nat.not_lt_zero _ hj)
      | succ k ih =>
        intro j hj z hz
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact ih (Nat.le_of_lt hk) j hlt z hz
        · have hj_lt : j < i₀ := Nat.lt_of_lt_of_le hj hk
          have hstart : (E.rest[j]'(Nat.lt_trans hj_lt hlen)).1 ∈ A := by
            rcases (E.endpoints_earlier ⟨j, Nat.lt_trans hj_lt hlen⟩).1 with h1 | ⟨j', hj'⟩
            · exact hfirst_A _ h1
            · exact ih (Nat.le_of_lt hk) j'.1 (Nat.lt_of_lt_of_eq j'.2 heq) _ hj'
          exact walk_mem_A_of_edges_notMem hclosed _ (hlt_not j hj_lt) hstart z hz
    have hxA : W.1 ∈ A := by
      rcases (E.endpoints_earlier ⟨i₀, hlen⟩).1 with h1 | ⟨j', hj'⟩
      · exact hfirst_A _ h1
      · exact hearlier_A i₀ le_rfl j'.1 j'.2 _ hj'
    have hyA : W.2.1 ∈ A := by
      rcases (E.endpoints_earlier ⟨i₀, hlen⟩).2 with h1 | ⟨j', hj'⟩
      · exact hfirst_A _ h1
      · exact hearlier_A i₀ le_rfl j'.1 j'.2 _ hj'
    have hx_inner : W.1 ∈ prefixInner E i₀ := by
      rcases (E.endpoints_earlier ⟨i₀, hlen⟩).1 with h1 | ⟨j', hj'⟩
      · exact (mem_support_of_walk_mem_prefixInner E i₀).1 _ h1
      · exact (mem_support_of_walk_mem_prefixInner E i₀).2
          ⟨j'.1, Nat.lt_trans j'.2 hlen⟩ j'.2 _ hj'
    have hy_inner : W.2.1 ∈ prefixInner E i₀ := by
      rcases (E.endpoints_earlier ⟨i₀, hlen⟩).2 with h1 | ⟨j', hj'⟩
      · exact (mem_support_of_walk_mem_prefixInner E i₀).1 _ h1
      · exact (mem_support_of_walk_mem_prefixInner E i₀).2
          ⟨j'.1, Nat.lt_trans j'.2 hlen⟩ j'.2 _ hj'
    have hv_supp : v ∈ W.2.2.support :=
      Walk.fst_mem_support_of_mem_edges W.2.2 (by rwa [Sym2.eq_swap])
    obtain ⟨p₁, h₁, q, h₂, p₂, hW_eq, _⟩ :=
      walk_decompose_crossing hcross_uv hcross_vu W.2.2 hxA hyA ⟨v, hv_supp, hvA⟩
    have hnodup_td : W.2.2.support.tail.dropLast.Nodup := by
      have h := E.inner_nodup
      rw [List.nodup_append] at h
      have hflat := h.2.1
      have hsub : List.Sublist W.2.2.support.tail.dropLast
          (E.rest.flatMap fun w ↦ w.2.2.support.tail.dropLast) := by
        have hmem : W ∈ E.rest := List.getElem_mem hlen
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
        rw [hl, List.flatMap_append, List.flatMap_cons]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      exact hflat.sublist hsub
    have hdisj : List.Disjoint (prefixInner E i₀) W.2.2.support.tail.dropLast :=
      prefixInner_disjoint_getElem E ⟨i₀, hlen⟩
    have htd_eq : W.2.2.support.tail.dropLast =
        p₁.support.tail ++ q.support ++ p₂.support.dropLast := by
      rw [hW_eq]
      exact tail_dropLast_bridge_crossing p₁ h₁ q h₂ p₂
    have hq_nil : q.Nil := by
      by_contra hq
      have hcnt : 2 ≤ (p₁.support.tail ++ q.support ++ p₂.support.dropLast).count v := by
        rw [List.count_append, List.count_append]
        have := count_ge_two_of_non_nil_closed hq
        omega
      rw [← htd_eq] at hcnt
      have hle1 : W.2.2.support.tail.dropLast.count v ≤ 1 :=
        List.nodup_iff_count_le_one.mp hnodup_td v
      omega
    have hp1_nil : p₁.Nil := by
      by_contra hp1
      have hu_mem : u ∈ p₁.support.tail := mem_tail_of_not_nil hp1
      have hu_td : u ∈ W.2.2.support.tail.dropLast := by
        rw [htd_eq]
        exact List.mem_append_left _ (List.mem_append_left _ hu_mem)
      by_cases hp2 : p₂.Nil
      · have hyu : W.2.1 = u := (walk_eq_of_nil hp2).symm
        exact hdisj (hyu ▸ hy_inner) hu_td
      · have hu_mem2 : u ∈ p₂.support.dropLast := mem_dropLast_of_not_nil hp2
        have hcnt1 : 1 ≤ p₁.support.tail.count u := List.count_pos_iff.mpr hu_mem
        have hcnt2 : 1 ≤ p₂.support.dropLast.count u := List.count_pos_iff.mpr hu_mem2
        have hcnt : 2 ≤ W.2.2.support.tail.dropLast.count u := by
          rw [htd_eq, List.count_append, List.count_append]
          omega
        have hle1 := List.nodup_iff_count_le_one.mp hnodup_td u
        omega
    have hp2_nil : p₂.Nil := by
      by_contra hp2
      have hxu : W.1 = u := walk_eq_of_nil hp1_nil
      have hu_td : u ∈ W.2.2.support.tail.dropLast := by
        rw [htd_eq]
        exact List.mem_append_right _ (mem_dropLast_of_not_nil hp2)
      exact hdisj (hxu ▸ hx_inner) hu_td
    have hxu : W.1 = u := walk_eq_of_nil hp1_nil
    have hyu : W.2.1 = u := (walk_eq_of_nil hp2_nil).symm
    have hlen_W : W.2.2.length = 2 := by
      rw [hW_eq, Walk.length_append, Walk.length_cons, Walk.length_append, Walk.length_cons]
      have h1 : p₁.length = 0 := Walk.length_eq_zero_iff.mpr hp1_nil
      have hq0 : q.length = 0 := Walk.length_eq_zero_iff.mpr hq_nil
      have h2 : p₂.length = 0 := Walk.length_eq_zero_iff.mpr hp2_nil
      omega
    exact ⟨W, List.getElem_mem hlen, hxu.trans hyu.symm, hlen_W, hW_edge⟩

end GeneralizedEar

end Papers.arxiv_2610_31901
