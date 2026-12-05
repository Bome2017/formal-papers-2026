module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingcheng Zeng, Yumei Xue, Cheng Zeng,
   Dehui Wang, "Secure Domination in Odd-order Sierpinski Graphs", arXiv:2610.28222 (v1),
   https://arxiv.org/abs/2610.28222. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.PerfectCode
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2610_28222.Defs

import Mathlib.Tactic.FinCases

/-!
# 1-Codes and 1-Perfect Codes in Sierpiński Graphs

This module binds the paper's `1`-codes and `1`-perfect codes and the recursive code families
$P_i^m$, $R^m$, $B_i^m$, $A^m$ (`\label{lem:codes}` and `\label{cor:code-size}`) directly to
canonical `PaperLib` carriers and theorems:

- `SimpleGraph.IsTwoPacking` (`PaperLib.Combinatorics.Domination.Packing`)
- `SimpleGraph.IsPerfectCode` (`PaperLib.Combinatorics.Domination.PerfectCode`)
- `SimpleGraph.IsPerfectCode.isTwoPacking`
  (`PaperLib.Combinatorics.Domination.PerfectDomination`)
- `SimpleGraph.sierpinskiOddPerfectCode`, `SimpleGraph.sierpinskiOddInnerCode`,
  `SimpleGraph.sierpinskiEvenAlmostCode`, `SimpleGraph.sierpinskiEvenFullCode`,
  `SimpleGraph.exists_isPerfectCode_sierpinskiGraph_top_of_odd`,
  `SimpleGraph.exists_isTwoPacking_sierpinskiGraph_top_of_even`,
  `SimpleGraph.card_eq_of_isTwoPacking_sierpinskiGraph_top_even`,
  `SimpleGraph.card_eq_of_isPerfectCode_sierpinskiGraph_top_odd`
  (`PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.PerfectCode`).

## Source correspondence

Formalizes Section 4.1 (`\label{lem:codes}` and `\label{cor:code-size}`) of
`Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2610_28222

/-! ### 1. 1-Codes and 1-Perfect Codes (`SimpleGraph.IsTwoPacking` / `SimpleGraph.IsPerfectCode`) -/

/-- A vertex set `C` is a `1`-code in `G` iff any two distinct vertices in `C` have graph
distance at least `3` (equivalently `G.IsTwoPacking C` in connected graphs). -/
public abbrev IsOneCode {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop :=
  C.Pairwise fun x y ↦ 3 ≤ G.dist x y

theorem isOneCode_def {V : Type*} (G : SimpleGraph V) :
    IsOneCode G = fun C ↦ C.Pairwise fun x y ↦ 3 ≤ G.dist x y := by
  unfold IsOneCode; rfl

theorem isOneCode_iff {V : Type*} (G : SimpleGraph V) (C : Set V) :
    IsOneCode G C ↔ C.Pairwise fun x y ↦ 3 ≤ G.dist x y :=
  Iff.rfl

theorem isOneCode_iff_isTwoPacking {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (C : Set V) :
    IsOneCode G C ↔ G.IsTwoPacking C := by
  rw [isOneCode_iff, SimpleGraph.isTwoPacking_iff_three_le_edist]
  refine ⟨fun h x hx y hy hne ↦ ?_, fun h x hx y hy hne ↦ ?_⟩
  · dsimp only
    rw [← (hconn x y).coe_dist_eq_edist]
    exact_mod_cast h hx hy hne
  · have hed := h hx hy hne
    dsimp only at hed
    rw [← (hconn x y).coe_dist_eq_edist] at hed
    exact_mod_cast hed

theorem isOneCode_empty {V : Type*} (G : SimpleGraph V) : IsOneCode G ∅ := by
  simp [isOneCode_iff]

theorem IsOneCode.mono {V : Type*} {G : SimpleGraph V} {C D : Set V}
    (hD : IsOneCode G D) (hCD : C ⊆ D) : IsOneCode G C :=
  Set.Pairwise.mono hCD hD

theorem IsOneCode.isIndepSet {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hC : IsOneCode G C) : G.IsIndepSet C := by
  intro x hx y hy hne hadj
  have hdist : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have h3 : 3 ≤ G.dist x y := hC hx hy hne
  omega

/-- For reachable vertices `x` and `y`, `3 ≤ G.dist x y` holds iff their closed neighborhoods
are disjoint. -/
theorem three_le_dist_iff_disjoint_closedNeighborSet {V : Type*} {G : SimpleGraph V}
    {x y : V} (hr : G.Reachable x y) :
    3 ≤ G.dist x y ↔ Disjoint (G.closedNeighborSet x) (G.closedNeighborSet y) := by
  by_cases hne : x = y
  · subst hne
    constructor
    · intro h
      simp at h
    · intro hdisj
      exact absurd (Set.disjoint_left.mp hdisj
        (G.self_mem_closedNeighborSet x) (G.self_mem_closedNeighborSet x)) id
  · rw [SimpleGraph.disjoint_closedNeighborSet_iff_three_le_edist hne, ← hr.coe_dist_eq_edist]
    exact Nat.cast_le.symm

/-- In a connected finite graph, `3 ≤ G.dist x y` holds iff the closed neighbor finsets of `x`
and `y` are disjoint. -/
theorem three_le_dist_iff_disjoint_closedNeighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (x y : V) :
    3 ≤ G.dist x y ↔ Disjoint (G.closedNeighborFinset x) (G.closedNeighborFinset y) := by
  rw [three_le_dist_iff_disjoint_closedNeighborSet (hconn x y), ← Finset.disjoint_coe,
    SimpleGraph.coe_closedNeighborFinset, SimpleGraph.coe_closedNeighborFinset]

theorem isOneCode_iff_pairwiseDisjoint_closedNeighborSet {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (C : Set V) :
    IsOneCode G C ↔ C.PairwiseDisjoint G.closedNeighborSet :=
  (isOneCode_iff_isTwoPacking hconn C).trans (SimpleGraph.isTwoPacking_iff G C)

theorem isOneCode_coe_iff_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (C : Finset V) :
    IsOneCode G (C : Set V) ↔ (C : Set V).PairwiseDisjoint G.closedNeighborFinset :=
  (isOneCode_iff_isTwoPacking hconn (C : Set V)).trans
    (SimpleGraph.isTwoPacking_coe_iff_pairwiseDisjoint C)

theorem disjoint_closedNeighborFinset_of_isOneCode {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {C : Set V} (hC : IsOneCode G C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    Disjoint (G.closedNeighborFinset x) (G.closedNeighborFinset y) :=
  SimpleGraph.disjoint_closedNeighborFinset_of_isTwoPacking
    ((isOneCode_iff_isTwoPacking hconn C).mp hC) hx hy hne

/-- A `1`-perfect code in `G`, bound directly to canonical `SimpleGraph.IsPerfectCode G C`. -/
public abbrev IsOnePerfectCode {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop :=
  G.IsPerfectCode C

theorem isOnePerfectCode_iff_existsUnique {V : Type*} {G : SimpleGraph V}
    (C : Set V) :
    IsOnePerfectCode G C ↔ ∀ v : V, ∃! c, c ∈ C ∧ v ∈ G.closedNeighborSet c :=
  SimpleGraph.isPerfectCode_iff_existsUnique_closedNeighborSet

theorem isOnePerfectCode_coe_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) :
    IsOnePerfectCode G (C : Set V) ↔
      (C : Set V).PairwiseDisjoint G.closedNeighborFinset ∧
        C.biUnion G.closedNeighborFinset = Finset.univ :=
  SimpleGraph.isPerfectCode_coe_iff C

theorem existsUnique_closedNeighborFinset_of_isOneCode_biUnion {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected) {B T : Finset V}
    (hcode : IsOneCode G (B : Set V)) (hcov : B.biUnion G.closedNeighborFinset = T)
    {v : V} (hv : v ∈ T) :
    ∃! c, c ∈ B ∧ v ∈ G.closedNeighborFinset c :=
  SimpleGraph.existsUnique_closedNeighborFinset_of_isTwoPacking_biUnion
    ((isOneCode_iff_isTwoPacking hconn (B : Set V)).mp hcode) hcov hv

/-! ### 2. Recursive Code Families and Existence / Cardinality Theorems (`lem:codes`,
  `cor:code-size`) -/

/-- For odd `m ≥ 1`, the `1`-perfect code `P_i^m` in `sierpinskiGraph k m`. -/
public abbrev oddPerfectCode (k m : ℕ) (i : Fin k) : Finset (Fin m → Fin k) :=
  SimpleGraph.sierpinskiOddPerfectCode k m i

/-- For odd `m ≥ 1`, the `1`-code `R^m` in `sierpinskiGraph k m`. -/
public abbrev oddInnerCode (k m : ℕ) : Finset (Fin m → Fin k) :=
  SimpleGraph.sierpinskiOddInnerCode k m

/-- For even `m ≥ 2`, the `1`-code `B_i^m` in `sierpinskiGraph k m`. -/
public abbrev evenAlmostCode (k m : ℕ) (i : Fin k) : Finset (Fin m → Fin k) :=
  SimpleGraph.sierpinskiEvenAlmostCode k m i

/-- For even `m ≥ 2`, the `1`-perfect code `A^m` in `sierpinskiGraph k m`. -/
public abbrev evenFullCode (k m : ℕ) : Finset (Fin m → Fin k) :=
  SimpleGraph.sierpinskiEvenFullCode k m

theorem oddPerfectCode_isOnePerfectCode {k m : ℕ} (hm : Odd m) (i : Fin k) :
    IsOnePerfectCode (sierpinskiGraph k m) (oddPerfectCode k m i : Set (Fin m → Fin k)) :=
  SimpleGraph.sierpinskiOddPerfectCode_isPerfectCode hm i

theorem extremeVertex_mem_oddPerfectCode {k m : ℕ} (hm : Odd m) (i : Fin k) :
    extremeVertex k m i ∈ oddPerfectCode k m i :=
  SimpleGraph.sierpinskiExtreme_mem_sierpinskiOddPerfectCode hm i

theorem eq_extremeVertex_of_mem_oddPerfectCode {k m : ℕ} (hm : Odd m) (i : Fin k)
    {x : Fin m → Fin k} (hx : x ∈ oddPerfectCode k m i) (hext : IsExtremeVertex k m x) :
    x = extremeVertex k m i :=
  SimpleGraph.eq_sierpinskiExtreme_of_mem_sierpinskiOddPerfectCode hm i hx hext

theorem evenAlmostCode_isTwoPacking {k m : ℕ} (hm : 1 ≤ m) (he : Even m) (i : Fin k) :
    (sierpinskiGraph k m).IsTwoPacking (evenAlmostCode k m i : Set (Fin m → Fin k)) :=
  SimpleGraph.sierpinskiEvenAlmostCode_isTwoPacking hm he i

theorem evenAlmostCode_isOneCode {k m : ℕ} [NeZero k] (hm : 1 ≤ m) (he : Even m) (i : Fin k) :
    IsOneCode (sierpinskiGraph k m) (evenAlmostCode k m i : Set (Fin m → Fin k)) :=
  (isOneCode_iff_isTwoPacking (sierpinskiGraph_connected k m) _).mpr
    (evenAlmostCode_isTwoPacking hm he i)

theorem not_isExtremeVertex_of_mem_evenAlmostCode {k m : ℕ} (hm : 1 ≤ m) (he : Even m)
    (i : Fin k) {x : Fin m → Fin k} (hx : x ∈ evenAlmostCode k m i) :
    ¬ IsExtremeVertex k m x :=
  SimpleGraph.notMem_sierpinskiExtremeSet_of_mem_sierpinskiEvenAlmostCode hm he i hx

theorem biUnion_closedNeighborFinset_evenAlmostCode {k m : ℕ} (hm : 1 ≤ m)
    (he : Even m) (i : Fin k) :
    (evenAlmostCode k m i).biUnion (sierpinskiGraph k m).closedNeighborFinset =
      Finset.univ.erase (extremeVertex k m i) :=
  SimpleGraph.biUnion_closedNeighborFinset_sierpinskiEvenAlmostCode hm he i

/-- Part (1) of Lemma `lem:codes` (`\cite{GKM2005}`): for odd `m ≥ 1` and `i : Fin k`,
`sierpinskiGraph k m` admits a `1`-perfect code `P_i^m` whose unique extreme vertex is `i^m`. -/
theorem lem_codes_odd {k m : ℕ} (hm : Odd m) (i : Fin k) :
    ∃ P : Finset (Fin m → Fin k),
      IsOnePerfectCode (sierpinskiGraph k m) (P : Set (Fin m → Fin k)) ∧
      extremeVertex k m i ∈ P ∧
      (∀ x ∈ P, IsExtremeVertex k m x → x = extremeVertex k m i) :=
  SimpleGraph.exists_isPerfectCode_sierpinskiGraph_top_of_odd hm i

/-- Part (2) of Lemma `lem:codes` (`\cite{GKM2005}`): for even `m ≥ 2` and `i : Fin k`,
`sierpinskiGraph k m` admits a `1`-code `B_i^m` containing no extreme vertex whose closed
neighborhoods partition `V \ {i^m}`. -/
theorem lem_codes_even {k m : ℕ} [NeZero k] (hm : 1 ≤ m) (he : Even m) (i : Fin k) :
    ∃ B : Finset (Fin m → Fin k),
      (sierpinskiGraph k m).IsTwoPacking (B : Set (Fin m → Fin k)) ∧
      IsOneCode (sierpinskiGraph k m) (B : Set (Fin m → Fin k)) ∧
      (∀ x ∈ B, ¬ IsExtremeVertex k m x) ∧
      (B.biUnion (sierpinskiGraph k m).closedNeighborFinset =
        Finset.univ.erase (extremeVertex k m i)) :=
  ⟨evenAlmostCode k m i, evenAlmostCode_isTwoPacking hm he i,
    evenAlmostCode_isOneCode hm he i,
    fun _ hx ↦ not_isExtremeVertex_of_mem_evenAlmostCode hm he i hx,
    biUnion_closedNeighborFinset_evenAlmostCode hm he i⟩

/-- Lemma `lem:codes` (`\cite{GKM2005}`): existence of the codes `P_i^m` (odd `m`) and `B_i^m`
(even `m`) in `sierpinskiGraph k m`. -/
theorem lem_codes {k m : ℕ} [NeZero k] (hm : 1 ≤ m) (i : Fin k) :
    (Odd m → ∃ P : Finset (Fin m → Fin k),
      IsOnePerfectCode (sierpinskiGraph k m) (P : Set (Fin m → Fin k)) ∧
      extremeVertex k m i ∈ P ∧
      (∀ x ∈ P, IsExtremeVertex k m x → x = extremeVertex k m i)) ∧
    (Even m → ∃ B : Finset (Fin m → Fin k),
      IsOneCode (sierpinskiGraph k m) (B : Set (Fin m → Fin k)) ∧
      (∀ x ∈ B, ¬ IsExtremeVertex k m x) ∧
      (B.biUnion (sierpinskiGraph k m).closedNeighborFinset =
        Finset.univ.erase (extremeVertex k m i))) :=
  ⟨fun hodd ↦ lem_codes_odd hodd i,
   fun heven ↦ let ⟨B, _, h1, h2, h3⟩ := lem_codes_even hm heven i; ⟨B, h1, h2, h3⟩⟩

/-- Part (1) of Corollary `cor:code-size`: cardinality formula for `B_i^m`. -/
theorem cor_code_size_even {k m : ℕ} [NeZero k] (hm : 1 ≤ m) (i : Fin k)
    {B : Finset (Fin m → Fin k)}
    (hcode : IsOneCode (sierpinskiGraph k m) (B : Set (Fin m → Fin k)))
    (hnoext : ∀ x ∈ B, ¬ IsExtremeVertex k m x)
    (hcov : B.biUnion (sierpinskiGraph k m).closedNeighborFinset =
      Finset.univ.erase (extremeVertex k m i)) :
    (k + 1) * B.card = k ^ m - 1 ∧ B.card = (k ^ m - 1) / (k + 1) :=
  SimpleGraph.card_eq_of_isTwoPacking_sierpinskiGraph_top_even hm i
    ((isOneCode_iff_isTwoPacking (sierpinskiGraph_connected k m) _).mp hcode) hnoext hcov

/-- Part (2) of Corollary `cor:code-size`: cardinality formula for `P_i^m`. -/
theorem cor_code_size_odd {k m : ℕ} (hm : 1 ≤ m) (i : Fin k)
    {P : Finset (Fin m → Fin k)}
    (hcode : IsOnePerfectCode (sierpinskiGraph k m) (P : Set (Fin m → Fin k)))
    (hmem : extremeVertex k m i ∈ P)
    (hext : ∀ x ∈ P, IsExtremeVertex k m x → x = extremeVertex k m i) :
    (k + 1) * P.card = k ^ m + 1 ∧ P.card = (k ^ m + 1) / (k + 1) :=
  SimpleGraph.card_eq_of_isPerfectCode_sierpinskiGraph_top_odd hm i hcode hmem hext

/-- Corollary `cor:code-size`: exact cardinalities of `B_i^m` (`Even m`) and `P_i^m` (`Odd m`). -/
theorem cor_code_size {k m : ℕ} [NeZero k] (hm : 1 ≤ m) (i : Fin k) :
    (Even m → ∀ B : Finset (Fin m → Fin k),
      IsOneCode (sierpinskiGraph k m) (B : Set (Fin m → Fin k)) →
      (∀ x ∈ B, ¬ IsExtremeVertex k m x) →
      B.biUnion (sierpinskiGraph k m).closedNeighborFinset =
        Finset.univ.erase (extremeVertex k m i) →
      (k + 1) * B.card = k ^ m - 1 ∧ B.card = (k ^ m - 1) / (k + 1)) ∧
    (Odd m → ∀ P : Finset (Fin m → Fin k),
      IsOnePerfectCode (sierpinskiGraph k m) (P : Set (Fin m → Fin k)) →
      extremeVertex k m i ∈ P →
      (∀ x ∈ P, IsExtremeVertex k m x → x = extremeVertex k m i) →
      (k + 1) * P.card = k ^ m + 1 ∧ P.card = (k ^ m + 1) / (k + 1)) :=
  ⟨fun _ _ hcode hnoext hcov ↦ cor_code_size_even hm i hcode hnoext hcov,
   fun _ _ hcode hmem hext ↦ cor_code_size_odd hm i hcode hmem hext⟩

theorem evenAlmostCode_card {k m : ℕ} (hm : 1 ≤ m) (he : Even m) (i : Fin k) :
    (k + 1) * (evenAlmostCode k m i).card = k ^ m - 1 ∧
      (evenAlmostCode k m i).card = (k ^ m - 1) / (k + 1) :=
  SimpleGraph.card_sierpinskiEvenAlmostCode hm he i

theorem oddPerfectCode_card {k m : ℕ} (hm : Odd m) (i : Fin k) :
    (k + 1) * (oddPerfectCode k m i).card = k ^ m + 1 ∧
      (oddPerfectCode k m i).card = (k ^ m + 1) / (k + 1) :=
  SimpleGraph.card_sierpinskiOddPerfectCode hm i

end Papers.arxiv_2610_28222
