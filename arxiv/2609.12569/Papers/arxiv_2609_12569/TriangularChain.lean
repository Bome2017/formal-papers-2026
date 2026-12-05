module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2609_12569.Basic

import PaperLib.Combinatorics.MatchingEnumeration.DegreeBound

/-!
# Triangular Chain Monomer-Dimer Tilings and Period 2 (`arXiv:2609.12569`)

Monomer-dimer tiling model for the period-$2$ rotating-memory Fibonacci sequence from Section 6 of
`main.tex` (`arXiv:2609.12569`).

The triangular chain graph $G_n$ (`RotatingMemoryFib.triangularChainGraph`) has vertices
`0, ..., n - 1` (corresponding to $v_1, \ldots, v_n$), path edges $\{v_i, v_{i+1}\}$, and
triangle-base edges $\{v_{2j-1}, v_{2j+1}\}$. Matchings of $G_n$ in which $v_1$ (`0`) is forced to
be a monomer (`RotatingMemoryFib.anchoredTriangularMatchings`,
`RotatingMemoryFib.AnchoredTriangularTiling`, `RotatingMemoryFib.anchoredTriangularCount`)
correspond bijectively to matchings of the induced subgraph $G_n - v_1$. Deleting the rightmost
vertex $v_n$ yields the exact period-$2$ rotating-memory Fibonacci recurrence and shows
$a_n = R_n^{(2)}$ for all $n \ge 1$. The total Hosoya index $Z(G_n)$ of unconstrained
monomer-dimer tilings satisfies $Z(G_n) = 2 R_n^{(2)}$ for all $n \ge 2$, together with a
corrected left-endpoint decomposition and $n = 5$ counterexamples to the source remark's
left-endpoint proof sketch.

## Main declarations

* `RotatingMemoryFib.triangularChainGraph`, `RotatingMemoryFib.triangularChainGraph_def`,
  `RotatingMemoryFib.triangularChainGraph_adj_iff`,
  `RotatingMemoryFib.instDecidableRelTriangularChainGraphAdj`,
  `RotatingMemoryFib.triangularChainGraph_neighborFinset_zero`,
  `RotatingMemoryFib.triangularChainGraph_neighborFinset_last_even`,
  `RotatingMemoryFib.triangularChainGraph_neighborFinset_last_odd`,
  `RotatingMemoryFib.triangularChainGraph_neighborFinset_finLast_even`,
  `RotatingMemoryFib.triangularChainGraph_neighborFinset_finLast_odd`: the triangular chain graph
  $G_n$ and endpoint neighbor characterizations.
* `RotatingMemoryFib.triangularChainGraphDeleteLastIso`,
  `RotatingMemoryFib.triangularChainGraphDeleteLastTwoIso`,
  `RotatingMemoryFib.triangularChainGraphDeleteLastThreeIso`,
  `RotatingMemoryFib.triangularChainGraphDeleteLastAndPrevTwoIso`,
  `RotatingMemoryFib.triangularChainGraphDeleteFirstTwoIso`,
  `RotatingMemoryFib.triangularChainGraphDeleteZeroTwoIso`: vertex-deletion graph isomorphisms on
  $G_n$.
* `RotatingMemoryFib.anchoredTriangularMatchings`, `RotatingMemoryFib.AnchoredTriangularTiling`,
  `RotatingMemoryFib.anchoredTriangularCount`,
  `RotatingMemoryFib.anchoredTriangularMatchingsEquiv`,
  `RotatingMemoryFib.anchoredTriangularCount_eq_hosoyaIndex_induce`,
  `RotatingMemoryFib.anchoredTriangularCount_eq_hosoyaIndex_induce_ne_zero`: monomer-dimer tilings
  of $G_n$ with $v_1$ anchored as a monomer and their bijection with matchings of $G_n - v_1$.
* `RotatingMemoryFib.anchoredTriangularCount_one`, `RotatingMemoryFib.anchoredTriangularCount_two`,
  `RotatingMemoryFib.anchoredTriangularCount_three`,
  `RotatingMemoryFib.anchoredTriangularCount_even`, `RotatingMemoryFib.anchoredTriangularCount_odd`,
  `RotatingMemoryFib.anchoredTriangularCount_eq_rotatingMemoryFib`: period-$2$ recurrence and
  identification $a_n = R_n^{(2)}$ for $n \ge 1$.
* `RotatingMemoryFib.hosoyaIndex_triangularChainGraph_even`,
  `RotatingMemoryFib.hosoyaIndex_triangularChainGraph_odd`,
  `RotatingMemoryFib.hosoyaIndex_triangularChainGraph`,
  `RotatingMemoryFib.hosoyaIndex_triangularChainGraph_left_decomp`,
  `RotatingMemoryFib.exists_matching_triangularChainGraph_five_not_zero_one`,
  `RotatingMemoryFib.card_filter_zero_one_triangularChainGraph_five_ne`: unconstrained
  monomer-dimer count $Z(G_n) = 2 R_n^{(2)}$ for $n \ge 2$, left-endpoint decomposition, and $n = 5$
  witnesses for the left-endpoint remark.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Section 6):
* Triangular chain graph $G_n$: `RotatingMemoryFib.triangularChainGraph`,
  `RotatingMemoryFib.triangularChainGraphDeleteLastIso`,
  `RotatingMemoryFib.triangularChainGraphDeleteLastTwoIso`,
  `RotatingMemoryFib.triangularChainGraphDeleteLastThreeIso`.
* Anchored monomer-dimer tilings $a_n$: `RotatingMemoryFib.anchoredTriangularMatchings`,
  `RotatingMemoryFib.AnchoredTriangularTiling`, `RotatingMemoryFib.anchoredTriangularCount`,
  `RotatingMemoryFib.anchoredTriangularCount_eq_hosoyaIndex_induce`.
* Theorem `\label{thm:triangular-period2-recurrence}`:
  `RotatingMemoryFib.anchoredTriangularCount_one`, `RotatingMemoryFib.anchoredTriangularCount_two`,
  `RotatingMemoryFib.anchoredTriangularCount_three`,
  `RotatingMemoryFib.anchoredTriangularCount_even`, `RotatingMemoryFib.anchoredTriangularCount_odd`.
* Corollary `\label{cor:triangular-period2-RM}`:
  `RotatingMemoryFib.anchoredTriangularCount_eq_rotatingMemoryFib`.
* Remark (unconstrained monomer-dimer tilings):
  `RotatingMemoryFib.hosoyaIndex_triangularChainGraph`,
  `RotatingMemoryFib.hosoyaIndex_triangularChainGraph_left_decomp`,
  `RotatingMemoryFib.exists_matching_triangularChainGraph_five_not_zero_one`,
  `RotatingMemoryFib.card_filter_zero_one_triangularChainGraph_five_ne`.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

open scoped Finset

/-! ### Triangular Chain Graph $G_n$ and Deletion Isomorphisms -/

section TriangularChainGraph

/-- The triangular chain graph $G_n$ on `Fin n`, with vertices `0, ..., n - 1` corresponding to
$v_1, \ldots, v_n$, path edges $\{i, i + 1\}$, and triangle-base edges $\{2j, 2j + 2\}$. -/
def triangularChainGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      (((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨
        ((i : ℕ) % 2 = 0 ∧ (i : ℕ) + 2 = j) ∨
        ((j : ℕ) % 2 = 0 ∧ (j : ℕ) + 2 = i))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `triangularChainGraph`. -/
theorem triangularChainGraph_def (n : ℕ) :
    triangularChainGraph n =
      { Adj := fun i j ↦
          i ≠ j ∧
            (((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨
              ((i : ℕ) % 2 = 0 ∧ (i : ℕ) + 2 = j) ∨
              ((j : ℕ) % 2 = 0 ∧ (j : ℕ) + 2 = i))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `triangularChainGraph n`. -/
@[simp, grind =]
theorem triangularChainGraph_adj_iff {n : ℕ} (i j : Fin n) :
    (triangularChainGraph n).Adj i j ↔
      i ≠ j ∧
        (((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨
          ((i : ℕ) % 2 = 0 ∧ (i : ℕ) + 2 = j) ∨
          ((j : ℕ) % 2 = 0 ∧ (j : ℕ) + 2 = i)) := Iff.rfl

/-- Decidability of adjacency in `triangularChainGraph n`. -/
instance instDecidableRelTriangularChainGraphAdj (n : ℕ) :
    DecidableRel (triangularChainGraph n).Adj :=
  fun i j ↦ inferInstanceAs <| Decidable
    (i ≠ j ∧
      (((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∨
        ((i : ℕ) % 2 = 0 ∧ (i : ℕ) + 2 = j) ∨
        ((j : ℕ) % 2 = 0 ∧ (j : ℕ) + 2 = i)))

private lemma triangularChainGraph_adj_iff_shift_two {m n : ℕ} {i j : Fin m} {x y : Fin n}
    (hx : (x : ℕ) = (i : ℕ) + 2) (hy : (y : ℕ) = (j : ℕ) + 2) :
    (triangularChainGraph n).Adj x y ↔ (triangularChainGraph m).Adj i j := by
  simp only [triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff, hx, hy]; omega

private lemma triangularChainGraph_odd_delete_adj_iff {n : ℕ} (hodd : Odd n) (a b : Fin n)
    (ha1 : (a : ℕ) ≠ n - 1) (ha3 : (a : ℕ) ≠ n - 3)
    (hb1 : (b : ℕ) ≠ n - 1) (hb3 : (b : ℕ) ≠ n - 3) :
    (triangularChainGraph (n - 3) ⊕g (⊥ : SimpleGraph Unit)).Adj
        (if h : (a : ℕ) < n - 3 then Sum.inl ⟨a, h⟩ else Sum.inr ())
        (if h : (b : ℕ) < n - 3 then Sum.inl ⟨b, h⟩ else Sum.inr ()) ↔
      (triangularChainGraph n).Adj a b := by
  have ha_lt := a.isLt; have hb_lt := b.isLt
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hodd
  rcases lt_or_ge (a : ℕ) (n - 3) with ha | ha <;>
    rcases lt_or_ge (b : ℕ) (n - 3) with hb | hb
  · simp only [ha, hb, dite_true, SimpleGraph.sum_adj_inl, triangularChainGraph_adj_iff, ne_eq,
      Fin.ext_iff]
  · have hna : ¬ (triangularChainGraph n).Adj a b := by
      simp only [triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]; omega
    simp only [ha, show ¬ (b : ℕ) < n - 3 by omega, dite_true, dite_false, SimpleGraph.sum_adj]
    exact (iff_false_intro hna).symm
  · have hna : ¬ (triangularChainGraph n).Adj a b := by
      simp only [triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]; omega
    simp only [hb, show ¬ (a : ℕ) < n - 3 by omega, dite_false, dite_true, SimpleGraph.sum_adj]
    exact (iff_false_intro hna).symm
  · have heq : a = b := Fin.ext (by omega)
    simp [show ¬ (b : ℕ) < n - 3 by omega, heq]

/-- For `n ≥ 3`, the leftmost vertex `0` ($v_1$) has neighbor finset `{1, 2}` in
`triangularChainGraph n`. -/
theorem triangularChainGraph_neighborFinset_zero {n : ℕ} (hn : 3 ≤ n) :
    (triangularChainGraph n).neighborFinset ⟨0, by omega⟩ =
      {⟨1, by omega⟩, ⟨2, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, triangularChainGraph_adj_iff, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff, true_and]
  omega

/-- For even `n ≥ 2`, the rightmost vertex `n - 1` ($v_n$) has unique neighbor `n - 2` in
`triangularChainGraph n`. -/
theorem triangularChainGraph_neighborFinset_last_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (triangularChainGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, triangularChainGraph_adj_iff, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  have hn_even : n % 2 = 0 := Nat.even_iff.mp heven; omega

/-- For odd `n ≥ 3`, the rightmost vertex `n - 1` ($v_n$) has neighbor finset `{n - 2, n - 3}` in
`triangularChainGraph n`. -/
theorem triangularChainGraph_neighborFinset_last_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (triangularChainGraph n).neighborFinset ⟨n - 1, by omega⟩ =
      {⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, triangularChainGraph_adj_iff, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hodd; omega

/-- For `m ≥ 1` with `Even (m + 1)`, the last vertex `Fin.last m` has unique neighbor `m - 1` in
`triangularChainGraph (m + 1)`. -/
theorem triangularChainGraph_neighborFinset_finLast_even {m : ℕ} (hm : 1 ≤ m)
    (heven : Even (m + 1)) :
    (triangularChainGraph (m + 1)).neighborFinset (Fin.last m) = {⟨m - 1, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, triangularChainGraph_adj_iff, Finset.mem_singleton,
    ne_eq, Fin.ext_iff, Fin.val_last]
  have hm_even : (m + 1) % 2 = 0 := Nat.even_iff.mp heven; omega

/-- For `m ≥ 2` with `Odd (m + 1)`, the last vertex `Fin.last m` has neighbor finset
`{m - 1, m - 2}` in `triangularChainGraph (m + 1)`. -/
theorem triangularChainGraph_neighborFinset_finLast_odd {m : ℕ} (hm : 2 ≤ m)
    (hodd : Odd (m + 1)) :
    (triangularChainGraph (m + 1)).neighborFinset (Fin.last m) =
      {⟨m - 1, by omega⟩, ⟨m - 2, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborFinset, triangularChainGraph_adj_iff, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff, Fin.val_last]
  have hm_odd : (m + 1) % 2 = 1 := Nat.odd_iff.mp hodd; omega

/-- Deleting the rightmost vertex `n - 1` from `triangularChainGraph n` (`n ≥ 1`) yields a graph
isomorphic to `triangularChainGraph (n - 1)`. -/
def triangularChainGraphDeleteLastIso {n : ℕ} (hn : 1 ≤ n) :
    (triangularChainGraph n).induce {w : Fin n | w ≠ ⟨n - 1, by omega⟩} ≃g
      triangularChainGraph (n - 1) where
  toFun x := ⟨x.1, by
    have := x.1.isLt; have h : (x.1 : ℕ) ≠ n - 1 := fun h ↦ x.2 (Fin.ext h); omega⟩
  invFun i := ⟨⟨i, by omega⟩, fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro a b; simp only [SimpleGraph.induce_adj, triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]
    rfl

/-- Evaluation of `triangularChainGraphDeleteLastIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastIso_apply {n : ℕ} (hn : 1 ≤ n)
    (x : {w : Fin n | w ≠ ⟨n - 1, by omega⟩}) :
    (triangularChainGraphDeleteLastIso hn x : ℕ) = x.1 := rfl

/-- Inverse evaluation of `triangularChainGraphDeleteLastIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastIso_symm_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (((triangularChainGraphDeleteLastIso hn).symm i).1 : ℕ) = i := rfl

/-- Deleting the last two vertices `n - 1` and `n - 2` from `triangularChainGraph n` (`n ≥ 2`)
yields a graph isomorphic to `triangularChainGraph (n - 2)`. -/
def triangularChainGraphDeleteLastTwoIso {n : ℕ} (hn : 2 ≤ n) :
    (triangularChainGraph n).induce
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩} ≃g
      triangularChainGraph (n - 2) where
  toFun x := ⟨x.1, by
    have := x.1.isLt; have h1 : (x.1 : ℕ) ≠ n - 1 := fun h ↦ x.2.1 (Fin.ext h)
    have h2 : (x.1 : ℕ) ≠ n - 2 := fun h ↦ x.2.2 (Fin.ext h); omega⟩
  invFun i := ⟨⟨i, by omega⟩, ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
    fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro a b; simp only [SimpleGraph.induce_adj, triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]
    rfl

/-- Evaluation of `triangularChainGraphDeleteLastTwoIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastTwoIso_apply {n : ℕ} (hn : 2 ≤ n)
    (x : {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩}) :
    (triangularChainGraphDeleteLastTwoIso hn x : ℕ) = x.1 := rfl

/-- Inverse evaluation of `triangularChainGraphDeleteLastTwoIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastTwoIso_symm_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 2)) :
    (((triangularChainGraphDeleteLastTwoIso hn).symm i).1 : ℕ) = i := rfl

/-- Deleting the last three vertices `n - 1`, `n - 2`, and `n - 3` from `triangularChainGraph n`
(`n ≥ 3`) yields a graph isomorphic to `triangularChainGraph (n - 3)`. -/
def triangularChainGraphDeleteLastThreeIso {n : ℕ} (hn : 3 ≤ n) :
    (triangularChainGraph n).induce
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩} ≃g
      triangularChainGraph (n - 3) where
  toFun x := ⟨x.1, by
    have := x.1.isLt; have h1 : (x.1 : ℕ) ≠ n - 1 := fun h ↦ x.2.1 (Fin.ext h)
    have h2 : (x.1 : ℕ) ≠ n - 2 := fun h ↦ x.2.2.1 (Fin.ext h)
    have h3 : (x.1 : ℕ) ≠ n - 3 := fun h ↦ x.2.2.2 (Fin.ext h); omega⟩
  invFun i := ⟨⟨i, by omega⟩, ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
    fun h ↦ by simp only [Fin.ext_iff] at h; omega,
    fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro a b; simp only [SimpleGraph.induce_adj, triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]
    rfl

/-- Evaluation of `triangularChainGraphDeleteLastThreeIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastThreeIso_apply {n : ℕ} (hn : 3 ≤ n)
    (x : {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 2, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}) :
    (triangularChainGraphDeleteLastThreeIso hn x : ℕ) = x.1 := rfl

/-- Inverse evaluation of `triangularChainGraphDeleteLastThreeIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastThreeIso_symm_apply {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 3)) :
    (((triangularChainGraphDeleteLastThreeIso hn).symm i).1 : ℕ) = i := rfl

/-- For odd `n ≥ 3`, deleting `n - 1` and `n - 3` from `triangularChainGraph n` isolates `n - 2`
and yields a graph isomorphic to `triangularChainGraph (n - 3) ⊕g (⊥ : SimpleGraph Unit)`. -/
def triangularChainGraphDeleteLastAndPrevTwoIso {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (triangularChainGraph n).induce
        {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩} ≃g
      triangularChainGraph (n - 3) ⊕g (⊥ : SimpleGraph Unit) where
  toFun x := if h : (x.1 : ℕ) < n - 3 then Sum.inl ⟨x.1, h⟩ else Sum.inr ()
  invFun
    | Sum.inl i => ⟨⟨i, by omega⟩, ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
        fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
    | Sum.inr () => ⟨⟨n - 2, by omega⟩, ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
        fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
  left_inv x := by
    have := x.1.isLt; have h1 : (x.1 : ℕ) ≠ n - 1 := fun h ↦ x.2.1 (Fin.ext h)
    have h3 : (x.1 : ℕ) ≠ n - 3 := fun h ↦ x.2.2 (Fin.ext h)
    dsimp only; split_ifs
    · rfl
    · exact Subtype.ext (Fin.ext (by dsimp only; omega))
  right_inv s := by
    rcases s with i | ⟨⟩
    · simp [i.isLt]
    · simp [show ¬ n - 2 < n - 3 by omega]
  map_rel_iff' := by
    intro a b
    have ha1 : (a.1 : ℕ) ≠ n - 1 := fun h ↦ a.2.1 (Fin.ext h)
    have ha3 : (a.1 : ℕ) ≠ n - 3 := fun h ↦ a.2.2 (Fin.ext h)
    have hb1 : (b.1 : ℕ) ≠ n - 1 := fun h ↦ b.2.1 (Fin.ext h)
    have hb3 : (b.1 : ℕ) ≠ n - 3 := fun h ↦ b.2.2 (Fin.ext h)
    dsimp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj]
    exact triangularChainGraph_odd_delete_adj_iff hodd a.1 b.1 ha1 ha3 hb1 hb3

/-- Definitional formula for `triangularChainGraphDeleteLastAndPrevTwoIso`. -/
theorem triangularChainGraphDeleteLastAndPrevTwoIso_def {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (triangularChainGraphDeleteLastAndPrevTwoIso hn hodd).toEquiv =
      { toFun := fun x ↦ if h : (x.1 : ℕ) < n - 3 then Sum.inl ⟨x.1, h⟩ else Sum.inr ()
        invFun := fun
          | Sum.inl i => ⟨⟨i, by omega⟩, ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
              fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
          | Sum.inr () => ⟨⟨n - 2, by omega⟩, ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
              fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
        left_inv := (triangularChainGraphDeleteLastAndPrevTwoIso hn hodd).left_inv
        right_inv := (triangularChainGraphDeleteLastAndPrevTwoIso hn hodd).right_inv } :=
  rfl

/-- Evaluation of `triangularChainGraphDeleteLastAndPrevTwoIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastAndPrevTwoIso_apply {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (x : {w : Fin n | w ≠ ⟨n - 1, by omega⟩ ∧ w ≠ ⟨n - 3, by omega⟩}) :
    triangularChainGraphDeleteLastAndPrevTwoIso hn hodd x =
      if h : (x.1 : ℕ) < n - 3 then Sum.inl ⟨x.1, h⟩ else Sum.inr () :=
  rfl

/-- Inverse evaluation of `triangularChainGraphDeleteLastAndPrevTwoIso` on `Sum.inl`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastAndPrevTwoIso_symm_inl {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (i : Fin (n - 3)) :
    (((triangularChainGraphDeleteLastAndPrevTwoIso hn hodd).symm (Sum.inl i)).1 : ℕ) = i :=
  rfl

/-- Inverse evaluation of `triangularChainGraphDeleteLastAndPrevTwoIso` on `Sum.inr`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteLastAndPrevTwoIso_symm_inr {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (((triangularChainGraphDeleteLastAndPrevTwoIso hn hodd).symm (Sum.inr ())).1 : ℕ) = n - 2 :=
  rfl

/-- Deleting the first two vertices `0` and `1` from `triangularChainGraph n` (`n ≥ 2`) preserves
parity under shifting by `2` and yields a graph isomorphic to `triangularChainGraph (n - 2)`. -/
def triangularChainGraphDeleteFirstTwoIso {n : ℕ} (hn : 2 ≤ n) :
    (triangularChainGraph n).induce {w : Fin n | w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨1, by omega⟩} ≃g
      triangularChainGraph (n - 2) where
  toFun x := ⟨(x.1 : ℕ) - 2, by
    have := x.1.isLt; have h0 : (x.1 : ℕ) ≠ 0 := fun h ↦ x.2.1 (Fin.ext h)
    have h1 : (x.1 : ℕ) ≠ 1 := fun h ↦ x.2.2 (Fin.ext h); omega⟩
  invFun i := ⟨⟨i + 2, by omega⟩,
    ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
     fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
  left_inv x := by
    have h0 : (x.1 : ℕ) ≠ 0 := fun h ↦ x.2.1 (Fin.ext h)
    have h1 : (x.1 : ℕ) ≠ 1 := fun h ↦ x.2.2 (Fin.ext h)
    exact Subtype.ext (Fin.ext (by dsimp only; omega))
  right_inv i := Fin.ext (by dsimp only; omega)
  map_rel_iff' := by
    intro a b
    have ha0 : (a.1 : ℕ) ≠ 0 := fun h ↦ a.2.1 (Fin.ext h)
    have ha1 : (a.1 : ℕ) ≠ 1 := fun h ↦ a.2.2 (Fin.ext h)
    have hb0 : (b.1 : ℕ) ≠ 0 := fun h ↦ b.2.1 (Fin.ext h)
    have hb1 : (b.1 : ℕ) ≠ 1 := fun h ↦ b.2.2 (Fin.ext h)
    simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj]
    exact (triangularChainGraph_adj_iff_shift_two (by dsimp only; omega)
      (by dsimp only; omega)).symm

/-- Evaluation of `triangularChainGraphDeleteFirstTwoIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteFirstTwoIso_apply {n : ℕ} (hn : 2 ≤ n)
    (x : {w : Fin n | w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨1, by omega⟩}) :
    (triangularChainGraphDeleteFirstTwoIso hn x : ℕ) = (x.1 : ℕ) - 2 :=
  rfl

/-- Inverse evaluation of `triangularChainGraphDeleteFirstTwoIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteFirstTwoIso_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 2)) :
    (((triangularChainGraphDeleteFirstTwoIso hn).symm i).1 : ℕ) = (i : ℕ) + 2 :=
  rfl

/-- Deleting `0` and `2` from `triangularChainGraph n` (`n ≥ 3`) isolates vertex `1` and yields a
graph isomorphic to `((triangularChainGraph (n - 2)).induce {w | (w : ℕ) ≠ 0}) ⊕g ⊥`. -/
def triangularChainGraphDeleteZeroTwoIso {n : ℕ} (hn : 3 ≤ n) :
    (triangularChainGraph n).induce {w : Fin n | w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨2, by omega⟩} ≃g
      ((triangularChainGraph (n - 2)).induce {w : Fin (n - 2) | (w : ℕ) ≠ 0}) ⊕g
        (⊥ : SimpleGraph Unit) where
  toFun x :=
    if h : (x.1 : ℕ) = 1 then Sum.inr ()
    else Sum.inl ⟨⟨(x.1 : ℕ) - 2, by
      have := x.1.isLt; have h0 : (x.1 : ℕ) ≠ 0 := fun h0 ↦ x.2.1 (Fin.ext h0); omega⟩, by
      have h0 : (x.1 : ℕ) ≠ 0 := fun h0 ↦ x.2.1 (Fin.ext h0)
      have h2 : (x.1 : ℕ) ≠ 2 := fun h2 ↦ x.2.2 (Fin.ext h2)
      change (x.1 : ℕ) - 2 ≠ 0; omega⟩
  invFun
    | Sum.inl u => ⟨⟨(u.1 : ℕ) + 2, by omega⟩,
        ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
         fun h ↦ by have hu : (u.1 : ℕ) ≠ 0 := u.2; simp only [Fin.ext_iff] at h; omega⟩⟩
    | Sum.inr () => ⟨⟨1, by omega⟩,
        ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
         fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
  left_inv x := by
    have h0 : (x.1 : ℕ) ≠ 0 := fun h0 ↦ x.2.1 (Fin.ext h0)
    have h2 : (x.1 : ℕ) ≠ 2 := fun h2 ↦ x.2.2 (Fin.ext h2)
    dsimp only
    split_ifs
    · exact Subtype.ext (Fin.ext (by dsimp only; omega))
    · exact Subtype.ext (Fin.ext (by dsimp only; omega))
  right_inv s := by
    rcases s with u | ⟨⟩
    · have hu : (u.1 : ℕ) ≠ 0 := u.2
      have hnot : (u.1 : ℕ) + 2 ≠ 1 := by omega
      dsimp only
      simp [hnot]
    · simp
  map_rel_iff' := by
    intro a b
    have ha0 : (a.1 : ℕ) ≠ 0 := fun h0 ↦ a.2.1 (Fin.ext h0)
    have ha2 : (a.1 : ℕ) ≠ 2 := fun h2 ↦ a.2.2 (Fin.ext h2)
    have hb0 : (b.1 : ℕ) ≠ 0 := fun h0 ↦ b.2.1 (Fin.ext h0)
    have hb2 : (b.1 : ℕ) ≠ 2 := fun h2 ↦ b.2.2 (Fin.ext h2)
    dsimp only [Equiv.coe_fn_mk]
    by_cases ha : (a.1 : ℕ) = 1 <;> by_cases hb : (b.1 : ℕ) = 1
    · simp [ha, hb, triangularChainGraph_adj_iff]
    · have hna : ¬ (triangularChainGraph n).Adj a.1 b.1 := by
        simp only [triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff, ha]; omega
      simp only [ha, hb, dite_true, dite_false, SimpleGraph.sum_adj, SimpleGraph.induce_adj]
      exact (iff_false_intro hna).symm
    · have hna : ¬ (triangularChainGraph n).Adj a.1 b.1 := by
        simp only [triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff, hb]; omega
      simp only [ha, hb, dite_false, dite_true, SimpleGraph.sum_adj, SimpleGraph.induce_adj]
      exact (iff_false_intro hna).symm
    · simp only [ha, hb, dite_false, SimpleGraph.sum_adj_inl, SimpleGraph.induce_adj]
      exact (triangularChainGraph_adj_iff_shift_two (by dsimp only; omega)
        (by dsimp only; omega)).symm

/-- Definitional formula for `triangularChainGraphDeleteZeroTwoIso`. -/
theorem triangularChainGraphDeleteZeroTwoIso_def {n : ℕ} (hn : 3 ≤ n) :
    (triangularChainGraphDeleteZeroTwoIso hn).toEquiv =
      { toFun := fun x ↦
          if h : (x.1 : ℕ) = 1 then Sum.inr ()
          else Sum.inl ⟨⟨(x.1 : ℕ) - 2, by have := x.1.isLt; omega⟩, by
            have h0 : (x.1 : ℕ) ≠ 0 := fun h0 ↦ x.2.1 (Fin.ext h0)
            have h2 : (x.1 : ℕ) ≠ 2 := fun h2 ↦ x.2.2 (Fin.ext h2)
            change (x.1 : ℕ) - 2 ≠ 0; omega⟩
        invFun := fun
          | Sum.inl u => ⟨⟨(u.1 : ℕ) + 2, by omega⟩,
              ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
               fun h ↦ by have hu : (u.1 : ℕ) ≠ 0 := u.2; simp only [Fin.ext_iff] at h; omega⟩⟩
          | Sum.inr () => ⟨⟨1, by omega⟩,
              ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
               fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
        left_inv := (triangularChainGraphDeleteZeroTwoIso hn).left_inv
        right_inv := (triangularChainGraphDeleteZeroTwoIso hn).right_inv } :=
  rfl

/-- Evaluation of `triangularChainGraphDeleteZeroTwoIso`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteZeroTwoIso_apply {n : ℕ} (hn : 3 ≤ n)
    (x : {w : Fin n | w ≠ ⟨0, by omega⟩ ∧ w ≠ ⟨2, by omega⟩}) :
    triangularChainGraphDeleteZeroTwoIso hn x =
      if h : (x.1 : ℕ) = 1 then Sum.inr ()
      else Sum.inl ⟨⟨(x.1 : ℕ) - 2, by have := x.1.isLt; omega⟩, by
        have h0 : (x.1 : ℕ) ≠ 0 := fun h0 ↦ x.2.1 (Fin.ext h0)
        have h2 : (x.1 : ℕ) ≠ 2 := fun h2 ↦ x.2.2 (Fin.ext h2)
        change (x.1 : ℕ) - 2 ≠ 0; omega⟩ :=
  rfl

/-- Inverse evaluation of `triangularChainGraphDeleteZeroTwoIso` on `Sum.inl`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteZeroTwoIso_symm_inl {n : ℕ} (hn : 3 ≤ n)
    (u : {w : Fin (n - 2) | (w : ℕ) ≠ 0}) :
    (((triangularChainGraphDeleteZeroTwoIso hn).symm (Sum.inl u)).1 : ℕ) = (u.1 : ℕ) + 2 :=
  rfl

/-- Inverse evaluation of `triangularChainGraphDeleteZeroTwoIso` on `Sum.inr`. -/
@[simp, grind =]
theorem triangularChainGraphDeleteZeroTwoIso_symm_inr {n : ℕ} (hn : 3 ≤ n) :
    (((triangularChainGraphDeleteZeroTwoIso hn).symm (Sum.inr ())).1 : ℕ) = 1 :=
  rfl

end TriangularChainGraph

/-! ### Anchored Monomer-Dimer Tilings and Bridge to Induced Matchings -/

section AnchoredTilings

/-- Monomer-dimer tilings (matchings) of `triangularChainGraph n` in which the leftmost vertex
`v_1` (`0`) is forced to be a monomer. -/
noncomputable def anchoredTriangularMatchings (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (triangularChainGraph n).matchingFinsets.filter fun M ↦
    ∀ e ∈ M, ∀ v : Fin n, v ∈ e → (v : ℕ) ≠ 0

/-- Definitional formula for `anchoredTriangularMatchings`. -/
theorem anchoredTriangularMatchings_def (n : ℕ) :
    anchoredTriangularMatchings n =
      (triangularChainGraph n).matchingFinsets.filter fun M ↦
        ∀ e ∈ M, ∀ v : Fin n, v ∈ e → (v : ℕ) ≠ 0 :=
  rfl

/-- Membership characterization for `anchoredTriangularMatchings`. -/
@[simp, grind =]
theorem mem_anchoredTriangularMatchings_iff {n : ℕ} {M : Finset (Sym2 (Fin n))} :
    M ∈ anchoredTriangularMatchings n ↔
      M ∈ (triangularChainGraph n).matchingFinsets ∧
        ∀ e ∈ M, ∀ v : Fin n, v ∈ e → (v : ℕ) ≠ 0 := by
  simp [anchoredTriangularMatchings_def]

/-- For positive `n` (`[NeZero n]`), `M ∈ anchoredTriangularMatchings n` iff `M` is a matching of
`triangularChainGraph n` avoiding `(0 : Fin n)`. -/
theorem mem_anchoredTriangularMatchings_iff_zero_notMem {n : ℕ} [NeZero n]
    {M : Finset (Sym2 (Fin n))} :
    M ∈ anchoredTriangularMatchings n ↔
      M ∈ (triangularChainGraph n).matchingFinsets ∧ ∀ e ∈ M, (0 : Fin n) ∉ e := by
  rw [mem_anchoredTriangularMatchings_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  constructor
  · intro h h0
    exact h (0 : Fin n) h0 (Fin.val_zero n)
  · intro h v hv hval
    have hv0 : v = (0 : Fin n) := Fin.ext (hval.trans (Fin.val_zero n).symm)
    exact h (hv0 ▸ hv)

/-- For `[NeZero n]`, `anchoredTriangularMatchings n` is the filter of matchings avoiding
`(0 : Fin n)`. -/
theorem anchoredTriangularMatchings_eq_filter_zero_notMem (n : ℕ) [NeZero n] :
    anchoredTriangularMatchings n =
      (triangularChainGraph n).matchingFinsets.filter fun M ↦ ∀ e ∈ M, (0 : Fin n) ∉ e := by
  ext M
  rw [mem_anchoredTriangularMatchings_iff_zero_notMem, Finset.mem_filter]

/-- The finite type of monomer-dimer tilings of `triangularChainGraph n` with `v_1` forced to be a
monomer. -/
def AnchoredTriangularTiling (n : ℕ) : Type :=
  {M : Finset (Sym2 (Fin n)) // M ∈ anchoredTriangularMatchings n}

/-- Decidable equality on `AnchoredTriangularTiling n`. -/
instance instDecidableEqAnchoredTriangularTiling (n : ℕ) :
    DecidableEq (AnchoredTriangularTiling n) :=
  inferInstanceAs (DecidableEq {M : Finset (Sym2 (Fin n)) // M ∈ anchoredTriangularMatchings n})

/-- Finiteness of `AnchoredTriangularTiling n`. -/
noncomputable instance instFintypeAnchoredTriangularTiling (n : ℕ) :
    Fintype (AnchoredTriangularTiling n) :=
  inferInstanceAs (Fintype {M : Finset (Sym2 (Fin n)) // M ∈ anchoredTriangularMatchings n})

/-- Extensionality for `AnchoredTriangularTiling`. -/
@[ext]
theorem AnchoredTriangularTiling.ext {n : ℕ} {M N : AnchoredTriangularTiling n}
    (h : M.1 = N.1) : M = N :=
  Subtype.ext h

/-- The number `a_n` of monomer-dimer tilings of `triangularChainGraph n` in which `v_1` is forced
to be a monomer. -/
noncomputable def anchoredTriangularCount (n : ℕ) : ℕ :=
  (anchoredTriangularMatchings n).card

/-- Definitional formula for `anchoredTriangularCount`. -/
theorem anchoredTriangularCount_def (n : ℕ) :
    anchoredTriangularCount n = (anchoredTriangularMatchings n).card :=
  rfl

/-- Cardinality of `AnchoredTriangularTiling n` equals `anchoredTriangularCount n`. -/
@[simp]
theorem card_anchoredTriangularTiling (n : ℕ) :
    Fintype.card (AnchoredTriangularTiling n) = anchoredTriangularCount n :=
  Fintype.card_coe (anchoredTriangularMatchings n)

/-- Explicit bijection between `AnchoredTriangularTiling n` and the matchings of
`(triangularChainGraph n).induce {w : Fin n | (w : ℕ) ≠ 0}`. -/
noncomputable def anchoredTriangularMatchingsEquiv (n : ℕ) :
    AnchoredTriangularTiling n ≃
      ((triangularChainGraph n).induce {w : Fin n | (w : ℕ) ≠ 0}).matchingFinsets where
  toFun M :=
    let inc : {w : Fin n | (w : ℕ) ≠ 0} ↪ Fin n := Function.Embedding.subtype _
    ⟨M.1.preimage inc.sym2Map inc.sym2Map.injective.injOn, by
      classical
      have hM := (mem_anchoredTriangularMatchings_iff.mp M.2).1
      have hM' := (SimpleGraph.isMatchingSet_iff _ _).mp
        ((SimpleGraph.mem_matchingFinsets _ _).mp hM)
      refine (SimpleGraph.mem_matchingFinsets _ _).mpr
        ((SimpleGraph.isMatchingSet_iff _ _).mpr ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩)
      · have hadj := hM'.1 (Finset.mem_coe.mpr (Finset.mem_preimage.mp (Finset.mem_coe.mp he)))
        induction e using Sym2.ind with | _ a b => exact hadj
      · exact Set.disjoint_left.mpr fun u hu₁ hu₂ ↦
          Set.disjoint_left.mp (hM'.2 (Finset.mem_preimage.mp (Finset.mem_coe.mp h₁))
            (Finset.mem_preimage.mp (Finset.mem_coe.mp h₂)) fun h ↦ hne (inc.sym2Map.injective h))
            (Sym2.mem_map.mpr ⟨u, hu₁, rfl⟩) (Sym2.mem_map.mpr ⟨u, hu₂, rfl⟩)⟩
  invFun N :=
    let inc : {w : Fin n | (w : ℕ) ≠ 0} ↪ Fin n := Function.Embedding.subtype _
    ⟨N.1.map inc.sym2Map, by
      classical
      have hN' := (SimpleGraph.isMatchingSet_iff _ _).mp
        ((SimpleGraph.mem_matchingFinsets _ _).mp N.2)
      refine mem_anchoredTriangularMatchings_iff.mpr ⟨(SimpleGraph.mem_matchingFinsets _ _).mpr
        ((SimpleGraph.isMatchingSet_iff _ _).mpr ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_⟩),
        fun e he v hv ↦ ?_⟩
      · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he)
        have hadj := hN'.1 (Finset.mem_coe.mpr he')
        induction e' using Sym2.ind with | _ a b => exact hadj
      · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₁)
        obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp h₂)
        refine Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ ?_
        obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp hw₁
        obtain ⟨u₂, hu₂, heq⟩ := Sym2.mem_map.mp hw₂
        exact Set.disjoint_left.mp (hN'.2 ha₁ ha₂ fun h ↦ hne (congrArg _ h)) hu₁
          (inc.injective heq ▸ hu₂)
      · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
        obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hv
        exact y.2⟩
  left_inv M := by
    apply AnchoredTriangularTiling.ext
    have hno := (mem_anchoredTriangularMatchings_iff.mp M.2).2
    ext e
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun he ↦ ?_⟩
    induction e using Sym2.ind with | _ a b =>
      exact ⟨s(⟨a, hno _ he a (Sym2.mem_mk_left a b)⟩,
        ⟨b, hno _ he b (Sym2.mem_mk_right a b)⟩), he, rfl⟩
  right_inv N := Subtype.ext (by ext e; simp)

/-- Evaluation of `anchoredTriangularMatchingsEquiv` on the underlying edge finset. -/
@[simp, grind =]
theorem anchoredTriangularMatchingsEquiv_apply (n : ℕ) (M : AnchoredTriangularTiling n) :
    (anchoredTriangularMatchingsEquiv n M).1 =
      M.1.preimage (Function.Embedding.subtype _).sym2Map
        (Function.Embedding.subtype _).sym2Map.injective.injOn := rfl

/-- Inverse evaluation of `anchoredTriangularMatchingsEquiv` on the underlying edge finset. -/
@[simp, grind =]
theorem anchoredTriangularMatchingsEquiv_symm_apply (n : ℕ)
    (N : ((triangularChainGraph n).induce {w : Fin n | (w : ℕ) ≠ 0}).matchingFinsets) :
    ((anchoredTriangularMatchingsEquiv n).symm N).1 =
      N.1.map (Function.Embedding.subtype _).sym2Map := rfl

/-- `anchoredTriangularCount n` equals the Hosoya index of `triangularChainGraph n` restricted to
`{w : Fin n | (w : ℕ) ≠ 0}`. -/
theorem anchoredTriangularCount_eq_hosoyaIndex_induce (n : ℕ) :
    anchoredTriangularCount n =
      ((triangularChainGraph n).induce {w : Fin n | (w : ℕ) ≠ 0}).hosoyaIndex := by
  rw [← card_anchoredTriangularTiling, Fintype.card_congr (anchoredTriangularMatchingsEquiv n),
    Fintype.card_coe, SimpleGraph.hosoyaIndex_def]

/-- For `[NeZero n]`, `anchoredTriangularCount n` equals the Hosoya index of
`(triangularChainGraph n).induce {w : Fin n | w ≠ 0}`. -/
theorem anchoredTriangularCount_eq_hosoyaIndex_induce_ne_zero (n : ℕ) [NeZero n] :
    anchoredTriangularCount n =
      ((triangularChainGraph n).induce {w : Fin n | w ≠ (0 : Fin n)}).hosoyaIndex := by
  rw [anchoredTriangularCount_eq_hosoyaIndex_induce]
  exact SimpleGraph.Iso.hosoyaIndex_eq
    { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 ((congrArg Fin.val h).trans (Fin.val_zero n))⟩
      invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Fin.ext (h.trans (Fin.val_zero n).symm))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

end AnchoredTilings

/-! ### Recurrence and Identification with $R_n^{(2)}$ -/

section Recurrence

private def induceTriangularChainDeleteLastIso {n : ℕ} (hn : 1 ≤ n)
    (P : ℕ → Prop) (hP1 : P (n - 1)) :
    ((triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}).induce
        {x | x ≠ ⟨⟨n - 1, by omega⟩, hP1⟩} ≃g
      (triangularChainGraph (n - 1)).induce {w : Fin (n - 1) | P (w : ℕ)} where
  toFun x := ⟨⟨x.1.1, by
    have := x.1.1.isLt; have hne : (x.1.1 : ℕ) ≠ n - 1 := fun h ↦ x.2 (Subtype.ext (Fin.ext h))
    omega⟩, x.1.2⟩
  invFun i := ⟨⟨⟨i.1, by omega⟩, i.2⟩, fun h ↦ by
    simp only [Subtype.ext_iff, Fin.ext_iff] at h; omega⟩
  left_inv _ := Subtype.ext (Subtype.ext (Fin.ext rfl))
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' := by
    intro a b; simp only [SimpleGraph.induce_adj, triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]
    rfl

private def induceTriangularChainDeleteLastTwoIso {n : ℕ} (hn : 2 ≤ n)
    (P : ℕ → Prop) (hP1 : P (n - 1)) (hP2 : P (n - 2)) :
    ((triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}).induce
        {x | x ≠ ⟨⟨n - 1, by omega⟩, hP1⟩ ∧ x ≠ ⟨⟨n - 2, by omega⟩, hP2⟩} ≃g
      (triangularChainGraph (n - 2)).induce {w : Fin (n - 2) | P (w : ℕ)} where
  toFun x := ⟨⟨x.1.1, by
    have := x.1.1.isLt
    have h1 : (x.1.1 : ℕ) ≠ n - 1 := fun h ↦ x.2.1 (Subtype.ext (Fin.ext h))
    have h2 : (x.1.1 : ℕ) ≠ n - 2 := fun h ↦ x.2.2 (Subtype.ext (Fin.ext h)); omega⟩, x.1.2⟩
  invFun i := ⟨⟨⟨i.1, by omega⟩, i.2⟩,
    ⟨fun h ↦ by simp only [Subtype.ext_iff, Fin.ext_iff] at h; omega,
     fun h ↦ by simp only [Subtype.ext_iff, Fin.ext_iff] at h; omega⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext (Fin.ext rfl))
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' := by
    intro a b; simp only [SimpleGraph.induce_adj, triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]
    rfl

private def induceTriangularChainDeleteLastAndPrevTwoIso {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (P : ℕ → Prop) (hP1 : P (n - 1)) (hP2 : P (n - 2)) (hP3 : P (n - 3)) :
    ((triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}).induce
        {x | x ≠ ⟨⟨n - 1, by omega⟩, hP1⟩ ∧ x ≠ ⟨⟨n - 3, by omega⟩, hP3⟩} ≃g
      ((triangularChainGraph (n - 3)).induce {w : Fin (n - 3) | P (w : ℕ)}) ⊕g
        (⊥ : SimpleGraph Unit) where
  toFun x := if h : (x.1.1 : ℕ) < n - 3 then Sum.inl ⟨⟨x.1.1, h⟩, x.1.2⟩ else Sum.inr ()
  invFun
    | Sum.inl i => ⟨⟨⟨i.1, by omega⟩, i.2⟩,
        ⟨fun h ↦ by simp only [Subtype.ext_iff, Fin.ext_iff] at h; omega,
         fun h ↦ by simp only [Subtype.ext_iff, Fin.ext_iff] at h; omega⟩⟩
    | Sum.inr () => ⟨⟨⟨n - 2, by omega⟩, hP2⟩,
        ⟨fun h ↦ by simp only [Subtype.ext_iff, Fin.ext_iff] at h; omega,
         fun h ↦ by simp only [Subtype.ext_iff, Fin.ext_iff] at h; omega⟩⟩
  left_inv x := by
    have := x.1.1.isLt
    have ha1 : (x.1.1 : ℕ) ≠ n - 1 := fun h ↦ x.2.1 (Subtype.ext (Fin.ext h))
    have ha3 : (x.1.1 : ℕ) ≠ n - 3 := fun h ↦ x.2.2 (Subtype.ext (Fin.ext h))
    dsimp only
    split_ifs
    · rfl
    · exact Subtype.ext (Subtype.ext (Fin.ext (by dsimp only; omega)))
  right_inv s := by
    rcases s with i | ⟨⟩
    · simp [i.1.isLt]
    · simp [show ¬ n - 2 < n - 3 by omega]
  map_rel_iff' := by
    intro a b
    have ha1 : (a.1.1 : ℕ) ≠ n - 1 := fun h ↦ a.2.1 (Subtype.ext (Fin.ext h))
    have ha3 : (a.1.1 : ℕ) ≠ n - 3 := fun h ↦ a.2.2 (Subtype.ext (Fin.ext h))
    have hb1 : (b.1.1 : ℕ) ≠ n - 1 := fun h ↦ b.2.1 (Subtype.ext (Fin.ext h))
    have hb3 : (b.1.1 : ℕ) ≠ n - 3 := fun h ↦ b.2.2 (Subtype.ext (Fin.ext h))
    have hswap : ((triangularChainGraph (n - 3)).induce {w : Fin (n - 3) | P (w : ℕ)} ⊕g
          (⊥ : SimpleGraph Unit)).Adj
          (if h : (a.1.1 : ℕ) < n - 3 then Sum.inl ⟨⟨a.1.1, h⟩, a.1.2⟩ else Sum.inr ())
          (if h : (b.1.1 : ℕ) < n - 3 then Sum.inl ⟨⟨b.1.1, h⟩, b.1.2⟩ else Sum.inr ()) =
        (triangularChainGraph (n - 3) ⊕g (⊥ : SimpleGraph Unit)).Adj
          (if h : (a.1.1 : ℕ) < n - 3 then Sum.inl ⟨a.1.1, h⟩ else Sum.inr ())
          (if h : (b.1.1 : ℕ) < n - 3 then Sum.inl ⟨b.1.1, h⟩ else Sum.inr ()) := by
      split_ifs <;> rfl
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, SimpleGraph.induce_adj]
    rw [hswap]
    exact triangularChainGraph_odd_delete_adj_iff hodd a.1.1 b.1.1 ha1 ha3 hb1 hb3

private lemma induce_triangularChainGraph_neighborFinset_last_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) (P : ℕ → Prop) [DecidablePred P] (hP1 : P (n - 1)) (hP2 : P (n - 2)) :
    ((triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}).neighborFinset
        ⟨⟨n - 1, by omega⟩, hP1⟩ =
      {⟨⟨n - 2, by omega⟩, hP2⟩} := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, triangularChainGraph_adj_iff,
    Finset.mem_singleton, ne_eq, Subtype.ext_iff, Fin.ext_iff]
  have hn_even : n % 2 = 0 := Nat.even_iff.mp heven
  omega

private lemma induce_triangularChainGraph_neighborFinset_last_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) (P : ℕ → Prop) [DecidablePred P]
    (hP1 : P (n - 1)) (hP2 : P (n - 2)) (hP3 : P (n - 3)) :
    ((triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}).neighborFinset
        ⟨⟨n - 1, by omega⟩, hP1⟩ =
      {⟨⟨n - 2, by omega⟩, hP2⟩, ⟨⟨n - 3, by omega⟩, hP3⟩} := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, triangularChainGraph_adj_iff,
    Finset.mem_insert, Finset.mem_singleton, ne_eq, Subtype.ext_iff, Fin.ext_iff]
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hodd
  omega

private lemma hosoyaIndex_induce_triangularChainGraph_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) (P : ℕ → Prop) [DecidablePred P] (hP1 : P (n - 1)) (hP2 : P (n - 2)) :
    ((triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}).hosoyaIndex =
      ((triangularChainGraph (n - 1)).induce {w : Fin (n - 1) | P (w : ℕ)}).hosoyaIndex +
        ((triangularChainGraph (n - 2)).induce {w : Fin (n - 2) | P (w : ℕ)}).hosoyaIndex := by
  let G := (triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}
  let v : {w : Fin n | P (w : ℕ)} := ⟨⟨n - 1, by omega⟩, hP1⟩
  let u : {w : Fin n | P (w : ℕ)} := ⟨⟨n - 2, by omega⟩, hP2⟩
  rw [SimpleGraph.hosoyaIndex_eq_induce_add_sum_neighbors G v,
    induce_triangularChainGraph_neighborFinset_last_even hn heven P hP1 hP2,
    Finset.sum_singleton,
    (induceTriangularChainDeleteLastIso (by omega) P hP1).hosoyaIndex_eq,
    (induceTriangularChainDeleteLastTwoIso hn P hP1 hP2).hosoyaIndex_eq]

private lemma hosoyaIndex_induce_triangularChainGraph_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) (P : ℕ → Prop) [DecidablePred P]
    (hP1 : P (n - 1)) (hP2 : P (n - 2)) (hP3 : P (n - 3)) :
    ((triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}).hosoyaIndex =
      ((triangularChainGraph (n - 1)).induce {w : Fin (n - 1) | P (w : ℕ)}).hosoyaIndex +
        ((triangularChainGraph (n - 2)).induce {w : Fin (n - 2) | P (w : ℕ)}).hosoyaIndex +
        ((triangularChainGraph (n - 3)).induce {w : Fin (n - 3) | P (w : ℕ)}).hosoyaIndex := by
  let G := (triangularChainGraph n).induce {w : Fin n | P (w : ℕ)}
  let v : {w : Fin n | P (w : ℕ)} := ⟨⟨n - 1, by omega⟩, hP1⟩
  let u2 : {w : Fin n | P (w : ℕ)} := ⟨⟨n - 2, by omega⟩, hP2⟩
  let u3 : {w : Fin n | P (w : ℕ)} := ⟨⟨n - 3, by omega⟩, hP3⟩
  have hne23 : u2 ≠ u3 := fun h ↦ by
    have hv := congrArg (fun z : {w : Fin n | P (w : ℕ)} ↦ (z.1 : ℕ)) h
    dsimp only [u2, u3] at hv
    omega
  rw [SimpleGraph.hosoyaIndex_eq_induce_add_sum_neighbors G v,
    induce_triangularChainGraph_neighborFinset_last_odd hn hodd P hP1 hP2 hP3,
    Finset.sum_pair hne23,
    (induceTriangularChainDeleteLastIso (by omega) P hP1).hosoyaIndex_eq,
    (induceTriangularChainDeleteLastTwoIso (by omega) P hP1 hP2).hosoyaIndex_eq,
    (induceTriangularChainDeleteLastAndPrevTwoIso hn hodd P hP1 hP2 hP3).hosoyaIndex_eq,
    SimpleGraph.hosoyaIndex_sum, SimpleGraph.hosoyaIndex_bot, mul_one, add_assoc]

/-- Base value `a_1 = 1`: `triangularChainGraph 1` has `1` anchored monomer-dimer tiling. -/
theorem anchoredTriangularCount_one : anchoredTriangularCount 1 = 1 := by
  rw [anchoredTriangularCount_eq_hosoyaIndex_induce]
  have hemp : IsEmpty {w : Fin 1 | (w : ℕ) ≠ 0} := ⟨fun w ↦ w.2 (Fin.val_eq_zero w.1)⟩
  have hbot : (triangularChainGraph 1).induce {w : Fin 1 | (w : ℕ) ≠ 0} = ⊥ := by
    ext x; exact hemp.elim x
  rw [hbot, SimpleGraph.hosoyaIndex_bot]

/-- Base value `a_2 = 1`: `triangularChainGraph 2` has `1` anchored monomer-dimer tiling. -/
theorem anchoredTriangularCount_two : anchoredTriangularCount 2 = 1 := by
  rw [anchoredTriangularCount_eq_hosoyaIndex_induce]
  have hsub : Subsingleton {w : Fin 2 | (w : ℕ) ≠ 0} := ⟨fun a b ↦ Subtype.ext (Fin.ext (by
    have := a.1.isLt; have := b.1.isLt; have ha : (a.1 : ℕ) ≠ 0 := a.2
    have hb : (b.1 : ℕ) ≠ 0 := b.2; omega))⟩
  have hbot : (triangularChainGraph 2).induce {w : Fin 2 | (w : ℕ) ≠ 0} = ⊥ := by
    ext x y; have hxy : x = y := Subsingleton.elim x y; subst hxy; simp
  rw [hbot, SimpleGraph.hosoyaIndex_bot]

/-- Base value `a_3 = 2`: `triangularChainGraph 3` has `2` anchored monomer-dimer tilings. -/
theorem anchoredTriangularCount_three : anchoredTriangularCount 3 = 2 := by
  rw [anchoredTriangularCount_eq_hosoyaIndex_induce]
  have hiso : (triangularChainGraph 3).induce {w : Fin 3 | (w : ℕ) ≠ 0} ≃g
      (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun x ↦ ⟨(x.1 : ℕ) - 1, by have := x.1.isLt; have hx : (x.1 : ℕ) ≠ 0 := x.2; omega⟩
      invFun := fun i ↦ ⟨⟨(i : ℕ) + 1, by omega⟩, by simp⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext (by have hx : (x.1 : ℕ) ≠ 0 := x.2; simp; omega))
      right_inv := fun i ↦ Fin.ext (by simp)
      map_rel_iff' := by
        intro a b; have ha : (a.1 : ℕ) ≠ 0 := a.2; have hb : (b.1 : ℕ) ≠ 0 := b.2
        have ha_lt := a.1.isLt; have hb_lt := b.1.isLt
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        simp only [SimpleGraph.top_adj, ne_eq, Fin.ext_iff, SimpleGraph.induce_adj,
          triangularChainGraph_adj_iff]
        omega }
  rw [hiso.hosoyaIndex_eq, SimpleGraph.hosoyaIndex_top_fin_two]

/-- Even recurrence for anchored monomer-dimer tilings: for even `n ≥ 4`,
`a_n = a_{n-1} + a_{n-2}`. -/
theorem anchoredTriangularCount_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    anchoredTriangularCount n =
      anchoredTriangularCount (n - 1) + anchoredTriangularCount (n - 2) := by
  simp only [anchoredTriangularCount_eq_hosoyaIndex_induce]
  exact hosoyaIndex_induce_triangularChainGraph_even (by omega) heven (fun k ↦ k ≠ 0)
    (by omega) (by omega)

/-- Odd recurrence for anchored monomer-dimer tilings: for odd `n ≥ 4`,
`a_n = a_{n-1} + a_{n-2} + a_{n-3}`. -/
theorem anchoredTriangularCount_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    anchoredTriangularCount n =
      anchoredTriangularCount (n - 1) + anchoredTriangularCount (n - 2) +
        anchoredTriangularCount (n - 3) := by
  simp only [anchoredTriangularCount_eq_hosoyaIndex_induce]
  have hn5 : 5 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
  exact hosoyaIndex_induce_triangularChainGraph_odd (by omega) hodd (fun k ↦ k ≠ 0)
    (by omega) (by omega) (by omega)

/-- For every `n ≥ 1`, the anchored monomer-dimer tiling count of `triangularChainGraph n` equals
the period-`2` rotating-memory Fibonacci number `R_n^(2)`. -/
theorem anchoredTriangularCount_eq_rotatingMemoryFib {n : ℕ} (hn : 1 ≤ n) :
    anchoredTriangularCount n = rotatingMemoryFib 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
    · rw [anchoredTriangularCount_one, rotatingMemoryFib_one]
    · rw [anchoredTriangularCount_two, rotatingMemoryFib_two_two]
    · rw [anchoredTriangularCount_three, rotatingMemoryFib_two_odd le_rfl (by decide : Odd 3)]
      simp
    · rcases Nat.even_or_odd n with heven | hodd
      · rw [anchoredTriangularCount_even hn4 heven, rotatingMemoryFib_two_even (by omega) heven,
          ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega)]
      · have hn5 : 5 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
        rw [anchoredTriangularCount_odd hn4 hodd, rotatingMemoryFib_two_odd (by omega) hodd,
          ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
          ih (n - 3) (by omega) (by omega)]

end Recurrence

/-! ### Unconstrained Monomer-Dimer Tilings and Left-Endpoint Remark -/

section UnconstrainedTilings

private def induceUnivTriangularChainIso (n : ℕ) :
    (triangularChainGraph n).induce {w : Fin n | (fun _ ↦ True) (w : ℕ)} ≃g
      triangularChainGraph n where
  toFun x := x.1
  invFun i := ⟨i, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Even right-endpoint recurrence for the total matching count of `triangularChainGraph n`:
for even `n ≥ 2`, `Z(G_n) = Z(G_{n-1}) + Z(G_{n-2})`. -/
theorem hosoyaIndex_triangularChainGraph_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (triangularChainGraph n).hosoyaIndex =
      (triangularChainGraph (n - 1)).hosoyaIndex + (triangularChainGraph (n - 2)).hosoyaIndex := by
  have hrec := hosoyaIndex_induce_triangularChainGraph_even hn heven (fun _ ↦ True) trivial trivial
  rw [(induceUnivTriangularChainIso n).hosoyaIndex_eq,
    (induceUnivTriangularChainIso (n - 1)).hosoyaIndex_eq,
    (induceUnivTriangularChainIso (n - 2)).hosoyaIndex_eq] at hrec
  exact hrec

/-- Odd right-endpoint recurrence for the total matching count of `triangularChainGraph n`:
for odd `n ≥ 3`, `Z(G_n) = Z(G_{n-1}) + Z(G_{n-2}) + Z(G_{n-3})`. -/
theorem hosoyaIndex_triangularChainGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (triangularChainGraph n).hosoyaIndex =
      (triangularChainGraph (n - 1)).hosoyaIndex + (triangularChainGraph (n - 2)).hosoyaIndex +
        (triangularChainGraph (n - 3)).hosoyaIndex := by
  have hrec :=
    hosoyaIndex_induce_triangularChainGraph_odd hn hodd (fun _ ↦ True) trivial trivial trivial
  rw [(induceUnivTriangularChainIso n).hosoyaIndex_eq,
    (induceUnivTriangularChainIso (n - 1)).hosoyaIndex_eq,
    (induceUnivTriangularChainIso (n - 2)).hosoyaIndex_eq,
    (induceUnivTriangularChainIso (n - 3)).hosoyaIndex_eq] at hrec
  exact hrec

private lemma hosoyaIndex_triangularChainGraph_zero :
    (triangularChainGraph 0).hosoyaIndex = 1 := by
  have hbot : triangularChainGraph 0 = ⊥ := by ext x; exact Fin.elim0 x
  rw [hbot, SimpleGraph.hosoyaIndex_bot]

private lemma hosoyaIndex_triangularChainGraph_one :
    (triangularChainGraph 1).hosoyaIndex = 1 := by
  have hbot : triangularChainGraph 1 = ⊥ := by
    ext x y; have hxy : x = y := Subsingleton.elim x y; subst hxy; simp
  rw [hbot, SimpleGraph.hosoyaIndex_bot]

private lemma hosoyaIndex_triangularChainGraph_two :
    (triangularChainGraph 2).hosoyaIndex = 2 := by
  have hiso : triangularChainGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_rel_iff' := by
        intro a b; dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        simp only [SimpleGraph.top_adj, triangularChainGraph_adj_iff, ne_eq, Fin.ext_iff]
        omega }
  rw [hiso.hosoyaIndex_eq, SimpleGraph.hosoyaIndex_top_fin_two]

private lemma hosoyaIndex_triangularChainGraph_three :
    (triangularChainGraph 3).hosoyaIndex = 4 := by
  rw [hosoyaIndex_triangularChainGraph_odd le_rfl (by decide : Odd 3),
    hosoyaIndex_triangularChainGraph_two, hosoyaIndex_triangularChainGraph_one,
    hosoyaIndex_triangularChainGraph_zero]

/-- For every `n ≥ 2`, the total number of monomer-dimer tilings (matchings) of
`triangularChainGraph n` equals `2 * R_n^(2)`. -/
theorem hosoyaIndex_triangularChainGraph {n : ℕ} (hn : 2 ≤ n) :
    (triangularChainGraph n).hosoyaIndex = 2 * rotatingMemoryFib 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
    · rw [hosoyaIndex_triangularChainGraph_two, rotatingMemoryFib_two_two]
    · rw [hosoyaIndex_triangularChainGraph_three, rotatingMemoryFib_two_odd le_rfl (by decide)]
      simp
    · rcases Nat.even_or_odd n with heven | hodd
      · rw [hosoyaIndex_triangularChainGraph_even (by omega) heven,
          rotatingMemoryFib_two_even (by omega) heven, ih (n - 1) (by omega) (by omega),
          ih (n - 2) (by omega) (by omega), mul_add]
      · have hn5 : 5 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
        rw [hosoyaIndex_triangularChainGraph_odd (by omega) hodd,
          rotatingMemoryFib_two_odd (by omega) hodd, ih (n - 1) (by omega) (by omega),
          ih (n - 2) (by omega) (by omega), ih (n - 3) (by omega) (by omega)]
        ring

private lemma card_filter_mem_matchingFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    #(G.matchingFinsets.filter fun M ↦ s(u, v) ∈ M) =
      (G.induce {w : V | w ≠ u ∧ w ≠ v}).hosoyaIndex := by
  classical
  have hdel := G.hosoyaIndex_eq_deleteEdges_add_induce huv
  have hnot : #(G.matchingFinsets.filter fun M ↦ s(u, v) ∉ M) =
      (G.deleteEdges {s(u, v)}).hosoyaIndex := by
    rw [SimpleGraph.hosoyaIndex_def]; congr 1; ext M
    simp only [Finset.mem_filter, SimpleGraph.mem_matchingFinsets, SimpleGraph.isMatchingSet_iff,
      SimpleGraph.edgeSet_deleteEdges, Set.subset_sdiff, Set.disjoint_singleton_right,
      Finset.mem_coe]
    tauto
  have hsp : G.hosoyaIndex =
      #(G.matchingFinsets.filter fun M ↦ s(u, v) ∉ M) +
        #(G.matchingFinsets.filter fun M ↦ s(u, v) ∈ M) := by
    rw [SimpleGraph.hosoyaIndex_def, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
    congr 1; ext M; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  omega

/-- True left-endpoint decomposition for `n ≥ 4`: partitioning matchings of `G_n` by whether `v_1`
is a monomer, matched to `v_2`, or matched to `v_3` yields
`Z(G_n) = a_n + Z(G_{n-2}) + a_{n-2}`. -/
theorem hosoyaIndex_triangularChainGraph_left_decomp {n : ℕ} (hn : 4 ≤ n) :
    (triangularChainGraph n).hosoyaIndex =
      anchoredTriangularCount n + (triangularChainGraph (n - 2)).hosoyaIndex +
        anchoredTriangularCount (n - 2) := by
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩; let v2 : Fin n := ⟨2, by omega⟩
  have hne12 : v1 ≠ v2 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only [v1, v2] at hv; omega
  rw [SimpleGraph.hosoyaIndex_eq_induce_add_sum_neighbors (triangularChainGraph n) v0,
    triangularChainGraph_neighborFinset_zero (by omega), Finset.sum_pair hne12]
  have h0 : ((triangularChainGraph n).induce {w : Fin n | w ≠ v0}).hosoyaIndex =
      anchoredTriangularCount n := by
    rw [anchoredTriangularCount_eq_hosoyaIndex_induce]
    exact SimpleGraph.Iso.hosoyaIndex_eq
      { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Fin.ext h)⟩
        invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (congrArg Fin.val h)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have h1 : ((triangularChainGraph n).induce {w : Fin n | w ≠ v0 ∧ w ≠ v1}).hosoyaIndex =
      (triangularChainGraph (n - 2)).hosoyaIndex :=
    (triangularChainGraphDeleteFirstTwoIso (by omega)).hosoyaIndex_eq
  have h2 : ((triangularChainGraph n).induce {w : Fin n | w ≠ v0 ∧ w ≠ v2}).hosoyaIndex =
      anchoredTriangularCount (n - 2) := by
    rw [(triangularChainGraphDeleteZeroTwoIso (by omega)).hosoyaIndex_eq,
      SimpleGraph.hosoyaIndex_sum, SimpleGraph.hosoyaIndex_bot, mul_one,
      anchoredTriangularCount_eq_hosoyaIndex_induce]
  rw [h0, h1, h2, add_assoc]

/-- Counterexample witness at `n = 5` showing that `v_1` (`0`) can match with `v_3` (`2`),
refuting the left-endpoint sketch claim that `v_1` can only be a monomer or matched with `v_2`. -/
theorem exists_matching_triangularChainGraph_five_not_zero_one :
    {s((0 : Fin 5), 2)} ∈ (triangularChainGraph 5).matchingFinsets := by
  simp only [SimpleGraph.mem_matchingFinsets, Finset.coe_singleton,
    SimpleGraph.isMatchingSet_singleton_iff, SimpleGraph.mem_edgeSet]
  decide

/-- Counterexample witness at `n = 5` showing that matchings containing `{v_1, v_2}` have count
`4 = Z(G_3)` rather than `a_4 = 3`. -/
theorem card_filter_zero_one_triangularChainGraph_five_ne :
    #((triangularChainGraph 5).matchingFinsets.filter fun M ↦ s((0 : Fin 5), 1) ∈ M) = 4 ∧
      anchoredTriangularCount 4 = 3 := by
  constructor
  · have hadj : (triangularChainGraph 5).Adj 0 1 := by decide
    have hiso : (triangularChainGraph 5).induce {w : Fin 5 | w ≠ 0 ∧ w ≠ 1} ≃g
        triangularChainGraph 3 :=
      triangularChainGraphDeleteFirstTwoIso (n := 5) (by omega)
    rw [card_filter_mem_matchingFinsets (triangularChainGraph 5) hadj, hiso.hosoyaIndex_eq,
      hosoyaIndex_triangularChainGraph_three]
  · rw [anchoredTriangularCount_even le_rfl (by decide : Even 4),
      anchoredTriangularCount_three, anchoredTriangularCount_two]

end UnconstrainedTilings

end Papers.arxiv_2609_12569.RotatingMemoryFib
