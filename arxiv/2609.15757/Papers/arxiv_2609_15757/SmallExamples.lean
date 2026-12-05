module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2609_15757.BalancedGraph
public import Papers.arxiv_2609_15757.BalancedSourceCoding
public import Papers.arxiv_2609_15757.QuantumColoring

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Small Balanced Hadamard Graphs `(2, 4)` and `(3, 3)` via Their Shifts

This module formalizes Appendix D.4 (`\label{app:full-graphs}`) and Figure
`\label{fig:full-small-graphs}` (`balanced_graph_examples.pdf`) from Julius A. Zeiss, *"Optimal
entanglement-assisted source coding under a balanced-difference promise"* (`arXiv:2609.15757v1`),
under standard Lean axioms:

1. **Balanced complete multipartite carrier**: `completeMultipartite t m` as an alias of
   `SimpleGraph.completeEquipartiteGraph t m` on `Fin t × Fin m`.
2. **Binary graph `(q, n) = (2, 4)` (`ℓ = 2`)**: `16` vertices, degree `6`, explicit `6`-element
   shift set `balancedShiftsFinset 2 2 4`, `48` edges via the degree-sum formula, highlighted
   pairing shift `![0, 0, 1, 1]`, induced `SimpleGraph.Iso` from the even/odd coordinate-sum
   components to `completeMultipartite 4 2` (`K_{2,2,2,2}`), explicit `4`-clique, explicit
   `4`-coloring, classical `4`-message source protocol, and exact invariants `χ = χ_q = χ* = 4`.
3. **Ternary graph `(q, n) = (3, 3)` (`ℓ = 1`)**: `27` vertices, degree `6`, explicit `6`-element
   shift set `balancedShiftsFinset 3 1 3`, `81` edges via the degree-sum formula, highlighted
   shift `![0, 1, 2]` and its inverse `![0, 2, 1]` generating directed 3-cycles, induced
   `SimpleGraph.Iso` from each coordinate-sum component `{u | ∑ j, u j = r}` to
   `completeMultipartite 3 3` (`K_{3,3,3}`), explicit `3`-clique, explicit `3`-coloring, classical
   `3`-message source protocol, and exact invariants `χ = χ_q = χ* = 3`.
4. **Fourier wave neighbor summation**: explicit specialization of neighbor summation over the six
   shifts of `(2, 4)` and `(3, 3)`.

## Main declarations

* `Papers.«arxiv-2609.15757».completeMultipartite`,
  `Papers.«arxiv-2609.15757».chromaticNumber_completeMultipartite`.
* `Papers.«arxiv-2609.15757».card_word_two_four`,
  `Papers.«arxiv-2609.15757».balancedDegree_two_two_four`,
  `Papers.«arxiv-2609.15757».balancedShiftsFinset_two_two_four`,
  `Papers.«arxiv-2609.15757».card_edgeFinset_two_two_four`,
  `Papers.«arxiv-2609.15757».adj_add_0011`,
  `Papers.«arxiv-2609.15757».no_edge_between_parity_two_four`,
  `Papers.«arxiv-2609.15757».adj_iff_compl_two_four`,
  `Papers.«arxiv-2609.15757».iso_even_two_four`,
  `Papers.«arxiv-2609.15757».iso_odd_two_four`,
  `Papers.«arxiv-2609.15757».clique_two_four`,
  `Papers.«arxiv-2609.15757».isNClique_two_four`,
  `Papers.«arxiv-2609.15757».coloring_two_four`,
  `Papers.«arxiv-2609.15757».simpleGraph_quantumChromaticNumber_two_two_four`,
  `Papers.«arxiv-2609.15757».chromatic_invariants_two_two_four`.
* `Papers.«arxiv-2609.15757».card_word_three_three`,
  `Papers.«arxiv-2609.15757».balancedDegree_three_one_three`,
  `Papers.«arxiv-2609.15757».balancedShiftsFinset_three_one_three`,
  `Papers.«arxiv-2609.15757».card_edgeFinset_three_one_three`,
  `Papers.«arxiv-2609.15757».adj_add_012`,
  `Papers.«arxiv-2609.15757».adj_add_021`,
  `Papers.«arxiv-2609.15757».cycle_000_012_021`,
  `Papers.«arxiv-2609.15757».no_edge_between_coordSum_three_three`,
  `Papers.«arxiv-2609.15757».adj_iff_not_const_three_three`,
  `Papers.«arxiv-2609.15757».iso_component_three_three`,
  `Papers.«arxiv-2609.15757».clique_three_three`,
  `Papers.«arxiv-2609.15757».isNClique_three_three`,
  `Papers.«arxiv-2609.15757».coloring_three_three`,
  `Papers.«arxiv-2609.15757».simpleGraph_quantumChromaticNumber_three_one_three`,
  `Papers.«arxiv-2609.15757».chromatic_invariants_three_one_three`.

## Source correspondence

* `\label{app:full-graphs}`, `\label{fig:full-small-graphs}`:
  all declarations in this module.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset BigOperators Matrix

namespace Papers.arxiv_2609_15757

/-! ### 1. Canonical Balanced Complete Multipartite Carrier -/

/-- The balanced complete `t`-partite graph $K_{m,\ldots,m}$ with `t` parts of size `m`,
realized on `Fin t × Fin m` via `SimpleGraph.completeEquipartiteGraph t m`, where two vertices are
adjacent iff they lie in distinct parts (`p.1 ≠ q.1`). -/
abbrev completeMultipartite (t m : ℕ) : SimpleGraph (Fin t × Fin m) :=
  SimpleGraph.completeEquipartiteGraph t m

/-- Definitional expansion of `completeMultipartite`. -/
theorem completeMultipartite_def (t m : ℕ) :
    completeMultipartite t m = SimpleGraph.completeEquipartiteGraph t m :=
  rfl

/-- Adjacency characterization for `completeMultipartite`: `p` and `q` are adjacent if and only if
they lie in different parts (`p.1 ≠ q.1`). -/
theorem completeMultipartite_adj (t m : ℕ) (p q : Fin t × Fin m) :
    (completeMultipartite t m).Adj p q ↔ p.1 ≠ q.1 :=
  Iff.rfl

/-- The chromatic number of a nonempty balanced complete `t`-partite graph
`completeMultipartite t m` (`1 ≤ m`) equals `t`. -/
theorem chromaticNumber_completeMultipartite (t m : ℕ) (hm : 1 ≤ m) :
    (completeMultipartite t m).chromaticNumber = t := by
  rw [SimpleGraph.chromaticNumber_congr
      SimpleGraph.completeEquipartiteGraph.completeMultipartiteGraph,
    SimpleGraph.completeMultipartiteGraph.chromaticNumber _ (fun _ ↦ ⟨0, hm⟩),
    Fintype.card_fin]

/-- Edge count of `completeMultipartite t m`: `t.choose 2 * m ^ 2`. -/
theorem card_edgeFinset_completeMultipartite (t m : ℕ) :
    (completeMultipartite t m).edgeFinset.card = t.choose 2 * m ^ 2 :=
  SimpleGraph.card_edgeFinset_completeEquipartiteGraph

/-! ### 2. Small Graph `(q, n) = (2, 4)` (`ℓ = 2`, Two `K_{2,2,2,2}` Components) -/

/-- Vertex count of `balancedHadamardGraph 2 2 4`: `Fintype.card (Fin 4 → ZMod 2) = 16`. -/
theorem card_word_two_four :
    Fintype.card (Fin 4 → ZMod 2) = 16 := by
  simp

/-- Regular degree of `balancedHadamardGraph 2 2 4`: `balancedDegree 2 2 4 = 6`. -/
theorem balancedDegree_two_two_four :
    balancedDegree 2 2 4 = 6 := by
  decide

/-- `balancedHadamardGraph 2 2 4` is `6`-regular. -/
theorem isRegularOfDegree_two_two_four :
    (balancedHadamardGraph 2 2 4).IsRegularOfDegree 6 := by
  simpa [balancedDegree_two_two_four] using
    isRegularOfDegree_balancedHadamardGraph (q := 2) (ℓ := 2) (n := 4) (by decide) (by decide) rfl

/-- Explicit `6`-element balanced shift set $S_{2,4}$ of binary length-`4` words with Hamming weight
`2`. -/
theorem balancedShiftsFinset_two_two_four :
    balancedShiftsFinset 2 2 4 =
      {![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0],
        ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0]} := by
  decide

/-- Cardinality of the shift set $S_{2,4}$ equals `6`. -/
theorem card_balancedShiftsFinset_two_two_four :
    (balancedShiftsFinset 2 2 4).card = 6 := by
  rw [card_balancedShiftsFinset (q := 2) (ℓ := 2) (n := 4) rfl, balancedDegree_two_two_four]

/-- Edge count of `balancedHadamardGraph 2 2 4`: `48`, deduced from the degree-sum formula
`16 * 6 = 2 * 48`. -/
theorem card_edgeFinset_two_two_four :
    (balancedHadamardGraph 2 2 4).edgeFinset.card = 48 := by
  have hsum := (balancedHadamardGraph 2 2 4).sum_degrees_eq_twice_card_edges
  have hreg := isRegularOfDegree_two_two_four
  have hsum' : ∑ _v : Fin 4 → ZMod 2, 6 = 2 * (balancedHadamardGraph 2 2 4).edgeFinset.card := by
    simpa [hreg _] using hsum
  simp only [Finset.sum_const, Finset.card_univ, card_word_two_four, smul_eq_mul] at hsum'
  omega

/-- The highlighted shift `![0, 0, 1, 1]` from Figure `fig:full-small-graphs` is balanced for
`(2, 2, 4)`. -/
theorem isBalancedShift_0011 :
    IsBalancedShift 2 2 4 ![0, 0, 1, 1] := by
  decide

/-- Every word `u : Fin 4 → ZMod 2` is adjacent to `u + ![0, 0, 1, 1]` in
`balancedHadamardGraph 2 2 4`. -/
theorem adj_add_0011 (u : Fin 4 → ZMod 2) :
    (balancedHadamardGraph 2 2 4).Adj u (u + ![0, 0, 1, 1]) := by
  rw [balancedHadamardGraph_adj_iff (by decide) (by decide), add_sub_cancel_left]
  exact isBalancedShift_0011

/-- Adding `![0, 0, 1, 1]` modulo `2` is an involution pairing words `{u, u + ![0, 0, 1, 1]}`. -/
theorem add_0011_involutive (u : Fin 4 → ZMod 2) :
    u + ![0, 0, 1, 1] + ![0, 0, 1, 1] = u := by
  have h2 : (![0, 0, 1, 1] : Fin 4 → ZMod 2) + ![0, 0, 1, 1] = 0 := by decide
  rw [add_assoc, h2, add_zero]

/-- Explicit highlighted pairing `0000 ↔ 0011` from Figure `fig:full-small-graphs`. -/
theorem adj_0000_0011 :
    (balancedHadamardGraph 2 2 4).Adj ![0, 0, 0, 0] ![0, 0, 1, 1] := by
  simpa using adj_add_0011 ![0, 0, 0, 0]

/-- Explicit highlighted pairing `0101 ↔ 0110` from Figure `fig:full-small-graphs`. -/
theorem adj_0101_0110 :
    (balancedHadamardGraph 2 2 4).Adj ![0, 1, 0, 1] ![0, 1, 1, 0] := by
  have hsum : (![0, 1, 0, 1] : Fin 4 → ZMod 2) + ![0, 0, 1, 1] = ![0, 1, 1, 0] := by decide
  rw [← hsum]
  exact adj_add_0011 ![0, 1, 0, 1]

private lemma sum_eq_zero_of_isBalancedShift_two_four {s : Fin 4 → ZMod 2}
    (hs : IsBalancedShift 2 2 4 s) :
    ∑ j : Fin 4, s j = 0 := by
  have hfin : ∀ w : Fin 4 → ZMod 2, IsBalancedShift 2 2 4 w → ∑ j : Fin 4, w j = 0 := by
    decide
  exact hfin s hs

/-- No edge of `balancedHadamardGraph 2 2 4` crosses between the even and odd coordinate-sum
parity classes: adjacent vertices have equal coordinate sum modulo `2`. -/
theorem no_edge_between_parity_two_four {u v : Fin 4 → ZMod 2}
    (huv : (balancedHadamardGraph 2 2 4).Adj u v) :
    ∑ j : Fin 4, u j = ∑ j : Fin 4, v j := by
  have hs := (balancedHadamardGraph_adj_iff (q := 2) (ℓ := 2) (n := 4)
    (by decide) (by decide)).mp huv
  have hsub : ∑ j : Fin 4, (v - u) j = 0 := sum_eq_zero_of_isBalancedShift_two_four hs
  rw [show (∑ j : Fin 4, (v - u) j) = (∑ j : Fin 4, v j) - ∑ j : Fin 4, u j by
    simp [Finset.sum_sub_distrib]] at hsub
  exact (sub_eq_zero.mp hsub).symm

private lemma isBalancedShift_two_four_or_eq_ones_of_sum_eq_zero (d : Fin 4 → ZMod 2)
    (hd0 : d ≠ 0) (hsum : ∑ j : Fin 4, d j = 0) :
    IsBalancedShift 2 2 4 d ∨ d = fun _ ↦ 1 := by
  have hfin : ∀ w : Fin 4 → ZMod 2, w ≠ 0 → ∑ j : Fin 4, w j = 0 →
      IsBalancedShift 2 2 4 w ∨ w = fun _ ↦ 1 := by
    decide
  exact hfin d hd0 hsum

/-- Within each parity class (`∑ j, u j = ∑ j, v j`), distinct vertices `u ≠ v` are adjacent in
`balancedHadamardGraph 2 2 4` if and only if they are not bitwise complements
(`v ≠ u + fun _ ↦ 1`). -/
theorem adj_iff_compl_two_four {u v : Fin 4 → ZMod 2} (hne : u ≠ v)
    (hpar : ∑ j : Fin 4, u j = ∑ j : Fin 4, v j) :
    (balancedHadamardGraph 2 2 4).Adj u v ↔ v ≠ u + (fun _ ↦ 1) := by
  rw [balancedHadamardGraph_adj_iff (q := 2) (ℓ := 2) (n := 4) (by decide) (by decide)]
  constructor
  · intro hs hcompl
    have hones : v - u = fun _ ↦ 1 := by
      rw [hcompl, add_sub_cancel_left]
    have h0 : letterCount (fun _ : Fin 4 ↦ (1 : ZMod 2)) 0 = 2 := by
      simpa [hones] using hs 0
    have h0' : letterCount (fun _ : Fin 4 ↦ (1 : ZMod 2)) 0 = 0 := by decide
    omega
  · intro hncompl
    have hd0 : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
    have hsum : ∑ j : Fin 4, (v - u) j = 0 := by
      simp [Finset.sum_sub_distrib, hpar]
    rcases isBalancedShift_two_four_or_eq_ones_of_sum_eq_zero (v - u) hd0 hsum with hbal | hones
    · exact hbal
    · exfalso
      apply hncompl
      calc v = u + (v - u) := (add_sub_cancel u v).symm
        _ = u + (fun _ ↦ 1) := by rw [hones]

/-- Canonical part index `Fin 4` of `u : Fin 4 → ZMod 2`, identifying complementary pairs
`{u, u + 1111}` via `(u 1 - u 0, u 2 - u 0)`. -/
def partIndexTwoFour (u : Fin 4 → ZMod 2) : Fin 4 :=
  ⟨2 * (u 1 - u 0).val + (u 2 - u 0).val, by
    have h1 := ZMod.val_lt (u 1 - u 0)
    have h2 := ZMod.val_lt (u 2 - u 0)
    omega⟩

/-- Definitional expansion of `partIndexTwoFour`. -/
theorem partIndexTwoFour_def (u : Fin 4 → ZMod 2) :
    partIndexTwoFour u =
      ⟨2 * (u 1 - u 0).val + (u 2 - u 0).val, by
        have h1 := ZMod.val_lt (u 1 - u 0)
        have h2 := ZMod.val_lt (u 2 - u 0)
        omega⟩ :=
  rfl

/-- Complements `u` and `u + fun _ ↦ 1` share the same `partIndexTwoFour`. -/
@[simp]
theorem partIndexTwoFour_add_ones (u : Fin 4 → ZMod 2) :
    partIndexTwoFour (u + fun _ ↦ 1) = partIndexTwoFour u := by
  ext
  simp [partIndexTwoFour]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

private lemma partIndexTwoFour_eq_iff (u v : Fin 4 → ZMod 2) :
    partIndexTwoFour u = partIndexTwoFour v ↔
      u 1 - u 0 = v 1 - v 0 ∧ u 2 - u 0 = v 2 - v 0 := by
  constructor
  · intro h
    have hval := congrArg Fin.val h
    simp only [partIndexTwoFour] at hval
    have h1u := ZMod.val_lt (u 1 - u 0)
    have h2u := ZMod.val_lt (u 2 - u 0)
    have h1v := ZMod.val_lt (v 1 - v 0)
    have h2v := ZMod.val_lt (v 2 - v 0)
    exact ⟨ZMod.val_injective 2 (by omega), ZMod.val_injective 2 (by omega)⟩
  · rintro ⟨h1, h2⟩
    ext
    simp [partIndexTwoFour, h1, h2]

private lemma partIndexTwoFour_eq_iff_of_sum_eq {u v : Fin 4 → ZMod 2}
    (hpar : ∑ j : Fin 4, u j = ∑ j : Fin 4, v j) :
    partIndexTwoFour u = partIndexTwoFour v ↔ u = v ∨ v = u + fun _ ↦ 1 := by
  rw [partIndexTwoFour_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    let d : Fin 4 → ZMod 2 := v - u
    have hd1 : d 1 = d 0 := by
      calc v 1 - u 1 = (v 1 - v 0) - (u 1 - u 0) + (v 0 - u 0) := by ring
        _ = v 0 - u 0 := by rw [← h1, sub_self, zero_add]
    have hd2 : d 2 = d 0 := by
      calc v 2 - u 2 = (v 2 - v 0) - (u 2 - u 0) + (v 0 - u 0) := by ring
        _ = v 0 - u 0 := by rw [← h2, sub_self, zero_add]
    have hsum_d : d 0 + d 1 + d 2 + d 3 = 0 := by
      have h : ∑ j : Fin 4, d j = 0 := by simp [d, Finset.sum_sub_distrib, hpar]
      simpa [Fin.sum_univ_four, add_assoc] using h
    rw [hd1, hd2] at hsum_d
    have hd3 : d 3 = d 0 :=
      (by decide : ∀ a b : ZMod 2, a + a + a + b = 0 → b = a) (d 0) (d 3) hsum_d
    have hconst : ∀ j : Fin 4, d j = d 0 := fun j ↦ by
      fin_cases j
      · rfl
      · exact hd1
      · exact hd2
      · exact hd3
    rcases zmod2_cases (d 0) with hd0 | hd0
    · left
      ext j
      have hdj : v j - u j = 0 := by simpa [d, hd0] using hconst j
      exact (sub_eq_zero.mp hdj).symm
    · right
      ext j
      have hdj : v j - u j = 1 := by simpa [d, hd0] using hconst j
      rw [Pi.add_apply, ← hdj]
      ring
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · simp only [Pi.add_apply]
      constructor <;> ring

/-- Inverse coordinate map from `Fin 4 × Fin 2` into the parity component `{u | ∑ j, u j = r}`
for `balancedHadamardGraph 2 2 4`. -/
def wordOfPartTwoFour (r : ZMod 2) (p : Fin 4 × Fin 2) : Fin 4 → ZMod 2 :=
  let x₀ : ZMod 2 := (p.2.val : ZMod 2)
  let b₁ : ZMod 2 := ((p.1.val / 2 : ℕ) : ZMod 2)
  let b₂ : ZMod 2 := ((p.1.val % 2 : ℕ) : ZMod 2)
  ![x₀, x₀ + b₁, x₀ + b₂, r - (x₀ + (x₀ + b₁) + (x₀ + b₂))]

/-- The reconstructed word `wordOfPartTwoFour r p` lies in the parity class
`{u | ∑ j, u j = r}`. -/
theorem sum_wordOfPartTwoFour (r : ZMod 2) (p : Fin 4 × Fin 2) :
    ∑ j : Fin 4, wordOfPartTwoFour r p j = r := by
  simp only [wordOfPartTwoFour, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Explicit graph isomorphism from either coordinate-sum component `{u | ∑ j, u j = r}` (`r = 0`
or `r = 1`) of `balancedHadamardGraph 2 2 4` to `completeMultipartite 4 2` (`K_{2,2,2,2}`). -/
def isoComponentTwoFour (r : ZMod 2) :
    (balancedHadamardGraph 2 2 4).induce {u : Fin 4 → ZMod 2 | ∑ j : Fin 4, u j = r} ≃g
      completeMultipartite 4 2 where
  toFun u := (partIndexTwoFour u.1, ⟨(u.1 0).val, ZMod.val_lt (u.1 0)⟩)
  invFun p := ⟨wordOfPartTwoFour r p, sum_wordOfPartTwoFour r p⟩
  left_inv u := by
    refine Subtype.ext (funext fun j ↦ ?_)
    have hdiv : (partIndexTwoFour u.1).val / 2 = (u.1 1 - u.1 0).val := by
      have h1 := ZMod.val_lt (u.1 1 - u.1 0)
      have h2 := ZMod.val_lt (u.1 2 - u.1 0)
      simp only [partIndexTwoFour]
      omega
    have hmod : (partIndexTwoFour u.1).val % 2 = (u.1 2 - u.1 0).val := by
      have h1 := ZMod.val_lt (u.1 1 - u.1 0)
      have h2 := ZMod.val_lt (u.1 2 - u.1 0)
      simp only [partIndexTwoFour]
      omega
    have hb1 : (((partIndexTwoFour u.1).val / 2 : ℕ) : ZMod 2) = u.1 1 - u.1 0 := by
      rw [hdiv, ZMod.natCast_zmod_val]
    have hb2 : (((partIndexTwoFour u.1).val % 2 : ℕ) : ZMod 2) = u.1 2 - u.1 0 := by
      rw [hmod, ZMod.natCast_zmod_val]
    have hu_sum : u.1 0 + u.1 1 + u.1 2 + u.1 3 = r := by
      have h := u.2
      change ∑ k : Fin 4, u.1 k = r at h
      simpa [Fin.sum_univ_four, add_assoc] using h
    fin_cases j
    · simp [wordOfPartTwoFour]
    · simp [wordOfPartTwoFour, hb1]
    · simp [wordOfPartTwoFour, hb2]
    · have hlhs :
          (wordOfPartTwoFour r (partIndexTwoFour u.1, ⟨(u.1 0).val, ZMod.val_lt (u.1 0)⟩)) 3 =
            r - (u.1 0 + (u.1 0 + (u.1 1 - u.1 0)) + (u.1 0 + (u.1 2 - u.1 0))) := by
        simp [wordOfPartTwoFour, hb1, hb2]
      change (wordOfPartTwoFour r (partIndexTwoFour u.1, ⟨(u.1 0).val, ZMod.val_lt (u.1 0)⟩)) 3 =
        u.1 3
      rw [hlhs, ← sub_eq_zero]
      calc r - (u.1 0 + (u.1 0 + (u.1 1 - u.1 0)) + (u.1 0 + (u.1 2 - u.1 0))) - u.1 3
        _ = r - (u.1 0 + u.1 1 + u.1 2 + u.1 3) := by ring
        _ = 0 := sub_eq_zero.mpr hu_sum.symm
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext
    · have hp1 : p₁.val < 4 := p₁.isLt
      have h1 : (((p₁.val / 2 : ℕ) : ZMod 2)).val = p₁.val / 2 :=
        ZMod.val_natCast_of_lt (by omega)
      have h2 : (((p₁.val % 2 : ℕ) : ZMod 2)).val = p₁.val % 2 :=
        ZMod.val_natCast_of_lt (by omega)
      have hw1 : wordOfPartTwoFour r (p₁, p₂) 1 - wordOfPartTwoFour r (p₁, p₂) 0 =
          ((p₁.val / 2 : ℕ) : ZMod 2) := by
        simp [wordOfPartTwoFour]
      have hw2 : wordOfPartTwoFour r (p₁, p₂) 2 - wordOfPartTwoFour r (p₁, p₂) 0 =
          ((p₁.val % 2 : ℕ) : ZMod 2) := by
        simp [wordOfPartTwoFour]
      change (partIndexTwoFour (wordOfPartTwoFour r (p₁, p₂))).val = p₁.val
      simp only [partIndexTwoFour, hw1, hw2, h1, h2]
      omega
    · change ((wordOfPartTwoFour r (p₁, p₂) 0).val) = p₂.val
      simp [wordOfPartTwoFour, ZMod.val_natCast_of_lt p₂.isLt]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, completeMultipartite_adj, ne_eq, SimpleGraph.induce_adj]
    have hpar : ∑ j : Fin 4, u.1 j = ∑ j : Fin 4, v.1 j := u.2.trans v.2.symm
    by_cases heq : u.1 = v.1
    · have huv : u = v := Subtype.ext heq
      subst huv
      simp [SimpleGraph.irrefl]
    · rw [adj_iff_compl_two_four heq hpar, partIndexTwoFour_eq_iff_of_sum_eq hpar]
      simp [heq]

/-- Explicit graph isomorphism from the even-parity induced component `{u | ∑ j, u j = 0}` of
`balancedHadamardGraph 2 2 4` to `completeMultipartite 4 2` (`K_{2,2,2,2}`). -/
def iso_even_two_four :
    (balancedHadamardGraph 2 2 4).induce {u : Fin 4 → ZMod 2 | ∑ j : Fin 4, u j = 0} ≃g
      completeMultipartite 4 2 :=
  isoComponentTwoFour 0

/-- Explicit graph isomorphism from the odd-parity induced component `{u | ∑ j, u j = 1}` of
`balancedHadamardGraph 2 2 4` to `completeMultipartite 4 2` (`K_{2,2,2,2}`). -/
def iso_odd_two_four :
    (balancedHadamardGraph 2 2 4).induce {u : Fin 4 → ZMod 2 | ∑ j : Fin 4, u j = 1} ≃g
      completeMultipartite 4 2 :=
  isoComponentTwoFour 1

/-- Ordered tuple of four mutually adjacent words (`0000`, `0011`, `0101`, `0110`) in the even
component of `balancedHadamardGraph 2 2 4`, one from each independent part. -/
def cliqueVec_two_four : Fin 4 → (Fin 4 → ZMod 2) :=
  ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]

/-- Distinct entries of `cliqueVec_two_four` are adjacent in `balancedHadamardGraph 2 2 4`. -/
theorem cliqueVec_two_four_pairwise_adj :
    Pairwise fun i j ↦ (balancedHadamardGraph 2 2 4).Adj
      (cliqueVec_two_four i) (cliqueVec_two_four j) := by
  have h : ∀ i j : Fin 4, i ≠ j → (balancedHadamardGraph 2 2 4).Adj
      (cliqueVec_two_four i) (cliqueVec_two_four j) := by
    decide
  exact fun _ _ hij ↦ h _ _ hij

/-- Explicit `4`-clique `{0000, 0011, 0101, 0110}` in `balancedHadamardGraph 2 2 4`. -/
def clique_two_four : Finset (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]}

/-- The image of `cliqueVec_two_four` equals `clique_two_four`. -/
theorem image_cliqueVec_two_four :
    Finset.univ.image cliqueVec_two_four = clique_two_four := by
  decide

/-- `clique_two_four` is a `4`-clique in `balancedHadamardGraph 2 2 4`. -/
theorem isNClique_two_four :
    (balancedHadamardGraph 2 2 4).IsNClique 4 clique_two_four := by
  decide

/-- Explicit proper `4`-coloring of `balancedHadamardGraph 2 2 4`, assigning the same color
`partIndexTwoFour u` to each complementary pair `{u, u + 1111}` across both parity components. -/
def coloring_two_four : (balancedHadamardGraph 2 2 4).Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk partIndexTwoFour fun {u v} huv hcol ↦ by
    have hpar := no_edge_between_parity_two_four huv
    have hne : u ≠ v := (balancedHadamardGraph 2 2 4).ne_of_adj huv
    rcases (partIndexTwoFour_eq_iff_of_sum_eq hpar).mp hcol with hEq | hcompl
    · exact hne hEq
    · exact ((adj_iff_compl_two_four hne hpar).mp huv) hcompl

/-- In `coloring_two_four`, complementary words `u` and `u + 1111` receive the same color. -/
theorem coloring_two_four_add_ones (u : Fin 4 → ZMod 2) :
    coloring_two_four (u + fun _ ↦ 1) = coloring_two_four u :=
  partIndexTwoFour_add_ones u

/-- The classical chromatic number of `balancedHadamardGraph 2 2 4` equals `4`. -/
theorem chromaticNumber_two_two_four :
    (balancedHadamardGraph 2 2 4).chromaticNumber = 4 := by
  have hle := coloring_two_four.colorable.chromaticNumber_le
  have hge := isNClique_two_four.isClique.card_le_chromaticNumber
  rw [isNClique_two_four.card_eq] at hge
  exact le_antisymm (by simpa using hle) (by simpa using hge)

/-- The quantum chromatic number of `balancedHadamardGraph 2 2 4` equals `4`. -/
theorem quantumChromaticNumber_two_two_four :
    quantumChromaticNumber (balancedHadamardGraph 2 2 4) = 4 :=
  quantumChromaticNumber_balancedHadamardGraph_of_even (q := 2) (ℓ := 2) (n := 4)
    (by decide) (by decide) rfl (by decide)

/-- The canonical `SimpleGraph.quantumChromaticNumber` of `balancedHadamardGraph 2 2 4` equals
`4`. -/
theorem simpleGraph_quantumChromaticNumber_two_two_four :
    (balancedHadamardGraph 2 2 4).quantumChromaticNumber = 4 :=
  (quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber _).symm.trans
    quantumChromaticNumber_two_two_four

/-- The entanglement-assisted zero-error source-coding chromatic number of
`balancedHadamardGraph 2 2 4` equals `4`, with fixed-length cost `2` bits. -/
theorem entAssistedChromaticNumber_two_two_four :
    entAssistedChromaticNumber (balancedHadamardGraph 2 2 4) = 4 ∧
      Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph 2 2 4)) = 2 := by
  have h := entAssistedChromaticNumber_balancedHadamardGraph_of_even (q := 2) (ℓ := 2) (n := 4)
    (by decide) (by decide) rfl (by decide)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  decide

/-- Classical `4`-message deterministic source protocol (`dA = dB = 1`) for
`balancedHadamardGraph 2 2 4` obtained from `coloring_two_four`, attaining `χ*(G₂₄) = 4`. -/
noncomputable def classicalSourceProtocol_two_four :
    EntAssistedSourceProtocol (balancedHadamardGraph 2 2 4) 4 :=
  EntAssistedSourceProtocol.ofColoring coloring_two_four

/-- Combined chromatic invariant summary `χ = χ_q = χ* = 4` for `balancedHadamardGraph 2 2 4`. -/
theorem chromatic_invariants_two_two_four :
    (balancedHadamardGraph 2 2 4).chromaticNumber = 4 ∧
      (balancedHadamardGraph 2 2 4).quantumChromaticNumber = 4 ∧
      quantumChromaticNumber (balancedHadamardGraph 2 2 4) = 4 ∧
      entAssistedChromaticNumber (balancedHadamardGraph 2 2 4) = 4 :=
  ⟨chromaticNumber_two_two_four, simpleGraph_quantumChromaticNumber_two_two_four,
    quantumChromaticNumber_two_two_four, entAssistedChromaticNumber_two_two_four.1⟩

/-! ### 3. Small Graph `(q, n) = (3, 3)` (`ℓ = 1`, Three `K_{3,3,3}` Components) -/

/-- Vertex count of `balancedHadamardGraph 3 1 3`: `Fintype.card (Fin 3 → ZMod 3) = 27`. -/
theorem card_word_three_three :
    Fintype.card (Fin 3 → ZMod 3) = 27 := by
  simp

/-- Regular degree of `balancedHadamardGraph 3 1 3`: `balancedDegree 3 1 3 = 6`. -/
theorem balancedDegree_three_one_three :
    balancedDegree 3 1 3 = 6 := by
  decide

/-- `balancedHadamardGraph 3 1 3` is `6`-regular. -/
theorem isRegularOfDegree_three_one_three :
    (balancedHadamardGraph 3 1 3).IsRegularOfDegree 6 := by
  simpa [balancedDegree_three_one_three] using
    isRegularOfDegree_balancedHadamardGraph (q := 3) (ℓ := 1) (n := 3) (by decide) (by decide) rfl

/-- Explicit `6`-element balanced shift set $S_{3,3}$ consisting of the six permutations of
`![0, 1, 2]` over `ZMod 3`. -/
theorem balancedShiftsFinset_three_one_three :
    balancedShiftsFinset 3 1 3 =
      {![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} := by
  decide

/-- Cardinality of the shift set $S_{3,3}$ equals `6`. -/
theorem card_balancedShiftsFinset_three_one_three :
    (balancedShiftsFinset 3 1 3).card = 6 := by
  rw [card_balancedShiftsFinset (q := 3) (ℓ := 1) (n := 3) rfl, balancedDegree_three_one_three]

/-- Edge count of `balancedHadamardGraph 3 1 3`: `81`, deduced from the degree-sum formula
`27 * 6 = 2 * 81`. -/
theorem card_edgeFinset_three_one_three :
    (balancedHadamardGraph 3 1 3).edgeFinset.card = 81 := by
  have hsum := (balancedHadamardGraph 3 1 3).sum_degrees_eq_twice_card_edges
  have hreg := isRegularOfDegree_three_one_three
  have hsum' : ∑ _v : Fin 3 → ZMod 3, 6 = 2 * (balancedHadamardGraph 3 1 3).edgeFinset.card := by
    simpa [hreg _] using hsum
  simp only [Finset.sum_const, Finset.card_univ, card_word_three_three, smul_eq_mul] at hsum'
  omega

/-- The highlighted forward shift `![0, 1, 2]` from Figure `fig:full-small-graphs` is balanced for
`(3, 1, 3)`. -/
theorem isBalancedShift_012 :
    IsBalancedShift 3 1 3 ![0, 1, 2] := by
  decide

/-- The inverse highlighted shift `![0, 2, 1]` from Figure `fig:full-small-graphs` is balanced for
`(3, 1, 3)`. -/
theorem isBalancedShift_021 :
    IsBalancedShift 3 1 3 ![0, 2, 1] := by
  decide

/-- Every word `u : Fin 3 → ZMod 3` is adjacent to `u + ![0, 1, 2]` in
`balancedHadamardGraph 3 1 3`. -/
theorem adj_add_012 (u : Fin 3 → ZMod 3) :
    (balancedHadamardGraph 3 1 3).Adj u (u + ![0, 1, 2]) := by
  rw [balancedHadamardGraph_adj_iff (by decide) (by decide), add_sub_cancel_left]
  exact isBalancedShift_012

/-- Every word `u : Fin 3 → ZMod 3` is adjacent to `u + ![0, 2, 1]` in
`balancedHadamardGraph 3 1 3`. -/
theorem adj_add_021 (u : Fin 3 → ZMod 3) :
    (balancedHadamardGraph 3 1 3).Adj u (u + ![0, 2, 1]) := by
  rw [balancedHadamardGraph_adj_iff (by decide) (by decide), add_sub_cancel_left]
  exact isBalancedShift_021

/-- Iterating the highlighted shift `![0, 1, 2]` from any vertex `u` yields the 3-cycle
`u → u + 012 → u + 021 → u` in `balancedHadamardGraph 3 1 3`. -/
theorem add_012_three_cycle (u : Fin 3 → ZMod 3) :
    u + ![0, 1, 2] + ![0, 1, 2] = u + ![0, 2, 1] ∧
      u + ![0, 2, 1] + ![0, 1, 2] = u ∧
      (balancedHadamardGraph 3 1 3).Adj u (u + ![0, 1, 2]) ∧
      (balancedHadamardGraph 3 1 3).Adj (u + ![0, 1, 2]) (u + ![0, 2, 1]) ∧
      (balancedHadamardGraph 3 1 3).Adj (u + ![0, 2, 1]) u := by
  have h1 : (![0, 1, 2] : Fin 3 → ZMod 3) + ![0, 1, 2] = ![0, 2, 1] := by decide
  have h2 : (![0, 2, 1] : Fin 3 → ZMod 3) + ![0, 1, 2] = 0 := by decide
  have hc1 : u + ![0, 1, 2] + ![0, 1, 2] = u + ![0, 2, 1] := by rw [add_assoc, h1]
  have hc2 : u + ![0, 2, 1] + ![0, 1, 2] = u := by rw [add_assoc, h2, add_zero]
  refine ⟨hc1, hc2, adj_add_012 u, ?_, ?_⟩
  · rw [← hc1]
    exact adj_add_012 (u + ![0, 1, 2])
  · nth_rw 2 [← hc2]
    exact adj_add_012 (u + ![0, 2, 1])

/-- Iterating the inverse shift `![0, 2, 1]` reverses the 3-cycle `u → u + 021 → u + 012 → u`. -/
theorem add_021_three_cycle (u : Fin 3 → ZMod 3) :
    u + ![0, 2, 1] + ![0, 2, 1] = u + ![0, 1, 2] ∧
      u + ![0, 1, 2] + ![0, 2, 1] = u ∧
      (balancedHadamardGraph 3 1 3).Adj u (u + ![0, 2, 1]) ∧
      (balancedHadamardGraph 3 1 3).Adj (u + ![0, 2, 1]) (u + ![0, 1, 2]) ∧
      (balancedHadamardGraph 3 1 3).Adj (u + ![0, 1, 2]) u := by
  have h1 : (![0, 2, 1] : Fin 3 → ZMod 3) + ![0, 2, 1] = ![0, 1, 2] := by decide
  have h2 : (![0, 1, 2] : Fin 3 → ZMod 3) + ![0, 2, 1] = 0 := by decide
  have hc1 : u + ![0, 2, 1] + ![0, 2, 1] = u + ![0, 1, 2] := by rw [add_assoc, h1]
  have hc2 : u + ![0, 1, 2] + ![0, 2, 1] = u := by rw [add_assoc, h2, add_zero]
  refine ⟨hc1, hc2, adj_add_021 u, ?_, ?_⟩
  · rw [← hc1]
    exact adj_add_021 (u + ![0, 2, 1])
  · nth_rw 2 [← hc2]
    exact adj_add_021 (u + ![0, 1, 2])

/-- Explicit 3-cycle walk `000 → 012 → 021 → 000` in `balancedHadamardGraph 3 1 3` from Figure
`fig:full-small-graphs`. -/
def cycleWalk_000_012_021 :
    (balancedHadamardGraph 3 1 3).Walk ![0, 0, 0] ![0, 0, 0] :=
  have h01 : (balancedHadamardGraph 3 1 3).Adj ![0, 0, 0] ![0, 1, 2] := by decide
  have h12 : (balancedHadamardGraph 3 1 3).Adj ![0, 1, 2] ![0, 2, 1] := by decide
  have h20 : (balancedHadamardGraph 3 1 3).Adj ![0, 2, 1] ![0, 0, 0] := by decide
  SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))

/-- `cycleWalk_000_012_021` is a simple 3-cycle (`000 → 012 → 021 → 000`) of length `3`. -/
theorem cycle_000_012_021 :
    cycleWalk_000_012_021.IsCycle ∧ cycleWalk_000_012_021.length = 3 := by
  refine ⟨?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  have h01 : (![0, 0, 0] : Fin 3 → ZMod 3) ≠ ![0, 1, 2] := by decide
  have h02 : (![0, 0, 0] : Fin 3 → ZMod 3) ≠ ![0, 2, 1] := by decide
  have h12 : (![0, 1, 2] : Fin 3 → ZMod 3) ≠ ![0, 2, 1] := by decide
  have he1 : s((![0, 0, 0] : Fin 3 → ZMod 3), ![0, 1, 2]) ≠ s(![0, 1, 2], ![0, 2, 1]) := by
    decide
  have he2 : s((![0, 0, 0] : Fin 3 → ZMod 3), ![0, 1, 2]) ≠ s(![0, 2, 1], ![0, 0, 0]) := by
    decide
  have he3 : s((![0, 1, 2] : Fin 3 → ZMod 3), ![0, 2, 1]) ≠ s(![0, 2, 1], ![0, 0, 0]) := by
    decide
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp [cycleWalk_000_012_021, he1, he2, he3]
  · simp [cycleWalk_000_012_021]
  · simp [cycleWalk_000_012_021, h12]

private lemma sum_eq_zero_of_isBalancedShift_three_three {s : Fin 3 → ZMod 3}
    (hs : IsBalancedShift 3 1 3 s) :
    ∑ j : Fin 3, s j = 0 := by
  have hfin : ∀ w : Fin 3 → ZMod 3, IsBalancedShift 3 1 3 w → ∑ j : Fin 3, w j = 0 := by
    decide
  exact hfin s hs

/-- No edge of `balancedHadamardGraph 3 1 3` crosses between coordinate-sum classes modulo `3`:
adjacent vertices have equal coordinate sum `∑ j, u j = ∑ j, v j`. -/
theorem no_edge_between_coordSum_three_three {u v : Fin 3 → ZMod 3}
    (huv : (balancedHadamardGraph 3 1 3).Adj u v) :
    ∑ j : Fin 3, u j = ∑ j : Fin 3, v j := by
  have hs := (balancedHadamardGraph_adj_iff (q := 3) (ℓ := 1) (n := 3)
    (by decide) (by decide)).mp huv
  have hsub : ∑ j : Fin 3, (v - u) j = 0 := sum_eq_zero_of_isBalancedShift_three_three hs
  rw [show (∑ j : Fin 3, (v - u) j) = (∑ j : Fin 3, v j) - ∑ j : Fin 3, u j by
    simp [Finset.sum_sub_distrib]] at hsub
  exact (sub_eq_zero.mp hsub).symm

private lemma isBalancedShift_three_three_or_const_of_sum_eq_zero (d : Fin 3 → ZMod 3)
    (hsum : ∑ j : Fin 3, d j = 0) :
    IsBalancedShift 3 1 3 d ∨ ∃ c : ZMod 3, d = fun _ ↦ c := by
  have hfin : ∀ w : Fin 3 → ZMod 3, ∑ j : Fin 3, w j = 0 →
      IsBalancedShift 3 1 3 w ∨ ∃ c : ZMod 3, w = fun _ ↦ c := by
    decide
  exact hfin d hsum

/-- Within each coordinate-sum class (`∑ j, u j = ∑ j, v j`), two words `u, v` are adjacent in
`balancedHadamardGraph 3 1 3` if and only if their difference `v - u` is not constant.
Consequently, cosets of `{000, 111, 222}` form the independent triples in each component. -/
theorem adj_iff_not_const_three_three {u v : Fin 3 → ZMod 3}
    (hsum : ∑ j : Fin 3, u j = ∑ j : Fin 3, v j) :
    (balancedHadamardGraph 3 1 3).Adj u v ↔ ¬ ∃ c : ZMod 3, v - u = fun _ ↦ c := by
  rw [balancedHadamardGraph_adj_iff (q := 3) (ℓ := 1) (n := 3) (by decide) (by decide)]
  constructor
  · rintro hs ⟨c, hconst⟩
    have hc1 : c + 1 ≠ c := fun h ↦ by
      have h10 : (1 : ZMod 3) = 0 := by
        calc (1 : ZMod 3) = c + 1 - c := by ring
          _ = 0 := sub_eq_zero.mpr h
      exact (by decide : (1 : ZMod 3) ≠ 0) h10
    have h1 : letterCount (fun _ : Fin 3 ↦ c) (c + 1) = 1 := by
      simpa [hconst] using hs (c + 1)
    have h0 : letterCount (fun _ : Fin 3 ↦ c) (c + 1) = 0 := by
      rw [letterCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hEq
      exact hc1 hEq.symm
    omega
  · intro hnconst
    have hsum_d : ∑ j : Fin 3, (v - u) j = 0 := by
      simp [Finset.sum_sub_distrib, hsum]
    rcases isBalancedShift_three_three_or_const_of_sum_eq_zero (v - u) hsum_d with hbal | hconst
    · exact hbal
    · exact (hnconst hconst).elim

/-- Canonical part index `Fin 3` of `u : Fin 3 → ZMod 3`, given by `u 1 - u 0` (constant on every
coset `u + fun _ ↦ c`). -/
def partIndexThreeThree (u : Fin 3 → ZMod 3) : Fin 3 :=
  ⟨(u 1 - u 0).val, ZMod.val_lt (u 1 - u 0)⟩

/-- Definitional expansion of `partIndexThreeThree`. -/
theorem partIndexThreeThree_def (u : Fin 3 → ZMod 3) :
    partIndexThreeThree u = ⟨(u 1 - u 0).val, ZMod.val_lt (u 1 - u 0)⟩ :=
  rfl

/-- Adding a constant word `fun _ ↦ c` preserves `partIndexThreeThree`. -/
@[simp]
theorem partIndexThreeThree_add_const (u : Fin 3 → ZMod 3) (c : ZMod 3) :
    partIndexThreeThree (u + fun _ ↦ c) = partIndexThreeThree u := by
  ext
  simp [partIndexThreeThree]

private lemma partIndexThreeThree_eq_iff_const_of_sum_eq {u v : Fin 3 → ZMod 3}
    (hsum : ∑ j : Fin 3, u j = ∑ j : Fin 3, v j) :
    partIndexThreeThree u = partIndexThreeThree v ↔ ∃ c : ZMod 3, v - u = fun _ ↦ c := by
  have hval : partIndexThreeThree u = partIndexThreeThree v ↔ u 1 - u 0 = v 1 - v 0 := by
    constructor
    · intro h
      exact ZMod.val_injective 3 (congrArg Fin.val h)
    · intro h
      ext
      simp [partIndexThreeThree, h]
  rw [hval]
  constructor
  · intro hdiff
    let d : Fin 3 → ZMod 3 := v - u
    have hd1 : d 1 = d 0 := by
      calc v 1 - u 1 = (v 1 - v 0) - (u 1 - u 0) + (v 0 - u 0) := by ring
        _ = v 0 - u 0 := by rw [← hdiff, sub_self, zero_add]
    have hsum_d : d 0 + d 1 + d 2 = 0 := by
      have h : ∑ j : Fin 3, d j = 0 := by simp [d, Finset.sum_sub_distrib, hsum]
      simpa [Fin.sum_univ_three, add_assoc] using h
    rw [hd1] at hsum_d
    have hd2 : d 2 = d 0 :=
      (by decide : ∀ a b : ZMod 3, a + a + b = 0 → b = a) (d 0) (d 2) hsum_d
    refine ⟨d 0, funext fun j ↦ ?_⟩
    fin_cases j
    · rfl
    · exact hd1
    · exact hd2
  · rintro ⟨c, hconst⟩
    have hv0 : v 0 = u 0 + c := by
      rw [← congrFun hconst 0]
      simp
    have hv1 : v 1 = u 1 + c := by
      rw [← congrFun hconst 1]
      simp
    rw [hv0, hv1]
    ring

/-- Inverse coordinate map from `Fin 3 × Fin 3` into the coordinate-sum component
`{u | ∑ j, u j = r}` for `balancedHadamardGraph 3 1 3`. -/
def wordOfPartThreeThree (r : ZMod 3) (p : Fin 3 × Fin 3) : Fin 3 → ZMod 3 :=
  let x₀ : ZMod 3 := (p.2.val : ZMod 3)
  let d : ZMod 3 := (p.1.val : ZMod 3)
  ![x₀, x₀ + d, r - (x₀ + (x₀ + d))]

/-- The reconstructed word `wordOfPartThreeThree r p` lies in `{u | ∑ j, u j = r}`. -/
theorem sum_wordOfPartThreeThree (r : ZMod 3) (p : Fin 3 × Fin 3) :
    ∑ j : Fin 3, wordOfPartThreeThree r p j = r := by
  simp only [wordOfPartThreeThree, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Explicit graph isomorphism from each coordinate-sum component `{u | ∑ j, u j = r}`
(`r : ZMod 3`) of `balancedHadamardGraph 3 1 3` to `completeMultipartite 3 3` (`K_{3,3,3}`). -/
def iso_component_three_three (r : ZMod 3) :
    (balancedHadamardGraph 3 1 3).induce {u : Fin 3 → ZMod 3 | ∑ j : Fin 3, u j = r} ≃g
      completeMultipartite 3 3 where
  toFun u := (partIndexThreeThree u.1, ⟨(u.1 0).val, ZMod.val_lt (u.1 0)⟩)
  invFun p := ⟨wordOfPartThreeThree r p, sum_wordOfPartThreeThree r p⟩
  left_inv u := by
    refine Subtype.ext (funext fun j ↦ ?_)
    have hd : ((partIndexThreeThree u.1).val : ZMod 3) = u.1 1 - u.1 0 :=
      ZMod.natCast_zmod_val (u.1 1 - u.1 0)
    have hu_sum : u.1 0 + u.1 1 + u.1 2 = r := by
      have h := u.2
      change ∑ k : Fin 3, u.1 k = r at h
      simpa [Fin.sum_univ_three, add_assoc] using h
    fin_cases j
    · simp [wordOfPartThreeThree]
    · simp [wordOfPartThreeThree, hd]
    · have hlhs :
          (wordOfPartThreeThree r
            (partIndexThreeThree u.1, ⟨(u.1 0).val, ZMod.val_lt (u.1 0)⟩)) 2 =
            r - (u.1 0 + (u.1 0 + (u.1 1 - u.1 0))) := by
        simp [wordOfPartThreeThree, hd]
      change (wordOfPartThreeThree r
        (partIndexThreeThree u.1, ⟨(u.1 0).val, ZMod.val_lt (u.1 0)⟩)) 2 = u.1 2
      rw [hlhs, ← sub_eq_zero]
      calc r - (u.1 0 + (u.1 0 + (u.1 1 - u.1 0))) - u.1 2
        _ = r - (u.1 0 + u.1 1 + u.1 2) := by ring
        _ = 0 := sub_eq_zero.mpr hu_sum.symm
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext
    · have hw : wordOfPartThreeThree r (p₁, p₂) 1 - wordOfPartThreeThree r (p₁, p₂) 0 =
          (p₁.val : ZMod 3) := by
        simp [wordOfPartThreeThree]
      change (partIndexThreeThree (wordOfPartThreeThree r (p₁, p₂))).val = p₁.val
      simp only [partIndexThreeThree, hw, ZMod.val_natCast_of_lt p₁.isLt]
    · change (wordOfPartThreeThree r (p₁, p₂) 0).val = p₂.val
      simp [wordOfPartThreeThree, ZMod.val_natCast_of_lt p₂.isLt]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, completeMultipartite_adj, ne_eq, SimpleGraph.induce_adj]
    have hsum : ∑ j : Fin 3, u.1 j = ∑ j : Fin 3, v.1 j := u.2.trans v.2.symm
    rw [adj_iff_not_const_three_three hsum, partIndexThreeThree_eq_iff_const_of_sum_eq hsum]

/-- Ordered tuple of three mutually adjacent words (`000`, `012`, `021`) in component `0` of
`balancedHadamardGraph 3 1 3`, one from each independent triple and forming a highlighted `012`
3-cycle. -/
def cliqueVec_three_three : Fin 3 → (Fin 3 → ZMod 3) :=
  ![![0, 0, 0], ![0, 1, 2], ![0, 2, 1]]

/-- Distinct entries of `cliqueVec_three_three` are adjacent in `balancedHadamardGraph 3 1 3`. -/
theorem cliqueVec_three_three_pairwise_adj :
    Pairwise fun i j ↦ (balancedHadamardGraph 3 1 3).Adj
      (cliqueVec_three_three i) (cliqueVec_three_three j) := by
  have h : ∀ i j : Fin 3, i ≠ j → (balancedHadamardGraph 3 1 3).Adj
      (cliqueVec_three_three i) (cliqueVec_three_three j) := by
    decide
  exact fun _ _ hij ↦ h _ _ hij

/-- Explicit `3`-clique `{000, 012, 021}` in `balancedHadamardGraph 3 1 3`. -/
def clique_three_three : Finset (Fin 3 → ZMod 3) :=
  {![0, 0, 0], ![0, 1, 2], ![0, 2, 1]}

/-- The image of `cliqueVec_three_three` equals `clique_three_three`. -/
theorem image_cliqueVec_three_three :
    Finset.univ.image cliqueVec_three_three = clique_three_three := by
  decide

/-- `clique_three_three` is a `3`-clique in `balancedHadamardGraph 3 1 3`. -/
theorem isNClique_three_three :
    (balancedHadamardGraph 3 1 3).IsNClique 3 clique_three_three := by
  decide

/-- Explicit proper `3`-coloring of `balancedHadamardGraph 3 1 3`, sending `u ↦ u 1 - u 0` (viewed
in `Fin 3`). Each coset `{u, u + 111, u + 222}` receives the same color across all three
coordinate-sum components. -/
def coloring_three_three : (balancedHadamardGraph 3 1 3).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk partIndexThreeThree fun {u v} huv hcol ↦ by
    have hsum := no_edge_between_coordSum_three_three huv
    have hconst := (partIndexThreeThree_eq_iff_const_of_sum_eq hsum).mp hcol
    exact ((adj_iff_not_const_three_three hsum).mp huv) hconst

/-- In `coloring_three_three`, constant translates `u + fun _ ↦ c` receive the same color as `u`.
-/
theorem coloring_three_three_add_const (u : Fin 3 → ZMod 3) (c : ZMod 3) :
    coloring_three_three (u + fun _ ↦ c) = coloring_three_three u :=
  partIndexThreeThree_add_const u c

/-- The classical chromatic number of `balancedHadamardGraph 3 1 3` equals `3`. -/
theorem chromaticNumber_three_one_three :
    (balancedHadamardGraph 3 1 3).chromaticNumber = 3 := by
  have hle := coloring_three_three.colorable.chromaticNumber_le
  have hge := isNClique_three_three.isClique.card_le_chromaticNumber
  rw [isNClique_three_three.card_eq] at hge
  exact le_antisymm (by simpa using hle) (by simpa using hge)

/-- The quantum chromatic number of `balancedHadamardGraph 3 1 3` equals `3`. -/
theorem quantumChromaticNumber_three_one_three :
    quantumChromaticNumber (balancedHadamardGraph 3 1 3) = 3 :=
  quantumChromaticNumber_balancedHadamardGraph_of_even (q := 3) (ℓ := 1) (n := 3)
    (by decide) (by decide) rfl (by decide)

/-- The canonical `SimpleGraph.quantumChromaticNumber` of `balancedHadamardGraph 3 1 3` equals
`3`. -/
theorem simpleGraph_quantumChromaticNumber_three_one_three :
    (balancedHadamardGraph 3 1 3).quantumChromaticNumber = 3 :=
  (quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber _).symm.trans
    quantumChromaticNumber_three_one_three

/-- The entanglement-assisted zero-error source-coding chromatic number of
`balancedHadamardGraph 3 1 3` equals `3`, with fixed-length cost `2` bits. -/
theorem entAssistedChromaticNumber_three_one_three :
    entAssistedChromaticNumber (balancedHadamardGraph 3 1 3) = 3 ∧
      Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph 3 1 3)) = 2 := by
  have h := entAssistedChromaticNumber_balancedHadamardGraph_of_even (q := 3) (ℓ := 1) (n := 3)
    (by decide) (by decide) rfl (by decide)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  decide

/-- Classical `3`-message deterministic source protocol (`dA = dB = 1`) for
`balancedHadamardGraph 3 1 3` obtained from `coloring_three_three`, attaining `χ*(G₃₃) = 3`. -/
noncomputable def classicalSourceProtocol_three_three :
    EntAssistedSourceProtocol (balancedHadamardGraph 3 1 3) 3 :=
  EntAssistedSourceProtocol.ofColoring coloring_three_three

/-- Combined chromatic invariant summary `χ = χ_q = χ* = 3` for `balancedHadamardGraph 3 1 3`. -/
theorem chromatic_invariants_three_one_three :
    (balancedHadamardGraph 3 1 3).chromaticNumber = 3 ∧
      (balancedHadamardGraph 3 1 3).quantumChromaticNumber = 3 ∧
      quantumChromaticNumber (balancedHadamardGraph 3 1 3) = 3 ∧
      entAssistedChromaticNumber (balancedHadamardGraph 3 1 3) = 3 :=
  ⟨chromaticNumber_three_one_three, simpleGraph_quantumChromaticNumber_three_one_three,
    quantumChromaticNumber_three_one_three, entAssistedChromaticNumber_three_one_three.1⟩

/-! ### 4. Fourier Wave Neighbor Summation on Both Small Graphs -/

/-- Neighbor summation of a Fourier wave `fourierWave a` on `balancedHadamardGraph 2 2 4` adds the
six shifted values `fourierWave a (u + s) = fourierWave a s * fourierWave a u`. -/
theorem fourierWave_neighborSum_two_four (a u : Fin 4 → ZMod 2) :
    ((balancedHadamardGraph 2 2 4).adjMatrix ℂ *ᵥ fourierWave a) u =
      ∑ s ∈ balancedShiftsFinset 2 2 4, fourierWave a (u + s) ∧
      (∀ s ∈ balancedShiftsFinset 2 2 4,
        fourierWave a (u + s) = fourierWave a s * fourierWave a u) ∧
      ((balancedHadamardGraph 2 2 4).adjMatrix ℂ *ᵥ fourierWave a) u =
        (fourierEigenvalue (q := 2) (n := 4) 2 a : ℂ) * fourierWave a u := by
  refine ⟨adjMatrix_balancedHadamardGraph_mulVec_apply_eq_sum_shifts
      (q := 2) (ℓ := 2) (n := 4) (by decide) (by decide) _ u,
    fun s _ ↦ (fourierWave_add a u s).trans (mul_comm _ _), ?_⟩
  have h := congrFun (adjMatrix_balancedHadamardGraph_mulVec_fourierWave (q := 2) (ℓ := 2) (n := 4)
    (by decide) (by decide) a) u
  simpa [Pi.smul_apply, smul_eq_mul] using h

/-- Neighbor summation of a Fourier wave `fourierWave a` on `balancedHadamardGraph 3 1 3` adds the
six shifted values `fourierWave a (u + s) = fourierWave a s * fourierWave a u`. -/
theorem fourierWave_neighborSum_three_three (a u : Fin 3 → ZMod 3) :
    ((balancedHadamardGraph 3 1 3).adjMatrix ℂ *ᵥ fourierWave a) u =
      ∑ s ∈ balancedShiftsFinset 3 1 3, fourierWave a (u + s) ∧
      (∀ s ∈ balancedShiftsFinset 3 1 3,
        fourierWave a (u + s) = fourierWave a s * fourierWave a u) ∧
      ((balancedHadamardGraph 3 1 3).adjMatrix ℂ *ᵥ fourierWave a) u =
        (fourierEigenvalue (q := 3) (n := 3) 1 a : ℂ) * fourierWave a u := by
  refine ⟨adjMatrix_balancedHadamardGraph_mulVec_apply_eq_sum_shifts
      (q := 3) (ℓ := 1) (n := 3) (by decide) (by decide) _ u,
    fun s _ ↦ (fourierWave_add a u s).trans (mul_comm _ _), ?_⟩
  have h := congrFun (adjMatrix_balancedHadamardGraph_mulVec_fourierWave (q := 3) (ℓ := 1) (n := 3)
    (by decide) (by decide) a) u
  simpa [Pi.smul_apply, smul_eq_mul] using h

end Papers.arxiv_2609_15757
