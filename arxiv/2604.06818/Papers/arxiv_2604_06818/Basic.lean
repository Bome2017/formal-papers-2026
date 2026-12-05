module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Khosh-Ahang Ghasr, "Bounds for
   (strong) Roman k-dominations", arXiv:2604.06818, https://arxiv.org/abs/2604.06818, DOI:
   https://doi.org/10.1016/j.disc.2026.115168. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.StrongRoman
public import PaperLib.Combinatorics.SimpleGraph.RomanReduction
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Upper-Bound Coefficients and Basic Reductions for (Strong) Roman $k$-Domination

Foundational upper-bound coefficient arithmetic, rational and cleared-denominator equivalences,
and Section 2 / early Section 3 comparison, scaling, pendant-reduction, and pendant-subdivision
results on canonical `SimpleGraph` carriers from `PaperLib.Combinatorics.SimpleGraph`.

## Main declarations

- **Upper-bound coefficients**: `romanUpperNum`, `romanUpperCoeff`, `strongRomanNumer`,
  `strongRomanDen`, `strongRomanUpperCoeff`, together with parity, positivity, and
  cleared-denominator equivalence lemmas.
- **Comparison, normalization, and scaling bounds**: `exists_optimal_strongRomanDomFunc_normalized`,
  `strongRomanDominationNumber_between_dominationNumber`, `romanDominationNumber_mul_le_of_pos`,
  `strongRomanDominationNumber_mul_le_of_pos`, `romanDominationNumber_mul_add_one_fiber_bound`,
  `strongRomanDominationNumber_mul_add_one_zero_bound`.
- **Pendant and subdivision reductions**: `exists_optimal_romanDomFunc_leaf_eq_zero`,
  `exists_optimal_strongRomanDomFunc_leaf_eq_zero`, `romanDominationNumber_attachPendants_eq`,
  `strongRomanDominationNumber_attachPendants_eq`, `romanDominationNumber_deleteLeaf_eq`,
  `strongRomanDominationNumber_deleteLeaf_eq`, `ncard_leafNeighbors_eq_zero_of_subdivide`,
  `ncard_leafNeighbors_le_one_of_subdivide`.
- **Shared graph helpers**: `sum_eq_add_of_pair`, `sum_eq_of_singleton`,
  `isStrongRomanDomFunc_of_single_dom`.

## Source correspondence

Anchored to `manuscript.tex`:
- Definitions of $k$-RDF, $k$-SRDF, $\gamma_k$, $\gamma_k^s$ (lines 119–123) and external
  normalization `\label{2.4F}` (lines 157–159): `exists_optimal_strongRomanDomFunc_normalized`
  (recalled from `PaperLib.Combinatorics.SimpleGraph.StrongRoman`).
- `\label{Prop2.2}` (lines 160–163): `strongRomanDominationNumber_between_dominationNumber`.
- `\label{bound}`(1)–(3) (lines 172–178): `romanDominationNumber_mul_le_of_pos`,
  `strongRomanDominationNumber_mul_le_of_pos`, `romanDominationNumber_mul_add_one_fiber_bound`,
  `strongRomanDominationNumber_mul_add_one_zero_bound`.
- `\label{3.1}` (lines 239–245): `exists_optimal_romanDomFunc_leaf_eq_zero`,
  `exists_optimal_strongRomanDomFunc_leaf_eq_zero`, `romanDominationNumber_attachPendants_eq`,
  `strongRomanDominationNumber_attachPendants_eq`, `romanDominationNumber_deleteLeaf_eq`,
  `strongRomanDominationNumber_deleteLeaf_eq`.
- `\label{3.2}` (lines 254–260): `ncard_leafNeighbors_eq_zero_of_subdivide`,
  `ncard_leafNeighbors_le_one_of_subdivide`.

## Formalization Notes

See `Papers/arxiv_2604_06818/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for `\label{bound}`(4), and `\label{3.9}`.
-/

public section

namespace Papers.arxiv_2604_06818

open SimpleGraph

/-! ### 1. Upper-Bound Coefficients -/

section Coefficients

/-- Numerator of the sharp Roman $k$-domination coefficient (`romanUpperCoeff k`): `3 * k` for
even `k` and `3 * k + 1` for odd `k`. -/
def romanUpperNum (k : ℕ) : ℕ :=
  if Even k then 3 * k else 3 * k + 1

/-- Sharp upper-bound coefficient for Roman $k$-domination on connected graphs of order `≥ 3`:
`3 * k / 8` when `k` is even, `(3 * k + 1) / 8` when `k` is odd. -/
def romanUpperCoeff (k : ℕ) : ℚ :=
  (romanUpperNum k : ℚ) / 8

/-- Numerator of the sharp strong Roman $k$-domination coefficient: `2 * k` when `k ∈ {2, 4, 6}`,
and `romanUpperNum k` otherwise. -/
def strongRomanNumer (k : ℕ) : ℕ :=
  if k = 2 ∨ k = 4 ∨ k = 6 then 2 * k else romanUpperNum k

/-- Denominator of the sharp strong Roman $k$-domination coefficient: `5` when `k ∈ {2, 4, 6}`,
and `8` otherwise. -/
def strongRomanDen (k : ℕ) : ℕ :=
  if k = 2 ∨ k = 4 ∨ k = 6 then 5 else 8

/-- Sharp upper-bound coefficient for strong Roman $k$-domination on connected graphs of
order `≥ 3`: `2 * k / 5` for `k ∈ {2, 4, 6}`, `3 * k / 8` for even `k ≥ 8`, and
`(3 * k + 1) / 8` for odd `k`. -/
def strongRomanUpperCoeff (k : ℕ) : ℚ :=
  (strongRomanNumer k : ℚ) / (strongRomanDen k : ℚ)

theorem romanUpperNum_def (k : ℕ) :
    romanUpperNum k = if Even k then 3 * k else 3 * k + 1 := by rfl

theorem romanUpperCoeff_def (k : ℕ) :
    romanUpperCoeff k = (romanUpperNum k : ℚ) / 8 := by rfl

theorem strongRomanNumer_def (k : ℕ) :
    strongRomanNumer k = if k = 2 ∨ k = 4 ∨ k = 6 then 2 * k else romanUpperNum k := by rfl

theorem strongRomanDen_def (k : ℕ) :
    strongRomanDen k = if k = 2 ∨ k = 4 ∨ k = 6 then 5 else 8 := by rfl

theorem strongRomanUpperCoeff_def (k : ℕ) :
    strongRomanUpperCoeff k = (strongRomanNumer k : ℚ) / (strongRomanDen k : ℚ) := by rfl

@[simp]
theorem romanUpperNum_of_even {k : ℕ} (hk : Even k) : romanUpperNum k = 3 * k := by
  simp [romanUpperNum, hk]

@[simp]
theorem romanUpperNum_of_odd {k : ℕ} (hk : Odd k) : romanUpperNum k = 3 * k + 1 := by
  simp [romanUpperNum, Nat.not_even_iff_odd.mpr hk]

@[simp]
theorem strongRomanDen_pos (k : ℕ) : 0 < strongRomanDen k := by
  simp only [strongRomanDen]
  split_ifs <;> omega

theorem two_mul_add_one_div_two_eq_romanUpperNum (k : ℕ) :
    2 * ((3 * k + 1) / 2) = romanUpperNum k := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [romanUpperNum_of_even (even_two_mul m)]; omega
  · rw [romanUpperNum_of_odd (odd_two_mul_add_one m)]; omega

theorem even_romanUpperNum (k : ℕ) : Even (romanUpperNum k) := by
  rw [← two_mul_add_one_div_two_eq_romanUpperNum]
  exact even_two_mul _

theorem three_mul_le_romanUpperNum (k : ℕ) : 3 * k ≤ romanUpperNum k := by
  simp only [romanUpperNum]; split_ifs <;> omega

theorem romanUpperNum_le_three_mul_add_one (k : ℕ) : romanUpperNum k ≤ 3 * k + 1 := by
  simp only [romanUpperNum]; split_ifs <;> omega

theorem romanUpperNum_pos {k : ℕ} (hk : 1 ≤ k) : 0 < romanUpperNum k := by
  have := three_mul_le_romanUpperNum k; omega

theorem strongRomanNumer_two_four_six {k : ℕ} (hk : k = 2 ∨ k = 4 ∨ k = 6) :
    strongRomanNumer k = 2 * k ∧ strongRomanDen k = 5 := by
  simp [strongRomanNumer, strongRomanDen, hk]

theorem strongRomanNumer_not_two_four_six {k : ℕ} (hk : k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6) :
    strongRomanNumer k = romanUpperNum k ∧ strongRomanDen k = 8 := by
  simp [strongRomanNumer, strongRomanDen, hk.1, hk.2.1, hk.2.2]

theorem strongRomanNumer_pos {k : ℕ} (hk : 1 ≤ k) : 0 < strongRomanNumer k := by
  simp only [strongRomanNumer]
  split_ifs
  · omega
  · exact romanUpperNum_pos hk

theorem romanUpperNum_mul_strongRomanDen_le (k : ℕ) :
    romanUpperNum k * strongRomanDen k ≤ strongRomanNumer k * 8 := by
  simp only [strongRomanNumer, strongRomanDen]
  split_ifs with h
  · rcases h with rfl | rfl | rfl <;> decide
  · exact le_rfl

theorem romanUpperCoeff_le_strongRomanUpperCoeff (k : ℕ) :
    romanUpperCoeff k ≤ strongRomanUpperCoeff k := by
  rw [romanUpperCoeff_def, strongRomanUpperCoeff_def, div_le_div_iff₀ (by norm_num)
    (by exact_mod_cast strongRomanDen_pos k)]
  exact_mod_cast romanUpperNum_mul_strongRomanDen_le k

theorem mul_le_romanUpperCoeff_mul_iff {k n m : ℕ} :
    (m : ℚ) ≤ romanUpperCoeff k * (n : ℚ) ↔ 8 * m ≤ romanUpperNum k * n := by
  rw [romanUpperCoeff_def, div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_comm (m : ℚ) 8]
  exact_mod_cast Iff.rfl

theorem lt_romanUpperCoeff_mul_iff {k n m : ℕ} :
    (m : ℚ) < romanUpperCoeff k * (n : ℚ) ↔ 8 * m < romanUpperNum k * n := by
  rw [romanUpperCoeff_def, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num), mul_comm (m : ℚ) 8]
  exact_mod_cast Iff.rfl

theorem eq_romanUpperCoeff_mul_iff {k n m : ℕ} :
    (m : ℚ) = romanUpperCoeff k * (n : ℚ) ↔ 8 * m = romanUpperNum k * n := by
  rw [romanUpperCoeff_def, div_mul_eq_mul_div, eq_div_iff (by norm_num), mul_comm (m : ℚ) 8]
  exact_mod_cast Iff.rfl

theorem mul_le_strongRomanUpperCoeff_mul_iff {k n m : ℕ} :
    (m : ℚ) ≤ strongRomanUpperCoeff k * (n : ℚ) ↔
      strongRomanDen k * m ≤ strongRomanNumer k * n := by
  rw [strongRomanUpperCoeff_def, div_mul_eq_mul_div,
    le_div_iff₀ (by exact_mod_cast strongRomanDen_pos k), mul_comm (m : ℚ)]
  exact_mod_cast Iff.rfl

theorem lt_strongRomanUpperCoeff_mul_iff {k n m : ℕ} :
    (m : ℚ) < strongRomanUpperCoeff k * (n : ℚ) ↔
      strongRomanDen k * m < strongRomanNumer k * n := by
  rw [strongRomanUpperCoeff_def, div_mul_eq_mul_div,
    lt_div_iff₀ (by exact_mod_cast strongRomanDen_pos k), mul_comm (m : ℚ)]
  exact_mod_cast Iff.rfl

theorem eq_strongRomanUpperCoeff_mul_iff {k n m : ℕ} :
    (m : ℚ) = strongRomanUpperCoeff k * (n : ℚ) ↔
      strongRomanDen k * m = strongRomanNumer k * n := by
  rw [strongRomanUpperCoeff_def, div_mul_eq_mul_div,
    eq_div_iff (by exact_mod_cast (strongRomanDen_pos k).ne'), mul_comm (m : ℚ)]
  exact_mod_cast Iff.rfl

theorem mul_romanUpperCoeff_four (k : ℕ) :
    8 * ((3 * k + 1) / 2) = romanUpperNum k * 4 := by
  have := two_mul_add_one_div_two_eq_romanUpperNum k; omega

theorem eight_mul_lt_romanUpperNum_mul_three {k : ℕ} (hk : 2 ≤ k) :
    8 * k < romanUpperNum k * 3 := by
  have := three_mul_le_romanUpperNum k; omega

theorem strongRomanDen_mul_lt_numer_mul_three {k : ℕ} (hk : 2 ≤ k) :
    strongRomanDen k * k < strongRomanNumer k * 3 := by
  simp only [strongRomanDen, strongRomanNumer]
  split_ifs
  · omega
  · have := three_mul_le_romanUpperNum k; omega

theorem strongRomanDen_mul_lt_numer_mul_six {k : ℕ} (hk : 2 ≤ k) :
    strongRomanDen k * (2 * k) < strongRomanNumer k * 6 := by
  simp only [strongRomanDen, strongRomanNumer]
  split_ifs with h
  · rcases h with rfl | rfl | rfl <;> decide
  · have hk3 : 3 ≤ k := by
      by_contra hlt
      have : k = 2 := by omega
      subst this
      simp at h
    have := three_mul_le_romanUpperNum k
    omega

end Coefficients

/-! ### 2. Section 2 Comparison, Scaling, and Section 3 Pendant Reductions -/

section BasicResults

variable {V : Type*} [Fintype V]

/-- Lemma `\label{2.4F}` (\cite[Lemma 2.4]{Fahimeh}): every finite graph admits an optimal
$k$-SRDF taking no positive values strictly below `k / 2` (`f v = 0 ∨ k ≤ 2 * f v`). -/
theorem exists_optimal_strongRomanDomFunc_normalized (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧
      ∑ v : V, f v = G.strongRomanDominationNumber k ∧
      ∀ v : V, f v = 0 ∨ k ≤ 2 * f v :=
  G.exists_isStrongRomanDomFunc_zero_or_two_mul_ge k

/-- Two-sided comparison between strong Roman $k$-domination and domination number:
`((k + 1) / 2) * G.dominationNumber ≤ G.strongRomanDominationNumber k ≤ k * G.dominationNumber`. -/
theorem strongRomanDominationNumber_between_dominationNumber (G : SimpleGraph V) (k : ℕ) :
    (k + 1) / 2 * G.dominationNumber ≤ G.strongRomanDominationNumber k ∧
      G.strongRomanDominationNumber k ≤ k * G.dominationNumber :=
  ⟨G.mul_dominationNumber_le_strongRomanDominationNumber k,
    G.strongRomanDominationNumber_le_mul_dominationNumber k⟩

/-- Multiplicative scaling bound `G.romanKDominationNumber (c * k) ≤ c * G.romanKDominationNumber k`
for all `c, k : ℕ`. -/
theorem romanDominationNumber_mul_le_of_pos (G : SimpleGraph V) (c k : ℕ) :
    G.romanKDominationNumber (c * k) ≤ c * G.romanKDominationNumber k :=
  G.romanKDominationNumber_mul_le c k

/-- Multiplicative scaling bound
`G.strongRomanDominationNumber (c * k) ≤ c * G.strongRomanDominationNumber k` for all `c, k : ℕ`. -/
theorem strongRomanDominationNumber_mul_le_of_pos (G : SimpleGraph V) (c k : ℕ) :
    G.strongRomanDominationNumber (c * k) ≤ c * G.strongRomanDominationNumber k :=
  G.strongRomanDominationNumber_mul_le c k

/-- Shifted scaling bound for `(c * k + 1)` Roman $k$-domination in terms of the fiber sum over
values `0 ≤ i ≤ k / 2` of an optimal $k$-RDF. -/
theorem romanDominationNumber_mul_add_one_fiber_bound (G : SimpleGraph V) {c k : ℕ} (hc : 1 ≤ c)
    (hk : 1 ≤ k) {f : V → ℕ} (hf : G.IsRomanDomFunc k f)
    (hsum : ∑ v : V, f v = G.romanKDominationNumber k) :
    G.romanKDominationNumber (c * k + 1) ≤
        c * G.romanKDominationNumber k +
          ∑ i ∈ Finset.range (k / 2 + 1), (Finset.univ.filter fun v : V ↦ f v = i).card ∧
      c * G.romanKDominationNumber k +
          ∑ i ∈ Finset.range (k / 2 + 1), (Finset.univ.filter fun v : V ↦ f v = i).card ≤
        c * G.romanKDominationNumber k + Fintype.card V := by
  classical
  have hfib : (∑ i ∈ Finset.range (k / 2 + 1), (Finset.univ.filter fun v : V ↦ f v = i).card) =
      (Finset.univ.filter fun v : V ↦ 2 * f v ≤ k).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range (k / 2 + 1) : Set ℕ)
        fun i ↦ Finset.univ.filter fun v : V ↦ f v = i := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hij (hv₁.symm.trans hv₂)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ by omega, fun hv ↦ ⟨f v, by omega, rfl⟩⟩
  rw [hfib]
  exact G.romanKDominationNumber_mul_add_one_le hc hk hf hsum

/-- Shifted scaling bound for `(c * k + 1)` strong Roman $k$-domination in terms of the zero fiber
of an optimal $k$-SRDF. -/
theorem strongRomanDominationNumber_mul_add_one_zero_bound (G : SimpleGraph V) {c k : ℕ}
    (hc : 1 ≤ c) (hk : 1 ≤ k) {f : V → ℕ} (hf : G.IsStrongRomanDomFunc k f)
    (hsum : ∑ v : V, f v = G.strongRomanDominationNumber k) :
    G.strongRomanDominationNumber (c * k + 1) ≤
        c * G.strongRomanDominationNumber k +
          (Fintype.card V - (Finset.univ.filter fun v : V ↦ f v = 0).card) ∧
      c * G.strongRomanDominationNumber k +
          (Fintype.card V - (Finset.univ.filter fun v : V ↦ f v = 0).card) ≤
        (c + 1) * G.strongRomanDominationNumber k :=
  G.strongRomanDominationNumber_mul_add_one_le hc hk hf hsum

/-- Optimal $k$-RDF assigning `k` to a vertex `v` with at least two leaf neighbors and `0` to
every leaf neighbor of `v`. -/
theorem exists_optimal_romanDomFunc_leaf_eq_zero (G : SimpleGraph V) (k : ℕ) {v : V}
    (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    ∃ f : V → ℕ, G.IsRomanDomFunc k f ∧ ∑ x : V, f x = G.romanKDominationNumber k ∧
      f v = k ∧ ∀ w ∈ G.leafNeighbors v, f w = 0 :=
  G.exists_isRomanDomFunc_eq_and_leaf_eq_zero k hr

/-- Optimal $k$-SRDF assigning `k` to a vertex `v` with at least two leaf neighbors and `0` to
every leaf neighbor of `v`. -/
theorem exists_optimal_strongRomanDomFunc_leaf_eq_zero (G : SimpleGraph V) (k : ℕ) {v : V}
    (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    ∃ f : V → ℕ, G.IsStrongRomanDomFunc k f ∧ ∑ x : V, f x = G.strongRomanDominationNumber k ∧
      f v = k ∧ ∀ w ∈ G.leafNeighbors v, f w = 0 :=
  G.exists_isStrongRomanDomFunc_eq_and_leaf_eq_zero k hr

/-- Attaching `m` pendant edges at a vertex `v` with at least two leaf neighbors preserves
`romanKDominationNumber`. -/
theorem romanDominationNumber_attachPendants_eq [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {v : V} (m : ℕ) (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    (G.attachPendants (fun x ↦ if x = v then m else 0)).romanKDominationNumber k =
      G.romanKDominationNumber k :=
  SimpleGraph.romanKDominationNumber_attachPendants_eq G k m hr

/-- Attaching `m` pendant edges at a vertex `v` with at least two leaf neighbors preserves
`strongRomanDominationNumber`. -/
theorem strongRomanDominationNumber_attachPendants_eq [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {v : V} (m : ℕ) (hr : 2 ≤ (G.leafNeighbors v).ncard) :
    (G.attachPendants (fun x ↦ if x = v then m else 0)).strongRomanDominationNumber k =
      G.strongRomanDominationNumber k :=
  SimpleGraph.strongRomanDominationNumber_attachPendants_eq G k m hr

/-- Deleting a leaf neighbor `w` of a vertex `v` having at least three leaf neighbors preserves
`romanKDominationNumber`. -/
theorem romanDominationNumber_deleteLeaf_eq [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {v w : V} (hw : w ∈ G.leafNeighbors v) (hr : 3 ≤ (G.leafNeighbors v).ncard) :
    (G.induce ({w} : Set V)ᶜ).romanKDominationNumber k = G.romanKDominationNumber k :=
  SimpleGraph.romanKDominationNumber_induce_compl_leaf_eq G k hw hr

/-- Deleting a leaf neighbor `w` of a vertex `v` having at least three leaf neighbors preserves
`strongRomanDominationNumber`. -/
theorem strongRomanDominationNumber_deleteLeaf_eq [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {v w : V} (hw : w ∈ G.leafNeighbors v) (hr : 3 ≤ (G.leafNeighbors v).ncard) :
    (G.induce ({w} : Set V)ᶜ).strongRomanDominationNumber k = G.strongRomanDominationNumber k :=
  SimpleGraph.strongRomanDominationNumber_induce_compl_leaf_eq G k hw hr

/-- Subdivided pendant vanishing for even `k`: if every optimal $k$-RDF of
`H.subdivideLeafNeighbors u` assigns `< k / 2` to `Sum.inl u`, then `u` has no leaf neighbors
in `H`. -/
theorem ncard_leafNeighbors_eq_zero_of_subdivide (H : SimpleGraph V) (u : V)
    [Fintype (H.leafNeighbors u)] {k : ℕ} (hk : Even k)
    (hu : ∀ f : V ⊕ H.leafNeighbors u → ℕ,
      (H.subdivideLeafNeighbors u).IsRomanDomFunc k f →
      ∑ x : V ⊕ H.leafNeighbors u, f x = (H.subdivideLeafNeighbors u).romanKDominationNumber k →
      2 * f (Sum.inl u) < k) :
    (H.leafNeighbors u).ncard = 0 :=
  H.ncard_leafNeighbors_eq_zero_of_subdivideLeafNeighbors u hk hu

/-- Subdivided pendant bound for odd `k ≥ 2`: if every optimal $k$-SRDF of
`H.subdivideLeafNeighbors u` assigns `< k / 2` to `Sum.inl u`, then `u` has at most one leaf
neighbor in `H`. -/
theorem ncard_leafNeighbors_le_one_of_subdivide (H : SimpleGraph V) (u : V)
    [Fintype (H.leafNeighbors u)] {k : ℕ} (hk2 : 2 ≤ k) (hk : Odd k)
    (hu : ∀ f : V ⊕ H.leafNeighbors u → ℕ,
      (H.subdivideLeafNeighbors u).IsStrongRomanDomFunc k f →
      ∑ x : V ⊕ H.leafNeighbors u, f x =
        (H.subdivideLeafNeighbors u).strongRomanDominationNumber k →
      2 * f (Sum.inl u) < k) :
    (H.leafNeighbors u).ncard ≤ 1 :=
  H.ncard_leafNeighbors_le_one_of_subdivideLeafNeighbors u hk2 hk hu

end BasicResults

/-! ### 3. Shared Finite-Sum and Single-Dominator Helpers -/

section SharedHelpers

/-- Sum of `f` over a two-element finset `{a, b}` (`a ≠ b`). -/
theorem sum_eq_add_of_pair {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (hs : s = {a, b}) (hab : a ≠ b) (f : α → ℕ) : ∑ v ∈ s, f v = f a + f b := by
  rw [hs, Finset.sum_pair hab]

/-- Sum of `f` over a singleton finset `{a}`. -/
theorem sum_eq_of_singleton {α : Type*} {s : Finset α} {a : α}
    (hs : s = {a}) (f : α → ℕ) : ∑ v ∈ s, f v = f a := by
  rw [hs, Finset.sum_singleton]

/-- Sufficient single-strong-neighbor criterion for `G.IsStrongRomanDomFunc k f`. -/
theorem isStrongRomanDomFunc_of_single_dom {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hle : ∀ v : V, f v ≤ k)
    (hdom : ∀ u : V, k ≤ 2 * f u ∨ ∃ v : V, G.Adj u v ∧ k < 2 * f v ∧ k ≤ f u + f v) :
    G.IsStrongRomanDomFunc k f := by
  classical
  rw [isStrongRomanDomFunc_iff]
  refine ⟨hle, fun u hu ↦ ?_⟩
  obtain ⟨v, huv, hlt, hsum⟩ := (hdom u).resolve_left (by omega)
  have hle1 : (if k < 2 * f v then f v else 0) ≤
      ∑ w ∈ G.neighborFinset u, (if k < 2 * f w then f w else 0) :=
    Finset.single_le_sum (f := fun w ↦ if k < 2 * f w then f w else 0)
      (fun _ _ ↦ Nat.zero_le _) ((mem_neighborFinset G u v).mpr huv)
  simp only [hlt, ↓reduceIte] at hle1
  omega

end SharedHelpers

end Papers.arxiv_2604_06818
