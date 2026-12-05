module
/- Source paper attribution (adapted work):
   Author: Chunqiu Fang (Chun-Qiu Fang).
   Title: "On the Exact Turán Number of $F^-_{4,3}$", arXiv:2609.29903 (v1, 2026-09-24),
   https://arxiv.org/abs/2609.29903v1.
   Copyright © 2026 Chunqiu Fang, retained under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & Section 5 disclaimer of warranties:
   https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint; the
   original work is provided without warranties, and this adaptation does not imply author
   endorsement. -/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Balanced Complete Bipartite `3`-Graphs, Link-Weight Bounds, and Sparse Six-Vertex Cuts

This module develops the extremal `3`-uniform hypergraph construction, binomial increment
identities, and six-vertex sparse-cut lemma used in Chunqiu Fang's determination of the exact
Turán number of $F^-_{4,3}$ (`arXiv:2609.29903v1`):

1. **Two-colorable `3`-graphs**: `TauCeti.UniformHypergraph.IsTwoColorable3`, monotonicity under
   edge subsets and embeddings, isomorphism invariance, non-two-colorability of $K_5^{(3)}$, and
   equivalence with vertex bipartitions meeting every hyperedge in both parts.
2. **Balanced complete bipartite `3`-graph $B_n$ and edge count $b(n)$**:
   `TauCeti.UniformHypergraph.balancedBipartiteCount`, floor/ceil and product formulas,
   `TauCeti.UniformHypergraph.balancedBipartite3`, extremality and uniqueness of $B_n$ among all
   two-colorable `3`-graphs on $n$ vertices, and the asymptotic edge density
   $\lim_{n \to \infty} b(n) / \binom{n}{3} = 3 / 4$.
3. **Link-weight bound $\gamma(m)$ and parity-excess identities**:
   `TauCeti.UniformHypergraph.gammaBound`, the four-step increment identity for $b(n)$, the
   two-step and one-step recurrence identities for $\gamma$, and the exact even/odd formulas for
   $b(n) - \frac{3}{4}\binom{n}{3}$ yielding $b(n) > \frac{3}{4}\binom{n}{3}$ for $n \ge 4$.
4. **Six-vertex sparse cuts**: `SimpleGraph.cutEdges`, pair cut-size formulas in terms of vertex
   degrees, and `SimpleGraph.exists_pair_card_cutEdges_le_one` showing every `6`-vertex simple
   graph with at most `4` edges admits a `2`-element vertex set with cut size at most `1`.

## Main declarations

- `TauCeti.UniformHypergraph.IsTwoColorable3`,
  `TauCeti.UniformHypergraph.not_isTwoColorable3_complete_five`,
  `TauCeti.UniformHypergraph.isTwoColorable3_iff_exists_bipartition`
- `TauCeti.UniformHypergraph.balancedBipartiteCount`,
  `TauCeti.UniformHypergraph.two_mul_balancedBipartiteCount_eq`,
  `TauCeti.UniformHypergraph.balancedBipartite3`,
  `TauCeti.UniformHypergraph.card_balancedBipartite3_edges`,
  `TauCeti.UniformHypergraph.isIso_balancedBipartite3_of_bipartition`,
  `TauCeti.UniformHypergraph.card_edges_le_balancedBipartiteCount_of_isTwoColorable3`,
  `TauCeti.UniformHypergraph.isIso_balancedBipartite3_of_isTwoColorable3_card_eq`,
  `TauCeti.UniformHypergraph.tendsto_balancedBipartiteCount_div_choose`
- `TauCeti.UniformHypergraph.gammaBound`,
  `TauCeti.UniformHypergraph.gammaBound_eq_two_choose_add`,
  `TauCeti.UniformHypergraph.even_gammaBound`,
  `TauCeti.UniformHypergraph.balancedBipartiteCount_eq_add_gammaBound`,
  `TauCeti.UniformHypergraph.balancedBipartiteCount_sub_four`,
  `TauCeti.UniformHypergraph.gammaBound_add_two`,
  `TauCeti.UniformHypergraph.gammaBound_sub_two`,
  `TauCeti.UniformHypergraph.gammaBound_succ`,
  `TauCeti.UniformHypergraph.gammaBound_succ_sub`,
  `TauCeti.UniformHypergraph.balancedBipartiteCount_even_sub_three_fourths`,
  `TauCeti.UniformHypergraph.balancedBipartiteCount_odd_sub_three_fourths`,
  `TauCeti.UniformHypergraph.three_fourths_choose_lt_balancedBipartiteCount`,
  `TauCeti.UniformHypergraph.three_mul_choose_lt_four_mul_balancedBipartiteCount`
- `SimpleGraph.cutEdges`, `SimpleGraph.card_cutEdges_pair_of_adj`,
  `SimpleGraph.card_cutEdges_pair_of_not_adj`, `SimpleGraph.exists_pair_card_cutEdges_le_one`

## Source correspondence

- `The_Exact_Turan_Number_of_F43.tex` (`arXiv:2609.29903v1`):
  - `\label{sec:introduction}`: `IsTwoColorable3`, `balancedBipartiteCount`, `balancedBipartite3`,
    `card_balancedBipartite3_edges`, `card_edges_le_balancedBipartiteCount_of_isTwoColorable3`,
    `isIso_balancedBipartite3_of_isTwoColorable3_card_eq`,
    `tendsto_balancedBipartiteCount_div_choose`.
  - `\label{sec:prelim}`: `gammaBound`, `gammaBound_eq_two_choose_add`, `even_gammaBound`,
    `balancedBipartiteCount_even_sub_three_fourths`,
    `balancedBipartiteCount_odd_sub_three_fourths`,
    `three_fourths_choose_lt_balancedBipartiteCount`,
    `three_mul_choose_lt_four_mul_balancedBipartiteCount`, `SimpleGraph.cutEdges`.
  - `\label{eq:b-inc}`: `balancedBipartiteCount_eq_add_gammaBound`,
    `balancedBipartiteCount_sub_four`.
  - `\label{eq:g-two}`: `gammaBound_add_two`, `gammaBound_sub_two`.
  - `\label{eq:g-one}`: `gammaBound_succ`, `gammaBound_succ_sub`.
  - `\label{lem:sparse-cut}`: `SimpleGraph.exists_pair_card_cutEdges_le_one`.

## Formalization Notes

None.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Arithmetic helpers for binomial coefficients of order `2` and `3` -/

private lemma add_choose_two (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.choose_one_right]
    ring

private lemma add_choose_three (a b : ℕ) :
    (a + b).choose 3 = a.choose 3 + b.choose 3 + a.choose 2 * b + a * b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ, ih, add_choose_two, Nat.choose_succ_succ,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc2 : (1 : ℕ).choose 2 = 0 := rfl
    rw [add_choose_two m 1, hc2, mul_one, add_zero, mul_add, ih, Nat.add_sub_cancel]
    rcases m with _ | k
    · simp
    · rw [Nat.add_sub_cancel]; ring

private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 := two_mul_choose_two m
    have hc3 : (1 : ℕ).choose 3 = 0 := rfl
    have hc2 : (1 : ℕ).choose 2 = 0 := rfl
    rw [add_choose_three m 1, hc3, hc2, add_zero, mul_one, mul_zero, add_zero, mul_add, ih]
    rcases m with _ | _ | k
    · simp
    · simp at h2 ⊢
    · rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
        show k + 1 + 1 + 1 - 1 = k + 2 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega]
      rw [show k + 1 + 1 - 1 = k + 1 by omega] at h2
      have h6c : 6 * (k + 1 + 1).choose 2 = 3 * ((k + 1 + 1) * (k + 1)) := by linarith
      rw [h6c]; ring

private lemma two_mul_cross_choose_eq (a b : ℕ) :
    2 * (a.choose 2 * b + a * b.choose 2) = a * b * (a + b - 2) := by
  have ha := two_mul_choose_two a
  have hb := two_mul_choose_two b
  rcases a with _ | a
  · simp
  · rcases b with _ | b
    · simp
    · have hab : a + 1 + (b + 1) - 2 = a + b := by omega
      simp only [Nat.add_sub_cancel] at ha hb
      rw [hab]; nlinarith

private lemma mul_le_half_mul_succ_half {a b n : ℕ} (h : a + b = n) :
    a * b ≤ (n / 2) * ((n + 1) / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    have habs : 1 ≤ |(a : ℤ) - (b : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr (by omega))
    have hdiff : 1 ≤ ((a : ℤ) - (b : ℤ)) ^ 2 := by nlinarith [sq_abs ((a : ℤ) - (b : ℤ))]
    have hsum : (a : ℤ) + (b : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast h
    exact_mod_cast (by nlinarith : (a : ℤ) * (b : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1))

private lemma eq_half_of_mul_eq {a b n : ℕ} (h : a + b = n)
    (heq : a * b = (n / 2) * ((n + 1) / 2)) :
    (a = n / 2 ∧ b = (n + 1) / 2) ∨ (b = n / 2 ∧ a = (n + 1) / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega] at heq ⊢
    have hsum : (a : ℤ) + (b : ℤ) = 2 * (k : ℤ) := by exact_mod_cast h
    have hprod : (a : ℤ) * (b : ℤ) = (k : ℤ) * (k : ℤ) := by exact_mod_cast heq
    have hab : (a : ℤ) = (b : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    omega
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega] at heq ⊢
    have hsum : (a : ℤ) + (b : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast h
    have hprod : (a : ℤ) * (b : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast heq
    rcases sq_eq_one_iff.mp (by nlinarith : ((a : ℤ) - (b : ℤ)) ^ 2 = 1) with h1 | h1 <;> omega

/-! ### Two-colorable `3`-uniform hypergraphs -/

section TwoColorable3

/-- A `3`-uniform hypergraph `H` is **two-colorable** if its vertices can be colored with two
colors (`Bool`) so that every hyperedge contains two vertices of different colors. -/
def IsTwoColorable3 {V : Type*} (H : UniformHypergraph 3 V) : Prop :=
  ∃ c : V → Bool, ∀ e ∈ H.edges, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- Definitional unfolding of `H.IsTwoColorable3`. -/
lemma isTwoColorable3_def {V : Type*} (H : UniformHypergraph 3 V) :
    H.IsTwoColorable3 = ∃ c : V → Bool, ∀ e ∈ H.edges, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y := by rfl

@[simp, grind =] lemma isTwoColorable3_iff {V : Type*} {H : UniformHypergraph 3 V} :
    H.IsTwoColorable3 ↔ ∃ c : V → Bool, ∀ e ∈ H.edges, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y := Iff.rfl

/-- Two-colorability is preserved upon passing to a `3`-graph with a subset of hyperedges. -/
theorem IsTwoColorable3.mono_edges {V : Type*} {H₁ H₂ : UniformHypergraph 3 V}
    (h : H₂.IsTwoColorable3) (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsTwoColorable3 := by
  rcases isTwoColorable3_iff.mp h with ⟨c, hc⟩
  exact isTwoColorable3_iff.mpr ⟨c, fun e he ↦ hc e (hsub he)⟩

/-- Two-colorability pulls back along embeddings of `3`-uniform hypergraphs. -/
theorem IsTwoColorable3.of_embeds {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph 3 U} {H : UniformHypergraph 3 V}
    (hH : H.IsTwoColorable3) (hemb : F.Embeds H) : F.IsTwoColorable3 := by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨_, hhom⟩
  rcases isTwoColorable3_iff.mp hH with ⟨c, hc⟩
  refine isTwoColorable3_iff.mpr ⟨c ∘ f, fun e he ↦ ?_⟩
  rcases hc (e.image f) (hhom.image_mem he) with ⟨x', hx', y', hy', hne⟩
  rcases mem_image.mp hx' with ⟨x, hx, rfl⟩
  rcases mem_image.mp hy' with ⟨y, hy, rfl⟩
  exact ⟨x, hx, y, hy, hne⟩

/-- Two-colorability transfers across `3`-uniform hypergraph isomorphisms. -/
theorem IsTwoColorable3.of_isIso {U V : Type*}
    {F : UniformHypergraph 3 U} {H : UniformHypergraph 3 V}
    (hH : H.IsTwoColorable3) (hiso : F.IsIso H) : F.IsTwoColorable3 := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rcases isTwoColorable3_iff.mp hH with ⟨c, hc⟩
  refine isTwoColorable3_iff.mpr ⟨c ∘ φ, fun e he ↦ ?_⟩
  have he' : e.map φ.toEquiv.toEmbedding ∈ H.edges :=
    (φ.mem_edges_iff (F.edge_card e he)).mp he
  rcases hc _ he' with ⟨x', hx', y', hy', hne⟩
  rcases mem_map.mp hx' with ⟨x, hx, rfl⟩
  rcases mem_map.mp hy' with ⟨y, hy, rfl⟩
  exact ⟨x, hx, y, hy, hne⟩

/-- The complete `3`-uniform hypergraph on `5` vertices is not two-colorable. -/
theorem not_isTwoColorable3_complete_five : ¬ (complete 3 (Fin 5)).IsTwoColorable3 := by
  intro h
  rcases isTwoColorable3_iff.mp h with ⟨c, hc⟩
  let T : Finset (Fin 5) := univ.filter fun i ↦ c i = true
  let F : Finset (Fin 5) := univ.filter fun i ↦ c i = false
  have hsum : #T + #F = 5 := by
    have hnot : F = univ.filter fun i ↦ ¬ c i = true := by ext i; cases c i <;> simp [F]
    rw [hnot]
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin 5))) (fun i ↦ c i = true)
  rcases (by omega : 3 ≤ #T ∨ 3 ≤ #F) with hT | hF
  · rcases exists_subset_card_eq hT with ⟨e, heT, he3⟩
    rcases hc e (mem_edges_complete.mpr he3) with ⟨x, hx, y, hy, hne⟩
    exact hne (((mem_filter.mp (heT hx)).2).trans ((mem_filter.mp (heT hy)).2).symm)
  · rcases exists_subset_card_eq hF with ⟨e, heF, he3⟩
    rcases hc e (mem_edges_complete.mpr he3) with ⟨x, hx, y, hy, hne⟩
    exact hne (((mem_filter.mp (heF hx)).2).trans ((mem_filter.mp (heF hy)).2).symm)

/-- On a finite vertex type, a `3`-uniform hypergraph is two-colorable if and only if the vertex
set admits a bipartition `A ∪ B = univ` such that every hyperedge meets both `A` and `B`. -/
theorem isTwoColorable3_iff_exists_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} :
    H.IsTwoColorable3 ↔
      ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ ∧
        ∀ e ∈ H.edges, (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨univ.filter (fun v ↦ c v = false), univ.filter (fun v ↦ c v = true),
      disjoint_left.mpr fun v hvA hvB ↦
        Bool.false_ne_true (((mem_filter.mp hvA).2).symm.trans (mem_filter.mp hvB).2),
      by ext v; cases hv : c v <;> simp [hv], fun e he ↦ ?_⟩
    rcases hc e he with ⟨x, hx, y, hy, hne⟩
    cases hcx : c x <;> cases hcy : c y
    · exact absurd (hcx.trans hcy.symm) hne
    · exact ⟨⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, hcx⟩⟩⟩,
        ⟨y, mem_inter.mpr ⟨hy, mem_filter.mpr ⟨mem_univ y, hcy⟩⟩⟩⟩
    · exact ⟨⟨y, mem_inter.mpr ⟨hy, mem_filter.mpr ⟨mem_univ y, hcy⟩⟩⟩,
        ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ x, hcx⟩⟩⟩⟩
    · exact absurd (hcx.trans hcy.symm) hne
  · rintro ⟨A, B, hdisj, _, hmeet⟩
    refine isTwoColorable3_iff.mpr ⟨fun v ↦ decide (v ∈ B), fun e he ↦ ?_⟩
    rcases hmeet e he with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rcases mem_inter.mp hx with ⟨hxe, hxA⟩
    rcases mem_inter.mp hy with ⟨hye, hyB⟩
    have hxnotB : x ∉ B := disjoint_left.mp hdisj hxA
    exact ⟨x, hxe, y, hye, by simp [hxnotB, hyB]⟩

end TwoColorable3

/-! ### Balanced complete bipartite `3`-graph $B_n$ and edge count $b(n)$ -/

section BalancedBipartite

/-- The hyperedge count $b(n) = \binom{n}{3} - \binom{\lfloor n/2 \rfloor}{3} -
\binom{\lceil n/2 \rceil}{3}$ of the balanced complete bipartite `3`-graph on `n` vertices. -/
def balancedBipartiteCount (n : ℕ) : ℕ :=
  n.choose 3 - (n / 2).choose 3 - ((n + 1) / 2).choose 3

/-- Definitional unfolding of `balancedBipartiteCount n`. -/
lemma balancedBipartiteCount_def (n : ℕ) :
    balancedBipartiteCount n = n.choose 3 - (n / 2).choose 3 - ((n + 1) / 2).choose 3 := by rfl

private lemma balancedBipartiteCount_eq_cross_choose (n : ℕ) :
    balancedBipartiteCount n =
      (n / 2).choose 2 * ((n + 1) / 2) + (n / 2) * ((n + 1) / 2).choose 2 := by
  have h3 := add_choose_three (n / 2) ((n + 1) / 2)
  rw [show n / 2 + (n + 1) / 2 = n by omega] at h3
  rw [balancedBipartiteCount_def]; omega

/-- Adding the monochromatic part counts $\binom{\lfloor n/2 \rfloor}{3}$ and
$\binom{\lceil n/2 \rceil}{3}$ to `balancedBipartiteCount n` recovers $\binom{n}{3}$. -/
theorem balancedBipartiteCount_add_choose_eq (n : ℕ) :
    balancedBipartiteCount n + (n / 2).choose 3 + ((n + 1) / 2).choose 3 = n.choose 3 := by
  have h3 := add_choose_three (n / 2) ((n + 1) / 2)
  rw [show n / 2 + (n + 1) / 2 = n by omega] at h3
  rw [balancedBipartiteCount_eq_cross_choose]; omega

/-- Expression of `balancedBipartiteCount n` using real floor $\lfloor n/2 \rfloor$ and ceiling
$\lceil n/2 \rceil$. -/
theorem balancedBipartiteCount_eq_floor_ceil (n : ℕ) :
    balancedBipartiteCount n =
      n.choose 3 - (⌊(n : ℝ) / 2⌋₊).choose 3 - (⌈(n : ℝ) / 2⌉₊).choose 3 := by
  have hfl : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
        show 2 * k / 2 = k by omega, Nat.floor_natCast]
    · rw [show (2 * k + 1) / 2 = k by omega, Nat.floor_eq_iff (by positivity)]
      constructor <;> (push_cast; linarith)
  have hcl : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
        show (2 * k + 1) / 2 = k by omega, Nat.ceil_natCast]
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.ceil_eq_iff (by omega)]
      constructor <;> (push_cast; linarith)
  rw [hfl, hcl, balancedBipartiteCount_def]

/-- Twice `balancedBipartiteCount n` equals $\lfloor n/2 \rfloor \lceil n/2 \rceil (n - 2)$. -/
theorem two_mul_balancedBipartiteCount_eq (n : ℕ) :
    2 * balancedBipartiteCount n = (n / 2) * ((n + 1) / 2) * (n - 2) := by
  rw [balancedBipartiteCount_eq_cross_choose, two_mul_cross_choose_eq,
    show n / 2 + (n + 1) / 2 = n by omega]

/-- At even order `2 * m`, `balancedBipartiteCount (2 * m) = (2 * m).choose 3 - 2 * m.choose 3`. -/
theorem balancedBipartiteCount_two_mul (m : ℕ) :
    balancedBipartiteCount (2 * m) = (2 * m).choose 3 - 2 * m.choose 3 := by
  rw [balancedBipartiteCount_def, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
  omega

@[simp] lemma balancedBipartiteCount_zero : balancedBipartiteCount 0 = 0 := by decide
@[simp] lemma balancedBipartiteCount_one : balancedBipartiteCount 1 = 0 := by decide
@[simp] lemma balancedBipartiteCount_two : balancedBipartiteCount 2 = 0 := by decide
@[simp] lemma balancedBipartiteCount_three : balancedBipartiteCount 3 = 1 := by decide
@[simp] lemma balancedBipartiteCount_four : balancedBipartiteCount 4 = 4 := by decide
@[simp] lemma balancedBipartiteCount_five : balancedBipartiteCount 5 = 9 := by decide
@[simp] lemma balancedBipartiteCount_six : balancedBipartiteCount 6 = 18 := by decide
@[simp] lemma balancedBipartiteCount_seven : balancedBipartiteCount 7 = 30 := by decide
@[simp] lemma balancedBipartiteCount_eight : balancedBipartiteCount 8 = 48 := by decide
@[simp] lemma balancedBipartiteCount_nine : balancedBipartiteCount 9 = 70 := by decide
@[simp] lemma balancedBipartiteCount_ten : balancedBipartiteCount 10 = 100 := by decide
@[simp] lemma balancedBipartiteCount_eleven : balancedBipartiteCount 11 = 135 := by decide

/-- The **balanced complete bipartite `3`-uniform hypergraph** $B_n$ on `Fin n`, whose hyperedges
are all `3`-element subsets meeting both `{i | i.val < n / 2}` and `{i | n / 2 ≤ i.val}`. -/
def balancedBipartite3 (n : ℕ) : UniformHypergraph 3 (Fin n) where
  edges := (univ.powersetCard 3).filter fun e ↦
    (e.filter (fun i : Fin n ↦ i.val < n / 2)).Nonempty ∧
      (e.filter (fun i : Fin n ↦ n / 2 ≤ i.val)).Nonempty
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `balancedBipartite3 n`. -/
lemma balancedBipartite3_def (n : ℕ) :
    balancedBipartite3 n =
      ⟨(univ.powersetCard 3).filter fun e ↦
          (e.filter (fun i : Fin n ↦ i.val < n / 2)).Nonempty ∧
            (e.filter (fun i : Fin n ↦ n / 2 ≤ i.val)).Nonempty,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

@[simp, grind =] lemma mem_balancedBipartite3_edges_iff {n : ℕ} {e : Finset (Fin n)} :
    e ∈ (balancedBipartite3 n).edges ↔
      #e = 3 ∧
        (e.filter (fun i : Fin n ↦ i.val < n / 2)).Nonempty ∧
        (e.filter (fun i : Fin n ↦ n / 2 ≤ i.val)).Nonempty := by
  simp [balancedBipartite3_def, mem_powersetCard]

private lemma mem_sdiff_bipartition_powersetCard_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = univ) {e : Finset V} :
    e ∈ univ.powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3) ↔
      #e = 3 ∧ (e ∩ A).Nonempty ∧ (e ∩ B).Nonempty := by
  simp only [mem_sdiff, mem_powersetCard, subset_univ, true_and, mem_union, not_or]
  constructor
  · rintro ⟨he3, hnotA, hnotB⟩
    rw [and_iff_left he3] at hnotA hnotB
    obtain ⟨y, hye, hynotA⟩ := not_subset.mp hnotA
    obtain ⟨x, hxe, hxnotB⟩ := not_subset.mp hnotB
    have hyB : y ∈ B := (mem_union.mp (hunion ▸ mem_univ y)).resolve_left hynotA
    have hxA : x ∈ A := (mem_union.mp (hunion ▸ mem_univ x)).resolve_right hxnotB
    exact ⟨he3, ⟨x, mem_inter.mpr ⟨hxe, hxA⟩⟩, ⟨y, mem_inter.mpr ⟨hye, hyB⟩⟩⟩
  · rintro ⟨he3, ⟨x, hx⟩, ⟨y, hy⟩⟩
    rcases mem_inter.mp hx with ⟨hxe, hxA⟩
    rcases mem_inter.mp hy with ⟨hye, hyB⟩
    exact ⟨he3, fun ⟨hsubA, _⟩ ↦ disjoint_left.mp hdisj (hsubA hye) hyB,
      fun ⟨hsubB, _⟩ ↦ disjoint_left.mp hdisj hxA (hsubB hxe)⟩

private lemma card_sdiff_bipartition_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = univ) :
    #(univ.powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3)) =
      (#A).choose 2 * #B + #A * (#B).choose 2 := by
  have hsub : A.powersetCard 3 ∪ B.powersetCard 3 ⊆ univ.powersetCard 3 :=
    union_subset (powersetCard_mono (subset_univ A)) (powersetCard_mono (subset_univ B))
  have hdisj3 : Disjoint (A.powersetCard 3) (B.powersetCard 3) := by
    refine disjoint_left.mpr fun e heA heB ↦ ?_
    rcases mem_powersetCard.mp heA with ⟨heA', he3⟩
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #e)
    exact disjoint_left.mp hdisj (heA' hx) ((mem_powersetCard.mp heB).1 hx)
  have hcardAB : #A + #B = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hchoose := add_choose_three (#A) (#B)
  rw [hcardAB] at hchoose
  rw [card_sdiff_of_subset hsub, card_union_of_disjoint hdisj3, card_powersetCard,
    card_powersetCard, card_powersetCard, card_univ]
  omega

private def leftHalfFin (n : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ i.val < n / 2

private def rightHalfFin (n : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ n / 2 ≤ i.val

private lemma disjoint_halves_fin (n : ℕ) : Disjoint (leftHalfFin n) (rightHalfFin n) := by
  refine disjoint_left.mpr fun i hiL hiR ↦ ?_
  have h1 := (mem_filter.mp hiL).2
  have h2 := (mem_filter.mp hiR).2
  omega

private lemma union_halves_fin (n : ℕ) : leftHalfFin n ∪ rightHalfFin n = univ := by
  ext i; simp only [leftHalfFin, rightHalfFin, mem_union, mem_filter, mem_univ, true_and, iff_true]
  exact lt_or_ge i.val (n / 2)

private lemma card_leftHalfFin (n : ℕ) : #(leftHalfFin n) = n / 2 := by
  have hbij : leftHalfFin n = (univ : Finset (Fin (n / 2))).map
      ⟨fun j : Fin (n / 2) ↦ (⟨j.val, by omega⟩ : Fin n),
        fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i; simp only [leftHalfFin, mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_univ, Fintype.card_fin]

private lemma card_rightHalfFin (n : ℕ) : #(rightHalfFin n) = (n + 1) / 2 := by
  have hsum : #(leftHalfFin n) + #(rightHalfFin n) = n := by
    rw [← card_union_of_disjoint (disjoint_halves_fin n), union_halves_fin, card_univ,
      Fintype.card_fin]
  have hL := card_leftHalfFin n; omega

private lemma edges_balancedBipartite3_eq_sdiff (n : ℕ) :
    (balancedBipartite3 n).edges =
      univ.powersetCard 3 \ ((leftHalfFin n).powersetCard 3 ∪ (rightHalfFin n).powersetCard 3) := by
  ext e; rw [mem_balancedBipartite3_edges_iff,
    mem_sdiff_bipartition_powersetCard_iff (disjoint_halves_fin n) (union_halves_fin n)]
  have hL : e.filter (fun i : Fin n ↦ i.val < n / 2) = e ∩ leftHalfFin n := by
    ext i; simp [leftHalfFin]
  have hR : e.filter (fun i : Fin n ↦ n / 2 ≤ i.val) = e ∩ rightHalfFin n := by
    ext i; simp [rightHalfFin]
  rw [hL, hR]

/-- The balanced complete bipartite `3`-graph `balancedBipartite3 n` has
`balancedBipartiteCount n` hyperedges. -/
@[simp] theorem card_balancedBipartite3_edges (n : ℕ) :
    #(balancedBipartite3 n).edges = balancedBipartiteCount n := by
  rw [edges_balancedBipartite3_eq_sdiff,
    card_sdiff_bipartition_powersetCard (disjoint_halves_fin n) (union_halves_fin n),
    card_leftHalfFin, card_rightHalfFin, balancedBipartiteCount_eq_cross_choose]

/-- The balanced complete bipartite `3`-graph `balancedBipartite3 n` is two-colorable. -/
theorem isTwoColorable3_balancedBipartite3 (n : ℕ) :
    (balancedBipartite3 n).IsTwoColorable3 := by
  refine isTwoColorable3_iff.mpr ⟨fun i ↦ decide (n / 2 ≤ i.val), fun e he ↦ ?_⟩
  rcases mem_balancedBipartite3_edges_iff.mp he with ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩
  rcases mem_filter.mp hx with ⟨hxe, hxlt⟩
  rcases mem_filter.mp hy with ⟨hye, hyle⟩
  exact ⟨x, hxe, y, hye, by simp [not_le.mpr hxlt, hyle]⟩

/-- The complete `3`-graph on `5` vertices does not embed into `balancedBipartite3 n`. -/
theorem not_embeds_complete_five_balancedBipartite3 (n : ℕ) :
    ¬ (complete 3 (Fin 5)).Embeds (balancedBipartite3 n) := fun hemb ↦
  not_isTwoColorable3_complete_five ((isTwoColorable3_balancedBipartite3 n).of_embeds hemb)

private def partitionSumEquiv {V : Type*} [Fintype V] [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = univ) : V ≃ {x // x ∈ A} ⊕ {x // x ∈ B} where
  toFun v :=
    if hvA : v ∈ A then Sum.inl ⟨v, hvA⟩
    else Sum.inr ⟨v, (mem_union.mp (hunion ▸ mem_univ v)).resolve_left hvA⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp; split_ifs <;> rfl
  right_inv := by
    rintro (⟨v, hvA⟩ | ⟨v, hvB⟩)
    · simp [hvA]
    · simp [disjoint_right.mp hdisj hvB]

private lemma isIso_balancedBipartite3_of_ordered_bipartition
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V} {A B : Finset V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = univ)
    (hA : #A = Fintype.card V / 2) (hB : #B = (Fintype.card V + 1) / 2)
    (hedges : H.edges = univ.powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3)) :
    H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  set n := Fintype.card V
  have hcardA : Fintype.card {x // x ∈ A} = Fintype.card {i // i ∈ leftHalfFin n} := by
    simp [hA, card_leftHalfFin]
  have hcardB : Fintype.card {x // x ∈ B} = Fintype.card {i // i ∈ rightHalfFin n} := by
    simp [hB, card_rightHalfFin]
  let eAB := Equiv.sumCongr (Fintype.equivOfCardEq hcardA) (Fintype.equivOfCardEq hcardB)
  let φ : V ≃ Fin n :=
    (partitionSumEquiv hdisj hunion).trans
      (eAB.trans (partitionSumEquiv (disjoint_halves_fin n) (union_halves_fin n)).symm)
  have hφA (v : V) : φ v ∈ leftHalfFin n ↔ v ∈ A := by
    by_cases hvA : v ∈ A
    · simp [φ, partitionSumEquiv, hvA, eAB]
    · have hmemR : φ v ∈ rightHalfFin n := by simp [φ, partitionSumEquiv, hvA, eAB]
      exact ⟨fun hL ↦ absurd hmemR (disjoint_left.mp (disjoint_halves_fin n) hL),
        fun hA' ↦ absurd hA' hvA⟩
  have hφB (v : V) : φ v ∈ rightHalfFin n ↔ v ∈ B := by
    have hnotA (i : Fin n) : i ∈ rightHalfFin n ↔ i ∉ leftHalfFin n :=
      ⟨fun h ↦ disjoint_right.mp (disjoint_halves_fin n) h,
        fun hi ↦ (mem_union.mp (union_halves_fin n ▸ mem_univ i)).resolve_left hi⟩
    have hnotA' : v ∈ B ↔ v ∉ A :=
      ⟨fun h ↦ disjoint_right.mp hdisj h,
        fun hv ↦ (mem_union.mp (hunion ▸ mem_univ v)).resolve_left hv⟩
    rw [hnotA, hnotA', hφA]
  rw [isIso_iff]; refine ⟨⟨φ, fun e he3 ↦ ?_⟩⟩
  have he3' : #(e.map φ.toEmbedding) = 3 := by simpa using he3
  rw [hedges, edges_balancedBipartite3_eq_sdiff,
    mem_sdiff_bipartition_powersetCard_iff hdisj hunion,
    mem_sdiff_bipartition_powersetCard_iff (disjoint_halves_fin n) (union_halves_fin n)]
  refine ⟨fun ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨he3', ?_, ?_⟩,
    fun ⟨_, ⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨he3, ?_, ?_⟩⟩
  · exact ⟨φ x, mem_inter.mpr ⟨mem_map.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩,
      (hφA x).mpr (mem_inter.mp hx).2⟩⟩
  · exact ⟨φ y, mem_inter.mpr ⟨mem_map.mpr ⟨y, (mem_inter.mp hy).1, rfl⟩,
      (hφB y).mpr (mem_inter.mp hy).2⟩⟩
  · rcases mem_map.mp (mem_inter.mp hi).1 with ⟨x, hxe, rfl⟩
    exact ⟨x, mem_inter.mpr ⟨hxe, (hφA x).mp (mem_inter.mp hi).2⟩⟩
  · rcases mem_map.mp (mem_inter.mp hj).1 with ⟨y, hye, rfl⟩
    exact ⟨y, mem_inter.mpr ⟨hye, (hφB y).mp (mem_inter.mp hj).2⟩⟩

/-- Any complete bipartite `3`-uniform hypergraph whose parts have balanced sizes
`⌊|V| / 2⌋` and `⌈|V| / 2⌉` is isomorphic to `balancedBipartite3 (Fintype.card V)`. -/
theorem isIso_balancedBipartite3_of_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {A B : Finset V} (hdisj : Disjoint A B) (hunion : A ∪ B = univ)
    (hsizes : (#A = Fintype.card V / 2 ∧ #B = (Fintype.card V + 1) / 2) ∨
      (#B = Fintype.card V / 2 ∧ #A = (Fintype.card V + 1) / 2))
    (hedges : H.edges = univ.powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3)) :
    H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  rcases hsizes with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact isIso_balancedBipartite3_of_ordered_bipartition hdisj hunion hA hB hedges
  · refine isIso_balancedBipartite3_of_ordered_bipartition hdisj.symm
      (union_comm A B ▸ hunion) hB hA ?_
    rwa [union_comm (B.powersetCard 3) (A.powersetCard 3)]

/-- Every two-colorable `3`-uniform hypergraph on a finite vertex type `V` has at most
`balancedBipartiteCount (Fintype.card V)` hyperedges. -/
theorem card_edges_le_balancedBipartiteCount_of_isTwoColorable3
    {V : Type*} [Fintype V] {H : UniformHypergraph 3 V} (h : H.IsTwoColorable3) :
    #H.edges ≤ balancedBipartiteCount (Fintype.card V) := by
  classical
  rcases isTwoColorable3_iff_exists_bipartition.mp h with ⟨A, B, hdisj, hunion, hmeet⟩
  have hsub : H.edges ⊆ univ.powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3) := fun e he ↦
    (mem_sdiff_bipartition_powersetCard_iff hdisj hunion).mpr ⟨H.edge_card e he, hmeet e he⟩
  have hle1 := (card_le_card hsub).trans_eq (card_sdiff_bipartition_powersetCard hdisj hunion)
  have hcardAB : #A + #B = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have h2cross := two_mul_cross_choose_eq (#A) (#B); rw [hcardAB] at h2cross
  have h2b := two_mul_balancedBipartiteCount_eq (Fintype.card V)
  have hprod_le := Nat.mul_le_mul_right (Fintype.card V - 2) (mul_le_half_mul_succ_half hcardAB)
  omega

/-- Among two-colorable `3`-uniform hypergraphs on a finite vertex type `V`, equality
`#H.edges = balancedBipartiteCount (Fintype.card V)` holds only when `H` is isomorphic to
`balancedBipartite3 (Fintype.card V)`. -/
theorem isIso_balancedBipartite3_of_isTwoColorable3_card_eq
    {V : Type*} [Fintype V] {H : UniformHypergraph 3 V}
    (h : H.IsTwoColorable3) (hcard : #H.edges = balancedBipartiteCount (Fintype.card V)) :
    H.IsIso (balancedBipartite3 (Fintype.card V)) := by
  classical
  by_cases hn : Fintype.card V < 3
  · rw [isIso_iff]
    exact ⟨⟨Fintype.equivFin V, fun e he3 ↦ absurd (he3 ▸ card_le_univ e) (not_le.mpr hn)⟩⟩
  · rcases isTwoColorable3_iff_exists_bipartition.mp h with ⟨A, B, hdisj, hunion, hmeet⟩
    have hsub : H.edges ⊆ univ.powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3) :=
      fun e he ↦
        (mem_sdiff_bipartition_powersetCard_iff hdisj hunion).mpr ⟨H.edge_card e he, hmeet e he⟩
    have hsdiff_card := card_sdiff_bipartition_powersetCard hdisj hunion
    have hcardAB : #A + #B = Fintype.card V := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ]
    have h2cross := two_mul_cross_choose_eq (#A) (#B); rw [hcardAB] at h2cross
    have h2b := two_mul_balancedBipartiteCount_eq (Fintype.card V)
    have hle_sdiff := card_le_card hsub
    have hprod_le := Nat.mul_le_mul_right (Fintype.card V - 2) (mul_le_half_mul_succ_half hcardAB)
    have hedges : H.edges = univ.powersetCard 3 \ (A.powersetCard 3 ∪ B.powersetCard 3) :=
      eq_of_subset_of_card_le hsub (by omega)
    have hprod_eq : #A * #B * (Fintype.card V - 2) =
        (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) * (Fintype.card V - 2) := by omega
    have hmul_eq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card V - 2) hprod_eq
    exact isIso_balancedBipartite3_of_bipartition hdisj hunion
      (eq_half_of_mul_eq hcardAB hmul_eq) hedges

/-! ### Link-weight bound $\gamma(m)$, recurrence identities, and asymptotic density -/

/-- The link-weight upper bound $\gamma(m) = 3\binom{m}{2} + \lfloor m / 2 \rfloor$. -/
def gammaBound (m : ℕ) : ℕ := 3 * m.choose 2 + m / 2

/-- Definitional unfolding of `gammaBound m`. -/
lemma gammaBound_def (m : ℕ) : gammaBound m = 3 * m.choose 2 + m / 2 := by rfl

@[simp] lemma gammaBound_zero : gammaBound 0 = 0 := by decide
@[simp] lemma gammaBound_one : gammaBound 1 = 0 := by decide
@[simp] lemma gammaBound_two : gammaBound 2 = 4 := by decide
@[simp] lemma gammaBound_three : gammaBound 3 = 10 := by decide
@[simp] lemma gammaBound_four : gammaBound 4 = 20 := by decide
@[simp] lemma gammaBound_five : gammaBound 5 = 32 := by decide

/-- Equivalent expression $\gamma(m) = 2\binom{m}{2} + 2\lfloor m^2 / 4 \rfloor$. -/
theorem gammaBound_eq_two_choose_add (m : ℕ) :
    gammaBound m = 2 * m.choose 2 + 2 * (m ^ 2 / 4) := by
  rw [gammaBound_def]
  have h2 := two_mul_choose_two m
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp
    · have hsq : (2 * (k + 1)) ^ 2 / 4 = (k + 1) ^ 2 := by
        rw [show (2 * (k + 1)) ^ 2 = 4 * (k + 1) ^ 2 by ring, Nat.mul_div_right _ (by omega)]
      rw [hsq, show 2 * (k + 1) / 2 = k + 1 by omega]
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h2
      nlinarith
  · have hsq : (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := by
      rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
    rw [hsq, show (2 * k + 1) / 2 = k by omega]
    rw [show 2 * k + 1 - 1 = 2 * k by omega] at h2
    nlinarith

/-- Every value `gammaBound m` is even. -/
theorem even_gammaBound (m : ℕ) : Even (gammaBound m) := by
  rw [gammaBound_eq_two_choose_add, ← mul_add]; exact even_two_mul _

/-- Four-step recurrence $b(n) = b(n - 4) + \gamma(n - 4) + 5(n - 4) + 4$ for $n \ge 4$. -/
theorem balancedBipartiteCount_eq_add_gammaBound {n : ℕ} (hn : 4 ≤ n) :
    balancedBipartiteCount n =
      balancedBipartiteCount (n - 4) + gammaBound (n - 4) + 5 * (n - 4) + 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_sub_cancel_left]
  rcases m with _ | _ | k
  · decide
  · decide
  · have hb1 := two_mul_balancedBipartiteCount_eq (4 + (k + 2))
    have hb0 := two_mul_balancedBipartiteCount_eq (k + 2)
    have h2c := two_mul_choose_two (k + 2); rw [gammaBound_def]
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [show (4 + (2 * q + 2)) / 2 = q + 3 by omega,
        show (4 + (2 * q + 2) + 1) / 2 = q + 3 by omega,
        show 4 + (2 * q + 2) - 2 = 2 * q + 4 by omega] at hb1
      rw [show (2 * q + 2) / 2 = q + 1 by omega, show (2 * q + 2 + 1) / 2 = q + 1 by omega,
        show 2 * q + 2 - 2 = 2 * q by omega] at hb0
      rw [show 2 * q + 2 - 1 = 2 * q + 1 by omega] at h2c
      rw [show (2 * q + 2) / 2 = q + 1 by omega]; nlinarith
    · rw [show (4 + (2 * q + 1 + 2)) / 2 = q + 3 by omega,
        show (4 + (2 * q + 1 + 2) + 1) / 2 = q + 4 by omega,
        show 4 + (2 * q + 1 + 2) - 2 = 2 * q + 5 by omega] at hb1
      rw [show (2 * q + 1 + 2) / 2 = q + 1 by omega,
        show (2 * q + 1 + 2 + 1) / 2 = q + 2 by omega,
        show 2 * q + 1 + 2 - 2 = 2 * q + 1 by omega] at hb0
      rw [show 2 * q + 1 + 2 - 1 = 2 * q + 2 by omega] at h2c
      rw [show (2 * q + 1 + 2) / 2 = q + 1 by omega]; nlinarith

/-- Difference form $b(n) - b(n - 4) = \gamma(n - 4) + 5(n - 4) + 4$ for $n \ge 4$. -/
theorem balancedBipartiteCount_sub_four {n : ℕ} (hn : 4 ≤ n) :
    balancedBipartiteCount n - balancedBipartiteCount (n - 4) =
      gammaBound (n - 4) + 5 * (n - 4) + 4 := by
  have h := balancedBipartiteCount_eq_add_gammaBound hn; omega

/-- Two-step recurrence $\gamma(m + 2) = \gamma(m) + 6m + 4$. -/
theorem gammaBound_add_two (m : ℕ) : gammaBound (m + 2) = gammaBound m + 6 * m + 4 := by
  have hc2 : (2 : ℕ).choose 2 = 1 := rfl
  rw [gammaBound_def, gammaBound_def, add_choose_two m 2, hc2]; omega

/-- Two-step difference identity $\gamma(m) - \gamma(m - 2) = 6m - 8$ for $m \ge 2$. -/
theorem gammaBound_sub_two {m : ℕ} (hm : 2 ≤ m) :
    gammaBound m - gammaBound (m - 2) = 6 * m - 8 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := gammaBound_add_two k; rw [Nat.add_comm k 2] at h; rw [Nat.add_sub_cancel_left]; omega

/-- One-step recurrence for `gammaBound (t + 1)` depending on the parity of `t`. -/
theorem gammaBound_succ (t : ℕ) :
    gammaBound (t + 1) = gammaBound t + if Even t then 3 * t else 3 * t + 1 := by
  have hc1 : (1 : ℕ).choose 2 = 0 := rfl
  rw [gammaBound_def, gammaBound_def, add_choose_two t 1, hc1]
  by_cases ht : Even t
  · rcases ht with ⟨k, rfl⟩; simp only [Even.add_self, ↓reduceIte]; omega
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp ht; simp only [ht, ↓reduceIte]; omega

/-- One-step difference form of `gammaBound_succ`. -/
theorem gammaBound_succ_sub (t : ℕ) :
    gammaBound (t + 1) - gammaBound t = if Even t then 3 * t else 3 * t + 1 := by
  rw [gammaBound_succ, Nat.add_sub_cancel_left]

private lemma six_mul_choose_three_real {n : ℕ} (hn : 2 ≤ n) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have hr : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) :=
    by exact_mod_cast six_mul_choose_three n
  push_cast at hr
  rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at hr

/-- Exact parity-excess identity $b(2k) - \frac{3}{4}\binom{2k}{3} = \frac{k(k - 1)}{2}$. -/
theorem balancedBipartiteCount_even_sub_three_fourths (k : ℕ) :
    (balancedBipartiteCount (2 * k) : ℝ) - (3 / 4 : ℝ) * ((2 * k).choose 3 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rcases k with _ | _ | m
  · simp
  · simp [Nat.choose]
  · set k := m + 2
    have h := two_mul_balancedBipartiteCount_eq (2 * k)
    rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega] at h
    have hr : ((2 * balancedBipartiteCount (2 * k) : ℕ) : ℝ) =
        ((k * k * (2 * k - 2) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr; rw [Nat.cast_sub (by omega)] at hr; push_cast at hr
    have hc := six_mul_choose_three_real (n := 2 * k) (by omega); push_cast at hc; nlinarith

/-- Exact parity-excess identity
$b(2k + 1) - \frac{3}{4}\binom{2k + 1}{3} = \frac{k(2k - 1)}{4}$. -/
theorem balancedBipartiteCount_odd_sub_three_fourths (k : ℕ) :
    (balancedBipartiteCount (2 * k + 1) : ℝ) - (3 / 4 : ℝ) * ((2 * k + 1).choose 3 : ℝ) =
      (k : ℝ) * (2 * (k : ℝ) - 1) / 4 := by
  rcases k with _ | m
  · simp [Nat.choose]
  · set k := m + 1
    have h := two_mul_balancedBipartiteCount_eq (2 * k + 1)
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show 2 * k + 1 - 2 = 2 * k - 1 by omega] at h
    have hr : ((2 * balancedBipartiteCount (2 * k + 1) : ℕ) : ℝ) =
        ((k * (k + 1) * (2 * k - 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hr; rw [Nat.cast_sub (by omega)] at hr; push_cast at hr
    have hc := six_mul_choose_three_real (n := 2 * k + 1) (by omega); push_cast at hc; nlinarith

/-- For every $n \ge 4$, $\frac{3}{4}\binom{n}{3} < b(n)$. -/
theorem three_fourths_choose_lt_balancedBipartiteCount {n : ℕ} (hn : 4 ≤ n) :
    (3 / 4 : ℝ) * (n.choose 3 : ℝ) < (balancedBipartiteCount n : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    nlinarith [balancedBipartiteCount_even_sub_three_fourths k]
  · have hk : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    nlinarith [balancedBipartiteCount_odd_sub_three_fourths k]

/-- Natural-number formulation $3\binom{n}{3} < 4 b(n)$ for $n \ge 4$. -/
theorem three_mul_choose_lt_four_mul_balancedBipartiteCount {n : ℕ} (hn : 4 ≤ n) :
    3 * n.choose 3 < 4 * balancedBipartiteCount n := by
  have h := three_fourths_choose_lt_balancedBipartiteCount hn
  exact_mod_cast (by linarith : (3 : ℝ) * (n.choose 3 : ℝ) < 4 * (balancedBipartiteCount n : ℝ))

/-- The edge density $b(n) / \binom{n}{3}$ of `balancedBipartite3 n` converges to $3 / 4$ as
$n \to \infty$. -/
theorem tendsto_balancedBipartiteCount_div_choose :
    Filter.Tendsto (fun n : ℕ ↦ (balancedBipartiteCount n : ℝ) / (n.choose 3 : ℝ))
      Filter.atTop (nhds ((3 : ℝ) / 4)) := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      let ⟨m, hm⟩ := exists_nat_ge b
      Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ hm.trans (by exact_mod_cast hn)⟩
  have hup : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) / 4 + 3 / (n : ℝ))
      Filter.atTop (nhds ((3 : ℝ) / 4)) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ) / 4)).add (tendsto_const_nhds.div_atTop hnat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩)
  · have hpos : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
    exact (le_div_iff₀ hpos).mpr (three_fourths_choose_lt_balancedBipartiteCount hn).le
  · have hpos : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h6 := six_mul_choose_three_real (n := n) (by omega)
    have hexcess :
        (balancedBipartiteCount n : ℝ) - (3 / 4 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 2 / 8 := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [balancedBipartiteCount_even_sub_three_fourths]; push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · rw [balancedBipartiteCount_odd_sub_three_fourths]; push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hquad : (n : ℝ) ^ 2 ≤ 4 * (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      nlinarith [show (0 : ℝ) ≤ ((n : ℝ) - 4) * (n : ℝ) by nlinarith]
    have hmul1 := mul_le_mul_of_nonneg_right hexcess hn_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hquad hn_pos.le
    have hbound :
        ((balancedBipartiteCount n : ℝ) - (3 / 4 : ℝ) * (n.choose 3 : ℝ)) * (n : ℝ) ≤
          3 * (n.choose 3 : ℝ) := by
      have hcube : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * (n : ℝ) := by ring
      have h6' : 6 * (n.choose 3 : ℝ) = (n : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        linarith [mul_assoc (n : ℝ) ((n : ℝ) - 1) ((n : ℝ) - 2)]
      linarith
    rw [← sub_le_iff_le_add', div_sub' (by positivity), div_le_iff₀ hpos,
      div_mul_eq_mul_div (3 : ℝ) (n : ℝ), le_div_iff₀ hn_pos]
    linarith
end BalancedBipartite

end TauCeti.UniformHypergraph

/-! ### Edge cuts and sparse two-sets in six-vertex simple graphs -/

namespace SimpleGraph

section CutEdges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **edge boundary** $\partial_G(P)$ of a vertex subset `P : Finset V` in a finite simple
graph `G`: the edges of `G` with exactly one endpoint in `P`. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ #(P.filter (· ∈ e)) = 1)

/-- Definitional unfolding of `G.cutEdges P`. -/
lemma cutEdges_def (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    G.cutEdges P = G.edgeFinset.filter (fun e ↦ #(P.filter (· ∈ e)) = 1) := by rfl

@[simp, grind =] lemma mem_cutEdges_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} {e : Sym2 V} :
    e ∈ G.cutEdges P ↔ e ∈ G.edgeFinset ∧ #(P.filter (· ∈ e)) = 1 := by
  rw [cutEdges_def, mem_filter]

/-- An unordered pair `s(u, v)` belongs to `G.cutEdges P` if and only if `u` and `v` are adjacent
in `G` and `P` contains exactly one of `u` and `v`. -/
theorem mem_cutEdges_pair_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset V} {u v : V} :
    s(u, v) ∈ G.cutEdges P ↔ G.Adj u v ∧ ((u ∈ P ∧ v ∉ P) ∨ (u ∉ P ∧ v ∈ P)) := by
  rw [mem_cutEdges_iff, mem_edgeFinset, mem_edgeSet]
  refine and_congr_right fun hadj ↦ ?_
  have hne : u ≠ v := hadj.ne
  by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
  · have hflt : P.filter (· ∈ s(u, v)) = {u, v} := by
      ext w; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
    rw [hflt, card_pair hne]; simp [hu, hv]
  · have hflt : P.filter (· ∈ s(u, v)) = {u} := by
      ext w; simp only [mem_filter, Sym2.mem_iff, mem_singleton]
      exact ⟨fun ⟨hwP, hw⟩ ↦ hw.resolve_right (fun h ↦ hv (h ▸ hwP)),
        fun h ↦ ⟨h ▸ hu, Or.inl h⟩⟩
    rw [hflt, card_singleton]; simp [hu, hv]
  · have hflt : P.filter (· ∈ s(u, v)) = {v} := by
      ext w; simp only [mem_filter, Sym2.mem_iff, mem_singleton]
      exact ⟨fun ⟨hwP, hw⟩ ↦ hw.resolve_left (fun h ↦ hu (h ▸ hwP)),
        fun h ↦ ⟨h ▸ hv, Or.inr h⟩⟩
    rw [hflt, card_singleton]; simp [hu, hv]
  · have hflt : P.filter (· ∈ s(u, v)) = ∅ := by
      ext w; simp only [mem_filter, Sym2.mem_iff, notMem_empty, iff_false, not_and]
      rintro hwP (rfl | rfl)
      · exact hu hwP
      · exact hv hwP
    rw [hflt, card_empty]; simp [hu, hv]

private lemma card_cutEdges_pair_eq_sdiff_add {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (hxy : x ≠ y) :
    #(G.cutEdges {x, y}) =
      #(G.neighborFinset x \ {y}) + #(G.neighborFinset y \ {x}) := by
  let Ex : Finset (Sym2 V) := (G.neighborFinset x \ {y}).image (fun z ↦ s(x, z))
  let Ey : Finset (Sym2 V) := (G.neighborFinset y \ {x}).image (fun z ↦ s(y, z))
  have hcut : G.cutEdges {x, y} = Ex ∪ Ey := by
    ext e; induction e using Sym2.ind with | _ u v =>
    constructor
    · intro hmem
      rcases mem_cutEdges_pair_iff.mp hmem with ⟨hadj, hside⟩
      simp only [mem_insert, mem_singleton, not_or] at hside
      simp only [Ex, Ey, mem_union, mem_image, mem_sdiff, mem_neighborFinset, mem_singleton]
      rcases hside with ⟨rfl | rfl, hvx, hvy⟩ | ⟨⟨hux, huy⟩, rfl | rfl⟩
      · exact Or.inl ⟨v, ⟨hadj, hvy⟩, rfl⟩
      · exact Or.inr ⟨v, ⟨hadj, hvx⟩, rfl⟩
      · exact Or.inl ⟨u, ⟨hadj.symm, huy⟩, Sym2.eq_swap⟩
      · exact Or.inr ⟨u, ⟨hadj.symm, hux⟩, Sym2.eq_swap⟩
    · intro hmem
      simp only [Ex, Ey, mem_union, mem_image, mem_sdiff, mem_neighborFinset, mem_singleton] at hmem
      rcases hmem with ⟨z, ⟨hadj, hzy⟩, hEq⟩ | ⟨z, ⟨hadj, hzx⟩, hEq⟩
      · rw [← hEq, mem_cutEdges_pair_iff]; simp [hadj, hadj.ne', hzy]
      · rw [← hEq, mem_cutEdges_pair_iff]; simp [hadj, hzx, hadj.ne']
  have hdisj : Disjoint Ex Ey := by
    rw [Finset.disjoint_left]; intro e heX heY
    rcases mem_image.mp heX with ⟨z₁, hz₁, rfl⟩
    rcases mem_image.mp heY with ⟨z₂, _, hEq⟩
    have hz₁y : z₁ ≠ y := mem_singleton.not.mp (mem_sdiff.mp hz₁).2
    rcases Sym2.eq_iff.mp hEq.symm with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hxy rfl
    · exact hz₁y rfl
  have hinjX : Set.InjOn (fun z : V ↦ s(x, z)) ↑(G.neighborFinset x \ {y}) := by
    intro z₁ hz₁ z₂ _ hEq
    have hxz₁ : x ≠ z₁ := ((G.mem_neighborFinset x z₁).mp (mem_sdiff.mp hz₁).1).ne
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact absurd rfl hxz₁
  have hinjY : Set.InjOn (fun z : V ↦ s(y, z)) ↑(G.neighborFinset y \ {x}) := by
    intro z₁ hz₁ z₂ _ hEq
    have hyz₁ : y ≠ z₁ := ((G.mem_neighborFinset y z₁).mp (mem_sdiff.mp hz₁).1).ne
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rfl
    · exact absurd rfl hyz₁
  rw [hcut, card_union_of_disjoint hdisj, card_image_of_injOn hinjX, card_image_of_injOn hinjY]

/-- For adjacent vertices `x` and `y` in `G`, the cut size of `{x, y}` satisfies
`#(G.cutEdges {x, y}) + 2 = G.degree x + G.degree y`. -/
theorem card_cutEdges_pair_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (hadj : G.Adj x y) :
    #(G.cutEdges {x, y}) + 2 = G.degree x + G.degree y := by
  rw [card_cutEdges_pair_eq_sdiff_add hadj.ne]
  have h1 := card_sdiff_add_card_eq_card
    (singleton_subset_iff.mpr ((G.mem_neighborFinset x y).mpr hadj))
  have h2 := card_sdiff_add_card_eq_card
    (singleton_subset_iff.mpr ((G.mem_neighborFinset y x).mpr hadj.symm))
  rw [card_singleton, card_neighborFinset_eq_degree] at h1 h2; omega

/-- For distinct non-adjacent vertices `x` and `y` in `G`, the cut size of `{x, y}` equals
`G.degree x + G.degree y`. -/
theorem card_cutEdges_pair_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    #(G.cutEdges {x, y}) = G.degree x + G.degree y := by
  rw [card_cutEdges_pair_eq_sdiff_add hxy]
  have hy : y ∉ G.neighborFinset x := by simpa [G.mem_neighborFinset] using hnadj
  have hx : x ∉ G.neighborFinset y := by
    simpa [G.mem_neighborFinset] using fun h : G.Adj y x ↦ hnadj h.symm
  rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hy,
    sdiff_singleton_eq_erase, erase_eq_of_notMem hx,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

/-- Every simple graph on `6` vertices with at most `4` edges contains a `2`-element vertex subset
`P` with `#(G.cutEdges P) ≤ 1`. -/
theorem exists_pair_card_cutEdges_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 6) (he : #G.edgeFinset ≤ 4) :
    ∃ P : Finset V, #P = 2 ∧ #(G.cutEdges P) ≤ 1 := by
  have hsum : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  by_cases hiso : ∃ x : V, G.degree x = 0
  · rcases hiso with ⟨x, hx0⟩
    have hrest_sum : ∑ y ∈ univ.erase x, G.degree y ≤ 8 := by
      have hadd := add_sum_erase (univ : Finset V) (fun v ↦ G.degree v) (mem_univ x); omega
    have hcard5 : #(univ.erase x) = 5 := by rw [card_erase_of_mem (mem_univ x), card_univ, hV]
    have hex_y : ∃ y ∈ univ.erase x, G.degree y ≤ 1 := by
      by_contra! hgt
      have h10 : 10 ≤ ∑ y ∈ univ.erase x, G.degree y := by
        calc 10 = #(univ.erase x) * 2 := by rw [hcard5]
          _ = ∑ _y ∈ univ.erase x, 2 := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ y ∈ univ.erase x, G.degree y := sum_le_sum hgt
      omega
    rcases hex_y with ⟨y, hy, hdeg_y⟩
    have hxy : x ≠ y := (ne_of_mem_erase hy).symm
    have hnadj : ¬ G.Adj x y := fun hadj ↦ by
      have hpos : 0 < #(G.neighborFinset x) :=
        card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hadj⟩
      rw [card_neighborFinset_eq_degree] at hpos; omega
    refine ⟨{x, y}, card_pair hxy, ?_⟩
    rw [card_cutEdges_pair_of_not_adj hxy hnadj]; omega
  · push Not at hiso
    have hdeg_ge : ∀ v : V, 1 ≤ G.degree v := fun v ↦ Nat.pos_of_ne_zero (hiso v)
    have hdeg_le : ∀ v : V, G.degree v ≤ 3 := fun v ↦ by
      have h1 : (∑ u : V, (G.degree u - 1)) + ∑ _u : V, 1 = ∑ u : V, G.degree u := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hdeg_ge u)
      rw [sum_const, card_univ, hV, smul_eq_mul] at h1
      have hv_le := single_le_sum (f := fun u ↦ G.degree u - 1) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ v)
      omega
    have hsq_sum : (∑ v : V, G.degree v ^ 2) + 18 ≤ 8 * #G.edgeFinset := by
      have hle := sum_le_sum (s := (univ : Finset V)) fun v _ ↦
        (by nlinarith [hdeg_ge v, hdeg_le v] : G.degree v ^ 2 + 3 ≤ 4 * G.degree v)
      rw [sum_add_distrib, sum_const, card_univ, hV, smul_eq_mul, ← Finset.mul_sum, hsum] at hle
      omega
    let D : Finset (V × V) := (univ ×ˢ univ).filter fun p ↦ G.Adj p.1 p.2
    have hadj_cnt (u : V) : (∑ w : V, if G.Adj u w then 1 else 0) = G.degree u := by
      rw [← card_neighborFinset_eq_degree, card_eq_sum_ones, ← sum_filter]
      congr 1; ext w; simp [G.mem_neighborFinset]
    have hD_card : #D = 2 * #G.edgeFinset := by
      rw [← hsum, card_eq_sum_ones, sum_filter, sum_product]
      exact sum_congr rfl fun u _ ↦ hadj_cnt u
    have hD_sum1 : ∑ p ∈ D, G.degree p.1 = ∑ u : V, G.degree u ^ 2 := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun u _ ↦ ?_
      have hmul : (∑ w : V, if G.Adj u w then G.degree u else 0) =
          (∑ w : V, if G.Adj u w then 1 else 0) * G.degree u := by
        rw [Finset.sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hmul, hadj_cnt, sq]
    have hD_sum2 : ∑ p ∈ D, G.degree p.2 = ∑ w : V, G.degree w ^ 2 := by
      rw [← hD_sum1]
      refine sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
          (mem_filter.mp hp).2.symm⟩)
        (fun _ _ _ _ hEq ↦ Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1)
        (fun q hq ↦ ⟨(q.2, q.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
          (mem_filter.mp hq).2.symm⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hex_D : ∃ p ∈ D, G.degree p.1 + G.degree p.2 ≤ 3 := by
      by_contra! hge4
      have h8 : 8 * #G.edgeFinset ≤ 2 * ∑ v : V, G.degree v ^ 2 := by
        calc 8 * #G.edgeFinset = #D * 4 := by omega
          _ = ∑ _p ∈ D, 4 := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ p ∈ D, (G.degree p.1 + G.degree p.2) := sum_le_sum hge4
          _ = 2 * ∑ v : V, G.degree v ^ 2 := by rw [sum_add_distrib, hD_sum1, hD_sum2, two_mul]
      omega
    rcases hex_D with ⟨⟨x, y⟩, hpD, hdeg_xy⟩
    dsimp only at hdeg_xy
    have hadj : G.Adj x y := (mem_filter.mp hpD).2
    have hcut := card_cutEdges_pair_of_adj hadj
    exact ⟨{x, y}, card_pair hadj.ne, by omega⟩

end CutEdges

end SimpleGraph
