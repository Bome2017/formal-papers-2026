module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Eion Mulrenin, Cosmin
   Pohoata, "Two counterexamples to a conjecture about even cycles", arXiv:2603.24515 (v1),
   https://arxiv.org/abs/2603.24515v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_24515.HypercubeLayerBasis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Axenovich–Martin–Winter Prefix-Sum Edge Coloring and $C_{10}$-Elimination

This module formalizes in Lean under standard Lean axioms the Axenovich–Martin–Winter
modulo-3 prefix-sum edge coloring of hypercube subgraphs and the elimination of $C_{10}$
copies on any $C_6^-$-free hypercube layer subgraph:

1. **Prefix Hamming weight and modulo-3 edge coloring**: `prefixBitWeight` and
   `prefixColorSubgraph H c`, together with their definitional expansions, adjacency
   characterization, decidable adjacency, and subgraph monotonicity.
2. **One-third edge pigeonhole bound**: `exists_prefixColorSubgraph_three_mul_ge`, showing that
   for any spanning subgraph `H ≤ SimpleGraph.hypercubeGraph n`, some color `c : ZMod 3`
   retains at least a third of the edges of `H`.
3. **$C_{10}$-freeness on $C_6^-$-free layer subgraphs**:
   `free_cycleGraph_ten_prefixColorSubgraph_of_layer`, proving that if `H ≤ hypercubeLayerGraph n r`
   avoids $C_6^-$ configurations, then every monochromatic subgraph `prefixColorSubgraph H c`
   is $C_{10}$-free.

## Main declarations
* `Papers.arxiv_2603_24515.prefixBitWeight`,
  `Papers.arxiv_2603_24515.prefixBitWeight_def`,
  `Papers.arxiv_2603_24515.prefixBitWeight_eq_of_eq_lt`.
* `Papers.arxiv_2603_24515.prefixColorSubgraph`,
  `Papers.arxiv_2603_24515.prefixColorSubgraph_def`,
  `Papers.arxiv_2603_24515.prefixColorSubgraph_adj`,
  `Papers.arxiv_2603_24515.instDecidableRelPrefixColorSubgraphAdj`,
  `Papers.arxiv_2603_24515.prefixColorSubgraph_le`.
* `Papers.arxiv_2603_24515.exists_prefixColorSubgraph_three_mul_ge`.
* `Papers.arxiv_2603_24515.free_cycleGraph_ten_prefixColorSubgraph_of_layer`.

## Source correspondence
* `cycles.tex`:
  * Axenovich–Martin–Winter reduction $\mathrm{ex}(Q_n, C_{10}) \ge \tfrac{1}{3}
    \mathrm{ex}^*(Q_n, C_6^-)$ cited in Section 2 (lines 263–269):
    `prefixBitWeight`, `prefixColorSubgraph`, `exists_prefixColorSubgraph_three_mul_ge`, and
    `free_cycleGraph_ten_prefixColorSubgraph_of_layer`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2603_24515

open Finset Function

/-! ### 1. Prefix Hamming weight and modulo-3 edge coloring -/

/-- The prefix Hamming weight of `x : Fin n → Bool` strictly before coordinate `i : Fin n`,
counting indices `j < i` with `x j = true`. -/
def prefixBitWeight {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℕ :=
  #(Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = true)

/-- Definitional expansion of `prefixBitWeight`. -/
theorem prefixBitWeight_def {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    prefixBitWeight x i = #(Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = true) := by
  simp only [prefixBitWeight]

/-- If `x` and `y` agree on all coordinates strictly preceding `i`, then they have equal
`prefixBitWeight` at `i`. -/
theorem prefixBitWeight_eq_of_eq_lt {n : ℕ} {x y : Fin n → Bool} {i : Fin n}
    (h : ∀ j : Fin n, j < i → x j = y j) :
    prefixBitWeight x i = prefixBitWeight y i := by
  simp only [prefixBitWeight_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hj ↦ by rw [h j hj]

/-- The monochromatic subgraph of `H` keeping edges `{x, y}` of `H ∩ Q_n` whose unique flipped
coordinate `i` has prefix Hamming weight congruent to `c` modulo `3`. -/
def prefixColorSubgraph {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (c : ZMod 3) :
    SimpleGraph (Fin n → Bool) where
  Adj x y := H.Adj x y ∧ (SimpleGraph.hypercubeGraph n).Adj x y ∧
    ∃ i : Fin n, x i ≠ y i ∧ (∀ j, j ≠ i → x j = y j) ∧
      (prefixBitWeight x i : ZMod 3) = c
  symm := ⟨fun _ _ ⟨hH, hQ, i, hne, heq, hc⟩ ↦
    ⟨hH.symm, hQ.symm, i, hne.symm, fun j hj ↦ (heq j hj).symm,
      (prefixBitWeight_eq_of_eq_lt fun j hj ↦ heq j (Fin.ne_of_lt hj)) ▸ hc⟩⟩
  loopless := ⟨fun x ⟨hH, _⟩ ↦ H.loopless.irrefl x hH⟩

/-- Definitional expansion of `prefixColorSubgraph`. -/
theorem prefixColorSubgraph_def {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (c : ZMod 3) :
    prefixColorSubgraph H c =
      { Adj := fun x y ↦ H.Adj x y ∧ (SimpleGraph.hypercubeGraph n).Adj x y ∧
          ∃ i : Fin n, x i ≠ y i ∧ (∀ j, j ≠ i → x j = y j) ∧
            (prefixBitWeight x i : ZMod 3) = c
        symm := ⟨fun _ _ ⟨hH, hQ, i, hne, heq, hc⟩ ↦
          ⟨hH.symm, hQ.symm, i, hne.symm, fun j hj ↦ (heq j hj).symm,
            (prefixBitWeight_eq_of_eq_lt fun j hj ↦ heq j (Fin.ne_of_lt hj)) ▸ hc⟩⟩
        loopless := ⟨fun x ⟨hH, _⟩ ↦ H.loopless.irrefl x hH⟩ } := by
  simp only [prefixColorSubgraph]

/-- Adjacency characterization for `prefixColorSubgraph`. -/
@[simp, grind =]
theorem prefixColorSubgraph_adj {n : ℕ} {H : SimpleGraph (Fin n → Bool)} {c : ZMod 3}
    {x y : Fin n → Bool} :
    (prefixColorSubgraph H c).Adj x y ↔
      H.Adj x y ∧ (SimpleGraph.hypercubeGraph n).Adj x y ∧
        ∃ i : Fin n, x i ≠ y i ∧ (∀ j, j ≠ i → x j = y j) ∧
          (prefixBitWeight x i : ZMod 3) = c := by
  simp only [prefixColorSubgraph]

/-- Decidable adjacency instance for `prefixColorSubgraph`. -/
instance instDecidableRelPrefixColorSubgraphAdj {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (c : ZMod 3) :
    DecidableRel (prefixColorSubgraph H c).Adj := fun _ _ ↦
  decidable_of_iff _ prefixColorSubgraph_adj.symm

/-- Every `prefixColorSubgraph H c` is a spanning subgraph of `H`. -/
theorem prefixColorSubgraph_le {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (c : ZMod 3) :
    prefixColorSubgraph H c ≤ H :=
  fun _ _ h ↦ (prefixColorSubgraph_adj.mp h).1

/-- Every `prefixColorSubgraph H c` is a spanning subgraph of `SimpleGraph.hypercubeGraph n`. -/
theorem prefixColorSubgraph_le_hypercubeGraph {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (c : ZMod 3) :
    prefixColorSubgraph H c ≤ SimpleGraph.hypercubeGraph n :=
  fun _ _ h ↦ (prefixColorSubgraph_adj.mp h).2.1

/-! ### 2. One-third edge pigeonhole bound -/

private lemma eq_of_diff_at_unique {n : ℕ} {x y : Fin n → Bool} {i₁ i₂ : Fin n}
    (hne₂ : x i₂ ≠ y i₂) (heq₁ : ∀ j, j ≠ i₁ → x j = y j) : i₁ = i₂ := by
  by_contra h
  exact hne₂ (heq₁ i₂ (Ne.symm h))

/-- For any spanning subgraph `H ≤ SimpleGraph.hypercubeGraph n`, some modulo-3 color `c` gives
a monochromatic subgraph `prefixColorSubgraph H c` with
`#H.edgeFinset ≤ 3 * #(prefixColorSubgraph H c).edgeFinset`. -/
theorem exists_prefixColorSubgraph_three_mul_ge {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hH : H ≤ SimpleGraph.hypercubeGraph n) :
    ∃ c : ZMod 3, #H.edgeFinset ≤ 3 * #(prefixColorSubgraph H c).edgeFinset := by
  have hunion : H.edgeFinset =
      Finset.univ.biUnion fun c : ZMod 3 ↦ (prefixColorSubgraph H c).edgeFinset := by
    ext e
    refine Sym2.ind (fun x y ↦ ?_) e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine ⟨fun hadj ↦ ?_, fun ⟨c, hc⟩ ↦ prefixColorSubgraph_le H c hc⟩
    have hQ := hH hadj
    obtain ⟨i, hne, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hQ
    exact ⟨(prefixBitWeight x i : ZMod 3), prefixColorSubgraph_adj.mpr
      ⟨hadj, hQ, i, hne, heq, rfl⟩⟩
  have hcard : #H.edgeFinset = ∑ c : ZMod 3, #(prefixColorSubgraph H c).edgeFinset := by
    rw [hunion, Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    revert he₁ he₂
    refine Sym2.ind (fun x y he₁ he₂ ↦ ?_) e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, prefixColorSubgraph_adj] at he₁ he₂
    obtain ⟨_, _, i₁, _, heq₁, hc₁⟩ := he₁
    obtain ⟨_, _, i₂, hne₂, _, hc₂⟩ := he₂
    have hi : i₁ = i₂ := eq_of_diff_at_unique hne₂ heq₁
    subst hi
    exact hne (hc₁.symm.trans hc₂)
  obtain ⟨c, _, hc_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod 3))
    (fun c ↦ #(prefixColorSubgraph H c).edgeFinset) ⟨0, Finset.mem_univ _⟩
  refine ⟨c, ?_⟩
  rw [hcard]
  calc ∑ c' : ZMod 3, #(prefixColorSubgraph H c').edgeFinset
      ≤ ∑ _ : ZMod 3, #(prefixColorSubgraph H c).edgeFinset :=
        Finset.sum_le_sum fun c' hc' ↦ hc_max c' hc'
    _ = 3 * #(prefixColorSubgraph H c).edgeFinset := by
        simp [Finset.sum_const, ZMod.card]

/-! ### 3. $C_{10}$-freeness on $C_6^-$-free hypercube layer subgraphs -/

private def shiftCycle10Iso :
    SimpleGraph.cycleGraph 10 ≃g SimpleGraph.cycleGraph 10 where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := add_sub_cancel_right i 1
  right_inv i := sub_add_cancel i 1
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub]

private def natToFin10 (i : ℕ) : Fin 10 := Fin.ofNat 10 i

@[simp] private lemma natToFin10_val (i : ℕ) : (natToFin10 i).1 = i % 10 := Fin.val_ofNat 10 i
@[simp] private lemma natToFin10_zero : natToFin10 0 = 0 := rfl
@[simp] private lemma natToFin10_one : natToFin10 1 = 1 := rfl
@[simp] private lemma natToFin10_two : natToFin10 2 = 2 := rfl

private lemma natToFin10_add (i j : ℕ) : natToFin10 (i + j) = natToFin10 i + natToFin10 j :=
  Fin.ext (by rw [Fin.val_add, natToFin10_val, natToFin10_val, natToFin10_val, Nat.add_mod])

private lemma natToFin10_self (x : Fin 10) : natToFin10 x.1 = x :=
  Fin.ext (by rw [natToFin10_val, Nat.mod_eq_of_lt x.isLt])

private lemma fin10_val_sub (x y : Fin 10) :
    (x - y).1 = if y.1 ≤ x.1 then x.1 - y.1 else 10 + x.1 - y.1 := by
  have := x.isLt; have := y.isLt; rw [Fin.val_sub]; split_ifs <;> omega

private lemma fin10_add_one_parity (t : Fin 10) : (t + 1).1 % 2 = 1 - t.1 % 2 := by
  have := t.isLt; rw [Fin.val_add, Fin.val_one]; omega

private lemma fin10_sub_parity (x y : Fin 10) : (x - y).1 % 2 = 0 ↔ x.1 % 2 = y.1 % 2 := by
  have := x.isLt; have := y.isLt; rw [fin10_val_sub]; split_ifs <;> omega

private lemma fin10_sub_parity_eq (a b z : Fin 10) :
    (a - z).1 % 2 = (b - z).1 % 2 ↔ a.1 % 2 = b.1 % 2 := by
  have := a.isLt; have := b.isLt; have := z.isLt
  rw [fin10_val_sub, fin10_val_sub]; split_ifs <;> omega

private lemma decide_odd_succ (k : ℕ) : decide (Odd (k + 1)) = !(decide (Odd k)) := by
  cases h : decide (Odd k) <;> simp_all [Nat.odd_add_one]

private lemma card_filter_split_finset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a, a ∉ S → (P a ↔ Q a)) :
    #(Finset.univ.filter P) =
      #(S.filter P) + #(Finset.univ.filter fun a ↦ a ∉ S ∧ Q a) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P) (· ∈ S)
  have hleft : (Finset.univ.filter P).filter (· ∈ S) = S.filter P := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  have hright : (Finset.univ.filter P).filter (· ∉ S) =
      Finset.univ.filter fun a ↦ a ∉ S ∧ Q a := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, ha⟩ ↦ ⟨ha, (hPQ a ha).mp hp⟩, fun ⟨ha, hq⟩ ↦ ⟨(hPQ a ha).mpr hq, ha⟩⟩
  rw [hleft, hright] at hpart; exact hpart.symm

private lemma card_choose_lt_five_pair {m w₀ : ℕ} (hm : m ≤ 4)
    (h₀ : 5 ≤ m.choose w₀) (h₁ : 5 ≤ m.choose (w₀ + 1)) : False := by
  have hw₀ : w₀ ≤ m := by
    by_contra hlt; rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at h₀; omega
  interval_cases m <;> interval_cases w₀ <;> simp_all

private def window5 (a : Fin 10) : Finset (Fin 10) :=
  (Finset.range 5).image fun i : ℕ ↦ a + natToFin10 i

private lemma mem_window5_iff {a t : Fin 10} : t ∈ window5 a ↔ (t - a).1 < 5 := by
  simp only [window5, Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ by rw [← heq, add_sub_cancel_left, natToFin10_val]; omega,
    fun hlt ↦ ⟨(t - a).1, hlt, Fin.ext (by
      rw [Fin.val_add, natToFin10_val, fin10_val_sub]; have := t.isLt; have := a.isLt
      split_ifs <;> omega)⟩⟩

private def inOpenArc (u v x : Fin 10) : Prop := x ≠ u ∧ x ≠ v ∧ (x - u).1 < (v - u).1

private instance instDecidableInOpenArc (u v x : Fin 10) : Decidable (inOpenArc u v x) :=
  inferInstanceAs (Decidable (x ≠ u ∧ x ≠ v ∧ (x - u).1 < (v - u).1))

private lemma inOpenArc_shift (u v x z : Fin 10) :
    inOpenArc (u - z) (v - z) (x - z) ↔ inOpenArc u v x := by
  simp only [inOpenArc, ne_eq, sub_left_inj, sub_sub_sub_cancel_right]

private lemma inOpenArc_swap {u v x : Fin 10} (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) :
    inOpenArc v u x ↔ ¬ inOpenArc u v x := by
  simp only [inOpenArc, hxu, hxv, ne_eq, not_false_eq_true, true_and, not_lt]
  have h1 : x - v = (x - u) - (v - u) := by abel
  have h2 : u - v = (0 : Fin 10) - (v - u) := by abel
  rw [h1, h2, fin10_val_sub (x - u) (v - u), fin10_val_sub 0 (v - u)]
  have hxu0 : 0 < (x - u).1 := Fin.pos_of_ne_zero (sub_ne_zero.mpr hxu)
  have hvu0 : 0 < (v - u).1 := Fin.pos_of_ne_zero (sub_ne_zero.mpr huv.symm)
  have hxv_ne : (x - u).1 ≠ (v - u).1 := fun h ↦ hxv (sub_left_inj.mp (Fin.ext h))
  have hxlt := (x - u).isLt; have hvlt := (v - u).isLt
  have h0 : ((0 : Fin 10) : ℕ) = 0 := rfl
  rw [h0]; split_ifs <;> omega

private def chordsCross (a₁ a₂ b₁ b₂ : Fin 10) : Prop :=
  inOpenArc a₁ a₂ b₁ ≠ inOpenArc a₁ a₂ b₂

private instance instDecidableChordsCross (a₁ a₂ b₁ b₂ : Fin 10) :
    Decidable (chordsCross a₁ a₂ b₁ b₂) :=
  inferInstanceAs (Decidable (inOpenArc a₁ a₂ b₁ ≠ inOpenArc a₁ a₂ b₂))

private lemma chordsCross_shift (a₁ a₂ b₁ b₂ z : Fin 10) :
    chordsCross (a₁ - z) (a₂ - z) (b₁ - z) (b₂ - z) ↔ chordsCross a₁ a₂ b₁ b₂ := by
  simp only [chordsCross, inOpenArc_shift]

private lemma chordsCross_swap_left {a₁ a₂ b₁ b₂ : Fin 10} (ha : a₁ ≠ a₂)
    (hb₁₁ : b₁ ≠ a₁) (hb₁₂ : b₁ ≠ a₂) (hb₂₁ : b₂ ≠ a₁) (hb₂₂ : b₂ ≠ a₂) :
    chordsCross a₂ a₁ b₁ b₂ ↔ chordsCross a₁ a₂ b₁ b₂ := by
  simp only [chordsCross, inOpenArc_swap ha hb₁₁ hb₁₂, inOpenArc_swap ha hb₂₁ hb₂₂, ne_eq]; tauto

private lemma chordsCross_swap_right (a₁ a₂ b₁ b₂ : Fin 10) :
    chordsCross a₁ a₂ b₂ b₁ ↔ chordsCross a₁ a₂ b₁ b₂ := by simp only [chordsCross, ne_comm]

private lemma chordsCross_symm_zero {a₂ b₁ b₂ : Fin 10}
    (ha : (0 : Fin 10) ≠ a₂) (hb : b₁ ≠ b₂) (h11 : (0 : Fin 10) ≠ b₁)
    (h12 : (0 : Fin 10) ≠ b₂) (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂) :
    chordsCross 0 a₂ b₁ b₂ ↔ chordsCross b₁ b₂ 0 a₂ := by
  simp only [chordsCross, inOpenArc, ne_eq, eq_iff_iff, h11.symm, h12.symm, h21, h22, h11, h12,
    not_false_eq_true, true_and, sub_zero]
  have ha0 : 0 < a₂.1 := Fin.pos_of_ne_zero ha.symm
  have hb10 : 0 < b₁.1 := Fin.pos_of_ne_zero h11.symm
  have hb20 : 0 < b₂.1 := Fin.pos_of_ne_zero h12.symm
  have ha2lt := a₂.isLt; have hb1lt := b₁.isLt; have hb2lt := b₂.isLt
  have h12' : b₁.1 ≠ b₂.1 := fun h ↦ hb (Fin.ext h)
  have h21' : a₂.1 ≠ b₁.1 := fun h ↦ h21 (Fin.ext h)
  have h22' : a₂.1 ≠ b₂.1 := fun h ↦ h22 (Fin.ext h)
  rw [fin10_val_sub 0 b₁, fin10_val_sub a₂ b₁, fin10_val_sub b₂ b₁]
  have h0 : ((0 : Fin 10) : ℕ) = 0 := rfl; rw [h0]
  by_cases hA : b₁.1 < a₂.1 <;> by_cases hB : b₂.1 < a₂.1 <;>
    by_cases hC : (if b₁.1 ≤ 0 then 0 - b₁.1 else 10 + 0 - b₁.1) <
      (if b₁.1 ≤ b₂.1 then b₂.1 - b₁.1 else 10 + b₂.1 - b₁.1) <;>
    by_cases hD : (if b₁.1 ≤ a₂.1 then a₂.1 - b₁.1 else 10 + a₂.1 - b₁.1) <
      (if b₁.1 ≤ b₂.1 then b₂.1 - b₁.1 else 10 + b₂.1 - b₁.1) <;>
    simp_all <;> split_ifs at * <;> omega

private lemma chordsCross_symm {a₁ a₂ b₁ b₂ : Fin 10} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂) (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂) :
    chordsCross a₁ a₂ b₁ b₂ ↔ chordsCross b₁ b₂ a₁ a₂ := by
  rw [← chordsCross_shift a₁ a₂ b₁ b₂ a₁, ← chordsCross_shift b₁ b₂ a₁ a₂ a₁, sub_self]
  exact chordsCross_symm_zero (sub_ne_zero.mpr ha.symm).symm
    (fun h ↦ hb (sub_left_inj.mp h)) (sub_ne_zero.mpr h11.symm).symm
    (sub_ne_zero.mpr h12.symm).symm (fun h ↦ h21 (sub_left_inj.mp h))
    (fun h ↦ h22 (sub_left_inj.mp h))

private lemma fin5_all_dist3_contradiction
    {u : Fin 5 → Fin 10} (hu_inj : Function.Injective u)
    (hno_next : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → u k₂ ≠ u k₁ + 1)
    (h01 : ¬ chordsCross (u 0) (u 0 + 3) (u 1) (u 1 + 3))
    (h34 : ¬ chordsCross (u 3) (u 3 + 3) (u 4) (u 4 + 3))
    (h2 : chordsCross (u 2) (u 2 + 3) (u 0) (u 0 + 3) ↔
      chordsCross (u 2) (u 2 + 3) (u 1) (u 1 + 3)) : False := by
  let U : Finset (Fin 10) := Finset.univ.image u
  have hcardU : #U = 5 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hnot_succ : ∀ x ∈ U, x + 1 ∉ U := by
    rintro x hx hx1
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hx1
    exact hno_next k₁ k₂ (by rintro rfl; simp at hk₂) hk₂
  have himg_compl : U.image (· + 1) = Finset.univ \ U := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_succ x hx⟩) ?_
    rw [Finset.card_image_of_injective _ (fun x y h ↦ add_right_cancel h),
      Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
      Fintype.card_fin, hcardU]
  have hadd2 : ∀ x ∈ U, x + 2 ∈ U := fun x hx ↦ by
    by_contra hnot
    have hmem : x + 2 ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (himg_compl ▸ hmem)
    exact hnot_succ x hx ((add_right_cancel (by rw [hyx]; abel : y + 1 = (x + 1) + 1)) ▸ hy)
  have hU_even : ∀ k : Fin 5, ((u k - u 0).1 % 2 = 0) := by
    have hsub : (Finset.univ.image fun m : Fin 5 ↦ u 0 + natToFin10 (2 * m.1)) ⊆ U := by
      intro x hx; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      have hm : ∀ d : ℕ, u 0 + natToFin10 (2 * d) ∈ U := fun d ↦ by
        induction d with
        | zero => simp [U]
        | succ d ih =>
          rw [show u 0 + natToFin10 (2 * (d + 1)) = (u 0 + natToFin10 (2 * d)) + 2 by
            rw [Nat.mul_add, Nat.mul_one, natToFin10_add, natToFin10_two]; abel]
          exact hadd2 _ ih
      exact hm m.1
    have hinj2 : Function.Injective (fun m : Fin 5 ↦ u 0 + natToFin10 (2 * m.1)) := fun m₁ m₂ h ↦ by
      have hval := congrArg Fin.val (add_left_cancel h)
      rw [natToFin10_val, natToFin10_val] at hval
      have := m₁.isLt; have := m₂.isLt; exact Fin.ext (by omega)
    have hEqU : Finset.univ.image (fun m : Fin 5 ↦ u 0 + natToFin10 (2 * m.1)) = U :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin, hcardU])
    intro k
    have hkU : u k ∈ U := Finset.mem_image_of_mem u (Finset.mem_univ k)
    rw [← hEqU] at hkU
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hkU
    have hdiff : u k - u 0 = natToFin10 (2 * m.1) := by rw [← hm, add_sub_cancel_left]
    rw [hdiff, natToFin10_val]; have := m.isLt; omega
  let a : Fin 5 → Fin 10 := fun k ↦ u k - u 0
  have ha_inj : Function.Injective a := fun k₁ k₂ h ↦ hu_inj (sub_left_inj.mp h)
  have ha0 : a 0 = 0 := sub_self (u 0)
  have hcross_iff : ∀ k₁ k₂ : Fin 5,
      chordsCross (u k₁) (u k₁ + 3) (u k₂) (u k₂ + 3) ↔
        chordsCross (a k₁) (a k₁ + 3) (a k₂) (a k₂ + 3) := fun k₁ k₂ ↦ by
    rw [← chordsCross_shift (u k₁) (u k₁ + 3) (u k₂) (u k₂ + 3) (u 0),
      show u k₁ + 3 - u 0 = a k₁ + 3 by dsimp [a]; abel,
      show u k₂ + 3 - u 0 = a k₂ + 3 by dsimp [a]; abel]
  rw [hcross_iff 0 1] at h01; rw [hcross_iff 3 4] at h34
  rw [hcross_iff 2 0, hcross_iff 2 1] at h2
  have hmem_even : ∀ x : Fin 10, x.1 % 2 = 0 → x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 := by
    intro x hx; fin_cases x <;> simp_all
  have hne : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → a k₁ ≠ a k₂ := fun k₁ k₂ h heq ↦ h (ha_inj heq)
  have h34_kill : ∀ v1 v2 : Fin 10, (v1 = 4 ∧ v2 = 2) ∨ (v1 = 6 ∧ v2 = 8) →
      a 1 = v1 → a 2 = v2 → False := by
    rintro v1 v2 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h1 h2v <;>
      rcases hmem_even (a 3) (hU_even 3) with h3v | h3v | h3v | h3v | h3v <;>
      rcases hmem_even (a 4) (hU_even 4) with h4v | h4v | h4v | h4v | h4v <;> first
      | exact hne 3 0 (by decide) (h3v.trans ha0.symm)
      | exact hne 3 1 (by decide) (h3v.trans h1.symm)
      | exact hne 3 2 (by decide) (h3v.trans h2v.symm)
      | exact hne 4 0 (by decide) (h4v.trans ha0.symm)
      | exact hne 4 1 (by decide) (h4v.trans h1.symm)
      | exact hne 4 2 (by decide) (h4v.trans h2v.symm)
      | exact hne 4 3 (by decide) (h4v.trans h3v.symm)
      | exact h34 (by rw [h3v, h4v]; decide)
  rcases hmem_even (a 1) (hU_even 1) with h1 | h1 | h1 | h1 | h1
  · exact hne 1 0 (by decide) (h1.trans ha0.symm)
  · exact h01 (by rw [ha0, h1]; decide)
  · rcases hmem_even (a 2) (hU_even 2) with h2v | h2v | h2v | h2v | h2v <;> first
      | exact hne 2 0 (by decide) (h2v.trans ha0.symm)
      | exact h34_kill 4 2 (Or.inl ⟨rfl, rfl⟩) h1 h2v
      | exact hne 2 1 (by decide) (h2v.trans h1.symm)
      | exact absurd h2 (by rw [ha0, h1, h2v]; decide)
  · rcases hmem_even (a 2) (hU_even 2) with h2v | h2v | h2v | h2v | h2v <;> first
      | exact hne 2 0 (by decide) (h2v.trans ha0.symm)
      | exact absurd h2 (by rw [ha0, h1, h2v]; decide)
      | exact hne 2 1 (by decide) (h2v.trans h1.symm)
      | exact h34_kill 6 8 (Or.inr ⟨rfl, rfl⟩) h1 h2v
  · exact h01 (by rw [ha0, h1]; decide)

private lemma partner_case2_contradiction
    {partner : Fin 10 → Fin 10} {kAt : Fin 10 → Fin 5}
    {cross : Fin 5 → Fin 5 → Prop}
    (hinv : ∀ x, partner (partner x) = x)
    (hpar : ∀ x, (partner x).1 % 2 ≠ x.1 % 2)
    (hnonadj : ∀ x, partner x ≠ x + 1 ∧ partner x ≠ x - 1)
    (h05 : partner 0 = 5)
    (hkAt_partner : ∀ x, kAt (partner x) = kAt x)
    (hkAt_eq : ∀ x y, kAt x = kAt y ↔ x = y ∨ x = partner y)
    (hkAt_surj : ∀ k : Fin 5, ∃ z : Fin 10, kAt z = k)
    (hnowin : ∀ a x y : Fin 10, kAt x ≠ kAt y →
      x ∈ window5 a → partner x ∈ window5 a →
      y ∈ window5 a → partner y ∈ window5 a → False)
    (hcross_iff : ∀ x y : Fin 10, kAt x ≠ kAt y →
      (chordsCross x (partner x) y (partner y) ↔ cross (kAt x) (kAt y)))
    (hcross_symm : ∀ a b, cross a b → cross b a)
    (h01 : ¬ cross 0 1) (h34 : ¬ cross 3 4) : False := by
  have hp_inj : Function.Injective partner := fun x y h ↦ by
    have := congrArg partner h; simpa [hinv] using this
  have h50 : partner 5 = 0 := by rw [← h05, hinv]
  have hkill : ∀ x y : Fin 10, kAt x ≠ kAt y →
      (∀ z : Fin 10, kAt z ≠ kAt x → chordsCross x (partner x) z (partner z)) →
      (∀ z : Fin 10, kAt z ≠ kAt y → chordsCross y (partner y) z (partner z)) → False := by
    intro x y hne hx hy
    have huniq : ∀ w : Fin 10,
        (∀ z : Fin 10, kAt z ≠ kAt w → chordsCross w (partner w) z (partner z)) →
        kAt w = 2 := fun w hw ↦ by
      obtain ⟨kw, hkw⟩ : ∃ kw : Fin 5, kAt w = kw := ⟨_, rfl⟩
      fin_cases kw
      · obtain ⟨z, hz⟩ := hkAt_surj 1
        have hc := (hcross_iff w z (by rw [hkw, hz]; decide)).mp (hw z (by rw [hkw, hz]; decide))
        rw [hkw, hz] at hc; exact absurd hc h01
      · obtain ⟨z, hz⟩ := hkAt_surj 0
        have hc := (hcross_iff w z (by rw [hkw, hz]; decide)).mp (hw z (by rw [hkw, hz]; decide))
        rw [hkw, hz] at hc; exact absurd (hcross_symm _ _ hc) h01
      · exact hkw
      · obtain ⟨z, hz⟩ := hkAt_surj 4
        have hc := (hcross_iff w z (by rw [hkw, hz]; decide)).mp (hw z (by rw [hkw, hz]; decide))
        rw [hkw, hz] at hc; exact absurd hc h34
      · obtain ⟨z, hz⟩ := hkAt_surj 3
        have hc := (hcross_iff w z (by rw [hkw, hz]; decide)).mp (hw z (by rw [hkw, hz]; decide))
        rw [hkw, hz] at hc; exact absurd (hcross_symm _ _ hc) h34
    exact hne ((huniq x hx).trans (huniq y hy).symm)
  have hne_kAt : ∀ x y : Fin 10, x ≠ y → x ≠ partner y → kAt x ≠ kAt y := fun x y h1 h2 h ↦ by
    rcases (hkAt_eq x y).mp h with rfl | rfl <;> contradiction
  have hmem_even : ∀ y : Fin 10, y.1 % 2 = 0 → y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6 ∨ y = 8 := by
    intro y hy; fin_cases y <;> simp_all
  have hmem_odd : ∀ y : Fin 10, y.1 % 2 = 1 → y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 7 ∨ y = 9 := by
    intro y hy; fin_cases y <;> simp_all
  have hpar_even : ∀ x : Fin 10, x.1 % 2 = 1 → (partner x).1 % 2 = 0 := fun x hx ↦ by
    have := hpar x; have := Nat.mod_two_eq_zero_or_one (partner x).1; omega
  have hpar_odd : ∀ x : Fin 10, x.1 % 2 = 0 → (partner x).1 % 2 = 1 := fun x hx ↦ by
    have := hpar x; have := Nat.mod_two_eq_zero_or_one (partner x).1; omega
  have hne_p : ∀ {x a b : Fin 10}, partner a = b → x ≠ a → partner x ≠ b :=
    fun h hne hx ↦ hne (hp_inj (hx.trans h.symm))
  have hkill_table : ∀ x y : Fin 10, kAt x ≠ kAt y → ∀ t : Fin 10 → Fin 10,
      partner 0 = t 0 → partner 1 = t 1 → partner 2 = t 2 → partner 3 = t 3 → partner 4 = t 4 →
      partner 5 = t 5 → partner 6 = t 6 → partner 7 = t 7 → partner 8 = t 8 → partner 9 = t 9 →
      (∀ z : Fin 10, z ≠ x → z ≠ t x → chordsCross x (t x) z (t z)) →
      (∀ z : Fin 10, z ≠ y → z ≠ t y → chordsCross y (t y) z (t z)) → False := by
    intro x y hne t h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hx hy
    have hpt : ∀ z : Fin 10, partner z = t z := fun z ↦ by
      fin_cases z <;> first
        | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
        | exact h5 | exact h6 | exact h7 | exact h8 | exact h9
    refine hkill x y hne ?_ ?_
    · intro z hz; rw [hpt x, hpt z]
      exact hx z (fun h ↦ hz (by rw [h])) (fun h ↦ hz (by rw [h, ← hpt x, hkAt_partner]))
    · intro z hz; rw [hpt y, hpt z]
      exact hy z (fun h ↦ hz (by rw [h])) (fun h ↦ hz (by rw [h, ← hpt y, hkAt_partner]))
  have hp1_cases : partner 1 = 4 ∨ partner 1 = 6 ∨ partner 1 = 8 := by
    rcases hmem_even (partner 1) (hpar_even 1 (by decide)) with h | h | h | h | h <;> first
      | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h)
      | exact absurd h (hnonadj 1).2 | exact absurd h (hnonadj 1).1
  rcases hp1_cases with hp1 | hp1 | hp1
  · have hp4 : partner 4 = 1 := by rw [← hp1, hinv]
    have hp2 : partner 2 = 7 := by
      rcases hmem_odd (partner 2) (hpar_odd 2 (by decide)) with h | h | h | h | h <;> first
        | exact h | exact absurd h (hne_p hp4 (by decide)) | exact absurd h (hnonadj 2).1
        | exact absurd h (hne_p h05 (by decide))
        | have hp9 : partner 9 = 2 := by rw [← h, hinv]
          rcases hmem_even (partner 7) (hpar_even 7 (by decide)) with z | z | z | z | z <;> first
            | exact absurd z (hnonadj 7).1 | exact absurd z (hnonadj 7).2
            | exact absurd z (hne_p h50 (by decide)) | exact absurd z (hne_p hp9 (by decide))
            | exact absurd z (hne_p hp1 (by decide))
    have hp7 : partner 7 = 2 := by rw [← hp2, hinv]
    have hp3 : partner 3 = 8 := by
      rcases hmem_even (partner 3) (hpar_even 3 (by decide)) with h | h | h | h | h <;> first
        | exact h | exact absurd h (hne_p h50 (by decide)) | exact absurd h (hnonadj 3).2
        | exact absurd h (hnonadj 3).1
        | have hp6 : partner 6 = 3 := by rw [← h, hinv]
          rcases hmem_odd (partner 8) (hpar_odd 8 (by decide)) with z | z | z | z | z <;> first
            | exact absurd z (hnonadj 8).1 | exact absurd z (hnonadj 8).2
            | exact absurd z (hne_p hp4 (by decide)) | exact absurd z (hne_p hp6 (by decide))
            | exact absurd z (hne_p h05 (by decide))
    have hp8 : partner 8 = 3 := by rw [← hp3, hinv]
    have hp6 : partner 6 = 9 := by
      rcases hmem_odd (partner 6) (hpar_odd 6 (by decide)) with h | h | h | h | h <;> first
        | exact h | exact absurd h (hnonadj 6).1 | exact absurd h (hnonadj 6).2
        | exact absurd h (hne_p hp4 (by decide)) | exact absurd h (hne_p hp8 (by decide))
    have hp9 : partner 9 = 6 := by rw [← hp6, hinv]
    exact hkill_table 2 3 (hne_kAt 2 3 (by decide) (by rw [hp3]; decide))
      (fun i : Fin 10 ↦ (#[5, 4, 7, 8, 1, 0, 9, 2, 3, 6] : Array (Fin 10))[i.1]'i.isLt)
      h05 hp1 hp2 hp3 hp4 h50 hp6 hp7 hp8 hp9 (by decide) (by decide)
  · have hp6 : partner 6 = 1 := by rw [← hp1, hinv]
    have hp3 : partner 3 = 8 := by
      rcases hmem_even (partner 3) (hpar_even 3 (by decide)) with h | h | h | h | h <;> first
        | exact h | exact absurd h (hnonadj 3).1 | exact absurd h (hnonadj 3).2
        | exact absurd h (hne_p h50 (by decide)) | exact absurd h (hne_p hp1 (by decide))
    have hp8 : partner 8 = 3 := by rw [← hp3, hinv]
    have hp2_cases : partner 2 = 7 ∨ partner 2 = 9 := by
      rcases hmem_odd (partner 2) (hpar_odd 2 (by decide)) with h | h | h | h | h <;> first
        | exact Or.inl h | exact Or.inr h | exact absurd h (hnonadj 2).1
        | exact absurd h (hnonadj 2).2 | exact absurd h (hne_p h05 (by decide))
    have hp4_cases : partner 4 = 7 ∨ partner 4 = 9 := by
      rcases hmem_odd (partner 4) (hpar_odd 4 (by decide)) with h | h | h | h | h <;> first
        | exact Or.inl h | exact Or.inr h | exact absurd h (hnonadj 4).1
        | exact absurd h (hnonadj 4).2 | exact absurd h (hne_p hp6 (by decide))
    rcases hp2_cases with hp2 | hp2 <;> rcases hp4_cases with hp4 | hp4
    · exact absurd (hp_inj (hp2.trans hp4.symm)) (by decide)
    · have hp7 : partner 7 = 2 := by rw [← hp2, hinv]
      have hp9 : partner 9 = 4 := by rw [← hp4, hinv]
      exact hkill_table 0 1 (hne_kAt 0 1 (by decide) (by rw [hp1]; decide))
        (fun i : Fin 10 ↦ (#[5, 6, 7, 8, 9, 0, 1, 2, 3, 4] : Array (Fin 10))[i.1]'i.isLt)
        h05 hp1 hp2 hp3 hp4 h50 hp6 hp7 hp8 hp9 (by decide) (by decide)
    · have hp9 : partner 9 = 2 := by rw [← hp2, hinv]
      have hp7 : partner 7 = 4 := by rw [← hp4, hinv]
      exact hkill_table 0 1 (hne_kAt 0 1 (by decide) (by rw [hp1]; decide))
        (fun i : Fin 10 ↦ (#[5, 6, 9, 8, 7, 0, 1, 4, 3, 2] : Array (Fin 10))[i.1]'i.isLt)
        h05 hp1 hp2 hp3 hp4 h50 hp6 hp7 hp8 hp9 (by decide) (by decide)
    · exact absurd (hp_inj (hp2.trans hp4.symm)) (by decide)
  · have hp8 : partner 8 = 1 := by rw [← hp1, hinv]
    have hp3 : partner 3 = 6 := by
      rcases hmem_even (partner 3) (hpar_even 3 (by decide)) with h | h | h | h | h <;> first
        | exact h | exact absurd h (hnonadj 3).1 | exact absurd h (hnonadj 3).2
        | exact absurd h (hne_p h50 (by decide)) | exact absurd h (hne_p hp1 (by decide))
    have hp6 : partner 6 = 3 := by rw [← hp3, hinv]
    have hp2_cases : partner 2 = 7 ∨ partner 2 = 9 := by
      rcases hmem_odd (partner 2) (hpar_odd 2 (by decide)) with h | h | h | h | h <;> first
        | exact Or.inl h | exact Or.inr h | exact absurd h (hnonadj 2).1
        | exact absurd h (hnonadj 2).2 | exact absurd h (hne_p h05 (by decide))
    rcases hp2_cases with hp2 | hp2
    · have hp7 : partner 7 = 2 := by rw [← hp2, hinv]
      have hp4 : partner 4 = 9 := by
        rcases hmem_odd (partner 4) (hpar_odd 4 (by decide)) with h | h | h | h | h <;> first
          | exact h | exact absurd h (hnonadj 4).1 | exact absurd h (hnonadj 4).2
          | exact absurd h (hne_p hp8 (by decide)) | exact absurd h (hne_p hp2 (by decide))
      have hp9 : partner 9 = 4 := by rw [← hp4, hinv]
      exact hkill_table 0 4 (hne_kAt 0 4 (by decide) (by rw [hp4]; decide))
        (fun i : Fin 10 ↦ (#[5, 8, 7, 6, 9, 0, 3, 2, 1, 4] : Array (Fin 10))[i.1]'i.isLt)
        h05 hp1 hp2 hp3 hp4 h50 hp6 hp7 hp8 hp9 (by decide) (by decide)
    · exact hnowin 8 1 2 (hne_kAt 1 2 (by decide) (by rw [hp2]; decide))
        (by rw [mem_window5_iff]; decide) (by rw [hp1, mem_window5_iff]; decide)
        (by rw [mem_window5_iff]; decide) (by rw [hp2, mem_window5_iff]; decide)

private lemma cycle10_walk_xor {n : ℕ} (f : Fin 10 → Fin n → Bool) (flipIdx : Fin 10 → Fin n)
    (hstep : ∀ t : Fin 10, ∀ j : Fin n,
      (flipIdx t = j → f (t + 1) j = !(f t j)) ∧
      (flipIdx t ≠ j → f (t + 1) j = f t j))
    (a : Fin 10) (m : ℕ) (j : Fin n) :
    f (a + natToFin10 m) j =
      xor (f a j)
        (decide (Odd #((Finset.range m).filter fun i ↦ flipIdx (a + natToFin10 i) = j))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnext : a + natToFin10 (m + 1) = a + natToFin10 m + 1 := by
      rw [natToFin10_add, natToFin10_one]; abel
    rw [hnext, Finset.range_add_one, Finset.filter_insert]
    by_cases hhit : flipIdx (a + natToFin10 m) = j
    · have hnotmem : m ∉ (Finset.range m).filter fun i ↦ flipIdx (a + natToFin10 i) = j := by
        simp
      rw [(hstep _ j).1 hhit, ih, ite_eq_left_iff.mpr (fun h ↦ (h hhit).elim),
        Finset.card_insert_of_notMem hnotmem, decide_odd_succ]
      cases f a j <;> cases decide (Odd #((Finset.range m).filter
        fun i ↦ flipIdx (a + natToFin10 i) = j)) <;> simp
    · rw [(hstep _ j).2 hhit, ih, ite_eq_right_iff.mpr (fun h ↦ (hhit h).elim)]

private lemma cycle10_even_odd_flip_count_eq {n : ℕ} (f : Fin 10 → Fin n → Bool)
    (flipIdx : Fin 10 → Fin n)
    (hspec : ∀ t : Fin 10, ∀ j : Fin n, flipIdx t ≠ j → f (t + 1) j = f t j)
    (heven : ∀ t : Fin 10, t.1 % 2 = 0 →
      f t (flipIdx t) = false ∧ f (t + 1) (flipIdx t) = true)
    (hodd : ∀ t : Fin 10, t.1 % 2 = 1 →
      f t (flipIdx t) = true ∧ f (t + 1) (flipIdx t) = false)
    (j : Fin n) :
    #(Finset.univ.filter fun t : Fin 10 ↦ t.1 % 2 = 0 ∧ flipIdx t = j) =
      #(Finset.univ.filter fun t : Fin 10 ↦ t.1 % 2 = 1 ∧ flipIdx t = j) := by
  let bitInt : Bool → ℤ := fun b ↦ if b then 1 else 0
  have hsum_shift : (∑ t : Fin 10, bitInt (f (t + 1) j)) = ∑ t : Fin 10, bitInt (f t j) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin 10)) _ _ fun _ ↦ rfl
  have htele : (∑ t : Fin 10, (bitInt (f (t + 1) j) - bitInt (f t j))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_shift, sub_self]
  have hterm : ∀ t : Fin 10,
      (bitInt (f (t + 1) j) - bitInt (f t j)) =
        (if t.1 % 2 = 0 ∧ flipIdx t = j then (1 : ℤ) else 0) -
        (if t.1 % 2 = 1 ∧ flipIdx t = j then (1 : ℤ) else 0) := by
    intro t
    by_cases htj : flipIdx t = j
    · subst htj
      rcases Nat.mod_two_eq_zero_or_one t.1 with hev | hod
      · obtain ⟨h0, h1⟩ := heven t hev
        simp [bitInt, hev, h0, h1]
      · obtain ⟨h0, h1⟩ := hodd t hod
        simp [bitInt, hod, h0, h1]
    · simp [htj, bitInt, hspec t j htj]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_boole, sub_eq_zero] at htele
  exact_mod_cast htele

private lemma cycle10_no_two_chords_in_window5 {n : ℕ}
    {H : SimpleGraph (Fin n → Bool)} {c : ZMod 3}
    (hNoC6m : ∀ v : Fin 6 → Fin n → Bool,
      ¬ (Function.Injective v ∧
        (∀ k : Fin 5, H.Adj (v k.castSucc) (v k.succ) ∧
          (SimpleGraph.hypercubeGraph n).Adj (v k.castSucc) (v k.succ)) ∧
        (SimpleGraph.hypercubeGraph n).Adj (v 5) (v 0)))
    (f : Fin 10 → Fin n → Bool) (hf_inj : Function.Injective f)
    (hf_step : ∀ t : Fin 10, (prefixColorSubgraph H c).Adj (f t) (f (t + 1)))
    (flipIdx : Fin 10 → Fin n)
    (S : Finset (Fin n)) (hS_eq : S = Finset.univ.image flipIdx)
    (e : Fin 5 ≃o S) (flips : Fin 10 → Fin 5)
    (hflips_eq_iff : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ flipIdx t = (e k).1)
    (s₁ s₂ : Fin 5 → Fin 10)
    (hs₁_flips : ∀ k, flips (s₁ k) = k) (hs₂_flips : ∀ k, flips (s₂ k) = k)
    (hs₁_inj : Function.Injective s₁) (hs₂_inj : Function.Injective s₂)
    (hs₁₂_ne : ∀ k₁ k₂, s₁ k₁ ≠ s₂ k₂)
    (hflips_mem : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ t = s₁ k ∨ t = s₂ k)
    (hwalk_xor : ∀ (a : Fin 10) (m : ℕ) (j : Fin n),
      f (a + natToFin10 m) j = xor (f a j)
        (decide (Odd #((Finset.range m).filter fun i ↦ flipIdx (a + natToFin10 i) = j))))
    (a : Fin 10) (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂)
    (hs11 : s₁ k₁ ∈ window5 a) (hs21 : s₂ k₁ ∈ window5 a)
    (hs12 : s₁ k₂ ∈ window5 a) (hs22 : s₂ k₂ ∈ window5 a) : False := by
  have hwin_inj : Set.InjOn (fun i : ℕ ↦ a + natToFin10 i) (Finset.range 5 : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have hv := congrArg Fin.val (add_left_cancel heq)
    rw [natToFin10_val, natToFin10_val] at hv
    omega
  have hwin_card : #(window5 a) = 5 := by
    rw [window5, Finset.card_image_of_injOn hwin_inj, Finset.card_range]
  let four : Finset (Fin 10) := {s₁ k₁, s₂ k₁, s₁ k₂, s₂ k₂}
  have hfour_sub : four ⊆ window5 a := fun x hx ↦ by
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hfour_card : #four = 4 := by
    have h1 : s₁ k₁ ∉ ({s₂ k₁, s₁ k₂, s₂ k₂} : Finset (Fin 10)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> [exact hs₁₂_ne k₁ k₁ h; exact hne (hs₁_inj h); exact hs₁₂_ne k₁ k₂ h]
    have h2 : s₂ k₁ ∉ ({s₁ k₂, s₂ k₂} : Finset (Fin 10)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> [exact hs₁₂_ne k₂ k₁ h.symm; exact hne (hs₂_inj h)]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_pair (hs₁₂_ne k₂ k₂)]
  obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hfour_sub, hwin_card, hfour_card])
  have ht₀_mem : t₀ ∈ window5 a \ four := ht₀ ▸ Finset.mem_singleton_self t₀
  have ht₀_win := (Finset.mem_sdiff.mp ht₀_mem).1
  have ht₀_not4 := (Finset.mem_sdiff.mp ht₀_mem).2
  let k₃ : Fin 5 := flips t₀
  have hk₃_ne1 : k₃ ≠ k₁ := fun h ↦ by
    rcases (hflips_mem t₀ k₁).mp h with rfl | rfl <;> exact ht₀_not4 (by simp [four])
  have hk₃_ne2 : k₃ ≠ k₂ := fun h ↦ by
    rcases (hflips_mem t₀ k₂).mp h with rfl | rfl <;> exact ht₀_not4 (by simp [four])
  have hwin_eq : ∀ t ∈ window5 a,
      t = s₁ k₁ ∨ t = s₂ k₁ ∨ t = s₁ k₂ ∨ t = s₂ k₂ ∨ t = t₀ := fun t ht ↦ by
    by_cases ht4 : t ∈ four
    · simp only [four, Finset.mem_insert, Finset.mem_singleton] at ht4
      rcases ht4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have ht_diff : t ∈ window5 a \ four := Finset.mem_sdiff.mpr ⟨ht, ht4⟩
      rw [ht₀, Finset.mem_singleton] at ht_diff; exact Or.inr (Or.inr (Or.inr (Or.inr ht_diff)))
  have hadj50 : (SimpleGraph.hypercubeGraph n).Adj (f (a + 5)) (f a) := by
    rw [SimpleGraph.hypercubeGraph_adj]; refine ⟨(e k₃).1, ?_, ?_⟩
    · have h5 : (a + 5 : Fin 10) = a + natToFin10 5 := rfl
      rw [h5, hwalk_xor a 5 (e k₃).1]
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := Finset.mem_image.mp ht₀_win; rw [Finset.mem_range] at hi₀_lt
      have hset : ((Finset.range 5).filter fun i ↦ flipIdx (a + natToFin10 i) = (e k₃).1) =
          {i₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨hi, hfl⟩ ↦ ?_, fun h ↦ h ▸ ⟨hi₀_lt, hi₀_eq ▸ (hflips_eq_iff t₀ k₃).mp rfl⟩⟩
        have hflk := (hflips_eq_iff (a + natToFin10 i) k₃).mpr hfl
        rcases hwin_eq _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩) with
          h | h | h | h | h
        · exfalso; apply hk₃_ne1; rw [← hflk, h, hs₁_flips]
        · exfalso; apply hk₃_ne1; rw [← hflk, h, hs₂_flips]
        · exfalso; apply hk₃_ne2; rw [← hflk, h, hs₁_flips]
        · exfalso; apply hk₃_ne2; rw [← hflk, h, hs₂_flips]
        · exact hwin_inj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₀_lt)) (h.trans hi₀_eq.symm)
      rw [hset, Finset.card_singleton]; simp
    · intro j hj
      have h5 : (a + 5 : Fin 10) = a + natToFin10 5 := rfl
      rw [h5, hwalk_xor a 5 j]
      by_cases hjS : j ∈ S
      · obtain ⟨k, hk⟩ := e.surjective ⟨j, hjS⟩
        have hjk : j = (e k).1 := congrArg Subtype.val hk.symm
        have hkne : k ≠ k₃ := fun h ↦ hj (hjk.trans (congrArg (fun x ↦ (e x).1) h))
        have hfl_iff : ∀ i ∈ Finset.range 5, flipIdx (a + natToFin10 i) = j ↔
            a + natToFin10 i = s₁ k ∨ a + natToFin10 i = s₂ k := fun i _ ↦ by
          rw [hjk, ← hflips_eq_iff, hflips_mem]
        have heven_cnt : Even #((Finset.range 5).filter fun i ↦
            flipIdx (a + natToFin10 i) = j) := by
          by_cases hk12 : k = k₁ ∨ k = k₂
          · have hmap_eq : ((Finset.range 5).filter fun i ↦
                flipIdx (a + natToFin10 i) = j).image (fun i ↦ a + natToFin10 i) =
                  {s₁ k, s₂ k} := by
              ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range,
                Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun ⟨i, ⟨hi, hfl⟩, hie⟩ ↦ hie ▸ (hfl_iff i (Finset.mem_range.mpr hi)).mp hfl,
                ?_⟩
              have hsw : s₁ k ∈ window5 a ∧ s₂ k ∈ window5 a := by
                rcases hk12 with rfl | rfl <;> [exact ⟨hs11, hs21⟩; exact ⟨hs12, hs22⟩]
              rintro (rfl | rfl)
              · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hsw.1
                exact ⟨i, ⟨Finset.mem_range.mp hi, (hfl_iff i hi).mpr (Or.inl he)⟩, he⟩
              · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hsw.2
                exact ⟨i, ⟨Finset.mem_range.mp hi, (hfl_iff i hi).mpr (Or.inr he)⟩, he⟩
            rw [← Finset.card_image_of_injOn (hwin_inj.mono fun i hi ↦
              Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1), hmap_eq,
              Finset.card_pair (hs₁₂_ne k k)]
            exact ⟨1, rfl⟩
          · push Not at hk12
            have hempty : ((Finset.range 5).filter fun i ↦
                flipIdx (a + natToFin10 i) = j) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro i hi; rw [Finset.mem_filter] at hi
              have hk_eq : flips (a + natToFin10 i) = k := by
                rcases (hfl_iff i hi.1).mp hi.2 with he | he <;>
                  [rw [he, hs₁_flips]; rw [he, hs₂_flips]]
              rcases hwin_eq _ (Finset.mem_image.mpr ⟨i, hi.1, rfl⟩) with h | h | h | h | h
              · exact hk12.1 (hk_eq.symm.trans (h ▸ hs₁_flips k₁))
              · exact hk12.1 (hk_eq.symm.trans (h ▸ hs₂_flips k₁))
              · exact hk12.2 (hk_eq.symm.trans (h ▸ hs₁_flips k₂))
              · exact hk12.2 (hk_eq.symm.trans (h ▸ hs₂_flips k₂))
              · exact hkne (hk_eq.symm.trans (h ▸ rfl))
            rw [hempty, Finset.card_empty]; exact ⟨0, rfl⟩
        simp [Nat.not_odd_iff_even.mpr heven_cnt]
      · have hzero : #((Finset.range 5).filter fun i ↦ flipIdx (a + natToFin10 i) = j) = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi
          exact hjS (hS_eq ▸ (Finset.mem_filter.mp hi).2 ▸
            Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [hzero]; simp
  let v : Fin 6 → Fin n → Bool := fun m ↦ f (a + natToFin10 m.1)
  refine hNoC6m v ⟨fun m₁ m₂ heq ↦ ?_, fun m ↦ ?_, ?_⟩
  · have hv := congrArg Fin.val (add_left_cancel (hf_inj heq))
    rw [natToFin10_val, natToFin10_val] at hv; have hm1 := m₁.isLt; have hm2 := m₂.isLt
    exact Fin.ext (by omega)
  · have hm_succ : v m.succ = f (a + natToFin10 m.1 + 1) := by
      dsimp [v]; rw [natToFin10_add, natToFin10_one]; abel_nf
    rw [hm_succ]; dsimp [v]; have hadj := hf_step (a + natToFin10 m.1)
    exact ⟨prefixColorSubgraph_le H c hadj, prefixColorSubgraph_le_hypercubeGraph H c hadj⟩
  · dsimp [v]; rw [add_zero]; exact (show natToFin10 5 = 5 from rfl) ▸ hadj50

private lemma cycle10_arc_xor_chordsCross {n : ℕ}
    (f : Fin 10 → Fin n → Bool) (flipIdx : Fin 10 → Fin n)
    (S : Finset (Fin n)) (e : Fin 5 ≃o S) (flips : Fin 10 → Fin 5)
    (hflips_eq_iff : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ flipIdx t = (e k).1)
    (s₁ s₂ : Fin 5 → Fin 10) (hs₁₂_ne : ∀ k₁ k₂, s₁ k₁ ≠ s₂ k₂)
    (hflips_mem : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ t = s₁ k ∨ t = s₂ k)
    (hwalk_xor : ∀ (a : Fin 10) (m : ℕ) (j : Fin n),
      f (a + natToFin10 m) j = xor (f a j)
        (decide (Odd #((Finset.range m).filter fun i ↦ flipIdx (a + natToFin10 i) = j))))
    (k m : Fin 5) :
    f (s₁ k + 1) (e m).1 ≠ f (s₂ k) (e m).1 ↔ chordsCross (s₁ k) (s₂ k) (s₁ m) (s₂ m) := by
  let d : ℕ := (s₂ k - (s₁ k + 1)).1
  have hs₂_eq : (s₁ k + 1) + natToFin10 d = s₂ k := by
    dsimp [d]; rw [natToFin10_self, add_sub_cancel]
  have hwalk := hwalk_xor (s₁ k + 1) d (e m).1
  rw [hs₂_eq] at hwalk
  have hxor_ne : (f (s₁ k + 1) (e m).1 ≠ f (s₂ k) (e m).1) ↔
      Odd #((Finset.range d).filter fun i ↦ flipIdx (s₁ k + 1 + natToFin10 i) = (e m).1) := by
    by_cases hodd :
        Odd #((Finset.range d).filter fun i ↦ flipIdx (s₁ k + 1 + natToFin10 i) = (e m).1) <;>
      cases hval : f (s₁ k + 1) (e m).1 <;> simp [hwalk, hodd, hval]
  rw [hxor_ne]
  let arcSet : Finset (Fin 10) := Finset.univ.filter (inOpenArc (s₁ k) (s₂ k))
  have hd1 : d + 1 = (s₂ k - s₁ k).1 := by
    have hsub : s₂ k - (s₁ k + 1) = (s₂ k - s₁ k) - 1 := by abel
    have hpos : 0 < (s₂ k - s₁ k).1 := Fin.pos_of_ne_zero (sub_ne_zero.mpr (hs₁₂_ne k k).symm)
    have hlt : (s₂ k - s₁ k).1 < 10 := (s₂ k - s₁ k).isLt
    dsimp [d]; rw [hsub, fin10_val_sub]; simp only [Fin.val_one]; split_ifs <;> omega
  have hinj_arc : Set.InjOn (fun i : ℕ ↦ s₁ k + 1 + natToFin10 i) (Finset.range d : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have hv := congrArg Fin.val (add_left_cancel heq)
    rw [natToFin10_val, natToFin10_val] at hv
    have hlt10 : (s₂ k - s₁ k).1 < 10 := (s₂ k - s₁ k).isLt
    omega
  have himg_arc : ((Finset.range d).filter fun i ↦
      flipIdx (s₁ k + 1 + natToFin10 i) = (e m).1).image (fun i ↦ s₁ k + 1 + natToFin10 i) =
        arcSet.filter fun t ↦ t = s₁ m ∨ t = s₂ m := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      true_and, arcSet, inOpenArc]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, ⟨hi, hfl⟩, rfl⟩
      have hstep1 : s₁ k + 1 + natToFin10 i - s₁ k = natToFin10 (i + 1) := by
        rw [natToFin10_add, natToFin10_one]; abel
      have hlt10 : i + 1 < 10 := by have := (s₂ k - s₁ k).isLt; omega
      have hval_sub : (s₁ k + 1 + natToFin10 i - s₁ k).1 = i + 1 := by
        rw [hstep1, natToFin10_val, Nat.mod_eq_of_lt hlt10]
      refine ⟨⟨?_, ?_, by rw [hval_sub]; omega⟩, (hflips_mem _ m).mp ((hflips_eq_iff _ m).mpr hfl)⟩
      · intro h; have hv := congrArg (fun x : Fin 10 ↦ (x - s₁ k).1) h
        rw [hval_sub, sub_self, Fin.val_zero] at hv; omega
      · intro h; have hv := congrArg (fun x : Fin 10 ↦ (x - s₁ k).1) h
        rw [hval_sub] at hv; omega
    · rintro ⟨⟨ht1, _, htlt⟩, htm⟩
      have hpos : 0 < (t - s₁ k).1 := Fin.pos_of_ne_zero (sub_ne_zero.mpr ht1)
      have hteq : s₁ k + 1 + natToFin10 ((t - s₁ k).1 - 1) = t := by
        have hadd1 : (1 : Fin 10) + natToFin10 ((t - s₁ k).1 - 1) = t - s₁ k := by
          apply Fin.ext
          have h10 := (t - s₁ k).isLt
          rw [Fin.val_add, Fin.val_one, natToFin10_val, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        calc s₁ k + 1 + natToFin10 ((t - s₁ k).1 - 1)
            = s₁ k + (1 + natToFin10 ((t - s₁ k).1 - 1)) := by abel
          _ = s₁ k + (t - s₁ k) := by rw [hadd1]
          _ = t := add_sub_cancel (s₁ k) t
      refine ⟨(t - s₁ k).1 - 1, ⟨by omega, ?_⟩, hteq⟩
      rw [hteq, ← hflips_eq_iff, hflips_mem]; exact htm
  rw [← Finset.card_image_of_injOn (hinj_arc.mono fun i hi ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mp hi).1), himg_arc]
  by_cases h1 : inOpenArc (s₁ k) (s₂ k) (s₁ m) <;> by_cases h2 : inOpenArc (s₁ k) (s₂ k) (s₂ m)
  · rw [show arcSet.filter (fun t ↦ t = s₁ m ∨ t = s₂ m) = {s₁ m, s₂ m} from by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, arcSet]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩,
      Finset.card_pair (hs₁₂_ne m m)]; simp [chordsCross, h1, h2]
  · rw [show arcSet.filter (fun t ↦ t = s₁ m ∨ t = s₂ m) = {s₁ m} from by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, arcSet]
        exact ⟨fun ⟨ht, h⟩ ↦ by rcases h with rfl | rfl <;> [rfl; exact absurd ht h2],
          fun h ↦ ⟨h ▸ h1, Or.inl h⟩⟩,
      Finset.card_singleton]; simp [chordsCross, h1, h2]
  · rw [show arcSet.filter (fun t ↦ t = s₁ m ∨ t = s₂ m) = {s₂ m} from by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, arcSet]
        exact ⟨fun ⟨ht, h⟩ ↦ by rcases h with rfl | rfl <;> [exact absurd ht h1; rfl],
          fun h ↦ ⟨h ▸ h2, Or.inr h⟩⟩,
      Finset.card_singleton]; simp [chordsCross, h1, h2]
  · rw [show arcSet.filter (fun t ↦ t = s₁ m ∨ t = s₂ m) = ∅ from by
        rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
        simp only [Finset.mem_filter, arcSet] at ht
        rcases ht.2 with rfl | rfl <;> [exact h1 ht.1.2; exact h2 ht.1.2],
      Finset.card_empty]; simp [chordsCross, h1, h2]

private lemma cycle10_prefix_mod3_constraints {n r : ℕ} {c : ZMod 3}
    (f : Fin 10 → Fin n → Bool)
    (hf_wt : ∀ t : Fin 10, (t.1 % 2 = 0 → bitWeight (f t) = r - 1) ∧
      (t.1 % 2 = 1 → bitWeight (f t) = r))
    (flipIdx : Fin 10 → Fin n)
    (hflip_spec : ∀ t : Fin 10, f t (flipIdx t) ≠ f (t + 1) (flipIdx t) ∧
      (∀ j, j ≠ flipIdx t → f t j = f (t + 1) j) ∧
      (prefixBitWeight (f t) (flipIdx t) : ZMod 3) = c)
    (hflip_step : ∀ t : Fin 10, ∀ j : Fin n,
      (flipIdx t = j → f (t + 1) j = !(f t j)) ∧
      (flipIdx t ≠ j → f (t + 1) j = f t j))
    (hflip_even : ∀ t : Fin 10, t.1 % 2 = 0 →
      f t (flipIdx t) = false ∧ f (t + 1) (flipIdx t) = true)
    (hflip_odd : ∀ t : Fin 10, t.1 % 2 = 1 →
      f t (flipIdx t) = true ∧ f (t + 1) (flipIdx t) = false)
    (hwalk_xor : ∀ (a : Fin 10) (m : ℕ) (j : Fin n),
      f (a + natToFin10 m) j = xor (f a j)
        (decide (Odd #((Finset.range m).filter fun i ↦ flipIdx (a + natToFin10 i) = j))))
    (S : Finset (Fin n)) (hf_offS : ∀ t : Fin 10, ∀ j : Fin n, j ∉ S → f t j = f 0 j)
    (e : Fin 5 ≃o S) (flips : Fin 10 → Fin 5)
    (hflips_eq_iff : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ flipIdx t = (e k).1)
    (s₁ s₂ : Fin 5 → Fin 10)
    (hs₁_even : ∀ k, (s₁ k).1 % 2 = 0) (hs₂_odd : ∀ k, (s₂ k).1 % 2 = 1)
    (hs₁_flips : ∀ k, flips (s₁ k) = k) (hs₂_flips : ∀ k, flips (s₂ k) = k)
    (hs₁_inj : Function.Injective s₁) (hs₂_inj : Function.Injective s₂)
    (hs₁₂_ne : ∀ k₁ k₂, s₁ k₁ ≠ s₂ k₂)
    (hflips_mem : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ t = s₁ k ∨ t = s₂ k) :
    ¬ chordsCross (s₁ 0) (s₂ 0) (s₁ 1) (s₂ 1) ∧
    ¬ chordsCross (s₁ 3) (s₂ 3) (s₁ 4) (s₂ 4) ∧
    (chordsCross (s₁ 2) (s₂ 2) (s₁ 0) (s₂ 0) ↔
      chordsCross (s₁ 2) (s₂ 2) (s₁ 1) (s₂ 1)) := by
  let cross (k m : Fin 5) : Prop := chordsCross (s₁ k) (s₂ k) (s₁ m) (s₂ m)
  have hcross_symm : ∀ a b : Fin 5, cross a b → cross b a := fun a b hab ↦ by
    by_cases heq : a = b
    · subst heq; simp [cross, chordsCross, inOpenArc] at hab
    · exact (chordsCross_symm (hs₁₂_ne a a) (hs₁₂_ne b b) (fun h ↦ heq (hs₁_inj h))
        (hs₁₂_ne a b) (hs₁₂_ne b a).symm (fun h ↦ heq (hs₂_inj h))).mp hab
  have h_arc_xor : ∀ k m : Fin 5, k ≠ m →
      (f (s₁ k + 1) (e m).1 ≠ f (s₂ k) (e m).1 ↔ cross k m) := fun k m _ ↦
    cycle10_arc_xor_chordsCross f flipIdx S e flips hflips_eq_iff s₁ s₂ hs₁₂_ne hflips_mem
      hwalk_xor k m
  let prefixS (t : Fin 10) (k : Fin 5) : ℕ :=
    #((Finset.univ : Finset (Fin 5)).filter fun m ↦ m < k ∧ f t (e m).1 = true)
  let suffixS (t : Fin 10) (k : Fin 5) : ℕ :=
    #((Finset.univ : Finset (Fin 5)).filter fun m ↦ k < m ∧ f t (e m).1 = true)
  have hprefix_mod3 : ∀ k : Fin 5,
      (prefixS (s₁ k + 1) k : ZMod 3) = (prefixS (s₂ k) k : ZMod 3) := by
    intro k
    let offPref : ℕ := #(Finset.univ.filter fun j : Fin n ↦ j ∉ S ∧ j < (e k).1 ∧ f 0 j = true)
    have hcard_pref : ∀ t : Fin 10,
        #(S.filter fun j ↦ j < (e k).1 ∧ f t j = true) = prefixS t k := fun t ↦
      Finset.card_bij (fun j hj ↦ e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩)
        (fun j hj ↦ by
          have hf := Finset.mem_filter.mp hj
          have hje : (e (e.symm ⟨j, hf.1⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            e.lt_iff_lt.mp (show (e _).1 < (e k).1 by rw [hje]; exact hf.2.1),
            by rw [hje]; exact hf.2.2⟩)
        (fun _ _ _ _ h ↦ by simpa using congrArg (fun x ↦ (e x).1) h)
        (fun m hm ↦ ⟨(e m).1, Finset.mem_filter.mpr
          ⟨(e m).2, e.strictMono (Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hm).2.2⟩,
          e.symm_apply_apply m⟩)
    have hsplit : ∀ t : Fin 10, prefixBitWeight (f t) (e k).1 = prefixS t k + offPref := fun t ↦ by
      rw [prefixBitWeight_def, ← hcard_pref t]
      exact card_filter_split_finset S (fun j ↦ j < (e k).1 ∧ f t j = true)
        (fun j ↦ j < (e k).1 ∧ f 0 j = true) (fun j hj ↦ by rw [hf_offS t j hj])
    have hpref_step : prefixBitWeight (f (s₁ k + 1)) (e k).1 =
        prefixBitWeight (f (s₁ k)) (e k).1 :=
      prefixBitWeight_eq_of_eq_lt fun j hj ↦ (hflip_step (s₁ k) j).2
        (by rw [(hflips_eq_iff (s₁ k) k).mp (hs₁_flips k)]; exact ne_of_gt hj)
    have hc1 : (prefixBitWeight (f (s₁ k)) (e k).1 : ZMod 3) = c := by
      rw [← (hflips_eq_iff (s₁ k) k).mp (hs₁_flips k)]; exact (hflip_spec (s₁ k)).2.2
    have hc2 : (prefixBitWeight (f (s₂ k)) (e k).1 : ZMod 3) = c := by
      rw [← (hflips_eq_iff (s₂ k) k).mp (hs₂_flips k)]; exact (hflip_spec (s₂ k)).2.2
    have hmod_eq : (prefixBitWeight (f (s₁ k + 1)) (e k).1 : ZMod 3) =
        (prefixBitWeight (f (s₂ k)) (e k).1 : ZMod 3) := by rw [hpref_step, hc1, hc2]
    rw [hsplit (s₁ k + 1), hsplit (s₂ k)] at hmod_eq
    push_cast at hmod_eq
    exact add_right_cancel hmod_eq
  have hsuff_mod3 : ∀ k : Fin 5,
      (suffixS (s₁ k + 1) k : ZMod 3) = (suffixS (s₂ k) k : ZMod 3) := by
    intro k
    let offWeight : ℕ := #(Finset.univ.filter fun j : Fin n ↦ j ∉ S ∧ f 0 j = true)
    have hbw_split : ∀ t : Fin 10,
        bitWeight (f t) = #(S.filter fun j ↦ f t j = true) + offWeight := fun t ↦ by
      rw [bitWeight_def]
      exact card_filter_split_finset S (fun j ↦ f t j = true) (fun j ↦ f 0 j = true)
        (fun j hj ↦ by rw [hf_offS t j hj])
    have hs1_odd : (s₁ k + 1).1 % 2 = 1 := by rw [fin10_add_one_parity, hs₁_even k]
    have hwt_eq : #(S.filter fun j ↦ f (s₁ k + 1) j = true) =
        #(S.filter fun j ↦ f (s₂ k) j = true) := by
      have h1 := hbw_split (s₁ k + 1); have h2 := hbw_split (s₂ k)
      rw [(hf_wt (s₁ k + 1)).2 hs1_odd] at h1; rw [(hf_wt (s₂ k)).2 (hs₂_odd k)] at h2; omega
    have hsupp_split : ∀ t : Fin 10, f t (e k).1 = true →
        #(S.filter fun j ↦ f t j = true) = prefixS t k + 1 + suffixS t k := fun t htk ↦ by
      let suppFin : Finset (Fin 5) :=
        (Finset.univ : Finset (Fin 5)).filter fun m ↦ f t (e m).1 = true
      have hcard_eq : #(S.filter fun j ↦ f t j = true) = #suppFin :=
        Finset.card_bij (fun j hj ↦ e.symm ⟨j, (Finset.mem_filter.mp hj).1⟩)
          (fun j hj ↦ by
            have hf := Finset.mem_filter.mp hj
            have hje : (e (e.symm ⟨j, hf.1⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hje]; exact hf.2⟩)
          (fun _ _ _ _ h ↦ by simpa using congrArg (fun x ↦ (e x).1) h)
          (fun m hm ↦ ⟨(e m).1, Finset.mem_filter.mpr ⟨(e m).2, (Finset.mem_filter.mp hm).2⟩,
            e.symm_apply_apply m⟩)
      have hsplit1 := Finset.card_filter_add_card_filter_not (s := suppFin) (· < k)
      have hleft : suppFin.filter (· < k) =
          (Finset.univ.filter fun m ↦ m < k ∧ f t (e m).1 = true) := by
        ext m; simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
      have hsplit2 := Finset.card_filter_add_card_filter_not
        (s := suppFin.filter (fun m ↦ ¬ m < k)) (· = k)
      have hmid : (suppFin.filter (fun m ↦ ¬ m < k)).filter (· = k) = {k} := by
        ext m; simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, not_lt]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h ▸ htk, h ▸ le_rfl⟩, h⟩⟩
      have hright : (suppFin.filter (fun m ↦ ¬ m < k)).filter (· ≠ k) =
          (Finset.univ.filter fun m ↦ k < m ∧ f t (e m).1 = true) := by
        ext m; simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hm, hnl⟩, hne⟩ ↦ ⟨lt_of_le_of_ne (not_lt.mp hnl) hne.symm, hm⟩,
          fun ⟨hgt, hm⟩ ↦ ⟨⟨hm, not_lt_of_gt hgt⟩, ne_of_gt hgt⟩⟩
      rw [hleft] at hsplit1; rw [hmid, Finset.card_singleton, hright] at hsplit2
      change #(S.filter fun j ↦ f t j = true) =
        #(Finset.univ.filter _) + 1 + #(Finset.univ.filter _)
      omega
    have hk1 : f (s₁ k + 1) (e k).1 = true := by
      rw [← (hflips_eq_iff (s₁ k) k).mp (hs₁_flips k)]; exact (hflip_even (s₁ k) (hs₁_even k)).2
    have hk2 : f (s₂ k) (e k).1 = true := by
      rw [← (hflips_eq_iff (s₂ k) k).mp (hs₂_flips k)]; exact (hflip_odd (s₂ k) (hs₂_odd k)).1
    rw [hsupp_split (s₁ k + 1) hk1, hsupp_split (s₂ k) hk2] at hwt_eq
    have hsum := congrArg (Nat.cast (R := ZMod 3)) (by omega :
      prefixS (s₁ k + 1) k + suffixS (s₁ k + 1) k = prefixS (s₂ k) k + suffixS (s₂ k) k)
    push_cast at hsum; rw [hprefix_mod3 k] at hsum; exact add_left_cancel hsum
  have hp1_val : ∀ t : Fin 10, prefixS t 1 = if f t (e 0).1 = true then 1 else 0 := fun t ↦ by
    dsimp [prefixS]; rw [Finset.card_filter, Fin.sum_univ_five]; simp
  have hs3_val : ∀ t : Fin 10, suffixS t 3 = if f t (e 4).1 = true then 1 else 0 := fun t ↦ by
    dsimp [suffixS]; rw [Finset.card_filter, Fin.sum_univ_five]; simp
  have hp2_val : ∀ t : Fin 10, prefixS t 2 =
      (if f t (e 0).1 = true then 1 else 0) + (if f t (e 1).1 = true then 1 else 0) := fun t ↦ by
    dsimp [prefixS]; rw [Finset.card_filter, Fin.sum_univ_five]; simp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have hne := (h_arc_xor 1 0 (by decide)).mpr (hcross_symm 0 1 h)
    have hm := hprefix_mod3 1
    rw [hp1_val (s₁ 1 + 1), hp1_val (s₂ 1)] at hm
    cases hb1 : f (s₁ 1 + 1) (e 0).1 <;> cases hb2 : f (s₂ 1) (e 0).1 <;> simp_all
  · have hne := (h_arc_xor 3 4 (by decide)).mpr h
    have hm := hsuff_mod3 3
    rw [hs3_val (s₁ 3 + 1), hs3_val (s₂ 3)] at hm
    cases hb1 : f (s₁ 3 + 1) (e 4).1 <;> cases hb2 : f (s₂ 3) (e 4).1 <;> simp_all
  · have hm := hprefix_mod3 2
    rw [hp2_val (s₁ 2 + 1), hp2_val (s₂ 2)] at hm
    change cross 2 0 ↔ cross 2 1
    rw [← h_arc_xor 2 0 (by decide), ← h_arc_xor 2 1 (by decide)]
    cases hb01 : f (s₁ 2 + 1) (e 0).1 <;> cases hb02 : f (s₂ 2) (e 0).1 <;>
      cases hb11 : f (s₁ 2 + 1) (e 1).1 <;> cases hb12 : f (s₂ 2) (e 1).1 <;>
      simp_all only [ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
        not_true_eq_false, iff_false, iff_true] <;>
      revert hm <;> decide

private lemma cycle10_crossing_contradiction {n : ℕ}
    {H : SimpleGraph (Fin n → Bool)} {c : ZMod 3}
    (hNoC6m : ∀ v : Fin 6 → Fin n → Bool,
      ¬ (Function.Injective v ∧
        (∀ k : Fin 5, H.Adj (v k.castSucc) (v k.succ) ∧
          (SimpleGraph.hypercubeGraph n).Adj (v k.castSucc) (v k.succ)) ∧
        (SimpleGraph.hypercubeGraph n).Adj (v 5) (v 0)))
    (f : Fin 10 → Fin n → Bool) (hf_inj : Function.Injective f)
    (hf_step : ∀ t : Fin 10, (prefixColorSubgraph H c).Adj (f t) (f (t + 1)))
    (flipIdx : Fin 10 → Fin n) (S : Finset (Fin n)) (hS_eq : S = Finset.univ.image flipIdx)
    (e : Fin 5 ≃o S) (flips : Fin 10 → Fin 5)
    (hflips_eq_iff : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ flipIdx t = (e k).1)
    (s₁ s₂ : Fin 5 → Fin 10)
    (hs₁_even : ∀ k, (s₁ k).1 % 2 = 0) (hs₂_odd : ∀ k, (s₂ k).1 % 2 = 1)
    (hs₁_flips : ∀ k, flips (s₁ k) = k) (hs₂_flips : ∀ k, flips (s₂ k) = k)
    (hs₁_inj : Function.Injective s₁) (hs₂_inj : Function.Injective s₂)
    (hs₁₂_ne : ∀ k₁ k₂, s₁ k₁ ≠ s₂ k₂)
    (hflips_mem : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ t = s₁ k ∨ t = s₂ k)
    (hflips_adj_ne : ∀ t : Fin 10, flips t ≠ flips (t + 1))
    (hwalk_xor : ∀ (a : Fin 10) (m : ℕ) (j : Fin n),
      f (a + natToFin10 m) j = xor (f a j)
        (decide (Odd #((Finset.range m).filter fun i ↦ flipIdx (a + natToFin10 i) = j))))
    (h01 : ¬ chordsCross (s₁ 0) (s₂ 0) (s₁ 1) (s₂ 1))
    (h34 : ¬ chordsCross (s₁ 3) (s₂ 3) (s₁ 4) (s₂ 4))
    (h2 : chordsCross (s₁ 2) (s₂ 2) (s₁ 0) (s₂ 0) ↔
      chordsCross (s₁ 2) (s₂ 2) (s₁ 1) (s₂ 1)) : False := by
  have hnonadj_s : ∀ k : Fin 5, s₁ k ≠ s₂ k + 1 ∧ s₂ k ≠ s₁ k + 1 := fun k ↦
    ⟨fun h ↦ hflips_adj_ne (s₂ k) (by rw [← h, hs₁_flips, hs₂_flips]),
     fun h ↦ hflips_adj_ne (s₁ k) (by rw [← h, hs₁_flips, hs₂_flips])⟩
  have hnowin_s := cycle10_no_two_chords_in_window5 hNoC6m f hf_inj hf_step flipIdx
    S hS_eq e flips hflips_eq_iff s₁ s₂ hs₁_flips hs₂_flips hs₁_inj hs₂_inj hs₁₂_ne
    hflips_mem hwalk_xor
  let cross (k m : Fin 5) : Prop := chordsCross (s₁ k) (s₂ k) (s₁ m) (s₂ m)
  have hcross_symm : ∀ a b : Fin 5, cross a b → cross b a := fun a b hab ↦ by
    by_cases heq : a = b
    · subst heq; simp [cross, chordsCross, inOpenArc] at hab
    · exact (chordsCross_symm (hs₁₂_ne a a) (hs₁₂_ne b b) (fun h ↦ heq (hs₁_inj h))
        (hs₁₂_ne a b) (hs₁₂_ne b a).symm (fun h ↦ heq (hs₂_inj h))).mp hab
  have hspan : ∀ k : Fin 5, (s₂ k - s₁ k).1 = 3 ∨ (s₂ k - s₁ k).1 = 5 ∨ (s₂ k - s₁ k).1 = 7 := by
    intro k
    have hpar : (s₂ k - s₁ k).1 % 2 = 1 := by
      have hne := (fin10_sub_parity (s₂ k) (s₁ k)).not.mpr (by rw [hs₂_odd k, hs₁_even k]; decide)
      omega
    have hne1 : (s₂ k - s₁ k).1 ≠ 1 := fun h ↦
      (hnonadj_s k).2 (eq_add_of_sub_eq' (Fin.ext h))
    have hne9 : (s₂ k - s₁ k).1 ≠ 9 := fun h ↦ by
      have hsub : s₁ k - s₂ k = 1 := by
        apply Fin.ext; rw [fin10_val_sub]
        have h2 := fin10_val_sub (s₂ k) (s₁ k); split_ifs at h2 ⊢ <;> omega
      exact (hnonadj_s k).1 (eq_add_of_sub_eq' hsub)
    have hlt := (s₂ k - s₁ k).isLt
    omega
  let u (k : Fin 5) : Fin 10 := if (s₂ k - s₁ k).1 = 7 then s₂ k else s₁ k
  let v (k : Fin 5) : Fin 10 := if (s₂ k - s₁ k).1 = 7 then s₁ k else s₂ k
  have huv_dist : ∀ k, (v k - u k).1 = 3 ∨ (v k - u k).1 = 5 := fun k ↦ by
    dsimp [u, v]
    rcases hspan k with h | h | h <;> simp only [h, ↓reduceIte]
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
    · left; rw [fin10_val_sub]; have h2 := fin10_val_sub (s₂ k) (s₁ k); rw [h] at h2
      split_ifs at h2 ⊢ <;> omega
  by_cases hall3 : ∀ k : Fin 5, (v k - u k).1 = 3
  · have hv_eq : ∀ k, v k = u k + 3 := fun k ↦ eq_add_of_sub_eq' (Fin.ext (hall3 k))
    have hu_inj : Function.Injective u := fun k₁ k₂ h ↦ by
      have hk : ∀ k, flips (u k) = k := fun k ↦ by
        dsimp [u]; split_ifs <;> [exact hs₂_flips k; exact hs₁_flips k]
      simpa [hk] using congrArg flips h
    have hno_next : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → u k₂ ≠ u k₁ + 1 := by
      intro k₁ k₂ hne heq
      have hwin_pair : ∀ k : Fin 5, ∀ w : Fin 10, u k ∈ window5 w → v k ∈ window5 w →
          s₁ k ∈ window5 w ∧ s₂ k ∈ window5 w := fun k w hu hv ↦ by
        dsimp [u, v] at hu hv
        by_cases h7 : (s₂ k - s₁ k).1 = 7
        · simp only [h7, ↓reduceIte] at hu hv; exact ⟨hv, hu⟩
        · simp only [h7, ↓reduceIte] at hu hv; exact ⟨hu, hv⟩
      have h1 := hwin_pair k₁ (u k₁) (by rw [mem_window5_iff, sub_self]; decide)
        (by rw [hv_eq k₁, mem_window5_iff, add_sub_cancel_left]; decide)
      have h2' := hwin_pair k₂ (u k₁) (by rw [heq, mem_window5_iff, add_sub_cancel_left]; decide)
        (by rw [hv_eq k₂, heq, mem_window5_iff, add_assoc, add_sub_cancel_left]; decide)
      exact hnowin_s (u k₁) k₁ k₂ hne h1.1 h1.2 h2'.1 h2'.2
    have hcross_uv : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ →
        (chordsCross (u k₁) (u k₁ + 3) (u k₂) (u k₂ + 3) ↔ cross k₁ k₂) := by
      intro k₁ k₂ hne; rw [← hv_eq k₁, ← hv_eq k₂]
      have hswap_l : ∀ k m : Fin 5, k ≠ m →
          (chordsCross (u k) (v k) (s₁ m) (s₂ m) ↔ cross k m) := fun k m hkm ↦ by
        dsimp [u, v, cross]; split_ifs
        · exact chordsCross_swap_left (hs₁₂_ne k k) (fun h ↦ hkm (hs₁_inj h).symm)
            (hs₁₂_ne m k) (hs₁₂_ne k m).symm (fun h ↦ hkm (hs₂_inj h).symm)
        · rfl
      have hswap_r : ∀ a m : Fin 5,
          (chordsCross (u a) (v a) (u m) (v m) ↔ chordsCross (u a) (v a) (s₁ m) (s₂ m)) :=
        fun a m ↦ by dsimp [u, v]; split_ifs <;> first | exact chordsCross_swap_right _ _ _ _ | rfl
      exact (hswap_r k₁ k₂).trans (hswap_l k₁ k₂ hne)
    exact fin5_all_dist3_contradiction hu_inj hno_next
      ((hcross_uv 0 1 (by decide)).not.mpr h01)
      ((hcross_uv 3 4 (by decide)).not.mpr h34)
      ((hcross_uv 2 0 (by decide)).trans (h2.trans (hcross_uv 2 1 (by decide)).symm))
  · push Not at hall3
    obtain ⟨k₀, hk₀⟩ := hall3
    have hdist5 : (v k₀ - u k₀).1 = 5 := (huv_dist k₀).resolve_left hk₀
    let partner0 (t : Fin 10) : Fin 10 := if t.1 % 2 = 0 then s₂ (flips t) else s₁ (flips t)
    let partner (x : Fin 10) : Fin 10 := partner0 (x + u k₀) - u k₀
    let kAt (x : Fin 10) : Fin 5 := flips (x + u k₀)
    have hinv0 : ∀ t, partner0 (partner0 t) = t := by
      intro t; dsimp [partner0]
      rcases Nat.mod_two_eq_zero_or_one t.1 with hev | hod
      · simp only [hev, ↓reduceIte, hs₂_odd, hs₂_flips]
        have hne1 : (1 : ℕ) ≠ 0 := by decide
        simp only [hne1, ↓reduceIte]
        rcases (hflips_mem t (flips t)).mp rfl with h | h
        · exact h.symm
        · have := congrArg (fun x : Fin 10 ↦ x.1 % 2) h; rw [hev, hs₂_odd] at this; omega
      · simp only [hod, one_ne_zero, ↓reduceIte, hs₁_even, hs₁_flips]
        rcases (hflips_mem t (flips t)).mp rfl with h | h
        · have := congrArg (fun x : Fin 10 ↦ x.1 % 2) h; rw [hod, hs₁_even] at this; omega
        · exact h.symm
    have hpar0 : ∀ t, (partner0 t).1 % 2 ≠ t.1 % 2 := fun t ↦ by
      dsimp [partner0]
      rcases Nat.mod_two_eq_zero_or_one t.1 with hev | hod <;>
        [simp [hev, hs₂_odd]; simp [hod, hs₁_even]]
    have hp0_flips : ∀ t, flips (partner0 t) = flips t := fun t ↦ by
      dsimp [partner0]; split_ifs <;> [exact hs₂_flips _; exact hs₁_flips _]
    have hnonadj0 : ∀ t, partner0 t ≠ t + 1 ∧ partner0 t ≠ t - 1 := fun t ↦
      ⟨fun h ↦ hflips_adj_ne t (by rw [← hp0_flips t, h]),
       fun h ↦ hflips_adj_ne (t - 1) (by rw [sub_add_cancel, ← hp0_flips t, h])⟩
    have hinv : ∀ x, partner (partner x) = x := fun x ↦ by
      dsimp [partner]; rw [sub_add_cancel, hinv0, add_sub_cancel_right]
    have hpar : ∀ x, (partner x).1 % 2 ≠ x.1 % 2 := fun x ↦ by
      dsimp [partner]
      have h := fin10_sub_parity_eq (partner0 (x + u k₀)) (x + u k₀) (u k₀)
      rw [add_sub_cancel_right] at h
      exact h.not.mpr (hpar0 (x + u k₀))
    have hnonadj : ∀ x, partner x ≠ x + 1 ∧ partner x ≠ x - 1 := fun x ↦ by
      dsimp [partner]
      refine ⟨fun h ↦ (hnonadj0 (x + u k₀)).1 ?_, fun h ↦ (hnonadj0 (x + u k₀)).2 ?_⟩
      · have := congrArg (· + u k₀) h; rw [sub_add_cancel] at this; rw [this]; abel
      · have := congrArg (· + u k₀) h; rw [sub_add_cancel] at this; rw [this]; abel
    have h05 : partner 0 = 5 := by
      dsimp [partner]; rw [zero_add]
      have hpu : partner0 (u k₀) = v k₀ := by
        dsimp [partner0, u, v]
        by_cases h7 : (s₂ k₀ - s₁ k₀).1 = 7 <;>
          simp [h7, hs₂_odd k₀, hs₂_flips k₀, hs₁_even k₀, hs₁_flips k₀]
      rw [hpu]; exact Fin.ext hdist5
    have hkAt_partner : ∀ x, kAt (partner x) = kAt x := fun x ↦ by
      dsimp [kAt, partner]; rw [sub_add_cancel, hp0_flips]
    have hex_pair : ∀ w : Fin 10,
        (w + u k₀ = s₁ (kAt w) ∧ partner0 (w + u k₀) = s₂ (kAt w)) ∨
        (w + u k₀ = s₂ (kAt w) ∧ partner0 (w + u k₀) = s₁ (kAt w)) := fun w ↦ by
      dsimp [kAt, partner0]
      rcases Nat.mod_two_eq_zero_or_one (w + u k₀).1 with hev | hod
      · left; refine ⟨?_, by simp [hev]⟩
        exact ((hflips_mem _ _).mp rfl).resolve_right fun h ↦ by
          have := congrArg (·.1 % 2) h; rw [hev, hs₂_odd] at this; omega
      · right; refine ⟨?_, by simp [hod]⟩
        exact ((hflips_mem _ _).mp rfl).resolve_left fun h ↦ by
          have := congrArg (·.1 % 2) h; rw [hod, hs₁_even] at this; omega
    have hkAt_eq : ∀ x y, kAt x = kAt y ↔ x = y ∨ x = partner y := by
      intro x y; dsimp [kAt, partner]
      refine ⟨fun h ↦ ?_, fun h ↦ by
        rcases h with rfl | rfl <;> [rfl; rw [sub_add_cancel, hp0_flips]]⟩
      have hx := (hflips_mem (x + u k₀) (flips (y + u k₀))).mp h
      rcases hex_pair y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · rcases hx with hx1 | hx2
        · left; exact add_right_cancel (hx1.trans hy1.symm)
        · right; rw [← hy2] at hx2; rw [← hx2, add_sub_cancel_right]
      · rcases hx with hx1 | hx2
        · right; rw [← hy2] at hx1; rw [← hx1, add_sub_cancel_right]
        · left; exact add_right_cancel (hx2.trans hy1.symm)
    have hkAt_surj : ∀ k : Fin 5, ∃ z : Fin 10, kAt z = k := fun k ↦
      ⟨s₁ k - u k₀, by dsimp [kAt]; rw [sub_add_cancel, hs₁_flips]⟩
    have hnowin_x : ∀ a x y : Fin 10, kAt x ≠ kAt y →
        x ∈ window5 a → partner x ∈ window5 a →
        y ∈ window5 a → partner y ∈ window5 a → False := by
      intro a x y hne hx hpx hy hpy
      have hpair : ∀ w : Fin 10, w ∈ window5 a → partner w ∈ window5 a →
          s₁ (kAt w) ∈ window5 (a + u k₀) ∧ s₂ (kAt w) ∈ window5 (a + u k₀) := by
        intro w hw hpw
        have h1 : w + u k₀ ∈ window5 (a + u k₀) := by
          rw [mem_window5_iff]; simpa [add_sub_add_right_eq_sub] using mem_window5_iff.mp hw
        have h2' : partner0 (w + u k₀) ∈ window5 (a + u k₀) := by
          rw [mem_window5_iff]; have := mem_window5_iff.mp hpw; dsimp [partner] at this
          rwa [show partner0 (w + u k₀) - (a + u k₀) = partner0 (w + u k₀) - u k₀ - a by abel]
        rcases hex_pair w with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
        · exact ⟨hw1 ▸ h1, hw2 ▸ h2'⟩
        · exact ⟨hw2 ▸ h2', hw1 ▸ h1⟩
      have hx_w := hpair x hx hpx; have hy_w := hpair y hy hpy
      exact hnowin_s (a + u k₀) (kAt x) (kAt y) hne hx_w.1 hx_w.2 hy_w.1 hy_w.2
    have hcross_x : ∀ x y : Fin 10, kAt x ≠ kAt y →
        (chordsCross x (partner x) y (partner y) ↔ cross (kAt x) (kAt y)) := by
      intro x y hne
      have hsh : chordsCross x (partner0 (x + u k₀) - u k₀) y (partner0 (y + u k₀) - u k₀) ↔
          chordsCross (x + u k₀) (partner0 (x + u k₀)) (y + u k₀) (partner0 (y + u k₀)) := by
        simpa [add_sub_cancel_right] using chordsCross_shift (x + u k₀) (partner0 (x + u k₀))
          (y + u k₀) (partner0 (y + u k₀)) (u k₀)
      dsimp [partner]; rw [hsh]
      rcases hex_pair x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
        rcases hex_pair y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> rw [hx2, hy2, hx1, hy1]
      · exact chordsCross_swap_right _ _ _ _
      · exact chordsCross_swap_left (hs₁₂_ne (kAt x) (kAt x)) (fun h ↦ hne (hs₁_inj h).symm)
          (hs₁₂_ne (kAt y) (kAt x)) (hs₁₂_ne (kAt x) (kAt y)).symm
          (fun h ↦ hne (hs₂_inj h).symm)
      · rw [chordsCross_swap_right]
        exact chordsCross_swap_left (hs₁₂_ne (kAt x) (kAt x)) (fun h ↦ hne (hs₁_inj h).symm)
          (hs₁₂_ne (kAt y) (kAt x)) (hs₁₂_ne (kAt x) (kAt y)).symm
          (fun h ↦ hne (hs₂_inj h).symm)
    exact partner_case2_contradiction hinv hpar hnonadj h05 hkAt_partner hkAt_eq hkAt_surj
      hnowin_x hcross_x hcross_symm h01 h34

/-- Every monochromatic modulo-3 prefix subgraph `prefixColorSubgraph H c` of a $C_6^-$-free
hypercube layer subgraph `H ≤ hypercubeLayerGraph n r` is $C_{10}$-free. -/
theorem free_cycleGraph_ten_prefixColorSubgraph_of_layer {n r : ℕ}
    {H : SimpleGraph (Fin n → Bool)} (hH : H ≤ hypercubeLayerGraph n r)
    (hNoC6m : ∀ v : Fin 6 → Fin n → Bool,
      ¬ (Function.Injective v ∧
        (∀ k : Fin 5, H.Adj (v k.castSucc) (v k.succ) ∧
          (SimpleGraph.hypercubeGraph n).Adj (v k.castSucc) (v k.succ)) ∧
        (SimpleGraph.hypercubeGraph n).Adj (v 5) (v 0)))
    (c : ZMod 3) :
    (SimpleGraph.cycleGraph 10).Free (prefixColorSubgraph H c) := by
  rintro ⟨f₀⟩
  have hadj01 : (prefixColorSubgraph H c).Adj (f₀ 0) (f₀ 1) :=
    f₀.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 10).Adj 0 1)
  have hlayer01 := hypercubeLayerGraph_adj.mp (hH (prefixColorSubgraph_le H c hadj01))
  have hne_wt01 : bitWeight (f₀ 0) ≠ bitWeight (f₀ 1) := by
    rcases hypercubeGraph_adj_bitWeight_ne hlayer01.1 with h | h <;> omega
  have hr1 : 1 ≤ r := by
    rcases hlayer01.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega
  have hf_exists : ∃ f : (SimpleGraph.cycleGraph 10).Copy (prefixColorSubgraph H c),
      bitWeight (f 0) = r - 1 := by
    rcases hlayer01.2 with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact ⟨f₀, h0⟩
    · exact ⟨f₀.comp shiftCycle10Iso.toCopy, h1⟩
  obtain ⟨f, hf0_wt⟩ := hf_exists
  have hf_step : ∀ t : Fin 10, (prefixColorSubgraph H c).Adj (f t) (f (t + 1)) := fun t ↦
    f.toHom.map_adj (by simp [SimpleGraph.cycleGraph_adj])
  have hf_wt : ∀ t : Fin 10,
      (t.1 % 2 = 0 → bitWeight (f t) = r - 1) ∧ (t.1 % 2 = 1 → bitWeight (f t) = r) := by
    have hnat : ∀ k : ℕ, ∀ hk : k < 10,
        (k % 2 = 0 → bitWeight (f ⟨k, hk⟩) = r - 1) ∧
          (k % 2 = 1 → bitWeight (f ⟨k, hk⟩) = r) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨fun _ ↦ hf0_wt, fun h ↦ by omega⟩
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hypercubeLayerGraph_adj.mp
          (hH (prefixColorSubgraph_le H c (hf_step ⟨k, by omega⟩)))
        have hsucc_eq : (⟨k, by omega⟩ : Fin 10) + 1 = ⟨k + 1, hk⟩ :=
          Fin.ext (by simp [Fin.val_add]; omega)
        rw [hsucc_eq] at hstep
        rcases hstep.2 with ⟨_, hhigh⟩ | ⟨hhigh, _⟩
        · refine ⟨fun hev ↦ ?_, fun _ ↦ hhigh⟩; have := hprev.2 (by omega); omega
        · refine ⟨fun _ ↦ hhigh, fun hodd ↦ ?_⟩; have := hprev.1 (by omega); omega
    intro t; exact hnat t.1 t.isLt
  obtain ⟨flipIdx, hflip_spec⟩ : ∃ flipIdx : Fin 10 → Fin n, ∀ t : Fin 10,
      f t (flipIdx t) ≠ f (t + 1) (flipIdx t) ∧
        (∀ j, j ≠ flipIdx t → f t j = f (t + 1) j) ∧
        (prefixBitWeight (f t) (flipIdx t) : ZMod 3) = c :=
    ⟨fun t ↦ Classical.choose (prefixColorSubgraph_adj.mp (hf_step t)).2.2,
     fun t ↦ Classical.choose_spec (prefixColorSubgraph_adj.mp (hf_step t)).2.2⟩
  have hflip_step : ∀ t : Fin 10, ∀ j : Fin n,
      (flipIdx t = j → f (t + 1) j = !(f t j)) ∧
      (flipIdx t ≠ j → f (t + 1) j = f t j) := fun t j ↦
    ⟨fun h ↦ by
      subst h; have := (hflip_spec t).1
      cases h1 : f t (flipIdx t) <;> cases h2 : f (t + 1) (flipIdx t) <;> simp_all,
     fun h ↦ ((hflip_spec t).2.1 j h.symm).symm⟩
  have hflip_upd : ∀ t : Fin 10,
      f (t + 1) = Function.update (f t) (flipIdx t) (!(f t (flipIdx t))) := fun t ↦ by
    funext j; by_cases hj : j = flipIdx t
    · subst hj; simpa [Function.update_self] using (hflip_step t (flipIdx t)).1 rfl
    · simpa [Function.update_of_ne hj] using (hflip_step t j).2 (Ne.symm hj)
  have hflip_even : ∀ t : Fin 10, t.1 % 2 = 0 →
      f t (flipIdx t) = false ∧ f (t + 1) (flipIdx t) = true := fun t ht ↦ by
    have hw0 := (hf_wt t).1 ht
    have hw1 := (hf_wt (t + 1)).2 (by rw [fin10_add_one_parity, ht])
    cases hval : f t (flipIdx t)
    · exact ⟨rfl, by simpa [hval] using (hflip_step t (flipIdx t)).1 rfl⟩
    · have hupd : f (t + 1) = Function.update (f t) (flipIdx t) false := by
        simpa [hval] using hflip_upd t
      have hsub := bitWeight_update_false_of_true hval
      rw [← hupd, hw1, hw0] at hsub; omega
  have hflip_odd : ∀ t : Fin 10, t.1 % 2 = 1 →
      f t (flipIdx t) = true ∧ f (t + 1) (flipIdx t) = false := fun t ht ↦ by
    have hw0 := (hf_wt t).2 ht
    have hw1 := (hf_wt (t + 1)).1 (by rw [fin10_add_one_parity, ht])
    cases hval : f t (flipIdx t)
    · have hupd : f (t + 1) = Function.update (f t) (flipIdx t) true := by
        simpa [hval] using hflip_upd t
      have hadd := bitWeight_update_true_of_false hval
      rw [← hupd, hw1, hw0] at hadd; omega
    · exact ⟨rfl, by simpa [hval] using (hflip_step t (flipIdx t)).1 rfl⟩
  have hwalk_xor := cycle10_walk_xor f flipIdx hflip_step
  have hcount_eq := cycle10_even_odd_flip_count_eq f flipIdx
    (fun t j h ↦ (hflip_step t j).2 h) hflip_even hflip_odd
  obtain ⟨S, hS_eq⟩ : ∃ S : Finset (Fin n), S = Finset.univ.image flipIdx := ⟨_, rfl⟩
  let evenIdx : Finset (Fin 10) := Finset.univ.filter fun t : Fin 10 ↦ t.1 % 2 = 0
  let oddIdx : Finset (Fin 10) := Finset.univ.filter fun t : Fin 10 ↦ t.1 % 2 = 1
  have hevenIdx_card : #evenIdx = 5 := by decide
  have hoddIdx_card : #oddIdx = 5 := by decide
  have hS_sub_par : ∀ p : ℕ, (p = 0 ∨ p = 1) →
      S ⊆ (Finset.univ.filter fun t : Fin 10 ↦ t.1 % 2 = p).image flipIdx := by
    intro p hp j hj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hS_eq ▸ hj)
    have hpos : 0 < #(Finset.univ.filter fun s : Fin 10 ↦ s.1 % 2 = p ∧ flipIdx s = flipIdx t) := by
      rcases hp with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one t.1 with h | h
      · exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩
      · rw [hcount_eq]
        exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩
      · rw [← hcount_eq]
        exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩
      · exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, hs.2⟩
  have hS_sub_even : S ⊆ evenIdx.image flipIdx := hS_sub_par 0 (Or.inl rfl)
  have hS_sub_odd : S ⊆ oddIdx.image flipIdx := hS_sub_par 1 (Or.inr rfl)
  have hS_le5 : #S ≤ 5 :=
    (Finset.card_le_card hS_sub_even).trans ((Finset.card_image_le).trans_eq hevenIdx_card)
  have hf_offS : ∀ t : Fin 10, ∀ j : Fin n, j ∉ S → f t j = f 0 j := fun t j hj ↦ by
    have hzero : #((Finset.range t.1).filter fun i ↦ flipIdx (0 + natToFin10 i) = j) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi
      exact hj (hS_eq ▸ (Finset.mem_filter.mp hi).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hwalk := hwalk_xor 0 t.1 j
    have ht_eq : (0 : Fin 10) + natToFin10 t.1 = t := by
      rw [zero_add]; exact Fin.ext (by simp [t.isLt])
    rw [ht_eq, hzero] at hwalk; simpa using hwalk
  let suppS (t : Fin 10) : Finset (Fin n) := S.filter fun j ↦ f t j = true
  let offWeight : ℕ := #(Finset.univ.filter fun j : Fin n ↦ j ∉ S ∧ f 0 j = true)
  have hbitWeight_split : ∀ t : Fin 10, bitWeight (f t) = #(suppS t) + offWeight := fun t ↦ by
    rw [bitWeight_def]
    exact card_filter_split_finset S (fun j ↦ f t j = true) (fun j ↦ f 0 j = true)
      (fun j hj ↦ by rw [hf_offS t j hj])
  let w₀ : ℕ := #(suppS 0)
  have hsupp_inj : Function.Injective suppS := fun t₁ t₂ heq ↦ f.injective (funext fun j ↦ by
    by_cases hj : j ∈ S
    · have hj_iff := Finset.ext_iff.mp heq j
      simp only [suppS, Finset.mem_filter, hj, true_and] at hj_iff
      exact Bool.eq_iff_iff.mpr hj_iff
    · exact (hf_offS t₁ j hj).trans (hf_offS t₂ j hj).symm)
  have hcard_even : ∀ t ∈ evenIdx, #(suppS t) = w₀ := fun t ht ↦ by
    have h1 := hbitWeight_split t; have h2 := hbitWeight_split 0
    rw [(hf_wt t).1 (Finset.mem_filter.mp ht).2] at h1; rw [hf0_wt] at h2; omega
  have hcard_odd : ∀ t ∈ oddIdx, #(suppS t) = w₀ + 1 := fun t ht ↦ by
    have h1 := hbitWeight_split t; have h2 := hbitWeight_split 0
    rw [(hf_wt t).2 (Finset.mem_filter.mp ht).2] at h1; rw [hf0_wt] at h2; omega
  have hchoose_of : ∀ idx : Finset (Fin 10), ∀ w : ℕ,
      #idx = 5 → (∀ t ∈ idx, #(suppS t) = w) → 5 ≤ (#S).choose w := fun idx w hc hw ↦ by
    have hsub : idx.image suppS ⊆ S.powersetCard w := fun A hA ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hw t ht⟩
    calc 5 = #idx := hc.symm
      _ = #(idx.image suppS) := (Finset.card_image_of_injective _ hsupp_inj).symm
      _ ≤ #(S.powersetCard w) := Finset.card_le_card hsub
      _ = (#S).choose w := Finset.card_powersetCard w S
  have hcardS : #S = 5 := by
    by_contra hne
    exact card_choose_lt_five_pair (by omega : #S ≤ 4)
      (hchoose_of evenIdx w₀ hevenIdx_card hcard_even)
      (hchoose_of oddIdx (w₀ + 1) hoddIdx_card hcard_odd)
  obtain ⟨e⟩ : Nonempty (Fin 5 ≃o S) := ⟨S.orderIsoOfFin hcardS⟩
  obtain ⟨flips, hflips_eq_iff⟩ : ∃ flips : Fin 10 → Fin 5,
      ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ flipIdx t = (e k).1 := by
    refine ⟨fun t ↦ e.symm ⟨flipIdx t, hS_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩,
      fun t k ↦ ⟨fun h ↦ ?_, fun h ↦ e.symm_apply_eq.mpr (Subtype.ext h)⟩⟩
    simpa using congrArg (fun x ↦ (e x).1) h
  let evenFin (k : Fin 5) : Fin 10 := ⟨2 * k.1, by omega⟩
  let oddFin (k : Fin 5) : Fin 10 := ⟨2 * k.1 + 1, by omega⟩
  let evenMap (k : Fin 5) : Fin 5 := flips (evenFin k)
  let oddMap (k : Fin 5) : Fin 5 := flips (oddFin k)
  have heven_bij : Function.Bijective evenMap :=
    (Fintype.bijective_iff_surjective_and_card evenMap).mpr ⟨fun k ↦ by
      obtain ⟨t, ht, hft⟩ := Finset.mem_image.mp (hS_sub_even (e k).2)
      have ht_ev := (Finset.mem_filter.mp ht).2
      have hteq : evenFin ⟨t.1 / 2, by omega⟩ = t := Fin.ext (by dsimp [evenFin]; omega)
      refine ⟨⟨t.1 / 2, by omega⟩, ?_⟩
      dsimp [evenMap]; rw [hteq]; exact (hflips_eq_iff t k).mpr hft, rfl⟩
  have hodd_bij : Function.Bijective oddMap :=
    (Fintype.bijective_iff_surjective_and_card oddMap).mpr ⟨fun k ↦ by
      obtain ⟨t, ht, hft⟩ := Finset.mem_image.mp (hS_sub_odd (e k).2)
      have ht_od := (Finset.mem_filter.mp ht).2
      have hteq : oddFin ⟨t.1 / 2, by omega⟩ = t := Fin.ext (by dsimp [oddFin]; omega)
      refine ⟨⟨t.1 / 2, by omega⟩, ?_⟩
      dsimp [oddMap]; rw [hteq]; exact (hflips_eq_iff t k).mpr hft, rfl⟩
  let p : Equiv.Perm (Fin 5) := (Equiv.ofBijective evenMap heven_bij).symm
  let q : Equiv.Perm (Fin 5) := (Equiv.ofBijective oddMap hodd_bij).symm
  let s₁ (k : Fin 5) : Fin 10 := evenFin (p k)
  let s₂ (k : Fin 5) : Fin 10 := oddFin (q k)
  have hs₁_even : ∀ k, (s₁ k).1 % 2 = 0 := fun k ↦ by dsimp [s₁, evenFin]; omega
  have hs₂_odd : ∀ k, (s₂ k).1 % 2 = 1 := fun k ↦ by dsimp [s₂, oddFin]; omega
  have hs₁_flips : ∀ k, flips (s₁ k) = k := fun k ↦
    (Equiv.ofBijective evenMap heven_bij).apply_symm_apply k
  have hs₂_flips : ∀ k, flips (s₂ k) = k := fun k ↦
    (Equiv.ofBijective oddMap hodd_bij).apply_symm_apply k
  have hs₁_inj : Function.Injective s₁ := fun k₁ k₂ h ↦ by
    simpa [hs₁_flips] using congrArg flips h
  have hs₂_inj : Function.Injective s₂ := fun k₁ k₂ h ↦ by
    simpa [hs₂_flips] using congrArg flips h
  have hs₁₂_ne : ∀ k₁ k₂, s₁ k₁ ≠ s₂ k₂ := fun k₁ k₂ h ↦ by
    have := congrArg (fun t : Fin 10 ↦ t.1 % 2) h; rw [hs₁_even, hs₂_odd] at this; omega
  have hflips_mem : ∀ t : Fin 10, ∀ k : Fin 5, flips t = k ↔ t = s₁ k ∨ t = s₂ k := fun t k ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> [exact hs₁_flips k; exact hs₂_flips k]⟩
    rcases Nat.mod_two_eq_zero_or_one t.1 with hev | hod
    · left; have hteq : t = evenFin ⟨t.1 / 2, by omega⟩ := Fin.ext (by dsimp [evenFin]; omega)
      rw [hteq, heven_bij.1 (show evenMap ⟨t.1 / 2, by omega⟩ = evenMap (p k) by
        change flips (evenFin ⟨t.1 / 2, by omega⟩) = flips (s₁ k); rw [← hteq, h, hs₁_flips k])]
    · right; have hteq : t = oddFin ⟨t.1 / 2, by omega⟩ := Fin.ext (by dsimp [oddFin]; omega)
      rw [hteq, hodd_bij.1 (show oddMap ⟨t.1 / 2, by omega⟩ = oddMap (q k) by
        change flips (oddFin ⟨t.1 / 2, by omega⟩) = flips (s₂ k); rw [← hteq, h, hs₂_flips k])]
  have hflips_adj_ne : ∀ t : Fin 10, flips t ≠ flips (t + 1) := fun t h ↦ by
    have hfeq : flipIdx t = flipIdx (t + 1) :=
      ((hflips_eq_iff t (flips t)).mp rfl).trans ((hflips_eq_iff (t + 1) (flips t)).mp h.symm).symm
    have hf2 : f (t + 2) = f t := funext fun j ↦ by
      have hadd : (t + 2 : Fin 10) = t + natToFin10 2 := rfl
      rw [hadd, hwalk_xor t 2 j]
      have hcnt : #((Finset.range 2).filter fun i ↦ flipIdx (t + natToFin10 i) = j) =
          if flipIdx t = j then 2 else 0 := by
        split_ifs with hj
        · rw [Finset.filter_true_of_mem fun i hi ↦ ?_, Finset.card_range]
          rw [Finset.mem_range] at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simpa using hj
          · simpa [← hfeq] using hj
        · rw [Finset.filter_false_of_mem fun i hi ↦ ?_, Finset.card_empty]
          rw [Finset.mem_range] at hi; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simpa using hj
          · exact fun h ↦ hj (hfeq.trans (by simpa using h))
      rw [hcnt]; split_ifs <;> simp [show ¬ Odd 2 by decide, show ¬ Odd 0 by decide]
    exact absurd (add_left_cancel ((f.injective hf2).trans (add_zero t).symm)) (by decide)
  obtain ⟨h01, h34, h2⟩ := cycle10_prefix_mod3_constraints f hf_wt flipIdx hflip_spec hflip_step
    hflip_even hflip_odd hwalk_xor S hf_offS e flips hflips_eq_iff s₁ s₂ hs₁_even hs₂_odd
    hs₁_flips hs₂_flips hs₁_inj hs₂_inj hs₁₂_ne hflips_mem
  exact cycle10_crossing_contradiction hNoC6m f f.injective hf_step flipIdx S hS_eq e flips
    hflips_eq_iff s₁ s₂ hs₁_even hs₂_odd hs₁_flips hs₂_flips hs₁_inj hs₂_inj hs₁₂_ne hflips_mem
    hflips_adj_ne hwalk_xor h01 h34 h2

end Papers.arxiv_2603_24515
