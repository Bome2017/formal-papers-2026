module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Marty, "Counting Successor-Closed
   Subsets of Functional Digraphs", arXiv:2608.27145, https://arxiv.org/abs/2608.27145. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2608_27145.ExtremalDigraph

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Probabilistic Variant of the Bollobás Set-Pair Inequality

This module formalizes Section 6 and Theorem 1.2 of Mathias Marty, *Counting Successor-Closed
Subsets of Functional Digraphs* (`arXiv:2608.27145`), in Lean with standard Lean axioms:
- Theorem 6.1 and Theorem 1.2: for disjoint set-pairs `A_i ∩ B_i = ∅` with
  `|A_i| + |B_i| ≤ m` and `n > m.choose (m / 2)`, setting `k = n - m.choose (m / 2)`, the
  uniform probability over `q`-subsets `Q ⊆ Fin n` (`q ≤ n`, both as the canonical
  `ProbabilityTheory.uniformOn` measure `uniformPowersetMeasure n q` and as the exact finite
  ratio `((crossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ)`) that
  `∃ i ∈ Q, ∃ j ∉ Q, A_i ∩ B_j ⊆ B_i` satisfies both the falling-factorial lower bound
  `1 - ∏_{i=0}^{k} (n - q - i) / (n - i) - q / n` and the exponential lower bound
  `1 - Real.exp (-q * (k + 1) / n) - q / n` (together with `prod_falling_le_exp` linking the two
  bounds).
- Corollary 6.2: the skew probabilistic variant for `A_i, B_i ⊆ Fin m` (`A_i ∩ B_i = ∅`,
  `n > (m + 1) * m.choose (m / 2)`), yielding the analogous falling-factorial and exponential lower
  bounds for the event `∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A_i ∩ B_j ⊆ B_i`.
- Non-degenerate intended-domain joint-satisfiability witnesses for the main theorems across
  Sections 5–6 (`extremal_witness_exists`, `probabilistic_bollobas_witness_exists`,
  `skew_probabilistic_bollobas_witness_exists`).

## Main declarations

- `uniformPowersetMeasure`, `isProbabilityMeasure_uniformPowersetMeasure`,
  `crossingEventFinset`, `skewCrossingEventFinset`
- `prod_falling_le_exp`, `uniformPowersetMeasure_crossingEvent`,
  `uniformPowersetMeasure_skewCrossingEvent`
- `probabilistic_bollobas`, `probabilistic_bollobas_exp`, `probabilistic_bollobas_uniformOn`
- `skew_probabilistic_bollobas`, `skew_probabilistic_bollobas_exp`,
  `skew_probabilistic_bollobas_uniformOn`
- `extremal_witness_exists`, `probabilistic_bollobas_witness_exists`,
  `skew_probabilistic_bollobas_witness_exists`

## Source correspondence

- `counting_successor_closed_subsets.tex` (Section 6):
  - Theorem 6.1 / Theorem 1.2: `uniformPowersetMeasure`, `prod_falling_le_exp`,
    `probabilistic_bollobas`, `probabilistic_bollobas_exp`, `probabilistic_bollobas_uniformOn`.
  - Corollary 6.2: `skew_probabilistic_bollobas`, `skew_probabilistic_bollobas_exp`,
    `skew_probabilistic_bollobas_uniformOn`.
-/

@[expose] public section
open Finset Function Relation
namespace Papers.arxiv_2608_27145

/-! ### Section 1: Uniform Subset Probability Helper Identities -/

section ProbabilityHelpers
/-- The crossing event `Q ∈ powersetCard q univ` witnessing `∃ i ∈ Q, ∃ j ∉ Q, A i ∩ B j ⊆ B i`. -/
def crossingEventFinset {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → Finset α) (q : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard q).filter fun Q ↦
    ∃ i ∈ Q, ∃ j ∉ Q, A i ∩ B j ⊆ B i

/-- The skew crossing event `Q ∈ powersetCard q univ` witnessing
`∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i`. -/
def skewCrossingEventFinset {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → Finset α) (q : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard q).filter fun Q ↦
    ∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i

lemma crossingEventFinset_def {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → Finset α) (q : ℕ) :
    crossingEventFinset A B q =
      (Finset.univ.powersetCard q).filter fun Q ↦ ∃ i ∈ Q, ∃ j ∉ Q, A i ∩ B j ⊆ B i := rfl

lemma skewCrossingEventFinset_def {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → Finset α) (q : ℕ) :
    skewCrossingEventFinset A B q =
      (Finset.univ.powersetCard q).filter fun Q ↦
        ∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i := rfl

/-- Telescoping identity for `((n - k - 1).choose q : ℝ) / (n.choose q : ℝ)`:
for `k < n` and `q ≤ n`,
`((n - k - 1).choose q : ℝ) / (n.choose q : ℝ) =`
`∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))`.
(When `q > n - k - 1`, both sides vanish.) -/
private lemma choose_sub_div_choose_eq_prod {n k q : ℕ} (hk : k < n) (hq : q ≤ n) :
    (((n - k - 1).choose q : ℝ) / (n.choose q : ℝ)) =
      ∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i)) := by
  by_cases hq_le : q ≤ n - k - 1
  · have hstep : ∀ d : ℕ, d ≤ n - q →
        (((n - d).choose q : ℝ) / (n.choose q : ℝ)) =
          ∏ i ∈ Finset.range d, (((n : ℝ) - q - i) / (n - i)) := by
      intro d hd
      induction d with
      | zero => simp [(Nat.choose_pos hq).ne']
      | succ d' ih =>
        rw [Finset.prod_range_succ, ← ih (by omega)]
        have hpos_n : (n.choose q : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
        have hnat : (n - (d' + 1)).choose q * (n - d') =
            (n - d').choose q * (n - d' - q) := by
          have h1 : (n - d' - q) * (n - d').choose q =
              (n - d') * (n - d' - 1).choose q := by
            have hle : q ≤ n - d' := by omega
            calc (n - d' - q) * (n - d').choose q
                = (n - d' - q) * (n - d').choose (n - d' - q) := by
                    rw [Nat.choose_symm hle]
              _ = (n - d') * (n - d' - 1).choose (n - d' - q - 1) := by
                    cases hdiff : n - d' - q with
                    | zero => omega
                    | succ r =>
                      have hndpos : 1 ≤ n - d' := by omega
                      have hrec := Nat.add_one_mul_choose_eq (n - d' - 1) r
                      rw [Nat.sub_add_cancel hndpos] at hrec
                      simpa [Nat.add_sub_cancel, mul_comm] using hrec.symm
              _ = (n - d') * (n - d' - 1).choose q := by
                    congr 1
                    have hle1 : q ≤ n - d' - 1 := by omega
                    rw [← Nat.choose_symm hle1]
                    congr 1; omega
          rw [show n - (d' + 1) = n - d' - 1 by omega]; linarith
        have hmul : ((n - (d' + 1)).choose q : ℝ) * ((n : ℝ) - d') =
            ((n - d').choose q : ℝ) * ((n : ℝ) - q - d') := by
          have hnatR : ((n - (d' + 1)).choose q : ℝ) * ((n - d' : ℕ) : ℝ) =
              ((n - d').choose q : ℝ) * ((n - d' - q : ℕ) : ℝ) := by exact_mod_cast hnat
          have hq1 : q ≤ n - d' := by omega
          have hd'1 : d' ≤ n := by omega
          have hq2 : q + d' ≤ n := by omega
          have hcast1 : ((n - d' - q : ℕ) : ℝ) = (n : ℝ) - q - d' := by
            rw [Nat.cast_sub hq1, Nat.cast_sub hd'1]; ring
          have hcast2 : ((n - d' : ℕ) : ℝ) = (n : ℝ) - d' := by
            rw [Nat.cast_sub hd'1]
          rwa [hcast1, hcast2] at hnatR
        have hnz : ((n : ℝ) - d') ≠ 0 := by
          have : d' < n := by omega
          exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ d' by omega))
        rw [div_mul_div_comm, div_eq_div_iff hpos_n (mul_ne_zero hpos_n hnz)]
        calc ((n - (d' + 1)).choose q : ℝ) * ((n.choose q : ℝ) * ((n : ℝ) - d'))
            = (((n - (d' + 1)).choose q : ℝ) * ((n : ℝ) - d')) * (n.choose q : ℝ) := by ring
          _ = (((n - d').choose q : ℝ) * ((n : ℝ) - q - d')) * (n.choose q : ℝ) := by rw [hmul]
          _ = ((n - d').choose q : ℝ) * ((n : ℝ) - q - d') * (n.choose q : ℝ) := by ring
    have := hstep (k + 1) (by omega)
    rwa [show n - (k + 1) = n - k - 1 by omega] at this
  · have hgt : n - k - 1 < q := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_div]
    symm
    refine Finset.prod_eq_zero (i := n - q) (Finset.mem_range.mpr (by omega)) ?_
    have hnq : (n : ℝ) - q - ↑(n - q) = 0 := by
      rw [Nat.cast_sub hq]; ring
    simp [hnq]

/-- Helper identity for the second fraction:
for `1 ≤ n` and `q ≤ n`, `((n - 1).choose (q - 1) : ℝ) / (n.choose q : ℝ) = q / n` when `1 ≤ q`
(and both sides equal `0` when `q = 0` or replaced by `if q = 0 then 0 else ...`). -/
private lemma choose_pred_div_choose_eq {n q : ℕ} (hn : 1 ≤ n) (hq : q ≤ n) :
    (if q = 0 then (0 : ℝ) else ((n - 1).choose (q - 1) : ℝ) / (n.choose q : ℝ)) =
      (q : ℝ) / n := by
  cases q with
  | zero => simp
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hmul : (n.choose (r + 1) : ℝ) * (r + 1 : ℝ) = ((n - 1).choose r : ℝ) * n := by
      have hnat : n.choose (r + 1) * (r + 1) = (n - 1).choose r * n := by
        have hrec := Nat.add_one_mul_choose_eq (n - 1) r
        rw [Nat.sub_add_cancel hn] at hrec
        linarith
      exact_mod_cast hnat
    have hpos_c : (n.choose (r + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
    have hpos_n : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [div_eq_div_iff hpos_c hpos_n]
    push_cast; linarith

/-- Exponential bound for the falling-factorial product: for `k < n` and `q ≤ n`,
`∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i)) ≤ Real.exp (- (q * (k + 1)) / n)`. -/
theorem prod_falling_le_exp {n k q : ℕ} (hk : k < n) (hq : q ≤ n) :
    (∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))) ≤
      Real.exp (- ((q : ℝ) * (k + 1)) / n) := by
  by_cases hq_le : q ≤ n - k - 1
  · have hnonneg : ∀ i ∈ Finset.range (k + 1), 0 ≤ ((n : ℝ) - q - i) / (n - i) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hnum : (0 : ℝ) ≤ (n : ℝ) - q - i := by
        have : q + i ≤ n := by omega
        have hsub : (n : ℝ) - q - i = ((n - q - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hsub]; exact Nat.cast_nonneg _
      have hden : (0 : ℝ) ≤ (n : ℝ) - i := by
        have : i ≤ n := by omega
        rw [← Nat.cast_sub this]; exact Nat.cast_nonneg _
      exact div_nonneg hnum hden
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (((n : ℝ) - q - i) / (n - i)) ≤ Real.exp (- (q : ℝ) / ((n : ℝ) - i)) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hden_pos : (0 : ℝ) < (n : ℝ) - i := by
        have : i < n := by omega
        exact sub_pos.mpr (by exact_mod_cast this)
      have heq : (((n : ℝ) - q - i) / (n - i)) = 1 - (q : ℝ) / ((n : ℝ) - i) := by
        field_simp [hden_pos.ne']; ring
      rw [heq, neg_div]
      linarith [Real.add_one_le_exp (- ((q : ℝ) / ((n : ℝ) - i)))]
    have hprod_le : (∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))) ≤
        ∏ i ∈ Finset.range (k + 1), Real.exp (- (q : ℝ) / ((n : ℝ) - i)) := by
      have hind : ∀ s : Finset ℕ, (∀ i ∈ s, 0 ≤ ((n : ℝ) - q - i) / (n - i)) →
          (∀ i ∈ s, (((n : ℝ) - q - i) / (n - i)) ≤ Real.exp (- (q : ℝ) / ((n : ℝ) - i))) →
          (∏ i ∈ s, (((n : ℝ) - q - i) / (n - i))) ≤
            ∏ i ∈ s, Real.exp (- (q : ℝ) / ((n : ℝ) - i)) := by
        intro s hs_nn hs_le
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          have ha_nn := hs_nn a (Finset.mem_insert_self a t)
          have ha_le := hs_le a (Finset.mem_insert_self a t)
          have ht_le := ih (fun i hi ↦ hs_nn i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hs_le i (Finset.mem_insert_of_mem hi))
          have ht_nn : 0 ≤ ∏ i ∈ t, (((n : ℝ) - q - i) / (n - i)) :=
            Finset.prod_nonneg fun i hi ↦ hs_nn i (Finset.mem_insert_of_mem hi)
          have hexp_nn : 0 ≤ Real.exp (- (q : ℝ) / ((n : ℝ) - a)) := (Real.exp_pos _).le
          exact mul_le_mul ha_le ht_le ht_nn hexp_nn
      exact hind (Finset.range (k + 1)) hnonneg hterm
    have hexp_sum : (∏ i ∈ Finset.range (k + 1), Real.exp (- (q : ℝ) / ((n : ℝ) - i))) =
        Real.exp (∑ i ∈ Finset.range (k + 1), (- (q : ℝ) / ((n : ℝ) - i))) := by
      rw [Real.exp_sum]
    have hsum_le : (∑ i ∈ Finset.range (k + 1), (- (q : ℝ) / ((n : ℝ) - i))) ≤
        - ((q : ℝ) * (k + 1)) / n := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hterm_le : ∀ i ∈ Finset.range (k + 1),
          (- (q : ℝ) / ((n : ℝ) - i)) ≤ - (q : ℝ) / n := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have hden_pos : (0 : ℝ) < (n : ℝ) - i := by
          have : i < n := by omega
          exact sub_pos.mpr (by exact_mod_cast this)
        have hle : (n : ℝ) - i ≤ n := sub_le_self _ (Nat.cast_nonneg _)
        have hinv : (1 : ℝ) / n ≤ 1 / ((n : ℝ) - i) :=
          one_div_le_one_div_of_le hden_pos hle
        have hqnn : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hinv hqnn
        rw [mul_one_div, mul_one_div] at hmul
        rw [neg_div, neg_div]
        exact neg_le_neg hmul
      calc (∑ i ∈ Finset.range (k + 1), (- (q : ℝ) / ((n : ℝ) - i)))
          ≤ ∑ _ ∈ Finset.range (k + 1), (- (q : ℝ) / n) := Finset.sum_le_sum hterm_le
        _ = ((k + 1 : ℕ) : ℝ) * (- (q : ℝ) / n) := by simp
        _ = - ((q : ℝ) * (k + 1)) / n := by push_cast; ring
    exact hprod_le.trans (hexp_sum ▸ Real.exp_le_exp.mpr hsum_le)
  · have hzero : (∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))) = 0 := by
      rw [← choose_sub_div_choose_eq_prod hk hq]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
    rw [hzero]
    exact (Real.exp_pos _).le

end ProbabilityHelpers

/-! ### Section 2: General Active-Vertex Reduction & Theorems 6.1, 1.2, and Corollary 6.2 -/

section ProbabilisticBollobas
/-- General probabilistic active-vertex bound: any finite loopless digraph `G` on `V` with at
least `k` out-active vertices (`k < Fintype.card V`) satisfies, for every `q ≤ Fintype.card V`,
that the fraction of `q`-subsets `Q` with at least one arc leaving `Q` is at least
`1 - ∏_{i=0}^k (n - q - i)/(n - i) - q/n` and `1 - exp(-q(k+1)/n) - q/n`. -/
private lemma prob_leaving_edge_of_le_card_outActive {V : Type*} [Fintype V]
    {G : Digraph V} (hloop : G.IsLoopless) {k : ℕ} (hk_act : k ≤ (outActiveFinset G).card)
    (hk_lt : k < Fintype.card V) {q : ℕ} (hq : q ≤ Fintype.card V)
    [DecidablePred fun Q : Finset V ↦ ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j] :
    1 - (∏ i ∈ Finset.range (k + 1), (((Fintype.card V : ℝ) - q - i) / (Fintype.card V - i))) -
      (q : ℝ) / Fintype.card V ≤
    (((Finset.univ.powersetCard q).filter fun Q : Finset V ↦
        ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j).card : ℝ) / ((Fintype.card V).choose q : ℝ) ∧
    1 - Real.exp (- ((q : ℝ) * (k + 1)) / Fintype.card V) - (q : ℝ) / Fintype.card V ≤
    (((Finset.univ.powersetCard q).filter fun Q : Finset V ↦
        ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j).card : ℝ) / ((Fintype.card V).choose q : ℝ) := by
  classical
  obtain ⟨H, hHG, hHloop, hHfunc, hHarc⟩ :=
    exists_functional_le_of_le_card_outActiveFinset hloop hk_act
  have hHlt : H.arcCount < Fintype.card V := hHarc ▸ hk_lt
  have hbound := (successorClosed_card_bounds hHloop hHfunc hHlt q).1
  rw [hHarc] at hbound
  let leaveH := (Finset.univ.powersetCard q).filter fun Q : Finset V ↦
    ∃ i ∈ Q, ∃ j ∉ Q, H.Adj i j
  let closedH := (successorClosedFinset H).filter fun Q : Finset V ↦ Q.card = q
  have hdisj_compl : Disjoint leaveH closedH := by
    rw [Finset.disjoint_left]
    intro Q hQH_leave hQH_closed
    rcases Finset.mem_filter.mp hQH_leave with ⟨_, i, hiQ, j, hjQ, hij⟩
    rcases Finset.mem_filter.mp hQH_closed with ⟨hQsc, _⟩
    exact hjQ ((mem_successorClosedFinset_iff.mp hQsc) hiQ hij)
  have hsub_all : leaveH ∪ closedH ⊆ Finset.univ.powersetCard q := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hQH | hQH
    · exact (Finset.mem_filter.mp hQH).1
    · rcases Finset.mem_filter.mp hQH with ⟨_, hQcard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQcard⟩
  have huniv_sub : Finset.univ.powersetCard q ⊆ leaveH ∪ closedH := by
    intro Q hQ
    rw [Finset.mem_powersetCard] at hQ
    by_cases hex : ∃ i ∈ Q, ∃ j ∉ Q, H.Adj i j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hQ, hex⟩)
    · push Not at hex
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_successorClosedFinset_iff.mpr ?_,
        hQ.2⟩)
      intro u v hu huv
      by_contra hvQ
      exact hex u hu v hvQ huv
  have hcard_sum : leaveH.card + closedH.card = (Fintype.card V).choose q := by
    rw [← Finset.card_union_of_disjoint hdisj_compl,
      Finset.Subset.antisymm hsub_all huniv_sub, Finset.card_powersetCard, Finset.card_univ]
  have hleave_le : leaveH.card ≤ ((Finset.univ.powersetCard q).filter fun Q : Finset V ↦
      ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j).card := by
    refine Finset.card_le_card fun Q hQ ↦ ?_
    rcases Finset.mem_filter.mp hQ with ⟨hQmem, i, hiQ, j, hjQ, hij⟩
    exact Finset.mem_filter.mpr ⟨hQmem, i, hiQ, j, hjQ, hHG hij⟩
  have hden_pos : (0 : ℝ) < ((Fintype.card V).choose q : ℝ) := by
    exact_mod_cast Nat.choose_pos hq
  have hreal_bound : (1 : ℝ) -
      (((Fintype.card V - k - 1).choose q : ℝ) / ((Fintype.card V).choose q : ℝ)) -
      (if q = 0 then (0 : ℝ) else
        ((Fintype.card V - 1).choose (q - 1) : ℝ) / ((Fintype.card V).choose q : ℝ)) ≤
      (leaveH.card : ℝ) / ((Fintype.card V).choose q : ℝ) := by
    have h1 : ((Fintype.card V).choose q : ℝ) -
        ((Fintype.card V - k - 1).choose q : ℝ) -
        (if q = 0 then (0 : ℝ) else ((Fintype.card V - 1).choose (q - 1) : ℝ)) ≤
        (leaveH.card : ℝ) := by
      have hcast : ((leaveH.card : ℝ) + (closedH.card : ℝ)) =
          ((Fintype.card V).choose q : ℝ) := by exact_mod_cast hcard_sum
      have hclosed_le : (closedH.card : ℝ) ≤
          ((Fintype.card V - k - 1).choose q : ℝ) +
          (if q = 0 then (0 : ℝ) else ((Fintype.card V - 1).choose (q - 1) : ℝ)) := by
        have hb' : closedH.card ≤ (Fintype.card V - k - 1).choose q +
            (if q = 0 then 0 else (Fintype.card V - 1).choose (q - 1)) := hbound
        have hbR : (closedH.card : ℝ) ≤ ((Fintype.card V - k - 1).choose q +
            (if q = 0 then 0 else (Fintype.card V - 1).choose (q - 1)) : ℕ) := by
          exact_mod_cast hb'
        cases q with
        | zero => simpa using hbR
        | succ r => simpa using hbR
      linarith
    have hdiv := div_le_div_of_nonneg_right h1 hden_pos.le
    rw [sub_div, sub_div, div_self hden_pos.ne'] at hdiv
    split_ifs at hdiv ⊢
    · simpa [zero_div] using hdiv
    · exact hdiv
  rw [choose_sub_div_choose_eq_prod hk_lt hq,
    choose_pred_div_choose_eq (by omega) hq] at hreal_bound
  have hreal_bound' : 1 - (∏ i ∈ Finset.range (k + 1),
        (((Fintype.card V : ℝ) - q - i) / (Fintype.card V - i))) -
      (q : ℝ) / Fintype.card V ≤
      (((Finset.univ.powersetCard q).filter fun Q : Finset V ↦
        ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j).card : ℝ) / ((Fintype.card V).choose q : ℝ) := by
    have hcardR : (leaveH.card : ℝ) ≤
        (((Finset.univ.powersetCard q).filter fun Q : Finset V ↦
          ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j).card : ℝ) := by exact_mod_cast hleave_le
    exact hreal_bound.trans (div_le_div_of_nonneg_right hcardR hden_pos.le)
  refine ⟨hreal_bound', ?_⟩
  have hexp := prod_falling_le_exp hk_lt hq
  linarith

/-- Probabilistic Bollobás set-pair inequality (both falling-factorial and exponential lower
bounds) for a family of disjoint set-pairs `A_i ∩ B_i = ∅` with `|A_i| + |B_i| ≤ m` and
`n > m.choose (m / 2)`. -/
theorem probabilistic_bollobas {α : Type*} [DecidableEq α] {n m q : ℕ}
    {A B : Fin n → Finset α} (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcard : ∀ i, (A i).card + (B i).card ≤ m)
    (hn : m.choose (m / 2) < n) (hq : q ≤ n) :
    let k := n - m.choose (m / 2)
    1 - (∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))) - (q : ℝ) / n ≤
      ((crossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) ∧
    1 - Real.exp (- ((q : ℝ) * (k + 1)) / n) - (q : ℝ) / n ≤
      ((crossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) := by
  classical
  let G : Digraph (Fin n) := ⟨fun i j ↦ i ≠ j ∧ A i ∩ B j ⊆ B i⟩
  have hGloop : G.IsLoopless := fun i h ↦ h.1 rfl
  have hk_act : n - m.choose (m / 2) ≤ (outActiveFinset G).card := by
    by_contra hlt
    have hlt' : (outActiveFinset G).card < n - m.choose (m / 2) := by omega
    let S : Finset (Fin n) := Finset.univ \ outActiveFinset G
    have hScard : m.choose (m / 2) < S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hbol := bollobas_combinatorial_lemma (α := α) (n := S.card) (m := m)
      (A := fun r ↦ A (e r).1) (B := fun r ↦ B (e r).1)
      (fun r ↦ hdisj (e r).1) (fun r ↦ hcard (e r).1)
      (fun r₁ r₂ hne ↦ by
        have hnot_act : (e r₁).1 ∉ outActiveFinset G :=
          (Finset.mem_sdiff.mp (e r₁).2).2
        rw [mem_outActiveFinset_iff, isOutActive_iff] at hnot_act
        push Not at hnot_act
        have hne_val : (e r₁).1 ≠ (e r₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
        intro hsub
        exact hnot_act (e r₂).1 ⟨hne_val, hsub⟩)
    omega
  have hk_lt : n - m.choose (m / 2) < Fintype.card (Fin n) := by
    have hpos : 1 ≤ m.choose (m / 2) := Nat.choose_pos (Nat.div_le_self m 2)
    rw [Fintype.card_fin]; omega
  have hprob := prob_leaving_edge_of_le_card_outActive hGloop hk_act hk_lt
    (q := q) (by rw [Fintype.card_fin]; exact hq)
  have hfilter_eq : (Finset.univ.powersetCard q).filter (fun Q : Finset (Fin n) ↦
      ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j) = crossingEventFinset A B q := by
    ext Q; simp only [Finset.mem_filter, crossingEventFinset_def, G, and_congr_right_iff]
    intro _
    refine ⟨fun ⟨i, hi, j, hj, _, hsub⟩ ↦ ⟨i, hi, j, hj, hsub⟩,
      fun ⟨i, hi, j, hj, hsub⟩ ↦ ⟨i, hi, j, hj, fun hij ↦ hj (hij ▸ hi), hsub⟩⟩
  rw [Fintype.card_fin, hfilter_eq] at hprob
  exact hprob

/-- Exponential-bound form of the probabilistic Bollobás set-pair inequality. -/
theorem probabilistic_bollobas_exp {α : Type*} [DecidableEq α] {n m q : ℕ}
    {A B : Fin n → Finset α} (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcard : ∀ i, (A i).card + (B i).card ≤ m)
    (hn : m.choose (m / 2) < n) (hq : q ≤ n) :
    1 - Real.exp (- ((q : ℝ) * (n - m.choose (m / 2) + 1)) / n) - (q : ℝ) / n ≤
      ((crossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) := by
  have h := (probabilistic_bollobas hdisj hcard hn hq).2
  have hle : m.choose (m / 2) ≤ n := hn.le
  rwa [Nat.cast_sub hle] at h

/-- Skew probabilistic Bollobás set-pair inequality (both falling-factorial and exponential lower
bounds) for disjoint subsets `A_i, B_i ⊆ Fin m` with `n > (m + 1) * m.choose (m / 2)`. -/
theorem skew_probabilistic_bollobas {n m q : ℕ}
    {A B : Fin n → Finset (Fin m)} (hdisj : ∀ i, Disjoint (A i) (B i))
    (hn : (m + 1) * m.choose (m / 2) < n) (hq : q ≤ n) :
    let k := n - (m + 1) * m.choose (m / 2)
    1 - (∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))) - (q : ℝ) / n ≤
      ((skewCrossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) ∧
    1 - Real.exp (- ((q : ℝ) * (k + 1)) / n) - (q : ℝ) / n ≤
      ((skewCrossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) := by
  classical
  let G : Digraph (Fin n) := ⟨fun i j ↦ i < j ∧ A i ∩ B j ⊆ B i⟩
  have hGloop : G.IsLoopless := fun i h ↦ (lt_irrefl i) h.1
  have hk_act : n - (m + 1) * m.choose (m / 2) ≤ (outActiveFinset G).card := by
    by_contra hlt
    have hlt' : (outActiveFinset G).card < n - (m + 1) * m.choose (m / 2) := by omega
    let S : Finset (Fin n) := Finset.univ \ outActiveFinset G
    have hScard : (m + 1) * m.choose (m / 2) < S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
    have hskew := skew_combinatorial_lemma_fin (n := S.card) (m := m)
      (A := fun r ↦ A (e r).1) (B := fun r ↦ B (e r).1)
      (fun r ↦ hdisj (e r).1)
      (fun r₁ r₂ hlt_r ↦ by
        have hnot_act : (e r₁).1 ∉ outActiveFinset G :=
          (Finset.mem_sdiff.mp (e r₁).2).2
        rw [mem_outActiveFinset_iff, isOutActive_iff] at hnot_act
        push Not at hnot_act
        have hlt_val : (e r₁).1 < (e r₂).1 := e.strictMono hlt_r
        intro hsub
        exact hnot_act (e r₂).1 ⟨hlt_val, hsub⟩)
    omega
  have hk_lt : n - (m + 1) * m.choose (m / 2) < Fintype.card (Fin n) := by
    have hpos : 1 ≤ (m + 1) * m.choose (m / 2) :=
      Nat.mul_pos (by omega) (Nat.choose_pos (Nat.div_le_self m 2))
    rw [Fintype.card_fin]; omega
  have hprob := prob_leaving_edge_of_le_card_outActive hGloop hk_act hk_lt
    (q := q) (by rw [Fintype.card_fin]; exact hq)
  have hfilter_eq : (Finset.univ.powersetCard q).filter (fun Q : Finset (Fin n) ↦
      ∃ i ∈ Q, ∃ j ∉ Q, G.Adj i j) = skewCrossingEventFinset A B q := by
    ext Q; simp only [Finset.mem_filter, skewCrossingEventFinset_def, G]
  rw [Fintype.card_fin, hfilter_eq] at hprob
  exact hprob

/-- Exponential-bound form of the skew probabilistic Bollobás set-pair inequality. -/
theorem skew_probabilistic_bollobas_exp {n m q : ℕ}
    {A B : Fin n → Finset (Fin m)} (hdisj : ∀ i, Disjoint (A i) (B i))
    (hn : (m + 1) * m.choose (m / 2) < n) (hq : q ≤ n) :
    1 - Real.exp (- ((q : ℝ) * (n - (m + 1) * m.choose (m / 2) + 1)) / n) - (q : ℝ) / n ≤
      ((skewCrossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) := by
  have h := (skew_probabilistic_bollobas hdisj hn hq).2
  have hle : (m + 1) * m.choose (m / 2) ≤ n := hn.le
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

/-- Canonical uniform probability measure `ProbabilityTheory.uniformOn` over all `q`-element
subsets `Q ∈ powersetCard q univ` of `Fin n`. -/
noncomputable def uniformPowersetMeasure (n q : ℕ) : MeasureTheory.Measure (Finset (Fin n)) :=
  ProbabilityTheory.uniformOn
    (((Finset.univ : Finset (Fin n)).powersetCard q : Finset (Finset (Fin n))) :
      Set (Finset (Fin n)))

lemma uniformPowersetMeasure_def (n q : ℕ) :
    uniformPowersetMeasure n q =
      ProbabilityTheory.uniformOn
        (((Finset.univ : Finset (Fin n)).powersetCard q : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))) := rfl

/-- When `q ≤ n`, `uniformPowersetMeasure n q` is a probability measure. -/
theorem isProbabilityMeasure_uniformPowersetMeasure {n q : ℕ} (hq : q ≤ n) :
    MeasureTheory.IsProbabilityMeasure (uniformPowersetMeasure n q) := by
  rw [uniformPowersetMeasure_def]
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  obtain ⟨S, -, hScard⟩ :=
    Finset.exists_subset_card_eq (by simpa using hq : q ≤ (Finset.univ : Finset (Fin n)).card)
  exact ⟨S, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩)⟩

/-- Evaluation of `(uniformPowersetMeasure n q).real` on the crossing event `{Q | ∃ i ∈ Q, ∃ j ∉ Q,
A i ∩ B j ⊆ B i}` equals `((crossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ)`. -/
theorem uniformPowersetMeasure_crossingEvent {α : Type*} [DecidableEq α] {n q : ℕ}
    (A B : Fin n → Finset α) :
    (uniformPowersetMeasure n q).real
        {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, A i ∩ B j ⊆ B i} =
      ((crossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) := by
  let s : Finset (Finset (Fin n)) := Finset.univ.powersetCard q
  let E : Set (Finset (Fin n)) := {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, A i ∩ B j ⊆ B i}
  have hinter :
      (s : Set (Finset (Fin n))) ∩ E = (crossingEventFinset A B q : Set (Finset (Fin n))) := by
    ext Q; simp [s, E, crossingEventFinset_def]
  have hmeas : uniformPowersetMeasure n q E =
      ((crossingEventFinset A B q).card : ENNReal) / (n.choose q : ENNReal) := by
    rw [uniformPowersetMeasure_def, ← ProbabilityTheory.uniformOn_inter_self s.finite_toSet,
      hinter, ProbabilityTheory.uniformOn_apply_finset]
    have hsub : s ∩ crossingEventFinset A B q = crossingEventFinset A B q :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [MeasureTheory.measureReal_def, hmeas,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Evaluation of `(uniformPowersetMeasure n q).real` on the skew crossing event
`{Q | ∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i}` equals
`((skewCrossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ)`. -/
theorem uniformPowersetMeasure_skewCrossingEvent {α : Type*} [DecidableEq α] {n q : ℕ}
    (A B : Fin n → Finset α) :
    (uniformPowersetMeasure n q).real
        {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i} =
      ((skewCrossingEventFinset A B q).card : ℝ) / (n.choose q : ℝ) := by
  let s : Finset (Finset (Fin n)) := Finset.univ.powersetCard q
  let E : Set (Finset (Fin n)) :=
    {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i}
  have hinter :
      (s : Set (Finset (Fin n))) ∩ E = (skewCrossingEventFinset A B q : Set (Finset (Fin n))) := by
    ext Q; simp [s, E, skewCrossingEventFinset_def]
  have hmeas : uniformPowersetMeasure n q E =
      ((skewCrossingEventFinset A B q).card : ENNReal) / (n.choose q : ENNReal) := by
    rw [uniformPowersetMeasure_def, ← ProbabilityTheory.uniformOn_inter_self s.finite_toSet,
      hinter, ProbabilityTheory.uniformOn_apply_finset]
    have hsub : s ∩ skewCrossingEventFinset A B q = skewCrossingEventFinset A B q :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [MeasureTheory.measureReal_def, hmeas,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Measure-theoretic formulation of the probabilistic Bollobás set-pair inequality using
`ProbabilityTheory.uniformOn` (`uniformPowersetMeasure n q`). -/
theorem probabilistic_bollobas_uniformOn {α : Type*} [DecidableEq α] {n m q : ℕ}
    {A B : Fin n → Finset α} (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcard : ∀ i, (A i).card + (B i).card ≤ m)
    (hn : m.choose (m / 2) < n) (hq : q ≤ n) :
    let k := n - m.choose (m / 2)
    1 - (∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))) - (q : ℝ) / n ≤
      (uniformPowersetMeasure n q).real
        {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, A i ∩ B j ⊆ B i} ∧
    1 - Real.exp (- ((q : ℝ) * (k + 1)) / n) - (q : ℝ) / n ≤
      (uniformPowersetMeasure n q).real
        {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, A i ∩ B j ⊆ B i} := by
  rw [uniformPowersetMeasure_crossingEvent A B]
  exact probabilistic_bollobas hdisj hcard hn hq

/-- Measure-theoretic formulation of the skew probabilistic Bollobás set-pair inequality using
`ProbabilityTheory.uniformOn` (`uniformPowersetMeasure n q`). -/
theorem skew_probabilistic_bollobas_uniformOn {n m q : ℕ}
    {A B : Fin n → Finset (Fin m)} (hdisj : ∀ i, Disjoint (A i) (B i))
    (hn : (m + 1) * m.choose (m / 2) < n) (hq : q ≤ n) :
    let k := n - (m + 1) * m.choose (m / 2)
    1 - (∏ i ∈ Finset.range (k + 1), (((n : ℝ) - q - i) / (n - i))) - (q : ℝ) / n ≤
      (uniformPowersetMeasure n q).real
        {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i} ∧
    1 - Real.exp (- ((q : ℝ) * (k + 1)) / n) - (q : ℝ) / n ≤
      (uniformPowersetMeasure n q).real
        {Q : Finset (Fin n) | ∃ i ∈ Q, ∃ j ∉ Q, i < j ∧ A i ∩ B j ⊆ B i} := by
  rw [uniformPowersetMeasure_skewCrossingEvent A B]
  exact skew_probabilistic_bollobas hdisj hn hq

end ProbabilisticBollobas

/-! ### Section 3: Non-Degenerate Intended-Domain Witnesses -/

section Witnesses
/-- Non-degenerate witness showing the hypotheses of `extremal_digraph_bounds` are jointly
satisfied on a non-star, non-cycle mixed functional digraph (`C_2 ⊔ P_2` on `5` vertices with
`4` arcs, `1 < arcCount < card`). -/
theorem extremal_witness_exists :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V),
      G.IsLoopless ∧ IsFunctional G ∧ 1 < G.arcCount ∧ G.arcCount < Fintype.card V := by
  let G : Digraph (Fin 2 ⊕ Fin 3) := (cycleDigraph 2).sum (vertexRootedPath 2)
  have hloop : G.IsLoopless := by
    rintro (u | v) h
    exacts [isLoopless_cycleDigraph 2 u h, isLoopless_vertexRootedPath 2 v h]
  have hfunc : IsFunctional G :=
    isFunctional_sum_iff.mpr ⟨isFunctional_cycleDigraph 2, isFunctional_vertexRootedPath 2⟩
  have harc : G.arcCount = 4 := by
    rw [Digraph.arcCount_sum, arcCount_cycleDigraph_of_two_le le_rfl, arcCount_vertexRootedPath]
  exact ⟨Fin 2 ⊕ Fin 3, inferInstance, G, hloop, hfunc, by omega, by simp [harc]⟩

/-- Non-degenerate witness showing the hypotheses of `probabilistic_bollobas` are jointly
satisfied on `m = 2, n = 6, q = 2` with non-empty, non-constant set-pairs and a strictly positive
exponential lower bound. -/
theorem probabilistic_bollobas_witness_exists :
    ∃ (n m q : ℕ) (A B : Fin n → Finset (Fin m)),
      (∀ i, (A i).Nonempty ∧ (B i).Nonempty) ∧ (∃ i j, A i ≠ A j) ∧
      (∀ i, Disjoint (A i) (B i)) ∧ (∀ i, (A i).card + (B i).card ≤ m) ∧
      m.choose (m / 2) < n ∧ q ≤ n ∧
      0 < 1 - Real.exp (- ((q : ℝ) * (n - m.choose (m / 2) + 1)) / n) - (q : ℝ) / n := by
  let A : Fin 6 → Finset (Fin 2) := fun i ↦ if i.val % 2 = 0 then {0} else {1}
  let B : Fin 6 → Finset (Fin 2) := fun i ↦ if i.val % 2 = 0 then {1} else {0}
  have hne : ∀ i : Fin 6, (A i).Nonempty ∧ (B i).Nonempty := by decide
  have hnc : ∃ i j : Fin 6, A i ≠ A j := ⟨0, 1, by decide⟩
  have hdisj : ∀ i : Fin 6, Disjoint (A i) (B i) := by decide
  have hcard : ∀ i : Fin 6, (A i).card + (B i).card ≤ 2 := by decide
  have hn : (2 : ℕ).choose (2 / 2) < 6 := by decide
  have hpos : (0 : ℝ) <
      1 - Real.exp (- ((2 : ℝ) * ((6 : ℕ) - ((2 : ℕ).choose (2 / 2) : ℕ) + 1)) / (6 : ℕ)) -
        (2 : ℝ) / (6 : ℕ) := by
    have hval : (2 : ℕ).choose (2 / 2) = 2 := by decide
    rw [hval]
    have hexp_lt : Real.exp (- ((2 : ℝ) * (6 - 2 + 1)) / 6) < 2 / 3 := by
      have h1 : (- ((2 : ℝ) * (6 - 2 + 1)) / 6) = -(5 / 3 : ℝ) := by norm_num
      rw [h1]
      have h2 : Real.exp (-(5 / 3 : ℝ)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
      have h3 : Real.exp (-1) < 1 / 2 := by
        have hgt := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        rw [Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
      linarith
    push_cast; linarith
  exact ⟨6, 2, 2, A, B, hne, hnc, hdisj, hcard, hn, by omega, hpos⟩

/-- Non-degenerate witness showing the hypotheses of `skew_probabilistic_bollobas` are jointly
satisfied on `m = 2, n = 10, q = 2` (`10 > 6 = (2 + 1) * choose 2 1`) with non-empty, non-constant
set-pairs and a strictly positive exponential lower bound. -/
theorem skew_probabilistic_bollobas_witness_exists :
    ∃ (n m q : ℕ) (A B : Fin n → Finset (Fin m)),
      (∀ i, (A i).Nonempty ∧ (B i).Nonempty) ∧ (∃ i j, A i ≠ A j) ∧
      (∀ i, Disjoint (A i) (B i)) ∧ (m + 1) * m.choose (m / 2) < n ∧ q ≤ n ∧
      0 < 1 - Real.exp (- ((q : ℝ) * (n - (m + 1) * m.choose (m / 2) + 1)) / n) -
        (q : ℝ) / n := by
  let A : Fin 10 → Finset (Fin 2) := fun i ↦ if i.val % 2 = 0 then {0} else {1}
  let B : Fin 10 → Finset (Fin 2) := fun i ↦ if i.val % 2 = 0 then {1} else {0}
  have hne : ∀ i : Fin 10, (A i).Nonempty ∧ (B i).Nonempty := by decide
  have hnc : ∃ i j : Fin 10, A i ≠ A j := ⟨0, 1, by decide⟩
  have hdisj : ∀ i : Fin 10, Disjoint (A i) (B i) := by decide
  have hn : (2 + 1) * (2 : ℕ).choose (2 / 2) < 10 := by decide
  have hpos : (0 : ℝ) <
      1 - Real.exp (- ((2 : ℝ) * ((10 : ℕ) - (2 + 1) * ((2 : ℕ).choose (2 / 2) : ℕ) + 1)) /
        (10 : ℕ)) - (2 : ℝ) / (10 : ℕ) := by
    have hval : (2 : ℕ).choose (2 / 2) = 2 := by decide
    rw [hval]
    have hexp_lt : Real.exp (- ((2 : ℝ) * (10 - (2 + 1) * 2 + 1)) / 10) < 4 / 5 := by
      have h1 : (- ((2 : ℝ) * (10 - (2 + 1) * 2 + 1)) / 10) = -1 := by norm_num
      rw [h1]
      have h2 : Real.exp (-1) < 1 / 2 := by
        have hgt := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        rw [Real.exp_neg]
        exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
      linarith
    push_cast; linarith
  exact ⟨10, 2, 2, A, B, hne, hnc, hdisj, hn, by omega, hpos⟩

end Witnesses
end Papers.arxiv_2608_27145
