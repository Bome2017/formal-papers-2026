module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2602_12494.RadiusValueTreePartition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity, Symmetry, and Unimodality of Radius-Value Tree Sums

This module formalizes Corollary 1 and the resulting $\mathrm{CH}_2$-basis positivity properties
from Section 5 of Mario DeFranco, *"On recurrence relations arising from NRS(2) applied to a cubic
polynomial"* (`arXiv:2602.12494v1`), under standard Lean axioms.

Starting from the centered-path partition $\mathrm{Paths}_n$ of $\mathrm{RV}_{n;2}^+$ and the
path-reflection involution $\iota$ (`Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos`) on
$\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$, we construct the recursive sign-reversing,
value-preserving involution `Papers.arxiv_2602_12494.PlaneTernaryTree.badTreeInv` on the
complement $W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$ and deduce the cancellation
identity $E(n) = \sum_{T \in \mathrm{RV}_{n;2}^+} \tilde{h}_{\mathrm{val}(T)}$. Expressing the
root-value multiplicities $c_m$ (`Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff`) in terms
of the centered-path partition yields the symmetric interval expansion of $E(n)$ together with
strict positivity, reflection symmetry about $2^{n + 1}$, and unimodality of $c_{2k}$. Finally,
applying the ring homomorphism $L : \tilde{\mathrm{CH}}_2 \to \mathrm{CH}_2$ yields the positive
combinatorial expansion of $L(E(n))$ over $\mathrm{RV}_{n;2}'$, as well as nonnegativity of all
$h_m$-coefficients and strict positivity of the top-degree $h_m$-coefficients for both $L(E(n))$
and $L(S_{-1}(E(n)))$.

## Main declarations

* `Papers.arxiv_2602_12494.PlaneTernaryTree.badTreeInv`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_badTreeInv`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.badTreeInv_mem_sdiff`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.badTreeInv_badTreeInv_of_mem_sdiff`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.sgn_badTreeInv_of_mem_sdiff`: the value-preserving,
  sign-reversing involution on $W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.sum_sdiff_rvTwoPosSet_eq_zero`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_eq_sum_rvTwoPosSet`: cancellation of $W_n$
  in $E(n)$ and reduction of $E(n)$ to an unsigned sum over $\mathrm{RV}_{n;2}^+$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_add_eq_card_filter_rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_eq_sum_Icc`: root-value multiplicities
  $c_m$ on $\mathrm{RV}_{n;2}^+$, their centered-path counting formula, and the expansion
  $E(n) = \sum_{k = 2^n - r(n)}^{2^n + r(n)} c_{2k} \tilde{h}_{2k}$ with $r(n) = 3^n - 2^n$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_eq_zero_of_odd`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_eq_zero_of_lt`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_eq_zero_of_gt`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_pos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_symm`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_ge_succ`: parity support, sharp support
  bounds, strict positivity, symmetry, and unimodality of $c_{2k}$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.projL_treeSumE_eq_sum_rvTwoPrimeSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.projL_treeSumE_ne_of_ne`, and
`Papers.arxiv_2602_12494.PlaneTernaryTree.exists_counterexample_unshifted_exponent_rvTwoPrimeSet`:
  the $\mathrm{CH}_2$ projection formula
  $L(E(n)) = \sum_{T \in \mathrm{RV}_{n;2}'} h_{\mathrm{val}(T)}$ and concrete witnesses for the
  subscript and exponent conventions in $\mathrm{RV}_{n;2}'$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_treeSumE_nonneg`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_treeSumE_top_pos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_shift_neg_one_treeSumE_nonneg`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_shift_neg_one_treeSumE_top_pos`:
  nonnegativity of all $\mathrm{CH}_2$-basis coefficients and strict positivity of the top-degree
  coefficients $h_{2 \cdot 3^n}$ in $L(E(n))$ and $h_{2 \cdot 3^n - 1}$ in
  $L(S_{-1}(E(n)))$.

## Source correspondence

* Section 5, Corollary 1 (`\label{c partition}`, `arXiv:2602.12494v1`,
  lines 878–938):
  * Sign-reversing involution on $W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$
    (`arXiv:2602.12494v1`, lines 897–925):
    `Papers.arxiv_2602_12494.PlaneTernaryTree.badTreeInv`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.badTreeInv_mem_sdiff`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.badTreeInv_badTreeInv_of_mem_sdiff`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.sgn_badTreeInv_of_mem_sdiff`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.sum_sdiff_rvTwoPosSet_eq_zero`.
  * Equation `\eqref{E sum +}` (`arXiv:2602.12494v1`, line 880):
    `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_eq_sum_rvTwoPosSet`.
  * Interval expansion (`arXiv:2602.12494v1`, lines 881–883):
    `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_eq_sum_Icc`.
  * Corollary 1(i)–(iii) (`arXiv:2602.12494v1`, lines 885–890 and 927–932):
    `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_pos`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_symm`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosCoeff_ge_succ`.
  * Equation `\eqref{sum prime}` (`arXiv:2602.12494v1`, lines 893 and 933–937):
    `Papers.arxiv_2602_12494.PlaneTernaryTree.projL_treeSumE_eq_sum_rvTwoPrimeSet`.
  * $\mathrm{CH}_2$-basis positivity of $L(E(n))$ and $L(S_{-1}(E(n)))$ (`arXiv:2602.12494v1`,
    lines 608 and 630–632):
    `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_treeSumE_nonneg`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_treeSumE_top_pos`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_shift_neg_one_treeSumE_nonneg`,
    `Papers.arxiv_2602_12494.PlaneTernaryTree.coeff_projL_shift_neg_one_treeSumE_top_pos`.

## Formalization Notes

* Section 5, Corollary 1, Eq. `\eqref{sum prime}` (`arXiv:2602.12494v1`, line 893) and Section 5,
  proof of Theorem 2 (`arXiv:2602.12494v1`, line 824):
  1. In Eq. `\eqref{sum prime}` (`arXiv:2602.12494v1`, line 893), the summation set on the
     right-hand side of $L(E(n)) = \sum_{T \in \mathrm{RV}_{n;2}'} h_{\mathrm{val}(T)}$ is printed
     with subscript $N$ as $\mathrm{RV}_{N;2}'$ (carried over from the induction parameter $N$ in
     the preceding proof of Theorem 2) rather than $\mathrm{RV}_{n;2}'$; distinct heights produce
     distinct elements $L(E(n)) \in \mathrm{CH}_2$
     (`Papers.arxiv_2602_12494.PlaneTernaryTree.projL_treeSumE_ne_of_ne`).
  2. On line 824 (`arXiv:2602.12494v1`), the set $\mathrm{RV}_{N;2}'$ obtained by omitting the
     $\iota$-paired negative-value vertices from $\mathrm{RV}_{N;2}^+$ is printed with exponent
     $2^n$ as $\{T_2 \in \mathrm{RV}_{N;2}^+ : \mathrm{val}(T_2) \ge \max(\mathrm{rad}(T_2) - 2^n,
     0)\}$ rather than $2^{N + 1}$ (matching Definition 6 on line 562, where range-determiner
     subtrees at height $k$ satisfy $\mathrm{val}(T_2) \ge \max(\mathrm{rad}(T_2) - 2^{k + 1}, 0)$,
     and lines 808–812, where $\mathrm{val}(T_2) = 2^{N + 1} - j < 0$ reflects to
     $-2^{N + 1} + j - 2 < \mathrm{rad}(T_2) - 2^{N + 1}$). Using the unshifted power $2^n$ in
     place of $2^{n + 1}$ at $n = 2$ excludes every root-value-$0$ tree in $\mathrm{RV}_{2;2}^+$
     (each of which has index $-8$ and radius at least $8$, so $\max(\mathrm{rad}(T) - 4, 0) \ge 4
     > 0$), giving $h_0$-coefficient $0$ on the right-hand side whereas $L(E(2))$ has strictly
     positive $h_0$-coefficient (see
`Papers.arxiv_2602_12494.PlaneTernaryTree.exists_counterexample_unshifted_exponent_rvTwoPrimeSet`
     ).
-/

public section

namespace Papers.arxiv_2602_12494

namespace PlaneTernaryTree

section BadTreeInvolution

private lemma mem_rvTwoSet_succ_node_iff {n : ℕ} {l : ℤ} {T₁ T₂ T₃ : PlaneTernaryTree ℤ} :
    node l T₁ T₂ T₃ ∈ rvTwoSet (n + 1) ↔
      Even l ∧ T₁ ∈ rvTwoSet n ∧ T₂ ∈ rvTwoSet n ∧ T₃ ∈ rvTwoSet n ∧
        |l - T₁.val - T₃.val| ≤ tau T₂.val := by
  rw [mem_rvTwoSet_iff, isRVTree_succ_node, allLeavesEq_node, mem_rvTwoSet_iff, mem_rvTwoSet_iff,
    mem_rvTwoSet_iff]
  constructor
  · rintro ⟨⟨hl, hrv₁, hrv₂, hrv₃, hb⟩, hal₁, hal₂, hal₃⟩
    exact ⟨hl, ⟨hrv₁, hal₁⟩, ⟨hrv₂, hal₂⟩, ⟨hrv₃, hal₃⟩, hb⟩
  · rintro ⟨hl, ⟨hrv₁, hal₁⟩, ⟨hrv₂, hal₂⟩, ⟨hrv₃, hal₃⟩, hb⟩
    exact ⟨⟨hl, hrv₁, hrv₂, hrv₃, hb⟩, hal₁, hal₂, hal₃⟩

private lemma mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet {n : ℕ} {l : ℤ}
    {T₁ T₂ T₃ : PlaneTernaryTree ℤ} (hRV : node l T₁ T₂ T₃ ∈ rvTwoSet (n + 1)) :
    node l T₁ T₂ T₃ ∈ rvTwoPosSet (n + 1) ↔
      T₁ ∈ rvTwoPosSet n ∧ T₂ ∈ rvTwoPosSet n ∧ T₃ ∈ rvTwoPosSet n ∧
        T₂ ∈ rvTwoPrimeSet n := by
  rw [rvTwoPosSet_succ, Finset.mem_filter, rvTwoPosStep_node_iff, mem_rvTwoPrimeSet_iff]
  exact ⟨fun ⟨_, h₁, h₂, h₃, hm⟩ ↦ ⟨h₁, h₂, h₃, h₂, hm⟩,
    fun ⟨h₁, _, h₃, h₂, hm⟩ ↦ ⟨hRV, h₁, h₂, h₃, hm⟩⟩

/-- Recursive sign-reversing involution on the complement
$W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$, acting on the leftmost minimal-height
subtree outside $\mathrm{RV}_{k;2}^+$ by applying `PlaneTernaryTree.iotaPos` to its middle
range-determiner child. -/
noncomputable def badTreeInv : ℕ → PlaneTernaryTree ℤ → PlaneTernaryTree ℤ
  | 0, T => T
  | _ + 1, .leaf l => .leaf l
  | n + 1, .node l T₁ T₂ T₃ =>
    if T₁ ∉ rvTwoPosSet n then
      .node l (badTreeInv n T₁) T₂ T₃
    else if T₂ ∉ rvTwoPosSet n then
      .node l T₁ (badTreeInv n T₂) T₃
    else if T₃ ∉ rvTwoPosSet n then
      .node l T₁ T₂ (badTreeInv n T₃)
    else
      .node l T₁ (iotaPos n T₂) T₃

/-- Recursive case-split formula for `PlaneTernaryTree.badTreeInv`. -/
theorem badTreeInv_def (n : ℕ) (T : PlaneTernaryTree ℤ) :
    badTreeInv n T = match n, T with
      | 0, T => T
      | _ + 1, .leaf l => .leaf l
      | m + 1, .node l T₁ T₂ T₃ =>
        if T₁ ∉ rvTwoPosSet m then
          .node l (badTreeInv m T₁) T₂ T₃
        else if T₂ ∉ rvTwoPosSet m then
          .node l T₁ (badTreeInv m T₂) T₃
        else if T₃ ∉ rvTwoPosSet m then
          .node l T₁ T₂ (badTreeInv m T₃)
        else
          .node l T₁ (iotaPos m T₂) T₃ := by
  cases n <;> cases T <;> rfl

@[simp, grind =]
theorem badTreeInv_zero (T : PlaneTernaryTree ℤ) : badTreeInv 0 T = T := by rfl

@[simp, grind =]
theorem badTreeInv_succ_leaf (n : ℕ) (l : ℤ) : badTreeInv (n + 1) (.leaf l) = .leaf l := by rfl

/-- Unfolding formula for `PlaneTernaryTree.badTreeInv` on internal nodes at height `n + 1`. -/
theorem badTreeInv_succ_node (n : ℕ) (l : ℤ) (T₁ T₂ T₃ : PlaneTernaryTree ℤ) :
    badTreeInv (n + 1) (.node l T₁ T₂ T₃) =
      if T₁ ∉ rvTwoPosSet n then
        .node l (badTreeInv n T₁) T₂ T₃
      else if T₂ ∉ rvTwoPosSet n then
        .node l T₁ (badTreeInv n T₂) T₃
      else if T₃ ∉ rvTwoPosSet n then
        .node l T₁ T₂ (badTreeInv n T₃)
      else
        .node l T₁ (iotaPos n T₂) T₃ := by rfl

/-- `PlaneTernaryTree.badTreeInv` preserves the root value of every plane ternary tree. -/
@[simp, grind =]
theorem val_badTreeInv (n : ℕ) (T : PlaneTernaryTree ℤ) : (badTreeInv n T).val = T.val := by
  cases n with
  | zero => rfl
  | succ n =>
    cases T with
    | leaf l => rfl
    | node l T₁ T₂ T₃ =>
      rw [badTreeInv_succ_node]
      split_ifs <;> rfl

/-- `PlaneTernaryTree.badTreeInv` maps $W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$ into
itself. -/
theorem badTreeInv_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoSet n \ rvTwoPosSet n) :
    badTreeInv n T ∈ rvTwoSet n \ rvTwoPosSet n := by
  induction n generalizing T with
  | zero => simp [rvTwoPosSet_zero] at hT
  | succ n ih =>
    rcases Finset.mem_sdiff.mp hT with ⟨hRV, hNotPos⟩
    cases T with
    | leaf l =>
      exfalso
      exact not_isRVTree_succ_leaf n l (mem_rvTwoSet_iff.mp hRV).1
    | node l T₁ T₂ T₃ =>
      rcases mem_rvTwoSet_succ_node_iff.mp hRV with ⟨hl, h₁, h₂, h₃, hbound⟩
      rw [badTreeInv_succ_node]
      by_cases hp₁ : T₁ ∉ rvTwoPosSet n
      · rw [ite_eq_left hp₁]
        rcases Finset.mem_sdiff.mp (ih (Finset.mem_sdiff.mpr ⟨h₁, hp₁⟩)) with ⟨h₁', hp₁'⟩
        have hRV' : node l (badTreeInv n T₁) T₂ T₃ ∈ rvTwoSet (n + 1) := by
          rw [mem_rvTwoSet_succ_node_iff, val_badTreeInv]
          exact ⟨hl, h₁', h₂, h₃, hbound⟩
        refine Finset.mem_sdiff.mpr ⟨hRV', ?_⟩
        rw [mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet hRV']
        exact fun h ↦ hp₁' h.1
      · rw [ite_eq_right hp₁]
        by_cases hp₂ : T₂ ∉ rvTwoPosSet n
        · rw [ite_eq_left hp₂]
          rcases Finset.mem_sdiff.mp (ih (Finset.mem_sdiff.mpr ⟨h₂, hp₂⟩)) with ⟨h₂', hp₂'⟩
          have hRV' : node l T₁ (badTreeInv n T₂) T₃ ∈ rvTwoSet (n + 1) := by
            rw [mem_rvTwoSet_succ_node_iff, val_badTreeInv]
            exact ⟨hl, h₁, h₂', h₃, hbound⟩
          refine Finset.mem_sdiff.mpr ⟨hRV', ?_⟩
          rw [mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet hRV']
          exact fun h ↦ hp₂' h.2.1
        · rw [ite_eq_right hp₂]
          by_cases hp₃ : T₃ ∉ rvTwoPosSet n
          · rw [ite_eq_left hp₃]
            rcases Finset.mem_sdiff.mp (ih (Finset.mem_sdiff.mpr ⟨h₃, hp₃⟩)) with ⟨h₃', hp₃'⟩
            have hRV' : node l T₁ T₂ (badTreeInv n T₃) ∈ rvTwoSet (n + 1) := by
              rw [mem_rvTwoSet_succ_node_iff, val_badTreeInv]
              exact ⟨hl, h₁, h₂, h₃', hbound⟩
            refine Finset.mem_sdiff.mpr ⟨hRV', ?_⟩
            rw [mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet hRV']
            exact fun h ↦ hp₃' h.2.2.1
          · rw [ite_eq_right hp₃]
            push Not at hp₁ hp₂ hp₃
            have hNotPrm : T₂ ∉ rvTwoPrimeSet n := fun hPrm ↦
              hNotPos ((mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet hRV).mpr ⟨hp₁, hp₂, hp₃, hPrm⟩)
            have hSdiff₂ : T₂ ∈ rvTwoPosSet n \ rvTwoPrimeSet n :=
              Finset.mem_sdiff.mpr ⟨hp₂, hNotPrm⟩
            rcases Finset.mem_sdiff.mp (iotaPos_mem_sdiff hSdiff₂) with ⟨hPosIota, hNotPrmIota⟩
            have hRV' : node l T₁ (iotaPos n T₂) T₃ ∈ rvTwoSet (n + 1) := by
              rw [mem_rvTwoSet_succ_node_iff, tau_val_iotaPos hSdiff₂]
              exact ⟨hl, h₁, rvTwoPosSet_subset_rvTwoSet n hPosIota, h₃, hbound⟩
            refine Finset.mem_sdiff.mpr ⟨hRV', ?_⟩
            rw [mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet hRV']
            exact fun h ↦ hNotPrmIota h.2.2.2

/-- `PlaneTernaryTree.badTreeInv` is an involution on
$W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$. -/
theorem badTreeInv_badTreeInv_of_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoSet n \ rvTwoPosSet n) :
    badTreeInv n (badTreeInv n T) = T := by
  induction n generalizing T with
  | zero => simp [rvTwoPosSet_zero] at hT
  | succ n ih =>
    rcases Finset.mem_sdiff.mp hT with ⟨hRV, hNotPos⟩
    cases T with
    | leaf l =>
      exfalso
      exact not_isRVTree_succ_leaf n l (mem_rvTwoSet_iff.mp hRV).1
    | node l T₁ T₂ T₃ =>
      rcases mem_rvTwoSet_succ_node_iff.mp hRV with ⟨-, h₁, h₂, h₃, -⟩
      rw [badTreeInv_succ_node]
      by_cases hp₁ : T₁ ∉ rvTwoPosSet n
      · rw [ite_eq_left hp₁]
        have hs₁ : T₁ ∈ rvTwoSet n \ rvTwoPosSet n := Finset.mem_sdiff.mpr ⟨h₁, hp₁⟩
        have hp₁' : badTreeInv n T₁ ∉ rvTwoPosSet n :=
          (Finset.mem_sdiff.mp (badTreeInv_mem_sdiff hs₁)).2
        rw [badTreeInv_succ_node, ite_eq_left hp₁', ih hs₁]
      · rw [ite_eq_right hp₁]
        by_cases hp₂ : T₂ ∉ rvTwoPosSet n
        · rw [ite_eq_left hp₂]
          have hs₂ : T₂ ∈ rvTwoSet n \ rvTwoPosSet n := Finset.mem_sdiff.mpr ⟨h₂, hp₂⟩
          have hp₂' : badTreeInv n T₂ ∉ rvTwoPosSet n :=
            (Finset.mem_sdiff.mp (badTreeInv_mem_sdiff hs₂)).2
          rw [badTreeInv_succ_node, ite_eq_right hp₁, ite_eq_left hp₂', ih hs₂]
        · rw [ite_eq_right hp₂]
          by_cases hp₃ : T₃ ∉ rvTwoPosSet n
          · rw [ite_eq_left hp₃]
            have hs₃ : T₃ ∈ rvTwoSet n \ rvTwoPosSet n := Finset.mem_sdiff.mpr ⟨h₃, hp₃⟩
            have hp₃' : badTreeInv n T₃ ∉ rvTwoPosSet n :=
              (Finset.mem_sdiff.mp (badTreeInv_mem_sdiff hs₃)).2
            rw [badTreeInv_succ_node, ite_eq_right hp₁, ite_eq_right hp₂,
              ite_eq_left hp₃', ih hs₃]
          · rw [ite_eq_right hp₃]
            have hp₁_pos : T₁ ∈ rvTwoPosSet n := not_not.mp hp₁
            have hp₂_pos : T₂ ∈ rvTwoPosSet n := not_not.mp hp₂
            have hp₃_pos : T₃ ∈ rvTwoPosSet n := not_not.mp hp₃
            have hNotPrm : T₂ ∉ rvTwoPrimeSet n := fun hPrm ↦
              hNotPos ((mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet hRV).mpr
                ⟨hp₁_pos, hp₂_pos, hp₃_pos, hPrm⟩)
            have hPosIota : iotaPos n T₂ ∈ rvTwoPosSet n :=
              (Finset.mem_sdiff.mp (iotaPos_mem_sdiff (Finset.mem_sdiff.mpr ⟨hp₂_pos, hNotPrm⟩))).1
            rw [badTreeInv_succ_node, ite_eq_right hp₁,
              ite_eq_right (not_not.mpr hPosIota), ite_eq_right hp₃, iotaPos_iotaPos]

/-- `PlaneTernaryTree.badTreeInv` reverses tree sign $\mathrm{sgn}(T)$ on
$W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$. -/
theorem sgn_badTreeInv_of_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoSet n \ rvTwoPosSet n) :
    (badTreeInv n T).sgn = -T.sgn := by
  induction n generalizing T with
  | zero => simp [rvTwoPosSet_zero] at hT
  | succ n ih =>
    rcases Finset.mem_sdiff.mp hT with ⟨hRV, hNotPos⟩
    cases T with
    | leaf l =>
      exfalso
      exact not_isRVTree_succ_leaf n l (mem_rvTwoSet_iff.mp hRV).1
    | node l T₁ T₂ T₃ =>
      rcases mem_rvTwoSet_succ_node_iff.mp hRV with ⟨-, h₁, h₂, h₃, -⟩
      rw [badTreeInv_succ_node]
      by_cases hp₁ : T₁ ∉ rvTwoPosSet n
      · rw [ite_eq_left hp₁, sgn_node, sgn_node, ih (Finset.mem_sdiff.mpr ⟨h₁, hp₁⟩)]
        ring
      · rw [ite_eq_right hp₁]
        by_cases hp₂ : T₂ ∉ rvTwoPosSet n
        · rw [ite_eq_left hp₂, sgn_node, sgn_node, val_badTreeInv,
            ih (Finset.mem_sdiff.mpr ⟨h₂, hp₂⟩)]
          ring
        · rw [ite_eq_right hp₂]
          by_cases hp₃ : T₃ ∉ rvTwoPosSet n
          · rw [ite_eq_left hp₃, sgn_node, sgn_node, ih (Finset.mem_sdiff.mpr ⟨h₃, hp₃⟩)]
            ring
          · rw [ite_eq_right hp₃]
            push Not at hp₁ hp₂ hp₃
            have hNotPrm : T₂ ∉ rvTwoPrimeSet n := fun hPrm ↦
              hNotPos ((mem_rvTwoPosSet_succ_node_of_mem_rvTwoSet hRV).mpr ⟨hp₁, hp₂, hp₃, hPrm⟩)
            have hSdiff₂ : T₂ ∈ rvTwoPosSet n \ rvTwoPrimeSet n :=
              Finset.mem_sdiff.mpr ⟨hp₂, hNotPrm⟩
            have hPosIota : iotaPos n T₂ ∈ rvTwoPosSet n :=
              (Finset.mem_sdiff.mp (iotaPos_mem_sdiff hSdiff₂)).1
            rw [sgn_node, sgn_node, sign_val_add_one_iotaPos hSdiff₂,
              sgn_eq_one_of_mem_rvTwoPosSet hPosIota, sgn_eq_one_of_mem_rvTwoPosSet hp₂]
            ring

private lemma badTreeInv_ne_self_of_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoSet n \ rvTwoPosSet n) :
    badTreeInv n T ≠ T := by
  intro hEq
  have hsgn := sgn_badTreeInv_of_mem_sdiff hT
  rw [hEq] at hsgn
  have hunit := (mem_rvTwoSet_iff.mp (Finset.sdiff_subset hT)).1.sgn_eq_one_or_neg_one
  rcases hunit with h1 | hm1 <;> omega

/-- The signed sum of $\mathrm{sgn}(T) \tilde{h}_{\mathrm{val}(T)}$ over the complement
$W_n = \mathrm{RV}_{n;2} \setminus \mathrm{RV}_{n;2}^+$ vanishes identically. -/
theorem sum_sdiff_rvTwoPosSet_eq_zero (n : ℕ) :
    ∑ T ∈ rvTwoSet n \ rvTwoPosSet n, T.sgn • TildeCH2.tildeH T.val = 0 := by
  refine Finset.sum_involution (fun T _ ↦ badTreeInv n T)
    (fun T hT ↦ ?_) (fun T hT _ ↦ badTreeInv_ne_self_of_mem_sdiff hT)
    (fun T hT ↦ badTreeInv_mem_sdiff hT) (fun T hT ↦ badTreeInv_badTreeInv_of_mem_sdiff hT)
  rw [sgn_badTreeInv_of_mem_sdiff hT, val_badTreeInv, neg_smul, add_neg_cancel]

/-- Cancellation formula $E(n) = \sum_{T \in \mathrm{RV}_{n;2}^+} \tilde{h}_{\mathrm{val}(T)}$
reducing the signed tree sum over $\mathrm{RV}_{n;2}$ to an unsigned sum over
$\mathrm{RV}_{n;2}^+$. -/
theorem treeSumE_eq_sum_rvTwoPosSet (n : ℕ) :
    treeSumE n = ∑ T ∈ rvTwoPosSet n, TildeCH2.tildeH T.val := by
  rw [treeSumE_def, ← Finset.sum_sdiff (rvTwoPosSet_subset_rvTwoSet n),
    sum_sdiff_rvTwoPosSet_eq_zero, zero_add]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [sgn_eq_one_of_mem_rvTwoPosSet hT, one_smul]

end BadTreeInvolution

section PosCoeffAndPartition

/-- The root-value multiplicity $c_m = |\{T \in \mathrm{RV}_{n;2}^+ : \mathrm{val}(T) = m\}|$ on
$\mathrm{RV}_{n;2}^+$. -/
def rvPosCoeff (n : ℕ) (m : ℤ) : ℕ :=
  ((rvTwoPosSet n).filter fun T ↦ T.val = m).card

/-- Definitional expansion of `PlaneTernaryTree.rvPosCoeff`. -/
theorem rvPosCoeff_def (n : ℕ) (m : ℤ) :
    rvPosCoeff n m = ((rvTwoPosSet n).filter fun T ↦ T.val = m).card := by rfl

/-- The $\tilde{h}_m$-coefficient of $E(n)$ equals the positive-tree multiplicity `rvPosCoeff n m`.
-/
theorem coeff_treeSumE (n : ℕ) (m : ℤ) : (treeSumE n).coeff m = (rvPosCoeff n m : ℤ) := by
  rw [treeSumE_eq_sum_rvTwoPosSet, TildeCH2.coeff_sum, rvPosCoeff_def, Finset.card_filter]
  simp only [TildeCH2.coeff_tildeH, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma card_filter_vertexSet_eq_ite {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) (j : ℤ) :
    (P.vertexSet.filter fun T ↦ T.val = (2 : ℤ) ^ (n + 1) + j).card =
      if j ∈ CenteredPath.indexSet P.rad then 1 else 0 := by
  have hmem_rv : ∀ {T : PlaneTernaryTree ℤ}, T ∈ P.vertexSet → T ∈ rvTwoSet n := fun hTP ↦
    rvTwoPosSet_subset_rvTwoSet n
      (biUnion_rvPosPaths_vertexSet n ▸ Finset.mem_biUnion.mpr ⟨P, hP, hTP⟩)
  split_ifs with hj
  · rcases CenteredPath.exists_hasVertexAt_of_mem_indexSet hj with ⟨T₀, hT₀⟩
    have hfilt : P.vertexSet.filter (fun T ↦ T.val = (2 : ℤ) ^ (n + 1) + j) = {T₀} := by
      ext T
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hTP, hval⟩
        have hind : T.ind = j := by
          rw [ind_of_mem_rvTwoSet (hmem_rv hTP), hval]; ring
        exact CenteredPath.hasVertexAt_unique_val
          (hind ▸ hasVertexAt_ind_of_mem_rvPosPaths hP hTP) hT₀
      · intro hEq
        rw [hEq]
        have hTP₀ : T₀ ∈ P.vertexSet := CenteredPath.hasVertexAt_imp_mem_vertexSet hT₀
        have hind₀ : T₀.ind = j := ind_eq_of_mem_rvPosPaths_hasVertexAt hP hT₀
        rw [ind_of_mem_rvTwoSet (hmem_rv hTP₀)] at hind₀
        exact ⟨hTP₀, by omega⟩
    rw [hfilt, Finset.card_singleton]
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun T hTP hval ↦ hj ?_)
    have hind : T.ind = j := by
      rw [ind_of_mem_rvTwoSet (hmem_rv hTP), hval]; ring
    exact hind ▸ CenteredPath.hasVertexAt_imp_mem_indexSet
      (hasVertexAt_ind_of_mem_rvPosPaths hP hTP)

/-- Centered-path counting formula for `PlaneTernaryTree.rvPosCoeff`: the number of trees in
$\mathrm{RV}_{n;2}^+$ of root value $2^{n + 1} + j$ equals the number of paths $P \in
\mathrm{Paths}_n$ whose centered index set contains $j$. -/
theorem rvPosCoeff_add_eq_card_filter_rvPosPaths (n : ℕ) (j : ℤ) :
    rvPosCoeff n ((2 : ℤ) ^ (n + 1) + j) =
      ((rvPosPaths n).filter fun P ↦ j ∈ CenteredPath.indexSet P.rad).card := by
  classical
  rw [rvPosCoeff_def, ← biUnion_rvPosPaths_vertexSet n, Finset.filter_biUnion]
  have hdisj : (rvPosPaths n : Set (CenteredPath (PlaneTernaryTree ℤ))).PairwiseDisjoint
      (fun P ↦ P.vertexSet.filter fun T ↦ T.val = (2 : ℤ) ^ (n + 1) + j) :=
    fun P hP Q hQ hne ↦
      (pairwiseDisjoint_rvPosPaths_vertexSet n hP hQ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_biUnion hdisj, Finset.card_filter]
  exact Finset.sum_congr rfl fun P hP ↦ card_filter_vertexSet_eq_ite hP j

private lemma two_mul_mem_indexSet_iff_of_mem_rvPosPaths {n : ℕ}
    {P : CenteredPath (PlaneTernaryTree ℤ)} (hP : P ∈ rvPosPaths n) (m : ℤ) :
    2 * m ∈ CenteredPath.indexSet P.rad ↔ |2 * m| ≤ (P.rad : ℤ) := by
  rw [CenteredPath.mem_indexSet_iff, abs_le]
  constructor
  · exact fun ⟨hlo, hhi, _⟩ ↦ ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    rcases even_rad_of_mem_rvPosPaths hP with ⟨r, hr⟩
    exact ⟨hlo, hhi, ⟨m + (r : ℤ), by omega⟩⟩

private lemma rvPosCoeff_two_mul_eq_card_filter_abs_le (n : ℕ) (k : ℤ) :
    rvPosCoeff n (2 * k) =
      ((rvPosPaths n).filter fun P ↦ |2 * (k - (2 : ℤ) ^ n)| ≤ (P.rad : ℤ)).card := by
  classical
  rw [show (2 : ℤ) * k = (2 : ℤ) ^ (n + 1) + 2 * (k - (2 : ℤ) ^ n) by ring,
    rvPosCoeff_add_eq_card_filter_rvPosPaths]
  congr 1
  exact Finset.filter_congr fun P hP ↦
    two_mul_mem_indexSet_iff_of_mem_rvPosPaths hP (k - (2 : ℤ) ^ n)

private lemma rad_le_of_mem_rvPosPaths {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) :
    (P.rad : ℤ) ≤ 2 * ((3 : ℤ) ^ n - (2 : ℤ) ^ n) := by
  have hmem_idx : (P.rad : ℤ) ∈ CenteredPath.indexSet P.rad :=
    CenteredPath.mem_indexSet_iff.mpr ⟨by omega, le_refl _, ⟨P.rad, by omega⟩⟩
  rcases CenteredPath.exists_hasVertexAt_of_mem_indexSet hmem_idx with ⟨T, hT⟩
  have hTP : T ∈ P.vertexSet := CenteredPath.hasVertexAt_imp_mem_vertexSet hT
  have hRV : T ∈ rvTwoSet n :=
    rvTwoPosSet_subset_rvTwoSet n
      (biUnion_rvPosPaths_vertexSet n ▸ Finset.mem_biUnion.mpr ⟨P, hP, hTP⟩)
  have hind : T.ind = (P.rad : ℤ) := ind_eq_of_mem_rvPosPaths_hasVertexAt hP hT
  rw [ind_of_mem_rvTwoSet hRV] at hind
  have hv : T.val ≤ 2 * (3 : ℤ) ^ n := val_le_of_mem_rvTwoSet hRV
  have hpow : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
  omega

private lemma exists_mem_rvPosPaths_rad_eq_max (n : ℕ) :
    ∃ P ∈ rvPosPaths n, (P.rad : ℤ) = 2 * ((3 : ℤ) ^ n - (2 : ℤ) ^ n) := by
  have hmax : maxRVTree n ∈ rvTwoPosSet n := maxRVTree_mem_rvTwoPosSet n
  rw [← biUnion_rvPosPaths_vertexSet n, Finset.mem_biUnion] at hmax
  rcases hmax with ⟨P, hP, hTP⟩
  exact ⟨P, hP, (rad_eq_of_mem_rvPosPaths hP hTP).trans (rad_maxRVTree n)⟩

private lemma rvPosCoeff_le_of_abs_le {n : ℕ} {a b : ℤ}
    (hab : |b - (2 : ℤ) ^ n| ≤ |a - (2 : ℤ) ^ n|) :
    rvPosCoeff n (2 * a) ≤ rvPosCoeff n (2 * b) := by
  classical
  rw [rvPosCoeff_two_mul_eq_card_filter_abs_le, rvPosCoeff_two_mul_eq_card_filter_abs_le]
  refine Finset.card_le_card fun P hP ↦ ?_
  rw [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, ?_⟩
  have h2a : |2 * (a - (2 : ℤ) ^ n)| = 2 * |a - (2 : ℤ) ^ n| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  have h2b : |2 * (b - (2 : ℤ) ^ n)| = 2 * |b - (2 : ℤ) ^ n| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  have hle := hP.2
  omega

/-- Every odd integer `m` has multiplicity `rvPosCoeff n m = 0` in $\mathrm{RV}_{n;2}^+$. -/
theorem rvPosCoeff_eq_zero_of_odd {n : ℕ} {m : ℤ} (hm : ¬Even m) : rvPosCoeff n m = 0 := by
  rw [rvPosCoeff_def]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun T hT hval ↦ hm ?_)
  exact hval ▸ (mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n hT)).1.even_val

/-- `rvPosCoeff n (2 * k)` vanishes below the lower support bound $2^n - (3^n - 2^n)$. -/
theorem rvPosCoeff_eq_zero_of_lt {n : ℕ} {k : ℤ}
    (hk : k < (2 : ℤ) ^ n - ((3 : ℤ) ^ n - (2 : ℤ) ^ n)) :
    rvPosCoeff n (2 * k) = 0 := by
  classical
  rw [rvPosCoeff_two_mul_eq_card_filter_abs_le]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun P hP hle ↦ ?_)
  have hrad := rad_le_of_mem_rvPosPaths hP
  rw [abs_le] at hle
  omega

/-- `rvPosCoeff n (2 * k)` vanishes above the upper support bound $2^n + (3^n - 2^n)$. -/
theorem rvPosCoeff_eq_zero_of_gt {n : ℕ} {k : ℤ}
    (hk : (2 : ℤ) ^ n + ((3 : ℤ) ^ n - (2 : ℤ) ^ n) < k) :
    rvPosCoeff n (2 * k) = 0 := by
  classical
  rw [rvPosCoeff_two_mul_eq_card_filter_abs_le]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun P hP hle ↦ ?_)
  have hrad := rad_le_of_mem_rvPosPaths hP
  rw [abs_le] at hle
  omega

/-- Interval expansion $E(n) = \sum_{k = 2^n - r(n)}^{2^n + r(n)} c_{2k} \tilde{h}_{2k}$ with
$r(n) = 3^n - 2^n$ and $c_{2k} = \mathrm{rvPosCoeff}(n, 2k)$. -/
theorem treeSumE_eq_sum_Icc (n : ℕ) :
    treeSumE n =
      ∑ k ∈ Finset.Icc ((2 : ℤ) ^ n - ((3 : ℤ) ^ n - (2 : ℤ) ^ n))
          ((2 : ℤ) ^ n + ((3 : ℤ) ^ n - (2 : ℤ) ^ n)),
        (rvPosCoeff n (2 * k) : ℤ) • TildeCH2.tildeH (2 * k) := by
  ext m
  rw [coeff_treeSumE, TildeCH2.coeff_sum]
  by_cases hm : Even m
  · rcases hm with ⟨k, rfl⟩
    rw [show k + k = 2 * k by ring]
    set lo := (2 : ℤ) ^ n - ((3 : ℤ) ^ n - (2 : ℤ) ^ n)
    set hi := (2 : ℤ) ^ n + ((3 : ℤ) ^ n - (2 : ℤ) ^ n)
    by_cases hk : k ∈ Finset.Icc lo hi
    · rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [TildeCH2.coeff_tildeH, show 2 * j ≠ 2 * k by omega])
        (fun hnot ↦ absurd hk hnot)]
      simp [TildeCH2.coeff_tildeH]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjk : j ≠ k := fun heq ↦ hk (heq ▸ hj)
        simp [TildeCH2.coeff_tildeH, show 2 * j ≠ 2 * k by omega]]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hlt | hgt
      · simp [rvPosCoeff_eq_zero_of_lt hlt]
      · simp [rvPosCoeff_eq_zero_of_gt hgt]
  · rw [rvPosCoeff_eq_zero_of_odd hm, Nat.cast_zero, eq_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : 2 * k ≠ m := fun heq ↦ hm ⟨k, by omega⟩
    simp [TildeCH2.coeff_tildeH, hne]

/-- Strict positivity of the even multiplicities $c_{2k}$ across the entire support interval
$2^n - (3^n - 2^n) \le k \le 2^n + (3^n - 2^n)$. -/
theorem rvPosCoeff_pos {n : ℕ} {k : ℤ}
    (hlo : (2 : ℤ) ^ n - ((3 : ℤ) ^ n - (2 : ℤ) ^ n) ≤ k)
    (hhi : k ≤ (2 : ℤ) ^ n + ((3 : ℤ) ^ n - (2 : ℤ) ^ n)) :
    0 < rvPosCoeff n (2 * k) := by
  classical
  rw [rvPosCoeff_two_mul_eq_card_filter_abs_le, Finset.card_pos]
  rcases exists_mem_rvPosPaths_rad_eq_max n with ⟨P, hP, hrad⟩
  refine ⟨P, Finset.mem_filter.mpr ⟨hP, ?_⟩⟩
  rw [hrad, abs_le]
  omega

/-- Reflection symmetry $c_{2^{n + 1} - 2i} = c_{2^{n + 1} + 2i}$ of `PlaneTernaryTree.rvPosCoeff`
about $2^{n + 1}$. -/
theorem rvPosCoeff_symm (n i : ℕ) :
    rvPosCoeff n ((2 : ℤ) ^ (n + 1) - 2 * (i : ℤ)) =
      rvPosCoeff n ((2 : ℤ) ^ (n + 1) + 2 * (i : ℤ)) := by
  rw [show (2 : ℤ) ^ (n + 1) - 2 * (i : ℤ) = 2 * ((2 : ℤ) ^ n - (i : ℤ)) by ring,
    show (2 : ℤ) ^ (n + 1) + 2 * (i : ℤ) = 2 * ((2 : ℤ) ^ n + (i : ℤ)) by ring]
  have habs : |(2 : ℤ) ^ n - (i : ℤ) - (2 : ℤ) ^ n| =
      |(2 : ℤ) ^ n + (i : ℤ) - (2 : ℤ) ^ n| := by
    rw [show (2 : ℤ) ^ n - (i : ℤ) - (2 : ℤ) ^ n = -(i : ℤ) by ring,
      show (2 : ℤ) ^ n + (i : ℤ) - (2 : ℤ) ^ n = (i : ℤ) by ring, abs_neg]
  exact le_antisymm (rvPosCoeff_le_of_abs_le habs.symm.le) (rvPosCoeff_le_of_abs_le habs.le)

/-- Unimodality $c_{2^{n + 1} - 2i - 2} \le c_{2^{n + 1} - 2i}$ of `PlaneTernaryTree.rvPosCoeff`
descending away from the central value $2^{n + 1}$. -/
theorem rvPosCoeff_ge_succ (n i : ℕ) :
    rvPosCoeff n ((2 : ℤ) ^ (n + 1) - 2 * (i : ℤ) - 2) ≤
      rvPosCoeff n ((2 : ℤ) ^ (n + 1) - 2 * (i : ℤ)) := by
  rw [show (2 : ℤ) ^ (n + 1) - 2 * (i : ℤ) - 2 = 2 * ((2 : ℤ) ^ n - (i : ℤ) - 1) by ring,
    show (2 : ℤ) ^ (n + 1) - 2 * (i : ℤ) = 2 * ((2 : ℤ) ^ n - (i : ℤ)) by ring]
  refine rvPosCoeff_le_of_abs_le ?_
  rw [show (2 : ℤ) ^ n - (i : ℤ) - (2 : ℤ) ^ n = -(i : ℤ) by ring,
    show (2 : ℤ) ^ n - (i : ℤ) - 1 - (2 : ℤ) ^ n = -((i : ℤ) + 1) by ring,
    abs_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg i),
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ (i : ℤ) + 1)]
  omega

end PosCoeffAndPartition

section ProjectionAndCH2Positivity

/-- Projection identity $L(E(n)) = \sum_{T \in \mathrm{RV}_{n;2}'} h_{\mathrm{val}(T)}$ in
$\mathrm{CH}_2$. -/
theorem projL_treeSumE_eq_sum_rvTwoPrimeSet (n : ℕ) :
    TildeCH2.projL (treeSumE n) = ∑ T ∈ rvTwoPrimeSet n, CH2.h T.val.toNat := by
  rw [treeSumE_eq_sum_rvTwoPosSet, TildeCH2.projL_sum,
    ← Finset.sum_sdiff (rvTwoPrimeSet_subset_rvTwoPosSet n)]
  have hsdiff :
      ∑ T ∈ rvTwoPosSet n \ rvTwoPrimeSet n, TildeCH2.projL (TildeCH2.tildeH T.val) = 0 := by
    refine Finset.sum_involution (fun T _ ↦ iotaPos n T)
      (fun T hT ↦ ?_) (fun T hT _ ↦ iotaPos_ne_self hT)
      (fun T hT ↦ iotaPos_mem_sdiff hT) (fun T _ ↦ iotaPos_iotaPos n T)
    rw [val_iotaPos hT, TildeCH2.projL_tildeH, TildeCH2.projL_tildeH, tau_neg_sub_two,
      show -T.val - 2 + 1 = -(T.val + 1) by ring, Int.sign_neg, neg_smul, add_neg_cancel]
  rw [hsdiff, zero_add]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hnn : 0 ≤ T.val := val_nonneg_of_mem_rvTwoPrimeSet hT
  rw [TildeCH2.projL_tildeH, tau_of_nonneg hnn, Int.sign_eq_one_of_pos (by omega), one_smul]

/-- Counterexample witnessing that replacing the shifted exponent $2^{n + 1}$ by $2^n$ in the
defining condition of `rvTwoPrimeSet` fails already at $n = 2$: the unshifted sum has
$h_0$-coefficient $0$, whereas $L(E(2))$ has strictly positive $h_0$-coefficient. -/
theorem exists_counterexample_unshifted_exponent_rvTwoPrimeSet :
    (∑ T ∈ (rvTwoPosSet 2).filter (fun T ↦ max (T.rad - (2 : ℤ) ^ 2) 0 ≤ T.val),
        CH2.h T.val.toNat).coeff 0 = 0 ∧
      0 < (TildeCH2.projL (treeSumE 2)).coeff 0 ∧
      (TildeCH2.projL (treeSumE 2)).coeff 0 ≠
        (∑ T ∈ (rvTwoPosSet 2).filter (fun T ↦ max (T.rad - (2 : ℤ) ^ 2) 0 ≤ T.val),
          CH2.h T.val.toNat).coeff 0 ∧
      TildeCH2.projL (treeSumE 2) ≠
        ∑ T ∈ (rvTwoPosSet 2).filter (fun T ↦ max (T.rad - (2 : ℤ) ^ 2) 0 ≤ T.val),
          CH2.h T.val.toNat := by
  have hrhs :
      (∑ T ∈ (rvTwoPosSet 2).filter (fun T ↦ max (T.rad - (2 : ℤ) ^ 2) 0 ≤ T.val),
          CH2.h T.val.toNat).coeff 0 = 0 := by
    rw [CH2.coeff_sum]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rcases Finset.mem_filter.mp hT with ⟨hPos, hge⟩
    rw [CH2.coeff_h]
    refine ite_eq_right fun h0 ↦ ?_
    have hval0 : T.val = 0 := by omega
    have hmemP : T ∈ (rvPosPaths 2).biUnion CenteredPath.vertexSet :=
      (biUnion_rvPosPaths_vertexSet 2).symm ▸ hPos
    rcases Finset.mem_biUnion.mp hmemP with ⟨P, hP, hTP⟩
    have hlo : -(P.rad : ℤ) ≤ T.ind :=
      (CenteredPath.mem_indexSet_iff.mp
        (CenteredPath.hasVertexAt_imp_mem_indexSet
          (hasVertexAt_ind_of_mem_rvPosPaths hP hTP))).1
    have hind : T.ind = -8 := by
      rw [ind_of_mem_rvTwoSet (rvTwoPosSet_subset_rvTwoSet 2 hPos), hval0]; norm_num
    have hrad : (P.rad : ℤ) = T.rad := rad_eq_of_mem_rvPosPaths hP hTP
    omega
  have hlhs : 0 < (TildeCH2.projL (treeSumE 2)).coeff 0 := by
    let L : PlaneTernaryTree ℤ := .leaf 2
    have hL_pos : L ∈ rvTwoPosSet 0 := by
      rw [rvTwoPosSet_zero, rvTwoSet_zero]; exact Finset.mem_singleton_self _
    have hL_prm : L ∈ rvTwoPrimeSet 0 := by
      rw [mem_rvTwoPrimeSet_iff]; refine ⟨hL_pos, ?_⟩
      rw [rad_leaf, val_leaf]; norm_num
    let S₂ : PlaneTernaryTree ℤ := .node 2 L L L
    have hS₂_pos : S₂ ∈ rvTwoPosSet 1 := by
      rw [mem_rvTwoPosSet_succ_node_iff]
      refine ⟨hL_pos, hL_prm, hL_pos, ?_⟩
      rw [val_leaf, CenteredPath.mem_indexSet_iff]
      exact ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
    have hS₂_ind : S₂.ind = -2 := by
      rw [ind_def, val_node, height_node, height_leaf]; norm_num
    have hS₂_rad : S₂.rad = 2 := by
      rw [rad_node, radPair_def, rad_leaf, ind_leaf_two, val_leaf,
        tau_of_nonneg (by norm_num), CenteredPath.rho_eq_max, CenteredPath.rho_eq_max]
      norm_num
    let S₄ : PlaneTernaryTree ℤ := .node 4 L L L
    have hS₄_pos : S₄ ∈ rvTwoPosSet 1 := by
      rw [mem_rvTwoPosSet_succ_node_iff]
      refine ⟨hL_pos, hL_prm, hL_pos, ?_⟩
      rw [val_leaf, CenteredPath.mem_indexSet_iff]
      exact ⟨by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
    have hS₄_rad : S₄.rad = 2 := by
      rw [rad_node, radPair_def, rad_leaf, ind_leaf_two, val_leaf,
        tau_of_nonneg (by norm_num), CenteredPath.rho_eq_max, CenteredPath.rho_eq_max]
      norm_num
    have hS₄_prm : S₄ ∈ rvTwoPrimeSet 1 := by
      rw [mem_rvTwoPrimeSet_iff]; refine ⟨hS₄_pos, ?_⟩
      rw [hS₄_rad, val_node]; norm_num
    let T₀ : PlaneTernaryTree ℤ := .node 0 S₂ S₄ S₂
    have hT₀_pos : T₀ ∈ rvTwoPosSet 2 := by
      rw [mem_rvTwoPosSet_succ_node_iff]
      refine ⟨hS₂_pos, hS₄_prm, hS₂_pos, ?_⟩
      rw [val_node, val_node, CenteredPath.mem_indexSet_iff]
      exact ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
    have hT₀_rad : T₀.rad = 8 := by
      rw [rad_node, radPair_def, hS₂_rad, hS₂_ind, val_node, val_node,
        tau_of_nonneg (by norm_num), CenteredPath.rho_eq_max, CenteredPath.rho_eq_max]
      norm_num
    have hT₀_prm : T₀ ∈ rvTwoPrimeSet 2 := by
      rw [mem_rvTwoPrimeSet_iff]; refine ⟨hT₀_pos, ?_⟩
      rw [hT₀_rad, val_node]; norm_num
    rw [projL_treeSumE_eq_sum_rvTwoPrimeSet, CH2.coeff_sum]
    have hle : (CH2.h T₀.val.toNat).coeff 0 ≤
        ∑ T ∈ rvTwoPrimeSet 2, (CH2.h T.val.toNat).coeff 0 :=
      Finset.single_le_sum (f := fun T ↦ (CH2.h T.val.toNat).coeff 0)
        (fun T _ ↦ by rw [CH2.coeff_h]; split_ifs <;> norm_num) hT₀_prm
    have h1 : (CH2.h T₀.val.toNat).coeff 0 = 1 := by rw [val_node, CH2.coeff_h]; rfl
    omega
  have hne_coeff :
      (TildeCH2.projL (treeSumE 2)).coeff 0 ≠
        (∑ T ∈ (rvTwoPosSet 2).filter (fun T ↦ max (T.rad - (2 : ℤ) ^ 2) 0 ≤ T.val),
          CH2.h T.val.toNat).coeff 0 := by omega
  exact ⟨hrhs, hlhs, hne_coeff, fun hEq ↦ hne_coeff (congrArg (fun x ↦ x.coeff 0) hEq)⟩

/-- Every $h_m$-coefficient of $L(E(n)) \in \mathrm{CH}_2$ is nonnegative. -/
theorem coeff_projL_treeSumE_nonneg (n m : ℕ) :
    0 ≤ (TildeCH2.projL (treeSumE n)).coeff m := by
  rw [projL_treeSumE_eq_sum_rvTwoPrimeSet, CH2.coeff_sum]
  exact Finset.sum_nonneg fun T _ ↦ by rw [CH2.coeff_h]; split_ifs <;> norm_num

/-- The top-degree $h_{2 \cdot 3^n}$-coefficient of $L(E(n)) \in \mathrm{CH}_2$ is strictly
positive. -/
theorem coeff_projL_treeSumE_top_pos (n : ℕ) :
    0 < (TildeCH2.projL (treeSumE n)).coeff (2 * 3 ^ n) := by
  have hle3 : (2 : ℤ) ^ n ≤ (3 : ℤ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 3) n
  have hpow2 : 0 ≤ (2 : ℤ) ^ n := by positivity
  have hmax_prm : maxRVTree n ∈ rvTwoPrimeSet n := by
    rw [mem_rvTwoPrimeSet_iff]
    refine ⟨maxRVTree_mem_rvTwoPosSet n, ?_⟩
    rw [rad_maxRVTree, val_maxRVTree,
      show 2 * ((3 : ℤ) ^ n - (2 : ℤ) ^ n) - (2 : ℤ) ^ (n + 1) =
        2 * (3 : ℤ) ^ n - 4 * (2 : ℤ) ^ n by ring]
    omega
  rw [projL_treeSumE_eq_sum_rvTwoPrimeSet, CH2.coeff_sum]
  have hle : (CH2.h (maxRVTree n).val.toNat).coeff (2 * 3 ^ n) ≤
      ∑ T ∈ rvTwoPrimeSet n, (CH2.h T.val.toNat).coeff (2 * 3 ^ n) :=
    Finset.single_le_sum (f := fun T ↦ (CH2.h T.val.toNat).coeff (2 * 3 ^ n))
      (fun T _ ↦ by rw [CH2.coeff_h]; split_ifs <;> norm_num) hmax_prm
  have htop : (maxRVTree n).val.toNat = 2 * 3 ^ n := by
    rw [val_maxRVTree, show (2 : ℤ) * (3 : ℤ) ^ n = ((2 * 3 ^ n : ℕ) : ℤ) by push_cast; rfl,
      Int.toNat_natCast]
  rw [htop, CH2.coeff_h, ite_eq_left rfl] at hle
  omega

/-- Distinct heights $m \ne n$ yield distinct projections $L(E(m)) \ne L(E(n))$ in $\mathrm{CH}_2$.
-/
theorem projL_treeSumE_ne_of_ne {m n : ℕ} (hmn : m ≠ n) :
    TildeCH2.projL (treeSumE m) ≠ TildeCH2.projL (treeSumE n) := by
  suffices hlt : ∀ {a b : ℕ}, a < b →
      TildeCH2.projL (treeSumE a) ≠ TildeCH2.projL (treeSumE b) by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt h
    · exact (hlt h).symm
  intro a b hab hEq
  have hpos := coeff_projL_treeSumE_top_pos b
  rw [← hEq, projL_treeSumE_eq_sum_rvTwoPrimeSet, CH2.coeff_sum] at hpos
  have hzero : ∑ T ∈ rvTwoPrimeSet a, (CH2.h T.val.toNat).coeff (2 * 3 ^ b) = 0 := by
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hv : T.val ≤ 2 * (3 : ℤ) ^ a :=
      val_le_of_mem_rvTwoSet
        (rvTwoPosSet_subset_rvTwoSet a (rvTwoPrimeSet_subset_rvTwoPosSet a hT))
    have hpow : (3 : ℤ) ^ a < (3 : ℤ) ^ b := by
      exact_mod_cast Nat.pow_lt_pow_right (by omega : 1 < 3) hab
    have hlt_nat : T.val.toNat < 2 * 3 ^ b := by
      have hv' : (T.val.toNat : ℤ) < ((2 * 3 ^ b : ℕ) : ℤ) := by
        push_cast
        have hnn : 0 ≤ T.val := val_nonneg_of_mem_rvTwoPrimeSet hT
        rw [Int.toNat_of_nonneg hnn]
        omega
      exact_mod_cast hv'
    rw [CH2.coeff_h, ite_eq_right (Nat.ne_of_lt hlt_nat)]
  omega

private lemma coeff_projL_tildeH_sub_one_of_even {u : ℤ} (hu : Even u) (m : ℕ) :
    (TildeCH2.projL (TildeCH2.tildeH (u - 1))).coeff m =
      (if u = (m : ℤ) + 1 then 1 else 0) - (if u = -(m : ℤ) - 1 then 1 else 0) := by
  rcases hu with ⟨k, rfl⟩
  rcases lt_trichotomy k 0 with hklt | rfl | hkgt
  · have hlt : k + k - 1 < -1 := by omega
    rw [TildeCH2.projL_tildeH, tau_of_lt_neg_one hlt, Int.sign_eq_neg_one_of_neg (by omega),
      neg_one_smul, CH2.coeff_neg, CH2.coeff_h,
      ite_eq_right (by omega : k + k ≠ (m : ℤ) + 1), zero_sub]
    congr 1
    by_cases h : (-(k + k - 1) - 2).toNat = m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · simp [TildeCH2.projL_tildeH, show (0 : ℤ) ≠ (m : ℤ) + 1 by omega,
      show (0 : ℤ) ≠ -(m : ℤ) - 1 by omega]
  · have hnn : 0 ≤ k + k - 1 := by omega
    rw [TildeCH2.projL_tildeH, tau_of_nonneg hnn, Int.sign_eq_one_of_pos (by omega),
      one_smul, CH2.coeff_h, ite_eq_right (by omega : k + k ≠ -(m : ℤ) - 1), sub_zero]
    by_cases h : (k + k - 1).toNat = m
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Difference formula for the $h_m$-coefficient of $L(S_{-1}(E(n))) \in \mathrm{CH}_2$ in terms of
`PlaneTernaryTree.rvPosCoeff`. -/
theorem coeff_projL_shift_neg_one_treeSumE_eq_sub (n m : ℕ) :
    (TildeCH2.projL (TildeCH2.shift (-1) (treeSumE n))).coeff m =
      (rvPosCoeff n ((m : ℤ) + 1) : ℤ) - (rvPosCoeff n (-(m : ℤ) - 1) : ℤ) := by
  rw [treeSumE_eq_sum_rvTwoPosSet, map_sum, TildeCH2.projL_sum, CH2.coeff_sum]
  have hcongr :
      ∑ T ∈ rvTwoPosSet n,
          (TildeCH2.projL (TildeCH2.shift (-1) (TildeCH2.tildeH T.val))).coeff m =
        ∑ T ∈ rvTwoPosSet n,
          ((if T.val = (m : ℤ) + 1 then (1 : ℤ) else 0) -
            (if T.val = -(m : ℤ) - 1 then (1 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [TildeCH2.shift_tildeH, show T.val + (-1 : ℤ) = T.val - 1 by ring]
    exact coeff_projL_tildeH_sub_one_of_even
      (mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n hT)).1.even_val m
  rw [hcongr, Finset.sum_sub_distrib, rvPosCoeff_def, rvPosCoeff_def, Finset.card_filter,
    Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Every $h_m$-coefficient of $L(S_{-1}(E(n))) \in \mathrm{CH}_2$ is nonnegative. -/
theorem coeff_projL_shift_neg_one_treeSumE_nonneg (n m : ℕ) :
    0 ≤ (TildeCH2.projL (TildeCH2.shift (-1) (treeSumE n))).coeff m := by
  rw [coeff_projL_shift_neg_one_treeSumE_eq_sub]
  by_cases hm : Even ((m : ℤ) + 1)
  · rcases hm with ⟨q, hq⟩
    have hq_nn : 0 ≤ q := by omega
    have hpow_nn : 0 ≤ (2 : ℤ) ^ n := by positivity
    have habs : |q - (2 : ℤ) ^ n| ≤ |-q - (2 : ℤ) ^ n| := by
      rw [abs_le]
      have hneg : |-q - (2 : ℤ) ^ n| = q + (2 : ℤ) ^ n := by
        rw [show -q - (2 : ℤ) ^ n = -(q + (2 : ℤ) ^ n) by ring, abs_neg,
          abs_of_nonneg (by omega)]
      rw [hneg]
      exact ⟨by omega, by omega⟩
    have hle := rvPosCoeff_le_of_abs_le (n := n) habs
    rw [show 2 * q = (m : ℤ) + 1 by omega, show 2 * (-q) = -(m : ℤ) - 1 by omega] at hle
    exact sub_nonneg.mpr (Nat.cast_le.mpr hle)
  · have hm_neg : ¬Even (-(m : ℤ) - 1) := fun ⟨q, hq⟩ ↦ hm ⟨-q, by omega⟩
    rw [rvPosCoeff_eq_zero_of_odd hm, rvPosCoeff_eq_zero_of_odd hm_neg]
    norm_num

/-- The top-degree $h_{2 \cdot 3^n - 1}$-coefficient of $L(S_{-1}(E(n))) \in \mathrm{CH}_2$ is
strictly positive. -/
theorem coeff_projL_shift_neg_one_treeSumE_top_pos (n : ℕ) :
    0 < (TildeCH2.projL (TildeCH2.shift (-1) (treeSumE n))).coeff (2 * 3 ^ n - 1) := by
  have hpow3_pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by omega)
  have hle3 : (2 : ℤ) ^ n ≤ (3 : ℤ) ^ n := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : 2 ≤ 3) n
  have hpow2_pos : 0 < (2 : ℤ) ^ n := by positivity
  have hcast : ((2 * 3 ^ n - 1 : ℕ) : ℤ) = 2 * (3 : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * 3 ^ n)]
    push_cast
    rfl
  rw [coeff_projL_shift_neg_one_treeSumE_eq_sub, hcast,
    show 2 * (3 : ℤ) ^ n - 1 + 1 = 2 * (3 : ℤ) ^ n by ring,
    show -(2 * (3 : ℤ) ^ n - 1) - 1 = 2 * (-(3 : ℤ) ^ n) by ring]
  have hpos : 0 < rvPosCoeff n (2 * (3 : ℤ) ^ n) :=
    rvPosCoeff_pos (by omega) (by omega)
  have hzero : rvPosCoeff n (2 * (-(3 : ℤ) ^ n)) = 0 :=
    rvPosCoeff_eq_zero_of_lt (by omega)
  rw [hzero, Nat.cast_zero, sub_zero]
  exact Nat.cast_pos.mpr hpos

end ProjectionAndCH2Positivity

end PlaneTernaryTree

end Papers.arxiv_2602_12494

end
