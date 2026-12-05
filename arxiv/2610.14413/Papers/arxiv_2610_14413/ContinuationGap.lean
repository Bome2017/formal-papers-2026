module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihua Yu, Yanzhi Wang, Tianchi Chen,
   "Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure
   Modes", arXiv:2610.14413, https://arxiv.org/abs/2610.14413. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14413.Defs
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Analysis of the Continuation Gap and Oracle Headroom (`arXiv:2610.14413`)

This module formalizes the continuation-gap analysis (Section 2.3 and Appendix A.4) and the
label-informed development oracle optimality bound (Appendix C.3.1) from Yu, Wang, and Chen,
*Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure Modes*
(`arXiv:2610.14413`), using standard Lean axioms only.

## Main results

* `continuation_gap_eq_fixedAction_add_reallocation`, `continuation_gap_eq_minLoss_add_regret`,
  `continuation_gap_reverse_decomposition`: exact frozen-model continuation-gap decompositions.
* `abs_minLoss_sub_le`, `abs_continuation_gap_sub_regret_diff_le`, `abs_fixedActionTerm_le`,
  `abs_continuation_gap_le_of_eq_action`, `abs_reallocation_sub_regret_diff_le`: uniform-fidelity
  control of minimum losses, continuation gaps modulo regret differences, and reallocation terms.
* `sqLoss_sub_eq_inner_add_half_sq`, `abs_sqLoss_sub_le`,
  `continuation_bound_of_euclidean_output_bound`: exact Euclidean squared-loss increment identity
  and Cauchy–Schwarz uniform-fidelity bound.
* `continuation_gap_eq_zero_of_eq_inputs`, `response_match_not_sufficient_for_zero_gap`: exact
  continuation-input equality eliminates both gap terms, whereas uniform response matching alone
  does not force a zero continuation gap.
* `cost_augmented_continuation_gap_decomposition`,
  `abs_cost_augmented_continuation_gap_sub_regret_diff_le`: cost-augmented loss generalizations.
* `oracleEmpiricalLoss_eq_meanFine_add_sum_diff`, `oracle_headroom_le`, `oracle_headroom_isLeast`:
  exact optimality of selecting the $k$ smallest macro-minus-fine loss differences for the
  label-informed development oracle.
-/

namespace Papers.arxiv_2610_14413

public section

/-! ### 1. Exact continuation-gap decompositions -/

private lemma fixedActionTerm_eq {A : Type*} (ℓF ℓM : A → ℝ) (aF : A) :
    fixedActionTerm ℓF ℓM aF = ℓM aF - ℓF aF := rfl

private lemma reallocationTerm_eq {A : Type*} (ℓM : A → ℝ) (aF aM : A) :
    reallocationTerm ℓM aF aM = ℓM aM - ℓM aF := rfl

private lemma regret_eq {A : Type*} [Fintype A] [Nonempty A] (ℓ : A → ℝ) (a : A) :
    regret ℓ a = ℓ a - minLoss ℓ := rfl

private lemma sqLoss_eq {d : ℕ} (o y : EuclideanSpace ℝ (Fin d)) :
    sqLoss o y = (1 / 2 : ℝ) * ‖o - y‖ ^ 2 := rfl

/-- Exact decomposition of the continuation gap into the fixed-action replacement term and the
reallocation term. -/
public theorem continuation_gap_eq_fixedAction_add_reallocation {A : Type*}
    (ℓF ℓM : A → ℝ) (aF aM : A) :
    ℓM aM - ℓF aF = fixedActionTerm ℓF ℓM aF + reallocationTerm ℓM aF aM := by
  rw [fixedActionTerm_eq, reallocationTerm_eq]
  ring

/-- Exact decomposition of the continuation gap into the difference of offline minimum losses plus
the difference of router regrets. -/
public theorem continuation_gap_eq_minLoss_add_regret {A : Type*} [Fintype A] [Nonempty A]
    (ℓF ℓM : A → ℝ) (aF aM : A) :
    ℓM aM - ℓF aF = (minLoss ℓM - minLoss ℓF) + (regret ℓM aM - regret ℓF aF) := by
  rw [regret_eq, regret_eq]
  ring

/-- Reverse-reference exact decomposition of the continuation gap using the macro action as the
intermediate reference. -/
public theorem continuation_gap_reverse_decomposition {A : Type*}
    (ℓF ℓM : A → ℝ) (aF aM : A) :
    ℓM aM - ℓF aF = (ℓM aM - ℓF aM) + (ℓF aM - ℓF aF) := by
  ring

/-! ### 2. Uniform fidelity bounds -/

/-- Uniform pointwise loss agreement across all actions controls the difference between offline
minimum losses. -/
public theorem abs_minLoss_sub_le {A : Type*} [Fintype A] [Nonempty A]
    (ℓF ℓM : A → ℝ) {ε_ℓ : ℝ} (h : ∀ a : A, |ℓM a - ℓF a| ≤ ε_ℓ) :
    |minLoss ℓM - minLoss ℓF| ≤ ε_ℓ := by
  rw [abs_sub_le_iff]
  constructor
  · have hle : minLoss ℓM - ε_ℓ ≤ minLoss ℓF := by
      refine le_minLoss fun a ↦ ?_
      have h1 : minLoss ℓM ≤ ℓM a := minLoss_le ℓM a
      have h2 : ℓM a - ℓF a ≤ ε_ℓ := (abs_sub_le_iff.mp (h a)).1
      linarith
    linarith
  · have hle : minLoss ℓF - ε_ℓ ≤ minLoss ℓM := by
      refine le_minLoss fun a ↦ ?_
      have h1 : minLoss ℓF ≤ ℓF a := minLoss_le ℓF a
      have h2 : ℓF a - ℓM a ≤ ε_ℓ := (abs_sub_le_iff.mp (h a)).2
      linarith
    linarith

/-- Uniform loss fidelity across actions bounds the continuation gap minus the router regret
difference. -/
public theorem abs_continuation_gap_sub_regret_diff_le {A : Type*} [Fintype A] [Nonempty A]
    (ℓF ℓM : A → ℝ) (aF aM : A) {ε_ℓ : ℝ} (h : ∀ a : A, |ℓM a - ℓF a| ≤ ε_ℓ) :
    |(ℓM aM - ℓF aF) - (regret ℓM aM - regret ℓF aF)| ≤ ε_ℓ := by
  have heq : (ℓM aM - ℓF aF) - (regret ℓM aM - regret ℓF aF) = minLoss ℓM - minLoss ℓF := by
    rw [continuation_gap_eq_minLoss_add_regret ℓF ℓM aF aM]
    ring
  rw [heq]
  exact abs_minLoss_sub_le ℓF ℓM h

/-- Uniform loss fidelity bounds the fixed-action replacement term. -/
public theorem abs_fixedActionTerm_le {A : Type*}
    (ℓF ℓM : A → ℝ) (aF : A) {ε_ℓ : ℝ} (h : ∀ a : A, |ℓM a - ℓF a| ≤ ε_ℓ) :
    |fixedActionTerm ℓF ℓM aF| ≤ ε_ℓ :=
  h aF

/-- When both paths select the same action, uniform loss fidelity bounds the total continuation
gap directly. -/
public theorem abs_continuation_gap_le_of_eq_action {A : Type*}
    (ℓF ℓM : A → ℝ) {aF aM : A} (ha : aM = aF) {ε_ℓ : ℝ}
    (h : ∀ a : A, |ℓM a - ℓF a| ≤ ε_ℓ) :
    |ℓM aM - ℓF aF| ≤ ε_ℓ := by
  subst ha
  exact h aM

/-- Subtracting the fixed-action term from the continuation-gap bound controls the difference
between the reallocation term and the router regret difference by `2 * ε_ℓ`. -/
public theorem abs_reallocation_sub_regret_diff_le {A : Type*} [Fintype A] [Nonempty A]
    (ℓF ℓM : A → ℝ) (aF aM : A) {ε_ℓ : ℝ} (h : ∀ a : A, |ℓM a - ℓF a| ≤ ε_ℓ) :
    |reallocationTerm ℓM aF aM - (regret ℓM aM - regret ℓF aF)| ≤ 2 * ε_ℓ := by
  have heq : reallocationTerm ℓM aF aM - (regret ℓM aM - regret ℓF aF) =
      ((ℓM aM - ℓF aF) - (regret ℓM aM - regret ℓF aF)) - fixedActionTerm ℓF ℓM aF := by
    rw [continuation_gap_eq_fixedAction_add_reallocation ℓF ℓM aF aM]
    ring
  rw [heq]
  calc |((ℓM aM - ℓF aF) - (regret ℓM aM - regret ℓF aF)) - fixedActionTerm ℓF ℓM aF|
      ≤ |(ℓM aM - ℓF aF) - (regret ℓM aM - regret ℓF aF)| + |fixedActionTerm ℓF ℓM aF| :=
        abs_sub _ _
    _ ≤ ε_ℓ + ε_ℓ :=
        add_le_add (abs_continuation_gap_sub_regret_diff_le ℓF ℓM aF aM h)
          (abs_fixedActionTerm_le ℓF ℓM aF h)
    _ = 2 * ε_ℓ := by ring

/-! ### 3. Euclidean squared-loss identity and Cauchy–Schwarz bound -/

/-- Exact increment identity for Euclidean squared loss. -/
public theorem sqLoss_sub_eq_inner_add_half_sq {d : ℕ}
    (oF oM y : EuclideanSpace ℝ (Fin d)) :
    sqLoss oM y - sqLoss oF y = inner ℝ (oF - y) (oM - oF) + (1 / 2 : ℝ) * ‖oM - oF‖ ^ 2 := by
  rw [sqLoss_eq, sqLoss_eq]
  have hsplit : oM - y = (oF - y) + (oM - oF) := by abel
  rw [hsplit, norm_add_sq_real]
  ring

/-- Cauchy–Schwarz bound on the Euclidean squared-loss increment from output-mismatch and
residual-norm bounds. -/
public theorem abs_sqLoss_sub_le {d : ℕ}
    (oF oM y : EuclideanSpace ℝ (Fin d)) {ε_o B_res : ℝ}
    (hε : ‖oM - oF‖ ≤ ε_o) (hB : ‖oF - y‖ ≤ B_res) :
    |sqLoss oM y - sqLoss oF y| ≤ B_res * ε_o + ε_o ^ 2 / 2 := by
  rw [sqLoss_sub_eq_inner_add_half_sq]
  have hε_nn : 0 ≤ ε_o := le_trans (norm_nonneg _) hε
  have hB_nn : 0 ≤ B_res := le_trans (norm_nonneg _) hB
  have hcs : |inner ℝ (oF - y) (oM - oF)| ≤ ‖oF - y‖ * ‖oM - oF‖ :=
    abs_real_inner_le_norm (oF - y) (oM - oF)
  have hmul : ‖oF - y‖ * ‖oM - oF‖ ≤ B_res * ε_o :=
    mul_le_mul hB hε (norm_nonneg _) hB_nn
  have hsq : ‖oM - oF‖ ^ 2 ≤ ε_o ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (oM - oF)]) hε
  have habs : |(1 / 2 : ℝ) * ‖oM - oF‖ ^ 2| = (1 / 2 : ℝ) * ‖oM - oF‖ ^ 2 :=
    abs_of_nonneg (by positivity)
  calc |inner ℝ (oF - y) (oM - oF) + (1 / 2 : ℝ) * ‖oM - oF‖ ^ 2|
      ≤ |inner ℝ (oF - y) (oM - oF)| + |(1 / 2 : ℝ) * ‖oM - oF‖ ^ 2| := abs_add_le _ _
    _ = |inner ℝ (oF - y) (oM - oF)| + (1 / 2 : ℝ) * ‖oM - oF‖ ^ 2 := by rw [habs]
    _ ≤ B_res * ε_o + ε_o ^ 2 / 2 := by linarith

/-- Uniform Euclidean output-mismatch and fine-residual bounds control the continuation gap modulo
the router regret difference. -/
public theorem continuation_bound_of_euclidean_output_bound {A : Type*} [Fintype A] [Nonempty A]
    {d : ℕ} (oF oM : A → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))
    (aF aM : A) {ε_o B_res : ℝ}
    (hε : ∀ a : A, ‖oM a - oF a‖ ≤ ε_o) (hB : ∀ a : A, ‖oF a - y‖ ≤ B_res) :
    |(sqLoss (oM aM) y - sqLoss (oF aF) y) -
      (regret (fun a ↦ sqLoss (oM a) y) aM - regret (fun a ↦ sqLoss (oF a) y) aF)| ≤
      B_res * ε_o + ε_o ^ 2 / 2 :=
  abs_continuation_gap_sub_regret_diff_le (fun a ↦ sqLoss (oF a) y) (fun a ↦ sqLoss (oM a) y)
    aF aM fun a ↦ abs_sqLoss_sub_le (oF a) (oM a) y (hε a) (hB a)

/-! ### 4. Exact continuation-input equality and non-sufficiency of response matching -/

/-- Exact equality of all continuation inputs to a shared deterministic router and readout
eliminates the fixed-action term, the reallocation term, and the total continuation gap. -/
public theorem continuation_gap_eq_zero_of_eq_inputs {U A : Type*} {d : ℕ}
    (router : U → A) (readout : U → A → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) {uF uM : U} (hEq : uM = uF) :
    let ℓF : A → ℝ := fun a ↦ sqLoss (readout uF a) y
    let ℓM : A → ℝ := fun a ↦ sqLoss (readout uM a) y
    fixedActionTerm ℓF ℓM (router uF) = 0 ∧
    reallocationTerm ℓM (router uF) (router uM) = 0 ∧
    ℓM (router uM) - ℓF (router uF) = 0 := by
  subst hEq
  simp [fixedActionTerm_eq, reallocationTerm_eq]

private lemma norm_sq_vec2 (x₀ x₁ : ℝ) :
    ‖(WithLp.toLp 2 ![x₀, x₁] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- Uniformly matching every candidate response across all actions does not imply a zero
continuation gap: for any prescribed positive gap `C`, identical candidate outputs with distinct
router choices yield continuation gap and regret difference both equal to `C`. -/
public theorem response_match_not_sufficient_for_zero_gap {C : ℝ} (hC : 0 < C) :
    ∃ (oF oM : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))
      (aF aM : Fin 2),
      aF ≠ aM ∧
      (∀ a : Fin 2, oM a = oF a) ∧
      minLoss (fun a ↦ sqLoss (oM a) y) = minLoss (fun a ↦ sqLoss (oF a) y) ∧
      sqLoss (oM aM) y - sqLoss (oF aF) y = C ∧
      regret (fun a ↦ sqLoss (oM a) y) aM - regret (fun a ↦ sqLoss (oF a) y) aF = C := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let o : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![Real.sqrt (2 * C), 1]]
  have h0 : sqLoss (o 0) y = 0 := by
    rw [sqLoss_eq]
    simp [o, y]
  have hdiff : o 1 - y = WithLp.toLp 2 ![Real.sqrt (2 * C), 0] := by
    ext i
    fin_cases i <;> simp [o, y]
  have h1 : sqLoss (o 1) y = C := by
    rw [sqLoss_eq, hdiff, norm_sq_vec2, Real.sq_sqrt (by linarith)]
    ring
  refine ⟨o, o, y, 0, 1, by decide, fun _ ↦ rfl, rfl, by linarith, ?_⟩
  rw [regret_eq, regret_eq]
  linarith

/-! ### 5. Cost-augmented generalization -/

/-- Cost-augmented loss `ℓ(a) + λ_c * κ(a)` combining task loss and weighted execution cost. -/
@[expose] public def costAugmentedLoss {A : Type*} (ℓ κ : A → ℝ) (lam : ℝ) (a : A) : ℝ :=
  ℓ a + lam * κ a

/-- Both exact continuation-gap decompositions hold verbatim for cost-augmented losses. -/
public theorem cost_augmented_continuation_gap_decomposition {A : Type*} [Fintype A] [Nonempty A]
    (ℓF ℓM κF κM : A → ℝ) (lam : ℝ) (aF aM : A) :
    let ℓtF := costAugmentedLoss ℓF κF lam
    let ℓtM := costAugmentedLoss ℓM κM lam
    ℓtM aM - ℓtF aF = fixedActionTerm ℓtF ℓtM aF + reallocationTerm ℓtM aF aM ∧
    ℓtM aM - ℓtF aF = (minLoss ℓtM - minLoss ℓtF) + (regret ℓtM aM - regret ℓtF aF) :=
  ⟨continuation_gap_eq_fixedAction_add_reallocation _ _ aF aM,
   continuation_gap_eq_minLoss_add_regret _ _ aF aM⟩

/-- Uniform fidelity of cost-augmented losses controls the cost-augmented continuation gap modulo
the cost-augmented router regret difference. -/
public theorem abs_cost_augmented_continuation_gap_sub_regret_diff_le
    {A : Type*} [Fintype A] [Nonempty A]
    (ℓF ℓM κF κM : A → ℝ) (lam : ℝ) (aF aM : A) {ε : ℝ}
    (h : ∀ a : A, |costAugmentedLoss ℓM κM lam a - costAugmentedLoss ℓF κF lam a| ≤ ε) :
    |(costAugmentedLoss ℓM κM lam aM - costAugmentedLoss ℓF κF lam aF) -
      (regret (costAugmentedLoss ℓM κM lam) aM - regret (costAugmentedLoss ℓF κF lam) aF)| ≤ ε :=
  abs_continuation_gap_sub_regret_diff_le _ _ aF aM h

/-- Triangle inequality separating task-loss mismatch and execution-cost mismatch in the
cost-augmented loss. -/
public theorem abs_costAugmentedLoss_sub_le {A : Type*}
    (ℓF ℓM κF κM : A → ℝ) (lam : ℝ) (a : A) {ε_ℓ ε_κ : ℝ}
    (hℓ : |ℓM a - ℓF a| ≤ ε_ℓ) (hκ : |κM a - κF a| ≤ ε_κ) :
    |costAugmentedLoss ℓM κM lam a - costAugmentedLoss ℓF κF lam a| ≤ ε_ℓ + |lam| * ε_κ := by
  unfold costAugmentedLoss
  have hrew : (ℓM a + lam * κM a) - (ℓF a + lam * κF a) = (ℓM a - ℓF a) + lam * (κM a - κF a) := by
    ring
  rw [hrew]
  calc |(ℓM a - ℓF a) + lam * (κM a - κF a)|
      ≤ |ℓM a - ℓF a| + |lam * (κM a - κF a)| := abs_add_le _ _
    _ = |ℓM a - ℓF a| + |lam| * |κM a - κF a| := by rw [abs_mul]
    _ ≤ ε_ℓ + |lam| * ε_κ := add_le_add hℓ (mul_le_mul_of_nonneg_left hκ (abs_nonneg _))

/-! ### 6. Label-informed development oracle optimality -/

/-- Permutation sorting a finite real tuple in nondecreasing order. -/
@[expose] public noncomputable def ascSort {N : ℕ} (d : Fin N → ℝ) : Equiv.Perm (Fin N) :=
  Tuple.sort d

/-- The `j`-th smallest entry of a finite real tuple. -/
@[expose] public noncomputable def ascVal {N : ℕ} (d : Fin N → ℝ) (j : Fin N) : ℝ :=
  d (ascSort d j)

/-- Empirical loss of an oracle selecting the macro path on subset `S` and the fine path on `Sᶜ`. -/
@[expose] public noncomputable def oracleEmpiricalLoss {N : ℕ} (LF LM : Fin N → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * (∑ i ∈ S, LM i + ∑ i ∈ Sᶜ, LF i)

/-- Rewriting the oracle empirical loss as the mean fine loss plus the scaled sum of
macro-minus-fine loss differences over the selected macro subset. -/
public theorem oracleEmpiricalLoss_eq_meanFine_add_sum_diff {N : ℕ} (LF LM : Fin N → ℝ)
    (S : Finset (Fin N)) :
    oracleEmpiricalLoss LF LM S =
      (N : ℝ)⁻¹ * ∑ i : Fin N, LF i + (N : ℝ)⁻¹ * ∑ i ∈ S, (LM i - LF i) := by
  unfold oracleEmpiricalLoss
  have hsplit : ∑ i ∈ S, LM i = ∑ i ∈ S, LF i + ∑ i ∈ S, (LM i - LF i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcompl : ∑ i ∈ S, LF i + ∑ i ∈ Sᶜ, LF i = ∑ i : Fin N, LF i :=
    Finset.sum_add_sum_compl S LF
  rw [hsplit, add_right_comm, hcompl, mul_add]

private lemma sum_monotone_prefix_le {N k : ℕ} (hk : k ≤ N) {f : Fin N → ℝ} (hf : Monotone f)
    {T : Finset (Fin N)} (hT : T.card = k) :
    ∑ j : Fin k, f ⟨j.1, by omega⟩ ≤ ∑ j ∈ T, f j := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp hT
    subst hT0
    simp
  · let I : Finset (Fin N) := Finset.univ.map (Fin.castLEEmb hk)
    have hI_sum : ∑ j : Fin k, f ⟨j.1, by omega⟩ = ∑ j ∈ I, f j := by
      simp only [I, Finset.sum_map, Fin.castLEEmb_apply]
      rfl
    have hI_card : I.card = k := by
      simp [I]
    have hI_mem : ∀ x : Fin N, x ∈ I ↔ x.1 < k := by
      intro x
      simp only [I, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
      constructor
      · rintro ⟨j, rfl⟩
        exact j.2
      · intro hx
        exact ⟨⟨x.1, hx⟩, rfl⟩
    have hcard_diff : (I \ T).card = (T \ I).card := by
      have h1 := Finset.card_sdiff_add_card_inter I T
      have h2 := Finset.card_sdiff_add_card_inter T I
      rw [Finset.inter_comm] at h2
      omega
    let p : Fin N := ⟨k - 1, by omega⟩
    have hleft : ∑ a ∈ I \ T, f a ≤ ((I \ T).card : ℝ) * f p := by
      have hle : ∑ a ∈ I \ T, f a ≤ ∑ _a ∈ I \ T, f p := by
        refine Finset.sum_le_sum fun a ha ↦ hf ?_
        have haI : a.1 < k := (hI_mem a).mp (Finset.mem_sdiff.mp ha).1
        exact Fin.le_def.mpr (by dsimp [p]; omega)
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hright : ((T \ I).card : ℝ) * f p ≤ ∑ b ∈ T \ I, f b := by
      have hle : ∑ _b ∈ T \ I, f p ≤ ∑ b ∈ T \ I, f b := by
        refine Finset.sum_le_sum fun b hb ↦ hf ?_
        have hbI : ¬ b.1 < k := fun hlt ↦ (Finset.mem_sdiff.mp hb).2 ((hI_mem b).mpr hlt)
        exact Fin.le_def.mpr (by dsimp [p]; omega)
      simpa [Finset.sum_const, nsmul_eq_mul] using hle
    have hsdiff : ∑ a ∈ I \ T, f a ≤ ∑ b ∈ T \ I, f b := by
      rw [hcard_diff] at hleft
      exact le_trans hleft hright
    have hI_split : ∑ a ∈ I \ T, f a + ∑ a ∈ I ∩ T, f a = ∑ a ∈ I, f a := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I T), Finset.sdiff_union_inter]
    have hT_split : ∑ b ∈ T \ I, f b + ∑ b ∈ T ∩ I, f b = ∑ b ∈ T, f b := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T I), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at hT_split
    linarith

private lemma sum_ascVal_le_sum {N k : ℕ} (hk : k ≤ N) (d : Fin N → ℝ)
    {S : Finset (Fin N)} (hS : S.card = k) :
    ∑ j : Fin k, ascVal d ⟨j.1, by omega⟩ ≤ ∑ i ∈ S, d i := by
  let σ : Equiv.Perm (Fin N) := ascSort d
  let T : Finset (Fin N) := S.map σ.symm.toEmbedding
  have hT_card : T.card = k := by
    simp [T, hS]
  have hT_sum : ∑ j ∈ T, ascVal d j = ∑ i ∈ S, d i := by
    simp [T, ascVal, σ, Finset.sum_map]
  have hmono : Monotone (ascVal d) := Tuple.monotone_sort d
  rw [← hT_sum]
  exact sum_monotone_prefix_le hk hmono hT_card

/-- Selecting the `k` smallest macro-minus-fine loss differences minimizes the oracle empirical
loss over all subsets of cardinality `k`. -/
public theorem oracle_headroom_le {N k : ℕ} (hk : k ≤ N) (LF LM : Fin N → ℝ)
    {S : Finset (Fin N)} (hS : S.card = k) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, LF i +
        (N : ℝ)⁻¹ * ∑ j : Fin k, ascVal (fun i ↦ LM i - LF i) ⟨j.1, by omega⟩ ≤
      oracleEmpiricalLoss LF LM S := by
  rw [oracleEmpiricalLoss_eq_meanFine_add_sum_diff]
  have hsum := sum_ascVal_le_sum hk (fun i ↦ LM i - LF i) hS
  have hinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left hsum hinv]

/-- The oracle headroom value is the exact least empirical loss achievable by selecting `k` macro
examples out of `N`. -/
public theorem oracle_headroom_isLeast {N k : ℕ} (hk : k ≤ N) (LF LM : Fin N → ℝ) :
    IsLeast
      {v : ℝ | ∃ S : Finset (Fin N), S.card = k ∧ v = oracleEmpiricalLoss LF LM S}
      ((N : ℝ)⁻¹ * ∑ i : Fin N, LF i +
        (N : ℝ)⁻¹ * ∑ j : Fin k, ascVal (fun i ↦ LM i - LF i) ⟨j.1, by omega⟩) := by
  constructor
  · let σ : Equiv.Perm (Fin N) := ascSort (fun i ↦ LM i - LF i)
    let S : Finset (Fin N) := (Finset.univ.map (Fin.castLEEmb hk)).map σ.toEmbedding
    refine ⟨S, ?_, ?_⟩
    · simp [S]
    · rw [oracleEmpiricalLoss_eq_meanFine_add_sum_diff]
      congr 2
      simp only [S, ascVal, σ, Finset.sum_map, Equiv.toEmbedding_apply, Fin.castLEEmb_apply]
      rfl
  · rintro v ⟨S, hS, rfl⟩
    exact oracle_headroom_le hk LF LM hS

/-! ### 7. Non-degenerate witnesses -/

/-- Non-degenerate concrete witness instantiating `continuation_bound_of_euclidean_output_bound`
with distinct nonzero fine/macro outputs, nonzero target, and distinct router actions. -/
public theorem continuation_bound_of_euclidean_output_bound_witness :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let oF : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![1, 2]]
    let oM : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![1, 1]]
    (∀ a : Fin 2, ‖oM a - oF a‖ ≤ (1 : ℝ)) ∧
    (∀ a : Fin 2, ‖oF a - y‖ ≤ (2 : ℝ)) ∧
    |(sqLoss (oM 1) y - sqLoss (oF 0) y) -
      (regret (fun a ↦ sqLoss (oM a) y) 1 - regret (fun a ↦ sqLoss (oF a) y) 0)| ≤
      (5 / 2 : ℝ) := by
  intro y oF oM
  have hε : ∀ a : Fin 2, ‖oM a - oF a‖ ≤ (1 : ℝ) := by
    intro a
    fin_cases a
    · change ‖oM 0 - oF 0‖ ≤ 1
      have hd : oM 0 - oF 0 = WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;> norm_num [oM, oF]
      have hsq : ‖oM 0 - oF 0‖ ^ 2 = 1 := by
        rw [hd, norm_sq_vec2]; norm_num
      nlinarith [norm_nonneg (oM 0 - oF 0)]
    · change ‖oM 1 - oF 1‖ ≤ 1
      have hd : oM 1 - oF 1 = WithLp.toLp 2 ![0, -1] := by
        ext i; fin_cases i <;> norm_num [oM, oF]
      have hsq : ‖oM 1 - oF 1‖ ^ 2 = 1 := by
        rw [hd, norm_sq_vec2]; norm_num
      nlinarith [norm_nonneg (oM 1 - oF 1)]
  have hB : ∀ a : Fin 2, ‖oF a - y‖ ≤ (2 : ℝ) := by
    intro a
    fin_cases a
    · change ‖oF 0 - y‖ ≤ 2
      have hd : oF 0 - y = WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;> norm_num [oF, y]
      have hsq : ‖oF 0 - y‖ ^ 2 = 1 := by
        rw [hd, norm_sq_vec2]; norm_num
      nlinarith [norm_nonneg (oF 0 - y)]
    · change ‖oF 1 - y‖ ≤ 2
      have hd : oF 1 - y = WithLp.toLp 2 ![0, 2] := by
        ext i; fin_cases i <;> norm_num [oF, y]
      have hsq : ‖oF 1 - y‖ ^ 2 = 4 := by
        rw [hd, norm_sq_vec2]; norm_num
      nlinarith [norm_nonneg (oF 1 - y)]
  refine ⟨hε, hB, ?_⟩
  have hbound := continuation_bound_of_euclidean_output_bound oF oM y 0 1 hε hB
  linarith

/-- Non-degenerate concrete witness instantiating `oracle_headroom_isLeast` on `N = 3`, `k = 2`
with strictly distinct fine and macro losses and exact minimum empirical loss `5 / 3`. -/
public theorem oracle_headroom_isLeast_witness :
    let LF : Fin 3 → ℝ := ![2, 5, 3]
    let LM : Fin 3 → ℝ := ![4, 1, 2]
    IsLeast
      {v : ℝ | ∃ S : Finset (Fin 3), S.card = 2 ∧ v = oracleEmpiricalLoss LF LM S}
      (5 / 3 : ℝ) ∧
    (3 : ℝ)⁻¹ * ∑ i : Fin 3, LF i +
      (3 : ℝ)⁻¹ * ∑ j : Fin 2, ascVal (fun i ↦ LM i - LF i) ⟨j.1, by omega⟩ =
      (5 / 3 : ℝ) := by
  intro LF LM
  have hleast : IsLeast
      {v : ℝ | ∃ S : Finset (Fin 3), S.card = 2 ∧ v = oracleEmpiricalLoss LF LM S}
      (5 / 3 : ℝ) := by
    constructor
    · refine ⟨{1, 2}, by decide, ?_⟩
      have hcompl : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
      simp only [oracleEmpiricalLoss, hcompl]
      norm_num [LF, LM, Finset.sum_pair]
    · rintro v ⟨S, hS, rfl⟩
      have hcard_c : Sᶜ.card = 1 := by
        have h := Finset.card_compl S
        simp only [Fintype.card_fin] at h
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_c
      have hS_eq : S = ({j} : Finset (Fin 3))ᶜ := by
        rw [← hj, compl_compl]
      have hsum : ∑ i ∈ S, LM i + ∑ i ∈ Sᶜ, LF i =
          (∑ i : Fin 3, LM i - LM j) + LF j := by
        have h1 := Finset.sum_add_sum_compl S LM
        rw [hj] at h1 ⊢
        simp only [Finset.sum_singleton] at h1 ⊢
        linarith
      rw [oracleEmpiricalLoss, hsum]
      fin_cases j <;> norm_num [LF, LM, Fin.sum_univ_three]
  exact ⟨hleast, (oracle_headroom_isLeast (by decide : 2 ≤ 3) LF LM).unique hleast⟩

end

end Papers.arxiv_2610_14413
