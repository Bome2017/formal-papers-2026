module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.HigherSupport
public import Papers.arxiv_2610_37630.RealComp

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Möbius Inclusion–Exclusion and Local-Spin Evaluation

Formalization under standard Lean axioms of Section 3.2 (`subsec:pure-evaluation`) of Qiang Wu,
*"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"*
(`arXiv:2610.37630v1`):

- **Exact Möbius inclusion–exclusion**: `supportSumCoeff` ($c_{N,k}(s)$),
  `sum_signed_localSpinAvg_eq_exact_usedVertices`, `higherRetainedSum_eq_sum_localSpinAvg`, and
  `higherRetainedSum_self`.
- **Step-counted local-spin and support-sum algorithms**: `localSpinEvalConst`, `localSpinAvgAlg`
  (`localSpinAvgAlg_eval`, `localSpinAvgAlg_ops_le`), `pureEvalCostConst`, and `supportSumAlg`
  (`supportSumAlg_eval`, `supportSumAlg_ops_le`).

## Main declarations

- `Papers.arxiv_2610_37630.supportSumCoeff`,
  `Papers.arxiv_2610_37630.sum_signed_localSpinAvg_eq_exact_usedVertices`,
  `Papers.arxiv_2610_37630.higherRetainedSum_eq_sum_localSpinAvg`,
  `Papers.arxiv_2610_37630.higherRetainedSum_self`,
  `Papers.arxiv_2610_37630.localSpinEvalConst`, `Papers.arxiv_2610_37630.localSpinAvgAlg`,
  `Papers.arxiv_2610_37630.localSpinAvgAlg_eval`,
  `Papers.arxiv_2610_37630.localSpinAvgAlg_ops_le`,
  `Papers.arxiv_2610_37630.pureEvalCostConst`, `Papers.arxiv_2610_37630.supportSumAlg`,
  `Papers.arxiv_2610_37630.supportSumAlg_eval`, `Papers.arxiv_2610_37630.supportSumAlg_ops_le`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`):
  - Section 3.2: `supportSumCoeff`
    (`\eqref{eq:exact-support-weight}`), `supportSumAlg`,
    `higherRetainedSum_eq_sum_localSpinAvg`, `higherRetainedSum_self`, `supportSumAlg_eval`, and
    `supportSumAlg_ops_le` (`\label{prop:pure-evaluation}`, `\eqref{eq:pure-exact-support}`,
    `\eqref{eq:pure-evaluation-cost}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset BooleanFunction
open CommunicationComplexity (boolSign)
open scoped BigOperators

/-! ### Exact Möbius Summation and Support-Sum Algorithm -/

section PureEvaluation

/-- Inclusion–exclusion weight $c_{N,k}(s) = (-1)^{k - s} \binom{N - s - 1}{k - s}$. -/
def supportSumCoeff (N k s : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - s) * (Nat.choose (N - s - 1) (k - s) : ℝ)

lemma supportSumCoeff_def (N k s : ℕ) :
    supportSumCoeff N k s = (-1 : ℝ) ^ (k - s) * (Nat.choose (N - s - 1) (k - s) : ℝ) := by
  unfold supportSumCoeff; rfl

private lemma choose_mul_factorial_le_pow (a b : ℕ) :
    Nat.choose a b * b.factorial ≤ a ^ b := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow a b

private lemma alternating_choose_sum_zero {m : ℕ} (hm : 0 < m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) = 0 := by
  have h := add_pow (-1 : ℝ) 1 m
  rw [neg_add_cancel, zero_pow hm.ne'] at h
  simpa [one_pow, mul_one] using h.symm

private lemma alternating_choose_partial_sum (a r : ℕ) (ha : 1 ≤ a) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose a j : ℝ) =
      (-1 : ℝ) ^ r * (Nat.choose (a - 1) r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [Nat.choose_succ_succ]; push_cast; rw [pow_succ]; ring

private lemma sum_powerset_filter_card_neg_one {α : Type*}
    (D : Finset α) (r : ℕ) :
    ∑ T ∈ D.powerset.filter (fun T ↦ T.card ≤ r), (-1 : ℝ) ^ T.card =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose D.card j : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (r + 1)) (g := Finset.card)
    (fun _ hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hfilt : (D.powerset.filter fun T ↦ T.card ≤ r).filter (fun T ↦ T.card = j) =
      D.powersetCard j := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    have hjr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
  rw [hfilt]
  calc ∑ T ∈ D.powersetCard j, (-1 : ℝ) ^ T.card
      = ∑ _T ∈ D.powersetCard j, (-1 : ℝ) ^ j :=
        Finset.sum_congr rfl fun _ hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
    _ = (-1 : ℝ) ^ j * (Nat.choose D.card j : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

/-- Möbius inversion on local spin averages: for every $U \subseteq [N]$,
$$\sum_{S \subseteq U} (-1)^{|U| - |S|} G(S) = \sum_{\Gamma:\, V(\Gamma) = U} W_h(\Gamma).$$ -/
theorem sum_signed_localSpinAvg_eq_exact_usedVertices (M : MixedSpinOrders) (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (U : Finset (Fin N)) :
    ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * localSpinAvg M N h ω S =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ = U),
        clusterWeight h ω Γ := by
  simp_rw [localSpinAvg_eq_sum_clusterWeight, Finset.mul_sum]
  let A := (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ ⊆ U)
  have hrewrite : ∀ S ∈ U.powerset,
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ ⊆ S),
        (-1 : ℝ) ^ (U.card - S.card) * clusterWeight h ω Γ =
      ∑ Γ ∈ A, if usedVertices Γ ⊆ S then (-1 : ℝ) ^ (U.card - S.card) * clusterWeight h ω Γ
        else 0 := fun S hS ↦ by
    rw [← Finset.sum_filter]; congr 1; ext Γ
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 ↦ ⟨h1.trans (Finset.mem_powerset.mp hS), h1⟩, fun h1 ↦ h1.2⟩
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  have hinner : ∀ Γ ∈ A,
      (∑ S ∈ U.powerset, if usedVertices Γ ⊆ S then
          (-1 : ℝ) ^ (U.card - S.card) * clusterWeight h ω Γ else 0) =
        if usedVertices Γ = U then clusterWeight h ω Γ else 0 := fun Γ hΓ ↦ by
    have hXU : usedVertices Γ ⊆ U := (Finset.mem_filter.mp hΓ).2
    have hpull : (∑ S ∈ U.powerset, if usedVertices Γ ⊆ S then
          (-1 : ℝ) ^ (U.card - S.card) * clusterWeight h ω Γ else 0) =
        clusterWeight h ω Γ *
          ∑ S ∈ U.powerset.filter (fun S ↦ usedVertices Γ ⊆ S), (-1 : ℝ) ^ (U.card - S.card) := by
      rw [← Finset.sum_filter, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hpull]
    have hbij : ∑ S ∈ U.powerset.filter (fun S ↦ usedVertices Γ ⊆ S),
          (-1 : ℝ) ^ (U.card - S.card) =
        ∑ T ∈ (U \ usedVertices Γ).powerset.filter (fun T ↦ T.card ≤ (U \ usedVertices Γ).card),
          (-1 : ℝ) ^ T.card := by
      refine Finset.sum_nbij (fun S ↦ U \ S) ?_ ?_ ?_ ?_
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        have hsub := Finset.sdiff_subset_sdiff (Subset.refl U) hS.2
        exact ⟨hsub, Finset.card_le_card hsub⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        rw [← Finset.sdiff_sdiff_eq_self hS₁.1, ← Finset.sdiff_sdiff_eq_self hS₂.1,
          show U \ S₁ = U \ S₂ from hEq]
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
        refine ⟨U \ T, ?_, Finset.sdiff_sdiff_eq_self (hT.1.trans Finset.sdiff_subset)⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.sdiff_subset, fun i hi ↦ Finset.mem_sdiff.mpr
          ⟨hXU hi, fun hiT ↦ (Finset.mem_sdiff.mp (hT.1 hiT)).2 hi⟩⟩
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.card_sdiff_of_subset hS.1]
    rw [hbij, sum_powerset_filter_card_neg_one (U \ usedVertices Γ) _]
    by_cases hm : (U \ usedVertices Γ).card = 0
    · have hEq : usedVertices Γ = U :=
        Finset.Subset.antisymm hXU (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm))
      simp [hEq]
    · have hne : usedVertices Γ ≠ U := fun hEq ↦ hm (by simp [hEq])
      rw [alternating_choose_sum_zero (Nat.pos_of_ne_zero hm), mul_zero,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1; ext Γ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1.subset, h1⟩⟩

/-- Exact local-spin-average formula for $T_{N,k}$: for every weight array $\omega$, external
field $h$, and $k < N$,
$$T_{N,k} = \sum_{S \subseteq [N],\, |S| \le k} c_{N,k}(|S|)\, G(S).$$ -/
theorem higherRetainedSum_eq_sum_localSpinAvg (M : MixedSpinOrders) (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) {k : ℕ} (hk : k < N) :
    higherRetainedSum M N h ω k =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun S ↦ S.card ≤ k),
        supportSumCoeff N k S.card * localSpinAvg M N h ω S := by
  let Uset : Finset (Finset (Fin N)) := Finset.univ.powerset.filter (fun U ↦ U.card ≤ k)
  rw [higherRetainedSum_def, ← Finset.sum_fiberwise_of_maps_to (t := Uset) (g := usedVertices)
    (fun Γ hΓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (Finset.mem_filter.mp hΓ).2⟩)]
  have hstep1 : ∑ U ∈ Uset,
      ∑ Γ ∈ ((Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (usedVertices Γ).card ≤ k)).filter (fun Γ ↦ usedVertices Γ = U),
        clusterWeight h ω Γ =
      ∑ U ∈ Uset, ∑ S ∈ Uset, if S ⊆ U then
        (-1 : ℝ) ^ (U.card - S.card) * localSpinAvg M N h ω S else 0 := by
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hfilt : ((Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (usedVertices Γ).card ≤ k)).filter (fun Γ ↦ usedVertices Γ = U) =
        (Finset.univ : Finset (Finset (Interaction M N))).filter (fun Γ ↦ usedVertices Γ = U) := by
      ext Γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hEq; rw [hEq]; exact (Finset.mem_filter.mp hU).2
    rw [hfilt, ← sum_signed_localSpinAvg_eq_exact_usedVertices M N h ω U, ← Finset.sum_filter]
    congr 1; ext S
    simp only [Uset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨fun hSU ↦ ⟨(Finset.card_le_card hSU).trans (Finset.mem_filter.mp hU).2, hSU⟩,
      fun h1 ↦ h1.2⟩
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2
  have hpull : (∑ U ∈ Uset, if S ⊆ U then
        (-1 : ℝ) ^ (U.card - S.card) * localSpinAvg M N h ω S else 0) =
      (∑ U ∈ Uset.filter (fun U ↦ S ⊆ U), (-1 : ℝ) ^ (U.card - S.card)) *
        localSpinAvg M N h ω S := by rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hpull]; congr 1
  have hbij : ∑ U ∈ Uset.filter (fun U ↦ S ⊆ U), (-1 : ℝ) ^ (U.card - S.card) =
      ∑ T ∈ ((Finset.univ : Finset (Fin N)) \ S).powerset.filter (fun T ↦ T.card ≤ k - S.card),
        (-1 : ℝ) ^ T.card := by
    refine Finset.sum_nbij (fun U ↦ U \ S) ?_ ?_ ?_ ?_
    · intro U hU
      simp only [Uset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        at hU ⊢
      exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U) Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hU.2]; omega⟩
    · intro U₁ hU₁ U₂ hU₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter] at hU₁ hU₂
      rw [← Finset.union_sdiff_of_subset hU₁.2, ← Finset.union_sdiff_of_subset hU₂.2,
        show U₁ \ S = U₂ \ S from hEq]
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
      have hdisjTS : Disjoint S T := Finset.disjoint_left.mpr fun _ hiS hiT ↦
        (Finset.mem_sdiff.mp (hT.1 hiT)).2 hiS
      refine ⟨S ∪ T, ?_, Finset.union_sdiff_cancel_left hdisjTS⟩
      simp only [Uset, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      exact ⟨by rw [Finset.card_union_of_disjoint hdisjTS]; omega, Finset.subset_union_left⟩
    · intro U hU; simp only [Finset.mem_filter] at hU; rw [Finset.card_sdiff_of_subset hU.2]
  have hcomp_card : ((Finset.univ : Finset (Fin N)) \ S).card = N - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [hbij, sum_powerset_filter_card_neg_one, hcomp_card,
    alternating_choose_partial_sum (N - S.card) (k - S.card) (by omega), supportSumCoeff_def]

/-- Full-support identity $T_{N,N} = G([N])$. -/
lemma higherRetainedSum_self (M : MixedSpinOrders) (N : ℕ) (h : ℝ) (ω : Interaction M N → ℝ) :
    higherRetainedSum M N h ω N = localSpinAvg M N h ω Finset.univ := by
  rw [higherRetainedSum_def, localSpinAvg_univ]
  congr 1; ext Γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  simpa using (usedVertices Γ).card_le_univ

/-! ### Step-Counted `RealAlg` Implementations of Local Spin Evaluation and Support Summation -/

private noncomputable def localSpinTermAlg (M : MixedSpinOrders) (N : ℕ) (S : Finset (Fin N))
    (hReg : MemoVal) (σ : S → Bool) : RealAlg (Unit ⊕ Interaction M N) ℝ :=
  mulAlg
    (expAlg (mulAlg (readVal hReg)
      (sumFinsetAlg (Finset.univ : Finset S) fun i ↦ RealAlg.ofInt (if σ i then -1 else 1))))
    (prodFinsetAlg (Finset.univ : Finset (Interaction M N)) fun e ↦
      if e.1 ⊆ S then
        (RealAlg.tick e.1.card).andThen
          (addAlg RealAlg.one
            (mulAlg (RealAlg.readInput (Sum.inr e))
              (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                RealAlg.ofInt (if σ i then -1 else 1))))
      else (RealAlg.tick e.1.card).andThen RealAlg.one)

private lemma localSpinTermAlg_eval (M : MixedSpinOrders) (N : ℕ) (S : Finset (Fin N))
    (hReg : MemoVal) (σ : S → Bool) (h : ℝ) (ω : Interaction M N → ℝ) (hh : hReg.val = h) :
    (localSpinTermAlg M N S hReg σ).eval (Sum.elim (fun _ ↦ h) ω) =
      Real.exp (h * ∑ i : S, boolSign (σ i)) *
        ∏ e ∈ (Finset.univ : Finset (Interaction M N)).filter (fun e ↦ e.1 ⊆ S),
          (1 + ω e * ∏ i ∈ S.attach.filter (fun j ↦ j.1 ∈ e.1), boolSign (σ i)) := by
  unfold localSpinTermAlg
  simp only [mulAlg_eval, expAlg_eval, readVal_eval, sumFinsetAlg_eval, prodFinsetAlg_eval,
    RealAlg.ofInt_eval, hh]
  have hsign : ∀ b : Bool, ((if b then (-1 : ℤ) else 1 : ℤ) : ℝ) = boolSign b := fun b ↦ by
    cases b <;> simp [CommunicationComplexity.boolSign_true, CommunicationComplexity.boolSign_false]
  simp_rw [hsign]
  congr 1
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp [hsign]

private lemma card_interaction_le (M : MixedSpinOrders) (N : ℕ) :
    Fintype.card (Interaction M N) ≤ (M.maxOrder + 1) * (N + 1) ^ M.maxOrder := by
  rw [card_interaction_univ]
  have hcard : M.orders.card ≤ M.maxOrder + 1 :=
    (Finset.card_le_card fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (M.le_maxOrder hp))).trans_eq (Finset.card_range _)
  have hterm : ∀ p ∈ M.orders, Nat.choose N p ≤ (N + 1) ^ M.maxOrder := fun p hp ↦
    ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos p)).trans
      (choose_mul_factorial_le_pow N p)).trans ((Nat.pow_le_pow_left (Nat.le_succ N) p).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) (M.le_maxOrder hp)))
  calc ∑ p ∈ M.orders, Nat.choose N p
      ≤ M.orders.card * (N + 1) ^ M.maxOrder := by
        simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (M.maxOrder + 1) * (N + 1) ^ M.maxOrder := Nat.mul_le_mul_right _ hcard

private lemma localSpinTermAlg_ops_le (M : MixedSpinOrders) (N : ℕ) (S : Finset (Fin N))
    (hReg : MemoVal) (σ : S → Bool) (env : Unit ⊕ Interaction M N → ℝ) :
    (localSpinTermAlg M N S hReg σ).ops env ≤
      (4 * M.maxOrder + 12) * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1) := by
  unfold localSpinTermAlg
  simp only [mulAlg_ops, expAlg_ops, readVal_ops]
  have hS_le : S.card ≤ N := by simpa using S.card_le_univ
  have hsum_ops : (sumFinsetAlg (Finset.univ : Finset S)
        (fun i ↦ RealAlg.ofInt (ι := Unit ⊕ Interaction M N) (if σ i then -1 else 1))).ops env ≤
      3 * N + 1 := by
    have h := sumFinsetAlg_ops_le (Finset.univ : Finset S)
      (fun i ↦ RealAlg.ofInt (ι := Unit ⊕ Interaction M N) (if σ i then -1 else 1)) env
    simp only [Finset.card_univ, Fintype.card_coe, RealAlg.ofInt_ops, Finset.sum_const,
      smul_eq_mul, mul_one] at h; omega
  let U : Finset (Interaction M N) := Finset.univ
  have hU_le : U.card ≤ (M.maxOrder + 1) * (N + 1) ^ M.maxOrder := by
    dsimp [U]; exact card_interaction_le M N
  have hprod_ops : (prodFinsetAlg U fun e ↦
        if e.1 ⊆ S then
          (RealAlg.tick e.1.card).andThen
            (addAlg RealAlg.one
              (mulAlg (RealAlg.readInput (Sum.inr e))
                (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                  RealAlg.ofInt (if σ i then -1 else 1))))
        else (RealAlg.tick e.1.card).andThen RealAlg.one).ops env ≤
      1 + (4 * M.maxOrder + 7) * U.card := by
    have h := prodFinsetAlg_ops_le U (fun e ↦
      if e.1 ⊆ S then
        (RealAlg.tick e.1.card).andThen
          (addAlg RealAlg.one
            (mulAlg (RealAlg.readInput (Sum.inr e))
              (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                RealAlg.ofInt (if σ i then -1 else 1))))
      else (RealAlg.tick e.1.card).andThen RealAlg.one) env
    have hper : ∀ e ∈ U,
        (if e.1 ⊆ S then
          (RealAlg.tick (ι := Unit ⊕ Interaction M N) e.1.card).andThen
            (addAlg RealAlg.one
              (mulAlg (RealAlg.readInput (Sum.inr e))
                (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                  RealAlg.ofInt (if σ i then -1 else 1))))
        else (RealAlg.tick e.1.card).andThen RealAlg.one).ops env ≤ 4 * M.maxOrder + 5 :=
      fun e _ ↦ by
        have he_card : e.1.card ≤ M.maxOrder := M.le_maxOrder e.2
        split_ifs
        · simp only [RealAlg.andThen_ops, RealAlg.tick_ops, addAlg_ops, RealAlg.one_ops,
            mulAlg_ops, RealAlg.readInput_ops]
          have hp := prodFinsetAlg_ops_le (S.attach.filter fun j ↦ j.1 ∈ e.1)
            (fun i ↦ RealAlg.ofInt (ι := Unit ⊕ Interaction M N) (if σ i then -1 else 1)) env
          simp only [RealAlg.ofInt_ops, Finset.sum_const, smul_eq_mul, mul_one] at hp
          have hfilt_card : (S.attach.filter fun j ↦ j.1 ∈ e.1).card ≤ M.maxOrder := by
            have hle : (S.attach.filter fun j ↦ j.1 ∈ e.1).card ≤ e.1.card := by
              rw [← Finset.card_image_of_injective _ Subtype.val_injective]
              exact Finset.card_le_card fun _ hx ↦ by
                obtain ⟨_, hj, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hj).2
            exact hle.trans he_card
          omega
        · simp only [RealAlg.andThen_ops, RealAlg.tick_ops, RealAlg.one_ops]
          omega
    have hsum_le := (Finset.sum_le_sum hper).trans (by rw [Finset.sum_const, smul_eq_mul])
    linarith
  set B : ℕ := (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1)
  have hpow_ge : 1 ≤ (N + 1) ^ M.maxOrder := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have h1 : (N + 1) ^ (M.maxOrder + 1) = (N + 1) ^ M.maxOrder * (N + 1) := pow_succ _ _
  have h3N_le_B : 3 * (N + 1) ≤ B := by
    have hA : N + 1 ≤ (N + 1) ^ (M.maxOrder + 1) := by
      rw [h1]; exact Nat.le_mul_of_pos_left _ hpow_ge
    have hP3 : 3 ≤ M.maxOrder + 1 := by have := M.two_le_maxOrder; omega
    exact Nat.mul_le_mul hP3 hA
  have hU_le_B : U.card ≤ B :=
    hU_le.trans (Nat.mul_le_mul_left _
      (by rw [h1]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos N)))
  have hprod_B : (4 * M.maxOrder + 7) * U.card ≤ (4 * M.maxOrder + 7) * B :=
    Nat.mul_le_mul_left _ hU_le_B
  have hlin : 3 * N + 6 ≤ 5 * B := by omega
  have htot : 5 * B + (4 * M.maxOrder + 7) * B ≤ (4 * M.maxOrder + 12) * B := by
    rw [← add_mul]; exact Nat.mul_le_mul_right B (by omega)
  rw [Nat.mul_assoc (4 * M.maxOrder + 12)]
  change 1 + (sumFinsetAlg (Finset.univ : Finset S) _).ops env + 1 + 1 +
    (prodFinsetAlg U _).ops env + 1 ≤ (4 * M.maxOrder + 12) * B
  linarith

/-- Operation-count constant $C_{\mathrm{loc}}(P)$ for evaluating a single local spin average
$G(S)$, depending solely on $P = \max \mathcal P$. -/
def localSpinEvalConst (P : ℕ) : ℝ :=
  ((4 * P + 18) * (P + 1) : ℕ)

lemma localSpinEvalConst_def (P : ℕ) :
    localSpinEvalConst P = ((4 * P + 18) * (P + 1) : ℕ) := by
  unfold localSpinEvalConst; rfl

lemma localSpinEvalConst_pos (P : ℕ) : 0 < localSpinEvalConst P := by
  rw [localSpinEvalConst_def]; positivity

/-- Step-counted exact real algorithm evaluating the local spin average $G(S)$ by summing over
the $2^{|S|}$ spin configurations on $S$. -/
noncomputable def localSpinAvgAlg (M : MixedSpinOrders) (N : ℕ) (S : Finset (Fin N)) :
    RealAlg (Unit ⊕ Interaction M N) ℝ :=
  (memoVal (RealAlg.readInput (Sum.inl ()))).seqBind fun hReg ↦
    mulAlg
      (divAlg RealAlg.one
        (powNatAlg (mulAlg (RealAlg.ofNat 2) (coshAlg (readVal hReg))) S.card))
      (sumFinsetAlg (Finset.univ : Finset (S → Bool)) fun σ ↦
        localSpinTermAlg M N S hReg σ)

/-- Exact evaluation of `localSpinAvgAlg`: returns $G(S)$ on input `(h, ω)`. -/
theorem localSpinAvgAlg_eval (M : MixedSpinOrders) (N : ℕ) (S : Finset (Fin N))
    (h : ℝ) (ω : Interaction M N → ℝ) :
    (localSpinAvgAlg M N S).eval (Sum.elim (fun _ ↦ h) ω) = localSpinAvg M N h ω S := by
  unfold localSpinAvgAlg; rw [localSpinAvg_def]
  simp only [RealAlg.seqBind_eval, mulAlg_eval, divAlg_eval, RealAlg.one_eval, powNatAlg_eval,
    RealAlg.ofNat_eval, coshAlg_eval, readVal_eval, val_memoVal_eval, RealAlg.readInput_eval,
    Sum.elim_inl, sumFinsetAlg_eval, Nat.cast_ofNat]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ localSpinTermAlg_eval M N S _ σ h ω (by simp)

/-- Operation-count bound for `localSpinAvgAlg`: evaluating $G(S)$ uses at most
`localSpinEvalConst M.maxOrder * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card` operations. -/
theorem localSpinAvgAlg_ops_le (M : MixedSpinOrders) (N : ℕ) (S : Finset (Fin N))
    (h : ℝ) (ω : Interaction M N → ℝ) :
    ((localSpinAvgAlg M N S).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      localSpinEvalConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 1) * (2 : ℝ) ^ S.card := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  set hReg : MemoVal := (memoVal (RealAlg.readInput (Sum.inl ()))).eval env
  have hnat : (localSpinAvgAlg M N S).ops env ≤
      (4 * M.maxOrder + 18) * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by
    unfold localSpinAvgAlg
    simp only [RealAlg.seqBind_ops, memoVal_ops, RealAlg.readInput_ops, mulAlg_ops, divAlg_ops,
      RealAlg.one_ops]
    have hpow := powNatAlg_ops_le
      (mulAlg (RealAlg.ofNat 2) (coshAlg (readVal hReg))) S.card env
    simp only [mulAlg_ops, RealAlg.ofNat_ops, coshAlg_ops, readVal_ops] at hpow
    have hsum := sumFinsetAlg_ops_le (Finset.univ : Finset (S → Bool))
      (fun σ ↦ localSpinTermAlg M N S hReg σ) env
    have hcard_spin : (Finset.univ : Finset (S → Bool)).card = 2 ^ S.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hterm_sum : ∑ σ : S → Bool, (localSpinTermAlg M N S hReg σ).ops env ≤
        2 ^ S.card * ((4 * M.maxOrder + 12) * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1)) := by
      simpa [Finset.sum_const, smul_eq_mul, hcard_spin] using
        Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (S → Bool))) ↦
          localSpinTermAlg_ops_le M N S hReg σ env
    have hS_le : S.card ≤ N := by simpa using S.card_le_univ
    have h2pos : 1 ≤ 2 ^ S.card := Nat.one_le_pow _ _ (by norm_num)
    have hNpow : N + 1 ≤ (N + 1) ^ (M.maxOrder + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) (N + 1)
    have h1pow : 1 ≤ (N + 1) ^ (M.maxOrder + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hP : 2 ≤ M.maxOrder := M.two_le_maxOrder
    rw [hcard_spin] at hsum
    have hbody : 2 * S.card + 11 + 2 * 2 ^ S.card ≤
        6 * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by
      have hB : 2 * S.card ≤ 2 * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by nlinarith
      have hC : 11 ≤ 11 * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by nlinarith
      have hD : 2 * 2 ^ S.card ≤ 2 * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by nlinarith
      nlinarith
    change 1 + 1 + (1 + (powNatAlg (mulAlg (RealAlg.ofNat 2)
        (coshAlg (readVal hReg))) S.card).ops env + 1 +
      (sumFinsetAlg (Finset.univ : Finset (S → Bool))
        (fun σ ↦ localSpinTermAlg M N S hReg σ)).ops env + 1) ≤ _
    nlinarith
  rw [localSpinEvalConst_def]
  exact_mod_cast hnat

private noncomputable def supportSumLayerAlg (M : MixedSpinOrders) (N k : ℕ) (hk : k < N)
    (T : MemoTable (Fin (N + 1) × Fin (N + 1))) (s : ℕ) :
    RealAlg (Unit ⊕ Interaction M N) ℝ :=
  if hs : s ≤ k then
    (memoVal (mulAlg (RealAlg.ofInt (if Even (k - s) then 1 else -1))
      (readTable T (⟨N - s - 1, by omega⟩, ⟨k - s, by omega⟩)))).seqBind fun cReg ↦
      (subsetsCardAlg N s).seqBind fun sets ↦
        sumListAlg sets fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S)
  else
    RealAlg.zero

/-- Operation-count constant $C_P$ for the exact support-sum algorithm, depending solely on
$P = \max \mathcal P$. -/
def pureEvalCostConst (P : ℕ) : ℝ :=
  ((4 * P + 66) * (P + 1) : ℕ)

lemma pureEvalCostConst_def (P : ℕ) :
    pureEvalCostConst P = ((4 * P + 66) * (P + 1) : ℕ) := by
  unfold pureEvalCostConst; rfl

lemma pureEvalCostConst_pos (P : ℕ) : 0 < pureEvalCostConst P := by
  rw [pureEvalCostConst_def]; positivity

/-- Exact support-sum algorithm evaluating $T_{N,k}$ via `localSpinAvgAlg M N Finset.univ` when
$k \ge N$, and via Pascal-precomputed coefficients $c_{N,k}(s)$ and fixed-cardinality subset
recursion `subsetsCardAlg` when $k < N$. -/
noncomputable def supportSumAlg (M : MixedSpinOrders) (N k : ℕ) :
    RealAlg (Unit ⊕ Interaction M N) ℝ :=
  if hk : k < N then
    (pascalChooseAlg N).seqBind fun T ↦
      sumFinsetAlg (Finset.range (k + 1)) fun s ↦ supportSumLayerAlg M N k hk T s
  else
    localSpinAvgAlg M N Finset.univ

/-- Exactness of `supportSumAlg`: for every $0 \le k \le N$, `supportSumAlg M N k` evaluates to
$T_{N,k}$. -/
theorem supportSumAlg_eval (M : MixedSpinOrders) (N : ℕ) {k : ℕ} (hk : k ≤ N)
    (h : ℝ) (ω : Interaction M N → ℝ) :
    (supportSumAlg M N k).eval (Sum.elim (fun _ ↦ h) ω) = higherRetainedSum M N h ω k := by
  unfold supportSumAlg
  split_ifs with hlt
  · rw [higherRetainedSum_eq_sum_localSpinAvg M N h ω hlt]
    simp only [RealAlg.seqBind_eval, sumFinsetAlg_eval]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)
      (fun _ hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    unfold supportSumLayerAlg
    simp only [hsk, ↓reduceDIte, RealAlg.seqBind_eval, sumListAlg_eval, mulAlg_eval, readVal_eval,
      val_memoVal_eval, RealAlg.ofInt_eval, readTable_eval, get_pascalChooseAlg_eval,
      localSpinAvgAlg_eval]
    have hsign : ((if Even (k - s) then (1 : ℤ) else -1 : ℤ) : ℝ) = (-1 : ℝ) ^ (k - s) := by
      split_ifs with hev
      · rw [hev.neg_one_pow]; norm_num
      · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
    simp_rw [hsign, ← supportSumCoeff_def]
    rw [← List.sum_toFinset _ (subsetsCardAlg_nodup (ι := Unit ⊕ Interaction M N) N s _),
      subsetsCardAlg_toFinset]
    have hfilt : ((Finset.univ : Finset (Fin N)).powerset.filter fun S ↦ S.card ≤ k).filter
          (fun S ↦ S.card = s) = (Finset.univ : Finset (Fin N)).powersetCard s := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_powersetCard]
      exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨by omega, h1⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  · have heq : k = N := by omega
    subst heq; rw [localSpinAvgAlg_eval, higherRetainedSum_self]

private lemma supportSumLayerAlg_ops_le (M : MixedSpinOrders) (N k s : ℕ) (hk : k < N)
    (hsk : s ≤ k) (T : MemoTable (Fin (N + 1) × Fin (N + 1))) (h : ℝ) (ω : Interaction M N → ℝ) :
    ((supportSumLayerAlg M N k hk T s).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      (localSpinEvalConst M.maxOrder + 25) * ((N : ℝ) + 1) ^ (M.maxOrder + 1) *
        ((Nat.choose N s : ℝ) * (2 : ℝ) ^ s) := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  have hsN : s ≤ N := hsk.trans hk.le
  unfold supportSumLayerAlg
  simp only [hsk, ↓reduceDIte, RealAlg.seqBind_ops, memoVal_ops, mulAlg_ops, RealAlg.ofInt_ops,
    readTable_ops]
  have hsub_ops : ((subsetsCardAlg N s : RealAlg (Unit ⊕ Interaction M N) _).ops env : ℝ) ≤
      16 * (((N : ℝ) + 1) ^ 2 * (Nat.choose N s : ℝ)) := by
    rw [← mul_assoc]
    exact_mod_cast subsetsCardAlg_ops_le (ι := Unit ⊕ Interaction M N) hsN env
  set sets := (subsetsCardAlg N s : RealAlg (Unit ⊕ Interaction M N) _).eval env
  set cReg : MemoVal := (memoVal (mulAlg (RealAlg.ofInt (if Even (k - s) then 1 else -1))
    (readTable T (⟨N - s - 1, by omega⟩, ⟨k - s, by omega⟩)))).eval env
  have hlen : sets.length = Nat.choose N s := subsetsCardAlg_length N s env
  have hlist := sumListAlg_ops_le sets
    (fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S)) env
  set perB : ℝ := localSpinEvalConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 1) * (2 : ℝ) ^ s + 2
  have hmap_le : ((sets.map fun S ↦
        (mulAlg (readVal cReg) (localSpinAvgAlg M N S)).ops env).sum : ℝ) ≤
      (Nat.choose N s : ℝ) * perB := by
    rw [Nat.cast_list_sum, List.map_map]
    have hbd := List.sum_le_length_nsmul
      (sets.map (Nat.cast ∘ fun S ↦ (mulAlg (readVal cReg) (localSpinAvgAlg M N S)).ops env)) perB
      (fun x hx ↦ by
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
        simp only [Function.comp_apply, mulAlg_ops, readVal_ops, Nat.cast_add, Nat.cast_one]
        have hloc := localSpinAvgAlg_ops_le M N S h ω
        rw [(mem_subsetsCardAlg_iff N s env S).mp hS] at hloc
        dsimp [perB]; linarith)
    simpa [List.length_map, hlen, nsmul_eq_mul] using hbd
  have hlist_r : ((sumListAlg sets
        (fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S))).ops env : ℝ) ≤
      1 + 2 * (Nat.choose N s : ℝ) + (Nat.choose N s : ℝ) * perB := by
    have hc : ((sumListAlg sets
          (fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S))).ops env : ℝ) ≤
        1 + 2 * (sets.length : ℝ) +
          ((sets.map fun S ↦
            (mulAlg (readVal cReg) (localSpinAvgAlg M N S)).ops env).sum : ℝ) := by
      exact_mod_cast hlist
    rw [hlen] at hc; linarith
  have hN1_ge : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hP : 2 ≤ M.maxOrder := M.two_le_maxOrder
  have hchoose_ge : (1 : ℝ) ≤ (Nat.choose N s : ℝ) := by exact_mod_cast Nat.choose_pos hsN
  have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hpow2 : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 1) :=
    pow_le_pow_right₀ hN1_ge (by omega)
  have hpow1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 1) := one_le_pow₀ hN1_ge
  set W : ℝ := ((N : ℝ) + 1) ^ (M.maxOrder + 1) * ((Nat.choose N s : ℝ) * (2 : ℝ) ^ s)
  have hC2 : (1 : ℝ) ≤ (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := one_le_mul_of_one_le_of_one_le
    hchoose_ge h2_ge
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hpow1 hC2
  have hA : ((N : ℝ) + 1) ^ 2 * (Nat.choose N s : ℝ) ≤ W := by
    dsimp [W]
    nlinarith [mul_le_mul_of_nonneg_left h2_ge (by positivity : (0 : ℝ) ≤ (Nat.choose N s : ℝ))]
  have hB : (Nat.choose N s : ℝ) ≤ W := by
    dsimp [W]
    nlinarith [mul_le_mul_of_nonneg_left h2_ge (by positivity : (0 : ℝ) ≤ (Nat.choose N s : ℝ))]
  have hC : (Nat.choose N s : ℝ) * perB ≤ localSpinEvalConst M.maxOrder * W + 2 * W := by
    dsimp [perB, W]; nlinarith
  have hgoal : (4 : ℝ) + ((subsetsCardAlg N s : RealAlg (Unit ⊕ Interaction M N) _).ops env : ℝ) +
      ((sumListAlg sets (fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S))).ops env : ℝ) ≤
      (localSpinEvalConst M.maxOrder + 25) * W := by linarith
  have hnorm : ((1 + 1 + 1 + 1 +
      ((subsetsCardAlg N s : RealAlg (Unit ⊕ Interaction M N) _).ops env +
        (sumListAlg sets (fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S))).ops env) : ℕ) :
      ℝ) =
      (4 : ℝ) + ((subsetsCardAlg N s : RealAlg (Unit ⊕ Interaction M N) _).ops env : ℝ) +
      ((sumListAlg sets (fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S))).ops env : ℝ) := by
    push_cast; ring
  calc _ = (4 : ℝ) + ((subsetsCardAlg N s : RealAlg (Unit ⊕ Interaction M N) _).ops env : ℝ) +
        ((sumListAlg sets
          (fun S ↦ mulAlg (readVal cReg) (localSpinAvgAlg M N S))).ops env : ℝ) := hnorm
    _ ≤ (localSpinEvalConst M.maxOrder + 25) * W := hgoal
    _ = _ := by dsimp [W]; ring

/-- Operation-count bound for `supportSumAlg`: for every $0 \le k \le N$, the operation count of
`supportSumAlg M N k` is at most
$$C_P (N + 1)^{P + 2} \sum_{s = 0}^k \binom{N}{s} 2^s$$
with $C_P = \mathrm{pureEvalCostConst}(P)$ depending solely on $P = \max \mathcal P$. -/
theorem supportSumAlg_ops_le (M : MixedSpinOrders) (N : ℕ) {k : ℕ} (hk : k ≤ N)
    (h : ℝ) (ω : Interaction M N → ℝ) :
    ((supportSumAlg M N k).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      pureEvalCostConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 2) *
        ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  have hsum_ge_one : (1 : ℝ) ≤ ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
    simpa using Finset.single_le_sum (f := fun s ↦ (Nat.choose N s : ℝ) * (2 : ℝ) ^ s)
      (fun s _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos k))
  have hP : 2 ≤ M.maxOrder := M.two_le_maxOrder
  have hN1_ge : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  unfold supportSumAlg
  split_ifs with hlt
  · simp only [RealAlg.seqBind_ops]
    set T := (pascalChooseAlg N : RealAlg (Unit ⊕ Interaction M N) _).eval env
    have hpas : ((pascalChooseAlg N : RealAlg (Unit ⊕ Interaction M N) _).ops env : ℝ) ≤
        32 * ((N : ℝ) + 1) ^ 2 := by
      exact_mod_cast pascalChooseAlg_ops_le (ι := Unit ⊕ Interaction M N) N env
    have houter := sumFinsetAlg_ops_le (Finset.range (k + 1))
      (fun s ↦ supportSumLayerAlg M N k hlt T s) env
    have houter_r : ((sumFinsetAlg (Finset.range (k + 1))
          (fun s ↦ supportSumLayerAlg M N k hlt T s)).ops env : ℝ) ≤
        1 + 2 * ((k : ℝ) + 1) +
          ((localSpinEvalConst M.maxOrder + 25) * ((N : ℝ) + 1) ^ (M.maxOrder + 1)) *
            ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
      have houter' : (sumFinsetAlg (Finset.range (k + 1))
            (fun s ↦ supportSumLayerAlg M N k hlt T s)).ops env ≤
          1 + 2 * (k + 1) +
            ∑ s ∈ Finset.range (k + 1), (supportSumLayerAlg M N k hlt T s).ops env := by
        simpa [Finset.card_range] using houter
      have hc : ((sumFinsetAlg (Finset.range (k + 1))
            (fun s ↦ supportSumLayerAlg M N k hlt T s)).ops env : ℝ) ≤
          1 + 2 * ((k + 1 : ℕ) : ℝ) +
            ∑ s ∈ Finset.range (k + 1), ((supportSumLayerAlg M N k hlt T s).ops env : ℝ) := by
        exact_mod_cast houter'
      have hsum_bd : ∑ s ∈ Finset.range (k + 1), ((supportSumLayerAlg M N k hlt T s).ops env : ℝ) ≤
          ((localSpinEvalConst M.maxOrder + 25) * ((N : ℝ) + 1) ^ (M.maxOrder + 1)) *
            ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s hs ↦
          supportSumLayerAlg_ops_le M N k s hlt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) T h ω
      push_cast at hc ⊢; linarith
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hpow_step : ((N : ℝ) + 1) ^ (M.maxOrder + 1) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) :=
      pow_le_pow_right₀ hN1_ge (by omega)
    have hpow2 : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) :=
      pow_le_pow_right₀ hN1_ge (by omega)
    have hpow1 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) := by
      simpa using pow_le_pow_right₀ hN1_ge (show 1 ≤ M.maxOrder + 2 by omega)
    have hpow0 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) := one_le_pow₀ hN1_ge
    have hcoeff : localSpinEvalConst M.maxOrder + 25 + 35 ≤ pureEvalCostConst M.maxOrder := by
      rw [localSpinEvalConst_def, pureEvalCostConst_def]
      have hP_r : (2 : ℝ) ≤ M.maxOrder := by exact_mod_cast hP
      push_cast; nlinarith
    set S_sum := ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s
    have hS_nn : 0 ≤ S_sum := by linarith
    have hbig : 32 * ((N : ℝ) + 1) ^ 2 + 1 + 2 * ((k : ℝ) + 1) ≤
        35 * ((N : ℝ) + 1) ^ (M.maxOrder + 2) * S_sum := by
      have : 32 * ((N : ℝ) + 1) ^ 2 + 1 + 2 * ((k : ℝ) + 1) ≤
          35 * ((N : ℝ) + 1) ^ (M.maxOrder + 2) := by linarith
      nlinarith
    have hloc_nn : 0 ≤ localSpinEvalConst M.maxOrder + 25 := by
      linarith [localSpinEvalConst_pos M.maxOrder]
    have hterm2 : ((localSpinEvalConst M.maxOrder + 25) * ((N : ℝ) + 1) ^ (M.maxOrder + 1)) *
          S_sum ≤
        ((localSpinEvalConst M.maxOrder + 25) * ((N : ℝ) + 1) ^ (M.maxOrder + 2)) * S_sum :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_step hloc_nn) hS_nn
    have hcomb : (localSpinEvalConst M.maxOrder + 25 + 35) * ((N : ℝ) + 1) ^ (M.maxOrder + 2) *
          S_sum ≤ pureEvalCostConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 2) * S_sum :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hS_nn
    push_cast; linarith
  · have heq : N = k := by omega
    subst heq
    have hloc := localSpinAvgAlg_ops_le M N Finset.univ h ω
    rw [Finset.card_univ, Fintype.card_fin] at hloc
    have h2N : (2 : ℝ) ^ N ≤ ∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
      simpa using Finset.single_le_sum (f := fun s ↦ (Nat.choose N s : ℝ) * (2 : ℝ) ^ s)
        (fun s _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have hconst_le : localSpinEvalConst M.maxOrder ≤ pureEvalCostConst M.maxOrder := by
      rw [localSpinEvalConst_def, pureEvalCostConst_def]; exact_mod_cast by nlinarith
    have hpow_step : ((N : ℝ) + 1) ^ (M.maxOrder + 1) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) :=
      pow_le_pow_right₀ hN1_ge (by omega)
    calc ((localSpinAvgAlg M N Finset.univ).ops env : ℝ)
        ≤ localSpinEvalConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 1) * (2 : ℝ) ^ N := hloc
      _ ≤ pureEvalCostConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 2) *
          ∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s :=
          mul_le_mul (mul_le_mul hconst_le hpow_step (by positivity) (pureEvalCostConst_pos _).le)
            h2N (by positivity) (mul_nonneg (pureEvalCostConst_pos _).le (by positivity))

/-- Polymorphic step-counted evaluation of local spin average $G(S)$ given external field
computation `hAlg` and cached edge-weight table `ωTable`. -/
noncomputable def localSpinAvgFromEdgeTableAlg {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (S : Finset (Fin N)) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N)) :
    RealAlg ι ℝ :=
  (memoVal hAlg).seqBind fun hReg ↦
    mulAlg
      (divAlg RealAlg.one
        (powNatAlg (mulAlg (RealAlg.ofNat 2) (coshAlg (readVal hReg))) S.card))
      (sumFinsetAlg (Finset.univ : Finset (S → Bool)) fun σ ↦
        mulAlg
          (expAlg (mulAlg (readVal hReg)
            (sumFinsetAlg (Finset.univ : Finset S) fun i ↦
              RealAlg.ofInt (if σ i then -1 else 1))))
          (prodFinsetAlg (Finset.univ : Finset (Interaction M N)) fun e ↦
            if e.1 ⊆ S then
              (RealAlg.tick e.1.card).andThen
                (addAlg RealAlg.one
                  (mulAlg (readTable ωTable e)
                    (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                      RealAlg.ofInt (if σ i then -1 else 1))))
            else (RealAlg.tick e.1.card).andThen RealAlg.one))

/-- Exact evaluation of `localSpinAvgFromEdgeTableAlg`. -/
theorem localSpinAvgFromEdgeTableAlg_eval {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (S : Finset (Fin N)) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N))
    (env : ι → ℝ) :
    (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable).eval env =
      localSpinAvg M N (hAlg.eval env) ωTable.get S := by
  unfold localSpinAvgFromEdgeTableAlg; rw [localSpinAvg_def]
  simp only [RealAlg.seqBind_eval, mulAlg_eval, divAlg_eval, RealAlg.one_eval, powNatAlg_eval,
    RealAlg.ofNat_eval, coshAlg_eval, readVal_eval, val_memoVal_eval, sumFinsetAlg_eval,
    expAlg_eval, prodFinsetAlg_eval, RealAlg.ofInt_eval, Nat.cast_ofNat]
  have hsign : ∀ b : Bool, ((if b then (-1 : ℤ) else 1 : ℤ) : ℝ) = boolSign b := fun b ↦ by
    cases b <;> simp [CommunicationComplexity.boolSign_true, CommunicationComplexity.boolSign_false]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [hsign]
  congr 1
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp [hsign]

/-- Operation-count bound for `localSpinAvgFromEdgeTableAlg`. -/
theorem localSpinAvgFromEdgeTableAlg_ops_le {ι : Type*} (M : MixedSpinOrders) (N : ℕ)
    (S : Finset (Fin N)) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N))
    (env : ι → ℝ) :
    ((localSpinAvgFromEdgeTableAlg M N S hAlg ωTable).ops env : ℝ) ≤
      hAlg.ops env +
        localSpinEvalConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 1) * (2 : ℝ) ^ S.card := by
  set hReg : MemoVal := (memoVal hAlg).eval env
  have hnat : (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable).ops env ≤
      hAlg.ops env +
        (4 * M.maxOrder + 18) * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by
    unfold localSpinAvgFromEdgeTableAlg
    simp only [RealAlg.seqBind_ops, memoVal_ops, mulAlg_ops, divAlg_ops, RealAlg.one_ops]
    have hpow := powNatAlg_ops_le
      (mulAlg (RealAlg.ofNat 2) (coshAlg (readVal hReg))) S.card env
    simp only [mulAlg_ops, RealAlg.ofNat_ops, coshAlg_ops, readVal_ops] at hpow
    let termFn : (S → Bool) → RealAlg ι ℝ := fun σ ↦
      mulAlg
        (expAlg (mulAlg (readVal hReg)
          (sumFinsetAlg (Finset.univ : Finset S) fun i ↦
            RealAlg.ofInt (if σ i then -1 else 1))))
        (prodFinsetAlg (Finset.univ : Finset (Interaction M N)) fun e ↦
          if e.1 ⊆ S then
            (RealAlg.tick e.1.card).andThen
              (addAlg RealAlg.one
                (mulAlg (readTable ωTable e)
                  (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                    RealAlg.ofInt (if σ i then -1 else 1))))
          else (RealAlg.tick e.1.card).andThen RealAlg.one)
    have hsum := sumFinsetAlg_ops_le (Finset.univ : Finset (S → Bool)) termFn env
    have hcard_spin : (Finset.univ : Finset (S → Bool)).card = 2 ^ S.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hS_le : S.card ≤ N := by simpa using S.card_le_univ
    have hterm_per : ∀ σ : S → Bool, (termFn σ).ops env ≤
        (4 * M.maxOrder + 12) * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1) := by
      intro σ
      dsimp [termFn]
      simp only [mulAlg_ops, expAlg_ops, readVal_ops]
      have hsum_ops : (sumFinsetAlg (Finset.univ : Finset S)
            (fun i ↦ RealAlg.ofInt (ι := ι) (if σ i then -1 else 1))).ops env ≤ 3 * N + 1 := by
        have h := sumFinsetAlg_ops_le (Finset.univ : Finset S)
          (fun i ↦ RealAlg.ofInt (ι := ι) (if σ i then -1 else 1)) env
        simp only [Finset.card_univ, Fintype.card_coe, RealAlg.ofInt_ops, Finset.sum_const,
          smul_eq_mul, mul_one] at h; omega
      let U : Finset (Interaction M N) := Finset.univ
      have hU_le : U.card ≤ (M.maxOrder + 1) * (N + 1) ^ M.maxOrder := by
        dsimp [U]; exact card_interaction_le M N
      have hprod_ops : (prodFinsetAlg U fun e ↦
            if e.1 ⊆ S then
              (RealAlg.tick e.1.card).andThen
                (addAlg RealAlg.one
                  (mulAlg (readTable ωTable e)
                    (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                      RealAlg.ofInt (if σ i then -1 else 1))))
            else (RealAlg.tick e.1.card).andThen RealAlg.one).ops env ≤
          1 + (4 * M.maxOrder + 7) * U.card := by
        have h := prodFinsetAlg_ops_le U (fun e ↦
          if e.1 ⊆ S then
            (RealAlg.tick e.1.card).andThen
              (addAlg RealAlg.one
                (mulAlg (readTable ωTable e)
                  (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                    RealAlg.ofInt (if σ i then -1 else 1))))
          else (RealAlg.tick e.1.card).andThen RealAlg.one) env
        have hper : ∀ e ∈ U,
            (if e.1 ⊆ S then
              (RealAlg.tick (ι := ι) e.1.card).andThen
                (addAlg RealAlg.one
                  (mulAlg (readTable ωTable e)
                    (prodFinsetAlg (S.attach.filter fun j ↦ j.1 ∈ e.1) fun i ↦
                      RealAlg.ofInt (if σ i then -1 else 1))))
            else (RealAlg.tick e.1.card).andThen RealAlg.one).ops env ≤ 4 * M.maxOrder + 5 :=
          fun e _ ↦ by
            have he_card : e.1.card ≤ M.maxOrder := M.le_maxOrder e.2
            split_ifs
            · simp only [RealAlg.andThen_ops, RealAlg.tick_ops, addAlg_ops, RealAlg.one_ops,
                mulAlg_ops, readTable_ops]
              have hp := prodFinsetAlg_ops_le (S.attach.filter fun j ↦ j.1 ∈ e.1)
                (fun i ↦ RealAlg.ofInt (ι := ι) (if σ i then -1 else 1)) env
              simp only [RealAlg.ofInt_ops, Finset.sum_const, smul_eq_mul, mul_one] at hp
              have hfilt_card : (S.attach.filter fun j ↦ j.1 ∈ e.1).card ≤ M.maxOrder := by
                have hle : (S.attach.filter fun j ↦ j.1 ∈ e.1).card ≤ e.1.card := by
                  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
                  exact Finset.card_le_card fun _ hx ↦ by
                    obtain ⟨_, hj, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hj).2
                exact hle.trans he_card
              omega
            · simp only [RealAlg.andThen_ops, RealAlg.tick_ops, RealAlg.one_ops]
              omega
        have hsum_le := (Finset.sum_le_sum hper).trans (by rw [Finset.sum_const, smul_eq_mul])
        linarith
      set B : ℕ := (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1)
      have hpow_ge : 1 ≤ (N + 1) ^ M.maxOrder := Nat.one_le_pow _ _ (Nat.succ_pos N)
      have h1 : (N + 1) ^ (M.maxOrder + 1) = (N + 1) ^ M.maxOrder * (N + 1) := pow_succ _ _
      have h3N_le_B : 3 * (N + 1) ≤ B := by
        have hA : N + 1 ≤ (N + 1) ^ (M.maxOrder + 1) := by
          rw [h1]; exact Nat.le_mul_of_pos_left _ hpow_ge
        have hP3 : 3 ≤ M.maxOrder + 1 := by have := M.two_le_maxOrder; omega
        exact Nat.mul_le_mul hP3 hA
      have hU_le_B : U.card ≤ B :=
        hU_le.trans (Nat.mul_le_mul_left _
          (by rw [h1]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos N)))
      have hprod_B : (4 * M.maxOrder + 7) * U.card ≤ (4 * M.maxOrder + 7) * B :=
        Nat.mul_le_mul_left _ hU_le_B
      have hlin : 3 * N + 6 ≤ 5 * B := by omega
      have htot : 5 * B + (4 * M.maxOrder + 7) * B ≤ (4 * M.maxOrder + 12) * B := by
        rw [← add_mul]; exact Nat.mul_le_mul_right B (by omega)
      rw [Nat.mul_assoc (4 * M.maxOrder + 12)]
      change 1 + (sumFinsetAlg (Finset.univ : Finset S) _).ops env + 1 + 1 +
        (prodFinsetAlg U _).ops env + 1 ≤ (4 * M.maxOrder + 12) * B
      linarith
    have hterm_sum : ∑ σ : S → Bool, (termFn σ).ops env ≤
        2 ^ S.card * ((4 * M.maxOrder + 12) * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1)) := by
      simpa [Finset.sum_const, smul_eq_mul, hcard_spin] using
        Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (S → Bool))) ↦ hterm_per σ
    have h2pos : 1 ≤ 2 ^ S.card := Nat.one_le_pow _ _ (by norm_num)
    have hNpow : N + 1 ≤ (N + 1) ^ (M.maxOrder + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) (N + 1)
    have h1pow : 1 ≤ (N + 1) ^ (M.maxOrder + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have hP : 2 ≤ M.maxOrder := M.two_le_maxOrder
    rw [hcard_spin] at hsum
    have hbody : 2 * S.card + 11 + 2 * 2 ^ S.card ≤
        6 * (M.maxOrder + 1) * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by
      have hB : 2 * S.card ≤ 2 * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by nlinarith
      have hC : 11 ≤ 11 * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by nlinarith
      have hD : 2 * 2 ^ S.card ≤ 2 * (N + 1) ^ (M.maxOrder + 1) * 2 ^ S.card := by nlinarith
      nlinarith
    nlinarith
  rw [localSpinEvalConst_def]; push_cast; exact_mod_cast hnat

private noncomputable def supportSumLayerFromTableAlg {ι : Type*} (M : MixedSpinOrders)
    (N k : ℕ) (hk : k < N) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N))
    (T : MemoTable (Fin (N + 1) × Fin (N + 1))) (s : ℕ) : RealAlg ι ℝ :=
  if hs : s ≤ k then
    (memoVal (mulAlg (RealAlg.ofInt (if Even (k - s) then 1 else -1))
      (readTable T (⟨N - s - 1, by omega⟩, ⟨k - s, by omega⟩)))).seqBind fun cReg ↦
      (subsetsCardAlg N s).seqBind fun sets ↦
        sumListAlg sets fun S ↦ mulAlg (readVal cReg)
          (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable)
  else RealAlg.zero

/-- Polymorphic exact support-sum algorithm evaluating $T_{N,k}$ from arbitrary field computation
`hAlg` and cached edge-weight table `ωTable`. -/
noncomputable def supportSumFromEdgeTableAlg {ι : Type*} (M : MixedSpinOrders) (N k : ℕ)
    (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N)) : RealAlg ι ℝ :=
  if hk : k < N then
    (pascalChooseAlg N).seqBind fun T ↦
      sumFinsetAlg (Finset.range (k + 1)) fun s ↦
        supportSumLayerFromTableAlg M N k hk hAlg ωTable T s
  else
    localSpinAvgFromEdgeTableAlg M N Finset.univ hAlg ωTable

/-- Exactness of `supportSumFromEdgeTableAlg`. -/
theorem supportSumFromEdgeTableAlg_eval {ι : Type*} (M : MixedSpinOrders) (N : ℕ) {k : ℕ}
    (hk : k ≤ N) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N)) (env : ι → ℝ) :
    (supportSumFromEdgeTableAlg M N k hAlg ωTable).eval env =
      higherRetainedSum M N (hAlg.eval env) ωTable.get k := by
  unfold supportSumFromEdgeTableAlg
  split_ifs with hlt
  · rw [higherRetainedSum_eq_sum_localSpinAvg M N (hAlg.eval env) ωTable.get hlt]
    simp only [RealAlg.seqBind_eval, sumFinsetAlg_eval]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)
      (fun _ hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    unfold supportSumLayerFromTableAlg
    simp only [hsk, ↓reduceDIte, RealAlg.seqBind_eval, sumListAlg_eval, mulAlg_eval, readVal_eval,
      val_memoVal_eval, RealAlg.ofInt_eval, readTable_eval, get_pascalChooseAlg_eval,
      localSpinAvgFromEdgeTableAlg_eval]
    have hsign : ((if Even (k - s) then (1 : ℤ) else -1 : ℤ) : ℝ) = (-1 : ℝ) ^ (k - s) := by
      split_ifs with hev
      · rw [hev.neg_one_pow]; norm_num
      · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; norm_num
    simp_rw [hsign, ← supportSumCoeff_def]
    rw [← List.sum_toFinset _ (subsetsCardAlg_nodup (ι := ι) N s _), subsetsCardAlg_toFinset]
    have hfilt : ((Finset.univ : Finset (Fin N)).powerset.filter fun S ↦ S.card ≤ k).filter
          (fun S ↦ S.card = s) = (Finset.univ : Finset (Fin N)).powersetCard s := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_powersetCard]
      exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨by omega, h1⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  · have heq : k = N := by omega
    subst heq; rw [localSpinAvgFromEdgeTableAlg_eval, higherRetainedSum_self]

/-- Operation-count bound for `supportSumFromEdgeTableAlg` when `hAlg` reads a memoized register
(`hAlg.ops env ≤ 1`). -/
theorem supportSumFromEdgeTableAlg_ops_le {ι : Type*} (M : MixedSpinOrders) (N : ℕ) {k : ℕ}
    (hk : k ≤ N) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N)) (env : ι → ℝ)
    (hhOps : hAlg.ops env ≤ 1) :
    ((supportSumFromEdgeTableAlg M N k hAlg ωTable).ops env : ℝ) ≤
      pureEvalCostConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 2) *
        ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
  have hsum_ge_one : (1 : ℝ) ≤ ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
    simpa using Finset.single_le_sum (f := fun s ↦ (Nat.choose N s : ℝ) * (2 : ℝ) ^ s)
      (fun s _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos k))
  have hP : 2 ≤ M.maxOrder := M.two_le_maxOrder
  have hN1_ge : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hhOps_r : (hAlg.ops env : ℝ) ≤ 1 := by exact_mod_cast hhOps
  unfold supportSumFromEdgeTableAlg
  split_ifs with hlt
  · simp only [RealAlg.seqBind_ops]
    set T := (pascalChooseAlg N : RealAlg ι _).eval env
    have hpas : ((pascalChooseAlg N : RealAlg ι _).ops env : ℝ) ≤ 32 * ((N : ℝ) + 1) ^ 2 := by
      exact_mod_cast pascalChooseAlg_ops_le (ι := ι) N env
    have hlayer : ∀ s ∈ Finset.range (k + 1),
        ((supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s).ops env : ℝ) ≤
          (localSpinEvalConst M.maxOrder + 26) * ((N : ℝ) + 1) ^ (M.maxOrder + 1) *
            ((Nat.choose N s : ℝ) * (2 : ℝ) ^ s) := by
      intro s hs
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsN : s ≤ N := hsk.trans hlt.le
      unfold supportSumLayerFromTableAlg
      simp only [hsk, ↓reduceDIte, RealAlg.seqBind_ops, memoVal_ops, mulAlg_ops, RealAlg.ofInt_ops,
        readTable_ops]
      have hsub_ops : ((subsetsCardAlg N s : RealAlg ι _).ops env : ℝ) ≤
          16 * (((N : ℝ) + 1) ^ 2 * (Nat.choose N s : ℝ)) := by
        rw [← mul_assoc]; exact_mod_cast subsetsCardAlg_ops_le (ι := ι) hsN env
      set sets := (subsetsCardAlg N s : RealAlg ι _).eval env
      set cReg : MemoVal := (memoVal (mulAlg (RealAlg.ofInt (if Even (k - s) then 1 else -1))
        (readTable T (⟨N - s - 1, by omega⟩, ⟨k - s, by omega⟩)))).eval env
      have hlen : sets.length = Nat.choose N s := subsetsCardAlg_length N s env
      have hlist := sumListAlg_ops_le sets
        (fun S ↦ mulAlg (readVal cReg) (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable)) env
      set perB : ℝ := localSpinEvalConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 1) *
        (2 : ℝ) ^ s + 3
      have hmap_le : ((sets.map fun S ↦
            (mulAlg (readVal cReg)
              (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable)).ops env).sum : ℝ) ≤
          (Nat.choose N s : ℝ) * perB := by
        rw [Nat.cast_list_sum, List.map_map]
        have hbd := List.sum_le_length_nsmul
          (sets.map (Nat.cast ∘ fun S ↦ (mulAlg (readVal cReg)
            (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable)).ops env)) perB
          (fun x hx ↦ by
            obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hx
            simp only [Function.comp_apply, mulAlg_ops, readVal_ops, Nat.cast_add, Nat.cast_one]
            have hloc := localSpinAvgFromEdgeTableAlg_ops_le M N S hAlg ωTable env
            rw [(mem_subsetsCardAlg_iff N s env S).mp hS] at hloc
            dsimp [perB]; linarith)
        simpa [List.length_map, hlen, nsmul_eq_mul] using hbd
      have hlist_r : ((sumListAlg sets
            (fun S ↦ mulAlg (readVal cReg)
              (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable))).ops env : ℝ) ≤
          1 + 2 * (Nat.choose N s : ℝ) + (Nat.choose N s : ℝ) * perB := by
        have hc : ((sumListAlg sets
              (fun S ↦ mulAlg (readVal cReg)
                (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable))).ops env : ℝ) ≤
            1 + 2 * (sets.length : ℝ) +
              ((sets.map fun S ↦ (mulAlg (readVal cReg)
                (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable)).ops env).sum : ℝ) := by
          exact_mod_cast hlist
        rw [hlen] at hc; linarith
      have hchoose_ge : (1 : ℝ) ≤ (Nat.choose N s : ℝ) := by exact_mod_cast Nat.choose_pos hsN
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      have hpow2 : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 1) :=
        pow_le_pow_right₀ hN1_ge (by omega)
      have hpow1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 1) := one_le_pow₀ hN1_ge
      set W : ℝ := ((N : ℝ) + 1) ^ (M.maxOrder + 1) * ((Nat.choose N s : ℝ) * (2 : ℝ) ^ s)
      have hC2 : (1 : ℝ) ≤ (Nat.choose N s : ℝ) * (2 : ℝ) ^ s :=
        one_le_mul_of_one_le_of_one_le hchoose_ge h2_ge
      have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hpow1 hC2
      have hA : ((N : ℝ) + 1) ^ 2 * (Nat.choose N s : ℝ) ≤ W := by
        dsimp [W]
        nlinarith [mul_le_mul_of_nonneg_left h2_ge (by positivity : (0 : ℝ) ≤ (Nat.choose N s : ℝ))]
      have hB : (Nat.choose N s : ℝ) ≤ W := by
        dsimp [W]
        nlinarith [mul_le_mul_of_nonneg_left h2_ge (by positivity : (0 : ℝ) ≤ (Nat.choose N s : ℝ))]
      have hC : (Nat.choose N s : ℝ) * perB ≤ localSpinEvalConst M.maxOrder * W + 3 * W := by
        dsimp [perB, W]; nlinarith
      have hgoal : (4 : ℝ) + ((subsetsCardAlg N s : RealAlg ι _).ops env : ℝ) +
          ((sumListAlg sets (fun S ↦ mulAlg (readVal cReg)
            (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable))).ops env : ℝ) ≤
          (localSpinEvalConst M.maxOrder + 26) * W := by linarith
      have hnorm : ((1 + 1 + 1 + 1 +
          ((subsetsCardAlg N s : RealAlg ι _).ops env +
            (sumListAlg sets (fun S ↦ mulAlg (readVal cReg)
              (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable))).ops env) : ℕ) : ℝ) =
          (4 : ℝ) + ((subsetsCardAlg N s : RealAlg ι _).ops env : ℝ) +
          ((sumListAlg sets (fun S ↦ mulAlg (readVal cReg)
            (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable))).ops env : ℝ) := by
        push_cast; ring
      calc _ = (4 : ℝ) + ((subsetsCardAlg N s : RealAlg ι _).ops env : ℝ) +
            ((sumListAlg sets (fun S ↦ mulAlg (readVal cReg)
              (localSpinAvgFromEdgeTableAlg M N S hAlg ωTable))).ops env : ℝ) := hnorm
        _ ≤ (localSpinEvalConst M.maxOrder + 26) * W := hgoal
        _ = _ := by dsimp [W]; ring
    have houter := sumFinsetAlg_ops_le (Finset.range (k + 1))
      (fun s ↦ supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s) env
    have houter_r : ((sumFinsetAlg (Finset.range (k + 1))
          (fun s ↦ supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s)).ops env : ℝ) ≤
        1 + 2 * ((k : ℝ) + 1) +
          ((localSpinEvalConst M.maxOrder + 26) * ((N : ℝ) + 1) ^ (M.maxOrder + 1)) *
            ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
      have houter' : (sumFinsetAlg (Finset.range (k + 1))
            (fun s ↦ supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s)).ops env ≤
          1 + 2 * (k + 1) + ∑ s ∈ Finset.range (k + 1),
            (supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s).ops env := by
        simpa [Finset.card_range] using houter
      have hc : ((sumFinsetAlg (Finset.range (k + 1))
            (fun s ↦ supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s)).ops env : ℝ) ≤
          1 + 2 * ((k + 1 : ℕ) : ℝ) + ∑ s ∈ Finset.range (k + 1),
            ((supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s).ops env : ℝ) := by
        exact_mod_cast houter'
      have hsum_bd : ∑ s ∈ Finset.range (k + 1),
            ((supportSumLayerFromTableAlg M N k hlt hAlg ωTable T s).ops env : ℝ) ≤
          ((localSpinEvalConst M.maxOrder + 26) * ((N : ℝ) + 1) ^ (M.maxOrder + 1)) *
            ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s hs ↦ hlayer s hs
      push_cast at hc ⊢; linarith
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hpow_step : ((N : ℝ) + 1) ^ (M.maxOrder + 1) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) :=
      pow_le_pow_right₀ hN1_ge (by omega)
    have hpow2 : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) :=
      pow_le_pow_right₀ hN1_ge (by omega)
    have hpow1 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) := by
      simpa using pow_le_pow_right₀ hN1_ge (show 1 ≤ M.maxOrder + 2 by omega)
    have hpow0 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) := one_le_pow₀ hN1_ge
    have hcoeff : localSpinEvalConst M.maxOrder + 26 + 35 ≤ pureEvalCostConst M.maxOrder := by
      rw [localSpinEvalConst_def, pureEvalCostConst_def]
      have hP_r : (2 : ℝ) ≤ M.maxOrder := by exact_mod_cast hP
      push_cast; nlinarith
    set S_sum := ∑ s ∈ Finset.range (k + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s
    have hS_nn : 0 ≤ S_sum := by linarith
    have hbig : 32 * ((N : ℝ) + 1) ^ 2 + 1 + 2 * ((k : ℝ) + 1) ≤
        35 * ((N : ℝ) + 1) ^ (M.maxOrder + 2) * S_sum := by
      have : 32 * ((N : ℝ) + 1) ^ 2 + 1 + 2 * ((k : ℝ) + 1) ≤
          35 * ((N : ℝ) + 1) ^ (M.maxOrder + 2) := by linarith
      nlinarith
    have hloc_nn : 0 ≤ localSpinEvalConst M.maxOrder + 26 := by
      linarith [localSpinEvalConst_pos M.maxOrder]
    have hterm2 : ((localSpinEvalConst M.maxOrder + 26) * ((N : ℝ) + 1) ^ (M.maxOrder + 1)) *
          S_sum ≤
        ((localSpinEvalConst M.maxOrder + 26) * ((N : ℝ) + 1) ^ (M.maxOrder + 2)) * S_sum :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_step hloc_nn) hS_nn
    have hcomb : (localSpinEvalConst M.maxOrder + 26 + 35) * ((N : ℝ) + 1) ^ (M.maxOrder + 2) *
          S_sum ≤ pureEvalCostConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 2) * S_sum :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hS_nn
    push_cast; linarith
  · have heq : N = k := by omega
    subst heq
    have hloc := localSpinAvgFromEdgeTableAlg_ops_le M N Finset.univ hAlg ωTable env
    rw [Finset.card_univ, Fintype.card_fin] at hloc
    have h2N : (2 : ℝ) ^ N ≤ ∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s := by
      simpa using Finset.single_le_sum (f := fun s ↦ (Nat.choose N s : ℝ) * (2 : ℝ) ^ s)
        (fun s _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have hconst_le : localSpinEvalConst M.maxOrder + 1 ≤ pureEvalCostConst M.maxOrder := by
      rw [localSpinEvalConst_def, pureEvalCostConst_def]; exact_mod_cast by nlinarith
    have hpow_step : ((N : ℝ) + 1) ^ (M.maxOrder + 1) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) :=
      pow_le_pow_right₀ hN1_ge (by omega)
    have hpow0 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (M.maxOrder + 2) * (2 : ℝ) ^ N :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1_ge) (one_le_pow₀ (by norm_num))
    calc ((localSpinAvgFromEdgeTableAlg M N Finset.univ hAlg ωTable).ops env : ℝ)
        ≤ (hAlg.ops env : ℝ) + localSpinEvalConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 1) *
            (2 : ℝ) ^ N := hloc
      _ ≤ 1 * (((N : ℝ) + 1) ^ (M.maxOrder + 2) * (2 : ℝ) ^ N) +
            localSpinEvalConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 2) * (2 : ℝ) ^ N :=
          add_le_add (hhOps_r.trans (by simpa using hpow0))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_step (localSpinEvalConst_pos _).le) (by positivity))
      _ = (localSpinEvalConst M.maxOrder + 1) * ((N : ℝ) + 1) ^ (M.maxOrder + 2) *
            (2 : ℝ) ^ N := by ring
      _ ≤ pureEvalCostConst M.maxOrder * ((N : ℝ) + 1) ^ (M.maxOrder + 2) *
            ∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * (2 : ℝ) ^ s :=
          mul_le_mul (mul_le_mul_of_nonneg_right hconst_le (by positivity)) h2N (by positivity)
            (mul_nonneg (pureEvalCostConst_pos _).le (by positivity))

end PureEvaluation

end Papers.arxiv_2610_37630
