module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pahan Dewasurendra, Subhashini
   Jayawardhana, "Self-Bounding Regret Matching+ in Potential Games and Product-Simplex
   Optimization", arXiv:2608.17417, https://arxiv.org/abs/2608.17417. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17417.PotentialGames
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic

/-!
# Fast Nash Equilibrium Computation: Lazy, Phased Lazy, and Ordinary Cyclic RM+

This module formalizes the remaining results of Section 4 (`sec:potential`) and Appendix E
(`app:nonlazy`) of `arXiv:2608.17417`:

* `lazyRMPlusIter`, `lazyCycleHasUpdate`, `potential_game_lazy_nash` (**Theorem 8**, `thm:lazy`,
  Equations `eq:lazybound` and `eq:lazyzero`): certified `ε`-Nash computation in at most
  `1 + B Δ_Φ / ε^2` full cycles (and `1 + √(m(m - 1)) Δ_Φ^2 / ε^2` from zero initialization).
* `phasedLazyIter`, `phasedLazyNonterminalCycles`, `potential_game_phased_lazy_nash`
  (Equation `eq:phased`): target-free phased lazy RM+ with thresholds `ε_k = 2^{-k}`, attaining
  an `ε_k`-Nash certificate in at most `4 B Δ_Φ / (3 ε_k^2)` total nonterminal cycles plus one
  certification cycle per phase.
* `l1Norm_productWeight_sub_le`, `bestResponseGap_sub_le_of_range_le_one`: total variation
  subadditivity for product distributions and best-response gap transfer under payoff range `≤ 1`.
* `potential_game_ordinary_cyclic_nash` (**Theorem 9**, `thm:nonlazy`, Equation `eq:nonlazy`):
  ordinary cyclic RM+ reaches an `ε`-Nash profile within `2 ⌈25 B Δ_Φ n^2 m / (δ^2 ε^2)⌉` cycles
  (holding for all `ε > 0`), and `nashGap G (x^k) → 0` along the cycle-end iterates.
-/

public section

namespace Papers.arxiv_2608_17417

open Finset Filter Cslib.GameTheory
open scoped Topology

section LazyRMPlus

variable {n : ℕ} [NeZero n] {S : Fin n → Type*} [∀ i, Fintype (S i)]

/-- Activation-indexed `ε`-lazy alternating RM+: at activation `t`, active player
`i = activeBlock n t` updates iff `ε < bestResponseGap G i x`, and skips otherwise. -/
noncomputable def lazyRMPlusIter (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ) :
    ℕ → (∀ i, S i → ℝ) × (∀ i, S i → ℝ)
  | 0 => (r₀, x₀)
  | t + 1 =>
    let p := lazyRMPlusIter G ε r₀ x₀ t
    let i := activeBlock n t
    @ite _ (ε < bestResponseGap G i p.2) (Classical.propDecidable _)
      (let u := utilityVec G p.2 i
       (Function.update p.1 i (rmPlusNextState (p.1 i) (p.2 i) u),
        Function.update p.2 i (rmPlusNextStrategy (p.1 i) (p.2 i) u)))
      p

/-- Regret states of `ε`-lazy alternating RM+ at activation `t`. -/
noncomputable def lazyRMPlusState (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) : ∀ i, S i → ℝ :=
  (lazyRMPlusIter G ε r₀ x₀ t).1

/-- Mixed strategy profile of `ε`-lazy alternating RM+ at activation `t`. -/
noncomputable def lazyRMPlusProfile (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) : ∀ i, S i → ℝ :=
  (lazyRMPlusIter G ε r₀ x₀ t).2

/-- Initial state of `lazyRMPlusState`. -/
@[simp]
theorem lazyRMPlusState_zero (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ) :
    lazyRMPlusState G ε r₀ x₀ 0 = r₀ := by rfl

/-- Initial profile of `lazyRMPlusProfile`. -/
@[simp]
theorem lazyRMPlusProfile_zero (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ) :
    lazyRMPlusProfile G ε r₀ x₀ 0 = x₀ := by rfl

/-- Transition of `ε`-lazy alternating RM+ when the active player's gap strictly exceeds `ε`. -/
theorem lazyRMPlus_succ_of_gt (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    {t : ℕ}
    (hgt : ε < bestResponseGap G (activeBlock n t) (lazyRMPlusProfile G ε r₀ x₀ t)) :
    let i := activeBlock n t
    let u := utilityVec G (lazyRMPlusProfile G ε r₀ x₀ t) i
    lazyRMPlusState G ε r₀ x₀ (t + 1) =
        Function.update (lazyRMPlusState G ε r₀ x₀ t) i
          (rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t i)
            (lazyRMPlusProfile G ε r₀ x₀ t i) u) ∧
      lazyRMPlusProfile G ε r₀ x₀ (t + 1) =
        Function.update (lazyRMPlusProfile G ε r₀ x₀ t) i
          (rmPlusNextStrategy (lazyRMPlusState G ε r₀ x₀ t i)
            (lazyRMPlusProfile G ε r₀ x₀ t i) u) := by
  unfold lazyRMPlusProfile at hgt
  have hiter : lazyRMPlusIter G ε r₀ x₀ (t + 1) =
      (Function.update (lazyRMPlusState G ε r₀ x₀ t) (activeBlock n t)
          (rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t (activeBlock n t))
            (lazyRMPlusProfile G ε r₀ x₀ t (activeBlock n t))
            (utilityVec G (lazyRMPlusProfile G ε r₀ x₀ t) (activeBlock n t))),
        Function.update (lazyRMPlusProfile G ε r₀ x₀ t) (activeBlock n t)
          (rmPlusNextStrategy (lazyRMPlusState G ε r₀ x₀ t (activeBlock n t))
            (lazyRMPlusProfile G ε r₀ x₀ t (activeBlock n t))
            (utilityVec G (lazyRMPlusProfile G ε r₀ x₀ t) (activeBlock n t)))) := by
    simp only [lazyRMPlusIter, lazyRMPlusState, lazyRMPlusProfile, hgt, ite_true]
  exact ⟨congrArg Prod.fst hiter, congrArg Prod.snd hiter⟩

/-- Transition of `ε`-lazy alternating RM+ when the active player's gap is at most `ε`. -/
theorem lazyRMPlus_succ_of_le (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    {t : ℕ}
    (hle : bestResponseGap G (activeBlock n t) (lazyRMPlusProfile G ε r₀ x₀ t) ≤ ε) :
    lazyRMPlusState G ε r₀ x₀ (t + 1) = lazyRMPlusState G ε r₀ x₀ t ∧
      lazyRMPlusProfile G ε r₀ x₀ (t + 1) = lazyRMPlusProfile G ε r₀ x₀ t := by
  unfold lazyRMPlusProfile at hle
  have hiter : lazyRMPlusIter G ε r₀ x₀ (t + 1) = lazyRMPlusIter G ε r₀ x₀ t := by
    simp only [lazyRMPlusIter, not_lt.2 hle, ite_false]
  exact ⟨congrArg Prod.fst hiter, congrArg Prod.snd hiter⟩

/-- Predicate stating that cycle `k` of `ε`-lazy alternating RM+ executes at least one update. -/
def lazyCycleHasUpdate (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) : Prop :=
  ∃ i : Fin n, ε < bestResponseGap G i (lazyRMPlusProfile G ε r₀ x₀ (k * n + i.val))

/-- Every activation of `ε`-lazy alternating RM+ preserves `IsConsistentRegretState`. -/
theorem isConsistentRegretState_lazyRMPlus (G : PayoffGame (Fin n) S) (ε : ℝ)
    {r₀ x₀ : ∀ i, S i → ℝ} (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i))
    (t : ℕ) (i : Fin n) :
    IsConsistentRegretState (lazyRMPlusState G ε r₀ x₀ t i)
      (lazyRMPlusProfile G ε r₀ x₀ t i) := by
  induction t generalizing i with
  | zero => exact h₀ i
  | succ t ih =>
    by_cases hupd : ε < bestResponseGap G (activeBlock n t) (lazyRMPlusProfile G ε r₀ x₀ t)
    · have hstep := lazyRMPlus_succ_of_gt G ε r₀ x₀ hupd
      rw [hstep.1, hstep.2]
      by_cases hact : i = activeBlock n t
      · subst hact
        rw [Function.update_self, Function.update_self]
        exact isConsistentRegretState_next (ih _) _
      · rw [Function.update_of_ne hact, Function.update_of_ne hact]
        exact ih i
    · have hstep := lazyRMPlus_succ_of_le G ε r₀ x₀ (not_lt.1 hupd)
      rw [hstep.1, hstep.2]
      exact ih i

/-- One-step potential monotonicity and telescopic norm charge for `ε`-lazy alternating RM+:
at every activation `t`,
1. `0 ≤ Φ(x^{t+1}) - Φ(x^t)`,
2. for every player `j`, `‖r_{t+1, j}‖₂ - ‖r_{t, j}‖₂ ≤ √(m_j - 1) (Φ(x^{t+1}) - Φ(x^t))`. -/
theorem lazyRMPlus_step_charge {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) (ε : ℝ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (t : ℕ) :
    0 ≤ multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (t + 1)) -
        multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t) ∧
      ∀ j : Fin n,
        l2Norm (lazyRMPlusState G ε r₀ x₀ (t + 1) j) -
            l2Norm (lazyRMPlusState G ε r₀ x₀ t j) ≤
          Real.sqrt (Fintype.card (S j) - 1 : ℕ) *
            (multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (t + 1)) -
              multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t)) := by
  set i := activeBlock n t
  set u := utilityVec G (lazyRMPlusProfile G ε r₀ x₀ t) i
  have hcons := isConsistentRegretState_lazyRMPlus G ε h₀ t
  by_cases hupd : ε < bestResponseGap G i (lazyRMPlusProfile G ε r₀ x₀ t)
  · have hstep := lazyRMPlus_succ_of_gt G ε r₀ x₀ hupd
    have hnext_mix := isMixedStrategy_rmPlusNextStrategy (lazyRMPlusState G ε r₀ x₀ t i)
      (hcons i).isMixedStrategy u
    have hpot : multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (t + 1)) -
        multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t) =
        rmPlusForwardGain (lazyRMPlusState G ε r₀ x₀ t i)
          (lazyRMPlusProfile G ε r₀ x₀ t i) u := by
      rw [hstep.2, multilinearPotential_update_sub hΦ (fun j ↦ (hcons j).isMixedStrategy) i
        hnext_mix, rmPlusForwardGain_eq_sum]
    have hD0 : 0 ≤ rmPlusForwardGain (lazyRMPlusState G ε r₀ x₀ t i)
        (lazyRMPlusProfile G ε r₀ x₀ t i) u := rmPlus_forwardGain_nonneg (hcons i) u
    refine ⟨hpot ▸ hD0, fun j ↦ ?_⟩
    rw [hpot, hstep.1]
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact rmPlus_sharp_charge (hcons _) u
    · rw [Function.update_of_ne hji, sub_self]
      exact mul_nonneg (Real.sqrt_nonneg _) hD0
  · have hstep := lazyRMPlus_succ_of_le G ε r₀ x₀ (not_lt.1 hupd)
    rw [hstep.1, hstep.2, sub_self]
    exact ⟨le_rfl, fun j ↦ by rw [sub_self, mul_zero]⟩

/-- Telescopic norm-potential invariant for `ε`-lazy alternating RM+: for every activation `t` and
every player `j`,
`‖r_{t, j}‖₂ - ‖r_{0, j}‖₂ ≤ √(m_j - 1) (Φ(x^t) - Φ(x^0))` and `Φ(x^0) ≤ Φ(x^t)`. -/
theorem lazyRMPlus_telescopic_norm_bound {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) (ε : ℝ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (t : ℕ) :
    multilinearPotential Φ x₀ ≤ multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t) ∧
      ∀ j : Fin n,
        l2Norm (lazyRMPlusState G ε r₀ x₀ t j) ≤
          l2Norm (r₀ j) + Real.sqrt (Fintype.card (S j) - 1 : ℕ) *
            (multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t) -
              multilinearPotential Φ x₀) := by
  induction t with
  | zero =>
    exact ⟨le_rfl, fun j ↦ by simp [lazyRMPlusState_zero, lazyRMPlusProfile_zero]⟩
  | succ t ih =>
    have hstep := lazyRMPlus_step_charge hΦ ε h₀ t
    refine ⟨by linarith [ih.1, hstep.1], fun j ↦ ?_⟩
    have h1 := ih.2 j
    have h2 := hstep.2 j
    linarith

/-- If a cycle `k` of `ε`-lazy alternating RM+ has no update, then the profile stays constant
throughout cycle `k` and is an `ε`-Nash equilibrium. -/
theorem lazyRMPlus_isEpsNash_of_no_update (G : PayoffGame (Fin n) S) (ε : ℝ)
    {r₀ x₀ : ∀ i, S i → ℝ} (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) {k : ℕ}
    (hno : ¬ lazyCycleHasUpdate G ε r₀ x₀ k) :
    lazyRMPlusProfile G ε r₀ x₀ ((k + 1) * n) = lazyRMPlusProfile G ε r₀ x₀ (k * n) ∧
      IsEpsNash G ε (lazyRMPlusProfile G ε r₀ x₀ ((k + 1) * n)) := by
  have hno' : ∀ i : Fin n, bestResponseGap G i (lazyRMPlusProfile G ε r₀ x₀ (k * n + i.val)) ≤ ε :=
    fun i ↦ not_lt.1 fun hlt ↦ hno ⟨i, hlt⟩
  have hconst : ∀ j ≤ n, lazyRMPlusProfile G ε r₀ x₀ (k * n + j) =
      lazyRMPlusProfile G ε r₀ x₀ (k * n) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_lt : j < n := by omega
      let idx : Fin n := ⟨j, hj_lt⟩
      have hab : activeBlock n (k * n + j) = idx := activeBlock_mul_add k idx
      have hle : bestResponseGap G (activeBlock n (k * n + j))
          (lazyRMPlusProfile G ε r₀ x₀ (k * n + j)) ≤ ε := by
        rw [hab]
        exact hno' idx
      have hstep := (lazyRMPlus_succ_of_le G ε r₀ x₀ hle).2
      rw [← Nat.add_assoc, hstep, ih (by omega)]
  have hend : lazyRMPlusProfile G ε r₀ x₀ ((k + 1) * n) = lazyRMPlusProfile G ε r₀ x₀ (k * n) := by
    rw [Nat.succ_mul]
    exact hconst n le_rfl
  refine ⟨hend, isEpsNash_iff.2
    ⟨fun i ↦ (isConsistentRegretState_lazyRMPlus G ε h₀ _ i).isMixedStrategy, fun i ↦ ?_⟩⟩
  rw [hend, ← hconst i.val i.isLt.le]
  exact hno' i

/-- Strict potential increase on any nonterminal cycle `k` under a uniform `ℓ₁` state upper bound
`Bmax` along the trajectory. -/
theorem lazyRMPlus_nonterminal_cycle_gain {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {ε : ℝ} (hε : 0 < ε) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) {Bmax : ℝ}
    (hB : ∀ t j, l1Norm (lazyRMPlusState G ε r₀ x₀ t j) ≤ Bmax) {k : ℕ}
    (hupd : lazyCycleHasUpdate G ε r₀ x₀ k) :
    0 < Bmax ∧
      ε ^ 2 / Bmax <
        multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ ((k + 1) * n)) -
          multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n)) := by
  obtain ⟨i, hi⟩ := hupd
  set t := k * n + i.val
  have hab : activeBlock n t = i := activeBlock_mul_add k i
  have hcons := isConsistentRegretState_lazyRMPlus G ε h₀ t
  set u := utilityVec G (lazyRMPlusProfile G ε r₀ x₀ t) i
  have hlt : ε < bestResponseGap G (activeBlock n t) (lazyRMPlusProfile G ε r₀ x₀ t) := by
    rwa [hab]
  have hstep := lazyRMPlus_succ_of_gt G ε r₀ x₀ hlt
  have hst : lazyRMPlusState G ε r₀ x₀ (t + 1) i =
      rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t i)
        (lazyRMPlusProfile G ε r₀ x₀ t i) u := by
    rw [hstep.1, hab, Function.update_self]
  have hpr : lazyRMPlusProfile G ε r₀ x₀ (t + 1) =
      Function.update (lazyRMPlusProfile G ε r₀ x₀ t) i
        (rmPlusNextStrategy (lazyRMPlusState G ε r₀ x₀ t i)
          (lazyRMPlusProfile G ε r₀ x₀ t i) u) := by
    rw [hstep.2, hab]
  have hnext_mix := isMixedStrategy_rmPlusNextStrategy (lazyRMPlusState G ε r₀ x₀ t i)
    (hcons i).isMixedStrategy u
  have hpot_t : multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (t + 1)) -
      multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t) =
      rmPlusForwardGain (lazyRMPlusState G ε r₀ x₀ t i)
        (lazyRMPlusProfile G ε r₀ x₀ t i) u := by
    rw [hpr, multilinearPotential_update_sub hΦ (fun j ↦ (hcons j).isMixedStrategy) i hnext_mix,
      rmPlusForwardGain_eq_sum]
  have hq_gt : ε < l2Norm (rmPlusStepIncrement (lazyRMPlusState G ε r₀ x₀ t i)
      (lazyRMPlusProfile G ε r₀ x₀ t i) u) := by
    rw [bestResponseGap_eq] at hi
    exact lt_of_lt_of_le hi
      (simplexGapOfUtility_le_l2Norm_stepIncrement (hcons i).nonneg (hcons i).isMixedStrategy u)
  have hs'_pos : 0 < l1Norm (rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t i)
      (lazyRMPlusProfile G ε r₀ x₀ t i) u) := by
    -- Since `‖q‖₂ > ε > 0` and `R'^2 - R^2 ≥ ‖q‖₂^2 > 0`, `R' > 0`, hence `s' ≥ R' > 0`.
    have hsq := rmPlus_sq_stepIncrement_le_sq_norm_sub (hcons i) u
    have hR'pos : 0 < l2Norm (rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t i)
        (lazyRMPlusProfile G ε r₀ x₀ t i) u) := by
      have hqpos : 0 < l2Norm (rmPlusStepIncrement (lazyRMPlusState G ε r₀ x₀ t i)
          (lazyRMPlusProfile G ε r₀ x₀ t i) u) := hε.trans hq_gt
      have hsq_pos : 0 < l2Norm (rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t i)
          (lazyRMPlusProfile G ε r₀ x₀ t i) u) ^ 2 := by
        nlinarith [sq_nonneg (l2Norm (lazyRMPlusState G ε r₀ x₀ t i))]
      exact lt_of_le_of_ne (l2Norm_nonneg _) (fun h0 ↦ by rw [← h0] at hsq_pos; norm_num at hsq_pos)
    exact hR'pos.trans_le (l2Norm_le_l1Norm _)
  have hs'_le_B : l1Norm (rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t i)
      (lazyRMPlusProfile G ε r₀ x₀ t i) u) ≤ Bmax := by
    rw [← hst]
    exact hB (t + 1) i
  have hBpos : 0 < Bmax := hs'_pos.trans_le hs'_le_B
  have hgain_t : ε ^ 2 / Bmax <
      multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (t + 1)) -
        multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t) := by
    rw [hpot_t]
    have hstep := rmPlus_stepgain (hcons i) u hs'_pos
    have hsq_lt : ε ^ 2 < l2Norm (rmPlusStepIncrement (lazyRMPlusState G ε r₀ x₀ t i)
        (lazyRMPlusProfile G ε r₀ x₀ t i) u) ^ 2 := by
      nlinarith
    have hdiv1 : ε ^ 2 / Bmax <
        l2Norm (rmPlusStepIncrement (lazyRMPlusState G ε r₀ x₀ t i)
          (lazyRMPlusProfile G ε r₀ x₀ t i) u) ^ 2 / Bmax :=
      div_lt_div_of_pos_right hsq_lt hBpos
    have hdiv2 : l2Norm (rmPlusStepIncrement (lazyRMPlusState G ε r₀ x₀ t i)
          (lazyRMPlusProfile G ε r₀ x₀ t i) u) ^ 2 / Bmax ≤
        l2Norm (rmPlusStepIncrement (lazyRMPlusState G ε r₀ x₀ t i)
          (lazyRMPlusProfile G ε r₀ x₀ t i) u) ^ 2 /
          l1Norm (rmPlusNextState (lazyRMPlusState G ε r₀ x₀ t i)
            (lazyRMPlusProfile G ε r₀ x₀ t i) u) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hs'_pos hs'_le_B
    linarith
  -- Cycle gain is at least activation `t`'s gain since all activations in cycle `k` are `≥ 0`.
  have hcycle_ge : multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (t + 1)) -
      multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ t) ≤
      multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ ((k + 1) * n)) -
        multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n)) := by
    have htele : multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ ((k + 1) * n)) -
        multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n)) =
        ∑ j : Fin n,
          (multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n + j.val + 1)) -
            multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n + j.val))) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
          multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n + j + 1)) -
            multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n + j))),
        Nat.succ_mul]
      have hsum := sum_range_sub (fun j ↦
        multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n + j))) n
      simpa only [Nat.add_zero, Nat.add_assoc] using hsum.symm
    rw [htele]
    exact single_le_sum (fun j _ ↦ (lazyRMPlus_step_charge hΦ ε h₀ (k * n + j.val)).1) (mem_univ i)
  exact ⟨hBpos, hgain_t.trans_le hcycle_ge⟩

variable [∀ i, Nonempty (S i)]

/-- **Theorem 8 (Fast lazy Nash computation, `thm:lazy`, Equations `eq:lazybound` and
`eq:lazyzero`)**:
for any `ε > 0`, `ε`-lazy alternating RM+ reaches a certified `ε`-Nash equilibrium (a full cycle
with no update) within `1 + B Δ_Φ / ε^2` full cycles (`k₀ + 1 ≤ 1 + B Δ_Φ / ε^2`).
With zero initialization (`r₀ = 0`) and `m = max_i m_i`, this is at most
`1 + √(m (m - 1)) Δ_Φ^2 / ε^2`. -/
theorem potential_game_lazy_nash {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {ε : ℝ} (hε : 0 < ε) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) :
    let B := potentialMaxL1Bound Φ r₀
    let m := productMaxCard S
    ∃ k₀ : ℕ,
      (∀ k < k₀, lazyCycleHasUpdate G ε r₀ x₀ k) ∧
      ¬ lazyCycleHasUpdate G ε r₀ x₀ k₀ ∧
      IsEpsNash G ε (lazyRMPlusProfile G ε r₀ x₀ ((k₀ + 1) * n)) ∧
      ((k₀ + 1 : ℕ) : ℝ) ≤ 1 + B * potentialRange Φ / ε ^ 2 ∧
      ((∀ i, r₀ i = 0) →
        ((k₀ + 1 : ℕ) : ℝ) ≤
          1 + Real.sqrt ((m * (m - 1) : ℕ) : ℝ) * potentialRange Φ ^ 2 / ε ^ 2) := by
  classical
  intro B m
  -- Uniform `ℓ₁` bound `‖r_{t, j}‖₁ ≤ B` along the lazy trajectory.
  have hB_unif : ∀ t j, l1Norm (lazyRMPlusState G ε r₀ x₀ t j) ≤ B := by
    intro t j
    have htele := (lazyRMPlus_telescopic_norm_bound hΦ ε h₀ t).2 j
    have hΔ := multilinearPotential_sub_le_potentialRange Φ
      (fun i ↦ (h₀ i).isMixedStrategy)
      (fun i ↦ (isConsistentRegretState_lazyRMPlus G ε h₀ t i).isMixedStrategy)
    have hR : l2Norm (lazyRMPlusState G ε r₀ x₀ t j) ≤
        l2Norm (r₀ j) + Real.sqrt (Fintype.card (S j) - 1 : ℕ) * potentialRange Φ :=
      htele.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ (Real.sqrt_nonneg _)))
    have hsqrt_prod : Real.sqrt (Fintype.card (S j) : ℝ) *
        Real.sqrt (Fintype.card (S j) - 1 : ℕ) =
        Real.sqrt ((Fintype.card (S j) * (Fintype.card (S j) - 1) : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_mul]
    calc l1Norm (lazyRMPlusState G ε r₀ x₀ t j)
        ≤ Real.sqrt (Fintype.card (S j) : ℝ) * l2Norm (lazyRMPlusState G ε r₀ x₀ t j) :=
          l1Norm_le_sqrt_card_mul_l2Norm _
      _ ≤ Real.sqrt (Fintype.card (S j) : ℝ) *
            (l2Norm (r₀ j) + Real.sqrt (Fintype.card (S j) - 1 : ℕ) * potentialRange Φ) :=
          mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
      _ = potentialL1Bound Φ r₀ j := by
          rw [potentialL1Bound_eq, mul_add, ← mul_assoc, hsqrt_prod]
      _ ≤ B := potentialL1Bound_le_max Φ r₀ j
  -- Any prefix of `K` consecutive nonterminal cycles satisfies `(K : ℝ) ≤ B Δ_Φ / ε^2`.
  have hprefix_le : ∀ K : ℕ, (∀ k < K, lazyCycleHasUpdate G ε r₀ x₀ k) →
      (K : ℝ) ≤ B * potentialRange Φ / ε ^ 2 := by
    intro K hall
    cases K with
    | zero =>
      simp only [Nat.cast_zero]
      exact div_nonneg (mul_nonneg (potentialMaxL1Bound_nonneg Φ r₀) (potentialRange_nonneg Φ))
        (sq_nonneg ε)
    | succ K' =>
      have h0 := lazyRMPlus_nonterminal_cycle_gain hΦ hε h₀ hB_unif (hall 0 (Nat.zero_lt_succ K'))
      have hBpos : 0 < B := h0.1
      have hsum_gt : ((K' + 1 : ℕ) : ℝ) * (ε ^ 2 / B) < potentialRange Φ := by
        have hlt : ∑ _k ∈ range (K' + 1), (ε ^ 2 / B) <
            ∑ k ∈ range (K' + 1),
              (multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ ((k + 1) * n)) -
                multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n))) :=
          sum_lt_sum_of_nonempty ⟨0, mem_range.2 (Nat.zero_lt_succ K')⟩
            fun k hk ↦ (lazyRMPlus_nonterminal_cycle_gain hΦ hε h₀ hB_unif
              (hall k (mem_range.1 hk))).2
        rw [sum_const, card_range, nsmul_eq_mul,
          sum_range_sub (fun k ↦ multilinearPotential Φ (lazyRMPlusProfile G ε r₀ x₀ (k * n)))
            (K' + 1), Nat.zero_mul, lazyRMPlusProfile_zero] at hlt
        have hΔ := multilinearPotential_sub_le_potentialRange Φ
          (fun j ↦ (h₀ j).isMixedStrategy)
          (fun j ↦ (isConsistentRegretState_lazyRMPlus G ε h₀ ((K' + 1) * n) j).isMixedStrategy)
        exact hlt.trans_le hΔ
      have h1 : ((K' + 1 : ℕ) : ℝ) * ε ^ 2 < B * potentialRange Φ := by
        have h' := (mul_lt_mul_iff_right₀ hBpos).2 hsum_gt
        have hrew : ((K' + 1 : ℕ) : ℝ) * (ε ^ 2 / B) * B = ((K' + 1 : ℕ) : ℝ) * ε ^ 2 := by
          field_simp [hBpos.ne']
        linarith
      exact (le_div_iff₀ (sq_pos_of_pos hε)).2 h1.le
  -- Existence of a terminal cycle `k₀`.
  have hex : ∃ k, ¬ lazyCycleHasUpdate G ε r₀ x₀ k := by
    by_contra hne
    push Not at hne
    let N := Nat.floor (B * potentialRange Φ / ε ^ 2) + 1
    have hle := hprefix_le N (fun k _ ↦ hne k)
    have hgt : B * potentialRange Φ / ε ^ 2 < (N : ℝ) := by
      have hfl := Nat.lt_floor_add_one (B * potentialRange Φ / ε ^ 2)
      dsimp only [N]
      push_cast
      linarith
    linarith
  let k₀ := Nat.find hex
  have hk₀_no : ¬ lazyCycleHasUpdate G ε r₀ x₀ k₀ := Nat.find_spec hex
  have hk₀_prev : ∀ k < k₀, lazyCycleHasUpdate G ε r₀ x₀ k :=
    fun k hk ↦ not_not.1 (Nat.find_min hex hk)
  have hk₀_le : (k₀ : ℝ) ≤ B * potentialRange Φ / ε ^ 2 := hprefix_le k₀ hk₀_prev
  have hk₀_bound : ((k₀ + 1 : ℕ) : ℝ) ≤ 1 + B * potentialRange Φ / ε ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hnash := (lazyRMPlus_isEpsNash_of_no_update G ε h₀ hk₀_no).2
  refine ⟨k₀, hk₀_prev, hk₀_no, hnash, hk₀_bound, fun hr0 ↦ ?_⟩
  -- Zero-initialization bound (`eq:lazyzero`).
  have hB_le : B ≤ Real.sqrt ((m * (m - 1) : ℕ) : ℝ) * potentialRange Φ := by
    rw [potentialMaxL1Bound_le_iff]
    intro i
    rw [potentialL1Bound_eq, hr0 i, l2Norm_zero, mul_zero, zero_add]
    have hmi : Fintype.card (S i) ≤ m := le_productMaxCard S i
    have hprod_le : Fintype.card (S i) * (Fintype.card (S i) - 1) ≤ m * (m - 1) :=
      Nat.mul_le_mul hmi (Nat.sub_le_sub_right hmi 1)
    have hsqrt_le : Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) ≤
        Real.sqrt ((m * (m - 1) : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hprod_le)
    exact mul_le_mul_of_nonneg_right hsqrt_le (potentialRange_nonneg Φ)
  calc ((k₀ + 1 : ℕ) : ℝ)
      ≤ 1 + B * potentialRange Φ / ε ^ 2 := hk₀_bound
    _ ≤ 1 + (Real.sqrt ((m * (m - 1) : ℕ) : ℝ) * potentialRange Φ) * potentialRange Φ / ε ^ 2 := by
        gcongr
        exact potentialRange_nonneg Φ
    _ = 1 + Real.sqrt ((m * (m - 1) : ℕ) : ℝ) * potentialRange Φ ^ 2 / ε ^ 2 := by ring

/-- First terminal (no-update) cycle index of `ε`-lazy alternating RM+ (0 if none exists). -/
noncomputable def lazyFirstTerminalCycle (G : PayoffGame (Fin n) S) (ε : ℝ)
    (r₀ x₀ : ∀ i, S i → ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ k, ¬ lazyCycleHasUpdate G ε r₀ x₀ k then Nat.find h else 0

/-- State and profile produced at the end of a single `ε`-lazy phase (after the certifying
no-update cycle). -/
noncomputable def lazyPhaseEnd (G : PayoffGame (Fin n) S) (ε : ℝ) (r₀ x₀ : ∀ i, S i → ℝ) :
    (∀ i, S i → ℝ) × (∀ i, S i → ℝ) :=
  lazyRMPlusIter G ε r₀ x₀ ((lazyFirstTerminalCycle G ε r₀ x₀ + 1) * n)

/-- Phased lazy alternating RM+ (Section 4, Equation `eq:phased`): phase `j` runs `2^{-j}`-lazy
alternating RM+ from the state/profile left by phase `j - 1` without resetting regret states. -/
noncomputable def phasedLazyIter (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ) :
    ℕ → (∀ i, S i → ℝ) × (∀ i, S i → ℝ)
  | 0 => (r₀, x₀)
  | k + 1 =>
    let p := phasedLazyIter G r₀ x₀ k
    lazyPhaseEnd G ((2 : ℝ)⁻¹ ^ k) p.1 p.2

/-- Number of nonterminal cycles executed during phase `j` (`ε_j = 2^{-j}`). -/
noncomputable def phasedLazyNonterminalCycles (G : PayoffGame (Fin n) S)
    (r₀ x₀ : ∀ i, S i → ℝ) (j : ℕ) : ℕ :=
  let p := phasedLazyIter G r₀ x₀ j
  lazyFirstTerminalCycle G ((2 : ℝ)⁻¹ ^ j) p.1 p.2

/-- **Phased lazy certified Nash computation (Equation `eq:phased`, Section 4)**:
with phases `ε_j = 2^{-j}` and no state resets, after phase `k` (index `k + 1`), the retained
profile is a certified `ε_k`-Nash equilibrium and the total number of nonterminal cycles across
phases `0, ..., k` is at most `(4 B Δ_Φ) / (3 ε_k^2)`. -/
theorem potential_game_phased_lazy_nash {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (k : ℕ) :
    let B := potentialMaxL1Bound Φ r₀
    let ε : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ ^ j
    IsEpsNash G (ε k) (phasedLazyIter G r₀ x₀ (k + 1)).2 ∧
      (∑ j ∈ range (k + 1), (phasedLazyNonterminalCycles G r₀ x₀ j : ℝ)) ≤
        4 * B * potentialRange Φ / (3 * ε k ^ 2) := by
  classical
  intro B ε
  -- Inductive invariant across phases `j`: consistency, potential monotonicity, telescopic norm
  -- bound relative to `(r₀, x₀)`, and per-phase nonterminal cycle bound.
  have hinv : ∀ m : ℕ,
      let p := phasedLazyIter G r₀ x₀ m
      (∀ i, IsConsistentRegretState (p.1 i) (p.2 i)) ∧
      multilinearPotential Φ x₀ ≤ multilinearPotential Φ p.2 ∧
      (∀ i, l2Norm (p.1 i) ≤ l2Norm (r₀ i) + Real.sqrt (Fintype.card (S i) - 1 : ℕ) *
        (multilinearPotential Φ p.2 - multilinearPotential Φ x₀)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨h₀, le_rfl, fun i ↦ ?_⟩
      simp [phasedLazyIter]
    | succ m ih =>
      set p := phasedLazyIter G r₀ x₀ m
      have htele := lazyRMPlus_telescopic_norm_bound hΦ (ε m) ih.1
        ((lazyFirstTerminalCycle G (ε m) p.1 p.2 + 1) * n)
      refine ⟨fun i ↦ isConsistentRegretState_lazyRMPlus G (ε m) ih.1 _ i,
        ih.2.1.trans htele.1, fun i ↦ ?_⟩
      change l2Norm (lazyRMPlusState G (ε m) p.1 p.2
          ((lazyFirstTerminalCycle G (ε m) p.1 p.2 + 1) * n) i) ≤
        l2Norm (r₀ i) + Real.sqrt (Fintype.card (S i) - 1 : ℕ) *
          (multilinearPotential Φ (lazyRMPlusProfile G (ε m) p.1 p.2
            ((lazyFirstTerminalCycle G (ε m) p.1 p.2 + 1) * n)) -
            multilinearPotential Φ x₀)
      have h1 := ih.2.2 i
      have h2 := htele.2 i
      linarith
  -- Per-phase certificate and nonterminal cycle bound `N_j ≤ B Δ_Φ / ε_j^2`.
  have hphase : ∀ j : ℕ,
      IsEpsNash G (ε j) (phasedLazyIter G r₀ x₀ (j + 1)).2 ∧
        (phasedLazyNonterminalCycles G r₀ x₀ j : ℝ) ≤ B * potentialRange Φ / ε j ^ 2 := by
    intro j
    set p := phasedLazyIter G r₀ x₀ j
    have hεj : 0 < ε j := by positivity
    have hinv_j := hinv j
    -- Every activation inside phase `j` stays bounded in `ℓ₁` by `B`.
    have hB_phase : ∀ t i, l1Norm (lazyRMPlusState G (ε j) p.1 p.2 t i) ≤ B := by
      intro t i
      have htele := (lazyRMPlus_telescopic_norm_bound hΦ (ε j) hinv_j.1 t).2 i
      have hΔ := multilinearPotential_sub_le_potentialRange Φ
        (fun l ↦ (h₀ l).isMixedStrategy)
        (fun l ↦ (isConsistentRegretState_lazyRMPlus G (ε j) hinv_j.1 t l).isMixedStrategy)
      have hR : l2Norm (lazyRMPlusState G (ε j) p.1 p.2 t i) ≤
          l2Norm (r₀ i) + Real.sqrt (Fintype.card (S i) - 1 : ℕ) * potentialRange Φ := by
        have h1 := hinv_j.2.2 i
        have hmul := mul_le_mul_of_nonneg_left hΔ (Real.sqrt_nonneg (Fintype.card (S i) - 1 : ℕ))
        linarith
      have hsqrt_prod : Real.sqrt (Fintype.card (S i) : ℝ) *
          Real.sqrt (Fintype.card (S i) - 1 : ℕ) =
          Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_mul]
      calc l1Norm (lazyRMPlusState G (ε j) p.1 p.2 t i)
          ≤ Real.sqrt (Fintype.card (S i) : ℝ) * l2Norm (lazyRMPlusState G (ε j) p.1 p.2 t i) :=
            l1Norm_le_sqrt_card_mul_l2Norm _
        _ ≤ Real.sqrt (Fintype.card (S i) : ℝ) *
              (l2Norm (r₀ i) + Real.sqrt (Fintype.card (S i) - 1 : ℕ) * potentialRange Φ) :=
            mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
        _ = potentialL1Bound Φ r₀ i := by
            rw [potentialL1Bound_eq, mul_add, ← mul_assoc, hsqrt_prod]
        _ ≤ B := potentialL1Bound_le_max Φ r₀ i
    -- Existence of a terminal cycle (via Theorem 8 from `p`).
    obtain ⟨k₁, -, hk₁_no, -, -, -⟩ := potential_game_lazy_nash hΦ hεj hinv_j.1
    have hex : ∃ k', ¬ lazyCycleHasUpdate G (ε j) p.1 p.2 k' := ⟨k₁, hk₁_no⟩
    have hN_eq : phasedLazyNonterminalCycles G r₀ x₀ j = Nat.find hex := by
      unfold phasedLazyNonterminalCycles lazyFirstTerminalCycle
      exact dite_eq_left hex
    set N := phasedLazyNonterminalCycles G r₀ x₀ j
    have hN_no : ¬ lazyCycleHasUpdate G (ε j) p.1 p.2 N := hN_eq.symm ▸ Nat.find_spec hex
    have hN_prev : ∀ k' < N, lazyCycleHasUpdate G (ε j) p.1 p.2 k' := fun k' hk' ↦
      not_not.1 (Nat.find_min hex (hN_eq ▸ hk'))
    have hnash_j : IsEpsNash G (ε j) (phasedLazyIter G r₀ x₀ (j + 1)).2 := by
      exact (lazyRMPlus_isEpsNash_of_no_update G (ε j) hinv_j.1 hN_no).2
    have hN_le : (N : ℝ) ≤ B * potentialRange Φ / ε j ^ 2 := by
      cases hN0 : N with
      | zero =>
        simp only [Nat.cast_zero]
        exact div_nonneg (mul_nonneg (potentialMaxL1Bound_nonneg Φ r₀) (potentialRange_nonneg Φ))
          (sq_nonneg _)
      | succ N' =>
        have h0 := lazyRMPlus_nonterminal_cycle_gain hΦ hεj hinv_j.1 hB_phase
          (hN_prev 0 (by omega))
        have hBpos : 0 < B := h0.1
        have hsum_gt : ((N' + 1 : ℕ) : ℝ) * (ε j ^ 2 / B) < potentialRange Φ := by
          have hlt : ∑ _k ∈ range (N' + 1), (ε j ^ 2 / B) <
              ∑ k' ∈ range (N' + 1),
                (multilinearPotential Φ (lazyRMPlusProfile G (ε j) p.1 p.2 ((k' + 1) * n)) -
                  multilinearPotential Φ (lazyRMPlusProfile G (ε j) p.1 p.2 (k' * n))) :=
            sum_lt_sum_of_nonempty ⟨0, mem_range.2 (Nat.zero_lt_succ N')⟩ fun k' hk' ↦
              (lazyRMPlus_nonterminal_cycle_gain hΦ hεj hinv_j.1 hB_phase
                (hN_prev k' (by have := mem_range.1 hk'; omega))).2
          rw [sum_const, card_range, nsmul_eq_mul,
            sum_range_sub (fun k' ↦
              multilinearPotential Φ (lazyRMPlusProfile G (ε j) p.1 p.2 (k' * n))) (N' + 1),
            Nat.zero_mul, lazyRMPlusProfile_zero] at hlt
          have hΔ := multilinearPotential_sub_le_potentialRange Φ
            (fun l ↦ (hinv_j.1 l).isMixedStrategy)
            (fun l ↦ (isConsistentRegretState_lazyRMPlus G (ε j) hinv_j.1
              ((N' + 1) * n) l).isMixedStrategy)
          exact hlt.trans_le hΔ
        have h1 : ((N' + 1 : ℕ) : ℝ) * ε j ^ 2 < B * potentialRange Φ := by
          have h' := (mul_lt_mul_iff_right₀ hBpos).2 hsum_gt
          have hrew : ((N' + 1 : ℕ) : ℝ) * (ε j ^ 2 / B) * B = ((N' + 1 : ℕ) : ℝ) * ε j ^ 2 := by
            field_simp [hBpos.ne']
          linarith
        exact (le_div_iff₀ (sq_pos_of_pos hεj)).2 h1.le
    exact ⟨hnash_j, hN_le⟩
  -- Geometric series bound `∑_{j=0}^k (ε_j^2)⁻¹ ≤ 4 / (3 ε_k^2)`.
  have hgeom : ∑ j ∈ range (k + 1), (ε j ^ 2)⁻¹ ≤ 4 / (3 * ε k ^ 2) := by
    have hpow : ∀ j : ℕ, (ε j ^ 2)⁻¹ = (4 : ℝ) ^ j := fun j ↦ by
      dsimp only [ε]
      rw [← pow_mul, inv_pow, inv_inv, mul_comm, pow_mul]
      norm_num
    have hsum4 : 3 * ∑ j ∈ range (k + 1), (4 : ℝ) ^ j = (4 : ℝ) ^ (k + 1) - 1 := by
      induction k with
      | zero => norm_num
      | succ m ih =>
        rw [sum_range_succ, mul_add, ih]
        ring
    have hrew : ∑ j ∈ range (k + 1), (ε j ^ 2)⁻¹ = ∑ j ∈ range (k + 1), (4 : ℝ) ^ j :=
      sum_congr rfl fun j _ ↦ hpow j
    rw [hrew]
    have hεk_inv : 4 / (3 * ε k ^ 2) = (4 : ℝ) ^ (k + 1) / 3 := by
      have h1 : (ε k ^ 2)⁻¹ = (4 : ℝ) ^ k := hpow k
      have h2 : 4 / (3 * ε k ^ 2) = 4 * (ε k ^ 2)⁻¹ / 3 := by ring
      rw [h2, h1, pow_succ']
    rw [hεk_inv]
    linarith
  refine ⟨(hphase k).1, ?_⟩
  calc ∑ j ∈ range (k + 1), (phasedLazyNonterminalCycles G r₀ x₀ j : ℝ)
      ≤ ∑ j ∈ range (k + 1), (B * potentialRange Φ / ε j ^ 2) :=
        sum_le_sum fun j _ ↦ (hphase j).2
    _ = B * potentialRange Φ * ∑ j ∈ range (k + 1), (ε j ^ 2)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ by ring
    _ ≤ B * potentialRange Φ * (4 / (3 * ε k ^ 2)) :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (potentialMaxL1Bound_nonneg Φ r₀) (potentialRange_nonneg Φ))
    _ = 4 * B * potentialRange Φ / (3 * ε k ^ 2) := by ring

end LazyRMPlus

section OrdinaryCyclicNash

variable {n : ℕ} [NeZero n] {S : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

omit [NeZero n] [∀ i, Nonempty (S i)] in
/-- **Total variation subadditivity for product distributions**:
for any two mixed strategy profiles `p, q`,
`∑ s, |productWeight p s - productWeight q s| ≤ ∑ i, l1Norm (p i - q i)`. -/
theorem l1Norm_productWeight_sub_le {p q : ∀ i, S i → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) (hq : ∀ i, IsMixedStrategy (q i)) :
    ∑ s : ∀ i, S i, |productWeight p s - productWeight q s| ≤
      ∑ i : Fin n, l1Norm (p i - q i) := by
  classical
  -- Hybrid profile `h F` agrees with `p` on `F` and with `q` off `F`.
  suffices hF : ∀ F : Finset (Fin n),
      ∑ s : ∀ i, S i,
        |productWeight (fun i ↦ if i ∈ F then p i else q i) s - productWeight q s| ≤
      ∑ i ∈ F, l1Norm (p i - q i) by
    simpa only [mem_univ, ite_true] using hF univ
  intro F
  induction F using Finset.induction_on with
  | empty => simp
  | insert j₀ F hj₀ ih =>
    let rF : ∀ i, S i → ℝ := fun i ↦ if i ∈ F then p i else q i
    let rIns : ∀ i, S i → ℝ := fun i ↦ if i ∈ insert j₀ F then p i else q i
    have hrF_mix : ∀ i, IsMixedStrategy (rF i) := fun i ↦ by
      dsimp only [rF]; split_ifs
      · exact hp i
      · exact hq i
    have hstep_sum : ∑ s : ∀ i, S i, |productWeight rIns s - productWeight rF s| =
        l1Norm (p j₀ - q j₀) := by
      let dProf : ∀ i, S i → ℝ := Function.update rF j₀ (fun a ↦ |p j₀ a - q j₀ a|)
      have hterm : ∀ s : ∀ i, S i,
          |productWeight rIns s - productWeight rF s| = productWeight dProf s * 1 := by
        intro s
        rw [mul_one, productWeight_def, productWeight_def, productWeight_def,
          ← mul_prod_erase univ (fun i ↦ rIns i (s i)) (mem_univ j₀),
          ← mul_prod_erase univ (fun i ↦ rF i (s i)) (mem_univ j₀),
          ← mul_prod_erase univ (fun i ↦ dProf i (s i)) (mem_univ j₀)]
        have hprod_eq1 : ∏ i ∈ univ.erase j₀, rIns i (s i) = ∏ i ∈ univ.erase j₀, rF i (s i) :=
          prod_congr rfl fun i hi ↦ by
            have hne : i ≠ j₀ := ne_of_mem_erase hi
            simp [rIns, rF, hne]
        have hprod_eq2 : ∏ i ∈ univ.erase j₀, dProf i (s i) = ∏ i ∈ univ.erase j₀, rF i (s i) :=
          prod_congr rfl fun i hi ↦ by
            have hne : i ≠ j₀ := ne_of_mem_erase hi
            simp [dProf, Function.update_of_ne hne]
        have hprod_nn : 0 ≤ ∏ i ∈ univ.erase j₀, rF i (s i) :=
          prod_nonneg fun i _ ↦ (hrF_mix i).nonneg (s i)
        have hj_ins : rIns j₀ (s j₀) = p j₀ (s j₀) := by simp [rIns]
        have hj_F : rF j₀ (s j₀) = q j₀ (s j₀) := by simp [rF, hj₀]
        have hj_d : dProf j₀ (s j₀) = |p j₀ (s j₀) - q j₀ (s j₀)| := by
          simp [dProf]
        rw [hprod_eq1, hprod_eq2, hj_ins, hj_F, hj_d, ← sub_mul, abs_mul, abs_of_nonneg hprod_nn]
      have hsum_d := sum_productWeight_mul_apply (p := dProf) (i := j₀)
        (fun i hi ↦ by simp only [dProf, Function.update_of_ne hi]; exact (hrF_mix i).sum_eq_one)
        (fun _ ↦ (1 : ℝ))
      calc ∑ s : ∀ i, S i, |productWeight rIns s - productWeight rF s|
          = ∑ s : ∀ i, S i, productWeight dProf s * 1 := sum_congr rfl fun s _ ↦ hterm s
        _ = ∑ a : S j₀, dProf j₀ a * 1 := hsum_d
        _ = l1Norm (p j₀ - q j₀) := by
            rw [l1Norm_eq_sum]
            refine sum_congr rfl fun a _ ↦ ?_
            simp [dProf]
    rw [sum_insert hj₀]
    calc ∑ s : ∀ i, S i, |productWeight rIns s - productWeight q s|
        ≤ ∑ s : ∀ i, S i, (|productWeight rIns s - productWeight rF s| +
            |productWeight rF s - productWeight q s|) :=
          sum_le_sum fun s _ ↦ abs_sub_le _ _ _
      _ = (∑ s : ∀ i, S i, |productWeight rIns s - productWeight rF s|) +
            ∑ s : ∀ i, S i, |productWeight rF s - productWeight q s| := sum_add_distrib
      _ ≤ l1Norm (p j₀ - q j₀) + ∑ i ∈ F, l1Norm (p i - q i) := by
          rw [hstep_sum]
          linarith

omit [NeZero n] in
/-- **Gap transfer under own-action payoff range `≤ 1` (Appendix E)**:
if every player's payoff range across own actions is at most `1` at every pure opponent profile,
and `p, q` are mixed profiles with `p i = q i`, then
`BRGap_i(q) - BRGap_i(p) ≤ ∑ j, l1Norm (q j - p j)`. -/
theorem bestResponseGap_sub_le_of_range_le_one {G : PayoffGame (Fin n) S}
    (hRange : ∀ i s (a b : S i),
      |G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b)| ≤ 1)
    {p q : ∀ i, S i → ℝ} (hp : ∀ i, IsMixedStrategy (p i)) (hq : ∀ i, IsMixedStrategy (q i))
    {i : Fin n} (hpi : p i = q i) :
    bestResponseGap G i q - bestResponseGap G i p ≤ ∑ j : Fin n, l1Norm (q j - p j) := by
  classical
  -- For any fixed action `a : S i`, `(u_i(q)[a] - U_i(q)) - (u_i(p)[a] - U_i(p))` is bounded by
  -- `∑ s, |productWeight q s - productWeight p s|`.
  have hcoord : ∀ a : S i,
      (utilityVec G q i a - ∑ b, q i b * utilityVec G q i b) -
        (utilityVec G p i a - ∑ b, p i b * utilityVec G p i b) ≤
      ∑ s : ∀ j, S j, |productWeight q s - productWeight p s| := by
    intro a
    have hrew : ∀ (x : ∀ j, S j → ℝ), IsMixedStrategy (x i) →
        utilityVec G x i a - ∑ b, x i b * utilityVec G x i b =
        ∑ s : ∀ j, S j, productWeight x s *
          (∑ b : S i, x i b *
            (G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b))) := by
      intro x hxi
      have h1 : utilityVec G x i a =
          ∑ s, productWeight x s * (∑ b, x i b * G.payoff i (Function.update s i a)) := by
        rw [utilityVec_eq_sum]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [← sum_mul, hxi.sum_eq_one, one_mul]
      have h2 : ∑ b, x i b * utilityVec G x i b =
          ∑ s, productWeight x s * (∑ b, x i b * G.payoff i (Function.update s i b)) := by
        simp_rw [utilityVec_eq_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        refine sum_congr rfl fun b _ ↦ by ring
      rw [h1, h2, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      simp only [mul_sub, sum_sub_distrib]
    let h_a : (∀ j, S j) → ℝ := fun s ↦
      ∑ b : S i, q i b * (G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b))
    have h_a_bound : ∀ s, |h_a s| ≤ 1 := fun s ↦ by
      calc |h_a s|
          ≤ ∑ b : S i, |q i b *
              (G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b))| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ b : S i, q i b *
              |G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b)| :=
            sum_congr rfl fun b _ ↦ by rw [abs_mul, abs_of_nonneg ((hq i).nonneg b)]
        _ ≤ ∑ b : S i, q i b * 1 :=
            sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hRange i s a b) ((hq i).nonneg b)
        _ = 1 := by rw [← sum_mul, (hq i).sum_eq_one, one_mul]
    rw [hrew q (hq i), hrew p (hp i), hpi, ← sum_sub_distrib]
    calc ∑ s, (productWeight q s * h_a s - productWeight p s * h_a s)
        = ∑ s, (productWeight q s - productWeight p s) * h_a s :=
          sum_congr rfl fun s _ ↦ by ring
      _ ≤ ∑ s, |(productWeight q s - productWeight p s) * h_a s| :=
          sum_le_sum fun s _ ↦ le_abs_self _
      _ = ∑ s, |productWeight q s - productWeight p s| * |h_a s| :=
          sum_congr rfl fun s _ ↦ abs_mul _ _
      _ ≤ ∑ s, |productWeight q s - productWeight p s| * 1 :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h_a_bound s) (abs_nonneg _)
      _ = ∑ s, |productWeight q s - productWeight p s| := by simp
  obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ (utilityVec G q i) univ_nonempty
  have hsup_q : univ.sup' univ_nonempty (utilityVec G q i) = utilityVec G q i a₀ :=
    le_antisymm (sup'_le _ _ fun a ha ↦ ha₀ a ha) (le_sup' _ (mem_univ a₀))
  have hsup_p : utilityVec G p i a₀ ≤ univ.sup' univ_nonempty (utilityVec G p i) :=
    le_sup' _ (mem_univ a₀)
  rw [bestResponseGap_eq, bestResponseGap_eq, simplexGapOfUtility_eq_sup'_sub,
    simplexGapOfUtility_eq_sup'_sub, hsup_q]
  have h1 := hcoord a₀
  have h2 := l1Norm_productWeight_sub_le hq hp
  linarith

/-- Trajectory-dependent `δ` for ordinary alternating cyclic RM+ in a game `G`. -/
noncomputable def altRMPlusDelta (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ) : ℝ :=
  trajectoryDelta (fun i k ↦ l2Norm (altRMPlusState G r₀ x₀ (k * n) i))

/-- State increment `q_{i,k}` of player `i` during cycle `k` of ordinary alternating RM+. -/
noncomputable def altRMPlusCycleIncrement (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) : S i → ℝ :=
  rmPlusStepIncrement
    (altRMPlusState G r₀ x₀ (k * n) i)
    (altRMPlusProfile G r₀ x₀ (k * n) i)
    (altRMPlusPlayerUtility G r₀ x₀ i k)

/-- **Theorem 9 (Ordinary cyclic RM+, `thm:nonlazy`, Equation `eq:nonlazy`, Appendix E)**:
in a finite exact potential game where every player's own-action payoff range is at most `1` at
every pure opponent profile, for any `ε > 0` (generalizing `0 < ε ≤ 1`):
1. Ordinary cyclic RM+ reaches an `ε`-Nash profile within
   `2 ⌈25 B Δ_Φ n^2 m / (δ^2 ε^2)⌉` cycles;
2. The Nash gap of the actual cycle-end iterates tends to `0`. -/
theorem potential_game_ordinary_cyclic_nash {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ)
    (hRange : ∀ i s (a b : S i),
      |G.payoff i (Function.update s i a) - G.payoff i (Function.update s i b)| ≤ 1)
    {r₀ x₀ : ∀ i, S i → ℝ} (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) :
    let B := potentialMaxL1Bound Φ r₀
    let m := productMaxCard S
    let δ := altRMPlusDelta G r₀ x₀
    (∀ ε > 0, ∃ k ≤ 2 * Nat.ceil
        (25 * B * potentialRange Φ * (n : ℝ) ^ 2 * (m : ℝ) / (δ ^ 2 * ε ^ 2)),
      IsEpsNash G ε (altRMPlusProfile G r₀ x₀ (k * n))) ∧
    Tendsto (fun k : ℕ ↦ nashGap G (altRMPlusProfile G r₀ x₀ (k * n))) atTop (𝓝 0) := by
  classical
  intro B m δ
  have hδpos : 0 < δ := trajectoryDelta_pos _
  have hδle1 : δ ≤ 1 := trajectoryDelta_le_one _
  have hB0 : 0 ≤ B := potentialMaxL1Bound_nonneg Φ r₀
  have hΔ0 : 0 ≤ potentialRange Φ := potentialRange_nonneg Φ
  have hn_pos : 0 < n := NeZero.pos n
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hm_ge1 : 1 ≤ m := by
    let i0 : Fin n := ⟨0, hn_pos⟩
    have h1 : 1 ≤ Fintype.card (S i0) := Fintype.card_pos
    exact h1.trans (le_productMaxCard S i0)
  have hsqrt_m_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
    exact_mod_cast hm_ge1
  let Sseq : ℕ → ℝ := fun k ↦ ∑ i : Fin n, l2Norm (altRMPlusCycleIncrement G r₀ x₀ k i) ^ 2
  -- Step 1: Total squared state-motion budget `∑_{k < K} S_k ≤ B Δ_Φ` (`eq:squarepath`).
  have hpath_budget : ∀ K : ℕ, ∑ k ∈ range K, Sseq k ≤ B * potentialRange Φ := by
    intro K
    have hstep_le : ∀ k (i : Fin n),
        l2Norm (altRMPlusCycleIncrement G r₀ x₀ k i) ^ 2 ≤
          B * (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val + 1)) -
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val))) := by
      intro k i
      have hpre := altRMPlus_eq_start_of_le G r₀ x₀ k i le_rfl
      have htrans := altRMPlus_cycle_transition G r₀ x₀ k i
      have hcons := isConsistentRegretState_altRMPlus G h₀ (k * n) i
      have hmul := rmPlus_sq_stepIncrement_le_l1Norm_mul_forwardGain hcons
        (altRMPlusPlayerUtility G r₀ x₀ i k)
      have hs'_le : l1Norm (rmPlusNextState (altRMPlusState G r₀ x₀ (k * n) i)
          (altRMPlusProfile G r₀ x₀ (k * n) i) (altRMPlusPlayerUtility G r₀ x₀ i k)) ≤ B := by
        rw [← htrans.1]
        exact (potential_game_constant_regret hΦ h₀ i (k + 1)).2.2.trans
          (potentialL1Bound_le_max Φ r₀ i)
      have hD0 := rmPlus_forwardGain_nonneg hcons (altRMPlusPlayerUtility G r₀ x₀ i k)
      have hpot := (altRMPlus_potential_step hΦ h₀ (k * n + i.val)).1
      have hab : activeBlock n (k * n + i.val) = i := activeBlock_mul_add k i
      have hD_eq : rmPlusForwardGain (altRMPlusState G r₀ x₀ (k * n) i)
          (altRMPlusProfile G r₀ x₀ (k * n) i) (altRMPlusPlayerUtility G r₀ x₀ i k) =
          multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val + 1)) -
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val)) := by
        rw [← hpre.1, ← hpre.2, altRMPlusPlayerUtility_eq]
        rw [hab] at hpot
        exact hpot.symm
      rw [← hD_eq]
      exact hmul.trans (mul_le_mul_of_nonneg_right hs'_le hD0)
    calc ∑ k ∈ range K, Sseq k
        ≤ ∑ k ∈ range K, ∑ i : Fin n,
            B * (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val))) :=
          sum_le_sum fun k _ ↦ sum_le_sum fun i _ ↦ hstep_le k i
      _ = B * ∑ k ∈ range K, ∑ i : Fin n,
            (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val))) := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
      _ = B * ∑ t ∈ range (K * n),
            (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) := by
          rw [sum_range_mul_eq_sum_cycles (fun t ↦
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) K]
      _ = B * (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (K * n)) -
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ 0)) := by
          rw [sum_range_sub (fun t ↦ multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) (K * n)]
      _ ≤ B * potentialRange Φ := by
          rw [altRMPlusProfile_zero]
          exact mul_le_mul_of_nonneg_left
            (multilinearPotential_sub_le_potentialRange Φ
              (fun j ↦ (h₀ j).isMixedStrategy)
              (fun j ↦ (isConsistentRegretState_altRMPlus G h₀ (K * n) j).isMixedStrategy)) hB0
  -- Step 2: Per-cycle Nash gap bound in terms of `√(S_k)`:
  -- `nashGap G (x^{(k+1)n}) ≤ (1 + 2 n √m / δ) * √(S_k)`.
  have hcycle_gap : ∀ k : ℕ,
      nashGap G (altRMPlusProfile G r₀ x₀ ((k + 1) * n)) ≤
        (1 + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ) * Real.sqrt (Sseq k) := by
    intro k
    rw [nashGap_le_iff]
    intro i
    have hSk0 : 0 ≤ Sseq k := sum_nonneg fun j _ ↦ sq_nonneg _
    have hq_le_sqrt : ∀ j : Fin n,
        l2Norm (altRMPlusCycleIncrement G r₀ x₀ k j) ≤ Real.sqrt (Sseq k) := by
      intro j
      rw [← Real.sqrt_sq (l2Norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (single_le_sum (f := fun j' : Fin n ↦ l2Norm (altRMPlusCycleIncrement G r₀ x₀ k j') ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ j))
    -- Strategy `ℓ₁` movement of every player `j` during cycle `k`.
    have hmove_j : ∀ j : Fin n,
        l1Norm (altRMPlusProfile G r₀ x₀ ((k + 1) * n) j -
            altRMPlusProfile G r₀ x₀ (k * n) j) ≤
          2 * Real.sqrt (m : ℝ) / δ * Real.sqrt (Sseq k) := by
      intro j
      have htrans := altRMPlus_cycle_transition G r₀ x₀ k j
      have hcons := isConsistentRegretState_altRMPlus G h₀ (k * n) j
      have hmono := altRMPlus_l2Norm_mono G h₀ j
      have h1 := rmPlus_strategy_l1Norm_diff_le_of_delta hcons hδpos
        (fun hne ↦ trajectoryDelta_le_of_pos
          (R := fun j' c ↦ l2Norm (altRMPlusState G r₀ x₀ (c * n) j')) hmono (l2Norm_pos_iff.2 hne))
        (fun hne' ↦ by
          have hne'' : altRMPlusState G r₀ x₀ ((k + 1) * n) j ≠ 0 := by rwa [htrans.1]
          have hle := trajectoryDelta_le_of_pos
            (R := fun j' c ↦ l2Norm (altRMPlusState G r₀ x₀ (c * n) j')) hmono
            (l2Norm_pos_iff.2 hne'')
          rwa [htrans.1] at hle)
      rw [htrans.2]
      have hmj : Real.sqrt (Fintype.card (S j) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast le_productMaxCard S j)
      calc l1Norm (rmPlusNextStrategy (altRMPlusState G r₀ x₀ (k * n) j)
              (altRMPlusProfile G r₀ x₀ (k * n) j) (altRMPlusPlayerUtility G r₀ x₀ j k) -
              altRMPlusProfile G r₀ x₀ (k * n) j)
          ≤ 2 * Real.sqrt (Fintype.card (S j) : ℝ) / δ *
              l2Norm (altRMPlusCycleIncrement G r₀ x₀ k j) := h1
        _ ≤ 2 * Real.sqrt (m : ℝ) / δ * Real.sqrt (Sseq k) := by
            have hq := hq_le_sqrt j
            have hq0 := l2Norm_nonneg (altRMPlusCycleIncrement G r₀ x₀ k j)
            gcongr
    -- Post-update gap of player `i` immediately after activation `k * n + i` is `≤ ‖q_{i,k}‖₂`.
    set yPost := altRMPlusProfile G r₀ x₀ (k * n + i.val + 1)
    set zPre := altRMPlusProfile G r₀ x₀ (k * n + i.val)
    set xEnd := altRMPlusProfile G r₀ x₀ ((k + 1) * n)
    have hpre := altRMPlus_eq_start_of_le G r₀ x₀ k i le_rfl
    have hpost := altRMPlus_eq_post_of_gt G r₀ x₀ k i i.isLt le_rfl
    have htrans := altRMPlus_cycle_transition G r₀ x₀ k i
    have hcons := isConsistentRegretState_altRMPlus G h₀ (k * n) i
    have hyPost_i : yPost i = xEnd i := by
      dsimp only [yPost, xEnd]
      rw [Nat.succ_mul, hpost.2]
    have hutil_eq : utilityVec G yPost i = altRMPlusPlayerUtility G r₀ x₀ i k := by
      funext a
      have hyPost_upd : yPost = Function.update zPre i (yPost i) := by
        funext j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]
        · rw [Function.update_of_ne hji]
          have hab : activeBlock n (k * n + i.val) = i := activeBlock_mul_add k i
          exact (altRMPlus_unchanged_of_ne G r₀ x₀ (k * n + i.val) (hab.symm ▸ hji)).2
      rw [altRMPlusPlayerUtility_eq, hyPost_upd]
      exact utilityVec_update_self G zPre
        (by
          rw [(isConsistentRegretState_altRMPlus G h₀ _ i).isMixedStrategy.sum_eq_one,
            (isConsistentRegretState_altRMPlus G h₀ _ i).isMixedStrategy.sum_eq_one]) a
    have hpost_gap : bestResponseGap G i yPost ≤ Real.sqrt (Sseq k) := by
      have hD0 : 0 ≤ rmPlusForwardGain (altRMPlusState G r₀ x₀ (k * n) i)
          (altRMPlusProfile G r₀ x₀ (k * n) i) (altRMPlusPlayerUtility G r₀ x₀ i k) :=
        rmPlus_forwardGain_nonneg hcons _
      have hgap_q := simplexGapOfUtility_le_l2Norm_stepIncrement hcons.nonneg
        hcons.isMixedStrategy (altRMPlusPlayerUtility G r₀ x₀ i k)
      have hrel : bestResponseGap G i yPost =
          simplexGapOfUtility (altRMPlusProfile G r₀ x₀ (k * n) i)
              (altRMPlusPlayerUtility G r₀ x₀ i k) -
            rmPlusForwardGain (altRMPlusState G r₀ x₀ (k * n) i)
              (altRMPlusProfile G r₀ x₀ (k * n) i) (altRMPlusPlayerUtility G r₀ x₀ i k) := by
        rw [bestResponseGap_eq, hutil_eq, hyPost_i,
          show xEnd i = rmPlusNextStrategy (altRMPlusState G r₀ x₀ (k * n) i)
            (altRMPlusProfile G r₀ x₀ (k * n) i) (altRMPlusPlayerUtility G r₀ x₀ i k) from htrans.2,
          simplexGapOfUtility_eq_sup'_sub, simplexGapOfUtility_eq_sup'_sub,
          rmPlusForwardGain_eq_sum]
        simp only [sub_mul, sum_sub_distrib]
        ring
      have hq := hq_le_sqrt i
      unfold altRMPlusCycleIncrement at hq
      linarith
    -- Transfer from `yPost` to `xEnd` using `bestResponseGap_sub_le_of_range_le_one`.
    have htransfer := bestResponseGap_sub_le_of_range_le_one hRange
      (fun j ↦ (isConsistentRegretState_altRMPlus G h₀ (k * n + i.val + 1) j).isMixedStrategy)
      (fun j ↦ (isConsistentRegretState_altRMPlus G h₀ ((k + 1) * n) j).isMixedStrategy)
      hyPost_i
    have hdiff_sum : ∑ j : Fin n, l1Norm (xEnd j - yPost j) ≤
        2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ * Real.sqrt (Sseq k) := by
      calc ∑ j : Fin n, l1Norm (xEnd j - yPost j)
          ≤ ∑ j : Fin n,
              l1Norm (altRMPlusProfile G r₀ x₀ ((k + 1) * n) j -
                altRMPlusProfile G r₀ x₀ (k * n) j) := by
            refine sum_le_sum fun j _ ↦ ?_
            by_cases hle : j.val ≤ i.val
            · have h1 : altRMPlusProfile G r₀ x₀ (k * n + i.val + 1) j =
                  altRMPlusProfile G r₀ x₀ (k * n + j.val + 1) j := by
                have h := (altRMPlus_eq_post_of_gt G r₀ x₀ k j (j := i.val + 1)
                  (by omega) i.isLt).2
                simpa only [Nat.add_assoc] using h
              have h2 := (altRMPlus_eq_post_of_gt G r₀ x₀ k j j.isLt le_rfl).2
              dsimp only [xEnd, yPost]
              rw [Nat.succ_mul, h2, h1, sub_self, l1Norm_zero]
              exact l1Norm_nonneg _
            · have h1 : altRMPlusProfile G r₀ x₀ (k * n + i.val + 1) j =
                  altRMPlusProfile G r₀ x₀ (k * n) j := by
                have h := (altRMPlus_eq_start_of_le G r₀ x₀ k j (j := i.val + 1) (by omega)).2
                simpa only [Nat.add_assoc] using h
              dsimp only [xEnd, yPost]
              rw [h1]
        _ ≤ ∑ _j : Fin n, (2 * Real.sqrt (m : ℝ) / δ * Real.sqrt (Sseq k)) :=
            sum_le_sum fun j _ ↦ hmove_j j
        _ = 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ * Real.sqrt (Sseq k) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc bestResponseGap G i xEnd
        ≤ bestResponseGap G i yPost + ∑ j : Fin n, l1Norm (xEnd j - yPost j) := by linarith
      _ ≤ Real.sqrt (Sseq k) + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ * Real.sqrt (Sseq k) := by
          linarith
      _ = (1 + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ) * Real.sqrt (Sseq k) := by ring
  -- Part 1: Finite-time `ε`-Nash bound within `2 ⌈25 B Δ_Φ n^2 m / (δ^2 ε^2)⌉` cycles.
  have hfinite : ∀ ε > 0, ∃ k ≤ 2 * Nat.ceil
      (25 * B * potentialRange Φ * (n : ℝ) ^ 2 * (m : ℝ) / (δ ^ 2 * ε ^ 2)),
      IsEpsNash G ε (altRMPlusProfile G r₀ x₀ (k * n)) := by
    intro ε hε
    set K := Nat.ceil (25 * B * potentialRange Φ * (n : ℝ) ^ 2 * (m : ℝ) / (δ ^ 2 * ε ^ 2))
    by_cases hBD : B * potentialRange Φ = 0
    · -- Either `Δ_Φ = 0` or `B = 0`, so every player has `BRGap_i(x₀) = 0 ≤ ε` at `k = 0`.
      refine ⟨0, Nat.zero_le _, isEpsNash_iff.2 ⟨fun i ↦ by
        rw [Nat.zero_mul, altRMPlusProfile_zero]; exact (h₀ i).isMixedStrategy, fun i ↦ ?_⟩⟩
      simp only [Nat.zero_mul, altRMPlusProfile_zero]
      have hgap0 : bestResponseGap G i x₀ = 0 := by
        rcases mul_eq_zero.1 hBD with hB0' | hΔ0'
        · have hBi0 : potentialL1Bound Φ r₀ i = 0 :=
            le_antisymm (hB0' ▸ potentialL1Bound_le_max Φ r₀ i) (potentialL1Bound_nonneg Φ r₀ i)
          exact bestResponseGap_eq_zero_of_potentialL1Bound_eq_zero hΦ hBi0
            (fun j ↦ (h₀ j).isMixedStrategy)
        · -- `Δ_Φ = 0` directly forces `Φ` constant, hence `u_i` constant, hence `BRGap_i = 0`.
          have hΦ_const : ∀ s t : ∀ j, S j, Φ s = Φ t := by
            intro s t
            have h1 : univ.inf' univ_nonempty Φ ≤ Φ s := inf'_le Φ (mem_univ s)
            have h2 : Φ s ≤ univ.sup' univ_nonempty Φ := le_sup' Φ (mem_univ s)
            have h3 : univ.inf' univ_nonempty Φ ≤ Φ t := inf'_le Φ (mem_univ t)
            have h4 : Φ t ≤ univ.sup' univ_nonempty Φ := le_sup' Φ (mem_univ t)
            rw [potentialRange_eq_sup'_sub_inf'] at hΔ0'
            linarith
          have hu_const : ∀ a b : S i, utilityVec G x₀ i a = utilityVec G x₀ i b := by
            intro a b
            rw [utilityVec_eq_sum, utilityVec_eq_sum]
            refine sum_congr rfl fun s _ ↦ congrArg (productWeight x₀ s * ·) ?_
            have ha := (isExactPotentialGame_iff.1 hΦ) s i a
            have hb := (isExactPotentialGame_iff.1 hΦ) s i b
            linarith [hΦ_const (Function.update s i a) s, hΦ_const (Function.update s i b) s]
          obtain ⟨a₀⟩ := ‹∀ j, Nonempty (S j)› i
          rw [bestResponseGap_eq, simplexGapOfUtility_eq_sup'_sub]
          have hsup : univ.sup' univ_nonempty (utilityVec G x₀ i) = utilityVec G x₀ i a₀ :=
            le_antisymm (sup'_le _ _ fun a _ ↦ (hu_const a a₀).le) (le_sup' _ (mem_univ a₀))
          have hsum : ∑ a, x₀ i a * utilityVec G x₀ i a = utilityVec G x₀ i a₀ := by
            calc ∑ a, x₀ i a * utilityVec G x₀ i a
                = ∑ a, x₀ i a * utilityVec G x₀ i a₀ :=
                  sum_congr rfl fun a _ ↦ by rw [hu_const a a₀]
              _ = utilityVec G x₀ i a₀ := by
                  rw [← sum_mul, (h₀ i).isMixedStrategy.sum_eq_one, one_mul]
          rw [hsup, hsum, sub_self]
      linarith
    · have hBD_pos : 0 < B * potentialRange Φ :=
        lt_of_le_of_ne (mul_nonneg hB0 hΔ0) (Ne.symm hBD)
      have hK_pos_real : 0 < 25 * B * potentialRange Φ * (n : ℝ) ^ 2 * (m : ℝ) /
          (δ ^ 2 * ε ^ 2) := by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
        have h1 : 0 < 25 * (B * potentialRange Φ) * (n : ℝ) ^ 2 * (m : ℝ) := by positivity
        have h2 : 0 < δ ^ 2 * ε ^ 2 := by positivity
        have hnum : 25 * B * potentialRange Φ * (n : ℝ) ^ 2 * (m : ℝ) =
            25 * (B * potentialRange Φ) * (n : ℝ) ^ 2 * (m : ℝ) := by ring
        rw [hnum]
        exact div_pos h1 h2
      have hK_pos : 0 < K := Nat.ceil_pos.2 hK_pos_real
      have hK_ne : (range K).Nonempty := ⟨0, mem_range.2 hK_pos⟩
      let pairSum : ℕ → ℝ := fun k ↦ Sseq (2 * k) + Sseq (2 * k + 1)
      obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := exists_min_image (range K) pairSum hK_ne
      have hk₀_lt : k₀ < K := mem_range.1 hk₀_mem
      have hpair_sum_eq : ∑ k ∈ range K, pairSum k = ∑ t ∈ range (2 * K), Sseq t := by
        induction K with
        | zero => simp
        | succ r ih =>
          rw [sum_range_succ, ih, show 2 * (r + 1) = 2 * r + 1 + 1 from by omega,
            sum_range_succ, sum_range_succ]
          dsimp only [pairSum]
          ring
      have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK_pos
      have hpair_le : pairSum k₀ ≤ B * potentialRange Φ / (K : ℝ) := by
        rw [le_div_iff₀ hK_real_pos]
        calc pairSum k₀ * (K : ℝ)
            = ∑ _k ∈ range K, pairSum k₀ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ k ∈ range K, pairSum k := sum_le_sum fun k hk ↦ hk₀_min k hk
          _ = ∑ t ∈ range (2 * K), Sseq t := hpair_sum_eq
          _ ≤ B * potentialRange Φ := hpath_budget (2 * K)
      have hS_le : Sseq (2 * k₀ + 1) ≤ (δ * ε / (5 * (n : ℝ) * Real.sqrt (m : ℝ))) ^ 2 := by
        have h0 : 0 ≤ Sseq (2 * k₀) := sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 : Sseq (2 * k₀ + 1) ≤ B * potentialRange Φ / (K : ℝ) := by
          dsimp only [pairSum] at hpair_le
          linarith
        have hK_ge : 25 * B * potentialRange Φ * (n : ℝ) ^ 2 * (m : ℝ) / (δ ^ 2 * ε ^ 2) ≤
            (K : ℝ) := Nat.le_ceil _
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hdenom_pos : 0 < 5 * (n : ℝ) * Real.sqrt (m : ℝ) := by positivity
        have h2 : B * potentialRange Φ / (K : ℝ) ≤
            (δ * ε / (5 * (n : ℝ) * Real.sqrt (m : ℝ))) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
            div_le_div_iff₀ hK_real_pos (by positivity)]
          have hK_mul := (div_le_iff₀ (show 0 < δ ^ 2 * ε ^ 2 by positivity)).1 hK_ge
          nlinarith
        exact h1.trans h2
      have hsqrt_S :
          Real.sqrt (Sseq (2 * k₀ + 1)) ≤ δ * ε / (5 * (n : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, hS_le⟩
      refine ⟨2 * k₀ + 2, by omega, isEpsNash_iff.2 ⟨
        fun i ↦ (isConsistentRegretState_altRMPlus G h₀ _ i).isMixedStrategy, ?_⟩⟩
      rw [← nashGap_le_iff]
      have hgap := hcycle_gap (2 * k₀ + 1)
      have hconst_le : 1 + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ ≤
          5 * (n : ℝ) * Real.sqrt (m : ℝ) / δ := by
        have h1_le : 1 ≤ (n : ℝ) * Real.sqrt (m : ℝ) / δ := by
          rw [one_le_div hδpos]
          have hnm : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt (m : ℝ) := by nlinarith
          linarith
        have hrew2 : 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ =
            2 * ((n : ℝ) * Real.sqrt (m : ℝ) / δ) := by ring
        have hrew5 : 5 * (n : ℝ) * Real.sqrt (m : ℝ) / δ =
            5 * ((n : ℝ) * Real.sqrt (m : ℝ) / δ) := by ring
        have hnm_pos : 0 ≤ (n : ℝ) * Real.sqrt (m : ℝ) / δ := by positivity
        linarith
      have hprod_le : (1 + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ) * Real.sqrt (Sseq (2 * k₀ + 1)) ≤
          ε := by
        calc (1 + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ) * Real.sqrt (Sseq (2 * k₀ + 1))
            ≤ (5 * (n : ℝ) * Real.sqrt (m : ℝ) / δ) *
                (δ * ε / (5 * (n : ℝ) * Real.sqrt (m : ℝ))) :=
              mul_le_mul hconst_le hsqrt_S (Real.sqrt_nonneg _) (by positivity)
          _ = ε := by
              have hm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) :=
                Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
              field_simp [hδpos.ne', hn_ne, hm_pos.ne']
      exact hgap.trans hprod_le
  -- Part 2: Asymptotic convergence `nashGap G (x^{k*n}) → 0`.
  have htendsto : Tendsto (fun k : ℕ ↦ nashGap G (altRMPlusProfile G r₀ x₀ (k * n)))
      atTop (𝓝 0) := by
    have hS0 : ∀ k, 0 ≤ Sseq k := fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSummable : Summable Sseq := summable_of_sum_range_le hS0 hpath_budget
    have hS_zero : Tendsto Sseq atTop (𝓝 0) :=
      Nat.cofinite_eq_atTop ▸ hSummable.tendsto_cofinite_zero
    have hupper : Tendsto (fun k : ℕ ↦ (1 + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ) *
        Real.sqrt (Sseq k)) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_sqrt.tendsto 0).comp hS_zero).const_mul
        (1 + 2 * (n : ℝ) * Real.sqrt (m : ℝ) / δ)
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h1
    have hshift : Tendsto (fun k : ℕ ↦ nashGap G (altRMPlusProfile G r₀ x₀ ((k + 1) * n)))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun k ↦ nashGap_nonneg G fun i ↦
          (isConsistentRegretState_altRMPlus G h₀ ((k + 1) * n) i).isMixedStrategy)
        hcycle_gap
    exact (tendsto_add_atTop_iff_nat 1).1 hshift
  exact ⟨hfinite, htendsto⟩

end OrdinaryCyclicNash

end Papers.arxiv_2608_17417
