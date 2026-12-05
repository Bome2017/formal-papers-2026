module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Georgios Birmpas, Georgios
   Chionas, Piotr Krysta, "Position Auctions with a Capacity Constraint", arXiv:2605.12040,
   https://arxiv.org/abs/2605.12040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12040.Defs
public import Papers.arxiv_2605_12040.AugmGreedy
import Papers.arxiv_2605_12040.ConcreteEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Monotonicity Results and Section 4 Refutations

Formalizes Proposition 2 (`prop:nonmon`, `main.tex:453-455`) and the counterexamples
for Section 4:

* **Proposition 2 (`prop:nonmon`)**: explicit 5-agent, 4-position strict position auction showing
  that Mechanism 1 (both literal and repaired) is not monotone and Mechanism 2 is not universally
  truthful.
* **Lemma 3 (`lem:structure`, literal-last-pair counterexample)**: explicit 2-agent, 2-position
  strict position auction showing that when Mechanism 3 empties its active list after a replacement
  cascade, the literally last-popped pair can have strictly higher density than an assigned pair
  (so the threshold in Lemma 3 must be the minimum/frontier examined density).
* **Refutations of Lemma 5 (`lem:not-worse`), Theorem 2 (`thm:mon`), and Proposition 3
  universal truthfulness (`prop:ubfix`)**: explicit 6-agent, 3-position integer strict position
  auction with strictly distinct densities (zero ties) where increasing agent 1's bid from `45` to
  `66` causes agent 1 to reach position 2 and then be displaced by agent 5 (`occ₁ = [0, 2, 1]` vs.
  `occ₂ = [0, 4, 5]`), refuting Lemma 5, Theorem 2, and universal truthfulness of Mechanism 4 under
  both the primary `examined` semantics and the alternative `prevAssigned` (Reading-A) semantics.

## Main results

* `prop_mech1_not_monotone`, `prop_final_mech_not_universally_truthful`: Proposition 2 and
  non-truthfulness of Mechanism 2.
* `lemma_structure_literal_last_counterexample`: counterexample to the literal-last-pair wording of
  Lemma 3 when execution terminates by empty queue.
* `ceAuction_strict`: proves all standing hypotheses and zero density ties on `ceAuction`.
* `lemma_not_worse_refuted`: refutes **Lemma 5 (`lem:not-worse`, `main.tex:543-546`)**.
* `theorem_mech3_not_monotone`, `theorem_mech3_readingA_not_monotone`: refutes **Theorem 2
  (`thm:mon`, `main.tex:556-558`)** under both re-insertion readings.
* `prop_final_mech_fix_not_universally_truthful`: refutes universal truthfulness of **Proposition 3
  (`prop:ubfix`, `main.tex:576-578`)**.
-/

public section

namespace Papers.arxiv_2605_12040

open scoped NNReal

/-! ### Proposition 2 (`prop:nonmon`, `main.tex:453-458`): Non-Monotonicity of Mechanism 1 -/

/-- Exact 5-agent, 4-position auction from `main.tex:457` (`ε = 1/100`, `W = 6`). -/
@[expose] noncomputable def prop2Auction : PositionAuction 5 4 where
  ctr := ![1, 99 / 100, 98 / 100, 1 / 2]
  size := ![1, 1, 1, 2, 4]
  cap := 6

/-- Base bid profile for Proposition 2 (`main.tex:457`, `ε = 1/100`). -/
@[expose] noncomputable def prop2Bids₁ : Fin 5 → ℝ := ![5, 402 / 100, 3, 4, 11 / 2]

/-- Deviated bid profile for Proposition 2 where agent 2 raises her bid from `3` to `401 / 100`. -/
@[expose] noncomputable def prop2Bids₂ : Fin 5 → ℝ := Function.update prop2Bids₁ 2 (401 / 100)

private def prop2Rat (b : Fin 5 → ℚ) : RatMatchingInstance 5 4 where
  val := fun i j ↦ b i * (![1, 99 / 100, 98 / 100, 1 / 2] : Fin 4 → ℚ) j
  size := ![1, 1, 1, 2, 4]
  cap := 6

private def prop2RatBids₁ : Fin 5 → ℚ := ![5, 402 / 100, 3, 4, 11 / 2]
private def prop2RatBids₂ : Fin 5 → ℚ := ![5, 402 / 100, 401 / 100, 4, 11 / 2]

private theorem prop2Rat_size_pos (b : Fin 5 → ℚ) : ∀ i, 0 < (prop2Rat b).size i := by
  intro i; fin_cases i <;> norm_num [prop2Rat]

private theorem prop2Rat₁_toReal :
    (prop2Rat prop2RatBids₁).toReal = prop2Auction.toMatchingInstance prop2Bids₁ := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [prop2Rat, prop2RatBids₁, prop2Auction, prop2Bids₁]
  · fin_cases i <;> simp [prop2Rat, prop2Auction]
  · simp [prop2Rat, prop2Auction]

private theorem prop2Rat₂_toReal :
    (prop2Rat prop2RatBids₂).toReal = prop2Auction.toMatchingInstance prop2Bids₂ := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [prop2Rat, prop2RatBids₂, prop2Auction, prop2Bids₂, prop2Bids₁]
  · fin_cases i <;> simp [prop2Rat, prop2Auction]
  · simp [prop2Rat, prop2Auction]

/-- `prop2Auction` is a strictly positive position auction with positive bids. -/
theorem prop2Auction_strict :
    StrictPositionAuction prop2Auction ∧ (∀ i, 0 < prop2Bids₁ i) ∧ prop2Bids₁ 2 < prop2Bids₂ 2 := by
  refine ⟨⟨?_, fun j ↦ ?_, fun i ↦ ?_, by norm_num [prop2Auction], fun i ↦ ?_⟩,
    fun i ↦ ?_, ?_⟩
  · intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all [prop2Auction] <;> norm_num
  · fin_cases j <;> norm_num [prop2Auction]
  · fin_cases i <;> norm_num [prop2Auction]
  · fin_cases i <;> norm_num [prop2Auction]
  · fin_cases i <;> norm_num [prop2Bids₁]
  · simp [prop2Bids₂, prop2Bids₁]; norm_num

/-- **Proposition 2 (`prop:nonmon`, `main.tex:453-458`)**: Mechanism 1 (both literal and repaired)
is not monotone on the strictly positive position auction `prop2Auction`. -/
theorem prop_mech1_not_monotone :
    ¬ IsMonotoneRule (prop2Auction.toSingleParamRule
        (fun b ↦ augmGreedyLiteral (prop2Auction.toMatchingInstance b))) ∧
    ¬ IsMonotoneRule (prop2Auction.toSingleParamRule
        (fun b ↦ augmGreedy (prop2Auction.toMatchingInstance b))) := by
  have hb_nn : 0 ≤ prop2Bids₁ := fun i ↦ (prop2Auction_strict.2.1 i).le
  have hcheck : ∀ mode : AugmGreedyMode,
      (ratAugmGreedyFinal mode (prop2Rat prop2RatBids₁)).occ = ![some 0, some 1, some 3, some 2] →
      (ratAugmGreedyFinal mode (prop2Rat prop2RatBids₂)).occ = ![some 4, some 0, some 1, none] →
      ¬ IsMonotoneRule (prop2Auction.toSingleParamRule
          (fun b ↦ augmGreedyAlloc mode (prop2Auction.toMatchingInstance b))) := by
    intro mode h1 h2 hmon
    have hle := hmon 2 prop2Bids₁ hb_nn (hb_nn 2) (by norm_num : (0 : ℝ) ≤ 401 / 100)
      (by simp [prop2Bids₁]; norm_num)
    dsimp only at hle
    rw [Function.update_eq_self] at hle
    have hocc1 : augmGreedyAlloc mode (prop2Auction.toMatchingInstance prop2Bids₁) =
        ![some 0, some 1, some 3, some 2] := by
      rw [← prop2Rat₁_toReal, augmGreedyAlloc_eq_ratFinal_occ mode _ (prop2Rat_size_pos _), h1]
    have hocc2 : augmGreedyAlloc mode (prop2Auction.toMatchingInstance prop2Bids₂) =
        ![some 4, some 0, some 1, none] := by
      rw [← prop2Rat₂_toReal, augmGreedyAlloc_eq_ratFinal_occ mode _ (prop2Rat_size_pos _), h2]
    have he1 : prop2Auction.toSingleParamRule
        (fun b ↦ augmGreedyAlloc mode (prop2Auction.toMatchingInstance b)) prop2Bids₁ 2 =
        1 / 2 := by
      change prop2Auction.effectiveAlloc
        (augmGreedyAlloc mode (prop2Auction.toMatchingInstance prop2Bids₁)) 2 = 1 / 2
      rw [hocc1, PositionAuction.effectiveAlloc_eq_sum, Fin.sum_univ_four]
      simp [prop2Auction]
    have he2 : prop2Auction.toSingleParamRule
        (fun b ↦ augmGreedyAlloc mode (prop2Auction.toMatchingInstance b))
        (Function.update prop2Bids₁ 2 (401 / 100)) 2 = 0 := by
      change prop2Auction.effectiveAlloc
        (augmGreedyAlloc mode (prop2Auction.toMatchingInstance prop2Bids₂)) 2 = 0
      rw [PositionAuction.effectiveAlloc_eq_sum, hocc2, Fin.sum_univ_four]
      simp
    rw [he1, he2] at hle
    norm_num at hle
  exact ⟨hcheck .mech1Literal (by funext j; fin_cases j <;> decide +kernel)
      (by funext j; fin_cases j <;> decide +kernel),
    hcheck .mech1Repaired (by funext j; fin_cases j <;> decide +kernel)
      (by funext j; fin_cases j <;> decide +kernel)⟩

/-- Corollary of Proposition 2 (`main.tex:451`): Mechanism 2 (randomizing with probability `1/2`
between Mechanism 1 and `G(v_max)`) cannot be made universally truthful by any payment rules, for
either literal or repaired Mechanism 1. -/
theorem prop_final_mech_not_universally_truthful :
    (∀ M₁ M₂ : Cslib.GameTheory.SingleParameter.Mechanism (Fin 5),
      M₁.allocation = prop2Auction.toSingleParamRule
        (fun b ↦ augmGreedyLiteral (prop2Auction.toMatchingInstance b)) →
      ¬ IsUniversallyTruthfulMechanism
        (twoBranchRandomized (1 / 2 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num) M₁ M₂)) ∧
    (∀ M₁ M₂ : Cslib.GameTheory.SingleParameter.Mechanism (Fin 5),
      M₁.allocation = prop2Auction.toSingleParamRule
        (fun b ↦ augmGreedy (prop2Auction.toMatchingInstance b)) →
      ¬ IsUniversallyTruthfulMechanism
        (twoBranchRandomized (1 / 2 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num) M₁ M₂)) := by
  have hp0 : (1 / 2 : ℝ≥0) ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; norm_num at this
  constructor
  · intro M₁ M₂ halloc hU
    have hmon : IsMonotoneRule M₁.allocation := (twoBranchRandomized_isDSIC_left hp0 hU).isMonotone
    rw [halloc] at hmon
    exact prop_mech1_not_monotone.1 hmon
  · intro M₁ M₂ halloc hU
    have hmon : IsMonotoneRule M₁.allocation := (twoBranchRandomized_isDSIC_left hp0 hU).isMonotone
    rw [halloc] at hmon
    exact prop_mech1_not_monotone.2 hmon

/-! ### Counterexample to Literal-Last-Pair Wording of Lemma 3 (`lem:structure`) -/

/-- Strict 2-agent, 2-position auction showing that when Mechanism 3 empties its active list after
a replacement cascade, `lastPopped` need not be the minimum examined density (`main.tex:508,511`).
-/
@[expose] def lemma3CeAuction : PositionAuction 2 2 where
  ctr := ![7, 5]
  size := ![1, 5]
  cap := 11

/-- Strictly positive bid profile for `lemma3CeAuction`. -/
@[expose] def lemma3CeBids : Fin 2 → ℝ := ![6, 15]

private def lemma3CeRat : RatMatchingInstance 2 2 where
  val := fun i j ↦ (![6, 15] : Fin 2 → ℚ) i * (![7, 5] : Fin 2 → ℚ) j
  size := ![1, 5]
  cap := 11

private theorem lemma3CeRat_toReal :
    lemma3CeRat.toReal = lemma3CeAuction.toMatchingInstance lemma3CeBids := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [lemma3CeRat, lemma3CeAuction, lemma3CeBids]
  · fin_cases i <;> simp [lemma3CeRat, lemma3CeAuction]
  · simp [lemma3CeRat, lemma3CeAuction]

/-- **Counterexample to the literal-last-pair wording of Lemma 3 (`lem:structure`,
`main.tex:506-511`)**: on `lemma3CeAuction` with `lemma3CeBids`, Mechanism 3 terminates with
`occ = ![some 1, some 0]` and `lastPopped = some (0, 1)`, yet `d(1, 0) = 21 < 30 = d(0, 1)`. Thus
the last examined pair is not the smallest examined density when execution terminates by emptying
the active list rather than by capacity stop. -/
theorem lemma_structure_literal_last_counterexample :
    let inst := lemma3CeAuction.toMatchingInstance lemma3CeBids
    StrictPositionAuction lemma3CeAuction ∧ (∀ i, 0 < lemma3CeBids i) ∧
    (augmGreedyFinal .mech3Fix inst).occ = ![some 1, some 0] ∧
    (augmGreedyFinal .mech3Fix inst).lastPopped = some (0, 1) ∧
    inst.density 1 0 < inst.density 0 1 := by
  have hstrict : StrictPositionAuction lemma3CeAuction := by
    refine ⟨?_, fun j ↦ ?_, fun i ↦ ?_, by norm_num [lemma3CeAuction], fun i ↦ ?_⟩
    · intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [lemma3CeAuction]; norm_num
    · fin_cases j <;> norm_num [lemma3CeAuction]
    · fin_cases i <;> norm_num [lemma3CeAuction]
    · fin_cases i <;> norm_num [lemma3CeAuction]
  have hb : ∀ i, 0 < lemma3CeBids i := fun i ↦ by fin_cases i <;> norm_num [lemma3CeBids]
  have hs : ∀ i, 0 < lemma3CeRat.size i := fun i ↦ by fin_cases i <;> norm_num [lemma3CeRat]
  have hsim := augmGreedyTrace_eq_ratTrace .mech3Fix lemma3CeRat hs (2 * 2 + 1)
  have hocc_rat : (ratAugmGreedyFinal .mech3Fix lemma3CeRat).occ = ![some 1, some 0] := by
    funext j; fin_cases j <;> decide +kernel
  have hlast_rat : (ratAugmGreedyFinal .mech3Fix lemma3CeRat).lastPopped = some (0, 1) := by
    decide +kernel
  refine ⟨hstrict, hb, ?_, ?_, ?_⟩
  · rw [← lemma3CeRat_toReal]; exact hsim.1.trans hocc_rat
  · rw [← lemma3CeRat_toReal]; exact hsim.2.2.2.2.2.1.trans hlast_rat
  · simp [MatchingInstance.density_eq, lemma3CeAuction, lemma3CeBids]
    norm_num

/-! ### Refutations of Lemma 5, Theorem 2, and Proposition 3 Universal Truthfulness -/

/-- Exact 6-agent, 3-position all-integer strict position auction refuting Lemma 5
(`lem:not-worse`), Theorem 2 (`thm:mon`), and universal truthfulness in Proposition 3
(`prop:ubfix`). -/
@[expose] def ceAuction : PositionAuction 6 3 where
  ctr := ![1000, 10, 1]
  size := ![1, 1, 20, 35, 26, 26]
  cap := 54

/-- Base strictly positive bid profile on `ceAuction`. -/
@[expose] def ceBids₁ : Fin 6 → ℝ := ![3001, 45, 60, 1, 72, 69]

/-- Deviated bid profile on `ceAuction` where agent 1 raises her bid from `45` to `66`. -/
@[expose] def ceBids₂ : Fin 6 → ℝ := Function.update ceBids₁ 1 66

private def ceRat (b : Fin 6 → ℚ) : RatMatchingInstance 6 3 where
  val := fun i j ↦ b i * (![1000, 10, 1] : Fin 3 → ℚ) j
  size := ![1, 1, 20, 35, 26, 26]
  cap := 54

private def ceRatBids₁ : Fin 6 → ℚ := ![3001, 45, 60, 1, 72, 69]
private def ceRatBids₂ : Fin 6 → ℚ := ![3001, 66, 60, 1, 72, 69]

private theorem ceRat_size_pos (b : Fin 6 → ℚ) : ∀ i, 0 < (ceRat b).size i := fun i ↦ by
  fin_cases i <;> norm_num [ceRat]

private theorem ceRat₁_toReal :
    (ceRat ceRatBids₁).toReal = ceAuction.toMatchingInstance ceBids₁ := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [ceRat, ceRatBids₁, ceAuction, ceBids₁]
  · fin_cases i <;> simp [ceRat, ceAuction]
  · simp [ceRat, ceAuction]

private theorem ceRat₂_toReal :
    (ceRat ceRatBids₂).toReal = ceAuction.toMatchingInstance ceBids₂ := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [ceRat, ceRatBids₂, ceAuction, ceBids₂, ceBids₁]
  · fin_cases i <;> simp [ceRat, ceAuction]
  · simp [ceRat, ceAuction]

/-- `ceAuction` satisfies every standing hypothesis (strictly decreasing positive CTRs, strictly
positive sizes `≤ W`, strictly positive bids, `ceBids₁ 1 < ceBids₂ 1`) AND has strictly distinct
densities across all 18 agent-position pairs in both profiles (zero ties). -/
theorem ceAuction_strict :
    StrictPositionAuction ceAuction ∧
    (∀ i, 0 < ceBids₁ i) ∧ (∀ i, 0 < ceBids₂ i) ∧ ceBids₁ 1 < ceBids₂ 1 ∧
    (∀ p q : Fin 6 × Fin 3, p ≠ q →
      (ceAuction.toMatchingInstance ceBids₁).density p.1 p.2 ≠
        (ceAuction.toMatchingInstance ceBids₁).density q.1 q.2) ∧
    (∀ p q : Fin 6 × Fin 3, p ≠ q →
      (ceAuction.toMatchingInstance ceBids₂).density p.1 p.2 ≠
        (ceAuction.toMatchingInstance ceBids₂).density q.1 q.2) := by
  have hdist : ∀ b : Fin 6 → ℚ,
      (∀ p q : Fin 6 × Fin 3, p ≠ q →
        (ceRat b).val p.1 p.2 * (ceRat b).size q.1 ≠
          (ceRat b).val q.1 q.2 * (ceRat b).size p.1) →
      ∀ p q : Fin 6 × Fin 3, p ≠ q →
        (ceRat b).toReal.density p.1 p.2 ≠ (ceRat b).toReal.density q.1 q.2 := by
    intro b hne p q hpq heq
    have hp : (0 : ℝ) < ((ceRat b).size p.1 : ℝ) := by exact_mod_cast ceRat_size_pos b p.1
    have hq : (0 : ℝ) < ((ceRat b).size q.1 : ℝ) := by exact_mod_cast ceRat_size_pos b q.1
    rw [MatchingInstance.density_eq, MatchingInstance.density_eq, RatMatchingInstance.toReal_val,
      RatMatchingInstance.toReal_val, RatMatchingInstance.toReal_size,
      RatMatchingInstance.toReal_size, div_eq_div_iff hp.ne' hq.ne'] at heq
    exact hne p q hpq (Rat.cast_injective (α := ℝ) (by push_cast; exact heq))
  refine ⟨⟨?_, fun j ↦ ?_, fun i ↦ ?_, by norm_num [ceAuction], fun i ↦ ?_⟩,
    fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [ceAuction]; norm_num
  · fin_cases j <;> norm_num [ceAuction]
  · fin_cases i <;> norm_num [ceAuction]
  · fin_cases i <;> norm_num [ceAuction]
  · fin_cases i <;> norm_num [ceBids₁]
  · fin_cases i <;> simp [ceBids₂, ceBids₁]
  · simp [ceBids₂, ceBids₁]; norm_num
  · rw [← ceRat₁_toReal]
    exact hdist ceRatBids₁ (by decide +kernel)
  · rw [← ceRat₂_toReal]
    exact hdist ceRatBids₂ (by decide +kernel)

/-- Under `ceBids₁`, Mechanism 3 terminates with `occ = ![some 0, some 2, some 1]` (agent 1 wins
position 2 with CTR `1`). -/
theorem ce_run1_occ :
    augmGreedyFix (ceAuction.toMatchingInstance ceBids₁) = ![some 0, some 2, some 1] := by
  rw [augmGreedyFix_eq, ← ceRat₁_toReal,
    augmGreedyAlloc_eq_ratFinal_occ .mech3Fix _ (ceRat_size_pos _)]
  funext j; fin_cases j <;> decide +kernel

/-- Under `ceBids₂`, at step 10 Mechanism 3 assigns agent 1 to position 2 (`occ = ![0, 4, 1]`),
matching her final position under `ceBids₁`. -/
theorem ce_run2_step10 :
    (augmGreedyTrace .mech3Fix (ceAuction.toMatchingInstance ceBids₂) 10).occ =
      ![some 0, some 4, some 1] := by
  rw [← ceRat₂_toReal, (augmGreedyTrace_eq_ratTrace .mech3Fix _ (ceRat_size_pos _) 10).1]
  funext j; fin_cases j <;> decide +kernel

/-- Under `ceBids₂`, at step 13 agent 5 replaces agent 1 at position 2 (`occ = ![0, 4, 5]`), and
Mechanism 3 terminates with final allocation `![some 0, some 4, some 5]` (agent 1 unassigned). -/
theorem ce_run2_occ :
    augmGreedyFix (ceAuction.toMatchingInstance ceBids₂) = ![some 0, some 4, some 5] := by
  rw [augmGreedyFix_eq, ← ceRat₂_toReal,
    augmGreedyAlloc_eq_ratFinal_occ .mech3Fix _ (ceRat_size_pos _)]
  funext j; fin_cases j <;> decide +kernel

/-- **Refutation of Lemma 5 (`lem:not-worse`, `main.tex:543-546`)**: on the strictly
positive, tie-free position auction `ceAuction`, agent 1 occupies position `2` in the final
allocation of Mechanism 3 under `ceBids₁`, yet after raising her bid to
`ceBids₂ = update ceBids₁ 1 66`, agent 1 is assigned to position `2` at step 10 and is subsequently
replaced at position `2` by agent 5 (ending unassigned in the final allocation). -/
theorem lemma_not_worse_refuted :
    ∃ (n k : ℕ) (P : PositionAuction n k) (b : Fin n → ℝ) (i : Fin n) (v' : ℝ) (j : Fin k)
      (t₁ t₂ : ℕ),
      StrictPositionAuction P ∧ (∀ u, 0 < b u) ∧ b i < v' ∧ t₁ < t₂ ∧
      augmGreedyFix (P.toMatchingInstance b) j = some i ∧
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b i v')) t₁).occ j =
        some i ∧
      (augmGreedyTrace .mech3Fix (P.toMatchingInstance (Function.update b i v')) t₂).occ j ≠
        some i ∧
      augmGreedyFix (P.toMatchingInstance (Function.update b i v')) j ≠ some i := by
  refine ⟨6, 3, ceAuction, ceBids₁, 1, 66, 2, 10, 13,
    ceAuction_strict.1, ceAuction_strict.2.1, ceAuction_strict.2.2.2.1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [ce_run1_occ]; rfl
  · change (augmGreedyTrace .mech3Fix (ceAuction.toMatchingInstance ceBids₂) 10).occ 2 = some 1
    rw [ce_run2_step10]; rfl
  · change (augmGreedyTrace .mech3Fix (ceAuction.toMatchingInstance ceBids₂) 13).occ 2 ≠ some 1
    have h13 : (augmGreedyTrace .mech3Fix (ceAuction.toMatchingInstance ceBids₂) 13).occ =
        ![some 0, some 4, some 5] := by
      rw [← ceRat₂_toReal, (augmGreedyTrace_eq_ratTrace .mech3Fix _ (ceRat_size_pos _) 13).1]
      funext j; fin_cases j <;> decide +kernel
    rw [h13]; decide
  · change augmGreedyFix (ceAuction.toMatchingInstance ceBids₂) 2 ≠ some 1
    rw [ce_run2_occ]; decide

/-- **Refutation of Theorem 2 (`thm:mon`, `main.tex:556-558`)**: Mechanism 3
(`alg:augm_greedy_fix`) is NOT monotone, even on strictly positive, tie-free position auctions
with positive bids (`ceAuction`, `ceBids₁`, `ceBids₂`). -/
theorem theorem_mech3_not_monotone :
    StrictPositionAuction ceAuction ∧
    ¬ IsMonotoneRule (ceAuction.toSingleParamRule
        (fun b ↦ augmGreedyFix (ceAuction.toMatchingInstance b))) := by
  have hb_nn : 0 ≤ ceBids₁ := fun i ↦ (ceAuction_strict.2.1 i).le
  refine ⟨ceAuction_strict.1, fun hmon ↦ ?_⟩
  have hle := hmon 1 ceBids₁ hb_nn (hb_nn 1) (by norm_num : (0 : ℝ) ≤ 66)
    (by simp [ceBids₁]; norm_num)
  dsimp only at hle
  rw [Function.update_eq_self] at hle
  have he1 : ceAuction.toSingleParamRule
      (fun b ↦ augmGreedyFix (ceAuction.toMatchingInstance b)) ceBids₁ 1 = 1 := by
    change ceAuction.effectiveAlloc (augmGreedyFix (ceAuction.toMatchingInstance ceBids₁)) 1 = 1
    rw [ce_run1_occ, PositionAuction.effectiveAlloc_eq_sum, Fin.sum_univ_three]
    simp [ceAuction]
  have he2 : ceAuction.toSingleParamRule
      (fun b ↦ augmGreedyFix (ceAuction.toMatchingInstance b))
      (Function.update ceBids₁ 1 66) 1 = 0 := by
    change ceAuction.effectiveAlloc (augmGreedyFix (ceAuction.toMatchingInstance ceBids₂)) 1 = 0
    rw [PositionAuction.effectiveAlloc_eq_sum, ce_run2_occ, Fin.sum_univ_three]
    simp
  rw [he1, he2] at hle
  norm_num at hle

/-- **Refutation of Theorem 2 under Reading A (`prevAssigned`, `main.tex:481`)**: the exact
same tie-free strict position auction `ceAuction` also refutes monotonicity of Mechanism 3 when
re-insertion skips only previously *assigned* pairs (`augmGreedyFixReadingA`). -/
theorem theorem_mech3_readingA_not_monotone :
    ¬ IsMonotoneRule (ceAuction.toSingleParamRule
        (fun b ↦ augmGreedyFixReadingA (ceAuction.toMatchingInstance b))) := by
  have h1 : augmGreedyFixReadingA (ceAuction.toMatchingInstance ceBids₁) =
      ![some 0, some 2, some 1] := by
    rw [← ceRat₁_toReal, augmGreedyFixReadingA_eq_ratReadingA_occ _ (ceRat_size_pos _) (t := 10)
      (by decide +kernel) (by decide)]
    funext j; fin_cases j <;> decide +kernel
  have h2 : augmGreedyFixReadingA (ceAuction.toMatchingInstance ceBids₂) =
      ![some 0, some 4, some 5] := by
    rw [← ceRat₂_toReal, augmGreedyFixReadingA_eq_ratReadingA_occ _ (ceRat_size_pos _) (t := 16)
      (by decide +kernel) (by decide)]
    funext j; fin_cases j <;> decide +kernel
  have hb_nn : 0 ≤ ceBids₁ := fun i ↦ (ceAuction_strict.2.1 i).le
  intro hmon
  have hle := hmon 1 ceBids₁ hb_nn (hb_nn 1) (by norm_num : (0 : ℝ) ≤ 66)
    (by simp [ceBids₁]; norm_num)
  dsimp only at hle
  rw [Function.update_eq_self] at hle
  have he1 : ceAuction.toSingleParamRule
      (fun b ↦ augmGreedyFixReadingA (ceAuction.toMatchingInstance b)) ceBids₁ 1 = 1 := by
    change ceAuction.effectiveAlloc
      (augmGreedyFixReadingA (ceAuction.toMatchingInstance ceBids₁)) 1 = 1
    rw [h1, PositionAuction.effectiveAlloc_eq_sum, Fin.sum_univ_three]
    simp [ceAuction]
  have he2 : ceAuction.toSingleParamRule
      (fun b ↦ augmGreedyFixReadingA (ceAuction.toMatchingInstance b))
      (Function.update ceBids₁ 1 66) 1 = 0 := by
    change ceAuction.effectiveAlloc
      (augmGreedyFixReadingA (ceAuction.toMatchingInstance ceBids₂)) 1 = 0
    rw [PositionAuction.effectiveAlloc_eq_sum, h2, Fin.sum_univ_three]
    simp
  rw [he1, he2] at hle
  norm_num at hle

/-- **Refutation of Universal Truthfulness in Proposition 3 (`prop:ubfix`,
`main.tex:576-578`)**: Mechanism 4 (`alg:final_mech_fix`, running Mechanism 3 with probability
`1/4` and `G(v_max)` with probability `3/4`) cannot be made universally truthful by ANY payment
rules, by Myerson's Lemma necessity (`Mechanism.IsDSIC.isMonotone`) applied to `ceAuction`. -/
theorem prop_final_mech_fix_not_universally_truthful :
    ∀ M₁ M₂ : Cslib.GameTheory.SingleParameter.Mechanism (Fin 6),
      M₁.allocation = ceAuction.toSingleParamRule
        (fun b ↦ augmGreedyFix (ceAuction.toMatchingInstance b)) →
      ¬ IsUniversallyTruthfulMechanism
        (twoBranchRandomized (1 / 4 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num) M₁ M₂) := by
  intro M₁ M₂ halloc hU
  have hp0 : (1 / 4 : ℝ≥0) ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; norm_num at this
  have hmon : IsMonotoneRule M₁.allocation := (twoBranchRandomized_isDSIC_left hp0 hU).isMonotone
  rw [halloc] at hmon
  exact theorem_mech3_not_monotone.2 hmon

end Papers.arxiv_2605_12040
