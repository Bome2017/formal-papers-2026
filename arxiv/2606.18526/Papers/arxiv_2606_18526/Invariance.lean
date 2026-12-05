module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio F. G. Buono, "From Bits to
   Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
   Interface of the MR-OTP", arXiv:2606.18526 (v1), https://arxiv.org/abs/2606.18526v1, DOI:
   https://doi.org/10.5281/zenodo.20723997. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18526.BaseRecovery
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Known-Plaintext Base Recovery Regimes, Posterior Invariance, and Temporal Security

Formalization of Section 8.7 (`arXiv:2606.18526v1`, Fabio F. G. Buono) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `PolySampleBaseRecoveryAlg`, `BRPSampleHardness`, `BRPHardnessAtSchedule`: sample-bounded BRP
  hardness predicates (`op:brp-hardness`) for arbitrary polynomial sample schedules `T(L)` and
  prescribed sample schedules `T : ℕ → ℕ` on base-independent plaintexts.
* `maxDigitEstimator`, `maxDigitEstimator_eq_iff`, `maxDigitEstimator_coord_hit_prob`,
  `not_brpSampleHardness_of_ge_three`, `brpSuccessProb_le_bayes_sum`,
  `brpSuccessProb_le_const_schedule`, `brpHardnessAtSchedule_const`: exact analysis of the
  `O(L * T)` coordinatewise maximum-digit estimator, affirmative resolution of `op:brp-hardness`
  for unrestricted polynomial `T(L)` and fixed `bMax ≥ 3`, and **unconditional** proof of
  `BRPHardnessAtSchedule bMax (fun _ ↦ T₀)` for every `bMax ≥ 2` and every constant sample count
  `T₀ : ℕ` (including `T₀ = 1` and every `T₀ ≥ 1` of `def:brp`).
* `jointWithFreshCipher`, `thm_invariance_pmf`, `thm_invariance_indep_pmf`, `thm_invariance_cond`:
  Invariance Theorem (`thm:invariance`) in PMF and measure-theoretic conditional forms.
* `prop_twolayer_const_schedule`, `cor_restricted_support`, `rem_optimal_base`, `cor_temporal`:
  unconditional two-layer separation and constant-schedule known-plaintext security
  (`prop:twolayer`), restricted message support and Shannon entropy excess
  (`cor:restricted-support`), product-support base selection (`rem:optimal-base`), and
  unconditional temporal security (`cor:temporal`).

## Source correspondence
* `op:brp-hardness`, `prop:twolayer`: `PolySampleBaseRecoveryAlg`, `BRPSampleHardness`,
  `BRPHardnessAtSchedule`, `not_brpSampleHardness_of_ge_three`, `brpHardnessAtSchedule_const`,
  `prop_twolayer_const_schedule`.
* `thm:invariance`: `thm_invariance_pmf`, `thm_invariance_indep_pmf`, `thm_invariance_cond`.
* `cor:restricted-support`, `rem:optimal-base`: `cor_restricted_support`, `rem_optimal_base`.
* `cor:temporal`: `cor_temporal`.

## Formalization Notes
* `op:brp-hardness` and `prop:twolayer` (`MR-OTPHorner.tex:1335-1388`): for any fixed `bMax ≥ 3`
  and polynomial sample count `T(L) = bMax * (L + 1) ^ 2`, the deterministic `O(L * T(L))`
  estimator `maxDigitEstimator` outputs `B` with probability tending to `1` while the feasible-set
  baseline `E[1 / |F_T|]` decays exponentially (`≤ ((bMax - 2 + 1 / (bMax - 1)) / (bMax - 1)) ^ L`),
  answering `op:brp-hardness` affirmatively (`not_brpSampleHardness_of_ge_three`); by contrast, for
  every constant sample schedule `T(L) = T₀` (including `T₀ ≥ 1`), every algorithm has recovery
  probability at most `(1 - ((bMax - 2) / (bMax - 1)) * (1 - 1 / bMax) ^ T₀) ^ L → 0`, so
  `BRPHardnessAtSchedule bMax (fun _ ↦ T₀)` and `prop_twolayer_const_schedule` hold
  **unconditionally** (`brpHardnessAtSchedule_const`).
-/

public section

namespace Papers.arxiv_2606_18526

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Filter

/-! ### Section 8.7: Known-Plaintext Sample Regimes and the Maximum-Digit Estimator -/

/-- Randomized base-recovery algorithm family operating on a polynomial known-plaintext sample
schedule `T(L) ≤ c * (L + 1) ^ d` (`op:brp-hardness`, with no artificial or unlinked time-step
fields: hardness bounds hold against all randomized maps `run`, while the polynomial-time attack
`maxDigitEstimator` is an explicit `O(L * T)`-operation `Finset.sup` formula). -/
structure PolySampleBaseRecoveryAlg where
  /-- Known-plaintext sample count schedule `T(L)`. -/
  sampleCount : ℕ → ℕ
  /-- Randomized recovery map taking `sampleCount L` pairs to a distribution over `Fin L → ℕ`. -/
  run : ∀ L : ℕ, (Fin (sampleCount L) → (Fin L → ℕ) × (Fin L → ℕ)) → PMF (Fin L → ℕ)
  /-- Polynomial sample bound `T(L) ≤ c * (L + 1) ^ d`. -/
  polySamples : ∃ c d : ℕ, ∀ L : ℕ, sampleCount L ≤ c * (L + 1) ^ d

/-- Unrestricted polynomial-sample BRP hardness (`op:brp-hardness`): no polynomial-sample
randomized recovery algorithm achieves non-negligible advantage over `brpFeasibleBaseline` on
base-independent plaintext sequences `mSeq L : Fin (alg.sampleCount L) → Fin L → Fin 2`. -/
def BRPSampleHardness (bMax : ℕ) : Prop :=
  ∀ (alg : PolySampleBaseRecoveryAlg)
    (mSeq : ∀ L : ℕ, Fin (alg.sampleCount L) → Fin L → Fin 2)
    (k : ℕ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      brpSuccessProb bMax (mSeq L) (alg.run L) -
        brpFeasibleBaseline bMax (mSeq L) ≤ ((L + 1 : ℝ) ^ k)⁻¹

/-- Definitional unfolding of `BRPSampleHardness`. -/
theorem brpSampleHardness_def (bMax : ℕ) :
    BRPSampleHardness bMax ↔
      ∀ (alg : PolySampleBaseRecoveryAlg)
        (mSeq : ∀ L : ℕ, Fin (alg.sampleCount L) → Fin L → Fin 2)
        (k : ℕ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
          brpSuccessProb bMax (mSeq L) (alg.run L) -
            brpFeasibleBaseline bMax (mSeq L) ≤ ((L + 1 : ℝ) ^ k)⁻¹ := by rfl

/-- Schedule-indexed BRP hardness (`op:brp-hardness` for a prescribed sample schedule `T : ℕ → ℕ`,
such as constant `T(L) = T₀` with `T₀ ≥ 1` in `def:brp`, `thm:query-lower-bound`, and
`rem:two-secrets`): no randomized algorithm given `T L` known-plaintext pairs achieves
non-negligible advantage over `brpFeasibleBaseline`. -/
def BRPHardnessAtSchedule (bMax : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ (run : ∀ L : ℕ, (Fin (T L) → (Fin L → ℕ) × (Fin L → ℕ)) → PMF (Fin L → ℕ))
    (mSeq : ∀ L : ℕ, Fin (T L) → Fin L → Fin 2)
    (k : ℕ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      brpSuccessProb bMax (mSeq L) (run L) -
        brpFeasibleBaseline bMax (mSeq L) ≤ ((L + 1 : ℝ) ^ k)⁻¹

/-- Definitional unfolding of `BRPHardnessAtSchedule`. -/
theorem brpHardnessAtSchedule_def (bMax : ℕ) (T : ℕ → ℕ) :
    BRPHardnessAtSchedule bMax T ↔
      ∀ (run : ∀ L : ℕ, (Fin (T L) → (Fin L → ℕ) × (Fin L → ℕ)) → PMF (Fin L → ℕ))
        (mSeq : ∀ L : ℕ, Fin (T L) → Fin L → Fin 2)
        (k : ℕ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
          brpSuccessProb bMax (mSeq L) (run L) -
            brpFeasibleBaseline bMax (mSeq L) ≤ ((L + 1 : ℝ) ^ k)⁻¹ := by rfl

/-- Unrestricted `BRPSampleHardness bMax` implies `BRPHardnessAtSchedule bMax T` on any
polynomially bounded schedule `T`. -/
theorem BRPSampleHardness.atSchedule {bMax : ℕ} (h : BRPSampleHardness bMax) (T : ℕ → ℕ)
    (hpoly : ∃ c d : ℕ, ∀ L : ℕ, T L ≤ c * (L + 1) ^ d) :
    BRPHardnessAtSchedule bMax T :=
  fun run mSeq k ↦ h ⟨T, run, hpoly⟩ mSeq k

/-- The explicit `O(L * T)` coordinatewise maximum-digit base estimator
`b*_i = max 2 (1 + max_t max(m_i^(t), c_i^(t)))`. -/
def maxDigitEstimator {L T : ℕ}
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) : Fin L → ℕ :=
  fun i ↦ max 2 (1 + Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i))

/-- Definitional unfolding of `maxDigitEstimator`. -/
theorem maxDigitEstimator_def {L T : ℕ}
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) :
    maxDigitEstimator pairs =
      fun i ↦ max 2 (1 + Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i)) :=
  by rfl

/-- Pointwise evaluation of `maxDigitEstimator`. -/
@[simp]
theorem maxDigitEstimator_apply {L T : ℕ}
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) (i : Fin L) :
    maxDigitEstimator pairs i =
      max 2 (1 + Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i)) := by rfl

/-- `maxDigitEstimator pairs` is always the coordinatewise minimum element of
`feasibleBases bMax pairs` whenever `feasibleBases bMax pairs` is nonempty. -/
theorem maxDigitEstimator_le_of_mem {L T bMax : ℕ}
    {pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)} {b : Fin L → ℕ}
    (hb : b ∈ feasibleBases bMax pairs) (i : Fin L) :
    maxDigitEstimator pairs i ≤ b i := by
  obtain ⟨hbRange, hmax⟩ := mem_feasibleBases_iff.mp hb
  refine max_le (hbRange i).1 ?_
  rw [Nat.add_comm, Nat.add_one_le_iff,
    Finset.sup_lt_iff (lt_of_lt_of_le Nat.zero_lt_two (hbRange i).1)]
  exact fun t _ ↦ hmax t i

/-- `maxDigitEstimator pairs` belongs to `feasibleBases bMax pairs` whenever `F_T` is
nonempty. -/
theorem maxDigitEstimator_mem_feasibleBases {L T bMax : ℕ}
    {pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)}
    (hne : (feasibleBases bMax pairs).Nonempty) :
    maxDigitEstimator pairs ∈ feasibleBases bMax pairs := by
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨hb₀Range, _⟩ := mem_feasibleBases_iff.mp hb₀
  refine mem_feasibleBases_iff.mpr
    ⟨fun i ↦ ⟨le_max_left 2 _, le_trans (maxDigitEstimator_le_of_mem hb₀ i) (hb₀Range i).2⟩,
      fun t i ↦ ?_⟩
  have hle : max ((pairs t).1 i) ((pairs t).2 i) ≤
      Finset.univ.sup fun s : Fin T ↦ max ((pairs s).1 i) ((pairs s).2 i) :=
    Finset.le_sup (f := fun s : Fin T ↦ max ((pairs s).1 i) ((pairs s).2 i)) (Finset.mem_univ t)
  have hright : 1 + Finset.univ.sup (fun s : Fin T ↦ max ((pairs s).1 i) ((pairs s).2 i)) ≤
      maxDigitEstimator pairs i := le_max_right 2 _
  omega

/-- Exact characterization of when `maxDigitEstimator (toNatPairs mSeq cSeq)` recovers the
true base sequence `b ∈ baseSpace L bMax`: it succeeds if and only if at every coordinate
`i`, either `b i = 2` or some sample `t` hits the maximum digit `b i - 1`. -/
theorem maxDigitEstimator_eq_iff {L T bMax : ℕ} {b : Fin L → ℕ}
    (hb : b ∈ baseSpace L bMax) (mSeq cSeq : Fin T → KeySpace b) :
    maxDigitEstimator (toNatPairs mSeq cSeq) = b ↔
      ∀ i : Fin L, b i = 2 ∨ ∃ t : Fin T, (mSeq t i).val = b i - 1 ∨ (cSeq t i).val = b i - 1 := by
  have hmem : b ∈ feasibleBases bMax (toNatPairs mSeq cSeq) :=
    mem_feasibleBases_toNatPairs hb mSeq cSeq
  constructor
  · intro heq i
    have hbi2 : 2 ≤ b i := (mem_baseSpace_iff.mp hb i).1
    by_cases h2 : b i = 2
    · exact Or.inl h2
    · right
      have hi := congrFun heq i
      simp only [maxDigitEstimator_apply, toNatPairs_apply] at hi
      have hsup_eq :
          1 + (Finset.univ.sup fun t : Fin T ↦ max (mSeq t i).val (cSeq t i).val) = b i := by
        omega
      have hT : 0 < T := by
        cases T with
        | zero => simp at hsup_eq; omega
        | succ _ => exact Nat.succ_pos _
      let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
      have hsup_le :
          (Finset.univ.sup fun t : Fin T ↦ max (mSeq t i).val (cSeq t i).val) ≤ b i - 1 := by
        refine Finset.sup_le fun t _ ↦ ?_
        have := (mSeq t i).isLt; have := (cSeq t i).isLt; omega
      have hsup_exact :
          (Finset.univ.sup fun t : Fin T ↦ max (mSeq t i).val (cSeq t i).val) = b i - 1 :=
        le_antisymm hsup_le (by omega)
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin T)))
        Finset.univ_nonempty (fun t : Fin T ↦ max (mSeq t i).val (cSeq t i).val)
      rw [Finset.sup'_eq_sup, hsup_exact] at ht
      refine ⟨t, ?_⟩
      rcases le_total (mSeq t i).val (cSeq t i).val with hle | hge
      · right; rw [max_eq_right hle] at ht; exact ht.symm
      · left; rw [max_eq_left hge] at ht; exact ht.symm
  · intro hall
    ext i
    have hbi2 : 2 ≤ b i := (mem_baseSpace_iff.mp hb i).1
    apply le_antisymm (maxDigitEstimator_le_of_mem hmem i)
    simp only [maxDigitEstimator_apply, toNatPairs_apply]
    rcases hall i with h2 | ⟨t, hm | hc⟩
    · exact le_trans (le_of_eq h2) (le_max_left 2 _)
    · have hle : (mSeq t i).val ≤
          Finset.univ.sup fun s : Fin T ↦ max (mSeq s i).val (cSeq s i).val :=
        le_trans (le_max_left _ _)
          (Finset.le_sup (f := fun s : Fin T ↦ max (mSeq s i).val (cSeq s i).val)
            (Finset.mem_univ t))
      exact le_trans (by omega) (le_max_right 2 _)
    · have hle : (cSeq t i).val ≤
          Finset.univ.sup fun s : Fin T ↦ max (mSeq s i).val (cSeq s i).val :=
        le_trans (le_max_right _ _)
          (Finset.le_sup (f := fun s : Fin T ↦ max (mSeq s i).val (cSeq s i).val)
            (Finset.mem_univ t))
      exact le_trans (by omega) (le_max_right 2 _)

/-- Exact single-coordinate hit probability for `maxDigitEstimator` under `T` independent
uniform ciphertexts: at coordinate `i` with `2 ≤ b i`, the probability that at least one
ciphertext digit `(c_t)_i` equals `b i - 1` is `1 - (1 - 1 / (b i : ℝ)) ^ T`. -/
theorem maxDigitEstimator_coord_hit_prob {L : ℕ} (T : ℕ) (b : Fin L → ℕ)
    (hb : ∀ i, 2 ≤ b i) (i : Fin L) :
    let hbPos : ∀ j, 0 < b j := fun j ↦ lt_of_lt_of_le Nat.zero_lt_two (hb j)
    let _ : Nonempty (KeySpace b) := nonempty_keySpace hbPos
    let hitSet : Finset (Fin T → KeySpace b) :=
      Finset.univ.filter fun cSeq ↦ ∃ t : Fin T, (cSeq t i).val = b i - 1
    (hitSet.card : ℝ) / (Fintype.card (Fin T → KeySpace b) : ℝ) =
      1 - (1 - 1 / (b i : ℝ)) ^ T := by
  classical
  intro hbPos _ hitSet
  let topDigit : ∀ j : Fin L, Fin (b j) := fun j ↦ ⟨b j - 1, Nat.sub_lt (hbPos j) Nat.zero_lt_one⟩
  let missSet : Finset (Fin T → KeySpace b) :=
    Fintype.piFinset fun _ : Fin T ↦
      Fintype.piFinset fun j : Fin L ↦
        if j = i then (Finset.univ : Finset (Fin (b j))).erase (topDigit j) else Finset.univ
  have hmiss_eq :
      missSet = Finset.univ.filter fun cSeq : Fin T → KeySpace b ↦
        ¬ ∃ t : Fin T, (cSeq t i).val = b i - 1 := by
    ext cSeq
    simp only [missSet, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists]
    constructor
    · intro h t hval
      have hi := h t i
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hi
      exact (Finset.mem_erase.mp hi).1 (Fin.ext hval)
    · intro h t j
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
        exact Finset.mem_erase.mpr ⟨fun heq ↦ h t (congrArg Fin.val heq), Finset.mem_univ _⟩
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hji]
        exact Finset.mem_univ _
  have hsum_card : hitSet.card + missSet.card = Fintype.card (Fin T → KeySpace b) := by
    rw [hmiss_eq]
    simpa [hitSet] using Finset.card_filter_add_card_filter_not
      (fun cSeq : Fin T → KeySpace b ↦ ∃ t : Fin T, (cSeq t i).val = b i - 1)
      (s := (Finset.univ : Finset (Fin T → KeySpace b)))
  have hmiss_card :
      missSet.card = ((b i - 1) * ∏ j ∈ Finset.univ.erase i, b j) ^ T := by
    rw [Fintype.card_piFinset_const]
    congr 1
    rw [Fintype.card_piFinset]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin L))
      (fun j : Fin L ↦
        (if j = i then (Finset.univ : Finset (Fin (b j))).erase (topDigit j) else Finset.univ).card)
      (Finset.mem_univ i)
    rw [← hsplit]
    congr 1
    · rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, Finset.card_univ, Fintype.card_fin]
  have htot_card :
      Fintype.card (Fin T → KeySpace b) = (b i * ∏ j ∈ Finset.univ.erase i, b j) ^ T := by
    rw [Fintype.card_fun, Fintype.card_fin, card_keySpace, radixProd_def,
      ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
  have hrest_pos : (0 : ℝ) < ∏ j ∈ Finset.univ.erase i, (b j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hbPos j)
  have hbi_pos : (0 : ℝ) < (b i : ℝ) := Nat.cast_pos.mpr (hbPos i)
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin T → KeySpace b) : ℝ) := by
    rw [htot_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_prod]
    exact pow_pos (mul_pos hbi_pos hrest_pos) T
  have hhit_real :
      (hitSet.card : ℝ) = (Fintype.card (Fin T → KeySpace b) : ℝ) - (missSet.card : ℝ) := by
    have : (hitSet.card : ℝ) + (missSet.card : ℝ) = (Fintype.card (Fin T → KeySpace b) : ℝ) := by
      exact_mod_cast hsum_card
    linarith
  rw [hhit_real, sub_div, div_self htot_pos.ne', hmiss_card, htot_card, Nat.cast_pow, Nat.cast_pow,
    ← div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod,
    mul_div_mul_right _ _ hrest_pos.ne', Nat.cast_sub (by have := hb i; omega : 1 ≤ b i),
    Nat.cast_one, sub_div, div_self hbi_pos.ne']

/-- Lower bound on the recovery probability of `maxDigitEstimator` for any fixed `b` in
`baseSpace L bMax` and any plaintext sequence `mSeq`: by union bound over the `L` coordinates,
`maxDigitEstimator` fails to output `b` with probability at most `L * (1 - 1 / bMax) ^ T`. -/
theorem maxDigitEstimator_prob_ge {L T bMax : ℕ} (hbMax : 2 ≤ bMax) {b : Fin L → ℕ}
    (hb : b ∈ baseSpace L bMax) (mSeq : Fin T → KeySpace b) :
    let hbPos : ∀ j, 0 < b j :=
      fun j ↦ lt_of_lt_of_le Nat.zero_lt_two (mem_baseSpace_iff.mp hb j).1
    let _ : Nonempty (KeySpace b) := nonempty_keySpace hbPos
    1 - (L : ℝ) * (1 - 1 / (bMax : ℝ)) ^ T ≤
      ((Fintype.card (Fin T → KeySpace b) : ℝ)⁻¹ *
        ∑ cSeq : Fin T → KeySpace b,
          ((PMF.pure (maxDigitEstimator (toNatPairs mSeq cSeq))) b).toReal) := by
  classical
  intro hbPos _
  have hb2 : ∀ i, 2 ≤ b i := fun i ↦ (mem_baseSpace_iff.mp hb i).1
  have hbLe : ∀ i, b i ≤ bMax := fun i ↦ (mem_baseSpace_iff.mp hb i).2
  let succSet : Finset (Fin T → KeySpace b) :=
    Finset.univ.filter fun cSeq ↦ maxDigitEstimator (toNatPairs mSeq cSeq) = b
  let badCoord (i : Fin L) : Finset (Fin T → KeySpace b) :=
    if b i = 2 then ∅
    else Finset.univ.filter fun cSeq ↦ ¬ ∃ t : Fin T, (cSeq t i).val = b i - 1
  have hsum_eq :
      (∑ cSeq : Fin T → KeySpace b,
        ((PMF.pure (maxDigitEstimator (toNatPairs mSeq cSeq))) b).toReal) = succSet.card := by
    have hpt : ∀ cSeq : Fin T → KeySpace b,
        ((PMF.pure (maxDigitEstimator (toNatPairs mSeq cSeq))) b).toReal =
          if maxDigitEstimator (toNatPairs mSeq cSeq) = b then 1 else 0 := by
      intro cSeq
      rw [PMF.pure_apply]
      by_cases heq : maxDigitEstimator (toNatPairs mSeq cSeq) = b
      · simp [heq]
      · have hne : b ≠ maxDigitEstimator (toNatPairs mSeq cSeq) := Ne.symm heq
        simp [heq, hne]
    simp_rw [hpt]
    rw [Finset.sum_boole]
  have hcompl_sub :
      (Finset.univ \ succSet) ⊆ Finset.univ.biUnion badCoord := by
    intro cSeq hcSeq
    rw [Finset.mem_sdiff] at hcSeq
    have hne : ¬ maxDigitEstimator (toNatPairs mSeq cSeq) = b := by
      simpa [succSet] using hcSeq.2
    rw [maxDigitEstimator_eq_iff hb] at hne
    push Not at hne
    obtain ⟨i, hbne2, hno⟩ := hne
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simp only [badCoord, ite_eq_right_iff.mpr fun h ↦ absurd h hbne2, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists]
    exact fun t ht ↦ (hno t).2 ht
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin T → KeySpace b) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hbad_bound : ∀ i : Fin L,
      ((badCoord i).card : ℝ) / (Fintype.card (Fin T → KeySpace b) : ℝ) ≤
        (1 - 1 / (bMax : ℝ)) ^ T := by
    intro i
    by_cases h2 : b i = 2
    · simp only [badCoord, ite_eq_left_iff.mpr fun h ↦ absurd h2 h, Finset.card_empty,
        Nat.cast_zero, zero_div]
      refine pow_nonneg ?_ T
      have hbMax_pos : (2 : ℝ) ≤ (bMax : ℝ) := Nat.cast_le.mpr hbMax
      have : 1 / (bMax : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    · simp only [badCoord, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      let hitSet : Finset (Fin T → KeySpace b) :=
        Finset.univ.filter fun cSeq ↦ ∃ t : Fin T, (cSeq t i).val = b i - 1
      have hpart : hitSet.card +
          (Finset.univ.filter fun cSeq : Fin T → KeySpace b ↦
            ¬ ∃ t : Fin T, (cSeq t i).val = b i - 1).card =
          Fintype.card (Fin T → KeySpace b) := by
        simpa [hitSet] using Finset.card_filter_add_card_filter_not
          (fun cSeq : Fin T → KeySpace b ↦ ∃ t : Fin T, (cSeq t i).val = b i - 1)
          (s := (Finset.univ : Finset (Fin T → KeySpace b)))
      have hhit := maxDigitEstimator_coord_hit_prob T b hb2 i
      have hmiss_prob :
          ((Finset.univ.filter fun cSeq : Fin T → KeySpace b ↦
              ¬ ∃ t : Fin T, (cSeq t i).val = b i - 1).card : ℝ) /
            (Fintype.card (Fin T → KeySpace b) : ℝ) =
          (1 - 1 / (b i : ℝ)) ^ T := by
        have hpartR : (hitSet.card : ℝ) +
            ((Finset.univ.filter fun cSeq : Fin T → KeySpace b ↦
              ¬ ∃ t : Fin T, (cSeq t i).val = b i - 1).card : ℝ) =
            (Fintype.card (Fin T → KeySpace b) : ℝ) := by exact_mod_cast hpart
        have hsum1 :
            (hitSet.card : ℝ) / (Fintype.card (Fin T → KeySpace b) : ℝ) +
              ((Finset.univ.filter fun cSeq : Fin T → KeySpace b ↦
                ¬ ∃ t : Fin T, (cSeq t i).val = b i - 1).card : ℝ) /
              (Fintype.card (Fin T → KeySpace b) : ℝ) = 1 := by
          rw [← add_div, hpartR, div_self htot_pos.ne']
        linarith
      rw [hmiss_prob]
      refine pow_le_pow_left₀ ?_ ?_ T
      · have hbi2 : (2 : ℝ) ≤ (b i : ℝ) := Nat.cast_le.mpr (hb2 i)
        have : 1 / (b i : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      · have hbi_pos : (0 : ℝ) < (b i : ℝ) := Nat.cast_pos.mpr (hbPos i)
        have hle_div : 1 / (bMax : ℝ) ≤ 1 / (b i : ℝ) :=
          one_div_le_one_div_of_le hbi_pos (Nat.cast_le.mpr (hbLe i))
        linarith
  have hfail_card :
      ((Finset.univ \ succSet).card : ℝ) ≤
        ∑ i : Fin L, ((badCoord i).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcompl_sub) Finset.card_biUnion_le
  have hsucc_compl : succSet.card + (Finset.univ \ succSet).card =
      Fintype.card (Fin T → KeySpace b) := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ succSet),
      Finset.card_univ]
  have hfail_prob :
      ((Finset.univ \ succSet).card : ℝ) / (Fintype.card (Fin T → KeySpace b) : ℝ) ≤
        (L : ℝ) * (1 - 1 / (bMax : ℝ)) ^ T := by
    calc
      ((Finset.univ \ succSet).card : ℝ) / (Fintype.card (Fin T → KeySpace b) : ℝ)
        ≤ (∑ i : Fin L, ((badCoord i).card : ℝ)) / (Fintype.card (Fin T → KeySpace b) : ℝ) :=
          div_le_div_of_nonneg_right hfail_card htot_pos.le
      _ = ∑ i : Fin L, ((badCoord i).card : ℝ) / (Fintype.card (Fin T → KeySpace b) : ℝ) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _i : Fin L, (1 - 1 / (bMax : ℝ)) ^ T :=
          Finset.sum_le_sum fun i _ ↦ hbad_bound i
      _ = (L : ℝ) * (1 - 1 / (bMax : ℝ)) ^ T := by simp
  rw [hsum_eq, inv_mul_eq_div]
  have hsuccR : (succSet.card : ℝ) =
      (Fintype.card (Fin T → KeySpace b) : ℝ) - ((Finset.univ \ succSet).card : ℝ) := by
    have : (succSet.card : ℝ) + ((Finset.univ \ succSet).card : ℝ) =
        (Fintype.card (Fin T → KeySpace b) : ℝ) := by exact_mod_cast hsucc_compl
    linarith
  rw [hsuccR, sub_div, div_self htot_pos.ne']
  linarith

/-- Whenever `bMax ≥ 3`, at every coordinate `i` with `b i = 2` all plaintext and ciphertext
digits are `< 2`, so `feasibleBases bMax` retains all `bMax - 1` choices at `i`; consequently
`|F_T| ≥ (bMax - 1) ^ #{i : b i = 2}` and the feasible-set baseline satisfies
`brpFeasibleBaseline bMax mSeq ≤ ((bMax - 2 + 1 / (bMax - 1)) / (bMax - 1)) ^ L`. -/
theorem brpFeasibleBaseline_le_exp_decay {L T bMax : ℕ} (hbMax : 3 ≤ bMax)
    (mSeq : Fin T → Fin L → Fin 2) :
    brpFeasibleBaseline bMax mSeq ≤
      (((bMax - 2 : ℝ) + ((bMax - 1 : ℕ) : ℝ)⁻¹) / ((bMax - 1 : ℕ) : ℝ)) ^ L := by
  classical
  have hbMax2 : 2 ≤ bMax := by omega
  have hneBS : (baseSpace L bMax).Nonempty := nonempty_baseSpace L hbMax2
  rw [brpFeasibleBaseline_def, brpUniformExpectation_def, dite_eq_left_of_eq_true (eq_true hneBS)]
  have hpointwise : ∀ b ∈ (baseSpace L bMax).attach,
      (have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
      have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
      let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
      (Fintype.card (Fin T → KeySpace b.1) : ℝ)⁻¹ *
        ∑ cSeq : Fin T → KeySpace b.1,
      ((feasibleBases bMax
          (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t)) cSeq)).card : ℝ)⁻¹) ≤
      ∏ i : Fin L, (if b.1 i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1) := by
    intro b _
    have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
    have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
    let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
    have hcard_cSeq_pos : (0 : ℝ) < (Fintype.card (Fin T → KeySpace b.1) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hterm_le : ∀ cSeq : Fin T → KeySpace b.1,
        ((feasibleBases bMax
            (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t)) cSeq)).card : ℝ)⁻¹ ≤
          ∏ i : Fin L, (if b.1 i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1) := by
      intro cSeq
      let pairs := toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t)) cSeq
      have hcard_ge :
          (∏ i : Fin L, (if b.1 i = 2 then bMax - 1 else 1)) ≤
            (feasibleBases bMax pairs).card := by
        rw [card_feasibleBases]
        refine Finset.prod_le_prod fun i _ ↦ ?_
        by_cases h2 : b.1 i = 2
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          have hsup_le1 :
              (Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i)) ≤ 1 := by
            refine Finset.sup_le fun t _ ↦ ?_
            simp only [pairs, toNatPairs_apply, binToKeySpace_val]
            have hm := (mSeq t i).isLt
            have hc := (cSeq t i).isLt
            omega
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          have hsup_lt :
              (Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i)) < b.1 i := by
            rw [Finset.sup_lt_iff (hbPos i)]
            intro t _
            simp only [pairs, toNatPairs_apply, binToKeySpace_val]
            exact max_lt (lt_of_lt_of_le (mSeq t i).isLt (hb2 i)) (cSeq t i).isLt
          have hleMax : b.1 i ≤ bMax := (mem_baseSpace_iff.mp b.2 i).2
          omega
      have hprod_pos : (0 : ℝ) < (∏ i : Fin L, (if b.1 i = 2 then bMax - 1 else 1) : ℕ) := by
        exact_mod_cast Finset.prod_pos fun i _ ↦ by split_ifs <;> omega
      calc
        ((feasibleBases bMax pairs).card : ℝ)⁻¹
          ≤ ((∏ i : Fin L, (if b.1 i = 2 then bMax - 1 else 1) : ℕ) : ℝ)⁻¹ :=
            inv_anti₀ hprod_pos (Nat.cast_le.mpr hcard_ge)
        _ = ∏ i : Fin L, (if b.1 i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1) := by
            rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
    calc
      (Fintype.card (Fin T → KeySpace b.1) : ℝ)⁻¹ *
          ∑ cSeq : Fin T → KeySpace b.1,
            ((feasibleBases bMax (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t)) cSeq)).card : ℝ)⁻¹
        ≤ (Fintype.card (Fin T → KeySpace b.1) : ℝ)⁻¹ *
            ∑ _cSeq : Fin T → KeySpace b.1,
              ∏ i : Fin L, (if b.1 i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun cSeq _ ↦ hterm_le cSeq)
            (inv_nonneg.mpr hcard_cSeq_pos.le)
      _ = ∏ i : Fin L, (if b.1 i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_cSeq_pos.ne', one_mul]
  have hsum_attach :
      (∑ b ∈ (baseSpace L bMax).attach,
        ∏ i : Fin L, (if b.1 i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1)) =
      (((bMax - 1 : ℕ) : ℝ)⁻¹ + (bMax - 2 : ℝ)) ^ L := by
    rw [Finset.sum_attach (baseSpace L bMax)
      (fun b : Fin L → ℕ ↦ ∏ i : Fin L, (if b i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1))]
    rw [baseSpace_def, ← Finset.prod_univ_sum (t := fun _ : Fin L ↦ Finset.Icc 2 bMax)
      (f := fun _ x ↦ if x = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1)]
    have hcoord : ∀ _i : Fin L,
        (∑ x ∈ Finset.Icc 2 bMax, (if x = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1)) =
          ((bMax - 1 : ℕ) : ℝ)⁻¹ + (bMax - 2 : ℝ) := by
      intro _
      have hmem2 : 2 ∈ Finset.Icc 2 bMax := Finset.mem_Icc.mpr ⟨le_rfl, hbMax2⟩
      rw [← Finset.add_sum_erase _ _ hmem2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1
      have herase_eq : ∀ x ∈ (Finset.Icc 2 bMax).erase 2,
          (if x = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else (1 : ℝ)) = 1 :=
        fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)
      rw [Finset.sum_congr rfl herase_eq, Finset.sum_const,
        Finset.card_erase_of_mem hmem2, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hcard_sub : bMax + 1 - 2 - 1 = bMax - 2 := by omega
      rw [hcard_sub, Nat.cast_sub (by omega : 2 ≤ bMax), Nat.cast_ofNat]
    rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hcardBS : ((baseSpace L bMax).card : ℝ) = ((bMax - 1 : ℕ) : ℝ) ^ L := by
    rw [card_baseSpace L bMax, Nat.cast_pow]
  calc
    ((baseSpace L bMax).card : ℝ)⁻¹ *
        ∑ b ∈ (baseSpace L bMax).attach, _
      ≤ ((baseSpace L bMax).card : ℝ)⁻¹ *
          ∑ b ∈ (baseSpace L bMax).attach,
            ∏ i : Fin L, (if b.1 i = 2 then (((bMax - 1 : ℕ) : ℝ))⁻¹ else 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpointwise)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (((bMax - 1 : ℕ) : ℝ) ^ L)⁻¹ * (((bMax - 1 : ℕ) : ℝ)⁻¹ + (bMax - 2 : ℝ)) ^ L := by
        rw [hcardBS, hsum_attach]
    _ = (((bMax - 2 : ℝ) + ((bMax - 1 : ℕ) : ℝ)⁻¹) / ((bMax - 1 : ℕ) : ℝ)) ^ L := by
        rw [← inv_pow, ← mul_pow]; congr 1; ring

/-- Explicit polynomial-sample `PolySampleBaseRecoveryAlg` packaging `maxDigitEstimator` on
`sampleCount L = bMax * (L + 1) ^ 2` known-plaintext pairs. -/
noncomputable def maxDigitPolyAlg (bMax : ℕ) : PolySampleBaseRecoveryAlg where
  sampleCount L := bMax * (L + 1) ^ 2
  run _L pairs := PMF.pure (maxDigitEstimator pairs)
  polySamples := ⟨bMax, 2, fun _ ↦ le_rfl⟩

/-- **Affirmative resolution of `op:brp-hardness` for unrestricted polynomial `T(L)` and fixed
`bMax ≥ 3`**: `maxDigitPolyAlg bMax` uses `T(L) = bMax * (L + 1) ^ 2` pairs (performing `O(L * T)`
operations via `maxDigitEstimator`) and recovers `B` with probability `≥ 1 - (L + 1)⁻¹` on
all-zero plaintexts, while `brpFeasibleBaseline` is at most
`((bMax - 2 + 1 / (bMax - 1)) / (bMax - 1)) ^ L → 0`; hence `¬ BRPSampleHardness bMax`. -/
theorem not_brpSampleHardness_of_ge_three {bMax : ℕ} (hbMax : 3 ≤ bMax) :
    ¬ BRPSampleHardness bMax := by
  intro hHard
  have hbMax2 : 2 ≤ bMax := by omega
  let mZero : ∀ L : ℕ, Fin ((maxDigitPolyAlg bMax).sampleCount L) → Fin L → Fin 2 :=
    fun _ _ _ ↦ 0
  obtain ⟨L₀, hL₀⟩ := hHard (maxDigitPolyAlg bMax) mZero 1
  let r : ℝ := (((bMax - 2 : ℝ) + ((bMax - 1 : ℕ) : ℝ)⁻¹) / ((bMax - 1 : ℕ) : ℝ))
  have hbMax1_pos : (0 : ℝ) < ((bMax - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_nonneg : 0 ≤ r := by
    have : 0 ≤ (bMax - 2 : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ bMax))
    positivity
  have hr_lt_one : r < 1 := by
    rw [div_lt_one hbMax1_pos]
    have h2 : (2 : ℝ) ≤ ((bMax - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ bMax - 1)
    have hinv_lt : ((bMax - 1 : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hcast : ((bMax - 1 : ℕ) : ℝ) = (bMax : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ bMax), Nat.cast_one]
    linarith
  have hlim_r : Tendsto (fun L : ℕ ↦ r ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  have hexp_bound : ∀ L : ℕ,
      (L : ℝ) * (1 - 1 / (bMax : ℝ)) ^ (bMax * (L + 1) ^ 2) ≤ ((L + 1 : ℝ))⁻¹ := by
    intro L
    have hbMax_ge3 : (3 : ℝ) ≤ (bMax : ℝ) := Nat.cast_le.mpr hbMax
    have hbMax_pos : (0 : ℝ) < (bMax : ℝ) := by linarith
    have hbase_nonneg : 0 ≤ 1 - 1 / (bMax : ℝ) := by
      have : 1 / (bMax : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hbMax_pos.le
      linarith
    have hle_exp : 1 - 1 / (bMax : ℝ) ≤ Real.exp (-(1 / (bMax : ℝ))) := by
      have hexp0 := Real.add_one_le_exp (-(1 / (bMax : ℝ)))
      linarith
    have hpow_le : (1 - 1 / (bMax : ℝ)) ^ (bMax * (L + 1) ^ 2) ≤
        Real.exp (-((L + 1 : ℝ) ^ 2)) := by
      calc
        (1 - 1 / (bMax : ℝ)) ^ (bMax * (L + 1) ^ 2)
          ≤ (Real.exp (-(1 / (bMax : ℝ)))) ^ (bMax * (L + 1) ^ 2) :=
            pow_le_pow_left₀ hbase_nonneg hle_exp _
        _ = Real.exp ((bMax * (L + 1) ^ 2 : ℕ) * (-(1 / (bMax : ℝ)))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((L + 1 : ℝ) ^ 2)) := by
            congr 1; push_cast; field_simp [hbMax_pos.ne']
    have hexp_inv : Real.exp (-((L + 1 : ℝ) ^ 2)) ≤ ((L + 1 : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      have hexp1 := Real.add_one_le_exp ((L + 1 : ℝ) ^ 2)
      linarith
    calc
      (L : ℝ) * (1 - 1 / (bMax : ℝ)) ^ (bMax * (L + 1) ^ 2)
        ≤ (L : ℝ) * ((L + 1 : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (le_trans hpow_le hexp_inv) (Nat.cast_nonneg L)
      _ ≤ (L + 1 : ℝ) * ((L + 1 : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((L + 1 : ℝ))⁻¹ := by
          have hpos : (L + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hlim_r) (1 / 4) (by norm_num)
  let L := max (max L₀ L₁) 4
  have hge0 : L₀ ≤ L := le_trans (le_max_left L₀ L₁) (le_max_left _ 4)
  have hge1 : L₁ ≤ L := le_trans (le_max_right L₀ L₁) (le_max_left _ 4)
  have hge4 : 4 ≤ L := le_max_right _ 4
  have hrL : r ^ L < 1 / 4 := by
    have hd := hL₁ L hge1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nonneg L)] at hd
    exact hd
  have hneBS : (baseSpace L bMax).Nonempty := nonempty_baseSpace L hbMax2
  have hsucc_ge :
      1 - ((L + 1 : ℝ))⁻¹ ≤ brpSuccessProb bMax (mZero L) ((maxDigitPolyAlg bMax).run L) := by
    rw [brpSuccessProb_def, brpUniformExpectation_def, dite_eq_left_of_eq_true (eq_true hneBS)]
    have hpt : ∀ b ∈ (baseSpace L bMax).attach,
        1 - ((L + 1 : ℝ))⁻¹ ≤
          (have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
          have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
          let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
          (Fintype.card (Fin ((maxDigitPolyAlg bMax).sampleCount L) → KeySpace b.1) : ℝ)⁻¹ *
            ∑ cSeq,
              (((maxDigitPolyAlg bMax).run L
                (toNatPairs (fun t ↦ binToKeySpace hb2 (mZero L t)) cSeq)) b.1).toReal) := by
      intro b _
      have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
      have hest := maxDigitEstimator_prob_ge hbMax2 b.2 (fun t ↦ binToKeySpace hb2 (mZero L t))
      have hexp := hexp_bound L
      dsimp [maxDigitPolyAlg] at hest ⊢
      linarith
    have hcard_pos : (0 : ℝ) < ((baseSpace L bMax).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos hneBS)
    calc
      1 - ((L + 1 : ℝ))⁻¹
        = ((baseSpace L bMax).card : ℝ)⁻¹ *
            ∑ _b ∈ (baseSpace L bMax).attach, (1 - ((L + 1 : ℝ))⁻¹) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hcard_pos.ne', one_mul]
      _ ≤ ((baseSpace L bMax).card : ℝ)⁻¹ * ∑ b ∈ (baseSpace L bMax).attach, _ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr hcard_pos.le)
  have hbase_le : brpFeasibleBaseline bMax (mZero L) ≤ r ^ L :=
    brpFeasibleBaseline_le_exp_decay hbMax (mZero L)
  have hhardL := hL₀ L hge0
  have hinv5 : ((L + 1 : ℝ))⁻¹ ≤ 1 / 5 := by
    have : (5 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : 5 ≤ L + 1)
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) this
  rw [pow_one] at hhardL
  linarith

/-! ### Exact Information-Theoretic Upper Bound on `brpSuccessProb` at Constant `T` -/

/-- Exact Bayes optimality bound for `brpSuccessProb`: for any base-independent plaintext sequence
`mSeq : Fin T → Fin L → Fin 2`, any `bMax ≥ 2`, and **any** (even computationally unbounded)
randomized algorithm `alg`, `brpSuccessProb bMax mSeq alg` is bounded above by the MAP sum over
observable ciphertext sequences `cNat ∈ {0, ..., bMax - 1}^{T × L}`:
`((bMax - 1)^L)⁻¹ * ∑ cNat, (radixProd (maxDigitEstimator (mSeq, cNat)))⁻¹ ^ T`. -/
theorem brpSuccessProb_le_bayes_sum {L T bMax : ℕ} (hbMax : 2 ≤ bMax)
    (mSeq : Fin T → Fin L → Fin 2)
    (alg : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → PMF (Fin L → ℕ)) :
    let ambientC : Finset (Fin T → Fin L → ℕ) :=
      Fintype.piFinset fun _ : Fin T ↦ Fintype.piFinset fun _ : Fin L ↦ Finset.range bMax
    let mkPairs (cNat : Fin T → Fin L → ℕ) : Fin T → (Fin L → ℕ) × (Fin L → ℕ) :=
      fun t ↦ (fun i ↦ (mSeq t i).val, cNat t)
    brpSuccessProb bMax mSeq alg ≤
      ((baseSpace L bMax).card : ℝ)⁻¹ *
        ∑ cNat ∈ ambientC,
          (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ := by
  classical
  intro ambientC mkPairs
  have hneBS : (baseSpace L bMax).Nonempty := nonempty_baseSpace L hbMax
  rw [brpSuccessProb_def, brpUniformExpectation_def, dite_eq_left_of_eq_true (eq_true hneBS)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hinner_eq : ∀ b ∈ (baseSpace L bMax).attach,
      (have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
      have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
      let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
      (Fintype.card (Fin T → KeySpace b.1) : ℝ)⁻¹ *
        ∑ cSeq : Fin T → KeySpace b.1,
          (alg (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t)) cSeq) b.1).toReal) =
      ∑ cNat ∈ ambientC,
        if ∀ (t : Fin T) (i : Fin L), cNat t i < b.1 i then
          (((radixProd b.1 : ℕ) : ℝ) ^ T)⁻¹ * (alg (mkPairs cNat) b.1).toReal
        else 0 := by
    intro b _
    have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
    have hbLe : ∀ i, b.1 i ≤ bMax := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).2
    have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
    let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
    have hcard_eq : (Fintype.card (Fin T → KeySpace b.1) : ℝ) = ((radixProd b.1 : ℕ) : ℝ) ^ T := by
      rw [Fintype.card_fun, Fintype.card_fin, card_keySpace, Nat.cast_pow]
    rw [hcard_eq, Finset.mul_sum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij
      (fun (cNat : Fin T → Fin L → ℕ) hcNat ↦
        (fun t i ↦ ⟨cNat t i, (Finset.mem_filter.mp hcNat).2 t i⟩ : Fin T → KeySpace b.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ _ c₂ _ h ↦ funext fun t ↦ funext fun i ↦ by
        simpa using congrArg Fin.val (congrFun (congrFun h t) i))
      (fun cSeq _ ↦ ⟨fun t i ↦ (cSeq t i).val, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun t ↦ Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_range.mpr (lt_of_lt_of_le (cSeq t i).isLt (hbLe i)),
          fun t i ↦ (cSeq t i).isLt⟩,
        funext fun t ↦ funext fun i ↦ Fin.ext rfl⟩)
      (fun cNat hcNat ↦ by
        have hpairs : toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t))
            (fun t i ↦ (⟨cNat t i, (Finset.mem_filter.mp hcNat).2 t i⟩ : Fin (b.1 i))) =
            mkPairs cNat := by
          ext t i <;> simp [toNatPairs_apply, mkPairs, binToKeySpace_val]
        rw [hpairs])
  rw [Finset.sum_congr rfl hinner_eq, Finset.sum_comm]
  refine Finset.sum_le_sum fun cNat _ ↦ ?_
  rw [Finset.sum_attach (baseSpace L bMax)
    (fun b : Fin L → ℕ ↦
      if ∀ (t : Fin T) (i : Fin L), cNat t i < b i then
        (((radixProd b : ℕ) : ℝ) ^ T)⁻¹ * (alg (mkPairs cNat) b).toReal
      else 0)]
  have hterm_le : ∀ b ∈ baseSpace L bMax,
      (if ∀ (t : Fin T) (i : Fin L), cNat t i < b i then
        (((radixProd b : ℕ) : ℝ) ^ T)⁻¹ * (alg (mkPairs cNat) b).toReal
      else 0) ≤
      (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ *
        (alg (mkPairs cNat) b).toReal := by
    intro b hbBS
    split_ifs with hlt
    · refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have hbFeas : b ∈ feasibleBases bMax (mkPairs cNat) := by
        refine mem_feasibleBases_iff.mpr ⟨mem_baseSpace_iff.mp hbBS, fun t i ↦ ?_⟩
        have hb2 : 2 ≤ b i := (mem_baseSpace_iff.mp hbBS i).1
        exact max_lt (lt_of_lt_of_le (mSeq t i).isLt hb2) (hlt t i)
      have hprod_le : radixProd (maxDigitEstimator (mkPairs cNat)) ≤ radixProd b := by
        rw [radixProd_def, radixProd_def]
        exact Finset.prod_le_prod fun i _ ↦ maxDigitEstimator_le_of_mem hbFeas i
      have hpos_est : (0 : ℝ) < ((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T := by
        have hest_pos : ∀ i : Fin L, 0 < maxDigitEstimator (mkPairs cNat) i :=
          fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (le_max_left 2 _)
        exact pow_pos (Nat.cast_pos.mpr (radixProd_pos hest_pos)) T
      exact inv_anti₀ hpos_est (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hprod_le) T)
    · exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hsum_alg_le1 : ∑ b ∈ baseSpace L bMax, (alg (mkPairs cNat) b).toReal ≤ 1 := by
    have hsum_enn : ∑ b ∈ baseSpace L bMax, alg (mkPairs cNat) b ≤ 1 :=
      le_trans (sum_le_tsum (baseSpace L bMax)) (le_of_eq (alg (mkPairs cNat)).tsum_coe)
    have hne_top : ∀ b ∈ baseSpace L bMax, alg (mkPairs cNat) b ≠ ∞ :=
      fun b _ ↦ PMF.apply_ne_top _ b
    rw [← ENNReal.toReal_sum hne_top]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hsum_enn
  calc
    ∑ b ∈ baseSpace L bMax, _
      ≤ ∑ b ∈ baseSpace L bMax,
          (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ *
            (alg (mkPairs cNat) b).toReal := Finset.sum_le_sum hterm_le
    _ = (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ *
          ∑ b ∈ baseSpace L bMax, (alg (mkPairs cNat) b).toReal := (Finset.mul_sum _ _ _).symm
    _ ≤ (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hsum_alg_le1 (by positivity)
    _ = (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ := mul_one _

/-- Exact coordinatewise factorization of the MAP upper bound: for every `bMax ≥ 3` and every
sample count `T : ℕ`, **every** randomized algorithm `alg` on **any** base-independent plaintext
sequence `mSeq : Fin T → Fin L → Fin 2` has average recovery probability bounded by
`brpSuccessProb bMax mSeq alg ≤ (1 - ((bMax - 2) / (bMax - 1)) * (2 / 3) ^ T) ^ L`
(matching `(2 / 3) ^ L` at `bMax = 3, T = 1`). -/
theorem brpSuccessProb_le_const_schedule {L T bMax : ℕ} (hbMax : 3 ≤ bMax)
    (mSeq : Fin T → Fin L → Fin 2)
    (alg : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → PMF (Fin L → ℕ)) :
    brpSuccessProb bMax mSeq alg ≤
      (1 - (((bMax - 2 : ℕ) : ℝ) / ((bMax - 1 : ℕ) : ℝ)) * ((2 : ℝ) / 3) ^ T) ^ L := by
  classical
  have hbMax2 : 2 ≤ bMax := by omega
  have hbayes := brpSuccessProb_le_bayes_sum hbMax2 mSeq alg
  let ambientC : Finset (Fin T → Fin L → ℕ) :=
    Fintype.piFinset fun _ : Fin T ↦ Fintype.piFinset fun _ : Fin L ↦ Finset.range bMax
  let mkPairs (cNat : Fin T → Fin L → ℕ) : Fin T → (Fin L → ℕ) × (Fin L → ℕ) :=
    fun t ↦ (fun i ↦ (mSeq t i).val, cNat t)
  have hest_coord : ∀ (cNat : Fin T → Fin L → ℕ) (i : Fin L),
      maxDigitEstimator (mkPairs cNat) i =
        max 2 (1 + Finset.univ.sup fun t : Fin T ↦ cNat t i) := by
    intro cNat i
    rw [maxDigitEstimator_apply]
    apply le_antisymm
    · refine max_le (le_max_left 2 _) ?_
      by_cases hle1 :
          (Finset.univ.sup fun t : Fin T ↦ max ((mkPairs cNat t).1 i) ((mkPairs cNat t).2 i)) ≤ 1
      · exact le_trans (by omega) (le_max_left 2 _)
      · push Not at hle1
        have hT : 0 < T := by
          cases T with
          | zero => simp at hle1
          | succ _ => exact Nat.succ_pos _
        let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
        obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin T)))
          Finset.univ_nonempty (fun t : Fin T ↦ max ((mkPairs cNat t).1 i) ((mkPairs cNat t).2 i))
        rw [Finset.sup'_eq_sup] at ht₀
        have hm_lt2 : (mSeq t₀ i).val < 2 := (mSeq t₀ i).isLt
        have hmax_gt1 : 1 < max (mSeq t₀ i).val (cNat t₀ i) := by
          simpa [mkPairs, ht₀] using hle1
        have hc_ge2 : 2 ≤ cNat t₀ i := by omega
        have hle_sup : cNat t₀ i ≤ Finset.univ.sup fun t : Fin T ↦ cNat t i :=
          Finset.le_sup (f := fun t : Fin T ↦ cNat t i) (Finset.mem_univ t₀)
        have hsup_eq_c : Finset.univ.sup (fun t : Fin T ↦
            max ((mkPairs cNat t).1 i) ((mkPairs cNat t).2 i)) = cNat t₀ i := by
          rw [ht₀]; dsimp [mkPairs]; omega
        rw [hsup_eq_c]
        exact le_trans (Nat.add_le_add_left hle_sup 1) (le_max_right 2 _)
    · refine max_le (le_max_left 2 _) ?_
      have hsup_mono : (Finset.univ.sup fun t : Fin T ↦ cNat t i) ≤
          Finset.univ.sup fun t : Fin T ↦ max ((mkPairs cNat t).1 i) ((mkPairs cNat t).2 i) :=
        Finset.sup_mono_fun fun t _ ↦ le_max_right _ _
      exact le_trans (Nat.add_le_add_left hsup_mono 1) (le_max_right 2 _)
  let colSpace : Finset (Fin T → ℕ) := Fintype.piFinset fun _ : Fin T ↦ Finset.range bMax
  have hsum_factor :
      (∑ cNat ∈ ambientC,
        (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹) =
      (∑ col ∈ colSpace,
        (((max 2 (1 + Finset.univ.sup col) : ℕ) : ℝ) ^ T)⁻¹) ^ L := by
    have hterm_prod : ∀ cNat : Fin T → Fin L → ℕ,
        (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ =
          ∏ i : Fin L, (((max 2 (1 + Finset.univ.sup fun t ↦ cNat t i) : ℕ) : ℝ) ^ T)⁻¹ := by
      intro cNat
      rw [radixProd_def, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hest_coord cNat i]
    simp_rw [hterm_prod]
    have hbij :
        (∑ cNat ∈ ambientC,
          ∏ i : Fin L, (((max 2 (1 + Finset.univ.sup fun t ↦ cNat t i) : ℕ) : ℝ) ^ T)⁻¹) =
        ∑ cols ∈ (Fintype.piFinset fun _ : Fin L ↦ colSpace),
          ∏ i : Fin L, (((max 2 (1 + Finset.univ.sup (cols i)) : ℕ) : ℝ) ^ T)⁻¹ := by
      refine Finset.sum_bij (fun cNat _ i t ↦ cNat t i)
        (fun cNat hcNat ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mpr fun t ↦
          Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hcNat t) i)
        (fun c₁ _ c₂ _ h ↦ funext fun t ↦ funext fun i ↦ congrFun (congrFun h i) t)
        (fun cols hcols ↦ ⟨fun t i ↦ cols i t,
          Fintype.mem_piFinset.mpr fun t ↦ Fintype.mem_piFinset.mpr fun i ↦
            Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hcols i) t, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.prod_univ_sum (t := fun _ : Fin L ↦ colSpace)
      (f := fun _ col ↦ (((max 2 (1 + Finset.univ.sup col) : ℕ) : ℝ) ^ T)⁻¹),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcol_bound :
      (∑ col ∈ colSpace, (((max 2 (1 + Finset.univ.sup col) : ℕ) : ℝ) ^ T)⁻¹) ≤
        ((bMax - 1 : ℕ) : ℝ) - ((bMax - 2 : ℕ) : ℝ) * ((2 : ℝ) / 3) ^ T := by
    let est1 (col : Fin T → ℕ) : ℕ := max 2 (1 + Finset.univ.sup col)
    have hest_mem : ∀ col ∈ colSpace, est1 col ∈ Finset.Icc 2 bMax := by
      intro col hcol
      refine Finset.mem_Icc.mpr ⟨le_max_left 2 _, max_le hbMax2 ?_⟩
      have hsup_lt : Finset.univ.sup col < bMax := by
        rw [Finset.sup_lt_iff (by omega : 0 < bMax)]
        intro t _
        exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hcol t)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hest_mem]
    have hmem2 : 2 ∈ Finset.Icc 2 bMax := Finset.mem_Icc.mpr ⟨le_rfl, hbMax2⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hfiber2 :
        (∑ col ∈ colSpace.filter (fun col ↦ est1 col = 2),
          (((est1 col : ℕ) : ℝ) ^ T)⁻¹) ≤ 1 := by
      have hsub2 : colSpace.filter (fun col ↦ est1 col = 2) ⊆
          Fintype.piFinset fun _ : Fin T ↦ Finset.range 2 := by
        intro col hcol
        obtain ⟨_, heq2⟩ := Finset.mem_filter.mp hcol
        refine Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr ?_
        have hle : col t ≤ Finset.univ.sup col := Finset.le_sup (Finset.mem_univ t)
        have : 1 + Finset.univ.sup col ≤ 2 := le_trans (le_max_right 2 _) (le_of_eq heq2)
        omega
      have hcard_le : (colSpace.filter (fun col ↦ est1 col = 2)).card ≤ 2 ^ T := by
        calc
          (colSpace.filter (fun col ↦ est1 col = 2)).card
            ≤ (Fintype.piFinset fun _ : Fin T ↦ Finset.range 2).card :=
              Finset.card_le_card hsub2
          _ = 2 ^ T := by rw [Fintype.card_piFinset_const, Finset.card_range]
      have hcongr2 : ∀ col ∈ colSpace.filter (fun col ↦ est1 col = 2),
          (((est1 col : ℕ) : ℝ) ^ T)⁻¹ = ((2 : ℝ) ^ T)⁻¹ := by
        intro col hcol; rw [(Finset.mem_filter.mp hcol).2, Nat.cast_ofNat]
      rw [Finset.sum_congr rfl hcongr2, Finset.sum_const, nsmul_eq_mul]
      calc
        ((colSpace.filter (fun col ↦ est1 col = 2)).card : ℝ) * ((2 : ℝ) ^ T)⁻¹
          ≤ ((2 ^ T : ℕ) : ℝ) * ((2 : ℝ) ^ T)⁻¹ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
        _ = 1 := by rw [Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
    have hfiber_gt2 : ∀ d ∈ (Finset.Icc 2 bMax).erase 2,
        (∑ col ∈ colSpace.filter (fun col ↦ est1 col = d),
          (((est1 col : ℕ) : ℝ) ^ T)⁻¹) ≤ 1 - ((2 : ℝ) / 3) ^ T := by
      intro d hd
      have hd_ne2 : d ≠ 2 := Finset.ne_of_mem_erase hd
      obtain ⟨hd_ge2, _⟩ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hd)
      have hd_ge3 : 3 ≤ d := by omega
      let boxD : Finset (Fin T → ℕ) := Fintype.piFinset fun _ : Fin T ↦ Finset.range d
      let boxDm1 : Finset (Fin T → ℕ) := Fintype.piFinset fun _ : Fin T ↦ Finset.range (d - 1)
      have hbox_sub : boxDm1 ⊆ boxD := fun col hcol ↦
        Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp (Fintype.mem_piFinset.mp hcol t)) (by omega))
      have hfilt_sub : colSpace.filter (fun col ↦ est1 col = d) ⊆ boxD \ boxDm1 := by
        intro col hcol
        obtain ⟨_, heqd⟩ := Finset.mem_filter.mp hcol
        have hsup_eq : 1 + Finset.univ.sup col = d := by dsimp [est1] at heqd; omega
        refine Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mpr fun t ↦ Finset.mem_range.mpr ?_, ?_⟩
        · have hle : col t ≤ Finset.univ.sup col := Finset.le_sup (Finset.mem_univ t)
          omega
        · intro hmem_m1
          have hsup_le : Finset.univ.sup col ≤ d - 2 := Finset.sup_le fun t _ ↦ by
            have hlt := Finset.mem_range.mp (Fintype.mem_piFinset.mp hmem_m1 t); omega
          omega
      have hcard_le :
          (colSpace.filter (fun col ↦ est1 col = d)).card ≤ d ^ T - (d - 1) ^ T := by
        calc
          (colSpace.filter (fun col ↦ est1 col = d)).card ≤ (boxD \ boxDm1).card :=
            Finset.card_le_card hfilt_sub
          _ = boxD.card - boxDm1.card := Finset.card_sdiff_of_subset hbox_sub
          _ = d ^ T - (d - 1) ^ T := by simp [boxD, boxDm1]
      have hcongr_d : ∀ col ∈ colSpace.filter (fun col ↦ est1 col = d),
          (((est1 col : ℕ) : ℝ) ^ T)⁻¹ = ((d : ℝ) ^ T)⁻¹ := by
        intro col hcol; rw [(Finset.mem_filter.mp hcol).2]
      rw [Finset.sum_congr rfl hcongr_d, Finset.sum_const, nsmul_eq_mul]
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow_le : (d - 1) ^ T ≤ d ^ T := Nat.pow_le_pow_left (by omega) T
      have hdiv_d : (((d ^ T - (d - 1) ^ T : ℕ) : ℝ)) * ((d : ℝ) ^ T)⁻¹ =
          1 - (1 - 1 / (d : ℝ)) ^ T := by
        rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_mul,
          mul_inv_cancel₀ (pow_ne_zero T hd_pos.ne'), ← div_eq_mul_inv, ← div_pow,
          sub_div, div_self hd_pos.ne']
      have hmono_pow : ((2 : ℝ) / 3) ^ T ≤ (1 - 1 / (d : ℝ)) ^ T := by
        refine pow_le_pow_left₀ (by norm_num) ?_ T
        have hd_ge3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge3
        have hinv_le : 1 / (d : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hd_ge3R
        linarith
      calc
        ((colSpace.filter (fun col ↦ est1 col = d)).card : ℝ) * ((d : ℝ) ^ T)⁻¹
          ≤ (((d ^ T - (d - 1) ^ T : ℕ) : ℝ)) * ((d : ℝ) ^ T)⁻¹ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
        _ = 1 - (1 - 1 / (d : ℝ)) ^ T := hdiv_d
        _ ≤ 1 - ((2 : ℝ) / 3) ^ T := by linarith
    have hcard_erase : ((Finset.Icc 2 bMax).erase 2).card = bMax - 2 := by
      rw [Finset.card_erase_of_mem hmem2, Nat.card_Icc]; omega
    have herase_sum :
        (∑ d ∈ (Finset.Icc 2 bMax).erase 2,
          ∑ col ∈ colSpace.filter (fun col ↦ est1 col = d),
            (((est1 col : ℕ) : ℝ) ^ T)⁻¹) ≤
          ((bMax - 2 : ℕ) : ℝ) * (1 - ((2 : ℝ) / 3) ^ T) := by
      calc
        ∑ d ∈ (Finset.Icc 2 bMax).erase 2, _
          ≤ ∑ _d ∈ (Finset.Icc 2 bMax).erase 2, (1 - ((2 : ℝ) / 3) ^ T) :=
            Finset.sum_le_sum hfiber_gt2
        _ = ((bMax - 2 : ℕ) : ℝ) * (1 - ((2 : ℝ) / 3) ^ T) := by
            rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
    have hcast_eq :
        1 + ((bMax - 2 : ℕ) : ℝ) * (1 - ((2 : ℝ) / 3) ^ T) =
          ((bMax - 1 : ℕ) : ℝ) - ((bMax - 2 : ℕ) : ℝ) * ((2 : ℝ) / 3) ^ T := by
      have h12 : ((bMax - 1 : ℕ) : ℝ) = ((bMax - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : bMax - 1 = bMax - 2 + 1)
      linarith
    linarith
  have hcol_nonneg :
      0 ≤ ∑ col ∈ colSpace, (((max 2 (1 + Finset.univ.sup col) : ℕ) : ℝ) ^ T)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcardBS : ((baseSpace L bMax).card : ℝ) = ((bMax - 1 : ℕ) : ℝ) ^ L := by
    rw [card_baseSpace L bMax, Nat.cast_pow]
  have hbMax1_pos : (0 : ℝ) < ((bMax - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    brpSuccessProb bMax mSeq alg
      ≤ ((baseSpace L bMax).card : ℝ)⁻¹ *
          ∑ cNat ∈ ambientC,
            (((radixProd (maxDigitEstimator (mkPairs cNat)) : ℕ) : ℝ) ^ T)⁻¹ := hbayes
    _ = (((bMax - 1 : ℕ) : ℝ) ^ L)⁻¹ *
          (∑ col ∈ colSpace, (((max 2 (1 + Finset.univ.sup col) : ℕ) : ℝ) ^ T)⁻¹) ^ L := by
          rw [hcardBS, hsum_factor]
    _ ≤ (((bMax - 1 : ℕ) : ℝ) ^ L)⁻¹ *
          (((bMax - 1 : ℕ) : ℝ) - ((bMax - 2 : ℕ) : ℝ) * ((2 : ℝ) / 3) ^ T) ^ L :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcol_nonneg hcol_bound L) (by positivity)
    _ = (1 - (((bMax - 2 : ℕ) : ℝ) / ((bMax - 1 : ℕ) : ℝ)) * ((2 : ℝ) / 3) ^ T) ^ L := by
          rw [← inv_pow, ← mul_pow]
          congr 1
          have hne : ((bMax - 1 : ℕ) : ℝ) ≠ 0 := hbMax1_pos.ne'
          field_simp [hne]

/-- Baseline nonnegativity: `0 ≤ brpFeasibleBaseline bMax mSeq` for any `bMax`, `mSeq`. -/
theorem brpFeasibleBaseline_nonneg {L T bMax : ℕ} (mSeq : Fin T → Fin L → Fin 2) :
    0 ≤ brpFeasibleBaseline bMax mSeq := by
  rw [brpFeasibleBaseline_def, brpUniformExpectation_def]
  split_ifs with hne
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Singleton `bMax = 2` satisfies `BRPSampleHardness 2` unconditionally. -/
theorem brpSampleHardness_two : BRPSampleHardness 2 := by
  intro alg mSeq k
  refine ⟨0, fun L _ ↦ ?_⟩
  have hneBS : (baseSpace L 2).Nonempty := nonempty_baseSpace L (by decide)
  have hbase_eq_singleton : baseSpace L 2 = {fun _ ↦ 2} := by
    ext b
    simp only [mem_baseSpace_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ le_antisymm (h i).2 (h i).1,
      fun h ↦ by subst h; exact fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hsucc_le : brpSuccessProb 2 (mSeq L) (alg.run L) ≤ 1 := by
    rw [brpSuccessProb_def, brpUniformExpectation_def, dite_eq_left_of_eq_true (eq_true hneBS)]
    have hcardBS : ((baseSpace L 2).card : ℝ) = 1 := by simp [hbase_eq_singleton]
    rw [hcardBS, inv_one, one_mul]
    have hpt : ∀ b ∈ (baseSpace L 2).attach,
        (have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
        have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
        let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
        (Fintype.card (Fin (alg.sampleCount L) → KeySpace b.1) : ℝ)⁻¹ *
          ∑ cSeq,
            ((alg.run L (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)) b.1).toReal) ≤
          1 := by
      intro b _
      have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
      have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
      let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
      have hpos : (0 : ℝ) < (Fintype.card (Fin (alg.sampleCount L) → KeySpace b.1) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hprob_le : ∀ cSeq,
          ((alg.run L (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)) b.1).toReal ≤ 1 :=
        fun cSeq ↦ ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
      calc
        (Fintype.card (Fin (alg.sampleCount L) → KeySpace b.1) : ℝ)⁻¹ *
            ∑ cSeq,
              ((alg.run L (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)) b.1).toReal
          ≤ (Fintype.card (Fin (alg.sampleCount L) → KeySpace b.1) : ℝ)⁻¹ *
              ∑ _cSeq : Fin (alg.sampleCount L) → KeySpace b.1, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun cSeq _ ↦ hprob_le cSeq)
              (inv_nonneg.mpr hpos.le)
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hpos.ne']
    calc
      ∑ b ∈ (baseSpace L 2).attach, _ ≤ ∑ _b ∈ (baseSpace L 2).attach, (1 : ℝ) :=
        Finset.sum_le_sum hpt
      _ = 1 := by simp [hbase_eq_singleton]
  have hbase_eq_one : brpFeasibleBaseline 2 (mSeq L) = 1 := by
    rw [brpFeasibleBaseline_def, brpUniformExpectation_def, dite_eq_left_of_eq_true (eq_true hneBS)]
    have hcardBS : ((baseSpace L 2).card : ℝ) = 1 := by simp [hbase_eq_singleton]
    rw [hcardBS, inv_one, one_mul]
    have hpt : ∀ b ∈ (baseSpace L 2).attach,
        (have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
        have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
        let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
        (Fintype.card (Fin (alg.sampleCount L) → KeySpace b.1) : ℝ)⁻¹ *
          ∑ cSeq,
            ((feasibleBases 2 (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)).card :
              ℝ)⁻¹) = 1 := by
      intro b _
      have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
      have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
      let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
      have hpos : (0 : ℝ) < (Fintype.card (Fin (alg.sampleCount L) → KeySpace b.1) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hF1 : ∀ cSeq,
          (feasibleBases 2 (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)).card = 1 := by
        intro cSeq
        have hsub :
            feasibleBases 2 (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq) ⊆
              baseSpace L 2 := fun b' hb' ↦ mem_baseSpace_iff.mpr (mem_feasibleBases_iff.mp hb').1
        have hle1 :
            (feasibleBases 2 (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)).card ≤
              1 := by
          calc
            (feasibleBases 2 (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)).card
              ≤ (baseSpace L 2).card := Finset.card_le_card hsub
            _ = 1 := by simp [hbase_eq_singleton]
        have hge1 :
            1 ≤ (feasibleBases 2 (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq L t)) cSeq)).card :=
          Finset.card_pos.mpr ⟨b.1, mem_feasibleBases_toNatPairs b.2 _ _⟩
        omega
      simp_rw [hF1, Nat.cast_one, inv_one]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne']
    rw [Finset.sum_congr rfl hpt]
    simp [hbase_eq_singleton]
  have hpos_inv : (0 : ℝ) ≤ ((L + 1 : ℝ) ^ k)⁻¹ := by positivity
  linarith

/-- **Unconditional constant-schedule BRP hardness** (`BRPHardnessAtSchedule bMax (fun _ ↦ T₀)`):
for **every** `bMax ≥ 2` and **every** constant known-plaintext sample budget `T₀ : ℕ`
(including `T₀ = 1` and every `T₀ ≥ 1` matching `def:brp`, `thm:query-lower-bound`, and
`rem:two-secrets`), **every** randomized algorithm (even computationally unbounded) has BRP
success probability exponentially decaying in `L`, proving `BRPHardnessAtSchedule bMax (fun _ ↦ T₀)`
unconditionally. -/
theorem brpHardnessAtSchedule_const {bMax : ℕ} (hbMax : 2 ≤ bMax) (T₀ : ℕ) :
    BRPHardnessAtSchedule bMax (fun _ ↦ T₀) := by
  by_cases hb2 : bMax = 2
  · subst hb2
    exact brpSampleHardness_two.atSchedule (fun _ ↦ T₀) ⟨T₀, 0, fun _ ↦ by simp⟩
  · have hbMax3 : 3 ≤ bMax := by omega
    intro run mSeq k
    let q : ℝ := 1 - (((bMax - 2 : ℕ) : ℝ) / ((bMax - 1 : ℕ) : ℝ)) * ((2 : ℝ) / 3) ^ T₀
    have hbMax1_pos : (0 : ℝ) < ((bMax - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbMax2_pos : (0 : ℝ) < ((bMax - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac_pos : 0 < ((bMax - 2 : ℕ) : ℝ) / ((bMax - 1 : ℕ) : ℝ) :=
      div_pos hbMax2_pos hbMax1_pos
    have hfrac_lt1 : ((bMax - 2 : ℕ) : ℝ) / ((bMax - 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one hbMax1_pos]; exact_mod_cast (by omega : bMax - 2 < bMax - 1)
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) / 3) ^ T₀ := by positivity
    have hpow_le1 : ((2 : ℝ) / 3) ^ T₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq_pos : 0 < q := by
      have hmul_lt1 : (((bMax - 2 : ℕ) : ℝ) / ((bMax - 1 : ℕ) : ℝ)) * ((2 : ℝ) / 3) ^ T₀ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right hfrac_pos.le hpow_le1) hfrac_lt1
      dsimp [q]; linarith
    have hq_lt1 : q < 1 := by
      have hmul_pos : 0 < (((bMax - 2 : ℕ) : ℝ) / ((bMax - 1 : ℕ) : ℝ)) * ((2 : ℝ) / 3) ^ T₀ :=
        mul_pos hfrac_pos hpow_pos
      dsimp [q]; linarith
    have hinv_gt1 : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt1
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k / (q⁻¹) ^ n) atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt k hinv_gt1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) q hq_pos
    refine ⟨N₀, fun L hL ↦ ?_⟩
    have hN1 : N₀ ≤ L + 1 := by omega
    have hdist := hN₀ (L + 1) hN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hpow_inv_pos : (0 : ℝ) < (q⁻¹) ^ (L + 1) := by positivity
    have hdiv_le : ((L + 1 : ℕ) : ℝ) ^ k / (q⁻¹) ^ (L + 1) ≤ q := hdist.le
    have hmul_le : ((L + 1 : ℕ) : ℝ) ^ k ≤ q * (q⁻¹) ^ (L + 1) :=
      (div_le_iff₀ hpow_inv_pos).mp hdiv_le
    have hpow_cancel : q * (q⁻¹) ^ (L + 1) = (q⁻¹) ^ L := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
    have hpow_le_inv : (L + 1 : ℝ) ^ k * q ^ L ≤ 1 := by
      calc
        (L + 1 : ℝ) ^ k * q ^ L
          = ((L + 1 : ℕ) : ℝ) ^ k * q ^ L := by push_cast; rfl
        _ ≤ (q⁻¹) ^ L * q ^ L :=
            mul_le_mul_of_nonneg_right (hpow_cancel ▸ hmul_le) (by positivity)
        _ = (q⁻¹ * q) ^ L := (mul_pow _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hq_pos.ne', one_pow]
    have hpoly_pos : (0 : ℝ) < (L + 1 : ℝ) ^ k := by positivity
    have hqL_le : q ^ L ≤ ((L + 1 : ℝ) ^ k)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hpoly_pos, mul_comm]
      exact hpow_le_inv
    have hsucc_le : brpSuccessProb bMax (mSeq L) (run L) ≤ q ^ L :=
      brpSuccessProb_le_const_schedule hbMax3 (mSeq L) (run L)
    have hbase_nn : 0 ≤ brpFeasibleBaseline bMax (mSeq L) := brpFeasibleBaseline_nonneg (mSeq L)
    linarith

/-! ### Invariance Theorem, Unconditional Two-Layer Security, Restricted Support,
Optimal Base Selection, and Temporal Security -/

/-- Joint distribution of `(M, Obs, C)` for a fresh MR-OTP encryption under base sequence
`b` (`∀ i, 0 < b i`), where `(M, Obs)` has joint distribution `prior : PMF (KeySpace b × Obs)`,
and the fresh key `K` is uniform on `KeySpace b` independently of `(M, Obs)`. -/
noncomputable def jointWithFreshCipher {L : ℕ} {Obs : Type*} (b : Fin L → ℕ)
    (hb : ∀ i, 0 < b i) (prior : PMF (KeySpace b × Obs)) :
    PMF (KeySpace b × Obs × KeySpace b) :=
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  (prior.bind fun mo ↦
    (PMF.uniformFintype (KeySpace b)).map fun k ↦ (mo.1, mo.2, mrOtpEncrypt b hb mo.1 k))

/-- Definitional unfolding of `jointWithFreshCipher`. -/
theorem jointWithFreshCipher_def {L : ℕ} {Obs : Type*} (b : Fin L → ℕ)
    (hb : ∀ i, 0 < b i) (prior : PMF (KeySpace b × Obs)) :
    jointWithFreshCipher b hb prior =
      let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
      (prior.bind fun mo ↦
        (PMF.uniformFintype (KeySpace b)).map fun k ↦
          (mo.1, mo.2, mrOtpEncrypt b hb mo.1 k)) := by rfl

/-- Exact joint mass `Pr[M = m, Obs = obs, C = c] = Pr[M = m, Obs = obs] * (radixProd b)⁻¹`. -/
@[simp]
theorem jointWithFreshCipher_apply {L : ℕ} {Obs : Type*} (b : Fin L → ℕ)
    (hb : ∀ i, 0 < b i) (prior : PMF (KeySpace b × Obs))
    (m : KeySpace b) (obs : Obs) (c : KeySpace b) :
    jointWithFreshCipher b hb prior (m, obs, c) =
      prior (m, obs) * (radixProd b : ℝ≥0∞)⁻¹ := by
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  rw [jointWithFreshCipher, PMF.bind_apply, tsum_eq_single (m, obs)]
  · obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_key_of_mrOtpEncrypt b hb m c
    rw [PMF.map_apply, tsum_eq_single k₀]
    · simp [hk₀, PMF.uniformFintype_apply, radixProd_def]
    · intro k hk
      have hne : (m, obs, c) ≠ (m, obs, mrOtpEncrypt b hb m k) := fun h ↦
        hk (huniq k (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
      simp [hne]
  · intro mo hmo
    have hfst : (m, obs) ≠ mo := hmo.symm
    have h0 :
        ((PMF.uniformFintype (KeySpace b)).map
          (fun k ↦ (mo.1, mo.2, mrOtpEncrypt b hb mo.1 k))) (m, obs, c) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro k
      have hne : (m, obs, c) ≠ (mo.1, mo.2, mrOtpEncrypt b hb mo.1 k) := fun h ↦
        hfst (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      simp [hne]
    rw [h0, mul_zero]

/-- Marginal probability `Pr[Obs = obs, C = c] = Pr[Obs = obs] * (radixProd b)⁻¹`. -/
theorem jointWithFreshCipher_marginal_obs_cipher {L : ℕ} {Obs : Type*} (b : Fin L → ℕ)
    (hb : ∀ i, 0 < b i) (prior : PMF (KeySpace b × Obs)) (obs : Obs) (c : KeySpace b) :
    (∑' m : KeySpace b, jointWithFreshCipher b hb prior (m, obs, c)) =
      (prior.map Prod.snd) obs * (radixProd b : ℝ≥0∞)⁻¹ := by
  simp_rw [jointWithFreshCipher_apply, ENNReal.tsum_mul_right, PMF.map_snd_apply]

/-- Invariance Theorem (`thm:invariance`, PMF form): for every base sequence `b`, every
auxiliary observation / recovered base `obs`, and every fresh ciphertext `c`, the posterior
of `M = m` given `(C = c, B = b, Obs = obs)` equals `Pr[M = m | B = b, Obs = obs]`. -/
theorem thm_invariance_pmf {L : ℕ} {Obs : Type*} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (prior : PMF (KeySpace b × Obs)) (m : KeySpace b) (obs : Obs) (c : KeySpace b) :
    jointWithFreshCipher b hb prior (m, obs, c) /
        (∑' m' : KeySpace b, jointWithFreshCipher b hb prior (m', obs, c)) =
      prior (m, obs) / (prior.map Prod.snd) obs := by
  rw [jointWithFreshCipher_apply, jointWithFreshCipher_marginal_obs_cipher, div_eq_mul_inv,
    div_eq_mul_inv]
  have hrad_ne0 : (radixProd b : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hrad_top : (radixProd b : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (radixProd_ne_zero hb))
  rw [ENNReal.mul_inv (Or.inr hrad_top) (Or.inr hrad_ne0), inv_inv]
  calc
    prior (m, obs) * (radixProd b : ℝ≥0∞)⁻¹ *
        (((prior.map Prod.snd) obs)⁻¹ * (radixProd b : ℝ≥0∞))
      = prior (m, obs) * ((prior.map Prod.snd) obs)⁻¹ *
          ((radixProd b : ℝ≥0∞)⁻¹ * (radixProd b : ℝ≥0∞)) := by ring
    _ = prior (m, obs) * ((prior.map Prod.snd) obs)⁻¹ * 1 := by
        rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (radixProd_ne_zero hb))
          (ENNReal.natCast_ne_top _)]
    _ = prior (m, obs) * ((prior.map Prod.snd) obs)⁻¹ := mul_one _

/-- Invariance Theorem (`thm:invariance`, independent fresh message form): when the fresh
message `M` with distribution `pM` is independent of the prior observations / recovered base
`Obs` with distribution `pObs`, `Pr[M = m | C = c, B = b, Obs = obs] = pM m` for every
`obs` with `pObs obs ≠ 0`. -/
theorem thm_invariance_indep_pmf {L : ℕ} {Obs : Type*} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (pM : PMF (KeySpace b)) (pObs : PMF Obs) (m : KeySpace b) (obs : Obs)
    (hobs : pObs obs ≠ 0) (c : KeySpace b) :
    jointWithFreshCipher b hb (pM.prod pObs) (m, obs, c) /
        (∑' m' : KeySpace b, jointWithFreshCipher b hb (pM.prod pObs) (m', obs, c)) =
      pM m := by
  have hsnd : ((pM.prod pObs).map Prod.snd) obs = pObs obs := by
    rw [PMF.map_snd_apply]
    simp_rw [PMF.prod_apply, ENNReal.tsum_mul_right, pM.tsum_coe, one_mul]
  rw [thm_invariance_pmf, PMF.prod_apply, hsnd, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel hobs (PMF.apply_ne_top pObs obs), mul_one]

/-- Measure-theoretic conditional probability form (`ProbabilityTheory.cond`) of
`thm:invariance`: for any measurable singleton observation space `Obs`, conditioning on
`{Obs = obs ∧ C = c}` yields the exact same probability for `{M = m}` as conditioning on
`{Obs = obs}` alone. -/
theorem thm_invariance_cond {L : ℕ} {Obs : Type*} [MeasurableSpace Obs]
    [MeasurableSingletonClass Obs] (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (prior : PMF (KeySpace b × Obs)) (m : KeySpace b) (obs : Obs) (c : KeySpace b) :
    let _ : MeasurableSpace (KeySpace b) := ⊤
    let μ := (jointWithFreshCipher b hb prior).toMeasure
    μ[{p | p.1 = m} | {p | p.2.1 = obs ∧ p.2.2 = c}] =
      μ[{p | p.1 = m} | {p | p.2.1 = obs}] := by
  intro _ μ
  let _ : MeasurableSingletonClass (KeySpace b) := ⟨fun _ ↦ trivial⟩
  have hMeasO : MeasurableSet ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs}) :=
    (measurableSet_singleton obs).preimage (measurable_fst.comp measurable_snd)
  have hMeasOC :
      MeasurableSet ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs ∧ p.2.2 = c}) :=
    hMeasO.inter ((measurableSet_singleton c).preimage (measurable_snd.comp measurable_snd))
  rw [ProbabilityTheory.cond_apply hMeasOC, ProbabilityTheory.cond_apply hMeasO]
  have hOC_eq :
      μ {p | p.2.1 = obs ∧ p.2.2 = c} = (prior.map Prod.snd) obs * (radixProd b : ℝ≥0∞)⁻¹ := by
    rw [PMF.toMeasure_apply _ hMeasOC, tsum_prod']
    have hinner :
        (∑' m' : KeySpace b, ∑' oc : Obs × KeySpace b,
          ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs ∧ p.2.2 = c}).indicator
            (jointWithFreshCipher b hb prior) (m', oc)) =
          ∑' m' : KeySpace b, jointWithFreshCipher b hb prior (m', obs, c) := by
      refine tsum_congr fun m' ↦ ?_
      rw [tsum_eq_single (obs, c)]
      · simp [Set.indicator]
      · intro oc hoc
        have hnot : (m', oc) ∉
            {p : KeySpace b × Obs × KeySpace b | p.2.1 = obs ∧ p.2.2 = c} :=
          fun hmem ↦ hoc (Prod.ext hmem.1 hmem.2)
        simp [Set.indicator_of_notMem hnot]
    rw [hinner, jointWithFreshCipher_marginal_obs_cipher]
  have hO_eq : μ {p | p.2.1 = obs} = (prior.map Prod.snd) obs := by
    rw [PMF.toMeasure_apply _ hMeasO, tsum_prod']
    have hinner :
        (∑' m' : KeySpace b, ∑' oc : Obs × KeySpace b,
          ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs}).indicator
            (jointWithFreshCipher b hb prior) (m', oc)) =
          ∑' m' : KeySpace b, prior (m', obs) := by
      refine tsum_congr fun m' ↦ ?_
      rw [tsum_prod', tsum_eq_single obs]
      · simp only [Set.indicator, Set.mem_ofPred_eq, ite_true, jointWithFreshCipher_apply,
          tsum_fintype, Finset.sum_const, Finset.card_univ, card_keySpace, nsmul_eq_mul]
        rw [mul_left_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (radixProd_ne_zero hb))
            (ENNReal.natCast_ne_top _), mul_one]
      · intro obs' hobs'
        rw [tsum_eq_zero_iff.mpr]
        intro c'
        simp [Set.indicator_of_notMem (by simp [hobs'] :
          (m', obs', c') ∉ {p : KeySpace b × Obs × KeySpace b | p.2.1 = obs})]
    rw [hinner, ← PMF.map_snd_apply]
  have hMOC_eq :
      μ ({p | p.2.1 = obs ∧ p.2.2 = c} ∩ {p | p.1 = m}) =
        prior (m, obs) * (radixProd b : ℝ≥0∞)⁻¹ := by
    have hset :
        ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs ∧ p.2.2 = c} ∩ {p | p.1 = m}) =
          {(m, obs, c)} := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff]
      tauto
    rw [hset, PMF.toMeasure_apply_singleton _ (m, obs, c) (measurableSet_singleton _),
      jointWithFreshCipher_apply]
  have hMO_eq :
      μ ({p | p.2.1 = obs} ∩ {p | p.1 = m}) = prior (m, obs) := by
    have hMeasMO :
        MeasurableSet ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs} ∩ {p | p.1 = m}) :=
      hMeasO.inter ((measurableSet_singleton m).preimage measurable_fst)
    rw [PMF.toMeasure_apply _ hMeasMO, tsum_prod', tsum_eq_single m]
    · rw [tsum_prod', tsum_eq_single obs]
      · simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, and_self, ite_true,
          jointWithFreshCipher_apply, tsum_fintype, Finset.sum_const, Finset.card_univ,
          card_keySpace, nsmul_eq_mul]
        rw [mul_left_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (radixProd_ne_zero hb))
            (ENNReal.natCast_ne_top _), mul_one]
      · intro obs' hobs'
        rw [tsum_eq_zero_iff.mpr]
        intro c'
        simp [Set.indicator_of_notMem (by simp [hobs'] :
          (m, obs', c') ∉ ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs} ∩ {p | p.1 = m}))]
    · intro m' hm'
      rw [tsum_eq_zero_iff.mpr]
      intro oc
      simp [Set.indicator_of_notMem (by simp [hm'] :
        (m', oc) ∉ ({p : KeySpace b × Obs × KeySpace b | p.2.1 = obs} ∩ {p | p.1 = m}))]
  rw [hOC_eq, hO_eq, hMOC_eq, hMO_eq, mul_comm _ (prior _ * _),
    mul_comm ((prior.map Prod.snd obs)⁻¹), ← div_eq_mul_inv,
    ← jointWithFreshCipher_apply b hb prior m obs c,
    ← jointWithFreshCipher_marginal_obs_cipher b hb prior obs c,
    thm_invariance_pmf b hb prior m obs c, div_eq_mul_inv]

/-- **Unconditional two-layer security in the constant-sample regime (`prop:twolayer`,
`bMax ≥ 2`, `T₀ ≥ 1`)**:
1. Layer (i): exhaustive query search identifies any true `B ∈ F_{T'}` in at most
   `|F_{T'}| - 1` candidate queries (`query_upper_bound_exhaustive`), and even after `B` and any
   prior observations `obs` are known, fresh MR-OTP encryption leaves `M` invariant
   (`thm_invariance_indep_pmf`);
2. Layer (ii): at every constant known-plaintext sample count `T₀ ≥ 1`,
   `BRPHardnessAtSchedule bMax (fun _ ↦ T₀)` holds unconditionally
   (`brpHardnessAtSchedule_const`), while for unrestricted polynomial `T(L)` and `3 ≤ bMax`,
   `maxDigitPolyAlg` refutes `BRPSampleHardness bMax` (`not_brpSampleHardness_of_ge_three`);
3. Layer (iii): the information-theoretic invariance guarantee of Layer (i) holds unconditionally
   for **every** `b` (`∀ i, 0 < b i`) and **every** observation type `Obs`, independently of `T`
   and of whether Layer (ii) holds. -/
theorem prop_twolayer_const_schedule {bMax T₀ : ℕ} (hbMax : 2 ≤ bMax) (hT₀ : 1 ≤ T₀) :
    (1 ≤ T₀) ∧
      (∀ {L T' : ℕ} (pairs : Fin T' → (Fin L → ℕ) × (Fin L → ℕ)),
        (feasibleBases bMax pairs).Nonempty →
        ∃ tree : QueryTree L, tree.CorrectOn (feasibleBases bMax pairs) ∧
          tree.worstCaseQueries (feasibleBases bMax pairs) ≤ (feasibleBases bMax pairs).card - 1) ∧
      (∀ {L : ℕ} {Obs : Type*} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
        (prior : PMF (KeySpace b × Obs)) (m : KeySpace b) (obs : Obs) (c : KeySpace b),
        jointWithFreshCipher b hb prior (m, obs, c) /
            (∑' m' : KeySpace b, jointWithFreshCipher b hb prior (m', obs, c)) =
          prior (m, obs) / (prior.map Prod.snd) obs) ∧
      BRPHardnessAtSchedule bMax (fun _ ↦ T₀) :=
  ⟨hT₀,
    fun pairs hne ↦ query_upper_bound_exhaustive (feasibleBases bMax pairs) hne,
    fun b hb prior m obs c ↦ thm_invariance_pmf b hb prior m obs c,
    brpHardnessAtSchedule_const hbMax T₀⟩

/-- Perfect secrecy and Shannon entropy excess on a restricted message support `S ⊆ KeySpace b`
(`cor:restricted-support`). -/
theorem cor_restricted_support {L : ℕ} {Obs : Type*} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (S : Finset (KeySpace b)) (hS : S.Nonempty) (pM : PMF (KeySpace b))
    (hsupp : ∀ m ∉ S, pM m = 0) (pObs : PMF Obs) (obs : Obs) (hobs : pObs obs ≠ 0) :
    (∀ (m : KeySpace b) (c : KeySpace b),
      jointWithFreshCipher b hb (pM.prod pObs) (m, obs, c) /
          (∑' m' : KeySpace b, jointWithFreshCipher b hb (pM.prod pObs) (m', obs, c)) =
        if m ∈ S then pM m else 0) ∧
      pmfShannonEntropyReal pM ≤ Real.log S.card ∧
      (pmfShannonEntropyReal pM = Real.log S.card ↔
        ∀ m : KeySpace b, pM m = if m ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) ∧
      (let _ : Nonempty (KeySpace b) := nonempty_keySpace hb;
        pmfShannonEntropyReal (PMF.uniformFintype (KeySpace b)) = Real.log (radixProd b)) ∧
      0 ≤ Real.logb 2 (radixProd b) - Real.logb 2 S.card ∧
      (Real.logb 2 (radixProd b) - Real.logb 2 S.card = 0 ↔ radixProd b = S.card) := by
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  have hsec : ∀ (m : KeySpace b) (c : KeySpace b),
      jointWithFreshCipher b hb (pM.prod pObs) (m, obs, c) /
          (∑' m' : KeySpace b, jointWithFreshCipher b hb (pM.prod pObs) (m', obs, c)) =
        if m ∈ S then pM m else 0 := by
    intro m c
    rw [thm_invariance_indep_pmf b hb pM pObs m obs hobs c]
    by_cases hm : m ∈ S <;> simp [hm, hsupp]
  have hS_pos : 0 < S.card := Finset.Nonempty.card_pos hS
  have hS_nonempty : Nonempty S := hS.coe_sort
  let pS : PMF S :=
    PMF.ofFintype (fun x : S ↦ pM x.1) (by
      have hsum1 : ∑ m : KeySpace b, pM m = 1 := by
        simpa [tsum_fintype] using pM.tsum_coe
      have hsumS : ∑ m ∈ S, pM m = 1 := by
        rw [← hsum1]
        exact Finset.sum_subset (Finset.subset_univ S) fun m _ hmNot ↦ hsupp m hmNot
      rwa [Finset.sum_coe_sort S fun m ↦ pM m])
  have hpM_eq_map : pM = pS.map Subtype.val := by
    ext m
    rw [PMF.map_apply, tsum_fintype]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [pS]
      · intro x _ hx; simp [show m ≠ x.1 from fun h ↦ hx (Subtype.ext h.symm)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hsupp m hm]
      symm
      exact Finset.sum_eq_zero fun x _ ↦ by simp [show m ≠ x.1 from fun h ↦ hm (h ▸ x.2)]
  have hent_eq : pmfShannonEntropyReal pM = pmfShannonEntropyReal pS :=
    hpM_eq_map ▸ pmfShannonEntropyReal_map_of_injective pS Subtype.val_injective
  have hent_le : pmfShannonEntropyReal pM ≤ Real.log S.card := by
    rw [hent_eq]; simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card pS
  have hent_iff : pmfShannonEntropyReal pM = Real.log S.card ↔
      ∀ m : KeySpace b, pM m = if m ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
    rw [hent_eq]
    have hiff := pmfShannonEntropyReal_eq_log_card_iff pS
    rw [Fintype.card_coe] at hiff
    rw [hiff, PMF.ext_iff]
    constructor
    · intro h m
      by_cases hm : m ∈ S
      · simpa [hm, pS, PMF.uniformFintype_apply, Fintype.card_coe] using h ⟨m, hm⟩
      · simp [hm, hsupp m hm]
    · intro h x
      simpa [x.2, pS, PMF.uniformFintype_apply, Fintype.card_coe] using h x.1
  have hkey_ent :
      pmfShannonEntropyReal (PMF.uniformFintype (KeySpace b)) = Real.log (radixProd b) := by
    have h := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (KeySpace b))).mpr rfl
    rwa [card_keySpace] at h
  have hS_le_prod : S.card ≤ radixProd b :=
    le_trans (Finset.card_le_univ S) (le_of_eq (card_keySpace b))
  have hexcess_nonneg : 0 ≤ Real.logb 2 (radixProd b) - Real.logb 2 S.card :=
    sub_nonneg.mpr ((Real.logb_le_logb one_lt_two (Nat.cast_pos.mpr hS_pos)
      (Nat.cast_pos.mpr (radixProd_pos hb))).mpr (Nat.cast_le.mpr hS_le_prod))
  have hexcess_zero :
      Real.logb 2 (radixProd b) - Real.logb 2 S.card = 0 ↔ radixProd b = S.card := by
    rw [sub_eq_zero, (Real.logb_injOn_pos one_lt_two).eq_iff
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (radixProd_pos hb)))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hS_pos)), Nat.cast_inj]
  exact ⟨hsec, hent_le, hent_iff, hkey_ent, hexcess_nonneg, hexcess_zero⟩

/-- Optimal base selection on a product support `S = ∏ i, S_i` (`rem:optimal-base` and
Open Problem 1 in `sec:open`): setting `b*_i = |S_i|` matches `radixProd b*` to `|S|`. -/
theorem rem_optimal_base {L : ℕ} (S_i : Fin L → Finset ℕ) (hS_i : ∀ i, 2 ≤ (S_i i).card) :
    let bStar : Fin L → ℕ := fun i ↦ (S_i i).card
    let S : Finset (Fin L → ℕ) := Fintype.piFinset S_i
    (∀ i, 2 ≤ bStar i) ∧
      radixProd bStar = S.card ∧
      Real.logb 2 (radixProd bStar) - Real.logb 2 S.card = 0 := by
  intro bStar S
  have hcard : S.card = radixProd bStar := by rw [Fintype.card_piFinset, radixProd_def]
  exact ⟨hS_i, hcard.symm, by rw [hcard, sub_self]⟩

/-- Unconditional temporal security (`cor:temporal`): combining `thm_query_lower_bound` and
`thm_invariance_indep_pmf`. -/
theorem cor_temporal {L T bMax : ℕ} {Obs : Type*}
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ))
    (tree : QueryTree L) (hcorr : tree.CorrectOn (feasibleBases bMax pairs))
    (b : Fin L → ℕ) (hb : b ∈ feasibleBases bMax pairs)
    (pM : PMF (KeySpace b)) (pObs : PMF Obs) (obs : Obs) (hobs : pObs obs ≠ 0) :
    let hbPos : ∀ i, 0 < b i := fun i ↦
      lt_of_lt_of_le Nat.zero_lt_two ((mem_feasibleBases_iff.mp hb).1 i).1
    (feasibleBases bMax pairs).card - 1 ≤ tree.worstCaseQueries (feasibleBases bMax pairs) ∧
      ∀ (m c : KeySpace b),
        jointWithFreshCipher b hbPos (pM.prod pObs) (m, obs, c) /
            (∑' m' : KeySpace b, jointWithFreshCipher b hbPos (pM.prod pObs) (m', obs, c)) =
          pM m := by
  intro hbPos
  exact ⟨thm_query_lower_bound tree (feasibleBases bMax pairs) hcorr,
    fun m c ↦ thm_invariance_indep_pmf b hbPos pM pObs m obs hobs c⟩

end Papers.arxiv_2606_18526
