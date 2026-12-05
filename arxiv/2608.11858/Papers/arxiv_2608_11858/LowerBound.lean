module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_11858.EntropyBounds
import Papers.arxiv_2608_11858.ScaleLocality

/-!
# Scale-Locality Lower Bound (`Theorem 1` / `\label{thm:main}`)

Formalizes Section 3.4 and Theorem 1 of `arXiv:2608.11858`: every randomized
non-adaptive group testing algorithm that succeeds with probability at least `2 / 3` on every
defective set `I ⊆ Fin n` with `|I| ≥ ℓ` (in fact, even on all `I` with `|I| ≥ 4 * ℓ`), for
`1 ≤ ℓ ≤ n / 16`, must use at least `c₀ * ℓ * (log₂(n / ℓ))^2` tests, with explicit constant
`c₀ = 1 / 1260`.

## Main results

- `Papers.arxiv_2608_11858.sum_scale_log_ge`:
  `∑ j = 0..m, log₂(n / d_j) ≥ (1 / 10) * (log₂(n / ℓ))^2`.
- `Papers.arxiv_2608_11858.theorem_main_strong`: explicit lower bound
  `(1 / 1260) * ℓ * (log₂(n / ℓ))^2 ≤ q` for any algorithm succeeding with probability `≥ 2 / 3`
  on all defective sets of size `≥ 4 * ℓ`.
- `Papers.arxiv_2608_11858.theorem_main`: Theorem 1 of `arXiv:2608.11858`.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

universe u

/-! ### Logarithmic sum over dyadic scales -/

/-- Exact arithmetic sum `∑ j < m + 1, (L - 2 - j) = (m + 1) * (2 * L - 4 - m) / 2`. -/
private theorem sum_range_sub_eq (L : ℝ) :
    ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (L - 2 - (j : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * (2 * L - 4 - (m : ℝ)) / 2
  | 0 => by simp; ring
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_sub_eq L m]
    push_cast
    ring

/-- Sum of per-scale logarithmic information requirements across all dyadic scales:
`∑_{j=0}^{m} log₂(n / d_j) ≥ (1 / 10) * (log₂(n / ℓ))^2`. -/
theorem sum_scale_log_ge {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n) :
    (1 / 10 : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤
      ∑ j ∈ Finset.range (maxScaleIndex n ℓ + 1),
        Real.logb 2 ((n : ℝ) / (scaleDefectiveCount ℓ j : ℝ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set m := maxScaleIndex n ℓ
  set L := Real.logb 2 ((n : ℝ) / (ℓ : ℝ))
  have h16le : (16 : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by
    rw [le_div_iff₀ hℓpos]
    exact_mod_cast hn
  have hL4 : (4 : ℝ) ≤ L := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ = Real.logb 2 16 := by norm_num
      _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h16le
  -- Upper bound m ≤ L - 4.
  have hm_le : (m : ℝ) ≤ L - 4 := by
    have h4dm : 4 * scaleDefectiveCount ℓ m ≤ n :=
      four_mul_scaleDefectiveCount_le hℓ hn le_rfl
    have hpow : (2 : ℝ) ^ (m + 4) ≤ (n : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓpos]
      have hnat : ℓ * 2 ^ (m + 4) ≤ n := by
        have hdm : scaleDefectiveCount ℓ m = 4 * ℓ * 2 ^ m := by
          simpa using scaleDefectiveCount_add ℓ 0 m
        have : 4 * scaleDefectiveCount ℓ m = ℓ * 2 ^ (m + 4) := by
          rw [hdm, pow_add]
          ring
        linarith
      exact_mod_cast (by linarith : 2 ^ (m + 4) * ℓ ≤ n)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog
    linarith
  -- Lower bound L - 5 < m.
  have hm_gt : L - 5 < (m : ℝ) := by
    have hq_lt : n / (16 * ℓ) < 2 ^ (m + 1) := by
      dsimp only [m]
      rw [maxScaleIndex_eq]
      exact Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n / (16 * ℓ))
    have hdiv_le : n / (16 * ℓ) + 1 ≤ 2 ^ (m + 1) := hq_lt
    have hn_lt : n < 2 ^ (m + 1) * (16 * ℓ) := by
      have hrem := Nat.lt_mul_div_succ n (show 0 < 16 * ℓ by omega)
      calc n < 16 * ℓ * (n / (16 * ℓ) + 1) := hrem
        _ ≤ 16 * ℓ * 2 ^ (m + 1) := Nat.mul_le_mul_left _ hdiv_le
        _ = 2 ^ (m + 1) * (16 * ℓ) := by ring
    have hpow_gt : (n : ℝ) / (ℓ : ℝ) < (2 : ℝ) ^ (m + 5) := by
      rw [div_lt_iff₀ hℓpos]
      have hnat : n < 2 ^ (m + 5) * ℓ := by
        have : 2 ^ (m + 1) * (16 * ℓ) = 2 ^ (m + 5) * ℓ := by
          rw [pow_add, pow_add]; ring
        linarith
      exact_mod_cast hnat
    have hlog : L < Real.logb 2 ((2 : ℝ) ^ (m + 5)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hpow_gt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog
    linarith
  -- Simplify each summand: log₂(n / d_j) = L - 2 - j.
  have hterm : ∀ j ∈ Finset.range (m + 1),
      Real.logb 2 ((n : ℝ) / (scaleDefectiveCount ℓ j : ℝ)) = L - 2 - (j : ℝ) := by
    intro j _
    have hrew : (n : ℝ) / (scaleDefectiveCount ℓ j : ℝ) =
        ((n : ℝ) / (ℓ : ℝ)) / ((2 : ℝ) ^ (j + 2)) := by
      have hdj : scaleDefectiveCount ℓ j = 4 * ℓ * 2 ^ j := by
        simpa using scaleDefectiveCount_add ℓ 0 j
      rw [hdj]
      push_cast
      rw [pow_add]
      field_simp [hℓpos.ne']
      ring
    rw [hrew, Real.logb_div (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, sum_range_sub_eq L m]
  have hm1_ge : L / 5 ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    by_cases hL5 : L < 5
    · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · linarith
  have hfac2 : L ≤ 2 * L - 4 - (m : ℝ) := by linarith
  nlinarith

/-! ### Per-scale mutual-information chain rule and subadditivity -/

/-- At a fixed scale `d` (`ℓ ≤ d`, `4 * d ≤ n`), any finite-seed randomized non-adaptive algorithm
succeeding with probability `≥ 2 / 3` on every `d`-subset satisfies
`(1 / 6) * ℓ * log₂(n / d) ≤ ∑_s Pr[S = s] ∑_i H(T_{I}(Q_i(s)))`. -/
private theorem one_scale_lower_le_sum_test_entropy {Seed : Type u} [Fintype Seed]
    {n ℓ d q : ℕ} (hℓd : ℓ ≤ d) (hd4 : 4 * d ≤ n)
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed)
    (hsucc : alg.SucceedsWithProbFrom ℓ d (2 / 3)) :
    (1 / 6 : ℝ) * (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤
      ∑ s : Seed, (alg.seedDist s).toReal *
        ∑ i : Fin q,
          entropy ((uniformSubset n d (by omega)).map (fun I ↦ testResult I (alg.tests s i))) := by
  classical
  have hdn : d ≤ n := by omega
  let μI : PMF (Finset (Fin n)) := uniformSubset n d hdn
  let μ : PMF (Seed × Finset (Fin n)) := alg.seedDist.bind fun s ↦ μI.map (s, ·)
  let joint : PMF ((Seed × (Fin q → Bool)) × Finset (Fin n)) :=
    μ.map fun ω ↦ ((ω.1, alg.answerVector ω.2 ω.1), ω.2)
  have hjoint_snd : joint.map Prod.snd = μI := by
    have h1 : joint.map Prod.snd = μ.map Prod.snd := by
      simp [joint, PMF.map_comp, Function.comp_def]
    rw [h1]
    have hid : μI.map (fun x ↦ x) = μI := PMF.map_id μI
    simp [μ, PMF.map_bind, PMF.map_comp, Function.comp_def, hid]
  -- Average success probability under μ is at least 2 / 3.
  have havg_succ : (2 / 3 : ℝ) ≤
      (joint.toOuterMeasure
        {p | (alg.output p.1.1 p.1.2).card = ℓ ∧ alg.output p.1.1 p.1.2 ⊆ p.2}).toReal := by
    have hev :
        (joint.toOuterMeasure
          {p | (alg.output p.1.1 p.1.2).card = ℓ ∧ alg.output p.1.1 p.1.2 ⊆ p.2}).toReal =
        (μ.toOuterMeasure {ω | alg.succeeds ℓ ω.2 ω.1}).toReal := by
      congr 1
      rw [PMF.toOuterMeasure_map_apply]
      congr 1
      ext ω
      exact (alg.succeeds_iff ℓ ω.2 ω.1).symm
    rw [hev, toOuterMeasure_toReal_eq_sum_ite]
    simp only [Set.mem_ofPred_eq]
    have hμ_eval :
        (∑ ω : Seed × Finset (Fin n),
            (μ ω).toReal * if alg.succeeds ℓ ω.2 ω.1 then (1 : ℝ) else 0) =
          ∑ I : Finset (Fin n), (μI I).toReal * alg.successProb ℓ I := by
      rw [Fintype.sum_prod_type]
      have hpair : ∀ s I, (μ (s, I)).toReal = (alg.seedDist s).toReal * (μI I).toReal := by
        intro s I
        have h := bind_pair_apply alg.seedDist (fun _ ↦ μI) s I
        change (μ (s, I)).toReal = _
        rw [show μ (s, I) = alg.seedDist s * μI I from h, ENNReal.toReal_mul]
      simp_rw [hpair]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have hsp : alg.successProb ℓ I =
          ∑ s : Seed, (alg.seedDist s).toReal * if alg.succeeds ℓ I s then (1 : ℝ) else 0 := by
        rw [alg.successProb_eq_toOuterMeasure, toOuterMeasure_toReal_eq_sum_ite]
        rfl
      rw [hsp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hμ_eval]
    have hbound : ∑ I : Finset (Fin n), (μI I).toReal * (2 / 3 : ℝ) ≤
        ∑ I : Finset (Fin n), (μI I).toReal * alg.successProb ℓ I := by
      refine Finset.sum_le_sum fun I _ ↦ ?_
      by_cases hI : I ∈ μI.support
      · have hcard : I.card = d := (mem_support_uniformSubset_iff hdn I).mp hI
        exact mul_le_mul_of_nonneg_left
          ((alg.succeedsWithProbFrom_iff ℓ d (2 / 3)).mp hsucc I (hcard ▸ le_rfl))
          ENNReal.toReal_nonneg
      · have hzero : μI I = 0 := (PMF.apply_eq_zero_iff μI I).mpr hI
        simp [hzero]
    have hsum1 : (∑ I : Finset (Fin n), (μI I).toReal * (2 / 3 : ℝ)) = 2 / 3 := by
      rw [← Finset.sum_mul, sum_toReal μI, one_mul]
    linarith
  -- Apply Lemma 4 (lem:one-scale).
  have hone := lemma_one_scale_of_card_and_subset hℓd hd4 joint hjoint_snd
    (fun z ↦ alg.output z.1 z.2) havg_succ
  -- Chain rule & independence: H(I) - H(I | S, Y) = I((S, Y); I) = I(Y; I | S) ≤ H(Y | S).
  have hmi_eq : entropy (joint.map Prod.snd) - conditionalEntropy joint = mutualInfo joint :=
    (mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy joint).symm
  have hchain := mutualInfo_map_prodMk_eq_add μ Prod.fst
    (fun ω ↦ alg.answerVector ω.2 ω.1) Prod.snd
  have hindep : mutualInfo (μ.map fun ω ↦ (ω.1, ω.2)) = 0 := by
    have hmap_id : (μ.map fun ω ↦ (ω.1, ω.2)) = μ := PMF.map_id μ
    rw [hmap_id]
    exact mutualInfo_bind_map_prodMk alg.seedDist μI
  have hle_cmi :
      condMutualInfo (μ.map fun ω ↦ (ω.1, alg.answerVector ω.2 ω.1, ω.2)) ≤
        conditionalEntropy (μ.map fun ω ↦ (ω.1, alg.answerVector ω.2 ω.1)) := by
    have h := condMutualInfo_le_conditionalEntropy_fst
      (μ.map fun ω ↦ (ω.1, alg.answerVector ω.2 ω.1, ω.2))
    simpa [PMF.map_comp, Function.comp_def] using h
  have hcond_eq :
      conditionalEntropy (μ.map fun ω ↦ (ω.1, alg.answerVector ω.2 ω.1)) =
        ∑ s : Seed, (alg.seedDist s).toReal *
          entropy (μI.map fun I ↦ alg.answerVector I s) := by
    have hrew : (μ.map fun ω ↦ (ω.1, alg.answerVector ω.2 ω.1)) =
        alg.seedDist.bind fun s ↦ (μI.map fun I ↦ alg.answerVector I s).map (s, ·) := by
      simp [μ, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hrew, conditionalEntropy_bind_pair]
  -- Subadditivity of entropy across the q test answers for each fixed seed s.
  have hsubadd :
      (∑ s : Seed, (alg.seedDist s).toReal *
          entropy (μI.map fun I ↦ alg.answerVector I s)) ≤
        ∑ s : Seed, (alg.seedDist s).toReal *
          ∑ i : Fin q, entropy (μI.map fun I ↦ testResult I (alg.tests s i)) := by
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hpi := entropy_pi_le_sum (μI.map fun I ↦ alg.answerVector I s)
    refine hpi.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [PMF.map_comp, Function.comp_def, RandomizedNonAdaptiveAlgorithm.answerVector_apply]
  rw [hmi_eq] at hone
  have hjoint_eq : joint = μ.map fun ω ↦ ((ω.1, alg.answerVector ω.2 ω.1), ω.2) := rfl
  rw [hjoint_eq] at hone
  linarith

/-! ### Theorem 1 (`thm:main`): Tight scale-locality lower bound -/

/-- **Theorem 1 (`thm:main`, explicit constant and `|I| ≥ 4 * ℓ` domain)**: every randomized
non-adaptive group testing algorithm (over an arbitrary seed space `Seed`) using `q` tests that
succeeds with probability at least `2 / 3` on every defective set `I ⊆ Fin n` with `|I| ≥ 4 * ℓ`,
where `1 ≤ ℓ` and `16 * ℓ ≤ n`, must satisfy `(1 / 1260) * ℓ * (log₂(n / ℓ))^2 ≤ q`. -/
theorem theorem_main_strong {Seed : Type u} {n ℓ q : ℕ}
    (alg : RandomizedNonAdaptiveAlgorithm n q Seed) (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n)
    (hsucc : alg.SucceedsWithProbFrom ℓ (4 * ℓ) (2 / 3)) :
    (1 / 1260 : ℝ) * (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤ (q : ℝ) := by
  classical
  -- Reduce to the canonical finite seed space `DetAlg n q`.
  let algF := alg.toDetAlg
  have hsuccF : algF.SucceedsWithProbFrom ℓ (4 * ℓ) (2 / 3) := hsucc.toDetAlg
  let S := (Finset.range (maxScaleIndex n ℓ + 1)).attach
  -- Lower bound: sum over scales j = 0..m.
  have hper_scale :
      ∀ j ∈ S,
        (1 / 6 : ℝ) * (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (scaleDefectiveCount ℓ j.1 : ℝ)) ≤
          ∑ s : DetAlg n q, (algF.seedDist s).toReal *
            ∑ i : Fin q,
              entropy ((uniformSubset n (scaleDefectiveCount ℓ j.1)
                (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
                (fun I ↦ testResult I (algF.tests s i))) := by
    intro j _
    have hj_le : j.1 ≤ maxScaleIndex n ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
    exact one_scale_lower_le_sum_test_entropy (le_scaleDefectiveCount ℓ j.1)
      (four_mul_scaleDefectiveCount_le hℓ hn hj_le) algF
      (hsuccF.mono_dMin (four_mul_le_scaleDefectiveCount ℓ j.1))
  have hsum_lower :
      (1 / 6 : ℝ) * (ℓ : ℝ) *
          (∑ j ∈ Finset.range (maxScaleIndex n ℓ + 1),
            Real.logb 2 ((n : ℝ) / (scaleDefectiveCount ℓ j : ℝ))) ≤
        ∑ j ∈ S, ∑ s : DetAlg n q, (algF.seedDist s).toReal *
          ∑ i : Fin q,
            entropy ((uniformSubset n (scaleDefectiveCount ℓ j.1)
              (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
              (fun I ↦ testResult I (algF.tests s i))) := by
    have hattach :
        (∑ j ∈ S,
          (1 / 6 : ℝ) * (ℓ : ℝ) * Real.logb 2 ((n : ℝ) / (scaleDefectiveCount ℓ j.1 : ℝ))) =
        (1 / 6 : ℝ) * (ℓ : ℝ) *
          (∑ j ∈ Finset.range (maxScaleIndex n ℓ + 1),
            Real.logb 2 ((n : ℝ) / (scaleDefectiveCount ℓ j : ℝ))) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_attach (Finset.range (maxScaleIndex n ℓ + 1))
        (fun j ↦ Real.logb 2 ((n : ℝ) / (scaleDefectiveCount ℓ j : ℝ)))
    rw [← hattach]
    exact Finset.sum_le_sum hper_scale
  -- Upper bound: swap sums and apply Lemma 5 (scale locality) to each fixed test Q_i(s).
  have hsum_upper :
      (∑ j ∈ S, ∑ s : DetAlg n q, (algF.seedDist s).toReal *
          ∑ i : Fin q,
            entropy ((uniformSubset n (scaleDefectiveCount ℓ j.1)
              (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
              (fun I ↦ testResult I (algF.tests s i)))) ≤
        21 * (q : ℝ) := by
    rw [Finset.sum_comm]
    have hseed :
        ∀ s : DetAlg n q,
          (∑ j ∈ S, (algF.seedDist s).toReal *
            ∑ i : Fin q,
              entropy ((uniformSubset n (scaleDefectiveCount ℓ j.1)
                (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
                (fun I ↦ testResult I (algF.tests s i)))) ≤
            (algF.seedDist s).toReal * (21 * (q : ℝ)) := by
      intro s
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [Finset.sum_comm]
      calc ∑ i : Fin q, ∑ j ∈ S,
              entropy ((uniformSubset n (scaleDefectiveCount ℓ j.1)
                (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
                (fun I ↦ testResult I (algF.tests s i)))
          ≤ ∑ _i : Fin q, (21 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ lemma_scale_locality hℓ hn (algF.tests s i)
        _ = 21 * (q : ℝ) := by simp [mul_comm]
    calc ∑ s : DetAlg n q, ∑ j ∈ S, (algF.seedDist s).toReal *
            ∑ i : Fin q,
              entropy ((uniformSubset n (scaleDefectiveCount ℓ j.1)
                (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
                (fun I ↦ testResult I (algF.tests s i)))
        ≤ ∑ s : DetAlg n q, (algF.seedDist s).toReal * (21 * (q : ℝ)) :=
          Finset.sum_le_sum fun s _ ↦ hseed s
      _ = (∑ s : DetAlg n q, (algF.seedDist s).toReal) * (21 * (q : ℝ)) := by
          rw [← Finset.sum_mul]
      _ = 21 * (q : ℝ) := by rw [sum_toReal algF.seedDist, one_mul]
  -- Combine with the sum-of-logs lower bound.
  have hlogsum := sum_scale_log_ge hℓ hn
  have hℓnn : (0 : ℝ) ≤ (1 / 6 : ℝ) * (ℓ : ℝ) := by positivity
  have hcomb :
      (1 / 6 : ℝ) * (ℓ : ℝ) * ((1 / 10 : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2) ≤
        21 * (q : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogsum hℓnn).trans (hsum_lower.trans hsum_upper)
  linarith

/-- **Theorem 1 (`thm:main`)**: there is an absolute constant `c₀ > 0` such that for every
`1 ≤ ℓ ≤ n / 16` and every randomized non-adaptive group testing algorithm succeeding with
probability at least `2 / 3` on every defective set `I ⊆ Fin n` with `|I| ≥ ℓ`, the number of
tests satisfies `q ≥ c₀ * ℓ * (log₂(n / ℓ))^2`. -/
theorem theorem_main :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {Seed : Type u} {n ℓ q : ℕ} (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
        1 ≤ ℓ → 16 * ℓ ≤ n → alg.SucceedsWithProb ℓ (2 / 3) →
        c₀ * (ℓ : ℝ) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 ≤ (q : ℝ) := by
  refine ⟨1 / 1260, by norm_num, ?_⟩
  intro Seed n ℓ q alg hℓ hn hsucc
  exact theorem_main_strong alg hℓ hn (hsucc.toFrom (by omega))

end Papers.arxiv_2608_11858
