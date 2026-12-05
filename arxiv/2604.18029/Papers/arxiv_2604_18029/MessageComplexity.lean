module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Sadhukhan, Adri Bhattacharya,
   Anisur Rahaman Molla, "Toward Optimality: A Tighter Analysis of Message Complexity for Leader
   Election in Diameter-Two Networks", arXiv:2604.18029, https://arxiv.org/abs/2604.18029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18029.Model
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Message Complexity and High-Probability Analysis of Algorithm 1

This module formalizes Section 3 (`main.tex:415-747`) of Sadhukhan, Bhattacharya, and Molla,
*Toward Optimality: A Tighter Analysis of Message Complexity for Leader Election in Diameter-Two
Networks* (`arXiv:2604.18029`), proving the expectation bound, Lemma 1 (`bound of Y_i`), the
bucketing-and-Chernoff high-probability bound (Theorem 2), and the full leader election guarantee
(Theorem 1, `main:theorem`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2604_18029.expectedTotalMessages`: `𝔼[M^{entire}]` under `candidatePMF G`.
* `Papers.arxiv_2604_18029.bucketCount`, `Papers.arxiv_2604_18029.degreeBucket`,
  `Papers.arxiv_2604_18029.bucketSize`, `Papers.arxiv_2604_18029.bucketCandidates`,
  `Papers.arxiv_2604_18029.bucketMessages`, `Papers.arxiv_2604_18029.expectedBucketCandidates`:
  degree bucketing `V_i = {v | 2^{i-1} ≤ d_v < 2^i}` with `k = ⌊log₂ n⌋ + 1` (`main.tex:487-490`).
* `Papers.arxiv_2604_18029.heavyBuckets`, `Papers.arxiv_2604_18029.lightBuckets`: Case II
  (`ℐ = {i ≥ 2 | 𝔼[Y_i] ≥ log₂ n}`) and Case III (`𝒥 = {i ≥ 2 | 𝔼[Y_i] < log₂ n}`) bucket sets.

## Main results

* `Papers.arxiv_2604_18029.expectedTotalMessages_eq_of_degree_pos`,
  `Papers.arxiv_2604_18029.expectedTotalMessages_le_of_diam_eq_two`:
  `𝔼[M^{entire}] = 2 ∑ v, (1 + log₂ d_v) ≤ 2 n (1 + log₂ n)` (`main.tex:454-477`).
* `Papers.arxiv_2604_18029.lemma_bound_of_Yi`: Lemma 1 (`bound of Y_i`, `main.tex:495-526`),
  `𝔼[Y_i] ≤ 3 i n_i / 2^i` for every `i ≥ 2`.
* `Papers.arxiv_2604_18029.chernoff_six_mean`: multiplicative Chernoff tail
  `Pr[Y ≥ R] ≤ 2^{-R}` for `R ≥ 6 𝔼[Y]`, proved from
  `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`.
* `Papers.arxiv_2604_18029.totalMessages_tail_explicit`,
  `Papers.arxiv_2604_18029.totalMessages_tail_85`,
  `Papers.arxiv_2604_18029.totalMessages_tail_all_diam_two`,
  `Papers.arxiv_2604_18029.message_complexity_whp`: Theorem 2 (`main.tex:545-553, 736`),
  including the paper's exact constant `85 n log₂ n` for `n ≥ 2 ^ 38` and `122 n log₂ n` for all
  diameter-two networks.
* `Papers.arxiv_2604_18029.prob_no_candidate_le`: w.h.p. correctness bound
  `Pr[no candidate] ≤ 1 / (e · n)` (`main.tex:412-413`).
* `Papers.arxiv_2604_18029.main_theorem_explicit`, `Papers.arxiv_2604_18029.main_theorem_85`,
  `Papers.arxiv_2604_18029.main_theorem`: Theorem 1 (`main:theorem`, `main.tex:415-417`).
-/

public section

namespace Papers.arxiv_2604_18029

open SimpleGraph Finset

/-! ### Expectation of the Total Number of Messages (`main.tex:447-477`) -/

section Expectation

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Expected total number of messages `𝔼[M^{entire}]` under `candidatePMF G`. -/
noncomputable def expectedTotalMessages : ℝ :=
  ∑' cand : V → Bool, (candidatePMF G cand).toReal * totalMessages G cand

/-- Exact expectation identity (`main.tex:454-467`):
`𝔼[M^{entire}] = 2 ∑ v, (1 + log₂ d_v)` whenever every vertex has positive degree. -/
theorem expectedTotalMessages_eq_of_degree_pos (hdeg : ∀ v : V, 0 < G.degree v) :
    expectedTotalMessages G = 2 * ∑ v : V, (1 + Real.logb 2 (G.degree v : ℝ)) := by
  classical
  unfold expectedTotalMessages
  rw [tsum_fintype]
  simp_rw [candidatePMF_eq_pi, totalMessages_eq_sum]
  let score : V → Bool → ℝ := fun v b => if b then 2 * (G.degree v : ℝ) else 0
  have hsum :
      (∑ cand : V → Bool,
          (Cslib.Probability.PMF.pi (fun v =>
            Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v))) cand).toReal *
          ∑ v : V, nodeMessages G cand v) =
        ∑ v : V, ∑ b : Bool,
          (Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v)) b).toReal * score v b := by
    have hEq : ∀ cand : V → Bool,
        (∑ v : V, nodeMessages G cand v) = ∑ v : V, score v (cand v) := fun cand =>
      Finset.sum_congr rfl fun v _ => by
        cases hcv : cand v <;> simp [score, hcv]
    simp_rw [hEq]
    exact Cslib.Probability.PMF.sum_pi_mul_sum
      (fun v => Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v))) score
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool]
  simp only [score, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero,
    coin_candidateProbUnit_toReal]
  rw [candidateProb_of_pos (hdeg v)]
  have hdv : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (hdeg v).ne'
  field_simp [hdv]

/-- Expectation upper bound (`main.tex:469-477`): on any diameter-two network,
`𝔼[M^{entire}] ≤ 2 n (1 + log₂ n)`. -/
theorem expectedTotalMessages_le_of_diam_eq_two (hG : G.diam = 2) :
    expectedTotalMessages G ≤
      2 * (Fintype.card V : ℝ) * (1 + Real.logb 2 (Fintype.card V : ℝ)) := by
  rw [expectedTotalMessages_eq_of_degree_pos G (degree_pos_of_diam_eq_two hG)]
  have hle :
      (∑ v : V, (1 + Real.logb 2 (G.degree v : ℝ))) ≤
        ∑ _v : V, (1 + Real.logb 2 (Fintype.card V : ℝ)) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hdv_pos : (0 : ℝ) < (G.degree v : ℝ) := by
      exact_mod_cast degree_pos_of_diam_eq_two hG v
    have hdv_le : (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (degree_lt_card (G := G) v).le
    have hlog : Real.logb 2 (G.degree v : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hdv_pos hdv_le
    linarith
  calc
    2 * ∑ v : V, (1 + Real.logb 2 (G.degree v : ℝ))
      ≤ 2 * ∑ _v : V, (1 + Real.logb 2 (Fintype.card V : ℝ)) := by linarith
    _ = 2 * ((Fintype.card V : ℝ) * (1 + Real.logb 2 (Fintype.card V : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 * (Fintype.card V : ℝ) * (1 + Real.logb 2 (Fintype.card V : ℝ)) := by ring

end Expectation

/-! ### Degree Bucketing and Lemma 1 (`bound of Y_i`, `main.tex:487-526`) -/

section Bucketing

/-- Number of degree buckets `k = ⌊log₂ n⌋ + 1`, satisfying `2^{k-1} ≤ n < 2^k` (`main.tex:487`). -/
def bucketCount (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

/-- Specification of `bucketCount n` for `n ≥ 1` (`main.tex:487`): `2^{k-1} ≤ n < 2^k`. -/
theorem bucketCount_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (bucketCount n - 1) ≤ n ∧ n < 2 ^ bucketCount n := by
  unfold bucketCount
  constructor
  · simpa only [Nat.add_sub_cancel] using Nat.pow_log_le_self 2 (by omega)
  · exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n

/-- Upper bound `bucketCount n - 1 ≤ log₂ n` for `n ≥ 1`. -/
theorem bucketCount_sub_one_le_logb {n : ℕ} (hn : 1 ≤ n) :
    ((bucketCount n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (bucketCount n - 1) ≤ (n : ℝ) := by
    exact_mod_cast (bucketCount_spec hn).1
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
  exact hpow

/-- Upper bound `bucketCount n - 1 ≤ n` for `n ≥ 1`. -/
theorem bucketCount_sub_one_le_self {n : ℕ} (hn : 1 ≤ n) :
    bucketCount n - 1 ≤ n := by
  have h1 : bucketCount n - 1 < 2 ^ (bucketCount n - 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (bucketCount n - 1) ≤ n := (bucketCount_spec hn).1
  omega

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree bucket `V_i = {v ∈ V | 2^{i-1} ≤ d_v < 2^i}` (`main.tex:487`). -/
def degreeBucket (i : ℕ) : Finset V :=
  Finset.univ.filter (fun v => 2 ^ (i - 1) ≤ G.degree v ∧ G.degree v < 2 ^ i)

/-- Bucket size `n_i = |V_i|` (`main.tex:487`). -/
def bucketSize (i : ℕ) : ℕ :=
  (degreeBucket G i).card

/-- Number of selected candidates in bucket `i`: `Y_i = ∑_{v ∈ V_i} X_v` (`main.tex:489`). -/
def bucketCandidates (i : ℕ) (cand : V → Bool) : ℝ :=
  ∑ v ∈ degreeBucket G i, if cand v then (1 : ℝ) else 0

/-- Messages charged to bucket `i`: `M_i = ∑_{v ∈ V_i} M_v` (`main.tex:561`). -/
def bucketMessages (i : ℕ) (cand : V → Bool) : ℝ :=
  ∑ v ∈ degreeBucket G i, nodeMessages G cand v

/-- Expected number of candidates in bucket `i`: `𝔼[Y_i]`. -/
noncomputable def expectedBucketCandidates (i : ℕ) : ℝ :=
  ∑' cand : V → Bool, (candidatePMF G cand).toReal * bucketCandidates G i cand

theorem mem_degreeBucket_iff (i : ℕ) (v : V) :
    v ∈ degreeBucket G i ↔ 2 ^ (i - 1) ≤ G.degree v ∧ G.degree v < 2 ^ i := by
  simp [degreeBucket]

theorem bucketSize_eq_card (i : ℕ) : bucketSize G i = (degreeBucket G i).card := by
  rfl

theorem bucketMessages_nonneg (i : ℕ) (cand : V → Bool) : 0 ≤ bucketMessages G i cand :=
  Finset.sum_nonneg fun v _ => nodeMessages_nonneg G cand v

/-- Degree buckets for distinct indices `i, j ≥ 1` are pairwise disjoint. -/
theorem degreeBucket_pairwiseDisjoint :
    (Set.Ici (1 : ℕ)).PairwiseDisjoint (degreeBucket G) := by
  intro i hi j hj hij
  change Disjoint (degreeBucket G i) (degreeBucket G j)
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_degreeBucket_iff] at hvi hvj
  have hi1 : 1 ≤ i := hi
  have hj1 : 1 ≤ j := hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : 2 ^ i ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hpow : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- On a diameter-two network, the buckets `V_1, ..., V_k` partition `V`. -/
private theorem biUnion_degreeBucket_eq_univ [DecidableEq V] (hG : G.diam = 2) :
    (Finset.Icc 1 (bucketCount (Fintype.card V))).biUnion (degreeBucket G) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_degreeBucket_iff, Finset.mem_univ, iff_true]
  have hd_pos : 0 < G.degree v := degree_pos_of_diam_eq_two hG v
  have hd_lt : G.degree v < Fintype.card V := degree_lt_card (G := G) v
  refine ⟨Nat.log 2 (G.degree v) + 1, ?_, ?_⟩
  · constructor
    · omega
    · unfold bucketCount
      exact Nat.add_le_add_right (Nat.log_mono_right hd_lt.le) 1
  · constructor
    · simpa only [Nat.add_sub_cancel] using Nat.pow_log_le_self 2 hd_pos.ne'
    · exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (G.degree v)

/-- Sum of bucket sizes equals `n` (`main.tex:659`). -/
theorem sum_bucketSize_eq_card (hG : G.diam = 2) :
    ∑ i ∈ Finset.Icc 1 (bucketCount (Fintype.card V)), bucketSize G i = Fintype.card V := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (bucketCount (Fintype.card V)) : Set ℕ)
      (degreeBucket G) := by
    intro i hi j hj hij
    exact degreeBucket_pairwiseDisjoint G (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hij
  have hcard :
      ((Finset.Icc 1 (bucketCount (Fintype.card V))).biUnion (degreeBucket G)).card =
        ∑ i ∈ Finset.Icc 1 (bucketCount (Fintype.card V)), (degreeBucket G i).card :=
    Finset.card_biUnion hdisj
  rw [biUnion_degreeBucket_eq_univ G hG, Finset.card_univ] at hcard
  simpa only [bucketSize_eq_card] using hcard.symm

/-- Total messages decompose across the degree buckets: `M^{entire} = ∑_{i=1}^k M_i`. -/
theorem sum_bucketMessages_eq_totalMessages (hG : G.diam = 2) (cand : V → Bool) :
    ∑ i ∈ Finset.Icc 1 (bucketCount (Fintype.card V)), bucketMessages G i cand =
      totalMessages G cand := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (bucketCount (Fintype.card V)) : Set ℕ)
      (degreeBucket G) := by
    intro i hi j hj hij
    exact degreeBucket_pairwiseDisjoint G (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1 hij
  rw [totalMessages_eq_sum, ← biUnion_degreeBucket_eq_univ G hG, Finset.sum_biUnion hdisj]
  rfl

/-- Per-bucket message bound (`main.tex:568-574`): `M_i ≤ 2^{i+1} Y_i`. -/
theorem bucketMessages_le_two_pow_succ_mul_bucketCandidates (i : ℕ) (cand : V → Bool) :
    bucketMessages G i cand ≤ (2 : ℝ) ^ (i + 1) * bucketCandidates G i cand := by
  unfold bucketMessages bucketCandidates
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  have hlt : G.degree v < 2 ^ i := ((mem_degreeBucket_iff G i v).mp hv).2
  have hle : (G.degree v : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast hlt.le
  cases hcv : cand v
  · simp [hcv]
  · simp only [hcv, nodeMessages_true, ↓reduceIte, mul_one, pow_succ']
    linarith

/-- Linearity of expectation for `Y_i` (`main.tex:502-505`):
`𝔼[Y_i] = ∑_{v ∈ V_i} p_v`. -/
theorem expectedBucketCandidates_eq_sum (i : ℕ) :
    expectedBucketCandidates G i = ∑ v ∈ degreeBucket G i, candidateProb (G.degree v) := by
  classical
  unfold expectedBucketCandidates bucketCandidates
  rw [tsum_fintype]
  simp_rw [candidatePMF_eq_pi]
  let score : V → Bool → ℝ := fun v b => if v ∈ degreeBucket G i ∧ b = true then 1 else 0
  have hsum_eq : ∀ cand : V → Bool,
      (∑ v ∈ degreeBucket G i, if cand v = true then (1 : ℝ) else 0) =
        ∑ v : V, score v (cand v) := by
    intro cand
    rw [← Finset.sum_filter]
    have h1 : ∑ v : V, score v (cand v) =
        ∑ v ∈ Finset.univ.filter (fun v => v ∈ degreeBucket G i ∧ cand v = true), (1 : ℝ) := by
      simp [score]
    rw [h1]
    congr 1
    ext v
    simp
  simp_rw [hsum_eq]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum
    (fun v => Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v))) score]
  have hterm : ∀ v : V,
      (∑ b : Bool,
          (Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v)) b).toReal * score v b) =
        if v ∈ degreeBucket G i then candidateProb (G.degree v) else 0 := by
    intro v
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ degreeBucket G i <;>
      simp [score, hv, coin_candidateProbUnit_toReal]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Lemma 1 (`bound of Y_i`, `main.tex:495-526`): for every `i ≥ 2`,
`𝔼[Y_i] ≤ 3 i n_i / 2^i`. -/
theorem lemma_bound_of_Yi {i : ℕ} (hi : 2 ≤ i) :
    expectedBucketCandidates G i ≤
      3 * (i : ℝ) * (bucketSize G i : ℝ) / (2 : ℝ) ^ i := by
  rw [expectedBucketCandidates_eq_sum]
  have hterm : ∀ v ∈ degreeBucket G i,
      candidateProb (G.degree v) ≤ 3 * (i : ℝ) / (2 : ℝ) ^ i := by
    intro v hv
    obtain ⟨hlo, hhi⟩ := (mem_degreeBucket_iff G i v).mp hv
    have hd_pos : 0 < G.degree v := lt_of_lt_of_le (Nat.two_pow_pos (i - 1)) hlo
    rw [candidateProb_of_pos hd_pos]
    have hlog : Real.logb 2 (G.degree v : ℝ) ≤ (i : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast hhi.le
    have hlo_r : (2 : ℝ) ^ (i - 1) ≤ (G.degree v : ℝ) := by exact_mod_cast hlo
    have hnum_nonneg : 0 ≤ 1 + Real.logb 2 (G.degree v : ℝ) := by
      have : 0 ≤ Real.logb 2 (G.degree v : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hd_pos)
      linarith
    have hstep1 :
        (1 + Real.logb 2 (G.degree v : ℝ)) / (G.degree v : ℝ) ≤
          (1 + (i : ℝ)) / (2 : ℝ) ^ (i - 1) :=
      div_le_div₀ (by linarith) (by linarith) (by positivity) hlo_r
    have hpow_split : (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) := by
      have hi1 : i = (i - 1) + 1 := by omega
      conv_lhs => rw [hi1, pow_succ']
    have hi_r : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hstep2 : (1 + (i : ℝ)) / (2 : ℝ) ^ (i - 1) ≤ 3 * (i : ℝ) / (2 : ℝ) ^ i := by
      rw [hpow_split, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (i - 1) := by positivity
      nlinarith
    exact hstep1.trans hstep2
  calc
    ∑ v ∈ degreeBucket G i, candidateProb (G.degree v)
      ≤ ∑ _v ∈ degreeBucket G i, (3 * (i : ℝ) / (2 : ℝ) ^ i) := Finset.sum_le_sum hterm
    _ = (bucketSize G i : ℝ) * (3 * (i : ℝ) / (2 : ℝ) ^ i) := by
        simp [bucketSize_eq_card, Finset.sum_const, nsmul_eq_mul]
    _ = 3 * (i : ℝ) * (bucketSize G i : ℝ) / (2 : ℝ) ^ i := by ring

end Bucketing

/-! ### Chernoff Bound (`main.tex:605-608`) and Bucket Case Analysis (`main.tex:586-721`) -/

section Concentration

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem five_sub_six_log_six_le : 5 - 6 * Real.log 6 ≤ -(6 * Real.log 2) := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp5 : Real.exp 5 ≤ (3 : ℝ) ^ 6 := by
    calc
      Real.exp 5 = Real.exp ((5 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 5 := Real.exp_nat_mul 1 5
      _ ≤ 3 ^ 5 := by gcongr
      _ ≤ 3 ^ 6 := by norm_num
  have hlog3 : (5 : ℝ) ≤ 6 * Real.log 3 := by
    have h1 : (5 : ℝ) ≤ Real.log ((3 : ℝ) ^ 6) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr hexp5
    rw [Real.log_pow] at h1
    simpa only [Nat.cast_ofNat] using h1
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

/-- Multiplicative Chernoff bound (`main.tex:605-608`): for any subset `S ⊆ V` and any `R ≥ 6 μ`,
where `μ = ∑_{v ∈ S} p_v` is the mean number of candidates in `S`,
`Pr[∑_{v ∈ S} X_v ≥ R] ≤ 2^{-R}`. Proved directly from
`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`. -/
theorem chernoff_six_mean (S : Finset V) {R : ℝ}
    (hR : 6 * (∑ v ∈ S, candidateProb (G.degree v)) ≤ R) :
    ((candidatePMF G).toOuterMeasure
      {cand | R ≤ ∑ v ∈ S, if cand v then (1 : ℝ) else 0}).toReal ≤ (2 : ℝ) ^ (-R) := by
  classical
  let p : V → PMF Bool := fun v => Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v))
  let score : V → Bool → ℝ := fun v b => if v ∈ S ∧ b = true then 1 else 0
  have hscore : ∀ v b, b ∈ (p v).support → score v b ∈ Set.Icc (0 : ℝ) 1 := by
    intro v b _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean_eq :
      (∑ v : V, ∑ b : Bool, (p v b).toReal * score v b) =
        ∑ v ∈ S, candidateProb (G.degree v) := by
    have hterm : ∀ v : V,
        (∑ b : Bool, (p v b).toReal * score v b) =
          if v ∈ S then candidateProb (G.degree v) else 0 := by
      intro v
      rw [Fintype.sum_bool]
      by_cases hv : v ∈ S <;> simp [p, score, hv, coin_candidateProbUnit_toReal]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have hmean_nonneg : 0 ≤ ∑ v ∈ S, candidateProb (G.degree v) :=
    Finset.sum_nonneg fun v _ => candidateProb_nonneg (G.degree v)
  have hR_nonneg : 0 ≤ R := by linarith
  have hμ : ∑ v : V, ∑ b : Bool, (p v b).toReal * score v b ≤ R / 6 := by
    rw [hmean_eq]
    linarith
  have hchernoff := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p score hscore
    (μ := R / 6) (δ := 5) hμ (by norm_num)
  have hset :
      {cand : V → Bool | R ≤ ∑ v ∈ S, if cand v then (1 : ℝ) else 0} =
        {cand : V → Bool | (1 + (5 : ℝ)) * (R / 6) ≤ ∑ v : V, score v (cand v)} := by
    ext cand
    have hmul : (1 + (5 : ℝ)) * (R / 6) = R := by ring
    have hsum : (∑ v ∈ S, if cand v then (1 : ℝ) else 0) = ∑ v : V, score v (cand v) := by
      rw [← Finset.sum_filter]
      have h1 : ∑ v : V, score v (cand v) =
          ∑ v ∈ Finset.univ.filter (fun v => v ∈ S ∧ cand v = true), (1 : ℝ) := by
        simp [score]
      rw [h1]
      congr 1
      ext v
      simp
    simp only [Set.mem_ofPred_eq, hmul, hsum]
  rw [candidatePMF_eq_pi, hset]
  refine hchernoff.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  have hconst : 5 - (1 + (5 : ℝ)) * Real.log (1 + 5) ≤ -(6 * Real.log 2) := by
    simpa only [show (1 : ℝ) + 5 = 6 by norm_num] using five_sub_six_log_six_le
  have hmul_le :
      (R / 6) * (5 - (1 + (5 : ℝ)) * Real.log (1 + 5)) ≤ (R / 6) * (-(6 * Real.log 2)) :=
    mul_le_mul_of_nonneg_left hconst (by linarith)
  linarith

private theorem two_rpow_neg_six_logb {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-(6 * Real.logb 2 (n : ℝ))) = 1 / (n : ℝ) ^ 6 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm 6 (Real.logb 2 (n : ℝ)),
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hn_pos,
    show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

private theorem two_rpow_neg_le_inv_pow_six {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (hR : 6 * Real.logb 2 (n : ℝ) ≤ R) :
    (2 : ℝ) ^ (-R) ≤ 1 / (n : ℝ) ^ 6 := by
  rw [← two_rpow_neg_six_logb hn]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Case I (`i = 1`, `main.tex:586-592`): bucket `V_1` has `d_v = 1`, so `M_1 ≤ 2 n`
deterministically. -/
theorem case_one_bucketMessages_le (cand : V → Bool) :
    bucketMessages G 1 cand ≤ 2 * (Fintype.card V : ℝ) := by
  have hle_bucket : bucketMessages G 1 cand ≤ 2 * (bucketSize G 1 : ℝ) := by
    unfold bucketMessages
    calc
      ∑ v ∈ degreeBucket G 1, nodeMessages G cand v
        ≤ ∑ _v ∈ degreeBucket G 1, (2 : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hlo, hhi⟩ := (mem_degreeBucket_iff G 1 v).mp hv
          have hd1 : G.degree v = 1 := by omega
          cases hcv : cand v <;> simp [hcv, hd1]
      _ = 2 * (bucketSize G 1 : ℝ) := by
          simp [bucketSize_eq_card, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (bucketSize G 1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (degreeBucket G 1))
  linarith

/-- Case II bucket index set `ℐ = {i ∈ {2, ..., k} | 𝔼[Y_i] ≥ log₂ n}` (`main.tex:597,640`). -/
noncomputable def heavyBuckets : Finset ℕ :=
  (Finset.Icc 2 (bucketCount (Fintype.card V))).filter
    (fun i => Real.logb 2 (Fintype.card V : ℝ) ≤ expectedBucketCandidates G i)

/-- Case III bucket index set `𝒥 = {i ∈ {2, ..., k} | 𝔼[Y_i] < log₂ n}` (`main.tex:673,694`). -/
noncomputable def lightBuckets : Finset ℕ :=
  (Finset.Icc 2 (bucketCount (Fintype.card V))).filter
    (fun i => expectedBucketCandidates G i < Real.logb 2 (Fintype.card V : ℝ))

/-- Case II per-bucket tail (`main.tex:597-636`): for `i ∈ ℐ`,
`Pr[M_i ≥ 36 i n_i] ≤ 1 / n^6`. -/
theorem case_two_single_bucket_prob (hG : G.diam = 2) {i : ℕ} (hi : i ∈ heavyBuckets G) :
    ((candidatePMF G).toOuterMeasure
      {cand | 36 * (i : ℝ) * (bucketSize G i : ℝ) ≤ bucketMessages G i cand}).toReal ≤
      1 / (Fintype.card V : ℝ) ^ 6 := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hi_mem := Finset.mem_filter.mp hi
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi_mem.1).1
  have hlog_le : Real.logb 2 (Fintype.card V : ℝ) ≤ expectedBucketCandidates G i := hi_mem.2
  have hlemma1 : expectedBucketCandidates G i ≤
      3 * (i : ℝ) * (bucketSize G i : ℝ) / (2 : ℝ) ^ i := lemma_bound_of_Yi G hi2
  let R : ℝ := 6 * (3 * (i : ℝ) * (bucketSize G i : ℝ) / (2 : ℝ) ^ i)
  have hR_ge_six_mean : 6 * (∑ v ∈ degreeBucket G i, candidateProb (G.degree v)) ≤ R := by
    rw [← expectedBucketCandidates_eq_sum]
    dsimp only [R]
    linarith
  have hR_ge_six_log : 6 * Real.logb 2 (Fintype.card V : ℝ) ≤ R := by
    dsimp only [R]
    linarith
  have hsub :
      {cand : V → Bool | 36 * (i : ℝ) * (bucketSize G i : ℝ) ≤ bucketMessages G i cand} ⊆
        {cand : V → Bool | R ≤ ∑ v ∈ degreeBucket G i, if cand v then (1 : ℝ) else 0} := by
    intro cand hcand
    simp only [Set.mem_ofPred_eq] at hcand ⊢
    have hM := bucketMessages_le_two_pow_succ_mul_bucketCandidates G i cand
    have hmul : (2 : ℝ) ^ (i + 1) * R = 36 * (i : ℝ) * (bucketSize G i : ℝ) := by
      dsimp only [R]
      rw [pow_succ']
      have hpow_ne : (2 : ℝ) ^ i ≠ 0 := by positivity
      field_simp [hpow_ne]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    have hle : (2 : ℝ) ^ (i + 1) * R ≤ (2 : ℝ) ^ (i + 1) * bucketCandidates G i cand := by
      linarith
    exact le_of_mul_le_mul_left hle hpos
  calc
    ((candidatePMF G).toOuterMeasure
        {cand | 36 * (i : ℝ) * (bucketSize G i : ℝ) ≤ bucketMessages G i cand}).toReal
      ≤ ((candidatePMF G).toOuterMeasure
          {cand | R ≤ ∑ v ∈ degreeBucket G i, if cand v then (1 : ℝ) else 0}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hsub
    _ ≤ (2 : ℝ) ^ (-R) := chernoff_six_mean G (degreeBucket G i) hR_ge_six_mean
    _ ≤ 1 / (Fintype.card V : ℝ) ^ 6 := two_rpow_neg_le_inv_pow_six (by omega) hR_ge_six_log

/-- Case II union bound (`main.tex:640-671`, accounting for `k ≤ log₂ n + 1`):
`Pr[∑_{i ∈ ℐ} M_i ≥ 36 n (log₂ n + 1)] ≤ 1 / n^5`. -/
theorem case_two_sum_prob (hG : G.diam = 2) :
    ((candidatePMF G).toOuterMeasure
      {cand | 36 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ) + 1) ≤
        ∑ i ∈ heavyBuckets G, bucketMessages G i cand}).toReal ≤
      1 / (Fintype.card V : ℝ) ^ 5 := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.logb 2 (Fintype.card V : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  have hbound_sum :
      (∑ i ∈ heavyBuckets G, 36 * (i : ℝ) * (bucketSize G i : ℝ)) ≤
        36 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ) + 1) := by
    have hk_le : (bucketCount (Fintype.card V) : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) + 1 := by
      have hsub := bucketCount_sub_one_le_logb (by omega : 1 ≤ Fintype.card V)
      have h1 : 1 ≤ bucketCount (Fintype.card V) := by unfold bucketCount; omega
      have hcast : ((bucketCount (Fintype.card V) - 1 : ℕ) : ℝ) =
          (bucketCount (Fintype.card V) : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      linarith
    have hstep1 :
        (∑ i ∈ heavyBuckets G, 36 * (i : ℝ) * (bucketSize G i : ℝ)) ≤
          ∑ i ∈ heavyBuckets G,
            36 * (Real.logb 2 (Fintype.card V : ℝ) + 1) * (bucketSize G i : ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le_k : (i : ℝ) ≤ (bucketCount (Fintype.card V) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      have hni : (0 : ℝ) ≤ (bucketSize G i : ℝ) := by positivity
      have hi_le : (i : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) + 1 := hi_le_k.trans hk_le
      nlinarith
    have hsub_icc : heavyBuckets G ⊆ Finset.Icc 1 (bucketCount (Fintype.card V)) := by
      intro i hi
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
    have hsum_ni : (∑ i ∈ heavyBuckets G, (bucketSize G i : ℝ)) ≤ (Fintype.card V : ℝ) := by
      have hle_nat : ∑ i ∈ heavyBuckets G, bucketSize G i ≤
          ∑ i ∈ Finset.Icc 1 (bucketCount (Fintype.card V)), bucketSize G i :=
        Finset.sum_le_sum_of_subset hsub_icc
      rw [sum_bucketSize_eq_card G hG] at hle_nat
      exact_mod_cast hle_nat
    calc
      ∑ i ∈ heavyBuckets G, 36 * (i : ℝ) * (bucketSize G i : ℝ)
        ≤ ∑ i ∈ heavyBuckets G,
            36 * (Real.logb 2 (Fintype.card V : ℝ) + 1) * (bucketSize G i : ℝ) := hstep1
      _ = 36 * (Real.logb 2 (Fintype.card V : ℝ) + 1) *
            ∑ i ∈ heavyBuckets G, (bucketSize G i : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 36 * (Real.logb 2 (Fintype.card V : ℝ) + 1) * (Fintype.card V : ℝ) := by
          exact mul_le_mul_of_nonneg_left hsum_ni (by positivity)
      _ = 36 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ) + 1) := by ring
  have hsub_event :
      {cand : V → Bool |
          36 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ) + 1) ≤
            ∑ i ∈ heavyBuckets G, bucketMessages G i cand} ⊆
        ⋃ i ∈ heavyBuckets G,
          {cand : V → Bool | 36 * (i : ℝ) * (bucketSize G i : ℝ) ≤ bucketMessages G i cand} := by
    intro cand hcand
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hcand ⊢
    by_contra hall
    push Not at hall
    rcases (heavyBuckets G).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty] at hcand
      have hpos : 0 < 36 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ) + 1) := by
        positivity
      linarith
    · have hlt : (∑ i ∈ heavyBuckets G, bucketMessages G i cand) <
          ∑ i ∈ heavyBuckets G, 36 * (i : ℝ) * (bucketSize G i : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne hall
      linarith
  have hcard_le : (heavyBuckets G).card ≤ Fintype.card V := by
    calc
      (heavyBuckets G).card ≤ (Finset.Icc 2 (bucketCount (Fintype.card V))).card :=
        Finset.card_filter_le _ _
      _ = bucketCount (Fintype.card V) - 1 := by
        rw [Nat.card_Icc]
        unfold bucketCount
        omega
      _ ≤ Fintype.card V := bucketCount_sub_one_le_self (by omega)
  calc
    ((candidatePMF G).toOuterMeasure
        {cand | 36 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ) + 1) ≤
          ∑ i ∈ heavyBuckets G, bucketMessages G i cand}).toReal
      ≤ ((candidatePMF G).toOuterMeasure
          (⋃ i ∈ heavyBuckets G,
            {cand | 36 * (i : ℝ) * (bucketSize G i : ℝ) ≤ bucketMessages G i cand})).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hsub_event
    _ ≤ ∑ i ∈ heavyBuckets G,
          ((candidatePMF G).toOuterMeasure
            {cand | 36 * (i : ℝ) * (bucketSize G i : ℝ) ≤ bucketMessages G i cand}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le (candidatePMF G) _ _
    _ ≤ ∑ _i ∈ heavyBuckets G, (1 / (Fintype.card V : ℝ) ^ 6) :=
        Finset.sum_le_sum fun i hi => case_two_single_bucket_prob G hG hi
    _ = ((heavyBuckets G).card : ℝ) * (1 / (Fintype.card V : ℝ) ^ 6) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 6) := by
        gcongr
    _ = 1 / (Fintype.card V : ℝ) ^ 5 := by
        have hne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hne]

/-- Case III per-bucket tail (`main.tex:673-691`): for `i ∈ 𝒥`,
`Pr[M_i ≥ 6 · 2^{i+1} log₂ n] ≤ 1 / n^6`. -/
theorem case_three_single_bucket_prob (hG : G.diam = 2) {i : ℕ} (hi : i ∈ lightBuckets G) :
    ((candidatePMF G).toOuterMeasure
      {cand | 6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ) ≤
        bucketMessages G i cand}).toReal ≤
      1 / (Fintype.card V : ℝ) ^ 6 := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hlt_log : expectedBucketCandidates G i < Real.logb 2 (Fintype.card V : ℝ) :=
    (Finset.mem_filter.mp hi).2
  have hR_ge : 6 * (∑ v ∈ degreeBucket G i, candidateProb (G.degree v)) ≤
      6 * Real.logb 2 (Fintype.card V : ℝ) := by
    rw [← expectedBucketCandidates_eq_sum]
    linarith
  have hsub :
      {cand : V → Bool |
          6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ) ≤
            bucketMessages G i cand} ⊆
        {cand : V → Bool |
          6 * Real.logb 2 (Fintype.card V : ℝ) ≤
            ∑ v ∈ degreeBucket G i, if cand v then (1 : ℝ) else 0} := by
    intro cand hcand
    simp only [Set.mem_ofPred_eq] at hcand ⊢
    have hM := bucketMessages_le_two_pow_succ_mul_bucketCandidates G i cand
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    have hle : (2 : ℝ) ^ (i + 1) * (6 * Real.logb 2 (Fintype.card V : ℝ)) ≤
        (2 : ℝ) ^ (i + 1) * bucketCandidates G i cand := by
      linarith
    exact le_of_mul_le_mul_left hle hpos
  calc
    ((candidatePMF G).toOuterMeasure
        {cand | 6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ) ≤
          bucketMessages G i cand}).toReal
      ≤ ((candidatePMF G).toOuterMeasure
          {cand | 6 * Real.logb 2 (Fintype.card V : ℝ) ≤
            ∑ v ∈ degreeBucket G i, if cand v then (1 : ℝ) else 0}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hsub
    _ ≤ (2 : ℝ) ^ (-(6 * Real.logb 2 (Fintype.card V : ℝ))) :=
        chernoff_six_mean G (degreeBucket G i) hR_ge
    _ = 1 / (Fintype.card V : ℝ) ^ 6 := two_rpow_neg_six_logb (by omega)

private theorem sum_two_pow_succ_add_four (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, (2 : ℝ) ^ (i + 1)) + 4 = (2 : ℝ) ^ (k + 2) := by
  induction k with
  | zero =>
    simp
    norm_num
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hpow : (2 : ℝ) ^ (k + 1 + 2) = (2 : ℝ) ^ (k + 1 + 1) + (2 : ℝ) ^ (k + 2) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, show k + 1 + 1 = k + 2 by omega, pow_succ']
      ring
    linarith

/-- Case III union bound (`main.tex:694-719`):
`Pr[∑_{i ∈ 𝒥} M_i ≥ 48 n log₂ n] ≤ 1 / n^5`. -/
theorem case_three_sum_prob (hG : G.diam = 2) :
    ((candidatePMF G).toOuterMeasure
      {cand | 48 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
        ∑ i ∈ lightBuckets G, bucketMessages G i cand}).toReal ≤
      1 / (Fintype.card V : ℝ) ^ 5 := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 (Fintype.card V : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hgeom :
      (∑ i ∈ lightBuckets G, (2 : ℝ) ^ (i + 1)) ≤ 8 * (Fintype.card V : ℝ) := by
    have hsub_icc : lightBuckets G ⊆ Finset.Icc 1 (bucketCount (Fintype.card V)) := by
      intro i hi
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
    have hle1 : (∑ i ∈ lightBuckets G, (2 : ℝ) ^ (i + 1)) ≤
        ∑ i ∈ Finset.Icc 1 (bucketCount (Fintype.card V)), (2 : ℝ) ^ (i + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ => by positivity
    have hle2 : (∑ i ∈ Finset.Icc 1 (bucketCount (Fintype.card V)), (2 : ℝ) ^ (i + 1)) ≤
        (2 : ℝ) ^ (bucketCount (Fintype.card V) + 2) := by
      linarith [sum_two_pow_succ_add_four (bucketCount (Fintype.card V))]
    have hpow_le : (2 : ℝ) ^ (bucketCount (Fintype.card V) + 2) ≤ 8 * (Fintype.card V : ℝ) := by
      have hk1 : 1 ≤ bucketCount (Fintype.card V) := by unfold bucketCount; omega
      have hspec : (2 : ℝ) ^ (bucketCount (Fintype.card V) - 1) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (bucketCount_spec (by omega : 1 ≤ Fintype.card V)).1
      have hsplit : (2 : ℝ) ^ (bucketCount (Fintype.card V) + 2) =
          8 * (2 : ℝ) ^ (bucketCount (Fintype.card V) - 1) := by
        rw [show bucketCount (Fintype.card V) + 2 = (bucketCount (Fintype.card V) - 1) + 3 by omega,
          pow_add]
        norm_num
        ring
      linarith
    exact hle1.trans (hle2.trans hpow_le)
  have hbound_sum :
      (∑ i ∈ lightBuckets G, 6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ)) ≤
        48 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) := by
    have hrew :
        (∑ i ∈ lightBuckets G, 6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ)) =
          (6 * Real.logb 2 (Fintype.card V : ℝ)) *
            ∑ i ∈ lightBuckets G, (2 : ℝ) ^ (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    calc
      (6 * Real.logb 2 (Fintype.card V : ℝ)) * ∑ i ∈ lightBuckets G, (2 : ℝ) ^ (i + 1)
        ≤ (6 * Real.logb 2 (Fintype.card V : ℝ)) * (8 * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 48 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) := by ring
  have hsub_event :
      {cand : V → Bool |
          48 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
            ∑ i ∈ lightBuckets G, bucketMessages G i cand} ⊆
        ⋃ i ∈ lightBuckets G,
          {cand : V → Bool |
            6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ) ≤
              bucketMessages G i cand} := by
    intro cand hcand
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hcand ⊢
    by_contra hall
    push Not at hall
    rcases (lightBuckets G).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty] at hcand
      have hpos : 0 < 48 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) := by
        positivity
      linarith
    · have hlt : (∑ i ∈ lightBuckets G, bucketMessages G i cand) <
          ∑ i ∈ lightBuckets G, 6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne hall
      linarith
  have hcard_le : (lightBuckets G).card ≤ Fintype.card V := by
    calc
      (lightBuckets G).card ≤ (Finset.Icc 2 (bucketCount (Fintype.card V))).card :=
        Finset.card_filter_le _ _
      _ = bucketCount (Fintype.card V) - 1 := by
        rw [Nat.card_Icc]
        unfold bucketCount
        omega
      _ ≤ Fintype.card V := bucketCount_sub_one_le_self (by omega)
  calc
    ((candidatePMF G).toOuterMeasure
        {cand | 48 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
          ∑ i ∈ lightBuckets G, bucketMessages G i cand}).toReal
      ≤ ((candidatePMF G).toOuterMeasure
          (⋃ i ∈ lightBuckets G,
            {cand | 6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ) ≤
              bucketMessages G i cand})).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hsub_event
    _ ≤ ∑ i ∈ lightBuckets G,
          ((candidatePMF G).toOuterMeasure
            {cand | 6 * (2 : ℝ) ^ (i + 1) * Real.logb 2 (Fintype.card V : ℝ) ≤
              bucketMessages G i cand}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le (candidatePMF G) _ _
    _ ≤ ∑ _i ∈ lightBuckets G, (1 / (Fintype.card V : ℝ) ^ 6) :=
        Finset.sum_le_sum fun i hi => case_three_single_bucket_prob G hG hi
    _ = ((lightBuckets G).card : ℝ) * (1 / (Fintype.card V : ℝ) ^ 6) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 6) := by
        gcongr
    _ = 1 / (Fintype.card V : ℝ) ^ 5 := by
        have hne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
        field_simp [hne]

/-- Decomposition of total messages across Case I (`i = 1`), Case II (`ℐ`), and Case III (`𝒥`)
(`main.tex:725-731`): `M^{entire} = M_1 + M' + M''`. -/
theorem totalMessages_eq_case_sum (hG : G.diam = 2) (cand : V → Bool) :
    totalMessages G cand =
      bucketMessages G 1 cand +
        (∑ i ∈ heavyBuckets G, bucketMessages G i cand) +
        (∑ i ∈ lightBuckets G, bucketMessages G i cand) := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hk1 : 1 ≤ bucketCount (Fintype.card V) := by unfold bucketCount; omega
  rw [← sum_bucketMessages_eq_totalMessages G hG cand]
  have hsplit1 : Finset.Icc 1 (bucketCount (Fintype.card V)) =
      insert 1 (Finset.Icc 2 (bucketCount (Fintype.card V))) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit1, Finset.sum_insert (by simp)]
  have hdisj : Disjoint (heavyBuckets G) (lightBuckets G) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    linarith
  have hunion : heavyBuckets G ∪ lightBuckets G = Finset.Icc 2 (bucketCount (Fintype.card V)) := by
    ext i
    simp only [Finset.mem_union, heavyBuckets, lightBuckets, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (Real.logb 2 (Fintype.card V : ℝ)) (expectedBucketCandidates G i) with
        hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  rw [← hunion, Finset.sum_union hdisj, add_assoc]

private theorem toOuterMeasure_toReal_union_le {α : Type*} (p : PMF α) (s t : Set α) :
    (p.toOuterMeasure (s ∪ t)).toReal ≤
      (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal := by
  have h1 : p.toOuterMeasure (s ∪ t) ≤ p.toOuterMeasure s + p.toOuterMeasure t :=
    MeasureTheory.measure_union_le s t
  have hs : p.toOuterMeasure s ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p s
  have ht : p.toOuterMeasure t ≠ ⊤ := Cslib.Probability.PMF.toOuterMeasure_ne_top p t
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs, ht⟩) h1
  rwa [ENNReal.toReal_add hs ht] at h2

/-- Combined high-probability message tail for every diameter-two network (`main.tex:724-741`):
`Pr[M^{entire} ≥ 84 n log₂ n + 38 n] ≤ 2 / n^5`. -/
theorem totalMessages_tail_explicit (hG : G.diam = 2) :
    ((candidatePMF G).toOuterMeasure
      {cand | 84 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) +
          38 * (Fintype.card V : ℝ) ≤ totalMessages G cand}).toReal ≤
      2 / (Fintype.card V : ℝ) ^ 5 := by
  let A : Set (V → Bool) :=
    {cand | 36 * (Fintype.card V : ℝ) * (Real.logb 2 (Fintype.card V : ℝ) + 1) ≤
      ∑ i ∈ heavyBuckets G, bucketMessages G i cand}
  let B : Set (V → Bool) :=
    {cand | 48 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
      ∑ i ∈ lightBuckets G, bucketMessages G i cand}
  have hsub :
      {cand : V → Bool |
          84 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) +
            38 * (Fintype.card V : ℝ) ≤ totalMessages G cand} ⊆ A ∪ B := by
    intro cand hcand
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B] at hcand ⊢
    by_contra hnot
    push Not at hnot
    have h1 := case_one_bucketMessages_le G cand
    have hdecomp := totalMessages_eq_case_sum G hG cand
    linarith [hnot.1, hnot.2]
  calc
    ((candidatePMF G).toOuterMeasure
        {cand | 84 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) +
          38 * (Fintype.card V : ℝ) ≤ totalMessages G cand}).toReal
      ≤ ((candidatePMF G).toOuterMeasure (A ∪ B)).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hsub
    _ ≤ ((candidatePMF G).toOuterMeasure A).toReal +
          ((candidatePMF G).toOuterMeasure B).toReal :=
        toOuterMeasure_toReal_union_le (candidatePMF G) A B
    _ ≤ 1 / (Fintype.card V : ℝ) ^ 5 + 1 / (Fintype.card V : ℝ) ^ 5 :=
        add_le_add (case_two_sum_prob G hG) (case_three_sum_prob G hG)
    _ = 2 / (Fintype.card V : ℝ) ^ 5 := by ring

/-- Theorem 2 (`main.tex:545-553`), explicit universal form for every diameter-two network
(`n ≥ 3`): `Pr[M^{entire} ≥ 122 n log₂ n] ≤ 1 / n^4`. -/
theorem totalMessages_tail_all_diam_two (hG : G.diam = 2) :
    ((candidatePMF G).toOuterMeasure
      {cand | 122 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
        totalMessages G cand}).toReal ≤
      1 / (Fintype.card V : ℝ) ^ 4 := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hlog_ge_one : 1 ≤ Real.logb 2 (Fintype.card V : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast (by omega : 2 ≤ Fintype.card V)
  have hsub :
      {cand : V → Bool |
          122 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
            totalMessages G cand} ⊆
        {cand : V → Bool |
          84 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) +
            38 * (Fintype.card V : ℝ) ≤ totalMessages G cand} := by
    intro cand hcand
    simp only [Set.mem_ofPred_eq] at hcand ⊢
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    nlinarith
  have hprob_le : 2 / (Fintype.card V : ℝ) ^ 5 ≤ 1 / (Fintype.card V : ℝ) ^ 4 := by
    have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < (Fintype.card V : ℝ)) 4]
  exact ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hsub).trans
    (totalMessages_tail_explicit G hG)).trans hprob_le

/-- Theorem 2 (`main.tex:545-553, 736`) with the paper's exact constant `85 n log₂ n` for large
enough `n` (`n ≥ 2 ^ 38`): `Pr[M^{entire} ≥ 85 n log₂ n] ≤ 1 / n^4`. -/
theorem totalMessages_tail_85 (hG : G.diam = 2) (hn : 2 ^ 38 ≤ Fintype.card V) :
    ((candidatePMF G).toOuterMeasure
      {cand | 85 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
        totalMessages G cand}).toReal ≤
      1 / (Fintype.card V : ℝ) ^ 4 := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hlog_ge : (38 : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
      show (38 : ℝ) = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hn
  have hsub :
      {cand : V → Bool |
          85 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
            totalMessages G cand} ⊆
        {cand : V → Bool |
          84 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) +
            38 * (Fintype.card V : ℝ) ≤ totalMessages G cand} := by
    intro cand hcand
    simp only [Set.mem_ofPred_eq] at hcand ⊢
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := by positivity
    nlinarith
  have hprob_le : 2 / (Fintype.card V : ℝ) ^ 5 ≤ 1 / (Fintype.card V : ℝ) ^ 4 := by
    have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by linarith : (0 : ℝ) < (Fintype.card V : ℝ)) 4]
  exact ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hsub).trans
    (totalMessages_tail_explicit G hG)).trans hprob_le

end Concentration

/-! ### Theorem 2 (Asymptotic Form) and Theorem 1 (`main:theorem`, `main.tex:415-417`) -/

section MainTheorems

universe u

/-- Theorem 2 (`main.tex:545-553`): there exist `C > 0` and `N₀` (e.g. `C = 85`, `N₀ = 2 ^ 38`,
and also `C = 122`, `N₀ = 3`) such that for every finite diameter-two network of size `n ≥ N₀`,
`Pr[M^{entire} ≥ C n log₂ n] ≤ 1 / n^4`. -/
theorem message_complexity_whp :
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → G.diam = 2 →
          ((candidatePMF G).toOuterMeasure
            {cand | C * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
              totalMessages G cand}).toReal ≤
            1 / (Fintype.card V : ℝ) ^ 4 :=
  ⟨85, by norm_num, 2 ^ 38, fun G _ hn hG => totalMessages_tail_85 G hG hn⟩

/-- Monotonicity of candidate probability on positive degrees: for `1 ≤ d ≤ n`,
`candidateProb n ≤ candidateProb d`. -/
theorem candidateProb_antitone {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    candidateProb n ≤ candidateProb d := by
  by_cases hd1 : d = 1
  · subst hd1
    have hp1 : candidateProb 1 = 1 := by simp [candidateProb_of_pos (by norm_num : 0 < 1)]
    rw [hp1]
    exact candidateProb_le_one n
  · have hd2 : 2 ≤ d := by omega
    have hn_pos : 0 < n := by omega
    rw [candidateProb_of_pos hn_pos, candidateProb_of_pos (by omega)]
    have hd_r : (0 : ℝ) < (d : ℝ) := by positivity
    have hn_r : (0 : ℝ) < (n : ℝ) := by positivity
    have hnd_ge : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [one_le_div hd_r]
      exact_mod_cast hdn
    have hln_le : Real.log ((n : ℝ) / (d : ℝ)) ≤ (n : ℝ) / (d : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlogb_nd :
        Real.logb 2 ((n : ℝ) / (d : ℝ)) ≤ 2 * ((n : ℝ) / (d : ℝ) - 1) := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have hnonneg : 0 ≤ (n : ℝ) / (d : ℝ) - 1 := sub_nonneg.mpr hnd_ge
      nlinarith
    have hlogd_ge_one : 1 ≤ Real.logb 2 (d : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hd_r, Real.rpow_one]
      exact_mod_cast hd2
    have hdiff : Real.logb 2 (n : ℝ) - Real.logb 2 (d : ℝ) ≤
        (1 + Real.logb 2 (d : ℝ)) * ((n : ℝ) / (d : ℝ) - 1) := by
      rw [← Real.logb_div hn_r.ne' hd_r.ne']
      have hnonneg : 0 ≤ (n : ℝ) / (d : ℝ) - 1 := sub_nonneg.mpr hnd_ge
      nlinarith
    rw [div_le_div_iff₀ hn_r hd_r]
    have hmul := mul_le_mul_of_nonneg_left hdiff hd_r.le
    have hsimp : (d : ℝ) * ((1 + Real.logb 2 (d : ℝ)) * ((n : ℝ) / (d : ℝ) - 1)) =
        (1 + Real.logb 2 (d : ℝ)) * ((n : ℝ) - (d : ℝ)) := by
      field_simp [hd_r.ne']
    linarith

/-- High-probability correctness failure bound for Algorithm 1 (`main.tex:412-413`): on any
diameter-two network, the probability that zero candidates are selected is at most `1 / (e · n)`. -/
theorem prob_no_candidate_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.diam = 2) :
    ((candidatePMF G).toOuterMeasure {cand | ∀ v : V, cand v = false}).toReal ≤
      1 / (Real.exp 1 * (Fintype.card V : ℝ)) := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  have hprod_enn :
      (candidatePMF G).toOuterMeasure {cand | ∀ v : V, cand v = false} =
        ∏ v : V,
          (Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v))).toOuterMeasure
            {b | b = false} := by
    rw [candidatePMF_eq_pi]
    exact Cslib.Probability.PMF.toOuterMeasure_pi_forall
      (fun v => Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v)))
      (fun _ => {b : Bool | b = false})
  have hsingle : ∀ v : V,
      ((Cslib.Probability.PMF.coin (candidateProbUnit (G.degree v))).toOuterMeasure
        {b | b = false}).toReal = 1 - candidateProb (G.degree v) := by
    intro v
    have hset : ({b : Bool | b = false} : Set Bool) = {false} := by
      ext b
      simp
    rw [hset, PMF.toOuterMeasure_apply_singleton, coin_candidateProbUnit_toReal]
    simp
  have hprod_real :
      ((candidatePMF G).toOuterMeasure {cand | ∀ v : V, cand v = false}).toReal =
        ∏ v : V, (1 - candidateProb (G.degree v)) := by
    rw [hprod_enn, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun v _ => hsingle v
  rw [hprod_real]
  have hle_exp_prod :
      (∏ v : V, (1 - candidateProb (G.degree v))) ≤
        ∏ v : V, Real.exp (-candidateProb (G.degree v)) := by
    refine Finset.prod_le_prod₀ (fun v _ => ?_) (fun v _ => ?_)
    · linarith [candidateProb_le_one (G.degree v)]
    · linarith [Real.add_one_le_exp (-candidateProb (G.degree v))]
  have hsum_ge :
      1 + Real.log (Fintype.card V : ℝ) ≤ ∑ v : V, candidateProb (G.degree v) := by
    have hterm : ∀ v : V, candidateProb (Fintype.card V) ≤ candidateProb (G.degree v) := fun v =>
      candidateProb_antitone (degree_pos_of_diam_eq_two hG v) (degree_lt_card (G := G) v).le
    have hsum1 :
        (Fintype.card V : ℝ) * candidateProb (Fintype.card V) ≤
          ∑ v : V, candidateProb (G.degree v) := by
      calc
        (Fintype.card V : ℝ) * candidateProb (Fintype.card V)
          = ∑ _v : V, candidateProb (Fintype.card V) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v : V, candidateProb (G.degree v) := Finset.sum_le_sum fun v _ => hterm v
    have hcancel :
        (Fintype.card V : ℝ) * candidateProb (Fintype.card V) =
          1 + Real.logb 2 (Fintype.card V : ℝ) := by
      rw [candidateProb_of_pos (by omega)]
      have hne : (Fintype.card V : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hlog_le_logb : Real.log (Fintype.card V : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      have hlog_nonneg : 0 ≤ Real.log (Fintype.card V : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
      have hlog2_le_one : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      nlinarith
    linarith
  calc
    ∏ v : V, (1 - candidateProb (G.degree v))
      ≤ ∏ v : V, Real.exp (-candidateProb (G.degree v)) := hle_exp_prod
    _ = Real.exp (∑ v : V, -candidateProb (G.degree v)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ v : V, candidateProb (G.degree v))) := by rw [Finset.sum_neg_distrib]
    _ ≤ Real.exp (-(1 + Real.log (Fintype.card V : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (Real.exp 1 * (Fintype.card V : ℝ)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log (by positivity), ← mul_inv, one_div]

private theorem main_theorem_of_tail {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (id : V → ℕ) (hG : G.diam = 2) (hid : Function.Injective id)
    {C : ℝ}
    (htail :
      ((candidatePMF G).toOuterMeasure
        {cand | C * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
          totalMessages G cand}).toReal ≤
        1 / (Fintype.card V : ℝ) ^ 4) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      ((candidatePMF G).toOuterMeasure
        {cand |
          SolvesLeaderElectionIn
              ((leaderElectionProtocol V).statusAt G (fun v => (id v, cand v))) 2 ∧
            ((leaderElectionProtocol V).totalMessagesUpTo G (fun v => (id v, cand v)) 2 : ℝ) ≤
              C * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ)}).toReal := by
  have hcard : 3 ≤ Fintype.card V := three_le_card_of_diam_eq_two hG
  let Good : Set (V → Bool) :=
    {cand |
      SolvesLeaderElectionIn
          ((leaderElectionProtocol V).statusAt G (fun v => (id v, cand v))) 2 ∧
        ((leaderElectionProtocol V).totalMessagesUpTo G (fun v => (id v, cand v)) 2 : ℝ) ≤
          C * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ)}
  let Bad₁ : Set (V → Bool) := {cand | ∀ v : V, cand v = false}
  let Bad₂ : Set (V → Bool) :=
    {cand | C * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤ totalMessages G cand}
  have hcompl_sub : Goodᶜ ⊆ Bad₁ ∪ Bad₂ := by
    intro cand hcand
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, not_and_or, Set.mem_union,
      Bad₁, Bad₂] at hcand ⊢
    rcases hcand with hno_le | hmsg
    · left
      rw [leaderElectionProtocol_solves_iff G id cand hG hid] at hno_le
      push Not at hno_le
      intro v
      exact Bool.eq_false_iff.mpr (hno_le v)
    · right
      rw [leaderElectionProtocol_totalMessages G id cand le_rfl] at hmsg
      linarith
  have hbad_le : ((candidatePMF G).toOuterMeasure Goodᶜ).toReal ≤ 1 / (Fintype.card V : ℝ) := by
    have hsum :
        1 / (Real.exp 1 * (Fintype.card V : ℝ)) + 1 / (Fintype.card V : ℝ) ^ 4 ≤
          1 / (Fintype.card V : ℝ) := by
      have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
      have hexp : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
      have h1 : 1 / (Real.exp 1 * (Fintype.card V : ℝ)) ≤ 1 / (2 * (Fintype.card V : ℝ)) := by
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : 1 / (Fintype.card V : ℝ) ^ 4 ≤ 1 / (2 * (Fintype.card V : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hpow : (Fintype.card V : ℝ) ^ 4 = (Fintype.card V : ℝ) ^ 3 * (Fintype.card V : ℝ) := by
          ring
        have hcube : (2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 :=
          (by norm_num : (2 : ℝ) ≤ 3 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hn3 3)
        nlinarith
      have hhalf :
          1 / (2 * (Fintype.card V : ℝ)) + 1 / (2 * (Fintype.card V : ℝ)) =
            1 / (Fintype.card V : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      linarith
    calc
      ((candidatePMF G).toOuterMeasure Goodᶜ).toReal
        ≤ ((candidatePMF G).toOuterMeasure (Bad₁ ∪ Bad₂)).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_mono (candidatePMF G) hcompl_sub
      _ ≤ ((candidatePMF G).toOuterMeasure Bad₁).toReal +
            ((candidatePMF G).toOuterMeasure Bad₂).toReal :=
          toOuterMeasure_toReal_union_le (candidatePMF G) Bad₁ Bad₂
      _ ≤ 1 / (Real.exp 1 * (Fintype.card V : ℝ)) + 1 / (Fintype.card V : ℝ) ^ 4 :=
          add_le_add (prob_no_candidate_le G hG) htail
      _ ≤ 1 / (Fintype.card V : ℝ) := hsum
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (candidatePMF G) Good
  linarith

/-- Theorem 1 (`main:theorem`, `main.tex:415-417`), explicit universal form for every diameter-two
network (`n ≥ 3`): Algorithm 1 elects a unique leader in `2` rounds while sending at most
`122 n log₂ n` messages, with probability at least `1 - 1 / n`. -/
theorem main_theorem_explicit {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hG : G.diam = 2) (hid : Function.Injective id) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      ((candidatePMF G).toOuterMeasure
        {cand |
          SolvesLeaderElectionIn
              ((leaderElectionProtocol V).statusAt G (fun v => (id v, cand v))) 2 ∧
            ((leaderElectionProtocol V).totalMessagesUpTo G (fun v => (id v, cand v)) 2 : ℝ) ≤
              122 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ)}).toReal :=
  main_theorem_of_tail G id hG hid (totalMessages_tail_all_diam_two G hG)

/-- Theorem 1 (`main:theorem`, `main.tex:415-417`) with the paper's exact message constant
`85 n log₂ n` for `n ≥ 2 ^ 38`: Algorithm 1 elects a unique leader in `2` rounds while sending at
most `85 n log₂ n` messages, with probability at least `1 - 1 / n`. -/
theorem main_theorem_85 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (id : V → ℕ) (hG : G.diam = 2) (hn : 2 ^ 38 ≤ Fintype.card V) (hid : Function.Injective id) :
    1 - 1 / (Fintype.card V : ℝ) ≤
      ((candidatePMF G).toOuterMeasure
        {cand |
          SolvesLeaderElectionIn
              ((leaderElectionProtocol V).statusAt G (fun v => (id v, cand v))) 2 ∧
            ((leaderElectionProtocol V).totalMessagesUpTo G (fun v => (id v, cand v)) 2 : ℝ) ≤
              85 * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ)}).toReal :=
  main_theorem_of_tail G id hG hid (totalMessages_tail_85 G hG hn)

/-- Theorem 1 (`main:theorem`, `main.tex:415-417`): Algorithm 1 elects a leader in `O(1)` rounds
with high probability (`≥ 1 - 1 / n^c`, `c ≥ 1`), while sending `O(n log n)` messages. -/
theorem main_theorem :
    ∃ (T : ℕ) (C c : ℝ), 0 < C ∧ 1 ≤ c ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ),
        G.diam = 2 → Function.Injective id →
          1 - 1 / (Fintype.card V : ℝ) ^ c ≤
            ((candidatePMF G).toOuterMeasure
              {cand |
                SolvesLeaderElectionIn
                    ((leaderElectionProtocol V).statusAt G (fun v => (id v, cand v))) T ∧
                  ((leaderElectionProtocol V).totalMessagesUpTo G
                      (fun v => (id v, cand v)) T : ℝ) ≤
                    C * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ)}).toReal := by
  refine ⟨2, 122, 1, by norm_num, le_rfl, fun G _ id hG hid => ?_⟩
  simpa only [Real.rpow_one] using main_theorem_explicit G id hG hid

end MainTheorems

end Papers.arxiv_2604_18029
