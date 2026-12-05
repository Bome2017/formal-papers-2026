module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.AsynchronizationSeries
public import Papers.arxiv_2607_24578.AsynchronizationProbability
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Asynchronization Probability Series Analysis, Convolution Normalization, and Discrepancy Witnesses

Formalizes the infinite-series normalization, endpoint behavior, deterministic ACK delay
specialization, Bernoulli-coupling antitonicity, Weierstrass $M$-test joint continuity, and
scaling-factor counterexamples for Section IV, Theorems 1 and 2 (`\label{eq:Bob_Ack_time_pdf}`,
`\label{eq:T_prime_pdf}`, `\label{Lemma:P_async}`, `\label{eq:theorem_Pasy_exact_G}`) of Mohsen
Abedi, Ahmed Badawy, and Amr Mohamed, *Communication Security via Temporal Dependency*
(`arXiv:2607.24578v1`), proved under standard Lean axioms.

## Main declarations

* `hasSum_bobAckTimePmf`, `summable_bobAckTimePmf`, `tsum_bobAckTimePmf`: unit normalization
  $\sum_{T=0}^\infty f_{\mathrm{B}}^{\mathrm{exact}}(T) = 1$ for $1 \le N$ and
  $P_{\mathrm{B}} \in (0, 1]$.
* `tsum_bobAckTimePdfPaper`, `one_lt_tsum_bobAckTimePdfPaper`,
  `bobAckTimePdfPaper_ne_bobAckTimePmf_colocated`: exact over-normalization
  $\sum_{T=0}^\infty f_{\mathrm{B}}^{\mathrm{paper}}(T) = \frac{2^N}{2^N - 1} > 1$ and concrete
  co-located Rayleigh-fading discrepancy witness at $N = 2, T = 2$.
* `hasSum_aliceStopDist_bobAckTimePmf`, `summable_aliceStopDist_bobAckTimePmf`,
  `tsum_aliceStopDist_bobAckTimePmf`: Cauchy-product unit normalization of Alice's stopping-time
  distribution $f_{\mathrm{A}} = f_{\mathrm{B}}^{\mathrm{exact}} * f_{\mathrm{ACK}}$.
* `asyncProbExact_nonneg`, `asyncProbExact_le_one`, `asyncProbExact_zero`, `asyncProbExact_one`,
  `asyncProbExact_pos`, `asyncProbExact_deterministicAck`, `asyncProbPaper_deterministicAck`:
  sharp $[0, 1]$ bounds, boundary values at $P_{\mathrm{E}} \in \{0, 1\}$, strict positivity on
  $[0, 1)$, and deterministic ACK delay specialization.
* `asyncProbPaper_zero`, `one_lt_asyncProbPaper_zero`,
  `one_lt_asyncProbPaper_rayleigh_counterexample`: exact value $\frac{2^N}{2^N - 1} > 1$ of
  `asyncProbPaper` at $P_{\mathrm{E}} = 0$ and a concrete strictly positive co-located
  Rayleigh-fading witness exceeding $1$.
* `antitoneOn_condAsyncProb`, `antitoneOn_asyncProbExact`, `antitoneOn_asyncProbPaper`,
  `continuousOn_asyncProbExact`, `continuousOn_asyncProbPaper`: antitonicity in
  $P_{\mathrm{E}} \in [0, 1]$ and joint continuity on $(0, 1] \times [0, 1]$.

## Source correspondence

* Section IV, Theorem 1 (`\label{Lemma_Bob_Ack_time_pdf}`, `\label{eq:Bob_Ack_time_pdf}`) &
  `\label{eq:T_prime_pdf}`: `hasSum_bobAckTimePmf`, `summable_bobAckTimePmf`,
  `tsum_bobAckTimePmf`, `tsum_bobAckTimePdfPaper`, `one_lt_tsum_bobAckTimePdfPaper`,
  `bobAckTimePdfPaper_ne_bobAckTimePmf_colocated`, `hasSum_aliceStopDist_bobAckTimePmf`,
  `summable_aliceStopDist_bobAckTimePmf`, `tsum_aliceStopDist_bobAckTimePmf`.
* Section IV, Theorem 2 (`\label{Lemma:P_async}`, `\label{eq:theorem_Pasy_exact_G}`):
  `asyncProbExact_nonneg`, `asyncProbExact_le_one`, `asyncProbExact_zero`, `asyncProbExact_one`,
  `asyncProbExact_pos`, `asyncProbExact_deterministicAck`, `asyncProbPaper_deterministicAck`,
  `asyncProbPaper_zero`, `one_lt_asyncProbPaper_zero`,
  `one_lt_asyncProbPaper_rayleigh_counterexample`, `antitoneOn_condAsyncProb`,
  `antitoneOn_asyncProbExact`, `antitoneOn_asyncProbPaper`, `continuousOn_asyncProbExact`,
  `continuousOn_asyncProbPaper`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Filter Matrix
open scoped BigOperators Topology

/-! ### 1. Bob's Decoding-Time PMF Normalization and Paper Discrepancy -/

section BobAckTimeAnalysis

private lemma two_pow_sub_one_pos' {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
  linarith

private lemma bobJointRankPmf_nonneg' {N T M : ℕ} {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1) :
    0 ≤ bobJointRankPmf N pB T M := by
  have h1pB : 0 ≤ 1 - pB := sub_nonneg.mpr hpB.2
  rw [bobJointRankPmf_def]
  exact mul_nonneg (mul_nonneg (rankProbPsi_nonneg _ _ _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpB.1 _)) (pow_nonneg h1pB _)))
    (div_nonneg hpB.1 (by norm_num))

private lemma bobAckTimePmf_eq_sum {N : ℕ} (hN : 1 ≤ N) (pB : ℝ) (T : ℕ) :
    bobAckTimePmf N pB T = ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M := by
  rw [bobAckTimePmf_def]
  by_cases hNT : N ≤ T
  · rw [ite_eq_left ⟨hN, hNT⟩]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    exact bobF1Exact_mul_bobF2_mul_bobF3 (le_trans hN (Finset.mem_Icc.mp hM).1) N T pB
  · rw [ite_eq_right (fun h ↦ hNT h.2), Finset.Icc_eq_empty hNT, Finset.sum_empty]

private lemma bobAckTimePmf_nonneg' {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1)
    (T : ℕ) : 0 ≤ bobAckTimePmf N pB T := by
  rw [bobAckTimePmf_eq_sum hN]
  exact Finset.sum_nonneg fun M _ ↦ bobJointRankPmf_nonneg' hpB

/-- Exact infinite-series normalization $\sum_{T=0}^\infty f_{\mathrm{B}}^{\mathrm{exact}}(T) = 1$
for $1 \le N$ and $P_{\mathrm{B}} \in (0, 1]$. -/
theorem hasSum_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    HasSum (bobAckTimePmf N pB) 1 :=
  (hasSum_bobJointRankPmf hN hpB).congr fun _ ↦
    Finset.sum_congr rfl fun T _ ↦ (bobAckTimePmf_eq_sum hN pB T).symm

/-- Summability of Bob's exact full-rank decoding-time PMF for $1 \le N$ and
$P_{\mathrm{B}} \in (0, 1]$. -/
theorem summable_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    Summable (bobAckTimePmf N pB) :=
  (hasSum_bobAckTimePmf hN hpB).summable

/-- Exact unit sum $\sum_{T=0}^\infty f_{\mathrm{B}}^{\mathrm{exact}}(T) = 1$ for $1 \le N$ and
$P_{\mathrm{B}} \in (0, 1]$. -/
theorem tsum_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    ∑' T : ℕ, bobAckTimePmf N pB T = 1 :=
  (hasSum_bobAckTimePmf hN hpB).tsum_eq

/-- Exact total mass of the paper's printed decoding-time expression
(`\label{eq:Bob_Ack_time_pdf}`): $\sum_{T=0}^\infty f_{\mathrm{B}}^{\mathrm{paper}}(T) =
\frac{2^N}{2^N - 1}$ for $1 \le N$ and $P_{\mathrm{B}} \in (0, 1]$. -/
theorem tsum_bobAckTimePdfPaper {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    ∑' T : ℕ, bobAckTimePdfPaper N pB T = (2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1) := by
  simp_rw [bobAckTimePdfPaper_eq_mul_exact]
  rw [tsum_mul_left, tsum_bobAckTimePmf hN hpB, mul_one]

/-- Over-normalization of the paper's printed decoding-time expression:
$1 < \sum_{T=0}^\infty f_{\mathrm{B}}^{\mathrm{paper}}(T)$ for every $1 \le N$ and
$P_{\mathrm{B}} \in (0, 1]$. -/
theorem one_lt_tsum_bobAckTimePdfPaper {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    1 < ∑' T : ℕ, bobAckTimePdfPaper N pB T := by
  rw [tsum_bobAckTimePdfPaper hN hpB, one_lt_div (two_pow_sub_one_pos' hN)]
  linarith

/-- Concrete co-located Rayleigh-fading discrepancy witness at $N = 2, T = 2$: for
$\alpha = P = \Omega_{\mathrm{B}} = \sigma^2 = R_t = 1$, $P_{\mathrm{B}} = e^{-1} \in (0, 1)$
and $f_{\mathrm{B}}^{\mathrm{paper}}(2) \ne f_{\mathrm{B}}^{\mathrm{exact}}(2)$. -/
theorem bobAckTimePdfPaper_ne_bobAckTimePmf_colocated :
    ∃ (α P ΩB σSq Rt : ℝ),
      0 < α ∧ α ≤ 1 ∧ 0 < P ∧ 0 < ΩB ∧ 0 ≤ σSq ∧ 0 ≤ Rt ∧
      let pB := packetSuccessColocated α P ΩB σSq Rt
      pB ∈ Set.Ioo 0 1 ∧
      bobAckTimePdfPaper 2 pB 2 ≠ bobAckTimePmf 2 pB 2 := by
  refine ⟨1, 1, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, zero_lt_one, zero_le_one,
    zero_le_one, ?_⟩
  dsimp only
  have hpB_pos : 0 < packetSuccessColocated 1 1 1 1 1 :=
    packetSuccessColocated_pos 1 1 1 ⟨zero_lt_one, le_rfl⟩ zero_le_one
  have hpB_lt : packetSuccessColocated 1 1 1 1 1 < 1 := by
    rw [packetSuccessColocated_one_alloc, Real.exp_lt_one_iff]
    have hsinr : 0 < sinrThreshold 1 := sinrThreshold_pos zero_lt_one
    linarith
  have hpmf_pos : 0 < bobAckTimePmf 2 (packetSuccessColocated 1 1 1 1 1) 2 := by
    rw [bobAckTimePmf_eq_sum (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      bobJointRankPmf_def, rankProbPsi_def]
    have hphi : 0 < rankCountPhi 1 2 1 := rankCountPhi_pos le_rfl (by decide)
    have hinv : 0 < ((2 : ℝ) ^ (1 * 2))⁻¹ := inv_pos.mpr (by positivity)
    have hhalf : 0 < packetSuccessColocated 1 1 1 1 1 / 2 := half_pos hpB_pos
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
    exact mul_pos (mul_pos (mul_pos hinv hphi) (pow_pos hpB_pos _)) hhalf
  refine ⟨⟨hpB_pos, hpB_lt⟩, ?_⟩
  rw [bobAckTimePdfPaper_eq_mul_exact]
  have hfac : ((2 : ℝ) ^ (2 : ℕ) / ((2 : ℝ) ^ (2 : ℕ) - 1)) = 4 / 3 := by norm_num
  rw [hfac]
  linarith

end BobAckTimeAnalysis

/-! ### 2. Alice's Stopping-Time Convolution Normalization -/

section AliceStoppingConvolution

private def rangeSigmaEquivProd : (Σ n : ℕ, Finset.range (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun x :=
    ⟨x.1 + x.2, ⟨x.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right x.1 x.2))⟩⟩
  left_inv := by
    rintro ⟨n, ⟨u, hu⟩⟩
    have hu_le : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    ext
    · dsimp
      exact Nat.add_sub_of_le hu_le
    · simp
  right_inv := by
    rintro ⟨u, v⟩
    ext <;> simp

private lemma hasSum_cauchy_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) :
    HasSum (aliceStopDist f g) (a * b) := by
  have hprod : HasSum (fun x : ℕ × ℕ ↦ f x.1 * g x.2) (a * b) :=
    hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf0 hg0)
  have hsig :
      HasSum ((fun x : ℕ × ℕ ↦ f x.1 * g x.2) ∘ rangeSigmaEquivProd) (a * b) :=
    (Equiv.hasSum_iff rangeSigmaEquivProd).mpr hprod
  refine hsig.sigma fun t ↦ ?_
  have hfin := hasSum_fintype fun c : Finset.range (t + 1) ↦
    ((fun x : ℕ × ℕ ↦ f x.1 * g x.2) ∘ rangeSigmaEquivProd) ⟨t, c⟩
  convert hfin using 1
  dsimp only [Function.comp_apply, rangeSigmaEquivProd, Equiv.coe_fn_mk]
  rw [Finset.sum_coe_sort (Finset.range (t + 1)) (fun u ↦ f u * g (t - u)),
    aliceStopDist_def]

/-- Cauchy-product unit normalization $\sum_{t=0}^\infty f_{\mathrm{A}}(t) = 1$ for Alice's
stopping-time distribution $f_{\mathrm{A}} = f_{\mathrm{B}}^{\mathrm{exact}} * f_{\mathrm{ACK}}$
whenever $1 \le N$, $P_{\mathrm{B}} \in (0, 1]$, and $f_{\mathrm{ACK}}$ is a PMF on $\mathbb{N}$. -/
theorem hasSum_aliceStopDist_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    HasSum (aliceStopDist (bobAckTimePmf N pB) fAck) 1 := by
  have h := hasSum_cauchy_of_nonneg (hasSum_bobAckTimePmf hN hpB) hfAck1
    (bobAckTimePmf_nonneg' hN ⟨hpB.1.le, hpB.2⟩) hfAck0
  simpa only [mul_one] using h

/-- Summability of Alice's stopping-time distribution
$f_{\mathrm{A}} = f_{\mathrm{B}}^{\mathrm{exact}} * f_{\mathrm{ACK}}$. -/
theorem summable_aliceStopDist_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    Summable (aliceStopDist (bobAckTimePmf N pB) fAck) :=
  (hasSum_aliceStopDist_bobAckTimePmf hN hpB hfAck0 hfAck1).summable

/-- Exact unit sum $\sum_{t=0}^\infty f_{\mathrm{A}}(t) = 1$ of Alice's stopping-time
distribution. -/
theorem tsum_aliceStopDist_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    ∑' t : ℕ, aliceStopDist (bobAckTimePmf N pB) fAck t = 1 :=
  (hasSum_aliceStopDist_bobAckTimePmf hN hpB hfAck0 hfAck1).tsum_eq

end AliceStoppingConvolution

/-! ### 3. Unconditional Asynchronization Series Bounds, Endpoints, and Counterexample -/

section AsyncSeriesProperties

private def asyncOuterTerm (N : ℕ) (pB pE : ℝ) (fAck : ℕ → ℝ) (T' : ℕ) : ℝ :=
  ∑ T ∈ Finset.Icc N T', fAck (T' - T) *
    ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M

private lemma asyncOuterTerm_nonneg {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (T' : ℕ) :
    0 ≤ asyncOuterTerm N pB pE fAck T' := by
  rw [asyncOuterTerm]
  refine Finset.sum_nonneg fun T _ ↦ mul_nonneg (hfAck0 _) ?_
  refine Finset.sum_nonneg fun M _ ↦
    mul_nonneg (bobJointRankPmf_nonneg' hpB) (condAsyncProb_nonneg hN hpE T' M)

private lemma asyncOuterTerm_le_aliceStopDist {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (T' : ℕ) :
    asyncOuterTerm N pB pE fAck T' ≤ aliceStopDist (bobAckTimePmf N pB) fAck T' := by
  rw [asyncOuterTerm, aliceStopDist_def]
  have hstep1 :
      (∑ T ∈ Finset.Icc N T', fAck (T' - T) *
        ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M) ≤
      ∑ T ∈ Finset.Icc N T', bobAckTimePmf N pB T * fAck (T' - T) := by
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hinner :
        (∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M) ≤
          bobAckTimePmf N pB T := by
      rw [bobAckTimePmf_eq_sum hN]
      refine Finset.sum_le_sum fun M hM ↦ ?_
      have hNM := (Finset.mem_Icc.mp hM).1
      exact mul_le_of_le_one_right (bobJointRankPmf_nonneg' hpB)
        (condAsyncProb_le_one hN hNM hpE)
    rw [mul_comm (bobAckTimePmf N pB T)]
    exact mul_le_mul_of_nonneg_left hinner (hfAck0 _)
  refine hstep1.trans_eq ?_
  have hsub : Finset.Icc N T' ⊆ Finset.range (T' + 1) := by
    intro T hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hT).2)
  refine Finset.sum_subset hsub fun T hT hnot ↦ ?_
  have hTN : T < N := by
    simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hT hnot
    omega
  rw [bobAckTimePmf_of_lt pB hTN, zero_mul]

/-- Nonnegativity of `asyncProbExact` for $1 \le N$, $P_{\mathrm{B}}, P_{\mathrm{E}} \in [0, 1]$,
and nonnegative ACK weights $f_{\mathrm{ACK}}$. -/
theorem asyncProbExact_nonneg {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) :
    0 ≤ asyncProbExact N pB pE fAck := by
  rw [asyncProbExact_def]
  exact tsum_nonneg fun T' ↦ asyncOuterTerm_nonneg hN hpB hpE hfAck0 T'

/-- Sharp upper bound `asyncProbExact N pB pE fAck ≤ 1` for $1 \le N$,
$P_{\mathrm{B}}, P_{\mathrm{E}} \in [0, 1]$, and any ACK-delay PMF $f_{\mathrm{ACK}}$. -/
theorem asyncProbExact_le_one {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    asyncProbExact N pB pE fAck ≤ 1 := by
  rcases eq_or_lt_of_le hpB.1 with rfl | hpB_pos
  · have hzero : asyncProbExact N 0 pE fAck = 0 := by
      rw [asyncProbExact_def]
      have hterm0 : ∀ T' : ℕ,
          (∑ T ∈ Finset.Icc N T', fAck (T' - T) *
            ∑ M ∈ Finset.Icc N T, bobJointRankPmf N 0 T M * condAsyncProb N pE T' M) = 0 := by
        intro T'
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        suffices h :
            (∑ M ∈ Finset.Icc N T, bobJointRankPmf N 0 T M * condAsyncProb N pE T' M) = 0 by
          rw [h, mul_zero]
        refine Finset.sum_eq_zero fun M _ ↦ ?_
        simp [bobJointRankPmf_def]
      simp_rw [hterm0, tsum_zero]
    rw [hzero]
    exact zero_le_one
  · have hpB_Ioc : pB ∈ Set.Ioc 0 1 := ⟨hpB_pos, hpB.2⟩
    have hdom := summable_aliceStopDist_bobAckTimePmf hN hpB_Ioc hfAck0 hfAck1
    have hsum : Summable (asyncOuterTerm N pB pE fAck) :=
      Summable.of_nonneg_of_le (asyncOuterTerm_nonneg hN hpB hpE hfAck0)
        (asyncOuterTerm_le_aliceStopDist hN hpB hpE hfAck0) hdom
    rw [asyncProbExact_def]
    exact (hsum.tsum_le_tsum (asyncOuterTerm_le_aliceStopDist hN hpB hpE hfAck0) hdom).trans_eq
      (tsum_aliceStopDist_bobAckTimePmf hN hpB_Ioc hfAck0 hfAck1)

/-- At zero eavesdropper reception probability $P_{\mathrm{E}} = 0$,
`asyncProbExact N pB 0 fAck = 1` for $1 \le N$, $P_{\mathrm{B}} \in (0, 1]$, and any ACK PMF. -/
theorem asyncProbExact_zero {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    asyncProbExact N pB 0 fAck = 1 := by
  rw [asyncProbExact_def]
  have hcongr : ∀ T' : ℕ,
      (∑ T ∈ Finset.Icc N T', fAck (T' - T) *
        ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N 0 T' M) =
      aliceStopDist (bobAckTimePmf N pB) fAck T' := by
    intro T'
    have hinner : ∀ T ∈ Finset.Icc N T',
        (∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N 0 T' M) =
          bobAckTimePmf N pB T := by
      intro T hT
      obtain ⟨hNT, hTT'⟩ := Finset.mem_Icc.mp hT
      rw [bobAckTimePmf_eq_sum hN]
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      obtain ⟨hNM, hMT⟩ := Finset.mem_Icc.mp hM
      rw [condAsyncProb_zero hN hNM (le_trans hMT hTT'), mul_one]
    have hsum1 :
        (∑ T ∈ Finset.Icc N T', fAck (T' - T) *
          ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N 0 T' M) =
        ∑ T ∈ Finset.Icc N T', bobAckTimePmf N pB T * fAck (T' - T) := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [hinner T hT, mul_comm]
    rw [hsum1, aliceStopDist_def]
    have hsub : Finset.Icc N T' ⊆ Finset.range (T' + 1) := by
      intro T hT
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hT).2)
    refine Finset.sum_subset hsub fun T hT hnot ↦ ?_
    have hTN : T < N := by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hT hnot
      omega
    rw [bobAckTimePmf_of_lt pB hTN, zero_mul]
  simp_rw [hcongr]
  exact tsum_aliceStopDist_bobAckTimePmf hN hpB hfAck0 hfAck1

/-- At unit eavesdropper reception probability $P_{\mathrm{E}} = 1$,
`asyncProbExact N pB 1 fAck = 0` for $1 \le N$. -/
theorem asyncProbExact_one {N : ℕ} (hN : 1 ≤ N) (pB : ℝ) (fAck : ℕ → ℝ) :
    asyncProbExact N pB 1 fAck = 0 := by
  rw [asyncProbExact_def]
  have hterm0 : ∀ T' : ℕ,
      (∑ T ∈ Finset.Icc N T', fAck (T' - T) *
        ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N 1 T' M) = 0 := by
    intro T'
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    suffices h :
        (∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N 1 T' M) = 0 by
      rw [h, mul_zero]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [condAsyncProb_one hN, mul_zero]
  simp_rw [hterm0, tsum_zero]

/-- Strict positivity $0 < \mathrm{asyncProbExact}(N, P_{\mathrm{B}}, P_{\mathrm{E}},
f_{\mathrm{ACK}})$ for $1 \le N$, $P_{\mathrm{B}} \in (0, 1]$, $P_{\mathrm{E}} \in [0, 1)$,
and any ACK-delay PMF $f_{\mathrm{ACK}}$ having at least one positive-probability delay. -/
theorem asyncProbExact_pos {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    {pE : ℝ} (hpE : pE ∈ Set.Ico 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (hpos : ∃ d, 0 < fAck d) :
    0 < asyncProbExact N pB pE fAck := by
  obtain ⟨d₀, hd₀⟩ := hpos
  have hpB_Icc : pB ∈ Set.Icc 0 1 := ⟨hpB.1.le, hpB.2⟩
  have hpE_Icc : pE ∈ Set.Icc 0 1 := ⟨hpE.1, hpE.2.le⟩
  have hsum : Summable (asyncOuterTerm N pB pE fAck) :=
    Summable.of_nonneg_of_le (asyncOuterTerm_nonneg hN hpB_Icc hpE_Icc hfAck0)
      (asyncOuterTerm_le_aliceStopDist hN hpB_Icc hpE_Icc hfAck0)
      (summable_aliceStopDist_bobAckTimePmf hN hpB hfAck0 hfAck1)
  have hterm_pos : 0 < asyncOuterTerm N pB pE fAck (N + d₀) := by
    rw [asyncOuterTerm]
    have hmem : N ∈ Finset.Icc N (N + d₀) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right N d₀⟩
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun T _ ↦ mul_nonneg (hfAck0 _)
      (Finset.sum_nonneg fun M _ ↦ mul_nonneg (bobJointRankPmf_nonneg' hpB_Icc)
        (condAsyncProb_nonneg hN hpE_Icc (N + d₀) M))) hmem)
    simp only [Nat.add_sub_cancel_left, Finset.Icc_self, Finset.sum_singleton]
    have hjb_pos : 0 < bobJointRankPmf N pB N N := by
      rw [bobJointRankPmf_def, rankProbPsi_def]
      have hphi : 0 < rankCountPhi (N - 1) N (N - 1) := rankCountPhi_pos le_rfl (Nat.sub_le N 1)
      have hinv : 0 < ((2 : ℝ) ^ ((N - 1) * N))⁻¹ := inv_pos.mpr (by positivity)
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (mul_pos (mul_pos hinv hphi) (pow_pos hpB.1 _)) (half_pos hpB.1)
    exact mul_pos hd₀ (mul_pos hjb_pos
      (condAsyncProb_pos hN le_rfl (Nat.le_add_right N d₀) hpE))
  rw [asyncProbExact_def]
  exact hterm_pos.trans_le
    (hsum.le_tsum (N + d₀) fun T' _ ↦ asyncOuterTerm_nonneg hN hpB_Icc hpE_Icc hfAck0 T')

/-- Deterministic ACK delay specialization ($T_{\mathrm{ack}} = d$ deterministically,
$f_{\mathrm{ACK}} = \mathbf{1}_{\{d\}}$) for `asyncProbExact`. -/
theorem asyncProbExact_deterministicAck (N d : ℕ) (pB pE : ℝ) :
    asyncProbExact N pB pE (Pi.single d 1) =
      ∑' T : ℕ, ∑ M ∈ Finset.Icc N T,
        bobJointRankPmf N pB T M * condAsyncProb N pE (T + d) M := by
  rw [asyncProbExact_def]
  let f : ℕ → ℝ := fun T' ↦ ∑ T ∈ Finset.Icc N T', (Pi.single d (1 : ℝ) : ℕ → ℝ) (T' - T) *
    ∑ M ∈ Finset.Icc N T, bobJointRankPmf N pB T M * condAsyncProb N pE T' M
  have hshift : ∑' T' : ℕ, f T' = ∑' T : ℕ, f (T + d) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun T : Function.support (fun T ↦ f (T + d)) ↦ T.1 + d)
      (fun _ _ h ↦ Subtype.ext (Nat.add_right_cancel h)) ?_ (fun _ ↦ rfl)
    intro T' hne_zero
    by_contra hnot
    apply hne_zero
    dsimp only [f]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hTT' : T ≤ T' := (Finset.mem_Icc.mp hT).2
    have hne : T' - T ≠ d := by
      intro heq
      have hfd : f (T + d) ≠ 0 := by
        have hTd : T + d = T' := by omega
        rw [hTd]
        exact hne_zero
      exact hnot ⟨⟨T, hfd⟩, by dsimp; omega⟩
    have hp0 : (Pi.single d (1 : ℝ) : ℕ → ℝ) (T' - T) = 0 :=
      Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hne 1
    rw [hp0, zero_mul]
  change ∑' T' : ℕ, f T' = _
  rw [hshift]
  refine tsum_congr fun T ↦ ?_
  dsimp only [f]
  by_cases hNT : N ≤ T
  · rw [Finset.sum_eq_single T]
    · simp
    · intro T₀ hT₀ hne
      have hT₀_le : T₀ ≤ T + d := (Finset.mem_Icc.mp hT₀).2
      have hsub : T + d - T₀ ≠ d := by omega
      have hp0 : (Pi.single d (1 : ℝ) : ℕ → ℝ) (T + d - T₀) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hsub 1
      rw [hp0, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hNT, Nat.le_add_right T d⟩))
  · have hzero_lhs :
        (∑ T₀ ∈ Finset.Icc N (T + d), (Pi.single d (1 : ℝ) : ℕ → ℝ) (T + d - T₀) *
          ∑ M ∈ Finset.Icc N T₀, bobJointRankPmf N pB T₀ M * condAsyncProb N pE (T + d) M) = 0 := by
      refine Finset.sum_eq_zero fun T₀ hT₀ ↦ ?_
      obtain ⟨hNT₀, hT₀_le⟩ := Finset.mem_Icc.mp hT₀
      have hsub : T + d - T₀ ≠ d := by omega
      have hp0 : (Pi.single d (1 : ℝ) : ℕ → ℝ) (T + d - T₀) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hsub 1
      rw [hp0, zero_mul]
    rw [hzero_lhs, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Deterministic ACK delay specialization ($T_{\mathrm{ack}} = d$ deterministically,
$f_{\mathrm{ACK}} = \mathbf{1}_{\{d\}}$) for `asyncProbPaper` ($1 \le N$). -/
theorem asyncProbPaper_deterministicAck {N : ℕ} (hN : 1 ≤ N) (d : ℕ) (pB pE : ℝ) :
    asyncProbPaper N pB pE (Pi.single d 1) =
      ∑' T : ℕ, ∑ M ∈ Finset.Icc N T,
        bobJointRankPdfPaper N pB T M * condAsyncProb N pE (T + d) M := by
  rw [asyncProbPaper_eq_mul_exact hN, asyncProbExact_deterministicAck, ← tsum_mul_left]
  refine tsum_congr fun T ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hM1 : 1 ≤ M := le_trans hN (Finset.mem_Icc.mp hM).1
  rw [bobJointRankPdfPaper_eq_mul_exact hN hM1, mul_assoc]

/-- Exact evaluation of the paper's printed asynchronization series
(`\label{eq:theorem_Pasy_exact_G}`) at zero eavesdropper reception probability
$P_{\mathrm{E}} = 0$: $P_{\mathrm{asy}}^{\mathrm{paper}} = \frac{2^N}{2^N - 1}$ for $1 \le N$,
$P_{\mathrm{B}} \in (0, 1]$, and any ACK-delay PMF $f_{\mathrm{ACK}}$. -/
theorem asyncProbPaper_zero {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    asyncProbPaper N pB 0 fAck = (2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1) := by
  rw [asyncProbPaper_eq_mul_exact hN, asyncProbExact_zero hN hpB hfAck0 hfAck1, mul_one]

/-- Over-normalization of the paper's printed asynchronization series at $P_{\mathrm{E}} = 0$:
$1 < P_{\mathrm{asy}}^{\mathrm{paper}}$ for every $1 \le N$, $P_{\mathrm{B}} \in (0, 1]$, and
ACK-delay PMF $f_{\mathrm{ACK}}$. -/
theorem one_lt_asyncProbPaper_zero {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    1 < asyncProbPaper N pB 0 fAck := by
  rw [asyncProbPaper_zero hN hpB hfAck0 hfAck1, one_lt_div (two_pow_sub_one_pos' hN)]
  linarith

/-- Concrete strictly positive co-located Rayleigh-fading counterexample showing that the paper's
printed asynchronization series `asyncProbPaper` can strictly exceed $1$ even when both
$P_{\mathrm{B}} \in (0, 1)$ and $P_{\mathrm{E}} \in (0, 1)$: for $N = 1$,
$\alpha = P = \sigma^2 = R_t = 1$, $\Omega_{\mathrm{B}} = 10$, $\Omega_{\mathrm{E}} = 1/100$,
and deterministic ACK delay $d = 1$, $P_{\mathrm{asy}}^{\mathrm{paper}} > 1$. -/
theorem one_lt_asyncProbPaper_rayleigh_counterexample :
    ∃ (N : ℕ) (α P ΩB ΩE σSq Rt : ℝ) (fAck : ℕ → ℝ),
      1 ≤ N ∧ 0 < α ∧ α ≤ 1 ∧ 0 < P ∧ 0 < ΩB ∧ 0 < ΩE ∧ 0 ≤ σSq ∧ 0 ≤ Rt ∧
      (∀ d, 0 ≤ fAck d) ∧ HasSum fAck 1 ∧
      let pB := packetSuccessColocated α P ΩB σSq Rt
      let pE := packetSuccessColocated α P ΩE σSq Rt
      pB ∈ Set.Ioo 0 1 ∧ pE ∈ Set.Ioo 0 1 ∧
      1 < asyncProbPaper N pB pE fAck := by
  let fAck : ℕ → ℝ := Pi.single 1 1
  have hfAck0 : ∀ d, 0 ≤ fAck d := fun d ↦ by
    dsimp [fAck]; by_cases hd : d = 1 <;> simp [hd]
  have hfAck1 : HasSum fAck 1 := by
    simpa [fAck] using
      (hasSum_single 1 fun d hd ↦ Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hd 1)
  refine ⟨1, 1, 1, 10, (1 / 100 : ℝ), 1, 1, fAck, le_rfl, zero_lt_one, le_rfl,
    zero_lt_one, by norm_num, by norm_num, zero_le_one, zero_le_one, hfAck0, hfAck1, ?_⟩
  dsimp only
  let pB := packetSuccessColocated 1 1 10 1 1
  let pE := packetSuccessColocated 1 1 (1 / 100 : ℝ) 1 1
  have hsinr : sinrThreshold 1 = 1 := by
    rw [sinrThreshold_def, Real.rpow_one]
    norm_num
  have hpB_eq : pB = Real.exp (- (1 / 10 : ℝ)) := by
    simp [pB, packetSuccessColocated_def, hsinr]
    norm_num
  have hpE_eq : pE = Real.exp (-100) := by
    simp [pE, packetSuccessColocated_def, hsinr]
  have hpB_pos : 0 < pB := by rw [hpB_eq]; exact Real.exp_pos _
  have hpB_lt : pB < 1 := by rw [hpB_eq, Real.exp_lt_one_iff]; norm_num
  have hpB_ge : (3 / 4 : ℝ) ≤ pB := by
    rw [hpB_eq]
    have hexp := Real.add_one_le_exp (- (1 / 10 : ℝ))
    linarith
  have hpE_pos : 0 < pE := by rw [hpE_eq]; exact Real.exp_pos _
  have hpE_le : pE ≤ 1 / 100 := by
    rw [hpE_eq, Real.exp_neg]
    have hexp : (101 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have hinv : (Real.exp 100)⁻¹ ≤ (101 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
    linarith
  have hpE_lt : pE < 1 := lt_of_le_of_lt hpE_le (by norm_num)
  have hpE_Icc : pE ∈ Set.Icc 0 1 := ⟨hpE_pos.le, hpE_lt.le⟩
  refine ⟨⟨hpB_pos, hpB_lt⟩, ⟨hpE_pos, hpE_lt⟩, ?_⟩
  rw [asyncProbPaper_deterministicAck (by decide : 1 ≤ 1)]
  let g : ℕ → ℝ := fun T ↦ ∑ M ∈ Finset.Icc 1 T,
    bobJointRankPdfPaper 1 pB T M * condAsyncProb 1 pE (T + 1) M
  have hg_nn : ∀ T, 0 ≤ g T := fun T ↦ Finset.sum_nonneg fun M hM ↦ by
    have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
    rw [bobJointRankPdfPaper_eq_mul_exact (by decide : 1 ≤ 1) hM1]
    exact mul_nonneg (mul_nonneg (by norm_num) (bobJointRankPmf_nonneg' ⟨hpB_pos.le, hpB_lt.le⟩))
      (condAsyncProb_nonneg (by decide : 1 ≤ 1) hpE_Icc (T + 1) M)
  have hg_sum : Summable g := by
    have hdom := summable_aliceStopDist_bobAckTimePmf (by decide : 1 ≤ 1) ⟨hpB_pos, hpB_lt.le⟩
      hfAck0 hfAck1
    have hsum1 : Summable (asyncOuterTerm 1 pB pE fAck) :=
      Summable.of_nonneg_of_le (asyncOuterTerm_nonneg (by decide) ⟨hpB_pos.le, hpB_lt.le⟩
        hpE_Icc hfAck0)
        (asyncOuterTerm_le_aliceStopDist (by decide) ⟨hpB_pos.le, hpB_lt.le⟩ hpE_Icc hfAck0)
        hdom
    have hshift : g = fun T ↦ ((2 : ℝ) ^ (1 : ℕ) / ((2 : ℝ) ^ (1 : ℕ) - 1)) *
        asyncOuterTerm 1 pB pE fAck (T + 1) := by
      ext T
      dsimp only [g, asyncOuterTerm, fAck]
      by_cases h1T : 1 ≤ T
      · rw [Finset.mul_sum]
        symm
        rw [Finset.sum_eq_single T]
        · simp only [Nat.add_sub_cancel_left, Pi.single_eq_same, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
          rw [bobJointRankPdfPaper_eq_mul_exact (by decide : 1 ≤ 1) hM1, mul_assoc]
        · intro T₀ _ hne
          have hsub : T + 1 - T₀ ≠ 1 := by omega
          have hp0 : (Pi.single 1 (1 : ℝ) : ℕ → ℝ) (T + 1 - T₀) = 0 :=
            Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hsub 1
          rw [hp0, zero_mul, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_Icc.mpr ⟨h1T, Nat.le_add_right T 1⟩))
      · have hT0 : T = 0 := by omega
        subst hT0
        simp
    rw [hshift]
    exact (hsum1.comp_injective (add_left_injective 1)).mul_left _
  have ht1 : pB * (1 - pE) ^ 2 ≤ g 1 := by
    dsimp only [g]
    rw [Finset.Icc_self, Finset.sum_singleton,
      bobJointRankPdfPaper_eq_mul_exact (by decide : 1 ≤ 1) le_rfl,
      bobJointRankPmf_def]
    simp only [Nat.sub_self, rankProbPsi_zero_left_zero, Nat.choose_self, Nat.cast_one,
      pow_zero, one_mul, mul_one]
    have hfac : ((2 : ℝ) ^ (1 : ℕ) / ((2 : ℝ) ^ (1 : ℕ) - 1)) * (pB / 2) = pB := by
      norm_num
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left
      (one_sub_pow_le_condAsyncProb (by decide : 1 ≤ 1) le_rfl (by decide : 1 ≤ 1 + 1) hpE_Icc)
      hpB_pos.le
  have ht2 : (pB * (1 - pB) + pB ^ 2 / 2) * (1 - pE) ^ 3 ≤ g 2 := by
    dsimp only [g]
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    have h21 : bobJointRankPdfPaper 1 pB 2 1 = pB * (1 - pB) := by
      rw [bobJointRankPdfPaper_eq_mul_exact (by decide : 1 ≤ 1) le_rfl, bobJointRankPmf_def]
      simp only [Nat.sub_self, rankProbPsi_zero_left_zero, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, one_mul, pow_one]
      norm_num
      ring
    have h22 : bobJointRankPdfPaper 1 pB 2 2 = pB ^ 2 / 2 := by
      rw [bobJointRankPdfPaper_eq_mul_exact (by decide : 1 ≤ 1) (by decide : 1 ≤ 2),
        bobJointRankPmf_def, rankProbPsi_def]
      simp only [Nat.reduceSub, rankCountPhi_zero_right, Nat.choose_self, Nat.cast_one, pow_one,
        one_mul, Nat.sub_self, pow_zero, mul_one]
      norm_num
      ring
    rw [h21, h22]
    have hc1 :=
      one_sub_pow_le_condAsyncProb (by decide : 1 ≤ 1) le_rfl (by decide : 1 ≤ 2 + 1) hpE_Icc
    have hc2 := one_sub_pow_le_condAsyncProb (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
      (by decide : 2 ≤ 2 + 1) hpE_Icc
    have hmul1 : pB * (1 - pB) * (1 - pE) ^ 3 ≤
        pB * (1 - pB) * condAsyncProb 1 pE (2 + 1) 1 :=
      mul_le_mul_of_nonneg_left hc1 (mul_nonneg hpB_pos.le (sub_nonneg.mpr hpB_lt.le))
    have hmul2 : pB ^ 2 / 2 * (1 - pE) ^ 3 ≤
        pB ^ 2 / 2 * condAsyncProb 1 pE (2 + 1) 2 :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    linarith
  have hsum_ge : g 1 + g 2 ≤ ∑' T : ℕ, g T := by
    have h2 := hg_sum.sum_le_tsum (Finset.range 3) (fun T _ ↦ hg_nn T)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
    linarith [hg_nn 0]
  have hquad : (15 / 32 : ℝ) ≤ pB * (1 - pB) + pB ^ 2 / 2 := by nlinarith
  have h1pE1 : (99 / 100 : ℝ) ≤ 1 - pE := by linarith
  have h1pE2 : (99 / 100 : ℝ) ^ 2 ≤ (1 - pE) ^ 2 := by nlinarith
  have h1pE3 : (99 / 100 : ℝ) ^ 3 ≤ (1 - pE) ^ 3 := by nlinarith
  have ht1_num : (3 / 4 : ℝ) * (99 / 100) ^ 2 ≤ g 1 := by nlinarith
  have ht2_num : (15 / 32 : ℝ) * (99 / 100) ^ 3 ≤ g 2 := by nlinarith
  linarith

end AsyncSeriesProperties

/-! ### 4. Joint Continuity via Weierstrass M-Test and Monotonicity -/

section ContinuityAndMonotonicity

private lemma continuous_asyncOuterTerm (N : ℕ) (fAck : ℕ → ℝ) (T' : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ asyncOuterTerm N p.1 p.2 fAck T') := by
  simp_rw [asyncOuterTerm, bobJointRankPmf_def, condAsyncProb_def]
  fun_prop

/-- Joint continuity of `asyncProbExact` on $(0, 1] \times [0, 1]$ for $1 \le N$ and any ACK-delay
PMF $f_{\mathrm{ACK}}$, proved via the Weierstrass $M$-test on compact slices
$[a, 1] \times [0, 1]$ ($0 < a \le 1$). -/
theorem continuousOn_asyncProbExact {N : ℕ} (hN : 1 ≤ N)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ asyncProbExact N p.1 p.2 fAck)
      (Set.Ioc 0 1 ×ˢ Set.Icc 0 1) := by
  have hslab : ∀ a : ℝ, a ∈ Set.Ioc 0 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ asyncProbExact N p.1 p.2 fAck)
        (Set.Icc a 1 ×ˢ Set.Icc 0 1) := by
    intro a ha
    let r : ℝ := 1 - a / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [ha.2]
    have hr1 : r < 1 := by dsimp [r]; linarith [ha.1]
    let b : ℕ → ℝ := fun T ↦ (2 : ℝ) ^ N * r ^ (T - 1)
    have hb0 : ∀ T, 0 ≤ b T := fun T ↦ by dsimp [b]; positivity
    have hb_sum : Summable b :=
      (summable_nat_add_iff 1).mp ((summable_geometric_of_lt_one hr0.le hr1).mul_left _)
    let M : ℕ → ℝ := aliceStopDist b fAck
    have hM_sum : Summable M := by
      have hprod : Summable (fun x : ℕ × ℕ ↦ b x.1 * fAck x.2) :=
        hb_sum.mul_of_nonneg hfAck1.summable hb0 hfAck0
      have hsig :
          Summable ((fun x : ℕ × ℕ ↦ b x.1 * fAck x.2) ∘ rangeSigmaEquivProd) :=
        (Equiv.summable_iff rangeSigmaEquivProd).mpr hprod
      refine hsig.sigma.congr fun t ↦ ?_
      dsimp only [M, Function.comp_apply, rangeSigmaEquivProd, Equiv.coe_fn_mk]
      rw [tsum_fintype, Finset.sum_coe_sort (Finset.range (t + 1)) (fun u ↦ b u * fAck (t - u)),
        aliceStopDist_def]
    have hbound : ∀ T' : ℕ, ∀ p ∈ Set.Icc a 1 ×ˢ Set.Icc 0 1,
        ‖asyncOuterTerm N p.1 p.2 fAck T'‖ ≤ M T' := by
      intro T' p hp
      rcases hp with ⟨hp1, hp2⟩
      have hp1_Icc : p.1 ∈ Set.Icc 0 1 := ⟨le_trans ha.1.le hp1.1, hp1.2⟩
      rw [Real.norm_of_nonneg (asyncOuterTerm_nonneg hN hp1_Icc hp2 hfAck0 T')]
      refine (asyncOuterTerm_le_aliceStopDist hN hp1_Icc hp2 hfAck0 T').trans ?_
      dsimp only [M]
      rw [aliceStopDist_def, aliceStopDist_def]
      refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_right ?_ (hfAck0 _)
      by_cases hNT : N ≤ T
      · rw [bobAckTimePmf_eq_sum hN]
        refine (sum_bobJointRankPmf_le_geom hN hNT hp1_Icc).trans ?_
        dsimp [b, r]
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [hp1.2]) ?_ _) (by positivity)
        linarith [hp1.1]
      · rw [bobAckTimePmf_of_lt p.1 (Nat.not_le.mp hNT)]
        exact hb0 T
    have hunif := tendstoUniformlyOn_tsum hM_sum hbound
    simp_rw [asyncProbExact_def]
    refine hunif.continuousOn (Filter.Eventually.of_forall fun s : Finset ℕ ↦ ?_).frequently
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert t s ht ih =>
      simp_rw [Finset.sum_insert ht]
      exact (continuous_asyncOuterTerm N fAck t).continuousOn.add ih
  intro p₀ hp₀
  rcases hp₀ with ⟨hp₀1, hp₀2⟩
  let a : ℝ := p₀.1 / 2
  have ha : a ∈ Set.Ioc 0 1 := ⟨half_pos hp₀1.1, by dsimp [a]; linarith [hp₀1.2]⟩
  have hsub : (Set.Ioo a 2 ×ˢ (Set.univ : Set ℝ)) ∩ (Set.Ioc 0 1 ×ˢ Set.Icc 0 1) ⊆
      Set.Icc a 1 ×ˢ Set.Icc 0 1 := by
    rintro p ⟨⟨hp1, _⟩, ⟨hp2, hp3⟩⟩
    exact ⟨⟨hp1.1.le, hp2.2⟩, hp3⟩
  have hmem_nhds : Set.Icc a 1 ×ˢ Set.Icc 0 1 ∈ 𝓝[Set.Ioc 0 1 ×ˢ Set.Icc 0 1] p₀ := by
    refine mem_nhdsWithin.mpr ⟨Set.Ioo a 2 ×ˢ (Set.univ : Set ℝ),
      isOpen_Ioo.prod isOpen_univ,
      ⟨⟨by dsimp [a]; linarith [hp₀1.1], by linarith [hp₀1.2]⟩, trivial⟩, hsub⟩
  have hp₀_mem : p₀ ∈ Set.Icc a 1 ×ˢ Set.Icc 0 1 :=
    ⟨⟨by dsimp [a]; linarith [hp₀1.1], hp₀1.2⟩, hp₀2⟩
  exact ((hslab a ha).continuousWithinAt hp₀_mem).mono_of_mem_nhdsWithin hmem_nhds

/-- Joint continuity of `asyncProbPaper` on $(0, 1] \times [0, 1]$ for $1 \le N$ and any ACK-delay
PMF $f_{\mathrm{ACK}}$. -/
theorem continuousOn_asyncProbPaper {N : ℕ} (hN : 1 ≤ N)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ asyncProbPaper N p.1 p.2 fAck)
      (Set.Ioc 0 1 ×ˢ Set.Icc 0 1) := by
  have heq : (fun p : ℝ × ℝ ↦ asyncProbPaper N p.1 p.2 fAck) =
      fun p : ℝ × ℝ ↦ ((2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1)) * asyncProbExact N p.1 p.2 fAck := by
    ext p
    exact asyncProbPaper_eq_mul_exact hN p.1 p.2 fAck
  rw [heq]
  exact continuousOn_const.mul (continuousOn_asyncProbExact hN hfAck0 hfAck1)

private def bernsteinEval (m : ℕ) (g : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * g k

private lemma bernsteinEval_mono {m : ℕ} {g₁ g₂ : ℕ → ℝ} (hg : ∀ k ≤ m, g₁ k ≤ g₂ k)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) : bernsteinEval m g₁ p ≤ bernsteinEval m g₂ p := by
  dsimp only [bernsteinEval]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hp0 : 0 ≤ p := hp.1
  have hcoeff : 0 ≤ (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by positivity
  exact mul_le_mul_of_nonneg_left (hg k hkm) hcoeff

private lemma bernsteinEval_succ (m : ℕ) (g : ℕ → ℝ) (p : ℝ) :
    bernsteinEval (m + 1) g p =
      (1 - p) * bernsteinEval m g p + p * bernsteinEval m (fun k ↦ g (k + 1)) p := by
  dsimp only [bernsteinEval]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_zero_right, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have hmid :
      (∑ k ∈ Finset.range m, ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
        (1 - p) ^ (m - k) * g (k + 1)) =
      (1 - p) * (∑ k ∈ Finset.range m, (m.choose (k + 1) : ℝ) * p ^ (k + 1) *
        (1 - p) ^ (m - (k + 1)) * g (k + 1)) +
      p * (∑ k ∈ Finset.range m, (m.choose k : ℝ) * p ^ k *
        (1 - p) ^ (m - k) * g (k + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have hpow : (1 - p) ^ (m - k) = (1 - p) ^ (m - (k + 1)) * (1 - p) := by
      have : m - k = (m - (k + 1)) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow, pow_succ]
    ring
  rw [hmid]
  rw [Finset.sum_range_succ' (fun k ↦ (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * g k),
    Finset.sum_range_succ (fun k ↦ (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) * g (k + 1))]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_zero_right, Nat.sub_zero]
  ring

private lemma antitoneOn_bernsteinEval :
    ∀ (m : ℕ) {g : ℕ → ℝ}, (∀ k < m, g (k + 1) ≤ g k) →
      AntitoneOn (bernsteinEval m g) (Set.Icc 0 1)
  | 0, g, _ => by
    intro p₁ _ p₂ _ _
    simp [bernsteinEval]
  | m + 1, g, hg => by
    have ih1 := antitoneOn_bernsteinEval m (fun k hk ↦ hg k (Nat.lt_succ_of_lt hk))
    have ih2 := antitoneOn_bernsteinEval m (g := fun k ↦ g (k + 1))
      (fun k hk ↦ hg (k + 1) (Nat.succ_lt_succ hk))
    intro p₁ hp₁ p₂ hp₂ hp12
    rw [bernsteinEval_succ, bernsteinEval_succ]
    have hA : bernsteinEval m g p₂ ≤ bernsteinEval m g p₁ := ih1 hp₁ hp₂ hp12
    have hC : bernsteinEval m (fun k ↦ g (k + 1)) p₂ ≤
        bernsteinEval m (fun k ↦ g (k + 1)) p₁ := ih2 hp₁ hp₂ hp12
    have hAC : bernsteinEval m (fun k ↦ g (k + 1)) p₁ ≤ bernsteinEval m g p₁ :=
      bernsteinEval_mono (fun k hk ↦ hg k (Nat.lt_succ_of_le hk)) hp₁
    have h1p2 : 0 ≤ 1 - p₂ := sub_nonneg.mpr hp₂.2
    have hp2_0 : 0 ≤ p₂ := hp₂.1
    nlinarith

private def stateAvoidWeight (N r' : ℕ) : ℝ :=
  if r' ≤ N - 1 then ((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1) else 0

private lemma stateAvoidWeight_nonneg {N : ℕ} (hN : 1 ≤ N) (r' : ℕ) :
    0 ≤ stateAvoidWeight N r' := by
  dsimp only [stateAvoidWeight]
  split_ifs with hr'
  · have hden : (0 : ℝ) < (2 : ℝ) ^ N - 1 := two_pow_sub_one_pos' hN
    have hle : r' ≤ N := by omega
    have hnum : (0 : ℝ) ≤ (2 : ℝ) ^ N - (2 : ℝ) ^ r' :=
      sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) hle)
    exact div_nonneg hnum hden.le
  · exact le_rfl

private lemma stateAvoidWeight_antitone {N : ℕ} (hN : 1 ≤ N) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    stateAvoidWeight N r₂ ≤ stateAvoidWeight N r₁ := by
  dsimp only [stateAvoidWeight]
  split_ifs with h2 h1
  · have hden : (0 : ℝ) < (2 : ℝ) ^ N - 1 := two_pow_sub_one_pos' hN
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact sub_le_sub_left (pow_le_pow_right₀ (by norm_num) hr) _
  · exact False.elim (h1 (le_trans hr h2))
  · have hle : r₁ ≤ N := by omega
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) hle))
      (two_pow_sub_one_pos' hN).le
  · exact le_rfl

private def extraRankAvoidProb (N kExtra rSub : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N - rSub + 1),
    rankProbPsi kExtra (N - rSub) j * stateAvoidWeight N (rSub + j)

private lemma sum_rankProbPsi_mul_eq_avg (k n : ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), rankProbPsi k n j * w j) =
      ((2 : ℝ) ^ (k * n))⁻¹ * ∑ B : Matrix (Fin k) (Fin n) (ZMod 2), w B.rank := by
  classical
  have hmaps : ∀ B ∈ (Finset.univ : Finset (Matrix (Fin k) (Fin n) (ZMod 2))),
      B.rank ∈ Finset.range (n + 1) := fun B _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Matrix.rank_le_width B).trans (by simp)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun B ↦ w B.rank), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr :
      ∑ B ∈ Finset.univ.filter (fun B : Matrix (Fin k) (Fin n) (ZMod 2) ↦ B.rank = j),
        w B.rank =
      ∑ _B ∈ Finset.univ.filter (fun B : Matrix (Fin k) (Fin n) (ZMod 2) ↦ B.rank = j),
        w j :=
    Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
  rw [hcongr, rankProbPsi_def, rankCountPhi_eq_natCard_rank, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.sum_const, nsmul_eq_mul]
  ring

private def rowSplitEquiv (k n : ℕ) :
    Matrix (Fin (k + 1)) (Fin n) (ZMod 2) ≃
      Matrix (Fin k) (Fin n) (ZMod 2) × (Fin n → ZMod 2) where
  toFun B := (Matrix.of fun i j ↦ B i.castSucc j, fun j ↦ B (Fin.last k) j)
  invFun p := Matrix.of fun i ↦ Fin.lastCases p.2 (fun i' j ↦ p.1 i' j) i
  left_inv B := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
  right_inv p := by
    ext <;> simp

private lemma rank_dropRow_le_rank {k n : ℕ} (B : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)) :
    (Matrix.of fun (i : Fin k) (j : Fin n) ↦ B i.castSucc j).rank ≤ B.rank := by
  let B' : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ B i.castSucc j
  rw [← Matrix.finrank_range_vecMulLinear, ← Matrix.finrank_range_vecMulLinear B]
  refine Submodule.finrank_mono ?_
  rintro v ⟨u, rfl⟩
  refine ⟨Fin.lastCases 0 u, ?_⟩
  ext c
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]

private lemma extraRankAvoidProb_antitone_left {N : ℕ} (hN : 1 ≤ N)
    {rSub : ℕ} (k : ℕ) :
    extraRankAvoidProb N (k + 1) rSub ≤ extraRankAvoidProb N k rSub := by
  dsimp only [extraRankAvoidProb]
  set n : ℕ := N - rSub
  let w : ℕ → ℝ := fun j ↦ stateAvoidWeight N (rSub + j)
  rw [sum_rankProbPsi_mul_eq_avg (k + 1) n w, sum_rankProbPsi_mul_eq_avg k n w]
  have hsum :
      (∑ B : Matrix (Fin (k + 1)) (Fin n) (ZMod 2), w B.rank) ≤
        (2 : ℝ) ^ n * ∑ B' : Matrix (Fin k) (Fin n) (ZMod 2), w B'.rank := by
    rw [← Equiv.sum_comp (rowSplitEquiv k n).symm]
    have hpt :
        ∀ p : Matrix (Fin k) (Fin n) (ZMod 2) × (Fin n → ZMod 2),
          w ((rowSplitEquiv k n).symm p).rank ≤ w p.1.rank := by
      intro p
      have hsub : (Matrix.of fun (i : Fin k) (j : Fin n) ↦
          ((rowSplitEquiv k n).symm p) i.castSucc j) = p.1 := by
        ext i j
        simp [rowSplitEquiv]
      have hrk : p.1.rank ≤ ((rowSplitEquiv k n).symm p).rank := by
        rw [← hsub]
        exact rank_dropRow_le_rank _
      exact stateAvoidWeight_antitone hN (Nat.add_le_add_left hrk rSub)
    refine (Finset.sum_le_sum fun p _ ↦ hpt p).trans ?_
    rw [Fintype.sum_prod_type_right]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ ((k + 1) * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ (k * n) := by
    rw [Nat.succ_mul, add_comm, pow_add]
  have hle := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((k + 1) * n)))
  rw [hpow] at hle
  convert hle using 1
  · rw [hpow]
  · rw [← mul_assoc]
    congr 1
    rw [_root_.mul_inv_rev, mul_comm, inv_mul_cancel_right₀ (by positivity)]

private def colSplitEquiv (k n : ℕ) :
    Matrix (Fin k) (Fin (n + 1)) (ZMod 2) ≃
      (Fin k → ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2) where
  toFun B := (fun i ↦ B i 0, Matrix.of fun i j ↦ B i j.succ)
  invFun p := Matrix.of fun i j ↦ Fin.cases (p.1 i) (fun j' ↦ p.2 i j') j
  left_inv B := by
    ext i j
    refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp
  right_inv p := by
    ext <;> simp

private lemma rank_le_rank_dropCol_add_one {k n : ℕ}
    (B : Matrix (Fin k) (Fin (n + 1)) (ZMod 2)) :
    B.rank ≤ (Matrix.of fun i (j : Fin n) ↦ B i j.succ).rank + 1 := by
  let B' : Matrix (Fin k) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ B i j.succ
  let c : Fin k → ZMod 2 := fun i ↦ B i 0
  rw [← Matrix.rank_transpose B, ← Matrix.rank_transpose B',
    ← Matrix.finrank_range_vecMulLinear, ← Matrix.finrank_range_vecMulLinear B'ᵀ]
  have hsub : LinearMap.range Bᵀ.vecMulLinear ≤
      LinearMap.range B'ᵀ.vecMulLinear ⊔ Submodule.span (ZMod 2) {c} := by
    rintro _ ⟨v, rfl⟩
    have hvec : Bᵀ.vecMulLinear v = B'ᵀ.vecMulLinear (fun j ↦ v j.succ) + v 0 • c := by
      ext i
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
        Matrix.transpose_apply, B', c, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply]
      ring
    rw [hvec]
    exact Submodule.add_mem_sup ⟨fun j ↦ v j.succ, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c)))
  have hle1 := Submodule.finrank_mono hsub
  have hle2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range B'ᵀ.vecMulLinear) (Submodule.span (ZMod 2) {c})
  have hle3 :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({c} : Set (Fin k → ZMod 2))) ≤ 1 := by
    by_cases hc : c = 0
    · rw [hc, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · rw [finrank_span_singleton hc]
  omega

private lemma extraRankAvoidProb_antitone_right {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) {rSub : ℕ} (hr : rSub + 1 ≤ N) :
    extraRankAvoidProb N k (rSub + 1) ≤ extraRankAvoidProb N k rSub := by
  dsimp only [extraRankAvoidProb]
  set n : ℕ := N - (rSub + 1)
  have hnr : N - rSub = n + 1 := by omega
  rw [hnr]
  rw [sum_rankProbPsi_mul_eq_avg k n (fun j ↦ stateAvoidWeight N (rSub + 1 + j)),
    sum_rankProbPsi_mul_eq_avg k (n + 1) (fun j ↦ stateAvoidWeight N (rSub + j))]
  have hsum :
      (2 : ℝ) ^ k * ∑ B' : Matrix (Fin k) (Fin n) (ZMod 2),
          stateAvoidWeight N (rSub + 1 + B'.rank) ≤
        ∑ B : Matrix (Fin k) (Fin (n + 1)) (ZMod 2),
          stateAvoidWeight N (rSub + B.rank) := by
    rw [← Equiv.sum_comp (colSplitEquiv k n).symm]
    have hpt :
        ∀ p : (Fin k → ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
          stateAvoidWeight N (rSub + 1 + p.2.rank) ≤
            stateAvoidWeight N (rSub + ((colSplitEquiv k n).symm p).rank) := by
      intro p
      have hsub : (Matrix.of fun i (j : Fin n) ↦
          ((colSplitEquiv k n).symm p) i j.succ) = p.2 := by
        ext i j
        simp [colSplitEquiv]
      have hrk : ((colSplitEquiv k n).symm p).rank ≤ p.2.rank + 1 := by
        have h := rank_le_rank_dropCol_add_one ((colSplitEquiv k n).symm p)
        rwa [hsub] at h
      exact stateAvoidWeight_antitone hN (by omega)
    calc
      (2 : ℝ) ^ k * ∑ B' : Matrix (Fin k) (Fin n) (ZMod 2),
          stateAvoidWeight N (rSub + 1 + B'.rank)
        = ∑ p : (Fin k → ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
            stateAvoidWeight N (rSub + 1 + p.2.rank) := by
          rw [Fintype.sum_prod_type]
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
            rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
          rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ p : (Fin k → ZMod 2) × Matrix (Fin k) (Fin n) (ZMod 2),
            stateAvoidWeight N (rSub + ((colSplitEquiv k n).symm p).rank) :=
          Finset.sum_le_sum fun p _ ↦ hpt p
  have hpow : (2 : ℝ) ^ (k * (n + 1)) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k * n) := by
    rw [mul_add_one, add_comm, pow_add]
  have hle := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k * (n + 1))))
  rw [hpow] at hle
  convert hle using 1
  · rw [← mul_assoc]
    congr 1
    rw [_root_.mul_inv_rev, mul_comm, inv_mul_cancel_right₀ (by positivity)]
  · rw [hpow]

private def prefixRows (m k : ℕ) (hk : k ≤ m) (i : Fin k) : Fin m :=
  ⟨i.1, lt_of_lt_of_le i.2 hk⟩

private lemma sum_submatrixRankTheta_mul_eq_avg {m N R k : ℕ} (hk : k ≤ m) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range (min k R + 1), submatrixRankTheta m N R k r * f r) =
      (rankCountPhi m N R)⁻¹ *
        ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin m) (Fin N) (ZMod 2) ↦ A.rank = R),
          f ((A.submatrix (prefixRows m k hk) id).rank) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k
  let e : Fin k ≃ S :=
    { toFun := fun i ↦ ⟨prefixRows m k hk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      invFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  have hScard : S.card = k := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hrank_eq : ∀ A : Matrix (Fin m) (Fin N) (ZMod 2),
      (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank =
        (A.submatrix (prefixRows m k hk) id).rank := by
    intro A
    have hsub :
        (A.submatrix (fun i : S ↦ (i : Fin m)) id).submatrix e (Equiv.refl (Fin N)) =
          A.submatrix (prefixRows m k hk) id := by
      ext i j
      rfl
    rw [← hsub, Matrix.rank_submatrix]
  let Aset : Finset (Matrix (Fin m) (Fin N) (ZMod 2)) :=
    Finset.univ.filter fun A : Matrix (Fin m) (Fin N) (ZMod 2) ↦ A.rank = R
  have hmaps : ∀ A ∈ Aset,
      (A.submatrix (prefixRows m k hk) id).rank ∈ Finset.range (min k R + 1) := by
    intro A hA
    have hAR : A.rank = R := (Finset.mem_filter.mp hA).2
    have hle_k : (A.submatrix (prefixRows m k hk) id).rank ≤ k :=
      (Matrix.rank_le_height _).trans (by simp)
    have hle_R : (A.submatrix (prefixRows m k hk) id).rank ≤ R := by
      rw [← hrank_eq, ← hAR]
      exact (Matrix.rank_submatrix_le _ _ _).trans (by simp)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hle_k hle_R))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun A ↦ f ((A.submatrix (prefixRows m k hk) id).rank)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_lhs => rw [← hScard]
  rw [← submatrixRankTheta_eq_cond_card S r, ← rankCountPhi_eq_natCard_rank m N R,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Aset.filter (fun A ↦ (A.submatrix (prefixRows m k hk) id).rank = r) =
      Finset.univ.filter (fun A : Matrix (Fin m) (Fin N) (ZMod 2) ↦
        A.rank = R ∧ (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank = r) := by
    ext A
    simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, hrank_eq]
  have hcongr :
      ∑ A ∈ Aset.filter (fun A ↦ (A.submatrix (prefixRows m k hk) id).rank = r),
        f ((A.submatrix (prefixRows m k hk) id).rank) =
      ∑ _A ∈ Aset.filter (fun A ↦ (A.submatrix (prefixRows m k hk) id).rank = r), f r :=
    Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  rw [hcongr, hfilt, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_submatrixRankTheta_mul_antitone {m N R k : ℕ} (hk : k + 1 ≤ m)
    (hm : R ≤ m) (hN : R ≤ N) {f : ℕ → ℝ}
    (hf : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ R → f r₂ ≤ f r₁) :
    (∑ r ∈ Finset.range (min (k + 1) R + 1), submatrixRankTheta m N R (k + 1) r * f r) ≤
      ∑ r ∈ Finset.range (min k R + 1), submatrixRankTheta m N R k r * f r := by
  classical
  have hk0 : k ≤ m := Nat.le_of_succ_le hk
  rw [sum_submatrixRankTheta_mul_eq_avg hk f,
    sum_submatrixRankTheta_mul_eq_avg hk0 f]
  have hphi_pos : 0 < rankCountPhi m N R := rankCountPhi_pos hm hN
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA ↦ ?_) (inv_nonneg.mpr hphi_pos.le)
  have hAR : A.rank = R := (Finset.mem_filter.mp hA).2
  let A₁ : Matrix (Fin k) (Fin N) (ZMod 2) := A.submatrix (prefixRows m k hk0) id
  let A₂ : Matrix (Fin (k + 1)) (Fin N) (ZMod 2) := A.submatrix (prefixRows m (k + 1) hk) id
  have hA₁_eq : A₁ = Matrix.of fun i j ↦ A₂ i.castSucc j := by
    ext i j
    rfl
  have hr₁₂ : A₁.rank ≤ A₂.rank := by
    rw [hA₁_eq]
    exact rank_dropRow_le_rank A₂
  have hr₂R : A₂.rank ≤ R := by
    rw [← hAR]
    exact (Matrix.rank_submatrix_le _ _ _).trans (by simp)
  exact hf A₁.rank A₂.rank hr₁₂ hr₂R

private lemma condAsyncProb_eq_bernstein {N T' M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (pE : ℝ) :
    condAsyncProb N pE T' M =
      bernsteinEval 1 (fun z ↦
        bernsteinEval (M - 1) (fun kPre ↦
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
            bernsteinEval (T' - M) (fun kExtra ↦ extraRankAvoidProb N kExtra (rPre + z)) pE)
          pE) pE := by
  have hM1 : 1 ≤ M := le_trans hN hNM
  rw [condAsyncProb_def]
  dsimp only [bernsteinEval]
  have hr2 : (2 : ℕ) = 1 + 1 := rfl
  have hrM : M = (M - 1) + 1 := (Nat.sub_add_cancel hM1).symm
  rw [hr2, hrM]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz1 : z ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  have hchoose_z : ((1 : ℕ).choose z : ℝ) = 1 := by
    interval_cases z <;> simp
  rw [hchoose_z, one_mul]
  simp_rw [mul_assoc]
  refine congrArg (fun x ↦ pE ^ z * ((1 - pE) ^ (1 - z) * x)) ?_
  refine Finset.sum_congr rfl fun kPre _ ↦ ?_
  refine congrArg (fun x ↦
    ((M - 1).choose kPre : ℝ) * (pE ^ kPre * ((1 - pE) ^ (M - 1 - kPre) * x))) ?_
  refine Finset.sum_congr rfl fun rPre hrPre ↦ ?_
  have hrPre_le : rPre ≤ N - 1 :=
    le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hrPre)) (min_le_right _ _)
  refine congrArg (fun x ↦ submatrixRankTheta (M - 1) N (N - 1) kPre rPre * x) ?_
  refine Finset.sum_congr rfl fun kExtra _ ↦ ?_
  rw [← hrM]
  refine congrArg (fun x ↦
    ((T' - M).choose kExtra : ℝ) * (pE ^ kExtra * ((1 - pE) ^ (T' - M - kExtra) * x))) ?_
  dsimp only [extraRankAvoidProb]
  by_cases hsub_le : rPre + z ≤ N - 1
  · have hlen : N - (rPre + z) + 1 = (N - 1 + 1 - (rPre + z)) + 1 := by omega
    rw [hlen, Finset.sum_range_succ]
    have hlast :
        rankProbPsi kExtra (N - (rPre + z)) (N - 1 + 1 - (rPre + z)) *
          stateAvoidWeight N (rPre + z + (N - 1 + 1 - (rPre + z))) = 0 := by
      have hgt : ¬ (rPre + z + (N - 1 + 1 - (rPre + z)) ≤ N - 1) := by omega
      simp [stateAvoidWeight, hgt]
    rw [hlast, add_zero, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range (M := ℝ)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < N - 1 + 1 - (rPre + z) := Finset.mem_range.mp hj
    have hle' : rPre + z + j ≤ N - 1 := by omega
    have hsub' : rPre + z + j - (rPre + z) = j := by omega
    simp [stateAvoidWeight, hle', hsub']
  · have hIcc_empty : Finset.Icc (rPre + z) (N - 1) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    have hNsub : N - (rPre + z) + 1 = 1 := by omega
    rw [hIcc_empty, Finset.sum_empty, hNsub, Finset.sum_range_one]
    simp [stateAvoidWeight, hsub_le]

private lemma extraRankAvoidProb_antitone_right_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ N →
      extraRankAvoidProb N k r₂ ≤ extraRankAvoidProb N k r₁ := by
  intro r₁ r₂ hr₁₂ hr₂N
  induction hr₁₂ with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (extraRankAvoidProb_antitone_right hN k hr₂N).trans
      (ih (Nat.le_of_succ_le hr₂N))

/-- Bernoulli-coupling antitonicity of the conditional block asynchronization probability:
$P_{\mathrm{asy}\mid T', T, M}(P_{\mathrm{E}})$ is antitone in $P_{\mathrm{E}} \in [0, 1]$
whenever $1 \le N \le M$. -/
theorem antitoneOn_condAsyncProb {N T' M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    AntitoneOn (fun pE ↦ condAsyncProb N pE T' M) (Set.Icc 0 1) := by
  have hM1 : 1 ≤ M := le_trans hN hNM
  let G : ℕ → ℝ → ℝ := fun z pE ↦
    bernsteinEval (M - 1) (fun kPre ↦
      ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
        submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
        bernsteinEval (T' - M) (fun kExtra ↦ extraRankAvoidProb N kExtra (rPre + z)) pE) pE
  have hG_anti_p : ∀ z ≤ 1, AntitoneOn (G z) (Set.Icc 0 1) := by
    intro z hz p₁ hp₁ p₂ hp₂ hp12
    dsimp only [G]
    have hstep1 :
        bernsteinEval (M - 1) (fun kPre ↦
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
            bernsteinEval (T' - M)
              (fun kExtra ↦ extraRankAvoidProb N kExtra (rPre + z)) p₂) p₂ ≤
        bernsteinEval (M - 1) (fun kPre ↦
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
            bernsteinEval (T' - M)
              (fun kExtra ↦ extraRankAvoidProb N kExtra (rPre + z)) p₁) p₂ := by
      refine bernsteinEval_mono (fun kPre _ ↦ Finset.sum_le_sum fun rPre _ ↦ ?_) hp₂
      refine mul_le_mul_of_nonneg_left ?_ (submatrixRankTheta_nonneg _ _ _ _ _)
      exact antitoneOn_bernsteinEval (T' - M)
        (fun k _ ↦ extraRankAvoidProb_antitone_left hN k) hp₁ hp₂ hp12
    have hstep2 :
        bernsteinEval (M - 1) (fun kPre ↦
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
            bernsteinEval (T' - M)
              (fun kExtra ↦ extraRankAvoidProb N kExtra (rPre + z)) p₁) p₂ ≤
        bernsteinEval (M - 1) (fun kPre ↦
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
            bernsteinEval (T' - M)
              (fun kExtra ↦ extraRankAvoidProb N kExtra (rPre + z)) p₁) p₁ := by
      refine antitoneOn_bernsteinEval (M - 1) (fun kPre hkPre ↦ ?_) hp₁ hp₂ hp12
      refine sum_submatrixRankTheta_mul_antitone (by omega) (by omega) (by omega) ?_
      intro r₁ r₂ hr₁₂ hr₂R
      refine bernsteinEval_mono (fun kExtra _ ↦ ?_) hp₁
      exact extraRankAvoidProb_antitone_right_le hN kExtra (by omega) (by omega)
    exact hstep1.trans hstep2
  have hG_anti_z : ∀ z < 1, ∀ pE ∈ Set.Icc 0 1, G (z + 1) pE ≤ G z pE := by
    intro z hz pE hpE
    have hz0 : z = 0 := by omega
    subst hz0
    dsimp only [G]
    refine bernsteinEval_mono (fun kPre _ ↦ Finset.sum_le_sum fun rPre hrPre ↦ ?_) hpE
    have hrPre_le : rPre ≤ N - 1 :=
      le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hrPre)) (min_le_right _ _)
    refine mul_le_mul_of_nonneg_left ?_ (submatrixRankTheta_nonneg _ _ _ _ _)
    refine bernsteinEval_mono (fun kExtra _ ↦ ?_) hpE
    exact extraRankAvoidProb_antitone_right hN kExtra (by omega)
  intro p₁ hp₁ p₂ hp₂ hp12
  dsimp only
  rw [condAsyncProb_eq_bernstein hN hNM p₂, condAsyncProb_eq_bernstein hN hNM p₁]
  have h1 :
      bernsteinEval 1 (fun z ↦ G z p₂) p₂ ≤ bernsteinEval 1 (fun z ↦ G z p₁) p₂ :=
    bernsteinEval_mono (fun z hz ↦ hG_anti_p z hz hp₁ hp₂ hp12) hp₂
  have h2 :
      bernsteinEval 1 (fun z ↦ G z p₁) p₂ ≤ bernsteinEval 1 (fun z ↦ G z p₁) p₁ :=
    antitoneOn_bernsteinEval 1 (fun z hz ↦ hG_anti_z z hz p₁ hp₁) hp₁ hp₂ hp12
  exact h1.trans h2

private lemma summable_asyncOuterTerm {N : ℕ} (hN : 1 ≤ N) {pB pE : ℝ}
    (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    Summable (asyncOuterTerm N pB pE fAck) := by
  rcases eq_or_lt_of_le hpB.1 with rfl | hpB_pos
  · have hzero : asyncOuterTerm N 0 pE fAck = fun _ ↦ 0 := by
      ext T'
      rw [asyncOuterTerm]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      suffices h :
          (∑ M ∈ Finset.Icc N T, bobJointRankPmf N 0 T M * condAsyncProb N pE T' M) = 0 by
        rw [h, mul_zero]
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      simp [bobJointRankPmf_def]
    rw [hzero]
    exact summable_zero
  · exact Summable.of_nonneg_of_le (asyncOuterTerm_nonneg hN hpB hpE hfAck0)
      (asyncOuterTerm_le_aliceStopDist hN hpB hpE hfAck0)
      (summable_aliceStopDist_bobAckTimePmf hN ⟨hpB_pos, hpB.2⟩ hfAck0 hfAck1)

/-- Bernoulli-coupling antitonicity of the exact unconditional block asynchronization
probability: $P_{\mathrm{asy}}^{\mathrm{exact}}(P_{\mathrm{E}})$ is antitone in
$P_{\mathrm{E}} \in [0, 1]$ whenever $1 \le N$, $P_{\mathrm{B}} \in [0, 1]$, and
$f_{\mathrm{ACK}}$ is a PMF on $\mathbb{N}$. -/
theorem antitoneOn_asyncProbExact {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    AntitoneOn (fun pE ↦ asyncProbExact N pB pE fAck) (Set.Icc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp12
  dsimp only
  rw [asyncProbExact_def, asyncProbExact_def]
  refine (summable_asyncOuterTerm hN hpB hp₂ hfAck0 hfAck1).tsum_le_tsum (fun T' ↦ ?_)
    (summable_asyncOuterTerm hN hpB hp₁ hfAck0 hfAck1)
  refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left ?_ (hfAck0 _)
  refine Finset.sum_le_sum fun M hM ↦ mul_le_mul_of_nonneg_left ?_ (bobJointRankPmf_nonneg' hpB)
  have hM_mem := Finset.mem_Icc.mp hM
  exact antitoneOn_condAsyncProb hN hM_mem.1 hp₁ hp₂ hp12

/-- Bernoulli-coupling antitonicity of the paper's block asynchronization formula
`asyncProbPaper`: antitone in $P_{\mathrm{E}} \in [0, 1]$ whenever $1 \le N$,
$P_{\mathrm{B}} \in [0, 1]$, and $f_{\mathrm{ACK}}$ is a PMF on $\mathbb{N}$. -/
theorem antitoneOn_asyncProbPaper {N : ℕ} (hN : 1 ≤ N) {pB : ℝ} (hpB : pB ∈ Set.Icc 0 1)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) :
    AntitoneOn (fun pE ↦ asyncProbPaper N pB pE fAck) (Set.Icc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp12
  dsimp only
  rw [asyncProbPaper_eq_mul_exact hN pB p₂ fAck, asyncProbPaper_eq_mul_exact hN pB p₁ fAck]
  have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ N / ((2 : ℝ) ^ N - 1) :=
    div_nonneg (by positivity) (two_pow_sub_one_pos' hN).le
  exact mul_le_mul_of_nonneg_left
    (antitoneOn_asyncProbExact hN hpB hfAck0 hfAck1 hp₁ hp₂ hp12) hfac

end ContinuityAndMonotonicity

end Papers.arxiv_2607_24578

end
