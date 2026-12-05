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

public import Papers.arxiv_2607_24578.AsynchronizationExpectation
public import Papers.arxiv_2607_24578.IntentionalInterference
public import Papers.arxiv_2607_24578.RenewalComplexity
public import Mathlib.Topology.Order.Compact

/-!
# Section V Performance Metrics and Design Optimization Problems $\mathbb{P}_1$ and $\mathbb{P}_2$

Formalizes Section V-B (communication and security performance metrics and expectation bridges),
Section V-C (transmit power optimization problem $\mathbb{P}_1$, `\label{eq:P1}`), Section V-D
(intentional-interference optimization problem $\mathbb{P}_2$, `\label{eq:P2_artificial_noise}`),
and joint intended-domain non-vacuity for Mohsen Abedi, Ahmed Badawy, and Amr Mohamed,
*Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`), proved under standard
Lean axioms.

## Main declarations

* **Section V-B Metrics & Expectation Bridges**:
  `packetLatencyExact_eq_tau_mul_tsum_bobAckTimePmf`,
  `blockThroughputExact_eq_div_tau_mul_tsum_aliceStopDist`, `packetLatencyExact_nonneg`,
  `packetLatencyExact_pos`, `strictAntiOn_packetLatencyExact_pB`, `blockThroughputExact_nonneg`,
  `blockThroughputExact_pos`, `strictMonoOn_blockThroughputExact_pB`,
  `blockThroughputExact_mul_latency_add_ack`, `blockThroughputPaper_mul_latency_add_ack`,
  `interpretationUncertainty_nonneg`, `interpretationUncertainty_pos`,
  `interpretationUncertainty_le_one`, `blockThroughputExact_antitone_dummy`,
  `strictAntiOn_blockThroughputExact_dummy`, `interpretationUncertainty_monotone_dummy`,
  `strictMono_interpretationUncertainty_dummy`,
  `packetLatencyExact_lt_packetLatencyPaper_of_le`,
  `packetLatencyPaper_lt_packetLatencyExact_of_ge`,
  `blockThroughputPaper_lt_blockThroughputExact_of_le`,
  `blockThroughputExact_lt_blockThroughputPaper_of_ge`.
* **Section V-C Transmit Power Optimization $\mathbb{P}_1$**: `PowerOptProblem`,
  `PowerOptProblem.ackMean`, `p1BobSuccess`, `p1EveSuccess`, `p1Throughput`, `p1Latency`,
  `p1TauAsy`, `p1TauCmp`, `p1Feasible`, `p1OptimalValue`, `bddBelow_p1TauAsy_image`,
  `p1OptimalValue_le`, `le_p1OptimalValue`, `exists_isMinOn_p1_compact`,
  `tendsto_p1EveSuccess_gain_atTop`, `p1_strong_eavesdropper_limitation`.
* **Section V-D Intentional-Interference Optimization $\mathbb{P}_2$**:
  `InterferenceOptProblem`, `InterferenceOptProblem.ackMean`, `p2BobSuccess`,
  `p2EveWorstSuccess`, `p2Throughput`, `p2Latency`, `p2TauAsyUpp`, `p2TauCmpUpp`, `p2Feasible`,
  `p2OptimalValue`, `bddBelow_p2TauAsyUpp_image`, `p2OptimalValue_le`, `le_p2OptimalValue`,
  `exists_isMinOn_p2_compact`, `tauAsyExact_le_p2TauAsyUpp`.
* **Joint Non-Vacuity**: `joint_intended_domain_nonvacuity`.

## Source correspondence

* Section V-B (`\label{eq:P1}`, performance definitions $\ell, \eta, \epsilon$):
  `packetLatencyExact_eq_tau_mul_tsum_bobAckTimePmf`,
  `blockThroughputExact_eq_div_tau_mul_tsum_aliceStopDist`, `packetLatencyExact_pos`,
  `strictAntiOn_packetLatencyExact_pB`, `blockThroughputExact_pos`,
  `strictMonoOn_blockThroughputExact_pB`, `blockThroughputExact_mul_latency_add_ack`,
  `blockThroughputExact_antitone_dummy`, `interpretationUncertainty_monotone_dummy`.
* Section V-C (`\label{eq:P1}`): `PowerOptProblem`, `PowerOptProblem.ackMean`, `p1BobSuccess`,
  `p1EveSuccess`, `p1Throughput`, `p1Latency`, `p1TauAsy`, `p1TauCmp`, `p1Feasible`,
  `p1OptimalValue`, `bddBelow_p1TauAsy_image`, `exists_isMinOn_p1_compact`,
  `tendsto_p1EveSuccess_gain_atTop`, `p1_strong_eavesdropper_limitation`.
* Section V-D (`\label{eq:P2_artificial_noise}`, `\label{eq:PtP_P_succ_Eve_upperbound}`):
  `InterferenceOptProblem`, `InterferenceOptProblem.ackMean`, `p2BobSuccess`,
  `p2EveWorstSuccess`, `p2Throughput`, `p2Latency`, `p2TauAsyUpp`, `p2TauCmpUpp`, `p2Feasible`,
  `p2OptimalValue`, `bddBelow_p2TauAsyUpp_image`, `exists_isMinOn_p2_compact`,
  `tauAsyExact_le_p2TauAsyUpp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Filter Set Topology
open scoped BigOperators Topology

/-! ### 1. Section V-B Performance Metrics and Surrogate Comparisons -/

section SectionVBMetrics

private lemma nat_add_erdosBorwein_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < (N : ℝ) + erdosBorweinPartial N :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hN) (erdosBorweinPartial_nonneg N)

private lemma nat_add_erdosBorwein_nonneg (N : ℕ) :
    0 ≤ (N : ℝ) + erdosBorweinPartial N :=
  add_nonneg (Nat.cast_nonneg N) (erdosBorweinPartial_nonneg N)

/-- Section V-B exact packet latency expectation link: $\ell^{\mathrm{exact}} = \tau_q
\mathbb{E}[T]$ expressed as the first moment of Bob's full-rank decoding-time PMF `bobAckTimePmf`
for $1 \le N$ and $P_{\mathrm{B}} \in (0, 1]$. -/
theorem packetLatencyExact_eq_tau_mul_tsum_bobAckTimePmf {N : ℕ} (hN : 1 ≤ N)
    (τq : ℝ) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) :
    packetLatencyExact N τq pB = τq * ∑' T : ℕ, (T : ℝ) * bobAckTimePmf N pB T := by
  rw [packetLatencyExact_def, tsum_mul_bobAckTimePmf hN hpB]

/-- Section V-B exact block throughput expectation link:
$\eta^{\mathrm{exact}} = \frac{N - D}{\tau_q \mathbb{E}[T']}$ expressed via Alice's stopping-time
distribution `aliceStopDist (bobAckTimePmf N pB) fAck` for $1 \le N$, $P_{\mathrm{B}} \in (0, 1]$,
and any integrable ACK-delay PMF `fAck`. -/
theorem blockThroughputExact_eq_div_tau_mul_tsum_aliceStopDist {N : ℕ} (hN : 1 ≤ N) (D : ℕ)
    (τq : ℝ) {pB : ℝ} (hpB : pB ∈ Set.Ioc 0 1) {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d)
    (hfAck1 : HasSum fAck 1) (hfAck_sum : Summable (fun d : ℕ ↦ (d : ℝ) * fAck d)) :
    blockThroughputExact N D τq pB (∑' d : ℕ, (d : ℝ) * fAck d) =
      ((N - D : ℕ) : ℝ) /
        (τq * ∑' t : ℕ, (t : ℝ) * aliceStopDist (bobAckTimePmf N pB) fAck t) := by
  rw [blockThroughputExact_def,
    tsum_mul_aliceStopDist_bobAckTimePmf hN hpB hfAck0 hfAck1 hfAck_sum]

/-- Nonnegativity of exact packet latency `packetLatencyExact` for `τq, pB ≥ 0`. -/
theorem packetLatencyExact_nonneg (N : ℕ) {τq pB : ℝ} (hτq : 0 ≤ τq) (hpB : 0 ≤ pB) :
    0 ≤ packetLatencyExact N τq pB := by
  rw [packetLatencyExact_def]
  exact mul_nonneg hτq (div_nonneg (nat_add_erdosBorwein_nonneg N) hpB)

/-- Strict positivity of exact packet latency `packetLatencyExact` when `1 ≤ N`, `τq > 0`, and
`pB > 0`. -/
theorem packetLatencyExact_pos {N : ℕ} (hN : 1 ≤ N) {τq pB : ℝ} (hτq : 0 < τq) (hpB : 0 < pB) :
    0 < packetLatencyExact N τq pB := by
  rw [packetLatencyExact_def]
  exact mul_pos hτq (div_pos (nat_add_erdosBorwein_pos hN) hpB)

/-- Strict antitonicity of `packetLatencyExact N τq` in Bob's packet success probability
`pB ∈ (0, ∞)` when `1 ≤ N` and `τq > 0`. -/
theorem strictAntiOn_packetLatencyExact_pB {N : ℕ} (hN : 1 ≤ N) {τq : ℝ} (hτq : 0 < τq) :
    StrictAntiOn (fun pB ↦ packetLatencyExact N τq pB) (Ioi 0) := by
  intro p₁ hp₁ p₂ _ hlt
  dsimp only
  rw [packetLatencyExact_def, packetLatencyExact_def]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_left (nat_add_erdosBorwein_pos hN) hp₁ hlt) hτq

/-- Nonnegativity of exact block throughput `blockThroughputExact` for `τq, pB, μAck ≥ 0`. -/
theorem blockThroughputExact_nonneg (N D : ℕ) {τq pB μAck : ℝ}
    (hτq : 0 ≤ τq) (hpB : 0 ≤ pB) (hμAck : 0 ≤ μAck) :
    0 ≤ blockThroughputExact N D τq pB μAck := by
  rw [blockThroughputExact_def]
  exact div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hτq (add_nonneg (div_nonneg (nat_add_erdosBorwein_nonneg N) hpB) hμAck))

/-- Strict positivity of exact block throughput `blockThroughputExact` when `D < N`, `τq > 0`,
`pB > 0`, and `μAck ≥ 0`. -/
theorem blockThroughputExact_pos {N D : ℕ} (hDN : D < N) {τq pB μAck : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) :
    0 < blockThroughputExact N D τq pB μAck := by
  rw [blockThroughputExact_def]
  have hN : 1 ≤ N := by omega
  have hnum : 0 < ((N - D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hDN)
  have hden : 0 < τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg (div_pos (nat_add_erdosBorwein_pos hN) hpB) hμAck)
  exact div_pos hnum hden

/-- Strict monotonicity of `blockThroughputExact N D τq · μAck` in Bob's packet success
probability `pB ∈ (0, ∞)` when `D < N`, `τq > 0`, and `μAck ≥ 0`. -/
theorem strictMonoOn_blockThroughputExact_pB {N D : ℕ} (hDN : D < N) {τq μAck : ℝ}
    (hτq : 0 < τq) (hμAck : 0 ≤ μAck) :
    StrictMonoOn (fun pB ↦ blockThroughputExact N D τq pB μAck) (Ioi 0) := by
  intro p₁ hp₁ p₂ _ hlt
  dsimp only
  rw [blockThroughputExact_def, blockThroughputExact_def]
  have hN : 1 ≤ N := by omega
  have hnum : 0 < ((N - D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hDN)
  have hden₂ : 0 < τq * (((N : ℝ) + erdosBorweinPartial N) / p₂ + μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (div_pos (nat_add_erdosBorwein_pos hN) (hp₁.trans hlt)) hμAck)
  have hden_lt : τq * (((N : ℝ) + erdosBorweinPartial N) / p₂ + μAck) <
      τq * (((N : ℝ) + erdosBorweinPartial N) / p₁ + μAck) :=
    mul_lt_mul_of_pos_left
      (add_lt_add_left (div_lt_div_of_pos_left (nat_add_erdosBorwein_pos hN) hp₁ hlt) _) hτq
  exact div_lt_div_of_pos_left hnum hden₂ hden_lt

/-- Exact throughput-latency conservation law in Section V-B:
`η · (ℓ + τq · μAck) = N - D` whenever `1 ≤ N`, `τq > 0`, `pB > 0`, and `μAck ≥ 0`. -/
theorem blockThroughputExact_mul_latency_add_ack {N : ℕ} (hN : 1 ≤ N) (D : ℕ)
    {τq pB μAck : ℝ} (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) :
    blockThroughputExact N D τq pB μAck * (packetLatencyExact N τq pB + τq * μAck) =
      ((N - D : ℕ) : ℝ) := by
  rw [blockThroughputExact_def, packetLatencyExact_def]
  have hsum : τq * (((N : ℝ) + erdosBorweinPartial N) / pB) + τq * μAck =
      τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) := by ring
  have hden : τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) ≠ 0 :=
    (mul_pos hτq (add_pos_of_pos_of_nonneg (div_pos (nat_add_erdosBorwein_pos hN) hpB) hμAck)).ne'
  rw [hsum, div_mul_cancel₀ _ hden]

/-- Surrogate throughput-latency conservation law for `blockThroughputPaper` and
`packetLatencyPaper`. -/
theorem blockThroughputPaper_mul_latency_add_ack (N D : ℕ)
    {τq pB μAck : ℝ} (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) :
    blockThroughputPaper N D τq pB μAck * (packetLatencyPaper N τq pB + τq * μAck) =
      ((N - D : ℕ) : ℝ) := by
  rw [blockThroughputPaper_def, packetLatencyPaper_def]
  have hsum : τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB) + τq * μAck =
      τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) := by ring
  have hden : τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) ≠ 0 :=
    (mul_pos hτq (add_pos_of_pos_of_nonneg
      (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (by norm_num)) hpB) hμAck)).ne'
  rw [hsum, div_mul_cancel₀ _ hden]

/-- Nonnegativity of interpretation uncertainty `ε = D / N`. -/
theorem interpretationUncertainty_nonneg (N D : ℕ) : 0 ≤ interpretationUncertainty N D := by
  rw [interpretationUncertainty_def]
  positivity

/-- Strict positivity of interpretation uncertainty `ε = D / N` when `0 < N` and `0 < D`. -/
theorem interpretationUncertainty_pos {N D : ℕ} (hN : 0 < N) (hD : 0 < D) :
    0 < interpretationUncertainty N D := by
  rw [interpretationUncertainty_def]
  exact div_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hN)

/-- Upper bound `interpretationUncertainty N D ≤ 1` when `D ≤ N`. -/
theorem interpretationUncertainty_le_one {N D : ℕ} (hDN : D ≤ N) :
    interpretationUncertainty N D ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [interpretationUncertainty_def]
  · rw [interpretationUncertainty_def, div_le_one (Nat.cast_pos.mpr hN)]
    exact Nat.cast_le.mpr hDN

/-- Dummy-packet throughput trade-off: adding dummy packets (`D₁ ≤ D₂`) never increases
`blockThroughputExact`. -/
theorem blockThroughputExact_antitone_dummy {N D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {τq pB μAck : ℝ} (hτq : 0 ≤ τq) (hpB : 0 ≤ pB) (hμAck : 0 ≤ μAck) :
    blockThroughputExact N D₂ τq pB μAck ≤ blockThroughputExact N D₁ τq pB μAck := by
  rw [blockThroughputExact_def, blockThroughputExact_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hD N))
    (mul_nonneg hτq (add_nonneg (div_nonneg (nat_add_erdosBorwein_nonneg N) hpB) hμAck))

/-- Strict dummy-packet throughput trade-off on `D ≤ N` when `τq > 0`, `pB > 0`, and `μAck ≥ 0`. -/
theorem strictAntiOn_blockThroughputExact_dummy (N : ℕ) {τq pB μAck : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) :
    StrictAntiOn (fun D ↦ blockThroughputExact N D τq pB μAck) (Iic N) := by
  intro D₁ _ D₂ hD₂ hlt
  dsimp only
  rw [blockThroughputExact_def, blockThroughputExact_def]
  have hN : 1 ≤ N := by simp only [mem_Iic] at hD₂; omega
  have hden : 0 < τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg (div_pos (nat_add_erdosBorwein_pos hN) hpB) hμAck)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by simp only [mem_Iic] at hD₂; omega)) hden

/-- Monotonicity of interpretation uncertainty `ε = D / N` in the dummy-packet count `D`. -/
theorem interpretationUncertainty_monotone_dummy (N : ℕ) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) :
    interpretationUncertainty N D₁ ≤ interpretationUncertainty N D₂ := by
  rw [interpretationUncertainty_def, interpretationUncertainty_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hD) (Nat.cast_nonneg N)

/-- Strict monotonicity of interpretation uncertainty `ε = D / N` in `D` when `0 < N`. -/
theorem strictMono_interpretationUncertainty_dummy {N : ℕ} (hN : 0 < N) :
    StrictMono (fun D ↦ interpretationUncertainty N D) := by
  intro D₁ D₂ hlt
  dsimp only
  rw [interpretationUncertainty_def, interpretationUncertainty_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (Nat.cast_pos.mpr hN)

/-- For small blocks `N ≤ 7`, exact packet latency is strictly smaller than the `1.6` surrogate. -/
theorem packetLatencyExact_lt_packetLatencyPaper_of_le {N : ℕ} (hN : N ≤ 7) {τq pB : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) :
    packetLatencyExact N τq pB < packetLatencyPaper N τq pB := by
  rw [packetLatencyExact_def, packetLatencyPaper_def]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (add_lt_add_right (erdosBorweinPartial_lt_eight_fifths_of_le hN) _)
      hpB) hτq

/-- For blocks `8 ≤ N`, the `1.6` surrogate strictly underestimates exact packet latency. -/
theorem packetLatencyPaper_lt_packetLatencyExact_of_ge {N : ℕ} (hN : 8 ≤ N) {τq pB : ℝ}
    (hτq : 0 < τq) (hpB : 0 < pB) :
    packetLatencyPaper N τq pB < packetLatencyExact N τq pB := by
  rw [packetLatencyExact_def, packetLatencyPaper_def]
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (add_lt_add_right (eight_fifths_lt_erdosBorweinPartial_of_ge hN) _)
      hpB) hτq

/-- For small blocks `N ≤ 7` and `D < N`, exact block throughput strictly exceeds the `1.6`
surrogate. -/
theorem blockThroughputPaper_lt_blockThroughputExact_of_le {N D : ℕ} (hN : N ≤ 7) (hDN : D < N)
    {τq pB μAck : ℝ} (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) :
    blockThroughputPaper N D τq pB μAck < blockThroughputExact N D τq pB μAck := by
  rw [blockThroughputPaper_def, blockThroughputExact_def]
  have hN1 : 1 ≤ N := by omega
  have hnum : 0 < ((N - D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hDN)
  have hden_ex : 0 < τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg (div_pos (nat_add_erdosBorwein_pos hN1) hpB) hμAck)
  have hden_lt : τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) <
      τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) :=
    mul_lt_mul_of_pos_left (add_lt_add_left
      (div_lt_div_of_pos_right (add_lt_add_right (erdosBorweinPartial_lt_eight_fifths_of_le hN) _)
        hpB) _) hτq
  exact div_lt_div_of_pos_left hnum hden_ex hden_lt

/-- For blocks `8 ≤ N` and `D < N`, exact block throughput is strictly smaller than the `1.6`
surrogate. -/
theorem blockThroughputExact_lt_blockThroughputPaper_of_ge {N D : ℕ} (hN : 8 ≤ N) (hDN : D < N)
    {τq pB μAck : ℝ} (hτq : 0 < τq) (hpB : 0 < pB) (hμAck : 0 ≤ μAck) :
    blockThroughputExact N D τq pB μAck < blockThroughputPaper N D τq pB μAck := by
  rw [blockThroughputPaper_def, blockThroughputExact_def]
  have hnum : 0 < ((N - D : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hDN)
  have hden_pa : 0 < τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (by norm_num)) hpB) hμAck)
  have hden_lt : τq * (((N : ℝ) + (8 / 5 : ℝ)) / pB + μAck) <
      τq * (((N : ℝ) + erdosBorweinPartial N) / pB + μAck) :=
    mul_lt_mul_of_pos_left (add_lt_add_left
      (div_lt_div_of_pos_right (add_lt_add_right (eight_fifths_lt_erdosBorweinPartial_of_ge hN) _)
        hpB) _) hτq
  exact div_lt_div_of_pos_left hnum hden_pa hden_lt

end SectionVBMetrics

private lemma exists_isMinOn_feasible_Icc {a b : ℝ} {N : ℕ} (D : ℕ) (hN : 1 ≤ N)
    {τq μAck cE ηMin ℓMax τMin : ℝ} (hτq : 0 < τq) (hμAck : 0 ≤ μAck) (hτMin : 0 < τMin)
    {fAck : ℕ → ℝ} (hfAck0 : ∀ d, 0 ≤ fAck d) (hfAck1 : HasSum fAck 1) {pB pE : ℝ → ℝ}
    (hpB_cont : ContinuousOn pB (Icc a b)) (hpE_cont : ContinuousOn pE (Icc a b))
    (hpB_mem : ∀ x ∈ Icc a b, pB x ∈ Ioc 0 1) (hpE_mem : ∀ x ∈ Icc a b, pE x ∈ Ioc 0 1)
    {F : ℝ → Prop}
    (hF : ∀ x ∈ Icc a b, F x ↔
      ηMin ≤ blockThroughputExact N D τq (pB x) μAck ∧
      packetLatencyExact N τq (pB x) ≤ ℓMax ∧
      τMin ≤ tauCmpExact N D τq (pB x) μAck (asyncProbExact N (pB x) (pE x) fAck) cE)
    (hne : { x ∈ Icc a b | F x }.Nonempty) :
    ∃ xStar ∈ { x ∈ Icc a b | F x },
      IsMinOn (fun x ↦ tauAsyExact N τq (pB x) μAck (asyncProbExact N (pB x) (pE x) fAck))
        { x ∈ Icc a b | F x } xStar := by
  let η : ℝ → ℝ := fun x ↦ blockThroughputExact N D τq (pB x) μAck
  let ℓ : ℝ → ℝ := fun x ↦ packetLatencyExact N τq (pB x)
  let cmp : ℝ → ℝ := fun x ↦
    tauCmpExact N D τq (pB x) μAck (asyncProbExact N (pB x) (pE x) fAck) cE
  have hden_cont : ContinuousOn
      (fun x ↦ τq * (((N : ℝ) + erdosBorweinPartial N) / pB x + μAck)) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.div hpB_cont
      (fun x hx ↦ (hpB_mem x hx).1.ne')).add continuousOn_const)
  have hden_pos : ∀ x ∈ Icc a b,
      0 < τq * (((N : ℝ) + erdosBorweinPartial N) / pB x + μAck) := fun x hx ↦
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (div_pos (nat_add_erdosBorwein_pos hN) (hpB_mem x hx).1) hμAck)
  have hη_cont : ContinuousOn η (Icc a b) := by
    have hη_eq : η = fun x ↦ ((N - D : ℕ) : ℝ) /
        (τq * (((N : ℝ) + erdosBorweinPartial N) / pB x + μAck)) :=
      funext fun x ↦ by dsimp only [η]; rw [blockThroughputExact_def]
    rw [hη_eq]
    exact continuousOn_const.div hden_cont (fun x hx ↦ (hden_pos x hx).ne')
  have hℓ_cont : ContinuousOn ℓ (Icc a b) := by
    have hℓ_eq : ℓ = fun x ↦ τq * (((N : ℝ) + erdosBorweinPartial N) / pB x) :=
      funext fun x ↦ by dsimp only [ℓ]; rw [packetLatencyExact_def]
    rw [hℓ_eq]
    exact continuousOn_const.mul (continuousOn_const.div hpB_cont (fun x hx ↦ (hpB_mem x hx).1.ne'))
  have hpAsy_cont : ContinuousOn (fun x ↦ asyncProbExact N (pB x) (pE x) fAck) (Icc a b) :=
    (continuousOn_asyncProbExact hN hfAck0 hfAck1).comp (hpB_cont.prodMk hpE_cont)
      fun x hx ↦ ⟨hpB_mem x hx, ⟨(hpE_mem x hx).1.le, (hpE_mem x hx).2⟩⟩
  have hcmp_cont : ContinuousOn cmp (Icc a b) := by
    have hnum : ContinuousOn
        (fun x ↦ (N.choose D : ℝ) * ((D : ℝ) * pB x *
          asyncProbExact N (pB x) (pE x) fAck * cE⁻¹)) (Icc a b) :=
      continuousOn_const.mul (((continuousOn_const.mul hpB_cont).mul hpAsy_cont).mul
        continuousOn_const)
    have hden2_cont : ContinuousOn
        (fun x ↦ τq * ((N : ℝ) + erdosBorweinPartial N + pB x * μAck)) (Icc a b) :=
      continuousOn_const.mul ((continuousOn_const.add continuousOn_const).add
        (hpB_cont.mul continuousOn_const))
    have hden2_pos : ∀ x ∈ Icc a b,
        0 < τq * ((N : ℝ) + erdosBorweinPartial N + pB x * μAck) := fun x hx ↦
      mul_pos hτq (add_pos_of_pos_of_nonneg
        (nat_add_erdosBorwein_pos hN) (mul_nonneg (hpB_mem x hx).1.le hμAck))
    have hcmp_eq : cmp = fun x ↦
        ((N.choose D : ℝ) * ((D : ℝ) * pB x *
          asyncProbExact N (pB x) (pE x) fAck * cE⁻¹)) /
        (τq * ((N : ℝ) + erdosBorweinPartial N + pB x * μAck)) :=
      funext fun x ↦ by dsimp only [cmp]; rw [tauCmpExact_def]
    rw [hcmp_eq]
    exact hnum.div hden2_cont (fun x hx ↦ (hden2_pos x hx).ne')
  let S := { x ∈ Icc a b | F x }
  have hS_eq : S = (Icc a b ∩ η ⁻¹' Ici ηMin) ∩ (Icc a b ∩ ℓ ⁻¹' Iic ℓMax) ∩
      (Icc a b ∩ cmp ⁻¹' Ici τMin) := by
    ext x
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic]
    refine ⟨fun ⟨hIcc, hx⟩ ↦ ?_, fun ⟨⟨⟨hIcc, hη⟩, ⟨_, hℓ⟩⟩, ⟨_, hτ⟩⟩ ↦ ?_⟩
    · rcases (hF x hIcc).mp hx with ⟨hη, hℓ, hτ⟩
      exact ⟨⟨⟨hIcc, hη⟩, ⟨hIcc, hℓ⟩⟩, ⟨hIcc, hτ⟩⟩
    · exact ⟨hIcc, (hF x hIcc).mpr ⟨hη, hℓ, hτ⟩⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ((hη_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).inter
      (hℓ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)).inter
      (hcmp_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ h ↦ h.1)
  have hasy_cont : ContinuousOn
      (fun x ↦ tauAsyExact N τq (pB x) μAck (asyncProbExact N (pB x) (pE x) fAck)) S := by
    have hS_sub : S ⊆ Icc a b := fun _ h ↦ h.1
    have hasy_eq :
        (fun x ↦ tauAsyExact N τq (pB x) μAck (asyncProbExact N (pB x) (pE x) fAck)) =
        fun x ↦ (τq * (((N : ℝ) + erdosBorweinPartial N) / pB x + μAck)) /
          asyncProbExact N (pB x) (pE x) fAck :=
      funext fun x ↦ by rw [tauAsyExact_def]; ring
    rw [hasy_eq]
    refine (hden_cont.mono hS_sub).div (hpAsy_cont.mono hS_sub) fun x hx hzero ↦ ?_
    have hcmp_zero : cmp x = 0 := by dsimp only [cmp]; rw [hzero, tauCmpExact_zero_pAsy]
    linarith [((hF x hx.1).mp hx.2).2.2]
  exact hS_compact.exists_isMinOn hne hasy_cont

/-! ### 2. Section V-C Transmit Power Optimization Problem $\mathbb{P}_1$ -/

section ProblemP1

/-- Fixed system parameter tuple $\boldsymbol{\Upsilon}_1$ for the baseline transmit-power
optimization problem $\mathbb{P}_1$ ($\alpha = 1$, `\label{eq:P1}`). -/
structure PowerOptProblem where
  /-- Number of native packets $N$ per block. -/
  N : ℕ
  /-- Number of dummy packets $D$ inserted per block. -/
  D : ℕ
  /-- Average channel power gain $\Omega_{\mathrm{B}}$ on the Alice–Bob link. -/
  ΩB : ℝ
  /-- Average channel power gain $\Omega_{\mathrm{E}}$ on the Alice–Eve link. -/
  ΩE : ℝ
  /-- Noise variance $\sigma_{\mathrm{B}}^2$ at Bob. -/
  σBSq : ℝ
  /-- Noise variance $\sigma_{\mathrm{E}}^2$ at Eve. -/
  σESq : ℝ
  /-- Target transmission rate $R_t$ (bits per channel use). -/
  Rt : ℝ
  /-- Packet transmission slot duration $\tau_q$. -/
  τq : ℝ
  /-- Eavesdropper computation rate $C_{\mathrm{E}}$ (operations per second). -/
  cE : ℝ
  /-- Minimum required block throughput $\eta_{\min}$. -/
  ηMin : ℝ
  /-- Maximum allowable expected packet latency $\ell_{\max}$. -/
  ℓMax : ℝ
  /-- Minimum required resynchronization computation burden $\tau_{\min}$. -/
  τMin : ℝ
  /-- Maximum transmit power budget $P_{\max}$. -/
  pMax : ℝ
  /-- Acknowledgment delay probability mass function $f_{\mathrm{ACK}}$. -/
  fAck : ℕ → ℝ

/-- Expected acknowledgment delay $\mu_{\mathrm{ack}} = \sum_{d=0}^\infty d f_{\mathrm{ACK}}(d)$
derived from `prm.fAck`. -/
def PowerOptProblem.ackMean (prm : PowerOptProblem) : ℝ :=
  ∑' d : ℕ, (d : ℝ) * prm.fAck d

/-- Definitional unfolding of `PowerOptProblem.ackMean`. -/
theorem PowerOptProblem.ackMean_def (prm : PowerOptProblem) :
    prm.ackMean = ∑' d : ℕ, (d : ℝ) * prm.fAck d := (rfl)

/-- Nonnegativity of `PowerOptProblem.ackMean` for nonnegative acknowledgment weights. -/
theorem PowerOptProblem.ackMean_nonneg {prm : PowerOptProblem}
    (hfAck0 : ∀ d, 0 ≤ prm.fAck d) : 0 ≤ prm.ackMean :=
  tsum_nonneg fun d ↦ mul_nonneg (Nat.cast_nonneg d) (hfAck0 d)

/-- Bob's packet success probability at transmit power `P` without intentional interference
($\alpha = 1$). -/
def p1BobSuccess (prm : PowerOptProblem) (P : ℝ) : ℝ :=
  packetSuccessColocated 1 P prm.ΩB prm.σBSq prm.Rt

/-- Definitional unfolding of `p1BobSuccess`. -/
theorem p1BobSuccess_def (prm : PowerOptProblem) (P : ℝ) :
    p1BobSuccess prm P = packetSuccessColocated 1 P prm.ΩB prm.σBSq prm.Rt := (rfl)

/-- Eve's packet success probability at transmit power `P` without intentional interference
($\alpha = 1$). -/
def p1EveSuccess (prm : PowerOptProblem) (P : ℝ) : ℝ :=
  packetSuccessColocated 1 P prm.ΩE prm.σESq prm.Rt

/-- Definitional unfolding of `p1EveSuccess`. -/
theorem p1EveSuccess_def (prm : PowerOptProblem) (P : ℝ) :
    p1EveSuccess prm P = packetSuccessColocated 1 P prm.ΩE prm.σESq prm.Rt := (rfl)

/-- Block throughput $\eta(P, \boldsymbol{\Upsilon}_1)$ in $\mathbb{P}_1$. -/
def p1Throughput (prm : PowerOptProblem) (P : ℝ) : ℝ :=
  blockThroughputExact prm.N prm.D prm.τq (p1BobSuccess prm P) prm.ackMean

/-- Definitional unfolding of `p1Throughput`. -/
theorem p1Throughput_def (prm : PowerOptProblem) (P : ℝ) :
    p1Throughput prm P =
      blockThroughputExact prm.N prm.D prm.τq (p1BobSuccess prm P) prm.ackMean := (rfl)

/-- Expected packet latency $\ell(P, \boldsymbol{\Upsilon}_1)$ in $\mathbb{P}_1$. -/
def p1Latency (prm : PowerOptProblem) (P : ℝ) : ℝ :=
  packetLatencyExact prm.N prm.τq (p1BobSuccess prm P)

/-- Definitional unfolding of `p1Latency`. -/
theorem p1Latency_def (prm : PowerOptProblem) (P : ℝ) :
    p1Latency prm P = packetLatencyExact prm.N prm.τq (p1BobSuccess prm P) := (rfl)

/-- Expected time to first asynchronization $\tau_{\mathrm{asy}}(P, \boldsymbol{\Upsilon}_1)$ in
$\mathbb{P}_1$. -/
def p1TauAsy (prm : PowerOptProblem) (P : ℝ) : ℝ :=
  tauAsyExact prm.N prm.τq (p1BobSuccess prm P) prm.ackMean
    (asyncProbExact prm.N (p1BobSuccess prm P) (p1EveSuccess prm P) prm.fAck)

/-- Definitional unfolding of `p1TauAsy`. -/
theorem p1TauAsy_def (prm : PowerOptProblem) (P : ℝ) :
    p1TauAsy prm P = tauAsyExact prm.N prm.τq (p1BobSuccess prm P) prm.ackMean
      (asyncProbExact prm.N (p1BobSuccess prm P) (p1EveSuccess prm P) prm.fAck) := (rfl)

/-- Expected resynchronization computation burden $\tau_{\mathrm{cmp}}(P, \boldsymbol{\Upsilon}_1)$
in $\mathbb{P}_1$. -/
def p1TauCmp (prm : PowerOptProblem) (P : ℝ) : ℝ :=
  tauCmpExact prm.N prm.D prm.τq (p1BobSuccess prm P) prm.ackMean
    (asyncProbExact prm.N (p1BobSuccess prm P) (p1EveSuccess prm P) prm.fAck) prm.cE

/-- Definitional unfolding of `p1TauCmp`. -/
theorem p1TauCmp_def (prm : PowerOptProblem) (P : ℝ) :
    p1TauCmp prm P = tauCmpExact prm.N prm.D prm.τq (p1BobSuccess prm P) prm.ackMean
      (asyncProbExact prm.N (p1BobSuccess prm P) (p1EveSuccess prm P) prm.fAck) prm.cE := (rfl)

/-- Feasibility predicate for transmit power `P` in problem $\mathbb{P}_1$ (`\label{eq:P1}`). -/
def p1Feasible (prm : PowerOptProblem) (P : ℝ) : Prop :=
  0 < P ∧ P ≤ prm.pMax ∧ prm.ηMin ≤ p1Throughput prm P ∧
    p1Latency prm P ≤ prm.ℓMax ∧ prm.τMin ≤ p1TauCmp prm P

/-- Definitional unfolding of `p1Feasible`. -/
theorem p1Feasible_def (prm : PowerOptProblem) (P : ℝ) :
    p1Feasible prm P = (0 < P ∧ P ≤ prm.pMax ∧ prm.ηMin ≤ p1Throughput prm P ∧
      p1Latency prm P ≤ prm.ℓMax ∧ prm.τMin ≤ p1TauCmp prm P) := (rfl)

/-- Unfolding equivalence for `p1Feasible`. -/
@[simp, grind =] theorem p1Feasible_iff (prm : PowerOptProblem) (P : ℝ) :
    p1Feasible prm P ↔ 0 < P ∧ P ≤ prm.pMax ∧ prm.ηMin ≤ p1Throughput prm P ∧
      p1Latency prm P ≤ prm.ℓMax ∧ prm.τMin ≤ p1TauCmp prm P := Iff.rfl

/-- Optimal objective value $\inf \{ \tau_{\mathrm{asy}}(P, \boldsymbol{\Upsilon}_1) \mid P
\text{ feasible for } \mathbb{P}_1 \}$. -/
def p1OptimalValue (prm : PowerOptProblem) : ℝ :=
  sInf (p1TauAsy prm '' { P | p1Feasible prm P })

/-- Definitional unfolding of `p1OptimalValue`. -/
theorem p1OptimalValue_def (prm : PowerOptProblem) :
    p1OptimalValue prm = sInf (p1TauAsy prm '' { P | p1Feasible prm P }) := (rfl)

/-- Lower boundedness of the feasible objective image of $\mathbb{P}_1$ under nonnegative physical
parameters and nonnegative acknowledgment weights. -/
theorem bddBelow_p1TauAsy_image (prm : PowerOptProblem) (hN : 1 ≤ prm.N)
    (hΩB : 0 < prm.ΩB) (hΩE : 0 < prm.ΩE) (hσB : 0 ≤ prm.σBSq) (hσE : 0 ≤ prm.σESq)
    (hRt : 0 ≤ prm.Rt) (hτq : 0 ≤ prm.τq) (hfAck0 : ∀ d, 0 ≤ prm.fAck d) :
    BddBelow (p1TauAsy prm '' { P | p1Feasible prm P }) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [p1TauAsy_def, tauAsyExact_def]
  have hpB : p1BobSuccess prm P ∈ Ioc 0 1 :=
    packetSuccessColocated_mem_Ioc ⟨zero_lt_one, le_rfl⟩ hP.1 hΩB hσB hRt
  have hpE : p1EveSuccess prm P ∈ Ioc 0 1 :=
    packetSuccessColocated_mem_Ioc ⟨zero_lt_one, le_rfl⟩ hP.1 hΩE hσE hRt
  have hasync := asyncProbExact_nonneg hN ⟨hpB.1.le, hpB.2⟩ ⟨hpE.1.le, hpE.2⟩ hfAck0
  exact mul_nonneg (div_nonneg hτq hasync)
    (add_nonneg (div_nonneg (nat_add_erdosBorwein_nonneg prm.N) hpB.1.le)
      (prm.ackMean_nonneg hfAck0))

/-- Any feasible transmit power `P` upper-bounds `p1OptimalValue prm` when the feasible objective
set is bounded below. -/
theorem p1OptimalValue_le {prm : PowerOptProblem} {P : ℝ}
    (hbdd : BddBelow (p1TauAsy prm '' { P | p1Feasible prm P })) (hP : p1Feasible prm P) :
    p1OptimalValue prm ≤ p1TauAsy prm P :=
  csInf_le hbdd ⟨P, hP, rfl⟩

/-- Any uniform lower bound across feasible transmit powers lower-bounds `p1OptimalValue prm`
whenever the feasible set is nonempty. -/
theorem le_p1OptimalValue {prm : PowerOptProblem} {c : ℝ}
    (hne : { P | p1Feasible prm P }.Nonempty)
    (hc : ∀ P, p1Feasible prm P → c ≤ p1TauAsy prm P) :
    c ≤ p1OptimalValue prm := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hc P hP

/-- Compact-domain existence of an optimal transmit power `P*` for $\mathbb{P}_1$ on
`{ P ∈ Set.Icc pMin prm.pMax | p1Feasible prm P }`. -/
theorem exists_isMinOn_p1_compact (prm : PowerOptProblem) {pMin : ℝ} (hpMin : 0 < pMin)
    (hN : 1 ≤ prm.N) (hΩB : 0 < prm.ΩB) (hΩE : 0 < prm.ΩE)
    (hσB : 0 ≤ prm.σBSq) (hσE : 0 ≤ prm.σESq) (hRt : 0 ≤ prm.Rt)
    (hτq : 0 < prm.τq) (hτMin : 0 < prm.τMin) (hfAck0 : ∀ d, 0 ≤ prm.fAck d)
    (hfAck1 : HasSum prm.fAck 1) (hne : { P ∈ Icc pMin prm.pMax | p1Feasible prm P }.Nonempty) :
    ∃ PStar ∈ { P ∈ Icc pMin prm.pMax | p1Feasible prm P },
      IsMinOn (p1TauAsy prm) { P ∈ Icc pMin prm.pMax | p1Feasible prm P } PStar := by
  have hIcc_pos : Icc pMin prm.pMax ⊆ Ioi 0 := fun P hP ↦ lt_of_lt_of_le hpMin hP.1
  have hpB_cont : ContinuousOn (p1BobSuccess prm) (Icc pMin prm.pMax) :=
    (continuousOn_packetSuccessColocated_power ⟨zero_lt_one, le_rfl⟩ hΩB).mono hIcc_pos
  have hpE_cont : ContinuousOn (p1EveSuccess prm) (Icc pMin prm.pMax) :=
    (continuousOn_packetSuccessColocated_power ⟨zero_lt_one, le_rfl⟩ hΩE).mono hIcc_pos
  have hpB_mem : ∀ P ∈ Icc pMin prm.pMax, p1BobSuccess prm P ∈ Ioc 0 1 := fun P hP ↦
    packetSuccessColocated_mem_Ioc ⟨zero_lt_one, le_rfl⟩ (hIcc_pos hP) hΩB hσB hRt
  have hpE_mem : ∀ P ∈ Icc pMin prm.pMax, p1EveSuccess prm P ∈ Ioc 0 1 := fun P hP ↦
    packetSuccessColocated_mem_Ioc ⟨zero_lt_one, le_rfl⟩ (hIcc_pos hP) hΩE hσE hRt
  exact exists_isMinOn_feasible_Icc prm.D hN hτq (prm.ackMean_nonneg hfAck0) hτMin hfAck0
    hfAck1 hpB_cont hpE_cont hpB_mem hpE_mem
    (fun P hP ↦ by
      simp only [p1Feasible_iff, p1Throughput_def, p1Latency_def, p1TauCmp_def]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hIcc_pos hP, hP.2, h⟩⟩)
    hne

/-- Infinite-gain eavesdropper limit in Section V-C: at fixed transmit power `P`, as
`ΩE → ∞`, Eve's packet success probability without intentional interference converges to `1`. -/
theorem tendsto_p1EveSuccess_gain_atTop (prm : PowerOptProblem) (P : ℝ) :
    Tendsto (fun ΩE ↦ p1EveSuccess { prm with ΩE := ΩE } P) atTop (𝓝 1) := by
  simpa only [p1EveSuccess_def, packetSuccessEveWorstCase_one_alloc] using
    tendsto_packetSuccessColocated_gain_atTop 1 P prm.σESq prm.Rt

/-- Strong-eavesdropper limitation of transmit-power adaptation ($\mathbb{P}_1$): at any fixed
transmit power `P > 0`, as `ΩE → ∞`, Eve's packet success probability tends to `1`, driving
`p1TauAsy` above every finite threshold `M`. -/
theorem p1_strong_eavesdropper_limitation (prm : PowerOptProblem) {P : ℝ} (hP : 0 < P)
    (hN : 1 ≤ prm.N) (hΩB : 0 < prm.ΩB) (hσB : 0 ≤ prm.σBSq) (hσE : 0 < prm.σESq)
    (hRt : 0 < prm.Rt) (hτq : 0 < prm.τq) (hfAck0 : ∀ d, 0 ≤ prm.fAck d)
    (hfAck1 : HasSum prm.fAck 1) (hpos : ∃ d, 0 < prm.fAck d) (M : ℝ) :
    ∀ᶠ ΩE in atTop, M < p1TauAsy { prm with ΩE := ΩE } P := by
  have hpB : p1BobSuccess prm P ∈ Ioc 0 1 :=
    packetSuccessColocated_mem_Ioc ⟨zero_lt_one, le_rfl⟩ hP hΩB hσB hRt.le
  have hpE_tendsto :
      Tendsto (fun ΩE ↦ p1EveSuccess { prm with ΩE := ΩE } P) atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_p1EveSuccess_gain_atTop prm P) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ΩE hΩE
    have hmem := packetSuccessColocated_mem_Ioc ⟨zero_lt_one, le_rfl⟩ hP hΩE hσE.le hRt.le
    exact ⟨hmem.1.le, hmem.2⟩
  have hasync_cont : ContinuousWithinAt
      (fun pE ↦ asyncProbExact prm.N (p1BobSuccess prm P) pE prm.fAck) (Icc 0 1) 1 :=
    ((continuousOn_asyncProbExact hN hfAck0 hfAck1).continuousWithinAt
      ⟨hpB, ⟨zero_le_one, le_rfl⟩⟩).comp
      (continuousWithinAt_const.prodMk continuousWithinAt_id)
      (fun _ hpE ↦ ⟨hpB, hpE⟩)
  have hasync_pos : ∀ᶠ ΩE in atTop,
      0 < asyncProbExact prm.N (p1BobSuccess prm P)
        (p1EveSuccess { prm with ΩE := ΩE } P) prm.fAck := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ΩE hΩE
    have hpE_pos := packetSuccessColocated_pos P ΩE prm.σESq ⟨zero_lt_one, le_rfl⟩ hRt.le
    have hpE_lt := packetSuccessColocated_lt_one ⟨zero_lt_one, le_rfl⟩ hP hΩE hσE.le hRt
      (Or.inl hσE)
    exact asyncProbExact_pos hN hpB ⟨hpE_pos.le, hpE_lt⟩ hfAck0 hfAck1 hpos
  have hpAsy_tendsto : Tendsto
      (fun ΩE ↦ asyncProbExact prm.N (p1BobSuccess prm P)
        (p1EveSuccess { prm with ΩE := ΩE } P) prm.fAck) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ hasync_pos
    simpa only [Function.comp_def, asyncProbExact_one hN (p1BobSuccess prm P) prm.fAck] using
      hasync_cont.tendsto.comp hpE_tendsto
  have hL : 0 < prm.τq * (((prm.N : ℝ) + erdosBorweinPartial prm.N) /
      p1BobSuccess prm P + prm.ackMean) :=
    mul_pos hτq (add_pos_of_pos_of_nonneg
      (div_pos (nat_add_erdosBorwein_pos hN) hpB.1) (prm.ackMean_nonneg hfAck0))
  have htau_tendsto : Tendsto (fun ΩE ↦ p1TauAsy { prm with ΩE := ΩE } P) atTop atTop := by
    have hmul : Tendsto (fun ΩE ↦
        (prm.τq * (((prm.N : ℝ) + erdosBorweinPartial prm.N) /
          p1BobSuccess prm P + prm.ackMean)) *
          (asyncProbExact prm.N (p1BobSuccess prm P)
            (p1EveSuccess { prm with ΩE := ΩE } P) prm.fAck)⁻¹) atTop atTop :=
      Tendsto.const_mul_atTop hL (tendsto_inv_nhdsGT_zero.comp hpAsy_tendsto)
    refine hmul.congr fun ΩE ↦ ?_
    simp only [p1TauAsy_def, tauAsyExact_def, p1BobSuccess_def, PowerOptProblem.ackMean_def,
      div_eq_mul_inv]
    ring
  filter_upwards [tendsto_atTop.mp htau_tendsto (M + 1)] with ΩE hΩE
  linarith

end ProblemP1

/-! ### 3. Section V-D Intentional-Interference Optimization Problem $\mathbb{P}_2$ -/

section ProblemP2

/-- Fixed system parameter tuple $\boldsymbol{\Upsilon}_2$ for the worst-case
intentional-interference optimization problem $\mathbb{P}_2$ ($P = P_{\max}$,
$\Omega_{\mathrm{E}} = \infty$, `\label{eq:P2_artificial_noise}`). -/
structure InterferenceOptProblem where
  /-- Number of native packets $N$ per block. -/
  N : ℕ
  /-- Number of dummy packets $D$ inserted per block. -/
  D : ℕ
  /-- Fixed total transmit power $P_{\max}$. -/
  pMax : ℝ
  /-- Average channel power gain $\Omega_{\mathrm{B}}$ on the Alice–Bob link. -/
  ΩB : ℝ
  /-- Noise variance $\sigma_{\mathrm{B}}^2$ at Bob. -/
  σBSq : ℝ
  /-- Noise variance $\sigma_{\mathrm{E}}^2$ at Eve. -/
  σESq : ℝ
  /-- Target transmission rate $R_t$ (bits per channel use). -/
  Rt : ℝ
  /-- Packet transmission slot duration $\tau_q$. -/
  τq : ℝ
  /-- Eavesdropper computation rate $C_{\mathrm{E}}$ (operations per second). -/
  cE : ℝ
  /-- Minimum required block throughput $\eta_{\min}$. -/
  ηMin : ℝ
  /-- Maximum allowable expected packet latency $\ell_{\max}$. -/
  ℓMax : ℝ
  /-- Minimum required resynchronization computation burden $\tau_{\min}$. -/
  τMin : ℝ
  /-- Acknowledgment delay probability mass function $f_{\mathrm{ACK}}$. -/
  fAck : ℕ → ℝ

/-- Expected acknowledgment delay $\mu_{\mathrm{ack}} = \sum_{d=0}^\infty d f_{\mathrm{ACK}}(d)$
derived from `prm.fAck`. -/
def InterferenceOptProblem.ackMean (prm : InterferenceOptProblem) : ℝ :=
  ∑' d : ℕ, (d : ℝ) * prm.fAck d

/-- Definitional unfolding of `InterferenceOptProblem.ackMean`. -/
theorem InterferenceOptProblem.ackMean_def (prm : InterferenceOptProblem) :
    prm.ackMean = ∑' d : ℕ, (d : ℝ) * prm.fAck d := (rfl)

/-- Nonnegativity of `InterferenceOptProblem.ackMean` for nonnegative acknowledgment weights. -/
theorem InterferenceOptProblem.ackMean_nonneg {prm : InterferenceOptProblem}
    (hfAck0 : ∀ d, 0 ≤ prm.fAck d) : 0 ≤ prm.ackMean :=
  tsum_nonneg fun d ↦ mul_nonneg (Nat.cast_nonneg d) (hfAck0 d)

/-- Bob's packet success probability at $P = P_{\max}$ and signal power-allocation fraction
`α`. -/
def p2BobSuccess (prm : InterferenceOptProblem) (α : ℝ) : ℝ :=
  packetSuccessColocated α prm.pMax prm.ΩB prm.σBSq prm.Rt

/-- Definitional unfolding of `p2BobSuccess`. -/
theorem p2BobSuccess_def (prm : InterferenceOptProblem) (α : ℝ) :
    p2BobSuccess prm α = packetSuccessColocated α prm.pMax prm.ΩB prm.σBSq prm.Rt := (rfl)

/-- Eve's worst-case packet success probability $\mathrm{P}_{\mathrm{E}}^{\infty}(\alpha, R_t) =
\frac{\alpha}{\alpha + \nu(R_t)(1 - \alpha)}$ in `\label{eq:PtP_P_succ_Eve_upperbound}`. -/
def p2EveWorstSuccess (prm : InterferenceOptProblem) (α : ℝ) : ℝ :=
  packetSuccessEveWorstCase α prm.Rt

/-- Definitional unfolding of `p2EveWorstSuccess`. -/
theorem p2EveWorstSuccess_def (prm : InterferenceOptProblem) (α : ℝ) :
    p2EveWorstSuccess prm α = packetSuccessEveWorstCase α prm.Rt := (rfl)

/-- Block throughput $\eta(\alpha, \boldsymbol{\Upsilon}_2)$ in $\mathbb{P}_2$. -/
def p2Throughput (prm : InterferenceOptProblem) (α : ℝ) : ℝ :=
  blockThroughputExact prm.N prm.D prm.τq (p2BobSuccess prm α) prm.ackMean

/-- Definitional unfolding of `p2Throughput`. -/
theorem p2Throughput_def (prm : InterferenceOptProblem) (α : ℝ) :
    p2Throughput prm α =
      blockThroughputExact prm.N prm.D prm.τq (p2BobSuccess prm α) prm.ackMean := (rfl)

/-- Expected packet latency $\ell(\alpha, \boldsymbol{\Upsilon}_2)$ in $\mathbb{P}_2$. -/
def p2Latency (prm : InterferenceOptProblem) (α : ℝ) : ℝ :=
  packetLatencyExact prm.N prm.τq (p2BobSuccess prm α)

/-- Definitional unfolding of `p2Latency`. -/
theorem p2Latency_def (prm : InterferenceOptProblem) (α : ℝ) :
    p2Latency prm α = packetLatencyExact prm.N prm.τq (p2BobSuccess prm α) := (rfl)

/-- Worst-case expected time to first asynchronization $\tau_{\mathrm{asy}}^{\mathrm{upp}}(\alpha)$
evaluated at $\Omega_{\mathrm{E}} \to \infty$ in $\mathbb{P}_2$. -/
def p2TauAsyUpp (prm : InterferenceOptProblem) (α : ℝ) : ℝ :=
  tauAsyExact prm.N prm.τq (p2BobSuccess prm α) prm.ackMean
    (asyncProbExact prm.N (p2BobSuccess prm α) (p2EveWorstSuccess prm α) prm.fAck)

/-- Definitional unfolding of `p2TauAsyUpp`. -/
theorem p2TauAsyUpp_def (prm : InterferenceOptProblem) (α : ℝ) :
    p2TauAsyUpp prm α = tauAsyExact prm.N prm.τq (p2BobSuccess prm α) prm.ackMean
      (asyncProbExact prm.N (p2BobSuccess prm α) (p2EveWorstSuccess prm α) prm.fAck) := (rfl)

/-- Worst-case expected resynchronization computation burden $\tau_{\mathrm{cmp}}(\alpha,
\boldsymbol{\Upsilon}_2)$ in $\mathbb{P}_2$. -/
def p2TauCmpUpp (prm : InterferenceOptProblem) (α : ℝ) : ℝ :=
  tauCmpExact prm.N prm.D prm.τq (p2BobSuccess prm α) prm.ackMean
    (asyncProbExact prm.N (p2BobSuccess prm α) (p2EveWorstSuccess prm α) prm.fAck) prm.cE

/-- Definitional unfolding of `p2TauCmpUpp`. -/
theorem p2TauCmpUpp_def (prm : InterferenceOptProblem) (α : ℝ) :
    p2TauCmpUpp prm α = tauCmpExact prm.N prm.D prm.τq (p2BobSuccess prm α) prm.ackMean
      (asyncProbExact prm.N (p2BobSuccess prm α) (p2EveWorstSuccess prm α) prm.fAck) prm.cE := (rfl)

/-- Feasibility predicate for power-allocation factor `α` in problem $\mathbb{P}_2$
(`\label{eq:P2_artificial_noise}`). -/
def p2Feasible (prm : InterferenceOptProblem) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ prm.ηMin ≤ p2Throughput prm α ∧
    p2Latency prm α ≤ prm.ℓMax ∧ prm.τMin ≤ p2TauCmpUpp prm α

/-- Definitional unfolding of `p2Feasible`. -/
theorem p2Feasible_def (prm : InterferenceOptProblem) (α : ℝ) :
    p2Feasible prm α = (0 < α ∧ α ≤ 1 ∧ prm.ηMin ≤ p2Throughput prm α ∧
      p2Latency prm α ≤ prm.ℓMax ∧ prm.τMin ≤ p2TauCmpUpp prm α) := (rfl)

/-- Unfolding equivalence for `p2Feasible`. -/
@[simp, grind =] theorem p2Feasible_iff (prm : InterferenceOptProblem) (α : ℝ) :
    p2Feasible prm α ↔ 0 < α ∧ α ≤ 1 ∧ prm.ηMin ≤ p2Throughput prm α ∧
      p2Latency prm α ≤ prm.ℓMax ∧ prm.τMin ≤ p2TauCmpUpp prm α := Iff.rfl

/-- Optimal worst-case objective value $\tau_{\mathrm{asy}}^{\mathrm{upp}*} =
\inf \{ \tau_{\mathrm{asy}}^{\mathrm{upp}}(\alpha) \mid \alpha \text{ feasible for } \mathbb{P}_2
\}$. -/
def p2OptimalValue (prm : InterferenceOptProblem) : ℝ :=
  sInf (p2TauAsyUpp prm '' { α | p2Feasible prm α })

/-- Definitional unfolding of `p2OptimalValue`. -/
theorem p2OptimalValue_def (prm : InterferenceOptProblem) :
    p2OptimalValue prm = sInf (p2TauAsyUpp prm '' { α | p2Feasible prm α }) := (rfl)

/-- Lower boundedness of the feasible objective image of $\mathbb{P}_2$ under nonnegative physical
parameters and nonnegative acknowledgment weights. -/
theorem bddBelow_p2TauAsyUpp_image (prm : InterferenceOptProblem) (hN : 1 ≤ prm.N)
    (hpMax : 0 < prm.pMax) (hΩB : 0 < prm.ΩB) (hσB : 0 ≤ prm.σBSq) (hRt : 0 ≤ prm.Rt)
    (hτq : 0 ≤ prm.τq) (hfAck0 : ∀ d, 0 ≤ prm.fAck d) :
    BddBelow (p2TauAsyUpp prm '' { α | p2Feasible prm α }) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  rw [p2TauAsyUpp_def, tauAsyExact_def]
  have hpB : p2BobSuccess prm α ∈ Ioc 0 1 :=
    packetSuccessColocated_mem_Ioc ⟨hα.1, hα.2.1⟩ hpMax hΩB hσB hRt
  have hpE : p2EveWorstSuccess prm α ∈ Icc 0 1 :=
    ⟨(packetSuccessEveWorstCase_pos ⟨hα.1, hα.2.1⟩ hRt).le,
      packetSuccessEveWorstCase_le_one ⟨hα.1.le, hα.2.1⟩ hRt⟩
  have hasync := asyncProbExact_nonneg hN ⟨hpB.1.le, hpB.2⟩ hpE hfAck0
  exact mul_nonneg (div_nonneg hτq hasync)
    (add_nonneg (div_nonneg (nat_add_erdosBorwein_nonneg prm.N) hpB.1.le)
      (prm.ackMean_nonneg hfAck0))

/-- Any feasible power allocation `α` upper-bounds `p2OptimalValue prm` when the feasible
objective set is bounded below. -/
theorem p2OptimalValue_le {prm : InterferenceOptProblem} {α : ℝ}
    (hbdd : BddBelow (p2TauAsyUpp prm '' { α | p2Feasible prm α })) (hα : p2Feasible prm α) :
    p2OptimalValue prm ≤ p2TauAsyUpp prm α :=
  csInf_le hbdd ⟨α, hα, rfl⟩

/-- Any uniform lower bound across feasible allocations lower-bounds `p2OptimalValue prm`
whenever the feasible set is nonempty. -/
theorem le_p2OptimalValue {prm : InterferenceOptProblem} {c : ℝ}
    (hne : { α | p2Feasible prm α }.Nonempty)
    (hc : ∀ α, p2Feasible prm α → c ≤ p2TauAsyUpp prm α) :
    c ≤ p2OptimalValue prm := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  exact hc α hα

/-- Compact-domain existence of an optimal power-allocation factor `α*` for $\mathbb{P}_2$ on
`{ α ∈ Set.Icc αMin 1 | p2Feasible prm α }`. -/
theorem exists_isMinOn_p2_compact (prm : InterferenceOptProblem) {αMin : ℝ} (hαMin : 0 < αMin)
    (hN : 1 ≤ prm.N) (hpMax : 0 < prm.pMax) (hΩB : 0 < prm.ΩB)
    (hσB : 0 ≤ prm.σBSq) (hRt : 0 < prm.Rt)
    (hτq : 0 < prm.τq) (hτMin : 0 < prm.τMin) (hfAck0 : ∀ d, 0 ≤ prm.fAck d)
    (hfAck1 : HasSum prm.fAck 1) (hne : { α ∈ Icc αMin 1 | p2Feasible prm α }.Nonempty) :
    ∃ αStar ∈ { α ∈ Icc αMin 1 | p2Feasible prm α },
      IsMinOn (p2TauAsyUpp prm) { α ∈ Icc αMin 1 | p2Feasible prm α } αStar := by
  have hIcc_Ioc : Icc αMin 1 ⊆ Ioc 0 1 := fun α hα ↦ ⟨lt_of_lt_of_le hαMin hα.1, hα.2⟩
  have hIcc_01 : Icc αMin 1 ⊆ Icc 0 1 := fun α hα ↦ ⟨hαMin.le.trans hα.1, hα.2⟩
  have hpB_cont : ContinuousOn (p2BobSuccess prm) (Icc αMin 1) :=
    (continuousOn_packetSuccessColocated_alloc hpMax hΩB hRt.le).mono hIcc_Ioc
  have hpE_cont : ContinuousOn (p2EveWorstSuccess prm) (Icc αMin 1) :=
    (continuousOn_packetSuccessEveWorstCase_alloc hRt).mono hIcc_01
  have hpB_mem : ∀ α ∈ Icc αMin 1, p2BobSuccess prm α ∈ Ioc 0 1 := fun α hα ↦
    packetSuccessColocated_mem_Ioc (hIcc_Ioc hα) hpMax hΩB hσB hRt.le
  have hpE_mem : ∀ α ∈ Icc αMin 1, p2EveWorstSuccess prm α ∈ Ioc 0 1 := fun α hα ↦
    ⟨packetSuccessEveWorstCase_pos (hIcc_Ioc hα) hRt.le,
      packetSuccessEveWorstCase_le_one (hIcc_01 hα) hRt.le⟩
  exact exists_isMinOn_feasible_Icc prm.D hN hτq (prm.ackMean_nonneg hfAck0) hτMin hfAck0
    hfAck1 hpB_cont hpE_cont hpB_mem hpE_mem
    (fun α hα ↦ by
      simp only [p2Feasible_iff, p2Throughput_def, p2Latency_def, p2TauCmpUpp_def]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨(hIcc_Ioc hα).1, hα.2, h⟩⟩)
    hne

/-- Worst-case guarantee of Section V-D: for EVERY finite eavesdropper channel gain `ΩE ≥ 0`,
every `α ∈ (0, 1)`, and $R_t > 0$, the true expected time to first asynchronization is
upper-bounded by `p2TauAsyUpp prm α`. -/
theorem tauAsyExact_le_p2TauAsyUpp (prm : InterferenceOptProblem) {α ΩE : ℝ}
    (hα : α ∈ Ioo 0 1) (hΩE : 0 ≤ ΩE) (hN : 1 ≤ prm.N) (hpMax : 0 < prm.pMax)
    (hΩB : 0 < prm.ΩB) (hσB : 0 ≤ prm.σBSq) (hσE : 0 ≤ prm.σESq) (hRt : 0 < prm.Rt)
    (hτq : 0 ≤ prm.τq) (hfAck0 : ∀ d, 0 ≤ prm.fAck d) (hfAck1 : HasSum prm.fAck 1)
    (hpos : ∃ d, 0 < prm.fAck d) :
    tauAsyExact prm.N prm.τq (p2BobSuccess prm α) prm.ackMean
      (asyncProbExact prm.N (p2BobSuccess prm α)
        (packetSuccessColocated α prm.pMax ΩE prm.σESq prm.Rt) prm.fAck) ≤
      p2TauAsyUpp prm α := by
  have hα_Ioc : α ∈ Ioc 0 1 := ⟨hα.1, hα.2.le⟩
  have hpB : p2BobSuccess prm α ∈ Ioc 0 1 :=
    packetSuccessColocated_mem_Ioc hα_Ioc hpMax hΩB hσB hRt.le
  have hpE_wc : p2EveWorstSuccess prm α ∈ Ioo 0 1 :=
    packetSuccessEveWorstCase_mem_Ioo hα hRt
  have hasync_pos : 0 < asyncProbExact prm.N (p2BobSuccess prm α)
      (p2EveWorstSuccess prm α) prm.fAck :=
    asyncProbExact_pos hN hpB ⟨hpE_wc.1.le, hpE_wc.2⟩ hfAck0 hfAck1 hpos
  have hpE_pos : 0 < packetSuccessColocated α prm.pMax ΩE prm.σESq prm.Rt :=
    packetSuccessColocated_pos prm.pMax ΩE prm.σESq hα_Ioc hRt.le
  have hpE_le_wc : packetSuccessColocated α prm.pMax ΩE prm.σESq prm.Rt ≤
      p2EveWorstSuccess prm α := by
    rw [p2EveWorstSuccess_def]
    rcases hΩE.eq_or_lt with rfl | hΩE_pos
    · rw [packetSuccessColocated_eq_worstCase_mul_exp]
      simp
    · exact packetSuccessColocated_le_eveWorstCase hα_Ioc hpMax hΩE_pos hσE hRt.le
  have hpAsy_le : asyncProbExact prm.N (p2BobSuccess prm α) (p2EveWorstSuccess prm α) prm.fAck ≤
      asyncProbExact prm.N (p2BobSuccess prm α)
        (packetSuccessColocated α prm.pMax ΩE prm.σESq prm.Rt) prm.fAck :=
    antitoneOn_asyncProbExact hN ⟨hpB.1.le, hpB.2⟩ hfAck0 hfAck1
      ⟨hpE_pos.le, hpE_le_wc.trans hpE_wc.2.le⟩ ⟨hpE_wc.1.le, hpE_wc.2.le⟩ hpE_le_wc
  rw [p2TauAsyUpp_def, tauAsyExact_def, tauAsyExact_def]
  have hnum_nn : 0 ≤ prm.τq * (((prm.N : ℝ) + erdosBorweinPartial prm.N) /
      p2BobSuccess prm α + prm.ackMean) :=
    mul_nonneg hτq (add_nonneg (div_nonneg (nat_add_erdosBorwein_nonneg prm.N) hpB.1.le)
      (prm.ackMean_nonneg hfAck0))
  have hr : ∀ pAsy : ℝ, (prm.τq / pAsy) * (((prm.N : ℝ) + erdosBorweinPartial prm.N) /
      p2BobSuccess prm α + prm.ackMean) = (prm.τq * (((prm.N : ℝ) + erdosBorweinPartial prm.N) /
      p2BobSuccess prm α + prm.ackMean)) / pAsy := fun _ ↦ by ring
  rw [hr, hr]
  exact div_le_div_of_nonneg_left hnum_nn hasync_pos hpAsy_le

end ProblemP2

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private def detTwoAckPmf (t : ℕ) : ℝ :=
  if t = 2 then 1 else 0

private lemma detTwoAckPmf_nonneg (t : ℕ) : 0 ≤ detTwoAckPmf t := by
  dsimp [detTwoAckPmf]
  split_ifs <;> norm_num

private lemma hasSum_detTwoAckPmf : HasSum detTwoAckPmf 1 := by
  have h : detTwoAckPmf = Pi.single 2 (1 : ℝ) := by
    ext t
    dsimp [detTwoAckPmf]
    by_cases ht : t = 2 <;> simp [ht]
  rw [h]
  exact hasSum_single 2 fun t ht ↦ Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) ht 1

private lemma ackMean_detTwoAckPmf : ∑' d : ℕ, (d : ℝ) * detTwoAckPmf d = 2 := by
  rw [tsum_eq_single 2]
  · simp [detTwoAckPmf]
  · intro d hd
    simp [detTwoAckPmf, hd]

/-- Joint intended-domain non-vacuity witness for Section V: under the Section VI physical
parameters ($N = 40$, $D = 10$, $P_{\max} = 1\,\mathrm{W}$, $\alpha = 1/2$,
$R_t = 2\,\mathrm{bpcu}$, $\tau_q = 10^{-3}\,\mathrm{s}$, $\mu_{\mathrm{ack}} = 2$,
$C_{\mathrm{E}} = 10^{12}$, $\Omega_{\mathrm{B}} = 1$, $\Omega_{\mathrm{E}} = 10$,
$\sigma_{\mathrm{B}}^2 = \sigma_{\mathrm{E}}^2 = 10^{-13}\,\mathrm{W}$), there exist strictly
positive throughput, latency, and computational-security thresholds simultaneously satisfied by
$P = 1$ in $\mathbb{P}_1$ and $\alpha = 1/2$ in $\mathbb{P}_2$, with strictly positive
interpretation uncertainty and strictly positive worst-case asynchronization time. -/
theorem joint_intended_domain_nonvacuity :
    ∃ (prm1 : PowerOptProblem) (prm2 : InterferenceOptProblem),
      prm1.N = 40 ∧ prm1.D = 10 ∧ prm1.pMax = 1 ∧ prm1.Rt = 2 ∧
      prm1.τq = (10 : ℝ) ^ (-3 : ℤ) ∧ prm1.ackMean = 2 ∧ prm1.cE = (10 : ℝ) ^ (12 : ℕ) ∧
      prm2.N = 40 ∧ prm2.D = 10 ∧ prm2.pMax = 1 ∧ prm2.Rt = 2 ∧
      prm2.τq = (10 : ℝ) ^ (-3 : ℤ) ∧ prm2.ackMean = 2 ∧ prm2.cE = (10 : ℝ) ^ (12 : ℕ) ∧
      0 < prm1.ηMin ∧ 0 < prm1.τMin ∧ 0 < prm1.ℓMax ∧
      0 < prm2.ηMin ∧ 0 < prm2.τMin ∧ 0 < prm2.ℓMax ∧
      0 < interpretationUncertainty prm1.N prm1.D ∧
      0 < p2TauAsyUpp prm2 (1 / 2) ∧
      p1Feasible prm1 1 ∧
      p2Feasible prm2 (1 / 2) := by
  let σSq : ℝ := (10 : ℝ) ^ (-13 : ℤ)
  let τq0 : ℝ := (10 : ℝ) ^ (-3 : ℤ)
  let cE0 : ℝ := (10 : ℝ) ^ (12 : ℕ)
  let base1 : PowerOptProblem :=
    { N := 40, D := 10, ΩB := 1, ΩE := 10, σBSq := σSq, σESq := σSq,
      Rt := 2, τq := τq0, cE := cE0,
      ηMin := 0, ℓMax := 0, τMin := 0, pMax := 1, fAck := detTwoAckPmf }
  let base2 : InterferenceOptProblem :=
    { N := 40, D := 10, pMax := 1, ΩB := 1, σBSq := σSq, σESq := σSq,
      Rt := 2, τq := τq0, cE := cE0,
      ηMin := 0, ℓMax := 0, τMin := 0, fAck := detTwoAckPmf }
  let prm1 : PowerOptProblem :=
    { base1 with
      ηMin := p1Throughput base1 1
      ℓMax := p1Latency base1 1
      τMin := p1TauCmp base1 1 }
  let prm2 : InterferenceOptProblem :=
    { base2 with
      ηMin := p2Throughput base2 (1 / 2)
      ℓMax := p2Latency base2 (1 / 2)
      τMin := p2TauCmpUpp base2 (1 / 2) }
  have hσ_pos : 0 < σSq := by dsimp [σSq]; positivity
  have hτq_pos : 0 < τq0 := by dsimp [τq0]; positivity
  have hcE_pos : 0 < cE0 := by dsimp [cE0]; positivity
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hRt : (0 : ℝ) < 2 := by norm_num
  have hα1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hαHalf : (1 / 2 : ℝ) ∈ Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hpB1_mem : p1BobSuccess base1 1 ∈ Ioo 0 1 :=
    ⟨packetSuccessColocated_pos 1 1 σSq hα1 hRt.le,
      packetSuccessColocated_lt_one hα1 h1 h1 hσ_pos.le hRt (Or.inl hσ_pos)⟩
  have hpE1_mem : p1EveSuccess base1 1 ∈ Ico 0 1 :=
    ⟨(packetSuccessColocated_pos 1 10 σSq hα1 hRt.le).le,
      packetSuccessColocated_lt_one hα1 h1 h10 hσ_pos.le hRt (Or.inl hσ_pos)⟩
  have hpB2_mem : p2BobSuccess base2 (1 / 2) ∈ Ioo 0 1 :=
    ⟨packetSuccessColocated_pos 1 1 σSq hαHalf hRt.le,
      packetSuccessColocated_lt_one hαHalf h1 h1 hσ_pos.le hRt (Or.inl hσ_pos)⟩
  have hpE2_mem : p2EveWorstSuccess base2 (1 / 2) ∈ Ico 0 1 :=
    ⟨(packetSuccessEveWorstCase_pos hαHalf hRt.le).le,
      packetSuccessEveWorstCase_lt_one ⟨by norm_num, by norm_num⟩ hRt⟩
  have hasy1_pos :
      0 < asyncProbExact 40 (p1BobSuccess base1 1) (p1EveSuccess base1 1) detTwoAckPmf :=
    asyncProbExact_pos (by decide) ⟨hpB1_mem.1, hpB1_mem.2.le⟩ hpE1_mem
      detTwoAckPmf_nonneg hasSum_detTwoAckPmf ⟨2, by simp [detTwoAckPmf]⟩
  have hasy2_pos : 0 < asyncProbExact 40 (p2BobSuccess base2 (1 / 2))
      (p2EveWorstSuccess base2 (1 / 2)) detTwoAckPmf :=
    asyncProbExact_pos (by decide) ⟨hpB2_mem.1, hpB2_mem.2.le⟩ hpE2_mem
      detTwoAckPmf_nonneg hasSum_detTwoAckPmf ⟨2, by simp [detTwoAckPmf]⟩
  have hack1_nn : 0 ≤ base1.ackMean := base1.ackMean_nonneg detTwoAckPmf_nonneg
  have hack2_nn : 0 ≤ base2.ackMean := base2.ackMean_nonneg detTwoAckPmf_nonneg
  have hη1_pos : 0 < prm1.ηMin :=
    blockThroughputExact_pos (by decide : 10 < 40) hτq_pos hpB1_mem.1 hack1_nn
  have hℓ1_pos : 0 < prm1.ℓMax :=
    packetLatencyExact_pos (by decide : 1 ≤ 40) hτq_pos hpB1_mem.1
  have hch : 0 < ((40).choose 10 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by decide))
  have hτ1_pos : 0 < prm1.τMin := by
    change 0 < tauCmpExact 40 10 τq0 (p1BobSuccess base1 1) base1.ackMean
      (asyncProbExact 40 (p1BobSuccess base1 1) (p1EveSuccess base1 1) detTwoAckPmf) cE0
    rw [tauCmpExact_def]
    have hden : 0 < τq0 * ((40 : ℝ) + erdosBorweinPartial 40 +
        p1BobSuccess base1 1 * base1.ackMean) :=
      mul_pos hτq_pos (add_pos_of_pos_of_nonneg
        (nat_add_erdosBorwein_pos (by decide : 1 ≤ 40)) (mul_nonneg hpB1_mem.1.le hack1_nn))
    exact div_pos (mul_pos hch (mul_pos (mul_pos (mul_pos (by norm_num) hpB1_mem.1) hasy1_pos)
      (inv_pos.mpr hcE_pos))) hden
  have hη2_pos : 0 < prm2.ηMin :=
    blockThroughputExact_pos (by decide : 10 < 40) hτq_pos hpB2_mem.1 hack2_nn
  have hℓ2_pos : 0 < prm2.ℓMax :=
    packetLatencyExact_pos (by decide : 1 ≤ 40) hτq_pos hpB2_mem.1
  have hτ2_pos : 0 < prm2.τMin := by
    change 0 < tauCmpExact 40 10 τq0 (p2BobSuccess base2 (1 / 2)) base2.ackMean
      (asyncProbExact 40 (p2BobSuccess base2 (1 / 2))
        (p2EveWorstSuccess base2 (1 / 2)) detTwoAckPmf) cE0
    rw [tauCmpExact_def]
    have hden : 0 < τq0 * ((40 : ℝ) + erdosBorweinPartial 40 +
        p2BobSuccess base2 (1 / 2) * base2.ackMean) :=
      mul_pos hτq_pos (add_pos_of_pos_of_nonneg
        (nat_add_erdosBorwein_pos (by decide : 1 ≤ 40)) (mul_nonneg hpB2_mem.1.le hack2_nn))
    exact div_pos (mul_pos hch (mul_pos (mul_pos (mul_pos (by norm_num) hpB2_mem.1) hasy2_pos)
      (inv_pos.mpr hcE_pos))) hden
  have htau2_pos : 0 < p2TauAsyUpp prm2 (1 / 2) := by
    rw [p2TauAsyUpp_def, tauAsyExact_def]
    exact mul_pos (div_pos hτq_pos hasy2_pos)
      (add_pos_of_pos_of_nonneg (div_pos (nat_add_erdosBorwein_pos (by decide : 1 ≤ 40))
        hpB2_mem.1) (prm2.ackMean_nonneg detTwoAckPmf_nonneg))
  refine ⟨prm1, prm2, rfl, rfl, rfl, rfl, rfl, ackMean_detTwoAckPmf, rfl,
    rfl, rfl, rfl, rfl, rfl, ackMean_detTwoAckPmf, rfl,
    hη1_pos, hτ1_pos, hℓ1_pos, hη2_pos, hτ2_pos, hℓ2_pos,
    interpretationUncertainty_pos (by decide) (by decide), htau2_pos,
    ⟨zero_lt_one, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    ⟨by norm_num, by norm_num, le_rfl, le_rfl, le_rfl⟩⟩

end NonVacuity

end Papers.arxiv_2607_24578

end
