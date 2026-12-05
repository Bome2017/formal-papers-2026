module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Gandhi, Aakankshya Das, Aswani Kumar
   Cherukuri, "On Implementing Hybrid Post-Quantum End-to-End Encryption", arXiv:2601.14926,
   https://arxiv.org/abs/2601.14926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed vs. Variable Cost Decomposition and Session Amortization

Formalizes the analytical performance model stated in Section 4 ("Performance Analysis: Fixed
versus variable costs") of `arXiv:2601.14926`:
- Ephemeral per-message handshakes incur `N * cFixed + cVar * ∑ L_i`, whereas session-key reuse
  incurs `cFixed + cVar * ∑ L_i`, saving `(N - 1) * cFixed` across `N ≥ 1` messages.
- The amortized per-message cost `cFixed / N + cVar * L` strictly decreases with session length `N`
  and converges to the symmetric payload cost `cVar * L` as `N → ∞`.
- The crossover payload size `L* = cFixed / cVar` cleanly separates small payloads (where fixed
  Kyber + SHA-256 overhead dominates) from large payloads (where linear AES-256-GCM cost dominates).

## Main definitions

- `Papers.arxiv_2601_14926.SessionCostModel`: two-component fixed/variable cost model.

## Main results

- `Papers.arxiv_2601_14926.SessionCostModel.ephemeralTotalCost_eq`
- `Papers.arxiv_2601_14926.SessionCostModel.ephemeral_sub_amortized_eq`
- `Papers.arxiv_2601_14926.SessionCostModel.amortizedTotalCost_le_ephemeralTotalCost`
- `Papers.arxiv_2601_14926.SessionCostModel.amortizedPerMsgCost_strictAnti`
- `Papers.arxiv_2601_14926.SessionCostModel.tendsto_amortizedPerMsgCost`
- `Papers.arxiv_2601_14926.SessionCostModel.lt_crossoverPayload_iff`
- `Papers.arxiv_2601_14926.SessionCostModel.gt_crossoverPayload_iff`
-/

public section

namespace Papers.arxiv_2601_14926

open Filter Topology

/-- Analytical two-component latency/cost model from §4 ("Performance Analysis: Fixed versus
variable costs") of `arXiv:2601.14926`: a fixed per-session handshake cost `cFixed` (Kyber
key generation / encapsulation / decapsulation + SHA-256 key derivation) and a per-unit-payload
symmetric encryption/decryption cost `cVar` (AES-256-GCM). -/
@[ext]
structure SessionCostModel where
  /-- Fixed per-handshake cost (KEM + KDF). -/
  cFixed : ℝ
  /-- Variable cost per unit payload size (symmetric AEAD). -/
  cVar : ℝ

namespace SessionCostModel

/-- Total latency when every message uses an ephemeral single-message handshake
(`∑ (cFixed + cVar * L_i)`). -/
@[expose]
def ephemeralTotalCost (m : SessionCostModel) (sizes : List ℝ) : ℝ :=
  (sizes.map fun L => m.cFixed + m.cVar * L).sum

/-- Total latency when a single KEM+KDF handshake is amortized across all messages in a session
(`cFixed + cVar * ∑ L_i`). -/
@[expose]
def amortizedTotalCost (m : SessionCostModel) (sizes : List ℝ) : ℝ :=
  m.cFixed + m.cVar * sizes.sum

/-- Amortized per-message latency for `n` messages of uniform payload size `L` sharing one
session handshake (`cFixed / n + cVar * L`). -/
@[expose]
noncomputable def amortizedPerMsgCost (m : SessionCostModel) (n : ℕ) (L : ℝ) : ℝ :=
  m.cFixed / (n : ℝ) + m.cVar * L

/-- Crossover payload size `cFixed / cVar` separating fixed-cost dominance (`L < L*`) from
symmetric-payload dominance (`L > L*`). -/
@[expose]
noncomputable def crossoverPayload (m : SessionCostModel) : ℝ :=
  m.cFixed / m.cVar

/-- Ephemeral per-message handshakes decompose into `sizes.length` fixed KEM+KDF handshakes plus
linear symmetric payload cost `cVar * sizes.sum` (§4 Performance Analysis). -/
theorem ephemeralTotalCost_eq (m : SessionCostModel) (sizes : List ℝ) :
    m.ephemeralTotalCost sizes = (sizes.length : ℝ) * m.cFixed + m.cVar * sizes.sum := by
  induction sizes with
  | nil => simp [ephemeralTotalCost]
  | cons L rest ih =>
    simp only [ephemeralTotalCost, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [ih]
    ring

/-- Exact latency savings of session-key amortization over ephemeral per-message handshakes for any
nonempty session of `N = sizes.length` messages (§4 item 3): `(N - 1) * cFixed`. -/
theorem ephemeral_sub_amortized_eq (m : SessionCostModel) (sizes : List ℝ) :
    m.ephemeralTotalCost sizes - m.amortizedTotalCost sizes =
      ((sizes.length : ℝ) - 1) * m.cFixed := by
  rw [ephemeralTotalCost_eq, amortizedTotalCost]
  ring

/-- For any nonempty session (`1 ≤ sizes.length`) with nonnegative fixed handshake cost,
amortizing one KEM+KDF session key across all messages never exceeds ephemeral per-message
handshakes (§4 item 3). -/
theorem amortizedTotalCost_le_ephemeralTotalCost (m : SessionCostModel) (sizes : List ℝ)
    (hne : 1 ≤ sizes.length) (hfix : 0 ≤ m.cFixed) :
    m.amortizedTotalCost sizes ≤ m.ephemeralTotalCost sizes := by
  have hlen : (1 : ℝ) ≤ (sizes.length : ℝ) := by exact_mod_cast hne
  have hdiff : 0 ≤ m.ephemeralTotalCost sizes - m.amortizedTotalCost sizes := by
    rw [ephemeral_sub_amortized_eq]
    exact mul_nonneg (sub_nonneg.mpr hlen) hfix
  linarith

/-- Strict amortization advantage when `2 ≤ sizes.length` and `0 < m.cFixed`: amortizing one
handshake across multiple messages strictly beats per-message handshakes. -/
theorem amortizedTotalCost_lt_ephemeralTotalCost (m : SessionCostModel) (sizes : List ℝ)
    (hmulti : 2 ≤ sizes.length) (hfix : 0 < m.cFixed) :
    m.amortizedTotalCost sizes < m.ephemeralTotalCost sizes := by
  have hlen : (2 : ℝ) ≤ (sizes.length : ℝ) := by exact_mod_cast hmulti
  have hdiff : 0 < m.ephemeralTotalCost sizes - m.amortizedTotalCost sizes := by
    rw [ephemeral_sub_amortized_eq]
    exact mul_pos (by linarith) hfix
  linarith

/-- When the fixed KEM+KDF handshake cost is positive (`0 < m.cFixed`), the amortized per-message
cost `cFixed / n + cVar * L` strictly decreases as the number of messages `n ≥ 1` per session
increases (§4 item 3). -/
theorem amortizedPerMsgCost_strictAnti (m : SessionCostModel) (L : ℝ) (hfix : 0 < m.cFixed)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hlt : n₁ < n₂) :
    m.amortizedPerMsgCost n₂ L < m.amortizedPerMsgCost n₁ L := by
  simp only [amortizedPerMsgCost]
  have h1 : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have h12 : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hlt
  have hdiv : m.cFixed / (n₂ : ℝ) < m.cFixed / (n₁ : ℝ) :=
    div_lt_div_of_pos_left hfix h1 h12
  linarith

/-- As the number of messages `n` sharing a single session key tends to infinity, the amortized
per-message latency converges to the pure symmetric encryption cost `cVar * L` (§4 item 3). -/
theorem tendsto_amortizedPerMsgCost (m : SessionCostModel) (L : ℝ) :
    Tendsto (fun n : ℕ => m.amortizedPerMsgCost n L) atTop (𝓝 (m.cVar * L)) := by
  have h0 : Tendsto (fun n : ℕ => m.cFixed / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat m.cFixed
  have hadd := h0.add tendsto_const_nhds (b := m.cVar * L)
  simpa only [amortizedPerMsgCost, zero_add] using hadd

/-- Exact scaling relation `cVar * crossoverPayload = cFixed` whenever `m.cVar ≠ 0`. -/
theorem cVar_mul_crossoverPayload (m : SessionCostModel) (hvar : m.cVar ≠ 0) :
    m.cVar * m.crossoverPayload = m.cFixed := by
  rw [crossoverPayload, mul_div_cancel₀ _ hvar]

/-- Small-message regime (§4 Analysis): for `0 < m.cVar`, a payload of size `L` lies below the
crossover threshold `crossoverPayload = cFixed / cVar` if and only if the fixed Kyber+SHA-256
handshake cost strictly exceeds the variable symmetric AES cost `cVar * L`. -/
theorem lt_crossoverPayload_iff (m : SessionCostModel) (hvar : 0 < m.cVar) (L : ℝ) :
    L < m.crossoverPayload ↔ m.cVar * L < m.cFixed := by
  rw [crossoverPayload, lt_div_iff₀ hvar, mul_comm]

/-- Large-payload regime (§4 Analysis): for `0 < m.cVar`, a payload of size `L` exceeds the
crossover threshold `crossoverPayload = cFixed / cVar` if and only if the variable symmetric AES
cost `cVar * L` strictly dominates the fixed Kyber+SHA-256 handshake cost. -/
theorem gt_crossoverPayload_iff (m : SessionCostModel) (hvar : 0 < m.cVar) (L : ℝ) :
    m.crossoverPayload < L ↔ m.cFixed < m.cVar * L := by
  rw [crossoverPayload, div_lt_iff₀ hvar, mul_comm]

end SessionCostModel

end Papers.arxiv_2601_14926
