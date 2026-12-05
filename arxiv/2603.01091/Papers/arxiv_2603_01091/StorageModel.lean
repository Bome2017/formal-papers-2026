module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, Carlos García Rubio, Celeste Campo, Daniel Díaz Sánchez, "On the Practical
   Feasibility of Harvest-Now, Decrypt-Later Attacks", arXiv:2603.01091,
   https://arxiv.org/abs/2603.01091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2603_01091.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Per-Session Storage Model, Framing Asymptote, and Minimal-Archive Analysis

This module proves the analytical storage and overhead theorems from Section 5.1, Section 5.2,
and Appendix B of Blanco-Romero et al., *On the Practical Feasibility of Harvest-Now,
Decrypt-Later Attacks* (`arXiv:2603.01091`):

- Collapse of exact per-record storage (`eq:session-storage`, `main.tex:226-229`) to the linear
  model (`eq:session-storage-simplified`, `main.tex:233-236`),
- Algebraic expansion (`eq:alpha-expanded`, `main.tex:244-248`) and exact finite-payload bounds
  for the protocol overhead ratio `α(P)`,
- Exact limit `lim_{P → ∞} α(P) = α_∞ = 1 + ω / M` (`eq:framing-asymptote`, `main.tex:249-253`),
  small-payload divergence as `P → 0⁺`, and asymptotic invariance to handshake padding stripping
  (`main.tex:239` footnote),
- Exact derivation of SSH 8-byte alignment padding (`7.5` B) and exact verification of all
  protocol asymptotes and minimal-archive bounds in `tab:minimal-omega` (`main.tex:254-256,
  531-557`).
-/

public section

namespace Papers.arxiv_2603_01091

open Filter Topology

/-! ## Section 5.1: Per-Session Storage Collapse (`eq:session-storage`,
`eq:session-storage-simplified`) -/

/-- Exact collapse of `eq:session-storage` into `eq:session-storage-simplified` when record
payloads partition `P` (`∑ i, pᵢ = P`) and `ω` is the sample mean overhead
`(∑ i, ωᵢ) / n` (`main.tex:226-236`). -/
theorem exactSessionStorage_eq_sessionStorage_of_mean (H C P M ℓ : ℝ) (nData : ℕ)
    (payloads overheads : Fin (recordCount P M) → ℝ)
    (hpos : 0 < recordCount P M)
    (hsum : ∑ i : Fin (recordCount P M), payloads i = P) :
    exactSessionStorage H C payloads overheads nData ℓ =
      sessionStorage H C P M
        ((∑ i : Fin (recordCount P M), overheads i) / (recordCount P M : ℝ)) ℓ nData := by
  rw [exactSessionStorage_eq_sum, sessionStorage_eq_add, hsum]
  have hne : (recordCount P M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [mul_div_cancel₀ _ hne]

/-- Linear upper bound from `eq:session-storage` to `eq:session-storage-simplified` when each
record's framing penalty satisfies `ωᵢ ≤ ω` (`main.tex:232-236`). -/
theorem exactSessionStorage_le_sessionStorage_of_le (H C P M ω ℓ : ℝ) (nData : ℕ)
    (payloads overheads : Fin (recordCount P M) → ℝ)
    (hsum : ∑ i : Fin (recordCount P M), payloads i = P)
    (hbound : ∀ i : Fin (recordCount P M), overheads i ≤ ω) :
    exactSessionStorage H C payloads overheads nData ℓ ≤
      sessionStorage H C P M ω ℓ nData := by
  rw [exactSessionStorage_eq_sum, sessionStorage_eq_add, hsum]
  have hω : ∑ i : Fin (recordCount P M), overheads i ≤ (recordCount P M : ℝ) * ω := by
    calc ∑ i : Fin (recordCount P M), overheads i
        ≤ ∑ _i : Fin (recordCount P M), ω := Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (recordCount P M : ℝ) * ω := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Stream reassembly (discarding transport headers `ℓ`) never increases session storage
(`main.tex:237`). -/
theorem streamSessionStorage_le_sessionStorage (H C P M ω ℓ : ℝ) (nData : ℕ) (hℓ : 0 ≤ ℓ) :
    streamSessionStorage H C P M ω ≤ sessionStorage H C P M ω ℓ nData := by
  rw [streamSessionStorage_eq, sessionStorage_eq_add]
  have hterm : 0 ≤ (nData : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg nData) hℓ
  linarith

/-- Stream reassembly never increases the protocol overhead ratio `α(P)` (`main.tex:237, 271`). -/
theorem streamOverhead_le_protocolOverhead (H C P M ω ℓ : ℝ) (nData : ℕ)
    (hP : 0 < P) (hℓ : 0 ≤ ℓ) :
    streamOverhead H C P M ω ≤ protocolOverhead H C P M ω ℓ nData := by
  rw [streamOverhead_eq_div, protocolOverhead_eq_div]
  exact div_le_div_of_nonneg_right
    (streamSessionStorage_le_sessionStorage H C P M ω ℓ nData hℓ) hP.le

/-! ## Section 5.2: Protocol Overhead Expansion and Finite-Payload Bounds (`eq:alpha-expanded`) -/

/-- Exact algebraic expansion of `α(P) = S(P) / P` (`eq:alpha-expanded`, `main.tex:244-248`):
`α(P) = (H + C) / P + 1 + ⌈P / M⌉ · ω / P + n_data · ℓ / P`. -/
theorem protocolOverhead_eq_expanded (H C P M ω ℓ : ℝ) (nData : ℕ) (hP : P ≠ 0) :
    protocolOverhead H C P M ω ℓ nData =
      (H + C) / P + 1 + (recordCount P M : ℝ) * ω / P + (nData : ℝ) * ℓ / P := by
  rw [protocolOverhead_eq_div, sessionStorage_eq_add]
  field_simp [hP]

/-- Stream-reassembled overhead expansion (`main.tex:249`). -/
theorem streamOverhead_eq_expanded (H C P M ω : ℝ) (hP : P ≠ 0) :
    streamOverhead H C P M ω =
      (H + C) / P + 1 + (recordCount P M : ℝ) * ω / P := by
  rw [streamOverhead_eq_protocolOverhead_zero, protocolOverhead_eq_expanded H C P M ω 0 0 hP]
  simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]

/-- Exact lower bound on stream-reassembled overhead ratio (`main.tex:249-253`):
`(H + C) / P + α_∞ ≤ α_stream(P)` for all `P > 0`, `M > 0`, `ω ≥ 0`. -/
theorem framingAsymptote_add_le_streamOverhead {H C P M ω : ℝ}
    (hP : 0 < P) (hM : 0 < M) (hω : 0 ≤ ω) :
    (H + C) / P + framingAsymptote ω M ≤ streamOverhead H C P M ω := by
  rw [streamOverhead_eq_expanded H C P M ω hP.ne', framingAsymptote_eq_one_add]
  have hceil : P / M ≤ (recordCount P M : ℝ) := (recordCount_bounds hP hM).1
  have hmul : (P / M) * ω ≤ (recordCount P M : ℝ) * ω :=
    mul_le_mul_of_nonneg_right hceil hω
  have hdiv : ω / M ≤ (recordCount P M : ℝ) * ω / P := by
    have hrewrite : (P / M) * ω / P = ω / M := by field_simp [hP.ne', hM.ne']
    rw [← hrewrite]
    exact div_le_div_of_nonneg_right hmul hP.le
  linarith

/-- Lower bound `α_∞ ≤ α_stream(P)` when `0 ≤ H + C` (`main.tex:249-253`). -/
theorem framingAsymptote_le_streamOverhead {H C P M ω : ℝ}
    (hHC : 0 ≤ H + C) (hP : 0 < P) (hM : 0 < M) (hω : 0 ≤ ω) :
    framingAsymptote ω M ≤ streamOverhead H C P M ω := by
  have h := framingAsymptote_add_le_streamOverhead (H := H) (C := C) hP hM hω
  have hterm : 0 ≤ (H + C) / P := div_nonneg hHC hP.le
  linarith

/-- Exact finite-payload upper bound on stream-reassembled overhead ratio:
`α_stream(P) ≤ α_∞ + (H + C + ω) / P` for all `P > 0`, `M > 0`, `ω ≥ 0`. -/
theorem streamOverhead_le_framingAsymptote_add {H C P M ω : ℝ}
    (hP : 0 < P) (hM : 0 < M) (hω : 0 ≤ ω) :
    streamOverhead H C P M ω ≤ framingAsymptote ω M + (H + C + ω) / P := by
  rw [streamOverhead_eq_expanded H C P M ω hP.ne', framingAsymptote_eq_one_add]
  have hceil : (recordCount P M : ℝ) ≤ P / M + 1 := (recordCount_bounds hP hM).2.le
  have hmul : (recordCount P M : ℝ) * ω ≤ (P / M + 1) * ω :=
    mul_le_mul_of_nonneg_right hceil hω
  have hdiv : (recordCount P M : ℝ) * ω / P ≤ ω / M + ω / P := by
    have hrewrite : (P / M + 1) * ω / P = ω / M + ω / P := by
      field_simp [hP.ne', hM.ne']
    rw [← hrewrite]
    exact div_le_div_of_nonneg_right hmul hP.le
  have hsplit : (H + C + ω) / P = (H + C) / P + ω / P := by ring
  linarith

/-- Strict finite-payload upper bound when `ω > 0`. -/
theorem streamOverhead_lt_framingAsymptote_add {H C P M ω : ℝ}
    (hP : 0 < P) (hM : 0 < M) (hω : 0 < ω) :
    streamOverhead H C P M ω < framingAsymptote ω M + (H + C + ω) / P := by
  rw [streamOverhead_eq_expanded H C P M ω hP.ne', framingAsymptote_eq_one_add]
  have hceil : (recordCount P M : ℝ) < P / M + 1 := (recordCount_bounds hP hM).2
  have hmul : (recordCount P M : ℝ) * ω < (P / M + 1) * ω :=
    mul_lt_mul_of_pos_right hceil hω
  have hdiv : (recordCount P M : ℝ) * ω / P < ω / M + ω / P := by
    have hrewrite : (P / M + 1) * ω / P = ω / M + ω / P := by
      field_simp [hP.ne', hM.ne']
    rw [← hrewrite]
    exact div_lt_div_of_pos_right hmul hP
  have hsplit : (H + C + ω) / P = (H + C) / P + ω / P := by ring
  linarith

/-! ## Section 5.2: Framing Asymptote Limit and Small-Payload Divergence (`eq:framing-asymptote`) -/

/-- **Framing asymptote limit theorem (`eq:framing-asymptote`, `main.tex:249-253`).**
Under stream reassembly, as session payload `P → +∞`, the protocol overhead ratio converges to
`α_∞ = 1 + ω / M`. -/
theorem tendsto_streamOverhead_framingAsymptote (H C M ω : ℝ) (hM : 0 < M) (hω : 0 ≤ ω) :
    Tendsto (fun P ↦ streamOverhead H C P M ω) atTop (𝓝 (framingAsymptote ω M)) := by
  have hlow : Tendsto (fun P ↦ (H + C) / P + framingAsymptote ω M) atTop
      (𝓝 (0 + framingAsymptote ω M)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hlow
  have hhigh : Tendsto (fun P ↦ framingAsymptote ω M + (H + C + ω) / P) atTop
      (𝓝 (framingAsymptote ω M + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    exact framingAsymptote_add_le_streamOverhead hP hM hω
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    exact streamOverhead_le_framingAsymptote_add hP hM hω

/-- Framing asymptote limit specialized to any `ProtocolFraming` profile. -/
theorem ProtocolFraming.tendsto_streamOverheadAt_asymptote (pf : ProtocolFraming) :
    Tendsto pf.streamOverheadAt atTop (𝓝 pf.asymptote) := by
  have hfun : pf.streamOverheadAt =
      fun P ↦ streamOverhead pf.handshake pf.sessionSetup P pf.maxPayload pf.recordOverhead := by
    funext P
    exact pf.streamOverheadAt_eq P
  rw [hfun, pf.asymptote_eq]
  exact tendsto_streamOverhead_framingAsymptote
    pf.handshake pf.sessionSetup pf.maxPayload pf.recordOverhead
    pf.maxPayload_pos pf.recordOverhead_nonneg

/-- **Asymptotic overhead with unstripped transport headers (`main.tex:247, 263`).**
If the transport packet density `n_data(P) / P` converges to `ρ` as `P → +∞`, then the full
protocol overhead ratio converges to `α_∞ + ρ · ℓ`. -/
theorem tendsto_protocolOverhead_of_packetRate (H C M ω ℓ ρ : ℝ) (nData : ℝ → ℕ)
    (hM : 0 < M) (hω : 0 ≤ ω)
    (hρ : Tendsto (fun P ↦ (nData P : ℝ) / P) atTop (𝓝 ρ)) :
    Tendsto (fun P ↦ protocolOverhead H C P M ω ℓ (nData P)) atTop
      (𝓝 (framingAsymptote ω M + ρ * ℓ)) := by
  have hstream := tendsto_streamOverhead_framingAsymptote H C M ω hM hω
  have htrans : Tendsto (fun P ↦ (nData P : ℝ) / P * ℓ) atTop (𝓝 (ρ * ℓ)) :=
    hρ.mul tendsto_const_nhds
  have hsum := hstream.add htrans
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  rw [streamOverhead_eq_expanded H C P M ω hP.ne',
    protocolOverhead_eq_expanded H C P M ω ℓ (nData P) hP.ne']
  ring

/-- **Small-payload overhead blow-up (`main.tex:258`).**
Whenever fixed handshake plus setup overhead `H + C > 0`, the protocol overhead ratio diverges to
`+∞` as payload `P → 0⁺`. -/
theorem tendsto_streamOverhead_atTop_nhdsGT_zero {H C M ω : ℝ}
    (hHC : 0 < H + C) (hM : 0 < M) (hω : 0 ≤ ω) :
    Tendsto (fun P ↦ streamOverhead H C P M ω) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun P : ℝ ↦ P⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hdiv : Tendsto (fun P : ℝ ↦ (H + C) / P) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hHC hinv
  have hlow : Tendsto (fun P : ℝ ↦ (H + C) / P + framingAsymptote ω M) (𝓝[>] 0) atTop :=
    hdiv.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlow
  filter_upwards [self_mem_nhdsWithin] with P (hP : 0 < P)
  exact framingAsymptote_add_le_streamOverhead hP hM hω

/-- **Handshake-stripping asymptotic irrelevance (`main.tex:239` footnote).**
Reducing handshake footprint `H` by `ΔH` (e.g., stripping `~700` B of QUIC Initial `PADDING`
frames) lowers `α_stream(P)` by exactly `ΔH / P`, which vanishes as `P → +∞`. -/
theorem streamOverhead_handshake_reduction_tendsto_zero (H C M ω ΔH : ℝ) :
    Tendsto (fun P ↦ streamOverhead H C P M ω - streamOverhead (H - ΔH) C P M ω)
      atTop (𝓝 0) := by
  have hconst : Tendsto (fun P : ℝ ↦ ΔH / P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine hconst.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  rw [streamOverhead_eq_expanded H C P M ω hP.ne',
    streamOverhead_eq_expanded (H - ΔH) C P M ω hP.ne']
  ring

/-! ## Appendix B: SSH Alignment Padding and Minimal-Archive Bounds (`tab:minimal-omega`) -/

/-- Exact expected value of uniform 8-byte block-alignment padding over `{4, 5, 6, 7, 8, 9, 10, 11}`
in the SSH Binary Packet Protocol (RFC 4253): `(4 + 5 + 6 + 7 + 8 + 9 + 10 + 11) / 8 = 7.5` B
(`main.tex:237, 535`). -/
theorem ssh_alignment_padding_mean :
    (∑ k ∈ Finset.Icc (4 : ℕ) 11, (k : ℝ)) / 8 = 7.5 := by
  have hnat : ∑ k ∈ Finset.Icc (4 : ℕ) 11, k = 60 := by decide
  rw [← Nat.cast_sum, hnat]
  norm_num

/-- Exact per-record framing totals `ω` and `ω_min` across TLS 1.3, SSH, and QUIC
(`main.tex:237, 532-538`, `tab:minimal-omega`). -/
theorem protocol_breakdowns_exact :
    tls13Breakdown.total = 22 ∧
      tls13MinimalBreakdown.total = 3 ∧
      sshBreakdown.total = 28.5 ∧
      sshMinimalBreakdown.total = 12.5 ∧
      quicBreakdown.total = 27 ∧
      quicMinimalBreakdown.total = 11 :=
  ⟨tls13Breakdown_total, tls13MinimalBreakdown_total, sshBreakdown_total,
    sshMinimalBreakdown_total, quicBreakdown_total, quicMinimalBreakdown_total⟩

/-- Exact difference between full-capture and minimal-archive framing asymptotes
(`appendix:minimal-archive`, `main.tex:540-541`). -/
theorem framingAsymptote_sub (ω ωMin M : ℝ) :
    framingAsymptote ω M - framingAsymptote ωMin M = (ω - ωMin) / M := by
  rw [framingAsymptote_eq_one_add, framingAsymptote_eq_one_add]
  ring

/-- **TLS 1.3 framing asymptote and minimal-archive bounds (`main.tex:254, 541, 552`,
`tab:minimal-omega`).** -/
theorem tls13_asymptote_bounds :
    tls13Framing.asymptote < 1.003 ∧
      |tls13Framing.asymptote - 1.0013| < 5e-5 ∧
      |tls13MinimalFraming.asymptote - 1.0002| < 5e-5 ∧
      |tls13Framing.asymptote - tls13MinimalFraming.asymptote| < 1.2e-3 := by
  rw [ProtocolFraming.asymptote_eq, ProtocolFraming.asymptote_eq,
    framingAsymptote_eq_one_add, framingAsymptote_eq_one_add,
    tls13Framing_recordOverhead, tls13Framing_maxPayload,
    tls13MinimalFraming_recordOverhead, tls13MinimalFraming_maxPayload]
  norm_num

/-- **SSH framing asymptote and minimal-archive bounds (`main.tex:254, 541, 553`,
`tab:minimal-omega`).** -/
theorem ssh_asymptote_bounds :
    sshFraming.asymptote < 1.003 ∧
      |sshFraming.asymptote - 1.0009| < 5e-5 ∧
      |sshMinimalFraming.asymptote - 1.0004| < 5e-5 ∧
      |sshFraming.asymptote - sshMinimalFraming.asymptote| < 1.2e-3 := by
  rw [ProtocolFraming.asymptote_eq, ProtocolFraming.asymptote_eq,
    framingAsymptote_eq_one_add, framingAsymptote_eq_one_add,
    sshFraming_recordOverhead, sshFraming_maxPayload,
    sshMinimalFraming_recordOverhead, sshMinimalFraming_maxPayload]
  norm_num

/-- **QUIC framing asymptote and minimal-archive bounds (`main.tex:255-256, 541, 554`,
`tab:minimal-omega`).** -/
theorem quic_asymptote_bounds :
    quicFraming.asymptote = 1.02 ∧
      |quicMinimalFraming.asymptote - 1.008| < 5e-4 ∧
      |quicFraming.asymptote - quicMinimalFraming.asymptote| < 1.2e-2 := by
  rw [ProtocolFraming.asymptote_eq, ProtocolFraming.asymptote_eq,
    framingAsymptote_eq_one_add, framingAsymptote_eq_one_add,
    quicFraming_recordOverhead, quicFraming_maxPayload,
    quicMinimalFraming_recordOverhead, quicMinimalFraming_maxPayload]
  norm_num

/-- **Unified minimal-archive gap theorem (`main.tex:256, 541`).**
Across TLS 1.3, SSH, and QUIC, stripping AEAD tags and constant headers reduces `α_∞` by strictly
less than `1.2 × 10⁻²` overall and strictly less than `1.2 × 10⁻³` for TCP-based protocols. -/
theorem minimal_archive_gap_all_protocols :
    |tls13Framing.asymptote - tls13MinimalFraming.asymptote| < 1.2e-3 ∧
      |sshFraming.asymptote - sshMinimalFraming.asymptote| < 1.2e-3 ∧
      |quicFraming.asymptote - quicMinimalFraming.asymptote| < 1.2e-2 :=
  ⟨tls13_asymptote_bounds.2.2.2, ssh_asymptote_bounds.2.2.2, quic_asymptote_bounds.2.2⟩

end Papers.arxiv_2603_01091

end
