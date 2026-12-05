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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Harvest-Now, Decrypt-Later Economic and Mitigation Models

This module defines the mathematical models from Blanco-Romero, Almenares Mendoza,
García Rubio, Campo, and Díaz Sánchez, *On the Practical Feasibility of Harvest-Now,
Decrypt-Later Attacks* (`arXiv:2603.01091`), together with their semantic API:

- Mosca's migration-urgency inequality (`eq:mosca`, `main.tex:111-114`),
- Per-session storage footprint and framing breakdown (`eq:session-storage`,
  `eq:session-storage-simplified`, `main.tex:226-240`),
- Protocol overhead ratio and framing asymptote (`eq:alpha-expanded`,
  `eq:framing-asymptote`, `main.tex:244-256`, `tab:minimal-omega`, `main.tex:543-557`),
- Global annual and multi-year cumulative storage cost (`eq:cumulative-cost`,
  `main.tex:322, 332-336`),
- Rekeying quantum cost multipliers (`eq:E-eff`, `main.tex:287-288, 394-403`),
- Padded TLS 1.3 record wire length (`eq:padded-record`, `main.tex:439-443`).
-/

public section

namespace Papers.arxiv_2603_01091

/-! ## Section 3: Mosca's Inequality (`eq:mosca`) -/

/-- Mosca's migration-urgency inequality `x + y > z` (`eq:mosca`, `main.tex:111-114`), where `x`
is data confidentiality shelf-life, `y` is migration time to post-quantum cryptography, and `z` is
time until a cryptographically relevant quantum computer arrives. -/
def moscaUrgent (x y z : ℝ) : Prop :=
  x + y > z

/-- Characterization of `moscaUrgent` as `x + y > z` (`eq:mosca`). -/
theorem moscaUrgent_iff (x y z : ℝ) :
    moscaUrgent x y z ↔ x + y > z := by
  rfl

/-- Characterization of `moscaUrgent` in terms of `x > z - y` (`main.tex:352`). -/
theorem moscaUrgent_iff_gt_sub (x y z : ℝ) :
    moscaUrgent x y z ↔ x > z - y := by
  rw [moscaUrgent_iff]
  constructor <;> intro h <;> linarith

/-! ## Section 5.1 & Appendix B: Per-Record Framing and Protocol Profiles -/

/-- Decomposition of a single record's per-record framing overhead `ωᵢ = r + t + q(pᵢ) + e`
(`main.tex:230`): record header `header` (`r`), authentication tag `authTag` (`t`), alignment
padding `alignmentPad` (`q`), and protocol structure bytes `structureBytes` (`e`). -/
@[ext]
structure FramingBreakdown where
  /-- Cleartext or encrypted record header length `r` in bytes. -/
  header : ℝ
  /-- AEAD or MAC authentication tag length `t` in bytes. -/
  authTag : ℝ
  /-- Alignment padding length `q` in bytes. -/
  alignmentPad : ℝ
  /-- Protocol-specific structure bytes `e` (e.g. inner content type, connection IDs). -/
  structureBytes : ℝ

/-- Total per-record overhead `ω = r + t + q + e` (`main.tex:230`). -/
def FramingBreakdown.total (fb : FramingBreakdown) : ℝ :=
  fb.header + fb.authTag + fb.alignmentPad + fb.structureBytes

/-- TLS 1.3 full-capture record framing (`main.tex:237, 532`): 5 B header, 16 B AEAD tag, 0 B
alignment padding, 1 B encrypted inner content type (`ω = 22` B). -/
def tls13Breakdown : FramingBreakdown :=
  { header := 5, authTag := 16, alignmentPad := 0, structureBytes := 1 }

/-- TLS 1.3 minimal-archive record framing (`main.tex:532`, `tab:minimal-omega`): 2 B length field
after stripping 3 constant header bytes and the 16 B AEAD tag, plus 1 B inner content type
(`ω_min = 3` B). -/
def tls13MinimalBreakdown : FramingBreakdown :=
  { header := 2, authTag := 0, alignmentPad := 0, structureBytes := 1 }

/-- SSH (`chacha20-poly1305`) full-capture average record framing (`main.tex:237, 535`): 4 B
encrypted packet length, 16 B Poly1305 tag, 7.5 B average 8-byte alignment padding, and 1 B
padding-length byte (`ω = 28.5` B). -/
def sshBreakdown : FramingBreakdown :=
  { header := 4, authTag := 16, alignmentPad := 7.5, structureBytes := 1 }

/-- SSH (`chacha20-poly1305`) minimal-archive average record framing (`main.tex:535`,
`tab:minimal-omega`): retains packet length, padding length, and encrypted alignment padding while
stripping the 16 B Poly1305 tag (`ω_min = 12.5` B). -/
def sshMinimalBreakdown : FramingBreakdown :=
  { header := 4, authTag := 0, alignmentPad := 7.5, structureBytes := 1 }

/-- QUIC 1-RTT short-header full-capture framing (`main.tex:538`): 1 B header-protected flags,
16 B AEAD tag, 0 B alignment padding, and 10 B connection ID + packet number (`8 + 2` B)
(`ω = 27` B). -/
def quicBreakdown : FramingBreakdown :=
  { header := 1, authTag := 16, alignmentPad := 0, structureBytes := 10 }

/-- QUIC 1-RTT short-header minimal-archive framing (`main.tex:538`, `tab:minimal-omega`): retains
flags, 8 B DCID, and 2 B packet number while stripping the 16 B AEAD tag (`ω_min = 11` B). -/
def quicMinimalBreakdown : FramingBreakdown :=
  { header := 1, authTag := 0, alignmentPad := 0, structureBytes := 10 }

/-- Exact total per-record overhead for TLS 1.3 full capture (`22` B). -/
@[simp]
theorem tls13Breakdown_total : tls13Breakdown.total = 22 := by
  unfold tls13Breakdown FramingBreakdown.total; norm_num

/-- Exact total per-record overhead for TLS 1.3 minimal archive (`3` B). -/
@[simp]
theorem tls13MinimalBreakdown_total : tls13MinimalBreakdown.total = 3 := by
  unfold tls13MinimalBreakdown FramingBreakdown.total; norm_num

/-- Exact total per-record overhead for SSH full capture (`28.5` B). -/
@[simp]
theorem sshBreakdown_total : sshBreakdown.total = 28.5 := by
  unfold sshBreakdown FramingBreakdown.total; norm_num

/-- Exact total per-record overhead for SSH minimal archive (`12.5` B). -/
@[simp]
theorem sshMinimalBreakdown_total : sshMinimalBreakdown.total = 12.5 := by
  unfold sshMinimalBreakdown FramingBreakdown.total; norm_num

/-- Exact total per-record overhead for QUIC full capture (`27` B). -/
@[simp]
theorem quicBreakdown_total : quicBreakdown.total = 27 := by
  unfold quicBreakdown FramingBreakdown.total; norm_num

/-- Exact total per-record overhead for QUIC minimal archive (`11` B). -/
@[simp]
theorem quicMinimalBreakdown_total : quicMinimalBreakdown.total = 11 := by
  unfold quicMinimalBreakdown FramingBreakdown.total; norm_num

/-- Protocol framing profile collecting handshake transcript size `H`, session setup `C`, maximum
record payload capacity `M`, and mean per-record overhead `ω` (`main.tex:230-256`). -/
@[ext]
structure ProtocolFraming where
  /-- Handshake transcript footprint `H` in bytes. -/
  handshake : ℝ
  /-- Additional session-layer setup overhead `C` in bytes. -/
  sessionSetup : ℝ
  /-- Protocol maximum plaintext payload capacity per record `M` in bytes. -/
  maxPayload : ℝ
  /-- Expected per-record framing overhead `ω` in bytes. -/
  recordOverhead : ℝ
  /-- Nonnegativity of handshake size. -/
  handshake_nonneg : 0 ≤ handshake
  /-- Nonnegativity of session setup overhead. -/
  sessionSetup_nonneg : 0 ≤ sessionSetup
  /-- Strict positivity of record payload capacity `M > 0`. -/
  maxPayload_pos : 0 < maxPayload
  /-- Nonnegativity of per-record overhead. -/
  recordOverhead_nonneg : 0 ≤ recordOverhead

/-- Baseline TLS 1.3 protocol framing (`main.tex:230, 237, 239`, `tab:minimal-omega`):
`H = 2160` B, `C = 0` B, `M = 2¹⁴ = 16384` B, `ω = 22` B. -/
def tls13Framing : ProtocolFraming where
  handshake := 2160
  sessionSetup := 0
  maxPayload := 16384
  recordOverhead := tls13Breakdown.total
  handshake_nonneg := by norm_num
  sessionSetup_nonneg := by norm_num
  maxPayload_pos := by norm_num
  recordOverhead_nonneg := by rw [tls13Breakdown_total]; norm_num

/-- Minimal-archive TLS 1.3 protocol framing (`tab:minimal-omega`, `main.tex:532, 552`):
`H = 2160` B, `C = 0` B, `M = 16384` B, `ω_min = 3` B. -/
def tls13MinimalFraming : ProtocolFraming where
  handshake := 2160
  sessionSetup := 0
  maxPayload := 16384
  recordOverhead := tls13MinimalBreakdown.total
  handshake_nonneg := by norm_num
  sessionSetup_nonneg := by norm_num
  maxPayload_pos := by norm_num
  recordOverhead_nonneg := by rw [tls13MinimalBreakdown_total]; norm_num

/-- Baseline SSH (`chacha20-poly1305`) protocol framing (`main.tex:230, 237, 239`,
`tab:minimal-omega`): `H = 5100` B, `C = 1109` B, `M = 2¹⁵ = 32768` B, `ω = 28.5` B. -/
def sshFraming : ProtocolFraming where
  handshake := 5100
  sessionSetup := 1109
  maxPayload := 32768
  recordOverhead := sshBreakdown.total
  handshake_nonneg := by norm_num
  sessionSetup_nonneg := by norm_num
  maxPayload_pos := by norm_num
  recordOverhead_nonneg := by rw [sshBreakdown_total]; norm_num

/-- Minimal-archive SSH protocol framing (`tab:minimal-omega`, `main.tex:535, 553`):
`H = 5100` B, `C = 1109` B, `M = 32768` B, `ω_min = 12.5` B. -/
def sshMinimalFraming : ProtocolFraming where
  handshake := 5100
  sessionSetup := 1109
  maxPayload := 32768
  recordOverhead := sshMinimalBreakdown.total
  handshake_nonneg := by norm_num
  sessionSetup_nonneg := by norm_num
  maxPayload_pos := by norm_num
  recordOverhead_nonneg := by rw [sshMinimalBreakdown_total]; norm_num

/-- Baseline QUIC protocol framing (`main.tex:239, 255, 538`, `tab:minimal-omega`):
`H = 2400` B, `C = 0` B, `M = 1350` B, `ω = 27` B. -/
def quicFraming : ProtocolFraming where
  handshake := 2400
  sessionSetup := 0
  maxPayload := 1350
  recordOverhead := quicBreakdown.total
  handshake_nonneg := by norm_num
  sessionSetup_nonneg := by norm_num
  maxPayload_pos := by norm_num
  recordOverhead_nonneg := by rw [quicBreakdown_total]; norm_num

/-- Minimal-archive QUIC protocol framing (`tab:minimal-omega`, `main.tex:538, 554`):
`H = 2400` B, `C = 0` B, `M = 1350` B, `ω_min = 11` B. -/
def quicMinimalFraming : ProtocolFraming where
  handshake := 2400
  sessionSetup := 0
  maxPayload := 1350
  recordOverhead := quicMinimalBreakdown.total
  handshake_nonneg := by norm_num
  sessionSetup_nonneg := by norm_num
  maxPayload_pos := by norm_num
  recordOverhead_nonneg := by rw [quicMinimalBreakdown_total]; norm_num

/-- TLS 1.3 maximum record payload capacity is `16384` B (`2¹⁴` B). -/
@[simp]
theorem tls13Framing_maxPayload : tls13Framing.maxPayload = 16384 := by rfl

/-- TLS 1.3 mean per-record overhead is `22` B. -/
@[simp]
theorem tls13Framing_recordOverhead : tls13Framing.recordOverhead = 22 := by
  exact tls13Breakdown_total

/-- Minimal-archive TLS 1.3 maximum record payload capacity is `16384` B. -/
@[simp]
theorem tls13MinimalFraming_maxPayload : tls13MinimalFraming.maxPayload = 16384 := by rfl

/-- Minimal-archive TLS 1.3 per-record overhead is `3` B. -/
@[simp]
theorem tls13MinimalFraming_recordOverhead : tls13MinimalFraming.recordOverhead = 3 := by
  exact tls13MinimalBreakdown_total

/-- SSH maximum record payload capacity is `32768` B (`2¹⁵` B). -/
@[simp]
theorem sshFraming_maxPayload : sshFraming.maxPayload = 32768 := by rfl

/-- SSH mean per-record overhead is `28.5` B. -/
@[simp]
theorem sshFraming_recordOverhead : sshFraming.recordOverhead = 28.5 := by
  exact sshBreakdown_total

/-- Minimal-archive SSH maximum record payload capacity is `32768` B. -/
@[simp]
theorem sshMinimalFraming_maxPayload : sshMinimalFraming.maxPayload = 32768 := by rfl

/-- Minimal-archive SSH per-record overhead is `12.5` B. -/
@[simp]
theorem sshMinimalFraming_recordOverhead : sshMinimalFraming.recordOverhead = 12.5 := by
  exact sshMinimalBreakdown_total

/-- QUIC maximum datagram payload capacity is `1350` B. -/
@[simp]
theorem quicFraming_maxPayload : quicFraming.maxPayload = 1350 := by rfl

/-- QUIC mean per-record overhead is `27` B. -/
@[simp]
theorem quicFraming_recordOverhead : quicFraming.recordOverhead = 27 := by
  exact quicBreakdown_total

/-- Minimal-archive QUIC maximum datagram payload capacity is `1350` B. -/
@[simp]
theorem quicMinimalFraming_maxPayload : quicMinimalFraming.maxPayload = 1350 := by rfl

/-- Minimal-archive QUIC per-record overhead is `11` B. -/
@[simp]
theorem quicMinimalFraming_recordOverhead : quicMinimalFraming.recordOverhead = 11 := by
  exact quicMinimalBreakdown_total

/-! ## Section 5.1 & 5.2: Per-Session Storage and Protocol Overhead Ratio -/

/-- Number of discrete application records `n = ⌈P / M⌉` (`main.tex:230`). -/
noncomputable def recordCount (P M : ℝ) : ℕ :=
  Nat.ceil (P / M)

/-- Exact per-session storage footprint (`eq:session-storage`, `main.tex:226-229`):
`S(P) = H + C + ∑_{i=1}^n (pᵢ + ωᵢ) + n_data · ℓ`. -/
def exactSessionStorage {n : ℕ} (H C : ℝ) (payloads overheads : Fin n → ℝ)
    (nData : ℕ) (ℓ : ℝ) : ℝ :=
  H + C + (∑ i : Fin n, (payloads i + overheads i)) + (nData : ℝ) * ℓ

/-- Simplified linear per-session storage footprint (`eq:session-storage-simplified`,
`main.tex:233-236`): `S(P) = H + C + P + ⌈P / M⌉ · ω + n_data · ℓ`. -/
noncomputable def sessionStorage (H C P M ω ℓ : ℝ) (nData : ℕ) : ℝ :=
  H + C + P + (recordCount P M : ℝ) * ω + (nData : ℝ) * ℓ

/-- Stream-reassembled per-session storage footprint (`main.tex:237`), where transport headers
are discarded (`ℓ = 0`). -/
noncomputable def streamSessionStorage (H C P M ω : ℝ) : ℝ :=
  sessionStorage H C P M ω 0 0

/-- Protocol overhead ratio `α(P) = S(P) / P` (`eq:alpha-expanded`, `main.tex:244-248`). -/
noncomputable def protocolOverhead (H C P M ω ℓ : ℝ) (nData : ℕ) : ℝ :=
  sessionStorage H C P M ω ℓ nData / P

/-- Stream-reassembled protocol overhead ratio (`main.tex:249`). -/
noncomputable def streamOverhead (H C P M ω : ℝ) : ℝ :=
  streamSessionStorage H C P M ω / P

/-- Framing asymptote `α_∞ = 1 + ω / M` (`eq:framing-asymptote`, `main.tex:250-253`). -/
noncomputable def framingAsymptote (ω M : ℝ) : ℝ :=
  1 + ω / M

/-- Framing asymptote of a `ProtocolFraming` profile. -/
noncomputable def ProtocolFraming.asymptote (pf : ProtocolFraming) : ℝ :=
  framingAsymptote pf.recordOverhead pf.maxPayload

/-- Stream-reassembled overhead ratio of a `ProtocolFraming` profile at payload `P`. -/
noncomputable def ProtocolFraming.streamOverheadAt (pf : ProtocolFraming) (P : ℝ) : ℝ :=
  streamOverhead pf.handshake pf.sessionSetup P pf.maxPayload pf.recordOverhead

/-- Fundamental ceiling sandwich for `recordCount`: `P / M ≤ ⌈P / M⌉ < P / M + 1` for `P, M > 0`. -/
theorem recordCount_bounds {P M : ℝ} (hP : 0 < P) (hM : 0 < M) :
    P / M ≤ (recordCount P M : ℝ) ∧ (recordCount P M : ℝ) < P / M + 1 := by
  unfold recordCount
  exact ⟨Nat.le_ceil (P / M), Nat.ceil_lt_add_one (div_nonneg hP.le hM.le)⟩

/-- Exact sum decomposition of `exactSessionStorage` (`eq:session-storage`). -/
theorem exactSessionStorage_eq_sum {n : ℕ} (H C : ℝ) (payloads overheads : Fin n → ℝ)
    (nData : ℕ) (ℓ : ℝ) :
    exactSessionStorage H C payloads overheads nData ℓ =
      H + C + (∑ i : Fin n, payloads i) + (∑ i : Fin n, overheads i) + (nData : ℝ) * ℓ := by
  unfold exactSessionStorage
  rw [Finset.sum_add_distrib]
  ring

/-- Additive decomposition of `sessionStorage` (`eq:session-storage-simplified`). -/
theorem sessionStorage_eq_add (H C P M ω ℓ : ℝ) (nData : ℕ) :
    sessionStorage H C P M ω ℓ nData =
      H + C + P + (recordCount P M : ℝ) * ω + (nData : ℝ) * ℓ := by rfl

/-- Stream-reassembled session storage drops the transport-header term. -/
theorem streamSessionStorage_eq (H C P M ω : ℝ) :
    streamSessionStorage H C P M ω = H + C + P + (recordCount P M : ℝ) * ω := by
  simp only [streamSessionStorage, sessionStorage, Nat.cast_zero, mul_zero, add_zero]

/-- Quotient representation of `protocolOverhead`. -/
theorem protocolOverhead_eq_div (H C P M ω ℓ : ℝ) (nData : ℕ) :
    protocolOverhead H C P M ω ℓ nData = sessionStorage H C P M ω ℓ nData / P := by rfl

/-- Quotient representation of `streamOverhead`. -/
theorem streamOverhead_eq_div (H C P M ω : ℝ) :
    streamOverhead H C P M ω = streamSessionStorage H C P M ω / P := by rfl

/-- Stream-reassembled overhead ratio equals `protocolOverhead` with zero transport headers. -/
theorem streamOverhead_eq_protocolOverhead_zero (H C P M ω : ℝ) :
    streamOverhead H C P M ω = protocolOverhead H C P M ω 0 0 := by rfl

/-- Exact formula `framingAsymptote ω M = 1 + ω / M` (`eq:framing-asymptote`). -/
theorem framingAsymptote_eq_one_add (ω M : ℝ) :
    framingAsymptote ω M = 1 + ω / M := by rfl

/-- Framing asymptote of a `ProtocolFraming` profile in terms of `framingAsymptote`. -/
theorem ProtocolFraming.asymptote_eq (pf : ProtocolFraming) :
    pf.asymptote = framingAsymptote pf.recordOverhead pf.maxPayload := by rfl

/-- Stream overhead at payload `P` of a `ProtocolFraming` profile. -/
theorem ProtocolFraming.streamOverheadAt_eq (pf : ProtocolFraming) (P : ℝ) :
    pf.streamOverheadAt P =
      streamOverhead pf.handshake pf.sessionSetup P pf.maxPayload pf.recordOverhead := by rfl

/-! ## Section 5.3: Global Storage Economics and Multi-Year Cumulative Cost -/

/-- Annual archive storage expenditure `C₁ = f · V · α · c` (`main.tex:322`), for harvest
fraction `f`, annual traffic volume `V`, overhead ratio `α`, and unit storage price `c`. -/
def annualHarvestCost (f V α c : ℝ) : ℝ :=
  f * V * α * c

/-- Multiplicative form of `annualHarvestCost`. -/
theorem annualHarvestCost_eq_mul (f V α c : ℝ) :
    annualHarvestCost f V α c = f * V * α * c := by rfl

/-- Annual net compounding factor `(1 + γ)(1 - δ)` combining traffic growth rate `γ` and
storage price-decline rate `δ` (`eq:cumulative-cost`, `main.tex:332-335`). -/
def netGrowthFactor (γ δ : ℝ) : ℝ :=
  (1 + γ) * (1 - δ)

/-- Multiplicative form of `netGrowthFactor`. -/
theorem netGrowthFactor_eq_mul (γ δ : ℝ) :
    netGrowthFactor γ δ = (1 + γ) * (1 - δ) := by rfl

/-- Cumulative storage expenditure over retention horizon `T` years (`eq:cumulative-cost`,
`main.tex:332-335`): `C(T) = ∑_{i=0}^{T-1} (T - i) · V₀ · (1 + γ)ⁱ · C₀ · (1 - δ)ⁱ`. -/
def cumulativeCost (V₀ C₀ γ δ : ℝ) (T : ℕ) : ℝ :=
  ∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * V₀ * (1 + γ) ^ i * C₀ * (1 - δ) ^ i

/-- Factored sum form of `cumulativeCost` using `netGrowthFactor`. -/
theorem cumulativeCost_eq_mul_sum (V₀ C₀ γ δ : ℝ) (T : ℕ) :
    cumulativeCost V₀ C₀ γ δ T =
      V₀ * C₀ * ∑ i ∈ Finset.range T, ((T : ℝ) - (i : ℝ)) * (netGrowthFactor γ δ) ^ i := by
  unfold cumulativeCost netGrowthFactor
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow]
  ring

/-- Cumulative cost over a zero-year horizon vanishes. -/
@[simp]
theorem cumulativeCost_zero (V₀ C₀ γ δ : ℝ) :
    cumulativeCost V₀ C₀ γ δ 0 = 0 := by
  simp only [cumulativeCost, Finset.range_zero, Finset.sum_empty]

/-! ## Section 6: Rekeying Multipliers and Record Padding -/

/-- Full-transcript quantum rekeying multiplier `E(P, R) = ⌈P / R⌉` (`main.tex:288, 394`),
giving the number of independent ephemeral key exchanges across payload `P` with rekey budget
`R`. -/
noncomputable def quantumMultiplier (P R : ℝ) : ℕ :=
  Nat.ceil (P / R)

/-- Effective quantum multiplier against a partial-decryption adversary targeting `L` bytes of a
session of length `P` (`eq:E-eff`, `main.tex:398-401`): `E_eff(P, L, R) = ⌈min(L, P) / R⌉`. -/
noncomputable def effectiveQuantumMultiplier (P L R : ℝ) : ℕ :=
  Nat.ceil (min L P / R)

/-- Total per-session quantum computational workload `E · T_q` (`main.tex:287, 429`). -/
def quantumWorkload (E : ℕ) (Tq : ℝ) : ℝ :=
  (E : ℝ) * Tq

/-- Relative handshake overhead added by `E - 1` mid-session rekeys of size `H_rekey` across a
session of payload `P` (`main.tex:394, 417`). -/
noncomputable def rekeyOverheadRatio (P R Hrekey : ℝ) : ℝ :=
  ((quantumMultiplier P R - 1 : ℕ) : ℝ) * Hrekey / P

/-- Wire length of a TLS 1.3 record carrying `p` plaintext bytes padded to multiples of block size
`b`, with header length `r` and authentication tag length `t` (`eq:padded-record`,
`main.tex:439-443`): `⌈(p + 1) / b⌉ · b + r + t`. -/
noncomputable def paddedRecordLength (p b r t : ℕ) : ℕ :=
  Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) * b + r + t

/-- Total wire byte count of a padded session carrying `P` plaintext bytes split into `P / Mapp`
full records of `Mapp` plaintext bytes plus a final partial record of `P % Mapp` bytes when
`P % Mapp ≠ 0` (`sec:mit-padding`, `main.tex:438-452`). -/
noncomputable def paddedSessionStorage (H P Mapp b r t : ℕ) : ℕ :=
  H + (P / Mapp) * paddedRecordLength Mapp b r t +
    if P % Mapp = 0 then 0 else paddedRecordLength (P % Mapp) b r t

/-- Ceiling characterization of `quantumMultiplier`. -/
theorem quantumMultiplier_eq_ceil (P R : ℝ) :
    quantumMultiplier P R = Nat.ceil (P / R) := by rfl

/-- Ceiling characterization of `effectiveQuantumMultiplier`. -/
theorem effectiveQuantumMultiplier_eq_ceil (P L R : ℝ) :
    effectiveQuantumMultiplier P L R = Nat.ceil (min L P / R) := by rfl

/-- Multiplicative form of `quantumWorkload`. -/
theorem quantumWorkload_eq_mul (E : ℕ) (Tq : ℝ) :
    quantumWorkload E Tq = (E : ℝ) * Tq := by rfl

/-- Quotient form of `rekeyOverheadRatio`. -/
theorem rekeyOverheadRatio_eq_div (P R Hrekey : ℝ) :
    rekeyOverheadRatio P R Hrekey = ((quantumMultiplier P R - 1 : ℕ) : ℝ) * Hrekey / P := by rfl

/-- Ceiling formula for `paddedRecordLength` (`eq:padded-record`). -/
theorem paddedRecordLength_eq_ceil (p b r t : ℕ) :
    paddedRecordLength p b r t = Nat.ceil (((p : ℝ) + 1) / (b : ℝ)) * b + r + t := by rfl

/-- Decomposition of `paddedSessionStorage` into handshake, full records, and optional partial
record. -/
theorem paddedSessionStorage_eq_add (H P Mapp b r t : ℕ) :
    paddedSessionStorage H P Mapp b r t =
      H + (P / Mapp) * paddedRecordLength Mapp b r t +
        if P % Mapp = 0 then 0 else paddedRecordLength (P % Mapp) b r t := by rfl

/-- Non-degeneracy of the three concrete protocol profiles from `main.tex`. -/
theorem protocolProfiles_nontrivial :
    tls13Framing.recordOverhead = 22 ∧
      sshFraming.recordOverhead = 28.5 ∧
      quicFraming.recordOverhead = 27 :=
  ⟨tls13Framing_recordOverhead, sshFraming_recordOverhead, quicFraming_recordOverhead⟩

/-! ## Section 4 & Appendix A: Key Transport, KeyUpdate, and PSK Cascade Definitions -/

/-- Abstract model of non-forward-secret static key transport (such as TLS 1.2 RSA key transport,
`sec:tls12-hndl`, `main.tex:139, 383`): every session encrypts its pre-master secret under the same
long-term public key `pk` and derives session keys deterministically via `deriveKey`. -/
@[ext]
structure StaticKeyTransport (PK SK PMS Cipher Transcript SessionKey : Type*) where
  /-- Server long-term public key. -/
  pk : PK
  /-- Server long-term private key. -/
  sk : SK
  /-- Client pre-master secret encapsulation under `pk`. -/
  encap : PK → PMS → Cipher
  /-- Server decryption of the encapsulated pre-master secret under `sk`. -/
  decap : SK → Cipher → PMS
  /-- Decapsulation recovers the encapsulated pre-master secret. -/
  decap_encap : ∀ pms, decap sk (encap pk pms) = pms
  /-- Deterministic key derivation from pre-master secret and transcript (TLS 1.2 PRF). -/
  deriveKey : PMS → Transcript → SessionKey

/-- Epoch-`m` traffic secret in a deterministic key-update chain (`sec:tls13-hndl`, `main.tex:151,
431`): `step^[m] s₀` derives each epoch from its predecessor via HKDF with no fresh randomness. -/
def keyUpdateEpoch {Secret : Type*} (step : Secret → Secret) (s₀ : Secret) (m : ℕ) : Secret :=
  step^[m] s₀

/-- Epoch `0` of a deterministic `KeyUpdate` chain is the initial traffic secret `s₀`. -/
@[simp]
theorem keyUpdateEpoch_zero {Secret : Type*} (step : Secret → Secret) (s₀ : Secret) :
    keyUpdateEpoch step s₀ 0 = s₀ := by
  rfl

/-- Epoch `m + 1` of a deterministic `KeyUpdate` chain applies `step` to epoch `m`. -/
@[simp]
theorem keyUpdateEpoch_succ {Secret : Type*} (step : Secret → Secret) (s₀ : Secret) (m : ℕ) :
    keyUpdateEpoch step s₀ (m + 1) = step (keyUpdateEpoch step s₀ m) := by
  unfold keyUpdateEpoch
  exact Function.iterate_succ_apply' step m s₀

/-- Recursive Resumption Master Secret along a TLS 1.3 pure-PSK resumption cascade
(`appendix:tls13-resumption`, `appendix:tls13-0rtt`, `main.tex:151, 509-519`):
session `0` derives `rms₀ = initRMS Z₀ (tr 0)`; each subsequent pure-PSK session `j + 1` derives
its PSK from `rms_j` and `nonce j` and its next resumption master secret deterministically from
that PSK and `tr (j + 1)` with no fresh ephemeral exchange. -/
def pskCascadeRMS {SharedSecret Transcript Nonce Secret : Type*}
    (initRMS : SharedSecret → Transcript → Secret)
    (derivePsk : Secret → Nonce → Secret)
    (nextRMS : Secret → Transcript → Secret)
    (Z₀ : SharedSecret) (tr : ℕ → Transcript) (nonce : ℕ → Nonce) : ℕ → Secret
  | 0 => initRMS Z₀ (tr 0)
  | j + 1 => nextRMS (derivePsk (pskCascadeRMS initRMS derivePsk nextRMS Z₀ tr nonce j) (nonce j))
      (tr (j + 1))

/-- Base session (`j = 0`) of a pure-PSK resumption cascade. -/
@[simp]
theorem pskCascadeRMS_zero {SharedSecret Transcript Nonce Secret : Type*}
    (initRMS : SharedSecret → Transcript → Secret)
    (derivePsk : Secret → Nonce → Secret)
    (nextRMS : Secret → Transcript → Secret)
    (Z₀ : SharedSecret) (tr : ℕ → Transcript) (nonce : ℕ → Nonce) :
    pskCascadeRMS initRMS derivePsk nextRMS Z₀ tr nonce 0 = initRMS Z₀ (tr 0) := by
  rfl

/-- Inductive step of a pure-PSK resumption cascade. -/
@[simp]
theorem pskCascadeRMS_succ {SharedSecret Transcript Nonce Secret : Type*}
    (initRMS : SharedSecret → Transcript → Secret)
    (derivePsk : Secret → Nonce → Secret)
    (nextRMS : Secret → Transcript → Secret)
    (Z₀ : SharedSecret) (tr : ℕ → Transcript) (nonce : ℕ → Nonce) (j : ℕ) :
    pskCascadeRMS initRMS derivePsk nextRMS Z₀ tr nonce (j + 1) =
      nextRMS (derivePsk (pskCascadeRMS initRMS derivePsk nextRMS Z₀ tr nonce j) (nonce j))
        (tr (j + 1)) := by
  rfl

/-- 0-RTT early traffic secret derived at depth `j + 1` in a pure-PSK cascade
(`appendix:tls13-0rtt`, `main.tex:518`). -/
def pskCascadeEarlySecret {SharedSecret Transcript Nonce Secret : Type*}
    (initRMS : SharedSecret → Transcript → Secret)
    (derivePsk : Secret → Nonce → Secret)
    (nextRMS : Secret → Transcript → Secret)
    (deriveEarly : Secret → Transcript → Secret)
    (Z₀ : SharedSecret) (tr : ℕ → Transcript) (nonce : ℕ → Nonce) (j : ℕ) : Secret :=
  deriveEarly
    (derivePsk (pskCascadeRMS initRMS derivePsk nextRMS Z₀ tr nonce j) (nonce j))
    (tr (j + 1))

/-- Expansion of `pskCascadeEarlySecret` in terms of `pskCascadeRMS`. -/
theorem pskCascadeEarlySecret_eq {SharedSecret Transcript Nonce Secret : Type*}
    (initRMS : SharedSecret → Transcript → Secret)
    (derivePsk : Secret → Nonce → Secret)
    (nextRMS : Secret → Transcript → Secret)
    (deriveEarly : Secret → Transcript → Secret)
    (Z₀ : SharedSecret) (tr : ℕ → Transcript) (nonce : ℕ → Nonce) (j : ℕ) :
    pskCascadeEarlySecret initRMS derivePsk nextRMS deriveEarly Z₀ tr nonce j =
      deriveEarly
        (derivePsk (pskCascadeRMS initRMS derivePsk nextRMS Z₀ tr nonce j) (nonce j))
        (tr (j + 1)) := by
  rfl

end Papers.arxiv_2603_01091

end
