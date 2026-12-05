module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cuong Le, Thang X. Vu, Stefano Andrenacci,
   Symeon Chatzinotas, "Constrained MARL for Coexisting TN-NTN Resource Allocation: Scalability
   and Flexibility", arXiv:2601.13883 (v1), https://arxiv.org/abs/2601.13883. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Downlink TN-NTN OFDM System Model and Sum-Rate Optimization Formulation

This module formalizes Section II of Cuong Le, Thang X. Vu,
Stefano Andrenacci, and Symeon Chatzinotas, *"Constrained MARL for Coexisting TN-NTN Resource
Allocation: Scalability and Flexibility"* (`arXiv:2601.13883v1`).

We model a coexisting terrestrial / non-terrestrial (TN-NTN) downlink orthogonal frequency-division
multiplexing (OFDM) network with a finite set $\mathcal{N}$ of base stations (BSs), associated user
sets $\mathcal{K}_n$ for each $n \in \mathcal{N}$, and subchannel index sets $\mathcal{F}_n$ each
of bandwidth $W > 0$:

1. **System parameters and channel state (`DownlinkSystem`, `ChannelState`)**:
   base-station user associations $\mathcal{K}_n$, subchannel sets $\mathcal{F}_n$, subchannel
   bandwidth $W > 0$, noise spectral density $N_0 > 0$, per-BS maximum transmit power
   $p_{\max} > 0$, per-user QoS rate thresholds $\eta_k \ge 0$, complex channel coefficients
   $h_{k,n,f} \in \mathbb{C}$ with power gain $|h_{k,n,f}|^2 = \|h_{k,n,f}\|^2 \ge 0$, and
   large-scale pathloss.
2. **Orthogonal subchannel assignment and power constraints**:
   - Orthogonal intra-BS OFDM assignment constraint (`\label{ctr:orthogonal}`, Eq. (1)):
     $x_{k,n,f} \in \{0, 1\}$ and $\sum_{k \in \mathcal{K}_n} x_{k,n,f} \le 1$ for all
     $f \in \mathcal{F}_n$ and $n \in \mathcal{N}$.
   - Subchannel transmit power constraint (`\label{ctr:sub_channel_power}`, Eq. (2)):
     $0 \le p_{k,n,f} \le x_{k,n,f} p_{\max}$ for all $k \in \mathcal{K}_n$,
     $f \in \mathcal{F}_n$, and $n \in \mathcal{N}$.
3. **Inter-BS interference and Shannon achievable rate**:
   - Inter-BS interference power (`interBSInterference`):
     $g_{k,n,f} = \sum_{l \in \mathcal{N} \setminus \{n\}} \sum_{k' \in \mathcal{K}_l}
       |h_{k,l,f}|^2 p_{k',l,f}$.
   - Achievable data rate (`\label{eq:rate}`, Eq. (3)):
     $R_{k,n,f} = W \log_2\left(1 + \frac{|h_{k,n,f}|^2 p_{k,n,f}}{g_{k,n,f} + W N_0}\right)$.
4. **Conventional constrained sum-rate maximization problem (P1)**:
   maximizing $\sum_{n \in \mathcal{N}} \sum_{k \in \mathcal{K}_n} \sum_{f \in \mathcal{F}_n}
   R_{k,n,f}$ subject to the QoS constraint (`\label{ctr:qos}`, Eq. (4)), per-BS total transmit
   power constraint (`\label{ctr:total_power}`, Eq. (5)), and constraints (1)–(2).

## Main declarations

- `Papers.arxiv_2601_13883.PlatformType`: terrestrial (`tbs`) vs non-terrestrial (`ntbs`) base
  station classification.
- `Papers.arxiv_2601_13883.DownlinkSystem`: coexisting TN-NTN downlink system parameters.
- `Papers.arxiv_2601_13883.ChannelState`: global channel state information (complex subchannel
  coefficients $h_{k,n,f} \in \mathbb{C}$ and BS-user pathloss).
- `Papers.arxiv_2601_13883.IsBinaryAssignment`,
  `Papers.arxiv_2601_13883.SatisfiesOrthogonal`: binary and orthogonal subchannel assignment
  predicates (`\label{ctr:orthogonal}`, Eq. (1)).
- `Papers.arxiv_2601_13883.SatisfiesSubchannelPower`: per-subchannel transmit power bound
  (`\label{ctr:sub_channel_power}`, Eq. (2)).
- `Papers.arxiv_2601_13883.interBSInterference`: inter-BS co-channel interference power
  $g_{k,n,f}$.
- `Papers.arxiv_2601_13883.achievableRate`: user achievable rate $R_{k,n,f}$ on subchannel $f$
  of BS $n$ (`\label{eq:rate}`, Eq. (3)).
- `Papers.arxiv_2601_13883.userTotalRate`, `Papers.arxiv_2601_13883.systemSumRate`: per-user
  data rate across $\mathcal{F}_n$ and total system sum-rate objective of (P1).
- `Papers.arxiv_2601_13883.SatisfiesQoS`, `Papers.arxiv_2601_13883.SatisfiesTotalPower`,
  `Papers.arxiv_2601_13883.IsFeasibleP1`, `Papers.arxiv_2601_13883.IsOptimalP1`:
  QoS constraint (`\label{ctr:qos}`, Eq. (4)), total power constraint (`\label{ctr:total_power}`,
  Eq. (5)), and feasibility and optimality for problem (`\label{prob:max_sum_rate}`, P1).

## Source correspondence

- `Mainfile.tex`, Section II:
  - `\label{ctr:orthogonal}` (Eq. (1)): `SatisfiesOrthogonal`.
  - `\label{ctr:sub_channel_power}` (Eq. (2)): `SatisfiesSubchannelPower`.
  - `\label{eq:rate}` (Eq. (3)): `interBSInterference`, `achievableRate`.
  - `\label{prob:max_sum_rate}` (Tag `P1`), `\label{ctr:qos}` (Eq. (4)),
    `\label{ctr:total_power}` (Eq. (5)): `systemSumRate`, `SatisfiesQoS`, `SatisfiesTotalPower`,
    `IsFeasibleP1`, `IsOptimalP1`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2601_13883

/-! ### 1. Coexisting TN-NTN Downlink OFDM System Parameters and Channel State -/

/-- Classification of a base station in a coexisting terrestrial / non-terrestrial network into a
terrestrial base station (`tbs`, Rayleigh fading links) or a non-terrestrial base station (`ntbs`,
satellite or UAV platform with line-of-sight links). -/
inductive PlatformType : Type
  | tbs : PlatformType
  | ntbs : PlatformType
  deriving DecidableEq, Repr

instance : Fintype PlatformType where
  elems := {.tbs, .ntbs}
  complete x := by cases x <;> simp

/-- System parameters for a coexisting TN-NTN downlink OFDM network over a type `BS` of base
stations ($\mathcal{N}$), a type `User` of users ($\mathcal{K}$), and a type `Subchannel` of
frequency subchannels:
- `platform n`: whether BS $n$ is a TBS or NTBS,
- `users n`: the finite set $\mathcal{K}_n$ of users associated with BS $n$,
- `subchannels n`: the finite set $\mathcal{F}_n$ of subchannels managed by BS $n$,
- `bandwidth`: the bandwidth $W > 0$ of each subchannel,
- `noiseDensity`: the noise power spectral density $N_0 > 0$,
- `maxPower`: the maximum total transmit power $p_{\max} > 0$ at each BS,
- `qosThreshold k`: the minimum data-rate requirement $\eta_k \ge 0$ of user $k$,
- `users_disjoint`: user association sets $\mathcal{K}_n$ of distinct BSs are disjoint. -/
@[ext]
structure DownlinkSystem (BS User Subchannel : Type*) where
  /-- Platform classification (terrestrial vs non-terrestrial) of each base station. -/
  platform : BS → PlatformType
  /-- Finite set $\mathcal{K}_n$ of users associated with base station $n$. -/
  users : BS → Finset User
  /-- Finite set $\mathcal{F}_n$ of subchannels available at base station $n$. -/
  subchannels : BS → Finset Subchannel
  /-- Bandwidth $W$ of each subchannel. -/
  bandwidth : ℝ
  /-- Receiver noise power spectral density $N_0$. -/
  noiseDensity : ℝ
  /-- Maximum total transmit power $p_{\max}$ per base station. -/
  maxPower : ℝ
  /-- Minimum required data rate $\eta_k$ (QoS threshold) for user $k$. -/
  qosThreshold : User → ℝ
  /-- Subchannel bandwidth is strictly positive ($W > 0$). -/
  bandwidth_pos : 0 < bandwidth
  /-- Noise spectral density is strictly positive ($N_0 > 0$). -/
  noiseDensity_pos : 0 < noiseDensity
  /-- Maximum BS transmit power is strictly positive ($p_{\max} > 0$). -/
  maxPower_pos : 0 < maxPower
  /-- User QoS rate requirements are nonnegative ($\eta_k \ge 0$). -/
  qosThreshold_nonneg : ∀ k, 0 ≤ qosThreshold k
  /-- Distinct base stations have disjoint associated user sets $\mathcal{K}_n$. -/
  users_disjoint : Pairwise fun n₁ n₂ ↦ Disjoint (users n₁) (users n₂)

/-- Global channel state $s_t$ of the downlink system at a time step, comprising complex channel
coefficients $h_{k,n,f} \in \mathbb{C}$ between every BS $n$, user $k$, and subchannel $f$, and
large-scale pathloss values between every BS $n$ and user $k$. -/
@[ext]
structure ChannelState (BS User Subchannel : Type*) where
  /-- Complex channel fading coefficient $h_{k,n,f} \in \mathbb{C}$ of subchannel $f$ between BS
  $n$ and user $k$. -/
  channelCoeff : User → BS → Subchannel → ℂ
  /-- Large-scale pathloss between BS $n$ and user $k$. -/
  pathloss : User → BS → ℝ

section SystemBasics

variable {BS User Subchannel : Type*}

/-- Channel power gain $|h_{k,n,f}|^2 = \|h_{k,n,f}\|^2 \ge 0$ of subchannel $f$ between BS $n$
and user $k$ in channel state $s$. -/
def ChannelState.gain (s : ChannelState BS User Subchannel)
    (k : User) (n : BS) (f : Subchannel) : ℝ :=
  ‖s.channelCoeff k n f‖ ^ 2

lemma ChannelState.gain_def (s : ChannelState BS User Subchannel)
    (k : User) (n : BS) (f : Subchannel) :
    s.gain k n f = ‖s.channelCoeff k n f‖ ^ 2 := by rfl

@[simp]
lemma ChannelState.gain_nonneg (s : ChannelState BS User Subchannel)
    (k : User) (n : BS) (f : Subchannel) :
    0 ≤ s.gain k n f :=
  sq_nonneg ‖s.channelCoeff k n f‖

/-- Noise power $W N_0$ per subchannel in a `DownlinkSystem`. -/
def DownlinkSystem.noisePower (sys : DownlinkSystem BS User Subchannel) : ℝ :=
  sys.bandwidth * sys.noiseDensity

lemma DownlinkSystem.noisePower_def (sys : DownlinkSystem BS User Subchannel) :
    sys.noisePower = sys.bandwidth * sys.noiseDensity := by rfl

/-- The subchannel noise power $W N_0$ is strictly positive. -/
theorem DownlinkSystem.noisePower_pos (sys : DownlinkSystem BS User Subchannel) :
    0 < sys.noisePower :=
  mul_pos sys.bandwidth_pos sys.noiseDensity_pos

theorem DownlinkSystem.noisePower_ne_zero (sys : DownlinkSystem BS User Subchannel) :
    sys.noisePower ≠ 0 :=
  sys.noisePower_pos.ne'

/-- Set $\mathcal{K} = \bigcup_{n \in \mathcal{N}} \mathcal{K}_n$ of all associated users across all
base stations. -/
def DownlinkSystem.allUsers [Fintype BS] [DecidableEq User]
    (sys : DownlinkSystem BS User Subchannel) : Finset User :=
  Finset.univ.biUnion sys.users

lemma DownlinkSystem.allUsers_def [Fintype BS] [DecidableEq User]
    (sys : DownlinkSystem BS User Subchannel) :
    sys.allUsers = Finset.univ.biUnion sys.users := by rfl

@[simp, grind =]
lemma DownlinkSystem.mem_allUsers_iff [Fintype BS] [DecidableEq User]
    (sys : DownlinkSystem BS User Subchannel) (k : User) :
    k ∈ sys.allUsers ↔ ∃ n : BS, k ∈ sys.users n := by
  simp [DownlinkSystem.allUsers]

/-- Because the user sets $\mathcal{K}_n$ are pairwise disjoint, the total number of associated
users $|\mathcal{K}|$ equals $\sum_{n \in \mathcal{N}} |\mathcal{K}_n|$. -/
theorem DownlinkSystem.card_allUsers_eq_sum [Fintype BS] [DecidableEq User]
    (sys : DownlinkSystem BS User Subchannel) :
    sys.allUsers.card = ∑ n : BS, (sys.users n).card :=
  Finset.card_biUnion fun _ _ _ _ hne ↦ sys.users_disjoint hne

/-! ### 2. Orthogonal Subchannel Assignment and Transmit Power Constraints -/

/-- Binary channel assignment constraint: $x_{k,n,f} \in \{0, 1\}$ for every user $k$, BS $n$, and
subchannel $f$. -/
def IsBinaryAssignment (x : User → BS → Subchannel → ℝ) : Prop :=
  ∀ k n f, x k n f = 0 ∨ x k n f = 1

lemma isBinaryAssignment_def (x : User → BS → Subchannel → ℝ) :
    IsBinaryAssignment x = ∀ k n f, x k n f = 0 ∨ x k n f = 1 := by rfl

@[simp, grind =]
lemma isBinaryAssignment_iff {x : User → BS → Subchannel → ℝ} :
    IsBinaryAssignment x ↔ ∀ k n f, x k n f = 0 ∨ x k n f = 1 := by rfl

lemma IsBinaryAssignment.nonneg {x : User → BS → Subchannel → ℝ}
    (hx : IsBinaryAssignment x) (k : User) (n : BS) (f : Subchannel) :
    0 ≤ x k n f := by
  rcases hx k n f with h0 | h1 <;> linarith

lemma IsBinaryAssignment.le_one {x : User → BS → Subchannel → ℝ}
    (hx : IsBinaryAssignment x) (k : User) (n : BS) (f : Subchannel) :
    x k n f ≤ 1 := by
  rcases hx k n f with h0 | h1 <;> linarith

/-- Orthogonal OFDM subchannel assignment constraint (`\label{ctr:orthogonal}`, Eq. (1)):
$x$ is a binary assignment and $\sum_{k \in \mathcal{K}_n} x_{k,n,f} \le 1$ for every subchannel
$f \in \mathcal{F}_n$ and BS $n \in \mathcal{N}$. -/
def SatisfiesOrthogonal (sys : DownlinkSystem BS User Subchannel)
    (x : User → BS → Subchannel → ℝ) : Prop :=
  IsBinaryAssignment x ∧
    ∀ n : BS, ∀ f ∈ sys.subchannels n, ∑ k ∈ sys.users n, x k n f ≤ 1

lemma satisfiesOrthogonal_def (sys : DownlinkSystem BS User Subchannel)
    (x : User → BS → Subchannel → ℝ) :
    SatisfiesOrthogonal sys x =
      (IsBinaryAssignment x ∧
        ∀ n : BS, ∀ f ∈ sys.subchannels n, ∑ k ∈ sys.users n, x k n f ≤ 1) := by rfl

@[simp, grind =]
lemma satisfiesOrthogonal_iff {sys : DownlinkSystem BS User Subchannel}
    {x : User → BS → Subchannel → ℝ} :
    SatisfiesOrthogonal sys x ↔
      IsBinaryAssignment x ∧
        ∀ n : BS, ∀ f ∈ sys.subchannels n, ∑ k ∈ sys.users n, x k n f ≤ 1 := by rfl

/-- Per-subchannel transmit power constraint (`\label{ctr:sub_channel_power}`, Eq. (2)):
$0 \le p_{k,n,f} \le x_{k,n,f} p_{\max}$ for all $k \in \mathcal{K}_n$, $f \in \mathcal{F}_n$, and
$n \in \mathcal{N}$ (and $p_{k,n,f} = 0$ outside $\mathcal{K}_n \times \mathcal{F}_n$). -/
def SatisfiesSubchannelPower (sys : DownlinkSystem BS User Subchannel)
    (x p : User → BS → Subchannel → ℝ) : Prop :=
  (∀ k n f, 0 ≤ p k n f) ∧
    (∀ n : BS, ∀ f ∈ sys.subchannels n, ∀ k ∈ sys.users n,
      p k n f ≤ x k n f * sys.maxPower) ∧
    (∀ n : BS, ∀ f, ∀ k, (k ∉ sys.users n ∨ f ∉ sys.subchannels n) → p k n f = 0)

lemma satisfiesSubchannelPower_def (sys : DownlinkSystem BS User Subchannel)
    (x p : User → BS → Subchannel → ℝ) :
    SatisfiesSubchannelPower sys x p =
      ((∀ k n f, 0 ≤ p k n f) ∧
        (∀ n : BS, ∀ f ∈ sys.subchannels n, ∀ k ∈ sys.users n,
          p k n f ≤ x k n f * sys.maxPower) ∧
        (∀ n : BS, ∀ f, ∀ k, (k ∉ sys.users n ∨ f ∉ sys.subchannels n) → p k n f = 0)) := by rfl

@[simp, grind =]
lemma satisfiesSubchannelPower_iff {sys : DownlinkSystem BS User Subchannel}
    {x p : User → BS → Subchannel → ℝ} :
    SatisfiesSubchannelPower sys x p ↔
      (∀ k n f, 0 ≤ p k n f) ∧
        (∀ n : BS, ∀ f ∈ sys.subchannels n, ∀ k ∈ sys.users n,
          p k n f ≤ x k n f * sys.maxPower) ∧
        (∀ n : BS, ∀ f, ∀ k, (k ∉ sys.users n ∨ f ∉ sys.subchannels n) → p k n f = 0) := by rfl

/-- Under `SatisfiesSubchannelPower`, if subchannel $f \in \mathcal{F}_n$ is not assigned to user
$k \in \mathcal{K}_n$ ($x_{k,n,f} = 0$), then user $k$'s transmit power on $(n, f)$ vanishes. -/
theorem SatisfiesSubchannelPower.power_eq_zero_of_assign_eq_zero
    {sys : DownlinkSystem BS User Subchannel} {x p : User → BS → Subchannel → ℝ}
    (hp : SatisfiesSubchannelPower sys x p) {n : BS} {f : Subchannel} (hf : f ∈ sys.subchannels n)
    {k : User} (hk : k ∈ sys.users n) (hx : x k n f = 0) :
    p k n f = 0 := by
  have h1 := hp.1 k n f
  have h2 := hp.2.1 n f hf k hk
  rw [hx, zero_mul] at h2
  linarith

/-! ### 3. Inter-BS Interference and Achievable Data Rate -/

/-- Inter-BS co-channel interference power $g_{k,n,f}$ experienced by user $k$ on subchannel $f$ of
base station $n$:
$$g_{k,n,f} = \sum_{l \in \mathcal{N} \setminus \{n\}} \sum_{k' \in \mathcal{K}_l}
  |h_{k,l,f}|^2 p_{k',l,f}.$$ -/
def interBSInterference [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) : ℝ :=
  ∑ l ∈ Finset.univ.erase n, ∑ k' ∈ sys.users l, s.gain k l f * p k' l f

lemma interBSInterference_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) :
    interBSInterference sys s p k n f =
      ∑ l ∈ Finset.univ.erase n, ∑ k' ∈ sys.users l, s.gain k l f * p k' l f := by rfl

/-- When transmit powers are nonnegative, the inter-BS interference power $g_{k,n,f}$ is
nonnegative. -/
theorem interBSInterference_nonneg [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    {p : User → BS → Subchannel → ℝ} (hp : ∀ k' l f', 0 ≤ p k' l f')
    (k : User) (n : BS) (f : Subchannel) :
    0 ≤ interBSInterference sys s p k n f :=
  Finset.sum_nonneg fun l _ ↦
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (s.gain_nonneg k l f) (hp k' l f)

/-- For nonnegative transmit powers, the denominator $g_{k,n,f} + W N_0$ of the SINR is strictly
positive. -/
theorem interBSInterference_add_noisePower_pos [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    {p : User → BS → Subchannel → ℝ} (hp : ∀ k' l f', 0 ≤ p k' l f')
    (k : User) (n : BS) (f : Subchannel) :
    0 < interBSInterference sys s p k n f + sys.noisePower :=
  add_pos_of_nonneg_of_pos (interBSInterference_nonneg sys s hp k n f) sys.noisePower_pos

/-- Signal-to-interference-plus-noise ratio (SINR)
$\frac{|h_{k,n,f}|^2 p_{k,n,f}}{g_{k,n,f} + W N_0}$ of user $k$ on subchannel $f$ of BS $n$. -/
def subchannelSINR [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) : ℝ :=
  (s.gain k n f * p k n f) / (interBSInterference sys s p k n f + sys.noisePower)

lemma subchannelSINR_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) :
    subchannelSINR sys s p k n f =
      (s.gain k n f * p k n f) / (interBSInterference sys s p k n f + sys.noisePower) := by rfl

/-- When transmit powers are nonnegative, the subchannel SINR is nonnegative. -/
theorem subchannelSINR_nonneg [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    {p : User → BS → Subchannel → ℝ} (hp : ∀ k' l f', 0 ≤ p k' l f')
    (k : User) (n : BS) (f : Subchannel) :
    0 ≤ subchannelSINR sys s p k n f :=
  div_nonneg (mul_nonneg (s.gain_nonneg k n f) (hp k n f))
    (interBSInterference_add_noisePower_pos sys s hp k n f).le

/-- Achievable data rate (`\label{eq:rate}`, Eq. (3)) for user $k$ on subchannel $f$ of BS $n$:
$$R_{k,n,f} = W \log_2\left(1 + \frac{|h_{k,n,f}|^2 p_{k,n,f}}{g_{k,n,f} + W N_0}\right).$$ -/
def achievableRate [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) : ℝ :=
  sys.bandwidth * Real.logb 2 (1 + subchannelSINR sys s p k n f)

lemma achievableRate_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) (f : Subchannel) :
    achievableRate sys s p k n f =
      sys.bandwidth *
        Real.logb 2
          (1 + (s.gain k n f * p k n f) /
            (interBSInterference sys s p k n f + sys.noisePower)) := by rfl

/-- When user $k$'s transmit power on subchannel $f$ of BS $n$ is zero, the achievable rate
$R_{k,n,f}$ is zero. -/
@[simp, grind =]
theorem achievableRate_eq_zero_of_power_eq_zero [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    {p : User → BS → Subchannel → ℝ} {k : User} {n : BS} {f : Subchannel}
    (hp0 : p k n f = 0) :
    achievableRate sys s p k n f = 0 := by
  simp [achievableRate, subchannelSINR, hp0]

/-- For nonnegative transmit powers, the achievable rate $R_{k,n,f}$ is nonnegative. -/
theorem achievableRate_nonneg [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    {p : User → BS → Subchannel → ℝ} (hp : ∀ k' l f', 0 ≤ p k' l f')
    (k : User) (n : BS) (f : Subchannel) :
    0 ≤ achievableRate sys s p k n f := by
  refine mul_nonneg sys.bandwidth_pos.le ?_
  refine Real.logb_nonneg (by norm_num) ?_
  linarith [subchannelSINR_nonneg sys s hp k n f]

/-- If two power profiles $p$ and $p'$ agree on the direct link $(k, n, f)$ and on all interfering
links $(k', l, f)$ for $l \neq n$ and $k' \in \mathcal{K}_l$, then they yield the same interference
$g_{k,n,f}$ and the same achievable rate $R_{k,n,f}$. -/
theorem interBSInterference_congr [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    {p p' : User → BS → Subchannel → ℝ} {k : User} {n : BS} {f : Subchannel}
    (hInterf : ∀ l : BS, l ≠ n → ∀ k' ∈ sys.users l, p k' l f = p' k' l f) :
    interBSInterference sys s p k n f = interBSInterference sys s p' k n f := by
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : l ≠ n := (Finset.mem_erase.mp hl).1
  exact Finset.sum_congr rfl fun k' hk' ↦ by rw [hInterf l hne k' hk']

/-- Congruence of `achievableRate` when direct power $p_{k,n,f}$ and same-subchannel cross-BS
powers $p_{k',l,f}$ ($l \neq n$, $k' \in \mathcal{K}_l$) agree. -/
theorem achievableRate_congr [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    {p p' : User → BS → Subchannel → ℝ} {k : User} {n : BS} {f : Subchannel}
    (hDirect : p k n f = p' k n f)
    (hInterf : ∀ l : BS, l ≠ n → ∀ k' ∈ sys.users l, p k' l f = p' k' l f) :
    achievableRate sys s p k n f = achievableRate sys s p' k n f := by
  simp only [achievableRate, subchannelSINR, hDirect,
    interBSInterference_congr sys s hInterf]

/-! ### 4. Conventional Constrained Sum-Rate Optimization Problem (P1) -/

/-- Total achievable data rate $\sum_{f \in \mathcal{F}_n} R_{k,n,f}$ of user $k$ across all
subchannels of BS $n$. -/
def userTotalRate [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) : ℝ :=
  ∑ f ∈ sys.subchannels n, achievableRate sys s p k n f

lemma userTotalRate_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) (k : User) (n : BS) :
    userTotalRate sys s p k n = ∑ f ∈ sys.subchannels n, achievableRate sys s p k n f := by rfl

/-- Total system sum-rate objective of problem (`\label{prob:max_sum_rate}`, Tag `P1`):
$$\sum_{n \in \mathcal{N}} \sum_{k \in \mathcal{K}_n} \sum_{f \in \mathcal{F}_n} R_{k,n,f}.$$ -/
def systemSumRate [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) : ℝ :=
  ∑ n : BS, ∑ k ∈ sys.users n, ∑ f ∈ sys.subchannels n, achievableRate sys s p k n f

lemma systemSumRate_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) :
    systemSumRate sys s p =
      ∑ n : BS, ∑ k ∈ sys.users n, ∑ f ∈ sys.subchannels n, achievableRate sys s p k n f := by rfl

/-- The system sum-rate equals the sum of `userTotalRate` over all base stations and associated
users. -/
theorem systemSumRate_eq_sum_userTotalRate [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) :
    systemSumRate sys s p = ∑ n : BS, ∑ k ∈ sys.users n, userTotalRate sys s p k n := by rfl

/-- Interchanging the user and subchannel summations in `systemSumRate`. -/
theorem systemSumRate_eq_sum_subchannels_users [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) :
    systemSumRate sys s p =
      ∑ n : BS, ∑ f ∈ sys.subchannels n, ∑ k ∈ sys.users n, achievableRate sys s p k n f :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Quality-of-Service (QoS) minimum data-rate constraint (`\label{ctr:qos}`, Eq. (4)):
$\sum_{f \in \mathcal{F}_n} R_{k,n,f} \ge \eta_k$ for all $k \in \mathcal{K}_n$ and
$n \in \mathcal{N}$. -/
def SatisfiesQoS [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) : Prop :=
  ∀ n : BS, ∀ k ∈ sys.users n, sys.qosThreshold k ≤ userTotalRate sys s p k n

lemma satisfiesQoS_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) :
    SatisfiesQoS sys s p =
      ∀ n : BS, ∀ k ∈ sys.users n, sys.qosThreshold k ≤ userTotalRate sys s p k n := by rfl

@[simp, grind =]
lemma satisfiesQoS_iff [Fintype BS] [DecidableEq BS]
    {sys : DownlinkSystem BS User Subchannel} {s : ChannelState BS User Subchannel}
    {p : User → BS → Subchannel → ℝ} :
    SatisfiesQoS sys s p ↔
      ∀ n : BS, ∀ k ∈ sys.users n, sys.qosThreshold k ≤ userTotalRate sys s p k n := by rfl

/-- Per-BS total transmit power constraint (`\label{ctr:total_power}`, Eq. (5)):
$\sum_{f \in \mathcal{F}_n} \sum_{k \in \mathcal{K}_n} p_{k,n,f} \le p_{\max}$ for all
$n \in \mathcal{N}$. -/
def SatisfiesTotalPower (sys : DownlinkSystem BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) : Prop :=
  ∀ n : BS, ∑ f ∈ sys.subchannels n, ∑ k ∈ sys.users n, p k n f ≤ sys.maxPower

lemma satisfiesTotalPower_def (sys : DownlinkSystem BS User Subchannel)
    (p : User → BS → Subchannel → ℝ) :
    SatisfiesTotalPower sys p =
      ∀ n : BS, ∑ f ∈ sys.subchannels n, ∑ k ∈ sys.users n, p k n f ≤ sys.maxPower := by rfl

@[simp, grind =]
lemma satisfiesTotalPower_iff {sys : DownlinkSystem BS User Subchannel}
    {p : User → BS → Subchannel → ℝ} :
    SatisfiesTotalPower sys p ↔
      ∀ n : BS, ∑ f ∈ sys.subchannels n, ∑ k ∈ sys.users n, p k n f ≤ sys.maxPower := by rfl

/-- Joint feasibility predicate for the conventional sum-rate maximization problem
(`\label{prob:max_sum_rate}`, Tag `P1`): $(x, p)$ satisfies the QoS constraint (4), the per-BS
total transmit power constraint (5), the orthogonal assignment constraint (1), and the
per-subchannel transmit power constraint (2). -/
def IsFeasibleP1 [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (x p : User → BS → Subchannel → ℝ) : Prop :=
  SatisfiesQoS sys s p ∧
    SatisfiesTotalPower sys p ∧
    SatisfiesOrthogonal sys x ∧
    SatisfiesSubchannelPower sys x p

lemma isFeasibleP1_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (x p : User → BS → Subchannel → ℝ) :
    IsFeasibleP1 sys s x p =
      (SatisfiesQoS sys s p ∧
        SatisfiesTotalPower sys p ∧
        SatisfiesOrthogonal sys x ∧
        SatisfiesSubchannelPower sys x p) := by rfl

@[simp, grind =]
lemma isFeasibleP1_iff [Fintype BS] [DecidableEq BS]
    {sys : DownlinkSystem BS User Subchannel} {s : ChannelState BS User Subchannel}
    {x p : User → BS → Subchannel → ℝ} :
    IsFeasibleP1 sys s x p ↔
      SatisfiesQoS sys s p ∧
        SatisfiesTotalPower sys p ∧
        SatisfiesOrthogonal sys x ∧
        SatisfiesSubchannelPower sys x p := by rfl

/-- Optimality predicate for problem (`\label{prob:max_sum_rate}`, Tag `P1`): $(x, p)$ is feasible
for (P1) and achieves at least as large a sum-rate as every feasible pair $(x', p')$. -/
def IsOptimalP1 [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (x p : User → BS → Subchannel → ℝ) : Prop :=
  IsFeasibleP1 sys s x p ∧
    ∀ x' p', IsFeasibleP1 sys s x' p' → systemSumRate sys s p' ≤ systemSumRate sys s p

lemma isOptimalP1_def [Fintype BS] [DecidableEq BS]
    (sys : DownlinkSystem BS User Subchannel) (s : ChannelState BS User Subchannel)
    (x p : User → BS → Subchannel → ℝ) :
    IsOptimalP1 sys s x p =
      (IsFeasibleP1 sys s x p ∧
        ∀ x' p', IsFeasibleP1 sys s x' p' →
          systemSumRate sys s p' ≤ systemSumRate sys s p) := by rfl

end SystemBasics

end Papers.arxiv_2601_13883
