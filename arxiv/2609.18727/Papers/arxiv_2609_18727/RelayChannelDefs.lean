module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chun Hei Michael Shiu,
"Counterexample to a Proposed Capacity Characterization of the Relay Channel",
arXiv:2609.18727 (v1), https://arxiv.org/abs/2609.18727v1.
Original paper copyright (c) 2026 Chun Hei Michael Shiu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_18727/README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Memoryless Relay Channels, Block Codes, and Operational Capacity

Formalization of the operational relay channel model in Section 2
of Chun Hei Michael Shiu, *"Counterexample to a Proposed Capacity Characterization of the Relay
Channel"* (`arXiv:2609.18727v1`).

We define three-node discrete memoryless relay channels `DiscreteRelayChannel`, strictly causal
$(n, M)$ relay block codes `RelayBlockCode`, induced $n$-step output trajectory laws
`relayTrajectoryPMF`, per-message and uniform-message average block decoding error probabilities
`relayCodeWordError` and `relayAvgBlockError`, achievable rates `IsAchievableRelayRate`, and
operational relay channel capacity `relayCapacity` under standard Lean axioms.

## Main declarations

- `DiscreteRelayChannel`, `RelayBlockCode`, `RelayBlockCode.ofDirectCode`,
  `RelayBlockCode.relayTransmit`.
- `sum_prod_causal_relay_eq_one`, `relayTrajectoryPMF`, `relayCodeWordError`,
  `relayAvgBlockError`.
- `IsAchievableRelayRate`, `isAchievableRelayRate_zero`, `relayCapacity`.

## Source correspondence

In `main.tex`:
- Section 2 (`\label{sec: relay channel}`, lines 76–140): `DiscreteRelayChannel`,
  `RelayBlockCode`, `RelayBlockCode.relayTransmit`, `relayTrajectoryPMF`, `relayCodeWordError`,
  `relayAvgBlockError`, `IsAchievableRelayRate`, `relayCapacity`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_18727

/-! ### Discrete memoryless relay channels, block codes, and operational relay capacity -/

section RelayChannelOperational

variable {Xs Xr Yr Yd : Type*}

/-- A three-node discrete memoryless relay channel (DM-RC) with source input alphabet `Xs`,
relay input alphabet `Xr`, relay output alphabet `Yr`, and destination output alphabet `Yd`,
specified by a transition probability mass function $p(y_r, y_d \mid x_s, x_r)$. -/
abbrev DiscreteRelayChannel (Xs Xr Yr Yd : Type*) : Type _ :=
  Xs × Xr → PMF (Yr × Yd)

/-- Deterministic $(n, M)$ block code for a discrete memoryless relay channel:
- `sourceEncoder` maps each message $m \in [1 : M]$ to a length-$n$ source codeword $x_s^n(m)$,
- `relayEncoder` is a sequence of strictly causal relay encoders
  $f_{r,i} : \mathcal Y_r^{i-1} \to \mathcal X_r$ ($i \in \{0, \dots, n-1\}$),
- `decoder` maps each received destination sequence $y_d^n \in \mathcal Y_d^n$ to a message
  estimate `some m̂` or an error declaration `none` ($\mathrm{e}$). -/
@[ext]
structure RelayBlockCode (Xs Xr Yr Yd : Type*) (n M : ℕ) where
  /-- Source encoder $m \mapsto x_s^n(m)$. -/
  sourceEncoder : Fin M → (Fin n → Xs)
  /-- Strictly causal relay encoders $f_{r,i} : \mathcal Y_r^{i-1} \to \mathcal X_r$. -/
  relayEncoder : ∀ i : Fin n, (Fin i.val → Yr) → Xr
  /-- Destination decoder $y_d^n \mapsto \hat{m} \in \mathrm{Option}\,(\mathrm{Fin}\,M)$. -/
  decoder : (Fin n → Yd) → Option (Fin M)

/-- Lifting of a point-to-point `ChannelBlockCode Xs Yd n M` and a fixed relay input symbol
`xr₀ : Xr` to a `RelayBlockCode Xs Xr Yr Yd n M`. -/
def RelayBlockCode.ofDirectCode {n M : ℕ} (C : ChannelBlockCode Xs Yd n M) (xr₀ : Xr) :
    RelayBlockCode Xs Xr Yr Yd n M where
  sourceEncoder := C.encoder
  relayEncoder := fun _ _ ↦ xr₀
  decoder := fun yd ↦ some (C.decoder yd)

/-- Causal relay transmission sequence $X_{r,i} = f_{r,i}(Y_r^{i-1})$ induced by `C.relayEncoder`
on a relay observation sequence `yr : Fin n → Yr`. -/
@[expose]
def RelayBlockCode.relayTransmit {n M : ℕ} (C : RelayBlockCode Xs Xr Yr Yd n M)
    (yr : Fin n → Yr) : Fin n → Xr :=
  fun i ↦ C.relayEncoder i (fun j : Fin i.val ↦ yr ⟨j.val, j.isLt.trans i.isLt⟩)

/-- Pointwise evaluation of `RelayBlockCode.relayTransmit`. -/
@[simp, grind =]
theorem RelayBlockCode.relayTransmit_apply {n M : ℕ} (C : RelayBlockCode Xs Xr Yr Yd n M)
    (yr : Fin n → Yr) (i : Fin n) :
    C.relayTransmit yr i =
      C.relayEncoder i (fun j : Fin i.val ↦ yr ⟨j.val, j.isLt.trans i.isLt⟩) := by rfl

section TrajectoryAndError

variable [Fintype Yr] [Fintype Yd]

/-- Total probability mass of the $n$-step causal relay trajectory distribution equals $1$. -/
theorem sum_prod_causal_relay_eq_one (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    ∀ (n : ℕ) (xs : Fin n → Xs) (f : ∀ i : Fin n, (Fin i.val → Yr) → Xr),
      ∑ z : (Fin n → Yr) × (Fin n → Yd),
        ∏ i : Fin n,
          W (xs i, f i (fun j : Fin i.val ↦ z.1 ⟨j.val, j.isLt.trans i.isLt⟩))
            (z.1 i, z.2 i) = 1
  | 0, _, _ => by
    rw [Fintype.sum_prod_type]
    simp [Finset.univ_unique]
  | n + 1, xs, f => by
    rw [Fintype.sum_prod_type]
    let eYr : Yr × (Fin n → Yr) ≃ (Fin (n + 1) → Yr) :=
      Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Yr)
    let eYd : Yd × (Fin n → Yd) ≃ (Fin (n + 1) → Yd) :=
      Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Yd)
    rw [← eYr.sum_comp, Fintype.sum_prod_type]
    simp_rw [← eYd.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (yLast : Yr) (yr₀ : Fin n → Yr) (dLast : Yd) (yd₀ : Fin n → Yd),
        (∏ i : Fin (n + 1),
          W (xs i, f i (fun j : Fin i.val ↦ (eYr (yLast, yr₀)) ⟨j.val, j.isLt.trans i.isLt⟩))
            (eYr (yLast, yr₀) i, eYd (dLast, yd₀) i)) =
        (∏ i : Fin n,
          W (xs i.castSucc,
              f i.castSucc (fun j : Fin i.val ↦ yr₀ ⟨j.val, j.isLt.trans i.isLt⟩))
            (yr₀ i, yd₀ i)) *
          W (xs (Fin.last n), f (Fin.last n) yr₀) (yLast, dLast) := by
      intro yLast yr₀ dLast yd₀
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hprefix : (fun j : Fin i.castSucc.val ↦
            eYr (yLast, yr₀) ⟨j.val, j.isLt.trans i.castSucc.isLt⟩) =
            fun j : Fin i.val ↦ yr₀ ⟨j.val, j.isLt.trans i.isLt⟩ := by
          funext j
          have hj : (⟨j.val, j.isLt.trans i.castSucc.isLt⟩ : Fin (n + 1)) =
              (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n).castSucc := by rfl
          change Fin.snoc (α := fun _ : Fin (n + 1) ↦ Yr) yr₀ yLast
              ⟨j.val, j.isLt.trans i.castSucc.isLt⟩ = _
          rw [hj, Fin.snoc_castSucc]
        have hyr : eYr (yLast, yr₀) i.castSucc = yr₀ i := by simp [eYr]
        have hyd : eYd (dLast, yd₀) i.castSucc = yd₀ i := by simp [eYd]
        rw [hprefix, hyr, hyd]
      · have hprefix : (fun j : Fin (Fin.last n).val ↦
            eYr (yLast, yr₀) ⟨j.val, j.isLt.trans (Fin.last n).isLt⟩) = yr₀ := by
          funext j
          change eYr (yLast, yr₀) j.castSucc = yr₀ j
          simp [eYr]
        have hyr : eYr (yLast, yr₀) (Fin.last n) = yLast := by simp [eYr]
        have hyd : eYd (dLast, yd₀) (Fin.last n) = dLast := by simp [eYd]
        rw [hprefix, hyr, hyd]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hinner : ∀ yr₀ : Fin n → Yr,
        (∑ yLast : Yr, ∑ dLast : Yd, ∑ yd₀ : Fin n → Yd,
          (∏ i : Fin n,
            W (xs i.castSucc,
                f i.castSucc (fun j : Fin i.val ↦ yr₀ ⟨j.val, j.isLt.trans i.isLt⟩))
              (yr₀ i, yd₀ i)) *
            W (xs (Fin.last n), f (Fin.last n) yr₀) (yLast, dLast)) =
        ∑ yd₀ : Fin n → Yd,
          ∏ i : Fin n,
            W (xs i.castSucc,
                f i.castSucc (fun j : Fin i.val ↦ yr₀ ⟨j.val, j.isLt.trans i.isLt⟩))
              (yr₀ i, yd₀ i) := by
      intro yr₀
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext yLast
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hlast_one : (∑ dLast : Yd, ∑ yLast : Yr,
          W (xs (Fin.last n), f (Fin.last n) yr₀) (yLast, dLast)) = 1 := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        have htsum := (W (xs (Fin.last n), f (Fin.last n) yr₀)).tsum_coe
        rwa [tsum_fintype] at htsum
      refine Finset.sum_congr rfl fun yd₀ _ ↦ ?_
      conv_lhs => arg 2; ext dLast; rw [← Finset.mul_sum]
      rw [← Finset.mul_sum, hlast_one, mul_one]
    simp_rw [hinner]
    simpa [Fintype.sum_prod_type] using
      sum_prod_causal_relay_eq_one W n (fun i ↦ xs i.castSucc) (fun i ↦ f i.castSucc)

/-- Joint probability mass function on $n$-step relay and destination output trajectories
$(y_r^n, y_d^n) \in \mathcal Y_r^n \times \mathcal Y_d^n$ when message `m : Fin M` is transmitted
using relay block code `C` across the memoryless relay channel `W`:
$P(y_r^n, y_d^n \mid M = m) =
\prod_{i=1}^n W(y_{r,i}, y_{d,i} \mid x_{s,i}(m), f_{r,i}(y_r^{i-1}))$. -/
def relayTrajectoryPMF {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) (m : Fin M) :
    PMF ((Fin n → Yr) × (Fin n → Yd)) :=
  PMF.ofFintype
    (fun z ↦ ∏ i : Fin n, W (C.sourceEncoder m i, C.relayTransmit z.1 i) (z.1 i, z.2 i))
    (sum_prod_causal_relay_eq_one W n (C.sourceEncoder m) C.relayEncoder)

/-- Definitional unfolding of `relayTrajectoryPMF`. -/
lemma relayTrajectoryPMF_def {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) (m : Fin M) :
    relayTrajectoryPMF W C m =
      PMF.ofFintype
        (fun z ↦ ∏ i : Fin n, W (C.sourceEncoder m i, C.relayTransmit z.1 i) (z.1 i, z.2 i))
        (sum_prod_causal_relay_eq_one W n (C.sourceEncoder m) C.relayEncoder) := by rfl

/-- Pointwise evaluation of `relayTrajectoryPMF W C m` at a trajectory pair `z = (yr, yd)`. -/
@[simp, grind =]
theorem relayTrajectoryPMF_apply {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) (m : Fin M)
    (z : (Fin n → Yr) × (Fin n → Yd)) :
    relayTrajectoryPMF W C m z =
      ∏ i : Fin n, W (C.sourceEncoder m i, C.relayTransmit z.1 i) (z.1 i, z.2 i) := by rfl

/-- Per-message block decoding error probability $\Pr(\hat{M} \ne m \mid M = m)$ under relay block
code `C` across `W`. -/
def relayCodeWordError {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) (m : Fin M) : ℝ :=
  ∑ z : (Fin n → Yr) × (Fin n → Yd),
    if C.decoder z.2 ≠ some m then (relayTrajectoryPMF W C m z).toReal else 0

/-- Definitional unfolding of `relayCodeWordError`. -/
lemma relayCodeWordError_def {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) (m : Fin M) :
    relayCodeWordError W C m =
      ∑ z : (Fin n → Yr) × (Fin n → Yd),
        if C.decoder z.2 ≠ some m then (relayTrajectoryPMF W C m z).toReal else 0 := by rfl

/-- Per-message relay decoding error probability is nonnegative. -/
theorem relayCodeWordError_nonneg {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) (m : Fin M) :
    0 ≤ relayCodeWordError W C m :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Per-message relay decoding error probability is at most $1$. -/
theorem relayCodeWordError_le_one {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) (m : Fin M) :
    relayCodeWordError W C m ≤ 1 := by
  refine (Finset.sum_le_sum fun z _ ↦ ?_).trans_eq (relayTrajectoryPMF W C m).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Uniform-message average block decoding error probability
$\Pr(\hat{M} \ne M) = \frac{1}{M} \sum_{m=1}^M \Pr(\hat{M} \ne m \mid M = m)$. -/
def relayAvgBlockError {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) : ℝ :=
  (∑ m : Fin M, relayCodeWordError W C m) / (M : ℝ)

/-- Definitional unfolding of `relayAvgBlockError`. -/
lemma relayAvgBlockError_def {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) :
    relayAvgBlockError W C = (∑ m : Fin M, relayCodeWordError W C m) / (M : ℝ) := by rfl

/-- Average block decoding error probability is nonnegative. -/
theorem relayAvgBlockError_nonneg {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) :
    0 ≤ relayAvgBlockError W C := by
  rw [relayAvgBlockError_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ ↦ relayCodeWordError_nonneg W C m)
    (Nat.cast_nonneg M)

/-- Average block decoding error probability is at most $1$. -/
theorem relayAvgBlockError_le_one {n M : ℕ} (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (C : RelayBlockCode Xs Xr Yr Yd n M) :
    relayAvgBlockError W C ≤ 1 := by
  rw [relayAvgBlockError_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hM)]
    calc ∑ m : Fin M, relayCodeWordError W C m
        ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ relayCodeWordError_le_one W C m
      _ = 1 * (M : ℝ) := by simp

/-- A rate $R \ge 0$ (in bits per channel use) is achievable for a discrete memoryless relay
channel `W` if there exists a sequence of $(n, M_n)$ relay block codes with $M_n \ge 1$,
$(\log_2 M_n) / n \ge R$ for all $n \ge 1$, and $\lim_{n \to \infty} \Pr(\hat{M} \ne M) = 0$. -/
@[expose]
def IsAchievableRelayRate (W : DiscreteRelayChannel Xs Xr Yr Yd) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, RelayBlockCode Xs Xr Yr Yd n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
      Filter.Tendsto (fun n ↦ relayAvgBlockError W (C n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableRelayRate`. -/
lemma isAchievableRelayRate_def (W : DiscreteRelayChannel Xs Xr Yr Yd) (R : ℝ) :
    IsAchievableRelayRate W R =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, RelayBlockCode Xs Xr Yr Yd n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
          Filter.Tendsto (fun n ↦ relayAvgBlockError W (C n)) Filter.atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `IsAchievableRelayRate`. -/
@[simp, grind =]
theorem isAchievableRelayRate_iff {W : DiscreteRelayChannel Xs Xr Yr Yd} {R : ℝ} :
    IsAchievableRelayRate W R ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, RelayBlockCode Xs Xr Yr Yd n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ)) ∧
          Filter.Tendsto (fun n ↦ relayAvgBlockError W (C n)) Filter.atTop (nhds 0) := by rfl

/-- Zero rate $R = 0$ is achievable on any discrete memoryless relay channel with nonempty input
alphabets via trivial single-message codes ($M_n = 1$). -/
theorem isAchievableRelayRate_zero [Nonempty Xs] [Nonempty Xr]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    IsAchievableRelayRate W 0 := by
  obtain ⟨xs₀⟩ := ‹Nonempty Xs›
  obtain ⟨xr₀⟩ := ‹Nonempty Xr›
  let C : ∀ n, RelayBlockCode Xs Xr Yr Yd n 1 := fun n ↦
    { sourceEncoder := fun _ _ ↦ xs₀
      relayEncoder := fun _ _ ↦ xr₀
      decoder := fun _ ↦ some 0 }
  refine ⟨le_rfl, fun _ ↦ 1, C, fun n _ ↦ ⟨le_rfl, by simp⟩, ?_⟩
  have herr0 : ∀ n, relayAvgBlockError W (C n) = 0 := fun n ↦ by
    rw [relayAvgBlockError_def, Finset.sum_eq_zero fun m _ ↦ ?_, zero_div]
    rw [relayCodeWordError_def, Finset.sum_eq_zero fun z _ ↦ ?_]
    simp [C, Subsingleton.elim m 0]
  simp_rw [herr0]
  exact tendsto_const_nhds

/-- Operational capacity $C(W) = \sup \{R \in \mathbb{R} \mid R \text{ is achievable for } W\}$
of a discrete memoryless relay channel. -/
def relayCapacity (W : DiscreteRelayChannel Xs Xr Yr Yd) : ℝ :=
  sSup {R : ℝ | IsAchievableRelayRate W R}

/-- Definitional unfolding of `relayCapacity`. -/
lemma relayCapacity_def (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    relayCapacity W = sSup {R : ℝ | IsAchievableRelayRate W R} := by rfl

end TrajectoryAndError

end RelayChannelOperational

end Papers.arxiv_2609_18727

end
