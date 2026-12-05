module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.GeometricLPP
public import Papers.arxiv_2604_13588.Scaling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Global-State-Information Achievability via FIFO Tandem Queues and Geometric LPP

This module formalizes the FIFO queue relay policy with global state information (GSI), its exact
deterministic simulation and coupling to shifted-geometric directed last-passage percolation (LPP),
and the resulting GSI information-velocity achievability bounds across constant, sub-linear
polynomial, and linear message-length scaling regimes.

## Main declarations

- `Papers.«arxiv-2604.13588».nextHopDep`, `Papers.«arxiv-2604.13588».hopDepCount`,
  `Papers.«arxiv-2604.13588».hopArrCount`, `Papers.«arxiv-2604.13588».gsiControlPolicy`,
  `Papers.«arxiv-2604.13588».gsiDecode_gsiControlPolicy_eq_of_hopDepCount_eq`: strictly causal FIFO
  queue relay policy with GSI and exact deterministic decoding guarantee.
- `Papers.«arxiv-2604.13588».waitBeforeTrue`, `Papers.«arxiv-2604.13588».fifoDepartureTime`,
  `Papers.«arxiv-2604.13588».fifoDepartureTime_eq_directedLastPassageTime`,
  `Papers.«arxiv-2604.13588».literal_eq19_sum_gt_lpp`: FIFO departure-time recurrence, exact
  identification with `directedLastPassageTime`, and verification that the printed `+` inside
  `\max\{D_{j-1,i} + D_{j,i-1}\}` strictly exceeds `directedLastPassageTime W 2 2`.
- `Papers.«arxiv-2604.13588».splitFirstTrue`,
  `Papers.«arxiv-2604.13588».measurePreserving_splitFirstTrue`,
  `Papers.«arxiv-2604.13588».gridServiceWaits`,
  `Papers.«arxiv-2604.13588».hasLaw_gridServiceWaits`,
  `Papers.«arxiv-2604.13588».gsiErrorProb_gsiControlPolicy_le`: exact i.i.d. shifted-geometric
  service-time coupling and LPP tail error-probability upper bound.
- `Papers.«arxiv-2604.13588».gsiLPPShape`,
  `Papers.«arxiv-2604.13588».le_infoVelocity_gsi_hom_poly`,
  `Papers.«arxiv-2604.13588».le_infoVelocity_gsi_hom_const`,
  `Papers.«arxiv-2604.13588».le_infoVelocity_gsi_hom_linear`: GSI information-velocity
  achievability lower bounds across `0 ≤ ε < 1`.

## Source correspondence

Corresponds to `arXiv_v1/sec_achievability.tex` (lines 168–198,
`\label{sec: achieve_with_gsi}`) and
`arXiv_v1/app_achieve_w_GSI.tex` (`\label{app:achieve_w_GSI}`) in
`arXiv:2604.13588v1`.

## Formalization notes

In `arXiv:2604.13588v1` Appendix D (`app_achieve_w_GSI.tex`, line 19), the FIFO departure
recurrence is printed with `+` instead of `,` inside `\max\{D_{j-1,i} + D_{j,i-1}\}`. We prove the
true recurrence and record `literal_eq19_sum_gt_lpp`.
-/

public section

namespace Papers.arxiv_2604_13588

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Deterministic FIFO Queue Evolution and `gsiControlPolicy` -/

/-- Single-hop FIFO cumulative departure count given predecessor arrival count `prev` and link
non-erasure indicator `si`, starting at `0` at time `0`. -/
def nextHopDep (prev : ℕ → ℕ) (si : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => nextHopDep prev si n + if nextHopDep prev si n < prev n ∧ si n then 1 else 0

/-- Unfolding equation for `nextHopDep`. -/
theorem nextHopDep_def (prev : ℕ → ℕ) (si : ℕ → Bool) (n : ℕ) :
    nextHopDep prev si n =
      Nat.rec 0 (fun r acc ↦ acc + if acc < prev r ∧ si r then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nextHopDep, ih]

@[simp]
theorem nextHopDep_zero (prev : ℕ → ℕ) (si : ℕ → Bool) : nextHopDep prev si 0 = 0 := by rfl

@[simp]
theorem nextHopDep_succ (prev : ℕ → ℕ) (si : ℕ → Bool) (n : ℕ) :
    nextHopDep prev si (n + 1) =
      nextHopDep prev si n + if nextHopDep prev si n < prev n ∧ si n then 1 else 0 := by rfl

/-- Cumulative number of bits among `{0, ..., m - 1}` that have departed hop `i` prior to time
`n` under link non-erasure indicator array `s : ℕ → ℕ → Bool`. -/
def hopDepCount (m : ℕ) (s : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, n => nextHopDep (fun _ ↦ m) (s 0) n
  | i + 1, n => nextHopDep (hopDepCount m s i) (s (i + 1)) n

/-- Cumulative number of bits among `{0, ..., m - 1}` available at hop `i` prior to time `n`. -/
def hopArrCount (m : ℕ) (s : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => m
  | i + 1, n => hopDepCount m s i n

@[simp]
theorem hopDepCount_zero_right (m : ℕ) (s : ℕ → ℕ → Bool) (i : ℕ) :
    hopDepCount m s i 0 = 0 := by cases i <;> simp [hopDepCount]

@[simp]
theorem hopArrCount_zero (m : ℕ) (s : ℕ → ℕ → Bool) (n : ℕ) :
    hopArrCount m s 0 n = m := by rfl

@[simp]
theorem hopArrCount_succ (m : ℕ) (s : ℕ → ℕ → Bool) (i n : ℕ) :
    hopArrCount m s (i + 1) n = hopDepCount m s i n := by rfl

/-- Unified single-step recurrence for `hopDepCount`. -/
theorem hopDepCount_step (m : ℕ) (s : ℕ → ℕ → Bool) (i n : ℕ) :
    hopDepCount m s i (n + 1) =
      hopDepCount m s i n +
        if hopDepCount m s i n < hopArrCount m s i n ∧ s i n then 1 else 0 := by
  cases i <;> rfl

private theorem nextHopDep_mono (prev : ℕ → ℕ) (si : ℕ → Bool) :
    Monotone (nextHopDep prev si) :=
  monotone_nat_of_le_succ fun n ↦ by rw [nextHopDep_succ]; exact Nat.le_add_right _ _

/-- Monotonicity of `hopDepCount m s i` in time `n`. -/
theorem hopDepCount_mono_time (m : ℕ) (s : ℕ → ℕ → Bool) (i : ℕ) :
    Monotone (hopDepCount m s i) := by cases i <;> exact nextHopDep_mono _ _

private theorem nextHopDep_le_prev {prev : ℕ → ℕ} (hprev : Monotone prev) (si : ℕ → Bool)
    (n : ℕ) : nextHopDep prev si n ≤ prev n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rw [nextHopDep_succ]
      have hstep : nextHopDep prev si n +
          (if nextHopDep prev si n < prev n ∧ si n then 1 else 0) ≤ prev n := by
        split_ifs <;> omega
      exact hstep.trans (hprev (Nat.le_succ n))

/-- Departures from hop `i` never exceed arrivals at hop `i`. -/
theorem hopDepCount_le_hopArrCount (m : ℕ) (s : ℕ → ℕ → Bool) (i n : ℕ) :
    hopDepCount m s i n ≤ hopArrCount m s i n := by
  cases i with
  | zero => exact nextHopDep_le_prev (fun _ _ _ ↦ le_rfl) (s 0) n
  | succ i => exact nextHopDep_le_prev (hopDepCount_mono_time m s i) (s (i + 1)) n

/-- Departures from any hop never exceed `m`. -/
theorem hopDepCount_le_msg (m : ℕ) (s : ℕ → ℕ → Bool) : ∀ i n : ℕ, hopDepCount m s i n ≤ m
  | 0, n => hopDepCount_le_hopArrCount m s 0 n
  | i + 1, n => (hopDepCount_le_hopArrCount m s (i + 1) n).trans (hopDepCount_le_msg m s i n)

private theorem hopArrCount_le_msg (m : ℕ) (s : ℕ → ℕ → Bool) :
    ∀ i n : ℕ, hopArrCount m s i n ≤ m
  | 0, _ => le_rfl
  | i + 1, n => hopDepCount_le_msg m s i n

private theorem hopDepCount_congr {m : ℕ} {s₁ s₂ : ℕ → ℕ → Bool} :
    ∀ (i n : ℕ), (∀ i' ≤ i, ∀ r < n, s₁ i' r = s₂ i' r) →
      hopDepCount m s₁ i n = hopDepCount m s₂ i n
  | _, 0, _ => by simp
  | 0, n + 1, h => by
      have hp := hopDepCount_congr (m := m) 0 n
        fun i' hi' r hr ↦ h i' hi' r (Nat.lt_succ_of_lt hr)
      simp only [hopDepCount, nextHopDep_succ] at hp ⊢
      rw [hp, h 0 le_rfl n (Nat.lt_succ_self n)]
  | i + 1, n + 1, h => by
      have hp := hopDepCount_congr (m := m) (i + 1) n fun i' hi' r hr ↦
        h i' hi' r (Nat.lt_succ_of_lt hr)
      have ha := hopDepCount_congr (m := m) i n fun i' hi' r hr ↦
        h i' (Nat.le_succ_of_le hi') r (Nat.lt_succ_of_lt hr)
      simp only [hopDepCount, nextHopDep_succ] at hp ha ⊢
      rw [hp, ha, h (i + 1) le_rfl n (Nat.lt_succ_self n)]

/-- Scans `0 .. n - 1` for the step where `dep` increments from `target` to `target + 1`,
recovering the bit carried by `rx` at that time. -/
def nthReceivedBit (target : ℕ) (rx : ℕ → BECOutput) (dep : ℕ → ℕ) : ℕ → Bool
  | 0 => false
  | r + 1 =>
      if dep r = target ∧ dep (r + 1) = target + 1 then (rx r).getD false
      else nthReceivedBit target rx dep r

private theorem nthReceivedBit_congr (target : ℕ) {rx₁ rx₂ : ℕ → BECOutput}
    {dep₁ dep₂ : ℕ → ℕ} :
    ∀ n : ℕ, (∀ r < n, rx₁ r = rx₂ r) → (∀ r ≤ n, dep₁ r = dep₂ r) →
      nthReceivedBit target rx₁ dep₁ n = nthReceivedBit target rx₂ dep₂ n
  | 0, _, _ => rfl
  | r + 1, hrx, hdep => by
      simp only [nthReceivedBit, hdep r (Nat.le_succ r), hdep (r + 1) le_rfl,
        hrx r (Nat.lt_succ_self r)]
      congr 1
      exact nthReceivedBit_congr target r
        (fun u hu ↦ hrx u (Nat.lt_succ_of_lt hu)) (fun u hu ↦ hdep u (Nat.le_succ_of_le hu))

private theorem nthReceivedBit_eq_of_step {rx : ℕ → BECOutput} {dep : ℕ → ℕ} {f : ℕ → Bool}
    (hdep0 : dep 0 = 0) (hstep : ∀ r, dep (r + 1) = dep r ∨ dep (r + 1) = dep r + 1) :
    ∀ {n target : ℕ},
      (∀ r < n, dep (r + 1) = dep r + 1 → rx r = some (f (dep r))) →
      target < dep n → nthReceivedBit target rx dep n = f target
  | 0, _, _, hlt => by omega
  | r + 1, target, hrx, hlt => by
      rw [nthReceivedBit]
      split_ifs with hmatch
      · have hrxr := hrx r (Nat.lt_succ_self r) (by omega)
        simp [hrxr, hmatch.1]
      · have hle : dep (r + 1) ≤ dep r + 1 := by rcases hstep r with h | h <;> omega
        exact nthReceivedBit_eq_of_step hdep0 hstep
          (fun u hu hinc ↦ hrx u (Nat.lt_succ_of_lt hu) hinc) (by omega)

/-- Zero-padded extension of a finite `(k, n)` link-state array to `ℕ → ℕ → Bool`. -/
def extLinkPrefix (k n : ℕ) (s : Fin k × Fin n → Bool) (i r : ℕ) : Bool :=
  if hi : i < k then if hr : r < n then s (⟨i, hi⟩, ⟨r, hr⟩) else false else false

@[simp]
theorem extLinkPrefix_of_lt {k n : ℕ} (s : Fin k × Fin n → Bool) {i r : ℕ}
    (hi : i < k) (hr : r < n) : extLinkPrefix k n s i r = s (⟨i, hi⟩, ⟨r, hr⟩) := by
  simp [extLinkPrefix, hi, hr]

/-- Strictly causal GSI FIFO queue relay policy (`\label{sec: achieve_with_gsi}`). At time `n`,
every node reconstructs the network queue occupancy from causal link states `s` up to `n - 1` and
transmits the oldest unacknowledged message bit in its FIFO queue (or `false` if empty). -/
def gsiControlPolicy (m k t : ℕ) : GSIRelayPolicy m k t where
  srcTx n msg s :=
    let d := hopDepCount m (extLinkPrefix k n.1 s) 0 n.1
    if hd : d < m then bitOfMsg msg ⟨d, hd⟩ else false
  relayTx idx n rx s :=
    let s' := extLinkPrefix k n.1 s
    let d := hopDepCount m s' (idx.1 + 1) n.1
    if d < hopDepCount m s' idx.1 n.1 then
      nthReceivedBit d (fun r ↦ if hr : r < n.1 then rx ⟨r, hr⟩ else none)
        (hopDepCount m s' idx.1) n.1
    else false
  decode rx s :=
    let s' := extLinkPrefix k t s
    msgOfBits fun j : Fin m ↦
      nthReceivedBit j.1 (fun r ↦ if hr : r < t then rx ⟨r, hr⟩ else none)
        (hopDepCount m s' (k - 1)) t

/-- Unfolding equation for `gsiControlPolicy`. -/
theorem gsiControlPolicy_def (m k t : ℕ) :
    gsiControlPolicy m k t =
      { srcTx := fun n msg s ↦
          let d := hopDepCount m (extLinkPrefix k n.1 s) 0 n.1
          if hd : d < m then bitOfMsg msg ⟨d, hd⟩ else false
        relayTx := fun idx n rx s ↦
          let s' := extLinkPrefix k n.1 s
          let d := hopDepCount m s' (idx.1 + 1) n.1
          if d < hopDepCount m s' idx.1 n.1 then
            nthReceivedBit d (fun r ↦ if hr : r < n.1 then rx ⟨r, hr⟩ else none)
              (hopDepCount m s' idx.1) n.1
          else false
        decode := fun rx s ↦
          let s' := extLinkPrefix k t s
          msgOfBits fun j : Fin m ↦
            nthReceivedBit j.1 (fun r ↦ if hr : r < t then rx ⟨r, hr⟩ else none)
              (hopDepCount m s' (k - 1)) t } := by rfl

private theorem gsiControlPolicy_srcTx (m k t : ℕ) (n : Fin t) (msg : Fin (2 ^ m))
    (s : Fin k × Fin n.1 → Bool) :
    (gsiControlPolicy m k t).srcTx n msg s =
      let d := hopDepCount m (extLinkPrefix k n.1 s) 0 n.1
      if hd : d < m then bitOfMsg msg ⟨d, hd⟩ else false := rfl

private theorem gsiControlPolicy_relayTx (m k t : ℕ) (idx : Fin k) (n : Fin t)
    (rx : Fin n.1 → BECOutput) (s : Fin k × Fin n.1 → Bool) :
    (gsiControlPolicy m k t).relayTx idx n rx s =
      let s' := extLinkPrefix k n.1 s
      let d := hopDepCount m s' (idx.1 + 1) n.1
      if d < hopDepCount m s' idx.1 n.1 then
        nthReceivedBit d (fun r ↦ if hr : r < n.1 then rx ⟨r, hr⟩ else none)
          (hopDepCount m s' idx.1) n.1
      else false := rfl

private theorem gsiControlPolicy_decode (m k t : ℕ) (rx : Fin t → BECOutput)
    (s : Fin k × Fin t → Bool) :
    (gsiControlPolicy m k t).decode rx s =
      let s' := extLinkPrefix k t s
      msgOfBits fun j : Fin m ↦
        nthReceivedBit j.1 (fun r ↦ if hr : r < t then rx ⟨r, hr⟩ else none)
          (hopDepCount m s' (k - 1)) t := rfl

private theorem gsiTx_gsiControlPolicy_eq_of_lt {m k t : ℕ} (msg : Fin (2 ^ m))
    (s : Fin k × Fin t → Bool) :
    ∀ (i : ℕ) (hi : i < k) (n : Fin t)
      (hlt : hopDepCount m (extLinkPrefix k t s) i n.1 <
        hopArrCount m (extLinkPrefix k t s) i n.1),
      gsiTx (gsiControlPolicy m k t) (msg, s) ⟨i, hi⟩ n =
        bitOfMsg msg ⟨hopDepCount m (extLinkPrefix k t s) i n.1,
          lt_of_lt_of_le hlt (hopArrCount_le_msg m _ i n.1)⟩
  | 0, hi, n, hlt => by
      rw [gsiTx_zero, gsiControlPolicy_srcTx]
      have hcongr : hopDepCount m
          (extLinkPrefix k n.1 fun p ↦ s (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩)) 0 n.1 =
          hopDepCount m (extLinkPrefix k t s) 0 n.1 :=
        hopDepCount_congr (m := m) 0 n.1 fun i' hi' r hr ↦ by
          have hi'k : i' < k := by omega
          simp [extLinkPrefix_of_lt, hi'k, hr, Nat.lt_trans hr n.2]
      have hlt_m : hopDepCount m (extLinkPrefix k t s) 0 n.1 < m := by simpa using hlt
      simp only [hcongr, hlt_m, ↓reduceDIte]
  | i + 1, hi, n, hlt => by
      have prevHi : i < k := Nat.lt_of_succ_lt hi
      rw [gsiTx_succ, gsiControlPolicy_relayTx]
      let sFull := extLinkPrefix k t s
      let s' := extLinkPrefix k n.1 fun p ↦ s (p.1, ⟨p.2.1, Nat.lt_trans p.2.2 n.2⟩)
      have hdep_eq : ∀ j ≤ i + 1, ∀ r ≤ n.1, hopDepCount m s' j r = hopDepCount m sFull j r :=
        fun j hj r hr ↦ hopDepCount_congr (m := m) j r fun i' hi' u hu ↦ by
          have hi'k : i' < k := by omega
          have hun : u < n.1 := Nat.lt_of_lt_of_le hu hr
          simp [s', sFull, extLinkPrefix_of_lt, hi'k, hun, Nat.lt_trans hun n.2]
      have hd_eq : hopDepCount m s' (i + 1) n.1 = hopDepCount m sFull (i + 1) n.1 :=
        hdep_eq (i + 1) le_rfl n.1 le_rfl
      have harr_eq : hopDepCount m s' i n.1 = hopDepCount m sFull i n.1 :=
        hdep_eq i (Nat.le_succ i) n.1 le_rfl
      have hlt' : hopDepCount m sFull (i + 1) n.1 < hopDepCount m sFull i n.1 := by
        simpa [sFull] using hlt
      have hcond : hopDepCount m s' (i + 1) n.1 < hopDepCount m s' i n.1 := by
        rw [hd_eq, harr_eq]; exact hlt'
      dsimp only
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcond).elim), hd_eq]
      rw [nthReceivedBit_congr (hopDepCount m sFull (i + 1) n.1)
        (rx₂ := fun r ↦ if hr : r < n.1 then
          gsiRx (gsiControlPolicy m k t) (msg, s) ⟨i, prevHi⟩ ⟨r, hr.trans n.2⟩ else none)
        (dep₂ := hopDepCount m sFull i) n.1 (fun _ _ ↦ rfl)
        (fun r hr ↦ hdep_eq i (Nat.le_succ i) r hr)]
      let f : ℕ → Bool := fun u ↦ if hu : u < m then bitOfMsg msg ⟨u, hu⟩ else false
      have hbit := nthReceivedBit_eq_of_step
        (rx := fun r ↦ if hr : r < n.1 then
          gsiRx (gsiControlPolicy m k t) (msg, s) ⟨i, prevHi⟩ ⟨r, hr.trans n.2⟩ else none)
        (dep := hopDepCount m sFull i) (f := f) (hopDepCount_zero_right m sFull i)
        (fun r ↦ by rw [hopDepCount_step]; split_ifs <;> simp)
        (n := n.1) (target := hopDepCount m sFull (i + 1) n.1)
        (fun r hr hinc ↦ by
          have hstep := hopDepCount_step m sFull i r
          have hact : hopDepCount m sFull i r < hopArrCount m sFull i r ∧ sFull i r = true := by
            by_contra hnot
            rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero] at hstep; omega
          have hs_true : s (⟨i, prevHi⟩, ⟨r, Nat.lt_trans hr n.2⟩) = true := by
            simpa [sFull, extLinkPrefix_of_lt, prevHi, Nat.lt_trans hr n.2] using hact.2
          have htx := gsiTx_gsiControlPolicy_eq_of_lt msg s i prevHi ⟨r, Nat.lt_trans hr n.2⟩
            hact.1
          have hlt_m : hopDepCount m sFull i r < m :=
            lt_of_lt_of_le hact.1 (hopArrCount_le_msg m sFull i r)
          simp only [hr, ↓reduceDIte, gsiRx_def, hs_true, ↓reduceIte, f, hlt_m, htx, sFull])
        hlt'
      have hd_lt_m : hopDepCount m sFull (i + 1) n.1 < m :=
        lt_of_lt_of_le hlt' (hopDepCount_le_msg m sFull i n.1)
      simpa [f, hd_lt_m] using hbit

/-- Exact deterministic FIFO simulation theorem: whenever all `m` message bits depart hop
`k - 1` by time `t`, `gsiControlPolicy` decodes `msg` without error. -/
theorem gsiDecode_gsiControlPolicy_eq_of_hopDepCount_eq {m k t : ℕ} (hk : 0 < k)
    (msg : Fin (2 ^ m)) (s : Fin k × Fin t → Bool)
    (hdone : hopDepCount m (extLinkPrefix k t s) (k - 1) t = m) :
    gsiDecode (gsiControlPolicy m k t) hk (msg, s) = msg := by
  rw [gsiDecode_def, gsiControlPolicy_decode]; dsimp only
  let f : ℕ → Bool := fun u ↦ if hu : u < m then bitOfMsg msg ⟨u, hu⟩ else false
  have hbits : (fun j : Fin m ↦ nthReceivedBit j.1
      (fun r ↦ if hr : r < t then
        gsiRx (gsiControlPolicy m k t) (msg, s) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨r, hr⟩
      else none)
      (hopDepCount m (extLinkPrefix k t s) (k - 1)) t) = bitOfMsg msg := by
    ext j
    have hbit := nthReceivedBit_eq_of_step
      (rx := fun r ↦ if hr : r < t then
        gsiRx (gsiControlPolicy m k t) (msg, s) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨r, hr⟩
      else none)
      (dep := hopDepCount m (extLinkPrefix k t s) (k - 1)) (f := f)
      (hopDepCount_zero_right m (extLinkPrefix k t s) (k - 1))
      (fun r ↦ by rw [hopDepCount_step]; split_ifs <;> simp)
      (n := t) (target := j.1)
      (fun r hr hinc ↦ by
        have hk1 : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
        have hstep := hopDepCount_step m (extLinkPrefix k t s) (k - 1) r
        have hact : hopDepCount m (extLinkPrefix k t s) (k - 1) r <
            hopArrCount m (extLinkPrefix k t s) (k - 1) r ∧
            extLinkPrefix k t s (k - 1) r = true := by
          by_contra hnot
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero] at hstep; omega
        have hs_true : s (⟨k - 1, hk1⟩, ⟨r, hr⟩) = true := by
          simpa [extLinkPrefix_of_lt, hk1, hr] using hact.2
        have htx := gsiTx_gsiControlPolicy_eq_of_lt msg s (k - 1) hk1 ⟨r, hr⟩ hact.1
        have hlt_m : hopDepCount m (extLinkPrefix k t s) (k - 1) r < m :=
          lt_of_lt_of_le hact.1 (hopArrCount_le_msg m _ (k - 1) r)
        simp only [hr, ↓reduceDIte, gsiRx_def, hs_true, ↓reduceIte, f, hlt_m, htx])
      (by rw [hdone]; exact j.2)
    simpa [f, j.2] using hbit
  rw [hbits, msgOfBits_bitOfMsg]

/-! ### First-True Waiting Times, FIFO LPP Recurrence, and eq. (19) Typo Check -/

/-- Number of leading `false` values before the first `true` in `ω : ℕ → Bool` (`0` if none). -/
noncomputable def waitBeforeTrue (ω : ℕ → Bool) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ω n = true then Nat.find h else 0

/-- Left shift of `ω : ℕ → Bool` by `a` steps. -/
def shiftBoolSeq (a : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun r ↦ ω (a + r)

private theorem waitBeforeTrue_of_exists {ω : ℕ → Bool} (h : ∃ n : ℕ, ω n = true) :
    waitBeforeTrue ω = Nat.find h := by
  classical
  change (if h' : ∃ n : ℕ, ω n = true then Nat.find h' else 0) = Nat.find h; simp [h]

private theorem waitBeforeTrue_of_not_exists {ω : ℕ → Bool} (h : ¬ ∃ n : ℕ, ω n = true) :
    waitBeforeTrue ω = 0 := by
  classical
  change (if h' : ∃ n : ℕ, ω n = true then Nat.find h' else 0) = 0; simp [h]

@[simp]
theorem shiftBoolSeq_apply (a : ℕ) (ω : ℕ → Bool) (r : ℕ) :
    shiftBoolSeq a ω r = ω (a + r) := by rfl

@[simp]
theorem shiftBoolSeq_shiftBoolSeq (a b : ℕ) (ω : ℕ → Bool) :
    shiftBoolSeq b (shiftBoolSeq a ω) = shiftBoolSeq (a + b) ω := by ext r; simp [add_assoc]

private theorem waitBeforeTrue_lt_spec {ω : ℕ → Bool} (h : ∃ n : ℕ, ω n = true) {u : ℕ}
    (hu : u < waitBeforeTrue ω) : ω u = false := by
  rw [waitBeforeTrue_of_exists h] at hu; exact Bool.eq_false_iff.mpr (Nat.find_min h hu)

private theorem waitBeforeTrue_spec {ω : ℕ → Bool} (h : ∃ n : ℕ, ω n = true) :
    ω (waitBeforeTrue ω) = true := by rw [waitBeforeTrue_of_exists h]; exact Nat.find_spec h

/-- Exact 1-indexed FIFO tandem departure time `D_{j-1, i-1}` (with `0` boundary for `j = 0` or
`i = 0`) associated with link non-erasure array `s : ℕ → ℕ → Bool`. -/
noncomputable def fifoDepartureTime (s : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | j + 1, i + 1 =>
      let start := max (fifoDepartureTime s j (i + 1)) (fifoDepartureTime s (j + 1) i)
      start + waitBeforeTrue (shiftBoolSeq start (s i)) + 1

@[simp]
theorem fifoDepartureTime_zero_left (s : ℕ → ℕ → Bool) (i : ℕ) :
    fifoDepartureTime s 0 i = 0 := by cases i <;> simp [fifoDepartureTime]

@[simp]
theorem fifoDepartureTime_zero_right (s : ℕ → ℕ → Bool) (j : ℕ) :
    fifoDepartureTime s j 0 = 0 := by cases j <;> simp [fifoDepartureTime]

theorem fifoDepartureTime_succ_succ (s : ℕ → ℕ → Bool) (j i : ℕ) :
    fifoDepartureTime s (j + 1) (i + 1) =
      max (fifoDepartureTime s j (i + 1)) (fifoDepartureTime s (j + 1) i) +
        waitBeforeTrue
          (shiftBoolSeq (max (fifoDepartureTime s j (i + 1)) (fifoDepartureTime s (j + 1) i))
            (s i)) + 1 := by simp [fifoDepartureTime]

/-- Verification that replacing `max` by `+` in the FIFO departure-time recurrence strictly exceeds
`directedLastPassageTime W 2 2` at `(2, 2)` whenever all service times satisfy `1 ≤ W j i`. -/
theorem literal_eq19_sum_gt_lpp {W : ℕ → ℕ → ℝ}
    (hW : ∀ j i : ℕ, 1 ≤ j → 1 ≤ i → 1 ≤ W j i) :
    directedLastPassageTime W 2 2 <
      directedLastPassageTime W 1 2 + directedLastPassageTime W 2 1 + W 2 2 := by
  rw [directedLastPassageTime_succ_succ, directedLastPassageTime_one_succ,
    directedLastPassageTime_succ_one, directedLastPassageTime_one_one]
  have h11 := hW 1 1 le_rfl le_rfl
  have h12 := hW 1 2 le_rfl (by omega)
  have h21 := hW 2 1 (by omega) le_rfl
  rcases le_total (W 1 1 + W 1 2) (W 1 1 + W 2 1) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private theorem singleHop_le_iff_departure (m : ℕ) (arr : ℕ → ℕ) (si : ℕ → Bool)
    (aTime : ℕ → ℕ) (hinf : ∀ r : ℕ, ∃ n ≥ r, si n = true)
    (harr : ∀ j, 1 ≤ j → j ≤ m → ∀ n, j ≤ arr n ↔ aTime j ≤ n) :
    ∀ (dTime : ℕ → ℕ) (_hd0 : dTime 0 = 0)
      (_hstep : ∀ j, dTime (j + 1) =
        max (dTime j) (aTime (j + 1)) +
          waitBeforeTrue (shiftBoolSeq (max (dTime j) (aTime (j + 1))) si) + 1),
      ∀ j ≤ m, ∀ n : ℕ, j ≤ nextHopDep arr si n ↔ dTime j ≤ n := by
  intro dTime hd0 hstep j hjm n
  induction j generalizing n with
  | zero => simp [hd0]
  | succ j ih =>
      let start := max (dTime j) (aTime (j + 1))
      let w := waitBeforeTrue (shiftBoolSeq start si)
      have hD : dTime (j + 1) = start + w + 1 := hstep j
      have hex : ∃ r, shiftBoolSeq start si r = true := by
        obtain ⟨r, hr, hsr⟩ := hinf start
        exact ⟨r - start, by simpa [Nat.add_sub_of_le hr] using hsr⟩
      have hc_le : ∀ t ≤ start, nextHopDep arr si t ≤ j := by
        intro t ht
        induction t with
        | zero => simp
        | succ t iht =>
            have hle_t := iht (Nat.le_of_succ_le ht)
            rcases lt_max_iff.mp (by omega : t < max (dTime j) (aTime (j + 1))) with ht1 | ht2
            · have hnot : ¬ j ≤ nextHopDep arr si t := by
                rw [ih (Nat.le_of_succ_le hjm) t]; omega
              rw [nextHopDep_succ]; split_ifs <;> omega
            · have hnot : ¬ j + 1 ≤ arr t := by rw [harr (j + 1) (by omega) hjm t]; omega
              rw [nextHopDep_succ]; split_ifs <;> omega
      have hc_start : nextHopDep arr si start = j :=
        le_antisymm (hc_le start le_rfl)
          ((ih (Nat.le_of_succ_le hjm) start).mpr (le_max_left _ _))
      have hc_wait : ∀ u ≤ w, nextHopDep arr si (start + u) = j := by
        intro u hu
        induction u with
        | zero => simpa using hc_start
        | succ u ihu =>
            have hfalse : si (start + u) = false := by simpa using waitBeforeTrue_lt_spec hex hu
            have hst := nextHopDep_succ arr si (start + u)
            rw [ihu (Nat.le_of_succ_le hu), hfalse] at hst; simpa [Nat.add_assoc] using hst
      have hc_hit : nextHopDep arr si (start + w + 1) = j + 1 := by
        have hw := hc_wait w le_rfl
        have htrue : si (start + w) = true := by simpa using waitBeforeTrue_spec hex
        have harr_ge : j + 1 ≤ arr (start + w) :=
          (harr (j + 1) (by omega) hjm (start + w)).mpr
            ((le_max_right (dTime j) (aTime (j + 1))).trans (Nat.le_add_right _ _))
        have hst := nextHopDep_succ arr si (start + w)
        rw [hw, htrue] at hst; simpa [show j < arr (start + w) by omega] using hst
      rw [hD]; constructor
      · intro hge; by_contra hlt; push Not at hlt
        by_cases hn_le : n ≤ start
        · have := hc_le n hn_le; omega
        · have := hc_wait (n - start) (by omega)
          rw [Nat.add_sub_of_le (by omega)] at this; omega
      · intro hle; exact hc_hit ▸ nextHopDep_mono arr si hle

private theorem fifoDepartureTime_le_iff_le_hopDepCount (m : ℕ) {s : ℕ → ℕ → Bool}
    (hinf : ∀ i r : ℕ, ∃ n ≥ r, s i n = true) :
    ∀ i j : ℕ, j ≤ m → ∀ n : ℕ,
      j ≤ hopDepCount m s i n ↔ fifoDepartureTime s j (i + 1) ≤ n
  | 0 => singleHop_le_iff_departure m (fun _ ↦ m) (s 0) (fun j ↦ fifoDepartureTime s j 0)
      (hinf 0) (fun j _ hjm n ↦ by simp [hjm])
      (fun j ↦ fifoDepartureTime s j 1) (fifoDepartureTime_zero_left s 1)
      (fun j ↦ fifoDepartureTime_succ_succ s j 0)
  | i + 1 => singleHop_le_iff_departure m (hopDepCount m s i) (s (i + 1))
      (fun j ↦ fifoDepartureTime s j (i + 1)) (hinf (i + 1))
      (fun j _ hjm n ↦ fifoDepartureTime_le_iff_le_hopDepCount m hinf i j hjm n)
      (fun j ↦ fifoDepartureTime s j (i + 2)) (fifoDepartureTime_zero_left s (i + 2))
      (fun j ↦ fifoDepartureTime_succ_succ s j (i + 1))

/-! ### Service-Time Extraction and `splitFirstTrue` Measure-Preservation -/

/-- Splits `ω : ℕ → Bool` into `(waitBeforeTrue ω, shiftBoolSeq (waitBeforeTrue ω + 1) ω)`. -/
noncomputable def splitFirstTrue (ω : ℕ → Bool) : ℕ × (ℕ → Bool) :=
  (waitBeforeTrue ω, shiftBoolSeq (waitBeforeTrue ω + 1) ω)

/-- Unfolding equation for `splitFirstTrue`. -/
theorem splitFirstTrue_def (ω : ℕ → Bool) :
    splitFirstTrue ω = (waitBeforeTrue ω, shiftBoolSeq (waitBeforeTrue ω + 1) ω) := by rfl

private theorem measurable_shiftBoolSeq (a : ℕ) : Measurable (shiftBoolSeq a) :=
  Measurable.of_eval fun r ↦ measurable_pi_apply (a + r)

private theorem measurable_waitBeforeTrue : Measurable waitBeforeTrue := by
  classical
  refine measurable_to_countable' fun v ↦ ?_
  rcases v with _ | v
  · have hset : waitBeforeTrue ⁻¹' {0} =
        {ω : ℕ → Bool | ω 0 = true} ∪ ⋂ n : ℕ, {ω : ℕ → Bool | ω n = false} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_ofPred_eq]
      by_cases hex : ∃ n, ω n = true
      · rw [waitBeforeTrue_of_exists hex, Nat.find_eq_zero]
        refine ⟨fun h ↦ Or.inl h, ?_⟩
        rintro (h0 | hall)
        · exact h0
        · obtain ⟨n, hn⟩ := hex; simp [hall n] at hn
      · rw [waitBeforeTrue_of_not_exists hex]
        exact ⟨fun _ ↦ Or.inr fun n ↦ Bool.eq_false_iff.mpr fun h ↦ hex ⟨n, h⟩, fun _ ↦ rfl⟩
    rw [hset]
    exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).union
      (MeasurableSet.iInter fun n ↦ measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
  · have hset : waitBeforeTrue ⁻¹' {v + 1} =
        (⋂ j : Fin (v + 1), {ω : ℕ → Bool | ω j.1 = false}) ∩
          {ω : ℕ → Bool | ω (v + 1) = true} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h
        have hex : ∃ n, ω n = true := by
          by_contra hnot; rw [waitBeforeTrue_of_not_exists hnot] at h; omega
        refine ⟨fun j ↦ waitBeforeTrue_lt_spec hex (Nat.lt_of_lt_of_eq j.2 h.symm), ?_⟩
        simpa [h] using waitBeforeTrue_spec hex
      · rintro ⟨hfalse, htrue⟩
        have hex : ∃ n, ω n = true := ⟨v + 1, htrue⟩
        rw [waitBeforeTrue_of_exists hex]
        exact le_antisymm (Nat.find_min' hex htrue) (Nat.le_of_not_lt fun hlt ↦ by
          have := hfalse ⟨Nat.find hex, hlt⟩; have hs := Nat.find_spec hex; simp [this] at hs)
    rw [hset]
    exact (MeasurableSet.iInter fun j : Fin (v + 1) ↦
      measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply (v + 1)) measurable_const)

private theorem measurable_eval_countable {Ω ι α : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] {f : Ω → ι} {g : ι → Ω → α}
    (hf : ∀ x, MeasurableSet (f ⁻¹' {x})) (hg : ∀ x, Measurable (g x)) :
    Measurable (fun ω ↦ g (f ω) ω) := by
  refine measurable_to_countable' fun v ↦ ?_
  rw [show (fun ω ↦ g (f ω) ω) ⁻¹' {v} = ⋃ x : ι, {ω | f ω = x} ∩ {ω | g x ω = v} by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨f ω, rfl, h⟩, fun ⟨_, hx, h⟩ ↦ hx ▸ h⟩]
  exact MeasurableSet.iUnion fun x ↦ (hf x).inter ((hg x) (MeasurableSet.singleton v))

private theorem measurable_waitBeforeTrue_comp {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ}
    {g : Ω → ℕ → Bool} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ waitBeforeTrue (shiftBoolSeq (f ω) (g ω))) :=
  measurable_eval_countable (fun n ↦ hf (MeasurableSet.singleton n)) fun u ↦
    measurable_waitBeforeTrue.comp ((measurable_shiftBoolSeq u).comp hg)

private theorem measurable_splitFirstTrue : Measurable splitFirstTrue := by
  refine Measurable.prodMk measurable_waitBeforeTrue <| Measurable.of_eval fun r ↦ ?_
  rw [show (fun ω : ℕ → Bool ↦ shiftBoolSeq (waitBeforeTrue ω + 1) ω r) =
      fun ω ↦ ω (waitBeforeTrue ω + (1 + r)) by ext ω; simp [Nat.add_assoc]]
  exact measurable_eval_countable (fun k ↦ measurable_waitBeforeTrue (MeasurableSet.singleton k))
    fun k ↦ (measurable_pi_apply (k + (1 + r)) : Measurable fun ω : ℕ → Bool ↦ ω (k + (1 + r)))

private theorem measure_all_false_eq_zero {p : unitInterval} (hp : p ≠ 0) :
    Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p)
      {ω : ℕ → Bool | ∀ n : ℕ, ω n = false} = 0 := by
  let β := bernoulliMeasure true false p
  let μ := Measure.infinitePi (fun _ : ℕ ↦ β)
  have hβ_false : β.real {false} = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p (MeasurableSet.singleton false)
      (by simp) (Set.mem_singleton false)
  have hbd : ∀ N : ℕ,
      μ.real {ω : ℕ → Bool | ∀ n : ℕ, ω n = false} ≤ (1 - (p : ℝ)) ^ N := fun N ↦ by
    have hsub : {ω : ℕ → Bool | ∀ n : ℕ, ω n = false} ⊆
        Set.pi (Finset.range N) (fun _ ↦ ({false} : Set Bool)) := fun _ hω n _ ↦ hω n
    refine (measureReal_mono hsub).trans_eq ?_
    have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ β) (s := Finset.range N)
      (t := fun _ ↦ ({false} : Set Bool)) (fun _ _ ↦ MeasurableSet.singleton false)
    rw [measureReal_def, hpi, ENNReal.toReal_prod]; simp [← measureReal_def, hβ_false]
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr p.2.2) (by linarith)
  have hreal0 : μ.real {ω : ℕ → Bool | ∀ n : ℕ, ω n = false} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbd))
      measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal0

private theorem ae_infinitely_many_true {p : unitInterval} (hp : p ≠ 0) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p),
      ∀ r : ℕ, ∃ n ≥ r, ω n = true := by
  let β := bernoulliMeasure true false p
  let μ := Measure.infinitePi (fun _ : ℕ ↦ β)
  rw [ae_all_iff]; intro r
  have hmp : MeasurePreserving (shiftBoolSeq r) μ μ :=
    ⟨measurable_shiftBoolSeq r, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective r)⟩
  have hsub : {ω : ℕ → Bool | ¬ ∃ n ≥ r, ω n = true} ⊆
      shiftBoolSeq r ⁻¹' {ω : ℕ → Bool | ∀ n : ℕ, ω n = false} := fun ω hω n ↦ by
    push Not at hω; exact Bool.eq_false_iff.mpr fun h ↦ hω (r + n) (Nat.le_add_right r n) h
  have hmset : MeasurableSet {ω : ℕ → Bool | ∀ n : ℕ, ω n = false} := by
    rw [show {ω : ℕ → Bool | ∀ n : ℕ, ω n = false} =
        ⋂ n : ℕ, {ω : ℕ → Bool | ω n = false} by ext ω; simp]
    exact MeasurableSet.iInter fun n ↦ measurableSet_eq_fun (measurable_pi_apply n)
      (measurable_const : Measurable (fun _ : ℕ → Bool ↦ false))
  have hnull : μ (shiftBoolSeq r ⁻¹' {ω : ℕ → Bool | ∀ n : ℕ, ω n = false}) = 0 := by
    rw [← Measure.map_apply (measurable_shiftBoolSeq r) hmset, hmp.map_eq,
      measure_all_false_eq_zero hp]
  rw [ae_iff]; exact measure_mono_null hsub hnull

/-- Measure preservation of `splitFirstTrue` on `(ℕ → Bool)` under i.i.d. `Bernoulli(p)` when
`p ≠ 0`, splitting off the first waiting time `~ geometricMeasure p` and an independent shifted
i.i.d. `Bernoulli(p)` tail. -/
theorem measurePreserving_splitFirstTrue {p : unitInterval} (hp : p ≠ 0) :
    MeasurePreserving splitFirstTrue
      (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p))
      ((geometricMeasure p).prod
        (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p))) := by
  classical
  let β := bernoulliMeasure true false p; let μ := Measure.infinitePi (fun _ : ℕ ↦ β)
  refine ⟨measurable_splitFirstTrue, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply measurable_splitFirstTrue (hA.prod hB)]
  let good : Set (ℕ → Bool) := {ω | ∃ n, ω n = true}
  have hgood_compl : μ goodᶜ = 0 := by
    convert measure_all_false_eq_zero hp using 2; ext ω; simp [good]
  rw [show μ (splitFirstTrue ⁻¹' (A ×ˢ B)) = μ (splitFirstTrue ⁻¹' (A ×ˢ B) ∩ good) by
    rw [show splitFirstTrue ⁻¹' (A ×ˢ B) ∩ good = splitFirstTrue ⁻¹' (A ×ˢ B) \ goodᶜ by
      ext ω; simp, measure_sdiff_null hgood_compl]]
  let piece : ℕ → Set (ℕ → Bool) := fun k ↦
    {ω : ℕ → Bool | (∀ j : Fin k, ω j.1 = false) ∧ ω k = true ∧ shiftBoolSeq (k + 1) ω ∈ B}
  have hdecomp : splitFirstTrue ⁻¹' (A ×ˢ B) ∩ good = ⋃ k ∈ A, piece k := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, splitFirstTrue_def,
      Set.mem_iUnion, piece, Set.mem_ofPred_eq, good]
    constructor
    · rintro ⟨⟨hwA, htailB⟩, hex⟩
      exact ⟨waitBeforeTrue ω, hwA, fun j ↦ waitBeforeTrue_lt_spec hex j.2,
        waitBeforeTrue_spec hex, htailB⟩
    · rintro ⟨k, hkA, hfalse, htrue, htailB⟩
      have hex : ∃ n, ω n = true := ⟨k, htrue⟩
      have hk_eq : waitBeforeTrue ω = k := by
        rw [waitBeforeTrue_of_exists hex]
        exact le_antisymm (Nat.find_min' hex htrue) (Nat.le_of_not_lt fun hlt ↦ by
          have := hfalse ⟨Nat.find hex, hlt⟩; have hs := Nat.find_spec hex; simp [this] at hs)
      exact ⟨⟨hk_eq ▸ hkA, hk_eq ▸ htailB⟩, hex⟩
  have hdisj : A.PairwiseDisjoint piece := fun k₁ _ k₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have := h2.1 ⟨k₁, hlt⟩; simp [h1.2.1] at this
      · exact hne rfl
      · have := h1.1 ⟨k₂, hgt⟩; simp [h2.2.1] at this
  have hmeas_piece : ∀ k ∈ A, MeasurableSet (piece k) := fun k _ ↦ by
    rw [show piece k = (⋂ j : Fin k, {ω : ℕ → Bool | ω j.1 = false}) ∩
        ({ω | ω k = true} ∩ (shiftBoolSeq (k + 1) ⁻¹' B)) by ext ω; simp [piece]]
    exact (MeasurableSet.iInter fun j : Fin k ↦
      measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const).inter
      ((measurableSet_eq_fun (measurable_pi_apply k) measurable_const).inter
        (measurable_shiftBoolSeq (k + 1) hB))
  rw [hdecomp, measure_biUnion A.to_countable hdisj hmeas_piece]
  have hterm : ∀ k : ℕ, μ (piece k) = geometricMeasure p {k} * μ B := fun k ↦ by
    let e : Fin (k + 1) → ℕ := Fin.val; let g : ℕ → ℕ := fun r ↦ k + 1 + r
    have heg : Disjoint (Set.range e) (Set.range g) := by
      rw [Set.disjoint_left]; rintro x ⟨a, rfl⟩ ⟨r, hr⟩; have ha := a.2; dsimp [e, g] at hr; omega
    have hpair := TauCeti.Probability.infinitePi_map_pair_comp (P := fun _ : ℕ ↦ β)
      (add_right_injective (k + 1)) heg
    let target : Fin (k + 1) → Bool := fun j ↦ decide (j.1 = k)
    have hpre_C : piece k =
        (fun ω : ℕ → Bool ↦ (fun j : Fin (k + 1) ↦ ω (e j), fun r ↦ ω (g r))) ⁻¹'
          ({target} ×ˢ B) := by
      ext ω; simp only [piece, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hfalse, htrue, htail⟩ ↦ ⟨?_, htail⟩,
        fun ⟨htarg, htail⟩ ↦ ⟨fun j ↦ ?_, ?_, htail⟩⟩
      · ext j; by_cases hjk : j.1 = k
        · simp [e, target, hjk, htrue]
        · simp [e, target, hjk, hfalse ⟨j.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hjk⟩]
      · simpa [e, target, j.2.ne] using congrFun htarg ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      · simpa [e, target] using congrFun htarg ⟨k, Nat.lt_succ_self k⟩
    have hm_pair : Measurable
        (fun ω : ℕ → Bool ↦ (fun j : Fin (k + 1) ↦ ω (e j), fun r ↦ ω (g r))) :=
      (Measurable.of_eval fun j ↦ measurable_pi_apply (e j)).prodMk
        (Measurable.of_eval fun r ↦ measurable_pi_apply (g r))
    rw [hpre_C, ← Measure.map_apply hm_pair ((MeasurableSet.singleton target).prod hB),
      hpair, Measure.prod_prod]
    have hmap_pref : (μ.map fun x : ℕ → Bool ↦ fun a : Fin (k + 1) ↦ x (e a)) {target} =
        geometricMeasure p {k} := by
      have hpre_t : (fun x : ℕ → Bool ↦ fun a : Fin (k + 1) ↦ x (e a)) ⁻¹' {target} =
          Set.pi (Finset.image e Finset.univ)
            (fun n ↦ if n = k then ({true} : Set Bool) else ({false} : Set Bool)) := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
          Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun hx _ ⟨a, ha⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hxa := congrFun hx a
          by_cases hak : a.1 = k <;> simpa [← ha, e, target, hak] using hxa
        · ext a; by_cases hak : a.1 = k <;> simpa [e, target, hak] using h (e a) ⟨a, rfl⟩
      have hm_e : Measurable (fun x : ℕ → Bool ↦ fun a : Fin (k + 1) ↦ x (e a)) :=
        Measurable.of_eval fun a ↦ measurable_pi_apply (e a)
      have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ β) (s := Finset.image e Finset.univ)
        (t := fun n ↦ if n = k then ({true} : Set Bool) else ({false} : Set Bool))
        (fun _ _ ↦ by split_ifs <;> exact MeasurableSet.singleton _)
      rw [Measure.map_apply hm_e (MeasurableSet.singleton target), hpre_t, hpi,
        Finset.prod_image (fun a _ b _ hab ↦ Fin.val_injective hab), Fin.prod_univ_castSucc]
      have hprod_false : ∏ i : Fin k,
          β (if (e i.castSucc) = k then {true} else {false}) = (β {false}) ^ k := by
        trans ∏ _i : Fin k, β {false}
        · exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.2.ne]
        · simp
      have hlast : β (if e (Fin.last k) = k then {true} else {false}) = β {true} := by simp [e]
      have hβ_true : β {true} = ENNReal.ofReal (p : ℝ) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top β _), ← measureReal_def,
          bernoulliMeasure_real_apply_of_mem_of_notMem p (MeasurableSet.singleton true)
            (Set.mem_singleton true) (by simp)]
      have hβ_false : β {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top β _), ← measureReal_def,
          bernoulliMeasure_real_apply_of_notMem_of_mem p (MeasurableSet.singleton false)
            (by simp) (Set.mem_singleton false)]
      rw [hprod_false, hlast, hβ_true, hβ_false, geometricMeasure_singleton hp k,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2),
        ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.2.2) k)]
    change (μ.map fun x : ℕ → Bool ↦ fun a : Fin (k + 1) ↦ x (e a)) {target} * μ B = _
    rw [hmap_pref]
  calc ∑' q : A, μ (piece q.1)
      = ∑' q : A, geometricMeasure p {q.1} * μ B := tsum_congr fun q ↦ hterm q.1
    _ = (∑' q : A, geometricMeasure p {q.1}) * μ B := ENNReal.tsum_mul_right
    _ = geometricMeasure p (⋃ k ∈ A, {k}) * μ B := by
        rw [measure_biUnion A.to_countable
          (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun _ _ ↦ MeasurableSet.singleton _)]
    _ = geometricMeasure p A * μ B := by simp

/-- Row-wise extracted waiting times `W - 1` for `m` customers at arrival times `a : Fin m → ℕ`. -/
noncomputable def rowWaits : (m : ℕ) → (Fin m → ℕ) → (ℕ → Bool) → Fin m → ℕ
  | 0, _, _ => Fin.elim0
  | m + 1, a, ω =>
      let p := splitFirstTrue (shiftBoolSeq (a 0) ω)
      Fin.cons p.1 (rowWaits m (fun j ↦ a j.succ - (a 0 + p.1 + 1)) p.2)

@[simp]
theorem rowWaits_succ (m : ℕ) (a : Fin (m + 1) → ℕ) (ω : ℕ → Bool) :
    rowWaits (m + 1) a ω =
      Fin.cons (splitFirstTrue (shiftBoolSeq (a 0) ω)).1
        (rowWaits m (fun j ↦ a j.succ - (a 0 + (splitFirstTrue (shiftBoolSeq (a 0) ω)).1 + 1))
          (splitFirstTrue (shiftBoolSeq (a 0) ω)).2) := by simp [rowWaits]

private theorem measurable_rowWaits :
    ∀ (m : ℕ) (a : Fin m → ℕ), Measurable (rowWaits m a)
  | 0, _ => Measurable.of_eval fun j ↦ Fin.elim0 j
  | m + 1, a => by
      have hp := measurable_splitFirstTrue.comp (measurable_shiftBoolSeq (a 0))
      refine Measurable.of_eval fun j ↦ Fin.cases (measurable_fst.comp hp) (fun j' ↦ ?_) j
      simp only [rowWaits_succ, Fin.cons_succ]
      exact measurable_eval_countable
        (f := fun ω ↦ (splitFirstTrue (shiftBoolSeq (a 0) ω)).1)
        (g := fun w₀ ω ↦ rowWaits m (fun j ↦ a j.succ - (a 0 + w₀ + 1))
          (splitFirstTrue (shiftBoolSeq (a 0) ω)).2 j')
        (fun w₀ ↦ (measurable_fst.comp hp) (MeasurableSet.singleton w₀))
        fun w₀ ↦ (measurable_pi_apply j').comp
          ((measurable_rowWaits m _).comp (measurable_snd.comp hp))

/-- Law of `rowWaits m a` is `(geometricMeasure p)^{⊗ Fin m}` for every arrival schedule `a`. -/
theorem hasLaw_rowWaits {p : unitInterval} (hp : p ≠ 0) :
    ∀ (m : ℕ) (a : Fin m → ℕ),
      HasLaw (rowWaits m a) (Measure.pi fun _ : Fin m ↦ geometricMeasure p)
        (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p))
  | 0, a => by
      refine ⟨(measurable_rowWaits 0 a).aemeasurable, Measure.ext_of_singleton fun v ↦ ?_⟩
      rw [show ({v} : Set (Fin 0 → ℕ)) = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _]; simp
  | m + 1, a => by
      let β := bernoulliMeasure true false p; let μ := Measure.infinitePi (fun _ : ℕ ↦ β)
      let φ : (ℕ → Bool) → ℕ × (ℕ → Bool) := fun ω ↦ splitFirstTrue (shiftBoolSeq (a 0) ω)
      let f : ℕ × (ℕ → Bool) → Fin (m + 1) → ℕ := fun q ↦
        Fin.cons q.1 (rowWaits m (fun j ↦ a j.succ - (a 0 + q.1 + 1)) q.2)
      have hφ_mp : MeasurePreserving φ μ ((geometricMeasure p).prod μ) :=
        (measurePreserving_splitFirstTrue hp).comp
          ⟨measurable_shiftBoolSeq (a 0),
           Measure.map_infinitePi_infinitePi_of_inj (add_right_injective (a 0))⟩
      have hf_eq : rowWaits (m + 1) a = f ∘ φ := by ext ω j; simp [f, φ]
      refine ⟨(measurable_rowWaits (m + 1) a).aemeasurable, ?_⟩
      have hf_meas : Measurable f :=
        Measurable.of_eval fun j ↦ Fin.cases measurable_fst (fun j' ↦ by
          dsimp only [f]; simp only [Fin.cons_succ]
          exact measurable_eval_countable (f := Prod.fst)
            (g := fun w₀ q ↦ rowWaits m (fun j ↦ a j.succ - (a 0 + w₀ + 1)) q.2 j')
            (fun w₀ ↦ measurable_fst (MeasurableSet.singleton w₀))
            fun w₀ ↦ (measurable_pi_apply j').comp
              ((measurable_rowWaits m _).comp measurable_snd)) j
      rw [hf_eq, ← Measure.map_map hf_meas hφ_mp.measurable, hφ_mp.map_eq]
      refine Measure.ext_of_singleton fun v ↦ ?_
      rw [Measure.map_apply hf_meas (MeasurableSet.singleton v),
        Measure.prod_apply (hf_meas (MeasurableSet.singleton v))]
      have hslice : ∀ w₀ : ℕ,
          μ (Prod.mk w₀ ⁻¹' (f ⁻¹' {v})) =
            ({v 0} : Set ℕ).indicator
              (fun _ ↦ (Measure.pi fun _ : Fin m ↦ geometricMeasure p) {Fin.tail v}) w₀ :=
        fun w₀ ↦ by
        by_cases hw : w₀ = v 0
        · subst hw
          have hpre : Prod.mk (v 0) ⁻¹' (f ⁻¹' {v}) =
              rowWaits m (fun j ↦ a j.succ - (a 0 + v 0 + 1)) ⁻¹' {Fin.tail v} := by
            ext ω'; simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
            refine ⟨fun h ↦ by rw [← h]; ext j; simp, fun h ↦ ?_⟩
            ext j; refine Fin.cases (by simp) (fun j' ↦ ?_) j
            simpa [Fin.tail] using congrFun h j'
          rw [Set.indicator_of_mem (Set.mem_singleton _), hpre,
            ← Measure.map_apply (measurable_rowWaits m _) (MeasurableSet.singleton _),
            (hasLaw_rowWaits hp m _).map_eq]
        · have hpre : Prod.mk w₀ ⁻¹' (f ⁻¹' {v}) = ∅ := by
            ext ω'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, f]; intro h; exact hw (by simpa using congrFun h 0)
          rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hw), hpre, measure_empty]
      simp_rw [hslice]
      rw [lintegral_indicator_const (MeasurableSet.singleton _), mul_comm, Measure.pi_singleton,
        Measure.pi_singleton, Fin.prod_univ_succ]; rfl

/-- Auxiliary arrival-driven departure time matching `rowWaits`. -/
private noncomputable def depFromArrivals (a : ℕ → ℕ) (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      let start := max (depFromArrivals a ω j) (a j)
      start + waitBeforeTrue (shiftBoolSeq start ω) + 1

private theorem depFromArrivals_shift (a : ℕ → ℕ) (ω : ℕ → Bool) :
    ∀ j : ℕ,
      let d₀ := a 0 + waitBeforeTrue (shiftBoolSeq (a 0) ω) + 1
      depFromArrivals (fun r ↦ a (r + 1) - d₀) (shiftBoolSeq d₀ ω) j + d₀ =
        depFromArrivals a ω (j + 1)
  | 0 => by simp [depFromArrivals]
  | j + 1 => by
      dsimp only
      let d₀ := a 0 + waitBeforeTrue (shiftBoolSeq (a 0) ω) + 1
      let d' := depFromArrivals (fun r ↦ a (r + 1) - d₀) (shiftBoolSeq d₀ ω) j
      have ih : d' + d₀ = depFromArrivals a ω (j + 1) := depFromArrivals_shift a ω j
      have hstart : d₀ + max d' (a (j + 1) - d₀) =
          max (depFromArrivals a ω (j + 1)) (a (j + 1)) := by rw [← ih]; omega
      change (max d' (a (j + 1) - d₀) +
          waitBeforeTrue (shiftBoolSeq (max d' (a (j + 1) - d₀)) (shiftBoolSeq d₀ ω)) + 1) + d₀ =
        max (depFromArrivals a ω (j + 1)) (a (j + 1)) +
          waitBeforeTrue (shiftBoolSeq (max (depFromArrivals a ω (j + 1)) (a (j + 1))) ω) + 1
      rw [shiftBoolSeq_shiftBoolSeq, hstart]; omega

private theorem rowWaits_eq_waitBeforeTrue :
    ∀ (m : ℕ) (a : ℕ → ℕ) (ω : ℕ → Bool) (j : Fin m),
      rowWaits m (fun r : Fin m ↦ a r.1) ω j =
        waitBeforeTrue (shiftBoolSeq (max (depFromArrivals a ω j.1) (a j.1)) ω)
  | 0, _, _, j => Fin.elim0 j
  | m + 1, a, ω, j => by
      refine Fin.cases ?_ ?_ j
      · simp [rowWaits, splitFirstTrue_def, depFromArrivals]
      · intro j'
        let d₀ := a 0 + waitBeforeTrue (shiftBoolSeq (a 0) ω) + 1
        have ih := rowWaits_eq_waitBeforeTrue m (fun r ↦ a (r + 1) - d₀) (shiftBoolSeq d₀ ω) j'
        have hcons : rowWaits (m + 1) (fun r : Fin (m + 1) ↦ a r.1) ω j'.succ =
            rowWaits m (fun r : Fin m ↦ a (r.1 + 1) - d₀) (shiftBoolSeq d₀ ω) j' := by
          simp [rowWaits_succ, splitFirstTrue_def, d₀, add_assoc]
        rw [hcons, ih, shiftBoolSeq_shiftBoolSeq]
        let d' := depFromArrivals (fun r ↦ a (r + 1) - d₀) (shiftBoolSeq d₀ ω) j'.1
        have hd : d' + d₀ = depFromArrivals a ω (j'.1 + 1) := depFromArrivals_shift a ω j'.1
        have hst : d₀ + max d' (a (j'.1 + 1) - d₀) =
            max (depFromArrivals a ω (j'.1 + 1)) (a (j'.1 + 1)) := by rw [← hd]; omega
        exact congrArg (fun k ↦ waitBeforeTrue (shiftBoolSeq k ω)) hst

private theorem depFromArrivals_fifoDepartureTime (s : ℕ → ℕ → Bool) (i j : ℕ) :
    depFromArrivals (fun r ↦ fifoDepartureTime s (r + 1) i) (s i) j =
      fifoDepartureTime s j (i + 1) := by
  induction j with
  | zero => simp [depFromArrivals]
  | succ j ih => simp only [depFromArrivals, ih, fifoDepartureTime_succ_succ]

/-- True-padded extension of `s : Fin k → ℕ → Bool` to `ℕ → ℕ → Bool`. -/
def padGridTrue (k : ℕ) (s : Fin k → ℕ → Bool) (i r : ℕ) : Bool :=
  if hi : i < k then s ⟨i, hi⟩ r else true

@[simp]
theorem padGridTrue_of_lt {k : ℕ} (s : Fin k → ℕ → Bool) {i : ℕ} (hi : i < k) (r : ℕ) :
    padGridTrue k s i r = s ⟨i, hi⟩ r := by simp [padGridTrue, hi]

/-- Service waiting times (`Geom(1 - ε)`) across the `m × k` FIFO tandem queue grid. -/
noncomputable def gridServiceWaits (m k : ℕ) (s : Fin k → ℕ → Bool) : Fin m × Fin k → ℕ :=
  fun q ↦ rowWaits m (fun r : Fin m ↦ fifoDepartureTime (padGridTrue k s) (r.1 + 1) q.2.1)
    (s q.2) q.1

/-- Unfolding equation for `gridServiceWaits`. -/
theorem gridServiceWaits_apply (m k : ℕ) (s : Fin k → ℕ → Bool) (q : Fin m × Fin k) :
    gridServiceWaits m k s q =
      rowWaits m (fun r : Fin m ↦ fifoDepartureTime (padGridTrue k s) (r.1 + 1) q.2.1)
        (s q.2) q.1 := by rfl

private theorem fifoDepartureTime_congr_hops {s₁ s₂ : ℕ → ℕ → Bool} :
    ∀ (i j : ℕ), (∀ i' < i, s₁ i' = s₂ i') →
      fifoDepartureTime s₁ j i = fifoDepartureTime s₂ j i
  | 0, _, _ => by simp
  | _, 0, _ => by simp
  | i + 1, j + 1, h => by
      have h1 := fifoDepartureTime_congr_hops (i + 1) j h
      have h2 := fifoDepartureTime_congr_hops i (j + 1)
        fun i' hi' ↦ h i' (Nat.lt_succ_of_lt hi')
      simp only [fifoDepartureTime_succ_succ, h1, h2, h i (Nat.lt_succ_self i)]

private theorem measurable_fifoDepartureTime_padGridTrue (k : ℕ) :
    ∀ (i j : ℕ), Measurable (fun s : Fin k → ℕ → Bool ↦
      fifoDepartureTime (padGridTrue k s) j i)
  | 0, _ => by simp [measurable_const]
  | _, 0 => by simp [measurable_const]
  | i + 1, j + 1 => by
      have hstart : Measurable (fun s : Fin k → ℕ → Bool ↦
          max (fifoDepartureTime (padGridTrue k s) j (i + 1))
            (fifoDepartureTime (padGridTrue k s) (j + 1) i)) :=
        (measurable_fifoDepartureTime_padGridTrue k (i + 1) j).max
          (measurable_fifoDepartureTime_padGridTrue k i (j + 1))
      have hrow : Measurable (fun s : Fin k → ℕ → Bool ↦ padGridTrue k s i) := by
        by_cases hi : i < k
        · have hfun : (fun s : Fin k → ℕ → Bool ↦ padGridTrue k s i) = fun s ↦ s ⟨i, hi⟩ :=
            funext fun s ↦ funext fun r ↦ padGridTrue_of_lt s hi r
          rw [hfun]; exact measurable_pi_apply (⟨i, hi⟩ : Fin k)
        · have hfun : (fun s : Fin k → ℕ → Bool ↦ padGridTrue k s i) = fun _ _ ↦ true :=
            funext fun s ↦ funext fun r ↦ by simp [padGridTrue, hi]
          rw [hfun]; exact measurable_const
      simp_rw [fifoDepartureTime_succ_succ]
      exact (hstart.add (measurable_waitBeforeTrue_comp hstart hrow)).add measurable_const

private theorem measurable_gridServiceWaits (m k : ℕ) : Measurable (gridServiceWaits m k) :=
  Measurable.of_eval fun q ↦
    let aFn : (Fin k → ℕ → Bool) → Fin m → ℕ :=
      fun s r ↦ fifoDepartureTime (padGridTrue k s) (r.1 + 1) q.2.1
    have ha_meas : Measurable aFn :=
      Measurable.of_eval fun r ↦ measurable_fifoDepartureTime_padGridTrue k q.2.1 (r.1 + 1)
    measurable_eval_countable (fun a ↦ ha_meas (MeasurableSet.singleton a)) fun a ↦
      (measurable_pi_apply q.1).comp ((measurable_rowWaits m a).comp (measurable_pi_apply q.2))

/-- Under i.i.d. `Bernoulli(p)` link streams `Fin k → ℕ → Bool`, `gridServiceWaits m k` is i.i.d.
`geometricMeasure p` across `Fin m × Fin k`. -/
theorem hasLaw_gridServiceWaits {p : unitInterval} (hp : p ≠ 0) (m : ℕ) :
    ∀ k : ℕ, HasLaw (gridServiceWaits m k)
      (Measure.pi fun _ : Fin m × Fin k ↦ geometricMeasure p)
      (Measure.pi fun _ : Fin k ↦ Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p)
  | 0 => by
      refine ⟨(measurable_gridServiceWaits m 0).aemeasurable, Measure.ext_of_singleton fun v ↦ ?_⟩
      rw [show ({v} : Set (Fin m × Fin 0 → ℕ)) = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _]; simp
  | k + 1 => by
      let μ := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
      let μk := Measure.pi fun _ : Fin k ↦ μ
      refine ⟨(measurable_gridServiceWaits m (k + 1)).aemeasurable, ?_⟩
      let snocPair : (Fin k → ℕ → Bool) × (ℕ → Bool) → (Fin (k + 1) → ℕ → Bool) :=
        fun q i ↦ if hi : i.1 < k then q.1 ⟨i.1, hi⟩ else q.2
      have hsnoc_meas : Measurable snocPair := Measurable.of_eval fun i ↦ by
        by_cases hi : i.1 < k
        · have hf : (fun q : (Fin k → ℕ → Bool) × (ℕ → Bool) ↦ snocPair q i) =
              (fun s : Fin k → ℕ → Bool ↦ s ⟨i.1, hi⟩) ∘ Prod.fst :=
            funext fun q ↦ by simp [snocPair, hi]
          rw [hf]; exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin k)).comp measurable_fst
        · have hf : (fun q : (Fin k → ℕ → Bool) × (ℕ → Bool) ↦ snocPair q i) = Prod.snd :=
            funext fun q ↦ by simp [snocPair, hi]
          rw [hf]; exact measurable_snd
      have hsnoc_map : (μk.prod μ).map snocPair = Measure.pi fun _ : Fin (k + 1) ↦ μ := by
        symm; refine Measure.pi_eq fun S _ ↦ ?_
        rw [Measure.map_apply hsnoc_meas (MeasurableSet.univ_pi ‹_›)]
        have hpre : snocPair ⁻¹' Set.univ.pi S =
            (Set.univ.pi fun i : Fin k ↦ S i.castSucc) ×ˢ S (Fin.last k) := by
          ext ⟨s₁, s₂⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
            Set.mem_prod, snocPair]
          refine ⟨fun h ↦ ⟨fun i ↦ by simpa [i.2] using h i.castSucc,
              by simpa using h (Fin.last k)⟩,
            fun ⟨h1, h2⟩ i ↦ ?_⟩
          by_cases hi : i.1 < k
          · simpa [hi] using h1 ⟨i.1, hi⟩
          · have hlast : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
            simpa [hi, hlast] using h2
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
      rw [← hsnoc_map, Measure.map_map (measurable_gridServiceWaits m (k + 1)) hsnoc_meas]
      refine Measure.ext_of_singleton fun g ↦ ?_
      rw [Measure.map_apply ((measurable_gridServiceWaits m (k + 1)).comp hsnoc_meas)
        (MeasurableSet.singleton g),
        Measure.prod_apply (((measurable_gridServiceWaits m (k + 1)).comp hsnoc_meas)
          (MeasurableSet.singleton g))]
      let gPref : Fin m × Fin k → ℕ := fun q ↦ g (q.1, q.2.castSucc)
      let gLast : Fin m → ℕ := fun j ↦ g (j, Fin.last k)
      have hslice : ∀ s₁ : Fin k → ℕ → Bool,
          μ (Prod.mk s₁ ⁻¹' ((gridServiceWaits m (k + 1) ∘ snocPair) ⁻¹' {g})) =
            ({s₁ : Fin k → ℕ → Bool | gridServiceWaits m k s₁ = gPref}).indicator
              (fun _ ↦ (Measure.pi fun _ : Fin m ↦ geometricMeasure p) {gLast}) s₁ :=
        fun s₁ ↦ by
        have hpref_eq : ∀ (s₂ : ℕ → Bool) (j : Fin m) (i : Fin k),
            gridServiceWaits m (k + 1) (snocPair (s₁, s₂)) (j, i.castSucc) =
              gridServiceWaits m k s₁ (j, i) := fun s₂ j i ↦ by
          simp only [gridServiceWaits_apply, Fin.val_castSucc, snocPair, i.2, ↓reduceDIte]
          congr 1; ext r; refine fifoDepartureTime_congr_hops i.1 (r.1 + 1) fun i' hi' ↦ ?_
          have hik : i' < k := lt_trans hi' i.2; have hik1 : i' < k + 1 := Nat.lt_succ_of_lt hik
          ext u; simp [padGridTrue, hik, hik1]
        have hlast_eq : ∀ s₂ : ℕ → Bool,
            (fun j : Fin m ↦ gridServiceWaits m (k + 1) (snocPair (s₁, s₂)) (j, Fin.last k)) =
              rowWaits m (fun r : Fin m ↦ fifoDepartureTime (padGridTrue k s₁) (r.1 + 1) k) s₂ :=
          fun s₂ ↦ by
          ext j; simp only [gridServiceWaits_apply, Fin.val_last, snocPair, lt_self_iff_false,
            ↓reduceDIte]
          congr 1; ext r; refine fifoDepartureTime_congr_hops k (r.1 + 1) fun i' hi' ↦ ?_
          have hi'1 : i' < k + 1 := Nat.lt_succ_of_lt hi'; ext u; simp [padGridTrue, hi', hi'1]
        by_cases hgood : gridServiceWaits m k s₁ = gPref
        · rw [Set.indicator_of_mem hgood]
          have hpre_s₂ : Prod.mk s₁ ⁻¹' ((gridServiceWaits m (k + 1) ∘ snocPair) ⁻¹' {g}) =
              rowWaits m (fun r : Fin m ↦ fifoDepartureTime (padGridTrue k s₁) (r.1 + 1) k) ⁻¹'
                {gLast} := by
            ext s₂; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
            refine ⟨fun hg ↦ by rw [← hlast_eq s₂]; ext j; exact congrFun hg (j, Fin.last k),
              fun hgl ↦ ?_⟩
            ext ⟨j, i⟩; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · rw [congrFun (hlast_eq s₂) j]; exact congrFun hgl j
            · rw [hpref_eq s₂ j i']; exact congrFun hgood (j, i')
          rw [hpre_s₂, ← Measure.map_apply (measurable_rowWaits m _)
            (MeasurableSet.singleton gLast), (hasLaw_rowWaits hp m _).map_eq]
        · rw [Set.indicator_of_notMem hgood]
          have hpre_s₂ :
              Prod.mk s₁ ⁻¹' ((gridServiceWaits m (k + 1) ∘ snocPair) ⁻¹' {g}) = ∅ := by
            ext s₂; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false]
            intro hg; apply hgood; ext ⟨j, i⟩; rw [← hpref_eq s₂ j i]
            exact congrFun hg (j, i.castSucc)
          rw [hpre_s₂, measure_empty]
      simp_rw [hslice]
      have hmeas_set : MeasurableSet {s₁ : Fin k → ℕ → Bool | gridServiceWaits m k s₁ = gPref} :=
        measurable_gridServiceWaits m k (MeasurableSet.singleton gPref)
      rw [lintegral_indicator_const hmeas_set,
        show {s₁ : Fin k → ℕ → Bool | gridServiceWaits m k s₁ = gPref} =
          gridServiceWaits m k ⁻¹' {gPref} from rfl,
        ← Measure.map_apply (measurable_gridServiceWaits m k) (MeasurableSet.singleton gPref),
        (hasLaw_gridServiceWaits hp m k).map_eq, Measure.pi_singleton, Measure.pi_singleton,
        Measure.pi_singleton]
      have hprod_split : (∏ x : Fin m × Fin (k + 1), geometricMeasure p {g x}) =
          (∏ j : Fin m, geometricMeasure p {gLast j}) *
            ∏ x : Fin m × Fin k, geometricMeasure p {gPref x} := by
        rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
        simp only [Fin.prod_univ_castSucc, Finset.prod_mul_distrib, mul_comm, gLast, gPref]
      rw [hprod_split]

/-- Exact identification
`D_{j-1, i-1} = directedLastPassageTime (finGridGeometricWeights (gridServiceWaits m k s)) j i`
equating the FIFO tandem departure time with the directed last-passage percolation time. -/
theorem fifoDepartureTime_eq_directedLastPassageTime (m k : ℕ) (s : Fin k → ℕ → Bool) :
    ∀ j ≤ m, ∀ i ≤ k,
      (fifoDepartureTime (padGridTrue k s) j i : ℝ) =
        directedLastPassageTime (finGridGeometricWeights (gridServiceWaits m k s)) j i
  | 0, _, _, _ => by simp
  | _ + 1, _, 0, _ => by simp
  | j + 1, hjm, i + 1, hik => by
      have hj_lt : j < m := hjm; have hi_lt : i < k := hik
      have hW_nn : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
          0 ≤ finGridGeometricWeights (gridServiceWaits m k s) a b :=
        fun a b _ _ ↦ finGridGeometricWeights_nonneg _ a b
      rw [directedLastPassageTime_eq_max_add hW_nn (by omega) (by omega), Nat.add_sub_cancel,
        Nat.add_sub_cancel]
      have ih1 := fifoDepartureTime_eq_directedLastPassageTime m k s j (by omega) (i + 1) hik
      have ih2 := fifoDepartureTime_eq_directedLastPassageTime m k s (j + 1) hjm i (by omega)
      rw [fifoDepartureTime_succ_succ]
      push_cast [Nat.cast_max]
      rw [ih1, ih2, finGridGeometricWeights_of_lt _ (by simpa using hj_lt) (by simpa using hi_lt),
        gridServiceWaits_apply]
      dsimp only; simp only [Nat.add_sub_cancel]
      have hgrid := rowWaits_eq_waitBeforeTrue m
        (fun r ↦ fifoDepartureTime (padGridTrue k s) (r + 1) i) (s ⟨i, hi_lt⟩) ⟨j, hj_lt⟩
      have hrow_eq : padGridTrue k s i = s ⟨i, hi_lt⟩ :=
        funext fun r ↦ padGridTrue_of_lt s hi_lt r
      have hdep_eq := depFromArrivals_fifoDepartureTime (padGridTrue k s) i j
      rw [hrow_eq] at hdep_eq
      rw [hgrid, hdep_eq, hrow_eq]; ring

private theorem map_truncGrid_eq_linkStateMeasure (k t : ℕ) (p : unitInterval) :
    (Measure.pi fun _ : Fin k ↦
      Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p).map
        (fun (s : Fin k → ℕ → Bool) (q : Fin k × Fin t) ↦ s q.1 q.2.1) =
      linkStateMeasure k t (fun _ ↦ 1 - (p : ℝ)) := by
  let β := bernoulliMeasure true false p; let μ := Measure.infinitePi (fun _ : ℕ ↦ β)
  let trunc : (Fin k → ℕ → Bool) → (Fin k × Fin t → Bool) := fun s q ↦ s q.1 q.2.1
  have htrunc_meas : Measurable trunc :=
    Measurable.of_eval fun q ↦ (measurable_pi_apply q.2.1).comp (measurable_pi_apply q.1)
  have hp_eq : clampUnitProb (1 - (1 - (p : ℝ))) = p := by
    ext; rw [show 1 - (1 - (p : ℝ)) = (p : ℝ) by ring, clampUnitProb_coe_of_mem_Icc p.2]
  rw [linkStateMeasure_def]; simp_rw [hp_eq]
  symm; refine Measure.pi_eq fun S hS ↦ ?_
  rw [Measure.map_apply htrunc_meas (MeasurableSet.univ_pi hS)]
  have hpre : trunc ⁻¹' Set.univ.pi S =
      Set.univ.pi fun i : Fin k ↦
        Set.pi (Finset.image Fin.val (Finset.univ : Finset (Fin t)))
          (fun n ↦ if hn : n < t then S (i, ⟨n, hn⟩) else Set.univ) := by
    ext s; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_image, trunc]
    exact ⟨fun h i _ ⟨r, _, hr⟩ ↦ by subst hr; simpa [r.2] using h (i, r),
      fun h ⟨i, r⟩ ↦ by simpa [r.2] using h i r.1 ⟨r, Finset.mem_univ r, rfl⟩⟩
  rw [hpre, Measure.pi_pi]
  have hrow : ∀ i : Fin k, μ (Set.pi (Finset.image Fin.val (Finset.univ : Finset (Fin t)))
      (fun n ↦ if hn : n < t then S (i, ⟨n, hn⟩) else Set.univ)) =
      ∏ r : Fin t, β (S (i, r)) := fun i ↦ by
    have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ β)
      (s := Finset.image Fin.val (Finset.univ : Finset (Fin t)))
      (t := fun n ↦ if hn : n < t then S (i, ⟨n, hn⟩) else Set.univ)
      (fun _ _ ↦ MeasurableSet.of_discrete)
    rw [hpi, Finset.prod_image (fun a _ b _ hab ↦ Fin.val_injective hab)]
    exact Finset.prod_congr rfl fun r _ ↦ by simp [r.2]
  rw [Fintype.prod_prod_type]; exact Finset.prod_congr rfl fun i _ ↦ hrow i

/-- Exact error probability upper bound for `gsiControlPolicy m k t` in terms of the finite-grid
shifted-geometric directed last-passage time `L(m, k)`. -/
theorem gsiErrorProb_gsiControlPolicy_le {m k t : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    gsiErrorProb m k t hk (fun _ ↦ ε) (gsiControlPolicy m k t) ≤
      (Measure.pi fun _ : Fin m × Fin k ↦
          geometricMeasure ⟨1 - ε, by linarith, by linarith⟩).real
        {g | (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k} := by
  let _ := hm
  let p : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
  have hp : p ≠ 0 := fun h0 ↦ by
    have : (p : ℝ) = 0 := congrArg Subtype.val h0; dsimp [p] at this; linarith
  let β := bernoulliMeasure true false p; let μ := Measure.infinitePi (fun _ : ℕ ↦ β)
  let μk := Measure.pi fun _ : Fin k ↦ μ
  let trunc : (Fin k → ℕ → Bool) → (Fin k × Fin t → Bool) := fun s q ↦ s q.1 q.2.1
  have htrunc_meas : Measurable trunc :=
    Measurable.of_eval fun q ↦ (measurable_pi_apply q.2.1).comp (measurable_pi_apply q.1)
  have hmap_trunc : μk.map trunc = linkStateMeasure k t (fun _ ↦ ε) := by
    simpa [p, show 1 - (p : ℝ) = ε by ring] using map_truncGrid_eq_linkStateMeasure k t p
  have hmsg : ∀ msg : Fin (2 ^ m),
      (linkStateMeasure k t (fun _ ↦ ε)).real
          {sFin | gsiDecode (gsiControlPolicy m k t) hk (msg, sFin) ≠ msg} ≤
        (Measure.pi fun _ : Fin m × Fin k ↦ geometricMeasure p).real
          {g | (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k} := fun msg ↦ by
    rw [← hmap_trunc, Measure.real, Measure.map_apply htrunc_meas MeasurableSet.of_discrete,
      ← Measure.real]
    let goodInf : Set (Fin k → ℕ → Bool) := {s | ∀ (i : Fin k) (r : ℕ), ∃ n ≥ r, s i n = true}
    have hgood_ae : ∀ᵐ s ∂μk, s ∈ goodInf := by
      refine ae_all_iff.mpr fun i ↦ ?_
      have hmset : MeasurableSet {ω : ℕ → Bool | ¬ ∀ r : ℕ, ∃ n ≥ r, ω n = true} := by
        rw [show {ω : ℕ → Bool | ¬ ∀ r : ℕ, ∃ n ≥ r, ω n = true} =
            (⋂ r : ℕ, ⋃ n : ℕ, ⋃ _ : r ≤ n, {ω : ℕ → Bool | ω n = true})ᶜ by ext ω; simp]
        exact (MeasurableSet.iInter fun r ↦ MeasurableSet.iUnion fun n ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_eq_fun (measurable_pi_apply n)
            (measurable_const : Measurable (fun _ : ℕ → Bool ↦ true))).compl
      rw [ae_iff]
      change μk (Function.eval i ⁻¹' {ω : ℕ → Bool | ¬ ∀ r : ℕ, ∃ n ≥ r, ω n = true}) = 0
      rw [← Measure.map_apply (measurable_pi_apply i) hmset,
        (measurePreserving_eval (fun _ : Fin k ↦ μ) i).map_eq, ← ae_iff]
      exact ae_infinitely_many_true hp
    have hsub : trunc ⁻¹' {sFin | gsiDecode (gsiControlPolicy m k t) hk (msg, sFin) ≠ msg} ∩
        goodInf ⊆
        {s | (t : ℝ) < directedLastPassageTime (finGridGeometricWeights (gridServiceWaits m k s))
          m k} := by
      rintro s ⟨hdec, hinf⟩; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq] at hdec ⊢
      by_contra hle; push Not at hle
      rw [← fifoDepartureTime_eq_directedLastPassageTime m k s m le_rfl k le_rfl] at hle
      have hinf_pad : ∀ i r : ℕ, ∃ n ≥ r, padGridTrue k s i n = true := fun i r ↦ by
        by_cases hi : i < k
        · obtain ⟨n, hn, hs⟩ := hinf ⟨i, hi⟩ r
          exact ⟨n, hn, by simpa [padGridTrue, hi] using hs⟩
        · exact ⟨r, le_rfl, by simp [padGridTrue, hi]⟩
      have hdep_pad : m ≤ hopDepCount m (padGridTrue k s) (k - 1) t := by
        have hiff := fifoDepartureTime_le_iff_le_hopDepCount m hinf_pad (k - 1) m le_rfl t
        rw [Nat.sub_add_cancel hk] at hiff; exact hiff.mpr (by exact_mod_cast hle)
      have hcongr : hopDepCount m (extLinkPrefix k t (trunc s)) (k - 1) t =
          hopDepCount m (padGridTrue k s) (k - 1) t :=
        hopDepCount_congr (k - 1) t fun i' hi' r hr ↦ by
          have hi'k : i' < k := by omega
          simp [trunc, extLinkPrefix_of_lt, hr, padGridTrue, hi'k]
      exact hdec (gsiDecode_gsiControlPolicy_eq_of_hopDepCount_eq hk msg (trunc s)
        (hcongr ▸ le_antisymm (hopDepCount_le_msg m (padGridTrue k s) (k - 1) t) hdep_pad))
    have hinter_eq : μk.real
        (trunc ⁻¹' {sFin | gsiDecode (gsiControlPolicy m k t) hk (msg, sFin) ≠ msg}) =
        μk.real (trunc ⁻¹' {sFin | gsiDecode (gsiControlPolicy m k t) hk (msg, sFin) ≠ msg} ∩
          goodInf) := by
      rw [show trunc ⁻¹' {sFin | gsiDecode (gsiControlPolicy m k t) hk (msg, sFin) ≠ msg} ∩
          goodInf =
          trunc ⁻¹' {sFin | gsiDecode (gsiControlPolicy m k t) hk (msg, sFin) ≠ msg} \ goodInfᶜ by
        ext s; simp]
      have hgood_null : μk goodInfᶜ = 0 := ae_iff.mp hgood_ae
      simp only [Measure.real]; rw [measure_sdiff_null hgood_null]
    have hlaw_real : μk.real {s | (t : ℝ) <
        directedLastPassageTime (finGridGeometricWeights (gridServiceWaits m k s)) m k} =
        (Measure.pi fun _ : Fin m × Fin k ↦ geometricMeasure p).real
          {g | (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k} :=
      congrArg ENNReal.toReal <| (hasLaw_gridServiceWaits hp m k).measure_eq
        (p := fun g : Fin m × Fin k → ℕ ↦
          (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k)
        MeasurableSet.of_discrete
    exact (hinter_eq.symm ▸ measureReal_mono hsub).trans_eq hlaw_real
  rw [gsiErrorProb_eq_avg]
  calc (2 ^ m : ℝ)⁻¹ * ∑ msg : Fin (2 ^ m),
        (linkStateMeasure k t (fun _ ↦ ε)).real
          {sFin | gsiDecode (gsiControlPolicy m k t) hk (msg, sFin) ≠ msg}
      ≤ (2 ^ m : ℝ)⁻¹ * ∑ _msg : Fin (2 ^ m),
          (Measure.pi fun _ : Fin m × Fin k ↦ geometricMeasure p).real
            {g | (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k} :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun msg _ ↦ hmsg msg) (by positivity)
    _ = (Measure.pi fun _ : Fin m × Fin k ↦ geometricMeasure p).real
          {g | (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k} := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-! ### GSI Information-Velocity Achievability (`\label{thm: gsi}`) -/

/-- Macroscopic LPP asymptotic delay ratio `geometricLPPShape ε γ = (1 + 2√(ε γ) + γ) / (1 - ε)`
for the GSI-control FIFO queueing scheme. -/
noncomputable def gsiLPPShape (ε γ : ℝ) : ℝ := geometricLPPShape ε γ

/-- Unfolding equation for `gsiLPPShape`. -/
theorem gsiLPPShape_def (ε γ : ℝ) :
    gsiLPPShape ε γ = (1 + 2 * Real.sqrt (ε * γ) + γ) / (1 - ε) := geometricLPPShape_def ε γ

private theorem gsiErrorProb_zero_le_of_add_sub_one_le {m k t : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    (hle : m + k - 1 ≤ t) :
    gsiErrorProb m k t hk (fun _ ↦ 0) (gsiControlPolicy m k t) = 0 := by
  refine le_antisymm ?_ (gsiErrorProb_nonneg m k t hk _ _)
  refine (gsiErrorProb_gsiControlPolicy_le hm hk le_rfl zero_lt_one).trans ?_
  have hp1 : (⟨1 - (0 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 1 := by ext; norm_num
  rw [hp1]
  let ν : Measure (Fin m × Fin k → ℕ) := Measure.pi fun _ : Fin m × Fin k ↦ geometricMeasure 1
  have hpi_zero : ν {(0 : Fin m × Fin k → ℕ)} = 1 := by
    rw [Measure.pi_singleton]; simp [TauCeti.Probability.geometricMeasure_one]
  have hnull : (0 : Fin m × Fin k → ℕ) ∉
      {g | (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k} := by
    simp only [Set.mem_ofPred_eq, not_lt]
    have hcongr : directedLastPassageTime (finGridGeometricWeights (0 : Fin m × Fin k → ℕ)) m k =
        directedLastPassageTime (fun _ _ ↦ (1 : ℝ)) m k :=
      directedLastPassageTime_congr_box m k fun a b ha1 ham hb1 hbk ↦ by
        rw [finGridGeometricWeights_of_lt _ (by omega) (by omega)]; simp
    rw [hcongr, directedLastPassageTime_const_one hm hk]; exact_mod_cast hle
  have hsub : {g : Fin m × Fin k → ℕ |
      (t : ℝ) < directedLastPassageTime (finGridGeometricWeights g) m k} ⊆
      ({(0 : Fin m × Fin k → ℕ)} : Set (Fin m × Fin k → ℕ))ᶜ :=
    fun g hg h0 ↦ by subst h0; exact hnull hg
  have hcompl0 : ν.real ({(0 : Fin m × Fin k → ℕ)}ᶜ) = 0 := by
    rw [measureReal_compl (MeasurableSet.singleton 0),
      show ν.real Set.univ = 1 by simp [ν, measureReal_def], measureReal_def, hpi_zero]; norm_num
  exact (measureReal_mono hsub).trans_eq hcompl0

private theorem le_infoVelocity_gsi_of_eventually_le_mul {m : ℕ → ℕ} {ε v : ℝ} {ξ : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hm1 : ∀ k, 1 ≤ m k)
    (hξ0 : ∀ᶠ (k : ℕ) in atTop, 0 < ξ k) (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0))
    (hach_data : ∀ u, 0 < u → u < v → ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧
      geometricLPPShape ε γ + δ < 1 / u ∧ (∀ᶠ (k : ℕ) in atTop, (m k : ℝ) ≤ γ * (k : ℝ))) :
    v ≤ infoVelocity true m (fun _ ↦ ε) ξ := by
  by_cases hv_le0 : v ≤ 0
  · exact hv_le0.trans (infoVelocity_nonneg true m (fun _ ↦ ε) ξ)
  push Not at hv_le0
  have hξ_half : ∀ᶠ (k : ℕ) in atTop, ξ k ≤ 1 / 2 :=
    (hξ_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  refine le_infoVelocity_of_eventually_minDelay_le true (Eventually.of_forall hm1)
    (fun _ ↦ hε1) hξ0 hξ_half fun u hu ↦ ?_
  let u' := max u (v / 2)
  have hu'_pos : 0 < u' := lt_of_lt_of_le (half_pos hv_le0) (le_max_right _ _)
  obtain ⟨γ, δ, hγ, hδ, hshape_lt, hm_le⟩ :=
    hach_data u' hu'_pos (max_lt hu (half_lt_self hv_le0))
  let s : ℝ := geometricLPPShape ε γ + δ
  have hs_pos : 0 < s := add_pos (geometricLPPShape_pos hε0 hε1 hγ.le) hδ
  let τ : ℕ → ℕ := fun k ↦ Nat.ceil ((k : ℝ) * s)
  have hmin_le : ∀ᶠ (k : ℕ) in atTop, ∀ hk : 0 < k,
      minDelay true (m k) k hk (fun _ ↦ ε) (ξ k) ≤ τ k := by
    by_cases hε_pos : 0 < ε
    · obtain ⟨hrate_pos, hldp⟩ :=
        tendsto_neg_log_prob_finGridGeometricWeights_ge_shape_add hε_pos hε1 hγ hδ
      let c₀ : ℝ := geometricLPPRate ε γ δ / 2
      let p : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
      let μ₀ := Measure.infinitePi fun _ : ℕ × ℕ ↦ geometricMeasure p
      have hW₀ := isIIDGeometricLPPWeights_infinitePi p
      have hldp_ev : ∀ᶠ (k : ℕ) in atTop,
          c₀ < -(1 / (k : ℝ)) * Real.log
            ((Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦
                geometricMeasure p).real
              {g | (k : ℝ) * s ≤ directedLastPassageTime (finGridGeometricWeights g)
                (Nat.floor (γ * (k : ℝ))) k}) :=
        hldp.eventually (lt_mem_nhds (half_lt_self hrate_pos))
      have hlog_ev : ∀ᶠ (k : ℕ) in atTop, (1 / (k : ℝ)) * Real.log (1 / ξ k) < c₀ :=
        hξ_log.eventually (gt_mem_nhds (half_pos hrate_pos))
      refine ((((hm_le.and hξ0).and hlog_ev).and hldp_ev).and (eventually_ge_atTop 1)).mono
        fun k ⟨⟨⟨⟨hmk_le, hkξ0⟩, hklog⟩, hkldp⟩, hk1⟩ hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hM_le : m k ≤ Nat.floor (γ * (k : ℝ)) := Nat.le_floor hmk_le
      have herr_grid := gsiErrorProb_gsiControlPolicy_le (hm1 k) hk hε0 hε1 (t := τ k)
      have hmem_lpp := (hW₀.measureReal_directedLastPassageTime_mem (m k) k
        (S := Set.Ioi (τ k : ℝ)) measurableSet_Ioi).symm
      have hmem_grid := hW₀.measureReal_directedLastPassageTime_mem (Nat.floor (γ * (k : ℝ))) k
        (S := Set.Ici ((k : ℝ) * s)) measurableSet_Ici
      have hsub_lpp :
          {ω : ℕ × ℕ → ℕ | (τ k : ℝ) <
              directedLastPassageTime (canonicalGeometricLPPWeights ω) (m k) k} ⊆
            {ω | (k : ℝ) * s ≤ directedLastPassageTime (canonicalGeometricLPPWeights ω)
              (Nat.floor (γ * (k : ℝ))) k} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hceil : (k : ℝ) * s ≤ (τ k : ℝ) := Nat.le_ceil _
        have hmono := directedLastPassageTime_mono
          (fun a b _ _ ↦ canonicalGeometricLPPWeights_nonneg ω a b)
          (M₂ := Nat.floor (γ * (k : ℝ))) (N₂ := k) hM_le le_rfl
        linarith
      let Pgrid := (Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦
        geometricMeasure p).real
        {g | (k : ℝ) * s ≤ directedLastPassageTime (finGridGeometricWeights g)
          (Nat.floor (γ * (k : ℝ))) k}
      have hexp_k : Pgrid ≤ Real.exp (-c₀ * (k : ℝ)) := by
        by_cases hP0 : Pgrid ≤ 0
        · exact hP0.trans (Real.exp_pos _).le
        · push Not at hP0
          have hmul := mul_lt_mul_of_pos_right hkldp hk_pos
          rw [show (-(1 / (k : ℝ)) * Real.log Pgrid) * (k : ℝ) = -Real.log Pgrid by
            field_simp [hk_pos.ne']] at hmul
          simpa [Real.exp_log hP0] using (Real.exp_lt_exp.mpr
            (by linarith : Real.log Pgrid < -c₀ * (k : ℝ))).le
      have hξ_gt : Real.exp (-c₀ * (k : ℝ)) < ξ k := by
        have hmul := mul_lt_mul_of_pos_right hklog hk_pos
        rw [show (1 / (k : ℝ)) * Real.log (1 / ξ k) * (k : ℝ) = -Real.log (ξ k) by
          rw [one_div (ξ k), Real.log_inv]; field_simp [hk_pos.ne']] at hmul
        simpa [Real.exp_log hkξ0, neg_mul] using
          Real.exp_lt_exp.mpr (by linarith : -c₀ * (k : ℝ) < Real.log (ξ k))
      exact minDelay_true_le_of_lt hk (calc
        gsiErrorProb (m k) k (τ k) hk (fun _ ↦ ε) (gsiControlPolicy (m k) k (τ k))
          ≤ μ₀.real {ω | (τ k : ℝ) <
              directedLastPassageTime (canonicalGeometricLPPWeights ω) (m k) k} :=
            herr_grid.trans_eq hmem_lpp
        _ ≤ Pgrid := (measureReal_mono hsub_lpp).trans_eq hmem_grid
        _ ≤ Real.exp (-c₀ * (k : ℝ)) := hexp_k
        _ < ξ k := hξ_gt)
    · have hε_eq : ε = 0 := by linarith
      subst hε_eq
      refine ((hm_le.and hξ0).and (eventually_ge_atTop 1)).mono
        fun k ⟨⟨hmk_le, hkξ0⟩, hk1⟩ hk ↦ ?_
      have h1_plus_γ_lt : 1 + γ ≤ s := by dsimp [s]; rw [geometricLPPShape_zero_left]; linarith
      have hm_le_nat : m k + k - 1 ≤ τ k := by
        have hcast : ((m k + k - 1 : ℕ) : ℝ) ≤ (k : ℝ) * s := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hsub : ((m k + k - 1 : ℕ) : ℝ) = (m k : ℝ) + (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m k + k), Nat.cast_add, Nat.cast_one]
          rw [hsub]; nlinarith
        exact_mod_cast hcast.trans (Nat.le_ceil ((k : ℝ) * s))
      exact minDelay_true_le_of_lt hk
        ((gsiErrorProb_zero_le_of_add_sub_one_le (hm1 k) hk hm_le_nat).symm ▸ hkξ0)
  refine ⟨τ, hmin_le, ?_⟩
  have h1_ev : ∀ᶠ (k : ℕ) in atTop, 1 / (k : ℝ) ≤ 1 / u' - s :=
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.mpr hshape_lt))).mono
      fun _ hk ↦ hk.le
  refine (h1_ev.and (eventually_ge_atTop 1)).mono fun k ⟨hk1_ev, hk1⟩ ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  have hτ_pos : (0 : ℝ) < (τ k : ℝ) := lt_of_lt_of_le (mul_pos hk_pos hs_pos) (Nat.le_ceil _)
  have hdiv : (τ k : ℝ) / (k : ℝ) ≤ 1 / u' := by
    calc (τ k : ℝ) / (k : ℝ)
        ≤ ((k : ℝ) * s + 1) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hk_pos.le
      _ = s + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
      _ ≤ 1 / u' := by linarith
  rw [div_le_div_iff₀ hk_pos hu'_pos, one_mul] at hdiv
  exact (le_max_left _ _).trans ((le_div_iff₀ hτ_pos).mpr (by linarith))

/-- GSI achievability in the polynomial regime `0 ≤ ρ < 1`:
`1 - ε ≤ infoVelocity true m (fun _ ↦ ε) ξ` for `0 ≤ ε < 1` and `ξ_k = e^{-o(k)}`. -/
theorem le_infoVelocity_gsi_hom_poly {m : ℕ → ℕ} {ρ ε : ℝ} {ξ : ℕ → ℝ}
    (hm : IsPolyMsgScaling m ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hξ0 : ∀ᶠ (k : ℕ) in atTop, 0 < ξ k) (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    1 - ε ≤ infoVelocity true m (fun _ ↦ ε) ξ := by
  let _ := hρ0
  obtain ⟨h1m, _, c₂, _, _, hm_bd⟩ := isPolyMsgScaling_iff m ρ |>.mp hm
  refine le_infoVelocity_gsi_of_eventually_le_mul hε0 hε1 h1m hξ0 hξ_tend hξ_log fun u hu0 hu ↦ ?_
  have hinv_lt : 1 / (1 - ε) < 1 / u := one_div_lt_one_div_of_lt hu0 hu
  obtain ⟨γ, hshape_lt, hγ⟩ :=
    (((tendsto_geometricLPPShape_zero_right hε1).eventually (gt_mem_nhds hinv_lt)).and
      self_mem_nhdsWithin).exists
  have hγ_pos : 0 < γ := hγ
  have hpow_zero : Tendsto (fun k : ℕ ↦ c₂ * (k : ℝ) ^ (ρ - 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (((tendsto_rpow_neg_atTop (by linarith : 0 < -(ρ - 1))).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by simp)
  have hm_ev : ∀ᶠ (k : ℕ) in atTop, (m k : ℝ) ≤ γ * (k : ℝ) := by
    refine (((hm_bd.and (hpow_zero.eventually (gt_mem_nhds hγ_pos)))).and
      (eventually_ge_atTop 1)).mono fun k ⟨⟨⟨_, hup⟩, hsmall⟩, hk1⟩ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    have hrpow : (k : ℝ) ^ ρ = (k : ℝ) ^ (ρ - 1) * (k : ℝ) := by
      rw [← Real.rpow_add_one hk_pos.ne']; ring_nf
    calc (m k : ℝ) ≤ c₂ * (k : ℝ) ^ ρ := hup
      _ = (c₂ * (k : ℝ) ^ (ρ - 1)) * (k : ℝ) := by rw [hrpow]; ring
      _ ≤ γ * (k : ℝ) := mul_le_mul_of_nonneg_right hsmall.le hk_pos.le
  exact ⟨γ, (1 / u - geometricLPPShape ε γ) / 2, hγ_pos, half_pos (sub_pos.mpr hshape_lt),
    by linarith, hm_ev⟩

/-- GSI achievability in the constant message-size regime `1 ≤ m₀`:
`1 - ε ≤ infoVelocity true (fun _ ↦ m₀) (fun _ ↦ ε) ξ` for `0 ≤ ε < 1` and `ξ_k = e^{-o(k)}`. -/
theorem le_infoVelocity_gsi_hom_const {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {ε : ℝ} {ξ : ℕ → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hξ0 : ∀ᶠ (k : ℕ) in atTop, 0 < ξ k) (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    1 - ε ≤ infoVelocity true (fun _ ↦ m₀) (fun _ ↦ ε) ξ := by
  have hm_poly : IsPolyMsgScaling (fun _ ↦ m₀) 0 := by
    rw [isPolyMsgScaling_iff]
    refine ⟨fun _ ↦ hm₀, 1, (m₀ : ℝ), zero_lt_one, by exact_mod_cast hm₀,
      Eventually.of_forall fun _ ↦ ?_⟩
    simp only [Real.rpow_zero, mul_one]; exact ⟨by exact_mod_cast hm₀, le_rfl⟩
  exact le_infoVelocity_gsi_hom_poly hm_poly le_rfl zero_lt_one hε0 hε1 hξ0 hξ_tend hξ_log

/-- GSI achievability in the linear regime `α > 0`:
`(1 - ε) / (1 + 2 * √(α * ε) + α) ≤ infoVelocity true m (fun _ ↦ ε) ξ` for `0 ≤ ε < 1` and
`ξ_k = e^{-o(k)}`. -/
theorem le_infoVelocity_gsi_hom_linear {m : ℕ → ℕ} {α ε : ℝ} {ξ : ℕ → ℝ}
    (hm : IsLinearMsgScaling m α) (hα : 0 < α) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hξ0 : ∀ᶠ (k : ℕ) in atTop, 0 < ξ k) (hξ_tend : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    (1 - ε) / (1 + 2 * Real.sqrt (α * ε) + α) ≤ infoVelocity true m (fun _ ↦ ε) ξ := by
  have hshape_pos : 0 < geometricLPPShape ε α := geometricLPPShape_pos hε0 hε1 hα.le
  rw [show (1 - ε) / (1 + 2 * Real.sqrt (α * ε) + α) = 1 / geometricLPPShape ε α by
    rw [geometricLPPShape_def, mul_comm α ε, one_div_div]]
  refine le_infoVelocity_gsi_of_eventually_le_mul hε0 hε1 hm.one_le hξ0 hξ_tend hξ_log
    fun u hu0 hu ↦ ?_
  have hinv_lt : geometricLPPShape ε α < 1 / u := by
    have h := one_div_lt_one_div_of_lt hu0 hu; rwa [one_div_one_div] at h
  have hcont : ContinuousAt (geometricLPPShape ε) α :=
    (geometricLPPShape_continuousOn.continuousAt (x := (ε, α))
      ((isOpen_lt continuous_fst continuous_const).mem_nhds hε1)).comp
      (by fun_prop : Continuous fun γ : ℝ ↦ (ε, γ)).continuousAt
  have htend_gt : Tendsto (geometricLPPShape ε) (𝓝[>] α) (𝓝 (geometricLPPShape ε α)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  obtain ⟨γ, hshape_lt, hγ_gt⟩ :=
    ((htend_gt.eventually (gt_mem_nhds hinv_lt)).and self_mem_nhdsWithin).exists
  have hm_ev : ∀ᶠ (k : ℕ) in atTop, (m k : ℝ) ≤ γ * (k : ℝ) := by
    refine ((hm.tendsto_div.eventually (gt_mem_nhds (sub_pos.mpr hγ_gt))).and
      (eventually_ge_atTop 1)).mono fun k ⟨hdiv, hk1⟩ ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    rw [div_lt_iff₀ hk_pos] at hdiv; linarith
  exact ⟨γ, (1 / u - geometricLPPShape ε γ) / 2, hα.trans hγ_gt,
    half_pos (sub_pos.mpr hshape_lt), by linarith, hm_ev⟩

end Papers.arxiv_2604_13588
