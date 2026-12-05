
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "The Prime
   Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic",
   arXiv:2609.03896, https://arxiv.org/abs/2609.03896v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Basic Prime Clockwork and Online Prime Discovery

This module formalizes Section 2 (`sec:recursive-primes`) and Appendix A (`app:python`) of
Michael T. M. Emmerich, *The Prime Clockwork: A Dynamic Representation of Modular and
Multiplicative Arithmetic* (`arXiv:2609.03896v1`).

## Main declarations

- `twoHandStep`: the autonomous two-hand carry update `T_p(r, m)` (`eq:two-hand-update`).
- `twoHandTrajectory`, `secondsCounter`, `minutesCounter`: the seconds reading `R_p(n)` and
  minutes reading `M_p(n)` generated from `(0, 0)` by unit ticks (`eq:seconds-recursion`).
- `clock_division_identity`, `secondsCounter_eq_mod`, `minutesCounter_eq_div`: the Euclidean
  clock identity `n = p * M_p(n) + R_p(n)` (`eq:clock-division`).
- `valuationReadout`: the local history-lookup valuation readout `V_p(n)`
  (`eq:valuation-recursion`), proved equal to `n.factorization p` (`eq:valuation-readout`)
  and the divisibility-depth sum (`eq:valuation-depth`).
- `valuationVector`: the prime-indexed valuation vector `V(n) : Nat.Primes →₀ ℕ`.
- `OnlineClockwork`, `onlineStep`, `runOnlineClockwork`: the division-free recursively growing
  online clock array (`eq:recursive-install`, `app:python`).
- `smaller_prime_factor`: every composite `n > 1` has a prime factor `p < n`
  (`lem:smaller-prime-factor`).
- `prime_discovery_iff`: at time `n > 1`, the online clockwork installs a new clock if and only
  if `n` is prime (`prop:prime-discovery`).

## Source correspondence

- Equations `(1)`–`(6)`: `eq:two-hand-update`, `eq:clock-division`, `eq:seconds-recursion`,
  `eq:valuation-readout`, `eq:valuation-recursion`, `eq:recursive-install`.
- Lemma `lem:smaller-prime-factor` (`prime_clockwork_arxiv_v33__4_.tex:335-338`).
- Proposition `prop:prime-discovery` (`prime_clockwork_arxiv_v33__4_.tex:344-347`).
- Appendix `app:python` (`prime_clockwork_arxiv_v33__4_.tex:1092-1151`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03896

/-- One unit tick of the autonomous two-hand `p`-clock (`eq:two-hand-update`): advances the
seconds counter `r` modulo `p` and carries one unit to the minutes counter `m` on reset. -/
def twoHandStep (p : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  if state.1 + 1 < p then (state.1 + 1, state.2) else (0, state.2 + 1)

theorem twoHandStep_def (p : ℕ) (state : ℕ × ℕ) :
    twoHandStep p state =
      if state.1 + 1 < p then (state.1 + 1, state.2) else (0, state.2 + 1) :=
  rfl

@[simp]
theorem twoHandStep_of_lt {p r m : ℕ} (h : r + 1 < p) :
    twoHandStep p (r, m) = (r + 1, m) := by
  simp [twoHandStep, h]

@[simp]
theorem twoHandStep_of_eq {p m : ℕ} (hp : 1 ≤ p) :
    twoHandStep p (p - 1, m) = (0, m + 1) := by
  have h : ¬ (p - 1 + 1 < p) := by omega
  simp [twoHandStep, h]

/-- The trajectory `(R_p(n), M_p(n))` of a `p`-clock starting from `(0, 0)` at `n = 0` and
iterating `twoHandStep p` (`eq:seconds-recursion`). -/
def twoHandTrajectory (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => twoHandStep p (twoHandTrajectory p n)

@[simp]
theorem twoHandTrajectory_zero (p : ℕ) : twoHandTrajectory p 0 = (0, 0) :=
  rfl

@[simp]
theorem twoHandTrajectory_succ (p n : ℕ) :
    twoHandTrajectory p (n + 1) = twoHandStep p (twoHandTrajectory p n) :=
  rfl

/-- The cyclic seconds reading `R_p(n)` of a `p`-clock at integer time `n`. -/
def secondsCounter (p n : ℕ) : ℕ :=
  (twoHandTrajectory p n).1

/-- The elapsed-cycle minutes reading `M_p(n)` of a `p`-clock at integer time `n`. -/
def minutesCounter (p n : ℕ) : ℕ :=
  (twoHandTrajectory p n).2

theorem secondsCounter_def (p n : ℕ) : secondsCounter p n = (twoHandTrajectory p n).1 :=
  rfl

theorem minutesCounter_def (p n : ℕ) : minutesCounter p n = (twoHandTrajectory p n).2 :=
  rfl

@[simp]
theorem secondsCounter_zero (p : ℕ) : secondsCounter p 0 = 0 :=
  rfl

@[simp]
theorem minutesCounter_zero (p : ℕ) : minutesCounter p 0 = 0 :=
  rfl

/-- A `p`-clock rings at time `n` when its seconds counter is at `0`. -/
def clockRings (p n : ℕ) : Prop :=
  secondsCounter p n = 0

@[simp]
theorem clockRings_iff (p n : ℕ) : clockRings p n ↔ secondsCounter p n = 0 :=
  Iff.rfl

instance (p n : ℕ) : Decidable (clockRings p n) :=
  inferInstanceAs (Decidable (secondsCounter p n = 0))

/-- For `p ≥ 2`, the seconds counter stays strictly below `p` and `n = p * M_p(n) + R_p(n)`
(`eq:clock-division`). -/
theorem secondsCounter_lt_and_division {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    secondsCounter p n < p ∧ n = p * minutesCounter p n + secondsCounter p n := by
  induction n with
  | zero =>
    simp only [secondsCounter_zero, minutesCounter_zero, mul_zero, add_zero, and_true]
    omega
  | succ n ih =>
    rcases ih with ⟨hr, hdiv⟩
    simp only [secondsCounter, minutesCounter, twoHandTrajectory_succ, twoHandStep_def] at hr hdiv ⊢
    split_ifs with hlt
    · simp only at hdiv ⊢
      exact ⟨hlt, by omega⟩
    · have heq : (twoHandTrajectory p n).1 + 1 = p := by omega
      simp only at hdiv ⊢
      refine ⟨by omega, ?_⟩
      calc
        n + 1 = p * (twoHandTrajectory p n).2 + ((twoHandTrajectory p n).1 + 1) := by omega
        _ = p * (twoHandTrajectory p n).2 + p := by rw [heq]
        _ = p * ((twoHandTrajectory p n).2 + 1) + 0 := by ring

/-- Upper bound `R_p(n) < p` for every period `p ≥ 2`. -/
theorem secondsCounter_lt {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : secondsCounter p n < p :=
  (secondsCounter_lt_and_division hp n).1

/-- The clock division identity `n = p * M_p(n) + R_p(n)` (`eq:clock-division`). -/
theorem clock_division_identity {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    n = p * minutesCounter p n + secondsCounter p n :=
  (secondsCounter_lt_and_division hp n).2

/-- The seconds reading equals `n % p` (`eq:clock-division`). -/
theorem secondsCounter_eq_mod {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    secondsCounter p n = n % p := by
  have hdiv := clock_division_identity hp n
  have hlt := secondsCounter_lt hp n
  conv_rhs => rw [hdiv]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- The minutes reading equals `n / p` (`eq:clock-division`). -/
theorem minutesCounter_eq_div {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    minutesCounter p n = n / p := by
  have hp0 : 0 < p := by omega
  have hdiv := clock_division_identity hp n
  have hlt := secondsCounter_lt hp n
  conv_rhs => rw [hdiv]
  rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hlt, add_zero]

/-- At `n = p` (`p ≥ 2`), the `p`-clock stands at `(R_p(p), M_p(p)) = (0, 1)`. -/
@[simp]
theorem secondsCounter_self {p : ℕ} (hp : 2 ≤ p) : secondsCounter p p = 0 := by
  rw [secondsCounter_eq_mod hp, Nat.mod_self]

@[simp]
theorem minutesCounter_self {p : ℕ} (hp : 2 ≤ p) : minutesCounter p p = 1 := by
  rw [minutesCounter_eq_div hp, Nat.div_self (by omega)]

/-- A `p`-clock (`p ≥ 2`) rings at time `n` if and only if `p ∣ n`. -/
theorem clockRings_iff_dvd {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : clockRings p n ↔ p ∣ n := by
  rw [clockRings_iff, secondsCounter_eq_mod hp, Nat.dvd_iff_mod_eq_zero]

/-- When `p ≥ 2`, `n > 1`, and `R_p(n) = 0`, the minutes address satisfies `1 ≤ M_p(n) < n`. -/
theorem minutesCounter_pos_and_lt {p n : ℕ} (hp : 2 ≤ p) (hn : 1 < n) (hr : clockRings p n) :
    1 ≤ minutesCounter p n ∧ minutesCounter p n < n := by
  have hdiv := clock_division_identity hp n
  rw [clockRings_iff] at hr
  rw [hr, add_zero] at hdiv
  constructor
  · by_contra hm
    simp only [not_le, Nat.lt_one_iff] at hm
    rw [hm, mul_zero] at hdiv
    omega
  · nlinarith

/-- The valuation readout `V_p(n)` computed locally from ring events, the minutes address
`M_p(n)`, and earlier valuation history (`eq:valuation-recursion`). -/
def valuationReadout (p : ℕ) : ℕ → ℕ
  | n =>
    if h : 2 ≤ p ∧ 1 < n ∧ secondsCounter p n = 0 then
      have : minutesCounter p n < n := (minutesCounter_pos_and_lt h.1 h.2.1 h.2.2).2
      1 + valuationReadout p (minutesCounter p n)
    else
      0
termination_by n => n

@[simp]
theorem valuationReadout_zero (p : ℕ) : valuationReadout p 0 = 0 := by
  rw [valuationReadout]
  simp

@[simp]
theorem valuationReadout_one (p : ℕ) : valuationReadout p 1 = 0 := by
  rw [valuationReadout]
  simp

theorem valuationReadout_of_lt {p n : ℕ} (hp : 2 ≤ p) (hn : n < p) :
    valuationReadout p n = 0 := by
  rw [valuationReadout]
  split_ifs with h
  · rcases h with ⟨_, hn1, hr⟩
    rw [secondsCounter_eq_mod hp, Nat.mod_eq_of_lt hn] at hr
    omega
  · rfl

theorem valuationReadout_of_not_rings {p n : ℕ} (hr : secondsCounter p n ≠ 0) :
    valuationReadout p n = 0 := by
  rw [valuationReadout]
  simp [hr]

theorem valuationReadout_of_rings {p n : ℕ} (hp : 2 ≤ p) (hn : 1 < n)
    (hr : secondsCounter p n = 0) :
    valuationReadout p n = 1 + valuationReadout p (minutesCounter p n) := by
  rw [valuationReadout]
  simp [hp, hn, hr]

/-- For every prime `p` and positive integer `n`, the recursive readout `V_p(n)` coincides with
the `p`-adic exponent `n.factorization p` (`eq:valuation-readout`). -/
theorem valuationReadout_eq_factorization {p : ℕ} (hp : p.Prime) :
    ∀ {n : ℕ}, 0 < n → valuationReadout p n = n.factorization p
  | n, hn => by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
    · simp
    · by_cases hr : secondsCounter p n = 0
      · have hp2 : 2 ≤ p := hp.two_le
        have hm := minutesCounter_pos_and_lt hp2 hn1 hr
        have hdiv : n = p * minutesCounter p n := by
          have := clock_division_identity hp2 n
          omega
        rw [valuationReadout_of_rings hp2 hn1 hr,
          valuationReadout_eq_factorization hp (Nat.succ_le_iff.mp hm.1)]
        conv_rhs => rw [hdiv]
        rw [Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
          hp.factorization_self, add_comm]
      · rw [valuationReadout_of_not_rings hr]
        have hndvd : ¬ p ∣ n := by
          rwa [← clockRings_iff_dvd hp.two_le, clockRings_iff]
        exact (Nat.factorization_eq_zero_of_not_dvd hndvd).symm
termination_by n => n

/-- The divisibility-depth formula `V_p(n) = ∑_{k ∈ Icc 1 n} 1_{p^k ∣ n}` (`eq:valuation-depth`). -/
theorem valuationReadout_eq_sum_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    valuationReadout p n =
      ∑ k ∈ Finset.Icc 1 n, if p ^ k ∣ n then 1 else 0 := by
  rw [valuationReadout_eq_factorization hp hn, Finset.sum_boole]
  have hset : (Finset.Icc 1 n).filter (fun k ↦ p ^ k ∣ n) = Finset.Icc 1 (n.factorization p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hdvd⟩
      refine ⟨hk1, ?_⟩
      rwa [← hp.pow_dvd_iff_le_factorization hn.ne']
    · rintro ⟨hk1, hkle⟩
      have hdvd : p ^ k ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr hkle
      have hle : p ^ k ≤ n := Nat.le_of_dvd hn hdvd
      have hklt : k < p ^ k := Nat.lt_pow_self hp.one_lt
      exact ⟨⟨hk1, by omega⟩, hdvd⟩
  simp only [hset, Nat.card_Icc, Nat.cast_id]
  omega

/-- The prime-indexed valuation vector `V(n) : Nat.Primes →₀ ℕ` (`eq:valuation-readout`). -/
noncomputable def valuationVector (n : ℕ) : Nat.Primes →₀ ℕ :=
  n.factorization.comapDomain Subtype.val Subtype.val_injective.injOn

@[simp]
theorem valuationVector_apply (n : ℕ) (p : Nat.Primes) :
    valuationVector n p = n.factorization p.1 :=
  rfl

theorem valuationVector_apply_eq_readout {n : ℕ} (hn : 0 < n) (p : Nat.Primes) :
    valuationVector n p = valuationReadout p.1 n :=
  (valuationReadout_eq_factorization p.2 hn).symm

@[simp]
theorem valuationVector_zero : valuationVector 0 = 0 := by
  ext p
  simp

@[simp]
theorem valuationVector_one : valuationVector 1 = 0 := by
  ext p
  simp

/-- Lemma (`lem:smaller-prime-factor`): if `n > 1` is composite (not prime), then some prime
`p < n` divides `n`. -/
theorem smaller_prime_factor {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime) :
    ∃ p : ℕ, p.Prime ∧ p < n ∧ p ∣ n := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  refine ⟨p, hp, ?_, hdvd⟩
  have hle : p ≤ n := Nat.le_of_dvd (by omega) hdvd
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact absurd hp hcomp
  · exact hlt

/-- Active state of the division-free recursively growing prime clockwork at step `time`
(`sec:recursive-primes`, `app:python`). -/
@[ext]
structure OnlineClockwork where
  /-- Current integer time (`time ≥ 1`). -/
  time : ℕ
  /-- Discovered clock periods in discovery order. -/
  periods : List ℕ
  /-- Maintained seconds counter `R_p(time)` for each period `p`. -/
  seconds : ℕ → ℕ
  /-- Maintained minutes counter `M_p(time)` for each period `p`. -/
  minutes : ℕ → ℕ
  /-- Stored local valuation history `H_p(j) = V_p(j)` for each period `p` and time `j`. -/
  history : ℕ → ℕ → ℕ

/-- Initial configuration of the online prime clockwork at time `1`: no clocks installed. -/
def OnlineClockwork.init : OnlineClockwork where
  time := 1
  periods := []
  seconds := fun _ ↦ 0
  minutes := fun _ ↦ 0
  history := fun _ _ ↦ 0

/-- Next period list after one unit tick of `c`. -/
def onlineNextPeriods (c : OnlineClockwork) : List ℕ :=
  if 1 < c.time + 1 ∧
      c.periods.all (fun p ↦ (twoHandStep p (c.seconds p, c.minutes p)).1 != 0) then
    c.periods ++ [c.time + 1]
  else
    c.periods

/-- Next seconds reading for period `p` after one unit tick of `c`. -/
def onlineNextSeconds (c : OnlineClockwork) (p : ℕ) : ℕ :=
  if p ∈ c.periods then (twoHandStep p (c.seconds p, c.minutes p)).1 else 0

/-- Next minutes reading for period `p` after one unit tick of `c`. -/
def onlineNextMinutes (c : OnlineClockwork) (p : ℕ) : ℕ :=
  if p ∈ c.periods then (twoHandStep p (c.seconds p, c.minutes p)).2
  else if p = c.time + 1 ∧ 1 < c.time + 1 ∧
      c.periods.all (fun q ↦ (twoHandStep q (c.seconds q, c.minutes q)).1 != 0) then 1
  else 0

/-- Single unit step `n ↦ n + 1` of the online prime clockwork (`eq:recursive-install`,
`app:python`), using only increment, comparison, reset, carry, and local history lookup. -/
def onlineStep (c : OnlineClockwork) : OnlineClockwork where
  time := c.time + 1
  periods := onlineNextPeriods c
  seconds := onlineNextSeconds c
  minutes := onlineNextMinutes c
  history p j :=
    if j = c.time + 1 then
      if p ∈ onlineNextPeriods c then
        if onlineNextSeconds c p = 0 then 1 + c.history p (onlineNextMinutes c p) else 0
      else
        0
    else
      c.history p j

/-- Run the online prime clockwork for `k` unit steps from time `1`, reaching time `k + 1`. -/
def runOnlineClockwork : ℕ → OnlineClockwork
  | 0 => OnlineClockwork.init
  | k + 1 => onlineStep (runOnlineClockwork k)

/-- Predicate asserting that the online clockwork installs a new clock during the transition into
time `n` (`n ≥ 2`). -/
def installsClockAt (n : ℕ) : Prop :=
  2 ≤ n ∧ (runOnlineClockwork (n - 1)).periods.length =
    (runOnlineClockwork (n - 2)).periods.length + 1

/-- Invariant satisfied by `runOnlineClockwork k` at time `n = k + 1`:
1. `time = k + 1`;
2. `periods` is the list of primes `≤ k + 1` in increasing order;
3. For every `p ∈ periods`, `(seconds p, minutes p) = twoHandTrajectory p (k + 1)`;
4. For every `p ∈ periods` and `1 ≤ j ≤ k + 1`, `history p j = valuationReadout p j`;
5. For every `p ∉ periods` and any `j`, `history p j = 0`. -/
theorem runOnlineClockwork_invariant (k : ℕ) :
    let c := runOnlineClockwork k
    c.time = k + 1 ∧
      (∀ p : ℕ, p ∈ c.periods ↔ p.Prime ∧ p ≤ k + 1) ∧
      c.periods.Pairwise (· < ·) ∧
      (∀ p ∈ c.periods, c.seconds p = secondsCounter p (k + 1) ∧
        c.minutes p = minutesCounter p (k + 1)) ∧
      (∀ p ∈ c.periods, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → c.history p j = valuationReadout p j) ∧
      (∀ p ∉ c.periods, ∀ j : ℕ, c.history p j = 0) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun p ↦ ⟨by simp [runOnlineClockwork, OnlineClockwork.init], fun ⟨hp, hp1⟩ ↦ ?_⟩,
      by simp [runOnlineClockwork, OnlineClockwork.init],
      by simp [runOnlineClockwork, OnlineClockwork.init],
      by simp [runOnlineClockwork, OnlineClockwork.init],
      by simp [runOnlineClockwork, OnlineClockwork.init]⟩
    have := hp.two_le
    omega
  | succ k ih =>
    rcases ih with ⟨htime, hmem, hpair, hhands, hhist, hhist0⟩
    set c := runOnlineClockwork k
    set n' := k + 2
    have htime' : c.time + 1 = n' := by omega
    have hadv : ∀ p ∈ c.periods,
        twoHandStep p (c.seconds p, c.minutes p) = twoHandTrajectory p n' := by
      intro p hp
      rcases hhands p hp with ⟨hs, hm⟩
      have htraj : twoHandTrajectory p n' = twoHandStep p (twoHandTrajectory p (k + 1)) := rfl
      rw [htraj]
      congr 1
      ext <;> simp [hs, hm, secondsCounter_def, minutesCounter_def]
    have hring_iff : c.periods.all (fun p ↦ (twoHandStep p (c.seconds p, c.minutes p)).1 != 0) =
        true ↔ n'.Prime := by
      simp only [List.all_eq_true, bne_iff_ne, ne_eq]
      constructor
      · intro hall
        by_contra hcomp
        obtain ⟨p, hp, hplt, hdvd⟩ := smaller_prime_factor (by omega : 1 < n') hcomp
        have hp_mem : p ∈ c.periods := (hmem p).mpr ⟨hp, by omega⟩
        have hstep := hall p hp_mem
        rw [hadv p hp_mem] at hstep
        exact hstep ((clockRings_iff_dvd hp.two_le n').mpr hdvd)
      · intro hn'_prime p hp_mem
        rw [hadv p hp_mem]
        obtain ⟨hp_prime, hp_le⟩ := (hmem p).mp hp_mem
        intro hr0
        have hdvd : p ∣ n' := (clockRings_iff_dvd hp_prime.two_le n').mp hr0
        rcases hn'_prime.eq_one_or_self_of_dvd p hdvd with rfl | rfl
        · exact hp_prime.ne_one rfl
        · omega
    have hnoRing_eq :
        (1 < c.time + 1 ∧
          c.periods.all (fun p ↦ (twoHandStep p (c.seconds p, c.minutes p)).1 != 0) = true) ↔
        n'.Prime := by
      rw [htime', hring_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    have hperiods' : onlineNextPeriods c =
        if n'.Prime then c.periods ++ [n'] else c.periods := by
      simp only [onlineNextPeriods]
      split_ifs with h1 h2 h3
      · rw [htime']
      · exact False.elim (h2 (hnoRing_eq.mp h1))
      · exact False.elim (h1 (hnoRing_eq.mpr h3))
      · rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (onlineStep c).time = n'
      simp only [onlineStep, htime']
    · intro p
      change p ∈ onlineNextPeriods c ↔ p.Prime ∧ p ≤ n'
      rw [hperiods']
      split_ifs with hn'_prime
      · simp only [List.mem_append, List.mem_singleton, hmem]
        constructor
        · rintro (⟨hp, hp_le⟩ | rfl)
          · exact ⟨hp, by omega⟩
          · exact ⟨hn'_prime, le_rfl⟩
        · rintro ⟨hp, hp_le⟩
          rcases eq_or_lt_of_le hp_le with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hp, by omega⟩
      · rw [hmem]
        constructor
        · rintro ⟨hp, hp_le⟩
          exact ⟨hp, by omega⟩
        · rintro ⟨hp, hp_le⟩
          rcases eq_or_lt_of_le hp_le with rfl | hlt
          · exact absurd hp hn'_prime
          · exact ⟨hp, by omega⟩
    · change (onlineNextPeriods c).Pairwise (· < ·)
      rw [hperiods']
      split_ifs with hn'_prime
      · rw [List.pairwise_append]
        refine ⟨hpair, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
        rw [List.mem_singleton] at hq
        subst hq
        have hp_le := ((hmem p).mp hp).2
        omega
      · exact hpair
    · intro p hp
      change p ∈ onlineNextPeriods c at hp
      have hp_prime : p.Prime := by
        rw [hperiods'] at hp
        split_ifs at hp with hn'_prime
        · simp only [List.mem_append, List.mem_singleton, hmem] at hp
          rcases hp with ⟨h, _⟩ | rfl <;> assumption
        · exact ((hmem p).mp hp).1
      by_cases hp_old : p ∈ c.periods
      · have hadvp := hadv p hp_old
        change onlineNextSeconds c p = secondsCounter p n' ∧
          onlineNextMinutes c p = minutesCounter p n'
        simp only [onlineNextSeconds, onlineNextMinutes, hp_old, ↓reduceIte]
        exact ⟨congrArg Prod.fst hadvp, congrArg Prod.snd hadvp⟩
      · rw [hperiods'] at hp
        split_ifs at hp with hn'_prime
        · simp only [List.mem_append, List.mem_singleton, hp_old, false_or] at hp
          subst hp
          have hcond : 1 < c.time + 1 ∧
              c.periods.all (fun q ↦ (twoHandStep q (c.seconds q, c.minutes q)).1 != 0) = true :=
            hnoRing_eq.mpr hn'_prime
          change onlineNextSeconds c n' = secondsCounter n' n' ∧
            onlineNextMinutes c n' = minutesCounter n' n'
          simp only [onlineNextSeconds, onlineNextMinutes, hp_old, ↓reduceIte, htime', hcond]
          exact ⟨(secondsCounter_self hn'_prime.two_le).symm,
            (minutesCounter_self hn'_prime.two_le).symm⟩
        · exact absurd hp hp_old
    · intro p hp j hj1 hjk
      change p ∈ onlineNextPeriods c at hp
      have hp_prime : p.Prime := by
        rw [hperiods'] at hp
        split_ifs at hp with hn'_prime
        · simp only [List.mem_append, List.mem_singleton, hmem] at hp
          rcases hp with ⟨h, _⟩ | rfl <;> assumption
        · exact ((hmem p).mp hp).1
      rcases eq_or_lt_of_le hjk with rfl | hjlt
      · have hs_eq : onlineNextSeconds c p = secondsCounter p n' := by
          by_cases hp_old : p ∈ c.periods
          · simp only [onlineNextSeconds, hp_old, ↓reduceIte]
            exact congrArg Prod.fst (hadv p hp_old)
          · rw [hperiods'] at hp
            split_ifs at hp with hn'_prime
            · simp only [List.mem_append, List.mem_singleton, hp_old, false_or] at hp
              subst hp
              simp only [onlineNextSeconds, hp_old, ↓reduceIte]
              exact (secondsCounter_self hn'_prime.two_le).symm
            · exact absurd hp hp_old
        have hm_eq : onlineNextMinutes c p = minutesCounter p n' := by
          by_cases hp_old : p ∈ c.periods
          · simp only [onlineNextMinutes, hp_old, ↓reduceIte]
            exact congrArg Prod.snd (hadv p hp_old)
          · rw [hperiods'] at hp
            split_ifs at hp with hn'_prime
            · simp only [List.mem_append, List.mem_singleton, hp_old, false_or] at hp
              subst hp
              have hcond : 1 < c.time + 1 ∧
                  c.periods.all
                    (fun q ↦ (twoHandStep q (c.seconds q, c.minutes q)).1 != 0) =
                    true :=
                hnoRing_eq.mpr hn'_prime
              simp only [onlineNextMinutes, hp_old, ↓reduceIte, htime', hcond]
              exact (minutesCounter_self hn'_prime.two_le).symm
            · exact absurd hp hp_old
        change (onlineStep c).history p n' = valuationReadout p n'
        simp only [onlineStep, htime', ↓reduceIte, hp, hs_eq, hm_eq]
        by_cases hr0 : secondsCounter p n' = 0
        · simp only [hr0, ↓reduceIte]
          rw [valuationReadout_of_rings hp_prime.two_le (by omega) hr0]
          have hm_bounds := minutesCounter_pos_and_lt hp_prime.two_le (by omega) hr0
          by_cases hp_old : p ∈ c.periods
          · rw [hhist p hp_old (minutesCounter p n') hm_bounds.1 (by omega)]
          · rw [hperiods'] at hp
            split_ifs at hp with hn'_prime
            · simp only [List.mem_append, List.mem_singleton, hp_old, false_or] at hp
              subst hp
              rw [minutesCounter_self hn'_prime.two_le, valuationReadout_one, hhist0 n' hp_old 1]
            · exact absurd hp hp_old
        · simp only [hr0, ↓reduceIte]
          exact (valuationReadout_of_not_rings hr0).symm
      · change (onlineStep c).history p j = valuationReadout p j
        have hj_ne : j ≠ c.time + 1 := by omega
        simp only [onlineStep, hj_ne, ↓reduceIte]
        by_cases hp_old : p ∈ c.periods
        · exact hhist p hp_old j hj1 (by omega)
        · rw [hperiods'] at hp
          split_ifs at hp with hn'_prime
          · simp only [List.mem_append, List.mem_singleton, hp_old, false_or] at hp
            subst hp
            rw [valuationReadout_of_lt hp_prime.two_le (by omega), hhist0 n' hp_old j]
          · exact absurd hp hp_old
    · intro p hp_not_mem j
      change p ∉ onlineNextPeriods c at hp_not_mem
      have hp_not_old : p ∉ c.periods := by
        intro hp_old
        apply hp_not_mem
        rw [hperiods']
        split_ifs
        · exact List.mem_append_left _ hp_old
        · exact hp_old
      change (onlineStep c).history p j = 0
      by_cases hj : j = c.time + 1
      · simp only [onlineStep, hj, ↓reduceIte, hp_not_mem]
      · simp only [onlineStep, hj, ↓reduceIte]
        exact hhist0 p hp_not_old j

/-- Proposition (`prop:prime-discovery`): at time `n > 1`, the recursively grown clockwork
installs a new clock if and only if `n` is prime. -/
theorem prime_discovery_iff {n : ℕ} (hn : 1 < n) : installsClockAt n ↔ n.Prime := by
  have hn2 : 2 ≤ n := hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hstep := runOnlineClockwork_invariant k
  rcases hstep with ⟨htime, hmem, _, hhands, _, _⟩
  set c := runOnlineClockwork k
  have hring_iff : c.periods.all (fun p ↦ (twoHandStep p (c.seconds p, c.minutes p)).1 != 0) =
      true ↔ (k + 2).Prime := by
    simp only [List.all_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro hall
      by_contra hcomp
      obtain ⟨p, hp, hplt, hdvd⟩ := smaller_prime_factor (by omega : 1 < k + 2) hcomp
      have hp_mem : p ∈ c.periods := (hmem p).mpr ⟨hp, by omega⟩
      have hstep' := hall p hp_mem
      rcases hhands p hp_mem with ⟨hs, hm⟩
      have hadv : twoHandStep p (c.seconds p, c.minutes p) = twoHandTrajectory p (k + 2) := by
        change twoHandStep p (c.seconds p, c.minutes p) =
          twoHandStep p (twoHandTrajectory p (k + 1))
        congr 1
        ext <;> dsimp only <;> assumption
      rw [hadv] at hstep'
      exact hstep' ((clockRings_iff_dvd hp.two_le (k + 2)).mpr hdvd)
    · intro hn'_prime p hp_mem
      rcases hhands p hp_mem with ⟨hs, hm⟩
      have hadv : twoHandStep p (c.seconds p, c.minutes p) = twoHandTrajectory p (k + 2) := by
        change twoHandStep p (c.seconds p, c.minutes p) =
          twoHandStep p (twoHandTrajectory p (k + 1))
        congr 1
        ext <;> dsimp only <;> assumption
      rw [hadv]
      obtain ⟨hp_prime, hp_le⟩ := (hmem p).mp hp_mem
      intro hr0
      have hdvd : p ∣ k + 2 := (clockRings_iff_dvd hp_prime.two_le (k + 2)).mp hr0
      rcases hn'_prime.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · exact hp_prime.ne_one rfl
      · omega
  have hnoRing_eq :
      (1 < c.time + 1 ∧
        c.periods.all (fun p ↦ (twoHandStep p (c.seconds p, c.minutes p)).1 != 0) = true) ↔
      (k + 2).Prime := by
    rw [htime, hring_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have hp1 : (runOnlineClockwork (k + 1)).periods =
      if (k + 2).Prime then c.periods ++ [k + 2] else c.periods := by
    change onlineNextPeriods c = _
    simp only [onlineNextPeriods]
    split_ifs with h1' h2' h3'
    · rw [htime]
    · exact False.elim (h2' (hnoRing_eq.mp h1'))
    · exact False.elim (h1' (hnoRing_eq.mpr h3'))
    · rfl
  have hsub1 : k + 2 - 1 = k + 1 := by omega
  have hsub2 : k + 2 - 2 = k := by omega
  simp only [installsClockAt, hn2, true_and, hsub1, hsub2]
  change (runOnlineClockwork (k + 1)).periods.length = c.periods.length + 1 ↔ (k + 2).Prime
  rw [hp1]
  split_ifs with hprime
  · simp [hprime]
  · simp [hprime]

/-- Concrete check on the `3`-clock trajectory (`n = 3, 6, 9, 27`) and first 15 online steps
(`fig:first-fifteen-trajectories`, `app:tables`). -/
theorem clockwork_benchmark_values :
    (secondsCounter 3 3, minutesCounter 3 3, valuationReadout 3 3) = (0, 1, 1) ∧
    (secondsCounter 3 6, minutesCounter 3 6, valuationReadout 3 6) = (0, 2, 1) ∧
    (secondsCounter 3 9, minutesCounter 3 9, valuationReadout 3 9) = (0, 3, 2) ∧
    (secondsCounter 3 27, minutesCounter 3 27, valuationReadout 3 27) = (0, 9, 3) ∧
    (runOnlineClockwork 14).periods = [2, 3, 5, 7, 11, 13] := by
  have hv3 : valuationReadout 3 3 = 1 := by
    rw [valuationReadout_of_rings (by decide) (by decide) (by decide)]
    change 1 + valuationReadout 3 1 = 1
    rw [valuationReadout_one]
  have hv6 : valuationReadout 3 6 = 1 := by
    rw [valuationReadout_of_rings (by decide) (by decide) (by decide)]
    change 1 + valuationReadout 3 2 = 1
    rw [valuationReadout_of_not_rings (by decide)]
  have hv9 : valuationReadout 3 9 = 2 := by
    rw [valuationReadout_of_rings (by decide) (by decide) (by decide)]
    change 1 + valuationReadout 3 3 = 2
    rw [hv3]
  have hv27 : valuationReadout 3 27 = 3 := by
    rw [valuationReadout_of_rings (by decide) (by decide) (by decide)]
    change 1 + valuationReadout 3 9 = 3
    rw [hv9]
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · rw [hv3]; decide
  · rw [hv6]; decide
  · rw [hv9]; decide
  · rw [hv27]; decide

end Papers.arxiv_2609_03896
