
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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_03896.BasicClockwork

/-!
# Grand Cycles from Cartesian Products of Prime Clocks

This module formalizes Section 3.1 (`sec:grand-cycles`, "Grand cycles from Cartesian products")
of Michael T. M. Emmerich, *The Prime Clockwork: A Dynamic Representation of Modular and
Multiplicative Arithmetic* (`arXiv:2609.03896v1`).

## Main declarations

- `secondsCounterZMod`: bridge identifying the discrete seconds readout `R_p(n)` with
  `(n : ZMod p)` (`eq:jointstate`).
- `prime_clock_rotation_bijective`, `prime_clock_rotation_first_return`: rotating a prime
  `p`-clock by any nonzero step visits all `p` positions once before returning
  (`lem:prime-rotation`).
- `clock_zero_product`: if a prime `p`-clock rings after `a * b` ticks, it rings after `a`
  ticks or after `b` ticks, proved directly from prime-clock rotation (`lem:clock-zero-product`).
- `ClockProductState`, `productClockTick`, `stagePeriod`, `grandCycleOrbit`: the Cartesian
  product state space `X_k = ∏_{j=1}^k Z/p_j Z`, common unit tick `T_k`, product period `P_k`,
  and ordered grand-cycle trajectory (`eq:cartesian-state-space`, `eq:update`).
- `grandCycle_bijective`, `grandCycle_first_return`: for pairwise distinct primes `p_1, …, p_k`,
  the grand cycle has exact period `P_k = p_1 ⋯ p_k` and visits every element of `X_k`
  bijectively (`prop:grand-cycle`, `eq:grand-cycle-length`).
- `grandCycle_survivors_card`: exactly `∏_{j=1}^k (p_j - 1)` states in one grand cycle have no
  clock at `0` (`cor:grand-cycle-survivors`, `eq:grand-cycle-survivors`).
- `clockCrtRingEquiv`: the Chinese remainder ring isomorphism `ZMod P_k ≃+* X_k` intertwined
  with the unit tick (`eq:crt-map`).

## Source correspondence

- Lemma `lem:prime-rotation` (`prime_clockwork_arxiv_v33__4_.tex:377-380`).
- Lemma `lem:clock-zero-product` (`prime_clockwork_arxiv_v33__4_.tex:417-420`).
- Definition of grand cycle (`prime_clockwork_arxiv_v33__4_.tex:426-428`).
- Theorem `prop:grand-cycle` (`prime_clockwork_arxiv_v33__4_.tex:430-438`).
- Corollary `cor:grand-cycle-survivors` (`prime_clockwork_arxiv_v33__4_.tex:450-458`).
- Equations `(7)`–`(14)`: `eq:cartesian-state-space`, `eq:grand-cycle-length`,
  `eq:grand-cycle-survivors`, `eq:jointstate`, `eq:update`, `eq:crt-map`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03896

/-- View of the seconds counter `R_p(n)` as an element of the cyclic clock `ZMod p`. -/
def secondsCounterZMod (p n : ℕ) : ZMod p :=
  (secondsCounter p n : ZMod p)

theorem secondsCounterZMod_def (p n : ℕ) :
    secondsCounterZMod p n = (secondsCounter p n : ZMod p) :=
  rfl

/-- For `p ≥ 2`, the `ZMod p` seconds state at time `n` is `(n : ZMod p)` (`eq:jointstate`). -/
theorem secondsCounterZMod_eq_natCast {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    secondsCounterZMod p n = (n : ZMod p) := by
  have hmod : (n % p : ℕ) = (n : ZMod p) := by
    have : NeZero p := ⟨by omega⟩
    exact ZMod.natCast_mod n p
  rw [secondsCounterZMod_def, secondsCounter_eq_mod hp, hmod]

/-- For `p ≥ 2`, `clockRings p n` holds if and only if `(n : ZMod p) = 0`. -/
theorem clockRings_iff_zmod_eq_zero {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    clockRings p n ↔ (n : ZMod p) = 0 := by
  have : NeZero p := ⟨by omega⟩
  rw [clockRings_iff_dvd hp, ZMod.natCast_eq_zero_iff]

/-- The `j`-th iterate (`j : Fin p`) of rotating a `p`-clock by step `a` from `x₀`. -/
def primeClockOrbit (p : ℕ) (x₀ a : ZMod p) (j : Fin p) : ZMod p :=
  x₀ + (j.1 : ZMod p) * a

theorem primeClockOrbit_def (p : ℕ) (x₀ a : ZMod p) (j : Fin p) :
    primeClockOrbit p x₀ a j = x₀ + (j.1 : ZMod p) * a :=
  rfl

/-- Lemma (`lem:prime-rotation`, bijectivity): for prime `p` and any nonzero rotation `a ≠ 0`
in `ZMod p`, starting from any position `x₀`, the `p` successive rotations visit every
position of the `p`-clock bijectively. -/
theorem prime_clock_rotation_bijective {p : ℕ} (hp : p.Prime) (x₀ a : ZMod p) (ha : a ≠ 0) :
    Function.Bijective (primeClockOrbit p x₀ a) := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ a.val := by
    intro hdvd
    apply ha
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hunit : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro j₁ j₂ h
  simp only [primeClockOrbit_def] at h
  have hmul : (j₁.1 : ZMod p) = (j₂.1 : ZMod p) := hunit.mul_right_cancel (add_left_cancel h)
  have hmod : j₁.1 % p = j₂.1 % p := (ZMod.natCast_eq_natCast_iff' j₁.1 j₂.1 p).mp hmul
  rw [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
  exact Fin.ext hmod

/-- Lemma (`lem:prime-rotation`, first return): for prime `p` and `a ≠ 0` in `ZMod p`,
rotating by `a` returns to `x₀` after `p` steps and at no intermediate step `0 < m < p`. -/
theorem prime_clock_rotation_first_return {p : ℕ} (hp : p.Prime) (x₀ a : ZMod p) (ha : a ≠ 0) :
    x₀ + (p : ZMod p) * a = x₀ ∧
      ∀ m : ℕ, 0 < m → m < p → x₀ + (m : ZMod p) * a ≠ x₀ := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨by simp, fun m hm0 hmp heq ↦ ?_⟩
  have hbij := prime_clock_rotation_bijective hp x₀ a ha
  have h0 : primeClockOrbit p x₀ a ⟨m, hmp⟩ = primeClockOrbit p x₀ a ⟨0, hp.pos⟩ := by
    simpa [primeClockOrbit_def] using heq
  have hfin := hbij.1 h0
  have : m = 0 := congrArg Fin.val hfin
  omega

/-- Lemma (`lem:clock-zero-product`): let `p` be prime and let `a, b : ℕ`.
If the `p`-clock rings after `a * b` unit ticks, then it rings after `a` ticks or after `b`
ticks (proved directly from `prime_clock_rotation_bijective`). -/
theorem clock_zero_product {p a b : ℕ} (hp : p.Prime)
    (hab : clockRings p (a * b)) : clockRings p a ∨ clockRings p b := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hra : clockRings p a
  · exact Or.inl hra
  · right
    have ha_ne : (a : ZMod p) ≠ 0 := by
      rwa [ne_eq, ← clockRings_iff_zmod_eq_zero hp.two_le]
    have hab_z : ((a * b : ℕ) : ZMod p) = 0 :=
      (clockRings_iff_zmod_eq_zero hp.two_le (a * b)).mp hab
    let r : Fin p := ⟨b % p, Nat.mod_lt b hp.pos⟩
    have hr_orbit : primeClockOrbit p 0 (a : ZMod p) r = primeClockOrbit p 0 (a : ZMod p)
        ⟨0, hp.pos⟩ := by
      simp only [primeClockOrbit_def, zero_add, Nat.cast_zero, zero_mul]
      have hrmod : (r.1 : ZMod p) = (b : ZMod p) := ZMod.natCast_mod b p
      rw [hrmod, mul_comm, ← Nat.cast_mul]
      exact hab_z
    have hr0 : r = ⟨0, hp.pos⟩ :=
      (prime_clock_rotation_bijective hp 0 (a : ZMod p) ha_ne).1 hr_orbit
    have hbmod : b % p = 0 := congrArg Fin.val hr0
    rw [clockRings_iff, secondsCounter_eq_mod hp.two_le, hbmod]

/-- The Cartesian-product seconds state space `X_k = ∏_{j=1}^k Z/p_j Z` for a finite list of
clock periods `ps` (`eq:cartesian-state-space`). -/
abbrev ClockProductState (ps : List ℕ) : Type :=
  (i : Fin ps.length) → ZMod ps[i]

/-- The common unit tick `T_k(x_1, …, x_k) = (x_1 + 1, …, x_k + 1)` advancing every clock
simultaneously by one position (`eq:update`). -/
def productClockTick (ps : List ℕ) (x : ClockProductState ps) : ClockProductState ps :=
  fun i ↦ x i + 1

@[simp]
theorem productClockTick_apply (ps : List ℕ) (x : ClockProductState ps) (i : Fin ps.length) :
    productClockTick ps x i = x i + 1 :=
  rfl

/-- Iterating the common unit tick `t` times adds `(t : ZMod p_i)` in each coordinate. -/
theorem iterate_productClockTick (ps : List ℕ) (t : ℕ) (x : ClockProductState ps) :
    ((productClockTick ps)^[t]) x = fun i ↦ x i + (t : ZMod ps[i]) := by
  induction t generalizing x with
  | zero =>
    ext i
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih]
    ext i
    simp only [productClockTick_apply, Nat.cast_add, Nat.cast_one]
    ring

/-- Product period `P_k = p_1 p_2 ⋯ p_k` of a finite stage (`eq:grand-cycle-length`). -/
def stagePeriod (ps : List ℕ) : ℕ :=
  ps.prod

@[simp]
theorem stagePeriod_nil : stagePeriod [] = 1 :=
  rfl

@[simp]
theorem stagePeriod_cons (p : ℕ) (qs : List ℕ) : stagePeriod (p :: qs) = p * stagePeriod qs :=
  List.prod_cons

/-- Positivity of `stagePeriod ps` when all entries are prime. -/
theorem stagePeriod_pos {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) : 0 < stagePeriod ps := by
  induction ps with
  | nil => simp
  | cons p qs ih =>
    rw [stagePeriod_cons]
    exact Nat.mul_pos (hps p (List.mem_cons_self ..)).pos
      (ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)))

/-- Definition (`Definition`, L426-428): the ordered grand-cycle trajectory
`t ↦ T_k^[t](x₀)` for `t ∈ {0, …, P_k - 1}` starting from `x₀ ∈ X_k`. -/
def grandCycleOrbit (ps : List ℕ) (x₀ : ClockProductState ps)
    (t : Fin (stagePeriod ps)) : ClockProductState ps :=
  ((productClockTick ps)^[t.1]) x₀

theorem grandCycleOrbit_def (ps : List ℕ) (x₀ : ClockProductState ps)
    (t : Fin (stagePeriod ps)) :
    grandCycleOrbit ps x₀ t = ((productClockTick ps)^[t.1]) x₀ :=
  rfl

/-- Helper: product of `f ps[i]` over `i : Fin ps.length` equals `(ps.map f).prod`. -/
private theorem prod_fin_getElem (ps : List ℕ) (f : ℕ → ℕ) :
    (∏ i : Fin ps.length, f ps[i]) = (ps.map f).prod := by
  induction ps with
  | nil => simp
  | cons p qs ih =>
    simp [Fin.prod_univ_succ]

/-- Helper: if `p` is prime and `qs` is a list of primes not containing `p`, then the `p`-clock
does not ring at time `stagePeriod qs = ∏_{q ∈ qs} q`. -/
private theorem not_clockRings_stagePeriod {p : ℕ} {qs : List ℕ}
    (hp : p.Prime) (hqs : ∀ q ∈ qs, q.Prime) (hp_not_mem : p ∉ qs) :
    ¬ clockRings p (stagePeriod qs) := by
  induction qs with
  | nil =>
    rw [stagePeriod_nil, clockRings_iff_dvd hp.two_le]
    exact hp.not_dvd_one
  | cons q rs ih =>
    rw [stagePeriod_cons]
    have hq : q.Prime := hqs q (List.mem_cons_self ..)
    have hrs : ∀ r ∈ rs, r.Prime := fun r hr ↦ hqs r (List.mem_cons_of_mem q hr)
    intro hring
    rcases clock_zero_product hp hring with hq_ring | hP_ring
    · have hdvd : p ∣ q := (clockRings_iff_dvd hp.two_le q).mp hq_ring
      rcases hq.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · exact hp.ne_one rfl
      · exact hp_not_mem (List.mem_cons_self ..)
    · exact ih hrs (fun hmem ↦ hp_not_mem (List.mem_cons_of_mem q hmem)) hP_ring

/-- Helper: `Fintype.card (ClockProductState ps) = stagePeriod ps`. -/
theorem card_clockProductState (ps : List ℕ) [∀ i : Fin ps.length, NeZero ps[i]] :
    Fintype.card (ClockProductState ps) = stagePeriod ps := by
  rw [Fintype.card_pi]
  simp only [ZMod.card, stagePeriod]
  simp

/-- Theorem (`prop:grand-cycle`, bijectivity): for pairwise distinct prime periods
`p_1, …, p_k`, the grand cycle of length `P_k = p_1 ⋯ p_k` visits every state in the
Cartesian product `X_k` bijectively (`eq:grand-cycle-length`). -/
theorem grandCycle_bijective {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (x₀ : ClockProductState ps) : Function.Bijective (grandCycleOrbit ps x₀) := by
  have : ∀ i : Fin ps.length, NeZero ps[i] := fun i ↦
    ⟨(hps ps[i] (List.getElem_mem i.2)).ne_zero⟩
  have hcard : Fintype.card (Fin (stagePeriod ps)) = Fintype.card (ClockProductState ps) := by
    rw [Fintype.card_fin, card_clockProductState ps]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  induction ps with
  | nil =>
    intro t₁ t₂ _
    have ht₁ : t₁.1 < 1 := t₁.2
    have ht₂ : t₂.1 < 1 := t₂.2
    exact Fin.ext (by omega)
  | cons p qs ih =>
    have hp : p.Prime := hps p (List.mem_cons_self ..)
    have hqs : ∀ q ∈ qs, q.Prime := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_mem, hqs_nodup⟩
    let tail₀ : ClockProductState qs := fun j ↦ x₀ j.succ
    have htail_inst : ∀ j : Fin qs.length, NeZero qs[j] := fun j ↦
      ⟨(hqs qs[j] (List.getElem_mem j.2)).ne_zero⟩
    have htail_inj : Function.Injective (grandCycleOrbit qs tail₀) :=
      ih hqs hqs_nodup tail₀ htail_inst
        (by rw [Fintype.card_fin, @card_clockProductState qs htail_inst])
    have hP_pos : 0 < stagePeriod qs := stagePeriod_pos hqs
    have hP_zmod_ne : (stagePeriod qs : ZMod p) ≠ 0 := by
      rw [ne_eq, ← clockRings_iff_zmod_eq_zero hp.two_le]
      exact not_clockRings_stagePeriod hp hqs hp_not_mem
    intro t₁ t₂ heq
    have heq_apply : ∀ i : Fin (p :: qs).length,
        x₀ i + (t₁.1 : ZMod (p :: qs)[i]) = x₀ i + (t₂.1 : ZMod (p :: qs)[i]) := by
      intro i
      have h1 := congrFun heq i
      simpa only [grandCycleOrbit_def, iterate_productClockTick] using h1
    let r₁ : Fin (stagePeriod qs) := ⟨t₁.1 % stagePeriod qs, Nat.mod_lt t₁.1 hP_pos⟩
    let r₂ : Fin (stagePeriod qs) := ⟨t₂.1 % stagePeriod qs, Nat.mod_lt t₂.1 hP_pos⟩
    have hr_eq : grandCycleOrbit qs tail₀ r₁ = grandCycleOrbit qs tail₀ r₂ := by
      ext j
      simp only [grandCycleOrbit_def, iterate_productClockTick, tail₀]
      have hj := heq_apply j.succ
      have : NeZero qs[j] := ⟨(hqs qs[j] (List.getElem_mem j.2)).ne_zero⟩
      have hdvd : qs[j] ∣ stagePeriod qs := List.dvd_prod (List.getElem_mem j.2)
      have hmod1 : (r₁.1 : ZMod qs[j]) = (t₁.1 : ZMod qs[j]) := by
        rw [← ZMod.natCast_mod t₁.1 qs[j], ← ZMod.natCast_mod r₁.1 qs[j]]
        exact congrArg (Nat.cast : ℕ → ZMod qs[j]) (Nat.mod_mod_of_dvd t₁.1 hdvd)
      have hmod2 : (r₂.1 : ZMod qs[j]) = (t₂.1 : ZMod qs[j]) := by
        rw [← ZMod.natCast_mod t₂.1 qs[j], ← ZMod.natCast_mod r₂.1 qs[j]]
        exact congrArg (Nat.cast : ℕ → ZMod qs[j]) (Nat.mod_mod_of_dvd t₂.1 hdvd)
      rw [hmod1, hmod2]
      exact hj
    have hr_fin : r₁ = r₂ := htail_inj hr_eq
    have hrem_eq : t₁.1 % stagePeriod qs = t₂.1 % stagePeriod qs := congrArg Fin.val hr_fin
    let q₁ : Fin p := ⟨t₁.1 / stagePeriod qs, (Nat.div_lt_iff_lt_mul hP_pos).mpr
      (by simpa [stagePeriod_cons, Nat.mul_comm] using t₁.2)⟩
    let q₂ : Fin p := ⟨t₂.1 / stagePeriod qs, (Nat.div_lt_iff_lt_mul hP_pos).mpr
      (by simpa [stagePeriod_cons, Nat.mul_comm] using t₂.2)⟩
    let x00 : ZMod p := x₀ ⟨0, Nat.zero_lt_succ _⟩
    have h0 : x00 + (t₁.1 : ZMod p) = x00 + (t₂.1 : ZMod p) :=
      heq_apply ⟨0, Nat.zero_lt_succ _⟩
    have hdecomp1 : (t₁.1 : ZMod p) =
        (q₁.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₁.1 : ZMod p) := by
      have hdiv := Nat.div_add_mod t₁.1 (stagePeriod qs)
      conv_lhs => rw [← hdiv]
      simp only [Nat.cast_add, Nat.cast_mul, q₁, r₁]
      ring
    have hdecomp2 : (t₂.1 : ZMod p) =
        (q₂.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₂.1 : ZMod p) := by
      have hdiv := Nat.div_add_mod t₂.1 (stagePeriod qs)
      conv_lhs => rw [← hdiv]
      simp only [Nat.cast_add, Nat.cast_mul, q₂, r₂]
      ring
    have hq_orbit : primeClockOrbit p x00 (stagePeriod qs : ZMod p) q₁ =
        primeClockOrbit p x00 (stagePeriod qs : ZMod p) q₂ := by
      simp only [primeClockOrbit_def]
      have h1 : x00 + (q₁.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₁.1 : ZMod p) =
          x00 + (q₂.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₂.1 : ZMod p) := by
        calc
          x00 + (q₁.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₁.1 : ZMod p)
            = x00 + ((q₁.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₁.1 : ZMod p)) := by ring
          _ = x00 + (t₁.1 : ZMod p) := by rw [← hdecomp1]
          _ = x00 + (t₂.1 : ZMod p) := h0
          _ = x00 + ((q₂.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₂.1 : ZMod p)) := by
              rw [hdecomp2]
          _ = x00 + (q₂.1 : ZMod p) * (stagePeriod qs : ZMod p) + (r₂.1 : ZMod p) := by ring
      rw [hr_fin] at h1
      exact add_right_cancel h1
    have hq_fin : q₁ = q₂ :=
      (prime_clock_rotation_bijective hp _ (stagePeriod qs : ZMod p) hP_zmod_ne).1 hq_orbit
    have hquot_eq : t₁.1 / stagePeriod qs = t₂.1 / stagePeriod qs := congrArg Fin.val hq_fin
    apply Fin.ext
    rw [← Nat.div_add_mod t₁.1 (stagePeriod qs), ← Nat.div_add_mod t₂.1 (stagePeriod qs),
      hquot_eq, hrem_eq]

/-- Theorem (`prop:grand-cycle`, exact return period): the grand cycle returns to `x₀` at
`stagePeriod ps` and at no positive step `0 < t < stagePeriod ps`. -/
theorem grandCycle_first_return {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (x₀ : ClockProductState ps) :
    ((productClockTick ps)^[stagePeriod ps]) x₀ = x₀ ∧
      ∀ t : ℕ, 0 < t → t < stagePeriod ps → ((productClockTick ps)^[t]) x₀ ≠ x₀ := by
  have : ∀ i : Fin ps.length, NeZero ps[i] := fun i ↦
    ⟨(hps ps[i] (List.getElem_mem i.2)).ne_zero⟩
  refine ⟨?_, fun t ht0 htlt heq ↦ ?_⟩
  · ext i
    rw [iterate_productClockTick]
    have hdvd : ps[i] ∣ stagePeriod ps := List.dvd_prod (List.getElem_mem i.2)
    have hz : (stagePeriod ps : ZMod ps[i]) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simp [hz]
  · have hbij := grandCycle_bijective hps hnodup x₀
    have hP_pos := stagePeriod_pos hps
    have horb : grandCycleOrbit ps x₀ ⟨t, htlt⟩ = grandCycleOrbit ps x₀ ⟨0, hP_pos⟩ := by
      simpa [grandCycleOrbit_def] using heq
    have hfin := hbij.1 horb
    have : t = 0 := congrArg Fin.val hfin
    omega

/-- Predicate asserting that no clock in a product state is at its zero alarm position. -/
def isNonzeroClockState (ps : List ℕ) (x : ClockProductState ps) : Prop :=
  ∀ i : Fin ps.length, x i ≠ 0

instance (ps : List ℕ) (x : ClockProductState ps) : Decidable (isNonzeroClockState ps x) :=
  Fintype.decidableForallFintype

/-- Corollary (`cor:grand-cycle-survivors`): in one grand cycle of pairwise distinct primes
`p_1, …, p_k`, the number of steps where no clock rings equals `∏_{j=1}^k (p_j - 1)`
(`eq:grand-cycle-survivors`). -/
theorem grandCycle_survivors_card {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (x₀ : ClockProductState ps) :
    Fintype.card {t : Fin (stagePeriod ps) // isNonzeroClockState ps (grandCycleOrbit ps x₀ t)} =
      (ps.map (fun p ↦ p - 1)).prod := by
  have : ∀ i : Fin ps.length, NeZero ps[i] := fun i ↦
    ⟨(hps ps[i] (List.getElem_mem i.2)).ne_zero⟩
  let e : Fin (stagePeriod ps) ≃ ClockProductState ps :=
    Equiv.ofBijective (grandCycleOrbit ps x₀) (grandCycle_bijective hps hnodup x₀)
  have he : Fintype.card
      {t : Fin (stagePeriod ps) // isNonzeroClockState ps (grandCycleOrbit ps x₀ t)} =
      Fintype.card {x : ClockProductState ps // ∀ i : Fin ps.length, x i ≠ 0} :=
    Fintype.card_congr (Equiv.subtypeEquiv e (fun _ ↦ Iff.rfl))
  let ePi : {x : ClockProductState ps // ∀ i : Fin ps.length, x i ≠ 0} ≃
      ((i : Fin ps.length) → {y : ZMod ps[i] // y ≠ 0}) :=
    Equiv.subtypePiEquivPi (p := fun (i : Fin ps.length) (y : ZMod ps[i]) ↦ y ≠ 0)
  rw [he, Fintype.card_congr ePi, Fintype.card_pi]
  have hcoord : ∀ i : Fin ps.length, Fintype.card {y : ZMod ps[i] // y ≠ 0} = ps[i] - 1 := by
    intro i
    have hcompl := Fintype.card_subtype_compl (fun y : ZMod ps[i] ↦ y = 0)
    simp only [Fintype.card_unique, ZMod.card] at hcompl
    exact hcompl
  simp only [hcoord]
  exact prod_fin_getElem ps (fun p ↦ p - 1)

/-- The Chinese remainder ring homomorphism `Φ : ZMod P_k →+* ∏_{j=1}^k ZMod p_j` (`eq:crt-map`). -/
def clockCrtHom (ps : List ℕ) :
    ZMod (stagePeriod ps) →+* ClockProductState ps :=
  RingHom.pi (fun i ↦ ZMod.castHom (List.dvd_prod (List.getElem_mem i.2)) (ZMod ps[i]))

/-- For pairwise distinct primes `p_1, …, p_k`, `Φ : ZMod P_k ≃+* ∏_{j=1}^k ZMod p_j` is a ring
isomorphism (`eq:crt-map`) intertwining `+ 1` with `productClockTick`. -/
noncomputable def clockCrtRingEquiv {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup) :
    ZMod (stagePeriod ps) ≃+* ClockProductState ps := by
  have : NeZero (stagePeriod ps) := ⟨(stagePeriod_pos hps).ne'⟩
  have : ∀ i : Fin ps.length, NeZero ps[i] := fun i ↦
    ⟨(hps ps[i] (List.getElem_mem i.2)).ne_zero⟩
  refine RingEquiv.ofBijective (clockCrtHom ps) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod (stagePeriod ps)) = t :=
      ⟨t.val, ZMod.natCast_zmod_val t⟩
    have hzero : ∀ i : Fin ps.length, (n : ZMod ps[i]) = 0 := by
      intro i
      have hi := congrFun ht i
      simpa [clockCrtHom] using hi
    have horb : ((productClockTick ps)^[n]) 0 = 0 := by
      ext i
      rw [iterate_productClockTick]
      simp [hzero i]
    have hmod_orb : ((productClockTick ps)^[n % stagePeriod ps]) 0 = 0 := by
      have hdiv := Nat.div_add_mod n (stagePeriod ps)
      have hper : ∀ x : ClockProductState ps, ((productClockTick ps)^[stagePeriod ps]) x = x :=
        fun x ↦ (grandCycle_first_return hps hnodup x).1
      have hpow : ∀ q : ℕ, ∀ x : ClockProductState ps,
          ((productClockTick ps)^[stagePeriod ps * q]) x = x := by
        intro q
        induction q with
        | zero => intro x; simp
        | succ q ih =>
          intro x
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]
      calc
        ((productClockTick ps)^[n % stagePeriod ps]) 0
          = ((productClockTick ps)^[stagePeriod ps * (n / stagePeriod ps)])
              (((productClockTick ps)^[n % stagePeriod ps]) 0) :=
              (hpow (n / stagePeriod ps) _).symm
        _ = ((productClockTick ps)^[n]) 0 := by
              rw [← Function.iterate_add_apply, hdiv]
        _ = 0 := horb
    have hrem0 : n % stagePeriod ps = 0 := by
      by_contra hne
      exact (grandCycle_first_return hps hnodup 0).2 (n % stagePeriod ps) (Nat.pos_of_ne_zero hne)
        (Nat.mod_lt n (stagePeriod_pos hps)) hmod_orb
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    exact hrem0
  · rw [ZMod.card, card_clockProductState ps]

/-- The CRT ring equivalence intertwines `+ 1` on `ZMod P_k` with the common unit tick
`productClockTick ps`. -/
theorem clockCrtRingEquiv_add_one {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (t : ZMod (stagePeriod ps)) :
    clockCrtRingEquiv hps hnodup (t + 1) =
      productClockTick ps (clockCrtRingEquiv hps hnodup t) := by
  ext i
  simp [clockCrtRingEquiv, clockCrtHom]

end Papers.arxiv_2609_03896
