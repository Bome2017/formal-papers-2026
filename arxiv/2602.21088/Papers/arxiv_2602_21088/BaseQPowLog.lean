module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.BaseQMath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Space Computation of `Nat.log 2 (q ^ i)` and `Nat.clog 2 (q ^ m)`

Implements `powLog q i = Nat.log 2 (q ^ i)` and `powClog q m = Nat.clog 2 (q ^ m)` in
`O(log q + log (i + 1))` regular workspace using `crtHalfTest_iff` from `CRRLogSpaceArith`,
avoiding ever writing down the exponential integer `q ^ i`. Used by Appendix A (`BaseQEncoding`)
to determine catalytic register bit width `⌈m log₂ q⌉` and power-series shift `E = ⌊log₂(q^i)⌋ + 1`.

## Main definitions

* `Papers.arxiv_2602_21088.powLog`: computable `Nat.log 2 (q ^ i)` in `O(log q + log i)` space.
* `Papers.arxiv_2602_21088.isPowTwoNat`: computable power-of-two predicate in `O(log q)` space.
* `Papers.arxiv_2602_21088.powClog`: computable `Nat.clog 2 (q ^ m)` in `O(log q + log m)` space.

## Main results

* `Papers.arxiv_2602_21088.powLog_eq`, `powLog_inSpace`, `budget_powLog`.
* `Papers.arxiv_2602_21088.powClog_eq`, `powClog_inSpace`, `budget_powClog`.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Finset

/-- Prime count `s = i * (Nat.log2 q + 1) + 2` sufficient so `3 * q ^ i < ∏_{u < s} oddPrime u`. -/
@[expose] def powLogPrimes (q i : ℕ) : ℕ :=
  i * (Nat.log2 q + 1) + 2

/-- Precision `B_Q` for testing `2 ^ e ≤ q ^ i` via `crtHalfTest_iff`. -/
@[expose] def powLogPrec (q i : ℕ) : ℕ :=
  let s := powLogPrimes q i
  let w := Nat.log2 (oddPrimeBound s) + 1
  s * w + s + 4

/-- Column sum step for `powLog`: state `((q, i, e, B, b), (u, acc))`. -/
@[expose] def powLogColStep (st : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) :
    (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) :=
  let (q, i, e, B, b) := st.1
  let (u, acc) := st.2
  let s := powLogPrimes q i
  let p := nthOddPrime u
  let yMod := modPowSafe q i p
  let zMod := (yMod + (p - modPowSafe 2 e p)) % p
  (st.1, (u + 1, acc + sliceDyadicBit 0 s u zMod B b))

/-- Column sum of `crtDyadicTerm` bits at bit position `b` for `z = (q ^ i + Q - 2 ^ e) % Q`. -/
@[expose] def powLogColSum (q i e B b : ℕ) : ℕ :=
  (powLogColStep^[powLogPrimes q i] ((q, i, e, B, b), (0, 0))).2.2

/-- Ripple step for `powLogTest`. -/
@[expose] def powLogRippleStep (st : (ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ)) :
    (ℕ × ℕ × ℕ × ℕ × Bool) × (ℕ × ℕ) :=
  let (q, i, e, B, useShift) := st.1
  let (b, carry) := st.2
  let cs := powLogColSum q i e B b + if useShift && decide (b = B - 1) then 1 else 0
  (st.1, (b + 1, (carry + cs) / 2))

/-- Decides `2 ^ e ≤ q ^ i` when `2 ^ e ≤ 2 * q ^ i` (and `q ≥ 2`, `i ≥ 1`). -/
@[expose] def powLogTest (q i e : ℕ) : Bool :=
  let s := powLogPrimes q i
  let B := powLogPrec q i
  let rk := (powLogRippleStep^[B] ((q, i, e, B, false), (0, s))).2.2
  let q1 := (powLogRippleStep^[B] ((q, i, e, B, true), (0, 0))).2.2
  decide (q1 = rk)

/-- One scan step searching for `Nat.log 2 (q ^ i)`. -/
@[expose] def powLogScanStep (st : (ℕ × ℕ) × (ℕ × Bool)) : (ℕ × ℕ) × (ℕ × Bool) :=
  let (q, i) := st.1
  let (e, stopped) := st.2
  if stopped then st
  else if powLogTest q i (e + 1) then (st.1, (e + 1, false))
  else (st.1, (e, true))

/-- Computable `Nat.log 2 (q ^ i)` in `O(log q + log i)` workspace. -/
@[expose] def powLog (q i : ℕ) : ℕ :=
  if q ≤ 1 ∨ i = 0 then 0
  else (powLogScanStep^[i * (Nat.log2 q + 1)] ((q, i), (0, false))).2.1

/-- Test whether `q` is an exact power of `2` (in `O(log q)` space). -/
@[expose] def isPowTwoStep (st : ℕ × Bool) : ℕ × Bool :=
  if st.1 < 2 then st
  else if st.1 % 2 = 0 then (st.1 / 2, st.2)
  else (1, false)

/-- Computable test for `∃ k, q = 2 ^ k` (for `q ≥ 1`). -/
@[expose] def isPowTwoNat (q : ℕ) : Bool :=
  if q = 0 then false
  else (isPowTwoStep^[Nat.log2 q + 1] (q, true)).2

/-- Computable `Nat.clog 2 (q ^ m)` in `O(log q + log m)` workspace. -/
@[expose] def powClog (q m : ℕ) : ℕ :=
  if q ≤ 1 ∨ m = 0 then 0
  else if isPowTwoNat q then m * Nat.log2 q
  else powLog q m + 1

private theorem isPowTwoNat_eq {q : ℕ} (hq : 1 ≤ q) :
    isPowTwoNat q = decide (2 ^ Nat.log2 q = q) := by
  have haux : ∀ k n, 1 ≤ n → n < 2 ^ k →
      (isPowTwoStep^[k] (n, true)).2 = decide (2 ^ Nat.log2 n = n) := by
    intro k; induction k with
    | zero => intro n hn hlt; simp at hlt; omega
    | succ k ih =>
      intro n hn hlt
      rw [Function.iterate_succ_apply]
      dsimp only [isPowTwoStep]
      by_cases h1 : n < 2
      · have hn1 : n = 1 := by omega
        subst hn1
        have hfix : ∀ t, isPowTwoStep^[t] (1, true) = (1, true) := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht]; rfl
        rw [ite_eq_left (by decide : 1 < 2), hfix]; decide
      · rw [ite_eq_right h1]
        by_cases hev : n % 2 = 0
        · rw [ite_eq_left hev]
          have hhalf_pos : 1 ≤ n / 2 := by omega
          have hhalf_lt : n / 2 < 2 ^ k := by rw [pow_succ'] at hlt; omega
          rw [ih (n / 2) hhalf_pos hhalf_lt]
          have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
            rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two,
              Nat.log_of_one_lt_of_le one_lt_two (by omega : 2 ≤ n)]
          rw [hlog, pow_succ']
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        · rw [ite_eq_right hev]
          have hfix : ∀ t, isPowTwoStep^[t] (1, false) = (1, false) := fun t => by
            induction t with
            | zero => rfl
            | succ t iht => rw [Function.iterate_succ_apply', iht]; rfl
          rw [hfix]
          have hne : 2 ^ Nat.log2 n ≠ n := by
            intro h
            have hlogpos : 1 ≤ Nat.log2 n := by
              rw [Nat.log2_eq_log_two]
              exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by omega)
            have h2dvd : 2 ∣ 2 ^ Nat.log2 n := dvd_pow_self 2 (by omega)
            rw [h] at h2dvd
            omega
          simp [hne]
  unfold isPowTwoNat
  rw [ite_eq_right (by omega)]
  exact haux (Nat.log2 q + 1) q hq Nat.lt_log2_self

private theorem powLogColStep_iter (q i e B b k : ℕ) :
    powLogColStep^[k] ((q, i, e, B, b), (0, 0)) =
      ((q, i, e, B, b), (k, ∑ u ∈ Finset.range k,
        let p := oddPrime u
        let zMod := (modPowSafe q i p + (p - modPowSafe 2 e p)) % p
        sliceDyadicBit 0 (powLogPrimes q i) u zMod B b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [powLogColStep]
    rw [Finset.sum_range_succ, nthOddPrime_eq]

private theorem powLogTest_eq {q i e : ℕ} (_hq : 2 ≤ q) (hi : 1 ≤ i) (he : 2 ^ e ≤ 2 * q ^ i) :
    powLogTest q i e = decide (2 ^ e ≤ q ^ i) := by
  set s := powLogPrimes q i
  set ps : Fin s → ℕ := fun u => oddPrime u.val
  set Q := ∏ u : Fin s, ps u
  set D := q ^ i
  set B := powLogPrec q i
  set w := Nat.log2 (oddPrimeBound s) + 1
  have hp : ∀ u, (ps u).Prime := fun u => oddPrime_prime _
  have hodd : ∀ u, Odd (ps u) := fun u => oddPrime_odd _
  have hinj : Function.Injective ps := fun a b hab => Fin.ext (oddPrime_injective hab)
  have hDltQ : 3 * D < Q := by
    have hDlt2 : D < 2 ^ (i * (Nat.log2 q + 1)) := by
      calc q ^ i < (2 ^ (Nat.log2 q + 1)) ^ i := Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)
        _ = 2 ^ (i * (Nat.log2 q + 1)) := by rw [← pow_mul, mul_comm]
    have h3s_le : 3 ^ s ≤ Q := by
      calc 3 ^ s = ∏ _u : Fin s, 3 := by simp
        _ ≤ ∏ u : Fin s, ps u :=
          Finset.prod_le_prod fun u _ => by
            have := oddPrime_ge u.val; dsimp only [ps]; omega
    have h2le3 : 2 ^ (i * (Nat.log2 q + 1)) ≤ 3 ^ (i * (Nat.log2 q + 1)) :=
      Nat.pow_le_pow_left (by decide) _
    have h3exp : 3 ^ s = 9 * 3 ^ (i * (Nat.log2 q + 1)) := by
      dsimp only [s, powLogPrimes]; rw [pow_add]; ring
    omega
  have hQlt : Q < 2 ^ (s * w) := by
    have hfac : ∀ u : Fin s, ps u < 2 ^ w := fun u => by
      have h1 := oddPrime_le_bound u.val
      have h2 : oddPrimeBound u.val ≤ oddPrimeBound s := oddPrimeBound_mono u.isLt.le
      have h3 : oddPrimeBound s < 2 ^ w := by
        dsimp only [w]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two _
      exact lt_of_le_of_lt (h1.trans h2) h3
    calc Q < ∏ _u : Fin s, 2 ^ w :=
          prod_lt_prod_nat
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, by dsimp only [s, powLogPrimes]; omega⟩⟩)
            (fun u _ => (hp u).pos) (fun u _ => hfac u)
      _ = (2 ^ w) ^ s := by simp
      _ = 2 ^ (s * w) := by rw [← pow_mul, mul_comm]
  have hBbig : 4 * s * Q < 2 ^ B := by
    have h4s : 4 * s < 2 ^ (s + 4) := by
      have hlt : s < 2 ^ s := Nat.lt_two_pow_self
      rw [pow_add]; have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
    calc 4 * s * Q < 2 ^ (s + 4) * 2 ^ (s * w) := Nat.mul_lt_mul'' h4s hQlt
      _ = 2 ^ B := by rw [← pow_add]; dsimp only [B, powLogPrec, w, s]; congr 1; ring
  set z := (D + Q - 2 ^ e) % Q
  set rz : Fin s → ℕ := fun u => z % ps u
  have hzMod : ∀ u : Fin s,
      (modPowSafe q i (ps u) + (ps u - modPowSafe 2 e (ps u))) % ps u = rz u := fun u => by
    have hpu : 0 < ps u := (hp u).pos
    have hdvd : ps u ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
    rw [modPowSafe_eq hpu, modPowSafe_eq hpu]
    dsimp only [rz, z, D]
    rw [Nat.mod_mod_of_dvd _ hdvd]
    have hQ0 : Q % ps u = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hle : 2 ^ e ≤ q ^ i + Q := by omega
    have hadd : (q ^ i + Q - 2 ^ e) + 2 ^ e = q ^ i + Q := Nat.sub_add_cancel hle
    have h1 := congrArg (· % ps u) hadd
    rw [Nat.add_mod (q ^ i) Q, hQ0, add_zero, Nat.mod_mod, Nat.add_mod] at h1
    have hlt1 : (q ^ i + Q - 2 ^ e) % ps u < ps u := Nat.mod_lt _ hpu
    have hlt2 : q ^ i % ps u < ps u := Nat.mod_lt _ hpu
    have hltP : 2 ^ e % ps u < ps u := Nat.mod_lt _ hpu
    have h2 : ((q ^ i % ps u + (ps u - 2 ^ e % ps u)) + 2 ^ e % ps u) % ps u = q ^ i % ps u := by
      rw [show q ^ i % ps u + (ps u - 2 ^ e % ps u) + 2 ^ e % ps u = q ^ i % ps u + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    have hmodEq : (((q ^ i % ps u + (ps u - 2 ^ e % ps u)) % ps u) + 2 ^ e % ps u) % ps u =
        ((q ^ i + Q - 2 ^ e) % ps u + 2 ^ e % ps u) % ps u := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h2, h1]
    have hlt3 : (q ^ i % ps u + (ps u - 2 ^ e % ps u)) % ps u < ps u := Nat.mod_lt _ hpu
    set A := (q ^ i % ps u + (ps u - 2 ^ e % ps u)) % ps u
    set C := (q ^ i + Q - 2 ^ e) % ps u
    set E' := 2 ^ e % ps u
    by_cases hAE : A + E' < ps u <;> by_cases hCE : C + E' < ps u
    · rw [Nat.mod_eq_of_lt hAE, Nat.mod_eq_of_lt hCE] at hmodEq; omega
    · rw [Nat.mod_eq_of_lt hAE, show C + E' = (C + E' - ps u) + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmodEq; omega
    · rw [Nat.mod_eq_of_lt hCE, show A + E' = (A + E' - ps u) + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmodEq; omega
    · rw [show A + E' = (A + E' - ps u) + ps u by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show C + E' = (C + E' - ps u) + ps u by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmodEq; omega
  have hcol_eq : ∀ b < B, powLogColSum q i e B b =
      ∑ u : Fin s, ((crtDyadicTerm ps rz B u).testBit b).toNat := fun b hb => by
    unfold powLogColSum
    rw [powLogColStep_iter]
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hzm := hzMod u
    dsimp only [ps] at hzm
    rw [hzm]
    simpa [ps, zero_add] using
      sliceDyadicBit_eq (base := 0) (len := s) (idx := u.val) (r := rz) u.isLt hb
  have hrip_iter : ∀ useShift initCarry k,
      (powLogRippleStep^[k] ((q, i, e, B, useShift), (0, initCarry))).2 =
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + (powLogColSum q i e B st.1 +
            if useShift && decide (st.1 = B - 1) then 1 else 0)) / 2))^[k] (0, initCarry)) := by
    intro useShift initCarry k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 : ∀ t, (powLogRippleStep^[t] ((q, i, e, B, useShift), (0, initCarry))).1 =
          (q, i, e, B, useShift) := fun t => by
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', powLogRippleStep]; exact iht
      have hf1 := h1 k
      rcases hst : powLogRippleStep^[k] ((q, i, e, B, useShift), (0, initCarry)) with ⟨p1, b1, c1⟩
      rw [hst] at hf1 ih; dsimp only at hf1 ih; rcases hf1 with rfl
      dsimp only [powLogRippleStep]
      have hb1 : b1 = _ := congrArg Prod.fst ih
      have hc1 : c1 = _ := congrArg Prod.snd ih
      exact Prod.ext (by dsimp only; rw [hb1]) (by dsimp only; rw [hb1, hc1])
  have hrk_eq : (powLogRippleStep^[B] ((q, i, e, B, false), (0, s))).2.2 = crtRank ps rz B := by
    rw [congrArg Prod.snd (hrip_iter false s B)]
    have hfun : ∀ k ≤ B,
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + (powLogColSum q i e B st.1 +
            if false && decide (st.1 = B - 1) then 1 else 0)) / 2))^[k] (0, s)) =
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + ∑ u : Fin s, ((crtDyadicTerm ps rz B u).testBit st.1).toNat) / 2))^[k]
          (0, s)) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        have hfst : ∀ t, ((fun st : ℕ × ℕ => (st.1 + 1,
            (st.2 + ∑ u : Fin s, ((crtDyadicTerm ps rz B u).testBit st.1).toNat) / 2))^[t]
            (0, s)).1 = t := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply']; dsimp only; rw [iht]
        rw [hfst k, hcol_eq k (by omega)]; simp
    rw [hfun B le_rfl]
    exact rippleAddDiv2Pow_eq Finset.univ (crtDyadicTerm ps rz B)
      (fun u _ => crtDyadicTerm_lt (hp u).pos) s
  have hq1_eq : (powLogRippleStep^[B] ((q, i, e, B, true), (0, 0))).2.2 =
      (2 ^ (B - 1) + crtDyadicSum ps rz B) / 2 ^ B := by
    rw [congrArg Prod.snd (hrip_iter true 0 B)]
    have hfun : ∀ k ≤ B,
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + (powLogColSum q i e B st.1 +
            if true && decide (st.1 = B - 1) then 1 else 0)) / 2))^[k] (0, 0)) =
        ((fun st : ℕ × ℕ => (st.1 + 1,
          (st.2 + ((∑ u : Fin s, ((crtDyadicTerm ps rz B u).testBit st.1).toNat) +
            if st.1 = B - 1 then 1 else 0)) / 2))^[k] (0, 0)) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        have hfst : ∀ t, ((fun st : ℕ × ℕ => (st.1 + 1,
            (st.2 + ((∑ u : Fin s, ((crtDyadicTerm ps rz B u).testBit st.1).toNat) +
              if st.1 = B - 1 then 1 else 0)) / 2))^[t] (0, 0)).1 = t := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply']; dsimp only; rw [iht]
        rw [hfst k, hcol_eq k (by omega)]; simp
    rw [hfun B le_rfl]
    have hB1 : 1 ≤ B := by dsimp only [B, powLogPrec]; omega
    simpa [crtDyadicSum_eq_sum, zero_add, rippleAddDiv2Pow_eq_iterate] using
      rippleAddDiv2Pow_with_shift Finset.univ
        (crtDyadicTerm ps rz B) (fun u _ => crtDyadicTerm_lt (hp u).pos)
        (show B - 1 < B by omega) 0
  unfold powLogTest; dsimp only
  rw [hrk_eq, hq1_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact crtHalfTest_iff (by dsimp only [s, powLogPrimes]; omega) hp hodd hinj
    (by dsimp only [B, powLogPrec]; omega) hBbig hDltQ he

/-- Exactness of `powLog`: for all `q, i : ℕ`, `powLog q i = Nat.log 2 (q ^ i)`. -/
theorem powLog_eq (q i : ℕ) : powLog q i = Nat.log 2 (q ^ i) := by
  unfold powLog
  by_cases htriv : q ≤ 1 ∨ i = 0
  · rw [ite_eq_left htriv]
    rcases htriv with hq | rfl
    · have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp
        · simp [zero_pow hi.ne']
      · simp
    · simp
  · rw [ite_eq_right htriv]
    push Not at htriv
    obtain ⟨hq, hi⟩ := htriv
    have hq2 : 2 ≤ q := by omega
    have hi1 : 1 ≤ i := by omega
    set D := q ^ i
    set L := Nat.log 2 D
    set bound := i * (Nat.log2 q + 1)
    have hDpos : 0 < D := Nat.pow_pos (by omega)
    have hDlt : D < 2 ^ bound := by
      calc q ^ i < (2 ^ (Nat.log2 q + 1)) ^ i := Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)
        _ = 2 ^ bound := by rw [← pow_mul, mul_comm]
    have hLlt : L < bound := Nat.log_lt_of_lt_pow hDpos.ne' hDlt
    have hphase1 : ∀ k ≤ L, powLogScanStep^[k] ((q, i), (0, false)) = ((q, i), (k, false)) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        dsimp only [powLogScanStep]
        have h2le : 2 ^ (k + 1) ≤ D := (Nat.pow_le_pow_right (by decide) hk).trans
          (Nat.pow_log_le_self 2 hDpos.ne')
        rw [powLogTest_eq hq2 hi1 (h2le.trans (by omega)), decide_eq_true h2le]; rfl
    have hstop : powLogScanStep^[L + 1] ((q, i), (0, false)) = ((q, i), (L, true)) := by
      rw [Function.iterate_succ_apply', hphase1 L le_rfl]
      dsimp only [powLogScanStep]
      have h2le : 2 ^ (L + 1) ≤ 2 * D := by
        rw [pow_succ', mul_le_mul_iff_right₀ (by decide : 0 < 2)]
        exact Nat.pow_log_le_self 2 hDpos.ne'
      have hnotle : ¬ 2 ^ (L + 1) ≤ D := not_le_of_gt (Nat.lt_pow_succ_log_self one_lt_two D)
      rw [powLogTest_eq hq2 hi1 h2le, decide_eq_false hnotle]; rfl
    have hfix : ∀ t, powLogScanStep^[t] ((q, i), (L, true)) = ((q, i), (L, true)) := fun t => by
      induction t with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply', iht]; rfl
    have hrew : bound = (bound - (L + 1)) + (L + 1) := by omega
    rw [hrew, Function.iterate_add_apply, hstop, hfix]

/-- Exactness of `powClog`: for all `q, m : ℕ` with `1 ≤ q ∨ m = 0`,
`powClog q m = Nat.clog 2 (q ^ m)`. -/
theorem powClog_eq {q m : ℕ} (hq : 1 ≤ q ∨ m = 0) : powClog q m = Nat.clog 2 (q ^ m) := by
  unfold powClog
  by_cases htriv : q ≤ 1 ∨ m = 0
  · rw [ite_eq_left htriv]
    rcases htriv with hq1 | rfl
    · rcases hq with hq1' | rfl
      · have : q = 1 := by omega
        subst this; simp
      · simp
    · simp
  · rw [ite_eq_right htriv]
    push Not at htriv
    have hq2 : 2 ≤ q := by omega
    have hm1 : 1 ≤ m := by omega
    rw [isPowTwoNat_eq (by omega), powLog_eq]
    by_cases hpow : 2 ^ Nat.log2 q = q
    · rw [decide_eq_true hpow, ite_eq_left rfl]
      have hqm : q ^ m = 2 ^ (m * Nat.log2 q) := by
        conv_lhs => rw [← hpow]
        rw [← pow_mul, mul_comm]
      rw [hqm, Nat.clog_pow _ _ one_lt_two]
    · rw [decide_eq_false hpow, ite_eq_right (by decide)]
      have hDpos : 0 < q ^ m := Nat.pow_pos (by omega)
      have hnot_pow : ∀ e, q ^ m ≠ 2 ^ e := by
        intro e he
        have hq_dvd : q ∣ 2 ^ e := he ▸ dvd_pow_self q (by omega : m ≠ 0)
        obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
        apply hpow
        rw [Nat.log2_eq_log_two, Nat.log_pow one_lt_two]
      have hlt : 2 ^ Nat.log 2 (q ^ m) < q ^ m :=
        lt_of_le_of_ne (Nat.pow_log_le_self 2 hDpos.ne') (Ne.symm (hnot_pow _))
      have hle : q ^ m ≤ 2 ^ (Nat.log 2 (q ^ m) + 1) :=
        (Nat.lt_pow_succ_log_self one_lt_two (q ^ m)).le
      exact le_antisymm ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt)
        (Nat.clog_le_of_le_pow hle)

/-! ### Space Bounds for `powLog` and `powClog` -/

private theorem powLogPrec_le_poly (q i : ℕ) :
    powLogPrec q i ≤ 32 * (powLogPrimes q i + 1) ^ 2 := by
  set s := powLogPrimes q i
  have hob_le : oddPrimeBound s ≤ 16 * (s + 1) ^ 2 := by
    rw [oddPrimeBound_eq]
    have hlog : Nat.log 2 (s + 3) ≤ s + 3 := Nat.log_le_self 2 _
    have hs1 : 1 ≤ s + 1 := by omega
    have hsq : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow 2 _ hs1
    have h3 : s + 3 ≤ 3 * (s + 1) := by omega
    have h2 : 2 * Nat.log 2 (s + 3) + 4 ≤ 5 * (s + 1) := by
      have hs2 : 2 ≤ s := by dsimp only [s, powLogPrimes]; omega
      omega
    have hmul := Nat.mul_le_mul h3 h2
    have : 3 * (s + 1) * (5 * (s + 1)) = 15 * (s + 1) ^ 2 := by ring
    omega
  have hw_le : Nat.log2 (oddPrimeBound s) + 1 ≤ 8 * (s + 1) := by
    have h1 := Nat.log_mono_right (b := 2) hob_le
    have hlt : 16 * (s + 1) ^ 2 < 2 ^ (5 + 2 * (s + 1)) := by
      have hlt1 : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      have hpow2 : (s + 1) ^ 2 < 2 ^ (2 * (s + 1)) := by
        calc (s + 1) ^ 2 < (2 ^ (s + 1)) ^ 2 := Nat.pow_lt_pow_left hlt1 (by decide)
          _ = 2 ^ (2 * (s + 1)) := by rw [← pow_mul, mul_comm]
      calc 16 * (s + 1) ^ 2 < 32 * 2 ^ (2 * (s + 1)) := Nat.mul_lt_mul'' (by decide) hpow2
        _ = 2 ^ (5 + 2 * (s + 1)) := by rw [pow_add]; norm_num
    have h2 : Nat.log 2 (16 * (s + 1) ^ 2) < 5 + 2 * (s + 1) :=
      Nat.log_lt_of_lt_pow (by positivity) hlt
    have h12 : Nat.log 2 (oddPrimeBound s) ≤ 5 + 2 * (s + 1) := h1.trans h2.le
    rw [Nat.log2_eq_log_two]
    have : 2 ≤ s := by dsimp only [s, powLogPrimes]; omega
    omega
  unfold powLogPrec
  dsimp only
  have hmul : s * (Nat.log2 (oddPrimeBound s) + 1) ≤ (s + 1) * (8 * (s + 1)) :=
    Nat.mul_le_mul (by omega) hw_le
  have hsq : (s + 1) * (8 * (s + 1)) = 8 * (s + 1) ^ 2 := by ring
  have h1 : s + 1 ≤ (s + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  dsimp only [s] at hmul hsq h1 h2 ⊢
  omega

private theorem length_encNat_powLogPrimes_le (q i : ℕ) :
    (encNat (powLogPrimes q i)).length ≤ 2 * ((encNat2 (q, i)).length + 1) + 8 := by
  have hi_lt : i < 2 ^ (encNat i).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self i
  have hq_le : Nat.log2 q + 1 ≤ (encNat q).length + 1 :=
    Nat.add_le_add_right (natLog2_le_length_encNat q) 1
  have hq_lt : Nat.log2 q + 1 < 2 ^ ((encNat q).length + 1) :=
    lt_of_le_of_lt hq_le Nat.lt_two_pow_self
  have hmul_lt : i * (Nat.log2 q + 1) < 2 ^ ((encNat i).length + (encNat q).length + 1) := by
    rw [show (encNat i).length + (encNat q).length + 1 =
      (encNat i).length + ((encNat q).length + 1) by omega, pow_add]
    exact Nat.mul_lt_mul'' hi_lt hq_lt
  have hlt : powLogPrimes q i < 2 ^ ((encNat i).length + (encNat q).length + 4) := by
    unfold powLogPrimes
    have : 2 ^ ((encNat i).length + (encNat q).length + 4) =
        8 * 2 ^ ((encNat i).length + (encNat q).length + 1) := by
      rw [show (encNat i).length + (encNat q).length + 4 =
        ((encNat i).length + (encNat q).length + 1) + 3 by omega, pow_add]; ring
    have hpos : 1 ≤ 2 ^ ((encNat i).length + (encNat q).length + 1) := Nat.one_le_two_pow
    omega
  have hlen := length_encNat_le_of_lt_two_pow hlt
  have h2 : (encNat q).length + (encNat i).length ≤ (encNat2 (q, i)).length := by enc_len
  omega

private theorem length_encNat_powLogPrec_le (q i : ℕ) :
    (encNat (powLogPrec q i)).length ≤ 32 * ((encNat2 (q, i)).length + 1) + 128 := by
  have hB := powLogPrec_le_poly q i
  have hmp := length_encNat_le_of_le_mul_pow (A := 32) (D := 2) (L := powLogPrimes q i) hB
  have hs32 : Nat.size 32 = 6 := by decide
  rw [hs32] at hmp
  have hlog : Nat.log2 (powLogPrimes q i) ≤ (encNat (powLogPrimes q i)).length :=
    natLog2_le_length_encNat _
  have hsl := length_encNat_powLogPrimes_le q i
  omega

theorem powLogPrimes_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => powLogPrimes p.1 p.2)
      encNat2 encNat fun p => (encNat2 p).length := by
  have hq := fst encNat encNat; have hi := snd encNat encNat
  exact budget_natAdd (budget_natMul hi (budget_natSucc (budget_natLog2 hq))) (bNatConst 2)

theorem powLogPrec_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => powLogPrec p.1 p.2)
      encNat2 encNat fun p => (encNat2 p).length := by
  have hs := powLogPrimes_inSpace
  have hw := budget_natSucc (budget_natLog2 (budget_oddPrimeBound hs))
  exact budget_natAdd (budget_natAdd (budget_natMul hs hw) hs) (bNatConst 4)

theorem powLogColSum_inSpace :
    ComputableInSpace
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => powLogColSum p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encNat5 encNat fun p => (encNat5 p).length := by
  let encSt := encPair encNat5 encNat2
  have hstep : ComputableInSpace powLogColStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encNat5 encNat2; have h2 := snd encNat5 encNat2
    have hq := fst' h1; have hi := fst' (snd' h1)
    have he := fst' (snd' (snd' h1)); have hB := fst' (snd' (snd' (snd' h1)))
    have hb := snd' (snd' (snd' (snd' h1)))
    have hu := fst' h2; have hacc := snd' h2
    have hs := budget_comp_linear powLogPrimes_inSpace (budget_prod hq hi)
    have hp := budget_nthOddPrime hu
    have hyM := budget_modPowSafe hq hi hp
    have hzM := budget_natMod
      (budget_natAdd hyM (budget_natSub hp (budget_modPowSafe (bNatConst 2) he hp))) hp
    have hdb := budget_sliceDyadicBit (bNatConst 0) hs hu hzM hB hb
    exact budget_prod h1 (budget_prod (budget_natSucc hu) (budget_natAdd hacc hdb))
  have h1 := inSpace_id encNat5
  have hq := fst encNat encNat4; have hi := fst' (snd encNat encNat4)
  have hs := budget_comp_linear powLogPrimes_inSpace (budget_prod hq hi)
  have hinit : ComputableInSpace (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => (p, (0, 0)))
      encNat5 encSt fun p => (encNat5 p).length :=
    budget_prod h1 (budget_const (encB := encNat2) (0, 0))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => powLogPrimes p.1 p.2.1)
    (init := fun p => (p, (0, 0))) (step := powLogColStep)
    (B := fun p => 32 * ((encNat5 p).length + 1))
    hs hinit hstep
    (fun p k hk => by
      rcases p with ⟨q, i, e, B, b⟩
      rw [powLogColStep_iter]
      have hsum_le : (∑ u ∈ Finset.range k,
          sliceDyadicBit 0 (powLogPrimes q i) u
            ((modPowSafe q i (oddPrime u) + (oddPrime u - modPowSafe 2 e (oddPrime u))) %
              oddPrime u) B b) ≤ k := by
        calc _ ≤ ∑ _u ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ => sliceDyadicBit_le_one ..
          _ = k := by simp
      have hsl := length_encNat_powLogPrimes_le q i
      have hlk : (encNat k).length ≤ (encNat (powLogPrimes q i)).length := length_encNat_mono hk
      have hlsum : (encNat (∑ u ∈ Finset.range k, _)).length ≤ (encNat (powLogPrimes q i)).length :=
        (length_encNat_mono hsum_le).trans hlk
      have h2le5 : (encNat2 (q, i)).length ≤ (encNat5 (q, i, e, B, b)).length := by enc_len
      enc_len [encSt] at hsl hlk hlsum h2le5 ⊢)
    (linear_mul 32)
  exact snd' (snd' hiter)

theorem powLogTest_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ => powLogTest p.1 p.2.1 p.2.2)
      encNat3 encBool fun p => (encNat3 p).length := by
  let encCfg := encPair encNat (encPair encNat (encPair encNat (encPair encNat encBool)))
  let encSt := encPair encCfg encNat2
  have hstep : ComputableInSpace powLogRippleStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encCfg encNat2; have h2 := snd encCfg encNat2
    have hq := fst' h1; have hi := fst' (snd' h1)
    have he := fst' (snd' (snd' h1)); have hB := fst' (snd' (snd' (snd' h1)))
    have hsh := snd' (snd' (snd' (snd' h1)))
    have hb := fst' h2; have hc := snd' h2
    have hcs0 := budget_comp_linear powLogColSum_inSpace
      (budget_prod hq (budget_prod hi (budget_prod he (budget_prod hB hb))))
    have hcond := budget_finite (encC := encBool) (fun x : Bool × Bool => x.1 && x.2)
      (budget_prod hsh (budget_natEq hb (budget_natPred hB)))
    have hcs := budget_natAdd hcs0 (budget_ite hcond (bNatConst 1) (bNatConst 0))
    have hc' := budget_natDiv (budget_natAdd hc hcs) (bNatConst 2)
    refine (budget_prod h1 (budget_prod (budget_natSucc hb) hc')).of_enc_eq fun st => ?_
    rcases st with ⟨⟨q, i, e, B, sh⟩, b, c⟩; rfl
  have hq := fst encNat encNat2; have hi := fst' (snd encNat encNat2)
  have he := snd' (snd encNat encNat2)
  have hs := budget_comp_linear powLogPrimes_inSpace (budget_prod hq hi)
  have hB := budget_comp_linear powLogPrec_inSpace (budget_prod hq hi)
  have hrun (useShift : Bool) (initCarry : ℕ × ℕ × ℕ → ℕ)
      (hinitC : ComputableInSpace initCarry encNat3 encNat fun p => (encNat3 p).length)
      (hC_le : ∀ p, initCarry p ≤ powLogPrimes p.1 p.2.1) :
      ComputableInSpace
        (fun p : ℕ × ℕ × ℕ =>
          (powLogRippleStep^[powLogPrec p.1 p.2.1]
            ((p.1, p.2.1, p.2.2, powLogPrec p.1 p.2.1, useShift), (0, initCarry p))).2.2)
        encNat3 encNat fun p => (encNat3 p).length := by
    have hinit : ComputableInSpace
        (fun p : ℕ × ℕ × ℕ =>
          ((p.1, p.2.1, p.2.2, powLogPrec p.1 p.2.1, useShift), (0, initCarry p)))
        encNat3 encSt fun p => (encNat3 p).length :=
      budget_prod (budget_prod hq (budget_prod hi (budget_prod he (budget_prod hB
        (bBoolConst useShift))))) (budget_prod (bNatConst 0) hinitC)
    have hiter := budget_iterate
      (n := fun p : ℕ × ℕ × ℕ => powLogPrec p.1 p.2.1)
      (init := fun p => ((p.1, p.2.1, p.2.2, powLogPrec p.1 p.2.1, useShift), (0, initCarry p)))
      (step := powLogRippleStep)
      (B := fun p => 1024 * ((encNat3 p).length + 1))
      hB hinit hstep
      (fun p k hk => by
        rcases p with ⟨q, i, e⟩
        dsimp only at hk ⊢
        set st0 := ((q, i, e, powLogPrec q i, useShift), (0, initCarry (q, i, e)))
        have hinv : ∀ t,
            let st := powLogRippleStep^[t] st0
            st.1 = (q, i, e, powLogPrec q i, useShift) ∧ st.2.1 = t ∧
            st.2.2 ≤ powLogPrimes q i + 1 := by
          intro t; induction t with
          | zero =>
            have hC := hC_le (q, i, e)
            dsimp only at hC
            exact ⟨rfl, rfl, by simpa [st0] using hC.trans (by omega)⟩
          | succ t iht =>
            rw [Function.iterate_succ_apply']
            obtain ⟨i1, i2, i3⟩ := iht
            rcases hst : powLogRippleStep^[t] st0 with ⟨a1, b1, c1⟩
            rw [hst] at i1 i2 i3; dsimp only at i1 i2 i3; rcases i1 with rfl
            dsimp only [powLogRippleStep]; rw [i2]
            refine ⟨rfl, rfl, ?_⟩
            have hcs_le : powLogColSum q i e (powLogPrec q i) t ≤ powLogPrimes q i := by
              unfold powLogColSum; rw [powLogColStep_iter]
              calc _ ≤ ∑ _u ∈ Finset.range (powLogPrimes q i), 1 :=
                    Finset.sum_le_sum fun _ _ => sliceDyadicBit_le_one ..
                _ = powLogPrimes q i := by simp
            have hadd : (if useShift && decide (t = powLogPrec q i - 1) then 1 else 0) ≤ 1 := by
              split_ifs <;> omega
            omega
        obtain ⟨i1, i2, i3⟩ := hinv k
        have hBlen := length_encNat_powLogPrec_le q i
        have hlk : (encNat k).length ≤ (encNat (powLogPrec q i)).length := length_encNat_mono hk
        have hsl := length_encNat_powLogPrimes_le q i
        have hlc : (encNat (powLogRippleStep^[k] st0).2.2).length ≤
            (encNat (powLogPrimes q i)).length + 2 := by
          have hs_lt : powLogPrimes q i < 2 ^ (encNat (powLogPrimes q i)).length := by
            rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self _
          have : powLogPrimes q i + 1 < 2 ^ ((encNat (powLogPrimes q i)).length + 2) := by
            have : 1 ≤ 2 ^ (encNat (powLogPrimes q i)).length := Nat.one_le_two_pow
            rw [pow_add]; omega
          exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt i3 this)
        have h2le3 : (encNat2 (q, i)).length ≤ (encNat3 (q, i, e)).length := by enc_len
        have heq : powLogRippleStep^[k] st0 =
            ((q, i, e, powLogPrec q i, useShift), (k, (powLogRippleStep^[k] st0).2.2)) := by
          ext <;> simp [i1, i2, st0]
        change (encSt (powLogRippleStep^[k] st0)).length ≤ _
        rw [heq]
        enc_len [encSt, encCfg] at hBlen hlk hsl hlc h2le3 ⊢)
      (linear_mul 1024)
    exact snd' (snd' hiter)
  exact budget_natEq
    (hrun true (fun _ => 0) (bNatConst 0) (fun _ => Nat.zero_le _))
    (hrun false (fun p => powLogPrimes p.1 p.2.1) hs (fun _ => le_rfl))

theorem powLog_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => powLog p.1 p.2)
      encNat2 encNat fun p => (encNat2 p).length := by
  let encSt := encPair encNat2 (encPair encNat encBool)
  have hstep : ComputableInSpace powLogScanStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encNat2 (encPair encNat encBool)
    have h2 := snd encNat2 (encPair encNat encBool)
    have hq := fst' h1; have hi := snd' h1
    have he := fst' h2; have hst := snd' h2
    have htest := budget_comp_linear powLogTest_inSpace
      (budget_prod hq (budget_prod hi (budget_natSucc he)))
    have hbranch := budget_ite htest
      (budget_prod h1 (budget_prod (budget_natSucc he) (bBoolConst false)))
      (budget_prod h1 (budget_prod he (bBoolConst true)))
    refine (budget_ite hst (inSpace_id encSt) hbranch).of_enc_eq fun st => ?_
    rcases st with ⟨⟨q, i⟩, e, stopped⟩; unfold powLogScanStep; cases stopped <;> simp
  have h1 := inSpace_id encNat2
  have hq := fst encNat encNat; have hi := snd encNat encNat
  have hbound := budget_natMul hi (budget_natSucc (budget_natLog2 hq))
  have hinit : ComputableInSpace (fun p : ℕ × ℕ => (p, (0, false)))
      encNat2 encSt fun p => (encNat2 p).length :=
    budget_prod h1 (budget_const (encB := encPair encNat encBool) (0, false))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ => p.2 * (Nat.log2 p.1 + 1))
    (init := fun p => (p, (0, false))) (step := powLogScanStep)
    (B := fun p => 128 * ((encNat2 p).length + 1))
    hbound hinit hstep
    (fun p k hk => by
      rcases p with ⟨q, i⟩
      dsimp only at hk
      have hinv : ∀ t, (powLogScanStep^[t] ((q, i), (0, false))).1 = (q, i) ∧
          (powLogScanStep^[t] ((q, i), (0, false))).2.1 ≤ t := fun t => by
        induction t with
        | zero => exact ⟨rfl, le_rfl⟩
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          rcases hst : powLogScanStep^[t] ((q, i), (0, false)) with ⟨p1, e1, st1⟩
          rw [hst] at iht; dsimp only [powLogScanStep] at iht ⊢
          split_ifs
          · exact ⟨iht.1, iht.2.trans (Nat.le_succ _)⟩
          · exact ⟨iht.1, by dsimp only; omega⟩
          · exact ⟨iht.1, iht.2.trans (Nat.le_succ _)⟩
      obtain ⟨i1, i2⟩ := hinv k
      have hle_s : (powLogScanStep^[k] ((q, i), (0, false))).2.1 ≤ powLogPrimes q i :=
        (i2.trans hk).trans (by unfold powLogPrimes; omega)
      have hsl := (length_encNat_mono hle_s).trans (length_encNat_powLogPrimes_le q i)
      have heq : powLogScanStep^[k] ((q, i), (0, false)) =
          ((q, i), ((powLogScanStep^[k] ((q, i), (0, false))).2.1,
            (powLogScanStep^[k] ((q, i), (0, false))).2.2)) := by
        ext <;> simp [i1]
      rw [heq]; enc_len [encSt] at hsl ⊢)
    (linear_mul 128)
  have htriv := budget_finite (encC := encBool) (fun x : Bool × Bool => x.1 || x.2)
    (budget_prod (budget_natLt hq (bNatConst 2)) (budget_natEq hi (bNatConst 0)))
  refine (budget_ite htriv (bNatConst 0) (fst' (snd' hiter))).of_enc_eq fun p => ?_
  rcases p with ⟨q, i⟩
  unfold powLog
  by_cases h1 : q ≤ 1 <;> by_cases h2 : i = 0 <;> simp [h1, h2, show q < 2 ↔ q ≤ 1 by omega]

theorem budget_powLog {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {q i : α → ℕ} (hq : ComputableInSpace q encIn encNat Bs)
    (hi : ComputableInSpace i encIn encNat Bs) :
    ComputableInSpace (fun x => powLog (q x) (i x)) encIn encNat Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ => powLog p.1 p.2)
    powLog_inSpace (budget_prod hq hi)).of_enc_eq fun _ => rfl

theorem isPowTwoNat_inSpace :
    ComputableInSpace isPowTwoNat encNat encBool fun q => (encNat q).length := by
  let encSt := encPair encNat encBool
  have hstep : ComputableInSpace isPowTwoStep encSt encSt fun st => (encSt st).length := by
    have hn := fst encNat encBool; have hok := snd encNat encBool
    have hdiv := budget_ite (budget_natEq (budget_natMod hn (bNatConst 2)) (bNatConst 0))
      (budget_prod (budget_natDiv hn (bNatConst 2)) hok)
      (budget_prod (bNatConst 1) (bBoolConst false))
    refine (budget_ite (budget_natLt hn (bNatConst 2)) (inSpace_id encSt) hdiv).of_enc_eq
      fun st => ?_
    unfold isPowTwoStep
    by_cases h1 : st.1 < 2 <;> by_cases h2 : st.1 % 2 = 0 <;> simp [h1, h2]
  have hq := inSpace_id encNat
  have hiter := budget_iterate
    (n := fun q : ℕ => Nat.log2 q + 1)
    (init := fun q => (q, true)) (step := isPowTwoStep)
    (B := fun q => 8 * ((encNat q).length + 1))
    (budget_natSucc (budget_natLog2 hq)) (budget_prod hq (bBoolConst true)) hstep
    (fun q k _ => by
      have hle : ∀ t, (isPowTwoStep^[t] (q, true)).1 ≤ max q 1 := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          dsimp only [isPowTwoStep]
          split_ifs
          · exact iht
          · exact (Nat.div_le_self _ 2).trans iht
          · exact le_max_right _ _
      have h1 : (encNat (isPowTwoStep^[k] (q, true)).1).length ≤ (encNat q).length + 2 := by
        rcases Nat.eq_zero_or_pos q with rfl | hqp
        · have hle1 : (isPowTwoStep^[k] (0, true)).1 ≤ 1 := by simpa using hle k
          exact (length_encNat_mono hle1).trans (by rw [encNat_apply, encNat_apply]; decide)
        · have : max q 1 = q := max_eq_left hqp
          exact (length_encNat_mono (this ▸ hle k)).trans (by omega)
      have heq : isPowTwoStep^[k] (q, true) =
          ((isPowTwoStep^[k] (q, true)).1, (isPowTwoStep^[k] (q, true)).2) := rfl
      rw [heq]; enc_len [encSt] at h1 ⊢)
    (linear_mul 8)
  refine (budget_ite (budget_natEq hq (bNatConst 0)) (bBoolConst false) (snd' hiter)).of_enc_eq
    fun q => ?_
  unfold isPowTwoNat
  by_cases hq0 : q = 0 <;> simp [hq0]

theorem powClog_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ => powClog p.1 p.2)
      encNat2 encNat fun p => (encNat2 p).length := by
  have hq := fst encNat encNat; have hm := snd encNat encNat
  have htriv := budget_finite (encC := encBool) (fun x : Bool × Bool => x.1 || x.2)
    (budget_prod (budget_natLt hq (bNatConst 2)) (budget_natEq hm (bNatConst 0)))
  have hpow2 := budget_comp_linear isPowTwoNat_inSpace hq
  have hres := budget_ite htriv (bNatConst 0)
    (budget_ite hpow2 (budget_natMul hm (budget_natLog2 hq))
      (budget_natSucc (budget_powLog hq hm)))
  refine hres.of_enc_eq fun p => ?_
  rcases p with ⟨q, m⟩
  unfold powClog
  by_cases h1 : q ≤ 1 <;> by_cases h2 : m = 0 <;> simp [h1, h2, show q < 2 ↔ q ≤ 1 by omega]

theorem budget_powClog {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {q m : α → ℕ} (hq : ComputableInSpace q encIn encNat Bs)
    (hm : ComputableInSpace m encIn encNat Bs) :
    ComputableInSpace (fun x => powClog (q x) (m x)) encIn encNat Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ => powClog p.1 p.2)
    powClog_inSpace (budget_prod hq hm)).of_enc_eq fun _ => rfl

end Papers.arxiv_2602_21088
