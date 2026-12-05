module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Panthakan Boonsuriyatham,
"Good Integers: (T,k)-Subclasses and Applications to Galois Duality in Coding Theory",
arXiv:2605.27933 (v1), https://arxiv.org/abs/2605.27933. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_27933.GoodIntegers

import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Explicit Decision Algorithm and Worked Examples for `(T, k)`-Good Integers

Given nonzero coprime integers `a` and `b` and integers `0 ≤ T < k`, deciding whether a positive
integer `d` belongs to `G_{(T, k)}(a, b)` and constructing an explicit positive exponent `s` with
`d ∣ a ^ (k * s + T) + b ^ (k * s + T)` decomposes into solving local congruences modulo odd prime
powers dividing the odd part of `d`, combining them via the Chinese remainder theorem, and checking
the `2`-adic valuation and exponent-parity constraints coming from the `2`-part of `d`. All results
in this module are proved under standard Lean axioms.

## Main declarations

* `computeModRatioOrder`: computable multiplicative order of `(a : ZMod m) * (b : ZMod m)⁻¹`,
  proved equal to `modRatioOrder` (`computeModRatioOrder_eq_modRatioOrder`).
* `algLocalCongruence`, `algCombineCongruences`, `algOddPartCongruence`, `algGoodExponent`:
  executable step-by-step decision and exponent-construction functions.
* `algGoodExponent_some_spec`, `mem_tkGoodIntegers_of_algGoodExponent_eq_some`,
  `isSome_algGoodExponent_iff`, `algGoodExponent_eq_none_iff`: soundness and completeness of
  `algGoodExponent` with respect to `tkGoodIntegers`.
* `seven_not_mem_tkGoodIntegers_three_one_one_six`,
  `seven_mem_tkGoodIntegers_three_one_three_six`,
  `twentyEight_not_mem_tkGoodIntegers_three_one_one_six`,
  `twentyEight_mem_tkGoodIntegers_three_one_three_six`: worked memberships and non-memberships for
  `a = 3`, `b = 1`, `k = 6`, `d ∈ {7, 28}`, and `T ∈ {1, 3}`.
* `tkGoodIntegers_three_one_zero_six_inter_Icc`, `tkGoodIntegers_three_one_one_six_inter_Icc`,
  `tkGoodIntegers_three_one_two_six_inter_Icc`, `tkGoodIntegers_three_one_three_six_inter_Icc`,
  `tkGoodIntegers_three_one_four_six_inter_Icc`, `tkGoodIntegers_three_one_five_six_inter_Icc`:
  complete determination of `G_{(T, 6)}(3, 1) ∩ {1, …, 100}` for `0 ≤ T < 6`.

## Source correspondence

Formalizes Section 3 of Somphong Jitman and Panthakan Boonsuriyatham,
*Good Integers: `(T,k)`-Subclasses and Applications to Galois Duality in Coding Theory*,
`arXiv:2605.27933v1`:
* `\label{alg:good}`: `computeModRatioOrder`, `algLocalCongruence`, `algCombineCongruences`,
  `algOddPartCongruence`, `algGoodExponent`, `algGoodExponent_some_spec`,
  `mem_tkGoodIntegers_of_algGoodExponent_eq_some`, `isSome_algGoodExponent_iff`,
  `algGoodExponent_eq_none_iff`.
* Worked example for `a = 3`, `b = 1`, `k = 6`, `d ∈ {7, 28}` (`main.tex` lines 1381–1453):
  `modRatioOrder_three_one_seven`, `algGoodExponent_three_one_seven_and_twentyEight`,
  `seven_not_mem_tkGoodIntegers_three_one_one_six`,
  `seven_mem_tkGoodIntegers_three_one_three_six`,
  `twentyEight_not_mem_tkGoodIntegers_three_one_one_six`,
  `twentyEight_mem_tkGoodIntegers_three_one_three_six`.
* `\label{tab:36-good}` (`main.tex` lines 1457–1490):
  `tkGoodIntegers_three_one_zero_six_inter_Icc`, `tkGoodIntegers_three_one_one_six_inter_Icc`,
  `tkGoodIntegers_three_one_two_six_inter_Icc`, `tkGoodIntegers_three_one_three_six_inter_Icc`,
  `tkGoodIntegers_three_one_four_six_inter_Icc`, `tkGoodIntegers_three_one_five_six_inter_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_27933

/-! ### Kernel-reducible arithmetic helpers for executable decision -/

private def fastXgcdAux : ℕ → ℕ → ℤ → ℤ → ℕ → ℤ → ℤ → ℤ × ℤ
  | _, 0, _, _, _, s', t' => (s', t')
  | 0, _ + 1, _, _, _, s', t' => (s', t')
  | fuel + 1, k + 1, s, t, r', s', t' =>
    let q : ℤ := ((r' / (k + 1) : ℕ) : ℤ)
    fastXgcdAux fuel (r' % (k + 1)) (s' - q * s) (t' - q * t) (k + 1) s t

private lemma fastXgcdAux_eq (fuel : ℕ) :
    ∀ (r : ℕ) (s t : ℤ) (r' : ℕ) (s' t' : ℤ),
      r ≤ fuel → fastXgcdAux fuel r s t r' s' t' = (Nat.xgcdAux r s t r' s' t').2 := by
  induction fuel with
  | zero =>
    intro r s t r' s' t' hr
    have hr0 : r = 0 := by omega
    subst hr0
    simp [fastXgcdAux, Nat.xgcd_zero_left]
  | succ fuel ih =>
    intro r s t r' s' t' hr
    rcases r with _ | k
    · simp [fastXgcdAux, Nat.xgcd_zero_left]
    · simp only [fastXgcdAux]
      rw [Nat.xgcdAux_rec (Nat.succ_pos k)]
      have hlt : r' % (k + 1) < k + 1 := Nat.mod_lt r' (Nat.succ_pos k)
      exact ih _ _ _ _ _ _ (by omega)

private def fastXgcd (x y : ℕ) : ℤ × ℤ :=
  fastXgcdAux x x 1 0 y 0 1

private lemma fastXgcd_eq (x y : ℕ) : fastXgcd x y = Nat.xgcd x y := by
  rw [fastXgcd, fastXgcdAux_eq x x 1 0 y 0 1 le_rfl, Nat.xgcdAux_val]

private lemma fastGcdA_eq (x y : ℕ) : (fastXgcd x y).1 = Nat.gcdA x y := by
  rw [Nat.gcdA, fastXgcd_eq]

private def fastZModInv : (m : ℕ) → ZMod m → ZMod m
  | 0, i => Int.sign i
  | n + 1, i => ((fastXgcd i.val (n + 1)).1 : ZMod (n + 1))

private lemma fastZModInv_eq (m : ℕ) (x : ZMod m) : fastZModInv m x = x⁻¹ := by
  rcases m with _ | n
  · rfl
  · simp only [fastZModInv, fastGcdA_eq]
    rfl

private def fastCrtVal (n m a b : ℕ) : ℕ :=
  if n = 0 then a
  else if m = 0 then b
  else
    let cd := fastXgcd n m
    (((n : ℤ) * cd.1 * (b : ℤ) + (m : ℤ) * cd.2 * (a : ℤ)) /
      (Nat.gcd n m : ℤ) % (Nat.lcm n m : ℤ)).toNat

private lemma fastCrtVal_eq {n m a b : ℕ} (h : a ≡ b [MOD Nat.gcd n m]) :
    fastCrtVal n m a b = (Nat.chineseRemainder' h).val := by
  dsimp only [fastCrtVal, Nat.chineseRemainder']
  split_ifs <;> simp [fastXgcd_eq]

private def fastPadicValAux (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ + 1 => 0
  | fuel + 1, n + 1 =>
    if p ≤ 1 then 0
    else if (n + 1) % p = 0 then fastPadicValAux p fuel ((n + 1) / p) + 1
    else 0

private lemma fastPadicValAux_eq (p fuel : ℕ) :
    ∀ n : ℕ, n ≤ fuel → fastPadicValAux p fuel n = padicValNat p n := by
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp [fastPadicValAux, padicValNat, Nat.maxPowDvdDiv]
  | succ fuel ih =>
    intro n hn
    rcases n with _ | k
    · simp [fastPadicValAux, padicValNat, Nat.maxPowDvdDiv]
    · simp only [fastPadicValAux]
      split_ifs with hp1 hmod
      · have hnot : ¬ 1 < p := by omega
        simp [padicValNat, Nat.maxPowDvdDiv, hnot]
      · have hp_gt : 1 < p := by omega
        have hdvd : p ∣ k + 1 := Nat.dvd_of_mod_eq_zero hmod
        have hmul : p * ((k + 1) / p) = k + 1 := Nat.mul_div_cancel' hdvd
        have hq_ne : (k + 1) / p ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
        have hlt : (k + 1) / p < k + 1 := Nat.div_lt_self (Nat.succ_pos k) hp_gt
        rw [ih ((k + 1) / p) (by omega)]
        conv_rhs => rw [padicValNat, ← hmul, Nat.maxPowDvdDiv_base_mul hp_gt hq_ne,
          ← Nat.padicValNat_def]
      · have hndvd : ¬ p ∣ k + 1 := fun hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)
        rw [padicValNat, Nat.maxPowDvdDiv_of_not_dvd hndvd]

private def fastPadicVal (p n : ℕ) : ℕ :=
  fastPadicValAux p n n

private lemma fastPadicVal_eq (p n : ℕ) : fastPadicVal p n = padicValNat p n :=
  fastPadicValAux_eq p n n le_rfl

private def fastMinFac : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k + 2 => ((List.range' 2 (k + 1)).find? (fun d ↦ decide ((k + 2) % d = 0))).getD (k + 2)

private lemma fastMinFac_eq (n : ℕ) : fastMinFac n = n.minFac := by
  rcases n with _ | _ | k
  · exact Nat.minFac_zero.symm
  · exact Nat.minFac_one.symm
  · simp only [fastMinFac]
    set m := (k + 2).minFac
    have hm_two : 2 ≤ m := (Nat.minFac_prime (by omega)).two_le
    have hm_le : m ≤ k + 2 := Nat.minFac_le (by omega)
    have hsplit : List.range' 2 (k + 1) =
        List.range' 2 (m - 2) ++ (m :: List.range' (m + 1) (k + 2 - m)) := by
      have hk : k + 1 = (m - 2) + ((k + 2 - m) + 1) := by omega
      conv_lhs => rw [hk, ← List.range'_append_1]
      rw [show 2 + (m - 2) = m by omega, List.range'_succ]
    have hpref : (List.range' 2 (m - 2)).find?
        (fun d ↦ decide ((k + 2) % d = 0)) = none := by
      rw [List.find?_eq_none]
      intro d hd
      rw [List.mem_range'_1] at hd
      have hndvd : (k + 2) % d ≠ 0 := by
        intro hmod
        have hm_le_d : m ≤ d := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
        omega
      simp [hndvd]
    rw [hsplit, List.find?_append, hpref, Option.none_or, List.find?_cons_of_pos]
    · rfl
    · exact decide_eq_true (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd (k + 2)))

private def fastPrimeFactorsAux : ℕ → ℕ → List ℕ
  | _, 0 => []
  | _, 1 => []
  | 0, _ + 2 => []
  | fuel + 1, k + 2 =>
    let m := fastMinFac (k + 2)
    m :: fastPrimeFactorsAux fuel ((k + 2) / m)

private lemma fastPrimeFactorsAux_eq (fuel : ℕ) :
    ∀ n : ℕ, n ≤ fuel → fastPrimeFactorsAux fuel n = n.primeFactorsList := by
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact Nat.primeFactorsList_zero.symm
  | succ fuel ih =>
    intro n hn
    rcases n with _ | _ | k
    · exact Nat.primeFactorsList_zero.symm
    · exact Nat.primeFactorsList_one.symm
    · simp only [fastPrimeFactorsAux, fastMinFac_eq]
      have hlt : (k + 2) / (k + 2).minFac < k + 2 := Nat.factors_lemma
      rw [ih _ (by omega), ← Nat.primeFactorsList_add_two]

private def fastPrimeFactorsList (n : ℕ) : List ℕ :=
  fastPrimeFactorsAux n n

private lemma fastPrimeFactorsList_eq (n : ℕ) : fastPrimeFactorsList n = n.primeFactorsList :=
  fastPrimeFactorsAux_eq n n le_rfl

/-! ### Computable multiplicative order modulo `m` -/

/-- Computable multiplicative order of the residue `(a : ZMod m) * (b : ZMod m)⁻¹` modulo `m`. -/
def computeModRatioOrder (a b : ℤ) (m : ℕ) : ℕ :=
  let x : ZMod m := (a : ZMod m) * fastZModInv m (b : ZMod m)
  ((List.range' 1 (max m 2)).find? (fun r ↦ decide (x ^ r = 1))).getD 0

theorem computeModRatioOrder_def (a b : ℤ) (m : ℕ) :
    computeModRatioOrder a b m =
      let x : ZMod m := (a : ZMod m) * (b : ZMod m)⁻¹
      ((List.range' 1 (max m 2)).find? (fun r ↦ decide (x ^ r = 1))).getD 0 := by
  simp only [computeModRatioOrder, fastZModInv_eq]

private lemma orderOf_zmod_le_max_two {m : ℕ} (x : ZMod m) (hpos : 0 < orderOf x) :
    orderOf x ≤ max m 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · let e : ZMod 0 ≃* ℤ :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have hord : orderOf (e x) = orderOf x := MulEquiv.orderOf_eq e x
    rw [← hord] at hpos ⊢
    set y : ℤ := e x
    have hu : IsUnit y := (orderOf_pos_iff.mp hpos).isUnit
    rcases Int.isUnit_iff.mp hu with hy1 | hyneg1
    · rw [hy1, orderOf_one]
      omega
    · have h2 : orderOf y = 2 := by
        rw [hyneg1]; exact orderOf_eq_prime (by norm_num) (by norm_num)
      omega
  · have : NeZero m := ⟨hm⟩
    calc orderOf x ≤ Fintype.card (ZMod m) := orderOf_le_card_univ
      _ = m := ZMod.card m
      _ ≤ max m 2 := le_max_left m 2

/-- `computeModRatioOrder` agrees with `modRatioOrder` for all integers `a`, `b` and moduli `m`. -/
@[simp] theorem computeModRatioOrder_eq_modRatioOrder (a b : ℤ) (m : ℕ) :
    computeModRatioOrder a b m = modRatioOrder a b m := by
  rw [computeModRatioOrder_def, modRatioOrder_def]
  dsimp only
  set x : ZMod m := (a : ZMod m) * (b : ZMod m)⁻¹
  set d := orderOf x
  set n := max m 2
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hnone : (List.range' 1 n).find? (fun r ↦ decide (x ^ r = 1)) = none := by
      rw [List.find?_eq_none]
      intro r hr
      rw [List.mem_range'] at hr
      obtain ⟨i, -, rfl⟩ := hr
      simp [(orderOf_eq_zero_iff'.mp hd0) (1 + i) (by omega)]
    simp [hnone, hd0]
  · have hd_le : d ≤ n := orderOf_zmod_le_max_two x hd_pos
    have hsplit : List.range' 1 n =
        List.range' 1 (d - 1) ++ (d :: List.range' (d + 1) (n - d)) := by
      have hn : n = (d - 1) + ((n - d) + 1) := by omega
      conv_lhs => rw [hn, ← List.range'_append_1]
      rw [show 1 + (d - 1) = d by omega, List.range'_succ]
    have hpref : (List.range' 1 (d - 1)).find? (fun r ↦ decide (x ^ r = 1)) = none := by
      rw [List.find?_eq_none]
      intro r hr
      rw [List.mem_range'_1] at hr
      have hne : x ^ r ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
      simp [hne]
    rw [hsplit, List.find?_append, hpref, Option.none_or, List.find?_cons_of_pos]
    · rfl
    · simp [d, pow_orderOf_eq_one]

/-! ### Step-by-step explicit decision and exponent-construction algorithm -/

/-- Local congruence solver for a prime-power modulus `m`: computes `t = ord_m(a * b⁻¹)`,
`g = gcd(k, t)`, `L_i = t / g`, and `c = t / 2 - T`; returns `none` if `t` is zero or odd or
`g ∤ c`, and otherwise solves `k * s ≡ c (mod t)` to return `some (s_i, L_i)` describing the
solution class `s ≡ s_i (mod L_i)`. -/
def algLocalCongruence (a b : ℤ) (T k m : ℕ) : Option (ℕ × ℕ) :=
  let t := computeModRatioOrder a b m
  let g := Nat.gcd k t
  let L_i := t / g
  let c : ℤ := ((t / 2 : ℕ) : ℤ) - (T : ℤ)
  if t = 0 ∨ t % 2 ≠ 0 ∨ c % (g : ℤ) ≠ 0 then
    none
  else
    some ((((fastXgcd k t).1 * (c / (g : ℤ))) % (L_i : ℤ)).toNat, L_i)

theorem algLocalCongruence_def (a b : ℤ) (T k m : ℕ) :
    algLocalCongruence a b T k m =
      let t := computeModRatioOrder a b m
      let g := Nat.gcd k t
      let L_i := t / g
      let c : ℤ := ((t / 2 : ℕ) : ℤ) - (T : ℤ)
      if t = 0 ∨ t % 2 ≠ 0 ∨ c % (g : ℤ) ≠ 0 then
        none
      else
        some (((Nat.gcdA k t * (c / (g : ℤ))) % (L_i : ℤ)).toNat, L_i) := by
  simp only [algLocalCongruence, fastGcdA_eq]

/-- Combine a list of congruences `s ≡ s_i (mod L_i)` via the Chinese remainder theorem, returning
`some (s₀, L)` with `L = lcm_i L_i` if consistent and `none` if inconsistent. -/
def algCombineCongruences : List (ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => some (0, 1)
  | (s_i, L_i) :: rest =>
    match algCombineCongruences rest with
    | none => none
    | some (s_acc, L_acc) =>
      if s_acc ≡ s_i [MOD Nat.gcd L_acc L_i] then
        some (fastCrtVal L_acc L_i s_acc s_i, Nat.lcm L_acc L_i)
      else
        none

@[simp] theorem algCombineCongruences_nil : algCombineCongruences [] = some (0, 1) := by rfl

theorem algCombineCongruences_cons (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    algCombineCongruences (p :: rest) =
      match algCombineCongruences rest with
      | none => none
      | some (s_acc, L_acc) =>
        if h : s_acc ≡ p.1 [MOD Nat.gcd L_acc p.2] then
          some ((Nat.chineseRemainder' h).val, Nat.lcm L_acc p.2)
        else
          none := by
  rcases p with ⟨s_i, L_i⟩
  simp only [algCombineCongruences]
  cases algCombineCongruences rest with
  | none => rfl
  | some acc =>
    rcases acc with ⟨s_acc, L_acc⟩
    dsimp only
    split_ifs with h
    · rw [fastCrtVal_eq h]
    · rfl

/-- Solve the odd-part congruence system for an odd positive integer `d₀`: factors `d₀` into prime
powers when `1 < d₀`, solves each local congruence, and combines the resulting congruences modulo
`L = lcm_i L_i`, returning `some (1, 1)` when `d₀ ≤ 1`. -/
def algOddPartCongruence (a b : ℤ) (T k d₀ : ℕ) : Option (ℕ × ℕ) :=
  if 1 < d₀ then
    match (fastPrimeFactorsList d₀).dedup.mapM
        (fun p ↦ algLocalCongruence a b T k (p ^ fastPadicVal p d₀)) with
    | none => none
    | some congs => algCombineCongruences congs
  else
    some (1, 1)

theorem algOddPartCongruence_def (a b : ℤ) (T k d₀ : ℕ) :
    algOddPartCongruence a b T k d₀ =
      if 1 < d₀ then
        match d₀.primeFactorsList.dedup.mapM
            (fun p ↦ algLocalCongruence a b T k (p ^ padicValNat p d₀)) with
        | none => none
        | some congs => algCombineCongruences congs
      else
        some (1, 1) := by
  simp only [algOddPartCongruence, fastPrimeFactorsList_eq, fastPadicVal_eq]
  rfl

/-- Explicit decision and exponent-construction procedure for `(T, k)`-good integers: returns
`some s` with `0 < s` and `(d : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T)` when `d` is `(T, k)`-good
with respect to coprime nonzero integers `a`, `b` and `0 ≤ T < k`, and returns `none` otherwise. -/
def algGoodExponent (a b : ℤ) (T k d : ℕ) : Option ℕ :=
  if d = 0 ∨ k = 0 ∨ Nat.gcd d (a * b).natAbs ≠ 1 then
    none
  else
    let ε := fastPadicVal 2 d
    let d₀ := d / 2 ^ ε
    if 1 ≤ ε ∧ (a % 2 = 0 ∨ b % 2 = 0) then
      none
    else
      match algOddPartCongruence a b T k d₀ with
      | none => none
      | some (s₀, L) =>
        let sPos := if s₀ % L = 0 then L else s₀ % L
        if ε = 0 then
          some sPos
        else if a % 2 ≠ 0 ∧ b % 2 ≠ 0 then
          if ε = 1 then
            some sPos
          else if (a + b) % ((2 : ℤ) ^ ε) ≠ 0 then
            none
          else if (k * sPos + T) % 2 = 1 then
            some sPos
          else if (k * (sPos + L) + T) % 2 = 1 then
            some (sPos + L)
          else
            none
        else
          none

theorem algGoodExponent_def (a b : ℤ) (T k d : ℕ) :
    algGoodExponent a b T k d =
      if d = 0 ∨ k = 0 ∨ Nat.gcd d (a * b).natAbs ≠ 1 then
        none
      else
        let ε := padicValNat 2 d
        let d₀ := d / 2 ^ ε
        if 1 ≤ ε ∧ (a % 2 = 0 ∨ b % 2 = 0) then
          none
        else
          match algOddPartCongruence a b T k d₀ with
          | none => none
          | some (s₀, L) =>
            let sPos := if s₀ % L = 0 then L else s₀ % L
            if ε = 0 then
              some sPos
            else if a % 2 ≠ 0 ∧ b % 2 ≠ 0 then
              if ε = 1 then
                some sPos
              else if (a + b) % ((2 : ℤ) ^ ε) ≠ 0 then
                none
              else if (k * sPos + T) % 2 = 1 then
                some sPos
              else if (k * (sPos + L) + T) % 2 = 1 then
                some (sPos + L)
              else
                none
            else
              none := by
  simp only [algGoodExponent, fastPadicVal_eq]
  rfl

/-! ### Soundness and completeness of the step functions -/

private lemma algLocalCongruence_eq_none {a b : ℤ} {T k m : ℕ}
    (h : algLocalCongruence a b T k m = none) :
    ¬ (Even (modRatioOrder a b m) ∧ 0 < modRatioOrder a b m ∧
      ∃ s : ℕ, k * s + T ≡ modRatioOrder a b m / 2 [MOD modRatioOrder a b m]) := by
  rw [algLocalCongruence_def, computeModRatioOrder_eq_modRatioOrder] at h
  dsimp only at h
  set t := modRatioOrder a b m
  set g := Nat.gcd k t
  set c : ℤ := ((t / 2 : ℕ) : ℤ) - (T : ℤ)
  split_ifs at h with hfail
  rintro ⟨ht_even, ht_pos, s, hmod⟩
  rcases hfail with ht0 | ht_odd | hc_ndvd
  · omega
  · obtain ⟨u, hu⟩ := even_iff_two_dvd.mp ht_even
    omega
  · have hgdvd_c : (g : ℤ) ∣ c := by
      obtain ⟨q, hq⟩ := Nat.modEq_iff_dvd.mp hmod.symm
      obtain ⟨uk, huk⟩ : (g : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left k t)
      obtain ⟨ut, hut⟩ : (g : ℤ) ∣ (t : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right k t)
      refine ⟨uk * (s : ℤ) - ut * q, ?_⟩
      have hc_eq : ((t / 2 : ℕ) : ℤ) - ((k * s + T : ℕ) : ℤ) = c - (k : ℤ) * (s : ℤ) := by
        dsimp only [c]; push_cast; ring
      linear_combination -hq - hc_eq + (s : ℤ) * huk - q * hut
    exact hc_ndvd (Int.emod_eq_zero_of_dvd hgdvd_c)

private lemma algLocalCongruence_eq_some {a b : ℤ} {T k m s_i L_i : ℕ}
    (h : algLocalCongruence a b T k m = some (s_i, L_i)) :
    0 < L_i ∧ Even (modRatioOrder a b m) ∧
      ∀ s : ℕ, s ≡ s_i [MOD L_i] ↔
        k * s + T ≡ modRatioOrder a b m / 2 [MOD modRatioOrder a b m] := by
  rw [algLocalCongruence_def, computeModRatioOrder_eq_modRatioOrder] at h
  dsimp only at h
  set t := modRatioOrder a b m
  set g := Nat.gcd k t
  set c : ℤ := ((t / 2 : ℕ) : ℤ) - (T : ℤ)
  split_ifs at h with hfail
  have ht_ne : t ≠ 0 := fun ht0 ↦ hfail (Or.inl ht0)
  have ht_mod2 : t % 2 = 0 := by
    by_contra hne; exact hfail (Or.inr (Or.inl hne))
  have hc_mod : c % (g : ℤ) = 0 := by
    by_contra hne; exact hfail (Or.inr (Or.inr hne))
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hsi_eq, hLi_eq⟩ := h
  subst hLi_eq
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht_ne
  have ht_even : Even t := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero ht_mod2)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k ht_pos
  have hL_pos : 0 < t / g := Nat.div_pos (Nat.le_of_dvd ht_pos (Nat.gcd_dvd_right k t)) hg_pos
  have hL_posZ : (0 : ℤ) < ((t / g : ℕ) : ℤ) := by exact_mod_cast hL_pos
  have hc_dvd : (g : ℤ) ∣ c := Int.dvd_of_emod_eq_zero hc_mod
  set q : ℤ := c / (g : ℤ)
  have hcq : (g : ℤ) * q = c := Int.mul_ediv_cancel' hc_dvd
  have hsi_cast : (s_i : ℤ) = (Nat.gcdA k t * q) % ((t / g : ℕ) : ℤ) := by
    rw [← hsi_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hL_posZ.ne')
  obtain ⟨u, hu⟩ : ((t / g : ℕ) : ℤ) ∣ Nat.gcdA k t * q - (s_i : ℤ) := by
    rw [hsi_cast, Int.emod_def]
    exact ⟨(Nat.gcdA k t * q) / ((t / g : ℕ) : ℤ), by ring⟩
  have ht_eq : g * (t / g) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right k t)
  have hk_eq : g * (k / g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k t)
  have hkL : (k : ℤ) * ((t / g : ℕ) : ℤ) = ((k / g : ℕ) : ℤ) * (t : ℤ) := by
    have : k * (t / g) = (k / g) * t := by
      calc k * (t / g) = (g * (k / g)) * (t / g) := by rw [hk_eq]
        _ = (k / g) * (g * (t / g)) := by ring
        _ = (k / g) * t := by rw [ht_eq]
    exact_mod_cast this
  have hbez : (g : ℤ) = (k : ℤ) * Nat.gcdA k t + (t : ℤ) * Nat.gcdB k t :=
    Nat.gcd_eq_gcd_ab k t
  have hsi_sol : (t : ℤ) ∣ c - (k : ℤ) * (s_i : ℤ) := by
    refine ⟨Nat.gcdB k t * q + ((k / g : ℕ) : ℤ) * u, ?_⟩
    linear_combination -hcq + q * hbez + (k : ℤ) * hu + u * hkL
  refine ⟨hL_pos, ht_even, fun s ↦ ?_⟩
  have hmod_iff : k * s + T ≡ t / 2 [MOD t] ↔ k * s ≡ k * s_i [MOD t] := by
    rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
    constructor
    · intro h1
      have hB : ((k * s_i : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) =
          (((t / 2 : ℕ) : ℤ) - ((k * s + T : ℕ) : ℤ)) - (c - (k : ℤ) * (s_i : ℤ)) := by
        dsimp only [c]; push_cast; ring
      rw [hB]
      exact dvd_sub h1 hsi_sol
    · intro h2
      have hA : ((t / 2 : ℕ) : ℤ) - ((k * s + T : ℕ) : ℤ) =
          (((k * s_i : ℕ) : ℤ) - ((k * s : ℕ) : ℤ)) + (c - (k : ℤ) * (s_i : ℤ)) := by
        dsimp only [c]; push_cast; ring
      rw [hA]
      exact dvd_add h2 hsi_sol
  rw [hmod_iff]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rw [Nat.modEq_iff_dvd] at hs ⊢
    obtain ⟨v, hv⟩ := hs
    refine ⟨((k / g : ℕ) : ℤ) * v, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul]
    linear_combination (k : ℤ) * hv + v * hkL
  · have hcan := hs.cancel_left_div_gcd ht_pos
    rwa [Nat.gcd_comm t k] at hcan

private lemma algCombineCongruences_eq_some {congs : List (ℕ × ℕ)} {s₀ L : ℕ}
    (hpos : ∀ p ∈ congs, 0 < p.2) (h : algCombineCongruences congs = some (s₀, L)) :
    0 < L ∧ ∀ s : ℕ, s ≡ s₀ [MOD L] ↔ ∀ p ∈ congs, s ≡ p.1 [MOD p.2] := by
  induction congs generalizing s₀ L with
  | nil =>
    rw [algCombineCongruences_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.one_pos, fun s ↦ by simp [Nat.modEq_one]⟩
  | cons hd tl ih =>
    obtain ⟨s_i, L_i⟩ := hd
    have hLi : 0 < L_i := hpos (s_i, L_i) List.mem_cons_self
    have htl : ∀ p ∈ tl, 0 < p.2 := fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)
    rw [algCombineCongruences_cons] at h
    cases hrec : algCombineCongruences tl with
    | none => rw [hrec] at h; simp at h
    | some acc =>
      obtain ⟨s_acc, L_acc⟩ := acc
      rw [hrec] at h
      dsimp only at h
      split_ifs at h with hcompat
      obtain ⟨hLacc, hiff_tl⟩ := ih htl hrec
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hs₀_eq, hL_eq⟩ := h
      subst hs₀_eq; subst hL_eq
      have hcrt := (Nat.chineseRemainder' hcompat).prop
      refine ⟨Nat.lcm_pos hLacc hLi, fun s ↦ ?_⟩
      rw [← Nat.modEq_and_modEq_iff_modEq_lcm, List.forall_mem_cons, ← hiff_tl s]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.trans hcrt.2, h1.trans hcrt.1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h2.trans hcrt.1.symm, h1.trans hcrt.2.symm⟩⟩

private lemma algCombineCongruences_eq_none {congs : List (ℕ × ℕ)}
    (hpos : ∀ p ∈ congs, 0 < p.2) (h : algCombineCongruences congs = none) :
    ¬ ∃ s : ℕ, ∀ p ∈ congs, s ≡ p.1 [MOD p.2] := by
  induction congs with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨s_i, L_i⟩ := hd
    have htl : ∀ p ∈ tl, 0 < p.2 := fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)
    rw [algCombineCongruences_cons] at h
    cases hrec : algCombineCongruences tl with
    | none =>
      rintro ⟨s, hs⟩
      exact ih htl hrec ⟨s, fun p hp ↦ hs p (List.mem_cons_of_mem _ hp)⟩
    | some acc =>
      obtain ⟨s_acc, L_acc⟩ := acc
      rw [hrec] at h
      dsimp only at h
      split_ifs at h with hcompat
      obtain ⟨_, hiff_tl⟩ := algCombineCongruences_eq_some htl hrec
      rintro ⟨s, hs⟩
      rw [List.forall_mem_cons, ← hiff_tl s] at hs
      have h1 : s_acc ≡ s [MOD Nat.gcd L_acc L_i] :=
        (hs.2.of_dvd (Nat.gcd_dvd_left L_acc L_i)).symm
      have h2 : s ≡ s_i [MOD Nat.gcd L_acc L_i] :=
        hs.1.of_dvd (Nat.gcd_dvd_right L_acc L_i)
      exact hcompat (h1.trans h2)

private lemma list_mapM_option_none {α β : Type*} {f : α → Option β} {xs : List α}
    (h : xs.mapM f = none) : ∃ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp at h
  | cons x tl ih =>
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => exact ⟨x, List.mem_cons_self, hfx⟩
    | some y =>
      rw [hfx] at h
      cases htl : tl.mapM f with
      | none =>
        obtain ⟨z, hz, hfz⟩ := ih htl
        exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
      | some ys =>
        rw [htl] at h
        simp at h

private lemma list_mapM_option_some {α β : Type*} {f : α → Option β} {xs : List α}
    {ys : List β} (h : xs.mapM f = some ys) :
    (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) := by
  induction xs generalizing ys with
  | nil =>
    have hnil : ys = [] := by simpa using h.symm
    subst hnil
    simp
  | cons x tl ih =>
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => rw [hfx] at h; simp at h
    | some y =>
      rw [hfx] at h
      cases htl : tl.mapM f with
      | none => rw [htl] at h; simp at h
      | some tl_ys =>
        rw [htl] at h
        have hys : ys = y :: tl_ys := by simpa using h.symm
        subst hys
        obtain ⟨ih1, ih2⟩ := ih htl
        refine ⟨fun b hb ↦ ?_, fun a ha ↦ ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hbtl
          · exact ⟨x, List.mem_cons_self, hfx⟩
          · obtain ⟨z, hz, hfz⟩ := ih1 b hbtl
            exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
        · rcases List.mem_cons.mp ha with rfl | hatl
          · exact ⟨y, List.mem_cons_self, hfx⟩
          · obtain ⟨b, hb, hfb⟩ := ih2 a hatl
            exact ⟨b, List.mem_cons_of_mem _ hb, hfb⟩

private lemma prime_mem_dedup_props {a b : ℤ} {d₀ p : ℕ} (hd₀_pos : 0 < d₀) (hd₀_odd : Odd d₀)
    (hcop : IsCoprime (d₀ : ℤ) (a * b)) (hp_mem : p ∈ d₀.primeFactorsList.dedup) :
    p.Prime ∧ Odd p ∧ ¬ (p : ℤ) ∣ a * b ∧ 0 < padicValNat p d₀ := by
  rw [List.mem_dedup, Nat.mem_primeFactorsList hd₀_pos.ne'] at hp_mem
  obtain ⟨hp, hp_dvd⟩ := hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have he_pos : 0 < padicValNat p d₀ := by
    rw [Nat.padicValNat_def]
    exact Nat.pos_iff_ne_zero.mpr ((dvd_iff_multiplicity_ne_zero hd₀_pos.ne').mp hp_dvd)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact ⟨hp, hd₀_odd.of_dvd_nat hp_dvd,
    fun hab ↦ hpZ.not_isUnit (hcop.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr hp_dvd) hab),
    he_pos⟩

private lemma odd_dvd_pow_add_pow_iff_forall_dedup {a b : ℤ} {d₀ N : ℕ} (hd₀ : 1 < d₀)
    (hd₀_odd : Odd d₀) (hcop : IsCoprime (d₀ : ℤ) (a * b)) (hN : 0 < N) :
    (d₀ : ℤ) ∣ a ^ N + b ^ N ↔
      ∀ p ∈ d₀.primeFactorsList.dedup,
        Even (modRatioOrder a b (p ^ padicValNat p d₀)) ∧
          N ≡ modRatioOrder a b (p ^ padicValNat p d₀) / 2
            [MOD modRatioOrder a b (p ^ padicValNat p d₀)] := by
  have hd₀_ne : d₀ ≠ 0 := by omega
  have hd_prod : d₀ = ∏ p ∈ d₀.primeFactors, p ^ padicValNat p d₀ := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd₀_ne]
    exact Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.factorization_def d₀ (Nat.prime_of_mem_primeFactors hp), ← Nat.padicValNat_def]
  have hcop_pair : Set.Pairwise (d₀.primeFactors : Set ℕ)
      (Function.onFun IsCoprime fun p ↦ ((p ^ padicValNat p d₀ : ℕ) : ℤ)) :=
    fun p hp q hq hpq ↦ Nat.isCoprime_iff_coprime.mpr
      (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)
  constructor
  · intro hdvd p hp
    obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_dedup_props (by omega) hd₀_odd hcop hp
    have hpe_dvd : ((p ^ padicValNat p d₀ : ℕ) : ℤ) ∣ a ^ N + b ^ N :=
      (Int.natCast_dvd_natCast.mpr
        (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p d₀)).trans hdvd
    exact (prime_pow_dvd_pow_add_pow_iff hp_p hp_odd he hp_hab hN).mp hpe_dvd
  · intro hall
    rw [hd_prod, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime hcop_pair fun p hp ↦ ?_
    have hp_dedup : p ∈ d₀.primeFactorsList.dedup := by
      rw [List.mem_dedup, ← Nat.mem_primeFactors_iff_mem_primeFactorsList]; exact hp
    obtain ⟨hp_p, hp_odd, hp_hab, he⟩ := prime_mem_dedup_props (by omega) hd₀_odd hcop hp_dedup
    exact (prime_pow_dvd_pow_add_pow_iff hp_p hp_odd he hp_hab hN).mpr (hall p hp_dedup)

private lemma modRatioOrder_prime_pow_pos_local {a b : ℤ} {p e : ℕ} (hp : p.Prime)
    (hab : ¬ (p : ℤ) ∣ a * b) : 0 < modRatioOrder a b (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) (a * b) :=
    Nat.cast_pow (α := ℤ) p e ▸ (hpZ.coprime_iff_not_dvd.mpr hab).pow_left
  have hunit : ∀ {x : ℤ}, IsCoprime ((p ^ e : ℕ) : ℤ) x → IsUnit (x : ZMod (p ^ e)) := by
    intro x ⟨u, v, huv⟩
    have hcast := congr_arg (Int.cast : ℤ → ZMod (p ^ e)) huv
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, zero_add, Int.cast_one, mul_comm] at hcast
    exact IsUnit.of_mul_eq_one (v : ZMod (p ^ e)) hcast
  have ha := hunit hcop.of_mul_right_left
  have hb := hunit hcop.of_mul_right_right
  have hu : ((ha.unit * hb.unit⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) =
      (a : ZMod (p ^ e)) * (b : ZMod (p ^ e))⁻¹ := by
    rw [Units.val_mul, IsUnit.unit_spec, ← ZMod.inv_coe_unit, IsUnit.unit_spec]
  rw [modRatioOrder_def, ← hu, orderOf_units]
  exact orderOf_pos _

private lemma algOddPartCongruence_eq_none {a b : ℤ} {T k d₀ : ℕ} (hk : 0 < k) (hd₀_pos : 0 < d₀)
    (hd₀_odd : Odd d₀) (hcop : IsCoprime (d₀ : ℤ) (a * b))
    (h : algOddPartCongruence a b T k d₀ = none) :
    ¬ ∃ s : ℕ, 0 < s ∧ (d₀ : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) := by
  rw [algOddPartCongruence_def] at h
  split_ifs at h with hd₀_gt
  set ps := d₀.primeFactorsList.dedup
  set f := fun p ↦ algLocalCongruence a b T k (p ^ padicValNat p d₀)
  cases hres : ps.mapM f with
  | none =>
    obtain ⟨p, hp_mem, hfp⟩ := list_mapM_option_none hres
    obtain ⟨hp_p, -, hp_hab, -⟩ := prime_mem_dedup_props hd₀_pos hd₀_odd hcop hp_mem
    have hloc := algLocalCongruence_eq_none hfp
    rintro ⟨s, hs_pos, hdvd⟩
    have hall := (odd_dvd_pow_add_pow_iff_forall_dedup hd₀_gt hd₀_odd hcop (by positivity)).mp
      hdvd p hp_mem
    exact hloc ⟨hall.1, modRatioOrder_prime_pow_pos_local hp_p hp_hab, s, hall.2⟩
  | some congs =>
    rw [hres] at h
    obtain ⟨hleft, hright⟩ := list_mapM_option_some hres
    have hpos_congs : ∀ q ∈ congs, 0 < q.2 := by
      intro q hq
      obtain ⟨p, _, hfp⟩ := hleft q hq
      exact (algLocalCongruence_eq_some hfp).1
    have hcomb := algCombineCongruences_eq_none hpos_congs h
    rintro ⟨s, hs_pos, hdvd⟩
    have hall := (odd_dvd_pow_add_pow_iff_forall_dedup hd₀_gt hd₀_odd hcop (by positivity)).mp hdvd
    refine hcomb ⟨s, fun q hq ↦ ?_⟩
    obtain ⟨p, hp_mem, hfp⟩ := hleft q hq
    exact ((algLocalCongruence_eq_some hfp).2.2 s).mpr (hall p hp_mem).2

private lemma algOddPartCongruence_eq_some {a b : ℤ} {T k d₀ s₀ L : ℕ} (hk : 0 < k)
    (hd₀_pos : 0 < d₀) (hd₀_odd : Odd d₀) (hcop : IsCoprime (d₀ : ℤ) (a * b))
    (h : algOddPartCongruence a b T k d₀ = some (s₀, L)) :
    0 < L ∧ ∀ s : ℕ, 0 < s →
      ((d₀ : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) ↔ s ≡ s₀ [MOD L]) := by
  rw [algOddPartCongruence_def] at h
  split_ifs at h with hd₀_gt
  · set ps := d₀.primeFactorsList.dedup
    set f := fun p ↦ algLocalCongruence a b T k (p ^ padicValNat p d₀)
    cases hres : ps.mapM f with
    | none => rw [hres] at h; simp at h
    | some congs =>
      rw [hres] at h
      obtain ⟨hleft, hright⟩ := list_mapM_option_some hres
      have hpos_congs : ∀ q ∈ congs, 0 < q.2 := by
        intro q hq
        obtain ⟨p, _, hfp⟩ := hleft q hq
        exact (algLocalCongruence_eq_some hfp).1
      obtain ⟨hL_pos, hcomb⟩ := algCombineCongruences_eq_some hpos_congs h
      refine ⟨hL_pos, fun s hs_pos ↦ ?_⟩
      rw [odd_dvd_pow_add_pow_iff_forall_dedup hd₀_gt hd₀_odd hcop (by positivity), hcomb s]
      constructor
      · intro hall q hq
        obtain ⟨p, hp_mem, hfp⟩ := hleft q hq
        exact ((algLocalCongruence_eq_some hfp).2.2 s).mpr (hall p hp_mem).2
      · intro hcongs p hp_mem
        obtain ⟨q, hq_mem, hfp⟩ := hright p hp_mem
        obtain ⟨_, ht_even, hloc_iff⟩ := algLocalCongruence_eq_some hfp
        exact ⟨ht_even, (hloc_iff s).mp (hcongs q hq_mem)⟩
  · have hd₀_eq : d₀ = 1 := by omega
    subst hd₀_eq
    rw [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.one_pos, fun s _ ↦ by simp [Nat.modEq_one]⟩

/-! ### `2`-adic valuation and parity lemmas for the `2`-part -/

private lemma odd_two_dvd_pow_add_pow {a b : ℤ} (ha : Odd a) (hb : Odd b) (N : ℕ) :
    (2 : ℤ) ∣ a ^ N + b ^ N :=
  even_iff_two_dvd.mp ((ha.pow).add_odd (hb.pow))

private lemma odd_not_two_pow_dvd_pow_add_pow_of_even {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {ε N : ℕ} (hε : 2 ≤ ε) (hN : Even N) : ¬ ((2 : ℤ) ^ ε ∣ a ^ N + b ^ N) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hN
  obtain ⟨u, hu⟩ := ha.pow (n := m)
  obtain ⟨v, hv⟩ := hb.pow (n := m)
  intro hdvd
  have h4 : (4 : ℤ) ∣ a ^ (2 * m) + b ^ (2 * m) :=
    (show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num) ▸ (pow_dvd_pow (2 : ℤ) hε).trans hdvd
  have hsum : a ^ (2 * m) + b ^ (2 * m) = 4 * (u ^ 2 + u + v ^ 2 + v) + 2 := by
    rw [mul_comm 2 m, pow_mul, pow_mul, hu, hv]; ring
  rw [hsum] at h4
  obtain ⟨c, hc⟩ := h4
  omega

private lemma exists_odd_mul_pow_add_pow {a b : ℤ} (ha : Odd a) (hb : Odd b) (m : ℕ) :
    ∃ Q : ℤ, Odd Q ∧ a ^ (2 * m + 1) + b ^ (2 * m + 1) = (a + b) * Q := by
  induction m with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ m ih =>
    obtain ⟨Q, hQ_odd, hQ_eq⟩ := ih
    refine ⟨a ^ 2 * Q + b ^ (2 * m + 1) * (b - a), ?_, ?_⟩
    · exact ((ha.pow).mul hQ_odd).add_even ((hb.sub_odd ha).mul_left _)
    · have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hexp, pow_add, pow_add]
      linear_combination a ^ 2 * hQ_eq

private lemma odd_two_pow_dvd_pow_add_pow_iff_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (ε : ℕ) {N : ℕ} (hN : Odd N) :
    (2 : ℤ) ^ ε ∣ a ^ N + b ^ N ↔ (2 : ℤ) ^ ε ∣ a + b := by
  obtain ⟨m, rfl⟩ := hN
  obtain ⟨Q, ⟨u, rfl⟩, hfac⟩ := exists_odd_mul_pow_add_pow ha hb m
  rw [hfac]
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ dvd_mul_of_dvd_left hdvd _⟩
  have hcop : IsCoprime (2 : ℤ) (2 * u + 1) := ⟨-u, 1, by ring⟩
  exact hcop.pow_left.dvd_of_dvd_mul_right hdvd

private lemma odd_part_two_decomp {d : ℕ} (hd : 0 < d) :
    2 ^ padicValNat 2 d * (d / 2 ^ padicValNat 2 d) = d ∧
      0 < d / 2 ^ padicValNat 2 d ∧ Odd (d / 2 ^ padicValNat 2 d) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ padicValNat 2 d ∣ d := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 d
  have hmul : 2 ^ padicValNat 2 d * (d / 2 ^ padicValNat 2 d) = d := Nat.mul_div_cancel' hdvd
  have hpos : 0 < d / 2 ^ padicValNat 2 d :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  refine ⟨hmul, hpos, ?_⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  rintro ⟨c, hc⟩
  have hpow : 2 ^ (multiplicity 2 d + 1) ∣ d := by
    rw [← Nat.padicValNat_def]
    refine ⟨c, ?_⟩
    calc d = 2 ^ padicValNat 2 d * (d / 2 ^ padicValNat 2 d) := hmul.symm
      _ = 2 ^ padicValNat 2 d * (2 * c) := by rw [hc]
      _ = 2 ^ (padicValNat 2 d + 1) * c := by ring
  have hle := (multiplicity_dvd_iff_le hd.ne').mp hpow
  omega

private lemma add_emod_two_pow_ne_zero_iff_emultiplicity_lt (a b : ℤ) (ε : ℕ) :
    (a + b) % ((2 : ℤ) ^ ε) ≠ 0 ↔ emultiplicity (2 : ℤ) (a + b) < (ε : ℕ∞) := by
  rw [ne_eq, ← Int.dvd_iff_emod_eq_zero, pow_dvd_iff_le_emultiplicity, not_le]

/-! ### Main soundness and completeness theorems for `algGoodExponent` -/

/-- Soundness of `algGoodExponent`: whenever `algGoodExponent a b T k d = some s`, `d` and `s`
are strictly positive and `(d : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T)`. -/
theorem algGoodExponent_some_spec {a b : ℤ} {T k d s : ℕ}
    (h : algGoodExponent a b T k d = some s) :
    0 < d ∧ 0 < s ∧ (d : ℤ) ∣ a ^ (k * s + T) + b ^ (k * s + T) := by
  rw [algGoodExponent_def] at h
  by_cases hguard : d = 0 ∨ k = 0 ∨ Nat.gcd d (a * b).natAbs ≠ 1
  · simp [hguard] at h
  simp only [hguard, ↓reduceIte] at h
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hguard (Or.inl h0)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hguard (Or.inr (Or.inl h0))
  have hgcd : Nat.gcd d (a * b).natAbs = 1 := by
    by_contra hne; exact hguard (Or.inr (Or.inr hne))
  have hcop : IsCoprime (d : ℤ) (a * b) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  obtain ⟨hd_fac, hd₀_pos, hd₀_odd⟩ := odd_part_two_decomp hd_pos
  set ε := padicValNat 2 d
  set d₀ := d / 2 ^ ε
  by_cases hpar : 1 ≤ ε ∧ (a % 2 = 0 ∨ b % 2 = 0)
  · simp only [hpar, and_self, ↓reduceIte, reduceCtorEq] at h
  simp only [hpar, ↓reduceIte] at h
  have hd_facZ : ((2 ^ ε : ℕ) : ℤ) * (d₀ : ℤ) = (d : ℤ) := by exact_mod_cast hd_fac
  have hcop_d₀ : IsCoprime (d₀ : ℤ) (a * b) := (hd_facZ ▸ hcop).of_mul_left_right
  cases hodd_res : algOddPartCongruence a b T k d₀ with
  | none => rw [hodd_res] at h; simp at h
  | some pair =>
    obtain ⟨s₀, L⟩ := pair
    rw [hodd_res] at h
    obtain ⟨hL_pos, hd₀_iff⟩ :=
      algOddPartCongruence_eq_some hk_pos hd₀_pos hd₀_odd hcop_d₀ hodd_res
    dsimp only at h
    set sPos := if s₀ % L = 0 then L else s₀ % L
    have hsPos_pos : 0 < sPos := by
      dsimp only [sPos]; split_ifs with h0
      · exact hL_pos
      · exact Nat.pos_of_ne_zero h0
    have hsPos_mod : sPos ≡ s₀ [MOD L] := by
      dsimp only [sPos]; split_ifs with h0
      · rw [Nat.ModEq, Nat.mod_self, h0]
      · exact Nat.mod_modEq s₀ L
    have hsPosL_pos : 0 < sPos + L := by omega
    have hsPosL_mod : sPos + L ≡ s₀ [MOD L] :=
      (Nat.ModEq.trans (by rw [Nat.ModEq, Nat.add_mod_right]) hsPos_mod)
    have hcop_2_d₀ : IsCoprime ((2 : ℤ) ^ ε) (d₀ : ℤ) := by
      obtain ⟨u, hu⟩ := hd₀_odd
      have hcop2 : IsCoprime (2 : ℤ) (d₀ : ℤ) :=
        ⟨-(u : ℤ), 1, by rw [hu]; push_cast; ring⟩
      exact hcop2.pow_left
    split_ifs at h with hε0 hab_odd hε1 h2pow hs1_odd hs2_odd
    · rw [Option.some.injEq] at h; subst h
      have hd_eq : d = d₀ := by rw [← hd_fac, hε0, pow_zero, one_mul]
      exact ⟨hd_pos, hsPos_pos, hd_eq ▸ (hd₀_iff sPos hsPos_pos).mpr hsPos_mod⟩
    · rw [Option.some.injEq] at h; subst h
      have ha_odd : Odd a := Int.odd_iff.mpr (by omega)
      have hb_odd : Odd b := Int.odd_iff.mpr (by omega)
      have hd₀_dvd := (hd₀_iff sPos hsPos_pos).mpr hsPos_mod
      have h2_dvd : (2 : ℤ) ^ ε ∣ a ^ (k * sPos + T) + b ^ (k * sPos + T) := by
        rw [hε1, pow_one]; exact odd_two_dvd_pow_add_pow ha_odd hb_odd _
      refine ⟨hd_pos, hsPos_pos, ?_⟩
      rw [← hd_fac, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hcop_2_d₀.mul_dvd h2_dvd hd₀_dvd
    · rw [Option.some.injEq] at h; subst h
      have ha_odd : Odd a := Int.odd_iff.mpr (by omega)
      have hb_odd : Odd b := Int.odd_iff.mpr (by omega)
      have hd₀_dvd := (hd₀_iff sPos hsPos_pos).mpr hsPos_mod
      have hN_odd : Odd (k * sPos + T) := Nat.odd_iff.mpr hs1_odd
      have h2_ab : (2 : ℤ) ^ ε ∣ a + b := Int.dvd_of_emod_eq_zero (not_ne_iff.mp h2pow)
      have h2_dvd := (odd_two_pow_dvd_pow_add_pow_iff_of_odd ha_odd hb_odd ε hN_odd).mpr h2_ab
      refine ⟨hd_pos, hsPos_pos, ?_⟩
      rw [← hd_fac, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hcop_2_d₀.mul_dvd h2_dvd hd₀_dvd
    · rw [Option.some.injEq] at h; subst h
      have ha_odd : Odd a := Int.odd_iff.mpr (by omega)
      have hb_odd : Odd b := Int.odd_iff.mpr (by omega)
      have hd₀_dvd := (hd₀_iff (sPos + L) hsPosL_pos).mpr hsPosL_mod
      have hN_odd : Odd (k * (sPos + L) + T) := Nat.odd_iff.mpr hs2_odd
      have h2_ab : (2 : ℤ) ^ ε ∣ a + b := Int.dvd_of_emod_eq_zero (not_ne_iff.mp h2pow)
      have h2_dvd := (odd_two_pow_dvd_pow_add_pow_iff_of_odd ha_odd hb_odd ε hN_odd).mpr h2_ab
      refine ⟨hd_pos, hsPosL_pos, ?_⟩
      rw [← hd_fac, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hcop_2_d₀.mul_dvd h2_dvd hd₀_dvd

/-- Any modulus on which `algGoodExponent` returns `some s` belongs to `tkGoodIntegers`. -/
theorem mem_tkGoodIntegers_of_algGoodExponent_eq_some {a b : ℤ} {T k d s : ℕ}
    (h : algGoodExponent a b T k d = some s) : d ∈ tkGoodIntegers a b T k := by
  obtain ⟨hd, hs, hdvd⟩ := algGoodExponent_some_spec h
  exact mem_tkGoodIntegers_iff.mpr ⟨hd, s, hs, hdvd⟩

/-- Soundness and completeness of `algGoodExponent`: for nonzero coprime integers `a`, `b` and
`T < k`, `(algGoodExponent a b T k d).isSome` holds if and only if `d ∈ tkGoodIntegers a b T k`. -/
theorem isSome_algGoodExponent_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    {T k d : ℕ} (hT : T < k) :
    (algGoodExponent a b T k d).isSome = true ↔ d ∈ tkGoodIntegers a b T k := by
  constructor
  · intro his
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp his
    exact mem_tkGoodIntegers_of_algGoodExponent_eq_some hs
  · intro hd_mem
    have hcop : IsCoprime (d : ℤ) (a * b) := isCoprime_of_mem_tkGoodIntegers ha hb hab hT hd_mem
    obtain ⟨hd_pos, s_wit, hs_wit_pos, hdvd_wit⟩ := mem_tkGoodIntegers_iff.mp hd_mem
    have hk_pos : 0 < k := by omega
    have hgcd : Nat.gcd d (a * b).natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hguard : ¬ (d = 0 ∨ k = 0 ∨ Nat.gcd d (a * b).natAbs ≠ 1) := by
      rintro (rfl | rfl | hne)
      · omega
      · omega
      · exact hne hgcd
    rw [algGoodExponent_def]
    simp only [hguard, ↓reduceIte]
    obtain ⟨hd_fac, hd₀_pos, hd₀_odd⟩ := odd_part_two_decomp hd_pos
    set ε := padicValNat 2 d
    set d₀ := d / 2 ^ ε
    have hab_odd_of_ε : 1 ≤ ε → a % 2 ≠ 0 ∧ b % 2 ≠ 0 := by
      intro hε1
      have h2_d : (2 : ℤ) ∣ (d : ℤ) := by
        refine Int.natCast_dvd_natCast.mpr ((Nat.pow_dvd_pow 2 hε1).trans ⟨d₀, ?_⟩)
        simpa [pow_one] using hd_fac.symm
      have hnot2 : ¬ (2 : ℤ) ∣ a * b := fun h2ab ↦
        Int.prime_two.not_isUnit (hcop.isUnit_of_dvd' h2_d h2ab)
      refine ⟨fun ha2 ↦ hnot2 (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ha2) b),
        fun hb2 ↦ hnot2 (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hb2) a)⟩
    have hpar : ¬ (1 ≤ ε ∧ (a % 2 = 0 ∨ b % 2 = 0)) := by
      rintro ⟨hε1, ha2 | hb2⟩
      · exact (hab_odd_of_ε hε1).1 ha2
      · exact (hab_odd_of_ε hε1).2 hb2
    simp only [hpar, ↓reduceIte]
    have hd_facZ : ((2 ^ ε : ℕ) : ℤ) * (d₀ : ℤ) = (d : ℤ) := by exact_mod_cast hd_fac
    have hcop_d₀ : IsCoprime (d₀ : ℤ) (a * b) := (hd_facZ ▸ hcop).of_mul_left_right
    have hd₀_dvd_wit : (d₀ : ℤ) ∣ a ^ (k * s_wit + T) + b ^ (k * s_wit + T) :=
      (Int.natCast_dvd_natCast.mpr ⟨2 ^ ε, by rw [← hd_fac, mul_comm]⟩).trans hdvd_wit
    cases hodd_res : algOddPartCongruence a b T k d₀ with
    | none =>
      exact (algOddPartCongruence_eq_none hk_pos hd₀_pos hd₀_odd hcop_d₀ hodd_res
        ⟨s_wit, hs_wit_pos, hd₀_dvd_wit⟩).elim
    | some pair =>
      obtain ⟨s₀, L⟩ := pair
      obtain ⟨hL_pos, hd₀_iff⟩ :=
        algOddPartCongruence_eq_some hk_pos hd₀_pos hd₀_odd hcop_d₀ hodd_res
      have hs_wit_mod : s_wit ≡ s₀ [MOD L] := (hd₀_iff s_wit hs_wit_pos).mp hd₀_dvd_wit
      dsimp only
      set sPos := if s₀ % L = 0 then L else s₀ % L
      have hsPos_mod : sPos ≡ s₀ [MOD L] := by
        dsimp only [sPos]; split_ifs with h0
        · rw [Nat.ModEq, Nat.mod_self, h0]
        · exact Nat.mod_modEq s₀ L
      have h2pow_dvd_d : (2 : ℤ) ^ ε ∣ (d : ℤ) := by
        have : 2 ^ ε ∣ d := ⟨d₀, hd_fac.symm⟩
        exact_mod_cast this
      split_ifs with hε0 hab_odd hε1 h2pow hs1_odd hs2_odd
      · rfl
      · rfl
      · exfalso
        have hε2 : 2 ≤ ε := by omega
        have ha_odd : Odd a := Int.odd_iff.mpr (by omega)
        have hb_odd : Odd b := Int.odd_iff.mpr (by omega)
        have h2pow_dvd : (2 : ℤ) ^ ε ∣ a ^ (k * s_wit + T) + b ^ (k * s_wit + T) :=
          h2pow_dvd_d.trans hdvd_wit
        rcases (k * s_wit + T).even_or_odd with hN_even | hN_odd
        · exact odd_not_two_pow_dvd_pow_add_pow_of_even ha_odd hb_odd hε2 hN_even h2pow_dvd
        · have hab_dvd :=
            (odd_two_pow_dvd_pow_add_pow_iff_of_odd ha_odd hb_odd ε hN_odd).mp h2pow_dvd
          exact h2pow (Int.emod_eq_zero_of_dvd hab_dvd)
      · rfl
      · rfl
      · exfalso
        have hε2 : 2 ≤ ε := by omega
        have ha_odd : Odd a := Int.odd_iff.mpr (by omega)
        have hb_odd : Odd b := Int.odd_iff.mpr (by omega)
        have h2pow_dvd : (2 : ℤ) ^ ε ∣ a ^ (k * s_wit + T) + b ^ (k * s_wit + T) :=
          h2pow_dvd_d.trans hdvd_wit
        have hN_odd : Odd (k * s_wit + T) := by
          rcases (k * s_wit + T).even_or_odd with hN_even | hN_odd
          · exact (odd_not_two_pow_dvd_pow_add_pow_of_even ha_odd hb_odd hε2 hN_even
              h2pow_dvd).elim
          · exact hN_odd
        have hs1_even : (k * sPos + T) % 2 = 0 := by omega
        have hs2_even : (k * sPos + T + k * L) % 2 = 0 := by
          have : k * (sPos + L) + T = k * sPos + T + k * L := by ring
          omega
        have hkL_even : (k * L) % 2 = 0 := by omega
        obtain ⟨q, hq⟩ : (L : ℤ) ∣ (s_wit : ℤ) - (sPos : ℤ) :=
          Nat.modEq_iff_dvd.mp (hsPos_mod.trans hs_wit_mod.symm)
        have hN_eq : ((k * s_wit + T : ℕ) : ℤ) =
            ((k * sPos + T : ℕ) : ℤ) + ((k * L : ℕ) : ℤ) * q := by
          push_cast; rw [sub_eq_iff_eq_add.mp hq]; ring
        have h2_s1 : (2 : ℤ) ∣ ((k * sPos + T : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hs1_even)
        have h2_kL : (2 : ℤ) ∣ ((k * L : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hkL_even)
        have h2_wit : 2 ∣ k * s_wit + T :=
          Int.natCast_dvd_natCast.mp (hN_eq ▸ dvd_add h2_s1 (dvd_mul_of_dvd_left h2_kL q))
        exact (Nat.not_even_iff_odd.mpr hN_odd) (even_iff_two_dvd.mpr h2_wit)
      · exact (hab_odd (hab_odd_of_ε (by omega))).elim

/-- Non-membership characterization via `algGoodExponent`: for nonzero coprime integers `a`, `b`
and `T < k`, `algGoodExponent a b T k d = none` if and only if `d ∉ tkGoodIntegers a b T k`. -/
theorem algGoodExponent_eq_none_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    {T k d : ℕ} (hT : T < k) :
    algGoodExponent a b T k d = none ↔ d ∉ tkGoodIntegers a b T k := by
  rw [← isSome_algGoodExponent_iff ha hb hab hT]
  cases algGoodExponent a b T k d <;> simp

/-! ### Worked memberships and non-memberships for `a = 3`, `b = 1`, `k = 6`, `d ∈ {7, 28}` -/

/-- The multiplicative order of `3` modulo `7` equals `6`. -/
theorem modRatioOrder_three_one_seven : modRatioOrder 3 1 7 = 6 := by
  rw [← computeModRatioOrder_eq_modRatioOrder]; decide

/-- Explicit evaluations of `algGoodExponent` for `a = 3`, `b = 1`, `k = 6`, `d ∈ {7, 28}`, and
`T ∈ {1, 3}`. -/
theorem algGoodExponent_three_one_seven_and_twentyEight :
    algGoodExponent 3 1 1 6 7 = none ∧
      algGoodExponent 3 1 3 6 7 = some 1 ∧
      algGoodExponent 3 1 1 6 28 = none ∧
      algGoodExponent 3 1 3 6 28 = some 1 := by decide

/-- `7` is not `(1, 6)`-good with respect to `a = 3` and `b = 1`. -/
theorem seven_not_mem_tkGoodIntegers_three_one_one_six : 7 ∉ tkGoodIntegers 3 1 1 6 :=
  (algGoodExponent_eq_none_iff (by norm_num) (by norm_num) isCoprime_one_right (by omega)).mp
    (by decide)

/-- `7` is `(3, 6)`-good with respect to `a = 3` and `b = 1`, with explicit witness `s = 1`
giving `7 ∣ 3 ^ 9 + 1 = 19684`. -/
theorem seven_mem_tkGoodIntegers_three_one_three_six :
    (3 : ℤ) ^ (6 * 1 + 3) + 1 = 7 * 2812 ∧ 7 ∈ tkGoodIntegers 3 1 3 6 :=
  ⟨by norm_num, mem_tkGoodIntegers_of_algGoodExponent_eq_some (s := 1) (by decide)⟩

/-- `28` is not `(1, 6)`-good with respect to `a = 3` and `b = 1`. -/
theorem twentyEight_not_mem_tkGoodIntegers_three_one_one_six : 28 ∉ tkGoodIntegers 3 1 1 6 :=
  (algGoodExponent_eq_none_iff (by norm_num) (by norm_num) isCoprime_one_right (by omega)).mp
    (by decide)

/-- `28` is `(3, 6)`-good with respect to `a = 3` and `b = 1`, with explicit witness `s = 1`
giving `28 ∣ 3 ^ 9 + 1`. -/
theorem twentyEight_mem_tkGoodIntegers_three_one_three_six :
    (28 : ℤ) ∣ (3 : ℤ) ^ (6 * 1 + 3) + 1 ∧ 28 ∈ tkGoodIntegers 3 1 3 6 :=
  ⟨by norm_num, mem_tkGoodIntegers_of_algGoodExponent_eq_some (s := 1) (by decide)⟩

/-! ### Complete tabulation of `G_{(T, 6)}(3, 1) ∩ {1, …, 100}` for `0 ≤ T < 6` -/

private lemma mem_tkGoodIntegers_three_one_six_inter_Icc_iff {T d : ℕ} (hT : T < 6)
    {L : List ℕ}
    (hL : (List.range' 1 100).filter (fun n ↦ (algGoodExponent 3 1 T 6 n).isSome) = L) :
    d ∈ tkGoodIntegers 3 1 T 6 ∩ Set.Icc 1 100 ↔ d ∈ L := by
  rw [Set.mem_inter_iff, Set.mem_Icc,
    ← isSome_algGoodExponent_iff (by norm_num) (by norm_num) isCoprime_one_right hT,
    and_comm, ← hL, List.mem_filter, List.mem_range'_1]
  exact and_congr_left' (by omega)

/-- For `T = 0`, `G_{(0, 6)}(3, 1) ∩ {1, …, 100}` equals
`{1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 73, 82, 89, 97}`. -/
theorem tkGoodIntegers_three_one_zero_six_inter_Icc :
    tkGoodIntegers 3 1 0 6 ∩ Set.Icc 1 100 =
      {1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 73, 82, 89, 97} := by
  have hL : (List.range' 1 100).filter (fun n ↦ (algGoodExponent 3 1 0 6 n).isSome) =
      [1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 73, 82, 89, 97] := by decide
  ext d
  rw [mem_tkGoodIntegers_three_one_six_inter_Icc_iff (by omega) hL]
  simp

/-- For `T = 1`, `G_{(1, 6)}(3, 1) ∩ {1, …, 100}` equals `{1, 2, 4, 61, 67}`. -/
theorem tkGoodIntegers_three_one_one_six_inter_Icc :
    tkGoodIntegers 3 1 1 6 ∩ Set.Icc 1 100 = {1, 2, 4, 61, 67} := by
  have hL : (List.range' 1 100).filter (fun n ↦ (algGoodExponent 3 1 1 6 n).isSome) =
      [1, 2, 4, 61, 67] := by decide
  ext d
  rw [mem_tkGoodIntegers_three_one_six_inter_Icc_iff (by omega) hL]
  simp

/-- For `T = 2`, `G_{(2, 6)}(3, 1) ∩ {1, …, 100}` equals
`{1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 82, 89}`. -/
theorem tkGoodIntegers_three_one_two_six_inter_Icc :
    tkGoodIntegers 3 1 2 6 ∩ Set.Icc 1 100 =
      {1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 82, 89} := by
  have hL : (List.range' 1 100).filter (fun n ↦ (algGoodExponent 3 1 2 6 n).isSome) =
      [1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 82, 89] := by decide
  ext d
  rw [mem_tkGoodIntegers_three_one_six_inter_Icc_iff (by omega) hL]
  simp

/-- For `T = 3`, `G_{(3, 6)}(3, 1) ∩ {1, …, 100}` equals
`{1, 2, 4, 7, 14, 19, 28, 31, 37, 38, 43, 49, 61, 62, 67, 74, 76, 79, 86, 98}`. -/
theorem tkGoodIntegers_three_one_three_six_inter_Icc :
    tkGoodIntegers 3 1 3 6 ∩ Set.Icc 1 100 =
      {1, 2, 4, 7, 14, 19, 28, 31, 37, 38, 43, 49, 61, 62, 67, 74, 76, 79, 86, 98} := by
  have hL : (List.range' 1 100).filter (fun n ↦ (algGoodExponent 3 1 3 6 n).isSome) =
      [1, 2, 4, 7, 14, 19, 28, 31, 37, 38, 43, 49, 61, 62, 67, 74, 76, 79, 86, 98] := by decide
  ext d
  rw [mem_tkGoodIntegers_three_one_six_inter_Icc_iff (by omega) hL]
  simp

/-- For `T = 4`, `G_{(4, 6)}(3, 1) ∩ {1, …, 100}` equals
`{1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 82, 89}`. -/
theorem tkGoodIntegers_three_one_four_six_inter_Icc :
    tkGoodIntegers 3 1 4 6 ∩ Set.Icc 1 100 =
      {1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 82, 89} := by
  have hL : (List.range' 1 100).filter (fun n ↦ (algGoodExponent 3 1 4 6 n).isSome) =
      [1, 2, 5, 10, 17, 25, 29, 34, 41, 50, 53, 58, 82, 89] := by decide
  ext d
  rw [mem_tkGoodIntegers_three_one_six_inter_Icc_iff (by omega) hL]
  simp

/-- For `T = 5`, `G_{(5, 6)}(3, 1) ∩ {1, …, 100}` equals `{1, 2, 4, 61, 67}`. -/
theorem tkGoodIntegers_three_one_five_six_inter_Icc :
    tkGoodIntegers 3 1 5 6 ∩ Set.Icc 1 100 = {1, 2, 4, 61, 67} := by
  have hL : (List.range' 1 100).filter (fun n ↦ (algGoodExponent 3 1 5 6 n).isSome) =
      [1, 2, 4, 61, 67] := by decide
  ext d
  rw [mem_tkGoodIntegers_three_one_six_inter_Icc_iff (by omega) hL]
  simp

end Papers.arxiv_2605_27933
