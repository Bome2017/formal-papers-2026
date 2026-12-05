module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_09847.PrefixTree
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Correctness of the Draper Prefix-Carry Tree

This module proves `draperPrefixCircuit_exec` (functional correctness and ancilla restoration of
`draperPrefixCircuit`) using the 4-phase commutation reduction `exec_draper_eq_four_phase` from
`PrefixTree.lean`.

## Main results

* `Papers.arxiv_2604_09847.draperPrefixCircuit_exec`: exact prefix-generate evaluation
  `Z[j] = rangeG g0 p0 0 j` (`1 ≤ j ≤ q`) and full `P`-tree ancilla restoration.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

private theorem getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Prefix propagate/generate Boolean algebra and binary addition carries -/

/-- Block propagate bit on `[l, r)`: `true` iff `p0 i = true` for all `l ≤ i < r`. -/
def rangeP (p0 : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | l, r + 1 => if l ≤ r then rangeP p0 l r && p0 r else true

/-- Block generate bit on `[l, r)`: whether a carry is generated inside `[l, r)` and
propagates out to position `r`. -/
def rangeG (g0 p0 : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | l, r + 1 => if l ≤ r then g0 r || (p0 r && rangeG g0 p0 l r) else false

theorem rangeP_of_ge (p0 : ℕ → Bool) {l r : ℕ} (h : r ≤ l) : rangeP p0 l r = true := by
  cases r with
  | zero => rfl
  | succ r => simp [rangeP, show ¬(l ≤ r) by omega]

theorem rangeG_of_ge (g0 p0 : ℕ → Bool) {l r : ℕ} (h : r ≤ l) : rangeG g0 p0 l r = false := by
  cases r with
  | zero => rfl
  | succ r => simp [rangeG, show ¬(l ≤ r) by omega]

@[simp] theorem rangeP_self (p0 : ℕ → Bool) (l : ℕ) : rangeP p0 l l = true :=
  rangeP_of_ge p0 le_rfl

@[simp] theorem rangeG_self (g0 p0 : ℕ → Bool) (l : ℕ) : rangeG g0 p0 l l = false :=
  rangeG_of_ge g0 p0 le_rfl

theorem rangeP_succ_self (p0 : ℕ → Bool) (l : ℕ) : rangeP p0 l (l + 1) = p0 l := by
  simp [rangeP]

theorem rangeG_succ_self (g0 p0 : ℕ → Bool) (l : ℕ) : rangeG g0 p0 l (l + 1) = g0 l := by
  simp [rangeG]

theorem rangeP_split (p0 : ℕ → Bool) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    rangeP p0 l r = (rangeP p0 l m && rangeP p0 m r) := by
  induction r with
  | zero =>
    have hm0 : m = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hm0; subst hl0; rfl
  | succ r ih =>
    by_cases hmr' : m ≤ r
    · have hlr' : l ≤ r := le_trans hlm hmr'
      simp only [rangeP, hlr', hmr', ↓reduceIte, ih hmr', Bool.and_assoc]
    · have hrm : r + 1 = m := by omega
      subst hrm
      simp [rangeP_self]

theorem rangeG_split (g0 p0 : ℕ → Bool) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    rangeG g0 p0 l r = (rangeG g0 p0 m r || (rangeP p0 m r && rangeG g0 p0 l m)) := by
  induction r with
  | zero =>
    have hm0 : m = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hm0; subst hl0; rfl
  | succ r ih =>
    by_cases hmr' : m ≤ r
    · have hlr' : l ≤ r := le_trans hlm hmr'
      simp only [rangeG, rangeP, hlr', hmr', ↓reduceIte, ih hmr']
      cases g0 r <;> cases p0 r <;> cases rangeG g0 p0 m r <;> cases rangeP p0 m r <;>
        cases rangeG g0 p0 l m <;> rfl
    · have hrm : r + 1 = m := by omega
      subst hrm
      simp [rangeG_self, rangeP_self]

theorem rangeG_and_rangeP_eq_false {g0 p0 : ℕ → Bool} {l r : ℕ}
    (hexcl : ∀ i, l ≤ i → i < r → g0 i = true → p0 i = false) :
    (rangeG g0 p0 l r && rangeP p0 l r) = false := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hlr : l ≤ r
    · simp only [rangeG, rangeP, hlr, ↓reduceIte]
      cases hp : p0 r
      · simp
      · have hg : g0 r = false := by
          cases hg' : g0 r
          · rfl
          · exact absurd (hexcl r hlr (Nat.lt_succ_self r) hg') (by simp [hp])
        have hih := ih (fun i h1 h2 => hexcl i h1 (Nat.lt_succ_of_lt h2))
        simp only [hg, Bool.false_or, Bool.true_and, Bool.and_true]
        exact hih
    · simp [rangeG, rangeP, hlr]

theorem rangeG_split_xor {g0 p0 : ℕ → Bool} {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r)
    (hexcl : ∀ i, m ≤ i → i < r → g0 i = true → p0 i = false) :
    rangeG g0 p0 l r = (rangeG g0 p0 m r ^^ (rangeP p0 m r && rangeG g0 p0 l m)) := by
  rw [rangeG_split g0 p0 hlm hmr]
  have h0 := rangeG_and_rangeP_eq_false hexcl
  cases h1 : rangeG g0 p0 m r <;> cases h2 : rangeP p0 m r <;>
    cases rangeG g0 p0 l m <;> simp_all

/-- Binary carry into bit position `j` when adding natural numbers `a` and `b`. -/
def addCarry (a b j : ℕ) : Bool :=
  decide (2 ^ j ≤ a % 2 ^ j + b % 2 ^ j)

theorem addCarry_zero (a b : ℕ) : addCarry a b 0 = false := by
  simp [addCarry, Nat.mod_one]

private theorem mod_pow_succ_eq (a j : ℕ) :
    a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * (a.testBit j).toNat := by
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [pow_succ]
  have hmod : a % (2 ^ j * 2) = a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) := by
    have h1 := Nat.div_add_mod a (2 ^ j)
    have h2 := Nat.div_add_mod (a / 2 ^ j) 2
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hm1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt a hpos
    have hm2 : (a / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hlt : a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) < 2 ^ j * 2 := by nlinarith
    have heq : a = 2 ^ j * 2 * ((a / 2 ^ j) / 2) + (a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2)) := by
      calc a = 2 ^ j * (a / 2 ^ j) + a % 2 ^ j := h1.symm
        _ = 2 ^ j * (2 * (a / 2 ^ j / 2) + a / 2 ^ j % 2) + a % 2 ^ j := by rw [h2]
        _ = 2 ^ j * 2 * (a / 2 ^ j / 2) + (a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2)) := by ring
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have htb : (a.testBit j).toNat = (a / 2 ^ j) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (a / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases ((a / 2 ^ j) % 2) <;> rfl
  rw [hpow, hmod, htb]

theorem addCarry_succ (a b j : ℕ) :
    addCarry a b (j + 1) =
      ((a.testBit j && b.testBit j) || ((a.testBit j ^^ b.testBit j) && addCarry a b j)) := by
  have ha : a % 2 ^ j < 2 ^ j := Nat.mod_lt a (Nat.two_pow_pos j)
  have hb : b % 2 ^ j < 2 ^ j := Nat.mod_lt b (Nat.two_pow_pos j)
  simp only [addCarry, mod_pow_succ_eq]
  cases ha_b : a.testBit j <;> cases hb_b : b.testBit j <;>
    by_cases hc : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j <;>
    simp [hc, pow_succ] <;> omega

theorem add_testBit (a b j : ℕ) :
    (a + b).testBit j = (a.testBit j ^^ b.testBit j ^^ addCarry a b j) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have ha : a % 2 ^ j < 2 ^ j := Nat.mod_lt a hpos
  have hb : b % 2 ^ j < 2 ^ j := Nat.mod_lt b hpos
  have hdiv : (a + b) / 2 ^ j = a / 2 ^ j + b / 2 ^ j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j := by
    have h1 := Nat.div_add_mod a (2 ^ j)
    have h2 := Nat.div_add_mod b (2 ^ j)
    have hsum : a + b = 2 ^ j * (a / 2 ^ j + b / 2 ^ j) + (a % 2 ^ j + b % 2 ^ j) := by
      linarith
    rw [hsum, Nat.mul_add_div hpos]
  have hcarry_div : (a % 2 ^ j + b % 2 ^ j) / 2 ^ j = (addCarry a b j).toNat := by
    simp only [addCarry]
    by_cases hc : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j
    · simp only [hc, decide_true, Bool.toNat_true]
      have h1 : a % 2 ^ j + b % 2 ^ j < 2 * 2 ^ j := by omega
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · simp only [hc, decide_false, Bool.toNat_false]
      exact Nat.div_eq_of_lt (by omega)
  simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, hcarry_div]
  have h1 : (a / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : (b / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hmod : (a / 2 ^ j + b / 2 ^ j + (addCarry a b j).toNat) % 2 =
      ((a / 2 ^ j) % 2 + (b / 2 ^ j) % 2 + (addCarry a b j).toNat) % 2 := by
    omega
  rw [hmod]
  cases addCarry a b j <;>
    (revert h1 h2; generalize (a / 2 ^ j) % 2 = x; generalize (b / 2 ^ j) % 2 = y;
      intro hx hy; interval_cases x <;> interval_cases y <;> rfl)

theorem addCarry_eq_rangeG (a b : ℕ) (p0 : ℕ → Bool)
    (hp : ∀ i, 1 ≤ i → p0 i = (a.testBit i ^^ b.testBit i)) (j : ℕ) :
    addCarry a b j = rangeG (fun i => a.testBit i && b.testBit i) p0 0 j := by
  induction j with
  | zero => rw [addCarry_zero, rangeG_self]
  | succ j ih =>
    rw [addCarry_succ, ih]
    cases j with
    | zero =>
      simp [rangeG]
    | succ j =>
      simp [rangeG, hp (j + 1) (by omega)]

/-! ### 2-adic valuation helper for Draper's `G` and `C` invariants -/

private def lowVal : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then lowVal ((n + 1) / 2) + 1 else 0

private theorem lowVal_of_odd {j : ℕ} (h : j % 2 = 1) : lowVal j = 0 := by
  cases j with
  | zero => omega
  | succ n => simp [lowVal, show (n + 1) % 2 ≠ 0 by omega]

private theorem lowVal_two_mul {j : ℕ} (hj : 0 < j) : lowVal (2 * j) = lowVal j + 1 := by
  cases j with
  | zero => omega
  | succ n =>
    have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [heq, lowVal]
    have heven : ((2 * n + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * n + 1) + 1) / 2 = n + 1 := by omega
    simp [heven, hdiv]

private theorem lowVal_mul_two_pow {k s : ℕ} (hk : 0 < k) :
    lowVal (k * 2 ^ s) = lowVal k + s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : k * 2 ^ (s + 1) = 2 * (k * 2 ^ s) := by rw [pow_succ]; ring
    rw [h1, lowVal_two_mul (Nat.mul_pos hk (Nat.two_pow_pos s)), ih]
    omega

private theorem two_pow_lowVal_dvd {j : ℕ} (hj : 0 < j) : 2 ^ lowVal j ∣ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases he : j % 2 = 0
    · have hhalf : 0 < j / 2 := by omega
      have hlt : j / 2 < j := Nat.div_lt_self hj (by omega)
      have hj2 : j = 2 * (j / 2) := by omega
      have hlv : lowVal j = lowVal (j / 2) + 1 := by
        conv_lhs => rw [hj2]
        exact lowVal_two_mul hhalf
      rw [hlv, pow_succ']
      obtain ⟨k, hk⟩ := ih (j / 2) hlt hhalf
      refine ⟨k, ?_⟩
      calc
        j = 2 * (j / 2) := hj2
        _ = 2 * (2 ^ lowVal (j / 2) * k) := congrArg (2 * ·) hk
        _ = 2 * 2 ^ lowVal (j / 2) * k := by ring
    · rw [lowVal_of_odd (by omega), pow_zero]
      exact one_dvd j

private theorem not_two_pow_succ_lowVal_dvd {j : ℕ} (hj : 0 < j) :
    ¬(2 ^ (lowVal j + 1) ∣ j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases he : j % 2 = 0
    · have hhalf : 0 < j / 2 := by omega
      have hlt : j / 2 < j := Nat.div_lt_self hj (by omega)
      have hj2 : j = 2 * (j / 2) := by omega
      have hlv : lowVal j = lowVal (j / 2) + 1 := by
        conv_lhs => rw [hj2]
        exact lowVal_two_mul hhalf
      rw [hlv]
      intro hdvd
      apply ih (j / 2) hlt hhalf
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      rw [pow_succ'] at hk
      have h2 : 2 * (j / 2) = 2 * (2 ^ (lowVal (j / 2) + 1) * k) := by
        calc
          2 * (j / 2) = j := hj2.symm
          _ = 2 * 2 ^ (lowVal (j / 2) + 1) * k := hk
          _ = 2 * (2 ^ (lowVal (j / 2) + 1) * k) := by ring
      omega
    · rw [lowVal_of_odd (by omega)]
      simp only [zero_add, pow_one]
      intro ⟨k, hk⟩; omega

private theorem two_pow_dvd_iff_le_lowVal {j s : ℕ} (hj : 0 < j) :
    2 ^ s ∣ j ↔ s ≤ lowVal j := by
  constructor
  · intro hd
    by_contra hlt
    have hs : lowVal j + 1 ≤ s := by omega
    exact not_two_pow_succ_lowVal_dvd hj (dvd_trans (Nat.pow_dvd_pow 2 hs) hd)
  · intro hle
    exact dvd_trans (Nat.pow_dvd_pow 2 hle) (two_pow_lowVal_dvd hj)

private theorem two_pow_lowVal_le {j : ℕ} (hj : 0 < j) : 2 ^ lowVal j ≤ j :=
  Nat.le_of_dvd hj (two_pow_lowVal_dvd hj)

private theorem lowVal_le_log {j q : ℕ} (hj : 0 < j) (hjq : j ≤ q) :
    lowVal j ≤ Nat.log 2 q := by
  have h1 : 2 ^ lowVal j ≤ q := le_trans (two_pow_lowVal_le hj) hjq
  exact Nat.le_log_of_pow_le (by omega) h1

private theorem lowVal_sub_two_pow {j s : ℕ} (hj : 0 < j) (hs : s < lowVal j) :
    lowVal (j - 2 ^ s) = s := by
  obtain ⟨k, hk⟩ := (two_pow_dvd_iff_le_lowVal hj).mpr (show s + 1 ≤ lowVal j by omega)
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; simp at hk; omega
  have hsub : j - 2 ^ s = (2 * k - 1) * 2 ^ s := by
    have hadd : (2 * k - 1) * 2 ^ s + 2 ^ s = 2 ^ (s + 1) * k := by
      cases k with
      | zero => omega
      | succ k =>
        have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [hsub1, pow_succ]; ring
    omega
  rw [hsub, lowVal_mul_two_pow (by omega), lowVal_of_odd (by omega), zero_add]

/-- **Correctness of `draperPrefixCircuit`**: given initial generate bits `Z[j] = g0 (j - 1)`
(`1 ≤ j ≤ q`), propagate bits `P0[i] = p0 i` (`1 ≤ i < q`) satisfying mutual exclusion
`g0 i = true → p0 i = false` for `1 ≤ i < q`, and clean `P`-tree ancillas `anc`, executing
`draperPrefixCircuit q P0 Z anc` computes `Z[j] = rangeG g0 p0 0 j` (`1 ≤ j ≤ q`), restores all
ancillas in `anc` to `false`, and leaves every wire outside `Z.tail ++ anc` unchanged. -/
theorem draperPrefixCircuit_exec {W q : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ P0 ++ Z ++ anc, w < W)
    (g0 p0 : ℕ → Bool)
    (hexcl : ∀ i, 1 ≤ i → i < q → g0 i = true → p0 i = false)
    (x : Fin W → Bool)
    (hinitP : ∀ i, 1 ≤ i → i < q → readBit x (P0.getD i 0) = p0 i)
    (hinitZ : ∀ j, 1 ≤ j → j ≤ q → readBit x (Z.getD j 0) = g0 (j - 1))
    (hinitA : ∀ a ∈ anc, readBit x a = false) :
    let y := LayeredCircuit.exec (draperPrefixCircuit q P0 Z anc) x
    (∀ j, 1 ≤ j → j ≤ q → readBit y (Z.getD j 0) = rangeG g0 p0 0 j) ∧
    (∀ a ∈ anc, readBit y a = false) ∧
    (∀ w, w ∉ Z.tail ++ anc → readBit y w = readBit x w) := by
  have hndPA : (P0 ++ anc).Nodup := by
    rw [List.append_assoc, List.nodup_append] at hnd
    rw [List.nodup_append] at hnd
    exact List.nodup_append.mpr ⟨hnd.1, hnd.2.1.2.1, fun a ha b hb =>
      hnd.2.2 a ha b (List.mem_append_right _ hb)⟩
  have hltPA : ∀ w ∈ P0 ++ anc, w < W := fun w hw => by
    rcases List.mem_append.mp hw with hP | hA
    · exact hlt w (List.mem_append_left _ (List.mem_append_left _ hP))
    · exact hlt w (List.mem_append_right _ hA)
  have hndZ : Z.Nodup := by
    rw [List.append_assoc, List.nodup_append] at hnd
    exact (List.nodup_append.mp hnd.2.1).1
  have hdisjZPA : ∀ a ∈ Z, ∀ b ∈ P0 ++ anc, a ≠ b := by
    intro a ha b hb
    rw [List.append_assoc, List.nodup_append] at hnd
    have hZanc := (List.nodup_append.mp hnd.2.1).2.2
    rcases List.mem_append.mp hb with hbP | hbA
    · exact (hnd.2.2 b hbP a (List.mem_append_left _ ha)).symm
    · exact hZanc a ha b hbA
  set L := Nat.log 2 q
  set pFwd : LayeredCircuit := (List.range (L - 1)).map fun i => pRound q P0 anc (i + 1)
  set gAll : LayeredCircuit := (List.range L).map fun i => gRound q P0 Z anc (i + 1)
  set cAll : LayeredCircuit := ((List.range L).reverse).map fun i => cRound q P0 Z anc (i + 1)
  set pBwd : LayeredCircuit := ((List.range (L - 1)).reverse).map fun i => pRound q P0 anc (i + 1)
  have h4 := exec_draper_eq_four_phase hP0 hZ hanc hnd x
  dsimp only at h4
  -- Step 1: pFwd computes rangeP on all P-tree levels and only writes to anc.
  set x1 := LayeredCircuit.exec pFwd x
  have hpFwd_inv : ∀ k, k ≤ L - 1 →
      let yk := LayeredCircuit.exec ((List.range k).map fun i => pRound q P0 anc (i + 1)) x
      (∀ t, t ≤ k → t < L → ∀ m, 1 ≤ m → (m + 1) * 2 ^ t ≤ q →
        readBit yk (pWire q P0 anc t m) = rangeP p0 (m * 2 ^ t) ((m + 1) * 2 ^ t)) ∧
      (∀ t, k < t → t < L → ∀ m, 1 ≤ m → (m + 1) * 2 ^ t ≤ q →
        readBit yk (pWire q P0 anc t m) = false) ∧
      (∀ w, w ∉ anc → readBit yk w = readBit x w) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro t ht _ m hm1 hm2
        have ht0 : t = 0 := by omega
        subst ht0
        simp only [List.range_zero, List.map_nil, LayeredCircuit.exec_nil, pWire_zero,
          pow_zero, mul_one, rangeP_succ_self]
        exact hinitP m hm1 (by simp at hm2; omega)
      · intro t ht1 htL m hm1 hm2
        rcases pWire_mem hP0 hanc htL hm1 hm2 with ⟨h0, _⟩ | ⟨_, hmA, _⟩
        · omega
        · simpa using hinitA _ hmA
      · intro w _; simp
    | succ k ih =>
      obtain ⟨ih_done, ih_zero, ih_out⟩ := ih (by omega)
      set yk := LayeredCircuit.exec ((List.range k).map fun i => pRound q P0 anc (i + 1)) x
      have hstep :
          LayeredCircuit.exec ((List.range (k + 1)).map fun i => pRound q P0 anc (i + 1)) x =
            LayeredCircuit.exec [pRound q P0 anc (k + 1)] yk := by
        rw [List.range_succ, List.map_append, List.map_singleton, LayeredCircuit.exec_append]
      rw [hstep]
      have hLv : RevLayer.Valid W (pRound q P0 anc (k + 1)) :=
        pRound_valid hP0 hanc hndPA hltPA (by omega) (by omega)
      have htarg_mem : ∀ g ∈ pRound q P0 anc (k + 1),
          pLevelMem q P0 anc (k + 1) g.target := by
        intro g hg
        obtain ⟨m, hm1, hm2, rfl⟩ := mem_pRound_iff.mp hg
        have hmul : (m + 1) * 2 ^ (k + 1) ≤ q :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by rw [pLevelCount_eq] at hm2; omega)
        exact pLevelMem_iff.mpr ⟨m, hm1, hmul, by simp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro t htk htL m hm1 hm2
        by_cases hteq : t = k + 1
        · subst hteq
          have hm_le : m ≤ pLevelCount q (k + 1) := by
            have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hm2
            rw [pLevelCount_eq]; omega
          have hg : RevGate.toffoli (pWire q P0 anc k (2 * m))
              (pWire q P0 anc k (2 * m + 1)) (pWire q P0 anc (k + 1) m) ∈
              pRound q P0 anc (k + 1) :=
            mem_pRound_iff.mpr ⟨m, hm1, by omega, rfl⟩
          have hread := LayeredCircuit.readBit_exec_singleton_of_mem hLv hg yk
          simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
            Bool.and_true] at hread
          have hzero := ih_zero (k + 1) (by omega) htL m hm1 hm2
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
          have hpos_k : 0 < 2 ^ k := Nat.two_pow_pos k
          have hc1 := ih_done k le_rfl (by omega) (2 * m) (by omega)
            (by rw [hpow] at hm2; nlinarith)
          have hc2 := ih_done k le_rfl (by omega) (2 * m + 1) (by omega)
            (by rw [hpow] at hm2; nlinarith)
          rw [hread, hzero, Bool.false_xor, hc1, hc2]
          have h1 : m * 2 ^ (k + 1) = 2 * m * 2 ^ k := by rw [hpow]; ring
          have h3 : (m + 1) * 2 ^ (k + 1) = (2 * m + 1 + 1) * 2 ^ k := by rw [hpow]; ring
          rw [h1, h3]
          exact (rangeP_split p0 (by nlinarith) (by nlinarith)).symm
        · have hne : ∀ g ∈ pRound q P0 anc (k + 1), g.target ≠ pWire q P0 anc t m := by
            intro g hg heq
            exact pLevelMem_disjoint hP0 hanc hndPA (by omega) htL (by omega)
              (heq ▸ htarg_mem g hg) (pLevelMem_iff.mpr ⟨m, hm1, hm2, rfl⟩)
          rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne]
          exact ih_done t (by omega) htL m hm1 hm2
      · intro t htk htL m hm1 hm2
        have hne : ∀ g ∈ pRound q P0 anc (k + 1), g.target ≠ pWire q P0 anc t m := by
          intro g hg heq
          exact pLevelMem_disjoint hP0 hanc hndPA (by omega) htL (by omega)
            (heq ▸ htarg_mem g hg) (pLevelMem_iff.mpr ⟨m, hm1, hm2, rfl⟩)
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne]
        exact ih_zero t (by omega) htL m hm1 hm2
      · intro w hw
        have hne : ∀ g ∈ pRound q P0 anc (k + 1), g.target ≠ w := by
          intro g hg heq
          obtain ⟨m, hm1, hm2, htarget⟩ := pLevelMem_iff.mp (htarg_mem g hg)
          rcases pWire_mem hP0 hanc (by omega) hm1 hm2 with ⟨h0, _⟩ | ⟨_, hmA, _⟩
          · omega
          · exact hw (heq ▸ htarget ▸ hmA)
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne]
        exact ih_out w hw
  obtain ⟨hx1_P, _, hx1_out⟩ := hpFwd_inv (L - 1) le_rfl
  -- Step 2: gAll computes rangeG (j - 2^(min (lowVal j) s)) j into Z[j] and only writes Z.tail.
  set x2 := LayeredCircuit.exec gAll x1
  have hgAll_inv : ∀ s, s ≤ L →
      let ys := LayeredCircuit.exec ((List.range s).map fun i => gRound q P0 Z anc (i + 1)) x1
      (∀ j, 1 ≤ j → j ≤ q →
        readBit ys (Z.getD j 0) = rangeG g0 p0 (j - 2 ^ min (lowVal j) s) j) ∧
      (∀ w, w ∉ Z.tail → readBit ys w = readBit x1 w) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro j hj1 hjq
        simp only [List.range_zero, List.map_nil, LayeredCircuit.exec_nil, Nat.min_zero, pow_zero]
        have hZmem : Z.getD j 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
        have hnotA : Z.getD j 0 ∉ anc := fun hA =>
          hdisjZPA _ hZmem _ (List.mem_append_right _ hA) rfl
        rw [hx1_out _ hnotA, hinitZ j hj1 hjq]
        have hrg : rangeG g0 p0 (j - 1) j = g0 (j - 1) := by
          have hj' : j = (j - 1) + 1 := by omega
          conv_lhs => arg 4; rw [hj']
          exact rangeG_succ_self g0 p0 (j - 1)
        exact hrg.symm
      · intro w _; simp
    | succ s ih =>
      obtain ⟨ih_Z, ih_out⟩ := ih (by omega)
      set ys := LayeredCircuit.exec ((List.range s).map fun i => gRound q P0 Z anc (i + 1)) x1
      have hstep :
          LayeredCircuit.exec ((List.range (s + 1)).map fun i => gRound q P0 Z anc (i + 1)) x1 =
            LayeredCircuit.exec [gRound q P0 Z anc (s + 1)] ys := by
        rw [List.range_succ, List.map_append, List.map_singleton, LayeredCircuit.exec_append]
      rw [hstep]
      have hLv : RevLayer.Valid W (gRound q P0 Z anc (s + 1)) :=
        gRound_valid hP0 hZ hanc hnd hlt (by omega) hs
      have hnotTail : ∀ w, w ∉ Z.tail → ∀ g ∈ gRound q P0 Z anc (s + 1), g.target ≠ w := by
        intro w hw g hg heq
        obtain ⟨m, hm', rfl⟩ := mem_gRound_iff.mp hg
        have hmul : (m + 1) * 2 ^ (s + 1) ≤ q :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (Nat.succ_le_of_lt hm')
        have hidx_pos : 1 ≤ (2 * m + 2) * 2 ^ s := by
          have := Nat.two_pow_pos s; nlinarith
        have hidx_le : (2 * m + 2) * 2 ^ s ≤ q := by
          rw [pow_succ'] at hmul; linarith
        have hmem_tail : Z.getD ((2 * m + 2) * 2 ^ s) 0 ∈ Z.tail := by
          cases hZc : Z with
          | nil => simp [hZc] at hZ
          | cons z0 zt =>
            have hlt_zt : (2 * m + 2) * 2 ^ s - 1 < zt.length := by simp [hZc] at hZ; omega
            have heq_idx : (2 * m + 2) * 2 ^ s = ((2 * m + 2) * 2 ^ s - 1) + 1 := by omega
            rw [heq_idx,
              getD_eq (z0 :: zt) 0 (by simp [hZc] at hZ; simp only [List.length_cons]; omega)]
            exact List.getElem_mem hlt_zt
        simp only [RevGate.target_toffoli, Nat.add_sub_cancel] at heq
        exact hw (heq ▸ hmem_tail)
      refine ⟨?_, ?_⟩
      · intro j hj1 hjq
        by_cases hlv : s + 1 ≤ lowVal j
        · obtain ⟨k, hk⟩ := (two_pow_dvd_iff_le_lowVal (by omega)).mpr hlv
          have hkpos : 0 < k := by
            by_contra h0; have hk0 : k = 0 := by omega
            subst hk0; simp at hk; omega
          set m := k - 1
          have hjm : j = (2 * m + 2) * 2 ^ s := by
            have hk2 : 2 * m + 2 = 2 * k := by omega
            rw [hk, pow_succ', hk2]; ring
          have hm_lt : m < q / 2 ^ (s + 1) := by
            have : (m + 1) * 2 ^ (s + 1) ≤ q := by rw [pow_succ']; linarith
            have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr this
            omega
          have hg : RevGate.toffoli (Z.getD ((2 * m + 1) * 2 ^ s) 0)
              (pWire q P0 anc s (2 * m + 1)) (Z.getD ((2 * m + 2) * 2 ^ s) 0) ∈
              gRound q P0 Z anc (s + 1) :=
            mem_gRound_iff.mpr ⟨m, hm_lt, by simp⟩
          have hread := LayeredCircuit.readBit_exec_singleton_of_mem hLv hg ys
          simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
            Bool.and_true] at hread
          rw [← hjm] at hread
          have hpos_s : 0 < 2 ^ s := Nat.two_pow_pos s
          have hleft_eq : (2 * m + 1) * 2 ^ s = j - 2 ^ s := by
            have hadd : (2 * m + 1) * 2 ^ s + 2 ^ s = j := by rw [hjm]; ring
            omega
          have hleft_pos : 1 ≤ j - 2 ^ s := by nlinarith
          have hleft_le : j - 2 ^ s ≤ q := by omega
          have hleft_lv : lowVal (j - 2 ^ s) = s := lowVal_sub_two_pow (by omega) (by omega)
          have hZ_left : readBit ys (Z.getD ((2 * m + 1) * 2 ^ s) 0) =
              rangeG g0 p0 (j - 2 ^ (s + 1)) (j - 2 ^ s) := by
            rw [hleft_eq, ih_Z _ hleft_pos hleft_le, hleft_lv, min_self]
            congr 1; rw [pow_succ']; omega
          have hZ_cur : readBit ys (Z.getD j 0) = rangeG g0 p0 (j - 2 ^ s) j := by
            rw [ih_Z j hj1 hjq, Nat.min_eq_right (by omega)]
          have hP_not_Z : pWire q P0 anc s (2 * m + 1) ∉ Z.tail := by
            intro hmem
            have hZmem : pWire q P0 anc s (2 * m + 1) ∈ Z := List.mem_of_mem_tail hmem
            have hPAmem : pWire q P0 anc s (2 * m + 1) ∈ P0 ++ anc :=
              pLevelMem_subset hP0 hanc (by omega)
                (pLevelMem_iff.mpr ⟨2 * m + 1, by omega, by linarith, rfl⟩)
            exact hdisjZPA _ hZmem _ hPAmem rfl
          have hP_val : readBit ys (pWire q P0 anc s (2 * m + 1)) =
              rangeP p0 (j - 2 ^ s) j := by
            rw [ih_out _ hP_not_Z,
              hx1_P s (by omega) (by omega) (2 * m + 1) (by omega) (by linarith)]
            have h1 : (2 * m + 1) * 2 ^ s = j - 2 ^ s := hleft_eq
            have h2 : (2 * m + 1 + 1) * 2 ^ s = j := by rw [hjm]
            rw [h1, h2]
          rw [hread, hZ_cur, hZ_left, hP_val, Nat.min_eq_right hlv, Bool.and_comm]
          have hle1 : j - 2 ^ (s + 1) ≤ j - 2 ^ s := by rw [pow_succ']; omega
          have hle2 : j - 2 ^ s ≤ j := Nat.sub_le _ _
          have hexcl' : ∀ i, j - 2 ^ s ≤ i → i < j → g0 i = true → p0 i = false :=
            fun i h1 h2 => hexcl i (by omega) (by omega)
          exact (rangeG_split_xor hle1 hle2 hexcl').symm
        · have hne : ∀ g ∈ gRound q P0 Z anc (s + 1), g.target ≠ Z.getD j 0 := by
            intro g hg heq
            obtain ⟨m, hm', rfl⟩ := mem_gRound_iff.mp hg
            have hmul : (m + 1) * 2 ^ (s + 1) ≤ q :=
              (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (Nat.succ_le_of_lt hm')
            have hidx_le : (2 * m + 2) * 2 ^ s ≤ q := by rw [pow_succ'] at hmul; linarith
            simp only [RevGate.target_toffoli, Nat.add_sub_cancel] at heq
            rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega)] at heq
            have hjeq := (List.Nodup.getElem_inj_iff hndZ).mp heq
            have hdvd : 2 ^ (s + 1) ∣ j := ⟨m + 1, by rw [← hjeq, pow_succ']; ring⟩
            exact hlv ((two_pow_dvd_iff_le_lowVal (by omega)).mp hdvd)
          rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne, ih_Z j hj1 hjq,
            Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      · intro w hw
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (hnotTail w hw)]
        exact ih_out w hw
  obtain ⟨hx2_Z, hx2_out⟩ := hgAll_inv L le_rfl
  -- Step 3: cAll completes rangeG 0 j on all 1 ≤ j ≤ q and only writes Z.tail.
  set x3 := LayeredCircuit.exec cAll x2
  have hcAll_inv : ∀ k, k ≤ L →
      let t := L - k
      let yk := LayeredCircuit.exec
        ((((List.range L).reverse).take k).map fun i => cRound q P0 Z anc (i + 1)) x2
      (∀ j, 1 ≤ j → j ≤ q →
        readBit yk (Z.getD j 0) =
          if t ≤ lowVal j then rangeG g0 p0 0 j
          else rangeG g0 p0 (j - 2 ^ lowVal j) j) ∧
      (∀ w, w ∉ Z.tail → readBit yk w = readBit x1 w) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro j hj1 hjq
        simp only [List.take_zero, List.map_nil, LayeredCircuit.exec_nil, Nat.sub_zero]
        rw [hx2_Z j hj1 hjq, Nat.min_eq_left (lowVal_le_log (by omega) hjq)]
        split_ifs with hLle
        · have hdvd : 2 ^ L ∣ j := (two_pow_dvd_iff_le_lowVal (by omega)).mpr hLle
          have hjlt : j < 2 ^ (L + 1) :=
            lt_of_le_of_lt hjq (Nat.lt_pow_succ_log_self (by omega) q)
          obtain ⟨m, hm⟩ := hdvd
          have hm1 : m = 1 := by
            rw [pow_succ] at hjlt
            have hpos := Nat.two_pow_pos L
            nlinarith
          have hjL : j = 2 ^ L := by rw [hm, hm1, mul_one]
          have hlvL : lowVal j = L := by
            have := lowVal_le_log (show 0 < j by omega) hjq; omega
          rw [hlvL, ← hjL, Nat.sub_self]
        · rfl
      · intro w hw; simpa using hx2_out w hw
    | succ k ih =>
      obtain ⟨ih_Z, ih_out⟩ := ih (by omega)
      set t := L - (k + 1)
      set yk := LayeredCircuit.exec
        ((((List.range L).reverse).take k).map fun i => cRound q P0 Z anc (i + 1)) x2
      have htake : ((List.range L).reverse).take (k + 1) =
          ((List.range L).reverse).take k ++ [t] := by
        have hlen : k < (List.range L).reverse.length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlen]
        congr 2
        rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        omega
      have hstep : LayeredCircuit.exec
            ((((List.range L).reverse).take (k + 1)).map fun i => cRound q P0 Z anc (i + 1)) x2 =
          LayeredCircuit.exec [cRound q P0 Z anc (t + 1)] yk := by
        rw [htake, List.map_append, List.map_singleton, LayeredCircuit.exec_append]
      rw [hstep]
      have hLv : RevLayer.Valid W (cRound q P0 Z anc (t + 1)) :=
        cRound_valid hP0 hZ hanc hnd hlt (by omega) (by omega)
      have hnotTail : ∀ w, w ∉ Z.tail → ∀ g ∈ cRound q P0 Z anc (t + 1), g.target ≠ w := by
        intro w hw g hg heq
        obtain ⟨m, hm1, hm2, rfl⟩ := mem_cRound_iff.mp hg
        simp only [Nat.add_sub_cancel, RevGate.target_toffoli] at hm2 heq
        have h2m1 : (2 * m + 1) * 2 ^ t ≤ q :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by omega)
        have hpos : 1 ≤ (2 * m + 1) * 2 ^ t := by have := Nat.two_pow_pos t; nlinarith
        have hmem_tail : Z.getD ((2 * m + 1) * 2 ^ t) 0 ∈ Z.tail := by
          cases hZc : Z with
          | nil => simp [hZc] at hZ
          | cons z0 zt =>
            have hlt_zt : (2 * m + 1) * 2 ^ t - 1 < zt.length := by simp [hZc] at hZ; omega
            have heq_idx : (2 * m + 1) * 2 ^ t = ((2 * m + 1) * 2 ^ t - 1) + 1 := by omega
            rw [heq_idx,
              getD_eq (z0 :: zt) 0 (by simp [hZc] at hZ; simp only [List.length_cons]; omega)]
            exact List.getElem_mem hlt_zt
        exact hw (heq ▸ hmem_tail)
      refine ⟨?_, ?_⟩
      · intro j hj1 hjq
        by_cases hact : lowVal j = t ∧ j ≠ 2 ^ t
        · obtain ⟨hlv, hne_pow⟩ := hact
          obtain ⟨r, hr⟩ := two_pow_lowVal_dvd (show 0 < j by omega)
          rw [hlv] at hr
          have hr_odd : r % 2 = 1 := by
            by_contra he
            have h2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
            obtain ⟨r', rfl⟩ := h2
            have hdvd : 2 ^ (t + 1) ∣ j := ⟨r', by rw [hr, pow_succ]; ring⟩
            exact not_two_pow_succ_lowVal_dvd (by omega) (hlv ▸ hdvd)
          have hr_ge3 : 3 ≤ r := by
            have : r ≠ 0 := by intro h0; subst h0; simp at hr; omega
            have : r ≠ 1 := by intro h1; subst h1; rw [mul_one] at hr; exact hne_pow hr
            omega
          set m := (r - 1) / 2
          have hm1 : 1 ≤ m := by omega
          have hjm : j = (2 * m + 1) * 2 ^ t := by
            have hr2 : 2 * m + 1 = r := by omega
            rw [hr, hr2, mul_comm]
          have hm_lt : m < 1 + (q / 2 ^ t - 1) / 2 := by
            have hdiv : 2 * m + 1 ≤ q / 2 ^ t :=
              (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mpr (hjm ▸ hjq)
            omega
          have hg : RevGate.toffoli (Z.getD (2 * m * 2 ^ t) 0)
              (pWire q P0 anc t (2 * m)) (Z.getD ((2 * m + 1) * 2 ^ t) 0) ∈
              cRound q P0 Z anc (t + 1) :=
            mem_cRound_iff.mpr ⟨m, hm1, by simpa using hm_lt, by simp⟩
          have hread := LayeredCircuit.readBit_exec_singleton_of_mem hLv hg yk
          simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
            Bool.and_true] at hread
          rw [← hjm] at hread
          have hpos_t : 0 < 2 ^ t := Nat.two_pow_pos t
          have hprev_pos : 1 ≤ 2 * m * 2 ^ t := by nlinarith
          have hprev_le : 2 * m * 2 ^ t ≤ q := by nlinarith
          have hprev_lv : t + 1 ≤ lowVal (2 * m * 2 ^ t) :=
            (two_pow_dvd_iff_le_lowVal (by omega)).mp ⟨m, by rw [pow_succ']; ring⟩
          have hZ_prev : readBit yk (Z.getD (2 * m * 2 ^ t) 0) =
              rangeG g0 p0 0 (2 * m * 2 ^ t) := by
            rw [ih_Z _ hprev_pos hprev_le, ite_eq_left (by omega)]
          have hZ_cur : readBit yk (Z.getD j 0) = rangeG g0 p0 (2 * m * 2 ^ t) j := by
            rw [ih_Z j hj1 hjq, ite_eq_right (by omega), hlv]
            congr 1
            have hadd : 2 * m * 2 ^ t + 2 ^ t = j := by rw [hjm]; ring
            omega
          have hP_not_Z : pWire q P0 anc t (2 * m) ∉ Z.tail := by
            intro hmem
            have hZmem : pWire q P0 anc t (2 * m) ∈ Z := List.mem_of_mem_tail hmem
            have hPAmem : pWire q P0 anc t (2 * m) ∈ P0 ++ anc :=
              pLevelMem_subset hP0 hanc (by omega)
                (pLevelMem_iff.mpr ⟨2 * m, by omega, hjm ▸ hjq, rfl⟩)
            exact hdisjZPA _ hZmem _ hPAmem rfl
          have hP_val : readBit yk (pWire q P0 anc t (2 * m)) =
              rangeP p0 (2 * m * 2 ^ t) j := by
            rw [ih_out _ hP_not_Z, hx1_P t (by omega) (by omega) (2 * m) (by omega) (hjm ▸ hjq)]
            rw [hjm]
          rw [hread, hZ_cur, hZ_prev, hP_val, ite_eq_left (by omega), Bool.and_comm]
          have hexcl' : ∀ i, 2 * m * 2 ^ t ≤ i → i < j → g0 i = true → p0 i = false :=
            fun i h1 h2 => hexcl i (by omega) (by omega)
          have hprev_le_j : 2 * m * 2 ^ t ≤ j := by rw [hjm]; nlinarith
          exact (rangeG_split_xor (Nat.zero_le _) hprev_le_j hexcl').symm
        · have hne : ∀ g ∈ cRound q P0 Z anc (t + 1), g.target ≠ Z.getD j 0 := by
            intro g hg heq
            obtain ⟨m, hm1, hm2, rfl⟩ := mem_cRound_iff.mp hg
            simp only [Nat.add_sub_cancel, RevGate.target_toffoli] at hm2 heq
            have h2m1 : (2 * m + 1) * 2 ^ t ≤ q :=
              (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by omega)
            rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega)] at heq
            have hjeq := (List.Nodup.getElem_inj_iff hndZ).mp heq
            have hlv : lowVal j = t := by
              rw [← hjeq, lowVal_mul_two_pow (by omega), lowVal_of_odd (by omega), zero_add]
            have hne_p : j ≠ 2 ^ t := by
              rw [← hjeq]; have := Nat.two_pow_pos t; nlinarith
            exact hact ⟨hlv, hne_p⟩
          rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne, ih_Z j hj1 hjq]
          by_cases hgt : L - k ≤ lowVal j
          · rw [ite_eq_left hgt, ite_eq_left (by omega)]
          · by_cases heq : lowVal j = t
            · have hjp : j = 2 ^ t := by
                by_contra hne_p; exact hact ⟨heq, hne_p⟩
              rw [ite_eq_right hgt, ite_eq_left (by omega), heq, ← hjp, Nat.sub_self]
            · rw [ite_eq_right hgt, ite_eq_right (by omega)]
      · intro w hw
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (hnotTail w hw)]
        exact ih_out w hw
  obtain ⟨hx3_Z, hx3_out⟩ := hcAll_inv L le_rfl
  have htakeL : ((List.range L).reverse).take L = (List.range L).reverse :=
    List.take_of_length_le (by simp)
  rw [htakeL] at hx3_Z hx3_out
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at hx3_Z
  -- Step 4: pBwd uncomputes pFwd on P0 ++ anc while leaving Z and outside wires untouched.
  have hpBwd_eq_rev : ∀ z : Fin W → Bool,
      LayeredCircuit.exec pBwd z = LayeredCircuit.exec pFwd.rev z := by
    have hlayer_rev (L' : RevLayer) (hLv : RevLayer.Valid W L') (z : Fin W → Bool) :
        LayeredCircuit.exec [L'.reverse] z = LayeredCircuit.exec [L'] z := by
      apply funext_readBit
      intro w
      by_cases hmem : ∃ g ∈ L', g.target = w
      · obtain ⟨g, hg, rfl⟩ := hmem
        rw [LayeredCircuit.readBit_exec_singleton_of_mem hLv.reverse (List.mem_reverse.mpr hg),
          LayeredCircuit.readBit_exec_singleton_of_mem hLv hg]
      · rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne (fun g hg => fun heq =>
            hmem ⟨g, List.mem_reverse.mp hg, heq⟩),
          LayeredCircuit.readBit_exec_singleton_of_forall_ne (fun g hg => fun heq =>
            hmem ⟨g, hg, heq⟩)]
    have hgen : ∀ (C : LayeredCircuit), LayeredCircuit.Valid W C →
        ∀ z : Fin W → Bool, LayeredCircuit.exec C.reverse z = LayeredCircuit.exec C.rev z := by
      intro C hCv
      induction C with
      | nil =>
        intro z
        have hnil : LayeredCircuit.Valid W [] := LayeredCircuit.valid_iff.mpr (by simp)
        simpa [LayeredCircuit.exec_nil] using (hnil.exec_rev_exec z).symm
      | cons L' Cs ih =>
        intro z
        have hLv : RevLayer.Valid W L' := hCv.mem (List.mem_cons_self ..)
        have hCsv : LayeredCircuit.Valid W Cs :=
          LayeredCircuit.valid_iff.mpr fun L'' hL'' => hCv.mem (List.mem_cons_of_mem _ hL'')
        rw [List.reverse_cons, LayeredCircuit.exec_append, LayeredCircuit.rev_cons,
          LayeredCircuit.exec_append, ih hCsv z, hlayer_rev L' hLv]
    have hpFwd_valid : LayeredCircuit.Valid W pFwd :=
      LayeredCircuit.valid_iff.mpr fun L' hL' => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL'
        have hilt := List.mem_range.mp hi
        exact pRound_valid hP0 hanc hndPA hltPA (by omega) (by omega)
    have hrev_eq : pBwd = pFwd.reverse := by simp [pBwd, pFwd, List.map_reverse]
    rw [hrev_eq]
    exact hgen pFwd hpFwd_valid
  have hpFwd_valid : LayeredCircuit.Valid W pFwd :=
    LayeredCircuit.valid_iff.mpr fun L' hL' => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL'
      have hilt := List.mem_range.mp hi
      exact pRound_valid hP0 hanc hndPA hltPA (by omega) (by omega)
  have hpBwd_wires : ∀ w ∈ LayeredCircuit.wires pBwd, w ∈ P0 ++ anc := by
    intro w hw
    rw [LayeredCircuit.mem_wires_iff] at hw
    obtain ⟨L', hL', hwL⟩ := hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL'
    have hilt := List.mem_range.mp (List.mem_reverse.mp hi)
    rcases pRound_wires_mem (by omega) hwL with h1 | h2
    · exact pLevelMem_subset hP0 hanc (by omega) h1
    · exact pLevelMem_subset hP0 hanc (by omega) h2
  have hpBwd_not_anc : ∀ w, w ∉ anc → readBit (LayeredCircuit.exec pBwd x3) w = readBit x3 w := by
    intro w hw
    have hgen : ∀ (C : LayeredCircuit), (∀ L' ∈ C, ∀ g ∈ L', g.target ∈ anc) →
        ∀ z : Fin W → Bool, readBit (LayeredCircuit.exec C z) w = readBit z w := by
      intro C hC z
      induction C generalizing z with
      | nil => simp
      | cons L' Cs ih =>
        rw [LayeredCircuit.exec_cons L' Cs z,
          ih (fun L'' hL'' => hC L'' (List.mem_cons_of_mem _ hL''))]
        refine LayeredCircuit.readBit_exec_singleton_of_forall_ne ?_ z
        intro g hg heq
        exact hw (heq ▸ hC L' (List.mem_cons_self ..) g hg)
    refine hgen pBwd (fun L' hL' g hg => ?_) x3
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL'
    have hilt := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨m, hm1, hm2, rfl⟩ := mem_pRound_iff.mp hg
    have hmul : (m + 1) * 2 ^ (i + 1) ≤ q :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by rw [pLevelCount_eq] at hm2; omega)
    rcases pWire_mem hP0 hanc (by omega) hm1 hmul with ⟨h0, _⟩ | ⟨_, hmA, _⟩
    · omega
    · simpa using hmA
  -- Agreement of x3 and x1 on all wires of pBwd (which lie in P0 ++ anc, disjoint from Z.tail)
  have hagree : ∀ w ∈ LayeredCircuit.wires pBwd, readBit x3 w = readBit x1 w := by
    intro w hw
    have hPA := hpBwd_wires w hw
    have hnotZ : w ∉ Z.tail := fun hm =>
      hdisjZPA w (List.mem_of_mem_tail hm) w hPA rfl
    exact hx3_out w hnotZ
  have hExec_agree : ∀ (C : LayeredCircuit) (u v : Fin W → Bool),
      (∀ w ∈ LayeredCircuit.wires C, readBit u w = readBit v w) →
      ∀ w ∈ LayeredCircuit.wires C,
        readBit (LayeredCircuit.exec C u) w = readBit (LayeredCircuit.exec C v) w := by
    intro C
    have hall : ∀ (ls : List ℕ) (u v : Fin W → Bool),
        (∀ c ∈ ls, readBit u c = readBit v c) →
        ls.all (readBit u) = ls.all (readBit v) := by
      intro ls u v h
      induction ls with
      | nil => simp
      | cons a as ih =>
        simp [h a (List.mem_cons_self ..), ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    have hgate : ∀ (g : RevGate) (u v : Fin W → Bool),
        (∀ w ∈ g.wires, readBit u w = readBit v w) →
        ∀ w ∈ g.wires, readBit (g.step u) w = readBit (g.step v) w := by
      intro g u v huv w hw
      rw [RevGate.readBit_step, RevGate.readBit_step, huv w hw]
      congr 2
      exact hall g.controls u v fun c hc =>
        huv c (by rw [RevGate.wires_eq]; exact List.mem_cons_of_mem _ hc)
    have hlist : ∀ (gs : List RevGate) (u v : Fin W → Bool),
        (∀ w ∈ RevLayer.wires gs, readBit u w = readBit v w) →
        ∀ w ∈ RevLayer.wires gs,
          readBit (LayeredCircuit.exec [gs] u) w = readBit (LayeredCircuit.exec [gs] v) w := by
      intro gs
      induction gs with
      | nil => intro u v _ w hw; simp at hw
      | cons g gs ih =>
        intro u v huv w hw
        rw [LayeredCircuit.exec_singleton_cons, LayeredCircuit.exec_singleton_cons]
        have huv_g : ∀ w' ∈ g.wires, readBit u w' = readBit v w' := fun w' hw' =>
          huv w' (by rw [RevLayer.wires_cons]; exact List.mem_append_left _ hw')
        have hstep_eq : ∀ w' ∈ RevLayer.wires (g :: gs),
            readBit (g.step u) w' = readBit (g.step v) w' := by
          intro w' hw'
          by_cases hwg : w' ∈ g.wires
          · exact hgate g u v huv_g w' hwg
          · have hne : w' ≠ g.target := fun h =>
              hwg (by rw [RevGate.wires_eq, h]; exact List.mem_cons_self ..)
            rw [RevGate.readBit_step, RevGate.readBit_step]
            simp only [hne, false_and, decide_false, Bool.false_and, Bool.xor_false]
            exact huv w' hw'
        by_cases hgs : w ∈ RevLayer.wires gs
        · exact ih (g.step u) (g.step v) (fun w' hw' =>
            hstep_eq w' (by rw [RevLayer.wires_cons]; exact List.mem_append_right _ hw')) w hgs
        · rw [LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hgs),
            LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hgs)]
          exact hstep_eq w hw
    induction C with
    | nil => intro u v _ w hw; simp at hw
    | cons L' Cs ih =>
      intro u v huv w hw
      rw [LayeredCircuit.exec_cons L' Cs u, LayeredCircuit.exec_cons L' Cs v]
      have hL_eq : ∀ w' ∈ LayeredCircuit.wires (L' :: Cs),
          readBit (LayeredCircuit.exec [L'] u) w' = readBit (LayeredCircuit.exec [L'] v) w' := by
        intro w' hw'
        by_cases hwL : w' ∈ RevLayer.wires L'
        · exact hlist L' u v (fun z hz =>
            huv z (by rw [LayeredCircuit.wires_cons]; exact List.mem_append_left _ hz)) w' hwL
        · rw [LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hwL),
            LayeredCircuit.readBit_exec_of_notMem_wires (by simpa using hwL)]
          exact huv w' hw'
      by_cases hCs : w ∈ LayeredCircuit.wires Cs
      · exact ih _ _ (fun w' hw' =>
          hL_eq w' (by rw [LayeredCircuit.wires_cons]; exact List.mem_append_right _ hw')) w hCs
      · rw [LayeredCircuit.readBit_exec_of_notMem_wires hCs,
          LayeredCircuit.readBit_exec_of_notMem_wires hCs]
        exact hL_eq w hw
  have hfin_eq : LayeredCircuit.exec (draperPrefixCircuit q P0 Z anc) x =
      LayeredCircuit.exec pBwd x3 := by
    rw [h4, LayeredCircuit.exec_append, LayeredCircuit.exec_append, LayeredCircuit.exec_append]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hjq
    rw [hfin_eq]
    have hZmem : Z.getD j 0 ∈ Z := by rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
    have hnotA : Z.getD j 0 ∉ anc := fun hA =>
      hdisjZPA _ hZmem _ (List.mem_append_right _ hA) rfl
    rw [hpBwd_not_anc _ hnotA, hx3_Z j hj1 hjq]
  · intro a ha
    rw [hfin_eq]
    by_cases hw : a ∈ LayeredCircuit.wires pBwd
    · rw [hExec_agree pBwd x3 x1 hagree a hw, hpBwd_eq_rev x1, hpFwd_valid.exec_rev_exec]
      exact hinitA a ha
    · rw [LayeredCircuit.readBit_exec_of_notMem_wires hw]
      have hnotZ : a ∉ Z.tail := fun hm =>
        hdisjZPA a (List.mem_of_mem_tail hm) a (List.mem_append_right _ ha) rfl
      rw [hx3_out a hnotZ]
      have hwFwd : a ∉ LayeredCircuit.wires pFwd := by
        intro hmem
        apply hw
        rw [LayeredCircuit.mem_wires_iff] at hmem ⊢
        obtain ⟨L', hL', hwL⟩ := hmem
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hL'
        exact ⟨pRound q P0 anc (i + 1), List.mem_map.mpr ⟨i, List.mem_reverse.mpr hi, rfl⟩, hwL⟩
      rw [LayeredCircuit.readBit_exec_of_notMem_wires hwFwd]
      exact hinitA a ha
  · intro w hw
    have hnotZ : w ∉ Z.tail := fun h => hw (List.mem_append_left _ h)
    have hnotA : w ∉ anc := fun h => hw (List.mem_append_right _ h)
    rw [hfin_eq, hpBwd_not_anc w hnotA, hx3_out w hnotZ, hx1_out w hnotA]


end Papers.arxiv_2604_09847
