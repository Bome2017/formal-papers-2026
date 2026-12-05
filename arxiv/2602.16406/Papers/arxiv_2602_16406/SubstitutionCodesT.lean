module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_16406.Defs
public import Papers.arxiv_2602_16406.DeletionCodes
public import Papers.arxiv_2602_16406.SubstitutionCodes1
public import Papers.arxiv_2602_16406.VandermondeSchur

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $t$-$(1, \ldots, 1)$-Composite-Error Correcting Codes

Formalization of the first half of Section 6.3 ($t$-$(1,\ldots,1)$-CECCs) of *Bounds and
Constructions of Codes for Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`; systematic
encoder `Construction 6.2` and `Theorem 6.4` follow in `SubstitutionCodesTSys`):
1. **Single-substitution recovery in $q$-ary words (`Lemma 6.3`)**: computable decoder
   `qarySingleSubDecode` and uniqueness `qarySingleSub_unique` from `finSum mod q` and
   `finVT mod (2 * n * (q - 1))` for all `q ≥ 2`.
2. **Existential $t$-$(1, \ldots, 1)$-CECC (`Theorem 6.3`, repaired & errata)**: code
   `codeQT1CECC`, proof of `IsTChannelSubCECC (fun _ ↦ 1)` under repaired prime bound
   `max (k - 1) (2 * m * (q - 1)) < p`, true redundancy bound `≤ t * log_{Q_{q,k}}(p) + k *
   log_{Q_{q,k}}(q)`, and compiling counterexamples for both omitted hypotheses/bounds.

## Main declarations

* `qarySingleSubDecode`, `qarySingleSubDecode_eq`, `qarySingleSub_unique`: Lemma 6.3.
* `overlineVT`, `codeQT1CECC`, `isTChannelSubCECC_codeQT1CECC`, `exists_codeQT1CECC_redundancy_le`,
  `exists_codeQT1CECC_redundancy_le_of_eq`, `codeQT1CECC_not_subCECC_2_12_4_2_11`,
  `codeQT1CECC_redundancy_gt_paperBound_2_5_3_2_7`: Theorem 6.3 and Errata #2a–#2b.

## Source correspondence

* `main.tex`, Section 6.3 (`\label{sec_t1CECC}`, lines 1645–1670).

## Formalization notes

* In `arXiv:2602.16406v1` (Section 6.3, `Theorem 6.3`, lines 1665–1669):
  (a) the hypothesis `p > 2m(q - 1)` omits `p ≥ k` (at `q = 2, m = 4, k = 12, t = 2, p = 11`,
  `codeQT1CECC` fails `IsTChannelSubCECC (fun _ ↦ 1)`);
  (b) the pigeonhole redundancy over `(a₀, ..., a_{t-1}, b₁, ..., b_k) ∈ Z_p^t × Z_q^k` is at most
  `t * log_{Q_{q,k}}(p) + k * log_{Q_{q,k}}(q)`, not `t * log_{Q_{q,k}}(pq)` when `t < k` (at
  `q = 2, k = 5, m = 3, t = 2, p = 7`, every nonempty fiber has size `1` and redundancy `3 > 2 *
  log_6(14)`).
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset
open scoped Matrix

/-! ### 1. Single-substitution recovery in $q$-ary words (`Lemma 6.3`) -/

section Lemma63

/-- Computable single-substitution decoder for $q$-ary words (`q ≥ 2`) given `finSum mod q` and
`finVT mod (2 * n * (q - 1))`. -/
def qarySingleSubDecode (q n : ℕ) (a₁ : ZMod q) (a₂ : ZMod (2 * n * (q - 1)))
    (y : Fin n → Fin q) : Fin n → Fin q :=
  if hqn : 2 ≤ q ∧ 0 < n then
    have : NeZero q := ⟨by omega⟩
    have : NeZero (2 * n * (q - 1)) :=
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)⟩
    let Δ₁ : ZMod q := (finSum y : ZMod q) - a₁
    if h1 : Δ₁.val = 0 then y
    else
      let Δ₂ : ZMod (2 * n * (q - 1)) := (finVT y : ZMod (2 * n * (q - 1))) - a₂
      if hlt : Δ₂.val < n * (q - 1) then
        let δ : ℕ := Δ₁.val
        let qm := Δ₂.val / δ
        if hidx : 0 < δ ∧ 1 ≤ qm ∧ qm - 1 < n then
          let i : Fin n := ⟨qm - 1, hidx.2.2⟩
          if hle : δ ≤ (y i).val then
            Function.update y i ⟨(y i).val - δ, by have := (y i).isLt; omega⟩
          else y
        else y
      else if heq : Δ₂.val = n * (q - 1) then
        let i : Fin n := ⟨n - 1, by omega⟩
        let v : Fin q := if (y i).val = q - 1 then ⟨0, by omega⟩ else ⟨q - 1, by omega⟩
        Function.update y i v
      else
        let δNeg : ℕ := q - Δ₁.val
        let num : ℕ := 2 * n * (q - 1) - Δ₂.val
        let qm := num / δNeg
        if hidx : 0 < δNeg ∧ 1 ≤ qm ∧ qm - 1 < n then
          let i : Fin n := ⟨qm - 1, hidx.2.2⟩
          if hltq : (y i).val + δNeg < q then
            Function.update y i ⟨(y i).val + δNeg, hltq⟩
          else y
        else y
  else y

private lemma mul_eq_mul_top_iff {a b n m : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n)
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (heq : a * b = n * m) : a = n ∧ b = m := by
  constructor
  · by_contra hne
    have hlt : a < n := lt_of_le_of_ne han hne
    have : a * b < n * m := by nlinarith
    omega
  · by_contra hne
    have hlt : b < m := lt_of_le_of_ne hbm hne
    have : a * b < n * m := by nlinarith
    omega

/-- **Lemma 6.3** (`lem_qary1sub`, decoding): for `q ≥ 2`, `qarySingleSubDecode` recovers
`x : Fin n → Fin q` from any `y` within Hamming distance `≤ 1` given `finSum x mod q` and
`finVT x mod (2 * n * (q - 1))`. -/
theorem qarySingleSubDecode_eq {q n : ℕ} (hq : 2 ≤ q) {x y : Fin n → Fin q}
    (hy : hammingDist x y ≤ 1) :
    qarySingleSubDecode q n (finSum x : ZMod q) (finVT x : ZMod (2 * n * (q - 1))) y = x := by
  by_cases hn : 0 < n
  · have hqn : 2 ≤ q ∧ 0 < n := ⟨hq, hn⟩
    have : NeZero q := ⟨by omega⟩
    have : NeZero (2 * n * (q - 1)) :=
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with h0 | h1
    · have hyx : y = x := (hammingDist_eq_zero.mp h0).symm
      have hΔ1 : ((finSum y : ZMod q) - (finSum x : ZMod q)).val = 0 := by
        rw [hyx, sub_self, ZMod.val_zero]
      dsimp only [qarySingleSubDecode]
      rw [dite_eq_left hqn, dite_eq_left hΔ1, hyx]
    · rw [hammingDist] at h1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ x i ≠ y i := by
        rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hne0 : x i₀ ≠ y i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hother : ∀ i : Fin n, i ≠ i₀ → x i = y i := fun i hne ↦ by
        by_contra h
        have him : i ∈ Finset.univ.filter fun u : Fin n ↦ x u ≠ y u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hi₀, Finset.mem_singleton] at him
        exact hne him
      set δ_true : ℤ := ((y i₀).val : ℤ) - ((x i₀).val : ℤ)
      have hδ_ne : δ_true ≠ 0 := fun h ↦ hne0 (Fin.ext (by omega))
      have hδ_abs : δ_true.natAbs < q := by
        have := (y i₀).isLt; have := (x i₀).isLt; omega
      have hsum_diff : (finSum y : ℤ) - (finSum x : ℤ) = δ_true := by
        simp only [finSum_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i₀]
        · intro i _ hne; rw [hother i hne, sub_self]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hΔ1_eq : (finSum y : ZMod q) - (finSum x : ZMod q) = (δ_true : ZMod q) := by
        have hcz := congrArg (Int.cast : ℤ → ZMod q) hsum_diff
        simpa only [Int.cast_sub, Int.cast_natCast] using hcz
      have hΔ1_nz : ((finSum y : ZMod q) - (finSum x : ZMod q)).val ≠ 0 := by
        intro hz
        have hzero : (δ_true : ZMod q) = 0 := by
          rw [← hΔ1_eq]
          have := ZMod.natCast_zmod_val ((finSum y : ZMod q) - (finSum x : ZMod q))
          rw [hz, Nat.cast_zero] at this
          exact this.symm
        exact intCast_zmod_ne_zero hδ_ne hδ_abs hzero
      have hvt_diff : (finVT y : ℤ) - (finVT x : ℤ) = (i₀.val + 1 : ℤ) * δ_true := by
        simp only [finVT_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i₀]
        · dsimp only [δ_true]; ring
        · intro i _ hne; rw [hother i hne]; ring
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hΔ2_eq : (finVT y : ZMod (2 * n * (q - 1))) - (finVT x : ZMod (2 * n * (q - 1))) =
          (((i₀.val + 1 : ℤ) * δ_true : ℤ) : ZMod (2 * n * (q - 1))) := by
        have hcz := congrArg (Int.cast : ℤ → ZMod (2 * n * (q - 1))) hvt_diff
        simpa only [Int.cast_sub, Int.cast_natCast] using hcz
      dsimp only [qarySingleSubDecode]
      rw [dite_eq_left hqn, dite_eq_right hΔ1_nz]
      rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
      · set dNat : ℕ := (-δ_true).toNat
        have hd_pos : 0 < dNat := by omega
        have hd_le : dNat ≤ q - 1 := by
          have := (y i₀).isLt; have := (x i₀).isLt; omega
        have hΔ1_cast : (δ_true : ZMod q) = ((q - dNat : ℕ) : ZMod q) := by
          rw [show ((q - dNat : ℕ) : ZMod q) = (((q - dNat : ℕ) : ℤ) : ZMod q) from by
              push_cast; rfl,
            ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          refine ⟨1, ?_⟩
          have : ((q - dNat : ℕ) : ℤ) = (q : ℤ) - dNat := by omega
          omega
        have hΔ1_val : ((finSum y : ZMod q) - (finSum x : ZMod q)).val = q - dNat := by
          rw [hΔ1_eq, hΔ1_cast, ZMod.val_natCast_of_lt (by omega)]
        have hδNeg_eq : q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val = dNat := by
          rw [hΔ1_val]; omega
        have hmul_pos : 0 < (i₀.val + 1) * dNat := Nat.mul_pos (Nat.succ_pos _) hd_pos
        have hmul_le : (i₀.val + 1) * dNat ≤ n * (q - 1) :=
          Nat.mul_le_mul i₀.isLt hd_le
        have hmul_le2 : (i₀.val + 1) * dNat ≤ 2 * n * (q - 1) :=
          hmul_le.trans (by nlinarith)
        have hΔ2_cast : (((i₀.val + 1 : ℤ) * δ_true : ℤ) : ZMod (2 * n * (q - 1))) =
            ((2 * n * (q - 1) - (i₀.val + 1) * dNat : ℕ) : ZMod (2 * n * (q - 1))) := by
          rw [show ((2 * n * (q - 1) - (i₀.val + 1) * dNat : ℕ) : ZMod (2 * n * (q - 1))) =
              (((2 * n * (q - 1) - (i₀.val + 1) * dNat : ℕ) : ℤ) : ZMod (2 * n * (q - 1)))
            from by push_cast; rfl, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          refine ⟨1, ?_⟩
          rw [Nat.cast_sub hmul_le2]
          have hd_z : (dNat : ℤ) = -δ_true := by omega
          push_cast
          rw [hd_z]
          ring
        have hΔ2_lt : 2 * n * (q - 1) - (i₀.val + 1) * dNat < 2 * n * (q - 1) :=
          Nat.sub_lt (by nlinarith) hmul_pos
        have hΔ2_val : ((finVT y : ZMod (2 * n * (q - 1))) -
            (finVT x : ZMod (2 * n * (q - 1)))).val = 2 * n * (q - 1) - (i₀.val + 1) * dNat := by
          rw [hΔ2_eq, hΔ2_cast, ZMod.val_natCast_of_lt hΔ2_lt]
        have h2M : 2 * n * (q - 1) = n * (q - 1) + n * (q - 1) := by ring
        have hnot_lt : ¬ ((finVT y : ZMod (2 * n * (q - 1))) -
            (finVT x : ZMod (2 * n * (q - 1)))).val < n * (q - 1) := by
          rw [hΔ2_val, h2M]; omega
        rw [dite_eq_right hnot_lt]
        by_cases heq : ((finVT y : ZMod (2 * n * (q - 1))) -
            (finVT x : ZMod (2 * n * (q - 1)))).val = n * (q - 1)
        · rw [dite_eq_left heq]
          have hmul_eq : (i₀.val + 1) * dNat = n * (q - 1) := by
            rw [hΔ2_val, h2M] at heq; omega
          obtain ⟨hi_eq, hd_eq⟩ := mul_eq_mul_top_iff (Nat.succ_pos _) i₀.isLt hd_pos hd_le hmul_eq
          have hi₀_eq : (⟨n - 1, by omega⟩ : Fin n) = i₀ := Fin.ext (by dsimp; omega)
          have hy_zero : (y i₀).val = 0 := by have := (x i₀).isLt; omega
          have hx_top : (x i₀).val = q - 1 := by omega
          have hy_ne : (y i₀).val ≠ q - 1 := by rw [hy_zero]; omega
          ext i
          rw [Function.update_apply, hi₀_eq]
          by_cases hi : i = i₀
          · rw [ite_eq_left hi, ite_eq_right hy_ne, hi]; exact hx_top.symm
          · rw [ite_eq_right hi, ← hother i hi]
        · rw [dite_eq_right heq]
          have hnum : 2 * n * (q - 1) - ((finVT y : ZMod (2 * n * (q - 1))) -
              (finVT x : ZMod (2 * n * (q - 1)))).val = (i₀.val + 1) * dNat := by
            rw [hΔ2_val]; exact Nat.sub_sub_self hmul_le2
          have hqm : (2 * n * (q - 1) - ((finVT y : ZMod (2 * n * (q - 1))) -
              (finVT x : ZMod (2 * n * (q - 1)))).val) /
              (q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val) = i₀.val + 1 := by
            rw [hnum, hδNeg_eq, Nat.mul_div_cancel _ hd_pos]
          have hidx : 0 < q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val ∧
              1 ≤ (2 * n * (q - 1) - ((finVT y : ZMod (2 * n * (q - 1))) -
                (finVT x : ZMod (2 * n * (q - 1)))).val) /
                (q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val) ∧
              (2 * n * (q - 1) - ((finVT y : ZMod (2 * n * (q - 1))) -
                (finVT x : ZMod (2 * n * (q - 1)))).val) /
                (q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val) - 1 < n := by
            rw [hqm, hδNeg_eq]
            exact ⟨hd_pos, Nat.succ_pos _, by have := i₀.isLt; omega⟩
          have hi_eq : (⟨(2 * n * (q - 1) - ((finVT y : ZMod (2 * n * (q - 1))) -
              (finVT x : ZMod (2 * n * (q - 1)))).val) /
              (q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val) - 1, hidx.2.2⟩ : Fin n) =
              i₀ := Fin.ext (by dsimp; rw [hqm]; simp)
          have hltq : (y i₀).val + dNat < q := by have := (x i₀).isLt; omega
          have hltq' : (y ⟨(2 * n * (q - 1) - ((finVT y : ZMod (2 * n * (q - 1))) -
              (finVT x : ZMod (2 * n * (q - 1)))).val) /
              (q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val) - 1, hidx.2.2⟩).val +
              (q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val) < q := by
            rw [hi_eq, hδNeg_eq]; exact hltq
          rw [dite_eq_left hidx, dite_eq_left hltq']
          ext i
          rw [Function.update_apply]
          split_ifs with hi
          · have h_lhs : (y ⟨(2 * n * (q - 1) - ((finVT y : ZMod (2 * n * (q - 1))) -
                (finVT x : ZMod (2 * n * (q - 1)))).val) /
                (q - ((finSum y : ZMod q) - (finSum x : ZMod q)).val) - 1, hidx.2.2⟩).val =
                (y i₀).val := congrArg (fun idx ↦ (y idx).val) hi_eq
            have hii0 : i = i₀ := hi.trans hi_eq
            dsimp only
            rw [hii0, h_lhs, hδNeg_eq]
            omega
          · rw [← hother i (by rw [← hi_eq]; exact hi)]
      · set dNat : ℕ := δ_true.toNat
        have hd_pos : 0 < dNat := by omega
        have hd_le : dNat ≤ q - 1 := by
          have := (y i₀).isLt; have := (x i₀).isLt; omega
        have hΔ1_cast : (δ_true : ZMod q) = (dNat : ZMod q) := by
          have : δ_true = (dNat : ℤ) := by omega
          rw [this, Int.cast_natCast]
        have hΔ1_val : ((finSum y : ZMod q) - (finSum x : ZMod q)).val = dNat := by
          rw [hΔ1_eq, hΔ1_cast, ZMod.val_natCast_of_lt (by omega)]
        have hmul_pos : 0 < (i₀.val + 1) * dNat := Nat.mul_pos (Nat.succ_pos _) hd_pos
        have hmul_le : (i₀.val + 1) * dNat ≤ n * (q - 1) :=
          Nat.mul_le_mul i₀.isLt hd_le
        have hΔ2_cast : (((i₀.val + 1 : ℤ) * δ_true : ℤ) : ZMod (2 * n * (q - 1))) =
            (((i₀.val + 1) * dNat : ℕ) : ZMod (2 * n * (q - 1))) := by
          have : δ_true = (dNat : ℤ) := by omega
          rw [this]
          push_cast
          rfl
        have hΔ2_lt : (i₀.val + 1) * dNat < 2 * n * (q - 1) := by
          have hpos_M : 0 < n * (q - 1) := Nat.mul_pos hn (by omega)
          nlinarith
        have hΔ2_val : ((finVT y : ZMod (2 * n * (q - 1))) -
            (finVT x : ZMod (2 * n * (q - 1)))).val = (i₀.val + 1) * dNat := by
          rw [hΔ2_eq, hΔ2_cast, ZMod.val_natCast_of_lt hΔ2_lt]
        by_cases hlt : ((finVT y : ZMod (2 * n * (q - 1))) -
            (finVT x : ZMod (2 * n * (q - 1)))).val < n * (q - 1)
        · rw [dite_eq_left hlt]
          have hqm : ((finVT y : ZMod (2 * n * (q - 1))) -
              (finVT x : ZMod (2 * n * (q - 1)))).val /
              ((finSum y : ZMod q) - (finSum x : ZMod q)).val = i₀.val + 1 := by
            rw [hΔ2_val, hΔ1_val, Nat.mul_div_cancel _ hd_pos]
          have hidx : 0 < ((finSum y : ZMod q) - (finSum x : ZMod q)).val ∧
              1 ≤ ((finVT y : ZMod (2 * n * (q - 1))) -
                (finVT x : ZMod (2 * n * (q - 1)))).val /
                ((finSum y : ZMod q) - (finSum x : ZMod q)).val ∧
              ((finVT y : ZMod (2 * n * (q - 1))) -
                (finVT x : ZMod (2 * n * (q - 1)))).val /
                ((finSum y : ZMod q) - (finSum x : ZMod q)).val - 1 < n := by
            rw [hqm, hΔ1_val]
            exact ⟨hd_pos, Nat.succ_pos _, by have := i₀.isLt; omega⟩
          have hi_eq : (⟨((finVT y : ZMod (2 * n * (q - 1))) -
              (finVT x : ZMod (2 * n * (q - 1)))).val /
              ((finSum y : ZMod q) - (finSum x : ZMod q)).val - 1, hidx.2.2⟩ : Fin n) = i₀ :=
            Fin.ext (by dsimp; rw [hqm]; simp)
          have hle_y : dNat ≤ (y i₀).val := by omega
          have hle_y' : ((finSum y : ZMod q) - (finSum x : ZMod q)).val ≤
              (y ⟨((finVT y : ZMod (2 * n * (q - 1))) -
                (finVT x : ZMod (2 * n * (q - 1)))).val /
                ((finSum y : ZMod q) - (finSum x : ZMod q)).val - 1, hidx.2.2⟩).val := by
            rw [hi_eq, hΔ1_val]; exact hle_y
          rw [dite_eq_left hidx, dite_eq_left hle_y']
          ext i
          rw [Function.update_apply]
          split_ifs with hi
          · have h_lhs : (y ⟨((finVT y : ZMod (2 * n * (q - 1))) -
                (finVT x : ZMod (2 * n * (q - 1)))).val /
                ((finSum y : ZMod q) - (finSum x : ZMod q)).val - 1, hidx.2.2⟩).val =
                (y i₀).val := congrArg (fun idx ↦ (y idx).val) hi_eq
            have hii0 : i = i₀ := hi.trans hi_eq
            dsimp only
            rw [hii0, h_lhs, hΔ1_val]
            omega
          · rw [← hother i (by rw [← hi_eq]; exact hi)]
        · rw [dite_eq_right hlt]
          have heq : ((finVT y : ZMod (2 * n * (q - 1))) -
              (finVT x : ZMod (2 * n * (q - 1)))).val = n * (q - 1) := by
            rw [hΔ2_val] at hlt ⊢; exact le_antisymm hmul_le (not_lt.mp hlt)
          rw [dite_eq_left heq]
          have hmul_eq : (i₀.val + 1) * dNat = n * (q - 1) := hΔ2_val ▸ heq
          obtain ⟨hi_eq, hd_eq⟩ := mul_eq_mul_top_iff (Nat.succ_pos _) i₀.isLt hd_pos hd_le hmul_eq
          have hi₀_eq : (⟨n - 1, by omega⟩ : Fin n) = i₀ := Fin.ext (by dsimp; omega)
          have hy_top : (y i₀).val = q - 1 := by have := (y i₀).isLt; omega
          have hx_zero : (x i₀).val = 0 := by omega
          ext i
          rw [Function.update_apply, hi₀_eq]
          by_cases hi : i = i₀
          · rw [ite_eq_left hi, ite_eq_left hy_top, hi]; exact hx_zero.symm
          · rw [ite_eq_right hi, ← hother i hi]
  · have hnot : ¬ (2 ≤ q ∧ 0 < n) := fun h ↦ hn h.2
    dsimp only [qarySingleSubDecode]
    rw [dite_eq_right hnot]
    ext i
    exact Fin.elim0 ((Nat.eq_zero_of_not_pos hn) ▸ i)

/-- **Lemma 6.3** (`lem_qary1sub`, uniqueness): two $q$-ary words (`q ≥ 2`) sharing `finSum mod q`,
`finVT mod (2 * n * (q - 1))`, and a `1`-substitution descendant must coincide. -/
theorem qarySingleSub_unique {q n : ℕ} (hq : 2 ≤ q) {x₁ x₂ y : Fin n → Fin q}
    (hsum : (finSum x₁ : ZMod q) = (finSum x₂ : ZMod q))
    (hvt : (finVT x₁ : ZMod (2 * n * (q - 1))) = (finVT x₂ : ZMod (2 * n * (q - 1))))
    (hy₁ : hammingDist x₁ y ≤ 1) (hy₂ : hammingDist x₂ y ≤ 1) : x₁ = x₂ := by
  have d₁ := qarySingleSubDecode_eq hq hy₁
  have d₂ := qarySingleSubDecode_eq hq hy₂
  rw [hsum, hvt] at d₁
  exact d₁.symm.trans d₂

end Lemma63

/-! ### 2. Existential $t$-$(1, \ldots, 1)$-CECC (`Theorem 6.3`) & errata -/

section Theorem63

/-- Truncated VT residue $\overline{\mathrm{vt}(\mathbf{x})} = \mathrm{vt}(\mathbf{x}) \bmod
2m(q - 1) \in [0, 2m(q - 1))$. -/
def overlineVT (q m : ℕ) (x : Fin m → Fin q) : ℕ :=
  (finVT x : ZMod (2 * m * (q - 1))).val

theorem overlineVT_def (q m : ℕ) (x : Fin m → Fin q) :
    overlineVT q m x = (finVT x : ZMod (2 * m * (q - 1))).val :=
  rfl

theorem overlineVT_lt {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (x : Fin m → Fin q) :
    overlineVT q m x < 2 * m * (q - 1) := by
  have : NeZero (2 * m * (q - 1)) :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)⟩
  exact ZMod.val_lt _

/-- Syndrome-defined $q$-ary $k$-resolution $t$-$(1, \ldots, 1)$-CECC (`Theorem 6.3`). -/
def codeQT1CECC (q k m t p : ℕ) (a : Fin t → ZMod p) (b : Fin k → ZMod q) :
    Finset (OrderedSeq q k m) :=
  Finset.univ.filter fun c ↦
    (∀ j : Fin t,
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (overlineVT q m (seqRow c i) : ZMod p) =
        a j) ∧
    (∀ i : Fin k, (finSum (seqRow c i) : ZMod q) = b i)

@[simp]
theorem mem_codeQT1CECC_iff {q k m t p : ℕ} {a : Fin t → ZMod p} {b : Fin k → ZMod q}
    {c : OrderedSeq q k m} :
    c ∈ codeQT1CECC q k m t p a b ↔
      (∀ j : Fin t,
        ∑ i : Fin k,
          ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (overlineVT q m (seqRow c i) : ZMod p) = a j) ∧
      (∀ i : Fin k, (finSum (seqRow c i) : ZMod q) = b i) := by
  simp only [codeQT1CECC, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Theorem 6.3** (repaired error correction): for `q ≥ 2`, `m ≥ 1`, and prime
`p > max (k - 1) (2 * m * (q - 1))`, `codeQT1CECC q k m t p a b` is a $t$-$(1, \ldots, 1)$-CECC. -/
theorem isTChannelSubCECC_codeQT1CECC {q k m t p : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hp : p.Prime) (hpm : max (k - 1) (2 * m * (q - 1)) < p)
    (a : Fin t → ZMod p) (b : Fin k → ZMod q) :
    IsTChannelSubCECC (fun _ : Fin t ↦ 1) (codeQT1CECC q k m t p a b) := by
  classical
  have hpk : k ≤ p := by omega
  have hpm_lt : 2 * m * (q - 1) < p := lt_of_le_of_lt (le_max_right _ _) hpm
  rw [isTChannelSubCECC_ones_iff]
  intro c₁ hc₁ c₂ hc₂ y ⟨hcard₁, hd₁⟩ ⟨_, hd₂⟩
  obtain ⟨ha₁, hb₁⟩ := mem_codeQT1CECC_iff.mp hc₁
  obtain ⟨ha₂, hb₂⟩ := mem_codeQT1CECC_iff.mp hc₂
  let S₁ := Finset.univ.filter fun i : Fin k ↦ seqRow c₁ i ≠ y i
  have h_out : ∀ i ∉ S₁, seqRow c₁ i = seqRow c₂ i := fun i hi ↦ by
    have hy_eq : y i = seqRow c₁ i := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne h.symm⟩)
    have hsum_eq :
        have : NeZero q := ⟨by omega⟩
        (finSum (seqRow c₂ i) : ZMod q) = (finSum (y i) : ZMod q) := by
      rw [hy_eq, hb₁ i, hb₂ i]
    have hne1 := hammingDist_ne_one_of_finSum_zmod_eq (by omega) hsum_eq
    have hd0 : hammingDist (seqRow c₂ i) (y i) = 0 := by have := hd₂ i; omega
    exact hy_eq ▸ (hammingDist_eq_zero.mp hd0).symm
  have hovt_mod : ∀ i : Fin k,
      (overlineVT q m (seqRow c₁ i) : ZMod p) = (overlineVT q m (seqRow c₂ i) : ZMod p) :=
    vandermonde_eq_of_first_powers hp hpk hcard₁
      (fun i hi ↦ by rw [h_out i hi])
      (fun j ↦ (ha₁ j).trans (ha₂ j).symm)
  refine OrderedSeq.ext_rows fun i ↦ ?_
  have hovt_nat : overlineVT q m (seqRow c₁ i) = overlineVT q m (seqRow c₂ i) := by
    have h1 := lt_trans (overlineVT_lt hq hm (seqRow c₁ i)) hpm_lt
    have h2 := lt_trans (overlineVT_lt hq hm (seqRow c₂ i)) hpm_lt
    have hv := congrArg ZMod.val (hovt_mod i)
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hvt_eq : (finVT (seqRow c₁ i) : ZMod (2 * m * (q - 1))) =
      (finVT (seqRow c₂ i) : ZMod (2 * m * (q - 1))) := by
    have : NeZero (2 * m * (q - 1)) :=
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)⟩
    rw [← ZMod.natCast_zmod_val (finVT (seqRow c₁ i) : ZMod (2 * m * (q - 1))),
      ← ZMod.natCast_zmod_val (finVT (seqRow c₂ i) : ZMod (2 * m * (q - 1)))]
    exact congrArg (Nat.cast : ℕ → ZMod (2 * m * (q - 1))) hovt_nat
  exact qarySingleSub_unique hq ((hb₁ i).trans (hb₂ i).symm) hvt_eq (hd₁ i) (hd₂ i)

/-- **Theorem 6.3** (repaired redundancy bound): there exist `(a, b)` such that `codeQT1CECC` is a
nonempty $t$-$(1, \ldots, 1)$-CECC with redundancy at most
`t * log_{Q_{q,k}}(p) + k * log_{Q_{q,k}}(q)`. -/
theorem exists_codeQT1CECC_redundancy_le {q k m t p : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hp : p.Prime) (hpm : max (k - 1) (2 * m * (q - 1)) < p) :
    ∃ (a : Fin t → Fin p) (b : Fin k → Fin q),
      IsTChannelSubCECC (fun _ : Fin t ↦ 1)
        (codeQT1CECC q k m t p (fun j ↦ (a j).val) (fun i ↦ (b i).val)) ∧
      0 < (codeQT1CECC q k m t p (fun j ↦ (a j).val) (fun i ↦ (b i).val)).card ∧
      codeRedundancy q k m (codeQT1CECC q k m t p (fun j ↦ (a j).val) (fun i ↦ (b i).val)) ≤
        (t : ℝ) * Real.logb (alphabetSize q k : ℝ) (p : ℝ) +
          (k : ℝ) * Real.logb (alphabetSize q k : ℝ) (q : ℝ) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have : NeZero q := ⟨by omega⟩
  let f : OrderedSeq q k m → (Fin t → ZMod p) × (Fin k → ZMod q) := fun c ↦
    (fun j ↦ ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val *
        (overlineVT q m (seqRow c i) : ZMod p),
      fun i ↦ (finSum (seqRow c i) : ZMod q))
  obtain ⟨⟨aZ, bZ⟩, hpos, hred⟩ := exists_codeRedundancy_le_of_partition hq hk f
  let a : Fin t → Fin p := fun j ↦ ⟨(aZ j).val, ZMod.val_lt (aZ j)⟩
  let b : Fin k → Fin q := fun i ↦ ⟨(bZ i).val, ZMod.val_lt (bZ i)⟩
  have ha_eq : (fun j : Fin t ↦ ((a j).val : ZMod p)) = aZ := funext fun j ↦ by simp [a]
  have hb_eq : (fun i : Fin k ↦ ((b i).val : ZMod q)) = bZ := funext fun i ↦ by simp [b]
  have hCeq : codeQT1CECC q k m t p (fun j ↦ (a j).val) (fun i ↦ (b i).val) =
      Finset.univ.filter fun c : OrderedSeq q k m ↦ f c = (aZ, bZ) := by
    ext c
    simp [mem_codeQT1CECC_iff, f, Prod.ext_iff, funext_iff, ← ha_eq, ← hb_eq]
  refine ⟨a, b, isTChannelSubCECC_codeQT1CECC hq hm hp hpm _ _, ?_, ?_⟩
  · rwa [hCeq]
  · rw [hCeq]
    have hcard : Fintype.card ((Fin t → ZMod p) × (Fin k → ZMod q)) = p ^ t * q ^ k := by
      simp [ZMod.card]
    rw [hcard] at hred
    push_cast at hred
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hlog : Real.logb (alphabetSize q k : ℝ) ((p : ℝ) ^ t * (q : ℝ) ^ k) =
        (t : ℝ) * Real.logb (alphabetSize q k : ℝ) (p : ℝ) +
          (k : ℝ) * Real.logb (alphabetSize q k : ℝ) (q : ℝ) := by
      rw [Real.logb_mul (pow_pos hp_pos _).ne' (pow_pos hq_pos _).ne',
        Real.logb_pow, Real.logb_pow]
    linarith [hred, hlog]

/-- When `t = k`, the repaired redundancy bound coincides with `t * log_{Q_{q,k}}(pq)`. -/
theorem exists_codeQT1CECC_redundancy_le_of_eq {q k m p : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hp : p.Prime) (hpm : max (k - 1) (2 * m * (q - 1)) < p) :
    ∃ (a : Fin k → Fin p) (b : Fin k → Fin q),
      IsTChannelSubCECC (fun _ : Fin k ↦ 1)
        (codeQT1CECC q k m k p (fun j ↦ (a j).val) (fun i ↦ (b i).val)) ∧
      0 < (codeQT1CECC q k m k p (fun j ↦ (a j).val) (fun i ↦ (b i).val)).card ∧
      codeRedundancy q k m (codeQT1CECC q k m k p (fun j ↦ (a j).val) (fun i ↦ (b i).val)) ≤
        (k : ℝ) * Real.logb (alphabetSize q k : ℝ) ((p * q : ℕ) : ℝ) := by
  obtain ⟨a, b, hcecc, hpos, hred⟩ :=
    exists_codeQT1CECC_redundancy_le (t := k) hq hk hm hp hpm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlog : Real.logb (alphabetSize q k : ℝ) ((p * q : ℕ) : ℝ) =
      Real.logb (alphabetSize q k : ℝ) (p : ℝ) + Real.logb (alphabetSize q k : ℝ) (q : ℝ) := by
    push_cast; exact Real.logb_mul hp_pos.ne' hq_pos.ne'
  refine ⟨a, b, hcecc, hpos, ?_⟩
  rw [hlog]
  linarith

private lemma ovt_2_4_vals :
    overlineVT 2 4 ![0, 0, 0, 0] = 0 ∧ overlineVT 2 4 ![1, 1, 0, 1] = 7 ∧
    overlineVT 2 4 ![0, 1, 0, 1] = 6 ∧ overlineVT 2 4 ![0, 1, 1, 1] = 1 := by
  decide

private lemma sum_2_4_vals :
    (finSum (![0, 0, 0, 0] : Fin 4 → Fin 2) : ZMod 2) = 0 ∧
    (finSum (![1, 1, 0, 1] : Fin 4 → Fin 2) : ZMod 2) = 1 ∧
    (finSum (![0, 1, 0, 1] : Fin 4 → Fin 2) : ZMod 2) = 0 ∧
    (finSum (![0, 1, 1, 1] : Fin 4 → Fin 2) : ZMod 2) = 1 := by
  decide

private lemma sum_zmod11_2_12_check :
    (∑ i : Fin 12, ((i.val + 1 : ℕ) : ZMod 11) ^ 0 *
      ((if i.val = 0 then 0 else if i.val = 11 then 7 else 6 : ℕ) : ZMod 11)) = 1 ∧
    (∑ i : Fin 12, ((i.val + 1 : ℕ) : ZMod 11) ^ 1 *
      ((if i.val = 0 then 0 else if i.val = 11 then 7 else 6 : ℕ) : ZMod 11)) = 1 ∧
    (∑ i : Fin 12, ((i.val + 1 : ℕ) : ZMod 11) ^ 0 *
      ((if i.val = 11 then 1 else 6 : ℕ) : ZMod 11)) = 1 ∧
    (∑ i : Fin 12, ((i.val + 1 : ℕ) : ZMod 11) ^ 1 *
      ((if i.val = 11 then 1 else 6 : ℕ) : ZMod 11)) = 1 := by
  decide

private lemma hd_2_4_vals :
    hammingDist ![0, 0, 0, 0] ![0, 1, 0, 0] ≤ 1 ∧
    hammingDist ![1, 1, 0, 1] ![0, 1, 0, 1] ≤ 1 ∧
    hammingDist ![0, 1, 1, 1] ![0, 1, 0, 1] ≤ 1 ∧
    hammingDist ![0, 1, 0, 1] ![0, 1, 0, 0] ≤ 1 := by
  decide

private def col0_2_12 : OrderedLetter 2 12 where
  vec := fun i ↦ if i.val = 11 then 1 else 0
  mono := fun _ _ _ ↦ by
    dsimp; split_ifs with h1 h2 h2 <;> [exact le_rfl; omega; exact Fin.zero_le _; exact le_rfl]

private def col1_2_12 : OrderedLetter 2 12 where
  vec := fun i ↦ if i.val = 0 then 0 else 1
  mono := fun _ _ _ ↦ by
    dsimp; split_ifs with h1 h2 h2 <;> [exact le_rfl; exact Fin.zero_le _; omega; exact le_rfl]

private def c1_2_12 : OrderedSeq 2 12 4 :=
  ![col0_2_12, col1_2_12, zeroLetter 2 12 (by decide), col1_2_12]

private def c2_2_12 : OrderedSeq 2 12 4 :=
  ![zeroLetter 2 12 (by decide), constLetter 2 12 1, col0_2_12, constLetter 2 12 1]

private def y_2_12 (i : Fin 12) : Fin 4 → Fin 2 :=
  if i.val = 0 then ![0, 1, 0, 0] else ![0, 1, 0, 1]

private lemma seqRow_c1_2_12 (i : Fin 12) :
    seqRow c1_2_12 i =
      if i.val = 0 then ![0, 0, 0, 0]
      else if i.val = 11 then ![1, 1, 0, 1] else ![0, 1, 0, 1] := by
  revert i; decide

private lemma seqRow_c2_2_12 (i : Fin 12) :
    seqRow c2_2_12 i = if i.val = 11 then ![0, 1, 1, 1] else ![0, 1, 0, 1] := by
  revert i; decide

private def a_2_12 : Fin 2 → ZMod 11 := ![1, 1]

private def b_2_12 (i : Fin 12) : ZMod 2 := if i.val = 11 then 1 else 0

private lemma not_isTChannelSubCECC_codeQT1CECC_of_witness {q k m t p : ℕ}
    {a : Fin t → ZMod p} {b : Fin k → ZMod q} {c₁ c₂ : OrderedSeq q k m}
    (ha₁ : ∀ j : Fin t,
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (overlineVT q m (seqRow c₁ i) : ZMod p) =
        a j)
    (hb₁ : ∀ i : Fin k, (finSum (seqRow c₁ i) : ZMod q) = b i)
    (ha₂ : ∀ j : Fin t,
      ∑ i : Fin k, ((i.val + 1 : ℕ) : ZMod p) ^ j.val * (overlineVT q m (seqRow c₂ i) : ZMod p) =
        a j)
    (hb₂ : ∀ i : Fin k, (finSum (seqRow c₂ i) : ZMod q) = b i)
    (hne : c₁ ≠ c₂) (y : Fin k → Fin m → Fin q)
    (hy₁ : (Finset.univ.filter fun i : Fin k ↦ seqRow c₁ i ≠ y i).card ≤ t ∧
      ∀ i : Fin k, hammingDist (seqRow c₁ i) (y i) ≤ 1)
    (hy₂ : (Finset.univ.filter fun i : Fin k ↦ seqRow c₂ i ≠ y i).card ≤ t ∧
      ∀ i : Fin k, hammingDist (seqRow c₂ i) (y i) ≤ 1) :
    ¬ IsTChannelSubCECC (fun _ : Fin t ↦ 1) (codeQT1CECC q k m t p a b) := by
  rw [isTChannelSubCECC_ones_iff]
  intro h
  exact hne (h c₁ (mem_codeQT1CECC_iff.mpr ⟨ha₁, hb₁⟩) c₂ (mem_codeQT1CECC_iff.mpr ⟨ha₂, hb₂⟩)
    y hy₁ hy₂)

/-- **Erratum #2a counterexample** (`arXiv:2602.16406v1`, Sec. 6.3, `Theorem 6.3`, line 1665):
for `q = 2, k = 12, m = 4, t = 2, p = 11`, the paper's condition `p > 2m(q - 1) = 8` holds, yet
`p < k` allows distinct codewords in `codeQT1CECC` to share a `2`-channel `1`-substitution
output, violating `IsTChannelSubCECC (fun _ ↦ 1)`. -/
theorem codeQT1CECC_not_subCECC_2_12_4_2_11 :
    (2 ≤ 2 ∧ 2 ≤ 2 ∧ 2 ≤ 12 ∧ 1 ≤ 4 ∧ Nat.Prime 11 ∧ 2 * 4 * (2 - 1) < 11 ∧ 11 < 12) ∧
    ∃ (a : Fin 2 → ZMod 11) (b : Fin 12 → ZMod 2),
      ¬ IsTChannelSubCECC (fun _ : Fin 2 ↦ 1) (codeQT1CECC 2 12 4 2 11 a b) := by
  refine ⟨by decide, a_2_12, b_2_12, ?_⟩
  apply not_isTChannelSubCECC_codeQT1CECC_of_witness (c₁ := c1_2_12) (c₂ := c2_2_12) (y := y_2_12)
  · intro j
    have hvt1 : ∀ i : Fin 12, overlineVT 2 4 (seqRow c1_2_12 i) =
        if i.val = 0 then 0 else if i.val = 11 then 7 else 6 := fun i ↦ by
      rw [seqRow_c1_2_12 i]; by_cases h0 : i.val = 0 <;> by_cases h11 : i.val = 11 <;>
        simp [h0, h11, ovt_2_4_vals]
    simp_rw [hvt1]; fin_cases j
    · exact sum_zmod11_2_12_check.1
    · exact sum_zmod11_2_12_check.2.1
  · intro i
    dsimp only [b_2_12]
    rw [seqRow_c1_2_12 i]; by_cases h0 : i.val = 0 <;> by_cases h11 : i.val = 11 <;>
      simp [h0, h11, sum_2_4_vals]
  · intro j
    have hvt2 : ∀ i : Fin 12, overlineVT 2 4 (seqRow c2_2_12 i) =
        if i.val = 11 then 1 else 6 := fun i ↦ by
      rw [seqRow_c2_2_12 i]; by_cases h11 : i.val = 11 <;> simp [h11, ovt_2_4_vals]
    simp_rw [hvt2]; fin_cases j
    · exact sum_zmod11_2_12_check.2.2.1
    · exact sum_zmod11_2_12_check.2.2.2
  · intro i
    dsimp only [b_2_12]
    rw [seqRow_c2_2_12 i]; by_cases h11 : i.val = 11 <;> simp [h11, sum_2_4_vals]
  · intro h
    have h0 := congrArg (fun c : OrderedSeq 2 12 4 ↦ ((c 0).vec ⟨11, by omega⟩).val) h
    simp [c1_2_12, c2_2_12, col0_2_12] at h0
  · have hsub : Finset.univ.filter (fun i : Fin 12 ↦ seqRow c1_2_12 i ≠ y_2_12 i) ⊆
        ({⟨0, by omega⟩, ⟨11, by omega⟩} : Finset (Fin 12)) := fun i hi ↦ by
      have hne_i := (Finset.mem_filter.mp hi).2
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : i.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      have h11 : i.val ≠ 11 := fun h ↦ hnot.2 (Fin.ext h)
      apply hne_i; dsimp only [y_2_12]
      rw [seqRow_c1_2_12 i, ite_eq_right h0, ite_eq_right h11, ite_eq_right h0]
    refine ⟨(Finset.card_le_card hsub).trans Finset.card_le_two, fun i ↦ ?_⟩
    rw [seqRow_c1_2_12 i]; dsimp only [y_2_12]
    by_cases h0 : i.val = 0 <;> by_cases h11 : i.val = 11
    · omega
    · simp only [h0, ↓reduceIte]; exact hd_2_4_vals.1
    · simp only [h11, ↓reduceIte]; exact hd_2_4_vals.2.1
    · simp [h0, h11, hammingDist_self]
  · have hsub : Finset.univ.filter (fun i : Fin 12 ↦ seqRow c2_2_12 i ≠ y_2_12 i) ⊆
        ({⟨0, by omega⟩, ⟨11, by omega⟩} : Finset (Fin 12)) := fun i hi ↦ by
      have hne_i := (Finset.mem_filter.mp hi).2
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : i.val ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
      have h11 : i.val ≠ 11 := fun h ↦ hnot.2 (Fin.ext h)
      apply hne_i; dsimp only [y_2_12]; rw [seqRow_c2_2_12 i, ite_eq_right h11, ite_eq_right h0]
    refine ⟨(Finset.card_le_card hsub).trans Finset.card_le_two, fun i ↦ ?_⟩
    rw [seqRow_c2_2_12 i]; dsimp only [y_2_12]
    by_cases h0 : i.val = 0 <;> by_cases h11 : i.val = 11
    · omega
    · simp only [h0, ↓reduceIte]; exact hd_2_4_vals.2.2.2
    · simp only [h11, ↓reduceIte]; exact hd_2_4_vals.2.2.1
    · simp [h0, h11, hammingDist_self]

private inductive BitTrie : Type
  | empty : BitTrie
  | leaf : BitTrie
  | node : BitTrie → BitTrie → BitTrie
  deriving DecidableEq

private def BitTrie.mem : ℕ → ℕ → BitTrie → Bool
  | 0, _, .leaf => true
  | d + 1, k, .node l r =>
      if k % 2 = 0 then BitTrie.mem d (k / 2) l else BitTrie.mem d (k / 2) r
  | _, _, _ => false

private lemma bitTrie_mem_empty (d k : ℕ) : BitTrie.mem d k .empty = false := by
  cases d <;> rfl

private def BitTrie.insert : ℕ → ℕ → BitTrie → Option BitTrie
  | 0, _, .empty => some .leaf
  | d + 1, k, .empty =>
      if k % 2 = 0 then (BitTrie.insert d (k / 2) .empty).map (BitTrie.node · .empty)
      else (BitTrie.insert d (k / 2) .empty).map (BitTrie.node .empty ·)
  | d + 1, k, .node l r =>
      if k % 2 = 0 then (BitTrie.insert d (k / 2) l).map (BitTrie.node · r)
      else (BitTrie.insert d (k / 2) r).map (BitTrie.node l ·)
  | _, _, _ => none

private def BitTrie.insertBlock (d : ℕ) (key : ℕ → ℕ) (bound : ℕ) :
    ℕ → ℕ → BitTrie → Option BitTrie
  | 0, lo, t => if lo < bound then BitTrie.insert d (key lo) t else some t
  | k + 1, lo, t =>
      (BitTrie.insertBlock d key bound k lo t).bind
        (BitTrie.insertBlock d key bound k (lo + 2 ^ k))

private lemma bitTrie_insert_spec :
    ∀ (d k : ℕ) (t t' : BitTrie), BitTrie.insert d k t = some t' →
      BitTrie.mem d k t = false ∧
      ∀ k', k < 2 ^ d → k' < 2 ^ d →
        (BitTrie.mem d k' t' = true ↔ k' = k ∨ BitTrie.mem d k' t = true)
  | 0, k, .empty, t', h => by
    simp only [BitTrie.insert, Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun k' hk hk' ↦ ?_⟩
    have hk0 : k = 0 := by omega
    have hk0' : k' = 0 := by omega
    simp [hk0, hk0', BitTrie.mem]
  | 0, _, .leaf, _, h => by simp [BitTrie.insert] at h
  | 0, _, .node _ _, _, h => by simp [BitTrie.insert] at h
  | d + 1, k, .empty, t', h => by
    by_cases hk2 : k % 2 = 0
    · simp only [BitTrie.insert, hk2, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨l', hl', rfl⟩
      obtain ⟨_, ih⟩ := bitTrie_insert_spec d (k / 2) .empty l' hl'
      refine ⟨rfl, fun k' hk hk' ↦ ?_⟩
      by_cases hk2' : k' % 2 = 0
      · have ih' := ih (k' / 2) (by rw [pow_succ'] at hk; omega) (by rw [pow_succ'] at hk'; omega)
        have hmem_empty : BitTrie.mem d (k' / 2) .empty = false := bitTrie_mem_empty d (k' / 2)
        have heq_iff : k' / 2 = k / 2 ↔ k' = k := by omega
        simpa [BitTrie.mem, hk2', hmem_empty, heq_iff] using ih'
      · have hne : k' ≠ k := by omega
        simp [BitTrie.mem, hk2', hne]
    · simp only [BitTrie.insert, hk2, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      obtain ⟨_, ih⟩ := bitTrie_insert_spec d (k / 2) .empty r' hr'
      refine ⟨rfl, fun k' hk hk' ↦ ?_⟩
      by_cases hk2' : k' % 2 = 0
      · have hne : k' ≠ k := by omega
        simp [BitTrie.mem, hk2', hne]
      · have ih' := ih (k' / 2) (by rw [pow_succ'] at hk; omega) (by rw [pow_succ'] at hk'; omega)
        have hmem_empty : BitTrie.mem d (k' / 2) .empty = false := bitTrie_mem_empty d (k' / 2)
        have heq_iff : k' / 2 = k / 2 ↔ k' = k := by omega
        simpa [BitTrie.mem, hk2', hmem_empty, heq_iff] using ih'
  | d + 1, k, .leaf, _, h => by simp [BitTrie.insert] at h
  | d + 1, k, .node l r, t', h => by
    by_cases hk2 : k % 2 = 0
    · simp only [BitTrie.insert, hk2, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨l', hl', rfl⟩
      obtain ⟨hmem, ih⟩ := bitTrie_insert_spec d (k / 2) l l' hl'
      refine ⟨by simp [BitTrie.mem, hk2, hmem], fun k' hk hk' ↦ ?_⟩
      by_cases hk2' : k' % 2 = 0
      · have ih' := ih (k' / 2) (by rw [pow_succ'] at hk; omega) (by rw [pow_succ'] at hk'; omega)
        have heq_iff : k' / 2 = k / 2 ↔ k' = k := by omega
        simpa [BitTrie.mem, hk2', heq_iff] using ih'
      · have hne : k' ≠ k := by omega
        simp [BitTrie.mem, hk2', hne]
    · simp only [BitTrie.insert, hk2, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      obtain ⟨hmem, ih⟩ := bitTrie_insert_spec d (k / 2) r r' hr'
      refine ⟨by simp [BitTrie.mem, hk2, hmem], fun k' hk hk' ↦ ?_⟩
      by_cases hk2' : k' % 2 = 0
      · have hne : k' ≠ k := by omega
        simp [BitTrie.mem, hk2', hne]
      · have ih' := ih (k' / 2) (by rw [pow_succ'] at hk; omega) (by rw [pow_succ'] at hk'; omega)
        have heq_iff : k' / 2 = k / 2 ↔ k' = k := by omega
        simpa [BitTrie.mem, hk2', heq_iff] using ih'

private lemma bitTrie_insertBlock_spec (d : ℕ) (key : ℕ → ℕ) (bound : ℕ)
    (hlt : ∀ n < bound, key n < 2 ^ d) :
    ∀ (k lo : ℕ) (t t' : BitTrie), BitTrie.insertBlock d key bound k lo t = some t' →
      (∀ n, lo ≤ n → n < lo + 2 ^ k → n < bound → BitTrie.mem d (key n) t = false) ∧
      (∀ n₁ n₂, lo ≤ n₁ → n₁ < lo + 2 ^ k → n₁ < bound →
        lo ≤ n₂ → n₂ < lo + 2 ^ k → n₂ < bound → key n₁ = key n₂ → n₁ = n₂) ∧
      (∀ k', k' < 2 ^ d →
        (BitTrie.mem d k' t' = true ↔
          (∃ n, lo ≤ n ∧ n < lo + 2 ^ k ∧ n < bound ∧ k' = key n) ∨
            BitTrie.mem d k' t = true))
  | 0, lo, t, t', h => by
    by_cases hlo : lo < bound
    · simp only [BitTrie.insertBlock, hlo, ↓reduceIte] at h
      obtain ⟨hm, hsp⟩ := bitTrie_insert_spec d (key lo) t t' h
      refine ⟨fun n h1 h2 _ ↦ ?_, fun n₁ n₂ h1 h2 _ h3 h4 _ _ ↦ by omega, fun k' hk' ↦ ?_⟩
      · have hnl : n = lo := by omega
        simpa [hnl] using hm
      · rw [hsp k' (hlt lo hlo) hk']
        constructor
        · rintro (rfl | hmem)
          · exact Or.inl ⟨lo, le_rfl, by simp, hlo, rfl⟩
          · exact Or.inr hmem
        · rintro (⟨n, h1, h2, _, rfl⟩ | hmem)
          · have hnl : n = lo := by omega
            exact Or.inl (congrArg key hnl)
          · exact Or.inr hmem
    · simp only [BitTrie.insertBlock, hlo, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨fun n h1 h2 h3 ↦ by omega, fun n₁ n₂ h1 h2 h3 ↦ by omega, fun k' _ ↦ ?_⟩
      constructor
      · exact Or.inr
      · rintro (⟨n, h1, h2, h3, _⟩ | hmem)
        · omega
        · exact hmem
  | k + 1, lo, t, t', h => by
    simp only [BitTrie.insertBlock, Option.bind_eq_some_iff] at h
    rcases h with ⟨t₁, ht₁, ht₂⟩
    obtain ⟨hm1, hinj1, hmem1⟩ := bitTrie_insertBlock_spec d key bound hlt k lo t t₁ ht₁
    obtain ⟨hm2, hinj2, hmem2⟩ := bitTrie_insertBlock_spec d key bound hlt k (lo + 2 ^ k) t₁ t' ht₂
    have hpow : lo + 2 ^ (k + 1) = (lo + 2 ^ k) + 2 ^ k := by rw [pow_succ']; ring
    refine ⟨fun n hn1 hn2 hnb ↦ ?_, fun n₁ n₂ h11 h12 h1b h21 h22 h2b heq ↦ ?_, fun k' hk' ↦ ?_⟩
    · by_cases hn : n < lo + 2 ^ k
      · exact hm1 n hn1 hn hnb
      · have hfalse := hm2 n (by omega) (by omega) hnb
        by_contra htrue
        have hbt : BitTrie.mem d (key n) t = true := Bool.eq_true_of_not_eq_false htrue
        have hbt₁ := (hmem1 (key n) (hlt n hnb)).mpr (Or.inr hbt)
        rw [hfalse] at hbt₁
        exact Bool.false_ne_true hbt₁
    · by_cases h1 : n₁ < lo + 2 ^ k <;> by_cases h2 : n₂ < lo + 2 ^ k
      · exact hinj1 n₁ n₂ h11 h1 h1b h21 h2 h2b heq
      · have hbt₁ := (hmem1 (key n₁) (hlt n₁ h1b)).mpr (Or.inl ⟨n₁, h11, h1, h1b, rfl⟩)
        have hfalse := hm2 n₂ (by omega) (by omega) h2b
        rw [← heq, hbt₁] at hfalse
        exact False.elim (Bool.false_ne_true hfalse.symm)
      · have hbt₁ := (hmem1 (key n₂) (hlt n₂ h2b)).mpr (Or.inl ⟨n₂, h21, h2, h2b, rfl⟩)
        have hfalse := hm2 n₁ (by omega) (by omega) h1b
        rw [heq, hbt₁] at hfalse
        exact False.elim (Bool.false_ne_true hfalse.symm)
      · exact hinj2 n₁ n₂ (by omega) (by omega) h1b (by omega) (by omega) h2b heq
    · rw [hmem2 k' hk', hmem1 k' hk']
      constructor
      · rintro (⟨n, h1, h2, hb, rfl⟩ | ⟨n, h1, h2, hb, rfl⟩ | hmem)
        · exact Or.inl ⟨n, by omega, by omega, hb, rfl⟩
        · exact Or.inl ⟨n, h1, by omega, hb, rfl⟩
        · exact Or.inr hmem
      · rintro (⟨n, h1, h2, hb, rfl⟩ | hmem)
        · by_cases hn : n < lo + 2 ^ k
          · exact Or.inr (Or.inl ⟨n, h1, hn, hb, rfl⟩)
          · exact Or.inl ⟨n, by omega, by omega, hb, rfl⟩
        · exact Or.inr (Or.inr hmem)

private def colOfWeight5 (w : Fin 6) : OrderedLetter 2 5 where
  vec := fun i ↦ if 5 ≤ i.val + w.val then 1 else 0
  mono := fun _ _ h ↦ by dsimp; split_ifs <;> omega

private def idx216ToSeq (idx : Fin 216) : OrderedSeq 2 5 3 :=
  ![colOfWeight5 ⟨idx.val / 36, by have := idx.isLt; omega⟩,
    colOfWeight5 ⟨(idx.val / 6) % 6, Nat.mod_lt _ (by decide)⟩,
    colOfWeight5 ⟨idx.val % 6, Nat.mod_lt _ (by decide)⟩]

private def seqToIdx216 (c : OrderedSeq 2 5 3) : Fin 216 :=
  let w (j : Fin 3) : ℕ := ∑ i : Fin 5, ((c j).vec i).val
  ⟨w 0 * 36 + w 1 * 6 + w 2, by
    have hle : ∀ j : Fin 3, w j ≤ 5 := fun j ↦ by
      calc w j = ∑ i : Fin 5, ((c j).vec i).val := rfl
        _ ≤ ∑ _i : Fin 5, 1 := Finset.sum_le_sum fun i _ ↦ by have := ((c j).vec i).isLt; omega
        _ = 5 := by simp
    have := hle 0; have := hle 1; have := hle 2; omega⟩

private lemma colOfWeight5_eq_self {σ : OrderedLetter 2 5} :
    colOfWeight5 ⟨∑ i : Fin 5, (σ.vec i).val, by
      calc ∑ i : Fin 5, (σ.vec i).val ≤ ∑ _i : Fin 5, 1 :=
            Finset.sum_le_sum fun i _ ↦ by have := (σ.vec i).isLt; omega
        _ = 5 := by simp
        _ < 6 := by decide⟩ = σ := by
  set w := ∑ i : Fin 5, (σ.vec i).val
  have hw_le : w ≤ 5 := by
    calc w ≤ ∑ _i : Fin 5, 1 := Finset.sum_le_sum fun i _ ↦ by have := (σ.vec i).isLt; omega
      _ = 5 := by simp
  have hwt : (Finset.univ.filter fun i : Fin 5 ↦ σ.vec i = 1).card = w := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦
      (by decide : ∀ b : Fin 2, (if b = 1 then 1 else 0) = b.val) (σ.vec i)
  have hge : ∀ i : Fin 5, σ.vec i = 1 ↔ 5 - w ≤ i.val := fun i ↦ by
    by_cases h1 : σ.vec i = 1
    · suffices 5 - w ≤ i.val from ⟨fun _ ↦ this, fun _ ↦ h1⟩
      have hsub : Finset.Ici i ⊆ Finset.univ.filter fun t : Fin 5 ↦ σ.vec t = 1 := fun t ht ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hle := h1 ▸ σ.mono (Finset.mem_Ici.mp ht)
        have := (σ.vec t).isLt
        exact Fin.ext (by omega)
      have hcard := (Finset.card_le_card hsub).trans_eq hwt
      rw [Fin.card_Ici] at hcard
      omega
    · suffices ¬ 5 - w ≤ i.val from ⟨fun h ↦ absurd h h1, fun h ↦ absurd h this⟩
      have h0 : σ.vec i = 0 := Fin.ext (by have := (σ.vec i).isLt; omega)
      have hsub : Finset.univ.filter (fun t : Fin 5 ↦ σ.vec t = 1) ⊆
          Finset.univ.filter (fun t : Fin 5 ↦ i.val < t.val) := fun t ht ↦ by
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        have hti : t ≤ i := Fin.le_def.mpr (not_lt.mp hle)
        have := ht.2 ▸ h0 ▸ σ.mono hti
        exact absurd this (by decide)
      have hcard := hwt.symm.trans_le (Finset.card_le_card hsub)
      have himg : (Finset.univ.filter (fun t : Fin 5 ↦ i.val < t.val)).card ≤ 5 - 1 - i.val := by
        rw [← Finset.card_image_of_injOn Fin.val_injective.injOn]
        calc ((Finset.univ.filter fun t : Fin 5 ↦ i.val < t.val).image Fin.val).card
            ≤ (Finset.Ioc i.val 4).card := Finset.card_le_card fun m hm ↦ by
              rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
              have := (Finset.mem_filter.mp ht).2
              exact Finset.mem_Ioc.mpr ⟨this, by have := t.isLt; omega⟩
          _ = 4 - i.val := Nat.card_Ioc i.val 4
      omega
  ext i
  have h1 : (colOfWeight5 ⟨w, by omega⟩).vec i = 1 ↔ 5 - w ≤ i.val := by
    simp only [colOfWeight5]; split_ifs with h <;> constructor <;> intro _ <;> try exact rfl
    · omega
    · exfalso; omega
    · exact Fin.ext (by omega)
  have hb := (h1.trans (hge i).symm)
  rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) ((colOfWeight5 ⟨w, by omega⟩).vec i) with
    h0 | h1'
  · have hB : σ.vec i ≠ 1 := fun h ↦ by
      have h1_eq := hb.mpr h
      rw [h0] at h1_eq; exact absurd h1_eq (by decide)
    rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) (σ.vec i) with h0' | h1''
    · exact congrArg Fin.val (h0.trans h0'.symm)
    · exact absurd h1'' hB
  · rw [h1', hb.mp h1']

private lemma idx216ToSeq_seqToIdx216 (c : OrderedSeq 2 5 3) :
    idx216ToSeq (seqToIdx216 c) = c := by
  ext j i
  have hle : ∀ u : Fin 3, ∑ t : Fin 5, ((c u).vec t).val ≤ 5 := fun u ↦ by
    calc ∑ t : Fin 5, ((c u).vec t).val ≤ ∑ _t : Fin 5, 1 :=
          Finset.sum_le_sum fun t _ ↦ by have := ((c u).vec t).isLt; omega
      _ = 5 := by simp
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  fin_cases j
  · have hw : (seqToIdx216 c).val / 36 = ∑ t : Fin 5, ((c 0).vec t).val := by
      dsimp only [seqToIdx216]; omega
    exact congrArg (fun σ : OrderedLetter 2 5 ↦ (σ.vec i).val)
      ((congrArg colOfWeight5 (Fin.ext hw)).trans colOfWeight5_eq_self)
  · have hw : ((seqToIdx216 c).val / 6) % 6 = ∑ t : Fin 5, ((c 1).vec t).val := by
      dsimp only [seqToIdx216]; omega
    exact congrArg (fun σ : OrderedLetter 2 5 ↦ (σ.vec i).val)
      ((congrArg colOfWeight5 (Fin.ext hw)).trans colOfWeight5_eq_self)
  · have hw : (seqToIdx216 c).val % 6 = ∑ t : Fin 5, ((c 2).vec t).val := by
      dsimp only [seqToIdx216]; omega
    exact congrArg (fun σ : OrderedLetter 2 5 ↦ (σ.vec i).val)
      ((congrArg colOfWeight5 (Fin.ext hw)).trans colOfWeight5_eq_self)

private def qt1Key25327 (idx : Fin 216) : ℕ :=
  let c := idx216ToSeq idx
  let a₀ : ℕ := (∑ i : Fin 5,
    ((i.val + 1 : ℕ) : ZMod 7) ^ 0 * (overlineVT 2 3 (seqRow c i) : ZMod 7)).val
  let a₁ : ℕ := (∑ i : Fin 5,
    ((i.val + 1 : ℕ) : ZMod 7) ^ 1 * (overlineVT 2 3 (seqRow c i) : ZMod 7)).val
  let bMask : ℕ := ∑ i : Fin 5, (finSum (seqRow c i) : ZMod 2).val * 2 ^ i.val
  (a₀ * 7 + a₁) * 32 + bMask

private def qt1RowBit (w i : ℕ) : ℕ := if 5 ≤ i + w then 1 else 0

private def qt1RowVT (w0 w1 w2 i : ℕ) : ℕ :=
  (qt1RowBit w0 i + 2 * qt1RowBit w1 i + 3 * qt1RowBit w2 i) % 6

private def qt1RowSum2 (w0 w1 w2 i : ℕ) : ℕ :=
  (qt1RowBit w0 i + qt1RowBit w1 i + qt1RowBit w2 i) % 2

private def qt1KeyFastNat (idx : ℕ) : ℕ :=
  let w0 := idx / 36
  let w1 := (idx / 6) % 6
  let w2 := idx % 6
  let a0 := (qt1RowVT w0 w1 w2 0 + qt1RowVT w0 w1 w2 1 + qt1RowVT w0 w1 w2 2 +
    qt1RowVT w0 w1 w2 3 + qt1RowVT w0 w1 w2 4) % 7
  let a1 := (qt1RowVT w0 w1 w2 0 + 2 * qt1RowVT w0 w1 w2 1 + 3 * qt1RowVT w0 w1 w2 2 +
    4 * qt1RowVT w0 w1 w2 3 + 5 * qt1RowVT w0 w1 w2 4) % 7
  let bMask := qt1RowSum2 w0 w1 w2 0 + 2 * qt1RowSum2 w0 w1 w2 1 + 4 * qt1RowSum2 w0 w1 w2 2 +
    8 * qt1RowSum2 w0 w1 w2 3 + 16 * qt1RowSum2 w0 w1 w2 4
  (a0 * 7 + a1) * 32 + bMask

private def qt1KeyFast (idx : Fin 216) : ℕ :=
  qt1KeyFastNat idx.val

private lemma qt1Key25327_eq_fast (idx : Fin 216) : qt1Key25327 idx = qt1KeyFast idx := by
  let w0 := idx.val / 36
  let w1 := (idx.val / 6) % 6
  let w2 := idx.val % 6
  have hbit : ∀ (i : Fin 5) (u : Fin 3), ((seqRow (idx216ToSeq idx) i u).val) =
      if u = 0 then qt1RowBit w0 i.val
      else if u = 1 then qt1RowBit w1 i.val else qt1RowBit w2 i.val := fun i u ↦ by
    fin_cases u <;> simp [seqRow_apply, idx216ToSeq, colOfWeight5, qt1RowBit, w0, w1, w2] <;>
      split_ifs <;> simp
  have hovt : ∀ i : Fin 5, overlineVT 2 3 (seqRow (idx216ToSeq idx) i) =
      qt1RowVT w0 w1 w2 i.val := fun i ↦ by
    simp only [overlineVT_def, finVT_def, Fin.sum_univ_three, hbit i]
    rw [ZMod.val_natCast]; simp [qt1RowVT]
  have hsum2 : ∀ i : Fin 5, (finSum (seqRow (idx216ToSeq idx) i) : ZMod 2).val =
      qt1RowSum2 w0 w1 w2 i.val := fun i ↦ by
    simp only [finSum_def, Fin.sum_univ_three, hbit i, qt1RowSum2]
    rw [ZMod.val_natCast]; simp
  have ha0 : (∑ i : Fin 5, ((i.val + 1 : ℕ) : ZMod 7) ^ 0 *
      (overlineVT 2 3 (seqRow (idx216ToSeq idx) i) : ZMod 7)).val =
      (qt1RowVT w0 w1 w2 0 + qt1RowVT w0 w1 w2 1 + qt1RowVT w0 w1 w2 2 +
        qt1RowVT w0 w1 w2 3 + qt1RowVT w0 w1 w2 4) % 7 := by
    simp only [pow_zero, one_mul, hovt, Fin.sum_univ_five]
    norm_cast
  have ha1 : (∑ i : Fin 5, ((i.val + 1 : ℕ) : ZMod 7) ^ 1 *
      (overlineVT 2 3 (seqRow (idx216ToSeq idx) i) : ZMod 7)).val =
      (qt1RowVT w0 w1 w2 0 + 2 * qt1RowVT w0 w1 w2 1 + 3 * qt1RowVT w0 w1 w2 2 +
        4 * qt1RowVT w0 w1 w2 3 + 5 * qt1RowVT w0 w1 w2 4) % 7 := by
    simp only [pow_one, hovt, Fin.sum_univ_five]
    change (((1 : ℕ) : ZMod 7) * (qt1RowVT w0 w1 w2 0 : ZMod 7) +
        ((2 : ℕ) : ZMod 7) * (qt1RowVT w0 w1 w2 1 : ZMod 7) +
        ((3 : ℕ) : ZMod 7) * (qt1RowVT w0 w1 w2 2 : ZMod 7) +
        ((4 : ℕ) : ZMod 7) * (qt1RowVT w0 w1 w2 3 : ZMod 7) +
        ((5 : ℕ) : ZMod 7) * (qt1RowVT w0 w1 w2 4 : ZMod 7)).val = _
    norm_cast
    rw [ZMod.val_natCast, one_mul]
  have hb : (∑ i : Fin 5, (finSum (seqRow (idx216ToSeq idx) i) : ZMod 2).val * 2 ^ i.val) =
      qt1RowSum2 w0 w1 w2 0 + 2 * qt1RowSum2 w0 w1 w2 1 + 4 * qt1RowSum2 w0 w1 w2 2 +
        8 * qt1RowSum2 w0 w1 w2 3 + 16 * qt1RowSum2 w0 w1 w2 4 := by
    simp only [hsum2, Fin.sum_univ_five]; norm_num; ring
  dsimp only [qt1Key25327, qt1KeyFast, qt1KeyFastNat]
  rw [ha0, ha1, hb]

private lemma qt1KeyFastNat_lt (idx : ℕ) : qt1KeyFastNat idx < 2 ^ 11 := by
  dsimp only [qt1KeyFastNat]
  have ha0 : (qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 0 +
      qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 1 +
      qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 2 +
      qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 3 +
      qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 4) % 7 < 7 := Nat.mod_lt _ (by decide)
  have ha1 : (qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 0 +
      2 * qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 1 +
      3 * qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 2 +
      4 * qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 3 +
      5 * qt1RowVT (idx / 36) ((idx / 6) % 6) (idx % 6) 4) % 7 < 7 := Nat.mod_lt _ (by decide)
  have hr : ∀ i, qt1RowSum2 (idx / 36) ((idx / 6) % 6) (idx % 6) i < 2 :=
    fun _ ↦ Nat.mod_lt _ (by decide)
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3; have h4 := hr 4
  omega

private lemma qt1Key25327_injective : Function.Injective qt1Key25327 := by
  have hok : (BitTrie.insertBlock 11 qt1KeyFastNat 216 8 0 .empty).isSome = true := by
    decide
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hok
  have hinj := (bitTrie_insertBlock_spec 11 qt1KeyFastNat 216 (fun n _ ↦ qt1KeyFastNat_lt n)
    8 0 .empty t' ht').2.1
  intro x₁ x₂ heq
  rw [qt1Key25327_eq_fast x₁, qt1Key25327_eq_fast x₂] at heq
  exact Fin.ext (hinj x₁.val x₂.val (Nat.zero_le _) (by omega) x₁.isLt
    (Nat.zero_le _) (by omega) x₂.isLt heq)

/-- **Erratum #2b counterexample** (`arXiv:2602.16406v1`, Sec. 6.3, `Theorem 6.3`, line 1669):
at `q = 2, k = 5, m = 3, t = 2, p = 7`, even under `p > max (k - 1) (2 * m * (q - 1))`, every
residue fiber `codeQT1CECC 2 5 3 2 7 a b` has cardinality at most `1`, so every nonempty fiber has
redundancy `3 > 2 * log_6(14)` (`t * log_{Q_{q,k}}(p * q)`). -/
theorem codeQT1CECC_redundancy_gt_paperBound_2_5_3_2_7 :
    let q := 2
    let k := 5
    let m := 3
    let t := 2
    let p := 7
    (2 ≤ q ∧ 2 ≤ t ∧ t ≤ k ∧ 1 ≤ m ∧ p.Prime ∧ max (k - 1) (2 * m * (q - 1)) < p) ∧
    ∀ (a : Fin t → ZMod p) (b : Fin k → ZMod q),
      (codeQT1CECC q k m t p a b).card ≤ 1 ∧
      (0 < (codeQT1CECC q k m t p a b).card →
        (t : ℝ) * Real.logb (alphabetSize q k : ℝ) ((p * q : ℕ) : ℝ) <
          codeRedundancy q k m (codeQT1CECC q k m t p a b)) := by
  refine ⟨by decide, fun a b ↦ ?_⟩
  have hsub : ∀ c₁ ∈ codeQT1CECC 2 5 3 2 7 a b, ∀ c₂ ∈ codeQT1CECC 2 5 3 2 7 a b, c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨ha₁, hb₁⟩ := mem_codeQT1CECC_iff.mp hc₁
    obtain ⟨ha₂, hb₂⟩ := mem_codeQT1CECC_iff.mp hc₂
    have hkey : qt1Key25327 (seqToIdx216 c₁) = qt1Key25327 (seqToIdx216 c₂) := by
      dsimp only [qt1Key25327]
      rw [idx216ToSeq_seqToIdx216 c₁, idx216ToSeq_seqToIdx216 c₂]
      have ha0 : (∑ i : Fin 5, ((i.val + 1 : ℕ) : ZMod 7) ^ 0 *
            (overlineVT 2 3 (seqRow c₁ i) : ZMod 7)) =
          ∑ i : Fin 5, ((i.val + 1 : ℕ) : ZMod 7) ^ 0 *
            (overlineVT 2 3 (seqRow c₂ i) : ZMod 7) := (ha₁ 0).trans (ha₂ 0).symm
      have ha1 : (∑ i : Fin 5, ((i.val + 1 : ℕ) : ZMod 7) ^ 1 *
            (overlineVT 2 3 (seqRow c₁ i) : ZMod 7)) =
          ∑ i : Fin 5, ((i.val + 1 : ℕ) : ZMod 7) ^ 1 *
            (overlineVT 2 3 (seqRow c₂ i) : ZMod 7) := (ha₁ 1).trans (ha₂ 1).symm
      have hb : ∀ i : Fin 5, (finSum (seqRow c₁ i) : ZMod 2) = (finSum (seqRow c₂ i) : ZMod 2) :=
        fun i ↦ (hb₁ i).trans (hb₂ i).symm
      have hbMask : (∑ i : Fin 5, (finSum (seqRow c₁ i) : ZMod 2).val * 2 ^ i.val) =
          ∑ i : Fin 5, (finSum (seqRow c₂ i) : ZMod 2).val * 2 ^ i.val :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hb i]
      rw [ha0, ha1, hbMask]
    have hidx := qt1Key25327_injective hkey
    rw [← idx216ToSeq_seqToIdx216 c₁, ← idx216ToSeq_seqToIdx216 c₂, hidx]
  have hcard : (codeQT1CECC 2 5 3 2 7 a b).card ≤ 1 := Finset.card_le_one.mpr hsub
  refine ⟨hcard, fun hpos ↦ ?_⟩
  have hcard1 : (codeQT1CECC 2 5 3 2 7 a b).card = 1 := by omega
  rw [codeRedundancy_def, hcard1, alphabetSize_two]
  norm_num
  have h6 : (1 : ℝ) < (6 : ℝ) := by norm_num
  have hpow : Real.logb (6 : ℝ) (216 : ℝ) = 3 := by
    rw [show (216 : ℝ) = (6 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one h6]
    norm_num
  have hpow2 : (2 : ℝ) * Real.logb (6 : ℝ) (14 : ℝ) = Real.logb (6 : ℝ) (196 : ℝ) := by
    rw [show (196 : ℝ) = (14 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  have hlt : Real.logb (6 : ℝ) (196 : ℝ) < Real.logb (6 : ℝ) (216 : ℝ) :=
    Real.logb_lt_logb h6 (by norm_num) (by norm_num)
  linarith

end Theorem63

end Papers.arxiv_2602_16406
