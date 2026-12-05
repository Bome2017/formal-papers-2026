module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.lipics_icalp_2026_132.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Depth Alternating Formulas and Width-Reduction for ABPs (`§5`)

This module formalizes **Theorem 4** and **Corollary 5** of `lipics-icalp-2026-132` over any
`[CommSemiring K]` (hence both `R = MinPlusReal` and `R⁺ = MinPlusNNReal`):

* **Theorem 4** (`thm4_altFormula_to_abp`): every strictly alternating depth-`2p` formula `F`
  of size `s` (gates + leaves) can be simulated by a weakest width-`(2p + 1)` ABP `Γ` with at
  most `2 * s - 1` layers and at most `(2 * p + 1) * (2 * s - 1) ≤ (4 * p + 2) * s` non-`∞`
  edges (`O(p · s)`).
* **Corollary 5** (`cor5_abp_width_reduction`, `cor5_abp_log_width_quasipoly`): for any `p ≥ 1`,
  every weakest ABP `Γ` of width `w` and `L` layers can be converted into an equivalent weakest
  width-`(2p + 1)` ABP via recursive `r`-way shortest-path dynamic programming (`L ≤ r ^ p`);
  taking `p = Nat.log 2 L + 1` and `r = 2` yields a logarithmic-width (`2 * Nat.log 2 L + 3`)
  equivalent weakest ABP of quasi-polynomial size `O((log L) · (6w)^{log₂ L + 1})`.

## Main definitions

* `fmtMat`: the `(2p + 1) × (2p + 1)` format matrix `M_i(f)` for level `1 ≤ i ≤ 2p`.
* `compileAlt`: bottom-up compiler translating a level-`d` `AltFormula` into a sequence of
  `(2p + 1) × (2p + 1)` weakest-label layer matrices whose product equals `fmtMat p d (F.eval x)`.
* `dpFormula`: recursive `r`-way divide-and-conquer shortest-path DP producing a level-`2k`
  alternating formula computing any slice `(u, v)` entry of a layered weakest ABP.

## Main results

* `thm4_altFormula_to_abp`, `thm4_altFormula_to_abp_real`, `thm4_altFormula_to_abp_nnreal`:
  **Theorem 4**.
* `cor5_abp_width_reduction`, `cor5_abp_log_width_quasipoly`,
  `cor5_abp_log_width_quasipoly_real`, `cor5_abp_log_width_quasipoly_nnreal`: **Corollary 5**.
-/

public section

namespace Papers.lipics_icalp_2026_132

open Matrix Finset

section HelperMatrices

/-- The `(2p + 1) × (2p + 1)` level-`i` format matrix `M_i(f)` (`1 ≤ i ≤ 2p`, `m = 2p + 1 - i`):
entry `(0, 0)` is `f`, entries `(u, m - u)` for `0 ≤ u < m` are `1`, and all other entries are
`0`. -/
private def fmtMat {K : Type*} [CommSemiring K] (p i : ℕ) (f : K) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) K :=
  Matrix.of fun u v =>
    let m := 2 * p + 1 - i
    if u.val = 0 ∧ v.val = 0 then f
    else if u.val < m ∧ u.val + v.val = m then 1
    else 0

private def fmtLabelMat {K : Type*} [CommSemiring K] {n : ℕ} (p i : ℕ) (f : WeakestLabel K n) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n) :=
  Matrix.of fun u v =>
    let m := 2 * p + 1 - i
    if u.val = 0 ∧ v.val = 0 then f
    else if u.val < m ∧ u.val + v.val = m then .const 1
    else .const 0

private def evalMatW {K : Type*} {n w : ℕ} (x : Fin n → K)
    (M : Matrix (Fin w) (Fin w) (WeakestLabel K n)) : Matrix (Fin w) (Fin w) K :=
  Matrix.of fun u v => (M u v).eval x

private theorem evalMatW_fmtLabelMat {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin n → K) (p i : ℕ) (f : WeakestLabel K n) :
    evalMatW x (fmtLabelMat p i f) = fmtMat p i (f.eval x) := by
  ext u v
  simp only [evalMatW, fmtLabelMat, fmtMat, Matrix.of_apply]
  split_ifs <;> simp

private def diagZeroLabelMat {K : Type*} [CommSemiring K] {n : ℕ} (p : ℕ)
    (l : WeakestLabel K n) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n) :=
  Matrix.of fun u v =>
    if u = v then (if u.val = 0 then l else .const 1) else .const 0

private theorem fmtMat_one_mul_diagZero {K : Type*} [CommSemiring K] {n : ℕ}
    {p : ℕ} (_hp : 1 ≤ p) (x : Fin n → K) (f : K) (l : WeakestLabel K n) :
    fmtMat p 1 f * evalMatW x (diagZeroLabelMat p l) = fmtMat p 1 (f * l.eval x) := by
  ext u v
  simp only [Matrix.mul_apply, fmtMat, evalMatW, diagZeroLabelMat, Matrix.of_apply]
  have hm : 2 * p + 1 - 1 = 2 * p := by omega
  rw [Finset.sum_eq_single v]
  · simp only [↓reduceIte]
    by_cases hv0 : v.val = 0
    · by_cases hu0 : u.val = 0
      · simp [hu0, hv0]
      · have hlt : ¬ (u.val < 2 * p ∧ u.val = 2 * p) := by omega
        simp [hu0, hv0, hm, hlt]
    · simp [hv0]
  · intro k _ hkv
    simp [hkv]
  · simp

private def mulColPerm {p : ℕ} (i : ℕ) (k : Fin (2 * p + 1)) : Fin (2 * p + 1) :=
  if h : 1 ≤ i ∧ 1 ≤ k.val ∧ k.val ≤ 2 * p + 1 - i then
    ⟨(2 * p + 1 - i) + 1 - k.val, by have := k.isLt; omega⟩
  else k

private theorem ite_of_true {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun hc => absurd h hc

private theorem ite_of_false {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun hc => absurd hc h

private theorem dite_of_true {α : Type*} {c : Prop} [Decidable c]
    {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by
  split_ifs
  rfl

private theorem dite_of_false {α : Type*} {c : Prop} [Decidable c]
    {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by
  split_ifs
  rfl

private theorem mulColPerm_involutive {p : ℕ} (i : ℕ) :
    Function.Involutive (mulColPerm (p := p) i) := by
  intro k
  by_cases hc : 1 ≤ i ∧ 1 ≤ k.val ∧ k.val ≤ 2 * p + 1 - i
  · have h1 : mulColPerm i k =
        ⟨(2 * p + 1 - i) + 1 - k.val, by have := k.isLt; omega⟩ := by
      dsimp only [mulColPerm]
      exact dite_of_true hc
    rw [h1]
    have hc2 : 1 ≤ i ∧ 1 ≤ (2 * p + 1 - i) + 1 - k.val ∧
        (2 * p + 1 - i) + 1 - k.val ≤ 2 * p + 1 - i := ⟨hc.1, by omega, by omega⟩
    dsimp only [mulColPerm]
    rw [dite_of_true hc2]
    ext
    dsimp only
    omega
  · have h1 : mulColPerm i k = k := by
      dsimp only [mulColPerm]
      exact dite_of_false hc
    rw [h1, h1]

private def mulColPermMat {K : Type*} [CommSemiring K] {n : ℕ} (p i : ℕ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n) :=
  Matrix.of fun u v =>
    if mulColPerm i u = v then .const 1 else .const 0

private theorem fmtMat_mul_fmtMat_prev {K : Type*} [CommSemiring K]
    (p i : ℕ) (hi2 : 2 ≤ i) (hip : i ≤ 2 * p) (f g : K) :
    (fmtMat p i f *
      (Matrix.of fun u v : Fin (2 * p + 1) =>
        if mulColPerm i u = v then (1 : K) else 0)) *
      (fmtMat p (i - 1) g)ᵀ =
      fmtMat p i (f * g) := by
  set m := 2 * p + 1 - i with hm_def
  have hm1 : 1 ≤ m := by omega
  have hm2p : m + 1 ≤ 2 * p := by omega
  have hm_prev : 2 * p + 1 - (i - 1) = m + 1 := by omega
  have hA : ∀ u v : Fin (2 * p + 1),
      (fmtMat p i f *
        Matrix.of fun a b : Fin (2 * p + 1) =>
          if mulColPerm i a = b then (1 : K) else 0) u v =
        fmtMat p i f u (mulColPerm i v) := by
    intro u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (mulColPerm i v)]
    · simp [mulColPerm_involutive i v]
    · intro k _ hkv
      have hne : mulColPerm i k ≠ v := fun h => hkv (by rw [← h, mulColPerm_involutive])
      simp [hne]
    · simp
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [hA, Matrix.transpose_apply]
  simp only [fmtMat, Matrix.of_apply, ← hm_def, hm_prev]
  have hperm0 : ∀ k : Fin (2 * p + 1), (mulColPerm i k).val = 0 ↔ k.val = 0 := by
    intro k
    dsimp only [mulColPerm]
    split_ifs with h1
    · dsimp only; omega
    · rfl
  have hperm_eq : ∀ k : Fin (2 * p + 1),
      1 ≤ (mulColPerm i k).val ∧ (mulColPerm i k).val ≤ m ↔ 1 ≤ k.val ∧ k.val ≤ m := by
    intro k
    dsimp only [mulColPerm]
    split_ifs with h1
    · dsimp only; omega
    · rfl
  rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
  · have hmpos : 0 < m := hm1
    have h0_sum : ∀ k : Fin (2 * p + 1),
        (if u.val = 0 ∧ (mulColPerm i k).val = 0 then f
         else if u.val < m ∧ u.val + (mulColPerm i k).val = m then 1 else 0) =
        (if k.val = 0 then f else if k.val = 1 then 1 else 0) := by
      intro k
      by_cases hk0 : k.val = 0
      · have hk0' : (mulColPerm i k).val = 0 := (hperm0 k).mpr hk0
        rw [ite_of_true ⟨hu0, hk0'⟩, ite_of_true hk0]
      · have hk0' : (mulColPerm i k).val ≠ 0 := fun h => hk0 ((hperm0 k).mp h)
        by_cases hk1 : k.val = 1
        · have hk_mk : (mulColPerm i k).val = m := by
            dsimp only [mulColPerm]
            have hc : 1 ≤ i ∧ 1 ≤ k.val ∧ k.val ≤ 2 * p + 1 - i := by omega
            rw [dite_of_true hc]
            dsimp only
            omega
          rw [ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩,
            ite_of_false hk0, ite_of_true hk1]
        · have hne_m : (mulColPerm i k).val ≠ m := by
            dsimp only [mulColPerm]
            split_ifs with h1
            · dsimp only; omega
            · omega
          rw [ite_of_false (by omega), ite_of_false (by omega),
            ite_of_false hk0, ite_of_false hk1]
    have hsum_congr : (∑ k : Fin (2 * p + 1),
        (if u.val = 0 ∧ (mulColPerm i k).val = 0 then f
         else if u.val < m ∧ u.val + (mulColPerm i k).val = m then 1 else 0) *
          (if v.val = 0 ∧ k.val = 0 then g
           else if v.val < m + 1 ∧ v.val + k.val = m + 1 then 1 else 0)) =
        ∑ k : Fin (2 * p + 1),
          (if k.val = 0 then f else if k.val = 1 then 1 else 0) *
            (if v.val = 0 ∧ k.val = 0 then g
             else if v.val < m + 1 ∧ v.val + k.val = m + 1 then 1 else 0) :=
      Finset.sum_congr rfl fun k _ => by rw [h0_sum k]
    rw [hsum_congr]
    let k1 : Fin (2 * p + 1) := ⟨1, by omega⟩
    have hsplit : (∑ k : Fin (2 * p + 1),
        (if k.val = 0 then f else if k.val = 1 then 1 else 0) *
          (if v.val = 0 ∧ k.val = 0 then g
           else if v.val < m + 1 ∧ v.val + k.val = m + 1 then 1 else 0)) =
        f * (if v.val = 0 then g else 0) +
        1 * (if v.val = m then 1 else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * p + 1)))]
      rw [← Finset.add_sum_erase (Finset.univ.erase 0) _
        (Finset.mem_erase.mpr ⟨by simp [k1, Fin.ext_iff], Finset.mem_univ k1⟩)]
      have hrest0 : ∑ k ∈ (Finset.univ.erase 0).erase k1,
          (if k.val = 0 then f else if k.val = 1 then 1 else 0) *
            (if v.val = 0 ∧ k.val = 0 then g
             else if v.val < m + 1 ∧ v.val + k.val = m + 1 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnk1 : k ≠ k1 := (Finset.mem_erase.mp hk).1
        have hnk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hv0k : k.val ≠ 0 := fun h => hnk0 (Fin.ext h)
        have hv1k : k.val ≠ 1 := fun h => hnk1 (Fin.ext (by simpa [k1] using h))
        simp [hv0k, hv1k]
      rw [hrest0, add_zero]
      have hz : ((0 : Fin (2 * p + 1)).val = 0) := rfl
      have h1z : k1.val = 1 := rfl
      by_cases hv0 : v.val = 0
      · have hm0 : (0 : ℕ) ≠ m := by omega
        have h0_val : (if (0 : Fin (2 * p + 1)).val = 0 then f
            else if (0 : Fin (2 * p + 1)).val = 1 then 1 else 0) = f := by
          rw [ite_of_true hz]
        have hk1_val : (if k1.val = 0 then f else if k1.val = 1 then 1 else 0) = 1 := by
          rw [ite_of_false (by omega), ite_of_true h1z]
        rw [h0_val, hk1_val, hv0]
        rw [ite_of_true ⟨rfl, hz⟩, ite_of_false (by omega), ite_of_false (by omega),
          ite_of_true rfl, ite_of_false hm0]
      · have h0_val : (if (0 : Fin (2 * p + 1)).val = 0 then f
            else if (0 : Fin (2 * p + 1)).val = 1 then 1 else 0) = f := by
          rw [ite_of_true hz]
        have hk1_val : (if k1.val = 0 then f else if k1.val = 1 then 1 else 0) = 1 := by
          rw [ite_of_false (by omega), ite_of_true h1z]
        rw [h0_val, hk1_val]
        have hright0 : (if v.val = 0 ∧ (0 : Fin (2 * p + 1)).val = 0 then g
            else if v.val < m + 1 ∧ v.val + (0 : Fin (2 * p + 1)).val = m + 1 then 1
            else 0) = 0 := by
          rw [ite_of_false (by omega), ite_of_false (by omega)]
        rw [hright0, mul_zero, zero_add]
        by_cases hvm : v.val = m
        · rw [ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩,
            ite_of_false hv0, ite_of_true hvm]
          ring
        · rw [ite_of_false (by omega), ite_of_false (by omega),
            ite_of_false hv0, ite_of_false hvm]
          ring
    rw [hsplit]
    by_cases hv0 : v.val = 0
    · have hm0 : ¬ ((0 : ℕ) = m) := by omega
      rw [hu0, hv0, ite_of_true rfl, ite_of_false hm0, ite_of_true ⟨rfl, rfl⟩]
      ring
    · by_cases hvm : v.val = m
      · have hm0 : ¬ (m = 0) := by omega
        rw [hu0, hvm, ite_of_false hm0, ite_of_true rfl, ite_of_false (fun h => hm0 h.2),
          ite_of_true ⟨hmpos, by omega⟩]
        ring
      · rw [hu0, ite_of_false hv0, ite_of_false hvm, ite_of_false (fun h => hv0 h.2),
          ite_of_false (by omega)]
        ring
  · have hu_n0 : u.val ≠ 0 := by omega
    by_cases hum : u.val < m
    · let ku : Fin (2 * p + 1) := ⟨u.val + 1, by omega⟩
      have hku_perm : (mulColPerm i ku).val = m - u.val := by
        dsimp only [mulColPerm, ku]
        have hc : 1 ≤ i ∧ 1 ≤ u.val + 1 ∧ u.val + 1 ≤ 2 * p + 1 - i := by omega
        rw [dite_of_true hc]
        dsimp only
        omega
      rw [Finset.sum_eq_single ku]
      · simp only [hu_n0, false_and, ↓reduceIte, hum, hku_perm, true_and, ku]
        have heq_add : u.val + (m - u.val) = m := by omega
        simp only [heq_add, ↓reduceIte, one_mul]
        have hright : ¬ (v.val = 0 ∧ u.val + 1 = 0) := by omega
        have hadd : (v.val < m + 1 ∧ v.val + (u.val + 1) = m + 1) ↔ (u.val + v.val = m) := by
          omega
        simp only [hright, ↓reduceIte, hadd]
      · intro k _ hkne
        have hku_ne : k.val ≠ u.val + 1 := fun h => hkne (Fin.ext (by simpa [ku] using h))
        have hleft0 :
            ¬ (u.val < m ∧ u.val + (mulColPerm i k).val = m) := by
          rintro ⟨_, hadd⟩
          have hm1' : 1 ≤ (mulColPerm i k).val := by omega
          have hmm' : (mulColPerm i k).val ≤ m := by omega
          have hk1m : 1 ≤ k.val ∧ k.val ≤ m := (hperm_eq k).mp ⟨hm1', hmm'⟩
          dsimp only [mulColPerm] at hadd
          have hc : 1 ≤ i ∧ 1 ≤ k.val ∧ k.val ≤ 2 * p + 1 - i := by omega
          rw [dite_of_true hc] at hadd
          dsimp only at hadd
          omega
        simp [hu_n0, hleft0]
      · simp
    · simp [hu_n0, hum]

private def addRowPerm {p : ℕ} (i : ℕ) (u : Fin (2 * p + 1)) : Fin (2 * p + 1) :=
  if h : 1 ≤ i ∧ u.val ≤ 2 * p + 1 - i then
    ⟨(2 * p + 1 - i) - u.val, by have := u.isLt; omega⟩
  else u

private theorem addRowPerm_involutive {p : ℕ} (i : ℕ) :
    Function.Involutive (addRowPerm (p := p) i) := by
  intro u
  by_cases hc : 1 ≤ i ∧ u.val ≤ 2 * p + 1 - i
  · have h1 : addRowPerm i u =
        ⟨(2 * p + 1 - i) - u.val, by have := u.isLt; omega⟩ := by
      dsimp only [addRowPerm]
      exact dite_of_true hc
    rw [h1]
    have hc2 : 1 ≤ i ∧ (2 * p + 1 - i) - u.val ≤ 2 * p + 1 - i := ⟨hc.1, Nat.sub_le _ _⟩
    dsimp only [addRowPerm]
    rw [dite_of_true hc2]
    ext
    dsimp only
    omega
  · have h1 : addRowPerm i u = u := by
      dsimp only [addRowPerm]
      exact dite_of_false hc
    rw [h1, h1]

private def addColTransformMat {K : Type*} [CommSemiring K] {n : ℕ} (p i : ℕ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n) :=
  let m := 2 * p + 1 - i
  Matrix.of fun u v =>
    if u.val = 0 ∧ v.val = 0 then .const 1
    else if u.val = 1 ∧ v.val = 0 then .const 1
    else if 2 ≤ u.val ∧ u.val ≤ m + 1 ∧ v.val = u.val - 1 then .const 1
    else .const 0

private theorem fmtMat_add_transform {K : Type*} [CommSemiring K]
    (p i : ℕ) (hi2 : 2 ≤ i) (hip : i ≤ 2 * p) (f g : K) :
    let m := 2 * p + 1 - i
    let P_row : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) K :=
      Matrix.of fun u v => if addRowPerm i u = v then 1 else 0
    let Q_col : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) K :=
      Matrix.of fun u v =>
        if u.val = 0 ∧ v.val = 0 then 1
        else if u.val = 1 ∧ v.val = 0 then 1
        else if 2 ≤ u.val ∧ u.val ≤ m + 1 ∧ v.val = u.val - 1 then 1
        else 0
    fmtMat p i f * (P_row * fmtMat p (i - 1) g * Q_col) = fmtMat p i (f + g) := by
  intro m P_row Q_col
  have hm1 : 1 ≤ m := by omega
  have hm2p : m + 1 ≤ 2 * p := by omega
  have hm_prev : 2 * p + 1 - (i - 1) = m + 1 := by omega
  have hPQ : ∀ a b : Fin (2 * p + 1),
      (P_row * fmtMat p (i - 1) g * Q_col) a b =
        if a.val = m ∧ b.val = 0 then g
        else if a.val ≤ m ∧ b.val = a.val then 1
        else 0 := by
    intro a b
    have hPmul : ∀ r c : Fin (2 * p + 1),
        (P_row * fmtMat p (i - 1) g) r c = fmtMat p (i - 1) g (addRowPerm i r) c := by
      intro r c
      rw [Matrix.mul_apply, Finset.sum_eq_single (addRowPerm i r)]
      · simp [P_row]
      · intro k _ hkr
        simp [P_row, hkr.symm]
      · simp
    rw [Matrix.mul_apply]
    simp_rw [hPmul]
    rcases le_or_gt a.val m with ham | ham
    · have har : (addRowPerm i a).val = m - a.val := by
        dsimp only [addRowPerm]
        have hc : 1 ≤ i ∧ a.val ≤ 2 * p + 1 - i := ⟨by omega, by omega⟩
        rw [dite_of_true hc]
      rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
      · have har_m : (addRowPerm i a).val = m := by omega
        let k1 : Fin (2 * p + 1) := ⟨1, by omega⟩
        rw [Finset.sum_eq_single k1]
        · have hk1 : k1.val = 1 := rfl
          have hfmt1 : fmtMat p (i - 1) g (addRowPerm i a) k1 = 1 := by
            simp only [fmtMat, Matrix.of_apply, har_m, hk1]
            rw [hm_prev, ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩]
          rw [hfmt1, one_mul]
          dsimp only [Q_col, Matrix.of_apply]
          rw [hk1]
          by_cases hb0 : b.val = 0
          · rw [ite_of_false (by omega), ite_of_true ⟨rfl, hb0⟩,
              ite_of_false (by omega), ite_of_true ⟨ham, by omega⟩]
          · rw [ite_of_false (by omega), ite_of_false (by omega),
              ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega)]
        · intro k _ hkne
          have hk1 : k.val ≠ 1 := fun h => hkne (Fin.ext (by simpa [k1] using h))
          have hfmt0 : fmtMat p (i - 1) g (addRowPerm i a) k = 0 := by
            simp only [fmtMat, Matrix.of_apply, har_m]
            rw [hm_prev, ite_of_false (by omega), ite_of_false (by omega)]
          rw [hfmt0, zero_mul]
        · simp
      · by_cases ham_eq : a.val = m
        · have har_0 : (addRowPerm i a).val = 0 := by omega
          let kmp : Fin (2 * p + 1) := ⟨m + 1, by omega⟩
          have hkmp_ne0 : kmp ≠ 0 := fun h => by
            have := congrArg Fin.val h
            simp only [kmp, Fin.val_zero] at this
            omega
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * p + 1)))]
          rw [← Finset.add_sum_erase (Finset.univ.erase 0) _
            (Finset.mem_erase.mpr ⟨hkmp_ne0, Finset.mem_univ kmp⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase 0).erase kmp,
              fmtMat p (i - 1) g (addRowPerm i a) k * Q_col k b = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hnkmp : k ≠ kmp := (Finset.mem_erase.mp hk).1
            have hnk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have hk0 : k.val ≠ 0 := fun h => hnk0 (Fin.ext h)
            have hkmp : k.val ≠ m + 1 := fun h => hnkmp (Fin.ext (by simpa [kmp] using h))
            have hfmt0 : fmtMat p (i - 1) g (addRowPerm i a) k = 0 := by
              simp only [fmtMat, Matrix.of_apply, har_0]
              rw [hm_prev, ite_of_false (by omega), ite_of_false (by omega)]
            rw [hfmt0, zero_mul]
          rw [hrest, add_zero]
          have h0val : (0 : Fin (2 * p + 1)).val = 0 := rfl
          have hkmp_val : kmp.val = m + 1 := rfl
          have hf0 : fmtMat p (i - 1) g (addRowPerm i a) 0 = g := by
            simp only [fmtMat, Matrix.of_apply, har_0, h0val]
            rw [ite_of_true ⟨trivial, trivial⟩]
          have hfmp : fmtMat p (i - 1) g (addRowPerm i a) kmp = 1 := by
            simp only [fmtMat, Matrix.of_apply, har_0, hkmp_val]
            rw [hm_prev, ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩]
          rw [hf0, hfmp]
          dsimp only [Q_col, Matrix.of_apply]
          rw [h0val, hkmp_val]
          by_cases hb0 : b.val = 0
          · rw [ite_of_true ⟨rfl, hb0⟩, ite_of_false (by omega), ite_of_false (by omega),
              ite_of_false (by omega), ite_of_true ⟨ham_eq, hb0⟩, mul_one, mul_zero, add_zero]
          · by_cases hbm : b.val = m
            · rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega),
                ite_of_false (by omega), ite_of_false (by omega),
                ite_of_true ⟨by omega, le_rfl, by omega⟩,
                ite_of_false (by omega), ite_of_true ⟨ham, by omega⟩,
                mul_zero, zero_add, one_mul]
            · rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega),
                ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega),
                ite_of_false (by omega), ite_of_false (by omega)]
              ring
        · let ka : Fin (2 * p + 1) := ⟨a.val + 1, by omega⟩
          rw [Finset.sum_eq_single ka]
          · have hka_val : ka.val = a.val + 1 := rfl
            have hf1 : fmtMat p (i - 1) g (addRowPerm i a) ka = 1 := by
              simp only [fmtMat, Matrix.of_apply, har, hka_val]
              rw [hm_prev, ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩]
            rw [hf1, one_mul]
            dsimp only [Q_col, Matrix.of_apply]
            rw [hka_val]
            by_cases hab : b.val = a.val
            · rw [ite_of_false (by omega), ite_of_false (by omega),
                ite_of_true ⟨by omega, by omega, by omega⟩,
                ite_of_false (by omega), ite_of_true ⟨ham, hab⟩]
            · rw [ite_of_false (by omega), ite_of_false (by omega), ite_of_false (by omega),
                ite_of_false (by omega), ite_of_false (by omega)]
          · intro k _ hkne
            have hka : k.val ≠ a.val + 1 := fun h => hkne (Fin.ext (by simpa [ka] using h))
            have hfz : fmtMat p (i - 1) g (addRowPerm i a) k = 0 := by
              simp only [fmtMat, Matrix.of_apply, har]
              rw [hm_prev, ite_of_false (by omega), ite_of_false (by omega)]
            rw [hfz, zero_mul]
          · simp
    · have har : addRowPerm i a = a := by
        dsimp only [addRowPerm]
        have hc : ¬ (1 ≤ i ∧ a.val ≤ 2 * p + 1 - i) := by omega
        exact dite_of_false hc
      have hfz : ∀ k : Fin (2 * p + 1), fmtMat p (i - 1) g a k = 0 := fun k => by
        simp only [fmtMat, Matrix.of_apply]
        rw [hm_prev, ite_of_false (by omega), ite_of_false (by omega)]
      simp only [har, hfz, zero_mul, Finset.sum_const_zero]
      rw [ite_of_false (by omega), ite_of_false (by omega)]
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [hPQ]
  simp only [fmtMat, Matrix.of_apply]
  change (∑ k : Fin (2 * p + 1),
      (if u.val = 0 ∧ k.val = 0 then f
       else if u.val < m ∧ u.val + k.val = m then 1 else 0) *
      (if k.val = m ∧ v.val = 0 then g
       else if k.val ≤ m ∧ v.val = k.val then 1 else 0)) =
    if u.val = 0 ∧ v.val = 0 then f + g
    else if u.val < m ∧ u.val + v.val = m then 1 else 0
  rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
  · let km : Fin (2 * p + 1) := ⟨m, by omega⟩
    have hkm_ne0 : km ≠ 0 := fun h => by
      have := congrArg Fin.val h
      simp only [km, Fin.val_zero] at this
      omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * p + 1)))]
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) _
      (Finset.mem_erase.mpr ⟨hkm_ne0, Finset.mem_univ km⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase km,
        (if u.val = 0 ∧ k.val = 0 then f
         else if u.val < m ∧ u.val + k.val = m then 1 else 0) *
        (if k.val = m ∧ v.val = 0 then g
         else if k.val ≤ m ∧ v.val = k.val then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hnkm : k ≠ km := (Finset.mem_erase.mp hk).1
      have hnk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk0 : k.val ≠ 0 := fun h => hnk0 (Fin.ext h)
      have hkm : k.val ≠ m := fun h => hnkm (Fin.ext (by simpa [km] using h))
      rw [ite_of_false (by omega), ite_of_false (by omega), zero_mul]
    rw [hrest, add_zero]
    have hkm_val : km.val = m := rfl
    have h0val : (0 : Fin (2 * p + 1)).val = 0 := rfl
    rw [hkm_val, h0val]
    have hl0 : (if u.val = 0 ∧ (0 : ℕ) = 0 then f
        else if u.val < m ∧ u.val + 0 = m then 1 else 0) = f := by
      rw [ite_of_true ⟨hu0, rfl⟩]
    have hlm : (if u.val = 0 ∧ m = 0 then f
        else if u.val < m ∧ u.val + m = m then 1 else 0) = 1 := by
      rw [ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩]
    rw [hl0, hlm]
    by_cases hv0 : v.val = 0
    · rw [ite_of_false (by omega), ite_of_true ⟨Nat.zero_le m, hv0⟩,
        ite_of_true ⟨rfl, hv0⟩, ite_of_true ⟨hu0, hv0⟩, mul_one, one_mul]
    · by_cases hvm : v.val = m
      · rw [ite_of_false (by omega), ite_of_false (by omega),
          ite_of_false (by omega), ite_of_true ⟨le_rfl, hvm⟩,
          ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩,
          mul_zero, zero_add, one_mul]
      · rw [ite_of_false (by omega), ite_of_false (by omega),
          ite_of_false (by omega), ite_of_false (by omega),
          ite_of_false (by omega), ite_of_false (by omega)]
        ring
  · have hu_n0 : u.val ≠ 0 := by omega
    by_cases hum : u.val < m
    · let ku : Fin (2 * p + 1) := ⟨m - u.val, by omega⟩
      rw [Finset.sum_eq_single ku]
      · have hku_val : ku.val = m - u.val := rfl
        rw [hku_val]
        rw [ite_of_false (by omega), ite_of_true ⟨hum, by omega⟩, one_mul]
        by_cases huv : u.val + v.val = m
        · rw [ite_of_false (by omega), ite_of_true ⟨by omega, by omega⟩,
            ite_of_false (by omega), ite_of_true ⟨hum, huv⟩]
        · rw [ite_of_false (by omega), ite_of_false (by omega),
            ite_of_false (by omega), ite_of_false (by omega)]
      · intro k _ hkne
        have hku : k.val ≠ m - u.val := fun h => hkne (Fin.ext (by simpa [ku] using h))
        have hfz : (if u.val = 0 ∧ k.val = 0 then f
            else if u.val < m ∧ u.val + k.val = m then 1 else 0) = 0 := by
          rw [ite_of_false (by omega), ite_of_false (by omega)]
        rw [hfz, zero_mul]
      · simp
    · have hzero : ∀ k : Fin (2 * p + 1),
          (if u.val = 0 ∧ k.val = 0 then f
           else if u.val < m ∧ u.val + k.val = m then 1 else 0) = 0 := fun k => by
        rw [ite_of_false (by omega), ite_of_false (by omega)]
      simp only [hzero, zero_mul, Finset.sum_const_zero]
      rw [ite_of_false (by omega), ite_of_false (by omega)]

end HelperMatrices

section Compiler

private noncomputable def compileAlt {K : Type*} [CommSemiring K] {n : ℕ} (p : ℕ) :
    ℕ → AltFormula K n → List (Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n))
  | 0, _ => [fmtLabelMat p 1 (.const 1)]
  | 1, .prod cs =>
    [fmtLabelMat p 1 (.const 1)] ++
      cs.map (fun c => match c with
        | .leaf l => diagZeroLabelMat p l
        | _ => diagZeroLabelMat p (.const 0))
  | i + 2, .sum cs =>
    [fmtLabelMat p (i + 2) (.const 0)] ++
      (cs.flatMap fun c =>
        let mc := compileAlt p (i + 1) c
        let mc_perm := match mc with
          | [] => []
          | m₀ :: ms => (Matrix.of fun u v => m₀ (addRowPerm (i + 2) u) v) :: ms
        mc_perm ++ [addColTransformMat p (i + 2)])
  | i + 2, .prod cs =>
    [fmtLabelMat p (i + 2) (.const 1)] ++
      (cs.flatMap fun c =>
        let mc := compileAlt p (i + 1) c
        [mulColPermMat p (i + 2)] ++ mc.reverse.map Matrix.transpose)
  | _, _ => [fmtLabelMat p 1 (.const 0)]

private noncomputable def layerNonZero {K : Type*} [CommSemiring K] {n w : ℕ}
    (M : Matrix (Fin w) (Fin w) (WeakestLabel K n)) : ℕ := by
  classical
  exact ∑ u : Fin w, ∑ v : Fin w, if M u v = .const 0 then 0 else 1

private theorem layerNonZero_fmtLabelMat {K : Type*} [CommSemiring K] {n : ℕ}
    (p i : ℕ) (hi : 1 ≤ i) (f : WeakestLabel K n) :
    layerNonZero (fmtLabelMat p i f) ≤ 2 * p + 1 := by
  classical
  unfold layerNonZero
  set m := 2 * p + 1 - i with hm_def
  have hm : m ≤ 2 * p := by omega
  have hrow : ∀ u : Fin (2 * p + 1),
      (∑ v : Fin (2 * p + 1), if fmtLabelMat p i f u v = .const 0 then 0 else 1) ≤
        (if u.val = 0 then 1 else 0) + (if u.val < m then 1 else 0) := by
    intro u
    by_cases hu0 : u.val = 0
    · by_cases hm0 : 0 < m
      · let vm : Fin (2 * p + 1) := ⟨m, by omega⟩
        have hsub : ∀ v : Fin (2 * p + 1), v ≠ 0 → v ≠ vm →
            fmtLabelMat p i f u v = .const 0 := by
          intro v hv0 hvm
          have hv0' : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
          have hvm' : v.val ≠ m := fun h => hvm (Fin.ext (by simpa [vm] using h))
          dsimp only [fmtLabelMat, Matrix.of_apply]
          have h0 : ¬ (u.val = 0 ∧ v.val = 0) := by omega
          have h1 : ¬ (u.val < m ∧ u.val + v.val = m) := by omega
          simp only [← hm_def, h0, h1, ↓reduceIte]
        calc (∑ v : Fin (2 * p + 1), if fmtLabelMat p i f u v = .const 0 then 0 else 1)
            ≤ ∑ v : Fin (2 * p + 1), ((if v = 0 then 1 else 0) + (if v = vm then 1 else 0)) := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hv0 : v = 0
              · simp only [hv0, ↓reduceIte]; split_ifs <;> omega
              · by_cases hvm : v = vm
                · simp only [hvm, ↓reduceIte]; split_ifs <;> omega
                · simp [hsub v hv0 hvm]
          _ = (∑ v : Fin (2 * p + 1), if v = 0 then 1 else 0) +
                (∑ v : Fin (2 * p + 1), if v = vm then 1 else 0) := Finset.sum_add_distrib
          _ = 1 + 1 := by simp
          _ = (if u.val = 0 then 1 else 0) + (if u.val < m then 1 else 0) := by simp [hu0, hm0]
      · have hsub : ∀ v : Fin (2 * p + 1), v ≠ 0 → fmtLabelMat p i f u v = .const 0 := by
          intro v hv0
          have hv0' : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
          dsimp only [fmtLabelMat, Matrix.of_apply]
          have h0 : ¬ (u.val = 0 ∧ v.val = 0) := by omega
          have h1 : ¬ (u.val < m ∧ u.val + v.val = m) := by omega
          simp only [← hm_def, h0, h1, ↓reduceIte]
        calc (∑ v : Fin (2 * p + 1), if fmtLabelMat p i f u v = .const 0 then 0 else 1)
            ≤ ∑ v : Fin (2 * p + 1), if v = 0 then 1 else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hv0 : v = 0
              · simp only [hv0, ↓reduceIte]; split_ifs <;> omega
              · simp [hsub v hv0]
          _ = 1 := by simp
          _ = (if u.val = 0 then 1 else 0) + (if u.val < m then 1 else 0) := by
              simp [hu0, show ¬ (0 < m) from hm0]
    · by_cases hum : u.val < m
      · let vu : Fin (2 * p + 1) := ⟨m - u.val, by omega⟩
        have hsub : ∀ v : Fin (2 * p + 1), v ≠ vu → fmtLabelMat p i f u v = .const 0 := by
          intro v hvu
          have hvu' : v.val ≠ m - u.val := fun h => hvu (Fin.ext (by simpa [vu] using h))
          dsimp only [fmtLabelMat, Matrix.of_apply]
          have h0 : ¬ (u.val = 0 ∧ v.val = 0) := by omega
          have h1 : ¬ (u.val < m ∧ u.val + v.val = m) := by omega
          simp only [← hm_def, h0, h1, ↓reduceIte]
        calc (∑ v : Fin (2 * p + 1), if fmtLabelMat p i f u v = .const 0 then 0 else 1)
            ≤ ∑ v : Fin (2 * p + 1), if v = vu then 1 else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hvu : v = vu
              · simp only [hvu, ↓reduceIte]; split_ifs <;> omega
              · simp [hsub v hvu]
          _ = 1 := by simp
          _ = (if u.val = 0 then 1 else 0) + (if u.val < m then 1 else 0) := by simp [hu0, hum]
      · have hzero : ∀ v : Fin (2 * p + 1), fmtLabelMat p i f u v = .const 0 := fun v => by
          dsimp only [fmtLabelMat, Matrix.of_apply]
          have h0 : ¬ (u.val = 0 ∧ v.val = 0) := by omega
          have h1 : ¬ (u.val < m ∧ u.val + v.val = m) := by omega
          simp only [← hm_def, h0, h1, ↓reduceIte]
        simp [hzero]
  calc (∑ u : Fin (2 * p + 1), ∑ v : Fin (2 * p + 1),
          if fmtLabelMat p i f u v = .const 0 then 0 else 1)
      ≤ ∑ u : Fin (2 * p + 1), ((if u.val = 0 then 1 else 0) + (if u.val < m then 1 else 0)) :=
        Finset.sum_le_sum fun u _ => hrow u
    _ = (∑ u : Fin (2 * p + 1), if u.val = 0 then 1 else 0) +
          (∑ u : Fin (2 * p + 1), if u.val < m then 1 else 0) := Finset.sum_add_distrib
    _ ≤ 1 + m := by
        have h1 : (∑ u : Fin (2 * p + 1), if u.val = 0 then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single (0 : Fin (2 * p + 1))]
          · rfl
          · intro u _ hu0
            have hu0' : u.val ≠ 0 := fun h => hu0 (Fin.ext h)
            simp [hu0']
          · simp
        have h2 : (∑ u : Fin (2 * p + 1), if u.val < m then 1 else 0) ≤ m := by
          have hcard : (Finset.univ.filter fun u : Fin (2 * p + 1) => u.val < m).card ≤ m := by
            calc (Finset.univ.filter fun u : Fin (2 * p + 1) => u.val < m).card
                = ((Finset.univ.filter fun u : Fin (2 * p + 1) => u.val < m).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.range m).card := Finset.card_le_card fun k hk => by
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
              _ = m := Finset.card_range m
          simpa [Finset.sum_boole] using hcard
        omega
    _ ≤ 2 * p + 1 := by omega

private theorem layerNonZero_diagZeroLabelMat {K : Type*} [CommSemiring K] {n : ℕ}
    (p : ℕ) (l : WeakestLabel K n) :
    layerNonZero (diagZeroLabelMat p l) ≤ 2 * p + 1 := by
  classical
  unfold layerNonZero
  calc (∑ u : Fin (2 * p + 1), ∑ v : Fin (2 * p + 1),
          if diagZeroLabelMat p l u v = .const 0 then 0 else 1)
      ≤ ∑ u : Fin (2 * p + 1), (1 : ℕ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        calc (∑ v : Fin (2 * p + 1), if diagZeroLabelMat p l u v = .const 0 then 0 else 1)
            ≤ ∑ v : Fin (2 * p + 1), if u = v then 1 else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases huv : u = v
              · simp only [huv, ↓reduceIte]; split_ifs <;> omega
              · simp [diagZeroLabelMat, huv]
          _ = 1 := by simp
    _ = 2 * p + 1 := by simp

private theorem layerNonZero_mulColPermMat {K : Type*} [CommSemiring K] {n : ℕ}
    (p i : ℕ) :
    layerNonZero (mulColPermMat (K := K) (n := n) p i) ≤ 2 * p + 1 := by
  classical
  unfold layerNonZero
  calc (∑ u : Fin (2 * p + 1), ∑ v : Fin (2 * p + 1),
          if mulColPermMat (K := K) (n := n) p i u v = .const 0 then 0 else 1)
      ≤ ∑ u : Fin (2 * p + 1), (1 : ℕ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        calc (∑ v : Fin (2 * p + 1),
                if mulColPermMat (K := K) (n := n) p i u v = .const 0 then 0 else 1)
            ≤ ∑ v : Fin (2 * p + 1), if mulColPerm i u = v then 1 else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases h : mulColPerm i u = v
              · simp only [h, ↓reduceIte]; split_ifs <;> omega
              · simp [mulColPermMat, h]
          _ = 1 := by simp
    _ = 2 * p + 1 := by simp

private theorem layerNonZero_addColTransformMat {K : Type*} [CommSemiring K] {n : ℕ}
    (p i : ℕ) :
    layerNonZero (addColTransformMat (K := K) (n := n) p i) ≤ 2 * p + 1 := by
  classical
  unfold layerNonZero
  calc (∑ u : Fin (2 * p + 1), ∑ v : Fin (2 * p + 1),
          if addColTransformMat (K := K) (n := n) p i u v = .const 0 then 0 else 1)
      ≤ ∑ u : Fin (2 * p + 1), (1 : ℕ) := by
        refine Finset.sum_le_sum fun u _ => ?_
        let vu : Fin (2 * p + 1) :=
          if u.val = 0 then 0 else if u.val = 1 then 0 else ⟨u.val - 1, by omega⟩
        calc (∑ v : Fin (2 * p + 1),
                if addColTransformMat (K := K) (n := n) p i u v = .const 0 then 0 else 1)
            ≤ ∑ v : Fin (2 * p + 1), if v = vu then 1 else 0 := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases h : v = vu
              · simp only [h, ↓reduceIte]; split_ifs <;> omega
              · have hz : addColTransformMat (K := K) (n := n) p i u v = .const 0 := by
                  have hval : v.val ≠ vu.val := fun hv => h (Fin.ext hv)
                  dsimp only [addColTransformMat, Matrix.of_apply]
                  split_ifs with h1 h2 h3
                  · exfalso; apply hval; simp [vu, h1.1, h1.2]
                  · exfalso; apply hval; simp [vu, h2.1, h2.2]
                  · exfalso; apply hval
                    have hu0 : u.val ≠ 0 := by omega
                    have hu1 : u.val ≠ 1 := by omega
                    simp [vu, hu0, hu1, h3.2.2]
                  · rfl
                simp [hz]
          _ = 1 := by simp
    _ = 2 * p + 1 := by simp

private theorem layerNonZero_transpose {K : Type*} [CommSemiring K] {n w : ℕ}
    (M : Matrix (Fin w) (Fin w) (WeakestLabel K n)) :
    layerNonZero Mᵀ = layerNonZero M := by
  classical
  unfold layerNonZero
  rw [Finset.sum_comm]
  rfl

private theorem layerNonZero_rowPerm {K : Type*} [CommSemiring K] {n : ℕ} (p i : ℕ)
    (M : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n)) :
    layerNonZero (Matrix.of fun u v => M (addRowPerm i u) v) = layerNonZero M := by
  classical
  unfold layerNonZero
  let e : Fin (2 * p + 1) ≃ Fin (2 * p + 1) :=
    (addRowPerm_involutive (p := p) i).toPerm (addRowPerm i)
  exact Fintype.sum_equiv e _ _ fun u => rfl

private theorem list_prod_reverse_transpose {K : Type*} [CommSemiring K] {w : ℕ}
    (L : List (Matrix (Fin w) (Fin w) K)) :
    (L.reverse.map Matrix.transpose).prod = L.prodᵀ := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, List.prod_cons, Matrix.transpose_mul]

private theorem evalMatW_transpose {K : Type*} {n w : ℕ}
    (x : Fin n → K) (M : Matrix (Fin w) (Fin w) (WeakestLabel K n)) :
    evalMatW x Mᵀ = (evalMatW x M)ᵀ := by
  ext u v
  simp [evalMatW]

private theorem evalMatW_mulColPermMat {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin n → K) (p i : ℕ) :
    evalMatW x (mulColPermMat (K := K) (n := n) p i) =
      Matrix.of fun u v : Fin (2 * p + 1) => if mulColPerm i u = v then (1 : K) else 0 := by
  ext u v
  simp only [evalMatW, mulColPermMat, Matrix.of_apply]
  split_ifs <;> simp

private theorem evalMatW_addColTransformMat {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin n → K) (p i : ℕ) :
    evalMatW x (addColTransformMat (K := K) (n := n) p i) =
      Matrix.of fun u v : Fin (2 * p + 1) =>
        let m := 2 * p + 1 - i
        if u.val = 0 ∧ v.val = 0 then (1 : K)
        else if u.val = 1 ∧ v.val = 0 then 1
        else if 2 ≤ u.val ∧ u.val ≤ m + 1 ∧ v.val = u.val - 1 then 1
        else 0 := by
  ext u v
  simp only [evalMatW, addColTransformMat, Matrix.of_apply]
  split_ifs <;> simp

private theorem evalMatW_rowPerm_list {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Fin n → K) (p i : ℕ)
    (mc : List (Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n)))
    (hne : mc ≠ []) :
    let P_row : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) K :=
      Matrix.of fun u v => if addRowPerm i u = v then 1 else 0
    let mc_perm := match mc with
      | [] => []
      | m₀ :: ms => (Matrix.of fun u v => m₀ (addRowPerm i u) v) :: ms
    (mc_perm.map (evalMatW x)).prod = P_row * (mc.map (evalMatW x)).prod := by
  cases mc with
  | nil => exact absurd rfl hne
  | cons m₀ ms =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    congr 1
    ext u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (addRowPerm i u)]
    · simp [evalMatW]
    · intro k _ hku
      simp [hku.symm]
    · simp

private theorem compileAlt_spec {K : Type*} [CommSemiring K] {n : ℕ} (p : ℕ) (hp : 1 ≤ p)
    {d : ℕ} {F : AltFormula K n} (hF : AltFormula.IsAltLevel d F)
    (hd1 : 1 ≤ d) (hdp : d ≤ 2 * p) :
    (compileAlt p d F).length ≤ 2 * F.size - 1 ∧
    (compileAlt p d F) ≠ [] ∧
    (∀ M ∈ compileAlt p d F, layerNonZero M ≤ 2 * p + 1) ∧
    ∀ x : Fin n → K,
      ((compileAlt p d F).map (evalMatW x)).prod = fmtMat p d (F.eval x) := by
  induction hF with
  | leaf l => omega
  | @prod k cs hcs ih =>
    cases k with
    | zero =>
      have hlen : (compileAlt p 1 (.prod cs)).length ≤ 2 * (AltFormula.prod cs).size - 1 := by
        have hsum_ge : ∀ ls : List (AltFormula K n),
            ls.length ≤ (ls.map AltFormula.size).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons c ls' ihc =>
            have hpos := AltFormula.size_pos c
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
        have := hsum_ge cs
        simp only [compileAlt, List.length_append, List.length_cons, List.length_nil,
          List.length_map, AltFormula.size_prod]
        omega
      refine ⟨hlen, by simp [compileAlt], ?_, ?_⟩
      · intro M hM
        simp only [compileAlt, List.mem_append, List.mem_singleton, List.mem_map] at hM
        rcases hM with rfl | ⟨c, _, rfl⟩
        · exact layerNonZero_fmtLabelMat p 1 le_rfl (.const 1)
        · cases c <;> exact layerNonZero_diagZeroLabelMat p _
      · intro x
        have hfold : ∀ (ls : List (AltFormula K n))
            (_ : ∀ c ∈ ls, AltFormula.IsAltLevel 0 c) (acc : K),
            fmtMat p 1 acc *
              ((ls.map fun c => match c with
                | .leaf l => diagZeroLabelMat p l
                | _ => diagZeroLabelMat p (.const 0)).map (evalMatW x)).prod =
              fmtMat p 1 (acc * (ls.map fun c => c.eval x).prod) := by
          intro ls hls
          induction ls with
          | nil => intro acc; simp
          | cons c ls ihls =>
            intro acc
            have hc0 : AltFormula.IsAltLevel 0 c := hls c (by simp)
            cases hc0 with
            | leaf l =>
              simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
              rw [fmtMat_one_mul_diagZero hp x acc l]
              rw [ihls (fun c' hc' => hls c' (by simp [hc'])) (acc * l.eval x)]
              simp [mul_assoc]
        simp only [compileAlt, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, evalMatW_fmtLabelMat, WeakestLabel.eval_const]
        simpa using hfold cs hcs 1
    | succ k' =>
      set d' := 2 * k' + 1 with hd'_def
      have heq_lvl : 2 * (k' + 1) + 1 = d' + 2 := by omega
      have heq_child : 2 * (k' + 1) = d' + 1 := by omega
      rw [heq_lvl] at hdp ⊢
      have hih_c : ∀ c ∈ cs,
          (compileAlt p (d' + 1) c).length ≤ 2 * c.size - 1 ∧
          compileAlt p (d' + 1) c ≠ [] ∧
          (∀ M ∈ compileAlt p (d' + 1) c, layerNonZero M ≤ 2 * p + 1) ∧
          ∀ x : Fin n → K,
            ((compileAlt p (d' + 1) c).map (evalMatW x)).prod =
              fmtMat p (d' + 1) (c.eval x) := fun c hc => by
        rw [← heq_child]
        exact ih c hc (by omega) (by omega)
      let step : AltFormula K n →
          List (Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n)) := fun c =>
        [mulColPermMat p (d' + 2)] ++ (compileAlt p (d' + 1) c).reverse.map Matrix.transpose
      have hcompile : compileAlt p (d' + 2) (.prod cs) =
          [fmtLabelMat p (d' + 2) (.const 1)] ++ cs.flatMap step := by
        simp [compileAlt, step]
      have hstep_len : ∀ c ∈ cs, (step c).length ≤ 2 * c.size := by
        intro c hc
        obtain ⟨hl, _, _, _⟩ := hih_c c hc
        have hpos := AltFormula.size_pos c
        simp only [step, List.length_append, List.length_singleton, List.length_map,
          List.length_reverse]
        omega
      have hflat_len : (cs.flatMap step).length ≤ 2 * (cs.map AltFormula.size).sum := by
        have hgen : ∀ ls : List (AltFormula K n),
            (∀ c ∈ ls, (step c).length ≤ 2 * c.size) →
            (ls.flatMap step).length ≤ 2 * (ls.map AltFormula.size).sum := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons c ls ihls =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
            have h1 := hls c (by simp)
            have h2 := ihls fun c' hc' => hls c' (by simp [hc'])
            omega
        exact hgen cs hstep_len
      rw [hcompile]
      refine ⟨?_, by simp, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, AltFormula.size_prod]
        omega
      · intro M hM
        simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hM
        rcases hM with rfl | ⟨c, hc, hMc⟩
        · exact layerNonZero_fmtLabelMat p (d' + 2) (by omega) (.const 1)
        · obtain ⟨_, _, hnz, _⟩ := hih_c c hc
          simp only [step, List.mem_append, List.mem_singleton, List.mem_map,
            List.mem_reverse] at hMc
          rcases hMc with rfl | ⟨M', hM', rfl⟩
          · exact layerNonZero_mulColPermMat p (d' + 2)
          · rw [layerNonZero_transpose]
            exact hnz M' hM'
      · intro x
        have hfold : ∀ (ls : List (AltFormula K n)),
            (∀ c ∈ ls, ((compileAlt p (d' + 1) c).map (evalMatW x)).prod =
              fmtMat p (d' + 1) (c.eval x)) →
            ∀ acc : K,
              fmtMat p (d' + 2) acc * ((ls.flatMap step).map (evalMatW x)).prod =
                fmtMat p (d' + 2) (acc * (ls.map fun c => c.eval x).prod) := by
          intro ls hls
          induction ls with
          | nil => intro acc; simp
          | cons c ls ihls =>
            intro acc
            have hev_c := hls c (by simp)
            simp only [List.flatMap_cons, List.map_append, List.prod_append, ← Matrix.mul_assoc]
            have hrev_ev :
                (((compileAlt p (d' + 1) c).reverse.map Matrix.transpose).map
                  (evalMatW x)).prod = (fmtMat p (d' + 1) (c.eval x))ᵀ := by
              rw [List.map_map]
              have hcomp : (evalMatW (w := 2 * p + 1) x ∘ Matrix.transpose) =
                  (Matrix.transpose ∘ evalMatW (w := 2 * p + 1) x) := by
                funext M; exact evalMatW_transpose x M
              have hmr : List.map (evalMatW (w := 2 * p + 1) x) (compileAlt p (d' + 1) c).reverse =
                  (List.map (evalMatW (w := 2 * p + 1) x) (compileAlt p (d' + 1) c)).reverse :=
                List.map_reverse
              rw [hcomp, ← List.map_map, hmr, list_prod_reverse_transpose, hev_c]
            have hmul_step :
                fmtMat p (d' + 2) acc * ((step c).map (evalMatW x)).prod =
                  fmtMat p (d' + 2) (acc * c.eval x) := by
              simp only [step, List.map_append, List.prod_append, List.map_singleton,
                List.prod_singleton, ← Matrix.mul_assoc]
              rw [evalMatW_mulColPermMat, hrev_ev]
              exact fmtMat_mul_fmtMat_prev p (d' + 2) (by omega) hdp acc (c.eval x)
            rw [hmul_step, ihls (fun c' hc' => hls c' (by simp [hc'])) (acc * c.eval x)]
            simp [mul_assoc]
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          evalMatW_fmtLabelMat, WeakestLabel.eval_const]
        simpa using hfold cs (fun c hc => (hih_c c hc).2.2.2 x) 1
  | @sum k cs hcs ih =>
    set d' := 2 * k with hd'_def
    have hih_c : ∀ c ∈ cs,
        (compileAlt p (d' + 1) c).length ≤ 2 * c.size - 1 ∧
        compileAlt p (d' + 1) c ≠ [] ∧
        (∀ M ∈ compileAlt p (d' + 1) c, layerNonZero M ≤ 2 * p + 1) ∧
        ∀ x : Fin n → K,
          ((compileAlt p (d' + 1) c).map (evalMatW x)).prod =
            fmtMat p (d' + 1) (c.eval x) := fun c hc =>
      ih c hc (by omega) (by omega)
    let step : AltFormula K n →
        List (Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) (WeakestLabel K n)) := fun c =>
      let mc := compileAlt p (d' + 1) c
      let mc_perm := match mc with
        | [] => []
        | m₀ :: ms => (Matrix.of fun u v => m₀ (addRowPerm (d' + 2) u) v) :: ms
      mc_perm ++ [addColTransformMat p (d' + 2)]
    have hcompile : compileAlt p (d' + 2) (.sum cs) =
        [fmtLabelMat p (d' + 2) (.const 0)] ++ cs.flatMap step := by
      simp [compileAlt, step]
    have hstep_len : ∀ c ∈ cs, (step c).length ≤ 2 * c.size := by
      intro c hc
      obtain ⟨hl, _, _, _⟩ := hih_c c hc
      have hpos := AltFormula.size_pos c
      have hperm_len : (match compileAlt p (d' + 1) c with
          | [] => []
          | m₀ :: ms => (Matrix.of fun u v => m₀ (addRowPerm (d' + 2) u) v) :: ms).length =
          (compileAlt p (d' + 1) c).length := by
        cases compileAlt p (d' + 1) c <;> simp
      simp only [step, List.length_append, List.length_singleton, hperm_len]
      omega
    have hflat_len : (cs.flatMap step).length ≤ 2 * (cs.map AltFormula.size).sum := by
      have hgen : ∀ ls : List (AltFormula K n),
          (∀ c ∈ ls, (step c).length ≤ 2 * c.size) →
          (ls.flatMap step).length ≤ 2 * (ls.map AltFormula.size).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons c ls ihls =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
          have h1 := hls c (by simp)
          have h2 := ihls fun c' hc' => hls c' (by simp [hc'])
          omega
      exact hgen cs hstep_len
    rw [hcompile]
    refine ⟨?_, by simp, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, AltFormula.size_sum]
      omega
    · intro M hM
      simp only [List.mem_append, List.mem_singleton, List.mem_flatMap] at hM
      rcases hM with rfl | ⟨c, hc, hMc⟩
      · exact layerNonZero_fmtLabelMat p (d' + 2) (by omega) (.const 0)
      · obtain ⟨_, _, hnz, _⟩ := hih_c c hc
        simp only [step, List.mem_append, List.mem_singleton] at hMc
        rcases hMc with hMp | rfl
        · cases hmc : compileAlt p (d' + 1) c with
          | nil => simp [hmc] at hMp
          | cons m₀ ms =>
            simp only [hmc, List.mem_cons] at hMp
            rcases hMp with rfl | hms
            · rw [layerNonZero_rowPerm]
              exact hnz m₀ (by simp [hmc])
            · exact hnz M (by simp [hmc, hms])
        · exact layerNonZero_addColTransformMat p (d' + 2)
    · intro x
      have hfold : ∀ (ls : List (AltFormula K n)),
          (∀ c ∈ ls, compileAlt p (d' + 1) c ≠ [] ∧
            ((compileAlt p (d' + 1) c).map (evalMatW x)).prod =
              fmtMat p (d' + 1) (c.eval x)) →
          ∀ acc : K,
            fmtMat p (d' + 2) acc * ((ls.flatMap step).map (evalMatW x)).prod =
              fmtMat p (d' + 2) (acc + (ls.map fun c => c.eval x).sum) := by
        intro ls hls
        induction ls with
        | nil => intro acc; simp
        | cons c ls ihls =>
          intro acc
          obtain ⟨hne_c, hev_c⟩ := hls c (by simp)
          simp only [List.flatMap_cons, List.map_append, List.prod_append, ← Matrix.mul_assoc]
          have hstep_ev : (step c |>.map (evalMatW x)).prod =
              (Matrix.of fun u v : Fin (2 * p + 1) =>
                if addRowPerm (d' + 2) u = v then (1 : K) else 0) *
              fmtMat p (d' + 1) (c.eval x) *
              (Matrix.of fun u v : Fin (2 * p + 1) =>
                let m := 2 * p + 1 - (d' + 2)
                if u.val = 0 ∧ v.val = 0 then (1 : K)
                else if u.val = 1 ∧ v.val = 0 then 1
                else if 2 ≤ u.val ∧ u.val ≤ m + 1 ∧ v.val = u.val - 1 then 1
                else 0) := by
            simp only [step, List.map_append, List.prod_append, List.map_singleton,
              List.prod_singleton]
            rw [evalMatW_rowPerm_list x p (d' + 2) _ hne_c, hev_c,
              evalMatW_addColTransformMat]
          have hmul_step :
              fmtMat p (d' + 2) acc * ((step c).map (evalMatW x)).prod =
                fmtMat p (d' + 2) (acc + c.eval x) := by
            rw [hstep_ev]
            exact fmtMat_add_transform p (d' + 2) (by omega) hdp acc (c.eval x)
          rw [hmul_step, ihls (fun c' hc' => hls c' (by simp [hc'])) (acc + c.eval x)]
          simp [add_assoc]
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        evalMatW_fmtLabelMat, WeakestLabel.eval_const]
      simpa using hfold cs (fun c hc => ⟨(hih_c c hc).2.1, (hih_c c hc).2.2.2 x⟩) 0

/-- **Theorem 4** (`§5`, generic over any commutative semiring `K`): any depth-`2p` alternating
`⊕ ⊗ ... ⊕ ⊗` formula `F` (`p ≥ 1`) of size `s` can be simulated by a weakest width-`(2p + 1)`
ABP `Γ` with at most `2 * s - 1` layers and at most `(2 * p + 1) * (2 * s - 1)` non-`∞` edges
(`O(p · s)`). -/
theorem thm4_altFormula_to_abp {K : Type*} [CommSemiring K] {n : ℕ}
    (p : ℕ) (hp : 1 ≤ p) (F : AltFormula K n) (hF : AltFormula.IsAltLevel (2 * p) F) :
    ∃ Γ : WeakestABP K n (2 * p + 1),
      Γ.layers ≤ 2 * F.size - 1 ∧
      Γ.edgeCount ≤ (2 * p + 1) * (2 * F.size - 1) ∧
      ∀ x : Fin n → K, Γ.eval x = F.eval x := by
  classical
  obtain ⟨hlen, _, hnz, heval⟩ := compileAlt_spec p hp hF (by omega) le_rfl
  let mats := compileAlt p (2 * p) F
  let Γ : WeakestABP K n (2 * p + 1) :=
    ⟨mats.length, fun k => mats[k.val], 0, 0⟩
  refine ⟨Γ, hlen, ?_, fun x => ?_⟩
  · rw [WeakestABP.edgeCount_eq]
    have hle : ∀ k : Fin Γ.layers,
        (∑ u : Fin (2 * p + 1), ∑ v : Fin (2 * p + 1),
          if Γ.edge k u v = .const 0 then 0 else 1) ≤ 2 * p + 1 := fun k => by
      have hk := hnz (mats[k.val]) (List.getElem_mem k.isLt)
      unfold layerNonZero at hk
      convert hk
    calc (∑ k : Fin Γ.layers, ∑ u : Fin (2 * p + 1), ∑ v : Fin (2 * p + 1),
            if Γ.edge k u v = .const 0 then 0 else 1)
        ≤ ∑ _k : Fin Γ.layers, (2 * p + 1) := Finset.sum_le_sum fun k _ => hle k
      _ = Γ.layers * (2 * p + 1) := by simp
      _ = (2 * p + 1) * mats.length := Nat.mul_comm _ _
      _ ≤ (2 * p + 1) * (2 * F.size - 1) := Nat.mul_le_mul_left _ hlen
  · rw [WeakestABP.eval_eq]
    have hofFn : List.ofFn (Γ.layerEvalMatrix x) = mats.map (evalMatW x) := by
      apply List.ext_getElem (by simp [Γ])
      intro i hi1 hi2
      ext u v
      simp [Γ, WeakestABP.layerEvalMatrix_apply, evalMatW]
    rw [hofFn, heval x]
    simp [fmtMat, Γ]

/-- **Theorem 4** over `R` (`MinPlusReal`). -/
theorem thm4_altFormula_to_abp_real {n : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (F : AltFormula MinPlusReal n) (hF : AltFormula.IsAltLevel (2 * p) F) :
    ∃ Γ : WeakestABP MinPlusReal n (2 * p + 1),
      Γ.layers ≤ 2 * F.size - 1 ∧
      Γ.edgeCount ≤ (2 * p + 1) * (2 * F.size - 1) ∧
      ∀ x : Fin n → MinPlusReal, Γ.eval x = F.eval x :=
  thm4_altFormula_to_abp p hp F hF

/-- **Theorem 4** over `R⁺` (`MinPlusNNReal`). -/
theorem thm4_altFormula_to_abp_nnreal {n : ℕ} (p : ℕ) (hp : 1 ≤ p)
    (F : AltFormula MinPlusNNReal n) (hF : AltFormula.IsAltLevel (2 * p) F) :
    ∃ Γ : WeakestABP MinPlusNNReal n (2 * p + 1),
      Γ.layers ≤ 2 * F.size - 1 ∧
      Γ.edgeCount ≤ (2 * p + 1) * (2 * F.size - 1) ∧
      ∀ x : Fin n → MinPlusNNReal, Γ.eval x = F.eval x :=
  thm4_altFormula_to_abp p hp F hF

end Compiler

section WidthReduction

private def sliceProd {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (x : Fin n → K) (a b : ℕ) : Matrix (Fin w) (Fin w) K :=
  (((List.ofFn (Γ.layerEvalMatrix x)).drop a).take (b - a)).prod

private theorem sliceProd_self {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (x : Fin n → K) (a : ℕ) :
    sliceProd Γ x a a = 1 := by
  simp [sliceProd]

private theorem sliceProd_succ {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (x : Fin n → K) (a : ℕ) (ha : a < Γ.layers) :
    sliceProd Γ x a (a + 1) = Γ.layerEvalMatrix x ⟨a, ha⟩ := by
  unfold sliceProd
  have hlen : a < (List.ofFn (Γ.layerEvalMatrix x)).length := by simp [ha]
  have htake : ((List.ofFn (Γ.layerEvalMatrix x)).drop a).take (a + 1 - a) =
      [Γ.layerEvalMatrix x ⟨a, ha⟩] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_singleton]
      omega
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp only [List.length_singleton] at hi2; omega
      subst hi0
      simp
  rw [htake, List.prod_singleton]

private theorem sliceProd_mul {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (x : Fin n → K) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ Γ.layers) :
    sliceProd Γ x a c * sliceProd Γ x c b = sliceProd Γ x a b := by
  unfold sliceProd
  rw [← List.prod_append]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i hi1 hi2
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hi2
    rw [List.getElem_append]
    by_cases hlt : i < (((List.ofFn (Γ.layerEvalMatrix x)).drop a).take (c - a)).length
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hlen1 : (((List.ofFn (Γ.layerEvalMatrix x)).drop a).take (c - a)).length = c - a := by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, hlen1]
      congr 1
      ext
      dsimp only
      omega

private theorem sliceProd_full {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (x : Fin n → K) :
    sliceProd Γ x 0 Γ.layers = (List.ofFn (Γ.layerEvalMatrix x)).prod := by
  simp [sliceProd, List.take_of_length_le]

private theorem sliceProd_partition {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (x : Fin n → K) {r : ℕ} (t : Fin (r + 1) → ℕ)
    (hmono : ∀ j : Fin r, t j.castSucc ≤ t j.succ) (hb : t (Fin.last r) ≤ Γ.layers) :
    (List.ofFn fun j : Fin r => sliceProd Γ x (t j.castSucc) (t j.succ)).prod =
      sliceProd Γ x (t 0) (t (Fin.last r)) := by
  induction r with
  | zero =>
    simp [sliceProd_self]
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have hmono' : ∀ j : Fin r, t j.castSucc.succ ≤ t j.succ.succ := fun j => by
      simpa only [Fin.succ_castSucc] using hmono j.succ
    have hrec := ih (fun j => t j.succ) hmono' hb
    simp only [Fin.succ_castSucc] at hrec ⊢
    rw [hrec]
    have h01 : t 0 ≤ t 1 := hmono 0
    have h1last : t 1 ≤ t (Fin.last (r + 1)) := by
      have hgen : ∀ k : ℕ, (hk : k ≤ r) → t 1 ≤ t ⟨k + 1, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ihk =>
          intro hk
          exact le_trans (ihk (by omega)) (hmono ⟨k + 1, by omega⟩)
      exact hgen r le_rfl
    exact sliceProd_mul Γ x h01 h1last hb

private def mkPath {w r : ℕ} (hr : 1 ≤ r) (u v : Fin w) (mid : Fin (r - 1) → Fin w) :
    Fin (r + 1) → Fin w := fun i =>
  if h0 : i.val = 0 then u
  else if h : i.val < r then mid ⟨i.val - 1, by omega⟩
  else v

private def pathEquiv {w r : ℕ} (hr : 1 ≤ r) (u v : Fin w) :
    (Fin (r - 1) → Fin w) ≃ {p : Fin (r + 1) → Fin w // p 0 = u ∧ p (Fin.last r) = v} where
  toFun mid := ⟨mkPath hr u v mid, by simp [mkPath], by
    dsimp only [mkPath]
    have hne : r ≠ 0 := by omega
    simp [hne]⟩
  invFun p j := p.1 ⟨j.val + 1, by omega⟩
  left_inv mid := by
    funext j
    simp only [mkPath]
    have h2 : j.val + 1 < r := by omega
    simp [h2]
  right_inv p := by
    apply Subtype.ext
    funext i
    dsimp only [mkPath]
    split_ifs with h0 hlt
    · have : i = 0 := Fin.ext h0
      rw [this, p.2.1]
    · refine congrArg p.1 (Fin.ext ?_)
      dsimp only
      omega
    · have : i = Fin.last r := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      rw [this, p.2.2]

/-- Recursive `r`-way divide-and-conquer shortest-path DP producing a level-`2k` alternating formula
for entry `(u, v)` of the product of layers `[a, b)` of `Γ` (`b - a ≤ r ^ k`). -/
private def dpFormula {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (r : ℕ) (hr : 2 ≤ r) :
    (k : ℕ) → (a b : ℕ) → a ≤ b → b ≤ Γ.layers → b - a ≤ r ^ k → Fin w → Fin w →
      AltFormula K n
  | 0, a, b, hab, hb, hspan, u, v =>
    if h : a = b then
      .leaf (if u = v then .const 1 else .const 0)
    else
      .leaf (Γ.edge ⟨a, by omega⟩ u v)
  | k + 1, a, b, hab, hb, hspan, u, v =>
    let t : Fin (r + 1) → ℕ := fun j => min b (a + j.val * r ^ k)
    .sum (List.ofFn fun idx : Fin (w ^ (r - 1)) =>
      let mid : Fin (r - 1) → Fin w := finFunctionFinEquiv.symm idx
      let p : Fin (r + 1) → Fin w := mkPath (by omega) u v mid
      .prod (List.ofFn fun j : Fin r =>
        dpFormula Γ r hr k (t j.castSucc) (t j.succ)
          (by
            dsimp only [t]
            exact min_le_min_left b (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)) a))
          (min_le_left b _ |>.trans hb)
          (by
            dsimp only [t]
            have hstep : a + (j.val + 1) * r ^ k = a + j.val * r ^ k + r ^ k := by
              rw [Nat.add_mul, one_mul, Nat.add_assoc]
            simp only [Fin.val_castSucc, Fin.val_succ, hstep]
            omega)
          (p j.castSucc) (p j.succ)))

private theorem dpFormula_isAltLevel {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (r : ℕ) (hr : 2 ≤ r) :
    ∀ (k a b : ℕ) (hab : a ≤ b) (hb : b ≤ Γ.layers) (hspan : b - a ≤ r ^ k) (u v : Fin w),
      AltFormula.IsAltLevel (2 * k) (dpFormula Γ r hr k a b hab hb hspan u v) := by
  intro k
  induction k with
  | zero =>
    intro a b hab hb hspan u v
    dsimp only [dpFormula]
    split_ifs <;> exact AltFormula.IsAltLevel.leaf _
  | succ k ih =>
    intro a b hab hb hspan u v
    dsimp only [dpFormula]
    apply AltFormula.IsAltLevel.sum
    intro c hc
    rw [List.mem_ofFn] at hc
    obtain ⟨idx, rfl⟩ := hc
    apply AltFormula.IsAltLevel.prod
    intro c' hc'
    rw [List.mem_ofFn] at hc'
    obtain ⟨j, rfl⟩ := hc'
    exact ih _ _ _ _ _ _ _

private theorem dpFormula_size {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (hw : 1 ≤ w) (r : ℕ) (hr : 2 ≤ r) :
    ∀ (k a b : ℕ) (hab : a ≤ b) (hb : b ≤ Γ.layers) (hspan : b - a ≤ r ^ k) (u v : Fin w),
      (dpFormula Γ r hr k a b hab hb hspan u v).size ≤ (3 * r * w ^ (r - 1)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro a b hab hb hspan u v
    dsimp only [dpFormula]
    split_ifs <;> simp
  | succ k ih =>
    intro a b hab hb hspan u v
    simp only [dpFormula, AltFormula.size_sum, AltFormula.size_prod, Function.comp_apply,
      List.map_ofFn, List.sum_ofFn]
    refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum fun idx _ =>
      Nat.add_le_add_left (Finset.sum_le_sum fun j _ => ih _ _ _ _ _ _ _) 1) 1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    set B := (3 * r * w ^ (r - 1)) ^ k
    have hwpow : 1 ≤ w ^ (r - 1) := Nat.one_le_pow _ _ hw
    have hBpos : 1 ≤ B := Nat.one_le_pow k _ (by
      have := Nat.mul_le_mul (show 1 ≤ 3 * r by omega) hwpow
      omega)
    rw [pow_succ']
    change 1 + w ^ (r - 1) * (1 + r * B) ≤ 3 * r * w ^ (r - 1) * B
    have h1 : 1 + r * B ≤ 2 * r * B := by
      have : 1 ≤ r * B := Nat.mul_pos (by omega) hBpos
      nlinarith
    have h2 : w ^ (r - 1) * (1 + r * B) ≤ w ^ (r - 1) * (2 * r * B) :=
      Nat.mul_le_mul_left _ h1
    have h3 : 1 ≤ r * w ^ (r - 1) * B :=
      Nat.mul_pos (Nat.mul_pos (by omega) hwpow) hBpos
    nlinarith

private theorem dpFormula_eval {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (r : ℕ) (hr : 2 ≤ r) (x : Fin n → K) :
    ∀ (k a b : ℕ) (hab : a ≤ b) (hb : b ≤ Γ.layers) (hspan : b - a ≤ r ^ k) (u v : Fin w),
      (dpFormula Γ r hr k a b hab hb hspan u v).eval x = sliceProd Γ x a b u v := by
  intro k
  induction k with
  | zero =>
    intro a b hab hb hspan u v
    dsimp only [dpFormula]
    by_cases h : a = b
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      subst h
      rw [sliceProd_self, Matrix.one_apply, AltFormula.eval_leaf]
      by_cases huv : u = v <;> simp [huv]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hba : b = a + 1 := by simp only [pow_zero] at hspan; omega
      subst hba
      rw [sliceProd_succ Γ x a (by omega)]
      simp [WeakestABP.layerEvalMatrix_apply]
  | succ k ih =>
    intro a b hab hb hspan u v
    simp only [dpFormula, AltFormula.eval_sum, AltFormula.eval_prod, Function.comp_apply,
      List.map_ofFn, List.sum_ofFn, List.prod_ofFn]
    let t : Fin (r + 1) → ℕ := fun j => min b (a + j.val * r ^ k)
    have ht0 : t 0 = a := by simp [t, hab]
    have htr : t (Fin.last r) = b := by
      dsimp only [t]
      rw [min_eq_left]
      simp only [Fin.val_last]
      rw [← pow_succ']
      omega
    have hmono : ∀ j : Fin r, t j.castSucc ≤ t j.succ := fun j => by
      dsimp only [t]
      refine min_le_min_left b (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) a)
      simp only [Fin.val_castSucc, Fin.val_succ]
      exact Nat.le_succ j.val
    have hpart := sliceProd_partition Γ x t hmono (by rw [htr]; exact hb)
    rw [ht0, htr] at hpart
    rw [← hpart, WeakestABP.list_prod_ofFn_apply]
    have hr1 : 1 ≤ r := le_trans (by decide) hr
    let e := finFunctionFinEquiv.symm.trans (pathEquiv (w := w) hr1 u v)
    refine Fintype.sum_equiv e _ _ fun idx => ?_
    refine Finset.prod_congr rfl fun j _ => ?_
    exact ih _ _ _ _ _ _ _

/-- **Corollary 5** (general `p`-level width reduction for ABPs, `§5`): for any `p ≥ 1` and
branching factor `r ≥ 2` with `Γ.layers ≤ r ^ p`, any weakest width-`w` ABP `Γ` can be converted
into an equivalent weakest width-`(2p + 1)` ABP with `≤ 2 * (3 * r * w ^ (r - 1)) ^ p` layers
and `≤ (4 * p + 2) * (3 * r * w ^ (r - 1)) ^ p` non-`∞` edges. -/
theorem cor5_abp_width_reduction {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (p r : ℕ) (hp : 1 ≤ p) (hr : 2 ≤ r) (hL : Γ.layers ≤ r ^ p) :
    ∃ Γ' : WeakestABP K n (2 * p + 1),
      Γ'.layers ≤ 2 * (3 * r * w ^ (r - 1)) ^ p ∧
      Γ'.edgeCount ≤ (4 * p + 2) * (3 * r * w ^ (r - 1)) ^ p ∧
      ∀ x : Fin n → K, Γ'.eval x = Γ.eval x := by
  have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 Γ.src
  let F := dpFormula Γ r hr p 0 Γ.layers (Nat.zero_le _) le_rfl (by simpa using hL)
    Γ.src Γ.snk
  have hF_lvl : AltFormula.IsAltLevel (2 * p) F :=
    dpFormula_isAltLevel Γ r hr p 0 Γ.layers _ _ _ _ _
  have hF_sz : F.size ≤ (3 * r * w ^ (r - 1)) ^ p :=
    dpFormula_size Γ hw r hr p 0 Γ.layers _ _ _ _ _
  obtain ⟨Γ', hL', hE', hEv'⟩ := thm4_altFormula_to_abp p hp F hF_lvl
  refine ⟨Γ', ?_, ?_, fun x => ?_⟩
  · omega
  · calc Γ'.edgeCount
        ≤ (2 * p + 1) * (2 * F.size - 1) := hE'
      _ ≤ (2 * p + 1) * (2 * F.size) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (4 * p + 2) * F.size := by ring
      _ ≤ (4 * p + 2) * (3 * r * w ^ (r - 1)) ^ p := Nat.mul_le_mul_left _ hF_sz
  · rw [hEv' x, dpFormula_eval Γ r hr x, sliceProd_full, WeakestABP.eval_eq]

/-- **Corollary 5** (logarithmic width with quasi-polynomial size blow-up, `§5`): taking
`p = Nat.log 2 Γ.layers + 1` and `r = 2`, any weakest width-`w` ABP `Γ` with `L` layers is
equivalent to a weakest ABP of logarithmic width `2 * Nat.log 2 L + 3` and quasi-polynomial size
`≤ (4 * (Nat.log 2 L + 1) + 2) * (6 * w) ^ (Nat.log 2 L + 1)` edges. -/
theorem cor5_abp_log_width_quasipoly {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) :
    ∃ Γ' : WeakestABP K n (2 * (Nat.log 2 Γ.layers + 1) + 1),
      Γ'.layers ≤ 2 * (6 * w) ^ (Nat.log 2 Γ.layers + 1) ∧
      Γ'.edgeCount ≤ (4 * (Nat.log 2 Γ.layers + 1) + 2) * (6 * w) ^ (Nat.log 2 Γ.layers + 1) ∧
      ∀ x : Fin n → K, Γ'.eval x = Γ.eval x := by
  have hL : Γ.layers ≤ 2 ^ (Nat.log 2 Γ.layers + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by omega) Γ.layers)
  simpa using cor5_abp_width_reduction Γ (Nat.log 2 Γ.layers + 1) 2 (by omega) le_rfl hL

/-- **Corollary 5** (logarithmic width, quasi-polynomial size) over `R` (`MinPlusReal`). -/
theorem cor5_abp_log_width_quasipoly_real {n w : ℕ} (Γ : WeakestABP MinPlusReal n w) :
    ∃ Γ' : WeakestABP MinPlusReal n (2 * (Nat.log 2 Γ.layers + 1) + 1),
      Γ'.layers ≤ 2 * (6 * w) ^ (Nat.log 2 Γ.layers + 1) ∧
      Γ'.edgeCount ≤ (4 * (Nat.log 2 Γ.layers + 1) + 2) * (6 * w) ^ (Nat.log 2 Γ.layers + 1) ∧
      ∀ x : Fin n → MinPlusReal, Γ'.eval x = Γ.eval x :=
  cor5_abp_log_width_quasipoly Γ

/-- **Corollary 5** (logarithmic width, quasi-polynomial size) over `R⁺` (`MinPlusNNReal`). -/
theorem cor5_abp_log_width_quasipoly_nnreal {n w : ℕ} (Γ : WeakestABP MinPlusNNReal n w) :
    ∃ Γ' : WeakestABP MinPlusNNReal n (2 * (Nat.log 2 Γ.layers + 1) + 1),
      Γ'.layers ≤ 2 * (6 * w) ^ (Nat.log 2 Γ.layers + 1) ∧
      Γ'.edgeCount ≤ (4 * (Nat.log 2 Γ.layers + 1) + 2) * (6 * w) ^ (Nat.log 2 Γ.layers + 1) ∧
      ∀ x : Fin n → MinPlusNNReal, Γ'.eval x = Γ.eval x :=
  cor5_abp_log_width_quasipoly Γ

end WidthReduction

end Papers.lipics_icalp_2026_132
