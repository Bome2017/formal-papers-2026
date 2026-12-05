module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Schwiering, Timo Ziegler, Lennart
   Binkowski, Benjamin Sambale, "Exhaustive and feasible parametrisation with applications to
   the travelling salesperson problem", arXiv:2604.24297, https://arxiv.org/abs/2604.24297.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24297.BubbleSort
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Insertion Generating Sequences and the Appending Lemma

This module formalizes Section 5.2 (`subsection:BinaryInsertionSequence`, `main.tex:694-749`)
and the Appendix (`main.tex:824-866`) of Schwiering, Ziegler, Binkowski, and Sambale
(`arXiv:2604.24297`).

## Main definitions

* `Papers.arxiv_2604_24297.binaryShiftCount`: the number of disjoint transpositions
  `min (n - 2^k) (2^k)` in the `k`-th binary shift involution (`main.tex:709, 738`).
* `Papers.arxiv_2604_24297.binaryShiftPerm`: the involution `π_ℓ ∈ S_n` swapping `j` and
  `j + 2^{ℓ - 1}` for `j ∈ [min {n - 2^{ℓ - 1}, 2^{ℓ - 1}}]` (`main.tex:709`).
* `Papers.arxiv_2604_24297.binaryInsertionLen`: `∑ i ∈ Icc 2 n, ⌈log₂ i⌉`
  (`equation:TBDSequenceLength`, `main.tex:731`).
* `Papers.arxiv_2604_24297.binaryInsertionSeq`: the binary insertion sequence `Ξ_n` of length
  `∑_{i = 2}^n ⌈log₂ i⌉` (`main.tex:729-733`).

## Main results

* `Papers.arxiv_2604_24297.binaryShiftPerm_mul_self`: every `π_ℓ` is an involution.
* `Papers.arxiv_2604_24297.binaryShiftPerm_eq_prod_swaps`: `π_ℓ` is the product of
  `min (n - 2^{ℓ - 1}) (2^{ℓ - 1})` disjoint transpositions (`main.tex:738-742`).
* `Papers.arxiv_2604_24297.appending_lemma`: Lemma 6 (`lemma:AppendingLemma`,
  `main.tex:708-725`, Appendix `main.tex:824-866`).
* `Papers.arxiv_2604_24297.binaryInsertionSeq_isGeneratingSequence`,
  `Papers.arxiv_2604_24297.binaryInsertionSeq_isInvolution`: `Ξ_n` is a generating sequence
  of involutions for `S_n` of length `∑_{i = 2}^n ⌈log₂ i⌉`.
* `Papers.arxiv_2604_24297.binaryInsertionLen_le_mul_clog`,
  `Papers.arxiv_2604_24297.log2_factorial_le_binaryInsertionLen`,
  `Papers.arxiv_2604_24297.binaryInsertionLen_le_log2_factorial_add`:
  `O(n log n)` upper bound and asymptotic optimality (`main.tex:731, 735`).
* `Papers.arxiv_2604_24297.binaryInsertion_totalSwaps`: the total number of constituent
  transpositions across `Ξ_n` equals `n (n - 1) / 2`, matching bubble sort (`main.tex:761`).
-/

public section

namespace Papers.arxiv_2604_24297

/-! ### Binary shift involutions `π_ℓ` -/

/-- The number `min (n - 2 ^ k) (2 ^ k)` of disjoint transpositions in `binaryShiftPerm n k`
(0-indexed `k = ℓ - 1`, `main.tex:709, 738`). -/
@[expose] def binaryShiftCount (n k : ℕ) : ℕ :=
  min (n - 2 ^ k) (2 ^ k)

/-- The binary shift involution `π_ℓ ∈ S_n` (`k = ℓ - 1 ∈ Fin (Nat.clog 2 n)`) swapping `j` with
`j + 2 ^ k` for all `j < min (n - 2 ^ k) (2 ^ k)` (`main.tex:709`). -/
def binaryShiftPerm (n : ℕ) (k : Fin (Nat.clog 2 n)) : Equiv.Perm (Fin n) :=
  let s := 2 ^ k.val
  let m := binaryShiftCount n k.val
  let f : Fin n → Fin n := fun x =>
    if _h1 : x.val < m then ⟨x.val + s, by
      have hm : m ≤ n - s := min_le_left _ _
      have hs : s < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
      omega⟩
    else if _h2 : s ≤ x.val ∧ x.val < s + m then ⟨x.val - s, by omega⟩
    else x
  have hinv : Function.Involutive f := by
    intro x
    have hm1 : m ≤ n - s := min_le_left _ _
    have hm2 : m ≤ s := min_le_right _ _
    have hs : s < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
    change f (f x) = x
    by_cases h1 : x.val < m
    · have hfx : f x = ⟨x.val + s, by omega⟩ := by
        simp only [f, h1, ↓reduceDIte]
      rw [hfx]
      have h1' : ¬ (x.val + s < m) := by omega
      have h2' : s ≤ x.val + s ∧ x.val + s < s + m := by omega
      simp only [f, h1', h2', and_self, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega
    · by_cases h2 : s ≤ x.val ∧ x.val < s + m
      · have hfx : f x = ⟨x.val - s, by omega⟩ := by
          simp only [f, h1, h2, and_self, ↓reduceDIte]
        rw [hfx]
        have h1' : x.val - s < m := by omega
        simp only [f, h1', ↓reduceDIte]
        apply Fin.ext
        dsimp only
        omega
      · have hfx : f x = x := by
          simp only [f, h1, h2, ↓reduceDIte]
        rw [hfx, hfx]
  hinv.toPerm f

/-- `binaryShiftPerm n k` increments `x` by `2 ^ k` when `x < min (n - 2 ^ k) (2 ^ k)`. -/
theorem binaryShiftPerm_apply_lt (n : ℕ) (k : Fin (Nat.clog 2 n)) {x : Fin n}
    (hx : x.val < binaryShiftCount n k.val) :
    (binaryShiftPerm n k x).val = x.val + 2 ^ k.val := by
  simp [binaryShiftPerm, Function.Involutive.toPerm, hx]

/-- `binaryShiftPerm n k` decrements `x` by `2 ^ k` when
`2 ^ k ≤ x < 2 ^ k + min (n - 2 ^ k) (2 ^ k)`. -/
theorem binaryShiftPerm_apply_shifted (n : ℕ) (k : Fin (Nat.clog 2 n)) {x : Fin n}
    (hx1 : 2 ^ k.val ≤ x.val) (hx2 : x.val < 2 ^ k.val + binaryShiftCount n k.val) :
    (binaryShiftPerm n k x).val = x.val - 2 ^ k.val := by
  have hm : binaryShiftCount n k.val ≤ 2 ^ k.val := min_le_right _ _
  have hnot : ¬ x.val < binaryShiftCount n k.val := by omega
  simp [binaryShiftPerm, Function.Involutive.toPerm, hnot, hx1, hx2]

/-- `binaryShiftPerm n k` fixes all indices outside the swapped blocks. -/
theorem binaryShiftPerm_apply_other (n : ℕ) (k : Fin (Nat.clog 2 n)) {x : Fin n}
    (h1 : ¬ x.val < binaryShiftCount n k.val)
    (h2 : ¬ (2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + binaryShiftCount n k.val)) :
    binaryShiftPerm n k x = x := by
  simp [binaryShiftPerm, Function.Involutive.toPerm, h1, h2]

/-- Every `binaryShiftPerm n k` is an involution (`main.tex:728`). -/
@[simp] theorem binaryShiftPerm_mul_self (n : ℕ) (k : Fin (Nat.clog 2 n)) :
    binaryShiftPerm n k * binaryShiftPerm n k = 1 := by
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
  have hlt : binaryShiftCount n k.val ≤ 2 ^ k.val := min_le_right _ _
  by_cases h1 : x.val < binaryShiftCount n k.val
  · have hstep := binaryShiftPerm_apply_lt n k h1
    rw [binaryShiftPerm_apply_shifted n k (by omega) (by omega), hstep]
    omega
  · by_cases h2 : 2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + binaryShiftCount n k.val
    · have hstep := binaryShiftPerm_apply_shifted n k h2.1 h2.2
      rw [binaryShiftPerm_apply_lt n k (by omega), hstep]
      omega
    · rw [binaryShiftPerm_apply_other n k h1 h2, binaryShiftPerm_apply_other n k h1 h2]

/-- Partial product of the first `r` disjoint transpositions `τ_{j, j + 2 ^ k}`. -/
private def partialShiftSwaps (n : ℕ) (k : Fin (Nat.clog 2 n)) :
    (r : ℕ) → r ≤ binaryShiftCount n k.val → Equiv.Perm (Fin n)
  | 0, _ => 1
  | r + 1, hr =>
      have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
      have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
      have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
      have hr2 : r + 2 ^ k.val < n := by omega
      Equiv.swap (⟨r, by omega⟩ : Fin n) (⟨r + 2 ^ k.val, hr2⟩ : Fin n) *
        partialShiftSwaps n k r (by omega)

private theorem partialShiftSwaps_apply (n : ℕ) (k : Fin (Nat.clog 2 n)) :
    ∀ (r : ℕ) (hr : r ≤ binaryShiftCount n k.val) (x : Fin n),
      (partialShiftSwaps n k r hr x).val =
        if x.val < r then x.val + 2 ^ k.val
        else if 2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + r then x.val - 2 ^ k.val
        else x.val
  | 0, _, x => by simp [partialShiftSwaps]
  | r + 1, hr, x => by
      have hm2 : binaryShiftCount n k.val ≤ 2 ^ k.val := min_le_right _ _
      have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
      have hm1 : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
      rw [partialShiftSwaps, Equiv.Perm.coe_mul, Function.comp_apply]
      set y := partialShiftSwaps n k r (by omega) x
      have hy := partialShiftSwaps_apply n k r (by omega) x
      change y.val = _ at hy
      by_cases hxr : x.val < r
      · have hy_val : y.val = x.val + 2 ^ k.val := by simpa [hxr] using hy
        have hne1 : y ≠ ⟨r, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : y ≠ ⟨r + 2 ^ k.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hy_val]
        have hxr' : x.val < r + 1 := by omega
        simp [hxr']
      · by_cases hxeq : x.val = r
        · have hy_val : y.val = r := by
            have hnot2 : ¬ (2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + r) := by omega
            have hy' : y.val = x.val := by simpa [hxr, hnot2] using hy
            omega
          have hy_eq : y = ⟨r, by omega⟩ := Fin.ext hy_val
          rw [hy_eq, Equiv.swap_apply_left]
          simp [hxeq]
        · by_cases hxsh : 2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + r
          · have hy_val : y.val = x.val - 2 ^ k.val := by simpa [hxr, hxsh] using hy
            have hne1 : y ≠ ⟨r, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : y ≠ ⟨r + 2 ^ k.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hy_val]
            have hnot1 : ¬ x.val < r + 1 := by omega
            have hsh' : 2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + (r + 1) := by omega
            simp [hnot1, hsh']
          · by_cases hxsheq : x.val = r + 2 ^ k.val
            · have hy_val : y.val = r + 2 ^ k.val := by
                have hy' : y.val = x.val := by simpa [hxr, hxsh] using hy
                omega
              have hy_eq : y = ⟨r + 2 ^ k.val, by omega⟩ := Fin.ext hy_val
              rw [hy_eq, Equiv.swap_apply_right]
              have hnot1 : ¬ x.val < r + 1 := by omega
              have hsh' : 2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + (r + 1) := by omega
              simp [hnot1, hsh']; omega
            · have hy_val : y.val = x.val := by simpa [hxr, hxsh] using hy
              have hne1 : y ≠ ⟨r, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : y ≠ ⟨r + 2 ^ k.val, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hy_val]
              have hnot1 : ¬ x.val < r + 1 := by omega
              have hnot2 : ¬ (2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + (r + 1)) := by omega
              simp [hnot1, hnot2]

/-- Each `binaryShiftPerm n k` decomposes as the product of `min (n - 2 ^ k) (2 ^ k)` disjoint
transpositions `τ_{j, j + 2 ^ k}` (`main.tex:738-742`). -/
theorem binaryShiftPerm_eq_prod_swaps (n : ℕ) (k : Fin (Nat.clog 2 n)) :
    binaryShiftPerm n k =
      ((List.finRange (binaryShiftCount n k.val)).reverse.map
        fun (j : Fin (binaryShiftCount n k.val)) =>
          have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
          have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
          have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
          have hj : j.val < binaryShiftCount n k.val := j.isLt
          have h2 : j.val + 2 ^ k.val < n := by omega
          Equiv.swap (⟨j.val, by omega⟩ : Fin n) (⟨j.val + 2 ^ k.val, h2⟩ : Fin n)).prod := by
  have hpart : ∀ (r : ℕ) (hr : r ≤ binaryShiftCount n k.val),
      partialShiftSwaps n k r hr =
        ((List.finRange r).reverse.map fun (j : Fin r) =>
          have hs : 2 ^ k.val < n := (Nat.lt_clog_iff_pow_lt one_lt_two).mp k.isLt
          have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
          have hm : binaryShiftCount n k.val ≤ n - 2 ^ k.val := min_le_left _ _
          have hj : j.val < r := j.isLt
          have h2 : j.val + 2 ^ k.val < n := by omega
          Equiv.swap (⟨j.val, by omega⟩ : Fin n) (⟨j.val + 2 ^ k.val, h2⟩ : Fin n)).prod := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [partialShiftSwaps, ih (by omega), List.finRange_succ_last, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]
      simp only [List.map_reverse, List.map_map, Function.comp_def, Fin.val_castSucc, Fin.val_last]
  rw [← hpart (binaryShiftCount n k.val) (le_refl _)]
  ext x
  rw [partialShiftSwaps_apply n k (binaryShiftCount n k.val) (le_refl _) x]
  by_cases h1 : x.val < binaryShiftCount n k.val
  · simp [binaryShiftPerm_apply_lt n k h1, h1]
  · by_cases h2 : 2 ^ k.val ≤ x.val ∧ x.val < 2 ^ k.val + binaryShiftCount n k.val
    · simp [binaryShiftPerm_apply_shifted n k h2.1 h2.2, h1, h2]
    · simp [binaryShiftPerm_apply_other n k h1 h2, h1, h2]

/-! ### Lemma 6 (`lemma:AppendingLemma`) and Appendix proof (`equation:Claim`) -/

/-- Prefix induction of the Appendix proof (`main.tex:824-866`): applying the first `r` binary
shift involutions controlled by the binary digits of `v < n` sends `0` to `v % 2 ^ r`. -/
private theorem binaryShift_prefix_apply_zero (n : ℕ) (hn : 0 < n) (v : Fin n) :
    ∀ (r : ℕ) (hr : r ≤ Nat.clog 2 n),
      (seqProd (fun k : Fin r => binaryShiftPerm n ⟨k.val, by omega⟩)
        (fun k : Fin r => Nat.testBit v.val k.val) ⟨0, hn⟩).val = v.val % 2 ^ r
  | 0, _ => by
      simp [seqProd_zero, Nat.mod_one]
  | r + 1, hr => by
      rw [seqProd_succ, Equiv.Perm.coe_mul, Function.comp_apply]
      simp only [Fin.val_castSucc, Fin.val_last]
      set y := seqProd (fun k : Fin r => binaryShiftPerm n ⟨k.val, by omega⟩)
        (fun k : Fin r => Nat.testBit v.val k.val) ⟨0, hn⟩
      have hy : y.val = v.val % 2 ^ r := binaryShift_prefix_apply_zero n hn v r (by omega)
      have hmod_step : v.val % 2 ^ (r + 1) =
          v.val % 2 ^ r + (if Nat.testBit v.val r then 2 ^ r else 0) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : v.val % 2 ^ (r + 1) = 2 ^ r * (v.val / 2 ^ r % 2) + v.val % 2 ^ r := by
          have h1 := Nat.div_add_mod (v.val / 2 ^ r) 2
          have h2 := Nat.div_add_mod v.val (2 ^ r)
          have h4 : v.val / 2 ^ (r + 1) = (v.val / 2 ^ r) / 2 := by
            rw [pow_succ, Nat.div_div_eq_div_mul]
          have hlt : 2 ^ r * (v.val / 2 ^ r % 2) + v.val % 2 ^ r < 2 ^ (r + 1) := by
            have hrem1 : v.val / 2 ^ r % 2 ≤ 1 := by omega
            have hrem2 : v.val % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
            rw [pow_succ]
            nlinarith
          have heq : v.val = 2 ^ (r + 1) * (v.val / 2 ^ (r + 1)) +
              (2 ^ r * (v.val / 2 ^ r % 2) + v.val % 2 ^ r) := by
            calc v.val = 2 ^ r * (v.val / 2 ^ r) + v.val % 2 ^ r := h2.symm
              _ = 2 ^ r * (2 * (v.val / 2 ^ r / 2) + v.val / 2 ^ r % 2) + v.val % 2 ^ r := by
                  rw [h1]
              _ = 2 ^ (r + 1) * (v.val / 2 ^ (r + 1)) +
                    (2 ^ r * (v.val / 2 ^ r % 2) + v.val % 2 ^ r) := by
                  rw [h4, pow_succ]; ring
          have hmod_eq := congrArg (· % 2 ^ (r + 1)) heq
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod_eq
          exact hmod_eq
        rcases Nat.mod_two_eq_zero_or_one (v.val / 2 ^ r) with h0 | h1
        · simp [h0, hdiv]
        · simp [h1, hdiv, add_comm]
      cases hbit : Nat.testBit v.val r
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq]
        rw [hy, hmod_step, hbit]
        simp
      · simp only [↓reduceIte]
        have hy_lt1 : y.val < 2 ^ r := by
          rw [hy]; exact Nat.mod_lt _ (by positivity)
        have hy_lt2 : y.val + 2 ^ r < n := by
          have hstep_val : y.val + 2 ^ r = v.val % 2 ^ (r + 1) := by
            rw [hy, hmod_step, hbit]; simp
          rw [hstep_val]
          exact lt_of_le_of_lt (Nat.mod_le v.val _) v.isLt
        have hy_lt : y.val < binaryShiftCount n r := by
          unfold binaryShiftCount
          omega
        rw [binaryShiftPerm_apply_lt n ⟨r, by omega⟩ hy_lt, hy, hmod_step, hbit]
        simp

/-- **Equation (6) (`equation:Claim`, `main.tex:718, 824-866`):**
for every `β ∈ S_n` (`n ≥ 1`), setting `p_k = testBit (β 0) k` gives
`(π^p)⁻¹ (β 0) = 0`. -/
theorem binaryShift_claim {n : ℕ} (hn : 0 < n) (β : Equiv.Perm (Fin n)) :
    let p : Fin (Nat.clog 2 n) → Bool := fun k => Nat.testBit (β ⟨0, hn⟩).val k.val
    ((seqProd (binaryShiftPerm n) p)⁻¹ * β) ⟨0, hn⟩ = ⟨0, hn⟩ := by
  intro p
  have hpi0 : seqProd (binaryShiftPerm n) p ⟨0, hn⟩ = β ⟨0, hn⟩ := by
    apply Fin.ext
    have h := binaryShift_prefix_apply_zero n hn (β ⟨0, hn⟩) (Nat.clog 2 n) (le_refl _)
    have hlt : (β ⟨0, hn⟩).val < 2 ^ Nat.clog 2 n :=
      lt_of_lt_of_le (β ⟨0, hn⟩).isLt (Nat.le_pow_clog one_lt_two n)
    rw [Nat.mod_eq_of_lt hlt] at h
    exact h
  rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  exact hpi0.symm

/-- **Lemma 6 (`lemma:AppendingLemma`, `main.tex:708-725`).**
If `ρ : Fin t → S_n` is a generating sequence for `S_n`, then appending the `⌈log₂(n + 1)⌉`
binary shift involutions `binaryShiftPerm (n + 1)` to the shifted sequence `embedPermSucc ∘ ρ`
yields a generating sequence for `S_{n + 1}`. -/
theorem appending_lemma {n t : ℕ} (ρ : Fin t → Equiv.Perm (Fin n))
    (hρ : IsGeneratingSequence ρ) :
    IsGeneratingSequence
      (Fin.append (fun i => embedPermSucc (ρ i)) (binaryShiftPerm (n + 1))) := by
  rw [isGeneratingSequence_iff]
  intro β
  let p : Fin (Nat.clog 2 (n + 1)) → Bool := fun k => Nat.testBit (β 0).val k.val
  let πp : Equiv.Perm (Fin (n + 1)) := seqProd (binaryShiftPerm (n + 1)) p
  have hfix : (πp⁻¹ * β) 0 = 0 := binaryShift_claim (Nat.succ_pos n) β
  obtain ⟨σ, hσ⟩ := exists_embedPermSucc_of_fix_zero hfix
  obtain ⟨q, hq⟩ := isGeneratingSequence_iff.mp hρ σ
  refine ⟨Fin.append q p, ?_⟩
  rw [seqProd_append]
  have hmap : seqProd (fun i => embedPermSucc (ρ i)) q = embedPermSucc σ := by
    rw [← hq, map_seqProd]
    rfl
  rw [hmap, hσ]
  exact mul_inv_cancel_left πp β

/-! ### Binary insertion sequence `Ξ_n` and its length, optimality, and swap count -/

/-- Length `|Ξ_n| = ∑_{i = 2}^n ⌈log₂ i⌉` of the binary insertion sequence
(`equation:TBDSequenceLength`, `main.tex:731`). -/
@[expose] def binaryInsertionLen (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 2 n, Nat.clog 2 i

@[simp] theorem binaryInsertionLen_zero : binaryInsertionLen 0 = 0 := by
  simp [binaryInsertionLen]

@[simp] theorem binaryInsertionLen_one : binaryInsertionLen 1 = 0 := by
  simp [binaryInsertionLen]

theorem binaryInsertionLen_succ_succ (n : ℕ) :
    binaryInsertionLen (n + 2) = binaryInsertionLen (n + 1) + Nat.clog 2 (n + 2) := by
  unfold binaryInsertionLen
  have hmem : n + 2 ∉ Finset.Icc 2 (n + 1) := by simp
  have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert hmem, add_comm]

/-- The binary insertion generating sequence `Ξ_n` for `S_n`, built by `n - 1` repeated
applications of Lemma 6 starting from the empty sequence on `S_1` (`main.tex:729-733`). -/
def binaryInsertionSeq : (n : ℕ) → Fin (binaryInsertionLen n) → Equiv.Perm (Fin n)
  | 0 => fun i => (Fin.cast binaryInsertionLen_zero i).elim0
  | 1 => fun i => (Fin.cast binaryInsertionLen_one i).elim0
  | n + 2 =>
      (Fin.append
          (fun i => embedPermSucc (binaryInsertionSeq (n + 1) i))
          (binaryShiftPerm (n + 2))) ∘
        Fin.cast (binaryInsertionLen_succ_succ n)

/-- Recursive step of `binaryInsertionSeq`: `Ξ_{n + 2}` consists of `embedPermSucc ∘ Ξ_{n + 1}`
followed by the `⌈log₂(n + 2)⌉` binary shift involutions `π_ℓ`. -/
theorem binaryInsertionSeq_succ_succ (n : ℕ) (idx : Fin (binaryInsertionLen (n + 2))) :
    binaryInsertionSeq (n + 2) idx =
      Fin.append (fun i => embedPermSucc (binaryInsertionSeq (n + 1) i))
        (binaryShiftPerm (n + 2)) (Fin.cast (binaryInsertionLen_succ_succ n) idx) := by
  rfl

/-- Every element of `binaryInsertionSeq n` is an involution (`main.tex:728, 733`). -/
theorem binaryInsertionSeq_isInvolution :
    ∀ n : ℕ, IsInvolutionSequence (binaryInsertionSeq n)
  | 0 => by
      rw [isInvolutionSequence_iff]
      intro i
      exact (Fin.cast binaryInsertionLen_zero i).elim0
  | 1 => by
      rw [isInvolutionSequence_iff]
      intro i
      exact (Fin.cast binaryInsertionLen_one i).elim0
  | n + 2 => by
      rw [isInvolutionSequence_iff]
      intro idx
      let u := Fin.append (fun i => embedPermSucc (binaryInsertionSeq (n + 1) i))
        (binaryShiftPerm (n + 2))
      change u (Fin.cast (binaryInsertionLen_succ_succ n) idx) *
        u (Fin.cast (binaryInsertionLen_succ_succ n) idx) = 1
      refine Fin.addCases (fun a => ?_) (fun b => ?_)
        (Fin.cast (binaryInsertionLen_succ_succ n) idx)
      · dsimp only [u]
        rw [Fin.append_left, ← map_mul, (binaryInsertionSeq_isInvolution (n + 1)).mul_self a,
          map_one]
      · dsimp only [u]
        rw [Fin.append_right, binaryShiftPerm_mul_self]

private theorem seqProd_comp_cast' {G : Type*} [Monoid G] {a b : ℕ} (hab : a = b)
    (h : Fin b → G) (c : Fin b → Bool) :
    seqProd (h ∘ Fin.cast hab) (c ∘ Fin.cast hab) = seqProd h c := by
  subst hab
  rfl

/-- **Binary insertion generating sequence theorem (`main.tex:727-734`).**
For every `n : ℕ`, `binaryInsertionSeq n` is a generating sequence for `S_n` of length
`∑_{i = 2}^n ⌈log₂ i⌉`. -/
theorem binaryInsertionSeq_isGeneratingSequence :
    ∀ n : ℕ, IsGeneratingSequence (binaryInsertionSeq n)
  | 0 => by
      rw [isGeneratingSequence_iff]
      intro g
      exact ⟨fun _ => false, Subsingleton.elim _ g⟩
  | 1 => by
      rw [isGeneratingSequence_iff]
      intro g
      exact ⟨fun _ => false, Subsingleton.elim _ g⟩
  | n + 2 => by
      rw [isGeneratingSequence_iff]
      intro β
      have hgen := appending_lemma (binaryInsertionSeq (n + 1))
        (binaryInsertionSeq_isGeneratingSequence (n + 1))
      obtain ⟨b, hb⟩ := isGeneratingSequence_iff.mp hgen β
      refine ⟨b ∘ Fin.cast (binaryInsertionLen_succ_succ n), ?_⟩
      change seqProd
          ((Fin.append (fun i => embedPermSucc (binaryInsertionSeq (n + 1) i))
              (binaryShiftPerm (n + 2))) ∘ Fin.cast (binaryInsertionLen_succ_succ n))
          (b ∘ Fin.cast (binaryInsertionLen_succ_succ n)) = β
      rw [seqProd_comp_cast' (binaryInsertionLen_succ_succ n), hb]

/-- `|Ξ_n| ≤ n · ⌈log₂ n⌉`, establishing `|Ξ_n| ∈ O(n log n)` (`equation:TBDSequenceLength`,
`main.tex:731`). -/
theorem binaryInsertionLen_le_mul_clog (n : ℕ) :
    binaryInsertionLen n ≤ n * Nat.clog 2 n := by
  unfold binaryInsertionLen
  calc ∑ i ∈ Finset.Icc 2 n, Nat.clog 2 i
      ≤ ∑ _i ∈ Finset.Icc 2 n, Nat.clog 2 n := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact Nat.clog_mono_right 2 (Finset.mem_Icc.mp hi).2
    _ = (Finset.Icc 2 n).card * Nat.clog 2 n := by simp
    _ ≤ n * Nat.clog 2 n := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Icc]
        omega

/-- Lower bound `n! ≤ 2 ^ |Ξ_n|` (and `log₂(n!) ≤ |Ξ_n|`), matching the information-theoretic
lower bound for generating sequences of `S_n` (`main.tex:735`). -/
theorem factorial_le_two_pow_binaryInsertionLen (n : ℕ) :
    n.factorial ≤ 2 ^ binaryInsertionLen n := by
  have h := (binaryInsertionSeq_isGeneratingSequence n).card_le_two_pow
  simpa [Fintype.card_perm, Fintype.card_fin] using h

/-- Sharp logarithmic optimality (`main.tex:735`):
`log₂(n!) ≤ |Ξ_n| ≤ log₂(n!) + n`. -/
theorem log2_factorial_le_binaryInsertionLen (n : ℕ) :
    Real.log (n.factorial : ℝ) / Real.log 2 ≤ (binaryInsertionLen n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ hlog2_pos]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hle : (n.factorial : ℝ) ≤ (2 : ℝ) ^ binaryInsertionLen n := by
    exact_mod_cast factorial_le_two_pow_binaryInsertionLen n
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((2 : ℝ) ^ binaryInsertionLen n) := Real.log_le_log hfac_pos hle
    _ = (binaryInsertionLen n : ℝ) * Real.log 2 := by rw [Real.log_pow]

/-- Upper bound `|Ξ_n| ≤ log₂(n!) + n`, showing `|Ξ_n|` differs from the information-theoretic
minimum `log₂(n!)` by at most an additive linear term `n` (`main.tex:735`). -/
theorem binaryInsertionLen_le_log2_factorial_add (n : ℕ) :
    (binaryInsertionLen n : ℝ) ≤ Real.log (n.factorial : ℝ) / Real.log 2 + n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ i : ℕ, 2 ≤ i → (Nat.clog 2 i : ℝ) ≤ Real.log (i : ℝ) / Real.log 2 + 1 := by
    intro i hi
    have hclog_pos : 1 ≤ Nat.clog 2 i := by
      have : 0 < Nat.clog 2 i := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
      omega
    have hpow : 2 ^ (Nat.clog 2 i - 1) < i :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    have hpow_real : ((2 : ℝ) ^ (Nat.clog 2 i - 1)) < (i : ℝ) := by exact_mod_cast hpow
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 i - 1) := by positivity
    have hlog := Real.log_lt_log hpow_pos hpow_real
    rw [Real.log_pow] at hlog
    have hdiv : ((Nat.clog 2 i - 1 : ℕ) : ℝ) < Real.log (i : ℝ) / Real.log 2 :=
      (lt_div_iff₀ hlog2_pos).mpr hlog
    have hcast : ((Nat.clog 2 i - 1 : ℕ) : ℝ) = (Nat.clog 2 i : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    linarith
  have hsum_log :
      ∑ i ∈ Finset.Icc 2 n, Real.log (i : ℝ) = Real.log (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
        have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        conv_rhs => rw [Nat.factorial_succ]
        rw [Nat.cast_mul,
          Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero (k + 1))]
  unfold binaryInsertionLen
  push_cast
  calc ∑ i ∈ Finset.Icc 2 n, (Nat.clog 2 i : ℝ)
      ≤ ∑ i ∈ Finset.Icc 2 n, (Real.log (i : ℝ) / Real.log 2 + 1) := by
        refine Finset.sum_le_sum fun i hi => hterm i (Finset.mem_Icc.mp hi).1
    _ = (∑ i ∈ Finset.Icc 2 n, Real.log (i : ℝ)) / Real.log 2 + ((Finset.Icc 2 n).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = Real.log (n.factorial : ℝ) / Real.log 2 + ((Finset.Icc 2 n).card : ℝ) := by
        rw [hsum_log]
    _ ≤ Real.log (n.factorial : ℝ) / Real.log 2 + (n : ℝ) := by
        have hcard : (Finset.Icc 2 n).card ≤ n := by rw [Nat.card_Icc]; omega
        have hcard_real : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
        linarith

/-- At step `m ≥ 1`, the `⌈log₂ m⌉` binary shift involutions contain exactly `m - 1` constituent
transpositions in total. -/
theorem sum_binaryShiftCount (m : ℕ) (hm : 1 ≤ m) :
    ∑ l : Fin (Nat.clog 2 m), binaryShiftCount m l.val = m - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => binaryShiftCount m k)]
  cases hclog : Nat.clog 2 m with
  | zero =>
    have hm1 : m ≤ 1 := by
      have := Nat.le_pow_clog one_lt_two m
      rw [hclog] at this
      simpa using this
    simp; omega
  | succ L =>
    rw [Finset.sum_range_succ]
    have hlt_L : 2 ^ L < m := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    have hle_succ : m ≤ 2 ^ (L + 1) := by
      have := Nat.le_pow_clog one_lt_two m
      rwa [hclog] at this
    have hlast : binaryShiftCount m L = m - 2 ^ L := by
      unfold binaryShiftCount
      rw [pow_succ] at hle_succ
      omega
    have hfirst : ∀ k ∈ Finset.range L, binaryShiftCount m k = 2 ^ k := by
      intro k hk
      rw [Finset.mem_range] at hk
      unfold binaryShiftCount
      have hpow : 2 ^ (k + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hk
      rw [pow_succ] at hpow
      omega
    have hgeom : ∀ r : ℕ, ∑ k ∈ Finset.range r, 2 ^ k = 2 ^ r - 1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
    rw [Finset.sum_congr rfl hfirst, hgeom L, hlast]
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega

/-- **Exact circuit-length parity (`main.tex:761-762`):**
the total number of constituent transpositions across the binary insertion sequence `Ξ_n` equals
`n (n - 1) / 2`, matching the bubble sort sequence `Δ_n`. -/
theorem binaryInsertion_totalSwaps (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, ∑ l : Fin (Nat.clog 2 m), binaryShiftCount m l.val =
      n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hIcc : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, sum_binaryShiftCount (r + 2) (by omega), add_comm]
      change (r + 1) * r / 2 + (r + 1) = (r + 2) * (r + 1) / 2
      have htri : (r + 1) * r + 2 * (r + 1) = (r + 2) * (r + 1) := by ring
      omega

end Papers.arxiv_2604_24297
