module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Fauber, Alireza Moradzadeh, "Structure
   of the Circular-Dyadic Convolution Error", arXiv:2607.15293 (v1),
   https://arxiv.org/abs/2607.15293v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2607_15293.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Zero-Error Positions and Matching Set Structure

This module formalizes Sections 4.1–4.2 and Appendix A of Fauber and Moradzadeh, *Structure of
the Circular-Dyadic Convolution Error* (`arXiv:2607.15293v1`), characterizing universal
zero-error output and input positions, impossibility of output-permutation reconciliation, and
the bitwise submask and cardinality structure of the matching sets $S_n$.

## Main declarations

- **Section 4.1 (Universal zero-error output and input positions)**:
  `errorSignal_last_eq_zero`, `errorSignal_half_sub_one_eq_zero`, `sub_eq_finXor_forall_iff`,
  `forall_errorSignal_eq_zero_iff`, `no_output_perm_reconciles`, `thm_zero_error_output`,
  `sub_eq_finXor_forall_rows_iff`, `errorMatrix_col_eq_zero_iff`, `cor_dual_input`.
- **Section 4.2 and Appendix A (Matching sets and bitwise submask structure)**:
  `matchingSet`, `mem_matchingSet_iff`, `mem_matchingSet_iff_rho_fixed`,
  `filterDiff_eq_zero_of_mem_matchingSet`, `isSubmask`, `isSubmask_iff_and_eq`,
  `sub_eq_xor_iff_isSubmask`, `popCount`, `mem_matchingSet_iff_submask`, `card_matchingSet`,
  `thm_matching_set`, `two_le_card_matchingSet`, `card_matchingSet_le_two_pow`,
  `card_matchingSet_eq_two_pow_iff`, `card_matchingSet_eq_two_iff`, `matchingSet_of_min`,
  `cor_matching_set_extremes`.

## Source correspondence

- Theorem 1: `errorSignal_last_eq_zero`,
  `errorSignal_half_sub_one_eq_zero`, `sub_eq_finXor_forall_iff`,
  `forall_errorSignal_eq_zero_iff`, `no_output_perm_reconciles`, `thm_zero_error_output`.
- Corollary 2: `sub_eq_finXor_forall_rows_iff`,
  `errorMatrix_col_eq_zero_iff`, `cor_dual_input`.
- Section 4.2 matching set $S_n$: `matchingSet`, `matchingSet_def`, `mem_matchingSet_iff`,
  `mem_matchingSet_iff_rho_fixed`, `filterDiff_eq_zero_of_mem_matchingSet`, `isSubmask`,
  `isSubmask_def`, `isSubmask_iff_and_eq`, `sub_eq_xor_iff_isSubmask`.
- Theorem 4 and Appendix A:
  `popCount`, `mem_matchingSet_iff_submask`, `card_matchingSet`, `thm_matching_set`.
- Corollary 5: `two_le_card_matchingSet`,
  `card_matchingSet_le_two_pow`, `card_matchingSet_eq_two_pow_iff`,
  `card_matchingSet_eq_two_iff`, `matchingSet_of_min`, `cor_matching_set_extremes`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2607_15293

/-! ### Bitwise Arithmetic Helpers -/

section BitwiseHelpers

private lemma two_pow_sub_one_xor {m k : ℕ} (hk : k < 2 ^ m) :
    (2 ^ m - 1) ^^^ k = 2 ^ m - 1 - k := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have htop : 2 ^ (m + 1) - 1 = Nat.bit true (2 ^ m - 1) := by
      simp only [Nat.bit_true, pow_succ]
      omega
    have hq : k.div2 < 2 ^ m := by
      rw [Nat.div2_val]
      exact Nat.div_lt_of_lt_mul (by rw [pow_succ, mul_comm] at hk; omega)
    rw [htop, ← Nat.bit_bodd_div2 k, Nat.xor_bit, ih hq]
    cases k.bodd <;> simp [Nat.div2_val] <;> omega

private lemma two_pow_add_eq_xor {r k : ℕ} (hk : k < 2 ^ r) :
    2 ^ r + k = 2 ^ r ^^^ k := by
  induction r generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ r ih =>
    have hq : k.div2 < 2 ^ r := by
      rw [Nat.div2_val]
      exact Nat.div_lt_of_lt_mul (by rw [pow_succ, mul_comm] at hk; omega)
    have htop : 2 ^ (r + 1) = Nat.bit false (2 ^ r) := by
      simp only [Nat.bit_false, pow_succ]
      omega
    rw [htop, ← Nat.bit_bodd_div2 k, Nat.xor_bit, ← ih hq]
    cases k.bodd <;> simp [Nat.div2_val] <;> omega

private lemma xor_split_two_pow {r a b : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    {ca cb : ℕ} (hca : ca < 2) (hcb : cb < 2) :
    (ca * 2 ^ r + a) ^^^ (cb * 2 ^ r + b) = (ca ^^^ cb) * 2 ^ r + (a ^^^ b) := by
  have haxb : a ^^^ b < 2 ^ r := Nat.xor_lt_two_pow ha hb
  interval_cases ca <;> interval_cases cb
  · simp
  · simp only [zero_mul, zero_add, one_mul, Nat.zero_xor]
    rw [two_pow_add_eq_xor hb, ← Nat.xor_assoc, Nat.xor_comm a (2 ^ r),
      Nat.xor_assoc, ← two_pow_add_eq_xor haxb]
  · simp only [one_mul, zero_mul, zero_add, Nat.xor_zero]
    rw [two_pow_add_eq_xor ha, Nat.xor_assoc, ← two_pow_add_eq_xor haxb]
  · simp only [one_mul, Nat.xor_self, zero_mul, zero_add]
    rw [two_pow_add_eq_xor ha, two_pow_add_eq_xor hb, Nat.xor_comm (2 ^ r) a,
      Nat.xor_assoc, ← Nat.xor_assoc (2 ^ r) (2 ^ r) b, Nat.xor_self, Nat.zero_xor]

end BitwiseHelpers

/-! ### Section 4.1: Foundational Zero-Error Conditions -/

section FoundationalZeroError

private lemma sub_eq_finXor_last {m : ℕ} (k : Fin (2 ^ m)) :
    (⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ : Fin (2 ^ m)) - k =
      finXor ⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ k := by
  ext
  rw [val_sub_fin_twoPow_nat, val_finXor, two_pow_sub_one_xor k.isLt]
  have hk : k.val < 2 ^ m := k.isLt
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsum : 2 ^ m - 1 + (2 ^ m - k.val) = (2 ^ m - 1 - k.val) + 2 ^ m := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Theorem 1(i): At output position $n = N - 1 = 2^m - 1$, the substitution error $e[N - 1]$
vanishes identically for all filters $u$ and inputs $v$. -/
theorem errorSignal_last_eq_zero {m : ℕ} (u v : Fin (2 ^ m) → ℝ) :
    errorSignal u v ⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ = 0 := by
  simp only [errorSignal_apply, circConv_apply, dyadicConv_apply, sub_eq_finXor_last, sub_self]

private lemma half_sub_one_lt_two_pow (m : ℕ) : 2 ^ (m - 1) - 1 < 2 ^ m :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.one_pos)
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1))

private lemma sub_eq_finXor_half_sub_one {m : ℕ} (k : Fin (2 ^ m)) :
    (⟨2 ^ (m - 1) - 1, half_sub_one_lt_two_pow m⟩ : Fin (2 ^ m)) - k =
      finXor ⟨2 ^ (m - 1) - 1, half_sub_one_lt_two_pow m⟩ k := by
  cases m with
  | zero =>
    ext
    have hk0 : k.val = 0 := by have := k.isLt; simp at this; omega
    simp
  | succ r =>
    ext
    simp only [Nat.add_sub_cancel]
    rw [val_sub_fin_twoPow_nat, val_finXor]
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by simp [pow_succ]; omega
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    set k' := k.val % 2 ^ r
    set ck := k.val / 2 ^ r
    have hk'_lt : k' < 2 ^ r := Nat.mod_lt _ (by positivity)
    have hck_lt : ck < 2 := Nat.div_lt_of_lt_mul (by have := k.isLt; omega)
    have hk_decomp : k.val = ck * 2 ^ r + k' := (Nat.div_add_mod' k.val (2 ^ r)).symm
    have hn_decomp : 2 ^ r - 1 = 0 * 2 ^ r + (2 ^ r - 1) := by simp
    have hxor : (2 ^ r - 1) ^^^ k.val = ck * 2 ^ r + (2 ^ r - 1 - k') := by
      conv_lhs => rw [hn_decomp, hk_decomp]
      rw [xor_split_two_pow (by omega) hk'_lt (by omega) hck_lt]
      simp [two_pow_sub_one_xor hk'_lt]
    rw [hxor]
    interval_cases ck
    · simp only [zero_mul, zero_add] at hk_decomp ⊢
      have hsum : 2 ^ r - 1 + (2 ^ (r + 1) - k.val) = (2 ^ r - 1 - k') + 2 ^ (r + 1) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [one_mul] at hk_decomp ⊢
      have hsub : 2 ^ r - 1 + (2 ^ (r + 1) - k.val) = 2 ^ r + (2 ^ r - 1 - k') := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]

/-- Theorem 1(ii): At output position $n = N / 2 - 1 = 2^{m-1} - 1$, the substitution error
$e[N / 2 - 1]$ vanishes identically for all filters $u$ and inputs $v$. -/
theorem errorSignal_half_sub_one_eq_zero {m : ℕ} (u v : Fin (2 ^ m) → ℝ) :
    errorSignal u v ⟨2 ^ (m - 1) - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.one_pos)
        (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1))⟩ = 0 := by
  simp only [errorSignal_apply, circConv_apply, dyadicConv_apply,
    sub_eq_finXor_half_sub_one, sub_self]

/-- Theorem 1(iii): For $m \ge 2$, the modular and XOR index maps agree for all $k$ if and only
if $n \in \{2^m - 1, 2^{m-1} - 1\}$. -/
theorem sub_eq_finXor_forall_iff {m : ℕ} (hm : 2 ≤ m) (n : Fin (2 ^ m)) :
    (∀ k : Fin (2 ^ m), n - k = finXor n k) ↔
      (n.val = 2 ^ m - 1 ∨ n.val = 2 ^ (m - 1) - 1) := by
  constructor
  · intro hall
    by_cases hlast : n.val = 2 ^ m - 1
    · exact Or.inl hlast
    · right
      let kTop : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩
      have hval := congrArg Fin.val (hall kTop)
      rw [val_sub_fin_twoPow_nat, val_finXor, Nat.xor_comm,
        two_pow_sub_one_xor n.isLt] at hval
      have hn_lt : n.val < 2 ^ m - 1 := by have := n.isLt; omega
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hsum : n.val + (2 ^ m - (2 ^ m - 1)) = n.val + 1 := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)] at hval
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ r => simp [pow_succ, mul_comm]
      have hhalf : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      omega
  · rintro (h1 | h2) k
    · have hn : n = ⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ := Fin.ext h1
      rw [hn]
      exact sub_eq_finXor_last k
    · have hn : n = ⟨2 ^ (m - 1) - 1, half_sub_one_lt_two_pow m⟩ := Fin.ext h2
      rw [hn]
      exact sub_eq_finXor_half_sub_one k

/-- Theorem 1: For $m \ge 2$, the error signal $e[n]$ vanishes for all $u, v \in \mathbb{R}^{2^m}$
if and only if $n \in \{2^m - 1, 2^{m-1} - 1\}$. -/
theorem forall_errorSignal_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (n : Fin (2 ^ m)) :
    (∀ u v : Fin (2 ^ m) → ℝ, errorSignal u v n = 0) ↔
      (n.val = 2 ^ m - 1 ∨ n.val = 2 ^ (m - 1) - 1) := by
  constructor
  · intro hall
    rw [← sub_eq_finXor_forall_iff hm n]
    intro k
    let uk : Fin (2 ^ m) → ℝ := Pi.single k 1
    let vk : Fin (2 ^ m) → ℝ := Pi.single (n - k) 1
    have he := hall uk vk
    simp only [errorSignal_apply, circConv_apply, dyadicConv_apply] at he
    have hcirc : ∑ j : Fin (2 ^ m), uk j * vk (n - j) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [uk, vk]
      · intro j _ hj
        simp [uk, hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hdyad : ∑ j : Fin (2 ^ m), uk j * vk (finXor n j) = vk (finXor n k) := by
      rw [Finset.sum_eq_single k]
      · simp [uk]
      · intro j _ hj
        simp [uk, hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hcirc, hdyad] at he
    by_contra hne
    have hzero : vk (finXor n k) = 0 := Pi.single_eq_of_ne (Ne.symm hne) 1
    linarith
  · intro hn u v
    have hall := (sub_eq_finXor_forall_iff hm n).mpr hn
    simp only [errorSignal_apply, circConv_apply, dyadicConv_apply, hall, sub_self]

/-- Theorem 1(iv): For $m \ge 2$, no output permutation $\phi$ can reconcile dyadic convolution
with circular convolution across all filters and inputs. -/
theorem no_output_perm_reconciles {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ φ : Equiv.Perm (Fin (2 ^ m)),
      ∀ (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)),
        dyadicConv u v (φ.symm n) = circConv u v n := by
  rintro ⟨φ, hφ⟩
  have hidx : ∀ n k : Fin (2 ^ m), finXor (φ.symm n) k = n - k := by
    intro n k
    let uk : Fin (2 ^ m) → ℝ := Pi.single k 1
    let vk : Fin (2 ^ m) → ℝ := Pi.single (n - k) 1
    have heq := hφ uk vk n
    simp only [dyadicConv_apply, circConv_apply] at heq
    have hcirc : ∑ j : Fin (2 ^ m), uk j * vk (n - j) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [uk, vk]
      · intro j _ hj
        simp [uk, hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hdyad : ∑ j : Fin (2 ^ m), uk j * vk (finXor (φ.symm n) j) =
        vk (finXor (φ.symm n) k) := by
      rw [Finset.sum_eq_single k]
      · simp [uk]
      · intro j _ hj
        simp [uk, hj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hcirc, hdyad] at heq
    by_contra hne
    have hzero : vk (finXor (φ.symm n) k) = 0 := Pi.single_eq_of_ne hne 1
    linarith
  have hsymm : ∀ n : Fin (2 ^ m), φ.symm n = n := by
    intro n
    have h0 := hidx n 0
    simpa using h0
  have hall0 : ∀ k : Fin (2 ^ m), (0 : Fin (2 ^ m)) - k = finXor 0 k := by
    intro k
    have hk := hidx 0 k
    rw [hsymm 0] at hk
    exact hk.symm
  have hmem := (sub_eq_finXor_forall_iff hm (0 : Fin (2 ^ m))).mp hall0
  have hpow1 : 4 ≤ 2 ^ m := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two hm
  have hpow2 : 2 ≤ 2 ^ (m - 1) := calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  simp only [Fin.val_zero] at hmem
  omega

/-- Combined statement of Theorem 1: for $m \ge 2$, the universal
zero-error output positions are $2^m - 1$ and $2^{m-1} - 1$, and no output permutation
reconciles dyadic and circular convolution. -/
theorem thm_zero_error_output {m : ℕ} (hm : 2 ≤ m) :
    (∀ (u v : Fin (2 ^ m) → ℝ),
      errorSignal u v ⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ = 0) ∧
    (∀ (u v : Fin (2 ^ m) → ℝ),
      errorSignal u v ⟨2 ^ (m - 1) - 1,
        Nat.lt_of_lt_of_le (Nat.sub_lt (by positivity) Nat.one_pos)
          (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1))⟩ = 0) ∧
    (∀ (n : Fin (2 ^ m)),
      (∀ k : Fin (2 ^ m), n - k = finXor n k) ↔
        (n.val = 2 ^ m - 1 ∨ n.val = 2 ^ (m - 1) - 1)) ∧
    (∀ (n : Fin (2 ^ m)),
      (∀ u v : Fin (2 ^ m) → ℝ, errorSignal u v n = 0) ↔
        (n.val = 2 ^ m - 1 ∨ n.val = 2 ^ (m - 1) - 1)) ∧
    (¬ ∃ φ : Equiv.Perm (Fin (2 ^ m)),
      ∀ (u v : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)),
        dyadicConv u v (φ.symm n) = circConv u v n) :=
  ⟨errorSignal_last_eq_zero, errorSignal_half_sub_one_eq_zero,
   sub_eq_finXor_forall_iff hm, forall_errorSignal_eq_zero_iff hm,
   no_output_perm_reconciles hm⟩

/-- Corollary 2 (index form): For $m \ge 2$, the modular and XOR index maps agree for all rows
$n$ if and only if $k \in \{0, 2^{m-1}\}$. -/
theorem sub_eq_finXor_forall_rows_iff {m : ℕ} (hm : 2 ≤ m) (k : Fin (2 ^ m)) :
    (∀ n : Fin (2 ^ m), n - k = finXor n k) ↔
      (k.val = 0 ∨ k.val = 2 ^ (m - 1)) := by
  constructor
  · intro hall
    by_cases hk0 : k.val = 0
    · exact Or.inl hk0
    · right
      have hval := congrArg Fin.val (hall 0)
      rw [val_sub_fin_twoPow_nat, val_finXor] at hval
      simp only [Fin.val_zero, zero_add, Nat.zero_xor] at hval
      have hk_lt : k.val < 2 ^ m := k.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ r => simp [pow_succ, mul_comm]
      omega
  · rintro (hk0 | hkhalf) n
    · have hk : k = 0 := Fin.ext hk0
      subst hk
      simp
    · cases m with
      | zero => omega
      | succ r =>
        simp only [Nat.add_sub_cancel] at hkhalf
        ext
        rw [val_sub_fin_twoPow_nat, val_finXor, hkhalf]
        have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by simp [pow_succ]; omega
        by_cases hn_lt : n.val < 2 ^ r
        · have hsub : n.val + (2 ^ (r + 1) - 2 ^ r) = 2 ^ r + n.val := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega), Nat.xor_comm, two_pow_add_eq_xor hn_lt]
        · have hn_ge : 2 ^ r ≤ n.val := by omega
          have hn_lt' : n.val - 2 ^ r < 2 ^ r := by have := n.isLt; omega
          have hsub : n.val + (2 ^ (r + 1) - 2 ^ r) = (n.val - 2 ^ r) + 2 ^ (r + 1) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hdecomp : n.val = 2 ^ r + (n.val - 2 ^ r) := by omega
          conv_rhs => rw [hdecomp]
          rw [two_pow_add_eq_xor hn_lt', Nat.xor_assoc,
            Nat.xor_comm (n.val - 2 ^ r) (2 ^ r), ← Nat.xor_assoc,
            Nat.xor_self, Nat.zero_xor]

/-- Corollary 2 (matrix column form): For $m \ge 2$, column $k$ of $\mathbf{C}^u - \mathbf{H}^u$
is identically zero for all filters $u \in \mathbb{R}^{2^m}$ if and only if
$k \in \{0, 2^{m-1}\}$. -/
theorem errorMatrix_col_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (k : Fin (2 ^ m)) :
    (∀ (u : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)), errorMatrix u n k = 0) ↔
      (k.val = 0 ∨ k.val = 2 ^ (m - 1)) := by
  constructor
  · intro hall
    rw [← sub_eq_finXor_forall_rows_iff hm k]
    intro n
    let u : Fin (2 ^ m) → ℝ := Pi.single (n - k) 1
    have he := hall u n
    simp only [errorMatrix_apply, u, Pi.single_eq_same] at he
    by_contra hne
    have hzero : u (finXor n k) = 0 := Pi.single_eq_of_ne (Ne.symm hne) 1
    dsimp [u] at hzero
    linarith
  · intro hk u n
    have hall := (sub_eq_finXor_forall_rows_iff hm k).mpr hk n
    simp only [errorMatrix_apply, hall, sub_self]

/-- Combined statement of Corollary 2: dual zero-error input
positions $k \in \{0, 2^{m-1}\}$. -/
theorem cor_dual_input {m : ℕ} (hm : 2 ≤ m) :
    (∀ (k : Fin (2 ^ m)),
      (∀ n : Fin (2 ^ m), n - k = finXor n k) ↔ (k.val = 0 ∨ k.val = 2 ^ (m - 1))) ∧
    (∀ (k : Fin (2 ^ m)),
      (∀ (u : Fin (2 ^ m) → ℝ) (n : Fin (2 ^ m)), errorMatrix u n k = 0) ↔
        (k.val = 0 ∨ k.val = 2 ^ (m - 1))) :=
  ⟨sub_eq_finXor_forall_rows_iff hm, errorMatrix_col_eq_zero_iff hm⟩

end FoundationalZeroError

/-! ### Section 4.2 and Appendix A: Matching Sets and Bitwise Submasks -/

section MatchingSetStructure

/-- The matching set $S_n = \{j \in \{0, \ldots, 2^m - 1\} : (n - j) \bmod 2^m = n \oplus j\}$,
which coincides with the fixed-point set of the mismatch permutation $\rho_n$. -/
def matchingSet {m : ℕ} (n : Fin (2 ^ m)) : Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun j ↦ n - j = finXor n j

/-- Definitional unfolding of `matchingSet`. -/
theorem matchingSet_def {m : ℕ} (n : Fin (2 ^ m)) :
    matchingSet n = Finset.univ.filter fun j ↦ n - j = finXor n j := rfl

/-- Membership characterization of `matchingSet`. -/
@[simp, grind =]
theorem mem_matchingSet_iff {m : ℕ} (n j : Fin (2 ^ m)) :
    j ∈ matchingSet n ↔ n - j = finXor n j := by
  simp [matchingSet_def]

/-- The matching set $S_n$ equals the fixed-point set of the mismatch permutation $\rho_n$. -/
theorem mem_matchingSet_iff_rho_fixed {m : ℕ} (n j : Fin (2 ^ m)) :
    j ∈ matchingSet n ↔ rho n j = j := by
  rw [mem_matchingSet_iff, rho_apply]
  constructor
  · intro h
    rw [h, finXor_cancel_left]
  · intro h
    have h1 := congrArg (finXor n) h
    simpa [finXor_cancel_left] using h1

/-- The filter-difference vector $\tilde{u}_n$ vanishes identically on $S_n$. -/
theorem filterDiff_eq_zero_of_mem_matchingSet {m : ℕ} (u : Fin (2 ^ m) → ℝ)
    {n j : Fin (2 ^ m)} (hj : j ∈ matchingSet n) :
    filterDiff u n j = 0 := by
  rw [filterDiff_apply, (mem_matchingSet_iff n j).mp hj, sub_self]

/-- Bitwise submask predicate $b \subseteq a$: every $1$-bit of `b` is also a $1$-bit of `a`. -/
def isSubmask (b a : ℕ) : Prop :=
  ∀ r : ℕ, b.testBit r = true → a.testBit r = true

/-- Definitional unfolding of `isSubmask`. -/
theorem isSubmask_def (b a : ℕ) :
    isSubmask b a ↔ ∀ r : ℕ, b.testBit r = true → a.testBit r = true := Iff.rfl

/-- Bitwise AND characterization: $b$ is a submask of $a$ if and only if $b \mathbin{\&} a = b$. -/
theorem isSubmask_iff_and_eq (b a : ℕ) : isSubmask b a ↔ b &&& a = b := by
  rw [isSubmask_def]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun r ↦ ?_
    rw [Nat.testBit_land]
    cases hb : b.testBit r
    · simp
    · simp [h r hb]
  · intro h r hb
    have hr := congrArg (fun x ↦ x.testBit r) h
    rw [Nat.testBit_land, hb, Bool.true_and] at hr
    exact hr

instance instDecidableIsSubmask (b a : ℕ) : Decidable (isSubmask b a) :=
  decidable_of_iff (b &&& a = b) (isSubmask_iff_and_eq b a).symm

private lemma le_of_isSubmask {b a : ℕ} (h : isSubmask b a) : b ≤ a := by
  rw [← (isSubmask_iff_and_eq b a).mp h]
  exact Nat.and_le_right

private lemma isSubmask_bit_iff (bb ba : Bool) (b a : ℕ) :
    isSubmask (Nat.bit bb b) (Nat.bit ba a) ↔ (bb = true → ba = true) ∧ isSubmask b a := by
  rw [isSubmask_def, isSubmask_def]
  constructor
  · intro h
    refine ⟨fun hbb ↦ ?_, fun r hr ↦ ?_⟩
    · have h0 := h 0
      simpa [Nat.testBit_bit_zero, hbb] using h0
    · have hs := h (r + 1)
      simpa [Nat.testBit_bit_succ, hr] using hs
  · rintro ⟨h0, hs⟩ r hr
    cases r with
    | zero =>
      simp only [Nat.testBit_bit_zero] at hr ⊢
      exact h0 hr
    | succ r =>
      simp only [Nat.testBit_bit_succ] at hr ⊢
      exact hs r hr

private lemma bit_false_val (n : ℕ) : Nat.bit false n = 2 * n := rfl

private lemma bit_true_val (n : ℕ) : Nat.bit true n = 2 * n + 1 := rfl

/-- Carry-free subtraction characterization: for $b \le a$, $a - b = a \oplus b$ if and only if
$b$ is a bitwise submask of $a$. -/
theorem sub_eq_xor_iff_isSubmask (a b : ℕ) (hba : b ≤ a) :
    a - b = a ^^^ b ↔ isSubmask b a := by
  induction a using Nat.binaryRec generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [isSubmask_def]
  | bit ba a ih =>
    have hb_eq : b = Nat.bit b.bodd (b / 2) := by
      rw [← Nat.div2_val]
      exact (Nat.bit_bodd_div2 b).symm
    conv_lhs => rw [hb_eq]
    conv_rhs => rw [hb_eq]
    rw [hb_eq] at hba
    rw [Nat.xor_bit, isSubmask_bit_iff]
    cases ba <;> cases hb : b.bodd
    · simp only [hb, bne_self_eq_false, bit_false_val, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and] at hba ⊢
      have hsub : 2 * a - 2 * (b / 2) = 2 * (a - b / 2) := by omega
      rw [hsub]
      constructor
      · intro h
        exact (ih (b / 2) (by omega)).mp (by omega)
      · intro h
        rw [(ih (b / 2) (by omega)).mpr h]
    · have hbne : bne false true = true := rfl
      simp only [hb, hbne, bit_false_val, bit_true_val, Bool.false_eq_true,
        forall_true_left, false_and, iff_false] at hba ⊢
      intro heq
      have hmod := congrArg (· / 2) heq
      have h1 : (2 * a - (2 * (b / 2) + 1)) / 2 = a - b / 2 - 1 := by omega
      have h2 : (2 * (a ^^^ b / 2) + 1) / 2 = a ^^^ b / 2 := by omega
      rw [h1, h2] at hmod
      have hpar := congrArg (· % 2) hmod
      rw [Nat.xor_mod_two_eq] at hpar
      omega
    · have hbne : bne true false = true := rfl
      simp only [hb, hbne, bit_true_val, bit_false_val, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and] at hba ⊢
      have hsub : 2 * a + 1 - 2 * (b / 2) = 2 * (a - b / 2) + 1 := by omega
      rw [hsub]
      constructor
      · intro h
        exact (ih (b / 2) (by omega)).mp (by omega)
      · intro h
        rw [(ih (b / 2) (by omega)).mpr h]
    · simp only [hb, bne_self_eq_false, bit_true_val, bit_false_val,
        forall_true_left, true_and] at hba ⊢
      have hsub : 2 * a + 1 - (2 * (b / 2) + 1) = 2 * (a - b / 2) := by omega
      rw [hsub]
      constructor
      · intro h
        exact (ih (b / 2) (by omega)).mp (by omega)
      · intro h
        rw [(ih (b / 2) (by omega)).mpr h]

/-- Number of $1$-bits in the binary expansion of a natural number `n`. -/
def popCount (n : ℕ) : ℕ :=
  n.bits.count true

/-- Definitional unfolding of `popCount`. -/
theorem popCount_def (n : ℕ) : popCount n = n.bits.count true := rfl

private lemma popCount_two_mul (n : ℕ) : popCount (2 * n) = popCount n := by
  by_cases hn : n = 0
  · subst hn
    rfl
  · simp [popCount_def, Nat.bit0_bits n hn]

private lemma popCount_two_mul_add_one (n : ℕ) : popCount (2 * n + 1) = popCount n + 1 := by
  simp [popCount_def]

private lemma popCount_eq_zero_iff (n : ℕ) : popCount n = 0 ↔ n = 0 := by
  induction n using Nat.binaryRec' with
  | zero => simp [popCount_def]
  | bit b n h ih =>
    rw [popCount_def, Nat.bits_append_bit n b h]
    cases b
    · have hn0 : n ≠ 0 := fun h0 ↦ absurd (h h0) Bool.false_ne_true
      simp [← popCount_def, ih, hn0]
    · simp

/-- Theorem 4 (set characterization, Appendix A): For $m \ge 1$, $j \in S_n$ if and only if
$j \bmod 2^{m-1}$ is a bitwise submask of $n \bmod 2^{m-1}$. -/
theorem mem_matchingSet_iff_submask {m : ℕ} (hm : 1 ≤ m) (n j : Fin (2 ^ m)) :
    j ∈ matchingSet n ↔ isSubmask (j.val % 2 ^ (m - 1)) (n.val % 2 ^ (m - 1)) := by
  cases m with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel, mem_matchingSet_iff, Fin.ext_iff,
      val_sub_fin_twoPow_nat, val_finXor]
    set n' := n.val % 2 ^ r
    set cn := n.val / 2 ^ r
    set j' := j.val % 2 ^ r
    set cj := j.val / 2 ^ r
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by simp [pow_succ]; omega
    have hn'_lt : n' < 2 ^ r := Nat.mod_lt _ (by positivity)
    have hj'_lt : j' < 2 ^ r := Nat.mod_lt _ (by positivity)
    have hcn_lt : cn < 2 := by
      have hn2 : n.val < 2 ^ r * 2 := calc
        n.val < 2 ^ (r + 1) := n.isLt
        _ = 2 ^ r * 2 := pow_succ 2 r
      exact Nat.div_lt_of_lt_mul hn2
    have hcj_lt : cj < 2 := by
      have hj2 : j.val < 2 ^ r * 2 := calc
        j.val < 2 ^ (r + 1) := j.isLt
        _ = 2 ^ r * 2 := pow_succ 2 r
      exact Nat.div_lt_of_lt_mul hj2
    have hn_decomp : n.val = cn * 2 ^ r + n' := (Nat.div_add_mod' n.val (2 ^ r)).symm
    have hj_decomp : j.val = cj * 2 ^ r + j' := (Nat.div_add_mod' j.val (2 ^ r)).symm
    have hxor : n.val ^^^ j.val = (cn ^^^ cj) * 2 ^ r + (n' ^^^ j') := by
      conv_lhs => rw [hn_decomp, hj_decomp]
      exact xor_split_two_pow hn'_lt hj'_lt hcn_lt hcj_lt
    have hxor'_lt : n' ^^^ j' < 2 ^ r := Nat.xor_lt_two_pow hn'_lt hj'_lt
    rw [hxor]
    by_cases hceq : cn = cj
    · rw [hceq, Nat.xor_self, zero_mul, zero_add]
      by_cases hjle : j' ≤ n'
      · have hsub : (n.val + (2 ^ (r + 1) - j.val)) % 2 ^ (r + 1) = n' - j' := by
          have h1 : n.val + (2 ^ (r + 1) - j.val) = (n' - j') + 2 ^ (r + 1) := by
            rw [hn_decomp, hj_decomp, hceq, hpow]
            omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        exact sub_eq_xor_iff_isSubmask n' j' hjle
      · have hsub : (n.val + (2 ^ (r + 1) - j.val)) % 2 ^ (r + 1) =
            2 ^ (r + 1) + n' - j' := by
          have h1 : n.val + (2 ^ (r + 1) - j.val) = 2 ^ (r + 1) + n' - j' := by
            rw [hn_decomp, hj_decomp, hceq, hpow]
            omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        constructor
        · intro heq
          omega
        · intro hsubm
          exact False.elim (hjle (le_of_isSubmask hsubm))
    · have hcxor : cn ^^^ cj = 1 := by
        interval_cases cn <;> interval_cases cj <;> simp_all
      rw [hcxor, one_mul]
      have hsub : (n.val + (2 ^ (r + 1) - j.val)) % 2 ^ (r + 1) = 2 ^ r + n' - j' := by
        interval_cases cn <;> interval_cases cj
        · contradiction
        · have h1 : n.val + (2 ^ (r + 1) - j.val) = 2 ^ r + n' - j' := by
            rw [hn_decomp, hj_decomp, hpow]
            omega
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        · have h1 : n.val + (2 ^ (r + 1) - j.val) = (2 ^ r + n' - j') + 2 ^ (r + 1) := by
            rw [hn_decomp, hj_decomp, hpow]
            omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · contradiction
      rw [hsub]
      constructor
      · intro heq
        have hjle : j' ≤ n' := by omega
        have heq' : n' - j' = n' ^^^ j' := by omega
        exact (sub_eq_xor_iff_isSubmask n' j' hjle).mp heq'
      · intro hsubm
        have hjle : j' ≤ n' := le_of_isSubmask hsubm
        have heq' := (sub_eq_xor_iff_isSubmask n' j' hjle).mpr hsubm
        omega

private lemma card_filter_isSubmask_range (r a : ℕ) (ha : a < 2 ^ r) :
    ((Finset.range (2 ^ r)).filter (fun b ↦ isSubmask b a)).card = 2 ^ popCount a := by
  induction r generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    have hcard1 : ((Finset.range (2 ^ 0)).filter (fun b ↦ isSubmask b 0)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Nat.pow_zero, Nat.lt_one_iff,
        Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl r
      simp
    rw [hcard1]
    simp [popCount_def]
  | succ r ih =>
    have haq : a / 2 < 2 ^ r := Nat.div_lt_of_lt_mul (by rw [pow_succ, mul_comm] at ha; omega)
    let S0 := (Finset.range (2 ^ r)).filter (fun q ↦ isSubmask q (a / 2))
    let f0 : ℕ → ℕ := fun q ↦ 2 * q
    let f1 : ℕ → ℕ := fun q ↦ 2 * q + 1
    have hf0_inj : Set.InjOn f0 (S0 : Set ℕ) := fun x _ y _ h ↦ by dsimp [f0] at h; omega
    have hf1_inj : Set.InjOn f1 (S0 : Set ℕ) := fun x _ y _ h ↦ by dsimp [f1] at h; omega
    have hdisj : Disjoint (S0.image f0) (S0.image f1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨q0, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨q1, _, h⟩
      dsimp [f0, f1] at h
      omega
    have ha_bit : a = Nat.bit a.bodd (a / 2) := by
      rw [← Nat.div2_val]
      exact (Nat.bit_bodd_div2 a).symm
    have hbit_even : ∀ q : ℕ, isSubmask (2 * q) a ↔ isSubmask q (a / 2) := by
      intro q
      have hq_bit : 2 * q = Nat.bit false q := rfl
      rw [hq_bit, ha_bit, isSubmask_bit_iff]
      simp
    have hbit_odd : ∀ q : ℕ, isSubmask (2 * q + 1) a ↔ a % 2 = 1 ∧ isSubmask q (a / 2) := by
      intro q
      have hq_bit : 2 * q + 1 = Nat.bit true q := rfl
      cases hb : a.bodd
      · have ha_even : a = 2 * (a / 2) := by
          conv_lhs => rw [ha_bit, hb]
          rfl
        rw [hq_bit, ha_bit, hb, isSubmask_bit_iff, bit_false_val]
        simp
      · rw [hq_bit, ha_bit, hb, isSubmask_bit_iff, bit_true_val]
        have hdiv : (2 * (a / 2) + 1) / 2 = a / 2 := by omega
        have hmod : (2 * (a / 2) + 1) % 2 = 1 := by omega
        simp [hdiv, hmod]
    by_cases hapar : a % 2 = 0
    · have hunion : (Finset.range (2 ^ (r + 1))).filter (fun b ↦ isSubmask b a) =
          S0.image f0 := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, S0, f0]
        constructor
        · rintro ⟨hb_lt, hsub⟩
          have hbpar : b % 2 = 0 := by
            by_contra hbne
            have hb_eq : b = 2 * (b / 2) + 1 := by omega
            rw [hb_eq, hbit_odd] at hsub
            omega
          have hb_eq : b = 2 * (b / 2) := by omega
          rw [hb_eq, hbit_even] at hsub
          refine ⟨b / 2, ⟨?_, hsub⟩, hb_eq.symm⟩
          rw [pow_succ, mul_comm] at hb_lt
          omega
        · rintro ⟨q, ⟨hq_lt, hsub⟩, rfl⟩
          refine ⟨?_, (hbit_even q).mpr hsub⟩
          rw [pow_succ, mul_comm]
          omega
      have hpop : popCount a = popCount (a / 2) := by
        have ha_eq : a = 2 * (a / 2) := by omega
        conv_lhs => rw [ha_eq]
        exact popCount_two_mul (a / 2)
      rw [hunion, Finset.card_image_of_injOn hf0_inj, ih (a / 2) haq, hpop]
    · have ha1 : a % 2 = 1 := by omega
      have hunion : (Finset.range (2 ^ (r + 1))).filter (fun b ↦ isSubmask b a) =
          S0.image f0 ∪ S0.image f1 := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, S0, f0, f1]
        constructor
        · rintro ⟨hb_lt, hsub⟩
          by_cases hbpar : b % 2 = 0
          · left
            have hb_eq : b = 2 * (b / 2) := by omega
            rw [hb_eq, hbit_even] at hsub
            refine ⟨b / 2, ⟨?_, hsub⟩, hb_eq.symm⟩
            rw [pow_succ, mul_comm] at hb_lt
            omega
          · right
            have hb_eq : b = 2 * (b / 2) + 1 := by omega
            rw [hb_eq, hbit_odd] at hsub
            refine ⟨b / 2, ⟨?_, hsub.2⟩, hb_eq.symm⟩
            rw [pow_succ, mul_comm] at hb_lt
            omega
        · rintro (⟨q, ⟨hq_lt, hsub⟩, rfl⟩ | ⟨q, ⟨hq_lt, hsub⟩, rfl⟩)
          · refine ⟨?_, (hbit_even q).mpr hsub⟩
            rw [pow_succ, mul_comm]
            omega
          · refine ⟨?_, (hbit_odd q).mpr ⟨ha1, hsub⟩⟩
            rw [pow_succ, mul_comm]
            omega
      have hpop : popCount a = popCount (a / 2) + 1 := by
        have ha_eq : a = 2 * (a / 2) + 1 := by omega
        conv_lhs => rw [ha_eq]
        exact popCount_two_mul_add_one (a / 2)
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hf0_inj, Finset.card_image_of_injOn hf1_inj,
        ih (a / 2) haq, hpop, pow_succ]
      ring

/-- Theorem 4 (cardinality formula, Appendix A): For $m \ge 1$, the cardinality of the matching
set $S_n$ equals $2^{\mathrm{popcount}(n \bmod 2^{m-1}) + 1}$. -/
theorem card_matchingSet {m : ℕ} (hm : 1 ≤ m) (n : Fin (2 ^ m)) :
    (matchingSet n).card = 2 ^ (popCount (n.val % 2 ^ (m - 1)) + 1) := by
  cases m with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    set n' := n.val % 2 ^ r
    have hn'_lt : n' < 2 ^ r := Nat.mod_lt _ (by positivity)
    let lowSet := (Finset.range (2 ^ r)).filter (fun j' ↦ isSubmask j' n')
    let highSet : Finset ℕ := {0, 1}
    have hbij : (matchingSet n).card = (lowSet ×ˢ highSet).card := by
      refine Finset.card_bij (fun j _ ↦ (j.val % 2 ^ r, j.val / 2 ^ r)) ?_ ?_ ?_
      · intro j hj
        rw [mem_matchingSet_iff_submask (by omega)] at hj
        simp only [Nat.add_sub_cancel] at hj
        simp only [Finset.mem_product, lowSet, highSet, Finset.mem_filter,
          Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        have hlt1 : j.val % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
        have hlt2 : j.val / 2 ^ r < 2 := by
          have hj2 : j.val < 2 ^ r * 2 := calc
            j.val < 2 ^ (r + 1) := j.isLt
            _ = 2 ^ r * 2 := pow_succ 2 r
          exact Nat.div_lt_of_lt_mul hj2
        have hmem2 : j.val / 2 ^ r = 0 ∨ j.val / 2 ^ r = 1 := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with h0 | h1
          · exact Or.inl (Nat.lt_one_iff.mp h0)
          · exact Or.inr h1
        exact ⟨⟨hlt1, hj⟩, hmem2⟩
      · intro j₁ _ j₂ _ heq
        ext
        have hmod : j₁.val % 2 ^ r = j₂.val % 2 ^ r := congrArg Prod.fst heq
        have hdiv : j₁.val / 2 ^ r = j₂.val / 2 ^ r := congrArg Prod.snd heq
        have hd1 := Nat.div_add_mod' j₁.val (2 ^ r)
        have hd2 := Nat.div_add_mod' j₂.val (2 ^ r)
        rw [← hd1, ← hd2, hmod, hdiv]
      · rintro ⟨j', cj⟩ hp
        simp only [Finset.mem_product, lowSet, highSet, Finset.mem_filter,
          Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨⟨hj'_lt, hsub⟩, hcj⟩
        have hlt : cj * 2 ^ r + j' < 2 ^ (r + 1) := by
          rw [pow_succ, mul_comm]
          rcases hcj with rfl | rfl <;> omega
        let j : Fin (2 ^ (r + 1)) := ⟨cj * 2 ^ r + j', hlt⟩
        have hj_mod : j.val % 2 ^ r = j' := by
          simp only [j, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'_lt]
        have hj_div : j.val / 2 ^ r = cj := by
          change (cj * 2 ^ r + j') / 2 ^ r = cj
          rcases hcj with rfl | rfl
          · simp only [zero_mul, zero_add]
            exact Nat.div_eq_of_lt hj'_lt
          · simp only [one_mul]
            rw [← Nat.mul_one (2 ^ r), Nat.add_div_left j' (by positivity),
              Nat.mul_one, Nat.div_eq_of_lt hj'_lt, zero_add]
        refine ⟨j, ?_, Prod.ext hj_mod hj_div⟩
        rw [mem_matchingSet_iff_submask (by omega)]
        simpa [hj_mod] using hsub
    rw [hbij, Finset.card_product, card_filter_isSubmask_range r n' hn'_lt]
    have hhigh : highSet.card = 2 := by decide
    rw [hhigh, pow_succ]

/-- Combined statement of Theorem 4: characterization and
cardinality of the matching set $S_n$. -/
theorem thm_matching_set {m : ℕ} (hm : 1 ≤ m) (n : Fin (2 ^ m)) :
    (∀ j : Fin (2 ^ m),
      j ∈ matchingSet n ↔ isSubmask (j.val % 2 ^ (m - 1)) (n.val % 2 ^ (m - 1))) ∧
    (matchingSet n).card = 2 ^ (popCount (n.val % 2 ^ (m - 1)) + 1) :=
  ⟨mem_matchingSet_iff_submask hm n, card_matchingSet hm n⟩

/-- Corollary 5 (lower bound): Every matching set $S_n$ has at least $2$ elements. -/
theorem two_le_card_matchingSet {m : ℕ} (hm : 2 ≤ m) (n : Fin (2 ^ m)) :
    2 ≤ (matchingSet n).card := by
  rw [card_matchingSet (by omega) n]
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (popCount (n.val % 2 ^ (m - 1)) + 1) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

/-- Corollary 5 (upper bound): Every matching set $S_n$ has at most $2^m$ elements. -/
theorem card_matchingSet_le_two_pow {m : ℕ} (n : Fin (2 ^ m)) :
    (matchingSet n).card ≤ 2 ^ m := by
  simpa using Finset.card_le_univ (matchingSet n)

/-- Corollary 5 (maximum characterization): For $m \ge 2$, $|S_n| = 2^m$ if and only if
$n \in \{2^m - 1, 2^{m-1} - 1\}$. -/
theorem card_matchingSet_eq_two_pow_iff {m : ℕ} (hm : 2 ≤ m) (n : Fin (2 ^ m)) :
    (matchingSet n).card = 2 ^ m ↔ (n.val = 2 ^ m - 1 ∨ n.val = 2 ^ (m - 1) - 1) := by
  rw [← sub_eq_finXor_forall_iff hm n]
  constructor
  · intro hcard k
    have huniv : matchingSet n = Finset.univ :=
      Finset.eq_univ_of_card (matchingSet n) (by simpa using hcard)
    have hk : k ∈ matchingSet n := by simp [huniv]
    exact (mem_matchingSet_iff n k).mp hk
  · intro hall
    have huniv : matchingSet n = Finset.univ := by
      ext k
      simp [hall k]
    simp [huniv]

/-- Corollary 5 (minimum characterization): For $m \ge 2$, $|S_n| = 2$ if and only if
$n \in \{0, 2^{m-1}\}$. -/
theorem card_matchingSet_eq_two_iff {m : ℕ} (hm : 2 ≤ m) (n : Fin (2 ^ m)) :
    (matchingSet n).card = 2 ↔ (n.val = 0 ∨ n.val = 2 ^ (m - 1)) := by
  rw [card_matchingSet (by omega) n]
  have hpow_eq : (2 ^ (popCount (n.val % 2 ^ (m - 1)) + 1) = 2) ↔
      popCount (n.val % 2 ^ (m - 1)) + 1 = 1 := by
    have h2 : (2 : ℕ) = 2 ^ 1 := by norm_num
    conv_lhs => rhs; rw [h2]
    exact (Nat.pow_right_injective Nat.one_lt_two).eq_iff
  rw [hpow_eq]
  have hpop0 : popCount (n.val % 2 ^ (m - 1)) + 1 = 1 ↔
      popCount (n.val % 2 ^ (m - 1)) = 0 := by omega
  rw [hpop0, popCount_eq_zero_iff]
  have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
    cases m with
    | zero => omega
    | succ r => simp [pow_succ]
  have hn_lt : n.val < 2 ^ (m - 1) * 2 := by have := n.isLt; omega
  have hpos : 0 < 2 ^ (m - 1) := by positivity
  constructor
  · intro hmod
    have hd := Nat.div_add_mod' n.val (2 ^ (m - 1))
    have hq : n.val / 2 ^ (m - 1) < 2 := Nat.div_lt_of_lt_mul hn_lt
    interval_cases (n.val / 2 ^ (m - 1)) <;> omega
  · rintro (h0 | hhalf)
    · simp [h0]
    · simp [hhalf]

/-- Corollary 5 (explicit minimal matching set): For $m \ge 2$, if $n \in \{0, 2^{m-1}\}$, then
$S_n = \{0, 2^{m-1}\}$. -/
theorem matchingSet_of_min {m : ℕ} (hm : 2 ≤ m) {n : Fin (2 ^ m)}
    (hn : n.val = 0 ∨ n.val = 2 ^ (m - 1)) :
    matchingSet n =
      {⟨0, by positivity⟩,
       ⟨2 ^ (m - 1), Nat.pow_lt_pow_right Nat.one_lt_two (by omega)⟩} := by
  let k0 : Fin (2 ^ m) := ⟨0, by positivity⟩
  let khalf : Fin (2 ^ m) := ⟨2 ^ (m - 1), Nat.pow_lt_pow_right Nat.one_lt_two (by omega)⟩
  let S0 : Finset (Fin (2 ^ m)) := {k0, khalf}
  have hne : k0 ≠ khalf := by
    intro h
    have hv := congrArg Fin.val h
    have hpos : 0 < 2 ^ (m - 1) := by positivity
    simp only [k0, khalf] at hv
    omega
  have hS0_card : S0.card = 2 := Finset.card_pair hne
  have hsub : S0 ⊆ matchingSet n := by
    intro k hk
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hk
    rw [mem_matchingSet_iff]
    rcases hk with rfl | rfl
    · exact (sub_eq_finXor_forall_rows_iff hm k0).mpr (Or.inl rfl) n
    · exact (sub_eq_finXor_forall_rows_iff hm khalf).mpr (Or.inr rfl) n
  have hcard : (matchingSet n).card ≤ S0.card := by
    rw [hS0_card, (card_matchingSet_eq_two_iff hm n).mpr hn]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Combined statement of Corollary 5: extrema of $|S_n|$ across
$n \in \{0, \ldots, 2^m - 1\}$. -/
theorem cor_matching_set_extremes {m : ℕ} (hm : 2 ≤ m) (n : Fin (2 ^ m)) :
    (2 ≤ (matchingSet n).card) ∧
    ((matchingSet n).card ≤ 2 ^ m) ∧
    ((matchingSet n).card = 2 ^ m ↔ (n.val = 2 ^ m - 1 ∨ n.val = 2 ^ (m - 1) - 1)) ∧
    ((matchingSet n).card = 2 ↔ (n.val = 0 ∨ n.val = 2 ^ (m - 1))) ∧
    (n.val = 0 ∨ n.val = 2 ^ (m - 1) →
      matchingSet n =
        {⟨0, by positivity⟩,
         ⟨2 ^ (m - 1), Nat.pow_lt_pow_right Nat.one_lt_two (by omega)⟩}) :=
  ⟨two_le_card_matchingSet hm n, card_matchingSet_le_two_pow n,
   card_matchingSet_eq_two_pow_iff hm n, card_matchingSet_eq_two_iff hm n,
   matchingSet_of_min hm⟩

end MatchingSetStructure

end Papers.arxiv_2607_15293
