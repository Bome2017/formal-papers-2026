module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Positive and Negative Rotations, Circular Permutations, and Dihedral Symmetries

Foundational definitions and preliminary results for pattern avoidance in permutations and their
rotations (`arXiv:2607.20750v1`, Sections 1 and 2), formalized under standard Lean axioms on
`Equiv.Perm (Fin n)` and `PatternPerm`:
- Positive and negative rotations (`posRot`, `negRot`, `patternPosRot`, `patternNegRot`), modular
  and piecewise evaluation formulas on `Fin n` (including `val_finRotate_pow`, `finRotate_pow_self`,
  and `val_finRotate_inv_pow`), concrete length-3 rotation tables, and shift composition laws.
- Circular permutations (`circularOrbit`), orbit cardinality and invariance, pattern containment
  and avoidance on circular permutations (`CircularContainsPattern`, `circularAvoidsFinset`), and
  rotational pattern-avoidance chain finsets (`posRotChainFinset`, `negRotChainFinset`,
  `posRotCommonFinset`, `posRot2ChainFinset`, `posRot3ChainFinset`, `posRotSelfChainFinset`),
  together with the orbit-partition identity `|S_n^{(n)}(q)| = n |Av_n[q]|` and concrete examples.
- Clockwise-to-counterclockwise bijection `posRotChainEquivNegRotChain` and cardinality equality
  `card_posRotChainFinset_eq_negRotChainFinset`, permutation complement and reverse
  (`permComplement`, `permReverse`) with the dihedral conjugation identity
  `revPerm_mul_finRotate_mul_revPerm` and reversal-rotation intertwining `permReverse_posRot`,
  complement/reverse chain bijections and Wilf-equivalence symmetries, induced subpermutations on
  value subsets (`SetPerm`, `IsSubpermOn`), and monotone-orbit avoidance helpers.

## Main declarations

- `Papers.arxiv_2607_20750.val_finRotate_pow`,
  `Papers.arxiv_2607_20750.finRotate_pow_self`,
  `Papers.arxiv_2607_20750.val_finRotate_inv_pow`,
  `Papers.arxiv_2607_20750.revPerm_mul_finRotate_mul_revPerm`: cyclic shift and dihedral
  identities on `finRotate n`.
- `Papers.arxiv_2607_20750.posRot`, `Papers.arxiv_2607_20750.negRot`,
  `Papers.arxiv_2607_20750.patternPosRot`, `Papers.arxiv_2607_20750.patternNegRot`,
  `Papers.arxiv_2607_20750.posRot_apply`, `Papers.arxiv_2607_20750.negRot_apply`,
  `Papers.arxiv_2607_20750.negRot_posRot_eq`, `Papers.arxiv_2607_20750.posRot_negRot_eq`,
  `Papers.arxiv_2607_20750.posRot_add_shift`: positive and negative rotations, piecewise index
  formulas, and shift cancellation/addition laws.
- `Papers.arxiv_2607_20750.circularOrbit`, `Papers.arxiv_2607_20750.card_circularOrbit`,
  `Papers.arxiv_2607_20750.CircularContainsPattern`,
  `Papers.arxiv_2607_20750.circularAvoidsFinset`,
  `Papers.arxiv_2607_20750.posRotChainFinset`, `Papers.arxiv_2607_20750.negRotChainFinset`,
  `Papers.arxiv_2607_20750.posRotCommonFinset`, `Papers.arxiv_2607_20750.posRot2ChainFinset`,
  `Papers.arxiv_2607_20750.posRot3ChainFinset`, `Papers.arxiv_2607_20750.posRotSelfChainFinset`,
  `Papers.arxiv_2607_20750.card_posRotCommonFinset_self`: circular permutations and rotational
  avoidance finsets.
- `Papers.arxiv_2607_20750.posRotChainEquivNegRotChain`,
  `Papers.arxiv_2607_20750.card_posRotChainFinset_eq_negRotChainFinset`: bijection and
  cardinality identity between positive and reversed negative rotational chains.
- `Papers.arxiv_2607_20750.permComplement`, `Papers.arxiv_2607_20750.permReverse`,
  `Papers.arxiv_2607_20750.permComplement_posRot`, `Papers.arxiv_2607_20750.permReverse_posRot`,
  `Papers.arxiv_2607_20750.posRotChainComplementEquiv`,
  `Papers.arxiv_2607_20750.posRotChainReverseEquiv`,
  `Papers.arxiv_2607_20750.card_posRotChainFinset_complement`,
  `Papers.arxiv_2607_20750.card_posRotChainFinset_reverse`: complement and reverse symmetries of
  rotations and rotational avoidance chains.
- `Papers.arxiv_2607_20750.SetPerm`, `Papers.arxiv_2607_20750.IsSubpermOn`,
  `Papers.arxiv_2607_20750.isSubpermOn_implies_subset`,
  `Papers.arxiv_2607_20750.existsUnique_isSubpermOn`: permutations of finite subsets of `ℕ` and
  induced subpermutations.
- `Papers.arxiv_2607_20750.posRot_revPerm_avoidsPattern_perm123`,
  `Papers.arxiv_2607_20750.posRot_revPerm_avoidsPattern_perm231`,
  `Papers.arxiv_2607_20750.posRot_revPerm_avoidsPattern_perm312`,
  `Papers.arxiv_2607_20750.posRot_one_avoidsPattern_perm321`,
  `Papers.arxiv_2607_20750.posRot_one_avoidsPattern_perm213`,
  `Papers.arxiv_2607_20750.posRot_one_avoidsPattern_perm132`: pattern-avoidance properties of
  rotations of monotone permutations.

## Source correspondence

Sections 1 and 2 of `Rotations_7-22-2026.tex` (`arXiv:2607.20750v1`):
- Section 1: `posRot`, `circularOrbit`, `CircularContainsPattern`,
  `circularAvoidsFinset`, `posRotChainFinset`, `posRotCommonFinset`, `posRot2ChainFinset`,
  `posRot3ChainFinset`, `posRotSelfChainFinset`, `posRotCommonFinset_one`,
  `posRotCommonFinset_subset_of_le`, `card_posRotCommonFinset_self`, Example 1.2
  (`example12_rotations`, `example12_circularOrbit`), and Example 1.3 (`example13_mem_two`,
  `example13_notMem_three`).
- Section 2:
  - Definition 2.1: `negRot`, `patternNegRot`, `negRot_apply`, `negRotChainFinset`.
  - Lemma 2.2: `posRotChainEquivNegRotChain`,
    `card_posRotChainFinset_eq_negRotChainFinset`.
  - Definition 2.3: `permComplement`, `permReverse`,
    `val_permComplement_add_one`, `permReverse_apply`, `avoidsPattern_permComplement_iff`,
    `avoidsPattern_permReverse_iff`.
  - Lemma 2.4: `permReverse_posRot`,
    `patternReverse_patternPosRot`.
  - Theorem 2.5: `posRotChainComplementEquiv`,
    `posRotChainReverseEquiv`, `card_posRotChainFinset_complement`,
    `card_posRotChainFinset_reverse`, `card_posRotCommonFinset_complement`,
    `card_posRotCommonFinset_reverse`, `card_posRot2ChainFinset_complement`,
    `card_posRot2ChainFinset_reverse`, `card_posRot2ChainFinset_revComplement`.
  - Definition 2.6 and example: `SetPerm`, `IsSubpermOn`, `isSubpermOn_implies_subset`,
    `existsUnique_isSubpermOn`, `isSubpermOn_example26`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20750

/-! ### 1. Positive and negative rotations -/

section Rotations

/-- Modular index formula for powers of `finRotate n` when `0 < n`. -/
theorem val_finRotate_pow {n : ℕ} (hn : 0 < n) (s : ℕ) (i : Fin n) :
    ((finRotate n ^ s) i).val = (i.val + s) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction s with
  | zero =>
    change i.val = (i.val + 0) % (m + 1)
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
    by_cases hj : (finRotate (m + 1) ^ s) i = Fin.last m
    · rw [ite_eq_left hj]
      have hjv : (i.val + s) % (m + 1) = m := ih.symm.trans (congrArg Fin.val hj)
      have hmod : (i.val + (s + 1)) % (m + 1) = ((i.val + s) % (m + 1) + 1) % (m + 1) := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod]
      rw [hmod, hjv, Nat.mod_self]
    · rw [ite_eq_right hj]
      have hjlt : ((finRotate (m + 1) ^ s) i).val < m := Fin.val_lt_last hj
      have hmod : (i.val + (s + 1)) % (m + 1) = ((i.val + s) % (m + 1) + 1) % (m + 1) := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod]
      rw [hmod, ← ih, Nat.mod_eq_of_lt (Nat.succ_lt_succ hjlt)]

/-- The `n`-th power of `finRotate n` is the identity permutation. -/
theorem finRotate_pow_self (n : ℕ) : finRotate n ^ n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact pow_zero _
  · ext i
    rw [val_finRotate_pow hn n i, Equiv.Perm.one_apply, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]

private lemma finRotate_inv_pow_eq {n : ℕ} (hn : 0 < n) (s : ℕ) :
    (finRotate n)⁻¹ ^ s = finRotate n ^ (n - s % n) := by
  have hmul : finRotate n ^ (n - s % n) * finRotate n ^ s = 1 := by
    calc finRotate n ^ (n - s % n) * finRotate n ^ s
        = finRotate n ^ (n - s % n) * finRotate n ^ (s % n + n * (s / n)) := by
            rw [Nat.mod_add_div]
      _ = finRotate n ^ (n - s % n + s % n) * (finRotate n ^ n) ^ (s / n) := by
            rw [pow_add, ← mul_assoc, ← pow_add, pow_mul]
      _ = 1 := by
            have hlt : s % n < n := Nat.mod_lt s hn
            rw [show n - s % n + s % n = n by omega, finRotate_pow_self, one_pow, mul_one]
  rw [inv_pow]
  exact (mul_eq_one_iff_eq_inv.mp hmul).symm

/-- Modular index formula for powers of `(finRotate n)⁻¹` when `0 < n`. -/
theorem val_finRotate_inv_pow {n : ℕ} (hn : 0 < n) (s : ℕ) (i : Fin n) :
    (((finRotate n)⁻¹ ^ s) i).val = (i.val + (n - s % n)) % n := by
  rw [finRotate_inv_pow_eq hn s, val_finRotate_pow hn]

/-- The `k`-th positive rotation `p^{(k)}` of `p : Equiv.Perm (Fin n)`, moving the first `k - 1`
entries of `p` cyclically to the end (`posRot p 1 = p`). -/
def posRot {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) :=
  p * finRotate n ^ (k - 1)

/-- The `k`-th negative rotation `p^{(k)'}` of `p : Equiv.Perm (Fin n)`, moving the last `k - 1`
entries of `p` cyclically to the front (`negRot p 1 = p`). -/
def negRot {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) :=
  p * (finRotate n)⁻¹ ^ (k - 1)

/-- The `k`-th positive rotation of a nonempty pattern `q : PatternPerm`. -/
def patternPosRot (q : PatternPerm) (k : ℕ) : PatternPerm :=
  PatternPerm.ofPerm q.size_pos (posRot q.perm k)

/-- The `k`-th negative rotation of a nonempty pattern `q : PatternPerm`. -/
def patternNegRot (q : PatternPerm) (k : ℕ) : PatternPerm :=
  PatternPerm.ofPerm q.size_pos (negRot q.perm k)

theorem posRot_def {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    posRot p k = p * finRotate n ^ (k - 1) := rfl

theorem negRot_def {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    negRot p k = p * (finRotate n)⁻¹ ^ (k - 1) := rfl

theorem patternPosRot_def (q : PatternPerm) (k : ℕ) :
    patternPosRot q k = PatternPerm.ofPerm q.size_pos (posRot q.perm k) := rfl

theorem patternNegRot_def (q : PatternPerm) (k : ℕ) :
    patternNegRot q k = PatternPerm.ofPerm q.size_pos (negRot q.perm k) := rfl

@[simp, grind =] theorem posRot_zero {n : ℕ} (p : Equiv.Perm (Fin n)) : posRot p 0 = p := by
  simp [posRot]

@[simp, grind =] theorem negRot_zero {n : ℕ} (p : Equiv.Perm (Fin n)) : negRot p 0 = p := by
  simp [negRot]

@[simp, grind =] theorem posRot_one {n : ℕ} (p : Equiv.Perm (Fin n)) : posRot p 1 = p := by
  simp [posRot]

@[simp, grind =] theorem negRot_one {n : ℕ} (p : Equiv.Perm (Fin n)) : negRot p 1 = p := by
  simp [negRot]

@[simp, grind =] theorem size_patternPosRot (q : PatternPerm) (k : ℕ) :
    (patternPosRot q k).size = q.size := rfl

@[simp, grind =] theorem size_patternNegRot (q : PatternPerm) (k : ℕ) :
    (patternNegRot q k).size = q.size := rfl

@[simp, grind =] theorem perm_patternPosRot (q : PatternPerm) (k : ℕ) :
    (patternPosRot q k).perm = posRot q.perm k := rfl

@[simp, grind =] theorem perm_patternNegRot (q : PatternPerm) (k : ℕ) :
    (patternNegRot q k).perm = negRot q.perm k := rfl

@[simp, grind =] theorem patternPosRot_zero (q : PatternPerm) : patternPosRot q 0 = q := by
  simp [patternPosRot]

@[simp, grind =] theorem patternNegRot_zero (q : PatternPerm) : patternNegRot q 0 = q := by
  simp [patternNegRot]

@[simp, grind =] theorem patternPosRot_one (q : PatternPerm) : patternPosRot q 1 = q := by
  simp [patternPosRot]

@[simp, grind =] theorem patternNegRot_one (q : PatternPerm) : patternNegRot q 1 = q := by
  simp [patternNegRot]

/-- On the initial segment `i.val < n - (k - 1)`, `posRot p k` shifts indices forward by `k - 1`. -/
theorem posRot_apply_of_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} {i : Fin n}
    (hi : i.val < n - (k - 1)) :
    posRot p k i = p ⟨i.val + (k - 1), by omega⟩ := by
  rw [posRot, Equiv.Perm.mul_apply]
  congr 1
  ext
  rw [val_finRotate_pow (by omega) (k - 1) i]
  exact Nat.mod_eq_of_lt (by omega)

/-- On the wraparound segment `n - (k - 1) ≤ i.val` (for `k ≤ n`), `posRot p k` wraps to
`i.val - (n - (k - 1))`. -/
theorem posRot_apply_of_ge {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} (hkn : k ≤ n) {i : Fin n}
    (hi : n - (k - 1) ≤ i.val) :
    posRot p k i = p ⟨i.val - (n - (k - 1)), by have := i.isLt; omega⟩ := by
  have hn : 0 < n := by have := i.isLt; omega
  rw [posRot, Equiv.Perm.mul_apply]
  congr 1
  ext
  rw [val_finRotate_pow hn (k - 1) i]
  have hsum : i.val + (k - 1) = n + (i.val - (n - (k - 1))) := by have := i.isLt; omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

/-- Piecewise evaluation of `posRot p k` for `k ≤ n`. -/
theorem posRot_apply {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} (hkn : k ≤ n) (i : Fin n) :
    posRot p k i =
      if hi : i.val < n - (k - 1) then p ⟨i.val + (k - 1), by omega⟩
      else p ⟨i.val - (n - (k - 1)), by have := i.isLt; omega⟩ := by
  split_ifs with hi
  · exact posRot_apply_of_lt p hi
  · exact posRot_apply_of_ge p hkn (Nat.le_of_not_lt hi)

/-- On the wraparound prefix `i.val < k - 1` (for `k ≤ n`), `negRot p k` evaluates `p` at
`n - k + 1 + i.val`. -/
theorem negRot_apply_of_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} (hkn : k ≤ n) {i : Fin n}
    (hi : i.val < k - 1) :
    negRot p k i = p ⟨n - k + 1 + i.val, by omega⟩ := by
  have hn : 0 < n := by omega
  rw [negRot, Equiv.Perm.mul_apply]
  congr 1
  ext
  rw [val_finRotate_inv_pow hn (k - 1) i, Nat.mod_eq_of_lt (by omega : k - 1 < n)]
  have hval : i.val + (n - (k - 1)) = n - k + 1 + i.val := by omega
  rw [hval, Nat.mod_eq_of_lt (by omega)]

/-- On the suffix `k - 1 ≤ i.val`, `negRot p k` shifts indices backward by `k - 1`. -/
theorem negRot_apply_of_ge {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} {i : Fin n}
    (hi : k - 1 ≤ i.val) :
    negRot p k i = p ⟨i.val - (k - 1), by have := i.isLt; omega⟩ := by
  have hn : 0 < n := by have := i.isLt; omega
  rw [negRot, Equiv.Perm.mul_apply]
  congr 1
  ext
  rw [val_finRotate_inv_pow hn (k - 1) i, Nat.mod_eq_of_lt (by have := i.isLt; omega : k - 1 < n)]
  have hsum : i.val + (n - (k - 1)) = n + (i.val - (k - 1)) := by have := i.isLt; omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

/-- Piecewise evaluation of `negRot p k` for `k ≤ n`. -/
theorem negRot_apply {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} (hkn : k ≤ n) (i : Fin n) :
    negRot p k i =
      if hi : i.val < k - 1 then p ⟨n - k + 1 + i.val, by omega⟩
      else p ⟨i.val - (k - 1), by have := i.isLt; omega⟩ := by
  split_ifs with hi
  · exact negRot_apply_of_lt p hkn hi
  · exact negRot_apply_of_ge p (Nat.le_of_not_lt hi)

@[simp, grind =] theorem patternPosRot_perm123_two :
    patternPosRot PatternPerm.perm123 2 = PatternPerm.perm231 := by decide

@[simp, grind =] theorem patternPosRot_perm123_three :
    patternPosRot PatternPerm.perm123 3 = PatternPerm.perm312 := by decide

@[simp, grind =] theorem patternPosRot_perm231_two :
    patternPosRot PatternPerm.perm231 2 = PatternPerm.perm312 := by decide

@[simp, grind =] theorem patternPosRot_perm231_three :
    patternPosRot PatternPerm.perm231 3 = PatternPerm.perm123 := by decide

@[simp, grind =] theorem patternPosRot_perm312_two :
    patternPosRot PatternPerm.perm312 2 = PatternPerm.perm123 := by decide

@[simp, grind =] theorem patternPosRot_perm312_three :
    patternPosRot PatternPerm.perm312 3 = PatternPerm.perm231 := by decide

@[simp, grind =] theorem patternPosRot_perm321_two :
    patternPosRot PatternPerm.perm321 2 = PatternPerm.perm213 := by decide

@[simp, grind =] theorem patternPosRot_perm321_three :
    patternPosRot PatternPerm.perm321 3 = PatternPerm.perm132 := by decide

@[simp, grind =] theorem patternPosRot_perm213_two :
    patternPosRot PatternPerm.perm213 2 = PatternPerm.perm132 := by decide

@[simp, grind =] theorem patternPosRot_perm213_three :
    patternPosRot PatternPerm.perm213 3 = PatternPerm.perm321 := by decide

@[simp, grind =] theorem patternPosRot_perm132_two :
    patternPosRot PatternPerm.perm132 2 = PatternPerm.perm321 := by decide

@[simp, grind =] theorem patternPosRot_perm132_three :
    patternPosRot PatternPerm.perm132 3 = PatternPerm.perm213 := by decide

/-- Applying the `j`-th negative rotation to the `k`-th positive rotation (`1 ≤ j ≤ k`) yields the
`(k - j + 1)`-th positive rotation. -/
theorem negRot_posRot_eq {n : ℕ} (p : Equiv.Perm (Fin n)) {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    negRot (posRot p k) j = posRot p (k - j + 1) := by
  have hk : k - 1 = (k - j) + (j - 1) := by omega
  rw [negRot, posRot, posRot, hk, pow_add, inv_pow, mul_assoc, mul_assoc, mul_inv_cancel,
    mul_one, Nat.add_sub_cancel]

/-- Applying the `j`-th positive rotation to the `k`-th negative rotation (`1 ≤ j ≤ k`) yields the
`(k - j + 1)`-th negative rotation. -/
theorem posRot_negRot_eq {n : ℕ} (p : Equiv.Perm (Fin n)) {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    posRot (negRot p k) j = negRot p (k - j + 1) := by
  have hk : k - 1 = (k - j) + (j - 1) := by omega
  rw [posRot, negRot, negRot, hk, pow_add, inv_pow (finRotate n) (j - 1), mul_assoc, mul_assoc,
    inv_mul_cancel, mul_one, Nat.add_sub_cancel]

/-- The `k`-th negative rotation is the left inverse of the `k`-th positive rotation. -/
@[simp, grind =] theorem negRot_posRot_self {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    negRot (posRot p k) k = p := by
  rw [negRot, posRot, inv_pow, mul_assoc, mul_inv_cancel, mul_one]

/-- The `k`-th positive rotation is the left inverse of the `k`-th negative rotation. -/
@[simp, grind =] theorem posRot_negRot_self {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    posRot (negRot p k) k = p := by
  rw [posRot, negRot, inv_pow, mul_assoc, inv_mul_cancel, mul_one]

/-- Composing the `a`-th and `b`-th positive rotations (`1 ≤ a`, `1 ≤ b`) gives the
`(a + b - 1)`-th positive rotation. -/
theorem posRot_add_shift {n : ℕ} (p : Equiv.Perm (Fin n)) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    posRot (posRot p a) b = posRot p (a + b - 1) := by
  have hab : (a - 1) + (b - 1) = a + b - 1 - 1 := by omega
  rw [posRot, posRot, posRot, mul_assoc, ← pow_add, hab]

/-- Composing the `a`-th and `b`-th negative rotations (`1 ≤ a`, `1 ≤ b`) gives the
`(a + b - 1)`-th negative rotation. -/
theorem negRot_add_shift {n : ℕ} (p : Equiv.Perm (Fin n)) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    negRot (negRot p a) b = negRot p (a + b - 1) := by
  have hab : (a - 1) + (b - 1) = a + b - 1 - 1 := by omega
  rw [negRot, negRot, negRot, mul_assoc, ← pow_add, hab]

/-- Positive rotation is periodic in the shift index with period `n` for `1 ≤ k`. -/
theorem posRot_add_self {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    posRot p (k + n) = posRot p k := by
  have hsub : k + n - 1 = (k - 1) + n := by omega
  rw [posRot, posRot, hsub, pow_add, finRotate_pow_self, mul_one]

/-- For fixed `k`, the `k`-th positive rotation `p ↦ posRot p k` is injective. -/
theorem posRot_left_injective {n : ℕ} (k : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin n) ↦ posRot p k) :=
  fun _ _ h ↦ mul_right_cancel h

/-- For fixed `k`, the `k`-th negative rotation `p ↦ negRot p k` is injective. -/
theorem negRot_left_injective {n : ℕ} (k : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin n) ↦ negRot p k) :=
  fun _ _ h ↦ mul_right_cancel h

end Rotations

/-! ### 2. Circular permutations and rotational avoidance finsets -/

section CircularAndChains

/-- The circular permutation `[p] = {p^{(1)}, ..., p^{(n)}}` generated by `p : Equiv.Perm (Fin n)`.
-/
def circularOrbit {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.Icc 1 n).image (posRot p)

theorem circularOrbit_def {n : ℕ} (p : Equiv.Perm (Fin n)) :
    circularOrbit p = (Finset.Icc 1 n).image (posRot p) := rfl

@[simp, grind =] theorem mem_circularOrbit {n : ℕ} {p q : Equiv.Perm (Fin n)} :
    q ∈ circularOrbit p ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ posRot p k = q := by
  simp only [circularOrbit, Finset.mem_image, Finset.mem_Icc, and_assoc]

/-- Every permutation of positive length belongs to its own circular permutation `[p]`. -/
theorem self_mem_circularOrbit {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    p ∈ circularOrbit p :=
  mem_circularOrbit.mpr ⟨1, le_rfl, hn, posRot_one p⟩

/-- Any rotation `posRot p k` with `1 ≤ k ≤ n` belongs to `circularOrbit p`. -/
theorem posRot_mem_circularOrbit {n : ℕ} (p : Equiv.Perm (Fin n)) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) : posRot p k ∈ circularOrbit p :=
  mem_circularOrbit.mpr ⟨k, hk, hkn, rfl⟩

/-- Rotating a permutation does not change its circular permutation `[p]`. -/
@[simp, grind =] theorem circularOrbit_posRot {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    circularOrbit (posRot p k) = circularOrbit p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [circularOrbit]
  have hk_red : posRot p k = posRot p ((k - 1) % n + 1) := by
    rw [posRot, posRot]
    congr 1
    conv_lhs => rw [← Nat.mod_add_div (k - 1) n, pow_add, pow_mul, finRotate_pow_self, one_pow,
      mul_one]
    rw [Nat.add_sub_cancel]
  rw [hk_red]
  set k' := (k - 1) % n + 1
  have hk1 : 1 ≤ k' := by omega
  have hkn : k' ≤ n := by have := Nat.mod_lt (k - 1) hn; omega
  ext q
  simp only [mem_circularOrbit]
  constructor
  · rintro ⟨j, hj1, hjn, rfl⟩
    rw [posRot_add_shift p hk1 hj1]
    by_cases hle : k' + j - 1 ≤ n
    · exact ⟨k' + j - 1, by omega, hle, rfl⟩
    · refine ⟨k' + j - 1 - n, by omega, by omega, ?_⟩
      exact (posRot_add_self p (by omega : 1 ≤ k' + j - 1 - n)).symm.trans
        (congrArg (posRot p) (by omega))
  · rintro ⟨m, hm1, hmn, rfl⟩
    by_cases hle : k' ≤ m
    · refine ⟨m - k' + 1, by omega, by omega, ?_⟩
      rw [posRot_add_shift p hk1 (by omega), show k' + (m - k' + 1) - 1 = m by omega]
    · refine ⟨m + n - k' + 1, by omega, by omega, ?_⟩
      rw [posRot_add_shift p hk1 (by omega), show k' + (m + n - k' + 1) - 1 = m + n by omega,
        posRot_add_self p hm1]

/-- For `1 ≤ n`, two permutations generate the same circular orbit iff one lies in the other's
orbit. -/
theorem circularOrbit_eq_iff {n : ℕ} (hn : 1 ≤ n) {p q : Equiv.Perm (Fin n)} :
    circularOrbit p = circularOrbit q ↔ q ∈ circularOrbit p := by
  refine ⟨fun h ↦ h ▸ self_mem_circularOrbit hn q, ?_⟩
  rw [mem_circularOrbit]
  rintro ⟨k, _, _, rfl⟩
  exact (circularOrbit_posRot p k).symm

/-- Every circular permutation `[p]` on `Fin n` has cardinality `n`. -/
@[simp, grind =] theorem card_circularOrbit {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (circularOrbit p).card = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [circularOrbit]
  rw [circularOrbit, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    have h0 : posRot p k₁ ⟨0, hn⟩ = posRot p k₂ ⟨0, hn⟩ :=
      congrArg (fun f : Equiv.Perm (Fin n) ↦ f ⟨0, hn⟩) heq
    rw [posRot_apply_of_lt p (by dsimp; omega), posRot_apply_of_lt p (by dsimp; omega)] at h0
    have hinj : 0 + (k₁ - 1) = 0 + (k₂ - 1) := congrArg Fin.val (p.injective h0)
    omega

/-- A finite set `C` of permutations contains the pattern `q` when at least one member `p' ∈ C`
contains `q`. -/
def CircularContainsPattern {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) (q : PatternPerm) : Prop :=
  ∃ p' ∈ C, p'.ContainsPattern q

theorem circularContainsPattern_def {n : ℕ} (C : Finset (Equiv.Perm (Fin n))) (q : PatternPerm) :
    CircularContainsPattern C q ↔ ∃ p' ∈ C, p'.ContainsPattern q := Iff.rfl

@[simp, grind =] theorem circularContainsPattern_iff {n : ℕ} (C : Finset (Equiv.Perm (Fin n)))
    (q : PatternPerm) :
    CircularContainsPattern C q ↔ ∃ p' ∈ C, p'.ContainsPattern q := Iff.rfl

/-- Computable decidability of `CircularContainsPattern`. -/
instance instDecidableCircularContainsPattern {n : ℕ} (C : Finset (Equiv.Perm (Fin n)))
    (q : PatternPerm) : Decidable (CircularContainsPattern C q) :=
  inferInstanceAs (Decidable (∃ p' ∈ C, p'.ContainsPattern q))

/-- The finset `Av_n[q]` of circular permutations of `Fin n` avoiding `q`. -/
def circularAvoidsFinset (n : ℕ) (q : PatternPerm) : Finset (Finset (Equiv.Perm (Fin n))) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).image circularOrbit).filter
    (fun C ↦ ¬ CircularContainsPattern C q)

theorem circularAvoidsFinset_def (n : ℕ) (q : PatternPerm) :
    circularAvoidsFinset n q =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).image circularOrbit).filter
        (fun C ↦ ¬ CircularContainsPattern C q) := rfl

@[simp, grind =] theorem mem_circularAvoidsFinset {n : ℕ} {q : PatternPerm}
    {C : Finset (Equiv.Perm (Fin n))} :
    C ∈ circularAvoidsFinset n q ↔
      (∃ p : Equiv.Perm (Fin n), circularOrbit p = C) ∧ ¬ CircularContainsPattern C q := by
  simp [circularAvoidsFinset]

/-- The finset `S_n^{(k)}(q_1 : ... : q_k)` of permutations `p` of `Fin n` whose `i`-th positive
rotation avoids `q i` for all `i : Fin k`. -/
def posRotChainFinset (n k : ℕ) (q : Fin k → PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦ ∀ i : Fin k, (posRot p (i.val + 1)).AvoidsPattern (q i)

theorem posRotChainFinset_def (n k : ℕ) (q : Fin k → PatternPerm) :
    posRotChainFinset n k q =
      Finset.univ.filter fun p ↦ ∀ i : Fin k, (posRot p (i.val + 1)).AvoidsPattern (q i) := rfl

@[simp, grind =] theorem mem_posRotChainFinset {n k : ℕ} {q : Fin k → PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ posRotChainFinset n k q ↔
      ∀ i : Fin k, (posRot p (i.val + 1)).AvoidsPattern (q i) := by
  simp [posRotChainFinset]

/-- The finset `S_n^{(k)'}(q_1 : ... : q_k)` of permutations `p` of `Fin n` whose `i`-th negative
rotation avoids `q i` for all `i : Fin k`. -/
def negRotChainFinset (n k : ℕ) (q : Fin k → PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦ ∀ i : Fin k, (negRot p (i.val + 1)).AvoidsPattern (q i)

theorem negRotChainFinset_def (n k : ℕ) (q : Fin k → PatternPerm) :
    negRotChainFinset n k q =
      Finset.univ.filter fun p ↦ ∀ i : Fin k, (negRot p (i.val + 1)).AvoidsPattern (q i) := rfl

@[simp, grind =] theorem mem_negRotChainFinset {n k : ℕ} {q : Fin k → PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ negRotChainFinset n k q ↔
      ∀ i : Fin k, (negRot p (i.val + 1)).AvoidsPattern (q i) := by
  simp [negRotChainFinset]

/-- The finset `S_n^{(k)}(q)` of permutations of `Fin n` whose first `k` positive rotations all
avoid the common pattern `q`. -/
def posRotCommonFinset (n k : ℕ) (q : PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  posRotChainFinset n k (fun _ ↦ q)

theorem posRotCommonFinset_def (n k : ℕ) (q : PatternPerm) :
    posRotCommonFinset n k q = posRotChainFinset n k (fun _ ↦ q) := rfl

@[simp, grind =] theorem mem_posRotCommonFinset {n k : ℕ} {q : PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ posRotCommonFinset n k q ↔ ∀ i : Fin k, (posRot p (i.val + 1)).AvoidsPattern q := by
  simp [posRotCommonFinset]

/-- Membership in `posRotCommonFinset n k q` expressed over 1-indexed shifts `1 ≤ j ≤ k`. -/
theorem mem_posRotCommonFinset_iff_forall_le {n k : ℕ} {q : PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ posRotCommonFinset n k q ↔
      ∀ j, 1 ≤ j → j ≤ k → (posRot p j).AvoidsPattern q := by
  rw [mem_posRotCommonFinset]
  refine ⟨fun h j hj1 hjk ↦ ?_, fun h i ↦ h (i.val + 1) (by omega) (by omega)⟩
  simpa only [show j - 1 + 1 = j by omega] using h ⟨j - 1, by omega⟩

/-- The finset `S_n^{(2)}(q₁ : q₂)` of permutations `p` of `Fin n` avoiding `q₁` whose second
positive rotation `p^{(2)}` avoids `q₂`. -/
def posRot2ChainFinset (n : ℕ) (q₁ q₂ : PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  posRotChainFinset n 2 ![q₁, q₂]

theorem posRot2ChainFinset_def (n : ℕ) (q₁ q₂ : PatternPerm) :
    posRot2ChainFinset n q₁ q₂ = posRotChainFinset n 2 ![q₁, q₂] := rfl

@[simp, grind =] theorem mem_posRot2ChainFinset {n : ℕ} {q₁ q₂ : PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ posRot2ChainFinset n q₁ q₂ ↔ p.AvoidsPattern q₁ ∧ (posRot p 2).AvoidsPattern q₂ := by
  rw [posRot2ChainFinset, mem_posRotChainFinset, Fin.forall_fin_two]
  simp

/-- The finset `S_n^{(3)}(q₁ : q₂ : q₃)` of permutations `p` of `Fin n` such that `p` avoids `q₁`,
`p^{(2)}` avoids `q₂`, and `p^{(3)}` avoids `q₃`. -/
def posRot3ChainFinset (n : ℕ) (q₁ q₂ q₃ : PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  posRotChainFinset n 3 ![q₁, q₂, q₃]

theorem posRot3ChainFinset_def (n : ℕ) (q₁ q₂ q₃ : PatternPerm) :
    posRot3ChainFinset n q₁ q₂ q₃ = posRotChainFinset n 3 ![q₁, q₂, q₃] := rfl

@[simp, grind =] theorem mem_posRot3ChainFinset {n : ℕ} {q₁ q₂ q₃ : PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ posRot3ChainFinset n q₁ q₂ q₃ ↔
      p.AvoidsPattern q₁ ∧ (posRot p 2).AvoidsPattern q₂ ∧ (posRot p 3).AvoidsPattern q₃ := by
  rw [posRot3ChainFinset, mem_posRotChainFinset]
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩, ?_⟩
  rintro ⟨h0, h1, h2⟩ i
  fin_cases i <;> simpa

/-- The self-rotational chain finset `S_n^{(|q|)}(q : q^{(2)} : ... : q^{(|q|)})` in which each of
the first `|q|` positive rotations avoids the corresponding rotation of `q`. -/
def posRotSelfChainFinset (n : ℕ) (q : PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  posRotChainFinset n q.size (fun i ↦ patternPosRot q (i.val + 1))

theorem posRotSelfChainFinset_def (n : ℕ) (q : PatternPerm) :
    posRotSelfChainFinset n q =
      posRotChainFinset n q.size (fun i ↦ patternPosRot q (i.val + 1)) := rfl

@[simp, grind =] theorem mem_posRotSelfChainFinset {n : ℕ} {q : PatternPerm}
    {p : Equiv.Perm (Fin n)} :
    p ∈ posRotSelfChainFinset n q ↔
      ∀ i : Fin q.size, (posRot p (i.val + 1)).AvoidsPattern (patternPosRot q (i.val + 1)) := by
  simp [posRotSelfChainFinset]

/-- When `q` has length `3`, `posRotSelfChainFinset n q` coincides with
`posRot3ChainFinset n q (patternPosRot q 2) (patternPosRot q 3)`. -/
theorem posRotSelfChainFinset_of_size_three (n : ℕ) {q : PatternPerm} (hq : q.size = 3) :
    posRotSelfChainFinset n q =
      posRot3ChainFinset n q (patternPosRot q 2) (patternPosRot q 3) := by
  ext p
  rw [mem_posRotSelfChainFinset, mem_posRot3ChainFinset]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h ⟨0, by omega⟩
    · simpa using h ⟨1, by omega⟩
    · simpa using h ⟨2, by omega⟩
  · rintro ⟨h1, h2, h3⟩ i
    have hi : i.val < 3 := hq ▸ i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h0 | h0 | h0 <;>
      simpa [h0]

/-- Avoiding a common pattern on the first rotation alone recovers `Equiv.Perm.avoidsFinset n q`. -/
@[simp, grind =] theorem posRotCommonFinset_one (n : ℕ) (q : PatternPerm) :
    posRotCommonFinset n 1 q = Equiv.Perm.avoidsFinset n q := by
  ext p
  simp

/-- Increasing the number of required rotations shrinks `posRotCommonFinset`. -/
theorem posRotCommonFinset_subset_of_le {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (q : PatternPerm) :
    posRotCommonFinset n k₂ q ⊆ posRotCommonFinset n k₁ q := by
  intro p hp
  rw [mem_posRotCommonFinset] at hp ⊢
  intro i
  exact hp ⟨i.val, i.isLt.trans_le h⟩

/-- Partitioning `S_n^{(n)}(q)` into circular orbits gives `|S_n^{(n)}(q)| = n |Av_n[q]|` for
`1 ≤ n`. -/
theorem card_posRotCommonFinset_self {n : ℕ} (hn : 1 ≤ n) (q : PatternPerm) :
    (posRotCommonFinset n n q).card = n * (circularAvoidsFinset n q).card := by
  have hbi : posRotCommonFinset n n q = (circularAvoidsFinset n q).biUnion id := by
    ext p
    simp only [mem_posRotCommonFinset_iff_forall_le, Finset.mem_biUnion, mem_circularAvoidsFinset,
      circularContainsPattern_iff, id_eq]
    constructor
    · intro hp
      refine ⟨circularOrbit p, ⟨⟨p, rfl⟩, ?_⟩, self_mem_circularOrbit hn p⟩
      rintro ⟨p', hp', hcont⟩
      rcases mem_circularOrbit.mp hp' with ⟨j, hj1, hjn, rfl⟩
      exact hp j hj1 hjn hcont
    · rintro ⟨C, ⟨⟨p₀, rfl⟩, hno⟩, hpC⟩ j hj1 hjn hcont
      have heq : circularOrbit p = circularOrbit p₀ := ((circularOrbit_eq_iff hn).mpr hpC).symm
      exact hno ⟨posRot p j, heq ▸ posRot_mem_circularOrbit p hj1 hjn, hcont⟩
  have hdisj : (circularAvoidsFinset n q : Set (Finset (Equiv.Perm (Fin n)))).PairwiseDisjoint id :=
    fun C₁ hC₁ C₂ hC₂ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      rcases (mem_circularAvoidsFinset.mp hC₁).1 with ⟨p₁, rfl⟩
      rcases (mem_circularAvoidsFinset.mp hC₂).1 with ⟨p₂, rfl⟩
      have h1 : circularOrbit p = circularOrbit p₁ := ((circularOrbit_eq_iff hn).mpr hp₁).symm
      have h2 : circularOrbit p = circularOrbit p₂ := ((circularOrbit_eq_iff hn).mpr hp₂).symm
      exact hne (h1.symm.trans h2)
  rw [hbi, Finset.card_biUnion hdisj]
  have hcard : ∀ C ∈ circularAvoidsFinset n q, (id C).card = n := fun C hC ↦ by
    rcases (mem_circularAvoidsFinset.mp hC).1 with ⟨p, rfl⟩
    exact card_circularOrbit p
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The permutation `2756431 ∈ S_7` used in the circular-permutation example. -/
def example12Perm : PatternPerm :=
  PatternPerm.ofList [2, 7, 5, 6, 4, 3, 1] (by decide) (by decide) (by decide)

private lemma posRot_eq_of_val {n : ℕ} (hn : 0 < n) {p q : Equiv.Perm (Fin n)} {k : ℕ}
    (h : ∀ i : Fin n, (p ⟨(i.val + (k - 1)) % n, Nat.mod_lt _ hn⟩).val = (q i).val) :
    posRot p k = q := by
  ext i
  have hrot : (finRotate n ^ (k - 1)) i = ⟨(i.val + (k - 1)) % n, Nat.mod_lt _ hn⟩ :=
    Fin.ext (val_finRotate_pow hn (k - 1) i)
  simpa only [posRot, Equiv.Perm.mul_apply, hrot] using h i

/-- Evaluation of all positive rotations `p^{(2)}, ..., p^{(7)}` of `2756431 ∈ S_7`. -/
theorem example12_rotations :
    patternPosRot example12Perm 2 =
      PatternPerm.ofList [7, 5, 6, 4, 3, 1, 2] (by decide) (by decide) (by decide) ∧
    patternPosRot example12Perm 3 =
      PatternPerm.ofList [5, 6, 4, 3, 1, 2, 7] (by decide) (by decide) (by decide) ∧
    patternPosRot example12Perm 4 =
      PatternPerm.ofList [6, 4, 3, 1, 2, 7, 5] (by decide) (by decide) (by decide) ∧
    patternPosRot example12Perm 5 =
      PatternPerm.ofList [4, 3, 1, 2, 7, 5, 6] (by decide) (by decide) (by decide) ∧
    patternPosRot example12Perm 6 =
      PatternPerm.ofList [3, 1, 2, 7, 5, 6, 4] (by decide) (by decide) (by decide) ∧
    patternPosRot example12Perm 7 =
      PatternPerm.ofList [1, 2, 7, 5, 6, 4, 3] (by decide) (by decide) (by decide) :=
  ⟨congrArg (PatternPerm.ofPerm (by decide)) (posRot_eq_of_val (by decide) (by decide)),
   congrArg (PatternPerm.ofPerm (by decide)) (posRot_eq_of_val (by decide) (by decide)),
   congrArg (PatternPerm.ofPerm (by decide)) (posRot_eq_of_val (by decide) (by decide)),
   congrArg (PatternPerm.ofPerm (by decide)) (posRot_eq_of_val (by decide) (by decide)),
   congrArg (PatternPerm.ofPerm (by decide)) (posRot_eq_of_val (by decide) (by decide)),
   congrArg (PatternPerm.ofPerm (by decide)) (posRot_eq_of_val (by decide) (by decide))⟩

/-- Explicit set of all seven rotations in the circular permutation `[2756431]`. -/
theorem example12_circularOrbit :
    circularOrbit (example12Perm.perm : Equiv.Perm (Fin 7)) =
      { ((PatternPerm.ofList [2, 7, 5, 6, 4, 3, 1] (by decide) (by decide) (by decide)).perm :
          Equiv.Perm (Fin 7)),
        ((PatternPerm.ofList [7, 5, 6, 4, 3, 1, 2] (by decide) (by decide) (by decide)).perm :
          Equiv.Perm (Fin 7)),
        ((PatternPerm.ofList [5, 6, 4, 3, 1, 2, 7] (by decide) (by decide) (by decide)).perm :
          Equiv.Perm (Fin 7)),
        ((PatternPerm.ofList [6, 4, 3, 1, 2, 7, 5] (by decide) (by decide) (by decide)).perm :
          Equiv.Perm (Fin 7)),
        ((PatternPerm.ofList [4, 3, 1, 2, 7, 5, 6] (by decide) (by decide) (by decide)).perm :
          Equiv.Perm (Fin 7)),
        ((PatternPerm.ofList [3, 1, 2, 7, 5, 6, 4] (by decide) (by decide) (by decide)).perm :
          Equiv.Perm (Fin 7)),
        ((PatternPerm.ofList [1, 2, 7, 5, 6, 4, 3] (by decide) (by decide) (by decide)).perm :
          Equiv.Perm (Fin 7)) } := by
  have hIcc : (Finset.Icc 1 7 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7} := by decide
  change (Finset.Icc 1 7).image (posRot (example12Perm.perm : Equiv.Perm (Fin 7))) = _
  rw [hIcc]
  simp only [Finset.image_insert, Finset.image_singleton, posRot_one]
  have h2 : posRot (example12Perm.perm : Equiv.Perm (Fin 7)) 2 =
      ((PatternPerm.ofList [7, 5, 6, 4, 3, 1, 2] (by decide) (by decide) (by decide)).perm :
        Equiv.Perm (Fin 7)) := posRot_eq_of_val (by decide) (by decide)
  have h3 : posRot (example12Perm.perm : Equiv.Perm (Fin 7)) 3 =
      ((PatternPerm.ofList [5, 6, 4, 3, 1, 2, 7] (by decide) (by decide) (by decide)).perm :
        Equiv.Perm (Fin 7)) := posRot_eq_of_val (by decide) (by decide)
  have h4 : posRot (example12Perm.perm : Equiv.Perm (Fin 7)) 4 =
      ((PatternPerm.ofList [6, 4, 3, 1, 2, 7, 5] (by decide) (by decide) (by decide)).perm :
        Equiv.Perm (Fin 7)) := posRot_eq_of_val (by decide) (by decide)
  have h5 : posRot (example12Perm.perm : Equiv.Perm (Fin 7)) 5 =
      ((PatternPerm.ofList [4, 3, 1, 2, 7, 5, 6] (by decide) (by decide) (by decide)).perm :
        Equiv.Perm (Fin 7)) := posRot_eq_of_val (by decide) (by decide)
  have h6 : posRot (example12Perm.perm : Equiv.Perm (Fin 7)) 6 =
      ((PatternPerm.ofList [3, 1, 2, 7, 5, 6, 4] (by decide) (by decide) (by decide)).perm :
        Equiv.Perm (Fin 7)) := posRot_eq_of_val (by decide) (by decide)
  have h7 : posRot (example12Perm.perm : Equiv.Perm (Fin 7)) 7 =
      ((PatternPerm.ofList [1, 2, 7, 5, 6, 4, 3] (by decide) (by decide) (by decide)).perm :
        Equiv.Perm (Fin 7)) := posRot_eq_of_val (by decide) (by decide)
  rw [h2, h3, h4, h5, h6, h7]
  rfl

/-- The permutation `654231 ∈ S_6` illustrating partial rotational pattern avoidance. -/
def example13Perm : Equiv.Perm (Fin 6) :=
  (PatternPerm.ofList [6, 5, 4, 2, 3, 1] (by decide) (by decide) (by decide)).perm

/-- Both `p = 654231` and `p^{(2)} = 542316` avoid `132`, so `654231 ∈ S_6^{(2)}(132)`. -/
theorem example13_mem_two :
    example13Perm ∈ posRotCommonFinset 6 2 PatternPerm.perm132 := by
  rw [mem_posRotCommonFinset]
  decide

/-- Since `p^{(3)} = 423165` contains `132` (`465`), `654231 ∉ S_6^{(3)}(132)`. -/
theorem example13_notMem_three :
    example13Perm ∉ posRotCommonFinset 6 3 PatternPerm.perm132 := by
  rw [mem_posRotCommonFinset]
  decide

end CircularAndChains

/-! ### 3. Clockwise-counterclockwise bijection, complements, reverses, and subpermutations -/

section SymmetriesAndSubperms

/-- Bijection `p ↦ posRot p k` between `S_n^{(k)}(q_1 : ... : q_k)` and
`S_n^{(k)'}(q_k : q_{k-1} : ... : q_1)`. -/
def posRotChainEquivNegRotChain (n k : ℕ) (q : Fin k → PatternPerm) :
    posRotChainFinset n k q ≃ negRotChainFinset n k (fun i ↦ q i.rev) where
  toFun x := ⟨posRot x.1 k, mem_negRotChainFinset.mpr fun j ↦ by
    have hp := mem_posRotChainFinset.mp x.2 j.rev
    rw [negRot_posRot_eq x.1 (by omega) (by omega)]
    have hidx : k - (j.val + 1) + 1 = j.rev.val + 1 := by rw [Fin.val_rev]
    rwa [hidx]⟩
  invFun y := ⟨negRot y.1 k, mem_posRotChainFinset.mpr fun i ↦ by
    have hσ := mem_negRotChainFinset.mp y.2 i.rev
    rw [Fin.rev_rev] at hσ
    rw [posRot_negRot_eq y.1 (by omega) (by omega)]
    have hidx : k - (i.val + 1) + 1 = i.rev.val + 1 := by rw [Fin.val_rev]
    rwa [hidx]⟩
  left_inv x := Subtype.ext (negRot_posRot_self x.1 k)
  right_inv y := Subtype.ext (posRot_negRot_self y.1 k)

@[simp] theorem posRotChainEquivNegRotChain_apply (n k : ℕ) (q : Fin k → PatternPerm)
    (x : posRotChainFinset n k q) :
    (posRotChainEquivNegRotChain n k q x : Equiv.Perm (Fin n)) = posRot x.1 k := rfl

@[simp] theorem posRotChainEquivNegRotChain_symm_apply (n k : ℕ) (q : Fin k → PatternPerm)
    (y : negRotChainFinset n k (fun i ↦ q i.rev)) :
    ((posRotChainEquivNegRotChain n k q).symm y : Equiv.Perm (Fin n)) = negRot y.1 k := rfl

/-- Cardinality equality `|S_n^{(k)}(q_1 : ... : q_k)| = |S_n^{(k)'}(q_k : ... : q_1)|` for any
`n, k : ℕ` and any tuple of patterns `q : Fin k → PatternPerm`. -/
theorem card_posRotChainFinset_eq_negRotChainFinset (n k : ℕ) (q : Fin k → PatternPerm) :
    (posRotChainFinset n k q).card = (negRotChainFinset n k (fun i ↦ q i.rev)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (posRotChainEquivNegRotChain n k q)

/-- The complement `p^c` of `p : Equiv.Perm (Fin n)`, sending `i ↦ (p i).rev`. -/
def permComplement {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * p

/-- The reverse `p^r` of `p : Equiv.Perm (Fin n)`, sending `i ↦ p i.rev`. -/
def permReverse {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  p * Fin.revPerm

theorem permComplement_def {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permComplement p = Fin.revPerm * p := rfl

theorem permReverse_def {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permReverse p = p * Fin.revPerm := rfl

@[simp, grind =] theorem permComplement_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    permComplement p i = (p i).rev := rfl

@[simp, grind =] theorem permReverse_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    permReverse p i = p i.rev := rfl

/-- Zero-indexed value formula `(p^c i).val = n - 1 - (p i).val`. -/
theorem val_permComplement {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (permComplement p i).val = n - 1 - (p i).val := by
  change ((p i).rev).val = _
  rw [Fin.val_rev]
  omega

/-- One-indexed value formula `(p^c i).val + 1 = n - (p i).val` (matching `p^c(i) = n + 1 - p(i)`).
-/
theorem val_permComplement_add_one {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (permComplement p i).val + 1 = n - (p i).val := by
  rw [val_permComplement]
  have := (p i).isLt
  omega

@[simp, grind =] theorem permComplement_permComplement {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permComplement (permComplement p) = p := by
  ext i
  simp

@[simp, grind =] theorem permReverse_permReverse {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permReverse (permReverse p) = p := by
  ext i
  simp

/-- Complement and reverse commute on `Equiv.Perm (Fin n)`. -/
theorem permComplement_permReverse {n : ℕ} (p : Equiv.Perm (Fin n)) :
    permComplement (permReverse p) = permReverse (permComplement p) :=
  mul_assoc Fin.revPerm p Fin.revPerm

@[simp] theorem permComplement_one {n : ℕ} :
    permComplement (1 : Equiv.Perm (Fin n)) = Fin.revPerm := mul_one _

@[simp] theorem permComplement_revPerm {n : ℕ} :
    permComplement (Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
  ext i
  simp

@[simp] theorem permReverse_one {n : ℕ} :
    permReverse (1 : Equiv.Perm (Fin n)) = Fin.revPerm := one_mul _

@[simp] theorem permReverse_revPerm {n : ℕ} :
    permReverse (Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
  ext i
  simp

theorem ofPerm_permComplement {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    PatternPerm.ofPerm hn (permComplement p) = (PatternPerm.ofPerm hn p).complement :=
  PatternPerm.eq_of_size_eq rfl fun _ ↦ rfl

theorem ofPerm_permReverse {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    PatternPerm.ofPerm hn (permReverse p) = (PatternPerm.ofPerm hn p).reverse :=
  PatternPerm.eq_of_size_eq rfl fun _ ↦ rfl

@[simp, grind =] theorem containsPattern_permComplement_iff {n : ℕ} (p : Equiv.Perm (Fin n))
    (q : PatternPerm) :
    (permComplement p).ContainsPattern q ↔ p.ContainsPattern q.complement :=
  Equiv.Perm.containsPattern_revPerm_mul_iff p q

/-- A permutation's complement avoids `q` iff the permutation avoids `q.complement`. -/
@[grind =] theorem avoidsPattern_permComplement_iff {n : ℕ} (p : Equiv.Perm (Fin n))
    (q : PatternPerm) :
    (permComplement p).AvoidsPattern q ↔ p.AvoidsPattern q.complement :=
  Equiv.Perm.avoidsPattern_revPerm_mul_iff p q

@[simp, grind =] theorem containsPattern_permReverse_iff {n : ℕ} (p : Equiv.Perm (Fin n))
    (q : PatternPerm) :
    (permReverse p).ContainsPattern q ↔ p.ContainsPattern q.reverse :=
  Equiv.Perm.containsPattern_mul_revPerm_iff p q

/-- A permutation's reverse avoids `q` iff the permutation avoids `q.reverse`. -/
@[grind =] theorem avoidsPattern_permReverse_iff {n : ℕ} (p : Equiv.Perm (Fin n))
    (q : PatternPerm) :
    (permReverse p).AvoidsPattern q ↔ p.AvoidsPattern q.reverse :=
  Equiv.Perm.avoidsPattern_mul_revPerm_iff p q

/-- Complement commutes with positive rotations: `(p^{(k)})^c = (p^c)^{(k)}`. -/
theorem permComplement_posRot {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    permComplement (posRot p k) = posRot (permComplement p) k :=
  (mul_assoc Fin.revPerm p _).symm

/-- Complement commutes with negative rotations: `(p^{(k)'})^c = (p^c)^{(k)'}`. -/
theorem permComplement_negRot {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    permComplement (negRot p k) = negRot (permComplement p) k :=
  (mul_assoc Fin.revPerm p _).symm

/-- Complement commutes with positive rotations on `PatternPerm`. -/
theorem patternComplement_patternPosRot (q : PatternPerm) (k : ℕ) :
    (patternPosRot q k).complement = patternPosRot q.complement k := by
  refine PatternPerm.eq_of_size_eq rfl fun i ↦ ?_
  change ((posRot q.perm k i).rev).val = (posRot (permComplement q.perm) k i).val
  rw [← permComplement_posRot]
  rfl

/-- Conjugating `finRotate n` by `Fin.revPerm` inverts the cyclic shift. -/
theorem revPerm_mul_finRotate_mul_revPerm (n : ℕ) :
    Fin.revPerm * finRotate n * Fin.revPerm = (finRotate n)⁻¹ := by
  match n with
  | 0 => exact Subsingleton.elim _ _
  | m + 1 =>
    ext i
    suffices h : (finRotate (m + 1) i.rev).rev = (finRotate (m + 1)).symm i from
      congrArg Fin.val h
    symm
    apply (finRotate (m + 1)).symm_apply_eq.mpr
    symm
    by_cases hi0 : i.val = 0
    · have hirev : i.rev = Fin.last m := Fin.ext (by simp [Fin.val_rev, hi0])
      rw [hirev, finRotate_last]
      have h0rev : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by simp)
      rw [h0rev, finRotate_last]
      exact Fin.ext hi0.symm
    · have hne1 : i.rev ≠ Fin.last m := fun h ↦ by
        have hv := congrArg Fin.val h
        simp only [Fin.val_rev, Fin.val_last] at hv
        omega
      have hv1 : (finRotate (m + 1) i.rev).val = m - i.val + 1 := by
        rw [coe_finRotate_of_ne_last hne1, Fin.val_rev]
        omega
      have hv2 : ((finRotate (m + 1) i.rev).rev).val = i.val - 1 := by
        rw [Fin.val_rev, hv1]
        have := i.isLt
        omega
      have hne2 : (finRotate (m + 1) i.rev).rev ≠ Fin.last m := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [hv2, Fin.val_last] at hv
        have := i.isLt
        omega
      ext
      rw [coe_finRotate_of_ne_last hne2, hv2]
      omega

private lemma revPerm_mul_finRotate_pow_mul_revPerm (n s : ℕ) :
    Fin.revPerm * finRotate n ^ s * Fin.revPerm = (finRotate n)⁻¹ ^ s := by
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
  induction s with
  | zero => simp [hrev]
  | succ s ih =>
    calc Fin.revPerm * finRotate n ^ (s + 1) * Fin.revPerm
        = (Fin.revPerm * finRotate n ^ s * Fin.revPerm) *
            (Fin.revPerm * finRotate n * Fin.revPerm) := by
          rw [pow_succ]
          simp only [mul_assoc]
          rw [← mul_assoc (Fin.revPerm : Equiv.Perm (Fin n)) Fin.revPerm, hrev, one_mul]
      _ = (finRotate n)⁻¹ ^ (s + 1) := by
          rw [ih, revPerm_mul_finRotate_mul_revPerm, pow_succ]

/-- Reversing the `k`-th positive rotation yields the `k`-th negative rotation of the reverse:
`(p^{(k)})^r = (p^r)^{(k)'}`. -/
theorem permReverse_posRot {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    permReverse (posRot p k) = negRot (permReverse p) k := by
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
  calc permReverse (posRot p k)
      = p * (Fin.revPerm * Fin.revPerm) * finRotate n ^ (k - 1) * Fin.revPerm := by
        rw [hrev, mul_one]; rfl
    _ = (p * Fin.revPerm) * (Fin.revPerm * finRotate n ^ (k - 1) * Fin.revPerm) := by
        simp only [mul_assoc]
    _ = negRot (permReverse p) k := by
        rw [revPerm_mul_finRotate_pow_mul_revPerm]; rfl

/-- Reversing the `k`-th negative rotation yields the `k`-th positive rotation of the reverse:
`(p^{(k)'})^r = (p^r)^{(k)}`. -/
theorem permReverse_negRot {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    permReverse (negRot p k) = posRot (permReverse p) k := by
  have h := congrArg permReverse (permReverse_posRot (permReverse p) k)
  simpa only [permReverse_permReverse] using h.symm

/-- Reversing a positive rotation on `PatternPerm` gives the negative rotation of the reverse. -/
theorem patternReverse_patternPosRot (q : PatternPerm) (k : ℕ) :
    (patternPosRot q k).reverse = patternNegRot q.reverse k := by
  refine PatternPerm.eq_of_size_eq rfl fun i ↦ ?_
  change (permReverse (posRot q.perm k) i).val = (negRot (permReverse q.perm) k i).val
  rw [permReverse_posRot]

/-- Explicit complement bijection `p ↦ p^c` between `S_n^{(k)}(q_1 : ... : q_k)` and
`S_n^{(k)}(q_1^c : ... : q_k^c)`. -/
def posRotChainComplementEquiv (n k : ℕ) (q : Fin k → PatternPerm) :
    posRotChainFinset n k q ≃ posRotChainFinset n k (fun i ↦ (q i).complement) where
  toFun x := ⟨permComplement x.1, mem_posRotChainFinset.mpr fun i ↦ by
    rw [← permComplement_posRot, avoidsPattern_permComplement_iff,
      PatternPerm.complement_complement]
    exact mem_posRotChainFinset.mp x.2 i⟩
  invFun y := ⟨permComplement y.1, mem_posRotChainFinset.mpr fun i ↦ by
    rw [← permComplement_posRot, avoidsPattern_permComplement_iff]
    exact mem_posRotChainFinset.mp y.2 i⟩
  left_inv x := Subtype.ext (permComplement_permComplement x.1)
  right_inv y := Subtype.ext (permComplement_permComplement y.1)

@[simp] theorem posRotChainComplementEquiv_apply (n k : ℕ) (q : Fin k → PatternPerm)
    (x : posRotChainFinset n k q) :
    (posRotChainComplementEquiv n k q x : Equiv.Perm (Fin n)) = permComplement x.1 := rfl

@[simp] theorem posRotChainComplementEquiv_symm_apply (n k : ℕ) (q : Fin k → PatternPerm)
    (y : posRotChainFinset n k (fun i ↦ (q i).complement)) :
    ((posRotChainComplementEquiv n k q).symm y : Equiv.Perm (Fin n)) = permComplement y.1 := rfl

/-- Explicit reverse-rotation bijection `p ↦ (p^{(k)})^r` between `S_n^{(k)}(q_1 : ... : q_k)` and
`S_n^{(k)}(q_k^r : ... : q_1^r)`. -/
def posRotChainReverseEquiv (n k : ℕ) (q : Fin k → PatternPerm) :
    posRotChainFinset n k q ≃ posRotChainFinset n k (fun i ↦ (q i.rev).reverse) where
  toFun x := ⟨permReverse (posRot x.1 k), mem_posRotChainFinset.mpr fun i ↦ by
    have hx := (posRotChainEquivNegRotChain n k q x).2
    rw [← permReverse_negRot, avoidsPattern_permReverse_iff, PatternPerm.reverse_reverse]
    exact mem_negRotChainFinset.mp hx i⟩
  invFun y := ⟨permReverse (posRot y.1 k), mem_posRotChainFinset.mpr fun i ↦ by
    have hy := (posRotChainEquivNegRotChain n k (fun j ↦ (q j.rev).reverse) y).2
    have hi := mem_negRotChainFinset.mp hy i
    rw [Fin.rev_rev] at hi
    rwa [← permReverse_negRot, avoidsPattern_permReverse_iff]⟩
  left_inv x := Subtype.ext <| by
    change permReverse (posRot (permReverse (posRot x.1 k)) k) = x.1
    rw [← permReverse_negRot, negRot_posRot_self, permReverse_permReverse]
  right_inv y := Subtype.ext <| by
    change permReverse (posRot (permReverse (posRot y.1 k)) k) = y.1
    rw [← permReverse_negRot, negRot_posRot_self, permReverse_permReverse]

@[simp] theorem posRotChainReverseEquiv_apply (n k : ℕ) (q : Fin k → PatternPerm)
    (x : posRotChainFinset n k q) :
    (posRotChainReverseEquiv n k q x : Equiv.Perm (Fin n)) = permReverse (posRot x.1 k) := rfl

@[simp] theorem posRotChainReverseEquiv_symm_apply (n k : ℕ) (q : Fin k → PatternPerm)
    (y : posRotChainFinset n k (fun i ↦ (q i.rev).reverse)) :
    ((posRotChainReverseEquiv n k q).symm y : Equiv.Perm (Fin n)) =
      permReverse (posRot y.1 k) := rfl

/-- Complement preserves rotational chain cardinality:
`|S_n^{(k)}(q_1^c : ... : q_k^c)| = |S_n^{(k)}(q_1 : ... : q_k)|`. -/
theorem card_posRotChainFinset_complement (n k : ℕ) (q : Fin k → PatternPerm) :
    (posRotChainFinset n k (fun i ↦ (q i).complement)).card = (posRotChainFinset n k q).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (posRotChainComplementEquiv n k q)).symm

/-- Reversing patterns and reversing chain order preserves rotational chain cardinality:
`|S_n^{(k)}(q_k^r : ... : q_1^r)| = |S_n^{(k)}(q_1 : ... : q_k)|`. -/
theorem card_posRotChainFinset_reverse (n k : ℕ) (q : Fin k → PatternPerm) :
    (posRotChainFinset n k (fun i ↦ (q i.rev).reverse)).card = (posRotChainFinset n k q).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (posRotChainReverseEquiv n k q)).symm

/-- Complement preserves common-pattern rotational avoidance cardinality `|S_n^{(k)}(q)|`. -/
@[simp, grind =] theorem card_posRotCommonFinset_complement (n k : ℕ) (q : PatternPerm) :
    (posRotCommonFinset n k q.complement).card = (posRotCommonFinset n k q).card :=
  card_posRotChainFinset_complement n k (fun _ ↦ q)

/-- Reverse preserves common-pattern rotational avoidance cardinality `|S_n^{(k)}(q)|`. -/
@[simp, grind =] theorem card_posRotCommonFinset_reverse (n k : ℕ) (q : PatternPerm) :
    (posRotCommonFinset n k q.reverse).card = (posRotCommonFinset n k q).card :=
  card_posRotChainFinset_reverse n k (fun _ ↦ q)

/-- Reverse-complement preserves common-pattern rotational avoidance cardinality `|S_n^{(k)}(q)|`.
-/
@[simp, grind =] theorem card_posRotCommonFinset_revComplement (n k : ℕ) (q : PatternPerm) :
    (posRotCommonFinset n k q.revComplement).card = (posRotCommonFinset n k q).card := by
  rw [PatternPerm.revComplement_def, card_posRotCommonFinset_complement,
    card_posRotCommonFinset_reverse]

/-- Complement symmetry for rotational 2-chains:
`|S_n^{(2)}(q₁^c : q₂^c)| = |S_n^{(2)}(q₁ : q₂)|`. -/
theorem card_posRot2ChainFinset_complement (n : ℕ) (q₁ q₂ : PatternPerm) :
    (posRot2ChainFinset n q₁.complement q₂.complement).card =
      (posRot2ChainFinset n q₁ q₂).card := by
  have heq : (![q₁.complement, q₂.complement] : Fin 2 → PatternPerm) =
      fun i ↦ (![q₁, q₂] i).complement := by
    ext i; fin_cases i <;> rfl
  rw [posRot2ChainFinset, posRot2ChainFinset, heq]
  exact card_posRotChainFinset_complement n 2 ![q₁, q₂]

/-- Reverse symmetry for rotational 2-chains:
`|S_n^{(2)}(q₂^r : q₁^r)| = |S_n^{(2)}(q₁ : q₂)|`. -/
theorem card_posRot2ChainFinset_reverse (n : ℕ) (q₁ q₂ : PatternPerm) :
    (posRot2ChainFinset n q₂.reverse q₁.reverse).card =
      (posRot2ChainFinset n q₁ q₂).card := by
  have heq : (![q₂.reverse, q₁.reverse] : Fin 2 → PatternPerm) =
      fun i ↦ (![q₁, q₂] i.rev).reverse := by
    ext i; fin_cases i <;> rfl
  rw [posRot2ChainFinset, posRot2ChainFinset, heq]
  exact card_posRotChainFinset_reverse n 2 ![q₁, q₂]

/-- Reverse-complement symmetry for rotational 2-chains:
`|S_n^{(2)}((q₂^r)^c : (q₁^r)^c)| = |S_n^{(2)}(q₁ : q₂)|`. -/
theorem card_posRot2ChainFinset_revComplement (n : ℕ) (q₁ q₂ : PatternPerm) :
    (posRot2ChainFinset n q₂.revComplement q₁.revComplement).card =
      (posRot2ChainFinset n q₁ q₂).card := by
  rw [PatternPerm.revComplement_def, PatternPerm.revComplement_def,
    card_posRot2ChainFinset_complement, card_posRot2ChainFinset_reverse]

/-- Complement symmetry for rotational 3-chains:
`|S_n^{(3)}(q₁^c : q₂^c : q₃^c)| = |S_n^{(3)}(q₁ : q₂ : q₃)|`. -/
theorem card_posRot3ChainFinset_complement (n : ℕ) (q₁ q₂ q₃ : PatternPerm) :
    (posRot3ChainFinset n q₁.complement q₂.complement q₃.complement).card =
      (posRot3ChainFinset n q₁ q₂ q₃).card := by
  have heq : (![q₁.complement, q₂.complement, q₃.complement] : Fin 3 → PatternPerm) =
      fun i ↦ (![q₁, q₂, q₃] i).complement := by
    ext i; fin_cases i <;> rfl
  rw [posRot3ChainFinset, posRot3ChainFinset, heq]
  exact card_posRotChainFinset_complement n 3 ![q₁, q₂, q₃]

/-- Reverse symmetry for rotational 3-chains:
`|S_n^{(3)}(q₃^r : q₂^r : q₁^r)| = |S_n^{(3)}(q₁ : q₂ : q₃)|`. -/
theorem card_posRot3ChainFinset_reverse (n : ℕ) (q₁ q₂ q₃ : PatternPerm) :
    (posRot3ChainFinset n q₃.reverse q₂.reverse q₁.reverse).card =
      (posRot3ChainFinset n q₁ q₂ q₃).card := by
  have heq : (![q₃.reverse, q₂.reverse, q₁.reverse] : Fin 3 → PatternPerm) =
      fun i ↦ (![q₁, q₂, q₃] i.rev).reverse := by
    ext i; fin_cases i <;> rfl
  rw [posRot3ChainFinset, posRot3ChainFinset, heq]
  exact card_posRotChainFinset_reverse n 3 ![q₁, q₂, q₃]

/-- Reverse-complement symmetry for rotational 3-chains:
`|S_n^{(3)}((q₃^r)^c : (q₂^r)^c : (q₁^r)^c)| = |S_n^{(3)}(q₁ : q₂ : q₃)|`. -/
theorem card_posRot3ChainFinset_revComplement (n : ℕ) (q₁ q₂ q₃ : PatternPerm) :
    (posRot3ChainFinset n q₃.revComplement q₂.revComplement q₁.revComplement).card =
      (posRot3ChainFinset n q₁ q₂ q₃).card := by
  rw [PatternPerm.revComplement_def, PatternPerm.revComplement_def, PatternPerm.revComplement_def,
    card_posRot3ChainFinset_complement, card_posRot3ChainFinset_reverse]

/-- The type `S_X` of linear permutations of a finite subset `X ⊆ ℕ`, modeled as bijections
`Fin X.card ≃ X`. -/
abbrev SetPerm (X : Finset ℕ) : Type := Fin X.card ≃ X

/-- A permutation `σ ∈ S_A` is a subpermutation of `τ ∈ S_B` on `A` when `σ` appears in `τ` as an
exact value subsequence along a strictly increasing position map `Fin A.card ↪o Fin B.card`. -/
def IsSubpermOn {A B : Finset ℕ} (σ : SetPerm A) (τ : SetPerm B) : Prop :=
  ∃ e : Fin A.card ↪o Fin B.card, ∀ i : Fin A.card, (τ (e i)).val = (σ i).val

theorem isSubpermOn_def {A B : Finset ℕ} (σ : SetPerm A) (τ : SetPerm B) :
    IsSubpermOn σ τ ↔
      ∃ e : Fin A.card ↪o Fin B.card, ∀ i : Fin A.card, (τ (e i)).val = (σ i).val := Iff.rfl

/-- If `σ ∈ S_A` is a subpermutation of `τ ∈ S_B`, then `A ⊆ B`. -/
theorem isSubpermOn_implies_subset {A B : Finset ℕ} {σ : SetPerm A} {τ : SetPerm B}
    (h : IsSubpermOn σ τ) : A ⊆ B := by
  obtain ⟨e, he⟩ := h
  intro x hx
  have hval : (τ (e (σ.symm ⟨x, hx⟩))).val = x := by
    simpa only [Equiv.apply_symm_apply] using he (σ.symm ⟨x, hx⟩)
  rw [← hval]
  exact (τ (e (σ.symm ⟨x, hx⟩))).2

/-- Every permutation `σ ∈ S_A` is a subpermutation of itself. -/
theorem isSubpermOn_refl {A : Finset ℕ} (σ : SetPerm A) : IsSubpermOn σ σ :=
  ⟨(OrderIso.refl _).toOrderEmbedding, fun _ ↦ rfl⟩

/-- The subpermutation relation `IsSubpermOn` is transitive. -/
theorem isSubpermOn_trans {A B C : Finset ℕ} {σ : SetPerm A} {τ : SetPerm B} {ρ : SetPerm C}
    (h₁ : IsSubpermOn σ τ) (h₂ : IsSubpermOn τ ρ) : IsSubpermOn σ ρ := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

/-- For any `A ⊆ B` and `τ ∈ S_B`, there exists a unique `σ ∈ S_A` that is a subpermutation of `τ`
on `A`. -/
theorem existsUnique_isSubpermOn {A B : Finset ℕ} (hAB : A ⊆ B) (τ : SetPerm B) :
    ∃! σ : SetPerm A, IsSubpermOn σ τ := by
  let S : Finset (Fin B.card) := Finset.univ.filter fun j : Fin B.card ↦ (τ j).val ∈ A
  have hS_card : S.card = A.card :=
    Finset.card_bij (fun (j : Fin B.card) _ ↦ (τ j).val)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ τ.injective (Subtype.ext h))
      (fun b hb ↦ ⟨τ.symm ⟨b, hAB hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩, by simp⟩)
  let e₀ : Fin A.card ↪o Fin B.card :=
    (Fin.castOrderIso hS_card.symm).toOrderEmbedding.trans (PatternPerm.enumFinset S)
  have he₀_mem : ∀ i : Fin A.card, (τ (e₀ i)).val ∈ A := fun i ↦
    (Finset.mem_filter.mp (PatternPerm.enumFinset_mem S (i.cast hS_card.symm))).2
  let f : Fin A.card → A := fun i ↦ ⟨(τ (e₀ i)).val, he₀_mem i⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
    have hv : (f i₁).val = (f i₂).val := congrArg (Subtype.val (p := (· ∈ A))) h
    exact e₀.injective (τ.injective (Subtype.ext hv))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
  let σ₀ : SetPerm A := Equiv.ofBijective f hf_bij
  refine ⟨σ₀, ⟨e₀, fun _ ↦ rfl⟩, fun σ ⟨e, he⟩ ↦ ?_⟩
  have himg_sub : Finset.univ.map e.toEmbedding ⊆ S := by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i).symm ▸ (σ i).2⟩
  have himg_eq : Finset.univ.map e.toEmbedding = Finset.univ.map e₀.toEmbedding := by
    have h1 : Finset.univ.map e.toEmbedding = S :=
      Finset.eq_of_subset_of_card_le himg_sub (by simp [hS_card])
    have h2 : Finset.univ.map e₀.toEmbedding = S := by
      ext j
      constructor
      · intro hj
        rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
        exact PatternPerm.enumFinset_mem S _
      · intro hj
        have hj' : j ∈ Finset.univ.map (PatternPerm.enumFinset S).toEmbedding :=
          (PatternPerm.map_univ_enumFinset S).symm ▸ hj
        rcases Finset.mem_map.mp hj' with ⟨k, _, rfl⟩
        exact Finset.mem_map.mpr ⟨k.cast hS_card, Finset.mem_univ _, by simp [e₀]⟩
    exact h1.trans h2.symm
  have he_eq : ∀ i : Fin A.card, e i = e₀ i := by
    have hex : ∀ i : Fin A.card, ∃ k : Fin A.card, e₀ k = e i := fun i ↦ by
      have hm : e i ∈ Finset.univ.map e₀.toEmbedding :=
        himg_eq ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_map.mp hm with ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    let g : Fin A.card → Fin A.card := fun i ↦ (hex i).choose
    have hg_spec : ∀ i, e₀ (g i) = e i := fun i ↦ (hex i).choose_spec
    have hg_mono : StrictMono g := fun a b hab ↦
      e₀.lt_iff_lt.mp (by rw [hg_spec, hg_spec]; exact e.strictMono hab)
    intro i
    have hgid : g i = i := congrFun hg_mono.eq_id i
    exact (hg_spec i).symm.trans (congrArg e₀ hgid)
  ext i
  exact (he i).symm.trans (congrArg (fun j ↦ (τ j).val) (he_eq i))

/-- Construct a computable `SetPerm X` from a duplicate-free list `l` of length `X.card` whose
entries lie in `X`. -/
def setPermOfList (l : List ℕ) (X : Finset ℕ) (hlen : l.length = X.card) (hnodup : l.Nodup)
    (hmem : ∀ x ∈ l, x ∈ X) : SetPerm X :=
  let toF : Fin X.card → X := fun i ↦
    ⟨l[i.val]'(by omega), hmem _ (List.getElem_mem (by omega))⟩
  have htoF_inj : Function.Injective toF := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (congrArg Subtype.val hij))
  have hsurj : ∀ y : X, y.val ∈ l := fun y ↦ by
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨htoF_inj, by simp⟩).2 y
    exact (congrArg Subtype.val hi) ▸ List.getElem_mem (by omega)
  { toFun := toF
    invFun := fun y ↦ ⟨l.idxOf y.val, hlen ▸ List.idxOf_lt_length_iff.mpr (hsurj y)⟩
    left_inv := fun i ↦ Fin.ext (hnodup.idxOf_getElem i.val (by omega))
    right_inv := fun y ↦ Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hsurj y))) }

@[simp] theorem val_setPermOfList (l : List ℕ) (X : Finset ℕ) (hlen : l.length = X.card)
    (hnodup : l.Nodup) (hmem : ∀ x ∈ l, x ∈ X) (i : Fin X.card) :
    (setPermOfList l X hlen hnodup hmem i).val = l[i.val]'(by omega) := rfl

/-- The permutation `543621 ∈ S_6` from the subpermutation example. -/
def example26Tau : SetPerm {1, 2, 3, 4, 5, 6} :=
  setPermOfList [5, 4, 3, 6, 2, 1] {1, 2, 3, 4, 5, 6} (by decide) (by decide) (by decide)

/-- The permutation `462 ∈ S_{2, 4, 6}` from the subpermutation example. -/
def example26Sigma : SetPerm {2, 4, 6} :=
  setPermOfList [4, 6, 2] {2, 4, 6} (by decide) (by decide) (by decide)

/-- `σ = 462 ∈ S_{2, 4, 6}` is a subpermutation of `τ = 543621 ∈ S_6` on `{2, 4, 6}`. -/
theorem isSubpermOn_example26 : IsSubpermOn example26Sigma example26Tau :=
  ⟨OrderEmbedding.ofStrictMono
    (fun i : Fin ({2, 4, 6} : Finset ℕ).card ↦
      if i.val = 0 then ⟨1, by decide⟩
      else if i.val = 1 then ⟨3, by decide⟩
      else ⟨4, by decide⟩)
    (by decide),
   by decide⟩

end SymmetriesAndSubperms

/-! ### 4. Monotone-orbit pattern avoidance helpers -/

section MonotoneOrbitHelpers

private lemma posRot_revPerm_triple {n : ℕ} (k : ℕ) {i j m : Fin n} (hij : i < j) (hjm : j < m) :
    let p' := posRot (Fin.revPerm : Equiv.Perm (Fin n)) k
    (p' m < p' j ∧ p' j < p' i) ∨
      (p' j < p' i ∧ p' i < p' m) ∨
      (p' i < p' m ∧ p' m < p' j) := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt i.isLt
  set s := (k - 1) % n
  have hs : s < n := Nat.mod_lt _ hn
  have hval : ∀ x : Fin n,
      (posRot (Fin.revPerm : Equiv.Perm (Fin n)) k x).val =
        if x.val < n - s then n - 1 - (x.val + s) else 2 * n - 1 - (x.val + s) := fun x ↦ by
    change (((finRotate n ^ (k - 1)) x).rev).val = _
    rw [Fin.val_rev, val_finRotate_pow hn (k - 1) x]
    have hmod : (x.val + (k - 1)) % n = (x.val + s) % n := (Nat.add_mod_mod x.val (k - 1) n).symm
    rw [hmod]
    split_ifs with hx
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hsum : x.val + s = n + (x.val + s - n) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
      have := x.isLt
      omega
  dsimp only
  simp only [Fin.lt_def, hval]
  have hi_lt : i.val < j.val := hij
  have hj_lt : j.val < m.val := hjm
  have hm_lt : m.val < n := m.isLt
  split_ifs <;> omega

/-- Every rotation of the decreasing permutation `Fin.revPerm` avoids `123`. -/
theorem posRot_revPerm_avoidsPattern_perm123 (n k : ℕ) :
    (posRot (Fin.revPerm : Equiv.Perm (Fin n)) k).AvoidsPattern PatternPerm.perm123 := by
  rw [Equiv.Perm.avoidsPattern_perm123_iff]
  intro i j m hij hjm ⟨h1, h2⟩
  rcases posRot_revPerm_triple k hij hjm with ⟨a, b⟩ | ⟨a, _⟩ | ⟨_, b⟩
  · exact lt_asymm h1 b
  · exact lt_asymm h1 a
  · exact lt_asymm h2 b

/-- Every rotation of the decreasing permutation `Fin.revPerm` avoids `231`. -/
theorem posRot_revPerm_avoidsPattern_perm231 (n k : ℕ) :
    (posRot (Fin.revPerm : Equiv.Perm (Fin n)) k).AvoidsPattern PatternPerm.perm231 := by
  rw [Equiv.Perm.avoidsPattern_perm231_iff]
  intro i j m hij hjm ⟨h1, h2⟩
  rcases posRot_revPerm_triple k hij hjm with ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · exact lt_asymm h2 b
  · exact lt_asymm h2 a
  · exact lt_asymm h1 a

/-- Every rotation of the decreasing permutation `Fin.revPerm` avoids `312`. -/
theorem posRot_revPerm_avoidsPattern_perm312 (n k : ℕ) :
    (posRot (Fin.revPerm : Equiv.Perm (Fin n)) k).AvoidsPattern PatternPerm.perm312 := by
  rw [Equiv.Perm.avoidsPattern_perm312_iff]
  intro i j m hij hjm ⟨h1, h2⟩
  rcases posRot_revPerm_triple k hij hjm with ⟨a, _⟩ | ⟨_, b⟩ | ⟨_, b⟩
  · exact lt_asymm h1 a
  · exact lt_asymm h2 b
  · exact lt_asymm h1 b

/-- Every rotation of the increasing permutation `1 : Equiv.Perm (Fin n)` avoids `321`. -/
theorem posRot_one_avoidsPattern_perm321 (n k : ℕ) :
    (posRot (1 : Equiv.Perm (Fin n)) k).AvoidsPattern PatternPerm.perm321 := by
  rw [← permComplement_revPerm, ← permComplement_posRot, avoidsPattern_permComplement_iff,
    PatternPerm.complement_perm321]
  exact posRot_revPerm_avoidsPattern_perm123 n k

/-- Every rotation of the increasing permutation `1 : Equiv.Perm (Fin n)` avoids `213`. -/
theorem posRot_one_avoidsPattern_perm213 (n k : ℕ) :
    (posRot (1 : Equiv.Perm (Fin n)) k).AvoidsPattern PatternPerm.perm213 := by
  rw [← permComplement_revPerm, ← permComplement_posRot, avoidsPattern_permComplement_iff,
    PatternPerm.complement_perm213]
  exact posRot_revPerm_avoidsPattern_perm231 n k

/-- Every rotation of the increasing permutation `1 : Equiv.Perm (Fin n)` avoids `132`. -/
theorem posRot_one_avoidsPattern_perm132 (n k : ℕ) :
    (posRot (1 : Equiv.Perm (Fin n)) k).AvoidsPattern PatternPerm.perm132 := by
  rw [← permComplement_revPerm, ← permComplement_posRot, avoidsPattern_permComplement_iff,
    PatternPerm.complement_perm132]
  exact posRot_revPerm_avoidsPattern_perm312 n k

end MonotoneOrbitHelpers

end Papers.arxiv_2607_20750

end
