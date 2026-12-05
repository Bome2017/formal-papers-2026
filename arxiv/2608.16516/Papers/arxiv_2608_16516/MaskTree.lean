module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Base-$p$ Digit Tuples and Sliding-Window Tree Indexing

This module formalizes base-$p$ digit extraction, tuple evaluation, and the sliding-window
injectivity combinatorics underlying Lukomskii's rooted mask tree construction:

1. **Base-$p$ digit tuples and tree indexing**: `radixDigit`, `bottomTuple`, and `tupleToNat`,
   establishing digit bounds, quotient/remainder shifts, periodicity modulo $p^L$, and mutual
   inversion between $L$-tuples of digits in $\{0, \dots, p-1\}$ and integers in $[0, p^L)$.
2. **Sliding-window condition and path-sibling consistency**: `slidingWindow`, `pathLeafNat`,
   and `pathTuple`, proving that when all digits $\alpha_{-N}, \dots, \alpha_M$ lie in
   $\{1, \dots, p-1\}$ and the $M + 1$ sliding windows of length $N$ are pairwise distinct, the
   root and path tuples are pairwise distinct and disjoint from all leaf-level and internal
   non-root sibling tuples.

## Main declarations

- `Papers.arxiv_2608_16516.radixDigit`, `Papers.arxiv_2608_16516.radixDigit_lt`,
  `Papers.arxiv_2608_16516.radixDigit_div_pow`, `Papers.arxiv_2608_16516.radixDigit_mod_pow`,
  `Papers.arxiv_2608_16516.eq_of_forall_radixDigit_eq`,
  `Papers.arxiv_2608_16516.bottomTuple`, `Papers.arxiv_2608_16516.bottomTuple_mod`,
  `Papers.arxiv_2608_16516.bottomTuple_mul_add`,
  `Papers.arxiv_2608_16516.tupleToNat`, `Papers.arxiv_2608_16516.tupleToNat_lt`,
  `Papers.arxiv_2608_16516.bottomTuple_tupleToNat`,
  `Papers.arxiv_2608_16516.tupleToNat_bottomTuple`.
- `Papers.arxiv_2608_16516.slidingWindow`, `Papers.arxiv_2608_16516.pathLeafNat`,
  `Papers.arxiv_2608_16516.pathTuple`, `Papers.arxiv_2608_16516.pathLeafNat_mem_Ico`,
  `Papers.arxiv_2608_16516.pathTuple_injective`,
  `Papers.arxiv_2608_16516.leafSibling_ne_pathTuple`,
  `Papers.arxiv_2608_16516.nodeSibling_ne_pathTuple`.

## Source correspondence

Corresponds to `arXiv:2608.16516` (`VilenkStepRefFunc.tex`,
Section 3, lines 311--434 and 486--668).
-/

public section

namespace Papers.arxiv_2608_16516

/-! ### Base-p Digit Tuples and Tree Indexing -/

/-- The `j`-th base-`p` digit `(k / p ^ j) % p` of a natural number `k`. -/
@[expose] def radixDigit (p k j : ℕ) : ℕ :=
  (k / p ^ j) % p

theorem radixDigit_def (p k j : ℕ) : radixDigit p k j = (k / p ^ j) % p :=
  rfl

/-- Every base-`p` digit is strictly less than `p` when `0 < p`. -/
theorem radixDigit_lt (p k j : ℕ) (hp : 0 < p) : radixDigit p k j < p :=
  Nat.mod_lt _ hp

/-- Shifting `k` by integer division by `p ^ m` shifts base-`p` digit indices by `m`. -/
theorem radixDigit_div_pow (p k m j : ℕ) :
    radixDigit p (k / p ^ m) j = radixDigit p k (m + j) := by
  rw [radixDigit_def, radixDigit_def, Nat.div_div_eq_div_mul, ← pow_add]

private lemma div_mod_mul_left (k a b : ℕ) : (k % (a * b)) / a = (k / a) % b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  have hlt : (k % (a * b)) / a < b := Nat.div_lt_of_lt_mul (Nat.mod_lt k (Nat.mul_pos ha0 hb0))
  have hk : k = a * (b * (k / (a * b))) + k % (a * b) := by
    rw [← mul_assoc, Nat.div_add_mod]
  calc
    (k % (a * b)) / a = ((k % (a * b)) / a) % b := (Nat.mod_eq_of_lt hlt).symm
    _ = (b * (k / (a * b)) + (k % (a * b)) / a) % b := (Nat.mul_add_mod _ _ _).symm
    _ = ((a * (b * (k / (a * b))) + k % (a * b)) / a) % b := by rw [Nat.mul_add_div ha0]
    _ = (k / a) % b := by rw [← hk]

/-- Reducing `k` modulo `p ^ L` preserves all base-`p` digits at indices `j < L`. -/
theorem radixDigit_mod_pow (p L k j : ℕ) (hj : j < L) :
    radixDigit p (k % p ^ L) j = radixDigit p k j := by
  have hL : L = j + (1 + (L - 1 - j)) := by omega
  rw [radixDigit_def, radixDigit_def]
  conv_lhs => rw [hL, pow_add, pow_add, pow_one, div_mod_mul_left, Nat.mod_mul_right_mod]

private lemma radixDigit_eq_zero_of_lt_pow {p k j : ℕ} (hk : k < p ^ j) :
    radixDigit p k j = 0 := by
  rw [radixDigit_def, Nat.div_eq_of_lt hk, Nat.zero_mod]

/-- The bottom `L` base-`p` digits of `k`, indexed by `Fin L`. -/
@[expose] def bottomTuple (p L k : ℕ) : Fin L → ℕ :=
  fun j => radixDigit p k j.1

theorem bottomTuple_def (p L k : ℕ) : bottomTuple p L k = fun j => radixDigit p k j.1 :=
  rfl

@[simp]
theorem bottomTuple_apply (p L k : ℕ) (j : Fin L) : bottomTuple p L k j = radixDigit p k j.1 :=
  rfl

@[simp]
theorem bottomTuple_zero (p L : ℕ) : bottomTuple p L 0 = 0 := by
  ext j
  simp [radixDigit_def]

/-- The bottom `L` base-`p` digits of `k` are periodic modulo `p ^ L`. -/
theorem bottomTuple_mod (p L k : ℕ) : bottomTuple p L (k % p ^ L) = bottomTuple p L k := by
  ext j
  exact radixDigit_mod_pow p L k j.1 j.2

/-- Evaluates an `L`-tuple `v : Fin L → ℕ` in base `p` as `∑ j, v j * p ^ j`. -/
@[expose] def tupleToNat (p L : ℕ) (v : Fin L → ℕ) : ℕ :=
  ∑ j : Fin L, v j * p ^ j.1

theorem tupleToNat_def (p L : ℕ) (v : Fin L → ℕ) :
    tupleToNat p L v = ∑ j : Fin L, v j * p ^ j.1 :=
  rfl

@[simp]
theorem tupleToNat_zero (p L : ℕ) : tupleToNat p L 0 = 0 := by
  simp [tupleToNat_def]

/-- Any `L`-tuple of digits strictly below `p` evaluates to a natural number less than `p ^ L`. -/
theorem tupleToNat_lt (p L : ℕ) (v : Fin L → ℕ) (hv : ∀ j, v j < p) :
    tupleToNat p L v < p ^ L := by
  induction L with
  | zero => simp [tupleToNat_def]
  | succ L ih =>
    rw [tupleToNat_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← tupleToNat_def]
    have hp : 0 < p := Nat.zero_lt_of_lt (hv (Fin.last L))
    have hhead : tupleToNat p L (fun j => v j.castSucc) < p ^ L :=
      ih (fun j => v j.castSucc) (fun j => hv j.castSucc)
    have hlast : v (Fin.last L) ≤ p - 1 := Nat.le_sub_one_of_lt (hv (Fin.last L))
    have hmul : v (Fin.last L) * p ^ L ≤ (p - 1) * p ^ L := Nat.mul_le_mul_right _ hlast
    have hpow : (p - 1) * p ^ L + p ^ L = p ^ (L + 1) := by
      have h1 : (p - 1 + 1) * p ^ L = (p - 1) * p ^ L + p ^ L := by ring
      rw [← h1, Nat.sub_add_cancel hp, pow_succ']
    omega

private lemma tupleToNat_succ (p L : ℕ) (v : Fin (L + 1) → ℕ) :
    tupleToNat p (L + 1) v = v 0 + p * tupleToNat p L (fun i => v i.succ) := by
  rw [tupleToNat_def, Fin.sum_univ_succ, tupleToNat_def, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  refine congrArg (v 0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
  ring

/-- Extracting the bottom `L` base-`p` digits recovers any `L`-tuple of digits below `p`. -/
theorem bottomTuple_tupleToNat (p L : ℕ) (v : Fin L → ℕ) (hv : ∀ j, v j < p) :
    bottomTuple p L (tupleToNat p L v) = v := by
  induction L with
  | zero =>
    ext j
    exact Fin.elim0 j
  | succ L ih =>
    have hp : 0 < p := Nat.zero_lt_of_lt (hv 0)
    have hdiv : tupleToNat p (L + 1) v / p = tupleToNat p L (fun i => v i.succ) := by
      rw [tupleToNat_succ, add_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (hv 0), add_zero]
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [radixDigit_def, tupleToNat_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
    · intro i
      rw [bottomTuple_apply, Fin.val_succ, add_comm i.1 1, ← radixDigit_div_pow, pow_one, hdiv]
      exact congrFun (ih (fun k => v k.succ) (fun k => hv k.succ)) i

private lemma mod_mul_eq (k a p : ℕ) : k % a + (k / a) % p * a = k % (a * p) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [mul_zero, Nat.mod_zero]
    rw [mul_comm (k / a) a]
    exact Nat.mod_add_div k a
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha
  have hp0 : 0 < p := Nat.pos_of_ne_zero hp
  have h1 : k % a < a := Nat.mod_lt k ha0
  have h2 : (k / a) % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp0)
  have hmul : (k / a) % p * a ≤ (p - 1) * a := Nat.mul_le_mul_right a h2
  have hap : (p - 1) * a + a = a * p := by
    have h : (p - 1 + 1) * a = (p - 1) * a + a := by ring
    rw [← h, Nat.sub_add_cancel hp0, mul_comm]
  have hlt : k % a + (k / a) % p * a < a * p := by omega
  have heq : k = (a * p) * ((k / a) / p) + (k % a + (k / a) % p * a) := by
    have hd1 : a * (k / a) + k % a = k := Nat.div_add_mod k a
    have hd2 : p * ((k / a) / p) + (k / a) % p = k / a := Nat.div_add_mod (k / a) p
    calc
      k = a * (k / a) + k % a := hd1.symm
      _ = a * (p * ((k / a) / p) + (k / a) % p) + k % a := by rw [hd2]
      _ = (a * p) * ((k / a) / p) + (k % a + (k / a) % p * a) := by ring
  calc
    k % a + (k / a) % p * a = (k % a + (k / a) % p * a) % (a * p) := (Nat.mod_eq_of_lt hlt).symm
    _ = ((a * p) * ((k / a) / p) + (k % a + (k / a) % p * a)) % (a * p) :=
      (Nat.mul_add_mod _ _ _).symm
    _ = k % (a * p) := by rw [← heq]

/-- Evaluating the bottom `L` base-`p` digits of `k` gives `k % p ^ L`. -/
theorem tupleToNat_bottomTuple (p L k : ℕ) : tupleToNat p L (bottomTuple p L k) = k % p ^ L := by
  induction L with
  | zero =>
    rw [tupleToNat_def]
    simp
    omega
  | succ L ih =>
    rw [tupleToNat_def, Fin.sum_univ_castSucc]
    have hsub :
        (∑ i : Fin L, bottomTuple p (L + 1) k i.castSucc * p ^ (i.castSucc : Fin (L + 1)).1) =
          tupleToNat p L (bottomTuple p L k) := rfl
    rw [hsub, ih, bottomTuple_apply, Fin.val_last, radixDigit_def, pow_succ, mod_mul_eq]

/-- Two natural numbers with identical base-`p` digits (`1 < p`) are equal. -/
theorem eq_of_forall_radixDigit_eq {p k₁ k₂ : ℕ} (hp : 1 < p)
    (h : ∀ j, radixDigit p k₁ j = radixDigit p k₂ j) : k₁ = k₂ := by
  let L := max k₁ k₂ + 1
  have hL : L < p ^ L := Nat.lt_pow_self hp
  have hk₁ : k₁ < p ^ L := by omega
  have hk₂ : k₂ < p ^ L := by omega
  have hbt : bottomTuple p L k₁ = bottomTuple p L k₂ := by
    ext j
    exact h j.1
  calc
    k₁ = k₁ % p ^ L := (Nat.mod_eq_of_lt hk₁).symm
    _ = tupleToNat p L (bottomTuple p L k₁) := (tupleToNat_bottomTuple p L k₁).symm
    _ = tupleToNat p L (bottomTuple p L k₂) := by rw [hbt]
    _ = k₂ % p ^ L := tupleToNat_bottomTuple p L k₂
    _ = k₂ := Nat.mod_eq_of_lt hk₂

/-- Prepending remainder `r < p` to `bottomTuple p N y` gives
`bottomTuple p (N + 1) (p * y + r)`. -/
theorem bottomTuple_mul_add (p N y r : ℕ) (hr : r < p) :
    bottomTuple p (N + 1) (p * y + r) = Fin.cons r (bottomTuple p N y) := by
  have hp : 0 < p := Nat.zero_lt_of_lt hr
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [radixDigit_def, Nat.mod_eq_of_lt hr]
  · intro i
    rw [bottomTuple_apply, Fin.val_succ, add_comm i.1 1, ← radixDigit_div_pow, pow_one,
      Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
    simp

/-! ### Sliding-Window Condition and Path-Sibling Consistency -/

/-- The `M + 1` sliding windows of length `N` extracted from `(α₁, ..., α_{N+M})`. -/
@[expose] def slidingWindow (N M : ℕ) (α : Fin (N + M + 1) → ℕ) (j : Fin (M + 1)) : Fin N → ℕ :=
  fun k => α ⟨j.1 + 1 + k.1, by omega⟩

theorem slidingWindow_def (N M : ℕ) (α : Fin (N + M + 1) → ℕ) (j : Fin (M + 1)) :
    slidingWindow N M α j = fun k => α ⟨j.1 + 1 + k.1, by omega⟩ :=
  rfl

@[simp]
theorem slidingWindow_apply (N M : ℕ) (α : Fin (N + M + 1) → ℕ) (j : Fin (M + 1)) (k : Fin N) :
    slidingWindow N M α j k = α ⟨j.1 + 1 + k.1, by omega⟩ :=
  rfl

/-- The leaf index `n = ∑ i, α i * p ^ i` associated with a digit sequence `α`. -/
@[expose] def pathLeafNat (p M N : ℕ) (α : Fin (N + M + 1) → ℕ) : ℕ :=
  tupleToNat p (N + M + 1) α

theorem pathLeafNat_def (p M N : ℕ) (α : Fin (N + M + 1) → ℕ) :
    pathLeafNat p M N α = tupleToNat p (N + M + 1) α :=
  rfl

/-- The `(N + 1)`-digit tuple of the ancestor `n / p ^ ν` at depth `ν` along the path. -/
@[expose] def pathTuple (p M N : ℕ) (α : Fin (N + M + 1) → ℕ) (ν : ℕ) : Fin (N + 1) → ℕ :=
  bottomTuple p (N + 1) (pathLeafNat p M N α / p ^ ν)

theorem pathTuple_def (p M N : ℕ) (α : Fin (N + M + 1) → ℕ) (ν : ℕ) :
    pathTuple p M N α ν = bottomTuple p (N + 1) (pathLeafNat p M N α / p ^ ν) :=
  rfl

/-- If every digit `α i` satisfies `0 < α i < p`, then
`p ^ (N + M) ≤ pathLeafNat p M N α < p ^ (N + M + 1)`. -/
theorem pathLeafNat_mem_Ico (p M N : ℕ) (α : Fin (N + M + 1) → ℕ)
    (hα : ∀ i, 0 < α i ∧ α i < p) :
    pathLeafNat p M N α ∈ Finset.Ico (p ^ (N + M)) (p ^ (N + M + 1)) := by
  rw [Finset.mem_Ico]
  refine ⟨?_, tupleToNat_lt p (N + M + 1) α (fun i => (hα i).2)⟩
  rw [pathLeafNat_def, tupleToNat_def]
  have hterm : α (Fin.last (N + M)) * p ^ (N + M) ≤ ∑ i : Fin (N + M + 1), α i * p ^ i.1 := by
    simpa using Finset.single_le_sum (f := fun i : Fin (N + M + 1) => α i * p ^ i.1)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (N + M)))
  have hpos : 1 ≤ α (Fin.last (N + M)) := (hα (Fin.last (N + M))).1
  calc
    p ^ (N + M) = 1 * p ^ (N + M) := (one_mul _).symm
    _ ≤ α (Fin.last (N + M)) * p ^ (N + M) := Nat.mul_le_mul_right _ hpos
    _ ≤ ∑ i : Fin (N + M + 1), α i * p ^ i.1 := hterm

/-- Base `p` is positive whenever a nonempty digit vector has entries in `(0, p)`. -/
theorem pos_base_of_digits {p n : ℕ} {α : Fin (n + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) : 0 < p :=
  lt_trans (hα ⟨0, Nat.zero_lt_succ n⟩).1 (hα ⟨0, Nat.zero_lt_succ n⟩).2

/-- Entry `k` of `pathTuple p M N α ν` equals `α (ν + k)` when `ν + k < N + M + 1`. -/
theorem pathTuple_apply_of_lt {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) (ν : ℕ) (k : Fin (N + 1)) (hk : ν + k.1 < N + M + 1) :
    pathTuple p M N α ν k = α ⟨ν + k.1, hk⟩ := by
  rw [pathTuple_def, bottomTuple_apply, radixDigit_div_pow]
  have hbt := congrFun (bottomTuple_tupleToNat p (N + M + 1) α (fun i => (hα i).2)) ⟨ν + k.1, hk⟩
  simpa [pathLeafNat_def] using hbt

/-- Entry `k` of `pathTuple p M N α ν` equals `0` when `N + M + 1 ≤ ν + k`. -/
theorem pathTuple_apply_of_le {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) (ν : ℕ) (k : Fin (N + 1)) (hk : N + M + 1 ≤ ν + k.1) :
    pathTuple p M N α ν k = 0 := by
  have hp : 0 < p := pos_base_of_digits hα
  have hn : pathLeafNat p M N α < p ^ (N + M + 1) :=
    tupleToNat_lt p (N + M + 1) α (fun i => (hα i).2)
  have hpow : p ^ (N + M + 1) ≤ p ^ (ν + k.1) := Nat.pow_le_pow_right hp hk
  rw [pathTuple_def, bottomTuple_apply, radixDigit_div_pow]
  exact radixDigit_eq_zero_of_lt_pow (lt_of_lt_of_le hn hpow)

private lemma pathTuple_tail_eq_slidingWindow {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) {ν : ℕ} (hν : ν ≤ M) :
    (fun i : Fin N => pathTuple p M N α ν i.succ) = slidingWindow N M α ⟨ν, by omega⟩ := by
  ext i
  rw [pathTuple_apply_of_lt hα ν i.succ (by simp; omega), slidingWindow_apply]
  congr 1
  ext
  simp only [Fin.val_succ]
  omega

private lemma pathTuple_tail_pos_iff {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) (ν : ℕ) (i : Fin N) :
    0 < pathTuple p M N α ν i.succ ↔ ν + 1 + i.1 < N + M + 1 := by
  by_cases h : ν + 1 + i.1 < N + M + 1
  · have h' : ν + (i.succ : Fin (N + 1)).1 < N + M + 1 := by simp; omega
    rw [pathTuple_apply_of_lt hα ν i.succ h']
    exact iff_of_true (hα _).1 h
  · have h' : N + M + 1 ≤ ν + (i.succ : Fin (N + 1)).1 := by simp; omega
    rw [pathTuple_apply_of_le hα ν i.succ h']
    simp [h]

private lemma pathTuple_tail_ne_of_lt {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) {ν μ : ℕ} (hμ : M < μ) (hμ_le : μ ≤ N + M) (hlt : ν < μ)
    (heq : (fun i : Fin N => pathTuple p M N α ν i.succ) =
      (fun i : Fin N => pathTuple p M N α μ i.succ)) : False := by
  have hi : N + M - μ < N := by omega
  let idx : Fin N := ⟨N + M - μ, hi⟩
  have hpos : 0 < pathTuple p M N α ν idx.succ :=
    (pathTuple_tail_pos_iff hα ν idx).2 (by dsimp [idx]; omega)
  have hzero : ¬ 0 < pathTuple p M N α μ idx.succ := by
    rw [pathTuple_tail_pos_iff hα μ idx]
    dsimp [idx]
    omega
  exact hzero (by simpa [congrFun heq idx] using hpos)

private lemma pathTuple_tail_injOn {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) (hinj : Function.Injective (slidingWindow N M α))
    {ν μ : ℕ} (hν : ν ∈ Finset.Icc 1 (N + M)) (hμ : μ ∈ Finset.Icc 1 (N + M))
    (heq : (fun i : Fin N => pathTuple p M N α ν i.succ) =
      (fun i : Fin N => pathTuple p M N α μ i.succ)) :
    ν = μ := by
  rw [Finset.mem_Icc] at hν hμ
  by_cases hνM : ν ≤ M
  · by_cases hμM : μ ≤ M
    · rw [pathTuple_tail_eq_slidingWindow hα hνM, pathTuple_tail_eq_slidingWindow hα hμM] at heq
      exact congrArg Fin.val (hinj heq)
    · exact False.elim (pathTuple_tail_ne_of_lt hα (by omega) hμ.2 (by omega) heq)
  · by_cases hμM : μ ≤ M
    · exact False.elim (pathTuple_tail_ne_of_lt hα (by omega) hν.2 (by omega) heq.symm)
    · rcases lt_trichotomy ν μ with hlt | rfl | hgt
      · exact False.elim (pathTuple_tail_ne_of_lt hα (by omega) hμ.2 hlt heq)
      · rfl
      · exact False.elim (pathTuple_tail_ne_of_lt hα (by omega) hν.2 hgt heq.symm)

private lemma pathTuple_ne_zero {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) {ν : ℕ} (hν : ν ∈ Finset.Icc 1 (N + M)) :
    pathTuple p M N α ν ≠ 0 := by
  rw [Finset.mem_Icc] at hν
  intro hzero
  have h0 := congrFun hzero 0
  have hlt : ν + (0 : Fin (N + 1)).1 < N + M + 1 := by
    simp only [Fin.val_zero, add_zero]
    omega
  rw [pathTuple_apply_of_lt hα ν 0 hlt] at h0
  exact Nat.ne_of_gt (hα _).1 h0

/-- The root tuple `0` and the path tuples `pathTuple p M N α ν` (`1 ≤ ν ≤ N + M`) are
pairwise distinct when all digits lie in `(0, p)` and `slidingWindow N M α` is injective. -/
theorem pathTuple_injective {p M N : ℕ} {α : Fin (N + M + 1) → ℕ}
    (hα : ∀ i, 0 < α i ∧ α i < p) (hinj : Function.Injective (slidingWindow N M α)) :
    Set.InjOn (fun ν => if ν = 0 then (0 : Fin (N + 1) → ℕ) else pathTuple p M N α ν)
      (Finset.range (N + M + 1)) := by
  intro ν hν μ hμ heq
  rw [Finset.mem_coe, Finset.mem_range] at hν hμ
  by_cases hν0 : ν = 0
  · by_cases hμ0 : μ = 0
    · exact hν0.trans hμ0.symm
    · have hμ1 : 1 ≤ μ := by omega
      have hμ2 : μ ≤ N + M := by omega
      simp only [hν0, ↓reduceIte, hμ0] at heq
      exact False.elim (pathTuple_ne_zero hα (Finset.mem_Icc.mpr ⟨hμ1, hμ2⟩) heq.symm)
  · by_cases hμ0 : μ = 0
    · have hν1 : 1 ≤ ν := by omega
      have hν2 : ν ≤ N + M := by omega
      simp only [hν0, ↓reduceIte, hμ0] at heq
      exact False.elim (pathTuple_ne_zero hα (Finset.mem_Icc.mpr ⟨hν1, hν2⟩) heq)
    · have hν1 : 1 ≤ ν := by omega
      have hν2 : ν ≤ N + M := by omega
      have hμ1 : 1 ≤ μ := by omega
      have hμ2 : μ ≤ N + M := by omega
      simp only [hν0, ↓reduceIte, hμ0] at heq
      exact pathTuple_tail_injOn hα hinj
        (Finset.mem_Icc.mpr ⟨hν1, hν2⟩)
        (Finset.mem_Icc.mpr ⟨hμ1, hμ2⟩)
        (funext fun i => congrFun heq i.succ)

/-- No leaf-level sibling tuple `(c, α₁, ..., α_N)` equals `0` or `pathTuple p M N α ν`
for any `1 ≤ ν ≤ N + M`. -/
theorem leafSibling_ne_pathTuple {p M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α)) (c : ℕ) :
    (Fin.cons c (fun i : Fin N => α ⟨i.1 + 1, by omega⟩) : Fin (N + 1) → ℕ) ≠ 0 ∧
      ∀ ν ∈ Finset.Icc 1 (N + M),
        (Fin.cons c (fun i : Fin N => α ⟨i.1 + 1, by omega⟩) : Fin (N + 1) → ℕ) ≠
          pathTuple p M N α ν := by
  refine ⟨?_, ?_⟩
  · intro hzero
    have h1 := congrFun hzero (⟨0, hN⟩ : Fin N).succ
    simp only [Fin.cons_succ, Pi.zero_apply] at h1
    exact Nat.ne_of_gt (hα ⟨1, by omega⟩).1 h1
  · intro ν hν heq
    have hν' := Finset.mem_Icc.mp hν
    by_cases hνM : ν ≤ M
    · have htail : slidingWindow N M α ⟨0, by omega⟩ = slidingWindow N M α ⟨ν, by omega⟩ := by
        rw [← pathTuple_tail_eq_slidingWindow hα hνM]
        ext i
        have hi := congrFun heq i.succ
        simp only [Fin.cons_succ] at hi
        simpa [slidingWindow_apply, add_comm] using hi
      have h0 : (0 : ℕ) = ν := congrArg Fin.val (hinj htail)
      omega
    · have hlast := congrFun heq (Fin.last N)
      have hle_last : N + M + 1 ≤ ν + (Fin.last N).1 := by
        simp only [Fin.val_last]
        omega
      rw [pathTuple_apply_of_le hα ν (Fin.last N) hle_last] at hlast
      have hlast_eq : Fin.last N = (⟨N - 1, by omega⟩ : Fin N).succ := Fin.ext (by simp; omega)
      rw [hlast_eq, Fin.cons_succ] at hlast
      exact Nat.ne_of_gt (hα ⟨N, by omega⟩).1 (by simpa [Nat.sub_add_cancel hN] using hlast)

/-- No non-root node sibling `(c, pathTuple ν 1, ..., pathTuple ν N)` (`c ≠ pathTuple ν 0`,
and `c ≠ 0` when `ν = N + M`) equals `0` or `pathTuple p M N α μ` for `1 ≤ μ ≤ N + M`. -/
theorem nodeSibling_ne_pathTuple {p M N : ℕ} (hN : 1 ≤ N)
    {α : Fin (N + M + 1) → ℕ} (hα : ∀ i, 0 < α i ∧ α i < p)
    (hinj : Function.Injective (slidingWindow N M α))
    {ν : ℕ} (hν : ν ∈ Finset.Icc 1 (N + M)) {c : ℕ}
    (hc : c ≠ pathTuple p M N α ν 0) (hc0 : ν = N + M → c ≠ 0) :
    (Fin.cons c (fun i : Fin N => pathTuple p M N α ν i.succ) : Fin (N + 1) → ℕ) ≠ 0 ∧
      ∀ μ ∈ Finset.Icc 1 (N + M),
        (Fin.cons c (fun i : Fin N => pathTuple p M N α ν i.succ) : Fin (N + 1) → ℕ) ≠
          pathTuple p M N α μ := by
  have hν' := Finset.mem_Icc.mp hν
  refine ⟨?_, ?_⟩
  · intro hzero
    rcases eq_or_ne c 0 with rfl | hcnz
    · have hlt : ν < N + M := by
        by_contra hge
        exact hc0 (by omega) rfl
      have h1 := congrFun hzero (⟨0, hN⟩ : Fin N).succ
      simp only [Fin.cons_succ, Pi.zero_apply] at h1
      have hlt_idx : ν + ((⟨0, hN⟩ : Fin N).succ : Fin (N + 1)).1 < N + M + 1 := by
        simp only [Fin.val_succ]
        omega
      rw [pathTuple_apply_of_lt hα ν (⟨0, hN⟩ : Fin N).succ hlt_idx] at h1
      exact Nat.ne_of_gt (hα _).1 h1
    · exact hcnz (congrFun hzero 0)
  · intro μ hμ heq
    have htail : (fun i : Fin N => pathTuple p M N α ν i.succ) =
        (fun i : Fin N => pathTuple p M N α μ i.succ) := by
      ext i
      have hi := congrFun heq i.succ
      simpa only [Fin.cons_succ] using hi
    have hνμ : ν = μ := pathTuple_tail_injOn hα hinj hν hμ htail
    subst hνμ
    exact hc (congrFun heq 0)

end Papers.arxiv_2608_16516
