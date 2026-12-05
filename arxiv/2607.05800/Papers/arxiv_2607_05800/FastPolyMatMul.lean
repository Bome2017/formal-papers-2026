module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.PolyMatMulEven
public import Papers.arxiv_2607_05800.KrylovProjections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Fast Matrix-Polynomial Multiplication and Block-Toeplitz Products

This module combines `PolyMatMulOdd` (characteristic `≠ 2`, Schönhage–Strassen radix-2) and
`PolyMatMulEven` (characteristic `= 2`, Schönhage radix-3) into a field-uniform matrix-polynomial
multiplication routine `fastPolyMatMulM` over every field `F`, and builds fast lower- and
upper-triangular block-Toeplitz matrix-block products for displacement-structured algebra:

- `linConv`, `fastPolyMatMulM`, `eval_fastPolyMatMulM`, `countQueries_fastPolyMatMulM_le`:
  exact linear convolution of length-`n` sequences of `s × s` matrices over any field `F` in
  `O((n + 1) * (Nat.clog 2 (n + 2) + 1)^3 * c * s^ω)` field operations.
- `blockMatrixOf`, `blockColOf`, `toBlockCol`: block-matrix constructors on `Fin (q * s)` via
  `blockIdxEquiv`.
- `blockLowerTriToeplitz`, `blockUpperTriToeplitz`, `applyBlockLowerTriToeplitzM`,
  `applyBlockUpperTriToeplitzM`: exact block-triangular Toeplitz products via a single call to
  `fastPolyMatMulM`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Exact linear matrix-polynomial convolution -/

/-- Exact linear convolution of two length-`n` matrix polynomials into length `2 * n`. -/
def linConv {R : Type*} [Ring R] {n : ℕ} (A B : Fin n → R) : Fin (2 * n) → R :=
  fun k => ∑ i : Fin n, ∑ j : Fin n, if i.1 + j.1 = k.1 then A i * B j else 0

private theorem clog3_le_clog2 (m : ℕ) : Nat.clog 3 m ≤ Nat.clog 2 m := by
  refine Nat.clog_le_of_le_pow ?_
  calc m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
    _ ≤ 3 ^ Nat.clog 2 m := Nat.pow_le_pow_left (by norm_num) _

private theorem pow_clog_two_mul_le (n : ℕ) : 2 ^ Nat.clog 2 (2 * n) ≤ 4 * (n + 1) := by
  by_cases hn : n = 0
  · subst hn; norm_num
  · have hge : 1 ≤ Nat.clog 2 (2 * n) := by
      have h2 : 1 < 2 * n := by omega
      by_contra h0
      have hzero : Nat.clog 2 (2 * n) = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * n)
      rw [hzero, pow_zero] at hle; omega
    have hlt : 2 ^ (Nat.clog 2 (2 * n) - 1) < 2 * n := by
      by_contra h
      have hle : Nat.clog 2 (2 * n) ≤ Nat.clog 2 (2 * n) - 1 :=
        Nat.clog_le_of_le_pow (not_lt.mp h)
      omega
    have hpow : 2 ^ Nat.clog 2 (2 * n) = 2 * 2 ^ (Nat.clog 2 (2 * n) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hge, pow_succ']
    omega

private theorem pow_clog3_two_mul_le (n : ℕ) : 3 ^ Nat.clog 3 (2 * n) ≤ 6 * (n + 1) := by
  by_cases hn : n = 0
  · subst hn; norm_num
  · have hge : 1 ≤ Nat.clog 3 (2 * n) := by
      have h2 : 1 < 2 * n := by omega
      by_contra h0
      have hzero : Nat.clog 3 (2 * n) = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 3) (2 * n)
      rw [hzero, pow_zero] at hle; omega
    have hlt : 3 ^ (Nat.clog 3 (2 * n) - 1) < 2 * n := by
      by_contra h
      have hle : Nat.clog 3 (2 * n) ≤ Nat.clog 3 (2 * n) - 1 :=
        Nat.clog_le_of_le_pow (not_lt.mp h)
      omega
    have hpow : 3 ^ Nat.clog 3 (2 * n) = 3 * 3 ^ (Nat.clog 3 (2 * n) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hge, pow_succ']
    omega

private theorem clog_two_mul_le (n : ℕ) : Nat.clog 2 (2 * n) ≤ Nat.clog 2 (n + 2) + 1 := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_succ']
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  omega

/-- Field-uniform fast matrix-polynomial multiplication in `FreeM (FieldOpQuery F)`. Dispatches
dynamically on `isZeroM (2 : F)` between `negConvFastM` (char `≠ 2`) and `cyc3ConvFastM`
(char `= 2`). -/
noncomputable def fastPolyMatMulM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {n s : ℕ}
    (A B : Fin n → Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Fin (2 * n) → Matrix (Fin s) (Fin s) F) := do
  let isChar2 ← isZeroM (2 : F)
  if isChar2 then
    let b := Nat.clog 3 (2 * n)
    have hle : 2 * n ≤ 3 ^ b := Nat.le_pow_clog (by norm_num) (2 * n)
    let Ap : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F :=
      fun i => if h : i.1 < n then A ⟨i.1, h⟩ else 0
    let Bp : Fin (2 * 3 ^ b) → Matrix (Fin s) (Fin s) F :=
      fun i => if h : i.1 < n then B ⟨i.1, h⟩ else 0
    let C ← cyc3ConvFastM hmm b Ap Bp
    pure fun k => C ⟨k.1, by omega⟩
  else
    let b := Nat.clog 2 (2 * n)
    have hle : 2 * n ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) (2 * n)
    let Ap : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F :=
      fun i => if h : i.1 < n then A ⟨i.1, h⟩ else 0
    let Bp : Fin (2 ^ b) → Matrix (Fin s) (Fin s) F :=
      fun i => if h : i.1 < n then B ⟨i.1, h⟩ else 0
    let C ← negConvFastM hmm b Ap Bp
    pure fun k => C ⟨k.1, by omega⟩

/-- Exactness of `fastPolyMatMulM`: computes `linConv A B` over every field `F`. -/
theorem eval_fastPolyMatMulM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {n s : ℕ}
    (A B : Fin n → Matrix (Fin s) (Fin s) F) :
    (fastPolyMatMulM hmm A B).eval fieldOpOracle = linConv A B := by
  simp only [fastPolyMatMulM, eval_bind, eval_isZeroM]
  by_cases h2 : (2 : F) = 0
  · simp only [decide_eq_true h2, ite_true, eval_bind, eval_pure, eval_cyc3ConvFastM h2]
    funext k
    have hle : 2 * n ≤ 3 ^ Nat.clog 3 (2 * n) := Nat.le_pow_clog (by norm_num) (2 * n)
    have hn_le : n ≤ 2 * 3 ^ Nat.clog 3 (2 * n) := by omega
    rw [cyc3Conv_apply, linConv]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      fun i : Fin n => (⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ : Fin (2 * 3 ^ Nat.clog 3 (2 * n)))))]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
        fun j : Fin n => (⟨j.1, lt_of_lt_of_le j.2 hn_le⟩ : Fin (2 * 3 ^ Nat.clog 3 (2 * n)))))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : i.1 + j.1 < 3 ^ Nat.clog 3 (2 * n) := by have := i.2; have := j.2; omega
        have hklt : k.1 < 3 ^ Nat.clog 3 (2 * n) := by have := k.2; omega
        simp only [dite_eq_left i.2, dite_eq_left j.2]
        rw [cyc3Term_of_lt hlt (by simpa using hklt)]
      · intro j _ hjn
        have hjge : ¬ j.1 < n := fun hlt =>
          hjn (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [dite_eq_right hjge, mul_zero, cyc3Term_zero_val]
    · intro i _ hin
      have hige : ¬ i.1 < n := fun hlt =>
        hin (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      exact Finset.sum_eq_zero fun j _ => by
        simp only [dite_eq_right hige, zero_mul, cyc3Term_zero_val]
  · simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, eval_bind, eval_pure,
      eval_negConvFastM h2]
    funext k
    have hle : 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog (by norm_num) (2 * n)
    have hn_le : n ≤ 2 ^ Nat.clog 2 (2 * n) := by omega
    rw [negConv_apply, linConv]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      fun i : Fin n => (⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ : Fin (2 ^ Nat.clog 2 (2 * n)))))]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
        fun j : Fin n => (⟨j.1, lt_of_lt_of_le j.2 hn_le⟩ : Fin (2 ^ Nat.clog 2 (2 * n)))))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : i.1 + j.1 < 2 ^ Nat.clog 2 (2 * n) := by have := i.2; have := j.2; omega
        simp only [dite_eq_left i.2, dite_eq_left j.2, negSignTerm_of_lt hlt]
      · intro j _ hjn
        have hjge : ¬ j.1 < n := fun hlt =>
          hjn (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp only [dite_eq_right hjge, mul_zero, negSignTerm_zero_val]
    · intro i _ hin
      have hige : ¬ i.1 < n := fun hlt =>
        hin (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      exact Finset.sum_eq_zero fun j _ => by
        simp only [dite_eq_right hige, zero_mul, negSignTerm_zero_val]

/-- Field-uniform worst-case cost of `fastPolyMatMulM`: at most
`1441 * (n + 1) * (Nat.clog 2 (n + 2) + 1)^3 * c * s^ω` for all `s ≥ 1`, `ω ≥ 2`, `c ≥ 1`. -/
theorem countQueries_fastPolyMatMulM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {n s : ℕ} (hs : 1 ≤ s)
    (A B : Fin n → Matrix (Fin s) (Fin s) F) :
    ((fastPolyMatMulM hmm A B).countQueries fieldOpOracle : ℝ) ≤
      1441 * ((n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
  have h1_le_cs : (1 : ℝ) ≤ c * (s : ℝ) ^ ω := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hpow : (1 : ℝ) ≤ (s : ℝ) ^ ω := Real.one_le_rpow hs1 (by linarith)
    nlinarith
  have hlog_ge1 : (1 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hlog3_ge1 : (1 : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hlog_ge1
  have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hunit : (1 : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
    have h12 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 := by
      nlinarith
    nlinarith
  simp only [fastPolyMatMulM, countQueries_eq_cost_one, cost_bind, eval_isZeroM]
  have hisZero : (isZeroM (2 : F)).cost fieldOpOracle (fun _ => (1 : ℕ)) = 1 :=
    countQueries_isZeroM _
  rw [hisZero]
  by_cases h2 : (2 : F) = 0
  · simp only [decide_eq_true h2, ite_true, cost_bind, cost_pure, add_zero, Nat.cast_add,
      Nat.cast_one]
    set b := Nat.clog 3 (2 * n)
    have hcost := countQueries_cyc3ConvFastM_le hmm hω hc hs b
      (fun i : Fin (2 * 3 ^ b) => if h : i.1 < n then A ⟨i.1, h⟩ else 0)
      (fun i : Fin (2 * 3 ^ b) => if h : i.1 < n then B ⟨i.1, h⟩ else 0)
    have h3b : ((3 ^ b : ℕ) : ℝ) ≤ 6 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast pow_clog3_two_mul_le n
    have hmb : ((max 1 (b - 1) : ℕ) : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      have h1 : b ≤ Nat.clog 2 (n + 2) + 1 := (clog3_le_clog2 (2 * n)).trans (clog_two_mul_le n)
      have h2' : max 1 (b - 1) ≤ Nat.clog 2 (n + 2) + 1 := max_le (by omega) (by omega)
      exact_mod_cast h2'
    have hmb3 : ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hmb 3
    have hprod : ((3 ^ b : ℕ) : ℝ) * ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 ≤
        6 * ((n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      mul_le_mul h3b hmb3 (by positivity) (by positivity)
    have hmul : 240 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) ≤
        1440 * ((n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
      have hnn : 0 ≤ 240 * (c * (s : ℝ) ^ ω) := by positivity
      have := mul_le_mul_of_nonneg_left hprod hnn
      linarith
    have hcost' : (((cyc3ConvFastM hmm b
        (fun i : Fin (2 * 3 ^ b) => if h : i.1 < n then A ⟨i.1, h⟩ else 0)
        (fun i : Fin (2 * 3 ^ b) => if h : i.1 < n then B ⟨i.1, h⟩ else 0)).cost fieldOpOracle
        (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤
        240 * ((3 ^ b : ℕ) : ℝ) * ((max 1 (b - 1) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := hcost
    push_cast at hunit hmul hcost' ⊢; linarith
  · simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, cost_bind, cost_pure, add_zero,
      Nat.cast_add, Nat.cast_one]
    set b := Nat.clog 2 (2 * n)
    have hcost := countQueries_negConvFastM_le hmm hω hc hs b
      (fun i : Fin (2 ^ b) => if h : i.1 < n then A ⟨i.1, h⟩ else 0)
      (fun i : Fin (2 ^ b) => if h : i.1 < n then B ⟨i.1, h⟩ else 0)
    have h2b : ((2 ^ b : ℕ) : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast pow_clog_two_mul_le n
    have hmb : ((max 1 (b - 2) : ℕ) : ℝ) ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
      have h1 : b ≤ Nat.clog 2 (n + 2) + 1 := clog_two_mul_le n
      have h2' : max 1 (b - 2) ≤ Nat.clog 2 (n + 2) + 1 := max_le (by omega) (by omega)
      exact_mod_cast h2'
    have hmb3 : ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 ≤ ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hmb 3
    have hprod : ((2 ^ b : ℕ) : ℝ) * ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 ≤
        4 * ((n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      mul_le_mul h2b hmb3 (by positivity) (by positivity)
    have hmul : 24 * ((2 ^ b : ℕ) : ℝ) * ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) ≤
        96 * ((n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
      have hnn : 0 ≤ 24 * (c * (s : ℝ) ^ ω) := by positivity
      have := mul_le_mul_of_nonneg_left hprod hnn
      linarith
    have hcost' : (((negConvFastM hmm b
        (fun i : Fin (2 ^ b) => if h : i.1 < n then A ⟨i.1, h⟩ else 0)
        (fun i : Fin (2 ^ b) => if h : i.1 < n then B ⟨i.1, h⟩ else 0)).cost fieldOpOracle
        (fun _ => (1 : ℕ)) : ℕ) : ℝ) ≤
        24 * ((2 ^ b : ℕ) : ℝ) * ((max 1 (b - 2) : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := hcost
    push_cast at hunit hmul hcost' ⊢; linarith

/-! ### Block-matrix helpers and fast triangular block-Toeplitz products -/

/-- Assemble a `q × q` block matrix with `s × s` blocks over `R` via `blockIdxEquiv`. -/
@[expose] def blockMatrixOf {R : Type*} {q s : ℕ}
    (B : Fin q → Fin q → Matrix (Fin s) (Fin s) R) : Matrix (Fin (q * s)) (Fin (q * s)) R :=
  Matrix.of fun r c =>
    let rp := (blockIdxEquiv q s).symm r
    let cp := (blockIdxEquiv q s).symm c
    B rp.1 cp.1 rp.2 cp.2

@[simp]
theorem blockMatrixOf_apply {R : Type*} {q s : ℕ}
    (B : Fin q → Fin q → Matrix (Fin s) (Fin s) R) (i j : Fin q) (a b : Fin s) :
    blockMatrixOf B (blockIdxEquiv q s (i, a)) (blockIdxEquiv q s (j, b)) = B i j a b := by
  simp [blockMatrixOf]

/-- Entry formula for `blockMatrixOf` at arbitrary coordinates `(r, c)`. -/
theorem blockMatrixOf_entry {R : Type*} {q s : ℕ}
    (B : Fin q → Fin q → Matrix (Fin s) (Fin s) R) (r c : Fin (q * s)) :
    blockMatrixOf B r c =
      B ((blockIdxEquiv q s).symm r).1 ((blockIdxEquiv q s).symm c).1
        ((blockIdxEquiv q s).symm r).2 ((blockIdxEquiv q s).symm c).2 :=
  rfl

/-- Extract the `(i, j)` `s × s` block of a `(q * s) × (q * s)` matrix. -/
@[expose] def blockEntry {R : Type*} {q s : ℕ} (M : Matrix (Fin (q * s)) (Fin (q * s)) R)
    (i j : Fin q) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun a b => M (blockIdxEquiv q s (i, a)) (blockIdxEquiv q s (j, b))

/-- Entry formula for `blockEntry`. -/
theorem blockEntry_apply {R : Type*} {q s : ℕ} (M : Matrix (Fin (q * s)) (Fin (q * s)) R)
    (i j : Fin q) (a b : Fin s) :
    blockEntry M i j a b = M (blockIdxEquiv q s (i, a)) (blockIdxEquiv q s (j, b)) :=
  rfl

/-- Assemble a `(q * s) × s` block-column matrix from `q` blocks of size `s × s`. -/
@[expose] def blockColOf {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) : Matrix (Fin (q * s)) (Fin s) R :=
  Matrix.of fun r b =>
    let rp := (blockIdxEquiv q s).symm r
    V rp.1 rp.2 b

/-- Entry formula for `blockColOf` at arbitrary row `r`. -/
theorem blockColOf_entry {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) (r : Fin (q * s)) (b : Fin s) :
    blockColOf V r b = V ((blockIdxEquiv q s).symm r).1 ((blockIdxEquiv q s).symm r).2 b :=
  rfl

/-- Entry formula for `blockColOf` at block index `(i, a)`. -/
theorem blockColOf_apply {R : Type*} {q s : ℕ}
    (V : Fin q → Matrix (Fin s) (Fin s) R) (i : Fin q) (a b : Fin s) :
    blockColOf V (blockIdxEquiv q s (i, a)) b = V i a b := by
  simp [blockColOf]

/-- Extract the `q` blocks of size `s × s` from a `(q * s) × s` matrix. -/
@[expose] def toBlockCol {R : Type*} {q s : ℕ}
    (X : Matrix (Fin (q * s)) (Fin s) R) : Fin q → Matrix (Fin s) (Fin s) R :=
  fun i => Matrix.of fun a b => X (blockIdxEquiv q s (i, a)) b

/-- Entry formula for `toBlockCol`. -/
theorem toBlockCol_apply {R : Type*} {q s : ℕ}
    (X : Matrix (Fin (q * s)) (Fin s) R) (i : Fin q) (a b : Fin s) :
    toBlockCol X i a b = X (blockIdxEquiv q s (i, a)) b :=
  rfl

@[simp]
theorem blockColOf_toBlockCol {R : Type*} {q s : ℕ} (X : Matrix (Fin (q * s)) (Fin s) R) :
    blockColOf (toBlockCol X) = X := by
  ext r b; simp [blockColOf, toBlockCol]

@[simp]
theorem toBlockCol_blockColOf {R : Type*} {q s : ℕ} (V : Fin q → Matrix (Fin s) (Fin s) R) :
    toBlockCol (blockColOf V) = V := by
  funext i; ext a b; simp [blockColOf, toBlockCol]

theorem blockMatrixOf_mul_blockColOf {R : Type*} [Semiring R] {q s : ℕ}
    (B : Fin q → Fin q → Matrix (Fin s) (Fin s) R)
    (V : Fin q → Matrix (Fin s) (Fin s) R) :
    blockMatrixOf B * blockColOf V =
      blockColOf fun i => ∑ j : Fin q, B i j * V j := by
  ext r c
  have hr : r = blockIdxEquiv q s ((blockIdxEquiv q s).symm r) :=
    ((blockIdxEquiv q s).apply_symm_apply r).symm
  rw [hr]
  simp only [Matrix.mul_apply, blockColOf, Equiv.symm_apply_apply, Matrix.of_apply,
    Matrix.sum_apply]
  rw [← (blockIdxEquiv q s).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [blockMatrixOf]

theorem blockMatrixOf_mul {R : Type*} [Semiring R] {q s : ℕ}
    (A B : Fin q → Fin q → Matrix (Fin s) (Fin s) R) :
    blockMatrixOf A * blockMatrixOf B =
      blockMatrixOf fun i k => ∑ j : Fin q, A i j * B j k := by
  ext r c
  have hr : r = blockIdxEquiv q s ((blockIdxEquiv q s).symm r) :=
    ((blockIdxEquiv q s).apply_symm_apply r).symm
  have hc : c = blockIdxEquiv q s ((blockIdxEquiv q s).symm c) :=
    ((blockIdxEquiv q s).apply_symm_apply c).symm
  rw [hr, hc]
  simp only [Matrix.mul_apply, blockMatrixOf, Equiv.symm_apply_apply, Matrix.of_apply,
    Matrix.sum_apply]
  rw [← (blockIdxEquiv q s).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Lower-triangular block-Toeplitz matrix `L(G)` with `(i, j)` block `G (i - j)` for `j ≤ i`. -/
@[expose] def blockLowerTriToeplitz {R : Type*} [Zero R] {q s : ℕ}
    (G : Fin q → Matrix (Fin s) (Fin s) R) : Matrix (Fin (q * s)) (Fin (q * s)) R :=
  blockMatrixOf fun i j => if h : j.1 ≤ i.1 then G ⟨i.1 - j.1, by have := i.2; omega⟩ else 0

/-- Block-matrix characterization of `blockLowerTriToeplitz`. -/
theorem blockLowerTriToeplitz_eq_blockMatrixOf {R : Type*} [Zero R] {q s : ℕ}
    (G : Fin q → Matrix (Fin s) (Fin s) R) :
    blockLowerTriToeplitz G =
      blockMatrixOf fun i j => if h : j.1 ≤ i.1 then G ⟨i.1 - j.1, by have := i.2; omega⟩ else 0 :=
  rfl

/-- Upper-triangular block-Toeplitz matrix `U(H)` with `(i, j)` block `H (j - i)` for `i ≤ j`. -/
@[expose] def blockUpperTriToeplitz {R : Type*} [Zero R] {q s : ℕ}
    (H : Fin q → Matrix (Fin s) (Fin s) R) : Matrix (Fin (q * s)) (Fin (q * s)) R :=
  blockMatrixOf fun i j => if h : i.1 ≤ j.1 then H ⟨j.1 - i.1, by have := j.2; omega⟩ else 0

/-- Block-matrix characterization of `blockUpperTriToeplitz`. -/
theorem blockUpperTriToeplitz_eq_blockMatrixOf {R : Type*} [Zero R] {q s : ℕ}
    (H : Fin q → Matrix (Fin s) (Fin s) R) :
    blockUpperTriToeplitz H =
      blockMatrixOf fun i j => if h : i.1 ≤ j.1 then H ⟨j.1 - i.1, by have := j.2; omega⟩ else 0 :=
  rfl

/-- Fast application of `blockLowerTriToeplitz G` to a `(q * s) × s` block `X` via one call to
`fastPolyMatMulM`. -/
noncomputable def applyBlockLowerTriToeplitzM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s : ℕ}
    (G : Fin q → Matrix (Fin s) (Fin s) F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin (q * s)) (Fin s) F) := do
  let conv ← fastPolyMatMulM hmm G (toBlockCol X)
  pure (blockColOf fun i => conv ⟨i.1, by have := i.2; omega⟩)

/-- Exactness of `applyBlockLowerTriToeplitzM`. -/
theorem eval_applyBlockLowerTriToeplitzM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s : ℕ}
    (G : Fin q → Matrix (Fin s) (Fin s) F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    (applyBlockLowerTriToeplitzM hmm G X).eval fieldOpOracle =
      blockLowerTriToeplitz G * X := by
  simp only [applyBlockLowerTriToeplitzM, eval_bind, eval_fastPolyMatMulM, eval_pure]
  conv_rhs => rw [← blockColOf_toBlockCol X]
  rw [blockLowerTriToeplitz, blockMatrixOf_mul_blockColOf]
  congr 1; funext i
  rw [linConv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.1 ≤ i.1
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨i.1 - j.1, by have := i.2; omega⟩]
    · simp [show i.1 - j.1 + j.1 = i.1 by omega]
    · intro u _ hu
      have hne : u.1 + j.1 ≠ i.1 := fun h => hu (Fin.ext (by dsimp only; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hj, zero_mul]
    exact Finset.sum_eq_zero fun u _ => by simp [show u.1 + j.1 ≠ i.1 by omega]

/-- Worst-case cost of `applyBlockLowerTriToeplitzM`. -/
theorem countQueries_applyBlockLowerTriToeplitzM_le {F : Type} [Field F] [DecidableEq F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {q s : ℕ} (hs : 1 ≤ s)
    (G : Fin q → Matrix (Fin s) (Fin s) F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    ((applyBlockLowerTriToeplitzM hmm G X).countQueries fieldOpOracle : ℝ) ≤
      1441 * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
  simpa only [applyBlockLowerTriToeplitzM, countQueries_eq_cost_one, cost_bind, cost_pure,
    add_zero] using countQueries_fastPolyMatMulM_le hmm hω hc hs G (toBlockCol X)

/-- Fast application of `blockUpperTriToeplitz H` to a `(q * s) × s` block `X` via one call to
`fastPolyMatMulM`. -/
noncomputable def applyBlockUpperTriToeplitzM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s : ℕ}
    (H : Fin q → Matrix (Fin s) (Fin s) F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin (q * s)) (Fin s) F) := do
  let Xrev : Fin q → Matrix (Fin s) (Fin s) F :=
    fun j => toBlockCol X ⟨q - 1 - j.1, by have := j.2; omega⟩
  let conv ← fastPolyMatMulM hmm H Xrev
  pure (blockColOf fun i => conv ⟨q - 1 - i.1, by have := i.2; omega⟩)

/-- Exactness of `applyBlockUpperTriToeplitzM`. -/
theorem eval_applyBlockUpperTriToeplitzM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {q s : ℕ}
    (H : Fin q → Matrix (Fin s) (Fin s) F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    (applyBlockUpperTriToeplitzM hmm H X).eval fieldOpOracle =
      blockUpperTriToeplitz H * X := by
  simp only [applyBlockUpperTriToeplitzM, eval_bind, eval_fastPolyMatMulM, eval_pure]
  conv_rhs => rw [← blockColOf_toBlockCol X]
  rw [blockUpperTriToeplitz, blockMatrixOf_mul_blockColOf]
  congr 1; funext i
  rw [linConv, Finset.sum_comm]
  let rev : Fin q ≃ Fin q :=
    { toFun := fun j => ⟨q - 1 - j.1, by have := j.2; omega⟩
      invFun := fun j => ⟨q - 1 - j.1, by have := j.2; omega⟩
      left_inv := fun j => Fin.ext (by have := j.2; dsimp only; omega)
      right_inv := fun j => Fin.ext (by have := j.2; dsimp only; omega) }
  rw [← rev.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [rev]
  have hrev_j : (⟨q - 1 - (q - 1 - j.1), by have := j.2; omega⟩ : Fin q) = j :=
    Fin.ext (by dsimp only; have := j.2; omega)
  by_cases hij : i.1 ≤ j.1
  · rw [dite_eq_left hij, Finset.sum_eq_single ⟨j.1 - i.1, by have := j.2; omega⟩]
    · have heq : j.1 - i.1 + (q - 1 - j.1) = q - 1 - i.1 := by have := j.2; omega
      simp [heq, hrev_j]
    · intro u _ hu
      have hne : u.1 + (q - 1 - j.1) ≠ q - 1 - i.1 := fun h =>
        hu (Fin.ext (by dsimp only; have := j.2; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [dite_eq_right hij, zero_mul]
    exact Finset.sum_eq_zero fun u _ => by
      have hne : u.1 + (q - 1 - j.1) ≠ q - 1 - i.1 := by have := i.2; have := j.2; omega
      simp [hne]

/-- Worst-case cost of `applyBlockUpperTriToeplitzM`. -/
theorem countQueries_applyBlockUpperTriToeplitzM_le {F : Type} [Field F] [DecidableEq F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {q s : ℕ} (hs : 1 ≤ s)
    (H : Fin q → Matrix (Fin s) (Fin s) F) (X : Matrix (Fin (q * s)) (Fin s) F) :
    ((applyBlockUpperTriToeplitzM hmm H X).countQueries fieldOpOracle : ℝ) ≤
      1441 * ((q + 1 : ℕ) : ℝ) * ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * (c * (s : ℝ) ^ ω) := by
  simpa only [applyBlockUpperTriToeplitzM, countQueries_eq_cost_one, cost_bind, cost_pure,
    add_zero] using countQueries_fastPolyMatMulM_le hmm hω hc hs H
      (fun j => toBlockCol X ⟨q - 1 - j.1, by have := j.2; omega⟩)

end Papers.arxiv_2607_05800
