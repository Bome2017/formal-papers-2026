module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, J. Shallit,
   "Brown-Gerver-Ramsey Theorems in Small Dimensions", arXiv:2609.20366,
   https://arxiv.org/abs/2609.20366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Ternary Sequences, Chord Valuations, and Core Points (`arXiv:2609.20366`, Section 4)

Formalization of the first half of Section 4 of Stijn Cambie, Erik Kalviainen, and J. Shallit,
*Brown-Gerver-Ramsey Theorems in Small Dimensions* (`arXiv:2609.20366`, `shortversion9.tex`).

## Main declarations

- **Ternary parity sequences**:
  - `Papers.arxiv_2609_20366.aSeq`, `Papers.arxiv_2609_20366.bSeq`: sign sequences
    $a_n = (-1)^{f_1 + f_3 + \cdots}$ and $b_n = (-1)^{f_0 + f_2 + \cdots}$ defined directly from
    the base-$3$ digits `Nat.digits 3 n`.
  - `Papers.arxiv_2609_20366.aSeq_zero`, `Papers.arxiv_2609_20366.bSeq_zero`,
    `Papers.arxiv_2609_20366.aSeq_sq_eq_one`, `Papers.arxiv_2609_20366.bSeq_sq_eq_one`,
    `Papers.arxiv_2609_20366.aSeq_eq_one_or_neg_one`,
    `Papers.arxiv_2609_20366.bSeq_eq_one_or_neg_one`, `Papers.arxiv_2609_20366.aSeq_mul_bSeq`.
  - `Papers.arxiv_2609_20366.aSeq_rec`, `Papers.arxiv_2609_20366.bSeq_rec`: ternary shift
    recurrence $a_{3n+r} = b_n$ and $b_{3n+r} = (-1)^r a_n$ for $r < 3$.
  - `Papers.arxiv_2609_20366.aSeq_base9`, `Papers.arxiv_2609_20366.bSeq_base9`: base-$9$
    multiplicativity $a_{9q+r} = a_q a_r$ and $b_{9q+r} = b_q b_r$ for $r < 9$.
  - `Papers.arxiv_2609_20366.aSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow`,
    `Papers.arxiv_2609_20366.bSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow`,
    `Papers.arxiv_2609_20366.aSeq_eq_neg_one_pow_sum_odd_of_eq_sum_mul_pow`,
    `Papers.arxiv_2609_20366.bSeq_eq_neg_one_pow_sum_even_of_eq_sum_mul_pow`,
    `Papers.arxiv_2609_20366.aSeq_eq_neg_one_pow_sum_digits_getD`,
    `Papers.arxiv_2609_20366.bSeq_eq_neg_one_pow_sum_digits_getD`,
    `Papers.arxiv_2609_20366.aSeq_eq_neg_one_pow_sum_div_pow_mod`,
    `Papers.arxiv_2609_20366.bSeq_eq_neg_one_pow_sum_div_pow_mod`: direct alternating digit-sum
    identities for any base-$3$ expansion $n = \sum_j f_j 3^j$.
- **Partial sums and auxiliary walk points**:
  - `Papers.arxiv_2609_20366.XSeq`, `Papers.arxiv_2609_20366.YSeq`,
    `Papers.arxiv_2609_20366.ternaryAuxPointInt`, `Papers.arxiv_2609_20366.ternaryAuxPoint`:
    partial sums $X_n = \sum_{j < n} a_j$, $Y_n = \sum_{j < n} b_j$, and auxiliary points
    $R_n = (X_n, Y_n, n)$.
  - `Papers.arxiv_2609_20366.XSeq_rec`, `Papers.arxiv_2609_20366.YSeq_rec`: partial-sum shift
    identities $X_{3n+r} = 3 Y_n + r b_n$ and $Y_{3n+r} = X_n + \varepsilon_r a_n$ for $r < 3$.
- **Ternary chord $3$-adic valuation (Lemma 6)**:
  - `Papers.arxiv_2609_20366.ternaryChordNorm_ne_zero`,
    `Papers.arxiv_2609_20366.padicValInt_ternaryChordNorm`:
    for $m < n$ with $(a_m, b_m) = (a_n, b_n)$, $(X_n - X_m)^2 - 3 (Y_n - Y_m)^2 \neq 0$ and
    $\nu_3((X_n - X_m)^2 - 3 (Y_n - Y_m)^2) = \nu_3(n - m)$.
- **Core set non-collinearity and enumeration (Lemma 7)**:
  - `Papers.arxiv_2609_20366.coreSet`, `Papers.arxiv_2609_20366.coreSet_no_four_collinear`,
    `Papers.arxiv_2609_20366.coreSet_no_four_collinear_finset`: no four auxiliary points $R_n$
    with $n \in E = \{n : (a_n, b_n) = (1, 1)\}$ are collinear.
  - `Papers.arxiv_2609_20366.exists_mem_coreSet_lt_le_add_eight`,
    `Papers.arxiv_2609_20366.coreSet_infinite`, `Papers.arxiv_2609_20366.coreEnum`,
    `Papers.arxiv_2609_20366.coreEnum_zero`, `Papers.arxiv_2609_20366.coreEnum_strictMono`,
    `Papers.arxiv_2609_20366.coreEnum_mem`,
    `Papers.arxiv_2609_20366.mem_coreSet_iff_exists_coreEnum`,
    `Papers.arxiv_2609_20366.coreEnum_succ_sub_le_eight`,
    `Papers.arxiv_2609_20366.two_le_coreEnum_succ_sub`,
    `Papers.arxiv_2609_20366.even_coreEnum_succ_sub`: increasing enumeration $0 = N_0 < N_1 <
    \cdots$ of $E$ and consecutive gap bounds $2 \le N_{k+1} - N_k \le 8$ with $N_{k+1} - N_k$
    even.

## Source correspondence

- `shortversion9.tex`, Section 4 (first half): ternary parity recurrence, partial-sum shift
  identities, Lemma 6 (ternary chord $3$-adic valuation), Lemma 7 (core set non-collinearity),
  and the enumeration $0 = N_0 < N_1 < N_2 < \cdots$ of $E$.
-/

@[expose] public section

namespace Papers.arxiv_2609_20366

/-! ### Ternary Parity Sequences -/

private def oddIdxSum (L : List ℕ) : ℕ :=
  (L.mapIdx fun j d ↦ if j % 2 = 1 then d else 0).sum

private def evenIdxSum (L : List ℕ) : ℕ :=
  (L.mapIdx fun j d ↦ if j % 2 = 0 then d else 0).sum

private lemma oddIdxSum_cons (d : ℕ) (L : List ℕ) :
    oddIdxSum (d :: L) = evenIdxSum L := by
  simp only [oddIdxSum, evenIdxSum, List.mapIdx_cons, Nat.zero_mod, List.sum_cons]
  have h0 : (if (0 : ℕ) = 1 then d else 0) = 0 := by simp
  have hfun : (fun j x ↦ if (j + 1) % 2 = 1 then x else 0) =
      (fun j x ↦ if j % 2 = 0 then x else 0) := by
    funext j x
    have hmod : (j + 1) % 2 = 1 ↔ j % 2 = 0 := by omega
    simp [hmod]
  rw [h0, zero_add, hfun]

private lemma evenIdxSum_cons (d : ℕ) (L : List ℕ) :
    evenIdxSum (d :: L) = d + oddIdxSum L := by
  simp only [evenIdxSum, oddIdxSum, List.mapIdx_cons, Nat.zero_mod, ↓reduceIte, List.sum_cons]
  have hfun : (fun j x ↦ if (j + 1) % 2 = 0 then x else 0) =
      (fun j x ↦ if j % 2 = 1 then x else 0) := by
    funext j x
    have hmod : (j + 1) % 2 = 0 ↔ j % 2 = 1 := by omega
    simp [hmod]
  rw [hfun]

/-- The ternary odd-indexed digit-parity sign $a_n = (-1)^{f_1 + f_3 + \cdots}$, where
$n = \sum_{j \ge 0} f_j 3^j$ is the base-$3$ expansion (`Nat.digits 3 n`). -/
def aSeq (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((Nat.digits 3 n).mapIdx fun j d ↦ if j % 2 = 1 then d else 0).sum

/-- The ternary even-indexed digit-parity sign $b_n = (-1)^{f_0 + f_2 + \cdots}$, where
$n = \sum_{j \ge 0} f_j 3^j$ is the base-$3$ expansion (`Nat.digits 3 n`). -/
def bSeq (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((Nat.digits 3 n).mapIdx fun j d ↦ if j % 2 = 0 then d else 0).sum

theorem aSeq_def (n : ℕ) :
    aSeq n = (-1 : ℤ) ^ ((Nat.digits 3 n).mapIdx fun j d ↦ if j % 2 = 1 then d else 0).sum :=
  rfl

theorem bSeq_def (n : ℕ) :
    bSeq n = (-1 : ℤ) ^ ((Nat.digits 3 n).mapIdx fun j d ↦ if j % 2 = 0 then d else 0).sum :=
  rfl

@[simp, grind =]
theorem aSeq_zero : aSeq 0 = 1 := by
  simp [aSeq_def]

@[simp, grind =]
theorem bSeq_zero : bSeq 0 = 1 := by
  simp [bSeq_def]

@[simp]
theorem aSeq_sq_eq_one (n : ℕ) : aSeq n ^ 2 = 1 := by
  rw [aSeq_def, ← pow_mul, mul_comm, pow_mul]
  norm_num

@[simp]
theorem bSeq_sq_eq_one (n : ℕ) : bSeq n ^ 2 = 1 := by
  rw [bSeq_def, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Every term of `aSeq` takes values in $\{1, -1\}$. -/
theorem aSeq_eq_one_or_neg_one (n : ℕ) : aSeq n = 1 ∨ aSeq n = -1 :=
  sq_eq_one_iff.mp (aSeq_sq_eq_one n)

/-- Every term of `bSeq` takes values in $\{1, -1\}$. -/
theorem bSeq_eq_one_or_neg_one (n : ℕ) : bSeq n = 1 ∨ bSeq n = -1 :=
  sq_eq_one_iff.mp (bSeq_sq_eq_one n)

@[simp]
theorem aSeq_ne_zero (n : ℕ) : aSeq n ≠ 0 := by
  rcases aSeq_eq_one_or_neg_one n with h | h <;> simp [h]

@[simp]
theorem bSeq_ne_zero (n : ℕ) : bSeq n ≠ 0 := by
  rcases bSeq_eq_one_or_neg_one n with h | h <;> simp [h]

/-- Base-$3$ shift recurrence $a_{3n + r} = b_n$ for $r < 3$. -/
theorem aSeq_rec {n r : ℕ} (hr : r < 3) : aSeq (3 * n + r) = bSeq n := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [aSeq_def, bSeq_def, show 3 * n + 0 = 0 + 3 * n by omega,
        Nat.digits_add 3 (by decide) 0 n hr (Or.inr hn0)]
      change (-1 : ℤ) ^ oddIdxSum (0 :: Nat.digits 3 n) =
        (-1 : ℤ) ^ evenIdxSum (Nat.digits 3 n)
      rw [oddIdxSum_cons]
  · rw [aSeq_def, bSeq_def, show 3 * n + r = r + 3 * n by omega,
      Nat.digits_add 3 (by decide) r n hr (Or.inl hr0)]
    change (-1 : ℤ) ^ oddIdxSum (r :: Nat.digits 3 n) =
      (-1 : ℤ) ^ evenIdxSum (Nat.digits 3 n)
    rw [oddIdxSum_cons]

/-- Base-$3$ shift recurrence $b_{3n + r} = (-1)^r a_n$ for $r < 3$. -/
theorem bSeq_rec {n r : ℕ} (hr : r < 3) : bSeq (3 * n + r) = (-1 : ℤ) ^ r * aSeq n := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [bSeq_def, aSeq_def, show 3 * n + 0 = 0 + 3 * n by omega,
        Nat.digits_add 3 (by decide) 0 n hr (Or.inr hn0)]
      change (-1 : ℤ) ^ evenIdxSum (0 :: Nat.digits 3 n) =
        (-1 : ℤ) ^ 0 * (-1 : ℤ) ^ oddIdxSum (Nat.digits 3 n)
      rw [evenIdxSum_cons]
      simp
  · rw [bSeq_def, aSeq_def, show 3 * n + r = r + 3 * n by omega,
      Nat.digits_add 3 (by decide) r n hr (Or.inl hr0)]
    change (-1 : ℤ) ^ evenIdxSum (r :: Nat.digits 3 n) =
      (-1 : ℤ) ^ r * (-1 : ℤ) ^ oddIdxSum (Nat.digits 3 n)
    rw [evenIdxSum_cons, pow_add]

/-- Base-$9$ multiplicativity $a_{9q + r} = a_q a_r$ for $r < 9$. -/
theorem aSeq_base9 {q r : ℕ} (hr : r < 9) : aSeq (9 * q + r) = aSeq q * aSeq r := by
  have hdiv : r / 3 < 3 := by omega
  have hmod : r % 3 < 3 := by omega
  have heq : 9 * q + r = 3 * (3 * q + r / 3) + r % 3 := by omega
  have hreq : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
  have h0 : r / 3 = 3 * 0 + r / 3 := by omega
  rw [heq, aSeq_rec hmod, bSeq_rec hdiv]
  conv_rhs => rw [hreq, aSeq_rec hmod, h0, bSeq_rec hdiv, aSeq_zero, mul_one]
  ring

/-- Base-$9$ multiplicativity $b_{9q + r} = b_q b_r$ for $r < 9$. -/
theorem bSeq_base9 {q r : ℕ} (hr : r < 9) : bSeq (9 * q + r) = bSeq q * bSeq r := by
  have hdiv : r / 3 < 3 := by omega
  have hmod : r % 3 < 3 := by omega
  have heq : 9 * q + r = 3 * (3 * q + r / 3) + r % 3 := by omega
  have hreq : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
  have h0 : r / 3 = 3 * 0 + r / 3 := by omega
  rw [heq, bSeq_rec hmod, aSeq_rec hdiv]
  conv_rhs => rw [hreq, bSeq_rec hmod, h0, aSeq_rec hdiv, bSeq_zero, mul_one]
  ring

/-- The product $a_n b_n$ equals $(-1)^n$ for every $n \in \mathbb{N}$. -/
theorem aSeq_mul_bSeq (n : ℕ) : aSeq n * bSeq n = (-1 : ℤ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn3 : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      have hmod : n % 3 < 3 := Nat.mod_lt n (by decide)
      have heq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      rw [heq, aSeq_rec hmod, bSeq_rec hmod]
      calc
        bSeq (n / 3) * ((-1 : ℤ) ^ (n % 3) * aSeq (n / 3))
            = (-1 : ℤ) ^ (n % 3) * (aSeq (n / 3) * bSeq (n / 3)) := by ring
        _ = (-1 : ℤ) ^ (n % 3) * (-1 : ℤ) ^ (n / 3) := by rw [ih (n / 3) hn3]
        _ = (-1 : ℤ) ^ (n % 3 + n / 3) := (pow_add (-1 : ℤ) _ _).symm
        _ = (-1 : ℤ) ^ (3 * (n / 3) + n % 3) := by
            rw [show 3 * (n / 3) + n % 3 = (n % 3 + n / 3) + 2 * (n / 3) by omega,
              pow_add (-1 : ℤ) (n % 3 + n / 3) (2 * (n / 3)), pow_mul]
            norm_num

private lemma seq_eq_neg_one_pow_sum_aux (K : ℕ) :
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < K, f j < 3) →
      n = ∑ j ∈ Finset.range K, f j * 3 ^ j →
      aSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range K, if j % 2 = 1 then f j else 0) ∧
      bSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range K, if j % 2 = 0 then f j else 0) := by
  induction K with
  | zero =>
    intro n f _ hn
    simp only [Finset.range_zero, Finset.sum_empty] at hn ⊢
    subst hn
    simp
  | succ K ih =>
    intro n f hf hn
    let m : ℕ := ∑ j ∈ Finset.range K, f (j + 1) * 3 ^ j
    have hf' : ∀ j < K, f (j + 1) < 3 := fun j hj ↦ hf (j + 1) (Nat.succ_lt_succ hj)
    have ihm := ih m (fun j ↦ f (j + 1)) hf' rfl
    have hn_eq : n = 3 * m + f 0 := by
      rw [hn, Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have hmul : ∑ j ∈ Finset.range K, f (j + 1) * 3 ^ (j + 1) = 3 * m := by
        simp only [m, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring
      omega
    have hf0 : f 0 < 3 := hf 0 (Nat.succ_pos K)
    rw [hn_eq, aSeq_rec hf0, bSeq_rec hf0, ihm.1, ihm.2]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ', show (if 0 % 2 = 1 then f 0 else 0) = 0 by simp, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmod : (j + 1) % 2 = 1 ↔ j % 2 = 0 := by omega
      simp [hmod]
    · rw [Finset.sum_range_succ', ← pow_add]
      simp only [Nat.zero_mod, ↓reduceIte]
      rw [Nat.add_comm _ (f 0)]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmod : (j + 1) % 2 = 0 ↔ j % 2 = 1 := by omega
      simp [hmod]

/-- Alternating-sum formula for `aSeq` directly from any finite base-$3$ digit expansion
$n = \sum_{j < K} f_j 3^j$ with $f_j < 3$. -/
theorem aSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow {K n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < K, f j < 3) (hn : n = ∑ j ∈ Finset.range K, f j * 3 ^ j) :
    aSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range K, if j % 2 = 1 then f j else 0) :=
  (seq_eq_neg_one_pow_sum_aux K n f hf hn).1

/-- Alternating-sum formula for `bSeq` directly from any finite base-$3$ digit expansion
$n = \sum_{j < K} f_j 3^j$ with $f_j < 3$. -/
theorem bSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow {K n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < K, f j < 3) (hn : n = ∑ j ∈ Finset.range K, f j * 3 ^ j) :
    bSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range K, if j % 2 = 0 then f j else 0) :=
  (seq_eq_neg_one_pow_sum_aux K n f hf hn).2

private lemma sum_if_mod_two_eq_one (K : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range K, if j % 2 = 1 then f j else 0) =
      ∑ k ∈ Finset.range (K / 2), f (2 * k + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · have hdiv : (K + 1) / 2 = K / 2 := by omega
      simp [h, hdiv]
    · have hdiv : (K + 1) / 2 = K / 2 + 1 := by omega
      have hidx : 2 * (K / 2) + 1 = K := by omega
      rw [hdiv, Finset.sum_range_succ, hidx]
      simp [h]

private lemma sum_if_mod_two_eq_zero (K : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range K, if j % 2 = 0 then f j else 0) =
      ∑ k ∈ Finset.range ((K + 1) / 2), f (2 * k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · have hdiv : (K + 1 + 1) / 2 = (K + 1) / 2 + 1 := by omega
      have hidx : 2 * ((K + 1) / 2) = K := by omega
      rw [hdiv, Finset.sum_range_succ, hidx]
      simp [h]
    · have hdiv : (K + 1 + 1) / 2 = (K + 1) / 2 := by omega
      simp [h, hdiv]

/-- Odd-index alternating sum $a_n = (-1)^{\sum_{2k+1 < K} f_{2k+1}}$ for any base-$3$
expansion $n = \sum_{j < K} f_j 3^j$. -/
theorem aSeq_eq_neg_one_pow_sum_odd_of_eq_sum_mul_pow {K n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < K, f j < 3) (hn : n = ∑ j ∈ Finset.range K, f j * 3 ^ j) :
    aSeq n = (-1 : ℤ) ^ (∑ k ∈ Finset.range (K / 2), f (2 * k + 1)) := by
  rw [aSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow hf hn, sum_if_mod_two_eq_one]

/-- Even-index alternating sum $b_n = (-1)^{\sum_{2k < K} f_{2k}}$ for any base-$3$
expansion $n = \sum_{j < K} f_j 3^j$. -/
theorem bSeq_eq_neg_one_pow_sum_even_of_eq_sum_mul_pow {K n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < K, f j < 3) (hn : n = ∑ j ∈ Finset.range K, f j * 3 ^ j) :
    bSeq n = (-1 : ℤ) ^ (∑ k ∈ Finset.range ((K + 1) / 2), f (2 * k)) := by
  rw [bSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow hf hn, sum_if_mod_two_eq_zero]

private lemma ofDigits_eq_sum_getD (L : List ℕ) :
    Nat.ofDigits 3 L = ∑ j ∈ Finset.range L.length, L.getD j 0 * 3 ^ j := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring

private lemma sum_digits_getD_mul_pow (n : ℕ) :
    ∑ j ∈ Finset.range (Nat.digits 3 n).length,
      (Nat.digits 3 n).getD j 0 * 3 ^ j = n := by
  rw [← ofDigits_eq_sum_getD, Nat.ofDigits_digits]

/-- Alternating-sum formula for `aSeq` over `Nat.digits 3 n` indexed via `List.getD`. -/
theorem aSeq_eq_neg_one_pow_sum_digits_getD (n : ℕ) :
    aSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range (Nat.digits 3 n).length,
      if j % 2 = 1 then (Nat.digits 3 n).getD j 0 else 0) := by
  refine aSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow ?_ (sum_digits_getD_mul_pow n).symm
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem hj)

/-- Alternating-sum formula for `bSeq` over `Nat.digits 3 n` indexed via `List.getD`. -/
theorem bSeq_eq_neg_one_pow_sum_digits_getD (n : ℕ) :
    bSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range (Nat.digits 3 n).length,
      if j % 2 = 0 then (Nat.digits 3 n).getD j 0 else 0) := by
  refine bSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow ?_ (sum_digits_getD_mul_pow n).symm
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem hj)

private lemma sum_div_pow_mod_mul_pow (K : ℕ) :
    ∀ n : ℕ, n < 3 ^ K → ∑ j ∈ Finset.range K, (n / 3 ^ j % 3) * 3 ^ j = n := by
  induction K with
  | zero =>
    intro n hn
    simp only [pow_zero] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | succ K ih =>
    intro n hn
    have hdiv : n / 3 < 3 ^ K := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    have ih' := ih (n / 3) hdiv
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.div_one]
    have hsum : ∑ j ∈ Finset.range K, (n / 3 ^ (j + 1) % 3) * 3 ^ (j + 1) =
        3 * ∑ j ∈ Finset.range K, ((n / 3) / 3 ^ j % 3) * 3 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm 3 (3 ^ j)]
      ring
    rw [hsum, ih']
    omega

/-- Alternating-sum formula for `aSeq` in terms of base-$3$ digits $n / 3^j \bmod 3$ up to
any bound $K$ with $n < 3^K$. -/
theorem aSeq_eq_neg_one_pow_sum_div_pow_mod {K n : ℕ} (hn : n < 3 ^ K) :
    aSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range K, if j % 2 = 1 then n / 3 ^ j % 3 else 0) :=
  aSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow
    (fun j _ ↦ Nat.mod_lt _ (by decide)) (sum_div_pow_mod_mul_pow K n hn).symm

/-- Alternating-sum formula for `bSeq` in terms of base-$3$ digits $n / 3^j \bmod 3$ up to
any bound $K$ with $n < 3^K$. -/
theorem bSeq_eq_neg_one_pow_sum_div_pow_mod {K n : ℕ} (hn : n < 3 ^ K) :
    bSeq n = (-1 : ℤ) ^ (∑ j ∈ Finset.range K, if j % 2 = 0 then n / 3 ^ j % 3 else 0) :=
  bSeq_eq_neg_one_pow_sum_of_eq_sum_mul_pow
    (fun j _ ↦ Nat.mod_lt _ (by decide)) (sum_div_pow_mod_mul_pow K n hn).symm

/-! ### Partial Sums and Auxiliary Walk Points -/

/-- Partial sum $X_n = \sum_{j < n} a_j$. -/
def XSeq (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, aSeq j

/-- Partial sum $Y_n = \sum_{j < n} b_j$. -/
def YSeq (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, bSeq j

theorem XSeq_def (n : ℕ) : XSeq n = ∑ j ∈ Finset.range n, aSeq j := rfl

theorem YSeq_def (n : ℕ) : YSeq n = ∑ j ∈ Finset.range n, bSeq j := rfl

@[simp, grind =]
theorem XSeq_zero : XSeq 0 = 0 := by simp [XSeq_def]

@[simp, grind =]
theorem YSeq_zero : YSeq 0 = 0 := by simp [YSeq_def]

@[simp]
theorem XSeq_succ (n : ℕ) : XSeq (n + 1) = XSeq n + aSeq n := by
  simp [XSeq_def, Finset.sum_range_succ]

@[simp]
theorem YSeq_succ (n : ℕ) : YSeq (n + 1) = YSeq n + bSeq n := by
  simp [YSeq_def, Finset.sum_range_succ]

private lemma XSeq_three_mul (n : ℕ) : XSeq (3 * n) = 3 * YSeq n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha0 : aSeq (3 * n) = bSeq n := by
      simpa using aSeq_rec (n := n) (r := 0) (by decide)
    have ha1 : aSeq (3 * n + 1) = bSeq n := aSeq_rec (n := n) (r := 1) (by decide)
    have ha2 : aSeq (3 * n + 2) = bSeq n := aSeq_rec (n := n) (r := 2) (by decide)
    rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, XSeq_succ,
      show 3 * n + 2 = (3 * n + 1) + 1 by omega, XSeq_succ, XSeq_succ, ih,
      ha0, ha1, ha2, YSeq_succ]
    ring

private lemma YSeq_three_mul (n : ℕ) : YSeq (3 * n) = XSeq n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb0 : bSeq (3 * n) = aSeq n := by
      simpa using bSeq_rec (n := n) (r := 0) (by decide)
    have hb1 : bSeq (3 * n + 1) = -aSeq n := by
      simpa using bSeq_rec (n := n) (r := 1) (by decide)
    have hb2 : bSeq (3 * n + 2) = aSeq n := by
      simpa using bSeq_rec (n := n) (r := 2) (by decide)
    rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, YSeq_succ,
      show 3 * n + 2 = (3 * n + 1) + 1 by omega, YSeq_succ, YSeq_succ, ih,
      hb0, hb1, hb2, XSeq_succ]
    ring

/-- Partial-sum shift identity $X_{3n + r} = 3 Y_n + r b_n$ for $r < 3$. -/
theorem XSeq_rec {n r : ℕ} (hr : r < 3) :
    XSeq (3 * n + r) = 3 * YSeq n + (r : ℤ) * bSeq n := by
  have ha0 : aSeq (3 * n) = bSeq n := by
    simpa using aSeq_rec (n := n) (r := 0) (by decide)
  have ha1 : aSeq (3 * n + 1) = bSeq n := aSeq_rec (n := n) (r := 1) (by decide)
  interval_cases r
  · simp [XSeq_three_mul]
  · rw [XSeq_succ, XSeq_three_mul, ha0]
    ring
  · rw [show 3 * n + 2 = (3 * n + 1) + 1 by omega, XSeq_succ, XSeq_succ, XSeq_three_mul,
      ha0, ha1]
    ring

/-- Partial-sum shift identity $Y_{3n + r} = X_n + \varepsilon_r a_n$ for $r < 3$, where
$(\varepsilon_0, \varepsilon_1, \varepsilon_2) = (0, 1, 0)$. -/
theorem YSeq_rec {n r : ℕ} (hr : r < 3) :
    YSeq (3 * n + r) = XSeq n + (if r = 1 then 1 else 0) * aSeq n := by
  have hb0 : bSeq (3 * n) = aSeq n := by
    simpa using bSeq_rec (n := n) (r := 0) (by decide)
  have hb1 : bSeq (3 * n + 1) = -aSeq n := by
    simpa using bSeq_rec (n := n) (r := 1) (by decide)
  interval_cases r
  · simp [YSeq_three_mul]
  · rw [YSeq_succ, YSeq_three_mul, hb0]
    simp
  · rw [show 3 * n + 2 = (3 * n + 1) + 1 by omega, YSeq_succ, YSeq_succ, YSeq_three_mul,
      hb0, hb1]
    simp

/-- Integer coordinates of the auxiliary ternary walk point
$R_n = (X_n, Y_n, n) \in \mathbb{Z}^3$. -/
def ternaryAuxPointInt (n : ℕ) : Fin 3 → ℤ :=
  ![XSeq n, YSeq n, (n : ℤ)]

/-- Real coordinates of the auxiliary ternary walk point
$R_n = (X_n, Y_n, n) \in \mathbb{R}^3$. -/
noncomputable def ternaryAuxPoint (n : ℕ) : Fin 3 → ℝ :=
  ![(XSeq n : ℝ), (YSeq n : ℝ), (n : ℝ)]

theorem ternaryAuxPointInt_def (n : ℕ) :
    ternaryAuxPointInt n = ![XSeq n, YSeq n, (n : ℤ)] :=
  rfl

theorem ternaryAuxPoint_def (n : ℕ) :
    ternaryAuxPoint n = ![(XSeq n : ℝ), (YSeq n : ℝ), (n : ℝ)] :=
  rfl

@[simp]
theorem ternaryAuxPointInt_zero (n : ℕ) : ternaryAuxPointInt n 0 = XSeq n := rfl

@[simp]
theorem ternaryAuxPointInt_one (n : ℕ) : ternaryAuxPointInt n 1 = YSeq n := rfl

@[simp]
theorem ternaryAuxPointInt_two (n : ℕ) : ternaryAuxPointInt n 2 = (n : ℤ) := rfl

@[simp]
theorem ternaryAuxPoint_zero (n : ℕ) : ternaryAuxPoint n 0 = (XSeq n : ℝ) := rfl

@[simp]
theorem ternaryAuxPoint_one (n : ℕ) : ternaryAuxPoint n 1 = (YSeq n : ℝ) := rfl

@[simp]
theorem ternaryAuxPoint_two (n : ℕ) : ternaryAuxPoint n 2 = (n : ℝ) := rfl

theorem ternaryAuxPoint_eq_intCast (n : ℕ) (i : Fin 3) :
    ternaryAuxPoint n i = (ternaryAuxPointInt n i : ℝ) := by
  fin_cases i <;> simp

/-- `ternaryAuxPointInt` is injective since its third coordinate is `n`. -/
theorem ternaryAuxPointInt_injective : Function.Injective ternaryAuxPointInt := by
  intro m n h
  have h2 := congrFun h 2
  simp only [ternaryAuxPointInt_two, Int.natCast_inj] at h2
  exact h2

/-- `ternaryAuxPoint` is injective since its third coordinate is `n`. -/
theorem ternaryAuxPoint_injective : Function.Injective ternaryAuxPoint := by
  intro m n h
  have h2 := congrFun h 2
  simp only [ternaryAuxPoint_two, Nat.cast_inj] at h2
  exact h2

/-! ### Ternary Chord Norm and $3$-Adic Valuation -/

private lemma ternaryChordNorm_aux :
    ∀ d m n : ℕ, n - m = d → m < n → aSeq m = aSeq n → bSeq m = bSeq n →
      (XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2 ≠ 0 ∧
      padicValInt 3 ((XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2) =
        padicValNat 3 (n - m) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro m n hd hmn ha hb
    have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let u := m / 3
    let r := m % 3
    let v := n / 3
    let s := n % 3
    have hr : r < 3 := Nat.mod_lt m (by decide)
    have hs : s < 3 := Nat.mod_lt n (by decide)
    have hm : m = 3 * u + r := (Nat.div_add_mod m 3).symm
    have hn : n = 3 * v + s := (Nat.div_add_mod n 3).symm
    have ha' : bSeq u = bSeq v := by
      rw [hm, aSeq_rec hr] at ha
      rw [hn, aSeq_rec hs] at ha
      exact ha
    by_cases hrs : r = s
    · have huv : u < v := by omega
      have hdiff_lt : v - u < d := by omega
      have hbuv : bSeq u = bSeq v := ha'
      have hauv : aSeq u = aSeq v := by
        rw [hm, bSeq_rec hr, hn, bSeq_rec hs, ← hrs] at hb
        have hmul := congrArg ((-1 : ℤ) ^ r * ·) hb
        have hsq : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r = 1 := by
          rw [← sq, ← pow_mul, mul_comm, pow_mul]
          norm_num
        calc
          aSeq u = 1 * aSeq u := (one_mul _).symm
          _ = ((-1 : ℤ) ^ r * (-1 : ℤ) ^ r) * aSeq u := by rw [hsq]
          _ = (-1 : ℤ) ^ r * ((-1 : ℤ) ^ r * aSeq u) := by rw [mul_assoc]
          _ = (-1 : ℤ) ^ r * ((-1 : ℤ) ^ r * aSeq v) := hmul
          _ = ((-1 : ℤ) ^ r * (-1 : ℤ) ^ r) * aSeq v := by rw [mul_assoc]
          _ = 1 * aSeq v := by rw [hsq]
          _ = aSeq v := one_mul _
      obtain ⟨hne_uv, hval_uv⟩ := ih (v - u) hdiff_lt u v rfl huv hauv hbuv
      have hX : XSeq n - XSeq m = 3 * (YSeq v - YSeq u) := by
        rw [hn, XSeq_rec hs, hm, XSeq_rec hr, ← hrs, hbuv]
        ring
      have hY : YSeq n - YSeq m = XSeq v - XSeq u := by
        rw [hn, YSeq_rec hs, hm, YSeq_rec hr, ← hrs, hauv]
        ring
      have hD : (XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2 =
          (-3 : ℤ) * ((XSeq v - XSeq u) ^ 2 - 3 * (YSeq v - YSeq u) ^ 2) := by
        rw [hX, hY]
        ring
      have hD_ne : (XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2 ≠ 0 := by
        rw [hD]
        exact mul_ne_zero (by decide) hne_uv
      refine ⟨hD_ne, ?_⟩
      rw [hD, padicValInt.mul (by decide) hne_uv, hval_uv]
      have hneg3 : padicValInt 3 (-3 : ℤ) = 1 := by
        rw [padicValInt]
        have : ((-3 : ℤ).natAbs) = 3 := by decide
        rw [this, Nat.Prime.multiplicity_self]
      have hnm_eq : n - m = 3 * (v - u) := by omega
      have hvu_ne : v - u ≠ 0 := by omega
      rw [hneg3, hnm_eq, Nat.padicValNat_def, Nat.padicValNat_def,
        multiplicity_base_mul (by decide : 1 < 3) hvu_ne, add_comm]
    · have hXmod : (XSeq n - XSeq m) % 3 = (((s : ℤ) - (r : ℤ)) * bSeq v) % 3 := by
        rw [hn, XSeq_rec hs, hm, XSeq_rec hr, ha']
        have hrew : 3 * YSeq v + (s : ℤ) * bSeq v - (3 * YSeq u + (r : ℤ) * bSeq v) =
            ((s : ℤ) - r) * bSeq v + 3 * (YSeq v - YSeq u) := by ring
        rw [hrew, Int.add_mul_emod_self_left]
      have hDmod : ((XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2) % 3 = 1 := by
        have hsub : ((XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2) % 3 =
            ((XSeq n - XSeq m) ^ 2) % 3 := by
          rw [sub_eq_add_neg, show -(3 * (YSeq n - YSeq m) ^ 2) =
            3 * (-(YSeq n - YSeq m) ^ 2) by ring, Int.add_mul_emod_self_left]
        rw [hsub, sq, Int.mul_emod, hXmod, ← Int.mul_emod, ← sq]
        have hbv : bSeq v = 1 ∨ bSeq v = -1 := bSeq_eq_one_or_neg_one v
        rcases hbv with hbv | hbv <;> interval_cases r <;> interval_cases s <;>
          simp_all
      have hndvd : ¬ (3 : ℤ) ∣ ((XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2) := by
        rw [Int.dvd_iff_emod_eq_zero, hDmod]
        decide
      have hne : (XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2 ≠ 0 := by
        intro h0
        apply hndvd
        rw [h0]
        exact dvd_zero 3
      have hndvd_nat : ¬ 3 ∣ (n - m) := by omega
      refine ⟨hne, ?_⟩
      rw [padicValInt.eq_zero_of_not_dvd hndvd, Nat.padicValNat_def,
        multiplicity_eq_zero_of_not_dvd hndvd_nat]

/-- For $m < n$ with $(a_m, b_m) = (a_n, b_n)$, the chord norm
$(X_n - X_m)^2 - 3 (Y_n - Y_m)^2$ is nonzero. -/
theorem ternaryChordNorm_ne_zero {m n : ℕ} (hmn : m < n) (ha : aSeq m = aSeq n)
    (hb : bSeq m = bSeq n) :
    (XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2 ≠ 0 :=
  (ternaryChordNorm_aux (n - m) m n rfl hmn ha hb).1

/-- For $m < n$ with $(a_m, b_m) = (a_n, b_n)$,
$\nu_3((X_n - X_m)^2 - 3 (Y_n - Y_m)^2) = \nu_3(n - m)$. -/
theorem padicValInt_ternaryChordNorm {m n : ℕ} (hmn : m < n) (ha : aSeq m = aSeq n)
    (hb : bSeq m = bSeq n) :
    padicValInt 3 ((XSeq n - XSeq m) ^ 2 - 3 * (YSeq n - YSeq m) ^ 2) = padicValNat 3 (n - m) :=
  (ternaryChordNorm_aux (n - m) m n rfl hmn ha hb).2

/-! ### Core Set and Non-Collinearity -/

/-- The core set $E = \{n \ge 0 \mid (a_n, b_n) = (1, 1)\}$. -/
def coreSet : Set ℕ := {n : ℕ | aSeq n = 1 ∧ bSeq n = 1}

theorem coreSet_def : coreSet = {n : ℕ | aSeq n = 1 ∧ bSeq n = 1} := rfl

@[simp, grind =]
theorem mem_coreSet_iff {n : ℕ} : n ∈ coreSet ↔ aSeq n = 1 ∧ bSeq n = 1 :=
  Iff.rfl

/-- The element `0` belongs to `coreSet`. -/
theorem zero_mem_coreSet : 0 ∈ coreSet := by
  simp

private lemma rational_slopes_of_collinear {g : Fin 4 ↪o ℕ}
    (hcol : Collinear ℝ (Set.range (fun i ↦ ternaryAuxPoint (g i)))) :
    ∃ α β : ℚ, ∀ i j : Fin 4,
      ((XSeq (g j) - XSeq (g i) : ℤ) : ℚ) = ((g j : ℤ) - (g i : ℤ) : ℚ) * α ∧
      ((YSeq (g j) - YSeq (g i) : ℤ) : ℚ) = ((g j : ℤ) - (g i : ℤ) : ℚ) * β := by
  rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 4))] at hcol
  obtain ⟨v, hv⟩ := hcol
  choose r hr using fun i : Fin 4 ↦ hv (ternaryAuxPoint (g i)) (Set.mem_range_self i)
  have hg01 : g 0 < g 1 := g.strictMono (by decide)
  have hcoord1 := congrFun (hr 1) 2
  simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ternaryAuxPoint_two] at hcoord1
  have hv2_ne : v 2 ≠ 0 := by
    intro hv2
    rw [hv2, mul_zero, zero_add] at hcoord1
    have hnat : g 1 = g 0 := Nat.cast_injective hcoord1
    omega
  let d10 : ℤ := (g 1 : ℤ) - (g 0 : ℤ)
  let α : ℚ := ((XSeq (g 1) - XSeq (g 0) : ℤ) : ℚ) / (d10 : ℚ)
  let β : ℚ := ((YSeq (g 1) - YSeq (g 0) : ℤ) : ℚ) / (d10 : ℚ)
  have hd10_r : (r 1 * v 2 : ℝ) = (d10 : ℝ) := by
    dsimp only [d10]
    push_cast
    linarith
  have hr1_ne : r 1 ≠ 0 := by
    intro h0r
    rw [h0r, zero_mul] at hd10_r
    have hdz : d10 = 0 := Int.cast_eq_zero.mp hd10_r.symm
    dsimp only [d10] at hdz
    omega
  have hv0_eq : v 0 / v 2 = (α : ℝ) := by
    have h0 := congrFun (hr 1) 0
    simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ternaryAuxPoint_zero] at h0
    have hnum_r : (r 1 * v 0 : ℝ) = ((XSeq (g 1) - XSeq (g 0) : ℤ) : ℝ) := by
      push_cast
      linarith
    calc
      v 0 / v 2 = (r 1 * v 0) / (r 1 * v 2) := by
        rw [mul_div_mul_left _ _ hr1_ne]
      _ = ((XSeq (g 1) - XSeq (g 0) : ℤ) : ℝ) / (d10 : ℝ) := by rw [hnum_r, hd10_r]
      _ = (α : ℝ) := by dsimp only [α]; push_cast; rfl
  have hv1_eq : v 1 / v 2 = (β : ℝ) := by
    have h1 := congrFun (hr 1) 1
    simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ternaryAuxPoint_one] at h1
    have hnum_r : (r 1 * v 1 : ℝ) = ((YSeq (g 1) - YSeq (g 0) : ℤ) : ℝ) := by
      push_cast
      linarith
    calc
      v 1 / v 2 = (r 1 * v 1) / (r 1 * v 2) := by
        rw [mul_div_mul_left _ _ hr1_ne]
      _ = ((YSeq (g 1) - YSeq (g 0) : ℤ) : ℝ) / (d10 : ℝ) := by rw [hnum_r, hd10_r]
      _ = (β : ℝ) := by dsimp only [β]; push_cast; rfl
  refine ⟨α, β, fun i j ↦ ?_⟩
  have hfrom0 : ∀ k : Fin 4,
      ((XSeq (g k) - XSeq (g 0) : ℤ) : ℝ) = ((g k : ℤ) - (g 0 : ℤ) : ℝ) * (α : ℝ) ∧
      ((YSeq (g k) - YSeq (g 0) : ℤ) : ℝ) = ((g k : ℤ) - (g 0 : ℤ) : ℝ) * (β : ℝ) := by
    intro k
    have h0k := congrFun (hr k) 0
    have h1k := congrFun (hr k) 1
    have h2k := congrFun (hr k) 2
    simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ternaryAuxPoint_zero, ternaryAuxPoint_one, ternaryAuxPoint_two] at h0k h1k h2k
    have hrk_v2 : r k * v 2 = ((g k : ℤ) - (g 0 : ℤ) : ℝ) := by
      push_cast
      linarith
    refine ⟨?_, ?_⟩
    · calc
        ((XSeq (g k) - XSeq (g 0) : ℤ) : ℝ) = r k * v 0 := by push_cast; linarith
        _ = (r k * v 2) * (v 0 / v 2) := by field_simp [hv2_ne]
        _ = ((g k : ℤ) - (g 0 : ℤ) : ℝ) * (α : ℝ) := by rw [hrk_v2, hv0_eq]
    · calc
        ((YSeq (g k) - YSeq (g 0) : ℤ) : ℝ) = r k * v 1 := by push_cast; linarith
        _ = (r k * v 2) * (v 1 / v 2) := by field_simp [hv2_ne]
        _ = ((g k : ℤ) - (g 0 : ℤ) : ℝ) * (β : ℝ) := by rw [hrk_v2, hv1_eq]
  have hi := hfrom0 i
  have hj := hfrom0 j
  have hXr : ((XSeq (g j) - XSeq (g i) : ℤ) : ℝ) =
      (((g j : ℤ) - (g i : ℤ) : ℤ) : ℝ) * (α : ℝ) := by
    push_cast at hi hj ⊢
    linarith [hi.1, hj.1]
  have hYr : ((YSeq (g j) - YSeq (g i) : ℤ) : ℝ) =
      (((g j : ℤ) - (g i : ℤ) : ℤ) : ℝ) * (β : ℝ) := by
    push_cast at hi hj ⊢
    linarith [hi.2, hj.2]
  exact ⟨Rat.cast_injective (by exact_mod_cast hXr),
    Rat.cast_injective (by exact_mod_cast hYr)⟩

/-- No four distinct auxiliary points $R_n$ with $n \in E$ are collinear in $\mathbb{R}^3$. -/
theorem coreSet_no_four_collinear {f : Fin 4 → ℕ} (hf : Function.Injective f)
    (hmem : ∀ i, f i ∈ coreSet) :
    ¬ Collinear ℝ (Set.range (fun i ↦ ternaryAuxPoint (f i))) := by
  intro hcol
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let g : Fin 4 ↪o ℕ := S.orderEmbOfFin hScard
  have hg_mem : ∀ i : Fin 4, g i ∈ coreSet := by
    intro i
    have hi : g i ∈ S := Finset.orderEmbOfFin_mem S hScard i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact hj ▸ hmem j
  have hrange : Set.range (fun i ↦ ternaryAuxPoint (g i)) =
      Set.range (fun i ↦ ternaryAuxPoint (f i)) := by
    ext p
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : g i ∈ S := Finset.orderEmbOfFin_mem S hScard i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨j, rfl⟩
      have hj : f j ∈ (S : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ j))
      rw [← Finset.range_orderEmbOfFin S hScard] at hj
      obtain ⟨i, hi⟩ := Set.mem_range.mp hj
      exact ⟨i, by dsimp only [g]; rw [hi]⟩
  rw [← hrange] at hcol
  obtain ⟨α, β, hchord_rat⟩ := rational_slopes_of_collinear hcol
  let c : ℚ := α ^ 2 - 3 * β ^ 2
  have hval_const : ∀ i j : Fin 4, i < j →
      (padicValNat 3 (g j - g i) : ℤ) = -padicValRat 3 c := by
    intro i j hij
    have hgij : g i < g j := g.strictMono hij
    have ha_eq : aSeq (g i) = aSeq (g j) :=
      ((mem_coreSet_iff.mp (hg_mem i)).1).trans ((mem_coreSet_iff.mp (hg_mem j)).1).symm
    have hb_eq : bSeq (g i) = bSeq (g j) :=
      ((mem_coreSet_iff.mp (hg_mem i)).2).trans ((mem_coreSet_iff.mp (hg_mem j)).2).symm
    have hne_int := ternaryChordNorm_ne_zero hgij ha_eq hb_eq
    have hval_int := padicValInt_ternaryChordNorm hgij ha_eq hb_eq
    have hc_eq : (((XSeq (g j) - XSeq (g i)) ^ 2 - 3 * (YSeq (g j) - YSeq (g i)) ^ 2 : ℤ) : ℚ) =
        ((g j - g i : ℕ) : ℚ) ^ 2 * c := by
      have hch := hchord_rat i j
      have hg_diff : ((g j : ℤ) - (g i : ℤ) : ℚ) = ((g j - g i : ℕ) : ℚ) := by
        exact_mod_cast (Int.ofNat_sub hgij.le).symm
      have hX_q : ((XSeq (g j) : ℚ) - XSeq (g i)) = ((g j - g i : ℕ) : ℚ) * α := by
        have h := hch.1
        push_cast at h
        rw [h, ← hg_diff]
        push_cast
        rfl
      have hY_q : ((YSeq (g j) : ℚ) - YSeq (g i)) = ((g j - g i : ℕ) : ℚ) * β := by
        have h := hch.2
        push_cast at h
        rw [h, ← hg_diff]
        push_cast
        rfl
      push_cast
      rw [hX_q, hY_q]
      dsimp only [c]
      ring
    have hdiff_ne : ((g j - g i : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hgij).ne'
    have hnorm_rat_ne :
        (((XSeq (g j) - XSeq (g i)) ^ 2 - 3 * (YSeq (g j) - YSeq (g i)) ^ 2 : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast hne_int
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero] at hc_eq
      exact hnorm_rat_ne hc_eq
    have hvr := congrArg (padicValRat 3) hc_eq
    rw [padicValRat.of_int, hval_int, padicValRat.mul (pow_ne_zero 2 hdiff_ne) hc_ne,
      padicValRat.pow, padicValRat.of_nat, ← Nat.padicValNat_def] at hvr
    omega
  have he_nonneg : 0 ≤ -padicValRat 3 c := by
    rw [← hval_const 0 1 (by decide)]
    exact Int.natCast_nonneg _
  let e : ℕ := (-padicValRat 3 c).toNat
  have he_eq : ∀ i j : Fin 4, i < j → padicValNat 3 (g j - g i) = e := by
    intro i j hij
    have h1 := hval_const i j hij
    omega
  have hdvd0 : ∀ i : Fin 4, 3 ^ e ∣ g i - g 0 := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · have hi_pos : (0 : Fin 4) < i := Fin.pos_iff_ne_zero.mpr hi0
      rw [← he_eq 0 i hi_pos, Nat.padicValNat_def]
      exact pow_multiplicity_dvd 3 (g i - g 0)
  choose q hq using hdvd0
  have hmod_ne : ∀ i j : Fin 4, i < j → q i % 3 ≠ q j % 3 := by
    intro i j hij hmod
    have hg0i : g 0 ≤ g i := g.monotone (Fin.zero_le i)
    have hg0j : g 0 ≤ g j := g.monotone (Fin.zero_le j)
    have hgij : g i < g j := g.strictMono hij
    have hqij : q i ≤ q j := by
      have hmul : 3 ^ e * q i ≤ 3 ^ e * q j := by
        rw [← hq i, ← hq j]
        omega
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) e)
    have h3q : 3 ∣ q j - q i := by omega
    have hdiv_pow : 3 ^ (e + 1) ∣ g j - g i := by
      have hdiff : g j - g i = 3 ^ e * (q j - q i) := by
        have hi_eq := hq i
        have hj_eq := hq j
        rw [Nat.mul_sub_left_distrib, ← hi_eq, ← hj_eq]
        omega
      rw [hdiff, pow_succ]
      exact mul_dvd_mul_left (3 ^ e) h3q
    have hnot_dvd : ¬ 3 ^ (e + 1) ∣ g j - g i := by
      rw [← he_eq i j hij, Nat.padicValNat_def]
      exact pow_succ_multiplicity_not_dvd (Nat.sub_pos_of_lt hgij).ne'
    exact hnot_dvd hdiv_pow
  have h01 := hmod_ne 0 1 (by decide)
  have h02 := hmod_ne 0 2 (by decide)
  have h03 := hmod_ne 0 3 (by decide)
  have h12 := hmod_ne 1 2 (by decide)
  have h13 := hmod_ne 1 3 (by decide)
  have h23 := hmod_ne 2 3 (by decide)
  have hm0 : q 0 % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm1 : q 1 % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm2 : q 2 % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm3 : q 3 % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- Any four-element subset of `ternaryAuxPoint '' coreSet` is non-collinear in $\mathbb{R}^3$. -/
theorem coreSet_no_four_collinear_finset {S : Finset (Fin 3 → ℝ)} (hcard : S.card = 4)
    (hsub : (S : Set (Fin 3 → ℝ)) ⊆ ternaryAuxPoint '' coreSet) :
    ¬ Collinear ℝ (S : Set (Fin 3 → ℝ)) := by
  let e : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
  have hmem : ∀ i : Fin 4, ∃ n ∈ coreSet, ternaryAuxPoint n = (e i).1 := by
    intro i
    exact hsub (e i).2
  choose f hf_mem hf_eq using hmem
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hp : (e i).1 = (e j).1 := by rw [← hf_eq i, ← hf_eq j, hij]
    exact e.injective (Subtype.ext hp)
  have hrange : Set.range (fun i ↦ ternaryAuxPoint (f i)) = (S : Set (Fin 3 → ℝ)) := by
    ext p
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hf_eq i]
      exact (e i).2
    · intro hp
      refine ⟨e.symm ⟨p, hp⟩, ?_⟩
      rw [hf_eq]
      simp
  rw [← hrange]
  exact coreSet_no_four_collinear hf_inj hf_mem

/-! ### Enumeration of the Core Set -/

private lemma aSeq_bSeq_small :
    (aSeq 0 = 1 ∧ bSeq 0 = 1) ∧
    (aSeq 1 = 1 ∧ bSeq 1 = -1) ∧
    (aSeq 2 = 1 ∧ bSeq 2 = 1) ∧
    (aSeq 3 = -1 ∧ bSeq 3 = 1) ∧
    (aSeq 4 = -1 ∧ bSeq 4 = -1) ∧
    (aSeq 5 = -1 ∧ bSeq 5 = 1) ∧
    (aSeq 6 = 1 ∧ bSeq 6 = 1) ∧
    (aSeq 7 = 1 ∧ bSeq 7 = -1) ∧
    (aSeq 8 = 1 ∧ bSeq 8 = 1) := by
  decide

private lemma mem_coreSet_nine_mul_add {q r : ℕ} (hr : r < 9)
    (ha : aSeq q = aSeq r) (hb : bSeq q = bSeq r) : 9 * q + r ∈ coreSet := by
  rw [mem_coreSet_iff, aSeq_base9 hr, bSeq_base9 hr, ← ha, ← hb]
  exact ⟨by simpa [sq] using aSeq_sq_eq_one q, by simpa [sq] using bSeq_sq_eq_one q⟩

/-- For every $n \in \mathbb{N}$, there exists $k \in E$ with $n < k \le n + 8$. -/
theorem exists_mem_coreSet_lt_le_add_eight (n : ℕ) :
    ∃ k, n < k ∧ k ≤ n + 8 ∧ k ∈ coreSet := by
  let q := n / 9
  let r := n % 9
  have hn : n = 9 * q + r := (Nat.div_add_mod n 9).symm
  have hr : r < 9 := Nat.mod_lt n (by decide)
  have hsm := aSeq_bSeq_small
  have hpar : aSeq (q + 1) * bSeq (q + 1) = -(aSeq q * bSeq q) := by
    rw [aSeq_mul_bSeq, aSeq_mul_bSeq, pow_succ]
    ring
  rcases aSeq_eq_one_or_neg_one q with haq | haq <;>
    rcases bSeq_eq_one_or_neg_one q with hbq | hbq <;>
    rcases aSeq_eq_one_or_neg_one (q + 1) with haq1 | haq1 <;>
    rcases bSeq_eq_one_or_neg_one (q + 1) with hbq1 | hbq1
  all_goals
    try (exfalso; rw [haq, hbq, haq1, hbq1] at hpar; norm_num at hpar; done)
  · by_cases hr2 : r < 2
    · exact ⟨9 * q + 2, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.1.1.symm)
          (hbq.trans hsm.2.2.1.2.symm)⟩
    · by_cases hr6 : r < 6
      · exact ⟨9 * q + 6, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.2.1.1.symm)
            (hbq.trans hsm.2.2.2.2.2.2.1.2.symm)⟩
      · by_cases hr8 : r < 8
        · exact ⟨9 * q + 8, by omega, by omega,
            mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.2.2.2.1.symm)
              (hbq.trans hsm.2.2.2.2.2.2.2.2.2.symm)⟩
        · exact ⟨9 * (q + 1) + 1, by omega, by omega,
            mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.2.1.1.symm)
              (hbq1.trans hsm.2.1.2.symm)⟩
  · by_cases hr2 : r < 2
    · exact ⟨9 * q + 2, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.1.1.symm)
          (hbq.trans hsm.2.2.1.2.symm)⟩
    · by_cases hr6 : r < 6
      · exact ⟨9 * q + 6, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.2.1.1.symm)
            (hbq.trans hsm.2.2.2.2.2.2.1.2.symm)⟩
      · by_cases hr8 : r < 8
        · exact ⟨9 * q + 8, by omega, by omega,
            mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.2.2.2.1.symm)
              (hbq.trans hsm.2.2.2.2.2.2.2.2.2.symm)⟩
        · exact ⟨9 * (q + 1) + 3, by omega, by omega,
            mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.2.2.2.1.1.symm)
              (hbq1.trans hsm.2.2.2.1.2.symm)⟩
  · by_cases hr1 : r < 1
    · exact ⟨9 * q + 1, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.1.1.symm)
          (hbq.trans hsm.2.1.2.symm)⟩
    · by_cases hr7 : r < 7
      · exact ⟨9 * q + 7, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.2.2.1.1.symm)
            (hbq.trans hsm.2.2.2.2.2.2.2.1.2.symm)⟩
      · exact ⟨9 * (q + 1) + 0, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.1.1.symm)
            (hbq1.trans hsm.1.2.symm)⟩
  · by_cases hr1 : r < 1
    · exact ⟨9 * q + 1, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.1.1.symm)
          (hbq.trans hsm.2.1.2.symm)⟩
    · by_cases hr7 : r < 7
      · exact ⟨9 * q + 7, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.2.2.1.1.symm)
            (hbq.trans hsm.2.2.2.2.2.2.2.1.2.symm)⟩
      · exact ⟨9 * (q + 1) + 4, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.2.2.2.2.1.1.symm)
            (hbq1.trans hsm.2.2.2.2.1.2.symm)⟩
  · by_cases hr3 : r < 3
    · exact ⟨9 * q + 3, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.1.1.symm)
          (hbq.trans hsm.2.2.2.1.2.symm)⟩
    · by_cases hr5 : r < 5
      · exact ⟨9 * q + 5, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.1.1.symm)
            (hbq.trans hsm.2.2.2.2.2.1.2.symm)⟩
      · exact ⟨9 * (q + 1) + 0, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.1.1.symm)
            (hbq1.trans hsm.1.2.symm)⟩
  · by_cases hr3 : r < 3
    · exact ⟨9 * q + 3, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.1.1.symm)
          (hbq.trans hsm.2.2.2.1.2.symm)⟩
    · by_cases hr5 : r < 5
      · exact ⟨9 * q + 5, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.2.1.1.symm)
            (hbq.trans hsm.2.2.2.2.2.1.2.symm)⟩
      · exact ⟨9 * (q + 1) + 4, by omega, by omega,
          mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.2.2.2.2.1.1.symm)
            (hbq1.trans hsm.2.2.2.2.1.2.symm)⟩
  · by_cases hr4 : r < 4
    · exact ⟨9 * q + 4, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.1.1.symm)
          (hbq.trans hsm.2.2.2.2.1.2.symm)⟩
    · exact ⟨9 * (q + 1) + 1, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.2.1.1.symm)
          (hbq1.trans hsm.2.1.2.symm)⟩
  · by_cases hr4 : r < 4
    · exact ⟨9 * q + 4, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq.trans hsm.2.2.2.2.1.1.symm)
          (hbq.trans hsm.2.2.2.2.1.2.symm)⟩
    · exact ⟨9 * (q + 1) + 3, by omega, by omega,
        mem_coreSet_nine_mul_add (by decide) (haq1.trans hsm.2.2.2.1.1.symm)
          (hbq1.trans hsm.2.2.2.1.2.symm)⟩

/-- The core set $E = \{n : (a_n, b_n) = (1, 1)\}$ is infinite. -/
theorem coreSet_infinite : coreSet.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  obtain ⟨k, hlt, _, hk⟩ := exists_mem_coreSet_lt_le_add_eight n
  exact ⟨k, hk, hlt⟩

/-- Increasing enumeration $0 = N_0 < N_1 < N_2 < \cdots$ of `coreSet`. -/
noncomputable def coreEnum (k : ℕ) : ℕ :=
  Nat.nth (· ∈ coreSet) k

theorem coreEnum_def (k : ℕ) : coreEnum k = Nat.nth (· ∈ coreSet) k := rfl

@[simp, grind =]
theorem coreEnum_zero : coreEnum 0 = 0 :=
  Nat.nth_zero_of_zero zero_mem_coreSet

/-- The enumeration `coreEnum` is strictly increasing. -/
theorem coreEnum_strictMono : StrictMono coreEnum :=
  Nat.nth_strictMono coreSet_infinite

/-- Every value `coreEnum k` belongs to `coreSet`. -/
theorem coreEnum_mem (k : ℕ) : coreEnum k ∈ coreSet :=
  Nat.nth_mem_of_infinite coreSet_infinite k

/-- Membership in `coreSet` is equivalent to appearing in the range of `coreEnum`. -/
theorem mem_coreSet_iff_exists_coreEnum {n : ℕ} : n ∈ coreSet ↔ ∃ k, coreEnum k = n := by
  have hrange : Set.range coreEnum = coreSet := by
    have hcore : coreEnum = Nat.nth (· ∈ coreSet) := funext coreEnum_def
    rw [hcore]
    exact Nat.range_nth_of_infinite coreSet_infinite
  rw [← hrange]
  exact Set.mem_range

/-- Every element of `coreEnum` is even. -/
theorem even_coreEnum (k : ℕ) : Even (coreEnum k) := by
  have hk := coreEnum_mem k
  rw [mem_coreSet_iff] at hk
  have hpow : (-1 : ℤ) ^ coreEnum k = 1 := by
    rw [← aSeq_mul_bSeq, hk.1, hk.2, one_mul]
  rcases Nat.even_or_odd (coreEnum k) with he | ⟨m, hm⟩
  · exact he
  · rw [hm, pow_add, pow_mul] at hpow
    norm_num at hpow

/-- Consecutive elements of `coreEnum` satisfy $N_{k+1} - N_k \le 8$. -/
theorem coreEnum_succ_sub_le_eight (k : ℕ) : coreEnum (k + 1) - coreEnum k ≤ 8 := by
  obtain ⟨m, hlt, hle, hm⟩ := exists_mem_coreSet_lt_le_add_eight (coreEnum k)
  have hsucc : coreEnum (k + 1) ≤ m :=
    (Nat.nth_add_one_le_iff (p := (· ∈ coreSet)) coreSet_infinite hm).mpr hlt
  omega

/-- Consecutive elements of `coreEnum` satisfy $2 \le N_{k+1} - N_k$. -/
theorem two_le_coreEnum_succ_sub (k : ℕ) : 2 ≤ coreEnum (k + 1) - coreEnum k := by
  have hlt : coreEnum k < coreEnum (k + 1) := coreEnum_strictMono (Nat.lt_succ_self k)
  obtain ⟨a, ha⟩ := even_coreEnum k
  obtain ⟨b, hb⟩ := even_coreEnum (k + 1)
  omega

/-- Consecutive differences $N_{k+1} - N_k$ are even. -/
theorem even_coreEnum_succ_sub (k : ℕ) : Even (coreEnum (k + 1) - coreEnum k) := by
  have hlt : coreEnum k < coreEnum (k + 1) := coreEnum_strictMono (Nat.lt_succ_self k)
  obtain ⟨a, ha⟩ := even_coreEnum k
  obtain ⟨b, hb⟩ := even_coreEnum (k + 1)
  refine ⟨b - a, ?_⟩
  omega

end Papers.arxiv_2609_20366
