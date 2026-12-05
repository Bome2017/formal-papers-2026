module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso, Colomán Samprón, Jacobo
   Veiga, Andrés Gómez, "Can PCE solve the factorisation problem via optimisation?",
   arXiv:2607.23727, https://arxiv.org/abs/2607.23727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23727.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import CslibFrontier.Crypto.Computational.Factoring
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Binary Multiplication Clauses and Factor Bit-Length Bounds

This module formalizes Section 2.1 (`main.tex:213-266`) and the real-vs-integer relaxation remark
in Section 3 (`main.tex:375`) of Alonso, Samprón, Veiga, and Gómez, *Can PCE solve the
factorisation problem via optimisation?* (`arXiv:2607.23727`).

## Main definitions

* `Papers.arxiv_2607_23727.partialProd`: Column-`i` binary partial-product sum
  `∑_{j=0}^{i} q_j p_{i-j}` (`main.tex:245, 253`).
* `Papers.arxiv_2607_23727.literalMulClause`, `Papers.arxiv_2607_23727.literalClauseLoss`:
  The literal compiled column clauses and sum-of-squares cost (`main.tex:253-264`).
* `Papers.arxiv_2607_23727.mulClause`, `Papers.arxiv_2607_23727.clauseLoss`:
  Exact column-wise binary multiplication clauses with strictly lower incoming carries and bounded
  outgoing carries over columns `0, ..., M - 1`.

## Main results

* `Papers.arxiv_2607_23727.factor_bitLength_bounds`: Equation (2) (`eq:bits_estimation`,
  `main.tex:225-230`): `l_p ≤ l_N` and `l_q ≤ ⌈l_N / 2⌉` whenever `N = p * q` with `1 ≤ q ≤ p`.
* `Papers.arxiv_2607_23727.literalClauseLoss_spurious_zero_self_carry` and
  `Papers.arxiv_2607_23727.literalClauseLoss_spurious_zero_truncated_columns`: Counterexamples
  showing the literal clause index ranges (`main.tex:253, 257`) admit zero-loss assignments with
  `p * q ≠ N`.
* `Papers.arxiv_2607_23727.weighted_sum_mulClause`: Exact telescoping identity
  `∑_{i=0}^{M-1} 2^i C_i = N - p · q`.
* `Papers.arxiv_2607_23727.exists_binary_carries_clauseLoss_eq_zero_iff`: Exact soundness and
  completeness of the repaired column-wise binary multiplication formulation.
* `Papers.arxiv_2607_23727.real_factorisation_infinite`,
  `Papers.arxiv_2607_23727.nat_factorisation_finite`, and
  `Papers.arxiv_2607_23727.semiprime_unique_ordered_nontrivial_factorisation`: Infinitely many
  real solutions vs. finitely many natural solutions and unique ordered semiprime factorisation
  (`main.tex:375`).
-/

public section

namespace Papers.arxiv_2607_23727

/-! ### Factor Bit-Length Bounds (§2.1, `eq:bits_estimation`, `main.tex:225-230`) -/

/-- Equation (2) (`eq:bits_estimation`, `main.tex:225-230`): if `N = p * q` with `1 ≤ q ≤ p`, then
`l_p ≤ l_N` and `l_q ≤ ⌈l_N / 2⌉`. -/
theorem factor_bitLength_bounds {N p q : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p) (hN : N = p * q) :
    bitLength p ≤ bitLength N ∧ bitLength q ≤ bitLength N ⌈/⌉ 2 := by
  have hp_le_N : p ≤ N := by
    rw [hN]
    exact Nat.le_mul_of_pos_right p hq1
  refine ⟨bitLength_mono hp_le_N, ?_⟩
  rw [bitLength_le_iff (by omega : q ≠ 0)]
  have hq_sq_le : q * q ≤ N := by
    rw [hN]
    exact Nat.mul_le_mul_right q hqp
  have hN_lt : N < 2 ^ bitLength N := lt_two_pow_bitLength N
  have hceil : bitLength N ≤ bitLength N ⌈/⌉ 2 * 2 := Nat.le_ceilDiv_mul (by decide)
  have hpow : 2 ^ bitLength N ≤ 2 ^ (bitLength N ⌈/⌉ 2 * 2) :=
    Nat.pow_le_pow_right (by decide) hceil
  have hsq_lt : q * q < (2 ^ (bitLength N ⌈/⌉ 2)) * (2 ^ (bitLength N ⌈/⌉ 2)) := by
    calc q * q ≤ N := hq_sq_le
      _ < 2 ^ bitLength N := hN_lt
      _ ≤ 2 ^ (bitLength N ⌈/⌉ 2 * 2) := hpow
      _ = (2 ^ (bitLength N ⌈/⌉ 2)) * (2 ^ (bitLength N ⌈/⌉ 2)) := by
          rw [mul_two, pow_add]
  by_contra hge
  push Not at hge
  have hle := Nat.mul_le_mul hge hge
  omega

/-- Real-ceiling form of Equation (2) (`eq:bits_estimation`, `main.tex:228`):
`l_q ≤ ⌈(l_N : ℝ) / 2⌉₊`. -/
theorem factor_bitLength_q_le_real_ceil {N p q : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p)
    (hN : N = p * q) : bitLength q ≤ ⌈(bitLength N : ℝ) / 2⌉₊ := by
  have h := (factor_bitLength_bounds hq1 hqp hN).2
  rwa [← Nat.ceil_div_eq_ceilDiv (bitLength N) (by decide : 0 < 2), Nat.cast_ofNat] at h

/-- Sharpness of `eq:bits_estimation`: for `N = 25 = 5 * 5`, `l_N = 5` and `l_q = 3 = ⌈5 / 2⌉`. -/
theorem factor_bitLength_q_sharp :
    bitLength 25 = 5 ∧ bitLength 5 = bitLength 25 ⌈/⌉ 2 := by
  have h25 : bitLength 25 = 5 := by
    rw [bitLength_eq_size (by decide)]
    decide
  have h5 : bitLength 5 = 3 := by
    rw [bitLength_eq_size (by decide)]
    decide
  rw [h25, h5]
  decide

/-! ### Column-Wise Binary Multiplication Clauses (§2.1, `main.tex:231-265`) -/

/-- Column-`i` partial-product sum `∑_{j=0}^{i} q_j · p_{i - j}` (`main.tex:245, 253`). -/
def partialProd (p q i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (i + 1), (q.testBit j).toNat * (p.testBit (i - j)).toNat

/-- Literal compiled column clause `C_i` (`main.tex:253, 257`), retaining the paper's incoming sum
`∑_{j=0}^{i} z_{j,i}` and outgoing sum `∑_{j=1}^{l_p+l_q-1} 2^j z_{i,i+j}`. -/
def literalMulClause (N p q lp lq : ℕ) (z : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  ((N.testBit i).toNat : ℤ) - (partialProd p q i : ℤ) -
    ∑ j ∈ Finset.range (i + 1), (z j i : ℤ) +
    ∑ j ∈ Finset.Icc 1 (lp + lq - 1), (2 : ℤ) ^ j * (z i (i + j) : ℤ)

/-- Literal compiled clause loss `ℒ = ∑_{i=0}^{l_N} C_i^2` (`eq_L_clauses`, `main.tex:262`). -/
def literalClauseLoss (N p q lp lq : ℕ) (z : ℕ → ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range (bitLength N + 1), (literalMulClause N p q lp lq z i) ^ 2

/-- Counterexample showing the literal self-carry term `j = i` in `∑_{j=0}^{i} z_{j,i}`
(`main.tex:253, 257`) permits `literalClauseLoss = 0` for `N = 15`, `p = 3`, `q = 3` (`3 * 3 ≠ 15`)
with binary carries `z_{1,1} = z_{1,2} = z_{2,2} = z_{2,3} = 1`. -/
theorem literalClauseLoss_spurious_zero_self_carry :
    ∃ z : ℕ → ℕ → ℕ, (∀ j k, z j k = 0 ∨ z j k = 1) ∧
      literalClauseLoss 15 3 3 2 2 z = 0 ∧ 3 * 3 ≠ 15 := by
  let z : ℕ → ℕ → ℕ := fun j k ↦
    if (j = 1 ∧ k = 1) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 2) ∨ (j = 2 ∧ k = 3) then 1 else 0
  refine ⟨z, fun j k ↦ ?_, ?_, by decide⟩
  · dsimp only [z]
    split_ifs <;> simp
  · have h15 : bitLength 15 = 4 := by
      rw [bitLength_eq_size (by decide)]
      decide
    unfold literalClauseLoss literalMulClause partialProd
    rw [h15]
    decide

/-- Counterexample showing truncating columns at `i ≤ l_N` (`main.tex:253, 257, 262`) permits
`literalClauseLoss = 0` even with zero carries (`z ≡ 0`, hence strictly upper-triangular) for
`N = 21`, `p = 17`, `q = 5` (`17 * 5 = 85 ≠ 21`). -/
theorem literalClauseLoss_spurious_zero_truncated_columns :
    literalClauseLoss 21 17 5 5 3 (fun _ _ ↦ 0) = 0 ∧ 17 * 5 ≠ 21 := by
  refine ⟨?_, by decide⟩
  have h21 : bitLength 21 = 5 := by
    rw [bitLength_eq_size (by decide)]
    decide
  unfold literalClauseLoss literalMulClause partialProd
  rw [h21]
  decide

/-- Repaired exact column-`i` binary multiplication clause over `M` columns, using strictly lower
incoming carries `∑_{j=0}^{i-1} z_{j,i}` and bounded outgoing carries
`∑_{k=i+1}^{M-1} 2^{k-i} z_{i,k}`. -/
def mulClause (N p q M : ℕ) (z : ℕ → ℕ → ℕ) (i : ℕ) : ℤ :=
  ((N.testBit i).toNat : ℤ) - (partialProd p q i : ℤ) -
    ∑ j ∈ Finset.range i, (z j i : ℤ) +
    ∑ k ∈ Finset.Ico (i + 1) M, (2 : ℤ) ^ (k - i) * (z i k : ℤ)

/-- Repaired global clause cost function `∑_{i=0}^{M-1} C_i^2`. -/
def clauseLoss (N p q M : ℕ) (z : ℕ → ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range M, (mulClause N p q M z i) ^ 2

/-- Weighted bit sum of any natural number `< 2 ^ M` equals the number itself. -/
private theorem sum_range_testBit_mul_two_pow {n M : ℕ} (hn : n < 2 ^ M) :
    ∑ i ∈ Finset.range M, (n.testBit i).toNat * 2 ^ i = n := by
  have h := bitStringToNat_natToBitString hn
  rw [bitStringToNat_eq_sum] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (n.testBit i).toNat * 2 ^ i)]
  simpa using h

/-- Weighted bit sum up to `m` equals `n % 2 ^ m`. -/
private theorem sum_range_testBit_mul_two_pow_eq_mod (n m : ℕ) :
    ∑ i ∈ Finset.range m, (n.testBit i).toNat * 2 ^ i = n % 2 ^ m := by
  have hlt : n % 2 ^ m < 2 ^ m := Nat.mod_lt n (by positivity)
  rw [← sum_range_testBit_mul_two_pow hlt]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [Nat.testBit_mod_two_pow]
  simp [him]

/-- Triangular reindexing of the weighted partial-product sum. -/
private theorem weighted_sum_partialProd_triangle (p q M : ℕ) :
    ∑ i ∈ Finset.range M, 2 ^ i * partialProd p q i =
      ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range (M - j),
        (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hdiag :
        ∑ j ∈ Finset.range m,
            ∑ r ∈ Finset.range (m + 1 - j),
              (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r) =
          (∑ j ∈ Finset.range m,
            ∑ r ∈ Finset.range (m - j),
              (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r)) +
          ∑ j ∈ Finset.range m,
            (q.testBit j).toNat * 2 ^ j * ((p.testBit (m - j)).toNat * 2 ^ (m - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]
    rw [hdiag, add_assoc]
    congr 1
    unfold partialProd
    rw [Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := le_of_lt (Finset.mem_range.mp hj)
      have hpow : 2 ^ j * 2 ^ (m - j) = 2 ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
      calc 2 ^ m * ((q.testBit j).toNat * (p.testBit (m - j)).toNat)
          = (2 ^ j * 2 ^ (m - j)) * ((q.testBit j).toNat * (p.testBit (m - j)).toNat) := by
              rw [hpow]
        _ = (q.testBit j).toNat * 2 ^ j * ((p.testBit (m - j)).toNat * 2 ^ (m - j)) := by ring
    · have hsub : m + 1 - m = 1 := by omega
      rw [hsub, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one]
      ring

/-- Weighted sum of partial products equals `p * q` whenever `p < 2 ^ lp`, `q < 2 ^ lq`, and
`lp + lq ≤ M`. -/
private theorem weighted_sum_partialProd {p q lp lq M : ℕ}
    (hp : p < 2 ^ lp) (hq : q < 2 ^ lq) (hM : lp + lq ≤ M) :
    ∑ i ∈ Finset.range M, 2 ^ i * partialProd p q i = p * q := by
  rw [weighted_sum_partialProd_triangle]
  have hq_trunc :
      ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range (M - j),
          (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r) =
        ∑ j ∈ Finset.range lq, ∑ r ∈ Finset.range (M - j),
          (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_).symm
    have hjlq : lq ≤ j := by
      simp only [Finset.mem_range] at hj
      omega
    have hq0 : q.testBit j = false :=
      Nat.testBit_eq_false_of_lt (hq.trans_le (Nat.pow_le_pow_right (by decide) hjlq))
    simp [hq0]
  rw [hq_trunc]
  have hp_trunc :
      ∑ j ∈ Finset.range lq, ∑ r ∈ Finset.range (M - j),
          (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r) =
        ∑ j ∈ Finset.range lq, ∑ r ∈ Finset.range lp,
          (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlq : j < lq := Finset.mem_range.mp hj
    have hlp_le : lp ≤ M - j := by omega
    refine (Finset.sum_subset (Finset.range_mono hlp_le) fun r _ hr ↦ ?_).symm
    have hrlp : lp ≤ r := by
      simp only [Finset.mem_range] at hr
      omega
    have hp0 : p.testBit r = false :=
      Nat.testBit_eq_false_of_lt (hp.trans_le (Nat.pow_le_pow_right (by decide) hrlp))
    simp [hp0]
  rw [hp_trunc]
  have hprod :
      (∑ j ∈ Finset.range lq, ∑ r ∈ Finset.range lp,
          (q.testBit j).toNat * 2 ^ j * ((p.testBit r).toNat * 2 ^ r)) =
        (∑ j ∈ Finset.range lq, (q.testBit j).toNat * 2 ^ j) *
          (∑ r ∈ Finset.range lp, (p.testBit r).toNat * 2 ^ r) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hprod, sum_range_testBit_mul_two_pow hq, sum_range_testBit_mul_two_pow hp, mul_comm]

/-- Modulo `2 ^ m`, the first `m` weighted partial-product columns agree with `p * q`. -/
private theorem weighted_sum_partialProd_mod_two_pow (p q m : ℕ) :
    (∑ i ∈ Finset.range m, 2 ^ i * partialProd p q i) % 2 ^ m = (p * q) % 2 ^ m := by
  let lp := bitLength p
  let lq := bitLength q
  let M := max m (lp + lq)
  have hM : lp + lq ≤ M := le_max_right m (lp + lq)
  have hmM : m ≤ M := le_max_left m (lp + lq)
  have hfull : ∑ i ∈ Finset.range M, 2 ^ i * partialProd p q i = p * q :=
    weighted_sum_partialProd (lt_two_pow_bitLength p) (lt_two_pow_bitLength q) hM
  have hsplit :
      ∑ i ∈ Finset.range M, 2 ^ i * partialProd p q i =
        (∑ i ∈ Finset.range m, 2 ^ i * partialProd p q i) +
          ∑ i ∈ Finset.Ico m M, 2 ^ i * partialProd p q i := by
    rw [← Finset.sum_range_add_sum_Ico _ hmM]
  have hdvd : 2 ^ m ∣ ∑ i ∈ Finset.Ico m M, 2 ^ i * partialProd p q i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hmi : m ≤ i := (Finset.mem_Ico.mp hi).1
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hmi) _
  rw [← hfull, hsplit, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]

/-- Carry-telescoping identity over `M` columns. -/
private theorem carry_telescope (M : ℕ) (z : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range M, (2 : ℤ) ^ i * ∑ j ∈ Finset.range i, (z j i : ℤ) =
      ∑ i ∈ Finset.range M, (2 : ℤ) ^ i *
        ∑ k ∈ Finset.Ico (i + 1) M, (2 : ℤ) ^ (k - i) * (z i k : ℤ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hlast : Finset.Ico (m + 1) (m + 1) = ∅ := Finset.Ico_self (m + 1)
    rw [hlast, Finset.sum_empty, mul_zero, add_zero]
    have hstep :
        ∑ i ∈ Finset.range m, (2 : ℤ) ^ i *
            ∑ k ∈ Finset.Ico (i + 1) (m + 1), (2 : ℤ) ^ (k - i) * (z i k : ℤ) =
          (∑ i ∈ Finset.range m, (2 : ℤ) ^ i *
            ∑ k ∈ Finset.Ico (i + 1) m, (2 : ℤ) ^ (k - i) * (z i k : ℤ)) +
          ∑ i ∈ Finset.range m, (2 : ℤ) ^ i * ((2 : ℤ) ^ (m - i) * (z i m : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i + 1 ≤ m := Finset.mem_range.mp hi
      rw [Finset.sum_Ico_succ_top him, mul_add]
    rw [hstep]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := le_of_lt (Finset.mem_range.mp hi)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le him]

/-- Exact weighted telescoping identity for the repaired column-wise binary multiplication clauses:
`∑_{i=0}^{M-1} 2^i C_i = N - p · q` for any carry table `z`. -/
theorem weighted_sum_mulClause {N p q lp lq M : ℕ}
    (hN : N < 2 ^ M) (hp : p < 2 ^ lp) (hq : q < 2 ^ lq) (hM : lp + lq ≤ M)
    (z : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range M, (2 : ℤ) ^ i * mulClause N p q M z i =
      (N : ℤ) - (p : ℤ) * (q : ℤ) := by
  have hexp :
      ∑ i ∈ Finset.range M, (2 : ℤ) ^ i * mulClause N p q M z i =
        (∑ i ∈ Finset.range M, (2 : ℤ) ^ i * ((N.testBit i).toNat : ℤ)) -
        (∑ i ∈ Finset.range M, (2 : ℤ) ^ i * (partialProd p q i : ℤ)) -
        (∑ i ∈ Finset.range M, (2 : ℤ) ^ i * ∑ j ∈ Finset.range i, (z j i : ℤ)) +
        (∑ i ∈ Finset.range M, (2 : ℤ) ^ i *
          ∑ k ∈ Finset.Ico (i + 1) M, (2 : ℤ) ^ (k - i) * (z i k : ℤ)) := by
    simp only [mulClause, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, carry_telescope M z, sub_add_cancel]
  have hNsum :
      ∑ i ∈ Finset.range M, (2 : ℤ) ^ i * ((N.testBit i).toNat : ℤ) = (N : ℤ) := by
    have hnat := sum_range_testBit_mul_two_pow hN
    have hcast :
        (∑ i ∈ Finset.range M, (2 : ℤ) ^ i * ((N.testBit i).toNat : ℤ)) =
          ((∑ i ∈ Finset.range M, (N.testBit i).toNat * 2 ^ i : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hcast, hnat]
  have hpqsum :
      ∑ i ∈ Finset.range M, (2 : ℤ) ^ i * (partialProd p q i : ℤ) = (p : ℤ) * (q : ℤ) := by
    have hnat := weighted_sum_partialProd hp hq hM
    have hcast :
        (∑ i ∈ Finset.range M, (2 : ℤ) ^ i * (partialProd p q i : ℤ)) =
          ((∑ i ∈ Finset.range M, 2 ^ i * partialProd p q i : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast, hnat, Nat.cast_mul]
  rw [hNsum, hpqsum]

/-- Soundness of the repaired clause formulation: if `clauseLoss N p q M z = 0`, then `p * q = N`.
-/
theorem mul_eq_of_clauseLoss_eq_zero {N p q lp lq M : ℕ}
    (hN : N < 2 ^ M) (hp : p < 2 ^ lp) (hq : q < 2 ^ lq) (hM : lp + lq ≤ M)
    {z : ℕ → ℕ → ℕ} (hloss : clauseLoss N p q M z = 0) : p * q = N := by
  have hall : ∀ i ∈ Finset.range M, mulClause N p q M z i = 0 := by
    have hsq : ∀ i ∈ Finset.range M, (mulClause N p q M z i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hloss
    intro i hi
    exact sq_eq_zero_iff.mp (hsq i hi)
  have hzero : ∑ i ∈ Finset.range M, (2 : ℤ) ^ i * mulClause N p q M z i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [hall i hi, mul_zero]
  rw [weighted_sum_mulClause hN hp hq hM z] at hzero
  have hint : (p : ℤ) * (q : ℤ) = (N : ℤ) := by linarith
  exact_mod_cast hint

/-- Canonical binary carry table constructed by column-wise schoolbook propagation. -/
private def carryTable (p q : ℕ) (i : ℕ) (k : ℕ) : ℕ :=
  if i < k then
    let incoming : ℕ := (Finset.range i).attach.sum (fun j ↦ carryTable p q j.1 i)
    (((partialProd p q i + incoming) / 2).testBit (k - i - 1)).toNat
  else 0
termination_by i
decreasing_by exact Finset.mem_range.mp j.2

/-- Column sum `partialProd p q i + ∑_{j<i} carryTable p q j i`. -/
private def carryColSum (p q i : ℕ) : ℕ :=
  partialProd p q i + ∑ j ∈ Finset.range i, carryTable p q j i

private theorem carryTable_binary (p q i k : ℕ) :
    carryTable p q i k = 0 ∨ carryTable p q i k = 1 := by
  rw [carryTable]
  split_ifs
  · cases ((partialProd p q i +
      (Finset.range i).attach.sum (fun j ↦ carryTable p q j.1 i)) / 2).testBit (k - i - 1) <;>
      simp
  · left; rfl

private theorem carryTable_eq_of_lt (p q : ℕ) {i k : ℕ} (hik : i < k) :
    carryTable p q i k = ((carryColSum p q i / 2).testBit (k - i - 1)).toNat := by
  rw [carryTable]
  simp only [hik, ↓reduceIte]
  have hattach :
      (Finset.range i).attach.sum (fun j ↦ carryTable p q j.1 i) =
        ∑ j ∈ Finset.range i, carryTable p q j i :=
    Finset.sum_attach (Finset.range i) (fun j ↦ carryTable p q j i)
  rw [hattach]
  rfl

private theorem carryTable_eq_zero_of_ge (p q i : ℕ) {k : ℕ}
    (hk : i + 1 + bitLength (carryColSum p q i / 2) ≤ k) : carryTable p q i k = 0 := by
  rw [carryTable_eq_of_lt p q (by omega)]
  have hlt : carryColSum p q i / 2 < 2 ^ (k - i - 1) :=
    (lt_two_pow_bitLength _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp [Nat.testBit_eq_false_of_lt hlt]

private theorem sum_Ico_carryTable_eq (p q i L : ℕ)
    (hL : i + 1 + bitLength (carryColSum p q i / 2) ≤ L) :
    ∑ k ∈ Finset.Ico (i + 1) L, 2 ^ (k - i) * carryTable p q i k =
      2 * (carryColSum p q i / 2) := by
  have hlt : carryColSum p q i / 2 < 2 ^ (L - (i + 1)) :=
    (lt_two_pow_bitLength _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hreindex :
      ∑ k ∈ Finset.Ico (i + 1) L, 2 ^ (k - i) * carryTable p q i k =
        ∑ t ∈ Finset.range (L - (i + 1)),
          2 * (((carryColSum p q i / 2).testBit t).toNat * 2 ^ t) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hik : i < i + 1 + t := by omega
    rw [carryTable_eq_of_lt p q hik]
    have hsub1 : i + 1 + t - i = t + 1 := by omega
    have hsub2 : i + 1 + t - i - 1 = t := by omega
    rw [hsub2, hsub1, pow_succ']
    ring
  rw [hreindex, ← Finset.mul_sum, sum_range_testBit_mul_two_pow hlt]

/-- Value-preservation invariant for the canonical schoolbook carry table. -/
private theorem carryTable_invariant (p q m : ℕ) :
    ∃ L ≥ m, (∀ r < m, ∀ k ≥ L, carryTable p q r k = 0) ∧
      (∑ r ∈ Finset.range m, 2 ^ r * (carryColSum p q r % 2)) +
        (∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico m L, 2 ^ k * carryTable p q r k) =
        ∑ r ∈ Finset.range m, 2 ^ r * partialProd p q r := by
  induction m with
  | zero =>
    exact ⟨0, le_refl 0, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), by simp⟩
  | succ m ih =>
    rcases ih with ⟨L₁, hmL₁, hzero₁, hinv₁⟩
    let L := max L₁ (m + 1 + bitLength (carryColSum p q m / 2))
    have hL₁_le : L₁ ≤ L := le_max_left _ _
    have hm_bound : m + 1 + bitLength (carryColSum p q m / 2) ≤ L := le_max_right _ _
    have hm1_le : m + 1 ≤ L := by omega
    have hzero : ∀ r < m + 1, ∀ k ≥ L, carryTable p q r k = 0 := by
      intro r hr k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact hzero₁ r hlt k (hL₁_le.trans hk)
      · exact carryTable_eq_zero_of_ge p q r (hm_bound.trans hk)
    refine ⟨L, hm1_le, hzero, ?_⟩
    have hextend :
        ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico m L, 2 ^ k * carryTable p q r k =
          ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico m L₁, 2 ^ k * carryTable p q r k := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      refine (Finset.sum_subset (Finset.Ico_subset_Ico_right hL₁_le) fun k hk hnot ↦ ?_).symm
      have hk_ge : L₁ ≤ k := by
        simp only [Finset.mem_Ico] at hk hnot
        omega
      rw [hzero₁ r hrm k hk_ge, mul_zero]
    have hsplit :
        ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico m L, 2 ^ k * carryTable p q r k =
          (∑ r ∈ Finset.range m, 2 ^ m * carryTable p q r m) +
            ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico (m + 1) L, 2 ^ k * carryTable p q r k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < L)]
    have hcol_m :
        2 ^ m * (carryColSum p q m % 2) +
            ∑ k ∈ Finset.Ico (m + 1) L, 2 ^ k * carryTable p q m k =
          2 ^ m * partialProd p q m + ∑ r ∈ Finset.range m, 2 ^ m * carryTable p q r m := by
      have hmul :
          ∑ k ∈ Finset.Ico (m + 1) L, 2 ^ k * carryTable p q m k =
            2 ^ m * ∑ k ∈ Finset.Ico (m + 1) L, 2 ^ (k - m) * carryTable p q m k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmk : m ≤ k := by
          have := (Finset.mem_Ico.mp hk).1
          omega
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]
      rw [hmul, sum_Ico_carryTable_eq p q m L hm_bound, ← mul_add,
        Nat.mod_add_div (carryColSum p q m) 2]
      unfold carryColSum
      rw [mul_add, Finset.mul_sum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hprev :
        (∑ r ∈ Finset.range m, 2 ^ r * (carryColSum p q r % 2)) +
          ((∑ r ∈ Finset.range m, 2 ^ m * carryTable p q r m) +
            ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico (m + 1) L, 2 ^ k * carryTable p q r k) =
          ∑ r ∈ Finset.range m, 2 ^ r * partialProd p q r := by
      rw [← hsplit, hextend, hinv₁]
    linarith

private theorem carryColSum_mod_two_eq_testBit (p q r : ℕ) :
    carryColSum p q r % 2 = ((p * q).testBit r).toNat := by
  have hprefix : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, 2 ^ j * (carryColSum p q j % 2) = (p * q) % 2 ^ m := by
    intro m
    have hlt : ∑ j ∈ Finset.range m, 2 ^ j * (carryColSum p q j % 2) < 2 ^ m := by
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, pow_succ']
        have hmod : carryColSum p q k % 2 ≤ 1 := by omega
        have hterm : 2 ^ k * (carryColSum p q k % 2) ≤ 2 ^ k := by
          simpa using Nat.mul_le_mul_left (2 ^ k) hmod
        omega
    rcases carryTable_invariant p q m with ⟨L, _, _, hinv⟩
    have hdvd : 2 ^ m ∣ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico m L, 2 ^ k * carryTable p q j k := by
      refine Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun k hk ↦ ?_
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Finset.mem_Ico.mp hk).1) _
    have hmod_eq :
        (∑ j ∈ Finset.range m, 2 ^ j * (carryColSum p q j % 2)) % 2 ^ m = (p * q) % 2 ^ m := by
      rw [← weighted_sum_partialProd_mod_two_pow p q m, ← hinv, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
    rwa [Nat.mod_eq_of_lt hlt] at hmod_eq
  have h1 := hprefix (r + 1)
  have h0 := hprefix r
  rw [Finset.sum_range_succ, h0] at h1
  have hbits1 := sum_range_testBit_mul_two_pow_eq_mod (p * q) (r + 1)
  have hbits0 := sum_range_testBit_mul_two_pow_eq_mod (p * q) r
  rw [Finset.sum_range_succ, hbits0] at hbits1
  have heq : 2 ^ r * (carryColSum p q r % 2) = 2 ^ r * ((p * q).testBit r).toNat := by
    linarith [h1, hbits1]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) heq

/-- Completeness of the repaired clause formulation: whenever `p * q = N` fits in `M` columns,
there exists a binary carry assignment achieving `clauseLoss N p q M z = 0`. -/
theorem exists_carries_clauseLoss_eq_zero {N p q lp lq M : ℕ}
    (hN : N < 2 ^ M) (hp : p < 2 ^ lp) (hq : q < 2 ^ lq) (hM : lp + lq ≤ M)
    (hmul : p * q = N) :
    ∃ z : ℕ → ℕ → ℕ, (∀ j k, z j k = 0 ∨ z j k = 1) ∧ clauseLoss N p q M z = 0 := by
  refine ⟨carryTable p q, carryTable_binary p q, ?_⟩
  rcases carryTable_invariant p q M with ⟨L, hML, hzeroL, hinv⟩
  have hfirst : ∑ r ∈ Finset.range M, 2 ^ r * (carryColSum p q r % 2) = N := by
    have hrew :
        ∑ r ∈ Finset.range M, 2 ^ r * (carryColSum p q r % 2) =
          ∑ r ∈ Finset.range M, (N.testBit r).toNat * 2 ^ r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [carryColSum_mod_two_eq_testBit p q r, hmul, mul_comm]
    rw [hrew, sum_range_testBit_mul_two_pow hN]
  have hrhs : ∑ r ∈ Finset.range M, 2 ^ r * partialProd p q r = N := by
    rw [weighted_sum_partialProd hp hq hM, hmul]
  rw [hfirst, hrhs] at hinv
  have htail_zero :
      ∑ r ∈ Finset.range M, ∑ k ∈ Finset.Ico M L, 2 ^ k * carryTable p q r k = 0 := by
    omega
  have hcarry_ge_M : ∀ r < M, ∀ k ≥ M, carryTable p q r k = 0 := by
    intro r hr k hk
    by_cases hkL : k < L
    · have hr_zero := (Finset.sum_eq_zero_iff.mp htail_zero) r (Finset.mem_range.mpr hr)
      have hk_zero := (Finset.sum_eq_zero_iff.mp hr_zero) k (Finset.mem_Ico.mpr ⟨hk, hkL⟩)
      exact (mul_eq_zero.mp hk_zero).resolve_left (by positivity)
    · exact hzeroL r hr k (by omega)
  unfold clauseLoss
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hiM : i < M := Finset.mem_range.mp hi
  suffices hci : mulClause N p q M (carryTable p q) i = 0 by rw [hci]; norm_num
  let L_i := max M (i + 1 + bitLength (carryColSum p q i / 2))
  have hsum_eq :
      ∑ k ∈ Finset.Ico (i + 1) M, 2 ^ (k - i) * carryTable p q i k =
        2 * (carryColSum p q i / 2) := by
    have hsub :
        ∑ k ∈ Finset.Ico (i + 1) L_i, 2 ^ (k - i) * carryTable p q i k =
          ∑ k ∈ Finset.Ico (i + 1) M, 2 ^ (k - i) * carryTable p q i k := by
      refine (Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left _ _))
        fun k hk hnot ↦ ?_).symm
      have hkM : M ≤ k := by
        simp only [Finset.mem_Ico] at hk hnot
        omega
      rw [hcarry_ge_M i hiM k hkM, mul_zero]
    rw [← hsub]
    exact sum_Ico_carryTable_eq p q i L_i (le_max_right _ _)
  have hbit : ((N.testBit i).toNat : ℕ) = carryColSum p q i % 2 := by
    rw [carryColSum_mod_two_eq_testBit p q i, hmul]
  have hcol :
      carryColSum p q i =
        (N.testBit i).toNat + ∑ k ∈ Finset.Ico (i + 1) M, 2 ^ (k - i) * carryTable p q i k := by
    rw [hbit, hsum_eq, Nat.mod_add_div (carryColSum p q i) 2]
  have hcast :
      (partialProd p q i : ℤ) + ∑ j ∈ Finset.range i, (carryTable p q j i : ℤ) =
        ((N.testBit i).toNat : ℤ) +
          ∑ k ∈ Finset.Ico (i + 1) M, (2 : ℤ) ^ (k - i) * (carryTable p q i k : ℤ) := by
    have hnat :
        partialProd p q i + ∑ j ∈ Finset.range i, carryTable p q j i =
          (N.testBit i).toNat + ∑ k ∈ Finset.Ico (i + 1) M, 2 ^ (k - i) * carryTable p q i k :=
      hcol
    exact_mod_cast hnat
  unfold mulClause
  linarith

/-- Exact characterization of the repaired column-wise binary multiplication formulation (§2.1,
`main.tex:251-265`): `p * q = N` iff there exists a binary carry assignment achieving zero clause
loss. -/
theorem exists_binary_carries_clauseLoss_eq_zero_iff {N p q lp lq M : ℕ}
    (hN : N < 2 ^ M) (hp : p < 2 ^ lp) (hq : q < 2 ^ lq) (hM : lp + lq ≤ M) :
    (∃ z : ℕ → ℕ → ℕ, (∀ j k, z j k = 0 ∨ z j k = 1) ∧ clauseLoss N p q M z = 0) ↔
      p * q = N :=
  ⟨fun ⟨_, _, hloss⟩ ↦ mul_eq_of_clauseLoss_eq_zero hN hp hq hM hloss,
    exists_carries_clauseLoss_eq_zero hN hp hq hM⟩

/-! ### Real vs. Integer Relaxation Solutions (§3, `main.tex:375`) -/

/-- Real relaxation degeneracy (`main.tex:375`): for any real number `N`, the equation
`p · q = N` has infinitely many real solutions `(p, q) ∈ ℝ × ℝ`. -/
theorem real_factorisation_infinite (N : ℝ) :
    Set.Infinite { pq : ℝ × ℝ | pq.1 * pq.2 = N } := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℝ), N / (n + 1 : ℝ)))
    ?_ ?_
  · intro m n hmn
    have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := congrArg Prod.fst hmn
    exact_mod_cast add_right_cancel h1
  · intro n
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    change ((n : ℝ) + 1) * (N / ((n : ℝ) + 1)) = N
    exact mul_div_cancel₀ N hne

/-- Finiteness of natural-number factorisations (`main.tex:375`): for any positive integer `N`,
`{ (p, q) ∈ ℕ × ℕ | p · q = N }` is finite. -/
theorem nat_factorisation_finite {N : ℕ} (hN : 0 < N) :
    Set.Finite { pq : ℕ × ℕ | pq.1 * pq.2 = N } := by
  refine ((Finset.Icc 0 N ×ˢ Finset.Icc 0 N).finite_toSet).subset ?_
  rintro ⟨p, q⟩ hpq
  change p * q = N at hpq
  have hp_pos : 0 < p := by
    by_contra hp0
    have : p = 0 := by omega
    rw [this, zero_mul] at hpq
    omega
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hpq
    omega
  have hp_le : p ≤ N := by
    rw [← hpq]
    exact Nat.le_mul_of_pos_right p hq_pos
  have hq_le : q ≤ N := by
    rw [← hpq]
    exact Nat.le_mul_of_pos_left q hp_pos
  simp [hp_le, hq_le]

/-- Uniqueness of the ordered non-trivial integer factorisation of a semiprime `N = p * q`
(`main.tex:375`, via `Cslib.Crypto.mul_eq_mul_primes_cases`). -/
theorem semiprime_unique_ordered_nontrivial_factorisation {N p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) (hN : N = p * q)
    (hb : 1 < b) (hba : b ≤ a) (hab : a * b = N) : a = p ∧ b = q := by
  have ha : 1 < a := by omega
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq ha hb (hab.trans hN) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨by omega, by omega⟩

end Papers.arxiv_2607_23727
