module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2609_08799.SelfConjugate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Square Self-Conjugate Families 2, 3, and 4

This file formalizes Theorems 5.2–5.3, Lemma 5.4, and Corollary 5.5 of Dietz, Flowers, and Lockard
(2026), *A study of m-ary partitions whose conjugates are q-ary* (`arXiv:2609.08799`), constructing
the three infinite non-square families `M^k (MR)^B R^k (1)_m`,
`(MR)^k M (MR)^B R (MR)^k (1)_m`, and `(M R^2 M R M^2 R)^(k - 1) (1)_m`.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.family2Base`,
  `Papers.arxiv_2609_08799.ConjAryPartition.family2Base_ge`,
  `Papers.arxiv_2609_08799.ConjAryPartition.family2Base_pred_mul`,
  `Papers.arxiv_2609_08799.ConjAryPartition.family2Ops`,
  `Papers.arxiv_2609_08799.ConjAryPartition.family2_selfConj_pow`:
  self-conjugate CMPs `M^k (MR)^B R^k (1)_m` of `m ^ (B + k + 1)` (Theorem 5.2).
- `Papers.arxiv_2609_08799.ConjAryPartition.family3Ops`,
  `Papers.arxiv_2609_08799.ConjAryPartition.family3_selfConj_pow`:
  self-conjugate CMPs `(MR)^k M (MR)^B R (MR)^k (1)_m` of `m ^ (B + 2(k + 1))` (Theorem 5.3).
- `Papers.arxiv_2609_08799.ConjAryPartition.word54`,
  `Papers.arxiv_2609_08799.ConjAryPartition.family4Pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.lemma54_selfConj`,
  `Papers.arxiv_2609_08799.ConjAryPartition.cor55_even_selfConj_pow`:
  `(M R^2 M R M^2 R)^(k - 1)` and its even-`m` specialization `m ^ (2(m + 1))`
  (Lemma 5.4, Corollary 5.5).

## Source correspondence

- Theorem 5.2 (lines 821–837): `family2Base`, `family2Base_ge`, `family2Base_pred_mul`,
  `family2Ops`, `family2_selfConj_pow`.
- Theorem 5.3 (lines 839–869): `family3Ops`, `family3_selfConj_pow`.
- Lemma 5.4 & Corollary 5.5 (lines 873–911): `word54`, `family4Pow`, `lemma54_selfConj`,
  `cor55_even_selfConj_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section LocalHelpers

private lemma count_M_replicate_R' (t : ℕ) : (List.replicate t RMOp.R).count .M = 0 := by
  rw [List.count_replicate]; rfl

private lemma count_M_replicate_M' (s : ℕ) : (List.replicate s RMOp.M).count .M = s := by
  rw [List.count_replicate]; rfl

private lemma count_R_replicate_M' (s : ℕ) : (List.replicate s RMOp.M).count .R = 0 := by
  rw [List.count_replicate]; rfl

private lemma count_R_replicate_R' (t : ℕ) : (List.replicate t RMOp.R).count .R = t := by
  rw [List.count_replicate]; rfl

private lemma replicate_succ_append {α : Type*} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_rhs => lhs; rw [List.replicate_succ]
    rw [List.cons_append, ← ih, List.replicate_succ]

end LocalHelpers

section FamiliesTwoAndThree

private lemma eval_charPoly_MJ_iter (m : ℤ) (j : ℕ) (ops : List RMOp)
    (heq : ops.count .M = ops.count .R) :
    MvPolynomial.eval ![m, m] (charPoly (List.replicate j .M ++ ops ++ List.replicate j .R)) =
      2 * (m ^ (ops.count .M + j) - m ^ ops.count .M) +
        MvPolynomial.eval ![m, m] (charPoly ops) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hwrap : List.replicate (j + 1) RMOp.M ++ ops ++ List.replicate (j + 1) RMOp.R =
        [RMOp.M] ++ (List.replicate j RMOp.M ++ ops ++ List.replicate j RMOp.R) ++ [RMOp.R] := by
      rw [List.replicate_succ, replicate_succ_append]
      simp [List.append_assoc]
    obtain ⟨hcp, _, _⟩ :=
      charPoly_MJ (List.replicate j RMOp.M ++ ops ++ List.replicate j RMOp.R)
    have hcM : (List.replicate j RMOp.M ++ ops ++ List.replicate j RMOp.R).count .M =
        ops.count .M + j := by
      rw [List.count_append, List.count_append, count_M_replicate_M', count_M_replicate_R',
        add_zero, add_comm]
    have hcR : (List.replicate j RMOp.M ++ ops ++ List.replicate j RMOp.R).count .R =
        ops.count .M + j := by
      rw [List.count_append, List.count_append, count_R_replicate_M', count_R_replicate_R',
        zero_add, heq]
    rw [hwrap, hcp, hcM, hcR]
    simp only [map_add, map_sub, map_pow, eval_mVar, eval_qVar]
    rw [ih]
    ring

/-- The exponent `B = m ^ (k + 1) - ∑ i ∈ Icc 1 k, m ^ i` in Theorem 5.2. -/
@[expose]
def family2Base (m k : ℕ) : ℕ :=
  m ^ (k + 1) - ∑ i ∈ Finset.Icc 1 k, m ^ i

/-- Definitional equation for `family2Base`. -/
theorem family2Base_def (m k : ℕ) :
    family2Base m k = m ^ (k + 1) - ∑ i ∈ Finset.Icc 1 k, m ^ i := rfl

private lemma pred_mul_sum_Icc_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (m - 1) * ∑ i ∈ Finset.Icc 1 k, m ^ i = m ^ (k + 1) - m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    have hm_le : m ≤ m ^ (k + 1) := by
      conv_lhs => rw [← pow_one m]
      exact Nat.pow_le_pow_right (by omega) (Nat.succ_pos k)
    have hm_le2 : m ≤ m ^ (k + 2) :=
      le_trans hm_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    zify [hm, hm_le, hm_le2]
    ring

/-- For `m ≥ 2` and `k ≥ 0`, `m ≤ family2Base m k` (so in particular `2 ≤ family2Base m k`). -/
theorem family2Base_ge {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : m ≤ family2Base m k := by
  have h1 : 1 ≤ m - 1 := by omega
  have hmul : ∑ i ∈ Finset.Icc 1 k, m ^ i ≤ (m - 1) * ∑ i ∈ Finset.Icc 1 k, m ^ i :=
    Nat.le_mul_of_pos_left _ h1
  rw [pred_mul_sum_Icc_pow (by omega) k] at hmul
  have hm_le : m ≤ m ^ (k + 1) := by
    conv_lhs => rw [← pow_one m]
    exact Nat.pow_le_pow_right (by omega) (Nat.succ_pos k)
  rw [family2Base]
  omega

/-- Algebraic identity `(family2Base m k : ℤ) * (m - 1) = m ^ (k + 2) - 2 * m ^ (k + 1) + m`. -/
theorem family2Base_pred_mul {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (family2Base m k : ℤ) * ((m : ℤ) - 1) =
      (m : ℤ) ^ (k + 2) - 2 * (m : ℤ) ^ (k + 1) + m := by
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, m ^ i ≤ m ^ (k + 1) := by
    have := family2Base_ge hm k; rw [family2Base] at this; omega
  have hm_le : m ≤ m ^ (k + 1) := by
    conv_lhs => rw [← pow_one m]
    exact Nat.pow_le_pow_right (by omega) (Nat.succ_pos k)
  have hpred := pred_mul_sum_Icc_pow (by omega : 1 ≤ m) k
  have hz1 : ((∑ i ∈ Finset.Icc 1 k, m ^ i : ℕ) : ℤ) * ((m : ℤ) - 1) =
      (m : ℤ) ^ (k + 1) - m := by
    have hz := congrArg (Nat.cast (R := ℤ)) hpred
    push_cast [show 1 ≤ m by omega, hm_le] at hz
    have hsumZ : ((∑ i ∈ Finset.Icc 1 k, m ^ i : ℕ) : ℤ) = ∑ x ∈ Finset.Icc 1 k, (m : ℤ) ^ x := by
      push_cast; rfl
    rw [hsumZ, mul_comm]
    exact hz
  rw [family2Base]
  push_cast [hsum_le]
  have hpow_succ : (m : ℤ) ^ (k + 2) = (m : ℤ) ^ (k + 1) * (m : ℤ) := pow_succ (m : ℤ) (k + 1)
  have hz1' : (∑ x ∈ Finset.Icc 1 k, (m : ℤ) ^ x) * ((m : ℤ) - 1) = (m : ℤ) ^ (k + 1) - m := by
    simpa using hz1
  calc
    ((m : ℤ) ^ (k + 1) - ∑ x ∈ Finset.Icc 1 k, (m : ℤ) ^ x) * ((m : ℤ) - 1)
        = (m : ℤ) ^ (k + 1) * ((m : ℤ) - 1) -
          (∑ x ∈ Finset.Icc 1 k, (m : ℤ) ^ x) * ((m : ℤ) - 1) := by ring
    _ = ((m : ℤ) ^ (k + 1) * (m : ℤ) - (m : ℤ) ^ (k + 1)) - ((m : ℤ) ^ (k + 1) - m) := by
        rw [hz1']; ring
    _ = (m : ℤ) ^ (k + 2) - 2 * (m : ℤ) ^ (k + 1) + m := by rw [hpow_succ]; ring

/-- Operator sequence `M^k (MR)^(family2Base m k) R^k` of Theorem 5.2. -/
def family2Ops (m k : ℕ) : List RMOp :=
  List.replicate k .M ++ mrPowOps (family2Base m k) ++ List.replicate k .R

/-- Theorem 5.2: `M^k (MR)^B R^k (1)_m` (`B = family2Base m k`) is a non-square self-conjugate CMP
of `m ^ (B + k + 1)` for all `m ≥ 2` and `k ≥ 0`. -/
theorem family2_selfConj_pow {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    let B := family2Base m k
    let μ := applyRM hm hm (family2Ops m k) (trivial m m)
    μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (B + k + 1) := by
  dsimp only
  set B := family2Base m k
  have hB : 2 ≤ B := le_trans hm (family2Base_ge hm k)
  have hrev : (family2Ops m k).reverse.map RMOp.swap = family2Ops m k := by
    rw [family2Ops, List.reverse_append, List.reverse_append, List.map_append, List.map_append,
      List.reverse_replicate, List.reverse_replicate, List.map_replicate, List.map_replicate,
      RMOp.swap_M, RMOp.swap_R, mrPowOps_reverse_swap, List.append_assoc]
  have hns : ¬ IsSquareCMP hm (applyRM hm hm (family2Ops m k) (trivial m m)) := by
    apply not_isSquareCMP_of_head?_eq_M hm
    cases k with
    | zero =>
      obtain ⟨B', hB'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
      simp [family2Ops, B, hB']
    | succ k => simp [family2Ops, List.replicate_succ]
  have heval : MvPolynomial.eval ![(m : ℤ), (m : ℤ)] (charPoly (family2Ops m k)) =
      (m : ℤ) ^ (B + k + 1) := by
    rw [family2Ops, eval_charPoly_MJ_iter (m : ℤ) k (mrPowOps B) (by simp)]
    have hdiag := (eval_charPoly_MRk_diag (k := B) (by omega) (m : ℤ)).1
    rw [← mrPowOps_eq_blocksToOps] at hdiag
    rw [hdiag, mrPowOps_count_M]
    have hB_pred := family2Base_pred_mul hm k
    have hmB : (m : ℤ) ^ B = (m : ℤ) * (m : ℤ) ^ (B - 1) := by
      conv_lhs => rw [show B = 1 + (B - 1) by omega]
      rw [pow_add, pow_one]
    have hmBk : (m : ℤ) ^ (B + k) = (m : ℤ) ^ (k + 1) * (m : ℤ) ^ (B - 1) := by
      rw [← pow_add, show k + 1 + (B - 1) = B + k by omega]
    have hmBk1 : (m : ℤ) ^ (B + k + 1) = (m : ℤ) ^ (k + 2) * (m : ℤ) ^ (B - 1) := by
      rw [← pow_add, show k + 2 + (B - 1) = B + k + 1 by omega]
    have hcalc : (B : ℤ) * (m : ℤ) ^ (B - 1) * ((m : ℤ) - 1) =
        (m : ℤ) ^ (B + k + 1) - 2 * (m : ℤ) ^ (B + k) + (m : ℤ) ^ B := by
      calc
        (B : ℤ) * (m : ℤ) ^ (B - 1) * ((m : ℤ) - 1)
            = ((B : ℤ) * ((m : ℤ) - 1)) * (m : ℤ) ^ (B - 1) := by ring
        _ = ((m : ℤ) ^ (k + 2) - 2 * (m : ℤ) ^ (k + 1) + m) * (m : ℤ) ^ (B - 1) := by rw [hB_pred]
        _ = (m : ℤ) ^ (B + k + 1) - 2 * (m : ℤ) ^ (B + k) + (m : ℤ) ^ B := by
            rw [hmB, hmBk, hmBk1]; ring
    linarith
  exact ⟨eq_conjugate_of_reverse_map_swap hm hrev, hns, size_of_eval_eq hm _ _ heval⟩

/-- Operator sequence `(MR)^k M (MR)^B R (MR)^k` of Theorem 5.3, where `B = m^2 - (2k + 1) m`. -/
def family3Ops (m k : ℕ) : List RMOp :=
  mrPowOps k ++ [.M] ++ mrPowOps (m ^ 2 - (2 * k + 1) * m) ++ [.R] ++ mrPowOps k

private lemma eval_family3_inner (m : ℤ) (k B : ℕ)
    (hB : (B : ℤ) = m ^ 2 - (2 * (k : ℤ) + 1) * m) (hm : (2 : ℤ) ≤ m) :
    ∀ j : ℕ,
      let ops := mrPowOps j ++ [.M] ++ mrPowOps B ++ [.R] ++ mrPowOps j
      MvPolynomial.eval ![m, m] (charPoly ops) =
        m ^ (B + 2 + 2 * j) - 2 * ((k : ℤ) - j) * (m ^ (B + 1 + 2 * j) - m ^ (B + 2 * j)) ∧
      ops.count .M = B + 1 + 2 * j ∧ ops.count .R = B + 1 + 2 * j := by
  intro j
  induction j with
  | zero =>
    have hcountM : (mrPowOps 0 ++ [RMOp.M] ++ mrPowOps B ++ [RMOp.R] ++ mrPowOps 0).count .M =
        B + 1 := by
      rw [mrPowOps_zero, List.nil_append, List.append_nil, List.count_append, List.count_append,
        show ([RMOp.M] : List RMOp).count .M = 1 by rfl, mrPowOps_count_M,
        show ([RMOp.R] : List RMOp).count .M = 0 by rfl]
      omega
    have hcountR : (mrPowOps 0 ++ [RMOp.M] ++ mrPowOps B ++ [RMOp.R] ++ mrPowOps 0).count .R =
        B + 1 := by
      rw [mrPowOps_zero, List.nil_append, List.append_nil, List.count_append, List.count_append,
        show ([RMOp.M] : List RMOp).count .R = 0 by rfl, mrPowOps_count_R,
        show ([RMOp.R] : List RMOp).count .R = 1 by rfl]
      omega
    refine ⟨?_, hcountM, hcountR⟩
    have hwrap : mrPowOps 0 ++ [RMOp.M] ++ mrPowOps B ++ [RMOp.R] ++ mrPowOps 0 =
        [RMOp.M] ++ mrPowOps B ++ [RMOp.R] := by simp
    obtain ⟨hcp, _, _⟩ := charPoly_MJ (mrPowOps B)
    rw [hwrap, hcp]
    simp only [mrPowOps_count_M, mrPowOps_count_R, map_add, map_sub, map_pow, eval_mVar,
      eval_qVar]
    rcases eq_or_ne B 0 with rfl | hBpos
    · have hm_eq : m = 2 * (k : ℤ) + 1 := by
        have hz : m * (m - (2 * (k : ℤ) + 1)) = 0 := by
          calc
            m * (m - (2 * (k : ℤ) + 1)) = m ^ 2 - (2 * (k : ℤ) + 1) * m := by ring
            _ = (0 : ℕ) := hB.symm
            _ = 0 := rfl
        rcases Int.mul_eq_zero.mp hz with h0 | h1
        · linarith
        · linarith
      simp only [Nat.cast_zero, zero_add, pow_zero, mrPowOps_zero, charPoly_nil, map_one,
        pow_one]
      rw [hm_eq]; ring
    · have hdiag := (eval_charPoly_MRk_diag (Nat.pos_of_ne_zero hBpos) m).2
      rw [← mrPowOps_eq_blocksToOps] at hdiag
      rw [hdiag]
      have hBsub : B = (B - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hBpos)).symm
      have hmB : m ^ B = m * m ^ (B - 1) := by
        calc
          m ^ B = m ^ ((B - 1) + 1) := by rw [← hBsub]
          _ = m ^ (B - 1) * m := pow_succ m (B - 1)
          _ = m * m ^ (B - 1) := mul_comm _ _
      have hmB1_eq : m ^ (B + 1) = m * m ^ B := by rw [pow_succ, mul_comm]
      have hmB2_eq : m ^ (B + 2) = m ^ 2 * m ^ B := by
        rw [show B + 2 = B + 2 by rfl, pow_add]; ring
      have hsub : (m - (B : ℤ)) * m ^ (B - 1) =
          (2 * (k : ℤ) + 1) * m ^ B + m ^ B - m ^ (B + 1) := by
        have hmB1 : m * m ^ (B - 1) = m ^ B := hmB.symm
        have hB1 : m ^ 2 * m ^ (B - 1) = m ^ (B + 1) := by
          rw [← pow_add, show 2 + (B - 1) = B + 1 by omega]
        calc
          (m - (B : ℤ)) * m ^ (B - 1)
              = (m - (m ^ 2 - (2 * (k : ℤ) + 1) * m)) * m ^ (B - 1) := by rw [hB]
          _ = (2 * (k : ℤ) + 1) * (m * m ^ (B - 1)) + m * m ^ (B - 1) - m ^ 2 * m ^ (B - 1) := by
              ring
          _ = (2 * (k : ℤ) + 1) * m ^ B + m ^ B - m ^ (B + 1) := by rw [hmB1, hB1]
      have hBterm : (B : ℤ) * m ^ B = m ^ (B + 2) - (2 * (k : ℤ) + 1) * m ^ (B + 1) := by
        calc
          (B : ℤ) * m ^ B = (m ^ 2 - (2 * (k : ℤ) + 1) * m) * m ^ B := by rw [hB]
          _ = m ^ 2 * m ^ B - (2 * (k : ℤ) + 1) * (m * m ^ B) := by ring
          _ = m ^ (B + 2) - (2 * (k : ℤ) + 1) * m ^ (B + 1) := by rw [← hmB2_eq, ← hmB1_eq]
      calc
        m ^ (B + 1) - m ^ B + (m ^ (B + 1) - m ^ B) + ((B : ℤ) * m ^ B + (m - B) * m ^ (B - 1))
            = 2 * m ^ (B + 1) - 2 * m ^ B + (m ^ (B + 2) - (2 * (k : ℤ) + 1) * m ^ (B + 1)) +
              ((2 * (k : ℤ) + 1) * m ^ B + m ^ B - m ^ (B + 1)) := by rw [hBterm, hsub]; ring
        _ = m ^ (B + 2 + 2 * 0) - 2 * ((k : ℤ) - ↑0) * (m ^ (B + 1 + 2 * 0) - m ^ (B + 2 * 0)) := by
            simp; ring
  | succ j ih =>
    rcases ih with ⟨iheval, ihM, ihR⟩
    set inner := mrPowOps j ++ [RMOp.M] ++ mrPowOps B ++ [RMOp.R] ++ mrPowOps j
    have hwrap : mrPowOps (j + 1) ++ [RMOp.M] ++ mrPowOps B ++ [RMOp.R] ++ mrPowOps (j + 1) =
        [RMOp.M, RMOp.R] ++ inner ++ [RMOp.M, RMOp.R] := by
      have hL : mrPowOps (j + 1) = [.M, .R] ++ mrPowOps j := mrPowOps_succ j
      have hR : mrPowOps (j + 1) = mrPowOps j ++ [.M, .R] := mrPowOps_succ_right j
      calc
        mrPowOps (j + 1) ++ [RMOp.M] ++ mrPowOps B ++ [RMOp.R] ++ mrPowOps (j + 1)
            = ([RMOp.M, RMOp.R] ++ mrPowOps j) ++ [RMOp.M] ++ mrPowOps B ++ [RMOp.R] ++
                (mrPowOps j ++ [RMOp.M, RMOp.R]) := by
              conv_lhs => rhs; rw [hR]
              conv_lhs => lhs; lhs; lhs; lhs; rw [hL]
        _ = [RMOp.M, RMOp.R] ++ inner ++ [RMOp.M, RMOp.R] := by
              simp [inner, List.append_assoc]
    obtain ⟨hcp, hM, hR⟩ := charPoly_MJRS inner
    rw [hwrap]
    refine ⟨?_, by rw [hM, ihM]; omega, by rw [hR, ihR]; omega⟩
    rw [hcp, ihM, ihR]
    simp only [map_add, map_sub, map_mul, map_pow, eval_mVar, eval_qVar]
    rw [iheval]
    have h1 : m ^ (B + 1 + 2 * j + 2) = m ^ (B + 1 + 2 * (j + 1)) := by
      rw [show B + 1 + 2 * j + 2 = B + 1 + 2 * (j + 1) by omega]
    have h2 : m ^ (B + 1 + 2 * j + 1) = m ^ (B + 2 * (j + 1)) := by
      rw [show B + 1 + 2 * j + 1 = B + 2 * (j + 1) by omega]
    have h3 : m * m * m ^ (B + 2 + 2 * j) = m ^ (B + 2 + 2 * (j + 1)) := by
      rw [show B + 2 + 2 * (j + 1) = (B + 2 + 2 * j) + 2 by omega, pow_add]; ring
    have h4 : m * m * m ^ (B + 1 + 2 * j) = m ^ (B + 1 + 2 * (j + 1)) := by
      rw [show B + 1 + 2 * (j + 1) = (B + 1 + 2 * j) + 2 by omega, pow_add]; ring
    have h5 : m * m * m ^ (B + 2 * j) = m ^ (B + 2 * (j + 1)) := by
      rw [show B + 2 * (j + 1) = (B + 2 * j) + 2 by omega, pow_add]; ring
    calc
      m ^ (B + 1 + 2 * j + 2) - m ^ (B + 1 + 2 * j + 1) +
          (m ^ (B + 1 + 2 * j + 2) - m ^ (B + 1 + 2 * j + 1)) +
          m * m * (m ^ (B + 2 + 2 * j) -
            2 * ((k : ℤ) - j) * (m ^ (B + 1 + 2 * j) - m ^ (B + 2 * j)))
          = 2 * m ^ (B + 1 + 2 * j + 2) - 2 * m ^ (B + 1 + 2 * j + 1) +
            m * m * m ^ (B + 2 + 2 * j) -
            2 * ((k : ℤ) - j) * (m * m * m ^ (B + 1 + 2 * j) - m * m * m ^ (B + 2 * j)) := by
            ring
      _ = m ^ (B + 2 + 2 * (j + 1)) -
          2 * ((k : ℤ) - ((j : ℤ) + 1)) * (m ^ (B + 1 + 2 * (j + 1)) - m ^ (B + 2 * (j + 1))) := by
          rw [h1, h2, h3, h4, h5]; ring

/-- Theorem 5.3: for `m ≥ 2` and `0 ≤ k ≤ (m - 1) / 2`, `(MR)^k M (MR)^B R (MR)^k (1)_m`
(`B = m^2 - (2k + 1) m`) is a non-square self-conjugate CMP of `m ^ (B + 2(k + 1))`. -/
theorem family3_selfConj_pow {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ (m - 1) / 2) :
    let B := m ^ 2 - (2 * k + 1) * m
    let μ := applyRM hm hm (family3Ops m k) (trivial m m)
    μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (B + 2 * (k + 1)) := by
  dsimp only
  set B := m ^ 2 - (2 * k + 1) * m
  have hle : (2 * k + 1) * m ≤ m ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right m (by omega)
  have hB : (B : ℤ) = (m : ℤ) ^ 2 - (2 * (k : ℤ) + 1) * m := by
    dsimp [B]; push_cast [hle]; ring
  have hrev : (family3Ops m k).reverse.map RMOp.swap = family3Ops m k := by
    rw [family3Ops]
    simp only [List.reverse_append, List.map_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, RMOp.swap_M, RMOp.swap_R,
      mrPowOps_reverse_swap, List.append_assoc]
  have hns : ¬ IsSquareCMP hm (applyRM hm hm (family3Ops m k) (trivial m m)) := by
    apply not_isSquareCMP_of_head?_eq_M hm
    cases k with
    | zero => simp [family3Ops]
    | succ k => simp [family3Ops, mrPowOps_succ]
  have heval := (eval_family3_inner (m : ℤ) k B hB (by exact_mod_cast hm) k).1
  rw [sub_self, mul_zero, zero_mul, sub_zero, show B + 2 + 2 * k = B + 2 * (k + 1) by omega]
    at heval
  exact ⟨eq_conjugate_of_reverse_map_swap hm hrev, hns,
    size_of_eval_eq hm (family3Ops m k) (B + 2 * (k + 1)) heval⟩

end FamiliesTwoAndThree

section FamilyFour

/-- The symmetric `8`-operator building block `M R^2 M R M^2 R`. -/
@[expose]
def word54 : List RMOp := [.M, .R, .R, .M, .R, .M, .M, .R]

/-- Definitional equation for `word54`. -/
theorem word54_def : word54 = [.M, .R, .R, .M, .R, .M, .M, .R] := rfl

/-- `r`-fold repetition `(M R^2 M R M^2 R)^r`. -/
@[expose]
def family4Pow : ℕ → List RMOp
  | 0 => []
  | r + 1 => word54 ++ family4Pow r

@[simp]
theorem family4Pow_zero : family4Pow 0 = [] := by rw [family4Pow]

@[simp]
theorem family4Pow_succ (r : ℕ) : family4Pow (r + 1) = word54 ++ family4Pow r := by
  rw [family4Pow]

@[simp]
theorem family4Pow_count_M (r : ℕ) : (family4Pow r).count .M = 4 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [family4Pow_succ, List.count_append, ih, show word54.count .M = 4 by rfl]; omega

@[simp]
theorem family4Pow_count_R (r : ℕ) : (family4Pow r).count .R = 4 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [family4Pow_succ, List.count_append, ih, show word54.count .R = 4 by rfl]; omega

private lemma word54_reverse_swap : word54.reverse.map RMOp.swap = word54 := rfl

private lemma family4Pow_add (a b : ℕ) :
    family4Pow (a + b) = family4Pow a ++ family4Pow b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, family4Pow_succ, family4Pow_succ, ih, List.append_assoc]

private lemma family4Pow_succ_right (r : ℕ) :
    family4Pow (r + 1) = family4Pow r ++ word54 := by
  rw [family4Pow_add]; simp

theorem family4Pow_reverse_swap (r : ℕ) :
    (family4Pow r).reverse.map RMOp.swap = family4Pow r := by
  induction r with
  | zero => simp
  | succ r ih =>
    conv_lhs => rw [family4Pow_succ]
    rw [List.reverse_append, List.map_append, ih, word54_reverse_swap, family4Pow_succ_right]

private lemma eval_charPoly_word54_append (m : ℤ) (tail : List RMOp) :
    MvPolynomial.eval ![m, m] (charPoly (word54 ++ tail)) =
      m ^ 4 * MvPolynomial.eval ![m, m] (charPoly tail) +
        2 * m ^ (tail.count .M + 5) - 2 * m ^ (tail.count .M + 3) := by
  dsimp only [word54]
  simp only [List.cons_append, List.nil_append, charPoly_cons_M, charPoly_cons_R,
    List.count_cons_self, List.count_cons_of_ne (by decide : RMOp.R ≠ .M),
    map_add, map_sub, map_mul, map_pow, eval_mVar, eval_qVar]
  ring_nf

/-- Closed-form diagonal evaluation of `charPoly (family4Pow r)` at `(m, m)`. -/
theorem eval_charPoly_family4Pow (m : ℤ) : ∀ r : ℕ,
    MvPolynomial.eval ![m, m] (charPoly (family4Pow r)) =
      if r = 0 then 1
      else 2 * (r : ℤ) * m ^ (4 * r + 1) + m ^ (4 * r) - 2 * (r : ℤ) * m ^ (4 * r - 1)
  | 0 => by simp
  | r + 1 => by
    have ih := eval_charPoly_family4Pow m r
    rw [family4Pow_succ, eval_charPoly_word54_append, family4Pow_count_M, ih]
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [one_ne_zero, ↓reduceIte, mul_zero, zero_add]; ring
    · have h1 : 4 * (r + 1) + 1 = 4 * r + 5 := by omega
      have h2 : 4 * (r + 1) = 4 * r + 4 := by omega
      have h3 : 4 * (r + 1) - 1 = 4 * r + 3 := by omega
      have ha1 : m ^ 4 * m ^ (4 * r + 1) = m ^ (4 * r + 5) := by rw [← pow_add]; congr 1; omega
      have ha2 : m ^ 4 * m ^ (4 * r) = m ^ (4 * r + 4) := by rw [← pow_add]; congr 1; omega
      have ha3 : m ^ 4 * m ^ (4 * r - 1) = m ^ (4 * r + 3) := by rw [← pow_add]; congr 1; omega
      simp only [hr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [h3, h1, h2]
      push_cast
      calc
        m ^ 4 * (2 * (r : ℤ) * m ^ (4 * r + 1) + m ^ (4 * r) - 2 * (r : ℤ) * m ^ (4 * r - 1)) +
            2 * m ^ (4 * r + 5) - 2 * m ^ (4 * r + 3)
            = 2 * (r : ℤ) * (m ^ 4 * m ^ (4 * r + 1)) + m ^ 4 * m ^ (4 * r) -
              2 * (r : ℤ) * (m ^ 4 * m ^ (4 * r - 1)) +
              2 * m ^ (4 * r + 5) - 2 * m ^ (4 * r + 3) := by ring
        _ = 2 * ((r : ℤ) + 1) * m ^ (4 * r + 5) + m ^ (4 * r + 4) -
            2 * ((r : ℤ) + 1) * m ^ (4 * r + 3) := by rw [ha1, ha2, ha3]; ring

/-- Lemma 5.4: for `m ≥ 2` and `k ≥ 1`, `(M R^2 M R M^2 R)^(k - 1)` has `4k - 4` operations each
of `M` and `R` and generates a self-conjugate CMP of
`2(k - 1) m^(4k - 3) + m^(4k - 4) - 2(k - 1) m^(4k - 5)`. -/
theorem lemma54_selfConj {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let ops := family4Pow (k - 1)
    let μ := applyRM hm hm ops (trivial m m)
    ops.count .M = 4 * k - 4 ∧ ops.count .R = 4 * k - 4 ∧
      μ = μ.conjugate ∧
      μ.size = 2 * (k - 1) * m ^ (4 * k - 3) + m ^ (4 * k - 4) -
        2 * (k - 1) * m ^ (4 * k - 5) := by
  dsimp only
  have hcM : (family4Pow (k - 1)).count .M = 4 * k - 4 := by rw [family4Pow_count_M]; omega
  have hcR : (family4Pow (k - 1)).count .R = 4 * k - 4 := by rw [family4Pow_count_R]; omega
  have hconj := eq_conjugate_of_reverse_map_swap hm (family4Pow_reverse_swap (k - 1))
  have hev := eval_charPoly hm hm (family4Pow (k - 1))
  rw [eval_charPoly_family4Pow] at hev
  refine ⟨hcM, hcR, hconj, ?_⟩
  rcases eq_or_ne (k - 1) 0 with hk1 | hk1
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    simp only [↓reduceIte] at hev
    have hsz : (applyRM hm hm (family4Pow (1 - 1)) (trivial m m)).size = 1 := by
      have heq1 : ((applyRM hm hm (family4Pow (1 - 1)) (trivial m m)).size : ℤ) = (1 : ℕ) :=
        hev.symm
      exact Int.ofNat.inj heq1
    rw [hsz]; simp
  · simp only [hk1, ↓reduceIte] at hev
    have h4k3 : 4 * (k - 1) + 1 = 4 * k - 3 := by omega
    have h4k4 : 4 * (k - 1) = 4 * k - 4 := by omega
    have h4k5 : 4 * (k - 1) - 1 = 4 * k - 5 := by omega
    rw [h4k5, h4k3, h4k4] at hev
    have hpow_le : m ^ (4 * k - 5) ≤ m ^ (4 * k - 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsub_le : 2 * (k - 1) * m ^ (4 * k - 5) ≤ 2 * (k - 1) * m ^ (4 * k - 3) +
        m ^ (4 * k - 4) :=
      le_trans (Nat.mul_le_mul_left _ hpow_le) (Nat.le_add_right _ _)
    have hZ : ((applyRM hm hm (family4Pow (k - 1)) (trivial m m)).size : ℤ) =
        ((2 * (k - 1) * m ^ (4 * k - 3) + m ^ (4 * k - 4) -
          2 * (k - 1) * m ^ (4 * k - 5) : ℕ) : ℤ) := by
      rw [← hev]; push_cast [hsub_le, hk]; ring
    exact Int.ofNat.inj hZ

/-- Corollary 5.5 (Family 4): if `m ≥ 2` is even, `(M R^2 M R M^2 R)^(m / 2) (1)_m` is a
non-square self-conjugate CMP of `m ^ (2 * (m + 1))`. -/
theorem cor55_even_selfConj_pow {m : ℕ} (hm : 2 ≤ m) (hme : Even m) :
    let μ := applyRM hm hm (family4Pow (m / 2)) (trivial m m)
    μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (2 * (m + 1)) := by
  obtain ⟨h, rfl⟩ := hme
  have hh : 1 ≤ h := by omega
  have h54 := lemma54_selfConj (m := h + h) (k := h + 1) hm (by omega)
  simp only [Nat.add_sub_cancel] at h54
  have heq : (h + h) / 2 = h := by omega
  have hns : ¬ IsSquareCMP hm (applyRM hm hm (family4Pow ((h + h) / 2))
      (trivial (h + h) (h + h))) := by
    apply not_isSquareCMP_of_head?_eq_M hm
    rw [show (h + h) / 2 = (h - 1) + 1 by omega, family4Pow_succ]
    rfl
  have hsz : (applyRM hm hm (family4Pow ((h + h) / 2)) (trivial (h + h) (h + h))).size =
      (h + h) ^ (2 * (h + h + 1)) := by
    rw [heq, h54.2.2.2]
    have hex1 : 4 * (h + 1) - 3 = 4 * h + 1 := by omega
    have hex2 : 4 * (h + 1) - 4 = 4 * h := by omega
    have hex3 : 4 * (h + 1) - 5 = 4 * h - 1 := by omega
    have hex4 : 2 * (h + h + 1) = 4 * h + 2 := by omega
    rw [hex1, hex2, hex3, hex4]
    have hm_pow : (h + h) ^ (4 * h + 1) = (h + h) ^ 2 * (h + h) ^ (4 * h - 1) := by
      rw [← pow_add]; congr 1; omega
    have hm_pow2 : (h + h) ^ (4 * h) = (h + h) * (h + h) ^ (4 * h - 1) := by
      have hexp : 4 * h = (4 * h - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ']
    have hm_pow2Z : (h + h : ℤ) ^ (4 * h) = (h + h : ℤ) * (h + h : ℤ) ^ (4 * h - 1) := by
      exact_mod_cast hm_pow2
    have hsub : 2 * h * (h + h) ^ (4 * h - 1) ≤
        2 * h * (h + h) ^ (4 * h + 1) + (h + h) ^ (4 * h) := by
      rw [hm_pow]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
        (Nat.le_add_right _ _)
    have h2h : (2 * (h : ℤ)) = (h + h : ℤ) := by ring
    have hmulZ : (h + h : ℤ) * (h + h : ℤ) ^ (4 * h + 1) = (h + h : ℤ) ^ (4 * h + 2) := by
      calc
        (h + h : ℤ) * (h + h : ℤ) ^ (4 * h + 1)
            = (h + h : ℤ) ^ 1 * (h + h : ℤ) ^ (4 * h + 1) := by rw [pow_one]
        _ = (h + h : ℤ) ^ (1 + (4 * h + 1)) := (pow_add _ _ _).symm
        _ = (h + h : ℤ) ^ (4 * h + 2) := by rw [show 1 + (4 * h + 1) = 4 * h + 2 by omega]
    have hZ : ((2 * h * (h + h) ^ (4 * h + 1) + (h + h) ^ (4 * h) -
        2 * h * (h + h) ^ (4 * h - 1) : ℕ) : ℤ) = (((h + h) ^ (4 * h + 2) : ℕ) : ℤ) := by
      push_cast [hsub]
      rw [h2h, hm_pow2Z, hmulZ]; ring
    exact Int.ofNat.inj hZ
  exact ⟨by rw [heq]; exact h54.2.2.1, hns, hsz⟩

end FamilyFour

end Papers.arxiv_2609_08799.ConjAryPartition
