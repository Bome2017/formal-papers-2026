module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.QRacah
public import Papers.arxiv_2608_04802.GeneralizedPowerBasis

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Askey--Wilson/$q$-Racah Connection Theorem and Partition-of-Unity Obstruction

This module proves the central Askey--Wilson/$q$-Racah connection theorem, its
rational continuation of the unity expansion across all of `BasisHypotheses`, Remark 5.4 on
standard truncation, and Proposition 3.1 on the partition-of-unity and
positivity obstructions (`\label{prop:obstruction}`, together with an explicit counterexample at
$n = 2, q = 1/2$ when $(ab; q)_n = 0$) under standard Lean axioms.

## Main declarations

* `connParams_identities`, `connNode_eq_qRacahNode`, `gaugedB_eq_qRacahB`, `gaugedD_eq_qRacahD`,
  `connEigenvalue_eq_qRacahEigenvalue`: parameter dictionary and standard truncation.
* `HypothesesH.step2_unnormConnA_recurrence`, `HypothesesH.step4_gauged_recurrence`,
  `gaugedMatrix`, `HypothesesH.gaugedMatrix_mulVec_qRacah`,
  `HypothesesH.linearIndependent_qRacahEigenvectors`, `HypothesesH.qRacahEigenbasis`: Steps 2--5.
* `HypothesesH.thm_explicit_connA`, `eval_qRacahPoly_connNode_eq_terminating4Phi3`,
  `HypothesesH.thm_explicit_expansion`, `HypothesesH.sum_piPrefactor_genPowerBernstein`,
  `BasisHypotheses.sum_piPrefactorContinued_genPowerBernstein`: Theorem 5.1.
* `qPochhammer_ba_pos_ab_neg`, `prop_obstruction_no_scalar_partition_of_unity`,
  `prop_obstruction_not_constant`, `prop_obstruction_const_counterexample`,
  `BasisHypotheses.prop_obstruction_unique_unity`, `prop_obstruction_sign_changing`:
  Proposition 3.1.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 3
* Section 5.3

## Formalization Notes

* Proposition 3.1(i): non-constancy of $S_n(\cdot; a, b)$ requires
  $(ab; q)_n \ne 0$ in addition to $(b/a; q)_n \ne (a/b; q)_n$; when $(ab; q)_n = 0$, both anchor
  values in Eq. (3.2) vanish simultaneously, and at $n = 2, q = 1/2$ with $ab = 2$ and
  $(a/b)^2 + 4(a/b) + 1 = 0$ we prove $S_2 = 0$ identically even though
  $(b/a; q)_2 \ne (a/b; q)_2$ (`prop_obstruction_const_counterexample`). Meanwhile, the failure of
  every common scalar multiple $c\,S_n = 1$ holds unconditionally
  (`prop_obstruction_no_scalar_partition_of_unity`), and non-constancy holds sharply once
  $(ab; q)_n \ne 0$ (`prop_obstruction_not_constant`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_04802

open Finset Polynomial

/-! ### 1. Connection Parameter Dictionary and Steps 2--4 -/

/-- Parameter dictionary identities:
$\alpha q = ad$, $\beta \delta q = ac$, $\gamma q = q^{-n}$ (standard truncation), and
$\alpha \beta q^{m+1} = abcd\,q^{m-1}$. -/
theorem connParams_identities {a b c d q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (n m : ℕ) :
    connAlpha a d q * q = a * d ∧
      connBeta b c q * connDelta a b * q = a * c ∧
      connGamma q n * q = q ^ (-(n : ℤ)) ∧
      connAlpha a d q * connBeta b c q * q ^ (m + 1) = a * b * c * d * q ^ ((m : ℤ) - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [connAlpha_def, div_mul_cancel₀ _ hq]
  · rw [connBeta_def, connDelta_def]; field_simp [hb, hq]
  · rw [connGamma_def, ← zpow_add_one₀ hq]; congr 1; omega
  · rw [connAlpha_def, connBeta_def, pow_succ, ← zpow_natCast q m, zpow_sub_one₀ hq m]
    field_simp [hq]

/-- Agreement of `connNode` with `Polynomial.qRacahNode`. -/
theorem connNode_eq_qRacahNode (a b q : ℂ) (n k : ℕ) :
    connNode a b q n k = qRacahNode (connGamma q n) (connDelta a b) q (k : ℤ) := by
  rw [connNode_def, qRacahNode_def]

/-- Agreement of `gaugedB` with `Polynomial.qRacahB` for `q ≠ 0`. -/
theorem gaugedB_eq_qRacahB {a b c d q : ℂ} (hq : q ≠ 0) (n k : ℕ) :
    gaugedB a b c d q n k =
      qRacahB (connAlpha a d q) (connBeta b c q) (connGamma q n) (connDelta a b) q (k : ℤ) := by
  have e1 : q ^ (k + 1) = q ^ ((k : ℤ) + 1) := by rw [← zpow_natCast]; push_cast; rfl
  have e2 : q ^ (2 * k + 1) = q ^ (2 * (k : ℤ) + 1) := by rw [← zpow_natCast]; push_cast; rfl
  have e3 : q ^ (2 * k + 2) = q ^ (2 * (k : ℤ) + 2) := by rw [← zpow_natCast]; push_cast; rfl
  have _ := hq
  rw [gaugedB_def, qRacahB_def, e1, e2, e3]

/-- Agreement of `gaugedD` with `Polynomial.qRacahD`. -/
theorem gaugedD_eq_qRacahD (a b c d q : ℂ) (n k : ℕ) :
    gaugedD a b c d q n k =
      qRacahD (connAlpha a d q) (connBeta b c q) (connGamma q n) (connDelta a b) q (k : ℤ) := by
  have e0 : q ^ k = q ^ (k : ℤ) := (zpow_natCast q k).symm
  have e1 : q ^ (2 * k) = q ^ (2 * (k : ℤ)) := by rw [← zpow_natCast]; push_cast; rfl
  have e2 : q ^ (2 * k + 1) = q ^ (2 * (k : ℤ) + 1) := by rw [← zpow_natCast]; push_cast; rfl
  rw [gaugedD_def, qRacahD_def, e0, e1, e2]
  ring

/-- Agreement of `connEigenvalue` with `Polynomial.qRacahEigenvalue` (`q ≠ 0`). -/
theorem connEigenvalue_eq_qRacahEigenvalue {a b c d q : ℂ} (hq : q ≠ 0) (m : ℕ) :
    connEigenvalue a b c d q m = qRacahEigenvalue (connAlpha a d q) (connBeta b c q) q m := by
  rw [connEigenvalue_eq_qRacah hq m, qRacahEigenvalue_def, ← zpow_natCast q (m + 1)]
  push_cast
  rfl

/-- Rescaled connection coefficient $\widehat{A}_k(n, m) = \binom{n}{k} A_k(n, m)$ expanding
$p_m$ in the unnormalized products $\Phi_k$. -/
noncomputable def HypothesesH.unnormConnA {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) (k m : ℕ) : ℂ :=
  (n.choose k : ℂ) * h.connA k m

/-- Definitional expansion of `HypothesesH.unnormConnA`. -/
theorem HypothesesH.unnormConnA_def {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) (k m : ℕ) :
    h.unnormConnA k m = (n.choose k : ℂ) * h.connA k m := by
  rfl

/-- Expansion $p_m = \sum_{k=0}^n \widehat{A}_k(n, m)\,\Phi_k$ for `m ≤ n`. -/
theorem HypothesesH.askeyWilsonPoly_eq_sum_unnormConnA {a b c d : ℂ} {q : ℝ} {n m : ℕ}
    (h : HypothesesH a b c d q n) (hm : m ≤ n) :
    askeyWilsonPoly a b c d (q : ℂ) m =
      ∑ k ∈ Finset.range (n + 1), h.unnormConnA k m • unnormGenPower a b (q : ℂ) n k := by
  rw [h.toBasisHypotheses.askeyWilsonPoly_eq_sum_connA c d hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h.unnormConnA_def, genPowerBernstein_eq_smul, smul_smul, mul_comm]

/-- **Step 2 difference equation**:
$\mathfrak{d}_{k+1}\widehat{A}_{k+1}(n, m) + \mathfrak{a}_k\widehat{A}_k(n, m) +
\mathfrak{b}_{k-1}\widehat{A}_{k-1}(n, m) = \lambda_m\,\widehat{A}_k(n, m)$ for `0 ≤ k, m ≤ n`. -/
theorem HypothesesH.step2_unnormConnA_recurrence {a b c d : ℂ} {q : ℝ} {n k m : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) (hm : m ≤ n) :
    (if k < n then bandD a b c d (q : ℂ) n (k + 1) * h.unnormConnA (k + 1) m else 0) +
        bandA a b c d (q : ℂ) n k * h.unnormConnA k m +
        (if 1 ≤ k then bandB a b c d (q : ℂ) n (k - 1) * h.unnormConnA (k - 1) m else 0) =
      connEigenvalue a b c d (q : ℂ) m * h.unnormConnA k m := by
  have heig := askeyWilsonOp_askeyWilsonPoly a b c d h.q_ne_zero m
    (fun r _ ↦ qPochhammer_q_ne_zero_of_Ioo h.hq_pos h.hq_lt_one r)
  have hexp := h.askeyWilsonPoly_eq_sum_unnormConnA hm
  have hL_lhs : askeyWilsonOp a b c d (q : ℂ) (askeyWilsonPoly a b c d (q : ℂ) m) =
      ∑ j ∈ Finset.range (n + 1),
        (connEigenvalue a b c d (q : ℂ) m * h.unnormConnA j m) •
          unnormGenPower a b (q : ℂ) n j := by
    rw [heig, hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, askeyWilsonEigenvalue_def, connEigenvalue_def]
  have hL_rhs : askeyWilsonOp a b c d (q : ℂ) (askeyWilsonPoly a b c d (q : ℂ) m) =
      ∑ j ∈ Finset.range (n + 1),
        ((if j < n then bandD a b c d (q : ℂ) n (j + 1) * h.unnormConnA (j + 1) m else 0) +
          bandA a b c d (q : ℂ) n j * h.unnormConnA j m +
          (if 1 ≤ j then bandB a b c d (q : ℂ) n (j - 1) * h.unnormConnA (j - 1) m else 0)) •
          unnormGenPower a b (q : ℂ) n j := by
    conv_lhs => rw [hexp, map_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        (askeyWilsonOp a b c d (q : ℂ)) (h.unnormConnA j m • unnormGenPower a b (q : ℂ) n j) =
          (h.unnormConnA j m * bandB a b c d (q : ℂ) n j) •
              (if j < n then unnormGenPower a b (q : ℂ) n (j + 1) else 0) +
            (bandA a b c d (q : ℂ) n j * h.unnormConnA j m) • unnormGenPower a b (q : ℂ) n j +
            (h.unnormConnA j m * bandD a b c d (q : ℂ) n j) •
              (if 1 ≤ j then unnormGenPower a b (q : ℂ) n (j - 1) else 0) := by
      intro j hj
      rw [map_smul, h.askeyWilsonOp_unnormGenPower (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
        smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        mul_comm (h.unnormConnA j m) (bandA _ _ _ _ _ _ _)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsumB :
        (∑ j ∈ Finset.range (n + 1),
          (h.unnormConnA j m * bandB a b c d (q : ℂ) n j) •
            (if j < n then unnormGenPower a b (q : ℂ) n (j + 1) else 0)) =
        ∑ j ∈ Finset.range (n + 1),
          (if 1 ≤ j then bandB a b c d (q : ℂ) n (j - 1) * h.unnormConnA (j - 1) m else 0) •
            unnormGenPower a b (q : ℂ) n j := by
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, smul_zero, add_zero]
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      simp [hjlt, Nat.le_add_left 1 j, mul_comm]
    have hsumD :
        (∑ j ∈ Finset.range (n + 1),
          (h.unnormConnA j m * bandD a b c d (q : ℂ) n j) •
            (if 1 ≤ j then unnormGenPower a b (q : ℂ) n (j - 1) else 0)) =
        ∑ j ∈ Finset.range (n + 1),
          (if j < n then bandD a b c d (q : ℂ) n (j + 1) * h.unnormConnA (j + 1) m else 0) •
            unnormGenPower a b (q : ℂ) n j := by
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte, smul_zero, add_zero]
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      simp [hjlt, Nat.le_add_left 1 j, mul_comm]
    rw [hsumB, hsumD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_smul, add_smul]
    abel
  let B_un := h.toBasisHypotheses.unnormGenPowerBasis
  let coeffL : ℕ → ℂ := fun j ↦
    (if j < n then bandD a b c d (q : ℂ) n (j + 1) * h.unnormConnA (j + 1) m else 0) +
      bandA a b c d (q : ℂ) n j * h.unnormConnA j m +
      (if 1 ≤ j then bandB a b c d (q : ℂ) n (j - 1) * h.unnormConnA (j - 1) m else 0)
  let coeffR : ℕ → ℂ := fun j ↦ connEigenvalue a b c d (q : ℂ) m * h.unnormConnA j m
  have heq_sub : ∑ i : Fin (n + 1), coeffL i.val • B_un i =
      ∑ i : Fin (n + 1), coeffR i.val • B_un i := by
    apply (Polynomial.degreeLE ℂ n).subtype_injective
    simp only [map_sum, map_smul, Submodule.coe_subtype, B_un,
      BasisHypotheses.coe_unnormGenPowerBasis_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ coeffL j • unnormGenPower a b (q : ℂ) n j),
      Fin.sum_univ_eq_sum_range (fun j ↦ coeffR j • unnormGenPower a b (q : ℂ) n j)]
    exact hL_rhs.symm.trans hL_lhs
  have hfun := Fintype.linearIndependent_iff.mp B_un.linearIndependent
    (fun i : Fin (n + 1) ↦ coeffL i.val - coeffR i.val)
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, heq_sub, sub_self])
  exact sub_eq_zero.mp (hfun ⟨k, Nat.lt_succ_of_le hk⟩)

/-- **Step 4 gauged $q$-Racah difference equation**:
for $y_k = \widehat{A}_k(n, m) / \widehat{c}_k$ (`0 ≤ k, m ≤ n`),
$B(k)\,y_{k+1} - (B(k) + D(k))\,y_k + D(k)\,y_{k-1} = \lambda_m\,y_k$. -/
theorem HypothesesH.step4_gauged_recurrence {a b c d : ℂ} {q : ℝ} {n k m : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) (hm : m ≤ n) :
    let y : ℕ → ℂ := fun j ↦ h.unnormConnA j m / gaugeSeq a b (q : ℂ) n j
    gaugedB a b c d (q : ℂ) n k * (if k < n then y (k + 1) else 0) -
        (gaugedB a b c d (q : ℂ) n k + gaugedD a b c d (q : ℂ) n k) * y k +
        gaugedD a b c d (q : ℂ) n k * (if 1 ≤ k then y (k - 1) else 0) =
      connEigenvalue a b c d (q : ℂ) m * y k := by
  intro y
  have hc_ne : gaugeSeq a b (q : ℂ) n k ≠ 0 := h.gaugeSeq_ne_zero hk
  have hrec := h.step2_unnormConnA_recurrence hk hm
  apply mul_left_cancel₀ hc_ne
  have hy_mul : ∀ j ≤ n, gaugeSeq a b (q : ℂ) n j * y j = h.unnormConnA j m :=
    fun j hj ↦ mul_div_cancel₀ _ (h.gaugeSeq_ne_zero hj)
  have hterm1 :
      gaugeSeq a b (q : ℂ) n k *
          (gaugedB a b c d (q : ℂ) n k * (if k < n then y (k + 1) else 0)) =
        if k < n then bandD a b c d (q : ℂ) n (k + 1) * h.unnormConnA (k + 1) m else 0 := by
    by_cases hkn : k < n
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hkn h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd hkn h'), ← prop_BD_gaugedB h hkn]
      calc
        gaugeSeq a b (q : ℂ) n k *
            (bandD a b c d (q : ℂ) n (k + 1) * gaugeRho a b (q : ℂ) n k * y (k + 1))
          = bandD a b c d (q : ℂ) n (k + 1) *
              ((gaugeSeq a b (q : ℂ) n k * gaugeRho a b (q : ℂ) n k) * y (k + 1)) := by ring
        _ = bandD a b c d (q : ℂ) n (k + 1) * h.unnormConnA (k + 1) m := by
            rw [← gaugeSeq_succ, hy_mul (k + 1) hkn]
    · have hkeq : k = n := by omega
      rw [hkeq]
      simp [gaugedB_self h.q_ne_zero n]
  have hterm2 :
      gaugeSeq a b (q : ℂ) n k *
          (-(gaugedB a b c d (q : ℂ) n k + gaugedD a b c d (q : ℂ) n k) * y k) =
        bandA a b c d (q : ℂ) n k * h.unnormConnA k m := by
    rw [← prop_diag h hk]
    calc
      gaugeSeq a b (q : ℂ) n k * (bandA a b c d (q : ℂ) n k * y k)
        = bandA a b c d (q : ℂ) n k * (gaugeSeq a b (q : ℂ) n k * y k) := by ring
      _ = bandA a b c d (q : ℂ) n k * h.unnormConnA k m := by rw [hy_mul k hk]
  have hterm3 :
      gaugeSeq a b (q : ℂ) n k *
          (gaugedD a b c d (q : ℂ) n k * (if 1 ≤ k then y (k - 1) else 0)) =
        if 1 ≤ k then bandB a b c d (q : ℂ) n (k - 1) * h.unnormConnA (k - 1) m else 0 := by
    by_cases hk1 : 1 ≤ k
    · have hkm1_lt : k - 1 < n := by omega
      have hsub : k - 1 + 1 = k := by omega
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hk1 h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd hk1 h'), ← prop_BD_gaugedD h hk1 hk]
      have hgs : gaugeSeq a b (q : ℂ) n k =
          gaugeSeq a b (q : ℂ) n (k - 1) * gaugeRho a b (q : ℂ) n (k - 1) := by
        conv_lhs => rw [← hsub]
        exact gaugeSeq_succ a b (q : ℂ) n (k - 1)
      have hrho : gaugeRho a b (q : ℂ) n (k - 1) ≠ 0 := h.gaugeRho_ne_zero hkm1_lt
      calc
        gaugeSeq a b (q : ℂ) n k *
            (bandB a b c d (q : ℂ) n (k - 1) / gaugeRho a b (q : ℂ) n (k - 1) * y (k - 1))
          = bandB a b c d (q : ℂ) n (k - 1) *
              (gaugeRho a b (q : ℂ) n (k - 1) / gaugeRho a b (q : ℂ) n (k - 1)) *
              (gaugeSeq a b (q : ℂ) n (k - 1) * y (k - 1)) := by
              rw [hgs]; ring
        _ = bandB a b c d (q : ℂ) n (k - 1) * h.unnormConnA (k - 1) m := by
              rw [div_self hrho, mul_one, hy_mul (k - 1) hkm1_lt.le]
    · have hk0 : k = 0 := by omega
      rw [hk0]
      simp [gaugedD_zero]
  have hrhs :
      gaugeSeq a b (q : ℂ) n k * (connEigenvalue a b c d (q : ℂ) m * y k) =
        connEigenvalue a b c d (q : ℂ) m * h.unnormConnA k m := by
    calc
      gaugeSeq a b (q : ℂ) n k * (connEigenvalue a b c d (q : ℂ) m * y k)
        = connEigenvalue a b c d (q : ℂ) m * (gaugeSeq a b (q : ℂ) n k * y k) := by ring
      _ = connEigenvalue a b c d (q : ℂ) m * h.unnormConnA k m := by rw [hy_mul k hk]
  linear_combination hterm1 + hterm2 + hterm3 + hrec - hrhs

/-! ### 2. Step 5 Spectral Resolution and Theorem 5.1 -/

/-- The $(n + 1) \times (n + 1)$ tridiagonal matrix $T$ of the gauged $q$-Racah operator
(`Step 5`). -/
noncomputable def gaugedMatrix (a b c d q : ℂ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun k j ↦
    if j.val = k.val + 1 then gaugedB a b c d q n k.val
    else if j.val = k.val then -(gaugedB a b c d q n k.val + gaugedD a b c d q n k.val)
    else if k.val = j.val + 1 then gaugedD a b c d q n k.val
    else 0

/-- Definitional entry of `gaugedMatrix`. -/
theorem gaugedMatrix_def (a b c d q : ℂ) (n : ℕ) (k j : Fin (n + 1)) :
    gaugedMatrix a b c d q n k j =
      if j.val = k.val + 1 then gaugedB a b c d q n k.val
      else if j.val = k.val then -(gaugedB a b c d q n k.val + gaugedD a b c d q n k.val)
      else if k.val = j.val + 1 then gaugedD a b c d q n k.val
      else 0 := by
  rfl

/-- Row evaluation of `gaugedMatrix.mulVec` (`q ≠ 0`). -/
theorem gaugedMatrix_mulVec_apply {a b c d q : ℂ} (hq : q ≠ 0) (n : ℕ)
    (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    (gaugedMatrix a b c d q n).mulVec v k =
      gaugedB a b c d q n k.val *
          (if hkn : k.val < n then v ⟨k.val + 1, Nat.succ_lt_succ hkn⟩ else 0) -
        (gaugedB a b c d q n k.val + gaugedD a b c d q n k.val) * v k +
        gaugedD a b c d q n k.val *
          (if hk1 : 1 ≤ k.val then v ⟨k.val - 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin (n + 1),
      gaugedMatrix a b c d q n k j * v j =
        (if j.val = k.val + 1 then gaugedB a b c d q n k.val * v j else 0) +
          (if j = k then -(gaugedB a b c d q n k.val + gaugedD a b c d q n k.val) * v j else 0) +
          (if k.val = j.val + 1 then gaugedD a b c d q n k.val * v j else 0) := by
    intro j
    rw [gaugedMatrix_def]
    have hj_iff : (j = k) ↔ (j.val = k.val) := ⟨congrArg Fin.val, Fin.ext⟩
    rw [ite_congr (propext hj_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases h1 : j.val = k.val + 1
    · have h2 : ¬ j.val = k.val := by omega
      have h3 : ¬ k.val = j.val + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h'),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1)]
      by_cases h2 : j.val = k.val
      · have h3 : ¬ k.val = j.val + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h2 h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd h2 h'),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2)]
        by_cases h3 : k.val = j.val + 1
        · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h3 h'),
            ite_eq_left_iff.mpr (fun h' ↦ absurd h3 h')]
          ring
        · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3),
            ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3)]
          ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin (n + 1),
      if j.val = k.val + 1 then gaugedB a b c d q n k.val * v j else 0) =
      gaugedB a b c d q n k.val *
        (if hkn : k.val < n then v ⟨k.val + 1, Nat.succ_lt_succ hkn⟩ else 0) := by
    by_cases hkn : k.val < n
    · simp only [hkn, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k.val + 1, Nat.succ_lt_succ hkn⟩
          (fun j _ hj ↦ ite_eq_right_iff.mpr (fun hv ↦ absurd (Fin.ext hv) hj))
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      have hval : (⟨k.val + 1, Nat.succ_lt_succ hkn⟩ : Fin (n + 1)).val = k.val + 1 := rfl
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hval h')]
    · simp only [hkn, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hv ↦ ?_
      have hjlt := j.isLt
      omega
  have hs2 : (∑ j : Fin (n + 1),
      if j = k then -(gaugedB a b c d q n k.val + gaugedD a b c d q n k.val) * v j else 0) =
      -(gaugedB a b c d q n k.val + gaugedD a b c d q n k.val) * v k := by
    simp
  have hs3 : (∑ j : Fin (n + 1),
      if k.val = j.val + 1 then gaugedD a b c d q n k.val * v j else 0) =
      gaugedD a b c d q n k.val *
        (if hk1 : 1 ≤ k.val then v ⟨k.val - 1, by omega⟩ else 0) := by
    by_cases hk1 : 1 ≤ k.val
    · simp only [hk1, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k.val - 1, by omega⟩
          (fun j _ hj ↦ ite_eq_right_iff.mpr (fun hv ↦ absurd (Fin.ext (by dsimp; omega)) hj))
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      have hval : k.val = (⟨k.val - 1, by omega⟩ : Fin (n + 1)).val + 1 := by dsimp; omega
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hval h')]
    · simp only [hk1, ↓reduceDIte, mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)
  have _ := hq
  rw [hs1, hs2, hs3]
  ring

/-- The `j`-th discrete $q$-Racah vector $(R_j(\mu(k)))_{k=0}^n$ on `Fin (n + 1)`. -/
noncomputable def qRacahEigenvector (a b c d q : ℂ) (n j : ℕ) : Fin (n + 1) → ℂ :=
  fun k ↦
    (qRacahPoly (connAlpha a d q) (connBeta b c q) (connGamma q n) (connDelta a b) q j).eval
      (connNode a b q n k.val)

/-- Entry formula for `qRacahEigenvector`. -/
theorem qRacahEigenvector_apply (a b c d q : ℂ) (n j : ℕ) (k : Fin (n + 1)) :
    qRacahEigenvector a b c d q n j k =
      (qRacahPoly (connAlpha a d q) (connBeta b c q) (connGamma q n) (connDelta a b) q j).eval
        (connNode a b q n k.val) := by
  rfl

/-- Origin value `qRacahEigenvector a b c d q n j 0 = 1` for `q ≠ 0`. -/
theorem qRacahEigenvector_zero {a b c d q : ℂ} (hq : q ≠ 0) (n j : ℕ) :
    qRacahEigenvector a b c d q n j ⟨0, Nat.succ_pos n⟩ = 1 := by
  rw [qRacahEigenvector_apply, connNode_eq_qRacahNode]
  exact eval_qRacahPoly_node_zero _ _ _ _ hq j

/-- **Step 5 eigenvector identity**: for `j ≤ n`, `qRacahEigenvector a b c d (q : ℂ) n j` is an
eigenvector of `gaugedMatrix a b c d (q : ℂ) n` with eigenvalue `connEigenvalue a b c d (q : ℂ) j`.
-/
theorem HypothesesH.gaugedMatrix_mulVec_qRacah {a b c d : ℂ} {q : ℝ} {n j : ℕ}
    (h : HypothesesH a b c d q n) (hj : j ≤ n) :
    (gaugedMatrix a b c d (q : ℂ) n).mulVec (qRacahEigenvector a b c d (q : ℂ) n j) =
      connEigenvalue a b c d (q : ℂ) j • qRacahEigenvector a b c d (q : ℂ) n j := by
  have hqc := h.q_ne_zero
  obtain ⟨hαq, hβδq, hγq, _⟩ := connParams_identities h.hb hqc n j
  have hqq : ∀ r ≤ j, TauCeti.qPochhammer (q : ℂ) (q : ℂ) r ≠ 0 :=
    fun r _ ↦ qPochhammer_q_ne_zero_of_Ioo h.hq_pos h.hq_lt_one r
  have haq : ∀ r ≤ j, TauCeti.qPochhammer (connAlpha a d (q : ℂ) * (q : ℂ)) (q : ℂ) r ≠ 0 := by
    intro r hr
    rw [hαq, TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro t ht
    have htn : t < n := lt_of_lt_of_le (Finset.mem_range.mp ht) (hr.trans hj)
    exact fun h0 ↦ h.had t htn (by
      rw [zpow_neg, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm)
  have hbdq : ∀ r ≤ j,
      TauCeti.qPochhammer (connBeta b c (q : ℂ) * connDelta a b * (q : ℂ)) (q : ℂ) r ≠ 0 := by
    intro r hr
    rw [hβδq, TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro t ht
    have htn : t < n := lt_of_lt_of_le (Finset.mem_range.mp ht) (hr.trans hj)
    exact fun h0 ↦ h.hac t htn (by
      rw [zpow_neg, zpow_natCast]
      exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm)
  have hgq : ∀ r ≤ j, TauCeti.qPochhammer (connGamma (q : ℂ) n * (q : ℂ)) (q : ℂ) r ≠ 0 := by
    intro r hr
    rw [hγq, TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro t ht
    have htn : t < n := lt_of_lt_of_le (Finset.mem_range.mp ht) (hr.trans hj)
    rw [← zpow_natCast (q : ℂ) t, ← zpow_add₀ hqc]
    intro h0
    have heq : q ^ (-(n : ℤ) + (t : ℤ)) = 1 := by
      have hc : (q : ℂ) ^ (-(n : ℤ) + (t : ℤ)) = 1 := (sub_eq_zero.mp h0).symm
      rw [← Complex.ofReal_zpow] at hc
      exact Complex.ofReal_injective hc
    have hexp := zpow_right_injective₀ h.hq_pos h.hq_lt_one.ne (heq.trans (zpow_zero q).symm)
    omega
  ext k
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hdenB := h.gaugedB_denom_ne_zero hk
  have hdenD := h.gaugedD_denom_ne_zero hk
  have hd0 : 1 - connGamma (q : ℂ) n * connDelta a b * (q : ℂ) ^ (2 * (k.val : ℤ)) ≠ 0 := by
    simpa [← zpow_natCast] using left_ne_zero_of_mul hdenD
  have hd1 : 1 - connGamma (q : ℂ) n * connDelta a b * (q : ℂ) ^ (2 * (k.val : ℤ) + 1) ≠ 0 := by
    have h' := left_ne_zero_of_mul hdenB
    rwa [← zpow_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'
  have hd2 : 1 - connGamma (q : ℂ) n * connDelta a b * (q : ℂ) ^ (2 * (k.val : ℤ) + 2) ≠ 0 := by
    have h' := right_ne_zero_of_mul hdenB
    rwa [← zpow_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
  have hdiff := secondOrderDiffOp_qRacahPoly
    (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ)) (connGamma (q : ℂ) n) (connDelta a b)
    hqc j hqq haq hbdq hgq (k.val : ℤ) hd0 hd1 hd2
  rw [Hypergeometric.secondOrderDiffOp_apply, ← gaugedB_eq_qRacahB hqc n k.val,
    ← gaugedD_eq_qRacahD a b c d (q : ℂ) n k.val, ← connEigenvalue_eq_qRacahEigenvalue hqc j]
    at hdiff
  rw [gaugedMatrix_mulVec_apply hqc n _ k, Pi.smul_apply, smul_eq_mul, qRacahEigenvector_apply,
    connNode_eq_qRacahNode]
  set f : ℤ → ℂ := fun y ↦
    (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
      (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) j).eval
      (qRacahNode (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) y)
  have hBp :
      gaugedB a b c d (q : ℂ) n k.val *
          (if hkn : k.val < n then
            qRacahEigenvector a b c d (q : ℂ) n j ⟨k.val + 1, Nat.succ_lt_succ hkn⟩ else 0) =
        gaugedB a b c d (q : ℂ) n k.val * f ((k.val : ℤ) + 1) := by
    by_cases hkn : k.val < n
    · simp only [hkn, ↓reduceDIte]
      rw [qRacahEigenvector_apply, connNode_eq_qRacahNode]
      simp [f]
    · have hkeq : k.val = n := by omega
      simp only [hkn, ↓reduceDIte]
      rw [hkeq, gaugedB_self hqc n, zero_mul, zero_mul]
  have hDm :
      gaugedD a b c d (q : ℂ) n k.val *
          (if hk1 : 1 ≤ k.val then
            qRacahEigenvector a b c d (q : ℂ) n j ⟨k.val - 1, by omega⟩ else 0) =
        gaugedD a b c d (q : ℂ) n k.val * f ((k.val : ℤ) - 1) := by
    by_cases hk1 : 1 ≤ k.val
    · simp only [hk1, ↓reduceDIte]
      rw [qRacahEigenvector_apply, connNode_eq_qRacahNode]
      have hcast : ((k.val - 1 : ℕ) : ℤ) = (k.val : ℤ) - 1 := Int.ofNat_sub hk1
      simp [f, hcast]
    · have hk0 : k.val = 0 := by omega
      simp only [hk1, ↓reduceDIte]
      rw [hk0, gaugedD_zero, zero_mul, zero_mul]
  rw [hBp, hDm]
  change gaugedB a b c d (q : ℂ) n k.val * f ((k.val : ℤ) + 1) -
      (gaugedB a b c d (q : ℂ) n k.val + gaugedD a b c d (q : ℂ) n k.val) * f (k.val : ℤ) +
      gaugedD a b c d (q : ℂ) n k.val * f ((k.val : ℤ) - 1) =
    connEigenvalue a b c d (q : ℂ) j * f (k.val : ℤ)
  linear_combination hdiff

/-- Linear independence of the `n + 1` discrete $q$-Racah eigenvectors (`Step 5`). -/
theorem HypothesesH.linearIndependent_qRacahEigenvectors {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) :
    LinearIndependent ℂ (fun j : Fin (n + 1) ↦ qRacahEigenvector a b c d (q : ℂ) n j.val) := by
  rw [Fintype.linearIndependent_iff]
  suffices hsub : ∀ s : Finset (Fin (n + 1)), ∀ μ : Fin (n + 1) → ℂ,
      ∑ j ∈ s, μ j • qRacahEigenvector a b c d (q : ℂ) n j.val = 0 → ∀ j ∈ s, μ j = 0 from
    fun μ hμ j ↦ hsub Finset.univ μ hμ j (Finset.mem_univ j)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ hj; exact absurd hj (Finset.notMem_empty _)
  | @insert i s hi ih =>
    intro μ hsum
    let T := (gaugedMatrix a b c d (q : ℂ) n).mulVecLin
    have hT0 : T (∑ j ∈ insert i s, μ j • qRacahEigenvector a b c d (q : ℂ) n j.val) = 0 := by
      rw [hsum, map_zero]
    rw [map_sum] at hT0
    have hT_term : ∀ j : Fin (n + 1),
        T (μ j • qRacahEigenvector a b c d (q : ℂ) n j.val) =
          (connEigenvalue a b c d (q : ℂ) j.val * μ j) •
            qRacahEigenvector a b c d (q : ℂ) n j.val := fun j ↦ by
      rw [map_smul]
      change μ j • (gaugedMatrix a b c d (q : ℂ) n).mulVec _ = _
      rw [h.gaugedMatrix_mulVec_qRacah (Nat.lt_succ_iff.mp j.isLt), smul_smul, mul_comm]
    simp_rw [hT_term] at hT0
    have hcomb : ∑ j ∈ s,
        ((connEigenvalue a b c d (q : ℂ) j.val - connEigenvalue a b c d (q : ℂ) i.val) * μ j) •
          qRacahEigenvector a b c d (q : ℂ) n j.val = 0 := by
      have h1 : T (∑ j ∈ insert i s, μ j • qRacahEigenvector a b c d (q : ℂ) n j.val) -
          connEigenvalue a b c d (q : ℂ) i.val •
            ∑ j ∈ insert i s, μ j • qRacahEigenvector a b c d (q : ℂ) n j.val = 0 := by
        rw [hsum, map_zero, smul_zero, sub_self]
      rw [map_sum] at h1
      simp_rw [hT_term] at h1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi] at h1
      have hhead : (connEigenvalue a b c d (q : ℂ) i.val * μ i) •
            qRacahEigenvector a b c d (q : ℂ) n i.val -
          connEigenvalue a b c d (q : ℂ) i.val • μ i •
            qRacahEigenvector a b c d (q : ℂ) n i.val = 0 := by
        rw [smul_smul, sub_self]
      rw [hhead, zero_add] at h1
      convert h1 using 2 with j
      rw [smul_smul, sub_mul, sub_smul]
    have hs_zero : ∀ j ∈ s, μ j = 0 := by
      intro j hj
      have hmul0 := ih _ hcomb j hj
      have hne_val : j.val ≠ i.val := fun hv ↦ hi (Fin.ext hv ▸ hj)
      have hne_eig : connEigenvalue a b c d (q : ℂ) j.val -
          connEigenvalue a b c d (q : ℂ) i.val ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hne_val
          (h.injOn_connEigenvalue (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp i.isLt) heq)
      exact (mul_eq_zero.mp hmul0).resolve_left hne_eig
    have hi_zero : μ i = 0 := by
      rw [Finset.sum_insert hi,
        Finset.sum_eq_zero (fun j hj ↦ by rw [hs_zero j hj, zero_smul]), add_zero] at hsum
      have hev := congrFun hsum ⟨0, Nat.succ_pos n⟩
      rw [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, qRacahEigenvector_zero h.q_ne_zero,
        mul_one] at hev
      exact hev
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact hi_zero
    · exact hs_zero j hjs

/-- The discrete $q$-Racah eigenvectors form a `ℂ`-basis of `Fin (n + 1) → ℂ` (`Step 5`). -/
noncomputable def HypothesesH.qRacahEigenbasis {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) :
    Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank h.linearIndependent_qRacahEigenvectors
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])

/-- The `j`-th basis vector of `HypothesesH.qRacahEigenbasis` is `qRacahEigenvector`. -/
@[simp]
theorem HypothesesH.qRacahEigenbasis_apply {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) (j : Fin (n + 1)) :
    h.qRacahEigenbasis j = qRacahEigenvector a b c d (q : ℂ) n j.val := by
  simp [HypothesesH.qRacahEigenbasis]

/-- One-dimensionality of every eigenspace of `gaugedMatrix` (`Step 5`): if `T y = λ_m y`
(`m ≤ n`), then `y = y 0 • qRacahEigenvector a b c d (q : ℂ) n m`. -/
theorem HypothesesH.eq_smul_qRacahEigenvector_of_mulVec {a b c d : ℂ} {q : ℝ} {n m : ℕ}
    (h : HypothesesH a b c d q n) (hm : m ≤ n) {y : Fin (n + 1) → ℂ}
    (hy : (gaugedMatrix a b c d (q : ℂ) n).mulVec y = connEigenvalue a b c d (q : ℂ) m • y) :
    y = y ⟨0, Nat.succ_pos n⟩ • qRacahEigenvector a b c d (q : ℂ) n m := by
  let B := h.qRacahEigenbasis
  have hB_apply : ∀ j : Fin (n + 1), B j = qRacahEigenvector a b c d (q : ℂ) n j.val := by
    intro j; simp [B, HypothesesH.qRacahEigenbasis]
  let coeff : Fin (n + 1) → ℂ := B.repr y
  have hy_sum : ∑ j : Fin (n + 1), coeff j • qRacahEigenvector a b c d (q : ℂ) n j.val = y := by
    simpa only [coeff, hB_apply] using B.sum_repr y
  let T := (gaugedMatrix a b c d (q : ℂ) n).mulVecLin
  have hT_diff : T y - connEigenvalue a b c d (q : ℂ) m • y = 0 := sub_eq_zero.mpr hy
  rw [← hy_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hT_diff
  have hterm : ∀ j : Fin (n + 1),
      T (coeff j • qRacahEigenvector a b c d (q : ℂ) n j.val) -
          connEigenvalue a b c d (q : ℂ) m • coeff j •
            qRacahEigenvector a b c d (q : ℂ) n j.val =
        ((connEigenvalue a b c d (q : ℂ) j.val - connEigenvalue a b c d (q : ℂ) m) * coeff j) •
          B j := by
    intro j
    rw [map_smul, hB_apply]
    change coeff j • (gaugedMatrix a b c d (q : ℂ) n).mulVec _ - _ = _
    rw [h.gaugedMatrix_mulVec_qRacah (Nat.lt_succ_iff.mp j.isLt), smul_smul, smul_smul,
      ← sub_smul]
    congr 1; ring
  simp_rw [hterm] at hT_diff
  have hd0 := Fintype.linearIndependent_iff.mp B.linearIndependent _ hT_diff
  let mFin : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hd_other : ∀ j : Fin (n + 1), j ≠ mFin → coeff j = 0 := by
    intro j hjm
    have hne_val : j.val ≠ m := fun hv ↦ hjm (Fin.ext hv)
    have hne_eig : connEigenvalue a b c d (q : ℂ) j.val -
        connEigenvalue a b c d (q : ℂ) m ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hne_val
        (h.injOn_connEigenvalue (Nat.lt_succ_iff.mp j.isLt) hm heq)
    exact (mul_eq_zero.mp (hd0 j)).resolve_left hne_eig
  rw [Finset.sum_eq_single mFin (fun j _ hjm ↦ by rw [hd_other j hjm, zero_smul])
      (fun hm' ↦ absurd (Finset.mem_univ mFin) hm')] at hy_sum
  have hd_m : coeff mFin = y ⟨0, Nat.succ_pos n⟩ := by
    have hev := congrFun hy_sum ⟨0, Nat.succ_pos n⟩
    rw [Pi.smul_apply, smul_eq_mul, qRacahEigenvector_zero h.q_ne_zero, mul_one] at hev
    exact hev
  exact hy_sum.symm.trans (by rw [hd_m])

/-- **Theorem 5.1**:
under `HypothesesH`, for all `0 ≤ k, m ≤ n`,
$A_k(n, m) = \pi_{n,k}\,\omega_{n,m}\,R_m(\mu(k); \alpha, \beta, \gamma, \delta \mid q)$. -/
theorem HypothesesH.thm_explicit_connA {a b c d : ℂ} {q : ℝ} {n k m : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) (hm : m ≤ n) :
    h.connA k m =
      piPrefactor a b (q : ℂ) n k * omegaPrefactor a b c d (q : ℂ) m *
        (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
          (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval (connNode a b (q : ℂ) n k) := by
  let y : Fin (n + 1) → ℂ := fun j ↦ h.unnormConnA j.val m / gaugeSeq a b (q : ℂ) n j.val
  have hy_mulVec : (gaugedMatrix a b c d (q : ℂ) n).mulVec y =
      connEigenvalue a b c d (q : ℂ) m • y := by
    ext j
    have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
    have hst := h.step4_gauged_recurrence (k := j.val) hj hm
    dsimp only at hst
    rw [gaugedMatrix_mulVec_apply h.q_ne_zero n y j, Pi.smul_apply, smul_eq_mul]
    have hp : (if hjn : j.val < n then y ⟨j.val + 1, Nat.succ_lt_succ hjn⟩ else 0) =
        if j.val < n then h.unnormConnA (j.val + 1) m / gaugeSeq a b (q : ℂ) n (j.val + 1)
        else 0 := by
      by_cases hjn : j.val < n <;> simp [hjn, y]
    have hm1 : (if hj1 : 1 ≤ j.val then y ⟨j.val - 1, by omega⟩ else 0) =
        if 1 ≤ j.val then h.unnormConnA (j.val - 1) m / gaugeSeq a b (q : ℂ) n (j.val - 1)
        else 0 := by
      by_cases hj1 : 1 ≤ j.val <;> simp [hj1, y]
    rw [hp, hm1]
    exact hst
  have hy_eq := congrFun (h.eq_smul_qRacahEigenvector_of_mulVec hm hy_mulVec)
    ⟨k, Nat.lt_succ_of_le hk⟩
  simp only [Pi.smul_apply, smul_eq_mul, y, gaugeSeq_zero, div_one, qRacahEigenvector_apply]
    at hy_eq
  have hunnorm : h.unnormConnA k m =
      h.unnormConnA 0 m * gaugeSeq a b (q : ℂ) n k *
        (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
          (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval (connNode a b (q : ℂ) n k) := by
    have hmul := congrArg (gaugeSeq a b (q : ℂ) n k * ·) hy_eq
    rw [mul_div_cancel₀ _ (h.gaugeSeq_ne_zero hk)] at hmul
    linear_combination hmul
  have hanchor :
      h.unnormConnA 0 m *
          (TauCeti.qPochhammer (a * b) (q : ℂ) n * TauCeti.qPochhammer (b / a) (q : ℂ) n) =
        omegaPrefactor a b c d (q : ℂ) m := by
    have hev := congrArg (fun P : ℂ[X] ↦ P.eval (joukowsky a))
      (h.askeyWilsonPoly_eq_sum_unnormConnA hm)
    rw [joukowsky_def, eval_askeyWilsonPoly_anchor h.ha b c d (q : ℂ) m, ← omegaPrefactor_def,
      eval_finsetSum,
      Finset.sum_eq_single 0
        (fun j _ hj0 ↦ by
          rw [eval_smul, smul_eq_mul, ← joukowsky_def,
            eval_unnormGenPower_anchor_left h.ha b (q : ℂ) n j,
            ite_eq_right_iff.mpr (fun h' ↦ absurd h' hj0), mul_zero])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)] at hev
    rw [eval_smul, smul_eq_mul, ← joukowsky_def,
      eval_unnormGenPower_anchor_left h.ha b (q : ℂ) n 0] at hev
    simpa using hev.symm
  rw [prop_telescope h hk] at hunnorm
  have hprod :
      h.unnormConnA 0 m *
          (TauCeti.qPochhammer (a * b) (q : ℂ) n * TauCeti.qPochhammer (b / a) (q : ℂ) n *
            (n.choose k : ℂ) * piPrefactor a b (q : ℂ) n k) =
        (n.choose k : ℂ) * (piPrefactor a b (q : ℂ) n k * omegaPrefactor a b c d (q : ℂ) m) := by
    calc
      h.unnormConnA 0 m *
          (TauCeti.qPochhammer (a * b) (q : ℂ) n * TauCeti.qPochhammer (b / a) (q : ℂ) n *
            (n.choose k : ℂ) * piPrefactor a b (q : ℂ) n k)
        = (h.unnormConnA 0 m *
            (TauCeti.qPochhammer (a * b) (q : ℂ) n * TauCeti.qPochhammer (b / a) (q : ℂ) n)) *
          (n.choose k : ℂ) * piPrefactor a b (q : ℂ) n k := by ring
      _ = (n.choose k : ℂ) *
          (piPrefactor a b (q : ℂ) n k * omegaPrefactor a b c d (q : ℂ) m) := by
          rw [hanchor]; ring
  rw [hprod, h.unnormConnA_def, mul_assoc] at hunnorm
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne') hunnorm

/-- Hypergeometric ${}_4\phi_3$ form of $R_m(\mu(k); \alpha, \beta, \gamma, \delta \mid q)$
(`\label{eq:explicit}` second line). -/
theorem eval_qRacahPoly_connNode_eq_terminating4Phi3 {a b c d q : ℂ}
    (hb : b ≠ 0) (hq : q ≠ 0) (n k m : ℕ) :
    (qRacahPoly (connAlpha a d q) (connBeta b c q)
        (connGamma q n) (connDelta a b) q m).eval (connNode a b q n k) =
      Hypergeometric.terminating4Phi3 m (a * b * c * d * q ^ ((m : ℤ) - 1))
        (q ^ (-(k : ℤ))) ((a / b) * q ^ ((k : ℤ) - (n : ℤ)))
        (a * d) (a * c) (q ^ (-(n : ℤ))) q q := by
  obtain ⟨hαq, hβδq, hγq, hαβ⟩ := connParams_identities hb hq n m
  have hgd : connGamma q n * connDelta a b * q ^ ((k : ℤ) + 1) =
      (a / b) * q ^ ((k : ℤ) - (n : ℤ)) := by
    rw [connGamma_def, connDelta_def, mul_comm (q ^ _) (a / b), mul_assoc, ← zpow_add₀ hq]
    congr 2; omega
  rw [connNode_eq_qRacahNode, eval_qRacahPoly_node _ _ _ _ hq m (k : ℤ), hαβ, hgd, hαq, hβδq, hγq]

/-- Full polynomial connection expansion of Theorem 5.1. -/
theorem HypothesesH.thm_explicit_expansion {a b c d : ℂ} {q : ℝ} {n m : ℕ}
    (h : HypothesesH a b c d q n) (hm : m ≤ n) :
    askeyWilsonPoly a b c d (q : ℂ) m =
      ∑ k ∈ Finset.range (n + 1),
        (piPrefactor a b (q : ℂ) n k * omegaPrefactor a b c d (q : ℂ) m *
          (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
            (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval
            (connNode a b (q : ℂ) n k)) •
          genPowerBernstein a b (q : ℂ) n k := by
  rw [h.toBasisHypotheses.askeyWilsonPoly_eq_sum_connA c d hm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact congrArg (· • genPowerBernstein a b (q : ℂ) n k)
    (h.thm_explicit_connA (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hm)

/-- Unity expansion $1 = \sum_{k=0}^n \pi_{n,k}\,\widetilde{\mathcal{B}}^n_k$ (`m = 0` case of
Theorem 5.1 under `HypothesesH`). -/
theorem HypothesesH.sum_piPrefactor_genPowerBernstein {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) :
    ∑ k ∈ Finset.range (n + 1),
      piPrefactor a b (q : ℂ) n k • genPowerBernstein a b (q : ℂ) n k = 1 := by
  have h0 := h.thm_explicit_expansion (Nat.zero_le n)
  simpa [askeyWilsonPoly_zero, omegaPrefactor_zero, qRacahPoly_zero] using h0.symm

private noncomputable def piDenomPolyB (a q : ℂ) (n k : ℕ) : ℂ[X] :=
  C (n.choose k : ℂ) *
    (∏ j ∈ Finset.range n, (1 - C (a * q ^ j) * X)) *
    (∏ j ∈ Finset.range k, (1 - C (a⁻¹ * q ^ ((n : ℤ) - (k : ℤ)) * (q⁻¹) ^ j) * X)) *
    (∏ j ∈ Finset.range (n - k), (1 - C (a⁻¹ * q ^ (-(k : ℤ)) * q ^ j) * X))

private lemma eval_piDenomPolyB (a b q : ℂ) (n k : ℕ) :
    (piDenomPolyB a q n k).eval b =
      (n.choose k : ℂ) * TauCeti.qPochhammer (a * b) q n *
        TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
        TauCeti.qPochhammer (b / a * q ^ (-(k : ℤ))) q (n - k) := by
  rw [piDenomPolyB]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X, TauCeti.qPochhammer_def]
  congr 1
  · congr 1
    · congr 1
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    · refine Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
  · refine Finset.prod_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring

private noncomputable def genPowerPolyB (a q x : ℂ) (n k : ℕ) : ℂ[X] :=
  C ((n.choose k : ℂ) * (askeyWilsonMonomial a q k).eval x) *
    ∏ j ∈ Finset.range (n - k), (1 + C (q ^ (2 * j)) * X ^ 2 - C (2 * q ^ j * x) * X)

private lemma eval_genPowerPolyB (a b q x : ℂ) (n k : ℕ) :
    (genPowerPolyB a q x n k).eval b = (genPowerBernstein a b q n k).eval x := by
  rw [genPowerPolyB, genPowerBernstein_def, unnormGenPower_def, eval_mul, eval_mul, eval_C,
    eval_C, eval_mul, eval_prod, askeyWilsonMonomial_def b q (n - k), eval_prod, mul_assoc]
  refine congrArg ((n.choose k : ℂ) * ·)
    (congrArg ((askeyWilsonMonomial a q k).eval x * ·) (Finset.prod_congr rfl fun j _ ↦ ?_))
  simp only [eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- **Rational continuation of the unity expansion across all of `BasisHypotheses`**
(`Theorem 5.1` & `Proposition 3.1(ii)`):
$1 = \sum_{k=0}^n \pi_{n,k}^{\mathrm{cont}}\,\widetilde{\mathcal{B}}^n_k(\cdot; a, b \mid q)$
whenever `BasisHypotheses a b q n` holds. -/
theorem BasisHypotheses.sum_piPrefactorContinued_genPowerBernstein {a b : ℂ} {q : ℝ} {n : ℕ}
    (hb : BasisHypotheses a b q n) :
    ∑ k ∈ Finset.range (n + 1),
      piPrefactorContinued a b (q : ℂ) n k • genPowerBernstein a b (q : ℂ) n k = 1 := by
  apply Polynomial.funext
  intro x
  rw [eval_one, eval_finsetSum]
  let D_all : ℂ[X] := ∏ k ∈ Finset.range (n + 1), piDenomPolyB a (q : ℂ) n k
  let P_sum : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((-1 : ℂ) ^ k * (q : ℂ) ^ (-(k.choose 2 : ℤ)) * a⁻¹ ^ k * QAnalogue.qBinom (q : ℂ) n k) *
      X ^ k * genPowerPolyB a (q : ℂ) x n k *
      (∏ j ∈ (Finset.range (n + 1)).erase k, piDenomPolyB a (q : ℂ) n j)
  have hP_eval : ∀ b' : ℂ, (∀ k ≤ n, (piDenomPolyB a (q : ℂ) n k).eval b' ≠ 0) →
      P_sum.eval b' = D_all.eval b' *
        (∑ k ∈ Finset.range (n + 1),
          piPrefactorContinued a b' (q : ℂ) n k *
            (genPowerBernstein a b' (q : ℂ) n k).eval x) := by
    intro b' hb'_ne
    rw [Finset.mul_sum]
    simp only [P_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hD_split : D_all.eval b' = (piDenomPolyB a (q : ℂ) n k).eval b' *
        (∏ j ∈ (Finset.range (n + 1)).erase k, (piDenomPolyB a (q : ℂ) n j).eval b') := by
      dsimp only [D_all]
      rw [eval_prod, ← Finset.mul_prod_erase _ _ hk]
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_prod, eval_genPowerPolyB]
    rw [hD_split, piPrefactorContinued_def, ← eval_piDenomPolyB a b' (q : ℂ) n k,
      div_eq_mul_inv (b' : ℂ) a, mul_pow]
    have hdk := hb'_ne k hkle
    field_simp [hdk]
  have hpoly_eq : P_sum = D_all := by
    refine Polynomial.eq_of_infinite_eval_eq P_sum D_all ?_
    have hq0 : 0 < q := hb.hq_pos
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hb.ha
    let δ : ℝ := min (1 / 2) (min (1 / (‖a‖ + 1)) (‖a‖ * q ^ (n + 2)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    let cr : ℝ := min (1 / 2) (q ^ (2 * n + 1) / ((‖a‖ + 1) * (δ + 1)))
    have hcr_pos : 0 < cr := lt_min (by norm_num) (by positivity)
    let c₀ : ℂ := (cr : ℂ)
    have hc₀_ne : c₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hcr_pos.ne'
    have hinf : ((fun t : ℝ ↦ (t : ℂ)) '' Set.Ioo 0 δ).Infinite :=
      (Set.Ioo_infinite hδ_pos).image (fun _ _ _ _ h ↦ Complex.ofReal_injective h)
    refine hinf.mono ?_
    rintro b' ⟨t, ht, rfl⟩
    have ht_lt_half : t < 1 / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_lt_inv : t < 1 / (‖a‖ + 1) :=
      lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))
    have ht_lt_aq : t < ‖a‖ * q ^ (n + 2) :=
      lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hnorm_t : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    have hnorm_c : ‖c₀‖ = cr := by rw [Complex.norm_real, Real.norm_of_nonneg hcr_pos.le]
    have hcr_le : cr ≤ q ^ (2 * n + 1) / ((‖a‖ + 1) * (δ + 1)) := min_le_right _ _
    have hcr_le_half : cr ≤ 1 / 2 := min_le_left _ _
    have hnorm_lt_one_ne_zpow : ∀ {w : ℂ}, ‖w‖ < 1 → ∀ m : ℕ, w ≠ (q : ℂ) ^ (-(m : ℤ)) := by
      intro w hw m heq
      have hn : ‖w‖ = q ^ (-(m : ℤ)) := by
        rw [heq, ← Complex.ofReal_zpow, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg hq0.le _)]
      have hge : 1 ≤ q ^ (-(m : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact (one_le_inv₀ (pow_pos hq0 m)).mpr (pow_le_one₀ hq0.le hb.hq_lt_one.le)
      linarith
    have hac_lt : ‖a‖ * cr < q ^ (2 * n + 1) := by
      have h1 : ‖a‖ * cr ≤ ‖a‖ * (q ^ (2 * n + 1) / ((‖a‖ + 1) * (δ + 1))) :=
        mul_le_mul_of_nonneg_left hcr_le (norm_nonneg a)
      have h2 : ‖a‖ * (q ^ (2 * n + 1) / ((‖a‖ + 1) * (δ + 1))) < q ^ (2 * n + 1) := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        have hlt_den : ‖a‖ < (‖a‖ + 1) * (δ + 1) := by nlinarith [norm_nonneg a, hδ_pos]
        have hqpos : 0 < q ^ (2 * n + 1) := pow_pos hq0 _
        calc
          ‖a‖ * q ^ (2 * n + 1) < ((‖a‖ + 1) * (δ + 1)) * q ^ (2 * n + 1) :=
            mul_lt_mul_of_pos_right hlt_den hqpos
          _ = q ^ (2 * n + 1) * ((‖a‖ + 1) * (δ + 1)) := mul_comm _ _
      exact h1.trans_lt h2
    have hH : HypothesesH a (t : ℂ) c₀ c₀ q n := by
      refine ⟨hq0, hb.hq_lt_one, hb.ha, Complex.ofReal_ne_zero.mpr ht.1.ne', hc₀_ne, hc₀_ne,
        ?_, ?_, hb.ha_sq, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj1 _ heq
        have hn1 : ‖a / (t : ℂ)‖ = ‖(q : ℂ) ^ j‖ := congrArg norm heq
        rw [norm_div, hnorm_t, ← Complex.ofReal_zpow, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg hq0.le j)] at hn1
        have hgt : q ^ (-(n : ℤ) - 2) < ‖a‖ / t := by
          rw [lt_div_iff₀ ht.1, show -(n : ℤ) - 2 = -((n + 2 : ℕ) : ℤ) by omega,
            zpow_neg, zpow_natCast]
          have hqpos : 0 < q ^ (n + 2) := pow_pos hq0 (n + 2)
          exact (inv_mul_lt_iff₀ hqpos).mpr (by linarith [ht_lt_aq])
        have hle_j : q ^ j ≤ q ^ (-(n : ℤ) - 2) * q := by
          rw [← zpow_add_one₀ hq0.ne', show -(n : ℤ) - 2 + 1 = -(n : ℤ) - 1 by omega]
          exact zpow_le_zpow_right_of_le_one₀ hq0 hb.hq_lt_one.le hj1
        have hlt_j : q ^ j < q ^ (-(n : ℤ) - 2) := by
          have hp : 0 < q ^ (-(n : ℤ) - 2) := zpow_pos hq0 _
          nlinarith [hb.hq_lt_one]
        linarith
      · intro m _
        refine hnorm_lt_one_ne_zpow ?_ m
        rw [norm_mul, hnorm_t]
        have : ‖a‖ * t ≤ ‖a‖ * (1 / (‖a‖ + 1)) :=
          mul_le_mul_of_nonneg_left ht_lt_inv.le (norm_nonneg a)
        have hdiv : ‖a‖ * (1 / (‖a‖ + 1)) < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith
        linarith
      · intro m _ _
        refine hnorm_lt_one_ne_zpow ?_ m
        rw [norm_pow, hnorm_t]; nlinarith [ht.1]
      · intro m _
        refine hnorm_lt_one_ne_zpow ?_ m
        rw [norm_mul, hnorm_c]
        exact hac_lt.trans_le (pow_le_one₀ hq0.le hb.hq_lt_one.le)
      · intro m _
        refine hnorm_lt_one_ne_zpow ?_ m
        rw [norm_mul, hnorm_c]
        exact hac_lt.trans_le (pow_le_one₀ hq0.le hb.hq_lt_one.le)
      · intro m _
        refine hnorm_lt_one_ne_zpow ?_ m
        rw [norm_mul, hnorm_t, hnorm_c]; nlinarith [ht.1, hcr_pos]
      · intro m _
        refine hnorm_lt_one_ne_zpow ?_ m
        rw [norm_mul, hnorm_t, hnorm_c]; nlinarith [ht.1, hcr_pos]
      · intro m _ hm2 heq
        have hn1 : ‖a * (t : ℂ) * c₀ * c₀‖ = ‖(q : ℂ) ^ (1 - (m : ℤ))‖ := congrArg norm heq
        rw [norm_mul, norm_mul, norm_mul, hnorm_t, hnorm_c, ← Complex.ofReal_zpow,
          Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hq0.le _)] at hn1
        have h1 : ‖a‖ * t * cr * cr < q ^ (2 * n + 1) := by
          have htc : t * cr ≤ 1 := by nlinarith [ht.1, hcr_pos]
          calc
            ‖a‖ * t * cr * cr = (‖a‖ * cr) * (t * cr) := by ring
            _ ≤ (‖a‖ * cr) * 1 :=
              mul_le_mul_of_nonneg_left htc (mul_nonneg (norm_nonneg a) hcr_pos.le)
            _ < q ^ (2 * n + 1) := by rw [mul_one]; exact hac_lt
        have hge_q : q ^ (2 * n + 1) ≤ q ^ (1 - (m : ℤ)) := by
          rw [← zpow_natCast q (2 * n + 1)]
          exact zpow_le_zpow_right_of_le_one₀ hq0 hb.hq_lt_one.le (by omega)
        linarith
    have hb'_den : ∀ k ≤ n, (piDenomPolyB a (q : ℂ) n k).eval (t : ℂ) ≠ 0 := by
      intro k hkle
      rw [eval_piDenomPolyB]
      exact hH.toBasisHypotheses.piPrefactorContinued_denom_ne_zero hkle
    have hsum_t := congrArg (fun P : ℂ[X] ↦ P.eval x) hH.sum_piPrefactor_genPowerBernstein
    rw [eval_one, eval_finsetSum] at hsum_t
    have hsum_cont : ∑ k ∈ Finset.range (n + 1),
        piPrefactorContinued a (t : ℂ) (q : ℂ) n k *
          (genPowerBernstein a (t : ℂ) (q : ℂ) n k).eval x = 1 := by
      rw [← hsum_t]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [eval_smul, smul_eq_mul,
        hH.piPrefactor_eq_piPrefactorContinued (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    change P_sum.eval (t : ℂ) = D_all.eval (t : ℂ)
    rw [hP_eval (t : ℂ) hb'_den, hsum_cont, mul_one]
  have hb_den : ∀ k ≤ n, (piDenomPolyB a (q : ℂ) n k).eval b ≠ 0 := by
    intro k hkle
    rw [eval_piDenomPolyB]
    exact hb.piPrefactorContinued_denom_ne_zero hkle
  have hD_ne : D_all.eval b ≠ 0 := by
    dsimp only [D_all]
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    exact hb_den k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hev_b := hP_eval b hb_den
  rw [hpoly_eq] at hev_b
  apply mul_left_cancel₀ hD_ne
  rw [mul_one]
  simpa only [eval_smul, smul_eq_mul] using hev_b.symm

/-! ### 3. Proposition 3.1 and $n = 2$ Source Discrepancy -/

/-- Real sufficient condition in Proposition 3.1:
for `0 < q < 1`, `0 < b < a`, `a / b < q⁻¹`, and `1 ≤ n`,
$(b / a; q)_n > 0 > (a / b; q)_n$, hence $(b / a; q)_n \ne (a / b; q)_n$. -/
theorem qPochhammer_ba_pos_ab_neg {a b q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb0 : 0 < b) (hba : b < a) (habq : a / b < q⁻¹) {n : ℕ} (hn : 1 ≤ n) :
    0 < TauCeti.qPochhammer (b / a) q n ∧ TauCeti.qPochhammer (a / b) q n < 0 := by
  have ha0 : 0 < a := hb0.trans hba
  have hba_lt : b / a < 1 := (div_lt_one ha0).mpr hba
  have hpos_ba : 0 < TauCeti.qPochhammer (b / a) q n := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_pos fun j _ ↦ ?_
    have hle : b / a * q ^ j ≤ b / a :=
      mul_le_of_le_one_right (div_nonneg hb0.le ha0.le) (pow_le_one₀ hq0.le hq1.le)
    linarith
  have hneg_ab : TauCeti.qPochhammer (a / b) q n < 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m, TauCeti.qPochhammer_succ_left]
    have h1_neg : 1 - a / b < 0 := by
      have : 1 < a / b := (one_lt_div hb0).mpr hba
      linarith
    have htail_pos : 0 < TauCeti.qPochhammer (a / b * q) q m := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_pos fun j _ ↦ ?_
      have habq1 : a / b * q < 1 := by
        have := (mul_lt_mul_of_pos_right habq hq0)
        rwa [inv_mul_cancel₀ hq0.ne'] at this
      have hle : a / b * q * q ^ j ≤ a / b * q :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
      linarith
    exact mul_neg_of_neg_of_pos h1_neg htail_pos
  exact ⟨hpos_ba, hneg_ab⟩

/-- **Proposition 3.1(i), unconditional partition-of-unity obstruction**: for `a ≠ 0`, `b ≠ 0`,
and `(b/a; q)_n ≠ (a/b; q)_n`, no single
common scalar multiple $c\,S_n(\cdot; a, b)$ equals $1$ (in particular $S_n \ne 1$). -/
theorem prop_obstruction_no_scalar_partition_of_unity {K : Type*} [Field K] [NeZero (2 : K)]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (q : K) {n : ℕ}
    (hne : TauCeti.qPochhammer (b / a) q n ≠ TauCeti.qPochhammer (a / b) q n) :
    ∀ c : K, C c * binomialGenPowerSum a b q n ≠ 1 := by
  intro c hc
  have hev_a := congrArg (fun P : K[X] ↦ P.eval (joukowsky a)) hc
  have hev_b := congrArg (fun P : K[X] ↦ P.eval (joukowsky b)) hc
  rw [eval_mul, eval_C, eval_one, eval_binomialGenPowerSum_left ha b q n] at hev_a
  rw [eval_mul, eval_C, eval_one, eval_binomialGenPowerSum_right a hb q n] at hev_b
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hev_a; exact zero_ne_one hev_a
  have hab_ne : TauCeti.qPochhammer (a * b) q n ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, mul_zero] at hev_a; exact zero_ne_one hev_a
  exact hne (mul_left_cancel₀ (mul_ne_zero hc_ne hab_ne) (by linear_combination hev_a - hev_b))

/-- **Proposition 3.1(i), sharp non-constancy**:
when `a ≠ 0`, `b ≠ 0`, `(b/a; q)_n ≠ (a/b; q)_n`, and `(ab; q)_n ≠ 0`, the binomial sum
$S_n(\cdot; a, b)$ is not constant. -/
theorem prop_obstruction_not_constant {K : Type*} [Field K] [NeZero (2 : K)]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (q : K) {n : ℕ}
    (hab : TauCeti.qPochhammer (a * b) q n ≠ 0)
    (hne : TauCeti.qPochhammer (b / a) q n ≠ TauCeti.qPochhammer (a / b) q n) :
    ∀ c : K, binomialGenPowerSum a b q n ≠ C c := by
  intro c hc
  have hev_a := congrArg (fun P : K[X] ↦ P.eval (joukowsky a)) hc
  have hev_b := congrArg (fun P : K[X] ↦ P.eval (joukowsky b)) hc
  rw [eval_C, eval_binomialGenPowerSum_left ha b q n] at hev_a
  rw [eval_C, eval_binomialGenPowerSum_right a hb q n] at hev_b
  exact hne (mul_left_cancel₀ hab (hev_a.trans hev_b.symm))

/-- **Explicit counterexample to unguarded non-constancy in Proposition 3.1(i)**
(`README.md#formalization-notes`): at `n = 2`, `q = 1 / 2`, there exist `a, b ∈ ℂ` (`a, b ≠ 0`,
`ab = 2`, `(ab; 1/2)_2 = 0`) satisfying `(b / a; 1/2)_2 ≠ (a / b; 1/2)_2` for which
`binomialGenPowerSum a b (1 / 2) 2 = 0` is identically constant. -/
theorem prop_obstruction_const_counterexample :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      TauCeti.qPochhammer (b / a) (1 / 2 : ℂ) 2 ≠ TauCeti.qPochhammer (a / b) (1 / 2 : ℂ) 2 ∧
      binomialGenPowerSum a b (1 / 2 : ℂ) 2 = 0 := by
  let r : ℝ := -2 + Real.sqrt 3
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_quad : r ^ 2 + 4 * r + 1 = 0 := by dsimp only [r]; nlinarith [hsq3]
  have hmr_pos : 0 < -r := by
    dsimp only [r]
    have hlt2 : Real.sqrt 3 < 2 := by nlinarith [hsq3, Real.sqrt_nonneg 3]
    linarith
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hrc : (r : ℂ) ^ 2 + 4 * (r : ℂ) + 1 = 0 := by exact_mod_cast hr_quad
  obtain ⟨a, b, ha_ne, hb_ne, hab2, ha2b2, hab_r⟩ :
      ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 2 ∧ a ^ 2 + b ^ 2 + 8 = 0 ∧ a / b = (r : ℂ) := by
    let br : ℝ := Real.sqrt (2 / (-r))
    have hbr_pos : 0 < br := Real.sqrt_pos.mpr (by positivity)
    have hbr_sq : br ^ 2 = 2 / (-r) := Real.sq_sqrt (by positivity)
    let b0 : ℂ := Complex.I * (br : ℂ)
    have hb0_ne : b0 ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hbr_pos.ne')
    have hb0_sq : (r : ℂ) * b0 ^ 2 = 2 := by
      dsimp only [b0]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hbr_sq]
      push_cast
      field_simp [hr_ne]
    refine ⟨(r : ℂ) * b0, b0, mul_ne_zero hr_ne hb0_ne, hb0_ne,
      by rw [mul_assoc, ← sq]; exact hb0_sq, ?_, mul_div_cancel_right₀ _ hb0_ne⟩
    calc
      ((r : ℂ) * b0) ^ 2 + b0 ^ 2 + 8
        = b0 ^ 2 * ((r : ℂ) ^ 2 + 4 * (r : ℂ) + 1) - 4 * ((r : ℂ) * b0 ^ 2 - 2) := by ring
      _ = 0 := by rw [hrc, sub_eq_zero.mpr hb0_sq]; ring
  have hpoch_ne :
      TauCeti.qPochhammer (b / a) (1 / 2 : ℂ) 2 ≠
        TauCeti.qPochhammer (a / b) (1 / 2 : ℂ) 2 := by
    have hba_r : b / a = (r : ℂ)⁻¹ := by rw [← inv_div, hab_r]
    have hrinv : (r : ℂ)⁻¹ = -(r : ℂ) - 4 := by
      apply mul_left_cancel₀ hr_ne
      rw [mul_inv_cancel₀ hr_ne]
      calc
        (1 : ℂ) = ((r : ℂ) ^ 2 + 4 * (r : ℂ) + 1) + (r : ℂ) * (-(r : ℂ) - 4) := by ring
        _ = (r : ℂ) * (-(r : ℂ) - 4) := by rw [hrc, zero_add]
    rw [hab_r, hba_r, hrinv, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
    intro heq
    have hlin : 7 * ((r : ℂ) + 2) = 0 := by linear_combination heq
    have hr2 : r + 2 = 0 := by
      have hc : ((r + 2 : ℝ) : ℂ) = 0 := by push_cast; linear_combination (1 / 7 : ℂ) * hlin
      exact Complex.ofReal_injective hc
    dsimp only [r] at hr2
    nlinarith [hsq3]
  have hsum0 : binomialGenPowerSum a b (1 / 2 : ℂ) 2 = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_zero, binomialGenPowerSum_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [genPowerBernstein_def, unnormGenPower_def, Nat.choose_zero_right, Nat.choose_self,
      Nat.choose_one_right, Nat.sub_zero, Nat.sub_self, askeyWilsonMonomial_zero,
      askeyWilsonMonomial_succ, mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
      eval_add, eval_sub, eval_mul, eval_C, eval_X]
    linear_combination (1 / 4 : ℂ) * (a ^ 2 + b ^ 2 + 5 - 6 * (a + b) * x + 8 * x ^ 2) * ha2b2 +
      (1 / 4 : ℂ) * (6 * (a * b + 2) - 10 * (a + b) * x + 32 * x ^ 2) * hab2
  exact ⟨a, b, ha_ne, hb_ne, hpoch_ne, hsum0⟩

/-- **Proposition 3.1(ii)**:
under `BasisHypotheses`, `piPrefactorContinued` is the unique `k`-dependent normalization summing
to unity: `1 = ∑_{k=0}^n π_{n,k}^{\mathrm{cont}} \widetilde{\mathcal{B}}^n_k`. -/
theorem BasisHypotheses.prop_obstruction_unique_unity {a b : ℂ} {q : ℝ} {n : ℕ}
    (hb : BasisHypotheses a b q n) :
    (∑ k ∈ Finset.range (n + 1),
        piPrefactorContinued a b (q : ℂ) n k • genPowerBernstein a b (q : ℂ) n k = 1) ∧
      ∀ α : ℕ → ℂ,
        ∑ k ∈ Finset.range (n + 1), α k • genPowerBernstein a b (q : ℂ) n k = 1 →
          ∀ k ≤ n, α k = piPrefactorContinued a b (q : ℂ) n k := by
  refine ⟨hb.sum_piPrefactorContinued_genPowerBernstein, fun α hα k hk ↦ ?_⟩
  have h1 := hb.connA_unique 0 0 (Nat.zero_le n)
    (by rw [askeyWilsonPoly_zero, hα]) hk
  have h2 := hb.connA_unique 0 0 (Nat.zero_le n)
    (by rw [askeyWilsonPoly_zero, hb.sum_piPrefactorContinued_genPowerBernstein]) hk
  exact h1.trans h2.symm

/-- Real-valued form of `piPrefactorContinued` for real parameters `a, b, q`. -/
noncomputable def realPiPrefactorContinued (a b q : ℝ) (n k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k * q ^ (-(k.choose 2 : ℤ)) * (b / a) ^ k * QAnalogue.qBinom q n k) /
    ((n.choose k : ℝ) * TauCeti.qPochhammer (a * b) q n *
      TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k *
      TauCeti.qPochhammer (b / a * q ^ (-(k : ℤ))) q (n - k))

/-- Compatibility `(realPiPrefactorContinued a b q n k : ℂ) = piPrefactorContinued a b q n k`. -/
theorem coe_realPiPrefactorContinued (a b q : ℝ) (n k : ℕ) :
    ((realPiPrefactorContinued a b q n k : ℝ) : ℂ) =
      piPrefactorContinued (a : ℂ) (b : ℂ) (q : ℂ) n k := by
  rw [realPiPrefactorContinued, piPrefactorContinued_def]
  have hqb : ((QAnalogue.qBinom q n k : ℝ) : ℂ) = QAnalogue.qBinom (q : ℂ) n k := by
    simpa using QAnalogue.map_qBinom Complex.ofRealHom q n k
  have hp1 : ((TauCeti.qPochhammer (a * b) q n : ℝ) : ℂ) =
      TauCeti.qPochhammer ((a : ℂ) * (b : ℂ)) (q : ℂ) n := by
    simpa using TauCeti.map_qPochhammer Complex.ofRealHom (a * b) q n
  have hp2 : ((TauCeti.qPochhammer (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k : ℝ) : ℂ) =
      TauCeti.qPochhammer ((b : ℂ) / (a : ℂ) * (q : ℂ) ^ ((n : ℤ) - (k : ℤ))) (q : ℂ)⁻¹ k := by
    simpa using TauCeti.map_qPochhammer Complex.ofRealHom
      (b / a * q ^ ((n : ℤ) - (k : ℤ))) q⁻¹ k
  have hp3 : ((TauCeti.qPochhammer (b / a * q ^ (-(k : ℤ))) q (n - k) : ℝ) : ℂ) =
      TauCeti.qPochhammer ((b : ℂ) / (a : ℂ) * (q : ℂ) ^ (-(k : ℤ))) (q : ℂ) (n - k) := by
    simpa using TauCeti.map_qPochhammer Complex.ofRealHom (b / a * q ^ (-(k : ℤ))) q (n - k)
  push_cast
  rw [hqb, hp1, hp2, hp3]

/-- **Proposition 3.1(iii)**:
for `0 < q < 1`, `0 < a, b < 1`, `q < a / b < q⁻¹`, `a ≠ b`, and `1 ≤ n`, every
`genPowerBernstein a b q n k` (`k ≤ n`) is strictly positive on `[-1, 1]`, while
$\pi_{n,0}\pi_{n,n} < 0$, so at least one endpoint term $\pi_{n,k}\widetilde{\mathcal{B}}^n_k$ is
strictly negative throughout `[-1, 1]`. -/
theorem prop_obstruction_sign_changing {a b q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hq_lt : q < a / b) (hlt_qinv : a / b < q⁻¹) (hab_ne : a ≠ b) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k ≤ n, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < (genPowerBernstein a b q n k).eval x) ∧
      realPiPrefactorContinued a b q n 0 * realPiPrefactorContinued a b q n n < 0 ∧
      ∃ k ≤ n, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        realPiPrefactorContinued a b q n k * (genPowerBernstein a b q n k).eval x < 0 := by
  have hpos_B : ∀ k ≤ n, ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < (genPowerBernstein a b q n k).eval x :=
    fun k hk x hx ↦ eval_genPowerBernstein_pos_on_Icc ha0 ha1 hb0 hb1 hq0.le hq1.le hk hx
  have hpi0 : realPiPrefactorContinued a b q n 0 =
      1 / (TauCeti.qPochhammer (b / a) q n * TauCeti.qPochhammer (a * b) q n) := by
    apply Complex.ofReal_injective
    rw [coe_realPiPrefactorContinued, piPrefactorContinued_zero]
    have hp1 : ((TauCeti.qPochhammer (b / a) q n : ℝ) : ℂ) =
        TauCeti.qPochhammer ((b : ℂ) / (a : ℂ)) (q : ℂ) n := by
      simpa using TauCeti.map_qPochhammer Complex.ofRealHom (b / a) q n
    have hp2 : ((TauCeti.qPochhammer (a * b) q n : ℝ) : ℂ) =
        TauCeti.qPochhammer ((a : ℂ) * (b : ℂ)) (q : ℂ) n := by
      simpa using TauCeti.map_qPochhammer Complex.ofRealHom (a * b) q n
    push_cast; rw [hp1, hp2]
  have hpin : realPiPrefactorContinued a b q n n =
      1 / (TauCeti.qPochhammer (a / b) q n * TauCeti.qPochhammer (a * b) q n) := by
    apply Complex.ofReal_injective
    rw [coe_realPiPrefactorContinued,
      piPrefactorContinued_self (Complex.ofReal_ne_zero.mpr ha0.ne')
        (Complex.ofReal_ne_zero.mpr hb0.ne') (Complex.ofReal_ne_zero.mpr hq0.ne') n]
    have hp1 : ((TauCeti.qPochhammer (a / b) q n : ℝ) : ℂ) =
        TauCeti.qPochhammer ((a : ℂ) / (b : ℂ)) (q : ℂ) n := by
      simpa using TauCeti.map_qPochhammer Complex.ofRealHom (a / b) q n
    have hp2 : ((TauCeti.qPochhammer (a * b) q n : ℝ) : ℂ) =
        TauCeti.qPochhammer ((a : ℂ) * (b : ℂ)) (q : ℂ) n := by
      simpa using TauCeti.map_qPochhammer Complex.ofRealHom (a * b) q n
    push_cast; rw [hp1, hp2]
  have hab_pos : 0 < TauCeti.qPochhammer (a * b) q n := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_pos fun j _ ↦ ?_
    have hab_lt : a * b < 1 := (mul_le_of_le_one_right ha0.le hb1.le).trans_lt ha1
    have hle : a * b * q ^ j ≤ a * b :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
    linarith
  have hprod_poch_neg :
      TauCeti.qPochhammer (b / a) q n * TauCeti.qPochhammer (a / b) q n < 0 := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · have hba_qinv : b / a < q⁻¹ := by
        rw [← inv_div]
        exact (inv_lt_inv₀ (div_pos ha0 hb0) hq0).mpr hq_lt
      obtain ⟨hp1, hn1⟩ := qPochhammer_ba_pos_ab_neg hq0 hq1 ha0 hlt hba_qinv hn
      linarith [mul_neg_of_pos_of_neg hp1 hn1]
    · obtain ⟨hp1, hn1⟩ := qPochhammer_ba_pos_ab_neg hq0 hq1 hb0 hgt hlt_qinv hn
      exact mul_neg_of_pos_of_neg hp1 hn1
  have hpi_prod_neg :
      realPiPrefactorContinued a b q n 0 * realPiPrefactorContinued a b q n n < 0 := by
    rw [hpi0, hpin, div_mul_div_comm, one_mul]
    have hden_neg :
        TauCeti.qPochhammer (b / a) q n * TauCeti.qPochhammer (a * b) q n *
          (TauCeti.qPochhammer (a / b) q n * TauCeti.qPochhammer (a * b) q n) < 0 := by
      have hrew :
          TauCeti.qPochhammer (b / a) q n * TauCeti.qPochhammer (a * b) q n *
            (TauCeti.qPochhammer (a / b) q n * TauCeti.qPochhammer (a * b) q n) =
          (TauCeti.qPochhammer (b / a) q n * TauCeti.qPochhammer (a / b) q n) *
            TauCeti.qPochhammer (a * b) q n ^ 2 := by ring
      rw [hrew]
      exact mul_neg_of_neg_of_pos hprod_poch_neg (sq_pos_of_pos hab_pos)
    exact div_neg_of_pos_of_neg zero_lt_one hden_neg
  refine ⟨hpos_B, hpi_prod_neg, ?_⟩
  by_cases h0_neg : realPiPrefactorContinued a b q n 0 < 0
  · exact ⟨0, Nat.zero_le n,
      fun x hx ↦ mul_neg_of_neg_of_pos h0_neg (hpos_B 0 (Nat.zero_le n) x hx)⟩
  · have h0_pos : 0 < realPiPrefactorContinued a b q n 0 :=
      lt_of_le_of_ne (not_lt.mp h0_neg)
        (fun heq ↦ by rw [← heq, zero_mul] at hpi_prod_neg; linarith)
    have hn_neg : realPiPrefactorContinued a b q n n < 0 := by nlinarith
    exact ⟨n, le_rfl, fun x hx ↦ mul_neg_of_neg_of_pos hn_neg (hpos_B n le_rfl x hx)⟩

end Papers.arxiv_2608_04802
