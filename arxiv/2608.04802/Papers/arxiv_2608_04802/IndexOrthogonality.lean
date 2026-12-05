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

public import Papers.arxiv_2608_04802.ConnectionTheorem

import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quasi-Definite Bézier-Index Orthogonality and Exact Coordinate Conversion

This module formalizes Remark 5.5 on
diagonal symmetrization of the gauged tridiagonal operator and quasi-definite orthogonality of the
connection coefficients $A_k(n, m)$ in the Bézier index $k$, together with the exact Section 7
coordinate-conversion and CST ordinate-preservation identities under standard Lean axioms.

## Main declarations

* `symmWeight`, `HypothesesH.symmWeight_ne_zero`, `HypothesesH.symmWeight_mul_gaugedB`,
  `HypothesesH.diagonal_symmWeight_mul_gaugedMatrix`: diagonal symmetrization
  $H T = T^{\mathsf{T}} H$.
* `indexOrthWeight`, `HypothesesH.sum_indexOrthWeight_connA_eq_zero_of_ne`,
  `HypothesesH.sum_indexOrthWeight_connA_self_ne_zero`: quasi-definite Bézier-index orthogonality
  $\sum_{k=0}^n \rho_A(k)\,A_k(n, m)\,A_k(n, m') = 0$ (`m ≠ m'`) and nonvanishing diagonal norms.
* `cstClassFunction`, `BasisHypotheses.askeyWilsonToGenPowerCoords`,
  `HypothesesH.sum_askeyWilson_eq_sum_genPowerBernstein`, `table1_n8_exact_conversion`: exact
  polynomial and CST ordinate conversion.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 5.3
* Section 7

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04802

open Finset Polynomial

/-! ### 1. Remark 5.5: Diagonal Symmetrization and Quasi-Definite Index Orthogonality -/

/-- Diagonal symmetrizing weight $h_k = \prod_{j=0}^{k-1} \frac{B(j)}{D(j+1)}$.
-/
noncomputable def symmWeight (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (gaugedB a b c d q n j / gaugedD a b c d q n (j + 1))

/-- Definitional expansion of `symmWeight`. -/
theorem symmWeight_def (a b c d q : ℂ) (n k : ℕ) :
    symmWeight a b c d q n k =
      ∏ j ∈ Finset.range k, (gaugedB a b c d q n j / gaugedD a b c d q n (j + 1)) := by
  rfl

/-- Initial value $h_0 = 1$ of `symmWeight`. -/
@[simp]
theorem symmWeight_zero (a b c d q : ℂ) (n : ℕ) : symmWeight a b c d q n 0 = 1 := by
  simp [symmWeight_def]

/-- Step recurrence $h_{k+1} = h_k \frac{B(k)}{D(k+1)}$. -/
theorem symmWeight_succ (a b c d q : ℂ) (n k : ℕ) :
    symmWeight a b c d q n (k + 1) =
      symmWeight a b c d q n k * (gaugedB a b c d q n k / gaugedD a b c d q n (k + 1)) := by
  rw [symmWeight_def, Finset.prod_range_succ, ← symmWeight_def]

/-- Nonvanishing of `symmWeight` for `0 ≤ k ≤ n` under `HypothesesH`. -/
theorem HypothesesH.symmWeight_ne_zero {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) : symmWeight a b c d (q : ℂ) n k ≠ 0 := by
  rw [symmWeight_def, Finset.prod_ne_zero_iff]
  intro j hj
  have hjlt : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
  exact div_ne_zero (h.gaugedB_ne_zero hjlt) (h.gaugedD_ne_zero (Nat.succ_pos j) hjlt)

/-- Detailed-balance relation $h_k B(k) = h_{k+1} D(k+1)$ for `k < n` under `HypothesesH`. -/
theorem HypothesesH.symmWeight_mul_gaugedB {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k < n) :
    symmWeight a b c d (q : ℂ) n k * gaugedB a b c d (q : ℂ) n k =
      symmWeight a b c d (q : ℂ) n (k + 1) * gaugedD a b c d (q : ℂ) n (k + 1) := by
  rw [symmWeight_succ, mul_assoc, div_mul_cancel₀ _ (h.gaugedD_ne_zero (Nat.succ_pos k) hk)]

/-- Matrix symmetrization $H T = T^{\mathsf{T}} H$. -/
theorem HypothesesH.diagonal_symmWeight_mul_gaugedMatrix {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) :
    let H := Matrix.diagonal (fun k : Fin (n + 1) ↦ symmWeight a b c d (q : ℂ) n k.val)
    let T := gaugedMatrix a b c d (q : ℂ) n
    H * T = T.transpose * H := by
  intro H T
  ext i j
  dsimp only [H, T]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
    gaugedMatrix_def, gaugedMatrix_def]
  by_cases h1 : j.val = i.val + 1
  · have h2 : ¬ i.val = j.val + 1 := by omega
    have h3 : ¬ i.val = j.val := by omega
    have hi_lt : i.val < n := by have := j.isLt; omega
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h'),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3),
      ite_eq_left_iff.mpr (fun h' ↦ absurd h1 h'),
      h.symmWeight_mul_gaugedB hi_lt, h1, mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1)]
    by_cases h2 : j.val = i.val
    · have hnr : ¬ i.val = i.val + 1 := by omega
      rw [h2, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnr), mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2)]
      have h2s : ¬ i.val = j.val := fun hv ↦ h2 hv.symm
      by_cases h3 : i.val = j.val + 1
      · have hj_lt : j.val < n := by have := i.isLt; omega
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h3 h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd h3 h'),
          h3, ← h.symmWeight_mul_gaugedB hj_lt, mul_comm]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2s),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1), mul_zero, zero_mul]

/-- Bézier-index orthogonality weight $\rho_A(k) = h_k / \pi_{n,k}^2$. -/
noncomputable def indexOrthWeight (a b c d q : ℂ) (n k : ℕ) : ℂ :=
  symmWeight a b c d q n k / piPrefactor a b q n k ^ 2

/-- Definitional expansion of `indexOrthWeight`. -/
theorem indexOrthWeight_def (a b c d q : ℂ) (n k : ℕ) :
    indexOrthWeight a b c d q n k = symmWeight a b c d q n k / piPrefactor a b q n k ^ 2 := by
  rfl

private lemma sum_symmWeight_mulVec_comm {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) (u v : Fin (n + 1) → ℂ) :
    ∑ k : Fin (n + 1),
        symmWeight a b c d (q : ℂ) n k.val *
          (gaugedMatrix a b c d (q : ℂ) n).mulVec u k * v k =
      ∑ k : Fin (n + 1),
        symmWeight a b c d (q : ℂ) n k.val * u k *
          (gaugedMatrix a b c d (q : ℂ) n).mulVec v k := by
  have hmat := h.diagonal_symmWeight_mul_gaugedMatrix
  dsimp only at hmat
  have hentry : ∀ k j : Fin (n + 1),
      symmWeight a b c d (q : ℂ) n k.val * gaugedMatrix a b c d (q : ℂ) n k j =
        gaugedMatrix a b c d (q : ℂ) n j k * symmWeight a b c d (q : ℂ) n j.val := by
    intro k j
    have heq := congrArg (fun M ↦ M k j) hmat
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply] using heq
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
        symmWeight a b c d (q : ℂ) n k.val * (gaugedMatrix a b c d (q : ℂ) n k j * u j) * v k
      = ∑ k : Fin (n + 1), ∑ j : Fin (n + 1),
          (symmWeight a b c d (q : ℂ) n k.val *
            gaugedMatrix a b c d (q : ℂ) n k j) * u j * v k :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          (gaugedMatrix a b c d (q : ℂ) n j k *
            symmWeight a b c d (q : ℂ) n j.val) * u j * v k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hentry k j]
    _ = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
          symmWeight a b c d (q : ℂ) n j.val * u j *
            (gaugedMatrix a b c d (q : ℂ) n j k * v k) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_symmWeight_qRacahEigenvector_eq_zero_of_ne {a b c d : ℂ} {q : ℝ} {n m m' : ℕ}
    (h : HypothesesH a b c d q n) (hm : m ≤ n) (hm' : m' ≤ n) (hne : m ≠ m') :
    ∑ k : Fin (n + 1),
      symmWeight a b c d (q : ℂ) n k.val *
        qRacahEigenvector a b c d (q : ℂ) n m k *
        qRacahEigenvector a b c d (q : ℂ) n m' k = 0 := by
  have hsym := sum_symmWeight_mulVec_comm h
    (qRacahEigenvector a b c d (q : ℂ) n m) (qRacahEigenvector a b c d (q : ℂ) n m')
  rw [h.gaugedMatrix_mulVec_qRacah hm, h.gaugedMatrix_mulVec_qRacah hm'] at hsym
  simp only [Pi.smul_apply, smul_eq_mul] at hsym
  have hdiff : (connEigenvalue a b c d (q : ℂ) m - connEigenvalue a b c d (q : ℂ) m') *
      ∑ k : Fin (n + 1),
        symmWeight a b c d (q : ℂ) n k.val *
          qRacahEigenvector a b c d (q : ℂ) n m k *
          qRacahEigenvector a b c d (q : ℂ) n m' k = 0 := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hL : (∑ x : Fin (n + 1), connEigenvalue a b c d (q : ℂ) m *
        (symmWeight a b c d (q : ℂ) n x.val *
          qRacahEigenvector a b c d (q : ℂ) n m x *
          qRacahEigenvector a b c d (q : ℂ) n m' x)) =
      ∑ k : Fin (n + 1), symmWeight a b c d (q : ℂ) n k.val *
        (connEigenvalue a b c d (q : ℂ) m * qRacahEigenvector a b c d (q : ℂ) n m k) *
        qRacahEigenvector a b c d (q : ℂ) n m' k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have hR : (∑ x : Fin (n + 1), connEigenvalue a b c d (q : ℂ) m' *
        (symmWeight a b c d (q : ℂ) n x.val *
          qRacahEigenvector a b c d (q : ℂ) n m x *
          qRacahEigenvector a b c d (q : ℂ) n m' x)) =
      ∑ k : Fin (n + 1), symmWeight a b c d (q : ℂ) n k.val *
        qRacahEigenvector a b c d (q : ℂ) n m k *
        (connEigenvalue a b c d (q : ℂ) m' * qRacahEigenvector a b c d (q : ℂ) n m' k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hL, hR, hsym, sub_self]
  have heig_ne : connEigenvalue a b c d (q : ℂ) m - connEigenvalue a b c d (q : ℂ) m' ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hne (h.injOn_connEigenvalue hm hm' heq)
  exact (mul_eq_zero.mp hdiff).resolve_left heig_ne

/-- **Remark 5.5 Bézier-index orthogonality**:
under `HypothesesH`, for `m, m' ≤ n` with `m ≠ m'`,
$\sum_{k=0}^n \rho_A(k)\,A_k(n, m)\,A_k(n, m') = 0$. -/
theorem HypothesesH.sum_indexOrthWeight_connA_eq_zero_of_ne {a b c d : ℂ} {q : ℝ}
    {n m m' : ℕ} (h : HypothesesH a b c d q n) (hm : m ≤ n) (hm' : m' ≤ n) (hne : m ≠ m') :
    ∑ k ∈ Finset.range (n + 1),
      indexOrthWeight a b c d (q : ℂ) n k * h.connA k m * h.connA k m' = 0 := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      indexOrthWeight a b c d (q : ℂ) n k * h.connA k m * h.connA k m' =
        (omegaPrefactor a b c d (q : ℂ) m * omegaPrefactor a b c d (q : ℂ) m') *
          (symmWeight a b c d (q : ℂ) n k *
            (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
              (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval
              (connNode a b (q : ℂ) n k) *
            (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
              (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m').eval
              (connNode a b (q : ℂ) n k)) := by
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpi_ne := h.piPrefactor_ne_zero hkle
    rw [indexOrthWeight_def, h.thm_explicit_connA hkle hm, h.thm_explicit_connA hkle hm']
    field_simp [hpi_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range
      (fun k ↦ symmWeight a b c d (q : ℂ) n k *
        (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
          (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval (connNode a b (q : ℂ) n k) *
        (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
          (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m').eval (connNode a b (q : ℂ) n k))]
  have horth := sum_symmWeight_qRacahEigenvector_eq_zero_of_ne h hm hm' hne
  simp only [qRacahEigenvector_apply] at horth
  rw [horth, mul_zero]

/-- **Quasi-definite nondegeneracy in Remark 5.5**:
under `HypothesesH`, for every `0 ≤ m ≤ n`, the diagonal Bézier-index norm
$\sum_{k=0}^n \rho_A(k)\,A_k(n, m)^2$ is nonzero. -/
theorem HypothesesH.sum_indexOrthWeight_connA_self_ne_zero {a b c d : ℂ} {q : ℝ}
    {n m : ℕ} (h : HypothesesH a b c d q n) (hm : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      indexOrthWeight a b c d (q : ℂ) n k * h.connA k m * h.connA k m ≠ 0 := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      indexOrthWeight a b c d (q : ℂ) n k * h.connA k m * h.connA k m =
        omegaPrefactor a b c d (q : ℂ) m ^ 2 *
          (symmWeight a b c d (q : ℂ) n k *
            (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
              (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval
              (connNode a b (q : ℂ) n k) *
            (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
              (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval
              (connNode a b (q : ℂ) n k)) := by
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpi_ne := h.piPrefactor_ne_zero hkle
    rw [indexOrthWeight_def, h.thm_explicit_connA hkle hm]
    field_simp [hpi_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  refine mul_ne_zero (pow_ne_zero 2 (h.omegaPrefactor_ne_zero hm)) ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun k ↦ symmWeight a b c d (q : ℂ) n k *
      (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
        (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval (connNode a b (q : ℂ) n k) *
      (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
        (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval (connNode a b (q : ℂ) n k))]
  intro hdiag0
  let B := h.qRacahEigenbasis
  let e₀ : Fin (n + 1) → ℂ := fun k ↦ if k.val = 0 then 1 else 0
  have he₀_sum := B.sum_repr e₀
  have hB_apply : ∀ j : Fin (n + 1), B j = qRacahEigenvector a b c d (q : ℂ) n j.val :=
    fun j ↦ h.qRacahEigenbasis_apply j
  have hpair_e₀ :
      ∑ k : Fin (n + 1),
        symmWeight a b c d (q : ℂ) n k.val *
          qRacahEigenvector a b c d (q : ℂ) n m k * e₀ k = 1 := by
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n⟩
      (fun k _ hk0 ↦ by
        dsimp only [e₀]
        rw [ite_eq_right_iff.mpr (fun hv ↦ absurd (Fin.ext hv) hk0), mul_zero])
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
    dsimp only [e₀]
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), qRacahEigenvector_zero h.q_ne_zero,
      symmWeight_zero, mul_one, mul_one]
  have hpair_zero :
      ∑ k : Fin (n + 1),
        symmWeight a b c d (q : ℂ) n k.val *
          qRacahEigenvector a b c d (q : ℂ) n m k * e₀ k = 0 := by
    conv_lhs => rw [← he₀_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpull :
        (∑ k : Fin (n + 1),
          symmWeight a b c d (q : ℂ) n k.val * qRacahEigenvector a b c d (q : ℂ) n m k *
            ((B.repr e₀) j * qRacahEigenvector a b c d (q : ℂ) n j.val k)) =
        (B.repr e₀) j *
          ∑ k : Fin (n + 1),
            symmWeight a b c d (q : ℂ) n k.val * qRacahEigenvector a b c d (q : ℂ) n m k *
              qRacahEigenvector a b c d (q : ℂ) n j.val k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull]
    by_cases hmj : m = j.val
    · subst hmj
      simpa only [qRacahEigenvector_apply, mul_zero] using congrArg ((B.repr e₀) j * ·) hdiag0
    · rw [sum_symmWeight_qRacahEigenvector_eq_zero_of_ne h hm (Nat.lt_succ_iff.mp j.isLt) hmj,
        mul_zero]
  exact one_ne_zero (hpair_e₀.symm.trans hpair_zero)

/-! ### 2. Section 7 Exact Coordinate Conversion and CST Reconstruction -/

/-- Kulfan CST airfoil class function $C(x) = x^{1/2}(1 - x)$. -/
noncomputable def cstClassFunction (x : ℝ) : ℝ :=
  Real.sqrt x * (1 - x)

/-- Definitional expansion of `cstClassFunction`. -/
theorem cstClassFunction_def (x : ℝ) : cstClassFunction x = Real.sqrt x * (1 - x) := by
  rfl

/-- Coordinate conversion map $w_k = \sum_{m=0}^n A_k(n, m)\,c_m$. -/
noncomputable def BasisHypotheses.askeyWilsonToGenPowerCoords {a b : ℂ} {q : ℝ} {n : ℕ}
    (hb : BasisHypotheses a b q n) (c d : ℂ) (coeff : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), hb.connA c d k m * coeff m

/-- Definitional expansion of `BasisHypotheses.askeyWilsonToGenPowerCoords`. -/
theorem BasisHypotheses.askeyWilsonToGenPowerCoords_def {a b : ℂ} {q : ℝ} {n : ℕ}
    (hb : BasisHypotheses a b q n) (c d : ℂ) (coeff : ℕ → ℂ) (k : ℕ) :
    hb.askeyWilsonToGenPowerCoords c d coeff k =
      ∑ m ∈ Finset.range (n + 1), hb.connA c d k m * coeff m := by
  rfl

/-- Exact polynomial identity and CST ordinate preservation under the closed-form $q$-Racah
coordinate conversion. -/
theorem HypothesesH.sum_askeyWilson_eq_sum_genPowerBernstein {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) (coeff : ℕ → ℂ) :
    let w : ℕ → ℂ := fun k ↦
      ∑ m ∈ Finset.range (n + 1),
        piPrefactor a b (q : ℂ) n k * omegaPrefactor a b c d (q : ℂ) m *
          (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
            (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval (connNode a b (q : ℂ) n k) *
          coeff m
    (∑ m ∈ Finset.range (n + 1), coeff m • askeyWilsonPoly a b c d (q : ℂ) m =
        ∑ k ∈ Finset.range (n + 1), w k • genPowerBernstein a b (q : ℂ) n k) ∧
      ∀ x : ℝ,
        (cstClassFunction x : ℂ) *
            (∑ m ∈ Finset.range (n + 1), coeff m • askeyWilsonPoly a b c d (q : ℂ) m).eval
              ((2 * x - 1 : ℝ) : ℂ) =
          (cstClassFunction x : ℂ) *
            (∑ k ∈ Finset.range (n + 1), w k • genPowerBernstein a b (q : ℂ) n k).eval
              ((2 * x - 1 : ℝ) : ℂ) := by
  intro w
  have hpoly :
      ∑ m ∈ Finset.range (n + 1), coeff m • askeyWilsonPoly a b c d (q : ℂ) m =
        ∑ k ∈ Finset.range (n + 1), w k • genPowerBernstein a b (q : ℂ) n k := by
    have hterm : ∀ m ∈ Finset.range (n + 1),
        coeff m • askeyWilsonPoly a b c d (q : ℂ) m =
          ∑ k ∈ Finset.range (n + 1),
            (piPrefactor a b (q : ℂ) n k * omegaPrefactor a b c d (q : ℂ) m *
              (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
                (connGamma (q : ℂ) n) (connDelta a b) (q : ℂ) m).eval
                (connNode a b (q : ℂ) n k) * coeff m) •
              genPowerBernstein a b (q : ℂ) n k := by
      intro m hm
      rw [h.thm_explicit_expansion (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_comm (coeff m)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul]
  exact ⟨hpoly, fun x ↦ by rw [hpoly]⟩

/-- Specialization of `HypothesesH.sum_askeyWilson_eq_sum_genPowerBernstein` to the Table 1
degree-`8` exact rational conversion benchmark. -/
theorem table1_n8_exact_conversion (coeff : ℕ → ℂ) :
    let a : ℂ := 3 / 10
    let b : ℂ := 1 / 5
    let c : ℂ := 3 / 20
    let d : ℂ := 1 / 10
    let q : ℝ := 3 / 5
    let w : ℕ → ℂ := fun k ↦
      ∑ m ∈ Finset.range 9,
        piPrefactor a b (q : ℂ) 8 k * omegaPrefactor a b c d (q : ℂ) m *
          (qRacahPoly (connAlpha a d (q : ℂ)) (connBeta b c (q : ℂ))
            (connGamma (q : ℂ) 8) (connDelta a b) (q : ℂ) m).eval (connNode a b (q : ℂ) 8 k) *
          coeff m
    ∑ m ∈ Finset.range 9, coeff m • askeyWilsonPoly a b c d (q : ℂ) m =
      ∑ k ∈ Finset.range 9, w k • genPowerBernstein a b (q : ℂ) 8 k :=
  (table1_hypothesesH_eight.sum_askeyWilson_eq_sum_genPowerBernstein coeff).1

end Papers.arxiv_2608_04802
