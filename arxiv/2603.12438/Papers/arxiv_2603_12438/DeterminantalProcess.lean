module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taro Kimura, "Determinantal formulas for
   Sklyanin-Whittaker integrals", arXiv:2603.12438 (v1), https://arxiv.org/abs/2603.12438.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12438.RootData
public import Papers.arxiv_2603_12438.SklyaninIntegral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sklyanin--Whittaker Ensemble as a Determinantal Point Process

Under standard Lean axioms, formalization of Subsection 2.3 of Taro Kimura, *"Determinantal
formulas for Sklyanin--Whittaker integrals"* (`arXiv:2603.12438v1`), establishing the
determinantal point process structure of the Sklyanin--Whittaker (SW) ensemble for classical root
systems $A_{n-1}, B_n, C_n, D_n$:

* `Papers.arxiv_2603_12438.swEnsembleDensity`, `swEnsembleDensity_def`, and
  `integral_swEnsembleDensity_eq_one` (Definition 2.9, eq. 2.25).
* `Papers.arxiv_2603_12438.swEffectiveJointDensity`, `swEffectiveJointDensity_def`, and
  `swEnsembleDensity_eq_swEffectiveJointDensity_mul` (eq. 2.27–2.28).
* `Papers.arxiv_2603_12438.swPairingMatrix`, `swPairingMatrix_def`,
  `Papers.arxiv_2603_12438.swKernel`, `swKernel_def`, and
  `Papers.arxiv_2603_12438.swEffectiveJointDensity_eq_det_kernel` (eqs. 2.26, 2.28, 2.29).
* `Papers.arxiv_2603_12438.integral_swKernel_diag` and
  `Papers.arxiv_2603_12438.integral_swKernel_mul_swKernel` (self-reproducing kernel identities,
  eq. 2.30).
* `Papers.arxiv_2603_12438.integral_det_kernel_snoc`,
  `Papers.arxiv_2603_12438.swCorrelation`, `swCorrelation_def`, and
  `Papers.arxiv_2603_12438.swCorrelation_eq_det` ($k$-point correlation functions and
  Proposition 2.10, eqs. 2.31–2.32).
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Finset Matrix MeasureTheory Polynomial
open scoped Polynomial

/-! ### Sklyanin--Whittaker ensemble density (Definition 2.9, eq. 2.25) -/

/-- Joint probability density function of the Sklyanin--Whittaker ensemble of classical root type
`G` of `n` points on `ℝ` with respect to `volume` on `Fin n → ℝ` (eq. 2.25). -/
noncomputable def swEnsembleDensity (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (sklyaninWhittakerIntegral G n w)⁻¹ * (weylGroupOrder G n : ℝ)⁻¹ *
    sklyaninRootFactor G x * ∏ i : Fin n, w (x i)

/-- Definitional unfolding of `swEnsembleDensity`. -/
theorem swEnsembleDensity_def (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (x : Fin n → ℝ) :
    swEnsembleDensity G n w x =
      (sklyaninWhittakerIntegral G n w)⁻¹ * (weylGroupOrder G n : ℝ)⁻¹ *
        sklyaninRootFactor G x * ∏ i : Fin n, w (x i) := rfl

/-- Normalization of the Sklyanin--Whittaker ensemble density when `Z_G ≠ 0`. -/
theorem integral_swEnsembleDensity_eq_one {G : ClassicalRootType} {n : ℕ} {w : ℝ → ℝ}
    (hZ : sklyaninWhittakerIntegral G n w ≠ 0) :
    ∫ x : Fin n → ℝ, swEnsembleDensity G n w x = 1 := by
  have hfn : swEnsembleDensity G n w = fun x : Fin n → ℝ ↦
      (sklyaninWhittakerIntegral G n w)⁻¹ *
        ((weylGroupOrder G n : ℝ)⁻¹ * (sklyaninRootFactor G x * ∏ i : Fin n, w (x i))) := by
    ext x; simp only [swEnsembleDensity_def]; ring
  rw [hfn, integral_const_mul, integral_const_mul, ← sklyaninWhittakerIntegral_def,
    inv_mul_cancel₀ hZ]

/-! ### Effective-weight joint density (eq. 2.27–2.28) -/

/-- Joint probability density $p_G(x_1,\dots,x_n)$ of the Sklyanin--Whittaker ensemble with
respect to the product of effective weights $\prod_{i=1}^n w_G(x_i)$ (eq. 2.27–2.28). -/
noncomputable def swEffectiveJointDensity (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  match G with
  | .A => (sklyaninWhittakerIntegral .A n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
      (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) *
      (Matrix.of fun i j : Fin n ↦ x i ^ j.1).det *
      (Matrix.of fun i j : Fin n ↦ (Real.exp (x i)) ^ j.1).det
  | .B => (sklyaninWhittakerIntegral .B n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
      (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
      (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ j.1).det *
      (Matrix.of fun i j : Fin n ↦ (Real.cosh (x i)) ^ j.1).det
  | .C => (sklyaninWhittakerIntegral .C n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
      (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
      (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ j.1).det *
      (Matrix.of fun i j : Fin n ↦ (Real.cosh (x i)) ^ j.1).det
  | .D => (sklyaninWhittakerIntegral .D n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
      (2 : ℝ) ^ ((n - 1) * (n - 2) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
      (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ j.1).det *
      (Matrix.of fun i j : Fin n ↦ (Real.cosh (x i)) ^ j.1).det

/-- Definitional unfolding of `swEffectiveJointDensity`. -/
theorem swEffectiveJointDensity_def (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (x : Fin n → ℝ) :
    swEffectiveJointDensity G n w x =
      match G with
      | .A => (sklyaninWhittakerIntegral .A n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
          (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) *
          (Matrix.of fun i j : Fin n ↦ x i ^ j.1).det *
          (Matrix.of fun i j : Fin n ↦ (Real.exp (x i)) ^ j.1).det
      | .B => (sklyaninWhittakerIntegral .B n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
          (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
          (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ j.1).det *
          (Matrix.of fun i j : Fin n ↦ (Real.cosh (x i)) ^ j.1).det
      | .C => (sklyaninWhittakerIntegral .C n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
          (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
          (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ j.1).det *
          (Matrix.of fun i j : Fin n ↦ (Real.cosh (x i)) ^ j.1).det
      | .D => (sklyaninWhittakerIntegral .D n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
          (2 : ℝ) ^ ((n - 1) * (n - 2) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
          (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ j.1).det *
          (Matrix.of fun i j : Fin n ↦ (Real.cosh (x i)) ^ j.1).det := rfl

private lemma det_rev_mul_det_rev_eq_asc {n : ℕ} (u v : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ u i ^ (n - 1 - j.1)).det *
        (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - j.1)).det =
      (Matrix.of fun i j : Fin n ↦ u i ^ j.1).det *
        (Matrix.of fun i j : Fin n ↦ v i ^ j.1).det := by
  have hrev (y : Fin n → ℝ) :
      (Matrix.of fun i j : Fin n ↦ y i ^ (n - 1 - j.1)).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
          (Matrix.of fun i j : Fin n ↦ y i ^ j.1).det := by
    have hm : (Matrix.of fun i j : Fin n ↦ y i ^ (n - 1 - j.1)) =
        (Matrix.of fun i j : Fin n ↦ y i ^ j.1).submatrix id Fin.revPerm := by
      ext i j; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
        Fin.val_rev]; congr 1; omega
    rw [hm, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  rw [hrev u, hrev v]
  have hsign : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
  calc (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
          (Matrix.of fun i j : Fin n ↦ u i ^ j.1).det) *
        (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
          (Matrix.of fun i j : Fin n ↦ v i ^ j.1).det)
    _ = (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ)) *
          ((Matrix.of fun i j : Fin n ↦ u i ^ j.1).det *
            (Matrix.of fun i j : Fin n ↦ v i ^ j.1).det) := by ring
    _ = (Matrix.of fun i j : Fin n ↦ u i ^ j.1).det *
          (Matrix.of fun i j : Fin n ↦ v i ^ j.1).det := by rw [hsign, one_mul]

private lemma card_Ioi_sum' (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := by
      intro i; rw [Fin.card_Ioi, Fin.card_Ioi]; simp only [Fin.val_castSucc]; omega
    simp_rw [hcast]
    rw [show (Finset.Ioi (Fin.last m)).card = 0 by simp, add_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ih]
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
    have h2 := Nat.mul_div_cancel' (Nat.mul_comm (m + 1) m ▸
      even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    have hquad : m * (m - 1) + 2 * m = (m + 1) * m := by
      cases m with | zero => simp | succ k => simp; ring
    simp only [Nat.add_sub_cancel]; omega

private lemma prod_Ioi_two (n : ℕ) :
    (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) = (2 : ℝ) ^ (n * (n - 1) / 2) := by
  simp_rw [Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin n ↦ (Finset.Ioi i).card) (2 : ℝ),
    card_Ioi_sum']

private lemma prod_Ioi_sh_pair_eq {n : ℕ} (x : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (sh (x i - x j) * sh (x i + x j))) =
      (2 : ℝ) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦ (Real.cosh (x i)) ^ (n - 1 - j.1)).det := by
  have hterm : ∀ i j : Fin n,
      sh (x i - x j) * sh (x i + x j) = 2 * (Real.cosh (x i) - Real.cosh (x j)) := by
    intro i j
    rw [sh_def, sh_def, Real.cosh_eq, Real.cosh_eq]
    have e1 : Real.exp ((x i - x j) / 2) * Real.exp ((x i + x j) / 2) = Real.exp (x i) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((x i - x j) / 2) * Real.exp (-((x i + x j) / 2)) = Real.exp (-x j) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-((x i - x j) / 2)) * Real.exp ((x i + x j) / 2) = Real.exp (x j) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-((x i - x j) / 2)) * Real.exp (-((x i + x j) / 2)) = Real.exp (-x i) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp ((x i - x j) / 2) - Real.exp (-((x i - x j) / 2))) *
          (Real.exp ((x i + x j) / 2) - Real.exp (-((x i + x j) / 2)))
      _ = Real.exp ((x i - x j) / 2) * Real.exp ((x i + x j) / 2) -
            Real.exp ((x i - x j) / 2) * Real.exp (-((x i + x j) / 2)) -
            Real.exp (-((x i - x j) / 2)) * Real.exp ((x i + x j) / 2) +
            Real.exp (-((x i - x j) / 2)) * Real.exp (-((x i + x j) / 2)) := by ring
      _ = 2 * ((Real.exp (x i) + Real.exp (-x i)) / 2 -
            (Real.exp (x j) + Real.exp (-x j)) / 2) := by rw [e1, e2, e3, e4]; ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  rw [prod_Ioi_two, ← additiveRootProd_A_eq_det (fun i ↦ Real.cosh (x i))]
  rfl

private lemma prod_Ioi_sh_sub_eq {n : ℕ} (x : Fin n → ℝ) :
    multiplicativeRootProd .A x =
      (∏ i : Fin n, Real.exp (-(((n : ℝ) - 1) / 2) * x i)) *
        (Matrix.of fun i j : Fin n ↦ (Real.exp (x i)) ^ (n - 1 - j.1)).det := by
  have hsh : ∀ a b : ℝ, sh (a - b) = Real.exp (-(a + b) / 2) * (Real.exp a - Real.exp b) := by
    intro a b; rw [sh_def, mul_sub, ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> exact congrArg Real.exp (by ring)
  simp only [multiplicativeRootProd_def, hsh, Finset.prod_mul_distrib]
  rw [← additiveRootProd_A_eq_det (fun i ↦ Real.exp (x i))]
  congr 1
  simp only [← Real.exp_sum]
  congr 1
  have hpair : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, -(x i + x j) / 2 =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i + x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i + x j) = ((n : ℝ) - 1) * ∑ i : Fin n, x i := by
    have hsym : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i + x j) =
        ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then x i else 0) := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (if i ≠ j then x i else 0) =
          (∑ j ∈ Finset.Iio i, x i) + (∑ j ∈ Finset.Ioi i, x i) := by
        intro i; rw [← Finset.sum_filter]
        have hunion : Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.Iio i ∪ Finset.Ioi i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_Ioi]; exact ne_comm.trans ne_iff_lt_or_gt
        rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2; exact lt_asymm hj1 hj2)]
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, x i = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x j := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
            Finset.mem_Ioi, true_and] at hp ⊢; exact hp)
          (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
          (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
            simp [hq], rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hswap, add_comm, ← Finset.sum_add_distrib]
    rw [hsym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ i ≠ j)).card = n - 1 := by
      have hcomp : Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.univ.erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          and_true]; exact ne_comm
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard, nsmul_eq_mul]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  rw [hpair, hsum, ← Finset.mul_sum]; ring

private lemma det_pow_two_mul_add_one_eq {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1) + 1)).det =
      (∏ i : Fin n, x i) * (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det := by
  rw [← Matrix.det_mul_column]
  congr 1; ext i j
  simp only [Matrix.of_apply]
  rw [pow_succ', ← pow_mul]

private lemma det_pow_two_mul_eq {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1))).det =
      (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det := by
  congr 1; ext i j
  simp only [Matrix.of_apply, ← pow_mul]

/-- Factorization of the Sklyanin--Whittaker ensemble density into `swEffectiveJointDensity`
and the product of one-variable effective weights (eq. 2.27). -/
theorem swEnsembleDensity_eq_swEffectiveJointDensity_mul (G : ClassicalRootType) (n : ℕ)
    (w : ℝ → ℝ) (x : Fin n → ℝ) :
    swEnsembleDensity G n w x =
      swEffectiveJointDensity G n w x * ∏ i : Fin n, sklyaninEffectiveWeight G n w (x i) := by
  have htwo_cancel : ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ n = (n.factorial : ℝ)⁻¹ := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_inv, mul_comm ((2 : ℝ) ^ n)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), mul_one]
  cases G with
  | A =>
    simp only [swEnsembleDensity_def, swEffectiveJointDensity_def, weylGroupOrder_def,
      sklyaninRootFactor_eq, numPosRoots_def, additiveRootProd_A_eq_det,
      prod_Ioi_sh_sub_eq, sklyaninEffectiveWeight_def]
    rw [← inv_pow]
    have hdet := det_rev_mul_det_rev_eq_asc x (fun i ↦ Real.exp (x i))
    calc (sklyaninWhittakerIntegral .A n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
          ((4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) *
            ((Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
              ((∏ i : Fin n, Real.exp (-(((n : ℝ) - 1) / 2) * x i)) *
                (Matrix.of fun i j : Fin n ↦ Real.exp (x i) ^ (n - 1 - j.1)).det))) *
          ∏ i : Fin n, w (x i)
      _ = (sklyaninWhittakerIntegral .A n w)⁻¹ * (n.factorial : ℝ)⁻¹ *
            (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) *
            ((Matrix.of fun i j : Fin n ↦ x i ^ (n - 1 - j.1)).det *
              (Matrix.of fun i j : Fin n ↦ Real.exp (x i) ^ (n - 1 - j.1)).det) *
            ((∏ i : Fin n, Real.exp (-(((n : ℝ) - 1) / 2) * x i)) *
              ∏ i : Fin n, w (x i)) := by ring
      _ = _ := by rw [← Finset.prod_mul_distrib, hdet]; ring
  | B =>
    have hsh : ∀ t : ℝ, sh t = 2 * Real.sinh (t / 2) := fun t ↦ by
      rw [sh_def, Real.sinh_eq]; ring
    have hprod_sh : (∏ i : Fin n, sh (x i)) = (2 : ℝ) ^ n * ∏ i : Fin n, Real.sinh (x i / 2) := by
      simp_rw [hsh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [swEnsembleDensity_def, swEffectiveJointDensity_def, weylGroupOrder_def,
      sklyaninRootFactor_eq, numPosRoots_def, additiveRootProd_B_eq_det,
      multiplicativeRootProd_def, sklyaninEffectiveWeight_def]
    rw [prod_Ioi_sh_pair_eq, ← inv_pow, hprod_sh, det_pow_two_mul_add_one_eq]
    have hdet := det_rev_mul_det_rev_eq_asc (fun i ↦ x i ^ 2) (fun i ↦ Real.cosh (x i))
    calc (sklyaninWhittakerIntegral .B n w)⁻¹ * ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ *
          ((4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
            (((∏ i : Fin n, x i) *
              (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det) *
              ((2 : ℝ) ^ n * (∏ i : Fin n, Real.sinh (x i / 2)) *
                ((2 : ℝ) ^ (n * (n - 1) / 2) *
                  (Matrix.of fun i j : Fin n ↦ Real.cosh (x i) ^ (n - 1 - j.1)).det)))) *
          ∏ i : Fin n, w (x i)
      _ = (sklyaninWhittakerIntegral .B n w)⁻¹ *
            (((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ n) *
            (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
            ((Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det *
              (Matrix.of fun i j : Fin n ↦ Real.cosh (x i) ^ (n - 1 - j.1)).det) *
            ((∏ i : Fin n, x i) * (∏ i : Fin n, Real.sinh (x i / 2)) *
              ∏ i : Fin n, w (x i)) := by ring
      _ = _ := by rw [htwo_cancel, hdet]; simp only [Finset.prod_mul_distrib]; ring
  | C =>
    have hsh : ∀ t : ℝ, sh (2 * t) = 2 * Real.sinh t := fun t ↦ by
      rw [sh_eq_two_mul_sinh, mul_div_cancel_left₀ _ two_ne_zero]
    have hprod_sh : (∏ i : Fin n, sh (2 * x i)) = (2 : ℝ) ^ n * ∏ i : Fin n, Real.sinh (x i) := by
      simp_rw [hsh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [swEnsembleDensity_def, swEffectiveJointDensity_def, weylGroupOrder_def,
      sklyaninRootFactor_eq, numPosRoots_def, additiveRootProd_C_eq_det,
      multiplicativeRootProd_def, sklyaninEffectiveWeight_def]
    rw [prod_Ioi_sh_pair_eq, ← inv_pow, hprod_sh, det_pow_two_mul_add_one_eq]
    have hdet := det_rev_mul_det_rev_eq_asc (fun i ↦ x i ^ 2) (fun i ↦ Real.cosh (x i))
    calc (sklyaninWhittakerIntegral .C n w)⁻¹ * ((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ *
          ((4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
            (((2 : ℝ) ^ n * ((∏ i : Fin n, x i) *
              (Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det)) *
              ((2 : ℝ) ^ n * (∏ i : Fin n, Real.sinh (x i)) *
                ((2 : ℝ) ^ (n * (n - 1) / 2) *
                  (Matrix.of fun i j : Fin n ↦ Real.cosh (x i) ^ (n - 1 - j.1)).det)))) *
          ∏ i : Fin n, w (x i)
      _ = (sklyaninWhittakerIntegral .C n w)⁻¹ *
            (((2 ^ n * n.factorial : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ n) *
            (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
            ((Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det *
              (Matrix.of fun i j : Fin n ↦ Real.cosh (x i) ^ (n - 1 - j.1)).det) *
            ((2 : ℝ) ^ n * (∏ i : Fin n, x i) * (∏ i : Fin n, Real.sinh (x i)) *
              ∏ i : Fin n, w (x i)) := by ring
      _ = _ := by
          rw [htwo_cancel, hdet]
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  | D =>
    simp only [swEnsembleDensity_def, swEffectiveJointDensity_def, weylGroupOrder_def,
      sklyaninRootFactor_eq, numPosRoots_def, additiveRootProd_D_eq_det,
      multiplicativeRootProd_def, prod_Ioi_sh_pair_eq, sklyaninEffectiveWeight_def]
    rw [← inv_pow, det_pow_two_mul_eq]
    have hdet := det_rev_mul_det_rev_eq_asc (fun i ↦ x i ^ 2) (fun i ↦ Real.cosh (x i))
    have hpowD : ((2 ^ (n - 1) * n.factorial : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (n * (n - 1) / 2) =
        (n.factorial : ℝ)⁻¹ * (2 : ℝ) ^ ((n - 1) * (n - 2) / 2) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_inv, mul_comm ((2 : ℝ) ^ (n - 1))⁻¹, mul_assoc]
      congr 1
      have hexp : n * (n - 1) / 2 = (n - 1) + (n - 1) * (n - 2) / 2 := by
        rcases n with _ | _ | k
        · simp
        · simp
        · have hsub1 : k + 1 + 1 - 1 = k + 1 := rfl
          have hsub2 : k + 1 + 1 - 2 = k := rfl
          rw [hsub1, hsub2]
          have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
          have h2 := Nat.mul_div_cancel'
            (Nat.mul_comm (k + 1) k ▸ even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
          have hq : (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
          have hq2 : 2 * (k + 1) + (k + 1) * k = (k + 1) * (k + 1 + 1) := by ring
          omega
      rw [hexp, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (n - 1) two_ne_zero), one_mul]
    calc (sklyaninWhittakerIntegral .D n w)⁻¹ * ((2 ^ (n - 1) * n.factorial : ℕ) : ℝ)⁻¹ *
          ((4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
            ((Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det *
              ((2 : ℝ) ^ (n * (n - 1) / 2) *
                (Matrix.of fun i j : Fin n ↦ Real.cosh (x i) ^ (n - 1 - j.1)).det))) *
          ∏ i : Fin n, w (x i)
      _ = (sklyaninWhittakerIntegral .D n w)⁻¹ *
            (((2 ^ (n - 1) * n.factorial : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (n * (n - 1) / 2)) *
            (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
            ((Matrix.of fun i j : Fin n ↦ (x i ^ 2) ^ (n - 1 - j.1)).det *
              (Matrix.of fun i j : Fin n ↦ Real.cosh (x i) ^ (n - 1 - j.1)).det) *
            ∏ i : Fin n, w (x i) := by ring
      _ = _ := by rw [hpowD, hdet]; ring

/-! ### Pairing matrix and biorthogonal correlation kernel (eqs. 2.26, 2.28, 2.29) -/

/-- Pairing matrix $M^G_{i,j} = \langle p_i, q_j \rangle_G$ of monic polynomial families `p, q`
with respect to the effective weight `sklyaninEffectiveWeight G n w` (eq. 2.26). -/
noncomputable def swPairingMatrix (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (p q : ℕ → ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    match G with
    | .A => ∫ x : ℝ, (p i.1).eval x * (q j.1).eval (Real.exp x) *
        sklyaninEffectiveWeight .A n w x
    | .B | .C | .D => ∫ x : ℝ, (p i.1).eval (x ^ 2) * (q j.1).eval (Real.cosh x) *
        sklyaninEffectiveWeight G n w x

/-- Definitional unfolding of `swPairingMatrix`. -/
theorem swPairingMatrix_def (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (p q : ℕ → ℝ[X]) (i j : Fin n) :
    swPairingMatrix G n w p q i j =
      match G with
      | .A => ∫ x : ℝ, (p i.1).eval x * (q j.1).eval (Real.exp x) *
          sklyaninEffectiveWeight .A n w x
      | .B | .C | .D => ∫ x : ℝ, (p i.1).eval (x ^ 2) * (q j.1).eval (Real.cosh x) *
          sklyaninEffectiveWeight G n w x := rfl

/-- Biorthogonal correlation kernel $K_G(x, y)$ (eq. 2.29), using the inverse transpose
$\check{M}^G = (M^G)^{-T}$, i.e., $\check{M}^G_{i,j} = ((M^G)^{-1})_{j,i}$, so that
$\sum_j M^G_{i,j} \check{M}^G_{k,j} = \delta_{i,k}$ and $K_G$ is self-reproducing. -/
noncomputable def swKernel (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (p q : ℕ → ℝ[X]) (x y : ℝ) : ℝ :=
  match G with
  | .A => ∑ i : Fin n, ∑ j : Fin n,
      (p i.1).eval x * ((swPairingMatrix .A n w p q)⁻¹ j i) * (q j.1).eval (Real.exp y)
  | .B | .C | .D => ∑ i : Fin n, ∑ j : Fin n,
      (p i.1).eval (x ^ 2) * ((swPairingMatrix G n w p q)⁻¹ j i) * (q j.1).eval (Real.cosh y)

/-- Definitional unfolding of `swKernel`. -/
theorem swKernel_def (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (p q : ℕ → ℝ[X]) (x y : ℝ) :
    swKernel G n w p q x y =
      match G with
      | .A => ∑ i : Fin n, ∑ j : Fin n,
          (p i.1).eval x * ((swPairingMatrix .A n w p q)⁻¹ j i) * (q j.1).eval (Real.exp y)
      | .B | .C | .D => ∑ i : Fin n, ∑ j : Fin n,
          (p i.1).eval (x ^ 2) * ((swPairingMatrix G n w p q)⁻¹ j i) *
            (q j.1).eval (Real.cosh y) := rfl

private noncomputable def swLeftBasis (G : ClassicalRootType) (p : ℕ → ℝ[X]) (i : ℕ) (x : ℝ) : ℝ :=
  match G with
  | .A => (p i).eval x
  | .B | .C | .D => (p i).eval (x ^ 2)

private noncomputable def swRightBasis (G : ClassicalRootType) (q : ℕ → ℝ[X]) (j : ℕ) (y : ℝ) : ℝ :=
  match G with
  | .A => (q j).eval (Real.exp y)
  | .B | .C | .D => (q j).eval (Real.cosh y)

private lemma swPairingMatrix_apply_eq (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (p q : ℕ → ℝ[X]) (i j : Fin n) :
    swPairingMatrix G n w p q i j =
      ∫ x : ℝ, swLeftBasis G p i.1 x * swRightBasis G q j.1 x *
        sklyaninEffectiveWeight G n w x := by
  cases G <;> rfl

private lemma swKernel_apply_eq (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (p q : ℕ → ℝ[X]) (x y : ℝ) :
    swKernel G n w p q x y =
      ∑ i : Fin n, ∑ j : Fin n,
        swLeftBasis G p i.1 x * ((swPairingMatrix G n w p q)⁻¹ j i) * swRightBasis G q j.1 y := by
  cases G <;> rfl

private lemma det_kernel_eq_inv_det_mul_vandermonde {n : ℕ}
    {φ ψ : Fin n → ℝ → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (K : ℝ → ℝ → ℝ) (hK : ∀ x y, K x y = ∑ i : Fin n, ∑ j : Fin n, φ i x * M⁻¹ j i * ψ j y)
    (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det =
      (M.det)⁻¹ *
        (Matrix.of fun i j : Fin n ↦ φ j (x i)).det *
        (Matrix.of fun i j : Fin n ↦ ψ j (x i)).det := by
  let Φ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i a ↦ φ a (x i)
  let Ψ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun b j ↦ ψ b (x j)
  have hmat : (Matrix.of fun i j : Fin n ↦ K (x i) (x j)) = Φ * M⁻¹ᵀ * Ψ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hK, Φ, Ψ,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  have hinv_det : (M⁻¹ᵀ).det = (M.det)⁻¹ := by
    rw [Matrix.det_transpose]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul M hM, Matrix.det_one]
  have hΨ_det : Ψ.det = (Matrix.of fun i j : Fin n ↦ ψ j (x i)).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hinv_det, hΨ_det]
  ring

private lemma det_poly_basis_eq_vandermonde {n : ℕ} {p : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k) (u : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n ↦ (p j.1).eval (u i)).det =
      (Matrix.of fun i j : Fin n ↦ u i ^ j.1).det := by
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde u (fun j : Fin n ↦ p j.1)
    (fun j ↦ hpd j.1) (fun j ↦ hp j.1)]
  rfl

private lemma cancel_Z_prefactor {n_fac Z detM det1 det2 c : ℝ} (hc : c ≠ 0)
    (hZ : Z = c * detM) :
    Z⁻¹ * n_fac * c * det1 * det2 = n_fac * (detM⁻¹ * det1 * det2) := by
  rw [hZ, mul_inv]
  calc (c⁻¹ * detM⁻¹) * n_fac * c * det1 * det2
    _ = (c⁻¹ * c) * (n_fac * (detM⁻¹ * det1 * det2)) := by ring
    _ = n_fac * (detM⁻¹ * det1 * det2) := by rw [inv_mul_cancel₀ hc, one_mul]

/-- **Eq. (2.28)**: the effective-weight joint probability density equals `(n!)⁻¹` times the
determinant of the biorthogonal correlation kernel `swKernel`. -/
theorem swEffectiveJointDensity_eq_det_kernel (G : ClassicalRootType) {n : ℕ}
    (hn : G = .A ∨ 1 ≤ n) {w : ℝ → ℝ}
    (hw_even : G = .A ∨ Function.Even w)
    (hw : ∀ i j : Fin n, match G with
      | .A => Integrable (fun t : ℝ ↦
          t ^ i.1 * Real.exp (((j.1 : ℝ) - ((n : ℝ) - 1) / 2) * t) * w t)
      | .B => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1 / 2) * t) * w t)
      | .C => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1) * t) * w t)
      | .D => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1) * Real.exp ((j.1 : ℝ) * t) * w t))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k)
    (hM : IsUnit (swPairingMatrix G n w p q).det)
    (x : Fin n → ℝ) :
    swEffectiveJointDensity G n w x =
      (n.factorial : ℝ)⁻¹ *
        (Matrix.of fun i j : Fin n ↦ swKernel G n w p q (x i) (x j)).det := by
  have h4pi_ne : (4 * Real.pi ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
  cases G with
  | A =>
    have hZ : sklyaninWhittakerIntegral .A n w =
        (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) * (swPairingMatrix .A n w p q).det :=
      sklyaninWhittakerIntegral_A_eq_det_poly hw hp hpd hq hqd
    have hdetK := det_kernel_eq_inv_det_mul_vandermonde hM (swKernel .A n w p q)
      (swKernel_apply_eq .A n w p q) x
    simp only [swLeftBasis, swRightBasis] at hdetK
    rw [det_poly_basis_eq_vandermonde hp hpd x,
      det_poly_basis_eq_vandermonde hq hqd (fun i ↦ Real.exp (x i))] at hdetK
    rw [swEffectiveJointDensity_def]; dsimp only
    rw [hdetK]
    exact cancel_Z_prefactor (n_fac := (n.factorial : ℝ)⁻¹) (pow_ne_zero _ h4pi_ne) hZ
  | B =>
    have hZ : sklyaninWhittakerIntegral .B n w =
        (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
          (swPairingMatrix .B n w p q).det :=
      sklyaninWhittakerIntegral_B_eq_det_poly (hn.resolve_left (by simp))
        (hw_even.resolve_left (by simp)) hw hp hpd hq hqd
    have hdetK := det_kernel_eq_inv_det_mul_vandermonde hM (swKernel .B n w p q)
      (swKernel_apply_eq .B n w p q) x
    simp only [swLeftBasis, swRightBasis] at hdetK
    rw [det_poly_basis_eq_vandermonde hp hpd (fun i ↦ x i ^ 2),
      det_poly_basis_eq_vandermonde hq hqd (fun i ↦ Real.cosh (x i))] at hdetK
    rw [swEffectiveJointDensity_def]; dsimp only
    rw [hdetK, mul_assoc ((sklyaninWhittakerIntegral .B n w)⁻¹ * (n.factorial : ℝ)⁻¹)
      ((2 : ℝ) ^ _) ((4 * Real.pi ^ 2)⁻¹ ^ _)]
    exact cancel_Z_prefactor (n_fac := (n.factorial : ℝ)⁻¹)
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ h4pi_ne)) hZ
  | C =>
    have hZ : sklyaninWhittakerIntegral .C n w =
        (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
          (swPairingMatrix .C n w p q).det :=
      sklyaninWhittakerIntegral_C_eq_det_poly (hn.resolve_left (by simp))
        (hw_even.resolve_left (by simp)) hw hp hpd hq hqd
    have hdetK := det_kernel_eq_inv_det_mul_vandermonde hM (swKernel .C n w p q)
      (swKernel_apply_eq .C n w p q) x
    simp only [swLeftBasis, swRightBasis] at hdetK
    rw [det_poly_basis_eq_vandermonde hp hpd (fun i ↦ x i ^ 2),
      det_poly_basis_eq_vandermonde hq hqd (fun i ↦ Real.cosh (x i))] at hdetK
    rw [swEffectiveJointDensity_def]; dsimp only
    rw [hdetK, mul_assoc ((sklyaninWhittakerIntegral .C n w)⁻¹ * (n.factorial : ℝ)⁻¹)
      ((2 : ℝ) ^ _) ((4 * Real.pi ^ 2)⁻¹ ^ _)]
    exact cancel_Z_prefactor (n_fac := (n.factorial : ℝ)⁻¹)
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ h4pi_ne)) hZ
  | D =>
    have hZ : sklyaninWhittakerIntegral .D n w =
        (2 : ℝ) ^ ((n - 1) * (n - 2) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
          (swPairingMatrix .D n w p q).det :=
      sklyaninWhittakerIntegral_D_eq_det_poly (hn.resolve_left (by simp))
        (hw_even.resolve_left (by simp)) hw hp hpd hq hqd
    have hdetK := det_kernel_eq_inv_det_mul_vandermonde hM (swKernel .D n w p q)
      (swKernel_apply_eq .D n w p q) x
    simp only [swLeftBasis, swRightBasis] at hdetK
    rw [det_poly_basis_eq_vandermonde hp hpd (fun i ↦ x i ^ 2),
      det_poly_basis_eq_vandermonde hq hqd (fun i ↦ Real.cosh (x i))] at hdetK
    rw [swEffectiveJointDensity_def]; dsimp only
    rw [hdetK, mul_assoc ((sklyaninWhittakerIntegral .D n w)⁻¹ * (n.factorial : ℝ)⁻¹)
      ((2 : ℝ) ^ _) ((4 * Real.pi ^ 2)⁻¹ ^ _)]
    exact cancel_Z_prefactor (n_fac := (n.factorial : ℝ)⁻¹)
      (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ h4pi_ne)) hZ

/-! ### Self-reproducing kernel properties (eq. 2.30) -/

/-- **Eq. (2.30a)**: trace normalization $\int_{\mathbb{R}} K_G(x, x) w_G(x)\,\mathrm{d}x = n$
of the biorthogonal correlation kernel. -/
theorem integral_swKernel_diag (G : ClassicalRootType) {n : ℕ} {w : ℝ → ℝ} {p q : ℕ → ℝ[X]}
    (hint : ∀ i j : Fin n, match G with
      | .A => Integrable (fun t : ℝ ↦
          (p i.1).eval t * (q j.1).eval (Real.exp t) * sklyaninEffectiveWeight .A n w t)
      | .B | .C | .D => Integrable (fun t : ℝ ↦
          (p i.1).eval (t ^ 2) * (q j.1).eval (Real.cosh t) * sklyaninEffectiveWeight G n w t))
    (hM : IsUnit (swPairingMatrix G n w p q).det) :
    ∫ x : ℝ, swKernel G n w p q x x * sklyaninEffectiveWeight G n w x = (n : ℝ) := by
  let M := swPairingMatrix G n w p q
  have hint' : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦
        swLeftBasis G p i.1 x * swRightBasis G q j.1 x * sklyaninEffectiveWeight G n w x) := by
    intro i j; cases G <;> exact hint i j
  have hfn : (fun x : ℝ ↦ swKernel G n w p q x x * sklyaninEffectiveWeight G n w x) =
      fun x : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
        M⁻¹ j i * (swLeftBasis G p i.1 x * swRightBasis G q j.1 x *
          sklyaninEffectiveWeight G n w x) := by
    ext x; simp only [swKernel_apply_eq, M, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint' i j).const_mul _]
  have hinner (i : Fin n) :
      (∫ x : ℝ, ∑ j : Fin n,
        M⁻¹ j i * (swLeftBasis G p i.1 x * swRightBasis G q j.1 x *
          sklyaninEffectiveWeight G n w x)) =
      ∑ j : Fin n, M⁻¹ j i * M i j := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint' i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← swPairingMatrix_apply_eq]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
  have hrow : ∀ j : Fin n, ∑ i : Fin n, M⁻¹ j i * M i j = (1 : ℝ) := by
    intro j
    have hmul : (M⁻¹ * M) j j = (1 : Matrix (Fin n) (Fin n) ℝ) j j :=
      congrFun (congrFun (Matrix.nonsing_inv_mul M hM) j) j
    simpa [Matrix.mul_apply] using hmul
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Eq. (2.30b)**: reproducing property
$\int_{\mathbb{R}} K_G(x, y) K_G(y, z) w_G(y)\,\mathrm{d}y = K_G(x, z)$. -/
theorem integral_swKernel_mul_swKernel (G : ClassicalRootType) {n : ℕ} {w : ℝ → ℝ}
    {p q : ℕ → ℝ[X]}
    (hint : ∀ i j : Fin n, match G with
      | .A => Integrable (fun t : ℝ ↦
          (p i.1).eval t * (q j.1).eval (Real.exp t) * sklyaninEffectiveWeight .A n w t)
      | .B | .C | .D => Integrable (fun t : ℝ ↦
          (p i.1).eval (t ^ 2) * (q j.1).eval (Real.cosh t) * sklyaninEffectiveWeight G n w t))
    (hM : IsUnit (swPairingMatrix G n w p q).det)
    (x z : ℝ) :
    ∫ y : ℝ, swKernel G n w p q x y * swKernel G n w p q y z *
      sklyaninEffectiveWeight G n w y = swKernel G n w p q x z := by
  let M := swPairingMatrix G n w p q
  let φ := swLeftBasis G p
  let ψ := swRightBasis G q
  let μ := sklyaninEffectiveWeight G n w
  have hint' : ∀ i j : Fin n, Integrable (fun y : ℝ ↦ φ i.1 y * ψ j.1 y * μ y) := by
    intro i j; cases G <;> exact hint i j
  have hfn : (fun y : ℝ ↦ swKernel G n w p q x y * swKernel G n w p q y z * μ y) =
      fun y : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (φ i.1 x * M⁻¹ j i * M⁻¹ l k * ψ l.1 z) * (φ k.1 y * ψ j.1 y * μ y) := by
    ext y
    simp only [swKernel_apply_eq, M, φ, ψ]
    refine ((congrArg (· * μ y) (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ _)).trans
      (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ (μ y))).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine ((congrArg (· * μ y) (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ _)).trans
      (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ (μ y))).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfn,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦
            (hint' k j).const_mul (φ i.1 x * M⁻¹ j i * M⁻¹ l k * ψ l.1 z),
    swKernel_apply_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner_j (j : Fin n) :
      (∫ y : ℝ, ∑ k : Fin n, ∑ l' : Fin n,
        (φ i.1 x * M⁻¹ j i * M⁻¹ l' k * ψ l'.1 z) * (φ k.1 y * ψ j.1 y * μ y)) =
      ∑ l' : Fin n, ∑ k : Fin n,
        φ i.1 x * M⁻¹ j i * M⁻¹ l' k * ψ l'.1 z * M k j := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l' _ ↦
          (hint' k j).const_mul (φ i.1 x * M⁻¹ j i * M⁻¹ l' k * ψ l'.1 z),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    refine (integral_finsetSum Finset.univ fun k _ ↦
      (hint' l' j).const_mul (φ i.1 x * M⁻¹ j i * M⁻¹ k l' * ψ k.1 z)).trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← swPairingMatrix_apply_eq]
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun l' _ ↦
          (hint' k j).const_mul (φ i.1 x * M⁻¹ j i * M⁻¹ l' k * ψ l'.1 z),
    Finset.sum_congr rfl fun j _ ↦ hinner_j j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmid : ∑ j : Fin n, ∑ k : Fin n,
      φ i.1 x * M⁻¹ j i * M⁻¹ l k * ψ l.1 z * M k j =
      φ i.1 x * M⁻¹ l i * ψ l.1 z := by
    have hfactor : ∀ j k : Fin n,
        φ i.1 x * M⁻¹ j i * M⁻¹ l k * ψ l.1 z * M k j =
        (φ i.1 x * ψ l.1 z) * (M⁻¹ l k * (M k j * M⁻¹ j i)) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hfactor j k]
    have hpull : (∑ j : Fin n, ∑ k : Fin n,
        (φ i.1 x * ψ l.1 z) * (M⁻¹ l k * (M k j * M⁻¹ j i))) =
        (φ i.1 x * ψ l.1 z) * ∑ j : Fin n, ∑ k : Fin n, M⁻¹ l k * (M k j * M⁻¹ j i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hpull]
    have hinv3 : (M⁻¹ * (M * M⁻¹)) l i = M⁻¹ l i := by
      rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]
    have hsum_inv3 : (∑ j : Fin n, ∑ k : Fin n, M⁻¹ l k * (M k j * M⁻¹ j i)) = M⁻¹ l i := by
      rw [Finset.sum_comm]
      simpa [Matrix.mul_apply, Finset.mul_sum] using hinv3
    rw [hsum_inv3]
    ring
  rw [hmid]

/-! ### Dyson--Mehta--Gaudin marginalization and $k$-point correlations (Proposition 2.10) -/

private lemma castSucc_succAbove_castSucc {m : ℕ} (a : Fin (m + 1)) (r : Fin m) :
    a.castSucc.succAbove r.castSucc = (a.succAbove r).castSucc := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs
  · simp only [Fin.val_castSucc]
  · simp only [Fin.val_castSucc, Fin.val_succ]

private lemma castSucc_succAbove_last {m : ℕ} (a : Fin (m + 1)) :
    a.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs
  · have := a.isLt; omega
  · simp only [Fin.val_succ, Fin.val_last]

/-- **Dyson--Mehta--Gaudin marginalization lemma**: integrating an `(m + 1) × (m + 1)` determinant
of a self-reproducing kernel `K` with trace `n` over its last variable multiplies the `m × m`
minor determinant by `n - m`. -/
theorem integral_det_kernel_snoc {n m : ℕ} {K : ℝ → ℝ → ℝ} {μ : ℝ → ℝ}
    (hdiag_int : Integrable (fun t : ℝ ↦ K t t * μ t))
    (hprod_int : ∀ u v : ℝ, Integrable (fun t : ℝ ↦ K u t * K t v * μ t))
    (hdiag : ∫ t : ℝ, K t t * μ t = (n : ℝ))
    (hrepro : ∀ u v : ℝ, ∫ t : ℝ, K u t * K t v * μ t = K u v)
    (z : Fin m → ℝ) :
    ∫ t : ℝ,
      (Matrix.of fun i j : Fin (m + 1) ↦
        K ((Fin.snoc z t : Fin (m + 1) → ℝ) i) ((Fin.snoc z t : Fin (m + 1) → ℝ) j)).det * μ t =
      ((n : ℝ) - (m : ℝ)) * (Matrix.of fun i j : Fin m ↦ K (z i) (z j)).det := by
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m ↦ K (z i) (z j)
  have hexp (t : ℝ) :
      (Matrix.of fun i j : Fin (m + 1) ↦
        K ((Fin.snoc z t : Fin (m + 1) → ℝ) i) ((Fin.snoc z t : Fin (m + 1) → ℝ) j)).det * μ t =
        B.det * (K t t * μ t) +
          ∑ a : Fin m,
            (-1 : ℝ) ^ (a.1 + m) * K (z a) t *
              ((Matrix.of fun i j : Fin (m + 1) ↦
                K ((Fin.snoc z t : Fin (m + 1) → ℝ) i)
                  ((Fin.snoc z t : Fin (m + 1) → ℝ) j)).submatrix
                a.castSucc.succAbove Fin.castSucc).det * μ t := by
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j : Fin (m + 1) ↦
        K ((Fin.snoc z t : Fin (m + 1) → ℝ) i) ((Fin.snoc z t : Fin (m + 1) → ℝ) j)
    change A.det * μ t = _
    rw [Matrix.det_succ_column A (Fin.last m), Fin.sum_univ_castSucc, add_mul, Finset.sum_mul,
      add_comm]
    congr 1
    · have hsign : (-1 : ℝ) ^ ((Fin.last m).1 + (Fin.last m).1) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
      have hsub : A.submatrix (Fin.last m).succAbove (Fin.last m).succAbove = B := by
        ext i j; simp [A, B]
      simp only [A, Matrix.of_apply, Fin.snoc_last, hsign, one_mul, hsub]
      ring
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hlast : (Fin.last m).succAbove = Fin.castSucc := Fin.succAbove_last
      simp only [A, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, hlast, Fin.val_castSucc,
        Fin.val_last]
  have hterm_int (a : Fin m) :
      Integrable (fun t : ℝ ↦
        (-1 : ℝ) ^ (a.1 + m) * K (z a) t *
          ((Matrix.of fun i j : Fin (m + 1) ↦
            K ((Fin.snoc z t : Fin (m + 1) → ℝ) i)
              ((Fin.snoc z t : Fin (m + 1) → ℝ) j)).submatrix
            a.castSucc.succAbove Fin.castSucc).det * μ t) ∧
      (∫ t : ℝ,
        (-1 : ℝ) ^ (a.1 + m) * K (z a) t *
          ((Matrix.of fun i j : Fin (m + 1) ↦
            K ((Fin.snoc z t : Fin (m + 1) → ℝ) i)
              ((Fin.snoc z t : Fin (m + 1) → ℝ) j)).submatrix
            a.castSucc.succAbove Fin.castSucc).det * μ t) = -B.det := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt a.2))
    have hrow (t : ℝ) :
        (-1 : ℝ) ^ (a.1 + (m' + 1)) * K (z a) t *
          ((Matrix.of fun i j : Fin (m' + 2) ↦
            K ((Fin.snoc z t : Fin (m' + 2) → ℝ) i)
              ((Fin.snoc z t : Fin (m' + 2) → ℝ) j)).submatrix
            a.castSucc.succAbove Fin.castSucc).det * μ t =
        ∑ b : Fin (m' + 1),
          ((-1 : ℝ) ^ (a.1 + b.1 + 1) * (B.submatrix a.succAbove b.succAbove).det) *
            (K (z a) t * K t (z b) * μ t) := by
      rw [Matrix.det_succ_row _ (Fin.last m'), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hminor :
          (((Matrix.of fun i j : Fin (m' + 2) ↦
            K ((Fin.snoc z t : Fin (m' + 2) → ℝ) i)
              ((Fin.snoc z t : Fin (m' + 2) → ℝ) j)).submatrix
            a.castSucc.succAbove Fin.castSucc).submatrix
              (Fin.last m').succAbove b.succAbove) =
          B.submatrix a.succAbove b.succAbove := by
        ext r c
        have hlast : (Fin.last m').succAbove = Fin.castSucc := Fin.succAbove_last
        simp only [Matrix.submatrix_apply, Matrix.of_apply, hlast, castSucc_succAbove_castSucc,
          Fin.snoc_castSucc, B]
      simp only [Matrix.submatrix_apply, Matrix.of_apply, castSucc_succAbove_last, Fin.snoc_last,
        Fin.snoc_castSucc, hminor, Fin.val_last]
      have hpow : (-1 : ℝ) ^ (a.1 + (m' + 1)) * (-1 : ℝ) ^ (m' + b.1) =
          (-1 : ℝ) ^ (a.1 + b.1 + 1) := by
        rw [← pow_add, show a.1 + (m' + 1) + (m' + b.1) = (a.1 + b.1 + 1) + 2 * m' by omega,
          pow_add, pow_mul]
        norm_num
      calc (-1 : ℝ) ^ (a.1 + (m' + 1)) * K (z a) t *
            ((-1 : ℝ) ^ (m' + b.1) * K t (z b) * (B.submatrix a.succAbove b.succAbove).det) * μ t
        _ = ((-1 : ℝ) ^ (a.1 + (m' + 1)) * (-1 : ℝ) ^ (m' + b.1)) *
              (B.submatrix a.succAbove b.succAbove).det * (K (z a) t * K t (z b) * μ t) := by ring
        _ = _ := by rw [hpow]
    simp_rw [hrow]
    refine ⟨integrable_finsetSum Finset.univ fun b _ ↦ (hprod_int (z a) (z b)).const_mul _, ?_⟩
    rw [integral_finsetSum Finset.univ fun b _ ↦ (hprod_int (z a) (z b)).const_mul _]
    simp_rw [integral_const_mul, hrepro]
    have hlap := congrArg (fun x ↦ -x) (Matrix.det_succ_row B a)
    rw [← Finset.sum_neg_distrib] at hlap
    rw [hlap]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpow1 : (-1 : ℝ) ^ (a.1 + b.1 + 1) = -((-1 : ℝ) ^ (a.1 + b.1)) := by
      rw [pow_succ]; ring
    simp only [B, Matrix.of_apply, hpow1]
    ring
  simp_rw [hexp]
  rw [integral_add (hdiag_int.const_mul B.det)
      (integrable_finsetSum Finset.univ fun a _ ↦ (hterm_int a).1),
    integral_const_mul, hdiag,
    integral_finsetSum Finset.univ fun a _ ↦ (hterm_int a).1]
  simp_rw [fun a ↦ (hterm_int a).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The $k$-point correlation function $\rho_{G,k}(x_1,\dots,x_k)$ of the Sklyanin--Whittaker
ensemble (eq. 2.31). -/
noncomputable def swCorrelation (G : ClassicalRootType) (n k : ℕ) (hk : k ≤ n)
    (w : ℝ → ℝ) (x : Fin k → ℝ) : ℝ :=
  ((n.factorial / (n - k).factorial : ℕ) : ℝ) *
    ∫ y : Fin (n - k) → ℝ,
      swEffectiveJointDensity G n w
        (fun i : Fin n ↦ Fin.append x y (finCongr (Nat.add_sub_of_le hk).symm i)) *
        ∏ l : Fin (n - k), sklyaninEffectiveWeight G n w (y l)

/-- Definitional unfolding of `swCorrelation`. -/
theorem swCorrelation_def (G : ClassicalRootType) (n k : ℕ) (hk : k ≤ n)
    (w : ℝ → ℝ) (x : Fin k → ℝ) :
    swCorrelation G n k hk w x =
      ((n.factorial / (n - k).factorial : ℕ) : ℝ) *
        ∫ y : Fin (n - k) → ℝ,
          swEffectiveJointDensity G n w
            (fun i : Fin n ↦ Fin.append x y (finCongr (Nat.add_sub_of_le hk).symm i)) *
            ∏ l : Fin (n - k), sklyaninEffectiveWeight G n w (y l) := rfl

private lemma exp_cosh_bound (b : ℕ) (t : ℝ) :
    0 ≤ Real.cosh t ^ b ∧ Real.cosh t ^ b ≤ Real.exp ((b : ℝ) * t) + Real.exp (-((b : ℝ) * t)) := by
  refine ⟨pow_nonneg (le_of_lt (Real.cosh_pos t)) b, ?_⟩
  have hcosh_le : Real.cosh t ≤ max (Real.exp t) (Real.exp (-t)) := by
    rw [Real.cosh_eq]
    have h1 := le_max_left (Real.exp t) (Real.exp (-t))
    have h2 := le_max_right (Real.exp t) (Real.exp (-t))
    linarith
  rcases le_total 0 t with ht | ht
  · have hmax : max (Real.exp t) (Real.exp (-t)) = Real.exp t :=
      max_eq_left (Real.exp_le_exp.mpr (by linarith))
    calc Real.cosh t ^ b ≤ (Real.exp t) ^ b :=
          pow_le_pow_left₀ (le_of_lt (Real.cosh_pos t)) (hmax ▸ hcosh_le) b
      _ = Real.exp ((b : ℝ) * t) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((b : ℝ) * t) + Real.exp (-((b : ℝ) * t)) :=
          le_add_of_nonneg_right (le_of_lt (Real.exp_pos _))
  · have hmax : max (Real.exp t) (Real.exp (-t)) = Real.exp (-t) :=
      max_eq_right (Real.exp_le_exp.mpr (by linarith))
    calc Real.cosh t ^ b ≤ (Real.exp (-t)) ^ b :=
          pow_le_pow_left₀ (le_of_lt (Real.cosh_pos t)) (hmax ▸ hcosh_le) b
      _ = Real.exp (-((b : ℝ) * t)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp ((b : ℝ) * t) + Real.exp (-((b : ℝ) * t)) :=
          le_add_of_nonneg_left (le_of_lt (Real.exp_pos _))

private lemma exp_add_neg_exp_mono {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (t : ℝ) :
    Real.exp (α * t) + Real.exp (-(α * t)) ≤ Real.exp (β * t) + Real.exp (-(β * t)) := by
  have hdiff : (Real.exp (β * t) + Real.exp (-(β * t))) -
      (Real.exp (α * t) + Real.exp (-(α * t))) =
      (Real.exp (β * t) - Real.exp (α * t)) * (1 - Real.exp (-((α + β) * t))) := by
    have he1 : Real.exp (β * t) * Real.exp (-((α + β) * t)) = Real.exp (-(α * t)) := by
      rw [← Real.exp_add]; congr 1; ring_nf
    have he2 : Real.exp (α * t) * Real.exp (-((α + β) * t)) = Real.exp (-(β * t)) := by
      rw [← Real.exp_add]; congr 1; ring_nf
    calc (Real.exp (β * t) + Real.exp (-(β * t))) -
          (Real.exp (α * t) + Real.exp (-(α * t)))
      _ = Real.exp (β * t) - Real.exp (β * t) * Real.exp (-((α + β) * t)) -
            Real.exp (α * t) + Real.exp (α * t) * Real.exp (-((α + β) * t)) := by
          rw [he1, he2]; ring
      _ = (Real.exp (β * t) - Real.exp (α * t)) * (1 - Real.exp (-((α + β) * t))) := by ring
  have hnonneg : 0 ≤ (Real.exp (β * t) - Real.exp (α * t)) * (1 - Real.exp (-((α + β) * t))) := by
    rcases le_total 0 t with ht | ht
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hαβ ht)))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hαβ ht)))
        (sub_nonpos.mpr (Real.one_le_exp (by nlinarith)))
  linarith

private lemma integrable_neg_exp_even {w : ℝ → ℝ} (hw_even : Function.Even w)
    {m : ℕ} {s : ℝ} (h : Integrable (fun t : ℝ ↦ t ^ m * Real.exp (s * t) * w t)) :
    Integrable (fun t : ℝ ↦ t ^ m * Real.exp (-s * t) * w t) := by
  have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg (G := ℝ)).measurableEmbedding
    (g := fun t : ℝ ↦ t ^ m * Real.exp (s * t) * w t)).mpr h
  have h2 : (fun t : ℝ ↦ t ^ m * Real.exp (-s * t) * w t) =
      fun t : ℝ ↦ (-1 : ℝ) ^ m * ((-t) ^ m * Real.exp (s * (-t)) * w (-t)) := by
    ext t
    have hpow : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * t ^ m) = t ^ m := by
      rw [← mul_assoc, ← pow_add, ← two_mul]; simp
    have hrhs : (-1 : ℝ) ^ m * ((-t) ^ m * Real.exp (s * (-t)) * w (-t)) =
        ((-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * t ^ m)) * Real.exp (-s * t) * w t := by
      rw [hw_even t, neg_pow, show s * (-t) = -s * t by ring]; ring
    rw [hrhs, hpow]
  rw [h2]; exact hneg.const_mul _

private lemma integrable_swPairing_of_moments (G : ClassicalRootType) {n : ℕ}
    (hn : G = .A ∨ 1 ≤ n) {w : ℝ → ℝ} (hw_even : G = .A ∨ Function.Even w)
    (hw : ∀ i j : Fin n, match G with
      | .A => Integrable (fun t : ℝ ↦
          t ^ i.1 * Real.exp (((j.1 : ℝ) - ((n : ℝ) - 1) / 2) * t) * w t)
      | .B => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1 / 2) * t) * w t)
      | .C => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1) * t) * w t)
      | .D => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1) * Real.exp ((j.1 : ℝ) * t) * w t))
    {p q : ℕ → ℝ[X]} (hpd : ∀ k, (p k).natDegree = k) (hqd : ∀ k, (q k).natDegree = k) :
    ∀ i j : Fin n,
      Integrable (fun t : ℝ ↦
        swLeftBasis G p i.1 t * swRightBasis G q j.1 t * sklyaninEffectiveWeight G n w t) := by
  have poly_expand (k : ℕ) (hk : k < n) (r : ℝ[X]) (hr : r.natDegree = k) (u : ℝ) :
      r.eval u = ∑ a : Fin n, r.coeff a.1 * u ^ a.1 := by
    rw [Polynomial.eval_eq_sum_range' (hr ▸ hk),
      ← Fin.sum_univ_eq_sum_range (fun m ↦ r.coeff m * u ^ m) n]
  have exp_dom {m : ℕ} {s C : ℝ} (hC : 0 ≤ C)
      (hp_int : Integrable (fun t : ℝ ↦ t ^ m * Real.exp (s * t) * w t))
      (hm_int : Integrable (fun t : ℝ ↦ t ^ m * Real.exp (-s * t) * w t))
      {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
      (hg_bd : ∀ t : ℝ, ‖g t‖ ≤
        C * (|t| ^ m * (Real.exp (s * t) + Real.exp (-s * t)) * |w t|)) :
      Integrable g := by
    refine Integrable.mono' ((hp_int.norm.add hm_int.norm).const_mul C) hg_meas
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hnorm (r : ℝ) : ‖t ^ m * Real.exp (r * t) * w t‖ =
        |t| ^ m * Real.exp (r * t) * |w t| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    simp only [Pi.add_apply, hnorm]
    calc ‖g t‖ ≤ C * (|t| ^ m * (Real.exp (s * t) + Real.exp (-s * t)) * |w t|) := hg_bd t
      _ = C * (|t| ^ m * Real.exp (s * t) * |w t| +
            |t| ^ m * Real.exp (-s * t) * |w t|) := by ring
  have cosh_prod_le (b jmax : Fin n) (hbj_nat : b.1 ≤ jmax.1) {d : ℝ} (hd0 : 0 ≤ d) (t : ℝ) :
      (Real.exp ((b.1 : ℝ) * t) + Real.exp (-((b.1 : ℝ) * t))) *
          (Real.exp (d * t) + Real.exp (-(d * t))) ≤
        2 * (Real.exp (((jmax.1 : ℝ) + d) * t) + Real.exp (-(((jmax.1 : ℝ) + d) * t))) := by
    have e1 : Real.exp ((b.1 : ℝ) * t) * Real.exp (d * t) =
        Real.exp (((b.1 : ℝ) + d) * t) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-((b.1 : ℝ) * t)) * Real.exp (-(d * t)) =
        Real.exp (-(((b.1 : ℝ) + d) * t)) := by rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp ((b.1 : ℝ) * t) * Real.exp (-(d * t)) =
        Real.exp (((b.1 : ℝ) - d) * t) := by rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-((b.1 : ℝ) * t)) * Real.exp (d * t) =
        Real.exp (-(((b.1 : ℝ) - d) * t)) := by rw [← Real.exp_add]; congr 1; ring
    have hbj : (b.1 : ℝ) ≤ (jmax.1 : ℝ) := Nat.cast_le.mpr hbj_nat
    have hm1 := exp_add_neg_exp_mono (α := (b.1 : ℝ) + d) (β := (jmax.1 : ℝ) + d)
      (by linarith [Nat.cast_nonneg (α := ℝ) b.1]) (by linarith) t
    have hm2 : Real.exp (((b.1 : ℝ) - d) * t) + Real.exp (-(((b.1 : ℝ) - d) * t)) ≤
        Real.exp (((jmax.1 : ℝ) + d) * t) + Real.exp (-(((jmax.1 : ℝ) + d) * t)) := by
      rcases le_total d (b.1 : ℝ) with hdb | hdb
      · exact exp_add_neg_exp_mono (by linarith) (by linarith) t
      · have hflip : Real.exp (((b.1 : ℝ) - d) * t) + Real.exp (-(((b.1 : ℝ) - d) * t)) =
            Real.exp ((d - (b.1 : ℝ)) * t) + Real.exp (-((d - (b.1 : ℝ)) * t)) := by
          rw [show ((b.1 : ℝ) - d) * t = -((d - (b.1 : ℝ)) * t) by ring,
            show -(-((d - (b.1 : ℝ)) * t)) = (d - (b.1 : ℝ)) * t by ring, add_comm]
        rw [hflip]
        exact exp_add_neg_exp_mono (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) b.1]) t
    calc (Real.exp ((b.1 : ℝ) * t) + Real.exp (-((b.1 : ℝ) * t))) *
          (Real.exp (d * t) + Real.exp (-(d * t)))
      _ = (Real.exp (((b.1 : ℝ) + d) * t) + Real.exp (-(((b.1 : ℝ) + d) * t))) +
            (Real.exp (((b.1 : ℝ) - d) * t) + Real.exp (-(((b.1 : ℝ) - d) * t))) := by
          rw [← e1, ← e2, ← e3, ← e4]; ring
      _ ≤ _ := by linarith
  have sinh_abs_le (d t : ℝ) :
      |Real.sinh (d * t)| ≤ Real.exp (d * t) + Real.exp (-(d * t)) := by
    rw [Real.sinh_eq]
    calc |(Real.exp (d * t) - Real.exp (-(d * t))) / 2|
      _ ≤ (|Real.exp (d * t)| + |Real.exp (-(d * t))|) / 2 := by
          rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
      _ = (Real.exp (d * t) + Real.exp (-(d * t))) / 2 := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (d * t) + Real.exp (-(d * t)) := by
          linarith [Real.exp_pos (d * t), Real.exp_pos (-(d * t))]
  have expand_bcd (G' : ClassicalRootType) (hG' : G' ≠ .A) (i j : Fin n)
      (hmon : ∀ a b : Fin n, Integrable (fun t : ℝ ↦
        (t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * sklyaninEffectiveWeight G' n w t)) :
      Integrable (fun t : ℝ ↦
        swLeftBasis G' p i.1 t * swRightBasis G' q j.1 t * sklyaninEffectiveWeight G' n w t) := by
    have hfn : (fun t : ℝ ↦
        swLeftBasis G' p i.1 t * swRightBasis G' q j.1 t * sklyaninEffectiveWeight G' n w t) =
        fun t : ℝ ↦ ∑ a : Fin n, ∑ b : Fin n,
          ((p i.1).coeff a.1 * (q j.1).coeff b.1) *
            ((t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * sklyaninEffectiveWeight G' n w t) := by
      ext t
      have hL : swLeftBasis G' p i.1 t = ∑ a : Fin n, (p i.1).coeff a.1 * (t ^ 2) ^ a.1 := by
        cases G' with
        | A => exact absurd rfl hG'
        | B | C | D => exact poly_expand i.1 i.2 (p i.1) (hpd i.1) (t ^ 2)
      have hR : swRightBasis G' q j.1 t = ∑ b : Fin n, (q j.1).coeff b.1 * Real.cosh t ^ b.1 := by
        cases G' with
        | A => exact absurd rfl hG'
        | B | C | D => exact poly_expand j.1 j.2 (q j.1) (hqd j.1) (Real.cosh t)
      rw [hL, hR, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfn]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hmon a b).const_mul _
  cases G with
  | A =>
    intro i j
    have hfn : (fun t : ℝ ↦
        swLeftBasis .A p i.1 t * swRightBasis .A q j.1 t * sklyaninEffectiveWeight .A n w t) =
        fun t : ℝ ↦ ∑ a : Fin n, ∑ b : Fin n,
          ((p i.1).coeff a.1 * (q j.1).coeff b.1) *
            (t ^ a.1 * Real.exp (((b.1 : ℝ) - ((n : ℝ) - 1) / 2) * t) * w t) := by
      ext t
      simp only [swLeftBasis, swRightBasis, sklyaninEffectiveWeight_def]
      rw [poly_expand i.1 i.2 (p i.1) (hpd i.1) t,
        poly_expand j.1 j.2 (q j.1) (hqd j.1) (Real.exp t),
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hreassoc : (p i.1).coeff a.1 * t ^ a.1 * ((q j.1).coeff b.1 * Real.exp ((b.1 : ℝ) * t)) *
          (Real.exp (-(((n : ℝ) - 1) / 2) * t) * w t) =
          (p i.1).coeff a.1 * (q j.1).coeff b.1 *
            (t ^ a.1 * Real.exp ((b.1 : ℝ) * t + -(((n : ℝ) - 1) / 2) * t) * w t) := by
        rw [Real.exp_add]; ring
      rw [← Real.exp_nat_mul, hreassoc]
      refine congrArg
        (fun u ↦ (p i.1).coeff a.1 * (q j.1).coeff b.1 * (t ^ a.1 * Real.exp u * w t)) ?_
      ring
    rw [hfn]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hw a b).const_mul _
  | B =>
    have hn' : 1 ≤ n := hn.resolve_left (by simp)
    have hev' : Function.Even w := hw_even.resolve_left (by simp)
    let jmax : Fin n := ⟨n - 1, Nat.sub_lt hn' Nat.one_pos⟩
    refine fun i j ↦ expand_bcd .B (by simp) i j fun a b ↦ ?_
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * sklyaninEffectiveWeight .B n w t)
        volume := by
      have hc : Continuous fun t : ℝ ↦
          Real.cosh t ^ b.1 * Real.sinh (t / 2) * Real.exp (-(((jmax.1 : ℝ) + 1 / 2) * t)) := by
        fun_prop
      refine (hc.aestronglyMeasurable.mul (hw a jmax).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [sklyaninEffectiveWeight_def]
      have hexp1 : Real.exp (-(((jmax.1 : ℝ) + 1 / 2) * t)) *
          Real.exp (((jmax.1 : ℝ) + 1 / 2) * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.cosh t ^ b.1 * Real.sinh (t / 2) * Real.exp (-(((jmax.1 : ℝ) + 1 / 2) * t)) *
            (t ^ (2 * a.1 + 1) * Real.exp (((jmax.1 : ℝ) + 1 / 2) * t) * w t)
        _ = (t ^ (2 * a.1 + 1) * Real.cosh t ^ b.1 * Real.sinh (t / 2) * w t) *
              (Real.exp (-(((jmax.1 : ℝ) + 1 / 2) * t)) *
                Real.exp (((jmax.1 : ℝ) + 1 / 2) * t)) := by ring
        _ = (t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * (t * Real.sinh (t / 2) * w t) := by
            rw [hexp1, mul_one, pow_succ, ← pow_mul]; ring
    refine exp_dom (by norm_num : (0 : ℝ) ≤ 2)
      (hw a jmax) (integrable_neg_exp_even hev' (hw a jmax)) hmeas fun t ↦ ?_
    obtain ⟨h0, hcb⟩ := exp_cosh_bound b.1 t
    have hsinh : |Real.sinh (t / 2)| ≤
        Real.exp ((1 / 2 : ℝ) * t) + Real.exp (-((1 / 2 : ℝ) * t)) := by
      simpa [div_eq_inv_mul] using sinh_abs_le (1 / 2 : ℝ) t
    have hprod := cosh_prod_le b jmax (Nat.le_pred_of_lt b.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) t
    rw [Real.norm_eq_abs, sklyaninEffectiveWeight_def, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_pow, abs_pow, ← pow_mul, abs_of_nonneg h0]
    have hpow_eq : |t| ^ (2 * a.1) * |t| = |t| ^ (2 * a.1 + 1) := by rw [pow_succ]
    calc |t| ^ (2 * a.1) * Real.cosh t ^ b.1 * (|t| * |Real.sinh (t / 2)| * |w t|)
      _ = (|t| ^ (2 * a.1) * |t|) * (Real.cosh t ^ b.1 * |Real.sinh (t / 2)|) * |w t| := by ring
      _ ≤ |t| ^ (2 * a.1 + 1) *
            ((Real.exp ((b.1 : ℝ) * t) + Real.exp (-((b.1 : ℝ) * t))) *
              (Real.exp ((1 / 2 : ℝ) * t) + Real.exp (-((1 / 2 : ℝ) * t)))) * |w t| := by
          rw [hpow_eq]; gcongr
      _ ≤ |t| ^ (2 * a.1 + 1) *
            (2 * (Real.exp (((jmax.1 : ℝ) + 1 / 2) * t) +
              Real.exp (-(((jmax.1 : ℝ) + 1 / 2) * t)))) * |w t| := by gcongr
      _ = 2 * (|t| ^ (2 * a.1 + 1) *
            (Real.exp (((jmax.1 : ℝ) + 1 / 2) * t) +
              Real.exp (-((jmax.1 : ℝ) + 1 / 2) * t)) * |w t|) := by
          rw [show -(((jmax.1 : ℝ) + 1 / 2) * t) = -((jmax.1 : ℝ) + 1 / 2) * t by ring]; ring
  | C =>
    have hn' : 1 ≤ n := hn.resolve_left (by simp)
    have hev' : Function.Even w := hw_even.resolve_left (by simp)
    let jmax : Fin n := ⟨n - 1, Nat.sub_lt hn' Nat.one_pos⟩
    refine fun i j ↦ expand_bcd .C (by simp) i j fun a b ↦ ?_
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * sklyaninEffectiveWeight .C n w t)
        volume := by
      have hc : Continuous fun t : ℝ ↦
          2 * Real.cosh t ^ b.1 * Real.sinh t * Real.exp (-(((jmax.1 : ℝ) + 1) * t)) := by
        fun_prop
      refine (hc.aestronglyMeasurable.mul (hw a jmax).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [sklyaninEffectiveWeight_def]
      have hexp1 : Real.exp (-(((jmax.1 : ℝ) + 1) * t)) *
          Real.exp (((jmax.1 : ℝ) + 1) * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc 2 * Real.cosh t ^ b.1 * Real.sinh t * Real.exp (-(((jmax.1 : ℝ) + 1) * t)) *
            (t ^ (2 * a.1 + 1) * Real.exp (((jmax.1 : ℝ) + 1) * t) * w t)
        _ = (2 * t ^ (2 * a.1 + 1) * Real.cosh t ^ b.1 * Real.sinh t * w t) *
              (Real.exp (-(((jmax.1 : ℝ) + 1) * t)) *
                Real.exp (((jmax.1 : ℝ) + 1) * t)) := by ring
        _ = (t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * (2 * t * Real.sinh t * w t) := by
            rw [hexp1, mul_one, pow_succ, ← pow_mul]; ring
    refine exp_dom (by norm_num : (0 : ℝ) ≤ 4)
      (hw a jmax) (integrable_neg_exp_even hev' (hw a jmax)) hmeas fun t ↦ ?_
    obtain ⟨h0, hcb⟩ := exp_cosh_bound b.1 t
    have hsinh : |Real.sinh t| ≤ Real.exp (1 * t) + Real.exp (-(1 * t)) := by
      simpa using sinh_abs_le 1 t
    have hprod := cosh_prod_le b jmax (Nat.le_pred_of_lt b.2) zero_le_one t
    rw [Real.norm_eq_abs, sklyaninEffectiveWeight_def, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_mul, abs_two, abs_pow, abs_pow, ← pow_mul, abs_of_nonneg h0]
    have hpow_eq : |t| ^ (2 * a.1) * |t| = |t| ^ (2 * a.1 + 1) := by rw [pow_succ]
    calc |t| ^ (2 * a.1) * Real.cosh t ^ b.1 * (2 * |t| * |Real.sinh t| * |w t|)
      _ = 2 * ((|t| ^ (2 * a.1) * |t|) * (Real.cosh t ^ b.1 * |Real.sinh t|) * |w t|) := by ring
      _ ≤ 2 * (|t| ^ (2 * a.1 + 1) *
            ((Real.exp ((b.1 : ℝ) * t) + Real.exp (-((b.1 : ℝ) * t))) *
              (Real.exp (1 * t) + Real.exp (-(1 * t)))) * |w t|) := by
          rw [hpow_eq]; gcongr
      _ ≤ 2 * (|t| ^ (2 * a.1 + 1) *
            (2 * (Real.exp (((jmax.1 : ℝ) + 1) * t) +
              Real.exp (-(((jmax.1 : ℝ) + 1) * t)))) * |w t|) := by gcongr
      _ = 4 * (|t| ^ (2 * a.1 + 1) *
            (Real.exp (((jmax.1 : ℝ) + 1) * t) +
              Real.exp (-((jmax.1 : ℝ) + 1) * t)) * |w t|) := by
          rw [show -(((jmax.1 : ℝ) + 1) * t) = -((jmax.1 : ℝ) + 1) * t by ring]; ring
  | D =>
    have hn' : 1 ≤ n := hn.resolve_left (by simp)
    have hev' : Function.Even w := hw_even.resolve_left (by simp)
    let jmax : Fin n := ⟨n - 1, Nat.sub_lt hn' Nat.one_pos⟩
    refine fun i j ↦ expand_bcd .D (by simp) i j fun a b ↦ ?_
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * sklyaninEffectiveWeight .D n w t)
        volume := by
      have hc : Continuous fun t : ℝ ↦
          Real.cosh t ^ b.1 * Real.exp (-((jmax.1 : ℝ) * t)) := by
        fun_prop
      refine (hc.aestronglyMeasurable.mul (hw a jmax).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [sklyaninEffectiveWeight_def]
      have hexp1 : Real.exp (-((jmax.1 : ℝ) * t)) * Real.exp ((jmax.1 : ℝ) * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.cosh t ^ b.1 * Real.exp (-((jmax.1 : ℝ) * t)) *
            (t ^ (2 * a.1) * Real.exp ((jmax.1 : ℝ) * t) * w t)
        _ = (t ^ (2 * a.1) * Real.cosh t ^ b.1 * w t) *
              (Real.exp (-((jmax.1 : ℝ) * t)) * Real.exp ((jmax.1 : ℝ) * t)) := by ring
        _ = (t ^ 2) ^ a.1 * Real.cosh t ^ b.1 * w t := by
            rw [hexp1, mul_one, ← pow_mul]
    refine exp_dom zero_le_one
      (hw a jmax) (integrable_neg_exp_even hev' (hw a jmax)) hmeas fun t ↦ ?_
    obtain ⟨h0, hcb⟩ := exp_cosh_bound b.1 t
    have hm := exp_add_neg_exp_mono (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_pred_of_lt b.2 : b.1 ≤ jmax.1)) t
    rw [Real.norm_eq_abs, sklyaninEffectiveWeight_def, abs_mul, abs_mul,
      abs_pow, abs_pow, ← pow_mul, abs_of_nonneg h0, one_mul]
    calc |t| ^ (2 * a.1) * Real.cosh t ^ b.1 * |w t|
      _ ≤ |t| ^ (2 * a.1) * (Real.exp ((b.1 : ℝ) * t) + Real.exp (-((b.1 : ℝ) * t))) * |w t| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcb (pow_nonneg (abs_nonneg t) _)) (abs_nonneg _)
      _ ≤ |t| ^ (2 * a.1) *
            (Real.exp ((jmax.1 : ℝ) * t) + Real.exp (-((jmax.1 : ℝ) * t))) * |w t| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm (pow_nonneg (abs_nonneg t) _)) (abs_nonneg _)
      _ = _ := by rw [show -((jmax.1 : ℝ) * t) = -(jmax.1 : ℝ) * t by ring]

private lemma integrable_det_kernel_append {n k r : ℕ}
    {φ ψ : Fin n → ℝ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ → ℝ}
    (hint : ∀ i j : Fin n, Integrable (fun t : ℝ ↦ φ i t * ψ j t * μ t))
    (K : ℝ → ℝ → ℝ) (hK : ∀ x y, K x y = ∑ i : Fin n, ∑ j : Fin n, φ i x * A i j * ψ j y)
    (x : Fin k → ℝ) :
    Integrable (fun y : Fin r → ℝ ↦
      (Matrix.of fun a b : Fin (k + r) ↦ K (Fin.append x y a) (Fin.append x y b)).det *
        ∏ l : Fin r, μ (y l)) := by
  have hvol : (volume : Measure (Fin r → ℝ)) = Measure.pi fun _ : Fin r ↦ volume :=
    MeasureTheory.volume_pi
  have hfn : (fun y : Fin r → ℝ ↦
      (Matrix.of fun a b : Fin (k + r) ↦ K (Fin.append x y a) (Fin.append x y b)).det *
        ∏ l : Fin r, μ (y l)) =
      fun y : Fin r → ℝ ↦ ∑ σ : Equiv.Perm (Fin (k + r)),
        ∑ idx : Fin (k + r) → Fin n × Fin n,
          (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∏ a : Fin (k + r), A (idx a).1 (idx a).2) *
            (∏ a : Fin k, φ (idx (σ.symm (Fin.castAdd r a))).1 (x a) *
              ψ (idx (Fin.castAdd r a)).2 (x a))) *
            ∏ l : Fin r,
              (φ (idx (σ.symm (Fin.natAdd k l))).1 (y l) *
                ψ (idx (Fin.natAdd k l)).2 (y l) * μ (y l)) := by
    ext y
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, hK]
    have hK_pair : ∀ a : Fin (k + r),
        (∑ i : Fin n, ∑ j : Fin n,
          φ i (Fin.append x y (σ a)) * A i j * ψ j (Fin.append x y a)) =
        ∑ p : Fin n × Fin n,
          φ p.1 (Fin.append x y (σ a)) * A p.1 p.2 * ψ p.2 (Fin.append x y a) :=
      fun a ↦ (Fintype.sum_prod_type fun p : Fin n × Fin n ↦
        φ p.1 (Fin.append x y (σ a)) * A p.1 p.2 * ψ p.2 (Fin.append x y a)).symm
    have hprod_sum :
        (∏ a : Fin (k + r), ∑ p : Fin n × Fin n,
          φ p.1 (Fin.append x y (σ a)) * A p.1 p.2 * ψ p.2 (Fin.append x y a)) =
        ∑ idx : Fin (k + r) → Fin n × Fin n, ∏ a : Fin (k + r),
          φ (idx a).1 (Fin.append x y (σ a)) * A (idx a).1 (idx a).2 *
            ψ (idx a).2 (Fin.append x y a) :=
      Fintype.prod_sum _
    have hstep1 :
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ a : Fin (k + r), ∑ i : Fin n, ∑ j : Fin n,
            φ i (Fin.append x y (σ a)) * A i j * ψ j (Fin.append x y a)) *
          ∏ l : Fin r, μ (y l) =
        ∑ idx : Fin (k + r) → Fin n × Fin n,
          (((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ a : Fin (k + r),
              φ (idx a).1 (Fin.append x y (σ a)) * A (idx a).1 (idx a).2 *
                ψ (idx a).2 (Fin.append x y a)) *
          ∏ l : Fin r, μ (y l) := by
      refine (congrArg
        (fun z ↦ (((Equiv.Perm.sign σ : ℤ) : ℝ) * z) * ∏ l : Fin r, μ (y l))
        ((Finset.prod_congr rfl fun a _ ↦ hK_pair a).trans hprod_sum)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    refine hstep1.trans (Finset.sum_congr rfl fun idx _ ↦ ?_)
    simp_rw [Finset.prod_mul_distrib]
    have hphi : (∏ a : Fin (k + r), φ (idx a).1 (Fin.append x y (σ a))) =
        ∏ a : Fin (k + r), φ (idx (σ.symm a)).1 (Fin.append x y a) := by
      refine Fintype.prod_equiv σ _ _ fun a ↦ ?_
      rw [σ.symm_apply_apply a]
    rw [hphi, Fin.prod_univ_add (f := fun a : Fin (k + r) ↦
          φ (idx (σ.symm a)).1 (Fin.append x y a)),
      Fin.prod_univ_add (f := fun a : Fin (k + r) ↦
          ψ (idx a).2 (Fin.append x y a))]
    simp only [Fin.append_left, Fin.append_right]
    calc _ = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin (k + r), A (idx a).1 (idx a).2) *
            ((∏ a : Fin k, φ (idx (σ.symm (Fin.castAdd r a))).1 (x a)) *
              ∏ a : Fin k, ψ (idx (Fin.castAdd r a)).2 (x a)) *
            (((∏ l : Fin r, φ (idx (σ.symm (Fin.natAdd k l))).1 (y l)) *
              ∏ l : Fin r, ψ (idx (Fin.natAdd k l)).2 (y l)) *
              ∏ l : Fin r, μ (y l)) := by ring
      _ = _ := by simp only [← Finset.prod_mul_distrib]
  rw [hfn, hvol]
  exact integrable_finsetSum Finset.univ fun σ _ ↦
    integrable_finsetSum Finset.univ fun idx _ ↦
      (Integrable.fintype_prod fun l : Fin r ↦
        hint (idx (σ.symm (Fin.natAdd k l))).1 (idx (Fin.natAdd k l)).2).const_mul _

/-- **Proposition 2.10** (`\label{prop:SW_DDP}`, eq. 2.32): for every `k ≤ n`, the `k`-point
correlation function of the Sklyanin--Whittaker ensemble equals the `k × k` determinant of the
biorthogonal correlation kernel `swKernel`. -/
theorem swCorrelation_eq_det (G : ClassicalRootType) {n k : ℕ} (hk : k ≤ n)
    (hn : G = .A ∨ 1 ≤ n) {w : ℝ → ℝ} (hw_even : G = .A ∨ Function.Even w)
    (hw : ∀ i j : Fin n, match G with
      | .A => Integrable (fun t : ℝ ↦
          t ^ i.1 * Real.exp (((j.1 : ℝ) - ((n : ℝ) - 1) / 2) * t) * w t)
      | .B => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1 / 2) * t) * w t)
      | .C => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1) * t) * w t)
      | .D => Integrable (fun t : ℝ ↦
          t ^ (2 * i.1) * Real.exp ((j.1 : ℝ) * t) * w t))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k)
    (hM : IsUnit (swPairingMatrix G n w p q).det)
    (x : Fin k → ℝ) :
    swCorrelation G n k hk w x =
      (Matrix.of fun i j : Fin k ↦ swKernel G n w p q (x i) (x j)).det := by
  let K := swKernel G n w p q
  let μ := sklyaninEffectiveWeight G n w
  have hint_pair : ∀ i j : Fin n,
      Integrable (fun t : ℝ ↦ swLeftBasis G p i.1 t * swRightBasis G q j.1 t * μ t) :=
    integrable_swPairing_of_moments G hn hw_even hw hpd hqd
  have hint_mat : ∀ i j : Fin n, match G with
      | .A => Integrable (fun t : ℝ ↦
          (p i.1).eval t * (q j.1).eval (Real.exp t) * sklyaninEffectiveWeight .A n w t)
      | .B | .C | .D => Integrable (fun t : ℝ ↦
          (p i.1).eval (t ^ 2) * (q j.1).eval (Real.cosh t) * sklyaninEffectiveWeight G n w t) := by
    intro i j; cases G <;> exact hint_pair i j
  have hdiag_int : Integrable (fun t : ℝ ↦ K t t * μ t) := by
    have hfn : (fun t : ℝ ↦ K t t * μ t) = fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n,
        ((swPairingMatrix G n w p q)⁻¹ j i) *
          (swLeftBasis G p i.1 t * swRightBasis G q j.1 t * μ t) := by
      ext t; simp only [K, swKernel_apply_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfn]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint_pair i j).const_mul _
  have hprod_int (u v : ℝ) : Integrable (fun t : ℝ ↦ K u t * K t v * μ t) := by
    have hfn : (fun t : ℝ ↦ K u t * K t v * μ t) =
        fun t : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (swLeftBasis G p i.1 u * ((swPairingMatrix G n w p q)⁻¹ j i) *
            ((swPairingMatrix G n w p q)⁻¹ b a) * swRightBasis G q b.1 v) *
            (swLeftBasis G p a.1 t * swRightBasis G q j.1 t * μ t) := by
      ext t
      simp only [K, swKernel_apply_eq]
      refine ((congrArg (· * μ t) (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ _)).trans
        (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ (μ t))).trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      refine ((congrArg (· * μ t) (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ _)).trans
        (Finset.sum_mul (Finset.univ : Finset (Fin n)) _ (μ t))).trans
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfn]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦
            (hint_pair a j).const_mul
              (swLeftBasis G p i.1 u * ((swPairingMatrix G n w p q)⁻¹ j i) *
                ((swPairingMatrix G n w p q)⁻¹ b a) * swRightBasis G q b.1 v)
  have hdiag := integral_swKernel_diag G hint_mat hM
  have hrepro := integral_swKernel_mul_swKernel G hint_mat hM
  have hstep : ∀ (r : ℕ), k + r ≤ n →
      ((((n - k - r).factorial : ℝ) * ((n - k).factorial : ℝ)⁻¹) *
        ∫ y : Fin r → ℝ,
          (Matrix.of fun a b : Fin (k + r) ↦
            K (Fin.append x y a) (Fin.append x y b)).det * ∏ l : Fin r, μ (y l)) =
      (Matrix.of fun i j : Fin k ↦ K (x i) (x j)).det := by
    intro r
    induction r with
    | zero =>
      intro _
      have hvol0 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac Fin.elim0 := by
        rw [MeasureTheory.volume_pi]; exact MeasureTheory.Measure.volume_pi_eq_dirac Fin.elim0
      rw [hvol0, integral_dirac, Nat.sub_zero,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))), one_mul]
      simp
    | succ m ih =>
      intro hkm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
      have mp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
      have mp_symm : MeasurePreserving e.symm (volume.prod volume) volume := mp.symm (e := e)
      let F : (Fin (m + 1) → ℝ) → ℝ := fun y ↦
        (Matrix.of fun a b : Fin (k + (m + 1)) ↦
          K (Fin.append x y a) (Fin.append x y b)).det * ∏ l : Fin (m + 1), μ (y l)
      have hF_int : Integrable F :=
        integrable_det_kernel_append
          (A := (swPairingMatrix G n w p q)⁻¹ᵀ) hint_pair K
          (fun u v ↦ by simp only [K, swKernel_apply_eq, Matrix.transpose_apply]) x
      have hF_symm_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ F (e.symm p)) :=
        (mp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
      have hsplit : (∫ y : Fin (m + 1) → ℝ, F y) =
          ∫ y' : Fin m → ℝ, ∫ t : ℝ, F (Fin.snoc y' t) := by
        rw [← mp_symm.integral_comp',
          MeasureTheory.integral_prod_symm (fun p : ℝ × (Fin m → ℝ) ↦ F (e.symm p)) hF_symm_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y' ↦
          integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
        have hsnoc : e.symm (t, y') = Fin.snoc y' t := by
          refine e.symm_apply_eq.mpr ?_
          ext
          · simp [e]
          · simp [e]
        dsimp only
        rw [hsnoc]
      have hinner (y' : Fin m → ℝ) :
          (∫ t : ℝ, F (Fin.snoc y' t)) =
            ((n : ℝ) - ((k + m : ℕ) : ℝ)) *
              ((Matrix.of fun a b : Fin (k + m) ↦
                K (Fin.append x y' a) (Fin.append x y' b)).det * ∏ l : Fin m, μ (y' l)) := by
        have hF_snoc (t : ℝ) : F (Fin.snoc y' t) =
            ((Matrix.of fun a b : Fin (k + m + 1) ↦
              K ((Fin.snoc (Fin.append x y') t : Fin (k + m + 1) → ℝ) a)
                ((Fin.snoc (Fin.append x y') t : Fin (k + m + 1) → ℝ) b)).det * μ t) *
              ∏ l : Fin m, μ (y' l) := by
          let zt : Fin (k + m + 1) → ℝ := Fin.snoc (Fin.append x y') t
          change _ = ((Matrix.of fun a b : Fin (k + m + 1) ↦ K (zt a) (zt b)).det * μ t) * _
          have happ : ∀ a : Fin (k + (m + 1)), Fin.append x (Fin.snoc y' t) a = zt a := by
            intro a
            refine Fin.lastCases ?_ ?_ a
            · have hlast_eq : (Fin.last (k.add m) : Fin (k + (m + 1))) =
                  Fin.natAdd k (Fin.last m) := by ext; simp
              rw [hlast_eq, Fin.append_right, ← hlast_eq, Fin.snoc_last]
              change t = (Fin.snoc (Fin.append x y') t : Fin (k + m + 1) → ℝ) (Fin.last (k + m))
              rw [Fin.snoc_last]
            · intro j
              refine Fin.addCases ?_ ?_ j
              · intro i
                have hc : (Fin.castAdd m i).castSucc = Fin.castAdd (m + 1) i := by ext; simp
                rw [hc, Fin.append_left, ← hc]
                dsimp only [zt]
                rw [Fin.snoc_castSucc, Fin.append_left]
              · intro l
                have hn1 : (Fin.natAdd k l).castSucc = Fin.natAdd k l.castSucc := by ext; simp
                rw [hn1, Fin.append_right, Fin.snoc_castSucc]
                dsimp only [zt]
                rw [← hn1, Fin.snoc_castSucc, Fin.append_right]
          have hmat_eq : (Matrix.of fun a b : Fin (k + (m + 1)) ↦
              K (Fin.append x (Fin.snoc y' t) a) (Fin.append x (Fin.snoc y' t) b)) =
              Matrix.of fun a b : Fin (k + m + 1) ↦ K (zt a) (zt b) := by
            ext a b; simp only [Matrix.of_apply, happ]
          simp only [F, hmat_eq, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          ring
        simp_rw [hF_snoc]
        rw [integral_mul_const, integral_det_kernel_snoc hdiag_int hprod_int hdiag hrepro]
        ring
      rw [hsplit]
      simp_rw [hinner]
      rw [integral_const_mul]
      have hcoeff :
          ((((n - k - (m + 1)).factorial : ℝ) * ((n - k).factorial : ℝ)⁻¹) *
            ((n : ℝ) - ((k + m : ℕ) : ℝ))) =
          (((n - k - m).factorial : ℝ) * ((n - k).factorial : ℝ)⁻¹) := by
        have hle : k + m + 1 ≤ n := by linarith
        have hnat_succ : n - k - m = (n - k - (m + 1)) + 1 := by omega
        have hnat_eq : n - (k + m) = (n - k - (m + 1)) + 1 := by omega
        have hnm : ((n : ℝ) - ((k + m : ℕ) : ℝ)) = (((n - k - (m + 1)) + 1 : ℕ) : ℝ) := by
          have hsub : ((n - (k + m) : ℕ) : ℝ) = (n : ℝ) - ((k + m : ℕ) : ℝ) :=
            Nat.cast_sub (by omega)
          rw [← hsub, hnat_eq]
        rw [hnm, hnat_succ, Nat.factorial_succ, Nat.cast_mul]
        ring
      rw [← mul_assoc, hcoeff, ih (by omega)]
  rw [swCorrelation_def]
  have hdvd : (n - k).factorial ∣ n.factorial := Nat.factorial_dvd_factorial (Nat.sub_le n k)
  have hpref : ((n.factorial / (n - k).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) * ((n - k).factorial : ℝ)⁻¹ := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))), div_eq_mul_inv]
  have hint_sub (y : Fin (n - k) → ℝ) :
      swEffectiveJointDensity G n w
        (fun i : Fin n ↦ Fin.append x y (finCongr (Nat.add_sub_of_le hk).symm i)) *
        ∏ l : Fin (n - k), μ (y l) =
      (n.factorial : ℝ)⁻¹ *
        ((Matrix.of fun a b : Fin (k + (n - k)) ↦
          K (Fin.append x y a) (Fin.append x y b)).det * ∏ l : Fin (n - k), μ (y l)) := by
    rw [swEffectiveJointDensity_eq_det_kernel G hn hw_even hw hp hpd hq hqd hM]
    have hdet_cong :
        (Matrix.of fun i j : Fin n ↦
          K (Fin.append x y (finCongr (Nat.add_sub_of_le hk).symm i))
            (Fin.append x y (finCongr (Nat.add_sub_of_le hk).symm j))).det =
        (Matrix.of fun a b : Fin (k + (n - k)) ↦
          K (Fin.append x y a) (Fin.append x y b)).det :=
      Matrix.det_reindex_self (finCongr (Nat.add_sub_of_le hk))
        (Matrix.of fun a b : Fin (k + (n - k)) ↦ K (Fin.append x y a) (Fin.append x y b))
    rw [hdet_cong]
    ring
  have hint_eq : (∫ y : Fin (n - k) → ℝ,
      swEffectiveJointDensity G n w
        (fun i : Fin n ↦ Fin.append x y (finCongr (Nat.add_sub_of_le hk).symm i)) *
        ∏ l : Fin (n - k), μ (y l)) =
      ∫ y : Fin (n - k) → ℝ,
        (n.factorial : ℝ)⁻¹ *
          ((Matrix.of fun a b : Fin (k + (n - k)) ↦
            K (Fin.append x y a) (Fin.append x y b)).det * ∏ l : Fin (n - k), μ (y l)) :=
    integral_congr_ae (Filter.Eventually.of_forall hint_sub)
  have h0 : (((n - k - (n - k)).factorial : ℝ) * ((n - k).factorial : ℝ)⁻¹) =
      ((n - k).factorial : ℝ)⁻¹ := by
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [hint_eq, hpref, integral_const_mul, ← mul_assoc,
    mul_right_comm (n.factorial : ℝ) ((n - k).factorial : ℝ)⁻¹ (n.factorial : ℝ)⁻¹,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul, ← h0]
  exact hstep (n - k) (by omega)

end Papers.arxiv_2603_12438
