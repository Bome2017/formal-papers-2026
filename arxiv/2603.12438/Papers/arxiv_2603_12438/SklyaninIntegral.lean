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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.RandomMatrix.DeterminantalProjection
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sklyanin--Whittaker Integrals and Determinantal Formulas

Formalization of Section 2 of Taro Kimura, *"Determinantal formulas for Sklyanin--Whittaker
integrals"* (`arXiv:2603.12438v1`), covering the Sklyanin--Whittaker integral `Z_G` for classical
root types $A_{n-1}, B_n, C_n, D_n$ (eqs. 1.2 & 2.1), Andréief's integral identity (Lemma 2.1,
eq. 2.2), exponential moments and moment determinant formulas (Proposition 2.3, eqs. 2.11a–2.11e),
and monic polynomial determinantal formulas with effective weights (eqs. 2.12a–2.13d).

## Main declarations

* `Papers.arxiv_2603_12438.sklyaninWhittakerIntegral` & `sklyaninWhittakerIntegral_def`
* `Papers.arxiv_2603_12438.andreief_formula`
* `Papers.arxiv_2603_12438.sklyaninMoment` & `sklyaninMoment_def`
* `Papers.arxiv_2603_12438.sklyaninWhittakerIntegral_A_eq_det`,
  `sklyaninWhittakerIntegral_B_eq_det`, `sklyaninWhittakerIntegral_C_eq_det`,
  `sklyaninWhittakerIntegral_D_eq_det`
* `Papers.arxiv_2603_12438.sklyaninEffectiveWeight` & `sklyaninEffectiveWeight_def`
* `Papers.arxiv_2603_12438.sklyaninWhittakerIntegral_A_eq_det_poly`,
  `sklyaninWhittakerIntegral_B_eq_det_poly`, `sklyaninWhittakerIntegral_C_eq_det_poly`,
  `sklyaninWhittakerIntegral_D_eq_det_poly`
-/

@[expose] public section

namespace Papers.arxiv_2603_12438

open Finset Matrix MeasureTheory Polynomial
open scoped Polynomial

/-! ### Sklyanin--Whittaker integral and Andréief's formula -/

/-- The Sklyanin--Whittaker integral $Z_G$ of classical root type `G` with rank parameter `n`
and weight function `w : ℝ → ℝ`. -/
noncomputable def sklyaninWhittakerIntegral (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ) : ℝ :=
  (weylGroupOrder G n : ℝ)⁻¹ *
    ∫ x : Fin n → ℝ, sklyaninRootFactor G x * ∏ i : Fin n, w (x i)

/-- Definitional unfolding of `sklyaninWhittakerIntegral`. -/
theorem sklyaninWhittakerIntegral_def (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ) :
    sklyaninWhittakerIntegral G n w =
      (weylGroupOrder G n : ℝ)⁻¹ *
        ∫ x : Fin n → ℝ, sklyaninRootFactor G x * ∏ i : Fin n, w (x i) := rfl

/-- Andréief's integral identity on any `SigmaFinite` measure space `(α, μ)`:
$(n!)^{-1} \int_{\alpha^n} \det_{i,j}[f_i(x_j)] \det_{i,j}[g_i(x_j)] \,\mathrm{d}\mu^{\otimes n}(x)
= \det_{i,j}[\int_\alpha f_i(t) g_j(t) \,\mathrm{d}\mu(t)]$. -/
theorem andreief_formula {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {n : ℕ} {f g : Fin n → α → ℝ}
    (hfg : ∀ i j, Integrable (fun t ↦ f i t * g j t) μ) :
    (n.factorial : ℝ)⁻¹ *
      ∫ x : Fin n → α,
        (Matrix.of fun i j : Fin n ↦ f i (x j)).det *
          (Matrix.of fun i j : Fin n ↦ g i (x j)).det ∂Measure.pi (fun _ ↦ μ) =
      (Matrix.of fun i j : Fin n ↦ ∫ t : α, f i t * g j t ∂μ).det := by
  have htr (h : Fin n → α → ℝ) (x : Fin n → α) :
      (Matrix.of fun i j : Fin n ↦ h i (x j)).det =
        (Matrix.of fun i j : Fin n ↦ h j (x i)).det := by
    rw [← Matrix.det_transpose]; rfl
  simp_rw [htr]
  exact ProbabilityTheory.andreief_integral_eq_det_measure hfg

/-! ### Exponential moments and moment determinantal formulas -/

/-- Exponential moment $M_{i, s} = \int_{\mathbb{R}} x^i \mathrm{e}^{s x} w(x) \,\mathrm{d}x$. -/
noncomputable def sklyaninMoment (w : ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ i * Real.exp (s * x) * w x

/-- Definitional unfolding of `sklyaninMoment`. -/
theorem sklyaninMoment_def (w : ℝ → ℝ) (i : ℕ) (s : ℝ) :
    sklyaninMoment w i s = ∫ x : ℝ, x ^ i * Real.exp (s * x) * w x := rfl

private lemma det_submatrix_revPerm_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A.submatrix id Fin.revPerm).det * (B.submatrix id Fin.revPerm).det = A.det * B.det := by
  have hrev (M : Matrix (Fin n) (Fin n) ℝ) :
      (M.submatrix id Fin.revPerm).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) * M.det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  rw [hrev A, hrev B]
  have hsign : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
  calc (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) * A.det) *
        (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) * B.det)
    _ = (((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ) *
          ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℝ)) * (A.det * B.det) := by ring
    _ = A.det * B.det := by rw [hsign, one_mul]

private lemma det_rev_mul_det_rev_prod {n : ℕ} (f g : Fin n → Fin n → ℝ) (w : ℝ → ℝ)
    (x : Fin n → ℝ) :
    ((Matrix.of fun i j : Fin n ↦ f i j).det * (Matrix.of fun i j : Fin n ↦ g i j).det) *
        ∏ i : Fin n, w (x i) =
      (Matrix.of fun i j : Fin n ↦ f j (Fin.revPerm i)).det *
        (Matrix.of fun i j : Fin n ↦ g j (Fin.revPerm i) * w (x j)).det := by
  rw [← det_submatrix_revPerm_mul]
  have h1 : ((Matrix.of fun i j : Fin n ↦ f i j).submatrix id Fin.revPerm).det =
      (Matrix.of fun i j : Fin n ↦ f j (Fin.revPerm i)).det := by
    rw [← Matrix.det_transpose]; rfl
  have h2 : ((Matrix.of fun i j : Fin n ↦ g i j).submatrix id Fin.revPerm).det *
      ∏ i : Fin n, w (x i) =
      (Matrix.of fun i j : Fin n ↦ g j (Fin.revPerm i) * w (x j)).det := by
    rw [mul_comm, ← Matrix.det_mul_column, ← Matrix.det_transpose]
    congr 1; ext i j; simp [mul_comm]
  rw [h1, mul_assoc, h2]

private lemma integrable_neg_exp_of_even {w : ℝ → ℝ} (hw_even : Function.Even w)
    {k : ℕ} {s : ℝ} (h : Integrable (fun x : ℝ ↦ x ^ k * Real.exp (s * x) * w x)) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-s * x) * w x) := by
  have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg (G := ℝ)).measurableEmbedding
    (g := fun x : ℝ ↦ x ^ k * Real.exp (s * x) * w x)).mpr h
  have h2 : (fun x : ℝ ↦ x ^ k * Real.exp (-s * x) * w x) =
      fun x : ℝ ↦ (-1 : ℝ) ^ k * ((-x) ^ k * Real.exp (s * (-x)) * w (-x)) := by
    ext x
    have hpow : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * x ^ k) = x ^ k := by
      rw [← mul_assoc, ← pow_add, ← two_mul]; simp
    have hrhs : (-1 : ℝ) ^ k * ((-x) ^ k * Real.exp (s * (-x)) * w (-x)) =
        ((-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * x ^ k)) * Real.exp (-s * x) * w x := by
      rw [hw_even x, neg_pow, show s * (-x) = -s * x by ring]; ring
    rw [hrhs, hpow]
  rw [h2]; exact hneg.const_mul _

private lemma integrable_signed_exp_moment {w : ℝ → ℝ} (hw_even : Function.Even w)
    (ε : ℝ) {m : ℕ} {s : ℝ} (h : Integrable (fun x : ℝ ↦ x ^ m * Real.exp (s * x) * w x)) :
    Integrable (fun t : ℝ ↦ t ^ m * ((Real.exp (s * t) + ε * Real.exp (-(s * t))) * w t)) := by
  refine (h.add ((integrable_neg_exp_of_even hw_even h).const_mul ε)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply]
  rw [show -(s * t) = -s * t by ring]; ring

private lemma integral_signed_exp_moment {w : ℝ → ℝ} (hw_even : Function.Even w)
    (ε : ℝ) {m : ℕ} {s : ℝ} (h : Integrable (fun x : ℝ ↦ x ^ m * Real.exp (s * x) * w x)) :
    (∫ t : ℝ, t ^ m * ((Real.exp (s * t) + ε * Real.exp (-(s * t))) * w t)) =
      sklyaninMoment w m s + ε * sklyaninMoment w m (-s) := by
  simp only [sklyaninMoment_def]
  rw [← integral_const_mul ε, ← integral_add h ((integrable_neg_exp_of_even hw_even h).const_mul ε)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change t ^ m * ((Real.exp (s * t) + ε * Real.exp (-(s * t))) * w t) =
    t ^ m * Real.exp (s * t) * w t + ε * (t ^ m * Real.exp (-s * t) * w t)
  rw [show -(s * t) = -s * t by ring]; ring

private lemma half_pow_mul_det_eq_det_half {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (2 : ℝ)⁻¹ ^ n * M.det = (Matrix.of fun i j : Fin n ↦ (1 / 2 : ℝ) * M i j).det := by
  have hprod : (∏ _i : Fin n, (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ ^ n := by simp [one_div]
  rw [← hprod, ← Matrix.det_mul_column]

private lemma weyl_two_pow_fac_cancel {n : ℕ} (m : ℕ) (c : ℝ) :
    (((2 ^ m * n.factorial : ℕ) : ℝ)⁻¹ * (n.factorial : ℝ) * c) = c * (2 : ℝ)⁻¹ ^ m := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_inv]
  have hfac : (n.factorial : ℝ) * (n.factorial : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  calc ((2 : ℝ) ^ m)⁻¹ * (n.factorial : ℝ)⁻¹ * (n.factorial : ℝ) * c
    _ = ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) * (c * ((2 : ℝ) ^ m)⁻¹) := by ring
    _ = c * (2 : ℝ)⁻¹ ^ m := by rw [hfac, one_mul, ← inv_pow]

private lemma integral_sw_of_root_det {n : ℕ} {G : ClassicalRootType} {w : ℝ → ℝ}
    {c : ℝ} {u v : Fin n → ℝ → ℝ}
    (hprod : ∀ x : Fin n → ℝ, sklyaninRootFactor G x * ∏ i : Fin n, w (x i) =
      c * ((Matrix.of fun i j : Fin n ↦ u i (x j)).det *
        (Matrix.of fun i j : Fin n ↦ v i (x j) * w (x j)).det))
    (hfg : ∀ i j : Fin n, Integrable (fun t : ℝ ↦ u i t * (v j t * w t))) :
    sklyaninWhittakerIntegral G n w =
      ((weylGroupOrder G n : ℝ)⁻¹ * (n.factorial : ℝ) * c) *
        (Matrix.of fun i j : Fin n ↦ ∫ t : ℝ, u i t * (v j t * w t)).det := by
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ ↦ volume := rfl
  have hfac : (n.factorial : ℝ) * (n.factorial : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  simp_rw [sklyaninWhittakerIntegral_def, hprod]
  rw [integral_const_mul, hvol, ← andreief_formula hfg]
  set I := ∫ x : Fin n → ℝ,
    (Matrix.of fun i j : Fin n ↦ u i (x j)).det *
      (Matrix.of fun i j : Fin n ↦ v i (x j) * w (x j)).det ∂Measure.pi fun _ ↦ volume
  calc (weylGroupOrder G n : ℝ)⁻¹ * (c * I)
    _ = ((weylGroupOrder G n : ℝ)⁻¹ * c * I) *
          ((n.factorial : ℝ) * (n.factorial : ℝ)⁻¹) := by rw [hfac, mul_one]; ring
    _ = (weylGroupOrder G n : ℝ)⁻¹ * (n.factorial : ℝ) * c * ((n.factorial : ℝ)⁻¹ * I) := by ring

/-- Determinantal formula for the type-$A_{n-1}$ Sklyanin--Whittaker integral:
$Z_{A_{n-1}} = (4\pi^2)^{-n(n-1)/2} \det_{0 \le i,j \le n-1} M_{i, j - (n-1)/2}$. -/
theorem sklyaninWhittakerIntegral_A_eq_det {n : ℕ} {w : ℝ → ℝ}
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (((j.1 : ℝ) - ((n : ℝ) - 1) / 2) * x) * w x)) :
    sklyaninWhittakerIntegral .A n w =
      (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦
          sklyaninMoment w i.1 ((j.1 : ℝ) - ((n : ℝ) - 1) / 2)).det := by
  let u : Fin n → ℝ → ℝ := fun j t ↦ t ^ j.1
  let v : Fin n → ℝ → ℝ := fun j t ↦ Real.exp (((j.1 : ℝ) - ((n : ℝ) - 1) / 2) * t)
  rw [integral_sw_of_root_det (u := u) (v := v) (c := (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2))]
  · have hwA : weylGroupOrder .A n = n.factorial := rfl
    rw [hwA, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
    congr 2; ext i j
    simp only [Matrix.of_apply, sklyaninMoment_def, u, v, mul_assoc]
  · intro x
    have hnA : numPosRoots .A n = n * (n - 1) / 2 := rfl
    rw [sklyaninRootFactor_eq, additiveRootProd_A_eq_det, multiplicativeRootProd_A_eq_det, hnA,
      inv_pow, mul_assoc]
    congr 1
    rw [det_rev_mul_det_rev_prod]
    congr 2 <;> ext i j <;> simp only [Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev, u, v]
    · congr 1; omega
    · have hi : i.1 < n := i.2
      rw [Nat.cast_sub (by omega : i.1 + 1 ≤ n)]; push_cast; ring_nf
  · intro i j
    exact (hw i j).congr (Filter.Eventually.of_forall fun t ↦ by simp [u, v, mul_assoc])

/-- Determinantal formula for the type-$B_n$ Sklyanin--Whittaker integral (`1 ≤ n`, even `w`):
$Z_{B_n} = (4\pi^2)^{-n^2}
\det_{0 \le i,j \le n-1} \frac{1}{2}(M_{2i+1, j+1/2} - M_{2i+1, -j-1/2})$. -/
theorem sklyaninWhittakerIntegral_B_eq_det {n : ℕ} (_hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_even : Function.Even w)
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1 / 2) * x) * w x)) :
    sklyaninWhittakerIntegral .B n w =
      (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
        (Matrix.of fun i j : Fin n ↦
          (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1 + 1) ((j.1 : ℝ) + 1 / 2) -
            sklyaninMoment w (2 * i.1 + 1) (-((j.1 : ℝ) + 1 / 2)))).det := by
  let u : Fin n → ℝ → ℝ := fun j t ↦ t ^ (2 * j.1 + 1)
  let v : Fin n → ℝ → ℝ := fun j t ↦
    Real.exp (((j.1 : ℝ) + 1 / 2) * t) + (-1 : ℝ) * Real.exp (-(((j.1 : ℝ) + 1 / 2) * t))
  rw [integral_sw_of_root_det (u := u) (v := v) (c := (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2)) _
    (fun i j ↦ integrable_signed_exp_moment hw_even (-1) (hw i j))]
  · have hwB : weylGroupOrder .B n = 2 ^ n * n.factorial := rfl
    rw [hwB, weyl_two_pow_fac_cancel, mul_assoc, half_pow_mul_det_eq_det_half]
    congr 2; ext i j
    simp only [Matrix.of_apply, u, v]
    rw [integral_signed_exp_moment hw_even (-1) (hw i j), neg_one_mul, ← sub_eq_add_neg]
  · intro x
    have hnB : numPosRoots .B n = n ^ 2 := rfl
    rw [sklyaninRootFactor_eq, additiveRootProd_B_eq_det, multiplicativeRootProd_B_eq_det, hnB,
      inv_pow, mul_assoc]
    congr 1
    rw [det_rev_mul_det_rev_prod]
    congr 2 <;> ext i j <;> simp only [Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev, u, v,
      neg_one_mul, ← sub_eq_add_neg]
    · congr 2; omega
    · have hi : i.1 < n := i.2
      rw [Nat.cast_sub (by omega : i.1 + 1 ≤ n)]; push_cast; ring_nf

/-- Determinantal formula for the type-$C_n$ Sklyanin--Whittaker integral (`1 ≤ n`, even `w`):
$Z_{C_n} = 2^n (4\pi^2)^{-n^2}
\det_{0 \le i,j \le n-1} \frac{1}{2}(M_{2i+1, j+1} - M_{2i+1, -j-1})$. -/
theorem sklyaninWhittakerIntegral_C_eq_det {n : ℕ} (_hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_even : Function.Even w)
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1) * x) * w x)) :
    sklyaninWhittakerIntegral .C n w =
      (2 : ℝ) ^ n * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
        (Matrix.of fun i j : Fin n ↦
          (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1 + 1) ((j.1 : ℝ) + 1) -
            sklyaninMoment w (2 * i.1 + 1) (-((j.1 : ℝ) + 1)))).det := by
  let u : Fin n → ℝ → ℝ := fun j t ↦ t ^ (2 * j.1 + 1)
  let v : Fin n → ℝ → ℝ := fun j t ↦
    Real.exp (((j.1 : ℝ) + 1) * t) + (-1 : ℝ) * Real.exp (-(((j.1 : ℝ) + 1) * t))
  rw [integral_sw_of_root_det (u := u) (v := v)
    (c := (2 : ℝ) ^ n * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2)) _
    (fun i j ↦ integrable_signed_exp_moment hw_even (-1) (hw i j))]
  · have hwC : weylGroupOrder .C n = 2 ^ n * n.factorial := rfl
    rw [hwC, weyl_two_pow_fac_cancel, mul_assoc, half_pow_mul_det_eq_det_half]
    congr 2; ext i j
    simp only [Matrix.of_apply, u, v]
    rw [integral_signed_exp_moment hw_even (-1) (hw i j), neg_one_mul, ← sub_eq_add_neg]
  · intro x
    have hnC : numPosRoots .C n = n ^ 2 := rfl
    rw [sklyaninRootFactor_eq, additiveRootProd_C_eq_det, multiplicativeRootProd_C_eq_det, hnC,
      inv_pow, show (((4 * Real.pi ^ 2) ^ (n ^ 2))⁻¹ *
          ((2 : ℝ) ^ n * (Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1) + 1)).det *
            (Matrix.of fun i j : Fin n ↦
              Real.exp (((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i) -
                Real.exp (-(((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i))).det)) *
          ∏ i : Fin n, w (x i) =
        ((2 : ℝ) ^ n * ((4 * Real.pi ^ 2) ^ (n ^ 2))⁻¹) *
          (((Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1) + 1)).det *
            (Matrix.of fun i j : Fin n ↦
              Real.exp (((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i) -
                Real.exp (-(((n : ℝ) + 1 - ((j.1 : ℝ) + 1)) * x i))).det) *
            ∏ i : Fin n, w (x i)) by ring]
    congr 1
    rw [det_rev_mul_det_rev_prod]
    congr 2 <;> ext i j <;> simp only [Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev, u, v,
      neg_one_mul, ← sub_eq_add_neg]
    · congr 2; omega
    · have hi : i.1 < n := i.2
      rw [Nat.cast_sub (by omega : i.1 + 1 ≤ n)]; push_cast; ring_nf

/-- Determinantal formula for the type-$D_n$ Sklyanin--Whittaker integral (`1 ≤ n`, even `w`):
$Z_{D_n} = (4\pi^2)^{-n(n-1)} \det_{0 \le i,j \le n-1} \frac{1}{2}(M_{2i, j} + M_{2i, -j})$. -/
theorem sklyaninWhittakerIntegral_D_eq_det {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_even : Function.Even w)
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ (2 * i.1) * Real.exp ((j.1 : ℝ) * x) * w x)) :
    sklyaninWhittakerIntegral .D n w =
      (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
        (Matrix.of fun i j : Fin n ↦
          (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1) (j.1 : ℝ) +
            sklyaninMoment w (2 * i.1) (-(j.1 : ℝ)))).det := by
  let u : Fin n → ℝ → ℝ := fun j t ↦ t ^ (2 * j.1)
  let v : Fin n → ℝ → ℝ := fun j t ↦
    Real.exp ((j.1 : ℝ) * t) + (1 : ℝ) * Real.exp (-((j.1 : ℝ) * t))
  rw [integral_sw_of_root_det (u := u) (v := v)
    (c := (1 / 2 : ℝ) * (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1))) _
    (fun i j ↦ integrable_signed_exp_moment hw_even 1 (hw i j))]
  · have hwD : weylGroupOrder .D n = 2 ^ (n - 1) * n.factorial := rfl
    rw [hwD, weyl_two_pow_fac_cancel, show ((1 / 2 : ℝ) * (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1))) *
        (2 : ℝ)⁻¹ ^ (n - 1) = (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) * (2 : ℝ)⁻¹ ^ n by
      rw [one_div, mul_comm (2 : ℝ)⁻¹, mul_assoc, ← pow_succ', Nat.sub_add_cancel hn],
      mul_assoc, half_pow_mul_det_eq_det_half]
    congr 2; ext i j
    simp only [Matrix.of_apply, u, v]
    rw [integral_signed_exp_moment hw_even 1 (hw i j), one_mul]
  · intro x
    have hnD : numPosRoots .D n = n * (n - 1) := rfl
    rw [sklyaninRootFactor_eq, additiveRootProd_D_eq_det, multiplicativeRootProd_D_eq_det hn, hnD,
      inv_pow, show (((4 * Real.pi ^ 2) ^ (n * (n - 1)))⁻¹ *
          ((Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1))).det *
            ((1 / 2 : ℝ) * (Matrix.of fun i j : Fin n ↦
              Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
                Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i))).det))) *
          ∏ i : Fin n, w (x i) =
        ((1 / 2 : ℝ) * ((4 * Real.pi ^ 2) ^ (n * (n - 1)))⁻¹) *
          (((Matrix.of fun i j : Fin n ↦ x i ^ (2 * (n - 1 - j.1))).det *
            (Matrix.of fun i j : Fin n ↦
              Real.exp (((n : ℝ) - ((j.1 : ℝ) + 1)) * x i) +
                Real.exp (-(((n : ℝ) - ((j.1 : ℝ) + 1)) * x i))).det) *
            ∏ i : Fin n, w (x i)) by ring]
    congr 1
    rw [det_rev_mul_det_rev_prod]
    congr 2 <;> ext i j <;> simp only [Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev, u, v,
      one_mul]
    · congr 2; omega
    · have hi : i.1 < n := i.2
      rw [Nat.cast_sub (by omega : i.1 + 1 ≤ n)]; push_cast; ring_nf

/-! ### Effective weights and monic polynomial determinantal formulas -/

/-- Effective one-variable weight function $w_G(x)$ associated with classical root type `G`
and rank parameter `n`. -/
noncomputable def sklyaninEffectiveWeight (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  match G with
  | .A => Real.exp (-(((n : ℝ) - 1) / 2) * x) * w x
  | .B => x * Real.sinh (x / 2) * w x
  | .C => 2 * x * Real.sinh x * w x
  | .D => w x

/-- Definitional unfolding of `sklyaninEffectiveWeight`. -/
theorem sklyaninEffectiveWeight_def (G : ClassicalRootType) (n : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    sklyaninEffectiveWeight G n w x =
      match G with
      | .A => Real.exp (-(((n : ℝ) - 1) / 2) * x) * w x
      | .B => x * Real.sinh (x / 2) * w x
      | .C => 2 * x * Real.sinh x * w x
      | .D => w x := rfl

private lemma monic_coeff_diag {p : ℝ[X]} {k : ℕ} (hm : p.Monic) (hd : p.natDegree = k) :
    p.coeff k = 1 := by
  rw [congrArg p.coeff hd.symm, Polynomial.coeff_natDegree]
  exact hm.leadingCoeff

private lemma poly_eval_fin {p : ℝ[X]} {n : ℕ} (hd : p.natDegree < n) (y : ℝ) :
    p.eval y = ∑ a : Fin n, p.coeff a.1 * y ^ a.1 := by
  rw [Polynomial.eval_eq_sum_range' hd,
    ← Fin.sum_univ_eq_sum_range (fun m ↦ p.coeff m * y ^ m) n]

private lemma det_integral_poly_eq_monomial {n : ℕ} {φ ψ ρ : ℝ → ℝ}
    (hint : ∀ a b : Fin n, Integrable (fun x : ℝ ↦ φ x ^ a.1 * ψ x ^ b.1 * ρ x))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k) :
    (Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, (p i.1).eval (φ x) * (q j.1).eval (ψ x) * ρ x).det =
      (Matrix.of fun i j : Fin n ↦ ∫ x : ℝ, φ x ^ i.1 * ψ x ^ j.1 * ρ x).det := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i a ↦ (p i.1).coeff a.1
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ ∫ x : ℝ, φ x ^ a.1 * ψ x ^ b.1 * ρ x
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun b j ↦ (q j.1).coeff b.1
  have hmat : (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, (p i.1).eval (φ x) * (q j.1).eval (ψ x) * ρ x) = L * M * R := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, M, R]
    have hexp : (fun x : ℝ ↦ (p i.1).eval (φ x) * (q j.1).eval (ψ x) * ρ x) =
        fun x : ℝ ↦ ∑ a : Fin n, ∑ b : Fin n,
          ((p i.1).coeff a.1 * (q j.1).coeff b.1) * (φ x ^ a.1 * ψ x ^ b.1 * ρ x) := by
      ext x
      rw [poly_eval_fin (hpd i.1 ▸ i.2) (φ x), poly_eval_fin (hqd j.1 ▸ j.2) (ψ x),
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexp, integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hint a b).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun b _ ↦ (hint _ b).const_mul _, integral_const_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun i a hia ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpd i.1]; exact hia)]
    exact Finset.prod_eq_one fun i _ ↦ monic_coeff_diag (hp i.1) (hpd i.1)
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := R) fun b j hjb ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hqd j.1]; exact hjb)]
    exact Finset.prod_eq_one fun j _ ↦ monic_coeff_diag (hq j.1) (hqd j.1)
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hL_det, hR_det, one_mul, mul_one]

private lemma integrable_pow_of_monic {n : ℕ} {q₀ : ℕ → ℝ[X]}
    (hq₀ : ∀ k, (q₀ k).Monic) (hqd₀ : ∀ k, (q₀ k).natDegree = k)
    {f ρ : ℝ → ℝ}
    (h : ∀ k < n, Integrable (fun x : ℝ ↦ f x * (q₀ k).eval (Real.cosh x) * ρ x))
    (b : ℕ) (hb : b < n) :
    Integrable (fun x : ℝ ↦ f x * Real.cosh x ^ b * ρ x) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    have heval (y : ℝ) : (q₀ b).eval y = y ^ b + ∑ r ∈ Finset.range b, (q₀ b).coeff r * y ^ r := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq (hqd₀ b))),
        Finset.sum_range_succ, monic_coeff_diag (hq₀ b) (hqd₀ b), one_mul, add_comm]
    have hfn : (fun x : ℝ ↦ f x * Real.cosh x ^ b * ρ x) =
        fun x : ℝ ↦ f x * (q₀ b).eval (Real.cosh x) * ρ x -
          ∑ r ∈ Finset.range b, (q₀ b).coeff r * (f x * Real.cosh x ^ r * ρ x) := by
      ext x
      rw [heval (Real.cosh x), mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_congr rfl (fun r _ ↦ show f x * ((q₀ b).coeff r * Real.cosh x ^ r) * ρ x =
          (q₀ b).coeff r * (f x * Real.cosh x ^ r * ρ x) by ring), add_sub_cancel_right]
    rw [hfn]
    exact (h b hb).sub (integrable_finsetSum (Finset.range b) fun r hr ↦
      (ih r (Finset.mem_range.mp hr) (lt_trans (Finset.mem_range.mp hr) hb)).const_mul _)

private lemma det_eq_prod_scale_mul_det_poly {n : ℕ} {ρ : ℝ → ℝ} {scale : ℕ → ℝ}
    {q₀ : ℕ → ℝ[X]} (hq₀ : ∀ k, (q₀ k).Monic) (hqd₀ : ∀ k, (q₀ k).natDegree = k)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hint_q0 : ∀ (a : Fin n) (k : ℕ) (_ : k < n),
      Integrable (fun x : ℝ ↦ (x ^ 2) ^ a.1 * (q₀ k).eval (Real.cosh x) * ρ x))
    (hentry : ∀ i j : Fin n,
      M i j = scale j.1 * ∫ x : ℝ, (x ^ 2) ^ i.1 * (q₀ j.1).eval (Real.cosh x) * ρ x)
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k) :
    M.det = (∏ j : Fin n, scale j.1) *
      (Matrix.of fun i j : Fin n ↦
        ∫ x : ℝ, (p i.1).eval (x ^ 2) * (q j.1).eval (Real.cosh x) * ρ x).det := by
  have hint : ∀ a b : Fin n, Integrable (fun x : ℝ ↦ (x ^ 2) ^ a.1 * (Real.cosh x) ^ b.1 * ρ x) :=
    fun a b ↦ integrable_pow_of_monic hq₀ hqd₀ (hint_q0 a) b.1 b.2
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    ∫ x : ℝ, (Polynomial.X ^ i.1 : ℝ[X]).eval (x ^ 2) * (q₀ j.1).eval (Real.cosh x) * ρ x
  have hM : M = Matrix.of fun i j : Fin n ↦ scale j.1 * A i j := by ext i j; simp [hentry, A]
  rw [hM, Matrix.det_mul_row (fun j : Fin n ↦ scale j.1) (fun i j ↦ A i j),
    det_integral_poly_eq_monomial hint
      (fun k ↦ Polynomial.monic_X_pow k) (fun k ↦ Polynomial.natDegree_X_pow k) hq₀ hqd₀,
    det_integral_poly_eq_monomial hint hp hpd hq hqd]

private lemma exp_cosh_prod (s α x : ℝ) :
    (Real.exp x + Real.exp (-x)) * (Real.exp (α * x) + s * Real.exp (-(α * x))) =
      (Real.exp ((α + 1) * x) + s * Real.exp (-((α + 1) * x))) +
        (Real.exp ((α - 1) * x) + s * Real.exp (-((α - 1) * x))) := by
  have h1 : (Real.exp x + Real.exp (-x)) * (Real.exp (α * x) + s * Real.exp (-(α * x))) =
      (Real.exp x * Real.exp (α * x) + s * (Real.exp (-x) * Real.exp (-(α * x)))) +
        (Real.exp (-x) * Real.exp (α * x) + s * (Real.exp x * Real.exp (-(α * x)))) := by ring
  rw [h1]; simp only [← Real.exp_add, show x + α * x = (α + 1) * x by ring,
    show -x + -(α * x) = -((α + 1) * x) by ring, show -x + α * x = (α - 1) * x by ring,
    show x + -(α * x) = -((α - 1) * x) by ring]

private lemma two_mul_cosh_mul_sinh (α x : ℝ) :
    2 * Real.cosh x * Real.sinh (α * x) =
      Real.sinh ((α + 1) * x) + Real.sinh ((α - 1) * x) := by
  rw [Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq]
  have h := exp_cosh_prod (-1) α x; linarith

private lemma two_mul_cosh_mul_cosh (α x : ℝ) :
    2 * Real.cosh x * Real.cosh (α * x) =
      Real.cosh ((α + 1) * x) + Real.cosh ((α - 1) * x) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]
  have h := exp_cosh_prod 1 α x; linarith

private lemma monic_X_mul_sub_C_mul {p1 p0 : ℝ[X]} {k : ℕ} (r : ℝ)
    (hm1 : p1.Monic) (hd1 : p1.natDegree = k + 1) (hd0 : p0.natDegree = k) :
    (X * p1 - C r * p0).Monic ∧ (X * p1 - C r * p0).natDegree = k + 2 := by
  have hX1 : (X * p1).Monic := Polynomial.monic_X.mul hm1
  have hdegX1 : (X * p1).natDegree = k + 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
    ring
  have hdeg2 : (C r * p0).natDegree < (X * p1).natDegree := by
    rw [hdegX1]; exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp [hd0])
  exact ⟨hX1.sub_of_left (Polynomial.degree_lt_degree hdeg2),
    by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg2, hdegX1]⟩

private noncomputable def chebMonicU (c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C c
  | k + 2 => X * chebMonicU c (k + 1) - C (1 / 4 : ℝ) * chebMonicU c k

private lemma chebMonicU_monic_and_deg (c : ℝ) (k : ℕ) :
    (chebMonicU c k).Monic ∧ (chebMonicU c k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicU]
    · rw [chebMonicU]; exact ⟨Polynomial.monic_X_add_C _, Polynomial.natDegree_X_add_C _⟩
    · rw [chebMonicU]
      exact monic_X_mul_sub_C_mul _ (ih (k + 1) (by omega)).1
        (ih (k + 1) (by omega)).2 (ih k (by omega)).2

private lemma chebMonicU_eval_sinh (c a : ℝ) {S : ℝ → ℝ} (x : ℝ)
    (h0 : S x = Real.sinh (a * x))
    (h1 : 2 * (Real.cosh x + c) * S x = Real.sinh ((a + 1) * x)) (k : ℕ) :
    (2 : ℝ) ^ k * (chebMonicU c k).eval (Real.cosh x) * S x =
      Real.sinh (((k : ℝ) + a) * x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicU, h0]
    · simpa [chebMonicU, add_comm] using h1
    · rw [chebMonicU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      have hsplit : (2 : ℝ) ^ (k + 2) *
            (Real.cosh x * (chebMonicU c (k + 1)).eval (Real.cosh x) -
              1 / 4 * (chebMonicU c k).eval (Real.cosh x)) * S x =
          2 * Real.cosh x * ((2 : ℝ) ^ (k + 1) * (chebMonicU c (k + 1)).eval (Real.cosh x) * S x) -
            ((2 : ℝ) ^ k * (chebMonicU c k).eval (Real.cosh x) * S x) := by
        rw [pow_succ _ (k + 1), pow_succ _ k]; ring
      rw [hsplit, ih (k + 1) (by omega), ih k (by omega), two_mul_cosh_mul_sinh,
        show (((k + 1 : ℕ) : ℝ) + a + 1) = (((k + 2 : ℕ) : ℝ) + a) by push_cast; ring,
        show (((k + 1 : ℕ) : ℝ) + a - 1) = ((k : ℝ) + a) by push_cast; ring]; ring

private noncomputable def chebMonicCos : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => X * chebMonicCos (k + 1) -
      C (if k = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)) * chebMonicCos k

private lemma chebMonicCos_monic_and_deg (k : ℕ) :
    (chebMonicCos k).Monic ∧ (chebMonicCos k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicCos]
    · simp [chebMonicCos]
    · rw [chebMonicCos]
      exact monic_X_mul_sub_C_mul _ (ih (k + 1) (by omega)).1
        (ih (k + 1) (by omega)).2 (ih k (by omega)).2

private lemma chebMonicCos_eval (k : ℕ) (x : ℝ) :
    (if k = 0 then (1 : ℝ) else (2 : ℝ) ^ (k - 1)) * (chebMonicCos k).eval (Real.cosh x) =
      Real.cosh ((k : ℝ) * x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [chebMonicCos]
    · simp [chebMonicCos]
    · rw [chebMonicCos, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, Nat.zero_add, pow_one, chebMonicCos, Polynomial.eval_X,
          Polynomial.eval_one]
        have h2 := two_mul_cosh_mul_cosh 1 x
        simp only [one_mul, one_add_one_eq_two, sub_self, zero_mul, Real.cosh_zero] at h2; linarith
      · have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hk0] at ih1 ih0 ⊢
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hsplit : (2 : ℝ) ^ (k + 1) *
              (Real.cosh x * (chebMonicCos (k + 1)).eval (Real.cosh x) -
                1 / 4 * (chebMonicCos k).eval (Real.cosh x)) =
            2 * Real.cosh x * ((2 : ℝ) ^ k * (chebMonicCos (k + 1)).eval (Real.cosh x)) -
              ((2 : ℝ) ^ (k - 1) * (chebMonicCos k).eval (Real.cosh x)) := by
          rw [pow_succ _ k, ← Nat.sub_add_cancel hk1, pow_succ _ (k - 1), Nat.sub_add_cancel hk1]
          ring
        rw [hsplit, ih1, ih0, two_mul_cosh_mul_cosh,
          show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
          show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring]; ring

/-- Monic polynomial determinantal formula for type $A_{n-1}$. -/
theorem sklyaninWhittakerIntegral_A_eq_det_poly {n : ℕ} {w : ℝ → ℝ}
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ i.1 * Real.exp (((j.1 : ℝ) - ((n : ℝ) - 1) / 2) * x) * w x))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k) :
    sklyaninWhittakerIntegral .A n w =
      (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n ↦
          ∫ x : ℝ, (p i.1).eval x * (q j.1).eval (Real.exp x) *
            sklyaninEffectiveWeight .A n w x).det := by
  have hpt (a b : ℕ) (x : ℝ) :
      x ^ a * (Real.exp x) ^ b * sklyaninEffectiveWeight .A n w x =
        x ^ a * Real.exp (((b : ℝ) - ((n : ℝ) - 1) / 2) * x) * w x := by
    simp only [sklyaninEffectiveWeight_def, ← Real.exp_nat_mul]
    rw [mul_assoc (x ^ a), ← mul_assoc (Real.exp _), ← Real.exp_add,
      show (b : ℝ) * x + -(((n : ℝ) - 1) / 2) * x = ((b : ℝ) - ((n : ℝ) - 1) / 2) * x by ring,
      ← mul_assoc]
  rw [sklyaninWhittakerIntegral_A_eq_det hw]
  congr 1
  rw [det_integral_poly_eq_monomial
    (fun a b ↦ (hw a b).congr (Filter.Eventually.of_forall fun x ↦ (hpt a.1 b.1 x).symm))
    hp hpd hq hqd]
  congr 1; ext i j
  simp only [Matrix.of_apply, sklyaninMoment_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hpt i.1 j.1 x).symm)

private lemma chebMonicU_sinh_half (k : ℕ) (x : ℝ) :
    (2 : ℝ) ^ k * (chebMonicU (1 / 2) k).eval (Real.cosh x) * Real.sinh (x / 2) =
      Real.sinh (((k : ℝ) + 1 / 2) * x) := by
  refine chebMonicU_eval_sinh (1 / 2) (1 / 2) x (S := fun t ↦ Real.sinh (t / 2))
    (by congr 1; ring) ?_ k
  have h := two_mul_cosh_mul_sinh (1 / 2) x
  rw [show (1 / 2 - 1 : ℝ) * x = -(1 / 2 * x) by ring, Real.sinh_neg] at h
  rw [show x / 2 = 1 / 2 * x by ring]; linarith
private lemma chebMonicU_sinh_one (k : ℕ) (x : ℝ) :
    (2 : ℝ) ^ k * (chebMonicU 0 k).eval (Real.cosh x) * Real.sinh x =
      Real.sinh (((k : ℝ) + 1) * x) := by
  refine chebMonicU_eval_sinh 0 1 x (S := Real.sinh) (by simp) ?_ k
  have h := two_mul_cosh_mul_sinh 1 x
  simp only [one_mul, sub_self, zero_mul, Real.sinh_zero, add_zero] at h
  simpa [add_comm] using h
private lemma inv_two_pow_mul_two_pow (k : ℕ) : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
private lemma sum_fin_val_id (n : ℕ) : ∑ k : Fin n, k.1 = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n, Finset.sum_range_id]
private lemma half_sub_neg_exp_eq_sinh (a : ℕ) (α x : ℝ) (w : ℝ → ℝ) :
    (1 / 2 : ℝ) * (x ^ (2 * a + 1) * Real.exp (α * x) * w x -
      x ^ (2 * a + 1) * Real.exp (-α * x) * w x) =
    (x ^ 2) ^ a * (x * Real.sinh (α * x) * w x) := by
  have h1 : (1 / 2 : ℝ) * (x ^ (2 * a + 1) * Real.exp (α * x) * w x -
        x ^ (2 * a + 1) * Real.exp (-α * x) * w x) =
      x ^ (2 * a + 1) * w x * ((Real.exp (α * x) - Real.exp (-(α * x))) / 2) := by
    rw [show -(α * x) = -α * x by ring]; ring
  rw [h1, ← Real.sinh_eq, pow_succ, ← pow_mul]; ring
private lemma matrix_of_half_sub_eq_add_neg_one (w : ℝ → ℝ) (r : ℕ) (s : ℕ → ℝ) (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦
      (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1 + r) (s j.1) -
        sklyaninMoment w (2 * i.1 + r) (-s j.1))) =
    Matrix.of fun i j : Fin n ↦
      (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1 + r) (s j.1) +
        (-1 : ℝ) * sklyaninMoment w (2 * i.1 + r) (-s j.1)) := by
  ext i j; simp only [Matrix.of_apply]; ring
private lemma det_signed_moment_eq_prod_scale_mul_det_poly {n r : ℕ} {ε : ℝ} {w ρ : ℝ → ℝ}
    {s : ℕ → ℝ} {scale invScale : ℕ → ℝ} {q₀ : ℕ → ℝ[X]}
    (hw_even : Function.Even w)
    (hw : ∀ i j : Fin n, Integrable (fun x : ℝ ↦ x ^ (2 * i.1 + r) * Real.exp (s j.1 * x) * w x))
    (hq₀ : ∀ k, (q₀ k).Monic) (hqd₀ : ∀ k, (q₀ k).natDegree = k)
    (hinv : ∀ k, invScale k * scale k = 1)
    (hpt : ∀ (a k : ℕ) (x : ℝ),
      (1 / 2 : ℝ) * (x ^ (2 * a + r) * Real.exp (s k * x) * w x +
        ε * (x ^ (2 * a + r) * Real.exp (-s k * x) * w x)) =
      scale k * ((x ^ 2) ^ a * (q₀ k).eval (Real.cosh x) * ρ x))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k) :
    (Matrix.of fun i j : Fin n ↦
      (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1 + r) (s j.1) +
        ε * sklyaninMoment w (2 * i.1 + r) (-s j.1))).det =
      (∏ j : Fin n, scale j.1) *
        (Matrix.of fun i j : Fin n ↦
          ∫ x : ℝ, (p i.1).eval (x ^ 2) * (q j.1).eval (Real.cosh x) * ρ x).det := by
  refine det_eq_prod_scale_mul_det_poly hq₀ hqd₀ ?_ ?_ hp hpd hq hqd
  · intro a k hk
    have hpos := hw a ⟨k, hk⟩
    refine (((hpos.add ((integrable_neg_exp_of_even hw_even hpos).const_mul ε)).const_mul
      (1 / 2 : ℝ)).const_mul (invScale k)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]; rw [hpt, ← mul_assoc, hinv, one_mul]
  · intro i j
    simp only [Matrix.of_apply, sklyaninMoment_def]
    rw [← integral_const_mul ε, ← integral_add (hw i j)
        ((integrable_neg_exp_of_even hw_even (hw i j)).const_mul ε),
      ← integral_const_mul (1 / 2 : ℝ), ← integral_const_mul (scale j.1)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hpt i.1 j.1 x)

/-- Monic polynomial determinantal formula for type $B_n$ (`1 ≤ n`, even `w`). -/
theorem sklyaninWhittakerIntegral_B_eq_det_poly {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_even : Function.Even w)
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1 / 2) * x) * w x))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k) :
    sklyaninWhittakerIntegral .B n w =
      (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
        (Matrix.of fun i j : Fin n ↦
          ∫ x : ℝ, (p i.1).eval (x ^ 2) * (q j.1).eval (Real.cosh x) *
            sklyaninEffectiveWeight .B n w x).det := by
  rw [sklyaninWhittakerIntegral_B_eq_det hn hw_even hw,
    matrix_of_half_sub_eq_add_neg_one w 1 (fun k ↦ (k : ℝ) + 1 / 2) n,
    det_signed_moment_eq_prod_scale_mul_det_poly (r := 1) (ε := -1)
      (ρ := sklyaninEffectiveWeight .B n w)
      (s := fun k ↦ (k : ℝ) + 1 / 2) (scale := fun j ↦ (2 : ℝ) ^ j)
      (invScale := fun j ↦ (2 : ℝ)⁻¹ ^ j) (q₀ := chebMonicU (1 / 2))
      hw_even hw (chebMonicU_monic_and_deg (1 / 2) · |>.1)
      (chebMonicU_monic_and_deg (1 / 2) · |>.2) inv_two_pow_mul_two_pow
      (fun a k x ↦ by
        rw [neg_one_mul, ← sub_eq_add_neg, half_sub_neg_exp_eq_sinh, ← chebMonicU_sinh_half,
          sklyaninEffectiveWeight_def]; ring)
      hp hpd hq hqd,
    Finset.prod_pow_eq_pow_sum, sum_fin_val_id]
  ring

/-- Monic polynomial determinantal formula for type $C_n$ (`1 ≤ n`, even `w`). -/
theorem sklyaninWhittakerIntegral_C_eq_det_poly {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_even : Function.Even w)
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ (2 * i.1 + 1) * Real.exp (((j.1 : ℝ) + 1) * x) * w x))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k) :
    sklyaninWhittakerIntegral .C n w =
      (2 : ℝ) ^ (n * (n - 1) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2) *
        (Matrix.of fun i j : Fin n ↦
          ∫ x : ℝ, (p i.1).eval (x ^ 2) * (q j.1).eval (Real.cosh x) *
            sklyaninEffectiveWeight .C n w x).det := by
  rw [sklyaninWhittakerIntegral_C_eq_det hn hw_even hw,
    matrix_of_half_sub_eq_add_neg_one w 1 (fun k ↦ (k : ℝ) + 1) n,
    det_signed_moment_eq_prod_scale_mul_det_poly (r := 1) (ε := -1)
      (ρ := sklyaninEffectiveWeight .C n w)
      (s := fun k ↦ (k : ℝ) + 1) (scale := fun j ↦ (2 : ℝ)⁻¹ * (2 : ℝ) ^ j)
      (invScale := fun j ↦ 2 * (2 : ℝ)⁻¹ ^ j) (q₀ := chebMonicU 0)
      hw_even hw (chebMonicU_monic_and_deg 0 · |>.1) (chebMonicU_monic_and_deg 0 · |>.2)
      (fun k ↦ by
        rw [mul_assoc, mul_left_comm ((2 : ℝ)⁻¹ ^ k), inv_two_pow_mul_two_pow, mul_one,
          mul_inv_cancel₀ two_ne_zero])
      (fun a k x ↦ by
        rw [neg_one_mul, ← sub_eq_add_neg, half_sub_neg_exp_eq_sinh, ← chebMonicU_sinh_one,
          sklyaninEffectiveWeight_def]; ring)
      hp hpd hq hqd,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, sum_fin_val_id]
  have hcancel : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rw [← mul_assoc ((2 : ℝ) ^ n * (4 * Real.pi ^ 2)⁻¹ ^ (n ^ 2)), ← mul_assoc,
    mul_right_comm ((2 : ℝ) ^ n), hcancel, one_mul]; ring

/-- Monic polynomial determinantal formula for type $D_n$ (`1 ≤ n`, even `w`). -/
theorem sklyaninWhittakerIntegral_D_eq_det_poly {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ}
    (hw_even : Function.Even w)
    (hw : ∀ i j : Fin n,
      Integrable (fun x : ℝ ↦ x ^ (2 * i.1) * Real.exp ((j.1 : ℝ) * x) * w x))
    {p q : ℕ → ℝ[X]}
    (hp : ∀ k, (p k).Monic) (hpd : ∀ k, (p k).natDegree = k)
    (hq : ∀ k, (q k).Monic) (hqd : ∀ k, (q k).natDegree = k) :
    sklyaninWhittakerIntegral .D n w =
      (2 : ℝ) ^ ((n - 1) * (n - 2) / 2) * (4 * Real.pi ^ 2)⁻¹ ^ (n * (n - 1)) *
        (Matrix.of fun i j : Fin n ↦
          ∫ x : ℝ, (p i.1).eval (x ^ 2) * (q j.1).eval (Real.cosh x) *
            sklyaninEffectiveWeight .D n w x).det := by
  let sc : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (2 : ℝ) ^ (k - 1)
  have hmat :
      (Matrix.of fun i j : Fin n ↦
        (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1) (j.1 : ℝ) +
          sklyaninMoment w (2 * i.1) (-(j.1 : ℝ)))) =
      Matrix.of fun i j : Fin n ↦
        (1 / 2 : ℝ) * (sklyaninMoment w (2 * i.1 + 0) (j.1 : ℝ) +
          1 * sklyaninMoment w (2 * i.1 + 0) (-(j.1 : ℝ))) := by
    ext i j; simp only [Matrix.of_apply, add_zero]; ring
  rw [sklyaninWhittakerIntegral_D_eq_det hn hw_even hw, hmat,
    det_signed_moment_eq_prod_scale_mul_det_poly (r := 0) (ε := 1)
      (ρ := sklyaninEffectiveWeight .D n w) (q₀ := chebMonicCos) (scale := sc)
      (s := fun k ↦ (k : ℝ))
      (invScale := fun k ↦ if k = 0 then 1 else (2 : ℝ)⁻¹ ^ (k - 1))
      hw_even (fun i j ↦ by simpa using hw i j)
      (chebMonicCos_monic_and_deg · |>.1) (chebMonicCos_monic_and_deg · |>.2)
      (fun k ↦ by
        dsimp only [sc]; split_ifs <;> first | exact mul_one 1 | exact inv_two_pow_mul_two_pow _)
      (fun a k x ↦ by
        have h1 : (1 / 2 : ℝ) * (x ^ (2 * a + 0) * Real.exp ((k : ℝ) * x) * w x +
              1 * (x ^ (2 * a + 0) * Real.exp (-(k : ℝ) * x) * w x)) =
            x ^ (2 * a) * w x * ((Real.exp ((k : ℝ) * x) + Real.exp (-((k : ℝ) * x))) / 2) := by
          rw [show -((k : ℝ) * x) = -(k : ℝ) * x by ring]; ring
        rw [h1, ← Real.cosh_eq, ← chebMonicCos_eval, sklyaninEffectiveWeight_def, ← pow_mul]
        dsimp only [sc]; ring)
      hp hpd hq hqd]
  have hprod_col : (∏ j : Fin n, sc j.1) = (2 : ℝ) ^ ((n - 1) * (n - 2) / 2) := by
    have hpow_eq : (∏ j : Fin n, sc j.1) = ∏ j : Fin n, (2 : ℝ) ^ (j.1 - 1) :=
      Finset.prod_congr rfl fun j _ ↦ by simp only [sc]; split_ifs with hj0 <;> simp [hj0]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hpow_eq, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_succ]; simp [sum_fin_val_id]
  rw [hprod_col]; ring

end Papers.arxiv_2603_12438
