module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_16544.DeterminantRatio
public import Papers.arxiv_2606_16544.SobolevSystem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Determinant Soliton Family in $H^1(\mathbb{R})^N$, Symmetries, and Parameter Derivatives

This module formalizes under standard Lean axioms the $H^1(\mathbb{R})^N$ decay and
lifting, translation/sign symmetries, ground-state fixed sign, and parameter-derivative
kernel directions $\partial_{a_k} U^a$ for the $N$-soliton determinant family.

## Main declarations

* `Papers.arxiv_2606_16544.memLp_two_detSolProfile`, `memLp_two_deriv_detSolProfile`,
  `detSolH1`, `isNLSSolution_detSolH1`, `detSolH1_ne_zero`, `detSolProfile_left_asymptotic`:
  $H^1(\mathbb{R})^N$ lift, weak NLS verification, left asymptotics, and nontriviality.
* `detSolProfile_add_shift`, `detSolProfile_mul_sign`,
  `detSolProfile_zero_pos_of_pos`, `detSolProfile_zero_mul_a_pos`: symmetries and fixed sign.
* `detSolParamDeriv`, `detSolParamDerivH1`, `detSolParamDerivH1_mem_h1KernelSubmodule`,
  `detSolParamDeriv_left_asymptotic`, `linearIndependent_detSolParamDerivH1`:
  parameter derivatives, linearized kernel membership, and linear independence.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  Sections 2.2–2.3 and Section 3.3 ($\partial_{a_k} U^a$).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open Asymptotics Filter MeasureTheory Matrix Set
open scoped Topology

private lemma memLp_two_of_exp_decay {f : ℝ → ℝ} (hf : Continuous f)
    (hdec : ∃ C ≥ 0, ∃ c > 0, ∀ x : ℝ, |f x| ≤ C * Real.exp (-c * |x|)) :
    MemLp f 2 volume := by
  rcases hdec with ⟨C, hC, c, hc, hbound⟩
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(2 * c) * |x|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_exp_mul_Iic (by linarith : 0 < 2 * c) 0).congr_fun
        (fun x hx ↦ by simp only [abs_of_nonpos hx]; ring_nf) measurableSet_Iic,
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * c) < 0) 0).congr_fun
        (fun x hx ↦ by simp only [abs_of_pos hx]) measurableSet_Ioi⟩
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine (hint.const_mul (C ^ 2)).mono' (hf.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x))]
  have h1 : (f x) ^ 2 ≤ (C * Real.exp (-c * |x|)) ^ 2 := by
    rw [← sq_abs (f x)]
    exact sq_le_sq' (by linarith [abs_nonneg (f x), mul_nonneg hC (Real.exp_pos (-c * |x|)).le])
      (hbound x)
  refine h1.trans_eq ?_; rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; push_cast; ring

private lemma exp_decay_of_one_add_solitonMatrix_system {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0)
    (z u : ℝ → Fin N → ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hz : ∀ x : ℝ, (1 + solitonMatrix μ a x) *ᵥ z x = Matrix.diagonal (solitonAuxVec μ a x) *ᵥ u x)
    (hu : ∀ x : ℝ, ∀ j : Fin N, |u x j| ≤ B₀) (i : Fin N) :
    (∃ B₁ ≥ 0, ∀ x : ℝ, |solitonAuxVec μ a x i * z x i| ≤ B₁) ∧
    (∃ C ≥ 0, ∃ c > 0, ∀ x : ℝ,
      |Real.sqrt (2 * spectralRate μ i) * z x i| ≤ C * Real.exp (-c * |x|)) := by
  obtain ⟨c₀, hc₀, hC⟩ := exists_pos_coercive_cauchyMatrix ⟨i, Finset.mem_univ i⟩ hμ_mono hμ_neg
  have hprod_bound : ∀ x : ℝ, |solitonAuxVec μ a x i * z x i| ≤ Real.sqrt N * B₀ / c₀ := fun x ↦ by
    let v := solitonAuxVec μ a x; let C := Matrix.cauchyMatrix (spectralRate μ) (spectralRate μ)
    let V := Matrix.diagonal v; let D := Matrix.diagonal (fun j ↦ (v j)⁻¹)
    let Dsq := Matrix.diagonal (fun j ↦ (v j)⁻¹ ^ 2)
    have hv_ne : ∀ j : Fin N, v j ≠ 0 := fun j ↦ by
      rw [show v j = solitonAuxVec μ a x j from rfl, solitonAuxVec_apply]
      exact mul_ne_zero (div_ne_zero (ha j) (Real.sqrt_ne_zero'.mpr
        (by linarith [spectralRate_pos hμ_neg j]))) (Real.exp_ne_zero _)
    have hDV : D * V = 1 := by
      ext j k
      simp only [D, V, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hjk
      · subst hjk; exact inv_mul_cancel₀ (hv_ne j)
      · rfl
    have hfac : 1 + solitonMatrix μ a x = V * ((Dsq + C) * V) := by
      have hV : V * (Dsq * V) = 1 := by
        ext j k; simp only [V, Dsq, Matrix.diagonal_mul_diagonal, sq, Matrix.diagonal_apply,
          Matrix.one_apply]
        split_ifs with hjk
        · subst hjk
          calc v j * ((v j)⁻¹ * (v j)⁻¹ * v j) = (v j * (v j)⁻¹) * ((v j)⁻¹ * v j) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ (hv_ne j), inv_mul_cancel₀ (hv_ne j), mul_one]
        · rfl
      calc 1 + solitonMatrix μ a x = V * (Dsq * V) + V * (C * V) := by
            rw [hV, solitonMatrix_eq_diagonal_mul_cauchy hμ_neg, Matrix.mul_assoc V C V]
        _ = V * ((Dsq + C) * V) := by rw [← Matrix.mul_add, ← Matrix.add_mul]
    let w := V *ᵥ z x
    have hsys : (Dsq + C) *ᵥ w = u x := by
      calc (Dsq + C) *ᵥ w = (D * V) *ᵥ ((Dsq + C) *ᵥ (V *ᵥ z x)) := by rw [hDV, Matrix.one_mulVec]
        _ = D *ᵥ ((V * ((Dsq + C) * V)) *ᵥ z x) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = D *ᵥ (V *ᵥ u x) := by rw [← hfac, hz x]
        _ = u x := by rw [Matrix.mulVec_mulVec, hDV, Matrix.one_mulVec]
    have hcoerc : ∀ y : Fin N → ℝ, c₀ * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((Dsq + C) *ᵥ y) := fun y ↦ by
      rw [Matrix.add_mulVec, dotProduct_add]
      have hDsq : 0 ≤ y ⬝ᵥ (Dsq *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Dsq]
        exact Finset.sum_nonneg fun j _ ↦ by
          rw [← mul_assoc, mul_comm (y j), mul_assoc, ← sq]
          exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [hC y]
    have hnorm := dotProduct_self_le_of_coercive hc₀ hcoerc w; rw [hsys] at hnorm
    have hu_le : u x ⬝ᵥ u x ≤ N * B₀ ^ 2 := by
      rw [dotProduct]
      refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j : Fin N ↦ u x j * u x j)
        (g := fun _ : Fin N ↦ B₀ ^ 2) fun j _ ↦ ?_).trans_eq ?_
      · rw [← sq, ← sq_abs (u x j)]
        exact sq_le_sq' (by linarith [abs_nonneg (u x j)]) (hu x j)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hwi_sq : (v i * z x i) ^ 2 ≤ (N * B₀ ^ 2) / c₀ ^ 2 := by
      have hterm : (w i) ^ 2 ≤ w ⬝ᵥ w := by
        rw [dotProduct]; exact (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j))
          (Finset.mem_univ i)).trans_eq' (sq _).symm
      simpa [w, V, Matrix.mulVec_diagonal] using
        hterm.trans ((le_div_iff₀ (sq_pos_of_pos hc₀)).mpr (by linarith))
    calc |solitonAuxVec μ a x i * z x i|
        = Real.sqrt ((v i * z x i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((N * B₀ ^ 2) / c₀ ^ 2) := Real.sqrt_le_sqrt hwi_sq
      _ = Real.sqrt N * B₀ / c₀ := by rw [Real.sqrt_div (by positivity),
          Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hB₀, Real.sqrt_sq hc₀.le]
  refine ⟨⟨Real.sqrt N * B₀ / c₀, by positivity, hprod_bound⟩, ?_⟩
  let η₀ := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (spectralRate μ)
  have hη₀ : 0 < η₀ := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨i, Finset.mem_univ i⟩ (spectralRate μ)
    dsimp only [η₀]; rw [hj₀]; exact spectralRate_pos hμ_neg j₀
  have hη_le : ∀ j : Fin N, η₀ ≤ spectralRate μ j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  let C_v : ℝ := ∑ j : Fin N, |a j| / Real.sqrt (2 * spectralRate μ j)
  have hC_v : 0 ≤ C_v := Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  let coef_i : ℝ := Real.sqrt (2 * spectralRate μ i) * (Real.sqrt (2 * spectralRate μ i) / |a i|)
  have hcoef_i : 0 ≤ coef_i := by positivity
  let B₁ := Real.sqrt N * B₀ / c₀
  let C₁ : ℝ := coef_i * B₁; let C₂ : ℝ := Real.sqrt (2 * spectralRate μ i) * (B₀ * C_v)
  refine ⟨max C₁ C₂, le_max_of_le_left (mul_nonneg hcoef_i (by positivity)), η₀, hη₀, fun x ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hx : 0 ≤ x
  · have hv_ne : |solitonAuxVec μ a x i| =
        (|a i| / Real.sqrt (2 * spectralRate μ i)) * Real.exp (spectralRate μ i * x) := by
      simp only [solitonAuxVec_apply, abs_mul, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hdiv_pos : 0 < |a i| / Real.sqrt (2 * spectralRate μ i) :=
      div_pos (abs_pos.mpr (ha i)) (Real.sqrt_pos.mpr (by linarith [spectralRate_pos hμ_neg i]))
    have h3 : Real.exp (spectralRate μ i * x) * |z x i| ≤
        Real.sqrt (2 * spectralRate μ i) / |a i| * B₁ := by
      have h1 : |solitonAuxVec μ a x i| * |z x i| ≤ B₁ := by simpa [abs_mul] using hprod_bound x
      rw [hv_ne, mul_assoc] at h1
      simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
        (le_div_iff₀' hdiv_pos).mpr h1
    have hf_le : |z x i| ≤
        (Real.sqrt (2 * spectralRate μ i) / |a i| * B₁) * Real.exp (-spectralRate μ i * x) := by
      calc |z x i|
          = Real.exp (-spectralRate μ i * x) * (Real.exp (spectralRate μ i * x) * |z x i|) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-spectralRate μ i * x) * (Real.sqrt (2 * spectralRate μ i) / |a i| * B₁) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = (Real.sqrt (2 * spectralRate μ i) / |a i| * B₁) * Real.exp (-spectralRate μ i * x) := by
            ring
    have hexp_le : Real.exp (-spectralRate μ i * x) ≤ Real.exp (-η₀ * |x|) := by
      rw [abs_of_nonneg hx]; exact Real.exp_le_exp.mpr (by nlinarith [hη_le i])
    calc Real.sqrt (2 * spectralRate μ i) * |z x i|
        ≤ C₁ * Real.exp (-spectralRate μ i * x) :=
          (mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg _)).trans_eq
            (by dsimp [C₁, coef_i]; ring)
      _ ≤ C₁ * Real.exp (-η₀ * |x|) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ max C₁ C₂ * Real.exp (-η₀ * |x|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hx' : x ≤ 0 := le_of_not_ge hx
    let rhs := Matrix.diagonal (solitonAuxVec μ a x) *ᵥ u x
    have hz_eq : z x = (1 + solitonMatrix μ a x)⁻¹ *ᵥ rhs := by
      have hmul := congrArg ((1 + solitonMatrix μ a x)⁻¹ *ᵥ ·) (hz x)
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)),
        Matrix.one_mulVec] at hmul
    have hv_sum : solitonAuxVec μ a x ⬝ᵥ solitonAuxVec μ a x ≤ (C_v * Real.exp (η₀ * x)) ^ 2 := by
      have hsum_vj : ∑ j : Fin N, |solitonAuxVec μ a x j| ≤ C_v * Real.exp (η₀ * x) := by
        rw [show C_v = ∑ j : Fin N, |a j| / Real.sqrt (2 * spectralRate μ j) from rfl,
          Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [solitonAuxVec_apply, abs_mul, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hη_le j]))
          (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      have hsum_nonneg : 0 ≤ ∑ j : Fin N, |solitonAuxVec μ a x j| :=
        Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      rw [show solitonAuxVec μ a x ⬝ᵥ solitonAuxVec μ a x =
        ∑ j : Fin N, |solitonAuxVec μ a x j| ^ 2 by simp only [dotProduct, sq_abs, ← sq]]
      exact (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _).trans
        (sq_le_sq' (by linarith [mul_nonneg hC_v (Real.exp_pos (η₀ * x)).le]) hsum_vj)
    have hrhs_le : rhs ⬝ᵥ rhs ≤ (B₀ * C_v * Real.exp (η₀ * x)) ^ 2 := by
      have h1 : rhs ⬝ᵥ rhs ≤ B₀ ^ 2 * (solitonAuxVec μ a x ⬝ᵥ solitonAuxVec μ a x) := by
        simp only [dotProduct, rhs, Matrix.mulVec_diagonal, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq : u x j ^ 2 ≤ B₀ ^ 2 := by
          rw [← sq_abs (u x j)]; exact sq_le_sq' (by linarith [abs_nonneg (u x j)]) (hu x j)
        rw [show (solitonAuxVec μ a x j * u x j) * (solitonAuxVec μ a x j * u x j) =
          u x j ^ 2 * (solitonAuxVec μ a x j * solitonAuxVec μ a x j) by ring]
        exact mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
      exact h1.trans ((mul_le_mul_of_nonneg_left hv_sum (sq_nonneg _)).trans_eq (by ring))
    have hzi_sq : (z x i) ^ 2 ≤ (B₀ * C_v * Real.exp (η₀ * x)) ^ 2 := by
      have hterm : (z x i) ^ 2 ≤ z x ⬝ᵥ z x := by
        rw [dotProduct]; exact (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z x j))
          (Finset.mem_univ i)).trans_eq' (sq _).symm
      rw [hz_eq] at hterm ⊢
      exact hterm.trans ((normSq_inv_one_add_solitonMatrix_mulVec_le a hμ_neg rhs x).trans hrhs_le)
    have hzi_le : |z x i| ≤ (B₀ * C_v) * Real.exp (η₀ * x) := by
      rw [← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_sq (mul_nonneg (mul_nonneg hB₀ hC_v) (Real.exp_pos _).le)]
      exact Real.sqrt_le_sqrt (hzi_sq.trans_eq (by ring))
    calc Real.sqrt (2 * spectralRate μ i) * |z x i|
        ≤ C₂ * Real.exp (η₀ * x) :=
          (mul_le_mul_of_nonneg_left hzi_le (Real.sqrt_nonneg _)).trans_eq (by dsimp [C₂]; ring)
      _ = C₂ * Real.exp (-η₀ * |x|) := by rw [abs_of_nonpos hx']; congr 2; ring
      _ ≤ max C₁ C₂ * Real.exp (-η₀ * |x|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma abs_detSolProfile_exp_decay {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (i : Fin N) :
    ∃ C ≥ 0, ∃ c > 0, ∀ x : ℝ, |detSolProfile μ a i x| ≤ C * Real.exp (-c * |x|) := by
  have hz : ∀ x : ℝ, (1 + solitonMatrix μ a x) *ᵥ solitonQVec μ a x =
      Matrix.diagonal (solitonAuxVec μ a x) *ᵥ (fun _ ↦ (1 : ℝ)) := fun x ↦ by
    rw [one_add_solitonMatrix_mulVec_solitonQVec hμ_neg x]; ext j; simp [Matrix.mulVec_diagonal]
  have hdec := (exp_decay_of_one_add_solitonMatrix_system hμ_mono hμ_neg ha (solitonQVec μ a)
    (fun _ _ ↦ 1) zero_le_one hz (fun _ _ ↦ by norm_num) i).2
  simpa only [← detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i] using hdec

private lemma abs_deriv_detSolProfile_exp_decay {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (i : Fin N) :
    ∃ C ≥ 0, ∃ c > 0, ∀ x : ℝ, |deriv (detSolProfile μ a i) x| ≤ C * Real.exp (-c * |x|) := by
  have hz₀ : ∀ x : ℝ, (1 + solitonMatrix μ a x) *ᵥ solitonQVec μ a x =
      Matrix.diagonal (solitonAuxVec μ a x) *ᵥ (fun _ ↦ (1 : ℝ)) := fun x ↦ by
    rw [one_add_solitonMatrix_mulVec_solitonQVec hμ_neg x]; ext j; simp [Matrix.mulVec_diagonal]
  choose B_vec hB_nonneg hB_bound using fun j : Fin N ↦
    (exp_decay_of_one_add_solitonMatrix_system hμ_mono hμ_neg ha (solitonQVec μ a)
      (fun _ _ ↦ 1) zero_le_one hz₀ (fun _ _ ↦ by norm_num) j).1
  let S₀ : ℝ := ∑ j : Fin N, B_vec j; let M_eta : ℝ := ∑ j : Fin N, spectralRate μ j
  let B_rhs : ℝ := M_eta + S₀
  have hB_rhs : 0 ≤ B_rhs := add_nonneg (Finset.sum_nonneg fun j _ ↦ (spectralRate_pos hμ_neg j).le)
    (Finset.sum_nonneg fun j _ ↦ hB_nonneg j)
  let q' : ℝ → Fin N → ℝ := fun x j ↦ deriv (fun t ↦ solitonQVec μ a t j) x
  let u : ℝ → Fin N → ℝ := fun x j ↦ spectralRate μ j - solitonAuxVec μ a x ⬝ᵥ solitonQVec μ a x
  have hz' : ∀ x : ℝ, (1 + solitonMatrix μ a x) *ᵥ q' x =
      Matrix.diagonal (solitonAuxVec μ a x) *ᵥ u x := fun x ↦ by
    have hq' := deriv_solitonQVec_system a hμ_neg x; dsimp only at hq'
    rw [hq']; ext j; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    dsimp only [u]; ring
  have hu : ∀ x : ℝ, ∀ j : Fin N, |u x j| ≤ B_rhs := fun x j ↦ by
    have hs_x : |solitonAuxVec μ a x ⬝ᵥ solitonQVec μ a x| ≤ S₀ := by
      rw [dotProduct]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ hB_bound m x)
    have hj_le : spectralRate μ j ≤ M_eta :=
      Finset.single_le_sum (fun m _ ↦ (spectralRate_pos hμ_neg m).le) (Finset.mem_univ j)
    exact (abs_sub _ _).trans
      (by rw [abs_of_pos (spectralRate_pos hμ_neg j)]; exact add_le_add hj_le hs_x)
  have hdec := (exp_decay_of_one_add_solitonMatrix_system hμ_mono hμ_neg ha q' u hB_rhs hz' hu i).2
  have hderiv_eq : ∀ x : ℝ, deriv (detSolProfile μ a i) x =
      Real.sqrt (2 * spectralRate μ i) * q' x i := fun x ↦ by
    have heq : detSolProfile μ a i =
        fun t ↦ Real.sqrt (2 * spectralRate μ i) * solitonQVec μ a t i := by
      ext t; exact detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i t
    rw [heq]; exact deriv_const_mul _ ((contDiff_solitonQVec a hμ_neg i).differentiable (by simp) x)
  simpa only [← hderiv_eq] using hdec

/-- $L^2(\mathbb{R})$ integrability of every component `detSolProfile μ a i`. -/
theorem memLp_two_detSolProfile {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (i : Fin N) :
    MemLp (detSolProfile μ a i) 2 volume :=
  memLp_two_of_exp_decay (contDiff_detSolProfile a hμ_neg i).continuous
    (abs_detSolProfile_exp_decay hμ_mono hμ_neg ha i)

/-- $L^2(\mathbb{R})$ integrability of `deriv (detSolProfile μ a i)`. -/
theorem memLp_two_deriv_detSolProfile {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (i : Fin N) :
    MemLp (deriv (detSolProfile μ a i)) 2 volume :=
  memLp_two_of_exp_decay ((show ContDiff ℝ 1 (detSolProfile μ a i) from
    (contDiff_detSolProfile a hμ_neg i).of_le (by simp)).continuous_deriv le_rfl)
    (abs_deriv_detSolProfile_exp_decay hμ_mono hμ_neg ha i)

/-- Left-tail asymptotic $U_i^a(x) = a_i e^{\eta_i x} + o(e^{\eta_i x})$ as $x \to -\infty$. -/
theorem detSolProfile_left_asymptotic {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ j, μ j < 0) (i : Fin N) :
    (fun x ↦ detSolProfile μ a i x - a i * Real.exp (spectralRate μ i * x)) =o[atBot]
      (fun x ↦ Real.exp (spectralRate μ i * x)) := by
  let η := spectralRate μ; let v := solitonAuxVec μ a; let q := solitonQVec μ a
  let M := solitonMatrix μ a
  have hsqrt_ne : Real.sqrt (2 * η i) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by linarith [spectralRate_pos hμ_neg i])
  have hdiff_eq : ∀ x : ℝ, detSolProfile μ a i x - a i * Real.exp (η i * x) =
      Real.exp (η i * x) * (-a i * ∑ j : Fin N, v x j / (η i + η j) * q x j) := fun x ↦ by
    have h1 : detSolProfile μ a i x - a i * Real.exp (η i * x) =
        Real.sqrt (2 * η i) * (q x i - v x i) := by
      rw [detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i x, mul_sub]
      congr 1; simp only [v, solitonAuxVec_apply]; rw [← mul_assoc, mul_div_cancel₀ _ hsqrt_ne]
    have h2 : q x i - v x i = -(M x *ᵥ q x) i := by
      have h := congrFun (one_add_solitonMatrix_mulVec_solitonQVec (a := a) hμ_neg x) i
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at h; linarith
    have h3 : (M x *ᵥ q x) i = v x i * ∑ j : Fin N, v x j / (η i + η j) * q x j := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change M x i j * q x j = _
      rw [show M x i j = v x i * v x j / (η i + η j) from
        solitonMatrix_apply_eq_auxVec hμ_neg x i j]
      ring
    have hv_eq : Real.sqrt (2 * η i) * v x i = a i * Real.exp (η i * x) := by
      simp only [v, solitonAuxVec_apply]; rw [← mul_assoc, mul_div_cancel₀ _ hsqrt_ne]
    rw [h1, h2, h3]
    calc Real.sqrt (2 * η i) * -(v x i * ∑ j : Fin N, v x j / (η i + η j) * q x j)
        = -(Real.sqrt (2 * η i) * v x i) * ∑ j : Fin N, v x j / (η i + η j) * q x j := by ring
      _ = Real.exp (η i * x) * (-a i * ∑ j : Fin N, v x j / (η i + η j) * q x j) := by
          rw [hv_eq]; ring
  have hv0 : ∀ j : Fin N, Tendsto (fun x : ℝ ↦ v x j) atBot (𝓝 0) := fun j ↦ by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (η j * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (spectralRate_pos hμ_neg j))
    simpa only [v, solitonAuxVec_apply, mul_zero] using hexp.const_mul (a j / Real.sqrt (2 * η j))
  have hq0 : ∀ j : Fin N, Tendsto (fun x : ℝ ↦ q x j) atBot (𝓝 0) := fun j ↦ by
    have hnorm0 : Tendsto (fun x : ℝ ↦ v x ⬝ᵥ v x) atBot (𝓝 0) := by
      simpa only [dotProduct, Finset.sum_const_zero, mul_zero] using
        tendsto_finsetSum Finset.univ fun m _ ↦ (hv0 m).mul (hv0 m)
    have hsq0 : Tendsto (fun x : ℝ ↦ Real.sqrt (v x ⬝ᵥ v x)) atBot (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp hnorm0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hsq0)
    have hterm : (q x j) ^ 2 ≤ q x ⬝ᵥ q x := by
      rw [dotProduct]; exact (Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (q x m))
        (Finset.mem_univ j)).trans_eq' (sq _).symm
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (hterm.trans ?_)
    rw [show q x = (1 + solitonMatrix μ a x)⁻¹ *ᵥ v x from solitonQVec_def μ a x]
    exact normSq_inv_one_add_solitonMatrix_mulVec_le a hμ_neg (v x) x
  have htail :
      Tendsto (fun x : ℝ ↦ -a i * ∑ j : Fin N, v x j / (η i + η j) * q x j) atBot (𝓝 0) := by
    have hsum0 : Tendsto (fun x : ℝ ↦ ∑ j : Fin N, v x j / (η i + η j) * q x j) atBot (𝓝 0) := by
      simpa only [Finset.sum_const_zero, mul_zero, zero_div] using
        tendsto_finsetSum Finset.univ fun j _ ↦ ((hv0 j).div_const (η i + η j)).mul (hq0 j)
    simpa only [mul_zero] using hsum0.const_mul (-a i)
  exact ((isBigO_refl (fun x : ℝ ↦ Real.exp (η i * x)) atBot).mul_isLittleO
    ((isLittleO_one_iff ℝ).mpr htail)).congr'
    (Eventually.of_forall fun x ↦ (hdiff_eq x).symm) (Eventually.of_forall fun _ ↦ mul_one _)

/-- Big-O exponential tail bound `detSolProfile μ a i =O[atBot] (fun x ↦ Real.exp (η i * x))`. -/
theorem detSolProfile_isBigO_exp_atBot {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ j, μ j < 0) (i : Fin N) :
    detSolProfile μ a i =O[atBot] (fun x ↦ Real.exp (spectralRate μ i * x)) :=
  (((detSolProfile_left_asymptotic (a := a) hμ_neg i).isBigO.add
    ((isBigO_refl _ atBot).const_mul_left (a i)))).congr'
    (Eventually.of_forall fun x ↦ by ring) EventuallyEq.rfl

/-- Nontriviality of profile component `detSolProfile μ a i` when `a i ≠ 0`. -/
theorem detSolProfile_ne_zero {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ j, μ j < 0) {i : Fin N} (hai : a i ≠ 0) :
    ∃ x : ℝ, detSolProfile μ a i x ≠ 0 := by
  have hlim : Tendsto (fun x ↦ detSolProfile μ a i x / Real.exp (spectralRate μ i * x))
      atBot (𝓝 (a i)) := by
    have h0 := (detSolProfile_left_asymptotic (a := a) hμ_neg i).tendsto_div_nhds_zero
    have hsub0 : Tendsto (fun x ↦ detSolProfile μ a i x / Real.exp (spectralRate μ i * x) - a i)
        atBot (𝓝 0) := h0.congr' (Eventually.of_forall fun x ↦ by
      field_simp [(Real.exp_ne_zero _ : Real.exp (spectralRate μ i * x) ≠ 0)])
    have hlim' := hsub0.add_const (a i); simp only [zero_add] at hlim'
    exact hlim'.congr (fun x ↦ by ring)
  obtain ⟨x, hx⟩ := (hlim.eventually_ne hai).exists
  exact ⟨x, fun h0 ↦ hx (by rw [h0, zero_div])⟩

/-- Determinant soliton family lifted into `H1RN N = Fin N → H1R`. -/
@[expose] def detSolH1 {N : ℕ} (μ a : Fin N → ℝ) : H1RN N :=
  @dite (H1RN N) (StrictMono μ ∧ (∀ j, μ j < 0) ∧ (∀ j, a j ≠ 0)) (Classical.propDecidable _)
    (fun h ↦ fun i ↦ h1OfContDiff ((contDiff_detSolProfile a h.2.1 i).of_le (by simp))
      (memLp_two_detSolProfile h.1 h.2.1 h.2.2 i) (memLp_two_deriv_detSolProfile h.1 h.2.1 h.2.2 i))
    (fun _ ↦ 0)

theorem detSolH1_def {N : ℕ} (μ a : Fin N → ℝ) : detSolH1 μ a =
    @dite (H1RN N) (StrictMono μ ∧ (∀ j, μ j < 0) ∧ (∀ j, a j ≠ 0)) (Classical.propDecidable _)
      (fun h ↦ fun i ↦ h1OfContDiff ((contDiff_detSolProfile a h.2.1 i).of_le (by simp))
        (memLp_two_detSolProfile h.1 h.2.1 h.2.2 i)
        (memLp_two_deriv_detSolProfile h.1 h.2.1 h.2.2 i))
      (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem h1Rep_detSolH1 {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (i : Fin N) :
    h1Rep (detSolH1 μ a i) = detSolProfile μ a i := by
  have h : StrictMono μ ∧ (∀ j, μ j < 0) ∧ (∀ j, a j ≠ 0) := ⟨hμ_mono, hμ_neg, ha⟩
  rw [detSolH1_def]; split_ifs; exact h1Rep_h1OfContDiff _ _ _

/-- Weak $H^1(\mathbb{R})^N$ NLS verification for `detSolH1 μ a`. -/
theorem isNLSSolution_detSolH1 {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) : IsNLSSolution μ (detSolH1 μ a) := by
  refine isNLSSolution_of_classical_h1Rep ?_
  have hrep : (fun j ↦ h1Rep (detSolH1 μ a j)) = detSolProfile μ a := by
    ext j x; rw [h1Rep_detSolH1 hμ_mono hμ_neg ha j]
  rw [hrep]; exact isClassicalNLSSolution_detSolProfile a hμ_neg

/-- Every component of `detSolH1 μ a` is nonzero in `H1R`. -/
theorem detSolH1_ne_zero {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (i : Fin N) : detSolH1 μ a i ≠ 0 := by
  intro h0; obtain ⟨x, hx⟩ := detSolProfile_ne_zero hμ_neg (ha i)
  have hrep := congrFun (congrArg h1Rep h0) x
  rw [h1Rep_detSolH1 hμ_mono hμ_neg ha i, h1Rep_zero] at hrep; exact hx hrep

/-- Vector nontriviality of `detSolH1 μ a` in `H1RN N` when `N ≠ 0`. -/
theorem detSolH1_vec_ne_zero {N : ℕ} [NeZero N] {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) : detSolH1 μ a ≠ 0 :=
  fun h ↦ detSolH1_ne_zero hμ_mono hμ_neg ha 0 (congrFun h 0)

/-! ### Section 6: Translation/sign symmetries and ground-state fixed sign -/

/-- Translation symmetry of the determinant family: shifting $x \mapsto x + t$ multiplies $a_j$ by
$e^{\eta_j t}$. -/
theorem detSolProfile_add_shift {N : ℕ} (μ a : Fin N → ℝ) (i : Fin N) (x t : ℝ) :
    detSolProfile μ a i (x + t) =
      detSolProfile μ (fun j ↦ a j * Real.exp (spectralRate μ j * t)) i x := by
  have hM : solitonMatrix μ a (x + t) =
      solitonMatrix μ (fun j ↦ a j * Real.exp (spectralRate μ j * t)) x := by
    ext j k; simp only [solitonMatrix_apply]
    rw [show (spectralRate μ j + spectralRate μ k) * (x + t) =
      (spectralRate μ j * t + spectralRate μ k * t) +
        (spectralRate μ j + spectralRate μ k) * x by ring, Real.exp_add, Real.exp_add]; ring
  simp only [detSolProfile_apply, detNumer_apply, detDenom_apply, hM]
  rw [show spectralRate μ i * (x + t) = spectralRate μ i * t + spectralRate μ i * x by ring,
    Real.exp_add]; ring_nf

/-- Sign-flip equivariance: flipping $a_j \mapsto \sigma_j a_j$ with $\sigma_j \in \{\pm 1\}$
multiplies the $i$-th component by $\sigma_i$. -/
theorem detSolProfile_mul_sign {N : ℕ} (μ a σ : Fin N → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (i : Fin N) (x : ℝ) :
    detSolProfile μ (fun j ↦ σ j * a j) i x = σ i * detSolProfile μ a i x := by
  let D := Matrix.diagonal σ
  have hsq : ∀ j : Fin N, σ j ^ 2 = 1 := fun j ↦ by rcases hσ j with h | h <;> simp [h]
  have hDD : D * D = 1 := by
    ext j k; rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hjk : j = k <;> simp [hjk, ← sq, hsq]
  have hDdet : D.det ^ 2 = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ ↦ hsq j
  have hM : solitonMatrix μ (fun j ↦ σ j * a j) x = D * solitonMatrix μ a x * D := by
    ext j k; rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [solitonMatrix_apply]; ring
  have hden : detDenom μ (fun j ↦ σ j * a j) x = detDenom μ a x := by
    rw [detDenom_apply, hM, detDenom_apply]
    calc (1 + D * solitonMatrix μ a x * D).det = (D * (1 + solitonMatrix μ a x) * D).det := by
          congr 1; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hDD]
      _ = D.det ^ 2 * (1 + solitonMatrix μ a x).det := by rw [Matrix.det_mul, Matrix.det_mul]; ring
      _ = (1 + solitonMatrix μ a x).det := by rw [hDdet, one_mul]
  have hnum : detNumer μ (fun j ↦ σ j * a j) i x = σ i * detNumer μ a i x := by
    have hcomm : solitonDiagB μ i * D = D * solitonDiagB μ i := by
      ext j k; rw [solitonDiagB_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      by_cases hjk : j = k <;> simp [hjk, mul_comm]
    have hdetB : (1 + solitonDiagB μ i * (D * solitonMatrix μ a x * D)).det =
        (1 + solitonDiagB μ i * solitonMatrix μ a x).det := by
      calc (1 + solitonDiagB μ i * (D * solitonMatrix μ a x * D)).det
          = (D * (1 + solitonDiagB μ i * solitonMatrix μ a x) * D).det := by
            congr 1; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hDD]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc D (solitonDiagB μ i) _, ← hcomm, Matrix.mul_assoc]
        _ = D.det ^ 2 * (1 + solitonDiagB μ i * solitonMatrix μ a x).det := by
            rw [Matrix.det_mul, Matrix.det_mul]; ring
        _ = (1 + solitonDiagB μ i * solitonMatrix μ a x).det := by rw [hDdet, one_mul]
    simp only [detNumer_apply, hM, hdetB]; ring
  simp only [detSolProfile_apply, hnum, hden, mul_div_assoc]

/-- Strict positivity of the ground-state profile `detSolProfile μ a 0` when `0 < a 0`. -/
theorem detSolProfile_zero_pos_of_pos {N : ℕ} [NeZero N] {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha0 : 0 < a 0) (x : ℝ) :
    0 < detSolProfile μ a 0 x := by
  let b : Fin N → ℝ := fun j ↦
    (spectralRate μ 0 - spectralRate μ j) / (spectralRate μ 0 + spectralRate μ j)
  have hb_nonneg : ∀ j : Fin N, 0 ≤ b j := fun j ↦ div_nonneg
    (sub_nonneg.mpr ((strictAnti_spectralRate hμ_mono hμ_neg).antitone (Fin.zero_le j)))
    (add_pos (spectralRate_pos hμ_neg 0) (spectralRate_pos hμ_neg j)).le
  let Dsqrt : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (b j)
  have hB_fac : solitonDiagB μ 0 = Dsqrt * Dsqrt := by
    rw [solitonDiagB_def, Matrix.diagonal_mul_diagonal]; ext j k
    simp only [Matrix.diagonal_apply]; split_ifs with hjk
    · subst hjk; exact (Real.mul_self_sqrt (hb_nonneg j)).symm
    · rfl
  have hdetB_ge : 1 ≤ (1 + solitonDiagB μ 0 * solitonMatrix μ a x).det := by
    rw [hB_fac, Matrix.mul_assoc, Matrix.det_one_add_mul_comm Dsqrt]
    have hdiag : Dsqrtᴴ = Dsqrt := by simp [Dsqrt, Matrix.diagonal_transpose]
    have hpsd : (Dsqrt * solitonMatrix μ a x * Dsqrt).PosSemidef := by
      nth_rw 1 [← hdiag]; exact (posSemidef_solitonMatrix hμ_neg x).conjTranspose_mul_mul_same Dsqrt
    exact one_le_det_one_add_of_posSemidef hpsd
  rw [detSolProfile_apply, detNumer_apply]
  exact div_pos (mul_pos (mul_pos ha0 (Real.exp_pos _)) (by linarith)) (detDenom_pos hμ_neg x)

/-- Fixed sign property `0 < a 0 * detSolProfile μ a 0 x` whenever `a 0 ≠ 0`. -/
theorem detSolProfile_zero_mul_a_pos {N : ℕ} [NeZero N] {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha0 : a 0 ≠ 0) (x : ℝ) :
    0 < a 0 * detSolProfile μ a 0 x := by
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · let σ : Fin N → ℝ := fun j ↦ if j = 0 then -1 else 1
    have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := fun j ↦ by by_cases hj : j = 0 <;> simp [σ, hj]
    have hpos : 0 < detSolProfile μ (fun j ↦ σ j * a j) 0 x :=
      detSolProfile_zero_pos_of_pos hμ_mono hμ_neg (by simp [σ]; linarith) x
    rw [detSolProfile_mul_sign μ a σ hσ 0 x] at hpos
    exact mul_pos_of_neg_of_neg ha_neg (by simpa [σ] using hpos)
  · exact mul_pos ha_pos (detSolProfile_zero_pos_of_pos hμ_mono hμ_neg ha_pos x)

/-! ### Section 7: Parameter derivatives $\partial_{a_k} U^a$, kernel, and independence -/

/-- Parameter derivative $\partial_{a_k} U_i^a(x)$ along the amplitude parameter $a_k$. -/
def detSolParamDeriv {N : ℕ} (μ a : Fin N → ℝ) (k i : Fin N) (x : ℝ) : ℝ :=
  deriv (fun t ↦ detSolProfile μ (Function.update a k t) i x) (a k)

theorem detSolParamDeriv_def {N : ℕ} (μ a : Fin N → ℝ) (k i : Fin N) (x : ℝ) :
    detSolParamDeriv μ a k i x =
      deriv (fun t ↦ detSolProfile μ (Function.update a k t) i x) (a k) := by rfl

@[simp, grind =] theorem detSolParamDeriv_apply {N : ℕ} (μ a : Fin N → ℝ)
    (k i : Fin N) (x : ℝ) :
    detSolParamDeriv μ a k i x =
      deriv (fun t ↦ detSolProfile μ (Function.update a k t) i x) (a k) := by rfl

private lemma hasDerivAt_solitonAuxVec_update {N : ℕ} (μ a : Fin N → ℝ)
    (ha : ∀ m, a m ≠ 0) (k j : Fin N) (x : ℝ) :
    HasDerivAt (fun t ↦ solitonAuxVec μ (Function.update a k t) x j)
      (if j = k then (a k)⁻¹ * solitonAuxVec μ a x k else 0) (a k) := by
  by_cases hjk : j = k
  · subst hjk
    rw [show (fun t ↦ solitonAuxVec μ (Function.update a j t) x j) =
      fun t ↦ t * (Real.exp (spectralRate μ j * x) / Real.sqrt (2 * spectralRate μ j)) by
      ext t; simp only [solitonAuxVec_apply, Function.update_self]; ring]
    refine ((hasDerivAt_id (a j)).mul_const _).congr_deriv ?_
    simp only [↓reduceIte, one_mul, solitonAuxVec_apply]
    have haj : a j ≠ 0 := ha j
    field_simp [haj]
  · rw [show (fun t ↦ solitonAuxVec μ (Function.update a k t) x j) =
      fun _ ↦ solitonAuxVec μ a x j by ext t; simp [solitonAuxVec_apply, hjk]]
    simpa [hjk] using hasDerivAt_const (a k) (solitonAuxVec μ a x j)

private lemma hasDerivAt_solitonMatrix_update {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ m, μ m < 0) (ha : ∀ m, a m ≠ 0) (k j m : Fin N) (x : ℝ) :
    HasDerivAt (fun t ↦ solitonMatrix μ (Function.update a k t) x j m)
      ((a k)⁻¹ * ((if j = k then solitonMatrix μ a x k m else 0) +
        (if m = k then solitonMatrix μ a x j k else 0))) (a k) := by
  rw [show (fun t ↦ solitonMatrix μ (Function.update a k t) x j m) =
    fun t ↦ solitonAuxVec μ (Function.update a k t) x j *
      solitonAuxVec μ (Function.update a k t) x m / (spectralRate μ j + spectralRate μ m) by
    ext t; exact solitonMatrix_apply_eq_auxVec hμ_neg x j m]
  have hne : spectralRate μ j + spectralRate μ m ≠ 0 :=
    (add_pos (spectralRate_pos hμ_neg j) (spectralRate_pos hμ_neg m)).ne'
  refine (((hasDerivAt_solitonAuxVec_update μ a ha k j x).mul
    (hasDerivAt_solitonAuxVec_update μ a ha k m x)).div_const
      (spectralRate μ j + spectralRate μ m)).congr_deriv ?_
  simp only [Function.update_eq_self]
  have hak : a k ≠ 0 := ha k
  by_cases hj : j = k <;> by_cases hm : m = k
  · subst hj hm; simp only [↓reduceIte, solitonMatrix_apply_eq_auxVec hμ_neg]
    field_simp [hak, hne]
  · subst hj; simp only [↓reduceIte, hm, add_zero, solitonMatrix_apply_eq_auxVec hμ_neg]
    field_simp [hak, hne]; ring
  · subst hm; simp only [↓reduceIte, hj, zero_add, solitonMatrix_apply_eq_auxVec hμ_neg]
    field_simp [hak, hne]; ring
  · simp only [hj, hm, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_div]

/-- Exact matrix-inverse formula for the parameter derivative $\partial_{a_k} U_i^a(x)$. -/
theorem detSolParamDeriv_eq {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ j, μ j < 0)
    (ha : ∀ j, a j ≠ 0) (k i : Fin N) (x : ℝ) :
    detSolParamDeriv μ a k i x = Real.sqrt (2 * spectralRate μ i) / a k * solitonQVec μ a x k *
      (2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
        (Pi.single k (1 : ℝ) : Fin N → ℝ) i) := by
  let v := solitonAuxVec μ a x; let M := solitonMatrix μ a x; let q := solitonQVec μ a x
  let ek : Fin N → ℝ := Pi.single k 1
  let qdot : Fin N → ℝ := fun m ↦ deriv (fun t ↦ solitonQVec μ (Function.update a k t) x m) (a k)
  have hprof_deriv : detSolParamDeriv μ a k i x = Real.sqrt (2 * spectralRate μ i) * qdot i := by
    rw [detSolParamDeriv_apply, show (fun t ↦ detSolProfile μ (Function.update a k t) i x) =
      fun t ↦ Real.sqrt (2 * spectralRate μ i) * solitonQVec μ (Function.update a k t) x i by
      ext t; exact detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i x]
    exact deriv_const_mul _ ((contDiff_solitonQVec_update a hμ_neg k i x).differentiable
      (by simp) (a k))
  have hsys : (1 + M) *ᵥ qdot = (q k / a k) • (2 • ek - (1 + M) *ᵥ ek) := by
    ext j
    have hid : (∑ m : Fin N, (fun t ↦ (1 + solitonMatrix μ (Function.update a k t) x) j m) *
        (fun t ↦ solitonQVec μ (Function.update a k t) x m)) =
        fun t ↦ solitonAuxVec μ (Function.update a k t) x j := by
      ext t; simpa only [Finset.sum_apply, Pi.mul_apply, Matrix.mulVec, dotProduct] using
        congrFun (one_add_solitonMatrix_mulVec_solitonQVec (a := Function.update a k t) hμ_neg x) j
    have hL := HasDerivAt.sum (u := Finset.univ) fun m _ ↦
      (((hasDerivAt_const (a k) ((1 : Matrix (Fin N) (Fin N) ℝ) j m)).add
        (hasDerivAt_solitonMatrix_update hμ_neg ha k j m x)).congr_deriv (zero_add _)).mul
        ((contDiff_solitonQVec_update a hμ_neg k m x).differentiable (by simp) (a k)).hasDerivAt
    have hR : HasDerivAt (∑ m : Fin N,
        (fun t ↦ (1 + solitonMatrix μ (Function.update a k t) x) j m) *
          (fun t ↦ solitonQVec μ (Function.update a k t) x m))
        (if j = k then (a k)⁻¹ * v k else 0) (a k) := by
      rw [hid]; exact hasDerivAt_solitonAuxVec_update μ a ha k j x
    have heq := hL.unique hR
    simp only [Pi.add_apply, Function.update_eq_self] at heq
    have hsum1 : ∑ m : Fin N, ((a k)⁻¹ * ((if j = k then M k m else 0) +
        (if m = k then M j k else 0))) * q m =
        (a k)⁻¹ * ((if j = k then (M *ᵥ q) k else 0) + M j k * q k) := by
      have ha1 : ∀ m, ((a k)⁻¹ * ((if j = k then M k m else 0) +
          (if m = k then M j k else 0))) * q m =
          (a k)⁻¹ * ((if j = k then M k m * q m else 0) +
            (if m = k then M j k * q m else 0)) := fun m ↦ by
        by_cases hj : j = k <;> by_cases hm : m = k <;> simp [hj, hm] <;> ring
      simp_rw [ha1, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1; congr 1
      · by_cases hj : j = k <;> simp [hj, Matrix.mulVec, dotProduct]
      · simp [Finset.sum_ite_eq']
    have hMq_k : (M *ᵥ q) k = v k - q k := by
      have h := congrFun (one_add_solitonMatrix_mulVec_solitonQVec (a := a) hμ_neg x) k
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at h; linarith
    have hMek : (M *ᵥ ek) j = M j k := by
      rw [Matrix.mulVec, dotProduct]; simp [ek, Pi.single_apply]
    rw [Finset.sum_add_distrib, hsum1, hMq_k] at heq
    have hsum_qdot :
        ∑ m : Fin N, ((1 : Matrix (Fin N) (Fin N) ℝ) j m + M j m) * qdot m =
          ((1 + M) *ᵥ qdot) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
    rw [hsum_qdot, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at heq
    rw [two_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
      Matrix.add_mulVec, Matrix.one_mulVec, hMek]
    have hek_j : ek j = if j = k then 1 else 0 := by simp [ek, Pi.single_apply, eq_comm]
    rw [hek_j, div_eq_inv_mul]
    by_cases hj : j = k <;> simp only [hj, ↓reduceIte] at heq ⊢ <;> linarith
  have hunit : IsUnit (1 + M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)
  have hqdot_eq : qdot = (q k / a k) • (2 • ((1 + M)⁻¹ *ᵥ ek) - ek) := by
    have hmul := congrArg ((1 + M)⁻¹ *ᵥ ·) hsys
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hmul
  rw [hprof_deriv, congrFun hqdot_eq i, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
    nsmul_eq_mul]; ring

/-- $C^\infty(\mathbb{R})$ smoothness of the parameter derivative profile
`detSolParamDeriv μ a k i` when $\mu_j < 0$ and $a_j \neq 0$. -/
theorem contDiff_detSolParamDeriv {N : ℕ} {μ a : Fin N → ℝ} (hμ_neg : ∀ j, μ j < 0)
    (ha : ∀ j, a j ≠ 0) (k i : Fin N) : ContDiff ℝ (⊤ : ℕ∞) (detSolParamDeriv μ a k i) := by
  have heq : detSolParamDeriv μ a k i = fun x ↦ Real.sqrt (2 * spectralRate μ i) / a k *
      solitonQVec μ a x k * (2 * ((1 + solitonMatrix μ a x)⁻¹ i k) -
        (Pi.single k (1 : ℝ) : Fin N → ℝ) i) := by
    ext x; rw [detSolParamDeriv_eq hμ_neg ha k i x]
    have hmv : ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i =
        (1 + solitonMatrix μ a x)⁻¹ i k := by
      rw [Matrix.mulVec, dotProduct]; simp [Pi.single_apply]
    rw [hmv]
  rw [heq]
  have hA : ∀ j m, ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (1 + solitonMatrix μ a x) j m := fun j m ↦ by
    simpa using (contDiff_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) j m)).add
      (contDiff_solitonMatrix μ a j m)
  have hinv := contDiff_matrix_inv hA
    (fun x ↦ by rw [← detDenom_apply (μ := μ) (a := a)]; exact (detDenom_pos hμ_neg x).ne') i k
  exact ((contDiff_const.mul (contDiff_solitonQVec a hμ_neg k)).mul
    ((contDiff_const.mul hinv).sub contDiff_const))

private lemma abs_inv_one_add_solitonMatrix_mulVec_single_le {N : ℕ} {μ : Fin N → ℝ}
    (a : Fin N → ℝ) (hμ_neg : ∀ j, μ j < 0) (k i : Fin N) (x : ℝ) :
    |((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i| ≤ 1 := by
  let p := (1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)
  have hp_sq : p i ^ 2 ≤ 1 := by
    have hterm : p i ^ 2 ≤ p ⬝ᵥ p := by
      rw [dotProduct]; exact (Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (p m))
        (Finset.mem_univ i)).trans_eq' (sq _).symm
    have hunit : (Pi.single k (1 : ℝ) : Fin N → ℝ) ⬝ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ) = 1 := by
      simp [dotProduct, Pi.single_apply]
    exact hterm.trans ((normSq_inv_one_add_solitonMatrix_mulVec_le a hμ_neg _ x).trans_eq hunit)
  rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hp_sq).trans_eq Real.sqrt_one

private lemma abs_detSolParamDeriv_exp_decay {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k i : Fin N) :
    ∃ C ≥ 0, ∃ c > 0, ∀ x : ℝ, |detSolParamDeriv μ a k i x| ≤ C * Real.exp (-c * |x|) := by
  obtain ⟨C₀, hC₀, c, hc, hbound⟩ := abs_detSolProfile_exp_decay hμ_mono hμ_neg ha k
  let K : ℝ := 3 * (Real.sqrt (2 * spectralRate μ i) /
    (Real.sqrt (2 * spectralRate μ k) * |a k|))
  refine ⟨K * C₀, mul_nonneg (by positivity) hC₀, c, hc, fun x ↦ ?_⟩
  have hq : detSolParamDeriv μ a k i x =
      (Real.sqrt (2 * spectralRate μ i) / (Real.sqrt (2 * spectralRate μ k) * a k)) *
        detSolProfile μ a k x *
        (2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
          (Pi.single k (1 : ℝ) : Fin N → ℝ) i) := by
    rw [detSolParamDeriv_eq hμ_neg ha k i x,
      detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg k x]
    have hne : Real.sqrt (2 * spectralRate μ k) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by linarith [spectralRate_pos hμ_neg k])
    field_simp [hne, ha k]
  have hbr : |2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
      (Pi.single k (1 : ℝ) : Fin N → ℝ) i| ≤ 3 := by
    have h1 := abs_inv_one_add_solitonMatrix_mulVec_single_le a hμ_neg k i x
    have h2 : |(Pi.single k (1 : ℝ) : Fin N → ℝ) i| ≤ 1 := by
      by_cases hik : i = k <;> simp [hik]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
  rw [hq, abs_mul, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (2 * spectralRate μ i) / (Real.sqrt (2 * spectralRate μ k) * |a k|) *
        |detSolProfile μ a k x| *
        |2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
          (Pi.single k (1 : ℝ) : Fin N → ℝ) i|
      ≤ (Real.sqrt (2 * spectralRate μ i) / (Real.sqrt (2 * spectralRate μ k) * |a k|)) *
          (C₀ * Real.exp (-c * |x|)) * 3 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hbound x) (by positivity)) hbr
          (abs_nonneg _) (by positivity)
    _ = K * C₀ * Real.exp (-c * |x|) := by dsimp [K]; ring

/-- $L^2(\mathbb{R})$ integrability of every parameter-derivative component. -/
theorem memLp_two_detSolParamDeriv {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k i : Fin N) :
    MemLp (detSolParamDeriv μ a k i) 2 volume :=
  memLp_two_of_exp_decay (contDiff_detSolParamDeriv hμ_neg ha k i).continuous
    (abs_detSolParamDeriv_exp_decay hμ_mono hμ_neg ha k i)

private lemma hasDerivAt_inv_one_add_mulVec_single {N : ℕ} {μ : Fin N → ℝ} (a : Fin N → ℝ)
    (hμ_neg : ∀ j, μ j < 0) (k i : Fin N) (x : ℝ) :
    HasDerivAt (fun y ↦ ((1 + solitonMatrix μ a y)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i)
      (-solitonQVec μ a x k * solitonQVec μ a x i) x := by
  let p : ℝ → Fin N → ℝ := fun y ↦ (1 + solitonMatrix μ a y)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)
  have hp_cinf : ∀ m, ContDiff ℝ (⊤ : ℕ∞) fun y ↦ p y m := fun m ↦ by
    have hA : ∀ j r, ContDiff ℝ (⊤ : ℕ∞) fun y ↦ (1 + solitonMatrix μ a y) j r := fun j r ↦ by
      simpa using (contDiff_const (c := (1 : Matrix (Fin N) (Fin N) ℝ) j r)).add
        (contDiff_solitonMatrix μ a j r)
    rw [show (fun y ↦ p y m) = fun y ↦ (1 + solitonMatrix μ a y)⁻¹ m k by
      ext y; simp [p]]
    exact contDiff_matrix_inv hA
      (fun y ↦ by rw [← detDenom_apply (μ := μ) (a := a)]; exact (detDenom_pos hμ_neg y).ne') m k
  let p' : Fin N → ℝ := fun m ↦ deriv (fun y ↦ p y m) x
  have hp'_sys : (1 + solitonMatrix μ a x) *ᵥ p' =
      (-solitonQVec μ a x k) • solitonAuxVec μ a x := by
    ext j
    have hid : (∑ m : Fin N, (fun y ↦ (1 + solitonMatrix μ a y) j m) * (fun y ↦ p y m)) =
        fun _ ↦ (Pi.single k (1 : ℝ) : Fin N → ℝ) j := by
      ext y
      have h := congrFun (by
        have hunit : IsUnit (1 + solitonMatrix μ a y).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg y)
        dsimp only [p]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] :
        (1 + solitonMatrix μ a y) *ᵥ p y = (Pi.single k (1 : ℝ) : Fin N → ℝ)) j
      simpa only [Finset.sum_apply, Pi.mul_apply, Matrix.mulVec, dotProduct] using h
    have hL := HasDerivAt.sum (u := Finset.univ) fun m _ ↦
      (hasDerivAt_one_add_solitonMatrix a hμ_neg j m x).mul
        ((hp_cinf m).differentiable (by simp) x).hasDerivAt
    have hR : HasDerivAt (∑ m : Fin N, (fun y ↦ (1 + solitonMatrix μ a y) j m) * (fun y ↦ p y m))
        0 x := by rw [hid]; exact hasDerivAt_const x _
    have heq := hL.unique hR
    have hvp : solitonAuxVec μ a x ⬝ᵥ p x = solitonQVec μ a x k := by
      have hsym : (1 + solitonMatrix μ a x)ᵀ = 1 + solitonMatrix μ a x := by simp
      have hunit : IsUnit (1 + solitonMatrix μ a x).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)
      have hAp : (1 + solitonMatrix μ a x) *ᵥ p x = Pi.single k (1 : ℝ) := by
        dsimp only [p]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      calc solitonAuxVec μ a x ⬝ᵥ p x
          = p x ⬝ᵥ ((1 + solitonMatrix μ a x) *ᵥ solitonQVec μ a x) := by
            rw [one_add_solitonMatrix_mulVec_solitonQVec hμ_neg x, dotProduct_comm]
        _ = ((1 + solitonMatrix μ a x)ᵀ *ᵥ p x) ⬝ᵥ solitonQVec μ a x := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = solitonQVec μ a x ⬝ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ) := by
            rw [hsym, hAp, dotProduct_comm]
        _ = solitonQVec μ a x k := by simp [dotProduct, Pi.single_apply]
    have hsum_v : ∑ m : Fin N, solitonAuxVec μ a x j * solitonAuxVec μ a x m * p x m =
        solitonQVec μ a x k * solitonAuxVec μ a x j := by
      rw [← hvp, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [Finset.sum_add_distrib, hsum_v] at heq
    rw [Pi.smul_apply, smul_eq_mul]; change ∑ m : Fin N, (1 + solitonMatrix μ a x) j m * p' m = _
    linarith
  have hp'_eq : p' = (-solitonQVec μ a x k) • solitonQVec μ a x := by
    have hmul := congrArg ((1 + solitonMatrix μ a x)⁻¹ *ᵥ ·) hp'_sys
    have hunit : IsUnit (1 + solitonMatrix μ a x).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_smul, ← solitonQVec_def] at hmul
  have hi_eq : p' i = -solitonQVec μ a x k * solitonQVec μ a x i := by
    rw [congrFun hp'_eq i, Pi.smul_apply, smul_eq_mul]
  simpa only [← hi_eq] using ((hp_cinf i).differentiable (by simp) x).hasDerivAt

private lemma abs_deriv_detSolParamDeriv_exp_decay {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k i : Fin N) :
    ∃ C ≥ 0, ∃ c > 0, ∀ x : ℝ, |deriv (detSolParamDeriv μ a k i) x| ≤ C * Real.exp (-c * |x|) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hbd1⟩ := abs_deriv_detSolProfile_exp_decay hμ_mono hμ_neg ha k
  obtain ⟨C₂, hC₂, c₂, hc₂, hbd2⟩ := abs_detSolProfile_exp_decay hμ_mono hμ_neg ha k
  obtain ⟨C₃, hC₃, c₃, hc₃, hbd3⟩ := abs_detSolProfile_exp_decay hμ_mono hμ_neg ha i
  let r_k : ℝ := Real.sqrt (2 * spectralRate μ k)
  let r_i : ℝ := Real.sqrt (2 * spectralRate μ i)
  have hrk : 0 < r_k := Real.sqrt_pos.mpr (by linarith [spectralRate_pos hμ_neg k])
  have hri : 0 < r_i := Real.sqrt_pos.mpr (by linarith [spectralRate_pos hμ_neg i])
  have hderiv : ∀ x : ℝ, deriv (detSolParamDeriv μ a k i) x =
      (r_i / (r_k * a k)) * (deriv (detSolProfile μ a k) x *
        (2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
          (Pi.single k (1 : ℝ) : Fin N → ℝ) i)) -
      (2 * r_i / (r_k ^ 2 * r_i * a k)) * detSolProfile μ a k x *
        (detSolProfile μ a k x * detSolProfile μ a i x) := fun x ↦ by
    let p : ℝ → ℝ := fun y ↦
      ((1 + solitonMatrix μ a y)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i
    have hq_k : HasDerivAt (fun y ↦ solitonQVec μ a y k)
        (deriv (detSolProfile μ a k) x / r_k) x := by
      have heq : detSolProfile μ a k = fun y ↦ r_k * solitonQVec μ a y k := by
        ext y; exact detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg k y
      have hd := ((contDiff_solitonQVec a hμ_neg k).differentiable (by simp) x).hasDerivAt
      rw [heq, deriv_const_mul _ ((contDiff_solitonQVec a hμ_neg k).differentiable (by simp) x),
        mul_div_cancel_left₀ _ hrk.ne']; exact hd
    have hbr : HasDerivAt (fun y ↦ 2 * p y - (Pi.single k (1 : ℝ) : Fin N → ℝ) i)
        (2 * (-solitonQVec μ a x k * solitonQVec μ a x i)) x :=
      ((hasDerivAt_inv_one_add_mulVec_single a hμ_neg k i x).const_mul 2).sub_const _
    have hprod := (hq_k.const_mul (r_i / a k)).mul hbr
    have heq_f : detSolParamDeriv μ a k i =
        (fun y ↦ r_i / a k * solitonQVec μ a y k) *
          (fun y ↦ 2 * p y - (Pi.single k (1 : ℝ) : Fin N → ℝ) i) := by
      ext y; exact detSolParamDeriv_eq hμ_neg ha k i y
    rw [heq_f, hprod.deriv, detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg k x,
      detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i x]
    change _ = _; field_simp [hrk.ne', hri.ne', ha k]; ring
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  let K₁ : ℝ := 3 * (r_i / (r_k * |a k|)) * C₁
  let K₂ : ℝ := (2 * r_i / (r_k ^ 2 * r_i * |a k|)) * C₂ * C₃ * C₂
  refine ⟨K₁ + K₂, add_nonneg (by positivity) (by positivity), c, hc, fun x ↦ ?_⟩
  have hexp1 : Real.exp (-c₁ * |x|) ≤ Real.exp (-c * |x|) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂, abs_nonneg x])
  have hexp2 : Real.exp (-c₂ * |x|) ≤ Real.exp (-c * |x|) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂, abs_nonneg x])
  have hbd2' : |detSolProfile μ a k x| ≤ C₂ :=
    (hbd2 x).trans
      (mul_le_of_le_one_right hC₂ (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))
  have hbd3' : |detSolProfile μ a i x| ≤ C₃ :=
    (hbd3 x).trans
      (mul_le_of_le_one_right hC₃ (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))
  have hbr_le : |2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
      (Pi.single k (1 : ℝ) : Fin N → ℝ) i| ≤ 3 := by
    have h1 := abs_inv_one_add_solitonMatrix_mulVec_single_le a hμ_neg k i x
    have h2 : |(Pi.single k (1 : ℝ) : Fin N → ℝ) i| ≤ 1 := by
      by_cases hik : i = k <;> simp [hik]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
  rw [hderiv x]
  refine (abs_sub _ _).trans ?_
  have ht1 : |(r_i / (r_k * a k)) * (deriv (detSolProfile μ a k) x *
      (2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
        (Pi.single k (1 : ℝ) : Fin N → ℝ) i))| ≤ K₁ * Real.exp (-c * |x|) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hri, abs_mul, abs_of_pos hrk]
    calc r_i / (r_k * |a k|) * (|deriv (detSolProfile μ a k) x| *
          |2 * ((1 + solitonMatrix μ a x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)) i -
            (Pi.single k (1 : ℝ) : Fin N → ℝ) i|)
        ≤ r_i / (r_k * |a k|) * ((C₁ * Real.exp (-c * |x|)) * 3) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ((hbd1 x).trans
            (mul_le_mul_of_nonneg_left hexp1 hC₁)) hbr_le (abs_nonneg _) (by positivity))
            (by positivity)
      _ = K₁ * Real.exp (-c * |x|) := by dsimp [K₁]; ring
  have ht2 : |(2 * r_i / (r_k ^ 2 * r_i * a k)) * detSolProfile μ a k x *
      (detSolProfile μ a k x * detSolProfile μ a i x)| ≤ K₂ * Real.exp (-c * |x|) := by
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_of_pos hri, abs_of_pos hrk]
    calc 2 * r_i / (r_k ^ 2 * r_i * |a k|) * |detSolProfile μ a k x| *
          (|detSolProfile μ a k x| * |detSolProfile μ a i x|)
        ≤ (2 * r_i / (r_k ^ 2 * r_i * |a k|)) * (C₂ * Real.exp (-c * |x|)) * (C₂ * C₃) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ((hbd2 x).trans
            (mul_le_mul_of_nonneg_left hexp2 hC₂)) (by positivity))
            (mul_le_mul hbd2' hbd3' (abs_nonneg _) hC₂) (by positivity) (by positivity)
      _ = K₂ * Real.exp (-c * |x|) := by dsimp [K₂]; ring
  calc _ ≤ K₁ * Real.exp (-c * |x|) + K₂ * Real.exp (-c * |x|) := add_le_add ht1 ht2
    _ = (K₁ + K₂) * Real.exp (-c * |x|) := by ring

/-- $L^2(\mathbb{R})$ integrability of `deriv (detSolParamDeriv μ a k i)`. -/
theorem memLp_two_deriv_detSolParamDeriv {N : ℕ} {μ a : Fin N → ℝ} (hμ_mono : StrictMono μ)
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k i : Fin N) :
    MemLp (deriv (detSolParamDeriv μ a k i)) 2 volume :=
  memLp_two_of_exp_decay ((show ContDiff ℝ 1 (detSolParamDeriv μ a k i) from
    (contDiff_detSolParamDeriv hμ_neg ha k i).of_le (by simp)).continuous_deriv le_rfl)
    (abs_deriv_detSolParamDeriv_exp_decay hμ_mono hμ_neg ha k i)

/-- Parameter-derivative direction lifted into `H1RN N = Fin N → H1R`. -/
@[expose] def detSolParamDerivH1 {N : ℕ} (μ a : Fin N → ℝ) (k : Fin N) : H1RN N :=
  @dite (H1RN N) (StrictMono μ ∧ (∀ j, μ j < 0) ∧ (∀ j, a j ≠ 0)) (Classical.propDecidable _)
    (fun h ↦ fun i ↦ h1OfContDiff ((contDiff_detSolParamDeriv h.2.1 h.2.2 k i).of_le (by simp))
      (memLp_two_detSolParamDeriv h.1 h.2.1 h.2.2 k i)
      (memLp_two_deriv_detSolParamDeriv h.1 h.2.1 h.2.2 k i))
    (fun _ ↦ 0)

theorem detSolParamDerivH1_def {N : ℕ} (μ a : Fin N → ℝ) (k : Fin N) : detSolParamDerivH1 μ a k =
    @dite (H1RN N) (StrictMono μ ∧ (∀ j, μ j < 0) ∧ (∀ j, a j ≠ 0)) (Classical.propDecidable _)
      (fun h ↦ fun i ↦ h1OfContDiff ((contDiff_detSolParamDeriv h.2.1 h.2.2 k i).of_le (by simp))
        (memLp_two_detSolParamDeriv h.1 h.2.1 h.2.2 k i)
        (memLp_two_deriv_detSolParamDeriv h.1 h.2.1 h.2.2 k i))
      (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem h1Rep_detSolParamDerivH1 {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k i : Fin N) :
    h1Rep (detSolParamDerivH1 μ a k i) = detSolParamDeriv μ a k i := by
  have h : StrictMono μ ∧ (∀ j, μ j < 0) ∧ (∀ j, a j ≠ 0) := ⟨hμ_mono, hμ_neg, ha⟩
  rw [detSolParamDerivH1_def]; split_ifs; exact h1Rep_h1OfContDiff _ _ _

private lemma deriv_update_comm_deriv_x {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (t₀ x : ℝ) :
    HasDerivAt (fun t ↦ iteratedDeriv 2 (fun y ↦ F (t, y)) x)
      (iteratedDeriv 2 (fun y ↦ deriv (fun t ↦ F (t, y)) t₀) x) t₀ := by
  let D₁ : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun G p ↦ fderiv ℝ G p ((1 : ℝ), (0 : ℝ))
  let D₂ : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun G p ↦ fderiv ℝ G p ((0 : ℝ), (1 : ℝ))
  have hD₁_eq : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → ∀ s y,
      deriv (fun t ↦ G (t, y)) s = D₁ G (s, y) := fun {G} hG s y ↦ by
    have hd : HasDerivAt (fun t ↦ G (t, y)) (D₁ G (s, y)) s :=
      ((hG.differentiable (by simp) (s, y)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y)))
    exact hd.deriv
  have hD₂_eq : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → ∀ s y,
      deriv (fun y' ↦ G (s, y')) y = D₂ G (s, y) := fun {G} hG s y ↦ by
    have hd : HasDerivAt (fun y' ↦ G (s, y')) (D₂ G (s, y)) y :=
      ((hG.differentiable (by simp) (s, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y s).prodMk (hasDerivAt_id y)))
    exact hd.deriv
  have hD₁_cd : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ (⊤ : ℕ∞) (D₁ G) :=
    fun hG ↦ (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hD₂_cd : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → ContDiff ℝ (⊤ : ℕ∞) (D₂ G) :=
    fun hG ↦ (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hsym : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → ∀ p, D₁ (D₂ G) p = D₂ (D₁ G) p :=
    fun {G} hG p ↦ by
      have hfd : ∀ v w : ℝ × ℝ,
          fderiv ℝ (fun q ↦ fderiv ℝ G q v) p w = fderiv ℝ (fderiv ℝ G) p w v := fun v w ↦ by
        have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
          ((hG.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero p).hasFDerivAt
        have hcomp' : fderiv ℝ (fun q ↦ fderiv ℝ G q v) p =
            (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) p) := hcomp.fderiv
        rw [hcomp']; rfl
      have hs := (hG.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
      dsimp only [D₁, D₂]; rw [hfd, hfd]; exact hs _ _
  have hF2 : ContDiff ℝ (⊤ : ℕ∞) (D₂ F) := hD₂_cd hF
  have hF22 : ContDiff ℝ (⊤ : ℕ∞) (D₂ (D₂ F)) := hD₂_cd hF2
  have hL_eq : (fun t ↦ iteratedDeriv 2 (fun y ↦ F (t, y)) x) = fun t ↦ D₂ (D₂ F) (t, x) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : (deriv fun s ↦ F (t, s)) = fun y ↦ D₂ F (t, y) := by
      ext y; exact hD₂_eq hF t y
    rw [h1, hD₂_eq hF2 t x]
  have hR_eq : iteratedDeriv 2 (fun y ↦ deriv (fun t ↦ F (t, y)) t₀) x =
      D₁ (D₂ (D₂ F)) (t₀, x) := by
    have h0 : (fun y ↦ deriv (fun t ↦ F (t, y)) t₀) = fun y ↦ D₁ F (t₀, y) := by
      ext y; exact hD₁_eq hF t₀ y
    have h1 : (deriv fun s ↦ D₁ F (t₀, s)) = fun y ↦ D₂ (D₁ F) (t₀, y) := by
      ext y; exact hD₂_eq (hD₁_cd hF) t₀ y
    have h2 : (fun y ↦ D₂ (D₁ F) (t₀, y)) = fun y ↦ D₁ (D₂ F) (t₀, y) := by
      ext y; exact (hsym hF (t₀, y)).symm
    rw [iteratedDeriv_succ, iteratedDeriv_one, h0, h1, h2, hD₂_eq (hD₁_cd hF2) t₀ x, hsym hF2]
  rw [hL_eq, hR_eq]
  exact (hF22.differentiable (by simp) (t₀, x)).hasFDerivAt.comp_hasDerivAt t₀
    ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x))

/-- Kernel membership `IsLinearizedKernel μ (detSolH1 μ a) (detSolParamDerivH1 μ a k)`. -/
theorem isLinearizedKernel_detSolParamDerivH1 {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k : Fin N) :
    IsLinearizedKernel μ (detSolH1 μ a) (detSolParamDerivH1 μ a k) := by
  rw [isLinearizedKernel_iff_linearizedOp_eq_zero]
  have hrepU : (fun j ↦ h1Rep (detSolH1 μ a j)) = detSolProfile μ a := by
    ext j x; rw [h1Rep_detSolH1 hμ_mono hμ_neg ha j]
  have hrepP : (fun j ↦ h1Rep (detSolParamDerivH1 μ a k j)) = detSolParamDeriv μ a k := by
    ext j x; rw [h1Rep_detSolParamDerivH1 hμ_mono hμ_neg ha k j]
  rw [hrepU]
  refine ⟨fun i ↦ ?_, fun i x ↦ ?_⟩
  · rw [h1Rep_detSolParamDerivH1 hμ_mono hμ_neg ha k i]
    exact (contDiff_detSolParamDeriv hμ_neg ha k i).of_le (m := 2) (by simp)
  · rw [hrepP]
    let F : Fin N → ℝ × ℝ → ℝ := fun j p ↦ detSolProfile μ (Function.update a k p.1) j p.2
    have hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j) := fun j ↦ contDiff_detSolProfile_update a hμ_neg k j
    have hFj : ∀ j, HasDerivAt (fun t ↦ F j (t, x)) (detSolParamDeriv μ a k j x) (a k) := fun j ↦ by
      have hdiff : DifferentiableAt ℝ (fun t ↦ F j (t, x)) (a k) :=
        ((hF j).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) (a k)
      simpa only [detSolParamDeriv_apply] using hdiff.hasDerivAt
    have hF2 := deriv_update_comm_deriv_x (hF i) (a k) x
    have hS : HasDerivAt (fun t ↦ ∑ j : Fin N, (F j (t, x)) ^ 2)
        (2 * ∑ j : Fin N, detSolProfile μ a j x * detSolParamDeriv μ a k j x) (a k) := by
      have hs := HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hFj j).pow 2
      have heq_s : (∑ j : Fin N, (fun t ↦ F j (t, x)) ^ 2) =
          fun t ↦ ∑ j : Fin N, (F j (t, x)) ^ 2 := by
        ext t; simp only [Finset.sum_apply, Pi.pow_apply]
      rw [heq_s] at hs
      refine hs.congr_deriv ?_; simp only [F, Function.update_eq_self, Nat.cast_ofNat,
        Nat.reduceSub, pow_one]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hid : (fun t ↦ -iteratedDeriv 2 (fun y ↦ F i (t, y)) x -
        2 * (∑ j : Fin N, (F j (t, x)) ^ 2) * F i (t, x)) =
        fun t ↦ μ i * F i (t, x) := by
      ext t
      have hsol := (isClassicalNLSSolution_iff.mp
        (isClassicalNLSSolution_detSolProfile (Function.update a k t) hμ_neg)).2 i x
      simpa only [nlsDensity_apply] using hsol
    have hL : HasDerivAt (fun t ↦ -iteratedDeriv 2 (fun y ↦ F i (t, y)) x -
        2 * (∑ j : Fin N, (F j (t, x)) ^ 2) * F i (t, x))
        (-iteratedDeriv 2 (fun y ↦ deriv (fun t ↦ F i (t, y)) (a k)) x -
          (2 * (2 * ∑ j : Fin N, detSolProfile μ a j x * detSolParamDeriv μ a k j x) *
            F i (a k, x) +
            (2 * ∑ j : Fin N, F j (a k, x) ^ 2) * detSolParamDeriv μ a k i x)) (a k) :=
      (hF2.neg).sub ((hS.const_mul 2).mul (hFj i))
    have hR : HasDerivAt (fun t ↦ μ i * F i (t, x)) (μ i * detSolParamDeriv μ a k i x) (a k) :=
      (hFj i).const_mul (μ i)
    rw [hid] at hL
    have heq := hL.unique hR
    simp only [F, Function.update_eq_self] at heq
    have hder_eq : (fun y ↦ deriv (fun t ↦ detSolProfile μ (Function.update a k t) i y) (a k)) =
        detSolParamDeriv μ a k i := rfl
    rw [hder_eq] at heq
    rw [linearizedOp_apply, nlsDensity_apply]; linarith

/-- Membership of `detSolParamDerivH1 μ a k` in `h1KernelSubmodule μ (detSolH1 μ a)`. -/
theorem detSolParamDerivH1_mem_h1KernelSubmodule {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k : Fin N) :
    detSolParamDerivH1 μ a k ∈ h1KernelSubmodule μ (detSolH1 μ a) :=
  mem_h1KernelSubmodule_iff.mpr (isLinearizedKernel_detSolParamDerivH1 hμ_mono hμ_neg ha k)

/-- Left-tail asymptotic
$\partial_{a_k} U_i^a(x) = \delta_{ik} e^{\eta_i x} + o(e^{\eta_i x})$ as $x \to -\infty$. -/
theorem detSolParamDeriv_left_asymptotic {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) (k i : Fin N) :
    (fun x ↦ detSolParamDeriv μ a k i x -
      (if i = k then (1 : ℝ) else 0) * Real.exp (spectralRate μ i * x)) =o[atBot]
      (fun x ↦ Real.exp (spectralRate μ i * x)) := by
  let η := spectralRate μ; let v := solitonAuxVec μ a; let M := solitonMatrix μ a
  let q := solitonQVec μ a
  let p : ℝ → Fin N → ℝ := fun x ↦ (1 + M x)⁻¹ *ᵥ (Pi.single k (1 : ℝ) : Fin N → ℝ)
  have hv0 : ∀ j : Fin N, Tendsto (fun x : ℝ ↦ v x j) atBot (𝓝 0) := fun j ↦ by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (η j * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (spectralRate_pos hμ_neg j))
    simpa only [v, solitonAuxVec_apply, mul_zero] using hexp.const_mul (a j / Real.sqrt (2 * η j))
  have hq0 : ∀ j : Fin N, Tendsto (fun x : ℝ ↦ q x j) atBot (𝓝 0) := fun j ↦ by
    have hnorm0 : Tendsto (fun x : ℝ ↦ v x ⬝ᵥ v x) atBot (𝓝 0) := by
      simpa only [dotProduct, Finset.sum_const_zero, mul_zero] using
        tendsto_finsetSum Finset.univ fun m _ ↦ (hv0 m).mul (hv0 m)
    have hsq0 : Tendsto (fun x : ℝ ↦ Real.sqrt (v x ⬝ᵥ v x)) atBot (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp hnorm0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hsq0)
    have hterm : (q x j) ^ 2 ≤ q x ⬝ᵥ q x := by
      rw [dotProduct]; exact (Finset.single_le_sum (fun m _ ↦ mul_self_nonneg (q x m))
        (Finset.mem_univ j)).trans_eq' (sq _).symm
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (hterm.trans ?_)
    rw [show q x = (1 + solitonMatrix μ a x)⁻¹ *ᵥ v x from solitonQVec_def μ a x]
    exact normSq_inv_one_add_solitonMatrix_mulVec_le a hμ_neg (v x) x
  have hp_sub : ∀ x : ℝ, ∀ m : Fin N,
      p x m - (Pi.single k (1 : ℝ) : Fin N → ℝ) m =
        -v x m * ∑ r : Fin N, v x r / (η m + η r) * p x r := fun x m ↦ by
    have hsys := congrFun (by
      have hunit : IsUnit (1 + M x).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_solitonMatrix hμ_neg x)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] :
      (1 + M x) *ᵥ p x = (Pi.single k (1 : ℝ) : Fin N → ℝ)) m
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply] at hsys
    have hMx : (M x *ᵥ p x) m = v x m * ∑ r : Fin N, v x r / (η m + η r) * p x r := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      change M x m r * p x r = _
      rw [show M x m r = v x m * v x r / (η m + η r) from
        solitonMatrix_apply_eq_auxVec hμ_neg x m r]; ring
    linarith
  have hp_bound : ∀ x : ℝ, ∀ r : Fin N, |p x r| ≤ 1 := fun x r ↦
    abs_inv_one_add_solitonMatrix_mulVec_single_le a hμ_neg k r x
  have hsum_tend : ∀ m : Fin N,
      Tendsto (fun x : ℝ ↦ ∑ r : Fin N, v x r / (η m + η r) * p x r) atBot (𝓝 0) := fun m ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun x ↦ ?_) (by simpa only [Finset.sum_const_zero, norm_zero, zero_div] using
        tendsto_finsetSum Finset.univ fun r _ ↦ (hv0 r).norm.div_const |η m + η r|))
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul, abs_div]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (abs_nonneg _)) (hp_bound x r)
  by_cases hik : i = k
  · subst hik
    have h1 : (fun x ↦ (detSolProfile μ a i x - a i * Real.exp (η i * x)) / a i *
        (2 * p x i - 1)) =o[atBot] (fun x ↦ Real.exp (η i * x)) := by
      have hdiv := ((detSolProfile_left_asymptotic (a := a) hμ_neg i).const_mul_left (a i)⁻¹)
      have hbd : (fun x ↦ 2 * p x i - 1) =O[atBot] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_iff.mpr ⟨3, Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
          have := hp_bound x i
          exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two, abs_one]; linarith)⟩
      exact (hdiv.mul_isBigO hbd).congr'
        (Eventually.of_forall fun x ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ mul_one _)
    have hp_tend : Tendsto (fun x ↦ 2 * (p x i - 1)) atBot (𝓝 0) := by
      have hsub0 : Tendsto (fun x ↦ p x i - 1) atBot (𝓝 0) := by
        have heq : (fun x ↦ p x i - 1) =
            fun x ↦ -v x i * ∑ r : Fin N, v x r / (η i + η r) * p x r := by
          ext x; simpa [Pi.single_apply] using hp_sub x i
        rw [heq]; simpa using (hv0 i).neg.mul (hsum_tend i)
      simpa using hsub0.const_mul 2
    have h2 : (fun x ↦ Real.exp (η i * x) * (2 * (p x i - 1))) =o[atBot]
        (fun x ↦ Real.exp (η i * x)) := by
      simpa only [mul_one] using
        (isBigO_refl (fun x : ℝ ↦ Real.exp (η i * x)) atBot).mul_isLittleO
          ((isLittleO_one_iff ℝ).mpr hp_tend)
    refine (h1.add h2).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    change (detSolProfile μ a i x - a i * Real.exp (η i * x)) / a i * (2 * p x i - 1) +
        Real.exp (η i * x) * (2 * (p x i - 1)) =
      detSolParamDeriv μ a i i x - (if i = i then (1 : ℝ) else 0) * Real.exp (η i * x)
    rw [detSolParamDeriv_eq hμ_neg ha i i x,
      detSolProfile_eq_sqrt_mul_solitonQVec hμ_neg i x]
    change (Real.sqrt (2 * η i) * q x i - a i * Real.exp (η i * x)) / a i * (2 * p x i - 1) +
        Real.exp (η i * x) * (2 * (p x i - 1)) =
      Real.sqrt (2 * η i) / a i * q x i * (2 * p x i - (Pi.single i (1 : ℝ) : Fin N → ℝ) i) -
        (if i = i then (1 : ℝ) else 0) * Real.exp (η i * x)
    rw [Pi.single_eq_same]; simp only [↓reduceIte, one_mul]
    have hai : a i ≠ 0 := ha i
    field_simp [hai]; ring
  · have hsqrt_ne : Real.sqrt (2 * η i) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by linarith [spectralRate_pos hμ_neg i])
    have hdiff : ∀ x : ℝ, detSolParamDeriv μ a k i x - 0 * Real.exp (η i * x) =
        Real.exp (η i * x) * ((-2 * a i / a k) * q x k *
          ∑ r : Fin N, v x r / (η i + η r) * p x r) := fun x ↦ by
      rw [zero_mul, sub_zero, detSolParamDeriv_eq hμ_neg ha k i x]
      have hek : (Pi.single k (1 : ℝ) : Fin N → ℝ) i = 0 := by simp [hik]
      have hpi : p x i = -v x i * ∑ r : Fin N, v x r / (η i + η r) * p x r := by
        have := hp_sub x i; rwa [hek, sub_zero] at this
      have hv_eq : Real.sqrt (2 * η i) * v x i = a i * Real.exp (η i * x) := by
        simp only [v, solitonAuxVec_apply]; rw [← mul_assoc, mul_div_cancel₀ _ hsqrt_ne]
      rw [hek, sub_zero]
      change Real.sqrt (2 * η i) / a k * q x k * (2 * p x i) = _
      rw [hpi]
      calc Real.sqrt (2 * η i) / a k * q x k *
            (2 * (-v x i * ∑ r : Fin N, v x r / (η i + η r) * p x r))
          = (-2 * (Real.sqrt (2 * η i) * v x i) / a k) * q x k *
              ∑ r : Fin N, v x r / (η i + η r) * p x r := by ring
        _ = Real.exp (η i * x) * ((-2 * a i / a k) * q x k *
              ∑ r : Fin N, v x r / (η i + η r) * p x r) := by rw [hv_eq]; ring
    have htail : Tendsto (fun x ↦ (-2 * a i / a k) * q x k *
        ∑ r : Fin N, v x r / (η i + η r) * p x r) atBot (𝓝 0) := by
      simpa using (((hq0 k).const_mul (-2 * a i / a k)).mul (hsum_tend i))
    simp only [hik, ↓reduceIte]
    exact ((isBigO_refl (fun x : ℝ ↦ Real.exp (η i * x)) atBot).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr htail)).congr'
      (Eventually.of_forall fun x ↦ (hdiff x).symm) (Eventually.of_forall fun _ ↦ mul_one _)

/-- Linear independence of the $N$ parameter derivatives
$\{\partial_{a_1} U^a, \dots, \partial_{a_N} U^a\}$ in $H^1(\mathbb{R})^N$. -/
theorem linearIndependent_detSolParamDerivH1 {N : ℕ} {μ a : Fin N → ℝ}
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ j, μ j < 0) (ha : ∀ j, a j ≠ 0) :
    LinearIndependent ℝ (detSolParamDerivH1 μ a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∀ x : ℝ, ∑ k : Fin N, c k * detSolParamDeriv μ a k i x = 0 := fun x ↦ by
    have hrep := congrFun (congrArg h1Rep (congrFun hc i)) x
    have hadd : ∀ s : Finset (Fin N),
        h1Rep (∑ k ∈ s, c k • detSolParamDerivH1 μ a k i) x =
          ∑ k ∈ s, c k * detSolParamDeriv μ a k i x := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        rw [Finset.sum_insert hks, h1Rep_add, h1Rep_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, h1Rep_detSolParamDerivH1 hμ_mono hμ_neg ha, Finset.sum_insert hks, ih]
    have h0 : h1Rep (0 : H1R) x = 0 := congrFun h1Rep_zero x
    have hsum_apply : (∑ k : Fin N, c k • detSolParamDerivH1 μ a k) i =
        ∑ k : Fin N, c k • detSolParamDerivH1 μ a k i := by simp
    change h1Rep ((∑ k : Fin N, c k • detSolParamDerivH1 μ a k) i) x = h1Rep (0 : H1R) x at hrep
    rw [hsum_apply, hadd Finset.univ, h0] at hrep; exact hrep
  have hlim_k : ∀ k : Fin N, Tendsto
      (fun x ↦ detSolParamDeriv μ a k i x / Real.exp (spectralRate μ i * x))
      atBot (𝓝 (if i = k then (1 : ℝ) else 0)) := fun k ↦ by
    have h0 := (detSolParamDeriv_left_asymptotic hμ_neg ha k i).tendsto_div_nhds_zero
    have hsub0 : Tendsto (fun x ↦ detSolParamDeriv μ a k i x / Real.exp (spectralRate μ i * x) -
        if i = k then (1 : ℝ) else 0) atBot (𝓝 0) :=
      h0.congr' (Eventually.of_forall fun x ↦ by
        rw [sub_div, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)])
    simpa only [zero_add] using (hsub0.add_const (if i = k then (1 : ℝ) else 0)).congr
      fun x ↦ by ring
  have hlim_sum : Tendsto
      (fun x ↦ ∑ k : Fin N, c k * (detSolParamDeriv μ a k i x / Real.exp (spectralRate μ i * x)))
      atBot (𝓝 (∑ k : Fin N, c k * (if i = k then (1 : ℝ) else 0))) :=
    tendsto_finsetSum Finset.univ fun k _ ↦ (hlim_k k).const_mul (c k)
  have hzero : (fun x ↦ ∑ k : Fin N, c k *
      (detSolParamDeriv μ a k i x / Real.exp (spectralRate μ i * x))) = fun _ ↦ 0 := by
    ext x; have hx := hsum x
    calc ∑ k : Fin N, c k * (detSolParamDeriv μ a k i x / Real.exp (spectralRate μ i * x))
        = (∑ k : Fin N, c k * detSolParamDeriv μ a k i x) / Real.exp (spectralRate μ i * x) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hx, zero_div]
  have hci : ∑ k : Fin N, c k * (if i = k then (1 : ℝ) else 0) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · simp
  rw [hzero] at hlim_sum
  exact hci.symm.trans (tendsto_nhds_unique hlim_sum tendsto_const_nhds)

end Papers.arxiv_2606_16544
