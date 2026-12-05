module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17197.Defs
public import Papers.arxiv_2608_17197.CircleMeasure

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Zero Harmonic Density of the Factorial Sequence

Proves that the shifted factorial sequence $k \mapsto (k + 1)!$ satisfies the Hadamard gap
inequality, is strictly increasing, and has zero harmonic density (`HasZeroHarmonicDensity`).

## Source correspondence

* `main.tex` (`arXiv:2608.17197`):
  * Section 6 (`\label{ThmSec}`, `main.tex:300`): factorial lacunary exponent example
    `factorialSeq_hadamard`, `factorialSeq_strictMono`, and `factorial_hasZeroHarmonicDensity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Filter Set
open scoped Topology Real Matrix

noncomputable section

/-! ### Elementary growth properties of the factorial sequence -/

/-- The shifted factorial sequence `k ↦ (k + 1)!` satisfies the Hadamard lacunarity ratio
`2 * (k + 1)! ≤ (k + 2)!`. -/
theorem factorialSeq_hadamard : ∀ k : ℕ, 2 * Nat.factorial (k + 1) ≤ Nat.factorial (k + 2) := by
  intro k
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The shifted factorial sequence `k ↦ (k + 1)!` is strictly increasing. -/
theorem factorialSeq_strictMono : StrictMono (fun k : ℕ ↦ Nat.factorial (k + 1)) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hhad := factorialSeq_hadamard k
    have hpos := Nat.factorial_pos (k + 1)
    change Nat.factorial (k + 1) < Nat.factorial (k + 2)
    omega

private lemma factorial_ge_ten_mul {m : ℕ} (hm : 8 ≤ m) :
    10 * Nat.factorial (m + 1) ≤ Nat.factorial (m + 2) := by
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ### Circle character algebra and nonvanishing helpers -/

private lemma complex_exp_neg_mul_I_ne_one {β : ℝ} (hβ0 : 0 < β) (hβpi : β < 2 * Real.pi) :
    Complex.exp (-(β : ℂ) * Complex.I) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have him : -β = (m : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa [mul_assoc] using this
  rcases le_or_gt (0 : ℤ) m with hm0 | hm0
  · have hm_real : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) * (2 * Real.pi) := mul_nonneg hm_real Real.two_pi_pos.le
    linarith
  · have hm_le : (m : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hm0
    have hle : (m : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith [Real.two_pi_pos]
    linarith

private lemma circle_exp_zpow_neg_nat (θ : ℝ) (m : ℕ) :
    (Circle.exp θ : ℂ) ^ (-(m : ℤ)) = Complex.exp (-(((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

private lemma circle_exp_add_zpow_neg_nat (θ h : ℝ) (m : ℕ) :
    (Circle.exp (θ + h) : ℂ) ^ (-(m : ℤ)) =
      (Circle.exp θ : ℂ) ^ (-(m : ℤ)) * (Circle.exp h : ℂ) ^ (-(m : ℤ)) := by
  rw [Circle.exp_add, Circle.coe_mul, mul_zpow]

private lemma toContinuousMapℂ_inv_char_apply (m : ℕ) (w : Circle) :
    PontryaginDual.toContinuousMapℂ
        (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (m : ℤ)))⁻¹ w =
      (w : ℂ) ^ (-(m : ℤ)) := by
  rw [PontryaginDual.toContinuousMapℂ_apply, Circle.pontryaginDualMulEquivInt_symm_apply]
  change ((((Circle.zpowContinuousMonoidHom (m : ℤ)) w)⁻¹ : Circle) : ℂ) = (w : ℂ) ^ (-(m : ℤ))
  simp only [Circle.zpowContinuousMonoidHom_apply, Circle.coe_inv, Circle.coe_zpow, zpow_neg]

private lemma continuous_circle_coe : Continuous (fun w : Circle ↦ (w : ℂ)) :=
  continuous_subtype_val

private def arcChar (K : Set Circle) (k : ℕ) : C(K, ℂ) where
  toFun x := (x.1 : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))
  continuous_toFun := by
    have heq : (fun x : K ↦ (x.1 : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))) =
        fun x : K ↦ ((x.1⁻¹ : Circle) : ℂ) ^ Nat.factorial (k + 1) := by
      ext x
      rw [Circle.coe_inv, inv_pow, zpow_neg, zpow_natCast]
    rw [heq]
    have hsub : Continuous (fun x : K ↦ x.1) := continuous_subtype_val
    exact (continuous_circle_coe.comp (continuous_inv.comp hsub)).pow _

private lemma arcChar_apply (K : Set Circle) (k : ℕ) (x : K) :
    arcChar K k x = (x.1 : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) :=
  rfl

/-! ### Vandermonde inversion for low-frequency coefficients -/

private lemma vandermonde_matrix_isUnit {θ₀ η δ₁ : ℝ} {k₀ : ℕ}
    (hδ₁_pos : 0 < δ₁) (hδ₁_pi : (Nat.factorial k₀ : ℝ) * δ₁ ≤ Real.pi) :
    IsUnit
      (Matrix.of (fun j k : Fin k₀ ↦
        (Circle.exp (θ₀ - η + (j : ℝ) * δ₁) : ℂ) ^
          (-(Nat.factorial ((k : ℕ) + 1) : ℤ)))).det := by
  let v : Fin k₀ → ℂ := fun k ↦ (Circle.exp (-((Nat.factorial ((k : ℕ) + 1) : ℝ) * δ₁)) : ℂ)
  let d : Fin k₀ → ℂ := fun k ↦
    (Circle.exp (θ₀ - η) : ℂ) ^ (-(Nat.factorial ((k : ℕ) + 1) : ℤ))
  let M : Matrix (Fin k₀) (Fin k₀) ℂ :=
    Matrix.of fun j k : Fin k₀ ↦
      (Circle.exp (θ₀ - η + (j : ℝ) * δ₁) : ℂ) ^ (-(Nat.factorial ((k : ℕ) + 1) : ℤ))
  have hfac : M = (Matrix.vandermonde v)ᵀ * Matrix.diagonal d := by
    ext j k
    simp only [M, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    rw [circle_exp_add_zpow_neg_nat, mul_comm ((Circle.exp (θ₀ - η) : ℂ) ^ _)]
    congr 1
    dsimp only [v]
    rw [circle_exp_zpow_neg_nat, Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hv_inj : Function.Injective v := by
    intro k₁ k₂ hveq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_nat : (k₁ : ℕ) < (k₂ : ℕ) := hlt
      have hfac_lt : Nat.factorial ((k₁ : ℕ) + 1) < Nat.factorial ((k₂ : ℕ) + 1) :=
        factorialSeq_strictMono hlt_nat
      have hfac_le : Nat.factorial ((k₂ : ℕ) + 1) ≤ Nat.factorial k₀ :=
        Nat.factorial_le (by omega)
      let β : ℝ := ((Nat.factorial ((k₂ : ℕ) + 1) - Nat.factorial ((k₁ : ℕ) + 1) : ℕ) : ℝ) * δ₁
      have hβ0 : 0 < β := by
        have hdiff_pos : 0 < Nat.factorial ((k₂ : ℕ) + 1) - Nat.factorial ((k₁ : ℕ) + 1) :=
          Nat.sub_pos_of_lt hfac_lt
        exact mul_pos (Nat.cast_pos.mpr hdiff_pos) hδ₁_pos
      have hβpi : β < 2 * Real.pi := by
        have hdiff_le :
            ((Nat.factorial ((k₂ : ℕ) + 1) - Nat.factorial ((k₁ : ℕ) + 1) : ℕ) : ℝ) ≤
              (Nat.factorial k₀ : ℝ) := by
          have h1 : Nat.factorial ((k₂ : ℕ) + 1) - Nat.factorial ((k₁ : ℕ) + 1) ≤
              Nat.factorial k₀ := le_trans (Nat.sub_le _ _) hfac_le
          exact_mod_cast h1
        have h1 : β ≤ (Nat.factorial k₀ : ℝ) * δ₁ :=
          mul_le_mul_of_nonneg_right hdiff_le hδ₁_pos.le
        linarith [Real.pi_pos]
      have hexp1 : Complex.exp (-(β : ℂ) * Complex.I) = 1 := by
        have hv1 : v k₁ ≠ 0 := Circle.coe_ne_zero _
        have hratio : v k₂ * (v k₁)⁻¹ = 1 := by rw [← hveq, mul_inv_cancel₀ hv1]
        have hcalc : v k₂ * (v k₁)⁻¹ = Complex.exp (-(β : ℂ) * Complex.I) := by
          dsimp only [v, β]
          rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1
          rw [Nat.cast_sub hfac_lt.le]
          push_cast
          ring
        exact hcalc.symm.trans hratio
      exact complex_exp_neg_mul_I_ne_one hβ0 hβpi hexp1
    · have hlt_nat : (k₂ : ℕ) < (k₁ : ℕ) := hgt
      have hfac_lt : Nat.factorial ((k₂ : ℕ) + 1) < Nat.factorial ((k₁ : ℕ) + 1) :=
        factorialSeq_strictMono hlt_nat
      have hfac_le : Nat.factorial ((k₁ : ℕ) + 1) ≤ Nat.factorial k₀ :=
        Nat.factorial_le (by omega)
      let β : ℝ := ((Nat.factorial ((k₁ : ℕ) + 1) - Nat.factorial ((k₂ : ℕ) + 1) : ℕ) : ℝ) * δ₁
      have hβ0 : 0 < β := by
        have hdiff_pos : 0 < Nat.factorial ((k₁ : ℕ) + 1) - Nat.factorial ((k₂ : ℕ) + 1) :=
          Nat.sub_pos_of_lt hfac_lt
        exact mul_pos (Nat.cast_pos.mpr hdiff_pos) hδ₁_pos
      have hβpi : β < 2 * Real.pi := by
        have hdiff_le :
            ((Nat.factorial ((k₁ : ℕ) + 1) - Nat.factorial ((k₂ : ℕ) + 1) : ℕ) : ℝ) ≤
              (Nat.factorial k₀ : ℝ) := by
          have h1 : Nat.factorial ((k₁ : ℕ) + 1) - Nat.factorial ((k₂ : ℕ) + 1) ≤
              Nat.factorial k₀ := le_trans (Nat.sub_le _ _) hfac_le
          exact_mod_cast h1
        have h1 : β ≤ (Nat.factorial k₀ : ℝ) * δ₁ :=
          mul_le_mul_of_nonneg_right hdiff_le hδ₁_pos.le
        linarith [Real.pi_pos]
      have hexp1 : Complex.exp (-(β : ℂ) * Complex.I) = 1 := by
        have hv2 : v k₂ ≠ 0 := Circle.coe_ne_zero _
        have hratio : v k₁ * (v k₂)⁻¹ = 1 := by rw [hveq, mul_inv_cancel₀ hv2]
        have hcalc : v k₁ * (v k₂)⁻¹ = Complex.exp (-(β : ℂ) * Complex.I) := by
          dsimp only [v, β]
          rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1
          rw [Nat.cast_sub hfac_lt.le]
          push_cast
          ring
        exact hcalc.symm.trans hratio
      exact complex_exp_neg_mul_I_ne_one hβ0 hβpi hexp1
  have hv_det : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hd_det : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    exact zpow_ne_zero _ (Circle.coe_ne_zero _)
  have hM_det : M.det ≠ 0 := by
    rw [hfac, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hv_det hd_det
  exact isUnit_iff_ne_zero.mpr hM_det

private lemma low_freq_l1_bound {θ₀ η : ℝ} (hη0 : 0 < η) {k₀ : ℕ} (hk₀ : 8 ≤ k₀)
    (hh_lt : 2 * Real.pi / (Nat.factorial (k₀ + 1) : ℝ) < η / 2)
    [CompactSpace (Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η))] :
    let K : Set Circle := Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η)
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ (s : Finset ℕ) (b : ℕ → ℂ),
        ∑ k ∈ s.filter (· < k₀), ‖b k‖ ≤ C₁ * ‖∑ k ∈ s, b k • arcChar K k‖ := by
  intro K
  let h : ℝ := 2 * Real.pi / (Nat.factorial (k₀ + 1) : ℝ)
  let δ₁ : ℝ := min (η / (4 * (k₀ : ℝ))) (Real.pi / (Nat.factorial k₀ : ℝ))
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
  have hh_pos : 0 < h := by positivity
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁_k₀ : (k₀ : ℝ) * δ₁ < η / 2 := by
    have h1 : δ₁ ≤ η / (4 * (k₀ : ℝ)) := min_le_left _ _
    have h2 : (k₀ : ℝ) * δ₁ ≤ η / 4 := by
      calc (k₀ : ℝ) * δ₁ ≤ (k₀ : ℝ) * (η / (4 * (k₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hk₀_pos.le
        _ = η / 4 := by field_simp [hk₀_pos.ne']
    linarith
  have hδ₁_pi : (Nat.factorial k₀ : ℝ) * δ₁ ≤ Real.pi := by
    have h1 : δ₁ ≤ Real.pi / (Nat.factorial k₀ : ℝ) := min_le_right _ _
    have hfac_pos : (0 : ℝ) < (Nat.factorial k₀ : ℝ) := by exact_mod_cast Nat.factorial_pos k₀
    calc (Nat.factorial k₀ : ℝ) * δ₁
        ≤ (Nat.factorial k₀ : ℝ) * (Real.pi / (Nat.factorial k₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hfac_pos.le
      _ = Real.pi := by field_simp [hfac_pos.ne']
  let θ : Fin k₀ → ℝ := fun j ↦ θ₀ - η + (j : ℝ) * δ₁
  have hx_mem : ∀ j : Fin k₀, Circle.exp (θ j) ∈ K := by
    intro j
    refine ⟨θ j, ⟨?_, ?_⟩, rfl⟩
    · have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg hj hδ₁_pos.le]
    · have hj : (j : ℝ) < (k₀ : ℝ) := by exact_mod_cast j.isLt
      have h1 : (j : ℝ) * δ₁ ≤ (k₀ : ℝ) * δ₁ := mul_le_mul_of_nonneg_right hj.le hδ₁_pos.le
      linarith
  have hy_mem : ∀ j : Fin k₀, Circle.exp (θ j + h) ∈ K := by
    intro j
    refine ⟨θ j + h, ⟨?_, ?_⟩, rfl⟩
    · have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg hj hδ₁_pos.le]
    · have hj : (j : ℝ) < (k₀ : ℝ) := by exact_mod_cast j.isLt
      have h1 : (j : ℝ) * δ₁ ≤ (k₀ : ℝ) * δ₁ := mul_le_mul_of_nonneg_right hj.le hδ₁_pos.le
      linarith
  let c : Fin k₀ → ℂ := fun k ↦
    (Circle.exp h : ℂ) ^ (-(Nat.factorial ((k : ℕ) + 1) : ℤ)) - 1
  have hc_ne : ∀ k : Fin k₀, c k ≠ 0 := by
    intro k
    dsimp only [c]
    rw [sub_ne_zero, circle_exp_zpow_neg_nat]
    let β : ℝ := (Nat.factorial ((k : ℕ) + 1) : ℝ) * h
    have hk_le : Nat.factorial ((k : ℕ) + 1) ≤ Nat.factorial k₀ := Nat.factorial_le k.isLt
    have hβ0 : 0 < β := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hh_pos
    have hβpi : β < 2 * Real.pi := by
      have hfac_succ :
          (Nat.factorial (k₀ + 1) : ℝ) = ((k₀ + 1 : ℕ) : ℝ) * (Nat.factorial k₀ : ℝ) := by
        exact_mod_cast Nat.factorial_succ k₀
      have hle : β ≤ (Nat.factorial k₀ : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hh_pos.le
      have hfrac : (Nat.factorial k₀ : ℝ) * h = 2 * Real.pi / ((k₀ + 1 : ℕ) : ℝ) := by
        have hfac0 : (Nat.factorial k₀ : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k₀).ne'
        have hk1 : ((k₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [h]
        rw [hfac_succ]
        field_simp [hfac0, hk1]
      have hk2 : (2 : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₀ + 1)
      have hdiv : 2 * Real.pi / ((k₀ + 1 : ℕ) : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    exact complex_exp_neg_mul_I_ne_one hβ0 hβpi
  let M : Matrix (Fin k₀) (Fin k₀) ℂ :=
    Matrix.of fun j k : Fin k₀ ↦
      (Circle.exp (θ j) : ℂ) ^ (-(Nat.factorial ((k : ℕ) + 1) : ℤ))
  have hM_unit : IsUnit M.det := vandermonde_matrix_isUnit hδ₁_pos hδ₁_pi
  let C₁ : ℝ := ∑ k : Fin k₀, (2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) / ‖c k‖
  have hC₁_nonneg : 0 ≤ C₁ := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨C₁, hC₁_nonneg, fun s b ↦ ?_⟩
  let P : C(K, ℂ) := ∑ k ∈ s, b k • arcChar K k
  let xPt : Fin k₀ → K := fun j ↦ ⟨Circle.exp (θ j), hx_mem j⟩
  let yPt : Fin k₀ → K := fun j ↦ ⟨Circle.exp (θ j + h), hy_mem j⟩
  let w : Fin k₀ → ℂ := fun j ↦ P (yPt j) - P (xPt j)
  let d : Fin k₀ → ℂ := fun k ↦ if k.1 ∈ s then b k.1 * c k else 0
  have hperiod : ∀ k : ℕ, k₀ ≤ k →
      (Circle.exp h : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) = 1 := by
    intro k hk
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.add_le_add_right hk 1)
    rw [circle_exp_zpow_neg_nat]
    have hexp_eq : -(((Nat.factorial (k + 1) : ℝ) * h : ℝ) : ℂ) * Complex.I =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hqR : (Nat.factorial (k + 1) : ℝ) = (Nat.factorial (k₀ + 1) : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      have hfac0 : (Nat.factorial (k₀ + 1) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (k₀ + 1)).ne'
      have hcalc : (Nat.factorial (k + 1) : ℝ) * h = (q : ℝ) * (2 * Real.pi) := by
        dsimp only [h]
        rw [hqR]
        field_simp [hfac0]
      rw [hcalc]
      push_cast
      ring
    rw [hexp_eq, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hMd : M *ᵥ d = w := by
    ext j
    rw [Matrix.mulVec_apply, dotProduct]
    simp only [Matrix.row_apply]
    dsimp only [w, P]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply]
    rw [← Finset.sum_sub_distrib]
    have hsplit :
        ∑ k ∈ s, ((b k • arcChar K k) (yPt j) - (b k • arcChar K k) (xPt j)) =
          ∑ k ∈ s.filter (· < k₀),
            ((b k • arcChar K k) (yPt j) - (b k • arcChar K k) (xPt j)) +
          ∑ k ∈ s.filter (fun k ↦ ¬ k < k₀),
            ((b k • arcChar K k) (yPt j) - (b k • arcChar K k) (xPt j)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hhigh_zero :
        ∑ k ∈ s.filter (fun k ↦ ¬ k < k₀),
            ((b k • arcChar K k) (yPt j) - (b k • arcChar K k) (xPt j)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have hk_ge : k₀ ≤ k := Nat.le_of_not_lt hk.2
      simp only [ContinuousMap.smul_apply, smul_eq_mul, arcChar_apply, xPt, yPt]
      rw [circle_exp_add_zpow_neg_nat, hperiod k hk_ge, mul_one, sub_self]
    rw [hhigh_zero, add_zero]
    calc ∑ k : Fin k₀, M j k * d k
        = ∑ k : Fin k₀, (if k.1 ∈ s then M j k * (b k.1 * c k) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [d]
          split_ifs <;> simp
      _ = ∑ k ∈ (Finset.univ : Finset (Fin k₀)).filter (fun k : Fin k₀ ↦ k.1 ∈ s),
            M j k * (b k.1 * c k) := by
          rw [← Finset.sum_filter]
      _ = ∑ k ∈ s.filter (· < k₀),
            ((b k • arcChar K k) (yPt j) - (b k • arcChar K k) (xPt j)) := by
          refine Finset.sum_bij (fun (k : Fin k₀) _ ↦ k.1) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_filter] at hk ⊢
            exact ⟨hk.2, k.isLt⟩
          · intro k₁ _ k₂ _ heq
            exact Fin.ext heq
          · intro k hk
            rw [Finset.mem_filter] at hk
            refine ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
          · intro k _
            simp only [ContinuousMap.smul_apply, smul_eq_mul, arcChar_apply, M, Matrix.of_apply,
              c, xPt, yPt]
            rw [circle_exp_add_zpow_neg_nat (θ j) h]
            dsimp only [θ]
            ring
  have hd_eq : d = M⁻¹ *ᵥ w := by
    calc d = (1 : Matrix (Fin k₀) (Fin k₀) ℂ) *ᵥ d := (Matrix.one_mulVec d).symm
      _ = (M⁻¹ * M) *ᵥ d := by rw [Matrix.nonsing_inv_mul M hM_unit]
      _ = M⁻¹ *ᵥ (M *ᵥ d) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹ *ᵥ w := by rw [hMd]
  have hw_le : ∀ j : Fin k₀, ‖w j‖ ≤ 2 * ‖P‖ := by
    intro j
    calc ‖w j‖ = ‖P (yPt j) - P (xPt j)‖ := rfl
      _ ≤ ‖P (yPt j)‖ + ‖P (xPt j)‖ := norm_sub_le _ _
      _ ≤ ‖P‖ + ‖P‖ := add_le_add (P.norm_coe_le_norm _) (P.norm_coe_le_norm _)
      _ = 2 * ‖P‖ := by ring
  have hb_le : ∀ k : Fin k₀, k.1 ∈ s →
      ‖b k.1‖ ≤ ((2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) / ‖c k‖) * ‖P‖ := by
    intro k hks
    have hdk : d k = b k.1 * c k := by simp [d, hks]
    have hdk_sum : d k = ∑ j : Fin k₀, M⁻¹ k j * w j := by
      have := congrFun hd_eq k
      simpa [Matrix.mulVec_apply, dotProduct, Matrix.row_apply] using this
    have hnorm_d : ‖d k‖ ≤ (2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) * ‖P‖ := by
      rw [hdk_sum]
      calc ‖∑ j : Fin k₀, M⁻¹ k j * w j‖
          ≤ ∑ j : Fin k₀, ‖M⁻¹ k j * w j‖ := norm_sum_le _ _
        _ = ∑ j : Fin k₀, ‖M⁻¹ k j‖ * ‖w j‖ := by simp_rw [norm_mul]
        _ ≤ ∑ j : Fin k₀, ‖M⁻¹ k j‖ * (2 * ‖P‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw_le j) (norm_nonneg _)
        _ = (2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) * ‖P‖ := by
            rw [← Finset.sum_mul]; ring
    have hc_pos : 0 < ‖c k‖ := norm_pos_iff.mpr (hc_ne k)
    rw [hdk, norm_mul] at hnorm_d
    calc ‖b k.1‖ = ‖b k.1‖ * ‖c k‖ / ‖c k‖ := by field_simp [hc_pos.ne']
      _ ≤ ((2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) * ‖P‖) / ‖c k‖ :=
          div_le_div_of_nonneg_right hnorm_d hc_pos.le
      _ = ((2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) / ‖c k‖) * ‖P‖ := by ring
  calc ∑ k ∈ s.filter (· < k₀), ‖b k‖
      = ∑ k ∈ (Finset.univ : Finset (Fin k₀)).filter (fun k : Fin k₀ ↦ k.1 ∈ s),
          ‖b k.1‖ := by
        symm
        refine Finset.sum_bij (fun (k : Fin k₀) _ ↦ k.1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter] at hk ⊢
          exact ⟨hk.2, k.isLt⟩
        · intro k₁ _ k₂ _ heq
          exact Fin.ext heq
        · intro k hk
          rw [Finset.mem_filter] at hk
          exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
        · intro _ _; rfl
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin k₀)).filter (fun k : Fin k₀ ↦ k.1 ∈ s),
          ((2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) / ‖c k‖) * ‖P‖ := by
        refine Finset.sum_le_sum fun k hk ↦ hb_le k (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k : Fin k₀, ((2 * ∑ j : Fin k₀, ‖M⁻¹ k j‖) / ‖c k‖) * ‖P‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
        positivity
    _ = C₁ * ‖P‖ := by rw [← Finset.sum_mul]

/-! ### Nested intervals for high-frequency coefficients -/

private lemma cos_ge_half_interval_step {u v M : ℝ} (hM : 0 < M)
    (hlen : 8 * Real.pi / 3 ≤ (v - u) * M) (z : ℂ) :
    ∃ u' v' : ℝ,
      u ≤ u' ∧ v' ≤ v ∧ v' - u' = (2 * Real.pi / 3) / M ∧
        ∀ θ ∈ Set.Icc u' v',
          (1 / 2 : ℝ) * ‖z‖ ≤ (z * Complex.exp (-(((M * θ : ℝ) : ℂ) * Complex.I))).re := by
  by_cases hz : z = 0
  · refine ⟨u, u + (2 * Real.pi / 3) / M, le_rfl, ?_, ?_, fun θ _ ↦ ?_⟩
    · have h1 : (2 * Real.pi / 3) / M ≤ v - u := by
        rw [div_le_iff₀ hM]
        linarith [Real.pi_pos]
      linarith
    · ring
    · simp [hz]
  · let α : ℝ := Complex.arg z
    let L : ℝ := (M * u - α + Real.pi / 3) / (2 * Real.pi)
    let R : ℝ := (M * v - α - Real.pi / 3) / (2 * Real.pi)
    let q : ℤ := ⌈L⌉
    let u' : ℝ := (α + 2 * Real.pi * (q : ℝ) - Real.pi / 3) / M
    let v' : ℝ := (α + 2 * Real.pi * (q : ℝ) + Real.pi / 3) / M
    have hRL : 1 ≤ R - L := by
      have hdiff : R - L = (M * (v - u) - 2 * Real.pi / 3) / (2 * Real.pi) := by
        dsimp only [R, L]
        ring
      rw [hdiff, one_le_div Real.two_pi_pos]
      linarith [Real.pi_pos]
    have hLq : L ≤ (q : ℝ) := Int.le_ceil L
    have hqR : (q : ℝ) ≤ R := by
      have hlt : (q : ℝ) < L + 1 := Int.ceil_lt_add_one L
      linarith
    refine ⟨u', v', ?_, ?_, ?_, fun θ hθ ↦ ?_⟩
    · rw [le_div_iff₀ hM]
      have hLq' : M * u - α + Real.pi / 3 ≤ (q : ℝ) * (2 * Real.pi) :=
        (div_le_iff₀ Real.two_pi_pos).mp hLq
      linarith
    · rw [div_le_iff₀ hM]
      have hqR' : (q : ℝ) * (2 * Real.pi) ≤ M * v - α - Real.pi / 3 :=
        (le_div_iff₀ Real.two_pi_pos).mp hqR
      linarith
    · dsimp only [u', v']
      ring
    · have hz_polar : (‖z‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z :=
        Complex.norm_mul_exp_arg_mul_I z
      have hprod : z * Complex.exp (-(((M * θ : ℝ) : ℂ) * Complex.I)) =
          (‖z‖ : ℂ) * Complex.exp (((α - M * θ : ℝ) : ℂ) * Complex.I) := by
        nth_rw 1 [← hz_polar]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hre : (z * Complex.exp (-(((M * θ : ℝ) : ℂ) * Complex.I))).re =
          ‖z‖ * Real.cos (α - M * θ) := by
        rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rw [hre]
      have htheta_bounds : α + 2 * Real.pi * (q : ℝ) - Real.pi / 3 ≤ M * θ ∧
          M * θ ≤ α + 2 * Real.pi * (q : ℝ) + Real.pi / 3 := by
        have h1 := (div_le_iff₀ hM).mp hθ.1
        have h2 := (le_div_iff₀ hM).mp hθ.2
        exact ⟨by linarith, by linarith⟩
      let t : ℝ := M * θ - α - (q : ℝ) * (2 * Real.pi)
      have ht_abs : |t| ≤ Real.pi / 3 := by
        rw [abs_le]
        exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
      have hcos_eq : Real.cos (α - M * θ) = Real.cos |t| := by
        rw [← Real.cos_neg (α - M * θ), show -(α - M * θ) = M * θ - α by ring,
          ← Real.cos_sub_int_mul_two_pi (M * θ - α) q, Real.cos_abs]
      have hcos_ge : 1 / 2 ≤ Real.cos (α - M * θ) := by
        rw [hcos_eq, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos]) ht_abs
      have hmul : (1 / 2 : ℝ) * ‖z‖ ≤ ‖z‖ * Real.cos (α - M * θ) := by
        nlinarith [norm_nonneg z]
      exact hmul

private lemma nested_intervals_exists {θ₀ η : ℝ} {k₀ : ℕ} (hk₀ : 8 ≤ k₀)
    (hh_lt : 2 * Real.pi / (Nat.factorial (k₀ + 1) : ℝ) < η / 2) (b : ℕ → ℂ) :
    ∀ t : ℕ,
      ∃ u v : ℝ,
        θ₀ - η ≤ u ∧ v ≤ θ₀ + η ∧
          v - u = (2 * Real.pi / 3) / (Nat.factorial (k₀ + t + 1) : ℝ) ∧
          ∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + t → ∀ θ ∈ Set.Icc u v,
            (1 / 2 : ℝ) * ‖b k‖ ≤
              (b k * (Circle.exp θ : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))).re := by
  intro t
  induction t with
  | zero =>
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k₀ + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k₀ + 1)
    have hlen : 8 * Real.pi / 3 ≤ (θ₀ + η - (θ₀ - η)) * (Nat.factorial (k₀ + 1) : ℝ) := by
      have hlt : 2 * Real.pi < (η / 2) * (Nat.factorial (k₀ + 1) : ℝ) :=
        (div_lt_iff₀ hfac_pos).mp hh_lt
      linarith [Real.pi_pos]
    obtain ⟨u, v, hu, hv, hvu, hcos⟩ :=
      cos_ge_half_interval_step hfac_pos hlen (b k₀)
    refine ⟨u, v, hu, hv, by simpa using hvu, fun k hk1 hk2 θ hθ ↦ ?_⟩
    have hkeq : k = k₀ := by omega
    subst hkeq
    rw [circle_exp_zpow_neg_nat]
    simpa [neg_mul] using hcos θ hθ
  | succ t ih =>
    obtain ⟨u, v, hu, hv, hvu, hcos_prev⟩ := ih
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k₀ + (t + 1) + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k₀ + (t + 1) + 1)
    have hfac_prev_pos : (0 : ℝ) < (Nat.factorial (k₀ + t + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k₀ + t + 1)
    have hten : (10 : ℝ) * (Nat.factorial (k₀ + t + 1) : ℝ) ≤
        (Nat.factorial (k₀ + (t + 1) + 1) : ℝ) := by
      exact_mod_cast factorial_ge_ten_mul (by omega : 8 ≤ k₀ + t)
    have hlen :
        8 * Real.pi / 3 ≤ (v - u) * (Nat.factorial (k₀ + (t + 1) + 1) : ℝ) := by
      rw [hvu, div_mul_eq_mul_div, le_div_iff₀ hfac_prev_pos]
      have h1 : 8 * Real.pi / 3 ≤ 20 * Real.pi / 3 := by linarith [Real.pi_pos]
      have h2 : 20 * Real.pi / 3 = (2 * Real.pi / 3) * 10 := by ring
      have h3 : (2 * Real.pi / 3) * 10 * (Nat.factorial (k₀ + t + 1) : ℝ) ≤
          (2 * Real.pi / 3) * (Nat.factorial (k₀ + (t + 1) + 1) : ℝ) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hten (by positivity)
      have h4 : (8 * Real.pi / 3) * (Nat.factorial (k₀ + t + 1) : ℝ) ≤
          ((2 * Real.pi / 3) * 10) * (Nat.factorial (k₀ + t + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hfac_prev_pos.le
      exact h4.trans h3
    have huv : u ≤ v := by
      have : 0 < v - u := by rw [hvu]; positivity
      linarith
    obtain ⟨u', v', hu', hv', hvu', hcos_new⟩ :=
      cos_ge_half_interval_step hfac_pos hlen (b (k₀ + (t + 1)))
    refine ⟨u', v', hu.trans hu', hv'.trans hv, hvu', fun k hk1 hk2 θ hθ ↦ ?_⟩
    by_cases hk_last : k = k₀ + (t + 1)
    · subst hk_last
      rw [circle_exp_zpow_neg_nat]
      simpa [neg_mul] using hcos_new θ hθ
    · have hk_le : k ≤ k₀ + t := by omega
      exact hcos_prev k hk1 hk_le θ ⟨hu'.trans hθ.1, hθ.2.trans hv'⟩

private lemma high_freq_l1_bound {θ₀ η : ℝ} {k₀ : ℕ} (hk₀ : 8 ≤ k₀)
    (hh_lt : 2 * Real.pi / (Nat.factorial (k₀ + 1) : ℝ) < η / 2)
    [CompactSpace (Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η))]
    {C₁ : ℝ}
    (hlow : ∀ (s : Finset ℕ) (b : ℕ → ℂ),
      ∑ k ∈ s.filter (· < k₀), ‖b k‖ ≤
        C₁ * ‖∑ k ∈ s, b k • arcChar (Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η)) k‖) :
    let K : Set Circle := Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η)
    ∀ (s : Finset ℕ) (b : ℕ → ℂ),
      ∑ k ∈ s.filter (fun k ↦ k₀ ≤ k), ‖b k‖ ≤
        2 * (1 + C₁) * ‖∑ k ∈ s, b k • arcChar K k‖ := by
  intro K s b
  let P : C(K, ℂ) := ∑ k ∈ s, b k • arcChar K k
  let N : ℕ := max k₀ (s.sup id)
  let t : ℕ := N - k₀
  have ht_eq : k₀ + t = N := Nat.add_sub_cancel' (le_max_left _ _)
  obtain ⟨u, v, hu, hv, hvu, hcos⟩ := nested_intervals_exists (θ₀ := θ₀) hk₀ hh_lt b t
  have huv : u ≤ v := by
    have : 0 < v - u := by rw [hvu]; positivity
    linarith
  have hu_mem : Circle.exp u ∈ K := ⟨u, ⟨hu, huv.trans hv⟩, rfl⟩
  let x₀ : K := ⟨Circle.exp u, hu_mem⟩
  let R : ℂ := ∑ k ∈ s.filter (fun k ↦ k₀ ≤ k),
    b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))
  have hR_eq : R = P x₀ - ∑ k ∈ s.filter (· < k₀),
      b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) := by
    have hsplit :
        P x₀ =
          ∑ k ∈ s.filter (· < k₀),
            b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) +
          ∑ k ∈ s.filter (fun k ↦ ¬ k < k₀),
            b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) := by
      dsimp only [P]
      rw [ContinuousMap.coe_sum, Finset.sum_apply,
        ← Finset.sum_filter_add_sum_filter_not s (· < k₀)]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, arcChar_apply, x₀]
    have hfilt : s.filter (fun k ↦ ¬ k < k₀) = s.filter (fun k ↦ k₀ ≤ k) := by
      ext k; simp [not_lt]
    rw [hfilt] at hsplit
    dsimp only [R]
    linear_combination -hsplit
  have hR_norm : ‖R‖ ≤ (1 + C₁) * ‖P‖ := by
    rw [hR_eq]
    calc ‖P x₀ - ∑ k ∈ s.filter (· < k₀),
            b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))‖
        ≤ ‖P x₀‖ + ‖∑ k ∈ s.filter (· < k₀),
            b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))‖ := norm_sub_le _ _
      _ ≤ ‖P‖ + ∑ k ∈ s.filter (· < k₀),
            ‖b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))‖ :=
          add_le_add (P.norm_coe_le_norm x₀) (norm_sum_le _ _)
      _ = ‖P‖ + ∑ k ∈ s.filter (· < k₀), ‖b k‖ := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
      _ ≤ ‖P‖ + C₁ * ‖P‖ := add_le_add le_rfl (hlow s b)
      _ = (1 + C₁) * ‖P‖ := by ring
  have hsum_re :
      ∑ k ∈ s.filter (fun k ↦ k₀ ≤ k), (1 / 2 : ℝ) * ‖b k‖ ≤ R.re := by
    calc ∑ k ∈ s.filter (fun k ↦ k₀ ≤ k), (1 / 2 : ℝ) * ‖b k‖
        ≤ ∑ k ∈ s.filter (fun k ↦ k₀ ≤ k),
            (b k * (Circle.exp u : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))).re := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          have hk_le : k ≤ k₀ + t := by
            rw [ht_eq]
            exact le_trans (Finset.le_sup (f := id) hk.1) (le_max_right _ _)
          exact hcos k hk.2 hk_le u ⟨le_rfl, huv⟩
      _ = R.re := by
          dsimp only [R]
          rw [Complex.re_sum]
  have hre_le : R.re ≤ ‖R‖ := Complex.re_le_norm R
  have hhalf : (1 / 2 : ℝ) * ∑ k ∈ s.filter (fun k ↦ k₀ ≤ k), ‖b k‖ ≤ (1 + C₁) * ‖P‖ := by
    rw [Finset.mul_sum]
    exact hsum_re.trans (hre_le.trans hR_norm)
  linarith

/-! ### Total `ℓ¹` bound, Hahn–Banach extension, and Radon pushforward -/

private lemma total_l1_bound {θ₀ η : ℝ} (hη0 : 0 < η)
    [CompactSpace (Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η))] :
    let K : Set Circle := Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η)
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : Finset ℕ) (b : ℕ → ℂ),
        ∑ k ∈ s, ‖b k‖ ≤ C * ‖∑ k ∈ s, b k • arcChar K k‖ := by
  intro K
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.pi / η)
  let k₀ : ℕ := max m 8
  have hk₀ : 8 ≤ k₀ := le_max_right _ _
  have hm_le : m ≤ k₀ := le_max_left _ _
  have hfac_gt : 4 * Real.pi / η < (Nat.factorial (k₀ + 1) : ℝ) := by
    have h1 : (m : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hm_le
    have h2 : k₀ + 1 ≤ Nat.factorial (k₀ + 1) := Nat.self_le_factorial (k₀ + 1)
    have h3 : (k₀ : ℝ) < (Nat.factorial (k₀ + 1) : ℝ) := by
      exact_mod_cast (by omega : k₀ < Nat.factorial (k₀ + 1))
    linarith
  have hh_lt : 2 * Real.pi / (Nat.factorial (k₀ + 1) : ℝ) < η / 2 := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k₀ + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k₀ + 1)
    rw [div_lt_iff₀ hfac_pos]
    have h1 : 4 * Real.pi < (Nat.factorial (k₀ + 1) : ℝ) * η := (div_lt_iff₀ hη0).mp hfac_gt
    linarith
  obtain ⟨C₁, hC₁, hlow⟩ := low_freq_l1_bound (θ₀ := θ₀) hη0 hk₀ hh_lt
  have hhigh := high_freq_l1_bound hk₀ hh_lt hlow
  refine ⟨3 * C₁ + 2, by linarith, fun s b ↦ ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not s (· < k₀)]
  have hfilt : s.filter (fun k ↦ ¬ k < k₀) = s.filter (fun k ↦ k₀ ≤ k) := by
    ext k; simp [not_lt]
  rw [hfilt]
  calc ∑ k ∈ s.filter (· < k₀), ‖b k‖ + ∑ k ∈ s.filter (fun k ↦ k₀ ≤ k), ‖b k‖
      ≤ C₁ * ‖∑ k ∈ s, b k • arcChar K k‖ +
          2 * (1 + C₁) * ‖∑ k ∈ s, b k • arcChar K k‖ := add_le_add (hlow s b) (hhigh s b)
    _ = (3 * C₁ + 2) * ‖∑ k ∈ s, b k • arcChar K k‖ := by ring

private lemma linearIndependent_arcChar {θ₀ η : ℝ} (hη0 : 0 < η) :
    LinearIndependent ℂ (arcChar (Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η))) := by
  let K : Set Circle := Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η)
  have : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.image Circle.exp.continuous)
  obtain ⟨C, _, hC⟩ := total_l1_bound (θ₀ := θ₀) hη0
  rw [linearIndependent_iff']
  intro s b hsum k hk
  have h0 : ∑ j ∈ s, ‖b j‖ ≤ C * ‖∑ j ∈ s, b j • arcChar K j‖ := hC s b
  rw [hsum, norm_zero, mul_zero] at h0
  have hnonneg : ∀ j ∈ s, 0 ≤ ‖b j‖ := fun _ _ ↦ norm_nonneg _
  have hsum0 : ∑ j ∈ s, ‖b j‖ = 0 := le_antisymm h0 (Finset.sum_nonneg hnonneg)
  exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 k hk)

/-! ### Hahn–Banach extension and Radon pushforward -/

private lemma exists_concentrated_radon_interpolator {U : Set Circle} (hU : IsOpen U)
    (hUne : U.Nonempty) (φ : StrongDual ℂ C(Circle, ℂ)) :
    ∃ ν : StrongDual ℂ C(Circle, ℂ),
      ComplexRadon.totalVariationMeasure ν Uᶜ = 0 ∧
        ∀ k : ℕ,
          fourierStieltjes ν
              (Circle.pontryaginDualMulEquivInt.symm
                (Multiplicative.ofAdd (Nat.factorial (k + 1) : ℤ))) =
            fourierStieltjes φ
              (Circle.pontryaginDualMulEquivInt.symm
                (Multiplicative.ofAdd (Nat.factorial (k + 1) : ℤ))) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hUne
  let θ₀ : ℝ := Complex.arg (w₀ : ℂ)
  have hexp_θ₀ : Circle.exp θ₀ = w₀ := Circle.exp_arg w₀
  have hpre_open : IsOpen (Circle.exp ⁻¹' U) := hU.preimage Circle.exp.continuous
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hpre_open θ₀ (by simpa [hexp_θ₀] using hw₀)
  let η : ℝ := min (δ₀ / 2) 1
  have hη0 : 0 < η := lt_min (half_pos hδ₀) one_pos
  let K : Set Circle := Circle.exp '' Set.Icc (θ₀ - η) (θ₀ + η)
  have hKU : K ⊆ U := by
    rintro w ⟨θ, hθ, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hη_le : η ≤ δ₀ / 2 := min_le_left _ _
    constructor <;> linarith [hθ.1, hθ.2]
  have hK_compact : IsCompact K := isCompact_Icc.image Circle.exp.continuous
  have hK_closed : IsClosed K := hK_compact.isClosed
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let χ : ℕ → C(K, ℂ) := arcChar K
  obtain ⟨C, _, hC⟩ := total_l1_bound (θ₀ := θ₀) hη0
  have hli : LinearIndependent ℂ χ := linearIndependent_arcChar (θ₀ := θ₀) hη0
  let S : Submodule ℂ C(K, ℂ) := Submodule.span ℂ (Set.range χ)
  let fVal : ℕ → ℂ := fun k ↦
    fourierStieltjes φ
      (Circle.pontryaginDualMulEquivInt.symm (Multiplicative.ofAdd (Nat.factorial (k + 1) : ℤ)))
  have hfVal_le : ∀ k : ℕ, ‖fVal k‖ ≤ ‖φ‖ := fun k ↦ norm_fourierStieltjes_le φ _
  let Λlin : S →ₗ[ℂ] ℂ := (Finsupp.linearCombination ℂ fVal).comp hli.repr
  have hΛ_bound : ∀ y : S, ‖Λlin y‖ ≤ (C * ‖φ‖) * ‖y‖ := by
    intro y
    let l : ℕ →₀ ℂ := hli.repr y
    have hy_sum : (y : C(K, ℂ)) = ∑ k ∈ l.support, l k • χ k := by
      have hr := hli.linearCombination_repr y
      rw [Finsupp.linearCombination_apply] at hr
      exact hr.symm
    have hΛ_sum : Λlin y = ∑ k ∈ l.support, l k • fVal k := by
      dsimp only [Λlin, LinearMap.comp_apply]
      rw [Finsupp.linearCombination_apply]
      rfl
    rw [hΛ_sum]
    calc ‖∑ k ∈ l.support, l k • fVal k‖
        ≤ ∑ k ∈ l.support, ‖l k • fVal k‖ := norm_sum_le _ _
      _ = ∑ k ∈ l.support, ‖l k‖ * ‖fVal k‖ := by simp_rw [norm_smul]
      _ ≤ ∑ k ∈ l.support, ‖l k‖ * ‖φ‖ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hfVal_le k) (norm_nonneg _)
      _ = (∑ k ∈ l.support, ‖l k‖) * ‖φ‖ := by rw [← Finset.sum_mul]
      _ ≤ (C * ‖∑ k ∈ l.support, l k • χ k‖) * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (hC l.support l) (norm_nonneg _)
      _ = (C * ‖φ‖) * ‖y‖ := by
          rw [← hy_sum]
          change (C * ‖(y : C(K, ℂ))‖) * ‖φ‖ = (C * ‖φ‖) * ‖(y : C(K, ℂ))‖
          ring
  let Λ₀ : StrongDual ℂ S := Λlin.mkContinuous (C * ‖φ‖) hΛ_bound
  obtain ⟨νK, hνK_ext, _⟩ := exists_extension_norm_eq S Λ₀
  have hνK_char : ∀ k : ℕ, νK (χ k) = fVal k := by
    intro k
    let xk : S := ⟨χ k, Submodule.subset_span ⟨k, rfl⟩⟩
    have hx_eq : νK (χ k) = Λ₀ xk := hνK_ext xk
    rw [hx_eq]
    change Λlin xk = fVal k
    dsimp only [Λlin, LinearMap.comp_apply]
    rw [hli.repr_eq_single k xk rfl, Finsupp.linearCombination_single, one_smul]
  let ρ : Measure Circle := (ComplexRadon.totalVariationMeasure νK).map Subtype.val
  have hρ_finite : IsFiniteMeasure ρ :=
    Measure.isFiniteMeasure_map (ComplexRadon.totalVariationMeasure νK) Subtype.val
  let h : Circle → ℂ := fun w ↦ if hw : w ∈ K then ComplexRadon.rnPhase νK ⟨w, hw⟩ else 0
  have hm_emb : MeasurableEmbedding (Subtype.val : K → Circle) :=
    MeasurableEmbedding.subtype_coe hK_closed.measurableSet
  have hh_meas : Measurable h := by
    intro s hs
    have hpre : h ⁻¹' s =
        (Subtype.val '' (ComplexRadon.rnPhase νK ⁻¹' s)) ∪
          (if (0 : ℂ) ∈ s then Kᶜ else ∅) := by
      ext w
      by_cases hw : w ∈ K
      · simp [h, hw]
      · simp [h, hw]
    rw [hpre]
    refine (hm_emb.measurableSet_image.mpr ((ComplexRadon.measurable_rnPhase νK) hs)).union ?_
    split_ifs
    · exact hK_closed.measurableSet.compl
    · exact MeasurableSet.empty
  have hh_int : Integrable h ρ := by
    rw [integrable_map_measure hh_meas.aestronglyMeasurable
      continuous_subtype_val.measurable.aemeasurable]
    have hcomp : h ∘ (Subtype.val : K → Circle) = ComplexRadon.rnPhase νK := by
      ext x
      simp [h, x.2]
    rw [hcomp]
    exact ComplexRadon.integrable_rnPhase νK
  let ν : StrongDual ℂ C(Circle, ℂ) := ComplexRadon.ofDensity ρ h hh_int
  refine ⟨ν, ?_, ?_⟩
  · rw [ComplexRadon.totalVariationMeasure_ofDensity_eq ρ hh_int,
      MeasureTheory.withDensity_apply_eq_zero hh_meas.eNorm]
    have hempty : {w : Circle | ‖h w‖ₑ ≠ 0} ∩ Uᶜ = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hw_ne hwU
      apply hw_ne
      have hwK : w ∉ K := fun hwK ↦ hwU (hKU hwK)
      simp [h, hwK]
    rw [hempty, measure_empty]
  · intro k
    let γk := Circle.pontryaginDualMulEquivInt.symm
      (Multiplicative.ofAdd (Nat.factorial (k + 1) : ℤ))
    rw [fourierStieltjes_apply, ComplexRadon.ofDensity_apply]
    have hcongr_circle :
        (fun w : Circle ↦ PontryaginDual.toContinuousMapℂ γk⁻¹ w * h w) =
          fun w : Circle ↦ (w : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) * h w := by
      ext w
      rw [toContinuousMapℂ_inv_char_apply]
    rw [hcongr_circle]
    have hmeas_fn :
        AEStronglyMeasurable
          (fun w : Circle ↦ (w : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) * h w) ρ := by
      have hcont : Continuous fun w : Circle ↦ (w : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) := by
        have heq : (fun w : Circle ↦ (w : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ))) =
            fun w : Circle ↦ ((w⁻¹ : Circle) : ℂ) ^ Nat.factorial (k + 1) := by
          ext w
          rw [Circle.coe_inv, inv_pow, zpow_neg, zpow_natCast]
        rw [heq]
        exact (continuous_circle_coe.comp continuous_inv).pow _
      exact hcont.aestronglyMeasurable.mul hh_meas.aestronglyMeasurable
    rw [integral_map continuous_subtype_val.measurable.aemeasurable hmeas_fn]
    have hcongr_K :
        (fun x : K ↦ (x.1 : ℂ) ^ (-(Nat.factorial (k + 1) : ℤ)) * h x.1) =
          fun x : K ↦ χ k x * ComplexRadon.rnPhase νK x := by
      ext x
      simp [χ, arcChar_apply, h, x.2]
    rw [hcongr_K, ← ComplexRadon.apply_eq_integral_rnPhase νK (χ k), hνK_char k]

/-! ### Main zero harmonic density theorem -/

/-- The shifted factorial sequence `k ↦ (k + 1)!` has zero harmonic density on `Circle`. -/
theorem factorial_hasZeroHarmonicDensity :
    HasZeroHarmonicDensity (fun k : ℕ ↦ Nat.factorial (k + 1)) := by
  rw [hasZeroHarmonicDensity_def]
  intro U hU hUne φ
  exact exists_concentrated_radon_interpolator hU hUne φ

end

end Papers.arxiv_2608_17197
