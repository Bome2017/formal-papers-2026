/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, P. D. Johnson, R. N.
   Mohapatra, David Guinovart, "Jensen-type inequalities on pairs of measure spaces and their
   applications", arXiv:2609.14359, https://arxiv.org/abs/2609.14359. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Fejér Kernel on `ℝ / 2πℤ`

This module defines the `N`-th Fejér kernel `fejerKernel` on `AddCircle (2 * Real.pi)` and proves
its basic analytic properties needed in Section 2.2 of Shankhadeep Mondal, P. D. Johnson, R. N.
Mohapatra, and David Guinovart, *Jensen-type inequalities on pairs of measure spaces and their
applications* (`arXiv:2609.14359`):

1. **Positivity, boundedness, and continuity**: `fejerKernel_nonneg`, `fejerKernel_le`, and
   `continuous_fejerKernel`.
2. **Cosine-polynomial expansion**: `fejerKernel_eq_sum`.
3. **Haar probability normalization and translation invariance**: `integral_fejerKernel` and
   `integral_fejerKernel_sub`.

## Main declarations

* `Papers.arxiv_2609_14359.fejerKernel`, `Papers.arxiv_2609_14359.fejerKernel_def`
* `Papers.arxiv_2609_14359.fejerKernel_nonneg`, `Papers.arxiv_2609_14359.fejerKernel_le`,
  `Papers.arxiv_2609_14359.continuous_fejerKernel`
* `Papers.arxiv_2609_14359.fejerKernel_eq_sum`
* `Papers.arxiv_2609_14359.integral_fejerKernel`,
  `Papers.arxiv_2609_14359.integral_fejerKernel_sub`

## Source correspondence (`jensen.tex`, `arXiv:2609.14359`)

* Section 2.2 (`jensen.tex:358-408`): `fejerKernel`, `fejerKernel_nonneg`,
  `integral_fejerKernel`, `integral_fejerKernel_sub`.
-/

namespace Papers.arxiv_2609_14359

public section

noncomputable section

open MeasureTheory Filter Function Set AddCircle
open scoped BigOperators ENNReal

section FejerKernel

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- Character subtraction formula `e_k(θ - φ) = e_k(θ) * conj(e_k(φ))` on `ℝ / 2πℤ`. -/
lemma fourier_sub_arg (k : ℤ) (θ φ : AddCircle (2 * Real.pi)) :
    fourier (T := 2 * Real.pi) k (θ - φ) =
      fourier (T := 2 * Real.pi) k θ *
        starRingEnd ℂ (fourier (T := 2 * Real.pi) k φ) := by
  rw [sub_eq_add_neg, fourier_apply, smul_add, toCircle_add, Circle.coe_mul,
    ← fourier_apply, smul_neg, ← neg_smul, ← fourier_apply, fourier_neg]

/-- Haar integral of the `k`-th Fourier character on `ℝ / 2πℤ`. -/
lemma integral_fourier (k : ℤ) :
    ∫ θ : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) k θ ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) k) 0
  rw [fourierCoeff] at h
  simp only [neg_zero, fourier_zero, one_smul] at h
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Haar integrability of the `k`-th Fourier character on `ℝ / 2πℤ`. -/
lemma integrable_fourier (k : ℤ) :
    Integrable (fun θ : AddCircle (2 * Real.pi) ↦ fourier (T := 2 * Real.pi) k θ)
      AddCircle.haarAddCircle :=
  (map_continuous (fourier (T := 2 * Real.pi) k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Haar integral of the real part of the `k`-th Fourier character on `ℝ / 2πℤ`. -/
lemma integral_fourier_re (k : ℤ) :
    ∫ θ : AddCircle (2 * Real.pi),
      (fourier (T := 2 * Real.pi) k θ).re ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  have h : (∫ θ : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) k θ
      ∂AddCircle.haarAddCircle).re =
      ∫ θ : AddCircle (2 * Real.pi), (fourier (T := 2 * Real.pi) k θ).re
        ∂AddCircle.haarAddCircle := by
    simpa using (Complex.reCLM.integral_comp_comm (integrable_fourier k)).symm
  rw [← h, integral_fourier]
  split_ifs <;> simp

/-- Haar integral of the imaginary part of the `k`-th Fourier character on `ℝ / 2πℤ`. -/
lemma integral_fourier_im (k : ℤ) :
    ∫ θ : AddCircle (2 * Real.pi),
      (fourier (T := 2 * Real.pi) k θ).im ∂AddCircle.haarAddCircle = 0 := by
  have h : (∫ θ : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) k θ
      ∂AddCircle.haarAddCircle).im =
      ∫ θ : AddCircle (2 * Real.pi), (fourier (T := 2 * Real.pi) k θ).im
        ∂AddCircle.haarAddCircle := by
    simpa using (Complex.imCLM.integral_comp_comm (integrable_fourier k)).symm
  rw [← h, integral_fourier]
  split_ifs <;> simp

/-- Haar integrability of `(fourier k ·).re` on `ℝ / 2πℤ`. -/
lemma integrable_fourier_re (k : ℤ) :
    Integrable (fun θ : AddCircle (2 * Real.pi) ↦ (fourier (T := 2 * Real.pi) k θ).re)
      AddCircle.haarAddCircle :=
  (Complex.continuous_re.comp (map_continuous (fourier (T := 2 * Real.pi) k)))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar integrability of `(fourier k ·).im` on `ℝ / 2πℤ`. -/
lemma integrable_fourier_im (k : ℤ) :
    Integrable (fun θ : AddCircle (2 * Real.pi) ↦ (fourier (T := 2 * Real.pi) k θ).im)
      AddCircle.haarAddCircle :=
  (Complex.continuous_im.comp (map_continuous (fourier (T := 2 * Real.pi) k)))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Finite-sum integrability on `ℝ / 2πℤ`. -/
lemma integrable_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (2 * Real.pi) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) AddCircle.haarAddCircle) :
    Integrable (fun θ : AddCircle (2 * Real.pi) ↦ ∑ i ∈ s, f i θ)
      AddCircle.haarAddCircle := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hf
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of the Haar integral over finite sums on `ℝ / 2πℤ`. -/
lemma integral_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (2 * Real.pi) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) AddCircle.haarAddCircle) :
    ∫ θ : AddCircle (2 * Real.pi), ∑ i ∈ s, f i θ ∂AddCircle.haarAddCircle =
      ∑ i ∈ s, ∫ θ : AddCircle (2 * Real.pi), f i θ ∂AddCircle.haarAddCircle := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hf
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Product-to-sum identity for products of cosines on `ℝ / 2πℤ`. -/
lemma fourier_re_mul_re (m k : ℤ) (θ : AddCircle (2 * Real.pi)) :
    (fourier (T := 2 * Real.pi) m θ).re * (fourier (T := 2 * Real.pi) k θ).re =
      ((fourier (T := 2 * Real.pi) (m + k) θ).re +
        (fourier (T := 2 * Real.pi) (m - k) θ).re +
        (fourier (T := 2 * Real.pi) (-m + k) θ).re +
        (fourier (T := 2 * Real.pi) (-m - k) θ).re) / 4 := by
  have h1 : (fourier (T := 2 * Real.pi) m θ).re =
      ((fourier (T := 2 * Real.pi) m θ + fourier (T := 2 * Real.pi) (-m) θ).re) / 2 := by
    rw [fourier_neg]; simp
  have h2 : (fourier (T := 2 * Real.pi) k θ).re =
      ((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re) / 2 := by
    rw [fourier_neg]; simp
  have hmul :
      (fourier (T := 2 * Real.pi) m θ + fourier (T := 2 * Real.pi) (-m) θ) *
        (fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ) =
      fourier (T := 2 * Real.pi) (m + k) θ + fourier (T := 2 * Real.pi) (m - k) θ +
        fourier (T := 2 * Real.pi) (-m + k) θ + fourier (T := 2 * Real.pi) (-m - k) θ := by
    simp only [sub_eq_add_neg, fourier_add]; ring
  have hre :
      ((fourier (T := 2 * Real.pi) m θ + fourier (T := 2 * Real.pi) (-m) θ).re) *
        ((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re) =
      ((fourier (T := 2 * Real.pi) m θ + fourier (T := 2 * Real.pi) (-m) θ) *
        (fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ)).re := by
    rw [fourier_neg, fourier_neg]; simp [Complex.mul_re]
  rw [h1, h2]
  have hdiv : (((fourier (T := 2 * Real.pi) m θ + fourier (T := 2 * Real.pi) (-m) θ).re) / 2) *
      (((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re) / 2) =
      (((fourier (T := 2 * Real.pi) m θ + fourier (T := 2 * Real.pi) (-m) θ).re) *
        ((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re)) / 4 := by
    ring
  rw [hdiv, hre, hmul]
  simp only [Complex.add_re]

/-- Product-to-sum identity for products of sine and cosine on `ℝ / 2πℤ`. -/
lemma fourier_im_mul_re (m k : ℤ) (θ : AddCircle (2 * Real.pi)) :
    (fourier (T := 2 * Real.pi) m θ).im * (fourier (T := 2 * Real.pi) k θ).re =
      ((fourier (T := 2 * Real.pi) (m + k) θ).im +
        (fourier (T := 2 * Real.pi) (m - k) θ).im -
        (fourier (T := 2 * Real.pi) (-m + k) θ).im -
        (fourier (T := 2 * Real.pi) (-m - k) θ).im) / 4 := by
  have h1 : (fourier (T := 2 * Real.pi) m θ).im =
      ((fourier (T := 2 * Real.pi) m θ - fourier (T := 2 * Real.pi) (-m) θ).im) / 2 := by
    rw [fourier_neg]; simp
  have h2 : (fourier (T := 2 * Real.pi) k θ).re =
      ((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re) / 2 := by
    rw [fourier_neg]; simp
  have hmul :
      (fourier (T := 2 * Real.pi) m θ - fourier (T := 2 * Real.pi) (-m) θ) *
        (fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ) =
      fourier (T := 2 * Real.pi) (m + k) θ + fourier (T := 2 * Real.pi) (m - k) θ -
        fourier (T := 2 * Real.pi) (-m + k) θ - fourier (T := 2 * Real.pi) (-m - k) θ := by
    simp only [sub_eq_add_neg, fourier_add]; ring
  have him :
      ((fourier (T := 2 * Real.pi) m θ - fourier (T := 2 * Real.pi) (-m) θ).im) *
        ((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re) =
      ((fourier (T := 2 * Real.pi) m θ - fourier (T := 2 * Real.pi) (-m) θ) *
        (fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ)).im := by
    rw [fourier_neg, fourier_neg]; simp [Complex.mul_im]
  rw [h1, h2]
  have hdiv : (((fourier (T := 2 * Real.pi) m θ - fourier (T := 2 * Real.pi) (-m) θ).im) / 2) *
      (((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re) / 2) =
      (((fourier (T := 2 * Real.pi) m θ - fourier (T := 2 * Real.pi) (-m) θ).im) *
        ((fourier (T := 2 * Real.pi) k θ + fourier (T := 2 * Real.pi) (-k) θ).re)) / 4 := by
    ring
  rw [hdiv, him, hmul]
  simp only [Complex.add_im, Complex.sub_im]

/-- Orthogonality of positive cosine modes on `ℝ / 2πℤ`. -/
lemma integral_fourier_re_mul_re {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ θ : AddCircle (2 * Real.pi),
      (fourier (T := 2 * Real.pi) (m : ℤ) θ).re * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re
        ∂AddCircle.haarAddCircle = if m = k then 1 / 2 else 0 := by
  simp_rw [fourier_re_mul_re]
  rw [integral_div]
  have h1 := integrable_fourier_re ((m : ℤ) + (k : ℤ))
  have h2 := integrable_fourier_re ((m : ℤ) - (k : ℤ))
  have h3 := integrable_fourier_re (-(m : ℤ) + (k : ℤ))
  have h4 := integrable_fourier_re (-(m : ℤ) - (k : ℤ))
  have h12 : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) ((m : ℤ) + (k : ℤ)) θ).re +
        (fourier (T := 2 * Real.pi) ((m : ℤ) - (k : ℤ)) θ).re) AddCircle.haarAddCircle :=
    h1.add h2
  have h123 : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) ((m : ℤ) + (k : ℤ)) θ).re +
        (fourier (T := 2 * Real.pi) ((m : ℤ) - (k : ℤ)) θ).re +
        (fourier (T := 2 * Real.pi) (-(m : ℤ) + (k : ℤ)) θ).re) AddCircle.haarAddCircle :=
    h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_fourier_re, integral_fourier_re, integral_fourier_re, integral_fourier_re]
  have hmk1 : (m : ℤ) + (k : ℤ) ≠ 0 := by omega
  have hmk4 : -(m : ℤ) - (k : ℤ) ≠ 0 := by omega
  simp only [hmk1, hmk4, ↓reduceIte]
  by_cases hmk : m = k
  · subst hmk; simp; norm_num
  · have h20 : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
    have h30 : -(m : ℤ) + (k : ℤ) ≠ 0 := by omega
    simp [hmk, h20, h30]

/-- Orthogonality of sine and cosine modes on `ℝ / 2πℤ`. -/
lemma integral_fourier_im_mul_re (m k : ℕ) :
    ∫ θ : AddCircle (2 * Real.pi),
      (fourier (T := 2 * Real.pi) (m : ℤ) θ).im * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re
        ∂AddCircle.haarAddCircle = 0 := by
  simp_rw [fourier_im_mul_re]
  rw [integral_div]
  have h1 := integrable_fourier_im ((m : ℤ) + (k : ℤ))
  have h2 := integrable_fourier_im ((m : ℤ) - (k : ℤ))
  have h3 := integrable_fourier_im (-(m : ℤ) + (k : ℤ))
  have h4 := integrable_fourier_im (-(m : ℤ) - (k : ℤ))
  have h12 : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) ((m : ℤ) + (k : ℤ)) θ).im +
        (fourier (T := 2 * Real.pi) ((m : ℤ) - (k : ℤ)) θ).im) AddCircle.haarAddCircle :=
    h1.add h2
  have h123 : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      (fourier (T := 2 * Real.pi) ((m : ℤ) + (k : ℤ)) θ).im +
        (fourier (T := 2 * Real.pi) ((m : ℤ) - (k : ℤ)) θ).im -
        (fourier (T := 2 * Real.pi) (-(m : ℤ) + (k : ℤ)) θ).im) AddCircle.haarAddCircle :=
    h12.sub h3
  rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2,
    integral_fourier_im, integral_fourier_im, integral_fourier_im, integral_fourier_im]
  ring

/-- The `N`-th Fejér kernel `F_N(θ) = (N + 1)⁻¹ ‖∑_{n=0}^N e^{i n θ}‖²` on `ℝ / 2πℤ`. -/
@[expose] def fejerKernel (N : ℕ) (θ : AddCircle (2 * Real.pi)) : ℝ :=
  ((N + 1 : ℝ))⁻¹ *
    ‖∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ‖ ^ 2

lemma fejerKernel_def (N : ℕ) (θ : AddCircle (2 * Real.pi)) :
    fejerKernel N θ = ((N + 1 : ℝ))⁻¹ *
      ‖∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ‖ ^ 2 :=
  rfl

/-- Nonnegativity `0 ≤ F_N(θ)` of the Fejér kernel. -/
theorem fejerKernel_nonneg (N : ℕ) (θ : AddCircle (2 * Real.pi)) :
    0 ≤ fejerKernel N θ := by
  rw [fejerKernel_def]
  positivity

/-- Upper bound `F_N(θ) ≤ N + 1` on the Fejér kernel. -/
theorem fejerKernel_le (N : ℕ) (θ : AddCircle (2 * Real.pi)) :
    fejerKernel N θ ≤ (N + 1 : ℝ) := by
  rw [fejerKernel_def]
  have hnorm : ‖∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ‖ ≤
      (N + 1 : ℝ) := by
    calc ‖∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ‖
        ≤ ∑ n ∈ Finset.range (N + 1), ‖fourier (T := 2 * Real.pi) (n : ℤ) θ‖ :=
          norm_sum_le _ _
      _ = ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [fourier_apply]; exact Circle.norm_coe _
      _ = (N + 1 : ℝ) := by simp
  have hsq : ‖∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ‖ ^ 2 ≤
      (N + 1 : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ)]
  calc ((N + 1 : ℝ))⁻¹ *
        ‖∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ‖ ^ 2
      ≤ ((N + 1 : ℝ))⁻¹ * (N + 1 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (N + 1 : ℝ) := by
        have hpos : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hpos]

/-- Continuity of the `N`-th Fejér kernel on `ℝ / 2πℤ`. -/
theorem continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  rw [show fejerKernel N = fun θ ↦ ((N + 1 : ℝ))⁻¹ *
      ‖∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ‖ ^ 2 from
    funext (fejerKernel_def N)]
  have hsum : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      ∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ) := by
    induction N + 1 with
    | zero => simpa using continuous_const
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (map_continuous (fourier (T := 2 * Real.pi) (M : ℤ)))
  exact continuous_const.mul (hsum.norm.pow 2)

/-- Trigonometric cosine-polynomial expansion of the Fejér kernel:
`F_N(θ) = 1 + 2 ∑_{k=1}^N (1 - k / (N + 1)) Re(e^{i k θ})`. -/
theorem fejerKernel_eq_sum (N : ℕ) (θ : AddCircle (2 * Real.pi)) :
    fejerKernel N θ = 1 + 2 * ∑ k ∈ Finset.Icc 1 N,
      (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re := by
  rw [fejerKernel_def]
  set S : ℂ := ∑ n ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (n : ℤ) θ
  have hS_sq : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hprod : (S * starRingEnd ℂ S).re =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (fourier (T := 2 * Real.pi) ((n : ℤ) - (m : ℤ)) θ).re := by
    have hconj : starRingEnd ℂ S =
        ∑ m ∈ Finset.range (N + 1), fourier (T := 2 * Real.pi) (-(m : ℤ)) θ := by
      simp only [S, map_sum, fourier_neg]
    rw [hconj, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sub_eq_add_neg, fourier_add]
  have hsplit : ∀ n ∈ Finset.range (N + 1), ∀ m ∈ Finset.range (N + 1),
      (fourier (T := 2 * Real.pi) ((n : ℤ) - (m : ℤ)) θ).re =
      (if n = m then (1 : ℝ) else 0) +
        ∑ k ∈ Finset.Icc 1 N,
          ((if n = m + k then (1 : ℝ) else 0) + (if m = n + k then (1 : ℝ) else 0)) *
            (fourier (T := 2 * Real.pi) (k : ℤ) θ).re := by
    intro n hn m hm
    rw [Finset.mem_range] at hn hm
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · set k := m - n
      have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdiff : (n : ℤ) - (m : ℤ) = -(k : ℤ) := by omega
      have hre_neg : (fourier (T := 2 * Real.pi) (-(k : ℤ)) θ).re =
          (fourier (T := 2 * Real.pi) (k : ℤ) θ).re := by
        rw [fourier_neg, Complex.conj_re]
      rw [hdiff, hre_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]
      rw [Finset.sum_eq_single k]
      · have hm_eq : m = n + k := by omega
        have hn_ne : n ≠ n + k + k := by omega
        simp [hm_eq, hn_ne]
      · intro b _ hbk
        have h1 : n ≠ m + b := by omega
        have h2 : m ≠ n + b := by omega
        simp [h1, h2]
      · intro hk_not; exact absurd hk_mem hk_not
    · simp only [sub_self, fourier_zero, Complex.one_re, ↓reduceIte]
      have hzero : ∑ k ∈ Finset.Icc 1 N,
          ((if n = n + k then (1 : ℝ) else 0) + (if n = n + k then (1 : ℝ) else 0)) *
            (fourier (T := 2 * Real.pi) (k : ℤ) θ).re = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).1
          simp [show k ≠ 0 by omega]
      rw [hzero, add_zero]
    · set k := n - m
      have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdiff : (n : ℤ) - (m : ℤ) = (k : ℤ) := by omega
      rw [hdiff, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add]
      rw [Finset.sum_eq_single k]
      · have hn_eq : n = m + k := by omega
        have hm_ne : m ≠ m + k + k := by omega
        simp [hn_eq, hm_ne]
      · intro b _ hbk
        have h1 : n ≠ m + b := by omega
        have h2 : m ≠ n + b := by omega
        simp [h1, h2]
      · intro hk_not; exact absurd hk_mem hk_not
  have hoff : ∀ k ∈ Finset.Icc 1 N,
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (if n = m + k then (1 : ℝ) else 0) = ((N + 1 - k : ℕ) : ℝ) := by
    intro k hk
    have hk_le := (Finset.mem_Icc.mp hk).2
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range (N + 1),
        ∑ n ∈ Finset.range (N + 1), (if n = m + k then (1 : ℝ) else 0) =
          if m < N + 1 - k then (1 : ℝ) else 0 := by
      intro m _
      by_cases hm : m < N + 1 - k
      · rw [Finset.sum_eq_single (m + k)]
        · simp [hm]
        · intro n _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have h0 : ∑ n ∈ Finset.range (N + 1), (if n = m + k then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            have := Finset.mem_range.mp hn
            simp [show n ≠ m + k by omega]
        simp [hm, h0]
    rw [Finset.sum_congr rfl hinner]
    have hsplit_range : ∀ m ∈ Finset.range (N + 1),
        (if m < N + 1 - k then (1 : ℝ) else 0) =
          if m ∈ Finset.range (N + 1 - k) then (1 : ℝ) else 0 := by
      intro m _; simp [Finset.mem_range]
    rw [Finset.sum_congr rfl hsplit_range, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.range_mono (by omega))]
    simp
  have hdiag : ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
      (if n = m then (1 : ℝ) else 0) = (N + 1 : ℝ) := by
    have hinner : ∀ n ∈ Finset.range (N + 1),
        ∑ m ∈ Finset.range (N + 1), (if n = m then (1 : ℝ) else 0) = 1 := by
      intro n hn
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hn hnot
    rw [Finset.sum_congr rfl hinner]
    simp
  have hcount :
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (fourier (T := 2 * Real.pi) ((n : ℤ) - (m : ℤ)) θ).re =
      (N + 1 : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 N,
        ((N + 1 - k : ℕ) : ℝ) * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re := by
    rw [Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ hsplit n hn m hm]
    simp_rw [Finset.sum_add_distrib]
    rw [hdiag]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range (N + 1)) (t := Finset.Icc 1 N)]
    have hswap2 :
        ∑ x ∈ Finset.Icc 1 N, ∑ x_1 ∈ Finset.range (N + 1), ∑ x_2 ∈ Finset.range (N + 1),
          ((if x_2 = x_1 + x then (1 : ℝ) else 0) + (if x_1 = x_2 + x then (1 : ℝ) else 0)) *
            (fourier (T := 2 * Real.pi) (x : ℤ) θ).re =
        ∑ k ∈ Finset.Icc 1 N,
          (2 * ((N + 1 - k : ℕ) : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp_rw [← Finset.sum_mul, Finset.sum_add_distrib]
      have h1 : ∑ x ∈ Finset.range (N + 1), ∑ x_1 ∈ Finset.range (N + 1),
          (if x_1 = x + k then (1 : ℝ) else 0) = ((N + 1 - k : ℕ) : ℝ) := by
        rw [Finset.sum_comm]; exact hoff k hk
      rw [h1, hoff k hk, ← two_mul]
    rw [hswap2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hS_sq, hprod, hcount]
  have hpos : (N + 1 : ℝ) ≠ 0 := by positivity
  rw [mul_add, inv_mul_cancel₀ hpos, ← mul_assoc, mul_comm ((N + 1 : ℝ)⁻¹) 2, mul_assoc,
    Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hcast : ((N + 1 - k : ℕ) : ℝ) = (N + 1 : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, hcast]
  congr 1
  field_simp [hpos]

/-- Normalization `∫ F_N(θ) dm(θ) = 1` of the Fejér kernel with respect to Haar probability
measure on `ℝ / 2πℤ`. -/
theorem integral_fejerKernel (N : ℕ) :
    ∫ θ : AddCircle (2 * Real.pi), fejerKernel N θ ∂AddCircle.haarAddCircle = 1 := by
  simp_rw [fejerKernel_eq_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦
        (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re)
        AddCircle.haarAddCircle :=
    fun k _ ↦ (integrable_fourier_re (k : ℤ)).const_mul _
  have hsum_int : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      ∑ k ∈ Finset.Icc 1 N,
        (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re)
      AddCircle.haarAddCircle :=
    integrable_sum_finset (Finset.Icc 1 N) _ hterm
  rw [integral_add (integrable_const _) (hsum_int.const_mul 2), integral_const]
  simp only [probReal_univ, one_smul, integral_const_mul]
  rw [integral_sum_finset _ _ hterm]
  have hzero : ∑ k ∈ Finset.Icc 1 N,
      ∫ θ : AddCircle (2 * Real.pi),
        (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) θ).re
          ∂AddCircle.haarAddCircle = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [integral_const_mul, integral_fourier_re]
    simp [show k ≠ 0 by omega]
  rw [hzero, mul_zero, add_zero]

/-- Translation-invariant normalization `∫ F_N(θ - φ) dm(θ) = 1` for every `φ ∈ ℝ / 2πℤ`. -/
theorem integral_fejerKernel_sub (N : ℕ) (φ : AddCircle (2 * Real.pi)) :
    ∫ θ : AddCircle (2 * Real.pi), fejerKernel N (θ - φ) ∂AddCircle.haarAddCircle = 1 := by
  simp_rw [fejerKernel_eq_sum]
  have hre_sub : ∀ (k : ℤ) (θ : AddCircle (2 * Real.pi)),
      (fourier (T := 2 * Real.pi) k (θ - φ)).re =
      (fourier (T := 2 * Real.pi) k θ).re * (fourier (T := 2 * Real.pi) k φ).re +
        (fourier (T := 2 * Real.pi) k θ).im * (fourier (T := 2 * Real.pi) k φ).im := by
    intro k θ; rw [fourier_sub_arg]; simp [Complex.mul_re]
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      Integrable (fun θ : AddCircle (2 * Real.pi) ↦
        (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) (θ - φ)).re)
        AddCircle.haarAddCircle := by
    intro k _
    simp_rw [hre_sub (k : ℤ)]
    exact (((integrable_fourier_re (k : ℤ)).mul_const _).add
      ((integrable_fourier_im (k : ℤ)).mul_const _)).const_mul _
  have hsum_int : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      ∑ k ∈ Finset.Icc 1 N,
        (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) (θ - φ)).re)
      AddCircle.haarAddCircle :=
    integrable_sum_finset (Finset.Icc 1 N) _ hterm
  rw [integral_add (integrable_const _) (hsum_int.const_mul 2), integral_const]
  simp only [probReal_univ, one_smul, integral_const_mul]
  rw [integral_sum_finset _ _ hterm]
  have hzero : ∑ k ∈ Finset.Icc 1 N,
      ∫ θ : AddCircle (2 * Real.pi),
        (1 - (k : ℝ) / (N + 1 : ℝ)) * (fourier (T := 2 * Real.pi) (k : ℤ) (θ - φ)).re
          ∂AddCircle.haarAddCircle = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp_rw [hre_sub (k : ℤ)]
    rw [integral_const_mul,
      integral_add ((integrable_fourier_re (k : ℤ)).mul_const _)
        ((integrable_fourier_im (k : ℤ)).mul_const _),
      integral_mul_const, integral_mul_const, integral_fourier_re, integral_fourier_im]
    simp [show k ≠ 0 by omega]
  rw [hzero, mul_zero, add_zero]

end FejerKernel

end

end

end Papers.arxiv_2609_14359
