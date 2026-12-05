module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe S. Abril-Bermúdez, David N. Fisher,
   Jean-Baptiste Gramain, Francisco J. Pérez-Reche, "Environment-Driven Emergence of
   Higher-Order Collective Behavior", arXiv:2602.15256 (v1), https://arxiv.org/abs/2602.15256v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15256.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Interacting Fokker–Planck Solution, Covariance Positivity, and Correlations

Formalization of Appendix B of Felipe S. Abril-Bermúdez, David N. Fisher, Jean-Baptiste Gramain,
and Francisco J. Pérez-Reche, *Environment-Driven Emergence of Higher-Order Collective Behavior*
(`arXiv:2602.15256v1`, `main.tex` Eqs. (1)–(5) and `SM` Appendix B Eqs. (B1)–(B11)).

## Main results

* `diffusionMatrix_apply`, `diffusionMatrix_isSymm`, `diffusionMatrix_posSemidef`: entrywise
  formula `D_{kl}(t) = δ_{kl} θ_k θ_l + f_k(t) f_l(t)`, symmetry, and positive semidefiniteness
  of `D(t) = F(t) F(t)ᵀ` (`SM` Eq. (B3)).
* `gaussianCov_isSymm`, `gaussianCov_posSemidef`, `gaussianCov_posDef_of_theta_pos`,
  `gaussianCov_posDef_of_one_theta_zero`: symmetry, positive semidefiniteness, and positive
  definiteness of the Gaussian covariance matrix `C(t)` (`main.tex` Eq. (5), `SM` Eq. (B9)).
* `corrCoeff_gaussianCov_mem_Icc`, `corrCoeff_gaussianCov_eq_normCovIntegral`: Cauchy–Schwarz
  bounds `ρ_{kl}(t) ∈ [-1, 1]` and normalized integral formula (`SM` Eqs. (B10)–(B11)).
* `hasDerivAt_cumulantGenFn`, `charFun_multivariateGaussian_eq_cumulantGenFn`: time derivative of
  `K(p, t)` and characteristic function of `𝒩(M(t), C(t))` (`SM` Eqs. (B5)–(B6)).
* `multivariateGaussianPDFReal_satisfies_fokkerPlanck`: time and second space differentiability
  of `TauCeti.Probability.multivariateGaussianPDFReal` and the 3D Fokker–Planck PDE (`SM` Eq. (B4)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_15256

open MeasureTheory ProbabilityTheory Real
open scoped Matrix RealInnerProductSpace

/-! ### Diffusion Matrix Properties -/

/-- Entrywise formula `D_{kl}(t) = δ_{kl} θ_k θ_l + f_k(t) f_l(t)` for the diffusion matrix
`D(t) = F(t) F(t)ᵀ` (`SM` Eq. (B3)). -/
@[simp]
theorem diffusionMatrix_apply (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) (k l : Fin 3) :
    (diffusionMatrix θ f t) k l = (if k = l then θ k * θ l else 0) + f k t * f l t := by
  rw [diffusionMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.transpose_apply, noiseMatrix_apply_zero]
  have h1 : noiseMatrix θ f t k 1 * noiseMatrix θ f t l 1 =
      (if k = 0 then θ 0 else 0) * (if l = 0 then θ 0 else 0) := by
    simpa only [Fin.succ_zero_eq_one] using
      congrArg₂ (· * ·) (noiseMatrix_apply_succ θ f t k 0) (noiseMatrix_apply_succ θ f t l 0)
  have h2 : noiseMatrix θ f t k 2 * noiseMatrix θ f t l 2 =
      (if k = 1 then θ 1 else 0) * (if l = 1 then θ 1 else 0) := by
    simpa only [Fin.succ_one_eq_two] using
      congrArg₂ (· * ·) (noiseMatrix_apply_succ θ f t k 1) (noiseMatrix_apply_succ θ f t l 1)
  have h3 : noiseMatrix θ f t k 3 * noiseMatrix θ f t l 3 =
      (if k = 2 then θ 2 else 0) * (if l = 2 then θ 2 else 0) :=
    congrArg₂ (· * ·) (noiseMatrix_apply_succ θ f t k 2) (noiseMatrix_apply_succ θ f t l 2)
  rw [h1, h2, h3]
  fin_cases k <;> fin_cases l <;> simp <;> ring

/-- The diffusion matrix `D(t) = F(t) F(t)ᵀ` is symmetric (`SM` Eq. (B3)). -/
theorem diffusionMatrix_isSymm (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) :
    (diffusionMatrix θ f t).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, diffusionMatrix_apply]
  fin_cases k <;> fin_cases l <;> simp [mul_comm]

/-- The diffusion matrix `D(t) = F(t) F(t)ᵀ` is positive semidefinite (`SM` Eq. (B3)). -/
theorem diffusionMatrix_posSemidef (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t : ℝ) :
    (diffusionMatrix θ f t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial (diffusionMatrix θ f t)).trans
    (diffusionMatrix_isSymm θ f t), fun x ↦ ?_⟩
  rw [diffusionMatrix_def, star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]
  exact dotProduct_self_star_nonneg ((noiseMatrix θ f t)ᵀ *ᵥ x)

/-! ### Gaussian Covariance Matrix Symmetry, Positive Semidefiniteness, and Positive Definiteness -/

/-- The non-interacting Gaussian covariance matrix `C(t)` is symmetric (`main.tex` Eq. (5),
`SM` Eq. (B9)). -/
theorem gaussianCov_isSymm (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ) :
    (gaussianCov θ f t₀ t).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, gaussianCov_apply]
  have h1 : (if l = k then θ l * θ k * (t - t₀) else 0) =
      if k = l then θ k * θ l * (t - t₀) else 0 := by
    fin_cases k <;> fin_cases l <;> simp [mul_comm]
  have h2 : (∫ τ in t₀..t, f l τ * f k τ) = ∫ τ in t₀..t, f k τ * f l τ :=
    intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [h1, h2]

private lemma gaussianCov_quadForm (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ}
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2)) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (gaussianCov θ f t₀ t) *ᵥ x =
      (∑ k : Fin 3, (θ k * x k) ^ 2) * (t - t₀) +
        ∫ τ in t₀..t, (∑ k : Fin 3, x k * f k τ) ^ 2 := by
  have hcont : ∀ k : Fin 3, Continuous (f k) := fun k ↦ by fin_cases k <;> assumption
  have hint : ∀ k l : Fin 3,
      IntervalIntegrable (fun τ ↦ x k * (f k τ * f l τ) * x l) volume t₀ t := fun k l ↦
    ((continuous_const.mul ((hcont k).mul (hcont l))).mul continuous_const).intervalIntegrable t₀ t
  rw [star_trivial, dotProduct]
  simp only [Matrix.mulVec, dotProduct, gaussianCov_apply, add_mul, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]; ring
  · have hswap :
        (∑ k : Fin 3, ∑ l : Fin 3, x k * (∫ τ in t₀..t, f k τ * f l τ) * x l) =
          ∫ τ in t₀..t, ∑ k : Fin 3, ∑ l : Fin 3, x k * (f k τ * f l τ) * x l := by
      have h1 : ∀ k l : Fin 3, x k * (∫ τ in t₀..t, f k τ * f l τ) * x l =
          ∫ τ in t₀..t, x k * (f k τ * f l τ) * x l := fun k l ↦ by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      simp_rw [h1, Fin.sum_univ_three, ← intervalIntegral.integral_add (hint _ 0) (hint _ 1),
        ← intervalIntegral.integral_add ((hint _ 0).add (hint _ 1)) (hint _ 2)]
      let hi : ∀ k : Fin 3, IntervalIntegrable
          (fun τ ↦ x k * (f k τ * f 0 τ) * x 0 + x k * (f k τ * f 1 τ) * x 1 +
            x k * (f k τ * f 2 τ) * x 2) volume t₀ t :=
        fun k ↦ ((hint k 0).add (hint k 1)).add (hint k 2)
      rw [← intervalIntegral.integral_add (hi 0) (hi 1),
        ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2)]
    simp only [mul_assoc] at hswap
    rw [hswap]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [Fin.sum_univ_three]; ring

/-- The non-interacting Gaussian covariance matrix `C(t)` is positive semidefinite for `t₀ ≤ t`
and continuous shared-environment couplings `f` (`main.tex` Eq. (5), `SM` Eq. (B9)). -/
theorem gaussianCov_posSemidef (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2)) :
    (gaussianCov θ f t₀ t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial (gaussianCov θ f t₀ t)).trans
    (gaussianCov_isSymm θ f t₀ t), fun x ↦ ?_⟩
  rw [gaussianCov_quadForm θ f hf0 hf1 hf2 x]
  exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sub_nonneg.mpr ht))
    (intervalIntegral.integral_nonneg ht (fun _ _ ↦ sq_nonneg _))

/-- When `t₀ < t`, `f` is continuous, and all local noise couplings `θ_k` are strictly positive,
the non-interacting covariance matrix `C(t)` is positive definite (`SM` Eq. (B9)). -/
theorem gaussianCov_posDef_of_theta_pos (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ}
    (ht : t₀ < t) (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (hθ : ∀ k : Fin 3, 0 < θ k) :
    (gaussianCov θ f t₀ t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial (gaussianCov θ f t₀ t)).trans
    (gaussianCov_isSymm θ f t₀ t), fun x hx ↦ ?_⟩
  rw [gaussianCov_quadForm θ f hf0 hf1 hf2 x]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ j : Fin 3, (θ j * x j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero (hθ k).ne' hk))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j * x j)) (Finset.mem_univ k))
  have hint_nonneg : 0 ≤ ∫ τ in t₀..t, (∑ j : Fin 3, x j * f j τ) ^ 2 :=
    intervalIntegral.integral_nonneg ht.le (fun _ _ ↦ sq_nonneg _)
  linarith [mul_pos hsum_pos (sub_pos.mpr ht)]

/-- When one local noise coupling vanishes (`θ 0 = 0`), the other two are strictly positive
(`0 < θ 1`, `0 < θ 2`), `t₀ < t`, and `∫_{t₀}^t f_0(τ)^2 dτ > 0`, the covariance matrix `C(t)`
remains positive definite (`main.tex` p. 3, `SM` Eq. (B9)). -/
theorem gaussianCov_posDef_of_one_theta_zero (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ}
    (ht : t₀ < t) (hθ0 : θ 0 = 0) (hθ1 : 0 < θ 1) (hθ2 : 0 < θ 2)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (hf0_int : 0 < ∫ τ in t₀..t, (f 0 τ) ^ 2) :
    (gaussianCov θ f t₀ t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.conjTranspose_eq_transpose_of_trivial (gaussianCov θ f t₀ t)).trans
    (gaussianCov_isSymm θ f t₀ t), fun x hx ↦ ?_⟩
  rw [gaussianCov_quadForm θ f hf0 hf1 hf2 x]
  have hint_nonneg : 0 ≤ ∫ τ in t₀..t, (∑ j : Fin 3, x j * f j τ) ^ 2 :=
    intervalIntegral.integral_nonneg ht.le (fun _ _ ↦ sq_nonneg _)
  by_cases hx1 : x 1 = 0
  · by_cases hx2 : x 2 = 0
    · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx <| by ext j; fin_cases j <;> simp [hx0, hx1, hx2]
      have hdiag_zero : (∑ j : Fin 3, (θ j * x j) ^ 2) * (t - t₀) = 0 := by
        simp [Fin.sum_univ_three, hθ0, hx1, hx2]
      have hint_eq :
          (∫ τ in t₀..t, (∑ j : Fin 3, x j * f j τ) ^ 2) =
            (x 0) ^ 2 * ∫ τ in t₀..t, (f 0 τ) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp only [Fin.sum_univ_three, hx1, hx2, zero_mul, add_zero]; ring
      have hint_pos : 0 < ∫ τ in t₀..t, (∑ j : Fin 3, x j * f j τ) ^ 2 := by
        rw [hint_eq]; exact mul_pos (sq_pos_of_ne_zero hx0) hf0_int
      linarith
    · have hsum_pos : 0 < ∑ j : Fin 3, (θ j * x j) ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero hθ2.ne' hx2))
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j * x j)) (Finset.mem_univ (2 : Fin 3)))
      linarith [mul_pos hsum_pos (sub_pos.mpr ht)]
  · have hsum_pos : 0 < ∑ j : Fin 3, (θ j * x j) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (mul_ne_zero hθ1.ne' hx1))
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (θ j * x j)) (Finset.mem_univ (1 : Fin 3)))
    linarith [mul_pos hsum_pos (sub_pos.mpr ht)]

/-! ### Pairwise Correlation Bounds and Normalized Covariance Integrals -/

private lemma gaussianCov_offDiag_sq_le (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ}
    (ht : t₀ ≤ t) (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (k l : Fin 3) :
    (gaussianCov θ f t₀ t k l) ^ 2 ≤ gaussianCov θ f t₀ t k k * gaussianCov θ f t₀ t l l := by
  by_cases hkl : k = l
  · subst hkl; exact le_of_eq (sq _)
  · set C := gaussianCov θ f t₀ t
    have hpsd := gaussianCov_posSemidef θ f ht hf0 hf1 hf2
    have h01 : C 1 0 = C 0 1 := congrFun (congrFun (gaussianCov_isSymm θ f t₀ t) 0) 1
    have h02 : C 2 0 = C 0 2 := congrFun (congrFun (gaussianCov_isSymm θ f t₀ t) 0) 2
    have h12 : C 2 1 = C 1 2 := congrFun (congrFun (gaussianCov_isSymm θ f t₀ t) 1) 2
    have hll_nonneg : 0 ≤ C l l := Matrix.PosSemidef.diag_nonneg (i := l) hpsd
    rcases eq_or_lt_of_le hll_nonneg with hll0 | hll_pos
    · let w : Fin 3 → ℝ :=
        fun j ↦ (if j = k then 2 * C k l else 0) - (if j = l then C k k + 1 else 0)
      have hw : 0 ≤ star w ⬝ᵥ C *ᵥ w := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 w
      have hw_eq : star w ⬝ᵥ C *ᵥ w = (C k k + 1) ^ 2 * C l l - 4 * C k l ^ 2 := by
        clear hll0; rw [star_trivial, dotProduct]; simp_rw [Matrix.mulVec, dotProduct]
        fin_cases k <;> fin_cases l <;> simp_all [Fin.sum_univ_three, w] <;> ring
      rw [hw_eq, ← hll0] at hw
      have h0 : C k l = 0 := by nlinarith [sq_nonneg (C k l)]
      simp [h0, ← hll0]
    · let v : Fin 3 → ℝ :=
        fun j ↦ (if j = k then C l l else 0) - (if j = l then C k l else 0)
      have hquad : 0 ≤ star v ⬝ᵥ C *ᵥ v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
      have hquad_eq : star v ⬝ᵥ C *ᵥ v = C l l * (C k k * C l l - C k l ^ 2) := by
        rw [star_trivial, dotProduct]; simp_rw [Matrix.mulVec, dotProduct]
        fin_cases k <;> fin_cases l <;> simp_all [Fin.sum_univ_three, v] <;> ring
      rw [hquad_eq] at hquad
      nlinarith

/-- By positive semidefiniteness (Cauchy–Schwarz on `[t₀, t]`), every pairwise correlation
coefficient `ρ_{kl}(t)` lies in `[-1, 1]` (`SM` Eq. (B11)). -/
theorem corrCoeff_gaussianCov_mem_Icc (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ}
    (ht : t₀ < t) (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    {k l : Fin 3} (hkk : 0 < gaussianCov θ f t₀ t k k) (hll : 0 < gaussianCov θ f t₀ t l l) :
    corrCoeff (gaussianCov θ f t₀ t) k l ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, corrCoeff_apply, abs_div]
  have hden_pos : 0 < Real.sqrt (gaussianCov θ f t₀ t k k * gaussianCov θ f t₀ t l l) :=
    Real.sqrt_pos.mpr (mul_pos hkk hll)
  rw [abs_of_pos hden_pos, div_le_one hden_pos]
  exact Real.abs_le_sqrt (gaussianCov_offDiag_sq_le θ f ht.le hf0 hf1 hf2 k l)

/-- Representation of the pairwise correlation coefficient `ρ_{kl}(t)` in terms of the
dimensionless normalized covariance integrals `h_{kl}(t)` (`SM` Eqs. (B10)–(B11)). -/
theorem corrCoeff_gaussianCov_eq_normCovIntegral (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ}
    (ht : t₀ < t) {k l : Fin 3} (hθk : 0 < θ k) (hθl : 0 < θ l) :
    corrCoeff (gaussianCov θ f t₀ t) k l =
      normCovIntegral θ f t₀ t k l /
        Real.sqrt (normCovIntegral θ f t₀ t k k * normCovIntegral θ f t₀ t l l) := by
  have hdt : 0 < t - t₀ := sub_pos.mpr ht
  set A := θ k * θ k * (t - t₀)
  set B := θ l * θ l * (t - t₀)
  set D := θ k * θ l * (t - t₀)
  have hA : 0 < A := mul_pos (mul_pos hθk hθk) hdt
  have hB : 0 < B := mul_pos (mul_pos hθl hθl) hdt
  have hD : 0 < D := mul_pos (mul_pos hθk hθl) hdt
  have hCkk : gaussianCov θ f t₀ t k k = A * normCovIntegral θ f t₀ t k k := by
    rw [gaussianCov_apply, normCovIntegral_def]; simp only [↓reduceIte]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hA.ne']
  have hCll : gaussianCov θ f t₀ t l l = B * normCovIntegral θ f t₀ t l l := by
    rw [gaussianCov_apply, normCovIntegral_def]; simp only [↓reduceIte]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hB.ne']
  have hCkl : gaussianCov θ f t₀ t k l = D * normCovIntegral θ f t₀ t k l := by
    rw [gaussianCov_apply, normCovIntegral_def, mul_add, mul_div_cancel₀ _ hD.ne']
    split_ifs <;> ring
  have hAB : A * B = D ^ 2 := by dsimp [A, B, D]; ring
  rw [corrCoeff_apply, hCkl, hCkk, hCll]
  have hprod :
      A * normCovIntegral θ f t₀ t k k * (B * normCovIntegral θ f t₀ t l l) =
        D ^ 2 * (normCovIntegral θ f t₀ t k k * normCovIntegral θ f t₀ t l l) := by
    rw [← hAB]; ring
  rw [hprod, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le, mul_div_mul_left _ _ hD.ne']

/-! ### Cumulant-Generating Function and Characteristic Function -/

/-- Time derivative of the cumulant-generating function `K(p, t)` of the non-interacting
Fokker–Planck equation in Fourier space (`SM` Eq. (B6)). -/
theorem hasDerivAt_cumulantGenFn (μ θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ)
    (p : Fin 3 → ℝ) (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2)) :
    HasDerivAt (fun s ↦ cumulantGenFn μ θ f t₀ s p)
      (-(Complex.I * ((∑ k : Fin 3, p k * μ k) : ℝ)) -
        ((1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3, p k * diffusionMatrix θ f t k l * p l : ℝ)) t := by
  have hfun : (fun s ↦ cumulantGenFn μ θ f t₀ s p) = fun s ↦
      -(Complex.I * (((∑ k : Fin 3, p k * μ k) * (s - t₀) : ℝ) : ℂ)) -
        (((1 / 2 : ℝ) *
          ∫ τ in t₀..s, ∑ k : Fin 3, ∑ l : Fin 3, p k * diffusionMatrix θ f τ k l * p l : ℝ) : ℂ) :=
    funext fun s ↦ cumulantGenFn_def μ θ f t₀ s p
  rw [hfun]
  have hcont_f : ∀ k : Fin 3, Continuous (f k) := fun k ↦ by fin_cases k <;> assumption
  let g : ℝ → ℝ := fun τ ↦ ∑ k : Fin 3, ∑ l : Fin 3, p k * diffusionMatrix θ f τ k l * p l
  have hg : Continuous g := by dsimp [g]; simp_rw [diffusionMatrix_apply]; fun_prop
  have hd_int : HasDerivAt (fun s ↦ ∫ τ in t₀..s, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable t₀ t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (∑ k : Fin 3, p k * μ k) * (s - t₀))
      (∑ k : Fin 3, p k * μ k) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (∑ k : Fin 3, p k * μ k)
  exact (hd_lin.ofReal_comp.const_mul Complex.I).neg.sub
    ((hd_int.const_mul (1 / 2 : ℝ)).ofReal_comp)

/-- The characteristic function of the multivariate Gaussian law `𝒩(M(t), C(t))` agrees with the
Fourier-space Fokker–Planck solution `exp(i pᵀ z₀ + K(p, t))` (`SM` Eqs. (B5)–(B6)). -/
theorem charFun_multivariateGaussian_eq_cumulantGenFn (z₀ μ θ : Fin 3 → ℝ)
    (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (p : EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.charFun
        (ProbabilityTheory.multivariateGaussian (gaussianMean z₀ μ t₀ t)
          (gaussianCov θ f t₀ t)) p =
      Complex.exp (Complex.I * ⟪p, WithLp.toLp 2 z₀⟫ +
        cumulantGenFn μ θ f t₀ t (fun k ↦ -p k)) := by
  rw [ProbabilityTheory.charFun_multivariateGaussian (gaussianCov_posSemidef θ f ht hf0 hf1 hf2) p]
  congr 1
  have hcont_f : ∀ k : Fin 3, Continuous (f k) := fun k ↦ by fin_cases k <;> assumption
  have hmean : ⟪p, gaussianMean z₀ μ t₀ t⟫ =
      ⟪p, WithLp.toLp 2 z₀⟫ + (∑ k : Fin 3, p k * μ k) * (t - t₀) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, gaussianMean_apply,
      Fin.sum_univ_three]; ring
  have hint : ∀ k l : Fin 3,
      IntervalIntegrable (fun τ ↦ p k * (f k τ * f l τ) * p l) volume t₀ t := fun k l ↦
    ((continuous_const.mul ((hcont_f k).mul (hcont_f l))).mul continuous_const).intervalIntegrable
      t₀ t
  have hcov_quad : p ⬝ᵥ (gaussianCov θ f t₀ t) *ᵥ p =
      ∫ τ in t₀..t, ∑ k : Fin 3, ∑ l : Fin 3, (-p k) * diffusionMatrix θ f τ k l * (-p l) := by
    rw [dotProduct]
    simp only [Matrix.mulVec, dotProduct, gaussianCov_apply, diffusionMatrix_apply, mul_add,
      add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    have hdiag :
        (∑ k : Fin 3, ∑ l : Fin 3, p k * ((if k = l then θ k * θ l * (t - t₀) else 0) * p l)) =
          ∫ _ in t₀..t, ∑ k : Fin 3, ∑ l : Fin 3,
            p k * ((if k = l then θ k * θ l else 0) * p l) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]; ring
    have hcross :
        (∑ k : Fin 3, ∑ l : Fin 3, p k * ((∫ τ in t₀..t, f k τ * f l τ) * p l)) =
          ∫ τ in t₀..t, ∑ k : Fin 3, ∑ l : Fin 3, p k * ((f k τ * f l τ) * p l) := by
      have h1 : ∀ k l : Fin 3, p k * ((∫ τ in t₀..t, f k τ * f l τ) * p l) =
          ∫ τ in t₀..t, p k * (f k τ * f l τ) * p l := fun k l ↦ by
        rw [← mul_assoc, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_mul_const]
      simp_rw [h1, Fin.sum_univ_three, ← intervalIntegral.integral_add (hint _ 0) (hint _ 1),
        ← intervalIntegral.integral_add ((hint _ 0).add (hint _ 1)) (hint _ 2)]
      let hi : ∀ k : Fin 3, IntervalIntegrable
          (fun τ ↦ p k * (f k τ * f 0 τ) * p 0 + p k * (f k τ * f 1 τ) * p 1 +
            p k * (f k τ * f 2 τ) * p 2) volume t₀ t :=
        fun k ↦ ((hint k 0).add (hint k 1)).add (hint k 2)
      rw [← intervalIntegral.integral_add (hi 0) (hi 1),
        ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2)]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [mul_assoc]
    have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ ∑ k : Fin 3, ∑ l : Fin 3,
        p k * ((if k = l then θ k * θ l else 0) * p l)) volume t₀ t := intervalIntegrable_const
    have hsum_int : IntervalIntegrable (fun τ ↦ ∑ k : Fin 3, ∑ l : Fin 3,
        p k * ((f k τ * f l τ) * p l)) volume t₀ t := by
      have hc : Continuous (fun τ ↦ ∑ k : Fin 3, ∑ l : Fin 3, p k * ((f k τ * f l τ) * p l)) := by
        fun_prop
      exact hc.intervalIntegrable t₀ t
    simp only [mul_assoc] at hdiag hcross hconst_int hsum_int
    rw [hdiag, hcross, ← intervalIntegral.integral_add hconst_int hsum_int]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp only [Fin.sum_univ_three]; ring
  rw [cumulantGenFn_def, hmean, hcov_quad]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Fin.sum_univ_three]; ring

/-! ### 3D Fokker–Planck Partial Differential Equation -/

private lemma toEuclideanLin_ofLp_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (M.toEuclideanLin w).ofLp k = ∑ l : Fin 3, M k l * w.ofLp l := rfl

private lemma inner_toEuclideanLin_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i : Fin 3, ∑ j : Fin 3, u i * A i j * v j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_gaussianMean (z₀ μ : Fin 3 → ℝ) (t₀ t : ℝ) :
    HasDerivAt (gaussianMean z₀ μ t₀) (WithLp.toLp 2 μ) t := by
  have hfun : gaussianMean z₀ μ t₀ =
      fun s ↦ WithLp.toLp 2 z₀ + (s - t₀) • WithLp.toLp 2 μ := by
    funext s; ext k
    simp only [gaussianMean_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  simpa using (((hasDerivAt_id t).sub_const t₀).smul_const (WithLp.toLp 2 μ)).const_add
    (WithLp.toLp 2 z₀)

private lemma hasDerivAt_gaussianCov_entry (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2)) (k l : Fin 3) :
    HasDerivAt (fun s ↦ gaussianCov θ f t₀ s k l) (diffusionMatrix θ f t k l) t := by
  have hcont : ∀ j : Fin 3, Continuous (f j) := fun j ↦ by fin_cases j <;> assumption
  have hfun : (fun s ↦ gaussianCov θ f t₀ s k l) =
      fun s ↦ (if k = l then θ k * θ l * (s - t₀) else 0) + ∫ τ in t₀..s, f k τ * f l τ :=
    funext fun s ↦ gaussianCov_apply θ f t₀ s k l
  rw [hfun, diffusionMatrix_apply]
  have hd_lin : HasDerivAt (fun s ↦ if k = l then θ k * θ l * (s - t₀) else 0)
      (if k = l then θ k * θ l else 0) t := by
    by_cases hkl : k = l
    · simp only [hkl, ↓reduceIte]
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (θ l * θ l)
    · simp only [hkl, ↓reduceIte, hasDerivAt_const]
  have hprod : Continuous (fun τ ↦ f k τ * f l τ) := (hcont k).mul (hcont l)
  have hd_int : HasDerivAt (fun s ↦ ∫ τ in t₀..s, f k τ * f l τ) (f k t * f l t) t :=
    intervalIntegral.integral_hasDerivAt_right (hprod.intervalIntegrable t₀ t)
      hprod.aestronglyMeasurable.stronglyMeasurableAtFilter hprod.continuousAt
  exact hd_lin.add hd_int

private lemma hasDerivAt_det_gaussianCov (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (hpos : (gaussianCov θ f t₀ t).PosDef) :
    HasDerivAt (fun s ↦ (gaussianCov θ f t₀ s).det)
      ((gaussianCov θ f t₀ t).det *
        ((gaussianCov θ f t₀ t)⁻¹ * diffusionMatrix θ f t).trace) t := by
  have he := hasDerivAt_gaussianCov_entry θ f t₀ t hf0 hf1 hf2
  have h3 : ∀ a b c : Fin 3 × Fin 3,
      HasDerivAt (fun s ↦ gaussianCov θ f t₀ s a.1 a.2 *
        gaussianCov θ f t₀ s b.1 b.2 * gaussianCov θ f t₀ s c.1 c.2)
        ((diffusionMatrix θ f t a.1 a.2 * gaussianCov θ f t₀ t b.1 b.2 +
          gaussianCov θ f t₀ t a.1 a.2 * diffusionMatrix θ f t b.1 b.2) *
            gaussianCov θ f t₀ t c.1 c.2 +
          gaussianCov θ f t₀ t a.1 a.2 * gaussianCov θ f t₀ t b.1 b.2 *
            diffusionMatrix θ f t c.1 c.2) t := fun a b c ↦
    ((he a.1 a.2).mul (he b.1 b.2)).mul (he c.1 c.2)
  have hfun : (fun s ↦ (gaussianCov θ f t₀ s).det) = fun s ↦
      gaussianCov θ f t₀ s 0 0 * gaussianCov θ f t₀ s 1 1 * gaussianCov θ f t₀ s 2 2 -
      gaussianCov θ f t₀ s 0 0 * gaussianCov θ f t₀ s 1 2 * gaussianCov θ f t₀ s 2 1 -
      gaussianCov θ f t₀ s 0 1 * gaussianCov θ f t₀ s 1 0 * gaussianCov θ f t₀ s 2 2 +
      gaussianCov θ f t₀ s 0 1 * gaussianCov θ f t₀ s 1 2 * gaussianCov θ f t₀ s 2 0 +
      gaussianCov θ f t₀ s 0 2 * gaussianCov θ f t₀ s 1 0 * gaussianCov θ f t₀ s 2 1 -
      gaussianCov θ f t₀ s 0 2 * gaussianCov θ f t₀ s 1 1 * gaussianCov θ f t₀ s 2 0 :=
    funext fun s ↦ Matrix.det_fin_three (gaussianCov θ f t₀ s)
  rw [hfun]
  refine (((((h3 (0, 0) (1, 1) (2, 2)).sub (h3 (0, 0) (1, 2) (2, 1))).sub
    (h3 (0, 1) (1, 0) (2, 2))).add (h3 (0, 1) (1, 2) (2, 0))).add
    (h3 (0, 2) (1, 0) (2, 1))).sub (h3 (0, 2) (1, 1) (2, 0)) |>.congr_deriv ?_
  set C := gaussianCov θ f t₀ t
  set D := diffusionMatrix θ f t
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.det_pos.ne', one_mul]
  simp [Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

private lemma hasDerivAt_inv_entry_gaussianCov (θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (hpos : (gaussianCov θ f t₀ t).PosDef) (i j : Fin 3) :
    HasDerivAt (fun s ↦ (gaussianCov θ f t₀ s)⁻¹ i j)
      ((-((gaussianCov θ f t₀ t)⁻¹ * diffusionMatrix θ f t * (gaussianCov θ f t₀ t)⁻¹)) i j) t := by
  have he := hasDerivAt_gaussianCov_entry θ f t₀ t hf0 hf1 hf2
  have hd_det := hasDerivAt_det_gaussianCov θ f t₀ t hf0 hf1 hf2 hpos
  have h2 : ∀ a b c d : Fin 3 × Fin 3,
      HasDerivAt (fun s ↦ gaussianCov θ f t₀ s a.1 a.2 * gaussianCov θ f t₀ s b.1 b.2 -
        gaussianCov θ f t₀ s c.1 c.2 * gaussianCov θ f t₀ s d.1 d.2)
        ((diffusionMatrix θ f t a.1 a.2 * gaussianCov θ f t₀ t b.1 b.2 +
          gaussianCov θ f t₀ t a.1 a.2 * diffusionMatrix θ f t b.1 b.2) -
         (diffusionMatrix θ f t c.1 c.2 * gaussianCov θ f t₀ t d.1 d.2 +
          gaussianCov θ f t₀ t c.1 c.2 * diffusionMatrix θ f t d.1 d.2)) t := fun a b c d ↦
    ((he a.1 a.2).mul (he b.1 b.2)).sub ((he c.1 c.2).mul (he d.1 d.2))
  have hd_adj : ∀ p q : Fin 3,
      ∃ adj' : ℝ, HasDerivAt (fun s ↦ (gaussianCov θ f t₀ s).adjugate p q) adj' t ∧
        (gaussianCov θ f t₀ t).det * adj' -
          ((gaussianCov θ f t₀ t).det *
            ((gaussianCov θ f t₀ t)⁻¹ * diffusionMatrix θ f t).trace) *
          (gaussianCov θ f t₀ t).adjugate p q =
          -((gaussianCov θ f t₀ t).adjugate * diffusionMatrix θ f t *
            (gaussianCov θ f t₀ t).adjugate) p q := by
    let P (p q : Fin 3) (g' : ℝ) : Prop :=
      (gaussianCov θ f t₀ t).det * g' -
        ((gaussianCov θ f t₀ t).det *
          ((gaussianCov θ f t₀ t)⁻¹ * diffusionMatrix θ f t).trace) *
        (gaussianCov θ f t₀ t).adjugate p q =
        -((gaussianCov θ f t₀ t).adjugate * diffusionMatrix θ f t *
          (gaussianCov θ f t₀ t).adjugate) p q
    have hstep (p q : Fin 3) (g : ℝ → ℝ) (g' : ℝ)
        (hfg : ∀ s, (gaussianCov θ f t₀ s).adjugate p q = g s) (hdg : HasDerivAt g g' t)
        (hid : P p q g') :
        ∃ adj' : ℝ, HasDerivAt (fun s ↦ (gaussianCov θ f t₀ s).adjugate p q) adj' t ∧
          P p q adj' :=
      ⟨g', (funext hfg : (fun s ↦ (gaussianCov θ f t₀ s).adjugate p q) = g) ▸ hdg, hid⟩
    refine fun p q ↦ match p, q with
      | 0, 0 => hstep 0 0 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three])
          (h2 (1, 1) (2, 2) (1, 2) (2, 1)) ?_
      | 0, 1 => hstep 0 1 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three]; ring)
          (h2 (0, 2) (2, 1) (0, 1) (2, 2)) ?_
      | 0, 2 => hstep 0 2 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three])
          (h2 (0, 1) (1, 2) (0, 2) (1, 1)) ?_
      | 1, 0 => hstep 1 0 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three]; ring)
          (h2 (1, 2) (2, 0) (1, 0) (2, 2)) ?_
      | 1, 1 => hstep 1 1 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three])
          (h2 (0, 0) (2, 2) (0, 2) (2, 0)) ?_
      | 1, 2 => hstep 1 2 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three]; ring)
          (h2 (0, 2) (1, 0) (0, 0) (1, 2)) ?_
      | 2, 0 => hstep 2 0 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three])
          (h2 (1, 0) (2, 1) (1, 1) (2, 0)) ?_
      | 2, 1 => hstep 2 1 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three]; ring)
          (h2 (0, 1) (2, 0) (0, 0) (2, 1)) ?_
      | 2, 2 => hstep 2 2 _ _ (fun s ↦ by simp [Matrix.adjugate_fin_three])
          (h2 (0, 0) (1, 1) (0, 1) (1, 0)) ?_
    all_goals
      dsimp only [P]
      set C := gaussianCov θ f t₀ t
      set D := diffusionMatrix θ f t
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.det_pos.ne', one_mul]
      simp [Matrix.det_fin_three, Matrix.adjugate_fin_three, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      ring
  obtain ⟨adj', hadj, hid⟩ := hd_adj i j
  have hfun : (fun s ↦ (gaussianCov θ f t₀ s)⁻¹ i j) =
      fun s ↦ (gaussianCov θ f t₀ s).det⁻¹ * (gaussianCov θ f t₀ s).adjugate i j := by
    funext s; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  refine ((hd_det.inv hpos.det_pos.ne').mul hadj).congr_deriv ?_
  set C := gaussianCov θ f t₀ t
  set D := diffusionMatrix θ f t
  have hdet_ne : C.det ≠ 0 := hpos.det_pos.ne'
  have hrhs : (-((C⁻¹ * D * C⁻¹) i j)) = -((C.adjugate * D * C.adjugate) i j) / C.det ^ 2 := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [hdet_ne]
  rw [Matrix.neg_apply, Pi.inv_apply, hrhs, ← hid]
  dsimp only [C]; field_simp [hdet_ne]; ring

private lemma hasDerivAt_multivariateGaussianPDFReal_time (z₀ μ θ : Fin 3 → ℝ)
    (f : Fin 3 → ℝ → ℝ) (t₀ t : ℝ)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (hpos : (gaussianCov θ f t₀ t).PosDef) (z : EuclideanSpace ℝ (Fin 3)) :
    let m := gaussianMean z₀ μ t₀ t
    let C := gaussianCov θ f t₀ t
    let D := diffusionMatrix θ f t
    let ψ := TauCeti.Probability.multivariateGaussianPDFReal m C z
    HasDerivAt
      (fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (gaussianMean z₀ μ t₀ s) (gaussianCov θ f t₀ s) z)
      (ψ * (-(1 / 2 : ℝ) * (C⁻¹ * D).trace +
        ⟪WithLp.toLp 2 μ, C⁻¹.toEuclideanLin (z - m)⟫ +
        (1 / 2 : ℝ) * ⟪C⁻¹.toEuclideanLin (z - m), D.toEuclideanLin (C⁻¹.toEuclideanLin (z - m))⟫))
      t := by
  intro m C D ψ
  set c0 : ℝ := (2 * π) ^ (-(Fintype.card (Fin 3) : ℝ) / 2)
  have hdet_pos : 0 < C.det := hpos.det_pos
  have hA_symm : C⁻¹.IsSymm := (gaussianCov_isSymm θ f t₀ t).inv
  have hfun :
      (fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (gaussianMean z₀ μ t₀ s) (gaussianCov θ f t₀ s) z) =
      fun s ↦ c0 * (gaussianCov θ f t₀ s).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪z - gaussianMean z₀ μ t₀ s,
          (gaussianCov θ f t₀ s)⁻¹.toEuclideanLin (z - gaussianMean z₀ μ t₀ s)⟫ / 2) :=
    funext fun s ↦ congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def _ _) z
  rw [hfun]
  have hd_det := hasDerivAt_det_gaussianCov θ f t₀ t hf0 hf1 hf2 hpos
  have hd_rpow :
      HasDerivAt (fun s ↦ (gaussianCov θ f t₀ s).det ^ (-(1 : ℝ) / 2))
        (C.det ^ (-(1 : ℝ) / 2) * (-(1 / 2 : ℝ) * (C⁻¹ * D).trace)) t := by
    refine ((Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hdet_pos.ne')).comp t
      hd_det).congr_deriv ?_
    rw [Real.rpow_sub hdet_pos, Real.rpow_one]
    have hcancel : C.det ^ (-(1 : ℝ) / 2) * (C.det * (C⁻¹ * D).trace) / C.det =
        C.det ^ (-(1 : ℝ) / 2) * (C⁻¹ * D).trace := by
      rw [← mul_assoc, mul_comm (C.det ^ _), mul_assoc, mul_div_cancel_left₀ _ hdet_pos.ne']
    calc
      -(1 : ℝ) / 2 * (C.det ^ (-(1 : ℝ) / 2) / C.det) * (C.det * (C⁻¹ * D).trace) =
          -(1 : ℝ) / 2 * (C.det ^ (-(1 : ℝ) / 2) * (C.det * (C⁻¹ * D).trace) / C.det) := by ring
      _ = -(1 : ℝ) / 2 * (C.det ^ (-(1 : ℝ) / 2) * (C⁻¹ * D).trace) := by rw [hcancel]
      _ = C.det ^ (-(1 : ℝ) / 2) * (-(1 / 2 : ℝ) * (C⁻¹ * D).trace) := by ring
  have hd_mean := hasDerivAt_gaussianMean z₀ μ t₀ t
  have hd_u : ∀ i : Fin 3, HasDerivAt (fun s ↦ (z - gaussianMean z₀ μ t₀ s) i) (-μ i) t := fun i ↦
    ((hasDerivAt_const t (z.ofLp i)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd_mean)).congr_deriv
      (by simp)
  have hd_B := hasDerivAt_inv_entry_gaussianCov θ f t₀ t hf0 hf1 hf2 hpos
  have hd_term : ∀ i j : Fin 3,
      HasDerivAt
        (fun s ↦ (z - gaussianMean z₀ μ t₀ s) i * (gaussianCov θ f t₀ s)⁻¹ i j *
          (z - gaussianMean z₀ μ t₀ s) j)
        ((-μ i) * C⁻¹ i j * (z - m) j + (z - m) i * (-(C⁻¹ * D * C⁻¹)) i j * (z - m) j +
          (z - m) i * C⁻¹ i j * (-μ j)) t := fun i j ↦ by
    refine (((hd_u i).mul (hd_B i j)).mul (hd_u j)).congr_deriv ?_
    simp only [m, C, Pi.mul_apply]; ring
  have hd_quad :
      HasDerivAt
        (fun s ↦ ⟪z - gaussianMean z₀ μ t₀ s,
          (gaussianCov θ f t₀ s)⁻¹.toEuclideanLin (z - gaussianMean z₀ μ t₀ s)⟫)
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((-μ i) * C⁻¹ i j * (z - m) j + (z - m) i * (-(C⁻¹ * D * C⁻¹)) i j * (z - m) j +
            (z - m) i * C⁻¹ i j * (-μ j))) t := by
    simp_rw [inner_toEuclideanLin_eq_sum, Fin.sum_univ_three]
    exact (((hd_term 0 0).add (hd_term 0 1)).add (hd_term 0 2)).add
      (((hd_term 1 0).add (hd_term 1 1)).add (hd_term 1 2)) |>.add
      (((hd_term 2 0).add (hd_term 2 1)).add (hd_term 2 2))
  have hquad_val :
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((-μ i) * C⁻¹ i j * (z - m) j + (z - m) i * (-(C⁻¹ * D * C⁻¹)) i j * (z - m) j +
          (z - m) i * C⁻¹ i j * (-μ j))) =
      -2 * ⟪WithLp.toLp 2 μ, C⁻¹.toEuclideanLin (z - m)⟫ -
        ⟪C⁻¹.toEuclideanLin (z - m), D.toEuclideanLin (C⁻¹.toEuclideanLin (z - m))⟫ := by
    have hsym : ∀ i j : Fin 3, C⁻¹ i j = C⁻¹ j i := fun i j ↦ congrFun (congrFun hA_symm j) i
    simp only [inner_toEuclideanLin_eq_sum, toEuclideanLin_ofLp_apply, Matrix.neg_apply,
      Matrix.mul_apply, Fin.sum_univ_three, hsym 0 1, hsym 0 2, hsym 1 2]; ring
  have hd_exp :
      HasDerivAt
        (fun s ↦ Real.exp (-⟪z - gaussianMean z₀ μ t₀ s,
          (gaussianCov θ f t₀ s)⁻¹.toEuclideanLin (z - gaussianMean z₀ μ t₀ s)⟫ / 2))
        (Real.exp (-⟪z - m, C⁻¹.toEuclideanLin (z - m)⟫ / 2) *
          (⟪WithLp.toLp 2 μ, C⁻¹.toEuclideanLin (z - m)⟫ +
            (1 / 2 : ℝ) *
              ⟪C⁻¹.toEuclideanLin (z - m), D.toEuclideanLin (C⁻¹.toEuclideanLin (z - m))⟫)) t := by
    have harg : HasDerivAt
        (fun s ↦ -⟪z - gaussianMean z₀ μ t₀ s,
          (gaussianCov θ f t₀ s)⁻¹.toEuclideanLin (z - gaussianMean z₀ μ t₀ s)⟫ / 2)
        (⟪WithLp.toLp 2 μ, C⁻¹.toEuclideanLin (z - m)⟫ +
          (1 / 2 : ℝ) *
            ⟪C⁻¹.toEuclideanLin (z - m), D.toEuclideanLin (C⁻¹.toEuclideanLin (z - m))⟫) t := by
      have h := (hd_quad.neg).div_const (2 : ℝ); rw [hquad_val] at h; convert h using 1; ring
    simpa [m, C] using harg.exp
  have hd_full := (hd_rpow.const_mul c0).mul hd_exp
  have hψ_eq : ψ = c0 * C.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-⟪z - m, C⁻¹.toEuclideanLin (z - m)⟫ / 2) := by
    simp only [ψ, m, C, c0, TauCeti.Probability.multivariateGaussianPDFReal_def]
  convert hd_full using 1; rw [hψ_eq]; ring

private lemma hasFDerivAt_symmQuadForm (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm)
    (m w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ ⟪u - m, A.toEuclideanLin (u - m)⟫)
      ((2 : ℝ) • innerSL ℝ (A.toEuclideanLin (w - m))) w := by
  have hu : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) w := (hasFDerivAt_id w).sub_const m
  have hLu : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ A.toEuclideanLin (u - m))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) w :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp w hu
  refine (hu.inner ℝ hLu).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.id_apply, Matrix.toEuclideanCLM_apply,
    FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hadj : ⟪w - m, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin (w - m), v⟫ := by
    have hconj : A.conjTranspose = A := (Matrix.conjTranspose_eq_transpose_of_trivial A).trans hA
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
  rw [hadj, real_inner_comm v (A.toEuclideanLin (w - m))]; ring

private lemma hasFDerivAt_multivariateGaussianPDFReal_space (m : EuclideanSpace ℝ (Fin 3))
    (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.IsSymm) (w : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal m C u)
      ((-TauCeti.Probability.multivariateGaussianPDFReal m C w) •
        innerSL ℝ (C⁻¹.toEuclideanLin (w - m))) w := by
  set c := (2 * π) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)
  have hfun : (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal m C u) =
      fun u ↦ c * Real.exp (-⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ / 2) :=
    funext fun u ↦ congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def m C) u
  rw [hfun]
  have hq : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 3) ↦ -⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ / 2)
      ((1 / 2 : ℝ) • -((2 : ℝ) • innerSL ℝ (C⁻¹.toEuclideanLin (w - m)))) w := by
    have hfn : (fun u : EuclideanSpace ℝ (Fin 3) ↦ -⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ / 2) =
        fun u ↦ (1 / 2 : ℝ) * (-⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫) := funext fun _ ↦ by ring
    rw [hfn]; exact ((hasFDerivAt_symmQuadForm C⁻¹ hC.inv m w).neg).const_mul (1 / 2 : ℝ)
  have hexp : HasFDerivAt (fun u ↦ Real.exp (-⟪u - m, C⁻¹.toEuclideanLin (u - m)⟫ / 2))
      (Real.exp (-⟪w - m, C⁻¹.toEuclideanLin (w - m)⟫ / 2) •
        ((1 / 2 : ℝ) • -((2 : ℝ) • innerSL ℝ (C⁻¹.toEuclideanLin (w - m))))) w :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt w hq
  refine (hexp.const_mul c).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, hfun]
  ring

private lemma hasFDerivAt_multivariateGaussianPDFReal_second (m : EuclideanSpace ℝ (Fin 3))
    (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.IsSymm) (v₂ z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun w ↦ fderiv ℝ (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal m C u) w v₂)
      (TauCeti.Probability.multivariateGaussianPDFReal m C z •
        (⟪C⁻¹.toEuclideanLin (z - m), v₂⟫ • innerSL ℝ (C⁻¹.toEuclideanLin (z - m)) -
          innerSL ℝ (C⁻¹.toEuclideanLin v₂))) z := by
  have h1 :
      (fun w ↦ fderiv ℝ (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal m C u) w v₂) =
      fun w ↦ (-TauCeti.Probability.multivariateGaussianPDFReal m C w) *
        ⟪C⁻¹.toEuclideanLin (w - m), v₂⟫ := by
    funext w; rw [(hasFDerivAt_multivariateGaussianPDFReal_space m C hC w).fderiv]
    simp [innerSL_apply_apply, inner_sub_left]
  rw [h1]
  have hd_ψ := (hasFDerivAt_multivariateGaussianPDFReal_space m C hC z).neg
  have hd_lin :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪C⁻¹.toEuclideanLin (w - m), v₂⟫)
        (innerSL ℝ (C⁻¹.toEuclideanLin v₂)) z := by
    have hlin_eq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪C⁻¹.toEuclideanLin (w - m), v₂⟫) =
        fun w ↦ ⟪C⁻¹.toEuclideanLin v₂, w - m⟫ := by
      funext w
      have hconj : C⁻¹.conjTranspose = C⁻¹ :=
        (Matrix.conjTranspose_eq_transpose_of_trivial C⁻¹).trans hC.inv
      have hadj : LinearMap.adjoint C⁻¹.toEuclideanLin = C⁻¹.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
      rw [← LinearMap.adjoint_inner_right, hadj, real_inner_comm]
    rw [hlin_eq]
    exact (innerSL ℝ (C⁻¹.toEuclideanLin v₂)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const m)
  refine (hd_ψ.mul hd_lin).congr_fderiv ?_
  ext v₁
  simp only [add_apply, sub_apply, FunLike.coe_smul, neg_apply, Pi.neg_apply, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul]; ring

/-- The multivariate Gaussian density `Ψ(z, t)` with mean `gaussianMean z₀ μ t₀ t` and
covariance `gaussianCov θ f t₀ t` is differentiable in time `t`, twice differentiable in space
`z`, and satisfies the 3D Fokker–Planck partial differential equation (`SM` Eq. (B4)). -/
theorem multivariateGaussianPDFReal_satisfies_fokkerPlanck
    (z₀ μ θ : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) {t₀ t : ℝ}
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (hf2 : Continuous (f 2))
    (hpos : (gaussianCov θ f t₀ t).PosDef) (z : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ
      (fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (gaussianMean z₀ μ t₀ s) (gaussianCov θ f t₀ s) z) t ∧
    (∀ w : EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ
      (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (gaussianMean z₀ μ t₀ t) (gaussianCov θ f t₀ t) u) w) ∧
    (∀ w : EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ
      (fderiv ℝ (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (gaussianMean z₀ μ t₀ t) (gaussianCov θ f t₀ t) u)) w) ∧
    deriv (fun s ↦ TauCeti.Probability.multivariateGaussianPDFReal
      (gaussianMean z₀ μ t₀ s) (gaussianCov θ f t₀ s) z) t =
    -(∑ k : Fin 3, μ k *
      fderiv ℝ (fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (gaussianMean z₀ μ t₀ t) (gaussianCov θ f t₀ t) w) z (EuclideanSpace.single k 1)) +
    (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3, diffusionMatrix θ f t k l *
      fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (gaussianMean z₀ μ t₀ t) (gaussianCov θ f t₀ t) u) w (EuclideanSpace.single l 1)) z
        (EuclideanSpace.single k 1) := by
  set m := gaussianMean z₀ μ t₀ t
  set C := gaussianCov θ f t₀ t
  set D := diffusionMatrix θ f t
  set ψ := TauCeti.Probability.multivariateGaussianPDFReal m C z
  have hC_symm : C.IsSymm := gaussianCov_isSymm θ f t₀ t
  have hd_time := hasDerivAt_multivariateGaussianPDFReal_time z₀ μ θ f t₀ t hf0 hf1 hf2 hpos z
  refine ⟨hd_time.differentiableAt, ?_, ?_, ?_⟩
  · exact fun w ↦ (hasFDerivAt_multivariateGaussianPDFReal_space m C hC_symm w).differentiableAt
  · intro w
    have hfderiv_eq : fderiv ℝ (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal m C u) =
        fun y ↦ (-TauCeti.Probability.multivariateGaussianPDFReal m C y) •
          innerSL ℝ (C⁻¹.toEuclideanLin (y - m)) :=
      funext fun y ↦ (hasFDerivAt_multivariateGaussianPDFReal_space m C hC_symm y).fderiv
    rw [hfderiv_eq]
    exact ((hasFDerivAt_multivariateGaussianPDFReal_space m C hC_symm w).neg.differentiableAt).smul
      ((innerSL ℝ).differentiableAt.comp w
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹).differentiableAt.comp w
          (differentiableAt_id.sub (differentiableAt_const m))))
  · rw [hd_time.deriv]
    have hsym : ∀ i j : Fin 3, C⁻¹ i j = C⁻¹ j i :=
      fun i j ↦ congrFun (congrFun hC_symm.inv j) i
    have hsingle : ∀ j i : Fin 3,
        (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 :=
      fun j i ↦ Pi.single_apply j (1 : ℝ) i
    have hinner_single : ∀ (u : EuclideanSpace ℝ (Fin 3)) (j : Fin 3),
        ⟪u, EuclideanSpace.single j 1⟫ = u.ofLp j := fun u j ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hsingle, Fin.sum_univ_three]
      fin_cases j <;> simp
    have hlin_single : ∀ (l k : Fin 3),
        (C⁻¹.toEuclideanLin (EuclideanSpace.single l 1)).ofLp k = C⁻¹ l k := fun l k ↦ by
      simp only [toEuclideanLin_ofLp_apply, hsingle, Fin.sum_univ_three]
      fin_cases l <;> fin_cases k <;> simp [hsym 0 1, hsym 0 2, hsym 1 2]
    have hfirst : ∀ k : Fin 3,
        fderiv ℝ (fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal m C w) z
          (EuclideanSpace.single k 1) = -ψ * (C⁻¹.toEuclideanLin (z - m)) k := fun k ↦ by
      rw [(hasFDerivAt_multivariateGaussianPDFReal_space m C hC_symm z).fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, hinner_single,
        smul_eq_mul, ψ]
    have hsecond : ∀ k l : Fin 3,
        fderiv ℝ (fun w ↦ fderiv ℝ (fun u ↦ TauCeti.Probability.multivariateGaussianPDFReal m C u)
          w (EuclideanSpace.single l 1)) z (EuclideanSpace.single k 1) =
        ψ * ((C⁻¹.toEuclideanLin (z - m)) k * (C⁻¹.toEuclideanLin (z - m)) l - C⁻¹ l k) :=
      fun k l ↦ by
        rw [(hasFDerivAt_multivariateGaussianPDFReal_second m C hC_symm
          (EuclideanSpace.single l 1) z).fderiv]
        simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
          hinner_single, hlin_single, smul_eq_mul, ψ]; ring
    simp_rw [hfirst, hsecond]
    have hdrift : -(∑ k : Fin 3, μ k * (-ψ * (C⁻¹.toEuclideanLin (z - m)) k)) =
        ψ * ⟪WithLp.toLp 2 μ, C⁻¹.toEuclideanLin (z - m)⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring
    have hdiff : (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3,
        D k l * (ψ * ((C⁻¹.toEuclideanLin (z - m)) k * (C⁻¹.toEuclideanLin (z - m)) l -
          C⁻¹ l k)) =
        ψ * (-(1 / 2 : ℝ) * (C⁻¹ * D).trace + (1 / 2 : ℝ) *
          ⟪C⁻¹.toEuclideanLin (z - m), D.toEuclideanLin (C⁻¹.toEuclideanLin (z - m))⟫) := by
      rw [inner_toEuclideanLin_eq_sum]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [hdrift, hdiff]; ring

end Papers.arxiv_2602_15256
