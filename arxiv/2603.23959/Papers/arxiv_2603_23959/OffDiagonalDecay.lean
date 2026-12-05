module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natesh S. Pillai, "Microergodicity implies
   orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$", arXiv:2603.23959,
   https://arxiv.org/abs/2603.23959v1. Original paper copyright (c) 2026 Natesh S. Pillai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23959.DiagonalAsymptotics

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Off-Diagonal Covariance and Pseudo-Covariance Decay

Formalization of Section 7 of Natesh S. Pillai, *"Microergodicity implies orthogonality of Matérn
fields on bounded domains in $\mathbb{R}^4$"* (`arXiv:2603.23959`), establishing rapid decay of
the cutoff convolution kernels $A(q)$ and $B(r)$, $\ell^1(\mathbb{Z}^4)$ summability of their
squares on the integer lattice, and off-diagonal bounds for the Hermitian covariance
$\Sigma(k,\ell)$ and pseudo-covariance $\Pi(k,\ell)$.

## Main declarations

* `Papers.arxiv_2603_23959.aWeight`, `Papers.arxiv_2603_23959.aWeight_def`,
  `Papers.arxiv_2603_23959.aWeight_nonneg`, `Papers.arxiv_2603_23959.continuous_aWeight`,
  `Papers.arxiv_2603_23959.aWeight_rapid_decay`, `Papers.arxiv_2603_23959.integrable_aWeight`,
  `Papers.arxiv_2603_23959.integrable_aWeight_sq`,
  `Papers.arxiv_2603_23959.integrable_aWeight_mul_add`,
  `Papers.arxiv_2603_23959.integrable_aWeight_mul_sub`: weighted Fourier transform envelope
  `a(η) = (1 + ‖η‖)^p ‖χ̂(η)‖`, rapid decay, and integrability.
* `Papers.arxiv_2603_23959.convA`, `Papers.arxiv_2603_23959.convA_def`,
  `Papers.arxiv_2603_23959.convA_nonneg`, `Papers.arxiv_2603_23959.convB`,
  `Papers.arxiv_2603_23959.convB_def`, `Papers.arxiv_2603_23959.convB_nonneg`: correlation
  and convolution kernels `A(q) = ∫ a(η) a(η + q) dη` and `B(r) = ∫ a(η) a(r - η) dη`.
* `Papers.arxiv_2603_23959.convA_add_convB_rapid_decay`: rapid decay
  `A(q) + B(q) ≤ C (1 + ‖q‖)^{-M}` on `ℝ⁴`.
* `Papers.arxiv_2603_23959.summable_one_add_norm_zVec_rpow_neg`,
  `Papers.arxiv_2603_23959.summable_convA_sq_zVec`,
  `Papers.arxiv_2603_23959.summable_convB_sq_zVec`: lattice shell counting and
  $\ell^1(\mathbb{Z}^4)$ summability of `(1 + ‖zVec q‖)^{-2M}`, `A(zVec q)^2`, and `B(zVec q)^2`.
* `Papers.arxiv_2603_23959.off_diagonal_maternSigma_maternPi_bounds`: off-diagonal estimates
  `‖Σ(k, ℓ)‖ ≤ C A(ℓ - k) √(v(k) v(ℓ))` and `‖Π(k, ℓ)‖ ≤ C B(k + ℓ) √(v(k) v(ℓ))`.

## Source correspondence

* `Maternd4.tex`: Section 7.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2603_23959

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Weighted Fourier transform envelope and convolution kernels -/

section ConvolutionKernels

/-- Polynomial-weighted Fourier envelope `a(η) = (1 + ‖η‖)^p * ‖χ̂(η)‖` on `ℝ⁴`. -/
def aWeight (χ : E4 → ℝ) (p : ℝ) (η : E4) : ℝ :=
  (1 + ‖η‖) ^ p * ‖chiHat χ η‖

/-- Definitional formula for `aWeight`. -/
theorem aWeight_def (χ : E4 → ℝ) (p : ℝ) (η : E4) :
    aWeight χ p η = (1 + ‖η‖) ^ p * ‖chiHat χ η‖ := by rfl

/-- Nonnegativity of `aWeight χ p η`. -/
theorem aWeight_nonneg (χ : E4 → ℝ) (p : ℝ) (η : E4) : 0 ≤ aWeight χ p η := by
  rw [aWeight_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) p) (norm_nonneg _)

/-- Continuity of `aWeight χ p` for a valid smooth compactly supported cutoff `χ`. -/
theorem continuous_aWeight {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (p : ℝ) :
    Continuous (aWeight χ p) := by
  have hfun : aWeight χ p = fun η : E4 ↦ (1 + ‖η‖) ^ p * ‖chiHat χ η‖ := funext (aWeight_def χ p)
  rw [hfun]
  exact ((continuous_const.add continuous_norm).rpow_const
    (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖η‖).ne')).mul (continuous_chiHat hχ).norm

/-- Rapid decay of `aWeight χ p`: for every `M : ℝ`, there exists `C ≥ 0` such that
`aWeight χ p η ≤ C * (1 + ‖η‖) ^ (-M)` for all `η : ℝ⁴`. -/
theorem aWeight_rapid_decay {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (p M : ℝ) :
    ∃ C ≥ 0, ∀ η : E4, aWeight χ p η ≤ C * (1 + ‖η‖) ^ (-M) := by
  obtain ⟨C, hC, hbound⟩ := norm_chiHat_rapid_decay hχ (M + p)
  refine ⟨C, hC, fun η ↦ ?_⟩
  have h1η : (0 : ℝ) < 1 + ‖η‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  rw [aWeight_def]
  calc (1 + ‖η‖) ^ p * ‖chiHat χ η‖
      ≤ (1 + ‖η‖) ^ p * (C * (1 + ‖η‖) ^ (-(M + p))) :=
        mul_le_mul_of_nonneg_left (hbound η) (Real.rpow_nonneg h1η.le p)
    _ = C * ((1 + ‖η‖) ^ p * (1 + ‖η‖) ^ (-(M + p))) := by ring
    _ = C * (1 + ‖η‖) ^ (p + -(M + p)) := by rw [← Real.rpow_add h1η]
    _ = C * (1 + ‖η‖) ^ (-M) := by congr 2; ring

/-- Lebesgue integrability of `aWeight χ p` on `ℝ⁴`. -/
theorem integrable_aWeight {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (p : ℝ) :
    Integrable (aWeight χ p) := by
  obtain ⟨C, _, hbound⟩ := aWeight_rapid_decay hχ p 5
  have hfin : (Module.finrank ℝ E4 : ℝ) < 5 := by rw [finrank_euclideanSpace_fin]; norm_num
  refine ((integrable_one_add_norm hfin).const_mul C).mono'
    (continuous_aWeight hχ p).aestronglyMeasurable (.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (aWeight_nonneg χ p η)]
  exact hbound η

/-- Lebesgue integrability of `η ↦ aWeight χ p η ^ 2` on `ℝ⁴`. -/
theorem integrable_aWeight_sq {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (p : ℝ) :
    Integrable (fun η : E4 ↦ aWeight χ p η ^ 2) := by
  refine (integrable_one_add_norm_rpow_mul_chiHat_sq hχ (2 * p)).congr (.of_forall fun η ↦ ?_)
  dsimp only
  have h1η : 0 ≤ 1 + ‖η‖ := add_nonneg zero_le_one (norm_nonneg _)
  rw [aWeight_def, mul_pow, ← Real.rpow_natCast ((1 + ‖η‖) ^ p) 2, ← Real.rpow_mul h1η,
    Nat.cast_ofNat, mul_comm p 2]

/-- Integrability of the shifted product `η ↦ aWeight χ p η * aWeight χ p (η + q)` on `ℝ⁴`. -/
theorem integrable_aWeight_mul_add {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    (p : ℝ) (q : E4) :
    Integrable (fun η : E4 ↦ aWeight χ p η * aWeight χ p (η + q)) := by
  obtain ⟨B, _, hB⟩ := aWeight_rapid_decay hχ p 0
  have hB' : ∀ ζ : E4, aWeight χ p ζ ≤ B := fun ζ ↦ by simpa using hB ζ
  refine ((integrable_aWeight hχ p).const_mul B).mono'
    (((continuous_aWeight hχ p).mul
      ((continuous_aWeight hχ p).comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    (.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (aWeight_nonneg χ p η) (aWeight_nonneg χ p (η + q))),
    mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB' (η + q)) (aWeight_nonneg χ p η)

/-- Integrability of the reflected convolution product `η ↦ aWeight χ p η * aWeight χ p (r - η)`
on `ℝ⁴`. -/
theorem integrable_aWeight_mul_sub {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    (p : ℝ) (r : E4) :
    Integrable (fun η : E4 ↦ aWeight χ p η * aWeight χ p (r - η)) := by
  obtain ⟨B, _, hB⟩ := aWeight_rapid_decay hχ p 0
  have hB' : ∀ ζ : E4, aWeight χ p ζ ≤ B := fun ζ ↦ by simpa using hB ζ
  refine ((integrable_aWeight hχ p).const_mul B).mono'
    (((continuous_aWeight hχ p).mul
      ((continuous_aWeight hχ p).comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (.of_forall fun η ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (aWeight_nonneg χ p η) (aWeight_nonneg χ p (r - η))),
    mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB' (r - η)) (aWeight_nonneg χ p η)

/-- Autocorrelation kernel `A(q) = ∫ η, a(η) a(η + q) dη` on `ℝ⁴`. -/
def convA (χ : E4 → ℝ) (p : ℝ) (q : E4) : ℝ :=
  ∫ η : E4, aWeight χ p η * aWeight χ p (η + q)

/-- Definitional formula for `convA`. -/
theorem convA_def (χ : E4 → ℝ) (p : ℝ) (q : E4) :
    convA χ p q = ∫ η : E4, aWeight χ p η * aWeight χ p (η + q) := by rfl

/-- Nonnegativity of `convA χ p q`. -/
theorem convA_nonneg (χ : E4 → ℝ) (p : ℝ) (q : E4) : 0 ≤ convA χ p q := by
  rw [convA_def]
  exact integral_nonneg fun η ↦ mul_nonneg (aWeight_nonneg χ p η) (aWeight_nonneg χ p (η + q))

/-- Self-convolution kernel `B(r) = ∫ η, a(η) a(r - η) dη` on `ℝ⁴`. -/
def convB (χ : E4 → ℝ) (p : ℝ) (r : E4) : ℝ :=
  ∫ η : E4, aWeight χ p η * aWeight χ p (r - η)

/-- Definitional formula for `convB`. -/
theorem convB_def (χ : E4 → ℝ) (p : ℝ) (r : E4) :
    convB χ p r = ∫ η : E4, aWeight χ p η * aWeight χ p (r - η) := by rfl

/-- Nonnegativity of `convB χ p r`. -/
theorem convB_nonneg (χ : E4 → ℝ) (p : ℝ) (r : E4) : 0 ≤ convB χ p r := by
  rw [convB_def]
  exact integral_nonneg fun η ↦ mul_nonneg (aWeight_nonneg χ p η) (aWeight_nonneg χ p (r - η))

private lemma rpow_neg_half_le_two_rpow {L : ℝ} (hL : 0 ≤ L) (x : ℝ) (hx : 0 ≤ x) :
    (1 + x / 2) ^ (-L) ≤ (2 : ℝ) ^ L * (1 + x) ^ (-L) := by
  have h1 : 0 < 1 + x / 2 := by linarith
  have h2 : 0 < 1 + x := by linarith
  have hle : (1 + x) ^ L ≤ (2 * (1 + x / 2)) ^ L :=
    Real.rpow_le_rpow h2.le (by linarith) hL
  rw [Real.mul_rpow zero_le_two h1.le] at hle
  rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos h1 L) (Real.rpow_pos_of_pos h2 L), one_mul]
  exact hle

private lemma integral_rpow_neg_mul_shift_le {L : ℝ} (hL : (4 : ℝ) < L) (q : E4)
    {f : E4 → E4} (hf_cont : Continuous f)
    (hfg_int : Integrable (fun η : E4 ↦ (1 + ‖f η‖) ^ (-L)))
    (hf_norm : ∀ η : E4, ‖η‖ < ‖q‖ / 2 → ‖q‖ / 2 ≤ ‖f η‖)
    (hf_int : ∫ η : E4, (1 + ‖f η‖) ^ (-L) = ∫ η : E4, (1 + ‖η‖) ^ (-L)) :
    ∫ η : E4, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L) ≤
      (2 * (2 : ℝ) ^ L * ∫ η : E4, (1 + ‖η‖) ^ (-L)) * (1 + ‖q‖) ^ (-L) := by
  have hL_pos : 0 < L := lt_trans (by norm_num) hL
  have hfin : (Module.finrank ℝ E4 : ℝ) < L := by
    rw [finrank_euclideanSpace_fin]; norm_num; exact hL
  have hg_int : Integrable (fun η : E4 ↦ (1 + ‖η‖) ^ (-L)) := integrable_one_add_norm hfin
  have hg_cont : Continuous (fun η : E4 ↦ (1 + ‖η‖) ^ (-L)) :=
    (continuous_const.add continuous_norm).rpow_const
      (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖η‖).ne')
  have hfg_cont : Continuous (fun η : E4 ↦ (1 + ‖f η‖) ^ (-L)) :=
    (continuous_const.add (continuous_norm.comp hf_cont)).rpow_const
      (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖f η‖).ne')
  have hprod_int : Integrable (fun η : E4 ↦ (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L)) := by
    refine hg_int.mono' (hg_cont.mul hfg_cont).aestronglyMeasurable (.of_forall fun η ↦ ?_)
    change ‖(1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L)‖ ≤ (1 + ‖η‖) ^ (-L)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _))]
    have hle1 : (1 + ‖f η‖) ^ (-L) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _)) (by linarith)
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hle1
  let E₁ : Set E4 := {η : E4 | ‖q‖ / 2 ≤ ‖η‖}
  have hE₁ : MeasurableSet E₁ := (isClosed_le continuous_const continuous_norm).measurableSet
  have hhalf_pos : 0 < 1 + ‖q‖ / 2 := by positivity
  have hI₁ : ∫ η in E₁, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L) ≤
      (1 + ‖q‖ / 2) ^ (-L) * ∫ η : E4, (1 + ‖η‖) ^ (-L) := by
    have hmono : ∫ η in E₁, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L) ≤
        ∫ η in E₁, (1 + ‖q‖ / 2) ^ (-L) * (1 + ‖f η‖) ^ (-L) := by
      refine setIntegral_mono_on hprod_int.integrableOn (hfg_int.const_mul _).integrableOn hE₁
        fun η hη ↦ mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
      exact Real.rpow_le_rpow_of_nonpos hhalf_pos (by linarith [show ‖q‖ / 2 ≤ ‖η‖ from hη])
        (by linarith)
    refine hmono.trans ((setIntegral_le_integral (hfg_int.const_mul _)
      (.of_forall fun η ↦ by positivity)).trans_eq ?_)
    rw [integral_const_mul, hf_int]
  have hI₂ : ∫ η in E₁ᶜ, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L) ≤
      (1 + ‖q‖ / 2) ^ (-L) * ∫ η : E4, (1 + ‖η‖) ^ (-L) := by
    have hmono : ∫ η in E₁ᶜ, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L) ≤
        ∫ η in E₁ᶜ, (1 + ‖q‖ / 2) ^ (-L) * (1 + ‖η‖) ^ (-L) := by
      refine setIntegral_mono_on hprod_int.integrableOn (hg_int.const_mul _).integrableOn
        hE₁.compl fun η hη ↦ ?_
      rw [mul_comm ((1 + ‖q‖ / 2) ^ (-L))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      have hlt : ‖η‖ < ‖q‖ / 2 := not_le.mp hη
      exact Real.rpow_le_rpow_of_nonpos hhalf_pos (by linarith [hf_norm η hlt]) (by linarith)
    refine hmono.trans ((setIntegral_le_integral (hg_int.const_mul _)
      (.of_forall fun η ↦ by positivity)).trans_eq ?_)
    rw [integral_const_mul]
  have hJ_nn : 0 ≤ ∫ η : E4, (1 + ‖η‖) ^ (-L) :=
    integral_nonneg fun η ↦ Real.rpow_nonneg (by positivity) _
  calc ∫ η : E4, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L)
      = (∫ η in E₁, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L)) +
          (∫ η in E₁ᶜ, (1 + ‖η‖) ^ (-L) * (1 + ‖f η‖) ^ (-L)) :=
        (integral_add_compl hE₁ hprod_int).symm
    _ ≤ 2 * ((1 + ‖q‖ / 2) ^ (-L) * ∫ η : E4, (1 + ‖η‖) ^ (-L)) := by linarith
    _ ≤ 2 * (((2 : ℝ) ^ L * (1 + ‖q‖) ^ (-L)) * ∫ η : E4, (1 + ‖η‖) ^ (-L)) := by
        gcongr
        exact rpow_neg_half_le_two_rpow hL_pos.le ‖q‖ (norm_nonneg q)
    _ = (2 * (2 : ℝ) ^ L * ∫ η : E4, (1 + ‖η‖) ^ (-L)) * (1 + ‖q‖) ^ (-L) := by ring

/-- Rapid decay of the convolution kernels `A` and `B`: for every `M : ℝ`, there exists `C ≥ 0`
such that `A(q) + B(q) ≤ C * (1 + ‖q‖) ^ (-M)` for all `q : ℝ⁴`. -/
theorem convA_add_convB_rapid_decay {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    (p M : ℝ) :
    ∃ C ≥ 0, ∀ q : E4, convA χ p q + convB χ p q ≤ C * (1 + ‖q‖) ^ (-M) := by
  let L : ℝ := max M 0 + 5
  have hL4 : (4 : ℝ) < L := by have := le_max_right M 0; dsimp [L]; linarith
  have hfin : (Module.finrank ℝ E4 : ℝ) < L := by
    rw [finrank_euclideanSpace_fin]; norm_num; exact hL4
  have hg_int : Integrable (fun η : E4 ↦ (1 + ‖η‖) ^ (-L)) := integrable_one_add_norm hfin
  obtain ⟨C₀, hC₀, hbound⟩ := aWeight_rapid_decay hχ p L
  let J : ℝ := ∫ η : E4, (1 + ‖η‖) ^ (-L)
  have hJ_nn : 0 ≤ J := integral_nonneg fun η ↦ Real.rpow_nonneg (by positivity) _
  let K : ℝ := 2 * (2 : ℝ) ^ L * J
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨2 * C₀ ^ 2 * K, by positivity, fun q ↦ ?_⟩
  have hA_le : convA χ p q ≤ C₀ ^ 2 * (K * (1 + ‖q‖) ^ (-L)) := by
    rw [convA_def]
    have hpt : ∫ η : E4, aWeight χ p η * aWeight χ p (η + q) ≤
        ∫ η : E4, C₀ ^ 2 * ((1 + ‖η‖) ^ (-L) * (1 + ‖η + q‖) ^ (-L)) := by
      refine integral_mono_of_nonneg (.of_forall fun η ↦ mul_nonneg (aWeight_nonneg χ p η)
        (aWeight_nonneg χ p (η + q))) ?_ (.of_forall fun η ↦ ?_)
      · refine (hg_int.mono' (((continuous_const.add continuous_norm).rpow_const
          (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖η‖).ne')).mul
          ((continuous_const.add (continuous_norm.comp
            (continuous_id.add continuous_const))).rpow_const
            (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖η + q‖).ne'))).aestronglyMeasurable
          (.of_forall fun η ↦ ?_)).const_mul (C₀ ^ 2)
        change ‖(1 + ‖η‖) ^ (-L) * (1 + ‖η + q‖) ^ (-L)‖ ≤ (1 + ‖η‖) ^ (-L)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _))]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
            (by linarith))
      · calc aWeight χ p η * aWeight χ p (η + q)
            ≤ (C₀ * (1 + ‖η‖) ^ (-L)) * (C₀ * (1 + ‖η + q‖) ^ (-L)) :=
              mul_le_mul (hbound η) (hbound (η + q)) (aWeight_nonneg χ p (η + q)) (by positivity)
          _ = C₀ ^ 2 * ((1 + ‖η‖) ^ (-L) * (1 + ‖η + q‖) ^ (-L)) := by ring
    rw [integral_const_mul] at hpt
    refine hpt.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C₀))
    refine integral_rpow_neg_mul_shift_le hL4 q (continuous_id.add continuous_const)
      (hg_int.comp_add_right q) (fun η hη ↦ ?_)
      (integral_add_right_eq_self (fun η : E4 ↦ (1 + ‖η‖) ^ (-L)) q)
    have htri : ‖q‖ ≤ ‖η + q‖ + ‖η‖ := by simpa [add_sub_cancel_left] using norm_sub_le (η + q) η
    linarith
  have hB_le : convB χ p q ≤ C₀ ^ 2 * (K * (1 + ‖q‖) ^ (-L)) := by
    rw [convB_def]
    have hpt : ∫ η : E4, aWeight χ p η * aWeight χ p (q - η) ≤
        ∫ η : E4, C₀ ^ 2 * ((1 + ‖η‖) ^ (-L) * (1 + ‖q - η‖) ^ (-L)) := by
      refine integral_mono_of_nonneg (.of_forall fun η ↦ mul_nonneg (aWeight_nonneg χ p η)
        (aWeight_nonneg χ p (q - η))) ?_ (.of_forall fun η ↦ ?_)
      · refine (hg_int.mono' (((continuous_const.add continuous_norm).rpow_const
          (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖η‖).ne')).mul
          ((continuous_const.add (continuous_norm.comp
            (continuous_const.sub continuous_id))).rpow_const
            (fun η ↦ Or.inl (by positivity : 0 < 1 + ‖q - η‖).ne'))).aestronglyMeasurable
          (.of_forall fun η ↦ ?_)).const_mul (C₀ ^ 2)
        change ‖(1 + ‖η‖) ^ (-L) * (1 + ‖q - η‖) ^ (-L)‖ ≤ (1 + ‖η‖) ^ (-L)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _))]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
            (by linarith))
      · calc aWeight χ p η * aWeight χ p (q - η)
            ≤ (C₀ * (1 + ‖η‖) ^ (-L)) * (C₀ * (1 + ‖q - η‖) ^ (-L)) :=
              mul_le_mul (hbound η) (hbound (q - η)) (aWeight_nonneg χ p (q - η)) (by positivity)
          _ = C₀ ^ 2 * ((1 + ‖η‖) ^ (-L) * (1 + ‖q - η‖) ^ (-L)) := by ring
    rw [integral_const_mul] at hpt
    refine hpt.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C₀))
    refine integral_rpow_neg_mul_shift_le hL4 q (continuous_const.sub continuous_id)
      (hg_int.comp_sub_left q) (fun η hη ↦ ?_)
      (integral_sub_left_eq_self (fun η : E4 ↦ (1 + ‖η‖) ^ (-L)) volume q)
    have htri : ‖q‖ ≤ ‖q - η‖ + ‖η‖ := by simpa [sub_add_cancel] using norm_add_le (q - η) η
    linarith
  have hrpow : (1 + ‖q‖) ^ (-L) ≤ (1 + ‖q‖) ^ (-M) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg q))
      (by have := le_max_left M 0; dsimp [L]; linarith)
  calc convA χ p q + convB χ p q
      ≤ C₀ ^ 2 * (K * (1 + ‖q‖) ^ (-L)) + C₀ ^ 2 * (K * (1 + ‖q‖) ^ (-L)) :=
        add_le_add hA_le hB_le
    _ = (2 * C₀ ^ 2 * K) * (1 + ‖q‖) ^ (-L) := by ring
    _ ≤ (2 * C₀ ^ 2 * K) * (1 + ‖q‖) ^ (-M) := mul_le_mul_of_nonneg_left hrpow (by positivity)

end ConvolutionKernels

/-! ### Lattice shell counting and $\ell^1(\mathbb{Z}^4)$ summability -/

section LatticeSummability

private def boxZ (n : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

private def shellZ (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (boxZ n).filter fun q ↦ Finset.univ.sup (fun i ↦ (q i).natAbs) = n

private lemma mem_boxZ {n : ℕ} {q : Fin 4 → ℤ} :
    q ∈ boxZ n ↔ ∀ i : Fin 4, (q i).natAbs ≤ n := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun i ↦ by omega

private lemma mem_shellZ {n : ℕ} {q : Fin 4 → ℤ} :
    q ∈ shellZ n ↔ Finset.univ.sup (fun i ↦ (q i).natAbs) = n := by
  simp only [shellZ, Finset.mem_filter, mem_boxZ, and_iff_right_iff_imp]
  exact fun h i ↦ (Finset.le_sup (Finset.mem_univ i)).trans_eq h

private lemma card_shellZ_le (n : ℕ) : (shellZ n).card ≤ 8 * (2 * n + 1) ^ 3 := by
  let face : Fin 4 → Finset (Fin 4 → ℤ) := fun i₀ ↦
    Fintype.piFinset fun j : Fin 4 ↦
      if j = i₀ then ({(n : ℤ), -(n : ℤ)} : Finset ℤ) else Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hsub : shellZ n ⊆ Finset.univ.biUnion face := by
    intro q hq
    have hsup := mem_shellZ.mp hq
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i ↦ (q i).natAbs)
    rw [hsup] at hi₀
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    by_cases hj : j = i₀
    · subst hj
      simp only [ite_true, Finset.mem_insert, Finset.mem_singleton]
      exact Int.natAbs_eq_iff.mp hi₀.symm
    · simp only [hj, ite_false, Finset.mem_Icc]
      have hle : (q j).natAbs ≤ n := (Finset.le_sup (Finset.mem_univ j)).trans_eq hsup
      omega
  have hface_card : ∀ i₀ : Fin 4, (face i₀).card ≤ 2 * (2 * n + 1) ^ 3 := fun i₀ ↦ by
    dsimp [face]
    rw [Fintype.card_piFinset]
    have hterm : ∀ j : Fin 4,
        (if j = i₀ then ({(n : ℤ), -(n : ℤ)} : Finset ℤ)
          else Finset.Icc (-(n : ℤ)) (n : ℤ)).card ≤
        if j = i₀ then 2 else 2 * n + 1 := fun j ↦ by
      split_ifs with hj
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · rw [Int.card_Icc]; omega
    calc ∏ j : Fin 4,
          (if j = i₀ then ({(n : ℤ), -(n : ℤ)} : Finset ℤ)
            else Finset.Icc (-(n : ℤ)) (n : ℤ)).card
        ≤ ∏ j : Fin 4, (if j = i₀ then 2 else 2 * n + 1) := by
          gcongr
          exact hterm _
      _ = 2 * (2 * n + 1) ^ 3 := by
          fin_cases i₀ <;> simp [Fin.prod_univ_four] <;> ring
  calc (shellZ n).card
      ≤ (Finset.univ.biUnion face).card := Finset.card_le_card hsub
    _ ≤ ∑ i₀ : Fin 4, (face i₀).card := Finset.card_biUnion_le
    _ ≤ ∑ _i₀ : Fin 4, 2 * (2 * n + 1) ^ 3 := Finset.sum_le_sum fun i₀ _ ↦ hface_card i₀
    _ = 8 * (2 * n + 1) ^ 3 := by simp; ring

private lemma sup_natAbs_le_norm_zVec (q : Fin 4 → ℤ) :
    ((Finset.univ.sup (fun i ↦ (q i).natAbs) : ℕ) : ℝ) ≤ ‖zVec q‖ := by
  refine Nat.cast_le.mpr (Finset.sup_le fun i _ ↦ ?_) |>.trans (Nat.floor_le (norm_nonneg _))
  refine Nat.le_floor ?_
  rw [← Real.sqrt_sq (Nat.cast_nonneg _), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsingle : ‖zVec q i‖ ^ 2 ≤ ∑ j : Fin 4, ‖zVec q j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖zVec q j‖) (Finset.mem_univ i)
  have habs : ((q i).natAbs : ℝ) ^ 2 = ‖zVec q i‖ ^ 2 := by
    rw [zVec_apply, Real.norm_eq_abs, sq_abs, Nat.cast_natAbs]
    norm_cast
    exact sq_abs (q i)
  exact habs ▸ hsingle

/-- Summability of `(1 + ‖zVec q‖) ^ (-2 * M)` over `q ∈ ℤ⁴` whenever `M > 2`. -/
theorem summable_one_add_norm_zVec_rpow_neg {M : ℝ} (hM : 2 < M) :
    Summable (fun q : Fin 4 → ℤ ↦ (1 + ‖zVec q‖) ^ (-2 * M)) := by
  let g : ℕ → ℝ := fun n ↦ (8 * ((2 * n + 1 : ℕ) : ℝ) ^ 3) * ((n + 1 : ℕ) : ℝ) ^ (-2 * M)
  have hg_summ : Summable g := by
    have hp : 1 < 2 * M - 3 := by linarith
    have hpser : Summable (fun n : ℕ ↦ 64 * (((n + 1 : ℕ) : ℝ) ^ (2 * M - 3))⁻¹) :=
      ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 * M - 3))⁻¹)).mpr
        (Real.summable_nat_rpow_inv.mpr hp)).mul_left 64
    refine hpser.of_nonneg_of_le (fun n ↦ by dsimp [g]; positivity) (fun n ↦ ?_)
    dsimp [g]
    have hx_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h2n : ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcub : 8 * ((2 * n + 1 : ℕ) : ℝ) ^ 3 ≤ 64 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
      calc 8 * ((2 * n + 1 : ℕ) : ℝ) ^ 3
          ≤ 8 * (2 * ((n + 1 : ℕ) : ℝ)) ^ 3 := by gcongr
        _ = 64 * ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
    calc (8 * ((2 * n + 1 : ℕ) : ℝ) ^ 3) * ((n + 1 : ℕ) : ℝ) ^ (-2 * M)
        ≤ (64 * ((n + 1 : ℕ) : ℝ) ^ 3) * ((n + 1 : ℕ) : ℝ) ^ (-2 * M) :=
          mul_le_mul_of_nonneg_right hcub (Real.rpow_nonneg hx_pos.le _)
      _ = 64 * (((n + 1 : ℕ) : ℝ) ^ (3 : ℕ) * ((n + 1 : ℕ) : ℝ) ^ (-2 * M)) := by ring
      _ = 64 * (((n + 1 : ℕ) : ℝ) ^ (2 * M - 3))⁻¹ := by
          rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 3, ← Real.rpow_add hx_pos,
            ← Real.rpow_neg hx_pos.le]
          congr 2; push_cast; ring
  refine summable_of_sum_le (c := ∑' n : ℕ, g n) (fun q ↦ Real.rpow_nonneg (by positivity) _)
    fun s ↦ ?_
  let fsup : (Fin 4 → ℤ) → ℕ := fun q ↦ Finset.univ.sup fun i ↦ (q i).natAbs
  let N : ℕ := s.sup fsup
  have hsub : s ⊆ (Finset.range (N + 1)).biUnion shellZ := fun q hq ↦ Finset.mem_biUnion.mpr
    ⟨fsup q, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fsup) hq)),
      mem_shellZ.mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) shellZ :=
    fun m _ n _ hne ↦ Finset.disjoint_left.mpr fun q hm hn ↦
      hne ((mem_shellZ.mp hm).symm.trans (mem_shellZ.mp hn))
  calc ∑ q ∈ s, (1 + ‖zVec q‖) ^ (-2 * M)
      ≤ ∑ q ∈ (Finset.range (N + 1)).biUnion shellZ, (1 + ‖zVec q‖) ^ (-2 * M) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
    _ = ∑ n ∈ Finset.range (N + 1), ∑ q ∈ shellZ n, (1 + ‖zVec q‖) ^ (-2 * M) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ n ∈ Finset.range (N + 1), g n := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hterm : ∀ q ∈ shellZ n, (1 + ‖zVec q‖) ^ (-2 * M) ≤ ((n + 1 : ℕ) : ℝ) ^ (-2 * M) :=
          fun q hq ↦ by
            have hn_le : ((n + 1 : ℕ) : ℝ) ≤ 1 + ‖zVec q‖ := by
              have hsup := sup_natAbs_le_norm_zVec q
              rw [mem_shellZ.mp hq] at hsup
              push_cast; linarith
            exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.succ_pos n)) hn_le
              (by linarith)
        calc ∑ q ∈ shellZ n, (1 + ‖zVec q‖) ^ (-2 * M)
            ≤ ∑ _q ∈ shellZ n, ((n + 1 : ℕ) : ℝ) ^ (-2 * M) := Finset.sum_le_sum hterm
          _ = ((shellZ n).card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-2 * M) := by simp
          _ ≤ g n := by
              dsimp [g]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              exact_mod_cast card_shellZ_le n
    _ ≤ ∑' n : ℕ, g n := hg_summ.sum_le_tsum _ (fun n _ ↦ by dsimp [g]; positivity)

/-- Summability of `A(zVec q) ^ 2` over `q ∈ ℤ⁴` (`A|_{ℤ⁴} ∈ ℓ²(ℤ⁴)`). -/
theorem summable_convA_sq_zVec {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (p : ℝ) :
    Summable (fun q : Fin 4 → ℤ ↦ convA χ p (zVec q) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := convA_add_convB_rapid_decay hχ p 3
  refine ((summable_one_add_norm_zVec_rpow_neg (by norm_num : (2 : ℝ) < 3)).mul_left
    (C ^ 2)).of_nonneg_of_le (fun q ↦ sq_nonneg _) (fun q ↦ ?_)
  have h1q : 0 ≤ 1 + ‖zVec q‖ := add_nonneg zero_le_one (norm_nonneg _)
  have hAq : convA χ p (zVec q) ≤ C * (1 + ‖zVec q‖) ^ (-3 : ℝ) := by
    linarith [hbound (zVec q), convB_nonneg χ p (zVec q)]
  calc convA χ p (zVec q) ^ 2
      ≤ (C * (1 + ‖zVec q‖) ^ (-3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (convA_nonneg χ p (zVec q)) hAq 2
    _ = C ^ 2 * ((1 + ‖zVec q‖) ^ (-3 : ℝ)) ^ 2 := by ring
    _ = C ^ 2 * (1 + ‖zVec q‖) ^ (-2 * (3 : ℝ)) := by
        rw [← Real.rpow_natCast ((1 + ‖zVec q‖) ^ (-3 : ℝ)) 2, ← Real.rpow_mul h1q]
        congr 2; push_cast; ring

/-- Summability of `B(zVec q) ^ 2` over `q ∈ ℤ⁴` (`B|_{ℤ⁴} ∈ ℓ²(ℤ⁴)`). -/
theorem summable_convB_sq_zVec {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ) (p : ℝ) :
    Summable (fun q : Fin 4 → ℤ ↦ convB χ p (zVec q) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := convA_add_convB_rapid_decay hχ p 3
  refine ((summable_one_add_norm_zVec_rpow_neg (by norm_num : (2 : ℝ) < 3)).mul_left
    (C ^ 2)).of_nonneg_of_le (fun q ↦ sq_nonneg _) (fun q ↦ ?_)
  have h1q : 0 ≤ 1 + ‖zVec q‖ := add_nonneg zero_le_one (norm_nonneg _)
  have hBq : convB χ p (zVec q) ≤ C * (1 + ‖zVec q‖) ^ (-3 : ℝ) := by
    linarith [hbound (zVec q), convA_nonneg χ p (zVec q)]
  calc convB χ p (zVec q) ^ 2
      ≤ (C * (1 + ‖zVec q‖) ^ (-3 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (convB_nonneg χ p (zVec q)) hBq 2
    _ = C ^ 2 * ((1 + ‖zVec q‖) ^ (-3 : ℝ)) ^ 2 := by ring
    _ = C ^ 2 * (1 + ‖zVec q‖) ^ (-2 * (3 : ℝ)) := by
        rw [← Real.rpow_natCast ((1 + ‖zVec q‖) ^ (-3 : ℝ)) 2, ← Real.rpow_mul h1q]
        congr 2; push_cast; ring

end LatticeSummability

/-! ### Off-diagonal covariance and pseudo-covariance decay bounds -/

section OffDiagonalCovarianceBounds

private lemma exists_spectralDensity4_le_const_mul_maternDiagVar
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    ∃ C_diag : ℝ, 0 < C_diag ∧ ∀ k : Fin 4 → ℕ,
      maternSpectralDensity4 σ α ν (kVec k) ≤ C_diag * maternDiagVar χ σ α ν k := by
  let c : ℝ := cutoffEnergy χ
  have hc : 0 < c := cutoffEnergy_pos hχ
  have hev := (tendsto_maternDiagVar_div_spectralDensity hχ hσ hα hν).eventually
    (Ioi_mem_nhds (half_lt_self hc))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hev)
  let R₀ : ℕ := Nat.ceil (max R 0) + 1
  let B : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 ↦ Finset.range R₀
  let C_box : ℝ := ∑ k ∈ B, maternSpectralDensity4 σ α ν (kVec k) / maternDiagVar χ σ α ν k
  refine ⟨max (2 / c) C_box, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : R₀ ≤ Finset.univ.sup k
  · have hRk : R ≤ ‖kVec k‖ := by
      have h1 : R ≤ (R₀ : ℝ) := by
        have := (le_max_left R 0).trans (Nat.le_ceil (max R 0))
        dsimp [R₀]; push_cast; linarith
      exact h1.trans ((Nat.cast_le.mpr hk).trans (sup_le_norm_kVec k))
    have hgt : c / 2 < maternDiagVar χ σ α ν k / maternSpectralDensity4 σ α ν (kVec k) :=
      hR ‖kVec k‖ hRk k rfl
    have hfpos := maternSpectralDensity4_pos hσ hα hν (kVec k)
    rw [lt_div_iff₀ hfpos] at hgt
    have hle : maternSpectralDensity4 σ α ν (kVec k) ≤ (2 / c) * maternDiagVar χ σ α ν k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (maternDiagVar_pos hχ hσ hα hν k).le)
  · push Not at hk
    have hkB : k ∈ B := Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hk)
    have hle_box : maternSpectralDensity4 σ α ν (kVec k) / maternDiagVar χ σ α ν k ≤ C_box :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (maternSpectralDensity4_pos hσ hα hν _).le
        (maternDiagVar_pos hχ hσ hα hν j).le) hkB
    rw [div_le_iff₀ (maternDiagVar_pos hχ hσ hα hν k)] at hle_box
    exact hle_box.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (maternDiagVar_pos hχ hσ hα hν k).le)

private lemma maternSpectralDensity4_sub_mul_chiHat_le
    {χ : E4 → ℝ} {σ α ν C_diag : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (hC_diag : 0 < C_diag)
    (hdiag : ∀ k : Fin 4 → ℕ,
      maternSpectralDensity4 σ α ν (kVec k) ≤ C_diag * maternDiagVar χ σ α ν k)
    (k ℓ : Fin 4 → ℕ) (η ζ : E4)
    (hζ : ‖(-kVec ℓ) - (kVec k - η)‖ = ‖ζ‖ ∨ ‖kVec ℓ - (kVec k - η)‖ = ‖ζ‖) :
    maternSpectralDensity4 σ α ν (kVec k - η) * ‖chiHat χ η‖ * ‖chiHat χ ζ‖ ≤
      (((max (α ^ 2) 1) / (min (α ^ 2) 1 / 2)) ^ (ν + 2) * C_diag *
        √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ)) *
        (aWeight χ (ν + 2) η * aWeight χ (ν + 2) ζ) := by
  let p : ℝ := ν + 2
  let C_rat : ℝ := ((max (α ^ 2) 1) / (min (α ^ 2) 1 / 2)) ^ p
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hC_rat_pos : 0 < C_rat := by dsimp [C_rat]; positivity
  set f_k : ℝ := maternSpectralDensity4 σ α ν (kVec k)
  set f_ℓ : ℝ := maternSpectralDensity4 σ α ν (kVec ℓ)
  set f_η : ℝ := maternSpectralDensity4 σ α ν (kVec k - η)
  have hfk_pos : 0 < f_k := maternSpectralDensity4_pos hσ hα hν (kVec k)
  have hfℓ_pos : 0 < f_ℓ := maternSpectralDensity4_pos hσ hα hν (kVec ℓ)
  have hfη_nn : 0 ≤ f_η := (maternSpectralDensity4_pos hσ hα hν (kVec k - η)).le
  have hb₁ : f_η ≤ C_rat * (1 + ‖η‖) ^ (2 * p) * f_k := by
    have hrat := maternSpectralDensity4_ratio_bound hσ hα hν (kVec k - η) (kVec k)
    rw [sub_sub_cancel, div_le_iff₀ hfk_pos] at hrat
    simpa [f_η, f_k, C_rat, p, mul_assoc] using hrat
  have hb₂ : f_η ≤ C_rat * (1 + ‖ζ‖) ^ (2 * p) * f_ℓ := by
    rcases hζ with hneg | hpos
    · have hrat := maternSpectralDensity4_ratio_bound hσ hα hν (kVec k - η) (-kVec ℓ)
      rw [maternSpectralDensity4_neg, hneg, div_le_iff₀ hfℓ_pos] at hrat
      simpa [f_η, f_ℓ, C_rat, p, mul_assoc] using hrat
    · have hrat := maternSpectralDensity4_ratio_bound hσ hα hν (kVec k - η) (kVec ℓ)
      rw [hpos, div_le_iff₀ hfℓ_pos] at hrat
      simpa [f_η, f_ℓ, C_rat, p, mul_assoc] using hrat
  have hsq_le : f_η ^ 2 ≤ (C_rat * (1 + ‖η‖) ^ p * (1 + ‖ζ‖) ^ p * √(f_k * f_ℓ)) ^ 2 := by
    have h1η : 0 ≤ 1 + ‖η‖ := add_nonneg zero_le_one (norm_nonneg _)
    have h1ζ : 0 ≤ 1 + ‖ζ‖ := add_nonneg zero_le_one (norm_nonneg _)
    have hp2_η : ((1 + ‖η‖) ^ p) ^ 2 = (1 + ‖η‖) ^ (2 * p) := by
      rw [← Real.rpow_natCast ((1 + ‖η‖) ^ p) 2, ← Real.rpow_mul h1η]; congr 1; push_cast; ring
    have hp2_ζ : ((1 + ‖ζ‖) ^ p) ^ 2 = (1 + ‖ζ‖) ^ (2 * p) := by
      rw [← Real.rpow_natCast ((1 + ‖ζ‖) ^ p) 2, ← Real.rpow_mul h1ζ]; congr 1; push_cast; ring
    calc f_η ^ 2
        = f_η * f_η := sq f_η
      _ ≤ (C_rat * (1 + ‖η‖) ^ (2 * p) * f_k) * (C_rat * (1 + ‖ζ‖) ^ (2 * p) * f_ℓ) :=
          mul_le_mul hb₁ hb₂ hfη_nn (by positivity)
      _ = C_rat ^ 2 * ((1 + ‖η‖) ^ p) ^ 2 * ((1 + ‖ζ‖) ^ p) ^ 2 * (√(f_k * f_ℓ)) ^ 2 := by
          rw [hp2_η, hp2_ζ, Real.sq_sqrt (mul_pos hfk_pos hfℓ_pos).le]; ring
      _ = (C_rat * (1 + ‖η‖) ^ p * (1 + ‖ζ‖) ^ p * √(f_k * f_ℓ)) ^ 2 := by ring
  have hfη_le : f_η ≤ C_rat * (1 + ‖η‖) ^ p * (1 + ‖ζ‖) ^ p * √(f_k * f_ℓ) := by
    have hrhs_nn : 0 ≤ C_rat * (1 + ‖η‖) ^ p * (1 + ‖ζ‖) ^ p * √(f_k * f_ℓ) := by positivity
    rw [← Real.sqrt_sq hfη_nn, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hsqrt_le : √(f_k * f_ℓ) ≤
      C_diag * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
    have hprod : f_k * f_ℓ ≤
        C_diag ^ 2 * (maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
      calc f_k * f_ℓ
          ≤ (C_diag * maternDiagVar χ σ α ν k) * (C_diag * maternDiagVar χ σ α ν ℓ) :=
            mul_le_mul (hdiag k) (hdiag ℓ) hfℓ_pos.le (hfk_pos.le.trans (hdiag k))
        _ = C_diag ^ 2 * (maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by ring
    calc √(f_k * f_ℓ)
        ≤ √(C_diag ^ 2 * (maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ)) :=
          Real.sqrt_le_sqrt hprod
      _ = C_diag * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
          rw [Real.sqrt_mul (sq_nonneg C_diag), Real.sqrt_sq hC_diag.le]
  calc f_η * ‖chiHat χ η‖ * ‖chiHat χ ζ‖
      = f_η * (‖chiHat χ η‖ * ‖chiHat χ ζ‖) := by ring
    _ ≤ (C_rat * (1 + ‖η‖) ^ p * (1 + ‖ζ‖) ^ p * √(f_k * f_ℓ)) *
          (‖chiHat χ η‖ * ‖chiHat χ ζ‖) :=
        mul_le_mul_of_nonneg_right hfη_le (by positivity)
    _ ≤ (C_rat * (1 + ‖η‖) ^ p * (1 + ‖ζ‖) ^ p *
          (C_diag * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ))) *
          (‖chiHat χ η‖ * ‖chiHat χ ζ‖) := by gcongr
    _ = (C_rat * C_diag * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ)) *
          (((1 + ‖η‖) ^ p * ‖chiHat χ η‖) * ((1 + ‖ζ‖) ^ p * ‖chiHat χ ζ‖)) := by ring
    _ = (((max (α ^ 2) 1) / (min (α ^ 2) 1 / 2)) ^ (ν + 2) * C_diag *
          √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ)) *
          (aWeight χ (ν + 2) η * aWeight χ (ν + 2) ζ) := by
        rw [aWeight_def, aWeight_def]

/-- Off-diagonal decay bounds for the localized Matérn covariance `maternSigma` and
pseudo-covariance `maternPi`:
`‖Σ(k, ℓ)‖ ≤ C * A(ℓ - k) * √(v(k) v(ℓ))` and `‖Π(k, ℓ)‖ ≤ C * B(k + ℓ) * √(v(k) v(ℓ))`. -/
theorem off_diagonal_maternSigma_maternPi_bounds
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ k ℓ : Fin 4 → ℕ,
      ‖maternSigma χ σ α ν k ℓ‖ ≤
        C * convA χ (ν + 2) (kVec ℓ - kVec k) *
          √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) ∧
      ‖maternPi χ σ α ν k ℓ‖ ≤
        C * convB χ (ν + 2) (kVec k + kVec ℓ) *
          √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
  obtain ⟨C_diag, hC_diag, hdiag⟩ :=
    exists_spectralDensity4_le_const_mul_maternDiagVar hχ hσ hα hν
  let C_rat : ℝ := ((max (α ^ 2) 1) / (min (α ^ 2) 1 / 2)) ^ (ν + 2)
  have hC_rat : 0 < C_rat := by dsimp [C_rat]; positivity
  let C : ℝ := ((2 * π) ^ 4)⁻¹ * C_rat * C_diag
  refine ⟨C, by positivity, fun k ℓ ↦ ⟨?_, ?_⟩⟩
  · set q : E4 := kVec ℓ - kVec k
    have hshift : maternSigma χ σ α ν k ℓ = ((2 * π) ^ 4)⁻¹ • ∫ η : E4,
        (maternSpectralDensity4 σ α ν (kVec k - η) : ℂ) * chiHat χ η *
          star (chiHat χ (η + q)) := by
      rw [maternSigma_def, ← integral_sub_left_eq_self (fun ξ : E4 ↦
        (maternSpectralDensity4 σ α ν ξ : ℂ) * chiHat χ (kVec k - ξ) *
          star (chiHat χ (kVec ℓ - ξ))) volume (kVec k)]
      congr 1
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      have hsub1 : kVec k - (kVec k - η) = η := sub_sub_cancel (kVec k) η
      have hsub2 : kVec ℓ - (kVec k - η) = η + q := by dsimp [q]; abel
      rw [hsub1, hsub2]
    rw [hshift, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
    let K_pref : ℝ := C_rat * C_diag * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ)
    have hint_le : ∫ η : E4,
        ‖(maternSpectralDensity4 σ α ν (kVec k - η) : ℂ) * chiHat χ η *
          star (chiHat χ (η + q))‖ ≤
        K_pref * convA χ (ν + 2) q := by
      rw [convA_def, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_aWeight_mul_add hχ (ν + 2) q).const_mul K_pref) (.of_forall fun η ↦ ?_)
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (maternSpectralDensity4_pos hσ hα hν _).le, norm_star]
      exact maternSpectralDensity4_sub_mul_chiHat_le hσ hα hν hC_diag hdiag k ℓ η (η + q)
        (Or.inr (by dsimp [q]; congr 1; abel))
    calc ((2 * π) ^ 4)⁻¹ * ∫ η : E4,
          ‖(maternSpectralDensity4 σ α ν (kVec k - η) : ℂ) * chiHat χ η *
            star (chiHat χ (η + q))‖
        ≤ ((2 * π) ^ 4)⁻¹ * (K_pref * convA χ (ν + 2) q) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C * convA χ (ν + 2) q * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
          dsimp [C, K_pref, C_rat]; ring
  · set r : E4 := kVec k + kVec ℓ
    have hshift : maternPi χ σ α ν k ℓ = ((2 * π) ^ 4)⁻¹ • ∫ η : E4,
        (maternSpectralDensity4 σ α ν (kVec k - η) : ℂ) * chiHat χ η * chiHat χ (r - η) := by
      rw [maternPi_def, ← integral_sub_left_eq_self (fun ξ : E4 ↦
        (maternSpectralDensity4 σ α ν ξ : ℂ) * chiHat χ (kVec k - ξ) *
          chiHat χ (kVec ℓ + ξ)) volume (kVec k)]
      congr 1
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      have hsub1 : kVec k - (kVec k - η) = η := sub_sub_cancel (kVec k) η
      have hsub2 : kVec ℓ + (kVec k - η) = r - η := by dsimp [r]; abel
      rw [hsub1, hsub2]
    rw [hshift, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
    let K_pref : ℝ := C_rat * C_diag * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ)
    have hint_le : ∫ η : E4,
        ‖(maternSpectralDensity4 σ α ν (kVec k - η) : ℂ) * chiHat χ η * chiHat χ (r - η)‖ ≤
        K_pref * convB χ (ν + 2) r := by
      rw [convB_def, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_aWeight_mul_sub hχ (ν + 2) r).const_mul K_pref) (.of_forall fun η ↦ ?_)
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (maternSpectralDensity4_pos hσ hα hν _).le]
      refine maternSpectralDensity4_sub_mul_chiHat_le hσ hα hν hC_diag hdiag k ℓ η (r - η)
        (Or.inl ?_)
      rw [← norm_neg]
      congr 1; dsimp [r]; abel
    calc ((2 * π) ^ 4)⁻¹ * ∫ η : E4,
          ‖(maternSpectralDensity4 σ α ν (kVec k - η) : ℂ) * chiHat χ η * chiHat χ (r - η)‖
        ≤ ((2 * π) ^ 4)⁻¹ * (K_pref * convB χ (ν + 2) r) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C * convB χ (ν + 2) r * √(maternDiagVar χ σ α ν k * maternDiagVar χ σ α ν ℓ) := by
          dsimp [C, K_pref, C_rat]; ring

end OffDiagonalCovarianceBounds

end Papers.arxiv_2603_23959

end
