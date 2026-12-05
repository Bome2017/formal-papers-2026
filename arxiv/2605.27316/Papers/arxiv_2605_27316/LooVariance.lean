module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.LooEstimator

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Leave-One-Out Baseline Error, Alignment Coefficient, and Variance Helpers

This module develops the sample-average variance formulas, fourth-moment integrability for `(U, V)`,
bounds on the optimal constant baseline `b⋆` and alignment coefficient `R²`, and the `L²` baseline
approximation error bound `looBaselineRest_err_integral` for `arXiv:2605.27316v1`. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.27316».looErrorBound`,
  `Papers.«arxiv-2605.27316».looSimplifiedConst`: explicit ridge/finite-sample baseline remainder
  and its `O(B^(-1/4))` coefficient.
- `Papers.«arxiv-2605.27316».zero_le_R2Alignment`,
  `Papers.«arxiv-2605.27316».one_sub_R2Alignment_mul`: alignment coefficient bounds `0 ≤ R² ≤ 1`
  and the `(1 - R²) * g_*² * I * S₂(Σ)` residual identity.
- `Papers.«arxiv-2605.27316».looBaselineRest_err_integral`: MSE bound for `b⋆ - looBaselineRest`.

## Source correspondence

- `arXiv:2605.27316v1`, Section 4 (`\label{lem:loo-second-moment}`, `\label{thm:loo-simplified}`)
  and Appendix B.6 (`\label{app:loo-second-moment}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section LooVarianceHelpers

private lemma integral_sq_avg_sub_mean {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {s : ℕ} (hs : 1 ≤ s) (φ : E → ℝ)
    (hφ_meas : AEStronglyMeasurable φ ν) (hφ2 : Integrable (fun x ↦ φ x ^ 2) ν) :
    let m : ℝ := ∫ x, φ x ∂ν
    Integrable (fun y : Fin s → E ↦ ((s : ℝ)⁻¹ * ∑ i : Fin s, (φ (y i) - m)) ^ 2)
        (Measure.pi fun _ : Fin s ↦ ν) ∧
      ∫ y : Fin s → E, ((s : ℝ)⁻¹ * ∑ i : Fin s, (φ (y i) - m)) ^ 2
          ∂(Measure.pi fun _ : Fin s ↦ ν) =
        (s : ℝ)⁻¹ * ∫ x, (φ x - m) ^ 2 ∂ν := by
  intro m
  have hφ : Integrable φ ν :=
    ((integrable_const (1 / 2 : ℝ)).add (hφ2.const_mul (1 / 2))).mono'
      hφ_meas (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (1 - |φ x|), sq_abs (φ x)])
  let ψ : E → ℝ := fun x ↦ φ x - m
  have hψ_int : Integrable ψ ν := hφ.sub (integrable_const m)
  have hψ_mean : ∫ x, ψ x ∂ν = 0 := by
    have hs_eq := integral_sub hφ (integrable_const m)
    change (∫ x, ψ x ∂ν) = (∫ x, φ x ∂ν) - ∫ _x, m ∂ν at hs_eq
    rw [hs_eq, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hψ2_int : Integrable (fun x ↦ ψ x ^ 2) ν := by
    refine ((hφ2.const_mul 2).add (integrable_const (2 * m ^ 2))).mono'
      (hψ_int.aestronglyMeasurable.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (φ x + m)]
  have hdiag : ∀ i : Fin s,
      Integrable (fun y : Fin s → E ↦ ψ (y i) ^ 2) (Measure.pi fun _ : Fin s ↦ ν) ∧
      ∫ y : Fin s → E, ψ (y i) ^ 2 ∂(Measure.pi fun _ : Fin s ↦ ν) = ∫ x, ψ x ^ 2 ∂ν := fun i ↦
    ⟨integrable_comp_eval (μ := fun _ : Fin s ↦ ν) (i := i) hψ2_int,
      integral_comp_eval (μ := fun _ : Fin s ↦ ν) (i := i) hψ2_int.aestronglyMeasurable⟩
  have hoff : ∀ i j : Fin s, i ≠ j →
      Integrable (fun y : Fin s → E ↦ ψ (y i) * ψ (y j)) (Measure.pi fun _ : Fin s ↦ ν) ∧
      ∫ y : Fin s → E, ψ (y i) * ψ (y j) ∂(Measure.pi fun _ : Fin s ↦ ν) = 0 := fun i j hij ↦ by
    let α : Fin s → E → ℝ :=
      Function.update (Function.update (fun _ _ ↦ (1 : ℝ)) i ψ) j ψ
    have hα_j : α j = ψ := Function.update_self ..
    have hα_i : α i = ψ := by dsimp only [α]; rw [Function.update_of_ne hij, Function.update_self]
    have hα_other : ∀ k : Fin s, k ≠ i → k ≠ j → α k = fun _ ↦ (1 : ℝ) := fun k hki hkj ↦ by
      simp [α, hki, hkj]
    have heq : (fun y : Fin s → E ↦ ψ (y i) * ψ (y j)) = fun y ↦ ∏ k : Fin s, α k (y k) := by
      ext y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), hα_i, hα_j]
      have h1 : ∏ k ∈ (Finset.univ.erase i).erase j, α k (y k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          rw [hα_other k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
            (Finset.ne_of_mem_erase hk)]
      rw [h1, mul_one]
    have hα_int : ∀ k : Fin s, Integrable (α k) ν := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; rw [hα_j]; exact hψ_int
      · by_cases hki : k = i
        · subst hki; rw [hα_i]; exact hψ_int
        · rw [hα_other k hki hkj]; exact integrable_const 1
    rw [heq]
    refine ⟨Integrable.fintype_prod hα_int, ?_⟩
    rw [integral_fintype_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hα_i, hψ_mean, zero_mul]
  have heq : (fun y : Fin s → E ↦ ((s : ℝ)⁻¹ * ∑ i : Fin s, (φ (y i) - m)) ^ 2) =
      fun y ↦ (s : ℝ)⁻¹ ^ 2 * (∑ i : Fin s, ψ (y i) ^ 2 +
        ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, ψ (y i) * ψ (y j)) := by
    funext y
    rw [mul_pow, sq (∑ i : Fin s, (φ (y i) - m)), Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    have hsplit : ∑ i : Fin s, ∑ j : Fin s, ψ (y i) * ψ (y j) =
        ∑ i : Fin s, (ψ (y i) * ψ (y i) + ∑ j ∈ Finset.univ.erase i, ψ (y i) * ψ (y j)) :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hsplit, Finset.sum_add_distrib]
    simp_rw [← sq]
  have hint1 : Integrable (fun y : Fin s → E ↦ ∑ i : Fin s, ψ (y i) ^ 2)
      (Measure.pi fun _ : Fin s ↦ ν) := integrable_finsetSum _ fun i _ ↦ (hdiag i).1
  have hint2 : Integrable (fun y : Fin s → E ↦
      ∑ i : Fin s, ∑ j ∈ Finset.univ.erase i, ψ (y i) * ψ (y j))
      (Measure.pi fun _ : Fin s ↦ ν) :=
    integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j hj ↦ (hoff i j (Finset.ne_of_mem_erase hj).symm).1
  rw [heq]
  refine ⟨(hint1.add hint2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add hint1 hint2,
    integral_finsetSum _ fun i _ ↦ (hdiag i).1,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
      (hoff i j (Finset.ne_of_mem_erase hj).symm).1]
  have hsum1 : ∑ i : Fin s, ∫ y, ψ (y i) ^ 2 ∂(Measure.pi fun _ : Fin s ↦ ν) =
      (s : ℝ) * ∫ x, ψ x ^ 2 ∂ν := by
    simp_rw [(hdiag _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : ∑ i : Fin s, ∫ y, ∑ j ∈ Finset.univ.erase i, ψ (y i) * ψ (y j)
      ∂(Measure.pi fun _ : Fin s ↦ ν) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ (hoff i j (Finset.ne_of_mem_erase hj).symm).1]
    exact Finset.sum_eq_zero fun j hj ↦ (hoff i j (Finset.ne_of_mem_erase hj).symm).2
  rw [hsum1, hsum2, add_zero]
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hsne]
  rfl

private lemma integral_sub_mean_sq_le {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (φ : E → ℝ) (hφ_meas : AEStronglyMeasurable φ ν)
    (hφ2 : Integrable (fun x ↦ φ x ^ 2) ν) :
    ∫ x, (φ x - ∫ y, φ y ∂ν) ^ 2 ∂ν ≤ ∫ x, φ x ^ 2 ∂ν := by
  set m : ℝ := ∫ y, φ y ∂ν
  have hφ : Integrable φ ν :=
    ((integrable_const (1 / 2 : ℝ)).add (hφ2.const_mul (1 / 2))).mono'
      hφ_meas (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (1 - |φ x|), sq_abs (φ x)])
  have heq : (fun x ↦ (φ x - m) ^ 2) = fun x ↦ (φ x ^ 2 - 2 * m * φ x) + m ^ 2 :=
    funext fun x ↦ by ring
  have hadd := integral_add (μ := ν) (f := fun x ↦ φ x ^ 2 - 2 * m * φ x) (g := fun _ ↦ m ^ 2)
    (hφ2.sub (hφ.const_mul (2 * m))) (integrable_const _)
  have hsub := integral_sub (μ := ν) (f := fun x ↦ φ x ^ 2) (g := fun x ↦ 2 * m * φ x)
    hφ2 (hφ.const_mul (2 * m))
  rw [heq, hadd, hsub, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (∫ x, φ x ^ 2 ∂ν) - 2 * m * m + m ^ 2 ≤ ∫ x, φ x ^ 2 ∂ν
  nlinarith [sq_nonneg m]

/-- Integrability of `h * ‖S‖²`, `h² * ‖S‖²`, and fourth-moment integrability of `(h * ‖S‖²)²`
under `prodKernelMeasure`. -/
lemma integrable_looV_and_looU {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    let ν := prodKernelMeasure d p μ σ
    Integrable (fun x ↦ truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2) ν ∧
      Integrable (fun x ↦ (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2) ν ∧
      Integrable (fun x ↦ (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2) ^ 2) ν ∧
      ∫ x, (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2) ^ 2 ∂ν ≤
        gMax ^ 2 * ((d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) := by
  intro ν
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec hreg μ σ
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  have h4 := integrable_norm_pow_four_scoreVec_prodKernelMeasure hreg hM4 μ hσ
  have hU_int : Integrable (fun x ↦ truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2) ν := by
    refine (h2.const_mul gMax).mono' (htr.mul (hsc.norm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hx0 := truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x
    have hxM := truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hxM (sq_nonneg _)
  have hU2_int : Integrable (fun x ↦ (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2) ν := by
    refine (h2.const_mul (gMax ^ 2)).mono'
      ((htr.pow_const 2).mul (hsc.norm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hx0 := truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x
    have hxM := truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hxM) (sq_nonneg _)
  have hUsq_int : Integrable (fun x ↦ (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2) ^ 2) ν := by
    refine (h4.1.const_mul (gMax ^ 2)).mono'
      ((htr.mul (hsc.norm.pow_const 2)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hx0 := truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x
    have hxM := truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hxM) (pow_nonneg (norm_nonneg _) 4)
  have hUsq_bd : ∫ x, (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2) ^ 2 ∂ν ≤
      gMax ^ 2 * ((d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) := by
    calc ∫ x, (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2) ^ 2 ∂ν
        ≤ ∫ x, gMax ^ 2 * ‖scoreVec d p μ σ x‖ ^ 4 ∂ν := by
          refine integral_mono hUsq_int (h4.1.const_mul (gMax ^ 2)) fun x ↦ ?_
          have hx0 := truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x
          have hxM := truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hxM)
            (pow_nonneg (norm_nonneg _) 4)
      _ = gMax ^ 2 * ∫ x, ‖scoreVec d p μ σ x‖ ^ 4 ∂ν := integral_const_mul _ _
      _ ≤ gMax ^ 2 * ((d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) :=
          mul_le_mul_of_nonneg_left h4.2 (sq_nonneg _)
  exact ⟨hU_int, hU2_int, hUsq_int, hUsq_bd⟩

/-- Pointwise bounds `0 ≤ b⋆ ≤ gMax` on the variance-optimal baseline `b⋆ = μ_U / μ_V`. -/
lemma looOptBaseline_bounds {d : ℕ} (hd : 1 ≤ d) {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    let ν := prodKernelMeasure d p μ σ
    let μU := ∫ x, truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν
    let μV := ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂ν
    0 ≤ μU / μV ∧ μU / μV ≤ gMax := by
  intro ν μU μV
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  obtain ⟨hU_int, _, _, _⟩ := integrable_looV_and_looU hS hf hreg hg_mono hgMax hg_bound
    hM4 hσ μ
  have hμV_pos := integral_norm_sq_scoreVec_pos hd hreg μ hσ
  refine ⟨div_nonneg (integral_nonneg fun x ↦ mul_nonneg
      (truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x) (sq_nonneg _)) hμV_pos.le, ?_⟩
  rw [div_le_iff₀ hμV_pos]
  calc μU ≤ ∫ x, gMax * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν :=
        integral_mono hU_int (h2.const_mul gMax) fun x ↦
          mul_le_mul_of_nonneg_right (truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x)
            (sq_nonneg _)
    _ = gMax * μV := integral_const_mul _ _

lemma zero_le_R2Alignment {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (θ : ℝ)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ R2Alignment d S f p g θ σ μ := by
  rw [R2Alignment_def]
  exact div_nonneg (sq_nonneg _) (mul_nonneg
    (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (integral_nonneg fun x ↦ sq_nonneg _))

/-- Alignment coefficient upper bound `R² ≤ 1` and exact variance-reduction residual bound. -/
lemma one_sub_R2Alignment_mul {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    let ν := prodKernelMeasure d p μ σ
    let μU := ∫ x, truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν
    let μV := ∫ x, ‖scoreVec d p μ σ x‖ ^ 2 ∂ν
    let bStar := μU / μV
    R2Alignment d S f p g θ σ μ ≤ 1 ∧
      ∫ x, (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν ≤
        (1 - R2Alignment d S f p g θ σ μ) * gMax ^ 2 * I * scaleSumSq d σ := by
  intro ν μU μV bStar
  have h2 := integrable_norm_sq_scoreVec_prodKernelMeasure hreg μ hσ
  obtain ⟨hU_int, hU2_int, _, _⟩ := integrable_looV_and_looU hS hf hreg hg_mono hgMax hg_bound
    hM4 hσ μ
  have hμV_pos := integral_norm_sq_scoreVec_pos hd hreg μ hσ
  have hexp : (fun x ↦ (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2) =
      fun x ↦ ((truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 -
        2 * bStar * (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2)) +
        bStar ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 := funext fun x ↦ by ring
  have hadd := integral_add (μ := ν)
    (f := fun x ↦ (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 -
      2 * bStar * (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2))
    (g := fun x ↦ bStar ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2)
    (hU2_int.sub (hU_int.const_mul (2 * bStar))) (h2.const_mul (bStar ^ 2))
  have hsub := integral_sub (μ := ν)
    (f := fun x ↦ (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2)
    (g := fun x ↦ 2 * bStar * (truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2))
    hU2_int (hU_int.const_mul (2 * bStar))
  have hint_eq : ∫ x, (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν =
      (∫ x, (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν) - μU ^ 2 / μV := by
    rw [hexp, hadd, hsub, integral_const_mul, integral_const_mul]
    change (∫ x, (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν) -
        2 * bStar * μU + bStar ^ 2 * μV =
      (∫ x, (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν) - μU ^ 2 / μV
    dsimp [bStar]
    field_simp [hμV_pos.ne']
    ring
  have hnonneg : 0 ≤ ∫ x, (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  set den := ∫ x, (truncObj S f g θ x) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν
  have hden_nn : 0 ≤ den := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hR2_le : R2Alignment d S f p g θ σ μ ≤ 1 := by
    rw [R2Alignment_def]
    change μU ^ 2 / (den * μV) ≤ 1
    rcases eq_or_lt_of_le hden_nn with h0 | hden_pos
    · rw [← h0, zero_mul, div_zero]; exact zero_le_one
    · rw [div_le_one (mul_pos hden_pos hμV_pos)]
      have h1 : 0 ≤ den - μU ^ 2 / μV := hint_eq ▸ hnonneg
      exact (div_le_iff₀ hμV_pos).mp (by linarith)
  refine ⟨hR2_le, ?_⟩
  have hmul_eq : ∫ x, (truncObj S f g θ x - bStar) ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν =
      (1 - R2Alignment d S f p g θ σ μ) * den := by
    rw [hint_eq, R2Alignment_def]
    change den - μU ^ 2 / μV = (1 - μU ^ 2 / (den * μV)) * den
    rcases eq_or_lt_of_le hden_nn with h0 | hden_pos
    · have hsq0 : μU ^ 2 / μV = 0 := le_antisymm (by linarith) (div_nonneg (sq_nonneg _) hμV_pos.le)
      rw [← h0, hsq0, zero_mul, div_zero, sub_zero, mul_zero]
    · field_simp [hden_pos.ne', hμV_pos.ne']
  have hden_le : den ≤ gMax ^ 2 * I * scaleSumSq d σ := by
    calc den ≤ ∫ x, gMax ^ 2 * ‖scoreVec d p μ σ x‖ ^ 2 ∂ν := by
          refine integral_mono hU2_int (h2.const_mul (gMax ^ 2)) fun x ↦ ?_
          have hx0 := truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x
          have hxM := truncObj_le hgMax (fun z hz ↦ (hg_bound z hz).2) x
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hxM) (sq_nonneg _)
      _ = gMax ^ 2 * μV := integral_const_mul _ _
      _ ≤ gMax ^ 2 * (I * scaleSumSq d σ) :=
          mul_le_mul_of_nonneg_left (integral_norm_sq_scoreVec_le hreg μ hσ) (sq_nonneg _)
      _ = gMax ^ 2 * I * scaleSumSq d σ := by ring
  rw [hmul_eq]
  have h1sub : 0 ≤ 1 - R2Alignment d S f p g θ σ μ := by linarith
  calc (1 - R2Alignment d S f p g θ σ μ) * den
      ≤ (1 - R2Alignment d S f p g θ σ μ) * (gMax ^ 2 * I * scaleSumSq d σ) :=
        mul_le_mul_of_nonneg_left hden_le h1sub
    _ = (1 - R2Alignment d S f p g θ σ μ) * gMax ^ 2 * I * scaleSumSq d σ := by ring

/-- Explicit ridge/finite-sample LOO error remainder term `looErrorBound`. -/
noncomputable def looErrorBound (d B : ℕ) (p : ℝ → ℝ) (I : ℝ) (σ : Fin d → ℝ)
    (lam : ℝ) : ℝ :=
  2 * (lam / (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 + lam)) ^ 2 +
    8 * (d : ℝ) * fourthScoreMoment p * (∑ i : Fin d, (σ i)⁻¹ ^ 4) /
      (lam ^ 2 * ((B - 1 : ℕ) : ℝ))

lemma looErrorBound_def (d B : ℕ) (p : ℝ → ℝ) (I : ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    looErrorBound d B p I σ lam =
      2 * (lam / (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 + lam)) ^ 2 +
        8 * (d : ℝ) * fourthScoreMoment p * (∑ i : Fin d, (σ i)⁻¹ ^ 4) /
          (lam ^ 2 * ((B - 1 : ℕ) : ℝ)) := by rfl

/-- Asymptotic coefficient `c_{p,d,Σ}` for `lam = (B - 1)^(-1/8)`. -/
noncomputable def looSimplifiedConst (d : ℕ) (p : ℝ → ℝ) (I : ℝ) (σ : Fin d → ℝ) : ℝ :=
  4 * (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2)⁻¹ ^ 2 +
    16 * (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4

lemma looSimplifiedConst_def (d : ℕ) (p : ℝ → ℝ) (I : ℝ) (σ : Fin d → ℝ) :
    looSimplifiedConst d p I σ =
      4 * (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2)⁻¹ ^ 2 +
        16 * (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4 := by rfl

lemma looSimplifiedConst_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ → ℝ} (hnn : ∀ z : ℝ, 0 ≤ p z)
    {I : ℝ} (hI : 0 < I) {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    0 < looSimplifiedConst d p I σ := by
  rw [looSimplifiedConst_def]
  have i0 : Fin d := ⟨0, hd⟩
  have hsum_pos : 0 < I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 :=
    mul_pos hI (lt_of_lt_of_le (sq_pos_of_pos (inv_pos.mpr (hσ i0)))
      (Finset.single_le_sum (f := fun i : Fin d ↦ (σ i)⁻¹ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i0)))
  have hterm1 : 0 < 4 * (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2)⁻¹ ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr hsum_pos))
  have hterm2 : 0 ≤ 16 * (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (fourthScoreMoment_nonneg hnn)) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (inv_nonneg.mpr
        (hσ _).le) 4)
  linarith

/-- Variance-to-`looErrorBound` upper estimate via `Var(U)` and `Var(V)`. -/
lemma looVar_bounds_of_sub_mean {d s : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    let ν := prodKernelMeasure d p μ σ
    let U := fun x ↦ truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2
    let V := fun x ↦ ‖scoreVec d p μ σ x‖ ^ 2
    let μU := ∫ x, U x ∂ν
    let μV := ∫ x, V x ∂ν
    let bStar := μU / μV
    2 * (bStar * lam / (μV + lam)) ^ 2 +
      4 / (lam ^ 2 * ((s + 1 - 1 : ℕ) : ℝ)) *
        ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)) ≤
      looErrorBound d (s + 1) p I σ lam * gMax ^ 2 := by
  intro ν U V μU μV bStar
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec hreg μ σ
  have h4 := integrable_norm_pow_four_scoreVec_prodKernelMeasure hreg hM4 μ hσ
  obtain ⟨_, _, hUsq_int, hUsq_bd⟩ := integrable_looV_and_looU hS hf hreg hg_mono hgMax hg_bound
    hM4 hσ μ
  have hμV_eq : μV = I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 := integral_norm_sq_scoreVec_eq hreg μ hσ
  obtain ⟨hbStar_nn, hbStar_le⟩ :=
    looOptBaseline_bounds hd hS hf hreg hg_mono hgMax hg_bound hM4 hσ μ
  have hU_meas : AEStronglyMeasurable U ν := (htr.mul (hsc.norm.pow_const 2)).aestronglyMeasurable
  have hV_meas : AEStronglyMeasurable V ν := (hsc.norm.pow_const 2).aestronglyMeasurable
  have hvarU : ∫ x, (U x - μU) ^ 2 ∂ν ≤
      gMax ^ 2 * ((d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) :=
    (integral_sub_mean_sq_le ν U hU_meas hUsq_int).trans hUsq_bd
  have hV2_int : Integrable (fun x ↦ V x ^ 2) ν :=
    h4.1.congr (ae_of_all _ fun x ↦ by dsimp [V]; ring)
  have hV4_le : ∫ x, V x ^ 2 ∂ν ≤ (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4 :=
    (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [V]; ring)).trans_le h4.2
  have hvarV : ∫ x, (V x - μV) ^ 2 ∂ν ≤
      (d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4 :=
    (integral_sub_mean_sq_le ν V hV_meas hV2_int).trans hV4_le
  have hb2 : bStar ^ 2 ≤ gMax ^ 2 := sq_le_sq' (by linarith) hbStar_le
  have hvar_sum : (∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν) ≤
      2 * ((d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) * gMax ^ 2 := by
    have h1 := mul_le_mul hb2 hvarV (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    linarith
  have ht1 : 2 * (bStar * lam / (μV + lam)) ^ 2 ≤
      2 * (lam / (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 + lam)) ^ 2 * gMax ^ 2 := by
    rw [← hμV_eq, mul_div_assoc, mul_pow, mul_comm (bStar ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hb2 (mul_nonneg zero_le_two (sq_nonneg _))
  have ht2 : 4 / (lam ^ 2 * ((s + 1 - 1 : ℕ) : ℝ)) *
        ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)) ≤
      8 * (d : ℝ) * fourthScoreMoment p * (∑ i : Fin d, (σ i)⁻¹ ^ 4) /
        (lam ^ 2 * ((s + 1 - 1 : ℕ) : ℝ)) * gMax ^ 2 := by
    calc 4 / (lam ^ 2 * ((s + 1 - 1 : ℕ) : ℝ)) *
          ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν))
        ≤ 4 / (lam ^ 2 * ((s + 1 - 1 : ℕ) : ℝ)) *
            (2 * ((d : ℝ) * fourthScoreMoment p * ∑ i : Fin d, (σ i)⁻¹ ^ 4) * gMax ^ 2) :=
          mul_le_mul_of_nonneg_left hvar_sum (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
            (Nat.cast_nonneg _)))
      _ = 8 * (d : ℝ) * fourthScoreMoment p * (∑ i : Fin d, (σ i)⁻¹ ^ 4) /
            (lam ^ 2 * ((s + 1 - 1 : ℕ) : ℝ)) * gMax ^ 2 := by ring
  rw [looErrorBound_def, add_mul]
  exact add_le_add ht1 ht2

/-- Mean-squared error bound between `b⋆` and the leave-one-out baseline `looBaselineRest`. -/
lemma looBaselineRest_err_integral {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    {S : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ} {σ : Fin d → ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hM4 : Integrable (fun z : ℝ ↦ p z * (kernelScore p z) ^ 4) volume)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    let ν := prodKernelMeasure d p μ σ
    let νr := Measure.pi fun _ : Fin s ↦ ν
    let U := fun x ↦ truncObj S f g θ x * ‖scoreVec d p μ σ x‖ ^ 2
    let V := fun x ↦ ‖scoreVec d p μ σ x‖ ^ 2
    let μU := ∫ x, U x ∂ν
    let μV := ∫ x, V x ∂ν
    let bStar := μU / μV
    Integrable (fun y ↦ (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2) νr ∧
      ∫ y, (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 ∂νr ≤
        2 * (bStar * lam / (μV + lam)) ^ 2 +
          4 / (lam ^ 2 * (s : ℝ)) *
            ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)) ∧
      ∫ y, (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 ∂νr ≤
        looErrorBound d (s + 1) p I σ lam * gMax ^ 2 := by
  intro ν νr U V μU μV bStar
  have := isProbabilityMeasure_prodKernelMeasure hreg μ hσ
  have htr := measurable_truncObj hS hf hg_mono
  have hsc := measurable_scoreVec hreg μ σ
  have hbr_meas := measurable_looBaselineRest (s := s) hS hf hreg hg_mono σ μ lam
  have h4 := integrable_norm_pow_four_scoreVec_prodKernelMeasure hreg hM4 μ hσ
  obtain ⟨_, _, hUsq_int, _⟩ := integrable_looV_and_looU hS hf hreg hg_mono hgMax
    hg_bound hM4 hσ μ
  have hμV_pos := integral_norm_sq_scoreVec_pos hd hreg μ hσ
  have hU_meas : AEStronglyMeasurable U ν := (htr.mul (hsc.norm.pow_const 2)).aestronglyMeasurable
  have hV_meas : AEStronglyMeasurable V ν := (hsc.norm.pow_const 2).aestronglyMeasurable
  have hV2_int : Integrable (fun x ↦ V x ^ 2) ν :=
    h4.1.congr (ae_of_all _ fun x ↦ by dsimp [V]; ring)
  have havgU := integral_sq_avg_sub_mean ν hs U hU_meas hUsq_int
  have havgV := integral_sq_avg_sub_mean ν hs V hV_meas hV2_int
  obtain ⟨hbStar_nn, hbStar_le⟩ :=
    looOptBaseline_bounds hd hS hf hreg hg_mono hgMax hg_bound hM4 hσ μ
  have hbr_sq_int : Integrable (fun y ↦ (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2)
      νr := by
    refine (integrable_const (gMax ^ 2)).mono'
      ((measurable_const.sub hbr_meas).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hyb := looBaselineRest_nonneg_le (d := d) (s := s) (S := S) (f := f) (p := p)
      (g := g) (θ := θ) (σ := σ) (μ := μ) hlam hgMax hg_bound y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith) (by linarith)
  have hpt : ∀ y : Fin s → EuclideanSpace ℝ (Fin d),
      (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 ≤
        2 * (bStar * lam / (μV + lam)) ^ 2 +
          4 / (lam ^ 2 * (s : ℝ)) *
            ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (U (y m) - μU)) ^ 2 +
              bStar ^ 2 * ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (V (y m) - μV)) ^ 2)) := by
    intro y
    set Ur := (s : ℝ)⁻¹ * ∑ m : Fin s, U (y m)
    set Vr := (s : ℝ)⁻¹ * ∑ m : Fin s, V (y m)
    have hVr_nn : 0 ≤ Vr := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
    have hden_ge : lam ≤ Vr + lam := by linarith
    have hden_pos : 0 < Vr + lam := by linarith
    have hμVlam : 0 < μV + lam := by linarith
    have hμV_ne : μV ≠ 0 := hμV_pos.ne'
    have hdiff : bStar - looBaselineRest d s S f p g θ σ μ lam y =
        bStar * lam / (μV + lam) +
          ((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) / (Vr + lam) := by
      rw [looBaselineRest_def]
      change bStar - Ur / (Vr + lam) = _
      dsimp [bStar]
      field_simp [hμV_ne, hμVlam.ne', hden_pos.ne']
      ring
    have hΔu_eq : (s : ℝ)⁻¹ * ∑ m : Fin s, (U (y m) - μU) = Ur - μU := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        one_mul]
    have hΔv_eq : (s : ℝ)⁻¹ * ∑ m : Fin s, (V (y m) - μV) = Vr - μV := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        one_mul]
    have hratio_le : 0 ≤ μU / (μV + lam) ∧ μU / (μV + lam) ≤ bStar := by
      refine ⟨div_nonneg (integral_nonneg fun x ↦ mul_nonneg
          (truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x) (sq_nonneg _)) hμVlam.le, ?_⟩
      exact div_le_div_of_nonneg_left (integral_nonneg fun x ↦ mul_nonneg
        (truncObj_nonneg (fun z hz ↦ (hg_bound z hz).1) x) (sq_nonneg _)) hμV_pos (by linarith)
    have hfluct_sq : (((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) / (Vr + lam)) ^ 2 ≤
        2 / lam ^ 2 * ((Ur - μU) ^ 2 + bStar ^ 2 * (Vr - μV) ^ 2) := by
      have hnum : ((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) ^ 2 ≤
          2 * ((Ur - μU) ^ 2 + bStar ^ 2 * (Vr - μV) ^ 2) := by
        have h1 : ((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) ^ 2 ≤
            2 * ((Ur - μU) ^ 2 + ((μU / (μV + lam)) * (Vr - μV)) ^ 2) := by
          nlinarith [sq_nonneg ((μU / (μV + lam)) * (Vr - μV) + (Ur - μU))]
        have h2' : ((μU / (μV + lam)) * (Vr - μV)) ^ 2 ≤ bStar ^ 2 * (Vr - μV) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hratio_le.2) (sq_nonneg _)
        linarith
      rw [div_pow]
      calc ((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) ^ 2 / (Vr + lam) ^ 2
          ≤ ((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) ^ 2 / lam ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hlam)
              (sq_le_sq' (by linarith) hden_ge)
        _ ≤ (2 * ((Ur - μU) ^ 2 + bStar ^ 2 * (Vr - μV) ^ 2)) / lam ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = 2 / lam ^ 2 * ((Ur - μU) ^ 2 + bStar ^ 2 * (Vr - μV) ^ 2) := by ring
    have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsplit_sq : (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 ≤
        2 * (bStar * lam / (μV + lam)) ^ 2 +
          2 * (((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) / (Vr + lam)) ^ 2 := by
      rw [hdiff]
      nlinarith [sq_nonneg (bStar * lam / (μV + lam) -
        ((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) / (Vr + lam))]
    have h2fluct : 2 * (((μU / (μV + lam)) * (Vr - μV) - (Ur - μU)) / (Vr + lam)) ^ 2 ≤
        4 / lam ^ 2 * ((Ur - μU) ^ 2 + bStar ^ 2 * (Vr - μV) ^ 2) :=
      (mul_le_mul_of_nonneg_left hfluct_sq zero_le_two).trans_eq (by ring)
    calc (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2
        ≤ 2 * (bStar * lam / (μV + lam)) ^ 2 +
            4 / lam ^ 2 * ((Ur - μU) ^ 2 + bStar ^ 2 * (Vr - μV) ^ 2) := by linarith
      _ = 2 * (bStar * lam / (μV + lam)) ^ 2 +
            4 / (lam ^ 2 * (s : ℝ)) *
              ((s : ℝ) * (Ur - μU) ^ 2 + bStar ^ 2 * ((s : ℝ) * (Vr - μV) ^ 2)) := by
          field_simp [hsne, hlam.ne']
      _ = _ := by rw [hΔu_eq, hΔv_eq]
  have hdom_int : Integrable (fun y ↦ 2 * (bStar * lam / (μV + lam)) ^ 2 +
      4 / (lam ^ 2 * (s : ℝ)) *
        ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (U (y m) - μU)) ^ 2 +
          bStar ^ 2 * ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (V (y m) - μV)) ^ 2))) νr :=
    (integrable_const _).add (((havgU.1.const_mul _).add
      ((havgV.1.const_mul _).const_mul _)).const_mul _)
  have hmain : ∫ y, (bStar - looBaselineRest d s S f p g θ σ μ lam y) ^ 2 ∂νr ≤
      2 * (bStar * lam / (μV + lam)) ^ 2 +
        4 / (lam ^ 2 * (s : ℝ)) *
          ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)) := by
    have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd1 := integral_add (μ := νr)
      (f := fun _ : Fin s → EuclideanSpace ℝ (Fin d) ↦ 2 * (bStar * lam / (μV + lam)) ^ 2)
      (g := fun y : Fin s → EuclideanSpace ℝ (Fin d) ↦ 4 / (lam ^ 2 * (s : ℝ)) *
        ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (U (y m) - μU)) ^ 2 +
          bStar ^ 2 * ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (V (y m) - μV)) ^ 2)))
      (integrable_const _)
      (((havgU.1.const_mul _).add ((havgV.1.const_mul _).const_mul _)).const_mul _)
    have hadd2 := integral_add (μ := νr)
      (f := fun y : Fin s → EuclideanSpace ℝ (Fin d) ↦
        (s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (U (y m) - μU)) ^ 2)
      (g := fun y : Fin s → EuclideanSpace ℝ (Fin d) ↦
        bStar ^ 2 * ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (V (y m) - μV)) ^ 2))
      (havgU.1.const_mul _) ((havgV.1.const_mul _).const_mul _)
    have hcalc : ∫ y, (2 * (bStar * lam / (μV + lam)) ^ 2 +
        4 / (lam ^ 2 * (s : ℝ)) *
          ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (U (y m) - μU)) ^ 2 +
            bStar ^ 2 * ((s : ℝ) * ((s : ℝ)⁻¹ * ∑ m : Fin s, (V (y m) - μV)) ^ 2))) ∂νr =
        2 * (bStar * lam / (μV + lam)) ^ 2 +
          4 / (lam ^ 2 * (s : ℝ)) *
            ((∫ x, (U x - μU) ^ 2 ∂ν) + bStar ^ 2 * (∫ x, (V x - μV) ^ 2 ∂ν)) := by
      rw [hadd1, integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        hadd2, integral_const_mul, integral_const_mul, integral_const_mul, havgU.2, havgV.2]
      simp only [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
      rfl
    exact (integral_mono hbr_sq_int hdom_int hpt).trans_eq hcalc
  have hvar := looVar_bounds_of_sub_mean (s := s) hd hS hf hreg hg_mono hgMax hg_bound
    hM4 hσ μ lam
  rw [Nat.add_sub_cancel] at hvar
  exact ⟨hbr_sq_int, hmain, hmain.trans hvar⟩

end LooVarianceHelpers

end Papers.arxiv_2605_27316
