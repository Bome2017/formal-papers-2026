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

public import Papers.arxiv_2605_27316.ObjectiveSmoothness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global-Optimum Invariance and Maximizer Existence

This module proves `norm_smoothedGrad_le`, Lipschitz continuity of `smoothedObj` and
`isoSmoothedObj`, vanishing of `isoSmoothedObj` at infinity, maximizer existence
(`\label{thm:existence-general}`), and global-optimum invariance (`\label{thm:invariance}`) with
stationary-point confinement (`stationary_in_lInfCube_of_invariance`) for `arXiv:2605.27316v1`,
under standard Lean axioms. See `README.md#formalization-notes` for repaired hypotheses.
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section SharedHelpers

private lemma aemeas_comp_on {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    (hS : MeasurableSet S) (hf : ContinuousOn f S) (hg : Monotone (g θ)) :
    AEStronglyMeasurable (fun x ↦ g θ (f x)) (volume.restrict S) :=
  (hg.measurable.comp_aemeasurable (hf.aemeasurable hS)).aestronglyMeasurable

private lemma exists_abs_bound_on_compact {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hg : Monotone (g θ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, |g θ (f x)| ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  obtain ⟨x₀, _, hx₀⟩ := hS.exists_isMinOn hne hf; obtain ⟨x₁, _, hx₁⟩ := hS.exists_isMaxOn hne hf
  exact ⟨|g θ (f x₀)| + |g θ (f x₁)|, by positivity, fun x hx ↦ abs_le.mpr
    ⟨by linarith [hg (hx₀ hx), neg_abs_le (g θ (f x₀)), abs_nonneg (g θ (f x₁))],
     by linarith [hg (hx₁ hx), le_abs_self (g θ (f x₁)), abs_nonneg (g θ (f x₀))]⟩⟩

private lemma measurable_scoreVec_local {d : ℕ} {p : ℝ → ℝ} (hp : Continuous p)
    (μ : EuclideanSpace ℝ (Fin d)) {σ : Fin d → ℝ} : Measurable (scoreVec d p μ σ) := by
  rw [show scoreVec d p μ σ = fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
      -((σ i)⁻¹ * (deriv p ((x i - μ i) / σ i) / p ((x i - μ i) / σ i))) from
    funext fun x ↦ by simp_rw [scoreVec_def, kernelScore_def]]
  exact (PiLp.continuous_toLp 2 _).measurable.comp <| Measurable.of_eval fun i ↦
    (((measurable_deriv p).div hp.measurable).comp
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).div_const
        _).measurable |>.const_mul (σ i)⁻¹).neg

private lemma intervalIntegral_affine_scale {p : ℝ → ℝ} {μ σ a b : ℝ} (hσ : 0 < σ) :
    ∫ t in a..b, σ⁻¹ * p ((t - μ) / σ) = ∫ z in (a - μ) / σ..(b - μ) / σ, p z := by
  rw [intervalIntegral.integral_const_mul,
    show (∫ t in a..b, p ((t - μ) / σ)) = ∫ t in a - μ..b - μ, p (t / σ) from by
      simpa [sub_eq_add_neg] using intervalIntegral.integral_comp_sub_right (fun t ↦ p (t / σ)) μ,
    show (∫ t in a - μ..b - μ, p (t / σ)) = σ * ∫ z in (a - μ) / σ..(b - μ) / σ, p z from by
      simpa [smul_eq_mul] using intervalIntegral.integral_comp_div p hσ.ne',
    ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]

private lemma setIntegral_lInfCube_prod {d : ℕ} (φ : Fin d → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in lInfCube c r, ∏ i : Fin d, φ i (x i) =
      ∏ i : Fin d, ∫ t in c i - r..c i + r, φ i t := by
  have hind : (lInfCube c r).indicator (fun x ↦ ∏ i : Fin d, φ i (x i)) =
      fun x ↦ ∏ i : Fin d, (Icc (c i - r) (c i + r)).indicator (φ i) (x i) := by
    ext x; by_cases hx : x ∈ lInfCube c r
    · exact (Set.indicator_of_mem hx _).trans (Finset.prod_congr rfl fun i _ ↦
        Set.indicator_of_mem (Set.mem_Icc.mpr <| by
          have := abs_le.mp ((mem_lInfCube_iff.mp hx) i); exact ⟨by linarith, by linarith⟩)
          (φ i)).symm
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp (mt mem_lInfCube_iff.mpr hx)
      exact (Set.indicator_of_notMem hx _).trans (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem (fun (h : x i₀ ∈ Icc (c i₀ - r) (c i₀ + r)) ↦
          hi₀ (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)) (φ i₀))).symm
  rw [← integral_indicator (measurableSet_lInfCube c r), hind, integral_prod_euclideanSpace]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]

private lemma prodKernel_mul_norm_scoreVec_integrable {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) :
    Integrable (fun x ↦ prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖) volume ∧
    Integrable (fun x ↦ prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖ ^ 2) volume ∧
    ∫ x, prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖ ^ 2 = I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 := by
  have hr := isFisherRegularKernel_iff.mp hreg
  let term : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    ((σ i)⁻¹ ^ 2 * ((σ i)⁻¹ * ((deriv p ((x i - μ i) / σ i)) ^ 2 / p ((x i - μ i) / σ i)))) *
      ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k)
  have hsq_eq : (fun x ↦ prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, term i x := funext fun x ↦ by
    rw [norm_sq_scoreVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prodKernel_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : p ((x i - μ i) / σ i) * (kernelScore p ((x i - μ i) / σ i)) ^ 2 =
        (deriv p ((x i - μ i) / σ i)) ^ 2 / p ((x i - μ i) / σ i) := by
      rw [kernelScore_def]; by_cases hz : p ((x i - μ i) / σ i) = 0 <;> simp [hz]; field_simp [hz]
    dsimp only [term]; rw [← h1]; ring
  have hterm : ∀ i : Fin d, Integrable (term i) volume ∧ ∫ x, term i x = I * (σ i)⁻¹ ^ 2 := by
    intro i; have hrep := prod_replace_one hr.2.2.1 hr.2.2.2.1
      (((integrable_affine_scale hr.2.2.2.2.2.1 (μ i) (σ i) (hσ i)).const_mul
        (σ i)⁻¹).const_mul ((σ i)⁻¹ ^ 2)) μ hσ i
    exact ⟨hrep.1, by rw [hrep.2, integral_const_mul,
      integral_affine_scale (φ := fun z ↦ (deriv p z) ^ 2 / p z) (μ i) (σ i) (hσ i),
      hr.2.2.2.2.2.2.1, mul_comm]⟩
  have hsq_int : Integrable (fun x ↦ prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖ ^ 2) volume :=
    hsq_eq ▸ integrable_finsetSum _ fun i _ ↦ (hterm i).1
  refine ⟨(((integrable_prodKernel hr.2.2.1 μ hσ).div_const 2).add (hsq_int.div_const 2)).mono'
    ((continuous_prodKernel hr.1.continuous μ σ).measurable.mul
      (measurable_scoreVec_local hr.1.continuous μ).norm).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_), hsq_int, ?_⟩
  · have hpk := prodKernel_nonneg hr.2.1 μ hσ x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpk (norm_nonneg _)), Pi.add_apply]
    nlinarith [mul_nonneg hpk (sq_nonneg (1 - ‖scoreVec d p μ σ x‖))]
  · rw [hsq_eq, integral_finsetSum _ fun i _ ↦ (hterm i).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hterm i).2

end SharedHelpers

section GradientBoundAndExistence

/-- Uniform gradient norm bound `‖∇_μ G_{θ,Σ}(μ)‖ ≤ gMax * √(I * ∑_i σ_i⁻²)` when
`0 ≤ g(θ, f(x)) ≤ gMax` on `S`. -/
theorem norm_smoothedGrad_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    ‖smoothedGrad d S f p g θ σ μ‖ ≤ gMax * Real.sqrt (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hsc := prodKernel_mul_norm_scoreVec_integrable hreg μ hσ
  let hint := (hsc.1.const_mul gMax).integrableOn (s := S)
  have hpt : ∀ x ∈ S, ‖(g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x‖ ≤
      gMax * (prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖) := fun x hx ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodKernel_nonneg hr.2.1 μ hσ x),
      abs_of_nonneg (hg_bound x hx).1, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg_bound x hx).2
      (mul_nonneg (prodKernel_nonneg hr.2.1 μ hσ x) (norm_nonneg _))
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ‖(g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x‖) (volume.restrict S) :=
    continuous_norm.comp_aestronglyMeasurable (((aemeas_comp_on hS.measurableSet hf hg_mono).mul
      (continuous_prodKernel hr.1.continuous μ σ).aestronglyMeasurable.restrict).smul
      (measurable_scoreVec_local hr.1.continuous μ).aestronglyMeasurable.restrict)
  have hn1 : ‖smoothedGrad d S f p g θ σ μ‖ ≤
      gMax * ∫ x, prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖ := by
    rw [smoothedGrad_def]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (hint.mono' hmeas
      (ae_restrict_of_forall_mem hS.measurableSet fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hpt x hx)) hint hS.measurableSet hpt).trans ?_)
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hsc.1
      (ae_of_all _ fun x ↦ mul_nonneg (prodKernel_nonneg hr.2.1 μ hσ x) (norm_nonneg _))) hgMax
  have hcs : (∫ x, prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖) ^ 2 ≤
      I * ∑ i : Fin d, (σ i)⁻¹ ^ 2 := by
    set r := ∫ x, prodKernel d p μ σ x * ‖scoreVec d p μ σ x‖
    have hle := integral_mono (hsc.1.const_mul (2 * r))
      (((integrable_prodKernel hr.2.2.1 μ hσ).const_mul (r ^ 2)).add hsc.2.1) fun x ↦ by
        dsimp only [Pi.add_apply]; nlinarith [mul_nonneg (prodKernel_nonneg hr.2.1 μ hσ x)
          (sq_nonneg (r - ‖scoreVec d p μ σ x‖))]
    dsimp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add ((integrable_prodKernel hr.2.2.1 μ hσ).const_mul (r ^ 2))
      hsc.2.1, integral_const_mul, integral_prodKernel_eq_one hr.2.2.2.1 μ hσ, mul_one,
      hsc.2.2] at hle; nlinarith
  exact hn1.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs) hgMax)

/-- Global Lipschitz continuity of `smoothedObj` (`\label{app:existence-general}` (1)). -/
theorem abs_smoothedObj_sub_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    |smoothedObj d S f p g θ σ μ₁ - smoothedObj d S f p g θ σ μ₂| ≤
      (gMax * Real.sqrt (I * ∑ i : Fin d, (σ i)⁻¹ ^ 2)) * ‖μ₁ - μ₂‖ := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := smoothedObj d S f p g θ σ) (f' := fun ν ↦ innerSL ℝ (smoothedGrad d S f p g θ σ ν))
    (fun ν _ ↦ (hasFDerivAt_smoothedObj hS hf hreg hg_mono hσ ν).hasFDerivWithinAt)
    (fun ν _ ↦ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm _ w).trans
      (norm_smoothedGrad_le hS hf hreg hg_mono hgMax hg_bound hσ ν))
    (Set.mem_univ μ₂) (Set.mem_univ μ₁)

/-- Global Lipschitz continuity of the isotropic smoothed objective `isoSmoothedObj`
(`\label{app:existence-general}` (1)). -/
theorem abs_isoSmoothedObj_sub_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax σ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax) (hσ : 0 < σ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) :
    |isoSmoothedObj d S f p g θ σ μ₁ - isoSmoothedObj d S f p g θ σ μ₂| ≤
      (gMax * Real.sqrt ((d : ℝ) * I) / σ) * ‖μ₁ - μ₂‖ := by
  have h0 := abs_smoothedObj_sub_le (σ := fun _ : Fin d ↦ σ)
    hS hf hreg hg_mono hgMax hg_bound (fun _ ↦ hσ) μ₁ μ₂
  simp only [← isoSmoothedObj_def] at h0
  rwa [show gMax * Real.sqrt (I * ∑ _i : Fin d, σ⁻¹ ^ 2) = gMax * Real.sqrt ((d : ℝ) * I) / σ by
    rw [show I * ∑ _i : Fin d, σ⁻¹ ^ 2 = (d : ℝ) * I * σ⁻¹ ^ 2 by simp; ring, Real.sqrt_mul
      (mul_nonneg (Nat.cast_nonneg d) (isFisherRegularKernel_iff.mp hreg).2.2.2.2.1),
      Real.sqrt_sq (inv_nonneg.mpr hσ.le), div_eq_mul_inv]; ring] at h0

/-- Vanishing of `isoSmoothedObj` at infinity (`\label{app:existence-general}` (2)). -/
theorem isoSmoothedObj_tendsto_zero_ball {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax σ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax) (hσ : 0 < σ) :
    ∀ ε > 0, ∃ R > 0, ∀ μ : EuclideanSpace ℝ (Fin d),
      R < ‖μ‖ → |isoSmoothedObj d S f p g θ σ μ| < ε := by
  intro ε hε
  rcases Nat.eq_zero_or_pos d with rfl | _
  · exact ⟨1, zero_lt_one, fun μ _ ↦ by linarith [show ‖μ‖ = 0 by simp [Subsingleton.elim μ 0]]⟩
  have hr := isFisherRegularKernel_iff.mp hreg
  obtain ⟨r₀, hr₀⟩ := hS.isBounded.subset_closedBall 0; let M : ℝ := max r₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  have hS_cube : S ⊆ lInfCube 0 M := fun x hx ↦ mem_lInfCube_iff.mpr fun i ↦ by
    rw [PiLp.zero_apply, sub_zero]
    exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hr₀ hx : ‖x‖ ≤ r₀).trans
        (le_max_left r₀ 1))
  have hmax_pos : 0 < max gMax 1 := lt_of_lt_of_le zero_lt_one (le_max_right gMax 1)
  let δ₀ : ℝ := ε / (2 * max gMax 1); have hlim := kernelCDF_sub_tendsto_zero hr.2.2.1 (M / σ)
  obtain ⟨A₁, hA₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim.1 δ₀
    (div_pos hε (mul_pos two_pos hmax_pos)))
  obtain ⟨A₂, hA₂⟩ := Filter.eventually_atBot.mp (Metric.tendsto_nhds.mp hlim.2 δ₀
    (div_pos hε (mul_pos two_pos hmax_pos)))
  let R₀ : ℝ := max (max (|A₁| + 1) (|A₂| + 1)) 1
  refine ⟨Real.sqrt d * (σ * R₀ + M), by positivity, fun μ hμ ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, σ * R₀ + M < |μ j₀| := by
    by_contra hno; push Not at hno
    have hsq : ∑ i : Fin d, ‖μ i‖ ^ 2 ≤ (d : ℝ) * (σ * R₀ + M) ^ 2 :=
      (Finset.sum_le_sum (g := fun _ : Fin d ↦ (σ * R₀ + M) ^ 2) fun i _ ↦ by
        simpa [Real.norm_eq_abs] using
          sq_le_sq' (by linarith [abs_nonneg (μ i), hno i]) (hno i)).trans_eq (by simp)
    rw [PiLp.norm_eq_of_L2] at hμ
    linarith [(Real.sqrt_le_sqrt hsq).trans_eq (by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)])]
  have hpk_int := integrable_prodKernel hr.2.2.1 μ (fun _ : Fin d ↦ hσ)
  have hobj_nn : 0 ≤ isoSmoothedObj d S f p g θ σ μ :=
    isoSmoothedObj_def .. ▸ smoothedObj_def .. ▸ setIntegral_nonneg hS.measurableSet fun x hx ↦
      mul_nonneg (hg_bound x hx).1 (prodKernel_nonneg hr.2.1 μ (fun _ ↦ hσ) x)
  have hobj_le : isoSmoothedObj d S f p g θ σ μ ≤ gMax * ∏ j : Fin d,
      (kernelCDF p ((M - μ j) / σ) - kernelCDF p ((-M - μ j) / σ)) := by
    rw [isoSmoothedObj_def, smoothedObj_def]
    refine ((setIntegral_mono_on (integrableOn_trunc_prodKernel hS hf hreg hg_mono
      (σ := fun _ ↦ σ) μ (fun _ ↦ hσ)) (hpk_int.integrableOn.const_mul gMax) hS.measurableSet
      fun x hx ↦ mul_le_mul_of_nonneg_right (hg_bound x hx).2
        (prodKernel_nonneg hr.2.1 μ (fun _ ↦ hσ) x)).trans_eq (integral_const_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left (setIntegral_mono_set hpk_int.integrableOn
        (ae_of_all _ fun x ↦ prodKernel_nonneg hr.2.1 μ (fun _ ↦ hσ) x)
        (ae_of_all _ fun _ hx ↦ hS_cube hx)) hgMax).trans_eq ?_)
    congr 1; simp_rw [prodKernel_def]
    rw [setIntegral_lInfCube_prod (fun j t ↦ σ⁻¹ * p ((t - μ j) / σ)) 0 hM_pos.le]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [PiLp.zero_apply, zero_sub, zero_add, intervalIntegral_affine_scale hσ,
        ← kernelCDF_sub_kernelCDF hr.2.2.1 (div_le_div_of_nonneg_right (by linarith) hσ.le)]
  have hfac_b : ∀ j : Fin d,
      0 ≤ kernelCDF p ((M - μ j) / σ) - kernelCDF p ((-M - μ j) / σ) ∧
      kernelCDF p ((M - μ j) / σ) - kernelCDF p ((-M - μ j) / σ) ≤ 1 := fun j ↦ by
    have hab : (-M - μ j) / σ ≤ (M - μ j) / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
    rw [kernelCDF_sub_kernelCDF hr.2.2.1 hab, intervalIntegral.integral_of_le hab]
    exact ⟨setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hr.2.1 t,
      hr.2.2.2.1 ▸ setIntegral_le_integral hr.2.2.1 (ae_of_all _ hr.2.1)⟩
  have hj₀_small : kernelCDF p ((M - μ j₀) / σ) - kernelCDF p ((-M - μ j₀) / σ) < δ₀ := by
    let y : ℝ := -(μ j₀ / σ)
    have h1 : (M - μ j₀) / σ = y + M / σ := by dsimp [y]; ring
    have h2 : (-M - μ j₀) / σ = y - M / σ := by dsimp [y]; ring
    have hR₀ : R₀ < |y| := by
      rw [show |y| = |μ j₀| / σ by dsimp [y]; rw [abs_neg, abs_div, abs_of_pos hσ]]
      exact (lt_div_iff₀ hσ).mpr (by linarith [hM_pos])
    have hdist : dist (kernelCDF p (y + M / σ) - kernelCDF p (y - M / σ)) 0 < δ₀ := by
      have : |A₁| + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
      have : |A₂| + 1 ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
      rcases le_or_gt 0 y with hy | hy
      · exact hA₁ y (by linarith [abs_of_nonneg hy, le_abs_self A₁])
      · exact hA₂ y (by linarith [abs_of_neg hy, neg_abs_le A₂])
    rw [h1, h2]; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (h1 ▸ h2 ▸ (hfac_b j₀).1)] at hdist
  have hprod_lt : ∏ j : Fin d,
      (kernelCDF p ((M - μ j) / σ) - kernelCDF p ((-M - μ j) / σ)) < δ₀ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (s := Finset.univ.erase j₀)
      (fun j _ ↦ (hfac_b j).1) (fun j _ ↦ (hfac_b j).2)) (hfac_b j₀).1).trans_lt
      (by simpa using hj₀_small)
  rw [abs_of_nonneg hobj_nn]
  have h1 := hobj_le.trans (mul_le_mul_of_nonneg_right (le_max_left gMax 1)
    (Finset.prod_nonneg fun j _ ↦ (hfac_b j).1))
  have h2 := mul_lt_mul_of_pos_left hprod_lt hmax_pos
  have h3 : max gMax 1 * δ₀ = ε / 2 := by dsimp only [δ₀]; field_simp [hmax_pos.ne']
  linarith

/-- Existence of a global maximizer of `isoSmoothedObj` on `ℝ^d` (`\label{thm:existence-general}`,
repaired with explicit `IsNonnegTransform g`). -/
theorem thm_existence_general {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ σ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsUniqueGlobalMaxOn S f xStar)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : IsMonotoneTransform g)
    (hg_nn : IsNonnegTransform g) (hσ : 0 < σ) (hθ : 0 < θ) :
    ∃ μStar : EuclideanSpace ℝ (Fin d), IsMaxOn (isoSmoothedObj d S f p g θ σ) univ μStar := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hmono : Monotone (g θ) := ((isMonotoneTransform_iff.mp hg_mono) θ hθ).monotone
  have hbound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ g θ (f xStar) := fun x hx ↦
    ⟨(isNonnegTransform_iff.mp hg_nn) θ hθ (f x), hmono (hmax.le hx)⟩
  have hG_nn : ∀ μ, 0 ≤ isoSmoothedObj d S f p g θ σ μ := fun μ ↦
    isoSmoothedObj_def .. ▸ smoothedObj_def .. ▸ setIntegral_nonneg hS.measurableSet fun x hx ↦
      mul_nonneg (hbound x hx).1 (prodKernel_nonneg hr.2.1 μ (fun _ ↦ hσ) x)
  by_cases hpos : ∃ μ₀ : EuclideanSpace ℝ (Fin d), 0 < isoSmoothedObj d S f p g θ σ μ₀
  · obtain ⟨μ₀, hμ₀⟩ := hpos
    obtain ⟨R, _, hR⟩ := isoSmoothedObj_tendsto_zero_ball hS hf hreg hmono
      ((isNonnegTransform_iff.mp hg_nn) θ hθ (f xStar)) hbound hσ _ hμ₀
    have hcont : Continuous (isoSmoothedObj d S f p g θ σ) :=
      continuous_iff_continuousAt.mpr fun ν ↦ by
        simpa [show smoothedObj d S f p g θ (fun _ ↦ σ) = isoSmoothedObj d S f p g θ σ from
          (funext fun _ ↦ isoSmoothedObj_def ..).symm] using
          (hasFDerivAt_smoothedObj hS hf hreg hmono (fun _ : Fin d ↦ hσ) ν).continuousAt
    have hμ₀_ball : μ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R ‖μ₀‖) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right R ‖μ₀‖
    obtain ⟨μStar, _, hμStar⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (max R ‖μ₀‖)).exists_isMaxOn ⟨μ₀, hμ₀_ball⟩ hcont.continuousOn
    refine ⟨μStar, fun μ _ ↦ ?_⟩
    by_cases hm : μ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R ‖μ₀‖)
    · exact hμStar hm
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hm
      have ht := hR μ ((le_max_left R ‖μ₀‖).trans_lt hm)
      rw [abs_of_nonneg (hG_nn μ)] at ht; exact ht.le.trans (hμStar hμ₀_ball)
  · push Not at hpos; exact ⟨0, fun μ _ ↦ (hpos μ).trans (hG_nn 0)⟩

end GradientBoundAndExistence

section GlobalOptimumInvariance

private lemma exists_cube_bounds {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsUniqueGlobalMaxOn S f xStar)
    (hf_pos : 0 < f xStar) {δ : ℝ} (hδ : 0 < δ) (hcube : lInfCube xStar δ ⊆ S) :
    ∃ b D δ' : ℝ, 0 < b ∧ b < D ∧ D < f xStar ∧ 0 < δ' ∧ δ' < δ ∧
      (∀ x ∈ S \ lInfCube xStar δ, f x ≤ b) ∧ (∀ x ∈ lInfCube xStar δ', D < f x) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ k : Fin d, |x k - xStar k| < δ}
  have hU : IsOpen U := (show U = ⋂ k : Fin d, {x | |x k - xStar k| < δ} by ext; simp [U]) ▸
    isOpen_iInter_of_finite fun k ↦ isOpen_lt
      (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).sub continuous_const))
      continuous_const
  have hsub : S \ lInfCube xStar δ ⊆ S \ U := fun x ⟨hxS, hxn⟩ ↦
    ⟨hxS, fun hxU ↦ hxn (mem_lInfCube_iff.mpr fun k ↦ (hxU k).le)⟩
  obtain ⟨V, hV_lt, hV_bound⟩ : ∃ V < f xStar, ∀ x ∈ S \ lInfCube xStar δ, f x ≤ V := by
    rcases (S \ U).eq_empty_or_nonempty with hemp | hne
    · exact ⟨f xStar - 1, by linarith, fun x hx ↦ False.elim (by simpa [hemp] using hsub hx)⟩
    obtain ⟨x₁, hx₁, hx₁_max⟩ := (hS.diff hU).exists_isMaxOn hne (hf.mono Set.sdiff_subset)
    exact ⟨f x₁, hmax.lt_of_ne hx₁.1 (by rintro rfl; exact hx₁.2 fun k ↦ by simpa using hδ),
      fun x hx ↦ hx₁_max (hsub hx)⟩
  let D : ℝ := (max V 0 + f xStar) / 2
  have hD_pos : 0 < D := by dsimp only [D]; linarith [le_max_right V 0, hf_pos]
  have hD_lt : D < f xStar := by dsimp only [D]; linarith [max_lt hV_lt hf_pos]
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp ((hf.continuousWithinAt
    (hcube (mem_lInfCube_self xStar hδ.le))).continuousAt (mem_nhds_iff.mpr ⟨U, fun _ hx ↦ hcube
      (mem_lInfCube_iff.mpr fun k ↦ (hx k).le), hU, fun k ↦ by simpa using hδ⟩))
    (f xStar - D) (sub_pos.mpr hD_lt)
  let δ' : ℝ := min (δ / 2) (r / (2 * Real.sqrt d + 2))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (div_pos hr_pos (by positivity))
  refine ⟨max V (D / 2), D, δ', lt_of_lt_of_le (half_pos hD_pos) (le_max_right _ _),
    max_lt (by dsimp only [D]; linarith [le_max_left V 0, hV_lt]) (half_lt_self hD_pos),
    hD_lt, hδ'_pos, (min_le_left _ _).trans_lt (half_lt_self hδ),
    fun x hx ↦ (hV_bound x hx).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hmul : Real.sqrt d * δ' < r := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (Real.sqrt_nonneg d)).trans_lt (by rw [mul_div_assoc', div_lt_iff₀
      (by positivity : (0 : ℝ) < 2 * Real.sqrt d + 2)]; nlinarith [Real.sqrt_nonneg d])
  have hdist := hr ((Metric.mem_closedBall.mp
    (lInfCube_subset_closedBall xStar hδ'_pos.le hx)).trans_lt hmul)
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith [hdist.2]

private lemma deriv_nonpos_of_strictAntiOn {p : ℝ → ℝ} (hdiff : Differentiable ℝ p)
    (hanti : StrictAntiOn p (Ici 0)) {z : ℝ} (hz : 0 < z) : deriv p z ≤ 0 :=
  (hdiff z).hasDerivAt.hasDerivWithinAt.nonpos_of_antitoneOn (accPt_iff_nhds.mpr fun U hU ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨z + ε / 2, ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hε)]; exact half_lt_self hε), by dsimp [Ici]; linarith⟩,
      by linarith⟩) hanti.antitoneOn

private lemma setIntegral_cube_remainder_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ}
    {θ b σ : ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hsym : IsSymmUnimodalKernel p)
    (hg_mono : Monotone (g θ)) (hgb_nn : 0 ≤ g θ b) (hg_nn : ∀ x ∈ S, 0 ≤ g θ (f x))
    {xStar : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hS_out : ∀ x ∈ S \ lInfCube xStar δ, f x ≤ b)
    (hσ : 0 < σ) (μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |∫ x in S \ lInfCube xStar δ,
        g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x * scoreVec d p μ (fun _ ↦ σ) x i| ≤
      g θ b * (2 * p 0 / σ) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hdiff : Differentiable ℝ p := hr.1.differentiable (by decide)
  set pk := prodKernel d p μ (fun _ ↦ σ); set sv := scoreVec d p μ (fun _ ↦ σ)
  have hrep := prod_replace_one hr.2.2.1 hr.2.2.2.1
    ((integrable_affine_scale (integrable_deriv_of_fisherRegular hreg).abs (μ i) σ hσ).const_mul
      (σ⁻¹ ^ 2)) μ (fun _ : Fin d ↦ hσ) i
  have habs_pk : (fun x ↦ |pk x * sv x i|) = fun x ↦
      (σ⁻¹ ^ 2 * |deriv p ((x i - μ i) / σ)|) *
        ∏ k ∈ Finset.univ.erase i, σ⁻¹ * p ((x k - μ k) / σ) := funext fun x ↦ by
    rw [prodKernel_mul_scoreVec_coord hdiff hr.2.1 μ (fun _ ↦ σ) x i, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg σ⁻¹),
      abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr hσ.le) (hr.2.1 _))]
  have hint_abs : Integrable (fun x ↦ |pk x * sv x i|) volume := habs_pk ▸ hrep.1
  have hdm := hS.measurableSet.diff (measurableSet_lInfCube xStar δ)
  have hint_dom := (hint_abs.const_mul (g θ b)).integrableOn (s := S \ lInfCube xStar δ)
  have hmeas : AEStronglyMeasurable (fun x ↦ |g θ (f x) * pk x * sv x i|)
      (volume.restrict (S \ lInfCube xStar δ)) := by
    rw [show (fun x ↦ |g θ (f x) * pk x * sv x i|) = fun x ↦ |g θ (f x)| * |pk x * sv x i|
      from funext fun _ ↦ by rw [mul_assoc, abs_mul]]
    exact (continuous_abs.comp_aestronglyMeasurable
      (aemeas_comp_on hdm (hf.mono Set.sdiff_subset) hg_mono)).mul
      hint_abs.aestronglyMeasurable.restrict
  have hpt : ∀ x ∈ S \ lInfCube xStar δ,
      |g θ (f x) * pk x * sv x i| ≤ g θ b * |pk x * sv x i| := fun x hx ↦ by
    rw [mul_assoc, abs_mul, abs_of_nonneg (hg_nn x hx.1)]
    exact mul_le_mul_of_nonneg_right (hg_mono (hS_out x hx)) (abs_nonneg _)
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hint_dom.mono' hmeas
    (ae_restrict_of_forall_mem hdm fun x hx ↦ by simpa [Real.norm_eq_abs] using hpt x hx))
    hint_dom hdm hpt).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_abs
    (ae_of_all _ fun _ ↦ abs_nonneg _)) hgb_nn).trans ?_
  rw [habs_pk, hrep.2, show (fun t : ℝ ↦ σ⁻¹ ^ 2 * |deriv p ((t - μ i) / σ)|) =
      fun t ↦ σ⁻¹ * (σ⁻¹ * |deriv p ((t - μ i) / σ)|) from funext fun _ ↦ by ring,
    integral_const_mul, integral_affine_scale (φ := fun z ↦ |deriv p z|) (μ i) σ hσ,
    div_eq_mul_inv, mul_comm (2 * p 0)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (integral_abs_deriv_le_two_mul_zero hreg hsym) (inv_nonneg.mpr hσ.le)) hgb_nn

private lemma setIntegral_cube_main_pos {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ}
    {θ D σ δ δ' : ℝ} {xStar μ : EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hsym : IsSymmUnimodalKernel p) (hstr : IsStrictPosDecreasingKernel p)
    (hg_mono : Monotone (g θ)) (hg_nn : ∀ x ∈ S, 0 ≤ g θ (f x))
    (hf_in : ∀ x ∈ lInfCube xStar δ', D < f x) (hcube : lInfCube xStar δ ⊆ S)
    (hδ' : 0 < δ') (hδ'_lt : δ' < δ) (hσ : 0 < σ) (i : Fin d)
    (hcase : μ i < xStar i - δ ∨ xStar i + δ < μ i) :
    g θ D / σ * (∏ j ∈ Finset.univ.erase i, (kernelCDF p ((xStar j - μ j + δ') / σ) -
        kernelCDF p ((xStar j - μ j - δ') / σ))) *
        |p ((xStar i - μ i + δ') / σ) - p ((xStar i - μ i - δ') / σ)| ≤
      (if μ i < xStar i - δ then 1 else -1) *
        ∫ x in lInfCube xStar δ, g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x *
          scoreVec d p μ (fun _ ↦ σ) x i := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hsymm := isSymmUnimodalKernel_iff.mp hsym
  have hstri := isStrictPosDecreasingKernel_iff.mp hstr
  have hdiff : Differentiable ℝ p := hr.1.differentiable (by decide)
  set pk := prodKernel d p μ (fun _ ↦ σ); set sv := scoreVec d p μ (fun _ ↦ σ)
  let sgn : ℝ := if μ i < xStar i - δ then 1 else -1
  have hsign_prod : ∀ x ∈ lInfCube xStar δ, 0 ≤ sgn * (pk x * sv x i) := fun x hx ↦ by
    rw [prodKernel_mul_scoreVec_coord hdiff hr.2.1 μ (fun _ ↦ σ) x i]
    have hrest_nn : 0 ≤ ∏ k ∈ Finset.univ.erase i, σ⁻¹ * p ((x k - μ k) / σ) :=
      Finset.prod_nonneg fun k _ ↦ mul_nonneg (inv_nonneg.mpr hσ.le) (hr.2.1 _)
    have hxi := abs_le.mp ((mem_lInfCube_iff.mp hx) i)
    rcases hcase with hlt | hgt
    · rw [show sgn = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hlt h, one_mul]
      exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (deriv_nonpos_of_strictAntiOn hdiff hstri.2 (div_pos (by linarith [hxi.1, hlt]) hσ))))
        hrest_nn
    · rw [show sgn = -1 from ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        neg_one_mul, neg_mul, neg_neg]
      have hz : (x i - μ i) / σ < 0 := div_neg_of_neg_of_pos (by linarith [hxi.2, hgt]) hσ
      have h1 := (hdiff (-((x i - μ i) / σ))).hasDerivAt.comp ((x i - μ i) / σ) (hasDerivAt_neg _)
      have h2 : HasDerivAt (fun t ↦ p (-t)) (deriv p ((x i - μ i) / σ)) ((x i - μ i) / σ) := by
        rw [show (fun t : ℝ ↦ p (-t)) = p from funext hsymm.1]; exact (hdiff _).hasDerivAt
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by
        linarith [h1.unique h2, deriv_nonpos_of_strictAntiOn hdiff hstri.2 (neg_pos.mpr hz)]))
        hrest_nn
  let φ_i : ℝ → ℝ := fun t ↦ sgn * (-(σ⁻¹ ^ 2 * deriv p ((t - μ i) / σ)))
  have hint_sgn_pk : Integrable (fun x ↦ sgn * (pk x * sv x i)) volume := by
    rw [show (fun x ↦ sgn * (pk x * sv x i)) = fun x ↦
        φ_i (x i) * ∏ k ∈ Finset.univ.erase i, σ⁻¹ * p ((x k - μ k) / σ) from funext fun x ↦ by
      rw [prodKernel_mul_scoreVec_coord hdiff hr.2.1 μ (fun _ ↦ σ) x i]; dsimp only [φ_i]; ring]
    exact (prod_replace_one hr.2.2.1 hr.2.2.2.1
      (((integrable_affine_scale (integrable_deriv_of_fisherRegular hreg) (μ i) σ hσ).const_mul
        (σ⁻¹ ^ 2)).neg.const_mul sgn) μ (fun _ : Fin d ↦ hσ) i).1
  have hint_full_cube : IntegrableOn (fun x ↦ sgn * (g θ (f x) * pk x * sv x i))
      (lInfCube xStar δ) volume := by
    obtain ⟨M_g, _, hM_g⟩ := exists_abs_bound_on_compact (isCompact_lInfCube xStar δ)
      (hf.mono hcube) hg_mono
    rw [show (fun x ↦ sgn * (g θ (f x) * pk x * sv x i)) =
        fun x ↦ g θ (f x) * (sgn * (pk x * sv x i)) from funext fun _ ↦ by ring]
    refine (hint_sgn_pk.integrableOn.const_mul M_g).mono'
      ((aemeas_comp_on (measurableSet_lInfCube xStar δ) (hf.mono hcube) hg_mono).mul
        hint_sgn_pk.aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem (measurableSet_lInfCube xStar δ) fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsign_prod x hx)]
        exact mul_le_mul_of_nonneg_right (hM_g x hx) (hsign_prod x hx))
  have hsub_cube : lInfCube xStar δ' ⊆ lInfCube xStar δ := fun _ hx ↦
    mem_lInfCube_iff.mpr fun k ↦ ((mem_lInfCube_iff.mp hx) k).trans hδ'_lt.le
  have hstep1 : g θ D * ∫ x in lInfCube xStar δ', sgn * (pk x * sv x i) ≤
      sgn * ∫ x in lInfCube xStar δ, g θ (f x) * pk x * sv x i := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact (setIntegral_mono_on (hint_sgn_pk.const_mul (g θ D)).integrableOn
      (hint_full_cube.mono_set hsub_cube) (measurableSet_lInfCube xStar δ') fun x hx ↦ by
        rw [show sgn * (g θ (f x) * pk x * sv x i) = g θ (f x) * (sgn * (pk x * sv x i)) by ring]
        exact mul_le_mul_of_nonneg_right (hg_mono (hf_in x hx).le)
          (hsign_prod x (hsub_cube hx))).trans (setIntegral_mono_set hint_full_cube
      (ae_restrict_of_forall_mem (measurableSet_lInfCube xStar δ) fun x hx ↦
        (mul_nonneg (hg_nn x (hcube hx)) (hsign_prod x hx)).trans_eq (by ring))
      (ae_of_all _ fun _ hx ↦ hsub_cube hx))
  let ψ_prod : Fin d → ℝ → ℝ := Function.update (fun k t ↦ σ⁻¹ * p ((t - μ k) / σ)) i φ_i
  have heq_f : (fun x ↦ sgn * (pk x * sv x i)) = fun x ↦ ∏ k : Fin d, ψ_prod k (x k) :=
    funext fun x ↦ by
      have hrest : ∏ k ∈ Finset.univ.erase i, ψ_prod k (x k) =
          ∏ k ∈ Finset.univ.erase i, σ⁻¹ * p ((x k - μ k) / σ) := Finset.prod_congr rfl fun k hk ↦
        by dsimp only [ψ_prod]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        prodKernel_mul_scoreVec_coord hdiff hr.2.1 μ (fun _ ↦ σ) x i,
        show ψ_prod i (x i) = φ_i (x i) by simp [ψ_prod], hrest]; dsimp only [φ_i]; ring
  have hfac_int : ∫ x in lInfCube xStar δ', sgn * (pk x * sv x i) =
      σ⁻¹ * (∏ j ∈ Finset.univ.erase i, (kernelCDF p ((xStar j - μ j + δ') / σ) -
        kernelCDF p ((xStar j - μ j - δ') / σ))) *
        |p ((xStar i - μ i + δ') / σ) - p ((xStar i - μ i - δ') / σ)| := by
    rw [heq_f, setIntegral_lInfCube_prod ψ_prod xStar hδ'.le,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest_int : ∏ j ∈ Finset.univ.erase i, ∫ t in xStar j - δ'..xStar j + δ', ψ_prod j t =
        ∏ j ∈ Finset.univ.erase i, (kernelCDF p ((xStar j - μ j + δ') / σ) -
          kernelCDF p ((xStar j - μ j - δ') / σ)) := Finset.prod_congr rfl fun j hj ↦ by
      dsimp only [ψ_prod]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        intervalIntegral_affine_scale hσ, sub_right_comm (xStar j) δ' (μ j),
        add_sub_right_comm (xStar j) δ' (μ j),
        ← kernelCDF_sub_kernelCDF hr.2.2.1 (div_le_div_of_nonneg_right (by linarith) hσ.le)]
    have hi_int : ∫ t in xStar i - δ'..xStar i + δ', ψ_prod i t =
        σ⁻¹ * |p ((xStar i - μ i + δ') / σ) - p ((xStar i - μ i - δ') / σ)| := by
      rw [show ψ_prod i = fun t ↦ -(sgn * σ⁻¹) * (σ⁻¹ * deriv p ((t - μ i) / σ)) by
          ext t; simp only [ψ_prod, Function.update_self, φ_i]; ring,
        intervalIntegral.integral_const_mul, intervalIntegral_affine_scale (p := deriv p) hσ,
        sub_right_comm (xStar i) δ' (μ i), add_sub_right_comm (xStar i) δ' (μ i),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ (hdiff z).hasDerivAt)
          ((hr.1.continuous_deriv (by decide)).continuousOn.intervalIntegrable)]
      have hlt_arg : (xStar i - μ i - δ') / σ < (xStar i - μ i + δ') / σ :=
        div_lt_div_of_pos_right (by linarith) hσ
      rcases hcase with hlt | hgt
      · rw [show sgn = 1 from ite_eq_left_iff.mpr fun h ↦ absurd hlt h, abs_of_neg (sub_neg.mpr
          (hstri.2 (div_pos (by linarith) hσ).le ((div_pos (by linarith) hσ).le.trans hlt_arg.le)
            hlt_arg))]; ring
      · rw [show sgn = -1 from ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
        have hneg_ge : 0 ≤ -((xStar i - μ i + δ') / σ) :=
          neg_nonneg.mpr (div_neg_of_neg_of_pos (by linarith) hσ).le
        have hp_lt : p ((xStar i - μ i - δ') / σ) < p ((xStar i - μ i + δ') / σ) := by
          simpa [hsymm.1] using
            hstri.2 hneg_ge (hneg_ge.trans (neg_lt_neg hlt_arg).le) (neg_lt_neg hlt_arg)
        rw [abs_of_pos (sub_pos.mpr hp_lt)]; ring
    rw [hrest_int, hi_int]; ring
  rw [hfac_int] at hstep1; change _ ≤ sgn * _; simpa [div_eq_mul_inv, mul_assoc] using hstep1

private lemma exists_window_lower_bounds {p : ℝ → ℝ} {I K M σ δ δ' : ℝ}
    (hreg : IsFisherRegularKernel p I K) (hsym : IsSymmUnimodalKernel p)
    (hstr : IsStrictPosDecreasingKernel p) (hM : 0 < M) (hδ' : 0 < δ') (hδ'_lt : δ' < δ)
    (hσ : 0 < σ) (x₀ : ℝ) :
    (∃ C > 0, ∀ μ : ℝ, |μ| < M →
      C ≤ kernelCDF p ((x₀ - μ + δ') / σ) - kernelCDF p ((x₀ - μ - δ') / σ)) ∧
    (∃ c > 0, ∀ μ : ℝ, |μ| < M → (μ < x₀ - δ ∨ x₀ + δ < μ) →
      c ≤ |p ((x₀ - μ + δ') / σ) - p ((x₀ - μ - δ') / σ)|) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hsymm := isSymmUnimodalKernel_iff.mp hsym
  have hstri := isStrictPosDecreasingKernel_iff.mp hstr
  refine ⟨?_, ?_⟩
  · let a : ℝ := (x₀ - M - δ') / σ; let b : ℝ := (x₀ + M + δ') / σ
    have hsub : ∀ μ : ℝ, |μ| ≤ M →
        Icc ((x₀ - μ) / σ - δ' / σ) ((x₀ - μ) / σ + δ' / σ) ⊆ Icc a b := fun μ hμ t ht ↦ by
      have hμ' := abs_le.mp hμ
      exact ⟨((div_le_div_of_nonneg_right (by linarith [hμ'.2]) hσ.le).trans_eq
          (sub_div _ _ _)).trans ht.1, (ht.2.trans_eq (add_div _ _ _).symm).trans
          (div_le_div_of_nonneg_right (by linarith [hμ'.1]) hσ.le)⟩
    have hwin := fun x hx ↦ kernelCDF_gap_on_window (div_pos hδ' hσ)
      hr.1.continuous.continuousOn (fun t _ ↦ hstri.1 t) hr.2.2.1 (a := a) (b := b) (x := x) hx
    refine ⟨2 * (δ' / σ) * sInf (p '' Icc a b), mul_pos (mul_pos two_pos (div_pos hδ' hσ))
      (hwin (x₀ / σ) (by simpa using hsub 0 (by simpa using hM.le))).1, fun μ hμ ↦ ?_⟩
    simpa [show (x₀ - μ) / σ + δ' / σ = (x₀ - μ + δ') / σ by ring,
      show (x₀ - μ) / σ - δ' / σ = (x₀ - μ - δ') / σ by ring] using
      (hwin ((x₀ - μ) / σ) (hsub μ hμ.le)).2
  · let U : ℝ := max (|x₀| + M) δ; let c₀ : ℝ := (δ + U) / (2 * σ); let r : ℝ := (U - δ) / (2 * σ)
    have hr_nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr (le_max_right _ _)) (by linarith)
    have hc_gap : r + δ' / σ < |c₀| := by
      rw [abs_of_pos (div_pos (by linarith [le_max_right (|x₀| + M) δ]) (by linarith))]
      have : c₀ - r = δ / σ := by dsimp [c₀, r]; ring
      linarith [div_lt_div_of_pos_right hδ'_lt hσ]
    obtain ⟨c1, hc1_pos, hc1⟩ := kernelPDF_gap_away_from_mode hr.1.continuous hsymm.1 hstri.2
      (div_pos hδ' hσ) hr_nn hc_gap
    obtain ⟨c2, hc2_pos, hc2⟩ := kernelPDF_gap_away_from_mode hr.1.continuous hsymm.1 hstri.2
      (div_pos hδ' hσ) hr_nn (by rwa [abs_neg])
    refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun μ hμ hcase ↦ ?_⟩
    have hxm : |x₀ - μ| ≤ U :=
      (abs_sub x₀ μ).trans ((by linarith : |x₀| + |μ| ≤ |x₀| + M).trans (le_max_left _ _))
    rcases hcase with hlt | hgt
    · have hdist : |(x₀ - μ) / σ - c₀| ≤ r := by
        have h1 := div_le_div_of_nonneg_right (by linarith : δ ≤ x₀ - μ) hσ.le
        have h2 := div_le_div_of_nonneg_right ((le_abs_self _).trans hxm) hσ.le
        have : c₀ + r = U / σ := by dsimp [c₀, r]; ring
        have : c₀ - r = δ / σ := by dsimp [c₀, r]; ring
        rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
      simpa [add_div, sub_div] using (min_le_left c1 c2).trans (hc1 _ hdist)
    · have hdist : |(x₀ - μ) / σ - (-c₀)| ≤ r := by
        have h1 := div_le_div_of_nonneg_right (by linarith : x₀ - μ ≤ -δ) hσ.le
        have h2 := div_le_div_of_nonneg_right (by linarith [neg_abs_le (x₀ - μ), hxm] :
          -U ≤ x₀ - μ) hσ.le
        have : -c₀ + r = (-δ) / σ := by dsimp [c₀, r]; ring
        have : -c₀ - r = (-U) / σ := by dsimp [c₀, r]; ring
        rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
      simpa [add_div, sub_div] using (min_le_right c1 c2).trans (hc2 _ hdist)

private lemma isoSmoothedGrad_coord_split {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ σ δ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hreg : IsFisherRegularKernel p I K)
    (hmono : Monotone (g θ)) (hσ : 0 < σ) (hcube : lInfCube xStar δ ⊆ S)
    (μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    isoSmoothedGrad d S f p g θ σ μ i =
      (∫ x in lInfCube xStar δ,
        g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x * scoreVec d p μ (fun _ ↦ σ) x i) +
      (∫ x in S \ lInfCube xStar δ,
        g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x * scoreVec d p μ (fun _ ↦ σ) x i) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hsc := prodKernel_mul_norm_scoreVec_integrable hreg μ (fun _ : Fin d ↦ hσ)
  obtain ⟨Mg, _, hMg⟩ := exists_abs_bound_on_compact hS hf hmono
  have hint_vec : IntegrableOn (fun x ↦ (g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x) •
      scoreVec d p μ (fun _ ↦ σ) x) S volume := by
    refine (hsc.1.const_mul Mg).integrableOn.mono'
      (((aemeas_comp_on hS.measurableSet hf hmono).mul
        (continuous_prodKernel hr.1.continuous μ (fun _ ↦ σ)).aestronglyMeasurable.restrict).smul
        (measurable_scoreVec_local hr.1.continuous μ).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem hS.measurableSet fun x hx ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (prodKernel_nonneg hr.2.1 μ (fun _ ↦ hσ) x), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hMg x hx)
      (mul_nonneg (prodKernel_nonneg hr.2.1 μ (fun _ ↦ hσ) x) (norm_nonneg _))
  rw [isoSmoothedGrad_def, smoothedGrad_def]
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x in S, _) = _
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec]
  have heq_coord : (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) ((g θ (f x) *
      prodKernel d p μ (fun _ ↦ σ) x) • scoreVec d p μ (fun _ ↦ σ) x)) = fun x ↦
      g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x * scoreVec d p μ (fun _ ↦ σ) x i :=
    funext fun _ ↦ by simp [EuclideanSpace.proj, smul_eq_mul, mul_assoc]
  have hint_coord : IntegrableOn (fun x ↦ g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x *
      scoreVec d p μ (fun _ ↦ σ) x i) S volume :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint_vec).congr
      (ae_of_all _ (congrFun heq_coord))
  rw [heq_coord]
  conv_lhs => rw [show S = lInfCube xStar δ ∪ (S \ lInfCube xStar δ) from by
    ext x; by_cases hx : x ∈ lInfCube xStar δ <;> simp [hx, @hcube x]]
  exact setIntegral_union (Set.disjoint_left.mpr <| by intro _ hx1 hx2; exact hx2.2 hx1)
    (hS.measurableSet.diff (measurableSet_lInfCube xStar δ))
    (hint_coord.mono_set hcube) (hint_coord.mono_set Set.sdiff_subset)

/-- Global-optimum invariance (`\label{thm:invariance}`, repaired with explicit
`IsStrictPosDecreasingKernel p`, `IsNonnegTransform g`, `IsAmplifyingOn g (Ioi 0)`, and
`0 < f xStar`). -/
theorem thm_invariance {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {σ M δ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hmax : IsUniqueGlobalMaxOn S f xStar)
    (hf_pos : 0 < f xStar) (hreg : IsFisherRegularKernel p I K)
    (hsym : IsSymmUnimodalKernel p) (hstr : IsStrictPosDecreasingKernel p)
    (hg_mono : IsMonotoneTransform g) (hg_nn : IsNonnegTransform g)
    (hg_amp : IsAmplifyingOn g (Ioi 0)) (hσ : 0 < σ) (hM : 0 < M) (hδ : 0 < δ)
    (hcube : lInfCube xStar δ ⊆ S) :
    ∃ θ₀ > 0, ∀ θ > θ₀, ∀ μ : EuclideanSpace ℝ (Fin d), (∀ k : Fin d, |μ k| < M) →
      ∀ i : Fin d, (μ i < xStar i - δ → 0 < isoSmoothedGrad d S f p g θ σ μ i) ∧
        (xStar i + δ < μ i → isoSmoothedGrad d S f p g θ σ μ i < 0) := by
  have hr := isFisherRegularKernel_iff.mp hreg
  obtain ⟨b, D, δ', hb_pos, hb_lt_D, _, hδ'_pos, hδ'_lt, hS_out, hf_in⟩ :=
    exists_cube_bounds hS hf hmax hf_pos hδ hcube
  have hwin := fun k ↦ exists_window_lower_bounds hreg hsym hstr hM hδ'_pos hδ'_lt hσ (xStar k)
  choose C_j hCj_pos hCj using fun j : Fin d ↦ (hwin j).1
  choose c_i hci_pos hci using fun i : Fin d ↦ (hwin i).2
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, zero_lt_one, fun _ _ _ _ i ↦ Fin.elim0 i⟩
  let c_low : Fin d → ℝ := fun i ↦ (∏ j ∈ Finset.univ.erase i, C_j j) * c_i i
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let c_min : ℝ := Finset.univ.inf' hne_fin c_low
  have hcmin_pos : 0 < c_min := (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦
    mul_pos (Finset.prod_pos fun j _ ↦ hCj_pos j) (hci_pos i)
  obtain ⟨θ₀, hθ₀⟩ := tendsto_atTop_atTop.mp
    ((isAmplifyingOn_iff.mp hg_amp) D (hb_pos.trans hb_lt_D) b hb_pos hb_lt_D)
    ((2 * p 0) / c_min + 1)
  refine ⟨max θ₀ 1, by positivity, fun θ hθ μ hM_bound i ↦ ?_⟩
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one ((le_max_right θ₀ 1).trans hθ.le)
  have hmono_θ : Monotone (g θ) := ((isMonotoneTransform_iff.mp hg_mono) θ hθ_pos).monotone
  have hg_nn_θ := (isNonnegTransform_iff.mp hg_nn) θ hθ_pos
  have hgnn_θ := fun x (_ : x ∈ S) ↦ hg_nn_θ (f x)
  have hgb_pos : 0 < g θ b := lt_of_le_of_ne (hg_nn_θ b) fun heq ↦ by
    have h1 := hθ₀ θ ((le_max_left θ₀ 1).trans hθ.le); rw [← heq, div_zero] at h1
    linarith [div_nonneg (mul_nonneg zero_le_two (hr.2.1 0)) hcmin_pos.le]
  have hdom : g θ b * (2 * p 0 / σ) < g θ D / σ * c_min := by
    have hmul := mul_lt_mul_of_pos_right ((lt_add_one _).trans_le
      (hθ₀ θ ((le_max_left θ₀ 1).trans hθ.le))) (div_pos (mul_pos hgb_pos hcmin_pos) hσ)
    rwa [show 2 * p 0 / c_min * (g θ b * c_min / σ) = g θ b * (2 * p 0 / σ) by
      field_simp [hcmin_pos.ne', hσ.ne'], show g θ D / g θ b * (g θ b * c_min / σ) =
      g θ D / σ * c_min by field_simp [hgb_pos.ne', hσ.ne']] at hmul
  have hcommon : ∀ hc : μ i < xStar i - δ ∨ xStar i + δ < μ i,
      0 < (if μ i < xStar i - δ then 1 else -1) * isoSmoothedGrad d S f p g θ σ μ i := fun hc ↦ by
    have hprod_le : ∏ j ∈ Finset.univ.erase i, C_j j ≤ ∏ j ∈ Finset.univ.erase i,
        (kernelCDF p ((xStar j - μ j + δ') / σ) - kernelCDF p ((xStar j - μ j - δ') / σ)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ (hCj_pos j).le) (fun j _ ↦ hCj j (μ j) (hM_bound j))
    have hmain_cmin : g θ D / σ * c_min ≤ (if μ i < xStar i - δ then 1 else -1) *
        ∫ x in lInfCube xStar δ, g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x *
          scoreVec d p μ (fun _ ↦ σ) x i :=
      (mul_le_mul_of_nonneg_left ((Finset.inf'_le c_low (Finset.mem_univ i)).trans
        (mul_le_mul hprod_le (hci i (μ i) (hM_bound i) hc) (hci_pos i).le
          (Finset.prod_nonneg fun j _ ↦ (hCj_pos j).le.trans (hCj j (μ j) (hM_bound j)))))
        (div_nonneg (hg_nn_θ D) hσ.le)).trans <| (mul_assoc _ _ _).ge.trans
        (setIntegral_cube_main_pos hf hreg hsym hstr hmono_θ hgnn_θ hf_in hcube hδ'_pos hδ'_lt
          hσ i hc)
    have hrem_sgn : -(g θ b * (2 * p 0 / σ)) ≤ (if μ i < xStar i - δ then 1 else -1) *
        ∫ x in S \ lInfCube xStar δ, g θ (f x) * prodKernel d p μ (fun _ ↦ σ) x *
          scoreVec d p μ (fun _ ↦ σ) x i := neg_le_of_abs_le <| by
      rw [abs_mul, show |(if μ i < xStar i - δ then (1 : ℝ) else -1)| = 1 by split_ifs <;> simp,
        one_mul]
      exact setIntegral_cube_remainder_le hS hf hreg hsym hmono_θ (hg_nn_θ b) hgnn_θ hS_out hσ μ i
    rw [isoSmoothedGrad_coord_split hS hf hreg hmono_θ hσ hcube μ i, mul_add]; linarith
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · simpa [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] using hcommon (Or.inl hlt)
  · have h := hcommon (Or.inr hgt)
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), neg_one_mul, neg_pos] at h

/-- Stationary-point confinement remark following `\label{thm:invariance}`: any stationary point
`μ` with `‖μ‖_∞ < M` for `θ > θ₀` must lie in `lInfCube xStar δ`. -/
theorem stationary_in_lInfCube_of_invariance {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {θ₀ θ σ M δ : ℝ}
    (hinv : ∀ θ' > θ₀, ∀ μ : EuclideanSpace ℝ (Fin d), (∀ k : Fin d, |μ k| < M) →
      ∀ i : Fin d, (μ i < xStar i - δ → 0 < isoSmoothedGrad d S f p g θ' σ μ i) ∧
        (xStar i + δ < μ i → isoSmoothedGrad d S f p g θ' σ μ i < 0))
    (hθ : θ₀ < θ) {μ : EuclideanSpace ℝ (Fin d)} (hM : ∀ k : Fin d, |μ k| < M)
    (hstat : isoSmoothedGrad d S f p g θ σ μ = 0) :
    μ ∈ lInfCube xStar δ := mem_lInfCube_iff.mpr fun i ↦ abs_le.mpr <| by
  have hcoord := hinv θ hθ μ hM i
  have hzero : isoSmoothedGrad d S f p g θ σ μ i = 0 := by simp [hstat]
  exact ⟨by by_contra h; linarith [hcoord.1 (by linarith)],
    by by_contra h; linarith [hcoord.2 (by linarith)]⟩

end GlobalOptimumInvariance

end Papers.arxiv_2605_27316
