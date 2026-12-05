module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "Berezin Transform Commutators", arXiv:2610.33937,
   https://arxiv.org/abs/2610.33937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Papers.arxiv_2610_33937.NearDiagonalCancellation
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# Compactness of the Berezin Transform Commutator (Section 5 & Theorem 1.1)

This module formalizes Lemmas 5.1, 5.2, and 5.4, Theorem 5.1 (`\label{thm:compactness}`),
and Theorem 1.1 (`\label{thm:main}`, lines 238–244) of Alexander Borichev, Gérard Fantolini,
and El-Hassan Youssfi, *Berezin Transform Commutators* (`arXiv:2610.33937`):

1. **Auxiliary Gaussian Bergman operators & far-off-diagonal decay (Lemmas 5.1 & 5.2)**:
   `gaussianBergmanKernelCLM`, `gaussianBergmanTailKernelCLM`,
   `tendsto_norm_gaussianBergmanTailKernelCLM`, `commutatorFarCLM`, and
   `tendsto_norm_commutatorFarCLM`.
2. **Norm-limit decomposition & compactness (Lemma 5.4, Theorem 5.1, Theorem 1.1)**:
   `commutatorNearOuterCLM`, `tendsto_norm_commutatorNearOuterCLM`, `commutatorInnerCLM`,
   `isHilbertSchmidt_commutatorInnerCLM`, `isCompactOperator_commutatorInnerCLM`,
   `isCompactOperator_berezinCommutator_of_two_lt`, `berezinCommutator_two_eq_zero`, and
   `isCompactOperator_berezinCommutator`.

## Main declarations

- `Papers.arxiv_2610_33937.gaussianBergmanKernelCLM`
- `Papers.arxiv_2610_33937.gaussianBergmanTailKernelCLM`
- `Papers.arxiv_2610_33937.tendsto_norm_gaussianBergmanTailKernelCLM`
- `Papers.arxiv_2610_33937.commutatorFarCLM`
- `Papers.arxiv_2610_33937.tendsto_norm_commutatorFarCLM`
- `Papers.arxiv_2610_33937.commutatorNearOuterCLM`
- `Papers.arxiv_2610_33937.tendsto_norm_commutatorNearOuterCLM`
- `Papers.arxiv_2610_33937.commutatorInnerCLM`
- `Papers.arxiv_2610_33937.isHilbertSchmidt_commutatorInnerCLM`
- `Papers.arxiv_2610_33937.isCompactOperator_commutatorInnerCLM`
- `Papers.arxiv_2610_33937.isCompactOperator_berezinCommutator_of_two_lt`
- `Papers.arxiv_2610_33937.berezinCommutator_two_eq_zero`
- `Papers.arxiv_2610_33937.isCompactOperator_berezinCommutator`

## Source correspondence

From `BFY2-l.tex` (`arXiv:2610.33937`):

- Theorem 1.1 (`\label{thm:main}`, lines 238–244): `berezinCommutator_two_eq_zero`,
  `isCompactOperator_berezinCommutator`.
- Theorem 5.1 (`\label{thm:compactness}`, lines 790–797):
  `isCompactOperator_berezinCommutator_of_two_lt`.
- Lemma 5.1 (`\label{lem:K0}`, lines 816–841): `gaussianBergmanKernelCLM`,
  `gaussianBergmanTailKernelCLM`, `tendsto_norm_gaussianBergmanTailKernelCLM`.
- Lemma 5.2 (`\label{lem:far}`, lines 844–905): `commutatorFarCLM`,
  `tendsto_norm_commutatorFarCLM`.
- Equation `\eqref{tl}` (lines 953–967): `commutatorNearOuterCLM`,
  `tendsto_norm_commutatorNearOuterCLM`.
- Lemma 5.4 (`\label{lem:int}`, lines 969–979): `commutatorInnerCLM`,
  `isHilbertSchmidt_commutatorInnerCLM`, `isCompactOperator_commutatorInnerCLM`.
-/

namespace Papers.arxiv_2610_33937

noncomputable section

open scoped Topology ENNReal NNReal
open Filter Function MeasureTheory Set

/-! ### 1. Auxiliary Gaussian Bergman Kernel & Far-Off-Diagonal Decay (`\label{lem:K0}`,
`\label{lem:far}`) -/

private lemma ofReal_toNNReal_eq (x : ℝ) :
    ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x := by
  simp [ENNReal.ofReal]

private lemma inv_intrinsicScale_eq_comp (m α : ℝ) (z : ℂ) :
    (intrinsicScale m α z)⁻¹ = ((m * Real.sqrt α) / 2) * (max 1 ‖z‖) ^ (m / 2 - 1) := by
  rw [intrinsicScale_def]
  have hmax : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  rw [mul_inv, inv_div, ← Real.rpow_neg hmax.le]; congr 2; ring

private lemma integralOperatorLp_congr_bounds {K : ℂ → ℂ → ℂ →L[ℂ] ℂ}
    {hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)}
    {A₁ B₁ A₂ B₂ : ℝ≥0}
    {hA₁ : ∀ᵐ x ∂volume, ∫⁻ y : ℂ, ‖K x y‖ₑ ∂volume ≤ A₁}
    {hB₁ : ∀ᵐ y : ℂ, ∫⁻ x : ℂ, ‖K x y‖ₑ ∂volume ≤ B₁}
    {hA₂ : ∀ᵐ x ∂volume, ∫⁻ y : ℂ, ‖K x y‖ₑ ∂volume ≤ A₂}
    {hB₂ : ∀ᵐ y : ℂ, ∫⁻ x : ℂ, ‖K x y‖ₑ ∂volume ≤ B₂} :
    TauCeti.integralOperatorLp K 2 hK hA₁ hB₁ = TauCeti.integralOperatorLp K 2 hK hA₂ hB₂ :=
  ContinuousLinearMap.ext fun u ↦
    Lp.ext ((TauCeti.coeFn_integralOperatorLp u).trans (TauCeti.coeFn_integralOperatorLp u).symm)

private def auxGaussianOpKernel (m α c : ℝ) (z w : ℂ) : ℂ →L[ℂ] ℂ :=
  (auxGaussianKernel m α c z w : ℂ) • ContinuousLinearMap.id ℂ ℂ

private def auxGaussianTailOpKernel (m α c M : ℝ) (z w : ℂ) : ℂ →L[ℂ] ℂ :=
  ((Set.indicator {w' | M < bergmanDist m α z w'} (auxGaussianKernel m α c z) w : ℝ) : ℂ) •
    ContinuousLinearMap.id ℂ ℂ

private lemma measurableSet_bergmanDist_gt {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (M : ℝ) :
    MeasurableSet {p : ℂ × ℂ | M < bergmanDist m α p.1 p.2} :=
  (isOpen_lt continuous_const (bergmanDist_continuous hm hα)).measurableSet

private lemma exists_auxGaussian_row_col_bound {m α c : ℝ} (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ z : ℂ, ∫⁻ w : ℂ, ‖auxGaussianOpKernel m α c z w‖ₑ ∂volume ≤ C) ∧
      (∀ w : ℂ, ∫⁻ z : ℂ, ‖auxGaussianOpKernel m α c z w‖ₑ ∂volume ≤ C) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_sup, hC_sup, hsup⟩ := sup_integral_gaussian_bergman_lt_top hm hα hc
  let C : ℝ≥0 := Real.toNNReal C_sup
  have hrow : ∀ x : ℂ, ∫⁻ y : ℂ, ENNReal.ofReal (auxGaussianKernel m α c x y) ∂volume ≤ C :=
    fun x ↦ by
      rw [ofReal_toNNReal_eq, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_auxGaussianKernel hm hα hc x)
        (ae_of_all _ fun y ↦ auxGaussianKernel_nonneg hm0 hα c x y)]
      have hsup_x : ∫ w : ℂ, auxGaussianKernel m α c x w ∂volume ≤ C_sup := by
        simpa only [auxGaussianKernel_def] using hsup x
      exact ENNReal.ofReal_le_ofReal hsup_x
  have hnorm : ∀ x y : ℂ, ‖auxGaussianOpKernel m α c x y‖ₑ =
      ENNReal.ofReal (auxGaussianKernel m α c x y) := fun x y ↦ by
    rw [auxGaussianOpKernel, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id,
      mul_one, Complex.nnNorm_real, Real.nnNorm_of_nonneg (auxGaussianKernel_nonneg hm0 hα c x y),
      ENNReal.ofReal_eq_coe_nnreal (auxGaussianKernel_nonneg hm0 hα c x y)]
  refine ⟨C, Real.toNNReal_pos.mpr hC_sup, fun z ↦ ?_, fun w ↦ ?_⟩
  · simp_rw [hnorm]; exact hrow z
  · simp_rw [hnorm]; refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_).trans (hrow w)
    rw [auxGaussianKernel_symm]

private lemma aestronglyMeasurable_auxGaussianOpKernel {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    (c : ℝ) :
    AEStronglyMeasurable (Function.uncurry (auxGaussianOpKernel m α c)) (volume.prod volume) :=
  ((Complex.continuous_ofReal.comp (continuous_auxGaussianKernel hm hα c)).smul
    continuous_const).aestronglyMeasurable

private lemma aestronglyMeasurable_auxGaussianTailOpKernel {m α : ℝ} (hm : 2 < m) (hα : 0 < α)
    (c M : ℝ) :
    AEStronglyMeasurable (Function.uncurry (auxGaussianTailOpKernel m α c M))
      (volume.prod volume) := by
  have heq : Function.uncurry (auxGaussianTailOpKernel m α c M) =
      {p : ℂ × ℂ | M < bergmanDist m α p.1 p.2}.indicator
        (Function.uncurry (auxGaussianOpKernel m α c)) := by
    ext ⟨z, w⟩
    by_cases h : M < bergmanDist m α z w <;> simp [auxGaussianTailOpKernel, auxGaussianOpKernel, h]
  rw [heq]
  exact (aestronglyMeasurable_auxGaussianOpKernel hm hα c).indicator
    (measurableSet_bergmanDist_gt hm hα M)

private lemma exists_auxGaussianTail_row_col_bound {m α c : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hc : 0 < c) (M : ℝ) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ z : ℂ, ∫⁻ w : ℂ, ‖auxGaussianTailOpKernel m α c M z w‖ₑ ∂volume ≤ C) ∧
      (∀ w : ℂ, ∫⁻ z : ℂ, ‖auxGaussianTailOpKernel m α c M z w‖ₑ ∂volume ≤ C) := by
  obtain ⟨C, hC, hrow, hcol⟩ := exists_auxGaussian_row_col_bound hm hα hc
  have hle : ∀ z w : ℂ,
      ‖auxGaussianTailOpKernel m α c M z w‖ₑ ≤ ‖auxGaussianOpKernel m α c z w‖ₑ := fun z w ↦ by
    by_cases h : M < bergmanDist m α z w <;> simp [auxGaussianTailOpKernel, auxGaussianOpKernel, h]
  exact ⟨C, hC, fun z ↦ (lintegral_mono fun w ↦ hle z w).trans (hrow z),
    fun w ↦ (lintegral_mono fun z ↦ hle z w).trans (hcol w)⟩

public section

/-- **Lemma 5.1 (`\label{lem:K0}`)**: bounded integral operator `\mathcal{L}` on
`L^2(\mathbb{C}, dA)` with kernel
`L(z, w) = \exp(-c d_\alpha(z, w)^2) / (\tau_\alpha(z) \tau_\alpha(w))`. -/
def gaussianBergmanKernelCLM (m α c : ℝ) (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  TauCeti.integralOperatorLp (auxGaussianOpKernel m α c) 2
    (aestronglyMeasurable_auxGaussianOpKernel hm hα c)
    (ae_of_all _ (exists_auxGaussian_row_col_bound hm hα hc).choose_spec.2.1)
    (ae_of_all _ (exists_auxGaussian_row_col_bound hm hα hc).choose_spec.2.2)

/-- **Lemma 5.1 (`\label{lem:K0}`)**: truncated integral operator `\mathcal{L}^M` on
`L^2(\mathbb{C}, dA)` with kernel `\mathbf{1}_{\{d_\alpha(z, w) > M\}} L(z, w)`. -/
def gaussianBergmanTailKernelCLM (m α c M : ℝ) (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  TauCeti.integralOperatorLp (auxGaussianTailOpKernel m α c M) 2
    (aestronglyMeasurable_auxGaussianTailOpKernel hm hα c M)
    (ae_of_all _ (exists_auxGaussianTail_row_col_bound hm hα hc M).choose_spec.2.1)
    (ae_of_all _ (exists_auxGaussianTail_row_col_bound hm hα hc M).choose_spec.2.2)

/-- **Lemma 5.1 (`\label{lem:K0}`, lines 816–841)**: the truncated auxiliary Gaussian Bergman
operator `\mathcal{L}^M` satisfies `\|\mathcal{L}^M\| \to 0` as `M \to \infty`. -/
theorem tendsto_norm_gaussianBergmanTailKernelCLM {m α c : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hc : 0 < c) :
    Tendsto (fun M : ℝ ↦ ‖gaussianBergmanTailKernelCLM m α c M hm hα hc‖) atTop (𝓝 0) := by
  have hm0 : 0 < m := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, _, htail⟩ := exists_integral_gaussian_bergman_tail_le hm hα hc (ε / 2) (half_pos hε)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let B : ℝ≥0 := Real.toNNReal (ε / 2)
  have hS_meas : ∀ z : ℂ, MeasurableSet {w : ℂ | M < bergmanDist m α z w} := fun z ↦
    (isOpen_lt continuous_const
      (Continuous.comp (bergmanDist_continuous hm hα)
        (continuous_const.prodMk continuous_id))).measurableSet
  have hnorm : ∀ x y : ℂ, ‖auxGaussianTailOpKernel m α c M x y‖ₑ =
      ENNReal.ofReal
        (Set.indicator {w' | M < bergmanDist m α x w'} (auxGaussianKernel m α c x) y) :=
    fun x y ↦ by
      have hind_nn : 0 ≤
          Set.indicator {w' | M < bergmanDist m α x w'} (auxGaussianKernel m α c x) y :=
        Set.indicator_nonneg (fun _ _ ↦ auxGaussianKernel_nonneg hm0 hα c x _) y
      rw [auxGaussianTailOpKernel, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id,
        mul_one, Complex.nnNorm_real, Real.nnNorm_of_nonneg hind_nn,
        ENNReal.ofReal_eq_coe_nnreal hind_nn]
  have hrow : ∀ z : ℂ, ∫⁻ w : ℂ, ‖auxGaussianTailOpKernel m α c M z w‖ₑ ∂volume ≤ B := fun z ↦ by
    simp_rw [hnorm]
    rw [ofReal_toNNReal_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_auxGaussianKernel hm hα hc z).indicator (hS_meas z))
      (ae_of_all _ fun w ↦
        Set.indicator_nonneg (fun _ _ ↦ auxGaussianKernel_nonneg hm0 hα c z _) w)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq (integral_congr_ae (ae_of_all _ fun w ↦ ?_))).trans
      (htail M hM z))
    by_cases h : M < bergmanDist m α z w <;> simp [h, auxGaussianKernel_def]
  have hcol : ∀ w : ℂ, ∫⁻ z : ℂ, ‖auxGaussianTailOpKernel m α c M z w‖ₑ ∂volume ≤ B := fun w ↦ by
    simp_rw [hnorm]
    have hpt : ∀ z : ℂ,
        ENNReal.ofReal
            (Set.indicator {w' | M < bergmanDist m α z w'} (auxGaussianKernel m α c z) w) =
          ENNReal.ofReal
            (Set.indicator {z' | M < bergmanDist m α w z'} (auxGaussianKernel m α c w) z) := by
      intro z
      by_cases h : M < bergmanDist m α z w
      · have h' : M < bergmanDist m α w z := by rwa [bergmanDist_symm]
        simp only [Set.indicator_of_mem (show w ∈ {w' | M < bergmanDist m α z w'} from h),
          Set.indicator_of_mem (show z ∈ {z' | M < bergmanDist m α w z'} from h'),
          auxGaussianKernel_symm]
      · have h' : ¬ M < bergmanDist m α w z := by rwa [bergmanDist_symm]
        simp [h, h']
    simp_rw [hpt]
    rw [ofReal_toNNReal_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_auxGaussianKernel hm hα hc w).indicator (hS_meas w))
      (ae_of_all _ fun z ↦
        Set.indicator_nonneg (fun _ _ ↦ auxGaussianKernel_nonneg hm0 hα c w _) z)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq (integral_congr_ae (ae_of_all _ fun z ↦ ?_))).trans
      (htail M hM w))
    by_cases h : M < bergmanDist m α w z <;> simp [h, auxGaussianKernel_def]
  have hop := TauCeti.norm_integralOperatorLp_le_max (p := (2 : ℝ≥0∞))
    (hK := aestronglyMeasurable_auxGaussianTailOpKernel hm hα c M)
    (hA := ae_of_all _ hrow) (hB := ae_of_all _ hcol)
  have hB_le : ((max B B : ℝ≥0) : ℝ) ≤ ε / 2 := by
    rw [max_self, Real.coe_toNNReal (ε / 2) (half_pos hε).le]
  rw [gaussianBergmanTailKernelCLM, integralOperatorLp_congr_bounds
    (hA₂ := ae_of_all _ hrow) (hB₂ := ae_of_all _ hcol)]
  exact (hop.trans hB_le).trans_lt (half_lt_self hε)

end

private def commutatorTruncOpKernel (m α β : ℝ) (S : Set (ℂ × ℂ)) (z w : ℂ) : ℂ →L[ℂ] ℂ :=
  ((S.indicator (Function.uncurry (commutatorKernel m α β)) (z, w) : ℝ) : ℂ) •
    ContinuousLinearMap.id ℂ ℂ

private lemma stronglyMeasurable_commutatorKernel {m α β : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hβ : 0 < β) : StronglyMeasurable (Function.uncurry (commutatorKernel m α β)) := by
  have heq : Function.uncurry (commutatorKernel m α β) =
      fun p : ℂ × ℂ ↦ ∫ u : ℂ, commutatorKernelDiff m α β p.1 u p.2 ∂volume :=
    funext fun p ↦ commutatorKernel_def m α β p.1 p.2
  rw [heq]
  exact (continuous_commutatorKernelDiff (by linarith) hα hβ).stronglyMeasurable
    |>.integral_prod_right'

private lemma aestronglyMeasurable_commutatorTruncOpKernel {m α β : ℝ} (hm : 2 < m)
    (hα : 0 < α) (hβ : 0 < β) {S : Set (ℂ × ℂ)} (hS : MeasurableSet S) :
    AEStronglyMeasurable (Function.uncurry (commutatorTruncOpKernel m α β S))
      (volume.prod volume) := by
  have heq : Function.uncurry (commutatorTruncOpKernel m α β S) =
      S.indicator (fun p : ℂ × ℂ ↦
        ((Function.uncurry (commutatorKernel m α β) p : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ ℂ) := by
    ext ⟨z, w⟩; by_cases h : (z, w) ∈ S <;> simp [commutatorTruncOpKernel, h]
  rw [heq]
  exact ((Complex.continuous_ofReal.comp_stronglyMeasurable
    (stronglyMeasurable_commutatorKernel hm hα hβ)).smul
    stronglyMeasurable_const).aestronglyMeasurable.indicator hS

private lemma exists_commutatorTrunc_row_col_bound {m α β : ℝ} (hm : 2 < m) (hα : 0 < α)
    (hβ : 0 < β) (S : Set (ℂ × ℂ)) :
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ z : ℂ, ∫⁻ w : ℂ, ‖commutatorTruncOpKernel m α β S z w‖ₑ ∂volume ≤ C) ∧
      (∀ w : ℂ, ∫⁻ z : ℂ, ‖commutatorTruncOpKernel m α β S z w‖ₑ ∂volume ≤ C) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, c, hc, hker⟩ := abs_commutatorKernel_le hm hα hβ
  obtain ⟨C_sup, hC_sup, hsup⟩ := sup_integral_gaussian_bergman_lt_top hm hα hc
  let B : ℝ≥0 := Real.toNNReal (C₀ * C_sup)
  have hdom : ∀ z w : ℂ, ‖commutatorTruncOpKernel m α β S z w‖ₑ ≤
      ENNReal.ofReal (C₀ * auxGaussianKernel m α c z w) := fun z w ↦ by
    have hnn := mul_nonneg hC₀.le (auxGaussianKernel_nonneg hm0 hα c z w)
    rw [commutatorTruncOpKernel, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id,
      mul_one, Complex.nnNorm_real, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h : (z, w) ∈ S
    · simp only [Set.indicator_of_mem h, Function.uncurry_apply_pair]
      exact (hker z w).trans_eq (by rw [auxGaussianKernel_def])
    · simp only [Set.indicator_of_notMem h, abs_zero]; exact hnn
  have hrow : ∀ x : ℂ, ∫⁻ y : ℂ, ENNReal.ofReal (C₀ * auxGaussianKernel m α c x y) ∂volume ≤ B :=
    fun x ↦ by
      rw [ofReal_toNNReal_eq, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_auxGaussianKernel hm hα hc x).const_mul C₀)
        (ae_of_all _ fun y ↦ mul_nonneg hC₀.le (auxGaussianKernel_nonneg hm0 hα c x y)),
        integral_const_mul]
      have hsup_x : ∫ y : ℂ, auxGaussianKernel m α c x y ∂volume ≤ C_sup := by
        simpa only [auxGaussianKernel_def] using hsup x
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsup_x hC₀.le)
  refine ⟨B, Real.toNNReal_pos.mpr (mul_pos hC₀ hC_sup),
    fun z ↦ (lintegral_mono fun w ↦ hdom z w).trans (hrow z), fun w ↦ ?_⟩
  refine (lintegral_mono fun z ↦ (hdom z w).trans (ENNReal.ofReal_le_ofReal ?_)).trans (hrow w)
  rw [auxGaussianKernel_symm]

private def commutatorTruncCLM (m α β : ℝ) (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β)
    {S : Set (ℂ × ℂ)} (hS : MeasurableSet S) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  TauCeti.integralOperatorLp (commutatorTruncOpKernel m α β S) 2
    (aestronglyMeasurable_commutatorTruncOpKernel hm hα hβ hS)
    (ae_of_all _ (exists_commutatorTrunc_row_col_bound hm hα hβ S).choose_spec.2.1)
    (ae_of_all _ (exists_commutatorTrunc_row_col_bound hm hα hβ S).choose_spec.2.2)

private lemma norm_commutatorTruncCLM_le {m α β B_val : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) (hB_pos : 0 < B_val)
    {S : Set (ℂ × ℂ)} (hS : MeasurableSet S) {g : ℂ → ℂ → ℝ}
    (hg_nn : ∀ z w, 0 ≤ g z w) (hg_symm : ∀ z w, g z w = g w z)
    (hg_int : ∀ z, Integrable (g z) volume) (hg_sup : ∀ z, ∫ w, g z w ∂volume ≤ B_val)
    (hdom : ∀ z w, |S.indicator (Function.uncurry (commutatorKernel m α β)) (z, w)| ≤ g z w) :
    ‖commutatorTruncCLM m α β hm hα hβ hS‖ ≤ B_val := by
  let B : ℝ≥0 := Real.toNNReal B_val
  have hpt : ∀ z w : ℂ, ‖commutatorTruncOpKernel m α β S z w‖ₑ ≤ ENNReal.ofReal (g z w) :=
    fun z w ↦ by
      rw [commutatorTruncOpKernel, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id,
        mul_one, Complex.nnNorm_real, ← eNorm_eq_nnNorm, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hdom z w)
  have hrow : ∀ x : ℂ, ∫⁻ y : ℂ, ENNReal.ofReal (g x y) ∂volume ≤ B := fun x ↦ by
    rw [ofReal_toNNReal_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int x) (ae_of_all _ (hg_nn x))]
    exact ENNReal.ofReal_le_ofReal (hg_sup x)
  have hA : ∀ᵐ z ∂volume, ∫⁻ w : ℂ, ‖commutatorTruncOpKernel m α β S z w‖ₑ ∂volume ≤ B :=
    ae_of_all _ fun z ↦ (lintegral_mono fun w ↦ hpt z w).trans (hrow z)
  have hB : ∀ᵐ w ∂volume, ∫⁻ z : ℂ, ‖commutatorTruncOpKernel m α β S z w‖ₑ ∂volume ≤ B :=
    ae_of_all _ fun w ↦
      (lintegral_mono fun z ↦ (hpt z w).trans (ENNReal.ofReal_le_ofReal
        (by rw [hg_symm]))).trans (hrow w)
  have hop := TauCeti.norm_integralOperatorLp_le_max (p := (2 : ℝ≥0∞))
    (hK := aestronglyMeasurable_commutatorTruncOpKernel hm hα hβ hS) (hA := hA) (hB := hB)
  rw [commutatorTruncCLM, integralOperatorLp_congr_bounds (hA₂ := hA) (hB₂ := hB)]
  exact hop.trans (by rw [max_self, Real.coe_toNNReal B_val hB_pos.le])

public section

/-- **Lemma 5.2 (`\label{lem:far}`)**: far-off-diagonal integral operator
`\mathcal{C}^M_{\alpha,\beta}` on `L^2(\mathbb{C}, dA)` with kernel
`C^M_{\alpha,\beta}(z, w) = \mathbf{1}_{\{d_\alpha(z, w) > M\}} C_{\alpha,\beta}(z, w)`. -/
def commutatorFarCLM (m α β M : ℝ) (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  commutatorTruncCLM m α β hm hα hβ (measurableSet_bergmanDist_gt hm hα M)

/-- **Lemma 5.2 (`\label{lem:far}`, lines 844–905)**: the far-off-diagonal commutator operator
`\mathcal{C}^M_{\alpha,\beta}` satisfies `\|\mathcal{C}^M_{\alpha,\beta}\| \to 0` as
`M \to \infty`. -/
theorem tendsto_norm_commutatorFarCLM {m α β : ℝ} (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun M : ℝ ↦ ‖commutatorFarCLM m α β M hm hα hβ‖) atTop (𝓝 0) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, c, hc, hker⟩ := abs_commutatorKernel_le hm hα hβ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, _, htail⟩ := exists_integral_gaussian_bergman_tail_le hm hα hc
    (ε / (2 * C₀)) (by positivity)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hS_meas : ∀ z : ℂ, MeasurableSet {w : ℂ | M < bergmanDist m α z w} := fun z ↦
    (isOpen_lt continuous_const
      (Continuous.comp (bergmanDist_continuous hm hα)
        (continuous_const.prodMk continuous_id))).measurableSet
  let g : ℂ → ℂ → ℝ := fun z w ↦
    C₀ * Set.indicator {w' | M < bergmanDist m α z w'} (auxGaussianKernel m α c z) w
  have hbound := norm_commutatorTruncCLM_le hm hα hβ (half_pos hε)
    (measurableSet_bergmanDist_gt hm hα M) (g := g)
    (fun z w ↦ by
      dsimp only [g]; by_cases hw : M < bergmanDist m α z w
      · simp only [Set.indicator_of_mem (show w ∈ {w' | M < bergmanDist m α z w'} from hw)]
        exact mul_nonneg hC₀.le (auxGaussianKernel_nonneg hm0 hα c z w)
      · simp [hw])
    (fun z w ↦ by
      dsimp only [g]
      by_cases h : M < bergmanDist m α z w
      · have h' : M < bergmanDist m α w z := by rwa [bergmanDist_symm]
        simp only [Set.indicator_of_mem (show w ∈ {w' | M < bergmanDist m α z w'} from h),
          Set.indicator_of_mem (show z ∈ {w' | M < bergmanDist m α w w'} from h'),
          auxGaussianKernel_symm]
      · have h' : ¬ M < bergmanDist m α w z := by rwa [bergmanDist_symm]
        simp [h, h'])
    (fun z ↦ ((integrable_auxGaussianKernel hm hα hc z).indicator (hS_meas z)).const_mul C₀)
    (fun z ↦ by
      dsimp only [g]; rw [integral_const_mul]
      have htail_z := htail M hM z
      simp_rw [← auxGaussianKernel_def] at htail_z
      calc C₀ * ∫ w : ℂ, Set.indicator {w' | M < bergmanDist m α z w'}
              (auxGaussianKernel m α c z) w ∂volume
          ≤ C₀ * (ε / (2 * C₀)) := mul_le_mul_of_nonneg_left htail_z hC₀.le
        _ = ε / 2 := by field_simp [hC₀.ne'])
    (fun z w ↦ by
      dsimp only [g]
      by_cases h : M < bergmanDist m α z w
      · simp only [Set.indicator_of_mem
            (show (z, w) ∈ {p : ℂ × ℂ | M < bergmanDist m α p.1 p.2} from h),
          Set.indicator_of_mem (show w ∈ {w' | M < bergmanDist m α z w'} from h),
          Function.uncurry_apply_pair]
        exact (hker z w).trans_eq (by rw [auxGaussianKernel_def])
      · simp [h])
  exact hbound.trans_lt (half_lt_self hε)

end

/-! ### 2. Near-Outer Operator Norm Decay (`\eqref{tl}`, lines 953–967) -/

private lemma measurableSet_nearOuter {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (M R : ℝ) :
    MeasurableSet {p : ℂ × ℂ | bergmanDist m α p.1 p.2 ≤ M ∧ R ≤ ‖p.1‖} :=
  (isClosed_le (bergmanDist_continuous hm hα) continuous_const).measurableSet.inter
    (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).measurableSet

public section

/-- **Equation `\eqref{tl}` (lines 953–967)**: near-diagonal outer integral operator
`\mathcal{C}^{R, M}_{\alpha,\beta}` on `L^2(\mathbb{C}, dA)` with kernel
`C^{R, M}_{\alpha,\beta}(z, w) =`
`\mathbf{1}_{\{d_\alpha(z, w) \le M,\, |z| \ge R\}} C_{\alpha,\beta}(z, w)`. -/
def commutatorNearOuterCLM (m α β M R : ℝ) (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  commutatorTruncCLM m α β hm hα hβ (measurableSet_nearOuter hm hα M R)

/-- **Equation `\eqref{tl}` (lines 953–967)**: for fixed `M > 0`,
`\|\mathcal{C}^{R, M}_{\alpha,\beta}\| \to 0` as `R \to \infty`. -/
theorem tendsto_norm_commutatorNearOuterCLM {m α β M : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) (hM : 0 < M) :
    Tendsto (fun R : ℝ ↦ ‖commutatorNearOuterCLM m α β M R hm hα hβ‖) atTop (𝓝 0) := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C_sup, hC_sup, hsup⟩ := sup_integral_gaussian_bergman_lt_top hm hα zero_lt_one
  obtain ⟨K₁, hK₁, hscale⟩ := inv_intrinsicScale_le_mul_exp hm hα zero_lt_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_conv : ℝ := K₁ * Real.exp (2 * M ^ 2)
  have hC_conv : 0 < C_conv := by dsimp only [C_conv]; positivity
  let δ : ℝ := ε / (2 * C_sup * C_conv)
  obtain ⟨R₀, _, hnear⟩ := tendsto_commutatorKernel_near_diag hm hα hβ (M + 1) (by linarith)
    δ (by positivity)
  refine ⟨R₀, fun R hR ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  let g : ℂ → ℂ → ℝ := fun z w ↦ (ε / (2 * C_sup)) * auxGaussianKernel m α 1 z w
  have hbound := norm_commutatorTruncCLM_le hm hα hβ (half_pos hε)
    (measurableSet_nearOuter hm hα M R) (g := g)
    (fun z w ↦ mul_nonneg (by positivity) (auxGaussianKernel_nonneg hm0 hα 1 z w))
    (fun z w ↦ by dsimp only [g]; rw [auxGaussianKernel_symm])
    (fun z ↦ (integrable_auxGaussianKernel hm hα zero_lt_one z).const_mul _)
    (fun z ↦ by
      dsimp only [g]; rw [integral_const_mul]
      have hsup_z : ∫ w : ℂ, auxGaussianKernel m α 1 z w ∂volume ≤ C_sup := by
        simpa only [auxGaussianKernel_def] using hsup z
      calc (ε / (2 * C_sup)) * ∫ w : ℂ, auxGaussianKernel m α 1 z w ∂volume
          ≤ (ε / (2 * C_sup)) * C_sup := mul_le_mul_of_nonneg_left hsup_z (by positivity)
        _ = ε / 2 := by field_simp [hC_sup.ne'])
    (fun z w ↦ by
      dsimp only [g]
      by_cases h : bergmanDist m α z w ≤ M ∧ R ≤ ‖z‖
      · simp only [Set.indicator_of_mem
            (show (z, w) ∈ {p : ℂ × ℂ | bergmanDist m α p.1 p.2 ≤ M ∧ R ≤ ‖p.1‖} from h),
          Function.uncurry_apply_pair]
        have hker_le := hnear z w (le_trans hR h.2)
          (by rw [mem_bergmanBall_iff]; linarith [h.1])
        have hsc_zw := hscale w z; rw [bergmanDist_symm] at hsc_zw
        have hd_sq : bergmanDist m α z w ^ 2 ≤ M ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (bergmanDist_nonneg hm0 hα z w), abs_of_nonneg hM.le]; exact h.1)
        have hexp1 : Real.exp (1 * bergmanDist m α z w ^ 2) ≤ Real.exp (M ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp2 : Real.exp (-M ^ 2) ≤ Real.exp (-1 * bergmanDist m α z w ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp_prod : Real.exp (M ^ 2) * Real.exp (M ^ 2) = Real.exp (2 * M ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hinv_z_nn := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
        have hinv_w_nn := inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
        have hinv_sq : ((intrinsicScale m α z) ^ 2)⁻¹ ≤ C_conv * auxGaussianKernel m α 1 z w := by
          rw [← inv_pow, sq]
          calc (intrinsicScale m α z)⁻¹ * (intrinsicScale m α z)⁻¹
              ≤ (intrinsicScale m α z)⁻¹ *
                  (K₁ * Real.exp (1 * bergmanDist m α z w ^ 2) * (intrinsicScale m α w)⁻¹) :=
                mul_le_mul_of_nonneg_left hsc_zw hinv_z_nn
            _ ≤ (intrinsicScale m α z)⁻¹ *
                  (K₁ * Real.exp (M ^ 2) * (intrinsicScale m α w)⁻¹) := by gcongr
            _ = (K₁ * Real.exp (M ^ 2)) *
                  (1 * ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by ring
            _ ≤ (K₁ * Real.exp (M ^ 2)) *
                  ((Real.exp (M ^ 2) * Real.exp (-M ^ 2)) *
                    ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ ≤ (K₁ * Real.exp (M ^ 2)) *
                  ((Real.exp (M ^ 2) * Real.exp (-1 * bergmanDist m α z w ^ 2)) *
                    ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by gcongr
            _ = C_conv * auxGaussianKernel m α 1 z w := by
                dsimp only [C_conv]
                rw [auxGaussianKernel_def, div_eq_mul_inv, mul_inv, ← hexp_prod]; ring
        calc |commutatorKernel m α β z w|
            ≤ δ * (C_conv * auxGaussianKernel m α 1 z w) :=
              (hker_le.trans_eq (div_eq_mul_inv _ _)).trans
                (mul_le_mul_of_nonneg_left hinv_sq (by positivity))
          _ = (ε / (2 * C_sup)) * auxGaussianKernel m α 1 z w := by
              dsimp only [δ]; field_simp [hC_sup.ne', hC_conv.ne']
      · simp only [Set.indicator_of_notMem
            (show (z, w) ∉ {p : ℂ × ℂ | bergmanDist m α p.1 p.2 ≤ M ∧ R ≤ ‖p.1‖} from h),
          abs_zero]
        exact mul_nonneg (by positivity) (auxGaussianKernel_nonneg hm0 hα 1 z w))
  exact hbound.trans_lt (half_lt_self hε)

end

/-! ### 3. Hilbert–Schmidt Compactness of the Inner Truncated Operator (`\label{lem:int}`,
Lemma 5.4) -/

private lemma measurableSet_inner {m α : ℝ} (hm : 2 < m) (hα : 0 < α) (M R : ℝ) :
    MeasurableSet {p : ℂ × ℂ | bergmanDist m α p.1 p.2 ≤ M ∧ ‖p.1‖ < R} :=
  (isClosed_le (bergmanDist_continuous hm hα) continuous_const).measurableSet.inter
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).measurableSet

public section

/-- **Lemma 5.4 (`\label{lem:int}`)**: inner truncated integral operator
`\mathcal{C}^{\mathrm{int}, R, M}_{\alpha,\beta}` on `L^2(\mathbb{C}, dA)` with kernel
`C^{\mathrm{int}, R, M}_{\alpha,\beta}(z, w) =`
`\mathbf{1}_{\{d_\alpha(z, w) \le M,\, |z| < R\}} C_{\alpha,\beta}(z, w)`. -/
def commutatorInnerCLM (m α β M R : ℝ) (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) :=
  commutatorTruncCLM m α β hm hα hβ (measurableSet_inner hm hα M R)

end

private lemma exists_hilbertSchmidtIntegralCLM_commutatorInnerCLM {m α β M R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    ∃ K : MeasureTheory.Lp ℂ 2 ((volume : Measure ℂ).prod (volume : Measure ℂ)),
      commutatorInnerCLM m α β M R hm hα hβ = MeasureTheory.hilbertSchmidtIntegralCLM K := by
  have hm0 : 0 < m := by linarith
  obtain ⟨C₀, hC₀, c, _, hker⟩ := abs_commutatorKernel_le hm hα hβ
  obtain ⟨Rw, _, hball⟩ := norm_bergmanBall_bounded (R := M + 1) hm hα R
  let S : Set (ℂ × ℂ) := {p : ℂ × ℂ | bergmanDist m α p.1 p.2 ≤ M ∧ ‖p.1‖ < R}
  let k : ℂ × ℂ → ℂ := S.indicator fun p : ℂ × ℂ ↦
    ((Function.uncurry (commutatorKernel m α β) p : ℝ) : ℂ)
  let B_prod : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) Rw
  have hB_meas : MeasurableSet B_prod := measurableSet_closedBall.prod measurableSet_closedBall
  have hB_fin : (volume.prod volume) B_prod ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (Metric.isBounded_closedBall.measure_lt_top).ne
      (Metric.isBounded_closedBall.measure_lt_top).ne
  let A : ℝ := (m * Real.sqrt α) / 2; have hA : 0 < A := by positivity
  let K_unif : ℂ :=
    ((C₀ * (A * (max 1 R) ^ (m / 2 - 1)) * (A * (max 1 Rw) ^ (m / 2 - 1)) : ℝ) : ℂ)
  have hk_meas : AEStronglyMeasurable k (volume.prod volume) :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable
      (stronglyMeasurable_commutatorKernel hm hα hβ)).aestronglyMeasurable.indicator
      (measurableSet_inner hm hα M R)
  have hk_memLp : MemLp k 2 (volume.prod volume) := by
    refine (memLp_indicator_const 2 hB_meas.nullMeasurableSet K_unif (Or.inr hB_fin)).norm.mono'
      hk_meas (ae_of_all _ fun ⟨z, w⟩ ↦ ?_)
    by_cases h : (z, w) ∈ S
    · have hw_le : ‖w‖ ≤ Rw := hball z w h.2.le (by linarith [h.1])
      have hmem : (z, w) ∈ B_prod := by
        simp only [B_prod, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
        exact ⟨h.2.le, hw_le⟩
      rw [Set.indicator_of_mem hmem]
      simp only [k, Set.indicator_of_mem h, Function.uncurry_apply_pair, Complex.norm_real,
        Real.norm_eq_abs, K_unif, Complex.norm_of_nonneg (by positivity :
          0 ≤ C₀ * (A * (max 1 R) ^ (m / 2 - 1)) * (A * (max 1 Rw) ^ (m / 2 - 1)))]
      have hexp1 : Real.exp (-c * bergmanDist m α z w ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (bergmanDist m α z w)])
      have hinv_z : (intrinsicScale m α z)⁻¹ ≤ A * (max 1 R) ^ (m / 2 - 1) := by
        rw [inv_intrinsicScale_eq_comp]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity)
            (max_le (le_max_left 1 R) (h.2.le.trans (le_max_right 1 R))) (by linarith)) hA.le
      have hinv_w : (intrinsicScale m α w)⁻¹ ≤ A * (max 1 Rw) ^ (m / 2 - 1) := by
        rw [inv_intrinsicScale_eq_comp]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity)
            (max_le (le_max_left 1 Rw) (hw_le.trans (le_max_right 1 Rw))) (by linarith)) hA.le
      have hpos_z := inv_nonneg.mpr (intrinsicScale_pos hm0 hα z).le
      have hpos_w := inv_nonneg.mpr (intrinsicScale_pos hm0 hα w).le
      calc |commutatorKernel m α β z w|
          ≤ C₀ * (Real.exp (-c * bergmanDist m α z w ^ 2) *
              ((intrinsicScale m α z)⁻¹ * (intrinsicScale m α w)⁻¹)) := by
            refine (hker z w).trans_eq ?_; rw [div_eq_mul_inv, mul_inv]
        _ ≤ C₀ * (1 * ((A * (max 1 R) ^ (m / 2 - 1)) * (A * (max 1 Rw) ^ (m / 2 - 1)))) := by
            gcongr
        _ = C₀ * (A * (max 1 R) ^ (m / 2 - 1)) * (A * (max 1 Rw) ^ (m / 2 - 1)) := by ring
    · simp only [k, Set.indicator_of_notMem h, norm_zero, norm_nonneg]
  refine ⟨hk_memLp.toLp k, MeasureTheory.eq_hilbertSchmidtIntegralCLM_of_ae_eq_integral hk_memLp
    fun u ↦ ?_⟩
  dsimp only [commutatorInnerCLM, commutatorTruncCLM]
  filter_upwards [TauCeti.coeFn_integralOperatorLp
    (K := commutatorTruncOpKernel m α β S) u] with z hz
  rw [hz]; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases h : (z, w) ∈ S <;> simp [commutatorTruncOpKernel, k, h]

public section

/-- **Lemma 5.4 (`\label{lem:int}`, lines 969–979)**: the inner truncated operator
`\mathcal{C}^{\mathrm{int}, R, M}_{\alpha,\beta}` is a Hilbert–Schmidt operator on
`L^2(\mathbb{C}, dA)`. -/
theorem isHilbertSchmidt_commutatorInnerCLM {m α β M R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    (commutatorInnerCLM m α β M R hm hα hβ).IsHilbertSchmidt := by
  obtain ⟨K, hK⟩ := exists_hilbertSchmidtIntegralCLM_commutatorInnerCLM (M := M) (R := R) hm hα hβ
  rw [hK, ContinuousLinearMap.isHilbertSchmidt_iff]
  exact MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top _ K

/-- Corollary of **Lemma 5.4 (`\label{lem:int}`, lines 969–979)**: the inner truncated operator
`\mathcal{C}^{\mathrm{int}, R, M}_{\alpha,\beta}` is compact on `L^2(\mathbb{C}, dA)`. -/
theorem isCompactOperator_commutatorInnerCLM {m α β M R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    IsCompactOperator (commutatorInnerCLM m α β M R hm hα hβ) := by
  obtain ⟨K, hK⟩ := exists_hilbertSchmidtIntegralCLM_commutatorInnerCLM (M := M) (R := R) hm hα hβ
  rw [hK]
  exact MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM K

end

/-! ### 4. Compactness of the Commutator (`\label{thm:compactness}` & `\label{thm:main}`) -/

private lemma berezinCommutator_eq_far_add_nearOuter_add_inner {m α β M R : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    berezinCommutator m α β hm.le hα hβ =
      commutatorFarCLM m α β M hm hα hβ +
        commutatorNearOuterCLM m α β M R hm hα hβ +
        commutatorInnerCLM m α β M R hm hα hβ := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  let S_far : Set (ℂ × ℂ) := {p : ℂ × ℂ | M < bergmanDist m α p.1 p.2}
  let S_no : Set (ℂ × ℂ) := {p : ℂ × ℂ | bergmanDist m α p.1 p.2 ≤ M ∧ R ≤ ‖p.1‖}
  let S_in : Set (ℂ × ℂ) := {p : ℂ × ℂ | bergmanDist m α p.1 p.2 ≤ M ∧ ‖p.1‖ < R}
  have h_coe : ∀ (S : Set (ℂ × ℂ)) (hS : MeasurableSet S),
      commutatorTruncCLM m α β hm hα hβ hS f =ᵐ[volume]
        fun z ↦ ∫ w : ℂ, commutatorTruncOpKernel m α β S z w (f w) ∂volume :=
    fun S _ ↦ TauCeti.coeFn_integralOperatorLp (K := commutatorTruncOpKernel m α β S) f
  have h_int : ∀ (S : Set (ℂ × ℂ)) (hS : MeasurableSet S),
      ∀ᵐ z ∂volume, Integrable (fun w : ℂ ↦ commutatorTruncOpKernel m α β S z w (f w)) volume :=
    fun S hS ↦ TauCeti.ae_integrable_apply_of_memLp (μ := volume) (ν := volume)
      (aestronglyMeasurable_commutatorTruncOpKernel hm hα hβ hS) (Lp.memLp f)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (ae_of_all _ (exists_commutatorTrunc_row_col_bound hm hα hβ S).choose_spec.2.1)
      (ae_of_all _ (exists_commutatorTrunc_row_col_bound hm hα hβ S).choose_spec.2.2)
  dsimp only [commutatorFarCLM, commutatorNearOuterCLM, commutatorInnerCLM]
  filter_upwards [coeFn_berezinCommutator hm hα hβ f,
    h_coe S_far (measurableSet_bergmanDist_gt hm hα M),
    h_coe S_no (measurableSet_nearOuter hm hα M R),
    h_coe S_in (measurableSet_inner hm hα M R),
    h_int S_far (measurableSet_bergmanDist_gt hm hα M),
    h_int S_no (measurableSet_nearOuter hm hα M R),
    h_int S_in (measurableSet_inner hm hα M R),
    Lp.coeFn_add (commutatorTruncCLM m α β hm hα hβ (measurableSet_bergmanDist_gt hm hα M) f +
      commutatorTruncCLM m α β hm hα hβ (measurableSet_nearOuter hm hα M R) f)
      (commutatorTruncCLM m α β hm hα hβ (measurableSet_inner hm hα M R) f),
    Lp.coeFn_add (commutatorTruncCLM m α β hm hα hβ (measurableSet_bergmanDist_gt hm hα M) f)
      (commutatorTruncCLM m α β hm hα hβ (measurableSet_nearOuter hm hα M R) f)] with
    z hz1 hz2 hz3 hz4 hzi2 hzi3 hzi4 hza1 hza2
  rw [add_apply, add_apply, hz1, hza1, Pi.add_apply, hza2, Pi.add_apply, hz2, hz3, hz4]
  have hsum12 : (∫ w : ℂ, commutatorTruncOpKernel m α β S_far z w (f w) ∂volume) +
      (∫ w : ℂ, commutatorTruncOpKernel m α β S_no z w (f w) ∂volume) =
      ∫ w : ℂ, (commutatorTruncOpKernel m α β S_far z w (f w) +
        commutatorTruncOpKernel m α β S_no z w (f w)) ∂volume := (integral_add hzi2 hzi3).symm
  have hsum123 : (∫ w : ℂ, (commutatorTruncOpKernel m α β S_far z w (f w) +
        commutatorTruncOpKernel m α β S_no z w (f w)) ∂volume) +
      (∫ w : ℂ, commutatorTruncOpKernel m α β S_in z w (f w) ∂volume) =
      ∫ w : ℂ, (commutatorTruncOpKernel m α β S_far z w (f w) +
        commutatorTruncOpKernel m α β S_no z w (f w) +
        commutatorTruncOpKernel m α β S_in z w (f w)) ∂volume :=
    (integral_add (hzi2.add hzi3) hzi4).symm
  rw [hsum12, hsum123]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [commutatorTruncOpKernel, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, S_far, S_no, S_in]
  by_cases hfar : M < bergmanDist m α z w
  · have hle : ¬ bergmanDist m α z w ≤ M := not_le.mpr hfar; simp [hfar, hle]
  · have hle : bergmanDist m α z w ≤ M := not_lt.mp hfar
    by_cases hR : R ≤ ‖z‖
    · have hlt : ¬ ‖z‖ < R := not_lt.mpr hR; simp [hfar, hle, hR, hlt]
    · have hlt : ‖z‖ < R := not_le.mp hR; simp [hfar, hle, hR, hlt]

public section

/-- **Theorem 5.1 (`\label{thm:compactness}`, lines 790–797)**: for every `m > 2` and
`α, β > 0`, the commutator `[ℬ_α, ℬ_β]` is a compact operator on `L²(ℂ, dA)`. -/
theorem isCompactOperator_berezinCommutator_of_two_lt {m α β : ℝ}
    (hm : 2 < m) (hα : 0 < α) (hβ : 0 < β) :
    IsCompactOperator (berezinCommutator m α β hm.le hα hβ) := by
  let T := berezinCommutator m α β hm.le hα hβ
  suffices hmem : T ∈ closure ({S | IsCompactOperator S} :
      Set (MeasureTheory.Lp ℂ 2 (volume : Measure ℂ) →L[ℂ]
        MeasureTheory.Lp ℂ 2 (volume : Measure ℂ))) by
    rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_norm_commutatorFarCLM hm hα hβ).eventually (gt_mem_nhds (half_pos hε)))
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hfar_lt : ‖commutatorFarCLM m α β M hm hα hβ‖ < ε / 2 := hM₀ M (le_max_left M₀ 1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_norm_commutatorNearOuterCLM hm hα hβ hM).eventually (gt_mem_nhds (half_pos hε)))
  let R : ℝ := max R₀ 1
  have hnear_lt : ‖commutatorNearOuterCLM m α β M R hm hα hβ‖ < ε / 2 :=
    hR₀ R (le_max_left R₀ 1)
  refine ⟨commutatorInnerCLM m α β M R hm hα hβ,
    isCompactOperator_commutatorInnerCLM hm hα hβ, ?_⟩
  rw [dist_eq_norm]
  have hdiff : T - commutatorInnerCLM m α β M R hm hα hβ =
      commutatorFarCLM m α β M hm hα hβ + commutatorNearOuterCLM m α β M R hm hα hβ := by
    dsimp only [T]
    rw [berezinCommutator_eq_far_add_nearOuter_add_inner (M := M) (R := R) hm hα hβ]; abel
  rw [hdiff]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- At `m = 2`, the Berezin transforms `ℬ_α` and `ℬ_β` are Gaussian convolutions and therefore
commute: `[ℬ_α, ℬ_β] = 0` (Section 1, lines 257–263 of `arXiv:2610.33937`). -/
theorem berezinCommutator_two_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    berezinCommutator 2 α β le_rfl hα hβ = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_sub
      ((berezinTransformCLM 2 α le_rfl hα) (berezinTransformCLM 2 β le_rfl hβ f))
      ((berezinTransformCLM 2 β le_rfl hβ) (berezinTransformCLM 2 α le_rfl hα f)),
    berezinTransform_comp_coeFn le_rfl hα hβ f,
    berezinTransform_comp_coeFn le_rfl hβ hα f,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)] with z hsub hαβ hβα hzero
  rw [berezinCommutator_def, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hsub, Pi.sub_apply, hαβ, hβα, zero_apply,
    hzero, Pi.zero_apply, sub_eq_zero]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have heq : ∀ (γ₁ γ₂ : ℝ),
      (↑(∫ u : ℂ, berezinKernel 2 γ₁ z u * berezinKernel 2 γ₂ u w ∂volume) : ℂ) =
        ∫ u : ℂ, (↑(berezinKernel 2 γ₁ z u * berezinKernel 2 γ₂ u w) : ℂ) ∂volume :=
    fun _ _ ↦ integral_ofReal.symm
  have hint_eq : (∫ u : ℂ, berezinKernel 2 α z u * berezinKernel 2 β u w ∂volume) =
      ∫ u : ℂ, berezinKernel 2 β z u * berezinKernel 2 α u w ∂volume := by
    rw [← (volume.measurePreserving_sub_left (z + w)).integral_comp
      (MeasurableEquiv.subLeft (z + w)).measurableEmbedding
      (fun u : ℂ ↦ berezinKernel 2 α z u * berezinKernel 2 β u w)]
    congr 1 with u
    have h1 : z - (z + w - u) = u - w := by ring
    have h2 : (z + w - u) - w = z - u := by ring
    simp only [berezinKernel_two hα, berezinKernel_two hβ, h1, h2]; ring
  simp_rw [← Complex.ofReal_mul]
  rw [← heq α β, ← heq β α, hint_eq]

/-- **Theorem 1.1 (`\label{thm:main}`, lines 238–244)**: for every `m ≥ 2` and `α, β > 0`, the
Berezin commutator `[ℬ_α, ℬ_β]` is a compact operator on `L²(ℂ, dA)`. -/
theorem isCompactOperator_berezinCommutator {m α β : ℝ}
    (hm : 2 ≤ m) (hα : 0 < α) (hβ : 0 < β) :
    IsCompactOperator (berezinCommutator m α β hm hα hβ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [berezinCommutator_two_eq_zero hα hβ]; exact isCompactOperator_zero
  · exact isCompactOperator_berezinCommutator_of_two_lt hm2 hα hβ

end

end

end Papers.arxiv_2610_33937
