module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_15974.KernelDensityBias
public import Papers.arxiv_2610_15974.MoMProcess
public import Papers.arxiv_2610_15974.SingleBlockBounds

/-!
# Robust Multi-Dimensional Kernel Density Estimation via Median-of-Means

This module formalizes multi-dimensional Median-of-Means kernel density estimation (MoM-KDE) on
$\mathbb{R}^d$ (`Fin d → ℝ` equipped with the $\ell^\infty$ norm and Lebesgue `volume`) for
identically distributed $\alpha$-mixing sequences under adversarial block contamination in
`arXiv:2610.15974v1`:

1. **Block KDE, MoM-KDE, mass-normalized MoM-KDE, Hölder regularity, and smoothing bias**:
   `Papers.«arxiv-2610.15974».kdeBlock`, `Papers.«arxiv-2610.15974».momKDE`,
   `Papers.«arxiv-2610.15974».normalizedMomKDE`,
   kernel regularity `Papers.«arxiv-2610.15974».IsHolderDensityKernel`, Hölder density regularity
   `Papers.«arxiv-2610.15974».IsHolderDensity`, concrete $d$-dimensional product-tent instantiation
   `Papers.«arxiv-2610.15974».tentDensityKernel`, smoothed density
   `Papers.«arxiv-2610.15974».kdeSmoothedDensity`,
   and the $O(h^\beta)$ bias bound `Papers.«arxiv-2610.15974».abs_integral_kdeBlock_sub_le`.
2. **Non-asymptotic uniform $L^\infty$ concentration under adversarial contamination**:
   single-block covering bound `Papers.«arxiv-2610.15974».kdeSingleBlockBound` and Rio concentration
   bounds
   for $\sup_{x \in D} |\hat{f}_{\mathrm{MoM}}(x) - f(x)|$ in both extended-real supremum form
   `Papers.«arxiv-2610.15974».measureReal_momKDE_sub_gt_le_rio` and real `sSup` form
   `Papers.«arxiv-2610.15974».measureReal_sSup_momKDE_sub_gt_le_rio`.
3. **Sub-exponential $O(\kappa^{\sqrt{K B}})$ rate under geometric $\alpha$-mixing**:
   block-size threshold `Papers.«arxiv-2610.15974».kdeGeomBlockThreshold`, single-block quarter
   bound,
   contamination margin lower bound, and sub-exponential outer-probability decay on $[-R, R]^d$.

## Main declarations

- `Papers.«arxiv-2610.15974».kdeBlock`, `Papers.«arxiv-2610.15974».momKDE`,
  `Papers.«arxiv-2610.15974».normalizedMomKDE`,
  `Papers.«arxiv-2610.15974».continuous_momKDE`,
  `Papers.«arxiv-2610.15974».integral_normalizedMomKDE_eq_one`.
- `Papers.«arxiv-2610.15974».IsHolderDensityKernel`, `Papers.«arxiv-2610.15974».IsHolderDensity`,
- `Papers.«arxiv-2610.15974».tentDensityKernel`,
  `Papers.«arxiv-2610.15974».isHolderDensityKernel_tentDensityKernel`,
  `Papers.«arxiv-2610.15974».isHolderDensity_tentDensityKernel`,
  `Papers.«arxiv-2610.15974».kdeSmoothedDensity`,
  `Papers.«arxiv-2610.15974».abs_integral_kdeBlock_sub_le`.
- `Papers.«arxiv-2610.15974».kdeSingleBlockBound`,
  `Papers.«arxiv-2610.15974».measureReal_momKDE_sub_gt_le_rio`,
  `Papers.«arxiv-2610.15974».measureReal_sSup_momKDE_sub_gt_le_rio`.
- `Papers.«arxiv-2610.15974».kdeGeomBlockThreshold`,
  `Papers.«arxiv-2610.15974».one_le_and_kdeSingleBlockBound_le_quarter_of_geom`,
  `Papers.«arxiv-2610.15974».one_eighth_le_kde_margin_of_geom`,
  `Papers.«arxiv-2610.15974».measureReal_sSup_momKDE_sub_gt_isBigO_geom`,
  `Papers.«arxiv-2610.15974».measureReal_sSup_momKDE_succ_sub_gt_isBigO_geom`.

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 4:
- `\label{sec:KDE}` and `\label{eq:KDEbias}`: `kdeBlock`, `kdeBlock_def`, `kdeBlock_apply`,
  `kdeBlock_nonneg`, `continuous_kdeBlock`, `measurable_kdeBlock_space`,
  `measurable_kdeBlock_sample`, `integrable_kdeBlock`, `integral_kdeBlock`, `momKDE`,
  `momKDE_def`, `momKDE_apply`, `momKDE_nonneg`, `continuous_momKDE`, `measurable_momKDE_sample`,
  `normalizedMomKDE`, `normalizedMomKDE_def`, `normalizedMomKDE_apply`, `normalizedMomKDE_nonneg`,
  `integrable_normalizedMomKDE`, `integral_normalizedMomKDE_eq_one`, `IsHolderDensityKernel`,
  `isHolderDensityKernel_def`, `isHolderDensityKernel_iff`, `IsHolderDensityKernel.sup_pos`,
  `IsHolderDensityKernel.lip_pos`, `IsHolderDensityKernel.continuous`, `IsHolderDensity`,
  `isHolderDensity_def`, `isHolderDensity_iff`, `IsHolderDensity.continuous`,
  `IsHolderDensity.lip_pos_of_integral_eq_one`, `tentDensityKernel`, `tentDensityKernel_def`,
  `tentDensityKernel_apply`, `isHolderDensityKernel_tentDensityKernel`,
  `isHolderDensity_tentDensityKernel`, `integral_eq_one_of_map_eq_withDensity`,
  `kdeSmoothedDensity`, `kdeSmoothedDensity_def`, `kdeSmoothedDensity_apply`,
  `kdeSmoothedDensity_eq_integral_mul`, `integral_kdeBlock_eq_kdeSmoothedDensity`,
  `abs_integral_kdeBlock_sub_le`.
- `\label{thm:KDE}`: `kdeSingleBlockBound`, `kdeSingleBlockBound_def`, `kdeSingleBlockBound_apply`,
  `measureReal_kde_blockSupDiscrepancy_ge_le`, `bddAbove_abs_momKDE_sub_image`,
  `measureReal_momKDE_sub_gt_le_rio`, `measureReal_sSup_momKDE_sub_gt_le_rio`.
- `\label{cor:KDE}`: `kdeGeomBlockThreshold`, `kdeGeomBlockThreshold_def`,
  `kdeGeomBlockThreshold_apply`, `one_le_and_kdeSingleBlockBound_le_quarter_of_geom`,
  `one_eighth_le_kde_margin_of_geom`, `measureReal_sSup_momKDE_sub_gt_isBigO_geom`,
  `measureReal_sSup_momKDE_succ_sub_gt_isBigO_geom`.

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section UniformMoMKDE

/-- Single-block uniform deviation probability bound for `kdeBlock` over `D ⊆ ℝ^d` at level `δ > 0`
and bandwidth `h > 0`:
`kdeSingleBlockBound D K_sup L_Ker X μ B h δ =`
`N(D, δ h^{d+1} / (8 L_Ker)) * 4 K_sup^2 (1 + 8 A_B) / (B h^{2d} δ^2)`. -/
noncomputable def kdeSingleBlockBound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (D : Set (Fin d → ℝ)) (K_sup L_Ker : ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (μ : Measure Ω)
    (B : ℕ) (h δ : ℝ) : ℝ :=
  ((Metric.coveringNumber (δ * h ^ (d + 1) / (8 * L_Ker)).toNNReal D).toNat : ℝ) *
    (4 * K_sup ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * h ^ (2 * d) * δ ^ 2))

/-- Definitional equality for `Papers.«arxiv-2610.15974».kdeSingleBlockBound`. -/
lemma kdeSingleBlockBound_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (D : Set (Fin d → ℝ)) (K_sup L_Ker : ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (μ : Measure Ω) :
    kdeSingleBlockBound D K_sup L_Ker X μ = fun B h δ ↦
      ((Metric.coveringNumber (δ * h ^ (d + 1) / (8 * L_Ker)).toNNReal D).toNat : ℝ) *
        (4 * K_sup ^ 2 * (1 + 8 * partialMixingSum X μ B) /
          ((B : ℝ) * h ^ (2 * d) * δ ^ 2)) := rfl

@[simp, grind =]
lemma kdeSingleBlockBound_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (D : Set (Fin d → ℝ)) (K_sup L_Ker : ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (μ : Measure Ω)
    (B : ℕ) (h δ : ℝ) :
    kdeSingleBlockBound D K_sup L_Ker X μ B h δ =
      ((Metric.coveringNumber (δ * h ^ (d + 1) / (8 * L_Ker)).toNNReal D).toNat : ℝ) *
        (4 * K_sup ^ 2 * (1 + 8 * partialMixingSum X μ B) /
          ((B : ℝ) * h ^ (2 * d) * δ ^ 2)) := rfl

private noncomputable def kdeKernelClassMap {d : ℕ} (h : ℝ) (Ker : (Fin d → ℝ) → ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y))

private lemma kdeKernelClassMap_properties {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) {h : ℝ} (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t)) :
    (∀ f ∈ kdeKernelClassMap h Ker '' D, Measurable f) ∧
      (∀ x, Integrable (fun ω ↦ kdeKernelClassMap h Ker x (X 0 ω)) μ) ∧
      (∀ x y, |kdeKernelClassMap h Ker x y| ≤ (h ^ d)⁻¹ * K_sup) ∧
      (∀ x x' y, |kdeKernelClassMap h Ker x y - kdeKernelClassMap h Ker x' y| ≤
        dist x x' * (L_Ker / h ^ (d + 1))) ∧
      SatisfiesSeparabilityCond (X 0) μ (kdeKernelClassMap h Ker '' D) := by
  have hL_Ker : 0 < L_Ker := hKer.lip_pos
  have hmeas_x : ∀ x, Measurable (kdeKernelClassMap h Ker x) := fun x ↦
    measurable_const.mul <| hKer.measurable.comp
      (by fun_prop : Continuous fun y : Fin d → ℝ ↦ h⁻¹ • (x - y)).measurable
  have hbd : ∀ x y, |kdeKernelClassMap h Ker x y| ≤ (h ^ d)⁻¹ * K_sup := fun x y ↦ by
    dsimp [kdeKernelClassMap]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)) (hKer.nonneg _))]
    exact mul_le_mul_of_nonneg_left (hKer.le_sup _) (inv_nonneg.mpr (pow_nonneg hh.le d))
  have hint_x : ∀ x, Integrable (fun ω ↦ kdeKernelClassMap h Ker x (X 0 ω)) μ := fun x ↦
    Integrable.of_bound ((hmeas_x x).comp (hX_meas 0)).aestronglyMeasurable
      ((h ^ d)⁻¹ * K_sup)
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hbd x _)
  have hlip : ∀ x x' y, |kdeKernelClassMap h Ker x y - kdeKernelClassMap h Ker x' y| ≤
      dist x x' * (L_Ker / h ^ (d + 1)) := fun x x' y ↦ by
    dsimp [kdeKernelClassMap]
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hh.le d)), dist_eq_norm]
    have hdiff : h⁻¹ • (x - y) - h⁻¹ • (x' - y) = h⁻¹ • (x - x') := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    calc
      (h ^ d)⁻¹ * |Ker (h⁻¹ • (x - y)) - Ker (h⁻¹ • (x' - y))|
        ≤ (h ^ d)⁻¹ * (L_Ker * ‖h⁻¹ • (x - y) - h⁻¹ • (x' - y)‖) :=
          mul_le_mul_of_nonneg_left (hKer.abs_sub_le _ _) (inv_nonneg.mpr (pow_nonneg hh.le d))
      _ = (h ^ d)⁻¹ * (L_Ker * (h⁻¹ * ‖x - x'‖)) := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      _ = ‖x - x'‖ * (L_Ker / h ^ (d + 1)) := by rw [pow_succ]; field_simp [hh.ne']
  refine ⟨by rintro _ ⟨x, _, rfl⟩; exact hmeas_x x, hint_x, hbd, hlip, ?_⟩
  exact satisfiesSeparabilityCond_of_lipschitz hD.totallyBounded (fun x _ ↦ hint_x x)
    (fun _ ↦ by positivity) (integrable_const _) (fun x _ x' _ y ↦ hlip x x' y)

/-- Single-block uniform discrepancy bound for the rescaled kernel class over compact `D ⊆ ℝ^d`:
`μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B X μ`
`((fun x y ↦ (h^d)⁻¹ Ker(h⁻¹ • (x - y))) '' D) l ω}` is at most
`kdeSingleBlockBound D K_sup L_Ker X μ B h δ`. -/
theorem measureReal_kde_blockSupDiscrepancy_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ} (hB : 1 ≤ B) {D : Set (Fin d → ℝ)} (hD : IsCompact D)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β : ℝ}
    (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ) (l : ℕ) :
    μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B X μ
        ((fun x y ↦ (h ^ d)⁻¹ * Ker (h⁻¹ • (x - y))) '' D) l ω} ≤
      kdeSingleBlockBound D K_sup L_Ker X μ B h δ := by
  have hK_sup : 0 < K_sup := hKer.sup_pos
  have hL_Ker : 0 < L_Ker := hKer.lip_pos
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  obtain ⟨_, hint_x, hbd, hlip, _⟩ := kdeKernelClassMap_properties μ hD hh hKer hX_meas
  set η : ℝ := δ * h ^ (d + 1) / (8 * L_Ker)
  set L_φ : ℝ := L_Ker / h ^ (d + 1)
  have hη_pos : 0 < η := by positivity
  have hL_φ_nn : 0 ≤ L_φ := by positivity
  have hrem : 4 * L_φ * η < δ := by
    have hcalc : 4 * L_φ * η = δ / 2 := by
      dsimp only [η, L_φ]; field_simp [hh.ne', hL_Ker.ne']; ring
    linarith
  have hcov := measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const hD.totallyBounded hB
    (Y := X) (μ := μ) (φ := kdeKernelClassMap h Ker) (fun x _ ↦ hint_x x) hL_φ_nn
    (fun x _ x' _ y ↦ hlip x x' y) l hδ hη_pos hrem
  set pt_bd : ℝ :=
    4 * K_sup ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * h ^ (2 * d) * δ ^ 2)
  have hpt_nn : 0 ≤ pt_bd := by have := partialMixingSum_nonneg X μ B; positivity
  have hpt : ∀ x : Fin d → ℝ,
      μ.real {ω | δ / 2 ≤ |centeredBlockMean B X μ (kdeKernelClassMap h Ker x) l ω|} ≤ pt_bd :=
    fun x ↦ by
      have hx_meas : Measurable (kdeKernelClassMap h Ker x) :=
        measurable_const.mul <| hKer.measurable.comp
          (by fun_prop : Continuous fun y : Fin d → ℝ ↦ h⁻¹ • (x - y)).measurable
      refine (measureReal_centeredBlockMean_bounded_ge_le hX_meas hX_id hB hx_meas
        (hbd x) l (half_pos hδ)).trans_eq ?_
      dsimp only [pt_bd]; rw [two_mul d, pow_add]; field_simp [hB_pos.ne', hh.ne', hδ.ne']; ring
  have hsSup_le :
      sSup ((fun x ↦ μ.real {ω | δ / 2 ≤
        |centeredBlockMean B X μ (kdeKernelClassMap h Ker x) l ω|}) '' D) ≤ pt_bd := by
    rcases D.eq_empty_or_nonempty with rfl | hD_ne
    · simpa using hpt_nn
    · refine csSup_le (hD_ne.image _) ?_; rintro _ ⟨x, _, rfl⟩; exact hpt x
  change μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B X μ
    (kdeKernelClassMap h Ker '' D) l ω} ≤ kdeSingleBlockBound D K_sup L_Ker X μ B h δ
  rw [kdeSingleBlockBound_apply]
  exact hcov.trans (mul_le_mul_of_nonneg_left hsSup_le (Nat.cast_nonneg _))

/-- On any compact set `D ⊆ ℝ^d`, the pointwise error image
`(fun x ↦ |momKDE K B h Ker X_corr x ω - f x|) '' D` is bounded above whenever `Ker` is continuous
and `f` satisfies `IsHolderDensity f β L`. -/
theorem bddAbove_abs_momKDE_sub_image {Ω : Type*} {d : ℕ} (K : ℕ) [NeZero K] (B : ℕ) (h : ℝ)
    {Ker : (Fin d → ℝ) → ℝ} (hKer : Continuous Ker) (X_corr : ℕ → Ω → (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℝ} {β L : ℝ} (hf : IsHolderDensity f β L)
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (ω : Ω) :
    BddAbove ((fun x ↦ |momKDE K B h Ker X_corr x ω - f x|) '' D) := by
  have hcont : Continuous (fun x ↦ |momKDE K B h Ker X_corr x ω - f x|) :=
    ((continuous_momKDE K B h hKer X_corr ω).sub hf.continuous).abs
  exact (hD.image hcont).bddAbove

/-- Uniform $L^\infty$ outer-probability Rio bound for the MoM-KDE under $\alpha$-mixing and
adversarial block contamination (`ℝ≥0∞` supremum formulation): if `Δ = 1/2 - n_o/K - ε_{δ,B,h} > 0`
and `1 < q ≤ (2/7) K Δ`, then
`μ.real {ω | ENNReal.ofReal (δ + C₂ h^β) < ⨆ x ∈ D, ENNReal.ofReal |momKDE ... - f x|} ≤`
`rioBound K q Δ (natProcessAlphaMixing X μ (q * B))`. -/
theorem measureReal_momKDE_sub_gt_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B) {D : Set (Fin d → ℝ)} (hD : IsCompact D)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β L : ℝ}
    (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {X X_corr : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderDensity f β L)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ)
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ)) :
    μ.real {ω | ENNReal.ofReal (δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β) <
        ⨆ x ∈ D, ENNReal.ofReal |momKDE K B h Ker X_corr x ω - f x|} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ)
        (natProcessAlphaMixing X μ (q * B)) := by
  obtain ⟨hC_meas, _, hbd, _, hS⟩ := kdeKernelClassMap_properties μ hD hh hKer hX_meas
  let C : Set ((Fin d → ℝ) → ℝ) := kdeKernelClassMap h Ker '' D
  let hat_μ : ((Fin d → ℝ) → ℝ) → Ω → ℝ := fun g ω ↦
    lowerSampleMedian (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ g l.1 ω)
  have hmed : ∀ g ∈ C, ∀ ω,
      IsSampleMedian (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ g l.1 ω) (hat_μ g ω) :=
    fun _ _ _ ↦ isSampleMedian_lowerSampleMedian _
  have hblock : ∀ l < K, μ.real {ω | ENNReal.ofReal δ ≤ blockSupDiscrepancy B X μ C l ω} ≤
      kdeSingleBlockBound D K_sup L_Ker X μ B h δ := fun l _ ↦
    measureReal_kde_blockSupDiscrepancy_ge_le hB hD hδ hh hKer hX_meas hX_id l
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hmean_eq : ∀ x : Fin d → ℝ,
      ∫ ω', kdeKernelClassMap h Ker x (X 0 ω') ∂μ = ∫ ω', kdeBlock B h Ker X 0 x ω' ∂μ := fun x ↦ by
    have hx_meas : Measurable (kdeKernelClassMap h Ker x) :=
      measurable_const.mul <| hKer.measurable.comp
        (by fun_prop : Continuous fun y : Fin d → ℝ ↦ h⁻¹ • (x - y)).measurable
    have hx_int : ∀ t, Integrable (fun ω ↦ kdeKernelClassMap h Ker x (X t ω)) μ := fun t ↦
      Integrable.of_bound (hx_meas.comp (hX_meas t)).aestronglyMeasurable ((h ^ d)⁻¹ * K_sup)
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hbd x _)
    have hk0 : ∀ ω', kdeBlock B h Ker X 0 x ω' =
        (B : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 B, kdeKernelClassMap h Ker x (X j ω') := fun ω' ↦ by
      rw [kdeBlock_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp [kdeKernelClassMap]; rw [mul_inv, zero_mul, zero_add]; ring
    simp_rw [hk0]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hx_int j]
    have hterm : ∀ j ∈ Finset.Icc 1 B, ∫ ω', kdeKernelClassMap h Ker x (X j ω') ∂μ =
        ∫ ω', kdeKernelClassMap h Ker x (X 0 ω') ∂μ :=
      fun j _ ↦ ((hX_id j).comp hx_meas).integral_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show B + 1 - 1 = B by omega, inv_mul_cancel_left₀ hB_pos.ne']
  have hhat_eq : ∀ x ω, hat_μ (kdeKernelClassMap h Ker x) ω =
      momKDE K B h Ker X_corr x ω - ∫ ω', kdeBlock B h Ker X 0 x ω' ∂μ := fun x ω ↦ by
    have hcoord :
        (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ (kdeKernelClassMap h Ker x) l.1 ω) =
          fun l : Fin K ↦ kdeBlock B h Ker X_corr l.1 x ω - ∫ ω', kdeBlock B h Ker X 0 x ω' ∂μ := by
      ext l
      rw [corruptedBlockMean_apply, hmean_eq x, kdeBlock_apply, Finset.mul_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [kdeKernelClassMap]; rw [mul_inv]; ring
    change lowerSampleMedian
      (fun l : Fin K ↦ corruptedBlockMean B X X_corr μ (kdeKernelClassMap h Ker x) l.1 ω) = _
    rw [hcoord, lowerSampleMedian_sub_const, momKDE_apply]
  set C₂ : ℝ := L * ∫ u, Ker u * ‖u‖ ^ β
  have hincl : {ω | ENNReal.ofReal (δ + C₂ * h ^ β) <
      ⨆ x ∈ D, ENNReal.ofReal |momKDE K B h Ker X_corr x ω - f x|} ⊆
      {ω | ENNReal.ofReal δ ≤ ⨆ g ∈ C, ENNReal.ofReal |hat_μ g ω|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, lt_biSup_iff] at hω
    obtain ⟨x, hxD, hlt_x⟩ := hω
    have hlt_real : δ + C₂ * h ^ β < |momKDE K B h Ker X_corr x ω - f x| := by
      by_contra hge; push Not at hge; exact hlt_x.not_ge (ENNReal.ofReal_le_ofReal hge)
    have hbias := abs_integral_kdeBlock_sub_le hB hh hKer hX_meas hX_id hf hX_dens 0 x
    have htri : |momKDE K B h Ker X_corr x ω - f x| ≤
        |hat_μ (kdeKernelClassMap h Ker x) ω| + |∫ ω', kdeBlock B h Ker X 0 x ω' ∂μ - f x| := by
      rw [hhat_eq x ω]
      simpa [sub_add_sub_cancel] using
        abs_add_le (momKDE K B h Ker X_corr x ω - ∫ ω', kdeBlock B h Ker X 0 x ω' ∂μ)
          (∫ ω', kdeBlock B h Ker X 0 x ω' ∂μ - f x)
    have hδ_le : δ ≤ |hat_μ (kdeKernelClassMap h Ker x) ω| := by linarith
    exact (ENNReal.ofReal_le_ofReal hδ_le).trans
      (le_biSup (fun g ↦ ENNReal.ofReal |hat_μ g ω|) ⟨x, hxD, rfl⟩)
  exact (measureReal_mono hincl).trans <|
    measureReal_iSup_corrupted_median_ge_le_rio hB hX_meas hC_meas hS hblock hcorr hmed hΔ hq1 hqK

/-- Uniform $L^\infty$ outer-probability Rio bound for the MoM-KDE on a nonempty compact domain
`D ⊆ ℝ^d` (real `sSup` formulation): under `[NeZero d]`, `[NeZero K]`, `1 ≤ B`, `IsCompact D`,
`D.Nonempty`, `0 < δ`, `0 < h`, `IsHolderDensityKernel Ker K_sup L_Ker β`,
`IsHolderDensity f β L`, `IsBlockCorruptedAtMost K B n_o X X_corr`, positive margin `Δ > 0`, and
`1 < q ≤ (2/7) K Δ`,
`μ.real {ω | δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β <`
`sSup ((fun x ↦ |momKDE K B h Ker X_corr x ω - f x|) '' D)} ≤`
`rioBound K q Δ (natProcessAlphaMixing X μ (q * B))`. -/
theorem measureReal_sSup_momKDE_sub_gt_le_rio {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K B n_o : ℕ} [NeZero K] (hB : 1 ≤ B)
    {D : Set (Fin d → ℝ)} (hD : IsCompact D) (hD_ne : D.Nonempty)
    {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    {Ker : (Fin d → ℝ) → ℝ} {K_sup L_Ker β L : ℝ}
    (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {X X_corr : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderDensity f β L)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hcorr : IsBlockCorruptedAtMost K B n_o X X_corr)
    (hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ)
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ)) :
    μ.real {ω | δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β <
        sSup ((fun x ↦ |momKDE K B h Ker X_corr x ω - f x|) '' D)} ≤
      rioBound K q (1 / 2 - (n_o : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ)
        (natProcessAlphaMixing X μ (q * B)) := by
  set t : ℝ := δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β
  have hincl : {ω | t < sSup ((fun x ↦ |momKDE K B h Ker X_corr x ω - f x|) '' D)} ⊆
      {ω | ENNReal.ofReal t < ⨆ x ∈ D, ENNReal.ofReal |momKDE K B h Ker X_corr x ω - f x|} := by
    intro ω hω
    have hbdd := bddAbove_abs_momKDE_sub_image K B h hKer.continuous X_corr hf hD ω
    obtain ⟨_, ⟨x, hxD, rfl⟩, htx⟩ := (lt_csSup_iff hbdd (hD_ne.image _)).mp hω
    have hL_nn : 0 ≤ L := by
      have h1 := hf.abs_sub_le (fun _ ↦ 1) 0
      rw [sub_zero, norm_const_one_fin d, Real.one_rpow, mul_one] at h1
      exact (abs_nonneg _).trans h1
    have ht_nn : 0 ≤ t := by
      have hint_nn : 0 ≤ ∫ u, Ker u * ‖u‖ ^ β :=
        integral_nonneg fun u ↦ mul_nonneg (hKer.nonneg u) (Real.rpow_nonneg (norm_nonneg u) β)
      dsimp only [t]
      have : 0 ≤ L * (∫ u, Ker u * ‖u‖ ^ β) * h ^ β :=
        mul_nonneg (mul_nonneg hL_nn hint_nn) (Real.rpow_nonneg hh.le β)
      linarith
    have hpos : 0 < |momKDE K B h Ker X_corr x ω - f x| := lt_of_le_of_lt ht_nn htx
    have hlt_e : ENNReal.ofReal t < ENNReal.ofReal |momKDE K B h Ker X_corr x ω - f x| :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).mpr htx
    exact (lt_biSup_iff (f := fun x ↦ ENNReal.ofReal |momKDE K B h Ker X_corr x ω - f x|)).mpr
      ⟨x, hxD, hlt_e⟩
  exact (measureReal_mono hincl).trans <|
    measureReal_momKDE_sub_gt_le_rio hB hD hδ hh hKer hX_meas hX_id hf hX_dens hcorr hΔ hq1 hqK

end UniformMoMKDE

/-! ### 3. Sub-Exponential Rate on Cubes under Geometric $\alpha$-Mixing -/

section GeometricMoMKDE

/-- Block-size threshold $B(\delta, h)$ on the cube $[-R, R]^d$ ensuring
`kdeSingleBlockBound D K_sup L_Ker X μ B h δ ≤ 1 / 4` under summable strong mixing:
`kdeGeomBlockThreshold K_sup L_Ker R X μ δ h =`
`(16 K_sup^2 (1 + 8 A_∞) / (h^{2d} δ^2)) * ⌈8 L_Ker R / (δ h^{d+1})⌉^d`. -/
noncomputable def kdeGeomBlockThreshold {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (K_sup L_Ker R : ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (μ : Measure Ω) (δ h : ℝ) : ℝ :=
  (16 * K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / (h ^ (2 * d) * δ ^ 2)) *
    ((Nat.ceil (8 * L_Ker * R / (δ * h ^ (d + 1))) ^ d : ℕ) : ℝ)

/-- Definitional equality for `Papers.«arxiv-2610.15974».kdeGeomBlockThreshold`. -/
lemma kdeGeomBlockThreshold_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (K_sup L_Ker R : ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (μ : Measure Ω) :
    kdeGeomBlockThreshold K_sup L_Ker R X μ = fun δ h ↦
      (16 * K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / (h ^ (2 * d) * δ ^ 2)) *
        ((Nat.ceil (8 * L_Ker * R / (δ * h ^ (d + 1))) ^ d : ℕ) : ℝ) := rfl

@[simp, grind =]
lemma kdeGeomBlockThreshold_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (K_sup L_Ker R : ℝ) (X : ℕ → Ω → (Fin d → ℝ)) (μ : Measure Ω) (δ h : ℝ) :
    kdeGeomBlockThreshold K_sup L_Ker R X μ δ h =
      (16 * K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / (h ^ (2 * d) * δ ^ 2)) *
        ((Nat.ceil (8 * L_Ker * R / (δ * h ^ (d + 1))) ^ d : ℕ) : ℝ) := rfl

private lemma summable_and_isBigO_of_geom_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℕ → Ω → (Fin d → ℝ)} {μ : Measure Ω} {ρ c₀ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hα : ∀ k, natProcessAlphaMixing X μ k ≤ c₀ * ρ ^ k) :
    (natProcessAlphaMixing X μ =O[Filter.atTop] fun k : ℕ ↦ ρ ^ k) ∧
      Summable (fun k : ℕ ↦ natProcessAlphaMixing X μ (k + 1)) := by
  have hbigO : natProcessAlphaMixing X μ =O[Filter.atTop] fun k : ℕ ↦ ρ ^ k := by
    refine Asymptotics.IsBigO.of_bound c₀ (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (natProcessAlphaMixing_nonneg X μ k),
      Real.norm_of_nonneg (pow_nonneg hρ.1.le k)]
    exact hα k
  exact ⟨hbigO,
    (summable_nat_add_iff 1).mpr (summable_natProcessAlphaMixing_of_isBigO_geom hρ hbigO)⟩

/-- Whenever `0 < R`, `ρ ∈ (0, 1)`, `α(k) ≤ c₀ ρ^k`, `0 < δ`, `0 < h`, `IsHolderDensityKernel` holds
in positive dimension `[NeZero d]`, and `kdeGeomBlockThreshold K_sup L_Ker R X μ δ h ≤ B`, we have
`1 ≤ B` and `kdeSingleBlockBound {x | ∀ i, x i ∈ [-R, R]} K_sup L_Ker X μ B h δ ≤ 1 / 4`. -/
theorem one_le_and_kdeSingleBlockBound_le_quarter_of_geom {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {μ : Measure Ω}
    {R ρ c₀ δ h K_sup L_Ker β : ℝ} {Ker : (Fin d → ℝ) → ℝ}
    (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℕ → Ω → (Fin d → ℝ)} (hα : ∀ k, natProcessAlphaMixing X μ k ≤ c₀ * ρ ^ k)
    (hδ : 0 < δ) (hh : 0 < h) (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {B : ℕ} (hB_ge : kdeGeomBlockThreshold K_sup L_Ker R X μ δ h ≤ (B : ℝ)) :
    1 ≤ B ∧ kdeSingleBlockBound {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R}
      K_sup L_Ker X μ B h δ ≤ 1 / 4 := by
  have hK_sup : 0 < K_sup := hKer.sup_pos
  have hL_Ker : 0 < L_Ker := hKer.lip_pos
  obtain ⟨_, hsum⟩ := summable_and_isBigO_of_geom_le hρ hα
  have htot_nn : 0 ≤ totalMixingSum X μ := by
    rw [totalMixingSum_apply]
    exact tsum_nonneg fun k ↦ natProcessAlphaMixing_nonneg X μ (k + 1)
  set η : ℝ := δ * h ^ (d + 1) / (8 * L_Ker)
  have hη_pos : 0 < η := by positivity
  have hRη_eq : R / η = 8 * L_Ker * R / (δ * h ^ (d + 1)) := by
    dsimp only [η]; field_simp [hδ.ne', hh.ne', hL_Ker.ne']
  set m : ℕ := Nat.ceil (8 * L_Ker * R / (δ * h ^ (d + 1)))
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmd_pos : (0 : ℝ) < ((m ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hm_pos d)
  have hthresh_pos : 0 < kdeGeomBlockThreshold K_sup L_Ker R X μ δ h := by
    rw [kdeGeomBlockThreshold_apply]; positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le hthresh_pos hB_ge
  refine ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp hB_pos), ?_⟩
  have hcov_le : ((Metric.coveringNumber η.toNNReal
      {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R}).toNat : ℝ) ≤ ((m ^ d : ℕ) : ℝ) := by
    exact_mod_cast (hRη_eq ▸ coveringNumber_pi_Icc_toNat_le d hR hη_pos)
  have hmix_le : partialMixingSum X μ B ≤ totalMixingSum X μ :=
    partialMixingSum_le_totalMixingSum hsum B
  rw [kdeSingleBlockBound_apply]
  have hfac_le : 4 * K_sup ^ 2 * (1 + 8 * partialMixingSum X μ B) /
      ((B : ℝ) * h ^ (2 * d) * δ ^ 2) ≤
      4 * K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / ((B : ℝ) * h ^ (2 * d) * δ ^ 2) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  calc
    ((Metric.coveringNumber η.toNNReal
        {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R}).toNat : ℝ) *
        (4 * K_sup ^ 2 * (1 + 8 * partialMixingSum X μ B) / ((B : ℝ) * h ^ (2 * d) * δ ^ 2))
      ≤ ((m ^ d : ℕ) : ℝ) *
          (4 * K_sup ^ 2 * (1 + 8 * totalMixingSum X μ) / ((B : ℝ) * h ^ (2 * d) * δ ^ 2)) :=
        mul_le_mul hcov_le hfac_le
          (by have := partialMixingSum_nonneg X μ B; positivity) hmd_pos.le
    _ = kdeGeomBlockThreshold K_sup L_Ker R X μ δ h / (4 * (B : ℝ)) := by
        rw [kdeGeomBlockThreshold_apply]; field_simp [hB_pos.ne', hh.ne', hδ.ne']; ring
    _ ≤ (B : ℝ) / (4 * (B : ℝ)) := div_le_div_of_nonneg_right hB_ge (by positivity)
    _ = 1 / 4 := by field_simp [hB_pos.ne']

/-- Under the hypotheses of `one_le_and_kdeSingleBlockBound_le_quarter_of_geom`, if `1 ≤ K` and
`(n_o : ℝ) ≤ (K : ℝ) / 8`, then the contamination margin satisfies
`1 / 8 ≤ 1 / 2 - (n_o : ℝ) / K - kdeSingleBlockBound D K_sup L_Ker X μ B h δ`. -/
theorem one_eighth_le_kde_margin_of_geom {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {μ : Measure Ω}
    {R ρ c₀ δ h K_sup L_Ker β : ℝ} {Ker : (Fin d → ℝ) → ℝ}
    (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℕ → Ω → (Fin d → ℝ)} (hα : ∀ k, natProcessAlphaMixing X μ k ≤ c₀ * ρ ^ k)
    (hδ : 0 < δ) (hh : 0 < h) (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {B K n_o : ℕ} (hB_ge : kdeGeomBlockThreshold K_sup L_Ker R X μ δ h ≤ (B : ℝ))
    (hK : 1 ≤ K) (hno : (n_o : ℝ) ≤ (K : ℝ) / 8) :
    1 / 8 ≤ 1 / 2 - (n_o : ℝ) / (K : ℝ) -
      kdeSingleBlockBound {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R} K_sup L_Ker X μ B h δ := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdiv : (n_o : ℝ) / (K : ℝ) ≤ 1 / 8 := (div_le_iff₀ hK_pos).mpr (by linarith)
  have hquarter := (one_le_and_kdeSingleBlockBound_le_quarter_of_geom hR hρ hα hδ hh hKer hB_ge).2
  linarith

/-- Sub-exponential $O(\kappa^{\sqrt{K B}})$ decay rate of the uniform $L^\infty$ outer-probability
error of the MoM-KDE on $D = [-R, R]^d$ under geometric $\alpha$-mixing $\alpha(k) \le c_0 \rho^k$,
fixed block size $B \ge B(\delta, h)$, and outlier budget $n_o(K) \le K / 8$. -/
theorem measureReal_sSup_momKDE_sub_gt_isBigO_geom {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R ρ c₀ δ h K_sup L_Ker β L : ℝ} {Ker : (Fin d → ℝ) → ℝ}
    (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hα : ∀ k, natProcessAlphaMixing X μ k ≤ c₀ * ρ ^ k)
    (hδ : 0 < δ) (hh : 0 < h)
    (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderDensity f β L)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {B : ℕ} (hB_ge : kdeGeomBlockThreshold K_sup L_Ker R X μ δ h ≤ (B : ℝ))
    {n_o : ℕ → ℕ} {X_corr : ℕ → ℕ → Ω → (Fin d → ℝ)}
    (hcorr : ∀ K, 1 ≤ K → IsBlockCorruptedAtMost K B (n_o K) X (X_corr K))
    (hno : ∀ K, 1 ≤ K → (n_o K : ℝ) ≤ (K : ℝ) / 8)
    {hat_f : ℕ → (Fin d → ℝ) → Ω → ℝ}
    (hhat : ∀ (K : ℕ) [NeZero K] (x : Fin d → ℝ) (ω : Ω),
      hat_f K x ω = momKDE K B h Ker (X_corr K) x ω) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      (fun K : ℕ ↦ μ.real {ω | δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β <
        sSup ((fun x ↦ |hat_f K x ω - f x|) ''
          {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R})})
        =O[Filter.atTop]
      (fun K : ℕ ↦ κ ^ Real.sqrt ((K * B : ℕ) : ℝ)) := by
  let D : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R}
  have hD_comp : IsCompact D := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hD_ne : D.Nonempty :=
    ⟨0, fun _ ↦ by simp only [Pi.zero_apply, Set.mem_Icc]; constructor <;> linarith⟩
  obtain ⟨hB_ge1, _⟩ := one_le_and_kdeSingleBlockBound_le_quarter_of_geom hR hρ hα hδ hh hKer hB_ge
  obtain ⟨hbigO_α, _⟩ := summable_and_isBigO_of_geom_le hρ hα
  obtain ⟨κ, hκ, hbigO_rio⟩ := rioBound_rioGeomLag_isBigO hB_ge1 (by norm_num : (0 : ℝ) < 1 / 8)
    hρ hbigO_α
  refine ⟨κ, hκ, (Asymptotics.IsBigO.of_bound 1 ?_).trans hbigO_rio⟩
  filter_upwards [eventually_rioGeomLag_admissible hB_ge1 (by norm_num : (0 : ℝ) < 1 / 8),
    eventually_ge_atTop 1] with K ⟨hq1, hqK₀⟩ hK1
  have : NeZero K := ⟨by omega⟩
  have hΔ_ge : (1 / 8 : ℝ) ≤
      1 / 2 - (n_o K : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ :=
    one_eighth_le_kde_margin_of_geom hR hρ hα hδ hh hKer hB_ge hK1 (hno K hK1)
  have hqK : (rioGeomLag B K : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      (1 / 2 - (n_o K : ℝ) / (K : ℝ) - kdeSingleBlockBound D K_sup L_Ker X μ B h δ) :=
    hqK₀.trans (mul_le_mul_of_nonneg_left hΔ_ge (by positivity))
  have heq_set : {ω | δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β <
      sSup ((fun x ↦ |hat_f K x ω - f x|) '' D)} =
      {ω | δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β <
      sSup ((fun x ↦ |momKDE K B h Ker (X_corr K) x ω - f x|) '' D)} := by
    ext ω
    have h1 : (fun x ↦ |hat_f K x ω - f x|) = fun x ↦ |momKDE K B h Ker (X_corr K) x ω - f x| :=
      funext fun x ↦ by rw [hhat K x ω]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1]
  have hprob_le : μ.real {ω | δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β <
      sSup ((fun x ↦ |hat_f K x ω - f x|) '' D)} ≤
      rioBound K (rioGeomLag B K) (1 / 8) (natProcessAlphaMixing X μ (rioGeomLag B K * B)) := by
    rw [heq_set]
    exact (measureReal_sSup_momKDE_sub_gt_le_rio hB_ge1 hD_comp hD_ne hδ hh hKer hX_meas hX_id
      hf hX_dens (hcorr K hK1) (lt_of_lt_of_le (by norm_num) hΔ_ge) hq1 hqK).trans
      (rioBound_anti_left (by norm_num) hΔ_ge (natProcessAlphaMixing_nonneg X μ _))
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (measureReal_nonneg.trans hprob_le)]
  exact hprob_le

/-- Direct `K + 1`-indexed sub-exponential $O(\kappa^{\sqrt{(K + 1) B}})$ decay rate for
`momKDE (K + 1) B h Ker (X_corr (K + 1))` on `D = [-R, R]^d` under geometric $\alpha$-mixing. -/
theorem measureReal_sSup_momKDE_succ_sub_gt_isBigO_geom {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R ρ c₀ δ h K_sup L_Ker β L : ℝ} {Ker : (Fin d → ℝ) → ℝ}
    (hR : 0 < R) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX_meas : ∀ t, Measurable (X t))
    (hX_id : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hα : ∀ k, natProcessAlphaMixing X μ k ≤ c₀ * ρ ^ k)
    (hδ : 0 < δ) (hh : 0 < h)
    (hKer : IsHolderDensityKernel Ker K_sup L_Ker β)
    {f : (Fin d → ℝ) → ℝ} (hf : IsHolderDensity f β L)
    (hX_dens : μ.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {B : ℕ} (hB_ge : kdeGeomBlockThreshold K_sup L_Ker R X μ δ h ≤ (B : ℝ))
    {n_o : ℕ → ℕ} {X_corr : ℕ → ℕ → Ω → (Fin d → ℝ)}
    (hcorr : ∀ K, 1 ≤ K → IsBlockCorruptedAtMost K B (n_o K) X (X_corr K))
    (hno : ∀ K, 1 ≤ K → (n_o K : ℝ) ≤ (K : ℝ) / 8) :
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
      (fun K : ℕ ↦ μ.real {ω | δ + (L * ∫ u, Ker u * ‖u‖ ^ β) * h ^ β <
        sSup ((fun x ↦ |momKDE (K + 1) B h Ker (X_corr (K + 1)) x ω - f x|) ''
          {x : Fin d → ℝ | ∀ i, x i ∈ Set.Icc (-R) R})})
        =O[Filter.atTop]
      (fun K : ℕ ↦ κ ^ Real.sqrt (((K + 1) * B : ℕ) : ℝ)) := by
  let hat_f : ℕ → (Fin d → ℝ) → Ω → ℝ := fun K x ω ↦
    if hK : K = 0 then 0 else @momKDE Ω d K ⟨hK⟩ B h Ker (X_corr K) x ω
  obtain ⟨κ, hκ, hbigO⟩ := measureReal_sSup_momKDE_sub_gt_isBigO_geom hR hρ hX_meas hX_id hα
    hδ hh hKer hf hX_dens hB_ge hcorr hno (hat_f := hat_f) fun K hK x ω ↦ by
      dsimp [hat_f]; split_ifs with h0
      · exact absurd h0 (NeZero.ne K)
      · rfl
  refine ⟨κ, hκ, (hbigO.comp_tendsto (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun K ↦ ?_) EventuallyEq.rfl⟩
  dsimp only [Function.comp_def, hat_f]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]

end GeometricMoMKDE

end Papers.arxiv_2610_15974
