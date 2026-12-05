module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Papers.arxiv_2606_27191.ParabolicFrostman
public import Papers.arxiv_2606_27191.PlanarSurfaceBounds
public import Papers.arxiv_2606_27191.QuarticFourierKernel

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Planar Scaling Reduction, Gaussian Mollification, and Oscillatory Box Bounds

Isotropic scaling, Frostman ball normalization, Grassmannian-to-sphere collar energy reduction,
Gaussian Schwartz mollification to the Fourier side, dyadic frequency decomposition, and
oscillatory frequency-box integral bounds for the planar theorem in $n = 2$, $m = 2$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.parabolicDim_image_smul`,
  `Papers.arxiv_2606_27191.measure_singleton_eq_zero_of_parabolicGrowth_lt_top`,
  `Papers.arxiv_2606_27191.prod_diag_eq_zero_of_parabolicGrowth_lt_top`,
  `Papers.arxiv_2606_27191.exists_rescaled_frostman_measure`: isotropic scaling invariance of
  parabolic Hausdorff dimension, diagonal vanishing, and compact-ball Frostman normalization.
- `Papers.arxiv_2606_27191.planarFreqBox`,
  `Papers.arxiv_2606_27191.parabolicEnergy_planarGrassmannianCollar_le`,
  `Papers.arxiv_2606_27191.quarticEnergy_le_fourierEnergy`: dyadic anisotropic frequency
  boxes, collar energy reduction, and Schwartz mollification Fourier energy inequality.
- `Papers.arxiv_2606_27191.fourier_collar_le_dyadic_sum`,
  `Papers.arxiv_2606_27191.norm_integral_planarFreqBox_le`,
  `Papers.arxiv_2606_27191.lintegral_planarSphereCollar_planarFreqBox_le`,
  `Papers.arxiv_2606_27191.lintegral_planarSphereCollar_small_parabolic_le`: dyadic frequency
  decomposition, oscillatory box decay estimate, and small-parabolic-scale integral bound.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 6 (`lines 622–660`),
  `\eqref{energybound}`, `\eqref{energybound2}`, `\eqref{energybound3}`, and `\eqref{bigoh}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Complex Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)
private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Sph3 := sphere (0 : Euc3) 1
private abbrev SpaceTime1 := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
local notation "σ[" d "]" =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

private lemma le_of_sq_le_sq_pfr {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

/-! ### 1. Isotropic Scaling and Rescaled Frostman Normalization -/

section ScalingAndFrostman

private lemma parabolicNorm_smul_le {n : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm (r • p) ≤ √(max (r ^ 2) |r|) * parabolicNorm p := by
  refine le_of_sq_le_sq_pfr (mul_nonneg (Real.sqrt_nonneg _) (parabolicNorm_nonneg _)) ?_
  rw [parabolicNorm_sq, mul_pow, Real.sq_sqrt (by positivity), parabolicNorm_sq, map_smul,
    map_smul, norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, mul_pow, sq_abs]
  have h1 : r ^ 2 ≤ max (r ^ 2) |r| := le_max_left _ _
  have h2 : |r| ≤ max (r ^ 2) |r| := le_max_right _ _
  nlinarith [sq_nonneg ‖spatialPart p‖, abs_nonneg (timePart p)]

private lemma parabolicNorm_smul_ge_of_nonneg_le_one {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    r * parabolicNorm p ≤ parabolicNorm (r • p) := by
  refine le_of_sq_le_sq_pfr (parabolicNorm_nonneg _) ?_
  rw [mul_pow, parabolicNorm_sq, parabolicNorm_sq, map_smul, map_smul, norm_smul,
    Real.norm_of_nonneg hr0, mul_pow, smul_eq_mul, abs_mul, abs_of_nonneg hr0]
  have hr2 : r ^ 2 ≤ r := by nlinarith
  nlinarith [abs_nonneg (timePart p)]

/-- Nonzero isotropic scalar dilations $p \mapsto r p$ ($r \ne 0$) preserve `parabolicDim`. -/
theorem parabolicDim_image_smul {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim ((r • ·) '' A) = parabolicDim A := by
  let L₁ : ℝ≥0 := ⟨√(max (r ^ 2) |r|), Real.sqrt_nonneg _⟩
  let L₂ : ℝ≥0 := ⟨√(max (r⁻¹ ^ 2) |r⁻¹|), Real.sqrt_nonneg _⟩
  let f : ParabolicSpace n → ParabolicSpace n := fun p ↦ toParabolic n (r • p.toEuclid)
  let g : ParabolicSpace n → ParabolicSpace n := fun p ↦ toParabolic n (r⁻¹ • p.toEuclid)
  have hf_lip : LipschitzWith L₁ f := LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [f, dist_parabolicSpace_def, toEuclid_toParabolic, ← smul_sub]
    exact parabolicNorm_smul_le r (p.toEuclid - q.toEuclid)
  have hg_lip : LipschitzWith L₂ g := LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [g, dist_parabolicSpace_def, toEuclid_toParabolic, ← smul_sub]
    exact parabolicNorm_smul_le r⁻¹ (p.toEuclid - q.toEuclid)
  have himg : toParabolic n '' ((r • ·) '' A) = f '' (toParabolic n '' A) := by
    ext y; simp [f, toParabolic_def]
  have hinv : g '' (f '' (toParabolic n '' A)) = toParabolic n '' A := by
    rw [← image_comp, show g ∘ f = id from funext fun p ↦ by
      simp [f, g, toParabolic_def, inv_smul_smul₀ hr], image_id]
  refine le_antisymm ?_ ?_
  · rw [parabolicDim_def ((r • ·) '' A), himg, parabolicDim_def]; exact hf_lip.dimH_image_le _
  · rw [parabolicDim_def A, ← hinv, parabolicDim_def, himg]; exact hg_lip.dimH_image_le _

/-- Any measure with finite positive-exponent parabolic growth assigns zero mass to singletons. -/
theorem measure_singleton_eq_zero_of_parabolicGrowth_lt_top {n : ℕ} {α : ℝ} (hα : 0 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hgrowth : parabolicGrowth α μ < ⊤)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    μ {x} = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hrpow : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ α)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero, ← Real.zero_rpow hα.ne']
    exact (ENNReal.continuous_ofReal.tendsto ((0 : ℝ) ^ α)).comp
      (((Real.continuous_rpow_const hα.le).tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  refine ge_of_tendsto' (by simpa using ENNReal.Tendsto.const_mul hrpow (Or.inr hgrowth.ne))
    fun m ↦ (measure_mono (singleton_subset_iff.mpr ?_)).trans
      (measure_parabolicBall_le_parabolicGrowth μ x (by positivity : 0 < (1 / 2 : ℝ) ^ m))
  rw [mem_parabolicBall_iff, sub_self, parabolicNorm_zero]; positivity

/-- For any finite measure with finite positive-exponent parabolic growth, the diagonal in
`μ.prod μ` has measure zero. -/
theorem prod_diag_eq_zero_of_parabolicGrowth_lt_top {n : ℕ} {α : ℝ} (hα : 0 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [IsFiniteMeasure μ]
    (hgrowth : parabolicGrowth α μ < ⊤) :
    (μ.prod μ) {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) |
      p.1 = p.2} = 0 := by
  let D : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    {p | p.1 = p.2}
  have hD : MeasurableSet D := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre : ∀ x, Prod.mk x ⁻¹' D = {x} := fun x ↦ by ext y; simp [D, eq_comm]
  change (μ.prod μ) D = 0
  rw [Measure.prod_apply hD]
  simp_rw [hpre, measure_singleton_eq_zero_of_parabolicGrowth_lt_top hα hgrowth, lintegral_zero]

/-- Rescaled Frostman normalization on $\mathbb{P}^2$: for any Borel set $A \subseteq
\mathbb{R}^3$ and $0 < \alpha < \dim A$, there exist an isotropic scale factor $r \in (0, 1]$
and a measure $\mu \in \mathcal{M}(r A)$ supported in $\overline{B}_E(0, 1 / 16)$ with
`parabolicGrowth α μ ≤ 1`. -/
theorem exists_rescaled_frostman_measure
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) {α : ℝ} (hα : 0 < α)
    (hlt : ENNReal.ofReal α < parabolicDim A) :
    ∃ (r : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 3))),
      0 < r ∧ r ≤ 1 ∧ IsSupportedFiniteMeasure ((r • ·) '' A) μ ∧
        Measure.support μ ⊆ Metric.closedBall 0 (1 / 16) ∧ parabolicGrowth α μ ≤ 1 := by
  obtain ⟨μ₀, hμ₀, hgrowth₀⟩ := exists_isSupportedFiniteMeasure_parabolicGrowth_le_one hA hα hlt
  obtain ⟨hK₀, hK₀A, hμ₀_pos, hμ₀_top⟩ := isSupportedFiniteMeasure_iff.mp hμ₀
  have _ : IsFiniteMeasure μ₀ := ⟨hμ₀_top⟩
  obtain ⟨R₀, hR₀⟩ := hK₀.isBounded.subset_closedBall (0 : Euc3)
  let R : ℝ := max R₀ 1; have hR1 : 1 ≤ R := le_max_right _ _
  let r : ℝ := 1 / (16 * R); have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity)]; linarith
  let c : ℝ≥0 := ⟨r ^ α, by positivity⟩; have hc0 : 0 < c := by change 0 < r ^ α; positivity
  let μ : Measure Euc3 := c • μ₀.map (r • ·)
  let K : Set Euc3 := (r • ·) '' Measure.support μ₀
  have hK_comp : IsCompact K := hK₀.image (continuous_const_smul r)
  have hK_ball : K ⊆ Metric.closedBall 0 (1 / 16) := by
    rintro _ ⟨q, hq, rfl⟩
    have hqR : ‖q‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hq)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_mul_of_nonneg_left hqR hr0.le).trans_eq (by dsimp [r]; field_simp)
  have hm_smul : Measurable (fun x : Euc3 ↦ r • x) := (continuous_const_smul r).measurable
  have hKc : μ Kᶜ = 0 := by
    have hpre : (r • ·) ⁻¹' Kᶜ = (Measure.support μ₀)ᶜ := by
      ext q; simp [K, smul_right_inj hr0.ne']
    rw [smul_apply, Measure.map_apply hm_smul hK_comp.isClosed.measurableSet.compl,
      hpre, Measure.measure_compl_support, smul_zero]
  have hμ₀_supp_pos : 0 < μ₀ (Measure.support μ₀) := by
    refine hμ₀_pos.trans_le ((measure_mono (subset_univ A)).trans_eq ?_)
    conv_lhs => rw [← measure_add_measure_compl hK₀.isClosed.measurableSet]
    rw [Measure.measure_compl_support, add_zero]
  have hK_pos : 0 < μ K := by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.map_apply hm_smul hK_comp.isClosed.measurableSet,
      (smul_right_injective _ hr0.ne').preimage_image _]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hc0.ne') hμ₀_supp_pos.ne'
  have hsupp := Measure.support_subset_of_isClosed hK_comp.isClosed (mem_ae_iff.mpr hKc)
  have hKA : K ⊆ (r • ·) '' A := image_mono hK₀A
  have hsupp_fin : IsSupportedFiniteMeasure ((r • ·) '' A) μ :=
    isSupportedFiniteMeasure_iff.mpr ⟨hK_comp.of_isClosed_subset Measure.isClosed_support hsupp,
      hsupp.trans hKA, hK_pos.trans_le (measure_mono hKA), by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
        Measure.map_apply hm_smul MeasurableSet.univ, preimage_univ]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hμ₀_top⟩
  refine ⟨r, μ, hr0, hr1, hsupp_fin, hsupp.trans hK_ball, ?_⟩
  rw [parabolicGrowth_def]
  refine iSup_le fun p ↦ iSup_le fun ⟨ρ, hρ⟩ ↦ ?_
  refine (ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hρ α)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rw [one_mul]
  have hsub : (r • ·) ⁻¹' parabolicBall p ρ ⊆ parabolicBall (r⁻¹ • p) (ρ / r) := fun q hq ↦ by
    rw [mem_preimage, mem_parabolicBall_iff] at hq
    rw [mem_parabolicBall_iff, lt_div_iff₀ hr0, mul_comm]
    refine (parabolicNorm_smul_ge_of_nonneg_le_one hr0.le hr1 (q - r⁻¹ • p)).trans_lt ?_
    rwa [smul_sub, smul_inv_smul₀ hr0.ne']
  calc μ (parabolicBall p ρ)
      = ENNReal.ofReal (r ^ α) * μ₀ ((r • ·) ⁻¹' parabolicBall p ρ) := by
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
          show (c : ℝ≥0∞) = ENNReal.ofReal (r ^ α) from ENNReal.ofReal_coe_nnreal.symm,
          Measure.map_apply hm_smul (measurableSet_parabolicBall p ρ)]
    _ ≤ ENNReal.ofReal (r ^ α) * μ₀ (parabolicBall (r⁻¹ • p) (ρ / r)) :=
        mul_le_mul_right (measure_mono hsub) _
    _ ≤ ENNReal.ofReal (r ^ α) * (1 * ENNReal.ofReal ((ρ / r) ^ α)) :=
        mul_le_mul_right ((measure_parabolicBall_le_parabolicGrowth μ₀ _
          (div_pos hρ hr0)).trans (mul_le_mul_left hgrowth₀ _)) _
    _ = ENNReal.ofReal (ρ ^ α) := by
        rw [one_mul, ← ENNReal.ofReal_mul (by positivity),
          Real.div_rpow hρ.le hr0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr0 α).ne']

end ScalingAndFrostman

/-! ### 2. Frequency Boxes, Collar Energy Reduction, and Gaussian Mollification -/

section CollarAndMollification

/-- Anisotropic dyadic frequency box
$B_j = \{\zeta \in \mathbb{R}^2 : |\zeta_0| \le 2^j,\ |\zeta_1| \le 2^{2j}\}$. -/
def planarFreqBox (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ζ | |ζ.ofLp 0| ≤ (2 : ℝ) ^ j ∧ |ζ.ofLp 1| ≤ (2 : ℝ) ^ (2 * j)}

/-- Unfolding identity for `planarFreqBox`. -/
theorem planarFreqBox_def (j : ℕ) :
    planarFreqBox j = {ζ | |ζ.ofLp 0| ≤ (2 : ℝ) ^ j ∧ |ζ.ofLp 1| ≤ (2 : ℝ) ^ (2 * j)} := by rfl

/-- Membership characterization for `planarFreqBox`. -/
@[simp, grind =]
theorem mem_planarFreqBox_iff {j : ℕ} {ζ : EuclideanSpace ℝ (Fin 2)} :
    ζ ∈ planarFreqBox j ↔ |ζ.ofLp 0| ≤ (2 : ℝ) ^ j ∧ |ζ.ofLp 1| ≤ (2 : ℝ) ^ (2 * j) := by rfl

/-- Monotonicity of `planarFreqBox` in the dyadic scale `j`. -/
theorem planarFreqBox_mono {j k : ℕ} (hjk : j ≤ k) :
    planarFreqBox j ⊆ planarFreqBox k := fun _ hζ ↦
  ⟨hζ.1.trans (pow_le_pow_right₀ one_le_two hjk),
    hζ.2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩

/-- `planarFreqBox j` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_planarFreqBox (j : ℕ) : IsCompact (planarFreqBox j) := by
  have hclosed : IsClosed (planarFreqBox j) :=
    (isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous.abs) continuous_const).inter
      (isClosed_le ((EuclideanSpace.proj (1 : Fin 2)).continuous.abs) continuous_const)
  refine (isCompact_closedBall (0 : Euc2)
    (√(((2 : ℝ) ^ j) ^ 2 + ((2 : ℝ) ^ (2 * j)) ^ 2))).of_isClosed_subset hclosed fun ζ hζ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_; simp only [Real.norm_eq_abs]; gcongr; exacts [hζ.1, hζ.2]

/-- `planarFreqBox j` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_planarFreqBox (j : ℕ) : MeasurableSet (planarFreqBox j) :=
  (isCompact_planarFreqBox j).isClosed.measurableSet

private lemma measurable_inner_frame {α : Type*} [MeasurableSpace α] {z : α → Euc3}
    {F : Euc3 → Euc3} {v : α → Sph3} (hz : Measurable z) (hF : Measurable F)
    (hv : Measurable v) : Measurable fun p ↦ ⟪z p, F (v p).1⟫_ℝ := by
  rw [show (fun p ↦ ⟪z p, F (v p).1⟫_ℝ) = fun p ↦
      ⟪spatialPart (z p), spatialPart (F (v p).1)⟫_ℝ + timePart (z p) * timePart (F (v p).1)
    from funext fun p ↦ inner_eq_spatial_add_time _ _]
  have hFv : Measurable fun p ↦ F (v p).1 := hF.comp (continuous_subtype_val.measurable.comp hv)
  exact (continuous_inner.measurable.comp
    (((spatialPart (n := 2)).continuous.measurable.comp hz).prodMk
      ((spatialPart (n := 2)).continuous.measurable.comp hFv))).add
    (((timePart (n := 2)).continuous.measurable.comp hz).mul
      ((timePart (n := 2)).continuous.measurable.comp hFv))

private lemma continuous_single_fin1 :
    Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) := by
  rw [show (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
      fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from by
    ext r i; rw [Subsingleton.elim i 0]; simp]
  exact continuous_id.smul continuous_const

private lemma continuous_ofLp_st1 :
    Continuous (WithLp.ofLp : SpaceTime1 → EuclideanSpace ℝ (Fin 1) × ℝ) :=
  WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 1)) ℝ

private lemma measurable_ofLp_st1 :
    Measurable (WithLp.ofLp : SpaceTime1 → EuclideanSpace ℝ (Fin 1) × ℝ) :=
  continuous_ofLp_st1.measurable

private lemma continuous_quarticKernelENNReal_1 (s : ℝ) :
    Continuous (quarticKernelENNReal (n := 1) s) := by
  rw [show quarticKernelENNReal (n := 1) s =
      fun w : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ENNReal.ofReal (‖w.1‖ ^ 4 + w.2 ^ 2) ^ (-s / 4) from
    funext (quarticKernelENNReal_def s)]
  exact ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (by fun_prop))

private lemma continuous_parabolicKernel_2 (s : ℝ) :
    Continuous (parabolicKernel (n := 2) s) := by
  rw [show parabolicKernel (n := 2) s = fun u ↦ ENNReal.ofReal (parabolicNorm u) ^ (-s) from
    funext (parabolicKernel_def s)]
  exact ENNReal.continuous_rpow_const.comp
    (ENNReal.continuous_ofReal.comp (continuous_parabolicNorm 2))

private lemma parabolicEnergy_map_eq (s : ℝ) (μ : Measure Euc3) [SFinite μ]
    (T : Euc3 →L[ℝ] Euc3) :
    parabolicEnergy s (μ.map T) = ∫⁻ x, ∫⁻ y, parabolicKernel s (T (x - y)) ∂μ ∂μ := by
  have hker := continuous_parabolicKernel_2 s
  rw [parabolicEnergy_def]
  have hm_map : ∀ p : Euc3, (∫⁻ q, parabolicKernel s (p - q) ∂(μ.map T)) =
      ∫⁻ y, parabolicKernel s (p - T y) ∂μ := fun p ↦ lintegral_map
    (hker.measurable.comp (continuous_sub_left p).measurable) T.continuous.measurable
  simp_rw [hm_map]
  have hm_x : Measurable fun p : Euc3 ↦ ∫⁻ y, parabolicKernel s (p - T y) ∂μ :=
    (hker.measurable.comp
      (continuous_fst.sub (T.continuous.comp continuous_snd)).measurable).lintegral_prod_right'
  rw [lintegral_map hm_x T.continuous.measurable]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [← T.map_sub]

private lemma measurable_parabolicEnergy_map_proj (s : ℝ)
    (μ : Measure Euc3) [IsFiniteMeasure μ] :
    Measurable fun P : projectionGrassmannian Euc3 2 ↦ parabolicEnergy s (μ.map P.1) := by
  have hev : Continuous fun p : projectionGrassmannian Euc3 2 × Euc3 ↦ p.1.1 p.2 :=
    isBoundedBilinearMap_apply.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hmap : Continuous fun p : (projectionGrassmannian Euc3 2 × Euc3) × Euc3 ↦
      p.1.1.1 (p.1.2 - p.2) :=
    hev.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd))
  have hm_out : Measurable fun P : projectionGrassmannian Euc3 2 ↦
      ∫⁻ x, ∫⁻ y, parabolicKernel s (P.1 (x - y)) ∂μ ∂μ :=
    ((continuous_parabolicKernel_2 s).comp
      hmap).measurable.lintegral_prod_right'.lintegral_prod_right'
  simpa only [parabolicEnergy_map_eq] using hm_out

private lemma measurable_lintegral_quarticKernelENNReal_coord (s : ℝ)
    (μ : Measure Euc3) [IsFiniteMeasure μ] :
    Measurable fun v : Sph3 ↦ ∫⁻ x, ∫⁻ y,
      quarticKernelENNReal (n := 1) s
        (EuclideanSpace.single 0 ((planarCoordMap v.1 (x - y)).ofLp 0),
          (planarCoordMap v.1 (x - y)).ofLp 1) ∂μ ∂μ := by
  have hdiff : Measurable fun p : (Sph3 × Euc3) × Euc3 ↦ p.1.2 - p.2 :=
    (measurable_snd.comp measurable_fst).sub measurable_snd
  have hm1 := measurable_inner_frame hdiff measurable_frameV1 (measurable_fst.comp measurable_fst)
  have hm2 := measurable_inner_frame hdiff measurable_frameV2 (measurable_fst.comp measurable_fst)
  have hjoint : Measurable fun p : (Sph3 × Euc3) × Euc3 ↦
      quarticKernelENNReal (n := 1) s
        (EuclideanSpace.single 0 ((planarCoordMap p.1.1.1 (p.1.2 - p.2)).ofLp 0),
          (planarCoordMap p.1.1.1 (p.1.2 - p.2)).ofLp 1) := by
    simp_rw [planarCoordMap_apply_zero, planarCoordMap_apply_one]
    exact (continuous_quarticKernelENNReal_1 s).measurable.comp
      ((continuous_single_fin1.measurable.comp hm1).prodMk hm2)
  exact hjoint.lintegral_prod_right'.lintegral_prod_right'

/-- Collar energy reduction: for `ε > 0` and `s ≥ 0`, the Grassmannian collar energy integral of
projected finite measures is bounded by a constant multiple of the spherical collar integral of
the `quarticKernelENNReal` energy in `(v₁, v₂)` coordinates. -/
theorem parabolicEnergy_planarGrassmannianCollar_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ],
      ∫⁻ P in planarGrassmannianCollar ε, parabolicEnergy s (μ.map P.1)
          ∂(grassmannianMeasure 3 2 (by decide)) ≤
        ENNReal.ofReal C *
          ∫⁻ v in planarSphereCollar ε, ∫⁻ x, ∫⁻ y,
            quarticKernelENNReal (n := 1) s
              (EuclideanSpace.single 0 ((planarCoordMap v.1 (x - y)).ofLp 0),
                (planarCoordMap v.1 (x - y)).ofLp 1)
            ∂μ ∂μ ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨C₀, hC₀, hker_le⟩ := parabolicKernel_normalPlaneProj_le hε hs
  refine ⟨2 * C₀, mul_pos two_pos hC₀, fun μ _ ↦ ?_⟩
  let Q : Sph3 → Euc3 → ℝ≥0∞ := fun v z ↦ quarticKernelENNReal (n := 1) s
    (EuclideanSpace.single 0 ((planarCoordMap v.1 z).ofLp 0), (planarCoordMap v.1 z).ofLp 1)
  have hcollar := lintegral_planarGrassmannianCollar_le ε
    (F := fun P ↦ parabolicEnergy s (μ.map P.1)) (measurable_parabolicEnergy_map_proj s μ)
  have hv_le : ∀ v ∈ planarSphereCollar ε,
      parabolicEnergy s (μ.map (normalPlaneProj v).1) ≤
        ENNReal.ofReal C₀ * ∫⁻ x, ∫⁻ y, Q v (x - y) ∂μ ∂μ := by
    intro v hv
    rw [parabolicEnergy_map_eq s μ (normalPlaneProj v).1]
    have hlin : Continuous fun p : Euc3 × Euc3 ↦ planarCoordMap v.1 (p.1 - p.2) :=
      (planarCoordMap v.1).continuous.comp (continuous_fst.sub continuous_snd)
    have hm_qk : Measurable fun p : Euc3 × Euc3 ↦ Q v (p.1 - p.2) :=
      ((continuous_quarticKernelENNReal_1 s).comp ((continuous_single_fin1.comp
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hlin)).prodMk
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hlin))).measurable
    have hker_Q : ∀ z, parabolicKernel s ((normalPlaneProj v).1 z) ≤ ENNReal.ofReal C₀ * Q v z :=
      hker_le v hv
    refine (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hker_Q (x - y)).trans_eq ?_
    have hlin_y : ∀ x : Euc3, (∫⁻ y, ENNReal.ofReal C₀ * Q v (x - y) ∂μ) =
        ENNReal.ofReal C₀ * ∫⁻ y, Q v (x - y) ∂μ := fun x ↦
      lintegral_const_mul _ (hm_qk.comp (measurable_const.prodMk measurable_id))
    simp_rw [hlin_y]; exact lintegral_const_mul _ hm_qk.lintegral_prod_right'
  refine hcollar.trans ((mul_le_mul_right (setLIntegral_mono' (measurableSet_planarSphereCollar ε)
    hv_le) _).trans_eq ?_)
  dsimp only [Q]
  rw [lintegral_const_mul _ (measurable_lintegral_quarticKernelENNReal_coord s μ),
    ← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

private def euc2IsoSpaceTime : Euc2 ≃ₗᵢ[ℝ] SpaceTime1 where
  toFun x := WithLp.toLp 2 (EuclideanSpace.single 0 (x.ofLp 0), x.ofLp 1)
  invFun z := WithLp.toLp 2 ![z.ofLp.1.ofLp 0, z.ofLp.2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z :=
    WithLp.ofLp_injective _ (Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp) rfl)
  map_add' x y :=
    WithLp.ofLp_injective _ (Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp) rfl)
  map_smul' c x :=
    WithLp.ofLp_injective _ (Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp) rfl)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x),
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.inner_apply, Fin.sum_univ_one]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring

private lemma finrank_spaceTime1 : Module.finrank ℝ SpaceTime1 = 2 := by
  rw [euc2IsoSpaceTime.symm.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

private lemma ae_ne_zero_spaceTime1 : ∀ᵐ z : SpaceTime1 ∂volume, z ≠ 0 := by
  rw [ae_iff, show {z : SpaceTime1 | ¬z ≠ 0} = ({0} : Set SpaceTime1) by ext z; simp]
  have hpre : euc2IsoSpaceTime.symm ⁻¹' ({0} : Set Euc2) = {0} := by ext z; simp
  have hmp0 := euc2IsoSpaceTime.symm.measurePreserving.measure_preimage
    (s := ({0} : Set Euc2)) (measurableSet_singleton 0).nullMeasurableSet
  rwa [hpre, show (volume : Measure Euc2) {0} = 0 by simp] at hmp0

private lemma integrable_exp_neg_mul_sq_norm_st1 {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : SpaceTime1 ↦ Real.exp (-a * ‖u‖ ^ 2)) volume := by
  have hb : 0 < (a : ℂ).re := by rw [Complex.ofReal_re]; exact ha
  have heq : (fun u : SpaceTime1 ↦ Real.exp (-a * ‖u‖ ^ 2)) ∘ euc2IsoSpaceTime =
      fun x : Euc2 ↦ ‖(SchwartzMap.gaussian (V := Euc2) (b := (a : ℂ)) hb) x‖ := by
    ext x
    rw [Function.comp_apply, LinearIsometryEquiv.norm_map, SchwartzMap.coe_gaussian,
      Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  refine (euc2IsoSpaceTime.measurePreserving.integrable_comp_emb
    euc2IsoSpaceTime.toHomeomorph.measurableEmbedding).mp ?_
  rw [heq]; exact (SchwartzMap.gaussian (V := Euc2) (b := (a : ℂ)) hb).integrable.norm

private lemma lintegral_spaceTime1_inv_pi_gaussian :
    ∫⁻ u : SpaceTime1, ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) ∂volume = 1 := by
  have hcexp := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := SpaceTime1) (b := (1 : ℂ))
    (by simp)
  rw [finrank_spaceTime1, div_one, Nat.cast_ofNat, div_self two_ne_zero, Complex.cpow_one]
    at hcexp
  simp only [neg_mul, one_mul] at hcexp
  have hint_c : Integrable (fun u : SpaceTime1 ↦ cexp (-((‖u‖ ^ 2 : ℝ) : ℂ))) volume :=
    (integrable_exp_neg_mul_sq_norm_st1 zero_lt_one).mono' (by fun_prop) (ae_of_all _ fun u ↦ by
      rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.ofReal_re, neg_one_mul])
  have hre := congrArg Complex.re hcexp
  rw [← RCLike.re_to_complex, ← integral_re (by simpa using hint_c), Complex.ofReal_re] at hre
  have hreal : ∫ u : SpaceTime1, Real.exp (-‖u‖ ^ 2) = Real.pi :=
    (integral_congr_ae (ae_of_all _ fun u ↦ by
      rw [RCLike.re_to_complex, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.ofReal_re])).trans hre
  have hint_r : Integrable (fun u : SpaceTime1 ↦ Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) volume := by
    simpa [neg_one_mul] using (integrable_exp_neg_mul_sq_norm_st1 zero_lt_one).const_mul Real.pi⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall fun _ ↦ by positivity),
    integral_const_mul, hreal, inv_mul_cancel₀ Real.pi_ne_zero, ENNReal.ofReal_one]

private def mollifierTest (δ : ℝ) (y : SpaceTime1) : 𝓢(SpaceTime1, ℂ) :=
  (SchwartzMap.gaussian (V := SpaceTime1) (b := (1 : ℂ)) (by simp)).cutoffExponential
    (√δ) ((2 * Real.pi) • y) (1 : ℂ)

private lemma mollifierTest_apply {δ : ℝ} (hδ : 0 < δ) (y ζ : SpaceTime1) :
    mollifierTest δ y ζ =
      Complex.exp (2 * Real.pi * ⟪ζ, y⟫_ℝ * Complex.I) * (Real.exp (-δ * ‖ζ‖ ^ 2) : ℂ) := by
  have hsq : √δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  rw [mollifierTest, SchwartzMap.cutoffExponential_apply _ hsq, SchwartzMap.gaussian_apply]
  simp only [smul_eq_mul, mul_one, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, neg_mul, one_mul]
  congr 2; rw [← Complex.ofReal_pow, Real.sq_sqrt hδ.le]

private lemma fourier_mollifierTest_apply {δ : ℝ} (hδ : 0 < δ) (y z : SpaceTime1) :
    𝓕 (mollifierTest δ y) z =
      ((δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖z - y‖ ^ 2) : ℝ) : ℂ) := by
  have hsq : √δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  rw [mollifierTest, SchwartzMap.fourier_cutoffExponential _ hsq, finrank_spaceTime1,
    SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian,
    fourier_gaussian_innerProductSpace (by simp : 0 < (1 : ℂ).re), finrank_spaceTime1]
  have hnorm_sq : (√δ) ^ 2 = δ := Real.sq_sqrt hδ.le
  have hpi_pow : ((Real.pi : ℂ) / 1) ^ ((↑(2 : ℕ) : ℂ) / 2) = (Real.pi : ℂ) := by
    rw [div_one, Nat.cast_ofNat, div_self two_ne_zero, Complex.cpow_one]
  have hsub : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • y) = y := by
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  have hwnorm : ‖(√δ)⁻¹ • (z - y)‖ ^ 2 = δ⁻¹ * ‖z - y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      hnorm_sq]
  rw [hnorm_sq, abs_of_pos hδ, hpi_pow, hsub, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hwnorm,
    smul_eq_mul, mul_one, Complex.real_smul]
  push_cast; rw [← mul_assoc]; congr 2; ring

private lemma norm_mollifierTest {δ : ℝ} (hδ : 0 < δ) (y ζ : SpaceTime1) :
    ‖mollifierTest δ y ζ‖ = Real.exp (-δ * ‖ζ‖ ^ 2) := by
  rw [mollifierTest_apply hδ, norm_mul,
    show (2 : ℂ) * Real.pi * ↑⟪ζ, y⟫_ℝ * Complex.I =
      ((2 * Real.pi * ⟪ζ, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

private lemma mollifierTest_gaussian_subst {δ : ℝ} (hδ : 0 < δ) (u : SpaceTime1) :
    (δ / Real.pi ^ 2) * (δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ *
        ‖(√δ / Real.pi) • u‖ ^ 2)) = Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2) := by
  have hnorm : ‖(√δ / Real.pi) • u‖ ^ 2 = (δ / Real.pi ^ 2) * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt hδ.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hδ0 : δ ≠ 0 := hδ.ne'
  rw [hnorm, show -Real.pi ^ 2 * δ⁻¹ * (δ / Real.pi ^ 2 * ‖u‖ ^ 2) = -‖u‖ ^ 2 by field_simp]
  field_simp

private lemma integrable_quarticKernel_gaussian_mollifier {s δ : ℝ} (hs0 : 0 < s) (hs3 : s < 3)
    (hδ : 0 < δ) (y : SpaceTime1) :
    Integrable (fun z : SpaceTime1 ↦ quarticKernel (n := 1) s z.ofLp *
        (δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖z - y‖ ^ 2))) volume := by
  have hmp := WithLp.volume_preserving_toLp (U := EuclideanSpace ℝ (Fin 1)) (V := ℝ)
  let ψ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun w ↦
    δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖WithLp.toLp 2 w - y‖ ^ 2)
  have hψ_int : Integrable ψ volume := by
    have hmp1 : MeasurePreserving (fun u : SpaceTime1 ↦ u - y) volume volume := by
      simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure SpaceTime1) (-y)
    have hsub : Integrable (fun u : SpaceTime1 ↦ Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖u - y‖ ^ 2))
        volume := ((hmp1.integrable_comp_emb (Homeomorph.subRight y).measurableEmbedding).mpr
      (integrable_exp_neg_mul_sq_norm_st1 (a := Real.pi ^ 2 * δ⁻¹) (by positivity))).congr
        (ae_of_all _ fun u ↦ by simp [neg_mul])
    exact ((hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr
      hsub).const_mul (δ⁻¹ * Real.pi)
  have hint_prod := integrable_quarticKernel_mul_of_bdd_integrable (n := 1) hs0
    (by norm_num; linarith) (by dsimp [ψ]; fun_prop) (fun w ↦ by dsimp [ψ]; positivity)
    hψ_int (M := δ⁻¹ * Real.pi) (by positivity) (fun w ↦ mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))))
  exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding).mp hint_prod

private lemma integral_quarticKernel_mollifier_eq {s δ : ℝ} (hs0 : 0 < s) (hs3 : s < 3)
    (hδ : 0 < δ) (y : SpaceTime1) :
    ∫ u : SpaceTime1, quarticKernel (n := 1) s (y + (√δ / Real.pi) • u).ofLp *
        (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) =
      (∫ ζ : SpaceTime1,
        (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest δ y ζ).re := by
  have hre_id := congrArg Complex.re
    (integral_quarticKernel_mul_fourier (n := 1) hs0 (by norm_num; linarith) (mollifierTest δ y))
  rw [SchwartzMap.fourierTransformCLM_apply] at hre_id
  have hlhs_re : (∫ z : SpaceTime1,
      (quarticKernel (n := 1) s z.ofLp : ℂ) * 𝓕 (mollifierTest δ y) z).re =
      ∫ z : SpaceTime1, quarticKernel (n := 1) s z.ofLp *
        (δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖z - y‖ ^ 2)) := by
    rw [show (fun z : SpaceTime1 ↦ (quarticKernel (n := 1) s z.ofLp : ℂ) *
          𝓕 (mollifierTest δ y) z) = fun z ↦ ((quarticKernel (n := 1) s z.ofLp *
            (δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖z - y‖ ^ 2)) : ℝ) : ℂ) from
        funext fun z ↦ by rw [fourier_mollifierTest_apply hδ y z, ← Complex.ofReal_mul],
      integral_complex_ofReal, Complex.ofReal_re]
  rw [hlhs_re] at hre_id; rw [← hre_id]
  let f : SpaceTime1 → ℝ := fun z ↦ quarticKernel (n := 1) s z.ofLp *
    (δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖z - y‖ ^ 2))
  have htrans : ∫ z : SpaceTime1, f (y + z) = ∫ z : SpaceTime1, f z :=
    (measurePreserving_add_left volume y).integral_comp
      (Homeomorph.addLeft y).measurableEmbedding f
  have hsmul : ∫ u : SpaceTime1, f (y + (√δ / Real.pi) • u) =
      ((√δ / Real.pi) ^ 2)⁻¹ * ∫ z : SpaceTime1, f (y + z) := by
    have hc := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure SpaceTime1))
      (fun w ↦ f (y + w)) (√δ / Real.pi) (hR := by positivity)
    rwa [finrank_spaceTime1, smul_eq_mul] at hc
  have hsq : (√δ / Real.pi) ^ 2 = δ / Real.pi ^ 2 := by rw [div_pow, Real.sq_sqrt hδ.le]
  have hcongr : ∫ u : SpaceTime1,
      quarticKernel (n := 1) s (y + (√δ / Real.pi) • u).ofLp *
        (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) =
      (√δ / Real.pi) ^ 2 * ∫ u : SpaceTime1, f (y + (√δ / Real.pi) • u) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [f]; rw [add_sub_cancel_left, hsq, ← mollifierTest_gaussian_subst hδ u]; ring
  rw [hcongr, hsmul, htrans, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (div_pos (Real.sqrt_pos.mpr hδ) Real.pi_pos).ne'), one_mul]

private lemma continuousOn_quarticFourierKernel_st1 {s : ℝ} (hs0 : 0 < s) (hs3 : s < 3) :
    ContinuousOn (fun ζ : SpaceTime1 ↦ quarticFourierKernel (n := 1) s ζ.ofLp)
      ({0} : Set SpaceTime1)ᶜ :=
  ((contDiffOn_quarticFourierKernel hs0 (by norm_num; linarith)).continuousOn).comp
    continuous_ofLp_st1.continuousOn
    fun _ hζ ↦ by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hζ

private lemma integrable_quarticFourierKernel_mollifier {s δ : ℝ} (hs0 : 0 < s) (hs3 : s < 3)
    (hδ : 0 < δ) :
    Integrable (fun ζ : SpaceTime1 ↦
      |quarticFourierKernel (n := 1) s ζ.ofLp| * Real.exp (-δ * ‖ζ‖ ^ 2)) volume := by
  obtain ⟨C, _, hbound⟩ := exists_abs_quarticFourierKernel_le (n := 1) hs0 (by norm_num; linarith)
  have hmp := WithLp.volume_preserving_toLp (U := EuclideanSpace ℝ (Fin 1)) (V := ℝ)
  let ψ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun w ↦ Real.exp (-δ * ‖WithLp.toLp 2 w‖ ^ 2)
  have hψ_int : Integrable ψ volume := (hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr (integrable_exp_neg_mul_sq_norm_st1 hδ)
  have hdom_st : Integrable (fun ζ : SpaceTime1 ↦
      C * (quarticKernel (n := 1) ((1 : ℕ) + 2 - s) ζ.ofLp * Real.exp (-δ * ‖ζ‖ ^ 2))) volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding).mp
      ((integrable_quarticKernel_mul_of_bdd_integrable (n := 1) (s := (1 : ℕ) + 2 - s)
        (by norm_num; linarith) (by norm_num; linarith)
        (by dsimp [ψ]; fun_prop : Continuous ψ).measurable (fun _ ↦ (Real.exp_pos _).le) hψ_int
        zero_le_one (fun w ↦ Real.exp_le_one_iff.mpr
          (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))).const_mul C)
  have hmeas_fk : AEStronglyMeasurable (fun ζ : SpaceTime1 ↦
      |quarticFourierKernel (n := 1) s ζ.ofLp| * Real.exp (-δ * ‖ζ‖ ^ 2)) volume := by
    refine AEStronglyMeasurable.congr ((aestronglyMeasurable_indicator_iff
        isOpen_compl_singleton.measurableSet).mpr
      ((((continuousOn_quarticFourierKernel_st1 hs0 hs3).abs).mul
        (by fun_prop : Continuous fun ζ : SpaceTime1 ↦
          Real.exp (-δ * ‖ζ‖ ^ 2)).continuousOn).aestronglyMeasurable
        isOpen_compl_singleton.measurableSet)) ?_
    filter_upwards [ae_ne_zero_spaceTime1] with ζ hζ
    rw [Set.indicator_of_mem (by simpa using hζ)]; rfl
  refine hdom_st.mono' hmeas_fk ?_
  filter_upwards [ae_ne_zero_spaceTime1] with ζ hζ
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_right (hbound ζ.ofLp (fun h0 ↦ hζ (WithLp.ofLp_injective _ h0)))
    (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)

private lemma continuous_mollifier_fourier_eval {s δ : ℝ} (hs0 : 0 < s) (hs3 : s < 3)
    (hδ : 0 < δ) :
    Continuous (fun y : SpaceTime1 ↦ ENNReal.ofReal ((∫ ζ : SpaceTime1,
      (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest δ y ζ).re)) := by
  refine ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp ?_)
  refine continuous_of_dominated
    (bound := fun ζ : SpaceTime1 ↦ |quarticFourierKernel (n := 1) s ζ.ofLp| *
      Real.exp (-δ * ‖ζ‖ ^ 2))
    (fun y ↦ ?_)
    (fun y ↦ ae_of_all _ fun ζ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mollifierTest hδ y ζ])
    (integrable_quarticFourierKernel_mollifier hs0 hs3 hδ) (ae_of_all _ fun ζ ↦ ?_)
  · refine AEStronglyMeasurable.congr ((aestronglyMeasurable_indicator_iff
        isOpen_compl_singleton.measurableSet).mpr
      (((Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_quarticFourierKernel_st1 hs0 hs3) (mapsTo_univ _ _)).mul
        (mollifierTest δ y).continuous.continuousOn).aestronglyMeasurable
        isOpen_compl_singleton.measurableSet)) ?_
    filter_upwards [ae_ne_zero_spaceTime1] with ζ hζ
    rw [Set.indicator_of_mem (by simpa using hζ)]; rfl
  · rw [show (fun y : SpaceTime1 ↦
        (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest δ y ζ) = fun y ↦
        (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) *
          (Complex.exp (2 * Real.pi * ⟪ζ, y⟫_ℝ * Complex.I) * (Real.exp (-δ * ‖ζ‖ ^ 2) : ℂ))
      from funext fun y ↦ congrArg _ (mollifierTest_apply hδ y ζ)]
    fun_prop

private lemma integrable_mollifier_fubini {s δ : ℝ} (hs0 : 0 < s) (hs3 : s < 3) (hδ : 0 < δ)
    (μV : Measure SpaceTime1) [IsFiniteMeasure μV] :
    Integrable (fun q : (SpaceTime1 × SpaceTime1) × SpaceTime1 ↦
      (quarticFourierKernel (n := 1) s q.2.ofLp : ℂ) *
        mollifierTest δ (q.1.1 - q.1.2) q.2) ((μV.prod μV).prod volume) := by
  let F : (SpaceTime1 × SpaceTime1) × SpaceTime1 → ℂ := fun q ↦
    (quarticFourierKernel (n := 1) s q.2.ofLp : ℂ) * mollifierTest δ (q.1.1 - q.1.2) q.2
  let U : Set ((SpaceTime1 × SpaceTime1) × SpaceTime1) := {q | q.2 ≠ 0}
  have hU_open : IsOpen U := isOpen_compl_singleton.preimage continuous_snd
  have hF_cont : ContinuousOn F U := by
    have h1 := Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_quarticFourierKernel_st1 hs0 hs3) (mapsTo_univ _ _)
    refine (h1.comp continuous_snd.continuousOn (fun _ hq ↦ hq)).mul ?_
    simp_rw [fun q : (SpaceTime1 × SpaceTime1) × SpaceTime1 ↦
      mollifierTest_apply hδ (q.1.1 - q.1.2) q.2]
    exact (by fun_prop : Continuous fun q : (SpaceTime1 × SpaceTime1) × SpaceTime1 ↦
      Complex.exp (2 * Real.pi * ⟪q.2, q.1.1 - q.1.2⟫_ℝ * Complex.I) *
        (Real.exp (-δ * ‖q.2‖ ^ 2) : ℂ)).continuousOn
  have hUc : ((μV.prod μV).prod volume) Uᶜ = 0 := by
    have hpre : Uᶜ = (Set.univ : Set (SpaceTime1 × SpaceTime1)) ×ˢ ({0} : Set SpaceTime1) := by
      ext q; simp [U]
    rw [hpre, Measure.prod_prod, show (volume : Measure SpaceTime1) {0} = 0 by simp, mul_zero]
  have hF_meas : AEStronglyMeasurable F ((μV.prod μV).prod volume) := by
    refine AEStronglyMeasurable.congr ((aestronglyMeasurable_indicator_iff
      hU_open.measurableSet).mpr (hF_cont.aestronglyMeasurable hU_open.measurableSet)) ?_
    filter_upwards [compl_mem_ae_iff.mpr hUc] with q hq
    exact Set.indicator_of_mem (Set.notMem_compl_iff.mp hq) F
  refine ((integrable_const (1 : ℝ)).mul_prod
    (integrable_quarticFourierKernel_mollifier hs0 hs3 hδ) (μ := μV.prod μV) (ν := volume)).mono'
    hF_meas (ae_of_all _ fun q ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mollifierTest hδ (q.1.1 - q.1.2) q.2,
    one_mul]

private lemma measurable_quarticKernel_1 (s : ℝ) : Measurable (quarticKernel (n := 1) s) := by
  rw [funext (quarticKernel_def s)]
  exact (((measurable_norm.comp measurable_fst).pow_const 4).add
    (measurable_snd.pow_const 2)).pow_const _

private lemma measurable_mollifier_u (s c : ℝ) (y : SpaceTime1) :
    Measurable fun u : SpaceTime1 ↦ ENNReal.ofReal
      (quarticKernel (n := 1) s (y + c • u).ofLp * (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2))) :=
  ENNReal.measurable_ofReal.comp (((measurable_quarticKernel_1 s).comp
    (continuous_ofLp_st1.comp (continuous_const.add (continuous_id.const_smul c))).measurable).mul
      (measurable_const.mul (Real.measurable_exp.comp (continuous_norm.pow 2).neg.measurable)))

private lemma integrable_mollifier_u {s δ : ℝ} (hs0 : 0 < s) (hs3 : s < 3) (hδ : 0 < δ)
    (y : SpaceTime1) :
    Integrable (fun u : SpaceTime1 ↦
      quarticKernel (n := 1) s (y + (√δ / Real.pi) • u).ofLp *
        (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2))) volume := by
  have h1 : Integrable (fun w : SpaceTime1 ↦ quarticKernel (n := 1) s (y + w).ofLp *
      (δ⁻¹ * Real.pi * Real.exp (-Real.pi ^ 2 * δ⁻¹ * ‖w‖ ^ 2))) volume :=
    (((measurePreserving_add_left volume y).integrable_comp_emb
        (Homeomorph.addLeft y).measurableEmbedding).mpr
      (integrable_quarticKernel_gaussian_mollifier hs0 hs3 hδ y)).congr
        (ae_of_all _ fun w ↦ by simp [add_sub_cancel_left])
  refine ((h1.comp_smul (div_pos (Real.sqrt_pos.mpr hδ) Real.pi_pos).ne').const_mul
    (δ / Real.pi ^ 2)).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [← mollifierTest_gaussian_subst hδ u, mul_left_comm]

private lemma quarticKernelENNReal_le_liminf_mollifier {s : ℝ} (hs0 : 0 < s) (hs3 : s < 3)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_tend : Tendsto δ atTop (𝓝 0))
    (y : SpaceTime1) :
    quarticKernelENNReal (n := 1) s y.ofLp ≤
      liminf (fun k : ℕ ↦ ENNReal.ofReal ((∫ ζ : SpaceTime1,
        (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest (δ k) y ζ).re)) atTop := by
  let g_u : ℕ → SpaceTime1 → ℝ≥0∞ := fun k u ↦ ENNReal.ofReal
    (quarticKernel (n := 1) s (y + (√(δ k) / Real.pi) • u).ofLp *
      (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)))
  have hIk_eq : ∀ k, ENNReal.ofReal ((∫ ζ : SpaceTime1,
      (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest (δ k) y ζ).re) =
      ∫⁻ u : SpaceTime1, g_u k u ∂volume := fun k ↦ by
    rw [← integral_quarticKernel_mollifier_eq hs0 hs3 (hδ_pos k) y]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_mollifier_u hs0 hs3 (hδ_pos k) y)
      (Eventually.of_forall fun _ ↦ mul_nonneg (by rw [quarticKernel_def]; positivity)
        (by positivity))
  have hm_g : Measurable fun u : SpaceTime1 ↦
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (continuous_norm.pow 2).neg.measurable))
  have hprod_eq : quarticKernelENNReal (n := 1) s y.ofLp = ∫⁻ u : SpaceTime1,
      quarticKernelENNReal (n := 1) s y.ofLp *
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) ∂volume := by
    rw [lintegral_const_mul _ hm_g, lintegral_spaceTime1_inv_pi_gaussian, mul_one]
  have hae_u : ∀ᵐ u : SpaceTime1 ∂volume,
      quarticKernelENNReal (n := 1) s y.ofLp * ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2)) ≤
        liminf (fun k ↦ g_u k u) atTop := by
    filter_upwards [ae_ne_zero_spaceTime1] with u hu
    have hsc : Tendsto (fun k : ℕ ↦ √(δ k) / Real.pi) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hδ_tend).div_const Real.pi
    by_cases hy0 : y = 0
    · subst hy0
      have hgu_top : Tendsto (fun k ↦ g_u k u) atTop (𝓝 ⊤) := by
        have hq_tend : Tendsto (fun k : ℕ ↦ ‖((√(δ k) / Real.pi) • u).ofLp.1‖ ^ 4 +
            ((√(δ k) / Real.pi) • u).ofLp.2 ^ 2) atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦
            quartic_pos_of_ne_zero fun h0 ↦ ?_⟩
          · have hlim := ((hsc.pow 4).mul_const (‖u.ofLp.1‖ ^ 4)).add
              ((hsc.pow 2).mul_const (u.ofLp.2 ^ 2))
            simpa [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
              Real.pi_pos.le), mul_pow] using hlim
          · rcases smul_eq_zero.mp (WithLp.ofLp_injective _ h0) with hc | hu0
            · exact (div_pos (Real.sqrt_pos.mpr (hδ_pos k)) Real.pi_pos).ne' hc
            · exact hu hu0
        have hrpow_top : Tendsto (fun k : ℕ ↦
            quarticKernel (n := 1) s (0 + (√(δ k) / Real.pi) • u).ofLp *
              (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2))) atTop atTop := by
          simpa [quarticKernel_def, zero_add] using ((tendsto_rpow_neg_nhdsGT_zero
            (by linarith : -s / 4 < 0)).comp hq_tend).atTop_mul_const
              (by positivity : 0 < Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2))
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro b
        filter_upwards [hrpow_top.eventually_ge_atTop ((b : ℝ) + 1)] with k hk
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by positivity) hk)).mpr (by linarith)
      rw [hgu_top.liminf_eq]; exact le_top
    · have hq_pos : 0 < ‖y.ofLp.1‖ ^ 4 + y.ofLp.2 ^ 2 :=
        quartic_pos_of_ne_zero fun h0 ↦ hy0 (WithLp.ofLp_injective _ h0)
      have hcont_q : ContinuousAt (fun z : SpaceTime1 ↦ quarticKernel (n := 1) s z.ofLp) y := by
        simp_rw [quarticKernel_def]
        exact (((continuous_fst.comp continuous_ofLp_st1).norm.pow 4).add
          ((continuous_snd.comp continuous_ofLp_st1).pow 2)).continuousAt.rpow_const
            (Or.inl hq_pos.ne')
      have hgu_tend : Tendsto (fun k ↦ g_u k u) atTop (𝓝 (ENNReal.ofReal
          (quarticKernel (n := 1) s y.ofLp * (Real.pi⁻¹ * Real.exp (-‖u‖ ^ 2))))) :=
        (ENNReal.continuous_ofReal.continuousAt.comp
          (hcont_q.mul continuousAt_const)).tendsto.comp
            (by simpa using (tendsto_const_nhds :
              Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 y)).add (hsc.smul_const u))
      rw [hgu_tend.liminf_eq, quarticKernel_def, quarticKernelENNReal_def,
        ENNReal.ofReal_rpow_of_pos hq_pos]
      exact (ENNReal.ofReal_mul (Real.rpow_nonneg hq_pos.le _)).symm.le
  refine hprod_eq.trans_le ((lintegral_mono_ae hae_u).trans
    ((MeasureTheory.lintegral_liminf_le fun k ↦
      measurable_mollifier_u s (√(δ k) / Real.pi) y).trans_eq ?_))
  exact congrArg (fun f ↦ liminf f atTop) (funext fun k ↦ (hIk_eq k).symm)

private lemma norm_sq_fourierMeasure_map_eq {E : Type*} {d : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (T : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (ζ : EuclideanSpace ℝ (Fin d)) :
    ((‖MeasureTheory.fourierMeasure (μ.map T) ζ‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : E × E, Complex.exp (2 * Real.pi * ⟪T (p.1 - p.2), ζ⟫_ℝ * Complex.I)
        ∂(μ.prod μ) := by
  have hpos : (∫ y : E, Complex.exp (-(2 * Real.pi * ⟪T y, ζ⟫_ℝ) * Complex.I) ∂μ) =
      MeasureTheory.fourierMeasure (μ.map T) ζ := by
    rw [MeasureTheory.fourierMeasure_def, integral_map T.continuous.measurable.aemeasurable
      (MeasureTheory.measurable_expChar ζ).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [MeasureTheory.expChar_def, real_inner_comm]; congr 1; ring
  have hconj : (∫ x : E, Complex.exp (2 * Real.pi * ⟪T x, ζ⟫_ℝ * Complex.I) ∂μ) =
      star (MeasureTheory.fourierMeasure (μ.map T) ζ) := by
    have heq_s : (fun x : E ↦ Complex.exp (2 * Real.pi * ⟪T x, ζ⟫_ℝ * Complex.I)) =
        fun x ↦ star (Complex.exp (-(2 * Real.pi * ⟪T x, ζ⟫_ℝ) * Complex.I)) := by
      ext x; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [heq_s]
    change ∫ x : E, starRingEnd ℂ (Complex.exp (-(2 * Real.pi * ⟪T x, ζ⟫_ℝ) * Complex.I)) ∂μ = _
    rw [integral_conj, hpos]; rfl
  have heq_f : (fun p : E × E ↦ Complex.exp (2 * Real.pi * ⟪T (p.1 - p.2), ζ⟫_ℝ * Complex.I)) =
      fun p ↦ Complex.exp (2 * Real.pi * ⟪T p.1, ζ⟫_ℝ * Complex.I) *
        Complex.exp (-(2 * Real.pi * ⟪T p.2, ζ⟫_ℝ) * Complex.I) := by
    ext p; rw [← Complex.exp_add, map_sub, inner_sub_left, Complex.ofReal_sub]; ring
  rw [heq_f, integral_prod_mul
      (f := fun x : E ↦ Complex.exp (2 * Real.pi * ⟪T x, ζ⟫_ℝ * Complex.I))
      (g := fun y : E ↦ Complex.exp (-(2 * Real.pi * ⟪T y, ζ⟫_ℝ) * Complex.I)),
    hconj, hpos, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Distributional Fourier energy inequality for the quartic kernel: for `1 < s < 3` and any
finite Borel measure `ν` on `EuclideanSpace ℝ (Fin 2)`, the quartic $s$-energy of `ν` is bounded
by a constant multiple of the dual quartic $(3 - s)$-weighted $L^2$ norm of `fourierMeasure ν`.
-/
theorem quarticEnergy_le_fourierEnergy {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure ν],
      ∫⁻ x, ∫⁻ y, quarticKernelENNReal (n := 1) s
          (EuclideanSpace.single 0 ((x - y).ofLp 0), (x - y).ofLp 1) ∂ν ∂ν ≤
        ENNReal.ofReal C *
          ∫⁻ ζ : EuclideanSpace ℝ (Fin 2),
            quarticKernelENNReal (n := 1) (3 - s)
              (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
              ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν ζ‖ ^ 2) ∂volume := by
  have hs0 : 0 < s := by linarith
  obtain ⟨C, hC, hGS⟩ :=
    exists_quarticFourierKernelENNReal_le (n := 1) hs0 (by norm_num; linarith)
  refine ⟨C, hC, fun ν _ ↦ ?_⟩
  let μV : Measure SpaceTime1 := ν.map euc2IsoSpaceTime
  have hμV_fin : IsFiniteMeasure μV := Measure.isFiniteMeasure_map ν euc2IsoSpaceTime
  let T : SpaceTime1 →L[ℝ] Euc2 := euc2IsoSpaceTime.symm.toLinearIsometry.toContinuousLinearMap
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_tend : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let I_k : ℕ → SpaceTime1 → ℝ≥0∞ := fun k y ↦ ENNReal.ofReal ((∫ ζ : SpaceTime1,
    (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest (δ k) y ζ).re)
  have hstep_k : ∀ k : ℕ,
      ∫⁻ p : SpaceTime1 × SpaceTime1, I_k k (p.1 - p.2) ∂(μV.prod μV) ≤
        ENNReal.ofReal C * ∫⁻ ζ : Euc2, quarticKernelENNReal (n := 1) (3 - s)
            (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν ζ‖ ^ 2) ∂volume := by
    intro k
    have hfub := integrable_mollifier_fubini hs0 hs3 (hδ_pos k) μV
    have hnn_p : 0 ≤ᵐ[μV.prod μV] fun p : SpaceTime1 × SpaceTime1 ↦
        RCLike.re (∫ ζ : SpaceTime1, (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) *
          mollifierTest (δ k) (p.1 - p.2) ζ) := Eventually.of_forall fun p ↦ by
      dsimp only; rw [RCLike.re_to_complex,
        ← integral_quarticKernel_mollifier_eq hs0 hs3 (hδ_pos k) (p.1 - p.2)]
      exact integral_nonneg fun _ ↦
        mul_nonneg (by rw [quarticKernel_def]; positivity) (by positivity)
    have hI_eq : ∫⁻ p : SpaceTime1 × SpaceTime1, I_k k (p.1 - p.2) ∂(μV.prod μV) =
        ENNReal.ofReal (∫ ζ : SpaceTime1, ∫ p : SpaceTime1 × SpaceTime1,
          (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) *
            mollifierTest (δ k) (p.1 - p.2) ζ ∂(μV.prod μV) ∂volume).re := by
      dsimp only [I_k]; simp_rw [← RCLike.re_to_complex]
      have hint_p : Integrable (fun p : SpaceTime1 × SpaceTime1 ↦ ∫ ζ : SpaceTime1,
          (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest (δ k) (p.1 - p.2) ζ)
          (μV.prod μV) := hfub.integral_prod_left
      rw [← ofReal_integral_eq_lintegral_ofReal hint_p.re hnn_p,
        integral_re hint_p, integral_integral_swap hfub, RCLike.re_to_complex]
    have hinner : ∀ ζ : SpaceTime1,
        (∫ p : SpaceTime1 × SpaceTime1, (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) *
          mollifierTest (δ k) (p.1 - p.2) ζ ∂(μV.prod μV)) =
        ((quarticFourierKernel (n := 1) s ζ.ofLp * Real.exp (-δ k * ‖ζ‖ ^ 2) *
          ‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2 : ℝ) : ℂ) := by
      intro ζ
      have heq_f : (fun p : SpaceTime1 × SpaceTime1 ↦
          (quarticFourierKernel (n := 1) s ζ.ofLp : ℂ) * mollifierTest (δ k) (p.1 - p.2) ζ) =
          fun p ↦ ((quarticFourierKernel (n := 1) s ζ.ofLp * Real.exp (-δ k * ‖ζ‖ ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * ⟪T (p.1 - p.2), euc2IsoSpaceTime.symm ζ⟫_ℝ *
              Complex.I) := by
        ext p; rw [mollifierTest_apply (hδ_pos k)]
        change _ = _ * Complex.exp (2 * Real.pi *
          ⟪euc2IsoSpaceTime.symm (p.1 - p.2), euc2IsoSpaceTime.symm ζ⟫_ℝ * Complex.I)
        rw [euc2IsoSpaceTime.symm.inner_map_map, real_inner_comm]; push_cast; ring
      have hmap_id : μV.map T = ν := by
        dsimp only [μV]
        rw [show (T : SpaceTime1 → Euc2) = euc2IsoSpaceTime.symm from rfl,
          Measure.map_map euc2IsoSpaceTime.symm.continuous.measurable
            euc2IsoSpaceTime.continuous.measurable]
        simp [Function.comp_def]
      rw [heq_f, integral_const_mul,
        ← norm_sq_fourierMeasure_map_eq μV T (euc2IsoSpaceTime.symm ζ), hmap_id]
      push_cast; ring
    have hint_ζ : Integrable (fun ζ : SpaceTime1 ↦
        quarticFourierKernel (n := 1) s ζ.ofLp * Real.exp (-δ k * ‖ζ‖ ^ 2) *
          ‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2) volume :=
      ((hfub.integral_prod_right.congr (ae_of_all _ fun ζ ↦ hinner ζ)).re).congr
        (ae_of_all _ fun _ ↦ Complex.ofReal_re _)
    have hnn_ζ : 0 ≤ᵐ[volume] fun ζ : SpaceTime1 ↦
        quarticFourierKernel (n := 1) s ζ.ofLp * Real.exp (-δ k * ‖ζ‖ ^ 2) *
          ‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2 := by
      filter_upwards [ae_ne_zero_spaceTime1] with ζ hζ
      exact mul_nonneg (mul_nonneg (quarticFourierKernel_pos hs1 hs3
        (fun h0 ↦ hζ (WithLp.ofLp_injective _ h0))).le (Real.exp_pos _).le) (sq_nonneg _)
    rw [hI_eq]; simp_rw [hinner]
    rw [integral_complex_ofReal, Complex.ofReal_re,
      ofReal_integral_eq_lintegral_ofReal hint_ζ hnn_ζ]
    have hmeas_rhs : Measurable fun ζ : SpaceTime1 ↦
        quarticKernelENNReal (n := 1) (3 - s) ζ.ofLp *
          ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2) :=
      ((continuous_quarticKernelENNReal_1 (3 - s)).measurable.comp measurable_ofLp_st1).mul
        (ENNReal.measurable_ofReal.comp (((MeasureTheory.continuous_fourierMeasure ν).comp
          euc2IsoSpaceTime.symm.continuous).norm.pow 2).measurable)
    calc ∫⁻ ζ : SpaceTime1, ENNReal.ofReal (quarticFourierKernel (n := 1) s ζ.ofLp *
            Real.exp (-δ k * ‖ζ‖ ^ 2) *
            ‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2) ∂volume
        ≤ ∫⁻ ζ : SpaceTime1, ENNReal.ofReal |quarticFourierKernel (n := 1) s ζ.ofLp| *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2)
            ∂volume := lintegral_mono fun ζ ↦ by
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_)
            (sq_nonneg _))
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
            (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
      _ ≤ ∫⁻ ζ : SpaceTime1, ENNReal.ofReal C * (quarticKernelENNReal (n := 1) (3 - s) ζ.ofLp *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2))
            ∂volume := lintegral_mono fun ζ ↦ by
          have hgs := hGS ζ.ofLp
          rw [show ((1 : ℕ) : ℝ) + 2 - s = 3 - s by norm_num] at hgs
          rw [← mul_assoc]; exact mul_le_mul_left hgs _
      _ = ENNReal.ofReal C * ∫⁻ ζ : SpaceTime1, quarticKernelENNReal (n := 1) (3 - s) ζ.ofLp *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν (euc2IsoSpaceTime.symm ζ)‖ ^ 2)
            ∂volume := lintegral_const_mul _ hmeas_rhs
      _ = ENNReal.ofReal C * ∫⁻ ζ : Euc2, quarticKernelENNReal (n := 1) (3 - s)
            (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν ζ‖ ^ 2) ∂volume := by
          congr 1
          rw [← euc2IsoSpaceTime.symm.measurePreserving.lintegral_comp_emb
            euc2IsoSpaceTime.symm.toHomeomorph.measurableEmbedding]
          refine lintegral_congr fun ζ ↦ ?_
          rw [show (EuclideanSpace.single (0 : Fin 1) ((euc2IsoSpaceTime.symm ζ).ofLp 0),
                (euc2IsoSpaceTime.symm ζ).ofLp 1) =
              (euc2IsoSpaceTime (euc2IsoSpaceTime.symm ζ)).ofLp from rfl,
            euc2IsoSpaceTime.apply_symm_apply ζ]
  have hIk_meas : ∀ k : ℕ, Measurable fun p : SpaceTime1 × SpaceTime1 ↦ I_k k (p.1 - p.2) :=
    fun k ↦ ((continuous_mollifier_fourier_eval hs0 hs3 (hδ_pos k)).comp
      (continuous_fst.sub continuous_snd)).measurable
  have hker_meas : Measurable fun p : SpaceTime1 × SpaceTime1 ↦
      quarticKernelENNReal (n := 1) s (p.1 - p.2).ofLp :=
    (continuous_quarticKernelENNReal_1 s).measurable.comp
      (measurable_ofLp_st1.comp (measurable_fst.sub measurable_snd))
  have hlhs_eq : (∫⁻ x : Euc2, ∫⁻ y : Euc2, quarticKernelENNReal (n := 1) s
        (EuclideanSpace.single 0 ((x - y).ofLp 0), (x - y).ofLp 1) ∂ν ∂ν) =
      ∫⁻ p : SpaceTime1 × SpaceTime1, quarticKernelENNReal (n := 1) s (p.1 - p.2).ofLp
        ∂(μV.prod μV) := by
    have hcongr_inner : ∀ x : Euc2, (∫⁻ y : Euc2, quarticKernelENNReal (n := 1) s
          (EuclideanSpace.single 0 ((x - y).ofLp 0), (x - y).ofLp 1) ∂ν) =
        ∫⁻ y' : SpaceTime1, quarticKernelENNReal (n := 1) s
          (euc2IsoSpaceTime x - y').ofLp ∂μV := fun x ↦ by
      have hm : Measurable fun y' : SpaceTime1 ↦
          quarticKernelENNReal (n := 1) s (euc2IsoSpaceTime x - y').ofLp :=
        (continuous_quarticKernelENNReal_1 s).measurable.comp
          (measurable_ofLp_st1.comp (measurable_const.sub measurable_id))
      rw [lintegral_map hm euc2IsoSpaceTime.continuous.measurable]
      exact lintegral_congr fun y ↦ by rw [← euc2IsoSpaceTime.map_sub]; rfl
    simp_rw [hcongr_inner]
    rw [← lintegral_map hker_meas.lintegral_prod_right' euc2IsoSpaceTime.continuous.measurable,
      ← lintegral_prod _ hker_meas.aemeasurable]
  rw [hlhs_eq]
  calc ∫⁻ p : SpaceTime1 × SpaceTime1, quarticKernelENNReal (n := 1) s (p.1 - p.2).ofLp
          ∂(μV.prod μV)
      ≤ ∫⁻ p : SpaceTime1 × SpaceTime1, liminf (fun k ↦ I_k k (p.1 - p.2)) atTop ∂(μV.prod μV) :=
        lintegral_mono fun p ↦ quarticKernelENNReal_le_liminf_mollifier hs0 hs3 hδ_pos hδ_tend
          (p.1 - p.2)
    _ ≤ liminf (fun k ↦ ∫⁻ p : SpaceTime1 × SpaceTime1, I_k k (p.1 - p.2) ∂(μV.prod μV)) atTop :=
        MeasureTheory.lintegral_liminf_le hIk_meas
    _ ≤ ENNReal.ofReal C * ∫⁻ ζ : Euc2, quarticKernelENNReal (n := 1) (3 - s)
          (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
          ENNReal.ofReal (‖MeasureTheory.fourierMeasure ν ζ‖ ^ 2) ∂volume :=
        Filter.liminf_le_of_frequently_le' (Eventually.of_forall hstep_k).frequently

end CollarAndMollification

/-! ### 3. Dyadic Frequency Decomposition and Oscillatory Box Bounds -/

section DyadicAndOscillatory

private lemma measurable_fourierMeasure_planarCoordMap (μ : Measure Euc3) [IsFiniteMeasure μ] :
    Measurable fun p : Sph3 × Euc2 ↦
      MeasureTheory.fourierMeasure (μ.map (planarCoordMap p.1.1)) p.2 := by
  have heq : (fun p : Sph3 × Euc2 ↦
      MeasureTheory.fourierMeasure (μ.map (planarCoordMap p.1.1)) p.2) =
      fun p : Sph3 × Euc2 ↦ ∫ x : Euc3, Complex.exp (-(2 * Real.pi * Complex.I) *
        ((⟪x, frameV1 p.1.1⟫_ℝ * p.2.ofLp 0 +
          ⟪x, frameV2 p.1.1⟫_ℝ * p.2.ofLp 1 : ℝ) : ℂ)) ∂μ := by
    ext p
    rw [MeasureTheory.fourierMeasure_def, integral_map
      (planarCoordMap p.1.1).continuous.measurable.aemeasurable
      (MeasureTheory.measurable_expChar p.2).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [MeasureTheory.expChar_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, conj_trivial, planarCoordMap_apply_zero, planarCoordMap_apply_one]
  rw [heq]
  have hm1 := measurable_inner_frame
    (measurable_snd : Measurable fun q : (Sph3 × Euc2) × Euc3 ↦ q.2)
    measurable_frameV1 (measurable_fst.comp measurable_fst)
  have hm2 := measurable_inner_frame
    (measurable_snd : Measurable fun q : (Sph3 × Euc2) × Euc3 ↦ q.2)
    measurable_frameV2 (measurable_fst.comp measurable_fst)
  have hz : ∀ i : Fin 2, Measurable fun q : (Sph3 × Euc2) × Euc3 ↦ q.1.2.ofLp i := fun i ↦
    ((EuclideanSpace.proj i).continuous.comp (continuous_snd.comp continuous_fst)).measurable
  exact (Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp ((hm1.mul (hz 0)).add (hm2.mul (hz 1)))).const_mul
      (-(2 * Real.pi * Complex.I)))).stronglyMeasurable.integral_prod_right'.measurable

private lemma fourierMeasure_planarCoordMap_norm_sq_le (μ : Measure Euc3) (v : Sph3)
    (ζ : Euc2) :
    ‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2 ≤
      (μ.real Set.univ) ^ 2 := by
  have h2 : (μ.map (planarCoordMap v.1)).real Set.univ = μ.real Set.univ := by
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply (planarCoordMap v.1).continuous.measurable MeasurableSet.univ,
      preimage_univ]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (h2 ▸ MeasureTheory.norm_fourierMeasure_le (μ.map (planarCoordMap v.1)) ζ) 2

/-- Dyadic frequency decomposition of the dual Fourier energy over $S^2_{+,\epsilon}$, separating
the bounded compact frequency box $B_0$ (finite by `locallyIntegrable_quarticKernel` for
$0 < 3 - s < 3$) from the dyadic shells $B_{j+1} \setminus B_j$. -/
theorem fourier_collar_le_dyadic_sum {s : ℝ} (hs0 : 0 < s) (hs3 : s < 3) (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ] :
    ∃ C₀ : ℝ≥0∞, C₀ < ⊤ ∧
      ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ : EuclideanSpace ℝ (Fin 2),
          quarticKernelENNReal (n := 1) (3 - s) (EuclideanSpace.single 0 (ζ.ofLp 0), ζ.ofLp 1) *
            ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
          ∂volume ∂σ[3] ≤
        C₀ + ENNReal.ofReal ((2 : ℝ) ^ (3 - s)) *
          ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) *
            ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ in planarFreqBox (j + 1),
              ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
            ∂volume ∂σ[3] := by
  have : Nontrivial Euc3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  let e : Euc2 → EuclideanSpace ℝ (Fin 1) × ℝ :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).symm ∘ euc2IsoSpaceTime
  have hmp_e2p : MeasurePreserving e volume volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod
      (U := EuclideanSpace ℝ (Fin 1)) (V := ℝ)).comp euc2IsoSpaceTime.measurePreserving
  have h_emb : MeasurableEmbedding e :=
    ((MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)).symm.measurableEmbedding).comp
      euc2IsoSpaceTime.toHomeomorph.measurableEmbedding
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)) {0} = 0 := by
    have hpre : e ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1) × ℝ)) = {0} := by
      ext x; exact ⟨fun hx ↦ h_emb.injective (by simpa [e] using hx),
        fun hx ↦ by simp [mem_singleton_iff.mp hx, e]⟩
    simpa [hpre] using (hmp_e2p.measure_preimage (s := ({0} : Set (EuclideanSpace ℝ (Fin 1) × ℝ)))
      (measurableSet_singleton 0).nullMeasurableSet).symm
  let I₀ : ℝ≥0∞ := ∫⁻ ζ in planarFreqBox 0, quarticKernelENNReal (n := 1) (3 - s) (e ζ) ∂volume
  have hI₀_lt : I₀ < ⊤ := by
    have hI_eq : I₀ = ∫⁻ w in e '' planarFreqBox 0,
        ENNReal.ofReal (quarticKernel (n := 1) (3 - s) w) ∂volume := by
      rw [show I₀ = ∫⁻ w in e '' planarFreqBox 0, quarticKernelENNReal (n := 1) (3 - s) w ∂volume
        from hmp_e2p.setLIntegral_comp_emb h_emb _ (planarFreqBox 0)]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr hvol0] with w hw
      rw [quarticKernelENNReal_def, quarticKernel_def,
        ENNReal.ofReal_rpow_of_pos (quartic_pos_of_ne_zero (by simpa using hw))]
    rw [hI_eq]
    exact ((locallyIntegrable_quarticKernel (n := 1) (s := 3 - s) (by linarith)
      (by norm_num; linarith)).integrableOn_isCompact
        ((isCompact_planarFreqBox 0).image
          (continuous_ofLp_st1.comp euc2IsoSpaceTime.continuous))).setLIntegral_lt_top
  refine ⟨ENNReal.ofReal ((μ.real Set.univ) ^ 2) * I₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₀_lt, ?_⟩
  let G : Sph3 → Euc2 → ℝ≥0∞ := fun v ζ ↦
    ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
  have hG_meas : Measurable (Function.uncurry G) :=
    ENNReal.measurable_ofReal.comp ((measurable_fourierMeasure_planarCoordMap μ).norm.pow_const 2)
  have hshell_le : ∀ j : ℕ, ∀ ζ ∈ planarFreqBox (j + 1) \ planarFreqBox j,
      quarticKernelENNReal (n := 1) (3 - s) (e ζ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 - s)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) := by
    intro j ζ ⟨_, hnot⟩
    have hnorm0 : ‖EuclideanSpace.single (0 : Fin 1) (ζ.ofLp 0)‖ = |ζ.ofLp 0| := by
      simp [Real.norm_eq_abs]
    have hq_ge : (2 : ℝ) ^ (4 * j) ≤ ‖(e ζ).1‖ ^ 4 + (e ζ).2 ^ 2 := by
      change (2 : ℝ) ^ (4 * j) ≤
        ‖EuclideanSpace.single (0 : Fin 1) (ζ.ofLp 0)‖ ^ 4 + ζ.ofLp 1 ^ 2
      rw [hnorm0]; rw [mem_planarFreqBox_iff, not_and_or, not_le, not_le] at hnot
      rcases hnot with h0 | h1
      · exact (le_of_eq (by ring)).trans (le_add_of_le_of_nonneg
          (pow_le_pow_left₀ (by positivity) h0.le 4) (sq_nonneg _))
      · exact (le_of_eq (by ring)).trans (le_add_of_nonneg_of_le (pow_nonneg (abs_nonneg _) 4)
          ((pow_le_pow_left₀ (by positivity) h1.le 2).trans_eq (sq_abs _)))
    have hq_pos : 0 < ‖(e ζ).1‖ ^ 4 + (e ζ).2 ^ 2 := lt_of_lt_of_le (by positivity) hq_ge
    rw [quarticKernelENNReal_def, ENNReal.ofReal_rpow_of_pos hq_pos]
    refine (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) hq_ge (by linarith))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (3 - s)),
      ← Real.rpow_natCast 2 (4 * j), ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  have hcover : ∀ ζ : Euc2, ζ ∉ planarFreqBox 0 →
      ∃ j : ℕ, ζ ∈ planarFreqBox (j + 1) \ planarFreqBox j := by
    intro ζ h0
    obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt |ζ.ofLp 0| one_lt_two
    obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt |ζ.ofLp 1| one_lt_two
    have hex : ∃ n : ℕ, ζ ∈ planarFreqBox n := ⟨max N₁ N₂, ⟨hN₁.le.trans
      (pow_le_pow_right₀ one_le_two (le_max_left _ _)),
      hN₂.le.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩
    classical
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ h0 (h ▸ Nat.find_spec hex))
    exact ⟨j, by simpa only [hj, Nat.succ_eq_add_one] using Nat.find_spec hex,
      Nat.find_min hex (by omega)⟩
  have hm_ek : Measurable fun ζ : Euc2 ↦ quarticKernelENNReal (n := 1) (3 - s) (e ζ) :=
    (continuous_quarticKernelENNReal_1 (3 - s)).measurable.comp
      (continuous_ofLp_st1.comp euc2IsoSpaceTime.continuous).measurable
  have hv_le : ∀ v : Sph3,
      (∫⁻ ζ : Euc2, quarticKernelENNReal (n := 1) (3 - s) (e ζ) * G v ζ ∂volume) ≤
        ENNReal.ofReal ((μ.real Set.univ) ^ 2) * I₀ + ENNReal.ofReal ((2 : ℝ) ^ (3 - s)) *
          ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) *
            ∫⁻ ζ in planarFreqBox (j + 1), G v ζ ∂volume := by
    intro v
    let term : ℕ → Euc2 → ℝ≥0∞ := fun j ↦ (planarFreqBox (j + 1) \ planarFreqBox j).indicator
      fun ζ ↦ ENNReal.ofReal ((2 : ℝ) ^ (3 - s)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) * G v ζ
    have hm_Gv : Measurable (G v) := hG_meas.comp (measurable_const.prodMk measurable_id)
    have hmj : ∀ j : ℕ, Measurable (term j) := fun j ↦ (hm_Gv.const_mul _).indicator
      ((measurableSet_planarFreqBox (j + 1)).diff (measurableSet_planarFreqBox j))
    calc ∫⁻ ζ : Euc2, quarticKernelENNReal (n := 1) (3 - s) (e ζ) * G v ζ ∂volume
        ≤ ∫⁻ ζ : Euc2, (planarFreqBox 0).indicator (fun ζ ↦
              quarticKernelENNReal (n := 1) (3 - s) (e ζ) *
                ENNReal.ofReal ((μ.real Set.univ) ^ 2)) ζ + ∑' j : ℕ, term j ζ ∂volume :=
          lintegral_mono fun ζ ↦ by
            by_cases h0 : ζ ∈ planarFreqBox 0
            · rw [indicator_of_mem h0]; refine le_add_right ?_; gcongr
              exact ENNReal.ofReal_le_ofReal (fourierMeasure_planarCoordMap_norm_sq_le μ v ζ)
            · obtain ⟨j, hj⟩ := hcover ζ h0
              have hterm : quarticKernelENNReal (n := 1) (3 - s) (e ζ) * G v ζ ≤ term j ζ := by
                dsimp [term]; rw [indicator_of_mem hj]; gcongr; exact hshell_le j ζ hj
              exact le_add_left (hterm.trans (le_tsum (fun k ↦ term k ζ) j))
      _ = (∫⁻ ζ in planarFreqBox 0, quarticKernelENNReal (n := 1) (3 - s) (e ζ) *
              ENNReal.ofReal ((μ.real Set.univ) ^ 2) ∂volume) +
            ∑' j : ℕ, ∫⁻ ζ in planarFreqBox (j + 1) \ planarFreqBox j,
              ENNReal.ofReal ((2 : ℝ) ^ (3 - s)) *
                ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) * G v ζ ∂volume := by
          rw [lintegral_add_left ((hm_ek.mul_const _).indicator (measurableSet_planarFreqBox 0)),
            lintegral_indicator (measurableSet_planarFreqBox 0),
            lintegral_tsum (fun j ↦ (hmj j).aemeasurable)]
          congr 1; exact tsum_congr fun j ↦ lintegral_indicator
            ((measurableSet_planarFreqBox (j + 1)).diff (measurableSet_planarFreqBox j)) _
      _ ≤ ENNReal.ofReal ((μ.real Set.univ) ^ 2) * I₀ + ENNReal.ofReal ((2 : ℝ) ^ (3 - s)) *
            ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) * (3 - s))) *
              ∫⁻ ζ in planarFreqBox (j + 1), G v ζ ∂volume := by
          gcongr
          · rw [lintegral_mul_const (f := fun ζ ↦ quarticKernelENNReal (n := 1) (3 - s) (e ζ))
              _ hm_ek, mul_comm]
          · rw [← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun j ↦ ?_
            rw [lintegral_const_mul (f := G v) _ hm_Gv, mul_assoc]; gcongr; exact Set.sdiff_subset
  have hm_box : ∀ j : ℕ, Measurable fun v : Sph3 ↦
      ∫⁻ ζ in planarFreqBox (j + 1), G v ζ ∂volume := fun j ↦ by
    simp_rw [← lintegral_indicator (measurableSet_planarFreqBox (j + 1))]
    rw [show (fun v : Sph3 ↦ ∫⁻ ζ : Euc2, (planarFreqBox (j + 1)).indicator (G v) ζ ∂volume) =
        fun v ↦ ∫⁻ ζ : Euc2, (Prod.snd ⁻¹' planarFreqBox (j + 1)).indicator (Function.uncurry G)
          (v, ζ) ∂volume from funext fun v ↦ lintegral_congr fun ζ ↦ by
      by_cases h : ζ ∈ planarFreqBox (j + 1) <;> simp [h]]
    exact (hG_meas.indicator ((measurableSet_planarFreqBox (j + 1)).preimage
      measurable_snd)).lintegral_prod_right'
  refine (lintegral_mono fun v ↦ hv_le v).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul _ (Measurable.tsum fun j ↦ (hm_box j).const_mul _),
    lintegral_tsum (fun j ↦ ((hm_box j).const_mul _).aemeasurable)]
  refine (add_le_add_left (mul_le_of_le_one_right zero_le
    ((measure_mono (subset_univ _)).trans_eq measure_univ)) _).trans_eq ?_
  congr 2; exact tsum_congr fun j ↦ lintegral_const_mul (f := fun v ↦
    ∫⁻ ζ in planarFreqBox (j + 1), G v ζ ∂volume) _ (hm_box j)

private lemma norm_integral_Icc_cexp_le {A : ℝ} (hA : 0 < A) (r : ℝ) :
    ‖∫ t in Set.Icc (-A) A, Complex.exp (((2 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * (max A⁻¹ |r|)⁻¹ := by
  by_cases hr : |r| ≤ A⁻¹
  · rw [max_eq_left hr, inv_inv]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [Complex.norm_exp_ofReal_mul_I]
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]; ring
  · have hr_lt : A⁻¹ < |r| := lt_of_not_ge hr
    have hr_pos : 0 < |r| := (inv_pos.mpr hA).trans hr_lt
    have hr0 : r ≠ 0 := abs_pos.mp hr_pos
    rw [max_eq_right hr_lt.le]
    let c : ℂ := ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hr0)) Complex.I_ne_zero
    have hint_eq : (∫ t in Set.Icc (-A) A,
        Complex.exp (((2 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)) =
        (Complex.exp (c * A) - Complex.exp (c * (-A))) / c := by
      rw [show (fun t : ℝ ↦ Complex.exp (((2 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)) =
          fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) from
          funext fun t ↦ by dsimp [c]; congr 1; push_cast; ring,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -A ≤ A),
        integral_exp_mul_complex hc]
      simp
    have hnorm_c : ‖c‖ = 2 * Real.pi * |r| := by
      dsimp [c]; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hnorm_num : ‖Complex.exp (c * A) - Complex.exp (c * (-A))‖ ≤ 2 := by
      have h1 : ‖Complex.exp (c * A)‖ = 1 := by
        rw [show c * (A : ℂ) = ((2 * Real.pi * r * A : ℝ) : ℂ) * Complex.I by
          dsimp [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (c * -(A : ℂ))‖ = 1 := by
        rw [show c * -(A : ℂ) = ((2 * Real.pi * r * (-A) : ℝ) : ℂ) * Complex.I by
          dsimp [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      exact (norm_sub_le _ _).trans_eq (by rw [h1, h2]; norm_num)
    rw [hint_eq, norm_div, hnorm_c]
    calc ‖Complex.exp (c * A) - Complex.exp (c * (-A))‖ / (2 * Real.pi * |r|)
        ≤ 2 / (2 * Real.pi * |r|) := div_le_div_of_nonneg_right hnorm_num (by positivity)
      _ ≤ 2 / |r| := div_le_div_of_nonneg_left zero_le_two hr_pos (by nlinarith [Real.two_le_pi])
      _ = 2 * |r|⁻¹ := div_eq_mul_inv _ _

/-- Oscillatory integral bound over the anisotropic frequency box `planarFreqBox j`. -/
theorem norm_integral_planarFreqBox_le (j : ℕ) (z : EuclideanSpace ℝ (Fin 3))
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖∫ ζ in planarFreqBox j,
        Complex.exp (2 * Real.pi * ⟪planarCoordMap v.1 z, ζ⟫_ℝ * Complex.I)‖ ≤
      4 * (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ *
        (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹ := by
  let e : ℝ × ℝ ≃ᵐ Euc2 := (MeasurableEquiv.finTwoArrow).symm.trans (MeasurableEquiv.toLp 2 _)
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 2)).comp
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  let A₁ : ℝ := (2 : ℝ) ^ j; let A₂ : ℝ := (2 : ℝ) ^ (2 * j)
  let r₁ : ℝ := ⟪z, frameV1 v.1⟫_ℝ; let r₂ : ℝ := ⟪z, frameV2 v.1⟫_ℝ
  have hpre : e ⁻¹' planarFreqBox j = Set.Icc (-A₁) A₁ ×ˢ Set.Icc (-A₂) A₂ := by
    ext ⟨t₁, t₂⟩; simp only [mem_preimage, mem_planarFreqBox_iff, mem_prod, mem_Icc, abs_le]
    change (-A₁ ≤ t₁ ∧ t₁ ≤ A₁) ∧ (-A₂ ≤ t₂ ∧ t₂ ≤ A₂) ↔ _; tauto
  have hint_eq : (∫ ζ in planarFreqBox j,
      Complex.exp (2 * Real.pi * ⟪planarCoordMap v.1 z, ζ⟫_ℝ * Complex.I)) =
      (∫ t₁ in Set.Icc (-A₁) A₁,
        Complex.exp (((2 * Real.pi * r₁ * t₁ : ℝ) : ℂ) * Complex.I)) *
      (∫ t₂ in Set.Icc (-A₂) A₂,
        Complex.exp (((2 * Real.pi * r₂ * t₂ : ℝ) : ℂ) * Complex.I)) := by
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (planarFreqBox j), hpre]
    have heq_prod : (fun p : ℝ × ℝ ↦
        Complex.exp (2 * Real.pi * ⟪planarCoordMap v.1 z, e p⟫_ℝ * Complex.I)) =
        fun p ↦ Complex.exp (((2 * Real.pi * r₁ * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * r₂ * p.2 : ℝ) : ℂ) * Complex.I) := by
      ext ⟨t₁, t₂⟩
      have he0 : (e (t₁, t₂)).ofLp 0 = t₁ := rfl; have he1 : (e (t₁, t₂)).ofLp 1 = t₂ := rfl
      rw [← Complex.exp_add, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, planarCoordMap_apply_zero,
        planarCoordMap_apply_one, he0, he1]
      congr 1; push_cast; ring
    rw [heq_prod, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
      (f := fun t₁ : ℝ ↦ Complex.exp (((2 * Real.pi * r₁ * t₁ : ℝ) : ℂ) * Complex.I))
      (g := fun t₂ : ℝ ↦ Complex.exp (((2 * Real.pi * r₂ * t₂ : ℝ) : ℂ) * Complex.I))]
  rw [hint_eq, norm_mul]
  have h1 := norm_integral_Icc_cexp_le (by dsimp [A₁]; positivity : 0 < A₁) r₁
  have h2 := norm_integral_Icc_cexp_le (by dsimp [A₂]; positivity : 0 < A₂) r₂
  rw [show A₁⁻¹ = (2 : ℝ) ^ (-(j : ℤ)) by simp [A₁, zpow_neg]] at h1
  rw [show A₂⁻¹ = (2 : ℝ) ^ (-(2 * j : ℤ)) by simp [A₂, zpow_neg]; norm_cast] at h2
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

private def oscBoxBound (j : ℕ) (z : Euc3) (v : Sph3) : ℝ :=
  (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪z, frameV1 v.1⟫_ℝ|)⁻¹ *
    (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪z, frameV2 v.1⟫_ℝ|)⁻¹

private lemma oscBoxBound_nonneg_le (j : ℕ) (z : Euc3) (v : Sph3) :
    0 ≤ oscBoxBound j z v ∧ oscBoxBound j z v ≤ (2 : ℝ) ^ (3 * j) :=
  ⟨mul_nonneg (inv_nonneg.mpr (le_max_of_le_left (by positivity)))
      (inv_nonneg.mpr (le_max_of_le_left (by positivity))),
    (mul_le_mul
      ((inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq
        (show ((2 : ℝ) ^ (-(j : ℤ)))⁻¹ = (2 : ℝ) ^ j by simp [zpow_neg]))
      ((inv_anti₀ (by positivity) (le_max_left _ _)).trans_eq
        (show ((2 : ℝ) ^ (-(2 * j : ℤ)))⁻¹ = (2 : ℝ) ^ (2 * j) by simp [zpow_neg]; norm_cast))
      (inv_nonneg.mpr (le_max_of_le_left (by positivity))) (by positivity)).trans_eq (by ring)⟩

private lemma measurable_oscBoxBound {α : Type*} [MeasurableSpace α] (j : ℕ) {z : α → Euc3}
    {v : α → Sph3} (hz : Measurable z) (hv : Measurable v) :
    Measurable fun p ↦ oscBoxBound j (z p) (v p) :=
  ((measurable_const.max (continuous_abs.measurable.comp
      (measurable_inner_frame hz measurable_frameV1 hv))).inv).mul
    ((measurable_const.max (continuous_abs.measurable.comp
      (measurable_inner_frame hz measurable_frameV2 hv))).inv)

private lemma integrable_oscBoxBound (j : ℕ) (z : Euc3) (ν : Measure Sph3) [IsFiniteMeasure ν] :
    Integrable (fun v : Sph3 ↦ oscBoxBound j z v) ν :=
  Integrable.of_bound
    (measurable_oscBoxBound j measurable_const measurable_id).aestronglyMeasurable
    ((2 : ℝ) ^ (3 * j)) (ae_of_all _ fun v ↦ by
      simpa only [Real.norm_of_nonneg (oscBoxBound_nonneg_le j z v).1] using
        (oscBoxBound_nonneg_le j z v).2)

private lemma integral_oscBoxBound_le (j : ℕ) (ε : ℝ) (z : Euc3) :
    ∫ v in planarSphereCollar ε, oscBoxBound j z v ∂σ[3] ≤ (2 : ℝ) ^ (3 * j) := by
  have : Nontrivial Euc3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  refine (integral_mono (integrable_oscBoxBound j z _) (integrable_const _) fun v ↦
    (oscBoxBound_nonneg_le j z v).2).trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  exact mul_le_of_le_one_left (by positivity) (ENNReal.toReal_le_of_le_ofReal zero_le_one
    ((measure_mono (subset_univ _)).trans_eq (by rw [measure_univ, ENNReal.ofReal_one])))

/-- Fubini swap and oscillatory frequency-box integral bound over $S^2_{+,\epsilon} \times
B_j$ in terms of the pairwise spatial integral over $\mu \times \mu$. -/
theorem lintegral_planarSphereCollar_planarFreqBox_le (j : ℕ) (ε : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ] :
    ∫⁻ v in planarSphereCollar ε, ∫⁻ ζ in planarFreqBox j,
        ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
        ∂volume ∂σ[3] ≤
      ∫⁻ p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (4 * ∫ v in planarSphereCollar ε,
          (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪p.1 - p.2, frameV1 v.1⟫_ℝ|)⁻¹ *
            (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪p.1 - p.2, frameV2 v.1⟫_ℝ|)⁻¹ ∂σ[3])
        ∂(μ.prod μ) := by
  have : Nontrivial Euc3 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  let σS : Measure Sph3 := (σ[3]).restrict (planarSphereCollar ε)
  let νB : Measure Euc2 := (volume : Measure Euc2).restrict (planarFreqBox j)
  have : IsFiniteMeasure σS := inferInstance
  have : IsFiniteMeasure νB := ⟨by simpa [νB] using (isCompact_planarFreqBox j).measure_lt_top⟩
  let μ2 : Measure (Euc3 × Euc3) := μ.prod μ
  let F : (Sph3 × Euc2) × (Euc3 × Euc3) → ℂ := fun qp ↦
    Complex.exp (2 * Real.pi * ⟪planarCoordMap qp.1.1.1 (qp.2.1 - qp.2.2), qp.1.2⟫_ℝ * Complex.I)
  have hF_meas : Measurable F := by
    have heq : F = fun qp : (Sph3 × Euc2) × (Euc3 × Euc3) ↦
        Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I *
          ((⟪qp.2.1 - qp.2.2, frameV1 qp.1.1.1⟫_ℝ * qp.1.2.ofLp 0 +
            ⟪qp.2.1 - qp.2.2, frameV2 qp.1.1.1⟫_ℝ * qp.1.2.ofLp 1 : ℝ) : ℂ)) := by
      ext qp; dsimp only [F]; rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, planarCoordMap_apply_zero,
        planarCoordMap_apply_one]
      congr 1; push_cast; ring
    rw [heq]
    have hdiff : Measurable fun qp : (Sph3 × Euc2) × (Euc3 × Euc3) ↦ qp.2.1 - qp.2.2 :=
      (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)
    have hm1 :=
      measurable_inner_frame hdiff measurable_frameV1 (measurable_fst.comp measurable_fst)
    have hm2 :=
      measurable_inner_frame hdiff measurable_frameV2 (measurable_fst.comp measurable_fst)
    have hz : ∀ i : Fin 2, Measurable fun qp : (Sph3 × Euc2) × (Euc3 × Euc3) ↦ qp.1.2.ofLp i :=
      fun i ↦ ((EuclideanSpace.proj i).continuous.comp
        (continuous_snd.comp continuous_fst)).measurable
    exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      ((hm1.mul (hz 0)).add (hm2.mul (hz 1)))).const_mul _)
  have hF_norm : ∀ qp, ‖F qp‖ = 1 := fun qp ↦ by
    dsimp [F]
    rw [show (2 : ℂ) * Real.pi * ↑⟪planarCoordMap qp.1.1.1 (qp.2.1 - qp.2.2), qp.1.2⟫_ℝ *
        Complex.I = ((2 * Real.pi * ⟪planarCoordMap qp.1.1.1 (qp.2.1 - qp.2.2), qp.1.2⟫_ℝ : ℝ) :
          ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hF_int : Integrable F ((σS.prod νB).prod μ2) :=
    (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun qp ↦ (hF_norm qp).le)
  let G_sq : Sph3 × Euc2 → ℝ := fun q ↦
    ‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap q.1.1)) q.2‖ ^ 2
  have hG_meas : Measurable G_sq := (measurable_fourierMeasure_planarCoordMap μ).norm.pow_const 2
  have hG_int : Integrable G_sq (σS.prod νB) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable ((μ.real Set.univ) ^ 2)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact fourierMeasure_planarCoordMap_norm_sq_le μ q.1 q.2)
  have hlhs_eq : (∫⁻ v in planarSphereCollar ε, ∫⁻ ζ in planarFreqBox j,
      ENNReal.ofReal (‖MeasureTheory.fourierMeasure (μ.map (planarCoordMap v.1)) ζ‖ ^ 2)
      ∂volume ∂σ[3]) = ENNReal.ofReal (∫ q : Sph3 × Euc2, G_sq q ∂(σS.prod νB)) := by
    change (∫⁻ v : Sph3, ∫⁻ ζ : Euc2, ENNReal.ofReal (G_sq (v, ζ)) ∂νB ∂σS) = _
    rw [← lintegral_prod (fun q : Sph3 × Euc2 ↦ ENNReal.ofReal (G_sq q))
        (ENNReal.measurable_ofReal.comp hG_meas).aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  let rhs : Euc3 × Euc3 → ℝ := fun p ↦ 4 * ∫ v in planarSphereCollar ε,
    oscBoxBound j (p.1 - p.2) v ∂σ[3]
  have hg_meas : Measurable fun pv : (Euc3 × Euc3) × Sph3 ↦
      oscBoxBound j (pv.1.1 - pv.1.2) pv.2 := measurable_oscBoxBound j
    ((measurable_fst.sub measurable_snd).comp measurable_fst) measurable_snd
  have hrhs_int : Integrable rhs μ2 :=
    Integrable.of_bound (measurable_const.mul
      hg_meas.stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
      (4 * (2 : ℝ) ^ (3 * j)) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num)
          (integral_nonneg fun v ↦ (oscBoxBound_nonneg_le j (p.1 - p.2) v).1))]
        exact mul_le_mul_of_nonneg_left (integral_oscBoxBound_le j ε (p.1 - p.2)) (by norm_num))
  have hpt_p : ∀ p : Euc3 × Euc3,
      (∫ q : Sph3 × Euc2, F (q, p) ∂(σS.prod νB)).re ≤ rhs p := fun p ↦ by
    have hFq_int : Integrable (fun q : Sph3 × Euc2 ↦ F (q, p)) (σS.prod νB) :=
      (integrable_const (1 : ℝ)).mono'
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun q ↦ (hF_norm (q, p)).le)
    calc (∫ q : Sph3 × Euc2, F (q, p) ∂(σS.prod νB)).re
        ≤ ‖∫ q : Sph3 × Euc2, F (q, p) ∂(σS.prod νB)‖ := Complex.re_le_norm _
      _ = ‖∫ v : Sph3, ∫ ζ in planarFreqBox j, F ((v, ζ), p) ∂volume ∂σS‖ := by
          rw [integral_prod _ hFq_int]
      _ ≤ ∫ v : Sph3, ‖∫ ζ in planarFreqBox j, F ((v, ζ), p) ∂volume‖ ∂σS :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : Sph3, 4 * oscBoxBound j (p.1 - p.2) v ∂σS := by
          refine integral_mono hFq_int.integral_prod_left.norm
            ((integrable_oscBoxBound j (p.1 - p.2) σS).const_mul 4) fun v ↦ ?_
          simpa [F, oscBoxBound, mul_assoc] using norm_integral_planarFreqBox_le j (p.1 - p.2) v
      _ = rhs p := integral_const_mul 4 _
  have hreal_le : ∫ q : Sph3 × Euc2, G_sq q ∂(σS.prod νB) ≤ ∫ p : Euc3 × Euc3, rhs p ∂μ2 := by
    have h1 : ((∫ q : Sph3 × Euc2, G_sq q ∂(σS.prod νB) : ℝ) : ℂ) =
        ∫ p : Euc3 × Euc3, ∫ q : Sph3 × Euc2, F (q, p) ∂(σS.prod νB) ∂μ2 := by
      rw [← integral_complex_ofReal]; dsimp only [G_sq]
      simp_rw [fun q : Sph3 × Euc2 ↦ norm_sq_fourierMeasure_map_eq μ (planarCoordMap q.1.1) q.2]
      exact integral_integral_swap hF_int
    have h2 : ∫ q : Sph3 × Euc2, G_sq q ∂(σS.prod νB) =
        ∫ p : Euc3 × Euc3, (∫ q : Sph3 × Euc2, F (q, p) ∂(σS.prod νB)).re ∂μ2 := by
      have hre := congrArg Complex.re h1
      rwa [Complex.ofReal_re, ← RCLike.re_to_complex,
        ← integral_re hF_int.integral_prod_right] at hre
    exact h2 ▸ integral_mono hF_int.integral_prod_right.re hrhs_int hpt_p
  rw [hlhs_eq]
  refine (ENNReal.ofReal_le_ofReal hreal_le).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall fun p ↦
    mul_nonneg (by norm_num) (integral_nonneg fun v ↦ (oscBoxBound_nonneg_le j (p.1 - p.2) v).1))]
  rfl

/-- Small-parabolic-scale integral bound over $\{p \in \mathbb{R}^3 \times \mathbb{R}^3 :
d(p_1, p_2) < 2^{-j}\}$ under `parabolicGrowth α μ ≤ 1`. -/
theorem lintegral_planarSphereCollar_small_parabolic_le (j : ℕ) (ε : ℝ) {α : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure μ]
    (hgrowth : parabolicGrowth α μ ≤ 1) :
    ∫⁻ p in {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        parabolicNorm (p.1 - p.2) < (2 : ℝ) ^ (-(j : ℤ))},
        ENNReal.ofReal (4 * ∫ v in planarSphereCollar ε,
          (max ((2 : ℝ) ^ (-(j : ℤ))) |⟪p.1 - p.2, frameV1 v.1⟫_ℝ|)⁻¹ *
            (max ((2 : ℝ) ^ (-(2 * j : ℤ))) |⟪p.1 - p.2, frameV2 v.1⟫_ℝ|)⁻¹ ∂σ[3])
        ∂(μ.prod μ) ≤
      ENNReal.ofReal (4 * μ.real Set.univ * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
  let S : Set (Euc3 × Euc3) := {p | parabolicNorm (p.1 - p.2) < (2 : ℝ) ^ (-(j : ℤ))}
  have hS : MeasurableSet S := (isOpen_lt ((continuous_parabolicNorm 2).comp
    (continuous_fst.sub continuous_snd)) continuous_const).measurableSet
  have hS_meas_le : (μ.prod μ) S ≤
      ENNReal.ofReal (μ.real Set.univ * (2 : ℝ) ^ (-(j : ℝ) * α)) := by
    rw [Measure.prod_apply hS]
    have hpre : ∀ x : Euc3, Prod.mk x ⁻¹' S = parabolicBall x ((2 : ℝ) ^ (-(j : ℤ))) := fun x ↦ by
      ext y; simp only [mem_preimage, mem_ofPred_eq, S, mem_parabolicBall_iff]
      rw [← parabolicNorm_neg (y - x), neg_sub]
    simp_rw [hpre]
    have hinner_le : ∀ x : Euc3,
        μ (parabolicBall x ((2 : ℝ) ^ (-(j : ℤ)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) :=
      fun x ↦ (measure_parabolicBall_le_parabolicGrowth (s := α) μ x (by positivity)).trans (by
        refine (mul_le_mul_left hgrowth _).trans_eq ?_
        rw [one_mul]; congr 1
        rw [← Real.rpow_intCast 2 (-(j : ℤ)), ← Real.rpow_mul two_pos.le]; simp)
    calc ∫⁻ x : Euc3, μ (parabolicBall x ((2 : ℝ) ^ (-(j : ℤ)))) ∂μ
        ≤ ∫⁻ _x : Euc3, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) ∂μ :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal (μ.real Set.univ * (2 : ℝ) ^ (-(j : ℝ) * α)) := by
          rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
            ← Measure.real_def, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  calc ∫⁻ p in S, ENNReal.ofReal (4 * ∫ v in planarSphereCollar ε,
          oscBoxBound j (p.1 - p.2) v ∂σ[3]) ∂(μ.prod μ)
      ≤ ∫⁻ _p in S, ENNReal.ofReal (4 * (2 : ℝ) ^ (3 * j)) ∂(μ.prod μ) :=
        lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (integral_oscBoxBound_le j ε (p.1 - p.2)) (by norm_num))
    _ = ENNReal.ofReal (4 * (2 : ℝ) ^ (3 * j)) * (μ.prod μ) S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ (3 * j)) *
          ENNReal.ofReal (μ.real Set.univ * (2 : ℝ) ^ (-(j : ℝ) * α)) := by gcongr
    _ = ENNReal.ofReal (4 * μ.real Set.univ * (2 : ℝ) ^ ((j : ℝ) * (3 - α))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow : (2 : ℝ) ^ (3 * j) * (2 : ℝ) ^ (-(j : ℝ) * α) =
            (2 : ℝ) ^ ((j : ℝ) * (3 - α)) := by
          rw [← Real.rpow_natCast 2 (3 * j), ← Real.rpow_add two_pos]; congr 1; push_cast; ring
        rw [← hpow]; ring

end DyadicAndOscillatory

end Papers.arxiv_2606_27191
