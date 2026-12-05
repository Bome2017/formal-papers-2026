module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "Two-Sided Bounds for Entropic
   Optimal Transport via a Rate-Distortion Integral", arXiv:2604.14061 (v1),
   https://arxiv.org/abs/2604.14061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.14061/README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import Papers.arxiv_2604_14061.OptimalTransport
public import Papers.arxiv_2604_14061.RateDistortion

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import PaperLib.Probability.GenericChaining.DualSudakov
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Papers.arxiv_2604_14061.CycleRounding
import Papers.arxiv_2604_14061.Lifting
import Papers.arxiv_2604_14061.TypeClassBounds
import Papers.arxiv_2604_14061.WassersteinApprox
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Dudley Metric Entropy Upper Bound for Information-Constrained Optimal Transport

This module formalizes eq. `\eqref{e15}` (`[Theorem 2]{liu2025simple}`) of Jingbo Liu,
*Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`), proving:

* `gaussianWidthFinset_le_twelve_mul_dudleyEntropyIntegral`: unconditional finite Dudley metric
  entropy bound $\mathbb{E}[\max_{t \in A} \langle t, G \rangle] \le 12 \int_0^D
  \sqrt{\log N(\varepsilon, A)} \, d\varepsilon$ via
  `DualSudakov.hasSubgaussianMGF_inner_stdGaussian` and
  `Chaining.integral_sup'_sub_le_dudleyEntropyIntegral`.
* `infoConstrainedOT_le_mul_integral_param`: parametric Dudley upper bound
  ${\sf w}(\gamma, \mu, R) \le 2 K \int_0^\infty \sqrt{R \wedge i_\mu(\sigma)} \, d\sigma$
  for any universal finite-dimensional Dudley constant $K > 0$.
* `infoConstrainedOT_le_mul_integral`: unconditional constant-$24$ Dudley upper bound
  ${\sf w}(\gamma, \mu, R) \le 24 \int_0^\infty \sqrt{R \wedge i_\mu(\sigma)} \, d\sigma$.

## Main declarations

* `Papers.«arxiv-2604.14061».gaussianWidthFinset_le_twelve_mul_dudleyEntropyIntegral`
* `Papers.«arxiv-2604.14061».infoConstrainedOT_le_mul_integral_param`
* `Papers.«arxiv-2604.14061».infoConstrainedOT_le_mul_integral`

## Source correspondence

* `ISIT2026.tex`, Section III (lines 301–310, eq. `\eqref{e15}`,
  `[Theorem 2]{liu2025simple}`): `infoConstrainedOT_le_mul_integral_param`,
  `infoConstrainedOT_le_mul_integral`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

universe u

namespace Papers.arxiv_2604_14061

section GaussianWidthDudley

/-- **Unconditional finite Dudley metric entropy bound**: for any finite subset `A` of a
finite-dimensional Borel real inner product space `F` with pairwise distances `≤ D`,
`gaussianWidthFinset A ≤ 12 * dudleyEntropyIntegral D (A : Set F)`. -/
theorem gaussianWidthFinset_le_twelve_mul_dudleyEntropyIntegral
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (A : Finset F) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ A, ∀ t ∈ A, dist s t ≤ D) :
    ProbabilityTheory.gaussianWidthFinset A ≤
      12 * ProbabilityTheory.dudleyEntropyIntegral D (A : Set F) := by
  by_cases hA : A.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hA
    let X : F → F → ℝ := fun t g ↦ ⟪t, g⟫
    have hX : ProbabilityTheory.IsSubgaussianIncrementProcess X 1
        (ProbabilityTheory.stdGaussian F) := by
      refine ⟨fun t ↦ (continuous_const.inner continuous_id).measurable, fun t s ↦ ?_⟩
      have hpar : ((1 : ℝ≥0) * nndist t s) ^ 2 = ‖t - s‖₊ ^ 2 := by
        simp [nnDist_eq_nnNorm]
      exact (hpar ▸ ProbabilityTheory.hasSubgaussianMGF_inner_stdGaussian (t - s)).congr
        (ae_of_all _ fun g ↦ inner_sub_left t s g)
    have hbd := hX.integral_sup'_sub_le_dudleyEntropyIntegral ⟨t₀, ht₀⟩ ht₀ hD hdiam
    simp only [NNReal.coe_one, mul_one] at hbd
    have heq : ∫ g, A.sup' ⟨t₀, ht₀⟩ (fun t ↦ X t g - X t₀ g) ∂ProbabilityTheory.stdGaussian F =
        ProbabilityTheory.gaussianWidthFinset A := by
      rw [← ProbabilityTheory.gaussianWidthFinset_shift A t₀ ⟨t₀, ht₀⟩]
      refine integral_congr_ae (ae_of_all _ fun g ↦ Finset.sup'_congr ⟨t₀, ht₀⟩ rfl ?_)
      intro t _
      exact (inner_sub_left t t₀ g).symm
    exact heq ▸ hbd
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

end GaussianWidthDudley

section L2GaussianCouplingAndRescaling

private lemma pi_stdGaussian_map_toLp {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E).map
        (WithLp.toLp 2 : (Fin N → E) → PiLp 2 (fun _ : Fin N ↦ E)) =
      ProbabilityTheory.stdGaussian (PiLp 2 (fun _ : Fin N ↦ E)) := by
  let F := PiLp 2 (fun _ : Fin N ↦ E)
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E).map
        (WithLp.toLp 2 : (Fin N → E) → F)) :=
    ⟨by
      rw [Measure.map_apply (WithLp.measurable_toLp 2 (Fin N → E)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (E := F) (funext fun t ↦ ?_)
  rw [MeasureTheory.charFun_pi, ProbabilityTheory.charFun_stdGaussian]
  simp_rw [ProbabilityTheory.charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have hnorm : (‖t‖ : ℂ) ^ 2 = ∑ i : Fin N, (‖t.ofLp i‖ : ℂ) ^ 2 := by
    exact_mod_cast PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ E) t
  rw [hnorm, ← Finset.sum_neg_distrib, Finset.sum_div]

private def dudleyCoveredIntegrand {F : Type*} [PseudoMetricSpace F] (R : ℝ) (N : ℕ)
    (C : Finset F) (σ : ℝ) : ℝ :=
  √((N : ℝ)⁻¹ * Real.log
    ((min (Nat.floor (Real.exp ((N : ℝ) * R)))
      (Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt N * (σ / 2)))
        (C : Set F)).toNat : ℕ) : ℝ))

private lemma sqrt_inv_mul_log_mono (N : ℕ) :
    Monotone (fun n : ℕ ↦ √((N : ℝ)⁻¹ * Real.log (n : ℝ))) := fun m n hmn ↦ by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero, mul_zero, Real.sqrt_zero]
    exact Real.sqrt_nonneg _
  · refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by positivity))
    · exact_mod_cast hm
    · exact_mod_cast hmn

private lemma dudleyCoveredIntegrand_nonneg {F : Type*} [PseudoMetricSpace F] (R : ℝ) (N : ℕ)
    (C : Finset F) (σ : ℝ) : 0 ≤ dudleyCoveredIntegrand R N C σ :=
  Real.sqrt_nonneg _

private lemma dudleyCoveredIntegrand_le_sqrt {F : Type*} [PseudoMetricSpace F] {R : ℝ} (hR : 0 ≤ R)
    {N : ℕ} (hN : 0 < N) (C : Finset F) (σ : ℝ) :
    dudleyCoveredIntegrand R N C σ ≤ Real.sqrt R := by
  refine Real.sqrt_le_sqrt ?_
  set m : ℕ := min (Nat.floor (Real.exp ((N : ℝ) * R)))
    (Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt N * (σ / 2))) (C : Set F)).toNat
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [hm0, hR]
  · have hm_le : (m : ℝ) ≤ Real.exp ((N : ℝ) * R) :=
      (Nat.le_floor_iff (Real.exp_nonneg _)).mp (min_le_left _ _)
    have hlog : Real.log (m : ℝ) ≤ (N : ℝ) * R :=
      (Real.log_le_log (by exact_mod_cast hm_pos) hm_le).trans_eq (Real.log_exp _)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hNpos.le)).trans_eq
      (inv_mul_cancel_left₀ hNpos.ne' R)

private lemma antitone_dudleyCoveredIntegrand {F : Type*} [PseudoMetricSpace F] (R : ℝ) (N : ℕ)
    (C : Finset F) : Antitone (dudleyCoveredIntegrand R N C) := by
  intro σ₁ σ₂ hσ
  refine sqrt_inv_mul_log_mono N (min_le_min_left _ ?_)
  refine ENat.toNat_le_toNat (Metric.externalCoveringNumber_anti (Real.toNNReal_mono ?_)) ?_
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hσ zero_le_two) (Real.sqrt_nonneg _)
  · exact ((Metric.externalCoveringNumber_le_encard_self (C : Set F)).trans_lt
      (Set.encard_lt_top_iff.mpr C.finite_toSet)).ne

private lemma integrableOn_dudleyCoveredIntegrand {F : Type*} [PseudoMetricSpace F] {R : ℝ}
    (hR : 0 ≤ R) {N : ℕ} (hN : 0 < N) (C : Finset F) (D : ℝ) :
    IntegrableOn (dudleyCoveredIntegrand R N C) (Set.Ioc 0 D) := by
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    (antitone_dudleyCoveredIntegrand R N C).measurable.aestronglyMeasurable (M := Real.sqrt R) ?_
  exact ae_of_all _ fun σ ↦ by
    rw [Real.norm_of_nonneg (dudleyCoveredIntegrand_nonneg R N C σ)]
    exact dudleyCoveredIntegrand_le_sqrt hR hN C σ

private lemma inv_mul_dudleyEntropyIntegral_le {F : Type*} [PseudoMetricSpace F] {R : ℝ}
    (hR : 0 ≤ R) {N : ℕ} (hN : 0 < N) {A C : Finset F} (hAC : A ⊆ C)
    (hcard : A.card ≤ Nat.floor (Real.exp ((N : ℝ) * R))) {D : ℝ} (hD : 0 ≤ D) :
    (N : ℝ)⁻¹ * ProbabilityTheory.dudleyEntropyIntegral (Real.sqrt N * D) (A : Set F) ≤
      ∫ σ in Set.Ioc 0 D, dudleyCoveredIntegrand R N C σ := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  let f : ℝ → ℝ := fun ε ↦
    √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) (A : Set F)).toNat : ℝ))
  have hch : Real.sqrt N * ∫ σ in (0 : ℝ)..D, f (Real.sqrt N * σ) =
      ∫ ε in (0 : ℝ)..Real.sqrt N * D, f ε := by
    simp [intervalIntegral.mul_integral_comp_mul_left]
  rw [ProbabilityTheory.dudleyEntropyIntegral_eq_intervalIntegral (by positivity), ← hch,
    intervalIntegral.integral_of_le hD, ← mul_assoc, ← integral_const_mul]
  have hpre : (N : ℝ)⁻¹ * Real.sqrt N = (Real.sqrt N)⁻¹ := by
    nth_rw 1 [← Real.mul_self_sqrt hNpos.le]; field_simp [hsqN.ne']
  have heq : (fun σ ↦ ((N : ℝ)⁻¹ * Real.sqrt N) * f (Real.sqrt N * σ)) =
      fun σ ↦ √((N : ℝ)⁻¹ * Real.log ((Metric.coveringNumber
        (Real.toNNReal (Real.sqrt N * σ)) (A : Set F)).toNat : ℝ)) := by
    funext σ; rw [hpre, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hNpos.le)]
  rw [heq]
  have hint_L : IntegrableOn (fun σ ↦ √((N : ℝ)⁻¹ *
      Real.log ((Metric.coveringNumber (Real.toNNReal (Real.sqrt N * σ)) (A : Set F)).toNat : ℝ)))
      (Set.Ioc 0 D) := by
    have hL_int := ProbabilityTheory.integrableOn_dudleyEntropyIntegrand_of_finite A.finite_toSet
      (Real.sqrt N * D)
    have hcomp := (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hL_int
    rw [← MeasureTheory.integrable_comp_mul_left_iff _ hsqN.ne'] at hcomp
    have hpre_eq : (fun σ : ℝ ↦
        (Set.Ioc 0 (Real.sqrt N * D)).indicator f (Real.sqrt N * σ)) =
        (Set.Ioc 0 D).indicator (fun σ ↦ f (Real.sqrt N * σ)) := by
      ext σ; by_cases hσ : σ ∈ Set.Ioc 0 D
      · simp [hσ, mul_pos hsqN hσ.1, mul_le_mul_of_nonneg_left hσ.2 hsqN.le]
      · have h1 : Real.sqrt N * σ ∉ Set.Ioc 0 (Real.sqrt N * D) := fun ⟨a, b⟩ ↦ hσ
          ⟨(mul_pos_iff_of_pos_left hsqN).mp a, (mul_le_mul_iff_of_pos_left hsqN).mp b⟩
        simp [hσ, h1]
    rw [hpre_eq, MeasureTheory.integrable_indicator_iff measurableSet_Ioc] at hcomp
    rw [← heq]; exact hcomp.const_mul ((N : ℝ)⁻¹ * Real.sqrt N)
  refine setIntegral_mono_on hint_L (integrableOn_dudleyCoveredIntegrand hR hN C D)
    measurableSet_Ioc fun σ hσ ↦ ?_
  refine sqrt_inv_mul_log_mono N (le_min ?_ ?_)
  · refine (ENat.toNat_le_toNat (Metric.coveringNumber_le_encard_self (A : Set F)) ?_).trans ?_
    · exact (Set.encard_lt_top_iff.mpr A.finite_toSet).ne
    · simpa [Set.encard_coe_eq_coe_finsetCard] using hcard
  · have hrad : 2 * Real.toNNReal (Real.sqrt N * (σ / 2)) = Real.toNNReal (Real.sqrt N * σ) := by
      ext
      have hnn : 0 ≤ Real.sqrt N * (σ / 2) := mul_nonneg hsqN.le (div_nonneg hσ.1.le zero_le_two)
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hnn,
        Real.coe_toNNReal _ (mul_nonneg hsqN.le hσ.1.le)]
      ring
    refine ENat.toNat_le_toNat ?_ ?_
    · rw [← hrad]
      exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans
        (Metric.externalCoveringNumber_mono_set (Finset.coe_subset.mpr hAC))
    · exact ((Metric.externalCoveringNumber_le_encard_self (C : Set F)).trans_lt
        (Set.encard_lt_top_iff.mpr C.finite_toSet)).ne

private lemma inv_mul_gaussianWidthFinset_image_toLp
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {N L : ℕ} [Nonempty (Fin L)]
    [DecidableEq (PiLp 2 (fun _ : Fin N ↦ E))]
    (ω : Fin L → (Fin N → E)) :
    (N : ℝ)⁻¹ * ProbabilityTheory.gaussianWidthFinset
        (Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j))) =
      ∫ y : Fin N → E,
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y (ω j))
        ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) := by
  let F := PiLp 2 (fun _ : Fin N ↦ E)
  let A : Finset F := Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
  have hA_ne : A.Nonempty := Finset.univ_nonempty.image _
  rw [ProbabilityTheory.gaussianWidthFinset_of_nonempty hA_ne, ← pi_stdGaussian_map_toLp N]
  have hf_meas : Measurable (fun g : F ↦ A.sup' hA_ne (fun t ↦ ⟪t, g⟫)) := by
    let G : F → F → ℝ := fun t g ↦ ⟪t, g⟫
    have hc : Continuous (A.sup' hA_ne G) :=
      Continuous.finset_sup' hA_ne fun t _ ↦ by dsimp only [G]; fun_prop
    rw [show (fun g : F ↦ A.sup' hA_ne (fun t ↦ ⟪t, g⟫)) = A.sup' hA_ne G from
      funext fun g ↦ by rw [Finset.sup'_apply]]
    exact hc.measurable
  rw [integral_map (WithLp.measurable_toLp 2 (Fin N → E)).aemeasurable hf_meas.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hsup : A.sup' hA_ne (fun t ↦ ⟪t, WithLp.toLp 2 y⟫) =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ ∑ i : Fin N, ⟪y i, ω j i⟫) := by
    refine le_antisymm (Finset.sup'_le hA_ne _ fun t ht ↦ ?_)
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
      refine (le_of_eq ?_).trans (Finset.le_sup'
        (fun j ↦ ∑ i : Fin N, ⟪y i, ω j i⟫) (Finset.mem_univ j))
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simpa using real_inner_comm (y i) (ω j i)
    · refine (le_of_eq ?_).trans (Finset.le_sup' (fun t ↦ ⟪t, WithLp.toLp 2 y⟫)
        (Finset.mem_image_of_mem (fun j : Fin L ↦ WithLp.toLp 2 (ω j)) (Finset.mem_univ j)))
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simpa using real_inner_comm (ω j i) (y i)
  dsimp only
  rw [hsup]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
    rw [normalizedSeqInner_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j : Fin L ↦ ∑ i : Fin N, ⟪y i, ω j i⟫) (Finset.mem_univ j))
      (inv_nonneg.mpr (Nat.cast_nonneg N)))
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin L ↦ ∑ i : Fin N, ⟪y i, ω j i⟫)
  rw [hj, ← normalizedSeqInner_def]
  exact Finset.le_sup' (fun j : Fin L ↦ normalizedSeqInner y (ω j)) (Finset.mem_univ j)

private lemma sup'_normalizedSeqInner_unif_le_pi_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γ_bar : Measure E} {N L : ℕ} (hN : 0 < N)
    [Nonempty (Fin L)] (hN_int : IsIntMultipleMeasure N γ_bar)
    {ρ_N : Measure ((Fin N → E) × (Fin N → E))}
    (hρ_N : TauCeti.IsCoupling ρ_N (uniformTypeClassMeasure N γ_bar)
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E))
    (hdist_int : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2) ρ_N)
    {δ₀ : ℝ}
    (hdist_le : ∫ q : (Fin N → E) × (Fin N → E),
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 ∂ρ_N ≤ δ₀)
    {C_S : ℝ} (hC_S : 0 ≤ C_S) (ω : Fin L → (Fin N → E)) (hω : ∀ j i, ‖ω j i‖ ≤ C_S) :
    (∫ y_bar : Fin N → E,
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y_bar (ω j))
      ∂uniformTypeClassMeasure N γ_bar) ≤
    (∫ y : Fin N → E,
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y (ω j))
      ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E)) + C_S * Real.sqrt δ₀ := by
  let j₀ : Fin L := Classical.arbitrary (Fin L)
  have _ := hN_int.isProbabilityMeasure
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hN_int
  have _ := hρ_N.isProbabilityMeasure
  let f : (Fin N → E) → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y (ω j))
  have hf_cont : Continuous f := by
    let F : Fin L → (Fin N → E) → ℝ := fun j y ↦ normalizedSeqInner y (ω j)
    have hc : Continuous (Finset.univ.sup' Finset.univ_nonempty F) :=
      Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦ by
        dsimp only [F]; simp_rw [normalizedSeqInner_def]; fun_prop
    rwa [show f = Finset.univ.sup' Finset.univ_nonempty F from
      funext fun y ↦ by rw [Finset.sup'_apply]]
  have hf_int_unif : Integrable f (uniformTypeClassMeasure N γ_bar) := by
    rw [uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ _
  have hnorm_std : Integrable (fun z : E ↦ ‖z‖) (ProbabilityTheory.stdGaussian E) := by
    have h2 : Integrable (fun z : E ↦ ‖‖z‖‖ ^ 2) (ProbabilityTheory.stdGaussian E) := by
      simpa using (integrable_norm_sq_stdGaussian (E := E))
    exact ((memLp_two_iff_integrable_sq_norm continuous_norm.aestronglyMeasurable).2 h2).integrable
      one_le_two
  have hbound_int : Integrable (fun y : Fin N → E ↦ C_S * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖))
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) := by
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _ |>.const_mul _
    exact ((measurePreserving_eval (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) i).map_eq.symm
      ▸ hnorm_std).comp_measurable (measurable_pi_apply i)
  have hf_int_pi : Integrable f (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E) := by
    refine hbound_int.mono' hf_cont.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hle_B : ∀ j : Fin L, |normalizedSeqInner y (ω j)| ≤
        C_S * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖) := fun j ↦ by
      rw [normalizedSeqInner_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, ⟪y i, ω j i⟫|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |⟪y i, ω j i⟫| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖ * C_S := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
            exact (abs_real_inner_le_norm (y i) (ω j i)).trans
              (mul_le_mul_of_nonneg_left (hω j i) (norm_nonneg (y i)))
        _ = C_S * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖y i‖) := by rw [← Finset.sum_mul]; ring
    refine ⟨?_, Finset.sup'_le _ _ fun j _ ↦ (le_abs_self _).trans (hle_B j)⟩
    have hj0 := Finset.le_sup' (fun j : Fin L ↦ normalizedSeqInner y (ω j)) (Finset.mem_univ j₀)
    linarith [neg_abs_le (normalizedSeqInner y (ω j₀)), hle_B j₀]
  let g : (Fin N → E) × (Fin N → E) → ℝ := fun q ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).dist ((continuous_apply i).comp continuous_snd))
  have hg_nonneg : ∀ q, 0 ≤ g q := fun q ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hg_sq_le : ∀ q, g q ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 := fun q ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ dist (q.1 i) (q.2 i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact ((show g q ^ 2 = (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, dist (q.1 i) (q.2 i)) ^ 2 by
      dsimp only [g]; rw [mul_pow]).trans_le (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))).trans_eq
      (by field_simp [hN_pos.ne'])
  have hgL2 : MemLp g 2 ρ_N :=
    (memLp_two_iff_integrable_sq_norm hg_cont.measurable.aestronglyMeasurable).2
      (hdist_int.mono' ((hg_cont.norm.pow 2).measurable.aestronglyMeasurable)
        (ae_of_all _ fun q ↦ by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hg_nonneg q)]
          exact hg_sq_le q))
  have hg_int_le : ∫ q, g q ∂ρ_N ≤ Real.sqrt δ₀ := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hgL2 (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
    have hsq_le : (∫ q, g q ∂ρ_N) ^ 2 ≤ δ₀ :=
      hcs.trans ((integral_mono ((memLp_two_iff_integrable_sq_norm
        hg_cont.measurable.aestronglyMeasurable).1 hgL2 |>.congr (ae_of_all _ fun q ↦ by
          simp [Real.norm_of_nonneg (hg_nonneg q)])) hdist_int hg_sq_le).trans hdist_le)
    exact (Real.sqrt_sq (integral_nonneg hg_nonneg)).symm.le.trans (Real.sqrt_le_sqrt hsq_le)
  have hpt : ∀ q : (Fin N → E) × (Fin N → E), f q.1 - f q.2 ≤ C_S * g q := fun q ↦ by
    refine sub_le_iff_le_add'.mpr (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
    have hfq2 : normalizedSeqInner q.2 (ω j) ≤ f q.2 :=
      Finset.le_sup' (fun j ↦ normalizedSeqInner q.2 (ω j)) (Finset.mem_univ j)
    have hsum : ∑ i : Fin N, (⟪q.1 i, ω j i⟫ - ⟪q.2 i, ω j i⟫) ≤
        C_S * ∑ i : Fin N, dist (q.1 i) (q.2 i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← inner_sub_left, dist_eq_norm]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm (q.1 i - q.2 i) (ω j i)).trans
        ((mul_le_mul_of_nonneg_left (hω j i) (norm_nonneg _)).trans_eq (mul_comm _ _)))
    have hdiff : normalizedSeqInner q.1 (ω j) - normalizedSeqInner q.2 (ω j) ≤ C_S * g q := by
      rw [normalizedSeqInner_def, normalizedSeqInner_def, ← mul_sub, ← Finset.sum_sub_distrib]
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
        (by dsimp only [g]; ring)
    linarith
  have hf1 : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦ f q.1) ρ_N :=
    hρ_N.integrable_comp_fst hf_int_unif
  have hf2 : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦ f q.2) ρ_N :=
    hρ_N.integrable_comp_snd hf_int_pi
  have hdiff_le : (∫ q, f q.1 ∂ρ_N) - ∫ q, f q.2 ∂ρ_N ≤ C_S * Real.sqrt δ₀ := by
    rw [← integral_sub hf1 hf2]
    exact (integral_mono (hf1.sub hf2) ((hgL2.integrable one_le_two).const_mul C_S) hpt).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hg_int_le hC_S)
  rw [hρ_N.integral_comp_fst hf_cont.measurable.aestronglyMeasurable,
    hρ_N.integral_comp_snd hf_cont.measurable.aestronglyMeasurable] at hdiff_le
  linarith

private lemma mem_support_of_mem_measureTypeClassFinset
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {N : ℕ} {μ : Measure E}
    (hN : IsIntMultipleMeasure N μ) {S : Finset E} (hS : μ (S : Set E)ᶜ = 0) {z : Fin N → E}
    (hz : z ∈ measureTypeClassFinset N μ) (i : Fin N) : z i ∈ S := by
  classical
  by_contra hnot
  have hm0 : μ {z i} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hnot) hS
  have heq := (mem_measureTypeClassFinset_iff hN).mp hz
  rw [← heq, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass] at hm0
  have hle : ENNReal.ofReal ((Fintype.card (Fin N) : ℝ)⁻¹) * ({z i} : Set E).indicator 1 (z i) ≤
      ∑ j : Fin N, ENNReal.ofReal ((Fintype.card (Fin N) : ℝ)⁻¹) *
        ({z i} : Set E).indicator 1 (z j) :=
    Finset.single_le_sum
      (f := fun j : Fin N ↦ ENNReal.ofReal ((Fintype.card (Fin N) : ℝ)⁻¹) *
        ({z i} : Set E).indicator 1 (z j)) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  rw [hm0, nonpos_iff_eq_zero, Set.indicator_of_mem rfl, Pi.one_apply, mul_one,
    ENNReal.ofReal_eq_zero, Fintype.card_fin] at hle
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN.pos)
  linarith

private lemma liftingSampleExpectation_le_dudleyCoveredIntegrand
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γ_bar μ : Measure E} {S₂ : Finset E}
    (hS₂ : μ (S₂ : Set E)ᶜ = 0) (hS₂_ne : S₂.Nonempty)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 < K)
    (hDudley : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F) {D : ℝ},
      0 ≤ D → (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ D) →
      ProbabilityTheory.gaussianWidthFinset A ≤
        K * ProbabilityTheory.dudleyEntropyIntegral D (A : Set F))
    {N : ℕ} (hNγ : IsIntMultipleMeasure N γ_bar) (hNμ : IsIntMultipleMeasure N μ)
    (C : Finset (PiLp 2 (fun _ : Fin N ↦ E)))
    (hC : ∀ z ∈ measureTypeClassFinset N μ, WithLp.toLp 2 z ∈ C)
    {ρ_N : Measure ((Fin N → E) × (Fin N → E))}
    (hρ_N : TauCeti.IsCoupling ρ_N (uniformTypeClassMeasure N γ_bar)
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E))
    (hdist_int : Integrable (fun q : (Fin N → E) × (Fin N → E) ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2) ρ_N)
    {δ₀ : ℝ}
    (hdist_le : ∫ q : (Fin N → E) × (Fin N → E),
      (N : ℝ)⁻¹ * ∑ i : Fin N, dist (q.1 i) (q.2 i) ^ 2 ∂ρ_N ≤ δ₀) :
    let D₀ : ℝ := S₂.sup' hS₂_ne fun a ↦ S₂.sup' hS₂_ne fun b ↦ dist a b
    let C_S : ℝ := S₂.sup' hS₂_ne fun a ↦ ‖a‖
    liftingSampleExpectation γ_bar μ R N ≤
      K * (∫ σ in Set.Ioc 0 D₀, dudleyCoveredIntegrand R N C σ) + C_S * Real.sqrt δ₀ := by
  classical
  intro D₀ C_S
  have hN : 0 < N := hNγ.pos
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hNγ
  have _ := isProbabilityMeasure_uniformTypeClassMeasure hNμ
  let L : ℕ := Nat.floor (Real.exp ((N : ℝ) * R))
  have hL : 0 < L := floor_exp_mul_pos hR
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let P_γ : Measure (Fin N → E) := uniformTypeClassMeasure N γ_bar
  let P_μ : Measure (Fin L → (Fin N → E)) := Measure.pi fun _ : Fin L ↦ uniformTypeClassMeasure N μ
  have _ : IsProbabilityMeasure P_μ := Measure.pi.instIsProbabilityMeasure _
  have hC_S_nn : 0 ≤ C_S :=
    let ⟨a₀, ha₀⟩ := hS₂_ne; (norm_nonneg a₀).trans (Finset.le_sup' (fun a ↦ ‖a‖) ha₀)
  have hD₀_nn : 0 ≤ D₀ := let ⟨a₀, ha₀⟩ := hS₂_ne
    dist_nonneg.trans ((Finset.le_sup' (fun b ↦ dist a₀ b) ha₀).trans
      (Finset.le_sup' (fun a ↦ S₂.sup' hS₂_ne fun b ↦ dist a b) ha₀))
  have hS₂_diam : ∀ a ∈ S₂, ∀ b ∈ S₂, dist a b ≤ D₀ := fun a ha b hb ↦
    (Finset.le_sup' (fun b ↦ dist a b) hb).trans
      (Finset.le_sup' (fun a ↦ S₂.sup' hS₂_ne fun b ↦ dist a b) ha)
  have hae_γ : ∀ᵐ y_bar ∂P_γ, y_bar ∈ measureTypeClassFinset N γ_bar := by
    rw [show P_γ = MeasureTheory.uniformProbMeasure
        (Subtype.val : measureTypeClassFinset N γ_bar → (Fin N → E)) from
      uniformTypeClassMeasure_def N γ_bar, MeasureTheory.uniformProbMeasure_def]
    filter_upwards [MeasureTheory.finiteProbMeasure_ae_mem_image _ _] with y hy
    obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy; exact y'.2
  have hae_μ_single : ∀ᵐ z ∂uniformTypeClassMeasure N μ, z ∈ measureTypeClassFinset N μ := by
    rw [uniformTypeClassMeasure_def, MeasureTheory.uniformProbMeasure_def]
    filter_upwards [MeasureTheory.finiteProbMeasure_ae_mem_image _ _] with z hz
    obtain ⟨z', _, rfl⟩ := Finset.mem_image.mp hz; exact z'.2
  have hae_μ : ∀ᵐ ω ∂P_μ, ∀ j : Fin L, ω j ∈ measureTypeClassFinset N μ :=
    ae_all_iff.mpr fun j ↦ (measurePreserving_eval (fun _ : Fin L ↦ uniformTypeClassMeasure N μ)
      j).quasiMeasurePreserving.ae hae_μ_single
  let f : (Fin N → E) × (Fin L → (Fin N → E)) → ℝ := fun p ↦
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner p.1 (p.2 j))
  have hf_cont : Continuous f := by
    let F : Fin L → (Fin N → E) × (Fin L → (Fin N → E)) → ℝ :=
      fun j p ↦ normalizedSeqInner p.1 (p.2 j)
    have hc : Continuous (Finset.univ.sup' Finset.univ_nonempty F) :=
      Continuous.finset_sup' Finset.univ_nonempty fun j _ ↦ by
        dsimp only [F]; simp_rw [normalizedSeqInner_def]; fun_prop
    rwa [show f = Finset.univ.sup' Finset.univ_nonempty F from
      funext fun p ↦ by rw [Finset.sup'_apply]]
  let M_γ : ℝ := (measureTypeClassFinset N γ_bar).sup' (measureTypeClassFinset_nonempty hNγ)
    fun y ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖y i‖
  have hM_γ_nn : 0 ≤ M_γ := by
    obtain ⟨y₀, hy₀⟩ := measureTypeClassFinset_nonempty hNγ
    exact (norm_nonneg (y₀ ⟨0, hN⟩)).trans
      ((Finset.le_sup' (fun i ↦ ‖y₀ i‖) (Finset.mem_univ (⟨0, hN⟩ : Fin N))).trans
        (Finset.le_sup' (fun y ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun i ↦ ‖y i‖) hy₀))
  have hf_int : Integrable f (P_γ.prod P_μ) := by
    refine Integrable.of_bound hf_cont.measurable.aestronglyMeasurable (M_γ * C_S) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_γ,
      Measure.quasiMeasurePreserving_snd.ae hae_μ] with p hpγ hpμ
    rw [Real.norm_eq_abs, abs_le]
    have hpt : ∀ j : Fin L, |normalizedSeqInner p.1 (p.2 j)| ≤ M_γ * C_S := fun j ↦ by
      rw [normalizedSeqInner_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      have hsum : |∑ i : Fin N, ⟪p.1 i, p.2 j i⟫| ≤ (N : ℝ) * (M_γ * C_S) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          (abs_real_inner_le_norm _ _).trans (mul_le_mul
            ((Finset.le_sup' (fun i ↦ ‖p.1 i‖) (Finset.mem_univ i)).trans
              (Finset.le_sup' (fun y ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
                fun i ↦ ‖y i‖) hpγ))
            (Finset.le_sup' (fun a ↦ ‖a‖)
              (mem_support_of_mem_measureTypeClassFinset hNμ hS₂ (hpμ j) i))
            (norm_nonneg _) hM_γ_nn : ‖p.1 i‖ * ‖p.2 j i‖ ≤ M_γ * C_S)).trans_eq (by simp))
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
        (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') _)
    let j₀ : Fin L := ⟨0, hL⟩
    have hj₀ := Finset.le_sup' (fun j : Fin L ↦ normalizedSeqInner p.1 (p.2 j)) (Finset.mem_univ j₀)
    exact ⟨by linarith [neg_abs_le (normalizedSeqInner p.1 (p.2 j₀)), hpt j₀],
      Finset.sup'_le _ _ fun j _ ↦ (le_abs_self _).trans (hpt j)⟩
  rw [liftingSampleExpectation_eq_of_nonneg γ_bar μ hR N]
  change ∫ p, f p ∂(P_γ.prod P_μ) ≤ _
  rw [MeasureTheory.integral_prod_symm f hf_int]
  have hae_row : ∀ᵐ ω ∂P_μ, (∫ y_bar : Fin N → E, f (y_bar, ω) ∂P_γ) ≤
      K * (∫ σ in Set.Ioc 0 D₀, dudleyCoveredIntegrand R N C σ) + C_S * Real.sqrt δ₀ := by
    filter_upwards [hae_μ] with ω hω
    have hω_norm : ∀ j i, ‖ω j i‖ ≤ C_S := fun j i ↦ Finset.le_sup' (fun a ↦ ‖a‖)
      (mem_support_of_mem_measureTypeClassFinset hNμ hS₂ (hω j) i)
    have hstep1 := sup'_normalizedSeqInner_unif_le_pi_stdGaussian hN hNγ hρ_N hdist_int hdist_le
      hC_S_nn ω hω_norm
    let A : Finset (PiLp 2 (fun _ : Fin N ↦ E)) :=
      Finset.univ.image (fun j : Fin L ↦ WithLp.toLp 2 (ω j))
    have hAC : A ⊆ C := fun x hx ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hC _ (hω j)
    have hA_card : A.card ≤ Nat.floor (Real.exp ((N : ℝ) * R)) :=
      Finset.card_image_le.trans (by simp [L])
    have hA_diam : ∀ s ∈ A, ∀ t ∈ A, dist s t ≤ Real.sqrt N * D₀ := by
      rintro s hs t ht
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp ht
      refine (Real.le_sqrt_of_sq_le ?_).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg N) hD₀_nn))
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      have hsq : dist (WithLp.toLp 2 (ω j₁)) (WithLp.toLp 2 (ω j₂)) ^ 2 =
          ∑ i : Fin N, dist (ω j₁ i) (ω j₂ i) ^ 2 := by
        rw [dist_eq_norm, show WithLp.toLp 2 (ω j₁) - WithLp.toLp 2 (ω j₂) =
            WithLp.toLp 2 (fun i ↦ ω j₁ i - ω j₂ i) from rfl, PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [dist_eq_norm]
      rw [hsq]
      exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg
        (hS₂_diam _ (mem_support_of_mem_measureTypeClassFinset hNμ hS₂ (hω j₁) i)
          _ (mem_support_of_mem_measureTypeClassFinset hNμ hS₂ (hω j₂) i)) 2).trans_eq (by simp)
    have hD := hDudley A (mul_nonneg (Real.sqrt_nonneg N) hD₀_nn) hA_diam
    have h1 := (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
      (by ring : (N : ℝ)⁻¹ * (K * ProbabilityTheory.dudleyEntropyIntegral (Real.sqrt N * D₀)
        (A : Set (PiLp 2 (fun _ : Fin N ↦ E)))) = K * ((N : ℝ)⁻¹ *
        ProbabilityTheory.dudleyEntropyIntegral (Real.sqrt N * D₀)
          (A : Set (PiLp 2 (fun _ : Fin N ↦ E)))))
    have hstep2 : (∫ y : Fin N → E,
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin L ↦ normalizedSeqInner y (ω j))
          ∂(Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian E)) ≤
        K * (∫ σ in Set.Ioc 0 D₀, dudleyCoveredIntegrand R N C σ) := by
      rw [← inv_mul_gaussianWidthFinset_image_toLp ω]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (inv_mul_dudleyEntropyIntegral_le hR hN hAC hA_card hD₀_nn) hK.le)
    exact hstep1.trans (add_le_add hstep2 le_rfl)
  exact (integral_mono_ae hf_int.integral_prod_right (integrable_const _) hae_row).trans_eq
    (by simp)

end L2GaussianCouplingAndRescaling

section DiscreteRateDistortionAndContinuity

private def discreteCouplingSet {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : 𝒳 → ℝ) (q : 𝒴 → ℝ) : Set (𝒳 × 𝒴 → ℝ) :=
  {P | MeasureTheory.IsWeightVec P ∧ marginalFst P = p ∧ marginalSnd P = q}

private lemma isDiscreteCoupling_curry {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : 𝒳 → ℝ} {q : 𝒴 → ℝ} {P : 𝒳 × 𝒴 → ℝ} (hP : P ∈ discreteCouplingSet p q) :
    MeasureTheory.IsDiscreteCoupling p q (Function.curry P) :=
  ⟨fun a b ↦ hP.1.nonneg (a, b), fun a ↦ (marginalFst_apply P a).symm.trans (congrFun hP.2.1 a),
   fun b ↦ (marginalSnd_apply P b).symm.trans (congrFun hP.2.2 b)⟩

private lemma isDiscreteCoupling_iff_uncurry_mem {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : 𝒳 → ℝ} (hp : MeasureTheory.IsWeightVec p) {q : 𝒴 → ℝ} {W : 𝒳 → 𝒴 → ℝ} :
    MeasureTheory.IsDiscreteCoupling p q W ↔ Function.uncurry W ∈ discreteCouplingSet p q :=
  ⟨fun hW ↦ ⟨⟨fun ab ↦ hW.nonneg ab.1 ab.2, by
      rw [Fintype.sum_prod_type]; exact hW.sum_sum_eq_one hp⟩,
    funext fun a ↦ (marginalFst_apply _ a).trans (hW.sum_snd a),
    funext fun b ↦ (marginalSnd_apply _ b).trans (hW.sum_fst b)⟩, isDiscreteCoupling_curry⟩

private lemma convex_discreteCouplingSet {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : 𝒳 → ℝ) (q : 𝒴 → ℝ) : Convex ℝ (discreteCouplingSet p q) := fun _ h₁ _ h₂ a b ha hb hab ↦
  ⟨⟨fun ab ↦ add_nonneg (mul_nonneg ha (h₁.1.nonneg ab)) (mul_nonneg hb (h₂.1.nonneg ab)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.1.sum_eq_one, h₂.1.sum_eq_one, mul_one, hab]⟩,
    funext fun x ↦ by
      simp_rw [marginalFst_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← marginalFst_apply, h₁.2.1, h₂.2.1]; linear_combination p x * hab,
    funext fun y ↦ by
      simp_rw [marginalSnd_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← marginalSnd_apply, h₁.2.2, h₂.2.2]; linear_combination q y * hab⟩

private lemma isCompact_discreteCouplingSet {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    {p : 𝒳 → ℝ} (hp : MeasureTheory.IsWeightVec p) (q : 𝒴 → ℝ) :
    IsCompact (discreteCouplingSet p q) := by
  rw [show discreteCouplingSet p q =
      (fun W : 𝒳 → 𝒴 → ℝ ↦ Function.uncurry W) '' {W | MeasureTheory.IsDiscreteCoupling p q W} by
    ext P; simp only [Set.mem_image, Set.mem_ofPred_eq, isDiscreteCoupling_iff_uncurry_mem hp]
    exact ⟨fun hP ↦ ⟨Function.curry P, hP, rfl⟩, fun ⟨_, hW, h⟩ ↦ h ▸ hW⟩]
  exact (MeasureTheory.isCompact_setOf_isDiscreteCoupling p q).image
    (continuous_pi fun ab ↦ (continuous_apply ab.2).comp (continuous_apply ab.1))

private lemma convexOn_discreteMutualInfo_fiber {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    (p : 𝒳 → ℝ) (q : 𝒴 → ℝ) :
    ConvexOn ℝ (discreteCouplingSet p q) (discreteMutualInfo : (𝒳 × 𝒴 → ℝ) → ℝ) :=
  ⟨convex_discreteCouplingSet p q, fun P₁ h₁ P₂ h₂ a b ha hb hab ↦ by
    have hcomb := convex_discreteCouplingSet p q h₁ h₂ ha hb hab
    simp only [discreteMutualInfo_def, h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2, hcomb.2.1, hcomb.2.2,
      smul_eq_mul]
    have hsum : a * discreteEntropy P₁ + b * discreteEntropy P₂ ≤
        discreteEntropy (a • P₁ + b • P₂) := by
      rw [discreteEntropy_def, discreteEntropy_def, discreteEntropy_def, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ab _ ↦
        Real.concaveOn_negMulLog.2 (h₁.1.nonneg ab) (h₂.1.nonneg ab) ha hb hab
    linear_combination hsum - (discreteEntropy p + discreteEntropy q) * hab⟩

private lemma mutualInfo_finiteProbMeasure_subtype {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {S₁ S₂ : Finset E}
    {P : S₁ × S₂ → ℝ} (hP : MeasureTheory.IsWeightVec P) :
    InformationTheory.mutualInfo
      (MeasureTheory.finiteProbMeasure (Prod.map (Subtype.val : S₁ → E) (Subtype.val : S₂ → E)) P) =
      ENNReal.ofReal (discreteMutualInfo P) := by
  classical
  obtain ⟨s₀⟩ := hP.nonempty
  have hinv : ∀ (S : Finset E) (a₀ : S),
      Measurable (fun e : E ↦ if h : e ∈ S then (⟨e, h⟩ : S) else a₀) := fun S a₀ U _ ↦ by
    classical
    have hpre : (fun e : E ↦ if h : e ∈ S then (⟨e, h⟩ : S) else a₀) ⁻¹' U =
        (Subtype.val '' U) ∪ (if a₀ ∈ U then (S : Set E)ᶜ else ∅) := by
      ext e; constructor
      · intro he; by_cases hes : e ∈ S
        · exact Or.inl ⟨⟨e, hes⟩, by simpa [hes] using he, rfl⟩
        · have ha₀ : a₀ ∈ U := by simpa [hes] using he
          exact Or.inr (by simp [ha₀, hes])
      · rintro (⟨x, hxU, rfl⟩ | hc)
        · simpa [x.2] using hxU
        · split_ifs at hc with ha₀
          · have hes : e ∉ S := hc; simpa [hes] using ha₀
          · exact hc.elim
    rw [hpre]
    refine (S.finite_toSet.subset (by rintro _ ⟨x, _, rfl⟩; exact x.2)).measurableSet.union ?_
    split_ifs <;> [exact S.finite_toSet.measurableSet.compl; exact MeasurableSet.empty]
  let f₁ : E → S₁ := fun e ↦ if h : e ∈ S₁ then ⟨e, h⟩ else s₀.1
  let f₂ : E → S₂ := fun e ↦ if h : e ∈ S₂ then ⟨e, h⟩ else s₀.2
  let g : S₁ × S₂ → E × E := Prod.map Subtype.val Subtype.val
  have hg : Measurable g := measurable_subtype_coe.prodMap measurable_subtype_coe
  let ρ₀ : Measure (S₁ × S₂) := MeasureTheory.finiteProbMeasure id P
  have _ : IsProbabilityMeasure ρ₀ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hP
  have hmap : MeasureTheory.finiteProbMeasure g P = ρ₀.map g :=
    MeasureTheory.map_finiteProbMeasure id P hg ▸ rfl
  have _ : IsProbabilityMeasure (ρ₀.map g) :=
    hmap ▸ MeasureTheory.isProbabilityMeasure_finiteProbMeasure g hP
  have hback : (ρ₀.map g).map (Prod.map f₁ f₂) = ρ₀ := by
    rw [Measure.map_map ((hinv S₁ _).prodMap (hinv S₂ _)) hg,
      show Prod.map f₁ f₂ ∘ g = id by ext ⟨a, b⟩ <;> simp [g, f₁, f₂], Measure.map_id]
  have hle₂ : InformationTheory.mutualInfo ρ₀ ≤ InformationTheory.mutualInfo (ρ₀.map g) := by
    nth_rw 1 [← hback]
    exact InformationTheory.mutualInfo_map_prodMap_le (ρ₀.map g) (hinv S₁ _) (hinv S₂ _)
  rw [hmap, le_antisymm (InformationTheory.mutualInfo_map_prodMap_le ρ₀
    (measurable_subtype_coe : Measurable (Subtype.val : S₁ → E))
    (measurable_subtype_coe : Measurable (Subtype.val : S₂ → E))) hle₂,
    mutualInfo_finiteProbMeasure_eq_ofReal hP]

private def distSqSum {E : Type*} [PseudoMetricSpace E] (S : Finset E) (P : S × S → ℝ) : ℝ :=
  ∑ ab : S × S, P ab * dist ab.1.1 ab.2.1 ^ 2

private lemma distSqSum_def {E : Type*} [PseudoMetricSpace E] (S : Finset E) (P : S × S → ℝ) :
    distSqSum S P = ∑ ab : S × S, P ab * dist ab.1.1 ab.2.1 ^ 2 := rfl

private lemma continuous_distSqSum {E : Type*} [PseudoMetricSpace E] (S : Finset E) :
    Continuous (distSqSum S) := by
  rw [show distSqSum S = fun P : S × S → ℝ ↦ ∑ ab : S × S, P ab * dist ab.1.1 ab.2.1 ^ 2 from
    funext fun P ↦ distSqSum_def S P]
  fun_prop

private lemma distSqSum_smul_add {E : Type*} [PseudoMetricSpace E] (S : Finset E) (a b : ℝ)
    (P₁ P₂ : S × S → ℝ) :
    distSqSum S (a • P₁ + b • P₂) = a * distSqSum S P₁ + b * distSqSum S P₂ := by
  simp only [distSqSum_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma exists_discreteCoupling_optimal_selfRateDistortion
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {S : Finset E} {p : S → ℝ} (hp : MeasureTheory.IsWeightVec p)
    {μ : Measure E} (hμ_eq : μ = MeasureTheory.finiteProbMeasure Subtype.val p)
    {v : ℝ} (hv : 0 ≤ v) :
    ∃ P_opt ∈ discreteCouplingSet p p,
      distSqSum S P_opt ≤ v ∧
      discreteMutualInfo P_opt = selfRateDistortion μ (Real.sqrt v) ∧
      ∀ P ∈ discreteCouplingSet p p, distSqSum S P ≤ v →
        discreteMutualInfo P_opt ≤ discreteMutualInfo P := by
  classical
  have _ : IsProbabilityMeasure μ :=
    hμ_eq ▸ MeasureTheory.isProbabilityMeasure_finiteProbMeasure Subtype.val hp
  let P_diag : S × S → ℝ := fun ab ↦ if ab.1 = ab.2 then p ab.1 else 0
  have hP_diag_mem : P_diag ∈ {P ∈ discreteCouplingSet p p | distSqSum S P ≤ v} := by
    refine ⟨⟨⟨fun ab ↦ by dsimp only [P_diag]; split_ifs <;> [exact hp.nonneg _; exact le_rfl],
      by
        rw [Fintype.sum_prod_type]
        simp only [P_diag, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact hp.sum_eq_one⟩,
      funext fun a ↦ by rw [marginalFst_apply]; simp [P_diag],
      funext fun b ↦ by rw [marginalSnd_apply]; simp [P_diag, eq_comm]⟩, ?_⟩
    rw [distSqSum_def]
    refine (Finset.sum_eq_zero fun ab _ ↦ ?_).trans_le hv
    dsimp only [P_diag]; split_ifs with h <;> simp [h]
  obtain ⟨P_opt, hP_opt_mem, hP_opt_min⟩ := ((isCompact_discreteCouplingSet hp p).inter_right
    (isClosed_le (continuous_distSqSum S) continuous_const)).exists_isMinOn
    ⟨P_diag, hP_diag_mem⟩ continuous_discreteMutualInfo.continuousOn
  have hmin : ∀ P ∈ discreteCouplingSet p p, distSqSum S P ≤ v →
      discreteMutualInfo P_opt ≤ discreteMutualInfo P := fun P hP hdist ↦ hP_opt_min ⟨hP, hdist⟩
  have henn : ennrealSelfRateDistortion μ (Real.sqrt v) =
      ENNReal.ofReal (discreteMutualInfo P_opt) := by
    refine le_antisymm ?_ ?_
    · let ρ_opt : Measure (E × E) :=
        MeasureTheory.finiteProbMeasure (Prod.map (Subtype.val : S → E) (Subtype.val : S → E)) P_opt
      have hcoupl : TauCeti.IsCoupling ρ_opt μ μ := by
        rw [hμ_eq, show ρ_opt = MeasureTheory.discreteCouplingMeasure
            (Subtype.val : S → E) (Subtype.val : S → E) (Function.curry P_opt) by
          rw [MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl]
        exact MeasureTheory.isCoupling_discreteCouplingMeasure Subtype.val Subtype.val
          (isDiscreteCoupling_curry hP_opt_mem.1)
      have hint : Integrable (fun q : E × E ↦ dist q.1 q.2 ^ 2) ρ_opt :=
        MeasureTheory.integrable_finiteProbMeasure _ _ _
      have hdist : ∫ q : E × E, dist q.1 q.2 ^ 2 ∂ρ_opt ≤ Real.sqrt v ^ 2 := by
        rw [Real.sq_sqrt hv]
        calc ∫ q : E × E, dist q.1 q.2 ^ 2 ∂ρ_opt
            = ∑ ab : S × S, P_opt ab • dist ab.1.1 ab.2.1 ^ 2 :=
              MeasureTheory.integral_finiteProbMeasure _ hP_opt_mem.1.1.nonneg _
          _ = distSqSum S P_opt := by rw [distSqSum_def]; rfl
          _ ≤ v := hP_opt_mem.2
      rw [← mutualInfo_finiteProbMeasure_subtype hP_opt_mem.1.1]
      exact ennrealSelfRateDistortion_le_of_mem (mem_selfCouplingsWithin_iff.mpr
        ⟨hcoupl, hint, hdist⟩)
    · rw [ennrealSelfRateDistortion_def]
      refine le_iInf₂ fun ρ hρ ↦ ?_
      rw [mem_selfCouplingsWithin_iff] at hρ
      have hcoupl_sub : TauCeti.IsCoupling ρ
          (MeasureTheory.finiteProbMeasure Subtype.val p)
          (MeasureTheory.finiteProbMeasure Subtype.val p) := hμ_eq ▸ hρ.1
      obtain ⟨W, hW, hW_eq⟩ := MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq
        Subtype.val Subtype.val hp hp hcoupl_sub
      have hP_mem := (isDiscreteCoupling_iff_uncurry_mem hp).mp hW
      have hρ_eq : ρ = MeasureTheory.finiteProbMeasure
          (Prod.map (Subtype.val : S → E) (Subtype.val : S → E)) (Function.uncurry W) := by
        rw [← hW_eq, MeasureTheory.discreteCouplingMeasure_eq_finiteProbMeasure]; rfl
      have hdist : distSqSum S (Function.uncurry W) ≤ v := by
        rw [← Real.sq_sqrt hv]
        calc distSqSum S (Function.uncurry W)
            = ∑ ab : S × S, (Function.uncurry W) ab • dist ab.1.1 ab.2.1 ^ 2 := by
              rw [distSqSum_def]; rfl
          _ = ∫ q : E × E, dist q.1 q.2 ^ 2 ∂ρ := by
              rw [hρ_eq, MeasureTheory.integral_finiteProbMeasure _ hP_mem.1.nonneg _]
              rfl
          _ ≤ Real.sqrt v ^ 2 := hρ.2.2
      rw [hρ_eq, mutualInfo_finiteProbMeasure_subtype hP_mem.1]
      exact ENNReal.ofReal_le_ofReal (hmin _ hP_mem hdist)
  refine ⟨P_opt, hP_opt_mem.1, hP_opt_mem.2, ?_, hmin⟩
  rw [selfRateDistortion_def, henn,
    ENNReal.toReal_ofReal (discreteMutualInfo_nonneg hP_opt_mem.1.1)]

private lemma convexOn_selfRateDistortion_sqrt_of_isRationalMeasure
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsRationalMeasure μ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun v : ℝ ↦ selfRateDistortion μ (Real.sqrt v)) := by
  classical
  obtain ⟨_, hμN⟩ := isRationalMeasure_iff.mp hμ
  let S : Finset E := hμN.finite_atoms.toFinset
  have hS : μ (S : Set E)ᶜ = 0 :=
    hμN.compl_eq_zero_of_atoms_subset fun z hz ↦ hμN.finite_atoms.mem_toFinset.mpr hz
  obtain ⟨hp_int, hμ_eq⟩ := hμN.isIntMultiplePMF_of_compl_eq_zero hS
  let p : S → ℝ := fun a ↦ μ.real {a.1}
  refine ⟨convex_Ici 0, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨P₁, hP₁_mem, hP₁_dist, hP₁_eq, _⟩ :=
    exists_discreteCoupling_optimal_selfRateDistortion hp_int.isWeightVec hμ_eq hv₁
  obtain ⟨P₂, hP₂_mem, hP₂_dist, hP₂_eq, _⟩ :=
    exists_discreteCoupling_optimal_selfRateDistortion hp_int.isWeightVec hμ_eq hv₂
  have hP_dist : distSqSum S (a • P₁ + b • P₂) ≤ a * v₁ + b * v₂ := by
    rw [distSqSum_smul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hP₁_dist ha) (mul_le_mul_of_nonneg_left hP₂_dist hb)
  obtain ⟨P_opt, _, _, hopt_eq, hopt_min⟩ := exists_discreteCoupling_optimal_selfRateDistortion
    hp_int.isWeightVec hμ_eq (add_nonneg (mul_nonneg ha hv₁) (mul_nonneg hb hv₂))
  have hconv := (convexOn_discreteMutualInfo_fiber p p).2 hP₁_mem hP₂_mem ha hb hab
  dsimp only [smul_eq_mul] at hconv ⊢
  rw [← hopt_eq, ← hP₁_eq, ← hP₂_eq]
  exact (hopt_min _ (convex_discreteCouplingSet p p hP₁_mem hP₂_mem ha hb hab) hP_dist).trans hconv

private lemma continuousOn_selfRateDistortion_Ioi_of_isRationalMeasure
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : IsRationalMeasure μ) :
    ContinuousOn (selfRateDistortion μ) (Set.Ioi (0 : ℝ)) := by
  have hcont_v : ContinuousOn (fun v : ℝ ↦ selfRateDistortion μ (Real.sqrt v)) (Set.Ioi (0 : ℝ)) :=
    ((convexOn_selfRateDistortion_sqrt_of_isRationalMeasure hμ).subset
      (Set.Ioi_subset_Ici le_rfl) (convex_Ioi 0)).continuousOn isOpen_Ioi
  exact (hcont_v.comp (continuous_pow 2).continuousOn (s := Set.Ioi (0 : ℝ)) fun σ (hσ : 0 < σ) ↦
    sq_pos_of_pos hσ).congr fun σ (hσ : 0 < σ) ↦ by
      dsimp only [Function.comp_apply]; rw [Real.sqrt_sq hσ.le]

end DiscreteRateDistortionAndContinuity

section ExternalCoveringAndFatou

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.mul_self_sqrt ha,
      Real.mul_self_sqrt hb]⟩

private lemma tendsto_inv_sqrt_atTop {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N ∧ (Real.sqrt N)⁻¹ < ε := by
  refine ⟨Nat.ceil (ε⁻¹ ^ 2) + 1, fun N hN ↦ ⟨by omega, ?_⟩⟩
  have hgt : ε⁻¹ ^ 2 < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (ε⁻¹ ^ 2) < N))
  exact inv_lt_of_inv_lt₀ hε
    ((Real.sqrt_sq (inv_nonneg.mpr hε.le)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hgt))

private lemma real_log_le_two_mul_sqrt {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 2 * Real.sqrt y := by
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
  have hlog : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
  calc Real.log y = 2 * Real.log (Real.sqrt y) := by
        conv_lhs => rw [← hsq, Real.log_pow]; norm_num
    _ ≤ 2 * Real.sqrt y := by linarith

private lemma inv_mul_log_cover_bound_lt {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N ∧ (N : ℝ)⁻¹ * (Real.log 3 + (k : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) +
      Real.log ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)) < η := by
  set c₁ : ℝ := Real.log ((k : ℝ) + 1)
  have hc₁_pos : 0 < c₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
  let C_k : ℝ := 3 + 2 * Real.sqrt 2 * (k : ℝ) ^ 2 + 2 * Real.sqrt (c₁ + 1) + 1
  have hC_k_pos : 0 < C_k := by positivity
  obtain ⟨N₁, hN₁⟩ := tendsto_inv_sqrt_atTop (div_pos hη hC_k_pos)
  refine ⟨max N₁ 1, fun N hN ↦ ⟨by omega, ?_⟩⟩
  have hN_ge1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_real1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_ge1
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hinv_le : (N : ℝ)⁻¹ ≤ (Real.sqrt N)⁻¹ :=
    inv_anti₀ hsqN_pos (Real.sqrt_le_iff.mpr ⟨hN_pos.le, by nlinarith⟩)
  have hlog3 : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt 2 * Real.sqrt N := by
    have hle : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    exact ((real_log_le_two_mul_sqrt (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) zero_le_two)).trans_eq
      (by rw [Real.sqrt_mul zero_le_two]; ring)
  have hlogNc : Real.log ((N : ℝ) * c₁ + 1) ≤ 2 * Real.sqrt (c₁ + 1) * Real.sqrt N := by
    have hle : (N : ℝ) * c₁ + 1 ≤ (c₁ + 1) * (N : ℝ) := by nlinarith
    exact ((real_log_le_two_mul_sqrt (by nlinarith)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) zero_le_two)).trans_eq
      (by rw [Real.sqrt_mul (by positivity : 0 ≤ c₁ + 1)]; ring)
  have hinv_mul_sq : (N : ℝ)⁻¹ * Real.sqrt N = (Real.sqrt N)⁻¹ := by
    nth_rw 1 [← Real.mul_self_sqrt hN_pos.le]
    field_simp [hsqN_pos.ne']
  have hnum : Real.log 3 + (k : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) + Real.log ((N : ℝ) * c₁ + 1) ≤
      3 + (2 * Real.sqrt 2 * (k : ℝ) ^ 2 + 2 * Real.sqrt (c₁ + 1)) * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hlogN1 (sq_nonneg (k : ℝ))
    linarith
  have hbd : (N : ℝ)⁻¹ * (Real.log 3 + (k : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) +
      Real.log ((N : ℝ) * c₁ + 1)) ≤ C_k * (Real.sqrt N)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hN_pos.le)
    have h2 : (N : ℝ)⁻¹ * (3 + (2 * Real.sqrt 2 * (k : ℝ) ^ 2 + 2 * Real.sqrt (c₁ + 1)) *
        Real.sqrt N) = 3 * (N : ℝ)⁻¹ +
        (2 * Real.sqrt 2 * (k : ℝ) ^ 2 + 2 * Real.sqrt (c₁ + 1)) * (Real.sqrt N)⁻¹ := by
      rw [mul_add, mul_comm (N : ℝ)⁻¹ 3, mul_assoc, ← mul_assoc (N : ℝ)⁻¹ _ (Real.sqrt N),
        mul_comm (N : ℝ)⁻¹ _, mul_assoc _ (N : ℝ)⁻¹ (Real.sqrt N), hinv_mul_sq]
    have h3 : 3 * (N : ℝ)⁻¹ ≤ 3 * (Real.sqrt N)⁻¹ := mul_le_mul_of_nonneg_left hinv_le zero_le_three
    have hpos_inv : 0 ≤ (Real.sqrt N)⁻¹ := inv_nonneg.mpr hsqN_pos.le
    dsimp only [C_k]; nlinarith
  have hinv_lt := (hN₁ N ((le_max_left N₁ 1).trans hN)).2
  exact hbd.trans_lt ((mul_lt_mul_of_pos_left hinv_lt hC_k_pos).trans_eq
    (mul_div_cancel₀ η hC_k_pos.ne'))

private lemma exists_fin_cover_of_condSeqTypeClass_lb {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {N : ℕ} (hN : 0 < N) {p : α → ℝ} {Q : α × α → ℝ} (hQ : IsIntMultiplePMF N Q)
    (hQ_fst : marginalFst Q = p) (hQ_snd : marginalSnd Q = p) :
    let k : ℕ := Fintype.card α
    let M : ℕ := Nat.ceil (((N : ℝ) + 1) ^ ((k : ℝ) ^ 2) *
      Real.exp ((N : ℝ) * discreteMutualInfo Q) * ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)) + 1
    ∃ f : Fin M → (Fin N → α), (∀ m, f m ∈ seqTypeClass N p) ∧
      ∀ z ∈ seqTypeClass N p, ∃ m : Fin M, f m ∈ condSeqTypeClass N Q z := by
  intro k M
  let C_seq : Finset (Fin N → α) := seqTypeClass N p
  have hp : IsIntMultiplePMF N p := hQ_fst ▸ hQ.marginalFst
  have hC_ne : C_seq.Nonempty := (seqTypeClass_nonempty_iff hN).mpr hp
  have hC_pos : (0 : ℝ) < C_seq.card := Nat.cast_pos.mpr hC_ne.card_pos
  have _ : Nonempty C_seq := hC_ne.to_subtype
  let p₀ : ℝ := ((N : ℝ) + 1) ^ (-((k : ℝ) ^ 2)) * Real.exp (-(N : ℝ) * discreteMutualInfo Q)
  have hp₀_pos : 0 < p₀ := by positivity
  let B : (Fin N → α) → Finset C_seq := fun z ↦
    Finset.univ.filter fun w : C_seq ↦ w.1 ∈ condSeqTypeClass N Q z
  let Miss : (Fin N → α) → Finset (Fin M → C_seq) := fun z ↦ Fintype.piFinset fun _ ↦ (B z)ᶜ
  have hMiss_card : ∀ z ∈ C_seq,
      ((Miss z).card : ℝ) ≤ (C_seq.card : ℝ) ^ M * Real.exp (-((M : ℝ) * p₀)) := fun z hz ↦ by
    have hz_marg : z ∈ seqTypeClass N (marginalFst Q) := hQ_fst ▸ hz
    have hB_card : (B z).card = (condSeqTypeClass N Q z).card :=
      Finset.card_bij (fun w _ ↦ w.1) (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
          ⟨⟨w, by
            dsimp only [C_seq]; rw [← hQ_snd]; exact mem_seqTypeClass_of_mem_condSeqTypeClass hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    have hle_c : (B z).card ≤ C_seq.card := Fintype.card_coe C_seq ▸ Finset.card_le_univ (B z)
    have hp₀_le : p₀ ≤ ((B z).card : ℝ) / (C_seq.card : ℝ) := by
      have hcb := (card_condSeqTypeClass_div_card_seqTypeClass_bounds hQ hz_marg).2.1
      rw [hQ_snd, ← hB_card] at hcb
      exact le_trans (by dsimp only [p₀]; rw [sq]) hcb
    have hm : (Miss z).card = (C_seq.card - (B z).card) ^ M := by
      simp only [Miss, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.card_compl, Fintype.card_coe]
    have hdiv_le : ((Miss z).card : ℝ) / (C_seq.card : ℝ) ^ M ≤ Real.exp (-((M : ℝ) * p₀)) := by
      rw [hm, Nat.cast_pow, Nat.cast_sub hle_c, ← div_pow, sub_div, div_self hC_pos.ne']
      have hle_one : ((B z).card : ℝ) / (C_seq.card : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast hle_c) hC_pos.le
      have h1 : 1 - ((B z).card : ℝ) / (C_seq.card : ℝ) ≤ Real.exp (-p₀) := by
        linarith [Real.add_one_le_exp (-p₀)]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr hle_one) h1 M).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    exact ((div_le_iff₀ (pow_pos hC_pos M)).mp hdiv_le).trans_eq (mul_comm _ _)
  have hC_card_le : (C_seq.card : ℝ) ≤ Real.exp ((N : ℝ) * Real.log ((k : ℝ) + 1)) := by
    have h1 : (C_seq.card : ℝ) ≤ (k : ℝ) ^ N := by
      exact_mod_cast (Finset.card_le_univ C_seq).trans_eq (by simp [k])
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine (h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith : (k : ℝ) ≤ k + 1)
      N)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.exp_log hk1_pos, ← Real.exp_mul, Real.exp_log hk1_pos]
    congr 1; ring
  have hMp₀ : (N : ℝ) * Real.log ((k : ℝ) + 1) < (M : ℝ) * p₀ := by
    have hp₀_inv : p₀⁻¹ = ((N : ℝ) + 1) ^ ((k : ℝ) ^ 2) *
        Real.exp ((N : ℝ) * discreteMutualInfo Q) := by
      dsimp only [p₀]; rw [mul_inv, ← Real.rpow_neg (by positivity), neg_neg, ← Real.exp_neg]
      congr 2; ring
    set A : ℝ := p₀⁻¹ * ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)
    have hM_eq : (M : ℝ) = (Nat.ceil A : ℝ) + 1 := by
      dsimp only [M, A]; rw [hp₀_inv]; push_cast; rfl
    have hM_gt : A < (M : ℝ) := by linarith [Nat.le_ceil A]
    have hmul := mul_lt_mul_of_pos_right hM_gt hp₀_pos
    have hA_eq : A * p₀ = (N : ℝ) * Real.log ((k : ℝ) + 1) + 1 := by
      dsimp only [A]; field_simp [hp₀_pos.ne']
    linarith
  have hC_exp_lt : (C_seq.card : ℝ) * Real.exp (-((M : ℝ) * p₀)) < 1 := by
    have hexp_lt : Real.exp (-((M : ℝ) * p₀)) < Real.exp (-((N : ℝ) * Real.log ((k : ℝ) + 1))) :=
      Real.exp_lt_exp.mpr (neg_lt_neg hMp₀)
    exact ((mul_lt_mul_of_pos_left hexp_lt hC_pos).trans_le
      (mul_le_mul_of_nonneg_right hC_card_le (Real.exp_nonneg _))).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hbi_lt : ((C_seq.biUnion Miss).card : ℝ) < (C_seq.card : ℝ) ^ M := by
    calc ((C_seq.biUnion Miss).card : ℝ)
        ≤ ∑ z ∈ C_seq, ((Miss z).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ C_seq, (C_seq.card : ℝ) ^ M * Real.exp (-((M : ℝ) * p₀)) :=
          Finset.sum_le_sum hMiss_card
      _ = ((C_seq.card : ℝ) * Real.exp (-((M : ℝ) * p₀))) * (C_seq.card : ℝ) ^ M := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < (C_seq.card : ℝ) ^ M := (mul_lt_mul_of_pos_right hC_exp_lt (pow_pos hC_pos M)).trans_eq
          (one_mul _)
  have hbi_nat : (C_seq.biUnion Miss).card < (Finset.univ : Finset (Fin M → C_seq)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact_mod_cast hbi_lt
  obtain ⟨g, hg⟩ : ∃ g : Fin M → C_seq, g ∉ C_seq.biUnion Miss := by
    by_contra hnot; push Not at hnot
    exact hbi_nat.not_ge (Finset.card_le_card fun g _ ↦ hnot g)
  refine ⟨fun m ↦ (g m).1, fun m ↦ (g m).2, fun z hz ↦ ?_⟩
  have hnot_miss : g ∉ Miss z := fun hm ↦ hg (Finset.mem_biUnion.mpr ⟨z, hz, hm⟩)
  simp only [Miss, Fintype.mem_piFinset, Finset.mem_compl, not_forall,
    Classical.not_not] at hnot_miss
  obtain ⟨m, hm⟩ := hnot_miss
  exact ⟨m, (Finset.mem_filter.mp hm).2⟩

private lemma eventually_dudleyCoveredIntegrand_le_of_isRationalMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} (hμ : IsRationalMeasure μ)
    {R : ℝ} (hR : 0 ≤ R) {σ : ℝ} (hσ : 0 < σ) {δ' : ℝ} (hδ' : 0 < δ')
    (C : ∀ N : ℕ, Finset (PiLp 2 (fun _ : Fin N ↦ E)))
    (hC : ∀ N, IsIntMultipleMeasure N μ →
      (C N : Set (PiLp 2 (fun _ : Fin N ↦ E))) ⊆
        (WithLp.toLp 2 : (Fin N → E) → PiLp 2 (fun _ : Fin N ↦ E)) ''
          (measureTypeClassFinset N μ : Set (Fin N → E))) :
    ∀ᶠ N : ℕ in atTop, IsIntMultipleMeasure N μ →
      dudleyCoveredIntegrand R N (C N) σ ≤
        Real.sqrt (min R (selfRateDistortion μ (σ / 2))) + δ' := by
  classical
  by_cases hRle : R ≤ selfRateDistortion μ (σ / 2)
  · rw [min_eq_left hRle]
    exact eventually_atTop.mpr ⟨1, fun N hN _ ↦
      (dudleyCoveredIntegrand_le_sqrt hR (by omega) (C N) σ).trans (by linarith)⟩
  · have hlt : selfRateDistortion μ (σ / 2) < R := lt_of_not_ge hRle
    rw [min_eq_right hlt.le]
    set η : ℝ := δ' ^ 2 / 3
    have hη : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := (Metric.continuousOn_iff.mp
      (continuousOn_selfRateDistortion_Ioi_of_isRationalMeasure hμ)) (σ / 2) (half_pos hσ) η hη
    set σ' : ℝ := max (σ / 4) (σ / 2 - δ₁ / 2)
    have hσ'_pos : 0 < σ' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hσ'_lt : σ' < σ / 2 := max_lt (by linarith) (by linarith)
    have hσ'_dist : dist σ' (σ / 2) < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by have := le_max_right (σ / 4) (σ / 2 - δ₁ / 2); linarith, by linarith⟩
    have hi_le : selfRateDistortion μ σ' ≤ selfRateDistortion μ (σ / 2) + η := by
      have hd := hδ₁_ball σ' hσ'_pos hσ'_dist; rw [Real.dist_eq, abs_lt] at hd; linarith
    obtain ⟨_, hμN⟩ := isRationalMeasure_iff.mp hμ
    let S₂ : Finset E := hμN.finite_atoms.toFinset
    have hS₂ : μ (S₂ : Set E)ᶜ = 0 :=
      hμN.compl_eq_zero_of_atoms_subset fun z hz ↦ hμN.finite_atoms.mem_toFinset.mpr hz
    have hS₂_ne : S₂.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have _ := hμ.isProbabilityMeasure; simp [h] at hS₂
    have _ : Nonempty S₂ := hS₂_ne.to_subtype
    obtain ⟨hp_int, hμ_eq⟩ := hμN.isIntMultiplePMF_of_compl_eq_zero hS₂
    let p : S₂ → ℝ := fun a ↦ μ.real {a.1}
    obtain ⟨P_opt, hP_opt_mem, hP_opt_dist, hP_opt_eq, _⟩ :=
      exists_discreteCoupling_optimal_selfRateDistortion hp_int.isWeightVec hμ_eq (sq_nonneg σ')
    rw [Real.sqrt_sq hσ'_pos.le] at hP_opt_eq
    obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := (Metric.continuous_iff.mp
      (continuous_discreteMutualInfo (𝒳 := S₂) (𝒴 := S₂))) P_opt η hη
    let D_sq : ℝ := ∑ ab : S₂ × S₂, dist ab.1.1 ab.2.1 ^ 2
    let gap : ℝ := (σ / 2) ^ 2 - σ' ^ 2
    have hgap_pos : 0 < gap := sub_pos.mpr (sq_lt_sq' (by linarith) hσ'_lt)
    let k : ℕ := Fintype.card S₂
    obtain ⟨N_log, hN_log⟩ :=
      inv_mul_log_cover_bound_lt (Nat.succ_le_of_lt (Fintype.card_pos : 0 < k)) hη
    let N_gap : ℕ := Nat.ceil (D_sq / gap) + 1
    let N_mi : ℕ := Nat.ceil (1 / δ₂) + 1
    rw [eventually_atTop]
    refine ⟨max N_log (max N_gap N_mi), fun N hN hNμ ↦ ?_⟩
    have hN_pos : 0 < N := (hN_log N ((le_max_left _ _).trans hN)).1
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hpN : IsIntMultiplePMF N p := (hNμ.isIntMultiplePMF_of_compl_eq_zero hS₂).1
    have hP_fst : IsIntMultiplePMF N (marginalFst P_opt) := by rw [hP_opt_mem.2.1]; exact hpN
    have hP_snd : IsIntMultiplePMF N (marginalSnd P_opt) := by rw [hP_opt_mem.2.2]; exact hpN
    obtain ⟨Q_N, hQ_N_int, hQ_N_fst, hQ_N_snd, hQ_N_diff⟩ :=
      exists_intMultiplePMF_approx_le hP_opt_mem.1 hP_fst hP_snd
    rw [hP_opt_mem.2.1] at hQ_N_fst
    rw [hP_opt_mem.2.2] at hQ_N_snd
    have hN_mi_lt : 1 / (N : ℝ) < δ₂ := by
      have hmi : N_mi ≤ N := (le_max_right N_gap N_mi).trans ((le_max_right _ _).trans hN)
      have hceil : δ₂⁻¹ < (N : ℝ) := by
        simpa [one_div] using (Nat.le_ceil (1 / δ₂)).trans_lt
          (by exact_mod_cast (by omega : Nat.ceil (1 / δ₂) < N))
      simpa [one_div] using inv_lt_of_inv_lt₀ hδ₂ hceil
    have hQ_mi : discreteMutualInfo Q_N ≤ selfRateDistortion μ (σ / 2) + 2 * η := by
      have hd := hδ₂_ball Q_N ((dist_pi_lt_iff hδ₂).mpr fun ab ↦ (hQ_N_diff ab).trans_lt hN_mi_lt)
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hQ_dist_sq : distSqSum S₂ Q_N ≤ (σ / 2) ^ 2 := by
      have hgap : N_gap ≤ N := (le_max_left N_gap N_mi).trans ((le_max_right _ _).trans hN)
      have hceil : D_sq / gap ≤ (N : ℝ) := (Nat.le_ceil (D_sq / gap)).trans
        (by exact_mod_cast (by omega : Nat.ceil (D_sq / gap) ≤ N))
      have hN_gap_le : D_sq / (N : ℝ) ≤ gap := (div_le_iff₀ hN_real_pos).mpr
        ((div_le_iff₀ hgap_pos).mp hceil |>.trans_eq (mul_comm _ _))
      calc distSqSum S₂ Q_N
          = distSqSum S₂ P_opt +
              ∑ ab : S₂ × S₂, (Q_N ab - P_opt ab) * dist ab.1.1 ab.2.1 ^ 2 := by
            simp only [distSqSum_def, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ab _ ↦ by ring
        _ ≤ σ' ^ 2 + ∑ ab : S₂ × S₂, (1 / (N : ℝ)) * dist ab.1.1 ab.2.1 ^ 2 :=
            add_le_add hP_opt_dist (Finset.sum_le_sum fun ab _ ↦
              mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hQ_N_diff ab)) (sq_nonneg _))
        _ = σ' ^ 2 + D_sq / (N : ℝ) := by rw [← Finset.mul_sum]; dsimp only [D_sq]; ring
        _ ≤ (σ / 2) ^ 2 := by dsimp only [gap] at hN_gap_le ⊢; linarith
    let M : ℕ := Nat.ceil (((N : ℝ) + 1) ^ ((k : ℝ) ^ 2) *
      Real.exp ((N : ℝ) * discreteMutualInfo Q_N) * ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)) + 1
    obtain ⟨f, _, hf_cov⟩ :=
      exists_fin_cover_of_condSeqTypeClass_lb hN_pos hQ_N_int hQ_N_fst hQ_N_snd
    let φ : (Fin N → S₂) → PiLp 2 (fun _ : Fin N ↦ E) := fun z ↦ WithLp.toLp 2 (fun i ↦ (z i).1)
    let T : Finset (PiLp 2 (fun _ : Fin N ↦ E)) := Finset.univ.image (fun m : Fin M ↦ φ (f m))
    have hCov : Metric.IsCover (Real.toNNReal (Real.sqrt N * (σ / 2)))
        (C N : Set (PiLp 2 (fun _ : Fin N ↦ E))) (T : Set (PiLp 2 (fun _ : Fin N ↦ E))) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro x hx
      obtain ⟨z_E, hz_E, rfl⟩ := hC N hNμ hx
      rw [measureTypeClassFinset_eq_map_of_compl_eq_zero hNμ hS₂, Finset.mem_coe,
        Finset.mem_map] at hz_E
      obtain ⟨z, hz_seq, rfl⟩ := hz_E
      obtain ⟨m, hm⟩ := hf_cov z hz_seq
      refine Set.mem_iUnion₂.mpr ⟨φ (f m), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ m)), ?_⟩
      rw [Metric.mem_closedBall, Real.coe_toNNReal _ (by positivity)]
      refine (Real.le_sqrt_of_sq_le ?_).trans_eq (Real.sqrt_sq (by positivity))
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      change dist (WithLp.toLp 2 fun i ↦ (z i).1) (φ (f m)) ^ 2 ≤ (N : ℝ) * (σ / 2) ^ 2
      have hdist_sq : dist (WithLp.toLp 2 fun i ↦ (z i).1) (φ (f m)) ^ 2 =
          ∑ i : Fin N, dist (z i).1 ((f m i).1) ^ 2 := by
        rw [dist_eq_norm, show (WithLp.toLp 2 fun i ↦ (z i).1) - φ (f m) =
            WithLp.toLp 2 (fun i ↦ (z i).1 - (f m i).1) from rfl, PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [dist_eq_norm]
      have hsum_emp : ∑ i : Fin N, dist (z i).1 ((f m i).1) ^ 2 = (N : ℝ) * distSqSum S₂ Q_N := by
        have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin N))
          (fun i ↦ (z i, f m i)) (fun i ↦ dist (z i).1 ((f m i).1) ^ 2)
        rw [← hfib, distSqSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        have hcongr : ∑ i ∈ Finset.univ.filter (fun j ↦ (z j, f m j) = ab),
            dist (z i).1 (f m i).1 ^ 2 =
            ∑ _i ∈ Finset.univ.filter (fun j ↦ (z j, f m j) = ab), dist ab.1.1 ab.2.1 ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hp := (Finset.mem_filter.mp hi).2; rw [Prod.mk.injEq] at hp; rw [hp.1, hp.2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hq := (mem_condSeqTypeClass_iff.mp hm) ab
        rw [← hq, empWeight_def, empCount_def, ← mul_assoc, mul_comm (N : ℝ) _,
          div_mul_cancel₀ _ hN_real_pos.ne']
      rw [hdist_sq, hsum_emp]
      exact mul_le_mul_of_nonneg_left hQ_dist_sq hN_real_pos.le
    have hcov_card : (Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt N * (σ / 2)))
        (C N : Set (PiLp 2 (fun _ : Fin N ↦ E)))).toNat ≤ M := by
      have hle : Metric.externalCoveringNumber (Real.toNNReal (Real.sqrt N * (σ / 2)))
          (C N : Set (PiLp 2 (fun _ : Fin N ↦ E))) ≤ (M : ℕ∞) :=
        hCov.externalCoveringNumber_le_encard.trans (by
          rw [Set.encard_coe_eq_coe_finsetCard]
          exact Nat.cast_le.mpr (Finset.card_image_le.trans (by simp)))
      exact (ENat.toNat_le_toNat hle (ENat.natCast_ne_top M)).trans_eq (ENat.toNat_natCast M)
    have hdud_le_M : dudleyCoveredIntegrand R N (C N) σ ≤
        Real.sqrt ((N : ℝ)⁻¹ * Real.log (M : ℝ)) :=
      sqrt_inv_mul_log_mono N ((min_le_right _ _).trans hcov_card)
    have hlogk : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    set A_val : ℝ := ((N : ℝ) + 1) ^ ((k : ℝ) ^ 2) *
      Real.exp ((N : ℝ) * discreteMutualInfo Q_N) * ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)
    have hA1 : 1 ≤ A_val := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith) (sq_nonneg _))
      (Real.one_le_exp (mul_nonneg hN_real_pos.le
        (discreteMutualInfo_nonneg hQ_N_int.isWeightVec))))
      (by linarith [mul_nonneg hN_real_pos.le hlogk])
    have hM_le : (M : ℝ) ≤ 3 * A_val := by
      have hceil_lt := Nat.ceil_lt_add_one (by linarith : 0 ≤ A_val)
      have hM_eq : (M : ℝ) = (Nat.ceil A_val : ℝ) + 1 := by dsimp only [M, A_val]; push_cast; rfl
      linarith
    have hlogM : (N : ℝ)⁻¹ * Real.log (M : ℝ) ≤ selfRateDistortion μ (σ / 2) + 3 * η := by
      have hM_pos : (0 : ℝ) < M := by positivity
      have hlog3A : Real.log (M : ℝ) ≤ Real.log 3 + ((k : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) +
          (N : ℝ) * discreteMutualInfo Q_N + Real.log ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)) := by
        calc Real.log (M : ℝ) ≤ Real.log (3 * A_val) := Real.log_le_log hM_pos hM_le
          _ = Real.log 3 + Real.log A_val := Real.log_mul (by norm_num) (by linarith)
          _ = Real.log 3 + ((k : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) +
                (N : ℝ) * discreteMutualInfo Q_N +
                Real.log ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)) := by
              congr 1; dsimp only [A_val]
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity),
                Real.log_rpow (by positivity), Real.log_exp]
      have hinv_tail := (hN_log N ((le_max_left _ _).trans hN)).2
      calc (N : ℝ)⁻¹ * Real.log (M : ℝ)
          ≤ (N : ℝ)⁻¹ * (Real.log 3 + ((k : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) +
              (N : ℝ) * discreteMutualInfo Q_N +
              Real.log ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1))) :=
            mul_le_mul_of_nonneg_left hlog3A (inv_nonneg.mpr hN_real_pos.le)
        _ = discreteMutualInfo Q_N + (N : ℝ)⁻¹ * (Real.log 3 +
              (k : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) +
              Real.log ((N : ℝ) * Real.log ((k : ℝ) + 1) + 1)) := by
            field_simp [hN_real_pos.ne']; ring
        _ ≤ (selfRateDistortion μ (σ / 2) + 2 * η) + η := add_le_add hQ_mi hinv_tail.le
        _ = selfRateDistortion μ (σ / 2) + 3 * η := by ring
    exact hdud_le_M.trans ((Real.sqrt_le_sqrt hlogM).trans
      ((sqrt_add_le_sqrt_add_sqrt (selfRateDistortion_nonneg μ _) (by positivity)).trans_eq
        (by congr 1; dsimp only [η]; rw [show 3 * (δ' ^ 2 / 3) = δ' ^ 2 by ring,
          Real.sqrt_sq hδ'.le])))

private lemma setIntegral_half_Ioi_eq_two_mul {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) :
    IntegrableOn (fun σ : ℝ ↦ g (σ / 2)) (Set.Ioi (0 : ℝ)) ∧
      ∫ σ in Set.Ioi (0 : ℝ), g (σ / 2) = 2 * ∫ τ in Set.Ioi (0 : ℝ), g τ := by
  have h1 := (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hg
  rw [← MeasureTheory.integrable_comp_mul_left_iff _ (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)] at h1
  have hind_eq : (fun σ : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g ((2 : ℝ)⁻¹ * σ)) =
      (Set.Ioi (0 : ℝ)).indicator (fun σ ↦ g (σ / 2)) := by
    ext σ; by_cases hσ : 0 < σ
    · simp [Set.mem_Ioi, hσ, div_eq_inv_mul, mul_pos (by positivity : (0 : ℝ) < 2⁻¹) hσ]
    · have h2 : ¬ 0 < (2 : ℝ)⁻¹ * σ := fun h ↦ hσ (by linarith)
      simp [Set.mem_Ioi, hσ, h2]
  rw [hind_eq, MeasureTheory.integrable_indicator_iff measurableSet_Ioi] at h1
  refine ⟨h1, ?_⟩
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← hind_eq,
    MeasureTheory.Measure.integral_comp_mul_left ((Set.Ioi (0 : ℝ)).indicator g) (2 : ℝ)⁻¹]
  rw [inv_inv, abs_of_pos zero_lt_two, smul_eq_mul,
    MeasureTheory.integral_indicator measurableSet_Ioi]

private lemma infoConstrainedOT_le_mul_integral_param_rational
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ_rat : IsRationalMeasure μ)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 < K)
    (hDudley : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F) {D : ℝ},
      0 ≤ D → (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ D) →
      ProbabilityTheory.gaussianWidthFinset A ≤
        K * ProbabilityTheory.dudleyEntropyIntegral D (A : Set F)) :
    infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
      2 * K * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) := by
  classical
  have _ := hμ_rat.isProbabilityMeasure
  have hμ_int : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ := hμ_rat.integrable _
  obtain ⟨_, hμN⟩ := isRationalMeasure_iff.mp hμ_rat
  let S₂ : Finset E := hμN.finite_atoms.toFinset
  have hS₂ : μ (S₂ : Set E)ᶜ = 0 :=
    hμN.compl_eq_zero_of_atoms_subset fun z hz ↦ hμN.finite_atoms.mem_toFinset.mpr hz
  have hS₂_ne : S₂.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hS₂
  let D₀ : ℝ := S₂.sup' hS₂_ne fun a ↦ S₂.sup' hS₂_ne fun b ↦ dist a b
  let C_S : ℝ := S₂.sup' hS₂_ne fun a ↦ ‖a‖
  have hD₀_nn : 0 ≤ D₀ := let ⟨a₀, ha₀⟩ := hS₂_ne
    dist_nonneg.trans ((Finset.le_sup' (fun b ↦ dist a₀ b) ha₀).trans
      (Finset.le_sup' (fun a ↦ S₂.sup' hS₂_ne fun b ↦ dist a b) ha₀))
  refine le_of_forall_pos_le_add fun η_tot hη_tot ↦ ?_
  set M₂ : ℝ := Real.sqrt (∫ z : E, ‖z‖ ^ 2 ∂μ)
  set δ'' : ℝ := η_tot / 2
  set ε : ℝ := η_tot / (2 * (M₂ + C_S * Real.sqrt 2 + 1))
  have hM₂_nn : 0 ≤ M₂ := Real.sqrt_nonneg _
  have hC_S_nn : 0 ≤ C_S :=
    let ⟨a₀, ha₀⟩ := hS₂_ne; (norm_nonneg a₀).trans (Finset.le_sup' (fun a ↦ ‖a‖) ha₀)
  have hden_pos : 0 < M₂ + C_S * Real.sqrt 2 + 1 := by positivity
  have hε_pos : 0 < ε := div_pos hη_tot (by positivity)
  obtain ⟨γ_bar, π₀, hγ_bar, hπ₀, _, hπ₀_dist⟩ :=
    exists_isRationalMeasure_coupling_dist_sq_le (integrable_norm_sq_stdGaussian (E := E)) hε_pos
  have _ := hγ_bar.isProbabilityMeasure
  have hγ_bar_int : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ_bar := hγ_bar.integrable _
  have hOT_le : infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
      infoConstrainedOT γ_bar μ R + ε * M₂ := by
    have h := abs_infoConstrainedOT_sub_le_of_isCoupling_left
      integrable_norm_sq_stdGaussian hγ_bar_int hμ_int hπ₀ hε_pos.le hπ₀_dist R
    rw [abs_sub_le_iff] at h; linarith
  let u : Filter ℕ := atTop ⊓ 𝓟 (commonMeasureIntMultiples γ_bar μ)
  have _ := neBot_atTop_inf_commonMeasureIntMultiples hγ_bar hμ_rat
  have _ : u.IsCountablyGenerated := inferInstance
  let C_N : ∀ N : ℕ, Finset (PiLp 2 (fun _ : Fin N ↦ E)) :=
    fun N ↦ (measureTypeClassFinset N μ).image (WithLp.toLp 2)
  have hev_lb : ∀ᶠ N in u, infoConstrainedOT γ_bar μ R - δ'' ≤
      liftingSampleExpectation γ_bar μ R N := by
    have hlt : infoConstrainedOT γ_bar μ R - δ'' < infoConstrainedOT γ_bar μ R := by
      dsimp only [δ'']; linarith
    filter_upwards [(tendsto_liftingSampleExpectation hγ_bar hμ_rat hR).eventually
      (Ici_mem_nhds hlt)] with N hN using hN
  have hπ₀_swap : TauCeti.IsCoupling (π₀.map Prod.swap) γ_bar (ProbabilityTheory.stdGaussian E) :=
    TauCeti.isCoupling_map_swap_iff.2 hπ₀
  have hπ₀_swap_dist : ∫ p : E × E, dist p.1 p.2 ^ 2 ∂(π₀.map Prod.swap) ≤ ε ^ 2 := by
    have hint_sw :=
      integrable_dist_sq_of_isCoupling hπ₀_swap hγ_bar_int integrable_norm_sq_stdGaussian
    rw [integral_map measurable_swap.aemeasurable hint_sw.aestronglyMeasurable]
    exact (integral_congr_ae (ae_of_all _ fun p ↦ by simp [dist_comm])).trans_le hπ₀_dist
  have hev_coup := exists_eventually_isCoupling_uniformTypeClassMeasure_pi
    integrable_norm_sq_stdGaussian hγ_bar hπ₀_swap hε_pos.le hπ₀_swap_dist (sq_pos_of_pos hε_pos)
  have hev_mem : ∀ᶠ N in u, N ∈ commonMeasureIntMultiples γ_bar μ :=
    mem_inf_of_right (mem_principal_self _)
  have hev_ub : ∀ᶠ N in u, 0 < N ∧ liftingSampleExpectation γ_bar μ R N ≤
      K * (∫ σ in Set.Ioc 0 D₀, dudleyCoveredIntegrand R N (C_N N) σ) +
        C_S * Real.sqrt (2 * ε ^ 2) := by
    filter_upwards [mem_inf_of_left hev_coup, hev_mem] with N hcoup hNI
    obtain ⟨hNγ, hNμ⟩ := mem_commonMeasureIntMultiples_iff.mp hNI
    obtain ⟨ρ_N, hρ_N, hdist_int, hdist_le⟩ := hcoup hNγ
    exact ⟨hNγ.pos, liftingSampleExpectation_le_dudleyCoveredIntegrand hS₂ hS₂_ne hR hK hDudley
      hNγ hNμ (C_N N) (fun z hz ↦ Finset.mem_image_of_mem _ hz) hρ_N hdist_int
      (hdist_le.trans_eq (by ring))⟩
  set L_val : ℝ := (infoConstrainedOT γ_bar μ R - δ'' - C_S * Real.sqrt (2 * ε ^ 2)) / K
  set B_const : ℝ := D₀ * Real.sqrt R - L_val
  have hev_int_bd : ∀ᶠ N in u, 0 < N ∧
      D₀ * Real.sqrt R - ∫ σ in Set.Ioc 0 D₀, dudleyCoveredIntegrand R N (C_N N) σ ≤ B_const := by
    filter_upwards [hev_lb, hev_ub] with N h1 ⟨hNpos, h2⟩
    have hK_le : L_val ≤ ∫ σ in Set.Ioc 0 D₀, dudleyCoveredIntegrand R N (C_N N) σ :=
      (div_le_iff₀ hK).mpr (by linarith)
    exact ⟨hNpos, by linarith⟩
  have hB_nn : 0 ≤ B_const := by
    obtain ⟨N, hNpos, hN_bd⟩ := hev_int_bd.exists
    have hint_le :
        ∫ σ in Set.Ioc 0 D₀, dudleyCoveredIntegrand R N (C_N N) σ ≤ D₀ * Real.sqrt R :=
      (setIntegral_mono_on (integrableOn_dudleyCoveredIntegrand hR hNpos (C_N N) D₀)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun σ _ ↦
          dudleyCoveredIntegrand_le_sqrt hR hNpos (C_N N) σ).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hD₀_nn, sub_zero, smul_eq_mul])
    linarith
  let f : ℕ → ℝ → ℝ≥0∞ := fun N σ ↦
    ENNReal.ofReal (Real.sqrt R - dudleyCoveredIntegrand R N (C_N N) σ)
  have hf_meas : ∀ N, Measurable (f N) := fun N ↦
    (measurable_const.sub (antitone_dudleyCoveredIntegrand R N (C_N N)).measurable).ennreal_ofReal
  have hliminf_rhs : Filter.liminf (fun N ↦ ∫⁻ σ in Set.Ioc 0 D₀, f N σ) u ≤
      ENNReal.ofReal B_const := by
    refine Filter.liminf_le_of_frequently_le (Filter.Eventually.frequently ?_)
    filter_upwards [hev_int_bd] with N ⟨hNpos, hNbd⟩
    have hint_N := integrableOn_dudleyCoveredIntegrand hR hNpos (C_N N) D₀
    have hsub_int : IntegrableOn (fun σ ↦ Real.sqrt R - dudleyCoveredIntegrand R N (C_N N) σ)
        (Set.Ioc 0 D₀) := (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hint_N
    have hnn_N : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 D₀)]
        fun σ ↦ Real.sqrt R - dudleyCoveredIntegrand R N (C_N N) σ :=
      ae_of_all _ fun σ ↦ sub_nonneg.mpr (dudleyCoveredIntegrand_le_sqrt hR hNpos (C_N N) σ)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hnn_N,
      integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_N,
      setIntegral_const, Real.volume_real_Ioc_of_le hD₀_nn, sub_zero, smul_eq_mul]
    exact ENNReal.ofReal_le_ofReal hNbd
  let φ : ℝ → ℝ := fun σ ↦ Real.sqrt (min R (selfRateDistortion μ (σ / 2)))
  have hpt_liminf : ∀ᵐ σ ∂volume.restrict (Set.Ioc 0 D₀),
      ENNReal.ofReal (Real.sqrt R - φ σ) ≤ Filter.liminf (fun N ↦ f N σ) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    refine ENNReal.le_of_forall_pos_le_add fun δ' hδ' _ ↦ ?_
    have hev_σ := eventually_dudleyCoveredIntegrand_le_of_isRationalMeasure hμ_rat hR hσ.1
      (NNReal.coe_pos.mpr hδ') C_N fun N _ ↦ by dsimp only [C_N]; rw [Finset.coe_image]
    have hlim_δ' : ENNReal.ofReal (Real.sqrt R - φ σ - (δ' : ℝ)) ≤
        Filter.liminf (fun N ↦ f N σ) u := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [mem_inf_of_left hev_σ, hev_mem] with N hN hNI
      have hN_le := hN (mem_commonMeasureIntMultiples_iff.mp hNI).2
      exact ENNReal.ofReal_le_ofReal (by dsimp only [φ]; linarith)
    calc ENNReal.ofReal (Real.sqrt R - φ σ)
        ≤ ENNReal.ofReal ((Real.sqrt R - φ σ - (δ' : ℝ)) + (δ' : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (Real.sqrt R - φ σ - (δ' : ℝ)) + ENNReal.ofReal (δ' : ℝ) :=
          ENNReal.ofReal_add_le
      _ ≤ Filter.liminf (fun N ↦ f N σ) u + (δ' : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hlim_δ' le_rfl
  obtain ⟨hφ_int_Ioi, hφ_scale⟩ :=
    setIntegral_half_Ioi_eq_two_mul (integrableOn_sqrt_min_selfRateDistortion hμ_int R)
  have hφ_int_Ioc : IntegrableOn φ (Set.Ioc 0 D₀) := hφ_int_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hlhs_eq : ∫⁻ σ in Set.Ioc 0 D₀, ENNReal.ofReal (Real.sqrt R - φ σ) =
      ENNReal.ofReal (D₀ * Real.sqrt R - ∫ σ in Set.Ioc 0 D₀, φ σ) := by
    have hsub_int : IntegrableOn (fun σ ↦ Real.sqrt R - φ σ) (Set.Ioc 0 D₀) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hφ_int_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 D₀)] fun σ ↦ Real.sqrt R - φ σ :=
      ae_of_all _ fun σ ↦ sub_nonneg.mpr (Real.sqrt_le_sqrt (min_le_left R _))
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hnn,
      integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hφ_int_Ioc,
      setIntegral_const, Real.volume_real_Ioc_of_le hD₀_nn, sub_zero, smul_eq_mul]
  have henn_ineq : ENNReal.ofReal (D₀ * Real.sqrt R - ∫ σ in Set.Ioc 0 D₀, φ σ) ≤
      ENNReal.ofReal B_const :=
    hlhs_eq.symm.trans_le ((lintegral_mono_ae hpt_liminf).trans
      ((MeasureTheory.lintegral_liminf_le (u := u) hf_meas).trans hliminf_rhs))
  rw [ENNReal.ofReal_le_ofReal_iff hB_nn] at henn_ineq
  have hOT_gamma_le : infoConstrainedOT γ_bar μ R ≤
      K * (∫ σ in Set.Ioc 0 D₀, φ σ) + C_S * Real.sqrt (2 * ε ^ 2) + δ'' := by
    have hL_le : L_val ≤ ∫ σ in Set.Ioc 0 D₀, φ σ := by dsimp only [B_const] at henn_ineq; linarith
    have hmul : K * L_val ≤ K * ∫ σ in Set.Ioc 0 D₀, φ σ := mul_le_mul_of_nonneg_left hL_le hK.le
    rw [show K * L_val = infoConstrainedOT γ_bar μ R - δ'' - C_S * Real.sqrt (2 * ε ^ 2) from
      mul_div_cancel₀ _ hK.ne'] at hmul
    linarith
  have hIoc_le_Ioi : ∫ σ in Set.Ioc 0 D₀, φ σ ≤
      2 * ∫ τ in Set.Ioi (0 : ℝ), Real.sqrt (min R (selfRateDistortion μ τ)) :=
    (MeasureTheory.setIntegral_mono_set hφ_int_Ioi (ae_of_all _ fun σ ↦ Real.sqrt_nonneg _)
      Set.Ioc_subset_Ioi_self.eventuallySubset).trans_eq hφ_scale
  have herr_le : ε * M₂ + C_S * Real.sqrt (2 * ε ^ 2) + δ'' ≤ η_tot := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hε_pos.le]
    have h1 : ε * M₂ + C_S * (Real.sqrt 2 * ε) ≤ η_tot / 2 :=
      (show ε * M₂ + C_S * (Real.sqrt 2 * ε) = ε * (M₂ + C_S * Real.sqrt 2) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (by linarith : M₂ + C_S * Real.sqrt 2 ≤
          M₂ + C_S * Real.sqrt 2 + 1) hε_pos.le).trans_eq
          (by dsimp only [ε]; field_simp [hden_pos.ne']))
    dsimp only [δ'']; linarith
  have hK_int : K * ∫ σ in Set.Ioc 0 D₀, φ σ ≤
      2 * K * ∫ τ in Set.Ioi (0 : ℝ), Real.sqrt (min R (selfRateDistortion μ τ)) :=
    (mul_le_mul_of_nonneg_left hIoc_le_Ioi hK.le).trans_eq (by ring)
  linarith

private lemma infoConstrainedOT_stdGaussian_zero
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] :
    infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ 0 = 0 := by
  rw [infoConstrainedOT_def]
  have hcenter : ∀ z : E, ∫ y : E, ⟪y, z⟫ ∂ProbabilityTheory.stdGaussian E = 0 := fun z ↦
    (integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm z y)).trans
      (integral_strongDual_stdGaussian (innerSL ℝ z))
  have hzero : ∀ ρ ∈ admissibleInfoCouplings (ProbabilityTheory.stdGaussian E) μ 0,
      ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ = 0 := fun ρ hρ ↦ by
    rw [mem_admissibleInfoCouplings_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hρ
    have _ := hρ.1.isProbabilityMeasure
    have hprod := InformationTheory.mutualInfo_eq_zero_iff.mp hρ.2
    rw [hρ.1.fst_eq, hρ.1.snd_eq] at hprod; rw [hprod]
    exact integral_inner_prod_eq_zero hcenter
  refine le_antisymm (csSup_le (Set.Nonempty.image _
    ⟨(ProbabilityTheory.stdGaussian E).prod μ, prod_mem_admissibleInfoCouplings _ μ 0⟩) ?_) ?_
  · rintro _ ⟨ρ, hρ, rfl⟩; exact (hzero ρ hρ).le
  · refine le_csSup ⟨0, ?_⟩ ⟨(ProbabilityTheory.stdGaussian E).prod μ,
      prod_mem_admissibleInfoCouplings _ μ 0, integral_inner_prod_eq_zero hcenter⟩
    rintro _ ⟨ρ, hρ, rfl⟩; exact (hzero ρ hρ).le

end ExternalCoveringAndFatou

section MainTheorems

/-- **Parametric Dudley metric entropy upper bound for information-constrained optimal
transport**: for any finite-dimensional Borel real inner product space `E`, any probability
measure `μ` on `E` with finite second moment, any mutual-information budget `R ≥ 0`, and any
constant `K > 0` for which `gaussianWidthFinset A ≤ K * dudleyEntropyIntegral D (A : Set F)`
holds across all finite subsets `A` of finite-dimensional real inner product spaces `F`,
`infoConstrainedOT (stdGaussian E) μ R ≤ 2 * K * ∫ σ in Ioi 0, √(min R (selfRateDistortion μ σ))`.
-/
theorem infoConstrainedOT_le_mul_integral_param
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {R : ℝ} (hR : 0 ≤ R)
    {K : ℝ} (hK : 0 < K)
    (hDudley : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F) {D : ℝ},
      0 ≤ D → (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ D) →
      ProbabilityTheory.gaussianWidthFinset A ≤
        K * ProbabilityTheory.dudleyEntropyIntegral D (A : Set F)) :
    infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
      2 * K * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [infoConstrainedOT_stdGaussian_zero]
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.sqrt_nonneg _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set Mγ : ℝ := Real.sqrt (∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E)
  set C_err : ℝ := Mγ + 4 * K * Real.sqrt (max R 0) + 1
  have hMγ_nn : 0 ≤ Mγ := Real.sqrt_nonneg _
  have hC_err_pos : 0 < C_err := by positivity
  set ε : ℝ := δ / C_err
  have hε_pos : 0 < ε := div_pos hδ hC_err_pos
  obtain ⟨ν, π₀, hν_rat, hπ₀, _, hdist⟩ := exists_isRationalMeasure_coupling_dist_sq_le hμ hε_pos
  have _ := hν_rat.isProbabilityMeasure
  have hν_int : Integrable (fun z : E ↦ ‖z‖ ^ 2) ν := hν_rat.integrable _
  have hOT_le : infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) ν R + ε * Mγ := by
    have h := abs_infoConstrainedOT_sub_le_of_isCoupling_right
      integrable_norm_sq_stdGaussian hμ hν_int hπ₀ hε_pos.le hdist R
    rw [abs_sub_le_iff] at h; linarith
  have hν_bd := infoConstrainedOT_le_mul_integral_param_rational hν_rat hR_pos.le hK hDudley
  have hRD_le : (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion ν σ))) ≤
      (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ))) +
        2 * ε * Real.sqrt (max R 0) := by
    have h := abs_setIntegral_sqrt_min_selfRateDistortion_sub_le
      hμ hν_int hπ₀ hε_pos.le hdist R
    rw [abs_sub_le_iff] at h; linarith
  have herr_le : ε * Mγ + 2 * K * (2 * ε * Real.sqrt (max R 0)) ≤ δ :=
    (show ε * Mγ + 2 * K * (2 * ε * Real.sqrt (max R 0)) =
        ε * (Mγ + 4 * K * Real.sqrt (max R 0)) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (by dsimp only [C_err]; linarith) hε_pos.le).trans_eq
        (div_mul_cancel₀ δ hC_err_pos.ne'))
  have hK_rd := mul_le_mul_of_nonneg_left hRD_le (by positivity : 0 ≤ 2 * K)
  linarith

/-- **Unconditional Dudley rate-distortion integral upper bound for information-constrained optimal
transport**: for any finite-dimensional Borel real inner product space `E`, any probability
measure `μ` on `E` with finite second moment, and any mutual-information budget `R ≥ 0`,
`infoConstrainedOT (stdGaussian E) μ R ≤ 24 * ∫ σ in Ioi 0, √(min R (selfRateDistortion μ σ))`.
-/
theorem infoConstrainedOT_le_mul_integral
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {R : ℝ} (hR : 0 ≤ R) :
    infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
      24 * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) :=
  (infoConstrainedOT_le_mul_integral_param hμ hR (by norm_num : (0 : ℝ) < 12)
    gaussianWidthFinset_le_twelve_mul_dudleyEntropyIntegral).trans_eq (by ring)

end MainTheorems

end Papers.arxiv_2604_14061

end
