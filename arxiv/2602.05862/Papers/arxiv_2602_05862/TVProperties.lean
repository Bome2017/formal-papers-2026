module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.Defs

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Analytical Properties of Blurred Total Variation Distance

This module formalizes the variational characterization of total variation over continuous `[0, 1]`
test functions, the translation continuity of kernel smoothing, the fundamental bandwidth properties
of blurred total variation (domination by TV, right-continuity at `0`, vanishing as `h → ∞`, and
continuity on `[0, ∞)`), and monotonicity with respect to bandwidth for the Gaussian kernel.

## Main declarations

- `Papers.«arxiv-2602.05862».sSup_continuous_abs_integral_sub_eq_probTvDist`
- `Papers.«arxiv-2602.05862».tendsto_probTvDist_dirac_conv_self`
- `Papers.«arxiv-2602.05862».tendsto_sSup_probTvDist_dirac_conv`
- `Papers.«arxiv-2602.05862».exists_pos_forall_norm_sub_le_probTvDist_dirac_conv`
- `Papers.«arxiv-2602.05862».blurredTvDist_le_probTvDist`
- `Papers.«arxiv-2602.05862».tendsto_blurredTvDist_zero`
- `Papers.«arxiv-2602.05862».tendsto_blurredTvDist_zero_nhdsGT`
- `Papers.«arxiv-2602.05862».tendsto_blurredTvDist_atTop`
- `Papers.«arxiv-2602.05862».continuousOn_blurredTvDist`
- `Papers.«arxiv-2602.05862».blurredTvDist_gaussian_antitone`
- `Papers.«arxiv-2602.05862».antitoneOn_blurredTvDist_gaussian`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - Equation `\label{eqn:TV_as_sup_continuous}`: `sSup_continuous_abs_integral_sub_eq_probTvDist`.
  - Lemma `\label{lem:dtv_pointmass}`: `tendsto_probTvDist_dirac_conv_self`,
    `tendsto_sSup_probTvDist_dirac_conv`, `exists_pos_forall_norm_sub_le_probTvDist_dirac_conv`.
  - Proposition `\label{prop:blurred_tv&tv_properties}`: `blurredTvDist_le_probTvDist`,
    `tendsto_blurredTvDist_zero`, `tendsto_blurredTvDist_atTop`, `continuousOn_blurredTvDist`.
  - Proposition `\label{prop:gaussian_monotonicity}`: `blurredTvDist_gaussian_antitone`,
    `antitoneOn_blurredTvDist_gaussian`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section ContinuousVariationalTV

/-- Variational duality of `probTvDist` on `EuclideanSpace ℝ (Fin d)` over continuous `[0, 1]`
test functions (`\label{eqn:TV_as_sup_continuous}`). -/
theorem sSup_continuous_abs_integral_sub_eq_probTvDist {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q =
      sSup { r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ r = |∫ x, f x ∂P - ∫ x, f x ∂Q| } := by
  let S : Set ℝ := { r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
    Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ r = |∫ x, f x ∂P - ∫ x, f x ∂Q| }
  have hne : S.Nonempty :=
    ⟨0, fun _ ↦ 0, continuous_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hle : ∀ r ∈ S, r ≤ probTvDist P Q := by
    rintro _ ⟨f, hf, hf01, rfl⟩
    exact abs_integral_sub_le_probTvDist hf.measurable hf01
  have hbdd : BddAbove S := ⟨probTvDist P Q, hle⟩
  refine le_antisymm ?_ (csSup_le hne hle)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  have hδ : ENNReal.ofReal (ε / 3) ≠ 0 := by simp [hε3]
  let SA : Set ℝ :=
    { r : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧ r = P.real A - Q.real A }
  have hSA_ne : SA.Nonempty := ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hlt : probTvDist P Q - ε / 3 < sSup SA := by
    rw [← probTvDist_eq_iSup_sub (by simp)]
    linarith
  obtain ⟨_, ⟨A, hA, rfl⟩, hA_gt⟩ := exists_lt_of_lt_csSup hSA_ne hlt
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := P + Q
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  obtain ⟨K, hKA, hKc, hμK⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) hδ
  obtain ⟨U, hAU, hUo, _, hμU⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ A) hδ
  have hdisj : Disjoint K Uᶜ := disjoint_compl_right_iff_subset.2 (hKA.trans hAU)
  obtain ⟨f, hf0, hf1, hf01'⟩ :=
    exists_continuous_zero_one_of_isCompact' hKc hUo.isClosed_compl hdisj
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦ hf01' x
  have hf_int (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
      Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) R :=
    Integrable.of_bound f.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hf01 x).1], (hf01 x).2⟩)
  have hPK : P.real K ≤ ∫ x, f x ∂P := by
    calc P.real K = ∫ x in K, (1 : ℝ) ∂P := by simp [measureReal_def]
      _ = ∫ x in K, f x ∂P :=
          setIntegral_congr_fun hKc.measurableSet fun x hx ↦ (hf1 hx).symm
      _ ≤ ∫ x, f x ∂P :=
          setIntegral_le_integral (hf_int P) (Eventually.of_forall fun x ↦ (hf01 x).1)
  have hQU : ∫ x, f x ∂Q ≤ Q.real U := by
    calc ∫ x, f x ∂Q = ∫ x in U, f x ∂Q := by
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf0 hx
      _ ≤ ∫ x in U, (1 : ℝ) ∂Q := by
          refine setIntegral_mono_on (hf_int Q).integrableOn
            (integrableOn_const (hs := measure_ne_top Q U)) hUo.measurableSet fun x _ ↦
            (hf01 x).2
      _ = Q.real U := by simp [measureReal_def]
  have hPAK : P.real (A \ K) < ε / 3 := by
    have h1 : P (A \ K) ≤ μ (A \ K) := le_add_right le_rfl
    have h2 : P (A \ K) < ENNReal.ofReal (ε / 3) := h1.trans_lt hμK
    have h3 : (P (A \ K)).toReal < (ENNReal.ofReal (ε / 3)).toReal :=
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h2
    rwa [← measureReal_def, ENNReal.toReal_ofReal hε3.le] at h3
  have hQUA : Q.real (U \ A) < ε / 3 := by
    have h1 : Q (U \ A) ≤ μ (U \ A) := le_add_left le_rfl
    have h2 : Q (U \ A) < ENNReal.ofReal (ε / 3) := h1.trans_lt hμU
    have h3 : (Q (U \ A)).toReal < (ENNReal.ofReal (ε / 3)).toReal :=
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h2
    rwa [← measureReal_def, ENNReal.toReal_ofReal hε3.le] at h3
  have hPA : P.real A - P.real K = P.real (A \ K) := by
    rw [measureReal_sdiff hKA hKc.measurableSet]
  have hQU' : Q.real U - Q.real A = Q.real (U \ A) := by
    rw [measureReal_sdiff hAU hA]
  have hmem : |∫ x, f x ∂P - ∫ x, f x ∂Q| ∈ S :=
    ⟨f, f.continuous, hf01, rfl⟩
  have hsup : |∫ x, f x ∂P - ∫ x, f x ∂Q| ≤ sSup S := le_csSup hbdd hmem
  have hineq : P.real A - Q.real A - 2 * (ε / 3) < ∫ x, f x ∂P - ∫ x, f x ∂Q := by
    linarith
  have habs : ∫ x, f x ∂P - ∫ x, f x ∂Q ≤ |∫ x, f x ∂P - ∫ x, f x ∂Q| := le_abs_self _
  linarith

end ContinuousVariationalTV

section PointmassTranslation

private lemma scaledKernelMeasure_one {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaledKernelMeasure ψ 1 = kernelMeasure ψ := by
  rw [scaledKernelMeasure_def]
  simp [one_smul]

private lemma scaledKernel_one {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    scaledKernel d ψ 1 u = ψ u := by
  simp [scaledKernel_def]

/-- Exact `L¹` integral representation of
`probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ)`. -/
theorem probTvDist_dirac_conv_self_eq_half_integral_abs_sub {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (v : EuclideanSpace ℝ (Fin d)) :
    probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ) =
      (1 / 2 : ℝ) * ∫ z, |ψ (z - v) - ψ z| := by
  have hblur := blurredTvDist_eq_half_integral_abs_sub
    (Measure.dirac v) (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) hψ one_pos
  have h1 : blurredTvDist (Measure.dirac v) (Measure.dirac 0) ψ 1 =
      probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ) := by
    have := hψ.isProbabilityMeasure_kernelMeasure
    rw [blurredTvDist_of_pos _ _ _ one_pos, scaledKernelMeasure_one, Measure.dirac_zero_conv]
  have hdv (w z : EuclideanSpace ℝ (Fin d)) :
      blurredDensity (Measure.dirac w) ψ 1 z = ψ (z - w) := by
    have hsm : StronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ scaledKernel d ψ 1 (z - x)) :=
      ((isKernel_scaledKernel hψ one_pos).measurable.comp
        (measurable_const.sub measurable_id)).stronglyMeasurable
    rw [blurredDensity_def, integral_dirac' (fun x ↦ scaledKernel d ψ 1 (z - x)) w hsm]
    exact scaledKernel_one ψ (z - w)
  rw [← h1, hblur]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [hdv v z, hdv 0 z, sub_zero]

/-- Kernel translation continuity at `0` (`\label{lem:dtv_pointmass}`):
`probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ) → 0` as `v → 0`. -/
theorem tendsto_probTvDist_dirac_conv_self {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) :
    Tendsto (fun v : EuclideanSpace ℝ (Fin d) ↦
        probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ))
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hg_supp, hg_sub, hg_cont, hg_int⟩ :=
    hψ.integrable.exists_hasCompactSupport_integral_sub_le
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hε3
  have hg_sub' : ∫ z, |ψ z - g z| ≤ ε / 3 := by
    simpa [Real.norm_eq_abs] using hg_sub
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport g
  have hK_cpt : IsCompact K := hg_supp
  obtain ⟨R, hKR⟩ := hK_cpt.isBounded.subset_closedBall 0
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).indicator fun _ ↦ 2 * M
  have hbound_int : Integrable bound (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
    exact integrableOn_const (C := 2 * M)
      (hs := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).measure_lt_top.ne)
  have hF_tendsto :
      Tendsto (fun v : EuclideanSpace ℝ (Fin d) ↦ ∫ z, |g (z - v) - g z|) (𝓝 0) (𝓝 0) := by
    have hlim_int : ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) = 0 := integral_zero _ _
    rw [← hlim_int]
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun v ↦
        ((hg_cont.comp (continuous_id.sub continuous_const)).sub hg_cont).abs.aestronglyMeasurable)
      ?_ hbound_int ?_
    · filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one]
        with v hv
      refine Eventually.of_forall fun z ↦ ?_
      have hv1 : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      rw [Real.norm_eq_abs, abs_abs]
      dsimp only [bound]
      by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
      · rw [Set.indicator_of_mem hz]
        have hg1 : |g (z - v)| ≤ M := by
          simpa [Real.norm_eq_abs] using hM (z - v)
        have hg2 : |g z| ≤ M := by
          simpa [Real.norm_eq_abs] using hM z
        calc |g (z - v) - g z| ≤ |g (z - v)| + |g z| := abs_sub _ _
          _ ≤ M + M := add_le_add hg1 hg2
          _ = 2 * M := by ring
      · rw [Set.indicator_of_notMem hz]
        have hz_norm : R + 1 < ‖z‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz
        have hgz : g z = 0 := by
          by_contra hne
          have hmem : z ∈ K := subset_tsupport g (Function.mem_support.2 hne)
          have hle : ‖z‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hKR hmem
          linarith
        have hgzv : g (z - v) = 0 := by
          by_contra hne
          have hmem : z - v ∈ K := subset_tsupport g (Function.mem_support.2 hne)
          have hle : ‖z - v‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hKR hmem
          have htri : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by
            simpa using norm_le_norm_sub_add z v
          linarith
        simp [hgz, hgzv]
    · refine Eventually.of_forall fun z ↦ ?_
      have hsub : Tendsto (fun v : EuclideanSpace ℝ (Fin d) ↦ z - v) (𝓝 0) (𝓝 (z - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at hsub
      have hcont : Tendsto (fun v : EuclideanSpace ℝ (Fin d) ↦ |g (z - v) - g z|) (𝓝 0)
          (𝓝 |g z - g z|) :=
        (((hg_cont.continuousAt.tendsto.comp hsub).sub tendsto_const_nhds).abs)
      simpa using hcont
  have hF_small : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ∫ z, |g (z - v) - g z| < ε / 3 :=
    hF_tendsto.eventually (gt_mem_nhds hε3)
  filter_upwards [hF_small] with v hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probTvDist_nonneg _ _),
    probTvDist_dirac_conv_self_eq_half_integral_abs_sub hψ v]
  have hψ_v : Integrable (fun z ↦ ψ (z - v)) := hψ.integrable.comp_sub_right v
  have hg_v : Integrable (fun z ↦ g (z - v)) := hg_int.comp_sub_right v
  have h1 : Integrable (fun z ↦ |ψ (z - v) - g (z - v)|) := (hψ_v.sub hg_v).abs
  have h2 : Integrable (fun z ↦ |g (z - v) - g z|) := (hg_v.sub hg_int).abs
  have h3 : Integrable (fun z ↦ |g z - ψ z|) := (hg_int.sub hψ.integrable).abs
  have hmono : ∫ z, |ψ (z - v) - ψ z| ≤
      ∫ z, (|ψ (z - v) - g (z - v)| + |g (z - v) - g z| + |g z - ψ z|) := by
    refine integral_mono ((hψ_v.sub hψ.integrable).abs) ((h1.add h2).add h3) fun z ↦ ?_
    calc |ψ (z - v) - ψ z|
        ≤ |ψ (z - v) - g (z - v)| + |g (z - v) - ψ z| := abs_sub_le _ _ _
      _ ≤ |ψ (z - v) - g (z - v)| + (|g (z - v) - g z| + |g z - ψ z|) := by
          gcongr; exact abs_sub_le _ _ _
      _ = |ψ (z - v) - g (z - v)| + |g (z - v) - g z| + |g z - ψ z| := by ring
  have hadd1 := integral_add (h1.add h2) h3
  have hadd2 := integral_add h1 h2
  dsimp only [Pi.add_apply] at hadd1 hadd2
  have htr1 : ∫ z, |ψ (z - v) - g (z - v)| = ∫ z, |ψ z - g z| :=
    integral_sub_right_eq_self (fun z ↦ |ψ z - g z|) v
  have htr3 : ∫ z, |g z - ψ z| = ∫ z, |ψ z - g z| := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ abs_sub_comm _ _)
  linarith

/-- Uniform `ε`-`δ` translation continuity of
`probTvDist (Measure.dirac x ∗ kernelMeasure ψ) (Measure.dirac y ∗ kernelMeasure ψ)`
(`\label{lem:dtv_pointmass}`). -/
theorem exists_pos_forall_norm_sub_le_probTvDist_dirac_conv {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x y : EuclideanSpace ℝ (Fin d), ‖x - y‖ ≤ r →
      probTvDist (Measure.dirac x ∗ kernelMeasure ψ) (Measure.dirac y ∗ kernelMeasure ψ) ≤ ε := by
  have hnhds : { v : EuclideanSpace ℝ (Fin d) |
      probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ) < ε } ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    (tendsto_probTvDist_dirac_conv_self hψ).eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨δ / 2, half_pos hδ, fun x y hxy ↦ ?_⟩
  have := hψ.isProbabilityMeasure_kernelMeasure
  rw [probTvDist_dirac_conv_dirac_conv]
  have hmem : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  exact (hball hmem).le

/-- Supremum-over-pairs formulation of Lemma `\label{lem:dtv_pointmass}`. -/
theorem tendsto_sSup_probTvDist_dirac_conv {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) :
    Tendsto (fun r : ℝ ↦ sSup { t : ℝ | ∃ x y : EuclideanSpace ℝ (Fin d),
        ‖x - y‖ ≤ r ∧
          t = probTvDist (Measure.dirac x ∗ kernelMeasure ψ)
            (Measure.dirac y ∗ kernelMeasure ψ) })
      (𝓝[>] 0) (𝓝 0) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  let S (r : ℝ) : Set ℝ := { t : ℝ | ∃ x y : EuclideanSpace ℝ (Fin d),
    ‖x - y‖ ≤ r ∧
      t = probTvDist (Measure.dirac x ∗ kernelMeasure ψ) (Measure.dirac y ∗ kernelMeasure ψ) }
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, hbound⟩ := exists_pos_forall_norm_sub_le_probTvDist_dirac_conv hψ (half_pos hε)
  have hmem : Ioo (0 : ℝ) r₀ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hr₀))
  filter_upwards [hmem] with r hr
  have hne : (S r).Nonempty :=
    ⟨0, ⟨0, 0, by simp [hr.1.le], (probTvDist_self _).symm⟩⟩
  have hle : ∀ t ∈ S r, t ≤ ε / 2 := by
    rintro _ ⟨x, y, hxy, rfl⟩
    exact hbound x y (hxy.trans hr.2.le)
  have hsup_le : sSup (S r) ≤ ε / 2 := csSup_le hne hle
  have hsup_nonneg : 0 ≤ sSup (S r) :=
    le_csSup ⟨ε / 2, hle⟩ ⟨0, 0, by simp [hr.1.le], (probTvDist_self _).symm⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

/-- The shift-modulus function `u ↦ probTvDist (Measure.dirac u ∗ kernelMeasure ψ)
(kernelMeasure ψ)` is globally continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_probTvDist_dirac_conv_self {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) :
    Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (kernelMeasure ψ) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨r, hr, hbound⟩ := exists_pos_forall_norm_sub_le_probTvDist_dirac_conv hψ (half_pos hε)
  refine ⟨r, hr, fun v huv ↦ ?_⟩
  have hu_le : probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (kernelMeasure ψ) ≤
      probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (Measure.dirac v ∗ kernelMeasure ψ) +
        probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ) :=
    probTvDist_triangle _ _ _
  have hv_le : probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (kernelMeasure ψ) ≤
      probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (Measure.dirac u ∗ kernelMeasure ψ) +
        probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (kernelMeasure ψ) :=
    probTvDist_triangle _ _ _
  have hdist : dist v u < r := huv
  rw [dist_eq_norm] at hdist
  have h1 : probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (Measure.dirac v ∗ kernelMeasure ψ) ≤
      ε / 2 := hbound u v (by simpa [norm_sub_rev] using hdist.le)
  have h2 : probTvDist (Measure.dirac v ∗ kernelMeasure ψ) (Measure.dirac u ∗ kernelMeasure ψ) ≤
      ε / 2 := hbound v u hdist.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PointmassTranslation

section BlurredTVProperties

/-- Proposition `prop:blurred_tv&tv_properties` (i): for every `h : ℝ`,
`blurredTvDist P Q ψ h ≤ probTvDist P Q`. -/
theorem blurredTvDist_le_probTvDist {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) (h : ℝ) :
    blurredTvDist P Q ψ h ≤ probTvDist P Q := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  rw [blurredTvDist_def]
  split_ifs
  · exact probTvDist_conv_right_le P Q (scaledKernelMeasure ψ h)
  · exact le_rfl

private lemma conv_scaledKernelMeasure_eq_map_prod {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) (h : ℝ) :
    P ∗ scaledKernelMeasure ψ h =
      (P.prod (kernelMeasure ψ)).map
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + h • p.2) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  rw [scaledKernelMeasure_def, Measure.conv]
  have hmap : P.prod ((kernelMeasure ψ).map (h • ·)) =
      (P.prod (kernelMeasure ψ)).map (Prod.map id (h • ·)) := by
    conv_lhs => rw [← Measure.map_id (μ := P)]
    exact Measure.map_prod_map P (kernelMeasure ψ) measurable_id
      (continuous_const_smul h).measurable
  rw [hmap, Measure.map_map measurable_add
    (measurable_id.prodMap (continuous_const_smul h).measurable)]
  rfl

private lemma map_conv_scaledKernelMeasure_inv_smul {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : h ≠ 0) :
    (P ∗ scaledKernelMeasure ψ h).map (fun x ↦ h⁻¹ • x) =
      (P.map (fun x ↦ h⁻¹ • x)) ∗ kernelMeasure ψ := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    h⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hL_eq : (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x ↦ h⁻¹ • x := rfl
  have hconv := Measure.map_conv_continuousLinearMap (μ := P) (ν := scaledKernelMeasure ψ h) L
  rw [hL_eq] at hconv
  have hsc : (scaledKernelMeasure ψ h).map (fun x ↦ h⁻¹ • x) = kernelMeasure ψ := by
    rw [scaledKernelMeasure_def, Measure.map_map (continuous_const_smul h⁻¹).measurable
      (continuous_const_smul h).measurable]
    have hcomp : ((fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x) ∘ (h • ·)) = id := by
      ext x; simp [hh]
    rw [hcomp, Measure.map_id]
  rw [hsc] at hconv
  exact hconv

private def smulMeasurableEquiv {d : ℕ} {h : ℝ} (hh : h ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) where
  toFun x := h⁻¹ • x
  invFun y := h • y
  left_inv x := by simp [hh]
  right_inv y := by simp [hh]
  measurable_toFun := (continuous_const_smul h⁻¹).measurable
  measurable_invFun := (continuous_const_smul h).measurable

private lemma blurredTvDist_eq_rescaled {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q ψ h =
      probTvDist ((P.map (fun x ↦ h⁻¹ • x)) ∗ kernelMeasure ψ)
        ((Q.map (fun x ↦ h⁻¹ • x)) ∗ kernelMeasure ψ) := by
  rw [blurredTvDist_of_pos P Q ψ hh,
    ← probTvDist_map_eq_of_measurableEquiv (smulMeasurableEquiv hh.ne')]
  change probTvDist ((P ∗ scaledKernelMeasure ψ h).map (fun x ↦ h⁻¹ • x))
    ((Q ∗ scaledKernelMeasure ψ h).map (fun x ↦ h⁻¹ • x)) = _
  rw [map_conv_scaledKernelMeasure_inv_smul P hψ hh.ne',
    map_conv_scaledKernelMeasure_inv_smul Q hψ hh.ne']

/-- Proposition `prop:blurred_tv&tv_properties` (ii), right-hand limit at `0` (`𝓝[>] 0`):
`blurredTvDist P Q ψ h → probTvDist P Q` as `h → 0⁺`. -/
theorem tendsto_blurredTvDist_zero_nhdsGT {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) :
    Tendsto (fun h ↦ blurredTvDist P Q ψ h) (𝓝[>] 0) (𝓝 (probTvDist P Q)) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : probTvDist P Q - ε / 2 <
      sSup { r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ r = |∫ x, f x ∂P - ∫ x, f x ∂Q| } := by
    rw [← sSup_continuous_abs_integral_sub_eq_probTvDist P Q]
    linarith
  have hne : { r : ℝ | ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        r = |∫ x, f x ∂P - ∫ x, f x ∂Q| }.Nonempty :=
    ⟨0, fun _ ↦ 0, continuous_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  obtain ⟨_, ⟨f, hf_cont, hf01, rfl⟩, hf_gt⟩ := exists_lt_of_lt_csSup hne hlt
  have hlim_measure (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
      Tendsto (fun h : ℝ ↦ ∫ y, f y ∂(R ∗ scaledKernelMeasure ψ h)) (𝓝 0) (𝓝 (∫ x, f x ∂R)) := by
    have heq (h : ℝ) : ∫ y, f y ∂(R ∗ scaledKernelMeasure ψ h) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          f (p.1 + h • p.2) ∂(R.prod (kernelMeasure ψ)) := by
      rw [conv_scaledKernelMeasure_eq_map_prod R hψ h, integral_map]
      · exact ((continuous_fst.add
          ((continuous_const_smul h).comp continuous_snd))).measurable.aemeasurable
      · exact hf_cont.aestronglyMeasurable
    simp_rw [heq]
    have hf_prod :
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          f p.1 ∂(R.prod (kernelMeasure ψ)) = ∫ x, f x ∂R := by
      have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1) :=
        measurable_fst
      have hi : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            f p.1 ∂(R.prod (kernelMeasure ψ)) =
          ∫ x, f x ∂((R.prod (kernelMeasure ψ)).map Prod.fst) :=
        (integral_map hm.aemeasurable hf_cont.aestronglyMeasurable).symm
      rwa [Measure.map_fst_prod, measure_univ, one_smul] at hi
    rw [← hf_prod]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (Eventually.of_forall fun h ↦
        (hf_cont.comp (continuous_fst.add
          ((continuous_const_smul h).comp continuous_snd))).aestronglyMeasurable)
      (Eventually.of_forall fun h ↦ Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hf01 (p.1 + h • p.2)).1], (hf01 (p.1 + h • p.2)).2⟩)
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun p ↦ ?_)
    have hsm : Tendsto (fun h : ℝ ↦ p.1 + h • p.2) (𝓝 0) (𝓝 (p.1 + (0 : ℝ) • p.2)) :=
      tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
    rw [zero_smul, add_zero] at hsm
    exact hf_cont.continuousAt.tendsto.comp hsm
  have hlim_diff : Tendsto
      (fun h : ℝ ↦
        |∫ y, f y ∂(P ∗ scaledKernelMeasure ψ h) - ∫ y, f y ∂(Q ∗ scaledKernelMeasure ψ h)|)
      (𝓝 0) (𝓝 |∫ x, f x ∂P - ∫ x, f x ∂Q|) :=
    ((hlim_measure P).sub (hlim_measure Q)).abs
  have hev_nhds : ∀ᶠ h in 𝓝 (0 : ℝ), probTvDist P Q - ε <
      |∫ y, f y ∂(P ∗ scaledKernelMeasure ψ h) - ∫ y, f y ∂(Q ∗ scaledKernelMeasure ψ h)| :=
    hlim_diff.eventually (lt_mem_nhds (by linarith))
  have hev_gt : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds hev_nhds, hev_gt] with h hdiff hh
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hlow : |∫ y, f y ∂(P ∗ scaledKernelMeasure ψ h) -
      ∫ y, f y ∂(Q ∗ scaledKernelMeasure ψ h)| ≤ blurredTvDist P Q ψ h := by
    rw [blurredTvDist_of_pos P Q ψ hh]
    exact abs_integral_sub_le_probTvDist hf_cont.measurable hf01
  have hup : blurredTvDist P Q ψ h ≤ probTvDist P Q := blurredTvDist_le_probTvDist P Q hψ h
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hup), neg_sub]
  linarith

/-- Proposition `prop:blurred_tv&tv_properties` (ii): `blurredTvDist P Q ψ h → probTvDist P Q` as
`h → 0` inside `[0, ∞)` (`𝓝[≥] 0`). -/
theorem tendsto_blurredTvDist_zero {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) :
    Tendsto (fun h ↦ blurredTvDist P Q ψ h) (𝓝[≥] 0) (𝓝 (probTvDist P Q)) := by
  have h0 : Tendsto (fun h ↦ blurredTvDist P Q ψ h) (pure 0) (𝓝 (probTvDist P Q)) :=
    tendsto_pure_left.2 fun _ hs ↦ by simpa [blurredTvDist_zero] using mem_of_mem_nhds hs
  have hins : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
    ext x; simp [le_iff_lt_or_eq, eq_comm]
  have hsup : (𝓝[>] (0 : ℝ)) ⊔ (pure (0 : ℝ)) = 𝓝[≥] (0 : ℝ) := by
    rw [← hins, nhdsWithin_insert]
    exact sup_comm _ _
  rw [← hsup]
  exact (tendsto_blurredTvDist_zero_nhdsGT P Q hψ).sup h0

private lemma isProbMap_smul {d : ℕ} (R : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure R] (c : ℝ) :
    IsProbabilityMeasure (R.map (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x)) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul c).measurable.aemeasurable).2 inferInstance

private lemma integrable_shiftModulus_map_inv_smul {d : ℕ}
    (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (kernelMeasure ψ))
      (R.map (fun x ↦ h⁻¹ • x)) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := isProbMap_smul R h⁻¹
  refine Integrable.of_bound (continuous_probTvDist_dirac_conv_self hψ).aestronglyMeasurable 1
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]
  exact probTvDist_le_one _ _

private lemma tendsto_integral_shiftModulus_inv_smul {d : ℕ}
    (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {l : Filter ℝ}
    [l.IsCountablyGenerated] {c : ℝ} (hc : Tendsto (fun h : ℝ ↦ h⁻¹) l (𝓝 c)) :
    Tendsto (fun h : ℝ ↦
      ∫ x, probTvDist (Measure.dirac (h⁻¹ • x - c • x) ∗ kernelMeasure ψ) (kernelMeasure ψ) ∂R)
      l (𝓝 0) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (kernelMeasure ψ)
  have hΦ_cont : Continuous Φ := continuous_probTvDist_dirac_conv_self hψ
  have hΦ_zero : Φ 0 = 0 := by simp [Φ]
  have h0 : ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂R = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
    (Eventually.of_forall fun h ↦
      (hΦ_cont.comp ((continuous_const_smul h⁻¹).sub
        (continuous_const_smul c))).aestronglyMeasurable)
    (Eventually.of_forall fun h ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]
      exact probTvDist_le_one _ _)
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun x ↦ ?_)
  have hsub : Tendsto (fun h : ℝ ↦ h⁻¹ • x - c • x) l (𝓝 (c • x - c • x)) :=
    (hc.smul tendsto_const_nhds).sub tendsto_const_nhds
  rw [sub_self] at hsub
  rw [← hΦ_zero]
  exact hΦ_cont.continuousAt.tendsto.comp hsub

/-- Proposition `prop:blurred_tv&tv_properties` (iii): `blurredTvDist P Q ψ h → 0` as
`h → ∞`. -/
theorem tendsto_blurredTvDist_atTop {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) :
    Tendsto (fun h ↦ blurredTvDist P Q ψ h) atTop (𝓝 0) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (kernelMeasure ψ)
  have hΦ_cont : Continuous Φ := continuous_probTvDist_dirac_conv_self hψ
  have hterm (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
      Tendsto (fun h : ℝ ↦ ∫ x, Φ (h⁻¹ • x) ∂R) atTop (𝓝 0) := by
    simpa [Φ, zero_smul, sub_zero] using
      tendsto_integral_shiftModulus_inv_smul R hψ tendsto_inv_atTop_zero
  have hsum_tendsto :
      Tendsto (fun h : ℝ ↦ (∫ x, Φ (h⁻¹ • x) ∂P) + (∫ y, Φ (h⁻¹ • y) ∂Q)) atTop (𝓝 0) := by
    simpa using (hterm P).add (hterm Q)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Eventually.of_forall fun _ ↦ blurredTvDist_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  have hbound (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
      probTvDist ((R.map (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x)) ∗ kernelMeasure ψ)
          (kernelMeasure ψ) ≤
        ∫ x, Φ (h⁻¹ • x) ∂R := by
    have := isProbMap_smul R h⁻¹
    calc probTvDist ((R.map (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x)) ∗ kernelMeasure ψ)
            (kernelMeasure ψ)
        ≤ ∫ u, Φ u ∂(R.map (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x)) :=
          probTvDist_conv_left_le_integral _ (kernelMeasure ψ)
            (integrable_shiftModulus_map_inv_smul R hψ h)
      _ = ∫ x, Φ (h⁻¹ • x) ∂R :=
          integral_map (continuous_const_smul h⁻¹).measurable.aemeasurable
            hΦ_cont.aestronglyMeasurable
  have := isProbMap_smul P h⁻¹
  have := isProbMap_smul Q h⁻¹
  have htri := probTvDist_triangle
    ((P.map (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x)) ∗ kernelMeasure ψ)
    (kernelMeasure ψ)
    ((Q.map (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x)) ∗ kernelMeasure ψ)
  rw [probTvDist_comm (kernelMeasure ψ) _] at htri
  rw [blurredTvDist_eq_rescaled P Q hψ hh]
  linarith [hbound P, hbound Q]

private lemma abs_probTvDist_sub_le {α : Type*} [MeasurableSpace α] (P₁ Q₁ P₀ Q₀ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure Q₀] :
    |probTvDist P₁ Q₁ - probTvDist P₀ Q₀| ≤ probTvDist P₁ P₀ + probTvDist Q₁ Q₀ := by
  have h1 : probTvDist P₁ Q₁ ≤ probTvDist P₁ P₀ + probTvDist P₀ Q₀ + probTvDist Q₁ Q₀ := by
    have ha := probTvDist_triangle P₁ P₀ Q₁
    have hb := probTvDist_triangle P₀ Q₀ Q₁
    rw [probTvDist_comm Q₀ Q₁] at hb
    linarith
  have h2 : probTvDist P₀ Q₀ ≤ probTvDist P₁ P₀ + probTvDist P₁ Q₁ + probTvDist Q₁ Q₀ := by
    have ha := probTvDist_triangle P₀ P₁ Q₀
    have hb := probTvDist_triangle P₁ Q₁ Q₀
    rw [probTvDist_comm P₀ P₁] at ha
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma probTvDist_map_inv_smul_conv_le {d : ℕ} (R : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure R] {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    (h h₀ : ℝ) :
    probTvDist ((R.map (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x)) ∗ kernelMeasure ψ)
        ((R.map (fun x : EuclideanSpace ℝ (Fin d) ↦ h₀⁻¹ • x)) ∗ kernelMeasure ψ) ≤
      ∫ x, probTvDist (Measure.dirac (h⁻¹ • x - h₀⁻¹ • x) ∗ kernelMeasure ψ)
        (kernelMeasure ψ) ∂R := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := isProbMap_smul R h⁻¹
  have := isProbMap_smul R h₀⁻¹
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (h⁻¹ • x, h₀⁻¹ • x)
  have hg_meas : Measurable g :=
    ((continuous_const_smul h⁻¹).prodMk (continuous_const_smul h₀⁻¹)).measurable
  let π := R.map g
  have hπ1 : π.fst = R.map (fun x ↦ h⁻¹ • x) := by
    rw [Measure.fst, Measure.map_map measurable_fst hg_meas]; rfl
  have hπ2 : π.snd = R.map (fun x ↦ h₀⁻¹ • x) := by
    rw [Measure.snd, Measure.map_map measurable_snd hg_meas]; rfl
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).2 inferInstance
  have hΦ_cont := continuous_probTvDist_dirac_conv_self hψ
  have hsub_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        probTvDist (Measure.dirac (p.1 - p.2) ∗ kernelMeasure ψ) (kernelMeasure ψ)) π :=
    (hΦ_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      probTvDist (Measure.dirac p.1 ∗ kernelMeasure ψ)
        (Measure.dirac p.2 ∗ kernelMeasure ψ)) π := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p ↦ ?_)
    · have heq :
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            probTvDist (Measure.dirac p.1 ∗ kernelMeasure ψ)
              (Measure.dirac p.2 ∗ kernelMeasure ψ)) =
          fun p ↦ probTvDist (Measure.dirac (p.1 - p.2) ∗ kernelMeasure ψ) (kernelMeasure ψ) := by
        ext p; exact probTvDist_dirac_conv_dirac_conv (kernelMeasure ψ) p.1 p.2
      rwa [heq]
    · rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]
      exact probTvDist_le_one _ _
  calc probTvDist ((R.map (fun x ↦ h⁻¹ • x)) ∗ kernelMeasure ψ)
          ((R.map (fun x ↦ h₀⁻¹ • x)) ∗ kernelMeasure ψ)
      ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          probTvDist (Measure.dirac p.1 ∗ kernelMeasure ψ)
            (Measure.dirac p.2 ∗ kernelMeasure ψ) ∂π :=
        probTvDist_conv_le_integral_coupling _ _ (kernelMeasure ψ) π hπ1 hπ2 hint
    _ = ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          probTvDist (Measure.dirac (p.1 - p.2) ∗ kernelMeasure ψ) (kernelMeasure ψ) ∂π := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦
          probTvDist_dirac_conv_dirac_conv (kernelMeasure ψ) p.1 p.2)
    _ = ∫ x, probTvDist (Measure.dirac (h⁻¹ • x - h₀⁻¹ • x) ∗ kernelMeasure ψ)
          (kernelMeasure ψ) ∂R := by
        dsimp only [π]
        exact integral_map (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          probTvDist (Measure.dirac (p.1 - p.2) ∗ kernelMeasure ψ) (kernelMeasure ψ))
          hg_meas.aemeasurable hsub_meas

/-- Proposition `prop:blurred_tv&tv_properties` (iv): the map `h ↦ blurredTvDist P Q ψ h`
is continuous on `[0, ∞)`. -/
theorem continuousOn_blurredTvDist {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) :
    ContinuousOn (fun h ↦ blurredTvDist P Q ψ h) (Ici 0) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  intro h₀ hh₀
  rcases eq_or_lt_of_le hh₀ with rfl | hh₀_pos
  · exact (tendsto_blurredTvDist_zero P Q hψ).trans (by simp [blurredTvDist_zero])
  · refine ContinuousAt.continuousWithinAt ?_
    let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ probTvDist (Measure.dirac u ∗ kernelMeasure ψ) (kernelMeasure ψ)
    have hterm (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
        Tendsto (fun h : ℝ ↦ ∫ x, Φ (h⁻¹ • x - h₀⁻¹ • x) ∂R) (𝓝 h₀) (𝓝 0) :=
      tendsto_integral_shiftModulus_inv_smul R hψ (tendsto_inv₀ hh₀_pos.ne')
    have hsum_tendsto :
        Tendsto (fun h : ℝ ↦
          (∫ x, Φ (h⁻¹ • x - h₀⁻¹ • x) ∂P) + (∫ y, Φ (h⁻¹ • y - h₀⁻¹ • y) ∂Q))
          (𝓝 h₀) (𝓝 0) := by
      simpa using (hterm P).add (hterm Q)
    have hdiff_tendsto :
        Tendsto (fun h : ℝ ↦ |blurredTvDist P Q ψ h - blurredTvDist P Q ψ h₀|) (𝓝 h₀) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [Ioi_mem_nhds hh₀_pos] with h hh
      rw [blurredTvDist_eq_rescaled P Q hψ hh, blurredTvDist_eq_rescaled P Q hψ hh₀_pos]
      have := isProbMap_smul P h⁻¹
      have := isProbMap_smul P h₀⁻¹
      have := isProbMap_smul Q h⁻¹
      have := isProbMap_smul Q h₀⁻¹
      exact (abs_probTvDist_sub_le _ _ _ _).trans
        (add_le_add (probTvDist_map_inv_smul_conv_le P hψ h h₀)
          (probTvDist_map_inv_smul_conv_le Q hψ h h₀))
    exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using hdiff_tendsto)

end BlurredTVProperties

section GaussianMonotonicity

/-- Proposition `prop:gaussian_monotonicity`: for the Gaussian kernel, `blurredTvDist` is
monotonically decreasing in `h ≥ 0`. -/
theorem blurredTvDist_gaussian_antitone {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h1 h2 : ℝ} (hh1 : 0 ≤ h1)
    (hh12 : h1 ≤ h2) :
    blurredTvDist P Q (gaussianKernel d) h2 ≤ blurredTvDist P Q (gaussianKernel d) h1 := by
  rcases eq_or_lt_of_le hh1 with rfl | hh1_pos
  · rw [blurredTvDist_zero]
    exact blurredTvDist_le_probTvDist P Q (isKernel_gaussianKernel d) h2
  · rcases eq_or_lt_of_le hh12 with rfl | hh12_lt
    · exact le_rfl
    · have hh2_pos : 0 < h2 := hh1_pos.trans hh12_lt
      let h3 := Real.sqrt (h2 ^ 2 - h1 ^ 2)
      have hdiff_nonneg : 0 ≤ h2 ^ 2 - h1 ^ 2 := by nlinarith
      have hsq : h1 ^ 2 + h3 ^ 2 = h2 ^ 2 := by
        dsimp [h3]
        rw [Real.sq_sqrt hdiff_nonneg]
        ring
      have hS1 : ((h1 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sq_nonneg h1)
      have hS3 : ((h3 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sq_nonneg h3)
      have hconv_gauss : scaledKernelMeasure (gaussianKernel d) h2 =
          scaledKernelMeasure (gaussianKernel d) h1 ∗
            scaledKernelMeasure (gaussianKernel d) h3 := by
        rw [scaledKernelMeasure_gaussianKernel, scaledKernelMeasure_gaussianKernel,
          scaledKernelMeasure_gaussianKernel,
          TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
            (0 : EuclideanSpace ℝ (Fin d)) 0 hS1 hS3,
          add_zero, ← add_smul, hsq]
      have := (isKernel_gaussianKernel d).isProbabilityMeasure_scaledKernelMeasure h1
      have := (isKernel_gaussianKernel d).isProbabilityMeasure_scaledKernelMeasure h3
      rw [blurredTvDist_of_pos P Q _ hh2_pos, blurredTvDist_of_pos P Q _ hh1_pos,
        hconv_gauss, ← Measure.conv_assoc, ← Measure.conv_assoc]
      exact probTvDist_conv_right_le
        (P ∗ scaledKernelMeasure (gaussianKernel d) h1)
        (Q ∗ scaledKernelMeasure (gaussianKernel d) h1)
        (scaledKernelMeasure (gaussianKernel d) h3)

/-- `AntitoneOn` formulation of Proposition `prop:gaussian_monotonicity`. -/
theorem antitoneOn_blurredTvDist_gaussian {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    AntitoneOn (fun h ↦ blurredTvDist P Q (gaussianKernel d) h) (Ici 0) :=
  fun _ hh1 _ _ hh12 ↦ blurredTvDist_gaussian_antitone P Q hh1 hh12

end GaussianMonotonicity

end Papers.arxiv_2602_05862
