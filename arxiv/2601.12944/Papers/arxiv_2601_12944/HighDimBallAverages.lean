module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.SqrtCalculus

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# High-Dimensional Ball-Average and Line-Integral Helpers

Geometric change-of-variables, radial symmetry, and product-ball Cauchy–Schwarz inequalities for
segment averages of continuous functions on finite-dimensional real inner product spaces.

## Main declarations

- `continuous_intervalIntegral_unit`: continuity of parameter-dependent `[0, 1]` integrals.
- `setIntegral_radial_inner_closedBall_zero`: vanishing of `∫ y in closedBall 0 r, ⟪v, y⟫`.
- `lintegral_addHaar_smul_add`: Haar scaling identity for `x ↦ α • x + β`.
- `lintegral_shift_closedBall_sq_le`, `intervalIntegral_prod_closedBall_tri_le`,
  `intervalIntegral_prod_closedBall_cs_le`: segment-integral estimates on `closedBall`s.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary Euclidean ball-average estimates supporting `HighDimPoincare` and
    `GeneralBochner`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section BallAverageHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Continuity of $x \mapsto \int_0^1 f(x, t)\,dt$ for continuous $f$ on `α × ℝ`. -/
theorem continuous_intervalIntegral_unit {α : Type*} [MetricSpace α] [ProperSpace α]
    {f : α → ℝ → ℝ} (hf : Continuous (fun p : α × ℝ ↦ f p.1 p.2)) :
    Continuous (fun x : α ↦ ∫ t in (0 : ℝ)..1, f x t) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hK : IsCompact (closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have hne : (closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(x₀, 0), mem_closedBall_self zero_le_one, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨⟨y_m, t_m⟩, _, hmax⟩ := hK.exists_isMaxOn hne hf.norm.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
    (bound := fun _ ↦ ‖f y_m t_m‖)
    (Eventually.of_forall fun x ↦
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [closedBall_mem_nhds x₀ zero_lt_one] with x hx
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact hmax (Set.mk_mem_prod hx ⟨ht.1.le, ht.2⟩)

/-- By central reflection symmetry, `∫ y in closedBall 0 r, ⟪v, y⟫ = 0`. -/
theorem setIntegral_radial_inner_closedBall_zero (v : E) {r : ℝ} :
    ∫ y in closedBall (0 : E) r, ⟪v, y⟫_ℝ = 0 := by
  let e := LinearIsometryEquiv.neg ℝ (E := E)
  have he_pre : e ⁻¹' closedBall (0 : E) r = closedBall (0 : E) r := by
    ext y
    simp [e, Metric.mem_closedBall, dist_zero_right]
  have he_eq : ∫ y in closedBall (0 : E) r, ⟪v, y⟫_ℝ =
      ∫ y in closedBall (0 : E) r, ⟪v, -y⟫_ℝ := by
    have hmp := e.measurePreserving
    have hcomp := hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun y : E ↦ ⟪v, y⟫_ℝ) (closedBall (0 : E) r)
    rw [he_pre] at hcomp
    exact hcomp.symm
  have he_neg : ∫ y in closedBall (0 : E) r, ⟪v, -y⟫_ℝ =
      -∫ y in closedBall (0 : E) r, ⟪v, y⟫_ℝ := by
    simp_rw [inner_neg_right, integral_neg]
  linarith

/-- Haar scaling identity on Lebesgue measure: `∫⁻ x, H (α • x + β) = α ^ (-d) * ∫⁻ w, H w`
for `α > 0`. -/
theorem lintegral_addHaar_smul_add {α : ℝ} (hα : 0 < α) (β : E) {H : E → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ x : E, H (α • x + β) = ENNReal.ofReal ((α ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w := by
  have hm : Measurable (fun z : E ↦ H (z + β)) := hH.comp (measurable_id.add_const β)
  calc ∫⁻ x : E, H (α • x + β)
      = ∫⁻ z : E, H (z + β) ∂(Measure.map (α • ·) volume) := by
          rw [lintegral_map hm (measurable_const_smul α)]
    _ = ENNReal.ofReal |(α ^ finrank ℝ E)⁻¹| * ∫⁻ z : E, H (z + β) := by
          rw [Measure.map_addHaar_smul volume hα.ne', lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal ((α ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w := by
          rw [abs_of_pos (inv_pos.mpr (pow_pos hα _)), lintegral_add_right_eq_self]

private lemma lintegral_closedBall_average_affine_t {S B₁ B₂ : Set E}
    (hs_meas : MeasurableSet S) (hB₁_meas : MeasurableSet B₁) (hB₂_meas : MeasurableSet B₂)
    (hB₁_sub : B₁ ⊆ S) (hB₂_sub : B₂ ⊆ S) (hs_conv : Convex ℝ S)
    {φ : E → ℝ} (hφ_cont : Continuous φ) :
    ∫⁻ y in B₂, ∫⁻ z in B₁, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (φ ((1 - t) • z + t • y)) ≤
      max (volume B₁) (volume B₂) * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
        ∫⁻ w in S, ENNReal.ofReal (φ w) := by
  let H : E → ℝ≥0∞ := S.indicator (fun w : E ↦ ENNReal.ofReal (φ w))
  have hH_meas : Measurable H := (hφ_cont.measurable.ennreal_ofReal).indicator hs_meas
  have hrewrite : ∫⁻ y in B₂, ∫⁻ z in B₁, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (φ ((1 - t) • z + t • y)) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) := by
    have hpt : ∫⁻ y in B₂, ∫⁻ z in B₁, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (φ ((1 - t) • z + t • y)) =
        ∫⁻ y in B₂, ∫⁻ z in B₁, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • z + t • y) := by
      refine setLIntegral_congr_fun hB₂_meas fun y hy ↦
        setLIntegral_congr_fun hB₁_meas fun z hz ↦
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hmem : (1 - t) • z + t • y ∈ S :=
        hs_conv (hB₁_sub hz) (hB₂_sub hy) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      simp [H, Set.indicator_of_mem hmem]
    rw [hpt]
    have hm1 : ∀ y, Measurable (fun p : E × ℝ ↦ H ((1 - p.2) • p.1 + p.2 • y)) := fun y ↦
      hH_meas.comp (((measurable_const.sub measurable_snd).smul measurable_fst).add
        (measurable_snd.smul measurable_const))
    have hm2 : Measurable (fun p : E × ℝ ↦
        ∫⁻ z in B₁, H ((1 - p.2) • z + p.2 • p.1)) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict B₁)
        (f := fun q : (E × ℝ) × E ↦ H ((1 - q.1.2) • q.2 + q.1.2 • q.1.1))
        (hH_meas.comp (((measurable_const.sub (measurable_snd.comp measurable_fst)).smul
          measurable_snd).add ((measurable_snd.comp measurable_fst).smul
          (measurable_fst.comp measurable_fst))))
    calc ∫⁻ y in B₂, ∫⁻ z in B₁, ∫⁻ t in Set.Ioo (0 : ℝ) 1, H ((1 - t) • z + t • y)
        = ∫⁻ y in B₂, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ z in B₁, H ((1 - t) • z + t • y) := by
            refine setLIntegral_congr_fun hB₂_meas fun y _ ↦ ?_
            exact lintegral_lintegral_swap (hm1 y).aemeasurable
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) :=
            lintegral_lintegral_swap hm2.aemeasurable
  rw [hrewrite]
  have hsplit_t : Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
    ext t
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ⟨h0, h1⟩
      rcases le_or_gt t (1 / 2 : ℝ) with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
      · exact ⟨h0, lt_of_le_of_lt h (by norm_num)⟩
      · exact ⟨lt_trans (by norm_num) h, h1⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
  rw [hsplit_t, lintegral_union measurableSet_Ioo hdisj]
  have hS_eq : ∫⁻ w : E, H w = ∫⁻ w in S, ENNReal.ofReal (φ w) := lintegral_indicator hs_meas _
  set M := max (volume B₁) (volume B₂)
  have hhalf1 : ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
      ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) ≤
      ENNReal.ofReal (1 / 2) * (M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
        ∫⁻ w in S, ENNReal.ofReal (φ w)) := by
    have hsub1 : ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2),
        ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) ≤
        ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / 2),
          M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) := by
      refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t ht ↦ ?_)
      have ht1m_pos : 0 < 1 - t := by linarith [ht.2]
      have hrow : ∀ y ∈ B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) ≤
          ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) := by
        intro y _
        calc ∫⁻ z in B₁, H ((1 - t) • z + t • y)
            ≤ ∫⁻ z : E, H ((1 - t) • z + t • y) := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (((1 - t) ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w :=
              lintegral_addHaar_smul_add ht1m_pos (t • y) hH_meas
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) := by
              rw [hS_eq]
              refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
              rw [inv_le_iff_one_le_mul₀ (pow_pos ht1m_pos _), ← mul_pow]
              exact one_le_pow₀ (by linarith [ht.2])
      calc ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y)
          ≤ ∫⁻ _ in B₂,
              ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) :=
            setLIntegral_mono_ae' hB₂_meas (Eventually.of_forall hrow)
        _ = volume B₂ *
              (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w)) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ M * (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
        _ = M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
              ∫⁻ w in S, ENNReal.ofReal (φ w) := by ring
    refine hsub1.trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  have hhalf2 : ∫⁻ t in Set.Ioo (1 / 2 : ℝ) 1,
      ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) ≤
      ENNReal.ofReal (1 / 2) * (M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
        ∫⁻ w in S, ENNReal.ofReal (φ w)) := by
    have hsub2 : ∫⁻ t in Set.Ioo (1 / 2 : ℝ) 1,
        ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) ≤
        ∫⁻ _ in Set.Ioo (1 / 2 : ℝ) 1,
          M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
      have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
      have hswap : ∫⁻ y in B₂, ∫⁻ z in B₁, H ((1 - t) • z + t • y) =
          ∫⁻ z in B₁, ∫⁻ y in B₂, H ((1 - t) • z + t • y) := by
        refine lintegral_lintegral_swap ?_
        exact (hH_meas.comp (((measurable_const.sub measurable_const).smul measurable_snd).add
          (measurable_const.smul measurable_fst))).aemeasurable
      rw [hswap]
      have hrow : ∀ z ∈ B₁, ∫⁻ y in B₂, H ((1 - t) • z + t • y) ≤
          ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) := by
        intro z _
        have hrew : (fun y : E ↦ H ((1 - t) • z + t • y)) =
            fun y : E ↦ H (t • y + (1 - t) • z) := funext fun y ↦ by rw [add_comm]
        calc ∫⁻ y in B₂, H ((1 - t) • z + t • y)
            ≤ ∫⁻ y : E, H ((1 - t) • z + t • y) := setLIntegral_le_lintegral _ _
          _ = ∫⁻ y : E, H (t • y + (1 - t) • z) := by rw [hrew]
          _ = ENNReal.ofReal ((t ^ finrank ℝ E)⁻¹) * ∫⁻ w : E, H w :=
              lintegral_addHaar_smul_add ht_pos ((1 - t) • z) hH_meas
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) := by
              rw [hS_eq]
              refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
              rw [inv_le_iff_one_le_mul₀ (pow_pos ht_pos _), ← mul_pow]
              exact one_le_pow₀ (by linarith [ht.1])
      calc ∫⁻ z in B₁, ∫⁻ y in B₂, H ((1 - t) • z + t • y)
          ≤ ∫⁻ _ in B₁,
              ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) :=
            setLIntegral_mono_ae' hB₁_meas (Eventually.of_forall hrow)
        _ = volume B₁ *
              (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w)) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ M * (ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
        _ = M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
              ∫⁻ w in S, ENNReal.ofReal (φ w) := by ring
    refine hsub2.trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioo, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_comm]
  calc _ ≤ ENNReal.ofReal (1 / 2) * (M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
          ∫⁻ w in S, ENNReal.ofReal (φ w)) +
        ENNReal.ofReal (1 / 2) * (M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
          ∫⁻ w in S, ENNReal.ofReal (φ w)) := add_le_add hhalf1 hhalf2
    _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) *
          (M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w)) := by ring
    _ = M * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) * ∫⁻ w in S, ENNReal.ofReal (φ w) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]

/-- Shift-segment $L^2$ control on `closedBall 0 (1 / 4)` from `closedBall 0 2`. -/
theorem lintegral_shift_closedBall_sq_le {g : E → E} (hg : Continuous g)
    {c : ℝ} {v e : E} (he : ‖e‖ = 1) {B : ℝ}
    (hpoinc : ∫ w in closedBall (0 : E) 2, ‖g (c • w) - v‖ ^ 2 ≤ B) :
    ∫ z in closedBall (0 : E) (1 / 4),
      ∫ t in (0 : ℝ)..1, ‖g (c • (z - t • e)) - v‖ ^ 2 ≤ B := by
  let B_quart : Set E := closedBall (0 : E) (1 / 4)
  let S : Set E := closedBall (0 : E) 2
  have hB_nn : 0 ≤ B :=
    (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _).trans hpoinc
  let ψ_b : E → ℝ := fun z ↦ ∫ t in (0 : ℝ)..1, ‖g (c • (z - t • e)) - v‖ ^ 2
  have hcont_b : Continuous (fun p : E × ℝ ↦ ‖g (c • (p.1 - p.2 • e)) - v‖) :=
    ((hg.comp ((continuous_const_smul _).comp
      (continuous_fst.sub (continuous_snd.smul continuous_const)))).sub continuous_const).norm
  have hψb_cont : Continuous ψ_b := continuous_intervalIntegral_unit (hcont_b.pow 2)
  have hψb_int : IntegrableOn ψ_b B_quart volume :=
    hψb_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 4))
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nn]
  have hψ_enn : ENNReal.ofReal (∫ z in B_quart, ψ_b z) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ z in B_quart,
        ENNReal.ofReal (‖g (c • (z - t • e)) - v‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hψb_int (ae_of_all _ fun _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
    have hm_b : Measurable (fun p : E × ℝ ↦
        ENNReal.ofReal (‖g (c • (p.1 - p.2 • e)) - v‖ ^ 2)) :=
      (hcont_b.pow 2).measurable.ennreal_ofReal
    calc ∫⁻ z in B_quart, ENNReal.ofReal (ψ_b z)
        = ∫⁻ z in B_quart, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (‖g (c • (z - t • e)) - v‖ ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
          have ht_cont : Continuous (fun t : ℝ ↦ ‖g (c • (z - t • e)) - v‖ ^ 2) :=
            (hcont_b.pow 2).comp (continuous_const.prodMk continuous_id)
          dsimp only [ψ_b]
          rw [intervalIntegral.integral_of_le zero_le_one,
            ofReal_integral_eq_lintegral_ofReal
              (ht_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (ae_of_all _ fun _ ↦ sq_nonneg _),
            ← setLIntegral_congr Ioo_ae_eq_Ioc]
      _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ z in B_quart,
            ENNReal.ofReal (‖g (c • (z - t • e)) - v‖ ^ 2) :=
          lintegral_lintegral_swap hm_b.aemeasurable
  rw [hψ_enn]
  have hrow_bd : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ z in B_quart,
        ENNReal.ofReal (‖g (c • (z - t • e)) - v‖ ^ 2) ≤
      ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal B := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
    have himg : (fun z : E ↦ z - t • e) '' B_quart ⊆ S := by
      rintro w ⟨z, hz, rfl⟩
      have hz_norm : ‖z‖ ≤ 1 / 4 := by
        simpa [B_quart, Metric.mem_closedBall, dist_zero_right] using hz
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
      simp only [S, Metric.mem_closedBall, dist_zero_right]
      calc ‖z - t • e‖ ≤ ‖z‖ + ‖t • e‖ := norm_sub_le z (t • e)
        _ = ‖z‖ + |t| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 / 4 + 1 * 1 := by rw [he]; linarith
        _ ≤ 2 := by norm_num
    have htrans : ∫⁻ z in B_quart, ENNReal.ofReal (‖g (c • (z - t • e)) - v‖ ^ 2) =
        ∫⁻ w in (fun z : E ↦ z - t • e) '' B_quart, ENNReal.ofReal (‖g (c • w) - v‖ ^ 2) := by
      have hmp := measurePreserving_sub_right volume (t • e)
      exact hmp.setLIntegral_comp_emb (measurableEmbedding_subRight _)
        (fun w : E ↦ ENNReal.ofReal (‖g (c • w) - v‖ ^ 2)) B_quart
    rw [htrans]
    have hS_enn : ENNReal.ofReal (∫ w in S, ‖g (c • w) - v‖ ^ 2) =
        ∫⁻ w in S, ENNReal.ofReal (‖g (c • w) - v‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal
        (((hg.comp (continuous_const_smul c)).sub continuous_const).norm.pow 2
          |>.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 2))
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact (lintegral_mono_set himg).trans (hS_enn ▸ ENNReal.ofReal_le_ofReal hpoinc)
  refine hrow_bd.trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Triangle inequality for segment averages over `closedBall 0 (1/2) ×ˢ closedBall 0 (1/4)`. -/
theorem intervalIntegral_prod_closedBall_tri_le {g : E → E} (hg : Continuous g)
    (c : ℝ) (v₁ v₂ : E) :
    ∫ p in closedBall (0 : E) (1 / 2) ×ˢ closedBall (0 : E) (1 / 4),
        ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₁‖ ≤
      (∫ p in closedBall (0 : E) (1 / 2) ×ˢ closedBall (0 : E) (1 / 4),
          ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₂‖) +
        volume.real (closedBall (0 : E) (1 / 2)) *
          volume.real (closedBall (0 : E) (1 / 4)) * ‖v₂ - v₁‖ := by
  let B_half : Set E := closedBall (0 : E) (1 / 2)
  let B_quart : Set E := closedBall (0 : E) (1 / 4)
  let φ_m : E × E → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₂‖
  let φ_v : E × E → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₁‖
  have hcont_mv : ∀ w : E, Continuous (fun q : (E × E) × ℝ ↦
      ‖g (c • ((1 - q.2) • q.1.2 + q.2 • q.1.1)) - w‖) := fun w ↦
    ((hg.comp ((continuous_const_smul _).comp
      (((continuous_const.sub continuous_snd).smul
        (continuous_snd.comp continuous_fst)).add
        (continuous_snd.smul (continuous_fst.comp continuous_fst))))).sub continuous_const).norm
  have hK_prod : IsCompact (B_half ×ˢ B_quart) :=
    (isCompact_closedBall (0 : E) (1 / 2)).prod (isCompact_closedBall (0 : E) (1 / 4))
  have hφv_int : IntegrableOn φ_v (B_half ×ˢ B_quart) volume :=
    (continuous_intervalIntegral_unit (hcont_mv v₁)).continuousOn.integrableOn_compact hK_prod
  have hφm_int : IntegrableOn φ_m (B_half ×ˢ B_quart) volume :=
    (continuous_intervalIntegral_unit (hcont_mv v₂)).continuousOn.integrableOn_compact hK_prod
  have hpt_φ : ∀ p ∈ B_half ×ˢ B_quart, φ_v p ≤ φ_m p + ‖v₂ - v₁‖ := fun p _ ↦ by
    have h1 : ∀ t : ℝ, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₁‖ ≤
        ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₂‖ + ‖v₂ - v₁‖ := fun t ↦ by
      calc ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₁‖
          = ‖(g (c • ((1 - t) • p.2 + t • p.1)) - v₂) + (v₂ - v₁)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hc1 : Continuous (fun t : ℝ ↦ ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₁‖) :=
      (hcont_mv v₁).comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun t : ℝ ↦ ‖g (c • ((1 - t) • p.2 + t • p.1)) - v₂‖) :=
      (hcont_mv v₂).comp (continuous_const.prodMk continuous_id)
    calc φ_v p ≤ ∫ t in (0 : ℝ)..1,
          (‖g (c • ((1 - t) • p.2 + t • p.1)) - v₂‖ + ‖v₂ - v₁‖) :=
          intervalIntegral.integral_mono zero_le_one (hc1.intervalIntegrable 0 1)
            ((hc2.add continuous_const).intervalIntegrable 0 1) h1
      _ = φ_m p + ‖v₂ - v₁‖ := by
          rw [intervalIntegral.integral_add (hc2.intervalIntegrable 0 1)
            (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const,
            sub_zero, one_smul]
  have hmono := setIntegral_mono_on hφv_int
    (hφm_int.add (integrableOn_const hK_prod.measure_lt_top.ne))
    (measurableSet_closedBall.prod measurableSet_closedBall) hpt_φ
  rw [integral_add' hφm_int (integrableOn_const hK_prod.measure_lt_top.ne),
    setIntegral_const, smul_eq_mul, Measure.volume_eq_prod, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def] at hmono
  exact hmono

private lemma lintegral_prod_closedBall_sq_le {g : E → E} (hg : Continuous g)
    (c : ℝ) (v : E) {B : ℝ}
    (hpoinc : ∫ w in closedBall (0 : E) 2, ‖g (c • w) - v‖ ^ 2 ≤ B) :
    ∫ p in closedBall (0 : E) (1 / 2) ×ˢ closedBall (0 : E) (1 / 4),
        ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ ^ 2 ≤
      max (volume.real (closedBall (0 : E) (1 / 4)))
          (volume.real (closedBall (0 : E) (1 / 2))) * (2 : ℝ) ^ finrank ℝ E * B := by
  let S : Set E := closedBall (0 : E) 2
  let B_half : Set E := closedBall (0 : E) (1 / 2)
  let B_quart : Set E := closedBall (0 : E) (1 / 4)
  have hB_nn : 0 ≤ B :=
    (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _).trans hpoinc
  let ψ_m : E × E → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ ^ 2
  have hcont_m : Continuous (fun q : (E × E) × ℝ ↦
      ‖g (c • ((1 - q.2) • q.1.2 + q.2 • q.1.1)) - v‖) :=
    ((hg.comp ((continuous_const_smul c).comp
      (((continuous_const.sub continuous_snd).smul
        (continuous_snd.comp continuous_fst)).add
        (continuous_snd.smul (continuous_fst.comp continuous_fst))))).sub continuous_const).norm
  have hψm_cont : Continuous ψ_m := continuous_intervalIntegral_unit (hcont_m.pow 2)
  have hψm_int : IntegrableOn ψ_m (B_half ×ˢ B_quart) volume :=
    hψm_cont.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : E) (1 / 2)).prod (isCompact_closedBall (0 : E) (1 / 4)))
  have hψ_bd_enn : ENNReal.ofReal (∫ p in B_half ×ˢ B_quart, ψ_m p) ≤
      max (volume B_quart) (volume B_half) * ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ E) *
        ENNReal.ofReal B := by
    have hψ_enn : ENNReal.ofReal (∫ p in B_half ×ˢ B_quart, ψ_m p) =
        ∫⁻ y in B_half, ∫⁻ z in B_quart, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖g (c • ((1 - t) • z + t • y)) - v‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψm_int (ae_of_all _ fun _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _),
        Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.lintegral_prod _ hψm_cont.measurable.ennreal_ofReal.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_closedBall fun y _ ↦
        setLIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
      have ht_cont : Continuous (fun t : ℝ ↦ ‖g (c • ((1 - t) • z + t • y)) - v‖ ^ 2) :=
        (((hg.comp ((continuous_const_smul c).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))).sub continuous_const).norm).pow 2
      dsimp only [ψ_m]
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal
          (ht_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← setLIntegral_congr Ioo_ae_eq_Ioc]
    rw [hψ_enn]
    have hBq_sub : B_quart ⊆ S := Metric.closedBall_subset_closedBall (by norm_num)
    have hBh_sub : B_half ⊆ S := Metric.closedBall_subset_closedBall (by norm_num)
    have hlin_bd := lintegral_closedBall_average_affine_t measurableSet_closedBall
      measurableSet_closedBall measurableSet_closedBall hBq_sub hBh_sub
      (convex_closedBall (0 : E) 2)
      (φ := fun w : E ↦ ‖g (c • w) - v‖ ^ 2)
      (((hg.comp (continuous_const_smul c)).sub (continuous_const (y := v))).norm.pow 2)
    refine hlin_bd.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have hS_enn : ENNReal.ofReal (∫ w in S, ‖g (c • w) - v‖ ^ 2) =
        ∫⁻ w in S, ENNReal.ofReal (‖g (c • w) - v‖ ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal
        (((hg.comp (continuous_const_smul c)).sub continuous_const).norm.pow 2
          |>.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 2))
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [← hS_enn]
    exact ENNReal.ofReal_le_ofReal hpoinc
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine hψ_bd_enn.trans_eq ?_
  have hmax_eq : max (volume B_quart) (volume B_half) =
      ENNReal.ofReal (max (volume.real B_quart) (volume.real B_half)) := by
    rw [measureReal_def, measureReal_def, ENNReal.ofReal_max,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
      ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  rw [hmax_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-- Cauchy–Schwarz segment-average bound on `closedBall 0 (1/2) ×ˢ closedBall 0 (1/4)`. -/
theorem intervalIntegral_prod_closedBall_cs_le {g : E → E} (hg : Continuous g)
    (c : ℝ) (v : E) {B : ℝ}
    (hBh_pos : 0 < volume.real (closedBall (0 : E) (1 / 2)))
    (hBq_pos : 0 < volume.real (closedBall (0 : E) (1 / 4)))
    (hpoinc : ∫ w in closedBall (0 : E) 2, ‖g (c • w) - v‖ ^ 2 ≤ B) :
    ∫ p in closedBall (0 : E) (1 / 2) ×ˢ closedBall (0 : E) (1 / 4),
        ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ ≤
      volume.real (closedBall (0 : E) (1 / 2)) * volume.real (closedBall (0 : E) (1 / 4)) *
        √((max (volume.real (closedBall (0 : E) (1 / 4)))
            (volume.real (closedBall (0 : E) (1 / 2))) * (2 : ℝ) ^ finrank ℝ E) /
          (volume.real (closedBall (0 : E) (1 / 2)) *
            volume.real (closedBall (0 : E) (1 / 4))) * B) := by
  let B_half : Set E := closedBall (0 : E) (1 / 2)
  let B_quart : Set E := closedBall (0 : E) (1 / 4)
  set M_v := max (volume.real B_quart) (volume.real B_half)
  set C_e := √((M_v * (2 : ℝ) ^ finrank ℝ E) / (volume.real B_half * volume.real B_quart) * B)
  let φ_m : E × E → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖
  let ψ_m : E × E → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ ^ 2
  have hB_nn : 0 ≤ B :=
    (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _).trans hpoinc
  have hcont_m : Continuous (fun q : (E × E) × ℝ ↦
      ‖g (c • ((1 - q.2) • q.1.2 + q.2 • q.1.1)) - v‖) :=
    ((hg.comp ((continuous_const_smul c).comp
      (((continuous_const.sub continuous_snd).smul
        (continuous_snd.comp continuous_fst)).add
        (continuous_snd.smul (continuous_fst.comp continuous_fst))))).sub continuous_const).norm
  have hK_prod : IsCompact (B_half ×ˢ B_quart) :=
    (isCompact_closedBall (0 : E) (1 / 2)).prod (isCompact_closedBall (0 : E) (1 / 4))
  have hφm_cont : Continuous φ_m := continuous_intervalIntegral_unit hcont_m
  have hψm_cont : Continuous ψ_m := continuous_intervalIntegral_unit (hcont_m.pow 2)
  have hφm_int : IntegrableOn φ_m (B_half ×ˢ B_quart) volume :=
    hφm_cont.continuousOn.integrableOn_compact hK_prod
  have hψm_int : IntegrableOn ψ_m (B_half ×ˢ B_quart) volume :=
    hψm_cont.continuousOn.integrableOn_compact hK_prod
  have hpt_cs : ∀ p : E × E, (φ_m p) ^ 2 ≤ ψ_m p := fun p ↦ by
    have hc : Continuous (fun t : ℝ ↦ ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖) :=
      ((hg.comp ((continuous_const_smul c).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)))).sub continuous_const).norm
    have hcs := (integrable_mul_of_sq_integrable (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖)
      (fun _ ↦ zero_le_one) (fun _ ↦ norm_nonneg _)
      aestronglyMeasurable_const hc.aestronglyMeasurable (integrableOn_const (by simp))
      ((hc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).2
    have h1_t : ∫ _ in Set.Ioc (0 : ℝ) 1, ((1 : ℝ) ^ 2) = 1 := by simp
    have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ ≤
        √(∫ t in Set.Ioc (0 : ℝ) 1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ ^ 2) := by
      simpa [h1_t] using hcs
    have hnn1 : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖g (c • ((1 - t) • p.2 + t • p.1)) - v‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    dsimp only [φ_m, ψ_m]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact (pow_le_pow_left₀ hnn1 h1 2).trans_eq (Real.sq_sqrt hnn2)
  have hφ2_int : IntegrableOn (fun p : E × E ↦ (φ_m p) ^ 2) (B_half ×ˢ B_quart) volume :=
    (hφm_cont.pow 2).continuousOn.integrableOn_compact hK_prod
  have hcs_prod := (integrable_mul_of_sq_integrable (μ := volume.restrict (B_half ×ˢ B_quart))
    (f := fun _ : E × E ↦ (1 : ℝ)) (g := φ_m) (fun _ ↦ zero_le_one)
    (fun p ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)
    aestronglyMeasurable_const hφm_int.aestronglyMeasurable
    (integrableOn_const hK_prod.measure_lt_top.ne) hφ2_int).2
  have hvol_prod : volume.real (B_half ×ˢ B_quart) = volume.real B_half * volume.real B_quart := by
    rw [Measure.volume_eq_prod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have h1_prod : ∫ _ in B_half ×ˢ B_quart, ((1 : ℝ) ^ 2) =
      volume.real B_half * volume.real B_quart := by
    rw [setIntegral_const, smul_eq_mul, one_pow, mul_one, hvol_prod]
  have hψ_bd : ∫ p in B_half ×ˢ B_quart, ψ_m p ≤ M_v * (2 : ℝ) ^ finrank ℝ E * B :=
    lintegral_prod_closedBall_sq_le hg c v hpoinc
  have hφ2_le_ψ : ∫ p in B_half ×ˢ B_quart, (φ_m p) ^ 2 ≤ M_v * (2 : ℝ) ^ finrank ℝ E * B :=
    (setIntegral_mono_on hφ2_int hψm_int
      (measurableSet_closedBall.prod measurableSet_closedBall) fun p _ ↦ hpt_cs p).trans hψ_bd
  have hvol_nn : 0 ≤ volume.real B_half * volume.real B_quart := mul_nonneg hBh_pos.le hBq_pos.le
  have hprod_le : (∫ p in B_half ×ˢ B_quart, φ_m p) ^ 2 ≤
      (volume.real B_half * volume.real B_quart * C_e) ^ 2 := by
    have hcs1 : ∫ p in B_half ×ˢ B_quart, φ_m p ≤
        √(volume.real B_half * volume.real B_quart) *
          √(∫ p in B_half ×ˢ B_quart, (φ_m p) ^ 2) := by
      simpa only [one_mul, h1_prod] using hcs_prod
    have hnn1 : 0 ≤ ∫ p in B_half ×ˢ B_quart, φ_m p :=
      setIntegral_nonneg (measurableSet_closedBall.prod measurableSet_closedBall)
        fun p _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ ∫ p in B_half ×ˢ B_quart, (φ_m p) ^ 2 :=
      setIntegral_nonneg (measurableSet_closedBall.prod measurableSet_closedBall)
        fun _ _ ↦ sq_nonneg _
    have hc_sq : C_e ^ 2 =
        (M_v * (2 : ℝ) ^ finrank ℝ E) / (volume.real B_half * volume.real B_quart) * B := by
      dsimp only [C_e]
      exact Real.sq_sqrt (by positivity)
    calc (∫ p in B_half ×ˢ B_quart, φ_m p) ^ 2
        ≤ (√(volume.real B_half * volume.real B_quart) *
            √(∫ p in B_half ×ˢ B_quart, (φ_m p) ^ 2)) ^ 2 := pow_le_pow_left₀ hnn1 hcs1 2
      _ = (volume.real B_half * volume.real B_quart) * ∫ p in B_half ×ˢ B_quart, (φ_m p) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hvol_nn, Real.sq_sqrt hnn2]
      _ ≤ (volume.real B_half * volume.real B_quart) * (M_v * (2 : ℝ) ^ finrank ℝ E * B) :=
          mul_le_mul_of_nonneg_left hφ2_le_ψ hvol_nn
      _ = (volume.real B_half * volume.real B_quart * C_e) ^ 2 := by
          rw [mul_pow, mul_pow, hc_sq]
          dsimp only [B_half, B_quart] at hBh_pos hBq_pos ⊢
          field_simp [hBh_pos.ne', hBq_pos.ne']
  have hnn_lhs : 0 ≤ ∫ p in B_half ×ˢ B_quart, φ_m p :=
    setIntegral_nonneg (measurableSet_closedBall.prod measurableSet_closedBall)
      fun p _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hnn_rhs : 0 ≤ volume.real B_half * volume.real B_quart * C_e :=
    mul_nonneg hvol_nn (Real.sqrt_nonneg _)
  calc ∫ p in B_half ×ˢ B_quart, φ_m p
      = √((∫ p in B_half ×ˢ B_quart, φ_m p) ^ 2) := (Real.sqrt_sq hnn_lhs).symm
    _ ≤ √((volume.real B_half * volume.real B_quart * C_e) ^ 2) := Real.sqrt_le_sqrt hprod_le
    _ = volume.real B_half * volume.real B_quart * C_e := Real.sqrt_sq hnn_rhs

end BallAverageHelpers

end Papers.arxiv_2601_12944
