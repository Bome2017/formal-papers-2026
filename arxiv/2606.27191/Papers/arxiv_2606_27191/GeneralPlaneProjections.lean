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

public import Papers.arxiv_2606_27191.GeneralPlaneSublevel
public import Papers.arxiv_2606_27191.HomogeneousSharpness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Orthogonal Projections onto General Linear Subspaces in $\mathbb{P}^n$

Formalization of the negative-moment collar integrals, Theorem 5.3,
Theorem 1.3, sharpness of $\dim A > m + 1$, and Remark 5.4
sharpness and repairs (`main.tex`, lines 172–185 and 484–613) of Harris–Mattila under standard
Lean axioms:

1. Layer-cake negative-moment collar bounds for $\int_{G_c} \|P(p)\|^{-s}\,d\lambda_{n+1,m}(P)$
   and $\int_{G_c} \|P(p)\|^{-2s}\,d\lambda_{n+1,m}(P)$.
2. Theorem 5.3 (`\label{projplanes}`, `2 ≤ m ≤ n`): parabolic Hausdorff dimension lower bound for
   $\dim A \le 2$, Euclidean/parabolic doubling equality for $\dim_E A \le 1$, and positive
   $m$-dimensional Lebesgue measure for $\dim A > m + 1$.
3. Theorem 1.3 (`\label{projplanesint}`, `1 ≤ m ≤ n`): full range combining `m = 1` and
   `2 ≤ m ≤ n`.
4. Sharpness of $\dim A > m + 1$ (`main.tex:184`) and Remark 5.4 (`main.tex:607–613`)
   counterexample and valid sharpness statements.

## Main declarations

- `Papers.arxiv_2606_27191.lintegral_bundleCollar_parabolicKernel_le`,
  `Papers.arxiv_2606_27191.lintegral_bundleCollar_parabolicKernel_two_mul_le`: collar
  negative-moment bounds via layer-cake integration.
- `Papers.arxiv_2606_27191.projplanes_part1`,
  `Papers.arxiv_2606_27191.projplanes_part2`,
  `Papers.arxiv_2606_27191.projplanes_part3`,
  `Papers.arxiv_2606_27191.projplanes`: Theorem 5.3 (`2 ≤ m ≤ n`).
- `Papers.arxiv_2606_27191.projplanesint_part1`,
  `Papers.arxiv_2606_27191.projplanesint_part2`,
  `Papers.arxiv_2606_27191.projplanesint_part3`,
  `Papers.arxiv_2606_27191.projplanesint`: Theorem 1.3 (`1 ≤ m ≤ n`).
- `Papers.arxiv_2606_27191.projplanesint_part3_sharp`: sharpness of $\dim A > m + 1$.
- `Papers.arxiv_2606_27191.remark54_subspace_counterexample`,
  `Papers.arxiv_2606_27191.remark54_valid_full_subspace`,
  `Papers.arxiv_2606_27191.remark54_sharpness_vertical_line`: Remark 5.4 counterexample and
  valid sharpness repairs.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 1 (`lines 172–185`): Theorem 1.3 and sharpness of
    $\dim A > m + 1$.
  - Section 5 (`\label{Projections onto general subspaces}`, `lines 484–613`): negative-moment
    estimates (`lines 583–601`), Theorem 5.3 (`\label{projplanes}`, `lines 486–605`), and
    Remark 5.4 (`lines 607–613`).

## Formalization Notes

In `main.tex` (`arXiv:2606.27191`, Remark 5.4, `line 608`), two
statement discrepancies occur:

1. Typographical dimension-index swap: the remark writes $G(n, m + 1)$ instead of $G(n + 1, m)$
   when conjecturing $\dim P_V(A) \ge \dim A$ for almost all $V$ when $\dim A \le m + 1$.
2. Overbroad subset sharpness claim: the remark writes *"if $A \subset W$ for some
   non-horizontal $W \in G(n+1, m)$, then $\dim P_V(A) = \dim A$ for almost all $V \in
   G(n+1, m)$"*. For $2 \le m \le n$, every non-horizontal $m$-plane $W$ contains a
   non-trivial horizontal subspace $W \cap H_n$ of dimension $m - 1 \ge 1$; taking $A \subset
   W \cap H_n$ to be a unit horizontal line segment gives $\dim A = 1$ while $\dim P_V(A) = 2$
   for almost all $V \in G(n+1, m)$ (`remark54_subspace_counterexample`). Valid sharpness
   statements hold when $A = W$ is the full non-horizontal $m$-plane (`\dim A = m + 1`,
   `remark54_valid_full_subspace`) and when $A$ is a Borel subset of the vertical axis
   (`remark54_sharpness_vertical_line`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Grass (n m : ℕ) := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m

/-! ### 1. Layer-Cake Negative-Moment Collar Bounds -/

section LayerCakeCollar

private lemma continuous_parabolicNorm_proj_gpp {n m : ℕ} (p : Euc (n + 1)) :
    Continuous fun P : Grass (n + 1) m ↦ parabolicNorm (P.1 p) :=
  (continuous_parabolicNorm n).comp
    (isBoundedBilinearMap_apply.continuous.comp (continuous_subtype_val.prodMk continuous_const))

private lemma lintegral_bundleCollar_parabolicKernel_aux {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c t α C₀ u : ℝ} (hc : 0 < c) (ht0 : 0 < t) (htα : t < α) (hC₀ : 0 < C₀) (hu0 : 0 < u)
    (p : Euc (n + 1))
    (hsub : ∀ δ : ℝ, 0 < δ → δ < c / 2 →
      bundleGrassmannianMeasure n m hm2 hmn
          {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal u)⁻¹) :
    ∫⁻ P in bundleCollar n m c, parabolicKernel t (P.1 p)
        ∂(bundleGrassmannianMeasure n m hm2 hmn) ≤
      ENNReal.ofReal (max ((c / 2) ^ (-t)) (1 + C₀ / (α / t - 1))) *
        (1 + ENNReal.ofReal u ^ (-t / α)) := by
  let lam := bundleGrassmannianMeasure n m hm2 hmn
  let μ := lam.restrict (bundleCollar n m c)
  have hα0 : 0 < α := ht0.trans htα
  have hcol_meas : MeasurableSet (bundleCollar n m c) := measurableSet_bundleCollar hc.le
  have hzero : μ {P : Grass (n + 1) m | parabolicNorm (P.1 p) = 0} = 0 := by
    have hZ_meas : MeasurableSet {P : Grass (n + 1) m | parabolicNorm (P.1 p) = 0} :=
      (isClosed_eq (continuous_parabolicNorm_proj_gpp p) continuous_const).measurableSet
    have hle_k : ∀ k : ℕ, μ {P : Grass (n + 1) m | parabolicNorm (P.1 p) = 0} ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹ *
          ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ α) := fun k ↦ by
      let δ : ℝ := min (c / 4) (1 / ((k : ℝ) + 1))
      have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
      have hδc : δ < c / 2 := (min_le_left _ _).trans_lt (by linarith)
      have hsubZ : {P : Grass (n + 1) m | parabolicNorm (P.1 p) = 0} ⊆
          {P : Grass (n + 1) m | parabolicNorm (P.1 p) < δ} := fun P hP ↦ by
        change parabolicNorm (P.1 p) < δ
        rw [show parabolicNorm (P.1 p) = 0 from hP]; exact hδ0
      have hsub_meas : MeasurableSet {P : Grass (n + 1) m | parabolicNorm (P.1 p) < δ} :=
        (isOpen_lt (continuous_parabolicNorm_proj_gpp p) continuous_const).measurableSet
      have hset_eq : {P : Grass (n + 1) m | parabolicNorm (P.1 p) < δ} ∩ bundleCollar n m c =
          {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} := by
        ext P; simp [and_comm]
      have hδα : ENNReal.ofReal (δ ^ α) ≤ ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ α) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ0.le (min_le_right _ _) hα0.le)
      calc μ {P | parabolicNorm (P.1 p) = 0}
          ≤ μ {P | parabolicNorm (P.1 p) < δ} := measure_mono hsubZ
        _ = lam {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} := by
            rw [Measure.restrict_apply hsub_meas, hset_eq]
        _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal u)⁻¹ :=
            hsub δ hδ0 hδc
        _ = ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹ * ENNReal.ofReal (δ ^ α) := by ac_rfl
        _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹ *
              ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ α) := by gcongr
    have htend0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
      rw [← Real.zero_rpow hα0.ne']
      exact ((Real.continuous_rpow_const hα0.le).tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    have htend1 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ α))
        atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp htend0
    have hne_top : ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hu0).ne')
    exact nonpos_iff_eq_zero.mp
      (ge_of_tendsto' (by simpa using ENNReal.Tendsto.const_mul htend1 (Or.inr hne_top)) hle_k)
  have hae_pos : ∀ᵐ P ∂μ, 0 < parabolicNorm (P.1 p) := by
    rw [ae_iff]
    refine measure_mono_null (fun P hP ↦ ?_) hzero
    exact le_antisymm (not_lt.mp hP) (parabolicNorm_nonneg _)
  have hker_eq : (fun P : Grass (n + 1) m ↦ parabolicKernel t (P.1 p)) =ᵐ[μ]
      fun P ↦ ENNReal.ofReal (parabolicNorm (P.1 p) ^ (-t)) := by
    filter_upwards [hae_pos] with P hP
    rw [parabolicKernel_def, ENNReal.ofReal_rpow_of_pos hP]
  have hf_nn : 0 ≤ᵐ[μ] fun P : Grass (n + 1) m ↦ parabolicNorm (P.1 p) ^ (-t) :=
    Eventually.of_forall fun _ ↦ Real.rpow_nonneg (parabolicNorm_nonneg _) _
  have hf_meas : AEMeasurable (fun P : Grass (n + 1) m ↦ parabolicNorm (P.1 p) ^ (-t)) μ :=
    ((continuous_parabolicNorm_proj_gpp p).measurable.pow_const (-t)).aemeasurable
  rw [lintegral_congr_ae hker_eq, lintegral_eq_lintegral_meas_lt μ hf_nn hf_meas]
  let r₀ : ℝ := (c / 2) ^ (-t)
  let r₁ : ℝ := max r₀ (u ^ (-t / α))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos (le_max_left _ _)
  have hsplit_set : Ioi (0 : ℝ) = Ioc 0 r₁ ∪ Ioi r₁ := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hr; by_cases h : r ≤ r₁
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hr, _⟩ | hr)
      · exact hr
      · exact hr₁_pos.trans hr
  have hsplit_int :
      (∫⁻ r in Ioi (0 : ℝ), μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)}) =
        (∫⁻ r in Ioc 0 r₁, μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)}) +
          (∫⁻ r in Ioi r₁, μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)}) := by
    rw [hsplit_set, Measure.restrict_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
      lintegral_add_measure]
  have hpiece1 :
      (∫⁻ r in Ioc 0 r₁, μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)}) ≤
        ENNReal.ofReal r₀ + ENNReal.ofReal u ^ (-t / α) := by
    have hle1 : ∀ r : ℝ, μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)} ≤ 1 :=
      fun _ ↦ (measure_mono (subset_univ _)).trans <| by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (subset_univ _)).trans_eq measure_univ
    have hvol : (∫⁻ _ in Ioc 0 r₁, (1 : ℝ≥0∞)) = ENNReal.ofReal r₁ := by
      rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    have hr₁_le : r₁ ≤ r₀ + u ^ (-t / α) :=
      max_le (le_add_of_nonneg_right (Real.rpow_nonneg hu0.le _))
        (le_add_of_nonneg_left hr₀_pos.le)
    calc (∫⁻ r in Ioc 0 r₁, μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)})
        ≤ ∫⁻ _ in Ioc 0 r₁, (1 : ℝ≥0∞) := lintegral_mono hle1
      _ = ENNReal.ofReal r₁ := hvol
      _ ≤ ENNReal.ofReal (r₀ + u ^ (-t / α)) := ENNReal.ofReal_le_ofReal hr₁_le
      _ = ENNReal.ofReal r₀ + ENNReal.ofReal u ^ (-t / α) := by
          rw [ENNReal.ofReal_add hr₀_pos.le (Real.rpow_nonneg hu0.le _),
            ENNReal.ofReal_rpow_of_pos hu0]
  have hpiece2 :
      (∫⁻ r in Ioi r₁, μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)}) ≤
        ENNReal.ofReal (C₀ / (α / t - 1)) * ENNReal.ofReal u ^ (-t / α) := by
    have hsub_r : ∀ r : ℝ, r₁ < r →
        μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)} ≤
          (ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹) * ENNReal.ofReal (r ^ (-α / t)) := by
      intro r hr
      have hr0 : 0 < r := hr₁_pos.trans hr
      let δ : ℝ := r ^ (-1 / t)
      have hδ0 : 0 < δ := Real.rpow_pos_of_pos hr0 _
      have hset_sub : {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)} ⊆
          {P : Grass (n + 1) m | parabolicNorm (P.1 p) < δ} := by
        intro P hP
        change r < parabolicNorm (P.1 p) ^ (-t) at hP
        have hP_pos : 0 < parabolicNorm (P.1 p) := by
          by_contra hle; push Not at hle
          have h0 : parabolicNorm (P.1 p) = 0 := le_antisymm hle (parabolicNorm_nonneg _)
          rw [h0, Real.zero_rpow (neg_ne_zero.mpr ht0.ne')] at hP
          exact (hr0.trans hP).false
        have hlt_inv : parabolicNorm (P.1 p) ^ t < r⁻¹ := by
          rw [Real.rpow_neg hP_pos.le] at hP
          exact (lt_inv_comm₀ hr0 (Real.rpow_pos_of_pos hP_pos t)).mp hP
        have hlt_pow :=
          Real.rpow_lt_rpow (Real.rpow_pos_of_pos hP_pos t).le hlt_inv (inv_pos.mpr ht0)
        rwa [← Real.rpow_mul hP_pos.le, mul_inv_cancel₀ ht0.ne', Real.rpow_one,
          Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, show (-t⁻¹ : ℝ) = -1 / t by ring]
          at hlt_pow
      have hsub_meas : MeasurableSet {P : Grass (n + 1) m | parabolicNorm (P.1 p) < δ} :=
        (isOpen_lt (continuous_parabolicNorm_proj_gpp p) continuous_const).measurableSet
      have hset_eq : {P : Grass (n + 1) m | parabolicNorm (P.1 p) < δ} ∩ bundleCollar n m c =
          {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} := by
        ext P; simp [and_comm]
      have hδc : δ < c / 2 := by
        have hr₀_lt : r₀ < r := (le_max_left _ _).trans_lt hr
        have hpow_lt := Real.rpow_lt_rpow hr₀_pos.le hr₀_lt (inv_pos.mpr ht0)
        have hlhs : r₀ ^ t⁻¹ = (c / 2)⁻¹ := by
          dsimp only [r₀]
          rw [← Real.rpow_mul (by positivity), neg_mul, mul_inv_cancel₀ ht0.ne',
            Real.rpow_neg_one]
        rw [hlhs] at hpow_lt
        have hinv := inv_strictAnti₀ (by positivity) hpow_lt
        rwa [inv_inv, ← Real.rpow_neg hr0.le, show (-t⁻¹ : ℝ) = -1 / t by ring] at hinv
      have hδα_eq : δ ^ α = r ^ (-α / t) := by
        dsimp only [δ]; rw [← Real.rpow_mul hr0.le]; congr 1; ring
      calc μ {P | r < parabolicNorm (P.1 p) ^ (-t)}
          ≤ μ {P | parabolicNorm (P.1 p) < δ} := measure_mono hset_sub
        _ = lam {P ∈ bundleCollar n m c | parabolicNorm (P.1 p) < δ} := by
            rw [Measure.restrict_apply hsub_meas, hset_eq]
        _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (δ ^ α) * (ENNReal.ofReal u)⁻¹ := hsub δ hδ0 hδc
        _ = (ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹) * ENNReal.ofReal (r ^ (-α / t)) := by
            rw [hδα_eq]; ac_rfl
    have hlt_neg1 : -α / t < -1 := by
      rw [neg_div, neg_lt_neg_iff]
      exact (one_lt_div ht0).mpr htα
    have hint : IntegrableOn (fun r : ℝ ↦ r ^ (-α / t)) (Ioi r₁) :=
      integrableOn_Ioi_rpow_of_lt hlt_neg1 hr₁_pos
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi r₁)] fun r : ℝ ↦ r ^ (-α / t) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        (Real.rpow_pos_of_pos (hr₁_pos.trans hr) _).le
    have hmeas_r : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (-α / t)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    have heval : (∫⁻ r in Ioi r₁, ENNReal.ofReal (r ^ (-α / t))) =
        ENNReal.ofReal ((α / t - 1)⁻¹ * r₁ ^ (1 - α / t)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        integral_Ioi_rpow_of_lt hlt_neg1 hr₁_pos]
      congr 1
      rw [show (-α / t + 1 : ℝ) = -(α / t - 1) by ring, show 1 - α / t = -(α / t - 1) by ring,
        neg_div_neg_eq, div_eq_inv_mul]
    have hpow_le : r₁ ^ (1 - α / t) ≤ u ^ (1 - t / α) := by
      have hexp_le : 1 - α / t ≤ 0 := by linarith [(one_lt_div ht0).mpr htα]
      have hu_pow_le : u ^ (-t / α) ≤ r₁ := le_max_right _ _
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu0 _) hu_pow_le hexp_le
      refine h1.trans_eq ?_
      rw [← Real.rpow_mul hu0.le]
      congr 1; field_simp [ht0.ne', hα0.ne']; ring
    have hconst_le : (ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹) *
          ENNReal.ofReal ((α / t - 1)⁻¹ * r₁ ^ (1 - α / t)) ≤
        ENNReal.ofReal (C₀ / (α / t - 1)) * ENNReal.ofReal u ^ (-t / α) := by
      have hsub1_pos : 0 < α / t - 1 := sub_pos.mpr ((one_lt_div ht0).mpr htα)
      rw [← ENNReal.ofReal_inv_of_pos hu0, ENNReal.ofReal_rpow_of_pos hu0,
        ← ENNReal.ofReal_mul hC₀.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (C₀ * u⁻¹) * ((α / t - 1)⁻¹ * r₁ ^ (1 - α / t))
          ≤ (C₀ * u⁻¹) * ((α / t - 1)⁻¹ * u ^ (1 - t / α)) := by gcongr
        _ = (C₀ / (α / t - 1)) * (u ^ (-1 : ℝ) * u ^ (1 - t / α)) := by
            rw [Real.rpow_neg_one]; ring
        _ = C₀ / (α / t - 1) * u ^ (-t / α) := by
            rw [← Real.rpow_add hu0]; congr 2; ring
    calc (∫⁻ r in Ioi r₁, μ {P : Grass (n + 1) m | r < parabolicNorm (P.1 p) ^ (-t)})
        ≤ ∫⁻ r in Ioi r₁, (ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹) *
            ENNReal.ofReal (r ^ (-α / t)) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ hsub_r r hr)
      _ = (ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹) *
            ∫⁻ r in Ioi r₁, ENNReal.ofReal (r ^ (-α / t)) := lintegral_const_mul _ hmeas_r
      _ = (ENNReal.ofReal C₀ * (ENNReal.ofReal u)⁻¹) *
            ENNReal.ofReal ((α / t - 1)⁻¹ * r₁ ^ (1 - α / t)) := by rw [heval]
      _ ≤ ENNReal.ofReal (C₀ / (α / t - 1)) * ENNReal.ofReal u ^ (-t / α) := hconst_le
  let C : ℝ := max ((c / 2) ^ (-t)) (1 + C₀ / (α / t - 1))
  have hC1 : ENNReal.ofReal r₀ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hC2 : 1 + ENNReal.ofReal (C₀ / (α / t - 1)) ≤ ENNReal.ofReal C := by
    have hsub1_pos : 0 < α / t - 1 := sub_pos.mpr ((one_lt_div ht0).mpr htα)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  rw [hsplit_int]
  calc (∫⁻ r in Ioc 0 r₁, μ {P | r < parabolicNorm (P.1 p) ^ (-t)}) +
        (∫⁻ r in Ioi r₁, μ {P | r < parabolicNorm (P.1 p) ^ (-t)})
      ≤ (ENNReal.ofReal r₀ + ENNReal.ofReal u ^ (-t / α)) +
          ENNReal.ofReal (C₀ / (α / t - 1)) * ENNReal.ofReal u ^ (-t / α) :=
        add_le_add hpiece1 hpiece2
    _ = ENNReal.ofReal r₀ +
          (1 + ENNReal.ofReal (C₀ / (α / t - 1))) * ENNReal.ofReal u ^ (-t / α) := by ring
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C * ENNReal.ofReal u ^ (-t / α) := by gcongr
    _ = ENNReal.ofReal C * (1 + ENNReal.ofReal u ^ (-t / α)) := by rw [mul_add, mul_one]

/-- Collar negative-moment bound for the parabolic kernel `parabolicKernel s (P.1 p)` when
`parabolicNorm p < 1`, $0 < s < \alpha < 2$. -/
theorem lintegral_bundleCollar_parabolicKernel_le {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c s α : ℝ} (hc : 0 < c) (hs0 : 0 < s) (hsα : s < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : EuclideanSpace ℝ (Fin (n + 1)), parabolicNorm p < 1 →
      ∫⁻ P in bundleCollar n m c, parabolicKernel s (P.1 p)
        ∂(bundleGrassmannianMeasure n m hm2 hmn) ≤
          ENNReal.ofReal C * (1 + parabolicKernel (2 * s / α) p) := by
  obtain ⟨C₀, hC₀, hsub⟩ :=
    bundleGrassmannianMeasure_parabolicNorm_lt_le_of_parabolicNorm_lt_one hm2 hmn hc hα2
  let C : ℝ := max ((c / 2) ^ (-s)) (1 + C₀ / (α / s - 1))
  have hC_pos : 0 < C := by
    have hsub1 : 0 < α / s - 1 := sub_pos.mpr ((one_lt_div hs0).mpr hsα)
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun p hp1 ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have hker0 : parabolicKernel (2 * s / α) (0 : Euc (n + 1)) = ⊤ := by
      rw [parabolicKernel_def, parabolicNorm_zero, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg
        (neg_lt_zero.mpr (div_pos (mul_pos two_pos hs0) (hs0.trans hsα)))
    rw [hker0, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  have hp_pos : 0 < parabolicNorm p :=
    lt_of_le_of_ne (parabolicNorm_nonneg p) (fun h ↦ hp0 (parabolicNorm_eq_zero_iff.mp h.symm))
  have hker : ENNReal.ofReal (parabolicNorm p ^ 2) ^ (-s / α) =
      parabolicKernel (2 * s / α) p := by
    rw [parabolicKernel_def, ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hp_pos),
      ENNReal.ofReal_rpow_of_pos hp_pos, ← Real.rpow_natCast (parabolicNorm p) 2,
      ← Real.rpow_mul (parabolicNorm_nonneg p)]
    congr 2; push_cast; ring
  have hle := lintegral_bundleCollar_parabolicKernel_aux hm2 hmn hc hs0 hsα hC₀
    (sq_pos_of_pos hp_pos) p (fun δ hδ0 hδc ↦ hsub p δ hp1 hδ0 hδc)
  rwa [hker] at hle

/-- Collar negative-moment bound for `parabolicKernel (2 * s) (P.1 p)` against the Euclidean
kernel `edist p 0 ^ (-(2 * s / α))` when `‖p‖ < 1`, $0 < 2 s < \alpha < 2$. -/
theorem lintegral_bundleCollar_parabolicKernel_two_mul_le {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {c s α : ℝ} (hc : 0 < c) (hs0 : 0 < s) (hsα : 2 * s < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : EuclideanSpace ℝ (Fin (n + 1)), ‖p‖ < 1 →
      ∫⁻ P in bundleCollar n m c, parabolicKernel (2 * s) (P.1 p)
        ∂(bundleGrassmannianMeasure n m hm2 hmn) ≤
          ENNReal.ofReal C * (1 + edist p 0 ^ (-(2 * s / α))) := by
  obtain ⟨C₀, hC₀, hsub⟩ := bundleGrassmannianMeasure_parabolicNorm_lt_le hm2 hmn hc hα2
  let C : ℝ := max ((c / 2) ^ (-(2 * s))) (1 + C₀ / (α / (2 * s) - 1))
  have h2s0 : 0 < 2 * s := mul_pos two_pos hs0
  have hC_pos : 0 < C := by
    have hsub1 : 0 < α / (2 * s) - 1 := sub_pos.mpr ((one_lt_div h2s0).mpr hsα)
    exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun p hp1 ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    have hed0 : edist (0 : Euc (n + 1)) 0 ^ (-(2 * s / α)) = ⊤ := by
      rw [edist_self]
      exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (div_pos h2s0 (h2s0.trans hsα)))
    rw [hed0, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hed : ENNReal.ofReal ‖p‖ ^ (-(2 * s) / α) = edist p 0 ^ (-(2 * s / α)) := by
    rw [edist_dist, dist_zero_right, neg_div]
  have hle := lintegral_bundleCollar_parabolicKernel_aux hm2 hmn hc h2s0 hsα hC₀ hnp p
    (fun δ hδ0 hδc ↦ hsub p δ hp1 hδ0 hδc)
  rwa [hed] at hle

end LayerCakeCollar

/-! ### 2. Generic Projection Theorems for $2 \le m \le n$ and $1 \le m \le n$ -/

section GeneralSubspaceProjections

private lemma isSupportedFiniteMeasure_map_clm {d : ℕ}
    {A : Set (Euc d)} {μ : Measure (Euc d)} (hμ : IsSupportedFiniteMeasure A μ)
    (f : Euc d →L[ℝ] Euc d) : IsSupportedFiniteMeasure (f '' A) (μ.map f) := by
  obtain ⟨hK_comp, hKA, hA_pos, hμ_univ⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have hKc : μ (Measure.support μ)ᶜ = 0 := Measure.measure_compl_support
  have hK_pos : 0 < μ (Measure.support μ) := by
    have heq : μ (Measure.support μ) = μ Set.univ := by
      conv_rhs => rw [← measure_add_measure_compl hK_comp.isClosed.measurableSet]
      rw [hKc, add_zero]
    exact hA_pos.trans_le ((measure_mono (subset_univ A)).trans_eq heq.symm)
  let K' := f '' Measure.support μ
  have hK'_comp : IsCompact K' := hK_comp.image f.continuous
  have hK'c : (μ.map f) K'ᶜ = 0 := by
    rw [Measure.map_apply f.continuous.measurable hK'_comp.isClosed.measurableSet.compl]
    exact measure_mono_null
      (show f ⁻¹' K'ᶜ ⊆ (Measure.support μ)ᶜ from fun x hx hxm ↦ hx ⟨x, hxm, rfl⟩) hKc
  have hK'_pos : 0 < (μ.map f) K' := by
    rw [Measure.map_apply f.continuous.measurable hK'_comp.isClosed.measurableSet]
    exact hK_pos.trans_le (measure_mono (subset_preimage_image f _))
  have hsupp : Measure.support (μ.map f) ⊆ K' :=
    Measure.support_subset_of_isClosed hK'_comp.isClosed (mem_ae_iff.mpr hK'c)
  exact isSupportedFiniteMeasure_iff.mpr
    ⟨hK'_comp.of_isClosed_subset Measure.isClosed_support hsupp, hsupp.trans (image_mono hKA),
      hK'_pos.trans_le (measure_mono (image_mono hKA)),
      by have _ : IsFiniteMeasure μ := ⟨hμ_univ⟩; exact measure_lt_top (μ.map f) Set.univ⟩

private lemma ae_le_parabolicDim_of_collar_tonelli {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {B : Set (Euc (n + 1))} {μ : Measure (Euc (n + 1))} (hμ : IsSupportedFiniteMeasure B μ)
    {t : ℝ} (ht0 : 0 < t) {ψ : Euc (n + 1) → ℝ≥0∞} (hψ_meas : Measurable ψ)
    (hψ_fin : (∫⁻ p, ∫⁻ q, ψ (p - q) ∂μ ∂μ) < ⊤)
    (hcollar : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ p ∈ B, ∀ q ∈ B,
      ∫⁻ P in bundleCollar n m c, parabolicKernel t (P.1 (p - q))
          ∂(bundleGrassmannianMeasure n m hm2 hmn) ≤
        ENNReal.ofReal C * (1 + ψ (p - q))) :
    ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      ENNReal.ofReal t ≤ parabolicDim (V.1 '' B) := by
  obtain ⟨_, hsuppB, _, hμ_univ⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have _ : IsFiniteMeasure μ := ⟨hμ_univ⟩
  have hμ_B_ae : ∀ᵐ p ∂μ, p ∈ B := by
    rw [ae_iff]
    exact measure_mono_null
      (show Bᶜ ⊆ (Measure.support μ)ᶜ from fun p hp hp' ↦ hp (hsuppB hp'))
      Measure.measure_compl_support
  have hker_cont : Continuous (parabolicKernel (n := n) t) :=
    (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
      (continuous_parabolicNorm n))).congr fun _ ↦ (parabolicKernel_def _ _).symm
  have hker_sub : Measurable fun z : Euc (n + 1) × Euc (n + 1) ↦ parabolicKernel t (z.1 - z.2) :=
    hker_cont.measurable.comp (continuous_fst.sub continuous_snd).measurable
  have hq_meas : ∀ p : Euc (n + 1), Measurable fun q ↦ parabolicKernel t (p - q) := fun p ↦
    hker_cont.measurable.comp (measurable_const.sub measurable_id)
  let Φ (P : Grass (n + 1) m) (p q : Euc (n + 1)) : ℝ≥0∞ := parabolicKernel t (P.1 (p - q))
  have hΦ_cont : Continuous fun z : Grass (n + 1) m × (Euc (n + 1) × Euc (n + 1)) ↦
      Φ z.1 z.2.1 z.2.2 :=
    hker_cont.comp (isBoundedBilinearMap_apply.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_fst.sub continuous_snd).comp continuous_snd)))
  have hΦ_meas : Measurable fun z : (Grass (n + 1) m × Euc (n + 1)) × Euc (n + 1) ↦
      Φ z.1.1 z.1.2 z.2 :=
    (hΦ_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).measurable
  have hΦ_meas2 : Measurable fun z : Grass (n + 1) m × Euc (n + 1) ↦ ∫⁻ q, Φ z.1 z.2 q ∂μ :=
    hΦ_meas.lintegral_prod_right'
  have hE_lam_c : ∀ c : ℝ, 0 < c → ∀ᵐ P ∂(bundleGrassmannianMeasure n m hm2 hmn),
      P ∈ bundleCollar n m c → ENNReal.ofReal t ≤ parabolicDim (P.1 '' B) := by
    intro c hc
    obtain ⟨C, _, hC⟩ := hcollar c hc
    let lam_c := (bundleGrassmannianMeasure n m hm2 hmn).restrict (bundleCollar n m c)
    have hswap2 : ∀ p, ∫⁻ P, ∫⁻ q, Φ P p q ∂μ ∂lam_c = ∫⁻ q, ∫⁻ P, Φ P p q ∂lam_c ∂μ :=
      fun p ↦ lintegral_lintegral_swap (f := fun P q ↦ Φ P p q)
        (hΦ_meas.comp ((continuous_fst.prodMk continuous_const).prodMk
          continuous_snd).measurable).aemeasurable
    have hint_c : ∫⁻ P, ∫⁻ p, ∫⁻ q, Φ P p q ∂μ ∂μ ∂lam_c < ⊤ := by
      rw [lintegral_lintegral_swap hΦ_meas2.aemeasurable]
      simp_rw [hswap2]
      have hae_outer : ∀ᵐ p ∂μ, (∫⁻ q, ∫⁻ P, Φ P p q ∂lam_c ∂μ) ≤
          ENNReal.ofReal C * (μ univ + ∫⁻ q, ψ (p - q) ∂μ) := by
        filter_upwards [hμ_B_ae] with p hpB
        calc ∫⁻ q, ∫⁻ P, Φ P p q ∂lam_c ∂μ
            ≤ ∫⁻ q, ENNReal.ofReal C * (1 + ψ (p - q)) ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hμ_B_ae] with q hqB
              exact hC p hpB q hqB
          _ = ENNReal.ofReal C * ∫⁻ q, (1 + ψ (p - q)) ∂μ :=
              lintegral_const_mul _
                (measurable_const.add (hψ_meas.comp (measurable_const.sub measurable_id)))
          _ = ENNReal.ofReal C * (μ univ + ∫⁻ q, ψ (p - q) ∂μ) := by
              rw [lintegral_add_left measurable_const, lintegral_one]
      have hψ_prod : Measurable fun p : Euc (n + 1) ↦ ∫⁻ q, ψ (p - q) ∂μ :=
        (hψ_meas.comp (continuous_fst.sub continuous_snd).measurable).lintegral_prod_right'
      calc ∫⁻ p, ∫⁻ q, ∫⁻ P, Φ P p q ∂lam_c ∂μ ∂μ
          ≤ ∫⁻ p, ENNReal.ofReal C * (μ univ + ∫⁻ q, ψ (p - q) ∂μ) ∂μ :=
            lintegral_mono_ae hae_outer
        _ = ENNReal.ofReal C * (μ univ * μ univ + ∫⁻ p, ∫⁻ q, ψ (p - q) ∂μ ∂μ) := by
            rw [lintegral_const_mul _ (hψ_prod.const_add _),
              lintegral_add_left measurable_const, lintegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top hμ_univ hμ_univ, hψ_fin⟩)
    rw [← ae_restrict_iff' (measurableSet_bundleCollar hc.le)]
    filter_upwards [ae_lt_top hΦ_meas2.lintegral_prod_right' hint_c.ne] with P hP_fin
    have hE_map : parabolicEnergy t (μ.map P.1) < ⊤ := by
      rw [parabolicEnergy_def,
        lintegral_map hker_sub.lintegral_prod_right' P.1.continuous.measurable]
      have hcongr : ∀ p, (∫⁻ v, parabolicKernel t (P.1 p - v) ∂(μ.map P.1)) =
          ∫⁻ q, Φ P p q ∂μ := fun p ↦ by
        rw [lintegral_map (hq_meas _) P.1.continuous.measurable]
        exact lintegral_congr fun q ↦ by dsimp only [Φ]; rw [← P.1.map_sub]
      simpa only [hcongr] using hP_fin
    exact le_parabolicDim_of_parabolicEnergy_lt_top
      (isSupportedFiniteMeasure_map_clm hμ P.1) ht0.le hE_map
  have hae_i : ∀ᵐ P ∂(bundleGrassmannianMeasure n m hm2 hmn),
      ∀ i : ℕ, P ∈ bundleCollar n m (1 / ((i : ℝ) + 1)) →
        ENNReal.ofReal t ≤ parabolicDim (P.1 '' B) := by
    rw [ae_all_iff]; intro i; exact hE_lam_c _ (by positivity)
  have hae_cov : ∀ᵐ P ∂(bundleGrassmannianMeasure n m hm2 hmn),
      ∃ i : ℕ, P ∈ bundleCollar n m (1 / ((i : ℝ) + 1)) := by
    have h0 := bundleGrassmannianMeasure_compl_iUnion_bundleCollar_eq_zero hm2 hmn
    rw [← compl_eq_univ_sdiff] at h0
    have hmem : ∀ᵐ P ∂(bundleGrassmannianMeasure n m hm2 hmn),
        P ∈ ⋃ i : ℕ, bundleCollar n m (1 / ((i : ℝ) + 1)) := mem_ae_iff.mpr h0
    filter_upwards [hmem] with P hP
    exact mem_iUnion.mp hP
  refine (ae_bundleGrassmannianMeasure_iff hm2 hmn).mp ?_
  filter_upwards [hae_i, hae_cov] with P hP ⟨i, hi⟩
  exact hP i hi

private lemma exists_countable_ball_cover {d : ℕ} :
    ∃ (ι : Type) (_ : Countable ι) (q : ι → Euc d),
      (Set.univ : Set (Euc d)) = ⋃ i, Metric.ball (q i) (1 / 8) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Euc d)
  have : Countable D := hD_count.to_subtype
  refine ⟨D, this, Subtype.val, ?_⟩
  ext x; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
  obtain ⟨q, hqx, hqD⟩ := hD_dense.inter_open_nonempty (Metric.ball x (1 / 8)) isOpen_ball
    (Metric.nonempty_ball.mpr (by norm_num))
  exact ⟨⟨q, hqD⟩, by simpa [dist_comm] using hqx⟩

private lemma ball_sub_small {n : ℕ} {q₀ p q : Euc (n + 1)}
    (hp : p ∈ Metric.ball q₀ (1 / 8)) (hq : q ∈ Metric.ball q₀ (1 / 8)) :
    ‖p - q‖ < 1 ∧ parabolicNorm (p - q) < 1 := by
  have hdist : ‖p - q‖ < 1 / 4 := by
    rw [← dist_eq_norm]
    calc dist p q ≤ dist p q₀ + dist q₀ q := dist_triangle p q₀ q
      _ = dist p q₀ + dist q q₀ := by rw [dist_comm q₀ q]
      _ < 1 / 8 + 1 / 8 := add_lt_add (mem_ball.mp hp) (mem_ball.mp hq)
      _ = 1 / 4 := by norm_num
  have hnorm1 : ‖p - q‖ < 1 := hdist.trans (by norm_num)
  have hpar1 : parabolicNorm (p - q) < 1 := by
    have h1 := parabolicNorm_le_two_mul_sqrt_norm hnorm1.le
    have hsqrt : √‖p - q‖ < 1 / 2 := by
      have := Real.sqrt_lt_sqrt (norm_nonneg _) hdist
      rwa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    linarith
  exact ⟨hnorm1, hpar1⟩

/-- Generic parabolic projection lower bound for $2 \le m \le n$ and $\dim A \le 2$. -/
theorem projplanes_part1 {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : parabolicDim A ≤ 2) :
    ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      parabolicDim A ≤ parabolicDim (V.1 '' A) := by
  obtain ⟨ι, hι_count, q, hcov⟩ := exists_countable_ball_cover (d := n + 1)
  have : Countable ι := hι_count
  let B (i : ι) : Set (Euc (n + 1)) := A ∩ Metric.ball (q i) (1 / 8)
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ hA.inter isOpen_ball.measurableSet
  have hA_eq : A = ⋃ i, B i := by
    rw [← inter_iUnion, ← hcov, inter_univ]
  have hB_ae : ∀ i : ι, ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      parabolicDim (B i) ≤ parabolicDim (V.1 '' B i) := fun i ↦ by
    have hB_dim : parabolicDim (B i) ≤ 2 :=
      (parabolicDim_mono inter_subset_left).trans hdim
    have hae_rat : ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        ∀ s : ℚ, 0 < (s : ℝ) → ENNReal.ofReal (s : ℝ) < parabolicDim (B i) →
          ENNReal.ofReal (s : ℝ) ≤ parabolicDim (V.1 '' B i) := by
      rw [ae_all_iff]; intro s
      by_cases hs : 0 < (s : ℝ) ∧ ENNReal.ofReal (s : ℝ) < parabolicDim (B i)
      · have hB_top : parabolicDim (B i) ≠ ⊤ :=
          (lt_of_le_of_lt hB_dim (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
        let d : ℝ := (parabolicDim (B i)).toReal
        have hd_le : d ≤ 2 := by
          simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hB_dim
        have hsd : (s : ℝ) < d :=
          ENNReal.toReal_ofReal hs.1.le ▸ ENNReal.toReal_strict_mono hB_top hs.2
        let α : ℝ := (2 * (s : ℝ) / d + 2) / 2
        have hd_pos : 0 < d := hs.1.trans hsd
        have hsα : (s : ℝ) < α := by
          have h1 : (s : ℝ) ≤ 2 * (s : ℝ) / d := by
            rw [le_div_iff₀ hd_pos]; nlinarith [hs.1]
          have h2 : (s : ℝ) < 2 := hsd.trans_le hd_le
          dsimp only [α]; linarith
        have hα_pos : 0 < α := hs.1.trans hsα
        have hα2 : α < 2 := by
          have h1 : 2 * (s : ℝ) / d < 2 := (div_lt_iff₀ hd_pos).mpr (by linarith)
          dsimp only [α]; linarith
        have h2sa_lt_d : 2 * (s : ℝ) / α < d := by
          have h1 : 2 * (s : ℝ) / d < α := by
            have h2 : 2 * (s : ℝ) / d < 2 := (div_lt_iff₀ hd_pos).mpr (by linarith)
            dsimp only [α]; linarith
          rw [div_lt_iff₀ hα_pos]
          have h1' := (div_lt_iff₀ hd_pos).mp h1
          linarith
        let r : ℝ := (2 * (s : ℝ) / α + d) / 2
        have hr_pos : 0 < r :=
          div_pos (add_pos (div_pos (mul_pos two_pos hs.1) hα_pos) hd_pos) two_pos
        have h2sa_lt_r : 2 * (s : ℝ) / α < r := by dsimp only [r]; linarith
        have hr_lt_d : r < d := by dsimp only [r]; linarith
        have hr_lt : ENNReal.ofReal r < parabolicDim (B i) := by
          rw [← ENNReal.ofReal_toReal hB_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hr_lt_d
        obtain ⟨μ, hμ, hgrowth⟩ :=
          exists_isSupportedFiniteMeasure_parabolicGrowth_lt_top (hB_meas i) hr_pos hr_lt
        have h2sa_pos : 0 < 2 * (s : ℝ) / α := div_pos (mul_pos two_pos hs.1) hα_pos
        have hE_fin : parabolicEnergy (2 * (s : ℝ) / α) μ < ⊤ :=
          parabolicEnergy_lt_top_of_parabolicGrowth_lt_top hμ hgrowth h2sa_pos h2sa_lt_r
        have hker_cont : Continuous (parabolicKernel (n := n) (2 * (s : ℝ) / α)) :=
          (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp
            (continuous_parabolicNorm n))).congr fun _ ↦ (parabolicKernel_def _ _).symm
        have hae_dim := ae_le_parabolicDim_of_collar_tonelli hm2 hmn hμ hs.1 hker_cont.measurable
          (by simpa [parabolicEnergy_def] using hE_fin) fun c hc ↦ by
            obtain ⟨C, hC, hbd⟩ :=
              lintegral_bundleCollar_parabolicKernel_le hm2 hmn hc hs.1 hsα hα2
            exact ⟨C, hC, fun p hp q hq ↦ hbd (p - q) (ball_sub_small hp.2 hq.2).2⟩
        filter_upwards [hae_dim] with V hV _ _
        exact hV
      · exact Eventually.of_forall fun _ h1 h2 ↦ (hs ⟨h1, h2⟩).elim
    filter_upwards [hae_rat] with V hV
    by_contra hlt; push Not at hlt
    have hB_top : parabolicDim (B i) ≠ ⊤ := (lt_of_le_of_lt hB_dim (by norm_num)).ne
    have hVB_top : parabolicDim (V.1 '' B i) ≠ ⊤ :=
      (hlt.trans (lt_of_le_of_lt hB_dim (by norm_num))).ne
    obtain ⟨s, hs_lo, hs_hi⟩ := exists_rat_btwn (ENNReal.toReal_strict_mono hB_top hlt)
    have hs_pos : 0 < (s : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hs_lo
    have hcontra := ENNReal.toReal_mono hVB_top
      (hV s hs_pos ((ENNReal.ofReal_lt_iff_lt_toReal hs_pos.le hB_top).mpr hs_hi))
    rw [ENNReal.toReal_ofReal hs_pos.le] at hcontra; linarith
  have hae_all : ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      ∀ i : ι, parabolicDim (B i) ≤ parabolicDim (V.1 '' B i) :=
    ae_all_iff.mpr hB_ae
  filter_upwards [hae_all] with V hV
  conv_lhs => rw [hA_eq, parabolicDim_iUnion]
  exact iSup_le fun i ↦
    (hV i).trans (parabolicDim_mono (image_mono (hA_eq ▸ subset_iUnion B i)))

/-- Generic parabolic/Euclidean doubling projection theorem for $2 \le m \le n$ and
$\dim_E A \le 1$. -/
theorem projplanes_part2 {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : dimH A ≤ 1) :
    ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      parabolicDim (V.1 '' A) = 2 * dimH (V.1 '' A) ∧
        2 * dimH (V.1 '' A) = 2 * dimH A ∧
        parabolicDim A ≤ parabolicDim (V.1 '' A) := by
  obtain ⟨ι, hι_count, q, hcov⟩ := exists_countable_ball_cover (d := n + 1)
  have : Countable ι := hι_count
  let B (i : ι) : Set (Euc (n + 1)) := A ∩ Metric.ball (q i) (1 / 8)
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ hA.inter isOpen_ball.measurableSet
  have hA_eq : A = ⋃ i, B i := by
    rw [← inter_iUnion, ← hcov, inter_univ]
  have hB_ae : ∀ i : ι, ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      2 * dimH (B i) ≤ parabolicDim (V.1 '' B i) := fun i ↦ by
    have hB_dim : dimH (B i) ≤ 1 := (dimH_mono inter_subset_left).trans hdim
    have hae_rat : ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        ∀ s : ℚ, 0 < (s : ℝ) → ENNReal.ofReal (s : ℝ) < dimH (B i) →
          ENNReal.ofReal (2 * (s : ℝ)) ≤ parabolicDim (V.1 '' B i) := by
      rw [ae_all_iff]; intro s
      by_cases hs : 0 < (s : ℝ) ∧ ENNReal.ofReal (s : ℝ) < dimH (B i)
      · have hB_top : dimH (B i) ≠ ⊤ := (lt_of_le_of_lt hB_dim (by norm_num : (1 : ℝ≥0∞) < ⊤)).ne
        let dE : ℝ := (dimH (B i)).toReal
        have hdE_le : dE ≤ 1 := by
          simpa using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hB_dim
        have hsd : (s : ℝ) < dE :=
          ENNReal.toReal_ofReal hs.1.le ▸ ENNReal.toReal_strict_mono hB_top hs.2
        have hdE_pos : 0 < dE := hs.1.trans hsd
        let α : ℝ := (2 * (s : ℝ) / dE + 2) / 2
        have h2s_α : 2 * (s : ℝ) < α := by
          have h1 : 2 * (s : ℝ) ≤ 2 * (s : ℝ) / dE := by
            rw [le_div_iff₀ hdE_pos]; nlinarith [hs.1]
          have h2 : 2 * (s : ℝ) < 2 := by linarith
          dsimp only [α]; linarith
        have hα2 : α < 2 := by
          have h1 : 2 * (s : ℝ) / dE < 2 := (div_lt_iff₀ hdE_pos).mpr (by linarith)
          dsimp only [α]; linarith
        have h2sa_lt_dE : 2 * (s : ℝ) / α < dE := by
          have h1 : 2 * (s : ℝ) / dE < α := by
            have h2 : 2 * (s : ℝ) / dE < 2 := (div_lt_iff₀ hdE_pos).mpr (by linarith)
            dsimp only [α]; linarith
          have hα_pos : 0 < α := (mul_pos two_pos hs.1).trans h2s_α
          rw [div_lt_iff₀ hα_pos]
          have h1' := (div_lt_iff₀ hdE_pos).mp h1
          linarith
        have h2sa_pos : 0 < 2 * (s : ℝ) / α :=
          div_pos (mul_pos two_pos hs.1) ((mul_pos two_pos hs.1).trans h2s_α)
        have hlt_euc : ENNReal.ofReal (2 * (s : ℝ) / α) < dimH (B i) := by
          rw [← ENNReal.ofReal_toReal hB_top]
          exact (ENNReal.ofReal_lt_ofReal_iff hdE_pos).mpr h2sa_lt_dE
        obtain ⟨μ, hμ, hE_fin⟩ :=
          exists_isSupportedFiniteMeasure_euclideanEnergy_lt_top (hB_meas i) h2sa_pos hlt_euc
        have hψ_meas : Measurable fun x : Euc (n + 1) ↦ edist x 0 ^ (-(2 * (s : ℝ) / α)) :=
          (ENNReal.continuous_rpow_const.comp (continuous_edist.comp
            (continuous_id.prodMk continuous_const))).measurable
        have hψ_fin : (∫⁻ p, ∫⁻ q, edist (p - q) 0 ^ (-(2 * (s : ℝ) / α)) ∂μ ∂μ) < ⊤ := by
          have heq : ∀ p q : Euc (n + 1), edist (p - q) 0 = edist p q := fun p q ↦ by
            rw [edist_dist, edist_dist, dist_zero_right, dist_eq_norm]
          simpa only [heq, ← euclideanEnergy_def] using hE_fin
        have hae_dim := ae_le_parabolicDim_of_collar_tonelli hm2 hmn hμ (mul_pos two_pos hs.1)
          hψ_meas hψ_fin fun c hc ↦ by
            obtain ⟨C, hC, hbd⟩ :=
              lintegral_bundleCollar_parabolicKernel_two_mul_le hm2 hmn hc hs.1 h2s_α hα2
            exact ⟨C, hC, fun p hp q hq ↦ hbd (p - q) (ball_sub_small hp.2 hq.2).1⟩
        filter_upwards [hae_dim] with V hV _ _
        exact hV
      · exact Eventually.of_forall fun _ h1 h2 ↦ (hs ⟨h1, h2⟩).elim
    filter_upwards [hae_rat] with V hV
    by_contra hlt; push Not at hlt
    have hB_top : dimH (B i) ≠ ⊤ := (lt_of_le_of_lt hB_dim (by norm_num)).ne
    have h2B_top : 2 * dimH (B i) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB_top
    have hVB_top : parabolicDim (V.1 '' B i) ≠ ⊤ :=
      (hlt.trans (lt_top_iff_ne_top.mpr h2B_top)).ne
    have hhalf : (parabolicDim (V.1 '' B i) / 2).toReal < (dimH (B i)).toReal := by
      have hdiv : parabolicDim (V.1 '' B i) / 2 < dimH (B i) := by
        rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
        exact hlt
      exact ENNReal.toReal_strict_mono hB_top hdiv
    obtain ⟨s, hs_lo, hs_hi⟩ := exists_rat_btwn hhalf
    have hs_pos : 0 < (s : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hs_lo
    have hle := hV s hs_pos ((ENNReal.ofReal_lt_iff_lt_toReal hs_pos.le hB_top).mpr hs_hi)
    have h2s_eq : ENNReal.ofReal (s : ℝ) * 2 = ENNReal.ofReal (2 * (s : ℝ)) := by
      rw [mul_comm, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have h2_lt : parabolicDim (V.1 '' B i) < ENNReal.ofReal (2 * (s : ℝ)) := by
      have h1 : parabolicDim (V.1 '' B i) / 2 < ENNReal.ofReal (s : ℝ) :=
        (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.div_ne_top hVB_top two_ne_zero)).mpr hs_lo
      have h2 := (ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp h1
      exact h2.trans_eq h2s_eq
    exact (h2_lt.trans_le hle).false
  have hae_all : ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      ∀ i : ι, 2 * dimH (B i) ≤ parabolicDim (V.1 '' B i) :=
    ae_all_iff.mpr hB_ae
  have hae_marstrand :=
    marstrand_projection_dimH (n := n + 1) (m := m) (by omega) hA
      (hdim.trans (by exact_mod_cast (by omega : 1 ≤ m)))
  filter_upwards [hae_all, hae_marstrand] with V hV hmar
  have h2E_le : 2 * dimH A ≤ parabolicDim (V.1 '' A) := by
    rw [hA_eq, dimH_iUnion, ENNReal.mul_iSup]
    exact iSup_le fun i ↦
      (hV i).trans (parabolicDim_mono (image_mono (hA_eq ▸ subset_iUnion B i)))
  have h2E_eq : 2 * dimH (V.1 '' A) = 2 * dimH A := by rw [hmar]
  have hpar_eq : parabolicDim (V.1 '' A) = 2 * dimH (V.1 '' A) :=
    le_antisymm (parabolicDim_le_two_mul_dimH _) (h2E_eq ▸ h2E_le)
  exact ⟨hpar_eq, h2E_eq, (parabolicDim_le_two_mul_dimH A).trans (h2E_eq ▸ hpar_eq.symm.le)⟩

/-- Positive $m$-dimensional Lebesgue measure for projections onto generic $m$-planes ($m \le n$)
when $\dim A > m + 1$. -/
theorem projplanes_part3 {n m : ℕ} (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : (m + 1 : ℝ≥0∞) < parabolicDim A) :
    ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      0 < (volume : Measure (LinearMap.range V.1.toLinearMap))
        (V.1.toLinearMap.rangeRestrict '' A) := by
  have hE : (m : ℝ≥0∞) < dimH A := by
    by_contra hle; push Not at hle
    exact hdim.not_ge ((parabolicDim_le_dimH_add_one A).trans (add_le_add hle le_rfl))
  exact marstrand_projection_volume_pos (by omega : m ≤ n + 1) hA hE

/-- Combined projection theorem on $G(n + 1, m)$ for $2 \le m \le n$. -/
theorem projplanes {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) :
    (parabolicDim A ≤ 2 →
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        parabolicDim A ≤ parabolicDim (V.1 '' A)) ∧
    (dimH A ≤ 1 →
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        parabolicDim (V.1 '' A) = 2 * dimH (V.1 '' A) ∧
          2 * dimH (V.1 '' A) = 2 * dimH A ∧
          parabolicDim A ≤ parabolicDim (V.1 '' A)) ∧
    ((m + 1 : ℝ≥0∞) < parabolicDim A →
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        0 < (volume : Measure (LinearMap.range V.1.toLinearMap))
          (V.1.toLinearMap.rangeRestrict '' A)) :=
  ⟨fun h ↦ projplanes_part1 hm2 hmn hA h,
   fun h ↦ projplanes_part2 hm2 hmn hA h,
   fun h ↦ projplanes_part3 hmn hA h⟩

/-- General-subspace parabolic projection lower bound for all $1 \le m \le n$ when
$\dim A \le 2$. -/
theorem projplanesint_part1 {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : parabolicDim A ≤ 2) :
    ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      parabolicDim A ≤ parabolicDim (V.1 '' A) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact projlines_parabolicDim_ge hA hdim
  · exact projplanes_part1 hm2 hmn hA hdim

/-- General-subspace Euclidean/parabolic doubling theorem for all $1 \le m \le n$ when
$\dim_E A \le 1$. -/
theorem projplanesint_part2 {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : dimH A ≤ 1) :
    ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      parabolicDim (V.1 '' A) = 2 * dimH (V.1 '' A) ∧
        2 * dimH (V.1 '' A) = 2 * dimH A ∧
        parabolicDim A ≤ parabolicDim (V.1 '' A) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hae_nh := ae_not_isHorizontalSubspace (n := n) (m := 1) le_rfl (by omega)
    have hae_mar :=
      marstrand_projection_dimH (n := n + 1) (m := 1) (by omega) hA (by simpa using hdim)
    filter_upwards [hae_nh, hae_mar] with L hL hmar
    have himg : L.1 '' A ⊆ (LinearMap.range L.1.toLinearMap : Set _) := by
      rintro _ ⟨p, _, rfl⟩; exact LinearMap.mem_range_self _ p
    have hpar := parabolicDim_eq_two_mul_dimH_of_nonHorizontal_line L hL himg
    have h2E : 2 * dimH (L.1 '' A) = 2 * dimH A := by rw [hmar]
    exact ⟨hpar, h2E, (parabolicDim_le_two_mul_dimH A).trans (h2E ▸ hpar.symm.le)⟩
  · exact projplanes_part2 hm2 hmn hA hdim

/-- Positive $m$-dimensional Lebesgue measure for projections onto generic $m$-planes ($m \le n$)
when $\dim A > m + 1$. -/
theorem projplanesint_part3 {n m : ℕ} (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hdim : (m + 1 : ℝ≥0∞) < parabolicDim A) :
    ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
      0 < (volume : Measure (LinearMap.range V.1.toLinearMap))
        (V.1.toLinearMap.rangeRestrict '' A) :=
  projplanes_part3 hmn hA hdim

/-- Combined projection theorem on $G(n + 1, m)$ for all $1 \le m \le n$. -/
theorem projplanesint {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) :
    (parabolicDim A ≤ 2 →
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        parabolicDim A ≤ parabolicDim (V.1 '' A)) ∧
    (dimH A ≤ 1 →
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        parabolicDim (V.1 '' A) = 2 * dimH (V.1 '' A) ∧
          2 * dimH (V.1 '' A) = 2 * dimH A ∧
          parabolicDim A ≤ parabolicDim (V.1 '' A)) ∧
    ((m + 1 : ℝ≥0∞) < parabolicDim A →
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        0 < (volume : Measure (LinearMap.range V.1.toLinearMap))
          (V.1.toLinearMap.rangeRestrict '' A)) :=
  ⟨fun h ↦ projplanesint_part1 hm1 hmn hA h,
   fun h ↦ projplanesint_part2 hm1 hmn hA h,
   fun h ↦ projplanesint_part3 hmn hA h⟩

end GeneralSubspaceProjections

/-! ### 3. Sharpness of $\dim A > m + 1$ and Remark 5.4 Counterexample & Repairs -/

section SharpnessAndRemark54

private def spatialSubEmbed {k n : ℕ} (hkn : k ≤ n) : Euc k →ₗᵢ[ℝ] Euc n where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦ if h : i.1 < k then x.ofLp ⟨i.1, h⟩ else 0
  map_add' x y := by
    ext i; simp only [PiLp.add_apply]; split_ifs with h <;> simp
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs with h <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let g : Fin n → ℝ := fun i ↦ if h : i.1 < k then ‖x.ofLp ⟨i.1, h⟩‖ ^ 2 else 0
    have hsum_eq : (∑ i : Fin n, ‖(WithLp.toLp 2 fun i : Fin n ↦
        if h : i.1 < k then x.ofLp ⟨i.1, h⟩ else 0).ofLp i‖ ^ 2) = ∑ i : Fin n, g i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g]; split_ifs with h <;> simp
    change (∑ i : Fin n, ‖(WithLp.toLp 2 fun i : Fin n ↦
        if h : i.1 < k then x.ofLp ⟨i.1, h⟩ else 0).ofLp i‖ ^ 2) = ∑ i : Fin k, ‖x.ofLp i‖ ^ 2
    rw [hsum_eq]
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k) g).symm
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k), g i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [g, (Finset.mem_filter.mp hi).2]
    rw [hsplit, hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (j : Fin k) _ ↦ Fin.castLE hkn j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.castLE_injective hkn h)
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ ↦ by dsimp only [g]; simp [j.2]

private def spaceTimeSubEmbed {k n : ℕ} (hkn : k ≤ n) : Euc (k + 1) →ₗᵢ[ℝ] Euc (n + 1) where
  toFun q := mkSpaceTime (spatialSubEmbed hkn (spatialPart q)) (timePart q)
  map_add' q₁ q₂ := by simp [mkSpaceTime_add]
  map_smul' c q := by simp [mkSpaceTime_smul]
  norm_map' q := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖mkSpaceTime (spatialSubEmbed hkn (spatialPart q)) (timePart q)‖ ^ 2 = ‖q‖ ^ 2
    rw [norm_sq_eq_spatial_add_time, spatialPart_mkSpaceTime, timePart_mkSpaceTime,
      LinearIsometry.norm_map, norm_sq_eq_spatial_add_time]

/-- Sharpness of $\dim A > m + 1$ for all $1 \le m \le n$: there exists a Borel set $A \subset
\mathbb{P}^n$ with $\dim A = m + 1$ whose orthogonal projection onto every $m$-plane
$V \in G(n + 1, m)$ has zero $m$-dimensional Lebesgue measure. -/
theorem projplanesint_part3_sharp (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ A : Set (EuclideanSpace ℝ (Fin (n + 1))),
      MeasurableSet A ∧ parabolicDim A = m + 1 ∧
        ∀ V : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m,
          (volume : Measure (LinearMap.range V.1.toLinearMap))
            (V.1.toLinearMap.rangeRestrict '' A) = 0 := by
  let k : ℕ := m - 1
  obtain ⟨B, _, _, _, _, hA₀_meas, hA₀_dim, _, hA₀_all⟩ :=
    projhom2_sharp_product_null k k le_rfl
  let A₀ : Set (Euc (k + 1)) := {q | timePart q ∈ B}
  let P₀ : Grass k k := stdCoordProj k k le_rfl
  have hP₀_id : (verticalLiftProj P₀).1 = ContinuousLinearMap.id ℝ (Euc (k + 1)) := by
    ext q i
    have hP₀q : P₀.1 (spatialPart q) = spatialPart q := by
      ext j; dsimp only [P₀]; rw [stdCoordProj_apply_ofLp]
      split_ifs with hj
      · rfl
      · exact absurd j.2 hj
    simp [verticalLiftProj_apply, hP₀q]
  have hμH₀ : μH[(k + 1 : ℝ)] A₀ = 0 := by
    have h1 := (hA₀_all P₀).2.2.2.1
    rwa [hP₀_id, ContinuousLinearMap.coe_id', image_id] at h1
  let ι := spaceTimeSubEmbed (by omega : k ≤ n)
  let A : Set (Euc (n + 1)) := ι '' A₀
  have hA_meas : MeasurableSet A :=
    ι.isometry.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hA₀_meas
  have hA_dim : parabolicDim A = m + 1 := by
    let φ : ParabolicSpace k → ParabolicSpace n := fun q ↦ toParabolic n (ι q.toEuclid)
    have hφ_iso : Isometry φ := Isometry.of_dist_eq fun q₁ q₂ ↦ by
      simp only [φ, dist_parabolicSpace_def, toEuclid_toParabolic, ← map_sub]
      rw [parabolicNorm_def, parabolicNorm_def]
      change √(‖spatialPart
            (mkSpaceTime (spatialSubEmbed _ (spatialPart _)) (timePart _))‖ ^ 2 +
          |timePart (mkSpaceTime (spatialSubEmbed _ (spatialPart _)) (timePart _))|) = _
      rw [spatialPart_mkSpaceTime, timePart_mkSpaceTime, LinearIsometry.norm_map]
    have himg : toParabolic n '' A = φ '' (toParabolic k '' A₀) := by
      ext y; simp [A, φ, toParabolic_def]
    rw [parabolicDim_def, himg, hφ_iso.dimH_image, ← parabolicDim_def, hA₀_dim]
    norm_cast; omega
  have hμH_A : μH[(m : ℝ)] A = 0 := by
    have hm_eq : (m : ℝ) = k + 1 := by exact_mod_cast (by omega : m = k + 1)
    rw [hm_eq, ι.isometry.hausdorffMeasure_image (Or.inl (by positivity)), hμH₀]
  refine ⟨A, hA_meas, hA_dim, fun V ↦ ?_⟩
  have hV_lip : LipschitzWith 1 V.1 := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (V.1.le_opNorm (x - y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_projectionGrassmannian V.2))
  have hμH_V : μH[(m : ℝ)] (V.1 '' A) = 0 := by
    have hle := hV_lip.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ m) A
    rw [hμH_A, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  by_contra hne
  have hpos := (volume_range_proj_pos_iff_hausdorffMeasure_pos V A).mp (pos_iff_ne_zero.mpr hne)
  rw [hμH_V] at hpos
  exact hpos.false

/-- Counterexample for $2 \le m \le n$ to the overbroad subset remark claiming $\dim P_V(A) =
\dim A$ a.e. whenever $A \subset W$ for a non-horizontal $W \in G(n + 1, m)$: a horizontal unit
segment inside $W \cap H_n$ has $\dim A = 1$ while $\dim P_V(A) = 2$ for almost all
$V \in G(n + 1, m)$. -/
theorem remark54_subspace_counterexample (n m : ℕ) (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    ∃ (W_proj : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)
      (A : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ¬ IsHorizontalSubspace (LinearMap.range W_proj.1.toLinearMap) ∧
        IsCompact A ∧ MeasurableSet A ∧
        A ⊆ (LinearMap.range W_proj.1.toLinearMap : Set _) ∧
        parabolicDim A = 1 ∧
        ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
          parabolicDim (V.1 '' A) = 2 ∧ parabolicDim (V.1 '' A) ≠ parabolicDim A := by
  let W₀ : Grass n (m - 1) := stdCoordProj n (m - 1) (by omega)
  let W_lift := verticalLiftProj W₀
  have hm_eq : m - 1 + 1 = m := by omega
  let W_fn : Euc (n + 1) →L[ℝ] Euc (n + 1) := W_lift.1
  have hW_mem' : W_fn ∈ projectionGrassmannian (Euc (n + 1)) (m - 1 + 1) := W_lift.2
  have hW_mem : W_fn ∈ projectionGrassmannian (Euc (n + 1)) m := hm_eq ▸ hW_mem'
  let W_proj : Grass (n + 1) m := ⟨W_fn, hW_mem⟩
  have hW_nh : ¬ IsHorizontalSubspace (LinearMap.range W_proj.1.toLinearMap) := fun hH ↦ by
    have hvt : verticalUnit n ∈ LinearMap.range W_proj.1.toLinearMap :=
      isVerticalSubspace_iff.mp (isVerticalSubspace_range_verticalLiftProj W₀)
    have ht0 := isHorizontalSubspace_iff.mp hH _ hvt
    simp at ht0
  let e₀ : Euc (n + 1) := spatialIncl (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [spatialIncl.norm_map, PiLp.norm_single, norm_one]
  have he₀_fix : W_proj.1 e₀ = e₀ := by
    have hW₀e : W₀.1 (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) =
        EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
      ext j
      rw [stdCoordProj_apply_ofLp]
      split_ifs with hj
      · simp [PiLp.single_apply, Fin.ext_iff]
      · simp [PiLp.single_apply, Fin.ext_iff]; omega
    have he₀_eq : e₀ = mkSpaceTime (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) 0 := by
      simp [e₀, mkSpaceTime_def]
    change W_lift.1 e₀ = e₀
    rw [he₀_eq, verticalLiftProj_apply, spatialPart_mkSpaceTime, timePart_mkSpaceTime, hW₀e]
  let f : ℝ → Euc (n + 1) := fun t ↦ t • e₀
  have hf_cont : Continuous f := continuous_id.smul continuous_const
  have hf_iso : Isometry f := Isometry.of_dist_eq fun t₁ t₂ ↦ by
    rw [dist_eq_norm, Real.dist_eq]
    change ‖t₁ • e₀ - t₂ • e₀‖ = _
    rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
  let A : Set (Euc (n + 1)) := f '' Set.Icc 0 1
  have hA_comp : IsCompact A := isCompact_Icc.image hf_cont
  have hA_meas : MeasurableSet A := hA_comp.isClosed.measurableSet
  have hA_sub : A ⊆ (LinearMap.range W_proj.1.toLinearMap : Set _) := by
    rintro _ ⟨t, _, rfl⟩
    refine ⟨t • e₀, ?_⟩
    change W_proj.1 (t • e₀) = t • e₀
    rw [map_smul, he₀_fix]
  have hA_horiz : A ⊆ (horizontalPlane n : Set _) := by
    rintro _ ⟨t, _, rfl⟩
    rw [SetLike.mem_coe, mem_horizontalPlane_iff]
    change timePart (t • e₀) = 0
    simp [e₀]
  have hIcc_dim : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan (convex_Icc 0 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩]
    have hv : vectorSpan ℝ (Set.Icc (0 : ℝ) 1) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      rw [vectorSpan_eq_span_vsub_set_right ℝ (left_mem_Icc.mpr zero_le_one)]
      have h1 : (1 : ℝ) ∈ (fun y : ℝ ↦ y -ᵥ 0) '' Set.Icc 0 1 :=
        ⟨1, right_mem_Icc.mpr zero_le_one, by simp [vsub_eq_sub]⟩
      simpa using Submodule.smul_mem _ x (Submodule.subset_span h1)
    rw [hv, finrank_top, Module.finrank_self, Nat.cast_one]
  have hdimH_A : dimH A = 1 := by
    dsimp only [A]; rw [hf_iso.dimH_image, hIcc_dim]
  have hpar_A : parabolicDim A = 1 := by
    rw [parabolicDim_eq_dimH_of_isHorizontalSubspace ((isHorizontalSubspace_def _).mpr le_rfl)
      hA_horiz, hdimH_A]
  refine ⟨W_proj, A, hW_nh, hA_comp, hA_meas, hA_sub, hpar_A, ?_⟩
  filter_upwards [projplanes_part2 hm2 hmn hA_meas (by rw [hdimH_A])] with V ⟨hparV, h2EV, _⟩
  have hV2 : parabolicDim (V.1 '' A) = 2 := by
    rw [hparV, h2EV, hdimH_A, mul_one]
  refine ⟨hV2, ?_⟩
  rw [hV2, hpar_A]; norm_num

/-- Valid sharpness repair for full non-horizontal $m$-planes ($1 \le m \le n$): when $A = W$ for
a non-horizontal $W \in G(n + 1, m)$, $\dim A = m + 1$ and $\dim P_V(A) = \dim A$ for almost all
$V \in G(n + 1, m)$. -/
theorem remark54_valid_full_subspace {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (W_proj : projectionGrassmannian (EuclideanSpace ℝ (Fin (n + 1))) m)
    (hW : ¬ IsHorizontalSubspace (LinearMap.range W_proj.1.toLinearMap)) :
    let A : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      (LinearMap.range W_proj.1.toLinearMap : Set _)
    parabolicDim A = m + 1 ∧
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        parabolicDim (V.1 '' A) = parabolicDim A := by
  let A : Set (Euc (n + 1)) := (LinearMap.range W_proj.1.toLinearMap : Set _)
  have hdimA : parabolicDim A = m + 1 := parabolicDim_range_of_not_isHorizontalSubspace W_proj hW
  have hA_meas : MeasurableSet A :=
    (LinearMap.range W_proj.1.toLinearMap).isClosed_of_finiteDimensional.measurableSet
  have hdimH_A : dimH A = m := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan
      (LinearMap.range W_proj.1.toLinearMap).convex ⟨0, Submodule.zero_mem _⟩]
    have hvspan : vectorSpan ℝ A = LinearMap.range W_proj.1.toLinearMap := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Submodule.zero_mem _)]
      simp [vsub_eq_sub]
    rw [hvspan, finrank_range_of_mem_projectionGrassmannian W_proj.2]
  have hae_mar := marstrand_projection_dimH (n := n + 1) (m := m) (by omega) hA_meas hdimH_A.le
  have hae_nh := ae_not_isHorizontalSubspace (n := n) (m := m) hm1 (by omega)
  refine ⟨hdimA, ?_⟩
  filter_upwards [hae_mar, hae_nh] with V hV_dimE hV_nh
  have himg : V.1 '' A ⊆ (LinearMap.range V.1.toLinearMap : Set _) := by
    rintro _ ⟨p, _, rfl⟩; exact LinearMap.mem_range_self _ p
  have hlo := (two_mul_dimH_sub_le_parabolicDim_of_mem_projectionGrassmannian V hV_nh himg).2.2
  rw [hV_dimE, hdimH_A] at hlo
  have hsub_eq : (2 : ℝ≥0∞) * (m : ℝ≥0∞) - ((m - 1 : ℕ) : ℝ≥0∞) = (m : ℝ≥0∞) + 1 := by
    norm_cast
    omega
  rw [hsub_eq] at hlo
  have hhi : parabolicDim (V.1 '' A) ≤ (m : ℝ≥0∞) + 1 :=
    (parabolicDim_mono himg).trans_eq (parabolicDim_range_of_not_isHorizontalSubspace V hV_nh)
  exact le_antisymm (hhi.trans_eq hdimA.symm) (hdimA ▸ hlo)

/-- Valid sharpness repair for Borel subsets of the vertical $t$-axis ($1 \le m \le n$): any
Borel $A \subseteq T$ satisfies $\dim A \le 2$, $\dim_E A \le 1$, $\dim A = 2 \dim_E A$, and
$\dim P_V(A) = \dim A$ for almost all $V \in G(n + 1, m)$. -/
theorem remark54_sharpness_vertical_line {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A)
    (hsub : A ⊆ (verticalAxis n : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    parabolicDim A ≤ 2 ∧ dimH A ≤ 1 ∧ parabolicDim A = 2 * dimH A ∧
      ∀ᵐ V ∂(grassmannianMeasure (n + 1) m (by omega)),
        parabolicDim (V.1 '' A) = parabolicDim A := by
  have hrank : Module.finrank ℝ (verticalAxis n) = 1 := by
    rw [verticalAxis_def, finrank_span_singleton (fun h0 ↦ by simpa using congrArg norm h0)]
  have hnh : ¬ IsHorizontalSubspace (verticalAxis n) := fun hH ↦ by
    have ht0 := isHorizontalSubspace_iff.mp hH (verticalUnit n)
      (isVerticalSubspace_iff.mp ((isVerticalSubspace_def _).mpr le_rfl))
    simp at ht0
  have hpar_eq : parabolicDim A = 2 * dimH A :=
    parabolicDim_eq_two_mul_dimH_of_finrank_eq_one hnh hrank hsub
  have hdimE_vert : dimH (verticalAxis n : Set (Euc (n + 1))) = 1 := by
    rw [Real.Convex.dimH_eq_finrank_vectorSpan (verticalAxis n).convex ⟨0, Submodule.zero_mem _⟩]
    have hvspan : vectorSpan ℝ (verticalAxis n : Set (Euc (n + 1))) = verticalAxis n := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Submodule.zero_mem _)]
      simp [vsub_eq_sub]
    rw [hvspan, hrank, Nat.cast_one]
  have hdimE_le : dimH A ≤ 1 := (dimH_mono hsub).trans_eq hdimE_vert
  have hdim_le : parabolicDim A ≤ 2 := by
    calc parabolicDim A = 2 * dimH A := hpar_eq
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := mul_one 2
  refine ⟨hdim_le, hdimE_le, hpar_eq, ?_⟩
  filter_upwards [projplanesint_part2 hm1 hmn hA hdimE_le] with V ⟨hparV, h2EV, _⟩
  rw [hparV, h2EV, hpar_eq]

end SharpnessAndRemark54

end Papers.arxiv_2606_27191

