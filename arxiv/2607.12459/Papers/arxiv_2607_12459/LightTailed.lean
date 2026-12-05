module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2607_12459.EntropyBounds

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Light-Tailed Scaling Theorem (`thm1`)

Formalization of `thm1` (averaged homogeneous Erdős–Rényi attractor) from `arXiv:2607.12459v1`
(`RIHRG-final-14072026.tex`, Sections 1.4 and 3.2), under standard Lean axioms. Using
`entrbd1Kernel_le_mul_min_abs` handles the diagonal self-interaction under convergence in
probability without assuming `E[g^{≠}(X₁, X₁)] < ∞`.

## Main declarations

* `Papers.arxiv_2607_12459.oneSample_L1_LLN`, `Papers.arxiv_2607_12459.twoSample_L1_LLN`,
  `Papers.arxiv_2607_12459.uStat_L1_LLN`: `L¹` laws of large numbers on `Measure.pi`.
* `Papers.arxiv_2607_12459.dilutedEdgeIntensity`,
  `Papers.arxiv_2607_12459.dilutedLoopIntensity`: level-`ℓ` diluted microscopic intensities.
* `Papers.arxiv_2607_12459.thm1_pi`, `Papers.arxiv_2607_12459.thm1`: uniform-in-`L`
  integrability, boundedness, and convergence to `0` of `E[Δ]` in `ℝ` and `ℝ≥0∞`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

/-! ### `L¹` laws of large numbers on finite product measures -/

section ProductLLN

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν₁ : Measure α} {ν₂ : Measure β} {φ : α → β} (hmp : MeasurePreserving φ ν₁ ν₂)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν₂) : ∫ x, g (φ x) ∂ν₁ = ∫ y, g y ∂ν₂ := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hg)]

private lemma integral_mul_eq_zero_of_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν₁ : Measure α} {ν₂ : Measure β} [SFinite ν₂] {φ : α → β × β}
    (hmp : MeasurePreserving φ ν₁ (ν₂.prod ν₂)) {c : β → ℝ} (hc : Measurable c)
    (hmean : ∫ y, c y ∂ν₂ = 0) : ∫ x, c (φ x).1 * c (φ x).2 ∂ν₁ = 0 :=
  (integral_comp_mp hmp (g := fun z : β × β ↦ c z.1 * c z.2)
    ((hc.comp measurable_fst).mul (hc.comp measurable_snd)).aestronglyMeasurable).trans
    (by rw [integral_prod_mul c c, hmean, mul_zero])

private lemma l1_lln_sum_core {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (π : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (π k)] {ι : ℕ → Type*}
    (I : ∀ k, Finset (ι k)) (scale : ℕ → ℝ) (e : ∀ k, ι k → α k → β)
    (hmp : ∀ k, ∀ s ∈ I k, MeasurePreserving (e k s) (π k) ν)
    (hcard_le : ∀ k ≥ 1, ((I k).card : ℝ) ≤ scale k) (hscale_pos : ∀ k ≥ 1, 0 < scale k)
    (hbias : ∀ m : ℝ, Tendsto (fun k ↦ |((I k).card : ℝ) / scale k - 1| * |m|) atTop (𝓝 0))
    (col : ∀ k, ι k → ι k → Prop) [∀ k, DecidableRel (col k)] (K : ℝ) (hcol_card : ∀ k ≥ 1,
      (((I k ×ˢ I k).filter (fun p ↦ col k p.1 p.2)).card : ℝ) ≤ K * (scale k ^ 2 / (k : ℝ)))
    (hoff_zero : ∀ k ≥ 1, ∀ c : β → ℝ, Measurable c → (∃ B : ℝ, ∀ y, |c y| ≤ B) →
      ∫ y, c y ∂ν = 0 → ∀ s₁ ∈ I k, ∀ s₂ ∈ I k, ¬ col k s₁ s₂ →
      ∫ x, c (e k s₁ x) * c (e k s₂ x) ∂(π k) = 0) {g₀ : β → ℝ} (hg₀ : Integrable g₀ ν) :
    Tendsto (fun k ↦ ∫ x, |(scale k)⁻¹ * (∑ s ∈ I k, g₀ (e k s x)) - ∫ y, g₀ y ∂ν| ∂(π k))
      atTop (𝓝 0) := by
  classical
  let g := hg₀.aestronglyMeasurable.mk g₀; have hg_ae := hg₀.aestronglyMeasurable.ae_eq_mk
  have hg_meas := hg₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_int := hg₀.congr hg_ae
  suffices Tendsto (fun k ↦ ∫ x, |(scale k)⁻¹ * (∑ s ∈ I k, g (e k s x)) - ∫ y, g y ∂ν| ∂π k)
      atTop (𝓝 0) from this.congr fun k ↦ by
    rw [integral_congr_ae hg_ae]; refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun s : {s : ι k // s ∈ I k} ↦
      (hmp k s.1 s.2).quasiMeasurePreserving.ae hg_ae.symm] with x hx
    congr 3; exact Finset.sum_congr rfl fun s hs ↦ hx ⟨s, hs⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have htrunc : Tendsto (fun M ↦ ∫ x, |g x - truncation g M x| ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (f := fun _ : β ↦ (0 : ℝ)) (fun x ↦ 2 * |g x|) (Filter.Eventually.of_forall fun _ ↦
        (hg_int.aestronglyMeasurable.sub hg_int.aestronglyMeasurable.truncation).norm)
      (Filter.Eventually.of_forall fun M ↦ Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using (abs_sub _ _).trans
          (by linarith [abs_truncation_le_abs_self g M x])) (hg_int.abs.const_mul 2)
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        filter_upwards [Ioi_mem_atTop |g x|] with M hM
        exact (by simp [truncation_eq_self hM] : 0 = |g x - truncation g M x|)))
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htrunc (ε / 3) (by positivity)
  let M := max M₀ 0; let h := truncation g M; let m := ∫ y, h y ∂ν; let c := fun y ↦ h y - m
  let R (k : ℕ) (f : β → ℝ) (x : α k) : ℝ := (scale k)⁻¹ * ∑ s ∈ I k, f (e k s x)
  have hM_nn : 0 ≤ 2 * M := mul_nonneg zero_le_two (le_max_right M₀ 0)
  have hh_int : Integrable h ν := hg_meas.aestronglyMeasurable.integrable_truncation
  have hh_bd (y) : |h y| ≤ M :=
    (abs_truncation_le_bound g M y).trans_eq (abs_of_nonneg (le_max_right M₀ 0))
  have hm_bd : |m| ≤ M := by
    simpa [Real.norm_eq_abs, measureReal_def, measure_univ] using
      norm_integral_le_of_norm_le_const (μ := ν) (f := h) (C := M)
        (Filter.Eventually.of_forall fun y ↦ by simpa using hh_bd y)
  have hc_bd (y) : |c y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hh_bd y, hm_bd])
  have hc_meas : Measurable c :=
    ((measurable_id.indicator measurableSet_Ioc).comp hg_meas).sub measurable_const
  have hc_mean : ∫ y, c y ∂ν = 0 := (integral_sub hh_int (integrable_const m)).trans (by simp [m])
  have hS_bd (k) (hk : 1 ≤ k) (x) : |R k c x| ≤ 2 * M := by
    have hs := hscale_pos k hk; dsimp only [R]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ hc_bd _).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
      (by positivity)).trans ?_
    rw [← mul_assoc]; exact mul_le_of_le_one_left hM_nn ((inv_mul_le_one₀ hs).mpr (hcard_le k hk))
  have hS_meas (k) : Measurable (R k c) :=
    measurable_const.mul (Finset.measurable_sum _ fun s hs ↦ hc_meas.comp (hmp k s hs).measurable)
  have hS_int (k) (hk : 1 ≤ k) : Integrable (fun x ↦ |R k c x|) (π k) := Integrable.of_bound
    (continuous_abs.measurable.comp (hS_meas k)).aestronglyMeasurable (2 * M)
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hS_bd k hk x)
  have hvar : Tendsto (fun k : ℕ ↦ ∫ x, |R k c x| ∂(π k)) atTop (𝓝 0) := by
    have hcc_bd (y₁ y₂) : |c y₁ * c y₂| ≤ (2 * M) ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hc_bd _) (hc_bd _) (abs_nonneg _) hM_nn
    have hsq : Tendsto (fun k : ℕ ↦ (∫ x, |R k c x| ∂(π k)) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (eventually_atTop.mpr
        ⟨1, fun k hk ↦ ?_⟩) (by simpa [div_zero] using (tendsto_const_nhds
          (x := K * (2 * M) ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
      refine le_trans (by simpa [sq_abs, measureReal_def, measure_univ] using
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (μ := π k) (MemLp.of_bound
          (hS_meas k).aestronglyMeasurable (2 * M) (Filter.Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs] using hS_bd k hk x)).abs (memLp_const (1 : ℝ))) ?_
      have hti : ∀ p ∈ I k ×ˢ I k, Integrable (fun x ↦ c (e k p.1 x) * c (e k p.2 x)) (π k) :=
        fun p hp ↦ Integrable.of_bound ((hc_meas.comp (hmp k p.1
          (Finset.mem_product.mp hp).1).measurable).mul (hc_meas.comp (hmp k p.2
          (Finset.mem_product.mp hp).2).measurable)).aestronglyMeasurable ((2 * M) ^ 2)
          (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hcc_bd _ _)
      simp_rw [show ∀ x, R k c x ^ 2 = (scale k ^ 2)⁻¹ * ∑ p ∈ I k ×ˢ I k,
        c (e k p.1 x) * c (e k p.2 x) from fun x ↦ by
          simp only [R, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [integral_const_mul, integral_finsetSum _ hti]
      have hsum_bd : ∑ p ∈ I k ×ˢ I k, ∫ x, c (e k p.1 x) * c (e k p.2 x) ∂(π k) ≤
          K * (scale k ^ 2 / (k : ℝ)) * (2 * M) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (I k ×ˢ I k) (fun p ↦ col k p.1 p.2),
          Finset.sum_eq_zero (s := (I k ×ˢ I k).filter (fun p ↦ ¬ col k p.1 p.2)) (fun p hp ↦ by
            let ⟨hp', hnc⟩ := Finset.mem_filter.mp hp; let ⟨h1, h2⟩ := Finset.mem_product.mp hp'
            exact hoff_zero k hk c hc_meas ⟨2 * M, hc_bd⟩ hc_mean p.1 h1 p.2 h2 hnc), add_zero]
        exact (Finset.sum_le_sum fun p _ ↦ (le_abs_self _).trans (by
          simpa [Real.norm_eq_abs, measureReal_def, measure_univ] using
            norm_integral_le_of_norm_le_const (μ := π k) (C := (2 * M) ^ 2)
              (f := fun x ↦ c (e k p.1 x) * c (e k p.2 x))
              (Filter.Eventually.of_forall fun _ ↦ by simpa using hcc_bd _ _))).trans
          (by simpa [nsmul_eq_mul] using
            mul_le_mul_of_nonneg_right (hcol_card k hk) (sq_nonneg _))
      exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq
        (by field_simp [(hscale_pos k hk).ne'])
    simpa [Function.comp_def, Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hm_tend : Tendsto (fun k ↦ ∫ x, |R k h x - m| ∂(π k)) atTop (𝓝 0) := squeeze_zero'
    (g := fun k ↦ (∫ x, |R k c x| ∂(π k)) + |((I k).card : ℝ) / scale k - 1| * |m|)
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ (integral_mono_of_nonneg (Filter.Eventually.of_forall
      fun _ ↦ abs_nonneg _) ((hS_int k hk).add (integrable_const _)) (Filter.Eventually.of_forall
      fun x ↦ by
        dsimp only; rw [show R k h x - m = R k c x + (((I k).card : ℝ) / scale k - 1) * m by
          simp only [R, c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          field_simp [(hscale_pos k hk).ne']; ring]
        exact (abs_add_le _ _).trans_eq (congrArg (_ + ·) (abs_mul _ _)))).trans_eq (by
      dsimp only [Pi.add_apply]; rw [integral_add (hS_int k hk) (integrable_const _)]; simp)⟩)
    (by simpa using hvar.add (hbias m))
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hm_tend (ε / 3) (by positivity)
  refine ⟨max 1 K₀, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 K₀) hk; have hs_pos := hscale_pos k hk1
  have hda : ∀ s ∈ I k, Integrable (fun x ↦ |(g - h) (e k s x)|) (π k) :=
    fun s hs ↦ (hmp k s hs).integrable_comp_of_integrable (hg_int.sub hh_int).abs
  have h1_int : Integrable (fun x ↦ |R k (g - h) x|) (π k) := ((integrable_finsetSum (I k)
    fun s hs ↦ (hmp k s hs).integrable_comp_of_integrable (hg_int.sub hh_int)).const_mul _).abs
  have h2_int : Integrable (fun x ↦ |R k h x - m|) (π k) := (((integrable_finsetSum (I k)
    fun s hs ↦ (hmp k s hs).integrable_comp_of_integrable hh_int).const_mul _).sub
    (integrable_const m)).abs
  have hint12 : Integrable (fun x ↦ |R k (g - h) x| + |R k h x - m|) (π k) := h1_int.add h2_int
  have h1_le : ∫ x, |R k (g - h) x| ∂(π k) ≤ ∫ y, |g y - h y| ∂ν := (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ((integrable_finsetSum (I k)
      hda).const_mul _) (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [R]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))).trans (by
    rw [integral_const_mul, integral_finsetSum _ hda, Finset.sum_congr rfl fun s hs ↦
        integral_comp_mp (hmp k s hs) (hg_int.sub hh_int).abs.aestronglyMeasurable,
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ abs_nonneg _)
      ((inv_mul_le_one₀ hs_pos).mpr (hcard_le k hk1)))
  have hint_le : ∫ x, |R k g x - ∫ y, g y ∂ν| ∂(π k) ≤ ∫ x, |R k (g - h) x| ∂(π k) +
      ∫ x, |R k h x - m| ∂(π k) + |m - ∫ y, g y ∂ν| := (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hint12.add (integrable_const _))
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [show R k g x - ∫ y, g y ∂ν = R k (g - h) x + (R k h x - m) +
        (m - ∫ y, g y ∂ν) by simp only [R, Pi.sub_apply, Finset.sum_sub_distrib]; ring]
      exact abs_add_three _ _ _)).trans_eq (by
    dsimp only [Pi.add_apply]
    rw [integral_add hint12 (integrable_const _), integral_add h1_int h2_int]; simp)
  have hM_err : ∫ y, |g y - h y| ∂ν < ε / 3 := by
    simpa [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hM₀ M (le_max_left M₀ 0)
  have hmean_err : |m - ∫ y, g y ∂ν| < ε / 3 :=
    (by rw [← integral_sub hh_int hg_int]; exact abs_integral_le_integral_abs :
      |m - ∫ y, g y ∂ν| ≤ ∫ y, |h y - g y| ∂ν).trans_lt (by simpa [abs_sub_comm] using hM_err)
  have h2_lt := hK₀ k (le_trans (le_max_right 1 K₀) hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h2_lt ⊢
  linarith

private lemma card_col4_le (k : ℕ) : (Finset.univ.filter fun q : (Fin k × Fin k) × Fin k × Fin k ↦
    q.1.1 = q.2.1 ∨ q.1.1 = q.2.2 ∨ q.1.2 = q.2.1 ∨ q.1.2 = q.2.2).card ≤ 4 * k ^ 3 := by
  let f : Fin 4 × Fin k × Fin k × Fin k → (Fin k × Fin k) × Fin k × Fin k
    | (0, a, b, c) => ((a, b), (a, c)) | (1, a, b, c) => ((a, b), (c, a))
    | (2, a, b, c) => ((a, b), (b, c)) | (3, a, b, c) => ((a, b), (c, b))
  refine (Finset.card_le_card (t := Finset.univ.image f) fun q hq ↦ ?_).trans
    (Finset.card_image_le.trans_eq (by simp [pow_succ, mul_assoc]))
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  let mem (t) : f t ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  rcases hq with rfl | rfl | rfl | rfl
  exacts [mem (0, a, b, d), mem (1, a, b, c), mem (2, a, b, d), mem (3, a, b, c)]

/-- **2-sample `L¹` law of large numbers**: for `gNeq` integrable under `μ.prod μ`, the
bipartite sample average `(k ^ 2)⁻¹ ∑ i j, gNeq (p.1 i) (p.2 j)` converges in `L¹` to
`∫ q, gNeq q.1 q.2 ∂(μ.prod μ)`. -/
theorem twoSample_L1_LLN (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {gNeq : ℝ → ℝ → ℝ} (hgNeq : Integrable (Function.uncurry gNeq) (μ.prod μ)) :
    Tendsto (fun k : ℕ ↦ ∫ p : (Fin k → ℝ) × (Fin k → ℝ),
          |((k : ℝ) ^ 2)⁻¹ * (∑ i : Fin k, ∑ j : Fin k, gNeq (p.1 i) (p.2 j)) -
            ∫ q : ℝ × ℝ, gNeq q.1 q.2 ∂(μ.prod μ)|
          ∂((Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ)))
      atTop (𝓝 0) := by
  refine (l1_lln_sum_core (μ.prod μ)
    (fun k ↦ (Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ μ))
    (fun _ ↦ Finset.univ) (fun k ↦ (k : ℝ) ^ 2) (fun k (s : Fin k × Fin k) p ↦ (p.1 s.1, p.2 s.2))
    (fun k s _ ↦ (measurePreserving_eval _ s.1).prod (measurePreserving_eval _ s.2))
    (fun _ _ ↦ by simp [sq]) (fun k hk ↦ sq_pos_of_pos (Nat.cast_pos.mpr hk))
    (fun _ ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ by
      simp [sq, Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]⟩))
    (fun _ q₁ q₂ ↦ q₁.1 = q₂.1 ∨ q₁.2 = q₂.2) 4 (fun k hk ↦ (Nat.cast_le.mpr
      ((Finset.card_le_card fun _ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; tauto).trans
        (card_col4_le k))).trans_eq
      (by push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]))
    (fun k _ c hc ⟨B, hB⟩ hmean s₁ _ s₂ _ hcol ↦ ?_) hgNeq).congr fun _ ↦ by
      simp only [Fintype.sum_prod_type]; rfl
  push Not at hcol; let πk := Measure.pi fun _ : Fin k ↦ μ
  have ev (s : Fin k × Fin k) :
      Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ (p.1 s.1, p.2 s.2)) :=
    ((measurable_pi_apply s.1).comp measurable_fst).prodMk
      ((measurable_pi_apply s.2).comp measurable_snd)
  have hti : Integrable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦
      c (p.1 s₁.1, p.2 s₁.2) * c (p.1 s₂.1, p.2 s₂.2)) (πk.prod πk) := Integrable.of_bound
    ((hc.comp (ev s₁)).mul (hc.comp (ev s₂))).aestronglyMeasurable (B ^ 2)
    (Filter.Eventually.of_forall fun p ↦ by
      simpa [Real.norm_eq_abs, abs_mul, sq] using
        mul_le_mul (hB _) (hB _) (abs_nonneg _) (le_trans (abs_nonneg _) (hB (0, 0))))
  rw [integral_prod _ hti]; simp_rw [show ∀ x : Fin k → ℝ,
      (∫ y : Fin k → ℝ, c (x s₁.1, y s₁.2) * c (x s₂.1, y s₂.2) ∂πk) =
      (∫ y₁, c (x s₁.1, y₁) ∂μ) * (∫ y₂, c (x s₂.1, y₂) ∂μ) from fun x ↦ by
    change ∫ y, (fun z : ℝ × ℝ ↦ c (x s₁.1, z.1) * c (x s₂.1, z.2)) (y s₁.2, y s₂.2) ∂πk = _
    rw [integral_comp_mp (TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ) hcol.2 :
        MeasurePreserving _ πk _) (g := fun z : ℝ × ℝ ↦ c (x s₁.1, z.1) * c (x s₂.1, z.2))
      (((hc.comp (measurable_const.prodMk measurable_fst)).mul (hc.comp
        (measurable_const.prodMk measurable_snd))).aestronglyMeasurable),
      integral_prod_mul (fun y₁ ↦ c (x s₁.1, y₁)) (fun y₂ ↦ c (x s₂.1, y₂))]]
  exact integral_mul_eq_zero_of_mp (TauCeti.measurePreserving_eval_pair _ hcol.1 :
    MeasurePreserving _ πk _) (hc.stronglyMeasurable.integral_prod_right' (f := c)).measurable
    (by rw [← integral_prod c (Integrable.of_bound hc.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun q ↦ by simpa [Real.norm_eq_abs] using hB q)), hmean])

/-- **1-sample `L¹` law of large numbers** on `Measure.pi`: for integrable `gEq`, the sample
average `k⁻¹ ∑_{i : Fin k} gEq (w i)` converges in `L¹` to `∫ x, gEq x ∂μ`. -/
theorem oneSample_L1_LLN (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {gEq : ℝ → ℝ} (hgEq : Integrable gEq μ) :
    Tendsto (fun k : ℕ ↦ ∫ w : Fin k → ℝ, |(k : ℝ)⁻¹ * (∑ i : Fin k, gEq (w i)) - ∫ x, gEq x ∂μ|
      ∂(Measure.pi fun _ : Fin k ↦ μ)) atTop (𝓝 0) :=
  l1_lln_sum_core μ (fun k ↦ Measure.pi fun _ : Fin k ↦ μ) (fun _ ↦ Finset.univ) (fun k ↦ (k : ℝ))
    (fun k i w ↦ w i) (fun k i _ ↦ measurePreserving_eval _ i) (fun _ _ ↦ by simp)
    (fun k hk ↦ Nat.cast_pos.mpr hk) (fun _ ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨1, fun k hk ↦ by simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]⟩)) (fun _ i j ↦ i = j) 1
    (fun k hk ↦ (Nat.cast_le.mpr ((Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦
      Finset.mem_univ _) fun p₁ h₁ p₂ h₂ heq ↦ Prod.ext heq ((Finset.mem_filter.mp
        (Finset.mem_coe.mp h₁)).2.symm.trans (heq ▸ (Finset.mem_filter.mp
        (Finset.mem_coe.mp h₂)).2))).trans_eq (by simp : (Finset.univ : Finset
      (Fin k)).card = k))).trans_eq (by field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]))
    (fun k _ c hc _ hmean i _ j _ hij ↦ integral_mul_eq_zero_of_mp
      (TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ) hij) hc hmean) hgEq

/-- **U-statistic `L¹` law of large numbers**: for `gNeq` integrable under `μ.prod μ`, the
off-diagonal U-statistic `(k ^ 2)⁻¹ ∑_{i ≠ j} gNeq (x i) (x j)` converges in `L¹` to
`∫ q, gNeq q.1 q.2 ∂(μ.prod μ)`. -/
theorem uStat_L1_LLN (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {gNeq : ℝ → ℝ → ℝ} (hgNeq : Integrable (Function.uncurry gNeq) (μ.prod μ)) :
    Tendsto (fun k : ℕ ↦ ∫ x : Fin k → ℝ,
          |((k : ℝ) ^ 2)⁻¹ * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, gNeq (x i) (x j)) -
            ∫ q : ℝ × ℝ, gNeq q.1 q.2 ∂(μ.prod μ)| ∂(Measure.pi fun _ : Fin k ↦ μ))
      atTop (𝓝 0) := by
  let offDiag (k : ℕ) : Finset (Fin k × Fin k) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  refine (l1_lln_sum_core (μ.prod μ) (fun k ↦ Measure.pi fun _ : Fin k ↦ μ) offDiag
    (fun k ↦ (k : ℝ) ^ 2) (fun k (s : Fin k × Fin k) x ↦ (x s.1, x s.2))
    (fun k s hs ↦ TauCeti.measurePreserving_eval_pair _ (Finset.mem_filter.mp hs).2) (fun k _ ↦
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _))).trans_eq (by simp [sq]))
    (fun k hk ↦ sq_pos_of_pos (Nat.cast_pos.mpr hk)) (fun m ↦ ?_)
    (fun _ q₁ q₂ ↦ q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 ∨ q₁.2 = q₂.1 ∨ q₁.2 = q₂.2) 4
    (fun k hk ↦ (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.subset_univ _))).trans (card_col4_le k))).trans_eq
      (by push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]))
    (fun k _ c hc _ hmean s₁ hs₁ s₂ hs₂ hcol ↦ ?_) hgNeq).congr fun k ↦ by
      congr 1; funext x; congr 3
      simp only [offDiag, Finset.sum_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [eq_comm]
  · refine (by simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).mul_const |m| : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * |m|)
        atTop (𝓝 0)).congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hcard : (offDiag k).card = k * k - k := by
      rw [show offDiag k = Finset.univ \ Finset.univ.image (fun i : Fin k ↦ (i, i)) by
        ext ⟨i, j⟩; simp [offDiag, eq_comm], Finset.card_sdiff, Finset.inter_univ,
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1]; simp
    dsimp only; have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcard, Nat.cast_sub (Nat.le_mul_self k), Nat.cast_mul, show ((k : ℝ) * k - k) /
      (k : ℝ) ^ 2 - 1 = -((k : ℝ)⁻¹) by field_simp [hk0]; ring, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)]
  · have hne₁ := (Finset.mem_filter.mp hs₁).2; have hne₂ := (Finset.mem_filter.mp hs₂).2
    push Not at hcol; let f : Fin 4 → Fin k | 0 => s₁.1 | 1 => s₂.1 | 2 => s₁.2 | 3 => s₂.2
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [f, eq_comm]
    exact integral_mul_eq_zero_of_mp
      ((by funext x; simp [f, TauCeti.finFourArrowPairPair_apply] :
          (fun x : Fin k → ℝ ↦ ((x s₁.1, x s₁.2), (x s₂.1, x s₂.2))) =
          ⇑(TauCeti.finFourArrowPairPair (β := ℝ)) ∘ fun x : Fin k → ℝ ↦ fun a : Fin 4 ↦
          x ((⟨f, hf_inj⟩ : Fin 4 ↪ Fin k) a)) ▸ (TauCeti.measurePreserving_finFourArrowPairPair
        μ).comp (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ μ) ⟨f, hf_inj⟩))
      hc hmean

end ProductLLN

/-! ### Diluted intensities, block marginals, and Theorem `thm1` -/

section LightTailedTheorem

/-- Level-`ℓ` diluted edge intensity `(m ^ (2 * ℓ))⁻¹ * gNeq x y` in the light-tailed regime. -/
def dilutedEdgeIntensity (m ℓ : ℕ) (gNeq : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ((m : ℝ) ^ (2 * ℓ))⁻¹ * gNeq x y

/-- Definitional unfolding of `dilutedEdgeIntensity`. -/
lemma dilutedEdgeIntensity_def (m ℓ : ℕ) (gNeq : ℝ → ℝ → ℝ) :
    dilutedEdgeIntensity m ℓ gNeq = fun x y ↦ ((m : ℝ) ^ (2 * ℓ))⁻¹ * gNeq x y := (rfl)

/-- Pointwise evaluation of `dilutedEdgeIntensity`. -/
@[simp, grind =]
lemma dilutedEdgeIntensity_apply (m ℓ : ℕ) (gNeq : ℝ → ℝ → ℝ) (x y : ℝ) :
    dilutedEdgeIntensity m ℓ gNeq x y = ((m : ℝ) ^ (2 * ℓ))⁻¹ * gNeq x y := (rfl)

/-- Real-power rewrite for `dilutedEdgeIntensity`. -/
lemma dilutedEdgeIntensity_eq_rpow (m ℓ : ℕ) (gNeq : ℝ → ℝ → ℝ) (x y : ℝ) :
    dilutedEdgeIntensity m ℓ gNeq x y = ((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ) * gNeq x y := by
  rw [dilutedEdgeIntensity_apply, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]; push_cast
  ring

/-- Symmetry of `dilutedEdgeIntensity`. -/
lemma dilutedEdgeIntensity_symm (m ℓ : ℕ) {gNeq : ℝ → ℝ → ℝ} (hsym : ∀ x y, gNeq x y = gNeq y x)
    (x y : ℝ) : dilutedEdgeIntensity m ℓ gNeq x y = dilutedEdgeIntensity m ℓ gNeq y x := by
  simp only [dilutedEdgeIntensity_apply, hsym x y]

/-- Nonnegativity of `dilutedEdgeIntensity` on `[0, ∞)` when `gNeq` is nonnegative on `[0, ∞)`. -/
lemma dilutedEdgeIntensity_nonneg (m ℓ : ℕ) {gNeq : ℝ → ℝ → ℝ}
    (hgNeq : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ dilutedEdgeIntensity m ℓ gNeq x y := mul_nonneg (by positivity) (hgNeq x y hx hy)

/-- Level-`ℓ` diluted self-loop intensity `(m ^ ℓ)⁻¹ * gEq x` in the light-tailed regime. -/
def dilutedLoopIntensity (m ℓ : ℕ) (gEq : ℝ → ℝ) (x : ℝ) : ℝ := ((m : ℝ) ^ ℓ)⁻¹ * gEq x

/-- Definitional unfolding of `dilutedLoopIntensity`. -/
lemma dilutedLoopIntensity_def (m ℓ : ℕ) (gEq : ℝ → ℝ) :
    dilutedLoopIntensity m ℓ gEq = fun x ↦ ((m : ℝ) ^ ℓ)⁻¹ * gEq x := (rfl)

/-- Pointwise evaluation of `dilutedLoopIntensity`. -/
@[simp, grind =]
lemma dilutedLoopIntensity_apply (m ℓ : ℕ) (gEq : ℝ → ℝ) (x : ℝ) :
    dilutedLoopIntensity m ℓ gEq x = ((m : ℝ) ^ ℓ)⁻¹ * gEq x := (rfl)

/-- Real-power rewrite for `dilutedLoopIntensity`. -/
lemma dilutedLoopIntensity_eq_rpow (m ℓ : ℕ) (gEq : ℝ → ℝ) (x : ℝ) :
    dilutedLoopIntensity m ℓ gEq x = ((m ^ ℓ : ℕ) : ℝ) ^ (-1 : ℝ) * gEq x := by
  rw [dilutedLoopIntensity_apply, Real.rpow_neg_one]; push_cast; rfl

/-- Nonnegativity of `dilutedLoopIntensity` on `[0, ∞)` when `gEq` is nonnegative on `[0, ∞)`. -/
lemma dilutedLoopIntensity_nonneg (m ℓ : ℕ) {gEq : ℝ → ℝ} (hgEq : ∀ x, 0 ≤ x → 0 ≤ gEq x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ dilutedLoopIntensity m ℓ gEq x :=
  mul_nonneg (by positivity) (hgEq x hx)

private lemma tendsto_integral_min_one_of_tendsto_measureReal {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] (ν : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)]
    (D : ∀ k, α k → ℝ) (hD : ∀ k, Measurable (D k))
    (hprob : ∀ ε > (0 : ℝ), Tendsto (fun k ↦ (ν k).real {x | ε ≤ |D k x|}) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∫ x, min (1 : ℝ) |D k x| ∂(ν k)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp (hprob (δ / 2) (by positivity)) (δ / 2) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩; let A : Set (α k) := {x | δ / 2 ≤ |D k x|}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hD k))
  have hint : Integrable (fun x ↦ δ / 2 + A.indicator (fun _ ↦ (1 : ℝ)) x) (ν k) :=
    (integrable_const _).add ((integrable_const 1).indicator hA)
  have hbd : ∫ x, min (1 : ℝ) |D k x| ∂(ν k) ≤ δ / 2 + (ν k).real A := (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ le_min zero_le_one (abs_nonneg _)) hint
    (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]; linarith [min_le_left (1 : ℝ) |D k x|]
      · rw [Set.indicator_of_notMem hx]; simp only [A, Set.mem_ofPred_eq, not_le] at hx
        linarith [min_le_right (1 : ℝ) |D k x|])).trans_eq (by
    rw [integral_add (f := fun _ ↦ δ / 2) (integrable_const _)
      ((integrable_const 1).indicator hA), integral_indicator hA]; simp [measureReal_def])
  have hlt := hK k hk; simp only [Real.dist_eq, sub_zero] at hlt ⊢
  rw [abs_of_nonneg measureReal_nonneg] at hlt
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ le_min zero_le_one (abs_nonneg _))]; linarith

private def blockFiberEmb (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (I : Fin (m ^ (L - ℓ))) :
    Fin (m ^ ℓ) ↪ Fin (m ^ L) :=
  ⟨fun j ↦ ⟨I.val * m ^ ℓ + j.val, by
    have : m ^ ℓ * m ^ (L - ℓ) = m ^ L := by rw [← pow_add, Nat.add_sub_of_le hℓ]
    nlinarith [j.isLt, I.isLt]⟩, fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

private lemma blockAgg_blockFiberEmb (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (I : Fin (m ^ (L - ℓ))) (j : Fin (m ^ ℓ)) :
    blockAgg m L ℓ hℓ hm (blockFiberEmb m L ℓ hℓ I j) = I := by
  ext; simp [blockFiberEmb, Nat.add_comm,
    Nat.add_mul_div_right _ _ (pow_pos (Nat.zero_lt_of_lt hm) ℓ), Nat.div_eq_of_lt j.isLt]

private lemma sum_filter_blockAgg (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (I : Fin (m ^ (L - ℓ)))
    (f : Fin (m ^ L) → ℝ) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin (m ^ L) ↦ blockAgg m L ℓ hℓ hm v = I), f v =
      ∑ j : Fin (m ^ ℓ), f (blockFiberEmb m L ℓ hℓ I j) :=
  (Finset.sum_bij (fun j _ ↦ blockFiberEmb m L ℓ hℓ I j) (fun j _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, blockAgg_blockFiberEmb m L ℓ hℓ hm I j⟩)
    (fun _ _ _ _ h ↦ (blockFiberEmb m L ℓ hℓ I).injective h) (fun v hv ↦ by
      have hvb := congrArg Fin.val (Finset.mem_filter.mp hv).2; rw [val_blockAgg] at hvb
      exact ⟨⟨v.val % m ^ ℓ, Nat.mod_lt _ (pow_pos (by omega) ℓ)⟩, Finset.mem_univ _, Fin.ext (by
        change I.val * m ^ ℓ + v.val % m ^ ℓ = v.val; rw [← hvb, mul_comm, Nat.div_add_mod])⟩)
    fun _ _ ↦ rfl).symm

private lemma renormEdgeIntensity_blockAgg_eq (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (gNeq : ℝ → ℝ → ℝ) (x : Fin (m ^ L) → ℝ) (I J : Fin (m ^ (L - ℓ))) :
    renormEdgeIntensity (blockAgg m L ℓ hℓ hm) gNeq x I J = ∑ a : Fin (m ^ ℓ), ∑ b : Fin (m ^ ℓ),
      gNeq (x (blockFiberEmb m L ℓ hℓ I a)) (x (blockFiberEmb m L ℓ hℓ J b)) := by
  rw [renormEdgeIntensity_def, sum_filter_blockAgg]
  exact Finset.sum_congr rfl fun _ _ ↦ sum_filter_blockAgg m L ℓ hℓ hm J _

private lemma measurePreserving_blockFiber_pair (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) {I J : Fin (m ^ (L - ℓ))} (hIJ : I ≠ J) :
    MeasurePreserving (fun x : Fin (m ^ L) → ℝ ↦ (fun a : Fin (m ^ ℓ) ↦
        x (blockFiberEmb m L ℓ hℓ I a), fun b : Fin (m ^ ℓ) ↦ x (blockFiberEmb m L ℓ hℓ J b)))
      (Measure.pi fun _ : Fin (m ^ L) ↦ μ)
      ((Measure.pi fun _ : Fin (m ^ ℓ) ↦ μ).prod (Measure.pi fun _ : Fin (m ^ ℓ) ↦ μ)) := by
  let S : Set (Fin (m ^ L)) := {v | blockAgg m L ℓ hℓ hm v = I}
  let T : Set (Fin (m ^ L)) := {v | blockAgg m L ℓ hℓ hm v = J}
  let Z : Fin (m ^ L) → (Fin (m ^ L) → ℝ) → ℝ := fun v x ↦ x v
  have hind : IndepFun (fun (x : Fin (m ^ L) → ℝ) a ↦ x (blockFiberEmb m L ℓ hℓ I a))
      (fun x b ↦ x (blockFiberEmb m L ℓ hℓ J b)) (Measure.pi fun _ ↦ μ) :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      ((iIndepFun_pi (μ := fun _ : Fin (m ^ L) ↦ μ) fun _ ↦ aemeasurable_id).precomp
        Subtype.val_injective : iIndepFun (fun i : ↥(S ∪ T) ↦ Z i) _)
      (fun v _ ↦ measurable_pi_apply v) (Set.disjoint_left.mpr fun _ hvS hvT ↦
        hIJ ((by simpa [S] using hvS : _ = I).symm.trans (by simpa [T] using hvT)))
      ((@measurable_pi_iff (Fin (m ^ L) → ℝ) (Fin (m ^ ℓ)) (fun _ ↦ ℝ)
        (TauCeti.Probability.blockSigma Z S) _ _).mpr fun _ ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (blockAgg_blockFiberEmb ..))
      ((@measurable_pi_iff (Fin (m ^ L) → ℝ) (Fin (m ^ ℓ)) (fun _ ↦ ℝ)
        (TauCeti.Probability.blockSigma Z T) _ _).mpr fun _ ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (blockAgg_blockFiberEmb ..))
  have hmp (K) := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (m ^ L) ↦ μ)
    (blockFiberEmb m L ℓ hℓ K)
  refine ⟨(hmp I).measurable.prodMk (hmp J).measurable, ?_⟩
  rw [hind.map_prod_eq_prod_map_map (hmp I).measurable.aemeasurable
    (hmp J).measurable.aemeasurable, (hmp I).map_eq, (hmp J).map_eq]

private lemma measurable_toReal_binaryKL_expConnProb {b : ℝ} (hb : 0 < b) :
    Measurable (fun r : ℝ ↦ (binaryKL (expConnProb r) (expConnProb b)).toReal) := by
  rw [show (fun r : ℝ ↦ (binaryKL (expConnProb r) (expConnProb b)).toReal) = fun r ↦
      (1 - Real.exp (-max r 0)) * Real.log ((1 - Real.exp (-max r 0)) / (1 - Real.exp (-b))) +
        Real.exp (-max r 0) * (b - max r 0) from funext fun r ↦ by
    rw [show expConnProb r = expConnProb (max r 0) from Subtype.ext (by simp [expConnProb_def]),
      toReal_binaryKL_expConnProb (le_max_right r 0) hb]]; fun_prop

private lemma ae_nonneg_of_Iio_zero (μ : Measure ℝ) (hμ0 : μ (Set.Iio 0) = 0) : ∀ᵐ y ∂μ, 0 ≤ y :=
  by rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 by ext y; simp]; exact hμ0

private lemma measurable_gNeq_pair {n : ℕ} {gNeq : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry gNeq)) (i j : Fin n) :
    Measurable (fun x : Fin n → ℝ ↦ gNeq (x i) (x j)) :=
  (hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) :
    Measurable (fun x : Fin n → ℝ ↦ Function.uncurry gNeq (x i, x j)))

private abbrev renormDiluted (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ) :
    (Fin (m ^ L) → ℝ) → Sym2 (Fin (m ^ (L - ℓ))) → unitInterval :=
  renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
    (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)

private abbrev erRef (pNeq pEq : unitInterval) (N : ℕ) (e : Sym2 (Fin N)) : unitInterval :=
  if e.IsDiag then pEq else pNeq

private lemma erRef_ne_mem_Ioo {qNeq : ℝ} (hq : 0 < qNeq) (pEq : unitInterval) (N : ℕ)
    (e : Sym2 (Fin N)) (he : ¬ e.IsDiag) : (erRef (expConnProb qNeq) pEq N e : ℝ) ∈ Set.Ioo 0 1 :=
  by simpa [ite_eq_right_iff.mpr fun h ↦ absurd h he] using coe_expConnProb_mem_Ioo_of_pos hq

private lemma erRef_diag_mem_Ioo (pNeq : unitInterval) {b : ℝ} (hb : 0 < b) (N : ℕ) (v : Fin N) :
    (erRef pNeq (expConnProb b) N s(v, v) : ℝ) ∈ Set.Ioo 0 1 := by
  rw [show erRef pNeq (expConnProb b) N s(v, v) = expConnProb b from
    ite_eq_left_iff.mpr fun h ↦ absurd (Sym2.diag_isDiag v) h]
  exact coe_expConnProb_mem_Ioo_of_pos hb

private lemma sum_avg_integrable_and_le {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    (S : Finset ι) (T : ι → α → ℝ) (f : α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, f x = (S.card : ℝ)⁻¹ * ∑ i ∈ S, T i x)
    (hterm : ∀ i ∈ S, Integrable (T i) ν ∧ ∫ x, T i x ∂ν ≤ C) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ C := by
  by_cases hS : S.card = 0
  · rw [show f = fun _ ↦ (0 : ℝ) from funext fun x ↦ by rw [hf x, hS]; simp]
    exact ⟨integrable_zero _ _ _, by simpa using hC⟩
  have hS_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  have hf_int : Integrable f ν := by
    change Integrable (fun x ↦ f x) ν; simp_rw [hf]
    exact (integrable_finsetSum S fun i hi ↦ (hterm i hi).1).const_mul _
  refine ⟨hf_int, ?_⟩; simp_rw [hf]; rw [integral_const_mul, integral_finsetSum S fun i hi ↦
    (hterm i hi).1]
  exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i hi ↦ (hterm i hi).2).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul])

private lemma thm1_kl_integrable_and_le (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgNeq_meas : Measurable (Function.uncurry gNeq))
    (h_edge_int : Integrable (Function.uncurry gNeq) (μ.prod μ))
    (h_edge_pos : 0 < ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ)) (gEq : ℝ → ℝ)
    (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x) (hgEq_meas : Measurable gEq)
    (h_loop_int : Integrable gEq μ) :
    let qNeq := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ); let qEq := ∫ x, gEq x ∂μ
    let pNeq := expConnProb qNeq; let b := (qNeq + qEq) / 2; let pEq := expConnProb b
    let k := m ^ ℓ; let πL := Measure.pi fun _ : Fin (m ^ L) ↦ μ
    let πk := Measure.pi fun _ : Fin k ↦ μ
    Integrable (fun x : Fin (m ^ L) → ℝ ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
      (renormDiluted m L ℓ hℓ hm gNeq hsym gEq x) (erRef pNeq pEq (m ^ (L - ℓ)))) πL ∧
    ∫ x, totalSpecificKL (Fin (m ^ (L - ℓ))) (renormDiluted m L ℓ hℓ hm gNeq hsym gEq x)
      (erRef pNeq pEq (m ^ (L - ℓ))) ∂πL ≤ (1 / qNeq + 1) *
        (∫ p : (Fin k → ℝ) × (Fin k → ℝ), |((k : ℝ) ^ 2)⁻¹ *
          (∑ a, ∑ b, gNeq (p.1 a) (p.2 b)) - qNeq| ∂(πk.prod πk)) +
      (1 / b + max b 1) * ((∫ w : Fin k → ℝ, |((k : ℝ) ^ 2)⁻¹ *
          (∑ i, ∑ j ∈ Finset.univ.erase i, gNeq (w i) (w j)) - qNeq| ∂πk) +
        (∫ w : Fin k → ℝ, min (1 : ℝ) |((k : ℝ) ^ 2)⁻¹ * ∑ i, gNeq (w i) (w i)| ∂πk) +
        (∫ w : Fin k → ℝ, |(k : ℝ)⁻¹ * (∑ i, gEq (w i)) - qEq| ∂πk)) := by
  intro qNeq qEq pNeq b pEq k πL πk; let N := m ^ (L - ℓ)
  let qRef := erRef pNeq pEq N; let pRen := renormDiluted m L ℓ hℓ hm gNeq hsym gEq
  have hb_pos : 0 < b := by
    have := integral_nonneg_of_ae ((ae_nonneg_of_Iio_zero μ hμ0).mono fun _ h ↦ hgEq_nn _ h)
    dsimp [b]; linarith
  have hpow : ((m : ℝ) ^ (2 * ℓ))⁻¹ = ((k : ℝ) ^ 2)⁻¹ := by dsimp [k]; push_cast; ring
  have hnn_pi : ∀ᵐ x ∂πL, ∀ i : Fin (m ^ L), 0 ≤ x i := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin (m ^ L) ↦ μ) i).quasiMeasurePreserving.ae
      (ae_nonneg_of_Iio_zero μ hμ0)
  have hedge : Integrable (fun x ↦ specificEdgeKL (Fin N) (pRen x) qRef) πL ∧
      ∫ x, specificEdgeKL (Fin N) (pRen x) qRef ∂πL ≤ (1 / qNeq + 1) *
        ∫ p : (Fin k → ℝ) × (Fin k → ℝ), |((k : ℝ) ^ 2)⁻¹ *
          (∑ a, ∑ b, gNeq (p.1 a) (p.2 b)) - qNeq| ∂(πk.prod πk) := by
    let errFun (p : (Fin k → ℝ) × (Fin k → ℝ)) :=
      (1 / qNeq + 1) * |((k : ℝ) ^ 2)⁻¹ * (∑ a, ∑ b, gNeq (p.1 a) (p.2 b)) - qNeq|
    have herr_ν : Integrable errFun (πk.prod πk) := (((integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ MeasurePreserving.integrable_comp_of_integrable
        (g := Function.uncurry gNeq) ((measurePreserving_eval (fun _ : Fin k ↦ μ) a).prod
        (measurePreserving_eval (fun _ : Fin k ↦ μ) b)) h_edge_int).const_mul _ |>.sub
        (integrable_const _)).abs).const_mul _
    rw [← integral_const_mul]; refine sum_avg_integrable_and_le πL (nonDiagPairs (Fin N))
      (fun e x ↦ (binaryKL (pRen x e) (qRef e)).toReal)
      (fun x ↦ specificEdgeKL (Fin N) (pRen x) qRef) (∫ p, errFun p ∂(πk.prod πk))
      (integral_nonneg fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _)) (fun x ↦ by
        rw [specificEdgeKL_eq_sum (Fin N) _ _ (erRef_ne_mem_Ioo h_edge_pos pEq N),
          card_nonDiagPairs, Fintype.card_fin]) fun e he ↦ ?_
    induction e using Sym2.ind with | _ I J =>
    have hIJ : I ≠ J := fun h ↦ (mem_nonDiagPairs_iff.mp he) (h ▸ Sym2.diag_isDiag I)
    have hq : qRef s(I, J) = expConnProb qNeq :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hIJ)
    have hp (x) : pRen x s(I, J) = expConnProb (renormEdgeIntensity (blockAgg m L ℓ hℓ hm)
        (dilutedEdgeIntensity m ℓ gNeq) x I J) := renormConnProb_mk_of_ne _ _ _ _ x hIJ
    have hmp := measurePreserving_blockFiber_pair μ m L ℓ hℓ hm hIJ
    have herr_int := hmp.integrable_comp_of_integrable herr_ν
    have hmeas_t : Measurable (fun x ↦ (binaryKL (pRen x s(I, J)) (qRef s(I, J))).toReal) := by
      simp_rw [hq, hp, renormEdgeIntensity_blockAgg_eq, dilutedEdgeIntensity_apply]
      exact (measurable_toReal_binaryKL_expConnProb h_edge_pos).comp (Finset.measurable_sum _
        fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
          measurable_const.mul (measurable_gNeq_pair hgNeq_meas _ _))
    have hle_ae : ∀ᵐ x ∂πL, (binaryKL (pRen x s(I, J)) (qRef s(I, J))).toReal ≤ errFun
        (fun a ↦ x (blockFiberEmb m L ℓ hℓ I a), fun b ↦ x (blockFiberEmb m L ℓ hℓ J b)) := by
      filter_upwards [hnn_pi] with x hx; rw [hp, hq]
      have hr_nn := renormEdgeIntensity_nonneg (blockAgg m L ℓ hℓ hm)
        (fun _ _ ↦ dilutedEdgeIntensity_nonneg m ℓ hgNeq_nn) hx I J
      simpa [errFun, renormEdgeIntensity_blockAgg_eq, dilutedEdgeIntensity_apply,
        ← Finset.mul_sum, hpow] using (toReal_binaryKL_expConnProb_le_entrbd1Kernel hr_nn
          h_edge_pos).trans (entrbd1Kernel_le_inv_add_one_mul_abs hr_nn h_edge_pos)
    have hkl_int := herr_int.mono' hmeas_t.aestronglyMeasurable (hle_ae.mono fun _ h ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h)
    exact ⟨hkl_int, (integral_mono_ae hkl_int herr_int hle_ae).trans_eq
      (integral_comp_mp hmp herr_ν.aestronglyMeasurable)⟩
  have hloop : Integrable (fun x ↦ specificLoopKL (Fin N) (pRen x) qRef) πL ∧
      ∫ x, specificLoopKL (Fin N) (pRen x) qRef ∂πL ≤ (1 / b + max b 1) *
        ((∫ w : Fin k → ℝ, |((k : ℝ) ^ 2)⁻¹ *
            (∑ i, ∑ j ∈ Finset.univ.erase i, gNeq (w i) (w j)) - qNeq| ∂πk) +
          (∫ w : Fin k → ℝ, min (1 : ℝ) |((k : ℝ) ^ 2)⁻¹ * ∑ i, gNeq (w i) (w i)| ∂πk) +
          (∫ w : Fin k → ℝ, |(k : ℝ)⁻¹ * (∑ i, gEq (w i)) - qEq| ∂πk)) := by
    let U (w : Fin k → ℝ) :=
      |((k : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j ∈ Finset.univ.erase i, gNeq (w i) (w j)) - qNeq|
    let D (w : Fin k → ℝ) := min (1 : ℝ) |((k : ℝ) ^ 2)⁻¹ * ∑ i, gNeq (w i) (w i)|
    let Lf (w : Fin k → ℝ) := |(k : ℝ)⁻¹ * (∑ i, gEq (w i)) - qEq|
    have hU_int : Integrable U πk := ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum _ fun j hj ↦ (TauCeti.measurePreserving_eval_pair (fun _ : Fin k ↦ μ)
        (Finset.ne_of_mem_erase hj).symm).integrable_comp_of_integrable h_edge_int).const_mul _
      |>.sub (integrable_const _)).abs
    have hD_int : Integrable D πk := Integrable.of_bound (measurable_const.min
      (continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        measurable_gNeq_pair hgNeq_meas i i)))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        exact min_le_left _ _)
    have hLf_int : Integrable Lf πk := ((integrable_finsetSum Finset.univ fun _ _ ↦
      integrable_comp_eval (μ := fun _ ↦ μ) h_loop_int).const_mul _ |>.sub
      (integrable_const _)).abs
    have hsum_int : Integrable (fun w ↦ (1 / b + max b 1) * (U w + D w + Lf w)) πk :=
      ((hU_int.add hD_int).add hLf_int).const_mul _
    refine sum_avg_integrable_and_le πL (Finset.univ : Finset (Fin N))
      (fun I x ↦ (binaryKL (pRen x s(I, I)) (qRef s(I, I))).toReal)
      (fun x ↦ specificLoopKL (Fin N) (pRen x) qRef) _
      (mul_nonneg (by positivity) (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
        (integral_nonneg fun _ ↦ le_min zero_le_one (abs_nonneg _)))
        (integral_nonneg fun _ ↦ abs_nonneg _))) (fun x ↦ by
        rw [specificLoopKL_eq_sum (Fin N) _ _ (erRef_diag_mem_Ioo pNeq hb_pos N),
          Finset.card_univ, Fintype.card_fin]) fun I _ ↦ ?_
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin (m ^ L) ↦ μ)
      (blockFiberEmb m L ℓ hℓ I)
    let w (x : Fin (m ^ L) → ℝ) : Fin k → ℝ := fun a ↦ x (blockFiberEmb m L ℓ hℓ I a)
    let maj (x : Fin (m ^ L) → ℝ) : ℝ := (1 / b + max b 1) * (U (w x) + D (w x) + Lf (w x))
    have hmaj_int : Integrable maj πL := hmp.integrable_comp_of_integrable hsum_int
    have hq : qRef s(I, I) = expConnProb b :=
      ite_eq_left_iff.mpr fun h ↦ absurd (Sym2.diag_isDiag I) h
    have hp (x) : pRen x s(I, I) = expConnProb ((renormEdgeIntensity (blockAgg m L ℓ hℓ hm)
        (dilutedEdgeIntensity m ℓ gNeq) x I I + renormLoopIntensity (blockAgg m L ℓ hℓ hm)
        (dilutedLoopIntensity m ℓ gEq) x I) / 2) := renormConnProb_diag _ _ _ _ x I
    have hmeas_t : Measurable (fun x ↦ (binaryKL (pRen x s(I, I)) (qRef s(I, I))).toReal) := by
      simp_rw [hq, hp, renormEdgeIntensity_blockAgg_eq, renormLoopIntensity_def,
        sum_filter_blockAgg, dilutedEdgeIntensity_apply, dilutedLoopIntensity_apply]
      exact (measurable_toReal_binaryKL_expConnProb hb_pos).comp (((Finset.measurable_sum _
        fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
          (measurable_gNeq_pair hgNeq_meas _ _)).add (Finset.measurable_sum _ fun _ _ ↦
          measurable_const.mul (hgEq_meas.comp (measurable_pi_apply _)))).div_const 2)
    have hle_ae : ∀ᵐ x ∂πL, (binaryKL (pRen x s(I, I)) (qRef s(I, I))).toReal ≤ maj x := by
      filter_upwards [hnn_pi] with x hx; rw [hp, hq]
      let rE := renormEdgeIntensity (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq) x I I
      let rL := renormLoopIntensity (blockAgg m L ℓ hℓ hm) (dilutedLoopIntensity m ℓ gEq) x I
      have ha_nn : 0 ≤ (rE + rL) / 2 := div_nonneg (add_nonneg (renormEdgeIntensity_nonneg _
        (fun _ _ ↦ dilutedEdgeIntensity_nonneg m ℓ hgNeq_nn) hx I I) (renormLoopIntensity_nonneg _
        (fun _ ↦ dilutedLoopIntensity_nonneg m ℓ hgEq_nn) hx I)) zero_le_two
      let diag := ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (w x i) (w x i)
      let ustat := ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, gNeq (w x i) (w x j)
      let lavg := (k : ℝ)⁻¹ * ∑ i : Fin k, gEq (w x i)
      have hsplit_e : rE = ustat + diag := by
        simp only [rE, renormEdgeIntensity_blockAgg_eq, ustat, diag, w,
          dilutedEdgeIntensity_apply, hpow, ← Finset.mul_sum, ← mul_add]; congr 1
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      have hloop_e : rL = lavg := by
        simp [rL, lavg, w, k, renormLoopIntensity_def, sum_filter_blockAgg, ← Finset.mul_sum]
      have hd : |(rE + rL) / 2 - b| ≤ U (w x) / 2 + |diag| / 2 + Lf (w x) / 2 := by
        rw [hsplit_e, hloop_e, show (ustat + diag + lavg) / 2 - b =
            (ustat - qNeq) / 2 + diag / 2 + (lavg - qEq) / 2 by dsimp [b]; ring]
        exact (abs_add_three _ _ _).trans_eq (by simp [U, Lf, ustat, lavg, abs_div])
      have hmin_le : min (1 : ℝ) |(rE + rL) / 2 - b| ≤ U (w x) + D (w x) + Lf (w x) := by
        have hu : 0 ≤ U (w x) := abs_nonneg _; have hl : 0 ≤ Lf (w x) := abs_nonneg _
        by_cases hv : |diag| / 2 ≤ 1
        · have h2 : min (1 : ℝ) (|diag| / 2) ≤ D (w x) :=
            min_le_min le_rfl (by linarith [abs_nonneg diag])
          exact (min_le_right _ _).trans (by rw [min_eq_right hv] at h2; linarith [hd])
        · exact (min_le_left _ _).trans (by
            have : D (w x) = 1 := min_eq_left (by linarith [not_le.mp hv]); linarith)
      exact (toReal_binaryKL_expConnProb_le_entrbd1Kernel ha_nn hb_pos).trans
        ((entrbd1Kernel_le_mul_min_abs ha_nn hb_pos).trans
          (mul_le_mul_of_nonneg_left hmin_le (by positivity)))
    have hkl_int := hmaj_int.mono' hmeas_t.aestronglyMeasurable (hle_ae.mono fun _ h ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using h)
    refine ⟨hkl_int, (integral_mono_ae hkl_int hmaj_int hle_ae).trans_eq ?_⟩
    rw [integral_comp_mp hmp hsum_int.aestronglyMeasurable, integral_const_mul,
      integral_add (f := fun w ↦ U w + D w) (hU_int.add hD_int) hLf_int,
      integral_add (f := U) hU_int hD_int]
  simp_rw [totalSpecificKL_def]
  exact ⟨hedge.1.add hloop.1, (integral_add hedge.1 hloop.1).trans_le
    (add_le_add hedge.2 hloop.2)⟩

/-- **Theorem `thm1` (`Measure.pi` form)**: under `(Box)` on a probability measure `μ` supported
on `[0, ∞)`, the expected specific relative entropy `Δ` between the `ℓ`-renormalised diluted
inhomogeneous random graph and the limiting homogeneous Erdős–Rényi random graph is integrable for
every `L ≥ ℓ`, bounded above in `L ≥ ℓ`, and converges to `0` uniformly in `L ≥ ℓ` as `ℓ → ∞`
(both in `ℝ` and in `ℝ≥0∞`). -/
theorem thm1_pi (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (gEq : ℝ → ℝ) (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x) (hgNeq_meas : Measurable (Function.uncurry gNeq))
    (hgEq_meas : Measurable gEq) (h_edge_int : Integrable (Function.uncurry gNeq) (μ.prod μ))
    (h_edge_pos : 0 < ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ)) (h_loop_int : Integrable gEq μ)
    (h_diag_prob : ∀ ε > (0 : ℝ), Tendsto (fun k : ℕ ↦ (Measure.pi fun _ : Fin k ↦ μ).real
      {x | ε ≤ |((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (x i) (x i)|}) atTop (𝓝 0)) :
    let qNeq := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ); let qEq := ∫ x, gEq x ∂μ
    let pNeq := expConnProb qNeq; let pEq := expConnProb ((qNeq + qEq) / 2)
    (∀ ℓ L (hℓ : ℓ ≤ L), Integrable (fun x : Fin (m ^ L) → ℝ ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
      (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
        (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq) x)
      (fun e ↦ if e.IsDiag then pEq else pNeq)) (Measure.pi fun _ : Fin (m ^ L) ↦ μ)) ∧
    (∀ ℓ : ℕ, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ x : Fin (m ^ s.1) → ℝ, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
        (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq) x)
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂(Measure.pi fun _ : Fin (m ^ s.1) ↦ μ))) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L},
      ∫ x : Fin (m ^ s.1) → ℝ, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
        (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq) x)
        (fun e ↦ if e.IsDiag then pEq else pNeq)
        ∂(Measure.pi fun _ : Fin (m ^ s.1) ↦ μ)) atTop (𝓝 0) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L),
      ∫⁻ x : Fin (m ^ L) → ℝ, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq) x)
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂(Measure.pi fun _ : Fin (m ^ L) ↦ μ))
      atTop (𝓝 0) := by
  intro qNeq qEq pNeq pEq
  have hqEq_nn := integral_nonneg_of_ae ((ae_nonneg_of_Iio_zero μ hμ0).mono fun _ h ↦ hgEq_nn _ h)
  let π := fun n ↦ Measure.pi fun _ : Fin n ↦ μ
  let errBound (ℓ : ℕ) : ℝ := (1 / qNeq + 1) * (∫ p : (Fin (m ^ ℓ) → ℝ) × (Fin (m ^ ℓ) → ℝ),
      |(((m ^ ℓ : ℕ) : ℝ) ^ 2)⁻¹ * (∑ a, ∑ b, gNeq (p.1 a) (p.2 b)) - qNeq| ∂((π _).prod (π _))) +
    (1 / ((qNeq + qEq) / 2) + max ((qNeq + qEq) / 2) 1) * ((∫ w : Fin (m ^ ℓ) → ℝ,
        |(((m ^ ℓ : ℕ) : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j ∈ Finset.univ.erase i, gNeq (w i) (w j)) - qNeq|
      ∂π _) + (∫ w : Fin (m ^ ℓ) → ℝ, min (1 : ℝ) |(((m ^ ℓ : ℕ) : ℝ) ^ 2)⁻¹ *
      ∑ i, gNeq (w i) (w i)| ∂π _) + (∫ w : Fin (m ^ ℓ) → ℝ, |((m ^ ℓ : ℕ) : ℝ)⁻¹ *
      (∑ i, gEq (w i)) - qEq| ∂π _))
  have hint_le (ℓ L) (hℓ : ℓ ≤ L) := thm1_kl_integrable_and_le m L ℓ hℓ hm μ hμ0 gNeq hsym
    hgNeq_nn hgNeq_meas h_edge_int h_edge_pos gEq hgEq_nn hgEq_meas h_loop_int
  have hbdd (ℓ : ℕ) : BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦ ∫ x, totalSpecificKL
      (Fin (m ^ (s.1 - ℓ))) (renormDiluted m s.1 ℓ s.2 hm gNeq hsym gEq x)
      (erRef pNeq pEq (m ^ (s.1 - ℓ))) ∂π (m ^ s.1)) :=
    ⟨errBound ℓ, by rintro _ ⟨s, rfl⟩; exact (hint_le ℓ s.1 s.2).2⟩
  have herr_lim : Tendsto errBound atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < m)
    simpa [errBound, π] using (tendsto_const_nhds.mul ((twoSample_L1_LLN μ h_edge_int).comp
      hpow)).add (tendsto_const_nhds.mul ((((uStat_L1_LLN μ h_edge_int).comp hpow).add
        ((tendsto_integral_min_one_of_tendsto_measureReal _ _ (fun k ↦ measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ measurable_gNeq_pair hgNeq_meas i i))
          h_diag_prob).comp hpow)).add ((oneSample_L1_LLN μ h_loop_int).comp hpow)))
  refine ⟨fun ℓ L hℓ ↦ (hint_le ℓ L hℓ).1, hbdd,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_lim (fun ℓ ↦ le_ciSup_of_le
      (hbdd ℓ) ⟨ℓ, le_rfl⟩ (integral_nonneg fun _ ↦ totalSpecificKL_nonneg _ _ _))
      (fun ℓ ↦ ciSup_le fun s ↦ (hint_le ℓ s.1 s.2).2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal herr_lim) (fun _ ↦ bot_le) fun ℓ ↦
      iSup₂_le fun L hℓ ↦ ?_⟩
  change ∫⁻ x, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
      (renormDiluted m L ℓ hℓ hm gNeq hsym gEq x) (erRef pNeq pEq (m ^ (L - ℓ))) ∂π (m ^ L) ≤
    ENNReal.ofReal (errBound ℓ)
  rw [lintegral_congr (fun _ ↦ totalSpecificKLENNReal_eq_ofReal _ _ _
      (erRef_ne_mem_Ioo h_edge_pos _ _) (erRef_diag_mem_Ioo _ (by linarith) _)),
    ← ofReal_integral_eq_lintegral_ofReal (hint_le ℓ L hℓ).1
      (Filter.Eventually.of_forall fun _ ↦ totalSpecificKL_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal (hint_le ℓ L hℓ).2

/-- **Theorem `thm1` (Averaged homogeneous attractor, Section 1.4)**: given i.i.d. nonnegative
vertex weights `(X_i)_{i ∈ ℕ}` with common law `μ` on `(Ω, P)` and connection intensities
`(gNeq, gEq)` satisfying `(Box)`, the expected specific relative entropy `Δ` between the
`ℓ`-renormalised diluted inhomogeneous random graph on `m ^ L` vertices and the limiting
homogeneous Erdős–Rényi random graph (`pNeq = 1 - exp (-qNeq)`,
`pEq = 1 - exp (-(qNeq + qEq) / 2)`) is integrable for every `L ≥ ℓ`, bounded above in `L ≥ ℓ`,
and converges to `0` uniformly in `L ≥ ℓ` as `ℓ → ∞` (both in `ℝ` and in `ℝ≥0∞`). -/
theorem thm1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0)
    (X : ℕ → Ω → ℝ) (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = μ) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (gEq : ℝ → ℝ) (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x) (hgNeq_meas : Measurable (Function.uncurry gNeq))
    (hgEq_meas : Measurable gEq) (h_edge_int : Integrable (Function.uncurry gNeq) (μ.prod μ))
    (h_edge_pos : 0 < ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ)) (h_loop_int : Integrable gEq μ)
    (h_diag_prob : TendstoInMeasure P
      (fun (k : ℕ) ω ↦ ((k : ℝ) ^ 2)⁻¹ * ∑ i : Fin k, gNeq (X i.val ω) (X i.val ω)) atTop 0) :
    let qNeq := ∫ p : ℝ × ℝ, gNeq p.1 p.2 ∂(μ.prod μ); let qEq := ∫ x, gEq x ∂μ
    let pNeq := expConnProb qNeq; let pEq := expConnProb ((qNeq + qEq) / 2)
    (∀ ℓ L (hℓ : ℓ ≤ L), Integrable (fun ω : Ω ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
      (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
        (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
        (fun i : Fin (m ^ L) ↦ X i.val ω)) (fun e ↦ if e.IsDiag then pEq else pNeq)) P) ∧
    (∀ ℓ : ℕ, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ ω : Ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
        (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ s.1) ↦ X i.val ω))
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L},
      ∫ ω : Ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
        (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ s.1) ↦ X i.val ω))
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P) atTop (𝓝 0) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L),
      ∫⁻ ω : Ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm) (dilutedEdgeIntensity m ℓ gNeq)
          (dilutedEdgeIntensity_symm m ℓ hsym) (dilutedLoopIntensity m ℓ gEq)
          (fun i : Fin (m ^ L) ↦ X i.val ω))
        (fun e ↦ if e.IsDiag then pEq else pNeq) ∂P) atTop (𝓝 0) := by
  intro qNeq qEq pNeq pEq; let Φ (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i ↦ X i.val ω
  have hΦ_meas (n) : AEMeasurable (Φ n) P := aemeasurable_pi_iff.mpr fun i ↦ hX_meas i.val
  have hΦ_map (n) : P.map (Φ n) = Measure.pi fun _ : Fin n ↦ μ := by
    simpa [hX_law] using
      (hX_indep.precomp (@Fin.val_injective n)).map_fun_eq_pi_map fun i : Fin n ↦ hX_meas i.val
  have hpi := thm1_pi m hm μ hμ0 gNeq hsym gEq hgNeq_nn hgEq_nn hgNeq_meas hgEq_meas h_edge_int
    h_edge_pos h_loop_int fun ε hε ↦ ((MeasureTheory.tendstoInMeasure_iff_measureReal_norm.mp
      h_diag_prob) ε hε).congr fun k ↦ by
    have hS : MeasurableSet {x : Fin k → ℝ | ε ≤ |((k : ℝ) ^ 2)⁻¹ * ∑ i, gNeq (x i) (x i)|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ measurable_gNeq_pair hgNeq_meas i i)))
    rw [← hΦ_map k, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable (hΦ_meas k) hS]; simp [Set.preimage, Φ, Real.norm_eq_abs]
  let Fr (ℓ L : ℕ) (hℓ : ℓ ≤ L) (x : Fin (m ^ L) → ℝ) : ℝ := totalSpecificKL (Fin (m ^ (L - ℓ)))
    (renormDiluted m L ℓ hℓ hm gNeq hsym gEq x) (erRef pNeq pEq (m ^ (L - ℓ)))
  let Fe (ℓ L : ℕ) (hℓ : ℓ ≤ L) (x : Fin (m ^ L) → ℝ) : ℝ≥0∞ := totalSpecificKLENNReal
    (Fin (m ^ (L - ℓ))) (renormDiluted m L ℓ hℓ hm gNeq hsym gEq x) (erRef pNeq pEq (m ^ (L - ℓ)))
  have hFr_am (ℓ L) (hℓ : ℓ ≤ L) : AEStronglyMeasurable (Fr ℓ L hℓ) (P.map (Φ (m ^ L))) := by
    rw [hΦ_map]; exact (hpi.1 ℓ L hℓ).aestronglyMeasurable
  have heq_int (ℓ L) (hℓ : ℓ ≤ L) : ∫ ω, Fr ℓ L hℓ (Φ (m ^ L) ω) ∂P =
      ∫ x, Fr ℓ L hℓ x ∂(Measure.pi fun _ : Fin (m ^ L) ↦ μ) := by
    rw [← hΦ_map (m ^ L), integral_map (hΦ_meas _) (hFr_am ℓ L hℓ)]
  have heq_lint (ℓ L) (hℓ : ℓ ≤ L) : ∫⁻ ω, Fe ℓ L hℓ (Φ (m ^ L) ω) ∂P =
      ∫⁻ x, Fe ℓ L hℓ x ∂(Measure.pi fun _ : Fin (m ^ L) ↦ μ) := by
    have hqEq_nn :=
      integral_nonneg_of_ae ((ae_nonneg_of_Iio_zero μ hμ0).mono fun _ h ↦ hgEq_nn _ h)
    rw [← hΦ_map (m ^ L), lintegral_map' (by
      rw [show Fe ℓ L hℓ = fun x ↦ ENNReal.ofReal (Fr ℓ L hℓ x) from funext fun _ ↦
        totalSpecificKLENNReal_eq_ofReal _ _ _ (erRef_ne_mem_Ioo h_edge_pos _ _)
          (erRef_diag_mem_Ioo _ (by linarith) _)]
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hFr_am ℓ L hℓ).aemeasurable) (hΦ_meas (m ^ L))]
  refine ⟨fun ℓ L hℓ ↦ (integrable_map_measure (hFr_am ℓ L hℓ) (hΦ_meas (m ^ L))).mp
    (by rw [hΦ_map]; exact hpi.1 ℓ L hℓ), fun ℓ ↦ by simpa only [Fr, Φ, heq_int] using hpi.2.1 ℓ,
    by simpa only [Fr, Φ, heq_int] using hpi.2.2.1,
    by simpa only [Fe, Φ, heq_lint] using hpi.2.2.2⟩

end LightTailedTheorem

end Papers.arxiv_2607_12459
