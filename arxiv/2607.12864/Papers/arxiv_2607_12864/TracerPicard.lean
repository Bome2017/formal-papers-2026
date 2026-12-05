module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.TracerContraction

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2607_12864.ClassicalToDuhamel

/-!
# Spatial Muller's Ratchet: Tracer Picard Iteration, Duhamel Shift, and Uniqueness

Global Picard iteration for the linear non-autonomous tracer PDE system, slab truncation and
coordinatewise Duhamel bridges, semigroup shift identity, Gronwall/Picard uniqueness on $(0, T]$,
and polynomial Lipschitz helper bounds (`arXiv:2607.12864`).

## Main declarations

* `norm_le_iSup_of_contOn`, `eq_zero_on_open_of_contOn_ae`, `stronglyMeasurable_of_contOn_pos`:
  pointwise sup-norm, open-set a.e.-zero, and piecewise measurability helpers.
* `tracerReaction_slab_trunc`, `heatSemigroup_duhamel_coord_eq`, `continuousOn_tracer_duhamel`:
  slab truncation, coordinatewise Duhamel bridge, and joint continuity.
* `exists_tracerPicard_limit`, `tracer_duhamel_shift`, `eq_of_tracer_duhamel_on_Ioc`,
  `exists_poly_lipschitz_Icc`: global Picard limit, Duhamel semigroup shift, uniqueness on
  $(0, T]$, and polynomial Lipschitz estimates on `[0, 1]`.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  Section 7.4 and Appendix A.2 (`\label{Paper02_appendix_auxiliary_PDE_results}`).

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

private lemma norm_le_of_continuous_ae {g : ℝ → ℓ¹(ℕ, ℝ)} (hg : Continuous g)
    {B : ℝ} (hB : ∀ᵐ y : ℝ ∂volume, ‖g y‖ ≤ B) (x : ℝ) : ‖g x‖ ≤ B := by
  by_contra hlt; push Not at hlt
  exact ((isOpen_lt continuous_const hg.norm).measure_pos (μ := volume) ⟨x, hlt⟩).ne'
    (measure_mono_null (fun _ hy ↦ not_le.mpr hy) (ae_iff.mp hB))

/-- Pointwise bound on `‖v τ y‖` from continuity on $(0, \infty) \times \mathbb{R}$ and the
uniform spatial $L_\infty$ supremum over $[0, T]$. -/
theorem norm_le_iSup_of_contOn {T : ℝ} {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ))
    (hv_sup : (⨆ σ ∈ Icc (0 : ℝ) T, eLpNorm (v σ) ⊤ volume) < ⊤)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) T) (y : ℝ) :
    ‖v τ y‖ ≤ (⨆ σ ∈ Icc (0 : ℝ) T, eLpNorm (v σ) ⊤ volume).toReal := by
  have hct : Continuous (v τ) :=
    hv_cont.comp_continuous (continuous_const.prodMk continuous_id) fun z ↦ ⟨hτ.1, mem_univ z⟩
  have hle : eLpNorm (v τ) ⊤ volume ≤ ⨆ σ ∈ Icc (0 : ℝ) T, eLpNorm (v σ) ⊤ volume :=
    le_iSup₂_of_le τ (Ioc_subset_Icc_self hτ) le_rfl
  refine norm_le_of_continuous_ae hct
    ((eNorm_ae_le_eLpNormEssSup (v τ) volume).mono fun z hz ↦ ?_) y
  exact ((ENNReal.ofReal_le_iff_le_toReal (hle.trans_lt hv_sup).ne).mp
    (by rwa [← coe_nnNorm (v τ z), ENNReal.ofReal_coe_nnreal, ← eNorm_eq_nnNorm,
      eLpNorm_exponent_top hct.stronglyMeasurable.aestronglyMeasurable])).trans
    (ENNReal.toReal_mono hv_sup.ne hle)

/-- Continuous functions on an open set `U` that vanish `volume`-a.e. vanish everywhere on `U`. -/
theorem eq_zero_on_open_of_contOn_ae {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ U) (hae : ∀ᵐ p ∂(volume.restrict U), φ p = 0) :
    ∀ p ∈ U, φ p = 0 := by
  intro p₀ hp₀; by_contra hne
  let W : Set (ℝ × ℝ) := U ∩ φ ⁻¹' ({0}ᶜ)
  have hpos : 0 < volume W :=
    (hφ.isOpen_inter_preimage hU isOpen_compl_singleton).measure_pos (μ := volume)
      ⟨p₀, show p₀ ∈ W from ⟨hp₀, by simpa using hne⟩⟩
  have hnull : (volume.restrict U) {p : ℝ × ℝ | ¬ φ p = 0} = 0 := ae_iff.mp hae
  rw [Measure.restrict_apply' hU.measurableSet] at hnull
  have hsub : W ⊆ {p : ℝ × ℝ | ¬ φ p = 0} ∩ U := fun p hp ↦ ⟨by simpa using hp.2, hp.1⟩
  exact hpos.ne' (measure_mono_null hsub hnull)

/-- Joint Bochner measurability of a space-time field continuous on $(0, \infty) \times \mathbb{R}$
and equal to a strongly measurable spatial profile `g` for $t \le 0$. -/
theorem stronglyMeasurable_of_contOn_pos {φ : ℝ → ℝ → ℓ¹(ℕ, ℝ)} {g : ℝ → ℓ¹(ℕ, ℝ)}
    (hcont : ContinuousOn (Function.uncurry φ) (Ioi (0 : ℝ) ×ˢ univ))
    (hnonpos : ∀ t ≤ 0, ∀ x : ℝ, φ t x = g x) (hg : StronglyMeasurable g) :
    StronglyMeasurable (Function.uncurry φ) := by
  rw [stronglyMeasurable_lp_one_iff]; intro k; let U : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hm1 : Measurable (U.indicator fun p : ℝ × ℝ ↦ φ p.1 p.2 k) :=
    measurable_indicator_of_continuousOn_isOpen (isOpen_Ioi.prod isOpen_univ)
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_continuousOn hcont)
  have hm2 : Measurable (Uᶜ.indicator fun p : ℝ × ℝ ↦ g p.2 k) :=
    (((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_stronglyMeasurable hg).measurable.comp
      measurable_snd).indicator (isOpen_Ioi.prod isOpen_univ).measurableSet.compl
  rw [show (fun p : ℝ × ℝ ↦ Function.uncurry φ p k) =
      (U.indicator fun p : ℝ × ℝ ↦ φ p.1 p.2 k) + Uᶜ.indicator fun p : ℝ × ℝ ↦ g p.2 k from
    funext fun p ↦ by
      by_cases hp : 0 < p.1
      · have hpU : p ∈ U := ⟨hp, trivial⟩
        rw [Function.uncurry_apply_pair, Pi.add_apply, Set.indicator_of_mem hpU,
          Set.indicator_of_notMem (not_not.mpr hpU), add_zero]
      · have hpU : p ∉ U := fun h ↦ hp h.1
        rw [Function.uncurry_apply_pair, Pi.add_apply, Set.indicator_of_notMem hpU,
          Set.indicator_of_mem (Set.mem_compl hpU), zero_add, hnonpos p.1 (not_lt.mp hp) p.2]]
  exact hm1.add hm2

private lemma setIntegral_pow_div_factorial (Cq C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in Icc (0 : ℝ) t, Cq * (C * ((Cq * τ) ^ k / (k.factorial : ℝ)))) =
      C * ((Cq * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  let gPow : ℝ → ℝ := fun τ ↦ Cq * (C * ((Cq * τ) ^ k / (k.factorial : ℝ)))
  have hgPow : Continuous gPow := by dsimp [gPow]; fun_prop
  have hd (τ : ℝ) : HasDerivAt (fun r ↦ C * ((Cq * r) ^ (k + 1) / ((k + 1).factorial : ℝ)))
      (gPow τ) τ := by
    refine ((((((hasDerivAt_id τ).const_mul Cq).congr_deriv (mul_one Cq)).pow (k + 1)).div_const
      _).const_mul C).congr_deriv ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show (k + 1).factorial = (k + 1) * k.factorial from Nat.factorial_succ k, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]; dsimp [gPow]; field_simp [hk1]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) (hgPow.intervalIntegrable 0 t)]
  simp

private lemma heatSemigroup_tracer_sub_le {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {z : ℝ → ℓ¹(ℕ, ℝ)} (hz_sm : StronglyMeasurable z) (hz1 : ∀ y : ℝ, ‖z y‖ ≤ 1)
    {w₁ w₂ : ℝ → ℓ¹(ℕ, ℝ)} (hw₁_sm : StronglyMeasurable w₁) (hw₂_sm : StronglyMeasurable w₂)
    {B₁ B₂ D : ℝ} (hB₁ : ∀ y : ℝ, ‖w₁ y‖ ≤ B₁) (hB₂ : ∀ y : ℝ, ‖w₂ y‖ ≤ B₂)
    (hD : ∀ y : ℝ, ‖w₁ y - w₂ y‖ ≤ D) (x : ℝ) :
    ‖heatSemigroup m r (fun y ↦ tracerReactionTerm s qPos qNeg μ (z y) (w₁ y)) x -
      heatSemigroup m r (fun y ↦ tracerReactionTerm s qPos qNeg μ (z y) (w₂ y)) x‖ ≤
      polyPairMaxIcc qPos qNeg * D := by
  have hs := hmono.fitness; have hq := hmono.poly; have hμ := Ioo_subset_Icc_self hmono.mu_mem
  let Cq : ℝ := polyPairMaxIcc qPos qNeg; have hCq_pos : 0 < Cq := polyPairMaxIcc_pos hmono
  have hF_bd {w : ℝ → ℓ¹(ℕ, ℝ)} {B : ℝ} (hw : ∀ y, ‖w y‖ ≤ B) (y : ℝ) :
      ‖tracerReactionTerm s qPos qNeg μ (z y) (w y)‖ ≤ Cq * B :=
    (norm_tracerReactionTerm_le hs hq hμ _ _).trans ((mul_comm _ _).trans_le (mul_le_mul
      (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hz1 y⟩) (hw y) (norm_nonneg _) hCq_pos.le))
  have hsub : heatSemigroup m r (fun y ↦ tracerReactionTerm s qPos qNeg μ (z y) (w₁ y)) x -
      heatSemigroup m r (fun y ↦ tracerReactionTerm s qPos qNeg μ (z y) (w₂ y)) x =
      heatSemigroup m r (fun y ↦ tracerReactionTerm s qPos qNeg μ (z y) (w₁ y - w₂ y)) x := by
    rw [heatSemigroup_of_pos hr, heatSemigroup_of_pos hr, heatSemigroup_of_pos hr,
      ← integral_sub
        (integrable_gaussianKernel_smul hm hr
          (stronglyMeasurable_tracerReactionTerm_comp hs hz_sm hw₁_sm).aestronglyMeasurable
          (Eventually.of_forall (hF_bd hB₁)) x)
        (integrable_gaussianKernel_smul hm hr
          (stronglyMeasurable_tracerReactionTerm_comp hs hz_sm hw₂_sm).aestronglyMeasurable
          (Eventually.of_forall (hF_bd hB₂)) x)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      change gaussianKernel m r (x - y) • tracerReactionTerm s qPos qNeg μ (z y) (w₁ y) -
          gaussianKernel m r (x - y) • tracerReactionTerm s qPos qNeg μ (z y) (w₂ y) = _
      rw [← smul_sub, tracerReactionTerm_sub hs])
  rw [hsub]; exact norm_heatSemigroup_le hm hr (Eventually.of_forall (hF_bd hD)) x

/-- Slab truncation of the tracer reaction field on `(0, T] × ℝ`. -/
theorem tracerReaction_slab_trunc {m T : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1)
    {w : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hw_sm : StronglyMeasurable (Function.uncurry w))
    {Bw : ℝ} (hBw_nn : 0 ≤ Bw) (hw_bdd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ y : ℝ, ‖w t y‖ ≤ Bw) :
    let Fw : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦
      {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T}.indicator
        (fun p ↦ tracerReactionTerm s qPos qNeg μ (u p.1 p.2) (w p.1 p.2)) (τ, y)
    StronglyMeasurable (Function.uncurry Fw) ∧
    (∀ τ y : ℝ, ‖Fw τ y‖ ≤ polyPairMaxIcc qPos qNeg * Bw) ∧
    MemLp (Function.uncurry Fw) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      IntegrableOn (fun τ ↦ heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w τ y)) x) (Icc (0 : ℝ) t) volume ∧
      (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w τ y)) x) =
        ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (Fw τ) x := by
  intro Fw
  let Cq : ℝ := polyPairMaxIcc qPos qNeg; have hCq_pos : 0 < Cq := polyPairMaxIcc_pos hmono
  have hFw_sm : StronglyMeasurable (Function.uncurry Fw) :=
    (stronglyMeasurable_tracerReactionTerm_comp hmono.fitness hu_sm hw_sm).indicator
      (measurableSet_Ioc.preimage measurable_fst)
  have hFw_bdd (τ y : ℝ) : ‖Fw τ y‖ ≤ Cq * Bw := by
    by_cases hτ : τ ∈ Ioc (0 : ℝ) T
    · have hm_p : (τ, y) ∈ {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T} := hτ
      rw [show Fw τ y = {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T}.indicator _ (τ, y) from rfl,
        Set.indicator_of_mem hm_p]
      exact (norm_tracerReactionTerm_le hmono.fitness hmono.poly
        (Ioo_subset_Icc_self hmono.mu_mem) _ _).trans ((mul_comm _ _).trans_le (mul_le_mul
          (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm τ hτ.1 y⟩) (hw_bdd τ hτ y)
          (norm_nonneg _) hCq_pos.le))
    · have hm_p : (τ, y) ∉ {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T} := hτ
      rw [show Fw τ y = {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T}.indicator _ (τ, y) from rfl,
        Set.indicator_of_notMem hm_p, norm_zero]; exact mul_nonneg hCq_pos.le hBw_nn
  have hFw_lp : MemLp (Function.uncurry Fw) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) :=
    memLp_top_of_bound hFw_sm.aestronglyMeasurable (Cq * Bw)
      (Eventually.of_forall fun p ↦ hFw_bdd p.1 p.2)
  refine ⟨hFw_sm, hFw_bdd, hFw_lp, fun t ht x ↦ ?_⟩
  have hae : (fun τ ↦ heatSemigroup m (t - τ) (Fw τ) x) =ᵐ[volume.restrict (Icc (0 : ℝ) t)]
      fun τ ↦ heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w τ y)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
    have hm_p (y : ℝ) : (τ, y) ∈ {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T} :=
      ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans ht.2⟩
    congr 1; ext y k; rw [show Fw τ y = {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T}.indicator _ (τ, y)
      from rfl, Set.indicator_of_mem (hm_p y)]
  exact ⟨(integrableOn_heatSemigroup_duhamel hm hFw_sm hFw_lp ht x).congr_fun_ae hae,
    integral_congr_ae hae.symm⟩

/-- Coordinatewise projection of the tracer Duhamel integral on `[a, t]`. -/
theorem heatSemigroup_duhamel_coord_eq {m a t T : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u w : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_norm : ∀ τ > 0, ∀ y : ℝ, ‖u τ y‖ ≤ 1) (hw_sm : StronglyMeasurable (Function.uncurry w))
    {Bw : ℝ} (hBw_nn : 0 ≤ Bw) (hw_bdd : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ y : ℝ, ‖w τ y‖ ≤ Bw)
    (ha : 0 ≤ a) (htT : t ≤ T) (x : ℝ) (k : ℕ) :
    (∫ τ in Icc a t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w τ y)) x) k =
      ∫ τ in Icc a t, heatSemigroupReal m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w τ y) k) x := by
  rcases lt_or_ge t a with hlt | hat
  · have hvol : volume (Icc a t) = 0 := by rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
    simp [Measure.restrict_eq_zero.mpr hvol]
  · obtain ⟨_, hFw_bdd, _, hFw_eq⟩ :=
      tracerReaction_slab_trunc (T := T) hm hmono hu_sm hu_norm hw_sm hBw_nn hw_bdd
    have hint : IntegrableOn (fun τ ↦ heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w τ y)) x) (Icc a t) volume :=
      ((hFw_eq t ⟨ha.trans hat, htT⟩ x).1).mono_set (Icc_subset_Icc_left ha)
    rw [integral_lp_one_apply hint k]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
    have hm_p (y : ℝ) : (τ, y) ∈ {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T} :=
      ⟨lt_of_le_of_ne (ha.trans hτ.1) (Ne.symm hne0), hτ.2.trans htT⟩
    exact heatSemigroup_apply_of_integrable (fun hdt ↦ integrable_gaussianKernel_smul hm hdt
      ((stronglyMeasurable_tracerReactionTerm_comp hmono.fitness hu_sm hw_sm).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        have hb := hFw_bdd τ y; dsimp only at hb; rwa [Set.indicator_of_mem (hm_p y)] at hb) x) k

/-- Joint continuity on $(0, \infty) \times \mathbb{R}$ of any field satisfying the tracer
Duhamel identity. -/
theorem continuousOn_tracer_duhamel {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1)
    {fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf_sm : StronglyMeasurable fStar) (hf_lp : MemLp fStar ⊤ volume)
    {w v : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hw_sm : StronglyMeasurable (Function.uncurry w))
    (hw_bdd : ∀ T > 0, ∃ B ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T, ∀ y : ℝ, ‖w t y‖ ≤ B)
    (hv_eq : ∀ t > 0, ∀ x : ℝ, v t x = heatSemigroup m t fStar x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w τ y)) x) :
    ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ) := fun p hp ↦ by
  have hp0 : 0 < p.1 := hp.1
  let T : ℝ := p.1 + 1; have hT : 0 < T := by linarith
  obtain ⟨B, hB0, hB⟩ := hw_bdd T hT
  obtain ⟨hFw_sm, _, hFw_lp, hFw_eq⟩ :=
    tracerReaction_slab_trunc (T := T) hm hmono hu_sm hu_norm hw_sm hB0 hB
  have hc : ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_heat_duhamel_ell1 hm hT hf_sm hf_lp hFw_sm hFw_lp).congr fun q hq ↦ by
      rw [Function.uncurry_apply_pair, hv_eq q.1 hq.1.1 q.2,
        (hFw_eq q.1 (Ioc_subset_Icc_self hq.1) q.2).2]
  exact ((hc.mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)).continuousAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hp.1, by dsimp [T]; linarith⟩, trivial⟩)).continuousWithinAt

private def tracerPicard (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (u : ℝ → ℝ → ℓ¹(ℕ, ℝ)) (fStar : ℝ → ℓ¹(ℕ, ℝ)) : ℕ → ℝ → ℝ → ℓ¹(ℕ, ℝ)
  | 0, t, x => heatSemigroup m t fStar x
  | n + 1, t, x => heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
      (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y)
        (tracerPicard m s qPos qNeg μ u fStar n τ y)) x

/-- Global existence of the Picard limit solving the tracer Duhamel integral equation. -/
theorem exists_tracerPicard_limit {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1)
    {fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf_sm : StronglyMeasurable fStar) (hf_lp : MemLp fStar ⊤ volume) :
    ∃ uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      StronglyMeasurable (Function.uncurry uStar) ∧
      ContinuousOn (Function.uncurry uStar) (Ioi (0 : ℝ) ×ˢ univ) ∧
      (∀ t ≤ 0, ∀ x : ℝ, uStar t x = fStar x) ∧
      (∀ t > 0, ∀ x : ℝ, ‖uStar t x‖ ≤
        (eLpNorm fStar ⊤ volume).toReal * exp (polyPairMaxIcc qPos qNeg * t)) ∧
      (∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (uStar t) ⊤ volume) < ⊤) ∧
      (∀ t ≥ 0, ∀ x : ℝ, uStar t x = heatSemigroup m t fStar x +
        ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (uStar τ y)) x) ∧
      (∀ k : ℕ, ∀ t ≥ 0, ∀ x : ℝ, uStar t x k = heatSemigroupReal m t (fun y ↦ fStar y k) x +
        ∫ τ in Icc (0 : ℝ) t, heatSemigroupReal m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (uStar τ y) k) x) := by
  let w : ℕ → ℝ → ℝ → ℓ¹(ℕ, ℝ) := tracerPicard m s qPos qNeg μ u fStar
  let Mf : ℝ := (eLpNorm fStar ⊤ volume).toReal; have hMf_nn : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hf_ae := ae_norm_le_eLpNorm_toReal hf_lp
  let Cq : ℝ := polyPairMaxIcc qPos qNeg; have hCq_pos : 0 < Cq := polyPairMaxIcc_pos hmono
  have hw_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) : w n t x = fStar x := by
    cases n with
    | zero => exact heatSemigroup_of_nonpos ht fStar x
    | succ n =>
      have hvol : volume (Icc (0 : ℝ) t) = 0 := by
        rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
      change heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, _ = fStar x
      rw [heatSemigroup_of_nonpos ht, Measure.restrict_eq_zero.mpr hvol, integral_zero_measure,
        add_zero]
  have hslice_zero {r : ℝ} (hr : 0 < r) {z v : ℝ → ℓ¹(ℕ, ℝ)} (hz_sm : StronglyMeasurable z)
      (hz1 : ∀ y, ‖z y‖ ≤ 1) (hv_sm : StronglyMeasurable v) {B : ℝ} (hv_bd : ∀ y, ‖v y‖ ≤ B)
      (x : ℝ) :
      ‖heatSemigroup m r (fun y ↦ tracerReactionTerm s qPos qNeg μ (z y) (v y)) x‖ ≤ Cq * B := by
    have h := heatSemigroup_tracer_sub_le hm hr hmono hz_sm hz1 hv_sm (w₂ := fun _ ↦ 0)
      stronglyMeasurable_const hv_bd (B₂ := 0) (fun _ ↦ by simp) (fun y ↦ by simpa using hv_bd y) x
    have hz : heatSemigroup m r (fun y ↦ tracerReactionTerm s qPos qNeg μ (z y) 0) x = 0 := by
      rw [heatSemigroup_of_pos hr]; simp [tracerReactionTerm_zero_right hmono.fitness]
    rwa [hz, sub_zero] at h
  have hw_sm_bdd (n : ℕ) : StronglyMeasurable (Function.uncurry (w n)) ∧
      ∀ {t : ℝ}, 0 < t → ∀ x : ℝ, ‖w n t x‖ ≤ Mf * exp (Cq * t) := by
    induction n with
    | zero =>
      have hcont0 : ContinuousOn (Function.uncurry (w 0)) (Ioi (0 : ℝ) ×ˢ univ) :=
        continuousOn_tracer_duhamel hm hmono hu_sm hu_norm hf_sm hf_lp (w := fun _ _ ↦ 0)
          stronglyMeasurable_const (fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩) fun t _ x ↦ by
            have hz : (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
                (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) 0) x) = 0 :=
              integral_eq_zero_of_ae
                ((ae_restrict_of_ae (Measure.ae_ne volume t)).mono fun τ hne ↦ by
                  change heatSemigroup m (t - τ)
                    (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) 0) x = 0
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · rw [heatSemigroup_of_pos (sub_pos.mpr hlt)]
                    simp [tracerReactionTerm_zero_right hmono.fitness]
                  · rw [heatSemigroup_of_nonpos (sub_nonpos.mpr hgt.le)]
                    simp [tracerReactionTerm_zero_right hmono.fitness])
            change heatSemigroup m t fStar x = heatSemigroup m t fStar x + _; rw [hz, add_zero]
      exact ⟨stronglyMeasurable_of_contOn_pos hcont0 (fun _ ht x ↦ hw_nonpos 0 ht x) hf_sm,
        fun ht x ↦ (norm_heatSemigroup_le hm ht hf_ae x).trans
          (le_mul_of_one_le_right hMf_nn (one_le_exp (mul_pos hCq_pos ht).le))⟩
    | succ n ih =>
      have hcont := continuousOn_tracer_duhamel hm hmono hu_sm hu_norm hf_sm hf_lp ih.1
        (fun T _ ↦ ⟨Mf * exp (Cq * T), by positivity, fun τ hτ y ↦ (ih.2 hτ.1 y).trans
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hCq_pos.le))
            hMf_nn)⟩) (v := w (n + 1)) (fun _ _ _ ↦ rfl)
      refine ⟨stronglyMeasurable_of_contOn_pos hcont (fun _ ht x ↦ hw_nonpos (n + 1) ht x) hf_sm,
        fun {t} ht x ↦ ?_⟩
      let gMaj : ℝ → ℝ := fun τ ↦ Cq * Mf * exp (Cq * τ)
      have hgMaj_cont : Continuous gMaj := by dsimp [gMaj]; fun_prop
      have h2 : ‖∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (w n τ y)) x‖ ≤
          Mf * exp (Cq * t) - Mf := by
        refine (norm_integral_le_of_norm_le hgMaj_cont.integrableOn_Icc ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (Measure.ae_ne volume 0),
            ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne0 hnet
          have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne0)
          exact (hslice_zero (sub_pos.mpr (lt_of_le_of_ne hτ.2 hnet))
            (hu_sm.comp_measurable (measurable_const.prodMk measurable_id)) (hu_norm τ hτ0)
            (ih.1.comp_measurable (measurable_const.prodMk measurable_id)) (ih.2 hτ0) x).trans_eq
            (by dsimp [gMaj]; ring)
        · have hd (τ : ℝ) : HasDerivAt (fun r ↦ Mf * exp (Cq * r)) (gMaj τ) τ :=
            ((((hasDerivAt_id τ).const_mul Cq).congr_deriv (mul_one Cq)).exp.const_mul
              Mf).congr_deriv (by dsimp [gMaj]; ring)
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
              (hgMaj_cont.intervalIntegrable 0 t)]; simp
      exact (norm_add_le _ _).trans
        ((add_le_add (norm_heatSemigroup_le hm ht hf_ae x) h2).trans_eq (by ring))
  have hw_sm (n : ℕ) := (hw_sm_bdd n).1
  have hw_bdd (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) := (hw_sm_bdd n).2 ht x
  have hw_int (n : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :=
    ((tracerReaction_slab_trunc (T := t) hm hmono hu_sm hu_norm (hw_sm n) (by positivity)
      fun τ hτ y ↦ (hw_bdd n hτ.1 y).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hCq_pos.le)) hMf_nn)).2.2.2
      t ⟨ht.le, le_rfl⟩ x).1
  have hgPow (k : ℕ) : Continuous (fun τ : ℝ ↦ Cq * (Mf * ((Cq * τ) ^ k / (k.factorial : ℝ)))) :=
    by fun_prop
  have hw_diff (n : ℕ) : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      ‖w (n + 1) t x - w n t x‖ ≤ Mf * ((Cq * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    induction n with
    | zero =>
      intro t ht x
      change ‖(heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, _) - heatSemigroup m t fStar x‖ ≤ _
      rw [add_sub_cancel_left]
      refine (norm_integral_le_of_norm_le (hgPow 0).integrableOn_Icc ?_).trans_eq
        (setIntegral_pow_div_factorial Cq Mf 0 ht.le)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0),
        ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne0 hnet
      have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne0)
      simpa using hslice_zero (sub_pos.mpr (lt_of_le_of_ne hτ.2 hnet))
        (hu_sm.comp_measurable (measurable_const.prodMk measurable_id)) (hu_norm τ hτ0)
        ((hw_sm 0).comp_measurable (measurable_const.prodMk measurable_id))
        (fun y ↦ norm_heatSemigroup_le hm hτ0 hf_ae y) x
    | succ n ih =>
      intro t ht x
      change ‖(heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, _) -
        (heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, _)‖ ≤ _
      rw [add_sub_add_left_eq_sub, ← integral_sub (hw_int (n + 1) ht x) (hw_int n ht x)]
      refine (norm_integral_le_of_norm_le (hgPow (n + 1)).integrableOn_Icc ?_).trans_eq
        (setIntegral_pow_div_factorial Cq Mf (n + 1) ht.le)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0),
        ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne0 hnet
      have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne0)
      exact heatSemigroup_tracer_sub_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hnet)) hmono
        (hu_sm.comp_measurable (measurable_const.prodMk measurable_id)) (hu_norm τ hτ0)
        ((hw_sm (n + 1)).comp_measurable (measurable_const.prodMk measurable_id))
        ((hw_sm n).comp_measurable (measurable_const.prodMk measurable_id))
        (hw_bdd (n + 1) hτ0) (hw_bdd n hτ0) (ih hτ0) x
  let dMaj (T : ℝ) (n : ℕ) : ℝ := Mf * ((Cq * max T 0) ^ (n + 1) / ((n + 1).factorial : ℝ))
  have hdMaj_sum (T : ℝ) : Summable (dMaj T) :=
    ((Real.summable_pow_div_factorial (Cq * max T 0)).comp_injective Nat.succ_injective).mul_left Mf
  have hdist_le (T t : ℝ) (htT : t ≤ T) (x : ℝ) (n : ℕ) :
      dist (w n t x) (w (n + 1) t x) ≤ dMaj T n := by
    rw [dist_comm, dist_eq_norm]; rcases le_or_gt t 0 with ht0 | ht_pos
    · rw [hw_nonpos (n + 1) ht0 x, hw_nonpos n ht0 x, sub_self, norm_zero]
      have : 0 ≤ Cq * max T 0 := mul_nonneg hCq_pos.le (le_max_right T 0); dsimp [dMaj]; positivity
    · exact (hw_diff n ht_pos x).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_pos hCq_pos ht_pos).le
          (mul_le_mul_of_nonneg_left (htT.trans (le_max_left T 0)) hCq_pos.le) _)
          (Nat.cast_nonneg _)) hMf_nn)
  let uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t x ↦ limUnder atTop (fun n ↦ w n t x)
  have hconv (t x : ℝ) : Tendsto (fun n ↦ w n t x) atTop (𝓝 (uStar t x)) := by
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable (dMaj t) (hdist_le t t le_rfl x) (hdMaj_sum t))
    dsimp only [uStar]; rwa [hb.limUnder_eq]
  have huStar_sm : StronglyMeasurable (Function.uncurry uStar) :=
    stronglyMeasurable_of_tendsto atTop hw_sm (tendsto_pi_nhds.mpr fun p ↦ hconv p.1 p.2)
  have huStar_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : uStar t x = fStar x :=
    tendsto_nhds_unique (hconv t x)
      ((tendsto_const_nhds (x := fStar x)).congr fun n ↦ (hw_nonpos n ht x).symm)
  have huStar_bdd {t : ℝ} (ht : 0 < t) (x : ℝ) : ‖uStar t x‖ ≤ Mf * exp (Cq * t) :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hconv t x))
      (Eventually.of_forall fun n ↦ hw_bdd n ht x)
  have huStar_duh (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
      uStar t x = heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (uStar τ y)) x := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [huStar_nonpos le_rfl x, heatSemigroup_zero,
        Measure.restrict_eq_zero.mpr (Icc_self (0 : ℝ) ▸ measure_singleton 0),
        integral_zero_measure, add_zero]
    · have huStar_int := ((tracerReaction_slab_trunc (T := t) hm hmono hu_sm hu_norm huStar_sm
        (by positivity) fun τ hτ y ↦ (huStar_bdd hτ.1 y).trans (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hCq_pos.le)) hMf_nn)).2.2.2
        t ⟨ht, le_rfl⟩ x).1
      let tail (n : ℕ) : ℝ := ∑' k : ℕ, dMaj t (n + k)
      have htail_zero : Tendsto tail atTop (𝓝 0) := by
        have heq (n : ℕ) : tail n = (∑' i, dMaj t i) - ∑ i ∈ Finset.range n, dMaj t i := by
          have hsp := (hdMaj_sum t).sum_add_tsum_nat_add n
          have hcomm : (∑' k : ℕ, dMaj t (n + k)) = ∑' k : ℕ, dMaj t (k + n) :=
            tsum_congr fun k ↦ by rw [add_comm]
          dsimp [tail]; linarith
        rw [funext heq, ← sub_self (∑' i, dMaj t i)]
        exact tendsto_const_nhds.sub (hdMaj_sum t).hasSum.tendsto_sum_nat
      have hrhs_lim : Tendsto (fun n ↦ w (n + 1) t x) atTop
          (𝓝 (heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
            (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (uStar τ y)) x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (by simpa using htail_zero.const_mul (t * Cq))
        change ‖(heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, _) -
          (heatSemigroup m t fStar x + ∫ τ in Icc (0 : ℝ) t, _)‖ ≤ t * Cq * tail n
        rw [add_sub_add_left_eq_sub, ← integral_sub (hw_int n ht_pos x) huStar_int]
        refine (norm_integral_le_of_norm_le
          (integrableOn_const (C := Cq * tail n) measure_Icc_lt_top.ne) ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (Measure.ae_ne volume 0),
            ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne0 hnet
          have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne0)
          exact heatSemigroup_tracer_sub_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hnet)) hmono
            (hu_sm.comp_measurable (measurable_const.prodMk measurable_id)) (hu_norm τ hτ0)
            ((hw_sm n).comp_measurable (measurable_const.prodMk measurable_id))
            (huStar_sm.comp_measurable (measurable_const.prodMk measurable_id))
            (hw_bdd n hτ0) (huStar_bdd hτ0) (fun y ↦ by
              rw [← dist_eq_norm]
              exact dist_le_tsum_of_dist_le_of_tendsto (dMaj t) (hdist_le t τ hτ.2 y)
                (hdMaj_sum t) (hconv τ y) n) x
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal ht]; ring
      exact tendsto_nhds_unique ((hconv t x).comp (tendsto_add_atTop_nat 1)) hrhs_lim
  have huStar_cont := continuousOn_tracer_duhamel hm hmono hu_sm hu_norm hf_sm hf_lp huStar_sm
    (fun T _ ↦ ⟨Mf * exp (Cq * T), by positivity, fun τ hτ y ↦ (huStar_bdd hτ.1 y).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hCq_pos.le))
        hMf_nn)⟩) (fun t ht x ↦ huStar_duh t ht.le x)
  have huStar_sup (T : ℝ) (hT : 0 < T) : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (uStar t) ⊤ volume) < ⊤ := by
    refine (iSup₂_le fun t ht ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := Mf * exp (Cq * T)))
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [show uStar 0 = fStar from funext (huStar_nonpos le_rfl),
        ← ENNReal.ofReal_toReal hf_lp.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_right hMf_nn (one_le_exp (mul_pos hCq_pos hT).le))
    · have hmeas : AEStronglyMeasurable (uStar t) volume :=
        (huStar_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      rw [eLpNorm_exponent_top hmeas]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦
        (huStar_bdd ht_pos x).trans (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hCq_pos.le)) hMf_nn))
  refine ⟨uStar, huStar_sm, huStar_cont, fun _ ht x ↦ huStar_nonpos ht x,
    fun _ ht x ↦ huStar_bdd ht x, huStar_sup, huStar_duh, fun k t ht x ↦ ?_⟩
  rw [congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z k) (huStar_duh t ht x), lp.coeFn_add, Pi.add_apply,
    heatSemigroup_apply_of_integrable (fun hpos ↦
      integrable_gaussianKernel_smul hm hpos hf_sm.aestronglyMeasurable hf_ae x) k,
    heatSemigroup_duhamel_coord_eq (T := t + 1) hm hmono hu_sm hu_norm huStar_sm (by positivity)
      (fun τ hτ y ↦ (huStar_bdd hτ.1 y).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hCq_pos.le)) hMf_nn))
      le_rfl (by linarith) x k]

/-- Duhamel semigroup shift identity `v t x = tracerDuhamelOp m s qPos qNeg μ u δ (v δ) v t x`. -/
theorem tracer_duhamel_shift {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1)
    {fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf_sm : StronglyMeasurable fStar) (hf_lp : MemLp fStar ⊤ volume)
    {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hv_sm : StronglyMeasurable (Function.uncurry v))
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ))
    (hv_sup : ∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (v t) ⊤ volume) < ⊤)
    (hv_duh : ∀ t ≥ 0, ∀ x : ℝ, v t x = heatSemigroup m t fStar x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (v τ y)) x)
    {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) (x : ℝ) :
    v t x = tracerDuhamelOp m s qPos qNeg μ u δ (v δ) v t x := by
  have hf_ae := ae_norm_le_eLpNorm_toReal hf_lp; rcases ht.eq_or_lt with rfl | hlt
  · rw [tracerDuhamelOp_apply, sub_self, heatSemigroup_zero,
      Measure.restrict_eq_zero.mpr (Icc_self δ ▸ measure_singleton δ),
      integral_zero_measure, add_zero]
  · let r : ℝ := t - δ; have hr : 0 < r := sub_pos.mpr hlt
    let T : ℝ := t + 1; have hT : 0 < T := by dsimp [T]; linarith
    let Bv : ℝ := (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume).toReal
    have hv_slab_bdd (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) (y : ℝ) : ‖v τ y‖ ≤ Bv :=
      norm_le_iSup_of_contOn hv_cont (hv_sup T hT) hτ y
    obtain ⟨hFw_sm, hFw_bdd, _, hFw_eq⟩ := tracerReaction_slab_trunc (T := T) hm hmono hu_sm
      hu_norm hv_sm ENNReal.toReal_nonneg hv_slab_bdd
    let Fw : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T}.indicator
      (fun p ↦ tracerReactionTerm s qPos qNeg μ (u p.1 p.2) (v p.1 p.2)) (τ, y)
    let Mg : ℝ := polyPairMaxIcc qPos qNeg * Bv; let Mf : ℝ := (eLpNorm fStar ⊤ volume).toReal
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨(hδ.trans hlt).le, by dsimp [T]; linarith⟩
    have hδ_Ioc : δ ∈ Ioc (0 : ℝ) T := ⟨hδ, by dsimp [T]; linarith⟩
    have hae_t : (fun τ ↦ heatSemigroup m (t - τ) (Fw τ) x) =ᵐ[volume.restrict (Icc 0 t)]
        fun τ ↦ heatSemigroup m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (v τ y)) x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
      have hm_p (y : ℝ) : (τ, y) ∈ {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T} :=
        ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans ht_Icc.2⟩
      congr 1; ext y k; rw [show Fw τ y = {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T}.indicator _ (τ, y)
        from rfl, Set.indicator_of_mem (hm_p y)]
    have hint_t := (hFw_eq t ht_Icc x).1
    have hsplit : (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (v τ y)) x) =
        (∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (t - τ) (Fw τ) x) +
          ∫ τ in Icc δ t, heatSemigroup m (t - τ)
            (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (v τ y)) x := by
      have hdisj : Disjoint (Icc (0 : ℝ) δ) (Ioc δ t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
      rw [← Icc_union_Ioc_eq_Icc hδ.le ht,
        setIntegral_union hdisj measurableSet_Ioc
          (hint_t.mono_set (Icc_subset_Icc_right ht))
          (hint_t.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hδ.le))),
        ← integral_Icc_eq_integral_Ioc (x := δ) (y := t)]
      exact congrArg (· + _) (integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht) hae_t.symm))
    let u₁ : ℝ → ℓ¹(ℕ, ℝ) := heatSemigroup m δ fStar
    let u₂ : ℝ → ℓ¹(ℕ, ℝ) := fun y ↦ ∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (δ - τ) (Fw τ) y
    have hvδ_eq (y : ℝ) : v δ y = u₁ y + u₂ y := by
      rw [hv_duh δ hδ.le y, (hFw_eq δ (Ioc_subset_Icc_self hδ_Ioc) y).2]
    have hu₁_sm : StronglyMeasurable u₁ := by
      dsimp only [u₁]; rw [funext (heatSemigroup_of_pos hδ fStar)]
      exact (((measurable_gaussianKernel_pair m).comp
        (measurable_const.prodMk (measurable_fst.sub measurable_snd))).stronglyMeasurable.smul
        (hf_sm.comp_measurable measurable_snd)).integral_prod_right
    have hu₁_bdd : ∀ᵐ y : ℝ ∂volume, ‖u₁ y‖ ≤ Mf :=
      Eventually.of_forall fun y ↦ norm_heatSemigroup_le hm hδ hf_ae y
    have hvδ_cont : Continuous (v δ) := hv_cont.comp_continuous
      (continuous_const.prodMk continuous_id) fun y ↦ ⟨hδ, mem_univ y⟩
    have hu₂_eq : u₂ = fun y ↦ v δ y - u₁ y := funext fun y ↦ eq_sub_of_add_eq' (hvδ_eq y).symm
    have hP_split :
        heatSemigroup m r (v δ) x = heatSemigroup m r u₁ x + heatSemigroup m r u₂ x := by
      rw [show v δ = fun y ↦ u₁ y + u₂ y from funext hvδ_eq,
        heatSemigroup_of_pos hr, heatSemigroup_of_pos hr, heatSemigroup_of_pos hr,
        ← integral_add
          (integrable_gaussianKernel_smul hm hr hu₁_sm.aestronglyMeasurable hu₁_bdd x)
          (integrable_gaussianKernel_smul hm hr
            (hu₂_eq ▸ hvδ_cont.stronglyMeasurable.aestronglyMeasurable.sub
              hu₁_sm.aestronglyMeasurable)
            (hu₁_bdd.mono fun y hy ↦ by
              rw [hu₂_eq]; exact (norm_sub_le _ _).trans (add_le_add (hv_slab_bdd δ hδ_Ioc y) hy))
            x)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ smul_add _ _ _)
    have hP_u₁ : heatSemigroup m r u₁ x = heatSemigroup m t fStar x := by
      have hadd := heatSemigroup_add hm hr.le hδ.le hf_sm.aestronglyMeasurable hf_ae x
      rw [show r + δ = t by dsimp [r]; ring] at hadd; exact hadd.symm
    have hpair_sm :
        StronglyMeasurable (fun p : ℝ × ℝ ↦ heatSemigroup m (δ - p.2) (Fw p.2) p.1) := by
      let Spos : Set (ℝ × ℝ) := {p | 0 < δ - p.2}
      have hSp : MeasurableSet Spos :=
        measurableSet_lt measurable_const (measurable_const.sub measurable_snd)
      have hint_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦
          ∫ z : ℝ, gaussianKernel m (δ - p.2) (p.1 - z) • Fw p.2 z) :=
        ((((measurable_gaussianKernel_pair m).comp
          ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_fst.comp measurable_fst).sub measurable_snd))).stronglyMeasurable).smul
          (hFw_sm.comp_measurable
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).integral_prod_right
      rw [show (fun p : ℝ × ℝ ↦ heatSemigroup m (δ - p.2) (Fw p.2) p.1) =
          Spos.indicator
            (fun p : ℝ × ℝ ↦ ∫ z : ℝ, gaussianKernel m (δ - p.2) (p.1 - z) • Fw p.2 z) +
          Sposᶜ.indicator (fun p : ℝ × ℝ ↦ Fw p.2 p.1) from funext fun p ↦ by
        ext k; by_cases hp : p ∈ Spos
        · rw [Pi.add_apply, lp.coeFn_add, Pi.add_apply, Set.indicator_of_mem hp,
            Set.indicator_of_notMem (not_not.mpr hp), lp.coeFn_zero, Pi.zero_apply, add_zero,
            heatSemigroup_of_pos hp]
        · rw [Pi.add_apply, lp.coeFn_add, Pi.add_apply, Set.indicator_of_notMem hp,
            Set.indicator_of_mem (Set.mem_compl hp), lp.coeFn_zero, Pi.zero_apply, zero_add,
            heatSemigroup_of_nonpos (not_lt.mp hp)]]
      exact (hint_sm.indicator hSp).add
        ((hFw_sm.comp_measurable (measurable_snd.prodMk measurable_fst)).indicator hSp.compl)
    have hP_u₂ : heatSemigroup m r u₂ x =
        ∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (t - τ) (Fw τ) x := by
      let μ₂ : Measure ℝ := volume.restrict (Icc (0 : ℝ) δ)
      let Φ : ℝ × ℝ → ℓ¹(ℕ, ℝ) :=
        fun p ↦ gaussianKernel m r (x - p.1) • heatSemigroup m (δ - p.2) (Fw p.2) p.1
      have hΦ_sm : StronglyMeasurable Φ :=
        (((continuous_gaussianKernel hm hr).comp
          (continuous_const.sub continuous_fst)).stronglyMeasurable).smul hpair_sm
      have hτ_ae : ∀ᵐ τ : ℝ ∂μ₂, τ < δ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne _ δ)] with τ hτ hne
        exact lt_of_le_of_ne hτ.2 hne
      have hmset : MeasurableSet {p : ℝ × ℝ | ‖Φ p‖ ≤ gaussianKernel m r (x - p.1) * Mg} :=
        measurableSet_le hΦ_sm.norm.measurable (((continuous_gaussianKernel hm hr).comp
          (continuous_const.sub continuous_fst)).measurable.mul measurable_const)
      have hΦ_int : Integrable Φ (volume.prod μ₂) :=
        ((integrable_gaussianKernel_sub hm hr x).mul_prod
          (integrableOn_const (C := Mg) measure_Icc_lt_top.ne)).mono' hΦ_sm.aestronglyMeasurable
          ((Measure.ae_prod_iff_ae_ae hmset).mpr (Eventually.of_forall fun y ↦
            hτ_ae.mono fun τ hτ_lt ↦ by
              dsimp [Φ]; rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_left
                (norm_heatSemigroup_le hm (sub_pos.mpr hτ_lt)
                  (Eventually.of_forall (hFw_bdd τ)) y) (gaussianKernel_nonneg _ _ _)))
      rw [heatSemigroup_of_pos hr, show (∫ y : ℝ, gaussianKernel m r (x - y) • u₂ y) =
        ∫ y : ℝ, ∫ τ, Φ (y, τ) ∂μ₂ from integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp [u₂, Φ, μ₂]; rw [← integral_smul]), integral_integral_swap hΦ_int]
      refine integral_congr_ae (hτ_ae.mono fun τ hτ_lt ↦ ?_)
      have hadd := heatSemigroup_add hm hr.le (sub_pos.mpr hτ_lt).le
        (hFw_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall (hFw_bdd τ)) x
      rw [show r + (δ - τ) = t - τ by dsimp [r]; ring] at hadd
      exact (heatSemigroup_of_pos hr (heatSemigroup m (δ - τ) (Fw τ)) x).symm.trans hadd.symm
    rw [tracerDuhamelOp_apply, hv_duh t ht_Icc.1 x, hsplit, hP_split, hP_u₁, hP_u₂, add_assoc]

/-- Uniqueness of bounded Duhamel tracer solutions on `(0, T] × ℝ` via Picard iteration. -/
theorem eq_of_tracer_duhamel_on_Ioc {m T : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_sm : StronglyMeasurable (Function.uncurry u))
    (hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1)
    {fStar : ℝ → ℓ¹(ℕ, ℝ)} {v₁ v₂ : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv₁_sm : StronglyMeasurable (Function.uncurry v₁))
    (hv₂_sm : StronglyMeasurable (Function.uncurry v₂))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hv₁_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖v₁ t x‖ ≤ B)
    (hv₂_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖v₂ t x‖ ≤ B)
    (hv₁_duh : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, v₁ t x = heatSemigroup m t fStar x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (v₁ τ y)) x)
    (hv₂_duh : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, v₂ t x = heatSemigroup m t fStar x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (v₂ τ y)) x)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) (x : ℝ) : v₁ t x = v₂ t x := by
  let Cq : ℝ := polyPairMaxIcc qPos qNeg
  have hint₁ := (tracerReaction_slab_trunc (T := T) hm hmono hu_sm hu_norm hv₁_sm hB0 hv₁_bd).2.2.2
  have hint₂ := (tracerReaction_slab_trunc (T := T) hm hmono hu_sm hu_norm hv₂_sm hB0 hv₂_bd).2.2.2
  have hiter (n : ℕ) : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ y : ℝ,
      ‖v₁ τ y - v₂ τ y‖ ≤ (2 * B) * ((Cq * τ) ^ n / (n.factorial : ℝ)) := by
    induction n with
    | zero =>
      intro τ hτ y; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hv₁_bd τ hτ y) (hv₂_bd τ hτ y)).trans_eq (by ring))
    | succ n ih =>
      intro τ hτ y
      rw [hv₁_duh τ hτ y, hv₂_duh τ hτ y, add_sub_add_left_eq_sub, ← integral_sub
        (hint₁ τ (Ioc_subset_Icc_self hτ) y).1 (hint₂ τ (Ioc_subset_Icc_self hτ) y).1]
      have hgM : Continuous (fun r : ℝ ↦ Cq * ((2 * B) * ((Cq * r) ^ n / (n.factorial : ℝ)))) :=
        by fun_prop
      refine (norm_integral_le_of_norm_le hgM.integrableOn_Icc ?_).trans_eq
        (setIntegral_pow_div_factorial Cq (2 * B) n hτ.1.le)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0),
        ae_restrict_of_ae (Measure.ae_ne volume τ)] with r hr hne0 hneτ
      have hr_Ioc : r ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hr.1 (Ne.symm hne0), hr.2.trans hτ.2⟩
      exact heatSemigroup_tracer_sub_le hm (sub_pos.mpr (lt_of_le_of_ne hr.2 hneτ)) hmono
        (hu_sm.comp_measurable (measurable_const.prodMk measurable_id)) (hu_norm r hr_Ioc.1)
        (hv₁_sm.comp_measurable (measurable_const.prodMk measurable_id))
        (hv₂_sm.comp_measurable (measurable_const.prodMk measurable_id))
        (hv₁_bd r hr_Ioc) (hv₂_bd r hr_Ioc) (ih r hr_Ioc) y
  have hlim : Tendsto (fun n : ℕ ↦ (2 * B) * ((Cq * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (Cq * t)).tendsto_atTop_zero.const_mul (2 * B)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    tendsto_const_nhds hlim (Eventually.of_forall fun n ↦ hiter n t ht x)))

/-- Global Lipschitz constant on `[0, 1]` for any `Polynomial ℝ`. -/
theorem exists_poly_lipschitz_Icc (P : Polynomial ℝ) :
    ∃ L > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |P.eval a - P.eval b| ≤ L * |a - b| := by
  have hpow (i : ℕ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      |a ^ i - b ^ i| ≤ (i : ℝ) * |a - b| := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, show a ^ j * a - b ^ j * b = a ^ j * (a - b) + (a ^ j - b ^ j) * b by
        ring]
      have haj : |a ^ j| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg ha.1 j)]; exact pow_le_one₀ ha.1 ha.2
      have hbj : |b| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
      have h1 : |a ^ j * (a - b)| ≤ |a - b| := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_right haj (abs_nonneg _)).trans_eq (one_mul _)
      have h2 : |(a ^ j - b ^ j) * b| ≤ (j : ℝ) * |a - b| := by
        rw [abs_mul]; exact (mul_le_mul ih hbj (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by push_cast; ring))
  let L : ℝ := (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (i : ℝ)) + 1
  refine ⟨L, by dsimp [L]; positivity, fun a ha b hb ↦ ?_⟩
  rw [P.eval_eq_sum_range, P.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs
    (fun i ↦ P.coeff i * a ^ i - P.coeff i * b ^ i) (Finset.range (P.natDegree + 1))).trans
    (Finset.sum_le_sum (g := fun i ↦ |P.coeff i| * (↑i * |a - b|)) fun i _ ↦ ?_)).trans ?_
  · rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hpow i ha hb) (abs_nonneg _)
  · simp_rw [← mul_assoc, ← Finset.sum_mul]; dsimp [L]; nlinarith [abs_nonneg (a - b)]

end Papers.arxiv_2607_12864
