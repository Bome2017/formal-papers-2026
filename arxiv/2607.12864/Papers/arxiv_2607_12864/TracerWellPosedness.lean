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

public import Papers.arxiv_2607_12864.FeynmanKac
public import Papers.arxiv_2607_12864.TracerPicard

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Muller's Ratchet: Tracer Dynamics Well-Posedness and Feynman–Kac Formula

Global well-posedness, $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ parabolic
regularity, comparison $0 \le u^*_k(T, x) \le u_k(T, x)$ with the total population density,
uniqueness on $(0, \infty) \times \mathbb{R}$, and Brownian Feynman–Kac representation for the
linear non-autonomous tracer dynamics PDE system (`arXiv:2607.12864`).

## Main declarations

* `IsContinuousTracerSolution`, `existsUnique_continuousTracerSolution`,
  `continuousTracerSolution`, `eq_continuousTracerSolution_on_pos`: global existence, uniqueness,
  $\mathscr{C}^{1,2}$ regularity, classical PDE, and comparison $0 \le u^*_k \le u_k$
  (`Proposition 7.12`).
* `feynman_kac_tracer`: coordinatewise Feynman–Kac representation of $u^*_k(T, x)$ (`Lemma 7.13`).

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  `\label{Paper02_basic_properties_linear_parabolic_pdes_tracer}`,
  `\label{Paper02_mild_formulation_labelled_particles}`,
  `\label{Paper02_simple_inequality_comparing_labelled_original_system_PDEs}`,
  `\label{Paper02_feynman_kac_lemma_labelled_population}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

private lemma tracer_contDiff_and_pde {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f)
    (hf_sm : StronglyMeasurable fStar) (hf_lp : MemLp fStar ⊤ volume)
    {uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (huStar_sm : StronglyMeasurable (Function.uncurry uStar))
    (huStar_cont : ContinuousOn (Function.uncurry uStar) (Ioi (0 : ℝ) ×ˢ univ))
    (huStar_bdd : ∀ T > 0, ∃ B ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖uStar t x‖ ≤ B)
    (huStar_sup : ∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (uStar t) ⊤ volume) < ⊤)
    (huStar_duh : ∀ t ≥ 0, ∀ x : ℝ, uStar t x = heatSemigroup m t fStar x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ
          (continuousMildSolution m s qPos qNeg μ f τ y) (uStar τ y)) x) (k : ℕ) :
    let u := continuousMildSolution m s qPos qNeg μ f
    IsContDiffTimeOneSpaceTwo (fun t x ↦ uStar t x k) ∧
      ∀ t > 0, ∀ x : ℝ, deriv (fun τ ↦ uStar τ x k) t =
        (m / 2) * deriv (deriv (fun y ↦ uStar t y k)) x +
          tracerReactionTerm s qPos qNeg μ (u t x) (uStar t x) k := by
  intro u; have hs := hmono.fitness; have hq := hmono.poly
  have hμ := Ioo_subset_Icc_self hmono.mu_mem
  have hu_sm := (continuousMildSolution_isMildSolution hm hs hq hμ hf.initial).stronglyMeasurable
  have hu_cont := continuousMildSolution_continuousOn hm hs hq hμ hf.initial
  have hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1 :=
    fun _ ht y ↦ continuousMildSolution_norm_le_one hm hmono hf ht y
  let Cq : ℝ := polyPairMaxIcc qPos qNeg; have hCq_pos : 0 < Cq := polyPairMaxIcc_pos hmono
  let g : ℝ → ℝ → ℝ := fun t x ↦ tracerReactionTerm s qPos qNeg μ (u t x) (uStar t x) k
  have hg_cont : ContinuousOn (Function.uncurry g) (Ioi (0 : ℝ) ×ˢ univ) := by
    have hkc (j : ℕ) : ContinuousOn (fun p : ℝ × ℝ ↦ uStar p.1 p.2 j) (Ioi (0 : ℝ) ×ˢ univ) :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j).continuous.comp_continuousOn huStar_cont
    have hshift : ContinuousOn (fun p : ℝ × ℝ ↦
        if 1 ≤ k then s (k - 1) * μ * uStar p.1 p.2 (k - 1) else 0) (Ioi (0 : ℝ) ×ˢ univ) := by
      split_ifs; · exact continuousOn_const.mul (hkc (k - 1))
      · exact continuousOn_const
    exact (((qPos.continuous.comp_continuousOn hu_cont.norm).mul
      (((continuousOn_const (c := s k * (1 - μ))).mul (hkc k)).add hshift)).sub
      ((qNeg.continuous.comp_continuousOn hu_cont.norm).mul (hkc k))).congr fun p _ ↦ by
        simp [Function.uncurry, g, u, tracerReactionTerm_apply hs, tracerReactionTermCoord_def]
  have hshift_coord : ∀ δ > 0, ∀ t > δ, ∀ x : ℝ, uStar t x k =
      heatSemigroupReal m (t - δ) (fun y ↦ uStar δ y k) x +
        ∫ τ in Icc δ t, heatSemigroupReal m (t - τ) (g τ) x := by
    intro δ hδ t ht x; obtain ⟨B, hB0, hB⟩ := huStar_bdd (t + 1) (by linarith)
    have hct_δ : Continuous (uStar δ) :=
      huStar_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hδ, mem_univ y⟩
    rw [congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z k) (tracer_duhamel_shift hm hmono hu_sm hu_norm hf_sm hf_lp
      huStar_sm huStar_cont huStar_sup huStar_duh hδ ht.le x), tracerDuhamelOp_apply, lp.coeFn_add,
      Pi.add_apply, heatSemigroup_apply_of_integrable (fun hdt ↦ integrable_gaussianKernel_smul hm
        hdt hct_δ.stronglyMeasurable.aestronglyMeasurable
        (Eventually.of_forall (hB δ ⟨hδ, by linarith⟩)) x) k,
      heatSemigroup_duhamel_coord_eq (T := t + 1) hm hmono hu_sm hu_norm huStar_sm hB0 hB hδ.le
        (by linarith) x k]
  refine isContDiffTimeOneSpaceTwo_and_pde_of_duhamel_holder hm ?_ hg_cont ?_ ?_ hshift_coord
  · intro δ hδ; obtain ⟨B, hB0, hB⟩ := huStar_bdd δ hδ
    exact ⟨B, hB0, fun x ↦ (abs_apply_le_norm_lp_one _ k).trans (hB δ ⟨hδ, le_rfl⟩ x),
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_continuousOn huStar_cont).comp_continuous
        (continuous_const.prodMk continuous_id) fun y ↦ ⟨hδ, mem_univ y⟩⟩
  · intro δ hδ T hT; obtain ⟨B, hB0, hB⟩ := huStar_bdd T (hδ.trans hT)
    refine ⟨Cq * B, mul_nonneg hCq_pos.le hB0, fun t ht x ↦ (abs_apply_le_norm_lp_one _ k).trans ?_⟩
    exact (norm_tracerReactionTerm_le hs hq hμ _ _).trans ((mul_comm _ _).trans_le (mul_le_mul
      (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm t (hδ.trans_le ht.1) x⟩)
      (hB t ⟨hδ.trans_le ht.1, ht.2⟩ x) (norm_nonneg _) hCq_pos.le))
  · intro δ hδ T hT; obtain ⟨B, hB0, hB⟩ := huStar_bdd T (hδ.trans hT)
    obtain ⟨hFw_sm, _, hFw_lp, hFw_eq⟩ :=
      tracerReaction_slab_trunc (T := T) hm hmono hu_sm hu_norm huStar_sm hB0 hB
    obtain ⟨C₁, hC₁, hhol₁⟩ := heat_holder_ell1 hm (hδ.trans hT) hf_sm hf_lp hFw_sm hFw_lp ⟨hδ, hT⟩
    obtain ⟨C₂, hC₂, hhol₂⟩ :=
      continuousMildSolution_holder_on_slab hm hs hq hμ hf.initial (hδ.trans hT) ⟨hδ, hT⟩
    obtain ⟨L₁, hL₁, hLip₁⟩ := exists_poly_lipschitz_Icc qPos
    obtain ⟨L₂, hL₂, hLip₂⟩ := exists_poly_lipschitz_Icc qNeg
    refine ⟨Cq * C₁ + B * (L₁ + L₂) * C₂, by positivity, fun t₁ ht₁ t₂ ht₂ x₁ x₂ ↦ ?_⟩
    have hu1 := hu_norm t₁ (hδ.trans_le ht₁.1) x₁; have hu2 := hu_norm t₂ (hδ.trans_le ht₂.1) x₂
    have hduStar : ‖uStar t₁ x₁ - uStar t₂ x₂‖ ≤ C₁ * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) := by
      rw [huStar_duh t₁ (hδ.trans_le ht₁.1).le x₁, huStar_duh t₂ (hδ.trans_le ht₂.1).le x₂,
        (hFw_eq t₁ ⟨(hδ.trans_le ht₁.1).le, ht₁.2⟩ x₁).2,
        (hFw_eq t₂ ⟨(hδ.trans_le ht₂.1).le, ht₂.2⟩ x₂).2]; exact hhol₁ t₁ ht₁ t₂ ht₂ x₁ x₂
    have hdn : |‖u t₁ x₁‖ - ‖u t₂ x₂‖| ≤ C₂ * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) :=
      (abs_norm_sub_norm_le _ _).trans (hhol₂ t₁ ht₁ t₂ ht₂ x₁ x₂)
    refine ((abs_apply_le_norm_lp_one _ k).trans
      (norm_tracerReactionTerm_pair_sub_le hs hq hμ _ _ _ _)).trans ?_
    have hp1 := mul_le_mul (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu1⟩) hduStar
      (norm_nonneg _) hCq_pos.le
    have hqLip : |qPos.eval ‖u t₁ x₁‖ - qPos.eval ‖u t₂ x₂‖| +
        |qNeg.eval ‖u t₁ x₁‖ - qNeg.eval ‖u t₂ x₂‖| ≤
        (L₁ + L₂) * (C₂ * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2))) :=
      (add_le_add (hLip₁ _ ⟨norm_nonneg _, hu1⟩ _ ⟨norm_nonneg _, hu2⟩)
        (hLip₂ _ ⟨norm_nonneg _, hu1⟩ _ ⟨norm_nonneg _, hu2⟩)).trans
        ((add_mul L₁ L₂ _).symm.trans_le (mul_le_mul_of_nonneg_left hdn (by positivity)))
    have hp2 := mul_le_mul (hB t₂ ⟨hδ.trans_le ht₂.1, ht₂.2⟩ x₂) hqLip
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) hB0
    linarith

private lemma tracer_tendsto_init_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {u : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1)
    {fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf_sm : StronglyMeasurable fStar) (hf_lp : MemLp fStar ⊤ volume)
    {uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ)} {B : ℝ} (_ : 0 ≤ B)
    (hB : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y : ℝ, ‖uStar t y‖ ≤ B)
    (hcoord : ∀ k : ℕ, ∀ t ≥ 0, ∀ x : ℝ, uStar t x k = heatSemigroupReal m t (fun y ↦ fStar y k) x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroupReal m (t - τ)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (uStar τ y) k) x)
    {k : ℕ} {x : ℝ} (hx : ContinuousAt (fun y ↦ fStar y k) x) :
    Tendsto (fun t : ℝ ↦ uStar t x k) (𝓝[>] 0) (𝓝 (fStar x k)) := by
  let Mg : ℝ := polyPairMaxIcc qPos qNeg * B
  have h1 := (tendsto_heatSemigroupReal_nhdsWithin_zero hm
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_stronglyMeasurable
      hf_sm).aestronglyMeasurable
    ((ae_norm_le_eLpNorm_toReal hf_lp).mono fun y hy ↦
      (abs_apply_le_norm_lp_one (fStar y) k).trans hy) hx).comp
    (tendsto_id.prodMk tendsto_const_nhds)
  have h2 : Tendsto (fun t : ℝ ↦ ∫ τ in Icc (0 : ℝ) t, heatSemigroupReal m (t - τ)
      (fun y ↦ tracerReactionTerm s qPos qNeg μ (u τ y) (uStar τ y) k) x) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t * Mg) ?_ (by simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ))).tendsto).mul_const Mg)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C := Mg) measure_Icc_lt_top.ne) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0),
        ae_restrict_of_ae (Measure.ae_ne volume t)] with τ hτ hne0 hnet
      have hτ_Ioc : τ ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans ht.2.le⟩
      rw [Real.norm_eq_abs]; refine abs_heatSemigroupReal_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2
        hnet)) (Eventually.of_forall fun y ↦ (abs_apply_le_norm_lp_one _ k).trans ?_) x
      exact (norm_tracerReactionTerm_le hmono.fitness hmono.poly (Ioo_subset_Icc_self hmono.mu_mem)
        _ _).trans ((mul_comm _ _).trans_le (mul_le_mul
        (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm τ hτ_Ioc.1 y⟩) (hB τ hτ_Ioc y)
        (norm_nonneg _) (polyPairMaxIcc_pos hmono).le))
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1.le]
  have hsum := h1.add h2; rw [add_zero] at hsum
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hcoord k t ht.out.le x).symm)

private lemma fk_coord_split {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f g₀ : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) (hg₀_lp : MemLp g₀ ⊤ volume)
    (hg₀_cont : ∃ N : Set ℝ, volume N = 0 ∧ ∀ x ∈ univ \ N, ContinuousAt g₀ x)
    {w : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hw_cont : ContinuousOn (Function.uncurry w) (Ioi (0 : ℝ) ×ˢ univ))
    (hw_cd : ∀ k : ℕ, IsContDiffTimeOneSpaceTwo (fun t x ↦ w t x k))
    (hw_bdd : ∀ T > 0, ∃ M ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖w t x‖ ≤ M)
    (hw_pde : ∀ k : ℕ, ∀ t > 0, ∀ x : ℝ, deriv (fun τ ↦ w τ x k) t =
      (m / 2) * deriv (deriv (fun y ↦ w t y k)) x +
        tracerReactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f t x) (w t x) k)
    (hw_zero : ∀ x : ℝ, w 0 x = g₀ x)
    (hw_init : ∀ k : ℕ, ∀ x : ℝ, ContinuousAt (fun y ↦ g₀ y k) x →
      Tendsto (fun t ↦ w t x k) (𝓝[>] 0) (𝓝 (g₀ x k)))
    (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    let u := continuousMildSolution m s qPos qNeg μ f
    let Φ₁ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ g₀ (brownianCoord T ω) k *
      exp (∫ t in Icc (0 : ℝ) T, (s k * (1 - μ) * qPos.eval ‖u (T - t) (brownianCoord t ω)‖ -
        qNeg.eval ‖u (T - t) (brownianCoord t ω)‖))
    let Φ₂ : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ∫ t in Icc (0 : ℝ) T,
      (s (k - 1) * μ * w (T - t) (brownianCoord t ω) (k - 1) *
          qPos.eval ‖u (T - t) (brownianCoord t ω)‖) *
        exp (∫ τ in Icc (0 : ℝ) t, (s k * (1 - μ) * qPos.eval ‖u (T - τ) (brownianCoord τ ω)‖ -
          qNeg.eval ‖u (T - τ) (brownianCoord τ ω)‖))
    Integrable Φ₁ (brownianMeasure m x) ∧ Integrable Φ₂ (brownianMeasure m x) ∧
      (∀ ω : C(ℝ≥0, ℝ), IntegrableOn (fun t ↦
        (s (k - 1) * μ * w (T - t) (brownianCoord t ω) (k - 1) *
            qPos.eval ‖u (T - t) (brownianCoord t ω)‖) *
          exp (∫ τ in Icc (0 : ℝ) t, (s k * (1 - μ) * qPos.eval ‖u (T - τ) (brownianCoord τ ω)‖ -
            qNeg.eval ‖u (T - τ) (brownianCoord τ ω)‖))) (Icc (0 : ℝ) T) volume) ∧
      w T x k = (∫ ω, Φ₁ ω ∂brownianMeasure m x) +
        if 1 ≤ k then ∫ ω, Φ₂ ω ∂brownianMeasure m x else 0 := by
  intro u Φ₁ Φ₂; have hs := hmono.fitness; have hq := hmono.poly
  have hμ := Ioo_subset_Icc_self hmono.mu_mem
  have hu_cont := continuousMildSolution_continuousOn hm hs hq hμ hf.initial
  have hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1 :=
    fun _ ht y ↦ continuousMildSolution_norm_le_one hm hmono hf ht y
  let Cq : ℝ := polyPairMaxIcc qPos qNeg; have hCq_pos : 0 < Cq := polyPairMaxIcc_pos hmono
  let G : ℝ → ℝ → ℝ := fun t y ↦ s k * (1 - μ) * qPos.eval ‖u t y‖ - qNeg.eval ‖u t y‖
  let F₂ : ℝ → ℝ → ℝ := fun t y ↦ s (k - 1) * μ * w t y (k - 1) * qPos.eval ‖u t y‖
  let H : ℝ → ℝ → ℝ := fun t y ↦ if 1 ≤ k then F₂ t y else 0
  have hG_cont : ContinuousOn (Function.uncurry G) (Ioi (0 : ℝ) ×ˢ univ) :=
    (continuousOn_const.mul (qPos.continuous.comp_continuousOn hu_cont.norm)).sub
      (qNeg.continuous.comp_continuousOn hu_cont.norm)
  have hF₂_cont : ContinuousOn (Function.uncurry F₂) (Ioi (0 : ℝ) ×ˢ univ) :=
    (continuousOn_const.mul ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 (k - 1)).continuous.comp_continuousOn
      hw_cont)).mul (qPos.continuous.comp_continuousOn hu_cont.norm)
  have hH_cont : ContinuousOn (Function.uncurry H) (Ioi (0 : ℝ) ×ˢ univ) := by
    dsimp only [Function.uncurry, H]; split_ifs; · exact hF₂_cont
    · exact continuousOn_const
  have hG_bd {t : ℝ} (ht : 0 < t) (y : ℝ) : |G t y| ≤ Cq := by
    have hqp := hq.eval_nonneg_pos ‖u t y‖ (norm_nonneg _)
    have hqn := hq.eval_nonneg_neg ‖u t y‖ (norm_nonneg _)
    have hc1 : |s k * (1 - μ)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hs.nonneg k) (sub_nonneg.mpr hμ.2))]
      nlinarith [hs.nonneg k, hs.le_one k, hμ.1, hμ.2]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hqp, abs_of_nonneg hqn]
    exact (add_le_add ((mul_le_mul_of_nonneg_right hc1 hqp).trans_eq (one_mul _)) le_rfl).trans
      (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm t ht y⟩)
  have hF₂_bd {S : ℝ} {Bw : ℝ} (hBw : ∀ t ∈ Ioc (0 : ℝ) S, ∀ y : ℝ, ‖w t y‖ ≤ Bw)
      {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) S) (y : ℝ) : |F₂ t y| ≤ Bw * Cq := by
    have hqp := hq.eval_nonneg_pos ‖u t y‖ (norm_nonneg _)
    have hqp_le : qPos.eval ‖u t y‖ ≤ Cq :=
      (le_add_of_nonneg_right (hq.eval_nonneg_neg ‖u t y‖ (norm_nonneg _))).trans
        (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm t ht.1 y⟩)
    have hc1 : |s (k - 1) * μ| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (hs.nonneg _) hμ.1)]
      nlinarith [hs.nonneg (k - 1), hs.le_one (k - 1), hμ.1, hμ.2]
    change |s (k - 1) * μ * w t y (k - 1) * qPos.eval ‖u t y‖| ≤ Bw * Cq
    rw [abs_mul, abs_mul, abs_of_nonneg hqp]
    exact (mul_le_mul ((mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)).trans_eq (one_mul _))
      hqp_le hqp (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((abs_apply_le_norm_lp_one _ _).trans (hBw t ht y)) hCq_pos.le)
  have hGH_bdd (S : ℝ) (hS : 0 < S) :
      ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) S, ∀ y : ℝ, |G t y| ≤ M ∧ |H t y| ≤ M := by
    obtain ⟨Bw, hBw0, hBw⟩ := hw_bdd S hS
    refine ⟨max Cq (Bw * Cq), fun t ht y ↦ ⟨(hG_bd ht.1 y).trans (le_max_left _ _),
      le_trans ?_ (le_max_right _ _)⟩⟩
    dsimp only [H]; split_ifs; · exact hF₂_bd hBw ht y
    · rw [abs_zero]; positivity
  obtain ⟨N, hN, hNc⟩ := hg₀_cont
  have hfk := feynman_kac_formula hm hG_cont hH_cont hGH_bdd
    (memLp_top_of_bound ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_aestronglyMeasurable
      hg₀_lp.aestronglyMeasurable) (eLpNorm g₀ ⊤ volume).toReal
      ((ae_norm_le_eLpNorm_toReal hg₀_lp).mono fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact (abs_apply_le_norm_lp_one _ k).trans hy))
    ⟨N, hN, fun y hy ↦ ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.continuousAt).comp
      (hNc y hy)⟩
    (hw_cd k) (fun S hS ↦ let ⟨M, _, hM⟩ := hw_bdd S hS;
      ⟨M, fun t ht y ↦ (abs_apply_le_norm_lp_one _ k).trans (hM t ht y)⟩)
    (fun t ht y ↦ by
      rw [hw_pde k t ht y, tracerReactionTerm_apply hs, tracerReactionTermCoord_def]
      dsimp only [G, H, F₂]; split_ifs <;> ring)
    (funext fun y ↦ congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z k) (hw_zero y)) (hw_init k) hT ⟨hT, le_rfl⟩ x
  let U : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hpair_m : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ ↦ brownianCoord p.2 p.1) :=
    (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable
  let Gm : C(ℝ≥0, ℝ) → ℝ → ℝ := fun ω τ ↦
    U.indicator (Function.uncurry G) (T - τ, brownianCoord τ ω)
  have hGm_m : Measurable (Function.uncurry Gm) :=
    (measurable_indicator_of_continuousOn_isOpen hU_open hG_cont).comp
      ((measurable_const.sub measurable_snd).prodMk hpair_m)
  have hintG_m : Measurable (fun q : C(ℝ≥0, ℝ) × ℝ ↦ ∫ τ in Icc (0 : ℝ) q.2, Gm q.1 τ) :=
    measurable_setIntegral_Icc measurable_const measurable_snd
      (hGm_m.comp (measurable_fst.fst.prodMk measurable_snd))
  have hintG_eq (ω : C(ℝ≥0, ℝ)) {t : ℝ} (ht : t ≤ T) :
      (∫ τ in Icc (0 : ℝ) t, G (T - τ) (brownianCoord τ ω)) = ∫ τ in Icc (0 : ℝ) t, Gm ω τ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume T)] with τ hτ hneT
    have hmU : (T - τ, brownianCoord τ ω) ∈ U :=
      ⟨sub_pos.mpr (lt_of_le_of_ne (hτ.2.trans ht) hneT), trivial⟩
    exact (Set.indicator_of_mem hmU (Function.uncurry G)).symm
  have hintG_bd (ω : C(ℝ≥0, ℝ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      |∫ τ in Icc (0 : ℝ) t, G (T - τ) (brownianCoord τ ω)| ≤ Cq * T := by
    rw [← Real.norm_eq_abs]; refine (norm_integral_le_of_norm_le
      (integrableOn_const (C := Cq) measure_Icc_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume T)] with τ hτ hneT
      rw [Real.norm_eq_abs]; exact hG_bd (sub_pos.mpr (lt_of_le_of_ne (hτ.2.trans ht.2) hneT)) _
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 hCq_pos.le).trans_eq (mul_comm _ _)
  have hΦ₁_int : Integrable Φ₁ (brownianMeasure m x) := by
    have hg_m : AEStronglyMeasurable (fun ω ↦ g₀ (brownianCoord T ω) k) (brownianMeasure m x) := by
      rcases hT.eq_or_lt with rfl | hT_pos
      · exact aestronglyMeasurable_const.congr ((brownianCoord_zero_ae m x).mono fun ω hω ↦
          congrArg (fun y ↦ g₀ y k) hω.symm)
      · exact (((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_aestronglyMeasurable
          hg₀_lp.aestronglyMeasurable).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_brownianCoord hm hT_pos x))
    have he_m : Measurable (fun ω ↦ exp (∫ τ in Icc (0 : ℝ) T, G (T - τ) (brownianCoord τ ω))) := by
      rw [show (fun ω ↦ exp (∫ τ in Icc (0 : ℝ) T, G (T - τ) (brownianCoord τ ω))) =
          fun ω ↦ exp (∫ τ in Icc (0 : ℝ) T, Gm ω τ) from funext fun ω ↦
            congrArg exp (hintG_eq ω le_rfl)]
      exact (hintG_m.comp (measurable_id.prodMk measurable_const)).exp
    have hbd : ∀ᵐ ω ∂brownianMeasure m x, |g₀ (brownianCoord T ω) k| ≤
        max (eLpNorm g₀ ⊤ volume).toReal ‖g₀ x‖ := by
      rcases hT.eq_or_lt with rfl | hT_pos
      · exact (brownianCoord_zero_ae m x).mono fun ω hω ↦ by
          rw [hω]; exact (abs_apply_le_norm_lp_one _ k).trans (le_max_right _ _)
      · exact ((quasiMeasurePreserving_brownianCoord hm hT_pos x).ae
          (ae_norm_le_eLpNorm_toReal hg₀_lp)).mono fun ω hω ↦
            (abs_apply_le_norm_lp_one _ k).trans (hω.trans (le_max_left _ _))
    refine (integrable_const (max (eLpNorm g₀ ⊤ volume).toReal ‖g₀ x‖ * exp (Cq * T))).mono'
      (hg_m.mul he_m.aestronglyMeasurable) (hbd.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul hω (exp_le_exp.mpr ((le_abs_self _).trans (hintG_bd ω ⟨hT, le_rfl⟩)))
      (exp_pos _).le (le_trans (norm_nonneg _) (le_max_right _ _))
  let F₂m : C(ℝ≥0, ℝ) → ℝ → ℝ := fun ω t ↦
    U.indicator (Function.uncurry F₂) (T - t, brownianCoord t ω) *
      exp (∫ τ in Icc (0 : ℝ) t, Gm ω τ)
  have hF₂m_m : Measurable (Function.uncurry F₂m) :=
    ((measurable_indicator_of_continuousOn_isOpen hU_open hF₂_cont).comp
      ((measurable_const.sub measurable_snd).prodMk hpair_m)).mul hintG_m.exp
  have hF₂_ae (ω : C(ℝ≥0, ℝ)) : (fun t ↦ F₂m ω t) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun t ↦ F₂ (T - t) (brownianCoord t ω) *
        exp (∫ τ in Icc (0 : ℝ) t, G (T - τ) (brownianCoord τ ω)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume T)] with t ht hneT
    have hmU : (T - t, brownianCoord t ω) ∈ U := ⟨sub_pos.mpr (lt_of_le_of_ne ht.2 hneT), trivial⟩
    dsimp only [F₂m]; rw [Set.indicator_of_mem hmU, Function.uncurry_apply_pair, hintG_eq ω ht.2]
  obtain ⟨Bw, hBw0, hBw⟩ := hw_bdd (T + 1) (by linarith)
  have hF₂_inner_bd (ω : C(ℝ≥0, ℝ)) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖F₂ (T - t) (brownianCoord t ω) *
        exp (∫ τ in Icc (0 : ℝ) t, G (T - τ) (brownianCoord τ ω))‖ ≤ Bw * Cq * exp (Cq * T) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume T)] with t ht hneT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hF₂_bd hBw ⟨sub_pos.mpr (lt_of_le_of_ne ht.2 hneT), by linarith [ht.1]⟩ _)
      (exp_le_exp.mpr ((le_abs_self _).trans (hintG_bd ω ht))) (exp_pos _).le (by positivity)
  have hinner_int (ω : C(ℝ≥0, ℝ)) : IntegrableOn (fun t ↦ F₂ (T - t) (brownianCoord t ω) *
      exp (∫ τ in Icc (0 : ℝ) t, G (T - τ) (brownianCoord τ ω))) (Icc (0 : ℝ) T) volume :=
    (integrableOn_const (C := Bw * Cq * exp (Cq * T)) measure_Icc_lt_top.ne).mono'
      ((hF₂m_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
        (hF₂_ae ω)) (hF₂_inner_bd ω)
  have hΦ₂_int : Integrable Φ₂ (brownianMeasure m x) := by
    have hΦ₂_eq : Φ₂ = fun ω ↦ ∫ t in Icc (0 : ℝ) T, F₂m ω t :=
      funext fun ω ↦ integral_congr_ae (hF₂_ae ω).symm
    refine (integrable_const (T * (Bw * Cq * exp (Cq * T)))).mono'
      (hΦ₂_eq ▸ (measurable_setIntegral_Icc measurable_const measurable_const
        hF₂m_m).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C := Bw * Cq * exp (Cq * T)) measure_Icc_lt_top.ne)
      (hF₂_inner_bd ω)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hT]
  refine ⟨hΦ₁_int, hΦ₂_int, hinner_int, ?_⟩
  rw [hfk, show (fun ω ↦ w (T - T) (brownianCoord T ω) k *
      exp (∫ τ in Icc (0 : ℝ) T, G (T - τ) (brownianCoord τ ω)) +
      ∫ τ in Icc (0 : ℝ) T, H (T - τ) (brownianCoord τ ω) *
        exp (∫ θ in Icc (0 : ℝ) τ, G (T - θ) (brownianCoord θ ω))) =
      fun ω ↦ Φ₁ ω + if 1 ≤ k then Φ₂ ω else 0 from funext fun ω ↦ by
        simp only [sub_self, hw_zero, Φ₁, Φ₂, G, H, F₂]; split_ifs <;> simp]
  split_ifs with hk; · exact integral_add hΦ₁_int hΦ₂_int
  · simp

/-- Specification of the unique continuous tracer mild solution $u^* : [0, \infty) \times
\mathbb{R} \to \ell_1^+$ associated with initial pair $(f, f^*)$ and total population
$u = \mathrm{continuousMildSolution}$. -/
structure IsContinuousTracerSolution (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ)
    (μ : ℝ) (f fStar : ℝ → ℓ¹(ℕ, ℝ)) (uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Non-negativity $u^*(T, x) \in \ell_1^+$ on $[0, \infty) \times \mathbb{R}$. -/
  nonneg : ∀ T ≥ 0, ∀ x : ℝ, IsNonnegSeq (uStar T x)
  /-- Coordinatewise strong Duhamel identity on $[0, \infty) \times \mathbb{R}$. -/
  duhamel_coord : ∀ k : ℕ, ∀ T ≥ 0, ∀ x : ℝ,
    uStar T x k = heatSemigroupReal m T (fun y ↦ fStar y k) x +
      ∫ t in Icc (0 : ℝ) T, heatSemigroupReal m (T - t)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ
          (continuousMildSolution m s qPos qNeg μ f t y) (uStar t y) k) x
  /-- Uniform spatial $L_\infty(\mathbb{R}; \ell_1)$ bound on $[0, T]$ for every $T > 0$. -/
  iSup_eLpNorm_lt_top : ∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (uStar t) ⊤ volume) < ⊤
  /-- Joint continuity into $\ell_1$ on $(0, \infty) \times \mathbb{R}$. -/
  continuousOn : ContinuousOn (Function.uncurry uStar) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Coordinatewise $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ regularity. -/
  contDiff_coord : ∀ k : ℕ, IsContDiffTimeOneSpaceTwo (fun t x ↦ uStar t x k)

/-- Global existence, uniqueness, coordinatewise $\mathscr{C}^{1,2}$ regularity, classical PDE,
and comparison $0 \le u^*_k(T, x) \le u_k(T, x)$ for the tracer dynamics PDE system. -/
theorem existsUnique_continuousTracerSolution {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) :
    let u := continuousMildSolution m s qPos qNeg μ f
    ∃ uStar : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      IsContinuousTracerSolution m s qPos qNeg μ f fStar uStar ∧
      IsTracerMildSolution m s qPos qNeg μ fStar u uStar ∧
      (∀ T ≥ 0, ∀ x : ℝ, uStar T x = heatSemigroup m T fStar x +
        ∫ t in Icc (0 : ℝ) T, heatSemigroup m (T - t)
          (fun y ↦ tracerReactionTerm s qPos qNeg μ (u t y) (uStar t y)) x) ∧
      (∀ k : ℕ, ∀ t > 0, ∀ x : ℝ, deriv (fun τ ↦ uStar τ x k) t =
        (m / 2) * deriv (deriv (fun y ↦ uStar t y k)) x +
          tracerReactionTerm s qPos qNeg μ (u t x) (uStar t x) k) ∧
      (∀ k : ℕ, ∀ T ≥ 0, ∀ x : ℝ, 0 ≤ uStar T x k ∧ uStar T x k ≤ u T x k) ∧
      (∀ wStar : ℝ → ℝ → ℓ¹(ℕ, ℝ),
        IsContinuousTracerSolution m s qPos qNeg μ f fStar wStar →
          ∀ T ≥ 0, ∀ x : ℝ, wStar T x = uStar T x) := by
  intro u; have hs := hmono.fitness; have hq := hmono.poly
  have hμ := Ioo_subset_Icc_self hmono.mu_mem
  have hu_sm :=
    (continuousMildSolution_isMildSolution hm hs hq hμ hf.controlled.initial).stronglyMeasurable
  have hu_norm : ∀ t > 0, ∀ y : ℝ, ‖u t y‖ ≤ 1 :=
    fun _ ht y ↦ continuousMildSolution_norm_le_one hm hmono hf.controlled ht y
  obtain ⟨uStar, huStar_sm, huStar_cont, huStar_nonpos, huStar_exp, huStar_sup, huStar_duh,
    huStar_coord⟩ := exists_tracerPicard_limit hm hmono hu_sm hu_norm
      hf.stronglyMeasurable_star hf.memLp_top_star
  have huStar_bdd : ∀ T > 0, ∃ B ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖uStar t x‖ ≤ B :=
    fun T _ ↦ ⟨(eLpNorm fStar ⊤ volume).toReal * exp (polyPairMaxIcc qPos qNeg * T), by positivity,
      fun t ht x ↦ (huStar_exp t ht.1 x).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (polyPairMaxIcc_pos hmono).le))
        ENNReal.toReal_nonneg)⟩
  have hreg (k : ℕ) := tracer_contDiff_and_pde hm hmono hf.controlled hf.stronglyMeasurable_star
    hf.memLp_top_star huStar_sm huStar_cont huStar_bdd huStar_sup huStar_duh k
  have huStar_fk (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) := fk_coord_split hm hmono hf.controlled
    hf.memLp_top_star hf.ae_continuous_star huStar_cont (fun j ↦ (hreg j).1) huStar_bdd
    (fun j t ht y ↦ (hreg j).2 t ht y) (huStar_nonpos 0 le_rfl)
    (fun j y hy ↦ let ⟨B, hB0, hB⟩ := huStar_bdd 1 zero_lt_one;
      tracer_tendsto_init_coord hm hmono hu_norm hf.stronglyMeasurable_star hf.memLp_top_star
        hB0 hB huStar_coord hy) k hT x
  have hu_fk (k : ℕ) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) := fk_coord_split hm hmono hf.controlled
    hf.controlled.initial.memLp_top hf.controlled.initial.ae_continuous
    (continuousMildSolution_continuousOn hm hs hq hμ hf.controlled.initial)
    (continuousMildSolution_contDiff_coord hm hs hq hμ hf.controlled.initial)
    (fun _ _ ↦ ⟨1, zero_le_one, fun t ht y ↦ hu_norm t ht.1 y⟩)
    (fun j t ht y ↦ by
      rw [continuousMildSolution_pde_coord hm hs hq hμ hf.controlled.initial j ht y,
        tracerReactionTerm_self hs])
    (continuousMildSolution_zero hm hs hq hμ hf.controlled.initial)
    (fun _ _ hy ↦ continuousMildSolution_tendsto_init_coord hm hs hq hμ hf.controlled.initial hy)
    k hT x
  have hcmp (k : ℕ) : ∀ T ≥ 0, ∀ x : ℝ, 0 ≤ uStar T x k ∧ uStar T x k ≤ u T x k := by
    induction k with
    | zero =>
      intro T hT x; obtain ⟨h1, _, _, heq1⟩ := huStar_fk 0 hT x
      obtain ⟨h2, _, _, heq2⟩ := hu_fk 0 hT x
      rw [heq1, heq2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), add_zero, add_zero]
      exact ⟨integral_nonneg fun ω ↦ mul_nonneg (hf.nonneg_star _ 0) (exp_pos _).le,
        integral_mono h1 h2 fun ω ↦ mul_le_mul_of_nonneg_right (hf.le_total _ 0) (exp_pos _).le⟩
    | succ k ih =>
      intro T hT x; obtain ⟨h1a, h1b, h1c, heq1⟩ := huStar_fk (k + 1) hT x
      obtain ⟨h2a, h2b, h2c, heq2⟩ := hu_fk (k + 1) hT x
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      rw [heq1, heq2, ite_eq_left_iff.mpr (absurd hk1), ite_eq_left_iff.mpr (absurd hk1)]
      exact ⟨add_nonneg (integral_nonneg fun ω ↦ mul_nonneg (hf.nonneg_star _ _) (exp_pos _).le)
        (integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun t ht ↦
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hs.nonneg _) hμ.1)
            (ih (T - t) (sub_nonneg.mpr ht.2) _).1)
            (hq.eval_nonneg_pos _ (norm_nonneg _))) (exp_pos _).le),
        add_le_add (integral_mono h1a h2a fun ω ↦
          mul_le_mul_of_nonneg_right (hf.le_total _ _) (exp_pos _).le)
          (integral_mono h1b h2b fun ω ↦ setIntegral_mono_on (h1c ω) (h2c ω) measurableSet_Icc
            fun t ht ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ih (T - t) (sub_nonneg.mpr ht.2) _).2
                (mul_nonneg (hs.nonneg _) hμ.1)) (hq.eval_nonneg_pos _ (norm_nonneg _)))
              (exp_pos _).le)⟩
  have huStar_mild : IsTracerMildSolution m s qPos qNeg μ fStar u uStar := by
    refine ⟨huStar_sm, fun T hT x k ↦ (hcmp k T hT x).1, ?_, ?_⟩
    · refine ae_restrict_of_forall_mem (measurableSet_Ici.prod MeasurableSet.univ) fun p hp ↦ ?_
      have hp0 : 0 ≤ p.1 := hp.1; obtain ⟨B, _, hB⟩ := huStar_bdd (p.1 + 1) (by linarith)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0),
        ae_restrict_of_ae (Measure.ae_ne volume p.1)] with τ hτ hne0 hnep
      have hτ_Ioc : τ ∈ Ioc (0 : ℝ) (p.1 + 1) :=
        ⟨lt_of_le_of_ne hτ.1 (Ne.symm hne0), hτ.2.trans (by linarith)⟩
      have hsm := (integrable_gaussianKernel_smul hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hnep))
        (stronglyMeasurable_tracerReactionTerm_comp hs
          (hu_sm.comp_measurable (measurable_const.prodMk measurable_id))
          (huStar_sm.comp_measurable (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ (norm_tracerReactionTerm_le hs hq hμ _ _).trans
          ((mul_comm _ _).trans_le (mul_le_mul
            (eval_add_le_polyPairMaxIcc ⟨norm_nonneg _, hu_norm τ hτ_Ioc.1 y⟩) (hB τ hτ_Ioc y)
            (norm_nonneg _) (polyPairMaxIcc_pos hmono).le))) p.2).norm
      dsimp only [Function.comp_def, Function.uncurry_apply_pair, id_eq] at hsm
      simpa only [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)] using hsm
    · refine ae_restrict_of_forall_mem (measurableSet_Ici.prod MeasurableSet.univ) fun p hp ↦ ?_
      have hp0 : 0 ≤ p.1 := hp.1; obtain ⟨B, hB0, hB⟩ := huStar_bdd (p.1 + 1) (by linarith)
      exact ⟨((tracerReaction_slab_trunc (T := p.1 + 1) hm hmono hu_sm hu_norm huStar_sm hB0
        hB).2.2.2 p.1 ⟨hp0, by linarith⟩ p.2).1, huStar_duh p.1 hp0 p.2⟩
  refine ⟨uStar, ⟨fun T hT x k ↦ (hcmp k T hT x).1, huStar_coord, huStar_sup, huStar_cont,
    fun k ↦ (hreg k).1⟩, huStar_mild, huStar_duh, fun k t ht x ↦ (hreg k).2 t ht x, hcmp,
    fun wStar hwStar T hT x ↦ ?_⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · ext k; rw [hwStar.duhamel_coord k 0 le_rfl x, huStar_nonpos 0 le_rfl x, heatSemigroupReal_zero,
      Measure.restrict_eq_zero.mpr (Icc_self (0 : ℝ) ▸ measure_singleton 0),
      integral_zero_measure, add_zero]
  · let wExt : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun t y ↦ if 0 < t then wStar t y else fStar y
    have hwExt_sm : StronglyMeasurable (Function.uncurry wExt) :=
      stronglyMeasurable_of_contOn_pos
        (hwStar.continuousOn.congr fun p hp ↦ ite_eq_left_iff.mpr (absurd hp.1))
        (fun _ ht y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt) hf.stronglyMeasurable_star
    have hw_bd (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) (y : ℝ) :
        ‖wStar τ y‖ ≤ (⨆ σ ∈ Icc (0 : ℝ) T, eLpNorm (wStar σ) ⊤ volume).toReal :=
      norm_le_iSup_of_contOn hwStar.continuousOn (hwStar.iSup_eLpNorm_lt_top T hT_pos) hτ y
    have hwExt_duh (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) (y : ℝ) :
        wExt t y = heatSemigroup m t fStar y + ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
          (fun z ↦ tracerReactionTerm s qPos qNeg μ (u τ z) (wExt τ z)) y := by
      ext k; dsimp only [wExt]; rw [ite_eq_left_iff.mpr (absurd ht.1), hwStar.duhamel_coord k t
        ht.1.le y, lp.coeFn_add, Pi.add_apply,
        heatSemigroup_apply_of_integrable (fun hpos ↦ integrable_gaussianKernel_smul hm hpos
          hf.stronglyMeasurable_star.aestronglyMeasurable
          (ae_norm_le_eLpNorm_toReal hf.memLp_top_star) y) k,
        heatSemigroup_duhamel_coord_eq (T := T) hm hmono hu_sm hu_norm hwExt_sm
          ENNReal.toReal_nonneg (fun τ hτ z ↦ by
            change ‖if 0 < τ then wStar τ z else fStar z‖ ≤ _
            rw [ite_eq_left_iff.mpr (absurd hτ.1)]; exact hw_bd τ hτ z)
          le_rfl ht.2 y k]
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
      have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hne0)
      exact congrArg (fun g ↦ heatSemigroupReal m (t - τ) g y) (funext fun z ↦ congrArg
        (fun w ↦ tracerReactionTerm s qPos qNeg μ (u τ z) w k)
        (by change wStar τ z = if 0 < τ then wStar τ z else fStar z
            exact (ite_eq_left_iff.mpr (absurd hτ0)).symm))
    obtain ⟨Bu, hBu0, hBu⟩ := huStar_bdd T hT_pos
    have hEq := eq_of_tracer_duhamel_on_Ioc hm hmono hu_sm hu_norm hwExt_sm huStar_sm
      (le_trans hBu0 (le_max_right (⨆ σ ∈ Icc (0 : ℝ) T, eLpNorm (wStar σ) ⊤ volume).toReal Bu))
      (fun τ hτ y ↦ by
        change ‖if 0 < τ then wStar τ y else fStar y‖ ≤ _
        rw [ite_eq_left_iff.mpr (absurd hτ.1)]; exact (hw_bd τ hτ y).trans (le_max_left _ _))
      (fun τ hτ y ↦ (hBu τ hτ y).trans (le_max_right _ _))
      hwExt_duh (fun τ hτ y ↦ huStar_duh τ hτ.1.le y) ⟨hT_pos, le_rfl⟩ x
    change (if 0 < T then wStar T x else fStar x) = uStar T x at hEq
    rwa [ite_eq_left_iff.mpr (absurd hT_pos)] at hEq

/-- Canonical continuous non-negative global tracer mild solution $u^* : [0, \infty) \times
\mathbb{R} \to \ell_1^+$ when the model and tracer initial-pair hypotheses hold, and $0$
otherwise. -/
def continuousTracerSolution (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f fStar : ℝ → ℓ¹(ℕ, ℝ)) : ℝ → ℝ → ℓ¹(ℕ, ℝ) :=
  let := Classical.dec (0 < m ∧ IsMonostableReaction s qPos qNeg μ ∧ IsTracerInitialPair f fStar)
  if h : 0 < m ∧ IsMonostableReaction s qPos qNeg μ ∧ IsTracerInitialPair f fStar then
    Classical.choose (existsUnique_continuousTracerSolution h.1 h.2.1 h.2.2)
  else 0

private lemma continuousTracerSolution_eq_choose {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) :
    continuousTracerSolution m s qPos qNeg μ f fStar =
      Classical.choose (existsUnique_continuousTracerSolution hm hmono hf) := by
  simp only [continuousTracerSolution, hm, hmono, hf, and_self, ↓reduceDIte]

/-- `continuousTracerSolution` satisfies `IsContinuousTracerSolution`. -/
theorem continuousTracerSolution_spec {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) :
    IsContinuousTracerSolution m s qPos qNeg μ f fStar
      (continuousTracerSolution m s qPos qNeg μ f fStar) := by
  rw [continuousTracerSolution_eq_choose hm hmono hf]
  exact (Classical.choose_spec (existsUnique_continuousTracerSolution hm hmono hf)).1

/-- `continuousTracerSolution` is a global tracer mild solution (`IsTracerMildSolution`). -/
theorem continuousTracerSolution_isTracerMildSolution {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) :
    IsTracerMildSolution m s qPos qNeg μ fStar (continuousMildSolution m s qPos qNeg μ f)
      (continuousTracerSolution m s qPos qNeg μ f fStar) := by
  rw [continuousTracerSolution_eq_choose hm hmono hf]
  exact (Classical.choose_spec (existsUnique_continuousTracerSolution hm hmono hf)).2.1

/-- Non-negativity of `continuousTracerSolution` on $[0, \infty) \times \mathbb{R}$. -/
theorem continuousTracerSolution_nonneg {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    IsNonnegSeq (continuousTracerSolution m s qPos qNeg μ f fStar T x) :=
  (continuousTracerSolution_spec hm hmono hf).nonneg T hT x

/-- Pointwise vector $\ell_1$ Duhamel identity for `continuousTracerSolution`. -/
theorem continuousTracerSolution_duhamel {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    continuousTracerSolution m s qPos qNeg μ f fStar T x = heatSemigroup m T fStar x +
      ∫ t in Icc (0 : ℝ) T, heatSemigroup m (T - t)
        (fun y ↦ tracerReactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f t y)
          (continuousTracerSolution m s qPos qNeg μ f fStar t y)) x := by
  rw [continuousTracerSolution_eq_choose hm hmono hf]
  exact (Classical.choose_spec (existsUnique_continuousTracerSolution hm hmono hf)).2.2.1 T hT x

/-- Initial-time value $u^*(0, x) = f^*(x)$ of `continuousTracerSolution`. -/
theorem continuousTracerSolution_zero {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) (x : ℝ) :
    continuousTracerSolution m s qPos qNeg μ f fStar 0 x = fStar x := by
  rw [continuousTracerSolution_duhamel hm hmono hf le_rfl x, heatSemigroup_zero,
    Measure.restrict_eq_zero.mpr (Icc_self (0 : ℝ) ▸ measure_singleton 0),
    integral_zero_measure, add_zero]

/-- Pointwise coordinatewise Duhamel identity for `continuousTracerSolution`. -/
theorem continuousTracerSolution_duhamel_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (x : ℝ) :
    continuousTracerSolution m s qPos qNeg μ f fStar T x k =
      heatSemigroupReal m T (fun y ↦ fStar y k) x + ∫ t in Icc (0 : ℝ) T, heatSemigroupReal m
        (T - t) (fun y ↦ tracerReactionTerm s qPos qNeg μ
          (continuousMildSolution m s qPos qNeg μ f t y)
          (continuousTracerSolution m s qPos qNeg μ f fStar t y) k) x :=
  (continuousTracerSolution_spec hm hmono hf).duhamel_coord k T hT x

/-- Joint continuity of `continuousTracerSolution` on $(0, \infty) \times \mathbb{R}$. -/
theorem continuousTracerSolution_continuousOn {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) :
    ContinuousOn (Function.uncurry (continuousTracerSolution m s qPos qNeg μ f fStar))
      (Ioi (0 : ℝ) ×ˢ univ) :=
  (continuousTracerSolution_spec hm hmono hf).continuousOn

/-- Uniform spatial $L_\infty(\mathbb{R}; \ell_1)$ bound of `continuousTracerSolution` on
$[0, T]$. -/
theorem continuousTracerSolution_iSup_eLpNorm_lt_top {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) {T : ℝ} (hT : 0 < T) :
    (⨆ t ∈ Icc (0 : ℝ) T,
      eLpNorm (continuousTracerSolution m s qPos qNeg μ f fStar t) ⊤ volume) < ⊤ :=
  (continuousTracerSolution_spec hm hmono hf).iSup_eLpNorm_lt_top T hT

/-- Coordinatewise $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ regularity of
`continuousTracerSolution`. -/
theorem continuousTracerSolution_contDiff_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) (k : ℕ) :
    IsContDiffTimeOneSpaceTwo (fun t x ↦ continuousTracerSolution m s qPos qNeg μ f fStar t x k) :=
  (continuousTracerSolution_spec hm hmono hf).contDiff_coord k

/-- Classical coordinatewise tracer PDE satisfied by `continuousTracerSolution` on
$(0, \infty) \times \mathbb{R}$. -/
theorem continuousTracerSolution_pde_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    deriv (fun τ ↦ continuousTracerSolution m s qPos qNeg μ f fStar τ x k) t =
      (m / 2) * deriv (deriv (fun y ↦ continuousTracerSolution m s qPos qNeg μ f fStar t y k)) x +
        tracerReactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f t x)
          (continuousTracerSolution m s qPos qNeg μ f fStar t x) k := by
  rw [continuousTracerSolution_eq_choose hm hmono hf]
  exact (Classical.choose_spec (existsUnique_continuousTracerSolution hm hmono hf)).2.2.2.1 k t ht x

/-- Coordinatewise comparison $0 \le u^*_k(T, x) \le u_k(T, x)$ between the labelled and total
population densities. -/
theorem continuousTracerSolution_le_total {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (x : ℝ) :
    0 ≤ continuousTracerSolution m s qPos qNeg μ f fStar T x k ∧
      continuousTracerSolution m s qPos qNeg μ f fStar T x k ≤
        continuousMildSolution m s qPos qNeg μ f T x k := by
  rw [continuousTracerSolution_eq_choose hm hmono hf]
  exact (Classical.choose_spec
    (existsUnique_continuousTracerSolution hm hmono hf)).2.2.2.2.1 k T hT x

private lemma continuousTracerSolution_norm_le_one {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ‖continuousTracerSolution m s qPos qNeg μ f fStar t y‖ ≤ 1 := by
  rw [(continuousTracerSolution_nonneg hm hmono hf ht.le y).norm_eq_tsum]
  refine ((summable_lp_one _).tsum_le_tsum
    (fun j ↦ (continuousTracerSolution_le_total hm hmono hf j ht.le y).2)
    (summable_lp_one _)).trans ?_
  rw [← (continuousMildSolution_nonneg hm hmono.fitness hmono.poly
    (Ioo_subset_Icc_self hmono.mu_mem) hf.controlled.initial ht.le y).norm_eq_tsum]
  exact continuousMildSolution_norm_le_one hm hmono hf.controlled ht y

/-- Initial-time right-continuity $u^*_k(t, x) \to f^*_k(x)$ as $t \to 0^+$ at any spatial
continuity point of $f^*_k$. -/
theorem continuousTracerSolution_tendsto_init_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) {k : ℕ} {x : ℝ}
    (hx : ContinuousAt (fun y ↦ fStar y k) x) :
    Tendsto (fun t : ℝ ↦ continuousTracerSolution m s qPos qNeg μ f fStar t x k)
      (𝓝[>] 0) (𝓝 (fStar x k)) :=
  tracer_tendsto_init_coord hm hmono
    (fun _ ht y ↦ continuousMildSolution_norm_le_one hm hmono hf.controlled ht y)
    hf.stronglyMeasurable_star hf.memLp_top_star zero_le_one
    (fun _ ht y ↦ continuousTracerSolution_norm_le_one hm hmono hf ht.1 y)
    (fun j _ ht y ↦ continuousTracerSolution_duhamel_coord hm hmono hf j ht y) hx

/-- Any continuous tracer mild solution with finite spatial $L_\infty(\mathbb{R}; \ell_1)$ norm
on $[0, T]$ for every $T > 0$ agrees with `continuousTracerSolution` everywhere on
$(0, \infty) \times \mathbb{R}$. -/
theorem eq_continuousTracerSolution_on_pos {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) {wStar : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hw_mild : IsTracerMildSolution m s qPos qNeg μ fStar
      (continuousMildSolution m s qPos qNeg μ f) wStar)
    (hw_cont : ContinuousOn (Function.uncurry wStar) (Ioi (0 : ℝ) ×ˢ univ))
    (hw_sup : ∀ T > 0, (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (wStar τ) ⊤ volume) < ⊤)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    wStar t x = continuousTracerSolution m s qPos qNeg μ f fStar t x := by
  let u := continuousMildSolution m s qPos qNeg μ f
  have hs := hmono.fitness; have hq := hmono.poly; have hμ := Ioo_subset_Icc_self hmono.mu_mem
  have hu_sm :=
    (continuousMildSolution_isMildSolution hm hs hq hμ hf.controlled.initial).stronglyMeasurable
  have hu_norm : ∀ τ > 0, ∀ y : ℝ, ‖u τ y‖ ≤ 1 :=
    fun _ hτ y ↦ continuousMildSolution_norm_le_one hm hmono hf.controlled hτ y
  have hw_bd (T : ℝ) (hT : 0 < T) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) (y : ℝ) :
      ‖wStar τ y‖ ≤ (⨆ σ ∈ Icc (0 : ℝ) T, eLpNorm (wStar σ) ⊤ volume).toReal :=
    norm_le_iSup_of_contOn hw_cont (hw_sup T hT) hτ y
  have hw_duh (T : ℝ) (_ : 0 < T) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) T) (y : ℝ) :
      wStar τ y = heatSemigroup m τ fStar y + ∫ r in Icc (0 : ℝ) τ, heatSemigroup m (τ - r)
        (fun z ↦ tracerReactionTerm s qPos qNeg μ (u r z) (wStar r z)) y := by
    let rhs : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun σ z ↦ heatSemigroup m σ fStar z +
      ∫ r in Icc (0 : ℝ) σ, heatSemigroup m (σ - r)
        (fun y' ↦ tracerReactionTerm s qPos qNeg μ (u r y') (wStar r y')) z
    have hrhs_cont := continuousOn_tracer_duhamel hm hmono hu_sm hu_norm
      hf.stronglyMeasurable_star hf.memLp_top_star hw_mild.stronglyMeasurable
      (fun S hS ↦ ⟨_, ENNReal.toReal_nonneg, hw_bd S hS⟩) (v := rhs) (fun _ _ _ ↦ rfl)
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_on_open_of_contOn_ae
      (isOpen_Ioi.prod isOpen_univ) (hw_cont.sub hrhs_cont).norm
      ((ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)
        hw_mild.duhamel_ae).mono fun p hp ↦ by
          change ‖wStar p.1 p.2 - rhs p.1 p.2‖ = 0; rw [hp.2, sub_self, norm_zero])
      (τ, y) ⟨hτ.1, trivial⟩))
  exact eq_of_tracer_duhamel_on_Ioc hm hmono hu_sm hu_norm hw_mild.stronglyMeasurable
    (continuousTracerSolution_isTracerMildSolution hm hmono hf).stronglyMeasurable
    (le_trans zero_le_one (le_max_right _ _))
    (fun τ hτ y ↦ (hw_bd t ht τ hτ y).trans (le_max_left _ _))
    (fun _ hτ y ↦ (continuousTracerSolution_norm_le_one hm hmono hf hτ.1 y).trans
      (le_max_right _ _))
    (hw_duh t ht) (fun _ hτ y ↦ continuousTracerSolution_duhamel hm hmono hf hτ.1.le y)
    ⟨ht, le_rfl⟩ x

/-- Coordinatewise Brownian Feynman–Kac representation for the labelled population density
$u^*_k(T, x)$. -/
theorem feynman_kac_tracer {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f fStar : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsTracerInitialPair f fStar) (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (x : ℝ) :
    let u := continuousMildSolution m s qPos qNeg μ f
    let uStar := continuousTracerSolution m s qPos qNeg μ f fStar
    uStar T x k =
      (∫ ω, fStar (brownianCoord T ω) k *
        exp (∫ t in Icc (0 : ℝ) T,
          (s k * (1 - μ) * qPos.eval ‖u (T - t) (brownianCoord t ω)‖ -
            qNeg.eval ‖u (T - t) (brownianCoord t ω)‖))
        ∂brownianMeasure m x) +
      if 1 ≤ k then
        ∫ ω, (∫ t in Icc (0 : ℝ) T,
          (s (k - 1) * μ * uStar (T - t) (brownianCoord t ω) (k - 1) *
              qPos.eval ‖u (T - t) (brownianCoord t ω)‖) *
            exp (∫ τ in Icc (0 : ℝ) t,
              (s k * (1 - μ) * qPos.eval ‖u (T - τ) (brownianCoord τ ω)‖ -
                qNeg.eval ‖u (T - τ) (brownianCoord τ ω)‖)))
          ∂brownianMeasure m x
      else 0 :=
  (fk_coord_split hm hmono hf.controlled hf.memLp_top_star hf.ae_continuous_star
    (continuousTracerSolution_continuousOn hm hmono hf)
    (continuousTracerSolution_contDiff_coord hm hmono hf)
    (fun _ _ ↦ ⟨1, zero_le_one, fun _ ht y ↦
      continuousTracerSolution_norm_le_one hm hmono hf ht.1 y⟩)
    (fun j _ ht y ↦ continuousTracerSolution_pde_coord hm hmono hf j ht y)
    (continuousTracerSolution_zero hm hmono hf)
    (fun _ _ hx ↦ continuousTracerSolution_tendsto_init_coord hm hmono hf hx) k hT x).2.2.2

end Papers.arxiv_2607_12864
