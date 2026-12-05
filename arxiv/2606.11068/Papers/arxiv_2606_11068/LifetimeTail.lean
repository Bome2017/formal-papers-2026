module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramírez-González J. H., Prates Machado
   Fabio, "The Frog Model on $\mathbb Z$ with Random Discrete Weibull Lifetimes and Biased
   Nearest-Neighbour Random Walks", arXiv:2606.11068, https://arxiv.org/abs/2606.11068. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased
Nearest-Neighbour Random Walks.
Authors: J. H. Ramírez-González and Fabio Prates Machado.
Copyright © 2026 J. H. Ramírez-González and Fabio Prates Machado (arXiv:2606.11068,
2026-06-09, https://arxiv.org/abs/2606.11068).
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: The source material is provided "as is" without warranties (see
Section 5 of the CC BY 4.0 license).
Modifications / adaptation notice: These Lean 4 modules and accompanying documentation are an
AI-generated formalization adapted from the source preprint.
Non-endorsement: Neither the authors nor the licensors endorse this formalization.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2606_11068.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes: Lifetime Tail

This module establishes Karamata uniform convergence and Potter bounds for slowly varying edge
factors without imposing unstated measurability hypotheses, proves the Abelian asymptotic
$\int_0^1 u^a f_\pi(u)\,du \sim \Gamma(\beta) a^{-\beta} L(a)$, and deduces the discrete
Weibull lifetime tail asymptotic and regular variation of $G$.

## Main declarations

- `Papers.«arxiv-2606.11068».tendsto_rpow_mul_atTop_of_edge`:
  polynomial dominance $x^\varepsilon L(x) \to \infty$ ($\varepsilon > 0$).
- `Papers.«arxiv-2606.11068».tendsto_rpow_neg_mul_nhds_zero_of_edge`:
  polynomial decay $x^{-\varepsilon} L(x) \to 0$ ($\varepsilon > 0$).
- `Papers.«arxiv-2606.11068».isSlowlyVarying_comp_rpow_of_edge`:
  slow variation of $x \mapsto L(x^\gamma)$ for $\gamma > 0$.
- `Papers.«arxiv-2606.11068».isSlowlyVarying_comp_natFloor_rpow_of_edge`:
  slow variation of $x \mapsto L(\lfloor x \rfloor_+^\gamma)$ for $\gamma > 0$.
- `Papers.«arxiv-2606.11068».integral_rpow_mul_isEquivalent`:
  Abelian integral asymptotic $\int_0^1 u^a f_\pi(u)\,du \sim \Gamma(\beta) a^{-\beta} L(a)$.
- `Papers.«arxiv-2606.11068».tailG_isEquivalent`:
  lifetime tail asymptotic $G(k) \sim \Gamma(\beta) k^{-\gamma\beta} L(k^\gamma)$.
- `Papers.«arxiv-2606.11068».tailG_isRegularlyVarying`:
  regular variation of $x \mapsto G(\lfloor x \rfloor_+)$ with index $-\gamma\beta$.

## Source correspondence

Corresponds to Section `\ref{sec:lifetime}`, equation `\eqref{eq:abelian-step}`, and
Lemma `\ref{lem:lifetime-tail}` of `drift_frog.tex` (`arXiv:2606.11068`).
-/

@[expose] public section

namespace Papers.arxiv_2606_11068

open Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### 1. Local `AEMeasurable` Karamata UCT and Potter Lift -/

private noncomputable def rawSlowVar (f_π : ℝ → ℝ) (β x : ℝ) : ℝ :=
  if 1 < x then x ^ (β - 1) * f_π (1 - x⁻¹) else 1

private lemma quasiMeasurePreserving_one_sub_inv :
    QuasiMeasurePreserving (fun x : ℝ ↦ 1 - x⁻¹)
      (volume.restrict (Ioi (1 : ℝ))) (volume.restrict (Ioo (0 : ℝ) 1)) where
  aemeasurable := (measurable_const.sub measurable_inv).aemeasurable
  absolutelyContinuous := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    have hmeas : Measurable (fun x : ℝ ↦ 1 - x⁻¹) := measurable_const.sub measurable_inv
    rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs)]
    rw [Measure.restrict_apply hs] at hs0
    let ψ : ℝ → ℝ := fun u ↦ (1 - u)⁻¹
    have hsub : (fun x : ℝ ↦ 1 - x⁻¹) ⁻¹' s ∩ Ioi (1 : ℝ) ⊆ ψ '' (s ∩ Ioo (0 : ℝ) 1) := by
      intro x hx
      have hx1 : (1 : ℝ) < x := hx.2
      have hpos : 0 < x := zero_lt_one.trans hx1
      have hmem : 1 - x⁻¹ ∈ s ∩ Ioo (0 : ℝ) 1 := by
        refine ⟨hx.1, sub_pos.mpr (inv_lt_one_of_one_lt₀ hx1),
          sub_lt_self 1 (inv_pos.mpr hpos)⟩
      refine ⟨1 - x⁻¹, hmem, ?_⟩
      dsimp only [ψ]
      rw [sub_sub_cancel, inv_inv]
    have hdiff : DifferentiableOn ℝ ψ (s ∩ Ioo (0 : ℝ) 1) := fun u hu ↦
      ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).inv
        (sub_ne_zero.mpr hu.2.2.ne') |>.differentiableWithinAt
    exact measure_mono_null hsub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hs0)

private lemma quasiMeasurePreserving_exp :
    QuasiMeasurePreserving Real.exp volume volume where
  aemeasurable := Real.measurable_exp.aemeasurable
  absolutelyContinuous := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [Measure.map_apply Real.measurable_exp hs]
    have hsub : Real.exp ⁻¹' s ⊆ Real.log '' (s ∩ Ioi (0 : ℝ)) := fun x hx ↦
      ⟨Real.exp x, ⟨hx, Real.exp_pos x⟩, Real.log_exp x⟩
    have hdiff : DifferentiableOn ℝ Real.log (s ∩ Ioi (0 : ℝ)) := fun y hy ↦
      (Real.differentiableAt_log hy.2.ne').differentiableWithinAt
    exact measure_mono_null hsub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
        (measure_mono_null inter_subset_left hs0))

private lemma aemeasurable_rawSlowVar {f_π : ℝ → ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (β : ℝ) :
    AEMeasurable (rawSlowVar f_π β) volume := by
  have hf_ae : AEMeasurable f_π (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (integrableOn_of_integral_eq_one hf_int).aemeasurable
  have h_comp : AEMeasurable (fun x : ℝ ↦ f_π (1 - x⁻¹)) (volume.restrict (Ioi (1 : ℝ))) :=
    hf_ae.comp_quasiMeasurePreserving quasiMeasurePreserving_one_sub_inv
  have h_ioi : AEMeasurable (rawSlowVar f_π β) (volume.restrict (Ioi (1 : ℝ))) := by
    refine ((measurable_id.pow_const (β - 1)).aemeasurable.mul h_comp).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [rawSlowVar, mem_Ioi.mp hx]
  have h_iic : AEMeasurable (rawSlowVar f_π β) (volume.restrict (Iic (1 : ℝ))) := by
    refine (aemeasurable_const : AEMeasurable (fun _ : ℝ ↦ (1 : ℝ)) _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [rawSlowVar, not_lt.mpr (mem_Iic.mp hx)]
  rw [← Measure.restrict_univ (μ := volume), ← Iic_union_Ioi, aemeasurable_union_iff]
  exact ⟨h_iic, h_ioi⟩

private lemma tendsto_one_sub_inv_atTop_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact sub_lt_self 1 (inv_pos.mpr hx)

private lemma rawSlowVar_isEquivalent {f_π L : ℝ → ℝ} {β : ℝ}
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    rawSlowVar f_π β ~[atTop] L := by
  have h_comp := hf_edge.comp_tendsto tendsto_one_sub_inv_atTop_nhdsLT_one
  have h_mul := (Asymptotics.IsEquivalent.refl (l := atTop) (u := fun x : ℝ ↦ x ^ (β - 1))).mul
    h_comp
  refine h_mul.congr_left ?_ |>.congr_right ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp [rawSlowVar, hx]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [sub_sub_cancel, inv_inv, ← mul_assoc, ← Real.mul_rpow hx_pos.le (inv_nonneg.mpr hx_pos.le),
      mul_inv_cancel₀ hx_pos.ne', Real.one_rpow, one_mul]

private lemma egorov_shift_of_aemeasurable {g_raw g_tilde : ℝ → ℝ}
    (hg_meas : Measurable g_tilde) (hg_ae : g_tilde =ᵐ[volume] g_raw)
    (hlim : ∀ s : ℝ, Tendsto (fun u ↦ g_raw (u + s) - g_raw u) atTop (𝓝 0))
    {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) {a b : ℝ} :
    ∃ t ⊆ Icc a b, MeasurableSet t ∧ volume t ≤ ENNReal.ofReal (1 / 3) ∧
      TendstoUniformlyOn (fun n y ↦ g_tilde (w n + y) - g_raw (w n)) (fun _ ↦ 0)
        atTop (Icc a b \ t) := by
  let N : Set ℝ := {x : ℝ | g_tilde x ≠ g_raw x}
  have hN : volume N = 0 := ae_iff.mp hg_ae
  let E : Set ℝ := ⋃ n : ℕ, (fun y : ℝ ↦ w n + y) ⁻¹' N
  have hE : volume E = 0 := by
    refine measure_iUnion_null fun n ↦ ?_
    have heq : (fun y : ℝ ↦ w n + y) ⁻¹' N = (fun y : ℝ ↦ y + w n) ⁻¹' N := by
      ext y; simp [add_comm]
    rw [heq, measure_preimage_add_right]
    exact hN
  have hae_lim : ∀ᵐ y ∂volume, y ∈ Icc a b →
      Tendsto (fun n ↦ g_tilde (w n + y) - g_raw (w n)) atTop (𝓝 0) := by
    have hnotE : ∀ᵐ y ∂volume, y ∉ E := by
      rw [ae_iff]; convert hE using 2; ext y; simp
    filter_upwards [hnotE] with y hy _
    have hy_eq : ∀ n : ℕ, g_tilde (w n + y) = g_raw (w n + y) := fun n ↦ by
      by_contra hne
      exact hy (mem_iUnion.mpr ⟨n, hne⟩)
    refine ((hlim y).comp hw).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hy_eq n]
  have hδ : (0 : ENNReal) < ENNReal.ofReal (1 / 3) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (fun n ↦ ((hg_meas.comp (measurable_const.add measurable_id)).sub
      measurable_const).stronglyMeasurable)
    stronglyMeasurable_const measurableSet_Icc measure_Icc_lt_top.ne hae_lim hδ

private lemma tendstoUniformlyOn_sub_of_aemeasurable {g_raw g_tilde : ℝ → ℝ}
    (hg_meas : Measurable g_tilde) (hg_ae : g_tilde =ᵐ[volume] g_raw)
    (hlim : ∀ s : ℝ, Tendsto (fun u ↦ g_raw (u + s) - g_raw u) atTop (𝓝 0)) (B : ℝ) :
    TendstoUniformlyOn (fun u s ↦ g_raw (u + s) - g_raw u) (fun _ ↦ 0) atTop (Icc (-B) B) := by
  by_contra h_not
  rw [Metric.tendstoUniformlyOn_iff] at h_not; push Not at h_not
  obtain ⟨ε, hε, h_bad⟩ := h_not
  have h_seq : ∀ n : ℕ, ∃ p : ℝ × ℝ, (n : ℝ) ≤ p.1 ∧ p.2 ∈ Icc (-B) B ∧
      ε ≤ |g_raw (p.1 + p.2) - g_raw p.1| := fun n ↦ by
    obtain ⟨u, hu, s, hs, hd⟩ := Filter.frequently_atTop.mp h_bad n
    exact ⟨(u, s), hu, hs, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩
  choose p hp_ge hp_mem hp_dist using h_seq
  let u : ℕ → ℝ := fun n ↦ (p n).1
  let s : ℕ → ℝ := fun n ↦ (p n).2
  have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono hp_ge tendsto_natCast_atTop_atTop
  have hus_top : Tendsto (fun n ↦ u n + s n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [u, s]; linarith [(hp_mem n).1])
      (hu_top.atTop_add (tendsto_const_nhds (x := -B)))
  obtain ⟨t₁, _, _, ht₁_le, ht₁_unif⟩ :=
    egorov_shift_of_aemeasurable hg_meas hg_ae hlim hu_top (a := -B) (b := B + 1)
  obtain ⟨t₂, _, _, ht₂_le, ht₂_unif⟩ :=
    egorov_shift_of_aemeasurable hg_meas hg_ae hlim hus_top (a := 0) (b := 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp ht₁_unif (ε / 2) (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp ht₂_unif (ε / 2) (half_pos hε))
  let n : ℕ := max N₁ N₂
  let F : Set ℝ := Icc (0 : ℝ) 1 \ t₂
  let K : Set ℝ := (fun z ↦ s n + z) '' F
  have hF_vol : ENNReal.ofReal (2 / 3) ≤ volume F := by
    have h_union : ENNReal.ofReal 1 ≤ volume F + volume t₂ :=
      (by simp [Real.volume_Icc] : volume (Icc (0 : ℝ) 1) = ENNReal.ofReal 1).symm.trans_le
        ((measure_mono fun x hx ↦ (em (x ∈ t₂)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩).trans
          (measure_union_le F t₂))
    have h23 : ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (h23.trans_le (h_union.trans (add_le_add_right ht₂_le (volume F))))
  have hK_vol : volume K = volume F := by simp only [K, Set.image_add_left, measure_preimage_add]
  have hK_sub : K ⊆ Icc (-B) (B + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by linarith [(hp_mem n).1, hz.1.1], by linarith [(hp_mem n).2, hz.1.2]⟩
  have hKE : (K ∩ (Icc (-B) (B + 1) \ t₁)).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hK_t₁ : K ⊆ t₁ := fun y hyK ↦ by
      by_contra hyt₁; exact h_empty.subset ⟨hyK, hK_sub hyK, hyt₁⟩
    have h_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      (hF_vol.trans (hK_vol.symm.trans_le ((measure_mono hK_t₁).trans ht₁_le)))
    norm_num at h_real
  obtain ⟨_, ⟨z, hzF, rfl⟩, hyE⟩ := hKE
  have h1 : |g_tilde (u n + (s n + z)) - g_raw (u n)| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hN₁ n (le_max_left _ _) (s n + z) hyE
  have h2 : |g_tilde (u n + s n + z) - g_raw (u n + s n)| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hN₂ n (le_max_right _ _) z hzF
  have h_eq : g_raw (u n + s n) - g_raw (u n) =
      (g_tilde (u n + (s n + z)) - g_raw (u n)) -
        (g_tilde (u n + s n + z) - g_raw (u n + s n)) := by
    rw [add_assoc]; ring
  exact lt_irrefl ε ((hp_dist n).trans_lt (h_eq ▸ (abs_sub _ _).trans_lt (by linarith)))

private lemma tendstoUniformlyOn_log_exp_sub_raw {f_π L : ℝ → ℝ} {β : ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) (B : ℝ) :
    TendstoUniformlyOn
      (fun u s ↦ Real.log (rawSlowVar f_π β (Real.exp (u + s))) -
        Real.log (rawSlowVar f_π β (Real.exp u)))
      (fun _ ↦ 0) atTop (Icc (-B) B) := by
  have h_ae := aemeasurable_rawSlowVar hf_int β
  have h_raw := hL.of_isEquivalent (rawSlowVar_isEquivalent hf_edge)
  let g_raw : ℝ → ℝ := fun u ↦ Real.log (rawSlowVar f_π β (Real.exp u))
  let g_tilde : ℝ → ℝ := fun u ↦ Real.log (h_ae.mk (rawSlowVar f_π β) (Real.exp u))
  have hg_meas : Measurable g_tilde :=
    Real.measurable_log.comp (h_ae.measurable_mk.comp Real.measurable_exp)
  have hg_ae : g_tilde =ᵐ[volume] g_raw :=
    (quasiMeasurePreserving_exp.ae_eq_comp h_ae.ae_eq_mk.symm).mono fun u hu ↦ by
      dsimp only [g_tilde, g_raw, Function.comp_apply] at hu ⊢; rw [hu]
  refine tendstoUniformlyOn_sub_of_aemeasurable hg_meas hg_ae (fun s ↦ ?_) B
  have h_log :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp (h_raw.tendsto_div (Real.exp_pos s))
  rw [Function.comp_def, Real.log_one] at h_log
  refine (h_log.comp Real.tendsto_exp_atTop).congr' ?_
  have h_pos_s : ∀ᶠ x in atTop, 0 < rawSlowVar f_π β (Real.exp s * x) :=
    (tendsto_id.const_mul_atTop (Real.exp_pos s)).eventually h_raw.eventually_pos
  filter_upwards [Real.tendsto_exp_atTop.eventually h_raw.eventually_pos,
    Real.tendsto_exp_atTop.eventually h_pos_s] with u hu hus
  dsimp only [Function.comp_apply, g_raw]
  rw [add_comm u s, Real.exp_add, Real.log_div hus.ne' hu.ne']

private lemma tendstoUniformlyOn_div_raw {f_π L : ℝ → ℝ} {β : ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun x c ↦ rawSlowVar f_π β (c * x) / rawSlowVar f_π β x)
      (fun _ ↦ 1) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · have h_raw := hL.of_isEquivalent (rawSlowVar_isEquivalent hf_edge)
    let B : ℝ := max |Real.log a| |Real.log b|
    have h_unif_g := tendstoUniformlyOn_log_exp_sub_raw hf_int hL hf_edge B
    rw [Metric.tendstoUniformlyOn_iff] at h_unif_g ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_exp⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_exp.continuousAt (x := 0)) ε hε
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (h_unif_g δ hδ_pos)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h_raw.eventually_pos
    refine eventually_atTop.mpr ⟨max (max 1 (Real.exp U₀)) (max T₀ (T₀ / a)), fun x hx c hc ↦ ?_⟩
    have hx_pos : 0 < x :=
      zero_lt_one.trans_le (((le_max_left _ _).trans (le_max_left _ _)).trans hx)
    have hc_pos : 0 < c := ha.trans_le hc.1
    have hLx : 0 < rawSlowVar f_π β x :=
      hT₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
    have hLcx : 0 < rawSlowVar f_π β (c * x) := hT₀ (c * x)
      (((div_le_iff₀ ha).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hx)).trans
        (by nlinarith [hc.1]))
    have hlog_x : U₀ ≤ Real.log x := by
      rw [← Real.log_exp U₀]
      exact Real.log_le_log (Real.exp_pos U₀)
        (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
    have hlog_c : Real.log c ∈ Icc (-B) B :=
      ⟨by linarith [Real.log_le_log ha hc.1, neg_abs_le (Real.log a),
            le_max_left |Real.log a| |Real.log b|],
       by linarith [Real.log_le_log hc_pos hc.2, le_abs_self (Real.log b),
            le_max_right |Real.log a| |Real.log b|]⟩
    have h_step := hU₀ (Real.log x) hlog_x (Real.log c) hlog_c
    rw [dist_comm] at h_step
    have h_exp_step := hδ_exp h_step
    rw [Real.exp_zero, dist_comm, Real.exp_sub, add_comm (Real.log x) (Real.log c), Real.exp_add,
      Real.exp_log hx_pos, Real.exp_log hc_pos, Real.exp_log hLcx, Real.exp_log hLx] at h_exp_step
    exact h_exp_step
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

private lemma abs_mul_mul_sub_one_lt {u v w δ ε : ℝ} (hδ : δ ≤ 1 / 2) (hδε : 6 * δ ≤ ε)
    (hu : |u - 1| < δ) (hv : |v - 1| < δ) (hw : |w - 1| < δ) :
    |u * v * w - 1| < ε := by
  have hv_abs : |v| < 3 / 2 := by
    calc |v| = |(v - 1) + 1| := by ring_nf
      _ ≤ |v - 1| + 1 := abs_add_le _ _ |>.trans (by norm_num)
      _ < δ + 1 := by linarith
      _ ≤ 3 / 2 := by linarith
  have hw_abs : |w| < 3 / 2 := by
    calc |w| = |(w - 1) + 1| := by ring_nf
      _ ≤ |w - 1| + 1 := abs_add_le _ _ |>.trans (by norm_num)
      _ < δ + 1 := by linarith
      _ ≤ 3 / 2 := by linarith
  have h_id : u * v * w - 1 = (u - 1) * (v * w) + (v - 1) * w + (w - 1) := by ring
  rw [h_id]
  have h_tri : |(u - 1) * (v * w) + (v - 1) * w + (w - 1)| ≤
      |u - 1| * (|v| * |w|) + |v - 1| * |w| + |w - 1| := by
    calc |(u - 1) * (v * w) + (v - 1) * w + (w - 1)|
        ≤ |(u - 1) * (v * w) + (v - 1) * w| + |w - 1| := abs_add_le _ _
      _ ≤ |u - 1| * |v * w| + |v - 1| * |w| + |w - 1| := by
          gcongr; exact (abs_add_le _ _).trans (by simp [abs_mul])
      _ = |u - 1| * (|v| * |w|) + |v - 1| * |w| + |w - 1| := by rw [abs_mul]
  have hδ0 : 0 < δ := (abs_nonneg _).trans_lt hu
  have hvw : |v| * |w| < 9 / 4 := by nlinarith [abs_nonneg v, abs_nonneg w]
  have h1 : |u - 1| * (|v| * |w|) < δ * (9 / 4) :=
    mul_lt_mul'' hu hvw (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : |v - 1| * |w| < δ * (3 / 2) :=
    mul_lt_mul'' hv hw_abs (abs_nonneg _) (abs_nonneg _)
  linarith

private lemma tendstoUniformlyOn_div_of_edge {f_π L : ℝ → ℝ} {β : ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun x c ↦ L (c * x) / L x) (fun _ ↦ 1) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · have h_equiv : rawSlowVar f_π β ~[atTop] L := rawSlowVar_isEquivalent hf_edge
    have h_raw := hL.of_isEquivalent h_equiv
    have h_div1 : Tendsto (fun x ↦ rawSlowVar f_π β x / L x) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one hL.eventually_ne_zero).mp h_equiv
    have h_div2 : Tendsto (fun y ↦ L y / rawSlowVar f_π β y) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one h_raw.eventually_ne_zero).mp h_equiv.symm
    have h_unif_raw := tendstoUniformlyOn_div_raw hf_int hL hf_edge ha (b := b)
    rw [Metric.tendstoUniformlyOn_iff] at h_unif_raw ⊢
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 6)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (hL.eventually_ne_zero.and (h_raw.eventually_ne_zero.and
        (h_div1.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ))))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (h_raw.eventually_ne_zero.and (h_div2.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ)))
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (h_unif_raw δ hδ)
    refine eventually_atTop.mpr ⟨max (max 0 (max T₁ T₃)) (T₂ / a), fun x hx c hc ↦ ?_⟩
    have hx_nn : 0 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    have hx₁ : T₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans hx)
    have hx₃ : T₃ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_left _ _).trans hx)
    have hcx_ge : T₂ ≤ c * x := by
      have hax : T₂ ≤ a * x := by
        rw [mul_comm]; exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)
      exact hax.trans (mul_le_mul_of_nonneg_right hc.1 hx_nn)
    obtain ⟨hLx, hrx, hw⟩ := hT₁ x hx₁
    obtain ⟨hrcx, hu⟩ := hT₂ (c * x) hcx_ge
    have hv := hT₃ x hx₃ c hc
    rw [Real.dist_eq] at hu hw
    rw [Real.dist_eq, abs_sub_comm] at hv
    rw [Real.dist_eq, abs_sub_comm]
    have h_ident : L (c * x) / L x =
        (L (c * x) / rawSlowVar f_π β (c * x)) *
          (rawSlowVar f_π β (c * x) / rawSlowVar f_π β x) *
          (rawSlowVar f_π β x / L x) := by
      field_simp [hLx, hrx, hrcx]
    rw [h_ident]
    exact abs_mul_mul_sub_one_lt (min_le_left _ _) (by linarith [min_le_right (1 / 2) (ε / 6)])
      hu hv hw
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

private lemma exists_potter_bound_raw {f_π L : ℝ → ℝ} {β : ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    {A : ℝ} (hA : 1 < A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ x ≥ T, 0 < rawSlowVar f_π β x) ∧
      ∀ x ≥ T, ∀ y ≥ T,
        rawSlowVar f_π β y / rawSlowVar f_π β x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  have h_raw := hL.of_isEquivalent (rawSlowVar_isEquivalent hf_edge)
  let g : ℝ → ℝ := fun u ↦ Real.log (rawSlowVar f_π β (Real.exp u))
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_log_exp_sub_raw hf_int hL hf_edge 1)
    (min δ (Real.log A)) (lt_min hδ (Real.log_pos hA)))
  have h_unit : ∀ w ≥ U₁, ∀ s ∈ Icc (0 : ℝ) 1, |g (w + s) - g w| ≤ min δ (Real.log A) := by
    intro w hw s hs
    have hd := hU₁ w hw s ⟨by linarith [hs.1], hs.2⟩
    rw [Real.dist_eq, zero_sub, abs_neg] at hd; exact hd.le
  have h_pair : ∀ u ≥ U₁, ∀ v ≥ u, |g v - g u| ≤ δ * (v - u) + Real.log A := fun u hu v huv ↦ by
    have hstep := Asymptotics.abs_sub_le_nat_add_of_unit_bound
      (fun w hw ↦ (h_unit w hw 1 ⟨zero_le_one, le_rfl⟩).trans (min_le_left _ _))
      (fun w hw r hr ↦ (h_unit w hw r hr).trans (min_le_right _ _)) hu huv
    have hk_le : (⌊v - u⌋₊ : ℝ) ≤ v - u := Nat.floor_le (sub_nonneg.mpr huv)
    nlinarith
  have h_symm : ∀ u ≥ U₁, ∀ v ≥ U₁, |g v - g u| ≤ δ * |v - u| + Real.log A := fun u hu v hv ↦ by
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]; exact h_pair u hu v huv
    · rw [abs_sub_comm, abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact h_pair v hv u hvu
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h_raw.eventually_pos
  let T : ℝ := max 1 (max T₀ (Real.exp U₁))
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hpos_T : ∀ x ≥ T, 0 < rawSlowVar f_π β x :=
    fun x hx ↦ hT₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  refine ⟨T, hT_pos, hpos_T, fun x hx y hy ↦ ?_⟩
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hy_pos : 0 < y := hT_pos.trans_le hy
  have hlog_x : U₁ ≤ Real.log x := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁) (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hlog_y : U₁ ≤ Real.log y := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁) (((le_max_right _ _).trans (le_max_right _ _)).trans hy)
  have h_bound := (le_abs_self _).trans (h_symm (Real.log x) hlog_x (Real.log y) hlog_y)
  dsimp only [g] at h_bound
  rw [Real.exp_log hx_pos, Real.exp_log hy_pos, ← Real.log_div hy_pos.ne' hx_pos.ne'] at h_bound
  have hyx_pos : 0 < y / x := div_pos hy_pos hx_pos
  have h_max : Real.exp (δ * |Real.log (y / x)|) ≤ max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
    rcases le_total 0 (Real.log (y / x)) with hlog | hlog
    · rw [abs_of_nonneg hlog, mul_comm, ← Real.rpow_def_of_pos hyx_pos]; exact le_max_left _ _
    · rw [abs_of_nonpos hlog, mul_neg, ← neg_mul, mul_comm (-δ), ← Real.rpow_def_of_pos hyx_pos]
      exact le_max_right _ _
  calc rawSlowVar f_π β y / rawSlowVar f_π β x
      = Real.exp (Real.log (rawSlowVar f_π β y) - Real.log (rawSlowVar f_π β x)) := by
        rw [Real.exp_sub, Real.exp_log (hpos_T y hy), Real.exp_log (hpos_T x hx)]
    _ ≤ Real.exp (δ * |Real.log (y / x)| + Real.log A) := Real.exp_le_exp.mpr h_bound
    _ = A * Real.exp (δ * |Real.log (y / x)|) := by
        rw [Real.exp_add, Real.exp_log (zero_lt_one.trans hA), mul_comm]
    _ ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) :=
        mul_le_mul_of_nonneg_left h_max (zero_lt_one.trans hA).le

private lemma exists_potter_bound_of_edge {f_π L : ℝ → ℝ} {β : ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    {A : ℝ} (hA : 1 < A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T > 0, (∀ x ≥ T, 0 < L x) ∧
      ∀ x ≥ T, ∀ y ≥ T, L y / L x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  let A₀ : ℝ := (1 + A) / 2
  have hA₀ : 1 < A₀ := by dsimp only [A₀]; linarith
  have hA₀_lt : A₀ < A := by dsimp only [A₀]; linarith
  let η : ℝ := min 1 ((A / A₀ - 1) / 3)
  have hη_pos : 0 < η :=
    lt_min zero_lt_one (div_pos (sub_pos.mpr ((one_lt_div (by linarith)).mpr hA₀_lt)) (by norm_num))
  have hη_prod : (1 + η) * (1 + η) * A₀ ≤ A := by
    have h1 : η ≤ 1 := min_le_left _ _
    have h2 : η ≤ (A / A₀ - 1) / 3 := min_le_right _ _
    have hsq : (1 + η) * (1 + η) ≤ A / A₀ := by
      calc (1 + η) * (1 + η) = 1 + 2 * η + η * η := by ring
        _ ≤ 1 + 2 * η + 1 * η := by gcongr
        _ = 1 + 3 * η := by ring
        _ ≤ 1 + 3 * ((A / A₀ - 1) / 3) := by gcongr
        _ = A / A₀ := by ring
    calc (1 + η) * (1 + η) * A₀ ≤ (A / A₀) * A₀ := by gcongr
      _ = A := div_mul_cancel₀ A (by linarith)
  obtain ⟨T₀, hT₀_pos, hpos_raw, hpot_raw⟩ :=
    exists_potter_bound_raw hf_int hL hf_edge hA₀ hδ
  have h_equiv : rawSlowVar f_π β ~[atTop] L := rawSlowVar_isEquivalent hf_edge
  have h_raw := hL.of_isEquivalent h_equiv
  have h_div1 : Tendsto (fun x ↦ rawSlowVar f_π β x / L x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hL.eventually_ne_zero).mp h_equiv
  have h_div2 : Tendsto (fun y ↦ L y / rawSlowVar f_π β y) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one h_raw.eventually_ne_zero).mp h_equiv.symm
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hL.eventually_pos.and (h_div1.eventually (Metric.ball_mem_nhds (1 : ℝ) hη_pos)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (h_div2.eventually (Metric.ball_mem_nhds (1 : ℝ) hη_pos))
  refine ⟨max T₀ (max T₁ T₂), lt_of_lt_of_le hT₀_pos (le_max_left _ _), ?_, fun x hx y hy ↦ ?_⟩
  · intro x hx
    exact (hT₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)).1
  · have hx₀ : T₀ ≤ x := (le_max_left _ _).trans hx
    have hy₀ : T₀ ≤ y := (le_max_left _ _).trans hy
    have hx₁ : T₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hy₂ : T₂ ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
    have hLx_pos : 0 < L x := (hT₁ x hx₁).1
    have hrx_pos : 0 < rawSlowVar f_π β x := hpos_raw x hx₀
    have hry_pos : 0 < rawSlowVar f_π β y := hpos_raw y hy₀
    have h1 : rawSlowVar f_π β x / L x ≤ 1 + η := by
      have hd := (hT₁ x hx₁).2
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self _).trans hd.le]
    have h2 : L y / rawSlowVar f_π β y ≤ 1 + η := by
      have hd := hT₂ y hy₂
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self _).trans hd.le]
    have h_ident : L y / L x =
        (L y / rawSlowVar f_π β y) * (rawSlowVar f_π β y / rawSlowVar f_π β x) *
          (rawSlowVar f_π β x / L x) := by
      field_simp [hLx_pos.ne', hrx_pos.ne', hry_pos.ne']
    have h_max_nn : 0 ≤ max ((y / x) ^ δ) ((y / x) ^ (-δ)) :=
      le_max_of_le_left (Real.rpow_nonneg (div_pos (hT₀_pos.trans_le hy₀)
        (hT₀_pos.trans_le hx₀)).le δ)
    calc L y / L x
        = (L y / rawSlowVar f_π β y) * (rawSlowVar f_π β y / rawSlowVar f_π β x) *
            (rawSlowVar f_π β x / L x) := h_ident
      _ ≤ (1 + η) * (A₀ * max ((y / x) ^ δ) ((y / x) ^ (-δ))) * (1 + η) := by
          refine mul_le_mul ?_ h1 (div_nonneg hrx_pos.le hLx_pos.le) (by positivity)
          refine mul_le_mul h2 (hpot_raw x hx₀ y hy₀) ?_ (by positivity)
          exact div_nonneg hry_pos.le hrx_pos.le
      _ = ((1 + η) * (1 + η) * A₀) * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by ring
      _ ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) :=
          mul_le_mul_of_nonneg_right hη_prod h_max_nn

/-- Polynomial dominance at $+\infty$: under the right-edge density assumption
$f_\pi(u) \sim (1 - u)^{\beta - 1} L((1 - u)^{-1})$, $\lim_{x \to \infty} x^\varepsilon L(x) =
\infty$ for every $\varepsilon > 0$. -/
theorem tendsto_rpow_mul_atTop_of_edge {f_π L : ℝ → ℝ} {β ε : ℝ} (hε : 0 < ε)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    Tendsto (fun x : ℝ ↦ x ^ ε * L x) atTop atTop := by
  obtain ⟨T, hT_pos, hpos, hpot⟩ :=
    exists_potter_bound_of_edge hf_int hL hf_edge one_lt_two (half_pos hε)
  let c : ℝ := L T * T ^ (ε / 2) / 2
  have hc_pos : 0 < c :=
    div_pos (mul_pos (hpos T le_rfl) (Real.rpow_pos_of_pos hT_pos _)) two_pos
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (half_pos hε)).const_mul_atTop hc_pos)
  filter_upwards [eventually_ge_atTop T] with x hx
  have hx_pos : 0 < x := hT_pos.trans_le hx
  have hLx_pos : 0 < L x := hpos x hx
  have h_up := hpot x hx T le_rfl
  have hTx_pos : 0 < T / x := div_pos hT_pos hx_pos
  rw [Asymptotics.max_rpow_eq_of_le_one hTx_pos ((div_le_one hx_pos).mpr hx) (half_pos hε),
    Real.rpow_neg hTx_pos.le, ← Real.inv_rpow hTx_pos.le, inv_div,
    Real.div_rpow hx_pos.le hT_pos.le] at h_up
  have h_low : L T * T ^ (ε / 2) / (2 * x ^ (ε / 2)) ≤ L x := by
    rw [div_le_iff₀ (mul_pos two_pos (Real.rpow_pos_of_pos hx_pos _))]
    have hTε_pos : 0 < T ^ (ε / 2) := Real.rpow_pos_of_pos hT_pos (ε / 2)
    have h_mul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hLx_pos).mp h_up) hTε_pos.le
    have h_cancel : 2 * (x ^ (ε / 2) / T ^ (ε / 2)) * L x * T ^ (ε / 2) =
        L x * (2 * x ^ (ε / 2)) := by field_simp [hTε_pos.ne']
    linarith
  calc c * x ^ (ε / 2)
      = x ^ ε * (L T * T ^ (ε / 2) / (2 * x ^ (ε / 2))) := by
        dsimp only [c]
        rw [show x ^ ε = x ^ (ε / 2) * x ^ (ε / 2) by rw [← Real.rpow_add hx_pos, add_halves]]
        field_simp [(Real.rpow_pos_of_pos hx_pos (ε / 2)).ne']
    _ ≤ x ^ ε * L x := mul_le_mul_of_nonneg_left h_low (Real.rpow_nonneg hx_pos.le ε)

/-- Polynomial decay at $+\infty$: under the right-edge density assumption
$f_\pi(u) \sim (1 - u)^{\beta - 1} L((1 - u)^{-1})$, $\lim_{x \to \infty} x^{-\varepsilon} L(x) =
0$ for every $\varepsilon > 0$. -/
theorem tendsto_rpow_neg_mul_nhds_zero_of_edge {f_π L : ℝ → ℝ} {β ε : ℝ} (hε : 0 < ε)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    Tendsto (fun x : ℝ ↦ x ^ (-ε) * L x) atTop (𝓝 0) := by
  obtain ⟨T, hT_pos, hpos, hpot⟩ :=
    exists_potter_bound_of_edge hf_int hL hf_edge one_lt_two (half_pos hε)
  let C : ℝ := 2 * L T / T ^ (ε / 2)
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-(ε / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (half_pos hε)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with x hx
    exact mul_nonneg (Real.rpow_nonneg (hT_pos.trans_le hx).le _) (hpos x hx).le
  · filter_upwards [eventually_ge_atTop T] with x hx
    have hx_pos : 0 < x := hT_pos.trans_le hx
    have hLT_pos : 0 < L T := hpos T le_rfl
    have h1 : 1 ≤ x / T := (one_le_div hT_pos).mpr hx
    have h_up := hpot T le_rfl x hx
    rw [Asymptotics.max_rpow_eq_of_one_le h1 (half_pos hε),
      Real.div_rpow hx_pos.le hT_pos.le] at h_up
    have hLx_le : L x ≤ C * x ^ (ε / 2) := by
      have h_mul := (div_le_iff₀ hLT_pos).mp h_up
      dsimp only [C]
      calc L x ≤ 2 * (x ^ (ε / 2) / T ^ (ε / 2)) * L T := h_mul
        _ = (2 * L T / T ^ (ε / 2)) * x ^ (ε / 2) := by ring
    calc x ^ (-ε) * L x
        ≤ x ^ (-ε) * (C * x ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hLx_le (Real.rpow_nonneg hx_pos.le _)
      _ = C * (x ^ (-ε) * x ^ (ε / 2)) := by ring
      _ = C * x ^ (-(ε / 2)) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring

/-- Power reparametrization preserves slow variation: $x \mapsto L(x^\gamma)$ is slowly varying
for every $\gamma > 0$. -/
theorem isSlowlyVarying_comp_rpow_of_edge {L : ℝ → ℝ} {γ : ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hγ : 0 < γ) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ L (x ^ γ)) := by
  refine Asymptotics.isSlowlyVarying_iff.mpr ⟨?_, fun c hc ↦ ?_⟩
  · exact (tendsto_rpow_atTop hγ).eventually hL.eventually_pos
  · refine ((hL.tendsto_div (Real.rpow_pos_of_pos hc γ)).comp (tendsto_rpow_atTop hγ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [Real.mul_rpow hc.le hx.le]

private lemma tendsto_natFloor_div_atTop :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hdiv : (x - 1) / x ≤ (⌊x⌋₊ : ℝ) / x := div_le_div_of_nonneg_right hlt.le hx.le
    have heq : (x - 1) / x = 1 - x⁻¹ := by field_simp [hx.ne']
    rwa [heq] at hdiv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)

/-- Discrete-floor power reparametrization preserves slow variation under the right-edge density
assumption: $x \mapsto L(\lfloor x \rfloor_+^\gamma)$ is slowly varying for every $\gamma > 0$. -/
theorem isSlowlyVarying_comp_natFloor_rpow_of_edge {f_π L : ℝ → ℝ} {β γ : ℝ} (hγ : 0 < γ)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ L ((⌊x⌋₊ : ℝ) ^ γ)) := by
  have h_rpow : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ L (x ^ γ)) :=
    isSlowlyVarying_comp_rpow_of_edge hL hγ
  refine h_rpow.of_isEquivalent (Asymptotics.isEquivalent_of_tendsto_one ?_)
  let c : ℝ → ℝ := fun x ↦ ((⌊x⌋₊ : ℝ) / x) ^ γ
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hpow := (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero)).tendsto.comp
      tendsto_natFloor_div_atTop
    simpa only [Function.comp_def, Real.one_rpow] using hpow
  have hc_mem : ∀ᶠ x in atTop, c x ∈ Icc (1 / 2 : ℝ) 2 :=
    hc_lim.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  have h_unif := tendstoUniformlyOn_div_of_edge hf_int hL hf_edge (a := 1 / 2) (b := 2)
    (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h_unif ε hε)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hγ).eventually_ge_atTop Y)
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hc_mem
  refine ⟨max 1 (max X₁ X₂), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hx₁ : X₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx₂ : X₂ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have h_mul : c x * x ^ γ = (⌊x⌋₊ : ℝ) ^ γ := by
    dsimp only [c]
    rw [← Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) hx_pos.le) hx_pos.le,
      div_mul_cancel₀ _ hx_pos.ne']
  simpa only [Pi.div_apply, h_mul, Real.dist_eq, abs_sub_comm] using
    hY (x ^ γ) (hX₁ x hx₁) (c x) (hX₂ x hx₂)

/-! ### 2. Abelian Right-Edge Integral Asymptotic -/

private lemma tail_integral_Ioc_isLittleO {f_π L : ℝ → ℝ} {β A : ℝ} (hβ : 0 < β)
    (hA0 : 0 < A) (hA1 : A < 1) (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    (fun a : ℝ ↦ ∫ u in Ioc (0 : ℝ) A, u ^ a * f_π u) =o[atTop]
      fun a : ℝ ↦ Real.Gamma β * a ^ (-β) * L a := by
  have h_bound : (fun a : ℝ ↦ ∫ u in Ioc (0 : ℝ) A, u ^ a * f_π u) =O[atTop]
      fun a : ℝ ↦ A ^ a := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    have h_int_ua : IntegrableOn (fun u ↦ u ^ a * f_π u) (Ioc (0 : ℝ) A) volume :=
      (integrableOn_rpow_mul hf_int ha).mono_set (Ioc_subset_Ioo_right hA1)
    have h_int_f : IntegrableOn f_π (Ioc (0 : ℝ) A) volume :=
      (integrableOn_of_integral_eq_one hf_int).mono_set (Ioc_subset_Ioo_right hA1)
    have h_nn : 0 ≤ ∫ u in Ioc (0 : ℝ) A, u ^ a * f_π u :=
      setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        mul_nonneg (Real.rpow_nonneg hu.1.le a) (hf_nn u ⟨hu.1, hu.2.trans_lt hA1⟩)
    have h_le1 : ∫ u in Ioc (0 : ℝ) A, u ^ a * f_π u ≤ ∫ u in Ioc (0 : ℝ) A, A ^ a * f_π u :=
      setIntegral_mono_on h_int_ua (h_int_f.const_mul (A ^ a)) measurableSet_Ioc fun u hu ↦
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu.1.le hu.2 ha)
          (hf_nn u ⟨hu.1, hu.2.trans_lt hA1⟩)
    have h_le2 : ∫ u in Ioc (0 : ℝ) A, f_π u ≤ ∫ u in Ioo (0 : ℝ) 1, f_π u :=
      setIntegral_mono_set (integrableOn_of_integral_eq_one hf_int)
        (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)
        (Eventually.of_forall (Ioc_subset_Ioo_right hA1))
    have h_fin : ∫ u in Ioc (0 : ℝ) A, u ^ a * f_π u ≤ A ^ a := by
      calc ∫ u in Ioc (0 : ℝ) A, u ^ a * f_π u
          ≤ A ^ a * ∫ u in Ioc (0 : ℝ) A, f_π u := by
            simpa only [integral_const_mul] using h_le1
        _ ≤ A ^ a * 1 := mul_le_mul_of_nonneg_left (hf_int ▸ h_le2) (Real.rpow_nonneg hA0.le a)
        _ = A ^ a := mul_one _
    rw [Real.norm_eq_abs, abs_of_nonneg h_nn, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hA0.le a)]
    exact h_fin
  have h_little : (fun a : ℝ ↦ A ^ a) =o[atTop] fun a : ℝ ↦ Real.Gamma β * a ^ (-β) * L a := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with a ha hLa hzero
      exact False.elim (mul_ne_zero (mul_ne_zero (Real.Gamma_pos_of_pos hβ).ne'
        (Real.rpow_pos_of_pos ha (-β)).ne') hLa.ne' hzero)
    · have h_num : Tendsto (fun a : ℝ ↦ a ^ (β + 1) * A ^ a) atTop (𝓝 0) := by
        have h_exp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β + 1) (-Real.log A)
          (neg_pos.mpr (Real.log_neg hA0 hA1))
        refine h_exp.congr fun a ↦ ?_
        rw [Real.rpow_def_of_pos hA0]; congr 2; ring
      have h_den : Tendsto (fun a : ℝ ↦ (Real.Gamma β * (a ^ (1 : ℝ) * L a))⁻¹) atTop (𝓝 0) := by
        have h_mul := (tendsto_rpow_mul_atTop_of_edge zero_lt_one hf_int hL hf_edge).const_mul_atTop
          (Real.Gamma_pos_of_pos hβ)
        exact tendsto_inv_atTop_zero.comp h_mul
      have h_prod := h_num.mul h_den
      rw [mul_zero] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with a ha hLa
      have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
      have ha1 : a ^ (1 : ℝ) = a := Real.rpow_one a
      have ha_add : a ^ (β + 1) = a ^ β * a := by
        rw [Real.rpow_add ha, Real.rpow_one]
      have ha_neg : a ^ (-β) = (a ^ β)⁻¹ := Real.rpow_neg ha.le β
      rw [ha1, ha_add, ha_neg]
      field_simp [hΓ, hLa.ne', ha.ne', (Real.rpow_pos_of_pos ha β).ne']
  exact h_bound.trans_isLittleO h_little

private lemma one_sub_div_rpow_le_exp_neg {a y : ℝ} (ha : 0 < a) (hya : y < a) :
    (1 - y / a) ^ a ≤ Real.exp (-y) := by
  have hpos : 0 < 1 - y / a := sub_pos.mpr ((div_lt_one ha).mpr hya)
  have hlog : Real.log (1 - y / a) ≤ -(y / a) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hmul : Real.log (1 - y / a) * a ≤ -y := by
    have := mul_le_mul_of_nonneg_right hlog ha.le
    rwa [neg_mul, div_mul_cancel₀ _ ha.ne'] at this
  rw [Real.rpow_def_of_pos hpos]
  exact Real.exp_le_exp.mpr hmul

private lemma tendsto_one_sub_div_atTop_nhdsLT_one {y : ℝ} (hy : 0 < y) :
    Tendsto (fun a : ℝ ↦ 1 - y / a) atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact sub_lt_self 1 (div_pos hy ha)

private lemma setIntegral_Ioo_eq_scaled {f_π : ℝ → ℝ} {A a : ℝ}
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1) (ha : 0 < a) (hA0 : 0 < A) :
    (∫ u in Ioo A 1, u ^ a * f_π u =
      a⁻¹ * ∫ y in Ioo (0 : ℝ) (a * (1 - A)), (1 - y / a) ^ a * f_π (1 - y / a)) ∧
      IntegrableOn (fun y ↦ a⁻¹ * ((1 - y / a) ^ a * f_π (1 - y / a)))
        (Ioo (0 : ℝ) (a * (1 - A))) volume := by
  let φ : ℝ → ℝ := fun y ↦ 1 - y / a
  have h_img : φ '' Ioo (0 : ℝ) (a * (1 - A)) = Ioo A 1 := by
    ext u
    simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨y, ⟨hy0, hya⟩, rfl⟩
      have hdiv1 : 0 < y / a := div_pos hy0 ha
      have hdiv2 : y / a < 1 - A := (div_lt_iff₀ ha).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨huA, hu1⟩
      refine ⟨a * (1 - u), ⟨mul_pos ha (sub_pos.mpr hu1), mul_lt_mul_of_pos_left (by linarith) ha⟩,
        ?_⟩
      rw [mul_div_cancel_left₀ _ ha.ne', sub_sub_cancel]
  have h_deriv : ∀ y ∈ Ioo (0 : ℝ) (a * (1 - A)), HasDerivWithinAt φ (-a⁻¹)
      (Ioo (0 : ℝ) (a * (1 - A))) y := fun y _ ↦
    ((((hasDerivAt_id y).div_const a).const_sub 1).congr_deriv (by simp)).hasDerivWithinAt
  have h_inj : InjOn φ (Ioo (0 : ℝ) (a * (1 - A))) := fun y₁ _ y₂ _ h ↦ by
    dsimp only [φ] at h
    have heq : y₁ / a = y₂ / a := by linarith
    exact (div_left_inj₀ ha.ne').mp heq
  have h_int_u : IntegrableOn (fun u ↦ u ^ a * f_π u) (Ioo A 1) volume :=
    (integrableOn_rpow_mul hf_int ha.le).mono_set (Ioo_subset_Ioo_left hA0.le)
  have h_int_y : IntegrableOn (fun y ↦ a⁻¹ * ((1 - y / a) ^ a * f_π (1 - y / a)))
      (Ioo (0 : ℝ) (a * (1 - A))) volume := by
    have h_iff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo h_deriv
      h_inj (fun u ↦ u ^ a * f_π u)
    rw [h_img] at h_iff
    have h_abs : |-a⁻¹| = a⁻¹ := by rw [abs_neg, abs_of_pos (inv_pos.mpr ha)]
    simpa only [smul_eq_mul, h_abs, φ] using h_iff.mp h_int_u
  have h_eq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo h_deriv h_inj
    (fun u ↦ u ^ a * f_π u)
  rw [h_img] at h_eq
  have h_abs : |-a⁻¹| = a⁻¹ := by rw [abs_neg, abs_of_pos (inv_pos.mpr ha)]
  simp only [smul_eq_mul, h_abs, φ] at h_eq
  rw [integral_const_mul] at h_eq
  exact ⟨h_eq, h_int_y⟩

private lemma scaled_integrand_eq {f_π L : ℝ → ℝ} {β a y : ℝ}
    (ha : 0 < a) (hy : 0 < y) (hLa : L a ≠ 0) :
    (a ^ β / L a) * (a⁻¹ * ((1 - y / a) ^ a * f_π (1 - y / a))) =
      (1 - y / a) ^ a * y ^ (β - 1) * (f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a)) := by
  have h_pow : (y / a) ^ (β - 1) = y ^ (β - 1) / a ^ (β - 1) := Real.div_rpow hy.le ha.le (β - 1)
  have ha_sub : a ^ (β - 1) = a ^ β * a⁻¹ := by
    rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv]
  rw [h_pow, ha_sub]
  field_simp [hLa, ha.ne', (Real.rpow_pos_of_pos ha β).ne', (Real.rpow_pos_of_pos hy (β - 1)).ne']

private lemma scaled_integrand_bound {f_π L : ℝ → ℝ} {β ε x₀ A A₁ a y : ℝ}
    (hx₀ : 0 < x₀) (hA0 : 0 < A) (hA_x₀ : 1 - A ≤ x₀⁻¹) (hA_edge : A₁ < A)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_up : ∀ u ∈ Ioo A₁ 1, f_π u ≤ 2 * (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hpos_L : ∀ x ≥ x₀, 0 < L x)
    (hpot : ∀ x ≥ x₀, ∀ z ≥ x₀, L z / L x ≤ 2 * max ((z / x) ^ ε) ((z / x) ^ (-ε)))
    (ha : x₀ ≤ a) (hy : 0 < y) :
    ‖(Ioo (0 : ℝ) (a * (1 - A))).indicator
        (fun t ↦ (a ^ β / L a) * (a⁻¹ * ((1 - t / a) ^ a * f_π (1 - t / a)))) y‖ ≤
      4 * Real.exp (-y) * (y ^ (β - 1 + ε) + y ^ (β - 1 - ε)) := by
  have ha_pos : 0 < a := hx₀.trans_le ha
  have hLa_pos : 0 < L a := hpos_L a ha
  have h_dom_nn : 0 ≤ 4 * Real.exp (-y) * (y ^ (β - 1 + ε) + y ^ (β - 1 - ε)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (add_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hy.le _))
  by_cases hy_mem : y ∈ Ioo (0 : ℝ) (a * (1 - A))
  · rw [indicator_of_mem hy_mem, scaled_integrand_eq ha_pos hy hLa_pos.ne']
    have hya : y < a := by nlinarith [hy_mem.2, hA0]
    have hu_mem : 1 - y / a ∈ Ioo A 1 := by
      have hdiv1 : 0 < y / a := div_pos hy ha_pos
      have hdiv2 : y / a < 1 - A := (div_lt_iff₀ ha_pos).mpr (by linarith [hy_mem.2])
      exact ⟨by linarith, by linarith⟩
    have hu_01 : 1 - y / a ∈ Ioo (0 : ℝ) 1 := ⟨hA0.trans hu_mem.1, hu_mem.2⟩
    have hu_A1 : 1 - y / a ∈ Ioo A₁ 1 := ⟨hA_edge.trans hu_mem.1, hu_mem.2⟩
    have hR_nn : 0 ≤ f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a) :=
      div_nonneg (hf_nn _ hu_01)
        (mul_nonneg (Real.rpow_nonneg (div_pos hy ha_pos).le _) hLa_pos.le)
    have h_val_nn : 0 ≤ (1 - y / a) ^ a * y ^ (β - 1) *
        (f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one ha_pos).mpr hya.le)) a)
        (Real.rpow_nonneg hy.le _)) hR_nn
    rw [Real.norm_eq_abs, abs_of_nonneg h_val_nn]
    have h_exp : (1 - y / a) ^ a ≤ Real.exp (-y) := one_sub_div_rpow_le_exp_neg ha_pos hya
    have h_edge_u := hf_up (1 - y / a) hu_A1
    rw [sub_sub_cancel, inv_div] at h_edge_u
    have h_ay_ge : x₀ ≤ a / y := by
      have hy_le : y ≤ a * x₀⁻¹ := hy_mem.2.le.trans (mul_le_mul_of_nonneg_left hA_x₀ ha_pos.le)
      rw [le_div_iff₀ hy]
      calc x₀ * y ≤ x₀ * (a * x₀⁻¹) := mul_le_mul_of_nonneg_left hy_le hx₀.le
        _ = a := by field_simp [hx₀.ne']
    have h_pot := hpot a ha (a / y) h_ay_ge
    have h_ratio : (a / y) / a = y⁻¹ := by field_simp [ha_pos.ne', hy.ne']
    have h_inv1 : y⁻¹ ^ ε = y ^ (-ε) := by rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le]
    have h_inv2 : y⁻¹ ^ (-ε) = y ^ ε := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_mul hy.le, neg_one_mul, neg_neg]
    rw [h_ratio, h_inv1, h_inv2] at h_pot
    have h_max_le : max (y ^ (-ε)) (y ^ ε) ≤ y ^ ε + y ^ (-ε) :=
      max_le (le_add_of_nonneg_left (Real.rpow_nonneg hy.le ε))
        (le_add_of_nonneg_right (Real.rpow_nonneg hy.le (-ε)))
    have hR_le : f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a) ≤ 4 * (y ^ ε + y ^ (-ε)) := by
      have hden : 0 < (y / a) ^ (β - 1) * L a :=
        mul_pos (Real.rpow_pos_of_pos (div_pos hy ha_pos) _) hLa_pos
      have hR1 : f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a) ≤ 2 * (L (a / y) / L a) := by
        rw [div_le_iff₀ hden]
        calc f_π (1 - y / a) ≤ 2 * (y / a) ^ (β - 1) * L (a / y) := h_edge_u
          _ = 2 * (L (a / y) / L a) * ((y / a) ^ (β - 1) * L a) := by field_simp [hLa_pos.ne']
      calc f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a)
          ≤ 2 * (L (a / y) / L a) := hR1
        _ ≤ 2 * (2 * max (y ^ (-ε)) (y ^ ε)) := by gcongr
        _ ≤ 2 * (2 * (y ^ ε + y ^ (-ε))) := by gcongr
        _ = 4 * (y ^ ε + y ^ (-ε)) := by ring
    calc (1 - y / a) ^ a * y ^ (β - 1) * (f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a))
        ≤ Real.exp (-y) * y ^ (β - 1) * (4 * (y ^ ε + y ^ (-ε))) := by gcongr
      _ = 4 * Real.exp (-y) * (y ^ (β - 1) * y ^ ε + y ^ (β - 1) * y ^ (-ε)) := by ring
      _ = 4 * Real.exp (-y) * (y ^ (β - 1 + ε) + y ^ (β - 1 - ε)) := by
          rw [← Real.rpow_add hy, ← Real.rpow_add hy, sub_eq_add_neg (β - 1) ε]
  · rw [indicator_of_notMem hy_mem, norm_zero]
    exact h_dom_nn

private lemma tendsto_one_sub_inv_nhdsLT_one :
    Tendsto (fun u : ℝ ↦ (1 - u)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · have hlim : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub continuousAt_id.continuousWithinAt.tendsto
    simpa only [sub_self] using hlim
  · exact eventually_mem_nhdsWithin.mono fun u hu ↦ sub_pos.mpr hu

private lemma scaled_integrand_tendsto {f_π L : ℝ → ℝ} {β A y : ℝ}
    (hA1 : A < 1) (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) (hy : 0 < y) :
    Tendsto (fun a : ℝ ↦ (Ioo (0 : ℝ) (a * (1 - A))).indicator
      (fun t ↦ (a ^ β / L a) * (a⁻¹ * ((1 - t / a) ^ a * f_π (1 - t / a)))) y)
      atTop (𝓝 (Real.exp (-y) * y ^ (β - 1))) := by
  have h_pos_inv : ∀ᶠ u in 𝓝[<] (1 : ℝ), 0 < L (1 - u)⁻¹ :=
    tendsto_one_sub_inv_nhdsLT_one.eventually hL.eventually_pos
  have h_nz : ∀ᶠ u in 𝓝[<] (1 : ℝ), (1 - u) ^ (β - 1) * L (1 - u)⁻¹ ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin, h_pos_inv] with u hu hLu
    exact mul_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hu) _).ne' hLu.ne'
  have h_edge_ratio : Tendsto (fun u ↦ f_π u / ((1 - u) ^ (β - 1) * L (1 - u)⁻¹))
      (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one h_nz).mp hf_edge
  have h_edge_a : Tendsto (fun a : ℝ ↦ f_π (1 - y / a) / ((y / a) ^ (β - 1) * L (a / y)))
      atTop (𝓝 1) := by
    refine (h_edge_ratio.comp (tendsto_one_sub_div_atTop_nhdsLT_one hy)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a _
    dsimp only [Function.comp_apply]
    rw [sub_sub_cancel, inv_div]
  have hL_ratio : Tendsto (fun a : ℝ ↦ L (a / y) / L a) atTop (𝓝 1) := by
    refine (hL.tendsto_div (inv_pos.mpr hy)).congr fun a ↦ ?_
    rw [inv_mul_eq_div]
  have hR_lim : Tendsto (fun a : ℝ ↦ f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a))
      atTop (𝓝 1) := by
    have hprod := h_edge_a.mul hL_ratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
      (tendsto_one_sub_div_atTop_nhdsLT_one hy).eventually h_pos_inv] with a ha hLa hLay
    rw [sub_sub_cancel, inv_div] at hLay
    field_simp [hLa.ne', hLay.ne', (Real.rpow_pos_of_pos (div_pos hy ha) (β - 1)).ne']
  have h_exp_lim : Tendsto (fun a : ℝ ↦ (1 - y / a) ^ a) atTop (𝓝 (Real.exp (-y))) := by
    refine (Real.tendsto_one_add_div_rpow_exp (-y)).congr fun a ↦ ?_
    rw [neg_div, ← sub_eq_add_neg]
  have h_main_lim : Tendsto (fun a : ℝ ↦ (1 - y / a) ^ a * y ^ (β - 1) *
      (f_π (1 - y / a) / ((y / a) ^ (β - 1) * L a)))
      atTop (𝓝 (Real.exp (-y) * y ^ (β - 1))) := by
    simpa only [mul_one] using (h_exp_lim.mul_const (y ^ (β - 1))).mul hR_lim
  have h_ya_top : Tendsto (fun a : ℝ ↦ a * (1 - A)) atTop atTop :=
    tendsto_id.atTop_mul_const (sub_pos.mpr hA1)
  refine h_main_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos,
    h_ya_top.eventually_gt_atTop y] with a ha hLa hya
  rw [indicator_of_mem (mem_Ioo.mpr ⟨hy, hya⟩), scaled_integrand_eq ha hy hLa.ne']

private lemma tendsto_scaled_Ioo_integral {f_π L : ℝ → ℝ} {β ε x₀ A A₁ : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hεβ : ε < β) (hx₀ : 0 < x₀)
    (hA0 : 0 < A) (hA1 : A < 1) (hA_x₀ : 1 - A ≤ x₀⁻¹) (hA_edge : A₁ < A)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hf_up : ∀ u ∈ Ioo A₁ 1, f_π u ≤ 2 * (1 - u) ^ (β - 1) * L (1 - u)⁻¹)
    (hpos_L : ∀ x ≥ x₀, 0 < L x)
    (hpot : ∀ x ≥ x₀, ∀ z ≥ x₀, L z / L x ≤ 2 * max ((z / x) ^ ε) ((z / x) ^ (-ε))) :
    Tendsto (fun a : ℝ ↦ (a ^ β / L a) * ∫ u in Ioo A 1, u ^ a * f_π u)
      atTop (𝓝 (Real.Gamma β)) := by
  let F : ℝ → ℝ → ℝ := fun a ↦
    (Ioo (0 : ℝ) (a * (1 - A))).indicator
      (fun y ↦ (a ^ β / L a) * (a⁻¹ * ((1 - y / a) ^ a * f_π (1 - y / a))))
  let bound : ℝ → ℝ := fun y ↦ 4 * Real.exp (-y) * (y ^ (β - 1 + ε) + y ^ (β - 1 - ε))
  have hF_meas : ∀ᶠ a in atTop, AEStronglyMeasurable (F a) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [eventually_ge_atTop x₀] with a ha
    have ha_pos : 0 < a := hx₀.trans_le ha
    have h_int_y := (setIntegral_Ioo_eq_scaled hf_int ha_pos hA0).2
    have h_int_F : IntegrableOn
        (fun y ↦ (a ^ β / L a) * (a⁻¹ * ((1 - y / a) ^ a * f_π (1 - y / a))))
        (Ioo (0 : ℝ) (a * (1 - A))) volume := h_int_y.const_mul (a ^ β / L a)
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioi_self)]
    exact h_int_F.aestronglyMeasurable
  have hF_bound : ∀ᶠ a in atTop, ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ‖F a y‖ ≤ bound y := by
    filter_upwards [eventually_ge_atTop x₀] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact scaled_integrand_bound hx₀ hA0 hA_x₀ hA_edge hf_nn hf_up hpos_L hpot ha hy
  have h_bound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (β + ε - 1)) (Ioi 0) volume :=
      Real.GammaIntegral_convergent (by linarith)
    have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (β - ε - 1)) (Ioi 0) volume :=
      Real.GammaIntegral_convergent (by linarith)
    have h_sum : bound = fun y ↦
        4 * (Real.exp (-y) * y ^ (β + ε - 1) + Real.exp (-y) * y ^ (β - ε - 1)) := by
      ext y; dsimp only [bound]
      rw [show β + ε - 1 = β - 1 + ε by ring, show β - ε - 1 = β - 1 - ε by ring]
      ring
    rw [h_sum]
    exact (h1.add h2).const_mul 4
  have hF_lim : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun a ↦ F a y) atTop (𝓝 (Real.exp (-y) * y ^ (β - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact scaled_integrand_tendsto hA1 hL hf_edge hy
  have h_dct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    h_bound_int hF_lim
  rw [← Real.Gamma_eq_integral hβ] at h_dct
  refine h_dct.congr' ?_
  filter_upwards [eventually_ge_atTop x₀] with a ha
  have ha_pos : 0 < a := hx₀.trans_le ha
  have h_eq := (setIntegral_Ioo_eq_scaled hf_int ha_pos hA0).1
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  rw [integral_const_mul, integral_const_mul, ← h_eq]

/-- Abelian right-edge integral asymptotic: if $f_\pi$ is a nonnegative density on $(0, 1)$
integrating to $1$ and satisfying $f_\pi(u) \sim (1 - u)^{\beta - 1} L((1 - u)^{-1})$ as
$u \uparrow 1$ with $\beta > 0$ and $L$ slowly varying, then
$\int_0^1 u^a f_\pi(u)\,du \sim \Gamma(\beta) a^{-\beta} L(a)$ as $a \to \infty$. -/
theorem integral_rpow_mul_isEquivalent {f_π L : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    (fun a : ℝ ↦ ∫ u in Ioo (0 : ℝ) 1, u ^ a * f_π u) ~[atTop]
      fun a : ℝ ↦ Real.Gamma β * a ^ (-β) * L a := by
  let ε : ℝ := β / 2
  have hε : 0 < ε := half_pos hβ
  have hεβ : ε < β := half_lt_self hβ
  obtain ⟨x₀, hx₀, hpos_L, hpot⟩ := exists_potter_bound_of_edge hf_int hL hf_edge one_lt_two hε
  obtain ⟨φ, hφ_lim, hφ_eq⟩ := hf_edge.exists_eq_mul
  have h_ev : ∀ᶠ u in 𝓝[<] (1 : ℝ),
      f_π u ≤ 2 * (1 - u) ^ (β - 1) * L (1 - u)⁻¹ := by
    filter_upwards [hφ_eq, hφ_lim.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_mem_nhdsWithin,
      tendsto_one_sub_inv_nhdsLT_one.eventually hL.eventually_pos] with u hu hφ2 hu1 hLu
    have h_nonneg : 0 ≤ (1 - u) ^ (β - 1) * L (1 - u)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu1).le _) hLu.le
    calc f_π u = φ u * ((1 - u) ^ (β - 1) * L (1 - u)⁻¹) := hu
      _ ≤ 2 * ((1 - u) ^ (β - 1) * L (1 - u)⁻¹) := mul_le_mul_of_nonneg_right hφ2 h_nonneg
      _ = 2 * (1 - u) ^ (β - 1) * L (1 - u)⁻¹ := by ring
  obtain ⟨A₁, hA₁_lt, hA₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp h_ev
  let M : ℝ := max A₁ (max (1 / 2) (1 - x₀⁻¹))
  have hM_lt : M < 1 := max_lt hA₁_lt (max_lt (by norm_num) (sub_lt_self 1 (inv_pos.mpr hx₀)))
  let A : ℝ := (1 + M) / 2
  have hA_gt_M : M < A := by dsimp only [A]; linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num)
    ((le_max_left (1 / 2) _).trans ((le_max_right A₁ _).trans hA_gt_M.le))
  have hA1 : A < 1 := by dsimp only [A]; linarith
  have hA_edge : A₁ < A := (le_max_left _ _).trans_lt hA_gt_M
  have hA_x₀ : 1 - A ≤ x₀⁻¹ := by
    have : 1 - x₀⁻¹ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have h_small := tail_integral_Ioc_isLittleO hβ hA0 hA1 hf_nn hf_int hL hf_edge
  have h_main_lim := tendsto_scaled_Ioo_integral hβ hε hεβ hx₀ hA0 hA1 hA_x₀ hA_edge hf_nn
    hf_int hL hf_edge hA₁ hpos_L hpot
  have h_div_lim : Tendsto (fun a : ℝ ↦ (∫ u in Ioo A 1, u ^ a * f_π u) /
      (Real.Gamma β * a ^ (-β) * L a)) atTop (𝓝 1) := by
    have hΓ := (Real.Gamma_pos_of_pos hβ).ne'
    have h_div := h_main_lim.div_const (Real.Gamma β)
    rw [div_self hΓ] at h_div
    refine h_div.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop x₀] with a ha hax₀
    have ha_neg : a ^ (-β) = (a ^ β)⁻¹ := Real.rpow_neg ha.le β
    have hLa : L a ≠ 0 := (hpos_L a hax₀).ne'
    rw [ha_neg]
    field_simp [hΓ, hLa, (Real.rpow_pos_of_pos ha β).ne']
  have h_main := Asymptotics.isEquivalent_of_tendsto_one h_div_lim
  have h_split : (fun a : ℝ ↦ ∫ u in Ioo (0 : ℝ) 1, u ^ a * f_π u) =ᶠ[atTop]
      (fun a : ℝ ↦ (∫ u in Ioc (0 : ℝ) A, u ^ a * f_π u) +
        (∫ u in Ioo A 1, u ^ a * f_π u)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    have h_union : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) A ∪ Ioo A 1 := by
      ext u; simp only [mem_Ioo, mem_union, mem_Ioc]
      constructor
      · intro hu
        rcases le_or_gt u A with h | h <;> [left; right] <;> exact ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have h_disj : Disjoint (Ioc (0 : ℝ) A) (Ioo A 1) :=
      disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.2, h2.1]
    have h_int_a := integrableOn_rpow_mul hf_int ha
    rw [h_union, setIntegral_union h_disj measurableSet_Ioo
      (h_int_a.mono_set (Ioc_subset_Ioo_right hA1))
      (h_int_a.mono_set (Ioo_subset_Ioo_left hA0.le))]
  exact (h_small.add_isEquivalent h_main).congr_left h_split.symm

/-! ### 3. Discrete Weibull Lifetime Tail Asymptotics -/

/-- Lifetime tail asymptotic: under the right-edge density assumption
$f_\pi(u) \sim (1 - u)^{\beta - 1} L((1 - u)^{-1})$ as $u \uparrow 1$ with $\beta > 0$,
$\gamma > 0$, and $L$ slowly varying,
$G(k) \sim \Gamma(\beta) k^{-\gamma\beta} L(k^\gamma)$ as $k \to \infty$. -/
theorem tailG_isEquivalent {f_π L : ℝ → ℝ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    (fun k : ℕ ↦ tailG f_π γ k) ~[atTop]
      fun k : ℕ ↦ Real.Gamma β * (k : ℝ) ^ (-γ * β) * L ((k : ℝ) ^ γ) := by
  have h_int := integral_rpow_mul_isEquivalent hβ hf_nn hf_int hL hf_edge
  have h_pow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have h_comp := h_int.comp_tendsto h_pow
  refine h_comp.congr_left (Eventually.of_forall fun k ↦ ?_) |>.congr_right ?_
  · dsimp only [Function.comp_apply]
    rw [tailG_def]
  · filter_upwards [eventually_ge_atTop (0 : ℕ)] with k _
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg k), mul_neg, neg_mul]

/-- Regular variation of the discrete Weibull lifetime tail: under the right-edge density
assumption $f_\pi(u) \sim (1 - u)^{\beta - 1} L((1 - u)^{-1})$ as $u \uparrow 1$ with
$\beta > 0$, $\gamma > 0$, and $L$ slowly varying, $x \mapsto G(\lfloor x \rfloor_+)$ is
regularly varying at $+\infty$ with index $-\gamma\beta$. -/
theorem tailG_isRegularlyVarying {f_π L : ℝ → ℝ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f_π u)
    (hf_int : ∫ u in Ioo (0 : ℝ) 1, f_π u = 1)
    (hL : Asymptotics.IsSlowlyVarying L)
    (hf_edge : f_π ~[𝓝[<] 1] fun u ↦ (1 - u) ^ (β - 1) * L (1 - u)⁻¹) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ tailG f_π γ ⌊x⌋₊) (-γ * β) := by
  have h_tail := (tailG_isEquivalent hβ hγ hf_nn hf_int hL hf_edge).comp_tendsto
    (tendsto_nat_floor_atTop (α := ℝ))
  have h_rpow_floor : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) ^ (-γ * β)) ~[atTop] fun x : ℝ ↦ x ^ (-γ * β) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hpow := (Real.continuousAt_rpow_const 1 (-γ * β) (Or.inl one_ne_zero)).tendsto.comp
      tendsto_natFloor_div_atTop
    rw [Function.comp_def, Real.one_rpow] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, Pi.div_apply]
    exact Real.div_rpow (Nat.cast_nonneg _) hx.le (-γ * β)
  have h_eq : (fun x : ℝ ↦ tailG f_π γ ⌊x⌋₊) ~[atTop]
      fun x : ℝ ↦ x ^ (-γ * β) * (Real.Gamma β * L ((⌊x⌋₊ : ℝ) ^ γ)) := by
    have h_const := (Asymptotics.IsEquivalent.refl (l := atTop)
      (u := fun _ : ℝ ↦ Real.Gamma β)).mul h_rpow_floor
    have h_mul := h_const.mul (Asymptotics.IsEquivalent.refl (l := atTop)
      (u := fun x : ℝ ↦ L ((⌊x⌋₊ : ℝ) ^ γ)))
    refine h_tail.trans (h_mul.congr_right (Eventually.of_forall fun x ↦ ?_))
    dsimp only [Pi.mul_apply]
    ring
  have h_sv : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.Gamma β * L ((⌊x⌋₊ : ℝ) ^ γ)) :=
    (isSlowlyVarying_comp_natFloor_rpow_of_edge hγ hf_int hL hf_edge).const_mul
      (Real.Gamma_pos_of_pos hβ)
  exact (h_sv.rpow_mul (-γ * β)).of_isEquivalent h_eq

end Papers.arxiv_2606_11068
