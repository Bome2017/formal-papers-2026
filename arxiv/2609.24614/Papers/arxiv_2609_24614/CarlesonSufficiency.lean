module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.Lp.WeakStarExt
public import Papers.arxiv_2609_24614.BoxUniqueness

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Carleson Box Sufficiency in Theorem 1.2 (Section 4.2)

Formalizes Lemma 4.2 (`\label{lem:boxblowup}`, `\label{eq:scaledphi}`) and the sufficiency
implication of Theorem 1.2 (`\label{eq:boximpliesdisk}`) of Guangfu Cao, Li He, and Shuqing
Zhang, *Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Rescaled upper half-plane symbols** (`carlesonBlowupFun`, `carlesonBlowupLp`): for
   $\theta \in \mathbb{R}$ and $h > 0$, $F_{\theta,h}(x,t) = \varphi((1 - ht)e^{i(\theta + hx)})$
   on $\mathbb{R} \times (0, 1/h)$ and $0$ otherwise, with
   $\|F_{\theta,h}\|_{L^\infty(\mathbb{H})} \le \|\varphi\|_{L^\infty(\mathbb{D})}$.
2. **Lemma 4.2 (`\label{lem:boxblowup}`)**: every sequence $F_{\theta_n, h_n}$ admits a weak-$*$
   convergent subsequence in $L^\infty(\mathbb{H})$
   (`exists_subseq_weakStarTendsto_carlesonBlowup`); if $\sup_\theta |C_h\varphi(\theta)| \to 0$
   as $h \to 0^+$ and $h_n \to 0^+$, then every weak-$*$ convergent subsequence has limit $0$
   (`weakStarTendsto_zero_of_subseq_carlesonBlowup`), and the full sequence converges weak-$*$ to
   $0$ (`weakStarTendsto_carlesonBlowup_zero`).
3. **Sufficiency in Theorem 1.2 (`\label{eq:boximpliesdisk}`)**: if
   $\sup_\theta |C_h\varphi(\theta)| \to 0$ as $h \to 0^+$, then $M_\rho\varphi(a) \to 0$ as
   $|a| \to 1^-$ for every $\rho \in (0, 1)$
   (`tendsto_bergmanDiskAvgFun_zero_of_uniform_carlesonBoxAvg`), and the Bergman metric disk
   averages vanish as $|a| \to 1^-$ for every $r > 0$
   (`tendsto_bergmanMetricAvgFun_zero_of_uniform_carlesonBoxAvg`).

## Source correspondence

* `arXiv:2609.24614`:
  - Section 4.2, Lemma 4.2 (`\label{lem:boxblowup}`, `\label{eq:scaledphi}`,
    `\label{eq:scaledbox}`): `carlesonBlowupFun`, `carlesonBlowupLp`,
    `norm_carlesonBlowupLp_le`, `exists_subseq_weakStarTendsto_carlesonBlowup`,
    `weakStarTendsto_zero_of_subseq_carlesonBlowup`, `weakStarTendsto_carlesonBlowup_zero`.
  - Section 4.2, Sufficiency in Theorem 1.2 (`\label{eq:boximpliesdisk}`, `\label{eq:regionL1}`,
    `\label{eq:weightboxL1}`): `tendsto_bergmanDiskAvgFun_zero_of_uniform_carlesonBoxAvg`,
    `tendsto_bergmanMetricAvgFun_zero_of_uniform_carlesonBoxAvg`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_24614

/-! ### 1. Rescaled Upper Half-Plane Symbols and Polar Change of Variables -/

section BlowupSymbol

private def blowupCoord (θ h : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((1 - h * p.2 : ℝ) : ℂ) * Complex.exp (((θ + h * p.1 : ℝ) : ℂ) * Complex.I)

private lemma measurable_blowupCoord (θ h : ℝ) : Measurable (blowupCoord θ h) := by
  unfold blowupCoord; fun_prop

private lemma measurable_polarCoord : Measurable Complex.polarCoord := by
  rw [show (Complex.polarCoord : ℂ → ℝ × ℝ) = fun z ↦ (‖z‖, Complex.arg z) from
    funext Complex.polarCoord_apply]
  exact continuous_norm.measurable.prodMk Complex.measurable_arg

private lemma measurable_polarCoord_symm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
  rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
    fun q ↦ (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) from
    funext fun q ↦ by simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]]
  fun_prop

private lemma blowupCoord_mem_ball {θ h : ℝ} (hh0 : 0 < h) {p : ℝ × ℝ} (hp1 : 0 < p.2)
    (hp2 : p.2 < 1 / h) : blowupCoord θ h p ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, blowupCoord, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg (by have := (lt_div_iff₀ hh0).mp hp2; linarith)]
  nlinarith

private lemma blowupCoord_eq_polarCoord_symm {θ h : ℝ} (k : ℤ) (p : ℝ × ℝ) :
    blowupCoord θ h p =
      Complex.polarCoord.symm (1 - h * p.2, θ + h * p.1 - 2 * (k : ℝ) * Real.pi) := by
  have hexp : Complex.exp (((θ + h * p.1 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((θ + h * p.1 - 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [show ((θ + h * p.1 : ℝ) : ℂ) * Complex.I =
        ((θ + h * p.1 - 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I +
          (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [blowupCoord, Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin, hexp]

private def diskRotate (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp (θ * Complex.I) * z
  invFun z := Complex.exp (-(θ * Complex.I)) * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by
    dsimp only; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv z := by
    dsimp only; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  norm_map' z := by
    change ‖Complex.exp (θ * Complex.I) * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma diskRotate_blowupCoord (θ h : ℝ) (p : ℝ × ℝ) :
    diskRotate θ (blowupCoord 0 h p) = blowupCoord θ h p := by
  change Complex.exp (θ * Complex.I) *
      (((1 - h * p.2 : ℝ) : ℂ) * Complex.exp (((0 + h * p.1 : ℝ) : ℂ) * Complex.I)) =
    ((1 - h * p.2 : ℝ) : ℂ) * Complex.exp (((θ + h * p.1 : ℝ) : ℂ) * Complex.I)
  rw [← mul_left_comm, ← Complex.exp_add]; congr 3; push_cast; ring

private lemma measurePreserving_diskRotate (θ : ℝ) :
    MeasurePreserving (diskRotate θ) Complex.diskAreaMeasure Complex.diskAreaMeasure := by
  have hmp := (diskRotate θ).measurePreserving.restrict_preimage
    (s := ball (0 : ℂ) 1) measurableSet_ball
  rw [show (diskRotate θ) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 by
    ext z; simp only [mem_preimage, mem_ball_zero_iff, (diskRotate θ).norm_map]] at hmp
  rw [Complex.diskAreaMeasure_def]; exact hmp.smul_measure _

private lemma volume_Ioo_prod_lt_top (a b c d : ℝ) : volume (Ioo a b ×ˢ Ioo c d) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top

private lemma integrableOn_Ioo_prod_of_bdd {a b c d M : ℝ} {F : ℝ × ℝ → ℂ}
    (hF : AEStronglyMeasurable F (volume.restrict (Ioo a b ×ˢ Ioo c d)))
    (hbdd : ∀ q ∈ Ioo a b ×ˢ Ioo c d, ‖F q‖ ≤ M) : IntegrableOn F (Ioo a b ×ˢ Ioo c d) :=
  (integrableOn_const (volume_Ioo_prod_lt_top a b c d).ne (C := M)).mono' hF
    (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo) hbdd)

private def scaleMeasEquiv {h : ℝ} (hh0 : 0 < h) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (1 - h * p.2, h * p.1)
  invFun q := (q.2 / h, (1 - q.1) / h)
  left_inv p := by ext <;> simp [mul_div_cancel_left₀ _ hh0.ne']
  right_inv q := by ext <;> simp [mul_div_cancel₀ _ hh0.ne']
  measurable_toFun :=
    (measurable_const.sub (measurable_const.mul measurable_snd)).prodMk
      (measurable_const.mul measurable_fst)
  measurable_invFun :=
    (measurable_snd.div_const h).prodMk ((measurable_const.sub measurable_fst).div_const h)

private lemma setIntegral_prod_linear_scale_of_bdd {h : ℝ} (hh0 : 0 < h) (a b : ℝ)
    (F : ℝ × ℝ → ℂ) (hF_meas : Measurable F) {M : ℝ}
    (hF_bdd : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, ‖F q‖ ≤ M) :
    ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo a b, F q = (h ^ 2 : ℝ) •
      ∫ p in Ioo (a / h) (b / h) ×ˢ Ioo (0 : ℝ) (1 / h), F (1 - h * p.2, h * p.1) := by
  have hmem : ∀ x t, x ∈ Ioo (a / h) (b / h) → t ∈ Ioo (0 : ℝ) (1 / h) →
      (1 - h * t, h * x) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b := fun x t hx ht ↦
    ⟨⟨by have := (lt_div_iff₀ hh0).mp ht.2; linarith, by nlinarith [ht.1]⟩,
     ⟨by linarith [mul_comm x h, (div_lt_iff₀ hh0).mp hx.1],
      by linarith [mul_comm x h, (lt_div_iff₀ hh0).mp hx.2]⟩⟩
  have hF_comp_int : IntegrableOn (fun p : ℝ × ℝ ↦ F (1 - h * p.2, h * p.1))
      (Ioo (a / h) (b / h) ×ˢ Ioo (0 : ℝ) (1 / h)) :=
    integrableOn_Ioo_prod_of_bdd
      (hF_meas.comp (scaleMeasEquiv hh0).measurable).aestronglyMeasurable
      fun p hp ↦ hF_bdd _ (hmem p.1 p.2 hp.1 hp.2)
  have hinner : ∀ s : ℝ, ∫ α in Ioo a b, F (s, α) =
      h • ∫ x in Ioo (a / h) (b / h), F (s, h * x) := fun s ↦ by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    have hmul := Measure.integral_comp_mul_left
      (fun α ↦ (Ioo a b).indicator (fun y ↦ F (s, y)) α) h
    have hcongr : (fun x ↦ (Ioo a b).indicator (fun y ↦ F (s, y)) (h * x)) =
        (Ioo (a / h) (b / h)).indicator (fun x ↦ F (s, h * x)) := funext fun x ↦ by
      by_cases hx : x ∈ Ioo (a / h) (b / h)
      · rw [indicator_of_mem (mem_Ioo.mpr ⟨by linarith [mul_comm x h, (div_lt_iff₀ hh0).mp hx.1],
          by linarith [mul_comm x h, (lt_div_iff₀ hh0).mp hx.2]⟩), indicator_of_mem hx]
      · rw [indicator_of_notMem fun h' ↦ hx ⟨(div_lt_iff₀ hh0).mpr
            (by linarith [mul_comm x h, h'.1]),
          (lt_div_iff₀ hh0).mpr (by linarith [mul_comm x h, h'.2])⟩, indicator_of_notMem hx]
    rw [hcongr, abs_inv, abs_of_pos hh0] at hmul
    rw [hmul, smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]
  let G : ℝ → ℂ := fun s ↦ ∫ x in Ioo (a / h) (b / h), F (s, h * x)
  have houter : ∫ s in Ioo (0 : ℝ) 1, G s = h • ∫ t in Ioo (0 : ℝ) (1 / h), G (1 - h * t) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    have hadd : ∫ t, (Ioo (0 : ℝ) 1).indicator G (1 - h * t) =
        ∫ u, (Ioo (0 : ℝ) 1).indicator G ((-h) * u) := by
      rw [← integral_add_right_eq_self (μ := volume)
        (fun u ↦ (Ioo (0 : ℝ) 1).indicator G ((-h) * u)) (-1 / h)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      field_simp [hh0.ne']; ring
    have hmul := Measure.integral_comp_mul_left (fun s ↦ (Ioo (0 : ℝ) 1).indicator G s) (-h)
    have hcongr : (fun t ↦ (Ioo (0 : ℝ) 1).indicator G (1 - h * t)) =
        (Ioo (0 : ℝ) (1 / h)).indicator (fun t ↦ G (1 - h * t)) := funext fun t ↦ by
      by_cases ht : t ∈ Ioo (0 : ℝ) (1 / h)
      · rw [indicator_of_mem (mem_Ioo.mpr ⟨by have := (lt_div_iff₀ hh0).mp ht.2; linarith,
          by nlinarith [ht.1]⟩), indicator_of_mem ht]
      · rw [indicator_of_notMem fun h' ↦ ht ⟨by nlinarith [h'.2],
          (lt_div_iff₀ hh0).mpr (by linarith [h'.1])⟩, indicator_of_notMem ht]
    rw [hcongr] at hadd; rw [abs_inv, abs_neg, abs_of_pos hh0] at hmul
    rw [hadd, hmul, smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]
  have hprod_eq :
      (volume.restrict (Ioo (0 : ℝ) (1 / h))).prod (volume.restrict (Ioo (a / h) (b / h))) =
        volume.restrict (Ioo (0 : ℝ) (1 / h) ×ˢ Ioo (a / h) (b / h)) := by
    rw [Measure.volume_eq_prod]; refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hinter : (s ×ˢ t) ∩ (Ioo (0 : ℝ) (1 / h) ×ˢ Ioo (a / h) (b / h)) =
        (s ∩ Ioo (0 : ℝ) (1 / h)) ×ˢ (t ∩ Ioo (a / h) (b / h)) := by
      ext ⟨x, y⟩; simp [and_left_comm, and_assoc]
    rw [Measure.prod_prod, Measure.restrict_apply hs, Measure.restrict_apply ht,
      Measure.restrict_apply (hs.prod ht), hinter, Measure.prod_prod]
  rw [Measure.volume_eq_prod,
    setIntegral_prod _ (integrableOn_Ioo_prod_of_bdd hF_meas.aestronglyMeasurable hF_bdd),
    setIntegral_prod (fun p : ℝ × ℝ ↦ F (1 - h * p.2, h * p.1)) hF_comp_int]
  simp_rw [hinner]; rw [integral_smul, houter, smul_smul, sq]; congr 1
  refine integral_integral_swap ?_
  change Integrable (fun q : ℝ × ℝ ↦ F (1 - h * q.1, h * q.2)) _; rw [hprod_eq]
  exact integrableOn_Ioo_prod_of_bdd
    (hF_meas.comp (measurable_const.sub (measurable_const.mul measurable_fst) |>.prodMk
      (measurable_const.mul measurable_snd))).aestronglyMeasurable
    fun q hq ↦ hF_bdd _ (hmem q.2 q.1 hq.2 hq.1)

private lemma measurableSet_blowupCoord_image {θ h : ℝ} (hh0 : 0 < h) {E : Set (ℝ × ℝ)}
    (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Ioo (-Real.pi / h) (Real.pi / h) ×ˢ Ioo (0 : ℝ) (1 / h)) :
    MeasurableSet (blowupCoord θ h '' E) := by
  have him_eq : blowupCoord θ h '' E = (diskRotate θ) '' (blowupCoord 0 h '' E) := by
    rw [← Set.image_comp]; congr 1; exact funext fun p ↦ (diskRotate_blowupCoord θ h p).symm
  have hsub_t : (scaleMeasEquiv hh0) '' E ⊆ Complex.polarCoord.target := by
    rintro _ ⟨p, hp, rfl⟩; have hp' := hE_sub hp
    change (1 - h * p.2, h * p.1) ∈ Complex.polarCoord.target
    have hlt : h * p.2 < 1 := by have := (lt_div_iff₀ hh0).mp hp'.2.2; rwa [mul_comm] at this
    exact ⟨sub_pos.mpr hlt, by linarith [mul_comm p.1 h, (div_lt_iff₀ hh0).mp hp'.1.1],
      by linarith [mul_comm p.1 h, (lt_div_iff₀ hh0).mp hp'.1.2]⟩
  have hb0 : ∀ p : ℝ × ℝ, blowupCoord 0 h p = Complex.polarCoord.symm (scaleMeasEquiv hh0 p) :=
    fun p ↦ by simpa [scaleMeasEquiv] using blowupCoord_eq_polarCoord_symm (θ := 0) (h := h) 0 p
  have him0 : blowupCoord 0 h '' E =
      Complex.polarCoord.source ∩ Complex.polarCoord ⁻¹' ((scaleMeasEquiv hh0) '' E) := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩
      have hpq : scaleMeasEquiv hh0 p ∈ (scaleMeasEquiv hh0) '' E := ⟨p, hp, rfl⟩
      rw [hb0]; exact ⟨Complex.polarCoord.map_target (hsub_t hpq),
        by rw [mem_preimage, Complex.polarCoord.right_inv (hsub_t hpq)]; exact hpq⟩
    · rintro ⟨hzs, p, hp, hp_eq⟩; refine ⟨p, hp, ?_⟩
      rw [hb0, hp_eq, Complex.polarCoord.left_inv hzs]
  rw [him_eq, show (⇑(diskRotate θ) '' (blowupCoord 0 h '' E)) =
      (diskRotate θ).toHomeomorph.toMeasurableEquiv '' (blowupCoord 0 h '' E) from rfl,
    (diskRotate θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image, him0]
  exact Complex.polarCoord.open_source.measurableSet.inter (measurable_polarCoord
    ((scaleMeasEquiv hh0).measurableEmbedding.measurableSet_image.mpr hE_meas))

private lemma setIntegral_blowupCoord_mul_one_sub {θ h : ℝ} (hh0 : 0 < h)
    {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Ioo (-Real.pi / h) (Real.pi / h) ×ˢ Ioo (0 : ℝ) (1 / h))
    {g : ℂ → ℂ} (hg_meas : Measurable g) {M : ℝ} (hg_bdd : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    (((h ^ 2 / Real.pi : ℝ) : ℂ)) *
        ∫ p in E, g (blowupCoord θ h p) * (((1 - h * p.2 : ℝ) : ℂ)) =
      ∫ z in blowupCoord θ h '' E, g z ∂Complex.diskAreaMeasure := by
  suffices hzero : ∀ (f : ℂ → ℂ), Measurable f → (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) →
      (((h ^ 2 / Real.pi : ℝ) : ℂ)) *
          ∫ p in E, f (blowupCoord 0 h p) * (((1 - h * p.2 : ℝ) : ℂ)) =
        ∫ z in blowupCoord 0 h '' E, f z ∂Complex.diskAreaMeasure by
    have him_eq : blowupCoord θ h '' E = (diskRotate θ) '' (blowupCoord 0 h '' E) := by
      rw [← Set.image_comp]; congr 1; exact funext fun p ↦ (diskRotate_blowupCoord θ h p).symm
    have hrot := hzero (fun z ↦ g (diskRotate θ z))
      (hg_meas.comp (diskRotate θ).continuous.measurable)
      (fun z hz ↦ hg_bdd _ (by simpa [mem_ball_zero_iff, (diskRotate θ).norm_map] using hz))
    have hcongr : (∫ p in E, g (blowupCoord θ h p) * (((1 - h * p.2 : ℝ) : ℂ))) =
        ∫ p in E, g (diskRotate θ (blowupCoord 0 h p)) * (((1 - h * p.2 : ℝ) : ℂ)) :=
      setIntegral_congr_fun hE_meas fun p _ ↦ by rw [diskRotate_blowupCoord]
    have hmp_int := (measurePreserving_diskRotate θ).setIntegral_preimage_emb
      (diskRotate θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      g ((diskRotate θ) '' (blowupCoord 0 h '' E))
    rw [Set.preimage_image_eq _ (diskRotate θ).injective] at hmp_int
    rw [hcongr, hrot, him_eq, hmp_int]
  intro f hf_meas hf_bdd
  let L := scaleMeasEquiv hh0
  have hb0 : ∀ p : ℝ × ℝ, blowupCoord 0 h p = Complex.polarCoord.symm (L p) := fun p ↦ by
    simpa [L, scaleMeasEquiv] using blowupCoord_eq_polarCoord_symm (θ := 0) (h := h) 0 p
  have hL_image_sub : L '' E ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    rintro _ ⟨p, hp, rfl⟩; have hp' := hE_sub hp
    change (1 - h * p.2, h * p.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
    have hlt : h * p.2 < 1 := by have := (lt_div_iff₀ hh0).mp hp'.2.2; rwa [mul_comm] at this
    exact ⟨⟨sub_pos.mpr hlt, by nlinarith [hp'.2.1]⟩,
      ⟨by linarith [mul_comm p.1 h, (div_lt_iff₀ hh0).mp hp'.1.1],
       by linarith [mul_comm p.1 h, (lt_div_iff₀ hh0).mp hp'.1.2]⟩⟩
  have him_polar : blowupCoord 0 h '' E = Complex.polarCoord.symm '' (L '' E) := by
    rw [← Set.image_comp]; congr 1; exact funext hb0
  have him_sub_ball : blowupCoord 0 h '' E ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨p, hp, rfl⟩; exact blowupCoord_mem_ball hh0 (hE_sub hp).2.1 (hE_sub hp).2.2
  let T₀ : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let S₀ : Set (ℝ × ℝ) := Ioo (-Real.pi / h) (Real.pi / h) ×ˢ Ioo (0 : ℝ) (1 / h)
  let F : ℝ × ℝ → ℂ := fun q ↦
    (q.1 : ℂ) * (L '' E).indicator (fun w ↦ f (Complex.polarCoord.symm w)) q
  have hF_meas : Measurable F := Complex.measurable_ofReal.comp measurable_fst |>.mul
    ((hf_meas.comp measurable_polarCoord_symm).indicator
      (L.measurableEmbedding.measurableSet_image.mpr hE_meas))
  have hF_bdd : ∀ q ∈ T₀, ‖F q‖ ≤ max M 0 := fun q hq ↦ by
    dsimp only [F]; rw [norm_mul, Complex.norm_of_nonneg hq.1.1.le]
    by_cases hqL : q ∈ L '' E
    · rw [indicator_of_mem hqL]; obtain ⟨p, hp, rfl⟩ := hqL
      have hb : Complex.polarCoord.symm (L p) ∈ ball (0 : ℂ) 1 :=
        hb0 p ▸ blowupCoord_mem_ball hh0 (hE_sub hp).2.1 (hE_sub hp).2.2
      exact (mul_le_mul hq.1.2.le ((hf_bdd _ hb).trans (le_max_left M 0)) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    · rw [indicator_of_notMem hqL, norm_zero, mul_zero]; exact le_max_right M 0
  have hsc := setIntegral_prod_linear_scale_of_bdd hh0 (-Real.pi) Real.pi F hF_meas hF_bdd
  have hrhs_eq : ∫ p in S₀, F (1 - h * p.2, h * p.1) =
      ∫ p in E, f (blowupCoord 0 h p) * (((1 - h * p.2 : ℝ) : ℂ)) := by
    rw [← integral_indicator hE_meas,
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1; ext p; by_cases hpE : p ∈ E
    · rw [indicator_of_mem (hE_sub hpE), indicator_of_mem hpE]
      change ((1 - h * p.2 : ℝ) : ℂ) * (L '' E).indicator _ (L p) = _
      rw [indicator_of_mem (⟨p, hpE, rfl⟩ : L p ∈ L '' E), mul_comm, hb0]
    · have hpL : L p ∉ L '' E := fun ⟨q, hq, hqp⟩ ↦ hpE (L.injective hqp ▸ hq)
      rw [indicator_of_notMem hpE]
      by_cases hpS : p ∈ S₀
      · rw [indicator_of_mem hpS]; change ((1 - h * p.2 : ℝ) : ℂ) * (L '' E).indicator _ (L p) = 0
        rw [indicator_of_notMem hpL, mul_zero]
      · rw [indicator_of_notMem hpS]
  have hlhs_eq : ∫ q in T₀, F q =
      (Real.pi : ℂ) * ∫ z in blowupCoord 0 h '' E, f z ∂Complex.diskAreaMeasure := by
    have hcongr_pol : ∀ q ∈ Complex.polarCoord.target,
        q.1 • (blowupCoord 0 h '' E).indicator f (Complex.polarCoord.symm q) =
          T₀.indicator F q := fun q hq ↦ by
      rw [Complex.real_smul]; by_cases hqT : q ∈ T₀
      · rw [indicator_of_mem hqT]; dsimp only [F]; congr 1
        by_cases hqL : q ∈ L '' E
        · rw [indicator_of_mem (him_polar ▸ ⟨q, hqL, rfl⟩), indicator_of_mem hqL]
        · have hnot : Complex.polarCoord.symm q ∉ blowupCoord 0 h '' E := by
            rw [him_polar]; rintro ⟨w, hw, hwq⟩
            exact hqL (Complex.polarCoord.symm.injOn ⟨(hL_image_sub hw).1.1,
              (hL_image_sub hw).2.1, (hL_image_sub hw).2.2⟩ hq hwq ▸ hw)
          rw [indicator_of_notMem hnot, indicator_of_notMem hqL]
      · rw [indicator_of_notMem hqT]
        have hnot : Complex.polarCoord.symm q ∉ blowupCoord 0 h '' E := fun hm ↦ by
          have hb := mem_ball_zero_iff.mp (him_sub_ball hm)
          rw [Complex.polarCoord_symm_apply, norm_mul,
            Complex.norm_of_nonneg (mem_Ioi.mp hq.1).le] at hb
          have hexp1 : ‖(Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I‖ = 1 := by
            rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
              Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, mul_one] at hb
          exact hqT (mem_prod.mpr ⟨⟨hq.1, hb⟩, hq.2⟩)
        rw [indicator_of_notMem hnot, mul_zero]
    have hpol' : ∫ q in Complex.polarCoord.target, T₀.indicator F q =
        ∫ z, (blowupCoord 0 h '' E).indicator f z := by
      rw [← Complex.integral_comp_polarCoord_symm ((blowupCoord 0 h '' E).indicator f)]
      exact (setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hcongr_pol).symm
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_right.mpr fun q (hq : q ∈ T₀) ↦ (⟨hq.1.1, hq.2⟩ : q ∈ Complex.polarCoord.target)]
      at hpol'
    have him_meas := measurableSet_blowupCoord_image (θ := 0) hh0 hE_meas hE_sub
    rw [hpol', integral_indicator him_meas, Complex.diskAreaMeasure_def, Measure.restrict_smul,
      integral_smul_measure, Complex.real_smul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul,
      Measure.restrict_restrict him_meas, inter_eq_left.mpr him_sub_ball]
  rw [hrhs_eq] at hsc; rw [hlhs_eq, Complex.real_smul, Complex.ofReal_pow] at hsc
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div, div_eq_iff hpi_ne]
  linear_combination -hsc

private lemma ae_blowupCoord_mem_and_norm_le_zero {h : ℝ} (hh0 : 0 < h)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (univ ×ˢ Ioo (0 : ℝ) (1 / h)),
      blowupCoord 0 h p ∈ ball (0 : ℂ) 1 ∧ ‖φ (blowupCoord 0 h p)‖ ≤ ‖φ‖ := by
  let N : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ¬ ‖φ z‖ ≤ ‖φ‖}
  have hN_meas : MeasurableSet N := measurableSet_ball.inter
    (measurableSet_le (Lp.stronglyMeasurable φ).norm.measurable measurable_const).compl
  have hN_vol : volume N = 0 := by
    have h2 := Lp.ae_norm_le_norm_top φ; rw [ae_iff] at h2
    have hN_null : Complex.diskAreaMeasure N = 0 :=
      measure_mono_null (fun _ hz ↦ (mem_sep_iff.mp hz).2) h2
    rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.ofReal_eq_zero, inv_nonpos] at hN_null
    have h1 := hN_null.resolve_left (not_le.mpr Real.pi_pos)
    rwa [Measure.restrict_apply hN_meas,
      inter_eq_left.mpr fun _ hz ↦ (mem_sep_iff.mp hz).1] at h1
  let S₀ : Set (ℝ × ℝ) := Ioo (-Real.pi / h) (Real.pi / h) ×ˢ Ioo (0 : ℝ) (1 / h)
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ioo.prod measurableSet_Ioo
  have hS₀_null : ∀ α : ℝ, volume {p ∈ S₀ | blowupCoord α h p ∈ N} = 0 := fun α ↦ by
    have hsc := setIntegral_blowupCoord_mul_one_sub (θ := α) hh0 hS₀_meas (Subset.refl _)
      ((measurable_const (a := (1 : ℂ))).indicator hN_meas) (M := 1) fun z _ ↦ by
        by_cases hz : z ∈ N <;> simp [hz]
    have hrhs0 : ∫ z in blowupCoord α h '' S₀, N.indicator (fun _ ↦ (1 : ℂ)) z
        ∂Complex.diskAreaMeasure = 0 := by
      rw [← integral_indicator (measurableSet_blowupCoord_image hh0 hS₀_meas (Subset.refl _))]
      refine integral_eq_zero_of_ae ?_; rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) (by
        rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
          Measure.restrict_apply hN_meas,
          inter_eq_left.mpr fun _ h' ↦ (mem_sep_iff.mp h').1, hN_vol, mul_zero])
      by_contra hzN; simp [hzN] at hz
    rw [hrhs0] at hsc
    have hint0 : ∫ p in S₀, (N.indicator (fun _ ↦ (1 : ℝ)) (blowupCoord α h p)) *
        (1 - h * p.2) = 0 := by
      have heq : (fun p : ℝ × ℝ ↦ ((N.indicator (fun _ ↦ (1 : ℝ)) (blowupCoord α h p) *
          (1 - h * p.2) : ℝ) : ℂ)) =
          fun p ↦ N.indicator (fun _ ↦ (1 : ℂ)) (blowupCoord α h p) * (((1 - h * p.2 : ℝ) : ℂ)) :=
        funext fun p ↦ by by_cases hp : blowupCoord α h p ∈ N <;> simp [hp]
      have hof : (∫ p in S₀, ((N.indicator (fun _ ↦ (1 : ℝ)) (blowupCoord α h p) *
          (1 - h * p.2) : ℝ) : ℂ)) =
          ((∫ p in S₀, N.indicator (fun _ ↦ (1 : ℝ)) (blowupCoord α h p) *
            (1 - h * p.2) : ℝ) : ℂ) :=
        integral_ofReal (μ := volume.restrict S₀)
      exact Complex.ofReal_eq_zero.mp (by
        rw [← hof, heq]
        exact (mul_eq_zero.mp hsc).resolve_left (Complex.ofReal_ne_zero.mpr
          (div_ne_zero (pow_ne_zero 2 hh0.ne') Real.pi_ne_zero)))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hS₀_meas fun p hp ↦ mul_nonneg
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (by have := (lt_div_iff₀ hh0).mp hp.2.2; linarith [show h * p.2 = p.2 * h by ring]))
      ((integrableOn_const (volume_Ioo_prod_lt_top (-Real.pi / h) (Real.pi / h) 0 (1 / h)).ne
        (C := (1 : ℝ))).mono'
        ((((measurable_indicator_const_iff (1 : ℝ)).mpr hN_meas).comp
          (measurable_blowupCoord α h)).mul
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦ 1 - h * p.2)).aestronglyMeasurable
        (ae_restrict_of_forall_mem hS₀_meas fun p hp ↦ by
          have h1 : 0 ≤ 1 - h * p.2 := by
            have := (lt_div_iff₀ hh0).mp hp.2.2; linarith [show h * p.2 = p.2 * h by ring]
          rw [Real.norm_of_nonneg (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) h1)]
          exact (mul_le_mul (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
            (by nlinarith [hp.2.1]) h1 zero_le_one).trans_eq (one_mul _)))).mp hint0
    rw [EventuallyEq, ae_restrict_iff' hS₀_meas, ae_iff] at hae
    have hset_eq : {p ∈ S₀ | blowupCoord α h p ∈ N} =
        {a | ¬(a ∈ S₀ →
          N.indicator (fun _ ↦ (1 : ℝ)) (blowupCoord α h a) * (1 - h * a.2) = 0)} := by
      ext p; simp only [mem_ofPred_eq, not_imp]
      refine ⟨fun ⟨hpS, hpN⟩ ↦ ⟨hpS, fun h0 ↦ ?_⟩, fun ⟨hpS, hne⟩ ↦ ⟨hpS, ?_⟩⟩
      · rw [indicator_of_mem hpN, one_mul] at h0
        have := (lt_div_iff₀ hh0).mp hpS.2.2; linarith [show h * p.2 = p.2 * h by ring]
      · by_contra hpN; exact hne (by rw [indicator_of_notMem hpN, zero_mul])
    rw [hset_eq]; exact hae
  let U : ℤ → Set (ℝ × ℝ) := fun k ↦
    Ioo ((2 * (k : ℝ) * Real.pi - Real.pi) / h) ((2 * (k : ℝ) * Real.pi + Real.pi) / h) ×ˢ
      Ioo (0 : ℝ) (1 / h)
  have hUk_vol : ∀ k : ℤ, volume {p ∈ U k | blowupCoord 0 h p ∈ N} = 0 := fun k ↦ by
    let c : ℝ := 2 * (k : ℝ) * Real.pi / h
    have hb : ∀ q : ℝ × ℝ, blowupCoord 0 h (q.1 + c, q.2) =
        blowupCoord (2 * (k : ℝ) * Real.pi) h q := fun q ↦ by
      dsimp only [blowupCoord]; congr 3
      exact Complex.ofReal_inj.mpr (by dsimp only [c]; field_simp [hh0.ne']; ring)
    have hpre : (fun q : ℝ × ℝ ↦ (q.1 + c, q.2)) ⁻¹' {p ∈ U k | blowupCoord 0 h p ∈ N} =
        {q ∈ S₀ | blowupCoord (2 * (k : ℝ) * Real.pi) h q ∈ N} := by
      ext q; simp only [U, S₀, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioo, hb]
      have h1 : ∀ u : ℝ, (-Real.pi / h < u ↔ (2 * (k : ℝ) * Real.pi - Real.pi) / h < u + c) ∧
          (u < Real.pi / h ↔ u + c < (2 * (k : ℝ) * Real.pi + Real.pi) / h) := fun u ↦ by
        dsimp only [c]; constructor <;> constructor <;> intro h' <;> linarith [show
          (2 * (k : ℝ) * Real.pi - Real.pi) / h = -Real.pi / h + 2 * (k : ℝ) * Real.pi / h
            by ring,
          show (2 * (k : ℝ) * Real.pi + Real.pi) / h =
            Real.pi / h + 2 * (k : ℝ) * Real.pi / h by ring]
      have hq1 := h1 q.1; tauto
    have hmp : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1 + c, q.2)) volume volume :=
      (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸
        (measurePreserving_add_right volume c).prod (MeasurePreserving.id _)
    have hUk_meas : MeasurableSet (U k) := measurableSet_Ioo.prod measurableSet_Ioo
    have hset_meas : MeasurableSet {p ∈ U k | blowupCoord 0 h p ∈ N} :=
      hUk_meas.inter ((measurable_blowupCoord 0 h) hN_meas)
    rw [← hS₀_null (2 * (k : ℝ) * Real.pi), ← hpre,
      hmp.measure_preimage hset_meas.nullMeasurableSet]
  have hcov : univ ×ˢ Ioo (0 : ℝ) (1 / h) ⊆
      (⋃ k : ℤ, U k) ∪ ⋃ k : ℤ, ({(2 * (k : ℝ) * Real.pi + Real.pi) / h} ×ˢ univ) := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    let k : ℤ := ⌊(h * x + Real.pi) / (2 * Real.pi)⌋
    have hpi : 0 < 2 * Real.pi := by positivity
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ h * x + Real.pi :=
      (le_div_iff₀ hpi).mp (Int.floor_le _)
    have hk_lt : h * x + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
    by_cases hleft : (2 * (k : ℝ) * Real.pi - Real.pi) / h < x
    · exact Or.inl (mem_iUnion.mpr ⟨k, ⟨hleft,
        (lt_div_iff₀ hh0).mpr (by linarith [mul_comm x h])⟩, ht⟩)
    · refine Or.inr (mem_iUnion.mpr ⟨k - 1, ⟨?_, mem_univ t⟩⟩)
      have hge' : (2 * (k : ℝ) * Real.pi - Real.pi) / h ≤ x :=
        (div_le_iff₀ hh0).mpr (by linarith [mul_comm x h])
      push_cast; rw [show (2 * ((k : ℝ) - 1) * Real.pi + Real.pi) / h =
        (2 * (k : ℝ) * Real.pi - Real.pi) / h by ring]
      exact le_antisymm (not_lt.mp hleft) hge'
  have hline_null : volume (⋃ k : ℤ, ({(2 * (k : ℝ) * Real.pi + Real.pi) / h} ×ˢ univ)) = 0 :=
    measure_iUnion_null fun k ↦ by
      rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), Measure.prod_prod,
        Real.volume_singleton, zero_mul]
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo), ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_)
    (measure_union_null (measure_iUnion_null hUk_vol) hline_null)
  simp only [mem_ofPred_eq, not_imp] at hp
  rcases hcov hp.1 with h1 | h2
  · obtain ⟨k, hk⟩ := mem_iUnion.mp h1
    refine Or.inl (mem_iUnion.mpr ⟨k, hk, ?_⟩)
    by_contra hnot; exact hp.2 ⟨blowupCoord_mem_ball hh0 hk.2.1 hk.2.2,
      by by_contra hle; exact hnot ⟨blowupCoord_mem_ball hh0 hk.2.1 hk.2.2, hle⟩⟩
  · exact Or.inr h2

private lemma ae_blowupCoord_mem_and_norm_le (θ : ℝ) {h : ℝ} (hh0 : 0 < h)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (univ ×ˢ Ioo (0 : ℝ) (1 / h)),
      blowupCoord θ h p ∈ ball (0 : ℂ) 1 ∧ ‖φ (blowupCoord θ h p)‖ ≤ ‖φ‖ := by
  have hae0 := ae_blowupCoord_mem_and_norm_le_zero hh0 φ
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at hae0 ⊢
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + θ / h, p.2)) volume volume :=
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸
      (measurePreserving_add_right volume (θ / h)).prod (MeasurePreserving.id _)
  filter_upwards [hmp.quasiMeasurePreserving.ae hae0] with p hp hp_mem
  have hb : blowupCoord 0 h (p.1 + θ / h, p.2) = blowupCoord θ h p := by
    dsimp only [blowupCoord]; congr 3; push_cast; field_simp [hh0.ne']; ring
  rw [← hb]; exact hp ⟨mem_univ _, hp_mem.2⟩

/-- Rescaled upper half-plane symbol
$F_{\theta,h}(x,t) = \varphi((1 - ht)e^{i(\theta + hx)})$ for $0 < t < 1/h$ and `0` otherwise
(`\label{eq:scaledphi}`). -/
def carlesonBlowupFun (θ h : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 ∧ p.2 < 1 / h then
    φ (((1 - h * p.2 : ℝ) : ℂ) * Complex.exp (((θ + h * p.1 : ℝ) : ℂ) * Complex.I))
  else 0

theorem carlesonBlowupFun_def (θ h : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (p : ℝ × ℝ) :
    carlesonBlowupFun θ h φ p =
      if 0 < p.2 ∧ p.2 < 1 / h then
        φ (((1 - h * p.2 : ℝ) : ℂ) * Complex.exp (((θ + h * p.1 : ℝ) : ℂ) * Complex.I))
      else 0 := rfl

@[grind =]
theorem carlesonBlowupFun_apply_of_mem {θ h : ℝ} (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {p : ℝ × ℝ}
    (hp1 : 0 < p.2) (hp2 : p.2 < 1 / h) :
    carlesonBlowupFun θ h φ p =
      φ (((1 - h * p.2 : ℝ) : ℂ) * Complex.exp (((θ + h * p.1 : ℝ) : ℂ) * Complex.I)) := by
  rw [carlesonBlowupFun_def]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hp1, hp2⟩)

@[grind =]
theorem carlesonBlowupFun_apply_of_notMem {θ h : ℝ} (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {p : ℝ × ℝ} (hp : ¬(0 < p.2 ∧ p.2 < 1 / h)) :
    carlesonBlowupFun θ h φ p = 0 := by
  rw [carlesonBlowupFun_def]; exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hp h')

/-- Strong measurability of `carlesonBlowupFun θ h φ` on `ℝ × ℝ`. -/
theorem stronglyMeasurable_carlesonBlowupFun (θ h : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    StronglyMeasurable (carlesonBlowupFun θ h φ) := by
  have heq : carlesonBlowupFun θ h φ =
      (univ ×ˢ Ioo (0 : ℝ) (1 / h)).indicator (fun p ↦ φ (blowupCoord θ h p)) := by
    ext p; by_cases hp : 0 < p.2 ∧ p.2 < 1 / h
    · rw [carlesonBlowupFun_apply_of_mem φ hp.1 hp.2,
        indicator_of_mem (mem_prod.mpr ⟨mem_univ p.1, hp⟩)]; rfl
    · rw [carlesonBlowupFun_apply_of_notMem φ hp,
        indicator_of_notMem fun h' ↦ hp (mem_prod.mp h').2]
  rw [heq]
  exact ((Lp.stronglyMeasurable φ).comp_measurable (measurable_blowupCoord θ h)).indicator
    (MeasurableSet.univ.prod measurableSet_Ioo)

/-- Membership of `carlesonBlowupFun θ h φ` in `L^∞(ℍ)` (`upperHalfPlaneMeasure`) for `h > 0`. -/
theorem memLp_carlesonBlowupFun (θ h : ℝ) (hh0 : 0 < h) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    MemLp (carlesonBlowupFun θ h φ) ∞ upperHalfPlaneMeasure := by
  refine memLp_top_of_bound (stronglyMeasurable_carlesonBlowupFun θ h φ).aestronglyMeasurable
    ‖φ‖ ?_
  have hae := ae_blowupCoord_mem_and_norm_le θ hh0 φ
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at hae
  refine ae_restrict_of_ae (hae.mono fun p hp ↦ ?_)
  by_cases hp_strip : 0 < p.2 ∧ p.2 < 1 / h
  · rw [carlesonBlowupFun_apply_of_mem φ hp_strip.1 hp_strip.2]
    exact (hp ⟨mem_univ p.1, hp_strip⟩).2
  · rw [carlesonBlowupFun_apply_of_notMem φ hp_strip, norm_zero]; exact norm_nonneg φ

/-- Rescaled symbol `carlesonBlowupFun θ h φ` as an element of `Lp ℂ ∞ upperHalfPlaneMeasure`. -/
def carlesonBlowupLp (θ h : ℝ) (hh0 : 0 < h) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    Lp ℂ ∞ upperHalfPlaneMeasure :=
  (memLp_carlesonBlowupFun θ h hh0 φ).toLp (carlesonBlowupFun θ h φ)

theorem carlesonBlowupLp_def (θ h : ℝ) (hh0 : 0 < h) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    carlesonBlowupLp θ h hh0 φ =
      (memLp_carlesonBlowupFun θ h hh0 φ).toLp (carlesonBlowupFun θ h φ) := rfl

/-- Almost-everywhere equality between `carlesonBlowupLp θ h hh0 φ` and
`carlesonBlowupFun θ h φ`. -/
theorem carlesonBlowupLp_coeFn_ae (θ h : ℝ) (hh0 : 0 < h) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    (carlesonBlowupLp θ h hh0 φ : ℝ × ℝ → ℂ) =ᵐ[upperHalfPlaneMeasure]
      carlesonBlowupFun θ h φ :=
  (memLp_carlesonBlowupFun θ h hh0 φ).coeFn_toLp

/-- Uniform $L^\infty$ norm bound `‖carlesonBlowupLp θ h hh0 φ‖ ≤ ‖φ‖`. -/
theorem norm_carlesonBlowupLp_le (θ h : ℝ) (hh0 : 0 < h) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ‖carlesonBlowupLp θ h hh0 φ‖ ≤ ‖φ‖ := by
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg φ) ?_
  have hae := ae_blowupCoord_mem_and_norm_le θ hh0 φ
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at hae
  filter_upwards [carlesonBlowupLp_coeFn_ae θ h hh0 φ, ae_restrict_of_ae hae] with p hp_coe hp_bnd
  rw [hp_coe]
  by_cases hp_strip : 0 < p.2 ∧ p.2 < 1 / h
  · rw [carlesonBlowupFun_apply_of_mem φ hp_strip.1 hp_strip.2]
    exact (hp_bnd ⟨mem_univ p.1, hp_strip⟩).2
  · rw [carlesonBlowupFun_apply_of_notMem φ hp_strip, norm_zero]; exact norm_nonneg φ

private lemma setIntegral_blowupCoord_lp_mul_one_sub {θ h : ℝ} (hh0 : 0 < h)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {E : Set (ℝ × ℝ)} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Ioo (-Real.pi / h) (Real.pi / h) ×ˢ Ioo (0 : ℝ) (1 / h)) :
    (((h ^ 2 / Real.pi : ℝ) : ℂ)) *
        ∫ p in E, φ (blowupCoord θ h p) * (((1 - h * p.2 : ℝ) : ℂ)) =
      ∫ z in blowupCoord θ h '' E, φ z ∂Complex.diskAreaMeasure := by
  let B : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ‖φ z‖ ≤ ‖φ‖}
  have hB_meas : MeasurableSet B := measurableSet_ball.inter
    (measurableSet_le (Lp.stronglyMeasurable φ).norm.measurable measurable_const)
  have hcov := setIntegral_blowupCoord_mul_one_sub (θ := θ) hh0 hE_meas hE_sub
    ((Lp.stronglyMeasurable φ).measurable.indicator hB_meas) (M := ‖φ‖) fun z _ ↦ by
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz]; exact (mem_sep_iff.mp hz).2
      · rw [indicator_of_notMem hz, norm_zero]; exact norm_nonneg φ
  have hae := ae_blowupCoord_mem_and_norm_le θ hh0 φ
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at hae
  have h1 : (∫ p in E, B.indicator (fun z ↦ φ z) (blowupCoord θ h p) *
      (((1 - h * p.2 : ℝ) : ℂ))) =
      ∫ p in E, φ (blowupCoord θ h p) * (((1 - h * p.2 : ℝ) : ℂ)) :=
    setIntegral_congr_ae hE_meas (hae.mono fun p hp hpE ↦ by
      rw [indicator_of_mem (hp ⟨mem_univ p.1, (hE_sub hpE).2⟩)])
  have h2 : (∫ z in blowupCoord θ h '' E, B.indicator (fun z ↦ φ z) z ∂Complex.diskAreaMeasure) =
      ∫ z in blowupCoord θ h '' E, φ z ∂Complex.diskAreaMeasure :=
    setIntegral_congr_ae (measurableSet_blowupCoord_image hh0 hE_meas hE_sub)
      (by filter_upwards [Complex.ae_mem_ball_diskAreaMeasure, Lp.ae_norm_le_norm_top φ]
            with z hz1 hz2 _ using indicator_of_mem (mem_sep_iff.mpr ⟨hz1, hz2⟩) _)
  rwa [h1, h2] at hcov

end BlowupSymbol

/-! ### 2. Lemma 4.2: Weak-$*$ Sequential Compactness and Vanishing Blowup Limits -/

section BoxBlowup

/-- **Lemma 4.2 (`\label{lem:boxblowup}`, part 1)**: every sequence of rescaled upper half-plane
symbols `carlesonBlowupLp (θ n) (h n) (hh0 n) φ` admits a strictly monotone subsequence converging
weak-$*$ in `Lp ℂ ∞ upperHalfPlaneMeasure`. -/
theorem exists_subseq_weakStarTendsto_carlesonBlowup (θ h : ℕ → ℝ) (hh0 : ∀ n, 0 < h n)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ∃ F : Lp ℂ ∞ upperHalfPlaneMeasure, ‖F‖ ≤ ‖φ‖ ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        MeasureTheory.Lp.WeakStarTendsto
          (fun n ↦ carlesonBlowupLp (θ (ψ n)) (h (ψ n)) (hh0 (ψ n)) φ) atTop F := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 1 upperHalfPlaneMeasure) :=
    separableSpace_lp_one_upperHalfPlane
  exact MeasureTheory.Lp.exists_subseq_weakStarTendsto
    (fun n ↦ norm_carlesonBlowupLp_le (θ n) (h n) (hh0 n) φ)

private lemma setIntegral_carlesonBlowup_mul_one_sub {θ h : ℝ} (hh0 : 0 < h)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {x H : ℝ} (hH0 : 0 < H) (hHh1 : H * h < 1) :
    ∫ p in Ioo (x - H) (x + H) ×ˢ Ioo (0 : ℝ) H,
        carlesonBlowupFun θ h φ p * (((1 - h * p.2 : ℝ) : ℂ)) =
      (((2 * H ^ 2 * (1 - H * h / 2) : ℝ) : ℂ)) * carlesonBoxAvg (H * h) φ (θ + h * x) := by
  let R : Set (ℝ × ℝ) := Ioo (x - H) (x + H) ×ˢ Ioo (0 : ℝ) H
  let R₀ : Set (ℝ × ℝ) := Ioo (-H) H ×ˢ Ioo (0 : ℝ) H
  have hH_lt_inv : H < 1 / h := (lt_div_iff₀ hh0).mpr hHh1
  have hR_eq : ∫ p in R, carlesonBlowupFun θ h φ p * (((1 - h * p.2 : ℝ) : ℂ)) =
      ∫ p in R₀, φ (blowupCoord (θ + h * x) h p) * (((1 - h * p.2 : ℝ) : ℂ)) := by
    have hpre : (fun p : ℝ × ℝ ↦ (p.1 + x, p.2)) ⁻¹' R = R₀ := by
      ext p; simp only [R, R₀, mem_preimage, mem_prod, mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + x, p.2)) volume volume :=
      (Measure.volume_eq_prod (α := ℝ) (β := ℝ)) ▸
        (measurePreserving_add_right volume x).prod (MeasurePreserving.id _)
    rw [← hpre, ← hmp.setIntegral_preimage_emb
      ((MeasurableEquiv.addRight x).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding, hpre]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [carlesonBlowupFun_apply_of_mem φ (p := (p.1 + x, p.2)) hp.2.1 (hp.2.2.trans hH_lt_inv)]
    congr 2; dsimp only [blowupCoord]; congr 3; push_cast; ring
  have hR₀_sub : R₀ ⊆ Ioo (-Real.pi / h) (Real.pi / h) ×ˢ Ioo (0 : ℝ) (1 / h) := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
    exact ⟨⟨(div_lt_iff₀ hh0).mpr (by nlinarith [hu.1]),
      (lt_div_iff₀ hh0).mpr (by nlinarith [hu.2])⟩, ⟨ht.1, ht.2.trans hH_lt_inv⟩⟩
  have him_box : blowupCoord (θ + h * x) h '' R₀ = carlesonBox (θ + h * x) (H * h) := by
    ext z; constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      exact ⟨1 - h * t, ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩,
        θ + h * x + h * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, rfl⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨((t - (θ + h * x)) / h, (1 - s) / h), ⟨⟨(lt_div_iff₀ hh0).mpr (by linarith [ht.1]),
        (div_lt_iff₀ hh0).mpr (by linarith [ht.2])⟩,
        ⟨div_pos (by linarith [hs.2]) hh0, (div_lt_iff₀ hh0).mpr (by linarith [hs.1])⟩⟩, ?_⟩
      simp only [blowupCoord, mul_div_cancel₀ _ hh0.ne']
      congr 2
      · norm_cast; ring
      · congr 2; ring
  have hcov := setIntegral_blowupCoord_lp_mul_one_sub (θ := θ + h * x) hh0 φ
    (measurableSet_Ioo.prod measurableSet_Ioo) hR₀_sub
  rw [him_box] at hcov
  rw [hR_eq, carlesonBoxAvg_def,
    diskAreaMeasure_real_carlesonBox (θ + h * x) (mul_pos hH0 hh0) hHh1, ← hcov,
    ← mul_assoc, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hscal : (2 * H ^ 2 * (1 - H * h / 2)) *
      ((2 * (H * h) ^ 2 * (1 - H * h / 2) / Real.pi)⁻¹) * (h ^ 2 / Real.pi) = 1 := by
    have h1 : 1 - H * h / 2 ≠ 0 := by linarith
    have h2 : 2 - H * h ≠ 0 := by linarith
    field_simp [hH0.ne', hh0.ne', h1, h2, Real.pi_ne_zero]
  rw [hscal, Complex.ofReal_one, one_mul]

/-- **Lemma 4.2 (`\label{lem:boxblowup}`, part 2)**: if
`Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0)` and
`Tendsto h atTop (𝓝 0)` with `∀ n, 0 < h n`, then any weak-$*$ convergent subsequence of
`carlesonBlowupLp (θ n) (h n) (hh0 n) φ` has weak-$*$ limit `0`. -/
theorem weakStarTendsto_zero_of_subseq_carlesonBlowup
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hbox : Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0))
    {θ h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {F : Lp ℂ ∞ upperHalfPlaneMeasure}
    (hF : MeasureTheory.Lp.WeakStarTendsto
      (fun n ↦ carlesonBlowupLp (θ (ψ n)) (h (ψ n)) (hh0 (ψ n)) φ) atTop F) :
    F = 0 := by
  refine ae_eq_zero_of_box_integral_eq_zero fun x H hH0 ↦ ?_
  let R : Set (ℝ × ℝ) := Ioo (x - H) (x + H) ×ˢ Ioo (0 : ℝ) H
  have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hR_fin : volume R < ⊤ := volume_Ioo_prod_lt_top _ _ _ _
  let η : ℝ × ℝ → ℂ := R.indicator (fun _ ↦ (1 : ℂ))
  have hη_int : Integrable η upperHalfPlaneMeasure := upperHalfPlaneMeasure_def ▸
    ((integrableOn_const hR_fin.ne (C := (1 : ℂ))).integrable_indicator hR_meas).mono_measure
      Measure.restrict_le_self
  have hrest : upperHalfPlaneMeasure.restrict R = volume.restrict R := by
    rw [upperHalfPlaneMeasure_def, Measure.restrict_restrict hR_meas,
      inter_eq_left.mpr fun _ (hp : _ ∈ R) ↦ mem_upperHalfPlaneSet_iff.mpr (mem_prod.mp hp).2.1]
  have hF_pair : ∫ p, (F : ℝ × ℝ → ℂ) p * η p ∂upperHalfPlaneMeasure =
      ∫ u in Ioo (x - H) (x + H), ∫ t in Ioo (0 : ℝ) H, (F : ℝ × ℝ → ℂ) (u, t) := by
    have hprod : (fun p : ℝ × ℝ ↦ (F : ℝ × ℝ → ℂ) p * η p) = R.indicator (F : ℝ × ℝ → ℂ) :=
      funext fun p ↦ by by_cases hp : p ∈ R <;> simp [η, hp]
    rw [hprod, integral_indicator hR_meas, hrest, Measure.volume_eq_prod,
      setIntegral_prod _ ((integrableOn_const hR_fin.ne (C := ‖F‖)).mono'
        (Lp.stronglyMeasurable F).aestronglyMeasurable
        (hrest ▸ ae_restrict_of_ae (Lp.ae_norm_le_norm_top F)))]
  have hlim_pair : Tendsto (fun n ↦ ∫ p in R, carlesonBlowupFun (θ (ψ n)) (h (ψ n)) φ p)
      atTop (𝓝 (∫ u in Ioo (x - H) (x + H), ∫ t in Ioo (0 : ℝ) H, (F : ℝ × ℝ → ℂ) (u, t))) := by
    rw [← hF_pair]
    refine ((MeasureTheory.Lp.weakStarTendsto_iff_integrable.mp hF) η hη_int).congr fun n ↦ ?_
    let fn : ℝ × ℝ → ℂ := (carlesonBlowupLp (θ (ψ n)) (h (ψ n)) (hh0 (ψ n)) φ : ℝ × ℝ → ℂ)
    have hprod : (fun p : ℝ × ℝ ↦ fn p * η p) = R.indicator fn :=
      funext fun p ↦ by by_cases hp : p ∈ R <;> simp [η, hp]
    change ∫ p, fn p * η p ∂upperHalfPlaneMeasure = _
    rw [hprod, integral_indicator hR_meas, hrest]
    exact integral_congr_ae (hrest ▸ ae_restrict_of_ae (carlesonBlowupLp_coeFn_ae _ _ _ _))
  have hsub_lim : Tendsto (fun n ↦ h (ψ n)) atTop (𝓝 0) := hh_lim.comp hψ.tendsto_atTop
  have hbox_seq : Tendsto (fun n ↦ ⨆ α : ℝ, ‖carlesonBoxAvg (H * h (ψ n)) φ α‖) atTop (𝓝 0) :=
    hbox.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hsub_lim.const_mul H)
      (Eventually.of_forall fun n ↦ mul_pos hH0 (hh0 (ψ n))))
  have hlim_zero : Tendsto (fun n ↦ ∫ p in R, carlesonBlowupFun (θ (ψ n)) (h (ψ n)) φ p)
      atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n ↦ (2 * H ^ 2 * ⨆ α : ℝ, ‖carlesonBoxAvg (H * h (ψ n)) φ α‖) +
        h (ψ n) * (‖φ‖ * H * volume.real R)) atTop (𝓝 0) := by
      simpa using (hbox_seq.const_mul (2 * H ^ 2)).add
        (hsub_lim.mul_const (‖φ‖ * H * volume.real R))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim)
    filter_upwards [(tendsto_order.mp (by simpa using hsub_lim.const_mul H :
      Tendsto (fun n ↦ H * h (ψ n)) atTop (𝓝 0))).2 1 zero_lt_one] with n hHh1
    let hn := h (ψ n); let θn := θ (ψ n); have hhn0 : 0 < hn := hh0 (ψ n)
    have hae_bnd : ∀ᵐ p : ℝ × ℝ ∂volume.restrict R, ‖carlesonBlowupFun θn hn φ p‖ ≤ ‖φ‖ := by
      rw [ae_restrict_iff' hR_meas]
      have hae := ae_blowupCoord_mem_and_norm_le θn hhn0 φ
      rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at hae
      filter_upwards [hae] with p hp hpR
      rw [carlesonBlowupFun_apply_of_mem φ hpR.2.1 (hpR.2.2.trans ((lt_div_iff₀ hhn0).mpr hHh1))]
      exact (hp ⟨mem_univ p.1, ⟨hpR.2.1, hpR.2.2.trans ((lt_div_iff₀ hhn0).mpr hHh1)⟩⟩).2
    have hFn_int : IntegrableOn (carlesonBlowupFun θn hn φ) R :=
      (integrableOn_const hR_fin.ne (C := ‖φ‖)).mono'
        (stronglyMeasurable_carlesonBlowupFun θn hn φ).aestronglyMeasurable hae_bnd
    have hFn_w_int : IntegrableOn
        (fun p : ℝ × ℝ ↦ carlesonBlowupFun θn hn φ p * (((1 - hn * p.2 : ℝ) : ℂ))) R := by
      have hw_meas : Measurable (fun p : ℝ × ℝ ↦ (((1 - hn * p.2 : ℝ) : ℂ))) := by fun_prop
      have h1 : IntegrableOn
          (fun p : ℝ × ℝ ↦ (((1 - hn * p.2 : ℝ) : ℂ)) * carlesonBlowupFun θn hn φ p) R :=
        hFn_int.bdd_mul (c := 1) hw_meas.aestronglyMeasurable
          (ae_restrict_of_forall_mem hR_meas fun p hp ↦ by
            have hp' := mem_prod.mp hp
            have hp2 := mem_Ioo.mp hp'.2
            have hle1 : hn * p.2 ≤ hn * H := mul_le_mul_of_nonneg_left hp2.2.le hhn0.le
            have hnn : 0 ≤ 1 - hn * p.2 := by linarith [show H * hn = hn * H by ring]
            rw [Complex.norm_of_nonneg hnn]
            linarith [mul_nonneg hhn0.le hp2.1.le])
      exact h1.congr_fun (fun _ _ ↦ mul_comm _ _) hR_meas
    have hFn_rem_int : IntegrableOn
        (fun p : ℝ × ℝ ↦ carlesonBlowupFun θn hn φ p * (((hn * p.2 : ℝ) : ℂ))) R :=
      (hFn_int.sub hFn_w_int).congr_fun (fun p _ ↦ by rw [Pi.sub_apply]; push_cast; ring) hR_meas
    have hsplit : (∫ p in R, carlesonBlowupFun θn hn φ p) =
        (∫ p in R, carlesonBlowupFun θn hn φ p * (((1 - hn * p.2 : ℝ) : ℂ))) +
          ∫ p in R, carlesonBlowupFun θn hn φ p * (((hn * p.2 : ℝ) : ℂ)) := by
      rw [← integral_add hFn_w_int hFn_rem_int]
      refine setIntegral_congr_fun hR_meas fun p _ ↦ ?_; push_cast; ring
    have hterm1 : ‖∫ p in R, carlesonBlowupFun θn hn φ p * (((1 - hn * p.2 : ℝ) : ℂ))‖ ≤
        (2 * H ^ 2 * ⨆ α : ℝ, ‖carlesonBoxAvg (H * hn) φ α‖) := by
      have hHh1' : H * hn < 1 := hHh1
      have hHhn0 : 0 < H * hn := mul_pos hH0 hhn0
      rw [setIntegral_carlesonBlowup_mul_one_sub hhn0 φ hH0 hHh1', norm_mul,
        Complex.norm_of_nonneg (mul_nonneg (by positivity) (by linarith [hHh1']))]
      calc (2 * H ^ 2 * (1 - H * hn / 2)) * ‖carlesonBoxAvg (H * hn) φ (θn + hn * x)‖
          ≤ (2 * H ^ 2 * 1) * ⨆ α : ℝ, ‖carlesonBoxAvg (H * hn) φ α‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hHhn0]) (by positivity))
              (le_ciSup (bddAbove_range_norm_carlesonBoxAvg hHhn0 hHh1' φ) _)
              (norm_nonneg _) (by positivity)
        _ = 2 * H ^ 2 * ⨆ α : ℝ, ‖carlesonBoxAvg (H * hn) φ α‖ := by ring
    have hterm2 : ‖∫ p in R, carlesonBlowupFun θn hn φ p * (((hn * p.2 : ℝ) : ℂ))‖ ≤
        hn * (‖φ‖ * H * volume.real R) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_ae_restrict
        hFn_rem_int.norm (integrableOn_const hR_fin.ne (C := ‖φ‖ * (hn * H))) ?_).trans_eq (by
          rw [setIntegral_const, smul_eq_mul]; ring))
      filter_upwards [hae_bnd, ae_restrict_mem hR_meas] with p hp_b hpR
      have hpR' := mem_prod.mp hpR
      have hpR2 := mem_Ioo.mp hpR'.2
      rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hhn0.le hpR2.1.le)]
      exact mul_le_mul hp_b (mul_le_mul_of_nonneg_left hpR2.2.le hhn0.le)
        (mul_nonneg hhn0.le hpR2.1.le) (norm_nonneg φ)
    dsimp only [hn, θn] at hsplit hterm1 hterm2 ⊢
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  exact tendsto_nhds_unique hlim_pair hlim_zero

/-- Full-sequence corollary of Lemma 4.2 (`\label{lem:boxblowup}`): under uniform Carleson box
vanishing, `carlesonBlowupLp (θ n) (h n) (hh0 n) φ` converges weak-$*$ to `0` as `h n → 0^+`. -/
theorem weakStarTendsto_carlesonBlowup_zero
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hbox : Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0))
    {θ h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) :
    MeasureTheory.Lp.WeakStarTendsto
      (fun n ↦ carlesonBlowupLp (θ n) (h n) (hh0 n) φ) atTop 0 := by
  have : TopologicalSpace.SeparableSpace (Lp ℂ 1 upperHalfPlaneMeasure) :=
    separableSpace_lp_one_upperHalfPlane
  exact MeasureTheory.Lp.weakStarTendsto_of_bdd_of_subseq_eq
    (fun n ↦ norm_carlesonBlowupLp_le (θ n) (h n) (hh0 n) φ)
    (fun _ hψ _ hlim ↦ weakStarTendsto_zero_of_subseq_carlesonBlowup hbox hh0 hh_lim hψ hlim)

end BoxBlowup

/-! ### 3. Sufficiency in Theorem 1.2: Carleson Condition Implies Vanishing Disk Averages -/

section CarlesonSufficiency

private def rescaledCenter (ρ h : ℝ) : ℝ := (1 - ρ ^ 2) * (1 - h) / (1 - ρ ^ 2 * (1 - h) ^ 2)
private def rescaledRadius (ρ h : ℝ) : ℝ := ρ * (1 - (1 - h) ^ 2) / (1 - ρ ^ 2 * (1 - h) ^ 2)
private def limitCenter (ρ : ℝ) : ℝ := (1 + ρ ^ 2) / (1 - ρ ^ 2)
private def limitRadius (ρ : ℝ) : ℝ := 2 * ρ / (1 - ρ ^ 2)

private def rescaledPseudoDisk (ρ h : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.1| < Real.pi / h ∧ 0 < p.2 ∧ p.2 < 1 / h ∧
    ‖blowupCoord 0 h p - (rescaledCenter ρ h : ℂ)‖ < rescaledRadius ρ h}

private def limitUpperHalfDisk (ρ : ℝ) : Set (ℝ × ℝ) :=
  upperHalfPlaneDisk 0 (limitCenter ρ) (limitRadius ρ)

private lemma measurableSet_rescaledPseudoDisk (ρ h : ℝ) :
    MeasurableSet (rescaledPseudoDisk ρ h) :=
  (measurableSet_lt measurable_fst.norm measurable_const).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter
        (measurableSet_lt ((measurable_blowupCoord 0 h).sub measurable_const).norm
          measurable_const)))

private lemma rescaled_den_pos {ρ h : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hh0 : 0 < h) (hh1 : h < 1) :
    0 < 1 - ρ ^ 2 * (1 - h) ^ 2 := by
  have h1 : ρ ^ 2 < 1 := pow_lt_one₀ hρ.1.le hρ.2 two_ne_zero
  have h2 : (1 - h) ^ 2 < 1 := pow_lt_one₀ (by linarith) (by linarith) two_ne_zero
  nlinarith [sq_nonneg ρ, sq_nonneg (1 - h)]

private lemma limitCenter_sub_limitRadius_pos {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    0 < limitCenter ρ - limitRadius ρ := by
  dsimp only [limitCenter, limitRadius]
  rw [← sub_div, div_pos_iff_of_pos_right (by nlinarith [hρ.1, hρ.2])]; nlinarith [hρ.1, hρ.2]

private lemma tendsto_one_sub_rescaledCenter_div {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun h : ℝ ↦ (1 - rescaledCenter ρ h) / h) (𝓝[>] 0) (𝓝 (limitCenter ρ)) := by
  have hcont : ContinuousAt
      (fun h : ℝ ↦ (1 + ρ ^ 2 * (1 - h)) / (1 - ρ ^ 2 * (1 - h) ^ 2)) 0 :=
    ((by fun_prop : Continuous fun h : ℝ ↦ 1 + ρ ^ 2 * (1 - h)).continuousAt.div
      (by fun_prop : Continuous fun h : ℝ ↦ 1 - ρ ^ 2 * (1 - h) ^ 2).continuousAt
      (by nlinarith [hρ.1, hρ.2]))
  rw [show limitCenter ρ = (1 + ρ ^ 2 * (1 - (0 : ℝ))) / (1 - ρ ^ 2 * (1 - (0 : ℝ)) ^ 2) by
    dsimp [limitCenter]; ring]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hρ.2)] with h hh
  have hden := rescaled_den_pos hρ hh.1 (by linarith [hh.2, hρ.1])
  dsimp [rescaledCenter]; field_simp [hh.1.ne', hden.ne']; ring

private lemma tendsto_rescaledRadius_div {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun h : ℝ ↦ rescaledRadius ρ h / h) (𝓝[>] 0) (𝓝 (limitRadius ρ)) := by
  have hcont : ContinuousAt (fun h : ℝ ↦ ρ * (2 - h) / (1 - ρ ^ 2 * (1 - h) ^ 2)) 0 :=
    ((by fun_prop : Continuous fun h : ℝ ↦ ρ * (2 - h)).continuousAt.div
      (by fun_prop : Continuous fun h : ℝ ↦ 1 - ρ ^ 2 * (1 - h) ^ 2).continuousAt
      (by nlinarith [hρ.1, hρ.2]))
  rw [show limitRadius ρ = ρ * (2 - (0 : ℝ)) / (1 - ρ ^ 2 * (1 - (0 : ℝ)) ^ 2) by
    dsimp [limitRadius]; ring]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hρ.2)] with h hh
  have hden := rescaled_den_pos hρ hh.1 (by linarith [hh.2, hρ.1])
  dsimp [rescaledRadius]; field_simp [hh.1.ne', hden.ne']; ring

private lemma abs_le_four_mul_abs_sin {α : ℝ} (hα : |α| ≤ Real.pi / 2) :
    |α| ≤ 4 * |Real.sin α| := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → x ≤ 4 * Real.sin x := fun x hx0 hxp ↦ by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simp
    · by_cases hxp3 : x ≤ Real.pi / 3
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hx_pos
          (fun y _ ↦ (Real.hasDerivAt_sin y).continuousAt.continuousWithinAt)
          (fun y _ ↦ Real.hasDerivAt_sin y)
        rw [Real.sin_zero, sub_zero, sub_zero] at hslope
        have hcos : 1 / 2 ≤ Real.cos ξ := Real.cos_pi_div_three ▸
          Real.cos_le_cos_of_nonneg_of_le_pi hξ.1.le (by linarith [Real.pi_pos])
            (hξ.2.le.trans hxp3)
        have hmul : Real.sin x = Real.cos ξ * x := (div_eq_iff hx_pos.ne').mp hslope.symm
        nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])]
      · push Not at hxp3
        have hsin_ge := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hxp hxp3.le
        rw [Real.sin_pi_div_three] at hsin_ge
        have hsqrt : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
        linarith [Real.pi_le_four]
  rcases le_total 0 α with hα0 | hα0
  · rw [abs_of_nonneg hα0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0
      (by linarith [Real.pi_pos, (abs_le.mp hα).2]))]
    exact hnonneg α hα0 (by rwa [abs_of_nonneg hα0] at hα)
  · rw [abs_of_nonpos hα0, ← abs_neg (Real.sin α), ← Real.sin_neg, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hα0)
        (by linarith [Real.pi_pos, (abs_le.mp hα).1]))]
    exact hnonneg (-α) (neg_nonneg.mpr hα0) (by rwa [abs_of_nonpos hα0] at hα)

private lemma eventually_rescaledPseudoDisk_subset_compact {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ (X₀ T₀ T₁ : ℝ), 0 < T₀ ∧ T₀ ≤ T₁ ∧ 0 < X₀ ∧
      limitUpperHalfDisk ρ ⊆ Icc (-X₀) X₀ ×ˢ Icc T₀ T₁ ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, rescaledPseudoDisk ρ h ⊆ Icc (-X₀) X₀ ×ˢ Icc T₀ T₁ := by
  let gap : ℝ := limitCenter ρ - limitRadius ρ
  have hgap : 0 < gap := limitCenter_sub_limitRadius_pos hρ
  let T₀ : ℝ := gap / 2; let T₁ : ℝ := limitCenter ρ + limitRadius ρ + 1
  let X₀ : ℝ := 9 * limitRadius ρ + 2
  have hrad : 0 < limitRadius ρ := div_pos (by linarith [hρ.1]) (by nlinarith [hρ.1, hρ.2])
  refine ⟨X₀, T₀, T₁, half_pos hgap, by dsimp [T₀, T₁, gap]; linarith, by positivity, ?_, ?_⟩
  · rintro ⟨x, t⟩ hp
    rw [limitUpperHalfDisk, mem_upperHalfPlaneDisk_iff] at hp
    have hx_abs := abs_le.mp ((sq_le_sq₀ (abs_nonneg x) hrad.le).mp
      (by simpa using
        (by nlinarith [sq_nonneg (t - limitCenter ρ)] : x ^ 2 ≤ (limitRadius ρ) ^ 2)))
    have ht_abs := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hrad.le).mp
      (by simpa using
        (by nlinarith [sq_nonneg x] : (t - limitCenter ρ) ^ 2 ≤ (limitRadius ρ) ^ 2)))
    exact ⟨⟨by dsimp [X₀]; linarith, by dsimp [X₀]; linarith⟩,
      ⟨by dsimp [T₀, gap]; linarith, by dsimp [T₁]; linarith⟩⟩
  · have hlim_low := (tendsto_one_sub_rescaledCenter_div hρ).sub (tendsto_rescaledRadius_div hρ)
    have hlim_high := (tendsto_one_sub_rescaledCenter_div hρ).add (tendsto_rescaledRadius_div hρ)
    have hlim_cd : Tendsto (fun h : ℝ ↦ rescaledCenter ρ h - rescaledRadius ρ h)
        (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hcomb : Tendsto (fun h : ℝ ↦
          (1 : ℝ) - h * ((1 - rescaledCenter ρ h) / h) - h * (rescaledRadius ρ h / h))
          (𝓝[>] 0) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (hid.mul (tendsto_one_sub_rescaledCenter_div hρ))).sub
          (hid.mul (tendsto_rescaledRadius_div hρ))
      refine hcomb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := (mem_Ioi.mp hh).ne'
      field_simp [hh0]; ring
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hρ.2),
      (tendsto_order.mp hlim_low).1 T₀ (half_lt_self hgap),
      (tendsto_order.mp hlim_high).2 T₁ (by dsimp [T₁]; linarith),
      (tendsto_order.mp hlim_cd).1 (1 / 2) (by norm_num),
      (tendsto_order.mp (tendsto_rescaledRadius_div hρ)).2 (limitRadius ρ + 1 / 8) (by linarith)]
      with h hh hlow hhigh hcd_half hrad_hi p ⟨hx_pi, _, ht_inv, hball⟩
    have h1ht_pos : 0 < 1 - h * p.2 := by have := (lt_div_iff₀ hh.1).mp ht_inv; linarith
    have hnorm_eq : ‖blowupCoord 0 h p‖ = 1 - h * p.2 := by
      rw [blowupCoord, norm_mul, Complex.norm_of_nonneg h1ht_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcenter_nn : 0 ≤ rescaledCenter ρ h := div_nonneg
      (mul_nonneg (by nlinarith [hρ.1, hρ.2]) (by linarith [hh.2, hρ.1]))
      (rescaled_den_pos hρ hh.1 (by linarith [hh.2, hρ.1])).le
    have hdiff_abs : |(1 - h * p.2) - rescaledCenter ρ h| < rescaledRadius ρ h := by
      rw [← hnorm_eq, ← Complex.norm_of_nonneg hcenter_nn]
      exact (abs_norm_sub_norm_le _ _).trans_lt hball
    obtain ⟨hdiff_lo, hdiff_hi⟩ := abs_lt.mp hdiff_abs
    have hre_pos : 0 < (1 - h * p.2) * Real.cos (h * p.1) := by
      have hre_ge : rescaledCenter ρ h - (1 - h * p.2) * Real.cos (h * p.1) ≤
          ‖blowupCoord 0 h p - (rescaledCenter ρ h : ℂ)‖ := by
        calc rescaledCenter ρ h - (1 - h * p.2) * Real.cos (h * p.1)
            = ((rescaledCenter ρ h : ℂ) - blowupCoord 0 h p).re := by
              rw [blowupCoord, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
                Complex.exp_ofReal_mul_I_im]; ring
          _ ≤ ‖(rescaledCenter ρ h : ℂ) - blowupCoord 0 h p‖ := Complex.re_le_norm _
          _ = ‖blowupCoord 0 h p - (rescaledCenter ρ h : ℂ)‖ := norm_sub_rev _ _
      linarith
    have hcos_pos : 0 < Real.cos (h * p.1) := pos_of_mul_pos_right hre_pos h1ht_pos.le
    have hα_lt_pi : |h * p.1| < Real.pi := by
      rw [abs_mul, abs_of_pos hh.1, ← lt_div_iff₀' hh.1]; exact hx_pi
    have hα_le_half : |h * p.1| ≤ Real.pi / 2 := by
      by_contra hnot; push Not at hnot
      have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hα_lt_pi.le hnot.le
      rw [Real.cos_abs, Real.cos_pi_div_two] at hcos_le; linarith
    have hsin_lt : (1 - h * p.2) * |Real.sin (h * p.1)| < rescaledRadius ρ h := by
      have him : (blowupCoord 0 h p - (rescaledCenter ρ h : ℂ)).im =
          (1 - h * p.2) * Real.sin (h * p.1) := by
        rw [blowupCoord, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im]; ring
      rw [← abs_of_pos h1ht_pos, ← abs_mul, ← him]
      exact (Complex.abs_im_le_norm _).trans_lt hball
    have hx_abs : |p.1| ≤ X₀ := by
      have h1 : h * |p.1| ≤ 4 * |Real.sin (h * p.1)| := by
        calc h * |p.1| = |h| * |p.1| := by rw [abs_of_pos hh.1]
          _ = |h * p.1| := (abs_mul h p.1).symm
          _ ≤ 4 * |Real.sin (h * p.1)| := abs_le_four_mul_abs_sin hα_le_half
      have h2 : (1 / 2 : ℝ) * |Real.sin (h * p.1)| ≤ rescaledRadius ρ h :=
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans hsin_lt.le
      have h3 : |p.1| ≤ 8 * (rescaledRadius ρ h / h) := by
        rw [← mul_div_assoc]; exact (le_div_iff₀ hh.1).mpr (by linarith [mul_comm |p.1| h])
      dsimp [X₀]; linarith
    exact ⟨abs_le.mp hx_abs,
      hlow.le.trans (by
        rw [← sub_div, div_le_iff₀ hh.1]; linarith [show p.2 * h = h * p.2 by ring]),
      (by rw [← add_div, le_div_iff₀ hh.1]; linarith [show p.2 * h = h * p.2 by ring] :
        p.2 ≤ (1 - rescaledCenter ρ h) / h + rescaledRadius ρ h / h).trans hhigh.le⟩

private lemma tendsto_rescaled_blowup_slope {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (p : ℝ × ℝ) :
    Tendsto (fun h : ℝ ↦ ((h : ℂ)⁻¹) * (blowupCoord 0 h p - (rescaledCenter ρ h : ℂ)))
      (𝓝[>] 0) (𝓝 (((limitCenter ρ - p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)) := by
  let f : ℝ → ℂ := fun h ↦ Complex.exp (((h * p.1 : ℝ) : ℂ) * Complex.I)
  have hf_deriv : HasDerivAt f ((p.1 : ℂ) * Complex.I) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ ((h * p.1 : ℝ) : ℂ)) (p.1 : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p.1).ofReal_comp
    simpa [f, Function.comp_def] using
      (Complex.hasDerivAt_exp (((0 : ℝ) * p.1 : ℝ) * Complex.I)).comp (0 : ℝ)
        (h1.mul_const Complex.I)
  have hslope : Tendsto (fun h : ℝ ↦ ((h : ℂ)⁻¹) * (f h - 1)) (𝓝[>] 0)
      (𝓝 ((p.1 : ℂ) * Complex.I)) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hf_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ (mem_Ioi.mp hx).ne')).congr fun h ↦ ?_
    simp [f, Complex.real_smul]
  have h1ht : Tendsto (fun h : ℝ ↦ ((1 - h * p.2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ ((1 - h * p.2 : ℝ) : ℂ)) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hcenter : Tendsto (fun h : ℝ ↦ (((1 - rescaledCenter ρ h) / h : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((limitCenter ρ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_one_sub_rescaledCenter_div hρ)
  rw [show ((limitCenter ρ - p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I =
      ((limitCenter ρ : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) + 1 * ((p.1 : ℂ) * Complex.I) by
    push_cast; ring]
  refine ((hcenter.sub_const ((p.2 : ℝ) : ℂ)).add (h1ht.mul hslope)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hh).ne'
  dsimp only [blowupCoord, f]; push_cast; field_simp [hh0]; ring

private lemma tendsto_integral_norm_rescaledWeight_sub {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh_lim : Tendsto h atTop (𝓝 0)) :
    ∃ (W : ℝ × ℝ → ℂ) (Wseq : ℕ → ℝ × ℝ → ℂ),
      Integrable W upperHalfPlaneMeasure ∧
      (∀ n, Integrable (Wseq n) upperHalfPlaneMeasure) ∧
      (∀ᶠ n in atTop, ∀ p ∈ upperHalfPlaneSet,
        Wseq n p = (rescaledPseudoDisk ρ (h n)).indicator
          (fun q ↦ (((∫ u in rescaledPseudoDisk ρ (h n), (1 - h n * u.2))⁻¹ *
            (1 - h n * q.2) : ℝ) : ℂ)) p) ∧
      Tendsto (fun n ↦ ∫ p, ‖Wseq n p - W p‖ ∂upperHalfPlaneMeasure) atTop (𝓝 0) := by
  obtain ⟨X₀, T₀, T₁, hT₀, _, _, hlim_sub, hev_sub⟩ :=
    eventually_rescaledPseudoDisk_subset_compact hρ
  let K : Set (ℝ × ℝ) := Icc (-X₀) X₀ ×ˢ Icc T₀ T₁
  have hK_fin : volume K < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hh_gt : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim (Eventually.of_forall hh0)
  let Aseq : ℕ → ℝ × ℝ → ℂ := fun n p ↦
    (rescaledPseudoDisk ρ (h n)).indicator (fun q ↦ ((1 - h n * q.2 : ℝ) : ℂ)) p
  let A : ℝ × ℝ → ℂ := (limitUpperHalfDisk ρ).indicator (fun _ ↦ (1 : ℂ))
  have hA_meas : Measurable A :=
    measurable_const.indicator
      (measurableSet_upperHalfPlaneDisk 0 (limitCenter ρ) (limitRadius ρ))
  have hAseq_meas : ∀ n, Measurable (Aseq n) := fun n ↦
    (Complex.measurable_ofReal.comp
      (measurable_const.sub (measurable_const.mul measurable_snd))).indicator
      (measurableSet_rescaledPseudoDisk ρ (h n))
  let C_circ : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - limitCenter ρ) ^ 2 = (limitRadius ρ) ^ 2}
  have hC_null : volume C_circ = 0 := by
    let c : ℂ := Complex.measurableEquivRealProd.symm (0, limitCenter ρ)
    have hpre :
        Complex.measurableEquivRealProd.symm ⁻¹' Metric.sphere c (limitRadius ρ) = C_circ := by
      ext p; rw [mem_preimage, mem_sphere_iff_norm, mem_ofPred_eq]
      have hsq : ‖Complex.measurableEquivRealProd.symm p - c‖ ^ 2 =
          p.1 ^ 2 + (p.2 - limitCenter ρ) ^ 2 := by
        simp only [c, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.measurableEquivRealProd_symm_apply]; ring
      have hrad : 0 ≤ limitRadius ρ := div_nonneg (by linarith [hρ.1]) (by nlinarith [hρ.1, hρ.2])
      exact ⟨fun h ↦ hsq ▸ (by rw [h]), fun h ↦ (sq_eq_sq₀ (norm_nonneg _) hrad).mp (hsq.trans h)⟩
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      isClosed_sphere.measurableSet.nullMeasurableSet, Measure.addHaar_sphere]
  have hpt_conv : ∀ p ∉ C_circ, Tendsto (fun n ↦ Aseq n p) atTop (𝓝 (A p)) := fun p hpC ↦ by
    have hrad_seq := (tendsto_rescaledRadius_div hρ).comp hh_gt
    have hnorm_lim := ((tendsto_rescaled_blowup_slope hρ p).comp hh_gt).norm
    have hlim_val : ‖((limitCenter ρ - p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I‖ ^ 2 =
        p.1 ^ 2 + (p.2 - limitCenter ρ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hrad_nn : 0 ≤ limitRadius ρ :=
      div_nonneg (by linarith [hρ.1]) (by nlinarith [hρ.1, hρ.2])
    by_cases hpD : p ∈ limitUpperHalfDisk ρ
    · have hpD' := hpD; rw [limitUpperHalfDisk, mem_upperHalfPlaneDisk_iff, sub_zero] at hpD'
      have hlt_rad : ‖((limitCenter ρ - p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I‖ < limitRadius ρ :=
        (sq_lt_sq₀ (norm_nonneg _) hrad_nn).mp (by linarith [hlim_val, hpD'])
      have hev_mem : ∀ᶠ n in atTop, p ∈ rescaledPseudoDisk ρ (h n) := by
        filter_upwards [(tendsto_order.mp (hnorm_lim.sub hrad_seq)).2 0 (sub_lt_zero.mpr hlt_rad),
          (tendsto_order.mp (hh_lim.mul_const |p.1|)).2 Real.pi (by simp [Real.pi_pos]),
          (tendsto_order.mp (hh_lim.mul_const p.2)).2 1 (by simp)]
          with n hdiff hx1 ht1
        dsimp only [Function.comp_def] at hdiff
        refine ⟨(lt_div_iff₀ (hh0 n)).mpr (by linarith [mul_comm |p.1| (h n)]),
          hT₀.trans_le (mem_Icc.mp (mem_prod.mp (hlim_sub hpD)).2).1,
          (lt_div_iff₀ (hh0 n)).mpr (by linarith [mul_comm p.2 (h n)]), ?_⟩
        have heq : ‖((h n : ℂ)⁻¹) * (blowupCoord 0 (h n) p - (rescaledCenter ρ (h n) : ℂ))‖ =
            ‖blowupCoord 0 (h n) p - (rescaledCenter ρ (h n) : ℂ)‖ / h n := by
          rw [norm_mul, norm_inv, Complex.norm_of_nonneg (hh0 n).le, inv_mul_eq_div]
        exact (div_lt_div_iff_of_pos_right (hh0 n)).mp (by linarith)
      dsimp only [A]; rw [indicator_of_mem hpD _]
      have hcont : ContinuousAt (fun t : ℝ ↦ ((1 - t * p.2 : ℝ) : ℂ)) 0 := by fun_prop
      have hlim1 : Tendsto (fun n ↦ ((1 - h n * p.2 : ℝ) : ℂ)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using hcont.tendsto.comp hh_lim
      exact hlim1.congr' (hev_mem.mono fun n hn ↦ by dsimp only [Aseq]; rw [indicator_of_mem hn])
    · have hpD' := hpD
      rw [limitUpperHalfDisk, mem_upperHalfPlaneDisk_iff, sub_zero, not_lt] at hpD'
      have hgt_rad : limitRadius ρ < ‖((limitCenter ρ - p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I‖ :=
        (sq_lt_sq₀ hrad_nn (norm_nonneg _)).mp (hlim_val ▸ lt_of_le_of_ne hpD' (Ne.symm hpC))
      have hev_nmem : ∀ᶠ n in atTop, p ∉ rescaledPseudoDisk ρ (h n) := by
        filter_upwards [(tendsto_order.mp (hnorm_lim.sub hrad_seq)).1 0 (sub_pos.mpr hgt_rad)]
          with n hdiff ⟨_, _, _, hball⟩
        dsimp only [Function.comp_def] at hdiff
        have heq : ‖((h n : ℂ)⁻¹) * (blowupCoord 0 (h n) p - (rescaledCenter ρ (h n) : ℂ))‖ =
            ‖blowupCoord 0 (h n) p - (rescaledCenter ρ (h n) : ℂ)‖ / h n := by
          rw [norm_mul, norm_inv, Complex.norm_of_nonneg (hh0 n).le, inv_mul_eq_div]
        linarith [(div_lt_div_iff_of_pos_right (hh0 n)).mp (by linarith :
          rescaledRadius ρ (h n) / h n <
            ‖blowupCoord 0 (h n) p - (rescaledCenter ρ (h n) : ℂ)‖ / h n)]
      dsimp only [A]; rw [indicator_of_notMem hpD _]
      refine tendsto_const_nhds.congr'
        (hev_nmem.mono fun n hn ↦ by dsimp only [Aseq]; rw [indicator_of_notMem hn])
  have hA_diff_lim : Tendsto (fun n ↦ ∫ p, ‖Aseq n p - A p‖) atTop (𝓝 0) := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hh_gt.eventually hev_sub)
    have hlim_shift :
        Tendsto (fun n ↦ ∫ p, ‖Aseq (n + N₀) p - A p‖) atTop (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ (2 : ℝ)))
        (fun n ↦ ((hAseq_meas (n + N₀)).sub hA_meas).norm.aestronglyMeasurable)
        ((integrableOn_const hK_fin.ne (C := (2 : ℝ))).integrable_indicator
          (isCompact_Icc.prod isCompact_Icc).measurableSet)
        (fun n ↦ Eventually.of_forall fun p ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (norm_nonneg _)]
        by_cases hpK : p ∈ K
        · rw [indicator_of_mem hpK]
          have ha1 : ‖Aseq (n + N₀) p‖ ≤ 1 := by
            dsimp only [Aseq]; by_cases hp : p ∈ rescaledPseudoDisk ρ (h (n + N₀))
            · rw [indicator_of_mem hp, Complex.norm_of_nonneg (by
                have := (lt_div_iff₀ (hh0 (n + N₀))).mp hp.2.2.1; linarith)]
              nlinarith [hp.2.1, hh0 (n + N₀)]
            · rw [indicator_of_notMem hp, norm_zero]; exact zero_le_one
          have ha2 : ‖A p‖ ≤ 1 := by
            dsimp only [A]; by_cases hp : p ∈ limitUpperHalfDisk ρ <;> simp [hp]
          exact (norm_sub_le _ _).trans (by linarith)
        · rw [indicator_of_notMem hpK]
          have hp1 : p ∉ rescaledPseudoDisk ρ (h (n + N₀)) :=
            fun hm ↦ hpK (hN₀ (n + N₀) (Nat.le_add_left _ _) hm)
          have hp2 : p ∉ limitUpperHalfDisk ρ := fun hm ↦ hpK (hlim_sub hm)
          simp [Aseq, A, hp1, hp2]
      · rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hC_null
        by_contra hpC
        exact hp (tendsto_iff_norm_sub_tendsto_zero.mp
          ((hpt_conv p hpC).comp (tendsto_add_atTop_nat N₀)))
    rw [integral_zero] at hlim_shift; exact (tendsto_add_atTop_iff_nat N₀).mp hlim_shift
  let J : ℝ := ∫ p in limitUpperHalfDisk ρ, (1 : ℝ)
  have hJ_pos : 0 < J := by
    have hrad_pos : 0 < limitRadius ρ := div_pos (by linarith [hρ.1]) (by nlinarith [hρ.1, hρ.2])
    have hmeas := measurableSet_upperHalfPlaneDisk 0 (limitCenter ρ) (limitRadius ρ)
    have hJ_eq : J = upperHalfPlaneMeasure.real (limitUpperHalfDisk ρ) := by
      have hsub_uhp : upperHalfPlaneDisk 0 (limitCenter ρ) (limitRadius ρ) ⊆ upperHalfPlaneSet :=
        fun p hp ↦ mem_upperHalfPlaneSet_iff.mpr (hT₀.trans_le (hlim_sub hp).2.1)
      dsimp only [J, limitUpperHalfDisk]
      rw [upperHalfPlaneMeasure_def, Measure.real, Measure.restrict_apply hmeas,
        inter_eq_left.mpr hsub_uhp, setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    rw [hJ_eq]; dsimp only [limitUpperHalfDisk]
    rw [upperHalfPlaneMeasure_real_disk (by linarith [limitCenter_sub_limitRadius_pos hρ])
      hrad_pos.le (by linarith [limitCenter_sub_limitRadius_pos hρ])]
    positivity
  let Jseq : ℕ → ℝ := fun n ↦ ∫ p in rescaledPseudoDisk ρ (h n), (1 - h n * p.2)
  have hAseq_int : ∀ n, Integrable (Aseq n) := fun n ↦ by
    have hsub_strip : rescaledPseudoDisk ρ (h n) ⊆
        Ioo (-Real.pi / h n) (Real.pi / h n) ×ˢ Ioo (0 : ℝ) (1 / h n) := by
      rintro ⟨x, t⟩ ⟨hx, ht0, ht1, _⟩; have hx' := abs_lt.mp hx
      exact ⟨⟨by rw [neg_div]; exact hx'.1, hx'.2⟩, ⟨ht0, ht1⟩⟩
    refine (integrableOn_const ((measure_mono hsub_strip).trans_lt
      (volume_Ioo_prod_lt_top _ _ _ _)).ne (C := (1 : ℝ))).integrable_indicator
      (measurableSet_rescaledPseudoDisk ρ (h n)) |>.mono' (hAseq_meas n).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Aseq]; by_cases hp : p ∈ rescaledPseudoDisk ρ (h n)
    · rw [indicator_of_mem hp, indicator_of_mem hp, Complex.norm_of_nonneg (by
        have := (lt_div_iff₀ (hh0 n)).mp hp.2.2.1; linarith)]
      nlinarith [hp.2.1, hh0 n]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, norm_zero]
  have hA_int : Integrable A := (integrableOn_const
    ((measure_mono hlim_sub).trans_lt hK_fin).ne (C := (1 : ℂ))).integrable_indicator
    (measurableSet_upperHalfPlaneDisk 0 (limitCenter ρ) (limitRadius ρ))
  have hJ_diff : ∀ n, |Jseq n - J| ≤ ∫ p, ‖Aseq n p - A p‖ := fun n ↦ by
    have hJ_c : ((Jseq n - J : ℝ) : ℂ) = ∫ p, (Aseq n p - A p) := by
      rw [integral_sub (hAseq_int n) hA_int, Complex.ofReal_sub]; congr 1
      · dsimp only [Jseq, Aseq]
        rw [integral_indicator (measurableSet_rescaledPseudoDisk ρ (h n))]
        exact (integral_ofReal (μ := volume.restrict _)).symm
      · dsimp only [J, A, limitUpperHalfDisk]
        rw [integral_indicator
            (measurableSet_upperHalfPlaneDisk 0 (limitCenter ρ) (limitRadius ρ)),
          setIntegral_const, setIntegral_const, Complex.real_smul, smul_eq_mul, mul_one, mul_one]
    calc |Jseq n - J| = ‖((Jseq n - J : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖∫ p, (Aseq n p - A p)‖ := by rw [hJ_c]
      _ ≤ ∫ p, ‖Aseq n p - A p‖ := norm_integral_le_integral_norm _
  have hJseq_lim : Tendsto Jseq atTop (𝓝 J) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hJ_diff n)
      hA_diff_lim)
  let W : ℝ × ℝ → ℂ := fun p ↦ ((J : ℂ)⁻¹) * A p
  let Wseq : ℕ → ℝ × ℝ → ℂ := fun n p ↦ ((Jseq n : ℂ)⁻¹) * Aseq n p
  refine ⟨W, Wseq,
    upperHalfPlaneMeasure_def ▸ (hA_int.const_mul ((J : ℂ)⁻¹)).integrableOn,
    fun n ↦ upperHalfPlaneMeasure_def ▸ ((hAseq_int n).const_mul ((Jseq n : ℂ)⁻¹)).integrableOn,
    Eventually.of_forall fun n p _ ↦ ?_, ?_⟩
  · dsimp only [Wseq, Aseq, Jseq]; by_cases hp : p ∈ rescaledPseudoDisk ρ (h n)
    · rw [indicator_of_mem hp, indicator_of_mem hp]; push_cast; rfl
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero]
  · have hA_norm_int : ∫ p, ‖A p‖ = J := by
      dsimp only [A, J, limitUpperHalfDisk]; simp_rw [norm_indicator_eq_indicator_norm, norm_one]
      rw [integral_indicator (measurableSet_upperHalfPlaneDisk 0 (limitCenter ρ) (limitRadius ρ)),
        setIntegral_const, smul_eq_mul, mul_one]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ?_ (by simpa using hA_diff_lim.const_mul (4 / J))
    filter_upwards [(tendsto_order.mp hJseq_lim).1 (J / 2) (half_lt_self hJ_pos)] with n hJn_lo
    have hJn_pos : 0 < Jseq n := (half_pos hJ_pos).trans hJn_lo
    have hpt_le : ∀ p : ℝ × ℝ, ‖Wseq n p - W p‖ ≤
        (2 / J) * ‖Aseq n p - A p‖ + (2 / J ^ 2 * |Jseq n - J|) * ‖A p‖ := fun p ↦ by
      have hdecomp : Wseq n p - W p =
          ((Jseq n : ℂ)⁻¹) * (Aseq n p - A p) + (((Jseq n : ℂ)⁻¹) - ((J : ℂ)⁻¹)) * A p := by
        dsimp only [Wseq, W]; ring
      have hinv1 : ‖((Jseq n : ℂ)⁻¹)‖ ≤ 2 / J := by
        rw [norm_inv, Complex.norm_of_nonneg hJn_pos.le]
        exact (inv_le_comm₀ (by positivity) hJn_pos).mp (by rw [inv_div]; linarith)
      have hinv2 : ‖((Jseq n : ℂ)⁻¹) - ((J : ℂ)⁻¹)‖ ≤ 2 / J ^ 2 * |Jseq n - J| := by
        have heq : ((Jseq n : ℂ)⁻¹) - ((J : ℂ)⁻¹) =
            ((J - Jseq n : ℝ) : ℂ) / ((Jseq n : ℂ) * (J : ℂ)) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hJn_pos.ne',
            Complex.ofReal_ne_zero.mpr hJ_pos.ne']
        rw [heq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg hJn_pos.le, Real.norm_of_nonneg hJ_pos.le,
          abs_sub_comm, div_eq_mul_inv, mul_comm]
        gcongr; exact (inv_le_comm₀ (by positivity) (mul_pos hJn_pos hJ_pos)).mp (by
          rw [inv_div]; nlinarith [hJn_lo, hJ_pos])
      rw [hdecomp]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hinv2 (norm_nonneg _)
    rw [upperHalfPlaneMeasure_def]
    calc ∫ p in upperHalfPlaneSet, ‖Wseq n p - W p‖
        ≤ ∫ p, ‖Wseq n p - W p‖ := setIntegral_le_integral
          (((hAseq_int n).const_mul _).sub (hA_int.const_mul _)).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ∫ p, ((2 / J) * ‖Aseq n p - A p‖ + (2 / J ^ 2 * |Jseq n - J|) * ‖A p‖) :=
          integral_mono (((hAseq_int n).const_mul _).sub (hA_int.const_mul _)).norm
            (((hAseq_int n).sub hA_int).norm.const_mul _ |>.add (hA_int.norm.const_mul _)) hpt_le
      _ = (2 / J) * (∫ p, ‖Aseq n p - A p‖) + (2 / J) * |Jseq n - J| := by
          have hint1 : Integrable (fun p ↦ (2 / J) * ‖Aseq n p - A p‖) volume :=
            ((hAseq_int n).sub hA_int).norm.const_mul (2 / J)
          have hint2 : Integrable (fun p ↦ (2 / J ^ 2 * |Jseq n - J|) * ‖A p‖) volume :=
            hA_int.norm.const_mul (2 / J ^ 2 * |Jseq n - J|)
          rw [integral_add hint1 hint2, integral_const_mul (2 / J),
            integral_const_mul (2 / J ^ 2 * |Jseq n - J|), hA_norm_int]
          congr 1; field_simp [hJ_pos.ne']
      _ ≤ (2 / J) * (∫ p, ‖Aseq n p - A p‖) + (2 / J) * (∫ p, ‖Aseq n p - A p‖) := by
          gcongr; exact hJ_diff n
      _ = (4 / J) * (∫ p, ‖Aseq n p - A p‖) := by ring

private lemma blowupCoord_image_rescaledPseudoDisk {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ha_gt : ρ < ‖a‖) :
    blowupCoord (Complex.arg a) (1 - ‖a‖) '' rescaledPseudoDisk ρ (1 - ‖a‖) =
      bergmanPseudoDisk a ρ := by
  let h : ℝ := 1 - ‖a‖; let θ : ℝ := Complex.arg a
  have hh0 : 0 < h := sub_pos.mpr (mem_ball_zero_iff.mp ha)
  have hcenter : TauCeti.pseudoHyperbolicCenter a ρ =
      Complex.exp ((θ : ℂ) * Complex.I) * (rescaledCenter ρ h : ℂ) := by
    rw [TauCeti.pseudoHyperbolicCenter_def, Complex.real_smul, rescaledCenter]
    nth_rw 2 [(Complex.norm_mul_exp_arg_mul_I a).symm]; dsimp [h, θ]; push_cast; ring
  have hradius : TauCeti.pseudoHyperbolicRadius a ρ = rescaledRadius ρ h := by
    rw [TauCeti.pseudoHyperbolicRadius_def, rescaledRadius]; dsimp [h]; ring
  rw [bergmanPseudoDisk_eq_ball ha hρ.1 hρ.2, hcenter, hradius]
  ext z; constructor
  · rintro ⟨p, ⟨_, _, _, hball⟩, rfl⟩; rw [mem_ball_iff_norm]
    have hrot : blowupCoord θ h p - Complex.exp ((θ : ℂ) * Complex.I) * (rescaledCenter ρ h : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) * (blowupCoord 0 h p - (rescaledCenter ρ h : ℂ)) := by
      dsimp only [blowupCoord]; push_cast; rw [add_mul, Complex.exp_add]; ring
    rwa [hrot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · intro hz; rw [mem_ball_iff_norm] at hz
    let w : ℂ := Complex.exp (-((θ : ℂ) * Complex.I)) * z
    have hw_sub : ‖w - (rescaledCenter ρ h : ℂ)‖ < rescaledRadius ρ h := by
      have heq : z - Complex.exp ((θ : ℂ) * Complex.I) * (rescaledCenter ρ h : ℂ) =
          Complex.exp ((θ : ℂ) * Complex.I) * (w - (rescaledCenter ρ h : ℂ)) := by
        dsimp only [w]; rw [mul_sub, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, one_mul]
      rwa [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hz
    have hre_pos : 0 < w.re := by
      have hre_ge : rescaledCenter ρ h - w.re ≤ ‖w - (rescaledCenter ρ h : ℂ)‖ := by
        calc rescaledCenter ρ h - w.re = ((rescaledCenter ρ h : ℂ) - w).re := by simp
          _ ≤ ‖(rescaledCenter ρ h : ℂ) - w‖ := Complex.re_le_norm _
          _ = ‖w - (rescaledCenter ρ h : ℂ)‖ := norm_sub_rev _ _
      have hcd : 0 < rescaledCenter ρ h - rescaledRadius ρ h := by
        have hden := rescaled_den_pos hρ hh0 (by dsimp [h]; linarith [hρ.1])
        dsimp only [rescaledCenter, rescaledRadius]
        rw [← sub_div, div_pos_iff_of_pos_right hden]
        have hfac : (1 - ρ ^ 2) * (1 - h) - ρ * (1 - (1 - h) ^ 2) =
            (1 - h - ρ) * (1 + ρ * (1 - h)) := by ring
        rw [hfac]; exact mul_pos (by dsimp [h]; linarith) (by dsimp [h]; nlinarith [hρ.1, hρ.2])
      linarith
    have hw_norm_lt : ‖w‖ < 1 := by
      have hzb : z ∈ ball (0 : ℂ) 1 :=
        TauCeti.closedBall_pseudoHyperbolicCenter_subset_ball (mem_ball_zero_iff.mp ha)
          hρ.1.le hρ.2
          (ball_subset_closedBall (mem_ball_iff_norm.mpr (by rw [hcenter, hradius]; exact hz)))
      rw [show w = Complex.exp (-((θ : ℂ) * Complex.I)) * z from rfl, norm_mul,
        show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mem_ball_zero_iff.mp hzb
    have harg_lt : |Complex.arg w| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    refine ⟨(Complex.arg w / h, (1 - ‖w‖) / h), ⟨?_, div_pos (sub_pos.mpr hw_norm_lt) hh0,
      ?_, ?_⟩, ?_⟩
    · rw [abs_div, abs_of_pos hh0, div_lt_div_iff_of_pos_right hh0]; linarith [Real.pi_pos]
    · rw [div_lt_div_iff_of_pos_right hh0]
      linarith [norm_pos_iff.mpr (fun (h0 : w = 0) ↦ by simp [h0] at hre_pos)]
    · have hb0 : blowupCoord 0 h (Complex.arg w / h, (1 - ‖w‖) / h) = w := by
        dsimp only [blowupCoord]
        rw [mul_div_cancel₀ _ hh0.ne', mul_div_cancel₀ _ hh0.ne', zero_add, sub_sub_cancel]
        exact Complex.norm_mul_exp_arg_mul_I w
      rwa [hb0]
    · dsimp only [blowupCoord, w]
      rw [mul_div_cancel₀ _ hh0.ne', mul_div_cancel₀ _ hh0.ne', sub_sub_cancel,
        show (((θ + Complex.arg w : ℝ) : ℂ) * Complex.I) =
          (θ : ℂ) * Complex.I + (Complex.arg w : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add]
      calc ((‖Complex.exp (-((θ : ℂ) * Complex.I)) * z‖ : ℝ) : ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((Complex.arg w : ℂ) * Complex.I))
          = Complex.exp ((θ : ℂ) * Complex.I) *
              (((‖w‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by
            dsimp only [w]; ring
        _ = Complex.exp ((θ : ℂ) * Complex.I) * w := by rw [Complex.norm_mul_exp_arg_mul_I]
        _ = z := by
            dsimp only [w]; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel,
              Complex.exp_zero, one_mul]

/-- **Sufficiency in Theorem 1.2 (`\label{eq:boximpliesdisk}`)**: if
`Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0)`, then for every fixed
`ρ ∈ Ioo (0 : ℝ) 1`, `bergmanDiskAvgFun ρ φ a → 0` as `|a| → 1^-`. -/
theorem tendsto_bergmanDiskAvgFun_zero_of_uniform_carlesonBoxAvg
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hbox : Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ φ a) diskUnitBoundaryFilter (𝓝 0) := by
  by_contra hnot; rw [tendsto_diskUnitBoundaryFilter_iff] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hseq⟩ := hnot
  choose a ha_gt ha_ge using fun n : ℕ ↦ hseq (max ρ (1 - 1 / ((n : ℝ) + 2)))
    ⟨lt_of_lt_of_le hρ.1 (le_max_left _ _), max_lt hρ.2 (sub_lt_self 1 (by positivity))⟩
  let h : ℕ → ℝ := fun n ↦ 1 - ‖(a n : ℂ)‖; let θ : ℕ → ℝ := fun n ↦ Complex.arg (a n : ℂ)
  have hh0 : ∀ n, 0 < h n := fun n ↦ sub_pos.mpr (mem_ball_zero_iff.mp (a n).2)
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hh0 n).le) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have h1 := lt_of_le_of_lt (le_max_right ρ _) (ha_gt n)
    dsimp [h]; push_cast; linarith [show (1 : ℝ) / ((n : ℝ) + 1 + 1) = 1 / ((n : ℝ) + 2) by ring]
  obtain ⟨F, _, ψ, hψ, hF_sub⟩ := exists_subseq_weakStarTendsto_carlesonBlowup θ h hh0 φ
  rw [weakStarTendsto_zero_of_subseq_carlesonBlowup hbox hh0 hh_lim hψ hF_sub] at hF_sub
  let h' : ℕ → ℝ := fun n ↦ h (ψ n); let θ' : ℕ → ℝ := fun n ↦ θ (ψ n)
  have hh'0 : ∀ n, 0 < h' n := fun n ↦ hh0 (ψ n)
  let Fn : ℕ → Lp ℂ ∞ upperHalfPlaneMeasure := fun n ↦ carlesonBlowupLp (θ' n) (h' n) (hh'0 n) φ
  obtain ⟨W, Wseq, hW_int, hWseq_int, hWseq_eq, hW_diff⟩ :=
    tendsto_integral_norm_rescaledWeight_sub hρ hh'0 (hh_lim.comp hψ.tendsto_atTop)
  have huhp_ae : ∀ᵐ p : ℝ × ℝ ∂upperHalfPlaneMeasure, p ∈ upperHalfPlaneSet := by
    rw [upperHalfPlaneMeasure_def, ae_restrict_iff' measurableSet_upperHalfPlaneSet]
    exact Eventually.of_forall fun _ hp ↦ hp
  have hpair_eq : ∀ᶠ n in atTop, bergmanDiskAvgFun ρ φ (a (ψ n)) =
      ∫ p, (Fn n : ℝ × ℝ → ℂ) p * Wseq n p ∂upperHalfPlaneMeasure := by
    filter_upwards [hWseq_eq] with n hWn
    let an : ℂ := (a (ψ n) : ℂ); have han_mem : an ∈ ball (0 : ℂ) 1 := (a (ψ n)).2
    have hE_sub : rescaledPseudoDisk ρ (h' n) ⊆
        Ioo (-Real.pi / h' n) (Real.pi / h' n) ×ˢ Ioo (0 : ℝ) (1 / h' n) := by
      rintro ⟨x, t⟩ ⟨hx, ht0, ht1, _⟩; have hx' := abs_lt.mp hx
      exact ⟨⟨by rw [neg_div]; exact hx'.1, hx'.2⟩, ⟨ht0, ht1⟩⟩
    have him := blowupCoord_image_rescaledPseudoDisk hρ han_mem
      (lt_of_le_of_lt (le_max_left _ _) (ha_gt (ψ n)))
    have hnum := setIntegral_blowupCoord_lp_mul_one_sub (θ := θ' n) (hh'0 n) φ
      (measurableSet_rescaledPseudoDisk ρ (h' n)) hE_sub
    have hden := setIntegral_blowupCoord_mul_one_sub (θ := θ' n) (hh'0 n)
      (measurableSet_rescaledPseudoDisk ρ (h' n)) hE_sub (g := fun _ ↦ (1 : ℂ))
      measurable_const (M := 1) (fun _ _ ↦ by simp)
    rw [him, setIntegral_const, Complex.real_smul, mul_one] at hden
    rw [him] at hnum
    have hJ_val : ∫ p in rescaledPseudoDisk ρ (h' n), (1 : ℂ) * (((1 - h' n * p.2 : ℝ) : ℂ)) =
        ((∫ u in rescaledPseudoDisk ρ (h' n), (1 - h' n * u.2) : ℝ) : ℂ) := by
      simp_rw [one_mul]; exact integral_ofReal (μ := volume.restrict _)
    rw [hJ_val] at hden
    have havg : bergmanDiskAvgFun ρ φ an =
        (((∫ u in rescaledPseudoDisk ρ (h' n), (1 - h' n * u.2) : ℝ) : ℂ)⁻¹) *
          ∫ p in rescaledPseudoDisk ρ (h' n),
            φ (blowupCoord (θ' n) (h' n) p) * (((1 - h' n * p.2 : ℝ) : ℂ)) := by
      rw [bergmanDiskAvgFun_apply_of_mem ρ φ han_mem, ← hnum, ← hden,
        mul_inv, mul_assoc, mul_left_comm (((h' n ^ 2 / Real.pi : ℝ) : ℂ)⁻¹),
        inv_mul_cancel_left₀
          (Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (hh'0 n).ne') Real.pi_ne_zero))]
    have hcongr : (fun p : ℝ × ℝ ↦ (Fn n : ℝ × ℝ → ℂ) p * Wseq n p) =ᵐ[upperHalfPlaneMeasure]
        (rescaledPseudoDisk ρ (h' n)).indicator (fun p ↦
          (((∫ u in rescaledPseudoDisk ρ (h' n), (1 - h' n * u.2))⁻¹ : ℝ) : ℂ) *
            (φ (blowupCoord (θ' n) (h' n) p) * (((1 - h' n * p.2 : ℝ) : ℂ)))) := by
      filter_upwards [carlesonBlowupLp_coeFn_ae (θ' n) (h' n) (hh'0 n) φ, huhp_ae]
        with p hp hp_uhp
      change (carlesonBlowupLp (θ' n) (h' n) (hh'0 n) φ : ℝ × ℝ → ℂ) p * Wseq n p = _
      rw [hp, hWn p hp_uhp]
      by_cases hpR : p ∈ rescaledPseudoDisk ρ (h' n)
      · rw [indicator_of_mem hpR, indicator_of_mem hpR,
          carlesonBlowupFun_apply_of_mem φ hpR.2.1 hpR.2.2.1]
        dsimp only [blowupCoord]; push_cast; ring
      · rw [indicator_of_notMem hpR, indicator_of_notMem hpR, mul_zero]
    rw [havg, integral_congr_ae hcongr,
      integral_indicator (measurableSet_rescaledPseudoDisk ρ (h' n)), upperHalfPlaneMeasure_def,
      Measure.restrict_restrict (measurableSet_rescaledPseudoDisk ρ (h' n)),
      inter_eq_left.mpr fun _ hp ↦ mem_upperHalfPlaneSet_iff.mpr (mem_ofPred_eq.mp hp).2.1,
      integral_const_mul, Complex.ofReal_inv]
  have hW_lim : Tendsto (fun n ↦ ∫ p, (Fn n : ℝ × ℝ → ℂ) p * W p ∂upperHalfPlaneMeasure)
      atTop (𝓝 0) := by
    have h0 : ∫ p, (0 : Lp ℂ ∞ upperHalfPlaneMeasure) p * W p ∂upperHalfPlaneMeasure = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℂ ∞ upperHalfPlaneMeasure] with p hp
        change (0 : Lp ℂ ∞ upperHalfPlaneMeasure) p * W p = 0
        rw [hp, Pi.zero_apply, zero_mul])
    rw [← h0]; exact (MeasureTheory.Lp.weakStarTendsto_iff_integrable.mp hF_sub) W hW_int
  have havg_lim : Tendsto (fun n ↦ bergmanDiskAvgFun ρ φ (a (ψ n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using hW_lim.norm.add (hW_diff.const_mul ‖φ‖)))
    filter_upwards [hpair_eq] with n hpn; rw [hpn]
    have hFn_bnd : ∀ᵐ p : ℝ × ℝ ∂upperHalfPlaneMeasure, ‖(Fn n : ℝ × ℝ → ℂ) p‖ ≤ ‖φ‖ :=
      (Lp.ae_norm_le_norm_top _).mono fun _ hp ↦ hp.trans (norm_carlesonBlowupLp_le _ _ _ _)
    have h1 : Integrable (fun p ↦ (Fn n : ℝ × ℝ → ℂ) p * W p) upperHalfPlaneMeasure :=
      hW_int.bdd_mul (Lp.memLp (Fn n)).aestronglyMeasurable hFn_bnd
    have h2 :
        Integrable (fun p ↦ (Fn n : ℝ × ℝ → ℂ) p * (Wseq n p - W p)) upperHalfPlaneMeasure :=
      ((hWseq_int n).sub hW_int).bdd_mul (Lp.memLp (Fn n)).aestronglyMeasurable hFn_bnd
    calc ‖∫ p, (Fn n : ℝ × ℝ → ℂ) p * Wseq n p ∂upperHalfPlaneMeasure‖
        = ‖(∫ p, (Fn n : ℝ × ℝ → ℂ) p * W p ∂upperHalfPlaneMeasure) +
            ∫ p, (Fn n : ℝ × ℝ → ℂ) p * (Wseq n p - W p) ∂upperHalfPlaneMeasure‖ := by
          rw [← integral_add h1 h2]
          congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          dsimp only; rw [← mul_add, add_sub_cancel]
      _ ≤ ‖∫ p, (Fn n : ℝ × ℝ → ℂ) p * W p ∂upperHalfPlaneMeasure‖ +
            ‖∫ p, (Fn n : ℝ × ℝ → ℂ) p * (Wseq n p - W p) ∂upperHalfPlaneMeasure‖ :=
          norm_add_le _ _
      _ ≤ ‖∫ p, (Fn n : ℝ × ℝ → ℂ) p * W p ∂upperHalfPlaneMeasure‖ +
            ‖φ‖ * ∫ p, ‖Wseq n p - W p‖ ∂upperHalfPlaneMeasure := by
          gcongr; refine (norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]
          refine integral_mono_ae h2.norm (((hWseq_int n).sub hW_int).norm.const_mul ‖φ‖) ?_
          filter_upwards [hFn_bnd] with p hp
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp havg_lim) ε₀ hε₀
  have hN0 := hN N le_rfl; rw [dist_zero_right] at hN0
  have hge := ha_ge (ψ N); rw [dist_zero_right] at hge; linarith

/-- **Sufficiency in Theorem 1.2 for Bergman metric disks**: if
`Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0)`, then for every fixed
`r > 0`, `bergmanMetricAvgFun r φ a → 0` as `|a| → 1^-`. -/
theorem tendsto_bergmanMetricAvgFun_zero_of_uniform_carlesonBoxAvg
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hbox : Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
      diskUnitBoundaryFilter (𝓝 0) := by
  have hρ : Real.tanh r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, Real.tanh_lt_one r⟩
    have hexp := Real.exp_lt_exp.mpr (neg_lt_self hr)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith) (Real.cosh_pos r)
  exact (tendsto_bergmanDiskAvgFun_zero_of_uniform_carlesonBoxAvg hbox hρ).congr fun a ↦
    (bergmanMetricAvgFun_eq_bergmanDiskAvgFun r φ a.2).symm

end CarlesonSufficiency

end Papers.arxiv_2609_24614

end
