module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10575.LinearFractionalClassification
public import Papers.arxiv_2603_10575.ShadowingDefs
public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert

import PaperLib.Analysis.Fourier.HardyComposition
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Positive Shadowing for Hyperbolic Non-Automorphisms of Type I

This module formalizes Subsection 3.4 of `arXiv:2603.10575v2`
(`Arquivo_corrigido.tex`, lines 537–684), proving under standard
Lean axioms that every composition operator `C_φ` on `TauCeti.HardySpace` (`H²(𝔻)`) induced by a
hyperbolic non-automorphism of type I (`IsHNAI`) satisfies the positive shadowing property.

## Main declarations

- `Papers.arxiv_2603_10575.cayleyPaperEquiv`: unitary Cayley isomorphism between
  `TauCeti.HardySpace` and `Complex.HalfPlaneHardySpace` matching `γ(z) = (1 + z) / (1 - z)`.
- `Papers.arxiv_2603_10575.L2PosReal`,
  `Papers.arxiv_2603_10575.dilatedExpWeighted`: the dilated exponentially weighted operator
  `(W_a F)(t) = exp(-t(1 - a)) F(at)` on `L²(ℝ_+, dt)` for `0 < a < 1`.
- `Papers.arxiv_2603_10575.psiMap`, `Papers.arxiv_2603_10575.psiCompOp`,
  `Papers.arxiv_2603_10575.psiCompOp_paleyWienerEquiv`,
  `Papers.arxiv_2603_10575.cayleyPaperEquiv_lftCompOp_hyperbolicTypeIForm`: the Paley–Wiener
  and Cayley similarity chain `C_{φ_a} ∼ a⁻¹ C_{ψ_a} ∼ W_a`.
- `Papers.arxiv_2603_10575.subspaceM`, `Papers.arxiv_2603_10575.subspaceN`,
  `Papers.arxiv_2603_10575.invOnN`,
  `Papers.arxiv_2603_10575.isGeneralizedHyperbolic_dilatedExpWeighted`: direct-sum
  splitting `L²(ℝ_+) = M ⊕ N`, spectral radius `r(W_a|_M) = 0`, explicit right inverse `V_a` on
  `N` with `r(V_a) ≤ √a < 1`, and generalized hyperbolicity of `W_a`.
- `Papers.arxiv_2603_10575.denseRange_dilatedExpWeighted`,
  `Papers.arxiv_2603_10575.hasPositiveShadowing_dilatedExpWeighted`,
  `Papers.arxiv_2603_10575.LinearFractionalSelfMap.IsHNAI.hasPositiveShadowing`: dense range
  and positive shadowing for `W_a` (Corollary 3.7) and for every `HNA I` composition operator
  (Corollary 3.8).

## Source correspondence

In `Arquivo_corrigido.tex` (`arXiv:2603.10575v2`):
- Subsection 3.4 (`Arquivo_corrigido.tex:537-684`): Carmo–Noor similarities
  (`Arquivo_corrigido.tex:555-574`), Theorem 3.6 (`\label{Teo Difícil}`,
  `Arquivo_corrigido.tex:579-670`), Corollary 3.7 (`\label{W_a}`, `Arquivo_corrigido.tex:673`),
  and Corollary 3.8 (`\label{hyperbolic non-automorphism of type I}`,
  `Arquivo_corrigido.tex:678`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Hilbert space `L²(ℝ_+, dt)` and scaling/indicator helpers -/

/-- The Hilbert space `L²((0, ∞), dt)` of square-integrable complex-valued functions on `(0, ∞)`.
-/
abbrev L2PosReal : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))

section MeasureHelpers

private lemma map_mul_left_Ioi {c : ℝ} (hc : 0 < c) :
    Measure.map (fun t : ℝ ↦ c * t) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  have hm : Measurable (fun t : ℝ ↦ c * t) := (continuous_const.mul continuous_id).measurable
  have hpre : (fun t : ℝ ↦ c * t) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp [mul_pos_iff_of_pos_left hc]
  have hmap : Measure.map (fun t : ℝ ↦ c * t) (volume : Measure ℝ) =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, abs_of_pos hc] using Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  calc
    Measure.map (fun t : ℝ ↦ c * t) (volume.restrict (Ioi (0 : ℝ)))
        = Measure.map (fun t : ℝ ↦ c * t)
            ((volume : Measure ℝ).restrict ((fun t : ℝ ↦ c * t) ⁻¹' Ioi (0 : ℝ))) := by
          rw [hpre]
    _ = (Measure.map (fun t : ℝ ↦ c * t) (volume : Measure ℝ)).restrict (Ioi (0 : ℝ)) :=
          (Measure.restrict_map hm measurableSet_Ioi).symm
    _ = (ENNReal.ofReal c⁻¹ • (volume : Measure ℝ)).restrict (Ioi (0 : ℝ)) := by rw [hmap]
    _ = ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0 : ℝ)) := Measure.restrict_smul _ _ _

private lemma quasiMeasurePreserving_mul_left_Ioi {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun t : ℝ ↦ c * t)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) :=
  ⟨Continuous.aemeasurable (by fun_prop), by
    rw [map_mul_left_Ioi hc]; exact Measure.smul_absolutelyContinuous⟩

private lemma integral_comp_mul_left_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (g : ℝ → E) :
    ∫ t in Ioi (0 : ℝ), g (c * t) = c⁻¹ • ∫ s in Ioi (0 : ℝ), g s := by
  have himg : (fun t : ℝ ↦ c * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos hc ht, fun hy ↦ ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, ?_⟩⟩
    dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ by simpa using (hasDerivWithinAt_id x (Ioi 0)).const_mul c)
    ((mul_right_injective₀ hc.ne').injOn) g
  rw [himg] at hcov
  simp only [abs_of_pos hc, integral_smul] at hcov
  calc
    ∫ t in Ioi (0 : ℝ), g (c * t)
        = c⁻¹ • (c • ∫ t in Ioi (0 : ℝ), g (c * t)) := by
          rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    _ = c⁻¹ • ∫ s in Ioi (0 : ℝ), g s := by rw [← hcov]

private lemma memLp_comp_mul_left_Ioi {c : ℝ} (hc : 0 < c) (F : L2PosReal) :
    MemLp (fun t : ℝ ↦ F (c * t)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hsmul : MemLp (F : ℝ → ℂ) 2 (ENNReal.ofReal c⁻¹ • volume.restrict (Ioi (0 : ℝ))) :=
    (Lp.memLp F).smul_measure ENNReal.ofReal_ne_top
  rw [← map_mul_left_Ioi hc] at hsmul
  exact hsmul.comp_of_map (continuous_const.mul continuous_id).aemeasurable

private lemma eLpNorm_comp_mul_left_Ioi {c : ℝ} (hc : 0 < c) (F : L2PosReal) :
    eLpNorm (fun t : ℝ ↦ F (c * t)) 2 (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal (c ^ (-(1 / 2 : ℝ))) *
        eLpNorm (F : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hqmp := quasiMeasurePreserving_mul_left_Ioi hc
  have haes : AEStronglyMeasurable (F : ℝ → ℂ)
      (Measure.map (fun t : ℝ ↦ c * t) (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [map_mul_left_Ioi hc]; exact (Lp.aestronglyMeasurable F).smul_measure _
  have hmap := eLpNorm_map_measure haes hqmp.aemeasurable (p := 2)
  change eLpNorm (F : ℝ → ℂ) 2
      (Measure.map (fun t : ℝ ↦ c * t) (volume.restrict (Ioi (0 : ℝ)))) =
    eLpNorm (fun t : ℝ ↦ F (c * t)) 2 (volume.restrict (Ioi (0 : ℝ))) at hmap
  rw [← hmap, map_mul_left_Ioi hc,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne']
  have hpow : (ENNReal.ofReal c⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal =
      ENNReal.ofReal (c ^ (-(1 / 2 : ℝ))) := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  rw [hpow, smul_eq_mul]

private lemma eLpNorm_real_const_mul {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℂ) :
    eLpNorm (fun t : ℝ ↦ (c : ℂ) * f t) 2 (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal c * eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hsmul : (fun t : ℝ ↦ (c : ℂ) * f t) = c • f := by ext t; simp [Complex.real_smul]
  rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]

private lemma norm_toLp_le_of_eLpNorm_le {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    {r : ℝ} (hr : 0 ≤ r)
    (hle : eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) ≤
      ENNReal.ofReal r * eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ‖hf.toLp f‖ ≤ r * ‖hg.toLp g‖ := by
  have h1 : eLpNorm (hf.toLp f : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) =
      eLpNorm f 2 (volume.restrict (Ioi (0 : ℝ))) := eLpNorm_congr_ae hf.coeFn_toLp
  have h2 : eLpNorm (hg.toLp g : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) =
      eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ))) := eLpNorm_congr_ae hg.coeFn_toLp
  rw [Lp.norm_def, Lp.norm_def, h1, h2]
  have htr : r * (eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ)))).toReal =
      (ENNReal.ofReal r * eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ)))).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  rw [htr]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hle

private lemma ae_imp_of_ae_restrict_Ioi {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioi (0 : ℝ)) {F : L2PosReal} (hF : ∀ᵐ t ∂(volume.restrict s), F t = 0) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ s → F t = 0 := by
  rwa [← ae_restrict_iff' hs, Measure.restrict_restrict hs, Set.inter_eq_left.mpr hsub]

private lemma ae_restrict_Ioi_of_imp {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioi (0 : ℝ)) {F : L2PosReal}
    (hF : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ s → F t = 0) :
    ∀ᵐ t ∂(volume.restrict s), F t = 0 := by
  rw [← Set.inter_eq_left.mpr hsub, ← Measure.restrict_restrict hs, ae_restrict_iff' hs]
  exact hF

private lemma inner_L2PosReal_eq_integral (F G : L2PosReal) :
    ⟪F, G⟫_ℂ = ∫ t in Ioi (0 : ℝ), star (F t) * G t :=
  (L2.inner_def F G).trans
    (integral_congr_ae (ae_of_all _ fun t ↦ by simp [RCLike.inner_apply, mul_comm]))

private lemma integral_norm_sq_L2PosReal (F : L2PosReal) :
    ∫ t in Ioi (0 : ℝ), ‖F t‖ ^ 2 = ‖F‖ ^ 2 := by
  have h := inner_L2PosReal_eq_integral F F
  rw [inner_self_eq_norm_sq_to_K, show (fun t : ℝ ↦ star (F t) * F t) =
      fun t : ℝ ↦ ((‖F t‖ ^ 2 : ℝ) : ℂ) by ext t; simp [Complex.conj_mul'],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

private lemma integrable_norm_sq_L2PosReal (F : L2PosReal) :
    Integrable (fun t : ℝ ↦ ‖F t‖ ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)

private lemma memLp_indicator_L2PosReal {s : Set ℝ} (hs : MeasurableSet s) (F : L2PosReal) :
    MemLp (s.indicator (F : ℝ → ℂ)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp F).mono ((Lp.aestronglyMeasurable F).indicator hs)
    (ae_of_all _ fun t ↦ by by_cases ht : t ∈ s <;> simp [ht])

private def indicatorCLM (s : Set ℝ) (hs : MeasurableSet s) : L2PosReal →L[ℂ] L2PosReal :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ (memLp_indicator_L2PosReal hs F).toLp (s.indicator (F : ℝ → ℂ))
      map_add' := fun F₁ F₂ ↦ by
        ext1
        filter_upwards [(memLp_indicator_L2PosReal hs (F₁ + F₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicator_L2PosReal hs F₁).toLp _)
            ((memLp_indicator_L2PosReal hs F₂).toLp _),
          (memLp_indicator_L2PosReal hs F₁).coeFn_toLp,
          (memLp_indicator_L2PosReal hs F₂).coeFn_toLp,
          Lp.coeFn_add F₁ F₂] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases ht : t ∈ s
        · simp only [Set.indicator_of_mem ht]
          simpa only [Pi.add_apply] using h5
        · simp [ht]
      map_smul' := fun c F ↦ by
        ext1
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_indicator_L2PosReal hs (c • F)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicator_L2PosReal hs F).toLp _),
          (memLp_indicator_L2PosReal hs F).coeFn_toLp,
          Lp.coeFn_smul c F] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        by_cases ht : t ∈ s
        · simp only [Set.indicator_of_mem ht]
          simpa only [Pi.smul_apply, smul_eq_mul] using h4
        · simp [ht] }
    1
    (fun F ↦ by
      have hmono : eLpNorm (s.indicator (F : ℝ → ℂ)) 2 (volume.restrict (Ioi (0 : ℝ))) ≤
          ENNReal.ofReal 1 * eLpNorm (F : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) := by
        rw [ENNReal.ofReal_one, one_mul]
        exact eLpNorm_mono_ae (memLp_indicator_L2PosReal hs F).aestronglyMeasurable
          (ae_of_all _ fun t ↦ by by_cases ht : t ∈ s <;> simp [ht])
      have hnorm := norm_toLp_le_of_eLpNorm_le (memLp_indicator_L2PosReal hs F) (Lp.memLp F)
        zero_le_one hmono
      rwa [Lp.toLp_coeFn] at hnorm)

private lemma indicatorCLM_ae_eq (s : Set ℝ) (hs : MeasurableSet s) (F : L2PosReal) :
    (indicatorCLM s hs F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] s.indicator (F : ℝ → ℂ) :=
  (memLp_indicator_L2PosReal hs F).coeFn_toLp

private lemma indicatorCLM_eq_zero_iff {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioi (0 : ℝ)) (F : L2PosReal) :
    indicatorCLM s hs F = 0 ↔ ∀ᵐ t ∂(volume.restrict s), F t = 0 := by
  constructor
  · intro h0
    have h1 : (indicatorCLM s hs F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    have h2 : s.indicator (F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
      (indicatorCLM_ae_eq s hs F).symm.trans h1
    refine ae_restrict_Ioi_of_imp hs hsub ?_
    filter_upwards [h2] with t ht hts
    simpa [hts] using ht
  · intro h0
    have h0' := ae_imp_of_ae_restrict_Ioi hs hsub h0
    ext1
    filter_upwards [indicatorCLM_ae_eq s hs F, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ))),
      h0'] with t h1 h2 h3
    rw [h1, h2]
    by_cases hts : t ∈ s <;> simp [hts, h3]

end MeasureHelpers

/-! ### Paper Cayley isomorphism -/

section PaperCayley

private lemma cayley_one_add_ne_zero_of_openRightHalfPlane {w : ℂ}
    (hw : w ∈ Complex.openRightHalfPlane) : 1 + w ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [Complex.mem_openRightHalfPlane_iff.mp hw]

private lemma cayley_mem_ball_of_openRightHalfPlane {w : ℂ}
    (hw : w ∈ Complex.openRightHalfPlane) :
    (1 - w) / (1 + w) ∈ Metric.ball (0 : ℂ) 1 := by
  have hne : 1 + w ≠ 0 := cayley_one_add_ne_zero_of_openRightHalfPlane hw
  have hdiff : 0 < ‖1 + w‖ ^ 2 - ‖1 - w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      Complex.sub_re, Complex.sub_im, zero_sub]
    linarith [Complex.mem_openRightHalfPlane_iff.mp hw]
  rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  nlinarith [norm_nonneg (1 - w), norm_nonneg (1 + w)]

/-- The unitary Cayley equivalence `TauCeti.HardySpace ≃ₗᵢ[ℂ] Complex.HalfPlaneHardySpace`
corresponding to `γ(z) = (1 + z) / (1 - z)`, obtained by composing the boundary reflection `z ↦ -z`
with `Complex.HalfPlaneHardySpace.cayleyEquiv`. -/
def cayleyPaperEquiv : TauCeti.HardySpace ≃ₗᵢ[ℂ] Complex.HalfPlaneHardySpace :=
  (TauCeti.HardySpace.compositionOpRotation (-1 : ℂ) (by norm_num)).trans
    Complex.HalfPlaneHardySpace.cayleyEquiv

theorem cayleyPaperEquiv_def :
    cayleyPaperEquiv =
      (TauCeti.HardySpace.compositionOpRotation (-1 : ℂ) (by norm_num)).trans
        Complex.HalfPlaneHardySpace.cayleyEquiv := by rfl

/-- Holomorphic evaluation formula for `cayleyPaperEquiv` on the open right half-plane. -/
@[simp]
theorem halfPlaneFunction_cayleyPaperEquiv (f : TauCeti.HardySpace) {w : ℂ}
    (hw : w ∈ Complex.openRightHalfPlane) :
    (cayleyPaperEquiv f).halfPlaneFunction w =
      (Real.sqrt 2 : ℂ) / (1 + w) * f.diskFunction ((w - 1) / (w + 1)) := by
  have hwball : (1 - w) / (1 + w) ∈ Metric.ball (0 : ℂ) 1 :=
    cayley_mem_ball_of_openRightHalfPlane hw
  have hrot_eq :
      (TauCeti.HardySpace.compositionOpRotation (-1 : ℂ) (by norm_num) f).diskFunction
        ((1 - w) / (1 + w)) = f.diskFunction ((w - 1) / (w + 1)) := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (-1 : ℂ) * z) (Metric.ball 0 1) :=
      ((differentiable_const (-1 : ℂ)).mul differentiable_id).differentiableOn
    have hmaps : Set.MapsTo (fun z : ℂ ↦ (-1 : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz
    change ((TauCeti.HardySpace.compositionOpRotation (-1 : ℂ) (by norm_num) :
        TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) f).diskFunction ((1 - w) / (1 + w)) = _
    rw [TauCeti.HardySpace.toContinuousLinearMap_compositionOpRotation (-1 : ℂ) (by norm_num)
        hdiff hmaps,
      TauCeti.HardySpace.diskFunction_compositionOp hdiff hmaps f hwball]
    congr 1
    have h1w : 1 + w ≠ 0 := cayley_one_add_ne_zero_of_openRightHalfPlane hw
    have hw1 : w + 1 ≠ 0 := add_comm 1 w ▸ h1w
    field_simp [h1w, hw1]
    ring
  rw [cayleyPaperEquiv_def, LinearIsometryEquiv.trans_apply,
    Complex.HalfPlaneHardySpace.halfPlaneFunction_cayleyEquiv _ hw, hrot_eq]

/-- Inverse holomorphic evaluation formula for `cayleyPaperEquiv.symm` on the open unit disk. -/
@[simp]
theorem diskFunction_cayleyPaperEquiv_symm (g : Complex.HalfPlaneHardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (cayleyPaperEquiv.symm g).diskFunction z =
      (Real.sqrt 2 : ℂ) / (1 - z) * g.halfPlaneFunction ((1 + z) / (1 - z)) := by
  have hmball : -z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hdiff : DifferentiableOn ℂ (fun u : ℂ ↦ starRingEnd ℂ (-1 : ℂ) * u) (Metric.ball 0 1) :=
    ((differentiable_const _).mul differentiable_id).differentiableOn
  have hmaps : Set.MapsTo (fun u : ℂ ↦ starRingEnd ℂ (-1 : ℂ) * u)
      (Metric.ball 0 1) (Metric.ball 0 1) := fun u hu ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hu
  rw [cayleyPaperEquiv_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    TauCeti.HardySpace.symm_compositionOpRotation]
  change ((TauCeti.HardySpace.compositionOpRotation (starRingEnd ℂ (-1 : ℂ)) _ :
      TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
      (Complex.HalfPlaneHardySpace.cayleyEquiv.symm g)).diskFunction z = _
  rw [TauCeti.HardySpace.toContinuousLinearMap_compositionOpRotation _ _ hdiff hmaps,
    TauCeti.HardySpace.diskFunction_compositionOp hdiff hmaps _ hz]
  simp only [map_neg, map_one, neg_one_mul]
  rw [Complex.HalfPlaneHardySpace.diskFunction_cayleyEquiv_symm _ hmball,
    show (1 + -z : ℂ) = 1 - z by ring, show (1 - -z : ℂ) = 1 + z by ring]

end PaperCayley

/-! ### The operator `W_a` on `L²(ℝ_+, dt)` -/

section DilatedExpWeighted

private lemma dilatedExpWeightedFun_memLp (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (F : L2PosReal) :
    MemLp (fun t : ℝ ↦ (Real.exp (-t * (1 - a)) : ℂ) * F (a * t)) 2
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hcomp := memLp_comp_mul_left_Ioi ha0 F
  have haes : AEStronglyMeasurable
      (fun t : ℝ ↦ (Real.exp (-t * (1 - a)) : ℂ) * F (a * t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hcomp.aestronglyMeasurable
  refine hcomp.mono haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- The bounded linear operator `W_a : L²(ℝ_+, dt) → L²(ℝ_+, dt)` defined for `0 < a < 1` by
`(W_a F)(t) = exp(-t(1 - a)) F(a t)`. -/
def dilatedExpWeighted (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : L2PosReal →L[ℂ] L2PosReal :=
  LinearMap.mkContinuous
    { toFun := fun F ↦
        (dilatedExpWeightedFun_memLp a ha0 ha1 F).toLp
          (fun t : ℝ ↦ (Real.exp (-t * (1 - a)) : ℂ) * F (a * t))
      map_add' := fun F₁ F₂ ↦ by
        ext1
        have hqmp := (quasiMeasurePreserving_mul_left_Ioi ha0).ae_eq_comp (Lp.coeFn_add F₁ F₂)
        filter_upwards [(dilatedExpWeightedFun_memLp a ha0 ha1 (F₁ + F₂)).coeFn_toLp,
          Lp.coeFn_add ((dilatedExpWeightedFun_memLp a ha0 ha1 F₁).toLp _)
            ((dilatedExpWeightedFun_memLp a ha0 ha1 F₂).toLp _),
          (dilatedExpWeightedFun_memLp a ha0 ha1 F₁).coeFn_toLp,
          (dilatedExpWeightedFun_memLp a ha0 ha1 F₂).coeFn_toLp,
          hqmp] with t h1 h2 h3 h4 h5
        have h5' : ((F₁ + F₂ : L2PosReal) : ℝ → ℂ) (a * t) = F₁ (a * t) + F₂ (a * t) := h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5', mul_add]
      map_smul' := fun c F ↦ by
        ext1
        simp only [RingHom.id_apply]
        have hqmp := (quasiMeasurePreserving_mul_left_Ioi ha0).ae_eq_comp (Lp.coeFn_smul c F)
        filter_upwards [(dilatedExpWeightedFun_memLp a ha0 ha1 (c • F)).coeFn_toLp,
          Lp.coeFn_smul c ((dilatedExpWeightedFun_memLp a ha0 ha1 F).toLp _),
          (dilatedExpWeightedFun_memLp a ha0 ha1 F).coeFn_toLp,
          hqmp] with t h1 h2 h3 h4
        have h4' : ((c • F : L2PosReal) : ℝ → ℂ) (a * t) = c * F (a * t) := h4
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4']
        ring }
    (a ^ (-(1 / 2 : ℝ)))
    (fun F ↦ by
      have hle : eLpNorm (fun t : ℝ ↦ (Real.exp (-t * (1 - a)) : ℂ) * F (a * t)) 2
            (volume.restrict (Ioi (0 : ℝ))) ≤
          ENNReal.ofReal (a ^ (-(1 / 2 : ℝ))) *
            eLpNorm (F : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) := by
        rw [← eLpNorm_comp_mul_left_Ioi ha0 F]
        refine eLpNorm_mono_ae (dilatedExpWeightedFun_memLp a ha0 ha1 F).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
      have hnorm := norm_toLp_le_of_eLpNorm_le (dilatedExpWeightedFun_memLp a ha0 ha1 F)
        (Lp.memLp F) (Real.rpow_nonneg ha0.le _) hle
      rwa [Lp.toLp_coeFn] at hnorm)

/-- Almost-everywhere formula for `dilatedExpWeighted a ha0 ha1 F` on `(0, ∞)`. -/
theorem dilatedExpWeighted_ae_eq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (F : L2PosReal) :
    (dilatedExpWeighted a ha0 ha1 F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ (Real.exp (-t * (1 - a)) : ℂ) * F (a * t) :=
  (dilatedExpWeightedFun_memLp a ha0 ha1 F).coeFn_toLp

/-- Operator norm bound for `dilatedExpWeighted a ha0 ha1` on `L2PosReal`. -/
theorem norm_dilatedExpWeighted_le (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (F : L2PosReal) :
    ‖dilatedExpWeighted a ha0 ha1 F‖ ≤ a ^ (-(1 / 2 : ℝ)) * ‖F‖ :=
  (dilatedExpWeighted a ha0 ha1).le_opNorm F |>.trans <|
    mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg ha0.le _) _) (norm_nonneg F)

/-- Almost-everywhere formula for the `n`-th iterate `(dilatedExpWeighted a ha0 ha1) ^ n` on
`(0, ∞)`. -/
theorem dilatedExpWeighted_pow_ae_eq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ)
    (F : L2PosReal) :
    (((dilatedExpWeighted a ha0 ha1) ^ n) F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ (Real.exp (-t * (1 - a ^ n)) : ℂ) * F (a ^ n * t) := by
  induction n with
  | zero => filter_upwards with t; simp
  | succ n ih =>
    have hpow : ((dilatedExpWeighted a ha0 ha1) ^ (n + 1)) F =
        dilatedExpWeighted a ha0 ha1 (((dilatedExpWeighted a ha0 ha1) ^ n) F) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    have hcomp := (quasiMeasurePreserving_mul_left_Ioi ha0).ae_eq_comp ih
    filter_upwards [dilatedExpWeighted_ae_eq a ha0 ha1 (((dilatedExpWeighted a ha0 ha1) ^ n) F),
      hcomp] with t h1 h2
    have h2' : (((dilatedExpWeighted a ha0 ha1) ^ n) F : ℝ → ℂ) (a * t) =
        (Real.exp (-(a * t) * (1 - a ^ n)) : ℂ) * F (a ^ n * (a * t)) := h2
    rw [h1, h2', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    · congr 2; rw [pow_succ]; ring
    · rw [pow_succ, mul_assoc]

private lemma norm_dilatedExpWeighted_pow_sq_eq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ)
    (F : L2PosReal) :
    ‖((dilatedExpWeighted a ha0 ha1) ^ n) F‖ ^ 2 =
      (a ^ n)⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-2 * s * ((a ^ n)⁻¹ - 1)) * ‖F s‖ ^ 2 := by
  rw [← integral_norm_sq_L2PosReal (((dilatedExpWeighted a ha0 ha1) ^ n) F)]
  have hcongr :
      (fun t : ℝ ↦ ‖(((dilatedExpWeighted a ha0 ha1) ^ n) F) t‖ ^ 2) =ᵐ[
          volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ Real.exp (-2 * t * (1 - a ^ n)) * ‖F (a ^ n * t)‖ ^ 2 := by
    filter_upwards [dilatedExpWeighted_pow_ae_eq a ha0 ha1 n F] with t ht
    rw [ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]
    congr 2; ring
  have halg : ∀ t : ℝ,
      Real.exp (-2 * t * (1 - a ^ n)) * ‖F (a ^ n * t)‖ ^ 2 =
        (fun s : ℝ ↦ Real.exp (-2 * s * ((a ^ n)⁻¹ - 1)) * ‖F s‖ ^ 2) (a ^ n * t) := fun t ↦ by
    congr 2; field_simp [(pow_pos ha0 n).ne']
  rw [integral_congr_ae hcongr]
  simp_rw [halg]
  rw [integral_comp_mul_left_Ioi (pow_pos ha0 n)
      (fun s : ℝ ↦ Real.exp (-2 * s * ((a ^ n)⁻¹ - 1)) * ‖F s‖ ^ 2), smul_eq_mul]

end DilatedExpWeighted

/-! ### Paley–Wiener and Cayley diagram -/

section PaleyWienerAndCayley

/-- The right half-plane self-map `ψ_a(w) = a⁻¹ w + (a⁻¹ - 1)` for `a > 0`. -/
def psiMap (a : ℝ) (w : ℂ) : ℂ :=
  (a : ℂ)⁻¹ * w + ((a : ℂ)⁻¹ - 1)

theorem psiMap_def (a : ℝ) :
    psiMap a = fun w : ℂ ↦ (a : ℂ)⁻¹ * w + ((a : ℂ)⁻¹ - 1) := by rfl

@[simp]
theorem psiMap_apply (a : ℝ) (w : ℂ) :
    psiMap a w = (a : ℂ)⁻¹ * w + ((a : ℂ)⁻¹ - 1) := by rfl

/-- `psiMap a` maps `Complex.openRightHalfPlane` into itself for `0 < a < 1`. -/
theorem psiMap_mem_openRightHalfPlane (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) {w : ℂ}
    (hw : w ∈ Complex.openRightHalfPlane) :
    psiMap a w ∈ Complex.openRightHalfPlane := by
  rw [Complex.mem_openRightHalfPlane_iff] at hw ⊢
  simp only [psiMap_apply, Complex.add_re, Complex.mul_re, Complex.inv_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal, Complex.sub_re,
    Complex.one_re, zero_mul, sub_zero, Complex.inv_im, neg_zero, zero_div]
  have hinv : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
  have ha_sq : a / (a * a) = a⁻¹ := by field_simp [ha0.ne']
  rw [ha_sq]
  nlinarith

/-- Composition operator `C_{ψ_a}` on `Complex.HalfPlaneHardySpace` constructed via
`Complex.paleyWienerEquiv` and `a • W_a`. -/
def psiCompOp (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Complex.HalfPlaneHardySpace →L[ℂ] Complex.HalfPlaneHardySpace :=
  (a : ℂ) • (Complex.paleyWienerEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    dilatedExpWeighted a ha0 ha1 ∘L
      Complex.paleyWienerEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap)

/-- Paley–Wiener intertwining between `a⁻¹ C_{ψ_a}` on `H²(ℂ_+)` and `W_a` on `L²(ℝ_+)`. -/
theorem psiCompOp_paleyWienerEquiv (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (a : ℂ)⁻¹ • psiCompOp a ha0 ha1 =
      Complex.paleyWienerEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        dilatedExpWeighted a ha0 ha1 ∘L
          Complex.paleyWienerEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  rw [psiCompOp, smul_smul, inv_mul_cancel₀ haC, one_smul]

/-- Operator similarity between `a⁻¹ C_{ψ_a}` on `H²(ℂ_+)` and `W_a` on `L²(ℝ_+)`. -/
theorem areSimilar_smul_psiCompOp_dilatedExpWeighted (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    AreSimilar ((a : ℂ)⁻¹ • psiCompOp a ha0 ha1) (dilatedExpWeighted a ha0 ha1) :=
  ⟨Complex.paleyWienerEquiv.toContinuousLinearEquiv.symm, psiCompOp_paleyWienerEquiv a ha0 ha1⟩

/-- `psiCompOp a ha0 ha1` satisfies `Complex.HalfPlaneHardySpace.IsCompositionOp (psiMap a)`. -/
theorem isCompositionOp_psiCompOp (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Complex.HalfPlaneHardySpace.IsCompositionOp (psiMap a) (psiCompOp a ha0 ha1) := by
  rw [Complex.HalfPlaneHardySpace.isCompositionOp_iff]
  intro f w hw
  have hpsiw : psiMap a w ∈ Complex.openRightHalfPlane :=
    psiMap_mem_openRightHalfPlane a ha0 ha1 hw
  let σ : L2PosReal := Complex.paleyWienerEquiv.symm f
  have hlap : Complex.halfPlaneLaplace (dilatedExpWeighted a ha0 ha1 σ : ℝ → ℂ) w =
      Complex.halfPlaneLaplace
        (fun t : ℝ ↦ (Real.exp (-t * (1 - a)) : ℂ) * σ (a * t)) w :=
    congrFun (Complex.halfPlaneLaplace_congr_ae (dilatedExpWeighted_ae_eq a ha0 ha1 σ)) w
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have halg : ∀ t : ℝ,
      ((Real.exp (-t * (1 - a)) : ℂ) * σ (a * t)) * Complex.exp (-w * (t : ℂ)) =
        σ (a * t) * Complex.exp (-psiMap a w * ((a * t : ℝ) : ℂ)) := fun t ↦ by
    have hexp : (Real.exp (-t * (1 - a)) : ℂ) * Complex.exp (-w * (t : ℂ)) =
        Complex.exp (-psiMap a w * ((a * t : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [psiMap_apply]
      push_cast; field_simp [haC]; ring
    calc
      ((Real.exp (-t * (1 - a)) : ℂ) * σ (a * t)) * Complex.exp (-w * (t : ℂ))
          = σ (a * t) * ((Real.exp (-t * (1 - a)) : ℂ) * Complex.exp (-w * (t : ℂ))) := by ring
      _ = σ (a * t) * Complex.exp (-psiMap a w * ((a * t : ℝ) : ℂ)) := by rw [hexp]
  have hcov :
      (∫ t in Ioi (0 : ℝ), σ (a * t) * Complex.exp (-psiMap a w * ((a * t : ℝ) : ℂ))) =
        (a : ℂ)⁻¹ * Complex.halfPlaneLaplace (σ : ℝ → ℂ) (psiMap a w) := by
    rw [Complex.halfPlaneLaplace_def]
    simpa only [Complex.real_smul, Complex.ofReal_inv] using
      integral_comp_mul_left_Ioi ha0 (fun s : ℝ ↦ σ s * Complex.exp (-psiMap a w * (s : ℂ)))
  rw [psiCompOp, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Complex.HalfPlaneHardySpace.halfPlaneFunction_smul]
  change (a : ℂ) *
      (Complex.paleyWienerEquiv (dilatedExpWeighted a ha0 ha1 σ)).halfPlaneFunction w = _
  rw [Complex.HalfPlaneHardySpace.halfPlaneFunction_paleyWienerEquiv _ hw, hlap,
    Complex.halfPlaneLaplace_def]
  simp_rw [halg]
  rw [hcov, ← mul_assoc, mul_inv_cancel₀ haC, one_mul,
    ← Complex.HalfPlaneHardySpace.halfPlaneFunction_paleyWienerEquiv σ hpsiw,
    Complex.paleyWienerEquiv.apply_symm_apply]

/-- `psiMap a` induces a bounded composition operator on `Complex.HalfPlaneHardySpace`. -/
theorem hasBoundedCompOp_psiMap (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Complex.HalfPlaneHardySpace.HasBoundedCompOp (psiMap a) :=
  Complex.HalfPlaneHardySpace.hasBoundedCompOp_iff.mpr
    ⟨psiCompOp a ha0 ha1, isCompositionOp_psiCompOp a ha0 ha1⟩

/-- The canonical composition operator `compOp` for `psiMap a` coincides with `psiCompOp`. -/
theorem compOp_psiMap_eq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Complex.HalfPlaneHardySpace.compOp (hasBoundedCompOp_psiMap a ha0 ha1) =
      psiCompOp a ha0 ha1 :=
  Complex.HalfPlaneHardySpace.compOp_eq_of_isCompositionOp
    (hasBoundedCompOp_psiMap a ha0 ha1) (isCompositionOp_psiCompOp a ha0 ha1)

/-- Cayley intertwining between `a⁻¹ C_{ψ_a}` on `H²(ℂ_+)` and `C_{φ_a}` on `H²(𝔻)`. -/
theorem cayleyPaperEquiv_lftCompOp_hyperbolicTypeIForm (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (a : ℂ)⁻¹ • psiCompOp a ha0 ha1 =
      cayleyPaperEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        lftCompOp (hyperbolicTypeIForm a ha0 ha1) ∘L
          cayleyPaperEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap := by
  ext1 g
  refine Complex.HalfPlaneHardySpace.ext_halfPlaneFunction fun w hw ↦ ?_
  have hpsiw : psiMap a w ∈ Complex.openRightHalfPlane :=
    psiMap_mem_openRightHalfPlane a ha0 ha1 hw
  have hwball : (w - 1) / (w + 1) ∈ Metric.ball (0 : ℂ) 1 := by
    have h1 := cayley_mem_ball_of_openRightHalfPlane hw
    have h1w : 1 + w ≠ 0 := cayley_one_add_ne_zero_of_openRightHalfPlane hw
    have hw1 : w + 1 ≠ 0 := add_comm 1 w ▸ h1w
    have hneg : -((1 - w) / (1 + w)) = (w - 1) / (w + 1) := by
      field_simp [h1w, hw1]; ring
    rw [← hneg]
    simpa [Metric.mem_ball, dist_zero_right] using h1
  have h1w : 1 + w ≠ 0 := cayley_one_add_ne_zero_of_openRightHalfPlane hw
  have hw1 : w + 1 ≠ 0 := add_comm 1 w ▸ h1w
  have h1p : 1 + psiMap a w ≠ 0 := cayley_one_add_ne_zero_of_openRightHalfPlane hpsiw
  have hpsi1 : psiMap a w + 1 ≠ 0 := by rw [add_comm]; exact h1p
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hprefac :
      (a : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) / (1 + psiMap a w)) = (Real.sqrt 2 : ℂ) / (1 + w) := by
    have halg : 1 + psiMap a w = (a : ℂ)⁻¹ * (1 + w) := by rw [psiMap_apply]; ring
    rw [halg]
    field_simp [haC, h1w]
  have harg :
      (psiMap a w - 1) / (psiMap a w + 1) =
        hyperbolicTypeIForm a ha0 ha1 ((w - 1) / (w + 1)) := by
    have halg1 : psiMap a w + 1 = (a : ℂ)⁻¹ * (w + 1) := by rw [psiMap_apply]; ring
    have halg2 : psiMap a w - 1 = (a : ℂ)⁻¹ * (w + 1 - 2 * (a : ℂ)) := by
      rw [psiMap_apply]; field_simp [haC]; ring
    rw [hyperbolicTypeIForm_apply, halg1, halg2]
    field_simp [haC, hw1]; ring
  have hpsi := Complex.HalfPlaneHardySpace.isCompositionOp_iff.mp
    (isCompositionOp_psiCompOp a ha0 ha1) g w hw
  have hconv : g.halfPlaneFunction (psiMap a w) =
      (cayleyPaperEquiv (cayleyPaperEquiv.symm g)).halfPlaneFunction (psiMap a w) := by
    rw [cayleyPaperEquiv.apply_symm_apply]
  change (((a : ℂ)⁻¹ • psiCompOp a ha0 ha1) g).halfPlaneFunction w =
    (cayleyPaperEquiv (lftCompOp (hyperbolicTypeIForm a ha0 ha1)
      (cayleyPaperEquiv.symm g))).halfPlaneFunction w
  rw [smul_apply, Complex.HalfPlaneHardySpace.halfPlaneFunction_smul, hpsi,
    halfPlaneFunction_cayleyPaperEquiv _ hw, diskFunction_lftCompOp _ _ hwball,
    hconv, halfPlaneFunction_cayleyPaperEquiv _ hpsiw, ← mul_assoc, hprefac, harg]

/-- Operator similarity between `lftCompOp (hyperbolicTypeIForm a ha0 ha1)` and
`a⁻¹ • psiCompOp a ha0 ha1`. -/
theorem areSimilar_lftCompOp_hyperbolicTypeIForm_smul_psiCompOp (a : ℝ) (ha0 : 0 < a)
    (ha1 : a < 1) :
    AreSimilar (lftCompOp (hyperbolicTypeIForm a ha0 ha1)) ((a : ℂ)⁻¹ • psiCompOp a ha0 ha1) := by
  refine ⟨cayleyPaperEquiv.toContinuousLinearEquiv, ?_⟩
  ext1 f
  have h := DFunLike.congr_fun (cayleyPaperEquiv_lftCompOp_hyperbolicTypeIForm a ha0 ha1)
    (cayleyPaperEquiv f)
  have h2 := congrArg cayleyPaperEquiv.symm h
  simpa using h2.symm

/-- Operator similarity between `lftCompOp (hyperbolicTypeIForm a ha0 ha1)` and
`dilatedExpWeighted a ha0 ha1`. -/
theorem areSimilar_lftCompOp_hyperbolicTypeIForm_dilatedExpWeighted (a : ℝ) (ha0 : 0 < a)
    (ha1 : a < 1) :
    AreSimilar (lftCompOp (hyperbolicTypeIForm a ha0 ha1)) (dilatedExpWeighted a ha0 ha1) :=
  (areSimilar_lftCompOp_hyperbolicTypeIForm_smul_psiCompOp a ha0 ha1).trans
    (areSimilar_smul_psiCompOp_dilatedExpWeighted a ha0 ha1)

end PaleyWienerAndCayley

/-! ### Generalized hyperbolicity of `W_a` -/

section GeneralizedHyperbolicity

/-- Contracting subspace `M = {F ∈ L²(ℝ_+) : F = 0 a.e. on (0, a)}`. -/
def subspaceM (a : ℝ) : Submodule ℂ L2PosReal where
  carrier := {F : L2PosReal | ∀ᵐ t ∂(volume.restrict (Ioo 0 a)), F t = 0}
  zero_mem' := by
    change ∀ᵐ t ∂(volume.restrict (Ioo 0 a)), (0 : L2PosReal) t = 0
    have h0 := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0)
      (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    filter_upwards [h0] with t ht
    exact ht
  add_mem' := fun {F₁ F₂} h₁ h₂ ↦ by
    change ∀ᵐ t ∂(volume.restrict (Ioo 0 a)), (F₁ + F₂ : L2PosReal) t = 0
    have hadd := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0)
      (Lp.coeFn_add F₁ F₂)
    filter_upwards [hadd, h₁, h₂] with t ht ht1 ht2
    rw [ht, Pi.add_apply, ht1, ht2, add_zero]
  smul_mem' := fun c {F} hF ↦ by
    change ∀ᵐ t ∂(volume.restrict (Ioo 0 a)), (c • F : L2PosReal) t = 0
    have hsmul := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0)
      (Lp.coeFn_smul c F)
    filter_upwards [hsmul, hF] with t ht htF
    rw [ht, Pi.smul_apply, smul_eq_mul, htF, mul_zero]

@[simp]
theorem mem_subspaceM_iff {a : ℝ} {F : L2PosReal} :
    F ∈ subspaceM a ↔ ∀ᵐ t ∂(volume.restrict (Ioo 0 a)), F t = 0 := by rfl

/-- Expanding subspace `N = {F ∈ L²(ℝ_+) : F = 0 a.e. on [a, ∞)}` for `0 < a`. -/
def subspaceN (a : ℝ) (ha0 : 0 < a) : Submodule ℂ L2PosReal where
  carrier := {F : L2PosReal | ∀ᵐ t ∂(volume.restrict (Ici a)), F t = 0}
  zero_mem' := by
    change ∀ᵐ t ∂(volume.restrict (Ici a)), (0 : L2PosReal) t = 0
    have h0 := ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ioi.mpr ha0)
      (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    filter_upwards [h0] with t ht
    exact ht
  add_mem' := fun {F₁ F₂} h₁ h₂ ↦ by
    change ∀ᵐ t ∂(volume.restrict (Ici a)), (F₁ + F₂ : L2PosReal) t = 0
    have hadd := ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ioi.mpr ha0)
      (Lp.coeFn_add F₁ F₂)
    filter_upwards [hadd, h₁, h₂] with t ht ht1 ht2
    rw [ht, Pi.add_apply, ht1, ht2, add_zero]
  smul_mem' := fun c {F} hF ↦ by
    change ∀ᵐ t ∂(volume.restrict (Ici a)), (c • F : L2PosReal) t = 0
    have hsmul := ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ioi.mpr ha0)
      (Lp.coeFn_smul c F)
    filter_upwards [hsmul, hF] with t ht htF
    rw [ht, Pi.smul_apply, smul_eq_mul, htF, mul_zero]

@[simp]
theorem mem_subspaceN_iff {a : ℝ} {ha0 : 0 < a} {F : L2PosReal} :
    F ∈ subspaceN a ha0 ↔ ∀ᵐ t ∂(volume.restrict (Ici a)), F t = 0 := by rfl

/-- `subspaceM a` is a closed subspace of `L2PosReal`. -/
theorem isClosed_subspaceM (a : ℝ) : IsClosed (subspaceM a : Set L2PosReal) := by
  have heq : (subspaceM a : Set L2PosReal) =
      (LinearMap.ker (indicatorCLM (Ioo 0 a) measurableSet_Ioo).toLinearMap : Set L2PosReal) := by
    ext F
    simp only [SetLike.mem_coe, mem_subspaceM_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact (indicatorCLM_eq_zero_iff measurableSet_Ioo
      (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0) F).symm
  rw [heq]
  exact (indicatorCLM (Ioo 0 a) measurableSet_Ioo).isClosed_ker

/-- `subspaceN a ha0` is a closed subspace of `L2PosReal`. -/
theorem isClosed_subspaceN (a : ℝ) (ha0 : 0 < a) :
    IsClosed (subspaceN a ha0 : Set L2PosReal) := by
  have heq : (subspaceN a ha0 : Set L2PosReal) =
      (LinearMap.ker (indicatorCLM (Ici a) measurableSet_Ici).toLinearMap : Set L2PosReal) := by
    ext F
    simp only [SetLike.mem_coe, mem_subspaceN_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact (indicatorCLM_eq_zero_iff measurableSet_Ici (Set.Ici_subset_Ioi.mpr ha0) F).symm
  rw [heq]
  exact (indicatorCLM (Ici a) measurableSet_Ici).isClosed_ker

/-- `L2PosReal` decomposes as the direct sum `subspaceM a ⊕ subspaceN a ha0`. -/
theorem isCompl_subspaceM_subspaceN (a : ℝ) (ha0 : 0 < a) :
    IsCompl (subspaceM a) (subspaceN a ha0) := by
  have hunion : Ioo (0 : ℝ) a ∪ Ici a = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
    exact ⟨fun h ↦ h.elim And.left fun ht ↦ ha0.trans_le ht,
      fun ht ↦ (lt_or_ge t a).imp (fun hlt ↦ ⟨ht, hlt⟩) id⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, Submodule.eq_bot_iff, Submodule.eq_top_iff']
  refine ⟨?_, ?_⟩
  · rintro F ⟨hM, hN⟩
    have h0M : volume.restrict (Ioo 0 a) {t | F t ≠ 0} = 0 := ae_iff.mp hM
    have h0N : volume.restrict (Ici a) {t | F t ≠ 0} = 0 := ae_iff.mp hN
    have hle : volume.restrict (Ioo 0 a ∪ Ici a) {t | F t ≠ 0} ≤ 0 :=
      ((Measure.restrict_union_le _ _ _).trans (add_le_add h0M.le h0N.le)).trans_eq (add_zero 0)
    have hu : ∀ᵐ t ∂(volume.restrict (Ioo 0 a ∪ Ici a)), F t = 0 :=
      ae_iff.mpr (le_antisymm hle zero_le)
    rw [hunion] at hu
    ext1
    filter_upwards [hu, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ)))] with t ht h0
    rw [ht, h0, Pi.zero_apply]
  · intro F
    let FM := indicatorCLM (Ici a) measurableSet_Ici F
    let FN := indicatorCLM (Ioo 0 a) measurableSet_Ioo F
    have hFM : FM ∈ subspaceM a := by
      rw [mem_subspaceM_iff]
      have hae := ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0)
        (indicatorCLM_ae_eq (Ici a) measurableSet_Ici F)
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ⟨_, hta⟩
      rw [ht, Set.indicator_of_notMem (not_le.mpr hta)]
    have hFN : FN ∈ subspaceN a ha0 := by
      rw [mem_subspaceN_iff]
      have hae := ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ioi.mpr ha0)
        (indicatorCLM_ae_eq (Ioo 0 a) measurableSet_Ioo F)
      filter_upwards [hae, ae_restrict_mem measurableSet_Ici] with t ht (hta : a ≤ t)
      rw [ht, Set.indicator_of_notMem (show t ∉ Ioo 0 a from fun hmem ↦ hta.not_gt hmem.2)]
    have hsum : FM + FN = F := by
      ext1
      filter_upwards [Lp.coeFn_add FM FN, indicatorCLM_ae_eq (Ici a) measurableSet_Ici F,
        indicatorCLM_ae_eq (Ioo 0 a) measurableSet_Ioo F,
        ae_restrict_mem measurableSet_Ioi] with t h1 h2 h3 (ht : 0 < t)
      rw [h1, Pi.add_apply, h2, h3]
      rcases lt_or_ge t a with hlt | hle
      · rw [Set.indicator_of_notMem (not_le.mpr hlt),
          Set.indicator_of_mem (⟨ht, hlt⟩ : t ∈ Ioo 0 a), zero_add]
      · rw [Set.indicator_of_mem hle,
          Set.indicator_of_notMem (show t ∉ Ioo 0 a from fun hmem ↦ hle.not_gt hmem.2),
          add_zero]
    rw [← hsum]
    exact Submodule.add_mem_sup hFM hFN

/-- Invariance of `subspaceM a` under `dilatedExpWeighted a ha0 ha1`. -/
theorem dilatedExpWeighted_mem_subspaceM (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ F ∈ subspaceM a, dilatedExpWeighted a ha0 ha1 F ∈ subspaceM a := by
  intro F hF
  rw [mem_subspaceM_iff] at hF ⊢
  have hF' := ae_imp_of_ae_restrict_Ioi measurableSet_Ioo
    (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0) hF
  have hqmp := ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0)
    ((quasiMeasurePreserving_mul_left_Ioi ha0).ae hF')
  have hW := ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0)
    (dilatedExpWeighted_ae_eq a ha0 ha1 F)
  filter_upwards [hW, hqmp, ae_restrict_mem measurableSet_Ioo] with t htW htq ⟨ht0, hta⟩
  rw [htW, htq ⟨mul_pos ha0 ht0, by nlinarith⟩, mul_zero]

private lemma coe_restrict_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {M : Submodule ℂ X} (hM : ∀ x ∈ M, T x ∈ M) (n : ℕ) (x : M) :
    (((T.restrict hM) ^ n) x : X) = (T ^ n) (x : X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ContinuousLinearMap.coe_restrict_apply,
      ih, mul_apply_eq_comp]

/-- Norm decay bound for powers of the restriction of `dilatedExpWeighted a ha0 ha1` to
`subspaceM a`. -/
theorem norm_dilatedExpWeighted_restrict_pow_sq_le (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖((dilatedExpWeighted a ha0 ha1).restrict
        (dilatedExpWeighted_mem_subspaceM a ha0 ha1)) ^ n‖ ^ 2 ≤
      (a ^ n)⁻¹ * Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) := by
  set TM := (dilatedExpWeighted a ha0 ha1).restrict (dilatedExpWeighted_mem_subspaceM a ha0 ha1)
  have hfac_nonneg : 0 ≤ (a ^ n)⁻¹ * Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) := by positivity
  have hnorm_le : ‖TM ^ n‖ ≤ Real.sqrt ((a ^ n)⁻¹ * Real.exp (-2 * a * ((a ^ n)⁻¹ - 1))) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun F ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg ((TM ^ n) F)), ← Real.sqrt_sq (norm_nonneg (F : subspaceM a)),
      ← Real.sqrt_mul hfac_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [← Submodule.norm_coe ((TM ^ n) F), ← Submodule.norm_coe F,
      coe_restrict_pow_apply (dilatedExpWeighted a ha0 ha1)
        (dilatedExpWeighted_mem_subspaceM a ha0 ha1) n F,
      norm_dilatedExpWeighted_pow_sq_eq a ha0 ha1 n (F : L2PosReal),
      ← integral_norm_sq_L2PosReal (F : L2PosReal), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg ha0.le n))
    have han_lt : a ^ n < 1 := pow_lt_one₀ ha0.le ha1 (Nat.one_le_iff_ne_zero.mp hn)
    have hinv_ge : 0 ≤ (a ^ n)⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ (pow_pos ha0 n)).mpr han_lt.le)
    have hint_rhs :
        Integrable (fun s : ℝ ↦ Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) * ‖(F : L2PosReal) s‖ ^ 2)
          (volume.restrict (Ioi (0 : ℝ))) :=
      (integrable_norm_sq_L2PosReal (F : L2PosReal)).const_mul _
    have hint_lhs :
        Integrable (fun s : ℝ ↦ Real.exp (-2 * s * ((a ^ n)⁻¹ - 1)) * ‖(F : L2PosReal) s‖ ^ 2)
          (volume.restrict (Ioi (0 : ℝ))) := by
      refine (integrable_norm_sq_L2PosReal (F : L2PosReal)).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          ((Lp.aestronglyMeasurable (F : L2PosReal)).norm.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    have hFM := ae_imp_of_ae_restrict_Ioi measurableSet_Ioo
      (Set.Ioo_subset_Ioi_self : Ioo (0 : ℝ) a ⊆ Ioi 0) F.2
    have hmono_ae :
        (fun s : ℝ ↦ Real.exp (-2 * s * ((a ^ n)⁻¹ - 1)) * ‖(F : L2PosReal) s‖ ^ 2) ≤ᵐ[
            volume.restrict (Ioi (0 : ℝ))]
          fun s : ℝ ↦ Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) * ‖(F : L2PosReal) s‖ ^ 2 := by
      filter_upwards [hFM, ae_restrict_mem measurableSet_Ioi] with s hsM (hs0 : 0 < s)
      rcases lt_or_ge s a with hsa | has
      · simp [hsM ⟨hs0, hsa⟩]
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        nlinarith
    calc
      ∫ s in Ioi (0 : ℝ), Real.exp (-2 * s * ((a ^ n)⁻¹ - 1)) * ‖(F : L2PosReal) s‖ ^ 2
          ≤ ∫ s in Ioi (0 : ℝ),
              Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) * ‖(F : L2PosReal) s‖ ^ 2 :=
        integral_mono_ae hint_lhs hint_rhs hmono_ae
      _ = Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) * ∫ s in Ioi (0 : ℝ), ‖(F : L2PosReal) s‖ ^ 2 :=
        integral_const_mul _ _
  calc
    ‖TM ^ n‖ ^ 2 ≤ (Real.sqrt ((a ^ n)⁻¹ * Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (a ^ n)⁻¹ * Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) := Real.sq_sqrt hfac_nonneg

private lemma pow_le_exp_mul_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k ≤ (k : ℝ) ^ k * Real.exp x := by
  have hkpos : (0 : ℝ) < k := by positivity
  have h1 : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) := by linarith [Real.add_one_le_exp (x / (k : ℝ))]
  have h2 : (x / (k : ℝ)) ^ k ≤ (Real.exp (x / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (div_nonneg hx hkpos.le) h1 k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hkpos.ne', div_pow, div_le_iff₀ (pow_pos hkpos k)] at h2
  linarith [mul_comm (Real.exp x) ((k : ℝ) ^ k)]

/-- The spectral radius of `dilatedExpWeighted a ha0 ha1` restricted to `subspaceM a` is `0`. -/
theorem spectralRadius_dilatedExpWeighted_restrict_eq_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    spectralRadius ℂ ((dilatedExpWeighted a ha0 ha1).restrict
      (dilatedExpWeighted_mem_subspaceM a ha0 ha1)) = 0 := by
  set TM := (dilatedExpWeighted a ha0 ha1).restrict (dilatedExpWeighted_mem_subspaceM a ha0 ha1)
  have : CompleteSpace (subspaceM a) := (isClosed_subspaceM a).completeSpace_coe
  have hle_all : ∀ r : ℝ, 0 < r → spectralRadius ℂ TM ≤ ENNReal.ofReal r := by
    intro r hr
    have hinv_gt : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (a⁻¹ * (r ^ 2)⁻¹) hinv_gt
    let k' : ℕ := max k 1
    have hk'1 : 1 ≤ k' := le_max_right k 1
    have hpow_ge : a⁻¹ * (r ^ 2)⁻¹ ≤ a⁻¹ ^ k' :=
      hk.le.trans (pow_le_pow_right₀ hinv_gt.le (le_max_left k 1))
    let C : ℝ := Real.sqrt (Real.exp (2 * a) * ((k' : ℝ) ^ k' / (2 * a) ^ k'))
    refine spectralRadius_le_of_norm_pow_le TM (C := C) hr.le fun n hn ↦ ?_
    have hsq_bound := norm_dilatedExpWeighted_restrict_pow_sq_le a ha0 ha1 hn
    have hpow_n : (a⁻¹ * (r ^ 2)⁻¹) ^ n ≤ (a⁻¹ ^ n) ^ k' := by
      calc (a⁻¹ * (r ^ 2)⁻¹) ^ n ≤ (a⁻¹ ^ k') ^ n := pow_le_pow_left₀ (by positivity) hpow_ge n
        _ = (a⁻¹ ^ n) ^ k' := by rw [← pow_mul, mul_comm k' n, pow_mul]
    have hxk : (a⁻¹ ^ n) ^ k' ≤ ((k' : ℝ) ^ k' / (2 * a) ^ k') * Real.exp (2 * a * a⁻¹ ^ n) := by
      have h2ak : (2 * a) ^ k' ≠ 0 := by positivity
      calc (a⁻¹ ^ n) ^ k' = (2 * a) ^ k' / (2 * a) ^ k' * (a⁻¹ ^ n) ^ k' := by
            rw [div_self h2ak, one_mul]
        _ = (2 * a * a⁻¹ ^ n) ^ k' / (2 * a) ^ k' := by rw [mul_pow]; ring
        _ ≤ ((k' : ℝ) ^ k' * Real.exp (2 * a * a⁻¹ ^ n)) / (2 * a) ^ k' := by
            gcongr; exact pow_le_exp_mul_pow (by positivity) hk'1
        _ = ((k' : ℝ) ^ k' / (2 * a) ^ k') * Real.exp (2 * a * a⁻¹ ^ n) := by ring
    have hprod_le :
        (a⁻¹ * (r ^ 2)⁻¹) ^ n * Real.exp (-2 * a * a⁻¹ ^ n) ≤ (k' : ℝ) ^ k' / (2 * a) ^ k' :=
      calc (a⁻¹ * (r ^ 2)⁻¹) ^ n * Real.exp (-2 * a * a⁻¹ ^ n)
          ≤ ((k' : ℝ) ^ k' / (2 * a) ^ k') * Real.exp (2 * a * a⁻¹ ^ n) *
              Real.exp (-2 * a * a⁻¹ ^ n) :=
            mul_le_mul_of_nonneg_right (hpow_n.trans hxk) (Real.exp_pos _).le
        _ = (k' : ℝ) ^ k' / (2 * a) ^ k' := by
            rw [mul_assoc, ← Real.exp_add,
              show 2 * a * a⁻¹ ^ n + -2 * a * a⁻¹ ^ n = 0 by ring, Real.exp_zero, mul_one]
    have hsq_C : (a ^ n)⁻¹ * Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) ≤ C ^ 2 * (r ^ n) ^ 2 := by
      have hC2 : C ^ 2 = Real.exp (2 * a) * ((k' : ℝ) ^ k' / (2 * a) ^ k') :=
        Real.sq_sqrt (by positivity)
      have hrew : (a ^ n)⁻¹ * Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) =
          Real.exp (2 * a) * ((a⁻¹ * (r ^ 2)⁻¹) ^ n * Real.exp (-2 * a * a⁻¹ ^ n)) *
            (r ^ n) ^ 2 := by
        simp only [inv_pow, mul_pow, ← pow_mul]
        rw [mul_comm 2 n]
        have hrn : r ^ (n * 2) ≠ 0 := by positivity
        have hexp_split :
            Real.exp (-2 * a * ((a ^ n)⁻¹ - 1)) =
              Real.exp (2 * a) * Real.exp (-2 * a * (a ^ n)⁻¹) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        field_simp [hrn]
      rw [hrew, hC2]
      gcongr
    have hsqrt := Real.sqrt_le_sqrt (hsq_bound.trans hsq_C)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq (by positivity : 0 ≤ C), Real.sqrt_sq (pow_nonneg hr.le n)] at hsqrt
    exact hsqrt
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  exact hle_all (ε : ℝ) hε

/-- The spectral radius of `dilatedExpWeighted a ha0 ha1` restricted to `subspaceM a` is `< 1`. -/
theorem spectralRadius_dilatedExpWeighted_restrict_lt_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    spectralRadius ℂ ((dilatedExpWeighted a ha0 ha1).restrict
      (dilatedExpWeighted_mem_subspaceM a ha0 ha1)) < 1 := by
  rw [spectralRadius_dilatedExpWeighted_restrict_eq_zero a ha0 ha1]
  exact zero_lt_one

/-- Lower norm bound `a⁻¹ * exp(-2(1 - a)) * ‖F‖^2 ≤ ‖W_a F‖^2` for `F ∈ subspaceN a ha0`. -/
theorem norm_sq_dilatedExpWeighted_ge_of_mem_subspaceN (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    {F : L2PosReal} (hF : F ∈ subspaceN a ha0) :
    a⁻¹ * Real.exp (-2 * (1 - a)) * ‖F‖ ^ 2 ≤ ‖dilatedExpWeighted a ha0 ha1 F‖ ^ 2 := by
  have h1 := norm_dilatedExpWeighted_pow_sq_eq a ha0 ha1 1 F
  simp only [pow_one] at h1
  rw [h1, ← integral_norm_sq_L2PosReal F, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha0.le)
  have hrew : (fun s : ℝ ↦ Real.exp (-2 * s * (a⁻¹ - 1)) * ‖F s‖ ^ 2) =
      fun s : ℝ ↦ Real.exp (-2 * (s / a) * (1 - a)) * ‖F s‖ ^ 2 := by
    ext s; congr 2; field_simp [ha0.ne']
  rw [hrew]
  have hint_lhs : Integrable (fun s : ℝ ↦ Real.exp (-2 * (1 - a)) * ‖F s‖ ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) := (integrable_norm_sq_L2PosReal F).const_mul _
  have hint_rhs : Integrable (fun s : ℝ ↦ Real.exp (-2 * (s / a) * (1 - a)) * ‖F s‖ ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine (integrable_norm_sq_L2PosReal F).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Lp.aestronglyMeasurable F).norm.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hnonpos : -2 * (s / a) * (1 - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_pos hs ha0).le) (sub_pos.mpr ha1).le
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr hnonpos)
  have hFN := ae_imp_of_ae_restrict_Ioi measurableSet_Ici (Set.Ici_subset_Ioi.mpr ha0) hF
  have hmono_ae :
      (fun s : ℝ ↦ Real.exp (-2 * (1 - a)) * ‖F s‖ ^ 2) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun s : ℝ ↦ Real.exp (-2 * (s / a) * (1 - a)) * ‖F s‖ ^ 2 := by
    filter_upwards [hFN, ae_restrict_mem measurableSet_Ioi] with s hsN _
    rcases lt_or_ge s a with hsa | has
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have hs_div : s / a ≤ 1 := (div_le_one ha0).mpr hsa.le
      nlinarith [sub_pos.mpr ha1]
    · simp [hsN has]
  calc
    Real.exp (-2 * (1 - a)) * ∫ s in Ioi (0 : ℝ), ‖F s‖ ^ 2
        = ∫ s in Ioi (0 : ℝ), Real.exp (-2 * (1 - a)) * ‖F s‖ ^ 2 := (integral_const_mul _ _).symm
    _ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-2 * (s / a) * (1 - a)) * ‖F s‖ ^ 2 :=
      integral_mono_ae hint_lhs hint_rhs hmono_ae

/-- `dilatedExpWeighted a ha0 ha1` is injective on `subspaceN a ha0`. -/
theorem injOn_dilatedExpWeighted_subspaceN (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Set.InjOn (dilatedExpWeighted a ha0 ha1) (subspaceN a ha0 : Set L2PosReal) := by
  intro F₁ hF₁ F₂ hF₂ hEq
  have hbound := norm_sq_dilatedExpWeighted_ge_of_mem_subspaceN a ha0 ha1
    ((subspaceN a ha0).sub_mem hF₁ hF₂)
  rw [map_sub, hEq, sub_self, norm_zero, zero_pow two_ne_zero] at hbound
  have hpos : 0 < a⁻¹ * Real.exp (-2 * (1 - a)) := by positivity
  have hnorm0 : ‖F₁ - F₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- The image `(dilatedExpWeighted a ha0 ha1) '' (subspaceN a ha0)` is closed in `L2PosReal`. -/
theorem isClosed_image_dilatedExpWeighted_subspaceN (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    IsClosed ((dilatedExpWeighted a ha0 ha1) '' (subspaceN a ha0 : Set L2PosReal)) := by
  let TN : subspaceN a ha0 →L[ℂ] L2PosReal :=
    (dilatedExpWeighted a ha0 ha1).comp (subspaceN a ha0).subtypeL
  have hrange : Set.range TN =
      (dilatedExpWeighted a ha0 ha1) '' (subspaceN a ha0 : Set L2PosReal) := by
    ext y; simp [TN]
  let K : ℝ≥0 := ⟨Real.sqrt (a * Real.exp (2 * (1 - a))), Real.sqrt_nonneg _⟩
  have hanti : AntilipschitzWith K TN := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro F₁ F₂
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hbound : a⁻¹ * Real.exp (-2 * (1 - a)) * ‖((F₁ - F₂ : subspaceN a ha0) : L2PosReal)‖ ^ 2 ≤
        ‖TN (F₁ - F₂)‖ ^ 2 :=
      norm_sq_dilatedExpWeighted_ge_of_mem_subspaceN a ha0 ha1 (F₁ - F₂).2
    have hmul : ‖((F₁ - F₂ : subspaceN a ha0) : L2PosReal)‖ ^ 2 ≤
        (a * Real.exp (2 * (1 - a))) * ‖TN (F₁ - F₂)‖ ^ 2 := by
      have hexp : Real.exp (2 * (1 - a)) * Real.exp (-2 * (1 - a)) = 1 := by
        rw [← Real.exp_add, show 2 * (1 - a) + -2 * (1 - a) = 0 by ring, Real.exp_zero]
      have hscaled := mul_le_mul_of_nonneg_left hbound
        (by positivity : 0 ≤ a * Real.exp (2 * (1 - a)))
      have hid : a * Real.exp (2 * (1 - a)) * (a⁻¹ * Real.exp (-2 * (1 - a)) *
            ‖((F₁ - F₂ : subspaceN a ha0) : L2PosReal)‖ ^ 2) =
          ‖((F₁ - F₂ : subspaceN a ha0) : L2PosReal)‖ ^ 2 := by
        calc a * Real.exp (2 * (1 - a)) * (a⁻¹ * Real.exp (-2 * (1 - a)) *
              ‖((F₁ - F₂ : subspaceN a ha0) : L2PosReal)‖ ^ 2)
            = (a * a⁻¹) * (Real.exp (2 * (1 - a)) * Real.exp (-2 * (1 - a))) *
                ‖((F₁ - F₂ : subspaceN a ha0) : L2PosReal)‖ ^ 2 := by ring
          _ = ‖((F₁ - F₂ : subspaceN a ha0) : L2PosReal)‖ ^ 2 := by
              rw [mul_inv_cancel₀ ha0.ne', hexp, one_mul, one_mul]
      simpa only [hid] using hscaled
    have hsqrt := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  have : CompleteSpace (subspaceN a ha0) := (isClosed_subspaceN a ha0).completeSpace_coe
  rw [← hrange]
  exact hanti.isClosed_range TN.uniformContinuous

private lemma invOnNFun_eLpNorm_le {a c k B : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hB : ∀ t : ℝ, 0 < t → t / c < a → (t / c) * k ≤ B) (F : subspaceN a ha0) :
    MemLp (fun t : ℝ ↦ (Real.exp ((t / c) * k) : ℂ) * (F : L2PosReal) (t / c)) 2
        (volume.restrict (Ioi (0 : ℝ))) ∧
      eLpNorm (fun t : ℝ ↦ (Real.exp ((t / c) * k) : ℂ) * (F : L2PosReal) (t / c)) 2
          (volume.restrict (Ioi (0 : ℝ))) ≤
        ENNReal.ofReal (Real.exp B * c ^ (1 / 2 : ℝ)) *
          eLpNorm ((F : L2PosReal) : ℝ → ℂ) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
  have hcomp : MemLp (fun t : ℝ ↦ (F : L2PosReal) (c⁻¹ * t)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_comp_mul_left_Ioi hinv_pos (F : L2PosReal)
  have hcomp' : MemLp (fun t : ℝ ↦ (F : L2PosReal) (t / c)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    simpa only [div_eq_inv_mul] using hcomp
  have haes : AEStronglyMeasurable
      (fun t : ℝ ↦ (Real.exp ((t / c) * k) : ℂ) * (F : L2PosReal) (t / c))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hcomp'.aestronglyMeasurable
  have hFN := ae_imp_of_ae_restrict_Ioi measurableSet_Ici (Set.Ici_subset_Ioi.mpr ha0) F.2
  have hqmp := (quasiMeasurePreserving_mul_left_Ioi hinv_pos).ae hFN
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(Real.exp ((t / c) * k) : ℂ) * (F : L2PosReal) (t / c)‖ ≤
        ‖(Real.exp B : ℂ) * (F : L2PosReal) (c⁻¹ * t)‖ := by
    filter_upwards [hqmp, ae_restrict_mem measurableSet_Ioi] with t htq ht0
    have hdiv : c⁻¹ * t = t / c := (div_eq_inv_mul t c).symm
    rw [hdiv] at htq ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases lt_or_ge (t / c) a with hlt | hge
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hB t ht0 hlt)) (norm_nonneg _)
    · simp [htq hge]
  refine ⟨(hcomp'.const_mul (Real.exp B : ℂ)).mono haes ?_, ?_⟩
  · simpa only [div_eq_inv_mul] using hpt
  · have hpow : (c⁻¹) ^ (-(1 / 2 : ℝ)) = c ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv]
    refine (eLpNorm_mono_ae haes hpt).trans ?_
    rw [eLpNorm_real_const_mul (Real.exp_pos _).le,
      eLpNorm_comp_mul_left_Ioi hinv_pos (F : L2PosReal),
      hpow, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma invOnNFun_memLp (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (F : subspaceN a ha0) :
    MemLp (fun t : ℝ ↦ (Real.exp ((t / a) * (1 - a)) : ℂ) * (F : L2PosReal) (t / a)) 2
      (volume.restrict (Ioi (0 : ℝ))) :=
  (invOnNFun_eLpNorm_le ha0 ha0 (fun _ _ hlt ↦
    mul_le_mul_of_nonneg_right hlt.le (sub_pos.mpr ha1).le) F).1

private lemma invOnNFun_mem_subspaceN (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (F : subspaceN a ha0) :
    (invOnNFun_memLp a ha0 ha1 F).toLp
        (fun t : ℝ ↦ (Real.exp ((t / a) * (1 - a)) : ℂ) * (F : L2PosReal) (t / a)) ∈
      subspaceN a ha0 := by
  rw [mem_subspaceN_iff]
  have hFN := ae_imp_of_ae_restrict_Ioi measurableSet_Ici (Set.Ici_subset_Ioi.mpr ha0) F.2
  have hqmp := ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ioi.mpr ha0)
    ((quasiMeasurePreserving_mul_left_Ioi (inv_pos.mpr ha0)).ae hFN)
  have htoLp := ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ioi.mpr ha0)
    (invOnNFun_memLp a ha0 ha1 F).coeFn_toLp
  filter_upwards [htoLp, hqmp, ae_restrict_mem measurableSet_Ici] with t ht1 ht2 (hta : a ≤ t)
  rw [show a⁻¹ * t = t / a from (div_eq_inv_mul t a).symm] at ht2
  rw [ht1, ht2 ((le_div_iff₀ ha0).mpr (by nlinarith)), mul_zero]

/-- Explicit continuous linear right inverse `V_a : N →L[ℂ] N` of `W_a` on `N`, given by
`(V_a F)(t) = exp((t / a)(1 - a)) F(t / a)`. -/
def invOnN (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : subspaceN a ha0 →L[ℂ] subspaceN a ha0 :=
  LinearMap.mkContinuous
    { toFun := fun F ↦
        ⟨(invOnNFun_memLp a ha0 ha1 F).toLp
            (fun t : ℝ ↦ (Real.exp ((t / a) * (1 - a)) : ℂ) * (F : L2PosReal) (t / a)),
          invOnNFun_mem_subspaceN a ha0 ha1 F⟩
      map_add' := fun F₁ F₂ ↦ by
        ext1; ext1
        have hqmp := (quasiMeasurePreserving_mul_left_Ioi (inv_pos.mpr ha0)).ae_eq_comp
          (Lp.coeFn_add (F₁ : L2PosReal) (F₂ : L2PosReal))
        filter_upwards [(invOnNFun_memLp a ha0 ha1 (F₁ + F₂)).coeFn_toLp,
          Lp.coeFn_add ((invOnNFun_memLp a ha0 ha1 F₁).toLp _)
            ((invOnNFun_memLp a ha0 ha1 F₂).toLp _),
          (invOnNFun_memLp a ha0 ha1 F₁).coeFn_toLp,
          (invOnNFun_memLp a ha0 ha1 F₂).coeFn_toLp, hqmp] with t h1 h2 h3 h4 h5
        have h5' : ((F₁ + F₂ : subspaceN a ha0) : L2PosReal) (t / a) =
            (F₁ : L2PosReal) (t / a) + (F₂ : L2PosReal) (t / a) := by
          simpa [div_eq_inv_mul] using h5
        change _ = (((invOnNFun_memLp a ha0 ha1 F₁).toLp _ +
            (invOnNFun_memLp a ha0 ha1 F₂).toLp _ : L2PosReal) : ℝ → ℂ) t
        rw [h1, h2, Pi.add_apply, h3, h4, h5', mul_add]
      map_smul' := fun c F ↦ by
        ext1; ext1; simp only [RingHom.id_apply]
        have hqmp := (quasiMeasurePreserving_mul_left_Ioi (inv_pos.mpr ha0)).ae_eq_comp
          (Lp.coeFn_smul c (F : L2PosReal))
        filter_upwards [(invOnNFun_memLp a ha0 ha1 (c • F)).coeFn_toLp,
          Lp.coeFn_smul c ((invOnNFun_memLp a ha0 ha1 F).toLp _),
          (invOnNFun_memLp a ha0 ha1 F).coeFn_toLp, hqmp] with t h1 h2 h3 h4
        have h4' : ((c • F : subspaceN a ha0) : L2PosReal) (t / a) =
            c * (F : L2PosReal) (t / a) := by simpa [div_eq_inv_mul] using h4
        change _ = ((c • (invOnNFun_memLp a ha0 ha1 F).toLp _ : L2PosReal) : ℝ → ℂ) t
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4']
        ring }
    (Real.exp (a * (1 - a)) * Real.sqrt a)
    (fun F ↦ by
      have hle := (invOnNFun_eLpNorm_le ha0 ha0 (fun _ _ hlt ↦
        mul_le_mul_of_nonneg_right hlt.le (sub_pos.mpr ha1).le) F).2
      rw [← Real.sqrt_eq_rpow] at hle
      change ‖(invOnNFun_memLp a ha0 ha1 F).toLp _‖ ≤
        Real.exp (a * (1 - a)) * Real.sqrt a * ‖(F : L2PosReal)‖
      simpa only [Lp.toLp_coeFn] using
        norm_toLp_le_of_eLpNorm_le (invOnNFun_memLp a ha0 ha1 F) (Lp.memLp (F : L2PosReal))
          (by positivity) hle)

/-- Almost-everywhere formula for `invOnN a ha0 ha1 F` on `(0, ∞)`. -/
theorem invOnN_ae_eq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (F : subspaceN a ha0) :
    ((invOnN a ha0 ha1 F : subspaceN a ha0) : L2PosReal) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ (Real.exp ((t / a) * (1 - a)) : ℂ) * (F : L2PosReal) (t / a) :=
  (invOnNFun_memLp a ha0 ha1 F).coeFn_toLp

/-- `invOnN a ha0 ha1` is a right inverse of `dilatedExpWeighted a ha0 ha1` on `subspaceN a ha0`.
-/
theorem dilatedExpWeighted_invOnN_apply (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (F : subspaceN a ha0) :
    dilatedExpWeighted a ha0 ha1 (invOnN a ha0 ha1 F : L2PosReal) = (F : L2PosReal) := by
  ext1
  have hqmp := (quasiMeasurePreserving_mul_left_Ioi ha0).ae_eq_comp (invOnN_ae_eq a ha0 ha1 F)
  filter_upwards [dilatedExpWeighted_ae_eq a ha0 ha1 (invOnN a ha0 ha1 F : L2PosReal),
    hqmp] with t h1 h2
  have h2' : ((invOnN a ha0 ha1 F : subspaceN a ha0) : L2PosReal) (a * t) =
      (Real.exp (((a * t) / a) * (1 - a)) : ℂ) * (F : L2PosReal) ((a * t) / a) := h2
  rw [h1, h2', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, mul_div_cancel_left₀ t ha0.ne']
  simp

/-- Inclusion `subspaceN a ha0 ⊆ (dilatedExpWeighted a ha0 ha1) '' (subspaceN a ha0)`. -/
theorem subspaceN_subset_image_dilatedExpWeighted (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (subspaceN a ha0 : Set L2PosReal) ⊆
      (dilatedExpWeighted a ha0 ha1) '' (subspaceN a ha0 : Set L2PosReal) :=
  fun F hF ↦ ⟨(invOnN a ha0 ha1 ⟨F, hF⟩ : L2PosReal), (invOnN a ha0 ha1 ⟨F, hF⟩).2,
    dilatedExpWeighted_invOnN_apply a ha0 ha1 ⟨F, hF⟩⟩

/-- Almost-everywhere formula for `(invOnN a ha0 ha1 ^ n) F` on `(0, ∞)`. -/
theorem invOnN_pow_ae_eq (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) (F : subspaceN a ha0) :
    (((invOnN a ha0 ha1 ^ n) F : subspaceN a ha0) : L2PosReal) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ (Real.exp ((t / a ^ n) * (1 - a ^ n)) : ℂ) * (F : L2PosReal) (t / a ^ n) := by
  induction n with
  | zero => filter_upwards with t; simp
  | succ n ih =>
    have hpow : (invOnN a ha0 ha1 ^ (n + 1)) F = invOnN a ha0 ha1 ((invOnN a ha0 ha1 ^ n) F) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow]
    have hcomp := (quasiMeasurePreserving_mul_left_Ioi (inv_pos.mpr ha0)).ae_eq_comp ih
    filter_upwards [invOnN_ae_eq a ha0 ha1 ((invOnN a ha0 ha1 ^ n) F), hcomp] with t h1 h2
    have h2' : (((invOnN a ha0 ha1 ^ n) F : subspaceN a ha0) : L2PosReal) (t / a) =
        (Real.exp (((t / a) / a ^ n) * (1 - a ^ n)) : ℂ) * (F : L2PosReal) ((t / a) / a ^ n) := by
      simpa [div_eq_inv_mul] using h2
    rw [h1, h2', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show (t / a) / a ^ n = t / a ^ (n + 1) by rw [div_div, pow_succ']]
    congr 3
    simp only [pow_succ']
    field_simp [ha0.ne', (pow_pos ha0 n).ne']; ring

/-- Operator norm bound `‖invOnN a ha0 ha1 ^ n‖ ≤ exp a * (√a) ^ n`. -/
theorem norm_invOnN_pow_le (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    ‖invOnN a ha0 ha1 ^ n‖ ≤ Real.exp a * (Real.sqrt a) ^ n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun F ↦ ?_
  have han_pos : 0 < a ^ n := pow_pos ha0 n
  have hB : ∀ t : ℝ, 0 < t → t / a ^ n < a → (t / a ^ n) * (1 - a ^ n) ≤ a := fun t ht0 hlt ↦ by
    have h1 : 0 ≤ 1 - a ^ n := sub_nonneg.mpr (pow_le_one₀ ha0.le ha1.le)
    have h2 : 1 - a ^ n ≤ 1 := sub_le_self 1 (pow_nonneg ha0.le n)
    nlinarith [(div_pos ht0 han_pos).le]
  have hle := (invOnNFun_eLpNorm_le ha0 han_pos hB F).2
  have hpow : (a ^ n) ^ (1 / 2 : ℝ) = (Real.sqrt a) ^ n := by
    rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha0.le, mul_comm (n : ℝ), Real.rpow_mul ha0.le,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hpow, ← eLpNorm_congr_ae (invOnN_pow_ae_eq a ha0 ha1 n F)] at hle
  rw [← Submodule.norm_coe ((invOnN a ha0 ha1 ^ n) F), ← Submodule.norm_coe F]
  simpa only [Lp.toLp_coeFn] using
    norm_toLp_le_of_eLpNorm_le (Lp.memLp _) (Lp.memLp _) (by positivity) hle

/-- Spectral radius bound `r(invOnN a ha0 ha1) ≤ √a`. -/
theorem spectralRadius_invOnN_le (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    spectralRadius ℂ (invOnN a ha0 ha1) ≤ ENNReal.ofReal (Real.sqrt a) := by
  have : CompleteSpace (subspaceN a ha0) := (isClosed_subspaceN a ha0).completeSpace_coe
  exact spectralRadius_le_of_norm_pow_le (invOnN a ha0 ha1) (Real.sqrt_nonneg a)
    fun n _ ↦ norm_invOnN_pow_le a ha0 ha1 n

/-- The spectral radius of `invOnN a ha0 ha1` satisfies `r(V_a) < 1`. -/
theorem spectralRadius_invOnN_lt_one (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    spectralRadius ℂ (invOnN a ha0 ha1) < 1 := by
  refine (spectralRadius_invOnN_le a ha0 ha1).trans_lt ?_
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one, Real.sqrt_lt' zero_lt_one]
  simpa using ha1

/-- For `0 < a < 1`, the operator `dilatedExpWeighted a ha0 ha1` on `L²(ℝ_+, dt)` is generalized
hyperbolic. -/
theorem isGeneralizedHyperbolic_dilatedExpWeighted (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    IsGeneralizedHyperbolic (dilatedExpWeighted a ha0 ha1) :=
  IsGeneralizedHyperbolic.of_rightInverse
    (subspaceM a) (subspaceN a ha0)
    (isClosed_subspaceM a) (isClosed_subspaceN a ha0)
    (isCompl_subspaceM_subspaceN a ha0)
    (dilatedExpWeighted_mem_subspaceM a ha0 ha1)
    (spectralRadius_dilatedExpWeighted_restrict_lt_one a ha0 ha1)
    (injOn_dilatedExpWeighted_subspaceN a ha0 ha1)
    (isClosed_image_dilatedExpWeighted_subspaceN a ha0 ha1)
    (invOnN a ha0 ha1)
    (dilatedExpWeighted_invOnN_apply a ha0 ha1)
    (spectralRadius_invOnN_lt_one a ha0 ha1)

end GeneralizedHyperbolicity

/-! ### Dense range and positive shadowing corollaries -/

section Corollaries

private lemma memLp_truncPreimage (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (R : ℝ) (G : L2PosReal) :
    MemLp ((Ioo 0 (a * R)).indicator
        (fun t : ℝ ↦ (Real.exp ((t / a) * (1 - a)) : ℂ) * G (t / a))) 2
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hcomp : MemLp (fun t : ℝ ↦ G (a⁻¹ * t)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_comp_mul_left_Ioi (inv_pos.mpr ha0) G
  have haes : AEStronglyMeasurable
      ((Ioo 0 (a * R)).indicator
        (fun t : ℝ ↦ (Real.exp ((t / a) * (1 - a)) : ℂ) * G (t / a)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
    refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
    simpa only [div_eq_inv_mul] using hcomp.aestronglyMeasurable
  refine (hcomp.const_mul (Real.exp (R * (1 - a)) : ℂ)).mono haes ?_
  filter_upwards with t
  rw [show a⁻¹ * t = t / a from (div_eq_inv_mul t a).symm]
  by_cases ht : t ∈ Ioo 0 (a * R)
  · rw [Set.indicator_of_mem ht, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have ht_div : t / a < R := (div_lt_iff₀ ha0).mpr (by linarith [ht.2])
    nlinarith [sub_pos.mpr ha1]
  · simp [ht]

/-- `dilatedExpWeighted a ha0 ha1` has dense range on `L2PosReal`. -/
theorem denseRange_dilatedExpWeighted (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    DenseRange (dilatedExpWeighted a ha0 ha1) := by
  rw [Metric.denseRange_iff]
  intro G ε hε
  let G_trunc : ℕ → L2PosReal := fun n ↦
    indicatorCLM (Ioo 0 ((n : ℝ) + 1)) measurableSet_Ioo G
  have hin_range : ∀ n : ℕ, ∃ F : L2PosReal, dilatedExpWeighted a ha0 ha1 F = G_trunc n := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    let f_pre : ℝ → ℂ := (Ioo 0 (a * R)).indicator
      (fun t : ℝ ↦ (Real.exp ((t / a) * (1 - a)) : ℂ) * G (t / a))
    let F : L2PosReal := (memLp_truncPreimage a ha0 ha1 R G).toLp f_pre
    refine ⟨F, ?_⟩
    ext1
    have hqmp := (quasiMeasurePreserving_mul_left_Ioi ha0).ae_eq_comp
      (memLp_truncPreimage a ha0 ha1 R G).coeFn_toLp
    filter_upwards [dilatedExpWeighted_ae_eq a ha0 ha1 F,
      indicatorCLM_ae_eq (Ioo 0 R) measurableSet_Ioo G, hqmp] with t htW htG htf
    have htf' : (F : ℝ → ℂ) (a * t) = f_pre (a * t) := htf
    rw [htW, htG, htf']
    by_cases ht : t ∈ Ioo 0 R
    · have hat : a * t ∈ Ioo 0 (a * R) := ⟨mul_pos ha0 ht.1, by nlinarith [ht.2]⟩
      dsimp only [f_pre]
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hat, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.exp_add, mul_div_cancel_left₀ t ha0.ne']
      simp
    · have hat : a * t ∉ Ioo 0 (a * R) := fun ⟨h1, h2⟩ ↦
        ht ⟨(mul_pos_iff_of_pos_left ha0).mp h1, by nlinarith⟩
      dsimp only [f_pre]
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hat, mul_zero]
  have htend_int : Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖(G - G_trunc n) t‖ ^ 2)
      atTop (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖G t‖ ^ 2)
      (fun n ↦ ((Lp.aestronglyMeasurable (G - G_trunc n)).norm.pow 2))
      (integrable_norm_sq_L2PosReal G) ?_ ?_
    · intro n
      filter_upwards [Lp.coeFn_sub G (G_trunc n),
        indicatorCLM_ae_eq (Ioo 0 ((n : ℝ) + 1)) measurableSet_Ioo G] with t h1 h2
      rw [h1, Pi.sub_apply, h2, Real.norm_of_nonneg (sq_nonneg _)]
      by_cases ht : t ∈ Ioo 0 ((n : ℝ) + 1) <;> simp [ht]
    · have hcount : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          ∀ n : ℕ, (G - G_trunc n) t = G t - (Ioo 0 ((n : ℝ) + 1)).indicator G t := by
        rw [ae_all_iff]
        intro n
        filter_upwards [Lp.coeFn_sub G (G_trunc n),
          indicatorCLM_ae_eq (Ioo 0 ((n : ℝ) + 1)) measurableSet_Ioo G] with t h1 h2
        rw [h1, Pi.sub_apply, h2]
      filter_upwards [hcount, ae_restrict_mem measurableSet_Ioi] with t ht_eq (ht0 : 0 < t)
      obtain ⟨N, hN⟩ := exists_nat_gt t
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have htn : t ∈ Ioo 0 ((n : ℝ) + 1) :=
        ⟨ht0, hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)⟩
      dsimp only
      rw [ht_eq n, Set.indicator_of_mem htn, sub_self, norm_zero, zero_pow two_ne_zero]
  have htend : Tendsto (fun n : ℕ ↦ ‖G - G_trunc n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_norm_sq_L2PosReal, integral_zero] using htend_int
  obtain ⟨N, hN⟩ := (htend.eventually_lt_const (sq_pos_of_pos hε)).exists
  obtain ⟨F, hF⟩ := hin_range N
  refine ⟨F, ?_⟩
  rw [dist_eq_norm, hF]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hN

/-- For `0 < a < 1`, the operator `dilatedExpWeighted a ha0 ha1` has the positive shadowing
property on `L²(ℝ_+, dt)`. -/
theorem hasPositiveShadowing_dilatedExpWeighted (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    HasPositiveShadowing (dilatedExpWeighted a ha0 ha1) :=
  (isGeneralizedHyperbolic_dilatedExpWeighted a ha0 ha1).hasPositiveShadowing

/-- Every composition operator `C_φ` on `TauCeti.HardySpace` induced by a hyperbolic
non-automorphism of type I has the positive shadowing property. -/
theorem LinearFractionalSelfMap.IsHNAI.hasPositiveShadowing {φ : LinearFractionalSelfMap}
    (hφ : φ.IsHNAI) :
    HasPositiveShadowing (lftCompOp φ) := by
  obtain ⟨σ, hσ, a, ha0, ha1, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_hyperbolicTypeIForm hφ
  have hsim1 : AreSimilar (lftCompOp φ) (lftCompOp ((σ.invOfAut hσ).comp (φ.comp σ))) :=
    areSimilar_lftCompOp_conj φ σ hσ
  have hcongr : lftCompOp ((σ.invOfAut hσ).comp (φ.comp σ)) =
      lftCompOp (hyperbolicTypeIForm a ha0 ha1) := lftCompOp_congr hconj
  have hsim2 : AreSimilar (lftCompOp (hyperbolicTypeIForm a ha0 ha1))
      (dilatedExpWeighted a ha0 ha1) :=
    areSimilar_lftCompOp_hyperbolicTypeIForm_dilatedExpWeighted a ha0 ha1
  rw [hcongr] at hsim1
  exact (hsim1.trans hsim2).hasPositiveShadowing_iff.mpr
    (hasPositiveShadowing_dilatedExpWeighted a ha0 ha1)

end Corollaries

end Papers.arxiv_2603_10575
