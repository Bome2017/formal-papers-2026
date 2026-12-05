module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.OrthogonalIntertwiner

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Extended Nonnegative Tonelli Formal Duality for `R_α` and `R_α^*`

This module proves the extended nonnegative (`ℝ≥0∞`) formal duality identity of Proposition 3.7
(`\label{FormalDualProposition}`, Eq. `(3.5)`) of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`), in Lean with standard axioms:

* `Papers.arxiv_2610_39502.lintegral_eWeightedKPlaneTransform_mul_eq`: for Borel measurable
  `F : HypSpace m → ℝ≥0∞` and `Φ : XiK m k → ℝ≥0∞` (`1 ≤ k ≤ m`),
  `∫⁻ ξ, R_α F(ξ) Φ(ξ) dξ = ∫⁻ x, F(x) R_α^* Φ(x) dx`.
* `Papers.arxiv_2610_39502.lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable`:
  `AEMeasurable` extension used in null-set transfer and Bochner formal duality.

## Main declarations

* `Papers.arxiv_2610_39502.lintegral_eWeightedKPlaneTransform_mul_eq`,
  `Papers.arxiv_2610_39502.lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable`.

## Source correspondence

* Section 3 (`\label{TransfosmPreliminariesSection}`, lines 268–303):
  * Proposition 3.7 (`\label{FormalDualProposition}`, Eq. `(3.5)` `\label{DualityEquation}`):
    `lintegral_eWeightedKPlaneTransform_mul_eq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Extended Nonnegative Tonelli Formal Duality (Proposition 3.7) -/

private lemma setLIntegral_Ioi_const_mul_sinh {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ v in Ioi (0 : ℝ), g v =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c * Real.cosh t) * g (c * Real.sinh t) := by
  have hs : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have himg : (fun t : ℝ ↦ c * Real.sinh t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v; simp only [mem_image, mem_Ioi]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact mul_pos hc (Real.sinh_pos_iff.mpr ht), fun hv ↦
      ⟨Real.arsinh (v / c), Real.arsinh_pos_iff.mpr (div_pos hv hc), by
        rw [Real.sinh_arsinh, mul_div_cancel₀ _ hc.ne']⟩⟩
  have hinj : InjOn (fun t : ℝ ↦ c * Real.sinh t) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ Real.sinh_injective (mul_left_cancel₀ hc.ne' h)
  conv_lhs =>
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun t _ ↦ ((Real.hasDerivAt_sinh t).const_mul c).hasDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hs fun t _ ↦ ?_
  change ENNReal.ofReal |c * Real.cosh t| * g (c * Real.sinh t) = _
  rw [abs_of_pos (mul_pos hc (Real.cosh_pos t))]

private def dualityCore {m k : ℕ} (hk : k ≤ m)
    (F : HypSpace m → ℝ≥0∞) (Φ : XiK m k → ℝ≥0∞) (h t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
    (∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
      ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere

private lemma measurable_dualityIntegrand {m k : ℕ} (hk : k ≤ m)
    {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞} (hF : Measurable F) (hΦ : Measurable Φ) :
    Measurable (fun q : ((ℝ × ℝ) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1) ×
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      F (orthActHyp q.2 (stdPlanePoint hk q.1.1.1 q.1.1.2 q.1.2)) *
        Φ (orthActXiK q.2 (stdXiKAt m k hk q.1.1.1))) :=
  (hF.comp ((continuous_orthActHyp m).comp
    (continuous_snd.prodMk ((continuous_stdPlanePoint m k hk).comp continuous_fst))).measurable).mul
    (hΦ.comp ((continuous_orthActXiK m k).comp
      (continuous_snd.prodMk ((continuous_stdXiKAt m k hk).comp
        (continuous_fst.comp (continuous_fst.comp continuous_fst))))).measurable)

private lemma lintegral_lhs_Q_inner {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (hF : Measurable F) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
    {h : ℝ} (hh : 0 < h) :
    eWeightedKPlaneTransform hk1 α F (orthActXiK Q (stdXiKAt m k hk h)) *
        Φ (orthActXiK Q (stdXiKAt m k hk h)) *
        ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k) =
      ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          F (orthActHyp Q (stdPlanePoint hk h t ζ)) *
            Φ (orthActXiK Q (stdXiKAt m k hk h))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) *
          ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k * Real.sinh t ^ (α - 1)) := by
  have hFQ : Measurable (fun x : HypSpace m ↦ F (orthActHyp Q x)) :=
    hF.comp ((continuous_orthActHyp m).comp
      ((continuous_const (y := Q)).prodMk continuous_id)).measurable
  have hm_in : Measurable (fun t : ℝ ↦
      (∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        F (orthActHyp Q (stdPlanePoint hk h t ζ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) *
        ENNReal.ofReal (Real.sinh t ^ (α - 1))) := by
    have hm1 : Measurable (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        F (orthActHyp Q (stdPlanePoint hk h p.1 p.2))) :=
      hFQ.comp ((continuous_stdPlanePoint m k hk).comp
        (((continuous_const (y := h)).prodMk continuous_fst).prodMk continuous_snd)).measurable
    exact hm1.lintegral_prod_right'.mul
      ((Real.continuous_sinh.measurable.pow_const _).ennreal_ofReal)
  have hQ_eq : eWeightedKPlaneTransform hk1 α F (orthActXiK Q (stdXiKAt m k hk h)) =
      eWeightedKPlaneTransform hk1 α (fun x ↦ F (orthActHyp Q x)) (stdXiKAt m k hk h) := by
    rw [eWeightedKPlaneTransform_orthActXiK_comp]
    simp_rw [orthActHyp_def]
  rw [hQ_eq, eWeightedKPlaneTransform_stdXiKAt hk1 hk α h hFQ,
    mul_assoc, ← lintegral_mul_const _ hm_in]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hm_ζ : Measurable (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      F (orthActHyp Q (stdPlanePoint hk h t ζ))) :=
    hFQ.comp ((continuous_stdPlanePoint m k hk).comp
      ((continuous_const (y := (h, t))).prodMk continuous_id)).measurable
  have hnn_h : 0 ≤ Real.sinh h ^ (m - k) * Real.cosh h ^ k :=
    mul_nonneg (pow_nonneg (Real.sinh_pos_iff.mpr hh).le _) (pow_nonneg (Real.cosh_pos h).le _)
  rw [lintegral_mul_const _ hm_ζ, ENNReal.ofReal_mul hnn_h, mul_assoc,
    mul_comm (ENNReal.ofReal (Real.sinh t ^ (α - 1))) _, ← mul_assoc]
  simp only [mul_assoc,
    mul_left_comm (Φ (orthActXiK Q (stdXiKAt m k hk h)))
      (ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k))]

private lemma lintegral_lhs_eq_dualityCore {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (hF : Measurable F) (hΦ : Measurable Φ) :
    ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ * Φ ξ ∂xiKMeasure m k hk =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ h in Ioi (0 : ℝ),
          ∫⁻ t in Ioi (0 : ℝ),
            dualityCore hk F Φ h t *
              ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k * Real.sinh t ^ (α - 1)) := by
  have hm_core4 := measurable_dualityIntegrand hk hF hΦ
  rw [lintegral_xiKMeasure m k hk
    (φ := fun ξ ↦ eWeightedKPlaneTransform hk1 α F ξ * Φ ξ)
    ((measurable_eWeightedKPlaneTransform hk1 α hF).mul hΦ)]
  congr 1
  let G_int : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ℝ → ℝ → ℝ≥0∞ := fun Q h t ↦
    (∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) *
      ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k * Real.sinh t ^ (α - 1))
  have hm_w : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.sinh p.1 ^ (m - k) * Real.cosh p.1 ^ k * Real.sinh p.2 ^ (α - 1))) :=
    ((((Real.continuous_sinh.comp continuous_fst).pow (m - k)).mul
      ((Real.continuous_cosh.comp continuous_fst).pow k)).measurable.mul
      ((Real.continuous_sinh.comp continuous_snd).measurable.pow_const _)).ennreal_ofReal
  have hm_Qht : Measurable (fun q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × (ℝ × ℝ) ↦
      G_int q.1 q.2.1 q.2.2) :=
    (hm_core4.comp (((continuous_snd.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_fst.comp continuous_fst)).measurable).lintegral_prod_right'.mul
      (hm_w.comp measurable_snd)
  have hm_Qh : Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      ∫⁻ t in Ioi (0 : ℝ), G_int p.1 p.2 t) :=
    (hm_Qht.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have hQ_congr : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      (∫⁻ h in Ioi (0 : ℝ),
        eWeightedKPlaneTransform hk1 α F (orthActXiK Q (stdXiKAt m k hk h)) *
          Φ (orthActXiK Q (stdXiKAt m k hk h)) *
          ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k)) =
      ∫⁻ h in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G_int Q h t := fun Q ↦
    setLIntegral_congr_fun measurableSet_Ioi fun h hh ↦ lintegral_lhs_Q_inner hk1 hk α hF Q hh
  rw [lintegral_congr hQ_congr, lintegral_lintegral_swap hm_Qh.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
  have hm_Qt : Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ × ℝ ↦
      G_int p.1 h p.2) :=
    hm_Qht.comp (measurable_fst.prodMk ((measurable_const (a := h)).prodMk measurable_snd))
  rw [lintegral_lintegral_swap hm_Qt.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hm_Qζ : Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      F (orthActHyp p.1 (stdPlanePoint hk h t p.2)) * Φ (orthActXiK p.1 (stdXiKAt m k hk h))) :=
    hm_core4.comp (((measurable_const (a := (h, t))).prodMk measurable_snd).prodMk measurable_fst)
  rw [lintegral_mul_const _ hm_Qζ.lintegral_prod_right',
    lintegral_lintegral_swap hm_Qζ.aemeasurable]
  rfl

private def dualNegIntegrand {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    (F : HypSpace m → ℝ≥0∞) (Φ : XiK m k → ℝ≥0∞)
    (y' : EuclideanSpace ℝ (Fin (m + 1))) : ℝ≥0∞ :=
  ∫⁻ P : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
    ENNReal.ofReal (hypTime (-y'))⁻¹ *
      (F (orthActHyp P (WithMetric.toWithMetric (hypMetric m) (-y'))) *
        Φ (orthActXiK P (lorentzActXiK (LorentzGroup.boostTo (-y')) (stdXiK m k hk)))) *
      ENNReal.ofReal
        (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) (-y'))
          (originFoot (lorentzActXiK (LorentzGroup.boostTo (-y'))
            (stdXiK m k hk)))) ^ (α - (k : ℝ)))
    ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)

private lemma continuous_hypDist_boostTo_originFoot (m k : ℕ) (hk : k ≤ m) :
    Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      hypDist p.1 (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
        (orthActXiK p.2 (stdXiK m k hk))))) := by
  have hc1 : Continuous (Prod.fst :
      HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ → HypSpace m) := continuous_fst
  have hc2 := (continuous_originFoot m k).comp (continuous_throughParam m k hk)
  have harg : Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      hypTime p.1.ofWithMetric *
        hypTime (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
          (orthActXiK p.2 (stdXiK m k hk)))).ofWithMetric -
        ⟪p.1.ofWithMetric,
          (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
            (orthActXiK p.2 (stdXiK m k hk)))).ofWithMetric⟫_ℝ) :=
    ((contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc1)).mul
      (contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc2))).sub
      ((WithMetric.continuous_ofWithMetric.comp hc1).inner
        (WithMetric.continuous_ofWithMetric.comp hc2))
  refine (Real.continuousOn_arcosh.comp_continuous harg fun p ↦ ?_).congr fun p ↦ ?_
  · simpa [lorentzForm_apply] using one_le_neg_lorentzForm_hypLift p.1.ofWithMetric _
  · dsimp only [Function.comp_apply]
    rw [← cosh_hypDist_eq, Real.arcosh_cosh (hypDist_nonneg _ _)]

private lemma continuous_throughParam_neg_snd (m k : ℕ) (hk : k ≤ m) :
    Continuous (fun q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
      orthActXiK q.1 (lorentzActXiK (LorentzGroup.boostTo (-q.2)) (stdXiK m k hk))) := by
  have heq : (fun q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
      orthActXiK q.1 (lorentzActXiK (LorentzGroup.boostTo (-q.2)) (stdXiK m k hk))) =
      fun q ↦ lorentzActXiK
        (LorentzGroup.boostTo ((MeasureTheory.orthToLinearIsometryEquiv q.1) (-q.2)))
        (orthActXiK q.1 (stdXiK m k hk)) := funext fun ⟨_, _⟩ ↦ by
    rw [orthActXiK_def, orthActXiK_def, ← lorentzActXiK_mul, ← lorentzActXiK_mul,
      ← boostTo_conj_ofOrthogonal]
  rw [heq]
  exact (continuous_throughParam m k hk).comp
    ((WithMetric.continuous_toWithMetric.comp
      (((MeasureTheory.continuous_orthToLinearIsometryEquiv (m + 1)).comp
        continuous_fst).clm_apply (continuous_neg.comp continuous_snd))).prodMk continuous_fst)

private lemma continuous_hypDist_boostTo_neg (m k : ℕ) (hk : k ≤ m) :
    Continuous (fun y' : EuclideanSpace ℝ (Fin (m + 1)) ↦
      hypDist (WithMetric.toWithMetric (hypMetric m) (-y'))
        (originFoot (lorentzActXiK (LorentzGroup.boostTo (-y')) (stdXiK m k hk)))) := by
  refine ((continuous_hypDist_boostTo_originFoot m k hk).comp
    ((WithMetric.continuous_toWithMetric.comp continuous_neg).prodMk
      (continuous_const (y := (1 : Matrix.orthogonalGroup (Fin (m + 1)) ℝ))))).congr fun y' ↦ ?_
  have h1 : orthActXiK (1 : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (stdXiK m k hk) =
      stdXiK m k hk := by
    rw [orthActXiK_def, map_one]
    have ho1 : LorentzGroup.ofOrthogonal
        (1 : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) = 1 := by
      apply LorentzGroup.ext; refine LinearEquiv.ext fun ⟨s, u⟩ ↦ ?_
      exact LorentzGroup.ofOrthogonal_apply 1 s u
    rw [ho1]; apply Subtype.ext; rw [coe_lorentzActXiK]; exact Submodule.map_id _
  change hypDist (WithMetric.toWithMetric (hypMetric m) (-y'))
      (originFoot (lorentzActXiK (LorentzGroup.boostTo
        ((WithMetric.toWithMetric (hypMetric m) (-y')).ofWithMetric))
        (orthActXiK (1 : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (stdXiK m k hk)))) = _
  rw [WithMetric.ofWithMetric_toWithMetric, h1]

private lemma measurable_dualNegIntegrand_joint {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞} (hF : Measurable F) (hΦ : Measurable Φ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
        EuclideanSpace ℝ (Fin (m + 1)) ↦
      ENNReal.ofReal (hypTime (-p.2))⁻¹ *
        (F (orthActHyp p.1 (WithMetric.toWithMetric (hypMetric m) (-p.2))) *
          Φ (orthActXiK p.1 (lorentzActXiK (LorentzGroup.boostTo (-p.2)) (stdXiK m k hk)))) *
        ENNReal.ofReal
          (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) (-p.2))
            (originFoot (lorentzActXiK (LorentzGroup.boostTo (-p.2))
              (stdXiK m k hk)))) ^ (α - (k : ℝ)))) :=
  (((ENNReal.measurable_ofReal.comp
    (measurable_inv.comp
      ((contDiff_hypTime.continuous.comp (continuous_neg.comp continuous_snd)).measurable))).mul
    ((hF.comp ((continuous_orthActHyp m).comp (continuous_fst.prodMk
      (WithMetric.continuous_toWithMetric.comp
        (continuous_neg.comp continuous_snd)))).measurable).mul
      (hΦ.comp (continuous_throughParam_neg_snd m k hk).measurable))).mul
    (((Real.continuous_sinh.comp
      ((continuous_hypDist_boostTo_neg m k hk).comp continuous_snd)).measurable.pow_const
      _).ennreal_ofReal))

private lemma measurable_gp_duality {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞} (hF : Measurable F) (hΦ : Measurable Φ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k)) ↦
      dualNegIntegrand hk α F Φ ((splitEquiv m k hk).symm (WithLp.toLp 2 p))) := by
  have hm_swap : Measurable (fun q : EuclideanSpace ℝ (Fin (m + 1)) ×
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      ENNReal.ofReal (hypTime (-q.1))⁻¹ *
        (F (orthActHyp q.2 (WithMetric.toWithMetric (hypMetric m) (-q.1))) *
          Φ (orthActXiK q.2 (lorentzActXiK (LorentzGroup.boostTo (-q.1)) (stdXiK m k hk)))) *
        ENNReal.ofReal
          (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) (-q.1))
            (originFoot (lorentzActXiK (LorentzGroup.boostTo (-q.1))
              (stdXiK m k hk)))) ^ (α - (k : ℝ)))) :=
    (measurable_dualNegIntegrand_joint hk α hF hΦ).comp (measurable_snd.prodMk measurable_fst)
  exact hm_swap.lintegral_prod_right'.comp
    ((splitEquiv m k hk).symm.continuous.measurable.comp
      (MeasurableEquiv.toLp 2
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k)))).measurable)

private lemma lintegral_rhs_P_eq {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (P : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    (∫⁻ y : EuclideanSpace ℝ (Fin (m + 1)),
      ENNReal.ofReal (hypTime y)⁻¹ * F (WithMetric.toWithMetric (hypMetric m) y) *
        Φ (lorentzActXiK (LorentzGroup.boostTo y) (orthActXiK P (stdXiK m k hk))) *
        ENNReal.ofReal
          (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) y)
            (originFoot (lorentzActXiK (LorentzGroup.boostTo y)
              (orthActXiK P (stdXiK m k hk))))) ^ (α - (k : ℝ)))) =
    ∫⁻ y' : EuclideanSpace ℝ (Fin (m + 1)),
      ENNReal.ofReal (hypTime (-y'))⁻¹ *
        (F (orthActHyp P (WithMetric.toWithMetric (hypMetric m) (-y'))) *
          Φ (orthActXiK P (lorentzActXiK (LorentzGroup.boostTo (-y')) (stdXiK m k hk)))) *
        ENNReal.ofReal
          (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) (-y'))
            (originFoot (lorentzActXiK (LorentzGroup.boostTo (-y'))
              (stdXiK m k hk)))) ^ (α - (k : ℝ))) := by
  let U := (LinearIsometryEquiv.neg ℝ).trans (MeasureTheory.orthToLinearIsometryEquiv P)
  rw [← U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun y' ↦ ?_
  rw [show U y' = (MeasureTheory.orthToLinearIsometryEquiv P) (-y') from
    LinearIsometryEquiv.trans_apply _ _ y']
  have hht : hypTime ((MeasureTheory.orthToLinearIsometryEquiv P) (-y')) = hypTime (-y') := by
    rw [hypTime_def, (MeasureTheory.orthToLinearIsometryEquiv P).norm_map, ← hypTime_def]
  have hsm : WithMetric.toWithMetric (hypMetric m)
      ((MeasureTheory.orthToLinearIsometryEquiv P) (-y')) =
      orthActHyp P (WithMetric.toWithMetric (hypMetric m) (-y')) :=
    WithMetric.ofWithMetric_injective (ofWithMetric_orthActHyp P _).symm
  have hconj : lorentzActXiK
      (LorentzGroup.boostTo ((MeasureTheory.orthToLinearIsometryEquiv P) (-y')))
      (orthActXiK P (stdXiK m k hk)) =
      orthActXiK P (lorentzActXiK (LorentzGroup.boostTo (-y')) (stdXiK m k hk)) := by
    rw [orthActXiK_def, orthActXiK_def, ← lorentzActXiK_mul, ← lorentzActXiK_mul,
      ← boostTo_conj_ofOrthogonal]
  have hdist_eq : hypDist (orthActHyp P (WithMetric.toWithMetric (hypMetric m) (-y')))
      (originFoot (orthActXiK P
        (lorentzActXiK (LorentzGroup.boostTo (-y')) (stdXiK m k hk)))) =
      hypDist (WithMetric.toWithMetric (hypMetric m) (-y'))
        (originFoot (lorentzActXiK (LorentzGroup.boostTo (-y')) (stdXiK m k hk))) := by
    rw [originFoot_orthActXiK, orthActHyp_def]
    exact hypDist_smul
      (LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv P)) _ _
  rw [hht, hsm, hconj, hdist_eq]
  simp only [mul_assoc]

private lemma lintegral_rhs_gp_eq {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (hF : Measurable F) (hΦ : Measurable Φ) :
    (∫⁻ x, F x * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
      ∫⁻ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1 - k)),
        dualNegIntegrand hk α F Φ ((splitEquiv m k hk).symm (WithLp.toLp 2 p)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin (m + 1 - k))
  let O_grp := Matrix.orthogonalGroup (Fin (m + 1)) ℝ
  have hm_rhs_x : Measurable (fun x : HypSpace m ↦
      F x * eDualWeightedKPlaneTransform hk α Φ x) :=
    hF.mul (measurable_eDualWeightedKPlaneTransform hk α hΦ)
  have h1 : (∫⁻ x : HypSpace m, F x * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m)) =
      ∫⁻ y : E, F (WithMetric.toWithMetric (hypMetric m) y) *
          eDualWeightedKPlaneTransform hk α Φ (WithMetric.toWithMetric (hypMetric m) y)
        ∂Measure.map (WithMetric.ofWithMetric : HypSpace m → E)
          (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) := by
    have hm_to : Measurable (fun y : E ↦
        F (WithMetric.toWithMetric (hypMetric m) y) *
          eDualWeightedKPlaneTransform hk α Φ (WithMetric.toWithMetric (hypMetric m) y)) :=
      hm_rhs_x.comp WithMetric.continuous_toWithMetric.measurable
    exact (lintegral_map hm_to WithMetric.continuous_ofWithMetric.measurable).symm
  have hm_dens : Measurable (fun v : E ↦ ENNReal.ofReal (hypTime v)⁻¹) :=
    ENNReal.measurable_ofReal.comp (measurable_inv.comp contDiff_hypTime.continuous.measurable)
  have hm_fE : Measurable (fun y : E ↦ F (WithMetric.toWithMetric (hypMetric m) y) *
      eDualWeightedKPlaneTransform hk α Φ (WithMetric.toWithMetric (hypMetric m) y)) :=
    hm_rhs_x.comp WithMetric.continuous_toWithMetric.measurable
  rw [h1, map_ofWithMetric_riemannianVolume_hypSpace m,
    lintegral_withDensity_eq_lintegral_mul₀' hm_dens.aemeasurable hm_fE.aemeasurable]
  have hdist_cont := continuous_hypDist_boostTo_originFoot m k hk
  have hy_expand : ∀ y : E,
      ENNReal.ofReal (hypTime y)⁻¹ *
        (F (WithMetric.toWithMetric (hypMetric m) y) *
          eDualWeightedKPlaneTransform hk α Φ (WithMetric.toWithMetric (hypMetric m) y)) =
      ∫⁻ P : O_grp,
        ENNReal.ofReal (hypTime y)⁻¹ * F (WithMetric.toWithMetric (hypMetric m) y) *
          Φ (lorentzActXiK (LorentzGroup.boostTo y) (orthActXiK P (stdXiK m k hk))) *
          ENNReal.ofReal
            (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) y)
              (originFoot (lorentzActXiK (LorentzGroup.boostTo y)
                (orthActXiK P (stdXiK m k hk))))) ^ (α - (k : ℝ)))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := fun y ↦ by
    have hBy := LorentzGroup.boostTo_smul_hypOrigin y
    rw [← mul_assoc, eDualWeightedKPlaneTransform_eq_lintegral_orth hk α hΦ hBy]
    simp_rw [hBy]
    have hmP : Measurable (fun P : O_grp ↦
        Φ (lorentzActXiK (LorentzGroup.boostTo y) (orthActXiK P (stdXiK m k hk))) *
          ENNReal.ofReal
            (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) y)
              (originFoot (lorentzActXiK (LorentzGroup.boostTo y)
                (orthActXiK P (stdXiK m k hk))))) ^ (α - (k : ℝ)))) :=
      (hΦ.comp ((continuous_throughParam m k hk).comp
        ((continuous_const (y := WithMetric.toWithMetric (hypMetric m) y)).prodMk
          continuous_id)).measurable).mul
        (((Real.continuous_sinh.comp (hdist_cont.comp
          ((continuous_const (y := WithMetric.toWithMetric (hypMetric m) y)).prodMk
            continuous_id))).measurable.pow_const _).ennreal_ofReal)
    rw [← lintegral_const_mul _ hmP]
    exact lintegral_congr fun _ ↦ by ring
  have hm_yP : Measurable (fun p : E × O_grp ↦
      ENNReal.ofReal (hypTime p.1)⁻¹ * F (WithMetric.toWithMetric (hypMetric m) p.1) *
        Φ (lorentzActXiK (LorentzGroup.boostTo p.1) (orthActXiK p.2 (stdXiK m k hk))) *
        ENNReal.ofReal
          (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) p.1)
            (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1)
              (orthActXiK p.2 (stdXiK m k hk))))) ^ (α - (k : ℝ)))) :=
    (((ENNReal.measurable_ofReal.comp
      (measurable_inv.comp (contDiff_hypTime.continuous.comp continuous_fst).measurable)).mul
      (hF.comp (WithMetric.continuous_toWithMetric.comp continuous_fst).measurable)).mul
      (hΦ.comp ((continuous_throughParam m k hk).comp
        ((WithMetric.continuous_toWithMetric.comp continuous_fst).prodMk
          continuous_snd)).measurable)).mul
      (((Real.continuous_sinh.comp (hdist_cont.comp
        ((WithMetric.continuous_toWithMetric.comp continuous_fst).prodMk
          continuous_snd))).measurable.pow_const _).ennreal_ofReal)
  have h_eq_y :
      (∫⁻ y : E,
        (((fun v : E ↦ ENNReal.ofReal (hypTime v)⁻¹) *
          (fun y : E ↦ F (WithMetric.toWithMetric (hypMetric m) y) *
            eDualWeightedKPlaneTransform hk α Φ (WithMetric.toWithMetric (hypMetric m) y))) :
          E → ℝ≥0∞) y) =
      ∫⁻ y : E, ∫⁻ P : O_grp,
        ENNReal.ofReal (hypTime y)⁻¹ * F (WithMetric.toWithMetric (hypMetric m) y) *
          Φ (lorentzActXiK (LorentzGroup.boostTo y) (orthActXiK P (stdXiK m k hk))) *
          ENNReal.ofReal
            (Real.sinh (hypDist (WithMetric.toWithMetric (hypMetric m) y)
              (originFoot (lorentzActXiK (LorentzGroup.boostTo y)
                (orthActXiK P (stdXiK m k hk))))) ^ (α - (k : ℝ)))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) :=
    lintegral_congr hy_expand
  rw [h_eq_y, lintegral_lintegral_swap hm_yP.aemeasurable,
    lintegral_congr fun P ↦ lintegral_rhs_P_eq hk α P,
    lintegral_lintegral_swap (measurable_dualNegIntegrand_joint hk α hF hΦ).aemeasurable]
  change ∫⁻ y' : E, dualNegIntegrand hk α F Φ y' = _
  rw [← (splitEquiv m k hk).symm.measurePreserving.lintegral_comp_emb
    (splitEquiv m k hk).symm.toHomeomorph.measurableEmbedding,
    ← (WithLp.volume_preserving_toLp E₁ E₂).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurableEmbedding]

private lemma lintegral_rhs_inner_eval {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (hF : Measurable F) (hΦ : Measurable Φ)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (m + 1 - k))) 1) :
    (∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ (m - k)) *
        ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
          (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (k - 1)) *
            dualNegIntegrand hk α F Φ
              ((splitEquiv m k hk).symm
                (WithLp.toLp 2 (v • (ζ : EuclideanSpace ℝ (Fin k)),
                  u • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) =
    ∫⁻ h in Ioi (0 : ℝ),
      ∫⁻ t in Ioi (0 : ℝ),
        dualityCore hk F Φ h t *
          ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k * Real.sinh t ^ (α - 1)) := by
  have hm_core4 := measurable_dualityIntegrand hk hF hΦ
  have hcont_act := continuous_orthActHyp m
  rw [setLIntegral_Ioi_const_mul_sinh one_pos]
  refine setLIntegral_congr_fun measurableSet_Ioi fun h (hh : 0 < h) ↦ ?_
  simp only [one_mul]
  rw [← mul_assoc]
  have hζ_sub : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (k - 1)) *
        dualNegIntegrand hk α F Φ
          ((splitEquiv m k hk).symm
            (WithLp.toLp 2 (v • (ζ : EuclideanSpace ℝ (Fin k)),
              Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k))))))) =
      ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
          F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
          ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) *
          ENNReal.ofReal (Real.cosh h ^ (k - 1) * Real.sinh t ^ (α - 1)) := fun ζ ↦ by
    rw [setLIntegral_Ioi_const_mul_sinh (Real.cosh_pos h)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hy_eq : -((splitEquiv m k hk).symm
        (WithLp.toLp 2 ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k)),
          Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))))) =
        dualTargetVec hk h t ζ η := by
      rw [dualTargetVec_def, ← map_neg]
      congr 1; apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [neg_smul]
    have hGP_val : dualNegIntegrand hk α F Φ
          ((splitEquiv m k hk).symm
            (WithLp.toLp 2 ((Real.cosh h * Real.sinh t) • (ζ : EuclideanSpace ℝ (Fin k)),
              Real.sinh h • (η : EuclideanSpace ℝ (Fin (m + 1 - k)))))) =
        ENNReal.ofReal (Real.cosh h * Real.cosh t)⁻¹ *
          (∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
            F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
            ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) *
          ENNReal.ofReal (Real.sinh t ^ (α - (k : ℝ))) := by
      dsimp only [dualNegIntegrand]; rw [lintegral_congr fun P ↦ by rw [hy_eq]]
      obtain ⟨_, hd_t⟩ := distOriginXiK_and_hypDist_boostTo_dualTargetVec hk hh.le ht.le ζ η
      rw [hypTime_dualTargetVec, hd_t]
      set y₀ := dualTargetVec hk h t ζ η
      set ξ₀ := lorentzActXiK (LorentzGroup.boostTo y₀) (stdXiK m k hk)
      have hm_P_in : Measurable (fun P : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
          F (orthActHyp P (WithMetric.toWithMetric (hypMetric m) y₀)) * Φ (orthActXiK P ξ₀)) :=
        (hF.comp (hcont_act.comp (continuous_id.prodMk
          (continuous_const (y := WithMetric.toWithMetric (hypMetric m) y₀)))).measurable).mul
          (hΦ.comp ((continuous_orthActXiK m k).comp
            (continuous_id.prodMk (continuous_const (y := ξ₀)))).measurable)
      rw [lintegral_mul_const _ (hm_P_in.const_mul _),
        lintegral_const_mul _ hm_P_in, lintegral_orth_boostTo_eq_stdXiKAt hk h t ζ η F Φ]
    rw [hGP_val]
    set IQ := ∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
      ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)
    have hch : 0 < Real.cosh h := Real.cosh_pos h
    have hct : 0 < Real.cosh t := Real.cosh_pos t
    have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hsc_eq :
        ENNReal.ofReal (Real.cosh h * Real.cosh t) *
          (ENNReal.ofReal ((Real.cosh h * Real.sinh t) ^ (k - 1)) *
            (ENNReal.ofReal (Real.cosh h * Real.cosh t)⁻¹ * IQ *
              ENNReal.ofReal (Real.sinh t ^ (α - (k : ℝ))))) =
        IQ * ((ENNReal.ofReal (Real.cosh h * Real.cosh t) *
          ENNReal.ofReal (Real.cosh h * Real.cosh t)⁻¹) *
          (ENNReal.ofReal ((Real.cosh h * Real.sinh t) ^ (k - 1)) *
            ENNReal.ofReal (Real.sinh t ^ (α - (k : ℝ))))) := by ring
    rw [hsc_eq, ← ENNReal.ofReal_mul (mul_pos hch hct).le,
      mul_inv_cancel₀ (mul_pos hch hct).ne', ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (pow_nonneg (mul_pos hch hst).le _)]
    congr 1; congr 1
    rw [mul_pow, mul_assoc, ← Real.rpow_natCast (Real.sinh t), ← Real.rpow_add hst,
      Nat.cast_sub hk1, Nat.cast_one]
    congr 1; congr 1; ring
  have hm_ζt : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × ℝ ↦
      (∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        F (orthActHyp Q (stdPlanePoint hk h p.2 p.1)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) *
        ENNReal.ofReal (Real.cosh h ^ (k - 1) * Real.sinh p.2 ^ (α - 1))) :=
    (hm_core4.lintegral_prod_right'.comp
      (((continuous_const (y := h)).measurable.prodMk measurable_snd).prodMk measurable_fst)).mul
      (((measurable_const.mul
        ((Real.continuous_sinh.comp continuous_snd).measurable.pow_const _))).ennreal_ofReal)
  have hm_t_in : Measurable (fun t : ℝ ↦
      ∫⁻ ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
          F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
          ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) *
          ENNReal.ofReal (Real.cosh h ^ (k - 1) * Real.sinh t ^ (α - 1))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) :=
    (hm_ζt.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'
  rw [lintegral_congr hζ_sub, lintegral_lintegral_swap hm_ζt.aemeasurable,
    ← lintegral_const_mul _ hm_t_in]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hm_ζQ : Measurable (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      ∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        F (orthActHyp Q (stdPlanePoint hk h t ζ)) * Φ (orthActXiK Q (stdXiKAt m k hk h))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1)) :=
    hm_core4.lintegral_prod_right'.comp
      ((continuous_const (y := (h, t))).measurable.prodMk measurable_id)
  rw [lintegral_mul_const _ hm_ζQ, ← dualityCore]
  have hch : 0 < Real.cosh h := Real.cosh_pos h
  have hsh : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
  have hmul_c :
      (ENNReal.ofReal (Real.cosh h) * ENNReal.ofReal (Real.sinh h ^ (m - k))) *
        (dualityCore hk F Φ h t *
          ENNReal.ofReal (Real.cosh h ^ (k - 1) * Real.sinh t ^ (α - 1))) =
      dualityCore hk F Φ h t * ((ENNReal.ofReal (Real.cosh h) *
        ENNReal.ofReal (Real.sinh h ^ (m - k))) *
        ENNReal.ofReal (Real.cosh h ^ (k - 1) * Real.sinh t ^ (α - 1))) := by ring
  rw [hmul_c]
  congr 1
  rw [← ENNReal.ofReal_mul hch.le,
    ← ENNReal.ofReal_mul (mul_nonneg hch.le (pow_nonneg hsh.le _))]
  congr 1
  have hpow_k : Real.cosh h * Real.cosh h ^ (k - 1) = Real.cosh h ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk1]
  linear_combination (Real.sinh h ^ (m - k) * Real.sinh t ^ (α - 1)) * hpow_k

private lemma lintegral_rhs_eq_dualityCore {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (hF : Measurable F) (hΦ : Measurable Φ) :
    ∫⁻ x, F x * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
      ENNReal.ofReal (sphereArea (m - k + 1)) *
        ∫⁻ h in Ioi (0 : ℝ),
          ∫⁻ t in Ioi (0 : ℝ),
            dualityCore hk F Φ h t *
              ENNReal.ofReal (Real.sinh h ^ (m - k) * Real.cosh h ^ k * Real.sinh t ^ (α - 1)) := by
  let E₁ := EuclideanSpace ℝ (Fin k)
  let E₂ := EuclideanSpace ℝ (Fin (m + 1 - k))
  let S₁ := sphere (0 : E₁) 1
  let σ₁ := (volume : Measure E₁).toSphere
  have : Nontrivial E₁ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  have : Nontrivial E₂ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [finrank_euclideanSpace_fin]; omega)
  let GP : E₁ × E₂ → ℝ≥0∞ := fun p ↦
    dualNegIntegrand hk α F Φ ((splitEquiv m k hk).symm (WithLp.toLp 2 p))
  have hm_GP : Measurable GP := measurable_gp_duality hk α hF hΦ
  rw [lintegral_rhs_gp_eq hk α hF hΦ, Measure.volume_eq_prod,
    lintegral_prod_symm GP hm_GP.aemeasurable]
  have hd2 : Module.finrank ℝ E₂ - 1 = m - k := by rw [finrank_euclideanSpace_fin]; omega
  have hd1 : Module.finrank ℝ E₁ - 1 = k - 1 := by simp [E₁]
  have hpol2 : ∀ w₂ : E₂, ∫⁻ w₁ : E₁, GP (w₁, w₂) =
      ∫⁻ ζ : S₁,
        (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (k - 1)) * GP (v • (ζ : E₁), w₂)) ∂σ₁ :=
    fun w₂ ↦ by
      have hm1 : Measurable (fun w₁ : E₁ ↦ GP (w₁, w₂)) :=
        hm_GP.comp (measurable_id.prodMk measurable_const)
      simpa only [hd1] using TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm1
  simp_rw [hpol2]
  have hm_w2 : Measurable (fun w₂ : E₂ ↦
      ∫⁻ ζ : S₁,
        (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (k - 1)) * GP (v • (ζ : E₁), w₂)) ∂σ₁) := by
    have hm_ind : Measurable (fun q : (E₂ × S₁) × ℝ ↦
        (Ioi (0 : ℝ)).indicator (fun v ↦
          ENNReal.ofReal (v ^ (k - 1)) * GP (v • (q.1.2 : E₁), q.1.1)) q.2) :=
      (((measurable_snd.pow_const _).ennreal_ofReal).mul
        (hm_GP.comp ((measurable_snd.smul
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_fst.comp measurable_fst)))).indicator
        (measurableSet_Ioi.preimage measurable_snd)
    have hm_v : Measurable (fun p : E₂ × S₁ ↦
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (k - 1)) * GP (v • (p.2 : E₁), p.1)) := by
      simpa only [lintegral_indicator measurableSet_Ioi] using hm_ind.lintegral_prod_right'
    exact hm_v.lintegral_prod_right'
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm_w2, hd2]
  have hcongr := lintegral_congr (μ := (volume : Measure E₂).toSphere) fun η ↦
    lintegral_rhs_inner_eval hk1 hk α hF hΦ η
  rw [hcongr, lintegral_const, ← ofReal_sphereArea, mul_comm,
    show m + 1 - k = m - k + 1 by omega]

/-- Extended nonnegative Tonelli formal duality for `R_α` and `R_α^*`: for any `1 ≤ k ≤ m`,
`α : ℝ`, and Borel measurable `F : HypSpace m → ℝ≥0∞` and `Φ : XiK m k → ℝ≥0∞`,
`∫⁻ ξ, R_α F(ξ) Φ(ξ) dξ = ∫⁻ x, F(x) R_α^* Φ(x) dx`. -/
theorem lintegral_eWeightedKPlaneTransform_mul_eq {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    (α : ℝ) {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (hF : Measurable F) (hΦ : Measurable Φ) :
    ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ * Φ ξ ∂xiKMeasure m k hk =
      ∫⁻ x, F x * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) :=
  (lintegral_lhs_eq_dualityCore hk1 hk α hF hΦ).trans
    (lintegral_rhs_eq_dualityCore hk1 hk α hF hΦ).symm

/-- `AEMeasurable` extension of `lintegral_eWeightedKPlaneTransform_mul_eq`. -/
theorem lintegral_eWeightedKPlaneTransform_mul_eq_of_aemeasurable {m k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ) {F : HypSpace m → ℝ≥0∞} {Φ : XiK m k → ℝ≥0∞}
    (hF : AEMeasurable F (riemannianVolume (𝓡 (m + 1)) (HypSpace m)))
    (hΦ : AEMeasurable Φ (xiKMeasure m k hk)) :
    ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ * Φ ξ ∂xiKMeasure m k hk =
      ∫⁻ x, F x * eDualWeightedKPlaneTransform hk α Φ x
        ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
  let F' := hF.mk F
  let Φ' := hΦ.mk Φ
  have hF'm : Measurable F' := hF.measurable_mk
  have hΦ'm : Measurable Φ' := hΦ.measurable_mk
  have hFeq : F =ᵐ[riemannianVolume (𝓡 (m + 1)) (HypSpace m)] F' := hF.ae_eq_mk
  have hΦeq : Φ =ᵐ[xiKMeasure m k hk] Φ' := hΦ.ae_eq_mk
  have h_core := lintegral_eWeightedKPlaneTransform_mul_eq hk1 hk α hF'm hΦ'm
  have h_ae_sub :
      ∀ᵐ ξ ∂xiKMeasure m k hk,
        ∀ᵐ x ∂xiKSubmanifoldMeasure hk1 ξ, F x = F' x := by
    let N : Set (HypSpace m) := {x | F x ≠ F' x}
    obtain ⟨N', hNN', hN'm, hN'vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hFeq)
    let indN' : HypSpace m → ℝ≥0∞ := N'.indicator fun _ ↦ 1
    have hindN' : Measurable indN' := measurable_const.indicator hN'm
    have h0 := lintegral_eWeightedKPlaneTransform_mul_eq hk1 hk α hindN'
      (measurable_const (a := (1 : ℝ≥0∞)))
    have hrhs0 :
        ∫⁻ x, indN' x * eDualWeightedKPlaneTransform hk α (fun _ ↦ 1) x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = 0 := by
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact (hindN'.mul
          (measurable_eDualWeightedKPlaneTransform hk α measurable_const)).aemeasurable
      · filter_upwards [compl_mem_ae_iff.mpr hN'vol] with x hx
        simp only [indN', indicator_of_notMem (show x ∉ N' from hx), zero_mul]
        rfl
    have hlhs0 :
        ∫⁻ ξ, eWeightedKPlaneTransform hk1 α indN' ξ ∂xiKMeasure m k hk = 0 := by
      simpa only [mul_one, hrhs0] using h0
    rw [lintegral_eq_zero_iff (measurable_eWeightedKPlaneTransform hk1 α hindN')] at hlhs0
    filter_upwards [hlhs0] with ξ (hξ : eWeightedKPlaneTransform hk1 α indN' ξ = 0)
    have hw_meas : Measurable (fun x : HypSpace m ↦
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) :=
      ((Real.continuous_sinh.comp
        ((continuous_hypDist_right (originFoot ξ)).congr
          fun x ↦ hypDist_comm _ x)).measurable.pow_const _).ennreal_ofReal
    have hsub0 : ∫⁻ x, indN' x *
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
        ∂xiKSubmanifoldMeasure hk1 ξ = 0 := by
      simpa only [eWeightedKPlaneTransform_def] using hξ
    have hsub_ae := (lintegral_eq_zero_iff (hindN'.mul hw_meas)).mp hsub0
    have hpos : ∀ᵐ x ∂xiKSubmanifoldMeasure hk1 ξ, x ≠ originFoot ξ := by
      rw [ae_iff, show {x | ¬ x ≠ originFoot ξ} = {originFoot ξ} by ext x; simp]
      exact xiKSubmanifoldMeasure_singleton hk1 ξ (originFoot ξ)
    filter_upwards [hsub_ae, hpos] with x hx hne
    by_contra hFx
    have hxN' : x ∈ N' := hNN' hFx
    have hd_pos : 0 < hypDist x (originFoot ξ) :=
      lt_of_le_of_ne (hypDist_nonneg _ _) (Ne.symm (mt hypDist_eq_zero.mp hne))
    have hw_pos : 0 < ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hd_pos) _)
    have hmul_eq : indN' x *
        ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) = 0 := by
      simpa using hx
    simp only [indN', indicator_of_mem hxN', one_mul] at hmul_eq
    exact hw_pos.ne' hmul_eq
  have hlhs :
      ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F ξ * Φ ξ ∂xiKMeasure m k hk =
        ∫⁻ ξ, eWeightedKPlaneTransform hk1 α F' ξ * Φ' ξ ∂xiKMeasure m k hk := by
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae_sub, hΦeq] with ξ hξF hξΦ
    rw [hξΦ]
    congr 1
    rw [eWeightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
    exact lintegral_congr_ae (hξF.mono fun x hx ↦ congrArg (· * _) hx)
  have hrhs :
      ∫⁻ x, F x * eDualWeightedKPlaneTransform hk α Φ x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) =
        ∫⁻ x, F' x * eDualWeightedKPlaneTransform hk α Φ' x
          ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) := by
    have h_ae_orth :
        ∀ᵐ x ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m),
          ∀ᵐ ξ ∂xiKThroughMeasure m k hk x, Φ ξ = Φ' ξ := by
      let M : Set (XiK m k) := {ξ | Φ ξ ≠ Φ' ξ}
      obtain ⟨M', hMM', hM'm, hM'vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hΦeq)
      let indM' : XiK m k → ℝ≥0∞ := M'.indicator fun _ ↦ 1
      have hindM' : Measurable indM' := measurable_const.indicator hM'm
      have h0 := lintegral_eWeightedKPlaneTransform_mul_eq hk1 hk (k : ℝ)
        (measurable_const (a := (1 : ℝ≥0∞))) hindM'
      have hlhs0 :
          ∫⁻ ξ, eWeightedKPlaneTransform hk1 (k : ℝ) (fun _ ↦ 1) ξ * indM' ξ
            ∂xiKMeasure m k hk = 0 := by
        refine (lintegral_eq_zero_iff' ?_).mpr ?_
        · exact ((measurable_eWeightedKPlaneTransform hk1 (k : ℝ) measurable_const).mul
            hindM').aemeasurable
        · filter_upwards [compl_mem_ae_iff.mpr hM'vol] with ξ hξ
          simp only [indM', indicator_of_notMem (show ξ ∉ M' from hξ), mul_zero]
          rfl
      have hrhs0 :
          ∫⁻ x, eDualWeightedKPlaneTransform hk (k : ℝ) indM' x
            ∂riemannianVolume (𝓡 (m + 1)) (HypSpace m) = 0 := by
        simpa only [one_mul, hlhs0] using h0.symm
      rw [lintegral_eq_zero_iff (measurable_eDualWeightedKPlaneTransform hk (k : ℝ) hindM')]
        at hrhs0
      filter_upwards [hrhs0] with x (hx : eDualWeightedKPlaneTransform hk (k : ℝ) indM' x = 0)
      rw [eDualWeightedKPlaneTransform_def] at hx
      have heq_sub :
          (fun ξ : XiK m k ↦
            indM' ξ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ ((k : ℝ) - (k : ℝ)))) =
          indM' := by
        ext ξ; simp [sub_self]
      rw [heq_sub] at hx
      have hsub_ae := (lintegral_eq_zero_iff hindM').mp hx
      filter_upwards [hsub_ae] with ξ hξ
      by_contra hne
      have hξM' : ξ ∈ M' := hMM' hne
      simp [indM', hξM'] at hξ
    refine lintegral_congr_ae ?_
    filter_upwards [hFeq, h_ae_orth] with x hxF hxξ
    rw [hxF]
    congr 1
    rw [eDualWeightedKPlaneTransform_def, eDualWeightedKPlaneTransform_def]
    exact lintegral_congr_ae (hxξ.mono fun ξ hξ ↦ congrArg (· * _) hξ)
  exact hlhs.trans (h_core.trans hrhs.symm)

end Papers.arxiv_2610_39502
