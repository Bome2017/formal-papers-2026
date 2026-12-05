module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34613.AnisotropicGeodesic
public import Papers.arxiv_2609_34613.LocationScaleFlow

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Anisotropic Fisher–Rao Energy Optimality, Continuity Equation, and Conditional Flow

Completes Appendix C (`anisotropic_geodesic.tex`) of Zeyuan Yu, Zhi Chang, and Shiwei Lan,
*Probabilistic Geodesic Flow Matching on Location-Scale Families* (`arXiv:2609.34613v1`), under
standard Lean axioms.

## Main declarations

* `anisoFisherEnergy_geodesic`, `anisoFisherRaoDistSq_le_anisoFisherEnergy`,
  `anisoGeodesic_minimizes_anisoFisherEnergy`: exact geodesic energy (`eq:aniso-FR-total`),
  variational lower bound, and global minimality over `C¹` positive-scale curves.
* `anisoVectorField`, `anisoAffineFlow`, `anisoAffineFlow_eq_coord`,
  `hasDerivAt_anisoExpPowerPDF_continuity`, `anisoExpPowerMeasure_map_flow_eq`,
  `anisoAffineFlow_unique_ode`: velocity field (`eq:aniso-vfield`), affine flow, continuity
  equation (`euclideanDivergence`), pushforward law preservation, and ODE uniqueness.
* `anisoGeodesic_vectorField_of_ne`, `anisoGeodesic_vectorField_of_eq`, `anisoCondVectorField`,
  `anisoCondFlow`, `anisoCondVectorField_eq_vectorField`,
  `anisoCondFlow_eq_affineFlow_and_hasDerivAt`: geodesic velocities (`eq:aniso-mudot`,
  `eq:aniso-vi`) and repaired conditional field/flow (`eq:aniso-uvi`–`eq:aniso-flow`).

## Source correspondence & errata

* `anisotropic_geodesic.tex` (`arXiv:2609.34613v1`): `\label{eq:aniso-FR-total}` through
  `\label{eq:aniso-flow}`. In `\label{eq:aniso-uvi}`–`\label{eq:aniso-flow}`, the source inserts
  an extra `sgn(x_{1,i})` multiplying `(R_i + μ_{c,i} cos θ_i(t))` and
  `(μ_{c,i} + R_i cos θ_i(t))` (flipping `μ_i(t)` for `x_{1,i} < 0`) and omits `x_{1,i} = 0`;
  `anisoCondVectorField` and `anisoCondFlow` implement the repaired formulas
  (`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace Topology

local instance instContinuousSMulEuclideanAniso {ι : Type*} [Finite ι] :
    ContinuousSMul ℝ (EuclideanSpace ℝ ι) := by cases nonempty_fintype ι; infer_instance

private lemma hasDerivAt_euclideanSpace {ι : Type*} [Finite ι]
    {f : ℝ → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (v i) t := by
  cases nonempty_fintype ι
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  exact ⟨fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hf,
    fun hf ↦ (e.symm.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_pi.mpr fun i ↦
      (hf i).hasFDerivAt).hasDerivAt).congr_deriv (by ext i; simp [e])⟩

private lemma hasDerivWithinAt_euclideanSpace {ι : Type*} [Finite ι]
    {f : ℝ → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f v S t ↔ ∀ i, HasDerivWithinAt (fun s ↦ f s i) (v i) S t := by
  cases nonempty_fintype ι
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  exact ⟨fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hf,
    fun hf ↦ (e.symm.hasFDerivAt.comp_hasDerivWithinAt t (hasFDerivWithinAt_pi.mpr fun i ↦
      (hf i).hasFDerivWithinAt).hasDerivWithinAt).congr_deriv (by ext i; simp [e])⟩

private lemma hasDerivAt_anisoGeodesic {ι : Type*} [Finite ι] (q : ℝ)
    {σ₀ σ₁ : EuclideanSpace ℝ ι} (hσ : ∀ j, 0 < σ₀ j ∧ 0 < σ₁ j)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁)
        (WithLp.toLp 2 fun i ↦ deriv (anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) t) t ∧
      HasDerivAt (anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁)
        (WithLp.toLp 2 fun i ↦ deriv (anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) t) t := by
  have hp : ∀ i, HasDerivAt (fun s ↦ anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁ s i)
        (deriv (anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) t) t ∧
      HasDerivAt (fun s ↦ anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ s i)
        (deriv (anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) t) t := fun i ↦ by
    by_cases hΔ : μ₁ i - μ₀ i = 0
    · obtain ⟨h1, h2⟩ := hasDerivAt_anisoCoord_of_eq (q := q) (hσ i).1 (hσ i).2 hΔ t
      exact ⟨by simpa only [anisoGeodesicLoc_apply] using h1.congr_deriv h1.deriv.symm,
        by simpa only [anisoGeodesicScale_apply] using h2.congr_deriv h2.deriv.symm⟩
    · obtain ⟨h1, h2⟩ := hasDerivAt_anisoCoord_of_ne (q := q) (σ₀ := σ₀ i) (σ₁ := σ₁ i) hΔ t
      exact ⟨by simpa only [anisoGeodesicLoc_apply] using h1.congr_deriv h1.deriv.symm,
        by simpa only [anisoGeodesicScale_apply] using h2.congr_deriv h2.deriv.symm⟩
  exact ⟨hasDerivAt_euclideanSpace.mpr fun i ↦ (hp i).1,
    hasDerivAt_euclideanSpace.mpr fun i ↦ (hp i).2⟩

/-! ### Global Variational Energy Optimality (`eq:aniso-FR-total`) -/

/-- Exact geodesic energy identity (`eq:aniso-FR-total`): `anisoFisherEnergy` along
`(anisoGeodesicLoc, anisoGeodesicScale)` equals `anisoFisherRaoDistSq`. -/
theorem anisoFisherEnergy_geodesic {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 / 2 < q)
    {σ₀ σ₁ : EuclideanSpace ℝ ι} (hσ : ∀ i, 0 < σ₀ i ∧ 0 < σ₁ i)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) :
    anisoFisherEnergy q (anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁) (anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁) =
      anisoFisherRaoDistSq q μ₀ σ₀ μ₁ σ₁ := by
  have hμc := anisoFisherLocConst_pos hq; have hσc := anisoFisherScaleConst_pos hq
  have hlam := anisoScaleFactor_pos hq; have hlam2 := anisoScaleFactor_sq hq
  have hconst : ∀ t, anisoFisherNormSq q (anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁ t)
      (deriv (anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁) t)
      (deriv (anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁) t) = anisoFisherRaoDistSq q μ₀ σ₀ μ₁ σ₁ := by
    intro t; obtain ⟨hdμ, hdσ⟩ := hasDerivAt_anisoGeodesic q hσ μ₀ μ₁ t
    rw [hdμ.deriv, hdσ.deriv, anisoFisherNormSq_apply, anisoFisherRaoDistSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hσ i with ⟨h0, h1⟩
    have hσt : 0 < anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t := by
      simpa only [anisoGeodesicScale_apply] using
        (anisoGeodesic_endpoints_and_pos hq hσ μ₀ μ₁).2.2.2.2 t i
    simp only [anisoGeodesicScale_apply]
    by_cases hΔ : μ₁ i - μ₀ i = 0
    · obtain ⟨hd1, hd2⟩ := hasDerivAt_anisoCoord_of_eq (q := q) h0 h1 hΔ t
      rw [hd1.deriv, hd2.deriv]
      conv_rhs => rw [sub_eq_zero.mp hΔ, ← abs_log_div_eq_logLength hq h0 h1, sq_abs]
      field_simp [hσt.ne']; ring
    · obtain ⟨hd1, hd2⟩ := hasDerivAt_anisoCoord_of_ne (q := q) (σ₀ := σ₀ i) (σ₁ := σ₁ i) hΔ t
      rw [hd1.deriv, hd2.deriv, ← abs_anisoCoordSignedSpeed_eq_logLength hq h0 h1 hΔ, sq_abs,
        anisoCoordScale_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hΔ,
        show anisoFisherLocConst q = anisoFisherScaleConst q / anisoScaleFactor q ^ 2 by
          rw [hlam2]; field_simp [hμc.ne', hσc.ne']]
      have hsin := (sin_anisoCoordAngle_pos (μ₀ := μ₀ i) (μ₁ := μ₁ i) (σ₁ := σ₁ i) hq h0 t).ne'
      have hR := (anisoCoordRadius_pos hq h0 (μ₀ i) (μ₁ i) (σ₁ i)).ne'
      field_simp [hσc.ne', hlam.ne', hsin, hR]
      nlinarith [Real.sin_sq_add_cos_sq (anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t)]
  rw [anisoFisherEnergy_apply, setIntegral_congr_fun measurableSet_Icc fun t _ ↦ hconst t,
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_mul]

private lemma coordLogLength_sq_le_energy_1d {q : ℝ} (hq : 1 / 2 < q)
    {x y : ℝ → ℝ} (hx : ContDiffOn ℝ 1 x (Icc 0 1)) (hy : ContDiffOn ℝ 1 y (Icc 0 1))
    (hy_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < y t) :
    let hfun := fun t ↦
      (anisoFisherLocConst q * (deriv x t) ^ 2 + anisoFisherScaleConst q * (deriv y t) ^ 2) /
        (y t) ^ 2
    IntegrableOn hfun (Icc 0 1) volume ∧
      anisoFisherScaleConst q * (anisoCoordLogLength q (x 0) (y 0) (x 1) (y 1)) ^ 2 ≤
        ∫ t in Icc (0 : ℝ) 1, hfun t := by
  intro hfun
  have hμc := anisoFisherLocConst_pos hq; have hσc := anisoFisherScaleConst_pos hq
  have hlam := anisoScaleFactor_pos hq; have hlam2 := anisoScaleFactor_sq hq
  have hy0 : 0 < y 0 := hy_pos 0 ⟨le_rfl, zero_le_one⟩
  let u : ℝ → ℝ := fun t ↦ (x t - x 0) / (anisoScaleFactor q * y 0)
  let w : ℝ → ℝ := fun t ↦ y t / y 0
  let u' : ℝ → ℝ := fun t ↦ derivWithin x (Icc 0 1) t / (anisoScaleFactor q * y 0)
  let w' : ℝ → ℝ := fun t ↦ derivWithin y (Icc 0 1) t / y 0
  let qSpeed : ℝ → ℝ := fun t ↦ (u' t ^ 2 + w' t ^ 2) / w t ^ 2
  have hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t := fun t ht ↦ div_pos (hy_pos t ht) hy0
  have hu_c : ContinuousOn u (Icc 0 1) := (hx.continuousOn.sub continuousOn_const).div_const _
  have hw_c : ContinuousOn w (Icc 0 1) := hy.continuousOn.div_const _
  have hu'_c : ContinuousOn u' (Icc 0 1) :=
    (hx.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).div_const _
  have hw'_c : ContinuousOn w' (Icc 0 1) :=
    (hy.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).div_const _
  have hq_int : IntegrableOn qSpeed (Icc 0 1) volume := (((hu'_c.pow 2).add (hw'_c.pow 2)).div
    (hw_c.pow 2) fun t ht ↦ pow_ne_zero 2 (hw_pos t ht).ne').integrableOn_Icc
  have hc_rat : anisoFisherLocConst q = anisoFisherScaleConst q / anisoScaleFactor q ^ 2 := by
    rw [hlam2]; field_simp [hμc.ne', hσc.ne']
  have hae_eq :
      (fun t ↦ anisoFisherScaleConst q * qSpeed t) =ᵐ[volume.restrict (Icc 0 1)] hfun := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hnhds := Icc_mem_nhds ht.1 ht.2; dsimp only [qSpeed, u', w', w, hfun]
    rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, hc_rat]
    field_simp [hσc.ne', hlam.ne', hy0.ne', (hy_pos t ⟨ht.1.le, ht.2.le⟩).ne']
  refine ⟨(hq_int.const_mul _).congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq, integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ hσc.le
  let F : ℝ → ℝ := fun t ↦ (u t ^ 2 + w t ^ 2 + 1) / (2 * w t)
  have hF_ge1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ F t := fun t ht ↦ by
    rw [one_le_div (by linarith [hw_pos t ht])]; nlinarith [sq_nonneg (w t - 1), sq_nonneg (u t)]
  have heps : ∀ {ε : ℝ}, 0 < ε →
      (Real.arcosh (F 1 + ε) - Real.arcosh (1 + ε)) ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, qSpeed t := by
    intro ε hε; let g : ℝ → ℝ := fun t ↦ Real.arcosh (F t + ε)
    let F' : ℝ → ℝ :=
      fun t ↦ (2 * w t * u t * u' t + (w t ^ 2 - u t ^ 2 - 1) * w' t) / (2 * w t ^ 2)
    let g' : ℝ → ℝ := fun t ↦ F' t / √((F t + ε) ^ 2 - 1)
    have hF_c : ContinuousOn (fun t ↦ F t + ε) (Icc 0 1) :=
      ((((hu_c.pow 2).add (hw_c.pow 2)).add continuousOn_const).div (continuousOn_const.mul hw_c)
        fun t ht ↦ mul_ne_zero two_ne_zero (hw_pos t ht).ne').add continuousOn_const
    have hg'_c : ContinuousOn g' (Icc 0 1) := (((((continuousOn_const.mul hw_c).mul hu_c).mul
      hu'_c).add ((((hw_c.pow 2).sub (hu_c.pow 2)).sub continuousOn_const).mul hw'_c)).div
      (continuousOn_const.mul (hw_c.pow 2)) fun t ht ↦ mul_ne_zero two_ne_zero
        (pow_ne_zero 2 (hw_pos t ht).ne')).div (((hF_c.pow 2).sub continuousOn_const).sqrt)
      fun t ht ↦ (Real.sqrt_pos.mpr (by nlinarith [hF_ge1 t ht, hε])).ne'
    have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩; have hnhds := Icc_mem_nhds ht.1 ht.2
      have hdu : HasDerivAt u (u' t) t := ((((hx.differentiableOn one_ne_zero t htIcc
        ).differentiableAt hnhds).hasDerivAt.congr_deriv
        (derivWithin_of_mem_nhds hnhds).symm).sub_const (x 0)).div_const _
      have hdw : HasDerivAt w (w' t) t := (((hy.differentiableOn one_ne_zero t htIcc
        ).differentiableAt hnhds).hasDerivAt.congr_deriv
        (derivWithin_of_mem_nhds hnhds).symm).div_const _
      have hdF : HasDerivAt (fun s ↦ F s + ε) (F' t) t := by
        refine (((((hdu.pow 2).add (hdw.pow 2)).add_const 1).div (hdw.const_mul 2)
          (mul_ne_zero two_ne_zero (hw_pos t htIcc).ne')).add_const ε).congr_deriv ?_
        have hwt := (hw_pos t htIcc).ne'; dsimp only [F']; simp; field_simp [hwt]; ring
      exact ((Real.hasDerivAt_arcosh (Set.mem_Ioi.mpr
        (by linarith [hF_ge1 t htIcc, hε]))).comp t hdF).congr_deriv (by dsimp only [g']; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (Real.continuousOn_arcosh.comp hF_c fun t ht ↦
        Set.mem_Ici.mpr (by linarith [hF_ge1 t ht, hε]))
      hg_deriv (hg'_c.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc] at hftc
    have hg0 : g 0 = Real.arcosh (1 + ε) := by
      dsimp only [g, F, u, w]; rw [sub_self, zero_div, div_self hy0.ne']; norm_num
    have hpw : ∀ t ∈ Icc (0 : ℝ) 1, g' t ^ 2 ≤ qSpeed t := fun t ht ↦ by
      have hwt := hw_pos t ht; have hrad : 0 < (F t + ε) ^ 2 - 1 := by nlinarith [hF_ge1 t ht, hε]
      dsimp only [g']; rw [div_pow, Real.sq_sqrt hrad.le, div_le_iff₀ hrad, mul_comm]
      have hcs : F' t ^ 2 ≤ (F t ^ 2 - 1) * qSpeed t := by
        dsimp only [F', F, qSpeed]
        rw [show ((u t ^ 2 + w t ^ 2 + 1) / (2 * w t)) ^ 2 - 1 =
            ((2 * w t * u t) ^ 2 + (w t ^ 2 - u t ^ 2 - 1) ^ 2) / (2 * w t) ^ 2 by
          field_simp [hwt.ne']; ring, div_pow, div_mul_div_comm,
          show (2 * w t) ^ 2 * w t ^ 2 = (2 * w t ^ 2) ^ 2 by ring,
          div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [sq_nonneg (2 * w t * u t * w' t - (w t ^ 2 - u t ^ 2 - 1) * u' t)]
      exact hcs.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg hε.le (zero_le_one.trans (hF_ge1 t ht))])
        (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
    set m := ∫ t in Icc (0 : ℝ) 1, g' t
    have hg'_int : IntegrableOn g' (Icc 0 1) volume := hg'_c.integrableOn_Icc
    have hg'2_int : IntegrableOn (fun t ↦ g' t ^ 2) (Icc 0 1) volume :=
      (hg'_c.pow 2).integrableOn_Icc
    have hnonneg : 0 ≤ ∫ t in Icc (0 : ℝ) 1, (g' t - m) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun t _ ↦ sq_nonneg _
    rw [show (fun t ↦ (g' t - m) ^ 2) = fun t ↦ (g' t ^ 2 + (-2 * m) * g' t) + m ^ 2 from
        funext fun t ↦ by ring, integral_add (f := fun t ↦ g' t ^ 2 + (-2 * m) * g' t)
        (g := fun _ ↦ m ^ 2) (hg'2_int.fun_add (hg'_int.const_mul (-2 * m)))
        (continuousOn_const.integrableOn_Icc (μ := volume)), integral_add
        (f := fun t ↦ g' t ^ 2) (g := fun t ↦ (-2 * m) * g' t) hg'2_int (hg'_int.const_mul _),
      integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul] at hnonneg
    dsimp only [Function.comp_apply] at hftc; rw [← hg0, ← hftc]
    exact (show m ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, g' t ^ 2 by
      dsimp only [m] at hnonneg ⊢; nlinarith).trans
      (setIntegral_mono_on hg'2_int hq_int measurableSet_Icc hpw)
  have hcont : ContinuousOn (fun ε : ℝ ↦ (Real.arcosh (F 1 + ε) - Real.arcosh (1 + ε)) ^ 2)
      (Ici 0) := ((Real.continuousOn_arcosh.comp (continuous_const.add continuous_id').continuousOn
        fun ε hε ↦ show 1 ≤ F 1 + ε by
          linarith [hF_ge1 1 ⟨zero_le_one, le_rfl⟩, Set.mem_Ici.mp hε]).sub
      (Real.continuousOn_arcosh.comp (continuous_const.add continuous_id').continuousOn
        fun ε hε ↦ show 1 ≤ 1 + ε by linarith [Set.mem_Ici.mp hε])).pow 2
  have hlim := le_of_tendsto (by simpa [Real.arcosh_zero] using
    (hcont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall fun _ hε ↦ heps hε)
  rwa [show Real.arcosh (F 1) = anisoCoordLogLength q (x 0) (y 0) (x 1) (y 1) by
    rw [anisoCoordLogLength_apply]; congr 1; dsimp only [F, u, w]; rw [hc_rat]
    field_simp [hσc.ne', hlam.ne', hy0.ne', (hy_pos 1 ⟨zero_le_one, le_rfl⟩).ne']; ring] at hlim

/-- Global variational optimality (`eq:aniso-FR-total`): for every `C¹` curve `(μ, σ)` on `[0, 1]`
connecting `(μ₀, σ₀)` to `(μ₁, σ₁)` with strictly positive scales,
`anisoFisherRaoDistSq q μ₀ σ₀ μ₁ σ₁ ≤ anisoFisherEnergy q μ σ`. -/
theorem anisoFisherRaoDistSq_le_anisoFisherEnergy {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 / 2 < q)
    {μ σ : ℝ → EuclideanSpace ℝ ι}
    (hμ : ContDiffOn ℝ 1 μ (Icc 0 1)) (hσ : ContDiffOn ℝ 1 σ (Icc 0 1))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 < σ t i) :
    anisoFisherRaoDistSq q (μ 0) (σ 0) (μ 1) (σ 1) ≤ anisoFisherEnergy q μ σ := by
  let hcoord : ι → ℝ → ℝ := fun i t ↦ (anisoFisherLocConst q * (deriv (fun s ↦ μ s i) t) ^ 2 +
    anisoFisherScaleConst q * (deriv (fun s ↦ σ s i) t) ^ 2) / (σ t i) ^ 2
  have h1d : ∀ i, IntegrableOn (hcoord i) (Icc 0 1) volume ∧
      anisoFisherScaleConst q * (anisoCoordLogLength q (μ 0 i) (σ 0 i) (μ 1 i) (σ 1 i)) ^ 2 ≤
        ∫ t in Icc (0 : ℝ) 1, hcoord i t := fun i ↦ coordLogLength_sq_le_energy_1d hq
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hμ)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hσ) (fun t ht ↦ hσ_pos t ht i)
  have hae : (fun t ↦ ∑ i : ι, hcoord i t) =ᵐ[volume.restrict (Icc 0 1)]
      fun t ↦ anisoFisherNormSq q (σ t) (deriv μ t) (deriv σ t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hnhds := Icc_mem_nhds ht.1 ht.2
    have hdμ := hasDerivAt_euclideanSpace.mp
      ((hμ.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt hnhds).hasDerivAt
    have hdσ := hasDerivAt_euclideanSpace.mp
      ((hσ.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt hnhds).hasDerivAt
    dsimp only [hcoord]; rw [anisoFisherNormSq_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hdμ i).deriv, (hdσ i).deriv]
  rw [anisoFisherEnergy_apply, ← integral_congr_ae hae, integral_finsetSum Finset.univ
    fun i _ ↦ (h1d i).1, anisoFisherRaoDistSq_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ (h1d i).2

/-- Global Fisher–Rao energy minimization of `(anisoGeodesicLoc, anisoGeodesicScale)`:
`C¹` regularity on `ℝ`, endpoint recovery, positive scales, energy equality, and optimality over
all `C¹` positive-scale curves on `[0, 1]` sharing the same endpoints (`eq:aniso-FR-total`). -/
theorem anisoGeodesic_minimizes_anisoFisherEnergy {ι : Type*} [Fintype ι] {q : ℝ}
    (hq : 1 / 2 < q) (μ₀ : EuclideanSpace ℝ ι) {σ₀ : EuclideanSpace ℝ ι}
    (hσ₀ : ∀ i, 0 < σ₀ i) (μ₁ : EuclideanSpace ℝ ι) {σ₁ : EuclideanSpace ℝ ι}
    (hσ₁ : ∀ i, 0 < σ₁ i) :
    let μ_g := anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁
    let σ_g := anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁
    ContDiff ℝ 1 μ_g ∧ ContDiff ℝ 1 σ_g ∧
      (μ_g 0 = μ₀ ∧ μ_g 1 = μ₁) ∧ (σ_g 0 = σ₀ ∧ σ_g 1 = σ₁) ∧
      (∀ t i, 0 < σ_g t i) ∧
      anisoFisherEnergy q μ_g σ_g = anisoFisherRaoDistSq q μ₀ σ₀ μ₁ σ₁ ∧
      ∀ (μ σ : ℝ → EuclideanSpace ℝ ι),
        ContDiffOn ℝ 1 μ (Icc 0 1) → ContDiffOn ℝ 1 σ (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 < σ t i) →
        μ 0 = μ₀ → μ 1 = μ₁ → σ 0 = σ₀ → σ 1 = σ₁ →
        anisoFisherEnergy q μ_g σ_g ≤ anisoFisherEnergy q μ σ := by
  intro μ_g σ_g
  have hcoord_cd : ∀ i : ι, ContDiff ℝ 1 (anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) ∧
      ContDiff ℝ 1 (anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) := fun i ↦ by
    by_cases hΔ : μ₁ i - μ₀ i = 0
    · rw [show anisoCoordLoc q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) = fun _ ↦ μ₀ i from funext fun _ ↦ by
          rw [anisoCoordLoc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h],
        show anisoCoordScale q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) =
            fun t ↦ σ₀ i * Real.exp ((Real.log (σ₁ i) - Real.log (σ₀ i)) * t) from funext fun t ↦ by
          rw [anisoCoordScale_apply, ite_eq_left_iff.mpr fun h ↦ absurd hΔ h,
            Real.rpow_def_of_pos (hσ₀ i), Real.rpow_def_of_pos (hσ₁ i), ← Real.exp_add,
            show Real.log (σ₀ i) * (1 - t) + Real.log (σ₁ i) * t = Real.log (σ₀ i) +
              (Real.log (σ₁ i) - Real.log (σ₀ i)) * t by ring, Real.exp_add, Real.exp_log (hσ₀ i)]]
      exact ⟨contDiff_const, contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_id))⟩
    · have hdμ := fun t ↦ (hasDerivAt_anisoCoord_of_ne (q := q) (σ₀ := σ₀ i) (σ₁ := σ₁ i) hΔ t).1
      have hdσ := fun t ↦ (hasDerivAt_anisoCoord_of_ne (q := q) (σ₀ := σ₀ i) (σ₁ := σ₁ i) hΔ t).2
      have hθ_cont : Continuous (anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t).continuousAt
      exact ⟨(contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr ⟨fun t ↦ (hdμ t).differentiableAt,
          by simp, contDiff_zero.mpr ((show deriv _ = _ from funext fun t ↦ (hdμ t).deriv) ▸
            ((Real.continuous_sin.comp hθ_cont).pow 2).const_mul _)⟩,
        (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr ⟨fun t ↦ (hdσ t).differentiableAt,
          by simp, contDiff_zero.mpr ((show deriv _ = _ from funext fun t ↦ (hdσ t).deriv) ▸
            ((Real.continuous_sin.comp hθ_cont).const_mul _).mul
              (Real.continuous_cos.comp hθ_cont))⟩⟩
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hcd_lp : ∀ (g : ℝ → EuclideanSpace ℝ ι) (f : ι → ℝ → ℝ),
      (∀ t i, g t i = f i t) → (∀ i, ContDiff ℝ 1 (f i)) → ContDiff ℝ 1 g := fun g f hgf hf ↦
    (show g = e.symm ∘ fun t i ↦ f i t from funext fun t ↦ by ext i; simp [hgf t i, e]) ▸
      (e.symm.contDiff.of_le le_top).comp (contDiff_pi.mpr hf)
  have hσ_both : ∀ i, 0 < σ₀ i ∧ 0 < σ₁ i := fun i ↦ ⟨hσ₀ i, hσ₁ i⟩
  obtain ⟨hμ0, hμ1, hσ0_eq, hσ1_eq, hpos⟩ := anisoGeodesic_endpoints_and_pos hq hσ_both μ₀ μ₁
  have heng := anisoFisherEnergy_geodesic hq hσ_both μ₀ μ₁
  refine ⟨hcd_lp _ _ (fun t i ↦ anisoGeodesicLoc_apply q μ₀ σ₀ μ₁ σ₁ t i) fun i ↦ (hcoord_cd i).1,
    hcd_lp _ _ (fun t i ↦ anisoGeodesicScale_apply q μ₀ σ₀ μ₁ σ₁ t i) fun i ↦ (hcoord_cd i).2,
    ⟨hμ0, hμ1⟩, ⟨hσ0_eq, hσ1_eq⟩, hpos, heng, fun μ σ hμ hσ hσp eμ0 eμ1 eσ0 eσ1 ↦ by
      rw [heng, ← eμ0, ← eμ1, ← eσ0, ← eσ1]
      exact anisoFisherRaoDistSq_le_anisoFisherEnergy hq hμ hσ hσp⟩

/-! ### Anisotropic Vector Field, Continuity Equation, and Affine ODE Uniqueness -/

/-- Anisotropic location–scale velocity field (`eq:aniso-vfield`). -/
def anisoVectorField {ι : Type*} (μ σ : ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ deriv μ t i + (deriv σ t i / σ t i) * (x i - μ t i)
/-- Unapplied definitional expansion of `anisoVectorField`. -/
theorem anisoVectorField_def {ι : Type*} (μ σ : ℝ → EuclideanSpace ℝ ι) :
    anisoVectorField μ σ = fun t x ↦
      WithLp.toLp 2 fun i ↦ deriv μ t i + (deriv σ t i / σ t i) * (x i - μ t i) := by rfl
/-- Coordinate evaluation of `anisoVectorField`. -/
@[simp] theorem anisoVectorField_apply {ι : Type*} (μ σ : ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    anisoVectorField μ σ t x i = deriv μ t i + (deriv σ t i / σ t i) * (x i - μ t i) := by rfl

/-- Anisotropic affine sample flow `ψ_t(x) = μ_t + σ_t ⊙ x` (`eq:aniso-flow`). -/
def anisoAffineFlow {ι : Type*} (μ σ : ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ μ t i + σ t i * x i
/-- Unapplied definitional expansion of `anisoAffineFlow`. -/
theorem anisoAffineFlow_def {ι : Type*} (μ σ : ℝ → EuclideanSpace ℝ ι) :
    anisoAffineFlow μ σ = fun t x ↦ WithLp.toLp 2 fun i ↦ μ t i + σ t i * x i := by rfl
/-- Coordinate evaluation of `anisoAffineFlow`. -/
@[simp] theorem anisoAffineFlow_apply {ι : Type*} (μ σ : ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    anisoAffineFlow μ σ t x i = μ t i + σ t i * x i := by rfl
/-- Vector-level coordinate representation of `anisoAffineFlow`. -/
theorem anisoAffineFlow_eq_coord {ι : Type*} (μ σ : ℝ → EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    anisoAffineFlow μ σ t x = WithLp.toLp 2 fun i ↦ μ t i + σ t i * x i := by rfl

private lemma differentiableAt_univariateExpPowerPDF_zero_one {q : ℝ} (hq : 0 < q)
    {z : ℝ} (hz : z ≠ 0 ∨ 1 < q) : DifferentiableAt ℝ (univariateExpPowerPDF 0 1 q) z := by
  let f₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
  have hf₁ : ∀ w : ℝ, f₁ w = EuclideanSpace.single (0 : Fin 1) w := fun w ↦ by
    ext i; fin_cases i; simp [f₁]
  have hz₁ : f₁ z ≠ 0 ∨ 1 < q := hz.imp_left fun hne h0 ↦
    hne (by simpa [hf₁ z] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0)
  refine ((differentiableAt_expPowerPDFReal_zero_one hq hz₁).comp z
    f₁.differentiableAt).congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  simp only [Function.comp_apply, hf₁]
  rw [univariateExpPowerPDF_eq_expPowerPDFReal_fin_one hq zero_lt_one 0 w]; congr 1 <;> simp

private lemma univariateExpPowerPDF_scaling (m s q y : ℝ) :
    univariateExpPowerPDF m s q y = s⁻¹ * univariateExpPowerPDF 0 1 q ((y - m) / s) := by
  rw [univariateExpPowerPDF_apply, univariateExpPowerPDF_apply, sub_zero, div_one, mul_one]; ring

/-- Pointwise continuity equation for the anisotropic product exponential power density
`anisoExpPowerPDF (μ s) (σ s) q` and velocity field `anisoVectorField μ σ t`, assuming
`0 < q`, `∀ i, 0 < σ t i`, and `(∀ i, x i ≠ μ t i) ∨ 1 < q`. -/
theorem hasDerivAt_anisoExpPowerPDF_continuity {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    {μ σ : ℝ → EuclideanSpace ℝ ι} {t : ℝ} {x : EuclideanSpace ℝ ι}
    (hμ : DifferentiableAt ℝ μ t) (hσ : DifferentiableAt ℝ σ t) (hσ_pos : ∀ i, 0 < σ t i)
    (hx : (∀ i, x i ≠ μ t i) ∨ 1 < q) :
    HasDerivAt (fun s ↦ anisoExpPowerPDF (μ s) (σ s) q x)
      (- euclideanDivergence (fun y ↦ anisoExpPowerPDF (μ t) (σ t) q y •
        anisoVectorField μ σ t y) x) t := by
  classical
  let p₀ := univariateExpPowerPDF 0 1 q
  let f : ι → ℝ → ℝ := fun i y ↦ univariateExpPowerPDF (μ t i) (σ t i) q y
  let v : ι → ℝ → ℝ := fun i y ↦ deriv μ t i + (deriv σ t i / σ t i) * (y - μ t i)
  have hz : ∀ i, (x i - μ t i) / σ t i ≠ 0 ∨ 1 < q := fun i ↦
    hx.imp_left fun hne h0 ↦ hne i (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
      (hσ_pos i).ne'))
  have hd₀ : ∀ i, HasDerivAt p₀ (deriv p₀ ((x i - μ t i) / σ t i)) ((x i - μ t i) / σ t i) :=
    fun i ↦ (differentiableAt_univariateExpPowerPDF_zero_one hq (hz i)).hasDerivAt
  have hd_f : ∀ i, HasDerivAt (f i)
      ((σ t i)⁻¹ * (deriv p₀ ((x i - μ t i) / σ t i) * (σ t i)⁻¹)) (x i) := fun i ↦ by
    rw [show f i = fun y ↦ (σ t i)⁻¹ * p₀ ((y - μ t i) / σ t i) from
      funext fun y ↦ univariateExpPowerPDF_scaling (μ t i) (σ t i) q y]
    exact (((hd₀ i).comp (x i) (((hasDerivAt_id (x i)).sub_const (μ t i)).div_const
      (σ t i))).const_mul (σ t i)⁻¹).congr_deriv (by ring)
  have hd_v : ∀ i, HasDerivAt (v i) (deriv σ t i / σ t i) (x i) := fun i ↦
    ((((hasDerivAt_id (x i)).sub_const (μ t i)).const_mul (deriv σ t i / σ t i)).const_add
      (deriv μ t i)).congr_deriv (by simp)
  let c_i : ι → ℝ := fun i ↦ ((σ t i)⁻¹ * (deriv p₀ ((x i - μ t i) / σ t i) * (σ t i)⁻¹)) *
    v i (x i) + f i (x i) * (deriv σ t i / σ t i)
  have hd_time_coord : ∀ i,
      HasDerivAt (fun s ↦ univariateExpPowerPDF (μ s i) (σ s i) q (x i)) (-c_i i) t := fun i ↦ by
    have hμi := hasDerivAt_euclideanSpace.mp hμ.hasDerivAt i
    have hσi := hasDerivAt_euclideanSpace.mp hσ.hasDerivAt i; have hσ_ne := (hσ_pos i).ne'
    have hquot : HasDerivAt (fun s ↦ (x i - μ s i) / σ s i) (-v i (x i) / σ t i) t :=
      ((hμi.const_sub (x i)).div hσi hσ_ne).congr_deriv
        (by dsimp only [v]; field_simp [hσ_ne]; ring)
    refine (((hσi.inv hσ_ne).mul ((hd₀ i).comp t hquot)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s ↦ univariateExpPowerPDF_scaling (μ s i) (σ s i) q (x i))
    dsimp only [c_i, f, Function.comp_apply, Pi.inv_apply]
    rw [univariateExpPowerPDF_scaling (μ t i) (σ t i) q (x i)]; field_simp [hσ_ne]; ring
  have hd_time : HasDerivAt (fun s ↦ anisoExpPowerPDF (μ s) (σ s) q x)
      (- ∑ i : ι, (∏ j ∈ Finset.univ.erase i, f j (x j)) * c_i i) t := by
    rw [show (fun s ↦ anisoExpPowerPDF (μ s) (σ s) q x) = fun s ↦
        ∏ i : ι, univariateExpPowerPDF (μ s i) (σ s i) q (x i) from
      funext fun s ↦ anisoExpPowerPDF_apply _ _ _ _]
    refine (HasDerivAt.fun_finsetProd fun i _ ↦ hd_time_coord i).congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_eq_mul, f]; ring
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y ↦ anisoExpPowerPDF (μ t) (σ t) q y • anisoVectorField μ σ t y
  have hF_diff : DifferentiableAt ℝ F x := by
    have hp_diff : DifferentiableAt ℝ (anisoExpPowerPDF (μ t) (σ t) q) x := by
      rw [anisoExpPowerPDF_def]
      suffices ∀ s : Finset ι,
          ∃ f', HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∏ i ∈ s, f i (y i)) f' x from
        (this Finset.univ).choose_spec.differentiableAt
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨0, by simpa only [Finset.prod_empty] using hasFDerivAt_const (1 : ℝ) x⟩
      | insert a s ha ih =>
        obtain ⟨_, ih⟩ := ih
        have ha_f : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ f a (y a)) _ x :=
          (hd_f a).hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt
        exact ⟨_, by simpa only [Finset.prod_insert ha] using ha_f.fun_mul ih⟩
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
    have hv_diff : DifferentiableAt ℝ (anisoVectorField μ σ t) x := by
      rw [anisoVectorField_def]
      exact e.symm.differentiableAt.comp x (differentiableAt_pi.mpr fun i ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const (μ t i)).const_mul
          (deriv σ t i / σ t i)).const_add (deriv μ t i))
    exact hp_diff.smul hv_diff
  have hdiv_eq : euclideanDivergence F x =
      ∑ i : ι, (∏ j ∈ Finset.univ.erase i, f j (x j)) * c_i i := by
    rw [euclideanDivergence_eq_sum_fderiv]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ x + s • EuclideanSpace.basisFun ι ℝ i
    have hγ : HasDerivAt γ (EuclideanSpace.basisFun ι ℝ i) 0 := by simpa only [id_eq, one_smul]
      using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.basisFun ι ℝ i)).const_add x
    have hd_lhs := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      ((by simpa [γ] using hF_diff.hasFDerivAt : HasFDerivAt F _ (γ 0)).comp_hasDerivAt 0 hγ)
    have hF_coord : ∀ s, (F (γ s)) i =
        (∏ j ∈ Finset.univ.erase i, f j (x j)) * (f i (x i + s) * v i (x i + s)) := fun s ↦ by
      have hγj : ∀ j, γ s j = if j = i then x i + s else x j := fun j ↦ by
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply, smul_eq_mul]
        by_cases hji : j = i <;> simp [hji]
      dsimp only [F]; rw [PiLp.smul_apply, smul_eq_mul, anisoVectorField_apply,
        anisoExpPowerPDF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        hγj i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [Finset.prod_congr rfl fun j hj ↦ by
        rw [hγj j, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1]]
      dsimp only [v]; ring
    have hd_rhs : HasDerivAt (fun s ↦ (F (γ s)) i)
        ((∏ j ∈ Finset.univ.erase i, f j (x j)) * c_i i) 0 := by
      rw [funext hF_coord]
      have hfv : HasDerivAt (fun y ↦ f i y * v i y) (c_i i) (x i + 0) := by
        simpa only [add_zero] using (hd_f i).fun_mul (hd_v i)
      exact ((hfv.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x i))).const_mul _).congr_deriv
        (by simp)
    exact hd_lhs.unique hd_rhs
  rwa [hdiv_eq]

/-- Measure pushforward identities along `anisoAffineFlow` for `anisoExpPowerMeasure` (`0 < q`). -/
theorem anisoExpPowerMeasure_map_flow_eq {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (μ : ℝ → EuclideanSpace ℝ ι) {σ : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hσ₀ : ∀ i, 0 < σ 0 i) (hσt : ∀ i, 0 < σ t i) :
    (anisoExpPowerMeasure (μ 0) (σ 0) q).map
          (fun x ↦ WithLp.toLp 2 fun i ↦ μ t i + (σ t i / σ 0 i) * (x i - μ 0 i)) =
        anisoExpPowerMeasure (μ t) (σ t) q ∧
      (anisoExpPowerMeasure 0 (WithLp.toLp 2 fun _ ↦ 1) q).map (anisoAffineFlow μ σ t) =
        anisoExpPowerMeasure (μ t) (σ t) q := by
  have h := anisoExpPowerMeasure_map_coordAffine hq (μ 0) hσ₀ (μ t) hσt
  exact ⟨h.1, (show anisoAffineFlow μ σ t = fun z ↦ WithLp.toLp 2 fun i ↦ μ t i + σ t i * z i from
    funext fun z ↦ anisoAffineFlow_eq_coord μ σ t z) ▸ h.2⟩

private lemma hasDerivWithinAt_rescaled {S : Set ℝ} {m s f : ℝ → ℝ} {t dm ds df : ℝ}
    (hm : HasDerivWithinAt m dm S t) (hs : HasDerivWithinAt s ds S t)
    (hf : HasDerivWithinAt f df S t) (hst : s t ≠ 0)
    (hode : df = dm + (ds / s t) * (f t - m t)) :
    HasDerivWithinAt (fun u ↦ (s u)⁻¹ * (f u - m u)) 0 S t :=
  ((hs.inv hst).mul (hf.sub hm)).congr_deriv (by
    simp only [Pi.inv_apply, Pi.sub_apply]; rw [hode]; field_simp [hst]; ring)

private lemma eq_affine_of_inv_diff_eq {a b s s0 x m0 : ℝ} (hs : s ≠ 0)
    (h : s⁻¹ * (a - b) = s0⁻¹ * (x - m0)) : a = b + (s / s0) * (x - m0) := by
  have hm := congrArg (s * ·) h
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul] at hm
  linarith [show s * (s0⁻¹ * (x - m0)) = (s / s0) * (x - m0) by ring]

private lemma hasDerivAt_coord_affine_vfield {ι : Type*} [Finite ι]
    {μ σ : ℝ → EuclideanSpace ℝ ι} {t : ℝ} (hμ : DifferentiableAt ℝ μ t)
    (hσ : DifferentiableAt ℝ σ t) (hσ0 : ∀ i, σ 0 i ≠ 0) (hσt : ∀ i, σ t i ≠ 0)
    (x φt : EuclideanSpace ℝ ι) (i : ι)
    (hφi : φt i = μ t i + (σ t i / σ 0 i) * (x i - μ 0 i)) :
    HasDerivAt (fun u ↦ μ u i + (σ u i / σ 0 i) * (x i - μ 0 i))
      (anisoVectorField μ σ t φt i) t := by
  cases nonempty_fintype ι
  have hμi := hasDerivAt_euclideanSpace.mp hμ.hasDerivAt i
  have hσi := hasDerivAt_euclideanSpace.mp hσ.hasDerivAt i
  have hψ : HasDerivAt (fun u ↦ μ u i + (σ u i / σ 0 i) * (x i - μ 0 i)) (deriv μ t i +
      (deriv σ t i / σ t i) * (μ t i + (σ t i / σ 0 i) * (x i - μ 0 i) - μ t i)) t :=
    (hμi.fun_add ((hσi.div_const (σ 0 i)).mul_const (x i - μ 0 i))).congr_deriv
      (by field_simp [hσt i, hσ0 i]; ring)
  rwa [← hφi, ← anisoVectorField_apply] at hψ

/-- Existence and uniqueness of the anisotropic affine sample flow solving the ODE
`dφ/dt = anisoVectorField μ σ t (φ t)` on `Set.Icc 0 T` (`0 ≤ T`) and globally on `ℝ`. -/
theorem anisoAffineFlow_unique_ode {ι : Type*} [Finite ι]
    (μ σ : ℝ → EuclideanSpace ℝ ι) (φ : ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, DifferentiableAt ℝ μ t) →
        (∀ t ∈ Icc 0 T, DifferentiableAt ℝ σ t) → (∀ t ∈ Icc 0 T, ∀ i, 0 < σ t i) →
        ((φ 0 = x ∧ ∀ t ∈ Icc 0 T,
            HasDerivWithinAt φ (anisoVectorField μ σ t (φ t)) (Icc 0 T) t) ↔
          ∀ t ∈ Icc 0 T,
            φ t = WithLp.toLp 2 fun i ↦ μ t i + (σ t i / σ 0 i) * (x i - μ 0 i))) ∧
      (Differentiable ℝ μ → Differentiable ℝ σ → (∀ t i, 0 < σ t i) →
        ((Differentiable ℝ φ ∧ φ 0 = x ∧ ∀ t, deriv φ t = anisoVectorField μ σ t (φ t)) ↔
          ∀ t, φ t = WithLp.toLp 2 fun i ↦ μ t i + (σ t i / σ 0 i) * (x i - μ 0 i))) := by
  cases nonempty_fintype ι; constructor
  · intro T hT hμ hσ hσ_pos; have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    have hs0_ne : ∀ i, σ 0 i ≠ 0 := fun i ↦ (hσ_pos 0 h0_mem i).ne'
    refine ⟨fun ⟨hφ0, hode⟩ t ht ↦ ?_, fun hφ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
    · rcases eq_or_lt_of_le hT with rfl | hT_pos
      · obtain rfl : t = 0 := by simpa using ht
        ext i; simp [hφ0, div_self (hs0_ne i)]
      · let w : ℝ → EuclideanSpace ℝ ι := fun u ↦ WithLp.toLp 2 fun i ↦ (σ u i)⁻¹ * (φ u i - μ u i)
        have hw : ∀ u ∈ Icc 0 T, HasDerivWithinAt w 0 (Icc 0 T) u := fun u hu ↦
          hasDerivWithinAt_euclideanSpace.mpr fun i ↦ hasDerivWithinAt_rescaled
            (hasDerivWithinAt_euclideanSpace.mp (hμ u hu).hasDerivAt.hasDerivWithinAt i)
            (hasDerivWithinAt_euclideanSpace.mp (hσ u hu).hasDerivAt.hasDerivWithinAt i)
            (hasDerivWithinAt_euclideanSpace.mp (hode u hu) i)
            (hσ_pos u hu i).ne' (anisoVectorField_apply μ σ u (φ u) i)
        ext i; refine eq_affine_of_inv_diff_eq (hσ_pos t ht i).ne' ?_
        simpa [w, hφ0] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i)
          (Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 T)
            (fun u hu ↦ (hw u hu).differentiableWithinAt) (fun u hu ↦ by
              rw [(hw u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT_pos u hu)]
              ext; simp) ht h0_mem)
    · ext i; simp [hφ 0 h0_mem, div_self (hs0_ne i)]
    · refine hasDerivWithinAt_euclideanSpace.mpr fun i ↦ ?_
      have hφi : φ t i = μ t i + (σ t i / σ 0 i) * (x i - μ 0 i) := by rw [hφ t ht]
      exact (hasDerivAt_coord_affine_vfield (hμ t ht) (hσ t ht) hs0_ne
        (fun j ↦ (hσ_pos t ht j).ne') x (φ t) i hφi).hasDerivWithinAt.congr
        (fun s hs ↦ by rw [hφ s hs]) hφi
  · intro hμ hσ hσ_pos; have hs0_ne : ∀ i, σ 0 i ≠ 0 := fun i ↦ (hσ_pos 0 i).ne'
    refine ⟨fun ⟨hφ_diff, hφ0, hode⟩ t ↦ ?_, fun hφ ↦ ?_⟩
    · let w : ℝ → EuclideanSpace ℝ ι := fun u ↦ WithLp.toLp 2 fun i ↦ (σ u i)⁻¹ * (φ u i - μ u i)
      have hw : ∀ u, HasDerivAt w 0 u := fun u ↦ hasDerivAt_euclideanSpace.mpr fun i ↦
        hasDerivWithinAt_univ.mp (hasDerivWithinAt_rescaled
          (hasDerivAt_euclideanSpace.mp (hμ u).hasDerivAt i).hasDerivWithinAt
          (hasDerivAt_euclideanSpace.mp (hσ u).hasDerivAt i).hasDerivWithinAt
          (hasDerivAt_euclideanSpace.mp (hφ_diff u).hasDerivAt i).hasDerivWithinAt
          (hσ_pos u i).ne' (by rw [hode u, anisoVectorField_apply]))
      ext i; refine eq_affine_of_inv_diff_eq (hσ_pos t i).ne' ?_
      simpa [w, hφ0] using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i)
        (is_const_of_deriv_eq_zero (fun u ↦ (hw u).differentiableAt) (fun u ↦ (hw u).deriv) t 0)
    · have hcd : ∀ t, HasDerivAt φ (anisoVectorField μ σ t (φ t)) t := fun t ↦
        hasDerivAt_euclideanSpace.mpr fun i ↦ (hasDerivAt_coord_affine_vfield (hμ t) (hσ t)
          hs0_ne (fun j ↦ (hσ_pos t j).ne') x (φ t) i (by rw [hφ t])).congr_of_eventuallyEq
          (.of_forall fun s ↦ by dsimp only; rw [hφ s])
      exact ⟨fun t ↦ (hcd t).differentiableAt,
        by ext i; simp [hφ 0, div_self (hs0_ne i)], fun t ↦ (hcd t).deriv⟩

/-! ### Geodesic Velocity Field and Repaired Conditional Flow (`eq:aniso-mudot`–`eq:aniso-flow`) -/

/-- Closed-form geodesic velocities and vector field component (`eq:aniso-mudot`, `eq:aniso-vi`)
along the semicircle branch `μ₁ i - μ₀ i ≠ 0`. -/
theorem anisoGeodesic_vectorField_of_ne {ι : Type*} [Finite ι] {q : ℝ} (hq : 1 / 2 < q)
    {σ₀ σ₁ : EuclideanSpace ℝ ι} (hσ : ∀ j, 0 < σ₀ j ∧ 0 < σ₁ j)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {i : ι} (hΔ : μ₁ i - μ₀ i ≠ 0)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    let μ_g := anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁
    let σ_g := anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁
    let R := anisoCoordRadius q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)
    let L := anisoCoordSignedSpeed q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i)
    let θ := anisoCoordAngle q (μ₀ i) (σ₀ i) (μ₁ i) (σ₁ i) t
    deriv μ_g t i = -R * L * Real.sin θ ^ 2 ∧ deriv σ_g t i / σ_g t i = L * Real.cos θ ∧
      anisoVectorField μ_g σ_g t x i =
        L * (-R * Real.sin θ ^ 2 + Real.cos θ * (x i - μ_g t i)) := by
  cases nonempty_fintype ι; intro μ_g σ_g R L θ
  obtain ⟨hdμ, hdσ⟩ := hasDerivAt_anisoGeodesic q hσ μ₀ μ₁ t
  have hdμ_i : deriv μ_g t i = -R * L * Real.sin θ ^ 2 :=
    (congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hdμ.deriv).trans
      (hasDerivAt_anisoCoord_of_ne hΔ t).1.deriv
  have hdσ_i : deriv σ_g t i = (R / anisoScaleFactor q) * L * Real.sin θ * Real.cos θ :=
    (congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hdσ.deriv).trans
      (hasDerivAt_anisoCoord_of_ne hΔ t).2.deriv
  have hσ_val : σ_g t i = (R / anisoScaleFactor q) * Real.sin θ := by
    dsimp only [σ_g]; rw [anisoGeodesicScale_apply, anisoCoordScale_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hΔ]
  have hlam := (anisoScaleFactor_pos hq).ne'
  have hR : R ≠ 0 := (anisoCoordRadius_pos hq (hσ i).1 (μ₀ i) (μ₁ i) (σ₁ i)).ne'
  have hsin : Real.sin θ ≠ 0 :=
    (sin_anisoCoordAngle_pos (μ₀ := μ₀ i) (μ₁ := μ₁ i) (σ₁ := σ₁ i) hq (hσ i).1 t).ne'
  have hratio : deriv σ_g t i / σ_g t i = L * Real.cos θ := by
    rw [hdσ_i, hσ_val]; field_simp [hlam, hR, hsin]
  exact ⟨hdμ_i, hratio, by rw [anisoVectorField_apply, hdμ_i, hratio]; ring⟩

/-- Closed-form geodesic velocities and vector field component
(`anisotropic_geodesic.tex:195–197`) along the vertical branch `μ₁ i - μ₀ i = 0`. -/
theorem anisoGeodesic_vectorField_of_eq {ι : Type*} [Finite ι] {q : ℝ} (hq : 1 / 2 < q)
    {σ₀ σ₁ : EuclideanSpace ℝ ι} (hσ : ∀ j, 0 < σ₀ j ∧ 0 < σ₁ j)
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {i : ι} (hΔ : μ₁ i - μ₀ i = 0)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    let μ_g := anisoGeodesicLoc q μ₀ σ₀ μ₁ σ₁
    let σ_g := anisoGeodesicScale q μ₀ σ₀ μ₁ σ₁
    deriv μ_g t i = 0 ∧ deriv σ_g t i / σ_g t i = Real.log (σ₁ i) - Real.log (σ₀ i) ∧
      anisoVectorField μ_g σ_g t x i = (Real.log (σ₁ i) - Real.log (σ₀ i)) * (x i - μ₀ i) := by
  cases nonempty_fintype ι; intro μ_g σ_g
  obtain ⟨hdμ, hdσ⟩ := hasDerivAt_anisoGeodesic q hσ μ₀ μ₁ t
  have hdμ_i : deriv μ_g t i = 0 :=
    (congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hdμ.deriv).trans
      (hasDerivAt_anisoCoord_of_eq (hσ i).1 (hσ i).2 hΔ t).1.deriv
  have hdσ_i : deriv σ_g t i = (Real.log (σ₁ i) - Real.log (σ₀ i)) * σ_g t i := by
    rw [congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hdσ.deriv, anisoGeodesicScale_apply]
    exact (hasDerivAt_anisoCoord_of_eq (hσ i).1 (hσ i).2 hΔ t).2.deriv
  have hratio : deriv σ_g t i / σ_g t i = Real.log (σ₁ i) - Real.log (σ₀ i) := by
    rw [hdσ_i, mul_div_cancel_right₀ _
      ((anisoGeodesic_endpoints_and_pos hq hσ μ₀ μ₁).2.2.2.2 t i).ne']
  have hμt : μ_g t i = μ₀ i := by
    dsimp only [μ_g]; rw [anisoGeodesicLoc_apply, anisoCoordLoc_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hΔ h]
  exact ⟨hdμ_i, hratio, by rw [anisoVectorField_apply, hdμ_i, hratio, hμt, zero_add]⟩

/-- Repaired conditional anisotropic geodesic vector field (`eq:aniso-uvi`–`eq:aniso-u`),
removing the erroneous `sgn(x₁ i)` factor and handling `x₁ i = 0` via the vertical branch. -/
def anisoCondVectorField {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if x₁ i = 0 then Real.log σ_min * x i
    else anisoCoordSignedSpeed q 0 1 (x₁ i) σ_min *
      (Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i -
        (anisoCoordRadius q 0 1 (x₁ i) σ_min + anisoCoordCenter q 0 1 (x₁ i) σ_min *
          Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)))
/-- Unapplied definitional expansion of `anisoCondVectorField`. -/
theorem anisoCondVectorField_def {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    anisoCondVectorField q σ_min x₁ = fun t x ↦ WithLp.toLp 2 fun i ↦
      if x₁ i = 0 then Real.log σ_min * x i
      else anisoCoordSignedSpeed q 0 1 (x₁ i) σ_min *
        (Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i -
          (anisoCoordRadius q 0 1 (x₁ i) σ_min + anisoCoordCenter q 0 1 (x₁ i) σ_min *
            Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t))) := by rfl
/-- Coordinate evaluation of `anisoCondVectorField`. -/
@[simp] theorem anisoCondVectorField_apply {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    anisoCondVectorField q σ_min x₁ t x i = if x₁ i = 0 then Real.log σ_min * x i
      else anisoCoordSignedSpeed q 0 1 (x₁ i) σ_min *
        (Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i -
          (anisoCoordRadius q 0 1 (x₁ i) σ_min + anisoCoordCenter q 0 1 (x₁ i) σ_min *
            Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t))) := by rfl

/-- Repaired conditional anisotropic geodesic flow (`eq:aniso-flow`), removing the erroneous
`sgn(x₁ i)` factor and handling `x₁ i = 0` via `σ_min ^ t * x i`. -/
def anisoCondFlow {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if x₁ i = 0 then σ_min ^ t * x i
    else (anisoCoordCenter q 0 1 (x₁ i) σ_min + anisoCoordRadius q 0 1 (x₁ i) σ_min *
        Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) +
      (anisoCoordRadius q 0 1 (x₁ i) σ_min / anisoScaleFactor q) *
        Real.sin (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i
/-- Unapplied definitional expansion of `anisoCondFlow`. -/
theorem anisoCondFlow_def {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι) :
    anisoCondFlow q σ_min x₁ = fun t x ↦ WithLp.toLp 2 fun i ↦
      if x₁ i = 0 then σ_min ^ t * x i
      else (anisoCoordCenter q 0 1 (x₁ i) σ_min + anisoCoordRadius q 0 1 (x₁ i) σ_min *
          Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) +
        (anisoCoordRadius q 0 1 (x₁ i) σ_min / anisoScaleFactor q) *
          Real.sin (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i := by rfl
/-- Coordinate evaluation of `anisoCondFlow`. -/
@[simp] theorem anisoCondFlow_apply {ι : Type*} (q σ_min : ℝ) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    anisoCondFlow q σ_min x₁ t x i = if x₁ i = 0 then σ_min ^ t * x i
      else (anisoCoordCenter q 0 1 (x₁ i) σ_min + anisoCoordRadius q 0 1 (x₁ i) σ_min *
          Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t)) +
        (anisoCoordRadius q 0 1 (x₁ i) σ_min / anisoScaleFactor q) *
          Real.sin (anisoCoordAngle q 0 1 (x₁ i) σ_min t) * x i := by rfl

/-- Identification of `anisoCondVectorField q σ_min x₁` with `anisoVectorField` along the
boundary-value geodesic from `(0, 1)` to `(x₁, σ_min 1)`. -/
theorem anisoCondVectorField_eq_vectorField {ι : Type*} [Finite ι] {q σ_min : ℝ}
    (hq : 1 / 2 < q) (hσ_min : 0 < σ_min) (x₁ : EuclideanSpace ℝ ι)
    (t : ℝ) (x : EuclideanSpace ℝ ι) :
    anisoCondVectorField q σ_min x₁ t x =
      anisoVectorField
        (anisoGeodesicLoc q (0 : EuclideanSpace ℝ ι) (WithLp.toLp 2 fun _ ↦ 1) x₁
          (WithLp.toLp 2 fun _ ↦ σ_min))
        (anisoGeodesicScale q (0 : EuclideanSpace ℝ ι) (WithLp.toLp 2 fun _ ↦ 1) x₁
          (WithLp.toLp 2 fun _ ↦ σ_min)) t x := by
  let σ₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ 1
  let σ₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ σ_min
  have hσ : ∀ j, 0 < σ₀ j ∧ 0 < σ₁ j := fun _ ↦ ⟨zero_lt_one, hσ_min⟩
  ext i; rw [anisoCondVectorField_apply]
  by_cases hxi : x₁ i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxi h]
    simpa only [σ₀, σ₁, PiLp.zero_apply, Real.log_one, sub_zero] using
      (anisoGeodesic_vectorField_of_eq hq hσ 0 x₁ (by simp [hxi]) t x).2.2.symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxi,
      (anisoGeodesic_vectorField_of_ne hq hσ 0 x₁ (by simpa using hxi) t x).2.2]
    simp only [σ₀, σ₁, PiLp.zero_apply, anisoGeodesicLoc_apply, anisoCoordLoc_apply, sub_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hxi]
    rw [show Real.sin (anisoCoordAngle q 0 1 (x₁ i) σ_min t) ^ 2 =
      1 - Real.cos (anisoCoordAngle q 0 1 (x₁ i) σ_min t) ^ 2 from
      by linarith [Real.sin_sq_add_cos_sq (anisoCoordAngle q 0 1 (x₁ i) σ_min t)]]; ring

/-- Identification of `anisoCondFlow q σ_min x₁` with `anisoAffineFlow` along the boundary-value
geodesic from `(0, 1)` to `(x₁, σ_min 1)`, endpoint recovery `ψ₀(x) = x` and
`ψ₁(x) = x₁ + σ_min • x`, and exact global ODE solution `dψ_t/dt = u_t(ψ_t(x) | x₁)`. -/
theorem anisoCondFlow_eq_affineFlow_and_hasDerivAt {ι : Type*} [Finite ι] {q σ_min : ℝ}
    (hq : 1 / 2 < q) (hσ_min : 0 < σ_min) (x₁ x : EuclideanSpace ℝ ι) :
    let μ_g := anisoGeodesicLoc q (0 : EuclideanSpace ℝ ι) (WithLp.toLp 2 fun _ ↦ 1) x₁
      (WithLp.toLp 2 fun _ ↦ σ_min)
    let σ_g := anisoGeodesicScale q (0 : EuclideanSpace ℝ ι) (WithLp.toLp 2 fun _ ↦ 1) x₁
      (WithLp.toLp 2 fun _ ↦ σ_min)
    (∀ t, anisoCondFlow q σ_min x₁ t x = anisoAffineFlow μ_g σ_g t x) ∧
      anisoCondFlow q σ_min x₁ 0 x = x ∧
      anisoCondFlow q σ_min x₁ 1 x = x₁ + σ_min • x ∧
      ∀ t, HasDerivAt (fun s ↦ anisoCondFlow q σ_min x₁ s x)
        (anisoCondVectorField q σ_min x₁ t (anisoCondFlow q σ_min x₁ t x)) t := by
  cases nonempty_fintype ι; intro μ_g σ_g
  let σ₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ 1
  let σ₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ σ_min
  have hσ : ∀ j, 0 < σ₀ j ∧ 0 < σ₁ j := fun _ ↦ ⟨zero_lt_one, hσ_min⟩
  have hflow : ∀ t, anisoCondFlow q σ_min x₁ t x = anisoAffineFlow μ_g σ_g t x := fun t ↦ by
    ext i; rw [anisoCondFlow_apply, anisoAffineFlow_apply]; dsimp only [μ_g, σ_g]
    rw [anisoGeodesicLoc_apply, anisoGeodesicScale_apply, anisoCoordLoc_apply,
      anisoCoordScale_apply]
    by_cases hxi : x₁ i = 0
    · have hΔ : x₁ i - (0 : EuclideanSpace ℝ ι) i = 0 := by simp [hxi]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxi h), ite_eq_left_iff.mpr (fun h ↦ absurd hΔ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hΔ h)]
      simp only [PiLp.zero_apply, zero_add, Real.one_rpow, one_mul]
    · have hΔ : x₁ i - (0 : EuclideanSpace ℝ ι) i ≠ 0 := by simpa using hxi
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxi), ite_eq_right_iff.mpr (fun h ↦ absurd h hΔ),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hΔ)]
      simp only [PiLp.zero_apply, zero_add]
  obtain ⟨hμ0, hμ1, hσ0_eq, hσ1_eq, hpos⟩ := anisoGeodesic_endpoints_and_pos hq hσ 0 x₁
  dsimp only [σ₀, σ₁] at hμ0 hμ1 hσ0_eq hσ1_eq
  have h0 : anisoCondFlow q σ_min x₁ 0 x = x := by
    rw [hflow 0, anisoAffineFlow_eq_coord]; dsimp only [μ_g, σ_g]; rw [hμ0, hσ0_eq]; ext i; simp
  have h1 : anisoCondFlow q σ_min x₁ 1 x = x₁ + σ_min • x := by
    rw [hflow 1, anisoAffineFlow_eq_coord]; dsimp only [μ_g, σ_g]; rw [hμ1, hσ1_eq]; ext i; rfl
  refine ⟨hflow, h0, h1, fun t ↦ ?_⟩
  have hflow_eq : ∀ s, anisoCondFlow q σ_min x₁ s x =
      WithLp.toLp 2 fun i ↦ μ_g s i + (σ_g s i / σ_g 0 i) * (x i - μ_g 0 i) := fun s ↦ by
    rw [hflow s, anisoAffineFlow_eq_coord]; dsimp only [μ_g, σ_g]; rw [hμ0, hσ0_eq]; ext i; simp
  have hode := ((anisoAffineFlow_unique_ode μ_g σ_g (fun s ↦ anisoCondFlow q σ_min x₁ s x) x).2
    (fun s ↦ (hasDerivAt_anisoGeodesic q hσ 0 x₁ s).1.differentiableAt)
    (fun s ↦ (hasDerivAt_anisoGeodesic q hσ 0 x₁ s).2.differentiableAt) hpos).mpr hflow_eq
  rw [anisoCondVectorField_eq_vectorField hq hσ_min x₁ t, ← hode.2.2 t]; exact (hode.1 t).hasDerivAt

end Papers.arxiv_2609_34613

end
end
