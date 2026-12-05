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

public import Papers.arxiv_2609_34613.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Anisotropic Product Exponential Power Family and Block-Diagonal Fisher–Rao Metric

This module formalizes the anisotropic product exponential power family and its block-diagonal
Fisher–Rao information metric in Appendix C (`anisotropic_geodesic.tex`) of Zeyuan Yu, Zhi Chang,
and Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale Families*
(`arXiv:2609.34613v1`), under standard Lean axioms.

## Main declarations

* `univariateExpPowerPDF`, `univariateMeasure`, `anisoExpPowerPDF`, `anisoExpPowerMeasure`,
  `univariateMeasure_eq_map_fin_one`, `isProbabilityMeasure_univariateMeasure`,
  `anisoExpPowerMeasure_eq_map_pi`, `isProbabilityMeasure_anisoExpPowerMeasure`,
  `anisoExpPowerMeasure_map_coordAffine`, `anisoExpPowerMeasure_two_eq_expPowerMeasure`:
  anisotropic product exponential power density (`eq:aniso-density`), product measure factorization,
  probability normalization, component-wise affine transport, and Gaussian specialization at
  `q = 2`.
* `anisoFisherLocConst`, `anisoFisherScaleConst`, `anisoScoreLoc`, `anisoScoreScale`,
  `anisoFisherNormSq`, `anisoFisherEnergy`, `integral_anisoScore_sq_eq_anisoFisherNormSq`:
  block-diagonal Fisher information metric (`eq:fisher-1d`, `eq:product-metric`) and score
  covariance decoupling across independent coordinates.

## Source correspondence

* `anisotropic_geodesic.tex` (`arXiv:2609.34613v1`): `\label{eq:aniso-density}`, and
  `\label{eq:product-metric}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace

/-! ### Anisotropic Product Exponential Power Density and Measure (`eq:aniso-density`) -/

section ProductDensity

/-- Univariate exponential power density (`eq:aniso-density`). -/
def univariateExpPowerPDF (μ σ q x : ℝ) : ℝ :=
  (q / (2 ^ (1 + 1 / q) * Real.Gamma (1 / q) * σ)) * Real.exp (- |(x - μ) / σ| ^ q / 2)
/-- Unapplied definitional expansion of `univariateExpPowerPDF`. -/
theorem univariateExpPowerPDF_def :
    univariateExpPowerPDF = fun μ σ q x ↦
      (q / (2 ^ (1 + 1 / q) * Real.Gamma (1 / q) * σ)) *
        Real.exp (- |(x - μ) / σ| ^ q / 2) := by rfl
/-- Pointwise evaluation of `univariateExpPowerPDF`. -/
@[simp] theorem univariateExpPowerPDF_apply (μ σ q x : ℝ) :
    univariateExpPowerPDF μ σ q x =
      (q / (2 ^ (1 + 1 / q) * Real.Gamma (1 / q) * σ)) *
        Real.exp (- |(x - μ) / σ| ^ q / 2) := by rfl

/-- Anisotropic product exponential power density on `EuclideanSpace ℝ ι` (`eq:aniso-density`). -/
def anisoExpPowerPDF {ι : Type*} [Fintype ι] (μ σ : EuclideanSpace ℝ ι) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i : ι, univariateExpPowerPDF (μ i) (σ i) q (x i)
/-- Unapplied definitional expansion of `anisoExpPowerPDF`. -/
theorem anisoExpPowerPDF_def {ι : Type*} [Fintype ι] (μ σ : EuclideanSpace ℝ ι) (q : ℝ) :
    anisoExpPowerPDF μ σ q = fun x ↦ ∏ i : ι, univariateExpPowerPDF (μ i) (σ i) q (x i) := by rfl
/-- Pointwise evaluation of `anisoExpPowerPDF`. -/
@[simp] theorem anisoExpPowerPDF_apply {ι : Type*} [Fintype ι] (μ σ : EuclideanSpace ℝ ι)
    (q : ℝ) (x : EuclideanSpace ℝ ι) :
    anisoExpPowerPDF μ σ q x = ∏ i : ι, univariateExpPowerPDF (μ i) (σ i) q (x i) := by rfl

/-- Anisotropic exponential power measure on `EuclideanSpace ℝ ι` (`eq:aniso-density`). -/
def anisoExpPowerMeasure {ι : Type*} [Fintype ι] (μ σ : EuclideanSpace ℝ ι) (q : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (anisoExpPowerPDF μ σ q x)
/-- Unapplied definitional expansion of `anisoExpPowerMeasure`. -/
theorem anisoExpPowerMeasure_def {ι : Type*} [Fintype ι] (μ σ : EuclideanSpace ℝ ι) (q : ℝ) :
    anisoExpPowerMeasure μ σ q =
      volume.withDensity fun x ↦ ENNReal.ofReal (anisoExpPowerPDF μ σ q x) := by rfl
/-- Evaluation of `anisoExpPowerMeasure` on a measurable set. -/
@[simp] theorem anisoExpPowerMeasure_apply {ι : Type*} [Fintype ι]
    (μ σ : EuclideanSpace ℝ ι) (q : ℝ) {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    anisoExpPowerMeasure μ σ q s = ∫⁻ x in s, ENNReal.ofReal (anisoExpPowerPDF μ σ q x) := by
  rw [anisoExpPowerMeasure_def, withDensity_apply _ hs]

private def finOneIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by ext i; fin_cases i; simp
  map_add' s t := by ext i; fin_cases i; simp
  map_smul' a t := by ext i; fin_cases i; simp
  norm_map' t := by simp [PiLp.norm_single]

@[simp] private lemma finOneIso_apply_zero (t : ℝ) : finOneIso t 0 = t := by simp [finOneIso]

/-- Agreement of `univariateExpPowerPDF` with `ProbabilityTheory.expPowerPDFReal` on `Fin 1`. -/
theorem univariateExpPowerPDF_eq_expPowerPDFReal_fin_one {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ x : ℝ) :
    univariateExpPowerPDF μ σ q x =
      expPowerPDFReal (EuclideanSpace.single (0 : Fin 1) μ)
        ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q
        (EuclideanSpace.single (0 : Fin 1) x) := by
  rw [univariateExpPowerPDF_apply, expPowerPDFReal_smul_one hq hσ, Fintype.card_fin,
    expPowerNormConst_one, Nat.cast_one, Real.rpow_neg_one]
  have hnorm : ‖EuclideanSpace.single (0 : Fin 1) x - EuclideanSpace.single (0 : Fin 1) μ‖ =
      |x - μ| := by
    change ‖finOneIso x - finOneIso μ‖ = |x - μ|
    rw [← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [hnorm, ← abs_of_pos hσ, ← abs_div, abs_of_pos hσ]; ring

/-- Strict positivity of `univariateExpPowerPDF` when `0 < q` and `0 < σ`. -/
theorem univariateExpPowerPDF_pos {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) (μ x : ℝ) :
    0 < univariateExpPowerPDF μ σ q x := by
  rw [univariateExpPowerPDF_apply]
  have hG : 0 < Real.Gamma (1 / q) := Real.Gamma_pos_of_pos (one_div_pos.mpr hq)
  positivity

/-- Borel measurability of `univariateExpPowerPDF μ σ q`. -/
@[fun_prop] theorem measurable_univariateExpPowerPDF (μ σ q : ℝ) :
    Measurable (univariateExpPowerPDF μ σ q) := by rw [univariateExpPowerPDF_def]; fun_prop

/-- Lebesgue integrability of `univariateExpPowerPDF μ σ q` when `0 < q` and `0 < σ`. -/
theorem integrable_univariateExpPowerPDF {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) (μ : ℝ) :
    Integrable (univariateExpPowerPDF μ σ q) volume := by
  have hint := integrable_expPowerPDFReal (finOneIso μ)
    ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q
  have hcomp := finOneIso.measurePreserving.integrable_comp_emb
    finOneIso.toHomeomorph.measurableEmbedding
    (g := expPowerPDFReal (finOneIso μ) ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q)
  exact (hcomp.mpr hint).congr (.of_forall fun x ↦
    (univariateExpPowerPDF_eq_expPowerPDFReal_fin_one hq hσ μ x).symm)

/-- Unit normalization `∫ x, univariateExpPowerPDF μ σ q x = 1` for `0 < q` and `0 < σ`. -/
theorem integral_univariateExpPowerPDF {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) (μ : ℝ) :
    ∫ x, univariateExpPowerPDF μ σ q x = 1 := by
  simp_rw [univariateExpPowerPDF_eq_expPowerPDFReal_fin_one hq hσ μ]
  change ∫ x, expPowerPDFReal (finOneIso μ)
    ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q (finOneIso x) = 1
  rw [finOneIso.measurePreserving.integral_comp finOneIso.toHomeomorph.measurableEmbedding]
  exact integral_expPowerPDFReal hq (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) _

/-- Univariate exponential power measure on `ℝ` (`eq:aniso-density`). -/
def univariateMeasure (μ σ q : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (univariateExpPowerPDF μ σ q x)
/-- Unapplied definitional expansion of `univariateMeasure`. -/
theorem univariateMeasure_def (μ σ q : ℝ) :
    univariateMeasure μ σ q =
      volume.withDensity fun x ↦ ENNReal.ofReal (univariateExpPowerPDF μ σ q x) := by rfl
/-- Evaluation of `univariateMeasure` on a measurable set. -/
@[simp] theorem univariateMeasure_apply (μ σ q : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    univariateMeasure μ σ q s = ∫⁻ x in s, ENNReal.ofReal (univariateExpPowerPDF μ σ q x) := by
  rw [univariateMeasure_def, withDensity_apply _ hs]

/-- Pushforward identification of `univariateMeasure μ σ q` with `expPowerMeasure` on `Fin 1`. -/
theorem univariateMeasure_eq_map_fin_one {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) (μ : ℝ) :
    univariateMeasure μ σ q =
      (expPowerMeasure (EuclideanSpace.single (0 : Fin 1) μ)
        ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).map (fun x ↦ x 0) := by
  let e := finOneIso.symm.toHomeomorph.toMeasurableEquiv
  have he : (e : EuclideanSpace ℝ (Fin 1) → ℝ) = finOneIso.symm := rfl
  have hmp : (volume : Measure (EuclideanSpace ℝ (Fin 1))).map e = volume := by
    rw [he]; exact finOneIso.symm.measurePreserving.map_eq
  change univariateMeasure μ σ q =
    (expPowerMeasure (finOneIso μ) ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).map finOneIso.symm
  rw [expPowerMeasure_def, ← he, MeasurableEquiv.map_withDensity, hmp, univariateMeasure_def]
  congr 1; funext x
  have he_symm : e.symm x = finOneIso x := rfl
  rw [expPowerPDF_def, he_symm]
  exact congrArg ENNReal.ofReal (univariateExpPowerPDF_eq_expPowerPDFReal_fin_one hq hσ μ x)

/-- For `0 < q` and `0 < σ`, `univariateMeasure μ σ q` is a probability measure. -/
theorem isProbabilityMeasure_univariateMeasure {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : ℝ) : IsProbabilityMeasure (univariateMeasure μ σ q) where
  measure_univ := by
    rw [univariateMeasure_apply μ σ q MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_univariateExpPowerPDF hq hσ μ)
        (ae_of_all _ fun x ↦ (univariateExpPowerPDF_pos hq hσ μ x).le),
      integral_univariateExpPowerPDF hq hσ μ, ENNReal.ofReal_one]

/-- Product measure representation of `anisoExpPowerMeasure μ σ q` via `Measure.pi`. -/
theorem anisoExpPowerMeasure_eq_map_pi {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 0 < q) {σ : EuclideanSpace ℝ ι} (hσ : ∀ i, 0 < σ i)
    (μ : EuclideanSpace ℝ ι) :
    anisoExpPowerMeasure μ σ q =
      (Measure.pi fun i ↦ univariateMeasure (μ i) (σ i) q).map
        (MeasurableEquiv.toLp 2 (ι → ℝ)) := by
  have : ∀ i, IsProbabilityMeasure (univariateMeasure (μ i) (σ i) q) :=
    fun i ↦ isProbabilityMeasure_univariateMeasure hq (hσ i) (μ i)
  have hpi := TauCeti.pi_withDensity (fun _ : ι ↦ (volume : Measure ℝ))
    (f := fun i x ↦ ENNReal.ofReal (univariateExpPowerPDF (μ i) (σ i) q x))
    (fun i ↦ (measurable_univariateExpPowerPDF (μ i) (σ i) q).ennreal_ofReal)
  change anisoExpPowerMeasure μ σ q =
    (Measure.pi fun i ↦ (volume : Measure ℝ).withDensity
      (fun x ↦ ENNReal.ofReal (univariateExpPowerPDF (μ i) (σ i) q x))).map
      (MeasurableEquiv.toLp 2 (ι → ℝ))
  rw [hpi, MeasurableEquiv.map_withDensity]
  have hvol : (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).map
      (MeasurableEquiv.toLp 2 (ι → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp (ι := ι)).map_eq
  rw [hvol, anisoExpPowerMeasure_def]; congr 1; funext x
  rw [anisoExpPowerPDF_apply, ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ (univariateExpPowerPDF_pos hq (hσ i) (μ i) (x i)).le)]; rfl

/-- For `0 < q` and `∀ i, 0 < σ i`, `anisoExpPowerMeasure μ σ q` is a probability measure. -/
theorem isProbabilityMeasure_anisoExpPowerMeasure {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    {σ : EuclideanSpace ℝ ι} (hσ : ∀ i, 0 < σ i) (μ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (anisoExpPowerMeasure μ σ q) := by
  have : ∀ i, IsProbabilityMeasure (univariateMeasure (μ i) (σ i) q) :=
    fun i ↦ isProbabilityMeasure_univariateMeasure hq (hσ i) (μ i)
  rw [anisoExpPowerMeasure_eq_map_pi hq hσ μ]
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable).mpr inferInstance

private lemma univariateMeasure_map_affine {q m₀ s₀ m₁ s₁ : ℝ} (hq : 0 < q)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    (univariateMeasure m₀ s₀ q).map (fun x ↦ m₁ + (s₁ / s₀) * (x - m₀)) =
      univariateMeasure m₁ s₁ q := by
  let f : ℝ → ℝ := fun x ↦ m₁ + (s₁ / s₀) * (x - m₀)
  let c : ℝ := s₁ / s₀
  let m : EuclideanSpace ℝ (Fin 1) := finOneIso m₁ - c • finOneIso m₀
  have hc : 0 < c := div_pos hs₁ hs₀
  have hcomp : f ∘ finOneIso.symm = finOneIso.symm ∘ fun z ↦ m + c • z := by
    funext z
    simp only [Function.comp_apply, f, m, c]
    change m₁ + (s₁ / s₀) * (z 0 - m₀) =
      (finOneIso m₁ - (s₁ / s₀) • finOneIso m₀ + (s₁ / s₀) • z) 0
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      finOneIso_apply_zero]
    ring
  have hf_meas : Measurable f := by dsimp only [f]; fun_prop
  have hg_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ m + c • z) := by fun_prop
  rw [univariateMeasure_eq_map_fin_one hq hs₀ m₀]
  change ((expPowerMeasure (finOneIso m₀) ((s₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).map
      finOneIso.symm).map f = univariateMeasure m₁ s₁ q
  rw [Measure.map_map hf_meas finOneIso.symm.continuous.measurable, hcomp,
    ← Measure.map_map finOneIso.symm.continuous.measurable hg_meas,
    map_smul_add_isoExpPowerMeasure hq hs₀ hc (finOneIso m₀) m]
  have hm_eq : m + c • finOneIso m₀ = finOneIso m₁ := by simp [m]
  have hc_eq : c * s₀ = s₁ := div_mul_cancel₀ s₁ hs₀.ne'
  rw [hm_eq, hc_eq, univariateMeasure_eq_map_fin_one hq hs₁ m₁]
  rfl

/-- Component-wise affine transport for `anisoExpPowerMeasure`: pushing
`anisoExpPowerMeasure μ₀ σ₀ q` forward by
`x ↦ WithLp.toLp 2 fun i ↦ μ₁ i + (σ₁ i / σ₀ i) * (x i - μ₀ i)` gives
`anisoExpPowerMeasure μ₁ σ₁ q`, and pushing `anisoExpPowerMeasure 0 (WithLp.toLp 2 fun _ ↦ 1) q`
forward by `z ↦ WithLp.toLp 2 fun i ↦ μ₁ i + σ₁ i * z i` gives `anisoExpPowerMeasure μ₁ σ₁ q`. -/
theorem anisoExpPowerMeasure_map_coordAffine {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    (μ₀ : EuclideanSpace ℝ ι) {σ₀ : EuclideanSpace ℝ ι} (hσ₀ : ∀ i, 0 < σ₀ i)
    (μ₁ : EuclideanSpace ℝ ι) {σ₁ : EuclideanSpace ℝ ι} (hσ₁ : ∀ i, 0 < σ₁ i) :
    (anisoExpPowerMeasure μ₀ σ₀ q).map
          (fun x ↦ WithLp.toLp 2 fun i ↦ μ₁ i + (σ₁ i / σ₀ i) * (x i - μ₀ i)) =
        anisoExpPowerMeasure μ₁ σ₁ q ∧
      (anisoExpPowerMeasure 0 (WithLp.toLp 2 fun _ ↦ 1) q).map
          (fun z ↦ WithLp.toLp 2 fun i ↦ μ₁ i + σ₁ i * z i) =
        anisoExpPowerMeasure μ₁ σ₁ q := by
  have hgen : ∀ (m₀ s₀ m₁ s₁ : EuclideanSpace ℝ ι),
      (∀ i, 0 < s₀ i) → (∀ i, 0 < s₁ i) →
      (anisoExpPowerMeasure m₀ s₀ q).map
          (fun x ↦ WithLp.toLp 2 fun i ↦ m₁ i + (s₁ i / s₀ i) * (x i - m₀ i)) =
        anisoExpPowerMeasure m₁ s₁ q := by
    intro m₀ s₀ m₁ s₁ hs₀ hs₁
    have : ∀ i, IsProbabilityMeasure (univariateMeasure (m₀ i) (s₀ i) q) :=
      fun i ↦ isProbabilityMeasure_univariateMeasure hq (hs₀ i) (m₀ i)
    let f : ι → ℝ → ℝ := fun i t ↦ m₁ i + (s₁ i / s₀ i) * (t - m₀ i)
    have hf_meas : ∀ i, Measurable (f i) := fun i ↦ by dsimp only [f]; fun_prop
    have hF_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ f i (x i)) := by
      change Measurable ((MeasurableEquiv.toLp 2 (ι → ℝ)) ∘ fun x : EuclideanSpace ℝ ι ↦
        fun i ↦ f i (x i))
      exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (hf_meas i).comp (PiLp.continuous_apply 2 _ i).measurable)
    have hcomp : (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 fun i ↦ f i (x i)) ∘
        (MeasurableEquiv.toLp 2 (ι → ℝ)) =
        (MeasurableEquiv.toLp 2 (ι → ℝ)) ∘ (fun y : ι → ℝ ↦ fun i ↦ f i (y i)) := by
      funext y; rfl
    have hpi_meas : Measurable (fun y : ι → ℝ ↦ fun i ↦ f i (y i)) :=
      measurable_pi_iff.mpr fun i ↦ (hf_meas i).comp (measurable_pi_apply i)
    rw [anisoExpPowerMeasure_eq_map_pi hq hs₀ m₀,
      Measure.map_map hF_meas (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable, hcomp,
      ← Measure.map_map (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable hpi_meas,
      Measure.pi_map_pi (fun i ↦ (hf_meas i).aemeasurable)]
    simp_rw [show ∀ i, (univariateMeasure (m₀ i) (s₀ i) q).map (f i) =
        univariateMeasure (m₁ i) (s₁ i) q from fun i ↦
      univariateMeasure_map_affine hq (hs₀ i) (hs₁ i)]
    exact (anisoExpPowerMeasure_eq_map_pi hq hs₁ m₁).symm
  refine ⟨hgen μ₀ σ₀ μ₁ σ₁ hσ₀ hσ₁, ?_⟩
  have h1 := hgen 0 (WithLp.toLp 2 fun _ ↦ 1) μ₁ σ₁ (fun _ ↦ zero_lt_one) hσ₁
  simpa using h1

/-- Gaussian specialization (`anisotropic_geodesic.tex:272`): at shape `q = 2` with `∀ i, 0 < σ i`
and `[Nonempty ι]`, `anisoExpPowerMeasure μ σ 2` coincides with the elliptical exponential power
measure `expPowerMeasure μ (Matrix.diagonal fun i ↦ (σ i) ^ 2) 2`. -/
theorem anisoExpPowerMeasure_two_eq_expPowerMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {σ : EuclideanSpace ℝ ι} (hσ : ∀ i, 0 < σ i) (μ : EuclideanSpace ℝ ι) :
    anisoExpPowerMeasure μ σ 2 =
      expPowerMeasure μ (Matrix.diagonal fun i ↦ (σ i) ^ 2) 2 := by
  let Sigma : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (σ i) ^ 2
  have hS : Sigma.PosDef := Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hσ i)
  rw [anisoExpPowerMeasure_def, expPowerMeasure_def]; congr 1; funext x
  rw [expPowerPDF_of_pos two_pos hS, anisoExpPowerPDF_apply]; congr 1
  have hdet : Sigma.det ^ (-(1 : ℝ) / 2) = ∏ i : ι, (σ i)⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_pow Finset.univ 2 (fun i ↦ σ i),
      ← Real.rpow_natCast (∏ i, σ i) 2,
      ← Real.rpow_mul (Finset.prod_pos fun i _ ↦ hσ i).le,
      show (2 : ℕ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one, Finset.prod_inv_distrib]
  have hnormC : expPowerNormConst (Fintype.card ι) 2 =
      ∏ _i : ι, (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
    rw [expPowerNormConst_two Fintype.card_pos, Finset.prod_const, Finset.card_univ,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 : ℝ) / 2)), ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hquad : ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ ((2 : ℝ) / 2) =
      ∑ i : ι, ((x i - μ i) / σ i) ^ 2 := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hinv : Sigma⁻¹ = Matrix.diagonal fun i ↦ ((σ i) ^ 2)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; by_cases hij : i = j
      · subst hij; simp [Sigma, (hσ i).ne']
      · simp [Sigma, hij]
    rw [hinv, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal, PiLp.sub_apply]; field_simp [(hσ i).ne']
  have hexp_sum : Real.exp (- (∑ i : ι, ((x i - μ i) / σ i) ^ 2) / 2) =
      ∏ i : ι, Real.exp (- ((x i - μ i) / σ i) ^ 2 / 2) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  rw [hnormC, hdet, hquad, ← Finset.prod_mul_distrib, hexp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [univariateExpPowerPDF_apply, Real.rpow_two, sq_abs]; congr 1
  rw [Real.rpow_add two_pos, Real.rpow_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    show (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (2 ^ ((1 : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2))⁻¹ by
      rw [← Real.mul_rpow two_pos.le Real.pi_pos.le, neg_div, Real.rpow_neg (by positivity)]]
  have h2pos : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hpipos : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hσne : σ i ≠ 0 := (hσ i).ne'
  field_simp

end ProductDensity

/-! ### Block-Diagonal Fisher Information Metric (`eq:fisher-1d`, `eq:product-metric`) -/

section FisherMetric

/-- Univariate location Fisher constant `2 ^ (-2 / q) * q ^ 2 * (Γ(2 - 1 / q) / Γ(1 / q))`. -/
def anisoFisherLocConst (q : ℝ) : ℝ :=
  2 ^ (-(2 : ℝ) / q) * q ^ 2 * (Real.Gamma (2 - 1 / q) / Real.Gamma (1 / q))
/-- Unapplied definitional expansion of `anisoFisherLocConst`. -/
theorem anisoFisherLocConst_def :
    anisoFisherLocConst = fun q ↦
      2 ^ (-(2 : ℝ) / q) * q ^ 2 * (Real.Gamma (2 - 1 / q) / Real.Gamma (1 / q)) := by rfl
/-- Evaluation of `anisoFisherLocConst`. -/
@[simp] theorem anisoFisherLocConst_apply (q : ℝ) :
    anisoFisherLocConst q =
      2 ^ (-(2 : ℝ) / q) * q ^ 2 * (Real.Gamma (2 - 1 / q) / Real.Gamma (1 / q)) := by rfl

/-- Univariate scale Fisher constant `c_σ = q` (`eq:fisher-1d`). -/
def anisoFisherScaleConst (q : ℝ) : ℝ := q
/-- Unapplied definitional expansion of `anisoFisherScaleConst`. -/
theorem anisoFisherScaleConst_def : anisoFisherScaleConst = fun q ↦ q := by rfl
/-- Evaluation of `anisoFisherScaleConst`. -/
@[simp] theorem anisoFisherScaleConst_apply (q : ℝ) : anisoFisherScaleConst q = q := by rfl

/-- Agreement of `anisoFisherLocConst q` with `ProbabilityTheory.expPowerFisherLocConst 1 q`. -/
theorem anisoFisherLocConst_eq_expPowerFisherLocConst_one (q : ℝ) :
    anisoFisherLocConst q = expPowerFisherLocConst 1 q :=
  (expPowerFisherLocConst_one q).symm

/-- Agreement of `anisoFisherScaleConst q` with `ProbabilityTheory.expPowerFisherScaleConst 1 q`. -/
theorem anisoFisherScaleConst_eq_expPowerFisherScaleConst_one (q : ℝ) :
    anisoFisherScaleConst q = expPowerFisherScaleConst 1 q := by
  rw [anisoFisherScaleConst_apply, expPowerFisherScaleConst_def, Nat.cast_one, mul_one]

/-- Strict positivity of `anisoFisherLocConst q` when `1 / 2 < q`. -/
theorem anisoFisherLocConst_pos {q : ℝ} (hq : 1 / 2 < q) : 0 < anisoFisherLocConst q := by
  rw [anisoFisherLocConst_eq_expPowerFisherLocConst_one]; exact expPowerFisherLocConst_pos_one hq

/-- Strict positivity of `anisoFisherScaleConst q` when `1 / 2 < q`. -/
theorem anisoFisherScaleConst_pos {q : ℝ} (hq : 1 / 2 < q) : 0 < anisoFisherScaleConst q := by
  rw [anisoFisherScaleConst_apply]; linarith

/-- Coordinate-wise location score vector of `anisoExpPowerPDF μ σ q`. -/
def anisoScoreLoc {ι : Type*} (μ σ : EuclideanSpace ℝ ι) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    (q / (2 * σ i)) * (|x i - μ i| / σ i) ^ (q - 1) *
      (if x i = μ i then 1 else (x i - μ i) / |x i - μ i|)
/-- Unapplied definitional expansion of `anisoScoreLoc`. -/
theorem anisoScoreLoc_def {ι : Type*} (μ σ : EuclideanSpace ℝ ι) (q : ℝ) :
    anisoScoreLoc μ σ q = fun x ↦ WithLp.toLp 2 fun i ↦
      (q / (2 * σ i)) * (|x i - μ i| / σ i) ^ (q - 1) *
        (if x i = μ i then 1 else (x i - μ i) / |x i - μ i|) := by rfl
/-- Coordinate evaluation of `anisoScoreLoc`. -/
@[simp] theorem anisoScoreLoc_apply {ι : Type*} (μ σ : EuclideanSpace ℝ ι) (q : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    anisoScoreLoc μ σ q x i =
      (q / (2 * σ i)) * (|x i - μ i| / σ i) ^ (q - 1) *
        (if x i = μ i then 1 else (x i - μ i) / |x i - μ i|) := by rfl

/-- Coordinate-wise scale score vector of `anisoExpPowerPDF μ σ q`. -/
def anisoScoreScale {ι : Type*} (μ σ : EuclideanSpace ℝ ι) (q : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (-1 + (q / 2) * (|x i - μ i| / σ i) ^ q) / σ i
/-- Unapplied definitional expansion of `anisoScoreScale`. -/
theorem anisoScoreScale_def {ι : Type*} (μ σ : EuclideanSpace ℝ ι) (q : ℝ) :
    anisoScoreScale μ σ q = fun x ↦
      WithLp.toLp 2 fun i ↦ (-1 + (q / 2) * (|x i - μ i| / σ i) ^ q) / σ i := by rfl
/-- Coordinate evaluation of `anisoScoreScale`. -/
@[simp] theorem anisoScoreScale_apply {ι : Type*} (μ σ : EuclideanSpace ℝ ι) (q : ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    anisoScoreScale μ σ q x i = (-1 + (q / 2) * (|x i - μ i| / σ i) ^ q) / σ i := by rfl

/-- Product Fisher–Rao Riemannian norm-squared (`eq:product-metric`). -/
def anisoFisherNormSq {ι : Type*} [Fintype ι] (q : ℝ)
    (σ vμ vσ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι,
    (anisoFisherLocConst q * (vμ i) ^ 2 + anisoFisherScaleConst q * (vσ i) ^ 2) / (σ i) ^ 2
/-- Unapplied definitional expansion of `anisoFisherNormSq`. -/
theorem anisoFisherNormSq_def {ι : Type*} [Fintype ι] (q : ℝ) :
    anisoFisherNormSq (ι := ι) q = fun σ vμ vσ ↦ ∑ i : ι,
      (anisoFisherLocConst q * (vμ i) ^ 2 + anisoFisherScaleConst q * (vσ i) ^ 2) / (σ i) ^ 2 := by
  rfl
/-- Evaluation of `anisoFisherNormSq`. -/
@[simp] theorem anisoFisherNormSq_apply {ι : Type*} [Fintype ι] (q : ℝ)
    (σ vμ vσ : EuclideanSpace ℝ ι) :
    anisoFisherNormSq q σ vμ vσ = ∑ i : ι,
      (anisoFisherLocConst q * (vμ i) ^ 2 + anisoFisherScaleConst q * (vσ i) ^ 2) / (σ i) ^ 2 := by
  rfl

/-- Anisotropic variational Fisher–Rao curve energy on `[0, 1]`. -/
def anisoFisherEnergy {ι : Type*} [Fintype ι] (q : ℝ)
    (μ σ : ℝ → EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, anisoFisherNormSq q (σ t) (deriv μ t) (deriv σ t)
/-- Unapplied definitional expansion of `anisoFisherEnergy`. -/
theorem anisoFisherEnergy_def {ι : Type*} [Fintype ι] (q : ℝ) :
    anisoFisherEnergy (ι := ι) q = fun μ σ ↦
      ∫ t in Icc (0 : ℝ) 1, anisoFisherNormSq q (σ t) (deriv μ t) (deriv σ t) := by rfl
/-- Evaluation of `anisoFisherEnergy`. -/
@[simp] theorem anisoFisherEnergy_apply {ι : Type*} [Fintype ι] (q : ℝ)
    (μ σ : ℝ → EuclideanSpace ℝ ι) :
    anisoFisherEnergy q μ σ =
      ∫ t in Icc (0 : ℝ) 1, anisoFisherNormSq q (σ t) (deriv μ t) (deriv σ t) := by rfl

private def unitFinOne : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩

private def coordDirScore (μ σ q a b x : ℝ) : ℝ :=
  a * ((q / (2 * σ)) * (|x - μ| / σ) ^ (q - 1) * (if x = μ then 1 else (x - μ) / |x - μ|)) +
    b * ((-1 + (q / 2) * (|x - μ| / σ) ^ q) / σ)

private lemma coordDirScore_eq_fin_one (μ σ q a b x : ℝ) :
    coordDirScore μ σ q a b x =
      ⟪finOneIso a, expPowerScoreLoc unitFinOne (finOneIso μ) σ q (finOneIso x)⟫ +
        b * expPowerScoreScale 1 (finOneIso μ) σ q (finOneIso x) := by
  have hsub : finOneIso x - finOneIso μ = finOneIso (x - μ) := (map_sub finOneIso x μ).symm
  have hnorm : ‖finOneIso x - finOneIso μ‖ = |x - μ| := by
    rw [hsub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have hdir : (TauCeti.sphereDirection unitFinOne (finOneIso x - finOneIso μ) :
      EuclideanSpace ℝ (Fin 1)) 0 = if x = μ then 1 else (x - μ) / |x - μ| := by
    split_ifs with h
    · subst h; rw [sub_self, TauCeti.sphereDirection_zero]; simp [unitFinOne]
    · have hne : |x - μ| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h)
      have hsm := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (TauCeti.norm_smul_sphereDirection unitFinOne (finOneIso x - finOneIso μ))
      rw [PiLp.smul_apply, smul_eq_mul, hnorm, hsub, finOneIso_apply_zero] at hsm
      rw [hsub]; exact eq_div_of_mul_eq hne (by linarith)
  rw [expPowerScoreLoc_def, expPowerScoreScale_def, hnorm, Nat.cast_one,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul]
  rw [hdir, finOneIso_apply_zero]; dsimp only [coordDirScore]; ring

private lemma measurable_coordDirScore (μ σ q a b : ℝ) :
    Measurable (coordDirScore μ σ q a b) := by
  have heq : coordDirScore μ σ q a b = fun x ↦
      (innerSL ℝ (finOneIso a)) (expPowerScoreLoc unitFinOne (finOneIso μ) σ q (finOneIso x)) +
        b * expPowerScoreScale 1 (finOneIso μ) σ q (finOneIso x) :=
    funext (coordDirScore_eq_fin_one μ σ q a b)
  rw [heq]
  exact ((innerSL ℝ (finOneIso a)).continuous.measurable.comp
    ((measurable_expPowerScoreLoc unitFinOne (finOneIso μ) σ q).comp
      finOneIso.continuous.measurable)).add
    (measurable_const.mul ((measurable_expPowerScoreScale 1 (finOneIso μ) σ q).comp
      finOneIso.continuous.measurable))

private lemma univariateMeasure_eq_map_finOneIso {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) (μ : ℝ) :
    univariateMeasure μ σ q =
      (expPowerMeasure (finOneIso μ) ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q).map
        finOneIso.symm :=
  univariateMeasure_eq_map_fin_one hq hσ μ

private lemma integrable_and_integral_coordDirScore_sq {q σ : ℝ} (hq : 1 / 2 < q) (hσ : 0 < σ)
    (μ a b : ℝ) :
    Integrable (fun x ↦ (coordDirScore μ σ q a b x) ^ 2) (univariateMeasure μ σ q) ∧
      ∫ x, (coordDirScore μ σ q a b x) ^ 2 ∂(univariateMeasure μ σ q) =
        (anisoFisherLocConst q * a ^ 2 + anisoFisherScaleConst q * b ^ 2) / σ ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hqd : 0 < ((Fintype.card (Fin 1) : ℝ) - 2) / q + 2 := by
    rw [Fintype.card_fin, Nat.cast_one,
      show (1 - 2 : ℝ) / q + 2 = (2 * q - 1) / q by field_simp; ring]
    exact div_pos (by linarith) hq0
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
    (⟪finOneIso a, expPowerScoreLoc unitFinOne (finOneIso μ) σ q z⟫ +
      b * expPowerScoreScale (Fintype.card (Fin 1)) (finOneIso μ) σ q z) *
    (⟪finOneIso a, expPowerScoreLoc unitFinOne (finOneIso μ) σ q z⟫ +
      b * expPowerScoreScale (Fintype.card (Fin 1)) (finOneIso μ) σ q z)
  have hF_int_val : ∫ z, F z ∂(expPowerMeasure (finOneIso μ) ((σ ^ 2) • 1) q) =
      (anisoFisherLocConst q * a ^ 2 + anisoFisherScaleConst q * b ^ 2) / σ ^ 2 := by
    rw [integral_directionalScore_mul_eq_expPowerFisherInner unitFinOne (finOneIso μ) hσ hq0 hqd
      (finOneIso a, b) (finOneIso a, b), expPowerFisherInner_def, Fintype.card_fin,
      ← anisoFisherLocConst_eq_expPowerFisherLocConst_one,
      ← anisoFisherScaleConst_eq_expPowerFisherScaleConst_one, LinearIsometryEquiv.inner_map_map]
    simp [sq]
  have hF_int : Integrable F (expPowerMeasure (finOneIso μ) ((σ ^ 2) • 1) q) := by
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have h0 : F = 0 := by funext z; simp [F]
      rw [h0]; exact integrable_zero _ _ _
    · by_contra hni
      have h0 := integral_undef hni; rw [hF_int_val] at h0
      have hμc := anisoFisherLocConst_pos hq
      have hσc := anisoFisherScaleConst_pos hq
      have hnum : 0 < anisoFisherLocConst q * a ^ 2 + anisoFisherScaleConst q * b ^ 2 := by
        rcases not_and_or.mp hab with ha | hb
        · exact add_pos_of_pos_of_nonneg (mul_pos hμc (sq_pos_of_ne_zero ha)) (by positivity)
        · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hσc (sq_pos_of_ne_zero hb))
      exact (div_pos hnum (sq_pos_of_pos hσ)).ne' h0
  have hcomp : (fun z ↦ (coordDirScore μ σ q a b (finOneIso.symm z)) ^ 2) = F := by
    funext z; dsimp only [F]
    rw [Fintype.card_fin, ← sq, coordDirScore_eq_fin_one, finOneIso.apply_symm_apply]
  have hint : Integrable (fun x ↦ (coordDirScore μ σ q a b x) ^ 2) (univariateMeasure μ σ q) := by
    rw [univariateMeasure_eq_map_finOneIso hq0 hσ μ,
      integrable_map_measure ((measurable_coordDirScore μ σ q a b).pow_const 2).aestronglyMeasurable
        finOneIso.symm.continuous.measurable.aemeasurable]
    exact hF_int.congr (.of_forall fun z ↦ (congrFun hcomp z).symm)
  refine ⟨hint, ?_⟩
  rw [univariateMeasure_eq_map_finOneIso hq0 hσ μ,
    integral_map finOneIso.symm.continuous.measurable.aemeasurable
      ((measurable_coordDirScore μ σ q a b).pow_const 2).aestronglyMeasurable,
    hcomp, hF_int_val]

private lemma integrable_coordDirScore {q σ : ℝ} (hq : 1 / 2 < q) (hσ : 0 < σ) (μ a b : ℝ) :
    Integrable (coordDirScore μ σ q a b) (univariateMeasure μ σ q) := by
  have : IsProbabilityMeasure (univariateMeasure μ σ q) :=
    isProbabilityMeasure_univariateMeasure (by linarith) hσ μ
  have hmaj : Integrable (fun x ↦ 1 + (coordDirScore μ σ q a b x) ^ 2)
      (univariateMeasure μ σ q) :=
    (integrable_const 1).add (integrable_and_integral_coordDirScore_sq hq hσ μ a b).1
  exact hmaj.mono' (measurable_coordDirScore μ σ q a b).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|coordDirScore μ σ q a b x| - 1),
        sq_abs (coordDirScore μ σ q a b x)])

private lemma integral_coordDirScore {q σ : ℝ} (hq : 1 / 2 < q) (hσ : 0 < σ) (μ a b : ℝ) :
    ∫ x, coordDirScore μ σ q a b x ∂(univariateMeasure μ σ q) = 0 := by
  have hq0 : 0 < q := by linarith
  have hint := integrable_coordDirScore hq hσ μ a b
  rw [univariateMeasure_eq_map_finOneIso hq0 hσ μ] at hint ⊢
  rw [integral_map finOneIso.symm.continuous.measurable.aemeasurable hint.aestronglyMeasurable]
  have hcongr : (fun z : EuclideanSpace ℝ (Fin 1) ↦ coordDirScore μ σ q a b (finOneIso.symm z)) =
      fun z ↦ ⟪finOneIso a, expPowerScoreLoc unitFinOne (finOneIso μ) σ q z⟫ +
        b * expPowerScoreScale (Fintype.card (Fin 1)) (finOneIso μ) σ q z := by
    funext z; rw [Fintype.card_fin, coordDirScore_eq_fin_one, finOneIso.apply_symm_apply]
  have hint_loc : Integrable (expPowerScoreLoc unitFinOne (finOneIso μ) σ q)
      (expPowerMeasure (finOneIso μ) ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q) := by
    have h0 := integrable_coordDirScore hq hσ μ 1 0
    rw [univariateMeasure_eq_map_finOneIso hq0 hσ μ,
      integrable_map_measure (measurable_coordDirScore μ σ q 1 0).aestronglyMeasurable
        finOneIso.symm.continuous.measurable.aemeasurable] at h0
    refine (finOneIso.toContinuousLinearMap.integrable_comp h0).congr (.of_forall fun z ↦ ?_)
    ext i; fin_cases i
    change finOneIso (coordDirScore μ σ q 1 0 (finOneIso.symm z)) 0 =
      expPowerScoreLoc unitFinOne (finOneIso μ) σ q z 0
    rw [finOneIso_apply_zero, coordDirScore_eq_fin_one, finOneIso.apply_symm_apply, zero_mul,
      add_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp [finOneIso, dotProduct]
  have hint1 : Integrable (fun z ↦
      ⟪finOneIso a, expPowerScoreLoc unitFinOne (finOneIso μ) σ q z⟫)
      (expPowerMeasure (finOneIso μ) ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q) :=
    (innerSL ℝ (finOneIso a)).integrable_comp hint_loc
  have hint2 : Integrable (fun z ↦
      b * expPowerScoreScale (Fintype.card (Fin 1)) (finOneIso μ) σ q z)
      (expPowerMeasure (finOneIso μ) ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q) := by
    have h0 := integrable_coordDirScore hq hσ μ 0 b
    rw [univariateMeasure_eq_map_finOneIso hq0 hσ μ,
      integrable_map_measure (measurable_coordDirScore μ σ q 0 b).aestronglyMeasurable
        finOneIso.symm.continuous.measurable.aemeasurable] at h0
    exact h0.congr (.of_forall fun z ↦ by
      dsimp only [Function.comp_apply]
      rw [coordDirScore_eq_fin_one, finOneIso.apply_symm_apply, map_zero, inner_zero_left,
        zero_add, Fintype.card_fin])
  have hinner : ∫ z, ⟪finOneIso a, expPowerScoreLoc unitFinOne (finOneIso μ) σ q z⟫
      ∂(expPowerMeasure (finOneIso μ) ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) q) = 0 := by
    change ∫ z, (innerSL ℝ (finOneIso a)) (expPowerScoreLoc unitFinOne (finOneIso μ) σ q z) ∂_ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hint_loc,
      integral_expPowerScoreLoc unitFinOne (finOneIso μ) hσ hq0, map_zero]
  rw [hcongr, integral_add hint1 hint2, hinner, zero_add,
    integral_const_mul, integral_expPowerScoreScale (finOneIso μ) hσ hq0, mul_zero]

/-- Under `anisoExpPowerMeasure μ σ q` (`1 / 2 < q`, `∀ i, 0 < σ i`), the joint directional score
variance equals `anisoFisherNormSq q σ vμ vσ` (`eq:fisher-1d`, `eq:product-metric`). -/
theorem integral_anisoScore_sq_eq_anisoFisherNormSq {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 1 / 2 < q) {σ : EuclideanSpace ℝ ι} (hσ : ∀ i, 0 < σ i)
    (μ vμ vσ : EuclideanSpace ℝ ι) :
    ∫ x, (⟪vμ, anisoScoreLoc μ σ q x⟫ + ⟪vσ, anisoScoreScale μ σ q x⟫) ^ 2
        ∂(anisoExpPowerMeasure μ σ q) =
      anisoFisherNormSq q σ vμ vσ := by
  classical
  have hq0 : 0 < q := by linarith
  let ν : ι → Measure ℝ := fun i ↦ univariateMeasure (μ i) (σ i) q
  have hprob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ isProbabilityMeasure_univariateMeasure hq0 (hσ i) (μ i)
  let S : ι → ℝ → ℝ := fun i t ↦ coordDirScore (μ i) (σ i) q (vμ i) (vσ i) t
  have hsum : ∀ x : EuclideanSpace ℝ ι,
      (⟪vμ, anisoScoreLoc μ σ q x⟫ + ⟪vσ, anisoScoreScale μ σ q x⟫) ^ 2 =
        ∑ i : ι, ∑ j : ι, S i (x i) * S j (x j) := fun x ↦ by
    have hl : ⟪vμ, anisoScoreLoc μ σ q x⟫ + ⟪vσ, anisoScoreScale μ σ q x⟫ =
        ∑ i : ι, S i (x i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [anisoScoreLoc_apply, anisoScoreScale_apply, S, coordDirScore]; ring
    rw [hl, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hpair_prod : ∀ {i j : ι}, i ≠ j → ∀ y : ι → ℝ,
      S i (y i) * S j (y j) =
        ∏ k : ι, (if k = i then S i (y k) else if k = j then S j (y k) else 1) := by
    intro i j hij y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then S i (y k) else if k = j then S j (y k) else 1) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
    rw [hrest, mul_one]; simp [hij.symm]
  have hint_pair : ∀ i j : ι,
      Integrable (fun y : ι → ℝ ↦ S i (y i) * S j (y j)) (Measure.pi ν) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simpa [sq] using integrable_comp_eval (μ := ν) (i := i)
        (integrable_and_integral_coordDirScore_sq hq (hσ i) (μ i) (vμ i) (vσ i)).1
    · refine (Integrable.fintype_prod (f := fun k t ↦
          if k = i then S i t else if k = j then S j t else 1) fun k ↦ ?_).congr
          (.of_forall fun y ↦ (hpair_prod hij y).symm)
      split_ifs with hki hkj
      · exact hki ▸ integrable_coordDirScore hq (hσ i) (μ i) (vμ i) (vσ i)
      · exact hkj ▸ integrable_coordDirScore hq (hσ j) (μ j) (vμ j) (vσ j)
      · exact integrable_const 1
  rw [anisoExpPowerMeasure_eq_map_pi hq0 hσ μ]
  have hmeas_sum : Measurable (fun x : EuclideanSpace ℝ ι ↦
      (⟪vμ, anisoScoreLoc μ σ q x⟫ + ⟪vσ, anisoScoreScale μ σ q x⟫) ^ 2) := by
    simp_rw [hsum]
    exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_coordDirScore _ _ _ _ _).comp (PiLp.continuous_apply 2 _ i).measurable).mul
        ((measurable_coordDirScore _ _ _ _ _).comp (PiLp.continuous_apply 2 _ j).measurable)
  rw [integral_map (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable
    hmeas_sum.aestronglyMeasurable]
  have hcongr_pi : (fun y : ι → ℝ ↦
      (⟪vμ, anisoScoreLoc μ σ q (MeasurableEquiv.toLp 2 (ι → ℝ) y)⟫ +
        ⟪vσ, anisoScoreScale μ σ q (MeasurableEquiv.toLp 2 (ι → ℝ) y)⟫) ^ 2) =
      fun y : ι → ℝ ↦ ∑ i : ι, ∑ j : ι, S i (y i) * S j (y j) := funext fun y ↦ hsum _
  rw [hcongr_pi, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j, anisoFisherNormSq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
  have hoff : ∀ j : ι, j ≠ i → ∫ y : ι → ℝ, S i (y i) * S j (y j) ∂(Measure.pi ν) = 0 := by
    intro j hji; simp_rw [hpair_prod hji.symm]
    rw [integral_fintype_prod_eq_prod
      (f := fun k t ↦ if k = i then S i t else if k = j then S j t else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte, S]; exact integral_coordDirScore hq (hσ i) (μ i) (vμ i) (vσ i)
  rw [Finset.sum_eq_single i (fun j _ hji ↦ hoff j hji) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have hdiag : (fun y : ι → ℝ ↦ S i (y i) * S i (y i)) = fun y ↦ (fun t ↦ (S i t) ^ 2) (y i) :=
    funext fun y ↦ (sq _).symm
  rw [hdiag, integral_comp_eval (μ := ν) (i := i) (f := fun t ↦ (S i t) ^ 2)
    ((measurable_coordDirScore _ _ _ _ _).pow_const 2).aestronglyMeasurable]
  exact (integrable_and_integral_coordDirScore_sq hq (hσ i) (μ i) (vμ i) (vσ i)).2

end FisherMetric

end Papers.arxiv_2609_34613

end
end
