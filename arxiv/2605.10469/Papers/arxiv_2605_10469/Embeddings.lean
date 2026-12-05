module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, Adrián Llinares,
   "The norm of the backward shift on $H^4$ is $\sqrt[4]{\varphi}$", arXiv:2605.10469,
   https://arxiv.org/abs/2605.10469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10469.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore

import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
import PaperLib.Analysis.Complex.PolydiskHardy.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Hardy Space Embeddings, Products, and $H^2$ Inner Product Pairing

Embeddings from $H^4(\mathbb{D})$ into $H^2(\mathbb{D})$, pointwise products `mulToHardyTwo`
and squares `sqToHardyTwo`, boundary `Lp` compatibility, and the $L^2(\mathbb{T})$ inner
product `hardyTwoInner` (matching `Arxiv_NormBH4.tex:137`: linear in the first argument and
conjugate-linear in the second).

## Main declarations

* `Papers.«arxiv-2605.10469».toHardyTwo`: bounded inclusion $H^4(\mathbb{D}) \hookrightarrow
  H^2(\mathbb{D})$ with norm `≤ 1` and matching boundary values.
* `Papers.«arxiv-2605.10469».mulToHardyTwo`, `Papers.«arxiv-2605.10469».sqToHardyTwo`: pointwise
  product and square maps `DiskHardySpace 4 → DiskHardySpace 2` with `‖f^2‖_2 = ‖f‖_4^2`.
* `Papers.«arxiv-2605.10469».hardyTwoInner`: $L^2(\mathbb{T})$ inner product pairing on
  `DiskHardySpace 2` (`⟨u, v⟩ = ∫ u · conj v`), with Cauchy–Schwarz equality characterization
  `norm_hardyTwoInner_eq_iff`, adjoint relation `hardyTwoInner_forwardShiftCLM_left`
  (`⟨S u, v⟩ = ⟨u, B v⟩`), and Fourier series expansion `hasSum_hardyTwoInner`.

## Source correspondence

* §1 (p. 2, `Arxiv_NormBH4.tex:73`): adjointness `⟨S u, v⟩ = ⟨u, B v⟩`.
* §2 (pp. 3–5, `Arxiv_NormBH4.tex:124-166`, `Arxiv_NormBH4.tex:203-210`): `H^4`–`H^2` products,
  `‖f^2‖_2 = ‖f‖_4^2`, and $L^2(\mathbb{T})$ inner product identities.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2605_10469

/-! ### $H^4(\mathbb{D}) \hookrightarrow H^2(\mathbb{D})$ Inclusion and Products -/

section Embeddings

private lemma rpow_four_eq_pow_four (x : ℝ) : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
  rw [← Real.rpow_natCast x 4]; norm_num

private lemma rpow_two_eq_sq (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [← Real.rpow_natCast x 2]; norm_num

private lemma radialMean_two_sq_le_radialMean_four (f : DiskHardySpace 4) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (DiskHardySpace.radialMean 2 f r) ^ 2 ≤ DiskHardySpace.radialMean 4 f r := by
  let g : AddCircle (1 : ℝ) → ℝ := fun θ ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ 2
  have hg_cont : Continuous g := by
    have hball : ∀ θ : AddCircle (1 : ℝ), (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hr.2
    exact ((f.continuousOn.comp_continuous
      (continuous_const.mul continuous_circleChar) hball).norm).pow 2
  have hg_int : Integrable g unitCircleMeasure :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2_int : Integrable (fun θ ↦ g θ ^ 2) unitCircleMeasure :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c : ℝ := ∫ θ, g θ ∂unitCircleMeasure
  have hmean2 : DiskHardySpace.radialMean 2 f r = c := by
    rw [DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    exact rpow_two_eq_sq _
  have hmean4 : DiskHardySpace.radialMean 4 f r = ∫ θ, g θ ^ 2 ∂unitCircleMeasure := by
    rw [DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [g]
    rw [rpow_four_eq_pow_four _]; ring
  have hnonneg : 0 ≤ ∫ θ, (g θ - c) ^ 2 ∂unitCircleMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ θ, (g θ - c) ^ 2 ∂unitCircleMeasure =
      (∫ θ, g θ ^ 2 ∂unitCircleMeasure) - c ^ 2 := by
    have h1 : ∫ θ, (g θ - c) ^ 2 ∂unitCircleMeasure =
        ∫ θ, ((g θ ^ 2 - 2 * c * g θ) + c ^ 2) ∂unitCircleMeasure :=
      integral_congr_ae (Eventually.of_forall fun θ ↦ by ring)
    rw [h1, integral_add (f := fun θ ↦ g θ ^ 2 - 2 * c * g θ) (g := fun _ ↦ c ^ 2)
        (hg2_int.sub (hg_int.const_mul (2 * c))) (integrable_const _),
      integral_sub (f := fun θ ↦ g θ ^ 2) (g := fun θ ↦ 2 * c * g θ)
        hg2_int (hg_int.const_mul (2 * c)),
      integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
    change (∫ θ, g θ ^ 2 ∂unitCircleMeasure) - 2 * c * c + c ^ 2 =
      (∫ θ, g θ ^ 2 ∂unitCircleMeasure) - c ^ 2
    ring
  rw [hmean2, hmean4]; linarith

private lemma satisfiesHardyBound_two_of_four (f : DiskHardySpace 4) :
    DiskHardySpace.SatisfiesHardyBound 2 (f : ℂ → ℂ) := by
  refine (DiskHardySpace.satisfiesHardyBound_iff 2 _).mpr ⟨‖f‖ ^ 2, fun r hr ↦ ?_⟩
  have hsq := (radialMean_two_sq_le_radialMean_four f hr).trans
    (DiskHardySpace.radialMean_le_norm_rpow f hr)
  rw [rpow_four_eq_pow_four ‖f‖] at hsq
  have hsq' : (DiskHardySpace.radialMean 2 (f : ℂ → ℂ) r) ^ 2 ≤ (‖f‖ ^ 2) ^ 2 := by
    linarith
  exact le_of_sq_le_sq hsq' (sq_nonneg _)

/-- The canonical continuous linear inclusion `DiskHardySpace 4 →L[ℂ] DiskHardySpace 2`. -/
noncomputable def toHardyTwo : DiskHardySpace 4 →L[ℂ] DiskHardySpace 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskHardySpace.mkOfDifferentiableOn (f : ℂ → ℂ) f.differentiableOn
        (satisfiesHardyBound_two_of_four f)
      map_add' := fun f g ↦ DiskHardySpace.ext fun z hz ↦ by
        simp [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, DiskHardySpace.add_apply]
      map_smul' := fun c f ↦ DiskHardySpace.ext fun z hz ↦ by
        simp [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz, DiskHardySpace.smul_apply] }
    1 fun f ↦ by
      rw [one_mul]
      refine DiskHardySpace.norm_le_of_forall_radialMean_le _ (norm_nonneg f) fun r hr ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcongr : DiskHardySpace.radialMean 2
          (DiskHardySpace.mkOfDifferentiableOn (f : ℂ → ℂ) f.differentiableOn
            (satisfiesHardyBound_two_of_four f)) r = DiskHardySpace.radialMean 2 f r := by
        simp only [DiskHardySpace.radialMean_def]
        refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
        have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]; exact hr.2
        dsimp only
        rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hm]
      rw [hcongr, rpow_two_eq_sq ‖f‖]
      have hsq := (radialMean_two_sq_le_radialMean_four f hr).trans
        (DiskHardySpace.radialMean_le_norm_rpow f hr)
      rw [rpow_four_eq_pow_four ‖f‖] at hsq
      have hsq' : (DiskHardySpace.radialMean 2 (f : ℂ → ℂ) r) ^ 2 ≤ (‖f‖ ^ 2) ^ 2 := by
        linarith
      exact le_of_sq_le_sq hsq' (sq_nonneg _)

@[simp]
theorem toHardyTwo_apply_of_mem (f : DiskHardySpace 4) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    toHardyTwo f z = f z := by
  change DiskHardySpace.mkOfDifferentiableOn (f : ℂ → ℂ) f.differentiableOn
    (satisfiesHardyBound_two_of_four f) z = f z
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem toHardyTwo_apply_of_notMem (f : DiskHardySpace 4) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    toHardyTwo f z = 0 := by
  change DiskHardySpace.mkOfDifferentiableOn (f : ℂ → ℂ) f.differentiableOn
    (satisfiesHardyBound_two_of_four f) z = 0
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

@[simp]
theorem toHardyTwo_apply (f : DiskHardySpace 4) (z : ℂ) : toHardyTwo f z = f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact toHardyTwo_apply_of_mem f hz
  · rw [toHardyTwo_apply_of_notMem f hz, f.eq_zero_of_notMem hz]

theorem norm_toHardyTwo_le (f : DiskHardySpace 4) : ‖toHardyTwo f‖ ≤ ‖f‖ := by
  have h : ‖toHardyTwo‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖toHardyTwo f‖ ≤ ‖toHardyTwo‖ * ‖f‖ := toHardyTwo.le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h (norm_nonneg f)
    _ = ‖f‖ := one_mul _

theorem norm_toHardyTwo_sq_le (f : DiskHardySpace 4) : ‖toHardyTwo f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_toHardyTwo_le f) 2

@[simp]
theorem toHardyTwo_monomial (n : ℕ) :
    toHardyTwo (DiskHardySpace.monomial 4 n) = DiskHardySpace.monomial 2 n := by
  ext z hz
  rw [toHardyTwo_apply_of_mem _ hz, DiskHardySpace.monomial_apply_of_mem n hz,
    DiskHardySpace.monomial_apply_of_mem n hz]

theorem toHardyTwo_forwardShiftCLM (f : DiskHardySpace 4) :
    toHardyTwo (forwardShiftCLM 4 f) = forwardShiftCLM 2 (toHardyTwo f) := by
  ext z hz
  rw [toHardyTwo_apply_of_mem _ hz, forwardShiftCLM_apply_of_mem _ hz,
    forwardShiftCLM_apply_of_mem _ hz, toHardyTwo_apply_of_mem _ hz]

theorem toHardyTwo_backwardShiftCLM (f : DiskHardySpace 4) :
    toHardyTwo (backwardShiftCLM 4 f) = backwardShiftCLM 2 (toHardyTwo f) := by
  ext z hz
  rw [toHardyTwo_apply_of_mem _ hz, backwardShiftCLM_apply_of_mem _ hz,
    backwardShiftCLM_apply_of_mem _ hz]
  by_cases hz0 : z = 0
  · subst hz0
    simp only [Complex.backwardShift_zero]
    have hfun : (⇑(toHardyTwo f) : ℂ → ℂ) = ⇑f := funext (toHardyTwo_apply f)
    rw [hfun]
  · simp only [Complex.backwardShift_of_ne_zero _ hz0, toHardyTwo_apply]

theorem boundaryLp_toHardyTwo_ae_eq (f : DiskHardySpace 4) :
    (DiskHardySpace.boundaryLp 2 (toHardyTwo f) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] (DiskHardySpace.boundaryLp 4 f : AddCircle (1 : ℝ) → ℂ) := by
  filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp 2 (toHardyTwo f),
    DiskHardySpace.radialLimit_ae_eq_boundaryLp 4 f] with θ h2 h4
  rw [← h2, ← h4, DiskHardySpace.radialLimit_apply, DiskHardySpace.radialLimit_apply]
  congr 1; ext r; exact toHardyTwo_apply f _

theorem toHardyTwo_injective : Function.Injective toHardyTwo := by
  intro f g hfg
  ext z hz
  rw [← toHardyTwo_apply_of_mem f hz, ← toHardyTwo_apply_of_mem g hz, hfg]

private lemma integrable_norm_four_slice (f : DiskHardySpace 4) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ))
      unitCircleMeasure := by
  have hball : ∀ θ : AddCircle (1 : ℝ), (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]; exact hr.2
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖f ((r : ℂ) * circleChar θ)‖ ^ (4 : ℕ) :=
    ((f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
      hball).norm).pow 4
  simpa [rpow_four_eq_pow_four] using
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma satisfiesHardyBound_mul_four (f g : DiskHardySpace 4) :
    DiskHardySpace.SatisfiesHardyBound 2 (fun z : ℂ ↦ f z * g z) := by
  refine (DiskHardySpace.satisfiesHardyBound_iff 2 _).mpr
    ⟨(‖f‖ ^ 4 + ‖g‖ ^ 4) / 2, fun r hr ↦ ?_⟩
  rw [DiskHardySpace.radialMean_def]
  have hle : ∀ θ : AddCircle (1 : ℝ),
      ‖f ((r : ℂ) * circleChar θ) * g ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ≤
        (‖f ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ) +
          ‖g ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ)) / 2 := fun θ ↦ by
    rw [norm_mul, rpow_two_eq_sq, rpow_four_eq_pow_four, rpow_four_eq_pow_four]
    nlinarith [two_mul_le_add_sq (‖f ((r : ℂ) * circleChar θ)‖ ^ 2)
      (‖g ((r : ℂ) * circleChar θ)‖ ^ 2)]
  have hball : ∀ θ : AddCircle (1 : ℝ), (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]; exact hr.2
  have hf_int := integrable_norm_four_slice f hr
  have hg_int := integrable_norm_four_slice g hr
  have hmul_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖f ((r : ℂ) * circleChar θ) * g ((r : ℂ) * circleChar θ)‖ ^ (2 : ℕ) :=
    (((f.continuousOn.mul g.continuousOn).comp_continuous
      (continuous_const.mul continuous_circleChar) hball).norm).pow 2
  have hmul_int : Integrable (fun θ ↦
      ‖f ((r : ℂ) * circleChar θ) * g ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ)) unitCircleMeasure := by
    simpa [rpow_two_eq_sq] using
      hmul_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ θ, ‖f ((r : ℂ) * circleChar θ) * g ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ)
        ∂unitCircleMeasure
      ≤ ∫ θ, (‖f ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ) +
          ‖g ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ)) / 2 ∂unitCircleMeasure :=
        integral_mono hmul_int ((hf_int.add hg_int).div_const 2) hle
    _ = (DiskHardySpace.radialMean 4 f r + DiskHardySpace.radialMean 4 g r) / 2 := by
        rw [integral_div, integral_add hf_int hg_int, DiskHardySpace.radialMean_def,
          DiskHardySpace.radialMean_def]
    _ ≤ (‖f‖ ^ (4 : ℝ) + ‖g‖ ^ (4 : ℝ)) / 2 := by
        linarith [DiskHardySpace.radialMean_le_norm_rpow f hr,
          DiskHardySpace.radialMean_le_norm_rpow g hr]
    _ = (‖f‖ ^ 4 + ‖g‖ ^ 4) / 2 := by
        rw [rpow_four_eq_pow_four ‖f‖, rpow_four_eq_pow_four ‖g‖]

/-- Pointwise product of two `H^4(𝔻)` functions as an element of `H^2(𝔻)`. -/
noncomputable def mulToHardyTwo (f g : DiskHardySpace 4) : DiskHardySpace 2 :=
  DiskHardySpace.mkOfDifferentiableOn (fun z : ℂ ↦ f z * g z)
    (f.differentiableOn.mul g.differentiableOn) (satisfiesHardyBound_mul_four f g)

@[simp]
theorem mulToHardyTwo_apply_of_mem (f g : DiskHardySpace 4) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mulToHardyTwo f g z = f z * g z := by
  change DiskHardySpace.mkOfDifferentiableOn (fun w : ℂ ↦ f w * g w)
    (f.differentiableOn.mul g.differentiableOn) (satisfiesHardyBound_mul_four f g) z = f z * g z
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem mulToHardyTwo_apply_of_notMem (f g : DiskHardySpace 4) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mulToHardyTwo f g z = 0 := by
  change DiskHardySpace.mkOfDifferentiableOn (fun w : ℂ ↦ f w * g w)
    (f.differentiableOn.mul g.differentiableOn) (satisfiesHardyBound_mul_four f g) z = 0
  exact DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

@[simp]
theorem mulToHardyTwo_apply (f g : DiskHardySpace 4) (z : ℂ) :
    mulToHardyTwo f g z = f z * g z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact mulToHardyTwo_apply_of_mem f g hz
  · rw [mulToHardyTwo_apply_of_notMem f g hz, f.eq_zero_of_notMem hz, zero_mul]

theorem mulToHardyTwo_comm (f g : DiskHardySpace 4) :
    mulToHardyTwo f g = mulToHardyTwo g f := by
  ext z hz; simp [mul_comm]

theorem mulToHardyTwo_add_left (f₁ f₂ g : DiskHardySpace 4) :
    mulToHardyTwo (f₁ + f₂) g = mulToHardyTwo f₁ g + mulToHardyTwo f₂ g := by
  ext z hz; simp [DiskHardySpace.add_apply, add_mul]

theorem mulToHardyTwo_add_right (f g₁ g₂ : DiskHardySpace 4) :
    mulToHardyTwo f (g₁ + g₂) = mulToHardyTwo f g₁ + mulToHardyTwo f g₂ := by
  ext z hz; simp [DiskHardySpace.add_apply, mul_add]

theorem mulToHardyTwo_smul_left (c : ℂ) (f g : DiskHardySpace 4) :
    mulToHardyTwo (c • f) g = c • mulToHardyTwo f g := by
  ext z hz; simp [DiskHardySpace.smul_apply, mul_assoc]

theorem mulToHardyTwo_smul_right (c : ℂ) (f g : DiskHardySpace 4) :
    mulToHardyTwo f (c • g) = c • mulToHardyTwo f g := by
  ext z hz; simp [DiskHardySpace.smul_apply]; ring

@[simp]
theorem mulToHardyTwo_monomial_zero_right (f : DiskHardySpace 4) :
    mulToHardyTwo f (DiskHardySpace.monomial 4 0) = toHardyTwo f := by
  ext z hz; simp [DiskHardySpace.monomial_apply_of_mem 0 hz]

@[simp]
theorem mulToHardyTwo_monomial_zero_left (f : DiskHardySpace 4) :
    mulToHardyTwo (DiskHardySpace.monomial 4 0) f = toHardyTwo f := by
  rw [mulToHardyTwo_comm, mulToHardyTwo_monomial_zero_right]

@[simp]
theorem mulToHardyTwo_zero_left (g : DiskHardySpace 4) : mulToHardyTwo 0 g = 0 := by
  ext z hz; simp [DiskHardySpace.zero_apply]

@[simp]
theorem mulToHardyTwo_zero_right (f : DiskHardySpace 4) : mulToHardyTwo f 0 = 0 := by
  ext z hz; simp [DiskHardySpace.zero_apply]

theorem norm_mulToHardyTwo_le (f g : DiskHardySpace 4) :
    ‖mulToHardyTwo f g‖ ≤ ‖f‖ * ‖g‖ := by
  by_cases hf : f = 0
  · subst hf; simp
  by_cases hg : g = 0
  · subst hg; simp
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  refine DiskHardySpace.norm_le_of_forall_radialMean_le _ (mul_nonneg hf_pos.le hg_pos.le)
    fun r hr ↦ ?_
  let sf : DiskHardySpace 4 := (‖f‖⁻¹ : ℂ) • f
  let sg : DiskHardySpace 4 := (‖g‖⁻¹ : ℂ) • g
  have h1 : ‖sf‖ = 1 := by
    dsimp only [sf]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf_pos.le,
      inv_mul_cancel₀ hf_pos.ne']
  have h2 : ‖sg‖ = 1 := by
    dsimp only [sg]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hg_pos.le,
      inv_mul_cancel₀ hg_pos.ne']
  have hmean_sc : DiskHardySpace.radialMean 2 (mulToHardyTwo sf sg) r ≤ 1 := by
    rw [DiskHardySpace.radialMean_def]
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        ‖mulToHardyTwo sf sg ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ≤
          (‖sf ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ) +
            ‖sg ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ)) / 2 := fun θ ↦ by
      rw [mulToHardyTwo_apply, norm_mul, rpow_two_eq_sq, rpow_four_eq_pow_four,
        rpow_four_eq_pow_four]
      nlinarith [two_mul_le_add_sq (‖sf ((r : ℂ) * circleChar θ)‖ ^ 2)
        (‖sg ((r : ℂ) * circleChar θ)‖ ^ 2)]
    have hball : ∀ θ : AddCircle (1 : ℝ), (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hr.2
    have hm_cont : Continuous fun θ : AddCircle (1 : ℝ) ↦
        ‖mulToHardyTwo sf sg ((r : ℂ) * circleChar θ)‖ ^ (2 : ℕ) :=
      (((mulToHardyTwo sf sg).continuousOn.comp_continuous
        (continuous_const.mul continuous_circleChar) hball).norm).pow 2
    have hm_int : Integrable (fun θ ↦
        ‖mulToHardyTwo sf sg ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ)) unitCircleMeasure := by
      simpa [rpow_two_eq_sq] using
        hm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf_int := integrable_norm_four_slice sf hr
    have hg_int := integrable_norm_four_slice sg hr
    have hint1 := DiskHardySpace.radialMean_le_norm_rpow sf hr
    have hint2 := DiskHardySpace.radialMean_le_norm_rpow sg hr
    rw [h1, Real.one_rpow] at hint1
    rw [h2, Real.one_rpow] at hint2
    calc ∫ θ, ‖mulToHardyTwo sf sg ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂unitCircleMeasure
        ≤ ∫ θ, (‖sf ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ) +
            ‖sg ((r : ℂ) * circleChar θ)‖ ^ (4 : ℝ)) / 2 ∂unitCircleMeasure :=
          integral_mono hm_int ((hf_int.add hg_int).div_const 2) hpt
      _ = (DiskHardySpace.radialMean 4 sf r + DiskHardySpace.radialMean 4 sg r) / 2 := by
          rw [integral_div, integral_add hf_int hg_int, DiskHardySpace.radialMean_def,
            DiskHardySpace.radialMean_def]
      _ ≤ (1 + 1) / 2 := by linarith
      _ = 1 := by norm_num
  have hm_eq : DiskHardySpace.radialMean 2 (mulToHardyTwo f g) r =
      (‖f‖ * ‖g‖) ^ (2 : ℝ) * DiskHardySpace.radialMean 2 (mulToHardyTwo sf sg) r := by
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [sf, sg]
    rw [mulToHardyTwo_smul_left, mulToHardyTwo_smul_right, smul_smul, DiskHardySpace.smul_apply,
      norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), rpow_two_eq_sq,
      rpow_two_eq_sq, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hf_pos.le, Real.norm_of_nonneg hg_pos.le]
    simp only [rpow_two_eq_sq, mul_pow, inv_pow]
    field_simp [hf_pos.ne', hg_pos.ne']
  rw [hm_eq]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (mul_nonneg hf_pos.le hg_pos.le) 2) hmean_sc

theorem boundaryLp_mulToHardyTwo_ae_eq (f g : DiskHardySpace 4) :
    (DiskHardySpace.boundaryLp 2 (mulToHardyTwo f g) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun θ ↦
        (DiskHardySpace.boundaryLp 4 f : AddCircle (1 : ℝ) → ℂ) θ *
          (DiskHardySpace.boundaryLp 4 g : AddCircle (1 : ℝ) → ℂ) θ := by
  filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp 2 (mulToHardyTwo f g),
    DiskHardySpace.radialLimit_ae_eq_boundaryLp 4 f,
    DiskHardySpace.radialLimit_ae_eq_boundaryLp 4 g,
    DiskHardySpace.ae_tendsto_radialLimit (mulToHardyTwo f g),
    DiskHardySpace.ae_tendsto_radialLimit f,
    DiskHardySpace.ae_tendsto_radialLimit g] with θ hm hf hg hlimm hlimf hlimg
  rw [← hm, ← hf, ← hg]
  have hcongr : (fun r : ℝ ↦ mulToHardyTwo f g ((r : ℂ) * circleChar θ)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ f ((r : ℂ) * circleChar θ) * g ((r : ℂ) * circleChar θ) :=
    Eventually.of_forall fun r ↦ mulToHardyTwo_apply f g _
  exact tendsto_nhds_unique (hlimm.congr' hcongr) (hlimf.mul hlimg)

/-- The square map `f ↦ f^2` from `DiskHardySpace 4` to `DiskHardySpace 2`. -/
noncomputable def sqToHardyTwo (f : DiskHardySpace 4) : DiskHardySpace 2 :=
  mulToHardyTwo f f

@[simp]
theorem sqToHardyTwo_apply_of_mem (f : DiskHardySpace 4) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    sqToHardyTwo f z = f z ^ 2 := by
  rw [sqToHardyTwo, mulToHardyTwo_apply_of_mem f f hz, sq]

@[simp]
theorem sqToHardyTwo_apply (f : DiskHardySpace 4) (z : ℂ) :
    sqToHardyTwo f z = f z ^ 2 := by
  rw [sqToHardyTwo, mulToHardyTwo_apply, sq]

@[simp]
theorem sqToHardyTwo_zero : sqToHardyTwo 0 = 0 :=
  mulToHardyTwo_zero_left 0

@[simp]
theorem sqToHardyTwo_monomial_zero :
    sqToHardyTwo (DiskHardySpace.monomial 4 0) = DiskHardySpace.monomial 2 0 := by
  rw [sqToHardyTwo, mulToHardyTwo_monomial_zero_right, toHardyTwo_monomial]

theorem sqToHardyTwo_smul (c : ℂ) (f : DiskHardySpace 4) :
    sqToHardyTwo (c • f) = (c ^ 2) • sqToHardyTwo f := by
  rw [sqToHardyTwo, mulToHardyTwo_smul_left, mulToHardyTwo_smul_right, smul_smul, sq,
    sqToHardyTwo]

theorem sqToHardyTwo_sub (f g : DiskHardySpace 4) :
    sqToHardyTwo (f - g) =
      sqToHardyTwo f - (2 : ℂ) • mulToHardyTwo f g + sqToHardyTwo g := by
  ext z hz
  simp only [sqToHardyTwo_apply_of_mem _ hz, DiskHardySpace.add_apply, DiskHardySpace.sub_apply,
    DiskHardySpace.smul_apply, mulToHardyTwo_apply_of_mem _ _ hz]
  ring

theorem sqToHardyTwo_add (f g : DiskHardySpace 4) :
    sqToHardyTwo (f + g) =
      sqToHardyTwo f + (2 : ℂ) • mulToHardyTwo f g + sqToHardyTwo g := by
  ext z hz
  simp only [sqToHardyTwo_apply_of_mem _ hz, DiskHardySpace.add_apply,
    DiskHardySpace.smul_apply, mulToHardyTwo_apply_of_mem _ _ hz]
  ring

theorem norm_sqToHardyTwo (f : DiskHardySpace 4) : ‖sqToHardyTwo f‖ = ‖f‖ ^ 2 := by
  have h1 : Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean 2 (sqToHardyTwo f) r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖sqToHardyTwo f‖ ^ (2 : ℝ))) :=
    DiskHardySpace.tendsto_radialMean (sqToHardyTwo f)
  have h2 : Tendsto (fun r : ℝ ↦ DiskHardySpace.radialMean 4 f r)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ (4 : ℝ))) :=
    DiskHardySpace.tendsto_radialMean f
  have hcongr : (fun r : ℝ ↦ DiskHardySpace.radialMean 2 (sqToHardyTwo f) r) =
      fun r : ℝ ↦ DiskHardySpace.radialMean 4 f r := funext fun r ↦ by
    rw [DiskHardySpace.radialMean_def, DiskHardySpace.radialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [sqToHardyTwo_apply, norm_pow, rpow_two_eq_sq, rpow_four_eq_pow_four]; ring
  rw [hcongr] at h1
  have hpow : ‖sqToHardyTwo f‖ ^ (2 : ℝ) = ‖f‖ ^ (4 : ℝ) := tendsto_nhds_unique h1 h2
  rw [rpow_two_eq_sq, rpow_four_eq_pow_four] at hpow
  nlinarith [norm_nonneg (sqToHardyTwo f), sq_nonneg ‖f‖]

theorem norm_sqToHardyTwo_sq (f : DiskHardySpace 4) : ‖sqToHardyTwo f‖ ^ 2 = ‖f‖ ^ 4 := by
  rw [norm_sqToHardyTwo]; ring

theorem boundaryLp_sqToHardyTwo_ae_eq (f : DiskHardySpace 4) :
    (DiskHardySpace.boundaryLp 2 (sqToHardyTwo f) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun θ ↦
        (DiskHardySpace.boundaryLp 4 f : AddCircle (1 : ℝ) → ℂ) θ ^ 2 := by
  filter_upwards [boundaryLp_mulToHardyTwo_ae_eq f f] with θ hθ
  simpa [sqToHardyTwo, sq] using hθ

end Embeddings

/-! ### $L^2(\mathbb{T})$ Inner Product Pairing on $H^2(\mathbb{D})$ -/

section InnerProduct

private lemma ofReal_two_eq_two : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num

private lemma memLp_toL2 (u : DiskHardySpace 2) :
    MemLp (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) 2 unitCircleMeasure := by
  simpa [ofReal_two_eq_two] using Lp.memLp (DiskHardySpace.boundaryLp 2 u)

private noncomputable def toL2 (u : DiskHardySpace 2) : Lp ℂ 2 unitCircleMeasure :=
  (memLp_toL2 u).toLp (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ)

private lemma toL2_ae_eq (u : DiskHardySpace 2) :
    (toL2 u : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) :=
  (memLp_toL2 u).coeFn_toLp

private lemma toL2_add (u v : DiskHardySpace 2) : toL2 (u + v) = toL2 u + toL2 v := by
  refine Lp.ext ?_
  filter_upwards [toL2_ae_eq (u + v), toL2_ae_eq u, toL2_ae_eq v,
    Lp.coeFn_add (toL2 u) (toL2 v),
    Lp.coeFn_add (DiskHardySpace.boundaryLp 2 u) (DiskHardySpace.boundaryLp 2 v)]
    with θ huv hu hv ha1 ha2
  rw [ha1, Pi.add_apply, hu, hv, huv, map_add, ha2, Pi.add_apply]

private lemma toL2_smul (c : ℂ) (u : DiskHardySpace 2) : toL2 (c • u) = c • toL2 u := by
  refine Lp.ext ?_
  filter_upwards [toL2_ae_eq (c • u), toL2_ae_eq u,
    Lp.coeFn_smul c (toL2 u), Lp.coeFn_smul c (DiskHardySpace.boundaryLp 2 u)]
    with θ hcu hu hs1 hs2
  rw [hs1, Pi.smul_apply, hu, hcu, map_smul, hs2, Pi.smul_apply]

private lemma toL2_zero : toL2 0 = 0 := by
  simpa using toL2_smul 0 0

private lemma toL2_sub (u v : DiskHardySpace 2) : toL2 (u - v) = toL2 u - toL2 v := by
  rw [sub_eq_add_neg, toL2_add, show toL2 (-v) = -toL2 v by simpa using toL2_smul (-1) v,
    ← sub_eq_add_neg]

private lemma norm_toL2 (u : DiskHardySpace 2) : ‖toL2 u‖ = ‖u‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (toL2_ae_eq u), ← ofReal_two_eq_two, ← Lp.norm_def,
    (DiskHardySpace.boundaryLp 2).norm_map]

private lemma toL2_injective : Function.Injective toL2 := by
  intro u v huv
  have h1 : (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) := by
    filter_upwards [toL2_ae_eq u, toL2_ae_eq v] with θ hu hv
    rw [← hu, ← hv, huv]
  exact (DiskHardySpace.boundaryLp 2).injective (Lp.ext h1)

/-- The $L^2(\mathbb{T})$ inner product pairing on `DiskHardySpace 2`, matching the paper
convention (`Arxiv_NormBH4.tex:137`: linear in the first argument, conjugate-linear in the
second). -/
@[expose] noncomputable def hardyTwoInner (u v : DiskHardySpace 2) : ℂ :=
  ∫ θ, (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) θ *
    star ((DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) θ) ∂unitCircleMeasure

theorem hardyTwoInner_def (u v : DiskHardySpace 2) :
    hardyTwoInner u v = ∫ θ, (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) θ *
      star ((DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) θ) ∂unitCircleMeasure := rfl

private lemma hardyTwoInner_eq_inner_toL2 (u v : DiskHardySpace 2) :
    hardyTwoInner u v = ⟪toL2 v, toL2 u⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, hardyTwoInner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae_eq u, toL2_ae_eq v] with θ hu hv
  rw [hu, hv, RCLike.inner_apply, ← Complex.star_def, mul_comm]

theorem hardyTwoInner_conj_symm (u v : DiskHardySpace 2) :
    star (hardyTwoInner u v) = hardyTwoInner v u := by
  rw [hardyTwoInner_eq_inner_toL2, hardyTwoInner_eq_inner_toL2, Complex.star_def,
    inner_conj_symm]

@[simp]
theorem hardyTwoInner_zero_left (v : DiskHardySpace 2) : hardyTwoInner 0 v = 0 := by
  simp [hardyTwoInner_def]

@[simp]
theorem hardyTwoInner_zero_right (u : DiskHardySpace 2) : hardyTwoInner u 0 = 0 := by
  simp [hardyTwoInner_def]

theorem hardyTwoInner_add_left (u₁ u₂ v : DiskHardySpace 2) :
    hardyTwoInner (u₁ + u₂) v = hardyTwoInner u₁ v + hardyTwoInner u₂ v := by
  rw [hardyTwoInner_eq_inner_toL2, toL2_add, inner_add_right,
    ← hardyTwoInner_eq_inner_toL2, ← hardyTwoInner_eq_inner_toL2]

theorem hardyTwoInner_neg_left (u v : DiskHardySpace 2) :
    hardyTwoInner (-u) v = -hardyTwoInner u v := by
  rw [hardyTwoInner_eq_inner_toL2, show toL2 (-u) = -toL2 u by simpa using toL2_smul (-1) u,
    inner_neg_right, ← hardyTwoInner_eq_inner_toL2]

theorem hardyTwoInner_sub_left (u₁ u₂ v : DiskHardySpace 2) :
    hardyTwoInner (u₁ - u₂) v = hardyTwoInner u₁ v - hardyTwoInner u₂ v := by
  rw [sub_eq_add_neg, hardyTwoInner_add_left, hardyTwoInner_neg_left, ← sub_eq_add_neg]

theorem hardyTwoInner_smul_left (c : ℂ) (u v : DiskHardySpace 2) :
    hardyTwoInner (c • u) v = c * hardyTwoInner u v := by
  rw [hardyTwoInner_eq_inner_toL2, toL2_smul, inner_smul_right,
    ← hardyTwoInner_eq_inner_toL2]

theorem hardyTwoInner_add_right (u v₁ v₂ : DiskHardySpace 2) :
    hardyTwoInner u (v₁ + v₂) = hardyTwoInner u v₁ + hardyTwoInner u v₂ := by
  rw [hardyTwoInner_eq_inner_toL2, toL2_add, inner_add_left,
    ← hardyTwoInner_eq_inner_toL2, ← hardyTwoInner_eq_inner_toL2]

theorem hardyTwoInner_neg_right (u v : DiskHardySpace 2) :
    hardyTwoInner u (-v) = -hardyTwoInner u v := by
  rw [← hardyTwoInner_conj_symm, hardyTwoInner_neg_left, star_neg, hardyTwoInner_conj_symm]

theorem hardyTwoInner_sub_right (u v₁ v₂ : DiskHardySpace 2) :
    hardyTwoInner u (v₁ - v₂) = hardyTwoInner u v₁ - hardyTwoInner u v₂ := by
  rw [← hardyTwoInner_conj_symm, hardyTwoInner_sub_left, star_sub, hardyTwoInner_conj_symm,
    hardyTwoInner_conj_symm]

theorem hardyTwoInner_smul_right (c : ℂ) (u v : DiskHardySpace 2) :
    hardyTwoInner u (c • v) = star c * hardyTwoInner u v := by
  rw [hardyTwoInner_eq_inner_toL2, toL2_smul, inner_smul_left,
    ← hardyTwoInner_eq_inner_toL2, ← Complex.star_def]

@[simp]
theorem hardyTwoInner_self (u : DiskHardySpace 2) :
    hardyTwoInner u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [hardyTwoInner_eq_inner_toL2, inner_self_eq_norm_sq_to_K, norm_toL2]
  push_cast; rfl

theorem norm_hardyTwoInner_le (u v : DiskHardySpace 2) :
    ‖hardyTwoInner u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [hardyTwoInner_eq_inner_toL2, ← norm_toL2 u, ← norm_toL2 v, mul_comm ‖toL2 u‖]
  exact norm_inner_le_norm (toL2 v) (toL2 u)

theorem norm_hardyTwoInner_eq_iff {u v : DiskHardySpace 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖hardyTwoInner u v‖ = ‖u‖ * ‖v‖ ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c • v := by
  have hu2 : toL2 u ≠ 0 := fun h ↦ hu (toL2_injective (by rw [h, toL2_zero]))
  have hv2 : toL2 v ≠ 0 := fun h ↦ hv (toL2_injective (by rw [h, toL2_zero]))
  rw [hardyTwoInner_eq_inner_toL2, ← norm_toL2 u, ← norm_toL2 v, mul_comm ‖toL2 u‖,
    norm_inner_eq_norm_iff hv2 hu2]
  constructor
  · rintro ⟨c, hc, hce⟩
    exact ⟨c, hc, toL2_injective (by rw [toL2_smul, hce])⟩
  · rintro ⟨c, hc, hce⟩
    exact ⟨c, hc, by rw [← toL2_smul, hce]⟩

@[simp]
theorem hardyTwoInner_monomial_zero_right (u : DiskHardySpace 2) :
    hardyTwoInner u (DiskHardySpace.monomial 2 0) = u 0 := by
  have h1 : (DiskHardySpace.boundaryLp 2 (DiskHardySpace.monomial 2 0) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[unitCircleMeasure] fun _ ↦ (1 : ℂ) := by
    filter_upwards [DiskHardySpace.radialLimit_ae_eq_boundaryLp 2 (DiskHardySpace.monomial 2 0)]
      with θ hθ
    rw [← hθ, DiskHardySpace.radialLimit_eq_of_tendsto (L := 1)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hm : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]; exact hr.2
    rw [DiskHardySpace.monomial_apply_of_mem 0 hm, pow_zero]
  rw [hardyTwoInner_def]
  have heq : ∫ θ, (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) θ *
      star ((DiskHardySpace.boundaryLp 2 (DiskHardySpace.monomial 2 0) :
        AddCircle (1 : ℝ) → ℂ) θ) ∂unitCircleMeasure =
      ∫ θ, (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) θ *
        star ((fourier (T := 1) ((0 : ℕ) : ℤ) θ : ℂ)) ∂unitCircleMeasure :=
    integral_congr_ae (h1.mono fun θ hθ ↦ by simp [hθ])
  rw [heq, DiskHardySpace.integral_boundaryLp_mul_star_fourier 2 0 u,
    DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv]
  simp

@[simp]
theorem hardyTwoInner_monomial_zero_left (u : DiskHardySpace 2) :
    hardyTwoInner (DiskHardySpace.monomial 2 0) u = star (u 0) := by
  rw [← hardyTwoInner_conj_symm, hardyTwoInner_monomial_zero_right]

@[simp]
theorem hardyTwoInner_forwardShiftCLM (u v : DiskHardySpace 2) :
    hardyTwoInner (forwardShiftCLM 2 u) (forwardShiftCLM 2 v) = hardyTwoInner u v := by
  rw [hardyTwoInner_def, hardyTwoInner_def]
  refine integral_congr_ae ?_
  filter_upwards [boundaryLp_forwardShiftCLM_ae_eq 2 u,
    boundaryLp_forwardShiftCLM_ae_eq 2 v] with θ hu hv
  rw [hu, hv, star_mul']
  have hunit : circleChar θ * star (circleChar θ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleChar,
      one_pow, Complex.ofReal_one]
  calc (circleChar θ * (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) θ) *
        (star (circleChar θ) * star ((DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) θ))
      = (circleChar θ * star (circleChar θ)) *
          ((DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) θ *
            star ((DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) θ)) := by ring
    _ = (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) θ *
          star ((DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) θ) := by
        rw [hunit, one_mul]

/-- Adjoint identity `⟨S u, v⟩ = ⟨u, B v⟩` on `DiskHardySpace 2` (`Arxiv_NormBH4.tex:73`). -/
theorem hardyTwoInner_forwardShiftCLM_left (u v : DiskHardySpace 2) :
    hardyTwoInner (forwardShiftCLM 2 u) v = hardyTwoInner u (backwardShiftCLM 2 v) := by
  have hv : v = forwardShiftCLM 2 (backwardShiftCLM 2 v) +
      v 0 • DiskHardySpace.monomial 2 0 := by
    rw [forwardShiftCLM_backwardShiftCLM_apply]; abel
  conv_lhs => rw [hv]
  rw [hardyTwoInner_add_right, hardyTwoInner_forwardShiftCLM, hardyTwoInner_smul_right,
    hardyTwoInner_monomial_zero_right, forwardShiftCLM_apply_of_mem _ (mem_ball_self zero_lt_one),
    zero_mul, mul_zero, add_zero]

theorem hardyTwoInner_backwardShiftCLM_right (u v : DiskHardySpace 2) :
    hardyTwoInner u (backwardShiftCLM 2 v) = hardyTwoInner (forwardShiftCLM 2 u) v :=
  (hardyTwoInner_forwardShiftCLM_left u v).symm

theorem norm_add_sq_eq_hardyTwoInner (u v : DiskHardySpace 2) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (hardyTwoInner u v).re + ‖v‖ ^ 2 := by
  rw [← norm_toL2 (u + v), toL2_add, norm_add_sq (𝕜 := ℂ), norm_toL2, norm_toL2,
    ← hardyTwoInner_eq_inner_toL2, ← hardyTwoInner_conj_symm v u, Complex.star_def,
    Complex.conj_re]
  rfl

theorem norm_sub_sq_eq_hardyTwoInner (u v : DiskHardySpace 2) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (hardyTwoInner u v).re + ‖v‖ ^ 2 := by
  rw [← norm_toL2 (u - v), toL2_sub, norm_sub_sq (𝕜 := ℂ), norm_toL2, norm_toL2,
    ← hardyTwoInner_eq_inner_toL2, ← hardyTwoInner_conj_symm v u, Complex.star_def,
    Complex.conj_re]
  rfl

theorem norm_sq_eq_eval_zero_sq_add_backwardShiftCLM_sq (u : DiskHardySpace 2) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖backwardShiftCLM 2 u‖ ^ 2 := by
  have hu : u = u 0 • DiskHardySpace.monomial 2 0 + forwardShiftCLM 2 (backwardShiftCLM 2 u) := by
    rw [forwardShiftCLM_backwardShiftCLM_apply]; abel
  conv_lhs => rw [hu]
  rw [norm_add_sq_eq_hardyTwoInner, hardyTwoInner_smul_left, hardyTwoInner_monomial_zero_left,
    forwardShiftCLM_apply_of_mem _ (mem_ball_self zero_lt_one), zero_mul, star_zero, mul_zero,
    Complex.zero_re, mul_zero, add_zero, norm_smul, DiskHardySpace.norm_monomial, mul_one,
    norm_forwardShiftCLM_apply]

private lemma memLp_haar_two (u : DiskHardySpace 2) :
    MemLp (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) 2
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
  rw [← unitCircleMeasure_def]
  exact memLp_toL2 u

theorem hasSum_hardyTwoInner (u v : DiskHardySpace 2) :
    HasSum (fun n : ℕ ↦ DiskHardySpace.taylorCoeffCLM 2 n u *
        star (DiskHardySpace.taylorCoeffCLM 2 n v)) (hardyTwoInner u v) := by
  let uH : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
    (memLp_haar_two u).toLp (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ)
  let vH : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
    (memLp_haar_two v).toLp (DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ)
  have huH_ae : (uH : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) :=
    (memLp_haar_two u).coeFn_toLp
  have hvH_ae : (vH : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      (DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) :=
    (memLp_haar_two v).coeFn_toLp
  have hfc_u : ∀ k : ℤ, fourierCoeff (uH : AddCircle (1 : ℝ) → ℂ) k =
      if 0 ≤ k then DiskHardySpace.taylorCoeffCLM 2 k.toNat u else 0 := by
    intro k
    rw [fourierCoeff_congr_ae huH_ae]
    split_ifs with hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simpa using DiskHardySpace.fourierCoeff_boundaryLp_nat 2 n u
    · exact DiskHardySpace.fourierCoeff_boundaryLp_neg 2 (not_le.mp hk) u
  have hfc_v : ∀ k : ℤ, fourierCoeff (vH : AddCircle (1 : ℝ) → ℂ) k =
      if 0 ≤ k then DiskHardySpace.taylorCoeffCLM 2 k.toNat v else 0 := by
    intro k
    rw [fourierCoeff_congr_ae hvH_ae]
    split_ifs with hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simpa using DiskHardySpace.fourierCoeff_boundaryLp_nat 2 n v
    · exact DiskHardySpace.fourierCoeff_boundaryLp_neg 2 (not_le.mp hk) v
  have hsumL2 : HasSum (fun k : ℤ ↦ fourierCoeff (uH : AddCircle (1 : ℝ) → ℂ) k •
      (fourierLp (T := 1) 2 k : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))) uH :=
    hasSum_fourier_series_L2 uH
  have hinner_sum : HasSum (fun k : ℤ ↦ ⟪vH, fourierCoeff (uH : AddCircle (1 : ℝ) → ℂ) k •
      fourierLp (T := 1) 2 k⟫_ℂ) ⟪vH, uH⟫_ℂ :=
    hsumL2.mapL ((innerSL ℂ vH) : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) →L[ℂ] ℂ)
  have hinner_val : ⟪vH, uH⟫_ℂ = hardyTwoInner u v := by
    rw [MeasureTheory.L2.inner_def, hardyTwoInner_def]
    have hint_ae : ∫ a, ⟪(vH : AddCircle (1 : ℝ) → ℂ) a, (uH : AddCircle (1 : ℝ) → ℂ) a⟫_ℂ
        ∂AddCircle.haarAddCircle (T := 1) =
        ∫ a, (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) a *
          star ((DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) a)
          ∂AddCircle.haarAddCircle (T := 1) := by
      refine integral_congr_ae ?_
      filter_upwards [huH_ae, hvH_ae] with θ hu hv
      rw [hu, hv, RCLike.inner_apply, ← Complex.star_def, mul_comm]
    rw [hint_ae]
    exact congrArg (fun μ ↦ ∫ a, (DiskHardySpace.boundaryLp 2 u : AddCircle (1 : ℝ) → ℂ) a *
      star ((DiskHardySpace.boundaryLp 2 v : AddCircle (1 : ℝ) → ℂ) a) ∂μ)
      unitCircleMeasure_def.symm
  have hterm : ∀ k : ℤ, ⟪vH, fourierCoeff (uH : AddCircle (1 : ℝ) → ℂ) k •
      fourierLp (T := 1) 2 k⟫_ℂ =
      fourierCoeff (uH : AddCircle (1 : ℝ) → ℂ) k *
        star (fourierCoeff (vH : AddCircle (1 : ℝ) → ℂ) k) := by
    intro k
    rw [inner_smul_right]
    congr 1
    rw [← inner_conj_symm, ← Complex.star_def]
    congr 1
    rw [MeasureTheory.L2.inner_def, fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 1) 2 k] with θ hθ
    rw [hθ, RCLike.inner_apply, smul_eq_mul, ← Complex.star_def, fourier_neg]
    simp [mul_comm]
  simp_rw [hterm, hinner_val] at hinner_sum
  have hcomp := (Function.Injective.hasSum_iff Int.ofNat_injective fun k hk ↦ by
    have hk_neg : k < 0 := by
      by_contra hle
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hle)
      exact hk ⟨n, rfl⟩
    rw [hfc_u k, ite_eq_right (not_le.mpr hk_neg), zero_mul]).mpr hinner_sum
  refine hcomp.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_def, Int.ofNat_eq_natCast]
  rw [hfc_u n, hfc_v n, ite_eq_left (Int.natCast_nonneg n)]
  simp

end InnerProduct

end Papers.arxiv_2605_10469
