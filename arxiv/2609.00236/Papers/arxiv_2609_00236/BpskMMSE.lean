module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Karami, Dmitry Trukhachev, "An
   Approach to Asynchronous Unsourced Random Access", arXiv:2609.00236 (v1),
   https://arxiv.org/abs/2609.00236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BPSK AWGN MMSE Function and Properties

This module formalizes the BPSK AWGN minimum mean-square error function `g_{mse}(x)` from
Section III (Eq. (10)) of Alireza Karami and Dmitry Trukhachev,
*"An Approach to Asynchronous Unsourced Random Access"*, `arXiv:2609.00236v1`, together with its
canonical identification with `InformationTheory.gaussianMMSE` for the Rademacher prior
`TauCeti.Probability.rademacherMeasure`, strict bounds on `(0, 1)`, strict antitonicity on
`[0, ∞)`, and vanishing high-SNR limit, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_00236.bpskAWGNMMSE`, `Papers.arxiv_2609_00236.bpskAWGNMMSE_def`:
  BPSK AWGN MMSE function `g_{mse}(x) = E[1 - tanh(x + ζ √x)]` for `ζ ~ N(0, 1)` (Eq. (10)).
- `Papers.arxiv_2609_00236.integrable_one_sub_tanh_gaussian`,
  `Papers.arxiv_2609_00236.bpskAWGNMMSE_pos`, `Papers.arxiv_2609_00236.bpskAWGNMMSE_nonneg`,
  `Papers.arxiv_2609_00236.bpskAWGNMMSE_le_two`, `Papers.arxiv_2609_00236.bpskAWGNMMSE_zero`:
  integrability, strict positivity, `[0, 2]` bounds, and zero-SNR evaluation `g_{mse}(0) = 1`.
- `Papers.arxiv_2609_00236.memLp_id_two_rademacherMeasure`,
  `Papers.arxiv_2609_00236.bpskAWGNMMSE_eq_gaussianMMSE`:
  finite second moment of the Rademacher prior and canonical bridge
  `bpskAWGNMMSE ((t : ℝ)⁻¹) = InformationTheory.gaussianMMSE rademacherMeasure _ ht`.
- `Papers.arxiv_2609_00236.bpskAWGNMMSE_lt_one`,
  `Papers.arxiv_2609_00236.bpskAWGNMMSE_le_one`,
  `Papers.arxiv_2609_00236.bpskAWGNMMSE_strictAntiOn`,
  `Papers.arxiv_2609_00236.tendsto_bpskAWGNMMSE_atTop`:
  strict upper bound `< 1` for `x > 0`, `≤ 1` on `[0, ∞)`, strict antitonicity on `[0, ∞)`, and
  convergence to `0` as `x → ∞`.

## Source correspondence

- Section III, Eq. (10) (line 497); note that Eq. (10) writes
  `g_{mse} = E[(1 - tanh(x + ζ √x)]` with an unmatched opening parenthesis and suppresses the
  argument `(x)` on the left-hand side, which is explicit in Eqs. (9) and (11).
-/

public section

namespace Papers.arxiv_2609_00236

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Hyperbolic Tangent Identities and BPSK AWGN MMSE Definition -/

private lemma continuous_real_tanh : Continuous Real.tanh := by
  have h :
      Real.tanh = fun u : ℝ ↦ (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)) :=
    funext Real.tanh_eq
  rw [h]
  exact Continuous.div (by fun_prop) (by fun_prop) fun u ↦ by positivity

private lemma one_sub_tanh_eq (u : ℝ) :
    1 - Real.tanh u = 2 / (Real.exp (2 * u) + 1) := by
  rw [Real.tanh_eq]
  have hden : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have h1 : Real.exp (2 * u) + 1 = (Real.exp u + Real.exp (-u)) * Real.exp u := by
    rw [add_mul, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, two_mul]
  rw [h1]
  field_simp [hden, hexp]
  have hneg : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show Real.exp u + Real.exp (-u) - (Real.exp u - Real.exp (-u)) = 2 * Real.exp (-u) by ring,
    ← mul_assoc, mul_comm (Real.exp u) 2, mul_assoc, hneg]
  norm_num

private lemma one_sub_tanh_pos (u : ℝ) : 0 < 1 - Real.tanh u := by
  rw [one_sub_tanh_eq]
  positivity

private lemma one_sub_tanh_bounds (u : ℝ) :
    0 ≤ 1 - Real.tanh u ∧ 1 - Real.tanh u ≤ 2 ∧ ‖1 - Real.tanh u‖ ≤ 2 := by
  have hpos : 0 < 1 - Real.tanh u := one_sub_tanh_pos u
  have hle : 1 - Real.tanh u ≤ 2 := by
    rw [one_sub_tanh_eq]
    exact div_le_self (by norm_num) (by linarith [Real.exp_pos (2 * u)])
  refine ⟨hpos.le, hle, ?_⟩
  rw [Real.norm_of_nonneg hpos.le]
  exact hle

private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  obtain ⟨hlo, hhi, _⟩ := one_sub_tanh_bounds u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma strictMono_real_tanh : StrictMono Real.tanh := by
  intro a b hab
  have h1 : 1 - Real.tanh b < 1 - Real.tanh a := by
    rw [one_sub_tanh_eq, one_sub_tanh_eq]
    refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
    linarith [Real.exp_lt_exp.mpr (by linarith : 2 * a < 2 * b)]
  linarith

/-- The integrand `ζ ↦ 1 - tanh(x + ζ √x)` is integrable with respect to the standard Gaussian
distribution `gaussianReal 0 1` for every real SNR `x`. -/
theorem integrable_one_sub_tanh_gaussian (x : ℝ) :
    Integrable (fun ζ : ℝ ↦ 1 - Real.tanh (x + ζ * Real.sqrt x)) (gaussianReal 0 1) := by
  have hcont : Continuous (fun ζ : ℝ ↦ 1 - Real.tanh (x + ζ * Real.sqrt x)) :=
    continuous_const.sub (continuous_real_tanh.comp (by fun_prop))
  refine Integrable.of_bound hcont.aestronglyMeasurable 2 ?_
  filter_upwards with ζ
  exact (one_sub_tanh_bounds (x + ζ * Real.sqrt x)).2.2

/-- BPSK AWGN mean-square error function `g_{mse}(x) = E[1 - tanh(x + ζ √x)]` with
`ζ ~ N(0, 1)` (Section III, Eq. (10), line 497). -/
noncomputable def bpskAWGNMMSE (x : ℝ) : ℝ :=
  ∫ ζ : ℝ, (1 - Real.tanh (x + ζ * Real.sqrt x)) ∂(gaussianReal 0 1)

/-- Defining integral formula for `bpskAWGNMMSE`. -/
lemma bpskAWGNMMSE_def (x : ℝ) :
    bpskAWGNMMSE x = ∫ ζ : ℝ, (1 - Real.tanh (x + ζ * Real.sqrt x)) ∂(gaussianReal 0 1) := by
  unfold bpskAWGNMMSE
  rfl

/-- `bpskAWGNMMSE x` is strictly positive for every `x : ℝ`. -/
theorem bpskAWGNMMSE_pos (x : ℝ) : 0 < bpskAWGNMMSE x := by
  rw [bpskAWGNMMSE_def, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ζ ↦ (one_sub_tanh_pos _).le) (integrable_one_sub_tanh_gaussian x)]
  have hsupp :
      Function.support (fun ζ : ℝ ↦ 1 - Real.tanh (x + ζ * Real.sqrt x)) = Set.univ := by
    ext ζ
    simp [(one_sub_tanh_pos _).ne']
  rw [hsupp, measure_univ]
  exact one_pos

/-- `bpskAWGNMMSE x` is nonnegative for every `x : ℝ`. -/
theorem bpskAWGNMMSE_nonneg (x : ℝ) : 0 ≤ bpskAWGNMMSE x :=
  (bpskAWGNMMSE_pos x).le

/-- `bpskAWGNMMSE x` is bounded above by `2` for every `x : ℝ`. -/
theorem bpskAWGNMMSE_le_two (x : ℝ) : bpskAWGNMMSE x ≤ 2 := by
  rw [bpskAWGNMMSE_def]
  have hle :
      ∫ ζ : ℝ, (1 - Real.tanh (x + ζ * Real.sqrt x)) ∂(gaussianReal 0 1) ≤
        ∫ _ : ℝ, (2 : ℝ) ∂(gaussianReal 0 1) :=
    integral_mono (integrable_one_sub_tanh_gaussian x) (integrable_const 2) fun ζ ↦
      (one_sub_tanh_bounds (x + ζ * Real.sqrt x)).2.1
  simpa using hle

/-- At zero SNR (`x = 0`), `bpskAWGNMMSE 0 = 1`. -/
@[simp]
theorem bpskAWGNMMSE_zero : bpskAWGNMMSE 0 = 1 := by
  rw [bpskAWGNMMSE_def]
  have hfun :
      (fun ζ : ℝ ↦ 1 - Real.tanh ((0 : ℝ) + ζ * Real.sqrt 0)) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext ζ
    simp
  rw [hfun]
  simp

/-! ### 2. Canonical Bridge to `InformationTheory.gaussianMMSE` -/

/-- The Rademacher prior `TauCeti.Probability.rademacherMeasure` has finite second moment. -/
theorem memLp_id_two_rademacherMeasure :
    MemLp id 2 TauCeti.Probability.rademacherMeasure :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (TauCeti.Probability.integrable_pow_rademacherMeasure 2)

private lemma l2_inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {m : Measure α}
    {u v : Lp ℝ 2 m} {U V : α → ℝ} (hu : (u : α → ℝ) =ᵐ[m] U) (hv : (v : α → ℝ) =ᵐ[m] V) :
    ⟪u, v⟫_ℝ = ∫ x, U x * V x ∂m := by
  rw [L2.inner_def]
  refine integral_congr_ae ((hu.and hv).mono fun x ⟨hx, hy⟩ ↦ ?_)
  dsimp only
  rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma rademacherMeasure_conv_gaussianReal (t : NNReal) :
    TauCeti.Probability.rademacherMeasure ∗ gaussianReal 0 t =
      (1 / 2 : ℝ≥0∞) • gaussianReal (-1) t + (1 / 2 : ℝ≥0∞) • gaussianReal 1 t := by
  ext s hs
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (measurable_add hs)]
  have hpre (u : ℝ) :
      Prod.mk u ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) = (fun z : ℝ ↦ u + z) ⁻¹' s := rfl
  simp_rw [hpre]
  have hm :
      Measurable (fun u : ℝ ↦ gaussianReal 0 t ((fun z : ℝ ↦ u + z) ⁻¹' s)) := by
    have heq :
        (fun u : ℝ ↦ gaussianReal 0 t ((fun z : ℝ ↦ u + z) ⁻¹' s)) =
          fun u : ℝ ↦ (gaussianReal 0 t).map (u + ·) s := by
      ext u
      rw [Measure.map_apply (measurable_const_add u) hs]
    rw [heq]
    simp_rw [gaussianReal_map_const_add, zero_add]
    exact (Measure.measurable_coe hs).comp
      (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
  rw [TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hm,
    lintegral_dirac' _ hm]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← Measure.map_apply (measurable_const_add (-1 : ℝ)) hs,
    ← Measure.map_apply (measurable_const_add (1 : ℝ)) hs,
    gaussianReal_map_const_add, gaussianReal_map_const_add, zero_add, zero_add]
  norm_num

private lemma integrable_comp_gaussianReal_of_conv {t : NNReal} {g : ℝ → ℝ}
    (hg : Integrable g (TauCeti.Probability.rademacherMeasure ∗ gaussianReal 0 t))
    (u : ℝ) (hu : u = -1 ∨ u = 1) :
    Integrable g (gaussianReal u t) := by
  have hle : (1 / 2 : ℝ≥0∞) • gaussianReal u t ≤
      TauCeti.Probability.rademacherMeasure ∗ gaussianReal 0 t := by
    rw [rademacherMeasure_conv_gaussianReal]
    rcases hu with rfl | rfl
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  exact (integrable_smul_measure (by norm_num) (by simp)).mp (hg.mono_measure hle)

private lemma integral_tanh_residual_pdf_eq_zero {t : NNReal} (ht : t ≠ 0) (y : ℝ) :
    (1 - Real.tanh ((t : ℝ)⁻¹ * y)) * gaussianPDFReal 1 t y +
      (-1 - Real.tanh ((t : ℝ)⁻¹ * y)) * gaussianPDFReal (-1) t y = 0 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  set x : ℝ := (t : ℝ)⁻¹
  set u : ℝ := x * y
  set c : ℝ := (√(2 * Real.pi * (t : ℝ)))⁻¹
  have h1 : gaussianPDFReal 1 t y =
      c * Real.exp (-(y ^ 2 + 1) / (2 * (t : ℝ))) * Real.exp u := by
    rw [gaussianPDFReal_def]
    dsimp only [c, u, x]
    rw [mul_assoc c, ← Real.exp_add]
    congr 2
    field_simp [ht_pos.ne']
    ring
  have hneg1 : gaussianPDFReal (-1) t y =
      c * Real.exp (-(y ^ 2 + 1) / (2 * (t : ℝ))) * Real.exp (-u) := by
    rw [gaussianPDFReal_def]
    dsimp only [c, u, x]
    rw [mul_assoc c, ← Real.exp_add]
    congr 2
    field_simp [ht_pos.ne']
    ring
  rw [h1, hneg1, Real.tanh_eq]
  have hden : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  have hexp_inv : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hden]
  nlinarith [hexp_inv]

private lemma memLp_tanh_conv {t : NNReal} (x : ℝ) :
    MemLp (fun y : ℝ ↦ Real.tanh (x * y)) 2
      (TauCeti.Probability.rademacherMeasure ∗ gaussianReal 0 t) :=
  MemLp.of_bound (continuous_real_tanh.comp (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_tanh_le_one (x * y))

private lemma integral_sub_tanh_mul_eq_zero {t : NNReal} (ht : t ≠ 0)
    (g : Lp ℝ 2 (TauCeti.Probability.rademacherMeasure ∗ gaussianReal 0 t)) :
    ∫ p : ℝ × ℝ, (p.1 - Real.tanh ((t : ℝ)⁻¹ * (p.1 + p.2))) * g (p.1 + p.2)
      ∂(TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 t)) = 0 := by
  let μ := TauCeti.Probability.rademacherMeasure
  let ν := gaussianReal 0 t
  set x : ℝ := (t : ℝ)⁻¹
  have hmem_res :
      MemLp (fun p : ℝ × ℝ ↦ p.1 - Real.tanh (x * (p.1 + p.2))) 2 (μ.prod ν) :=
    (memLp_id_two_rademacherMeasure.comp_measurePreserving measurePreserving_fst).sub
      ((memLp_tanh_conv x).comp_measurePreserving ⟨measurable_add, rfl⟩)
  have hmem_g : MemLp (fun p : ℝ × ℝ ↦ g (p.1 + p.2)) 2 (μ.prod ν) :=
    (Lp.memLp g).comp_measurePreserving ⟨measurable_add, rfl⟩
  have hint_prod :
      Integrable (fun p : ℝ × ℝ ↦ (p.1 - Real.tanh (x * (p.1 + p.2))) * g (p.1 + p.2))
        (μ.prod ν) :=
    hmem_res.integrable_mul hmem_g
  rw [integral_prod _ hint_prod, TauCeti.Probability.integral_rademacherMeasure]
  simp only [smul_eq_mul]
  have hg_conv : Integrable (g : ℝ → ℝ) (μ ∗ ν) := (Lp.memLp g).integrable one_le_two
  have hint_shift (u : ℝ) (hu : u = -1 ∨ u = 1) :
      Integrable (fun y : ℝ ↦ (u - Real.tanh (x * y)) * g y) (gaussianReal u t) := by
    have hg_u := integrable_comp_gaussianReal_of_conv hg_conv u hu
    refine hg_u.bdd_mul (c := 2)
      (continuous_const.sub (continuous_real_tanh.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have hu1 : |u| ≤ 1 := by rcases hu with rfl | rfl <;> norm_num
    calc |u - Real.tanh (x * y)| ≤ |u| + |Real.tanh (x * y)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hu1 (abs_tanh_le_one (x * y))
      _ = 2 := by norm_num
  have hmap (u : ℝ) (hu : u = -1 ∨ u = 1) :
      ∫ z : ℝ, (u - Real.tanh (x * (u + z))) * g (u + z) ∂ν =
        ∫ y : ℝ, (u - Real.tanh (x * y)) * g y ∂(gaussianReal u t) := by
    have hsm := (hint_shift u hu).aestronglyMeasurable
    have heq := integral_map (measurable_const_add u).aemeasurable
      (by rwa [gaussianReal_map_const_add, zero_add])
    simpa [ν, gaussianReal_map_const_add, zero_add] using heq.symm
  rw [hmap (-1) (Or.inl rfl), hmap 1 (Or.inr rfl)]
  have hint_vol (u : ℝ) (hu : u = -1 ∨ u = 1) :
      Integrable (fun y : ℝ ↦ gaussianPDFReal u t y * ((u - Real.tanh (x * y)) * g y))
        volume := by
    have h := hint_shift u hu
    rw [gaussianReal_of_var_ne_zero u ht,
      integrable_withDensity_iff (measurable_gaussianPDF u t)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h
    simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm (gaussianPDFReal u t _)] using h
  rw [integral_gaussianReal_eq_integral_smul ht, integral_gaussianReal_eq_integral_smul ht]
  simp only [smul_eq_mul]
  rw [← mul_add, ← integral_add (hint_vol (-1) (Or.inl rfl)) (hint_vol 1 (Or.inr rfl))]
  have hzero :
      (fun y : ℝ ↦
        gaussianPDFReal (-1) t y * ((-1 - Real.tanh (x * y)) * g y) +
          gaussianPDFReal 1 t y * ((1 - Real.tanh (x * y)) * g y)) = fun _ ↦ 0 := by
    ext y
    have hpdf := integral_tanh_residual_pdf_eq_zero ht y
    calc gaussianPDFReal (-1) t y * ((-1 - Real.tanh (x * y)) * g y) +
          gaussianPDFReal 1 t y * ((1 - Real.tanh (x * y)) * g y)
      _ = ((1 - Real.tanh (x * y)) * gaussianPDFReal 1 t y +
            (-1 - Real.tanh (x * y)) * gaussianPDFReal (-1) t y) * g y := by ring
      _ = 0 * g y := by rw [hpdf]
      _ = 0 := zero_mul _
  rw [hzero, integral_zero, mul_zero]

private lemma tweedieEstimator_rademacher_eq {t : NNReal} (ht : t ≠ 0) :
    InformationTheory.tweedieEstimator TauCeti.Probability.rademacherMeasure
        memLp_id_two_rademacherMeasure ht =
      (memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).toLp (fun y : ℝ ↦ Real.tanh ((t : ℝ)⁻¹ * y)) := by
  let μ := TauCeti.Probability.rademacherMeasure
  let ν := gaussianReal 0 t
  let f : Lp ℝ 2 (μ ∗ ν) := (memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).toLp _
  let xhat := InformationTheory.tweedieEstimator μ memLp_id_two_rademacherMeasure ht
  have mp_add : MeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod ν) (μ ∗ ν) :=
    ⟨measurable_add, rfl⟩
  let X := Lp.compMeasurePreserving Prod.fst (measurePreserving_fst (ν := ν))
    (memLp_id_two_rademacherMeasure.toLp id)
  let pull := Lp.compMeasurePreservingₗ (E := ℝ) (p := 2) ℝ (fun p : ℝ × ℝ ↦ p.1 + p.2) mp_add
  have hX_ae : (X : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ p.1 :=
    (Lp.coeFn_compMeasurePreserving _ measurePreserving_fst).trans
      (measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
        memLp_id_two_rademacherMeasure.coeFn_toLp)
  have hf_ae : (f : ℝ → ℝ) =ᵐ[μ ∗ ν] fun y ↦ Real.tanh ((t : ℝ)⁻¹ * y) :=
    (memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).coeFn_toLp
  have hpull_ae (q : Lp ℝ 2 (μ ∗ ν)) :
      (pull q : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν] fun p ↦ q (p.1 + p.2) :=
    Lp.coeFn_compMeasurePreserving q mp_add
  have hres_f_ae :
      ((X - pull f : Lp ℝ 2 (μ.prod ν)) : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν]
        fun p ↦ p.1 - Real.tanh ((t : ℝ)⁻¹ * (p.1 + p.2)) := by
    have hf_pull : (pull f : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν]
        fun p ↦ Real.tanh ((t : ℝ)⁻¹ * (p.1 + p.2)) :=
      (hpull_ae f).trans (InformationTheory.ae_eq_comp_add_prod hf_ae)
    filter_upwards [Lp.coeFn_sub X (pull f), hX_ae, hf_pull] with p hsub hx hf
    rw [hsub, Pi.sub_apply, hx, hf]
  have hres_xh_ae :
      ((X - pull xhat : Lp ℝ 2 (μ.prod ν)) : ℝ × ℝ → ℝ) =ᵐ[μ.prod ν]
        fun p ↦ p.1 - xhat (p.1 + p.2) := by
    filter_upwards [Lp.coeFn_sub X (pull xhat), hX_ae, hpull_ae xhat] with p hsub hx hxh
    rw [hsub, Pi.sub_apply, hx, hxh]
  have horth_f : ⟪X - pull f, pull (xhat - f)⟫_ℝ = 0 := by
    rw [l2_inner_eq_integral_mul hres_f_ae (hpull_ae (xhat - f))]
    exact integral_sub_tanh_mul_eq_zero ht (xhat - f)
  have horth_xhat : ⟪X - pull xhat, pull (xhat - f)⟫_ℝ = 0 := by
    rw [l2_inner_eq_integral_mul hres_xh_ae (hpull_ae (xhat - f))]
    exact InformationTheory.integral_sub_tweedieEstimator_mul_eq_zero μ
      memLp_id_two_rademacherMeasure ht (xhat - f)
  have hnorm_sq : ‖xhat - f‖ ^ 2 = 0 := by
    have hsplit : pull (xhat - f) = (X - pull f) - (X - pull xhat) := by
      rw [map_sub]
      abel
    have h1 : ‖xhat - f‖ = ‖pull (xhat - f)‖ :=
      (Lp.norm_compMeasurePreserving (xhat - f) mp_add).symm
    have h0 : ⟪pull (xhat - f), pull (xhat - f)⟫_ℝ = 0 := by
      calc ⟪pull (xhat - f), pull (xhat - f)⟫_ℝ
        _ = ⟪(X - pull f) - (X - pull xhat), pull (xhat - f)⟫_ℝ := by rw [hsplit]
        _ = ⟪X - pull f, pull (xhat - f)⟫_ℝ - ⟪X - pull xhat, pull (xhat - f)⟫_ℝ :=
            inner_sub_left _ _ _
        _ = 0 := by rw [horth_f, horth_xhat, sub_zero]
    rw [h1, ← real_inner_self_eq_norm_sq, h0]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

private lemma gaussianMMSE_rademacher_eq_integral_sq {t : NNReal} (ht : t ≠ 0) :
    InformationTheory.gaussianMMSE TauCeti.Probability.rademacherMeasure
        memLp_id_two_rademacherMeasure ht =
      ∫ p : ℝ × ℝ, (p.1 - Real.tanh ((t : ℝ)⁻¹ * (p.1 + p.2))) ^ 2
        ∂(TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 t)) := by
  let μ := TauCeti.Probability.rademacherMeasure
  let ν := gaussianReal 0 t
  let f : Lp ℝ 2 (μ ∗ ν) := (memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).toLp _
  have hsq := InformationTheory.integral_sub_sq_eq_gaussianMMSE_add_norm_sq μ
    memLp_id_two_rademacherMeasure ht f
  rw [tweedieEstimator_rademacher_eq ht, sub_self, norm_zero, sq, mul_zero, add_zero] at hsq
  rw [← hsq]
  refine integral_congr_ae ?_
  filter_upwards [InformationTheory.ae_eq_comp_add_prod
    ((memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).coeFn_toLp)] with p hp
  rw [hp]

private lemma integrable_tanh_mul_prod (x : ℝ) (t : NNReal) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - Real.tanh (x * (p.1 + p.2))) ^ 2)
      (TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 t)) := by
  have hp1 :
      MemLp (fun p : ℝ × ℝ ↦ p.1) 2
        (TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 t)) :=
    memLp_id_two_rademacherMeasure.comp_measurePreserving measurePreserving_fst
  have hth :
      MemLp (fun p : ℝ × ℝ ↦ Real.tanh (x * (p.1 + p.2))) 2
        (TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 t)) :=
    (memLp_tanh_conv x).comp_measurePreserving ⟨measurable_add, rfl⟩
  simpa using (hp1.sub hth).integrable_sq

private lemma integral_rademacher_prod_sq_fst (t : NNReal) :
    ∫ p : ℝ × ℝ, p.1 ^ 2
      ∂(TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 t)) = 1 := by
  have hint :
      Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
        (TauCeti.Probability.rademacherMeasure.prod (gaussianReal 0 t)) := by
    simpa using (memLp_id_two_rademacherMeasure.comp_measurePreserving
      (measurePreserving_fst (ν := gaussianReal 0 t))).integrable_sq
  rw [integral_prod _ hint]
  simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]

/-- Canonical identification of `bpskAWGNMMSE ((t : ℝ)⁻¹)` with `InformationTheory.gaussianMMSE`
for the Rademacher prior `TauCeti.Probability.rademacherMeasure` and AWGN noise variance
`t ≠ 0`. -/
theorem bpskAWGNMMSE_eq_gaussianMMSE {t : NNReal} (ht : t ≠ 0) :
    bpskAWGNMMSE ((t : ℝ)⁻¹) =
      InformationTheory.gaussianMMSE TauCeti.Probability.rademacherMeasure
        memLp_id_two_rademacherMeasure ht := by
  let μ := TauCeti.Probability.rademacherMeasure
  let ν := gaussianReal 0 t
  set x : ℝ := (t : ℝ)⁻¹
  let f : Lp ℝ 2 (μ ∗ ν) := (memLp_tanh_conv (t := t) x).toLp _
  have horth_self :
      ∫ p : ℝ × ℝ, (p.1 - Real.tanh (x * (p.1 + p.2))) * Real.tanh (x * (p.1 + p.2))
        ∂(μ.prod ν) = 0 := by
    have hcongr :
        (fun p : ℝ × ℝ ↦ (p.1 - Real.tanh (x * (p.1 + p.2))) * f (p.1 + p.2)) =ᵐ[μ.prod ν]
          fun p : ℝ × ℝ ↦
            (p.1 - Real.tanh (x * (p.1 + p.2))) * Real.tanh (x * (p.1 + p.2)) :=
      (InformationTheory.ae_eq_comp_add_prod (memLp_tanh_conv (t := t) x).coeFn_toLp).mono
        fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    rw [← integral_congr_ae hcongr]
    exact integral_sub_tanh_mul_eq_zero ht f
  have hint_p1_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod ν) := by
    simpa using (memLp_id_two_rademacherMeasure.comp_measurePreserving
      (measurePreserving_fst (ν := ν))).integrable_sq
  have hint_p1_th :
      Integrable (fun p : ℝ × ℝ ↦ p.1 * Real.tanh (x * (p.1 + p.2))) (μ.prod ν) :=
    (memLp_id_two_rademacherMeasure.comp_measurePreserving
      measurePreserving_fst).integrable_mul
      ((memLp_tanh_conv x).comp_measurePreserving ⟨measurable_add, rfl⟩)
  have hint_lhs :
      Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - p.1 * Real.tanh (x * (p.1 + p.2))) (μ.prod ν) :=
    hint_p1_sq.sub hint_p1_th
  have hint_res_th :
      Integrable (fun p : ℝ × ℝ ↦
        (p.1 - Real.tanh (x * (p.1 + p.2))) * Real.tanh (x * (p.1 + p.2))) (μ.prod ν) :=
    ((memLp_id_two_rademacherMeasure.comp_measurePreserving measurePreserving_fst).sub
      ((memLp_tanh_conv x).comp_measurePreserving ⟨measurable_add, rfl⟩)).integrable_mul
      ((memLp_tanh_conv x).comp_measurePreserving ⟨measurable_add, rfl⟩)
  have hdecomp :
      (fun p : ℝ × ℝ ↦ (p.1 - Real.tanh (x * (p.1 + p.2))) ^ 2) =
        fun p : ℝ × ℝ ↦
          (p.1 ^ 2 - p.1 * Real.tanh (x * (p.1 + p.2))) -
            (p.1 - Real.tanh (x * (p.1 + p.2))) * Real.tanh (x * (p.1 + p.2)) := by
    ext p
    ring
  rw [gaussianMMSE_rademacher_eq_integral_sq ht, hdecomp, integral_sub hint_lhs hint_res_th,
    horth_self, sub_zero, integral_sub hint_p1_sq hint_p1_th, integral_rademacher_prod_sq_fst t]
  have heval :
      ∫ p : ℝ × ℝ, p.1 * Real.tanh (x * (p.1 + p.2)) ∂(μ.prod ν) =
        ∫ z : ℝ, Real.tanh (x * (1 + z)) ∂ν := by
    rw [integral_prod _ hint_p1_th, TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul]
    have hneg :
        ∫ z : ℝ, -1 * Real.tanh (x * (-1 + z)) ∂ν = ∫ z : ℝ, Real.tanh (x * (1 + z)) ∂ν := by
      have hmap : ν.map (fun z : ℝ ↦ -z) = ν := by
        simpa [ν] using gaussianReal_map_neg (μ := 0) (v := t)
      have hcont : Continuous (fun y : ℝ ↦ Real.tanh (x * (1 + y))) :=
        continuous_real_tanh.comp (by fun_prop)
      calc ∫ z : ℝ, -1 * Real.tanh (x * (-1 + z)) ∂ν
        _ = ∫ z : ℝ, Real.tanh (x * (1 + (-z))) ∂ν := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            have h1 : x * (-1 + z) = -(x * (1 + (-z))) := by ring
            dsimp only
            rw [h1, Real.tanh_neg]
            ring
        _ = ∫ y : ℝ, Real.tanh (x * (1 + y)) ∂(ν.map (fun z : ℝ ↦ -z)) :=
            (integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable).symm
        _ = ∫ z : ℝ, Real.tanh (x * (1 + z)) ∂ν := by rw [hmap]
    rw [hneg]
    simp only [one_mul]
    ring
  rw [heval]
  have hint_tanh_ν : Integrable (fun z : ℝ ↦ Real.tanh (x * (1 + z))) ν :=
    Integrable.of_bound (continuous_real_tanh.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using abs_tanh_le_one _)
  have h1_sub :
      1 - ∫ z : ℝ, Real.tanh (x * (1 + z)) ∂ν =
        ∫ z : ℝ, (1 - Real.tanh (x * (1 + z))) ∂ν := by
    rw [integral_sub (integrable_const 1) hint_tanh_ν]
    simp
  rw [h1_sub]
  have hscale :
      (gaussianReal 0 1).map (Real.sqrt (t : ℝ) * ·) = gaussianReal 0 t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt NNReal.zero_le_coe]
  have hcont_res : Continuous (fun z : ℝ ↦ 1 - Real.tanh (x * (1 + z))) :=
    continuous_const.sub (continuous_real_tanh.comp (by fun_prop))
  have hmap_scale :
      ∫ z : ℝ, (1 - Real.tanh (x * (1 + z))) ∂ν =
        ∫ ζ : ℝ, (1 - Real.tanh (x * (1 + Real.sqrt (t : ℝ) * ζ))) ∂(gaussianReal 0 1) := by
    dsimp only [ν]
    rw [← hscale, integral_map (measurable_const_mul _).aemeasurable
      hcont_res.aestronglyMeasurable]
  rw [hmap_scale, bpskAWGNMMSE_def]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hsqrt_eq : x * Real.sqrt (t : ℝ) = Real.sqrt x := by
    dsimp only [x]
    rw [Real.sqrt_inv, ← Real.div_sqrt]
    field_simp [ht_pos.ne']
    exact (Real.sq_sqrt ht_pos.le).symm
  have harg : x * (1 + Real.sqrt (t : ℝ) * ζ) = x + ζ * Real.sqrt x := by
    calc x * (1 + Real.sqrt (t : ℝ) * ζ) = x + ζ * (x * Real.sqrt (t : ℝ)) := by ring
      _ = x + ζ * Real.sqrt x := by rw [hsqrt_eq]
  dsimp only
  rw [harg]

/-! ### 3. Strict Upper Bound `< 1`, Strict Antitonicity, and High-SNR Limit -/

/-- For every strictly positive SNR `x > 0`, `bpskAWGNMMSE x < 1`. -/
theorem bpskAWGNMMSE_lt_one {x : ℝ} (hx : 0 < x) : bpskAWGNMMSE x < 1 := by
  let t : NNReal := ⟨x⁻¹, by positivity⟩
  have ht_coe : (t : ℝ) = x⁻¹ := rfl
  have ht : t ≠ 0 := by
    intro h0
    have hcoe : (t : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [ht_coe] at hcoe
    exact (inv_pos.mpr hx).ne' hcoe
  have hx_eq : x = (t : ℝ)⁻¹ := by
    rw [ht_coe, inv_inv]
  rw [hx_eq, bpskAWGNMMSE_eq_gaussianMMSE ht]
  let μ := TauCeti.Probability.rademacherMeasure
  let ν := gaussianReal 0 t
  have hpyth := InformationTheory.integral_sub_sq_eq_gaussianMMSE_add_norm_sq μ
    memLp_id_two_rademacherMeasure ht (0 : Lp ℝ 2 (μ ∗ ν))
  have hlhs :
      ∫ p : ℝ × ℝ, (p.1 - (0 : Lp ℝ 2 (μ ∗ ν)) (p.1 + p.2)) ^ 2 ∂(μ.prod ν) = 1 := by
    have h0_ae : ((0 : Lp ℝ 2 (μ ∗ ν)) : ℝ → ℝ) =ᵐ[μ ∗ ν] fun _ ↦ 0 := Lp.coeFn_zero _ _ _
    have hcongr :
        (fun p : ℝ × ℝ ↦ (p.1 - (0 : Lp ℝ 2 (μ ∗ ν)) (p.1 + p.2)) ^ 2) =ᵐ[μ.prod ν]
          fun p : ℝ × ℝ ↦ p.1 ^ 2 :=
      (InformationTheory.ae_eq_comp_add_prod h0_ae).mono fun p hp ↦ by
        dsimp only at hp ⊢
        rw [hp, sub_zero]
    rw [integral_congr_ae hcongr]
    exact integral_rademacher_prod_sq_fst t
  rw [hlhs, sub_zero, tweedieEstimator_rademacher_eq ht] at hpyth
  have hnorm_pos :
      0 < ‖(memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).toLp
        (fun y : ℝ ↦ Real.tanh ((t : ℝ)⁻¹ * y))‖ ^ 2 := by
    have hsq :
        ‖(memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).toLp
          (fun y : ℝ ↦ Real.tanh ((t : ℝ)⁻¹ * y))‖ ^ 2 =
          ∫ y : ℝ, Real.tanh ((t : ℝ)⁻¹ * y) ^ 2 ∂(μ ∗ ν) := by
      have hf_ae := (memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).coeFn_toLp
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq_integral_mul hf_ae hf_ae]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [sq]
    rw [hsq]
    have hint_sq : Integrable (fun y : ℝ ↦ Real.tanh ((t : ℝ)⁻¹ * y) ^ 2) (μ ∗ ν) :=
      (memLp_tanh_conv (t := t) ((t : ℝ)⁻¹)).integrable_sq
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq]
    have hnull0 : (μ ∗ ν) {0} = 0 := by
      rw [rademacherMeasure_conv_gaussianReal]
      have h1 : gaussianReal (-1) t {0} = 0 :=
        (nullSingletonClass_gaussianReal (μ := -1) ht).measure_singleton 0
      have h2 : gaussianReal 1 t {0} = 0 :=
        (nullSingletonClass_gaussianReal (μ := 1) ht).measure_singleton 0
      simp [h1, h2]
    have hsub :
        ({0}ᶜ : Set ℝ) ⊆ Function.support (fun y : ℝ ↦ Real.tanh ((t : ℝ)⁻¹ * y) ^ 2) := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
      have harg : (t : ℝ)⁻¹ * y ≠ 0 := mul_ne_zero (by positivity) hy
      have hth : Real.tanh ((t : ℝ)⁻¹ * y) ≠ 0 := by
        rcases lt_trichotomy ((t : ℝ)⁻¹ * y) 0 with hlt | heq | hgt
        · have hlt0 : Real.tanh ((t : ℝ)⁻¹ * y) < 0 := by
            simpa [Real.tanh_zero] using strictMono_real_tanh hlt
          exact hlt0.ne
        · exact absurd heq harg
        · have hgt0 : 0 < Real.tanh ((t : ℝ)⁻¹ * y) := by
            simpa [Real.tanh_zero] using strictMono_real_tanh hgt
          exact hgt0.ne'
      exact pow_ne_zero 2 hth
    have hpos_compl : 0 < (μ ∗ ν) ({0}ᶜ : Set ℝ) := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top (μ ∗ ν) {0}),
        measure_univ, hnull0, tsub_zero]
      exact one_pos
    exact lt_of_lt_of_le hpos_compl (measure_mono hsub)
  linarith

/-- For every nonnegative SNR `x ≥ 0`, `bpskAWGNMMSE x ≤ 1`. -/
theorem bpskAWGNMMSE_le_one {x : ℝ} (hx : 0 ≤ x) : bpskAWGNMMSE x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (bpskAWGNMMSE_lt_one hpos).le

private lemma sq_sub_le_four_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (a - b) ^ 2 ≤ 4 := by
  have h1 : |a - b| ≤ 2 := by
    calc |a - b| ≤ |a| + |b| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add ha hb
      _ = 2 := by norm_num
  nlinarith [abs_le.mp h1]

private lemma bpskAWGNMMSE_strictAnti_pos {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hlt : x₁ < x₂) :
    bpskAWGNMMSE x₂ < bpskAWGNMMSE x₁ := by
  have hx₂ : 0 < x₂ := hx₁.trans hlt
  let t₁ : NNReal := ⟨x₁⁻¹, by positivity⟩
  let t₂ : NNReal := ⟨x₂⁻¹, by positivity⟩
  have ht₁_coe : (t₁ : ℝ) = x₁⁻¹ := rfl
  have ht₂_coe : (t₂ : ℝ) = x₂⁻¹ := rfl
  have ht₁ : t₁ ≠ 0 := by
    intro h0
    have hcoe : (t₁ : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [ht₁_coe] at hcoe
    exact (inv_pos.mpr hx₁).ne' hcoe
  have ht₂ : t₂ ≠ 0 := by
    intro h0
    have hcoe : (t₂ : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [ht₂_coe] at hcoe
    exact (inv_pos.mpr hx₂).ne' hcoe
  have ht₂_lt_t₁ : t₂ < t₁ := by
    change x₂⁻¹ < x₁⁻¹
    exact inv_strictAnti₀ hx₁ hlt
  let δ : NNReal := t₁ - t₂
  have hδ : δ ≠ 0 := ne_of_gt (tsub_pos_of_lt ht₂_lt_t₁)
  have ht₁_eq : t₂ + δ = t₁ := add_tsub_cancel_of_le ht₂_lt_t₁.le
  have hx₁_eq : x₁ = (t₁ : ℝ)⁻¹ := by rw [ht₁_coe, inv_inv]
  have hx₂_eq : x₂ = (t₂ : ℝ)⁻¹ := by rw [ht₂_coe, inv_inv]
  let μ := TauCeti.Probability.rademacherMeasure
  let ν₁ := gaussianReal 0 t₁
  let ν₂ := gaussianReal 0 t₂
  let νδ := gaussianReal 0 δ
  let f : ℝ → ℝ := fun y ↦ Real.tanh (x₁ * y)
  let fbar : ℝ → ℝ := fun y₂ ↦ ∫ w : ℝ, f (y₂ + w) ∂νδ
  have hf_cont : Continuous f := continuous_real_tanh.comp (by fun_prop)
  have hf_abs (y : ℝ) : |f y| ≤ 1 := abs_tanh_le_one (x₁ * y)
  have hf_int (y₂ : ℝ) : Integrable (fun w : ℝ ↦ f (y₂ + w)) νδ :=
    Integrable.of_bound (hf_cont.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_abs (y₂ + w))
  have hfbar_cont : Continuous fbar :=
    continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun y₂ ↦ (hf_cont.comp (by fun_prop)).aestronglyMeasurable)
      (fun y₂ ↦ ae_of_all _ fun w ↦ by simpa [Real.norm_eq_abs] using hf_abs (y₂ + w))
      (integrable_const 1)
      (ae_of_all _ fun w ↦ hf_cont.comp (by fun_prop))
  have hfbar_abs (y₂ : ℝ) : |fbar y₂| ≤ 1 := by
    have h := norm_integral_le_integral_norm (fun w : ℝ ↦ f (y₂ + w)) (μ := νδ)
    have hle : ∫ w : ℝ, ‖f (y₂ + w)‖ ∂νδ ≤ ∫ _ : ℝ, (1 : ℝ) ∂νδ :=
      integral_mono (hf_int y₂).norm (integrable_const 1) fun w ↦ by
        simpa [Real.norm_eq_abs] using hf_abs (y₂ + w)
    simpa [Real.norm_eq_abs] using h.trans hle
  have hmem_fbar : MemLp fbar 2 (μ ∗ ν₂) :=
    MemLp.of_bound hfbar_cont.aestronglyMeasurable 1
      (ae_of_all _ fun y₂ ↦ by simpa [Real.norm_eq_abs] using hfbar_abs y₂)
  have hle_mmse :
      InformationTheory.gaussianMMSE μ memLp_id_two_rademacherMeasure ht₂ ≤
        ∫ p : ℝ × ℝ, (p.1 - fbar (p.1 + p.2)) ^ 2 ∂(μ.prod ν₂) := by
    have hopt := InformationTheory.gaussianMMSE_le_integral_sub_sq μ
      memLp_id_two_rademacherMeasure ht₂ (hmem_fbar.toLp fbar)
    have hcongr :
        (fun p : ℝ × ℝ ↦ (p.1 - (hmem_fbar.toLp fbar) (p.1 + p.2)) ^ 2) =ᵐ[μ.prod ν₂]
          fun p : ℝ × ℝ ↦ (p.1 - fbar (p.1 + p.2)) ^ 2 :=
      (InformationTheory.ae_eq_comp_add_prod hmem_fbar.coeFn_toLp).mono fun p hp ↦ by
        dsimp only at hp ⊢
        rw [hp]
    rwa [integral_congr_ae hcongr] at hopt
  let V : ℝ → ℝ := fun y₂ ↦ ∫ w : ℝ, (f (y₂ + w) - fbar y₂) ^ 2 ∂νδ
  have hV_int (y₂ c : ℝ) (hc : |c| ≤ 1) : Integrable (fun w : ℝ ↦ (f (y₂ + w) - c) ^ 2) νδ :=
    Integrable.of_bound
      (((hf_cont.comp (by fun_prop)).sub continuous_const).pow 2).aestronglyMeasurable 4
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_sub_le_four_of_abs_le_one (hf_abs _) hc)
  have hV_cont : Continuous V :=
    continuous_of_dominated (bound := fun _ ↦ (4 : ℝ))
      (fun y₂ ↦ ((hf_cont.comp (by fun_prop)).sub continuous_const).pow 2 |>.aestronglyMeasurable)
      (fun y₂ ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_sub_le_four_of_abs_le_one (hf_abs _) (hfbar_abs _))
      (integrable_const 4)
      (ae_of_all _ fun w ↦ ((hf_cont.comp (by fun_prop)).sub hfbar_cont).pow 2)
  have hV_bound (y₂ : ℝ) : ‖V y₂‖ ≤ 4 := by
    have hle4 : ∫ w : ℝ, (f (y₂ + w) - fbar y₂) ^ 2 ∂νδ ≤ ∫ _ : ℝ, (4 : ℝ) ∂νδ :=
      integral_mono (hV_int y₂ (fbar y₂) (hfbar_abs y₂)) (integrable_const 4) fun w ↦
        sq_sub_le_four_of_abs_le_one (hf_abs _) (hfbar_abs _)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    simpa using hle4
  have hV_pos (y₂ : ℝ) : 0 < V y₂ := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hV_int y₂ (fbar y₂) (hfbar_abs y₂))]
    have hne : f (y₂ + 0) ≠ f (y₂ + 1) :=
      (strictMono_real_tanh (mul_lt_mul_of_pos_left (by norm_num) hx₁)).ne
    have hpos_pt : ∃ w₀ : ℝ, 0 < (f (y₂ + w₀) - fbar y₂) ^ 2 := by
      by_cases h0 : f (y₂ + 0) = fbar y₂
      · refine ⟨1, sq_pos_of_ne_zero fun h1 ↦ ?_⟩
        exact hne (h0.trans (sub_eq_zero.mp h1).symm)
      · exact ⟨0, sq_pos_of_ne_zero (sub_ne_zero.mpr h0)⟩
    rcases hpos_pt with ⟨w₀, hw₀⟩
    have hsupp :
        Function.support (fun w : ℝ ↦ (f (y₂ + w) - fbar y₂) ^ 2) =
          (fun w : ℝ ↦ (f (y₂ + w) - fbar y₂) ^ 2) ⁻¹' Set.Ioi 0 := by
      ext w
      simp [sq_pos_iff]
    have hopen : IsOpen (Function.support (fun w : ℝ ↦ (f (y₂ + w) - fbar y₂) ^ 2)) := by
      rw [hsupp]
      exact isOpen_Ioi.preimage (((hf_cont.comp (by fun_prop)).sub continuous_const).pow 2)
    have hvol_pos : 0 < volume (Function.support (fun w : ℝ ↦ (f (y₂ + w) - fbar y₂) ^ 2)) :=
      hopen.measure_pos volume ⟨w₀, ne_of_gt hw₀⟩
    have h_ac : volume ≪ νδ := gaussianReal_absolutelyContinuous' 0 hδ
    exact pos_iff_ne_zero.mpr fun hzero ↦ hvol_pos.ne' (h_ac hzero)
  have hconv_eq : ν₁ = ν₂ ∗ νδ := by
    dsimp only [ν₁, ν₂, νδ]
    rw [gaussianReal_conv_gaussianReal, zero_add, ht₁_eq]
  have hinner_id (u z₂ : ℝ) :
      ∫ w : ℝ, (u - f (u + z₂ + w)) ^ 2 ∂νδ = (u - fbar (u + z₂)) ^ 2 + V (u + z₂) := by
    have h1 :
        (fun w : ℝ ↦ (u - f (u + z₂ + w)) ^ 2) =
          fun w : ℝ ↦
            ((u - fbar (u + z₂)) ^ 2 -
              2 * (u - fbar (u + z₂)) * (f (u + z₂ + w) - fbar (u + z₂))) +
              (f (u + z₂ + w) - fbar (u + z₂)) ^ 2 := by
      ext w
      ring
    have hint_diff : Integrable (fun w : ℝ ↦ f (u + z₂ + w) - fbar (u + z₂)) νδ :=
      (hf_int (u + z₂)).sub (integrable_const _)
    have hint_lin :
        Integrable (fun w : ℝ ↦
          (u - fbar (u + z₂)) ^ 2 -
            2 * (u - fbar (u + z₂)) * (f (u + z₂ + w) - fbar (u + z₂))) νδ :=
      (integrable_const _).sub (hint_diff.const_mul (2 * (u - fbar (u + z₂))))
    have hmean0 :
        ∫ w : ℝ, 2 * (u - fbar (u + z₂)) * (f (u + z₂ + w) - fbar (u + z₂)) ∂νδ = 0 := by
      rw [integral_const_mul, integral_sub (hf_int (u + z₂)) (integrable_const _)]
      have hc : ∫ _ : ℝ, fbar (u + z₂) ∂νδ = fbar (u + z₂) := by simp
      rw [hc]
      change 2 * (u - fbar (u + z₂)) * (fbar (u + z₂) - fbar (u + z₂)) = 0
      ring
    rw [h1, integral_add hint_lin (hV_int (u + z₂) (fbar (u + z₂)) (hfbar_abs _)),
      integral_sub (integrable_const _) (hint_diff.const_mul _), hmean0, sub_zero]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hmmse1_eval :
      InformationTheory.gaussianMMSE μ memLp_id_two_rademacherMeasure ht₁ =
        ∫ p : ℝ × ℝ, (p.1 - fbar (p.1 + p.2)) ^ 2 ∂(μ.prod ν₂) +
          ∫ p : ℝ × ℝ, V (p.1 + p.2) ∂(μ.prod ν₂) := by
    rw [gaussianMMSE_rademacher_eq_integral_sq ht₁]
    have hfx (y : ℝ) : Real.tanh ((t₁ : ℝ)⁻¹ * y) = f y := by simp [f, hx₁_eq]
    simp_rw [hfx]
    have hint1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - f (p.1 + p.2)) ^ 2) (μ.prod ν₁) := by
      simpa [f] using integrable_tanh_mul_prod x₁ t₁
    rw [integral_prod _ hint1]
    dsimp only
    have hstep (u : ℝ) :
        ∫ z₁ : ℝ, (u - f (u + z₁)) ^ 2 ∂ν₁ =
          ∫ z₂ : ℝ, ((u - fbar (u + z₂)) ^ 2 + V (u + z₂)) ∂ν₂ := by
      rw [hconv_eq, Measure.conv]
      have hcont_q : Continuous (fun z₁ : ℝ ↦ (u - f (u + z₁)) ^ 2) :=
        (continuous_const.sub (hf_cont.comp (by fun_prop))).pow 2
      rw [integral_map measurable_add.aemeasurable hcont_q.aestronglyMeasurable]
      have hint_q : Integrable (fun q : ℝ × ℝ ↦ (u - f (u + (q.1 + q.2))) ^ 2) (ν₂.prod νδ) := by
        refine Integrable.of_bound
          (((continuous_const.sub (hf_cont.comp (by fun_prop))).pow 2).comp
            continuous_add).aestronglyMeasurable ((|u| + 1) ^ 2) (ae_of_all _ fun q ↦ ?_)
        have hsub : |u - f (u + (q.1 + q.2))| ≤ |u| + 1 :=
          (abs_sub _ _).trans (add_le_add le_rfl (hf_abs _))
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [abs_le.mp hsub]
      rw [integral_prod _ hint_q]
      refine integral_congr_ae (ae_of_all _ fun z₂ ↦ ?_)
      simpa [add_assoc] using hinner_id u z₂
    simp_rw [hstep]
    have hint_fbar_prod :
        Integrable (fun p : ℝ × ℝ ↦ (p.1 - fbar (p.1 + p.2)) ^ 2) (μ.prod ν₂) := by
      have hp1 := memLp_id_two_rademacherMeasure.comp_measurePreserving
        (measurePreserving_fst (ν := ν₂))
      have hfb := hmem_fbar.comp_measurePreserving ⟨measurable_add, rfl⟩
      simpa using (hp1.sub hfb).integrable_sq
    have hint_V_prod : Integrable (fun p : ℝ × ℝ ↦ V (p.1 + p.2)) (μ.prod ν₂) :=
      Integrable.of_bound (hV_cont.comp continuous_add).aestronglyMeasurable 4
        (ae_of_all _ fun p ↦ hV_bound (p.1 + p.2))
    have hint_sum :
        Integrable (fun p : ℝ × ℝ ↦ (p.1 - fbar (p.1 + p.2)) ^ 2 + V (p.1 + p.2))
          (μ.prod ν₂) :=
      hint_fbar_prod.add hint_V_prod
    have hprod_sum :
        ∫ x, ∫ z₂, ((x - fbar (x + z₂)) ^ 2 + V (x + z₂)) ∂ν₂ ∂μ =
          ∫ p : ℝ × ℝ, ((p.1 - fbar (p.1 + p.2)) ^ 2 + V (p.1 + p.2)) ∂(μ.prod ν₂) :=
      (integral_prod _ hint_sum).symm
    rw [hprod_sum, integral_add hint_fbar_prod hint_V_prod]
  have hint_V_prod : Integrable (fun p : ℝ × ℝ ↦ V (p.1 + p.2)) (μ.prod ν₂) :=
    Integrable.of_bound (hV_cont.comp continuous_add).aestronglyMeasurable 4
      (ae_of_all _ fun p ↦ hV_bound (p.1 + p.2))
  have hV_int_pos : 0 < ∫ p : ℝ × ℝ, V (p.1 + p.2) ∂(μ.prod ν₂) := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun p ↦ (hV_pos _).le) hint_V_prod]
    have hsupp : Function.support (fun p : ℝ × ℝ ↦ V (p.1 + p.2)) = Set.univ := by
      ext p
      simp [(hV_pos (p.1 + p.2)).ne']
    rw [hsupp, measure_univ]
    exact one_pos
  rw [hx₁_eq, hx₂_eq, bpskAWGNMMSE_eq_gaussianMMSE ht₁, bpskAWGNMMSE_eq_gaussianMMSE ht₂]
  linarith [hle_mmse, hmmse1_eval, hV_int_pos]

/-- `bpskAWGNMMSE` is strictly antitone on `[0, ∞)`. -/
theorem bpskAWGNMMSE_strictAntiOn : StrictAntiOn bpskAWGNMMSE (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  rcases eq_or_lt_of_le hx₁ with rfl | hpos
  · simpa using bpskAWGNMMSE_lt_one hlt
  · exact bpskAWGNMMSE_strictAnti_pos hpos hlt

/-- In the high-SNR limit `x → ∞`, `bpskAWGNMMSE x → 0`. -/
theorem tendsto_bpskAWGNMMSE_atTop :
    Tendsto bpskAWGNMMSE atTop (nhds 0) := by
  have hzero : ∫ _ : ℝ, (0 : ℝ) ∂(gaussianReal 0 1) = 0 := by simp
  rw [← hzero, tendsto_congr (fun x ↦ bpskAWGNMMSE_def x)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ)) ?_ ?_
    (integrable_const 2) ?_
  · refine Eventually.of_forall fun x ↦ ?_
    exact (continuous_const.sub (continuous_real_tanh.comp (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ae_of_all _ fun ζ ↦ ?_
    exact (one_sub_tanh_bounds (x + ζ * Real.sqrt x)).2.2
  · refine ae_of_all _ fun ζ ↦ ?_
    have harg : Tendsto (fun x : ℝ ↦ x + ζ * Real.sqrt x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨max (2 * M) (4 * ζ ^ 2), fun x hx ↦ ?_⟩
      have hx_ge_M : 2 * M ≤ x := (le_max_left _ _).trans hx
      have hx_ge_4 : 4 * ζ ^ 2 ≤ x := (le_max_right _ _).trans hx
      have hx_nn : 0 ≤ x := le_trans (by positivity) hx_ge_4
      have hsq : (2 * |ζ|) ^ 2 ≤ x := by
        calc (2 * |ζ|) ^ 2 = 4 * ζ ^ 2 := by rw [mul_pow, sq_abs]; norm_num
          _ ≤ x := hx_ge_4
      have habs_sqrt : 2 * |ζ| ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |ζ|)]
        exact Real.sqrt_le_sqrt hsq
      have hmul : |ζ * Real.sqrt x| ≤ x / 2 := by
        rw [abs_mul]
        calc |ζ| * |Real.sqrt x| = |ζ| * Real.sqrt x := by
              rw [abs_of_nonneg (Real.sqrt_nonneg x)]
          _ ≤ (Real.sqrt x / 2) * Real.sqrt x :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)
          _ = (Real.sqrt x * Real.sqrt x) / 2 := by ring
          _ = x / 2 := by rw [Real.mul_self_sqrt hx_nn]
      have hlow : -(x / 2) ≤ ζ * Real.sqrt x := (abs_le.mp hmul).1
      linarith
    have hlim : Tendsto (fun u : ℝ ↦ 1 - Real.tanh u) atTop (nhds 0) := by
      simp_rw [one_sub_tanh_eq]
      have hden : Tendsto (fun u : ℝ ↦ Real.exp (2 * u) + 1) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)).atTop_add
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    exact hlim.comp harg

end Papers.arxiv_2609_00236
