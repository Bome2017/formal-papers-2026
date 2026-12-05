module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   "Regularization operators for identifying the unknown source in the time-fractional
   convection-diffusion-reaction equation", arXiv:2604.03055 (v1),
   https://arxiv.org/abs/2604.03055, DOI: https://doi.org/10.1016/j.jco.2025.102013. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_03055.AppendixBounds
import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
import PaperLib.Analysis.FractionalCalculus.Substantial
import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Classical Existence for the Time-Fractional Convection-Diffusion-Reaction Problem

This module constructs a smooth, non-trivial classical solution `(u, f, y)` of the linear
time-fractional convection-diffusion-reaction initial-boundary value problem
`IsParabolicProblemSolution α ω β ν x₀ u f y` for every admissible choice of physical parameters
`0 < α ≤ 1`, `ω > 0`, `β > 0`, `ν > 0`, and `x₀ > 0` under standard Lean axioms.

The source `canonicalSmoothSource` is a smooth compactly supported bump function supported in
`[1, 2] ⊂ (0, ∞)` that belongs to `H^p(ℝ)` with strictly positive fractional Sobolev norm for
every `p ∈ ℝ`. Using one-sided Paley--Wiener rapid decay estimates, right half-plane Hardy space
inversion, parametric differentiation under the Fourier--Laplace integral, and unilateral Laplace
uniqueness for the Caputo time-fractional derivative, we verify all initial, boundary, regularity,
integrability, and pointwise PDE conditions together with non-vanishing interior observation
`y(t) = u(x₀, t)` in `L²(ℝ)`.

## Main declarations

* `Papers.«arxiv-2604.03055».canonicalSmoothSource`,
  `Papers.«arxiv-2604.03055».canonicalSmoothSourceL2`: smooth causal source supported in `[1, 2]`
  and its `L²(ℝ)` class.
* `Papers.«arxiv-2604.03055».memSobolevHp_canonicalSmoothSource`,
  `Papers.«arxiv-2604.03055».sobolevHpNorm_canonicalSmoothSource_pos`: membership and strict
  positivity of the `H^p(ℝ)` norm of `canonicalSmoothSource` for every `p : ℝ`.
* `Papers.«arxiv-2604.03055».exists_classical_parabolicProblemSolution`: existence of a classical
  solution `(u, canonicalSmoothSource, y)` with non-zero `L²(ℝ)` interior observation `y` for all
  `0 < α ≤ 1` and `ω, β, ν, x₀ > 0`.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`), Section 2.1
  (`\label{Ec_1_Mod}`, `\label{C_I}`, `\label{Cota_u}`, `\label{Med_Ruidosas}`,
  `\label{transpeqn}`) and Section 3.2 (`\label{Boundf}`): classical intended-domain realization
  of `IsParabolicProblemSolution` and `MemSobolevHp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped ENNReal InnerProductSpace Topology

/-! ### Canonical Smooth Causal Source in $H^p(\mathbb{R})$ for All $p \in \mathbb{R}$ -/

/-- Canonical smooth compactly supported causal source $f : \mathbb{R} \to \mathbb{R}$ supported
in $[1, 2] \subset (0, \infty)$ with plateau value $f(3 / 2) = 1$. -/
def canonicalSmoothSource : ℝ → ℝ :=
  PaleyWiener.posBump12Bump

private lemma ofReal_canonicalSmoothSource (t : ℝ) :
    (canonicalSmoothSource t : ℂ) = PaleyWiener.posBump12 t := rfl

/-- `canonicalSmoothSource` vanishes outside `[1, 2]`. -/
theorem canonicalSmoothSource_of_notMem_Icc {t : ℝ} (ht : t ∉ Icc (1 : ℝ) 2) :
    canonicalSmoothSource t = 0 :=
  Complex.ofReal_eq_zero.mp (PaleyWiener.isSupportedOnIcc_posBump12 t ht)

/-- `canonicalSmoothSource` vanishes for all nonpositive times $t \le 0$. -/
theorem canonicalSmoothSource_of_le_zero : ∀ t ≤ 0, canonicalSmoothSource t = 0 :=
  fun t ht ↦ canonicalSmoothSource_of_notMem_Icc fun h : t ∈ Icc 1 2 ↦ by linarith [h.1]

/-- `canonicalSmoothSource` takes the value $1$ at $t = 3 / 2$. -/
theorem canonicalSmoothSource_three_halves : canonicalSmoothSource (3 / 2) = 1 :=
  Complex.ofReal_inj.mp (by simpa [ofReal_canonicalSmoothSource] using
    PaleyWiener.posBump12_three_halves)

open scoped ContDiff in
/-- `canonicalSmoothSource` is infinitely differentiable on $\mathbb{R}$. -/
theorem contDiff_canonicalSmoothSource : ContDiff ℝ ∞ canonicalSmoothSource :=
  PaleyWiener.posBump12Bump.contDiff

/-- `canonicalSmoothSource` is integrable on $\mathbb{R}$. -/
theorem integrable_canonicalSmoothSource : Integrable canonicalSmoothSource volume :=
  contDiff_canonicalSmoothSource.continuous.integrable_of_hasCompactSupport
    PaleyWiener.posBump12Bump.hasCompactSupport

/-- `canonicalSmoothSource` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_canonicalSmoothSource : MemLp canonicalSmoothSource 2 volume :=
  contDiff_canonicalSmoothSource.continuous.memLp_of_hasCompactSupport
    PaleyWiener.posBump12Bump.hasCompactSupport

/-- The $L^2(\mathbb{R}; \mathbb{R})$ equivalence class of `canonicalSmoothSource`. -/
def canonicalSmoothSourceL2 : Lp (α := ℝ) ℝ 2 volume :=
  memLp_canonicalSmoothSource.toLp canonicalSmoothSource

/-- Definitional unfolding of `canonicalSmoothSourceL2`. -/
theorem canonicalSmoothSourceL2_def :
    canonicalSmoothSourceL2 = memLp_canonicalSmoothSource.toLp canonicalSmoothSource := by
  unfold canonicalSmoothSourceL2; rfl

private lemma integrable_posBump12 : Integrable PaleyWiener.posBump12 volume :=
  PaleyWiener.contDiff_posBump12.continuous.integrable_of_hasCompactSupport
    PaleyWiener.isSupportedOnIcc_posBump12.hasCompactSupport

private lemma memLp_posBump12 : MemLp PaleyWiener.posBump12 2 volume :=
  PaleyWiener.contDiff_posBump12.continuous.memLp_of_hasCompactSupport
    PaleyWiener.isSupportedOnIcc_posBump12.hasCompactSupport

private lemma realToComplexL2_canonicalSmoothSourceL2_eq :
    realToComplexL2 canonicalSmoothSourceL2 = memLp_posBump12.toLp PaleyWiener.posBump12 := by
  rw [canonicalSmoothSourceL2_def]
  exact realToComplexL2_toLp memLp_canonicalSmoothSource memLp_posBump12

private lemma fourierIntegral_posBump12_eq (ξ : ℝ) :
    fourierIntegral PaleyWiener.posBump12 ξ =
      (1 / √(2 * Real.pi) : ℂ) *
        PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ)) := by
  rw [fourierIntegral_eq, PaleyWiener.oneSidedLaplace_eq_integral_of_isSupportedOnIcc
    zero_lt_one PaleyWiener.isSupportedOnIcc_posBump12]
  congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by rw [neg_mul])

private lemma continuous_fourierIntegral_posBump12 :
    Continuous (fourierIntegral PaleyWiener.posBump12) := by
  rw [funext fourierIntegral_posBump12_eq]
  exact continuous_const.mul (PaleyWiener.isOneSidedPaleyWienerOn_posBump12.1.continuous.comp
    (continuous_const.mul Complex.continuous_ofReal))

private lemma inv_sqrt_two_pi_ne_zero : (1 / √(2 * Real.pi) : ℂ) ≠ 0 :=
  one_div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))

/-- `canonicalSmoothSourceL2` is a non-zero element of $L^2(\mathbb{R}; \mathbb{R})$. -/
theorem canonicalSmoothSourceL2_ne_zero : canonicalSmoothSourceL2 ≠ 0 := by
  intro h0
  have hae : fourierIntegral PaleyWiener.posBump12 =ᵐ[volume] (0 : ℝ → ℂ) := by
    have h1 := coeFn_fourierL2_toLp integrable_posBump12 memLp_posBump12
    rw [← realToComplexL2_canonicalSmoothSourceL2_eq, h0, map_zero, map_zero] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))
  have hval0 : fourierIntegral PaleyWiener.posBump12 0 = 0 :=
    (continuous_fourierIntegral_posBump12.ae_eq_iff_eq volume continuous_const).mp hae ▸ rfl
  rw [fourierIntegral_posBump12_eq, Complex.ofReal_zero, mul_zero] at hval0
  exact PaleyWiener.oneSidedLaplace_posBump12_zero_ne_zero
    ((mul_eq_zero.mp hval0).resolve_left inv_sqrt_two_pi_ne_zero)

/-- The complexified $L^2(\mathbb{R}; \mathbb{C})$ class of `canonicalSmoothSource` is
non-zero. -/
theorem realToComplexL2_canonicalSmoothSourceL2_ne_zero :
    realToComplexL2 canonicalSmoothSourceL2 ≠ 0 := fun h0 ↦
  canonicalSmoothSourceL2_ne_zero
    (by rw [← norm_eq_zero, ← norm_realToComplexL2, h0, norm_zero])

private lemma norm_oneSidedLaplace_posBump12_right_le (N : ℕ) :
    ∃ C ≥ 0, ∀ s ∈ Complex.closedRightHalfPlane,
      (1 + ‖s‖) ^ N * ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 s‖ ≤ C := by
  obtain ⟨C, hC0, _, hright⟩ :=
    (PaleyWiener.isOneSidedPaleyWienerOn_iff.mp PaleyWiener.isOneSidedPaleyWienerOn_posBump12).2 N
  refine ⟨C, hC0, fun s hs ↦ ?_⟩
  have hs_re : 0 ≤ s.re := Complex.mem_closedRightHalfPlane_iff.mp hs
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))
    (norm_nonneg _)).trans (hright s hs_re)

/-- `canonicalSmoothSource` belongs to the fractional Sobolev space $H^p(\mathbb{R})$ for every
real order $p \in \mathbb{R}$. -/
theorem memSobolevHp_canonicalSmoothSource (p : ℝ) :
    MemSobolevHp p (realToComplexL2 canonicalSmoothSourceL2) := by
  rw [memSobolevHp_iff, realToComplexL2_canonicalSmoothSourceL2_eq]
  let k : ℕ := Nat.ceil (max 0 p)
  obtain ⟨C, _, hC⟩ := norm_oneSidedLaplace_posBump12_right_le (k + 1)
  have hae : (fun ξ : ℝ ↦
        ‖(fourierL2 (memLp_posBump12.toLp PaleyWiener.posBump12) : ℝ → ℂ) ξ‖ ^ 2 *
          (1 + ξ ^ 2) ^ p) =ᵐ[volume]
      fun ξ : ℝ ↦ ‖fourierIntegral PaleyWiener.posBump12 ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p := by
    filter_upwards [coeFn_fourierL2_toLp integrable_posBump12 memLp_posBump12] with ξ hξ
    rw [hξ]
  rw [integrable_congr hae]
  have hcont : Continuous (fun ξ : ℝ ↦
      ‖fourierIntegral PaleyWiener.posBump12 ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p) :=
    (continuous_fourierIntegral_posBump12.norm.pow 2).mul
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  refine (integrable_inv_one_add_sq.const_mul ((2 * Real.pi)⁻¹ * C ^ 2)).mono'
    hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hL : (1 + |ξ|) ^ (k + 1) *
      ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ))‖ ≤ C := by
    simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using
      hC (Complex.I * (ξ : ℂ)) (by simp [Complex.mem_closedRightHalfPlane_iff])
  have hL_sq : (1 + |ξ|) ^ (2 * (k + 1)) *
      ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ))‖ ^ 2 ≤ C ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hL 2
    rwa [mul_pow, ← pow_mul, mul_comm (k + 1) 2] at hsq
  have h1ξ : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by rw [add_sq, sq_abs]; nlinarith [abs_nonneg ξ]
  have hrpow_le : (1 + ξ ^ 2) ^ p ≤ (1 + ξ ^ 2) ^ k := by
    rw [← Real.rpow_natCast (1 + ξ ^ 2) k]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ξ])
      ((le_max_right 0 p).trans (Nat.le_ceil _))
  have hpow_le : (1 + ξ ^ 2) ^ (k + 1) ≤ (1 + |ξ|) ^ (2 * (k + 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1ξ (k + 1)
  have hprod : ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ))‖ ^ 2 *
      (1 + ξ ^ 2) ^ p ≤ C ^ 2 * (1 + ξ ^ 2)⁻¹ := by
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ))‖ ^ 2 *
          (1 + ξ ^ 2) ^ p * (1 + ξ ^ 2)
      _ ≤ ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ))‖ ^ 2 *
            (1 + ξ ^ 2) ^ k * (1 + ξ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)) hpos.le
      _ = (1 + ξ ^ 2) ^ (k + 1) *
            ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ))‖ ^ 2 := by
        rw [pow_succ]; ring
      _ ≤ (1 + |ξ|) ^ (2 * (k + 1)) *
            ‖PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 (Complex.I * (ξ : ℂ))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
      _ ≤ C ^ 2 := hL_sq
  rw [fourierIntegral_posBump12_eq, norm_mul, mul_pow]
  have hpref : ‖(1 / √(2 * Real.pi) : ℂ)‖ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
  rw [hpref, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The fractional Sobolev norm $\|f\|_{H^p(\mathbb{R})}$ of `canonicalSmoothSource` is strictly
positive for every $p \in \mathbb{R}$. -/
theorem sobolevHpNorm_canonicalSmoothSource_pos (p : ℝ) :
    0 < sobolevHpNorm p (realToComplexL2 canonicalSmoothSourceL2) := by
  rw [sobolevHpNorm_def, realToComplexL2_canonicalSmoothSourceL2_eq]
  refine Real.sqrt_pos.mpr ?_
  let g : ℝ → ℝ := fun ξ ↦ ‖fourierIntegral PaleyWiener.posBump12 ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p
  have hae : (fun ξ : ℝ ↦
        ‖(fourierL2 (memLp_posBump12.toLp PaleyWiener.posBump12) : ℝ → ℂ) ξ‖ ^ 2 *
          (1 + ξ ^ 2) ^ p) =ᵐ[volume] g := by
    filter_upwards [coeFn_fourierL2_toLp integrable_posBump12 memLp_posBump12] with ξ hξ
    dsimp [g]; rw [hξ]
  have hint_g : Integrable g volume := by
    refine Integrable.congr ?_ hae
    rw [← realToComplexL2_canonicalSmoothSourceL2_eq, ← memSobolevHp_iff]
    exact memSobolevHp_canonicalSmoothSource p
  rw [integral_congr_ae hae]
  have hg_cont : Continuous g :=
    (continuous_fourierIntegral_posBump12.norm.pow 2).mul
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  have hg0 : 0 < g 0 := by
    dsimp [g]
    have hne : fourierIntegral PaleyWiener.posBump12 0 ≠ 0 := by
      rw [fourierIntegral_posBump12_eq, Complex.ofReal_zero, mul_zero]
      exact mul_ne_zero inv_sqrt_two_pi_ne_zero PaleyWiener.oneSidedLaplace_posBump12_zero_ne_zero
    have hnorm : 0 < ‖fourierIntegral PaleyWiener.posBump12 0‖ := norm_pos_iff.mpr hne
    positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g 0 / 2) (by linarith)
  have hsub : ∀ ξ ∈ Icc (-δ / 2) (δ / 2), g 0 / 2 ≤ g ξ := fun ξ hξ ↦ by
    have hd : dist ξ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hlt := hball hd
    rw [Real.dist_eq, abs_lt] at hlt; linarith [hlt.1]
  have hle1 : ∫ ξ in Icc (-δ / 2) (δ / 2), g 0 / 2 ≤ ∫ ξ in Icc (-δ / 2) (δ / 2), g ξ :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint_g.integrableOn measurableSet_Icc hsub
  have hle2 : ∫ ξ in Icc (-δ / 2) (δ / 2), g ξ ≤ ∫ ξ : ℝ, g ξ :=
    setIntegral_le_integral hint_g (.of_forall fun ξ ↦ by dsimp [g]; positivity)
  have hval : ∫ _ in Icc (-δ / 2) (δ / 2), g 0 / 2 = δ * (g 0 / 2) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  linarith [mul_pos hδ (half_pos hg0)]

/-! ### Inverse Fourier--Laplace Bridge on `closedRightHalfPlane` -/

private def invFourierLaplace (Φ : ℂ → ℂ) (t : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
    ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * Φ (Complex.I * (ξ : ℂ))

private lemma norm_exp_I_mul_mul (ξ t : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (ξ * t)

private def IsHardyQuadDecay (C : ℝ) (Φ : ℂ → ℂ) : Prop :=
  0 ≤ C ∧ ContinuousOn Φ Complex.closedRightHalfPlane ∧
    DifferentiableOn ℂ Φ Complex.openRightHalfPlane ∧
    ∀ s ∈ Complex.closedRightHalfPlane, ‖Φ s‖ ≤ C / (1 + ‖s‖) ^ 2

private lemma norm_imagAxis_le_of_isHardyQuadDecay {C : ℝ} {Φ : ℂ → ℂ}
    (hΦ : IsHardyQuadDecay C Φ) (ξ : ℝ) :
    ‖Φ (Complex.I * (ξ : ℂ))‖ ≤ C * (1 + ξ ^ 2)⁻¹ := by
  have hb := hΦ.2.2.2 (Complex.I * (ξ : ℂ)) (by simp [Complex.mem_closedRightHalfPlane_iff])
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hb
  rw [← div_eq_mul_inv]
  have h1ξ : 1 + ξ ^ 2 ≤ (1 + |ξ|) ^ 2 := by rw [add_sq, sq_abs]; nlinarith [abs_nonneg ξ]
  exact hb.trans (div_le_div_of_nonneg_left hΦ.1 (by positivity) h1ξ)

private lemma continuous_imagAxis_of_isHardyQuadDecay {C : ℝ} {Φ : ℂ → ℂ}
    (hΦ : IsHardyQuadDecay C Φ) :
    Continuous (fun ξ : ℝ ↦ Φ (Complex.I * (ξ : ℂ))) :=
  hΦ.2.1.comp_continuous (continuous_const.mul Complex.continuous_ofReal)
    fun _ ↦ by simp [Complex.mem_closedRightHalfPlane_iff]

private lemma integrable_imagAxis_of_isHardyQuadDecay {C : ℝ} {Φ : ℂ → ℂ}
    (hΦ : IsHardyQuadDecay C Φ) :
    Integrable (fun ξ : ℝ ↦ Φ (Complex.I * (ξ : ℂ))) volume :=
  (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_imagAxis_of_isHardyQuadDecay hΦ).aestronglyMeasurable
    (.of_forall fun ξ ↦ norm_imagAxis_le_of_isHardyQuadDecay hΦ ξ)

private lemma continuous_invFourierLaplace {C : ℝ} {Φ : ℂ → ℂ} (hΦ : IsHardyQuadDecay C Φ) :
    Continuous (invFourierLaplace Φ) := by
  refine continuous_const.mul (MeasureTheory.continuous_of_dominated
    (bound := fun ξ : ℝ ↦ C * (1 + ξ ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul C) ?_)
  · intro _
    exact ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
      (continuous_imagAxis_of_isHardyQuadDecay hΦ)).aestronglyMeasurable
  · exact fun t ↦ .of_forall fun ξ ↦ by
      change ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * Φ (Complex.I * (ξ : ℂ))‖ ≤
        C * (1 + ξ ^ 2)⁻¹
      rw [norm_mul, norm_exp_I_mul_mul, one_mul]
      exact norm_imagAxis_le_of_isHardyQuadDecay hΦ ξ
  · exact .of_forall fun _ ↦ by fun_prop

private lemma norm_invFourierLaplace_le {C : ℝ} {Φ : ℂ → ℂ} (hΦ : IsHardyQuadDecay C Φ) (t : ℝ) :
    ‖invFourierLaplace Φ t‖ ≤ (2 * Real.pi)⁻¹ * (C * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹) := by
  rw [invFourierLaplace, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (integrable_inv_one_add_sq.const_mul C) (.of_forall fun ξ ↦ ?_)
  change ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * Φ (Complex.I * (ξ : ℂ))‖ ≤
    C * (1 + ξ ^ 2)⁻¹
  rw [norm_mul, norm_exp_I_mul_mul, one_mul]
  exact norm_imagAxis_le_of_isHardyQuadDecay hΦ ξ

private lemma integral_imagAxis_eq_zero_of_isHardyQuadDecay {C : ℝ} {H : ℂ → ℂ}
    (hH : IsHardyQuadDecay C H) :
    ∫ ξ : ℝ, H (Complex.I * (ξ : ℂ)) = 0 := by
  let F₁ : ℂ → ℂ := fun s ↦ (1 - s) * H s
  have hF₁ : Complex.IsInHalfPlaneHardy F₁ := by
    refine Complex.isInHalfPlaneHardy_of_norm_le_div
      ((continuousOn_const.sub continuousOn_id).mul hH.2.1)
      (((differentiableOn_const 1).sub differentiableOn_id).mul hH.2.2.1) ⟨C, fun s hs ↦ ?_⟩
    have h1s : ‖1 - s‖ ≤ 1 + ‖s‖ := (norm_sub_le 1 s).trans (by simp)
    calc ‖(1 - s) * H s‖
      _ = ‖1 - s‖ * ‖H s‖ := norm_mul _ _
      _ ≤ (1 + ‖s‖) * (C / (1 + ‖s‖) ^ 2) :=
          mul_le_mul h1s (hH.2.2.2 s hs) (norm_nonneg _) (by have := hH.1; positivity)
      _ = C / (1 + ‖s‖) := by
          have hpos : (1 + ‖s‖ : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
  have h1_mem : (1 : ℂ) ∈ Complex.openRightHalfPlane := by
    simp [Complex.mem_openRightHalfPlane_iff]
  have hcauchy := Complex.integral_inv_sub_smul_imagAxisMeasure hF₁ h1_mem
  rw [Complex.integral_imagAxisMeasure_eq, show F₁ 1 = 0 by simp [F₁]] at hcauchy
  have hsimp : (∫ ξ : ℝ, ((1 : ℂ) - Complex.I * (ξ : ℂ))⁻¹ • F₁ (Complex.I * (ξ : ℂ))) =
      ∫ ξ : ℝ, H (Complex.I * (ξ : ℂ)) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hne : (1 : ℂ) - Complex.I * (ξ : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre
    dsimp [F₁]
    exact inv_mul_cancel_left₀ hne _
  rw [hsimp] at hcauchy
  exact (smul_eq_zero.mp hcauchy).resolve_left (inv_ne_zero Real.two_pi_pos.ne')

private lemma invFourierLaplace_of_nonpos {C : ℝ} {Φ : ℂ → ℂ} (hΦ : IsHardyQuadDecay C Φ)
    {t : ℝ} (ht : t ≤ 0) :
    invFourierLaplace Φ t = 0 := by
  let H : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * Φ s
  have hH_cont : ContinuousOn H Complex.closedRightHalfPlane :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_id.mul continuousOn_const)).mul hΦ.2.1
  have hH : IsHardyQuadDecay C H := by
    refine ⟨hΦ.1, hH_cont,
      ((differentiableOn_id.mul (differentiableOn_const (t : ℂ))).cexp).mul hΦ.2.2.1,
      fun s hs ↦ ?_⟩
    have hs_re : 0 ≤ s.re := Complex.mem_closedRightHalfPlane_iff.mp hs
    have hexp : ‖Complex.exp (s * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (s * (t : ℂ)).re = s.re * t := by simp
      rw [hre]; exact mul_nonpos_of_nonneg_of_nonpos hs_re ht
    calc ‖Complex.exp (s * (t : ℂ)) * Φ s‖
      _ = ‖Complex.exp (s * (t : ℂ))‖ * ‖Φ s‖ := norm_mul _ _
      _ ≤ 1 * (C / (1 + ‖s‖) ^ 2) :=
          mul_le_mul hexp (hΦ.2.2.2 s hs) (norm_nonneg _) (by have := hΦ.1; positivity)
      _ = C / (1 + ‖s‖) ^ 2 := one_mul _
  rw [invFourierLaplace, integral_imagAxis_eq_zero_of_isHardyQuadDecay hH, mul_zero]

private lemma memLp_and_halfPlaneLaplace_invFourierLaplace {C : ℝ} {Φ : ℂ → ℂ}
    (hΦ : IsHardyQuadDecay C Φ) :
    MemLp (invFourierLaplace Φ) 2 volume ∧
      ∀ z ∈ Complex.openRightHalfPlane,
        Complex.halfPlaneLaplace (invFourierLaplace Φ) z = Φ z := by
  let gHat : ℝ → ℂ := fun ξ ↦ (1 / √(2 * Real.pi) : ℂ) * Φ (Complex.I * (ξ : ℂ))
  have hg₁ : Integrable gHat volume := (integrable_imagAxis_of_isHardyQuadDecay hΦ).const_mul _
  have hg_cont : Continuous gHat :=
    continuous_const.mul (continuous_imagAxis_of_isHardyQuadDecay hΦ)
  have hg₂ : MemLp gHat 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
    refine (integrable_inv_one_add_sq.const_mul ((2 * Real.pi)⁻¹ * C ^ 2)).mono'
      (hg_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [gHat]
    rw [norm_mul, mul_pow]
    have hpref : ‖(1 / √(2 * Real.pi) : ℂ)‖ ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (by positivity)]
    have hb := norm_imagAxis_le_of_isHardyQuadDecay hΦ ξ
    have hsq : ‖Φ (Complex.I * (ξ : ℂ))‖ ^ 2 ≤ C ^ 2 * (1 + ξ ^ 2)⁻¹ := by
      have h1 : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ξ])
      calc ‖Φ (Complex.I * (ξ : ℂ))‖ ^ 2
        _ ≤ (C * (1 + ξ ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = C ^ 2 * (1 + ξ ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹ := by ring
        _ ≤ C ^ 2 * (1 + ξ ^ 2)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (by have := hΦ.1; positivity)
        _ = C ^ 2 * (1 + ξ ^ 2)⁻¹ := mul_one _
    rw [hpref, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsq_pi : (√(2 * Real.pi) : ℂ) * (√(2 * Real.pi) : ℂ) = (2 * Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.two_pi_pos.le
  have hinv_eq : fourierAntitransformIntegral gHat = invFourierLaplace Φ := by
    ext t
    rw [fourierAntitransformIntegral_eq, invFourierLaplace]
    simp_rw [show ∀ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * gHat ξ =
      (1 / √(2 * Real.pi) : ℂ) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * Φ (Complex.I * (ξ : ℂ))) from
      fun ξ ↦ by dsimp [gHat]; ring, integral_const_mul, ← mul_assoc]
    congr 1
    rw [one_div_mul_one_div, hsq_pi, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hae_inv : (fourierInvL2 (hg₂.toLp gHat) : ℝ → ℂ) =ᵐ[volume] invFourierLaplace Φ :=
    hinv_eq ▸ coeFn_fourierInvL2_toLp hg₁ hg₂
  have hu_mem : MemLp (invFourierLaplace Φ) 2 volume :=
    (Lp.memLp (fourierInvL2 (hg₂.toLp gHat))).ae_eq hae_inv
  refine ⟨hu_mem, fun z hz ↦ ?_⟩
  have hz_re : 0 < z.re := Complex.mem_openRightHalfPlane_iff.mp hz
  have htoLp : hu_mem.toLp (invFourierLaplace Φ) = fourierInvL2 (hg₂.toLp gHat) :=
    Lp.ext (hu_mem.coeFn_toLp.trans hae_inv.symm)
  have hf_u : fourierL2 (hu_mem.toLp (invFourierLaplace Φ)) = hg₂.toLp gHat := by
    rw [htoLp, fourierL2_fourierInvL2]
  let kz : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ)) (fun t ↦ Complex.exp (-star z * (t : ℂ)))
  have hkz₁ : Integrable kz volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_complex_Ioi (by simp [hz_re]) 0)
  have hkz₂ : MemLp kz 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop)),
      show (fun t : ℝ ↦ ‖Complex.exp (-star z * (t : ℂ))‖ ^ 2) =
          fun t : ℝ ↦ Real.exp ((-2 * z.re) * t) by
        ext t; rw [Complex.norm_exp, ← Real.exp_nat_mul]
        simp only [mul_re, neg_re, star_def, conj_re, ofReal_re, conj_im, neg_im, ofReal_im,
          mul_zero, sub_zero, Nat.cast_ofNat]; ring_nf]
    exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hfkz : ∀ ξ : ℝ, fourierIntegral kz ξ =
      (1 / √(2 * Real.pi) : ℂ) * (star z + Complex.I * (ξ : ℂ))⁻¹ := fun ξ ↦ by
    rw [fourierIntegral_eq]
    congr 1
    have hrew : (fun t : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * kz t) =
        Set.indicator (Ioi (0 : ℝ))
          (fun t : ℝ ↦ Complex.exp (-(star z + Complex.I * (ξ : ℂ)) * (t : ℂ))) := by
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht, show kz t = Complex.exp (-star z * (t : ℂ)) from
          indicator_of_mem ht _, ← Complex.exp_add]
        congr 1; ring
      · simp [kz, ht]
    rw [hrew, integral_indicator measurableSet_Ioi,
      integral_exp_mul_complex_Ioi (a := -(star z + Complex.I * (ξ : ℂ))) (by simp [hz_re]) 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  have hinner_t : ⟪hkz₂.toLp kz, hu_mem.toLp (invFourierLaplace Φ)⟫_ℂ =
      Complex.halfPlaneLaplace (invFourierLaplace Φ) z := by
    rw [MeasureTheory.L2.inner_def, Complex.halfPlaneLaplace_def,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [hkz₂.coeFn_toLp, hu_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2, RCLike.inner_apply]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · dsimp only [kz]
      rw [indicator_of_mem ht, indicator_of_mem ht, ← Complex.exp_conj]
      simp only [star_def, map_mul, map_neg, conj_conj, conj_ofReal, mul_comm]
    · simp [kz, ht]
  have hΦ_hardy : Complex.IsInHalfPlaneHardy Φ := by
    refine Complex.isInHalfPlaneHardy_of_norm_le_div hΦ.2.1 hΦ.2.2.1 ⟨C, fun s hs ↦ ?_⟩
    have h1s : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
    exact (hΦ.2.2.2 s hs).trans (div_le_div_of_nonneg_left hΦ.1 (by positivity) h1s)
  have hinner_f : ⟪fourierL2 (hkz₂.toLp kz), fourierL2 (hu_mem.toLp (invFourierLaplace Φ))⟫_ℂ =
      Φ z := by
    rw [hf_u, MeasureTheory.L2.inner_def,
      ← Complex.integral_inv_sub_smul_imagAxisMeasure hΦ_hardy hz,
      Complex.integral_imagAxisMeasure_eq, Complex.real_smul]
    have hae_f : (fun ξ : ℝ ↦
          ⟪(fourierL2 (hkz₂.toLp kz) : ℝ → ℂ) ξ, (hg₂.toLp gHat : ℝ → ℂ) ξ⟫_ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ((z - Complex.I * (ξ : ℂ))⁻¹ * Φ (Complex.I * (ξ : ℂ))) := by
      filter_upwards [coeFn_fourierL2_toLp hkz₁ hkz₂, hg₂.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, hfkz ξ, RCLike.inner_apply]
      dsimp [gHat]
      simp only [map_mul, map_div₀, map_one, conj_ofReal, map_inv₀, map_add, conj_conj, conj_I,
        neg_mul, ← sub_eq_add_neg]
      calc 1 / (√(2 * Real.pi) : ℂ) * Φ (Complex.I * (ξ : ℂ)) *
            (1 / (√(2 * Real.pi) : ℂ) * (z - Complex.I * (ξ : ℂ))⁻¹)
        _ = (1 / (√(2 * Real.pi) : ℂ) * (1 / (√(2 * Real.pi) : ℂ))) *
              ((z - Complex.I * (ξ : ℂ))⁻¹ * Φ (Complex.I * (ξ : ℂ))) := by ring
        _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ((z - Complex.I * (ξ : ℂ))⁻¹ * Φ (Complex.I * (ξ : ℂ))) := by
            rw [one_div_mul_one_div, hsq_pi, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
              Complex.ofReal_ofNat]
    rw [integral_congr_ae hae_f, integral_const_mul]
    simp_rw [smul_eq_mul]
  rw [← hinner_t, ← inner_fourierL2, hinner_f]

private lemma ofReal_re_invFourierLaplace {Φ : ℂ → ℂ}
    (hsym : ∀ ξ : ℝ, Φ (Complex.I * ((-ξ : ℝ) : ℂ)) = star (Φ (Complex.I * (ξ : ℂ)))) (t : ℝ) :
    ((invFourierLaplace Φ t).re : ℂ) = invFourierLaplace Φ t := by
  have hconj : star (invFourierLaplace Φ t) = invFourierLaplace Φ t := by
    rw [invFourierLaplace, Complex.star_def, map_mul, Complex.conj_ofReal, ← integral_conj]
    congr 1
    have hneg := integral_neg_eq_self
      (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * Φ (Complex.I * (ξ : ℂ)))
      volume
    rw [← hneg]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    change star (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * Φ (Complex.I * (ξ : ℂ))) =
      Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * (t : ℂ)) * Φ (Complex.I * ((-ξ : ℝ) : ℂ))
    have hexp : star (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * (t : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1; simp [mul_neg]
    rw [star_mul, hexp, hsym ξ, mul_comm]
  exact Complex.conj_eq_iff_re.mp hconj

private lemma hasDerivAt_re_invFourier_param {F F' : ℝ → ℝ → ℂ} {s : Set ℝ} {r₀ C : ℝ}
    (hs : s ∈ 𝓝 r₀) (hF_cont : ∀ r, Continuous (F r)) (hF_int : Integrable (F r₀) volume)
    (hF'_cont : Continuous (F' r₀))
    (hbound : ∀ ξ : ℝ, ∀ r ∈ s, ‖F' r ξ‖ ≤ C * (1 + ξ ^ 2)⁻¹)
    (hderiv : ∀ ξ : ℝ, ∀ r ∈ s, HasDerivAt (fun r ↦ F r ξ) (F' r ξ) r) :
    HasDerivAt (fun r ↦ ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ ξ : ℝ, F r ξ).re)
      (((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ ξ : ℝ, F' r₀ ξ).re) r₀ := by
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun r ↦ (hF_cont r).aestronglyMeasurable) hF_int
    hF'_cont.aestronglyMeasurable (.of_forall hbound)
    (integrable_inv_one_add_sq.const_mul C) (.of_forall hderiv)).2
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r₀ (hd.const_mul (((2 * Real.pi)⁻¹ : ℝ) : ℂ))

/-! ### Half-Plane Characteristic Symbols and Classical PDE Solution -/

private def lapZ (ν α : ℝ) (s : ℂ) : ℂ := (ν : ℂ) + s ^ (α : ℂ)

private def lapH (ω β ν α : ℝ) (s : ℂ) : ℂ :=
  (-(β : ℂ) + ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s) ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))

private def lapL (s : ℂ) : ℂ := PaleyWiener.oneSidedLaplace PaleyWiener.posBump12 s

private def lapF (ω β ν α x : ℝ) (s : ℂ) : ℂ :=
  (1 - Complex.exp (-lapH ω β ν α s * (x : ℂ))) / lapZ ν α s * lapL s

private def lapFt (ω β ν α x : ℝ) (s : ℂ) : ℂ := s * lapF ω β ν α x s

private def lapG1 (ω β ν α x : ℝ) (s : ℂ) : ℂ :=
  lapH ω β ν α s * Complex.exp (-lapH ω β ν α s * (x : ℂ)) / lapZ ν α s * lapL s

private def lapG2 (ω β ν α x : ℝ) (s : ℂ) : ℂ :=
  -(lapH ω β ν α s) ^ 2 * Complex.exp (-lapH ω β ν α s * (x : ℂ)) / lapZ ν α s * lapL s

private lemma nu_le_re_lapZ {ν α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) : ν ≤ (lapZ ν α s).re := by
  have hs_re : 0 ≤ s.re := Complex.mem_closedRightHalfPlane_iff.mp hs
  dsimp [lapZ]
  suffices h : 0 ≤ (s ^ (α : ℂ)).re by simp [h]
  by_cases hs0 : s = 0
  · subst hs0; rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne')]; simp
  · rw [Complex.cpow_def_of_ne_zero hs0, Complex.exp_re]
    have harg : |s.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hs_re
    have him : (Complex.log s * (α : ℂ)).im = s.arg * α := by
      simp [Complex.mul_im, Complex.log_im]
    rw [him]
    have habs : |s.arg * α| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hα₀]
      calc |s.arg| * α ≤ (Real.pi / 2) * 1 :=
            mul_le_mul harg hα₁ hα₀.le (by positivity)
        _ = Real.pi / 2 := mul_one _
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp habs))

private lemma nu_le_norm_lapZ {ν α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) : ν ≤ ‖lapZ ν α s‖ :=
  (nu_le_re_lapZ hα₀ hα₁ hs).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma lapZ_ne_zero {ν α : ℝ} (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) : lapZ ν α s ≠ 0 :=
  norm_ne_zero_iff.mp (hν.trans_le (nu_le_norm_lapZ hα₀ hα₁ hs)).ne'

private lemma norm_lapZ_le {ν α : ℝ} (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (s : ℂ) :
    ‖lapZ ν α s‖ ≤ (ν + 1) * (1 + ‖s‖) := by
  have hcpow : ‖s ^ (α : ℂ)‖ ≤ 1 + ‖s‖ := by
    by_cases hs0 : s = 0
    · subst hs0; rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne')]; simp
    · rw [Complex.norm_cpow_of_ne_zero hs0]
      simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]
      rcases le_or_gt ‖s‖ 1 with hle | hgt
      · exact (Real.rpow_le_one (norm_nonneg s) hle hα₀.le).trans (by linarith [norm_nonneg s])
      · exact (Real.rpow_le_rpow_of_exponent_le hgt.le hα₁).trans
          (by rw [Real.rpow_one]; linarith)
  calc ‖(ν : ℂ) + s ^ (α : ℂ)‖
    _ ≤ ‖(ν : ℂ)‖ + ‖s ^ (α : ℂ)‖ := norm_add_le _ _
    _ ≤ ν + (1 + ‖s‖) := by rw [Complex.norm_real, Real.norm_of_nonneg hν.le]; linarith
    _ ≤ (ν + 1) * (1 + ‖s‖) := by nlinarith [norm_nonneg s]

private lemma continuousOn_lapZ {ν α : ℝ} (hα₀ : 0 < α) :
    ContinuousOn (lapZ ν α) Complex.closedRightHalfPlane :=
  continuousOn_const.add fun _ hs ↦
    (Complex.continuousAt_cpow_const_of_re_pos
      (Or.inl (Complex.mem_closedRightHalfPlane_iff.mp hs))
      (by simpa using hα₀)).continuousWithinAt

private lemma differentiableOn_lapZ {ν α : ℝ} :
    DifferentiableOn ℂ (lapZ ν α) Complex.openRightHalfPlane :=
  (differentiableOn_const _).add fun _ hs ↦
    (differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr
      (Or.inl (Complex.mem_openRightHalfPlane_iff.mp hs)))).differentiableWithinAt

private lemma re_disc_pos {ω β ν α : ℝ} (hω : 0 < ω) (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    0 < ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s).re := by
  have hre : ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s).re =
      β ^ 2 + 4 * ω * (lapZ ν α s).re := by simp [sq]
  rw [hre]; nlinarith [nu_le_re_lapZ (ν := ν) hα₀ hα₁ hs]

private lemma re_lapH_pos {ω β ν α : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    0 < (lapH ω β ν α s).re := by
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s
  have hΔ_re : β ^ 2 + 4 * ω * ν ≤ Δ.re := by
    have hre : Δ.re = β ^ 2 + 4 * ω * (lapZ ν α s).re := by simp [Δ, sq]
    rw [hre]; nlinarith [nu_le_re_lapZ (ν := ν) hα₀ hα₁ hs]
  have hsqrt : √(β ^ 2 + 4 * ω * ν) ≤ (Δ ^ (1 / 2 : ℂ)).re :=
    (Real.sqrt_le_sqrt hΔ_re).trans (sqrt_re_le_re_cpow_half (re_disc_pos hω hν hα₀ hα₁ hs))
  have hlt : β < √(β ^ 2 + 4 * ω * ν) := by
    have hsq : √(β ^ 2) < √(β ^ 2 + 4 * ω * ν) :=
      Real.sqrt_lt_sqrt (sq_nonneg β) (by nlinarith)
    rwa [Real.sqrt_sq hβ.le] at hsq
  have hrew : lapH ω β ν α s = (((2 * ω)⁻¹ : ℝ) : ℂ) * (-(β : ℂ) + Δ ^ (1 / 2 : ℂ)) := by
    dsimp [lapH, Δ]; push_cast; ring
  rw [hrew, mul_re]
  simp only [ofReal_re, ofReal_im, add_re, neg_re, zero_mul, sub_zero]
  exact mul_pos (inv_pos.mpr (by positivity)) (by linarith)

private lemma lapH_quad_eq {ω β ν α : ℝ} (hω : 0 < ω) (s : ℂ) :
    (ω : ℂ) * lapH ω β ν α s ^ 2 + (β : ℂ) * lapH ω β ν α s - lapZ ν α s = 0 := by
  dsimp [lapH]
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s
  have hΔ : (Δ ^ (1 / 2 : ℂ)) ^ 2 = Δ := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow Δ two_ne_zero
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  calc (ω : ℂ) * ((-(β : ℂ) + Δ ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))) ^ 2 +
        (β : ℂ) * ((-(β : ℂ) + Δ ^ (1 / 2 : ℂ)) / (2 * (ω : ℂ))) - lapZ ν α s
    _ = ((Δ ^ (1 / 2 : ℂ)) ^ 2 - (β : ℂ) ^ 2) / (4 * (ω : ℂ)) - lapZ ν α s := by
        field_simp [hωC]; ring
    _ = 0 := by rw [hΔ]; dsimp [Δ]; field_simp [hωC]; ring

private lemma continuousOn_lapH {ω β ν α : ℝ} (hω : 0 < ω) (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) : ContinuousOn (lapH ω β ν α) Complex.closedRightHalfPlane := by
  have hΔ : ContinuousOn (fun s ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s)
      Complex.closedRightHalfPlane :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_lapZ hα₀))
  have hsqrt : ContinuousOn (fun s ↦ ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s) ^ (1 / 2 : ℂ))
      Complex.closedRightHalfPlane := fun s hs ↦
    ContinuousAt.comp_continuousWithinAt (g := fun w : ℂ ↦ w ^ (1 / 2 : ℂ))
      (f := fun z : ℂ ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α z)
      (Complex.continuousAt_cpow_const_of_re_pos
        (Or.inl (re_disc_pos hω hν hα₀ hα₁ hs).le) (by norm_num))
      (hΔ s hs)
  exact (continuousOn_const.add hsqrt).div_const _

private lemma differentiableOn_lapH {ω β ν α : ℝ} (hω : 0 < ω) (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) : DifferentiableOn ℂ (lapH ω β ν α) Complex.openRightHalfPlane := by
  have hΔ : DifferentiableOn ℂ (fun s ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s)
      Complex.openRightHalfPlane :=
    (differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_lapZ)
  have hsqrt : DifferentiableOn ℂ
      (fun s ↦ ((β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s) ^ (1 / 2 : ℂ))
      Complex.openRightHalfPlane := fun s hs ↦ by
    have hs' := Complex.openRightHalfPlane_subset_closedRightHalfPlane hs
    exact ((hΔ.differentiableAt (Complex.isOpen_openRightHalfPlane.mem_nhds hs)).cpow_const
      (Complex.mem_slitPlane_iff.mpr
        (Or.inl (re_disc_pos hω hν hα₀ hα₁ hs')))).differentiableWithinAt
  exact ((differentiableOn_const _).add hsqrt).div_const _

private lemma exists_norm_lapH_le {ω β ν α : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ CH > 0, ∀ s ∈ Complex.closedRightHalfPlane, ‖lapH ω β ν α s‖ ≤ CH * (1 + ‖s‖) := by
  refine ⟨(β + 1 + β ^ 2 + 4 * ω * (ν + 1)) / (2 * ω), by positivity, fun s _ ↦ ?_⟩
  set Δ : ℂ := (β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s
  have hsqrt_le : ‖Δ ^ (1 / 2 : ℂ)‖ ≤ 1 + ‖Δ‖ := by
    by_cases h0 : Δ = 0
    · rw [h0, Complex.zero_cpow (by norm_num)]; simp
    · rw [Complex.norm_cpow_of_ne_zero h0]
      have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      have him : (1 / 2 : ℂ).im = 0 := by norm_num
      rw [hre, him, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt (norm_nonneg Δ), sq_nonneg (√‖Δ‖ - 1 / 2)]
  have hΔ_le : ‖Δ‖ ≤ (β ^ 2 + 4 * ω * (ν + 1)) * (1 + ‖s‖) := by
    have h1 : ‖Δ‖ ≤ β ^ 2 + 4 * ω * ‖lapZ ν α s‖ :=
      (norm_add_le _ _).trans (by simp [norm_pow, abs_of_pos hω, abs_of_pos hβ])
    nlinarith [norm_lapZ_le hν hα₀ hα₁ s, norm_nonneg s]
  dsimp [lapH]
  rw [norm_div, show ‖(2 * (ω : ℂ))‖ = 2 * ω by simp [abs_of_pos hω], div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 2 * ω)
  have hnum : ‖-(β : ℂ) + Δ ^ (1 / 2 : ℂ)‖ ≤ β + (1 + ‖Δ‖) := by
    refine (norm_add_le _ _).trans ?_
    simpa [abs_of_pos hβ] using add_le_add_left hsqrt_le β
  nlinarith [norm_nonneg s]

private lemma norm_cexp_neg_lapH_mul_le_one {ω β ν α x : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hx : 0 ≤ x) {s : ℂ}
    (hs : s ∈ Complex.closedRightHalfPlane) :
    ‖Complex.exp (-lapH ω β ν α s * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-lapH ω β ν α s * (x : ℂ)).re = -(lapH ω β ν α s).re * x := by simp
  rw [hre]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (re_lapH_pos hω hβ hν hα₀ hα₁ hs).le) hx

private lemma isHardyQuadDecay_div_lapZ_mul_lapL {ν α K : ℝ} (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hK : 0 ≤ K) (m : ℕ) {C_L : ℝ} (hCL0 : 0 ≤ C_L)
    (hCL : ∀ s ∈ Complex.closedRightHalfPlane, (1 + ‖s‖) ^ (m + 2) * ‖lapL s‖ ≤ C_L)
    {Ψ : ℂ → ℂ} (hΨ_cont : ContinuousOn Ψ Complex.closedRightHalfPlane)
    (hΨ_diff : DifferentiableOn ℂ Ψ Complex.openRightHalfPlane)
    (hΨ_bound : ∀ s ∈ Complex.closedRightHalfPlane, ‖Ψ s‖ ≤ K * (1 + ‖s‖) ^ m) :
    IsHardyQuadDecay (K / ν * C_L) (fun s ↦ Ψ s / lapZ ν α s * lapL s) := by
  have hL_diff : Differentiable ℂ lapL := PaleyWiener.isOneSidedPaleyWienerOn_posBump12.1
  refine ⟨by positivity,
    (hΨ_cont.div (continuousOn_lapZ hα₀) fun s hs ↦ lapZ_ne_zero hν hα₀ hα₁ hs).mul
      hL_diff.continuous.continuousOn,
    (hΨ_diff.div differentiableOn_lapZ fun s hs ↦
      lapZ_ne_zero hν hα₀ hα₁ (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)).mul
      hL_diff.differentiableOn,
    fun s hs ↦ ?_⟩
  have hpos : 0 < (1 + ‖s‖) ^ 2 := by positivity
  rw [le_div_iff₀ hpos, norm_mul, norm_div]
  have hdiv : ‖Ψ s‖ / ‖lapZ ν α s‖ ≤ K / ν * (1 + ‖s‖) ^ m := by
    calc ‖Ψ s‖ / ‖lapZ ν α s‖
      _ ≤ (K * (1 + ‖s‖) ^ m) / ν :=
          div_le_div₀ (by positivity) (hΨ_bound s hs) hν (nu_le_norm_lapZ hα₀ hα₁ hs)
      _ = K / ν * (1 + ‖s‖) ^ m := by ring
  calc ‖Ψ s‖ / ‖lapZ ν α s‖ * ‖lapL s‖ * (1 + ‖s‖) ^ 2
    _ ≤ (K / ν * (1 + ‖s‖) ^ m) * ‖lapL s‖ * (1 + ‖s‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)) hpos.le
    _ = K / ν * ((1 + ‖s‖) ^ (m + 2) * ‖lapL s‖) := by rw [pow_add]; ring
    _ ≤ K / ν * C_L := mul_le_mul_of_nonneg_left (hCL s hs) (by positivity)

private lemma conj_sym_lapZ {ν α : ℝ} (hα₀ : 0 < α) (ξ : ℝ) :
    lapZ ν α (Complex.I * ((-ξ : ℝ) : ℂ)) = star (lapZ ν α (Complex.I * (ξ : ℂ))) := by
  dsimp [lapZ]
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · have hpos : 0 < -ξ := neg_pos.mpr hlt
    rw [cpow_I_mul_ofReal_of_nonneg hα₀ hpos.le, cpow_I_mul_ofReal_of_neg hα₀ hlt, abs_neg]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne')]
  · have hneg : -ξ < 0 := neg_lt_zero.mpr hgt
    rw [cpow_I_mul_ofReal_of_neg hα₀ hneg, cpow_I_mul_ofReal_of_nonneg hα₀ hgt.le, abs_neg]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma conj_sym_lapH {ω β ν α : ℝ} (hω : 0 < ω) (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (ξ : ℝ) :
    lapH ω β ν α (Complex.I * ((-ξ : ℝ) : ℂ)) = star (lapH ω β ν α (Complex.I * (ξ : ℂ))) := by
  dsimp [lapH]
  set Δ : ℂ → ℂ := fun s ↦ (β : ℂ) ^ 2 + 4 * (ω : ℂ) * lapZ ν α s
  have hΔ_conj : (starRingEnd ℂ) (Δ (Complex.I * ((-ξ : ℝ) : ℂ))) = Δ (Complex.I * (ξ : ℂ)) := by
    rw [← Complex.star_def, show Δ (Complex.I * ((-ξ : ℝ) : ℂ)) =
      star (Δ (Complex.I * (ξ : ℂ))) by
      dsimp [Δ]; rw [conj_sym_lapZ hα₀ ξ]
      simp only [Complex.star_def, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal],
      star_star]
  have harg : (Δ (Complex.I * ((-ξ : ℝ) : ℂ))).arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    intro ⟨hre, _⟩
    linarith [re_disc_pos (β := β) hω hν hα₀ hα₁
      (s := Complex.I * ((-ξ : ℝ) : ℂ)) (by simp [Complex.mem_closedRightHalfPlane_iff])]
  have hcpow := Complex.cpow_conj (Δ (Complex.I * ((-ξ : ℝ) : ℂ))) (1 / 2 : ℂ) harg
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
  rw [hhalf, hΔ_conj] at hcpow
  dsimp [Δ] at hcpow
  rw [hcpow]
  simp only [map_div₀, map_add, map_neg, map_mul, map_ofNat, Complex.conj_ofReal]

private lemma conj_sym_lapL (ξ : ℝ) :
    lapL (Complex.I * ((-ξ : ℝ) : ℂ)) = star (lapL (Complex.I * (ξ : ℂ))) := by
  have hreal : (fun t : ℝ ↦ Star.star (PaleyWiener.posBump12 t)) = PaleyWiener.posBump12 := by
    ext t; simp [PaleyWiener.posBump12_apply]
  have href := PaleyWiener.oneSidedLaplace_star_eq_schwarzReflect PaleyWiener.posBump12
    (Complex.I * ((-ξ : ℝ) : ℂ))
  rw [hreal, PaleyWiener.schwarzReflect_apply,
    show Star.star (Complex.I * ((-ξ : ℝ) : ℂ)) = Complex.I * (ξ : ℂ) by simp] at href
  exact href

private lemma lapL_one_ne_zero : lapL 1 ≠ 0 := by
  intro h0
  have hre0 : (lapL 1).re = 0 := by rw [h0, zero_re]
  have hint : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ)) * PaleyWiener.posBump12 t) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(1 : ℂ) * (t : ℂ))).mul
        PaleyWiener.contDiff_posBump12.continuous)
      (PaleyWiener.isSupportedOnIcc_posBump12.hasCompactSupport.mul_left)).integrableOn
  have hre_eq : (lapL 1).re = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * canonicalSmoothSource t := by
    dsimp [lapL]; rw [PaleyWiener.oneSidedLaplace_def]
    have hc := (Complex.reCLM.integral_comp_comm hint).symm
    rw [Complex.reCLM_apply] at hc; rw [hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.reCLM_apply, ← ofReal_canonicalSmoothSource,
      show -(1 : ℂ) * (t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_r : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * canonicalSmoothSource t) (Ioi 0) :=
    (Continuous.integrable_of_hasCompactSupport
      ((Real.continuous_exp.comp continuous_neg).mul contDiff_canonicalSmoothSource.continuous)
      (PaleyWiener.posBump12Bump.hasCompactSupport.mul_left)).integrableOn
  have hsub : Icc (5 / 4 : ℝ) (7 / 4) ⊆ Ioi 0 :=
    fun _ ht ↦ lt_of_lt_of_le (by norm_num) ht.1
  have hle1 : ∫ _ in Icc (5 / 4 : ℝ) (7 / 4), Real.exp (-2) ≤
      ∫ t in Icc (5 / 4 : ℝ) (7 / 4), Real.exp (-t) * canonicalSmoothSource t := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_r.mono_set hsub)
      measurableSet_Icc fun t ht ↦ ?_
    have h1 : canonicalSmoothSource t = 1 :=
      Complex.ofReal_inj.mp (PaleyWiener.posBump12_eq_one_of_mem_Icc ht)
    rw [h1, mul_one]; exact Real.exp_le_exp.mpr (by linarith [ht.2])
  have hle2 : ∫ t in Icc (5 / 4 : ℝ) (7 / 4), Real.exp (-t) * canonicalSmoothSource t ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * canonicalSmoothSource t :=
    setIntegral_mono_set hint_r
      (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le PaleyWiener.posBump12Bump.nonneg)
      (Eventually.of_forall hsub)
  have hval : ∫ _ in Icc (5 / 4 : ℝ) (7 / 4), Real.exp (-2) = (1 / 2 : ℝ) * Real.exp (-2) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
  linarith [Real.exp_pos (-2 : ℝ)]

private def parabolicSolU (α ω β ν x t : ℝ) : ℝ :=
  if x < 0 then 0 else (invFourierLaplace (lapF ω β ν α x) t).re

private lemma memLp_exp_neg_mul_of_linear_growth {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0))
    {K : ℝ} (hK : 0 ≤ K) (hg_le : ∀ t > 0, |g t| ≤ K * (1 + t)) :
    MemLp (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (g t : ℂ)) 2 (volume.restrict (Ioi 0)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (g t : ℂ)) (volume.restrict (Ioi 0)) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn hg_cont)).aestronglyMeasurable
      measurableSet_Ioi
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (4 * K ^ 2)).mono'
    (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  have h1t : 1 + t ≤ 2 * Real.exp (t / 2) := by
    linarith [Real.add_one_le_exp (t / 2)]
  have hprod : Real.exp (-t) * |g t| ≤ 2 * K * Real.exp (-t / 2) := by
    calc Real.exp (-t) * |g t|
      _ ≤ Real.exp (-t) * (K * (1 + t)) :=
          mul_le_mul_of_nonneg_left (hg_le t ht) (Real.exp_pos _).le
      _ ≤ Real.exp (-t) * (K * (2 * Real.exp (t / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1t hK) (Real.exp_pos _).le
      _ = 2 * K * (Real.exp (-t) * Real.exp (t / 2)) := by ring
      _ = 2 * K * Real.exp (-t / 2) := by rw [← Real.exp_add]; congr 2; ring
  calc (Real.exp (-t) * |g t|) ^ 2
    _ ≤ (2 * K * Real.exp (-t / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
    _ = 4 * K ^ 2 * (Real.exp (-t / 2)) ^ 2 := by ring
    _ = 4 * K ^ 2 * Real.exp (-1 * t) := by
        rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma exists_isHardyQuadDecay_lapF {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ {x : ℝ}, 0 ≤ x → IsHardyQuadDecay C (lapF ω β ν α x) := by
  obtain ⟨CL2, hCL2_0, hCL2⟩ := norm_oneSidedLaplace_posBump12_right_le 2
  have hH_cont := continuousOn_lapH (β := β) hω hν hα₀ hα₁
  have hH_diff := differentiableOn_lapH (β := β) hω hν hα₀ hα₁
  refine ⟨2 / ν * CL2, by positivity, fun {x} hx ↦
    isHardyQuadDecay_div_lapZ_mul_lapL hν hα₀ hα₁ zero_le_two 0 hCL2_0 hCL2
      (continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn
        (hH_cont.neg.mul continuousOn_const)))
      ((differentiableOn_const 1).sub ((hH_diff.neg.mul (differentiableOn_const (x : ℂ))).cexp))
      fun s hs ↦ ?_⟩
  rw [pow_zero, mul_one]
  exact (norm_sub_le _ _).trans
    (by rw [norm_one]; linarith [norm_cexp_neg_lapH_mul_le_one hω hβ hν hα₀ hα₁ hx hs])

private lemma exists_isHardyQuadDecay_lapFt {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ {x : ℝ}, 0 ≤ x → IsHardyQuadDecay C (lapFt ω β ν α x) := by
  obtain ⟨CL3, hCL3_0, hCL3⟩ := norm_oneSidedLaplace_posBump12_right_le 3
  have hH_cont := continuousOn_lapH (β := β) hω hν hα₀ hα₁
  have hH_diff := differentiableOn_lapH (β := β) hω hν hα₀ hα₁
  refine ⟨2 / ν * CL3, by positivity, fun {x} hx ↦ ?_⟩
  have h := isHardyQuadDecay_div_lapZ_mul_lapL (Ψ := fun s ↦
      s * (1 - Complex.exp (-lapH ω β ν α s * (x : ℂ))))
    hν hα₀ hα₁ zero_le_two 1 hCL3_0 hCL3
    (continuousOn_id.mul (continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn
      (hH_cont.neg.mul continuousOn_const))))
    (differentiableOn_id.mul ((differentiableOn_const 1).sub
      ((hH_diff.neg.mul (differentiableOn_const (x : ℂ))).cexp)))
    fun s hs ↦ by
      rw [pow_one, norm_mul]
      have hsub : ‖1 - Complex.exp (-lapH ω β ν α s * (x : ℂ))‖ ≤ 2 :=
        (norm_sub_le _ _).trans
          (by rw [norm_one]; linarith [norm_cexp_neg_lapH_mul_le_one hω hβ hν hα₀ hα₁ hx hs])
      calc ‖s‖ * ‖1 - Complex.exp (-lapH ω β ν α s * (x : ℂ))‖
        _ ≤ (1 + ‖s‖) * 2 := mul_le_mul (by linarith) hsub (norm_nonneg _) (by positivity)
        _ = 2 * (1 + ‖s‖) := by ring
  refine ⟨h.1, h.2.1.congr fun s _ ↦ by dsimp [lapFt, lapF]; ring,
    h.2.2.1.congr fun s _ ↦ by dsimp [lapFt, lapF]; ring, fun s hs ↦ ?_⟩
  rw [show lapFt ω β ν α x s =
    (s * (1 - Complex.exp (-lapH ω β ν α s * (x : ℂ)))) / lapZ ν α s * lapL s by
    dsimp [lapFt, lapF]; ring]
  exact h.2.2.2 s hs

private lemma exists_isHardyQuadDecay_lapG1 {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ {x : ℝ}, 0 ≤ x → IsHardyQuadDecay C (lapG1 ω β ν α x) := by
  obtain ⟨CH, hCH_pos, hCH⟩ := exists_norm_lapH_le hω hβ hν hα₀ hα₁
  obtain ⟨CL3, hCL3_0, hCL3⟩ := norm_oneSidedLaplace_posBump12_right_le 3
  have hH_cont := continuousOn_lapH (β := β) hω hν hα₀ hα₁
  have hH_diff := differentiableOn_lapH (β := β) hω hν hα₀ hα₁
  refine ⟨CH / ν * CL3, by positivity, fun {x} hx ↦
    isHardyQuadDecay_div_lapZ_mul_lapL hν hα₀ hα₁ hCH_pos.le 1 hCL3_0 hCL3
      (hH_cont.mul (Complex.continuous_exp.comp_continuousOn
        (hH_cont.neg.mul continuousOn_const)))
      (hH_diff.mul ((hH_diff.neg.mul (differentiableOn_const (x : ℂ))).cexp))
      fun s hs ↦ ?_⟩
  rw [pow_one, norm_mul]
  calc ‖lapH ω β ν α s‖ * ‖Complex.exp (-lapH ω β ν α s * (x : ℂ))‖
    _ ≤ (CH * (1 + ‖s‖)) * 1 :=
        mul_le_mul (hCH s hs) (norm_cexp_neg_lapH_mul_le_one hω hβ hν hα₀ hα₁ hx hs)
          (norm_nonneg _) (by positivity)
    _ = CH * (1 + ‖s‖) := mul_one _

private lemma exists_isHardyQuadDecay_lapG2 {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) :
    ∃ C ≥ 0, ∀ {x : ℝ}, 0 ≤ x → IsHardyQuadDecay C (lapG2 ω β ν α x) := by
  obtain ⟨CH, hCH_pos, hCH⟩ := exists_norm_lapH_le hω hβ hν hα₀ hα₁
  obtain ⟨CL4, hCL4_0, hCL4⟩ := norm_oneSidedLaplace_posBump12_right_le 4
  have hH_cont := continuousOn_lapH (β := β) hω hν hα₀ hα₁
  have hH_diff := differentiableOn_lapH (β := β) hω hν hα₀ hα₁
  refine ⟨CH ^ 2 / ν * CL4, by positivity, fun {x} hx ↦
    isHardyQuadDecay_div_lapZ_mul_lapL hν hα₀ hα₁ (sq_nonneg CH) 2 hCL4_0 hCL4
      ((hH_cont.pow 2).neg.mul (Complex.continuous_exp.comp_continuousOn
        (hH_cont.neg.mul continuousOn_const)))
      ((hH_diff.pow 2).neg.mul ((hH_diff.neg.mul (differentiableOn_const (x : ℂ))).cexp))
      fun s hs ↦ ?_⟩
  rw [norm_mul, norm_neg, norm_pow]
  have hsq : ‖lapH ω β ν α s‖ ^ 2 ≤ CH ^ 2 * (1 + ‖s‖) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hCH s hs) 2
  calc ‖lapH ω β ν α s‖ ^ 2 * ‖Complex.exp (-lapH ω β ν α s * (x : ℂ))‖
    _ ≤ (CH ^ 2 * (1 + ‖s‖) ^ 2) * 1 :=
        mul_le_mul hsq (norm_cexp_neg_lapH_mul_le_one hω hβ hν hα₀ hα₁ hx hs)
          (by positivity) (by positivity)
    _ = CH ^ 2 * (1 + ‖s‖) ^ 2 := mul_one _

private lemma conj_sym_lapF {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hν : 0 < ν)
    (x ξ : ℝ) :
    lapF ω β ν α x (Complex.I * ((-ξ : ℝ) : ℂ)) =
      star (lapF ω β ν α x (Complex.I * (ξ : ℂ))) := by
  dsimp [lapF]
  rw [conj_sym_lapH hω hν hα₀ hα₁ ξ, conj_sym_lapZ hα₀ ξ, conj_sym_lapL ξ]
  simp only [Complex.star_def, map_mul, map_div₀, map_sub, map_one, map_neg,
    ← Complex.exp_conj, Complex.conj_ofReal]

private lemma conj_sym_lapFt {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hν : 0 < ν)
    (x ξ : ℝ) :
    lapFt ω β ν α x (Complex.I * ((-ξ : ℝ) : ℂ)) =
      star (lapFt ω β ν α x (Complex.I * (ξ : ℂ))) := by
  dsimp [lapFt]
  rw [conj_sym_lapF hα₀ hα₁ hω hν x ξ]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, ofReal_neg,
    mul_neg, neg_mul]

private lemma conj_sym_lapG1 {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hν : 0 < ν)
    (x ξ : ℝ) :
    lapG1 ω β ν α x (Complex.I * ((-ξ : ℝ) : ℂ)) =
      star (lapG1 ω β ν α x (Complex.I * (ξ : ℂ))) := by
  dsimp [lapG1]
  rw [conj_sym_lapH hω hν hα₀ hα₁ ξ, conj_sym_lapZ hα₀ ξ, conj_sym_lapL ξ]
  simp only [Complex.star_def, map_mul, map_div₀, map_neg, ← Complex.exp_conj,
    Complex.conj_ofReal]

private lemma conj_sym_lapG2 {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hν : 0 < ν)
    (x ξ : ℝ) :
    lapG2 ω β ν α x (Complex.I * ((-ξ : ℝ) : ℂ)) =
      star (lapG2 ω β ν α x (Complex.I * (ξ : ℂ))) := by
  dsimp [lapG2]
  rw [conj_sym_lapH hω hν hα₀ hα₁ ξ, conj_sym_lapZ hα₀ ξ, conj_sym_lapL ξ]
  simp only [Complex.star_def, map_mul, map_div₀, map_neg, map_pow, ← Complex.exp_conj,
    Complex.conj_ofReal]

private lemma parabolicSolU_of_nonneg {α ω β ν x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    parabolicSolU α ω β ν x t = (invFourierLaplace (lapF ω β ν α x) t).re := by
  simp [parabolicSolU, not_lt.mpr hx]

private lemma ofReal_parabolicSolU_of_nonneg {α ω β ν x : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hν : 0 < ν) (hx : 0 ≤ x) (t : ℝ) :
    (parabolicSolU α ω β ν x t : ℂ) = invFourierLaplace (lapF ω β ν α x) t := by
  rw [parabolicSolU_of_nonneg hx t, ofReal_re_invFourierLaplace (conj_sym_lapF hα₀ hα₁ hω hν x) t]

private lemma hasDerivAt_parabolicSolU_time {α ω β ν x : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx : 0 ≤ x) (t₀ : ℝ) :
    HasDerivAt (parabolicSolU α ω β ν x) ((invFourierLaplace (lapFt ω β ν α x) t₀).re) t₀ := by
  obtain ⟨_, _, hF⟩ := exists_isHardyQuadDecay_lapF hα₀ hα₁ hω hβ hν
  obtain ⟨_, _, hFt⟩ := exists_isHardyQuadDecay_lapFt hα₀ hα₁ hω hβ hν
  have hd := hasDerivAt_re_invFourier_param (s := univ)
    (F := fun t ξ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      lapF ω β ν α x (Complex.I * (ξ : ℂ)))
    (F' := fun t ξ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      lapFt ω β ν α x (Complex.I * (ξ : ℂ)))
    Filter.univ_mem
    (fun t ↦ (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul
      (continuous_imagAxis_of_isHardyQuadDecay (hF hx)))
    (((integrable_imagAxis_of_isHardyQuadDecay (hF hx)).norm).mono'
      (((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (t₀ : ℂ))).mul
        (continuous_imagAxis_of_isHardyQuadDecay (hF hx))).aestronglyMeasurable)
      (.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_I_mul_mul, one_mul]))
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (t₀ : ℂ))).mul
      (continuous_imagAxis_of_isHardyQuadDecay (hFt hx)))
    (fun ξ _ _ ↦ by
      rw [norm_mul, norm_exp_I_mul_mul, one_mul]
      exact norm_imagAxis_le_of_isHardyQuadDecay (hFt hx) ξ)
    (fun ξ t _ ↦ by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (Complex.I * (ξ : ℂ))).cexp.mul_const (lapF ω β ν α x (Complex.I * (ξ : ℂ)))
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, lapFt, mul_assoc,
        mul_left_comm (Complex.exp _)] using h1)
  exact hd.congr_of_eventuallyEq (.of_forall fun t ↦ by rw [parabolicSolU_of_nonneg hx t]; rfl)

private lemma hasDerivAt_re_invFourierLaplace_space {Φ Φ' : ℝ → ℂ → ℂ} {C₀ C₁ t x : ℝ}
    (hx : 0 < x) (hΦ : ∀ r ≥ 0, IsHardyQuadDecay C₀ (Φ r))
    (hΦ' : ∀ r > 0, IsHardyQuadDecay C₁ (Φ' r))
    (hderiv : ∀ ξ : ℝ, ∀ r > 0,
      HasDerivAt (fun r' ↦ Φ r' (Complex.I * (ξ : ℂ))) (Φ' r (Complex.I * (ξ : ℂ))) r) :
    HasDerivAt (fun r ↦ (invFourierLaplace (Φ (max 0 r)) t).re)
      ((invFourierLaplace (Φ' x) t).re) x :=
  hasDerivAt_re_invFourier_param (s := Ioi 0)
    (F := fun x' ξ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      Φ (max 0 x') (Complex.I * (ξ : ℂ)))
    (F' := fun x' ξ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
      Φ' x' (Complex.I * (ξ : ℂ)))
    (Ioi_mem_nhds hx)
    (fun x' ↦ (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul
      (continuous_imagAxis_of_isHardyQuadDecay (hΦ _ (le_max_left 0 x'))))
    (((integrable_imagAxis_of_isHardyQuadDecay (hΦ _ (le_max_left 0 x))).norm).mono'
      (((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul
        (continuous_imagAxis_of_isHardyQuadDecay
          (hΦ _ (le_max_left 0 x)))).aestronglyMeasurable)
      (.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_I_mul_mul, one_mul]))
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))).mul
      (continuous_imagAxis_of_isHardyQuadDecay (hΦ' x hx)))
    (fun ξ x' (hx' : 0 < x') ↦ by
      rw [norm_mul, norm_exp_I_mul_mul, one_mul]
      exact norm_imagAxis_le_of_isHardyQuadDecay (hΦ' x' hx') ξ)
    (fun ξ x' (hx' : 0 < x') ↦ by
      refine ((hderiv ξ x' hx').const_mul
        (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx'] with r (hr : 0 < r)
      rw [max_eq_right hr.le])

private lemma hasDerivAt_parabolicSolU_space {α ω β ν x : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (t : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x' ↦ parabolicSolU α ω β ν x' t)
      ((invFourierLaplace (lapG1 ω β ν α x) t).re) x := by
  obtain ⟨_, _, hF⟩ := exists_isHardyQuadDecay_lapF hα₀ hα₁ hω hβ hν
  obtain ⟨_, _, hG1⟩ := exists_isHardyQuadDecay_lapG1 hα₀ hα₁ hω hβ hν
  have hd := hasDerivAt_re_invFourierLaplace_space (t := t) hx (fun _ hr ↦ hF hr)
    (fun _ hr ↦ hG1 hr.le) fun ξ x' _ ↦ by
      set Hξ := lapH ω β ν α (Complex.I * (ξ : ℂ))
      set Zξ := lapZ ν α (Complex.I * (ξ : ℂ))
      have hexp_d := ((Complex.ofRealCLM.hasDerivAt (x := x')).const_mul (-Hξ)).cexp
      have hfull := (((hasDerivAt_const x' (1 : ℂ)).sub hexp_d).div_const Zξ).mul_const
        (lapL (Complex.I * (ξ : ℂ)))
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply] at hfull
      exact hfull.congr_deriv (by dsimp [lapG1, Hξ, Zξ]; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with r (hr : 0 < r)
  rw [parabolicSolU_of_nonneg hr.le t, max_eq_right hr.le]

private lemma hasDerivAt_deriv_parabolicSolU_space {α ω β ν x : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (t : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (fun x' ↦ parabolicSolU α ω β ν x' t))
      ((invFourierLaplace (lapG2 ω β ν α x) t).re) x := by
  obtain ⟨_, _, hG1⟩ := exists_isHardyQuadDecay_lapG1 hα₀ hα₁ hω hβ hν
  obtain ⟨_, _, hG2⟩ := exists_isHardyQuadDecay_lapG2 hα₀ hα₁ hω hβ hν
  have hd := hasDerivAt_re_invFourierLaplace_space (t := t) hx (fun _ hr ↦ hG1 hr)
    (fun _ hr ↦ hG2 hr.le) fun ξ x' _ ↦ by
      set Hξ := lapH ω β ν α (Complex.I * (ξ : ℂ))
      set Zξ := lapZ ν α (Complex.I * (ξ : ℂ))
      have hexp_d := ((Complex.ofRealCLM.hasDerivAt (x := x')).const_mul (-Hξ)).cexp
      have hfull := ((hexp_d.const_mul Hξ).div_const Zξ).mul_const (lapL (Complex.I * (ξ : ℂ)))
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply] at hfull
      exact hfull.congr_deriv (by dsimp [lapG2, Hξ, Zξ]; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with r (hr : 0 < r)
  rw [(hasDerivAt_parabolicSolU_space hα₀ hα₁ hω hβ hν t hr).deriv, max_eq_right hr.le]

private lemma iteratedDeriv_two_parabolicSolU_space {α ω β ν x : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (t : ℝ) (hx : 0 < x) :
    iteratedDeriv 2 (fun x' ↦ parabolicSolU α ω β ν x' t) x =
      (invFourierLaplace (lapG2 ω β ν α x) t).re := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_parabolicSolU_space hα₀ hα₁ hω hβ hν t hx).deriv]

private lemma continuousWithinAt_parabolicSolU_zero {α ω β ν : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (t : ℝ) :
    ContinuousWithinAt (fun x' ↦ parabolicSolU α ω β ν x' t) (Ici 0) 0 := by
  obtain ⟨CF, _, hF⟩ := exists_isHardyQuadDecay_lapF hα₀ hα₁ hω hβ hν
  let g : ℝ → ℝ := fun x' ↦ (invFourierLaplace (lapF ω β ν α (max 0 x')) t).re
  have hg_cont : Continuous g := by
    refine Complex.continuous_re.comp (continuous_const.mul
      (MeasureTheory.continuous_of_dominated
        (bound := fun ξ : ℝ ↦ CF * (1 + ξ ^ 2)⁻¹) ?_ ?_
        (integrable_inv_one_add_sq.const_mul _) ?_))
    · exact fun x' ↦ (((by fun_prop : Continuous fun ξ : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)))).mul
        (continuous_imagAxis_of_isHardyQuadDecay
          (hF (le_max_left 0 x')))).aestronglyMeasurable
    · exact fun x' ↦ .of_forall fun ξ ↦ by
        change ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
          lapF ω β ν α (max 0 x') (Complex.I * (ξ : ℂ))‖ ≤ _
        rw [norm_mul, norm_exp_I_mul_mul, one_mul]
        exact norm_imagAxis_le_of_isHardyQuadDecay (hF (le_max_left 0 x')) ξ
    · refine .of_forall fun _ ↦ Continuous.mul continuous_const ?_
      dsimp [lapF]
      exact ((continuous_const.sub (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.max continuous_id))))).div_const _).mul continuous_const
  exact hg_cont.continuousWithinAt.congr
    (fun x' (hx' : 0 ≤ x') ↦ by dsimp [g]; rw [parabolicSolU_of_nonneg hx' t, max_eq_right hx'])
    (by dsimp [g]; rw [parabolicSolU_of_nonneg le_rfl t, max_self])

private lemma continuousOn_and_memLp_damped_caputo_parabolicSolU {α ω β ν x : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx : 0 ≤ x) :
    ContinuousOn (caputoTimeDeriv α (parabolicSolU α ω β ν x)) (Ioi 0) ∧
      MemLp (fun s ↦ (Real.exp (-s) : ℂ) * (caputoTimeDeriv α (parabolicSolU α ω β ν x) s : ℂ))
        2 (volume.restrict (Ioi 0)) := by
  obtain ⟨CFt, hCFt0, hFt⟩ := exists_isHardyQuadDecay_lapFt hα₀ hα₁ hω hβ hν
  let u := parabolicSolU α ω β ν x
  let lhs := caputoTimeDeriv α u
  have hut_eq : ∀ s, deriv u s = (invFourierLaplace (lapFt ω β ν α x) s).re :=
    fun s ↦ (hasDerivAt_parabolicSolU_time hα₀ hα₁ hω hβ hν hx s).deriv
  have hut_cont : Continuous (deriv u) := by
    rw [funext hut_eq]
    exact Complex.continuous_re.comp (continuous_invFourierLaplace (hFt hx))
  have hlhs_cont : ContinuousOn lhs (Ioi 0) := by
    by_cases hα1 : α = 1
    · subst hα1
      rw [show lhs = deriv u from funext (caputoTimeDeriv_one u)]
      exact hut_cont.continuousOn
    · have hα_lt : α < 1 := lt_of_le_of_ne hα₁ hα1
      rw [show lhs = MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv u) from
        funext fun s ↦ (caputoTimeDeriv_of_ne_one hα1 u s).trans
          (MeasureTheory.caputoDeriv_def α 0 u s)]
      intro s (hs : 0 < s)
      have hc := MeasureTheory.continuousOn_riemannLiouvilleIntegral (α := 1 - α)
        (a := 0) (b := s + 1) (by linarith) (by linarith) hut_cont.continuousOn
      exact (hc.continuousAt (Icc_mem_nhds hs (by linarith))).continuousWithinAt
  refine ⟨hlhs_cont, ?_⟩
  let Mut : ℝ := (2 * Real.pi)⁻¹ * (CFt * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)
  have hI0 : 0 ≤ ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ := integral_nonneg fun _ ↦ by positivity
  have hMut0 : 0 ≤ Mut := by positivity
  have hut_le : ∀ s : ℝ, |deriv u s| ≤ Mut := fun s ↦ by
    rw [hut_eq s]
    exact (Complex.abs_re_le_norm _).trans (norm_invFourierLaplace_le (hFt hx) s)
  by_cases hα1 : α = 1
  · subst hα1
    refine memLp_exp_neg_mul_of_linear_growth hlhs_cont hMut0 fun s hs ↦ ?_
    rw [caputoTimeDeriv_one]
    exact (hut_le s).trans (le_mul_of_one_le_right hMut0 (by linarith [show 0 < s from hs]))
  · have hα_lt : α < 1 := lt_of_le_of_ne hα₁ hα1
    have hG_pos : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
    refine memLp_exp_neg_mul_of_linear_growth hlhs_cont (div_nonneg hMut0 hG_pos.le) fun s hs ↦ ?_
    rw [caputoTimeDeriv_of_ne_one hα1, MeasureTheory.caputoDeriv_def, ← Real.norm_eq_abs]
    have hrl := MeasureTheory.norm_riemannLiouvilleIntegral_le (α := 1 - α) (a := 0) (x := s)
      (M := Mut) (f := deriv u) (by linarith) hs.le
      fun τ _ ↦ by rw [Real.norm_eq_abs]; exact hut_le τ
    rw [sub_zero] at hrl
    have hrpow : s ^ (1 - α) ≤ 1 + s := by
      rcases le_or_gt s 1 with hle | hgt
      · exact (Real.rpow_le_one hs.le hle (by linarith)).trans (by linarith)
      · exact (Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : 1 - α ≤ 1)).trans
          (by rw [Real.rpow_one]; linarith)
    calc ‖MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv u) s‖
      _ ≤ Mut * s ^ (1 - α) / Real.Gamma (1 - α + 1) := hrl
      _ ≤ Mut * (1 + s) / Real.Gamma (1 - α + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hMut0) hG_pos.le
      _ = Mut / Real.Gamma (1 - α + 1) * (1 + s) := by ring

private lemma oneSidedLaplace_caputo_parabolicSolU {α ω β ν x : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx : 0 ≤ x) {w : ℂ}
    (hw : w ∈ Complex.openRightHalfPlane) :
    PaleyWiener.oneSidedLaplace
      (fun s ↦ (caputoTimeDeriv α (parabolicSolU α ω β ν x) s : ℂ)) w =
      w ^ (α : ℂ) * lapF ω β ν α x w := by
  obtain ⟨_, _, hF⟩ := exists_isHardyQuadDecay_lapF hα₀ hα₁ hω hβ hν
  obtain ⟨_, _, hFt⟩ := exists_isHardyQuadDecay_lapFt hα₀ hα₁ hω hβ hν
  obtain ⟨hu0_m, hu0_lap⟩ := memLp_and_halfPlaneLaplace_invFourierLaplace (hF hx)
  obtain ⟨hut_m, _⟩ := memLp_and_halfPlaneLaplace_invFourierLaplace (hFt hx)
  let u := parabolicSolU α ω β ν x
  let g : ℝ → ℂ := fun s ↦ (u s : ℂ)
  have hg_eq : g = invFourierLaplace (lapF ω β ν α x) :=
    funext (ofReal_parabolicSolU_of_nonneg hα₀ hα₁ hω hν hx)
  have hut_d : ∀ s, HasDerivAt u ((invFourierLaplace (lapFt ω β ν α x) s).re) s :=
    hasDerivAt_parabolicSolU_time hα₀ hα₁ hω hβ hν hx
  have hg_deriv : deriv g = invFourierLaplace (lapFt ω β ν α x) := by
    ext s
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hut_d s)).deriv
    change deriv g s = _ at hd
    rw [hd, Complex.ofRealCLM_apply,
      ofReal_re_invFourierLaplace (conj_sym_lapFt hα₀ hα₁ hω hν x) s]
  have hg_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)) * g s) (Ioi 0) := by
    rw [hg_eq]
    exact (Complex.integrableOn_mul_exp_neg_of_memLp (hu0_m.restrict (Ioi 0)) hw).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have hg'_int : IntegrableOn (fun s : ℝ ↦ Complex.exp (-w * (s : ℂ)) * deriv g s) (Ioi 0) := by
    rw [hg_deriv]
    exact (Complex.integrableOn_mul_exp_neg_of_memLp (hut_m.restrict (Ioi 0)) hw).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have hg0 : g 0 = 0 := by
    dsimp [g, u]
    rw [parabolicSolU_of_nonneg hx 0, invFourierLaplace_of_nonpos (hF hx) le_rfl, zero_re,
      Complex.ofReal_zero]
  have hg_tendsto : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
    have hc : Continuous g := by rw [hg_eq]; exact continuous_invFourierLaplace (hF hx)
    exact hc.continuousWithinAt.tendsto
  have hg_diff : ∀ s > 0, DifferentiableAt ℝ g s := fun s _ ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hut_d s)).differentiableAt
  have hLP_g : PaleyWiener.oneSidedLaplace g w = lapF ω β ν α x w := by
    rw [hg_eq, PaleyWiener.oneSidedLaplace_def, ← hu0_lap w hw, Complex.halfPlaneLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  by_cases hα1 : α = 1
  · subst hα1
    have heq : (fun s ↦ (caputoTimeDeriv 1 u s : ℂ)) = deriv g := by
      ext s
      rw [caputoTimeDeriv_one, (hut_d s).deriv,
        ofReal_re_invFourierLaplace (conj_sym_lapFt hα₀ hα₁ hω hν x) s, hg_deriv]
    rw [heq, MeasureTheory.oneSidedLaplace_deriv_of_tendsto hg_diff hg_tendsto hg_int hg'_int,
      hg0, sub_zero, Complex.ofReal_one, Complex.cpow_one, hLP_g]
  · have hα_lt : α < 1 := lt_of_le_of_ne hα₁ hα1
    have hut_cont : Continuous (deriv u) := by
      rw [funext fun s ↦ (hut_d s).deriv]
      exact Complex.continuous_re.comp (continuous_invFourierLaplace (hFt hx))
    have heq : (fun s ↦ (caputoTimeDeriv α u s : ℂ)) =
        MeasureTheory.caputoSubstantialDeriv α 0 g := by
      ext s
      rw [caputoTimeDeriv_of_ne_one hα1, MeasureTheory.caputoSubstantialDeriv_lam_zero,
        MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def,
        MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
      have hrl_int := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (α := 1 - α)
        (a := 0) (x := s) (by linarith) hut_cont.continuousOn
      rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl_int
      have hc := (Complex.ofRealCLM.integral_comp_comm hrl_int).symm
      rw [Complex.ofRealCLM_apply] at hc; rw [hc]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul, hg_deriv, (hut_d τ).deriv,
        ofReal_re_invFourierLaplace (conj_sym_lapFt hα₀ hα₁ hω hν x) τ, ← Complex.real_smul]
    have hw_pos : 0 < (w + (0 : ℂ)).re := by
      rw [add_zero]; exact Complex.mem_openRightHalfPlane_iff.mp hw
    rw [heq, MeasureTheory.oneSidedLaplace_caputoSubstantialDeriv hα_lt hw_pos hg_diff
      hg_tendsto hg_int hg'_int, add_zero, hg0, mul_zero, sub_zero, hLP_g]

private lemma parabolicSolU_pde_eq {α ω β ν x t : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω)
    (hβ : 0 < β) (hν : 0 < ν) (hx : 0 < x) (ht : 0 < t) :
    caputoTimeDeriv α (parabolicSolU α ω β ν x) t =
      ω * iteratedDeriv 2 (fun x' ↦ parabolicSolU α ω β ν x' t) x -
        β * deriv (fun x' ↦ parabolicSolU α ω β ν x' t) x -
        ν * parabolicSolU α ω β ν x t + canonicalSmoothSource t := by
  obtain ⟨CF, hCF0, hF⟩ := exists_isHardyQuadDecay_lapF hα₀ hα₁ hω hβ hν
  obtain ⟨CG1, hCG1_0, hG1⟩ := exists_isHardyQuadDecay_lapG1 hα₀ hα₁ hω hβ hν
  obtain ⟨CG2, hCG2_0, hG2⟩ := exists_isHardyQuadDecay_lapG2 hα₀ hα₁ hω hβ hν
  obtain ⟨hlhs_cont, hlhs_mem⟩ :=
    continuousOn_and_memLp_damped_caputo_parabolicSolU hα₀ hα₁ hω hβ hν hx.le
  let u := parabolicSolU α ω β ν
  let rhs : ℝ → ℝ := fun s ↦
    ω * iteratedDeriv 2 (fun x' ↦ u x' s) x - β * deriv (fun x' ↦ u x' s) x -
      ν * u x s + canonicalSmoothSource s
  have hux_eq : ∀ s, deriv (fun x' ↦ u x' s) x = (invFourierLaplace (lapG1 ω β ν α x) s).re :=
    fun s ↦ (hasDerivAt_parabolicSolU_space hα₀ hα₁ hω hβ hν s hx).deriv
  have huxx_eq : ∀ s,
      iteratedDeriv 2 (fun x' ↦ u x' s) x = (invFourierLaplace (lapG2 ω β ν α x) s).re :=
    fun s ↦ iteratedDeriv_two_parabolicSolU_space hα₀ hα₁ hω hβ hν s hx
  have hrhs_cont : Continuous rhs := by
    have hc2 : Continuous (fun s ↦ iteratedDeriv 2 (fun x' ↦ u x' s) x) := by
      rw [funext huxx_eq]
      exact Complex.continuous_re.comp (continuous_invFourierLaplace (hG2 hx.le))
    have hc1 : Continuous (fun s ↦ deriv (fun x' ↦ u x' s) x) := by
      rw [funext hux_eq]
      exact Complex.continuous_re.comp (continuous_invFourierLaplace (hG1 hx.le))
    have hc0 : Continuous (u x) := by
      dsimp [u]; rw [funext (parabolicSolU_of_nonneg hx.le)]
      exact Complex.continuous_re.comp (continuous_invFourierLaplace (hF hx.le))
    exact (((continuous_const.mul hc2).sub (continuous_const.mul hc1)).sub
      (continuous_const.mul hc0)).add contDiff_canonicalSmoothSource.continuous
  let I0 : ℝ := ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ by positivity
  let Brhs : ℝ := ω * ((2 * Real.pi)⁻¹ * (CG2 * I0)) +
    β * ((2 * Real.pi)⁻¹ * (CG1 * I0)) + ν * ((2 * Real.pi)⁻¹ * (CF * I0)) + 1
  have hBrhs : 0 ≤ Brhs := by positivity
  have hrhs_mem : MemLp (fun s ↦ (Real.exp (-s) : ℂ) * (rhs s : ℂ))
      2 (volume.restrict (Ioi 0)) := by
    refine memLp_exp_neg_mul_of_linear_growth hrhs_cont.continuousOn hBrhs fun s hs ↦ ?_
    have hf_le : |canonicalSmoothSource s| ≤ 1 := by
      rw [canonicalSmoothSource, abs_of_nonneg PaleyWiener.posBump12Bump.nonneg]
      exact PaleyWiener.posBump12Bump.le_one
    have h2 := (Complex.abs_re_le_norm _).trans (norm_invFourierLaplace_le (hG2 hx.le) s)
    have h1 := (Complex.abs_re_le_norm _).trans (norm_invFourierLaplace_le (hG1 hx.le) s)
    have h0 := (Complex.abs_re_le_norm _).trans (norm_invFourierLaplace_le (hF hx.le) s)
    rw [← huxx_eq s] at h2; rw [← hux_eq s] at h1
    rw [← show u x s = _ from parabolicSolU_of_nonneg hx.le s] at h0
    have htri : |rhs s| ≤ Brhs := by
      dsimp [rhs, Brhs, I0]
      have ha1 := abs_add_le (ω * iteratedDeriv 2 (fun x' ↦ u x' s) x -
        β * deriv (fun x' ↦ u x' s) x - ν * u x s) (canonicalSmoothSource s)
      have ha2 := abs_sub (ω * iteratedDeriv 2 (fun x' ↦ u x' s) x -
        β * deriv (fun x' ↦ u x' s) x) (ν * u x s)
      have ha3 := abs_sub (ω * iteratedDeriv 2 (fun x' ↦ u x' s) x)
        (β * deriv (fun x' ↦ u x' s) x)
      rw [abs_mul, abs_of_pos hν] at ha2
      rw [abs_mul, abs_of_pos hω, abs_mul, abs_of_pos hβ] at ha3
      dsimp [I0] at *; nlinarith
    exact htri.trans (le_mul_of_one_le_right hBrhs (by linarith))
  have hlap_eq : ∀ z ∈ Complex.openRightHalfPlane,
      Complex.halfPlaneLaplace
          (fun s ↦ (Real.exp (-s) : ℂ) * (caputoTimeDeriv α (u x) s : ℂ)) z =
        Complex.halfPlaneLaplace (fun s ↦ (Real.exp (-s) : ℂ) * (rhs s : ℂ)) z := by
    intro z hz
    set w : ℂ := z + 1
    have hw : w ∈ Complex.openRightHalfPlane := by
      rw [Complex.mem_openRightHalfPlane_iff] at hz ⊢; simp [w]; linarith
    have hw_cl := Complex.openRightHalfPlane_subset_closedRightHalfPlane hw
    have hshift : ∀ g : ℝ → ℂ,
        Complex.halfPlaneLaplace (fun s ↦ (Real.exp (-s) : ℂ) * g s) z =
          PaleyWiener.oneSidedLaplace g w := fun g ↦ by
      rw [Complex.halfPlaneLaplace_def, ← MeasureTheory.oneSidedLaplace_exp_neg_mul 1 g z,
        PaleyWiener.oneSidedLaplace_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul]; ring
    have hone_eq : ∀ g : ℝ → ℂ,
        PaleyWiener.oneSidedLaplace g w = Complex.halfPlaneLaplace g w := fun g ↦ by
      rw [PaleyWiener.oneSidedLaplace_def, Complex.halfPlaneLaplace_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
    rw [hshift, hshift, oneSidedLaplace_caputo_parabolicSolU hα₀ hα₁ hω hβ hν hx.le hw, hone_eq]
    obtain ⟨hu0_m, hu0_lap⟩ := memLp_and_halfPlaneLaplace_invFourierLaplace (hF hx.le)
    obtain ⟨hu1_m, hu1_lap⟩ := memLp_and_halfPlaneLaplace_invFourierLaplace (hG1 hx.le)
    obtain ⟨hu2_m, hu2_lap⟩ := memLp_and_halfPlaneLaplace_invFourierLaplace (hG2 hx.le)
    let m2 := hu2_m.restrict (Ioi (0 : ℝ))
    let m1 := hu1_m.restrict (Ioi (0 : ℝ))
    let m0 := hu0_m.restrict (Ioi (0 : ℝ))
    let mf := memLp_posBump12.restrict (Ioi (0 : ℝ))
    have hrhs_fn : (fun s ↦ (rhs s : ℂ)) =
        ((ω : ℂ) • invFourierLaplace (lapG2 ω β ν α x) -
          (β : ℂ) • invFourierLaplace (lapG1 ω β ν α x) -
          (ν : ℂ) • invFourierLaplace (lapF ω β ν α x) + PaleyWiener.posBump12) := by
      ext s; dsimp [rhs, u]; push_cast
      rw [huxx_eq s, ofReal_re_invFourierLaplace (conj_sym_lapG2 hα₀ hα₁ hω hν x) s,
        hux_eq s, ofReal_re_invFourierLaplace (conj_sym_lapG1 hα₀ hα₁ hω hν x) s,
        ofReal_parabolicSolU_of_nonneg hα₀ hα₁ hω hν hx.le s, ofReal_canonicalSmoothSource]
      simp
    rw [hrhs_fn,
      Complex.halfPlaneLaplace_add (((m2.const_smul (ω : ℂ)).sub
        (m1.const_smul (β : ℂ))).sub (m0.const_smul (ν : ℂ))) mf hw,
      Complex.halfPlaneLaplace_sub ((m2.const_smul (ω : ℂ)).sub (m1.const_smul (β : ℂ)))
        (m0.const_smul (ν : ℂ)) hw,
      Complex.halfPlaneLaplace_sub (m2.const_smul (ω : ℂ)) (m1.const_smul (β : ℂ)) hw,
      Complex.halfPlaneLaplace_smul, Complex.halfPlaneLaplace_smul,
      Complex.halfPlaneLaplace_smul, hu2_lap w hw, hu1_lap w hw, hu0_lap w hw,
      ← hone_eq PaleyWiener.posBump12]
    symm
    change (ω : ℂ) * lapG2 ω β ν α x w - (β : ℂ) * lapG1 ω β ν α x w -
      (ν : ℂ) * lapF ω β ν α x w + lapL w = w ^ (α : ℂ) * lapF ω β ν α x w
    have hZ_ne : lapZ ν α w ≠ 0 := lapZ_ne_zero hν hα₀ hα₁ hw_cl
    have hquad := lapH_quad_eq (β := β) (ν := ν) (α := α) hω w
    dsimp [lapG2, lapG1, lapF, lapZ] at hquad ⊢
    dsimp [lapZ] at hZ_ne
    simp only [neg_mul]; field_simp [hZ_ne]
    linear_combination -Complex.exp (-(lapH ω β ν α w * (x : ℂ))) * lapL w * hquad
  have hae_damped := Complex.ae_eq_Ioi_of_halfPlaneLaplace_eq hlhs_mem hrhs_mem hlap_eq
  have hae_real : caputoTimeDeriv α (u x) =ᵐ[volume.restrict (Ioi 0)] rhs := by
    filter_upwards [hae_damped] with s hs
    have hexp_ne : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact Complex.ofReal_inj.mp (mul_left_cancel₀ hexp_ne hs)
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae_real isOpen_Ioi hlhs_cont
    hrhs_cont.continuousOn ht

/-- For every choice of physical parameters $0 < \alpha \le 1$ and $\omega, \beta, \nu, x_0 > 0$,
the linear time-fractional convection-diffusion-reaction problem admits a smooth non-trivial
classical solution `(u, canonicalSmoothSource, y)` whose interior observation `y` is non-zero in
$L^2(\mathbb{R})$. -/
theorem exists_classical_parabolicProblemSolution {α ω β ν x₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    ∃ (u : ℝ → ℝ → ℝ) (y : ℝ → ℝ)
      (hsol : IsParabolicProblemSolution α ω β ν x₀ u canonicalSmoothSource y),
      (hsol.y_memLp hx₀.le).toLp y ≠ 0 := by
  obtain ⟨CF, _, hF⟩ := exists_isHardyQuadDecay_lapF hα₀ hα₁ hω hβ hν
  obtain ⟨_, _, hFt⟩ := exists_isHardyQuadDecay_lapFt hα₀ hα₁ hω hβ hν
  obtain ⟨CG1, _, hG1⟩ := exists_isHardyQuadDecay_lapG1 hα₀ hα₁ hω hβ hν
  obtain ⟨CG2, _, hG2⟩ := exists_isHardyQuadDecay_lapG2 hα₀ hα₁ hω hβ hν
  have hsol : IsParabolicProblemSolution α ω β ν x₀
      (parabolicSolU α ω β ν) canonicalSmoothSource (parabolicSolU α ω β ν x₀) :=
    { zero_for_nonpos_time := fun x hx t ht ↦ by
        rw [parabolicSolU_of_nonneg hx t, invFourierLaplace_of_nonpos (hF hx) ht, zero_re]
      source_causal := canonicalSmoothSource_of_le_zero
      obs_causal := fun t ht ↦ by
        rw [parabolicSolU_of_nonneg hx₀.le t, invFourierLaplace_of_nonpos (hF hx₀.le) ht, zero_re]
      zero_at_zero_space := fun t _ ↦ by
        rw [parabolicSolU_of_nonneg le_rfl t]
        have h0 : lapF ω β ν α 0 = 0 := by ext s; simp [lapF]
        rw [h0]; simp [invFourierLaplace]
      bounded_nonneg := ⟨(2 * Real.pi)⁻¹ * (CF * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹),
        fun x hx t _ ↦ by
          rw [parabolicSolU_of_nonneg hx t]
          exact (Complex.abs_re_le_norm _).trans (norm_invFourierLaplace_le (hF hx) t)⟩
      obs_eq := fun _ _ ↦ rfl
      pde_eq := fun _ hx _ ht ↦ parabolicSolU_pde_eq hα₀ hα₁ hω hβ hν hx ht
      u_memLp := fun x hx ↦ by
        have hm := (memLp_and_halfPlaneLaplace_invFourierLaplace (hF hx)).1
        rw [show parabolicSolU α ω β ν x =
          fun t ↦ Complex.reCLM (invFourierLaplace (lapF ω β ν α x) t) from
          funext (parabolicSolU_of_nonneg hx)]
        exact Complex.reCLM.comp_memLp' hm
      f_memLp := memLp_canonicalSmoothSource
      time_diff := fun _ hx t ↦
        (hasDerivAt_parabolicSolU_time hα₀ hα₁ hω hβ hν hx t).differentiableAt
      ut_memLp := fun x hx ↦ by
        have hm := (memLp_and_halfPlaneLaplace_invFourierLaplace (hFt hx)).1
        rw [show deriv (parabolicSolU α ω β ν x) =
          fun t ↦ Complex.reCLM (invFourierLaplace (lapFt ω β ν α x) t) from
          funext fun t ↦ (hasDerivAt_parabolicSolU_time hα₀ hα₁ hω hβ hν hx t).deriv]
        exact Complex.reCLM.comp_memLp' hm
      space_cont_zero := fun t _ ↦ continuousWithinAt_parabolicSolU_zero hα₀ hα₁ hω hβ hν t
      space_diff := fun t _ _ hx ↦
        ⟨(hasDerivAt_parabolicSolU_space hα₀ hα₁ hω hβ hν t hx).differentiableAt,
          (hasDerivAt_deriv_parabolicSolU_space hα₀ hα₁ hω hβ hν t hx).differentiableAt⟩
      ux_locally_bounded := fun a _ ha _ ↦
        ⟨max ((2 * Real.pi)⁻¹ * (CG1 * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹))
            ((2 * Real.pi)⁻¹ * (CG2 * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)),
          fun x hxab t _ ↦ by
            have hx : 0 < x := ha.trans hxab.1
            refine ⟨?_, ?_⟩
            · rw [(hasDerivAt_parabolicSolU_space hα₀ hα₁ hω hβ hν t hx).deriv]
              exact ((Complex.abs_re_le_norm _).trans
                (norm_invFourierLaplace_le (hG1 hx.le) t)).trans (le_max_left _ _)
            · rw [iteratedDeriv_two_parabolicSolU_space hα₀ hα₁ hω hβ hν t hx]
              exact ((Complex.abs_re_le_norm _).trans
                (norm_invFourierLaplace_le (hG2 hx.le) t)).trans (le_max_right _ _)⟩ }
  refine ⟨parabolicSolU α ω β ν, parabolicSolU α ω β ν x₀, hsol, fun hy0 ↦ ?_⟩
  have hae_y : parabolicSolU α ω β ν x₀ =ᵐ[volume] (0 : ℝ → ℝ) :=
    (hsol.y_memLp hx₀.le).coeFn_toLp.symm.trans
      (by rw [hy0]; exact Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))
  have hae_yc : invFourierLaplace (lapF ω β ν α x₀) =ᵐ[volume.restrict (Ioi 0)] (0 : ℝ → ℂ) := by
    refine (ae_restrict_of_ae hae_y).mono fun t ht ↦ ?_
    have h1 : (parabolicSolU α ω β ν x₀ t : ℂ) = 0 := by simp [ht]
    rwa [ofReal_parabolicSolU_of_nonneg hα₀ hα₁ hω hν hx₀.le t] at h1
  have h1_mem : (1 : ℂ) ∈ Complex.openRightHalfPlane := by
    simp [Complex.mem_openRightHalfPlane_iff]
  have h1_cl := Complex.openRightHalfPlane_subset_closedRightHalfPlane h1_mem
  have hlap1 := (memLp_and_halfPlaneLaplace_invFourierLaplace (hF hx₀.le)).2 1 h1_mem
  rw [Complex.halfPlaneLaplace_congr_ae hae_yc, Complex.halfPlaneLaplace_zero] at hlap1
  have hre_pos : 0 < (lapH ω β ν α 1 * (x₀ : ℂ)).re := by
    have hre : (lapH ω β ν α 1 * (x₀ : ℂ)).re = (lapH ω β ν α 1).re * x₀ := by simp
    rw [hre]; exact mul_pos (re_lapH_pos hω hβ hν hα₀ hα₁ h1_cl) hx₀
  have hnum_ne : 1 - Complex.exp (-lapH ω β ν α 1 * (x₀ : ℂ)) ≠ 0 := by
    simpa [neg_mul] using one_sub_cexp_neg_ne_zero hre_pos
  exact mul_ne_zero (div_ne_zero hnum_ne (lapZ_ne_zero hν hα₀ hα₁ h1_cl)) lapL_one_ne_zero
    hlap1.symm

end Papers.arxiv_2604_03055
