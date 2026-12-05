module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michaël Cieszyński, "Nonexistence of universal Fourier summation formulas for the degree below the
Hölder threshold α=1/3", arXiv:2607.23598 (arXiv:2607.23598v1), https://arxiv.org/abs/2607.23598.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2607.23598/README.md. -/

public import Papers.arxiv_2607_23598.BlaschkeTestMap
public import Papers.arxiv_2607_23598.FractionalSobolev
public import Papers.arxiv_2607_23598.QuadSum

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.Sobolev.Circle.Multiplier

/-!
# Nonexistence of Universal Fourier Summation Formulas Below the Hölder Threshold $\alpha = 1/3$

Formalizes Proposition 3.2 (`\label{prop:anchored}`), Theorem 1.1 (`\label{thm:main}`), and
Corollary 1.2 (`\label{cor:brezis}`) of Michał Cieszyński, *Nonexistence of universal Fourier
summation formulas for the degree below the Hölder threshold $\alpha = 1/3$*
(`main.tex`, `arXiv:2607.23598v1`).

## Main declarations

* `Papers.«arxiv-2607.23598».anchoredOddDiff`: anchored odd difference sequence
  $m_n = (T_b(z^n F) - T_b(z^{-n} F)) / 2$.
* `Papers.«arxiv-2607.23598».integral_quadSum_mul_translate_sub`,
  `Papers.«arxiv-2607.23598».integral_quadSum_mul_star_translate_sub`: rotation averaging
  identities (`\eqref{eq:rotation-average}`) on `AddCircle (2 * π)`.
* `Papers.«arxiv-2607.23598».exists_smooth_circleHolder_perturbation`: Proposition 3.2
  (`\label{prop:anchored}`, `\eqref{eq:anchored}`), constructing arbitrarily small smooth
  degree-zero perturbations $G$ of $F \in C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)$ with
  quantitative response $|T_b(FG) - T_b(F)| \ge c_F r^3 A(2 m)$.
* `Papers.«arxiv-2607.23598».exists_circleHolder_limsup_gt`,
  `Papers.«arxiv-2607.23598».iSup_limsup_quadSum_sub_deg_eq_top`,
  `Papers.«arxiv-2607.23598».not_forall_tendsto_quadSum_deg`: Theorem 1.1 (`\label{thm:main}`,
  `\eqref{eq:main}`), proving via the Baire category theorem on $C^{0,\alpha}(\mathbb{S}^1;
  \mathbb{S}^1)$ that $\sup_f \limsup_j |T_{b^{(j)}}(f) - \deg f| = \infty$ for $0 < \alpha < 1/3$.
* `Papers.«arxiv-2607.23598».not_exists_isSummationProcess_tendsto_circleHolder`,
  `Papers.«arxiv-2607.23598».not_exists_isSummationProcess_tendsto_circleWsp`: Corollary 1.2
  (`\label{cor:brezis}`), resolving Brezis's Open Problem 5.6 negatively on
  $C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)$ for $0 < \alpha < 1/3$ and on
  $W^{1/p,p}(\mathbb{S}^1; \mathbb{S}^1)$ for $p > 3$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.23598v1`):
* Section 3, Proposition 3.2 (`\label{prop:anchored}`, `\eqref{eq:anchored}`,
  `\eqref{eq:rotation-average}`):
  `anchoredOddDiff`, `integral_quadSum_mul_translate_sub`,
  `integral_quadSum_mul_star_translate_sub`, `exists_smooth_circleHolder_perturbation`.
* Section 1 & Section 3, Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:main}`):
  `exists_circleHolder_limsup_gt`, `iSup_limsup_quadSum_sub_deg_eq_top`,
  `not_forall_tendsto_quadSum_deg`.
* Section 1 & Section 4, Corollary 1.2 (`\label{cor:brezis}`):
  `not_exists_isSummationProcess_tendsto_circleHolder`,
  `not_exists_isSummationProcess_tendsto_circleWsp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23598

open AddCircle Filter MeasureTheory Metric Set TauCeti.HolderSpace Topology
open scoped ComplexConjugate ENNReal NNReal

/-! ### 1. Anchored Odd Difference Sequence and Rotation Averaging (Proposition 3.2) -/

section RotationAveraging

private theorem coe_circleHolder_mul {α : ℝ≥0} (F G : CircleHolder α) :
    ((F * G : CircleHolder α) : AddCircle (2 * Real.pi) → ℂ) =
      (F : AddCircle (2 * Real.pi) → ℂ) * (G : AddCircle (2 * Real.pi) → ℂ) := by
  ext x
  exact CircleHolder.mul_apply F G x

private theorem coe_circleHolder_star {α : ℝ≥0} (F : CircleHolder α) :
    ((star F : CircleHolder α) : AddCircle (2 * Real.pi) → ℂ) =
      star (F : AddCircle (2 * Real.pi) → ℂ) := by
  ext x
  exact CircleHolder.star_apply F x

private theorem isCircleValuedAE_fourier_mul_circleHolder {α : ℝ≥0} (k : ℤ)
    (F : CircleHolder α) :
    IsCircleValuedAE (2 * Real.pi)
      (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier k x * F x) :=
  isCircleValuedAE_iff.mpr (ae_of_all _ fun x ↦ by
    rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, F.norm_apply])

private theorem memLp_fourier_mul_circleHolder {α : ℝ≥0} (k : ℤ) (F : CircleHolder α) :
    MeasureTheory.MemLp
      (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier k x * F x) 2 haarAddCircle := by
  have hcont : Continuous (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier k x * F x) :=
    (_root_.fourier k).continuous.mul F.continuous
  exact ((isCircleValuedAE_fourier_mul_circleHolder k F).memLp_top
    hcont.aestronglyMeasurable).mono_exponent le_top

private theorem norm_toLp_circleHolder {α : ℝ≥0} (G : CircleHolder α) :
    ‖G.memLp_two.toLp G‖ = 1 := by
  have hsq : ‖G.memLp_two.toLp G‖ ^ 2 = 1 := by
    have hinner : inner ℂ (G.memLp_two.toLp G) (G.memLp_two.toLp G) = (1 : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      have hae :
          (fun x : AddCircle (2 * Real.pi) ↦
            inner ℂ (G.memLp_two.toLp G x) (G.memLp_two.toLp G x)) =ᵐ[haarAddCircle]
          fun _ ↦ (1 : ℂ) := by
        filter_upwards [G.memLp_two.coeFn_toLp] with x hx
        rw [hx, inner_self_eq_norm_sq_to_K, G.norm_apply]
        norm_num
      rw [integral_congr_ae hae]
      simp
    rw [inner_self_eq_norm_sq_to_K] at hinner
    simpa only [← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.one_re] using
      congrArg (RCLike.re (K := ℂ)) hinner
  nlinarith [norm_nonneg (G.memLp_two.toLp G)]

/-- Anchored odd difference sequence `m_n = (T_b(z^n F) - T_b(z^{-n} F)) / 2` associated to a
sequence `b : ℤ → ℂ` and a base map `F : CircleHolder α`. -/
@[expose] def anchoredOddDiff {α : ℝ≥0} (b : ℤ → ℂ) (F : CircleHolder α) (n : ℤ) : ℂ :=
  (quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x) -
    quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) x * F x)) / 2

/-- Definitional unfolding of `anchoredOddDiff`. -/
theorem anchoredOddDiff_def {α : ℝ≥0} (b : ℤ → ℂ) (F : CircleHolder α) (n : ℤ) :
    anchoredOddDiff b F n =
      (quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x) -
        quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) x * F x)) / 2 := rfl

/-- The anchored odd difference sequence satisfies `m_{-n} = -m_n`. -/
theorem anchoredOddDiff_neg {α : ℝ≥0} (b : ℤ → ℂ) (F : CircleHolder α) (n : ℤ) :
    anchoredOddDiff b F (-n) = -anchoredOddDiff b F n := by
  simp only [anchoredOddDiff_def, neg_neg]
  ring

/-- If `‖b k‖ ≤ M` for all `k`, then `‖anchoredOddDiff b F n‖ ≤ M` for all `n`. -/
theorem norm_anchoredOddDiff_le {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ} (hb : ∀ k, ‖b k‖ ≤ M)
    (F : CircleHolder α) (n : ℤ) :
    ‖anchoredOddDiff b F n‖ ≤ M := by
  have hterm (k : ℤ) :
      ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier k x * F x)‖ ≤ M :=
    norm_quadSum_le_of_isCircleValuedAE hb (memLp_fourier_mul_circleHolder k F)
      (isCircleValuedAE_fourier_mul_circleHolder k F)
  rw [anchoredOddDiff_def, norm_div, Complex.norm_ofNat]
  calc
    ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x) -
        quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) x * F x)‖ / 2
        ≤ (‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x)‖ +
            ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) x * F x)‖) / 2 := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ (M + M) / 2 := by linarith [hterm n, hterm (-n)]
    _ = M := by ring

private theorem fourierCoeff_translate_addCircle (f : AddCircle (2 * Real.pi) → ℂ)
    (θ : AddCircle (2 * Real.pi)) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ f (x + θ)) n =
      fourierCoeff f n * _root_.fourier n θ := by
  rw [fourierCoeff, fourierCoeff]
  have hshift := integral_add_right_eq_self (μ := haarAddCircle)
    (fun u : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) (u - θ) • f u) θ
  have hcongr :
      (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) x • f (x + θ)) =
      fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) (x + θ - θ) • f (x + θ) := by
    ext x
    rw [add_sub_cancel_right]
  rw [hcongr, hshift]
  have hchar :
      (fun u : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) (u - θ) • f u) =
      fun u : AddCircle (2 * Real.pi) ↦ (_root_.fourier (-n) u • f u) * _root_.fourier n θ := by
    ext u
    simp only [fourier_apply, smul_eq_mul, sub_eq_add_neg, smul_add, neg_smul, smul_neg, neg_neg]
    rw [AddCircle.toCircle_add]
    push_cast
    ring
  rw [hchar, integral_mul_const]

private theorem fourierCoeff_conj_addCircle (g : AddCircle (2 * Real.pi) → ℂ) (m : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ conj (g x)) m = conj (fourierCoeff g (-m)) := by
  rw [fourierCoeff, fourierCoeff, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp only [smul_eq_mul, map_mul, ← RCLike.star_def, ← fourier_neg, neg_neg]

private theorem fourierCoeff_star_translate_addCircle (f : AddCircle (2 * Real.pi) → ℂ)
    (θ : AddCircle (2 * Real.pi)) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ conj (f (x + θ))) (-n) =
      conj (fourierCoeff f n) * _root_.fourier (-n) θ := by
  rw [fourierCoeff_conj_addCircle, neg_neg, fourierCoeff_translate_addCircle, map_mul,
    ← RCLike.star_def, fourier_neg, ← RCLike.star_def]

private theorem hasSum_fourierCoeff_mul_translate {α : ℝ≥0} (F H : CircleHolder α)
    (θ : AddCircle (2 * Real.pi)) (k : ℤ) :
    HasSum
      (fun n : ℤ ↦
        fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n * _root_.fourier n θ *
          fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n))
      (fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * H.translate θ) x) k) := by
  have hprod : (fun x : AddCircle (2 * Real.pi) ↦ (F * H.translate θ) x) =
      (H.translate θ : AddCircle (2 * Real.pi) → ℂ) * (F : AddCircle (2 * Real.pi) → ℂ) := by
    ext x
    simp [mul_comm]
  rw [hprod]
  refine ((H.translate θ).memLp_two.hasSum_fourierCoeff_mul F.memLp_two k).congr_fun fun n ↦ ?_
  have htr : (H.translate θ : AddCircle (2 * Real.pi) → ℂ) =
      fun x : AddCircle (2 * Real.pi) ↦ H (x + θ) := by
    ext x
    exact CircleHolder.translate_apply θ H x
  rw [htr, fourierCoeff_translate_addCircle]

private theorem hasSum_fourierCoeff_mul_star_translate {α : ℝ≥0} (F H : CircleHolder α)
    (θ : AddCircle (2 * Real.pi)) (k : ℤ) :
    HasSum
      (fun n : ℤ ↦
        conj (fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n) * _root_.fourier (-n) θ *
          fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k + n))
      (fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * star (H.translate θ)) x) k) := by
  have hprod : (fun x : AddCircle (2 * Real.pi) ↦ (F * star (H.translate θ)) x) =
      (star (H.translate θ) : AddCircle (2 * Real.pi) → ℂ) *
        (F : AddCircle (2 * Real.pi) → ℂ) := by
    ext x
    simp [mul_comm]
  rw [hprod]
  have hconv := (star (H.translate θ)).memLp_two.hasSum_fourierCoeff_mul F.memLp_two k
  rw [← (Equiv.neg ℤ).hasSum_iff] at hconv
  rw [coe_circleHolder_star] at hconv
  refine hconv.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, sub_neg_eq_add]
  have hst : star (H.translate θ : AddCircle (2 * Real.pi) → ℂ) =
      fun x : AddCircle (2 * Real.pi) ↦ conj (H (x + θ)) := by
    ext x
    change star ((H.translate θ) x) = _
    rw [CircleHolder.translate_apply, RCLike.star_def]
  rw [hst, fourierCoeff_star_translate_addCircle]

private theorem norm_fourierCoeff_circleHolder_le_one {α : ℝ≥0} (F : CircleHolder α) (n : ℤ) :
    ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n‖ ≤ 1 := by
  rw [fourierCoeff]
  calc
    ‖∫ t : AddCircle (2 * Real.pi), _root_.fourier (-n) t • F t ∂haarAddCircle‖
        ≤ ∫ t : AddCircle (2 * Real.pi), ‖_root_.fourier (-n) t • F t‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
    _ = ∫ _t : AddCircle (2 * Real.pi), (1 : ℝ) ∂haarAddCircle := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, F.norm_apply]
    _ = 1 := by simp

private theorem integral_fourier_eq_ite (r : ℤ) :
    (∫ θ : AddCircle (2 * Real.pi), _root_.fourier r θ ∂haarAddCircle) =
      if r = 0 then 1 else 0 := by
  have h0 : fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ)) (-r) =
      ∫ θ : AddCircle (2 * Real.pi), _root_.fourier r θ ∂haarAddCircle := by
    rw [fourierCoeff]
    simp
  have h1 : (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ)) = _root_.fourier 0 := by
    ext x
    simp
  rw [← h0, h1, fourierCoeff_fourier, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

private theorem tsum_norm_sq_fourierCoeff_circleHolder {α : ℝ≥0} (F : CircleHolder α) :
    ∑' n : ℤ, ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 = 1 := by
  have h := tsum_sq_fourierCoeff (F.memLp_two.toLp F)
  have hcoeff :
      (fun n : ℤ ↦ ‖fourierCoeff (F.memLp_two.toLp F) n‖ ^ 2) =
      fun n : ℤ ↦ ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 := by
    ext n
    rw [fourierCoeff_congr_ae F.memLp_two.coeFn_toLp]
  rw [hcoeff] at h
  have hae : (fun x : AddCircle (2 * Real.pi) ↦ ‖F.memLp_two.toLp F x‖ ^ 2) =ᵐ[haarAddCircle]
      fun _ ↦ 1 := by
    filter_upwards [F.memLp_two.coeFn_toLp] with x hx
    rw [hx, F.norm_apply, one_pow]
  rw [h, integral_congr_ae hae]
  simp

private theorem summable_norm_fourierCoeff_of_contDiff {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : ContDiff ℝ ⊤ (fun t : ℝ ↦ f (t : AddCircle (2 * Real.pi)))) :
    Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖) := by
  simpa [TauCeti.CircleSobolev.weight_zero_left] using
    TauCeti.CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
      (hf.of_le le_top) 0

private theorem integral_norm_sq_tsum_fourier (s : ℤ) (hs : s ≠ 0) (a : ℤ → ℂ)
    (ha_norm : Summable (fun n : ℤ ↦ ‖a n‖)) :
    (∫ θ : AddCircle (2 * Real.pi),
        ((‖∑' n : ℤ, a n * _root_.fourier (s * n) θ‖ ^ 2 : ℝ) : ℂ) ∂haarAddCircle) =
      ∑' n : ℤ, ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
  have hprod_sum : Summable (fun p : ℤ × ℤ ↦ ‖a p.1‖ * ‖a p.2‖) :=
    Summable.mul_of_nonneg ha_norm ha_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let g : ℤ × ℤ → AddCircle (2 * Real.pi) → ℂ := fun p θ ↦
    a p.1 * conj (a p.2) * _root_.fourier (s * (p.1 - p.2)) θ
  have hg_expand (θ : AddCircle (2 * Real.pi)) :
      ((‖∑' n : ℤ, a n * _root_.fourier (s * n) θ‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℤ × ℤ, g p θ := by
    have hu_norm : Summable (fun n : ℤ ↦ ‖a n * _root_.fourier (s * n) θ‖) := by
      refine ha_norm.congr fun n ↦ ?_
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hconj_norm : Summable (fun m : ℤ ↦ ‖conj (a m * _root_.fourier (s * m) θ)‖) := by
      refine hu_norm.congr fun m ↦ ?_
      rw [RCLike.norm_conj]
    have hconj : conj (∑' m : ℤ, a m * _root_.fourier (s * m) θ) =
        ∑' m : ℤ, conj (a m * _root_.fourier (s * m) θ) :=
      Complex.conj_tsum _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj,
      tsum_mul_tsum_of_summable_norm hu_norm hconj_norm]
    refine tsum_congr fun p ↦ ?_
    change a p.1 * _root_.fourier (s * p.1) θ * conj (a p.2 * _root_.fourier (s * p.2) θ) =
      a p.1 * conj (a p.2) * _root_.fourier (s * (p.1 - p.2)) θ
    simp only [map_mul, ← fourier_neg, ← RCLike.star_def]
    rw [sub_eq_add_neg, mul_add, mul_neg, fourier_add]
    ring
  have hg_meas (p : ℤ × ℤ) : AEStronglyMeasurable (g p) haarAddCircle :=
    (continuous_const.mul (_root_.fourier (s * (p.1 - p.2))).continuous).aestronglyMeasurable
  have hg_lintegral (p : ℤ × ℤ) :
      ∫⁻ θ : AddCircle (2 * Real.pi), ‖g p θ‖ₑ ∂haarAddCircle =
        ENNReal.ofReal (‖a p.1‖ * ‖a p.2‖) := by
    have hpt : (fun θ : AddCircle (2 * Real.pi) ↦ ‖g p θ‖ₑ) =
        fun _ ↦ ENNReal.ofReal (‖a p.1‖ * ‖a p.2‖) := by
      ext θ
      change ‖a p.1 * conj (a p.2) * _root_.fourier (s * (p.1 - p.2)) θ‖ₑ =
        ENNReal.ofReal (‖a p.1‖ * ‖a p.2‖)
      rw [← ofReal_norm, norm_mul, norm_mul, RCLike.norm_conj, fourier_apply,
        Circle.norm_coe, mul_one]
    rw [hpt, lintegral_const, measure_univ, mul_one]
  have hg_ne_top :
      ∑' p : ℤ × ℤ, ∫⁻ θ : AddCircle (2 * Real.pi), ‖g p θ‖ₑ ∂haarAddCircle ≠ ∞ := by
    simp_rw [hg_lintegral]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      hprod_sum]
    exact ENNReal.ofReal_ne_top
  simp_rw [hg_expand]
  rw [MeasureTheory.integral_tsum hg_meas hg_ne_top]
  have hterm (p : ℤ × ℤ) :
      (∫ θ : AddCircle (2 * Real.pi), g p θ ∂haarAddCircle) =
        if p.1 = p.2 then ((‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
    change (∫ θ : AddCircle (2 * Real.pi),
        a p.1 * conj (a p.2) * _root_.fourier (s * (p.1 - p.2)) θ ∂haarAddCircle) = _
    rw [integral_const_mul, integral_fourier_eq_ite]
    split_ifs with hsub h1 h1
    · rw [h1, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · exfalso
      rcases mul_eq_zero.mp hsub with hs0 | hdiff
      · exact hs hs0
      · exact h1 (sub_eq_zero.mp hdiff)
    · exfalso
      apply hsub
      rw [h1, sub_self, mul_zero]
    · rw [mul_zero]
  simp_rw [hterm]
  have hsum_diag :
      Summable (fun p : ℤ × ℤ ↦ if p.1 = p.2 then ((‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0) := by
    refine Summable.of_norm_bounded hprod_sum fun p ↦ ?_
    split_ifs with h
    · rw [h, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq]
    · rw [norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [hsum_diag.tsum_prod]
  refine tsum_congr fun n ↦ ?_
  dsimp only
  rw [tsum_eq_single n fun m hm ↦ by simp [hm.symm]]
  simp

private theorem integral_norm_sq_fourierCoeff_mul_translate {α : ℝ≥0} (F H : CircleHolder α)
    (hH : Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖)) (k : ℤ) :
    (∫ θ : AddCircle (2 * Real.pi),
        (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * H.translate θ) x) k‖ ^ 2 : ℂ)
      ∂haarAddCircle) =
      ∑' n : ℤ,
        (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) *
          (‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℂ) := by
  let a : ℤ → ℂ := fun n ↦
    fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n *
      fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)
  have ha_norm : Summable (fun n : ℤ ↦ ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hH
    change ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n *
        fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_fourierCoeff_circleHolder_le_one F (k - n))
  have hcoeff (θ : AddCircle (2 * Real.pi)) :
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * H.translate θ) x) k =
        ∑' n : ℤ, a n * _root_.fourier (1 * n) θ := by
    rw [← (hasSum_fourierCoeff_mul_translate F H θ k).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n * _root_.fourier n θ *
        fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n) =
      fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n *
        fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n) *
        _root_.fourier (1 * n) θ
    rw [one_mul]
    ring
  simp_rw [← Complex.ofReal_pow, hcoeff]
  rw [integral_norm_sq_tsum_fourier 1 one_ne_zero a ha_norm]
  refine tsum_congr fun n ↦ ?_
  change ((‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n *
      fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℝ) : ℂ) = _
  rw [norm_mul, mul_pow]
  push_cast
  ring

private theorem integral_norm_sq_fourierCoeff_mul_star_translate {α : ℝ≥0} (F H : CircleHolder α)
    (hH : Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖)) (k : ℤ) :
    (∫ θ : AddCircle (2 * Real.pi),
        (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * star (H.translate θ)) x) k‖ ^ 2 :
          ℂ)
      ∂haarAddCircle) =
      ∑' n : ℤ,
        (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) *
          (‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k + n)‖ ^ 2 : ℂ) := by
  let a : ℤ → ℂ := fun n ↦
    conj (fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n) *
      fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k + n)
  have ha_norm : Summable (fun n : ℤ ↦ ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hH
    change ‖conj (fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n) *
        fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k + n)‖ ≤ _
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_fourierCoeff_circleHolder_le_one F (k + n))
  have hcoeff (θ : AddCircle (2 * Real.pi)) :
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * star (H.translate θ)) x) k =
        ∑' n : ℤ, a n * _root_.fourier ((-1) * n) θ := by
    rw [← (hasSum_fourierCoeff_mul_star_translate F H θ k).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    change conj (fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n) * _root_.fourier (-n) θ *
        fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k + n) =
      conj (fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n) *
        fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k + n) *
        _root_.fourier ((-1) * n) θ
    rw [neg_one_mul]
    ring
  simp_rw [← Complex.ofReal_pow, hcoeff]
  rw [integral_norm_sq_tsum_fourier (-1) (by decide) a ha_norm]
  refine tsum_congr fun n ↦ ?_
  change ((‖conj (fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n) *
      fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k + n)‖ ^ 2 : ℝ) : ℂ) = _
  rw [norm_mul, RCLike.norm_conj, mul_pow]
  push_cast
  ring

private theorem continuous_fourierCoeff_mul_translate {α : ℝ≥0} (F H : CircleHolder α) (k : ℤ) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * H.translate θ) x) k) := by
  have hunif : UniformContinuous (H : AddCircle (2 * Real.pi) → ℂ) :=
    CompactSpace.uniformContinuous_of_continuous H.continuous
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
  rw [dist_eq_norm, fourierCoeff, fourierCoeff, ← integral_sub]
  · calc
      ‖∫ x : AddCircle (2 * Real.pi),
          (_root_.fourier (-k) x • (F * H.translate θ) x -
            _root_.fourier (-k) x • (F * H.translate θ₀) x) ∂haarAddCircle‖
          ≤ ∫ x : AddCircle (2 * Real.pi),
              ‖_root_.fourier (-k) x • (F * H.translate θ) x -
                _root_.fourier (-k) x • (F * H.translate θ₀) x‖ ∂haarAddCircle :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _x : AddCircle (2 * Real.pi), (ε / 2) ∂haarAddCircle := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [← smul_sub, norm_smul, fourier_apply, Circle.norm_coe, one_mul,
              CircleHolder.mul_apply, CircleHolder.mul_apply, CircleHolder.translate_apply,
              CircleHolder.translate_apply, ← mul_sub, norm_mul, F.norm_apply, one_mul,
              ← dist_eq_norm]
            refine (hδ ?_).le
            simpa [dist_eq_norm] using hθ
      _ = ε / 2 := by simp
      _ < ε := by linarith
  · exact ((_root_.fourier (-k)).continuous.smul
      (F * H.translate θ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((_root_.fourier (-k)).continuous.smul
      (F * H.translate θ₀).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem continuous_fourierCoeff_mul_star_translate {α : ℝ≥0} (F H : CircleHolder α)
    (k : ℤ) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * star (H.translate θ)) x) k) := by
  have heq :
      (fun θ : AddCircle (2 * Real.pi) ↦
        fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * star (H.translate θ)) x) k) =
      fun θ : AddCircle (2 * Real.pi) ↦
        fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (F * (star H).translate θ) x) k := by
    ext θ
    congr 1
    ext x
    simp
  rw [heq]
  exact continuous_fourierCoeff_mul_translate F (star H) k

private def prodSubEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

private theorem integral_quadSum_family {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ} (hb : ∀ k, ‖b k‖ ≤ M)
    (F : CircleHolder α) (G : AddCircle (2 * Real.pi) → CircleHolder α)
    (hcoeff_cont : ∀ k : ℤ, Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k))
    (w : ℤ → ℝ) (hw_nn : ∀ n, 0 ≤ w n) (hw_sum : Summable w)
    (havg : ∀ k : ℤ,
      (∫ θ : AddCircle (2 * Real.pi),
          (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ ^ 2 : ℂ) ∂haarAddCircle) =
        ∑' n : ℤ,
          (w n : ℂ) * (‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℂ)) :
    (∫ θ : AddCircle (2 * Real.pi), quadSum b (G θ) ∂haarAddCircle) =
      ∑' n : ℤ, (w n : ℂ) *
        quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x) := by
  have hM : 0 ≤ M := (norm_nonneg (b 0)).trans (hb 0)
  have hF_sq : Summable (fun k : ℤ ↦ ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) k‖ ^ 2) :=
    (hasSum_sq_fourierCoeff (F.memLp_two.toLp F)).summable.congr fun m ↦
      fourierCoeff_congr_ae F.memLp_two.coeFn_toLp ▸ rfl
  have hprod_base : Summable (fun q : ℤ × ℤ ↦
      w q.1 * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) q.2‖ ^ 2) :=
    Summable.mul_of_nonneg hw_sum hF_sq hw_nn (fun _ ↦ sq_nonneg _)
  have hdom_prod : Summable (fun p : ℤ × ℤ ↦
      M * (w p.2 * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (p.1 - p.2)‖ ^ 2)) :=
    (prodSubEquiv.summable_iff.mpr hprod_base).mul_left M
  have hdom_k : Summable (fun k : ℤ ↦
      ∑' n : ℤ, M * (w n * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2)) :=
    hdom_prod.prod
  let term : ℤ → AddCircle (2 * Real.pi) → ℂ := fun k θ ↦
    b k * (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ ^ 2 : ℂ)
  have hnorm_sq_cont (k : ℤ) : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ ^ 2) := by
    simp_rw [sq]
    exact (hcoeff_cont k).norm.mul (hcoeff_cont k).norm
  have hofReal_cont (k : ℤ) : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ ^ 2 : ℂ)) := by
    have hc : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
        (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ : ℂ)) :=
      Complex.continuous_ofReal.comp (hcoeff_cont k).norm
    simp_rw [sq]
    exact hc.mul hc
  have hterm_cont (k : ℤ) : Continuous (term k) :=
    continuous_const.mul (hofReal_cont k)
  have hterm_meas (k : ℤ) : AEStronglyMeasurable (term k) haarAddCircle :=
    (hterm_cont k).aestronglyMeasurable
  have hterm_lintegral (k : ℤ) :
      ∫⁻ θ : AddCircle (2 * Real.pi), ‖term k θ‖ₑ ∂haarAddCircle ≤
        ENNReal.ofReal (∑' n : ℤ,
          M * (w n * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2)) := by
    simp_rw [← ofReal_norm]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hterm_cont k).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun _ ↦ norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_c : Integrable (fun θ : AddCircle (2 * Real.pi) ↦
        (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ ^ 2 : ℂ)) haarAddCircle :=
      (hofReal_cont k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnorm_eq :
        (∫ θ : AddCircle (2 * Real.pi), ‖term k θ‖ ∂haarAddCircle) =
          ‖b k‖ * (RCLike.re (K := ℂ) (∫ θ : AddCircle (2 * Real.pi),
            (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ ^ 2 : ℂ)
            ∂haarAddCircle)) := by
      have h1 :
          (fun θ : AddCircle (2 * Real.pi) ↦ ‖term k θ‖) =
          fun θ : AddCircle (2 * Real.pi) ↦
            ‖b k‖ *
              (RCLike.re (K := ℂ)
                (‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ G θ x) k‖ ^ 2 : ℂ)) := by
        ext θ
        dsimp [term]
        rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), Complex.ofReal_re]
      rw [h1, integral_const_mul, ← integral_re hint_c]
    rw [hnorm_eq, havg k]
    have hs_base : Summable (fun n : ℤ ↦
        w n * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _))
        (fun n ↦ ?_) hw_sum
      exact mul_le_of_le_one_right (hw_nn n)
        (pow_le_one₀ (norm_nonneg _) (norm_fourierCoeff_circleHolder_le_one F (k - n)))
    have hs_c : Summable (fun n : ℤ ↦
        ((w n * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.summable_ofReal.mpr hs_base
    have heq :
        (fun n : ℤ ↦
          (w n : ℂ) * (‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℂ)) =
        fun n : ℤ ↦
          ((w n * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℝ) : ℂ) := by
      ext n
      push_cast
      ring
    rw [heq]
    change ‖b k‖ * (∑' n : ℤ,
      ((w n * ‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℝ) : ℂ)).re ≤ _
    rw [Complex.re_tsum hs_c, tsum_mul_left]
    simp only [Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (hb k)
      (tsum_nonneg fun _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _))
  have hterm_ne_top :
      ∑' k : ℤ, ∫⁻ θ : AddCircle (2 * Real.pi), ‖term k θ‖ₑ ∂haarAddCircle ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_lintegral)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ tsum_nonneg fun _ ↦ mul_nonneg hM (mul_nonneg (hw_nn _) (sq_nonneg _)))
      hdom_k]
    exact ENNReal.ofReal_ne_top
  simp_rw [quadSum_def]
  rw [MeasureTheory.integral_tsum hterm_meas hterm_ne_top]
  have hstep1 :
      (∑' k : ℤ, ∫ θ : AddCircle (2 * Real.pi), term k θ ∂haarAddCircle) =
        ∑' k : ℤ, ∑' n : ℤ,
          b k * ((w n : ℂ) *
            (‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℂ)) := by
    refine tsum_congr fun k ↦ ?_
    dsimp [term]
    rw [integral_const_mul, havg k, ← tsum_mul_left]
  rw [hstep1]
  have hprod_c : Summable (fun p : ℤ × ℤ ↦
      b p.1 * ((w p.2 : ℂ) *
        (‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (p.1 - p.2)‖ ^ 2 : ℂ))) := by
    refine Summable.of_norm_bounded hdom_prod fun p ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn p.2),
      ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb p.1) (mul_nonneg (hw_nn p.2) (sq_nonneg _))
  rw [hprod_c.prod_symm.tsum_comm]
  refine tsum_congr fun n ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [fourierCoeff_fourier_mul]
  ring

private theorem summable_norm_sq_fourierCoeff_of_summable {α : ℝ≥0} (H : CircleHolder α)
    (hH : Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖)) :
    Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hH
  rw [sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_fourierCoeff_circleHolder_le_one H n)

private theorem summable_norm_sq_mul_quadSum {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ M) (H : CircleHolder α)
    (hH : Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖))
    (g : ℤ → AddCircle (2 * Real.pi) → ℂ)
    (hg_L2 : ∀ n, MeasureTheory.MemLp (g n) 2 haarAddCircle)
    (hg_circ : ∀ n, IsCircleValuedAE (2 * Real.pi) (g n)) :
    Summable (fun n : ℤ ↦
      (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) * quadSum b (g n)) := by
  have hM : 0 ≤ M := (norm_nonneg (b 0)).trans (hb 0)
  have hH_sq := summable_norm_sq_fourierCoeff_of_summable H hH
  refine Summable.of_norm_bounded (hH_sq.mul_left M) fun n ↦ ?_
  rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_quadSum_le_of_isCircleValuedAE hb (hg_L2 n) (hg_circ n))
    (sq_nonneg _)

private theorem continuous_quadSum_mul_translate {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ M) (F H : CircleHolder α) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦ quadSum b (F * H.translate θ)) := by
  have hM : 0 ≤ M := (norm_nonneg (b 0)).trans (hb 0)
  have hunif : UniformContinuous (H : AddCircle (2 * Real.pi) → ℂ) :=
    CompactSpace.uniformContinuous_of_continuous H.continuous
  rw [Metric.continuous_iff]
  intro θ₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif
    (ε / (2 * M + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
  rw [dist_eq_norm]
  have hbound : ∀ x : AddCircle (2 * Real.pi),
      ‖(F * H.translate θ) x - (F * H.translate θ₀) x‖ ≤ ε / (2 * M + 1) := by
    intro x
    rw [CircleHolder.mul_apply, CircleHolder.mul_apply, CircleHolder.translate_apply,
      CircleHolder.translate_apply, ← mul_sub, norm_mul, F.norm_apply, one_mul, ← dist_eq_norm]
    refine (hδ ?_).le
    simpa [dist_eq_norm] using hθ
  calc
    ‖quadSum b (F * H.translate θ) - quadSum b (F * H.translate θ₀)‖
        ≤ M * (‖(F * H.translate θ).memLp_two.toLp (F * H.translate θ)‖ +
            ‖(F * H.translate θ₀).memLp_two.toLp (F * H.translate θ₀)‖) *
            (ε / (2 * M + 1)) := by
          simpa only [coe_circleHolder_mul] using
            norm_quadSum_sub_le hb (F * H.translate θ).memLp_two
              (F * H.translate θ₀).memLp_two hbound
    _ = M * (1 + 1) * (ε / (2 * M + 1)) := by
          rw [norm_toLp_circleHolder, norm_toLp_circleHolder]
    _ = (2 * M) * (ε / (2 * M + 1)) := by ring
    _ < (2 * M + 1) * (ε / (2 * M + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ _ (by positivity)

private theorem continuous_quadSum_mul_star_translate {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ M) (F H : CircleHolder α) :
    Continuous (fun θ : AddCircle (2 * Real.pi) ↦ quadSum b (F * star (H.translate θ))) := by
  have heq :
      (fun θ : AddCircle (2 * Real.pi) ↦ quadSum b (F * star (H.translate θ))) =
      fun θ : AddCircle (2 * Real.pi) ↦ quadSum b (F * (star H).translate θ) := by
    ext θ
    congr 2
    ext x
    simp
  rw [heq]
  exact continuous_quadSum_mul_translate hb F (star H)

/-- **Rotation averaging (`\eqref{eq:rotation-average}`, `+` branch):** for `H` with summable
Fourier coefficients and bounded `b`,
`∫ θ, (T_b(F * H.translate θ) - T_b(F)) dθ = ∑' n, |Ĥ(n)|^2 * (T_b(z^n F) - T_b(F))`. -/
theorem integral_quadSum_mul_translate_sub {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ M) (F H : CircleHolder α)
    (hH : Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖)) :
    (∫ θ : AddCircle (2 * Real.pi),
        (quadSum b (F * H.translate θ) - quadSum b F) ∂haarAddCircle) =
      ∑' n : ℤ,
        (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) *
          (quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x) -
            quadSum b F) := by
  have hH_sq := summable_norm_sq_fourierCoeff_of_summable H hH
  have hint : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ quadSum b (F * H.translate θ))
      haarAddCircle :=
    (continuous_quadSum_mul_translate hb F H).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have havg := integral_quadSum_family hb F (fun θ ↦ F * H.translate θ)
    (continuous_fourierCoeff_mul_translate F H)
    (fun n ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hH_sq
    (fun k ↦ by
      simpa only [Complex.ofReal_pow] using integral_norm_sq_fourierCoeff_mul_translate F H hH k)
  simp only [coe_circleHolder_mul, Complex.ofReal_pow] at havg
  rw [integral_sub hint (integrable_const _)]
  change (∫ θ : AddCircle (2 * Real.pi), quadSum b (F * H.translate θ) ∂haarAddCircle) -
    (∫ _θ : AddCircle (2 * Real.pi), quadSum b F ∂haarAddCircle) = _
  rw [havg, integral_const, probReal_univ, one_smul]
  have hsum_one :
      (∑' n : ℤ, (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ)) = 1 := by
    have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (tsum_norm_sq_fourierCoeff_circleHolder H)
    simpa [Complex.ofReal_tsum] using h1
  have hconst : quadSum b F =
      ∑' n : ℤ, (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) * quadSum b F := by
    rw [tsum_mul_right, hsum_one, one_mul]
  have hs1 := summable_norm_sq_mul_quadSum hb H hH
    (fun n x ↦ _root_.fourier n x * F x)
    (fun n ↦ memLp_fourier_mul_circleHolder n F)
    (fun n ↦ isCircleValuedAE_fourier_mul_circleHolder n F)
  have hs2 := summable_norm_sq_mul_quadSum hb H hH
    (fun _ ↦ (F : AddCircle (2 * Real.pi) → ℂ)) (fun _ ↦ F.memLp_two) (fun _ ↦ F.isCircleValuedAE)
  conv_lhs => rw [hconst]
  rw [← hs1.tsum_sub hs2]
  refine tsum_congr fun n ↦ ?_
  ring

/-- **Rotation averaging (`\eqref{eq:rotation-average}`, `-` branch):** for `H` with summable
Fourier coefficients and bounded `b`,
`∫ θ, (T_b(F * star (H.translate θ)) - T_b(F)) dθ = ∑' n, |Ĥ(n)|^2 * (T_b(z^{-n} F) - T_b(F))`. -/
theorem integral_quadSum_mul_star_translate_sub {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ M) (F H : CircleHolder α)
    (hH : Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖)) :
    (∫ θ : AddCircle (2 * Real.pi),
        (quadSum b (F * star (H.translate θ)) - quadSum b F) ∂haarAddCircle) =
      ∑' n : ℤ,
        (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) *
          (quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) x * F x) -
            quadSum b F) := by
  have hH_sq := summable_norm_sq_fourierCoeff_of_summable H hH
  have hH_sq_neg :
      Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) (-n)‖ ^ 2) :=
    (Equiv.neg ℤ).summable_iff.mpr hH_sq
  have hint : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ quadSum b (F * star (H.translate θ)))
      haarAddCircle :=
    (continuous_quadSum_mul_star_translate hb F H).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have havg := integral_quadSum_family hb F (fun θ ↦ F * star (H.translate θ))
    (continuous_fourierCoeff_mul_star_translate F H)
    (fun n ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) (-n)‖ ^ 2)
    (fun _ ↦ sq_nonneg _) hH_sq_neg
    (fun k ↦ by
      simp only [Complex.ofReal_pow]
      rw [integral_norm_sq_fourierCoeff_mul_star_translate F H hH k,
        ← (Equiv.neg ℤ).tsum_eq (f := fun n : ℤ ↦
          (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) (-n)‖ ^ 2 : ℂ) *
            (‖fourierCoeff (F : AddCircle (2 * Real.pi) → ℂ) (k - n)‖ ^ 2 : ℂ))]
      simp only [Equiv.neg_apply, neg_neg, sub_eq_add_neg])
  simp only [coe_circleHolder_mul, Complex.ofReal_pow] at havg
  rw [integral_sub hint (integrable_const _)]
  change (∫ θ : AddCircle (2 * Real.pi), quadSum b (F * star (H.translate θ)) ∂haarAddCircle) -
    (∫ _θ : AddCircle (2 * Real.pi), quadSum b F ∂haarAddCircle) = _
  rw [havg, integral_const, probReal_univ, one_smul]
  rw [← (Equiv.neg ℤ).tsum_eq (f := fun n : ℤ ↦
    (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) (-n)‖ ^ 2 : ℂ) *
      quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x))]
  simp only [Equiv.neg_apply, neg_neg]
  have hsum_one :
      (∑' n : ℤ, (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ)) = 1 := by
    have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (tsum_norm_sq_fourierCoeff_circleHolder H)
    simpa [Complex.ofReal_tsum] using h1
  have hconst : quadSum b F =
      ∑' n : ℤ, (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) * quadSum b F := by
    rw [tsum_mul_right, hsum_one, one_mul]
  have hs1 := summable_norm_sq_mul_quadSum hb H hH
    (fun n x ↦ _root_.fourier (-n) x * F x)
    (fun n ↦ memLp_fourier_mul_circleHolder (-n) F)
    (fun n ↦ isCircleValuedAE_fourier_mul_circleHolder (-n) F)
  have hs2 := summable_norm_sq_mul_quadSum hb H hH
    (fun _ ↦ (F : AddCircle (2 * Real.pi) → ℂ)) (fun _ ↦ F.memLp_two) (fun _ ↦ F.isCircleValuedAE)
  conv_lhs => rw [hconst]
  rw [← hs1.tsum_sub hs2]
  refine tsum_congr fun n ↦ ?_
  ring

private theorem contDiff_translate_coe {α : ℝ≥0} (H : CircleHolder α)
    (hH : ContDiff ℝ ⊤ (fun t : ℝ ↦ (H (t : AddCircle (2 * Real.pi)) : ℂ)))
    (θ : AddCircle (2 * Real.pi)) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ ((H.translate θ) (t : AddCircle (2 * Real.pi)) : ℂ)) := by
  induction θ using QuotientAddGroup.induction_on with
  | H t₀ =>
    have heq :
        (fun t : ℝ ↦ ((H.translate (t₀ : AddCircle (2 * Real.pi))) (t : AddCircle (2 * Real.pi)) :
          ℂ)) =
        fun t : ℝ ↦ (H (((t + t₀ : ℝ) : AddCircle (2 * Real.pi))) : ℂ) := by
      ext t
      rw [CircleHolder.translate_apply, AddCircle.coe_add]
    rw [heq]
    exact hH.comp (contDiff_id.add contDiff_const)

private theorem oddFreqSup_anchoredOddDiff_eq_half {α : ℝ≥0} {b : ℤ → ℂ} {M : ℝ}
    (hb : ∀ k, ‖b k‖ ≤ M) (F : CircleHolder α) :
    oddFreqSup α (anchoredOddDiff b F) =
      (⨆ n : ℕ,
        ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (n + 1 : ℤ) x * F x) -
          quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
          ((n + 1 : ℝ) ^ (3 * (α : ℝ)))) / 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hb 0)
  have hbdd1 : BddAbove (Set.range fun n : ℕ ↦
      ‖anchoredOddDiff b F (n + 1 : ℤ)‖ / ((n + 1 : ℝ) ^ (3 * (α : ℝ)))) :=
    bddAbove_range_oddFreqTerm (norm_anchoredOddDiff_le hb F)
  have hbdd2 : BddAbove (Set.range fun n : ℕ ↦
      ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (n + 1 : ℤ) x * F x) -
        quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
        ((n + 1 : ℝ) ^ (3 * (α : ℝ)))) := by
    refine ⟨2 * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 := norm_anchoredOddDiff_le hb F (n + 1 : ℤ)
    rw [anchoredOddDiff_def, norm_div, Complex.norm_ofNat] at h1
    have hpow : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (3 * (α : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos n) (by positivity)
    calc
      ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (n + 1 : ℤ) x * F x) -
          quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
          ((n + 1 : ℝ) ^ (3 * (α : ℝ)))
          ≤ (2 * M) / 1 := div_le_div₀ (by positivity) (by linarith) zero_lt_one hpow
      _ = 2 * M := div_one _
  have hterm_eq (n : ℕ) :
      ‖anchoredOddDiff b F (n + 1 : ℤ)‖ / ((n + 1 : ℝ) ^ (3 * (α : ℝ))) =
        (‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (n + 1 : ℤ) x * F x) -
          quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
          ((n + 1 : ℝ) ^ (3 * (α : ℝ)))) / 2 := by
    rw [anchoredOddDiff_def, norm_div, Complex.norm_ofNat]
    ring
  rw [oddFreqSup_def]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun n ↦ ?_
    rw [hterm_eq n]
    exact div_le_div_of_nonneg_right (le_ciSup hbdd2 n) (by norm_num)
  · rw [div_le_iff₀ zero_lt_two]
    refine ciSup_le fun n ↦ ?_
    exact (div_le_iff₀ zero_lt_two).mp ((hterm_eq n).symm.trans_le (le_ciSup hbdd1 n))

/-- **Proposition 3.2 (`\label{prop:anchored}`, `\eqref{eq:anchored}`):** for `0 < α < 1/3` and
every `F : CircleHolder α`, there exist constants `c_F, r_F > 0` such that for every bounded
sequence `b : ℤ → ℂ` and every `0 < r < r_F`, there exists a smooth degree-zero map
`G : CircleHolder α` with `dist (F * G) F < r` and
`c_F * r ^ 3 * sup_{n ≥ 1} ‖T_b(z^n F) - T_b(z^{-n} F)‖ / n^{3α} ≤ ‖T_b(FG) - T_b(F)‖`. -/
theorem exists_smooth_circleHolder_perturbation {α : ℝ≥0} (hα0 : 0 < α) (hα3 : (α : ℝ) < 1 / 3)
    (F : CircleHolder α) :
    ∃ c_F r_F : ℝ, 0 < c_F ∧ 0 < r_F ∧
      ∀ (b : ℤ → ℂ), (∃ M : ℝ, ∀ k, ‖b k‖ ≤ M) →
        ∀ (r : ℝ), 0 < r → r < r_F →
        ∃ G : CircleHolder α,
          ContDiff ℝ ⊤ (fun t : ℝ ↦ (G (t : AddCircle (2 * Real.pi)) : ℂ)) ∧
          G.deg = 0 ∧
          dist (F * G) F < r ∧
          c_F * r ^ 3 *
            (⨆ n : ℕ,
              ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦
                  _root_.fourier (n + 1 : ℤ) x * F x) -
                quadSum b (fun x : AddCircle (2 * Real.pi) ↦
                  _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
                ((n + 1 : ℝ) ^ (3 * (α : ℝ)))) ≤
            ‖quadSum b (F * G) - quadSum b F‖ := by
  obtain ⟨c, C, η₀, hc, hC, hη₀, hlemma⟩ := exists_circleHolder_testMap hα0 hα3
  let K_F : ℝ := 1 + (nnHolderNorm α (F.toHolder : AddCircle (2 * Real.pi) → ℂ) : ℝ)
  have hKF : 0 < K_F := by dsimp [K_F]; positivity
  let C_F : ℝ := K_F * C
  have hCF : 0 < C_F := mul_pos hKF hC
  let r_F : ℝ := 2 * C_F * η₀
  let c_F : ℝ := c / (16 * C_F ^ 3)
  refine ⟨c_F, r_F, by positivity, by positivity, ?_⟩
  intro b ⟨M, hb⟩ r hr0 hrrF
  let η : ℝ := r / (2 * C_F)
  have hη_pos : 0 < η := div_pos hr0 (by positivity)
  have hη_lt : η < η₀ := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [show r_F = 2 * C_F * η₀ from rfl]
  obtain ⟨H, hH_smooth, hH_deg, hH_dist, hH_resp⟩ := hlemma
    (anchoredOddDiff b F) ⟨M, norm_anchoredOddDiff_le hb F⟩ (anchoredOddDiff_neg b F)
    η hη_pos hη_lt
  have hH_sum : Summable (fun n : ℤ ↦ ‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖) :=
    summable_norm_fourierCoeff_of_contDiff hH_smooth
  let A_plus : ℂ := ∫ θ : AddCircle (2 * Real.pi),
    (quadSum b (F * H.translate θ) - quadSum b F) ∂haarAddCircle
  let A_minus : ℂ := ∫ θ : AddCircle (2 * Real.pi),
    (quadSum b (F * star (H.translate θ)) - quadSum b F) ∂haarAddCircle
  have hA_diff :
      (A_plus - A_minus) / 2 =
        ∑' n : ℤ,
          anchoredOddDiff b F n *
            (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) := by
    dsimp [A_plus, A_minus]
    rw [integral_quadSum_mul_translate_sub hb F H hH_sum,
      integral_quadSum_mul_star_translate_sub hb F H hH_sum]
    have hs_plus : Summable (fun n : ℤ ↦
        (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) *
          (quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier n x * F x) -
            quadSum b F)) := by
      have hs1 := summable_norm_sq_mul_quadSum hb H hH_sum
        (fun n x ↦ _root_.fourier n x * F x)
        (fun n ↦ memLp_fourier_mul_circleHolder n F)
        (fun n ↦ isCircleValuedAE_fourier_mul_circleHolder n F)
      have hs2 := summable_norm_sq_mul_quadSum hb H hH_sum
        (fun _ x ↦ F x) (fun _ ↦ F.memLp_two) (fun _ ↦ F.isCircleValuedAE)
      simpa [mul_sub] using hs1.sub hs2
    have hs_minus : Summable (fun n : ℤ ↦
        (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ) *
          (quadSum b (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-n) x * F x) -
            quadSum b F)) := by
      have hs1 := summable_norm_sq_mul_quadSum hb H hH_sum
        (fun n x ↦ _root_.fourier (-n) x * F x)
        (fun n ↦ memLp_fourier_mul_circleHolder (-n) F)
        (fun n ↦ isCircleValuedAE_fourier_mul_circleHolder (-n) F)
      have hs2 := summable_norm_sq_mul_quadSum hb H hH_sum
        (fun _ x ↦ F x) (fun _ ↦ F.memLp_two) (fun _ ↦ F.isCircleValuedAE)
      simpa [mul_sub] using hs1.sub hs2
    rw [← hs_plus.tsum_sub hs_minus, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [anchoredOddDiff_def]
    ring
  have hmax_ge : c * η ^ 3 * oddFreqSup α (anchoredOddDiff b F) ≤ max ‖A_plus‖ ‖A_minus‖ := by
    calc
      c * η ^ 3 * oddFreqSup α (anchoredOddDiff b F)
          ≤ ‖∑' n : ℤ,
              anchoredOddDiff b F n *
                (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ)‖ := hH_resp
      _ = ‖(A_plus - A_minus) / 2‖ := by rw [hA_diff]
      _ = ‖A_plus - A_minus‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖A_plus‖ + ‖A_minus‖) / 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ max ‖A_plus‖ ‖A_minus‖ := by
          linarith [le_max_left ‖A_plus‖ ‖A_minus‖, le_max_right ‖A_plus‖ ‖A_minus‖]
  have hex_pt_plus : ∃ θ₀ : AddCircle (2 * Real.pi),
      ‖A_plus‖ ≤ ‖quadSum b (F * H.translate θ₀) - quadSum b F‖ := by
    have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
        ‖quadSum b (F * H.translate θ) - quadSum b F‖) :=
      continuous_norm.comp ((continuous_quadSum_mul_translate hb F H).sub continuous_const)
    obtain ⟨θ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    refine ⟨θ₀, ?_⟩
    calc
      ‖A_plus‖ ≤ ∫ θ : AddCircle (2 * Real.pi),
          ‖quadSum b (F * H.translate θ) - quadSum b F‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _θ : AddCircle (2 * Real.pi),
          ‖quadSum b (F * H.translate θ₀) - quadSum b F‖ ∂haarAddCircle :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun θ ↦ hmax (Set.mem_univ θ))
      _ = ‖quadSum b (F * H.translate θ₀) - quadSum b F‖ := by simp
  have hex_pt_minus : ∃ θ₁ : AddCircle (2 * Real.pi),
      ‖A_minus‖ ≤ ‖quadSum b (F * star (H.translate θ₁)) - quadSum b F‖ := by
    have hcont : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
        ‖quadSum b (F * star (H.translate θ)) - quadSum b F‖) :=
      continuous_norm.comp ((continuous_quadSum_mul_star_translate hb F H).sub continuous_const)
    obtain ⟨θ₁, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    refine ⟨θ₁, ?_⟩
    calc
      ‖A_minus‖ ≤ ∫ θ : AddCircle (2 * Real.pi),
          ‖quadSum b (F * star (H.translate θ)) - quadSum b F‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _θ : AddCircle (2 * Real.pi),
          ‖quadSum b (F * star (H.translate θ₁)) - quadSum b F‖ ∂haarAddCircle :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun θ ↦ hmax (Set.mem_univ θ))
      _ = ‖quadSum b (F * star (H.translate θ₁)) - quadSum b F‖ := by simp
  have hlower_eq :
      c * η ^ 3 * oddFreqSup α (anchoredOddDiff b F) =
        c_F * r ^ 3 *
          (⨆ n : ℕ,
            ‖quadSum b (fun x : AddCircle (2 * Real.pi) ↦
                _root_.fourier (n + 1 : ℤ) x * F x) -
              quadSum b (fun x : AddCircle (2 * Real.pi) ↦
                _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
              ((n + 1 : ℝ) ^ (3 * (α : ℝ)))) := by
    rw [oddFreqSup_anchoredOddDiff_eq_half hb F]
    dsimp [c_F, η]
    have hCF0 : C_F ≠ 0 := hCF.ne'
    field_simp [hCF0]
    ring
  rcases le_max_iff.mp hmax_ge with hplus | hminus
  · obtain ⟨θ₀, hθ₀⟩ := hex_pt_plus
    refine ⟨H.translate θ₀, contDiff_translate_coe H hH_smooth θ₀, ?_, ?_, ?_⟩
    · rw [CircleHolder.deg_translate, hH_deg]
    · calc
        dist (F * H.translate θ₀) F
            ≤ K_F * dist (H.translate θ₀) 1 := F.norm_mul_sub_left_le (H.translate θ₀)
        _ = K_F * dist H 1 := by rw [CircleHolder.dist_translate_one]
        _ ≤ K_F * (C * η) := mul_le_mul_of_nonneg_left hH_dist hKF.le
        _ = C_F * η := by dsimp [C_F]; ring
        _ = r / 2 := by
            dsimp [η]
            have hCF0 : C_F ≠ 0 := hCF.ne'
            field_simp [hCF0]
        _ < r := by linarith
    · rw [← hlower_eq]
      exact hplus.trans hθ₀
  · obtain ⟨θ₁, hθ₁⟩ := hex_pt_minus
    have hstar_smooth : ContDiff ℝ ⊤
        (fun t : ℝ ↦ ((star (H.translate θ₁)) (t : AddCircle (2 * Real.pi)) : ℂ)) := by
      have heq :
          (fun t : ℝ ↦ ((star (H.translate θ₁)) (t : AddCircle (2 * Real.pi)) : ℂ)) =
          fun t : ℝ ↦ conj ((H.translate θ₁) (t : AddCircle (2 * Real.pi)) : ℂ) := by
        ext t
        exact CircleHolder.star_apply _ _
      rw [heq]
      exact Complex.conjCLE.contDiff.comp (contDiff_translate_coe H hH_smooth θ₁)
    refine ⟨star (H.translate θ₁), hstar_smooth, ?_, ?_, ?_⟩
    · rw [CircleHolder.deg_star, CircleHolder.deg_translate, hH_deg, neg_zero]
    · calc
        dist (F * star (H.translate θ₁)) F
            ≤ K_F * dist (star (H.translate θ₁)) 1 :=
              F.norm_mul_sub_left_le (star (H.translate θ₁))
        _ = K_F * dist H 1 := by
              rw [CircleHolder.dist_star_one, CircleHolder.dist_translate_one]
        _ ≤ K_F * (C * η) := mul_le_mul_of_nonneg_left hH_dist hKF.le
        _ = C_F * η := by dsimp [C_F]; ring
        _ = r / 2 := by
            dsimp [η]
            have hCF0 : C_F ≠ 0 := hCF.ne'
            field_simp [hCF0]
        _ < r := by linarith
    · rw [← hlower_eq]
      exact hminus.trans hθ₁

end RotationAveraging

/-! ### 2. Baire Category Divergence Theorem (Theorem 1.1) and Brezis's Problem (Corollary 1.2) -/

section MainTheoremAndCorollary

private theorem eventually_le_add_one_of_limsup_le {u : ℕ → ℝ} {R : ℝ}
    (hlim : Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal (u j)) Filter.atTop ≤
      ENNReal.ofReal R) :
    ∃ N : ℕ, ∀ j ≥ N, u j ≤ max R 0 + 1 := by
  have hev : ∀ᶠ j in Filter.atTop, u j ≤ max R 0 + 1 := by
    by_contra hnot
    have hR1 : ENNReal.ofReal R < ENNReal.ofReal (max R 0 + 1) := by
      refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
      linarith [le_max_left R 0]
    have hle : ENNReal.ofReal (max R 0 + 1) ≤
        Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal (u j)) Filter.atTop := by
      rw [Filter.limsup_eq]
      refine le_sInf fun a ha ↦ ?_
      by_contra hlt
      push Not at hlt
      refine hnot (ha.mono fun j hj ↦ ?_)
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal hgt.le).trans hj) hlt
    exact not_lt_of_ge (hle.trans hlim) hR1
  rwa [Filter.eventually_atTop] at hev

/-- **Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:main}`, unbounded `limsup` form):**
for `0 < α < 1/3`, every sequence `(b^{(j)})_{j ∈ ℕ}` in `ℓ^∞(ℤ; ℂ)`, and every `R : ℝ`, there
exists `f ∈ C^{0,α}(S¹; S¹)` with
`ENNReal.ofReal R < limsup_{j → ∞} ENNReal.ofReal ‖T_{b^{(j)}}(f) - deg f‖`. -/
theorem exists_circleHolder_limsup_gt {α : ℝ≥0} (hα0 : 0 < α) (hα3 : (α : ℝ) < 1 / 3)
    {b : ℕ → ℤ → ℂ} (hb : ∀ j : ℕ, ∃ M : ℝ, ∀ n : ℤ, ‖b j n‖ ≤ M) (R : ℝ) :
    ∃ f : CircleHolder α,
      ENNReal.ofReal R <
        Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal ‖quadSum (b j) f - (f.deg : ℂ)‖)
          Filter.atTop := by
  by_contra hnot
  push Not at hnot
  have hα_le1 : α ≤ 1 := by
    exact_mod_cast (show (α : ℝ) ≤ 1 by linarith [show (0 : ℝ) < α from hα0])
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by dsimp [R']; positivity
  let E : ℕ → Set (CircleHolder α) := fun N ↦
    {f : CircleHolder α | ∀ j ≥ N, ‖quadSum (b j) f - (f.deg : ℂ)‖ ≤ R'}
  have hcont_j (j : ℕ) :
      Continuous (fun f : CircleHolder α ↦ ‖quadSum (b j) f - (f.deg : ℂ)‖) :=
    continuous_norm.comp
      ((continuous_quadSum_circleHolder (hb j)).sub
        (continuous_of_discreteTopology.comp CircleHolder.continuous_deg))
  have hE_closed (N : ℕ) : IsClosed (E N) := by
    have heq : E N = ⋂ j, ⋂ (_ : j ≥ N),
        (fun f : CircleHolder α ↦ ‖quadSum (b j) f - (f.deg : ℂ)‖) ⁻¹' Set.Iic R' := by
      ext f
      simp [E]
    rw [heq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_Iic.preimage (hcont_j j)
  have hE_univ : (⋃ N : ℕ, E N) = Set.univ := by
    ext f
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact eventually_le_add_one_of_limsup_le (hnot f)
  have hdense : Dense (⋃ N : ℕ, interior (E N)) :=
    dense_iUnion_interior_of_closed hE_closed hE_univ
  obtain ⟨F, hF_mem⟩ := hdense.nonempty
  rw [Set.mem_iUnion] at hF_mem
  obtain ⟨N, hF_int⟩ := hF_mem
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hF_int)
  obtain ⟨c_F, r_F, hcF, hrF, hpert⟩ := exists_smooth_circleHolder_perturbation hα0 hα3 F
  let rStar : ℝ := min r r_F / 2
  have hrStar_pos : 0 < rStar := by positivity
  have hrStar_lt_r : rStar < r := by
    dsimp [rStar]
    linarith [min_le_left r r_F]
  have hrStar_lt_rF : rStar < r_F := by
    dsimp [rStar]
    linarith [min_le_right r r_F]
  let β : ℝ := 1 - 3 * (α : ℝ)
  have hβ_pos : 0 < β := by dsimp [β]; linarith [show (0 : ℝ) < α from hα0]
  let L : ℝ := (2 * R' + 1) / (c_F * rStar ^ 3) + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * R' + 2)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge ((2 * L) ^ (1 / β))
  let n : ℕ := max n₀ n₁
  have hn_ge_n₀ : n₀ ≤ n := le_max_left _ _
  have hn_ge_n₁ : n₁ ≤ n := le_max_right _ _
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
  have hn1_large : 2 * R' ≤ (n + 1 : ℝ) := by
    have : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_n₀
    linarith
  have hn1_pow : 2 * L ≤ (n + 1 : ℝ) ^ β := by
    have h1 : (2 * L) ^ (1 / β) ≤ (n + 1 : ℝ) := by
      have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_n₁
      linarith
    calc
      2 * L = ((2 * L) ^ (1 / β)) ^ β := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      _ ≤ (n + 1 : ℝ) ^ β := Real.rpow_le_rpow (by positivity) h1 hβ_pos.le
  let fPos : CircleHolder α := CircleHolder.fourier hα_le1 (n + 1 : ℤ) * F
  let fNeg : CircleHolder α := CircleHolder.fourier hα_le1 (-(n + 1 : ℤ)) * F
  obtain ⟨J₁, hJ₁⟩ := eventually_le_add_one_of_limsup_le (hnot fPos)
  obtain ⟨J₂, hJ₂⟩ := eventually_le_add_one_of_limsup_le (hnot fNeg)
  let j : ℕ := max N (max J₁ J₂)
  have hj_N : N ≤ j := le_max_left _ _
  have hj_J₁ : J₁ ≤ j := (le_max_left _ _).trans (le_max_right _ _)
  have hj_J₂ : J₂ ≤ j := (le_max_right _ _).trans (le_max_right _ _)
  have hpos_err : ‖quadSum (b j) fPos - (((n + 1 : ℤ) + F.deg : ℤ) : ℂ)‖ ≤ R' := by
    have hdeg : fPos.deg = (n + 1 : ℤ) + F.deg :=
      CircleHolder.deg_fourier_mul hα_le1 (n + 1 : ℤ) F
    simpa only [hdeg] using hJ₁ j hj_J₁
  have hneg_err : ‖quadSum (b j) fNeg - ((-(n + 1 : ℤ) + F.deg : ℤ) : ℂ)‖ ≤ R' := by
    have hdeg : fNeg.deg = -(n + 1 : ℤ) + F.deg :=
      CircleHolder.deg_fourier_mul hα_le1 (-(n + 1 : ℤ)) F
    simpa only [hdeg] using hJ₂ j hj_J₂
  have hm_close : ‖anchoredOddDiff (b j) F (n + 1 : ℤ) - ((n + 1 : ℤ) : ℂ)‖ ≤ R' := by
    have hcoe_pos : (fPos : AddCircle (2 * Real.pi) → ℂ) =
        fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (n + 1 : ℤ) x * F x := by
      ext x
      simp [fPos]
    have hcoe_neg : (fNeg : AddCircle (2 * Real.pi) → ℂ) =
        fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(n + 1 : ℤ)) x * F x := by
      ext x
      simp [fNeg]
    have hid :
        anchoredOddDiff (b j) F (n + 1 : ℤ) - ((n + 1 : ℤ) : ℂ) =
          ((quadSum (b j) fPos - (((n + 1 : ℤ) + F.deg : ℤ) : ℂ)) -
            (quadSum (b j) fNeg - ((-(n + 1 : ℤ) + F.deg : ℤ) : ℂ))) / 2 := by
      rw [anchoredOddDiff_def, hcoe_pos, hcoe_neg]
      push_cast
      ring
    rw [hid, norm_div, Complex.norm_ofNat]
    calc
      ‖(quadSum (b j) fPos - (((n + 1 : ℤ) + F.deg : ℤ) : ℂ)) -
          (quadSum (b j) fNeg - ((-(n + 1 : ℤ) + F.deg : ℤ) : ℂ))‖ / 2
          ≤ (‖quadSum (b j) fPos - (((n + 1 : ℤ) + F.deg : ℤ) : ℂ)‖ +
              ‖quadSum (b j) fNeg - ((-(n + 1 : ℤ) + F.deg : ℤ) : ℂ)‖) / 2 := by
            gcongr
            exact norm_sub_le _ _
      _ ≤ (R' + R') / 2 := by linarith
      _ = R' := by ring
  have hm_norm : (n + 1 : ℝ) - R' ≤ ‖anchoredOddDiff (b j) F (n + 1 : ℤ)‖ := by
    have h1 : ‖((n + 1 : ℤ) : ℂ)‖ - ‖anchoredOddDiff (b j) F (n + 1 : ℤ)‖ ≤
        ‖((n + 1 : ℤ) : ℂ) - anchoredOddDiff (b j) F (n + 1 : ℤ)‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev, Complex.norm_intCast] at h1
    have hcast : (|(n + 1 : ℤ)| : ℝ) = (n + 1 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    rw [hcast] at h1
    linarith
  have hterm_ge_L :
      L ≤ ‖quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (n + 1 : ℤ) x * F x) -
          quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
          ((n + 1 : ℝ) ^ (3 * (α : ℝ))) := by
    have hnum : (n + 1 : ℝ) ≤
        ‖quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦
            _root_.fourier (n + 1 : ℤ) x * F x) -
          quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦
            _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ := by
      have h2 := hm_norm
      rw [anchoredOddDiff_def, norm_div, Complex.norm_ofNat] at h2
      linarith
    have hden_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (3 * (α : ℝ)) := by positivity
    calc
      L ≤ (n + 1 : ℝ) ^ β / 2 := by linarith
      _ ≤ (n + 1 : ℝ) ^ β := by linarith [Real.rpow_pos_of_pos hn1_pos β]
      _ = (n + 1 : ℝ) / ((n + 1 : ℝ) ^ (3 * (α : ℝ))) := by
          rw [eq_div_iff hden_pos.ne', ← Real.rpow_add hn1_pos]
          dsimp [β]
          ring_nf
          rw [Real.rpow_one]
      _ ≤ ‖quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (n + 1 : ℤ) x * F x) -
            quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦
              _root_.fourier (-(n + 1 : ℤ)) x * F x)‖ /
            ((n + 1 : ℝ) ^ (3 * (α : ℝ))) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  obtain ⟨G, _, hG_deg, hFG_dist, hFG_resp⟩ := hpert (b j) (hb j) rStar hrStar_pos hrStar_lt_rF
  have hb_sup : BddAbove (Set.range fun k : ℕ ↦
      ‖quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (k + 1 : ℤ) x * F x) -
        quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(k + 1 : ℤ)) x * F x)‖ /
        ((k + 1 : ℝ) ^ (3 * (α : ℝ)))) := by
    obtain ⟨M_j, hM_j⟩ := hb j
    have hMj0 : 0 ≤ M_j := (norm_nonneg (b j 0)).trans (hM_j 0)
    refine ⟨2 * M_j, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 := norm_anchoredOddDiff_le hM_j F (k + 1 : ℤ)
    rw [anchoredOddDiff_def, norm_div, Complex.norm_ofNat] at h1
    have hpow : (1 : ℝ) ≤ (k + 1 : ℝ) ^ (3 * (α : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) (by positivity)
    calc
      ‖quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (k + 1 : ℤ) x * F x) -
          quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦ _root_.fourier (-(k + 1 : ℤ)) x * F x)‖ /
          ((k + 1 : ℝ) ^ (3 * (α : ℝ)))
          ≤ (2 * M_j) / 1 := div_le_div₀ (by positivity) (by linarith) zero_lt_one hpow
      _ = 2 * M_j := div_one _
  have hlower_gt : 2 * R' < ‖quadSum (b j) (F * G) - quadSum (b j) F‖ := by
    have hcr : 0 < c_F * rStar ^ 3 := by positivity
    have hmul : c_F * rStar ^ 3 * L = (2 * R' + 1) + c_F * rStar ^ 3 := by
      dsimp [L]
      rw [mul_add, mul_div_cancel₀ _ hcr.ne', mul_one]
    calc
      2 * R' < c_F * rStar ^ 3 * L := by linarith
      _ ≤ c_F * rStar ^ 3 *
            (⨆ k : ℕ,
              ‖quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦
                  _root_.fourier (k + 1 : ℤ) x * F x) -
                quadSum (b j) (fun x : AddCircle (2 * Real.pi) ↦
                  _root_.fourier (-(k + 1 : ℤ)) x * F x)‖ /
                ((k + 1 : ℝ) ^ (3 * (α : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hterm_ge_L.trans (le_ciSup hb_sup n)) hcr.le
      _ ≤ ‖quadSum (b j) (F * G) - quadSum (b j) F‖ := hFG_resp
  have hFG_in : F * G ∈ E N := hball (Metric.mem_ball.mpr (hFG_dist.trans hrStar_lt_r))
  have hF_in : F ∈ E N := hball (Metric.mem_ball_self hr_pos)
  dsimp [E] at hFG_in hF_in
  have hFG_deg : (F * G).deg = F.deg := by rw [CircleHolder.deg_mul, hG_deg, add_zero]
  have h1 : ‖quadSum (b j) (F * G) - (F.deg : ℂ)‖ ≤ R' := by
    rw [← coe_circleHolder_mul]
    simpa only [hFG_deg] using hFG_in j hj_N
  have h2 : ‖quadSum (b j) F - (F.deg : ℂ)‖ ≤ R' := hF_in j hj_N
  have hupper : ‖quadSum (b j) (F * G) - quadSum (b j) F‖ ≤ 2 * R' := by
    calc
      ‖quadSum (b j) (F * G) - quadSum (b j) F‖
          = ‖(quadSum (b j) (F * G) - (F.deg : ℂ)) - (quadSum (b j) F - (F.deg : ℂ))‖ := by
            ring_nf
      _ ≤ ‖quadSum (b j) (F * G) - (F.deg : ℂ)‖ + ‖quadSum (b j) F - (F.deg : ℂ)‖ :=
            norm_sub_le _ _
      _ ≤ 2 * R' := by linarith
  linarith

/-- **Theorem 1.1 (`\label{thm:main}`, `\eqref{eq:main}`):**
for `0 < α < 1/3` and every sequence `(b^{(j)})_{j ∈ ℕ}` in `ℓ^∞(ℤ; ℂ)`,
`sup_{f ∈ C^{0,α}(S¹; S¹)} limsup_{j → ∞} ‖T_{b^{(j)}}(f) - deg f‖ = ∞`. -/
theorem iSup_limsup_quadSum_sub_deg_eq_top {α : ℝ≥0} (hα0 : 0 < α) (hα3 : (α : ℝ) < 1 / 3)
    {b : ℕ → ℤ → ℂ} (hb : ∀ j : ℕ, ∃ M : ℝ, ∀ n : ℤ, ‖b j n‖ ≤ M) :
    (⨆ f : CircleHolder α,
      Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal ‖quadSum (b j) f - (f.deg : ℂ)‖)
        Filter.atTop) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  lift c to ℝ≥0 using hc.ne
  obtain ⟨f, hf⟩ := exists_circleHolder_limsup_gt hα0 hα3 hb (c : ℝ)
  rw [ENNReal.ofReal_coe_nnreal] at hf
  exact hf.trans_le (le_iSup (fun g : CircleHolder α ↦
    Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal ‖quadSum (b j) g - (g.deg : ℂ)‖) Filter.atTop) f)

/-- **Theorem 1.1 (`\label{thm:main}`, failure of pointwise convergence):**
for `0 < α < 1/3` and every sequence `(b^{(j)})_{j ∈ ℕ}` in `ℓ^∞(ℤ; ℂ)`, `T_{b^{(j)}}(f)` does not
converge to `deg f` for every `f ∈ C^{0,α}(S¹; S¹)`. -/
theorem not_forall_tendsto_quadSum_deg {α : ℝ≥0} (hα0 : 0 < α) (hα3 : (α : ℝ) < 1 / 3)
    {b : ℕ → ℤ → ℂ} (hb : ∀ j : ℕ, ∃ M : ℝ, ∀ n : ℤ, ‖b j n‖ ≤ M) :
    ¬ ∀ f : CircleHolder α,
      Filter.Tendsto (fun j : ℕ ↦ quadSum (b j) f) Filter.atTop (𝓝 (f.deg : ℂ)) := by
  intro hconv
  obtain ⟨f, hf⟩ := exists_circleHolder_limsup_gt hα0 hα3 hb 0
  have hzero : Filter.Tendsto (fun j : ℕ ↦ ‖quadSum (b j) f - (f.deg : ℂ)‖) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hconv f))
  have hzero_enn :
      Filter.Tendsto (fun j : ℕ ↦ ENNReal.ofReal ‖quadSum (b j) f - (f.deg : ℂ)‖)
        Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hzero
  rw [hzero_enn.limsup_eq, ENNReal.ofReal_zero] at hf
  exact lt_irrefl 0 hf

/-- **Corollary 1.2 (`\label{cor:brezis}`, Hölder space `C^{0,α}(S¹; S¹)`):**
for `0 < α < 1/3`, no summation process `σ` recovers `deg f` as `ε → 0⁺` for every
`f ∈ C^{0,α}(S¹; S¹)`. -/
theorem not_exists_isSummationProcess_tendsto_circleHolder {α : ℝ≥0} (hα0 : 0 < α)
    (hα3 : (α : ℝ) < 1 / 3) :
    ¬ ∃ σ : ℤ → ℝ → ℂ, IsSummationProcess σ ∧
      ∀ f : CircleHolder α,
        Filter.Tendsto (fun ε : ℝ ↦ summationQuadSum σ ε f) (𝓝[>] 0) (𝓝 (f.deg : ℂ)) := by
  rintro ⟨σ, hσ, hlim⟩
  let ε : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
  have hε0 (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hε1 (j : ℕ) : ε j < 1 := by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall hε0⟩
    have hlim0 : Filter.Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε, one_div] using hlim0
  let b : ℕ → ℤ → ℂ := fun j n ↦ (n : ℂ) * σ n (ε j)
  have hb (j : ℕ) : ∃ M : ℝ, ∀ n : ℤ, ‖b j n‖ ≤ M := hσ.bdd (hε0 j) (hε1 j)
  refine not_forall_tendsto_quadSum_deg hα0 hα3 hb fun f ↦ ?_
  have heq : (fun j : ℕ ↦ quadSum (b j) f) = fun j : ℕ ↦ summationQuadSum σ (ε j) f :=
    funext fun j ↦ (summationQuadSum_def σ (ε j) f).symm
  rw [heq]
  exact (hlim f).comp hε_tendsto

/-- **Corollary 1.2 (`\label{cor:brezis}`, fractional Sobolev space `W^{1/p,p}(S¹; S¹)`):**
for every `p > 3`, no summation process `σ` recovers the Brezis--Nirenberg VMO degree `deg f`
as `ε → 0⁺` for every `f ∈ W^{1/p,p}(S¹; S¹)`. -/
theorem not_exists_isSummationProcess_tendsto_circleWsp {p : ℝ} (hp : 3 < p) :
    ¬ ∃ σ : ℤ → ℝ → ℂ, IsSummationProcess σ ∧
      ∀ f : CircleWsp (1 / p) p,
        Filter.Tendsto (fun ε : ℝ ↦ summationQuadSum σ ε f) (𝓝[>] 0) (𝓝 (f.deg : ℂ)) := by
  rintro ⟨σ, hσ, hlim⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have h1p_lt : 1 / p < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hp
  let α : ℝ≥0 := ⟨(1 / p + 1 / 3) / 2, by positivity⟩
  have hα0 : 0 < α := by
    change (0 : ℝ) < (1 / p + 1 / 3) / 2
    positivity
  have h1p_lt_α : 1 / p < (α : ℝ) := by
    change 1 / p < (1 / p + 1 / 3) / 2
    linarith
  have hα3 : (α : ℝ) < 1 / 3 := by
    change (1 / p + 1 / 3) / 2 < 1 / 3
    linarith
  have hα1 : (α : ℝ) < 1 := by linarith
  refine not_exists_isSummationProcess_tendsto_circleHolder hα0 hα3 ⟨σ, hσ, fun f ↦ ?_⟩
  let fw : CircleWsp (1 / p) p :=
    circleHolderToCircleWsp (one_div_pos.mpr hp0) h1p_lt_α hα1 hp1 f
  have hdeg : fw.deg = f.deg :=
    deg_circleHolderToCircleWsp (one_div_pos.mpr hp0) h1p_lt_α hα1 hp1 f
  have hquad : (fun ε : ℝ ↦ summationQuadSum σ ε fw) =
      fun ε : ℝ ↦ summationQuadSum σ ε f := by
    ext ε
    rw [summationQuadSum_def, summationQuadSum_def, coe_circleHolderToCircleWsp]
  rw [← hdeg, ← hquad]
  exact hlim fw

end MainTheoremAndCorollary

end Papers.arxiv_2607_23598

end
