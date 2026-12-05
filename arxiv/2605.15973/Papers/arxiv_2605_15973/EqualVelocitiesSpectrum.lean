module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.Energy
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.Sqrt

/-!
# Equal-Velocity Characteristic Function, Eigenvalue Branches `λ_k^±`, and Asymptotics

Closed-form spectral formulas in the equal-velocity limit `v₁ = v₂ = v₃ = v₄ = v₀ > 0`, including
the quadratic energy-dissipation specialization, the `2 × 2` return-map exponential
`exp (4 • F(λ))`,
characteristic function `Δ(λ)`, explicit eigenvalue branches `λ_k^±` (`k ∈ ℤ`), real and imaginary
part decompositions, conjugate symmetry, exact closed form at `P = 1`, sharp `O(|k|⁻³)` asymptotic
expansions for `P > 1` and `0 < P < 1`, and refutations of four printed formula discrepancies in
Section 6 of `arXiv:2605.15973v1`.

## Main declarations

* **Equal-velocity energy dissipation and return matrix**:
  `re_inner_tmbOperatorComplex_self_equalVelocity`, `exists_printed_equalVel_dEdt_missing_R_ne`,
  `equalVelMatrix`, `equalVelAlpha`, `equalVelBeta`, `equalVelMu`, `exp_mul_equalVelMatrix`,
  `trace_exp_four_equalVelMatrix`, `det_exp_four_equalVelMatrix`, `equalVelCharDelta`,
  `equalVelCharDelta_eq_trace_sub_det_sub_one`, `equalVelCharDelta_zero`,
  `equalVelCharDelta_eq_zero_iff_exists_det_eq_zero`, `det_equalVelMatrix_sub_imag_eq_zero_iff`.
* **Explicit eigenvalue branches and real/imaginary parts**: `equalVelDiscX`, `equalVelDiscY`,
  `equalVelDiscU`, `equalVelDiscV`, `lambdaPlus`, `lambdaMinus`, `lambdaPlus_quadratic`,
  `lambdaMinus_quadratic`, `equalVelCharDelta_eq_zero_iff_lambdaPlus_or_lambdaMinus`,
  `lambdaPlus_zero`, `lambdaMinus_zero`, `lambdaPlus_neg_of_ne_one`, `lambdaMinus_neg_of_ne_one`,
  `lambdaPlus_re`, `lambdaMinus_re`, `lambdaPlus_im`, `lambdaMinus_im`, `exists_printed_lamReIm_ne`.
* **Exact `P = 1` closed form and `|k| → ∞` asymptotics**: `lambdaPlus_P_eq_one_re`,
  `lambdaMinus_P_eq_one_re`, `lambdaPlus_P_eq_one_im`, `lambdaMinus_P_eq_one_im`,
  `lambdaPlus_asymp_of_gt_one`, `lambdaMinus_asymp_of_gt_one`,
  `lambdaPlus_asymp_of_lt_one`, `lambdaMinus_asymp_of_lt_one`,
  `exists_printed_lemma63_P_eq_one_conflict`, `exists_printed_lemma63_lambdaMinus_im_conflict`.

## Source correspondence

* Section 6, line 1065, `\eqref{flim}`, `\eqref{eq:lambdapm}`–`\eqref{eq:XY}`,
  `\label{rem:limcase}`, `\label{lem:lambdaasymp}`:
  `re_inner_tmbOperatorComplex_self_equalVelocity`, `equalVelCharDelta`, `lambdaPlus`,
  `lambdaMinus`, `equalVelCharDelta_eq_zero_iff_lambdaPlus_or_lambdaMinus`,
  `lambdaPlus_neg_of_ne_one`, `lambdaMinus_neg_of_ne_one`, `lambdaPlus_asymp_of_gt_one`,
  `lambdaMinus_asymp_of_gt_one`, `lambdaPlus_asymp_of_lt_one`, `lambdaMinus_asymp_of_lt_one`.

## Formalization notes

* Line 1065 (`arXiv:2605.15973v1`) omits the factor `R` in `dE/dt = -∫ |Pc - q|² dx`; refuted by
  `exists_printed_equalVel_dEdt_missing_R_ne`.
* `\eqref{eq:lamReIm}`–`\eqref{eq:UV}` (lines 1107–1115) places `±` outside
  `-π k (v₀ - 1)/4 + V(k)/2` and uses a vanishing `sign(0) = 0` at `P = 1`; refuted by
  `exists_printed_lamReIm_ne`.
* `\label{lem:lambdaasymp}` (lines 1126–1194) states overlapping `P ≥ 1` and `P ≤ 1`
  branches that disagree at `P = 1` and prints `-π k / 2` instead of `-π v₀ k / 2` in `Im(λ_k^-)`;
  refuted by `exists_printed_lemma63_P_eq_one_conflict` and
  `exists_printed_lemma63_lambdaMinus_im_conflict`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Asymptotics Complex Filter MeasureTheory NormedSpace Real Set Topology
open scoped InnerProductSpace Matrix

/-! ### 1. Equal-Velocity Energy Dissipation and Return-Map Matrix Exponential -/

/-- Equal-velocity specialization of the quadratic energy-dissipation identity: when all four zone
velocities coincide (`v = fun _ ↦ v₀` with `0 < v₀`), all four port-boundary terms vanish and
`Re ⟪A u, u⟫_ℂ = -R ∫_{-2}^2 |P c - q|² dx`. -/
theorem re_inner_tmbOperatorComplex_self_equalVelocity {v₀ : ℝ} (hv₀ : 0 < v₀) (R P : ℝ)
    (u : (tmbOperatorComplex (fun _ : Fin 4 ↦ v₀) R P).domain) :
    (⟪tmbOperatorComplex (fun _ : Fin 4 ↦ v₀) R P u, (u : TMBComplexSpace)⟫_ℂ).re =
      -R * ∫ x in Set.Ioo (-2 : ℝ) 2,
        ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2 := by
  have h := re_inner_tmbOperatorComplex_self (v := fun _ : Fin 4 ↦ v₀) (fun _ ↦ hv₀) R P u
  simpa only [sub_self, mul_zero, zero_mul, sub_zero] using h

/-- Refutation of the printed equal-velocity dissipation rate `-∫_{-2}^2 |Pc - q|² dx` (omitting
the factor `R`): at `v₀ = 1, R = 2, P = 1` on the constant domain state `(c, q) ≡ (1, 0)`, the
true rate `Re ⟪A u, u⟫_ℂ` is `-8` whereas the printed expression evaluates to `-4`. -/
theorem exists_printed_equalVel_dEdt_missing_R_ne :
    ∃ (v₀ R P : ℝ), 0 < v₀ ∧ 0 < R ∧ 0 < P ∧
      ∃ (u : (tmbOperatorComplex (fun _ : Fin 4 ↦ v₀) R P).domain),
        (⟪tmbOperatorComplex (fun _ : Fin 4 ↦ v₀) R P u, (u : TMBComplexSpace)⟫_ℂ).re ≠
          -(∫ x in Set.Ioo (-2 : ℝ) 2,
            ‖(P : ℂ) * (u : TMBComplexSpace).fst x - (u : TMBComplexSpace).snd x‖ ^ 2) := by
  have hmem : ∀ a : ℂ, MemLp (fun _ : ℝ ↦ a) 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
    fun a ↦ memLp_const a
  let fLp : ℂ → Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := fun a ↦ (hmem a).toLp (fun _ ↦ a)
  have hf_h1 : ∀ a : ℂ, fLp a ∈ piecewiseH1SubmoduleComplex := fun a i ↦
    ⟨fun _ ↦ a, TauCeti.isInH1Interval_of_contDiff contDiff_const,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (MemLp.coeFn_toLp (hmem a))⟩
  have htrL : ∀ a i, traceLeftComplex ⟨fLp a, hf_h1 a⟩ i = a := fun a i ↦
    traceLeftComplex_eq_of_isInH1 ⟨fLp a, hf_h1 a⟩ i
      (TauCeti.isInH1Interval_of_contDiff contDiff_const)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (MemLp.coeFn_toLp (hmem a)))
  have htrR : ∀ a i, traceRightComplex ⟨fLp a, hf_h1 a⟩ i = a := fun a i ↦
    traceRightComplex_eq_of_isInH1 ⟨fLp a, hf_h1 a⟩ i
      (TauCeti.isInH1Interval_of_contDiff contDiff_const)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (MemLp.coeFn_toLp (hmem a)))
  let u0 : TMBComplexSpace := WithLp.toLp 2 (fLp 1, fLp 0)
  have hu0_mem : u0 ∈ tmbDomainComplex (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    refine ⟨hf_h1 1, hf_h1 0, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
    · change traceRightComplex ⟨fLp 1, hf_h1 1⟩ 0 = traceLeftComplex ⟨fLp 1, hf_h1 1⟩ 1
      rw [htrR, htrL]
    · change traceRightComplex ⟨fLp 1, hf_h1 1⟩ 2 = traceLeftComplex ⟨fLp 1, hf_h1 1⟩ 3
      rw [htrR, htrL]
    · change ((1 : ℝ) : ℂ) * traceLeftComplex ⟨fLp 1, hf_h1 1⟩ 0 =
        ((1 : ℝ) : ℂ) * traceRightComplex ⟨fLp 1, hf_h1 1⟩ 3
      rw [htrL, htrR]
    · change ((1 : ℝ) : ℂ) * traceLeftComplex ⟨fLp 1, hf_h1 1⟩ 2 =
        ((1 : ℝ) : ℂ) * traceRightComplex ⟨fLp 1, hf_h1 1⟩ 1
      rw [htrL, htrR]
    · change traceRightComplex ⟨fLp 0, hf_h1 0⟩ i = traceLeftComplex ⟨fLp 0, hf_h1 0⟩ (i + 1)
      rw [htrR, htrL]
  refine ⟨1, 2, 1, by norm_num, by norm_num, by norm_num, ⟨u0, hu0_mem⟩, ?_⟩
  rw [re_inner_tmbOperatorComplex_self_equalVelocity (by norm_num)]
  have hae : (fun x ↦ ‖((1 : ℝ) : ℂ) * u0.fst x - u0.snd x‖ ^ 2)
      =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [MemLp.coeFn_toLp (hmem 1), MemLp.coeFn_toLp (hmem 0)] with x hx1 hx0
    change ‖((1 : ℝ) : ℂ) * fLp 1 x - fLp 0 x‖ ^ 2 = 1; rw [hx1, hx0]; norm_num
  have hint : (∫ x in Set.Ioo (-2 : ℝ) 2,
      ‖((1 : ℝ) : ℂ) * (u0 : TMBComplexSpace).fst x - (u0 : TMBComplexSpace).snd x‖ ^ 2) = 4 := by
    rw [MeasureTheory.integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
  rw [hint]; norm_num

/-- Constant-velocity `2 × 2` spatial ODE generator matrix `F(λ)` in `∂_x (c, q)ᵀ = F(λ) (c, q)ᵀ`
for equal liquid velocity `v₀ > 0`. -/
noncomputable def equalVelMatrix (v₀ R P : ℝ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => -(lam + ((P ^ 2 * R : ℝ) : ℂ)) / (v₀ : ℂ)
    | 0, 1 => ((P * R : ℝ) : ℂ) / (v₀ : ℂ)
    | 1, 0 => -((P * R : ℝ) : ℂ)
    | 1, 1 => lam + (R : ℂ)

theorem equalVelMatrix_def (v₀ R P : ℝ) (lam : ℂ) :
    equalVelMatrix v₀ R P lam = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => -(lam + ((P ^ 2 * R : ℝ) : ℂ)) / (v₀ : ℂ)
      | 0, 1 => ((P * R : ℝ) : ℂ) / (v₀ : ℂ)
      | 1, 0 => -((P * R : ℝ) : ℂ)
      | 1, 1 => lam + (R : ℂ) := rfl

/-- Auxiliary half-trace parameter `α(λ) = ((v₀ - 1) λ + (v₀ - P²) R) / 2` of `v₀ F(λ)`. -/
noncomputable def equalVelAlpha (v₀ R P : ℝ) (lam : ℂ) : ℂ :=
  (((v₀ - 1 : ℝ) : ℂ) * lam + ((v₀ - P ^ 2 : ℝ) : ℂ) * (R : ℂ)) / 2

/-- Auxiliary determinant parameter `β(λ) = λ² + λ R (1 + P²)`. -/
noncomputable def equalVelBeta (R P : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 + lam * (R : ℂ) * (1 + (P : ℂ) ^ 2)

/-- Half-splitting eigenvalue root `μ(λ) = √((α(λ)/v₀)² + β(λ)/v₀)` of the traceless part of
`F(λ)`. -/
noncomputable def equalVelMu (v₀ R P : ℝ) (lam : ℂ) : ℂ :=
  Complex.sqrt ((equalVelAlpha v₀ R P lam / (v₀ : ℂ)) ^ 2 + equalVelBeta R P lam / (v₀ : ℂ))

private lemma hasSum_cosh_and_sinh_series (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n) / ((2 * n).factorial : ℂ)) (Complex.cosh z) ∧
    HasSum (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)) (Complex.sinh z) := by
  have hp := NormedSpace.expSeries_div_hasSum_exp z
  have hm := NormedSpace.expSeries_div_hasSum_exp (-z)
  rw [← Complex.exp_eq_exp_ℂ] at hp hm
  have hinj2 : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  have hinj21 : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
  have hpe : Summable (fun n : ℕ ↦ z ^ (2 * n) / ((2 * n).factorial : ℂ)) :=
    hp.summable.comp_injective hinj2
  have hpo : Summable (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)) :=
    hp.summable.comp_injective hinj21
  have heq_p : ∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℂ) +
      ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) = Complex.exp z :=
    (tsum_even_add_odd (f := fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) hpe hpo).trans hp.tsum_eq
  have heq_m : ∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℂ) -
      ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) = Complex.exp (-z) := by
    have hme : Summable (fun n : ℕ ↦ (-z) ^ (2 * n) / ((2 * n).factorial : ℂ)) :=
      hm.summable.comp_injective hinj2
    have hmo : Summable (fun n : ℕ ↦ (-z) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)) :=
      hm.summable.comp_injective hinj21
    have h1 := (tsum_even_add_odd (f := fun k : ℕ ↦ (-z) ^ k / (k.factorial : ℂ)) hme hmo).trans
      hm.tsum_eq
    have hev : (∑' n : ℕ, (-z) ^ (2 * n) / ((2 * n).factorial : ℂ)) =
        ∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℂ) := tsum_congr fun n ↦ by
      rw [neg_pow, Even.neg_one_pow ⟨n, by omega⟩, one_mul]
    have hodd : (∑' n : ℕ, (-z) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)) =
        -(∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)) := by
      rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_
      rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩]; ring
    rw [hev, hodd, ← sub_eq_add_neg] at h1; exact h1
  refine ⟨?_, ?_⟩
  · have hsum_c : ∑' n : ℕ, z ^ (2 * n) / ((2 * n).factorial : ℂ) = Complex.cosh z := by
      have h2 := Complex.two_cosh z; linear_combination (heq_p + heq_m - h2) / 2
    exact hsum_c ▸ hpe.hasSum
  · have hsum_s : ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) = Complex.sinh z := by
      have h2 := Complex.two_sinh z; linear_combination (heq_p - heq_m - h2) / 2
    exact hsum_s ▸ hpo.hasSum

private lemma summable_odd_exp_series (t μ : ℂ) :
    Summable (fun n : ℕ ↦ (t ^ (2 * n + 1) * μ ^ (2 * n)) / ((2 * n + 1).factorial : ℂ)) := by
  have hbd : Summable (fun k : ℕ ↦ (‖t‖ * max ‖μ‖ 1) ^ k / (k.factorial : ℝ)) :=
    NormedSpace.expSeries_div_summable (‖t‖ * max ‖μ‖ 1)
  have hle : ∀ n : ℕ, ‖(t ^ (2 * n + 1) * μ ^ (2 * n)) / ((2 * n + 1).factorial : ℂ)‖ ≤
      (‖t‖ * max ‖μ‖ 1) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := fun n ↦ by
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have h1 : ‖μ‖ ^ (2 * n) ≤ (max ‖μ‖ 1) ^ (2 * n + 1) :=
      calc ‖μ‖ ^ (2 * n) ≤ (max ‖μ‖ 1) ^ (2 * n) :=
            pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
        _ ≤ (max ‖μ‖ 1) ^ (2 * n + 1) := by
            rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (le_max_right _ _)
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  exact Summable.of_norm_bounded (hbd.comp_injective (fun _ _ h ↦ by omega)) hle

private lemma exp_smul_traceless_two_by_two {N : Matrix (Fin 2) (Fin 2) ℂ} {μ : ℂ}
    (hsq : N * N = (μ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (t : ℂ) :
    exp (t • N) = Complex.cosh (t * μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (∑' n : ℕ, (t ^ (2 * n + 1) * μ ^ (2 * n)) / ((2 * n + 1).factorial : ℂ)) • N := by
  have hpow : ∀ n : ℕ, N ^ (2 * n) = (μ ^ (2 * n)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      N ^ (2 * n + 1) = (μ ^ (2 * n)) • N := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      constructor
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, ih.2, Matrix.smul_mul, hsq,
          smul_smul]; congr 1; ring
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, pow_two, ih.2,
          Matrix.smul_mul, hsq, Matrix.mul_smul, Matrix.mul_one, smul_smul]; congr 1; ring
  have hcosh := (hasSum_cosh_and_sinh_series (t * μ)).1
  have hsum_even := hcosh.summable.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hsum_odd_scalar := summable_odd_exp_series t μ
  have hsum_odd := hsum_odd_scalar.smul_const N
  have hexp_eq : exp (t • N) = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • (t • N) ^ k) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  rw [hexp_eq]
  have heven_odd := tsum_even_add_odd
    (f := fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (t • N) ^ k))
    (hsum_even.congr fun n ↦ by rw [smul_pow, (hpow n).1, smul_smul, smul_smul]; congr 1; ring)
    (hsum_odd.congr fun n ↦ by rw [smul_pow, (hpow n).2, smul_smul, smul_smul]; congr 1; ring)
  rw [← heven_odd]
  have h1 : (∑' n : ℕ, (((2 * n).factorial : ℂ)⁻¹ • (t • N) ^ (2 * n))) =
      Complex.cosh (t * μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← hcosh.tsum_eq, ← hcosh.summable.tsum_smul_const]
    refine tsum_congr fun n ↦ ?_; rw [smul_pow, (hpow n).1, smul_smul, smul_smul]; congr 1; ring
  have h2 : (∑' n : ℕ, (((2 * n + 1).factorial : ℂ)⁻¹ • (t • N) ^ (2 * n + 1))) =
      (∑' n : ℕ, (t ^ (2 * n + 1) * μ ^ (2 * n)) / ((2 * n + 1).factorial : ℂ)) • N := by
    rw [← hsum_odd_scalar.tsum_smul_const]
    refine tsum_congr fun n ↦ ?_; rw [smul_pow, (hpow n).2, smul_smul, smul_smul]; congr 1; ring
  rw [h1, h2]

private lemma equalVelMatrix_decomp {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (R P : ℝ) (lam : ℂ) :
    let F := equalVelMatrix v₀ R P lam
    let a := equalVelAlpha v₀ R P lam / (v₀ : ℂ)
    let N := F - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    F = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N ∧
    Matrix.trace N = 0 ∧
    N * N = (equalVelMu v₀ R P lam ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro F a N
  have hv : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
  have hmu : equalVelMu v₀ R P lam ^ 2 = a ^ 2 + equalVelBeta R P lam / (v₀ : ℂ) :=
    Complex.sq_sqrt _
  refine ⟨by simp [N], ?_, ?_⟩
  · simp only [N, F, a, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, equalVelMatrix, Matrix.of_apply, equalVelAlpha,
      smul_eq_mul, ↓reduceIte, mul_one]
    push_cast; field_simp [hv]; ring
  · rw [hmu]; ext r c
    fin_cases r <;> fin_cases c <;>
      (simp only [N, F, a, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_two, equalVelMatrix, Matrix.of_apply, equalVelAlpha, equalVelBeta,
        smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq];
        push_cast; field_simp [hv]; ring)

/-- Exact closed-form exponential `exp (t • equalVelMatrix v₀ R P lam)` valid unconditionally for
all `λ ∈ ℂ` (including the repeated-root case `μ = 0`). -/
theorem exp_mul_equalVelMatrix {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (R P : ℝ) (lam t : ℂ) :
    let a := equalVelAlpha v₀ R P lam / (v₀ : ℂ)
    let μ := equalVelMu v₀ R P lam
    let N := equalVelMatrix v₀ R P lam - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    exp (t • equalVelMatrix v₀ R P lam) =
      Complex.exp (t * a) • (Complex.cosh (t * μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (∑' n : ℕ, (t ^ (2 * n + 1) * μ ^ (2 * n)) / ((2 * n + 1).factorial : ℂ)) • N) := by
  intro a μ N
  obtain ⟨hF, _, hN2⟩ := equalVelMatrix_decomp hv₀ R P lam
  have hcomm : Commute ((t * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (t • N) := by
    rw [Commute, SemiconjBy]; simp [smul_smul, mul_comm]
  have hts : t • equalVelMatrix v₀ R P lam = (t * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • N := by
    conv_lhs => rw [hF, smul_add, smul_smul]
  have hexp_scalar : exp ((t * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Complex.exp (t * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hdiag : ((t * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Matrix.diagonal (fun _ ↦ t * a) := by
      ext r c; by_cases h : r = c <;> simp [h]
    rw [hdiag, Matrix.exp_diagonal]
    ext r c; by_cases h : r = c <;> simp [h, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rw [hts, Matrix.exp_add_of_commute _ _ hcomm, hexp_scalar, exp_smul_traceless_two_by_two hN2 t,
    Matrix.smul_mul, Matrix.one_mul]

/-- Closed-form trace `trace (exp (4 • F(λ))) = 2 exp(4α/v₀) cosh(4 μ(λ))` for all `λ ∈ ℂ`. -/
theorem trace_exp_four_equalVelMatrix {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (R P : ℝ) (lam : ℂ) :
    Matrix.trace (exp ((4 : ℂ) • equalVelMatrix v₀ R P lam)) =
      2 * Complex.exp (4 * equalVelAlpha v₀ R P lam / (v₀ : ℂ)) *
        Complex.cosh (4 * equalVelMu v₀ R P lam) := by
  obtain ⟨_, htrN, _⟩ := equalVelMatrix_decomp hv₀ R P lam
  rw [exp_mul_equalVelMatrix hv₀ R P lam 4, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, htrN, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_ofNat, mul_div_assoc]; ring

/-- Closed-form determinant `det (exp (4 • F(λ))) = exp(8α/v₀)` for all `λ ∈ ℂ`. -/
theorem det_exp_four_equalVelMatrix {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (R P : ℝ) (lam : ℂ) :
    Matrix.det (exp ((4 : ℂ) • equalVelMatrix v₀ R P lam)) =
      Complex.exp (8 * equalVelAlpha v₀ R P lam / (v₀ : ℂ)) := by
  obtain ⟨_, htrN, hN2⟩ := equalVelMatrix_decomp hv₀ R P lam
  set a := equalVelAlpha v₀ R P lam / (v₀ : ℂ)
  set μ := equalVelMu v₀ R P lam
  set N := equalVelMatrix v₀ R P lam - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  set s := ∑' n : ℕ, ((4 : ℂ) ^ (2 * n + 1) * μ ^ (2 * n)) / ((2 * n + 1).factorial : ℂ)
  have htr : N 0 0 + N 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htrN
  have hdetN : Matrix.det N = -(μ ^ 2) := by
    have h00 : (N * N) 0 0 = μ ^ 2 := by simpa using congrFun (congrFun hN2 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
    rw [Matrix.det_fin_two]; linear_combination -h00 + N 0 0 * htr
  have hmul_s : μ * s = Complex.sinh (4 * μ) := by
    have hms := (summable_odd_exp_series 4 μ).hasSum.mul_left μ
    refine hms.unique ((hasSum_cosh_and_sinh_series (4 * μ)).2.congr_fun fun n ↦ ?_); ring
  have hcosh_sq : Complex.cosh (4 * μ) ^ 2 - (μ * s) ^ 2 = 1 := by
    rw [hmul_s]; exact Complex.cosh_sq_sub_sinh_sq (4 * μ)
  rw [exp_mul_equalVelMatrix hv₀ R P lam 4, Matrix.det_smul, Fintype.card_fin]
  have hdet_inner : Matrix.det (Complex.cosh (4 * μ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + s • N) =
      1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, mul_one, mul_zero, zero_add]
    rw [Matrix.det_fin_two] at hdetN
    linear_combination hcosh_sq + s ^ 2 * hdetN + Complex.cosh (4 * μ) * s * htr
  rw [hdet_inner, mul_one, ← Complex.exp_nat_mul]; congr 1; ring

/-- Equal-velocity characteristic determinant `Δ(λ) = exp(4α/v₀)(2 cosh(4μ) - exp(4α/v₀)) - 1`,
equal to `-det(exp(4 F(λ)) - I) = trace(exp(4 F(λ))) - det(exp(4 F(λ))) - 1`. -/
noncomputable def equalVelCharDelta (v₀ R P : ℝ) (lam : ℂ) : ℂ :=
  Complex.exp (4 * equalVelAlpha v₀ R P lam / (v₀ : ℂ)) *
    (2 * Complex.cosh (4 * equalVelMu v₀ R P lam) -
      Complex.exp (4 * equalVelAlpha v₀ R P lam / (v₀ : ℂ))) - 1

theorem equalVelCharDelta_eq_trace_sub_det_sub_one {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (R P : ℝ) (lam : ℂ) :
    equalVelCharDelta v₀ R P lam =
      Matrix.trace (exp ((4 : ℂ) • equalVelMatrix v₀ R P lam)) -
        Matrix.det (exp ((4 : ℂ) • equalVelMatrix v₀ R P lam)) - 1 := by
  rw [equalVelCharDelta, trace_exp_four_equalVelMatrix hv₀, det_exp_four_equalVelMatrix hv₀]
  have h2 : Complex.exp (8 * equalVelAlpha v₀ R P lam / (v₀ : ℂ)) =
      Complex.exp (4 * equalVelAlpha v₀ R P lam / (v₀ : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [h2]; ring

/-- In the equal-velocity limit, `λ = 0` is always a root of `Δ(λ) = 0`. -/
theorem equalVelCharDelta_zero (v₀ R P : ℝ) :
    equalVelCharDelta v₀ R P 0 = 0 := by
  have hbeta : equalVelBeta R P 0 = 0 := by simp [equalVelBeta]
  set z := equalVelAlpha v₀ R P 0 / (v₀ : ℂ)
  have hmu_sq : equalVelMu v₀ R P 0 ^ 2 = z ^ 2 := by
    rw [equalVelMu, Complex.sq_sqrt, hbeta, zero_div, add_zero]
  have hcosh : Complex.cosh (4 * equalVelMu v₀ R P 0) = Complex.cosh (4 * z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hmu_sq with h | h <;> simp [h]
  rw [equalVelCharDelta, show 4 * equalVelAlpha v₀ R P 0 / (v₀ : ℂ) = 4 * z by ring, hcosh,
    Complex.two_cosh]
  have hexp_inv : Complex.exp (4 * z) * Complex.exp (-(4 * z)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination hexp_inv

/-- Exact spectral equivalence: `Δ(λ) = 0` if and only if `F(λ)` admits an eigenvalue `i π k / 2`
for some integer `k : ℤ`. -/
theorem equalVelCharDelta_eq_zero_iff_exists_det_eq_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (R P : ℝ)
    (lam : ℂ) :
    equalVelCharDelta v₀ R P lam = 0 ↔
      ∃ k : ℤ, Matrix.det (equalVelMatrix v₀ R P lam -
        ((Real.pi * (k : ℝ) / 2 : ℝ) * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  set a := equalVelAlpha v₀ R P lam / (v₀ : ℂ)
  set μ := equalVelMu v₀ R P lam
  have hdelta : equalVelCharDelta v₀ R P lam =
      -(Complex.exp (4 * (a + μ)) - 1) * (Complex.exp (4 * (a - μ)) - 1) := by
    rw [equalVelCharDelta, show 4 * equalVelAlpha v₀ R P lam / (v₀ : ℂ) = 4 * a by ring,
      Complex.two_cosh]
    have h1 : Complex.exp (4 * (a + μ)) = Complex.exp (4 * a) * Complex.exp (4 * μ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (4 * (a - μ)) = Complex.exp (4 * a) * Complex.exp (-(4 * μ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h3 : Complex.exp (4 * μ) * Complex.exp (-(4 * μ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1, h2]; linear_combination Complex.exp (4 * a) ^ 2 * h3
  have hdet_eq : ∀ s : ℂ, Matrix.det (equalVelMatrix v₀ R P lam - s • 1) =
      (s - (a + μ)) * (s - (a - μ)) := fun s ↦ by
    have hv : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
    have hmu2 : μ ^ 2 = a ^ 2 + equalVelBeta R P lam / (v₀ : ℂ) := Complex.sq_sqrt _
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, mul_one, mul_zero, sub_zero, equalVelMatrix, Matrix.of_apply]
    have hstep : (s - (a + μ)) * (s - (a - μ)) =
        s ^ 2 - 2 * a * s - equalVelBeta R P lam / (v₀ : ℂ) := by linear_combination -hmu2
    rw [hstep]; dsimp only [a, equalVelAlpha, equalVelBeta]; push_cast; field_simp [hv]; ring
  rw [hdelta, neg_mul, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    Complex.exp_eq_one_iff, Complex.exp_eq_one_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;> refine ⟨k, ?_⟩ <;> rw [hdet_eq] <;>
      [apply mul_eq_zero_of_left; apply mul_eq_zero_of_right] <;>
      (push_cast; linear_combination -hk / 4)
  · rintro ⟨k, hk⟩
    rw [hdet_eq, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hk
    rcases hk with h | h
    · left; refine ⟨k, ?_⟩; push_cast at h; linear_combination -4 * h
    · right; refine ⟨k, ?_⟩; push_cast at h; linear_combination -4 * h

/-- Equivalence of `det(F(λ) - (i π k / 2) I) = 0` with the explicit complex quadratic equation
`λ² + (R(1 + P²) + i π k (v₀ - 1)/2) λ + i π k R (v₀ - P²)/2 + v₀ π² k² / 4 = 0`. -/
theorem det_equalVelMatrix_sub_imag_eq_zero_iff {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (R P : ℝ) (lam : ℂ)
    (k : ℤ) :
    Matrix.det (equalVelMatrix v₀ R P lam -
        ((Real.pi * (k : ℝ) / 2 : ℝ) * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ↔
      lam ^ 2 + ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) * lam +
        ((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
        ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ) = 0 := by
  have hv : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
  have hdet : Matrix.det (equalVelMatrix v₀ R P lam -
      ((Real.pi * (k : ℝ) / 2 : ℝ) * I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      -(lam ^ 2 + ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) *
        lam + ((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
        ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ)) / (v₀ : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, mul_one, mul_zero, sub_zero, equalVelMatrix, Matrix.of_apply]
    push_cast; field_simp [hv]; ring_nf; rw [I_sq]; ring
  rw [hdet, div_eq_zero_iff, neg_eq_zero]; simp [hv]

/-! ### 2. Explicit Eigenvalue Branches `λ_k^±` and Real/Imaginary Part Decomposition -/

/-- Real part `X(k) = -π² k² (v₀ + 1)² / 4 + R² (1 + P²)²` of the quadratic discriminant. -/
noncomputable def equalVelDiscX (v₀ R P : ℝ) (k : ℤ) : ℝ :=
  -(Real.pi ^ 2 * (k : ℝ) ^ 2 / 4) * (v₀ + 1) ^ 2 + R ^ 2 * (1 + P ^ 2) ^ 2

theorem equalVelDiscX_def (v₀ R P : ℝ) (k : ℤ) :
    equalVelDiscX v₀ R P k =
      -(Real.pi ^ 2 * (k : ℝ) ^ 2 / 4) * (v₀ + 1) ^ 2 + R ^ 2 * (1 + P ^ 2) ^ 2 := rfl

/-- Imaginary part `Y(k) = π R (P² - 1) (v₀ + 1) k` of the quadratic discriminant. -/
noncomputable def equalVelDiscY (v₀ R P : ℝ) (k : ℤ) : ℝ :=
  Real.pi * R * (P ^ 2 - 1) * (v₀ + 1) * (k : ℝ)

theorem equalVelDiscY_def (v₀ R P : ℝ) (k : ℤ) :
    equalVelDiscY v₀ R P k = Real.pi * R * (P ^ 2 - 1) * (v₀ + 1) * (k : ℝ) := rfl

/-- Real part `U(k) = √((√(X(k)² + Y(k)²) + X(k)) / 2)` of the principal discriminant
square root. -/
noncomputable def equalVelDiscU (v₀ R P : ℝ) (k : ℤ) : ℝ :=
  Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) +
    equalVelDiscX v₀ R P k) / 2)

theorem equalVelDiscU_def (v₀ R P : ℝ) (k : ℤ) :
    equalVelDiscU v₀ R P k =
      Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) +
        equalVelDiscX v₀ R P k) / 2) := rfl

/-- Signed imaginary part `V(k) = (if 0 ≤ Y(k) then 1 else -1) * √((√(X²+Y²) - X) / 2)` of the
principal discriminant square root `Complex.sqrt (X(k) + i Y(k))`. -/
noncomputable def equalVelDiscV (v₀ R P : ℝ) (k : ℤ) : ℝ :=
  (if 0 ≤ equalVelDiscY v₀ R P k then (1 : ℝ) else -1) *
    Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) -
      equalVelDiscX v₀ R P k) / 2)

theorem equalVelDiscV_def (v₀ R P : ℝ) (k : ℤ) :
    equalVelDiscV v₀ R P k =
      (if 0 ≤ equalVelDiscY v₀ R P k then (1 : ℝ) else -1) *
        Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) -
          equalVelDiscX v₀ R P k) / 2) := rfl

/-- Upper (`+`) eigenvalue branch `λ_k^+` in the equal-velocity limit. -/
noncomputable def lambdaPlus (v₀ R P : ℝ) (k : ℤ) : ℂ :=
  -(1 / 2 : ℂ) * ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) +
    (1 / 2 : ℂ) * Complex.sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I)

theorem lambdaPlus_def (v₀ R P : ℝ) (k : ℤ) :
    lambdaPlus v₀ R P k =
      -(1 / 2 : ℂ) * ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) +
        (1 / 2 : ℂ) *
          Complex.sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I) := rfl

/-- Lower (`-`) eigenvalue branch `λ_k^-` in the equal-velocity limit. -/
noncomputable def lambdaMinus (v₀ R P : ℝ) (k : ℤ) : ℂ :=
  -(1 / 2 : ℂ) * ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) -
    (1 / 2 : ℂ) * Complex.sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I)

theorem lambdaMinus_def (v₀ R P : ℝ) (k : ℤ) :
    lambdaMinus v₀ R P k =
      -(1 / 2 : ℂ) * ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) -
        (1 / 2 : ℂ) *
          Complex.sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I) := rfl

private lemma equalVelDisc_eq (v₀ R P : ℝ) (k : ℤ) :
    ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) ^ 2 -
      4 * (((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
        ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ)) =
    (equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I := by
  dsimp only [equalVelDiscX, equalVelDiscY]; push_cast; ring_nf; rw [I_sq]; ring

/-- `lambdaPlus v₀ R P k` solves the equal-velocity characteristic quadratic for every `k : ℤ`. -/
theorem lambdaPlus_quadratic (v₀ R P : ℝ) (k : ℤ) :
    lambdaPlus v₀ R P k ^ 2 +
      ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) *
        lambdaPlus v₀ R P k +
      ((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
      ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ) = 0 := by
  have hsq := Complex.sq_sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I)
  rw [lambdaPlus]; linear_combination (1 / 4 : ℂ) * hsq - (1 / 4 : ℂ) * equalVelDisc_eq v₀ R P k

/-- `lambdaMinus v₀ R P k` solves the equal-velocity characteristic quadratic for every `k : ℤ`. -/
theorem lambdaMinus_quadratic (v₀ R P : ℝ) (k : ℤ) :
    lambdaMinus v₀ R P k ^ 2 +
      ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) *
        lambdaMinus v₀ R P k +
      ((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
      ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ) = 0 := by
  have hsq := Complex.sq_sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I)
  rw [lambdaMinus]; linear_combination (1 / 4 : ℂ) * hsq - (1 / 4 : ℂ) * equalVelDisc_eq v₀ R P k

/-- Complete root factorization of the equal-velocity characteristic function:
`equalVelCharDelta v₀ R P lam = 0` iff `lam = lambdaPlus v₀ R P k` or `lam = lambdaMinus v₀ R P k`
for some `k : ℤ`. -/
theorem equalVelCharDelta_eq_zero_iff_lambdaPlus_or_lambdaMinus {v₀ : ℝ} (hv₀ : v₀ ≠ 0)
    (R P : ℝ) (lam : ℂ) :
    equalVelCharDelta v₀ R P lam = 0 ↔
      ∃ k : ℤ, lam = lambdaPlus v₀ R P k ∨ lam = lambdaMinus v₀ R P k := by
  rw [equalVelCharDelta_eq_zero_iff_exists_det_eq_zero hv₀]
  refine exists_congr fun k ↦ ?_
  rw [det_equalVelMatrix_sub_imag_eq_zero_iff hv₀]
  have hsq := Complex.sq_sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I)
  have hfact : lam ^ 2 +
      ((R * (1 + P ^ 2) : ℝ) + ((Real.pi * (k : ℝ) * (v₀ - 1) / 2 : ℝ) : ℂ) * I) * lam +
      ((Real.pi * (k : ℝ) * R * (v₀ - P ^ 2) / 2 : ℝ) : ℂ) * I +
      ((v₀ * Real.pi ^ 2 * (k : ℝ) ^ 2 / 4 : ℝ) : ℂ) =
      (lam - lambdaPlus v₀ R P k) * (lam - lambdaMinus v₀ R P k) := by
    rw [lambdaPlus, lambdaMinus]
    linear_combination (1 / 4 : ℂ) * hsq - (1 / 4 : ℂ) * equalVelDisc_eq v₀ R P k
  rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma sqrt_disc_eq_U_add_V (v₀ R P : ℝ) (k : ℤ) :
    Complex.sqrt ((equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I) =
      (equalVelDiscU v₀ R P k : ℂ) + (equalVelDiscV v₀ R P k : ℂ) * I := by
  set z : ℂ := (equalVelDiscX v₀ R P k : ℂ) + (equalVelDiscY v₀ R P k : ℂ) * I
  have hre : z.re = equalVelDiscX v₀ R P k := by simp [z]
  have him : z.im = equalVelDiscY v₀ R P k := by simp [z]
  have hnorm : ‖z‖ = Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  rw [Complex.sqrt_eq_real_add_ite, hre, him, hnorm, equalVelDiscU, equalVelDiscV]
  split_ifs <;> simp

private lemma sqrt_disc_zero {R : ℝ} (hR : 0 ≤ R) (v₀ P : ℝ) :
    Complex.sqrt ((equalVelDiscX v₀ R P 0 : ℂ) + (equalVelDiscY v₀ R P 0 : ℂ) * I) =
      ((R * (1 + P ^ 2) : ℝ) : ℂ) := by
  have h0 : 0 ≤ R * (1 + P ^ 2) := mul_nonneg hR (by positivity)
  rw [sqrt_disc_eq_U_add_V]
  have hX : equalVelDiscX v₀ R P 0 = (R * (1 + P ^ 2)) ^ 2 := by simp [equalVelDiscX]; ring
  have hY : equalVelDiscY v₀ R P 0 = 0 := by simp [equalVelDiscY]
  have hU : equalVelDiscU v₀ R P 0 = R * (1 + P ^ 2) := by
    rw [equalVelDiscU, hX, hY, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (sq_nonneg _),
      add_self_div_two, Real.sqrt_sq h0]
  have hV : equalVelDiscV v₀ R P 0 = 0 := by
    rw [equalVelDiscV, hX, hY, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (sq_nonneg _),
      sub_self, zero_div, Real.sqrt_zero, mul_zero]
  rw [hU, hV]; simp

/-- At `k = 0`, `λ_0^+ = 0` for all `R ≥ 0`. -/
theorem lambdaPlus_zero {R : ℝ} (hR : 0 ≤ R) (v₀ P : ℝ) : lambdaPlus v₀ R P 0 = 0 := by
  rw [lambdaPlus, sqrt_disc_zero hR]; simp

/-- At `k = 0`, `λ_0^- = -R(1 + P²)` for all `R ≥ 0`. -/
theorem lambdaMinus_zero {R : ℝ} (hR : 0 ≤ R) (v₀ P : ℝ) :
    lambdaMinus v₀ R P 0 = -((R * (1 + P ^ 2) : ℝ) : ℂ) := by
  rw [lambdaMinus, sqrt_disc_zero hR]; simp; ring

/-- Real part of `λ_k^+`: `Re(λ_k^+) = -R(1 + P²)/2 + U(k)/2`. -/
theorem lambdaPlus_re (v₀ R P : ℝ) (k : ℤ) :
    (lambdaPlus v₀ R P k).re = -(R * (1 + P ^ 2)) / 2 + equalVelDiscU v₀ R P k / 2 := by
  rw [lambdaPlus, sqrt_disc_eq_U_add_V]
  norm_num [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]; ring

/-- Real part of `λ_k^-`: `Re(λ_k^-) = -R(1 + P²)/2 - U(k)/2`. -/
theorem lambdaMinus_re (v₀ R P : ℝ) (k : ℤ) :
    (lambdaMinus v₀ R P k).re = -(R * (1 + P ^ 2)) / 2 - equalVelDiscU v₀ R P k / 2 := by
  rw [lambdaMinus, sqrt_disc_eq_U_add_V]
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]; ring

/-- Exact imaginary part of `λ_k^+`: `Im(λ_k^+) = -π k (v₀ - 1)/4 + V(k)/2`. -/
theorem lambdaPlus_im (v₀ R P : ℝ) (k : ℤ) :
    (lambdaPlus v₀ R P k).im =
      -(Real.pi * (k : ℝ) * (v₀ - 1)) / 4 + equalVelDiscV v₀ R P k / 2 := by
  rw [lambdaPlus, sqrt_disc_eq_U_add_V]
  norm_num [Complex.add_im, Complex.mul_im, ← Complex.ofReal_pow]; ring

/-- Exact imaginary part of `λ_k^-`: `Im(λ_k^-) = -π k (v₀ - 1)/4 - V(k)/2`. Note that the drift
term `-π k (v₀ - 1)/4` keeps the minus sign on both branches. -/
theorem lambdaMinus_im (v₀ R P : ℝ) (k : ℤ) :
    (lambdaMinus v₀ R P k).im =
      -(Real.pi * (k : ℝ) * (v₀ - 1)) / 4 - equalVelDiscV v₀ R P k / 2 := by
  rw [lambdaMinus, sqrt_disc_eq_U_add_V]
  norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im, ← Complex.ofReal_pow]; ring

private lemma equalVelDiscX_neg (v₀ R P : ℝ) (k : ℤ) :
    equalVelDiscX v₀ R P (-k) = equalVelDiscX v₀ R P k := by simp [equalVelDiscX]

private lemma equalVelDiscY_neg (v₀ R P : ℝ) (k : ℤ) :
    equalVelDiscY v₀ R P (-k) = -equalVelDiscY v₀ R P k := by simp [equalVelDiscY]

private lemma equalVelDiscU_neg (v₀ R P : ℝ) (k : ℤ) :
    equalVelDiscU v₀ R P (-k) = equalVelDiscU v₀ R P k := by
  simp [equalVelDiscU, equalVelDiscX_neg, equalVelDiscY_neg]

private lemma equalVelDiscV_neg_of_ne_zero {v₀ R P : ℝ} {k : ℤ} (hY : equalVelDiscY v₀ R P k ≠ 0) :
    equalVelDiscV v₀ R P (-k) = -equalVelDiscV v₀ R P k := by
  simp only [equalVelDiscV, equalVelDiscX_neg, equalVelDiscY_neg, neg_sq]
  rcases lt_or_gt_of_ne hY with h | h
  · simp only [show 0 ≤ -equalVelDiscY v₀ R P k by linarith,
      show ¬ (0 ≤ equalVelDiscY v₀ R P k) by linarith, ↓reduceIte]; ring
  · simp only [show ¬ (0 ≤ -equalVelDiscY v₀ R P k) by linarith,
      show 0 ≤ equalVelDiscY v₀ R P k by linarith, ↓reduceIte]; ring

private lemma sq_sub_one_ne_zero {P : ℝ} (hP : 0 < P) (hP1 : P ≠ 1) : P ^ 2 - 1 ≠ 0 := by
  have h1 : (P - 1) * (P + 1) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hP1) (by linarith)
  intro h; exact h1 (by linear_combination h)

/-- Conjugate symmetry `λ_{-k}^+ = star (λ_k^+)` whenever `P ≠ 1` and `k ≠ 0` (so `Y(k) ≠ 0`). -/
theorem lambdaPlus_neg_of_ne_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP : 0 < P)
    (hP1 : P ≠ 1) {k : ℤ} (hk : k ≠ 0) :
    lambdaPlus v₀ R P (-k) = star (lambdaPlus v₀ R P k) := by
  have hY : equalVelDiscY v₀ R P k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hR.ne')
      (sq_sub_one_ne_zero hP hP1)) (by linarith)) (Int.cast_ne_zero.mpr hk)
  apply Complex.ext
  · simp [lambdaPlus_re, equalVelDiscU_neg]
  · simp only [Complex.star_def, Complex.conj_im, lambdaPlus_im, Int.cast_neg,
      equalVelDiscV_neg_of_ne_zero hY]; ring

/-- Conjugate symmetry `λ_{-k}^- = star (λ_k^-)` whenever `P ≠ 1` and `k ≠ 0` (so `Y(k) ≠ 0`). -/
theorem lambdaMinus_neg_of_ne_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP : 0 < P)
    (hP1 : P ≠ 1) {k : ℤ} (hk : k ≠ 0) :
    lambdaMinus v₀ R P (-k) = star (lambdaMinus v₀ R P k) := by
  have hY : equalVelDiscY v₀ R P k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hR.ne')
      (sq_sub_one_ne_zero hP hP1)) (by linarith)) (Int.cast_ne_zero.mpr hk)
  apply Complex.ext
  · simp [lambdaMinus_re, equalVelDiscU_neg]
  · simp only [Complex.star_def, Complex.conj_im, lambdaMinus_im, Int.cast_neg,
      equalVelDiscV_neg_of_ne_zero hY]; ring

/-- Refutation of the printed real/imaginary decomposition of `λ_k^±`:
1. On `λ_k^-` at `(v₀, R, P, k) = (2, 1, 2, 1)`, placing the `±` sign outside `(-π k (v₀ - 1)/4 +
   V(k)/2)` flips the drift term from `-π/4` to `+π/4`.
2. At `(v₀, R, P, k) = (1, 1, 1, 2)`, `Y(k) = 0` and `X(k) = 4 - 4π² < 0`, so the standard sign
   function vanishes and drops `V(k)` whereas `Im(λ_2^+) = √(π² - 1) ≠ 0`. -/
theorem exists_printed_lamReIm_ne :
    let sgnReal : ℝ → ℝ := fun y ↦ if 0 < y then 1 else if y < 0 then -1 else 0
    (∃ (v₀ R P : ℝ) (k : ℤ), 0 < v₀ ∧ 0 < R ∧ 0 < P ∧
      (lambdaMinus v₀ R P k).im ≠
        -((-(Real.pi * (k : ℝ) * (v₀ - 1)) / 4) +
          sgnReal (equalVelDiscY v₀ R P k) *
            Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) -
              equalVelDiscX v₀ R P k) / 2) / 2)) ∧
    (∃ (v₀ R P : ℝ) (k : ℤ), 0 < v₀ ∧ 0 < R ∧ 0 < P ∧
      (lambdaPlus v₀ R P k).im ≠
        (-(Real.pi * (k : ℝ) * (v₀ - 1)) / 4) +
          sgnReal (equalVelDiscY v₀ R P k) *
            Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) -
              equalVelDiscX v₀ R P k) / 2) / 2) := by
  intro sgnReal; constructor
  · refine ⟨2, 1, 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [lambdaMinus_im, equalVelDiscV]
    have hYpos : 0 < equalVelDiscY 2 1 2 1 := by dsimp only [equalVelDiscY]; positivity
    simp only [hYpos.le, ↓reduceIte, sgnReal, hYpos]
    intro h; exact Real.pi_ne_zero (by linarith)
  · refine ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [lambdaPlus_im, equalVelDiscV]
    have hY0 : equalVelDiscY 1 1 1 2 = 0 := by simp [equalVelDiscY]
    have hXneg : equalVelDiscX 1 1 1 2 < 0 := by
      dsimp only [equalVelDiscX]; have hpi := Real.pi_gt_three; nlinarith
    simp only [hY0, le_refl, ↓reduceIte, sgnReal, lt_irrefl, zero_mul, zero_div, add_zero,
      zero_pow two_ne_zero, Real.sqrt_sq_eq_abs, abs_of_neg hXneg, sub_self, mul_zero, neg_zero,
      zero_add, one_mul]
    have hpos : 0 < Real.sqrt ((-equalVelDiscX 1 1 1 2 - equalVelDiscX 1 1 1 2) / 2) :=
      Real.sqrt_pos.mpr (by linarith)
    linarith

/-! ### 3. Exact `P = 1` Closed Form and Sharp `|k| → ∞` Asymptotics -/

private lemma equalVelDiscX_P_eq_one_nonpos {v₀ R : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) {k : ℤ}
    (hk : 4 * R / (Real.pi * (v₀ + 1)) ≤ |(k : ℝ)|) : equalVelDiscX v₀ R 1 k ≤ 0 := by
  have h1 : 4 * R ≤ Real.pi * (v₀ + 1) * |(k : ℝ)| :=
    (div_le_iff₀' (mul_pos Real.pi_pos (by linarith))).mp hk
  have h2 := pow_le_pow_left₀ (by linarith) h1 2
  rw [mul_pow, mul_pow, sq_abs] at h2; dsimp only [equalVelDiscX]; linarith

/-- Exact real part of `λ_k^+` when `P = 1`. -/
theorem lambdaPlus_P_eq_one_re {v₀ R : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (k : ℤ) :
    (lambdaPlus v₀ R 1 k).re =
      if |(k : ℝ)| < 4 * R / (Real.pi * (v₀ + 1)) then
        -R * (1 - Real.sqrt (1 - Real.pi ^ 2 * (k : ℝ) ^ 2 * (v₀ + 1) ^ 2 / (16 * R ^ 2)))
      else -R := by
  have hY0 : equalVelDiscY v₀ R 1 k = 0 := by simp [equalVelDiscY]
  rw [lambdaPlus_re, equalVelDiscU, hY0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  split_ifs with hk
  · have h1 : Real.pi * (v₀ + 1) * |(k : ℝ)| < 4 * R :=
      (lt_div_iff₀' (mul_pos Real.pi_pos (by linarith))).mp hk
    have h2 : (Real.pi * (v₀ + 1) * |(k : ℝ)|) ^ 2 < (4 * R) ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, sq_abs] at h2
    have hXpos : 0 < equalVelDiscX v₀ R 1 k := by dsimp only [equalVelDiscX]; linarith
    rw [abs_of_pos hXpos, show (equalVelDiscX v₀ R 1 k + equalVelDiscX v₀ R 1 k) / 2 =
        (2 * R) ^ 2 * (1 - Real.pi ^ 2 * (k : ℝ) ^ 2 * (v₀ + 1) ^ 2 / (16 * R ^ 2)) by
      dsimp only [equalVelDiscX]; field_simp [hR.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]; ring
  · rw [abs_of_nonpos (equalVelDiscX_P_eq_one_nonpos hv₀ hR (not_lt.mp hk))]; ring_nf; simp

/-- Exact real part of `λ_k^-` when `P = 1`. -/
theorem lambdaMinus_P_eq_one_re {v₀ R : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (k : ℤ) :
    (lambdaMinus v₀ R 1 k).re =
      if |(k : ℝ)| < 4 * R / (Real.pi * (v₀ + 1)) then
        -R * (1 + Real.sqrt (1 - Real.pi ^ 2 * (k : ℝ) ^ 2 * (v₀ + 1) ^ 2 / (16 * R ^ 2)))
      else -R := by
  have hsum : (lambdaPlus v₀ R 1 k).re + (lambdaMinus v₀ R 1 k).re = -2 * R := by
    rw [lambdaPlus_re, lambdaMinus_re]; ring
  rw [lambdaPlus_P_eq_one_re hv₀ hR] at hsum; split_ifs at hsum ⊢ <;> linarith

/-- Exact imaginary part of `λ_k^+` when `P = 1` and `|k| ≥ 4R / (π (v₀ + 1))`. -/
theorem lambdaPlus_P_eq_one_im {v₀ R : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) {k : ℤ}
    (hk : 4 * R / (Real.pi * (v₀ + 1)) ≤ |(k : ℝ)|) :
    (lambdaPlus v₀ R 1 k).im =
      -(Real.pi * (k : ℝ) * (v₀ - 1)) / 4 +
        Real.sqrt (Real.pi ^ 2 * (k : ℝ) ^ 2 * (v₀ + 1) ^ 2 / 4 - 4 * R ^ 2) / 2 := by
  rw [lambdaPlus_im, equalVelDiscV, show equalVelDiscY v₀ R 1 k = 0 by simp [equalVelDiscY]]
  simp only [le_refl, ↓reduceIte, one_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
    abs_of_nonpos (equalVelDiscX_P_eq_one_nonpos hv₀ hR hk)]
  congr 3; dsimp only [equalVelDiscX]; ring

/-- Exact imaginary part of `λ_k^-` when `P = 1` and `|k| ≥ 4R / (π (v₀ + 1))`. -/
theorem lambdaMinus_P_eq_one_im {v₀ R : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) {k : ℤ}
    (hk : 4 * R / (Real.pi * (v₀ + 1)) ≤ |(k : ℝ)|) :
    (lambdaMinus v₀ R 1 k).im =
      -(Real.pi * (k : ℝ) * (v₀ - 1)) / 4 -
        Real.sqrt (Real.pi ^ 2 * (k : ℝ) ^ 2 * (v₀ + 1) ^ 2 / 4 - 4 * R ^ 2) / 2 := by
  have hsum : (lambdaPlus v₀ R 1 k).im + (lambdaMinus v₀ R 1 k).im =
      -(Real.pi * (k : ℝ) * (v₀ - 1)) / 2 := by rw [lambdaPlus_im, lambdaMinus_im]; ring
  rw [lambdaPlus_P_eq_one_im hv₀ hR hk] at hsum; linarith

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private lemma sqrt_one_add_taylor (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)| ≤ |x| ^ 3 := by
  have h1 : 1 / 2 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hpoly : 1 / 2 ≤ 1 + x / 2 - x ^ 2 / 8 := by have := abs_le.mp hx; nlinarith
  have hsq : 1 / 2 ≤ Real.sqrt (1 + x) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiff : (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)) *
      (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8)) = x ^ 3 / 8 - x ^ 4 / 64 := by
    linear_combination Real.sq_sqrt (by linarith : 0 ≤ 1 + x)
  have habs : |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)| ≤ |x ^ 3 / 8 - x ^ 4 / 64| := by
    have hmul := congrArg abs hdiff
    rw [abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8))] at hmul
    nlinarith [abs_nonneg (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8))]
  have h2 : |x ^ 3 / 8| = |x| ^ 3 / 8 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h3 : |x ^ 4 / 64| = |x| ^ 3 * |x| / 64 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 64), pow_succ]
  have hx3 : 0 ≤ |x| ^ 3 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hx hx3
  have htri := abs_sub_le_add_abs (x ^ 3 / 8) (x ^ 4 / 64)
  rw [h2, h3] at htri
  linarith

private lemma abs_sqrt_sub_le {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) :
    |Real.sqrt y - b| ≤ |y - b ^ 2| / b := by
  have hmul : (Real.sqrt y - b) * (Real.sqrt y + b) = y - b ^ 2 := by
    linear_combination Real.sq_sqrt hy
  rw [le_div_iff₀ hb]
  have h1 := congrArg abs hmul
  rw [abs_mul, abs_of_pos (by linarith [Real.sqrt_nonneg y] : 0 < Real.sqrt y + b)] at h1
  nlinarith [abs_nonneg (Real.sqrt y - b), Real.sqrt_nonneg y]

private lemma disc_V_scalar_core {s M D w δ S_rad r : ℝ}
    (hs : 0 < s) (hw_def : w = s ^ 2 - M ^ 2)
    (hw_pos : (3 / 4 : ℝ) * s ^ 2 ≤ w) (hw_le : w ≤ s ^ 2) (hw_gt0 : 0 < w)
    (hM2_ge_D2 : D ^ 2 ≤ M ^ 2) (hδ_def : δ = (2 * s * D / w) ^ 2)
    (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1 / 2) (hδ_bound : δ ≤ 8 * D ^ 2 / s ^ 2)
    (hrt : |S_rad - (1 + δ / 2 - δ ^ 2 / 8)| ≤ |δ| ^ 3)
    (hrS : r = w * S_rad) (hr0 : 0 ≤ r) :
    |Real.sqrt ((r + w) / 2) / 2 - (s - (M ^ 2 - D ^ 2) / (2 * s)) / 2| ≤
      (M ^ 4 / 4 + 4 * M ^ 2 * D ^ 2 + 32 * D ^ 4) / s ^ 3 := by
  have hw_ne : w ≠ 0 := hw_gt0.ne'
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = s - (M ^ 2 - D ^ 2) / (2 * s) := ⟨_, rfl⟩
  rw [← hB_def]
  have hB_ge : s / 2 ≤ B := by
    rw [hB_def]
    have h1 : (M ^ 2 - D ^ 2) / (2 * s) ≤ s / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hMs : M ^ 2 ≤ s ^ 2 := by rw [hw_def] at hw_gt0; linarith
      have hD0 : 0 ≤ D ^ 2 := sq_nonneg D
      linarith
    linarith
  have hrpw_sq : |(r + w) / 2 - B ^ 2| ≤
      (M ^ 4 / 4 + 4 * M ^ 2 * D ^ 2 + 32 * D ^ 4) / s ^ 2 := by
    have hrt1 : |S_rad - (1 + δ / 2)| ≤ δ ^ 2 := by
      have htri := abs_sub_le S_rad (1 + δ / 2 - δ ^ 2 / 8) (1 + δ / 2)
      have h2 : |(1 + δ / 2 - δ ^ 2 / 8) - (1 + δ / 2)| = δ ^ 2 / 8 := by
        rw [show (1 + δ / 2 - δ ^ 2 / 8) - (1 + δ / 2) = -(δ ^ 2 / 8) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
      have h3 : |δ| ^ 3 ≤ δ ^ 2 / 2 := by
        rw [abs_of_nonneg hδ_nonneg, pow_succ]
        have := mul_le_mul_of_nonneg_left hδ_le (sq_nonneg δ)
        linarith
      have hδ2_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
      rw [h2] at htri
      linarith
    have hrpw_id : (r + w) / 2 - B ^ 2 = (w / 2) * (S_rad - (1 + δ / 2)) +
        D ^ 2 * M ^ 2 / w - ((M ^ 2 - D ^ 2) / (2 * s)) ^ 2 := by
      rw [hrS]
      have h1 : (w * S_rad + w) / 2 = (w / 2) * (S_rad - (1 + δ / 2)) + w + w * δ / 4 := by ring
      have h2 : w * δ / 4 = s ^ 2 * D ^ 2 / w := by
        rw [hδ_def, div_pow]; field_simp [hw_ne]; ring
      have h3 : B ^ 2 = s ^ 2 - (M ^ 2 - D ^ 2) + ((M ^ 2 - D ^ 2) / (2 * s)) ^ 2 := by
        rw [hB_def]
        have : 2 * s * ((M ^ 2 - D ^ 2) / (2 * s)) = M ^ 2 - D ^ 2 :=
          mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hs.ne')
        linear_combination -this
      have h4 : w + s ^ 2 * D ^ 2 / w - (s ^ 2 - (M ^ 2 - D ^ 2)) = D ^ 2 * M ^ 2 / w := by
        have hw_sub : w - (s ^ 2 - (M ^ 2 - D ^ 2)) = -D ^ 2 := by rw [hw_def]; ring
        have hfrac : -D ^ 2 + s ^ 2 * D ^ 2 / w = D ^ 2 * (s ^ 2 - w) / w := by
          rw [eq_div_iff hw_ne, add_mul, div_mul_cancel₀ _ hw_ne]; ring
        have hsw : s ^ 2 - w = M ^ 2 := by rw [hw_def]; ring
        calc w + s ^ 2 * D ^ 2 / w - (s ^ 2 - (M ^ 2 - D ^ 2))
            = (w - (s ^ 2 - (M ^ 2 - D ^ 2))) + s ^ 2 * D ^ 2 / w := by ring
          _ = -D ^ 2 + s ^ 2 * D ^ 2 / w := by rw [hw_sub]
          _ = D ^ 2 * (s ^ 2 - w) / w := hfrac
          _ = D ^ 2 * M ^ 2 / w := by rw [hsw]
      rw [h1, h2, h3]; linear_combination h4
    rw [hrpw_id]
    have ht1 : |(w / 2) * (S_rad - (1 + δ / 2))| ≤ 32 * D ^ 4 / s ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < w / 2)]
      have hδ2 := pow_le_pow_left₀ hδ_nonneg hδ_bound 2
      calc (w / 2) * |S_rad - (1 + δ / 2)|
          ≤ (s ^ 2 / 2) * (8 * D ^ 2 / s ^ 2) ^ 2 :=
              mul_le_mul (show w / 2 ≤ s ^ 2 / 2 by linarith) (hrt1.trans hδ2)
                (abs_nonneg _) (by positivity)
        _ = 32 * D ^ 4 / s ^ 2 := by field_simp [hs.ne']; ring
    have ht2 : |D ^ 2 * M ^ 2 / w| ≤ 4 * M ^ 2 * D ^ 2 / s ^ 2 := by
      have ht20 : |D ^ 2 * M ^ 2 / w| ≤ 2 * D ^ 2 * M ^ 2 / s ^ 2 := by
        rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hw_gt0 (by positivity)]
        have := mul_le_mul_of_nonneg_left hw_pos (show 0 ≤ 2 * D ^ 2 * M ^ 2 by positivity)
        have h0 : 0 ≤ D ^ 2 * M ^ 2 * s ^ 2 := by positivity
        linarith [show 2 * D ^ 2 * M ^ 2 * (3 / 4 * s ^ 2) = 3 / 2 * (D ^ 2 * M ^ 2 * s ^ 2) by
          ring]
      refine ht20.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg s))
      rw [show 4 * M ^ 2 * D ^ 2 = 2 * D ^ 2 * M ^ 2 + 2 * D ^ 2 * M ^ 2 by ring]
      exact le_add_of_nonneg_right (by positivity)
    have ht3 : |((M ^ 2 - D ^ 2) / (2 * s)) ^ 2| ≤ M ^ 4 / (4 * s ^ 2) := by
      rw [abs_of_nonneg (sq_nonneg _), div_pow, show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h3 : (M ^ 2 - D ^ 2) ^ 2 = M ^ 4 - D ^ 2 * (2 * M ^ 2 - D ^ 2) := by ring
      have hp : 0 ≤ D ^ 2 * (2 * M ^ 2 - D ^ 2) := mul_nonneg (sq_nonneg D) (by linarith)
      linarith
    have htr := abs_sub_le_add_abs
      ((w / 2) * (S_rad - (1 + δ / 2)) + D ^ 2 * M ^ 2 / w)
      (((M ^ 2 - D ^ 2) / (2 * s)) ^ 2)
    have htr2 := abs_add_le ((w / 2) * (S_rad - (1 + δ / 2))) (D ^ 2 * M ^ 2 / w)
    have hsum_le :
        |(w / 2) * (S_rad - (1 + δ / 2))| + |D ^ 2 * M ^ 2 / w| +
          |((M ^ 2 - D ^ 2) / (2 * s)) ^ 2| ≤
        32 * D ^ 4 / s ^ 2 + 4 * M ^ 2 * D ^ 2 / s ^ 2 + M ^ 4 / (4 * s ^ 2) :=
      add_le_add (add_le_add ht1 ht2) ht3
    have hrhs_eq : 32 * D ^ 4 / s ^ 2 + 4 * M ^ 2 * D ^ 2 / s ^ 2 + M ^ 4 / (4 * s ^ 2) =
        (M ^ 4 / 4 + 4 * M ^ 2 * D ^ 2 + 32 * D ^ 4) / s ^ 2 := by ring
    linarith
  have hrpw_nonneg : 0 ≤ (r + w) / 2 := by positivity
  have hs1 : |Real.sqrt ((r + w) / 2) - B| / 2 ≤ (|(r + w) / 2 - B ^ 2| / B) / 2 :=
    div_le_div_of_nonneg_right
      (abs_sqrt_sub_le hrpw_nonneg ((div_pos hs zero_lt_two).trans_le hB_ge))
      (by norm_num)
  have hs2 : (|(r + w) / 2 - B ^ 2| / B) / 2 ≤ (|(r + w) / 2 - B ^ 2| / (s / 2)) / 2 :=
    div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hB_ge) (by norm_num)
  have hs3 : (|(r + w) / 2 - B ^ 2| / (s / 2)) / 2 ≤
      (M ^ 4 / 4 + 4 * M ^ 2 * D ^ 2 + 32 * D ^ 4) / s ^ 3 := by
    rw [show (|(r + w) / 2 - B ^ 2| / (s / 2)) / 2 = |(r + w) / 2 - B ^ 2| / s by ring]
    refine (div_le_div_of_nonneg_right hrpw_sq hs.le).trans ?_
    rw [div_div, show s ^ 2 * s = s ^ 3 by ring]
  exact (hs1.trans hs2).trans hs3

private lemma disc_U_V_scalar_core {s M D r : ℝ}
    (hs : 0 < s) (hD : 0 < D) (hMD : D ≤ M) (h4M : 4 * M ≤ s)
    (hr : r = (s ^ 2 - M ^ 2) * Real.sqrt (1 + (2 * s * D / (s ^ 2 - M ^ 2)) ^ 2)) :
    |Real.sqrt ((r - (s ^ 2 - M ^ 2)) / 2) / 2 -
        (D + (M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) / 2| ≤
      (140 * M ^ 4 * D) / s ^ 4 ∧
    |Real.sqrt ((r + (s ^ 2 - M ^ 2)) / 2) / 2 -
        (s - (M ^ 2 - D ^ 2) / (2 * s)) / 2| ≤
      (M ^ 4 / 4 + 4 * M ^ 2 * D ^ 2 + 32 * D ^ 4) / s ^ 3 := by
  set w := s ^ 2 - M ^ 2
  have hw_pos : (3 / 4 : ℝ) * s ^ 2 ≤ w := by dsimp only [w]; nlinarith
  have hw_le : w ≤ s ^ 2 := by dsimp only [w]; nlinarith
  have hw_gt0 : 0 < w := by nlinarith
  have hw_ne : w ≠ 0 := hw_gt0.ne'
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = (2 * s * D / w) ^ 2 := ⟨_, rfl⟩
  obtain ⟨S_rad, hS_def⟩ : ∃ S_rad : ℝ, S_rad = Real.sqrt (1 + δ) := ⟨_, rfl⟩
  have hrS : r = w * S_rad := by rw [hr, ← hδ_def, ← hS_def]
  have hδ_nonneg : 0 ≤ δ := by rw [hδ_def]; exact sq_nonneg _
  have hδ_le : δ ≤ 1 / 2 := by
    have hfrac : 2 * s * D / w ≤ 2 / 3 := by rw [div_le_iff₀ hw_gt0]; nlinarith
    have hfrac0 : 0 ≤ 2 * s * D / w := by positivity
    rw [hδ_def]; nlinarith
  have hrt : |S_rad - (1 + δ / 2 - δ ^ 2 / 8)| ≤ |δ| ^ 3 := by
    rw [hS_def]; exact sqrt_one_add_taylor δ (by rw [abs_of_nonneg hδ_nonneg]; exact hδ_le)
  have hδ_bound : δ ≤ 8 * D ^ 2 / s ^ 2 := by
    rw [hδ_def, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hw2 : (9 / 16 : ℝ) * s ^ 4 ≤ w ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hw_pos 2
      linarith [show (3 / 4 * s ^ 2) ^ 2 = 9 / 16 * s ^ 4 by ring]
    have hDs4 : 0 ≤ D ^ 2 * s ^ 4 := by positivity
    have hDw2 : 9 / 16 * (D ^ 2 * s ^ 4) ≤ D ^ 2 * w ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hw2 (sq_nonneg D)
      linarith [show D ^ 2 * (9 / 16 * s ^ 4) = 9 / 16 * (D ^ 2 * s ^ 4) by ring]
    have hlhs : (2 * s * D) ^ 2 * s ^ 2 = 4 * (D ^ 2 * s ^ 4) := by ring
    have hrhs : 8 * D ^ 2 * w ^ 2 = 8 * (D ^ 2 * w ^ 2) := by ring
    rw [hlhs, hrhs]; linarith
  have hrmw_id : (r - w) / 2 - (s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3) =
      (w / 2) * (S_rad - (1 + δ / 2 - δ ^ 2 / 8)) := by
    rw [hrS]
    have h1 : (w / 2) * (S_rad - (1 + δ / 2 - δ ^ 2 / 8)) =
        (w * S_rad - w) / 2 - (w * δ / 4 - w * δ ^ 2 / 16) := by ring
    have h2 : w * δ / 4 = s ^ 2 * D ^ 2 / w := by
      rw [hδ_def, div_pow]; field_simp [hw_ne]; ring
    have h3 : w * δ ^ 2 / 16 = s ^ 4 * D ^ 4 / w ^ 3 := by
      rw [hδ_def, div_pow]; field_simp [hw_ne]; ring
    rw [h1, h2, h3]
  have hrmw_err : |(r - w) / 2 - (s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3)| ≤
      w * δ ^ 3 / 2 := by
    rw [hrmw_id, abs_mul, abs_of_pos (by positivity : 0 < w / 2)]
    calc (w / 2) * |S_rad - (1 + δ / 2 - δ ^ 2 / 8)|
        ≤ (w / 2) * |δ| ^ 3 := mul_le_mul_of_nonneg_left hrt (by positivity)
      _ = w * δ ^ 3 / 2 := by rw [abs_of_nonneg hδ_nonneg]; ring
  have halg_U : |(s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3) -
      (D ^ 2 + D ^ 2 * (M ^ 2 - D ^ 2) / s ^ 2)| ≤
      (4 * M ^ 4 * D ^ 2 + 12 * M ^ 2 * D ^ 4) / s ^ 4 := by
    have hident : (s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3) -
        (D ^ 2 + D ^ 2 * (M ^ 2 - D ^ 2) / s ^ 2) =
        D ^ 2 * (M ^ 4 * w ^ 2 - D ^ 2 * (s ^ 6 - w ^ 3)) / (w ^ 3 * s ^ 2) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero 3 hw_ne) (pow_ne_zero 2 hs.ne'))]
      have h1 : ((s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3) -
          (D ^ 2 + D ^ 2 * (M ^ 2 - D ^ 2) / s ^ 2)) * (w ^ 3 * s ^ 2) =
          s ^ 4 * D ^ 2 * w ^ 2 - s ^ 6 * D ^ 4 - D ^ 2 * w ^ 3 * s ^ 2 -
            D ^ 2 * (M ^ 2 - D ^ 2) * w ^ 3 := by
        field_simp [hw_ne, hs.ne']; ring
      rw [h1]; dsimp only [w]; ring
    rw [hident, abs_div, abs_of_pos (by positivity : 0 < w ^ 3 * s ^ 2)]
    have hnum_le : |D ^ 2 * (M ^ 4 * w ^ 2 - D ^ 2 * (s ^ 6 - w ^ 3))| ≤
        D ^ 2 * (M ^ 4 * s ^ 4 + 3 * M ^ 2 * D ^ 2 * s ^ 4) := by
      have hs6 : s ^ 6 - w ^ 3 = M ^ 2 * (s ^ 4 + s ^ 2 * w + w ^ 2) := by dsimp only [w]; ring
      rw [hs6, abs_mul, abs_of_pos (by positivity : 0 < D ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri := abs_sub_le_add_abs (M ^ 4 * w ^ 2)
        (D ^ 2 * (M ^ 2 * (s ^ 4 + s ^ 2 * w + w ^ 2)))
      have hp1 : 0 ≤ M ^ 4 * w ^ 2 := by positivity
      have hp2 : 0 ≤ D ^ 2 * (M ^ 2 * (s ^ 4 + s ^ 2 * w + w ^ 2)) := by positivity
      rw [abs_of_nonneg hp1, abs_of_nonneg hp2] at htri
      have hw_sq : w ^ 2 ≤ s ^ 4 := by
        have := pow_le_pow_left₀ hw_gt0.le hw_le 2; linarith [show (s ^ 2) ^ 2 = s ^ 4 by ring]
      have hsum_s4 : s ^ 4 + s ^ 2 * w + w ^ 2 ≤ 3 * s ^ 4 := by
        have hsw : s ^ 2 * w ≤ s ^ 4 := by
          have := mul_le_mul_of_nonneg_left hw_le (sq_nonneg s)
          linarith [show s ^ 2 * s ^ 2 = s ^ 4 by ring]
        linarith
      have h1 : M ^ 4 * w ^ 2 ≤ M ^ 4 * s ^ 4 := mul_le_mul_of_nonneg_left hw_sq (by positivity)
      have h2 : D ^ 2 * (M ^ 2 * (s ^ 4 + s ^ 2 * w + w ^ 2)) ≤ 3 * M ^ 2 * D ^ 2 * s ^ 4 := by
        have := mul_le_mul_of_nonneg_left hsum_s4 (show 0 ≤ D ^ 2 * M ^ 2 by positivity)
        linarith
      linarith
    have hden_ge : (1 / 4 : ℝ) * s ^ 8 ≤ w ^ 3 * s ^ 2 := by
      have hw3 := pow_le_pow_left₀ (by positivity) hw_pos 3
      have h27 : (1 / 4 : ℝ) * s ^ 6 ≤ (3 / 4 * s ^ 2) ^ 3 := by
        have : (3 / 4 * s ^ 2) ^ 3 - 1 / 4 * s ^ 6 = 11 / 64 * s ^ 6 := by ring
        linarith [show 0 ≤ 11 / 64 * s ^ 6 by positivity]
      have := mul_le_mul_of_nonneg_right (h27.trans hw3) (sq_nonneg s)
      linarith [show 1 / 4 * s ^ 6 * s ^ 2 = 1 / 4 * s ^ 8 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc |D ^ 2 * (M ^ 4 * w ^ 2 - D ^ 2 * (s ^ 6 - w ^ 3))| * s ^ 4
        ≤ D ^ 2 * (M ^ 4 * s ^ 4 + 3 * M ^ 2 * D ^ 2 * s ^ 4) * s ^ 4 :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = (4 * M ^ 4 * D ^ 2 + 12 * M ^ 2 * D ^ 4) * (1 / 4 * s ^ 8) := by ring
      _ ≤ (4 * M ^ 4 * D ^ 2 + 12 * M ^ 2 * D ^ 4) * (w ^ 3 * s ^ 2) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hU_sq_diff : |(r - w) / 2 - (D + (M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) ^ 2| ≤
      ((4 * M ^ 4 * D ^ 2 + 12 * M ^ 2 * D ^ 4) +
        (M ^ 2 - D ^ 2) ^ 2 * D ^ 2 / 4 + 256 * D ^ 6) / s ^ 4 := by
    have htri := abs_add_le
      ((r - w) / 2 - (s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3))
      ((s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3) -
        (D ^ 2 + D ^ 2 * (M ^ 2 - D ^ 2) / s ^ 2) - ((M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) ^ 2)
    have htri2 := abs_sub_le_add_abs
      ((s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3) - (D ^ 2 + D ^ 2 * (M ^ 2 - D ^ 2) / s ^ 2))
      (((M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) ^ 2)
    have hwδ3 : w * δ ^ 3 / 2 ≤ 256 * D ^ 6 / s ^ 4 := by
      have hδ3 := pow_le_pow_left₀ hδ_nonneg hδ_bound 3
      calc w * δ ^ 3 / 2 ≤ s ^ 2 * (8 * D ^ 2 / s ^ 2) ^ 3 / 2 := by
              have := mul_le_mul hw_le hδ3 (by positivity) (by positivity)
              linarith
        _ = 256 * D ^ 6 / s ^ 4 := by field_simp [hs.ne']; ring
    have hsq_term : |((M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) ^ 2| =
        ((M ^ 2 - D ^ 2) ^ 2 * D ^ 2 / 4) / s ^ 4 := by rw [abs_of_nonneg (sq_nonneg _)]; ring
    rw [show (r - w) / 2 - (D + (M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) ^ 2 =
        ((r - w) / 2 - (s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3)) +
        (((s ^ 2 * D ^ 2 / w - s ^ 4 * D ^ 4 / w ^ 3) -
          (D ^ 2 + D ^ 2 * (M ^ 2 - D ^ 2) / s ^ 2)) -
          ((M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) ^ 2) by ring, add_div, add_div]
    linarith [htri, htri2, hrmw_err, halg_U, hsq_term, hwδ3]
  have hM2_ge_D2 : D ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hD.le hMD 2
  refine ⟨?_, ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = D + (M ^ 2 - D ^ 2) * D / (2 * s ^ 2) := ⟨_, rfl⟩
    rw [← hB_def] at hU_sq_diff ⊢
    have hB_ge : D ≤ B := by
      rw [hB_def]
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hM2_ge_D2) hD.le) (by positivity))
    have hrmw_nonneg : 0 ≤ (r - w) / 2 := by
      have : w ≤ r := by
        rw [hr]
        exact le_mul_of_one_le_right hw_gt0.le
          (by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [sq_nonneg (2 * s * D / w)])
      linarith
    calc |Real.sqrt ((r - w) / 2) - B| / 2
        ≤ (|(r - w) / 2 - B ^ 2| / B) / 2 :=
          div_le_div_of_nonneg_right (abs_sqrt_sub_le hrmw_nonneg (hD.trans_le hB_ge)) (by norm_num)
      _ ≤ (|(r - w) / 2 - B ^ 2| / D) / 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (abs_nonneg _) hD hB_ge)
            (by norm_num)
      _ ≤ (((4 * M ^ 4 * D ^ 2 + 12 * M ^ 2 * D ^ 4) +
            (M ^ 2 - D ^ 2) ^ 2 * D ^ 2 / 4 + 256 * D ^ 6) / s ^ 4 / D) / 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hU_sq_diff hD.le) (by norm_num)
      _ ≤ (140 * M ^ 4 * D) / s ^ 4 := by
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnum : (4 * M ^ 4 * D ^ 2 + 12 * M ^ 2 * D ^ 4 +
              (M ^ 2 - D ^ 2) ^ 2 * D ^ 2 / 4 + 256 * D ^ 6) ≤ 280 * M ^ 4 * D ^ 2 := by
            have h0pos : 0 ≤ M ^ 4 * D ^ 2 := by positivity
            have h1 : D ^ 4 ≤ M ^ 2 * D ^ 2 := by
              have := mul_le_mul_of_nonneg_right hM2_ge_D2 (sq_nonneg D); linarith
            have h1' : M ^ 2 * D ^ 4 ≤ M ^ 4 * D ^ 2 := by
              have := mul_le_mul_of_nonneg_left h1 (sq_nonneg M); linarith
            have h2 : D ^ 6 ≤ M ^ 4 * D ^ 2 := by
              have hM4 : D ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ hD.le hMD 4
              have := mul_le_mul_of_nonneg_right hM4 (sq_nonneg D); linarith
            have h3 : (M ^ 2 - D ^ 2) ^ 2 ≤ M ^ 4 := by
              have : (M ^ 2 - D ^ 2) ^ 2 = M ^ 4 - D ^ 2 * (2 * M ^ 2 - D ^ 2) := by ring
              have hp : 0 ≤ D ^ 2 * (2 * M ^ 2 - D ^ 2) :=
                mul_nonneg (sq_nonneg D) (by linarith)
              linarith
            have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg D)
            linarith
          calc (4 * M ^ 4 * D ^ 2 + 12 * M ^ 2 * D ^ 4 +
                (M ^ 2 - D ^ 2) ^ 2 * D ^ 2 / 4 + 256 * D ^ 6) * s ^ 4
              ≤ (280 * M ^ 4 * D ^ 2) * s ^ 4 :=
                mul_le_mul_of_nonneg_right hnum (by positivity)
            _ = 140 * M ^ 4 * D * (s ^ 4 * (D * 2)) := by ring
  · exact disc_V_scalar_core hs rfl hw_pos hw_le hw_gt0 hM2_ge_D2 hδ_def hδ_nonneg hδ_le
      hδ_bound hrt hrS (by rw [hr]; positivity)

private lemma disc_U_V_asymp {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP : 0 < P)
    (hP1 : P ≠ 1) :
    let a := Real.pi * (v₀ + 1) / 2
    let cU := 4 * R ^ 3 * |P ^ 2 - 1| * P ^ 2 / (Real.pi ^ 2 * (v₀ + 1) ^ 2)
    let cV := 2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1))
    ∃ C : ℝ, ∀ k : ℤ,
      max (4 * R * (1 + P ^ 2) / a) (4 * R * |P ^ 2 - 1| / a) + 1 ≤ |(k : ℝ)| →
        |equalVelDiscU v₀ R P k / 2 - (R * |P ^ 2 - 1| / 2 + cU / (k : ℝ) ^ 2)| ≤
          C / |(k : ℝ)| ^ 3 ∧
        |Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) -
            equalVelDiscX v₀ R P k) / 2) / 2 - (a * |(k : ℝ)| / 2 - cV / |(k : ℝ)|)| ≤
          C / |(k : ℝ)| ^ 3 := by
  intro a cU cV
  have ha : 0 < a := by dsimp only [a]; positivity
  set M := R * (1 + P ^ 2); set D := R * |P ^ 2 - 1|
  have hD : 0 < D := mul_pos hR (abs_pos.mpr (sq_sub_one_ne_zero hP hP1))
  have hMD : D ≤ M := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hR.le
  have hM : 0 < M := hD.trans_le hMD
  have hM2D2 : M ^ 2 - D ^ 2 = 4 * R ^ 2 * P ^ 2 := by
    dsimp only [M, D]; rw [mul_pow, mul_pow, sq_abs]; ring
  let C_extra1 : ℝ := 140 * M ^ 4 * D / a ^ 4
  let C_extra2 : ℝ := (M ^ 4 / 4 + 4 * M ^ 2 * D ^ 2 + 32 * D ^ 4) / a ^ 3
  have hCe1 : 0 ≤ C_extra1 := by dsimp only [C_extra1]; positivity
  have hCe2 : 0 ≤ C_extra2 := by dsimp only [C_extra2]; positivity
  refine ⟨C_extra1 + C_extra2, fun k hk ↦ ?_⟩
  set t := |(k : ℝ)|
  have hk' : max (4 * M / a) (4 * D / a) + 1 ≤ t := by simpa only [M, D, mul_assoc] using hk
  have hmax_nn : 0 ≤ max (4 * M / a) (4 * D / a) :=
    le_trans (div_nonneg (by positivity) ha.le) (le_max_left _ _)
  have ht_ge1 : 1 ≤ t := (le_add_of_nonneg_left hmax_nn).trans hk'
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht_ge1
  have h4M : 4 * M ≤ a * t :=
    (div_le_iff₀' ha).mp (((le_max_left (4 * M / a) (4 * D / a)).trans
      (le_add_of_nonneg_right zero_le_one)).trans hk')
  set s := a * t; have hs_pos : 0 < s := mul_pos ha ht_pos
  have hXeq : equalVelDiscX v₀ R P k = -(s ^ 2 - M ^ 2) := by
    simp only [equalVelDiscX, s, a, t, M, mul_pow, div_pow, sq_abs]; ring
  have hYsq : equalVelDiscY v₀ R P k ^ 2 = (2 * s * D) ^ 2 := by
    simp only [equalVelDiscY, s, a, t, D, mul_pow, div_pow, sq_abs]; ring
  set w := s ^ 2 - M ^ 2
  have hw_gt0 : 0 < w := by dsimp only [w]; nlinarith
  set r := Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2)
  have hr_eq : r = w * Real.sqrt (1 + (2 * s * D / w) ^ 2) := by
    dsimp only [r]; rw [hXeq, neg_sq, hYsq]
    rw [show w ^ 2 + (2 * s * D) ^ 2 = w ^ 2 * (1 + (2 * s * D / w) ^ 2) by
      field_simp [hw_gt0.ne'], Real.sqrt_mul (by positivity), Real.sqrt_sq hw_gt0.le]
  obtain ⟨hcoreU, hcoreV⟩ := disc_U_V_scalar_core hs_pos hD hMD h4M hr_eq
  have hne_k : (k : ℝ) ≠ 0 := by intro h0; simp [t, h0] at ht_pos
  refine ⟨?_, ?_⟩
  · have hUeq : equalVelDiscU v₀ R P k = Real.sqrt ((r - w) / 2) := by
      dsimp only [equalVelDiscU, r]; rw [hXeq]; ring_nf
    have htarget : D / 2 + cU / (k : ℝ) ^ 2 = (D + (M ^ 2 - D ^ 2) * D / (2 * s ^ 2)) / 2 := by
      rw [hM2D2]; simp only [cU, s, a, t, D, mul_pow, div_pow, sq_abs]
      field_simp [Real.pi_ne_zero, hne_k, (by linarith : v₀ + 1 ≠ 0)]
    rw [hUeq, htarget]
    refine hcoreU.trans ?_
    have ht34 : t ^ 3 ≤ t ^ 4 := by
      calc t ^ 3 = t ^ 3 * 1 := (mul_one _).symm
        _ ≤ t ^ 3 * t := mul_le_mul_of_nonneg_left ht_ge1 (by positivity)
        _ = t ^ 4 := by ring
    calc (140 * M ^ 4 * D) / s ^ 4
        = C_extra1 / t ^ 4 := by simp only [s, C_extra1, mul_pow, div_div]
      _ ≤ C_extra1 / t ^ 3 :=
            div_le_div_of_nonneg_left hCe1 (by positivity) ht34
      _ ≤ (C_extra1 + C_extra2) / t ^ 3 :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_right hCe2) (by positivity)
  · rw [show Real.sqrt ((r - equalVelDiscX v₀ R P k) / 2) = Real.sqrt ((r + w) / 2) by
      rw [hXeq]; ring_nf]
    have htarget : a * t / 2 - cV / t = (s - (M ^ 2 - D ^ 2) / (2 * s)) / 2 := by
      rw [hM2D2]; dsimp only [cV, s, a]
      field_simp [Real.pi_ne_zero, ht_pos.ne', (by linarith : v₀ + 1 ≠ 0)]; ring
    rw [htarget]
    refine hcoreV.trans ?_
    calc (M ^ 4 / 4 + 4 * M ^ 2 * D ^ 2 + 32 * D ^ 4) / s ^ 3
        = C_extra2 / t ^ 3 := by simp only [s, C_extra2, mul_pow, div_div]
      _ ≤ (C_extra1 + C_extra2) / t ^ 3 :=
            div_le_div_of_nonneg_right (le_add_of_nonneg_left hCe1) (by positivity)

private lemma eventually_abs_ge_cocompact (K : ℝ) :
    ∀ᶠ k : ℤ in cocompact ℤ, K ≤ |(k : ℝ)| := by
  obtain ⟨N, hN⟩ := exists_nat_ge K
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  refine ⟨eventually_atBot.mpr ⟨-(N : ℤ), fun k hk ↦ ?_⟩,
    eventually_atTop.mpr ⟨(N : ℤ), fun k hk ↦ ?_⟩⟩
  · have hkr : (k : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hk
    exact le_trans hN (by linarith [neg_le_abs (k : ℝ)])
  · exact le_trans hN ((by exact_mod_cast hk : (N : ℝ) ≤ (k : ℝ)).trans (le_abs_self _))

private lemma isBigO_complex_of_re_im {f : ℤ → ℂ} {g : ℤ → ℝ}
    (h : ∃ C : ℝ, ∀ᶠ k : ℤ in cocompact ℤ, |(f k).re| ≤ C * |g k| ∧ |(f k).im| ≤ C * |g k|) :
    f =O[cocompact ℤ] g := by
  obtain ⟨C, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound (2 * max C 0) ?_
  filter_upwards [hC] with k ⟨hre, him⟩
  have hnorm := Complex.norm_le_abs_re_add_abs_im (f k)
  rw [Real.norm_eq_abs]; nlinarith [le_max_left C 0, abs_nonneg (g k)]

private lemma disc_V_signed_asymp {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP : 0 < P)
    (hP1 : P ≠ 1) (sgn : ℝ) (hsgn : sgn = if 1 < P then 1 else -1) :
    let a := Real.pi * (v₀ + 1) / 2
    let cV := 2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1))
    ∃ C : ℝ, ∀ᶠ k : ℤ in cocompact ℤ,
      |equalVelDiscU v₀ R P k / 2 -
          (R * |P ^ 2 - 1| / 2 +
            4 * R ^ 3 * |P ^ 2 - 1| * P ^ 2 / (Real.pi ^ 2 * (v₀ + 1) ^ 2 * (k : ℝ) ^ 2))| ≤
        C / |(k : ℝ)| ^ 3 ∧
      |equalVelDiscV v₀ R P k / 2 - (sgn * (a * (k : ℝ) / 2 - cV / (k : ℝ)))| ≤
        C / |(k : ℝ)| ^ 3 := by
  intro a cV
  obtain ⟨C, hC⟩ := disc_U_V_asymp hv₀ hR hP hP1
  refine ⟨C, ?_⟩
  filter_upwards [eventually_abs_ge_cocompact
      (max (4 * R * (1 + P ^ 2) / a) (4 * R * |P ^ 2 - 1| / a) + 1)] with k hk
  have hkt_pos : 0 < |(k : ℝ)| := lt_of_lt_of_le (by positivity) hk
  have hk_ne : (k : ℝ) ≠ 0 := by intro h0; simp [h0] at hkt_pos
  obtain ⟨hU, hV⟩ := hC k hk
  refine ⟨by rw [div_div] at hU; exact hU, ?_⟩
  have hY_sign : (if 0 ≤ equalVelDiscY v₀ R P k then (1 : ℝ) else -1) =
      sgn * (if 0 < (k : ℝ) then 1 else -1) := by
    have hfac : 0 < Real.pi * R * (v₀ + 1) := by positivity
    have hYfac : equalVelDiscY v₀ R P k =
        (Real.pi * R * (v₀ + 1)) * ((P ^ 2 - 1) * (k : ℝ)) := by
      dsimp only [equalVelDiscY]; ring
    rw [hYfac, hsgn]
    rcases lt_or_gt_of_ne hk_ne with hkn | hkp <;> rcases lt_or_gt_of_ne hP1 with hPlt | hPgt
    · have h1 : 0 ≤ (Real.pi * R * (v₀ + 1)) * ((P ^ 2 - 1) * (k : ℝ)) :=
        mul_nonneg hfac.le (mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hkn.le)
      simp only [h1, not_lt.mpr hkn.le, not_lt.mpr hPlt.le, ↓reduceIte]; ring
    · have h1 : (Real.pi * R * (v₀ + 1)) * ((P ^ 2 - 1) * (k : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg hfac (mul_neg_of_pos_of_neg (by nlinarith) hkn)
      simp only [not_le.mpr h1, not_lt.mpr hkn.le, hPgt, ↓reduceIte]; ring
    · have h1 : (Real.pi * R * (v₀ + 1)) * ((P ^ 2 - 1) * (k : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg hfac (mul_neg_of_neg_of_pos (by nlinarith) hkp)
      simp only [not_le.mpr h1, hkp, not_lt.mpr hPlt.le, ↓reduceIte]; ring
    · have h1 : 0 ≤ (Real.pi * R * (v₀ + 1)) * ((P ^ 2 - 1) * (k : ℝ)) :=
        mul_nonneg hfac.le (mul_nonneg (by nlinarith) hkp.le)
      simp only [h1, hkp, hPgt, ↓reduceIte]; ring
  have hV_eq : equalVelDiscV v₀ R P k / 2 - sgn * (a * (k : ℝ) / 2 - cV / (k : ℝ)) =
      (sgn * (if 0 < (k : ℝ) then (1 : ℝ) else -1)) *
        (Real.sqrt ((Real.sqrt (equalVelDiscX v₀ R P k ^ 2 + equalVelDiscY v₀ R P k ^ 2) -
          equalVelDiscX v₀ R P k) / 2) / 2 - (a * |(k : ℝ)| / 2 - cV / |(k : ℝ)|)) := by
    rw [equalVelDiscV, hY_sign]
    rcases lt_or_gt_of_ne hk_ne with hkn | hkp
    · simp only [not_lt.mpr hkn.le, ↓reduceIte, abs_of_neg hkn]; field_simp [hk_ne]; ring
    · simp only [hkp, ↓reduceIte, abs_of_pos hkp]; field_simp [hk_ne]
  rw [hV_eq, abs_mul, abs_mul, show |sgn| = 1 by rw [hsgn]; split_ifs <;> norm_num,
    show |if 0 < (k : ℝ) then (1 : ℝ) else -1| = 1 by split_ifs <;> norm_num, one_mul, one_mul]
  exact hV

private lemma lambda_asymp_of_disc {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP : 0 < P)
    (hP1 : P ≠ 1) (branchSgn : ℝ) (hbs : branchSgn = 1 ∨ branchSgn = -1) :
    let ps : ℝ := if 1 < P then 1 else -1
    let re0 : ℝ := -(R * (1 + P ^ 2)) / 2 + branchSgn * (R * |P ^ 2 - 1| / 2)
    let re2 : ℝ := branchSgn * (4 * R ^ 3 * |P ^ 2 - 1| * P ^ 2 / (Real.pi ^ 2 * (v₀ + 1) ^ 2))
    let im1 : ℝ := -(Real.pi * (v₀ - 1)) / 4 + branchSgn * ps * (Real.pi * (v₀ + 1) / 4)
    let im_m1 : ℝ := -(branchSgn * ps * (2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1))))
    (fun k : ℤ ↦
      (if branchSgn = 1 then lambdaPlus v₀ R P k else lambdaMinus v₀ R P k) -
      (((re0 + re2 / (k : ℝ) ^ 2 : ℝ) : ℂ) +
        ((im1 * (k : ℝ) + im_m1 / (k : ℝ) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
  intro ps re0 re2 im1 im_m1
  obtain ⟨C, hC⟩ := disc_V_signed_asymp hv₀ hR hP hP1 ps rfl
  refine isBigO_complex_of_re_im ⟨C, ?_⟩
  filter_upwards [hC] with k ⟨hU, hV⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / |(k : ℝ)| ^ 3), mul_one_div]
  rcases hbs with rfl | rfl
  · simp only [↓reduceIte, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add, lambdaPlus_re, lambdaPlus_im]
    refine ⟨?_, ?_⟩
    · convert hU using 2; dsimp only [re0, re2]; simp only [div_eq_mul_inv, mul_inv]; ring
    · convert hV using 2; dsimp only [im1, im_m1]; simp only [div_eq_mul_inv, mul_inv]; ring
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add,
      lambdaMinus_re, lambdaMinus_im]
    refine ⟨?_, ?_⟩
    · rw [← abs_neg]; convert hU using 2
      dsimp only [re0, re2]; simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [← abs_neg]; convert hV using 2
      dsimp only [im1, im_m1]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Sharp `|k| → ∞` asymptotic expansion of `λ_k^+` when `P > 1`:
`λ_k^+ = -R + 4R³(P²-1)P²/(π²(v₀+1)²k²) + i(πk/2 - 2R²P²/(π(v₀+1)k)) + O(|k|⁻³)`. -/
theorem lambdaPlus_asymp_of_gt_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP : 1 < P) :
    (fun k : ℤ ↦ lambdaPlus v₀ R P k -
      (((-R + 4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 /
          (Real.pi ^ 2 * (v₀ + 1) ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((Real.pi * (k : ℝ) / 2 -
          2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1) * (k : ℝ)) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
  have h := lambda_asymp_of_disc hv₀ hR (by linarith) hP.ne' 1 (Or.inl rfl)
  refine h.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [↓reduceIte, hP, abs_of_pos (by nlinarith : 0 < P ^ 2 - 1)]
  congr 1; congr 1
  · congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
  · congr 2; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Sharp `|k| → ∞` asymptotic expansion of `λ_k^-` when `P > 1`:
`λ_k^- = -RP² - 4R³(P²-1)P²/(π²(v₀+1)²k²) + i(-π v₀ k/2 + 2R²P²/(π(v₀+1)k)) + O(|k|⁻³)`. -/
theorem lambdaMinus_asymp_of_gt_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP : 1 < P) :
    (fun k : ℤ ↦ lambdaMinus v₀ R P k -
      (((-R * P ^ 2 - 4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 /
          (Real.pi ^ 2 * (v₀ + 1) ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((-(Real.pi * v₀ * (k : ℝ) / 2) +
          2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1) * (k : ℝ)) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
  have h := lambda_asymp_of_disc hv₀ hR (by linarith) hP.ne' (-1) (Or.inr rfl)
  refine h.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hP,
    abs_of_pos (by nlinarith : 0 < P ^ 2 - 1)]
  congr 1; congr 1
  · congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
  · congr 2; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Sharp `|k| → ∞` asymptotic expansion of `λ_k^+` when `0 < P < 1`:
`λ_k^+ = -RP² - 4R³(P²-1)P²/(π²(v₀+1)²k²) + i(-π v₀ k/2 + 2R²P²/(π(v₀+1)k)) + O(|k|⁻³)`. -/
theorem lambdaPlus_asymp_of_lt_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP0 : 0 < P)
    (hP1 : P < 1) :
    (fun k : ℤ ↦ lambdaPlus v₀ R P k -
      (((-R * P ^ 2 - 4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 /
          (Real.pi ^ 2 * (v₀ + 1) ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((-(Real.pi * v₀ * (k : ℝ) / 2) +
          2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1) * (k : ℝ)) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
  have h := lambda_asymp_of_disc hv₀ hR hP0 hP1.ne 1 (Or.inl rfl)
  refine h.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [↓reduceIte, not_lt.mpr hP1.le, abs_of_neg (by nlinarith : P ^ 2 - 1 < 0)]
  congr 1; congr 1
  · congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
  · congr 2; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Sharp `|k| → ∞` asymptotic expansion of `λ_k^-` when `0 < P < 1`:
`λ_k^- = -R + 4R³(P²-1)P²/(π²(v₀+1)²k²) + i(πk/2 - 2R²P²/(π(v₀+1)k)) + O(|k|⁻³)`. -/
theorem lambdaMinus_asymp_of_lt_one {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R) (hP0 : 0 < P)
    (hP1 : P < 1) :
    (fun k : ℤ ↦ lambdaMinus v₀ R P k -
      (((-R + 4 * R ^ 3 * (P ^ 2 - 1) * P ^ 2 /
          (Real.pi ^ 2 * (v₀ + 1) ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) +
        ((Real.pi * (k : ℝ) / 2 -
          2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1) * (k : ℝ)) : ℝ) : ℂ) * I))
      =O[cocompact ℤ] (fun k : ℤ ↦ (1 : ℝ) / |(k : ℝ)| ^ 3) := by
  have h := lambda_asymp_of_disc hv₀ hR hP0 hP1.ne (-1) (Or.inr rfl)
  refine h.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, not_lt.mpr hP1.le,
    abs_of_neg (by nlinarith : P ^ 2 - 1 < 0)]
  congr 1; congr 1
  · congr 1; simp only [div_eq_mul_inv, mul_inv]; ring
  · congr 2; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Refutation of the `P ≥ 1` vs `P ≤ 1` overlap at `P = 1`: at `(v₀, R, P) = (2, 1, 1)`, the two
printed branches differ in imaginary part by `(3π/2) k → ∞`, so they cannot both match `λ_k^+` as
`k → +∞`. -/
theorem exists_printed_lemma63_P_eq_one_conflict :
    ∃ (v₀ R : ℝ), 0 < v₀ ∧ 0 < R ∧
      ¬ (∀ k : ℤ, 1 ≤ k →
        |Real.pi * (k : ℝ) / 2 - (-(Real.pi * v₀ * (k : ℝ) / 2))| ≤ 1) := by
  refine ⟨2, 1, by norm_num, by norm_num, fun h ↦ ?_⟩
  have h1 := h 1 le_rfl
  simp only [Int.cast_one, mul_one, sub_neg_eq_add] at h1
  have hpi := Real.pi_gt_three; rw [abs_of_pos (by linarith)] at h1; linarith

/-- Refutation of the printed imaginary part of `λ_k^-` in the asymptotic expansion: because
`Im(λ_k^+) + Im(λ_k^-) = -π k (v₀ - 1)/2`, the printed leading term `-π k / 2` for `P > 1`
disagrees with the true value `-π v₀ k / 2` whenever `v₀ ≠ 1`, diverging linearly in `k`. -/
theorem exists_printed_lemma63_lambdaMinus_im_conflict :
    ∃ (v₀ R P : ℝ), 0 < v₀ ∧ 0 < R ∧ 1 < P ∧
      ∀ C : ℝ, ∃ k : ℤ, 1 ≤ k ∧
        C < |(lambdaMinus v₀ R P k).im -
          (-(Real.pi * (k : ℝ) / 2) + 2 * R ^ 2 * P ^ 2 / (Real.pi * (v₀ + 1) * (k : ℝ)))| := by
  refine ⟨2, 1, 2, by norm_num, by norm_num, by norm_num, fun C ↦ ?_⟩
  obtain ⟨B, hB⟩ := disc_V_signed_asymp (v₀ := 2) (R := 1) (P := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at hB
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hB.2
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max (K0 : ℝ) 1) (C + |B| + 2))
  have hK0N : K0 ≤ (N : ℤ) := by
    exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN : (K0 : ℝ) ≤ N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNC : C + |B| + 2 ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  refine ⟨(N : ℤ), by exact_mod_cast hN1, ?_⟩
  have hV := (hK0 (N : ℤ) hK0N).2
  rw [show |((N : ℤ) : ℝ)| = (N : ℝ) by simp [abs_of_pos (by linarith : (0 : ℝ) < N)]] at hV
  have hB_le : B / (N : ℝ) ^ 3 ≤ |B| :=
    (div_le_div_of_nonneg_right (le_abs_self B) (by positivity)).trans
      (div_le_self (abs_nonneg B) (one_le_pow₀ hN1))
  set e := equalVelDiscV 2 1 2 (N : ℤ) / 2 -
    (1 * (Real.pi * (2 + 1) / 2 * ((N : ℤ) : ℝ) / 2 -
      2 * 1 ^ 2 * 2 ^ 2 / (Real.pi * (2 + 1)) / ((N : ℤ) : ℝ)))
  have him_eq : (lambdaMinus 2 1 2 (N : ℤ)).im -
      (-(Real.pi * ((N : ℤ) : ℝ) / 2) +
        2 * 1 ^ 2 * 2 ^ 2 / (Real.pi * (2 + 1) * ((N : ℤ) : ℝ))) =
      -(Real.pi * (N : ℝ) / 2) - e := by
    rw [lambdaMinus_im]; dsimp only [e]; push_cast; ring
  rw [him_eq]
  have htri := abs_sub_abs_le_abs_sub (-(Real.pi * (N : ℝ) / 2)) e
  have hlead : |-(Real.pi * (N : ℝ) / 2)| = Real.pi * (N : ℝ) / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith


end Papers.arxiv_2605_15973
