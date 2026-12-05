module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Yukhimchuk, Mladen Kolar, Martin
   Takáč, Sayantan Choudhury, "Gradient Clipping Beyond Vector Norms: A Spectral Approach for
   Matrix-Valued Parameters", arXiv:2605.11838 (v1), https://arxiv.org/abs/2605.11838v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_11838.SpectralClipping
public import Papers.arxiv_2605_11838.TechnicalLemmas
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Papers.arxiv_2605_11838.AppendixInequalities

/-!
# Conditional Second-Moment Bound and Telescoping Descent Infrastructure

This module formalizes Lemma 7 (`lemma:bound_2_moment`) of Appendix C — the conditional
second-moment bound for spectrally clipped stochastic gradients under `AssumptionBV` — together
with the conditional smoothness descent lemma (`condExp_f_succ_le_inner`), parameterized Young
second-moment bound (`condExp_norm_sq_spectralClip_young_le`), and telescoping infimum lemma
(`telescoping_inf_bound_condExp`) shared across Theorems 1 and 2.

## Main declarations

* `Papers.arxiv_2605_11838.CAlphaD`, `Papers.arxiv_2605_11838.CAlphaD_def`,
  `Papers.arxiv_2605_11838.CAlphaD_apply`, `Papers.arxiv_2605_11838.CAlphaD_nonneg`:
  dimension- and exponent-dependent constant `C_{α, d} = 2^(4 - α) * d^(1 - α / 2)`.
* `Papers.arxiv_2605_11838.condExp_norm_sq_spectralClip_le`: **Lemma 7** (`lemma:bound_2_moment`)
  conditional second-moment bound `𝔼[‖C_τ(G_k)‖_F^2 | X_k] ≤ 2‖∇f(X_k)‖_F^2 + C_{α,d} τ^{2-α} σ^α`.
* `Papers.arxiv_2605_11838.condExp_norm_sq_spectralClip_young_le`: Young-parameterized
  second-moment bound used in the proofs of Theorem 1 and Theorem 2 Part 1.
* `Papers.arxiv_2605_11838.condExp_f_succ_le_inner`,
  `Papers.arxiv_2605_11838.telescoping_inf_bound_condExp`: conditional `L`-smooth descent and
  telescoping expected-minimum inequality.

## Source correspondence

Read against `neurips26_submission.tex` (`arXiv:2605.11838v1`):

* `\label{lemma:bound_2_moment}` (lines 833--880): `CAlphaD`, `condExp_norm_sq_spectralClip_le`.
* `\label{sec:proof_theorem:SGD_clipping}` & `\label{sec:proof_theorem:main_theorem}` shared descent
  and telescoping steps (lines 895--955, 985--1025): `condExp_f_succ_le_inner`,
  `condExp_norm_sq_spectralClip_young_le`, `telescoping_inf_bound_condExp`.

## Formalization Notes

None in this module; Lemma 7 holds verbatim as stated.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11838

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ENNReal Gradient Topology

/-! ### 1. Matrix Measurability and `CAlphaD` -/

section SecondMomentSetup

/-- Dimension- and tail-exponent-dependent constant `C_{α, d} = 2^(4 - α) * d^(1 - α / 2)`
where `d = min m n` (Theorem 1 / Lemma 7). -/
def CAlphaD (α : ℝ) (m n : ℕ) : ℝ :=
  2 ^ (4 - α) * ((min m n : ℝ)) ^ (1 - α / 2)

/-- Definitional formula for `CAlphaD`. -/
theorem CAlphaD_def (α : ℝ) (m n : ℕ) :
    CAlphaD α m n = 2 ^ (4 - α) * ((min m n : ℝ)) ^ (1 - α / 2) := by rfl

/-- Evaluation lemma for `CAlphaD` in `simp` normal form. -/
@[simp, grind =]
theorem CAlphaD_apply (α : ℝ) (m n : ℕ) :
    CAlphaD α m n = 2 ^ (4 - α) * (min (m : ℝ) (n : ℝ)) ^ (1 - α / 2) := by rfl

/-- Nonnegativity of `CAlphaD`. -/
theorem CAlphaD_nonneg (α : ℝ) (m n : ℕ) : 0 ≤ CAlphaD α m n :=
  mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_nonneg (le_min (Nat.cast_nonneg m) (Nat.cast_nonneg n)) _)

private lemma measurable_sub_matrix {Ω : Type*} {m₀ : MeasurableSpace Ω} {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : @Measurable Ω _ m₀ _ A)
    (hB : @Measurable Ω _ m₀ _ B) : @Measurable Ω _ m₀ _ (fun ω ↦ A ω - B ω) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hA.eval_matrix.sub hB.eval_matrix

/-- Frobenius norm of a measurable matrix-valued map is measurable (with respect to any `m₀`). -/
theorem measurable_norm_matrix {Ω : Type*} {m₀ : MeasurableSpace Ω} {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : @Measurable Ω _ m₀ _ M) :
    @Measurable Ω _ m₀ _ (fun ω ↦ ‖M ω‖) := by
  rw [show (fun ω ↦ ‖M ω‖) = fun ω ↦ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, M ω i j ^ 2) from
    funext fun ω ↦ frobenius_norm_eq_sqrt_sum_sq_entries (M ω)]
  exact (Finset.measurable_sum Finset.univ fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ hM.eval_matrix.pow_const 2).sqrt

private lemma frobenius_inner_smul_right {m n : ℕ} (r : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private lemma measurable_inner_matrix {Ω : Type*} {m₀ : MeasurableSpace Ω} {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : @Measurable Ω _ m₀ _ A)
    (hB : @Measurable Ω _ m₀ _ B) : @Measurable Ω _ m₀ _ (fun ω ↦ ⟪A ω, B ω⟫_ℝ) := by
  rw [show (fun ω ↦ ⟪A ω, B ω⟫_ℝ) = fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, A ω i j * B ω i j from
    funext fun ω ↦ Matrix.frobenius_real_inner_eq_sum_mul _ _]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma integrable_norm_sq_of_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hMm : Measurable M)
    {B : ℝ} (hB : ∀ ω, ‖M ω‖ ≤ B) : Integrable (fun ω ↦ ‖M ω‖ ^ 2) μ :=
  (integrable_const (B ^ 2)).mono' ((measurable_norm_matrix hMm).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2))

private lemma condExp_le_add_const_mul {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    {F A B : Ω → ℝ} {a b : ℝ} (hF : Integrable F μ) (hA : Integrable A μ)
    (hB : Integrable B μ) (hpt : F ≤ᵐ[μ] fun ω ↦ a * A ω + b * B ω) :
    μ[F | m] ≤ᵐ[μ] fun ω ↦ a * μ[A | m] ω + b * μ[B | m] ω := by
  have hsmA : μ[fun ω ↦ a * A ω | m] =ᵐ[μ] fun ω ↦ a * μ[A | m] ω := condExp_smul a A m
  have hsmB : μ[fun ω ↦ b * B ω | m] =ᵐ[μ] fun ω ↦ b * μ[B | m] ω := condExp_smul b B m
  filter_upwards [condExp_mono hF ((hA.const_mul a).add (hB.const_mul b)) hpt (m := m),
    condExp_add (hA.const_mul a) (hB.const_mul b) m, hsmA, hsmB] with ω hm ha hsa hsb
  simp only [Pi.add_apply] at ha; rw [ha, hsa, hsb] at hm; exact hm

private lemma condExp_le_add3 {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    {F A B C : Ω → ℝ} (hF : Integrable F μ) (hA : Integrable A μ) (hB : Integrable B μ)
    (hC : Integrable C μ) (hpt : F ≤ᵐ[μ] fun ω ↦ A ω + B ω + C ω) :
    μ[F | m] ≤ᵐ[μ] fun ω ↦ μ[A | m] ω + μ[B | m] ω + μ[C | m] ω := by
  filter_upwards [condExp_mono hF ((hA.add hB).add hC) hpt (m := m),
    condExp_add (hA.add hB) hC m, condExp_add hA hB m] with ω hm h1ω h2ω
  simp only [Pi.add_apply] at h1ω h2ω; rw [h1ω, h2ω] at hm; exact hm

private abbrev comapX {Ω : Type*} {m n : ℕ}
    (X : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (X k) inferInstance

private lemma norm_sq_le_rpow_of_le {E : Type*} [NormedAddCommGroup E] {x : E} {C α : ℝ}
    (hα2 : α ≤ 2) (hx : ‖x‖ ≤ C) : ‖x‖ ^ 2 ≤ C ^ (2 - α) * ‖x‖ ^ α := by
  have hC0 : 0 ≤ C := (norm_nonneg x).trans hx
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [← h0, zero_pow two_ne_zero]; positivity
  · exact (by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_two] :
        ‖x‖ ^ 2 = ‖x‖ ^ (2 - α) * ‖x‖ ^ α).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hx (sub_nonneg.mpr hα2))
        (Real.rpow_nonneg hpos.le α))

private lemma two_sqrt_min_mul_rpow {m n : ℕ} (hmn : min m n ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (α : ℝ) :
    (2 * Real.sqrt (min m n : ℝ) * τ) ^ (2 - α) = (1 / 4 : ℝ) * CAlphaD α m n * τ ^ (2 - α) := by
  have hd_pos : (0 : ℝ) < (min m n : ℝ) := by
    simpa only [← Nat.cast_min] using Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn)
  rw [Real.sqrt_eq_rpow,
    Real.mul_rpow (mul_nonneg zero_le_two (Real.rpow_nonneg hd_pos.le _)) hτ.le,
    Real.mul_rpow zero_le_two (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le,
    show (1 / 2 : ℝ) * (2 - α) = 1 - α / 2 by ring,
    show (2 : ℝ) ^ (2 - α) = (1 / 4 : ℝ) * 2 ^ (4 - α) from by
      calc (2 : ℝ) ^ (2 - α) = (1 / 4 : ℝ) * ((2 : ℝ) ^ (2 : ℝ) * 2 ^ (2 - α)) := by
            rw [Real.rpow_two]; ring
        _ = (1 / 4 : ℝ) * 2 ^ (4 - α) := by rw [← Real.rpow_add zero_lt_two]; congr 2; ring,
    CAlphaD_def]
  ring

private lemma condExp_norm_sq_spectralClip_degen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {τ : ℝ}
    (hdeg : τ = 0 ∨ min m n = 0) (k : ℕ) (m₀ : MeasurableSpace Ω) {R : Ω → ℝ}
    (hR : ∀ ω, 0 ≤ R ω) : μ[fun ω ↦ ‖spectralClip τ (G k ω)‖ ^ 2 | m₀] ≤ᵐ[μ] R := by
  have hzero : (fun ω ↦ ‖spectralClip τ (G k ω)‖ ^ 2) = 0 := by
    ext ω; rcases hdeg with rfl | hmn0
    · simp [spectralClip_zero_threshold]
    · have hm0 : spectralClip τ (G k ω) = 0 := by
        rcases Nat.min_eq_zero_iff.mp hmn0 with rfl | rfl
        · ext i; exact Fin.elim0 i
        · ext i j; exact Fin.elim0 j
      simp [hm0]
  rw [hzero, condExp_zero]; exact Eventually.of_forall hR

private lemma integrable_spectralClip_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (hτ : 0 ≤ τ) (k : ℕ) :
    Integrable (fun ω ↦ ‖spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))‖ ^ 2) μ :=
  integrable_norm_sq_of_bound μ (measurable_sub_matrix
    ((measurable_spectralClip hτ).comp (hbv.G_measurable k))
    ((measurable_spectralClip hτ).comp ((measurable_grad_matrix f).comp (hbv.X_measurable k))))
    fun _ ↦ (frobenius_norm_spectralClip_sub_le_min hτ _ _).trans (min_le_right _ _)

private lemma condExp_norm_sq_spectralClip_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ τ ω_y B_diff : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (hτ : 0 ≤ τ) (hω_y : 0 < ω_y) (k : ℕ)
    (hdiff : μ[fun ω ↦ ‖spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))‖ ^ 2 |
      MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ] fun _ ↦ B_diff) :
    μ[fun ω ↦ ‖spectralClip τ (G k ω)‖ ^ 2 |
        MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ]
      fun ω ↦ (1 + 1 / ω_y) * ‖∇ f (X k ω)‖ ^ 2 + (1 + ω_y) * B_diff := by
  have hm := (hbv.X_measurable k).comap_le
  have hm_clipGrad : @Measurable Ω _ (comapX X k) _ (fun ω ↦ spectralClip τ (∇ f (X k ω))) :=
    ((measurable_spectralClip hτ).comp (measurable_grad_matrix f)).comp
      (measurable_iff_comap_le.mpr le_rfl)
  have hint_cGrad := integrable_norm_sq_of_bound μ (hm_clipGrad.mono hm le_rfl) fun ω ↦
    frobenius_norm_spectralClip_le_sqrt_min_mul hτ (∇ f (X k ω))
  have hce_cGrad : μ[fun ω ↦ ‖spectralClip τ (∇ f (X k ω))‖ ^ 2 | comapX X k] =
      fun ω ↦ ‖spectralClip τ (∇ f (X k ω))‖ ^ 2 := condExp_of_stronglyMeasurable hm
    ((measurable_norm_matrix hm_clipGrad).pow_const 2).stronglyMeasurable hint_cGrad
  have hy_pt : (fun ω ↦ ‖spectralClip τ (G k ω)‖ ^ 2) ≤ᵐ[μ] fun ω ↦
      (1 + ω_y) * ‖spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))‖ ^ 2 +
        (1 + 1 / ω_y) * ‖spectralClip τ (∇ f (X k ω))‖ ^ 2 :=
    Eventually.of_forall fun ω ↦ by
      simpa only [sub_add_cancel] using norm_add_sq_le_young hω_y
        (spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))) (spectralClip τ (∇ f (X k ω)))
  filter_upwards [condExp_le_add_const_mul (m := comapX X k)
      (integrable_norm_sq_of_bound μ ((measurable_spectralClip hτ).comp (hbv.G_measurable k))
        fun ω ↦ frobenius_norm_spectralClip_le_sqrt_min_mul hτ (G k ω))
      (integrable_spectralClip_sub_sq hbv hτ k) hint_cGrad hy_pt, hdiff] with ω hω hdω
  rw [hce_cGrad] at hω
  dsimp only [Function.comp_def, comapX] at hω
  have hcGrad :=
    pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_spectralClip_le hτ (∇ f (X k ω))) 2
  nlinarith [mul_le_mul_of_nonneg_left hdω (by positivity : 0 ≤ 1 + ω_y),
    mul_le_mul_of_nonneg_left hcGrad (by positivity : 0 ≤ 1 + 1 / ω_y)]

end SecondMomentSetup

/-! ### 2. Lemma 7 (`lemma:bound_2_moment`) and Shared Descent Helpers -/

section Lemma7AndDescent

/-- **Lemma 7 (`lemma:bound_2_moment`)**: conditional second-moment bound for spectrally clipped
stochastic gradients under `AssumptionBV`. -/
theorem condExp_norm_sq_spectralClip_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (hτ : 0 ≤ τ) (k : ℕ) :
    μ[fun ω ↦ ‖spectralClip τ (G k ω)‖ ^ 2 |
        MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ]
      fun ω ↦ 2 * ‖∇ f (X k ω)‖ ^ 2 + CAlphaD α m n * τ ^ (2 - α) * σ ^ α := by
  have hrhs_nn : ∀ ω, 0 ≤ 2 * ‖∇ f (X k ω)‖ ^ 2 + CAlphaD α m n * τ ^ (2 - α) * σ ^ α :=
    fun _ ↦ add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg
      (mul_nonneg (CAlphaD_nonneg α m n) (Real.rpow_nonneg hτ _))
      (Real.rpow_nonneg hbv.sigma_pos.le _))
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact condExp_norm_sq_spectralClip_degen (Or.inl rfl) k _ hrhs_nn
  by_cases hmn0 : min m n = 0
  · exact condExp_norm_sq_spectralClip_degen (Or.inr hmn0) k _ hrhs_nn
  let C : ℝ := 2 * Real.sqrt (min m n : ℝ) * τ
  have hd_pos : (0 : ℝ) < (min m n : ℝ) := by
    simpa only [← Nat.cast_min] using Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn0)
  have hC_pos : 0 < C := by positivity
  let s : Set Ω := {ω | C ≤ ‖G k ω - ∇ f (X k ω)‖}
  have hs_meas : MeasurableSet s := measurableSet_le measurable_const (measurable_norm_matrix
    (measurable_sub_matrix (hbv.G_measurable k)
      ((measurable_grad_matrix f).comp (hbv.X_measurable k))))
  have hs_eq : s = {ω | C ^ α ≤ ‖G k ω - ∇ f (X k ω)‖ ^ α} := by
    ext ω; exact (Real.rpow_le_rpow_iff hC_pos.le (norm_nonneg _)
      (lt_trans zero_lt_one hbv.alpha_gt_one)).symm
  have hs_ind :
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | comapX X k] ≤ᵐ[μ] fun _ ↦ (1 / C ^ α) * σ ^ α := by
    have hmk := condExp_indicator_ge_le_div (m := comapX X k)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) α) (hbv.noise_integrable k)
      (Real.rpow_pos_of_pos hC_pos α)
      (show MeasurableSet {ω | C ^ α ≤ ‖G k ω - ∇ f (X k ω)‖ ^ α} from hs_eq ▸ hs_meas)
    rw [← hs_eq] at hmk
    filter_upwards [hmk, hbv.alpha_moment_le k] with ω hω hmom
    exact hω.trans (mul_le_mul_of_nonneg_left hmom
      (div_nonneg zero_le_one (Real.rpow_nonneg hC_pos.le α)))
  have hdiff_pt : (fun ω ↦ ‖spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ C ^ 2 * s.indicator (fun _ ↦ (1 : ℝ)) ω +
        C ^ (2 - α) * ‖G k ω - ∇ f (X k ω)‖ ^ α := by
    refine Eventually.of_forall fun ω ↦ ?_; dsimp only
    have hmin := frobenius_norm_spectralClip_sub_le_min hτ (G k ω) (∇ f (X k ω))
    by_cases hω : ω ∈ s
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hmin.trans (min_le_right _ _)) 2
      have h2 : 0 ≤ C ^ (2 - α) * ‖G k ω - ∇ f (X k ω)‖ ^ α := by positivity
      simp only [Set.indicator_of_mem hω, mul_one]; linarith
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hmin.trans (min_le_left _ _)) 2
      have h2 := norm_sq_le_rpow_of_le hbv.alpha_le_two (not_le.mp hω).le
      simp only [Set.indicator_of_notMem hω, mul_zero, zero_add]; exact h1.trans h2
  have hce_diff :
      μ[fun ω ↦ ‖spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))‖ ^ 2 | comapX X k] ≤ᵐ[μ]
        fun _ ↦ 2 * C ^ (2 - α) * σ ^ α := by
    filter_upwards [condExp_le_add_const_mul (m := comapX X k)
      (integrable_spectralClip_sub_sq hbv hτ k)
      ((integrable_const (1 : ℝ)).indicator hs_meas) (hbv.noise_integrable k) hdiff_pt,
      hs_ind, hbv.alpha_moment_le k] with ω hω hsω hmom
    have hC2 : C ^ 2 * (1 / C ^ α) = C ^ (2 - α) := by
      rw [← Real.rpow_two C, mul_one_div, ← Real.rpow_sub hC_pos]
    have hb1 := (mul_le_mul_of_nonneg_left hsω (sq_nonneg C)).trans_eq (by rw [← mul_assoc, hC2])
    have hb2 := mul_le_mul_of_nonneg_left hmom (Real.rpow_nonneg hC_pos.le (2 - α))
    linarith
  have hC_eq : 4 * C ^ (2 - α) * σ ^ α = CAlphaD α m n * τ ^ (2 - α) * σ ^ α := by
    rw [two_sqrt_min_mul_rpow hmn0 hτ_pos α]; ring
  filter_upwards [condExp_norm_sq_spectralClip_split hbv hτ one_pos k hce_diff] with ω hω
  rw [div_one] at hω; linarith

/-- Young-parameterized conditional second-moment bound for spectrally clipped stochastic gradients
with free Young weight `ω_y > 0` (used in Theorem 1 `K ≥ 64` and Theorem 2 Part 1 Case 1). -/
theorem condExp_norm_sq_spectralClip_young_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ τ ω_y : ℝ}
    (hbv : AssumptionBV μ f X G α σ) (hτ : 0 ≤ τ) (hω_y : 0 < ω_y) (k : ℕ) :
    μ[fun ω ↦ ‖spectralClip τ (G k ω)‖ ^ 2 |
        MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ]
      fun ω ↦ (1 + 1 / ω_y) * ‖∇ f (X k ω)‖ ^ 2 +
        ((1 + ω_y) / 4) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α := by
  have hrhs_nn : ∀ ω, 0 ≤ (1 + 1 / ω_y) * ‖∇ f (X k ω)‖ ^ 2 +
      ((1 + ω_y) / 4) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α := fun _ ↦
    add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (CAlphaD_nonneg α m n)) (Real.rpow_nonneg hτ _))
      (Real.rpow_nonneg hbv.sigma_pos.le _))
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact condExp_norm_sq_spectralClip_degen (Or.inl rfl) k _ hrhs_nn
  by_cases hmn0 : min m n = 0
  · exact condExp_norm_sq_spectralClip_degen (Or.inr hmn0) k _ hrhs_nn
  let C : ℝ := 2 * Real.sqrt (min m n : ℝ) * τ
  have hd_pos : (0 : ℝ) < (min m n : ℝ) := by
    simpa only [← Nat.cast_min] using Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn0)
  have hC_pos : 0 < C := by positivity
  have hdiff_pt : (fun ω ↦ ‖spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ C ^ (2 - α) * ‖G k ω - ∇ f (X k ω)‖ ^ α := by
    refine Eventually.of_forall fun ω ↦ (pow_le_pow_left₀ (norm_nonneg _)
      (frobenius_norm_spectralClip_sub_le_min hτ (G k ω) (∇ f (X k ω))) 2).trans ?_
    by_cases hc : C ≤ ‖G k ω - ∇ f (X k ω)‖
    · rw [min_eq_right hc]
      exact (by rw [← Real.rpow_add hC_pos, sub_add_cancel, Real.rpow_two] :
          C ^ 2 = C ^ (2 - α) * C ^ α).trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hC_pos.le hc (lt_trans zero_lt_one hbv.alpha_gt_one).le) (by positivity))
    · rw [min_eq_left (not_le.mp hc).le]
      exact norm_sq_le_rpow_of_le hbv.alpha_le_two (not_le.mp hc).le
  have hsm : μ[fun ω ↦ C ^ (2 - α) * ‖G k ω - ∇ f (X k ω)‖ ^ α | comapX X k] =ᵐ[μ]
      fun ω ↦ C ^ (2 - α) * (μ[fun ω' ↦ ‖G k ω' - ∇ f (X k ω')‖ ^ α | comapX X k]) ω :=
    condExp_smul (C ^ (2 - α)) _ _
  have hce_diff :
      μ[fun ω ↦ ‖spectralClip τ (G k ω) - spectralClip τ (∇ f (X k ω))‖ ^ 2 | comapX X k] ≤ᵐ[μ]
        fun _ ↦ (1 / 4 : ℝ) * CAlphaD α m n * τ ^ (2 - α) * σ ^ α := by
    filter_upwards [condExp_mono (integrable_spectralClip_sub_sq hbv hτ k)
        ((hbv.noise_integrable k).const_mul (C ^ (2 - α))) hdiff_pt (m := comapX X k),
      hsm, hbv.alpha_moment_le k] with ω h1ω h2ω hmom
    rw [h2ω] at h1ω
    exact h1ω.trans ((mul_le_mul_of_nonneg_left hmom (Real.rpow_nonneg hC_pos.le _)).trans_eq
      (by dsimp only [C]; rw [two_sqrt_min_mul_rpow hmn0 hτ_pos α]))
  filter_upwards [condExp_norm_sq_spectralClip_split hbv hτ hω_y k hce_diff] with ω hω
  exact hω.trans_eq (by ring)

/-- Conditional `L`-smoothness one-step descent inequality for spectrally clipped SGD, expressed
in terms of the conditional expected clipped gradient and conditional second moment. -/
theorem condExp_f_succ_le_inner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hL : 0 < L) (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {α σ η τ : ℝ}
    (hbv : AssumptionBV μ f X G α σ) {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ))
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) (k : ℕ) :
    μ[fun ω ↦ f (X (k + 1) ω) | MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ] fun ω ↦
      f (X k ω) - η * ⟪∇ f (X k ω), (μ[fun ω' ↦ spectralClip τ (G k ω') |
        MeasurableSpace.comap (X k) inferInstance]) ω⟫_ℝ +
        (η ^ 2 * L / 2) * (μ[fun ω' ↦ ‖spectralClip τ (G k ω')‖ ^ 2 |
          MeasurableSpace.comap (X k) inferInstance]) ω := by
  have hm := (hbv.X_measurable k).comap_le
  let fStar := sInf (Set.range f)
  have hlow : ∀ Z, fStar ≤ f Z := fun Z ↦ csInf_le hbdd (Set.mem_range_self Z)
  have hf_k_int := integrable_f_of_clippedSGD (μ := μ) hf hsgd hX₀ hbv.X_measurable
    (fun _ ↦ hη) (fun _ ↦ hτ) fStar hlow k
  have hf_k1_int := integrable_f_of_clippedSGD (μ := μ) hf hsgd hX₀ hbv.X_measurable
    (fun _ ↦ hη) (fun _ ↦ hτ) fStar hlow (k + 1)
  have hclip_int := integrable_spectralClip (μ := μ) hτ (hbv.G_measurable k)
  obtain ⟨Bgrad, hBgrad_nn, hBgrad⟩ := exists_bound_grad_of_clippedSGD hf hL hsgd hX₀
    (fun _ ↦ hη) (fun _ ↦ hτ) fStar hlow k
  have hm_grad : @Measurable Ω _ (comapX X k) _ (fun ω ↦ ∇ f (X k ω)) :=
    (measurable_grad_matrix f).comp (measurable_iff_comap_le.mpr le_rfl)
  have hce_fk : μ[fun ω ↦ f (X k ω) | comapX X k] = fun ω ↦ f (X k ω) :=
    condExp_of_stronglyMeasurable hm
      (hf.continuous.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
      hf_k_int
  have hint_inner : Integrable (fun ω ↦ ⟪∇ f (X k ω), spectralClip τ (G k ω)⟫_ℝ) μ :=
    (integrable_const (Bgrad * (Real.sqrt (min m n : ℝ) * τ))).mono'
      (measurable_inner_matrix (hm_grad.mono hm le_rfl)
        ((measurable_spectralClip hτ).comp (hbv.G_measurable k))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hBgrad ω)
          (frobenius_norm_spectralClip_le_sqrt_min_mul hτ _) (norm_nonneg _) hBgrad_nn)))
  have hpt : (fun ω ↦ f (X (k + 1) ω)) ≤ᵐ[μ] fun ω ↦ f (X k ω) + (-η) *
      ⟪∇ f (X k ω), spectralClip τ (G k ω)⟫_ℝ + (η ^ 2 * L / 2) * ‖spectralClip τ (G k ω)‖ ^ 2 :=
    Eventually.of_forall fun ω ↦ by
      have hquad := hf.quad_upper (X (k + 1) ω) (X k ω)
      rw [isSpectralClippedSGD_def] at hsgd
      rw [show X (k + 1) ω - X k ω = -(η • spectralClip τ (G k ω)) by rw [hsgd k ω]; abel,
        inner_neg_right, frobenius_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hη, mul_pow] at hquad
      linarith
  have hs1 : μ[fun ω ↦ (-η) * ⟪∇ f (X k ω), spectralClip τ (G k ω)⟫_ℝ | comapX X k] =ᵐ[μ]
      fun ω ↦ (-η) *
        (μ[fun ω' ↦ ⟪∇ f (X k ω'), spectralClip τ (G k ω')⟫_ℝ | comapX X k]) ω :=
    condExp_smul (-η) _ _
  have hs2 : μ[fun ω ↦ (η ^ 2 * L / 2) * ‖spectralClip τ (G k ω)‖ ^ 2 | comapX X k] =ᵐ[μ]
      fun ω ↦ (η ^ 2 * L / 2) *
        (μ[fun ω' ↦ ‖spectralClip τ (G k ω')‖ ^ 2 | comapX X k]) ω :=
    condExp_smul (η ^ 2 * L / 2) _ _
  filter_upwards [condExp_le_add3 (m := comapX X k) hf_k1_int hf_k_int
      (hint_inner.const_mul (-η)) (hclip_int.2.const_mul (η ^ 2 * L / 2)) hpt,
    condExp_inner_of_measurable_left (stronglyMeasurable_of_measurable_matrix hm_grad)
      hint_inner hclip_int.1, hs1, hs2] with ω h1 hce_in hs1ω hs2ω
  rw [hce_fk, hs1ω, hce_in, hs2ω] at h1; linarith

/-- Telescoping expected-minimum bound from a one-step conditional descent inequality
`𝔼[f(X_{k+1}) | X_k] ≤ f(X_k) - c * M_k + R_k`. -/
theorem telescoping_inf_bound_condExp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m n : ℕ} {L η τ : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (hf : IsLSmooth L f) (hbdd : BddBelow (Set.range f))
    {X G : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hX₀ : X 0 = fun _ ↦ X₀) (hX_meas : ∀ k, Measurable (X k))
    (hsgd : IsSpectralClippedSGD X G (fun _ ↦ η) (fun _ ↦ τ))
    (hη : 0 ≤ η) (hτ : 0 ≤ τ) {K : ℕ} (hK : 1 ≤ K) {c : ℝ} (hc_pos : 0 < c)
    (M R : ℕ → Ω → ℝ) (hM_int : ∀ k, Integrable (M k) μ) (hR_int : ∀ k, Integrable (R k) μ)
    (hstep : ∀ k : ℕ, μ[fun ω ↦ f (X (k + 1) ω) | MeasurableSpace.comap (X k) inferInstance] ≤ᵐ[μ]
      fun ω ↦ f (X k ω) - c * M k ω + R k ω) :
    Finset.inf' (Finset.range K) ⟨0, Finset.mem_range.mpr hK⟩ (fun k ↦ ∫ ω, M k ω ∂μ) ≤
      (f X₀ - sInf (Set.range f) + ∑ k ∈ Finset.range K, ∫ ω, R k ω ∂μ) / (c * (K : ℝ)) := by
  let fStar := sInf (Set.range f)
  have hlow : ∀ Z, fStar ≤ f Z := fun Z ↦ csInf_le hbdd (Set.mem_range_self Z)
  have hstep_int : ∀ k : ℕ, c * (∫ ω, M k ω ∂μ) ≤
      (∫ ω, f (X k ω) ∂μ) - (∫ ω, f (X (k + 1) ω) ∂μ) + ∫ ω, R k ω ∂μ := fun k ↦ by
    have hf_k := integrable_f_of_clippedSGD (μ := μ) hf hsgd hX₀ hX_meas (fun _ ↦ hη)
      (fun _ ↦ hτ) fStar hlow k
    have hcm_int : Integrable (fun ω ↦ c * M k ω) μ := (hM_int k).const_mul c
    have hsub_int : Integrable (fun ω ↦ f (X k ω) - c * M k ω) μ := hf_k.sub hcm_int
    have hadd_int : Integrable (fun ω ↦ f (X k ω) - c * M k ω + R k ω) μ :=
      hsub_int.add (hR_int k)
    have hint := integral_mono_ae integrable_condExp hadd_int (hstep k)
    rw [integral_condExp (hX_meas k).comap_le, integral_add hsub_int (hR_int k),
      integral_sub hf_k hcm_int, integral_const_mul] at hint
    linarith
  have hs1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_int k
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun k ↦ ∫ ω, f (X k ω) ∂μ) K] at hs1
  have hf0 : ∫ ω, f (X 0 ω) ∂μ = f X₀ := by simp [hX₀, integral_const]
  have hfK_le : fStar ≤ ∫ ω, f (X K ω) ∂μ := by
    simpa using integral_mono (integrable_const fStar) (integrable_f_of_clippedSGD (μ := μ) hf hsgd
      hX₀ hX_meas (fun _ ↦ hη) (fun _ ↦ hτ) fStar hlow K) fun ω ↦ hlow (X K ω)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have havg : (∑ k ∈ Finset.range K, ∫ ω, M k ω ∂μ) / (K : ℝ) ≤
      (f X₀ - fStar + ∑ k ∈ Finset.range K, ∫ ω, R k ω ∂μ) / (c * (K : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right (by linarith : c * ∑ k ∈ Finset.range K,
      ∫ ω, M k ω ∂μ ≤ f X₀ - fStar + ∑ k ∈ Finset.range K, ∫ ω, R k ω ∂μ)
      (by positivity : 0 ≤ c * (K : ℝ))
    rwa [mul_div_mul_left _ _ hc_pos.ne'] at hdiv
  exact ((le_div_iff₀ hK_pos).mpr
    ((by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring :
        _ = ∑ _k ∈ Finset.range K, Finset.inf' (Finset.range K)
          ⟨0, Finset.mem_range.mpr hK⟩ (fun j ↦ ∫ ω, M j ω ∂μ)).trans_le
      (Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk))).trans havg

end Lemma7AndDescent

end Papers.arxiv_2605_11838

end
