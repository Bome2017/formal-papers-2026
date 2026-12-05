module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamel Benameur, Chokri Elhechmi, Gmar
   Benhenda, "Laplace problem with an exponential nonlinear boundary condition",
   arXiv:2603.00339, https://arxiv.org/abs/2603.00339. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00339/README.md.
-/

public import Papers.arxiv_2603_00339.VariationalSetup
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Linearized Approximation System `(S_k)` and Uniform Energy Bounds

This module formalizes Section 3 of *Laplace problem with an exponential nonlinear boundary
condition* by Jamel Benameur, Chokri Elhechmi, and Gmar Benhenda (`arXiv:2603.00339`), under
standard Lean axioms.

## Main Definitions and Results

- Multi-factor Hölder inequalities (`lintegral_enorm_mul_two_le`, `lintegral_enorm_mul_three_le`,
  `lintegral_enorm_mul_four_le`, `lintegral_enorm_pow_mul_le`, `lintegral_enorm_pow_mul_two_le`,
  `lintegral_enorm_pow_mul_three_le`, `lintegral_enorm_pow_mul_four_le`) for boundary traces.
- `expTraceIntegralBound`, `lintegral_pow_three_mul_exp_dirichletTrace_le`,
  `integrable_robin_kernel`: exponential integrability of `|u|³ exp(3 δ |u|)` on `Γ_R` via the
  power-series trace estimate and Tonelli's theorem.
- `robinBilinearForm`, `robinBilinearForm_apply`, `isCoercive_robinBilinearForm`: the continuous,
  coercive bilinear form `B_{α,k}(u, v)` associated with `(\tilde{S}_k)`.
- `IsWeakSolutionSk`, `existsUnique_isWeakSolutionSk`, `norm_le_constantM0_of_isWeakSolutionSk`:
  well-posedness and a priori `M_0` energy bound for each linearized problem via Lax–Milgram.
- `approxSeq`, `existsUnique_approx_one` (Lemma 3.1), `approxSeq_isWeakSolutionSk`,
  `approxSeq_eq_of_isWeakSolutionSk`, and `approxSeq_norm_le` (Proposition 3.1).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2603_00339

/-! ### Part 1: Multi-Factor Hölder Inequalities in `ℝ≥0∞` -/

private lemma lintegral_enorm_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ) ^ p := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top hf, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma lintegral_enorm_pow_eq_eLpNorm_pow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {m : ℕ} (hm : 0 < m) :
    ∫⁻ x, ‖f x‖ₑ ^ m ∂μ = (eLpNorm f (ENNReal.ofReal (m : ℝ)) μ) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 := lintegral_enorm_eq_eLpNorm_rpow hf hm_pos
  simpa only [ENNReal.rpow_natCast] using h1

/-- Two-factor `L²` Hölder inequality in `ℝ≥0∞`. -/
theorem lintegral_enorm_mul_two_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal 2) μ * eLpNorm g (ENNReal.ofReal 2) μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.eNorm hg.eNorm
  have hf2 : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = eLpNorm f (ENNReal.ofReal 2) μ := by
    rw [lintegral_enorm_eq_eLpNorm_rpow hf (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hg2 : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = eLpNorm g (ENNReal.ofReal 2) μ := by
    rw [lintegral_enorm_eq_eLpNorm_rpow hg (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  rwa [hf2, hg2] at h1

/-- Three-factor `L³` Hölder inequality in `ℝ≥0∞`. -/
theorem lintegral_enorm_mul_three_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal 3) μ * eLpNorm g (ENNReal.ofReal 3) μ *
        eLpNorm h (ENNReal.ofReal 3) μ := by
  have hpq1 : (3 / 2 : ℝ).HolderConjugate 3 := by
    constructor <;> norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq1 (hf.eNorm.mul hg.eNorm) hh.eNorm
  have hh3 : (∫⁻ x, ‖h x‖ₑ ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) = eLpNorm h (ENNReal.ofReal 3) μ := by
    rw [lintegral_enorm_eq_eLpNorm_rpow hh (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hfg_eq : (fun x ↦ (‖f x‖ₑ * ‖g x‖ₑ) ^ (3 / 2 : ℝ)) =
      (fun x ↦ ‖f x‖ₑ ^ (3 / 2 : ℝ) * ‖g x‖ₑ ^ (3 / 2 : ℝ)) := by
    ext x; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.eNorm.pow_const (3 / 2 : ℝ)) (hg.eNorm.pow_const (3 / 2 : ℝ))
  have hf3 : (∫⁻ x, (‖f x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      (eLpNorm f (ENNReal.ofReal 3) μ) ^ (3 / 2 : ℝ) := by
    simp_rw [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * 2 = 3 by norm_num]
    rw [lintegral_enorm_eq_eLpNorm_rpow hf (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hg3 : (∫⁻ x, (‖g x‖ₑ ^ (3 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      (eLpNorm g (ENNReal.ofReal 3) μ) ^ (3 / 2 : ℝ) := by
    simp_rw [← ENNReal.rpow_mul, show (3 / 2 : ℝ) * 2 = 3 by norm_num]
    rw [lintegral_enorm_eq_eLpNorm_rpow hg (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  rw [hf3, hg3] at h2
  have hfg3 : (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) ≤
      eLpNorm f (ENNReal.ofReal 3) μ * eLpNorm g (ENNReal.ofReal 3) μ := by
    rw [hfg_eq]
    calc
      (∫⁻ x, ‖f x‖ₑ ^ (3 / 2 : ℝ) * ‖g x‖ₑ ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ))
          ≤ ((eLpNorm f (ENNReal.ofReal 3) μ) ^ (3 / 2 : ℝ) *
              (eLpNorm g (ENNReal.ofReal 3) μ) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) :=
            ENNReal.rpow_le_rpow h2 (by norm_num)
      _ = eLpNorm f (ENNReal.ofReal 3) μ * eLpNorm g (ENNReal.ofReal 3) μ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            norm_num
  calc
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ
        ≤ (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) *
            (∫⁻ x, ‖h x‖ₑ ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) := h1
    _ = (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) *
          eLpNorm h (ENNReal.ofReal 3) μ := by rw [hh3]
    _ ≤ (eLpNorm f (ENNReal.ofReal 3) μ * eLpNorm g (ENNReal.ofReal 3) μ) *
          eLpNorm h (ENNReal.ofReal 3) μ := by gcongr

/-- Four-factor `L⁴` Hölder inequality in `ℝ≥0∞`. -/
theorem lintegral_enorm_mul_four_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h k : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) (hk : AEStronglyMeasurable k μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ * ‖k x‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal 4) μ * eLpNorm g (ENNReal.ofReal 4) μ *
        eLpNorm h (ENNReal.ofReal 4) μ * eLpNorm k (ENNReal.ofReal 4) μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.eNorm.mul hg.eNorm) (hh.eNorm.mul hk.eNorm)
  have hpair : ∀ {a b : α → ℝ}, AEStronglyMeasurable a μ → AEStronglyMeasurable b μ →
      (∫⁻ x, (‖a x‖ₑ * ‖b x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
        eLpNorm a (ENNReal.ofReal 4) μ * eLpNorm b (ENNReal.ofReal 4) μ := fun {a b} ha hb ↦ by
    have heq : (fun x ↦ (‖a x‖ₑ * ‖b x‖ₑ) ^ (2 : ℝ)) =
        (fun x ↦ ‖a x‖ₑ ^ (2 : ℝ) * ‖b x‖ₑ ^ (2 : ℝ)) := by
      ext x; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [heq]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (ha.eNorm.pow_const (2 : ℝ)) (hb.eNorm.pow_const (2 : ℝ))
    have ha4 : (∫⁻ x, (‖a x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        (eLpNorm a (ENNReal.ofReal 4) μ) ^ (2 : ℝ) := by
      simp_rw [← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num]
      rw [lintegral_enorm_eq_eLpNorm_rpow ha (by norm_num), ← ENNReal.rpow_mul]; norm_num
    have hb4 : (∫⁻ x, (‖b x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        (eLpNorm b (ENNReal.ofReal 4) μ) ^ (2 : ℝ) := by
      simp_rw [← ENNReal.rpow_mul, show (2 : ℝ) * 2 = 4 by norm_num]
      rw [lintegral_enorm_eq_eLpNorm_rpow hb (by norm_num), ← ENNReal.rpow_mul]; norm_num
    rw [ha4, hb4] at hcs
    calc
      (∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) * ‖b x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
          ≤ ((eLpNorm a (ENNReal.ofReal 4) μ) ^ (2 : ℝ) *
              (eLpNorm b (ENNReal.ofReal 4) μ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow hcs (by norm_num)
      _ = eLpNorm a (ENNReal.ofReal 4) μ * eLpNorm b (ENNReal.ofReal 4) μ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            norm_num
  have hrew : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ * ‖k x‖ₑ) =
      (fun x ↦ (‖f x‖ₑ * ‖g x‖ₑ) * (‖h x‖ₑ * ‖k x‖ₑ)) := by ext x; ring
  calc
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ * ‖k x‖ₑ ∂μ
        = ∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) * (‖h x‖ₑ * ‖k x‖ₑ) ∂μ := by rw [hrew]
    _ ≤ (∫⁻ x, (‖f x‖ₑ * ‖g x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ x, (‖h x‖ₑ * ‖k x‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := h1
    _ ≤ (eLpNorm f (ENNReal.ofReal 4) μ * eLpNorm g (ENNReal.ofReal 4) μ) *
          (eLpNorm h (ENNReal.ofReal 4) μ * eLpNorm k (ENNReal.ofReal 4) μ) :=
          mul_le_mul' (hpair hf hg) (hpair hh hk)
    _ = eLpNorm f (ENNReal.ofReal 4) μ * eLpNorm g (ENNReal.ofReal 4) μ *
          eLpNorm h (ENNReal.ofReal 4) μ * eLpNorm k (ENNReal.ofReal 4) μ := by ring

/-- Weighted power-product Hölder inequality `∫⁻ ‖f‖ₑ^m ‖g‖ₑ ≤ ‖f‖_{m+1}^m ‖g‖_{m+1}`
for `m ≥ 1`. -/
theorem lintegral_enorm_pow_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ x, ‖f x‖ₑ ^ m * ‖g x‖ₑ ∂μ ≤
      (eLpNorm f (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ m *
        eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
  have hpq : (((m + 1 : ℝ) / (m : ℝ))).HolderConjugate (m + 1 : ℝ) := by
    refine ⟨?_, by positivity, by positivity⟩
    field_simp [hm_pos.ne', hp_pos.ne']
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.eNorm.pow_const m) hg.eNorm
  have hf_eq : (∫⁻ x, (‖f x‖ₑ ^ m) ^ ((m + 1 : ℝ) / (m : ℝ)) ∂μ) ^ (1 / ((m + 1 : ℝ) / (m : ℝ))) =
      (eLpNorm f (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ m := by
    have hpow : ∀ x, (‖f x‖ₑ ^ m) ^ ((m + 1 : ℝ) / (m : ℝ)) = ‖f x‖ₑ ^ (m + 1 : ℝ) := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hm_pos.ne']
    simp_rw [hpow]
    rw [lintegral_enorm_eq_eLpNorm_rpow hf hp_pos, ← ENNReal.rpow_mul]
    have hexp : (m + 1 : ℝ) * (1 / ((m + 1 : ℝ) / (m : ℝ))) = (m : ℝ) := by
      field_simp [hm_pos.ne', hp_pos.ne']
    rw [hexp, ENNReal.rpow_natCast]
  have hg_eq : (∫⁻ x, ‖g x‖ₑ ^ (m + 1 : ℝ) ∂μ) ^ (1 / (m + 1 : ℝ)) =
      eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ := by
    rw [lintegral_enorm_eq_eLpNorm_rpow hg hp_pos, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  rwa [hf_eq, hg_eq] at h1

/-- Weighted power-product Hölder inequality
`∫⁻ ‖f‖ₑ^{m-1} ‖u‖ₑ ‖g‖ₑ ≤ ‖f‖_{m+1}^{m-1} ‖u‖_{m+1} ‖g‖_{m+1}` for `m ≥ 2`. -/
theorem lintegral_enorm_pow_mul_two_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f u g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u μ)
    (hg : AEStronglyMeasurable g μ) {m : ℕ} (hm : 2 ≤ m) :
    ∫⁻ x, ‖f x‖ₑ ^ (m - 1) * ‖u x‖ₑ * ‖g x‖ₑ ∂μ ≤
      (eLpNorm f (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ (m - 1) *
        eLpNorm u (ENNReal.ofReal (m + 1 : ℝ)) μ *
        eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
  have hp_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hpq : (((m + 1 : ℝ) / ((m - 1 : ℕ) : ℝ))).HolderConjugate ((m + 1 : ℝ) / 2) := by
    refine ⟨?_, by positivity, by positivity⟩
    rw [hm1_cast]; field_simp [hp_pos.ne', show (m : ℝ) - 1 ≠ 0 by linarith]; ring
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.eNorm.pow_const (m - 1))
    (hu.eNorm.mul hg.eNorm)
  have hf_eq : (∫⁻ x, (‖f x‖ₑ ^ (m - 1)) ^ ((m + 1 : ℝ) / ((m - 1 : ℕ) : ℝ)) ∂μ) ^
      (1 / ((m + 1 : ℝ) / ((m - 1 : ℕ) : ℝ))) =
      (eLpNorm f (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ (m - 1) := by
    have hpow : ∀ x, (‖f x‖ₑ ^ (m - 1)) ^ ((m + 1 : ℝ) / ((m - 1 : ℕ) : ℝ)) =
        ‖f x‖ₑ ^ (m + 1 : ℝ) := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hm1_pos.ne']
    simp_rw [hpow]
    rw [lintegral_enorm_eq_eLpNorm_rpow hf hp_pos, ← ENNReal.rpow_mul]
    have hexp : (m + 1 : ℝ) * (1 / ((m + 1 : ℝ) / ((m - 1 : ℕ) : ℝ))) = ((m - 1 : ℕ) : ℝ) := by
      field_simp [hm1_pos.ne', hp_pos.ne']
    rw [hexp, ENNReal.rpow_natCast]
  have hug_le : (∫⁻ x, (‖u x‖ₑ * ‖g x‖ₑ) ^ ((m + 1 : ℝ) / 2) ∂μ) ^ (1 / ((m + 1 : ℝ) / 2)) ≤
      eLpNorm u (ENNReal.ofReal (m + 1 : ℝ)) μ * eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ := by
    have heq : (fun x ↦ (‖u x‖ₑ * ‖g x‖ₑ) ^ ((m + 1 : ℝ) / 2)) =
        (fun x ↦ ‖u x‖ₑ ^ ((m + 1 : ℝ) / 2) * ‖g x‖ₑ ^ ((m + 1 : ℝ) / 2)) := by
      ext x; exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    rw [heq]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hu.eNorm.pow_const ((m + 1 : ℝ) / 2)) (hg.eNorm.pow_const ((m + 1 : ℝ) / 2))
    have hsimp : ∀ {a : α → ℝ}, AEStronglyMeasurable a μ →
        (∫⁻ x, (‖a x‖ₑ ^ ((m + 1 : ℝ) / 2)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
          (eLpNorm a (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ ((m + 1 : ℝ) / 2) := fun {a} ha ↦ by
      simp_rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      rw [lintegral_enorm_eq_eLpNorm_rpow ha hp_pos, ← ENNReal.rpow_mul, mul_one_div]
    rw [hsimp hu, hsimp hg] at hcs
    calc
      (∫⁻ x, ‖u x‖ₑ ^ ((m + 1 : ℝ) / 2) * ‖g x‖ₑ ^ ((m + 1 : ℝ) / 2) ∂μ) ^
          (1 / ((m + 1 : ℝ) / 2))
          ≤ ((eLpNorm u (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ ((m + 1 : ℝ) / 2) *
              (eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ ((m + 1 : ℝ) / 2)) ^
              (1 / ((m + 1 : ℝ) / 2)) :=
            ENNReal.rpow_le_rpow hcs (by positivity)
      _ = eLpNorm u (ENNReal.ofReal (m + 1 : ℝ)) μ * eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity), ENNReal.rpow_one,
              ENNReal.rpow_one]
  have hrew : (fun x ↦ ‖f x‖ₑ ^ (m - 1) * ‖u x‖ₑ * ‖g x‖ₑ) =
      (fun x ↦ ‖f x‖ₑ ^ (m - 1) * (‖u x‖ₑ * ‖g x‖ₑ)) := by ext x; ring
  calc
    ∫⁻ x, ‖f x‖ₑ ^ (m - 1) * ‖u x‖ₑ * ‖g x‖ₑ ∂μ
        = ∫⁻ x, ‖f x‖ₑ ^ (m - 1) * (‖u x‖ₑ * ‖g x‖ₑ) ∂μ := by rw [hrew]
    _ ≤ (eLpNorm f (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ (m - 1) *
          (∫⁻ x, (‖u x‖ₑ * ‖g x‖ₑ) ^ ((m + 1 : ℝ) / 2) ∂μ) ^ (1 / ((m + 1 : ℝ) / 2)) := by
          rwa [hf_eq] at h1
    _ ≤ (eLpNorm f (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ (m - 1) *
          (eLpNorm u (ENNReal.ofReal (m + 1 : ℝ)) μ * eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ) :=
          by gcongr
    _ = (eLpNorm f (ENNReal.ofReal (m + 1 : ℝ)) μ) ^ (m - 1) *
          eLpNorm u (ENNReal.ofReal (m + 1 : ℝ)) μ *
          eLpNorm g (ENNReal.ofReal (m + 1 : ℝ)) μ := by ring

/-- Weighted power-product Hölder inequality
`∫⁻ ‖f‖ₑ^m ‖g‖ₑ ‖h‖ₑ ≤ ‖f‖_{m+2}^m ‖g‖_{m+2} ‖h‖_{m+2}` for `m ≥ 1`. -/
theorem lintegral_enorm_pow_mul_three_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ x, ‖f x‖ₑ ^ m * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤
      (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ m *
        eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ *
        eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < (m + 2 : ℝ) := by linarith
  have hpq : (((m + 2 : ℝ) / (m : ℝ))).HolderConjugate ((m + 2 : ℝ) / 2) := by
    refine ⟨?_, by positivity, by positivity⟩
    field_simp [hm_pos.ne', hp_pos.ne']
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.eNorm.pow_const m)
    (hg.eNorm.mul hh.eNorm)
  have hf_eq : (∫⁻ x, (‖f x‖ₑ ^ m) ^ ((m + 2 : ℝ) / (m : ℝ)) ∂μ) ^ (1 / ((m + 2 : ℝ) / (m : ℝ))) =
      (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ m := by
    have hpow : ∀ x, (‖f x‖ₑ ^ m) ^ ((m + 2 : ℝ) / (m : ℝ)) = ‖f x‖ₑ ^ (m + 2 : ℝ) := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hm_pos.ne']
    simp_rw [hpow]
    rw [lintegral_enorm_eq_eLpNorm_rpow hf hp_pos, ← ENNReal.rpow_mul]
    have hexp : (m + 2 : ℝ) * (1 / ((m + 2 : ℝ) / (m : ℝ))) = (m : ℝ) := by
      field_simp [hm_pos.ne', hp_pos.ne']
    rw [hexp, ENNReal.rpow_natCast]
  have hgh_le : (∫⁻ x, (‖g x‖ₑ * ‖h x‖ₑ) ^ ((m + 2 : ℝ) / 2) ∂μ) ^ (1 / ((m + 2 : ℝ) / 2)) ≤
      eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ * eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by
    have heq : (fun x ↦ (‖g x‖ₑ * ‖h x‖ₑ) ^ ((m + 2 : ℝ) / 2)) =
        (fun x ↦ ‖g x‖ₑ ^ ((m + 2 : ℝ) / 2) * ‖h x‖ₑ ^ ((m + 2 : ℝ) / 2)) := by
      ext x; exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    rw [heq]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hg.eNorm.pow_const ((m + 2 : ℝ) / 2)) (hh.eNorm.pow_const ((m + 2 : ℝ) / 2))
    have hsimp : ∀ {a : α → ℝ}, AEStronglyMeasurable a μ →
        (∫⁻ x, (‖a x‖ₑ ^ ((m + 2 : ℝ) / 2)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
          (eLpNorm a (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ ((m + 2 : ℝ) / 2) := fun {a} ha ↦ by
      simp_rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      rw [lintegral_enorm_eq_eLpNorm_rpow ha hp_pos, ← ENNReal.rpow_mul, mul_one_div]
    rw [hsimp hg, hsimp hh] at hcs
    calc
      (∫⁻ x, ‖g x‖ₑ ^ ((m + 2 : ℝ) / 2) * ‖h x‖ₑ ^ ((m + 2 : ℝ) / 2) ∂μ) ^
          (1 / ((m + 2 : ℝ) / 2))
          ≤ ((eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ ((m + 2 : ℝ) / 2) *
              (eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ ((m + 2 : ℝ) / 2)) ^
              (1 / ((m + 2 : ℝ) / 2)) :=
            ENNReal.rpow_le_rpow hcs (by positivity)
      _ = eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ * eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, mul_one_div_cancel (by positivity), ENNReal.rpow_one,
              ENNReal.rpow_one]
  have hrew : (fun x ↦ ‖f x‖ₑ ^ m * ‖g x‖ₑ * ‖h x‖ₑ) =
      (fun x ↦ ‖f x‖ₑ ^ m * (‖g x‖ₑ * ‖h x‖ₑ)) := by ext x; ring
  calc
    ∫⁻ x, ‖f x‖ₑ ^ m * ‖g x‖ₑ * ‖h x‖ₑ ∂μ
        = ∫⁻ x, ‖f x‖ₑ ^ m * (‖g x‖ₑ * ‖h x‖ₑ) ∂μ := by rw [hrew]
    _ ≤ (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ m *
          (∫⁻ x, (‖g x‖ₑ * ‖h x‖ₑ) ^ ((m + 2 : ℝ) / 2) ∂μ) ^ (1 / ((m + 2 : ℝ) / 2)) := by
          rwa [hf_eq] at h1
    _ ≤ (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ m *
          (eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ * eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) :=
          by gcongr
    _ = (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ m *
          eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ *
          eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by ring

/-- Weighted four-factor Hölder inequality
`∫⁻ ‖f‖ₑ^{m-1} ‖u‖ₑ ‖g‖ₑ ‖h‖ₑ ≤ ‖f‖_{m+2}^{m-1} ‖u‖_{m+2} ‖g‖_{m+2} ‖h‖_{m+2}` for `m ≥ 2`. -/
theorem lintegral_enorm_pow_mul_four_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f u g h : α → ℝ} (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u μ)
    (hg : AEStronglyMeasurable g μ) (hh : AEStronglyMeasurable h μ) {m : ℕ} (hm : 2 ≤ m) :
    ∫⁻ x, ‖f x‖ₑ ^ (m - 1) * ‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ ≤
      (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (m - 1) *
        eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ *
        eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ *
        eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
  have hp_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hpq : (((m + 2 : ℝ) / ((m - 1 : ℕ) : ℝ))).HolderConjugate ((m + 2 : ℝ) / 3) := by
    refine ⟨?_, by positivity, by positivity⟩
    rw [hm1_cast]; field_simp [hp_pos.ne', show (m : ℝ) - 1 ≠ 0 by linarith]; ring
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hf.eNorm.pow_const (m - 1))
    ((hu.eNorm.mul hg.eNorm).mul hh.eNorm)
  have hf_eq : (∫⁻ x, (‖f x‖ₑ ^ (m - 1)) ^ ((m + 2 : ℝ) / ((m - 1 : ℕ) : ℝ)) ∂μ) ^
      (1 / ((m + 2 : ℝ) / ((m - 1 : ℕ) : ℝ))) =
      (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (m - 1) := by
    have hpow : ∀ x, (‖f x‖ₑ ^ (m - 1)) ^ ((m + 2 : ℝ) / ((m - 1 : ℕ) : ℝ)) =
        ‖f x‖ₑ ^ (m + 2 : ℝ) := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hm1_pos.ne']
    simp_rw [hpow]
    rw [lintegral_enorm_eq_eLpNorm_rpow hf hp_pos, ← ENNReal.rpow_mul]
    have hexp : (m + 2 : ℝ) * (1 / ((m + 2 : ℝ) / ((m - 1 : ℕ) : ℝ))) = ((m - 1 : ℕ) : ℝ) := by
      field_simp [hm1_pos.ne', hp_pos.ne']
    rw [hexp, ENNReal.rpow_natCast]
  have h3_le : (∫⁻ x, (‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) ^ ((m + 2 : ℝ) / 3) ∂μ) ^
      (1 / ((m + 2 : ℝ) / 3)) ≤
      eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ * eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ *
        eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by
    let r : ℝ := (m + 2 : ℝ) / 3
    have hr_pos : 0 < r := by positivity
    have hsplit : ∀ x, (‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) ^ r =
        (‖u x‖ₑ ^ r * ‖g x‖ₑ ^ r) * ‖h x‖ₑ ^ r := fun x ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
    have h3_a : ∫⁻ x, (‖u x‖ₑ ^ r * ‖g x‖ₑ ^ r) * ‖h x‖ₑ ^ r ∂μ ≤
        (∫⁻ x, (‖u x‖ₑ ^ r * ‖g x‖ₑ ^ r) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) *
          (∫⁻ x, (‖h x‖ₑ ^ r) ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ (by constructor <;> norm_num)
        ((hu.eNorm.pow_const r).mul (hg.eNorm.pow_const r)) (hh.eNorm.pow_const r)
    have h3_h : (∫⁻ x, (‖h x‖ₑ ^ r) ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) =
        (eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r := by
      simp_rw [← ENNReal.rpow_mul, show r * 3 = (m + 2 : ℝ) by dsimp [r]; ring]
      rw [lintegral_enorm_eq_eLpNorm_rpow hh hp_pos, ← ENNReal.rpow_mul, mul_one_div]
    have h3_ug : (∫⁻ x, (‖u x‖ₑ ^ r * ‖g x‖ₑ ^ r) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) ≤
        (eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r *
          (eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r := by
      have heq2 : (fun x ↦ (‖u x‖ₑ ^ r * ‖g x‖ₑ ^ r) ^ (3 / 2 : ℝ)) =
          (fun x ↦ ‖u x‖ₑ ^ (r * (3 / 2 : ℝ)) * ‖g x‖ₑ ^ (r * (3 / 2 : ℝ))) := by
        ext x
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      rw [heq2]
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (hu.eNorm.pow_const (r * (3 / 2 : ℝ))) (hg.eNorm.pow_const (r * (3 / 2 : ℝ)))
      have hsimp : ∀ {a : α → ℝ}, AEStronglyMeasurable a μ →
          (∫⁻ x, (‖a x‖ₑ ^ (r * (3 / 2 : ℝ))) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
            (eLpNorm a (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (r * (3 / 2 : ℝ)) := fun {a} ha ↦ by
        simp_rw [← ENNReal.rpow_mul, show r * (3 / 2 : ℝ) * 2 = (m + 2 : ℝ) by dsimp [r]; ring]
        rw [lintegral_enorm_eq_eLpNorm_rpow ha hp_pos, ← ENNReal.rpow_mul]
        congr 1; dsimp [r]; ring
      rw [hsimp hu, hsimp hg] at hcs
      calc
        (∫⁻ x, ‖u x‖ₑ ^ (r * (3 / 2 : ℝ)) * ‖g x‖ₑ ^ (r * (3 / 2 : ℝ)) ∂μ) ^ (1 / (3 / 2 : ℝ))
            ≤ ((eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (r * (3 / 2 : ℝ)) *
                (eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (r * (3 / 2 : ℝ))) ^
                (1 / (3 / 2 : ℝ)) := ENNReal.rpow_le_rpow hcs (by norm_num)
        _ = (eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r *
              (eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul]
              have hr2 : r * (3 / 2 : ℝ) * (1 / (3 / 2 : ℝ)) = r := by ring
              rw [hr2]
    have hprod : ∫⁻ x, (‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) ^ r ∂μ ≤
        (eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r *
          (eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r *
          (eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r := by
      simp_rw [hsplit]
      calc
        ∫⁻ x, (‖u x‖ₑ ^ r * ‖g x‖ₑ ^ r) * ‖h x‖ₑ ^ r ∂μ
            ≤ (∫⁻ x, (‖u x‖ₑ ^ r * ‖g x‖ₑ ^ r) ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2 : ℝ)) *
                (eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r := by rwa [h3_h] at h3_a
        _ ≤ ((eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r *
              (eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r) *
              (eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r := by gcongr
    calc
      (∫⁻ x, (‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) ^ r ∂μ) ^ (1 / r)
          ≤ ((eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r *
              (eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r *
              (eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ r) ^ (1 / r) :=
            ENNReal.rpow_le_rpow hprod (by positivity)
      _ = eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ * eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ *
            eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne',
              ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one]
  have hrew : (fun x ↦ ‖f x‖ₑ ^ (m - 1) * ‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) =
      (fun x ↦ ‖f x‖ₑ ^ (m - 1) * (‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ)) := by ext x; ring
  calc
    ∫⁻ x, ‖f x‖ₑ ^ (m - 1) * ‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ ∂μ
        = ∫⁻ x, ‖f x‖ₑ ^ (m - 1) * (‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) ∂μ := by rw [hrew]
    _ ≤ (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (m - 1) *
          (∫⁻ x, (‖u x‖ₑ * ‖g x‖ₑ * ‖h x‖ₑ) ^ ((m + 2 : ℝ) / 3) ∂μ) ^
            (1 / ((m + 2 : ℝ) / 3)) := by rwa [hf_eq] at h1
    _ ≤ (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (m - 1) *
          (eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ * eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ *
            eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ) := by gcongr
    _ = (eLpNorm f (ENNReal.ofReal (m + 2 : ℝ)) μ) ^ (m - 1) *
          eLpNorm u (ENNReal.ofReal (m + 2 : ℝ)) μ *
          eLpNorm g (ENNReal.ofReal (m + 2 : ℝ)) μ *
          eLpNorm h (ENNReal.ofReal (m + 2 : ℝ)) μ := by ring

/-- Convert `eLpNorm_dirichletTrace_restrict_le` into an `ℝ≥0∞` upper bound. -/
theorem eLpNorm_dirichletTrace_restrict_le_ofReal (P : BoundaryPartition)
    (S : Set (EuclideanSpace ℝ (Fin 2))) {p : ℝ} (hp : 2 ≤ p) (u : DirichletSpace P) :
    eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) (diskSurfaceMeasure.restrict S) ≤
      ENNReal.ofReal (betaConst P p * ‖u‖) := by
  have hlt : eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) (diskSurfaceMeasure.restrict S) ≠ ⊤ :=
    ((memLp_dirichletTrace P hp u).restrict S).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hlt]
  exact ENNReal.ofReal_le_ofReal (eLpNorm_dirichletTrace_restrict_le P S hp u)

/-! ### Part 2: Exponential Trace Integrability (`I_k`) and Robin Bilinear Form -/

/-- Upper bound constant `r(M) = 𝒞 ‖τ‖³ M³ ∑_{n=0}^∞ a_n (3 δ 𝒞 ‖τ‖ M)^n` for the exponential
boundary integral `∫_{Γ_R} |u|³ exp(3 δ |u|) dσ` when `‖u‖_V ≤ M` (Section 3, eq. for `I_k`). -/
def expTraceIntegralBound (P : BoundaryPartition) (D : RobinBoundaryData P) (M : ℝ) : ℝ :=
  curlyC * traceOpNorm P ^ 3 * M ^ 3 *
    ∑' n : ℕ, aCoeff n * (3 * deltaParam D.α * curlyC * traceOpNorm P * M) ^ n

/-- Evaluation formula for `expTraceIntegralBound`. -/
@[simp]
theorem expTraceIntegralBound_apply (P : BoundaryPartition) (D : RobinBoundaryData P) (M : ℝ) :
    expTraceIntegralBound P D M =
      curlyC * traceOpNorm P ^ 3 * M ^ 3 *
        ∑' n : ℕ, aCoeff n * (3 * deltaParam D.α * curlyC * traceOpNorm P * M) ^ n := by rfl

/-- Nonnegativity `0 ≤ expTraceIntegralBound P D M` whenever `0 ≤ M`. -/
theorem expTraceIntegralBound_nonneg (P : BoundaryPartition) (D : RobinBoundaryData P)
    {M : ℝ} (hM : 0 ≤ M) : 0 ≤ expTraceIntegralBound P D M := by
  rw [expTraceIntegralBound_apply]
  have hC := curlyC_pos.le
  have hT := (traceOpNorm_pos P).le
  have hδ := (deltaParam_pos D.α).le
  have htsum : 0 ≤ ∑' n : ℕ, aCoeff n * (3 * deltaParam D.α * curlyC * traceOpNorm P * M) ^ n :=
    tsum_nonneg fun n ↦ by rw [aCoeff_apply]; positivity
  positivity

/-- Exponential boundary integral bound
`∫⁻_{Γ_R} ‖|u|³ exp(3 δ |u|)‖ₑ dσ ≤ ENNReal.ofReal (expTraceIntegralBound P D M)` for
`‖u‖_V ≤ M`. -/
theorem lintegral_pow_three_mul_exp_dirichletTrace_le (P : BoundaryPartition)
    (D : RobinBoundaryData P) {u : DirichletSpace P} {M : ℝ} (huM : ‖u‖ ≤ M) :
    ∫⁻ x, ‖|(dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ) x| ^ 3 *
        Real.exp (3 * deltaParam D.α *
          |(dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ) x|)‖ₑ
      ∂(diskSurfaceMeasure.restrict P.Γ_R) ≤
      ENNReal.ofReal (expTraceIntegralBound P D M) := by
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  set t : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P u)
  set δ : ℝ := deltaParam D.α
  have hM0 : 0 ≤ M := (norm_nonneg u).trans huM
  have hδ0 : 0 ≤ δ := (deltaParam_pos D.α).le
  have ht_meas : AEStronglyMeasurable t μ := (Lp.aestronglyMeasurable _).restrict
  have hpt : ∀ x, ‖|t x| ^ 3 * Real.exp (3 * δ * |t x|)‖ₑ =
      ∑' n : ℕ, ENNReal.ofReal ((3 * δ) ^ n / (n.factorial : ℝ)) * ‖t x‖ₑ ^ (n + 3) := fun x ↦ by
    have hnn : 0 ≤ |t x| ^ 3 * Real.exp (3 * δ * |t x|) := by positivity
    rw [Real.eNorm_eq_ofReal hnn]
    have hexp : Real.exp (3 * δ * |t x|) = ∑' n : ℕ, (3 * δ * |t x|) ^ n / (n.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsum : Summable (fun n : ℕ ↦ (3 * δ * |t x|) ^ n / (n.factorial : ℝ)) := by
      simpa only [div_eq_inv_mul] using
        (Real.summable_pow_div_factorial (3 * δ * |t x|)).congr fun n ↦ by ring
    have hmul : |t x| ^ 3 * Real.exp (3 * δ * |t x|) =
        ∑' n : ℕ, ((3 * δ) ^ n / (n.factorial : ℝ)) * |t x| ^ (n + 3) := by
      rw [hexp, ← tsum_mul_left]
      congr 1; ext n; rw [mul_pow, pow_add]; ring
    rw [hmul, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (by
        simpa only [← mul_pow, pow_add] using (hsum.mul_left (|t x| ^ 3)).congr fun n ↦ by ring)]
    congr 1; ext n
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (abs_nonneg _),
      Real.eNorm_eq_ofReal_abs]
  simp_rw [hpt]
  have htsum_eq :
      ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal ((3 * δ) ^ n / (n.factorial : ℝ)) * ‖t x‖ₑ ^ (n + 3) ∂μ =
        ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal ((3 * δ) ^ n / (n.factorial : ℝ)) * ‖t x‖ₑ ^ (n + 3) ∂μ :=
    lintegral_tsum fun n ↦ aemeasurable_const.mul (ht_meas.eNorm.pow_const (n + 3))
  rw [htsum_eq]
  have hterm : ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal ((3 * δ) ^ n / (n.factorial : ℝ)) * ‖t x‖ₑ ^ (n + 3) ∂μ ≤
        ENNReal.ofReal (curlyC * traceOpNorm P ^ 3 * M ^ 3 *
          (aCoeff n * (3 * δ * curlyC * traceOpNorm P * M) ^ n)) := fun n ↦ by
    rw [lintegral_const_mul'' _ (ht_meas.eNorm.pow_const (n + 3)),
      lintegral_enorm_pow_eq_eLpNorm_pow ht_meas (Nat.succ_pos _)]
    have hn3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
    have hn2 : (2 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by linarith
    have hβ_le := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R hn2 u
    have hβ_pow : (eLpNorm t (ENNReal.ofReal ((n + 3 : ℕ) : ℝ)) μ) ^ (n + 3) ≤
        ENNReal.ofReal ((betaConst P ((n + 3 : ℕ) : ℝ) * M) ^ (n + 3)) := by
      calc
        (eLpNorm t (ENNReal.ofReal ((n + 3 : ℕ) : ℝ)) μ) ^ (n + 3)
            ≤ (ENNReal.ofReal (betaConst P ((n + 3 : ℕ) : ℝ) * ‖u‖)) ^ (n + 3) :=
              pow_le_pow_left' hβ_le (n + 3)
        _ = ENNReal.ofReal ((betaConst P ((n + 3 : ℕ) : ℝ) * ‖u‖) ^ (n + 3)) :=
              (ENNReal.ofReal_pow (mul_nonneg (betaConst_pos P hn2).le
                (norm_nonneg u)) (n + 3)).symm
        _ ≤ ENNReal.ofReal ((betaConst P ((n + 3 : ℕ) : ℝ) * M) ^ (n + 3)) := by
              refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by
                exact mul_nonneg (betaConst_pos P hn2).le (norm_nonneg u)) ?_ _)
              exact mul_le_mul_of_nonneg_left huM (betaConst_pos P hn2).le
    have hβ_rpow := betaConst_rpow_le_of_ge_three P hn3
    have hβ_nat : betaConst P ((n + 3 : ℕ) : ℝ) ^ (n + 3) ≤
        curlyC ^ (n + 1) * ((n + 3 : ℝ) ^ (((n + 1 : ℝ) / 2))) * traceOpNorm P ^ (n + 3) := by
      have hcast : ((n + 3 : ℕ) : ℝ) = (n + 3 : ℝ) := by push_cast; rfl
      have hsub1 : ((n + 3 : ℕ) : ℝ) - 2 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      have hsub2 : (((n + 3 : ℕ) : ℝ) - 2) / 2 = (n + 1 : ℝ) / 2 := by push_cast; ring
      rw [Real.rpow_natCast, Real.rpow_natCast, hsub1, Real.rpow_natCast] at hβ_rpow
      have hmid : (((n + 3 : ℕ) : ℝ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) =
          (n + 3 : ℝ) ^ ((n + 1 : ℝ) / 2) := by push_cast; rfl
      rwa [hmid] at hβ_rpow
    have hreal : ((3 * δ) ^ n / (n.factorial : ℝ)) *
        (betaConst P ((n + 3 : ℕ) : ℝ) * M) ^ (n + 3) ≤
        curlyC * traceOpNorm P ^ 3 * M ^ 3 *
          (aCoeff n * (3 * δ * curlyC * traceOpNorm P * M) ^ n) := by
      rw [aCoeff_apply]
      have hC := curlyC_pos.le
      have hT := (traceOpNorm_pos P).le
      calc
        ((3 * δ) ^ n / (n.factorial : ℝ)) * (betaConst P ((n + 3 : ℕ) : ℝ) * M) ^ (n + 3)
            = ((3 * δ) ^ n / (n.factorial : ℝ)) *
                (betaConst P ((n + 3 : ℕ) : ℝ) ^ (n + 3) * M ^ (n + 3)) := by
              rw [mul_pow (betaConst P ((n + 3 : ℕ) : ℝ))]
        _ ≤ ((3 * δ) ^ n / (n.factorial : ℝ)) *
                ((curlyC ^ (n + 1) * (n + 3 : ℝ) ^ ((n + 1 : ℝ) / 2) * traceOpNorm P ^ (n + 3)) *
                  M ^ (n + 3)) := by
              gcongr
        _ = curlyC * traceOpNorm P ^ 3 * M ^ 3 *
              (((n + 3 : ℝ) ^ ((n + 1 : ℝ) / 2) / (n.factorial : ℝ)) *
                (3 * δ * curlyC * traceOpNorm P * M) ^ n) := by
              rw [pow_succ, pow_add, pow_add]
              simp only [mul_pow]
              ring
    calc
      ENNReal.ofReal ((3 * δ) ^ n / (n.factorial : ℝ)) *
          (eLpNorm t (ENNReal.ofReal ((n + 3 : ℕ) : ℝ)) μ) ^ (n + 3)
          ≤ ENNReal.ofReal ((3 * δ) ^ n / (n.factorial : ℝ)) *
              ENNReal.ofReal ((betaConst P ((n + 3 : ℕ) : ℝ) * M) ^ (n + 3)) := by gcongr
      _ = ENNReal.ofReal (((3 * δ) ^ n / (n.factorial : ℝ)) *
            (betaConst P ((n + 3 : ℕ) : ℝ) * M) ^ (n + 3)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (curlyC * traceOpNorm P ^ 3 * M ^ 3 *
            (aCoeff n * (3 * δ * curlyC * traceOpNorm P * M) ^ n)) :=
            ENNReal.ofReal_le_ofReal hreal
  refine (tsum_le_tsum hterm).trans ?_
  have hsumm : Summable (fun n : ℕ ↦
      curlyC * traceOpNorm P ^ 3 * M ^ 3 *
        (aCoeff n * (3 * δ * curlyC * traceOpNorm P * M) ^ n)) :=
    (summable_aCoeff_mul_pow _).mul_left _
  have hnn_term : ∀ n : ℕ, 0 ≤ curlyC * traceOpNorm P ^ 3 * M ^ 3 *
      (aCoeff n * (3 * δ * curlyC * traceOpNorm P * M) ^ n) := fun n ↦ by
    have hC := curlyC_pos.le; have hT := (traceOpNorm_pos P).le
    rw [aCoeff_apply]; positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsumm, tsum_mul_left]
  exact le_rfl

/-- `L³(Γ_R)` bound on `x ↦ |uPrev x| exp(δ |uPrev x|)` in `ℝ≥0∞`. -/
theorem eLpNorm_three_abs_mul_exp_dirichletTrace_le (P : BoundaryPartition)
    (D : RobinBoundaryData P) {uPrev : DirichletSpace P} {M : ℝ} (huM : ‖uPrev‖ ≤ M) :
    eLpNorm (fun x ↦ |(dirichletTraceL2L P uPrev : EuclideanSpace ℝ (Fin 2) → ℝ) x| *
        Real.exp (deltaParam D.α *
          |(dirichletTraceL2L P uPrev : EuclideanSpace ℝ (Fin 2) → ℝ) x|))
      (ENNReal.ofReal 3) (diskSurfaceMeasure.restrict P.Γ_R) ≤
      ENNReal.ofReal ((expTraceIntegralBound P D M) ^ ((1 : ℝ) / 3)) := by
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  set t : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P uPrev)
  set δ : ℝ := deltaParam D.α
  have hM0 : 0 ≤ M := (norm_nonneg uPrev).trans huM
  have hf_meas : AEStronglyMeasurable (fun x ↦ |t x| * Real.exp (δ * |t x|)) μ :=
    (show Continuous (fun r : ℝ ↦ |r| * Real.exp (δ * |r|)) by fun_prop).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _).restrict
  have h3_ne : ENNReal.ofReal 3 ≠ 0 := by norm_num
  rw [eLpNorm_eq_eLpNorm' h3_ne ENNReal.ofReal_ne_top hf_meas, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal (by norm_num)]
  have hpt : ∀ x, ‖|t x| * Real.exp (δ * |t x|)‖ₑ ^ (3 : ℝ) =
      ‖|t x| ^ 3 * Real.exp (3 * δ * |t x|)‖ₑ := fun x ↦ by
    rw [Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  simp_rw [hpt]
  calc
    (∫⁻ x, ‖|t x| ^ 3 * Real.exp (3 * δ * |t x|)‖ₑ ∂μ) ^ (1 / (3 : ℝ))
        ≤ (ENNReal.ofReal (expTraceIntegralBound P D M)) ^ (1 / (3 : ℝ)) :=
          ENNReal.rpow_le_rpow (lintegral_pow_three_mul_exp_dirichletTrace_le P D huM) (by norm_num)
    _ = ENNReal.ofReal ((expTraceIntegralBound P D M) ^ (1 / (3 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg (expTraceIntegralBound_nonneg P D hM0)
            (by norm_num : (0 : ℝ) ≤ 1 / 3)

/-- Continuity constant for the Robin boundary bilinear term at a previous iterate bound `M`. -/
def robinBilinearBound (P : BoundaryPartition) (D : RobinBoundaryData P) (M : ℝ) : ℝ :=
  2 * deltaParam D.α * ‖D.φ_R‖ *
    (betaConst P 2 ^ 2 +
      betaConst P 3 ^ 2 * deltaParam D.α * (expTraceIntegralBound P D M) ^ ((1 : ℝ) / 3))

/-- Evaluation formula for `robinBilinearBound`. -/
theorem robinBilinearBound_apply (P : BoundaryPartition) (D : RobinBoundaryData P) (M : ℝ) :
    robinBilinearBound P D M =
      2 * deltaParam D.α * ‖D.φ_R‖ *
        (betaConst P 2 ^ 2 +
          betaConst P 3 ^ 2 * deltaParam D.α * (expTraceIntegralBound P D M) ^ ((1 : ℝ) / 3)) := by
  rfl

/-- Nonnegativity of `robinBilinearBound`. -/
theorem robinBilinearBound_nonneg (P : BoundaryPartition) (D : RobinBoundaryData P)
    {M : ℝ} (hM : 0 ≤ M) : 0 ≤ robinBilinearBound P D M := by
  dsimp [robinBilinearBound]
  have hδ := (deltaParam_pos D.α).le
  have hφ := norm_nonneg D.φ_R
  have hβ2 := (betaConst_pos P (le_refl 2)).le
  have hβ3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
  have hI := expTraceIntegralBound_nonneg P D hM
  positivity

/-- Joint `ℝ≥0∞` integrability and norm bound for the Robin boundary kernel
`φ(x) f_α(uPrev(x)) u(x) v(x)` on `Γ_R`. -/
theorem lintegral_robin_kernel_le (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev u v : DirichletSpace P) :
    ∫⁻ x, ‖phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)‖ₑ
      ∂(diskSurfaceMeasure.restrict P.Γ_R) ≤
      ENNReal.ofReal (robinBilinearBound P D ‖uPrev‖ * ‖u‖ * ‖v‖) := by
  set μ := diskSurfaceMeasure.restrict P.Γ_R
  set δ := deltaParam D.α
  set tu : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P u)
  set tv : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P v)
  set tp : EuclideanSpace ℝ (Fin 2) → ℝ := ⇑(dirichletTraceL2L P uPrev)
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |tp x| * Real.exp (δ * |tp x|)
  have hδ0 : 0 ≤ δ := (deltaParam_pos D.α).le
  have htu : AEStronglyMeasurable tu μ := (Lp.aestronglyMeasurable _).restrict
  have htv : AEStronglyMeasurable tv μ := (Lp.aestronglyMeasurable _).restrict
  have hg : AEStronglyMeasurable g μ :=
    (show Continuous (fun r : ℝ ↦ |r| * Real.exp (δ * |r|)) by fun_prop).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _).restrict
  have hpt : ∀ x,
      ‖phiRVal P D x * expRobinFactor D.α (tp x) * tu x * tv x‖ₑ ≤
        ENNReal.ofReal (2 * δ * ‖D.φ_R‖) *
          (‖tu x‖ₑ * ‖tv x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ)) := fun x ↦ by
    have hP3 := expRobinFactor_le_bound D.hα0 D.hα1 (tp x)
    have hfpos := (expRobinFactor_pos D.hα0 D.hα1 (tp x)).le
    have hφ := abs_phiRVal_le_norm P D x
    have h1 : |phiRVal P D x * expRobinFactor D.α (tp x) * tu x * tv x| ≤
        (2 * δ * ‖D.φ_R‖) * (|tu x| * |tv x| + δ * (|g x| * |tu x| * |tv x|)) := by
      have hg_abs : |g x| = |tp x| * Real.exp (δ * |tp x|) := abs_of_nonneg (by positivity)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hfpos, hg_abs]
      calc
        |phiRVal P D x| * expRobinFactor D.α (tp x) * |tu x| * |tv x|
            ≤ ‖D.φ_R‖ * (2 * δ * (1 + δ * |tp x| * Real.exp (δ * |tp x|))) * |tu x| * |tv x| := by
              gcongr
        _ = (2 * δ * ‖D.φ_R‖) *
              (|tu x| * |tv x| + δ * (|tp x| * Real.exp (δ * |tp x|) * |tu x| * |tv x|)) := by ring
    rw [Real.eNorm_eq_ofReal_abs]
    calc
      ENNReal.ofReal |phiRVal P D x * expRobinFactor D.α (tp x) * tu x * tv x|
          ≤ ENNReal.ofReal ((2 * δ * ‖D.φ_R‖) *
              (|tu x| * |tv x| + δ * (|g x| * |tu x| * |tv x|))) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (2 * δ * ‖D.φ_R‖) *
            (‖tu x‖ₑ * ‖tv x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ)) := by
          simp only [Real.eNorm_eq_ofReal_abs]
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hδ0,
            ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            ENNReal.ofReal_mul (abs_nonneg _)]
  have h2 := lintegral_enorm_mul_two_le htu htv
  have h3 := lintegral_enorm_mul_three_le hg htu htv
  have hu2 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (le_refl 2) u
  have hv2 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (le_refl 2) v
  have hu3 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3) u
  have hv3 := eLpNorm_dirichletTrace_restrict_le_ofReal P P.Γ_R (by norm_num : (2 : ℝ) ≤ 3) v
  have hg3 := eLpNorm_three_abs_mul_exp_dirichletTrace_le P D (le_refl ‖uPrev‖)
  have hβ2 : 0 ≤ betaConst P 2 := (betaConst_pos P (le_refl 2)).le
  have hβ3 : 0 ≤ betaConst P 3 := (betaConst_pos P (by norm_num : (2 : ℝ) ≤ 3)).le
  have hI : 0 ≤ (expTraceIntegralBound P D ‖uPrev‖) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (expTraceIntegralBound_nonneg P D (norm_nonneg _)) _
  have hm2 : AEMeasurable (fun x ↦ ‖tu x‖ₑ * ‖tv x‖ₑ) μ := htu.eNorm.mul htv.eNorm
  have hm3 : AEMeasurable (fun x ↦ ‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ) μ :=
    (hg.eNorm.mul htu.eNorm).mul htv.eNorm
  have hlin :
      ∫⁻ x, ENNReal.ofReal (2 * δ * ‖D.φ_R‖) *
          (‖tu x‖ₑ * ‖tv x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ)) ∂μ =
        ENNReal.ofReal (2 * δ * ‖D.φ_R‖) *
          (∫⁻ x, ‖tu x‖ₑ * ‖tv x‖ₑ ∂μ +
            ENNReal.ofReal δ * ∫⁻ x, ‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ ∂μ) := by
    have hsum_m : AEMeasurable
        (fun x ↦ ‖tu x‖ₑ * ‖tv x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ)) μ :=
      hm2.add (hm3.const_mul _)
    rw [lintegral_const_mul'' _ hsum_m, lintegral_add_left' hm2, lintegral_const_mul'' _ hm3]
  calc
    ∫⁻ x, ‖phiRVal P D x * expRobinFactor D.α (tp x) * tu x * tv x‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (2 * δ * ‖D.φ_R‖) *
            (‖tu x‖ₑ * ‖tv x‖ₑ + ENNReal.ofReal δ * (‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ)) ∂μ :=
          lintegral_mono hpt
    _ = ENNReal.ofReal (2 * δ * ‖D.φ_R‖) *
          (∫⁻ x, ‖tu x‖ₑ * ‖tv x‖ₑ ∂μ +
            ENNReal.ofReal δ * ∫⁻ x, ‖g x‖ₑ * ‖tu x‖ₑ * ‖tv x‖ₑ ∂μ) := hlin
    _ ≤ ENNReal.ofReal (2 * δ * ‖D.φ_R‖) *
          (ENNReal.ofReal (betaConst P 2 * ‖u‖) * ENNReal.ofReal (betaConst P 2 * ‖v‖) +
            ENNReal.ofReal δ *
              (ENNReal.ofReal ((expTraceIntegralBound P D ‖uPrev‖) ^ ((1 : ℝ) / 3)) *
                ENNReal.ofReal (betaConst P 3 * ‖u‖) * ENNReal.ofReal (betaConst P 3 * ‖v‖))) := by
          gcongr
          · exact h2.trans (mul_le_mul' hu2 hv2)
          · exact h3.trans (mul_le_mul' (mul_le_mul' hg3 hu3) hv3)
    _ = ENNReal.ofReal (robinBilinearBound P D ‖uPrev‖ * ‖u‖ * ‖v‖) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [robinBilinearBound, δ]; ring

/-- Integrability of the Robin boundary kernel `φ(x) f_α(uPrev(x)) u(x) v(x)` on `Γ_R` for all
`uPrev, u, v ∈ V`. -/
theorem integrable_robin_kernel (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev u v : DirichletSpace P) :
    Integrable (fun x ↦ phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x))
      (diskSurfaceMeasure.restrict P.Γ_R) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x))
      (diskSurfaceMeasure.restrict P.Γ_R) :=
    (((measurable_phiRVal P D).aestronglyMeasurable.mul
      ((continuous_expRobinFactor D.α).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _).restrict)).mul
      (Lp.aestronglyMeasurable _).restrict).mul (Lp.aestronglyMeasurable _).restrict
  exact ⟨hmeas, (lintegral_robin_kernel_le P D uPrev u v).trans_lt ENNReal.ofReal_lt_top⟩

/-- Pointwise integral bound for the Robin boundary kernel on `Γ_R`. -/
theorem abs_integral_robin_kernel_le (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev u v : DirichletSpace P) :
    |∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
      ∂(diskSurfaceMeasure.restrict P.Γ_R)| ≤
      robinBilinearBound P D ‖uPrev‖ * ‖u‖ * ‖v‖ := by
  have hnn : 0 ≤ robinBilinearBound P D ‖uPrev‖ * ‖u‖ * ‖v‖ :=
    mul_nonneg (mul_nonneg (robinBilinearBound_nonneg P D (norm_nonneg _)) (norm_nonneg _))
      (norm_nonneg _)
  have hint := integrable_robin_kernel P D uPrev u v
  have h1 : |∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
      (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
      ∂(diskSurfaceMeasure.restrict P.Γ_R)| ≤
      ∫ x, ‖phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)‖
        ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
  have h2 : ∫ x, ‖phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
      (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)‖
      ∂(diskSurfaceMeasure.restrict P.Γ_R) =
      (∫⁻ x, ‖phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
        (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)‖ₑ
        ∂(diskSurfaceMeasure.restrict P.Γ_R)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      hint.norm.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  exact h1.trans (h2.le.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_robin_kernel_le P D uPrev u v)).trans_eq (ENNReal.toReal_ofReal hnn)))

/-- The continuous bilinear form
`B_{α,k}(u, v) = ⟪u, v⟫_V + ∫_{Γ_R} φ(x) f_α(uPrev(x)) u(x) v(x) dσ`
associated with the linearized problem `(\tilde{S}_k)` (Section 3). -/
def robinBilinearForm (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev : DirichletSpace P) :
    DirichletSpace P →L[ℝ] DirichletSpace P →L[ℝ] ℝ :=
  let C : ℝ := 1 + robinBilinearBound P D ‖uPrev‖
  have hC0 : 0 ≤ C := by linarith [robinBilinearBound_nonneg P D (norm_nonneg uPrev)]
  let B : LinearMap.BilinForm ℝ (DirichletSpace P) :=
    LinearMap.mk₂ ℝ
      (fun u v ↦ ⟪u, v⟫_ℝ +
        ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
          (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
          ∂(diskSurfaceMeasure.restrict P.Γ_R))
      (fun u₁ u₂ v ↦ by
        rw [inner_add_left]
        have hadd := Lp.coeFn_add (dirichletTraceL2L P u₁) (dirichletTraceL2L P u₂)
        rw [← map_add] at hadd
        have hcongr :
            ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
              (dirichletTraceL2L P (u₁ + u₂) x) * (dirichletTraceL2L P v x)
              ∂(diskSurfaceMeasure.restrict P.Γ_R) =
            ∫ x, (phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
                (dirichletTraceL2L P u₁ x) * (dirichletTraceL2L P v x) +
              phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
                (dirichletTraceL2L P u₂ x) * (dirichletTraceL2L P v x))
              ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hadd] with x hx
          rw [hx, Pi.add_apply]; ring
        rw [hcongr, integral_add (integrable_robin_kernel P D uPrev u₁ v)
          (integrable_robin_kernel P D uPrev u₂ v)]
        ring)
      (fun c u v ↦ by
        rw [real_inner_smul_left, smul_eq_mul]
        have hsmul := Lp.coeFn_smul c (dirichletTraceL2L P u)
        rw [← map_smul] at hsmul
        have hcongr :
            ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
              (dirichletTraceL2L P (c • u) x) * (dirichletTraceL2L P v x)
              ∂(diskSurfaceMeasure.restrict P.Γ_R) =
            ∫ x, c * (phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
              (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x))
              ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hsmul] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [hcongr, integral_const_mul]; ring)
      (fun u v₁ v₂ ↦ by
        rw [inner_add_right]
        have hadd := Lp.coeFn_add (dirichletTraceL2L P v₁) (dirichletTraceL2L P v₂)
        rw [← map_add] at hadd
        have hcongr :
            ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
              (dirichletTraceL2L P u x) * (dirichletTraceL2L P (v₁ + v₂) x)
              ∂(diskSurfaceMeasure.restrict P.Γ_R) =
            ∫ x, (phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
                (dirichletTraceL2L P u x) * (dirichletTraceL2L P v₁ x) +
              phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
                (dirichletTraceL2L P u x) * (dirichletTraceL2L P v₂ x))
              ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hadd] with x hx
          rw [hx, Pi.add_apply]; ring
        rw [hcongr, integral_add (integrable_robin_kernel P D uPrev u v₁)
          (integrable_robin_kernel P D uPrev u v₂)]
        ring)
      (fun c u v ↦ by
        rw [real_inner_smul_right, smul_eq_mul]
        have hsmul := Lp.coeFn_smul c (dirichletTraceL2L P v)
        rw [← map_smul] at hsmul
        have hcongr :
            ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
              (dirichletTraceL2L P u x) * (dirichletTraceL2L P (c • v) x)
              ∂(diskSurfaceMeasure.restrict P.Γ_R) =
            ∫ x, c * (phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
              (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x))
              ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hsmul] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [hcongr, integral_const_mul]; ring)
  B.mkContinuous₂ C fun u v ↦ by
    rw [Real.norm_eq_abs]
    have hinner := abs_real_inner_le_norm u v
    have hker := abs_integral_robin_kernel_le P D uPrev u v
    change |⟪u, v⟫_ℝ + _| ≤ C * ‖u‖ * ‖v‖
    calc
      |⟪u, v⟫_ℝ + ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
          (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
          ∂(diskSurfaceMeasure.restrict P.Γ_R)|
          ≤ |⟪u, v⟫_ℝ| + |∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
              (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
              ∂(diskSurfaceMeasure.restrict P.Γ_R)| := abs_add_le _ _
      _ ≤ ‖u‖ * ‖v‖ + robinBilinearBound P D ‖uPrev‖ * ‖u‖ * ‖v‖ := add_le_add hinner hker
      _ = C * ‖u‖ * ‖v‖ := by dsimp [C]; ring

/-- Evaluation formula for `robinBilinearForm`. -/
@[simp]
theorem robinBilinearForm_apply (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev u v : DirichletSpace P) :
    robinBilinearForm P D uPrev u v =
      ⟪u, v⟫_ℝ +
        ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
          (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
          ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
  simp [robinBilinearForm]

/-- Coercivity `‖u‖² ≤ B_{α,k}(u, u)` whenever `φ ≥ 0` on `closure Γ_R`. -/
theorem norm_sq_le_robinBilinearForm_self (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev : DirichletSpace P) (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y)
    (u : DirichletSpace P) :
    ‖u‖ ^ 2 ≤ robinBilinearForm P D uPrev u u := by
  rw [robinBilinearForm_apply, real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
      (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x)
      ∂(diskSurfaceMeasure.restrict P.Γ_R) := by
    refine integral_nonneg fun x ↦ ?_
    have h1 := phiRVal_nonneg_of P D hφ x
    have h2 := (expRobinFactor_pos D.hα0 D.hα1 (dirichletTraceL2L P uPrev x)).le
    have h3 : 0 ≤ (dirichletTraceL2L P u x) * (dirichletTraceL2L P u x) := mul_self_nonneg _
    rw [mul_assoc (phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x))]
    exact mul_nonneg (mul_nonneg h1 h2) h3
  linarith

/-- Lax–Milgram coercivity `IsCoercive (robinBilinearForm P D uPrev)` with coercivity constant `1`.
-/
theorem isCoercive_robinBilinearForm (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev : DirichletSpace P) (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) :
    IsCoercive (robinBilinearForm P D uPrev) := by
  refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
  rw [one_mul, ← sq]
  exact norm_sq_le_robinBilinearForm_self P D uPrev hφ u

/-! ### Part 3: Linearized Problems `(S_k)`, Lemma 3.1, and Proposition 3.1 -/

/-- Variational formulation `(\tilde{S}_k)` of the linearized Robin problem with previous iterate
`uPrev`: `B_{α,k}(u, v) = L(v)` for all `v ∈ V` (Section 3). -/
def IsWeakSolutionSk (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev u : DirichletSpace P) : Prop :=
  ∀ v : DirichletSpace P, robinBilinearForm P D uPrev u v = rhsFunctional P D v

/-- Unapplied definitional equation for `IsWeakSolutionSk`. -/
theorem isWeakSolutionSk_def :
    IsWeakSolutionSk = fun P D uPrev u ↦
      ∀ v : DirichletSpace P, robinBilinearForm P D uPrev u v = rhsFunctional P D v := by rfl

/-- Explicit integral characterization of `IsWeakSolutionSk`. -/
theorem isWeakSolutionSk_iff (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev u : DirichletSpace P) :
    IsWeakSolutionSk P D uPrev u ↔
      ∀ v : DirichletSpace P,
        ⟪u, v⟫_ℝ +
          ∫ x, phiRVal P D x * expRobinFactor D.α (dirichletTraceL2L P uPrev x) *
            (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
            ∂(diskSurfaceMeasure.restrict P.Γ_R) = rhsFunctional P D v := by
  rw [isWeakSolutionSk_def]
  simp only [robinBilinearForm_apply]

/-- A priori `M_0` energy bound for any solution `u` of `(\tilde{S}_k)` (Section 3). -/
theorem norm_le_constantM0_of_isWeakSolutionSk (P : BoundaryPartition) (D : RobinBoundaryData P)
    {uPrev u : DirichletSpace P} (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y)
    (hsol : IsWeakSolutionSk P D uPrev u) : ‖u‖ ≤ constantM0 P D := by
  have hcoerc := norm_sq_le_robinBilinearForm_self P D uPrev hφ u
  rw [hsol u] at hcoerc
  have hrhs : rhsFunctional P D u ≤ constantM0 P D * ‖u‖ :=
    (le_abs_self _).trans (abs_rhsFunctional_le P D u)
  have hsq : ‖u‖ ^ 2 ≤ constantM0 P D * ‖u‖ := hcoerc.trans hrhs
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; exact (constantM0_pos P D).le
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    nlinarith

/-- Well-posedness of a single linearized step `(\tilde{S}_k)` via the Lax–Milgram theorem. -/
theorem existsUnique_isWeakSolutionSk (P : BoundaryPartition) (D : RobinBoundaryData P)
    (uPrev : DirichletSpace P) (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) :
    ∃! u : DirichletSpace P, IsWeakSolutionSk P D uPrev u :=
  (isCoercive_robinBilinearForm P D uPrev hφ).existsUnique_forall_eq (rhsFunctional P D)

/-- Iterative approximation sequence `(u_k)_{k ∈ ℕ}` with `u_0 = 0` and `u_{k+1}` the unique
Lax–Milgram solution of `(\tilde{S}_{k+1})` (Section 3). -/
def approxSeq (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) : ℕ → DirichletSpace P
  | 0 => 0
  | k + 1 =>
    (isCoercive_robinBilinearForm P D (approxSeq P D hφ k) hφ).solutionOfFunctional
      (rhsFunctional P D)

/-- Initial iterate `u_0 = 0`. -/
@[simp]
theorem approxSeq_zero (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) : approxSeq P D hφ 0 = 0 := by rfl

/-- Proposition 3.1 (`th:ex_k`), existence part: for every `k : ℕ`, `u_{k+1}` solves
`(\tilde{S}_{k+1})`. -/
theorem approxSeq_isWeakSolutionSk (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) (k : ℕ) :
    IsWeakSolutionSk P D (approxSeq P D hφ k) (approxSeq P D hφ (k + 1)) := fun v ↦
  (isCoercive_robinBilinearForm P D (approxSeq P D hφ k) hφ).apply_solutionOfFunctional_eq
    (rhsFunctional P D) v

/-- Proposition 3.1 (`th:ex_k`), uniqueness part: `u_{k+1}` is the unique solution of
`(\tilde{S}_{k+1})`. -/
theorem approxSeq_eq_of_isWeakSolutionSk (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) (k : ℕ) {u : DirichletSpace P}
    (hu : IsWeakSolutionSk P D (approxSeq P D hφ k) u) :
    u = approxSeq P D hφ (k + 1) :=
  (isCoercive_robinBilinearForm P D (approxSeq P D hφ k) hφ).eq_solutionOfFunctional hu

/-- Proposition 3.1 (`th:ex_k`), uniform bound: `‖u_k‖_V ≤ M_0` for all `k ∈ ℕ`. -/
theorem approxSeq_norm_le (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) :
    ∀ k : ℕ, ‖approxSeq P D hφ k‖ ≤ constantM0 P D
  | 0 => by rw [approxSeq_zero, norm_zero]; exact (constantM0_pos P D).le
  | k + 1 =>
    norm_le_constantM0_of_isWeakSolutionSk P D hφ (approxSeq_isWeakSolutionSk P D hφ k)

/-- Lemma 3.1 (`th:ex_0`): for `k = 1` (with `u_0 = 0`, where `f_α(0) = 1`), the linear Robin
problem `(S_1)` admits a unique solution `u_1 ∈ V`, and `‖u_1‖_V ≤ M_0`. -/
theorem existsUnique_approx_one (P : BoundaryPartition) (D : RobinBoundaryData P)
    (hφ : ∀ y : closure P.Γ_R, 0 ≤ D.φ_R y) :
    (∃! u : DirichletSpace P,
      ∀ v : DirichletSpace P,
        ⟪u, v⟫_ℝ +
          ∫ x, phiRVal P D x * (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
            ∂(diskSurfaceMeasure.restrict P.Γ_R) = rhsFunctional P D v) ∧
      ‖approxSeq P D hφ 1‖ ≤ constantM0 P D := by
  have heq_S1 : ∀ u v : DirichletSpace P,
      robinBilinearForm P D 0 u v =
        ⟪u, v⟫_ℝ +
          ∫ x, phiRVal P D x * (dirichletTraceL2L P u x) * (dirichletTraceL2L P v x)
            ∂(diskSurfaceMeasure.restrict P.Γ_R) := fun u v ↦ by
    rw [robinBilinearForm_apply]
    congr 1
    refine integral_congr_ae ?_
    have h0 : (dirichletTraceL2L P 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure] 0 := by
      rw [map_zero]; exact Lp.coeFn_zero ℝ 2 diskSurfaceMeasure
    filter_upwards [ae_restrict_of_ae h0] with x hx
    rw [hx, Pi.zero_apply, expRobinFactor_zero, mul_one]
  refine ⟨?_, approxSeq_norm_le P D hφ 1⟩
  obtain ⟨u₁, hu₁, huniq⟩ := existsUnique_isWeakSolutionSk P D 0 hφ
  refine ⟨u₁, fun v ↦ by rw [← heq_S1]; exact hu₁ v, fun u hu ↦ huniq u fun v ↦ by
    rw [heq_S1]; exact hu v⟩

end Papers.arxiv_2603_00339

end
