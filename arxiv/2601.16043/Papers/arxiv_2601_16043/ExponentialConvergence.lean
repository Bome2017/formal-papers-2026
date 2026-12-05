module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A Second-Order Dynamical
   System for Solving Generalized Inverse Mixed Variational Inequality problems",
   arXiv:2601.16043, https://arxiv.org/abs/2601.16043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16043.ExistenceUniqueness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Global Exponential Convergence of the Second-Order Dynamical System

Formalization of Section 4 of Nam Van Tran, *"A Second-Order Dynamical
System for Solving Generalized Inverse Mixed Variational Inequality problems"* (`arXiv:2601.16043`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Global exponential decay (`isStrongGlobalSol_exponential_decay`) and convergence
  (`isStrongGlobalSol_tendsto`) of strong global solutions `(w, v)` of `\eqref{pt12}` to the
  unique GIMVIP solution `w*` via a time-weighted Lyapunov functional, covering all three damping
  regimes `κ₀ = 2`, `1 < κ₀ < 2`, and `κ₀ > 2`.
- Combined global well-posedness and exponential convergence
  (`existsUnique_isStrongGlobalSol_exponential_convergence`).
- Explicit constant-schedule existence witness (`exists_constant_schedule_valid`, Remark 4.2).

## Source correspondence & formalization notes

- Section 4 (`hoitumu`): Theorem 4.1 and Remark 4.2.
- Formalization notes: Theorem 4.1 requires the repaired modulus `aCorr` (with `β^2` in place of
  `β`), global (`Set.univ`) operator hypotheses on `H`, and `ρ(t)` in place of the symbol `μ(t)`
  in schedule condition (ii).
-/

public section

namespace Papers.arxiv_2601_16043

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

section ScheduleConditions

/-- Time-varying schedule admissibility conditions (i)–(iii) of Theorem 4.1 for locally
absolutely continuous functions `κ, ρ : ℝ → ℝ` on `[0, ∞)` with lower bound `1 < κ₀`. -/
@[expose] def IsAdmissibleSchedule (a a₁ κ₀ : ℝ) (κ ρ : ℝ → ℝ) : Prop :=
  1 < κ₀ ∧
  (∀ c > 0, AbsolutelyContinuousOnInterval κ 0 c) ∧
  (∀ c > 0, AbsolutelyContinuousOnInterval ρ 0 c) ∧
  (∀ t ≥ 0, κ₀ ≤ κ t ∧ κ t ≤ a ^ 2 * a₁ * ρ t + 1) ∧
  (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), deriv κ t ≤ 0) ∧
  (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), deriv (fun s ↦ κ s / ρ s) t ≤ 0) ∧
  (∀ t ≥ 0, 0 ≤ (κ t) ^ 2 - κ t - 2 * ρ t / a₁)

/-- Definitional unfolding of `IsAdmissibleSchedule`. -/
theorem isAdmissibleSchedule_def (a a₁ κ₀ : ℝ) (κ ρ : ℝ → ℝ) :
    IsAdmissibleSchedule a a₁ κ₀ κ ρ =
      (1 < κ₀ ∧
        (∀ c > 0, AbsolutelyContinuousOnInterval κ 0 c) ∧
        (∀ c > 0, AbsolutelyContinuousOnInterval ρ 0 c) ∧
        (∀ t ≥ 0, κ₀ ≤ κ t ∧ κ t ≤ a ^ 2 * a₁ * ρ t + 1) ∧
        (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), deriv κ t ≤ 0) ∧
        (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), deriv (fun s ↦ κ s / ρ s) t ≤ 0) ∧
        (∀ t ≥ 0, 0 ≤ (κ t) ^ 2 - κ t - 2 * ρ t / a₁)) := rfl

/-- Equivalence characterizing `IsAdmissibleSchedule`. -/
@[simp, grind =]
theorem isAdmissibleSchedule_iff {a a₁ κ₀ : ℝ} {κ ρ : ℝ → ℝ} :
    IsAdmissibleSchedule a a₁ κ₀ κ ρ ↔
      1 < κ₀ ∧
      (∀ c > 0, AbsolutelyContinuousOnInterval κ 0 c) ∧
      (∀ c > 0, AbsolutelyContinuousOnInterval ρ 0 c) ∧
      (∀ t ≥ 0, κ₀ ≤ κ t ∧ κ t ≤ a ^ 2 * a₁ * ρ t + 1) ∧
      (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), deriv κ t ≤ 0) ∧
      (∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), deriv (fun s ↦ κ s / ρ s) t ≤ 0) ∧
      (∀ t ≥ 0, 0 ≤ (κ t) ^ 2 - κ t - 2 * ρ t / a₁) := Iff.rfl

/-- Any admissible schedule `(κ, ρ)` (`a > 0`, `a₁ > 0`) has a uniform positive lower bound
`0 < (κ₀ - 1) / (a ^ 2 * a₁) ≤ ρ t` for all `t ≥ 0` and is locally integrable and nonnegative. -/
theorem IsAdmissibleSchedule.rho_pos_and_locallyIntegrable {a a₁ κ₀ : ℝ} {κ ρ : ℝ → ℝ}
    (ha : 0 < a) (ha₁ : 0 < a₁) (hsched : IsAdmissibleSchedule a a₁ κ₀ κ ρ) :
    (∀ t ≥ 0, (κ₀ - 1) / (a ^ 2 * a₁) ≤ ρ t) ∧
      IsLocallyIntegrableNonneg κ ∧ IsLocallyIntegrableNonneg ρ := by
  obtain ⟨hκ₀, hκ_ac, hρ_ac, hbound, -, -, -⟩ := hsched
  have haa₁ : 0 < a ^ 2 * a₁ := by positivity
  have hρ_lb : ∀ t ≥ 0, (κ₀ - 1) / (a ^ 2 * a₁) ≤ ρ t := by
    intro t ht
    rw [div_le_iff₀ haa₁]
    have := (hbound t ht).1; have := (hbound t ht).2; linarith
  refine ⟨hρ_lb, ⟨fun t ht ↦ by linarith [(hbound t ht).1], fun c hc ↦ ?_⟩,
    ⟨fun t ht ↦ le_trans (div_nonneg (by linarith) haa₁.le) (hρ_lb t ht), fun c hc ↦ ?_⟩⟩
  · exact (uIcc_of_le hc.le ▸ (hκ_ac c hc).continuousOn).integrableOn_Icc
  · exact (uIcc_of_le hc.le ▸ (hρ_ac c hc).continuousOn).integrableOn_Icc

/-- Explicit constant-schedule existence witness (Remark 4.2): for any `a > 0` and `a₁ > 0`,
constant functions `κ(t) = κ₀` and `ρ(t) = (κ₀ - 1) / (a ^ 2 * a₁)` with
`κ₀ = max 2 (2 / (a ^ 2 * a₁ ^ 2) + 1)` satisfy all conditions of `IsAdmissibleSchedule`. -/
theorem exists_constant_schedule_valid {a a₁ : ℝ} (ha : 0 < a) (ha₁ : 0 < a₁) :
    ∃ (κ₀ : ℝ) (κ ρ : ℝ → ℝ), IsAdmissibleSchedule a a₁ κ₀ κ ρ := by
  let κ₀ : ℝ := max 2 (2 / (a ^ 2 * a₁ ^ 2) + 1)
  have hκ₀_gt1 : 1 < κ₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hκ₀_gt2 : 2 / (a ^ 2 * a₁ ^ 2) < κ₀ :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have haa₁ : 0 < a ^ 2 * a₁ := by positivity
  let ρ₀ : ℝ := (κ₀ - 1) / (a ^ 2 * a₁)
  refine ⟨κ₀, fun _ ↦ κ₀, fun _ ↦ ρ₀, hκ₀_gt1,
    fun _ _ ↦ (LipschitzWith.const κ₀).lipschitzOnWith.absolutelyContinuousOnInterval,
    fun _ _ ↦ (LipschitzWith.const ρ₀).lipschitzOnWith.absolutelyContinuousOnInterval,
    fun _ _ ↦ ⟨le_rfl, ?_⟩,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp [deriv_const],
    fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp [deriv_const],
    fun _ _ ↦ ?_⟩
  · dsimp only [ρ₀]; rw [mul_div_cancel₀ _ haa₁.ne']; linarith
  · have h1 : 2 * ρ₀ / a₁ = 2 * (κ₀ - 1) / (a ^ 2 * a₁ ^ 2) := by
      dsimp only [ρ₀]; field_simp [ha.ne', ha₁.ne']
    rw [h1]
    have h2 : 2 / (a ^ 2 * a₁ ^ 2) * (κ₀ - 1) ≤ κ₀ * (κ₀ - 1) :=
      mul_le_mul_of_nonneg_right hκ₀_gt2.le (by linarith)
    have h3 : 2 * (κ₀ - 1) / (a ^ 2 * a₁ ^ 2) = 2 / (a ^ 2 * a₁ ^ 2) * (κ₀ - 1) := by ring
    linarith

end ScheduleConditions

section ExponentialConvergenceProof

private lemma lipschitzWith_clampedInv {r : ℝ} (hr : 0 < r) :
    LipschitzWith (Real.toNNReal (r⁻¹ ^ 2)) (fun x : ℝ ↦ if r ≤ x then x⁻¹ else r⁻¹) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (sq_nonneg _), Real.dist_eq, Real.dist_eq]
  let x' : ℝ := max x r
  let y' : ℝ := max y r
  have hx' : r ≤ x' := le_max_right x r
  have hy' : r ≤ y' := le_max_right y r
  have hx_eq : (if r ≤ x then x⁻¹ else r⁻¹) = x'⁻¹ := by
    by_cases h : r ≤ x <;> simp [x', h, le_of_not_ge]
  have hy_eq : (if r ≤ y then y⁻¹ else r⁻¹) = y'⁻¹ := by
    by_cases h : r ≤ y <;> simp [y', h, le_of_not_ge]
  rw [hx_eq, hy_eq]
  have hxy_pos : 0 < x' * y' := mul_pos (hr.trans_le hx') (hr.trans_le hy')
  have hdiff : x'⁻¹ - y'⁻¹ = (y' - x') / (x' * y') := by
    field_simp [(hr.trans_le hx').ne', (hr.trans_le hy').ne']
  rw [hdiff, abs_div, abs_of_pos hxy_pos, abs_sub_comm]
  have hmax_le : |x' - y'| ≤ |x - y| := abs_max_sub_max_le_abs x y r
  have hsq : r ^ 2 ≤ x' * y' := by nlinarith
  calc |x' - y'| / (x' * y')
      ≤ |x - y| / (x' * y') := div_le_div_of_nonneg_right hmax_le hxy_pos.le
    _ ≤ |x - y| / r ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hr) hsq
    _ = r⁻¹ ^ 2 * |x - y| := by field_simp [hr.ne']

private lemma linear_le_two_mul_exp_half (t : ℝ) : t ≤ 2 * Real.exp (t / 2) := by
  linarith [Real.add_one_le_exp (t / 2)]

private lemma exp_weighted_gronwall_bound {Ξ dΞ : ℝ → ℝ} {κ₀ b : ℝ}
    (hκ₀ : 1 < κ₀) (hb : 0 < b) (hΞ0 : 0 ≤ Ξ 0)
    (hΞ_ac : ∀ c > 0, AbsolutelyContinuousOnInterval Ξ 0 c)
    (hΞ_deriv : ∀ t > 0, HasDerivAt Ξ (dΞ t) t)
    (hdΞ_bound : ∀ t ≥ 0, dΞ t + (κ₀ - 1) * Ξ t ≤ b * Real.exp (-t)) :
    ∃ M > 0, ∃ δ > 0, ∀ t ≥ 0, Ξ t ≤ M * Real.exp (-2 * δ * t) := by
  let G : ℝ → ℝ := fun t ↦ Real.exp ((κ₀ - 1) * t) * Ξ t
  have hG_ac : ∀ c > 0, AbsolutelyContinuousOnInterval G 0 c := by
    intro c hc
    have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp ((κ₀ - 1) * s)) 0 c :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
        (φ := fun s ↦ Real.exp ((κ₀ - 1) * s))
        fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    exact hexp_ac.mul (hΞ_ac c hc)
  have hG_deriv : ∀ t > 0, HasDerivAt G
      (Real.exp ((κ₀ - 1) * t) * (dΞ t + (κ₀ - 1) * Ξ t)) t := by
    intro t ht
    have hexp_at : HasDerivAt (fun s ↦ Real.exp ((κ₀ - 1) * s))
        (Real.exp ((κ₀ - 1) * t) * (κ₀ - 1)) t := by
      have h1 := ((hasDerivAt_id t).const_mul (κ₀ - 1)).exp
      refine h1.congr_deriv ?_; simp [mul_comm]
    refine (hexp_at.mul (hΞ_deriv t ht)).congr_deriv ?_; ring
  have hG_bound : ∀ t ≥ 0, G t ≤ G 0 + ∫ s in (0 : ℝ)..t, b * Real.exp ((κ₀ - 2) * s) := by
    intro t ht
    set c : ℝ := t + 1
    have hc : 0 < c := by dsimp only [c]; linarith
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 c := by
      rw [uIcc_of_le ht, uIcc_of_le hc.le]
      exact Set.Icc_subset_Icc_right (by dsimp only [c]; linarith)
    have hint : G t - G 0 = ∫ s in (0 : ℝ)..t, deriv G s :=
      (AbsolutelyContinuousOnInterval.integral_deriv_eq_sub ((hG_ac c hc).mono hsub)).symm
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hae_le : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), deriv G s ≤ b * Real.exp ((κ₀ - 2) * s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0] with s hs hs0
      rw [(hG_deriv s (hs.1.lt_of_ne' hs0)).deriv]
      have h1 := mul_le_mul_of_nonneg_left (hdΞ_bound s hs.1)
        (Real.exp_nonneg ((κ₀ - 1) * s))
      have hexp_mul : Real.exp ((κ₀ - 1) * s) * (b * Real.exp (-s)) =
          b * Real.exp ((κ₀ - 2) * s) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rwa [hexp_mul] at h1
    have hrhs_int : IntervalIntegrable (fun s ↦ b * Real.exp ((κ₀ - 2) * s)) volume 0 t :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
    have hmono := intervalIntegral.integral_mono_ae_restrict ht
      (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv ((hG_ac c hc).mono hsub))
      hrhs_int hae_le
    linarith
  have hG0 : G 0 = Ξ 0 := by simp [G]
  rcases lt_trichotomy κ₀ 2 with hlt | rfl | hgt
  · set r : ℝ := 2 - κ₀
    have hr : 0 < r := by dsimp only [r]; linarith
    refine ⟨b / r + Ξ 0 + 1, by linarith [div_pos hb hr, hΞ0], (κ₀ - 1) / 2, by linarith,
      fun t ht ↦ ?_⟩
    have hantideriv : ∫ s in (0 : ℝ)..t, b * Real.exp ((κ₀ - 2) * s) =
        (b / (κ₀ - 2)) * (Real.exp ((κ₀ - 2) * t) - 1) := by
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun u ↦ (b / (κ₀ - 2)) * Real.exp ((κ₀ - 2) * u))
            (b * Real.exp ((κ₀ - 2) * s)) s := by
        intro s _
        have h1 := (((hasDerivAt_id s).const_mul (κ₀ - 2)).exp).const_mul (b / (κ₀ - 2))
        refine h1.congr_deriv ?_
        have hne : κ₀ - 2 ≠ 0 := by linarith
        simp only [id_eq]; field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)]
      simp; ring
    have hGt := hG_bound t ht
    rw [hG0, hantideriv] at hGt
    have hfrac : (b / (κ₀ - 2)) * (Real.exp ((κ₀ - 2) * t) - 1) ≤ b / r := by
      have h1 : (b / (κ₀ - 2)) * (Real.exp ((κ₀ - 2) * t) - 1) =
          (b / r) * (1 - Real.exp (-r * t)) := by
        have hne1 : κ₀ - 2 ≠ 0 := by linarith
        have hne2 : r ≠ 0 := hr.ne'
        have heq : (κ₀ - 2) * t = -r * t := by dsimp only [r]; ring
        rw [heq]; field_simp [hne1, hne2]; ring
      rw [h1]
      nlinarith [Real.exp_pos (-r * t), div_pos hb hr]
    have hGt_le : G t ≤ b / r + Ξ 0 + 1 := by linarith [hGt, hfrac, hΞ0]
    have hmul := mul_le_mul_of_nonneg_left hGt_le (Real.exp_nonneg (-(κ₀ - 1) * t))
    have hcancel : Real.exp (-(κ₀ - 1) * t) * G t = Ξ t := by
      dsimp only [G]; rw [← mul_assoc, ← Real.exp_add]
      have : -(κ₀ - 1) * t + (κ₀ - 1) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hexp_eq : Real.exp (-(κ₀ - 1) * t) * (b / r + Ξ 0 + 1) =
        (b / r + Ξ 0 + 1) * Real.exp (-2 * ((κ₀ - 1) / 2) * t) := by
      rw [mul_comm]; congr 2; ring
    exact hmul.trans_eq hexp_eq
  · refine ⟨2 * b + Ξ 0 + 1, by linarith [hb, hΞ0], 1 / 4, by norm_num, fun t ht ↦ ?_⟩
    have hGt := hG_bound t ht
    have hint : ∫ s in (0 : ℝ)..t, b * Real.exp (((2 : ℝ) - 2) * s) = b * t := by
      simp [intervalIntegral.integral_const, mul_comm]
    rw [hG0, hint] at hGt
    have ht_exp := linear_le_two_mul_exp_half t
    have hmul := mul_le_mul_of_nonneg_left hGt (Real.exp_nonneg (-((2 : ℝ) - 1) * t))
    have hcancel : Real.exp (-((2 : ℝ) - 1) * t) * G t = Ξ t := by
      dsimp only [G]; rw [← mul_assoc, ← Real.exp_add]
      have : -((2 : ℝ) - 1) * t + ((2 : ℝ) - 1) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    calc Ξ t ≤ Real.exp (-((2 : ℝ) - 1) * t) * (Ξ 0 + b * t) := hmul
      _ ≤ Real.exp (-((2 : ℝ) - 1) * t) * (Ξ 0 + b * (2 * Real.exp (t / 2))) := by
          gcongr
      _ = Ξ 0 * Real.exp (-t) + 2 * b * (Real.exp (-t) * Real.exp (t / 2)) := by
          have : -((2 : ℝ) - 1) * t = -t := by ring
          rw [this]; ring
      _ = Ξ 0 * Real.exp (-t) + 2 * b * Real.exp (-(1 / 2) * t) := by
          rw [← Real.exp_add]; congr 3; ring
      _ ≤ (2 * b + Ξ 0 + 1) * Real.exp (-2 * (1 / 4) * t) := by
          have hexp_le : Real.exp (-t) ≤ Real.exp (-(1 / 2) * t) :=
            Real.exp_le_exp.mpr (by linarith)
          have heq : -2 * (1 / 4) * t = -(1 / 2) * t := by ring
          rw [heq]
          nlinarith [hΞ0, Real.exp_pos (-(1 / 2) * t)]
  · set r : ℝ := κ₀ - 2
    have hr : 0 < r := by dsimp only [r]; linarith
    refine ⟨b / r + Ξ 0 + 1, by linarith [div_pos hb hr, hΞ0], 1 / 2, by norm_num,
      fun t ht ↦ ?_⟩
    have hantideriv : ∫ s in (0 : ℝ)..t, b * Real.exp ((κ₀ - 2) * s) =
        (b / r) * (Real.exp (r * t) - 1) := by
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun u ↦ (b / r) * Real.exp (r * u))
            (b * Real.exp ((κ₀ - 2) * s)) s := by
        intro s _
        have h1 := (((hasDerivAt_id s).const_mul r).exp).const_mul (b / r)
        refine h1.congr_deriv ?_
        simp only [id_eq]; dsimp only [r]; field_simp [hr.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t)]
      simp; ring
    have hGt := hG_bound t ht
    rw [hG0, hantideriv] at hGt
    have hrhs_le : Ξ 0 + (b / r) * (Real.exp (r * t) - 1) ≤
        (b / r + Ξ 0 + 1) * Real.exp (r * t) := by
      have hexp_ge1 : 1 ≤ Real.exp (r * t) := Real.one_le_exp (mul_nonneg hr.le ht)
      nlinarith [div_pos hb hr, hΞ0]
    have hmul := mul_le_mul_of_nonneg_left (hGt.trans hrhs_le)
      (Real.exp_nonneg (-(κ₀ - 1) * t))
    have hcancel : Real.exp (-(κ₀ - 1) * t) * G t = Ξ t := by
      dsimp only [G]; rw [← mul_assoc, ← Real.exp_add]
      have : -(κ₀ - 1) * t + (κ₀ - 1) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hexp_prod : Real.exp (-(κ₀ - 1) * t) * ((b / r + Ξ 0 + 1) * Real.exp (r * t)) =
        (b / r + Ξ 0 + 1) * Real.exp (-2 * (1 / 2) * t) := by
      have hexp_arg : -(κ₀ - 1) * t + r * t = -2 * (1 / 2) * t := by dsimp only [r]; ring
      calc Real.exp (-(κ₀ - 1) * t) * ((b / r + Ξ 0 + 1) * Real.exp (r * t))
          = (b / r + Ξ 0 + 1) * (Real.exp (-(κ₀ - 1) * t) * Real.exp (r * t)) :=
            mul_left_comm _ _ _
        _ = (b / r + Ξ 0 + 1) * Real.exp (-(κ₀ - 1) * t + r * t) := by rw [← Real.exp_add]
        _ = (b / r + Ξ 0 + 1) * Real.exp (-2 * (1 / 2) * t) := by rw [hexp_arg]
    exact hmul.trans_eq hexp_prod

/-- Global exponential decay of any strong global solution `(w, v)` of `\eqref{pt12}` to the
unique GIMVIP solution `w*` under the assumptions of Theorem 4.1. -/
theorem isStrongGlobalSol_exponential_decay {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ}
    (hγ : 0 < γ) (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) {w_star : H} (hw_star : IsGIMVIPSol K T g f w_star)
    {κ₀ : ℝ} {κ ρ : ℝ → ℝ}
    (hsched : IsAdmissibleSchedule (aCorr lam α η β γ) (aOneCorr lam α η β γ) κ₀ κ ρ)
    {w₀ w₁ : H} {w v : ℝ → H} (hsol : IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v) :
    ∃ C > 0, ∃ δ > 0, ∀ t ≥ 0, ‖w t - w_star‖ ≤ C * Real.exp (-δ * t) := by
  by_cases hsub : Subsingleton H
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t _ ↦ ?_⟩
    rw [Subsingleton.elim (w t) w_star, sub_self, norm_zero]
    positivity
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  set a : ℝ := aCorr lam α η β γ
  set a₁ : ℝ := aOneCorr lam α η β γ
  obtain ⟨_, ha₁⟩ := two_mul_add_pos_of_aCorr_pos hγ hT_lip hT_sm hg_lip hTg ha
  obtain ⟨hρ_lb, _, _⟩ :=
    IsAdmissibleSchedule.rho_pos_and_locallyIntegrable (κ := κ) (ρ := ρ) ha ha₁ hsched
  obtain ⟨hκ₀, hκ_ac, hρ_ac, hbound, hdκ_nonpos, hdkr_nonpos, hcond3⟩ := hsched
  set ρ_min : ℝ := (κ₀ - 1) / (a ^ 2 * a₁)
  have hρ_min : 0 < ρ_min := by dsimp only [ρ_min]; positivity
  let Ξ : ℝ → ℝ := fun t ↦ (1 / 2) * ⟪w t - w_star, w t - w_star⟫_ℝ
  let dΞ : ℝ → ℝ := fun t ↦ ⟪w t - w_star, v t⟫_ℝ
  let V : ℝ → ℝ := fun t ↦ ⟪v t, v t⟫_ℝ
  let n : ℝ → ℝ := fun t ↦ a₁ * (κ t / ρ t) / 2
  let E : ℝ → ℝ := fun t ↦
    Real.exp t * dΞ t + (κ t - 1) * Real.exp t * Ξ t + n t * Real.exp t * V t
  have hΞ_nonneg : ∀ t : ℝ, 0 ≤ Ξ t := fun t ↦ by
    dsimp only [Ξ]; rw [real_inner_self_eq_norm_sq]; positivity
  have hV_nonneg : ∀ t : ℝ, 0 ≤ V t := fun t ↦ by
    dsimp only [V]; rw [real_inner_self_eq_norm_sq]; positivity
  have hn_nonneg : ∀ t ≥ 0, 0 ≤ n t := fun t ht ↦ by
    have hκt : 0 ≤ κ t := by linarith [(hbound t ht).1, hκ₀]
    have hρt : 0 ≤ ρ t := le_trans hρ_min.le (hρ_lb t ht)
    dsimp only [n]; positivity
  have hkr_ac : ∀ c > 0, AbsolutelyContinuousOnInterval (fun s ↦ κ s / ρ s) 0 c := by
    intro c hc
    let invρ : ℝ → ℝ := fun x ↦ if ρ_min ≤ x then x⁻¹ else ρ_min⁻¹
    have hinv_ac : AbsolutelyContinuousOnInterval (fun s ↦ invρ (ρ s)) 0 c :=
      (lipschitzWith_clampedInv hρ_min).comp_absolutelyContinuousOnInterval (hρ_ac c hc)
    have hmul_ac := (hκ_ac c hc).mul hinv_ac
    refine hmul_ac.congr fun t ht ↦ ?_
    rw [uIcc_of_le hc.le] at ht
    have hρt : ρ_min ≤ ρ t := hρ_lb t ht.1
    dsimp only [invρ]
    simp only [Pi.mul_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hρt), div_eq_mul_inv]
  have hE_ac : ∀ c > 0, AbsolutelyContinuousOnInterval E 0 c := by
    intro c hc
    have hw_sub_ac : AbsolutelyContinuousOnInterval (fun s ↦ w s - w_star) 0 c :=
      (hsol.2.2.1 c hc).sub
        (LipschitzWith.const w_star).lipschitzOnWith.absolutelyContinuousOnInterval
    have hdΞ_ac : AbsolutelyContinuousOnInterval dΞ 0 c :=
      (hw_sub_ac.prodMk (hsol.2.2.2.1 c hc)).comp_of_contDiffAt
        (φ := fun q : H × H ↦ ⟪q.1, q.2⟫_ℝ) fun _ _ ↦ contDiff_inner.contDiffAt
    have hΞ_ac : AbsolutelyContinuousOnInterval Ξ 0 c :=
      (hw_sub_ac.prodMk hw_sub_ac).comp_of_contDiffAt
        (φ := fun q : H × H ↦ (1 / 2) * ⟪q.1, q.2⟫_ℝ)
        fun _ _ ↦ (contDiff_const.mul contDiff_inner).contDiffAt
    have hV_ac : AbsolutelyContinuousOnInterval V 0 c :=
      ((hsol.2.2.2.1 c hc).prodMk (hsol.2.2.2.1 c hc)).comp_of_contDiffAt
        (φ := fun q : H × H ↦ ⟪q.1, q.2⟫_ℝ) fun _ _ ↦ contDiff_inner.contDiffAt
    have hexp_ac : AbsolutelyContinuousOnInterval Real.exp 0 c :=
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
        (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
    have hn_ac : AbsolutelyContinuousOnInterval n 0 c := by
      have h1 := ((LipschitzWith.const (a₁ / 2)).lipschitzOnWith.absolutelyContinuousOnInterval).mul
        (hkr_ac c hc)
      refine h1.congr fun t _ ↦ ?_
      simp only [Pi.mul_apply, n, div_eq_mul_inv]; ring
    have hκ1_ac : AbsolutelyContinuousOnInterval (fun s ↦ κ s - 1) 0 c :=
      (hκ_ac c hc).sub ((LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval)
    exact ((hexp_ac.mul hdΞ_ac).add ((hκ1_ac.mul hexp_ac).mul hΞ_ac)).add
      ((hn_ac.mul hexp_ac).mul hV_ac)
  have hE_ae : ∀ c > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 c), deriv E t ≤ 0 := by
    intro c hc
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hsol.2.2.2.2.2 c hc, hdκ_nonpos c hc, hdkr_nonpos c hc,
      ae_restrict_of_ae (AbsolutelyContinuousOnInterval.ae_differentiableAt (hκ_ac c hc)),
      ae_restrict_of_ae (AbsolutelyContinuousOnInterval.ae_differentiableAt (hkr_ac c hc)),
      ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0] with
      t hdv hdκ hdkr hdκ_diff hdkr_diff ht ht0
    have hdκ_at : HasDerivAt κ (deriv κ t) t := (hdκ_diff (uIcc_of_le hc.le ▸ ht)).hasDerivAt
    have hdkr_at : HasDerivAt (fun s ↦ κ s / ρ s) (deriv (fun s ↦ κ s / ρ s) t) t :=
      (hdkr_diff (uIcc_of_le hc.le ▸ ht)).hasDerivAt
    have ht_pos : 0 < t := ht.1.lt_of_ne' ht0
    have hdw : HasDerivAt w (v t) t := (hsol.2.2.2.2.1 t ht.1).hasDerivAt (Ici_mem_nhds ht_pos)
    have hdw_sub : HasDerivAt (fun s ↦ w s - w_star) (v t) t := hdw.sub_const w_star
    have hdΞ_at : HasDerivAt Ξ (dΞ t) t := by
      have h1 := (HasDerivAt.inner ℝ hdw_sub hdw_sub).const_mul (1 / 2)
      refine h1.congr_deriv ?_
      dsimp only [dΞ]; rw [real_inner_comm (v t) (w t - w_star)]; ring
    have hddΞ_at : HasDerivAt dΞ
        (⟪v t, v t⟫_ℝ + ⟪w t - w_star, -(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)⟫_ℝ) t :=
      (HasDerivAt.inner ℝ hdw_sub hdv).congr_deriv (add_comm _ _)
    have hdV_at : HasDerivAt V
        (2 * ⟪v t, -(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)⟫_ℝ) t := by
      have h1 := HasDerivAt.inner ℝ hdv hdv
      refine h1.congr_deriv ?_
      rw [real_inner_comm (-(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)) (v t)]; ring
    have hdn_at : HasDerivAt n (a₁ * deriv (fun s ↦ κ s / ρ s) t / 2) t :=
      (hdkr_at.const_mul a₁).div_const 2
    set D₁ : ℝ := ⟪v t, v t⟫_ℝ +
      ⟪w t - w_star, -(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)⟫_ℝ
    set D₂ : ℝ := 2 * ⟪v t, -(κ t) • v t - (ρ t) • residualOpA K T g f γ (w t)⟫_ℝ
    set D₃ : ℝ := a₁ * deriv (fun s ↦ κ s / ρ s) t / 2
    have hdE_at : HasDerivAt E
        (Real.exp t * dΞ t + Real.exp t * D₁ +
          ((deriv κ t * Real.exp t + (κ t - 1) * Real.exp t) * Ξ t +
            (κ t - 1) * Real.exp t * dΞ t) +
          ((D₃ * Real.exp t + n t * Real.exp t) * V t + n t * Real.exp t * D₂)) t := by
      have h1 := (Real.hasDerivAt_exp t).mul hddΞ_at
      have h2 := ((hdκ_at.sub_const 1).mul (Real.hasDerivAt_exp t)).mul hdΞ_at
      have h3 := (hdn_at.mul (Real.hasDerivAt_exp t)).mul hdV_at
      exact (h1.add h2).add h3
    rw [hdE_at.deriv]
    set Aw : H := residualOpA K T g f γ (w t)
    set vt' : H := -(κ t) • v t - (ρ t) • Aw
    have hρt : 0 < ρ t := hρ_min.trans_le (hρ_lb t ht.1)
    have hκt : 1 < κ t := hκ₀.trans_le (hbound t ht.1).1
    have hinner_Aw : ⟪w t - w_star, vt'⟫_ℝ = -κ t * dΞ t - ρ t * ⟪w t - w_star, Aw⟫_ℝ := by
      dsimp only [vt', dΞ]
      rw [inner_sub_right, inner_smul_right, inner_smul_right]
    have hpt23 := inner_sub_residualOpA_ge hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hw_star (w t)
    have hpt23n := aCorr_mul_norm_sub_le_norm_residualOpA hKcl hf hγ hT_lip hT_sm hg_lip hTg
      hw_star (w t)
    have ha_sq : a ^ 2 * (2 * Ξ t) ≤ ‖Aw‖ ^ 2 := by
      have hsq : (a * ‖w t - w_star‖) ^ 2 ≤ ‖Aw‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hpt23n 2
      have hΞ_eq : 2 * Ξ t = ‖w t - w_star‖ ^ 2 := by
        dsimp only [Ξ]; rw [real_inner_self_eq_norm_sq]; ring
      rw [hΞ_eq]; linarith [show (a * ‖w t - w_star‖) ^ 2 = a ^ 2 * ‖w t - w_star‖ ^ 2 by ring]
    have hAw_eq : -(ρ t) • Aw = vt' + (κ t) • v t := by
      dsimp only [vt']; simp only [neg_smul, sub_eq_add_neg]; abel
    have hAw_norm_sq : ρ t ^ 2 * ‖Aw‖ ^ 2 =
        ‖vt'‖ ^ 2 + κ t ^ 2 * V t + κ t * D₂ := by
      have h1 : ‖-(ρ t) • Aw‖ ^ 2 = ρ t ^ 2 * ‖Aw‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hρt, mul_pow]
      have h2 : ‖vt' + (κ t) • v t‖ ^ 2 =
          ‖vt'‖ ^ 2 + 2 * ⟪vt', (κ t) • v t⟫_ℝ + ‖(κ t) • v t‖ ^ 2 := norm_add_sq_real _ _
      have h3 : ‖(κ t) • v t‖ ^ 2 = κ t ^ 2 * V t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mul_pow]
        dsimp only [V]; rw [real_inner_self_eq_norm_sq]
      have h4 : 2 * ⟪vt', (κ t) • v t⟫_ℝ = κ t * D₂ := by
        dsimp only [D₂, vt']
        rw [real_inner_smul_right, real_inner_comm]; ring
      rw [← h1, hAw_eq, h2, h3, h4]; ring
    have hsplit_a1 : a₁ * ρ t * ‖Aw‖ ^ 2 =
        (1 / 2) * a₁ * ρ t * ‖Aw‖ ^ 2 + (a₁ / (2 * ρ t)) * (ρ t ^ 2 * ‖Aw‖ ^ 2) := by
      field_simp [hρt.ne']; ring
    have hhalf1 : a ^ 2 * a₁ * ρ t * Ξ t ≤ (1 / 2) * a₁ * ρ t * ‖Aw‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left ha_sq (by positivity : 0 ≤ (1 / 2) * a₁ * ρ t)
      linarith [show (1 / 2) * a₁ * ρ t * (a ^ 2 * (2 * Ξ t)) = a ^ 2 * a₁ * ρ t * Ξ t by ring]
    have hhalf2 : (a₁ / (2 * ρ t)) * (ρ t ^ 2 * ‖Aw‖ ^ 2) =
        (a₁ / (2 * ρ t)) * ‖vt'‖ ^ 2 + (a₁ * κ t ^ 2 / (2 * ρ t)) * V t + n t * D₂ := by
      rw [hAw_norm_sq]; dsimp only [n]; field_simp [hρt.ne']
    have h_diff_ineq : D₁ + κ t * dΞ t + a ^ 2 * a₁ * ρ t * Ξ t +
        n t * D₂ + (a₁ * κ t ^ 2 / (2 * ρ t) - 1) * V t ≤ 0 := by
      have hρ_pt23 : a₁ * ρ t * ‖Aw‖ ^ 2 ≤ ρ t * ⟪w t - w_star, Aw⟫_ℝ := by
        have := mul_le_mul_of_nonneg_left hpt23 hρt.le; linarith
      have hvt_nonneg : 0 ≤ (a₁ / (2 * ρ t)) * ‖vt'‖ ^ 2 := by positivity
      have hV_eq : V t = ⟪v t, v t⟫_ℝ := rfl
      dsimp only [D₁]; rw [hinner_Aw, ← hV_eq]
      linarith
    have hc1 : 0 ≤ a ^ 2 * a₁ * ρ t + 1 - κ t := by linarith [(hbound t ht.1).2]
    have hc3 : 0 ≤ (a₁ * κ t ^ 2 / (2 * ρ t) - 1) - n t := by
      have h3 := hcond3 t ht.1
      have hdiv : (a₁ / (2 * ρ t)) * (2 * ρ t / a₁) = 1 := by
        field_simp [ha₁.ne', hρt.ne']; exact div_self ha₁.ne'
      have hid : (a₁ * κ t ^ 2 / (2 * ρ t) - 1) - n t =
          (a₁ / (2 * ρ t)) * ((κ t) ^ 2 - κ t - 2 * ρ t / a₁) := by
        dsimp only [n]
        calc (a₁ * κ t ^ 2 / (2 * ρ t) - 1) - a₁ * (κ t / ρ t) / 2
            = (a₁ / (2 * ρ t)) * (κ t ^ 2 - κ t) - 1 := by ring
          _ = (a₁ / (2 * ρ t)) * (κ t ^ 2 - κ t) - (a₁ / (2 * ρ t)) * (2 * ρ t / a₁) := by rw [hdiv]
          _ = (a₁ / (2 * ρ t)) * (κ t ^ 2 - κ t - 2 * ρ t / a₁) := by ring
      rw [hid]; exact mul_nonneg (by positivity) h3
    have hD3 : D₃ ≤ 0 := by
      dsimp only [D₃]; exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha₁.le hdkr) (by norm_num)
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hΞ_nn := hΞ_nonneg t
    have hV_nn := hV_nonneg t
    have hident :
        Real.exp t * dΞ t + Real.exp t * D₁ +
          ((deriv κ t * Real.exp t + (κ t - 1) * Real.exp t) * Ξ t +
            (κ t - 1) * Real.exp t * dΞ t) +
          ((D₃ * Real.exp t + n t * Real.exp t) * V t + n t * Real.exp t * D₂) =
        Real.exp t * (D₁ + κ t * dΞ t + a ^ 2 * a₁ * ρ t * Ξ t +
            n t * D₂ + (a₁ * κ t ^ 2 / (2 * ρ t) - 1) * V t) -
          (a ^ 2 * a₁ * ρ t + 1 - κ t) * (Real.exp t * Ξ t) -
          ((a₁ * κ t ^ 2 / (2 * ρ t) - 1) - n t) * (Real.exp t * V t) +
          deriv κ t * (Real.exp t * Ξ t) + D₃ * (Real.exp t * V t) := by ring
    rw [hident]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hexp_pos.le h_diff_ineq,
      mul_nonneg hc1 (mul_nonneg hexp_pos.le hΞ_nn),
      mul_nonneg hc3 (mul_nonneg hexp_pos.le hV_nn),
      mul_nonpos_of_nonpos_of_nonneg hdκ (mul_nonneg hexp_pos.le hΞ_nn),
      mul_nonpos_of_nonpos_of_nonneg hD3 (mul_nonneg hexp_pos.le hV_nn)]
  set b : ℝ := max (E 0) 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hE_le_b : ∀ t ≥ 0, E t ≤ b := by
    intro t ht
    set c : ℝ := t + 1
    have hc : 0 < c := by dsimp only [c]; linarith
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 c := by
      rw [uIcc_of_le ht, uIcc_of_le hc.le]
      exact Set.Icc_subset_Icc_right (by dsimp only [c]; linarith)
    have hint : E t - E 0 = ∫ s in (0 : ℝ)..t, deriv E s :=
      (AbsolutelyContinuousOnInterval.integral_deriv_eq_sub ((hE_ac c hc).mono hsub)).symm
    have hnonpos : ∫ s in (0 : ℝ)..t, deriv E s ≤ 0 := by
      calc ∫ s in (0 : ℝ)..t, deriv E s
          ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
            intervalIntegral.integral_mono_ae_restrict ht
              (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv ((hE_ac c hc).mono hsub))
              intervalIntegrable_const
              (ae_restrict_of_ae_restrict_of_subset
                (Set.Icc_subset_Icc_right (by dsimp only [c]; linarith)) (hE_ae c hc))
        _ = 0 := intervalIntegral.integral_zero
    linarith [le_max_left (E 0) 1]
  have hdΞ_bound : ∀ t ≥ 0, dΞ t + (κ₀ - 1) * Ξ t ≤ b * Real.exp (-t) := by
    intro t ht
    have hEt := hE_le_b t ht
    have hκt : κ₀ ≤ κ t := (hbound t ht).1
    have hnt : 0 ≤ n t := hn_nonneg t ht
    have hVt : 0 ≤ V t := hV_nonneg t
    have hΞt : 0 ≤ Ξ t := hΞ_nonneg t
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have h1 : Real.exp t * (dΞ t + (κ₀ - 1) * Ξ t) ≤ E t := by
      dsimp only [E]
      nlinarith [mul_nonneg (mul_nonneg hnt hexp.le) hVt,
        mul_nonneg (sub_nonneg.mpr hκt) (mul_nonneg hexp.le hΞt)]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hEt) (Real.exp_nonneg (-t))
    have hcancel : Real.exp (-t) * (Real.exp t * (dΞ t + (κ₀ - 1) * Ξ t)) =
        dΞ t + (κ₀ - 1) * Ξ t := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hcancel, mul_comm (Real.exp (-t)) b] at h2
    exact h2
  have hΞ_ac : ∀ c > 0, AbsolutelyContinuousOnInterval Ξ 0 c := by
    intro c hc
    have hw_sub_ac : AbsolutelyContinuousOnInterval (fun s ↦ w s - w_star) 0 c :=
      (hsol.2.2.1 c hc).sub
        (LipschitzWith.const w_star).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (hw_sub_ac.prodMk hw_sub_ac).comp_of_contDiffAt
      (φ := fun q : H × H ↦ (1 / 2) * ⟪q.1, q.2⟫_ℝ)
      fun _ _ ↦ (contDiff_const.mul contDiff_inner).contDiffAt
  have hΞ_deriv : ∀ t > 0, HasDerivAt Ξ (dΞ t) t := by
    intro t ht
    have hdw : HasDerivAt w (v t) t := (hsol.2.2.2.2.1 t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hdw_sub : HasDerivAt (fun s ↦ w s - w_star) (v t) t := hdw.sub_const w_star
    have h1 := (HasDerivAt.inner ℝ hdw_sub hdw_sub).const_mul (1 / 2)
    refine h1.congr_deriv ?_
    dsimp only [dΞ]; rw [real_inner_comm (v t) (w t - w_star)]; ring
  obtain ⟨M, hM, δ, hδ, hΞ_decay⟩ :=
    exp_weighted_gronwall_bound hκ₀ hb (hΞ_nonneg 0) hΞ_ac hΞ_deriv hdΞ_bound
  refine ⟨Real.sqrt (2 * M), Real.sqrt_pos.mpr (by positivity), δ, hδ, fun t ht ↦ ?_⟩
  have hnorm_sq : ‖w t - w_star‖ ^ 2 ≤ (Real.sqrt (2 * M) * Real.exp (-δ * t)) ^ 2 := by
    have hΞ_eq : ‖w t - w_star‖ ^ 2 = 2 * Ξ t := by
      dsimp only [Ξ]; rw [real_inner_self_eq_norm_sq]; ring
    rw [hΞ_eq, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have heq : (2 : ℕ) * (-δ * t) = -2 * δ * t := by push_cast; ring
    rw [heq]
    linarith [hΞ_decay t ht]
  nlinarith [norm_nonneg (w t - w_star),
    mul_nonneg (Real.sqrt_nonneg (2 * M)) (Real.exp_nonneg (-δ * t))]

/-- Convergence `w(t) → w*` as `t → +∞` of any strong global solution `(w, v)` of `\eqref{pt12}`
under the assumptions of Theorem 4.1. -/
theorem isStrongGlobalSol_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ}
    (hγ : 0 < γ) (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) {w_star : H} (hw_star : IsGIMVIPSol K T g f w_star)
    {κ₀ : ℝ} {κ ρ : ℝ → ℝ}
    (hsched : IsAdmissibleSchedule (aCorr lam α η β γ) (aOneCorr lam α η β γ) κ₀ κ ρ)
    {w₀ w₁ : H} {w v : ℝ → H} (hsol : IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v) :
    Filter.Tendsto w Filter.atTop (nhds w_star) := by
  obtain ⟨C, _, δ, hδ, hdecay⟩ := isStrongGlobalSol_exponential_decay hKcl hf hγ hT_lip hT_sm
    hg_lip hTg ha hw_star hsched hsol
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ C * Real.exp (-δ * t))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdecay t ht
  · have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-δ * t)) atTop (nhds (C * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))))
    simpa only [mul_zero] using hlim

/-- Combined global existence, uniqueness, and exponential convergence for `\eqref{pt12}`
(Theorem 4.1): there exists a unique strong global solution `(w, v)` from any `(w₀, w₁)`, and
`w(t)` converges exponentially to the unique GIMVIP solution `w*`. -/
theorem existsUnique_isStrongGlobalSol_exponential_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} (hKcl : IsClosed K)
    {T g : H → H} {f : H → EReal} (hf : IsProperConvexLscOn K f) {lam α η β γ : ℝ}
    (hγ : 0 < γ) (hT_lip : IsLipschitzOn Set.univ η T)
    (hT_sm : GameTheory.IsStronglyMonotoneOperatorOn Set.univ lam T)
    (hg_lip : IsLipschitzOn Set.univ β g) (hTg : IsPairStronglyMonotoneOn Set.univ α T g)
    (ha : 0 < aCorr lam α η β γ) {κ₀ : ℝ} {κ ρ : ℝ → ℝ}
    (hsched : IsAdmissibleSchedule (aCorr lam α η β γ) (aOneCorr lam α η β γ) κ₀ κ ρ)
    (w₀ w₁ : H) :
    ∃! w_star : H, IsGIMVIPSol K T g f w_star ∧
      ∃ w v : ℝ → H, IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w v ∧
        (∀ w' v' : ℝ → H, IsStrongGlobalSol K T g f γ κ ρ w₀ w₁ w' v' →
          (∀ t ≥ 0, w' t = w t) ∧ (∀ t ≥ 0, v' t = v t)) ∧
        (∃ C > 0, ∃ δ > 0, ∀ t ≥ 0, ‖w t - w_star‖ ≤ C * Real.exp (-δ * t)) ∧
        Filter.Tendsto w Filter.atTop (nhds w_star) := by
  by_cases hsub : Subsingleton H
  · obtain ⟨w_star, hw_star, huniq⟩ := existsUnique_isGIMVIPSol_of_aCorr_pos hKcl hf hγ
      hT_lip hT_sm hg_lip hTg ha
    have ha₁_nn : 0 ≤ aOneCorr lam α η β γ := div_nonneg ha.le (sq_nonneg _)
    have hρ_nn : ∀ t ≥ 0, 0 ≤ ρ t := fun t ht ↦ by
      have h1 := (hsched.2.2.2.1 t ht).1; have h2 := (hsched.2.2.2.1 t ht).2
      have h1_lt : 1 < κ₀ := hsched.1
      have hpos_prod : 0 < (aCorr lam α η β γ) ^ 2 * aOneCorr lam α η β γ := by
        by_contra hle; push Not at hle
        have h0 : (aCorr lam α η β γ) ^ 2 * aOneCorr lam α η β γ = 0 :=
          le_antisymm hle (by positivity)
        rw [h0, zero_mul, zero_add] at h2; linarith
      nlinarith
    have hκ_loc : IsLocallyIntegrableNonneg κ :=
      ⟨fun t ht ↦ by linarith [(hsched.2.2.2.1 t ht).1, hsched.1],
        fun c hc ↦ (uIcc_of_le hc.le ▸ (hsched.2.1 c hc).continuousOn).integrableOn_Icc⟩
    have hρ_loc : IsLocallyIntegrableNonneg ρ :=
      ⟨hρ_nn, fun c hc ↦ (uIcc_of_le hc.le ▸ (hsched.2.2.1 c hc).continuousOn).integrableOn_Icc⟩
    obtain ⟨w, v, hsol, hsol_uniq⟩ := existsUnique_isStrongGlobalSol hKcl hf hγ hT_lip
      hg_lip hκ_loc hρ_loc w₀ w₁
    refine ⟨w_star, ⟨hw_star, w, v, hsol, hsol_uniq,
      isStrongGlobalSol_exponential_decay hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hw_star hsched hsol,
      isStrongGlobalSol_tendsto hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hw_star hsched hsol⟩,
      fun w' hw' ↦ huniq w' hw'.1⟩
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨_, ha₁⟩ := two_mul_add_pos_of_aCorr_pos hγ hT_lip hT_sm hg_lip hTg ha
  obtain ⟨_, hκ_loc, hρ_loc⟩ :=
    IsAdmissibleSchedule.rho_pos_and_locallyIntegrable ha ha₁ hsched
  obtain ⟨w_star, hw_star, huniq⟩ := existsUnique_isGIMVIPSol_of_aCorr_pos hKcl hf hγ
    hT_lip hT_sm hg_lip hTg ha
  obtain ⟨w, v, hsol, hsol_uniq⟩ := existsUnique_isStrongGlobalSol hKcl hf hγ hT_lip
    hg_lip hκ_loc hρ_loc w₀ w₁
  refine ⟨w_star, ⟨hw_star, w, v, hsol, hsol_uniq,
    isStrongGlobalSol_exponential_decay hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hw_star hsched hsol,
    isStrongGlobalSol_tendsto hKcl hf hγ hT_lip hT_sm hg_lip hTg ha hw_star hsched hsol⟩,
    fun w' hw' ↦ huniq w' hw'.1⟩

end ExponentialConvergenceProof

end Papers.arxiv_2601_16043
