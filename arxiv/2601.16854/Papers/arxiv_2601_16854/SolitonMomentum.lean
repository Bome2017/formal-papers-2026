module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Mahmood, Adeena Iqbal, Sohail Mumtaz,
   "Stochastic Analysis of Fifth-Order KdV Soliton in Damping Regime and Reduction to Painlevé
   Second Equation", arXiv:2601.16854 (v1), https://arxiv.org/abs/2601.16854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16854.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Soliton Momentum, Damped KK-I Balance, and Momentum Riccati Solutions (`arXiv:2601.16854v1`)

Formalizes Sections 1 and 2 of `arXiv:2601.16854v1` (`main.tex`):
exact $L^2$-momentum and time derivatives for the $\mathrm{sech}^2$ ansatz, change-of-variables
differentiation under the integral sign, damped KK-I spatial integration by parts, repaired
momentum Riccati solutions with $O(\beta^2)$ binomial error bound, non-vacuity, and
standard-Lean-axiom refutations of preprint discrepancies.

## Main declarations

- **Momentum & time derivative**: `sechSqProfile_momentum`, `paperSolitonAnsatz_momentum`,
  `hasDerivAt_paperSolitonAnsatz_momentum`, `deriv_paperSolitonAnsatz_momentum`,
  `integral_two_mul_changeVar`, `hasDerivAt_solitonMomentum_of_dominated`,
  `solitonMomentum_deriv_changeVar`.
- **Damped KK-I balance**: `sechSq_deriv_integrals`, `integral_dampedKKI_momentum_parts`,
  `integral_dampedKKI_momentum_rhs`, `integral_deriv_cube_eq_zero_of_even_shift`,
  `dampedKKISolution_momentum_deriv`, `integral_sechSq_profile_momentum_rhs`,
  `integral_dampedKKI_paperSolitonAnsatz`, `paperSolitonAnsatz_momentum_deriv_iff`.
- **Momentum Riccati ODE & approximation**: `riccatiBernoulliRepaired_zero`,
  `isMomentumRiccatiSolution_riccatiBernoulliRepaired`, `riccatiBinomialApprox_sub_repaired`,
  `riccatiBinomialApprox_sub_repaired_bound`.
- **Non-vacuity & refutations**: `standingHypotheses_nonvacuous_solitonMomentum`,
  `not_isKKISolution_sechSqProfile`, `not_isKKISolution_paperSolitonAnsatz_const`,
  `not_paperSolitonAnsatz_momentum_neg_eight_thirds`, `not_paperSolitonAnsatz_momentum_deriv_eq_Q1`,
  `not_dampedKKI_momentum_balance_P1`, `not_paperSolitonAnsatz_dampedKKI_gives_Q2_T3`,
  `not_isMomentumRiccatiSolution_riccatiBernoulliLiteral`.

## Source correspondence

- Eq. `\ref{eq:KK1}` & Eq. `\ref{3}` (`main.tex:108, 124`): `not_isKKISolution_sechSqProfile`,
  `not_isKKISolution_paperSolitonAnsatz_const`.
- Momentum $P$ & Eq. `\ref{Q1}` (`main.tex:149-155`): `paperSolitonAnsatz_momentum`,
  `hasDerivAt_paperSolitonAnsatz_momentum`, `not_paperSolitonAnsatz_momentum_neg_eight_thirds`,
  `not_paperSolitonAnsatz_momentum_deriv_eq_Q1`.
- Eq. `\ref{a}` (`main.tex:160`): `solitonMomentum_deriv_changeVar`.
- Eqs. `\ref{P1}`, `\ref{b}`, `\ref{c}`, `\ref{Q2}`, `\ref{T3}` (`main.tex:164-183`):
  `dampedKKISolution_momentum_deriv`, `integral_dampedKKI_paperSolitonAnsatz`,
  `paperSolitonAnsatz_momentum_deriv_iff`, `not_dampedKKI_momentum_balance_P1`,
  `not_paperSolitonAnsatz_dampedKKI_gives_Q2_T3`.
- Eqs. `\ref{T4}`–`\ref{T5}` (`main.tex:187-191`, Eqs. (11)–(12)):
  `isMomentumRiccatiSolution_riccatiBernoulliRepaired`,
  `not_isMomentumRiccatiSolution_riccatiBernoulliLiteral`,
  `riccatiBinomialApprox_sub_repaired_bound`.

## Formalization Notes

See `README.md#formalization-notes` §§1–3.
-/

public section

namespace Papers.arxiv_2601_16854

open MeasureTheory Filter Set Real
open scoped Topology

private theorem rpow_three_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ (3 : ℝ) := by
  rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx]; norm_num

private theorem paperSoliton_div {x : ℝ} (hx : 0 < x) :
    (-2 * x ^ (3 / 2 : ℝ)) ^ 2 / x ^ (1 / 3 : ℝ) = 4 * x ^ (8 / 3 : ℝ) := by
  rw [mul_pow, rpow_three_half_sq hx.le, mul_div_assoc, ← Real.rpow_sub hx]; norm_num

private theorem paperSoliton_mul {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 3 : ℝ) * (-2 * x ^ (3 / 2 : ℝ)) ^ 2 = 4 * x ^ (10 / 3 : ℝ) := by
  rw [mul_pow, rpow_three_half_sq hx.le, ← mul_assoc, mul_comm (x ^ (1 / 3 : ℝ)), mul_assoc,
    ← Real.rpow_add hx]; norm_num

private theorem integral_zero_of_hasDerivAt {f F : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (f x) x)
    (hf : Integrable f) (hb : Tendsto F atBot (𝓝 0)) (ht : Tendsto F atTop (𝓝 0)) :
    (∫ x : ℝ, f x) = 0 :=
  (MeasureTheory.integral_of_hasDerivAt_of_tendsto hF hf hb ht).trans (sub_self 0)

private theorem hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ n f) {m : ℕ} (hm : m < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
  simpa [iteratedDeriv_succ] using
    ((hf.differentiable_iteratedDeriv m (by exact_mod_cast hm)) x).hasDerivAt

/-! ### 1. Exact Momentum and Time Derivative of the One-Soliton Ansatz -/

/-- Exact $L^2$-momentum of `sechSqProfile A χ V` at time `t` when `0 < χ t`. -/
theorem sechSqProfile_momentum (A χ V : ℝ → ℝ) {t : ℝ} (hχ : 0 < χ t) :
    solitonMomentum (sechSqProfile A χ V) t = (4 / 3 : ℝ) * (A t) ^ 2 / χ t := by
  rw [solitonMomentum_apply, show (fun x : ℝ ↦ (sechSqProfile A χ V t x) ^ 2) =
      fun x ↦ (A t) ^ 2 * sechSq (χ t * (x + V t * t)) ^ 2 from
      funext fun x ↦ by rw [sechSqProfile_apply, mul_pow], MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun y : ℝ ↦ sechSq (χ t * y) ^ 2) (V t * t),
    MeasureTheory.Measure.integral_comp_mul_left (fun η : ℝ ↦ sechSq η ^ 2) (χ t),
    integral_sechSq_sq, smul_eq_mul, abs_of_pos (inv_pos.mpr hχ)]; ring

/-- Exact $L^2$-momentum of `paperSolitonAnsatz k` when `0 < k t`. -/
theorem paperSolitonAnsatz_momentum (k : ℝ → ℝ) {t : ℝ} (hk : 0 < k t) :
    solitonMomentum (paperSolitonAnsatz k) t = (16 / 3 : ℝ) * (k t) ^ (8 / 3 : ℝ) := by
  rw [show solitonMomentum (paperSolitonAnsatz k) t = solitonMomentum (sechSqProfile
      (fun s ↦ -2 * k s ^ (3 / 2 : ℝ)) (fun s ↦ k s ^ (1 / 3 : ℝ)) (fun s ↦ k s ^ 2 / 4)) t by
      simp [solitonMomentum_apply, paperSolitonAnsatz_apply, sechSqProfile_apply],
    sechSqProfile_momentum (fun s ↦ -2 * k s ^ (3 / 2 : ℝ)) (fun s ↦ k s ^ (1 / 3 : ℝ)) _
      (Real.rpow_pos_of_pos hk _), mul_div_assoc, paperSoliton_div hk]; ring

/-- Exact time derivative of `solitonMomentum (paperSolitonAnsatz k)` when `0 < k t`. -/
theorem hasDerivAt_paperSolitonAnsatz_momentum {k : ℝ → ℝ} {k' t : ℝ}
    (hkt : 0 < k t) (hk : HasDerivAt k k' t) :
    HasDerivAt (solitonMomentum (paperSolitonAnsatz k))
      ((128 / 9 : ℝ) * (k t) ^ (5 / 3 : ℝ) * k') t := by
  have heq : solitonMomentum (paperSolitonAnsatz k) =ᶠ[𝓝 t]
      fun s ↦ (16 / 3 : ℝ) * (k s) ^ (8 / 3 : ℝ) :=
    (hk.continuousAt.eventually (lt_mem_nhds hkt)).mono fun _ h ↦ paperSolitonAnsatz_momentum k h
  refine ((((Real.hasDerivAt_rpow_const (p := (8 / 3 : ℝ)) (Or.inl hkt.ne')).comp t hk).const_mul
    (16 / 3 : ℝ)).congr_deriv ?_).congr_of_eventuallyEq heq
  rw [show (8 / 3 : ℝ) - 1 = 5 / 3 by norm_num]; ring

/-- Value of `deriv (solitonMomentum (paperSolitonAnsatz k)) t` for `0 < k t`. -/
theorem deriv_paperSolitonAnsatz_momentum {k : ℝ → ℝ} {k' t : ℝ}
    (hkt : 0 < k t) (hk : HasDerivAt k k' t) :
    deriv (solitonMomentum (paperSolitonAnsatz k)) t =
      (128 / 9 : ℝ) * (k t) ^ (5 / 3 : ℝ) * k' :=
  (hasDerivAt_paperSolitonAnsatz_momentum hkt hk).deriv

/-! ### 2. Iterated Derivatives, Decay, and Integrals of `sechSq` -/

private theorem deriv_sechSq_eq (η : ℝ) : deriv sechSq η = -2 * Real.tanh η * sechSq η :=
  (hasDerivAt_sechSq η).deriv

private theorem iteratedDeriv_two_sechSq (η : ℝ) :
    iteratedDeriv 2 sechSq η = 4 * sechSq η - 6 * sechSq η ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext deriv_sechSq_eq]
  convert (((hasDerivAt_tanh_sechSq η).const_mul (-2 : ℝ)).mul (hasDerivAt_sechSq η)).deriv
    using 1
  have hth : Real.tanh η ^ 2 = 1 - sechSq η := by linarith [one_sub_tanh_sq_eq_sechSq η]
  ring_nf; rw [hth]; ring

private theorem iteratedDeriv_three_sechSq (η : ℝ) :
    iteratedDeriv 3 sechSq η = (-8 + 24 * sechSq η) * Real.tanh η * sechSq η := by
  rw [iteratedDeriv_succ, funext iteratedDeriv_two_sechSq]
  convert (((hasDerivAt_sechSq η).const_mul 4).sub
    (((hasDerivAt_sechSq η).fun_pow 2).const_mul 6)).deriv using 1; norm_num; ring

private theorem iteratedDeriv_four_sechSq (η : ℝ) :
    iteratedDeriv 4 sechSq η = 16 * sechSq η - 120 * sechSq η ^ 2 + 120 * sechSq η ^ 3 := by
  rw [iteratedDeriv_succ, show iteratedDeriv 3 sechSq = fun y ↦
    (-8 * sechSq y + 24 * sechSq y ^ 2) * Real.tanh y from
      funext fun y ↦ by rw [iteratedDeriv_three_sechSq]; ring]
  convert ((((hasDerivAt_sechSq η).const_mul (-8)).add
    (((hasDerivAt_sechSq η).fun_pow 2).const_mul 24)).mul (hasDerivAt_tanh_sechSq η)).deriv
    using 1
  have hth : Real.tanh η ^ 2 = 1 - sechSq η := by linarith [one_sub_tanh_sq_eq_sechSq η]
  dsimp only [Pi.add_apply]; norm_num; ring_nf; rw [hth]; ring

private theorem iteratedDeriv_five_sechSq (η : ℝ) :
    iteratedDeriv 5 sechSq η =
      (-32 + 480 * sechSq η - 720 * sechSq η ^ 2) * Real.tanh η * sechSq η := by
  rw [iteratedDeriv_succ, funext iteratedDeriv_four_sechSq]
  convert ((((hasDerivAt_sechSq η).const_mul 16).sub
    (((hasDerivAt_sechSq η).fun_pow 2).const_mul 120)).add
    (((hasDerivAt_sechSq η).fun_pow 3).const_mul 120)).deriv using 1; norm_num; ring

private theorem abs_iteratedDeriv_sechSq_le {m : ℕ} (hm : m ≤ 5) (η : ℝ) :
    ‖iteratedDeriv m sechSq η‖ ≤ 1232 * sechSq η := by
  have hs0 := sechSq_nonneg η; have hs1 := sechSq_le_one η
  have ht := abs_le.mp (abs_le.mpr ⟨by nlinarith [one_sub_tanh_sq_eq_sechSq η],
    by nlinarith [one_sub_tanh_sq_eq_sechSq η]⟩ : |Real.tanh η| ≤ 1)
  rw [Real.norm_eq_abs]
  match m with
  | 0 => rw [iteratedDeriv_zero, abs_of_nonneg hs0]; linarith
  | 1 => rw [iteratedDeriv_one, deriv_sechSq_eq]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  | 2 => rw [iteratedDeriv_two_sechSq]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  | 3 =>
    rw [iteratedDeriv_three_sechSq, abs_mul, abs_of_nonneg hs0]
    have : |(-8 + 24 * sechSq η) * Real.tanh η| ≤ 32 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith
  | 4 => rw [iteratedDeriv_four_sechSq]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  | 5 =>
    rw [iteratedDeriv_five_sechSq, abs_mul, abs_of_nonneg hs0]
    have : |(-32 + 480 * sechSq η - 720 * sechSq η ^ 2) * Real.tanh η| ≤ 1232 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith
  | _ + 6 => omega

private theorem tendsto_iteratedDeriv_sechSq {m : ℕ} (hm : m ≤ 5) :
    Tendsto (iteratedDeriv m sechSq) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv m sechSq) atBot (𝓝 0) :=
  ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (abs_iteratedDeriv_sechSq_le hm) (by simpa using (((Real.tendsto_tanh_atTop.pow 2).const_sub
        1).congr one_sub_tanh_sq_eq_sechSq).const_mul 1232)),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (abs_iteratedDeriv_sechSq_le hm) (by simpa using (((Real.tendsto_tanh_atBot.pow 2).const_sub
        1).congr one_sub_tanh_sq_eq_sechSq).const_mul 1232))⟩

private theorem iteratedDeriv_sechSq_affine (A χ s : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ A * sechSq (χ * (y + s))) x =
      A * χ ^ m * iteratedDeriv m sechSq (χ * (x + s)) := by
  rw [iteratedDeriv_const_mul_field (c := A) (f := fun z ↦ sechSq (χ * (z + s))),
    congrFun (iteratedDeriv_comp_add_const m (fun z : ℝ ↦ sechSq (χ * z)) s) x,
    congrFun (iteratedDeriv_comp_const_mul (contDiff_sechSq (n := m)) χ) (x + s)]; ring

private theorem contDiff_sechSq_affine (A χ s : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : ℝ ↦ A * sechSq (χ * (x + s))) :=
  contDiff_const.mul (contDiff_sechSq.comp (contDiff_const.mul (contDiff_id.add contDiff_const)))

private theorem tendsto_iteratedDeriv_sechSq_affine (A χ s : ℝ) (hχ : 0 < χ) {m : ℕ}
    (hm : m ≤ 5) :
    Tendsto (iteratedDeriv m (fun x : ℝ ↦ A * sechSq (χ * (x + s)))) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv m (fun x : ℝ ↦ A * sechSq (χ * (x + s)))) atBot (𝓝 0) := by
  rw [funext (iteratedDeriv_sechSq_affine A χ s m)]
  obtain ⟨ht, hb⟩ := tendsto_iteratedDeriv_sechSq hm
  exact ⟨by simpa using (ht.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop
      hχ)).const_mul (A * χ ^ m),
    by simpa using (hb.comp ((tendsto_id.atBot_add tendsto_const_nhds).const_mul_atBot
      hχ)).const_mul (A * χ ^ m)⟩

/-- Exact integrals of derivatives of `sechSq`: orthogonality of first and second derivatives,
$\int_{\mathbb{R}} (\mathrm{sech}^2)'(\eta)^2 \, d\eta = 16/15$, and
$\int_{\mathbb{R}} \mathrm{sech}^2(\eta) (\mathrm{sech}^2)''(\eta) \, d\eta = -16/15$. -/
theorem sechSq_deriv_integrals :
    (∫ η : ℝ, deriv sechSq η * iteratedDeriv 2 sechSq η) = 0 ∧
      (∫ η : ℝ, deriv sechSq η ^ 2) = 16 / 15 ∧
      (∫ η : ℝ, sechSq η * iteratedDeriv 2 sechSq η) = -(16 / 15 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1t, h1b⟩ := tendsto_iteratedDeriv_sechSq (m := 1) (by norm_num)
    rw [iteratedDeriv_one] at h1t h1b
    have hdr : ∀ η, HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * deriv sechSq y ^ 2)
        (deriv sechSq η * iteratedDeriv 2 sechSq η) η := fun η ↦ by
      have h1 := hasDerivAt_iteratedDeriv_of_contDiff (contDiff_sechSq (n := 2)) (m := 1)
        (by norm_num) η
      rw [iteratedDeriv_one] at h1; convert (h1.fun_pow 2).const_mul (1 / 2 : ℝ) using 1
      norm_num; ring
    refine integral_zero_of_hasDerivAt hdr ((integrable_sechSq.const_mul (1232 * 1232)).mono'
        (((contDiff_sechSq (n := 2)).continuous_iteratedDeriv 1 (by norm_num)).congr
          (fun _ ↦ by simp [iteratedDeriv_one]) |>.mul
          ((contDiff_sechSq (n := 2)).continuous_iteratedDeriv 2 le_rfl)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η ↦ by
          have hb1 : ‖deriv sechSq η‖ ≤ 1232 * sechSq η := by
            simpa [iteratedDeriv_one] using abs_iteratedDeriv_sechSq_le (m := 1) (by norm_num) η
          have hb2 : ‖iteratedDeriv 2 sechSq η‖ ≤ 1232 :=
            (abs_iteratedDeriv_sechSq_le (m := 2) (by norm_num) η).trans
              (mul_le_of_le_one_right (by norm_num) (sechSq_le_one η))
          rw [norm_mul]
          exact (mul_le_mul hb1 hb2 (norm_nonneg _)
            (mul_nonneg (by norm_num) (sechSq_nonneg η))).trans_eq (by ring)))
      (by simpa using (h1b.pow 2).const_mul (1 / 2 : ℝ))
      (by simpa using (h1t.pow 2).const_mul (1 / 2 : ℝ))
  · rw [show (fun η : ℝ ↦ deriv sechSq η ^ 2) = fun η ↦ 4 * (sechSq η ^ 2 - sechSq η ^ 3) from
        funext fun η ↦ by rw [deriv_sechSq_eq]; linear_combination 4 * sechSq η ^ 2 *
          (by linarith [one_sub_tanh_sq_eq_sechSq η] : Real.tanh η ^ 2 = 1 - sechSq η),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_sub
        (integrable_sechSq_pow (by norm_num)) (integrable_sechSq_pow (by norm_num)),
      integral_sechSq_sq, integral_sechSq_cube]; norm_num
  · rw [show (fun η : ℝ ↦ sechSq η * iteratedDeriv 2 sechSq η) =
        fun η ↦ 4 * sechSq η ^ 2 - 6 * sechSq η ^ 3 from funext fun η ↦ by
          rw [iteratedDeriv_two_sechSq]; ring,
      MeasureTheory.integral_sub ((integrable_sechSq_pow (by norm_num)).const_mul 4)
        ((integrable_sechSq_pow (by norm_num)).const_mul 6),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_sechSq_sq, integral_sechSq_cube]; norm_num

private theorem integral_deriv_sechSq_affine_sq (A χ s : ℝ) (hχ : 0 < χ) :
    (∫ x : ℝ, deriv (fun y : ℝ ↦ A * sechSq (χ * (y + s))) x ^ 2) =
      (16 / 15 : ℝ) * χ * A ^ 2 := by
  rw [show (fun x : ℝ ↦ deriv (fun y : ℝ ↦ A * sechSq (χ * (y + s))) x ^ 2) =
      fun x ↦ (A * χ) ^ 2 * deriv sechSq (χ * (x + s)) ^ 2 from funext fun x ↦ by
      have hx := iteratedDeriv_sechSq_affine A χ s 1 x
      simp only [iteratedDeriv_one, pow_one] at hx; rw [hx, mul_pow],
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun y : ℝ ↦ deriv sechSq (χ * y) ^ 2) s,
    MeasureTheory.Measure.integral_comp_mul_left (fun η : ℝ ↦ deriv sechSq η ^ 2) χ,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hχ), sechSq_deriv_integrals.2.1]; field_simp [hχ.ne']

/-! ### 3. Change-of-Variables Time Derivative and Damped KK-I Momentum Balance -/

/-- Spatial change-of-variables identity for $\eta = \chi(x + s)$ with $\chi > 0$. -/
theorem integral_two_mul_changeVar (u ut : ℝ → ℝ) {χ : ℝ} (hχ : 0 < χ) (s : ℝ) :
    (∫ x : ℝ, 2 * u x * ut x) = (2 / χ) * ∫ η : ℝ, u (η / χ - s) * ut (η / χ - s) := by
  rw [show (fun x : ℝ ↦ 2 * u x * ut x) = fun x ↦ 2 * (u x * ut x) from funext fun _ ↦ by ring,
    MeasureTheory.integral_const_mul,
    show (∫ η : ℝ, u (η / χ - s) * ut (η / χ - s)) = χ * ∫ x : ℝ, u x * ut x by
      rw [MeasureTheory.Measure.integral_comp_div (fun y : ℝ ↦ u (y - s) * ut (y - s)) χ,
        smul_eq_mul, abs_of_pos hχ,
        MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ u y * ut y) s]]
  field_simp [hχ.ne']

/-- Differentiating `solitonMomentum u` under the integral sign via dominated convergence. -/
theorem hasDerivAt_solitonMomentum_of_dominated {u ut : ℝ → ℝ → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {bound : ℝ → ℝ} (hs : s ∈ 𝓝 t₀)
    (hu_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x : ℝ ↦ (u t x) ^ 2))
    (hu_int : Integrable fun x : ℝ ↦ (u t₀ x) ^ 2)
    (hut_meas : AEStronglyMeasurable fun x : ℝ ↦ 2 * u t₀ x * ut t₀ x)
    (h_bound : ∀ᵐ x, ∀ t ∈ s, ‖2 * u t x * ut t x‖ ≤ bound x) (hbound_int : Integrable bound)
    (h_diff : ∀ᵐ x, ∀ t ∈ s, HasDerivAt (fun τ ↦ u τ x) (ut t x) t) :
    HasDerivAt (solitonMomentum u) (∫ x : ℝ, 2 * u t₀ x * ut t₀ x) t₀ := by
  rw [solitonMomentum_def]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun t x ↦ (u t x) ^ 2) (F' := fun t x ↦ 2 * u t x * ut t x)
    hs hu_meas hu_int hut_meas h_bound hbound_int (by
      filter_upwards [h_diff] with x hx t ht; convert (hx t ht).fun_pow 2 using 1; norm_num)).2

/-- Change-of-variables time derivative formula for `solitonMomentum u` when `0 < χ`. -/
theorem solitonMomentum_deriv_changeVar {u ut : ℝ → ℝ → ℝ} {t₀ χ : ℝ}
    {s : Set ℝ} {bound : ℝ → ℝ} (hχ : 0 < χ) (shift : ℝ) (hs : s ∈ 𝓝 t₀)
    (hu_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x : ℝ ↦ (u t x) ^ 2))
    (hu_int : Integrable fun x : ℝ ↦ (u t₀ x) ^ 2)
    (hut_meas : AEStronglyMeasurable fun x : ℝ ↦ 2 * u t₀ x * ut t₀ x)
    (h_bound : ∀ᵐ x, ∀ t ∈ s, ‖2 * u t x * ut t x‖ ≤ bound x) (hbound_int : Integrable bound)
    (h_diff : ∀ᵐ x, ∀ t ∈ s, HasDerivAt (fun τ ↦ u τ x) (ut t x) t) :
    HasDerivAt (solitonMomentum u)
      ((2 / χ) * ∫ η : ℝ, u t₀ (η / χ - shift) * ut t₀ (η / χ - shift)) t₀ := by
  rw [← integral_two_mul_changeVar (u t₀) (ut t₀) hχ shift]
  exact hasDerivAt_solitonMomentum_of_dominated
    hs hu_meas hu_int hut_meas h_bound hbound_int h_diff

/-- True spatial integration-by-parts identities for each piece of the damped KK-I equation. -/
theorem integral_dampedKKI_momentum_parts {f : ℝ → ℝ} (α₀ β : ℝ) (hf : ContDiff ℝ 5 f)
    (hdec : ∀ k ≤ 4, Tendsto (iteratedDeriv k f) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv k f) atBot (𝓝 0))
    (hint0 : Integrable fun x ↦ f x ^ 2) (hint1 : Integrable fun x ↦ deriv f x ^ 2)
    (hint2 : Integrable fun x ↦ f x * iteratedDeriv 2 f x)
    (hint3 : Integrable fun x ↦ deriv f x ^ 3)
    (hint4 : Integrable fun x ↦ (4 * f x ^ 2 * deriv f x) * (2 * f x))
    (hint5 : Integrable fun x ↦ (-(75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x -
      15 * f x * iteratedDeriv 3 f x) * (2 * f x))
    (hint6 : Integrable fun x ↦ iteratedDeriv 5 f x * (2 * f x)) :
    (∫ x : ℝ, (4 * f x ^ 2 * deriv f x) * (2 * f x)) = 0 ∧
      (∫ x : ℝ, iteratedDeriv 5 f x * (2 * f x)) = 0 ∧
      (∫ x : ℝ, (-(75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x -
        15 * f x * iteratedDeriv 3 f x) * (2 * f x)) =
        (15 / 2 : ℝ) * (∫ x : ℝ, deriv f x ^ 3) ∧
      (∫ x : ℝ, (α₀ * f x + β * iteratedDeriv 2 f x) * (2 * f x)) =
        2 * α₀ * (∫ x : ℝ, f x ^ 2) - 2 * β * (∫ x : ℝ, deriv f x ^ 2) := by
  obtain ⟨ht0, hb0⟩ := hdec 0 (by norm_num); rw [iteratedDeriv_zero] at ht0 hb0
  obtain ⟨ht1, hb1⟩ := hdec 1 (by norm_num); rw [iteratedDeriv_one] at ht1 hb1
  have hd0 : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x ↦ (hf.differentiable (by norm_num) x).hasDerivAt
  have hd1 : ∀ x, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := fun x ↦ by
    simpa [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiff hf (m := 1) (by norm_num) x
  let G5 : ℝ → ℝ := fun y ↦ 2 * f y * iteratedDeriv 4 f y -
    2 * deriv f y * iteratedDeriv 3 f y + iteratedDeriv 2 f y ^ 2
  have h5d : ∀ x, HasDerivAt G5 (iteratedDeriv 5 f x * (2 * f x)) x := fun x ↦ by
    convert ((((hd0 x).const_mul 2).mul (hasDerivAt_iteratedDeriv_of_contDiff hf (m := 4)
      (by norm_num) x)).sub (((hd1 x).const_mul 2).mul (hasDerivAt_iteratedDeriv_of_contDiff hf
      (m := 3) (by norm_num) x))).add ((hasDerivAt_iteratedDeriv_of_contDiff hf (m := 2)
      (by norm_num) x).fun_pow 2) using 1; norm_num; ring
  have h5b : Tendsto G5 atBot (𝓝 0) := by
    simpa [G5] using (((hb0.const_mul 2).mul (hdec 4 (by norm_num)).2).sub
      ((hb1.const_mul 2).mul (hdec 3 (by norm_num)).2)).add ((hdec 2 (by norm_num)).2.pow 2)
  have h5t : Tendsto G5 atTop (𝓝 0) := by
    simpa [G5] using (((ht0.const_mul 2).mul (hdec 4 (by norm_num)).1).sub
      ((ht1.const_mul 2).mul (hdec 3 (by norm_num)).1)).add ((hdec 2 (by norm_num)).1.pow 2)
  refine ⟨integral_zero_of_hasDerivAt (fun x ↦ by
      convert (((hd0 x).fun_pow 4).const_mul 2) using 1; norm_num; ring) hint4
      (by simpa using (hb0.pow 4).const_mul 2) (by simpa using (ht0.pow 4).const_mul 2),
    integral_zero_of_hasDerivAt h5d hint6 h5b h5t, ?_, ?_⟩
  · let G3 : ℝ → ℝ := fun y ↦ -30 * f y ^ 2 * iteratedDeriv 2 f y -
      (15 / 2 : ℝ) * f y * deriv f y ^ 2
    have h3d (x : ℝ) : HasDerivAt G3 ((-(75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x -
        15 * f x * iteratedDeriv 3 f x) * (2 * f x) - (15 / 2 : ℝ) * deriv f x ^ 3) x := by
      convert ((((hd0 x).fun_pow 2).const_mul (-30)).mul (hasDerivAt_iteratedDeriv_of_contDiff hf
        (m := 2) (by norm_num) x)).sub
        (((hd0 x).const_mul (15 / 2)).mul ((hd1 x).fun_pow 2)) using 1; norm_num; ring
    have h3b : Tendsto G3 atBot (𝓝 0) := by
      simpa [G3] using (((hb0.pow 2).const_mul (-30)).mul (hdec 2 (by norm_num)).2).sub
        ((hb0.const_mul (15 / 2)).mul (hb1.pow 2))
    have h3t : Tendsto G3 atTop (𝓝 0) := by
      simpa [G3] using (((ht0.pow 2).const_mul (-30)).mul (hdec 2 (by norm_num)).1).sub
        ((ht0.const_mul (15 / 2)).mul (ht1.pow 2))
    have hz := integral_zero_of_hasDerivAt h3d (hint5.sub (hint3.const_mul (15 / 2 : ℝ))) h3b h3t
    rw [MeasureTheory.integral_sub hint5 (hint3.const_mul (15 / 2 : ℝ)),
      MeasureTheory.integral_const_mul] at hz; linarith
  · have hz := integral_zero_of_hasDerivAt (fun x ↦ by convert (hd0 x).mul (hd1 x) using 1; ring :
        ∀ x, HasDerivAt (fun y : ℝ ↦ f y * deriv f y) (deriv f x ^ 2 + f x * iteratedDeriv 2 f x)
          x) (hint1.add hint2) (by simpa using hb0.mul hb1) (by simpa using ht0.mul ht1)
    rw [MeasureTheory.integral_add hint1 hint2] at hz
    have hibp : (∫ x : ℝ, f x * iteratedDeriv 2 f x) = -(∫ x : ℝ, deriv f x ^ 2) := by linarith
    rw [show (fun x : ℝ ↦ (α₀ * f x + β * iteratedDeriv 2 f x) * (2 * f x)) =
        fun x ↦ (2 * α₀) * f x ^ 2 + (2 * β) * (f x * iteratedDeriv 2 f x) from
        funext fun _ ↦ by ring,
      MeasureTheory.integral_add (hint0.const_mul _) (hint2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hibp]; ring

/-- True spatial PDE momentum balance identity for the damped KK-I equation. -/
theorem integral_dampedKKI_momentum_rhs {f : ℝ → ℝ} (α₀ β : ℝ) (hf : ContDiff ℝ 5 f)
    (hdec : ∀ k ≤ 4, Tendsto (iteratedDeriv k f) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv k f) atBot (𝓝 0))
    (hint0 : Integrable fun x ↦ f x ^ 2) (hint1 : Integrable fun x ↦ deriv f x ^ 2)
    (hint2 : Integrable fun x ↦ f x * iteratedDeriv 2 f x)
    (hint3 : Integrable fun x ↦ deriv f x ^ 3)
    (hint4 : Integrable fun x ↦ (4 * f x ^ 2 * deriv f x) * (2 * f x))
    (hint5 : Integrable fun x ↦ (-(75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x -
      15 * f x * iteratedDeriv 3 f x) * (2 * f x))
    (hint6 : Integrable fun x ↦ iteratedDeriv 5 f x * (2 * f x)) :
    (∫ x : ℝ, (α₀ * f x + β * iteratedDeriv 2 f x -
      (4 * f x ^ 2 * deriv f x - (75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x -
        15 * f x * iteratedDeriv 3 f x + iteratedDeriv 5 f x)) * (2 * f x)) =
      2 * α₀ * (∫ x : ℝ, f x ^ 2) - 2 * β * (∫ x : ℝ, deriv f x ^ 2) -
        (15 / 2 : ℝ) * (∫ x : ℝ, deriv f x ^ 3) := by
  obtain ⟨h2, h4, h3, h1⟩ := integral_dampedKKI_momentum_parts α₀ β hf hdec
    hint0 hint1 hint2 hint3 hint4 hint5 hint6
  let g0 : ℝ → ℝ := fun x ↦ (α₀ * f x + β * iteratedDeriv 2 f x) * (2 * f x)
  let g1 : ℝ → ℝ := fun x ↦ (4 * f x ^ 2 * deriv f x) * (2 * f x)
  let g2 : ℝ → ℝ := fun x ↦
    (-(75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x - 15 * f x * iteratedDeriv 3 f x) * (2 * f x)
  have i0 : Integrable g0 := ((hint0.const_mul (2 * α₀)).add (hint2.const_mul (2 * β))).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp [g0, Pi.add_apply]; ring)
  have i1 : Integrable fun x ↦ g0 x - g1 x := i0.sub hint4
  have i2 : Integrable fun x ↦ (g0 x - g1 x) - g2 x := i1.sub hint5
  rw [show (fun x : ℝ ↦ (α₀ * f x + β * iteratedDeriv 2 f x -
      (4 * f x ^ 2 * deriv f x - (75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x -
        15 * f x * iteratedDeriv 3 f x + iteratedDeriv 5 f x)) * (2 * f x)) =
      fun x ↦ ((g0 x - g1 x) - g2 x) - iteratedDeriv 5 f x * (2 * f x) from
      funext fun _ ↦ by dsimp [g0, g1, g2]; ring,
    MeasureTheory.integral_sub i2 hint6, MeasureTheory.integral_sub i1 hint5,
    MeasureTheory.integral_sub i0 hint4]
  dsimp [g0, g1, g2] at h1 h2 h3 ⊢; rw [h1, h2, h3, h4]; ring

/-- Odd symmetry kills $\int_{-\infty}^{\infty} (f')^3 \, dx$ whenever $f$ is symmetric about
some point $x_0$. -/
theorem integral_deriv_cube_eq_zero_of_even_shift {f : ℝ → ℝ} (x₀ : ℝ)
    (heven : ∀ y : ℝ, f (x₀ + y) = f (x₀ - y)) : (∫ x : ℝ, deriv f x ^ 3) = 0 := by
  have hshift : (∫ x : ℝ, deriv f x ^ 3) = ∫ y : ℝ, deriv f (x₀ + y) ^ 3 :=
    (MeasureTheory.integral_add_left_eq_self (fun y : ℝ ↦ deriv f y ^ 3) x₀).symm
  have hodd : ∀ y : ℝ, deriv f (x₀ - y) = -deriv f (x₀ + y) := fun y ↦ by
    have hd := congrArg (fun g : ℝ → ℝ ↦ deriv g (x₀ + y)) (funext fun z : ℝ ↦ heven (z - x₀) :
      (fun z ↦ f (x₀ + (z - x₀))) = fun z ↦ f (x₀ - (z - x₀)))
    rw [show (fun z ↦ f (x₀ + (z - x₀))) = f from funext fun _ ↦ by ring_nf,
      show (fun z ↦ f (x₀ - (z - x₀))) = fun z ↦ f (2 * x₀ - z) from
        funext fun _ ↦ by ring_nf, deriv_comp_const_sub] at hd
    ring_nf at hd ⊢; linarith
  have hneg : (∫ y : ℝ, deriv f (x₀ + y) ^ 3) = -(∫ y : ℝ, deriv f (x₀ + y) ^ 3) := by
    calc _ = ∫ y : ℝ, deriv f (x₀ + (-y)) ^ 3 :=
          (MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦ deriv f (x₀ + y) ^ 3) volume).symm
      _ = ∫ y : ℝ, -(deriv f (x₀ + y) ^ 3) := by
          congr 1; funext y; rw [show x₀ + (-y) = x₀ - y by ring, hodd y]; ring
      _ = -(∫ y : ℝ, deriv f (x₀ + y) ^ 3) := MeasureTheory.integral_neg _
  linarith

/-- True momentum time derivative for any smooth rapidly decaying `IsDampedKKISolution`. -/
theorem dampedKKISolution_momentum_deriv {α : ℝ → ℝ} {β : ℝ} {u : ℝ → ℝ → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {bound : ℝ → ℝ} (hsol : IsDampedKKISolution α β u) (hs : s ∈ 𝓝 t₀)
    (hu_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x : ℝ ↦ (u t x) ^ 2))
    (hu_int : Integrable fun x : ℝ ↦ (u t₀ x) ^ 2)
    (hut_meas : AEStronglyMeasurable fun x : ℝ ↦ 2 * u t₀ x * deriv (fun τ ↦ u τ x) t₀)
    (h_bound : ∀ᵐ x, ∀ t ∈ s, ‖2 * u t x * deriv (fun τ ↦ u τ x) t‖ ≤ bound x)
    (hbound_int : Integrable bound)
    (hdec : ∀ k ≤ 4, Tendsto (iteratedDeriv k (u t₀)) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv k (u t₀)) atBot (𝓝 0))
    (hint1 : Integrable fun x : ℝ ↦ deriv (u t₀) x ^ 2)
    (hint2 : Integrable fun x : ℝ ↦ u t₀ x * iteratedDeriv 2 (u t₀) x)
    (hint3 : Integrable fun x : ℝ ↦ deriv (u t₀) x ^ 3)
    (hint4 : Integrable fun x : ℝ ↦ (4 * u t₀ x ^ 2 * deriv (u t₀) x) * (2 * u t₀ x))
    (hint5 : Integrable fun x : ℝ ↦ (-(75 / 2 : ℝ) * deriv (u t₀) x * iteratedDeriv 2 (u t₀) x -
      15 * u t₀ x * iteratedDeriv 3 (u t₀) x) * (2 * u t₀ x))
    (hint6 : Integrable fun x : ℝ ↦ iteratedDeriv 5 (u t₀) x * (2 * u t₀ x)) :
    deriv (solitonMomentum u) t₀ =
      2 * α t₀ * solitonMomentum u t₀ - 2 * β * (∫ x : ℝ, deriv (u t₀) x ^ 2) -
        (15 / 2 : ℝ) * (∫ x : ℝ, deriv (u t₀) x ^ 3) := by
  rw [isDampedKKISolution_iff] at hsol
  have hd := (hasDerivAt_solitonMomentum_of_dominated hs hu_meas hu_int hut_meas
    h_bound hbound_int (Filter.Eventually.of_forall fun x t _ ↦ (hsol.1 t x).hasDerivAt)).deriv
  rw [hd, show (fun x : ℝ ↦ 2 * u t₀ x * deriv (fun τ ↦ u τ x) t₀) = fun x ↦
      (α t₀ * u t₀ x + β * iteratedDeriv 2 (u t₀) x - (4 * u t₀ x ^ 2 * deriv (u t₀) x -
        (75 / 2 : ℝ) * deriv (u t₀) x * iteratedDeriv 2 (u t₀) x -
        15 * u t₀ x * iteratedDeriv 3 (u t₀) x + iteratedDeriv 5 (u t₀) x)) * (2 * u t₀ x) from
      funext fun x ↦ by
        have hres := hsol.2.2 t₀ x; rw [dampedKKIResidual_apply, kkIResidual_apply] at hres
        linear_combination (2 * u t₀ x) * hres,
    solitonMomentum_apply]
  exact integral_dampedKKI_momentum_rhs (α t₀) β (hsol.2.1 t₀) hdec
    hu_int hint1 hint2 hint3 hint4 hint5 hint6

/-- Vanishing of $\int (f')^3$ and exact momentum balance RHS for
$f(x) = A \mathrm{sech}^2(\chi(x + s))$ with $\chi > 0$. -/
theorem integral_sechSq_profile_momentum_rhs (α₀ β A χ s : ℝ) (hχ : 0 < χ) :
    (∫ x : ℝ, deriv (fun y : ℝ ↦ A * sechSq (χ * (y + s))) x ^ 3) = 0 ∧
      2 * α₀ * (∫ x : ℝ, (A * sechSq (χ * (x + s))) ^ 2) -
        2 * β * (∫ x : ℝ, deriv (fun y : ℝ ↦ A * sechSq (χ * (y + s))) x ^ 2) =
        (8 / 3 : ℝ) * α₀ * A ^ 2 / χ - (32 / 15 : ℝ) * β * χ * A ^ 2 := by
  refine ⟨integral_deriv_cube_eq_zero_of_even_shift (-s) fun y ↦ by
    rw [show χ * (-s + y + s) = χ * y by ring,
      show χ * (-s - y + s) = -(χ * y) by ring, sechSq_neg], ?_⟩
  rw [show (∫ x : ℝ, (A * sechSq (χ * (x + s))) ^ 2) = (4 / 3 : ℝ) * A ^ 2 / χ by
      rw [show (fun x : ℝ ↦ (A * sechSq (χ * (x + s))) ^ 2) =
          fun x ↦ (sechSqProfile (fun _ ↦ A) (fun _ ↦ χ) (fun _ ↦ s) 1 x) ^ 2 from
          funext fun x ↦ by rw [sechSqProfile_apply]; ring_nf,
        ← solitonMomentum_apply, sechSqProfile_momentum (fun _ ↦ A) (fun _ ↦ χ) (fun _ ↦ s) hχ],
    integral_deriv_sechSq_affine_sq A χ s hχ]; ring

private theorem integral_dampedKKI_sechSq_affine (α₀ β A χ s : ℝ) (hχ : 0 < χ) :
    let f : ℝ → ℝ := fun x ↦ A * sechSq (χ * (x + s))
    (∫ x : ℝ, (α₀ * f x + β * iteratedDeriv 2 f x -
      (4 * f x ^ 2 * deriv f x - (75 / 2 : ℝ) * deriv f x * iteratedDeriv 2 f x -
        15 * f x * iteratedDeriv 3 f x + iteratedDeriv 5 f x)) * (2 * f x)) =
      (8 / 3 : ℝ) * α₀ * A ^ 2 / χ - (32 / 15 : ℝ) * β * χ * A ^ 2 := by
  intro f
  have hsech : Integrable fun x : ℝ ↦ sechSq (χ * (x + s)) :=
    ((integrable_comp_smul_iff (μ := volume) sechSq hχ.ne').mpr integrable_sechSq).comp_add_right
      s
  have hcont : ContDiff ℝ 5 f := contDiff_sechSq_affine A χ s
  have hle : ∀ {m}, m ≤ 5 →
      ∀ x, ‖iteratedDeriv m f x‖ ≤ |A * χ ^ m| * 1232 * sechSq (χ * (x + s)) := fun {m} hm x ↦ by
    rw [iteratedDeriv_sechSq_affine A χ s m x, Real.norm_eq_abs, abs_mul]
    have h1 := abs_iteratedDeriv_sechSq_le hm (χ * (x + s)); rw [Real.norm_eq_abs] at h1
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
  have hbm (m : ℕ) (hm : m ≤ 5) (h g : ℝ → ℝ) (C : ℝ) (hc : Continuous h)
      (hb : ∀ x, |h x| ≤ C) (heq : ∀ x, h x * iteratedDeriv m f x = g x) : Integrable g :=
    (((hsech.const_mul (|A * χ ^ m| * 1232)).mono'
      (hcont.continuous_iteratedDeriv _ (by exact_mod_cast hm)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hle hm))).bdd_mul hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))).congr
      (Filter.Eventually.of_forall heq)
  have hc0 : Continuous f := hcont.continuous
  have hc1 : Continuous (deriv f) :=
    (hcont.continuous_iteratedDeriv 1 (by norm_num)).congr fun _ ↦ by simp [iteratedDeriv_one]
  have hf0 : ∀ x, |f x| ≤ |A| := fun x ↦ by
    rw [abs_mul, abs_of_nonneg (sechSq_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg A) (sechSq_le_one _)
  have hf1 : ∀ x, |deriv f x| ≤ |A * χ ^ 1| * 1232 := fun x ↦ by
    have := hle (m := 1) (by norm_num) x; rw [iteratedDeriv_one, Real.norm_eq_abs] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) (sechSq_le_one _))
  obtain ⟨hcube, hrhs⟩ := integral_sechSq_profile_momentum_rhs α₀ β A χ s hχ
  rw [integral_dampedKKI_momentum_rhs α₀ β hcont
      (fun m hm ↦ tendsto_iteratedDeriv_sechSq_affine A χ s hχ (Nat.le_succ_of_le hm))
      (hbm 0 (by norm_num) f _ |A| hc0 hf0 fun _ ↦ by simp [iteratedDeriv_zero, sq])
      (hbm 1 (by norm_num) (deriv f) _ _ hc1 hf1 fun _ ↦ by simp [iteratedDeriv_one, sq])
      (hbm 2 (by norm_num) f _ |A| hc0 hf0 fun _ ↦ rfl)
      (hbm 1 (by norm_num) (fun x ↦ deriv f x ^ 2) _ _ (by fun_prop)
        (fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf1 x) 2)
        fun _ ↦ by rw [iteratedDeriv_one]; ring)
      (hbm 1 (by norm_num) (fun x ↦ 8 * f x ^ 3) _ (8 * |A| ^ 3) (by fun_prop)
        (fun x ↦ by rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num)]
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf0 x) 3)
                      (by norm_num))
        fun _ ↦ by rw [iteratedDeriv_one]; ring)
      ((hbm 2 (by norm_num) (fun x ↦ -75 * f x * deriv f x) _ (75 * |A| * (|A * χ ^ 1| * 1232))
          (by fun_prop) (fun x ↦ by
            rw [abs_mul, abs_mul, show |(-75 : ℝ)| = 75 by norm_num]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hf0 x) (by norm_num)) (hf1 x)
              (abs_nonneg _) (by positivity)) fun _ ↦ rfl).sub
        (hbm 3 (by norm_num) (fun x ↦ 30 * f x ^ 2) _ (30 * |A| ^ 2) (by fun_prop)
          (fun x ↦ by rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num)]
                      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf0 x) 2)
                        (by norm_num)) fun _ ↦ rfl) |>.congr
        (Filter.Eventually.of_forall fun x ↦ by dsimp [Pi.sub_apply]; ring))
      (hbm 5 le_rfl (fun x ↦ 2 * f x) _ (2 * |A|) (hc0.const_mul 2)
        (fun x ↦ by rw [abs_mul, abs_of_nonneg (by norm_num)]
                    exact mul_le_mul_of_nonneg_left (hf0 x) (by norm_num)) fun _ ↦ by ring),
    hcube, mul_zero, sub_zero, hrhs]

/-- True spatial damped KK-I RHS integral evaluated at `paperSolitonAnsatz k t` (`0 < k t`). -/
theorem integral_dampedKKI_paperSolitonAnsatz (α₀ β : ℝ) {k : ℝ → ℝ} {t : ℝ} (hk : 0 < k t) :
    (∫ x : ℝ, (α₀ * paperSolitonAnsatz k t x +
      β * iteratedDeriv 2 (paperSolitonAnsatz k t) x -
      (4 * paperSolitonAnsatz k t x ^ 2 * deriv (paperSolitonAnsatz k t) x -
        (75 / 2 : ℝ) * deriv (paperSolitonAnsatz k t) x *
          iteratedDeriv 2 (paperSolitonAnsatz k t) x -
        15 * paperSolitonAnsatz k t x * iteratedDeriv 3 (paperSolitonAnsatz k t) x +
        iteratedDeriv 5 (paperSolitonAnsatz k t) x)) * (2 * paperSolitonAnsatz k t x)) =
      (32 / 3 : ℝ) * α₀ * (k t) ^ (8 / 3 : ℝ) - (128 / 15 : ℝ) * β * (k t) ^ (10 / 3 : ℝ) := by
  rw [show paperSolitonAnsatz k t = fun x ↦ (-2 * k t ^ (3 / 2 : ℝ)) *
      sechSq (k t ^ (1 / 3 : ℝ) * (x + k t ^ 2 / 4 * t)) from
      funext fun x ↦ by rw [paperSolitonAnsatz_apply],
    integral_dampedKKI_sechSq_affine α₀ β _ _ _ (Real.rpow_pos_of_pos hk _),
    show (8 / 3 : ℝ) * α₀ * (-2 * k t ^ (3 / 2 : ℝ)) ^ 2 / k t ^ (1 / 3 : ℝ) -
      32 / 15 * β * k t ^ (1 / 3 : ℝ) * (-2 * k t ^ (3 / 2 : ℝ)) ^ 2 =
      8 / 3 * α₀ * ((-2 * k t ^ (3 / 2 : ℝ)) ^ 2 / k t ^ (1 / 3 : ℝ)) -
      32 / 15 * β * (k t ^ (1 / 3 : ℝ) * (-2 * k t ^ (3 / 2 : ℝ)) ^ 2) by ring,
    paperSoliton_div hk, paperSoliton_mul hk]; ring

/-- Equating the true momentum derivative of `paperSolitonAnsatz k` (`0 < k t`) to the true
damped KK-I momentum rate is equivalent to
$k'(t) = \frac{3}{4}\alpha(t)k(t) - \frac{3}{5}\beta k(t)^{5/3}$. -/
theorem paperSolitonAnsatz_momentum_deriv_iff {α : ℝ → ℝ} {β : ℝ} {k : ℝ → ℝ} {k' t : ℝ}
    (hkt : 0 < k t) (hk : HasDerivAt k k' t) :
    deriv (solitonMomentum (paperSolitonAnsatz k)) t =
        (32 / 3 : ℝ) * α t * (k t) ^ (8 / 3 : ℝ) - (128 / 15 : ℝ) * β * (k t) ^ (10 / 3 : ℝ) ↔
      k' = (3 / 4 : ℝ) * α t * k t - (3 / 5 : ℝ) * β * (k t) ^ (5 / 3 : ℝ) := by
  rw [deriv_paperSolitonAnsatz_momentum hkt hk]
  have h8 : (k t) ^ (8 / 3 : ℝ) = (k t) ^ (5 / 3 : ℝ) * k t := by
    conv_rhs => rhs; rw [← Real.rpow_one (k t)]
    rw [← Real.rpow_add hkt]; congr 1; norm_num
  have h10 : (k t) ^ (10 / 3 : ℝ) = (k t) ^ (5 / 3 : ℝ) * (k t) ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_add hkt]; congr 1; norm_num
  rw [h8, h10]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
  exact mul_left_cancel₀ (by positivity : (128 / 9 : ℝ) * (k t) ^ (5 / 3 : ℝ) ≠ 0) (by
    linear_combination h)

/-! ### 4. Repaired Momentum Riccati Solution and $O(\beta^2)$ Binomial Error Bound -/

/-- Initial value `riccatiBernoulliRepaired α β k₀ 0 = k₀`. -/
theorem riccatiBernoulliRepaired_zero (α : ℝ → ℝ) (β k₀ : ℝ) :
    riccatiBernoulliRepaired α β k₀ 0 = k₀ := by
  rw [riccatiBernoulliRepaired_apply, riccatiDenomIntegral_zero, expIntegralFactor_zero]; ring

/-- Including `k₀` in the denominator yields an exact `IsMomentumRiccatiSolution` on every open
set where $1 + \frac{4}{5}\beta k_0 F(t) \neq 0$. -/
theorem isMomentumRiccatiSolution_riccatiBernoulliRepaired {α : ℝ → ℝ} (hα : Continuous α)
    (β k₀ : ℝ) {s : Set ℝ} (hs : IsOpen s)
    (hdenom : ∀ t ∈ s, 1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t ≠ 0) :
    IsMomentumRiccatiSolution α β (riccatiBernoulliRepaired α β k₀) s := by
  have hd : ∀ t ∈ s, HasDerivAt (riccatiBernoulliRepaired α β k₀)
      (α t * riccatiBernoulliRepaired α β k₀ t -
        (4 / 5 : ℝ) * β * (riccatiBernoulliRepaired α β k₀ t) ^ 2) t := fun t ht ↦ by
    have hD : HasDerivAt (fun τ ↦ 1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α τ)
        ((4 / 5 : ℝ) * β * k₀ * expIntegralFactor α t) t := by
      simpa using
        ((hasDerivAt_riccatiDenomIntegral hα t).const_mul ((4 / 5 : ℝ) * β * k₀)).const_add 1
    have hinv : HasDerivAt (fun τ ↦ (1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α τ)⁻¹)
        (-((4 / 5 : ℝ) * β * k₀ * expIntegralFactor α t) /
          (1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t) ^ 2) t := hD.inv (hdenom t ht)
    refine ((((hasDerivAt_expIntegralFactor hα t).const_mul k₀).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ riccatiBernoulliRepaired_apply α β k₀ τ)).congr_deriv
      ?_
    have hnz := hdenom t ht; rw [riccatiBernoulliRepaired_apply]; field_simp [hnz]; ring
  rw [isMomentumRiccatiSolution_iff]
  exact ⟨hs, fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt,
    fun t ht ↦ (hd t ht).deriv⟩

/-- Exact algebraic discrepancy between `riccatiBernoulliRepaired` and `riccatiBinomialApprox`. -/
theorem riccatiBinomialApprox_sub_repaired (α : ℝ → ℝ) (β k₀ t : ℝ)
    (hdenom : 1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t ≠ 0) :
    riccatiBernoulliRepaired α β k₀ t - riccatiBinomialApprox α β k₀ t =
      k₀ * expIntegralFactor α t * ((4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t) ^ 2 *
        (1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t)⁻¹ := by
  rw [riccatiBernoulliRepaired_apply, riccatiBinomialApprox_apply]
  set x := (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t; field_simp [hdenom]; ring

/-- Quadratic $O(\beta^2)$ error bound for `riccatiBinomialApprox` whenever
$|\frac{4}{5}\beta k_0 F(t)| \le \frac{1}{2}$. -/
theorem riccatiBinomialApprox_sub_repaired_bound (α : ℝ → ℝ) (β k₀ t : ℝ)
    (hle : |(4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t| ≤ 1 / 2) :
    |riccatiBernoulliRepaired α β k₀ t - riccatiBinomialApprox α β k₀ t| ≤
      (32 / 25 : ℝ) * |k₀| ^ 3 * expIntegralFactor α t *
        riccatiDenomIntegral α t ^ 2 * β ^ 2 := by
  have hx_low : 1 / 2 ≤ 1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t := by
    linarith [(abs_le.mp hle).1]
  have hinv : |(1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t)⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  rw [riccatiBinomialApprox_sub_repaired α β k₀ t (by linarith), abs_mul, abs_mul, abs_mul,
    abs_of_pos (expIntegralFactor_pos α t), abs_sq]
  refine (mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg (abs_nonneg _)
    (expIntegralFactor_pos α t).le) (sq_nonneg _))).trans_eq ?_
  ring_nf; rw [← sq_abs k₀]; ring

/-! ### 5. Standing-Hypothesis Non-Vacuity and Case 2 Refutations -/

/-- Non-vacuity witness for the damped/forced momentum Riccati ODE (`α ≠ 0`, `β ≠ 0`, `k₀ > 0`)
and smooth rapidly decaying time-varying `paperSolitonAnsatz` profile. -/
theorem standingHypotheses_nonvacuous_solitonMomentum :
    ∃ (α : ℝ → ℝ) (β k₀ : ℝ),
      (∀ t : ℝ, α t ≠ 0) ∧ β ≠ 0 ∧ 0 < k₀ ∧
        IsMomentumRiccatiSolution α β (riccatiBernoulliRepaired α β k₀) Set.univ ∧
        riccatiBernoulliRepaired α β k₀ 0 = k₀ ∧
        (∀ t : ℝ, 0 < riccatiBernoulliRepaired α β k₀ t) ∧
        (∀ t : ℝ, ContDiff ℝ 5
          (paperSolitonAnsatz (riccatiBernoulliRepaired α β k₀) t)) ∧
        (∀ t : ℝ, ∀ m ≤ 5,
          Tendsto (iteratedDeriv m
            (paperSolitonAnsatz (riccatiBernoulliRepaired α β k₀) t)) atTop (𝓝 0) ∧
            Tendsto (iteratedDeriv m
              (paperSolitonAnsatz (riccatiBernoulliRepaired α β k₀) t)) atBot (𝓝 0)) ∧
        (∀ t : ℝ, 0 < solitonMomentum
          (paperSolitonAnsatz (riccatiBernoulliRepaired α β k₀)) t) := by
  let α : ℝ → ℝ := fun _ ↦ 1
  let β : ℝ := 1 / 2
  let k₀ : ℝ := 1
  let k : ℝ → ℝ := riccatiBernoulliRepaired α β k₀
  have hF : ∀ t : ℝ, riccatiDenomIntegral α t = Real.exp t - 1 := fun t ↦ by
    have hE : expIntegralFactor α = Real.exp :=
      funext fun s ↦ by rw [expIntegralFactor_apply]; simp [α]
    rw [riccatiDenomIntegral_apply, hE, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn.intervalIntegrable,
      Real.exp_zero]
  have hden : ∀ t : ℝ, 0 < 1 + (4 / 5 : ℝ) * β * k₀ * riccatiDenomIntegral α t := fun t ↦ by
    rw [hF t]; dsimp [β, k₀]; linarith [Real.exp_pos t]
  have hk_pos : ∀ t : ℝ, 0 < k t := fun t ↦ by
    dsimp [k]; rw [riccatiBernoulliRepaired_apply]
    exact mul_pos (mul_pos (by norm_num [k₀]) (expIntegralFactor_pos α t)) (inv_pos.mpr (hden t))
  have hrew : ∀ t : ℝ, paperSolitonAnsatz k t = fun x ↦
      (-2 * k t ^ (3 / 2 : ℝ)) * sechSq (k t ^ (1 / 3 : ℝ) * (x + k t ^ 2 / 4 * t)) :=
    fun t ↦ funext fun x ↦ by rw [paperSolitonAnsatz_apply]
  refine ⟨α, β, k₀, fun _ ↦ by norm_num, by norm_num, by norm_num,
    isMomentumRiccatiSolution_riccatiBernoulliRepaired continuous_const β k₀ isOpen_univ
      fun t _ ↦ (hden t).ne',
    riccatiBernoulliRepaired_zero α β k₀, hk_pos,
    fun t ↦ by rw [hrew t]; exact contDiff_sechSq_affine _ _ _,
    fun t m hm ↦ by
      rw [hrew t]
      exact tendsto_iteratedDeriv_sechSq_affine _ _ _ (Real.rpow_pos_of_pos (hk_pos t) _) hm,
    fun t ↦ by
      rw [paperSolitonAnsatz_momentum k (hk_pos t)]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (hk_pos t) _)⟩

/-- No nonzero constant-parameter `sech^2` profile solves the unperturbed KK-I equation. -/
theorem not_isKKISolution_sechSqProfile {A χ V : ℝ} (hA : A ≠ 0) (hχ : χ ≠ 0) :
    ¬ IsKKISolution (sechSqProfile (fun _ ↦ A) (fun _ ↦ χ) (fun _ ↦ V)) := by
  intro hsol; rw [isKKISolution_iff] at hsol
  have hres : ∀ x : ℝ, kkIResidual (sechSqProfile (fun _ ↦ A) (fun _ ↦ χ) (fun _ ↦ V)) 0 x =
      A * χ * Real.tanh (χ * x) * sechSq (χ * x) * ((-2 * V - 32 * χ ^ 4) +
        (420 * A * χ ^ 2 + 480 * χ ^ 4) * sechSq (χ * x) +
        (-8 * A ^ 2 - 810 * A * χ ^ 2 - 720 * χ ^ 4) * sechSq (χ * x) ^ 2) := fun x ↦ by
    rw [kkIResidual_apply]
    have hxt : HasDerivAt (fun s ↦ sechSqProfile (fun _ ↦ A) (fun _ ↦ χ) (fun _ ↦ V) s x)
        (A * χ * V * deriv sechSq (χ * x)) 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ χ * (x + V * s)) (χ * V) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul V).const_add x |>.const_mul χ
      convert ((hasDerivAt_sechSq (χ * (x + V * 0))).comp 0 harg).const_mul A using 1
      · funext s; rw [sechSqProfile_apply]; rfl
      · rw [mul_zero, add_zero, ← deriv_sechSq_eq]; ring
    have hsp : (sechSqProfile (fun _ ↦ A) (fun _ ↦ χ) (fun _ ↦ V)) 0 =
        fun y : ℝ ↦ A * sechSq (χ * (y + 0)) := funext fun y ↦ by
          rw [sechSqProfile_apply]; ring_nf
    have hd1 := iteratedDeriv_sechSq_affine A χ 0 1 x
    simp only [iteratedDeriv_one] at hd1; rw [pow_one, add_zero, ← hsp] at hd1
    rw [hxt.deriv, hd1, sechSqProfile_apply, mul_zero, add_zero, hsp,
      iteratedDeriv_sechSq_affine A χ 0 2 x, iteratedDeriv_sechSq_affine A χ 0 3 x,
      iteratedDeriv_sechSq_affine A χ 0 5 x, add_zero, deriv_sechSq_eq, iteratedDeriv_two_sechSq,
      iteratedDeriv_three_sechSq, iteratedDeriv_five_sechSq]; ring
  have hpoly : ∀ r : ℝ, 1 < r → (-2 * V - 32 * χ ^ 4) +
      (420 * A * χ ^ 2 + 480 * χ ^ 4) * ((r + r⁻¹) / 2)⁻¹ ^ 2 +
      (-8 * A ^ 2 - 810 * A * χ ^ 2 - 720 * χ ^ 4) * (((r + r⁻¹) / 2)⁻¹ ^ 2) ^ 2 = 0 := by
    intro r hr; let x := Real.log r / χ
    have hcosh : Real.cosh (χ * x) = (r + r⁻¹) / 2 := by
      rw [show χ * x = Real.log r by simp [x, mul_div_cancel₀ _ hχ],
        Real.cosh_eq, Real.exp_neg, Real.exp_log (by linarith)]
    have hsech : sechSq (χ * x) = ((r + r⁻¹) / 2)⁻¹ ^ 2 := by rw [sechSq_apply, hcosh]
    have hcr : 1 < (r + r⁻¹) / 2 := by
      nlinarith [inv_lt_one_of_one_lt₀ hr, mul_inv_cancel₀ (by linarith : r ≠ 0)]
    have htanh : Real.tanh (χ * x) ≠ 0 := fun ht0 ↦ by
      have h := one_sub_tanh_sq_eq_sechSq (χ * x); rw [ht0, hsech] at h
      nlinarith [inv_lt_one_of_one_lt₀ hcr, inv_pos.mpr (by linarith : 0 < (r + r⁻¹) / 2)]
    rcases mul_eq_zero.mp (by rw [← hres x]; exact hsol.2.2 0 x) with hp | hq
    · exact absurd hp (mul_ne_zero (mul_ne_zero (mul_ne_zero hA hχ) htanh) (sechSq_pos _).ne')
    · rwa [← hsech]
  have hp2 := hpoly 2 (by norm_num); have hp3 := hpoly 3 (by norm_num)
  have hp4 := hpoly 4 (by norm_num); norm_num at hp2 hp3 hp4
  have hc2 : -8 * A ^ 2 - 810 * A * χ ^ 2 - 720 * χ ^ 4 = 0 := by linarith
  have hA_eq : A = -(8 / 7 : ℝ) * χ ^ 2 := mul_left_cancel₀
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hχ))
    (show 420 * χ ^ 2 * A = 420 * χ ^ 2 * (-(8 / 7 : ℝ) * χ ^ 2) by linarith)
  rw [hA_eq] at hc2; exact pow_ne_zero 4 hχ (by linarith : χ ^ 4 = 0)

/-- Constant positive `paperSolitonAnsatz (fun _ ↦ k₀)` is not an unperturbed KK-I solution. -/
theorem not_isKKISolution_paperSolitonAnsatz_const {k₀ : ℝ} (hk₀ : 0 < k₀) :
    ¬ IsKKISolution (paperSolitonAnsatz (fun _ ↦ k₀)) := by
  rw [show paperSolitonAnsatz (fun _ ↦ k₀) = sechSqProfile (fun _ ↦ -2 * k₀ ^ (3 / 2 : ℝ))
      (fun _ ↦ k₀ ^ (1 / 3 : ℝ)) (fun _ ↦ k₀ ^ 2 / 4) from
      funext fun _ ↦ funext fun _ ↦ by rw [paperSolitonAnsatz_apply, sechSqProfile_apply]]
  exact not_isKKISolution_sechSqProfile
    (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hk₀ _).ne') (Real.rpow_pos_of_pos hk₀ _).ne'

/-- Refutation of $P(t) = -\frac{8}{3} k(t)$ whenever `0 < k t`. -/
theorem not_paperSolitonAnsatz_momentum_neg_eight_thirds (k : ℝ → ℝ) {t : ℝ} (hk : 0 < k t) :
    solitonMomentum (paperSolitonAnsatz k) t ≠ -(8 / 3 : ℝ) * k t := by
  rw [paperSolitonAnsatz_momentum k hk]; linarith [Real.rpow_pos_of_pos hk (8 / 3 : ℝ)]

/-- Refutation of $\frac{dP}{dt} = -\frac{8}{3} k'(t)$ whenever `0 < k t` and `k' ≠ 0`. -/
theorem not_paperSolitonAnsatz_momentum_deriv_eq_Q1 {k : ℝ → ℝ} {k' t : ℝ}
    (hkt : 0 < k t) (hk : HasDerivAt k k' t) (hk' : k' ≠ 0) :
    deriv (solitonMomentum (paperSolitonAnsatz k)) t ≠ -(8 / 3 : ℝ) * k' := by
  rw [deriv_paperSolitonAnsatz_momentum hkt hk]; intro h
  have : ((128 / 9 : ℝ) * (k t) ^ (5 / 3 : ℝ) + 8 / 3) * k' = 0 := by linarith
  exact hk' ((mul_eq_zero.mp this).resolve_left (by positivity :
    (128 / 9 : ℝ) * (k t) ^ (5 / 3 : ℝ) + 8 / 3 ≠ 0))

/-- Refutation of the sign/factor in the damped KK-I momentum balance identity at
`k₀ = 1`, `α = fun _ ↦ 1`, `β = 1`, `t = 0`. -/
theorem not_dampedKKI_momentum_balance_P1 :
    let α : ℝ → ℝ := fun _ ↦ 1; let β : ℝ := 1; let χ : ℝ := 1
    let u := paperSolitonAnsatz (fun _ ↦ (1 : ℝ)); let uEta : ℝ → ℝ := fun η ↦ (-2 : ℝ) * sechSq η
    ContDiff ℝ 5 (u 0) ∧
      (∀ m ≤ 5, Tendsto (iteratedDeriv m (u 0)) atTop (𝓝 0) ∧
        Tendsto (iteratedDeriv m (u 0)) atBot (𝓝 0)) ∧
      (∫ x : ℝ, (α 0 * u 0 x + β * iteratedDeriv 2 (u 0) x -
        (4 * u 0 x ^ 2 * deriv (u 0) x -
          (75 / 2 : ℝ) * deriv (u 0) x * iteratedDeriv 2 (u 0) x -
          15 * u 0 x * iteratedDeriv 3 (u 0) x + iteratedDeriv 5 (u 0) x)) * (2 * u 0 x)) ≠
        -(2 * α 0 / χ) * (∫ η : ℝ, uEta η ^ 2) -
          (2 * β ^ 2 / χ) * χ ^ 2 * (∫ η : ℝ, uEta η * iteratedDeriv 2 uEta η) ∧
      (∫ x : ℝ, (α 0 * u 0 x + β * iteratedDeriv 2 (u 0) x -
        (4 * u 0 x ^ 2 * deriv (u 0) x -
          (75 / 2 : ℝ) * deriv (u 0) x * iteratedDeriv 2 (u 0) x -
          15 * u 0 x * iteratedDeriv 3 (u 0) x + iteratedDeriv 5 (u 0) x)) * (2 * u 0 x)) ≠
        -2 * α 0 * (∫ x : ℝ, u 0 x ^ 2) -
          2 * β ^ 2 * (∫ x : ℝ, u 0 x * iteratedDeriv 2 (u 0) x) := by
  dsimp only
  have hu0 : paperSolitonAnsatz (fun _ : ℝ ↦ (1 : ℝ)) 0 =
      fun η ↦ (-2 : ℝ) * sechSq (1 * (η + 0)) := funext fun η ↦ by
    rw [paperSolitonAnsatz_apply]; simp
  have hu0' : (fun η : ℝ ↦ (-2 : ℝ) * sechSq (1 * (η + 0))) = fun η ↦ (-2 : ℝ) * sechSq η :=
    funext fun η ↦ by ring_nf
  have htrue :=
    integral_dampedKKI_paperSolitonAnsatz 1 1 (k := fun _ ↦ (1 : ℝ)) (t := 0) (by norm_num)
  have hi1 : (∫ η : ℝ, ((-2 : ℝ) * sechSq η) ^ 2) = 16 / 3 := by
    rw [show (fun η : ℝ ↦ ((-2 : ℝ) * sechSq η) ^ 2) = fun η : ℝ ↦ 4 * sechSq η ^ 2 from
        funext fun η ↦ by ring, MeasureTheory.integral_const_mul, integral_sechSq_sq]; norm_num
  have hi2 : (∫ η : ℝ, (-2 : ℝ) * sechSq η * iteratedDeriv 2 (fun y ↦ (-2 : ℝ) * sechSq y) η) =
      -(64 / 15 : ℝ) := by
    rw [show (fun η : ℝ ↦ (-2 : ℝ) * sechSq η *
        iteratedDeriv 2 (fun y ↦ (-2 : ℝ) * sechSq y) η) =
        fun η ↦ 4 * (sechSq η * iteratedDeriv 2 sechSq η) from
        funext fun η ↦ by rw [iteratedDeriv_const_mul_field (-2 : ℝ) sechSq]; ring,
      MeasureTheory.integral_const_mul, sechSq_deriv_integrals.2.2]; norm_num
  refine ⟨by rw [hu0]; exact contDiff_sechSq_affine (-2) 1 0,
    fun m hm ↦ by rw [hu0]; exact tendsto_iteratedDeriv_sechSq_affine (-2) 1 0 zero_lt_one hm,
    by rw [htrue, hi1, hi2]; norm_num, by rw [htrue, hu0, hu0', hi1, hi2]; norm_num⟩

/-- Refutations of the intermediate momentum-rate integrals and Riccati coefficient derivation
for `paperSolitonAnsatz`. -/
theorem not_paperSolitonAnsatz_dampedKKI_gives_Q2_T3 :
    (∀ (α k : ℝ → ℝ) (t : ℝ), 1 ≤ k t → α t ≠ 0 →
      -(2 * α t / k t ^ (1 / 3 : ℝ)) * (∫ η : ℝ, (-2 * k t ^ (3 / 2 : ℝ) * sechSq η) ^ 2) ≠
        -(8 / 3 : ℝ) * α t * k t) ∧
    (∀ (β : ℝ) (k : ℝ → ℝ) (t : ℝ), β ≠ 0 → 0 < k t →
      -(2 * β / k t ^ (1 / 3 : ℝ)) * (k t ^ (1 / 3 : ℝ)) ^ 2 *
        (∫ η : ℝ, deriv (fun y ↦ -2 * k t ^ (3 / 2 : ℝ) * sechSq y) η *
          iteratedDeriv 2 (fun y ↦ -2 * k t ^ (3 / 2 : ℝ) * sechSq y) η) ≠
        (32 / 15 : ℝ) * β * k t ^ 2) ∧
    (∀ (β : ℝ) (k : ℝ → ℝ) (t : ℝ), β ≠ 0 → 0 < k t →
      -2 * β * (∫ x : ℝ, deriv (paperSolitonAnsatz k t) x ^ 2) ≠
        (32 / 15 : ℝ) * β * k t ^ 2) ∧
    (∀ (k : ℝ → ℝ) (t : ℝ), k t = 1 →
      (∫ x : ℝ, (1 * paperSolitonAnsatz k t x +
        1 * iteratedDeriv 2 (paperSolitonAnsatz k t) x -
        (4 * paperSolitonAnsatz k t x ^ 2 * deriv (paperSolitonAnsatz k t) x -
          (75 / 2 : ℝ) * deriv (paperSolitonAnsatz k t) x *
            iteratedDeriv 2 (paperSolitonAnsatz k t) x -
          15 * paperSolitonAnsatz k t x * iteratedDeriv 3 (paperSolitonAnsatz k t) x +
          iteratedDeriv 5 (paperSolitonAnsatz k t) x)) * (2 * paperSolitonAnsatz k t x)) ≠
        -(8 / 3 : ℝ) * 1 * k t + (32 / 15 : ℝ) * 1 * k t ^ 2) ∧
    (∀ (k : ℝ → ℝ) (k' t : ℝ), k t = 1 → HasDerivAt k k' t →
      deriv (solitonMomentum (paperSolitonAnsatz k)) t =
        (32 / 3 : ℝ) * 1 * (k t) ^ (8 / 3 : ℝ) -
          (128 / 15 : ℝ) * 1 * (k t) ^ (10 / 3 : ℝ) →
      k' ≠ 1 * k t - (4 / 5 : ℝ) * 1 * (k t) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α k t hk hα; have hk0 : 0 < k t := by linarith
    rw [show (fun η : ℝ ↦ (-2 * k t ^ (3 / 2 : ℝ) * sechSq η) ^ 2) =
        fun η ↦ (-2 * k t ^ (3 / 2 : ℝ)) ^ 2 * sechSq η ^ 2 from funext fun _ ↦ by ring,
      MeasureTheory.integral_const_mul, integral_sechSq_sq,
      show -(2 * α t / k t ^ (1 / 3 : ℝ)) * ((-2 * k t ^ (3 / 2 : ℝ)) ^ 2 * (4 / 3 : ℝ)) =
        -(8 / 3 : ℝ) * α t * ((-2 * k t ^ (3 / 2 : ℝ)) ^ 2 / k t ^ (1 / 3 : ℝ)) by ring,
      paperSoliton_div hk0]
    intro heq
    have h8 := Real.rpow_le_rpow_of_exponent_le hk (by norm_num : (1 : ℝ) ≤ 8 / 3)
    rw [Real.rpow_one] at h8
    exact hα ((mul_eq_zero.mp (show α t * (32 / 3 * k t ^ (8 / 3 : ℝ) - 8 / 3 * k t) = 0 by
      linarith)).resolve_right (by linarith))
  · intro β k t hβ hk
    rw [show (fun η : ℝ ↦ deriv (fun y ↦ -2 * k t ^ (3 / 2 : ℝ) * sechSq y) η *
          iteratedDeriv 2 (fun y ↦ -2 * k t ^ (3 / 2 : ℝ) * sechSq y) η) =
          fun η ↦ (-2 * k t ^ (3 / 2 : ℝ)) ^ 2 * (deriv sechSq η * iteratedDeriv 2 sechSq η) from
          funext fun η ↦ by
            rw [← iteratedDeriv_one, iteratedDeriv_const_mul_field, iteratedDeriv_one,
              iteratedDeriv_const_mul_field _ sechSq]; ring,
        MeasureTheory.integral_const_mul, sechSq_deriv_integrals.1, mul_zero, mul_zero]
    intro heq; have : 0 < k t ^ 2 := sq_pos_of_pos hk
    exact hβ ((mul_eq_zero.mp
      ((mul_eq_zero.mp heq.symm).resolve_right (by linarith))).resolve_left (by norm_num))
  · intro β k t hβ hk
    rw [show paperSolitonAnsatz k t = fun x ↦ (-2 * k t ^ (3 / 2 : ℝ)) *
        sechSq (k t ^ (1 / 3 : ℝ) * (x + k t ^ 2 / 4 * t)) from
        funext fun x ↦ by rw [paperSolitonAnsatz_apply],
      integral_deriv_sechSq_affine_sq _ _ _ (Real.rpow_pos_of_pos hk _),
      show -2 * β * (16 / 15 * k t ^ (1 / 3 : ℝ) * (-2 * k t ^ (3 / 2 : ℝ)) ^ 2) =
        -(32 / 15 : ℝ) * β * (k t ^ (1 / 3 : ℝ) * (-2 * k t ^ (3 / 2 : ℝ)) ^ 2) by ring,
      paperSoliton_mul hk]
    intro heq; have hp1 := Real.rpow_pos_of_pos hk (10 / 3 : ℝ); have hp2 := sq_pos_of_pos hk
    exact hβ ((mul_eq_zero.mp (show β * ((128 / 15 : ℝ) * k t ^ (10 / 3 : ℝ) +
      (32 / 15 : ℝ) * k t ^ 2) = 0 by linarith)).resolve_right (by linarith))
  · intro k t hkt
    rw [integral_dampedKKI_paperSolitonAnsatz 1 1 (by linarith), hkt]; norm_num
  · intro k k' t hkt hk hbal
    rw [paperSolitonAnsatz_momentum_deriv_iff (α := fun _ ↦ 1) (β := 1) (by linarith) hk,
      hkt] at hbal
    rw [hbal, hkt]; norm_num

/-- Refutation of `riccatiBernoulliLiteral` as an `IsMomentumRiccatiSolution` on
`Set.Ioo (-1 / 2) 1` when `α = fun _ ↦ 0`, `β = 1`, `k₀ = 2`. -/
theorem not_isMomentumRiccatiSolution_riccatiBernoulliLiteral :
    ¬ IsMomentumRiccatiSolution (fun _ ↦ (0 : ℝ)) 1
      (riccatiBernoulliLiteral (fun _ ↦ 0) 1 2) (Set.Ioo (-1 / 2 : ℝ) 1) := by
  intro hsol; rw [isMomentumRiccatiSolution_iff] at hsol
  have heq := hsol.2.2 0 ⟨by norm_num, by norm_num⟩
  have hE : expIntegralFactor (fun _ ↦ (0 : ℝ)) = fun _ ↦ (1 : ℝ) :=
    funext fun t ↦ by rw [expIntegralFactor_apply]; simp
  have hlit : riccatiBernoulliLiteral (fun _ ↦ (0 : ℝ)) 1 2 =
      fun t : ℝ ↦ 2 * (1 + (4 / 5 : ℝ) * t)⁻¹ := funext fun t ↦ by
    rw [riccatiBernoulliLiteral_apply, hE, riccatiDenomIntegral_apply, hE]; simp
  have hderiv : HasDerivAt (riccatiBernoulliLiteral (fun _ ↦ (0 : ℝ)) 1 2) (-(8 / 5 : ℝ)) 0 := by
    rw [hlit]
    convert ((((hasDerivAt_id (0 : ℝ)).const_mul (4 / 5 : ℝ)).const_add 1).inv
      (by norm_num)).const_mul (2 : ℝ) using 1
    · funext t; simp
    · norm_num
  have hval : riccatiBernoulliLiteral (fun _ ↦ (0 : ℝ)) 1 2 0 = 2 := by rw [hlit]; norm_num
  rw [hderiv.deriv, hval] at heq; norm_num at heq

end Papers.arxiv_2601_16854
