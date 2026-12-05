module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Papers.arxiv_2606_04837.ExactFormula
public import Papers.arxiv_2606_04837.TiltedSaddle
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2606_04837.ExponentialGaps
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Large-Deviation Steepest-Descent Asymptotics and Erratum 1 Repairs

Formalizes the saddle-point steepest-descent asymptotics, the sharp repaired large-deviation
theorems, the floor and exact
ratio specializations, the concrete `Exp(1)` joint non-vacuity witness, and the formal disproofs
of the literal `M = \lfloor \alpha N \rfloor` formulas from Sections 3.2 and 6 of
`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`).

## Main declarations

* `circleIntegral_tauPgf_pow_eq_intervalIntegral`, `tendsto_circleIntegral_saddle_asymptotic`,
  `tauPgfReal_pow_div_pow_eq_saddleRate`: steepest-descent saddle-circle asymptotics on `C_r`.
* `thmLD_right_box_repaired`, `thmLD_right_box_repaired_isEquivalent`, `thmLD_left_box_repaired`,
  `thmLD_left_box_repaired_isEquivalent`: sharp repaired large-deviation asymptotics including
  the factor `p_s(z(s))^{M - \alpha N}` when `M N - \alpha N = o(\sqrt{N})`.
* `thmLD_right_box_floor`, `thmLD_right_box_floor_isEquivalent`, `thmLD_left_box_floor`,
  `thmLD_left_box_floor_isEquivalent`, `thmLD_right_box_exact`,
  `thmLD_right_box_exact_isEquivalent`, `thmLD_left_box_exact`,
  `thmLD_left_box_exact_isEquivalent`: floor and exact `M N = \alpha N` specializations.
* `tauPgfReal_exp_eq`, `tiltedMean_exp_eq`, `tiltedVar_exp_eq`, `exists_thmLD_witness`:
  exact `Exp(1)` formulas and joint non-vacuity witness for all hypotheses of `\label{thm:LD}`.
* `not_thmLD_literal_floor_right`, `not_thmLD_literal_floor_left`: disproofs showing the literal
  `M = \lfloor \alpha N \rfloor` formulas without `p_s(z(s))^{M - \alpha N}` fail along odd `N`.

## Source correspondence

`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):
* `\label{thm:LD}`, `\label{eq:left-box}` (L530–560):
  `thmLD_right_box_repaired`, `thmLD_left_box_repaired`, `thmLD_right_box_floor`,
  `thmLD_left_box_floor`, `thmLD_right_box_exact`, `thmLD_left_box_exact`.
* Section 6 steepest-descent proof (`L1153–1307`):
  `circleIntegral_tauPgf_pow_eq_intervalIntegral`, `tendsto_circleIntegral_saddle_asymptotic`.

## Formalization Notes

* Erratum 1 (`MaxMinSpacing_arXiv.tex`, `\label{thm:LD}` L544–555, L1268–1303): setting
  `M = \lfloor \alpha N \rfloor` omits the factor `p_s(z(s))^{M - \alpha N}` when
  `\alpha N \notin \mathbb{Z}` (disproved in both regimes by `not_thmLD_literal_floor_right`
  and `not_thmLD_literal_floor_left`, and repaired cleanly in `thmLD_right_box_repaired` and
  `thmLD_left_box_repaired`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_04837

private lemma ae_pos_parts_ld {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) : (∀ᵐ ω ∂P, 0 ≤ X ω) ∧ P {ω | X ω = 0} < 1 :=
  ⟨hpos.mono fun _ h ↦ h.le, (show P {ω | X ω = 0} = 0 from measure_mono_null
    (fun _ (hx : X _ = 0) ↦ not_lt.mpr hx.le) (ae_iff.mp hpos)).symm ▸ zero_lt_one⟩

private lemma tendsto_div_sqrt_zero_of_isLittleO {M : ℕ → ℕ} {α : ℝ}
    (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ))) :
    Tendsto (fun N : ℕ ↦ ((M N : ℝ) - α * (N : ℝ)) / √(N : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hM.tendsto_div_nhds_zero

private lemma tendsto_div_nat_of_isLittleO_sqrt {M : ℕ → ℕ} {α : ℝ}
    (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ))) :
    Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
  have hsqrt : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ ↦ (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hlim : Tendsto
      (fun N : ℕ ↦ α + (((M N : ℝ) - α * (N : ℝ)) / √(N : ℝ)) * (√(N : ℝ))⁻¹) atTop (𝓝 α) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_div_sqrt_zero_of_isLittleO hM).mul hinv)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt hN0.le]
  field_simp [hN0.ne']
  ring

private lemma eventually_one_le_and_le_of_isLittleO_sqrt {M : ℕ → ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1)
    (hM : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ))) :
    ∀ᶠ N in atTop, 1 ≤ M N ∧ M N ≤ N := by
  have hlim := tendsto_div_nat_of_isLittleO_sqrt hM
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (Ioo_mem_nhds hα.1 hα.2)] with N hN hmem
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM_pos : 0 < (M N : ℝ) := (div_pos_iff_of_pos_right hN0).mp hmem.1
  have hM_lt : (M N : ℝ) < N := (div_lt_one hN0).mp hmem.2
  exact ⟨Nat.pos_of_ne_zero (by exact_mod_cast hM_pos.ne'),
    Nat.le_of_lt (by exact_mod_cast hM_lt)⟩

private lemma isLittleO_floor_sub_mul_sqrt {α : ℝ} (hα : 0 ≤ α) :
    (fun N : ℕ ↦ ((⌊α * (N : ℝ)⌋₊ : ℝ) - α * (N : ℝ))) =o[atTop] (fun N : ℕ ↦ √(N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hsqrt : Tendsto (fun N : ℕ ↦ c * √(N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hsqrt.eventually_ge_atTop 1] with N hN
  have hαN : 0 ≤ α * (N : ℝ) := mul_nonneg hα (Nat.cast_nonneg N)
  have hle : (⌊α * (N : ℝ)⌋₊ : ℝ) ≤ α * (N : ℝ) := Nat.floor_le hαN
  have hlt : α * (N : ℝ) < (⌊α * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs : |(⌊α * (N : ℝ)⌋₊ : ℝ) - α * (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact habs.trans hN

private lemma isLittleO_of_eventually_eq {M : ℕ → ℕ} {α : ℝ}
    (hM_exact : ∀ᶠ N in atTop, (M N : ℝ) = α * (N : ℝ)) :
    (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ)) :=
  (Asymptotics.isLittleO_zero _ _).congr'
    (hM_exact.mono fun _ h ↦ by simp [sub_eq_zero.mpr h]) (Eventually.of_forall fun _ ↦ rfl)

/-! ### Steepest-descent saddle-point asymptotics on `C_r` (`L1255–1307`) -/

section SteepestDescent

private lemma cexp_periodic_two_pi (n : ℤ) :
    ∀ θ : ℝ, Complex.exp (Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := fun θ ↦ by
  have hexp : Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (n : ℂ) * (θ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Rewrites the Cauchy circle integral `(2πi)⁻¹ ∮_{C(0, r)} p_s(z)^M / ((1 - z) z^{N+1}) dz`
as a real integral over `[-π, π]` via `phaseRatio` (`L1259–1266`). -/
theorem circleIntegral_tauPgf_pow_eq_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hr1 : r ≠ 1) (M N : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, r), tauPgf T P s z ^ M / ((1 - z) * z ^ (N + 1)) =
      ((tauPgfReal T P s r ^ M / r ^ N : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          phaseRatio T P s r θ ^ M * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) /
            (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  have hp_ne : (tauPgfReal T P s r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (tauPgfReal_ne_zero hT hindep hid hpos hs hr)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let c : ℂ := ((tauPgfReal T P s r ^ M / r ^ N : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹
  let G : ℝ → ℂ := fun θ ↦
    phaseRatio T P s r θ ^ M * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) /
      (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hint_eq : ∀ θ : ℝ,
      (2 * Real.pi * Complex.I)⁻¹ *
        (deriv (circleMap 0 r) θ •
          (tauPgf T P s (circleMap 0 r θ) ^ M /
            ((1 - circleMap 0 r θ) * circleMap 0 r θ ^ (N + 1)))) = c * G θ := fun θ ↦ by
    have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [circleMap_zero, mul_comm Complex.I]
    have htau : tauPgf T P s (circleMap 0 r θ) =
        (tauPgfReal T P s r : ℂ) * phaseRatio T P s r θ := by
      rw [hcm, phaseRatio_def, mul_div_cancel₀ _ hp_ne]
    have hpow : circleMap 0 r θ ^ (N + 1) =
        circleMap 0 r θ * ((r : ℂ) ^ N * Complex.exp (Complex.I * (θ : ℂ)) ^ N) := by
      rw [pow_succ', hcm, mul_pow]
    have hexp_N : Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) =
        (Complex.exp (Complex.I * (θ : ℂ)) ^ N)⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [deriv_circleMap, smul_eq_mul, htau, hpow, mul_pow, hcm]
    have hexp_ne : Complex.exp (Complex.I * (θ : ℂ)) ^ N ≠ 0 :=
      pow_ne_zero N (Complex.exp_ne_zero _)
    have h1r_ne : 1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
      intro h0
      have heq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
      have h1 : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by rw [heq, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      exact hr1 h1
    dsimp only [c, G]
    push_cast
    rw [hexp_N]
    field_simp [h2pi_ne, hr_ne, hexp_ne, h1r_ne, Complex.I_ne_zero]
  have hper : Function.Periodic G (2 * Real.pi) := fun θ ↦ by
    have h1 : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      simpa using cexp_periodic_two_pi 1 θ
    have hN : Complex.exp (-Complex.I * (N : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) := by
      simpa [neg_mul] using cexp_periodic_two_pi (-(N : ℤ)) θ
    have hpr : phaseRatio T P s r (θ + 2 * Real.pi) = phaseRatio T P s r θ := by
      rw [phaseRatio_def, phaseRatio_def, h1]
    dsimp only [G]
    rw [hpr, h1, hN]
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  simp_rw [hint_eq, intervalIntegral.integral_const_mul]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ = ∫ θ in (-Real.pi)..Real.pi, G θ := by
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    rw [h1, h2] at h
    exact h.symm
  rw [hshift]

private lemma norm_sub_cexp_ge {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    |1 - r| ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
  have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  calc |1 - r|
      = |‖(1 : ℂ)‖ - ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖| := by rw [norm_one, hnorm]
    _ ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ :=
        abs_norm_sub_norm_le _ _

private lemma one_sub_mul_cexp_ne_zero {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) (θ : ℝ) :
    (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
  intro h0
  have hle := norm_sub_cexp_ge hr θ
  rw [h0, norm_zero] at hle
  exact hr1 (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm

private lemma norm_one_sub_div_one_sub_cexp_le_one {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(1 - (r : ℂ)) / (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ 1 := by
  rw [norm_div, show (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_one_of_le₀ (norm_sub_cexp_ge hr θ) (norm_nonneg _)

private lemma tendsto_sqrt_mul_one_sub_pow {η α : ℝ} (hη : η ∈ Set.Ioo 0 1) (hα : 0 < α)
    {M : ℕ → ℕ} (hM_div : Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ ↦ √(N : ℝ) * (1 - η) ^ (M N)) atTop (𝓝 0) := by
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη.2
  have h1η_lt : 1 - η < 1 := sub_lt_self 1 hη.1
  let q : ℝ := Real.exp ((α / 2) * Real.log (1 - η))
  have hlog_neg : Real.log (1 - η) < 0 := Real.log_neg h1η_pos h1η_lt
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (half_pos hα) hlog_neg)
  have hN_q : Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ N) atTop (𝓝 0) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
        (by simpa [Real.norm_of_nonneg hq_pos.le] using hq_lt)).tendsto_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hN_q
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg h1η_pos.le _)) ?_
  filter_upwards [eventually_ge_atTop 1,
    hM_div.eventually (Ici_mem_nhds (half_lt_self hα))] with N hN hMN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_le : √(N : ℝ) ≤ (N : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hN0.le, le_self_pow₀ (by exact_mod_cast hN) (by norm_num)⟩
  have hpow_le : (1 - η) ^ (M N) ≤ q ^ N := by
    rw [← Real.rpow_natCast (1 - η) (M N), Real.rpow_def_of_pos h1η_pos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hMN' : (α / 2) * (N : ℝ) ≤ (M N : ℝ) := (le_div_iff₀ hN0).mp hMN
    nlinarith [hlog_neg]
  exact mul_le_mul hsqrt_le hpow_le (pow_nonneg h1η_pos.le _) hN0.le

private lemma real_sqrt_gaussian_cancel {α σ2 : ℝ} (hα : 0 < α) (hσ : 0 < σ2) :
    ((Real.sqrt (α * σ2 / (2 * Real.pi)) : ℝ) : ℂ) *
        (Real.pi / ((α * σ2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = 1 := by
  have hpos : 0 < Real.pi / (α * σ2 / 2) := div_pos Real.pi_pos (by positivity)
  have heq : (Real.pi : ℂ) / ((α * σ2 / 2 : ℝ) : ℂ) = ((Real.pi / (α * σ2 / 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hpos.le, ← Real.sqrt_eq_rpow, ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [← Real.sqrt_mul (by positivity)]
  have hmul : α * σ2 / (2 * Real.pi) * (Real.pi / (α * σ2 / 2)) = 1 := by
    field_simp [hα.ne', hσ.ne', Real.pi_ne_zero]
  rw [hmul, Real.sqrt_one]

private noncomputable def saddleKernel (r θ : ℝ) : ℂ :=
  (1 - (r : ℂ)) / (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

private noncomputable def saddleIntegrand {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s r : ℝ) (M : ℕ) (N : ℕ) (θ : ℝ) : ℂ :=
  phaseRatio T P s r θ ^ M * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) * saddleKernel r θ

private lemma norm_saddleIntegrand_outer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {s r η : ℝ} (hr : 0 ≤ r) {δ : ℝ}
    (hoff : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, δ ≤ |θ| → ‖phaseRatio T P s r θ‖ < 1 - η)
    (M N : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hδθ : δ ≤ |θ|) :
    ‖saddleIntegrand T P s r M N θ‖ ≤ (1 - η) ^ M := by
  have hlt := (hoff θ hθ hδθ).le
  calc ‖saddleIntegrand T P s r M N θ‖
      = ‖phaseRatio T P s r θ‖ ^ M *
          ‖Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ))‖ * ‖saddleKernel r θ‖ := by
        simp only [saddleIntegrand, norm_mul, norm_pow]
    _ = ‖phaseRatio T P s r θ‖ ^ M * 1 * ‖saddleKernel r θ‖ := by
        rw [show -Complex.I * (N : ℂ) * (θ : ℂ) = ((-((N : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    _ ≤ (1 - η) ^ M * 1 * 1 := by
        have hk : ‖saddleKernel r θ‖ ≤ 1 := norm_one_sub_div_one_sub_cexp_le_one hr θ
        have hp : ‖phaseRatio T P s r θ‖ ^ M ≤ (1 - η) ^ M :=
          pow_le_pow_left₀ (norm_nonneg _) hlt M
        exact mul_le_mul (mul_le_mul_of_nonneg_right hp zero_le_one) hk (norm_nonneg _)
          (mul_nonneg (pow_nonneg ((norm_nonneg _).trans hlt) M) zero_le_one)
    _ = (1 - η) ^ M := by ring

private lemma tendsto_outer_saddle_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {s r α η δ c₀ : ℝ} (hr : 0 ≤ r) (hα : 0 < α)
    (hc₀ : 0 < c₀) (hδ : 0 < δ) (hδ_pi : δ < Real.pi) (hη : η ∈ Set.Ioo 0 1)
    (hoff : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, δ ≤ |θ| → ‖phaseRatio T P s r θ‖ < 1 - η)
    {M : ℕ → ℕ} (hM_div : Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ ↦
      (c₀ : ℂ) * (√(N : ℝ) : ℂ) *
        ((∫ θ in (-Real.pi)..(-δ), saddleIntegrand T P s r (M N) N θ) +
          ∫ θ in δ..Real.pi, saddleIntegrand T P s r (M N) N θ))
      atTop (𝓝 0) := by
  have hnorm0 : Tendsto (fun N : ℕ ↦ c₀ * (2 * Real.pi) * (√(N : ℝ) * (1 - η) ^ (M N)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_sqrt_mul_one_sub_pow hη hα hM_div).const_mul (c₀ * (2 * Real.pi))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hnorm0 (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun N ↦ ?_))
  have hb1 : ‖∫ θ in (-Real.pi)..(-δ), saddleIntegrand T P s r (M N) N θ‖ ≤
      (1 - η) ^ (M N) * (Real.pi - δ) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -δ)
      (C := (1 - η) ^ (M N)) fun θ hθ ↦ by
        rw [uIoc_of_le (by linarith [hδ_pi])] at hθ
        exact norm_saddleIntegrand_outer hr hoff (M N) N
          ⟨hθ.1.le, hθ.2.trans (by linarith)⟩
          (by rw [abs_of_nonpos (hθ.2.trans (by linarith))]; linarith [hθ.2])
    rwa [abs_of_nonneg (by linarith [hδ_pi] : 0 ≤ -δ - -Real.pi),
      show -δ - -Real.pi = Real.pi - δ by ring] at hle
  have hb2 : ‖∫ θ in δ..Real.pi, saddleIntegrand T P s r (M N) N θ‖ ≤
      (1 - η) ^ (M N) * (Real.pi - δ) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := Real.pi)
      (C := (1 - η) ^ (M N)) fun θ hθ ↦ by
        rw [uIoc_of_le hδ_pi.le] at hθ
        exact norm_saddleIntegrand_outer hr hoff (M N) N
          ⟨(by linarith [hδ, hθ.1]), hθ.2⟩
          (by rw [abs_of_pos (hδ.trans hθ.1)]; exact hθ.1.le)
    rwa [abs_of_nonneg (by linarith [hδ_pi] : 0 ≤ Real.pi - δ)] at hle
  have hsum_b : ‖(∫ θ in (-Real.pi)..(-δ), saddleIntegrand T P s r (M N) N θ) +
      ∫ θ in δ..Real.pi, saddleIntegrand T P s r (M N) N θ‖ ≤
      (1 - η) ^ (M N) * (2 * Real.pi) := by
    calc ‖(∫ θ in (-Real.pi)..(-δ), saddleIntegrand T P s r (M N) N θ) +
          ∫ θ in δ..Real.pi, saddleIntegrand T P s r (M N) N θ‖
        ≤ ‖∫ θ in (-Real.pi)..(-δ), saddleIntegrand T P s r (M N) N θ‖ +
          ‖∫ θ in δ..Real.pi, saddleIntegrand T P s r (M N) N θ‖ := norm_add_le _ _
      _ ≤ (1 - η) ^ (M N) * (Real.pi - δ) + (1 - η) ^ (M N) * (Real.pi - δ) := add_le_add hb1 hb2
      _ ≤ (1 - η) ^ (M N) * (2 * Real.pi) := by
          have hpow_nn : 0 ≤ (1 - η) ^ (M N) := pow_nonneg (sub_pos.mpr hη.2).le _
          nlinarith [hδ]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hc₀.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc c₀ * √(N : ℝ) * ‖(∫ θ in (-Real.pi)..(-δ), saddleIntegrand T P s r (M N) N θ) +
        ∫ θ in δ..Real.pi, saddleIntegrand T P s r (M N) N θ‖
      ≤ c₀ * √(N : ℝ) * ((1 - η) ^ (M N) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hsum_b (mul_nonneg hc₀.le (Real.sqrt_nonneg _))
    _ = c₀ * (2 * Real.pi) * (√(N : ℝ) * (1 - η) ^ (M N)) := by ring

private lemma tendsto_inner_saddle_integrand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {s r α C δ δ₂ : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) (hδ : 0 < δ) (hδ₂ : 0 < δ₂)
    (hsaddle : α * tiltedMean T P s r = 1)
    (hlog : ∀ θ : ℝ, |θ| ≤ δ₂ → phaseRatio T P s r θ ∈ Complex.slitPlane ∧
      ‖Complex.log (phaseRatio T P s r θ) - (Complex.I * (tiltedMean T P s r : ℂ) * (θ : ℂ) -
        ((tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C * |θ| ^ 3)
    {M : ℕ → ℕ}
    (hM_div_sqrt : Tendsto (fun N : ℕ ↦ ((M N : ℝ) - α * (N : ℝ)) / √(N : ℝ)) atTop (𝓝 0))
    (hM_div_N : Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α))
    (N₀ : ℕ) (u : ℝ) :
    Tendsto (fun k : ℕ ↦
      Set.indicator (Set.Ioc (-δ * √((N₀ + k : ℕ) : ℝ)) (δ * √((N₀ + k : ℕ) : ℝ)))
        (fun v ↦ saddleIntegrand T P s r (M (N₀ + k)) (N₀ + k)
          (v / √((N₀ + k : ℕ) : ℝ))) u)
      atTop (𝓝 (Complex.exp (-((α * tiltedVar T P s r / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))) := by
  let μ : ℝ := tiltedMean T P s r
  let σ2 : ℝ := tiltedVar T P s r
  have hK_cont : Continuous (saddleKernel r) := continuous_const.div
    (continuous_const.sub (continuous_const.mul
      ((continuous_const.mul Complex.continuous_ofReal).cexp)))
    (one_sub_mul_cexp_ne_zero hr hr1)
  have h1r0 : (1 : ℂ) - (r : ℂ) ≠ 0 := by
    simpa using one_sub_mul_cexp_ne_zero hr hr1 0
  have hK_zero : saddleKernel r 0 = 1 := by
    simp [saddleKernel, div_self h1r0]
  have haddN₀ : Tendsto (fun k : ℕ ↦ N₀ + k) atTop atTop :=
    (tendsto_add_atTop_nat N₀).congr (fun k ↦ Nat.add_comm k N₀)
  have hsqrt : Tendsto (fun k : ℕ ↦ √((N₀ + k : ℕ) : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp haddN₀
  have hinv : Tendsto (fun k : ℕ ↦ (√((N₀ + k : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hθ0 : Tendsto (fun k : ℕ ↦ u / √((N₀ + k : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hinv.const_mul u
  have hK_lim : Tendsto (fun k : ℕ ↦ saddleKernel r (u / √((N₀ + k : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h := hK_cont.continuousAt.tendsto.comp hθ0
    rw [hK_zero] at h
    exact h
  have hM_sqrt_k := hM_div_sqrt.comp haddN₀
  have hM_N_k := hM_div_N.comp haddN₀
  have hrem0 : Tendsto (fun k : ℕ ↦
      (M (N₀ + k) : ℂ) *
        (Complex.log (phaseRatio T P s r (u / √((N₀ + k : ℕ) : ℝ))) -
          (Complex.I * (μ : ℂ) * ((u / √((N₀ + k : ℕ) : ℝ) : ℝ) : ℂ) -
            ((σ2 / 2 : ℝ) : ℂ) * ((u / √((N₀ + k : ℕ) : ℝ) : ℝ) : ℂ) ^ 2)))
      atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun k : ℕ ↦
        C * |u| ^ 3 * ((M (N₀ + k) : ℝ) / ((N₀ + k : ℕ) : ℝ)) *
          (√((N₀ + k : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using ((hM_N_k.const_mul (C * |u| ^ 3)).mul hinv)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hθ0.eventually (Metric.closedBall_mem_nhds 0 hδ₂),
      eventually_ge_atTop 1] with k hkθ hk1
    have hNk : 1 ≤ N₀ + k := by omega
    have hNk_pos : (0 : ℝ) < ((N₀ + k : ℕ) : ℝ) := Nat.cast_pos.mpr hNk
    have hsqrt_pos : 0 < √((N₀ + k : ℕ) : ℝ) := Real.sqrt_pos.mpr hNk_pos
    have habs : |u / √((N₀ + k : ℕ) : ℝ)| ≤ δ₂ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hkθ
    rw [norm_mul, Complex.norm_natCast]
    calc (M (N₀ + k) : ℝ) *
          ‖Complex.log (phaseRatio T P s r (u / √((N₀ + k : ℕ) : ℝ))) - _‖
        ≤ (M (N₀ + k) : ℝ) * (C * |u / √((N₀ + k : ℕ) : ℝ)| ^ 3) :=
          mul_le_mul_of_nonneg_left (hlog _ habs).2 (Nat.cast_nonneg _)
      _ = C * |u| ^ 3 * ((M (N₀ + k) : ℝ) / ((N₀ + k : ℕ) : ℝ)) *
            (√((N₀ + k : ℕ) : ℝ))⁻¹ := by
          rw [abs_div, abs_of_pos hsqrt_pos, div_pow,
            show (√((N₀ + k : ℕ) : ℝ)) ^ 3 =
              (√((N₀ + k : ℕ) : ℝ)) ^ 2 * √((N₀ + k : ℕ) : ℝ) by ring,
            Real.sq_sqrt hNk_pos.le]
          field_simp [hNk_pos.ne', hsqrt_pos.ne']
  have hlin0 : Tendsto (fun k : ℕ ↦
      Complex.I * (μ : ℂ) * (u : ℂ) *
        ((((M (N₀ + k) : ℝ) - α * ((N₀ + k : ℕ) : ℝ)) / √((N₀ + k : ℕ) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Complex.ofReal_zero, mul_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hM_sqrt_k).const_mul
        (Complex.I * (μ : ℂ) * (u : ℂ))
  have hquad : Tendsto (fun k : ℕ ↦
      -(((M (N₀ + k) : ℝ) / ((N₀ + k : ℕ) : ℝ) * (σ2 / 2) : ℝ) : ℂ) * (u : ℂ) ^ 2)
      atTop (𝓝 (-((α * σ2 / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) := by
    have h1 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hM_N_k.mul_const (σ2 / 2))).neg).mul_const ((u : ℂ) ^ 2)
    rw [mul_div_assoc'] at h1
    exact h1
  have hexp_lim : Tendsto (fun k : ℕ ↦
      Complex.exp (Complex.I * (μ : ℂ) * (u : ℂ) *
          ((((M (N₀ + k) : ℝ) - α * ((N₀ + k : ℕ) : ℝ)) / √((N₀ + k : ℕ) : ℝ) : ℝ) : ℂ) +
        -(((M (N₀ + k) : ℝ) / ((N₀ + k : ℕ) : ℝ) * (σ2 / 2) : ℝ) : ℂ) * (u : ℂ) ^ 2 +
        (M (N₀ + k) : ℂ) *
          (Complex.log (phaseRatio T P s r (u / √((N₀ + k : ℕ) : ℝ))) -
            (Complex.I * (μ : ℂ) * ((u / √((N₀ + k : ℕ) : ℝ) : ℝ) : ℂ) -
              ((σ2 / 2 : ℝ) : ℂ) * ((u / √((N₀ + k : ℕ) : ℝ) : ℝ) : ℂ) ^ 2))))
      atTop (𝓝 (Complex.exp (-((α * σ2 / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2))) := by
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    simpa only [zero_add, add_zero] using (hlin0.add hquad).add hrem0
  have hmul := hexp_lim.mul hK_lim
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hsqrt.eventually_gt_atTop (|u| / δ + 1),
    hθ0.eventually (Metric.closedBall_mem_nhds 0 hδ₂),
    eventually_ge_atTop 1] with k hk_sqrt hkθ hk1
  have hNk : 1 ≤ N₀ + k := by omega
  have hNk_pos : (0 : ℝ) < ((N₀ + k : ℕ) : ℝ) := Nat.cast_pos.mpr hNk
  have hsqrt_pos : 0 < √((N₀ + k : ℕ) : ℝ) := Real.sqrt_pos.mpr hNk_pos
  have hu_mem : u ∈ Set.Ioc (-δ * √((N₀ + k : ℕ) : ℝ)) (δ * √((N₀ + k : ℕ) : ℝ)) := by
    have h1 : |u| < δ * √((N₀ + k : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hk_sqrt)
      linarith
    exact ⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩
  have habs : |u / √((N₀ + k : ℕ) : ℝ)| ≤ δ₂ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hkθ
  have hpr_ne : phaseRatio T P s r (u / √((N₀ + k : ℕ) : ℝ)) ≠ 0 :=
    Complex.slitPlane_ne_zero (hlog _ habs).1
  dsimp only [saddleIntegrand]
  rw [Set.indicator_of_mem hu_mem,
    phaseRatio_pow_mul_exp_eq T P (M (N₀ + k)) (N₀ + k) hpr_ne]
  congr 1
  have hαμ : (α : ℂ) * (μ : ℂ) = 1 := by exact_mod_cast hsaddle
  have hsq : ((√((N₀ + k : ℕ) : ℝ) : ℂ) ^ 2) = ((N₀ + k : ℕ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt hNk_pos.le
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  calc Complex.I * (μ : ℂ) * (u : ℂ) *
        (((M (N₀ + k) : ℂ) - (α : ℂ) * ((N₀ + k : ℕ) : ℂ)) / (√((N₀ + k : ℕ) : ℝ) : ℂ)) +
        -((M (N₀ + k) : ℂ) / ((N₀ + k : ℕ) : ℂ) * ((σ2 : ℂ) / 2)) * (u : ℂ) ^ 2 +
        (M (N₀ + k) : ℂ) *
          (Complex.log (phaseRatio T P s r (u / √((N₀ + k : ℕ) : ℝ))) -
            (Complex.I * (μ : ℂ) * ((u : ℂ) / (√((N₀ + k : ℕ) : ℝ) : ℂ)) -
              (σ2 : ℂ) / 2 * ((u : ℂ) / (√((N₀ + k : ℕ) : ℝ) : ℂ)) ^ 2))
      = (M (N₀ + k) : ℂ) * Complex.log (phaseRatio T P s r (u / √((N₀ + k : ℕ) : ℝ))) -
          Complex.I * (((α : ℂ) * (μ : ℂ)) * ((N₀ + k : ℕ) : ℂ)) *
            ((u : ℂ) / (√((N₀ + k : ℕ) : ℝ) : ℂ)) +
          ((M (N₀ + k) : ℂ) * ((σ2 : ℂ) / 2) * (u : ℂ) ^ 2) *
            (1 / (√((N₀ + k : ℕ) : ℝ) : ℂ) ^ 2 - 1 / ((N₀ + k : ℕ) : ℂ)) := by ring
    _ = (M (N₀ + k) : ℂ) * Complex.log (phaseRatio T P s r (u / √((N₀ + k : ℕ) : ℝ))) -
          Complex.I * ((N₀ + k : ℕ) : ℂ) * ((u : ℂ) / (√((N₀ + k : ℕ) : ℝ) : ℂ)) := by
        rw [hαμ, one_mul, hsq, sub_self, mul_zero, add_zero]

private lemma tendsto_inner_saddle_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s r α c₁ δ₁ C δ₂ δ : ℝ} (hs : 0 < s) (hr : 0 < r) (hr1 : r ≠ 1) (hα : 0 < α)
    (hsaddle : α * tiltedMean T P s r = 1) (hvar : 0 < tiltedVar T P s r)
    (hc₁ : 0 < c₁) (hδ : 0 < δ) (hδ_le₁ : δ ≤ δ₁) (hδ₂ : 0 < δ₂)
    (hsubg : ∀ θ : ℝ, |θ| ≤ δ₁ → ‖phaseRatio T P s r θ‖ ≤ Real.exp (-c₁ * θ ^ 2))
    (hlog : ∀ θ : ℝ, |θ| ≤ δ₂ → phaseRatio T P s r θ ∈ Complex.slitPlane ∧
      ‖Complex.log (phaseRatio T P s r θ) - (Complex.I * (tiltedMean T P s r : ℂ) * (θ : ℂ) -
        ((tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C * |θ| ^ 3)
    {M : ℕ → ℕ}
    (hM_div_sqrt : Tendsto (fun N : ℕ ↦ ((M N : ℝ) - α * (N : ℝ)) / √(N : ℝ)) atTop (𝓝 0))
    (hM_div_N : Tendsto (fun N : ℕ ↦ (M N : ℝ) / (N : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ ↦
      ((Real.sqrt (α * tiltedVar T P s r / (2 * Real.pi)) : ℝ) : ℂ) * (√(N : ℝ) : ℂ) *
        ∫ θ in (-δ)..δ, saddleIntegrand T P s r (M N) N θ)
      atTop (𝓝 1) := by
  let σ2 : ℝ := tiltedVar T P s r
  let c₀ : ℝ := √(α * σ2 / (2 * Real.pi))
  have hK_cont : Continuous (saddleKernel r) := continuous_const.div
    (continuous_const.sub (continuous_const.mul
      ((continuous_const.mul Complex.continuous_ofReal).cexp)))
    (one_sub_mul_cexp_ne_zero hr.le hr1)
  have hF_cont (N : ℕ) : Continuous (saddleIntegrand T P s r (M N) N) :=
    (((continuous_phaseRatio hT hindep hid hpos hs r).pow (M N)).mul
      ((continuous_const.mul Complex.continuous_ofReal).cexp)).mul hK_cont
  let G : ℕ → ℝ → ℂ := fun N u ↦
    Set.indicator (Set.Ioc (-δ * √(N : ℝ)) (δ * √(N : ℝ)))
      (fun v ↦ saddleIntegrand T P s r (M N) N (v / √(N : ℝ))) u
  let b : ℂ := ((α * σ2 / 2 : ℝ) : ℂ)
  have hb_re : 0 < b.re := by change 0 < α * σ2 / 2; positivity [hα, hvar]
  obtain ⟨N₀, hN₀_ge⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hM_div_N.eventually (Ici_mem_nhds (half_lt_self hα))))
  have hshift : Tendsto (fun k : ℕ ↦ ∫ u : ℝ, G (N₀ + k) u) atTop
      (𝓝 (∫ u : ℝ, Complex.exp (-b * (u : ℂ) ^ 2))) := by
    refine tendsto_integral_of_dominated_convergence (fun u : ℝ ↦ Real.exp (-(c₁ * α / 2) * u ^ 2))
      (fun k ↦ ?_) (integrable_exp_neg_mul_sq (by positivity [hc₁, hα]))
      (fun k ↦ Eventually.of_forall fun u ↦ ?_)
      (ae_of_all _ fun u ↦ tendsto_inner_saddle_integrand hr.le hr1 hδ hδ₂ hsaddle hlog
        hM_div_sqrt hM_div_N N₀ u)
    · exact (((hF_cont (N₀ + k)).comp (continuous_id.div_const _)).measurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
    · let N : ℕ := N₀ + k
      have hN_ge : N₀ ≤ N := Nat.le_add_right N₀ k
      have hN1 : 1 ≤ N := (hN₀_ge N₀ le_rfl).1.trans hN_ge
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
      dsimp only [G]
      by_cases hu : u ∈ Set.Ioc (-δ * √(N : ℝ)) (δ * √(N : ℝ))
      · rw [Set.indicator_of_mem hu]
        have habs_u : |u| ≤ δ * √(N : ℝ) := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        have habs_th : |u / √(N : ℝ)| ≤ δ₁ := by
          rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
          exact habs_u.trans (mul_le_mul_of_nonneg_right hδ_le₁ hsqrt_pos.le)
        have hpr_le := hsubg (u / √(N : ℝ)) habs_th
        have hF_le : ‖saddleIntegrand T P s r (M N) N (u / √(N : ℝ))‖ ≤
            Real.exp (-c₁ * (u / √(N : ℝ)) ^ 2) ^ (M N) := by
          calc ‖saddleIntegrand T P s r (M N) N (u / √(N : ℝ))‖
              = ‖phaseRatio T P s r (u / √(N : ℝ))‖ ^ (M N) *
                  ‖Complex.exp (-Complex.I * (N : ℂ) * ((u / √(N : ℝ) : ℝ) : ℂ))‖ *
                  ‖saddleKernel r (u / √(N : ℝ))‖ := by
                simp only [saddleIntegrand, norm_mul, norm_pow]
            _ = ‖phaseRatio T P s r (u / √(N : ℝ))‖ ^ (M N) * 1 *
                  ‖saddleKernel r (u / √(N : ℝ))‖ := by
                rw [show -Complex.I * (N : ℂ) * ((u / √(N : ℝ) : ℝ) : ℂ) =
                  ((-((N : ℝ) * (u / √(N : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I]
            _ ≤ Real.exp (-c₁ * (u / √(N : ℝ)) ^ 2) ^ (M N) * 1 * 1 := by
                gcongr
                dsimp only [saddleKernel]
                exact norm_one_sub_div_one_sub_cexp_le_one hr.le _
            _ = Real.exp (-c₁ * (u / √(N : ℝ)) ^ 2) ^ (M N) := by ring
        have hexp_eq : Real.exp (-c₁ * (u / √(N : ℝ)) ^ 2) ^ (M N) =
            Real.exp (-c₁ * ((M N : ℝ) / N) * u ^ 2) := by
          rw [← Real.exp_nat_mul, div_pow, Real.sq_sqrt hN_pos.le]
          congr 1; ring
        refine hF_le.trans (hexp_eq.le.trans (Real.exp_le_exp.mpr ?_))
        have hMN' : α / 2 ≤ (M N : ℝ) / N := (hN₀_ge N hN_ge).2
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMN' hc₁.le) (sq_nonneg u)]
      · rw [Set.indicator_of_notMem hu, norm_zero]
        exact (Real.exp_pos _).le
  have hI_int : Tendsto (fun N : ℕ ↦ ∫ u : ℝ, G N u) atTop
      (𝓝 (∫ u : ℝ, Complex.exp (-b * (u : ℂ) ^ 2))) :=
    (tendsto_add_atTop_iff_nat N₀).mp (hshift.congr fun k ↦ by rw [add_comm N₀ k])
  have hlim : Tendsto (fun N : ℕ ↦ (c₀ : ℂ) * ∫ u : ℝ, G N u) atTop (𝓝 1) := by
    have hg := hI_int.const_mul (c₀ : ℂ)
    rwa [integral_gaussian_complex hb_re, real_sqrt_gaussian_cancel hα hvar] at hg
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsub_var : (√(N : ℝ) : ℂ) * ∫ θ in (-δ)..δ, saddleIntegrand T P s r (M N) N θ =
      ∫ u in (-δ * √(N : ℝ))..(δ * √(N : ℝ)),
        saddleIntegrand T P s r (M N) N (u / √(N : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := -δ) (b := δ)
      (f := fun u ↦ saddleIntegrand T P s r (M N) N (u / √(N : ℝ))) hsqrt_pos.ne'
    have heq_fun : (fun θ : ℝ ↦ saddleIntegrand T P s r (M N) N (√(N : ℝ) * θ / √(N : ℝ))) =
        saddleIntegrand T P s r (M N) N := by
      funext θ; rw [mul_div_cancel_left₀ θ hsqrt_pos.ne']
    rw [heq_fun] at hcomp
    rw [hcomp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hsqrt_pos.ne', Complex.ofReal_one, one_mul, mul_comm (√(N : ℝ)) (-δ),
      mul_comm (√(N : ℝ)) δ]
  have hind : ∫ u in (-δ * √(N : ℝ))..(δ * √(N : ℝ)),
      saddleIntegrand T P s r (M N) N (u / √(N : ℝ)) = ∫ u : ℝ, G N u := by
    rw [intervalIntegral.integral_of_le (by nlinarith [hδ, hsqrt_pos]),
      MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [← hind, ← hsub_var, mul_assoc]

private lemma cmplx_saddle_factor (r s q : ℝ) (hq : q ≠ 0) (J : ℂ) :
    (((1 - r) * s / q : ℝ) : ℂ) * (((q : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹ * J) =
      ((s / (2 * Real.pi) : ℝ) : ℂ) * ((1 - (r : ℂ)) * J) := by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hq, Real.pi_ne_zero]

/-- Steepest-descent saddle-point asymptotic on `C_r` (`L1255–1307`). -/
theorem tendsto_circleIntegral_saddle_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
    {s r α : ℝ} (hs : 0 < s) (hr : 0 < r) (hr1 : r ≠ 1) (hα : α ∈ Set.Ioo 0 1)
    (hsaddle : α * tiltedMean T P s r = 1) (hvar : 0 < tiltedVar T P s r)
    {M : ℕ → ℕ}
    (hM_asymp : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ))) :
    Tendsto (fun N : ℕ ↦
      ((1 - r) * √(2 * Real.pi * α * N * tiltedVar T P s r)) /
          (tauPgfReal T P s r ^ M N / r ^ N) *
        ((2 * Real.pi * Complex.I)⁻¹ *
          ∮ z in C(0, r), tauPgf T P s z ^ M N / ((1 - z) * z ^ (N + 1))).re)
      atTop (𝓝 1) := by
  let σ2 : ℝ := tiltedVar T P s r
  let p : ℝ := tauPgfReal T P s r
  have hp_pos : 0 < p := tauPgfReal_pos hT hindep hid hpos hs hr
  have hM_div_sqrt := tendsto_div_sqrt_zero_of_isLittleO hM_asymp
  have hM_div_N := tendsto_div_nat_of_isLittleO_sqrt hM_asymp
  obtain ⟨c₁, δ₁, hc₁, hδ₁, hsubg⟩ := norm_phaseRatio_le_exp_neg_sq hT hindep hid hpos hs hr hvar
  obtain ⟨C, δ₂, _hC, hδ₂, hlog⟩ := clog_phaseRatio_local_bound hT hindep hid hpos hs hr
  let δ : ℝ := min δ₁ (min δ₂ (Real.pi / 2))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (half_pos Real.pi_pos))
  have hδ_pi : δ < Real.pi := (min_le_right _ _ |>.trans (min_le_right _ _)).trans_lt
    (half_lt_self Real.pi_pos)
  obtain ⟨η, hη, hoff⟩ :=
    norm_phaseRatio_lt_one_sub_of_abs_ge hT hindep hid hpos hs hr hvar hδ
  let c₀ : ℝ := √(α * σ2 / (2 * Real.pi))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity [hα.1, hvar, Real.pi_pos])
  have hK_cont : Continuous (saddleKernel r) := continuous_const.div
    (continuous_const.sub (continuous_const.mul
      ((continuous_const.mul Complex.continuous_ofReal).cexp)))
    (one_sub_mul_cexp_ne_zero hr.le hr1)
  have hF_cont (N : ℕ) : Continuous (saddleIntegrand T P s r (M N) N) :=
    (((continuous_phaseRatio hT hindep hid hpos hs r).pow (M N)).mul
      ((continuous_const.mul Complex.continuous_ofReal).cexp)).mul hK_cont
  have hI_outer := tendsto_outer_saddle_integral hr.le hα.1 hc₀ hδ hδ_pi hη hoff hM_div_N
  have hI_inner := tendsto_inner_saddle_integral hT hindep hid hpos hs hr hr1 hα.1 hsaddle hvar
    hc₁ hδ (min_le_left _ _) hδ₂ hsubg hlog hM_div_sqrt hM_div_N
  have htotal : Tendsto (fun N : ℕ ↦
      (c₀ : ℂ) * (√(N : ℝ) : ℂ) * ∫ θ in (-Real.pi)..Real.pi, saddleIntegrand T P s r (M N) N θ)
      atTop (𝓝 1) := by
    have hadd := hI_inner.add hI_outer
    rw [add_zero] at hadd
    refine hadd.congr fun N ↦ ?_
    have hi1 : IntervalIntegrable (saddleIntegrand T P s r (M N) N) volume (-Real.pi) (-δ) :=
      (hF_cont N).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (saddleIntegrand T P s r (M N) N) volume (-δ) δ :=
      (hF_cont N).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (saddleIntegrand T P s r (M N) N) volume δ Real.pi :=
      (hF_cont N).intervalIntegrable _ _
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, saddleIntegrand T P s r (M N) N θ =
        (∫ θ in (-δ)..δ, saddleIntegrand T P s r (M N) N θ) +
          ((∫ θ in (-Real.pi)..(-δ), saddleIntegrand T P s r (M N) N θ) +
            ∫ θ in δ..Real.pi, saddleIntegrand T P s r (M N) N θ) := by
      have h13 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2] at h13
      rw [← h13]; ring
    dsimp only [c₀, σ2]
    rw [hsplit]; ring
  have hre : Tendsto (fun N : ℕ ↦
      ((c₀ : ℂ) * (√(N : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, saddleIntegrand T P s r (M N) N θ).re) atTop (𝓝 1) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp htotal
    rw [Complex.one_re] at h
    exact h
  refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_eq : √(2 * Real.pi * α * N * σ2) / (2 * Real.pi) = c₀ * √(N : ℝ) := by
    have h1 : 0 ≤ √(2 * Real.pi * α * N * σ2) / (2 * Real.pi) := by
      positivity [hα.1, hvar, Real.pi_pos]
    have h2 : 0 ≤ c₀ * √(N : ℝ) := by positivity [hc₀]
    rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
    congr 1
    dsimp only [c₀]
    rw [div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity [hα.1, hvar, Real.pi_pos, hN_pos]),
      Real.sq_sqrt (by positivity [hα.1, hvar, Real.pi_pos]), Real.sq_sqrt hN_pos.le]
    field_simp [Real.pi_ne_zero]
  have hcirc := circleIntegral_tauPgf_pow_eq_intervalIntegral hT hindep hid hpos hs hr hr1 (M N) N
  have hpr_ne : p ^ (M N) / r ^ N ≠ 0 :=
    (div_pos (pow_pos hp_pos (M N)) (pow_pos hr N)).ne'
  have hcmplx : (((1 - r) * √(2 * Real.pi * α * N * σ2) / (p ^ (M N) / r ^ N) : ℝ) : ℂ) *
      ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(0, r), tauPgf T P s z ^ M N / ((1 - z) * z ^ (N + 1))) =
      (c₀ : ℂ) * (√(N : ℝ) : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi, saddleIntegrand T P s r (M N) N θ := by
    rw [hcirc]
    have hpull : (1 - (r : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
        phaseRatio T P s r θ ^ (M N) * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) /
          (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ∫ θ in (-Real.pi)..Real.pi, saddleIntegrand T P s r (M N) N θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp only [saddleIntegrand, saddleKernel]; ring
    calc (((1 - r) * √(2 * Real.pi * α * N * σ2) / (p ^ (M N) / r ^ N) : ℝ) : ℂ) *
          (((p ^ (M N) / r ^ N : ℝ) : ℂ) * (2 * Real.pi : ℂ)⁻¹ * _)
        = ((√(2 * Real.pi * α * N * σ2) / (2 * Real.pi) : ℝ) : ℂ) *
            ((1 - (r : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
              phaseRatio T P s r θ ^ (M N) * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) /
                (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
          cmplx_saddle_factor r _ (p ^ (M N) / r ^ N) hpr_ne _
      _ = (c₀ : ℂ) * (√(N : ℝ) : ℂ) *
            ∫ θ in (-Real.pi)..Real.pi, saddleIntegrand T P s r (M N) N θ := by
          rw [hpull, hsqrt_eq, Complex.ofReal_mul]
  rw [← hcmplx, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Algebraic identity rewriting `p_s(r)^M / r^N` in terms of the saddle rate `saddleRate`
and fractional deviation `M - α N` (`L557–559`, `L1235–1239`). -/
theorem tauPgfReal_pow_div_pow_eq_saddleRate {p r α : ℝ} (hp : 0 < p) (hr : 0 < r) (M N : ℕ) :
    p ^ M / r ^ N =
      p ^ ((M : ℝ) - α * (N : ℝ)) * Real.exp (-(N : ℝ) * saddleRate α p r) := by
  rw [saddleRate_def,
    show -(N : ℝ) * (Real.log r - α * Real.log p) =
      Real.log p * (α * (N : ℝ)) + Real.log r * (-(N : ℝ)) by ring,
    Real.exp_add, ← Real.rpow_def_of_pos hp, ← Real.rpow_def_of_pos hr,
    ← mul_assoc, ← Real.rpow_add hp, sub_add_cancel, Real.rpow_natCast,
    Real.rpow_neg hr.le, Real.rpow_natCast, div_eq_mul_inv]

end SteepestDescent

/-! ### Sharp repaired large-deviation theorems (`thm:LD`, `eq:right-box`, `eq:left-box`) -/

section LargeDeviationTheorems

private lemma div_mul_eq_div_div_self (a b c : ℝ) : a / b * c = c / (b / a) := by
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm a c]

private lemma neg_div_div_eq (a b c d : ℝ) :
    ((1 - d) * c) / b * a = (-a) / (b / ((d - 1) * c)) := by
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  congr 1; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
variable (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
variable (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
variable {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
variable {z : ℝ → ℝ} (hz_pos : ∀ s > 0, 0 < z s)
variable (hz_eq : ∀ s > 0, α * tiltedMean T P s (z s) = 1)
variable (hz_var : ∀ s > 0, 0 < tiltedVar T P s (z s))
variable {sStar : ℝ} (hsStar : 0 < sStar) (hstar : α * tiltedMean T P sStar 1 = 1)

include hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar

/-- Sharp repaired `\label{thm:LD}`, `\label{eq:right-box}` (`L545–549`, `L1255–1275`):
for `s > s^*` and `M N - α N = o(\sqrt{N})`, including the missing factor `p_s(z(s))^{M - α N}`
yields convergence of the ratio to `1`. -/
theorem thmLD_right_box_repaired {M : ℕ → ℕ}
    (hM_asymp : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ)))
    {s : ℝ} (hs : sStar < s) :
    Tendsto (fun N : ℕ ↦
      P.real {ω | s ≤ maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω))} /
        (tauPgfReal T P s (z s) ^ ((M N : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((1 - z s) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
      atTop (𝓝 1) := by
  have hs0 : 0 < s := hsStar.trans hs
  have hz_lt : z s < 1 :=
    saddle_lt_one_of_gt hT hindep hid hpos (fun t ht ↦ ⟨z t, hz_pos t ht, hz_var t ht⟩)
      hsStar hs0 (hz_pos s hs0) hα.1 hstar (hz_eq s hs0) hs
  have hz_mem : z s ∈ Set.Ioo 0 1 := ⟨hz_pos s hs0, hz_lt⟩
  have hp_pos : 0 < tauPgfReal T P s (z s) :=
    tauPgfReal_pos hT hindep hid hpos hs0 (hz_pos s hs0)
  have hcirc := tendsto_circleIntegral_saddle_asymptotic hT hindep hid hpos hs0 (hz_pos s hs0)
    hz_lt.ne hα (hz_eq s hs0) (hz_var s hs0) hM_asymp
  obtain ⟨hnn, hzero⟩ := ae_pos_parts_ld hpos
  refine hcirc.congr' ?_
  filter_upwards [eventually_one_le_and_le_of_isLittleO_sqrt hα hM_asymp] with N ⟨hM1, hMN⟩
  have heq_int := congrArg Complex.re
    (maxMinSpacing_ge_eq_circleIntegral hT hindep hid hnn hzero hM1 hMN s hz_mem)
  rw [Complex.ofReal_re] at heq_int
  rw [heq_int, ← tauPgfReal_pow_div_pow_eq_saddleRate hp_pos (hz_pos s hs0) (M N) N]
  exact div_mul_eq_div_div_self _ _ _

/-- `Asymptotics.IsEquivalent` form of `thmLD_right_box_repaired`. -/
theorem thmLD_right_box_repaired_isEquivalent {M : ℕ → ℕ}
    (hM_asymp : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ)))
    {s : ℝ} (hs : sStar < s) :
    (fun N : ℕ ↦ P.real {ω | s ≤ maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω))}) ~[atTop]
      fun N : ℕ ↦
        tauPgfReal T P s (z s) ^ ((M N : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((1 - z s) * √(2 * Real.pi * α * N * tiltedVar T P s (z s))) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (thmLD_right_box_repaired hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar hM_asymp hs)

/-- Sharp repaired `\label{thm:LD}`, `\label{eq:left-box}` (`L551–555`, `L1276–1306`):
for `0 < s < s^*` and `M N - α N = o(\sqrt{N})`, including the missing factor `p_s(z(s))^{M - α N}`
yields convergence of the ratio to `1`. -/
theorem thmLD_left_box_repaired {M : ℕ → ℕ}
    (hM_asymp : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ)))
    {s : ℝ} (hs0 : 0 < s) (hs : s < sStar) :
    Tendsto (fun N : ℕ ↦
      P.real {ω | maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω)) < s} /
        (tauPgfReal T P s (z s) ^ ((M N : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((z s - 1) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
      atTop (𝓝 1) := by
  have hz_gt : 1 < z s :=
    saddle_gt_one_of_lt hT hindep hid hpos (fun t ht ↦ ⟨z t, hz_pos t ht, hz_var t ht⟩)
      hsStar hs0 (hz_pos s hs0) hα.1 hstar (hz_eq s hs0) hs
  have hp_pos : 0 < tauPgfReal T P s (z s) :=
    tauPgfReal_pos hT hindep hid hpos hs0 (hz_pos s hs0)
  have hcirc := tendsto_circleIntegral_saddle_asymptotic hT hindep hid hpos hs0 (hz_pos s hs0)
    hz_gt.ne' hα (hz_eq s hs0) (hz_var s hs0) hM_asymp
  refine hcirc.congr' ?_
  filter_upwards [eventually_one_le_and_le_of_isLittleO_sqrt hα hM_asymp] with N ⟨hM1, hMN⟩
  have heq_int := congrArg Complex.re
    (maxMinSpacing_lt_eq_neg_circleIntegral hT hindep hid hpos hM1 hMN hs0 hz_gt)
  rw [Complex.ofReal_re, Complex.neg_re] at heq_int
  rw [heq_int, ← tauPgfReal_pow_div_pow_eq_saddleRate hp_pos (hz_pos s hs0) (M N) N]
  exact neg_div_div_eq _ _ _ _

/-- `Asymptotics.IsEquivalent` form of `thmLD_left_box_repaired`. -/
theorem thmLD_left_box_repaired_isEquivalent {M : ℕ → ℕ}
    (hM_asymp : (fun N : ℕ ↦ (M N : ℝ) - α * (N : ℝ)) =o[atTop] (fun N : ℕ ↦ √(N : ℝ)))
    {s : ℝ} (hs0 : 0 < s) (hs : s < sStar) :
    (fun N : ℕ ↦ P.real {ω | maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω)) < s}) ~[atTop]
      fun N : ℕ ↦
        tauPgfReal T P s (z s) ^ ((M N : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((z s - 1) * √(2 * Real.pi * α * N * tiltedVar T P s (z s))) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (thmLD_left_box_repaired hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar
      hM_asymp hs0 hs)

/-- Repaired `\label{thm:LD}`, `\label{eq:right-box}` specialized to
`M = \lfloor \alpha N \rfloor`. -/
theorem thmLD_right_box_floor {s : ℝ} (hs : sStar < s) :
    Tendsto (fun N : ℕ ↦
      P.real {ω | s ≤ maxMinSpacing ⌊α * (N : ℝ)⌋₊ N (walkPos (fun j ↦ T j ω))} /
        (tauPgfReal T P s (z s) ^ ((⌊α * (N : ℝ)⌋₊ : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((1 - z s) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
      atTop (𝓝 1) :=
  thmLD_right_box_repaired hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar
    (isLittleO_floor_sub_mul_sqrt hα.1.le) hs

/-- `Asymptotics.IsEquivalent` form of `thmLD_right_box_floor`. -/
theorem thmLD_right_box_floor_isEquivalent {s : ℝ} (hs : sStar < s) :
    (fun N : ℕ ↦ P.real {ω | s ≤ maxMinSpacing ⌊α * (N : ℝ)⌋₊ N (walkPos (fun j ↦ T j ω))})
      ~[atTop] fun N : ℕ ↦
        tauPgfReal T P s (z s) ^ ((⌊α * (N : ℝ)⌋₊ : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((1 - z s) * √(2 * Real.pi * α * N * tiltedVar T P s (z s))) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (thmLD_right_box_floor hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar hs)

/-- Repaired `\label{thm:LD}`, `\label{eq:left-box}` specialized to
`M = \lfloor \alpha N \rfloor`. -/
theorem thmLD_left_box_floor {s : ℝ} (hs0 : 0 < s) (hs : s < sStar) :
    Tendsto (fun N : ℕ ↦
      P.real {ω | maxMinSpacing ⌊α * (N : ℝ)⌋₊ N (walkPos (fun j ↦ T j ω)) < s} /
        (tauPgfReal T P s (z s) ^ ((⌊α * (N : ℝ)⌋₊ : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((z s - 1) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
      atTop (𝓝 1) :=
  thmLD_left_box_repaired hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar
    (isLittleO_floor_sub_mul_sqrt hα.1.le) hs0 hs

/-- `Asymptotics.IsEquivalent` form of `thmLD_left_box_floor`. -/
theorem thmLD_left_box_floor_isEquivalent {s : ℝ} (hs0 : 0 < s) (hs : s < sStar) :
    (fun N : ℕ ↦ P.real {ω | maxMinSpacing ⌊α * (N : ℝ)⌋₊ N (walkPos (fun j ↦ T j ω)) < s})
      ~[atTop] fun N : ℕ ↦
        tauPgfReal T P s (z s) ^ ((⌊α * (N : ℝ)⌋₊ : ℝ) - α * (N : ℝ)) *
          Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((z s - 1) * √(2 * Real.pi * α * N * tiltedVar T P s (z s))) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (thmLD_left_box_floor hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar hs0 hs)

/-- Exact-ratio `\label{thm:LD}`, `\label{eq:right-box}` (`L545–549`): when `M N = \alpha N`
eventually, the literal formula without `p_s(z(s))^{M - \alpha N}` holds for `s > s^*`. -/
theorem thmLD_right_box_exact {M : ℕ → ℕ}
    (hM_exact : ∀ᶠ N in atTop, (M N : ℝ) = α * (N : ℝ)) {s : ℝ} (hs : sStar < s) :
    Tendsto (fun N : ℕ ↦
      P.real {ω | s ≤ maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω))} /
        (Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((1 - z s) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
      atTop (𝓝 1) := by
  refine (thmLD_right_box_repaired hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar
    (isLittleO_of_eventually_eq hM_exact) hs).congr' ?_
  filter_upwards [hM_exact] with N hN
  simp [sub_eq_zero.mpr hN]

/-- `Asymptotics.IsEquivalent` form of `thmLD_right_box_exact`. -/
theorem thmLD_right_box_exact_isEquivalent {M : ℕ → ℕ}
    (hM_exact : ∀ᶠ N in atTop, (M N : ℝ) = α * (N : ℝ)) {s : ℝ} (hs : sStar < s) :
    (fun N : ℕ ↦ P.real {ω | s ≤ maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω))}) ~[atTop]
      fun N : ℕ ↦
        Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((1 - z s) * √(2 * Real.pi * α * N * tiltedVar T P s (z s))) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (thmLD_right_box_exact hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar hM_exact hs)

/-- Exact-ratio `\label{thm:LD}`, `\label{eq:left-box}` (`L551–555`): when `M N = \alpha N`
eventually, the literal formula without `p_s(z(s))^{M - \alpha N}` holds for `0 < s < s^*`. -/
theorem thmLD_left_box_exact {M : ℕ → ℕ}
    (hM_exact : ∀ᶠ N in atTop, (M N : ℝ) = α * (N : ℝ))
    {s : ℝ} (hs0 : 0 < s) (hs : s < sStar) :
    Tendsto (fun N : ℕ ↦
      P.real {ω | maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω)) < s} /
        (Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((z s - 1) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
      atTop (𝓝 1) := by
  refine (thmLD_left_box_repaired hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar
    (isLittleO_of_eventually_eq hM_exact) hs0 hs).congr' ?_
  filter_upwards [hM_exact] with N hN
  simp [sub_eq_zero.mpr hN]

/-- `Asymptotics.IsEquivalent` form of `thmLD_left_box_exact`. -/
theorem thmLD_left_box_exact_isEquivalent {M : ℕ → ℕ}
    (hM_exact : ∀ᶠ N in atTop, (M N : ℝ) = α * (N : ℝ))
    {s : ℝ} (hs0 : 0 < s) (hs : s < sStar) :
    (fun N : ℕ ↦ P.real {ω | maxMinSpacing (M N) N (walkPos (fun j ↦ T j ω)) < s}) ~[atTop]
      fun N : ℕ ↦
        Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
          ((z s - 1) * √(2 * Real.pi * α * N * tiltedVar T P s (z s))) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (thmLD_left_box_exact hT hindep hid hpos hα hz_pos hz_eq hz_var hsStar hstar
      hM_exact hs0 hs)

end LargeDeviationTheorems

/-! ### Explicit `Exp(1)` witness and Erratum 1 disproofs -/

section ExponentialCounterexample

/-- Closed real first-passage PGF `p_s(r) = r e^{s(r - 1)}` for i.i.d. `Exp(1)` gaps. -/
theorem tauPgfReal_exp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    tauPgfReal T P s r = r * Real.exp (s * (r - 1)) := by
  have hC := tauPgf_exp hindep hlaw hs (r : ℂ)
  rw [tauPgf_ofReal_eq_tauPgfReal] at hC
  exact Complex.ofReal_injective (by simpa using hC)

/-- Closed tilted mean `\mu(r, s) = 1 + s r` for i.i.d. `Exp(1)` gaps (`0 ≤ s`, `0 < r`). -/
theorem tiltedMean_exp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    tiltedMean T P s r = 1 + s * r := by
  have hfun : tauPgfReal T P s = fun x : ℝ ↦ x * Real.exp (s * (x - 1)) :=
    funext (tauPgfReal_exp_eq hindep hlaw hs)
  have hd : HasDerivAt (fun x : ℝ ↦ x * Real.exp (s * (x - 1)))
      ((1 + s * r) * Real.exp (s * (r - 1))) r := by
    have h1 := (hasDerivAt_id' r).mul (((hasDerivAt_id' r).sub_const 1).const_mul s).exp
    convert h1 using 1; ring
  rw [tiltedMean_def, hfun, hd.deriv]
  dsimp only
  have hexp : Real.exp (s * (r - 1)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hr.ne', hexp]

/-- Closed tilted variance `\sigma^2(s, r) = s r` for i.i.d. `Exp(1)` gaps (`0 ≤ s`, `0 < r`). -/
theorem tiltedVar_exp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    tiltedVar T P s r = s * r := by
  have hev : tiltedMean T P s =ᶠ[𝓝 r] fun x : ℝ ↦ 1 + s * x :=
    (isOpen_Ioi.eventually_mem hr).mono fun _ hx ↦ tiltedMean_exp_eq hindep hlaw hs hx
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + s * x) s r := by
    simpa only [mul_one] using ((hasDerivAt_id' r).const_mul s).const_add (1 : ℝ)
  rw [tiltedVar_def, hev.deriv_eq, hd.deriv, mul_comm]

private noncomputable def expPiMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

private lemma measurable_expCoord (n : ℕ) : Measurable (fun ω : ℕ → ℝ ↦ ω n) :=
  measurable_pi_apply n

private lemma iIndepFun_expCoord : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) expPiMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma isProbabilityMeasure_expPiMeasure : IsProbabilityMeasure expPiMeasure :=
  iIndepFun_expCoord.isProbabilityMeasure

private lemma hasLaw_expCoord (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (expMeasure 1) expPiMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_expCoord n).aemeasurable, Measure.infinitePi_map_eval _ n⟩

private lemma identDistrib_expCoord (n : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω n) (fun ω : ℕ → ℝ ↦ ω 0) expPiMeasure expPiMeasure :=
  (hasLaw_expCoord n).identDistrib (hasLaw_expCoord 0)

private lemma ae_pos_expCoord_zero : ∀ᵐ ω ∂expPiMeasure, 0 < ω 0 :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_expCoord 0)

/-- Joint non-vacuity witness for `\label{thm:LD}`: the i.i.d. `Exp(1)` coordinate process on
`ℕ → ℝ` with `\alpha = 1 / 2`, `z(s) = 1 / s`, and `s^* = 1` jointly satisfies all standing and
local hypotheses of the large-deviation theorem. -/
theorem exists_thmLD_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : ℕ → Ω → ℝ) (α : ℝ) (z : ℝ → ℝ) (sStar : ℝ),
      (∀ n, Measurable (T n)) ∧
      iIndepFun T P ∧
      (∀ n, IdentDistrib (T n) (T 0) P P) ∧
      (∀ᵐ ω ∂P, 0 < T 0 ω) ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ s > 0, 0 < z s) ∧
      (∀ s > 0, α * tiltedMean T P s (z s) = 1) ∧
      (∀ s > 0, 0 < tiltedVar T P s (z s)) ∧
      0 < sStar ∧
      α * tiltedMean T P sStar 1 = 1 ∧
      α = 1 / 2 ∧
      (∀ s > 0, z s = 1 / s) ∧
      sStar = 1 := by
  refine ⟨ℕ → ℝ, inferInstance, expPiMeasure, isProbabilityMeasure_expPiMeasure,
    fun n ω ↦ ω n, 1 / 2, fun s ↦ 1 / s, 1, measurable_expCoord,
    iIndepFun_expCoord, identDistrib_expCoord, ae_pos_expCoord_zero,
    ⟨by norm_num, by norm_num⟩, fun s hs ↦ one_div_pos.mpr hs, fun s hs ↦ ?_, fun s hs ↦ ?_,
    one_pos, ?_, rfl, fun _ _ ↦ rfl, rfl⟩
  · rw [tiltedMean_exp_eq iIndepFun_expCoord hasLaw_expCoord hs.le (one_div_pos.mpr hs)]
    field_simp [hs.ne']; norm_num
  · rw [tiltedVar_exp_eq iIndepFun_expCoord hasLaw_expCoord hs.le (one_div_pos.mpr hs)]
    field_simp [hs.ne']; norm_num
  · rw [tiltedMean_exp_eq iIndepFun_expCoord hasLaw_expCoord zero_le_one one_pos]
    norm_num

private lemma floor_half_odd (k : ℕ) :
    ((⌊(1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)⌋₊ : ℝ) - (1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) =
      -(1 / 2 : ℝ) := by
  have hfl : ⌊(1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor <;> linarith
  rw [hfl]; push_cast; ring

private lemma rpow_neg_half_ne_one {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    p ^ (-(1 / 2 : ℝ)) ≠ 1 := by
  intro heq
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow hp, Real.log_one, mul_eq_zero] at hlog
  rcases hlog with h0 | h0
  · norm_num at h0
  · exact hp1 ((Real.log_eq_zero.mp h0).resolve_left hp.ne' |>.resolve_right (by linarith))

private lemma div_mul_div_cancel_factor {a b c d : ℝ} (hb : b ≠ 0) :
    a / (b * c / d) * b = a / (c / d) := by
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_mul_eq_mul_div,
    mul_comm b c, mul_div_mul_right _ _ hb]

/-- Erratum 1 disproof (`\label{thm:LD}`, `\label{eq:right-box}` L544–549): the literal
`M = \lfloor \alpha N \rfloor` formula without `p_s(z(s))^{M - \alpha N}` is false for `s > s^*`.
Along `Exp(1)` gaps with `\alpha = 1 / 2`, `z(s) = 1 / s`, `s^* = 1`, `s = 2`, and odd
`N = 2 k + 1`, the literal ratio converges to `p_2(1 / 2)^{-1/2} = (2 e)^{1/2} ≠ 1`. -/
theorem not_thmLD_literal_floor_right :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ},
        (∀ n, Measurable (T n)) →
        iIndepFun T P →
        (∀ n, IdentDistrib (T n) (T 0) P P) →
        (∀ᵐ ω ∂P, 0 < T 0 ω) →
        ∀ {α : ℝ}, α ∈ Set.Ioo 0 1 →
        ∀ {z : ℝ → ℝ}, (∀ s > 0, 0 < z s) →
        (∀ s > 0, α * tiltedMean T P s (z s) = 1) →
        (∀ s > 0, 0 < tiltedVar T P s (z s)) →
        ∀ {sStar : ℝ}, 0 < sStar → α * tiltedMean T P sStar 1 = 1 →
        ∀ {s : ℝ}, sStar < s →
        Tendsto (fun N : ℕ ↦
          P.real {ω | s ≤ maxMinSpacing ⌊α * (N : ℝ)⌋₊ N (walkPos (fun j ↦ T j ω))} /
            (Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
              ((1 - z s) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
          atTop (𝓝 1)) := by
  intro hlit
  let T : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let z : ℝ → ℝ := fun s ↦ 1 / s
  have hT : ∀ n, Measurable (T n) := measurable_expCoord
  have hindep : iIndepFun T expPiMeasure := iIndepFun_expCoord
  have hid : ∀ n, IdentDistrib (T n) (T 0) expPiMeasure expPiMeasure := identDistrib_expCoord
  have hpos : ∀ᵐ ω ∂expPiMeasure, 0 < T 0 ω := ae_pos_expCoord_zero
  have hz_pos : ∀ s > 0, 0 < z s := fun s hs ↦ one_div_pos.mpr hs
  have hz_eq : ∀ s > 0, (1 / 2 : ℝ) * tiltedMean T expPiMeasure s (z s) = 1 := fun s hs ↦ by
    rw [tiltedMean_exp_eq hindep hasLaw_expCoord hs.le (hz_pos s hs)]
    dsimp only [z]; field_simp [hs.ne']; norm_num
  have hz_var : ∀ s > 0, 0 < tiltedVar T expPiMeasure s (z s) := fun s hs ↦ by
    rw [tiltedVar_exp_eq hindep hasLaw_expCoord hs.le (hz_pos s hs)]
    dsimp only [z]; field_simp [hs.ne']; norm_num
  have hstar : (1 / 2 : ℝ) * tiltedMean T expPiMeasure 1 1 = 1 := by
    rw [tiltedMean_exp_eq hindep hasLaw_expCoord zero_le_one one_pos]; norm_num
  have hlit2 := hlit hT hindep hid hpos (α := 1 / 2) ⟨by norm_num, by norm_num⟩ hz_pos hz_eq hz_var
    (sStar := 1) one_pos hstar (s := 2) one_lt_two
  have hrep2 := thmLD_right_box_floor hT hindep hid hpos (α := 1 / 2) ⟨by norm_num, by norm_num⟩
    hz_pos hz_eq hz_var (sStar := 1) one_pos hstar (s := 2) one_lt_two
  let p : ℝ := tauPgfReal T expPiMeasure 2 (z 2)
  have hp_eq : p = 1 / (2 * Real.exp 1) := by
    dsimp only [p, T, z]
    rw [tauPgfReal_exp_eq hindep hasLaw_expCoord (by norm_num) (1 / 2)]
    rw [show (2 : ℝ) * (1 / 2 - 1) = -1 by norm_num, Real.exp_neg]
    ring
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have hp_ne : p ≠ 1 := by
    rw [hp_eq]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    intro h
    have h1 : (1 : ℝ) = 2 * Real.exp 1 := by rwa [div_eq_one_iff_eq (by positivity)] at h
    linarith
  have hodd : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h1 := hlit2.comp hodd
  have h2 : Tendsto (fun k : ℕ ↦
      expPiMeasure.real {ω | (2 : ℝ) ≤
        maxMinSpacing ⌊(1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)⌋₊ (2 * k + 1)
          (walkPos (fun j ↦ T j ω))} /
        (Real.exp (-((2 * k + 1 : ℕ) : ℝ) * saddleRate (1 / 2) p (z 2)) /
          ((1 - z 2) * √(2 * Real.pi * (1 / 2) * (2 * k + 1 : ℕ) *
            tiltedVar T expPiMeasure 2 (z 2)))))
      atTop (𝓝 (p ^ (-(1 / 2 : ℝ)))) := by
    have hmul := (hrep2.comp hodd).mul_const (p ^ (-(1 / 2 : ℝ)))
    rw [one_mul] at hmul
    refine hmul.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, p]
    rw [floor_half_odd k]
    exact div_mul_div_cancel_factor (Real.rpow_pos_of_pos hp_pos _).ne'
  exact rpow_neg_half_ne_one hp_pos hp_ne (tendsto_nhds_unique h2 h1)

/-- Erratum 1 disproof (`\label{thm:LD}`, `\label{eq:left-box}` L551–555): the literal
`M = \lfloor \alpha N \rfloor` formula without `p_s(z(s))^{M - \alpha N}` is false for
`0 < s < s^*`. Along `Exp(1)` gaps with `\alpha = 1 / 2`, `z(s) = 1 / s`, `s^* = 1`, `s = 1 / 2`,
and odd `N = 2 k + 1`, the literal ratio converges to
`p_{1/2}(2)^{-1/2} = (2 e^{1/2})^{-1/2} ≠ 1`. -/
theorem not_thmLD_literal_floor_left :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ},
        (∀ n, Measurable (T n)) →
        iIndepFun T P →
        (∀ n, IdentDistrib (T n) (T 0) P P) →
        (∀ᵐ ω ∂P, 0 < T 0 ω) →
        ∀ {α : ℝ}, α ∈ Set.Ioo 0 1 →
        ∀ {z : ℝ → ℝ}, (∀ s > 0, 0 < z s) →
        (∀ s > 0, α * tiltedMean T P s (z s) = 1) →
        (∀ s > 0, 0 < tiltedVar T P s (z s)) →
        ∀ {sStar : ℝ}, 0 < sStar → α * tiltedMean T P sStar 1 = 1 →
        ∀ {s : ℝ}, 0 < s → s < sStar →
        Tendsto (fun N : ℕ ↦
          P.real {ω | maxMinSpacing ⌊α * (N : ℝ)⌋₊ N (walkPos (fun j ↦ T j ω)) < s} /
            (Real.exp (-(N : ℝ) * saddleRate α (tauPgfReal T P s (z s)) (z s)) /
              ((z s - 1) * √(2 * Real.pi * α * N * tiltedVar T P s (z s)))))
          atTop (𝓝 1)) := by
  intro hlit
  let T : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  let z : ℝ → ℝ := fun s ↦ 1 / s
  have hT : ∀ n, Measurable (T n) := measurable_expCoord
  have hindep : iIndepFun T expPiMeasure := iIndepFun_expCoord
  have hid : ∀ n, IdentDistrib (T n) (T 0) expPiMeasure expPiMeasure := identDistrib_expCoord
  have hpos : ∀ᵐ ω ∂expPiMeasure, 0 < T 0 ω := ae_pos_expCoord_zero
  have hz_pos : ∀ s > 0, 0 < z s := fun s hs ↦ one_div_pos.mpr hs
  have hz_eq : ∀ s > 0, (1 / 2 : ℝ) * tiltedMean T expPiMeasure s (z s) = 1 := fun s hs ↦ by
    rw [tiltedMean_exp_eq hindep hasLaw_expCoord hs.le (hz_pos s hs)]
    dsimp only [z]; field_simp [hs.ne']; norm_num
  have hz_var : ∀ s > 0, 0 < tiltedVar T expPiMeasure s (z s) := fun s hs ↦ by
    rw [tiltedVar_exp_eq hindep hasLaw_expCoord hs.le (hz_pos s hs)]
    dsimp only [z]; field_simp [hs.ne']; norm_num
  have hstar : (1 / 2 : ℝ) * tiltedMean T expPiMeasure 1 1 = 1 := by
    rw [tiltedMean_exp_eq hindep hasLaw_expCoord zero_le_one one_pos]; norm_num
  have hlit_half := hlit hT hindep hid hpos (α := 1 / 2) ⟨by norm_num, by norm_num⟩ hz_pos hz_eq
    hz_var (sStar := 1) one_pos hstar (s := 1 / 2) (by norm_num) (by norm_num)
  have hrep_half := thmLD_left_box_floor hT hindep hid hpos (α := 1 / 2) ⟨by norm_num, by norm_num⟩
    hz_pos hz_eq hz_var (sStar := 1) one_pos hstar (s := 1 / 2) (by norm_num) (by norm_num)
  let p : ℝ := tauPgfReal T expPiMeasure (1 / 2) (z (1 / 2))
  have hp_eq : p = 2 * Real.exp (1 / 2) := by
    dsimp only [p, T, z]
    rw [tauPgfReal_exp_eq hindep hasLaw_expCoord (by norm_num) (1 / (1 / 2 : ℝ))]
    norm_num
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have hp_ne : p ≠ 1 := by
    rw [hp_eq]
    have hexp : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hodd : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h1 := hlit_half.comp hodd
  have h2 : Tendsto (fun k : ℕ ↦
      expPiMeasure.real {ω | maxMinSpacing ⌊(1 / 2 : ℝ) * ((2 * k + 1 : ℕ) : ℝ)⌋₊ (2 * k + 1)
          (walkPos (fun j ↦ T j ω)) < 1 / 2} /
        (Real.exp (-((2 * k + 1 : ℕ) : ℝ) * saddleRate (1 / 2) p (z (1 / 2))) /
          ((z (1 / 2) - 1) *
            √(2 * Real.pi * (1 / 2) * (2 * k + 1 : ℕ) *
              tiltedVar T expPiMeasure (1 / 2) (z (1 / 2))))))
      atTop (𝓝 (p ^ (-(1 / 2 : ℝ)))) := by
    have hmul := (hrep_half.comp hodd).mul_const (p ^ (-(1 / 2 : ℝ)))
    rw [one_mul] at hmul
    refine hmul.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, p]
    rw [floor_half_odd k]
    exact div_mul_div_cancel_factor (Real.rpow_pos_of_pos hp_pos _).ne'
  exact rpow_neg_half_ne_one hp_pos hp_ne (tendsto_nhds_unique h2 h1)

end ExponentialCounterexample

end Papers.arxiv_2606_04837
