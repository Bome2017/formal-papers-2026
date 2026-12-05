module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics",
   arXiv:2601.17358 (v5), https://arxiv.org/abs/2601.17358. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17358.SuperellipseArea

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Siegel Geometric Relations and Keplerian–Uniform Duality

Formalization of Sections 4 and 5 of Fiedorowicz and Ramalingam (`arXiv:2601.17358v5`):
the generalized Siegel integral relation between sinusoidal spiral arc lengths and Lamé
curve sector areas, its geometric sector-to-arc corollary, the `n = 2` squircle–lemniscate
radial relation `S^4 = 1 + R^2`, the deduction of Theorem 1 at `α = π / 4`, and the physical
duality between Keplerian motion on the Lamé curve and uniform motion on the sinusoidal
spiral, together with its global octant / half-leaf symmetry extension.

## Main declarations

- `Papers.arxiv_2601_17358.siegelRadius`, `Papers.arxiv_2601_17358.siegelAngle`:
  corresponding spiral radius `R = (2 T^n / (1 + T^(2n)))^(1/n)` and angle
  `β = arccos(2 T^n / (1 + T^(2n))) / n` for `T = tan α`.
- `Papers.arxiv_2601_17358.siegel_relation`: Theorem 2 (`\label{siegel_relation}`,
  `\eqref{siegel_eqn}`),
  `∫ r in 0..R, (√(1 - r^(2n)))⁻¹ = 2^(1/n) * ∫ v in 0..T, ((1 + v^(2n))^(1/n))⁻¹`.
- `Papers.arxiv_2601_17358.siegel_corollary`,
  `siegel_corollary_volume_deriv_eq`: Corollary 2, `l = 2^(1 + 1/n) * a` relating spiral arc
  length on
  `[β, π / (2n)]` to Lamé sector area on `[0, α]`.
- `Papers.arxiv_2601_17358.siegel_n2_radial_relation`: Section 4 `n = 2` Remark relating
  radial distances on the squircle `x^4 + y^4 = 1` and lemniscate `r^2 = cos(2θ)` via
  `S^4 = 1 + R^2`.
- `Papers.arxiv_2601_17358.siegel_corollary_pi_div_four`,
  `Papers.arxiv_2601_17358.siegel_deduces_fundamental_integral_theorem`: Remark evaluating
  Corollary 2 at `α = π / 4` and deducing Theorem 1 via the `1/8` and `1/4` Lamé area ratios.
- `Papers.arxiv_2601_17358.kepler_uniform_sector_arc_duality`,
  `Papers.arxiv_2601_17358.kepler_uniform_sector_volume_arc_duality`,
  `Papers.arxiv_2601_17358.kepler_uniform_rate_duality`,
  `Papers.arxiv_2601_17358.exists_kepler_uniform_rate_duality_witness`,
  `Papers.arxiv_2601_17358.kepler_uniform_global_octant_halfLeaf_duality`,
  `Papers.arxiv_2601_17358.keplerSpiralCyclePeriod`,
  `Papers.arxiv_2601_17358.keplerSpiralCyclePeriod_is_order`: Section 5 Keplerian vs.
  uniform motion duality, global symmetry extension across all 8 Lamé octants and `2 n`
  sinusoidal spiral half-leaves, and cycle period `lcm 8 (2 n)`.

## Source correspondence

- Section 4, Theorem 2 (`\label{siegel_relation}`, `\eqref{siegel_eqn}`): `siegelRadius`,
  `siegel_relation`.
- Section 4, Corollary 2: `siegelAngle`, `siegel_corollary`,
  `siegel_corollary_volume_deriv_eq`.
- Section 4, first Remark (`n = 2` squircle–lemniscate radial relation):
  `siegel_n2_radial_relation`.
- Section 4, second Remark: `siegel_corollary_pi_div_four`,
  `siegel_deduces_fundamental_integral_theorem`.
- Section 5 (`\label{physics_interpretation}`, Figure 3):
  `kepler_uniform_sector_arc_duality`, `kepler_uniform_sector_volume_arc_duality`,
  `kepler_uniform_rate_duality`, `exists_kepler_uniform_rate_duality_witness`,
  `kepler_uniform_global_octant_halfLeaf_duality`, `keplerSpiralCyclePeriod`,
  `keplerSpiralCyclePeriod_three`, `keplerSpiralCyclePeriod_is_order`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17358

open Real Set MeasureTheory

private lemma eventually_ne_pair (a b : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a ∧ t ≠ b :=
  Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton a))
    (compl_mem_ae_iff.mpr (measure_singleton b))

/-- Spiral radius `R = (2 T^n / (1 + T^(2n)))^(1/n)` corresponding to `T = tan α`. -/
noncomputable def siegelRadius (n T : ℝ) : ℝ :=
  (2 * T ^ n / (1 + T ^ (2 * n))) ^ (1 / n)

theorem siegelRadius_def (n T : ℝ) :
    siegelRadius n T = (2 * T ^ n / (1 + T ^ (2 * n))) ^ (1 / n) := by
  unfold siegelRadius; rfl

/-- Spiral polar angle `β = arccos(2 T^n / (1 + T^(2n))) / n` with `T = tan α`
corresponding to Lamé polar angle `α ∈ [0, π / 4]`. -/
noncomputable def siegelAngle (n α : ℝ) : ℝ :=
  Real.arccos (2 * Real.tan α ^ n / (1 + Real.tan α ^ (2 * n))) / n

theorem siegelAngle_def (n α : ℝ) :
    siegelAngle n α = Real.arccos (2 * Real.tan α ^ n / (1 + Real.tan α ^ (2 * n))) / n := by
  unfold siegelAngle; rfl

/-- Period `lcm(8, 2n)` of the global octant / half-leaf symmetry pairing between the
8-octant Lamé curve and the `2n`-half-leaf sinusoidal spiral (Section 5, Figure 3). -/
def keplerSpiralCyclePeriod (n : ℕ) : ℕ :=
  Nat.lcm 8 (2 * n)

theorem keplerSpiralCyclePeriod_def (n : ℕ) :
    keplerSpiralCyclePeriod n = Nat.lcm 8 (2 * n) := by
  unfold keplerSpiralCyclePeriod; rfl

/-- For `n = 3`, the full Keplerian–uniform cycle has `24` paired transitions (`(P_1, Q_1)`
through `(P_8, Q_6)` in Figure 3 of `arXiv:2601.17358v5`). -/
theorem keplerSpiralCyclePeriod_three : keplerSpiralCyclePeriod 3 = 24 := by
  decide

/-- For every `n ≥ 1`, `keplerSpiralCyclePeriod n = Nat.lcm 8 (2 * n)` is the exact period
of simultaneous alignment between the 8 Lamé octants and `2 n` sinusoidal-spiral half-leaves. -/
theorem keplerSpiralCyclePeriod_is_order {n : ℕ} (hn : 0 < n) :
    0 < keplerSpiralCyclePeriod n ∧
      ∀ k : ℕ, (8 ∣ k ∧ 2 * n ∣ k) ↔ keplerSpiralCyclePeriod n ∣ k := by
  rw [keplerSpiralCyclePeriod_def]
  exact ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by decide) (by omega)), fun k ↦ lcm_dvd_iff.symm⟩

private lemma siegel_ratio_nonneg {n T : ℝ} (hT0 : 0 ≤ T) :
    0 ≤ 2 * T ^ n / (1 + T ^ (2 * n)) := by
  have h1 : 0 ≤ T ^ n := Real.rpow_nonneg hT0 n
  have h2 : 0 < 1 + T ^ (2 * n) := by linarith [Real.rpow_nonneg hT0 (2 * n)]
  exact div_nonneg (by positivity) h2.le

private lemma siegel_ratio_le_one {n T : ℝ} (hT0 : 0 ≤ T) :
    2 * T ^ n / (1 + T ^ (2 * n)) ≤ 1 := by
  have h2 : 0 < 1 + T ^ (2 * n) := by linarith [Real.rpow_nonneg hT0 (2 * n)]
  rw [div_le_one h2]
  have hsq : (T ^ n) ^ 2 = T ^ (2 * n) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hT0]
    ring_nf
  have hnonneg : 0 ≤ (1 - T ^ n) ^ 2 := sq_nonneg _
  nlinarith

theorem siegelRadius_nonneg {n T : ℝ} (hT0 : 0 ≤ T) : 0 ≤ siegelRadius n T :=
  Real.rpow_nonneg (siegel_ratio_nonneg hT0) _

theorem siegelRadius_le_one {n T : ℝ} (hn : 0 ≤ n) (hT0 : 0 ≤ T) : siegelRadius n T ≤ 1 :=
  Real.rpow_le_one (siegel_ratio_nonneg hT0) (siegel_ratio_le_one hT0) (by positivity)

theorem siegelRadius_zero {n : ℝ} (hn : 0 < n) : siegelRadius n 0 = 0 := by
  rw [siegelRadius_def, Real.zero_rpow hn.ne', mul_zero, zero_div,
    Real.zero_rpow (one_div_pos.mpr hn).ne']

theorem siegelRadius_one (n : ℝ) : siegelRadius n 1 = 1 := by
  rw [siegelRadius_def, Real.one_rpow, Real.one_rpow]
  norm_num

theorem siegelRadius_rpow {n T : ℝ} (hn : 0 < n) (hT0 : 0 ≤ T) :
    siegelRadius n T ^ n = 2 * T ^ n / (1 + T ^ (2 * n)) := by
  rw [siegelRadius_def, ← Real.rpow_mul (siegel_ratio_nonneg hT0), one_div_mul_cancel hn.ne',
    Real.rpow_one]

theorem siegelRadius_eq_of_rpow {n T R : ℝ} (hn : 0 < n) (hR0 : 0 ≤ R)
    (hRn : R ^ n = 2 * T ^ n / (1 + T ^ (2 * n))) :
    R = siegelRadius n T := by
  rw [siegelRadius_def, ← hRn, ← Real.rpow_mul hR0, mul_one_div_cancel hn.ne', Real.rpow_one]

private lemma one_sub_siegelRadius_rpow {n v : ℝ} (hn : 0 < n) (hv0 : 0 ≤ v) :
    1 - siegelRadius n v ^ (2 * n) = ((1 - v ^ (2 * n)) / (1 + v ^ (2 * n))) ^ 2 := by
  have hr2n : siegelRadius n v ^ (2 * n) = (2 * v ^ n / (1 + v ^ (2 * n))) ^ 2 := by
    conv_lhs => rw [show 2 * n = n * 2 by ring]
    rw [Real.rpow_mul (siegelRadius_nonneg hv0), siegelRadius_rpow hn hv0, Real.rpow_two]
  have hsq : (v ^ n) ^ 2 = v ^ (2 * n) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hv0, mul_comm]
  have hden : 1 + v ^ (2 * n) ≠ 0 := by linarith [Real.rpow_nonneg hv0 (2 * n)]
  rw [hr2n]
  field_simp [hden]
  nlinarith

private lemma hasDerivAt_siegelRadius {n v : ℝ} (hn : 0 < n) (hv0 : 0 < v) :
    HasDerivAt (siegelRadius n)
      ((2 : ℝ) ^ (1 / n) * ((1 - v ^ (2 * n)) / (1 + v ^ (2 * n)) ^ (1 + 1 / n))) v := by
  have hden_pos : 0 < 1 + v ^ (2 * n) := by linarith [Real.rpow_pos_of_pos hv0 (2 * n)]
  have hnum_pos : 0 < 2 * v ^ n := by positivity
  have hrat_pos : 0 < 2 * v ^ n / (1 + v ^ (2 * n)) := div_pos hnum_pos hden_pos
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ n) (2 * (n * v ^ (n - 1))) v :=
    (Real.hasDerivAt_rpow_const (Or.inl hv0.ne')).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (2 * n)) ((2 * n) * v ^ (2 * n - 1)) v :=
    (Real.hasDerivAt_rpow_const (Or.inl hv0.ne')).const_add 1
  have hquot : HasDerivAt (fun t : ℝ ↦ 2 * t ^ n / (1 + t ^ (2 * n)))
      ((2 * (n * v ^ (n - 1)) * (1 + v ^ (2 * n)) -
        2 * v ^ n * ((2 * n) * v ^ (2 * n - 1))) / (1 + v ^ (2 * n)) ^ 2) v :=
    hd1.div hd2 hden_pos.ne'
  have hpow := HasDerivAt.rpow_const (p := 1 / n) hquot (Or.inl hrat_pos.ne')
  have hfun : siegelRadius n = fun t : ℝ ↦ (2 * t ^ n / (1 + t ^ (2 * n))) ^ (1 / n) := rfl
  rw [hfun]
  convert hpow using 1
  have hv_alg1 : v ^ (n - 1) * v ^ (2 * n) = v ^ n * v ^ (2 * n - 1) := by
    rw [← Real.rpow_add hv0, ← Real.rpow_add hv0]
    congr 1
    ring
  have hq_num :
      2 * (n * v ^ (n - 1)) * (1 + v ^ (2 * n)) - 2 * v ^ n * ((2 * n) * v ^ (2 * n - 1)) =
      2 * n * v ^ (n - 1) * (1 - v ^ (2 * n)) := by
    calc 2 * (n * v ^ (n - 1)) * (1 + v ^ (2 * n)) - 2 * v ^ n * ((2 * n) * v ^ (2 * n - 1))
        = 2 * n * v ^ (n - 1) + 2 * n * (v ^ (n - 1) * v ^ (2 * n)) -
            4 * n * (v ^ n * v ^ (2 * n - 1)) := by ring
      _ = 2 * n * v ^ (n - 1) + 2 * n * (v ^ (n - 1) * v ^ (2 * n)) -
            4 * n * (v ^ (n - 1) * v ^ (2 * n)) := by rw [hv_alg1]
      _ = 2 * n * v ^ (n - 1) * (1 - v ^ (2 * n)) := by ring
  have hbase_split : (2 * v ^ n / (1 + v ^ (2 * n))) ^ (1 / n - 1) =
      (2 : ℝ) ^ (1 / n - 1) * v ^ (1 - n) / (1 + v ^ (2 * n)) ^ (1 / n - 1) := by
    rw [Real.div_rpow hnum_pos.le hden_pos.le,
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hv0.le n), ← Real.rpow_mul hv0.le]
    have hexp : n * (1 / n - 1) = 1 - n := by field_simp [hn.ne']
    rw [hexp]
  have hv_cancel : v ^ (n - 1) * v ^ (1 - n) = 1 := by
    rw [← Real.rpow_add hv0, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  have h2_cancel : 2 * (2 : ℝ) ^ (1 / n - 1) = (2 : ℝ) ^ (1 / n) := by
    calc 2 * (2 : ℝ) ^ (1 / n - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / n - 1) := by
          rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 / n) := by rw [← Real.rpow_add zero_lt_two]; norm_num
  have hden_comb : (1 + v ^ (2 * n)) ^ 2 * (1 + v ^ (2 * n)) ^ (1 / n - 1) =
      (1 + v ^ (2 * n)) ^ (1 + 1 / n) := by
    rw [← Real.rpow_natCast (1 + v ^ (2 * n)) 2, ← Real.rpow_add hden_pos]
    congr 1
    push_cast
    ring
  rw [hq_num, hbase_split]
  calc (2 : ℝ) ^ (1 / n) * ((1 - v ^ (2 * n)) / (1 + v ^ (2 * n)) ^ (1 + 1 / n))
      = ((2 : ℝ) ^ (1 / n) * (1 - v ^ (2 * n))) /
          ((1 + v ^ (2 * n)) ^ 2 * (1 + v ^ (2 * n)) ^ (1 / n - 1)) := by
          rw [hden_comb, mul_div_assoc]
    _ = ((2 * (2 : ℝ) ^ (1 / n - 1)) * (n * (1 / n)) * (v ^ (n - 1) * v ^ (1 - n)) *
          (1 - v ^ (2 * n))) /
          ((1 + v ^ (2 * n)) ^ 2 * (1 + v ^ (2 * n)) ^ (1 / n - 1)) := by
          rw [h2_cancel, mul_one_div_cancel hn.ne', hv_cancel]
          ring
    _ = (2 * n * v ^ (n - 1) * (1 - v ^ (2 * n)) * (1 / n) *
          ((2 : ℝ) ^ (1 / n - 1) * v ^ (1 - n))) /
          ((1 + v ^ (2 * n)) ^ 2 * (1 + v ^ (2 * n)) ^ (1 / n - 1)) := by
          congr 1
          ring
    _ = ((2 * n * v ^ (n - 1) * (1 - v ^ (2 * n)) * (1 / n)) / (1 + v ^ (2 * n)) ^ 2) *
          ((2 : ℝ) ^ (1 / n - 1) * v ^ (1 - n) / (1 + v ^ (2 * n)) ^ (1 / n - 1)) :=
          (div_mul_div_comm _ _ _ _).symm
    _ = 2 * n * v ^ (n - 1) * (1 - v ^ (2 * n)) / (1 + v ^ (2 * n)) ^ 2 * (1 / n) *
          ((2 : ℝ) ^ (1 / n - 1) * v ^ (1 - n) / (1 + v ^ (2 * n)) ^ (1 / n - 1)) := by
          ring

private lemma siegel_relation_of_lt_one {n T : ℝ} (hn : 0 < n) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    (∫ r in (0 : ℝ)..(siegelRadius n T), (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      (2 : ℝ) ^ (1 / n) * ∫ v in (0 : ℝ)..T, ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹ := by
  let f : ℝ → ℝ := siegelRadius n
  let f' : ℝ → ℝ := fun v ↦
    (2 : ℝ) ^ (1 / n) * ((1 - v ^ (2 * n)) / (1 + v ^ (2 * n)) ^ (1 + 1 / n))
  have hcont : ContinuousOn f (uIcc 0 T) := by
    rw [uIcc_of_le hT0]
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by positivity))
    refine ContinuousOn.div ?_ ?_ (fun v hv ↦ ?_)
    · exact continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hn.le))
    · exact continuousOn_const.add (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by positivity)))
    · linarith [Real.rpow_nonneg hv.1 (2 * n)]
  have hderiv : ∀ v ∈ Ioo (min 0 T) (max 0 T), HasDerivAt f (f' v) v := by
    intro v hv
    rw [min_eq_left hT0, max_eq_right hT0] at hv
    exact hasDerivAt_siegelRadius hn hv.1
  have hnonneg : ∀ v ∈ Ioo (min 0 T) (max 0 T), 0 ≤ f' v := by
    intro v hv
    rw [min_eq_left hT0, max_eq_right hT0] at hv
    have hv2n_lt : v ^ (2 * n) < 1 := Real.rpow_lt_one hv.1.le (hv.2.trans hT1) (by positivity)
    have hden_pos : 0 < 1 + v ^ (2 * n) := by linarith [Real.rpow_pos_of_pos hv.1 (2 * n)]
    dsimp [f']
    exact mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (div_nonneg (sub_nonneg.mpr hv2n_lt.le) (Real.rpow_nonneg hden_pos.le _))
  have hf0 : f 0 = 0 := siegelRadius_zero hn
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun r ↦ (Real.sqrt (1 - r ^ (2 * n)))⁻¹) hcont hderiv hnonneg
  rw [hf0] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [eventually_ne_pair 0 T] with v ⟨hv0, hvT⟩ hvmem
  rw [uIoc_of_le hT0] at hvmem
  have hv0' : 0 < v := hvmem.1
  have hv1' : v < 1 := (lt_of_le_of_ne hvmem.2 hvT).trans hT1
  have hv2n_lt : v ^ (2 * n) < 1 := Real.rpow_lt_one hv0'.le hv1' (by positivity)
  have hsub_pos : 0 < 1 - v ^ (2 * n) := sub_pos.mpr hv2n_lt
  have hden_pos : 0 < 1 + v ^ (2 * n) := by linarith [Real.rpow_pos_of_pos hv0' (2 * n)]
  have hsqrt : Real.sqrt (1 - f v ^ (2 * n)) = (1 - v ^ (2 * n)) / (1 + v ^ (2 * n)) := by
    dsimp [f]
    rw [one_sub_siegelRadius_rpow hn hv0'.le, Real.sqrt_sq (div_nonneg hsub_pos.le hden_pos.le)]
  have hden_split : (1 + v ^ (2 * n)) ^ (1 + 1 / n) =
      (1 + v ^ (2 * n)) * (1 + v ^ (2 * n)) ^ (1 / n) := by
    rw [Real.rpow_add hden_pos, Real.rpow_one]
  simp only [Function.comp_apply, hsqrt, f']
  rw [hden_split]
  have hpow_ne : (1 + v ^ (2 * n)) ^ (1 / n) ≠ 0 := (Real.rpow_pos_of_pos hden_pos _).ne'
  field_simp [hsub_pos.ne', hden_pos.ne', hpow_ne]

private lemma intervalIntegrable_inv_sqrt_one_sub_rpow {n : ℝ} (hn : 0 < n) :
    IntervalIntegrable (fun r : ℝ ↦ (Real.sqrt (1 - r ^ (2 * n)))⁻¹) volume 0 1 := by
  have h2n : 0 < 2 * n := by positivity
  have hgt : -(1 / 2 : ℝ) > -1 := by norm_num
  have hdom : IntervalIntegrable
      (fun r : ℝ ↦ (min 1 (2 * n)) ^ (-(1 / 2 : ℝ)) * (1 - r) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hgt
    have hcomp := h1.comp_sub_left 1
    rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm.const_mul _
  have hmin_pos : 0 < min 1 (2 * n) := lt_min zero_lt_one h2n
  refine hdom.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [eventually_ne_pair 0 1] with r ⟨hr0, hr1⟩ hrmem
  rw [uIoc_of_le zero_le_one] at hrmem
  have hr0' : 0 < r := hrmem.1
  have hr1' : r < 1 := lt_of_le_of_ne hrmem.2 hr1
  have hr2n_lt : r ^ (2 * n) < 1 := Real.rpow_lt_one hr0'.le hr1' h2n
  have hsub_pos : 0 < 1 - r ^ (2 * n) := sub_pos.mpr hr2n_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1'
  have hmean : min 1 (2 * n) * (1 - r) ≤ 1 - r ^ (2 * n) := by
    rcases le_total 1 (2 * n) with h2n1 | h2n1
    · rw [min_eq_left h2n1, one_mul]
      have hpow_le : r ^ (2 * n) ≤ r := by
        calc r ^ (2 * n) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0' hr1'.le h2n1
          _ = r := Real.rpow_one r
      linarith
    · rw [min_eq_right h2n1]
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 * n) (w₂ := 1 - 2 * n)
        (p₁ := r) (p₂ := 1) h2n.le (by linarith) hr0'.le zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at hgm
      linarith
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
    ← Real.rpow_neg hsub_pos.le, ← Real.mul_rpow hmin_pos.le h1r_pos.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hmin_pos h1r_pos) hmean (by norm_num)

private lemma tendsto_intervalIntegral_right_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 1) volume) {a : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k < 1)
    (hat : Filter.Tendsto a Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ x in (0 : ℝ)..(a k), f x) Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  have heq : (fun k : ℕ ↦ ∫ x in (0 : ℝ)..(a k), f x) =
      fun k : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1, (Ioc (0 : ℝ) (a k)).indicator f x := by
    ext k
    have hinter : Ioc (0 : ℝ) 1 ∩ Ioc (0 : ℝ) (a k) = Ioc (0 : ℝ) (a k) :=
      inter_eq_right.mpr (Ioc_subset_Ioc_right (ha1 k).le)
    rw [intervalIntegral.integral_of_le (ha0 k),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter]
  rw [heq, intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ ‖f x‖) ?_ ?_ hf.norm ?_
  · exact Filter.Eventually.of_forall fun k ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_
    exact norm_indicator_le_norm_self f x
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 hx
    have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hev : ∀ᶠ k : ℕ in Filter.atTop, x ≤ a k :=
      hat.eventually (Ici_mem_nhds hx_lt)
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with k hxk
    have hmem : x ∈ Ioc (0 : ℝ) (a k) := ⟨hx.1, hxk⟩
    rw [Set.indicator_of_mem hmem]

/-- Theorem 2 (`\label{siegel_relation}`, `\eqref{siegel_eqn}`): for `n > 0`, `0 ≤ T ≤ 1`, and
`R ≥ 0` with `R^n = 2 T^n / (1 + T^(2n))`,
`∫ r in 0..R, (√(1 - r^(2n)))⁻¹ = 2^(1/n) * ∫ v in 0..T, ((1 + v^(2n))^(1/n))⁻¹`. -/
theorem siegel_relation {n T R : ℝ} (hn : 0 < n) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hR0 : 0 ≤ R) (hRn : R ^ n = 2 * T ^ n / (1 + T ^ (2 * n))) :
    (∫ r in (0 : ℝ)..R, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      (2 : ℝ) ^ (1 / n) * ∫ v in (0 : ℝ)..T, ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹ := by
  have hR_eq : R = siegelRadius n T := siegelRadius_eq_of_rpow hn hR0 hRn
  rw [hR_eq]
  rcases lt_or_eq_of_le hT1 with hlt | rfl
  · exact siegel_relation_of_lt_one hn hT0 hlt
  · rw [siegelRadius_one]
    let seq : ℕ → ℝ := fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)
    have hseq_nonneg : ∀ k : ℕ, 0 ≤ seq k := fun k ↦ by
      dsimp [seq]
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk (by linarith)
      linarith
    have hseq_lt_one : ∀ k : ℕ, seq k < 1 := fun k ↦ by
      dsimp [seq]
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using tendsto_const_nhds.sub h0
    have hRseq_lt : ∀ k : ℕ, siegelRadius n (seq k) < 1 := fun k ↦ by
      unfold siegelRadius
      refine Real.rpow_lt_one (siegel_ratio_nonneg (hseq_nonneg k)) ?_ (by positivity)
      have h2 : 0 < 1 + seq k ^ (2 * n) := by linarith [Real.rpow_nonneg (hseq_nonneg k) (2 * n)]
      rw [div_lt_one h2]
      have hsq : (seq k ^ n) ^ 2 = seq k ^ (2 * n) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (hseq_nonneg k), mul_comm]
      have hpos : 0 < (1 - seq k ^ n) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (hseq_nonneg k) (hseq_lt_one k) hn))
      nlinarith
    have hRseq_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ siegelRadius n (seq k)) Filter.atTop (nhds 1) := by
      have hcont_R : ContinuousAt (siegelRadius n) 1 := by
        unfold siegelRadius
        refine ContinuousAt.rpow_const ?_ (Or.inl (by norm_num))
        refine ContinuousAt.div ?_ ?_ (by norm_num)
        · exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero))
        · exact continuousAt_const.add (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero))
      have h1 : siegelRadius n 1 = 1 := siegelRadius_one n
      rw [← h1]
      exact hcont_R.tendsto.comp hseq_tendsto
    have h_int_lhs := intervalIntegrable_inv_sqrt_one_sub_rpow hn
    have h_int_rhs :
        IntervalIntegrable (fun v : ℝ ↦ ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.inv₀ ?_ (fun v hv ↦ ?_)
      · refine ContinuousOn.rpow_const ?_ (fun v hv ↦ Or.inl ?_)
        · exact continuousOn_const.add
            (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr (by positivity)))
        · linarith [Real.rpow_nonneg hv.1 (2 * n)]
      · have hden : 0 < 1 + v ^ (2 * n) := by linarith [Real.rpow_nonneg hv.1 (2 * n)]
        exact (Real.rpow_pos_of_pos hden _).ne'
    have ht_lhs := tendsto_intervalIntegral_right_of_integrableOn h_int_lhs.1
      (fun k ↦ siegelRadius_nonneg (hseq_nonneg k)) hRseq_lt hRseq_tendsto
    have ht_rhs := (tendsto_intervalIntegral_right_of_integrableOn h_int_rhs.1
      hseq_nonneg hseq_lt_one hseq_tendsto).const_mul ((2 : ℝ) ^ (1 / n))
    have heq_seq : (fun k : ℕ ↦ ∫ r in (0 : ℝ)..(siegelRadius n (seq k)),
          (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
        fun k : ℕ ↦ (2 : ℝ) ^ (1 / n) *
          ∫ v in (0 : ℝ)..(seq k), ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹ := by
      ext k
      exact siegel_relation_of_lt_one hn (hseq_nonneg k) (hseq_lt_one k)
    rw [heq_seq] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_rhs

private lemma tan_le_tan_of_mem_Icc {α₁ α₂ : ℝ} (h1 : -(Real.pi / 2) < α₁)
    (h2 : α₂ < Real.pi / 2) (h12 : α₁ ≤ α₂) : Real.tan α₁ ≤ Real.tan α₂ :=
  Real.strictMonoOn_tan.monotoneOn ⟨h1, h12.trans_lt h2⟩ ⟨h1.trans_le h12, h2⟩ h12

/-- Corollary 2: for `n > 0` and `0 ≤ α ≤ π / 4`, with
`β = siegelAngle n α`, the arc length `l` of the sinusoidal spiral `r^n = cos(n θ)` on
`β ≤ θ ≤ π / (2 n)` and the radial sector area `a` of the Lamé curve `|x|^(2n) + |y|^(2n) = 1`
on `0 ≤ θ ≤ α` satisfy `l = 2^(1 + 1 / n) * a`. -/
theorem siegel_corollary {n α : ℝ} (hn : 0 < n) (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 4) :
    (∫ θ in (siegelAngle n α)..(Real.pi / (2 * n)),
      (Real.cos (n * θ)) ^ (1 / n - 1)) =
    (2 : ℝ) ^ (1 + 1 / n) * polarSectorArea (lamePolarRadius n) 0 α := by
  have hα_lt : α < Real.pi / 2 := lt_of_le_of_lt hα1 (by linarith [Real.pi_pos])
  set T := Real.tan α
  have hT0 : 0 ≤ T := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα0 hα_lt.le
  have hT1 : T ≤ 1 := by
    calc Real.tan α ≤ Real.tan (Real.pi / 4) :=
          tan_le_tan_of_mem_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hα1
      _ = 1 := Real.tan_pi_div_four
  set R := siegelRadius n T
  have hR0 : 0 ≤ R := siegelRadius_nonneg hT0
  have hR1 : R ≤ 1 := siegelRadius_le_one hn.le hT0
  have hRn : R ^ n = 2 * T ^ n / (1 + T ^ (2 * n)) := siegelRadius_rpow hn hT0
  have harc := sinusoidalSpiral_arcLength_eq hn le_rfl hR0 hR1
  have h0_eq : Real.arccos ((0 : ℝ) ^ n) / n = Real.pi / (2 * n) := by
    rw [Real.zero_rpow hn.ne', Real.arccos_zero]
    ring
  have hR_eq : Real.arccos (R ^ n) / n = siegelAngle n α := by
    rw [hRn, siegelAngle_def]
  rw [h0_eq, hR_eq, sinusoidalArcLength_def] at harc
  have harea := lame_polarSectorArea_eq (α := α) hn hα0 hα_lt
  have hsiegel := siegel_relation hn hT0 hT1 hR0 hRn
  have h2_rel : (2 : ℝ) ^ (1 + 1 / n) = (2 : ℝ) ^ (1 / n) * 2 := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
  rw [harc, hsiegel, harea, h2_rel]
  ring

/-- Geometric `deriv` and 2D-Lebesgue-measure version of Corollary 2:
for `n > 0` and `0 ≤ α ≤ π / 4`, the sinusoidal spiral arc length on `[siegelAngle n α, π/(2n)]`
equals `2^(1 + 1/n)` times the 2D Lebesgue area of the Lamé radial sector
`polarSectorSet (lamePolarRadius n) 0 α`. -/
theorem siegel_corollary_volume_deriv_eq {n α : ℝ} (hn : 0 < n) (hα0 : 0 ≤ α)
    (hα1 : α ≤ Real.pi / 4) :
    (∫ θ in (siegelAngle n α)..(Real.pi / (2 * n)),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    (2 : ℝ) ^ (1 + 1 / n) * (volume (polarSectorSet (lamePolarRadius n) 0 α)).toReal := by
  have hα_lt : α < Real.pi / 2 := lt_of_le_of_lt hα1 (by linarith [Real.pi_pos])
  set T := Real.tan α
  have hT0 : 0 ≤ T := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα0 hα_lt.le
  set R := siegelRadius n T
  have hR0 : 0 ≤ R := siegelRadius_nonneg hT0
  have hR1 : R ≤ 1 := siegelRadius_le_one hn.le hT0
  have hRn : R ^ n = 2 * T ^ n / (1 + T ^ (2 * n)) := siegelRadius_rpow hn hT0
  have h0_eq : Real.arccos ((0 : ℝ) ^ n) / n = Real.pi / (2 * n) := by
    rw [Real.zero_rpow hn.ne', Real.arccos_zero]
    ring
  have hR_eq : Real.arccos (R ^ n) / n = siegelAngle n α := by rw [hRn, siegelAngle_def]
  have hd := sinusoidalSpiral_angular_arcLength_deriv_eq hn le_rfl hR0 hR1
  have ha := sinusoidalSpiral_arcLength_eq hn le_rfl hR0 hR1
  rw [h0_eq, hR_eq] at hd ha
  have hvol := lame_polarSectorSet_volume_eq hn (by linarith [Real.pi_pos]) hα0
    (hα1.trans_lt (by linarith [Real.pi_pos]))
  have harea_nonneg : 0 ≤ polarSectorArea (lamePolarRadius n) 0 α := by
    rw [polarSectorArea_def]
    exact intervalIntegral.integral_nonneg hα0 fun _ _ ↦ by positivity
  rw [hd, ← ha, siegel_corollary hn hα0 hα1, hvol, ENNReal.toReal_ofReal harea_nonneg]

/-- For `n = 2` and `0 ≤ α ≤ π / 4`, the radial distances `R` on the lemniscate
`r^2 = cos(2 θ)` at angle `β = siegelAngle 2 α` and `S` on the squircle `x^4 + y^4 = 1` at
angle `α` satisfy `R^2 = cos(2 β) = 2 T^2 / (1 + T^4)`,
`S^2 = (cos α)⁻¹^2 / √(1 + tan^4 α) = (1 + T^2) / √(1 + T^4)`, and `S^4 = 1 + R^2`, where
`T = tan α`. -/
theorem siegel_n2_radial_relation {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 4) :
    let T : ℝ := Real.tan α
    let β : ℝ := siegelAngle 2 α
    let R : ℝ := ‖sinusoidalSpiralPoint 2 β‖
    let S : ℝ := ‖lamePoint 2 α‖
    R ^ 2 = Real.cos (2 * β) ∧
    R ^ 2 = 2 * T ^ 2 / (1 + T ^ 4) ∧
    S ^ 2 = (Real.cos α)⁻¹ ^ 2 / Real.sqrt (1 + Real.tan α ^ 4) ∧
    S ^ 2 = (1 + T ^ 2) / Real.sqrt (1 + T ^ 4) ∧
    S ^ 4 = 1 + R ^ 2 := by
  intro T β R S
  have hα_lt : α < Real.pi / 2 := lt_of_le_of_lt hα1 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hsin_nonneg : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])
  have hden4 : 0 < 1 + T ^ 4 := by positivity
  have hq0 : 0 ≤ 2 * T ^ 2 / (1 + T ^ 4) := by positivity
  have hq1 : 2 * T ^ 2 / (1 + T ^ 4) ≤ 1 := by
    rw [div_le_one hden4]
    have hsq : 0 ≤ (1 - T ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  have h2β : 2 * β = Real.arccos (2 * T ^ 2 / (1 + T ^ 4)) := by
    dsimp [β, T]
    rw [siegelAngle_def, mul_div_cancel₀ _ two_ne_zero, Real.rpow_two,
      show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have hcos2β : Real.cos (2 * β) = 2 * T ^ 2 / (1 + T ^ 4) := by
    rw [h2β, Real.cos_arccos (by linarith) hq1]
  have hcos2β_nonneg : 0 ≤ Real.cos (2 * β) := hcos2β ▸ hq0
  have hR_eq : R = sinusoidalSpiralRadius 2 β := by
    dsimp [R]
    rw [sinusoidalSpiralPoint_def,
      norm_polarPoint_of_nonneg (sinusoidalSpiralRadius_nonneg hcos2β_nonneg)]
  have hR2_cos : R ^ 2 = Real.cos (2 * β) := by
    rw [hR_eq]
    have h := sinusoidalSpiralRadius_rpow (n := 2) (θ := β) two_ne_zero hcos2β_nonneg
    simpa [Real.rpow_two] using h
  have hR2_T : R ^ 2 = 2 * T ^ 2 / (1 + T ^ 4) := hR2_cos.trans hcos2β
  have hS_eq : S = lamePolarRadius 2 α := by
    dsimp [S]
    rw [lamePoint_def, norm_polarPoint_of_nonneg (lamePolarRadius_pos zero_lt_two α).le]
  have hpow4 : |Real.cos α| ^ (2 * (2 : ℝ)) + |Real.sin α| ^ (2 * (2 : ℝ)) =
      Real.cos α ^ 4 * (1 + T ^ 4) := by
    rw [abs_of_pos hcos_pos, abs_of_nonneg hsin_nonneg, show (2 : ℝ) * 2 = (4 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    dsimp [T]
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos_pos.ne']
  have hS2_sec : S ^ 2 = (Real.cos α)⁻¹ ^ 2 / Real.sqrt (1 + Real.tan α ^ 4) := by
    rw [hS_eq, lamePolarRadius_def, hpow4,
      Real.mul_rpow (by positivity) hden4.le, mul_pow,
      ← Real.rpow_natCast ((Real.cos α ^ 4) ^ (-(1 / (2 * (2 : ℝ))))),
      ← Real.rpow_natCast ((1 + T ^ 4) ^ (-(1 / (2 * (2 : ℝ))))),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hden4.le]
    have hcos_part : (Real.cos α ^ 4) ^ (-(1 / (2 * (2 : ℝ))) * (2 : ℕ)) =
        (Real.cos α)⁻¹ ^ 2 := by
      rw [← Real.rpow_natCast (Real.cos α) 4, ← Real.rpow_mul hcos_pos.le]
      have hexp : (4 : ℕ) * (-(1 / (2 * (2 : ℝ))) * (2 : ℕ)) = -(2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hcos_pos.le, Real.rpow_two, inv_pow]
    have hden_part : (1 + T ^ 4) ^ (-(1 / (2 * (2 : ℝ))) * (2 : ℕ)) =
        (Real.sqrt (1 + T ^ 4))⁻¹ := by
      have hexp : -(1 / (2 * (2 : ℝ))) * (2 : ℕ) = -((1 : ℝ) / 2) := by norm_num
      rw [hexp, Real.rpow_neg hden4.le, ← Real.sqrt_eq_rpow]
    rw [hcos_part, hden_part, div_eq_mul_inv]
  have hsec_eq : (Real.cos α)⁻¹ ^ 2 = 1 + T ^ 2 := by
    dsimp [T]
    rw [Real.tan_eq_sin_div_cos, div_pow, inv_pow]
    have htrig := Real.cos_sq_add_sin_sq α
    field_simp [hcos_pos.ne']
    linarith
  have hS2_T : S ^ 2 = (1 + T ^ 2) / Real.sqrt (1 + T ^ 4) := by
    simpa [T, hsec_eq] using hS2_sec
  have hS4 : S ^ 4 = 1 + R ^ 2 := by
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ = ((1 + T ^ 2) / Real.sqrt (1 + T ^ 4)) ^ 2 := by rw [hS2_T]
      _ = (1 + T ^ 2) ^ 2 / (Real.sqrt (1 + T ^ 4)) ^ 2 := by rw [div_pow]
      _ = (1 + T ^ 2) ^ 2 / (1 + T ^ 4) := by rw [Real.sq_sqrt hden4.le]
      _ = 1 + 2 * T ^ 2 / (1 + T ^ 4) := by field_simp [hden4.ne']; ring
      _ = 1 + R ^ 2 := by rw [hR2_T]
  exact ⟨hR2_cos, hR2_T, hS2_sec, hS2_T, hS4⟩

/-- Remark (Section 4 of `arXiv:2601.17358v5`): evaluating Corollary 2 at `α = π / 4`
(`T = 1`, `R = 1`, `β = 0`) recovers
`∫ r in 0..1, (√(1 - r^(2n)))⁻¹ = 2^(1/n) * ∫ v in 0..1, ((1 + v^(2n))^(1/n))⁻¹`. -/
theorem siegel_corollary_pi_div_four {n : ℝ} (hn : 0 < n) :
    (∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹) =
      (2 : ℝ) ^ (1 / n) * ∫ v in (0 : ℝ)..1, ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹ := by
  have hcor := siegel_corollary hn (by positivity) le_rfl
  have hangle : siegelAngle n (Real.pi / 4) = 0 := by
    rw [siegelAngle_def, Real.tan_pi_div_four, Real.one_rpow, Real.one_rpow]
    norm_num [Real.arccos_one]
  have harea := lame_polarSectorArea_eq (α := Real.pi / 4) hn (by positivity)
    (by linarith [Real.pi_pos])
  rw [Real.tan_pi_div_four] at harea
  have h0_eq : Real.arccos ((0 : ℝ) ^ n) / n = Real.pi / (2 * n) := by
    rw [Real.zero_rpow hn.ne', Real.arccos_zero]
    ring
  have h1_eq : Real.arccos ((1 : ℝ) ^ n) / n = 0 := by
    rw [Real.one_rpow, Real.arccos_one, zero_div]
  have harc := sinusoidalSpiral_arcLength_eq hn le_rfl zero_le_one le_rfl
  rw [h0_eq, h1_eq, sinusoidalArcLength_def] at harc
  rw [hangle, harc, harea] at hcor
  have h2_rel : (2 : ℝ) ^ (1 + 1 / n) = (2 : ℝ) ^ (1 / n) * 2 := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
  rw [hcor, h2_rel]
  ring

/-- Deduction of Theorem 1 from Corollary 2 at `α = π / 4` (Section 4 Remark of
`arXiv:2601.17358v5`): `a = (1/2) ∫ v in 0..1, ((1 + v^(2n))^(1/n))⁻¹` equals `1/8` of the
Lamé area, `2 a = ∫ x in 0..1, (1 - x^(2n))^(1/(2n))`, and hence
`∫ r in 0..1, (√(1 - r^(2n)))⁻¹ = 2^(1/n) * ∫ x in 0..1, (1 - x^(2n))^(1/(2n))`. -/
theorem siegel_deduces_fundamental_integral_theorem {n : ℝ} (hn : 0 < n) :
    let l := ∫ r in (0 : ℝ)..1, (Real.sqrt (1 - r ^ (2 * n)))⁻¹
    let a := polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4)
    a = (1 / 2) * ∫ v in (0 : ℝ)..1, ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹ ∧
    a = (1 / 8) * (volume (lameRegionSet n)).toReal ∧
    2 * a = ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) ∧
    l = (2 : ℝ) ^ (1 / n) * ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) := by
  have ha_tan := lame_polarSectorArea_eq (α := Real.pi / 4) hn (by positivity)
    (by linarith [Real.pi_pos])
  rw [Real.tan_pi_div_four] at ha_tan
  have hoct := lame_octant_area_eq_one_eighth hn
  have hsiegel := siegel_corollary_pi_div_four hn
  refine ⟨ha_tan, hoct.1, ?_, ?_⟩
  · linarith
  · rw [hsiegel]
    have hv : (∫ v in (0 : ℝ)..1, ((1 + v ^ (2 * n)) ^ (1 / n))⁻¹) =
        2 * polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) := by linarith
    rw [hv, show 2 * polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) =
      ∫ x in (0 : ℝ)..1, (1 - x ^ (2 * n)) ^ (1 / (2 * n)) by linarith]

private lemma siegel_ratio_tan_mono {n α₁ α₂ : ℝ} (hn : 0 < n)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ Real.pi / 4) :
    2 * Real.tan α₁ ^ n / (1 + Real.tan α₁ ^ (2 * n)) ≤
      2 * Real.tan α₂ ^ n / (1 + Real.tan α₂ ^ (2 * n)) := by
  have hα₁_lt : α₁ < Real.pi / 2 := (hα₁₂.trans hα₂).trans_lt (by linarith [Real.pi_pos])
  have hα₂_lt : α₂ < Real.pi / 2 := hα₂.trans_lt (by linarith [Real.pi_pos])
  have hT1_0 : 0 ≤ Real.tan α₁ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₁ hα₁_lt.le
  have hT2_1 : Real.tan α₂ ≤ 1 := by
    calc Real.tan α₂ ≤ Real.tan (Real.pi / 4) :=
          tan_le_tan_of_mem_Icc (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hα₂
      _ = 1 := Real.tan_pi_div_four
  have hT12 : Real.tan α₁ ≤ Real.tan α₂ :=
    tan_le_tan_of_mem_Icc (by linarith [Real.pi_pos]) hα₂_lt hα₁₂
  have hden1 : 0 < 1 + Real.tan α₁ ^ (2 * n) := by linarith [Real.rpow_nonneg hT1_0 (2 * n)]
  have hden2 : 0 < 1 + Real.tan α₂ ^ (2 * n) := by
    linarith [Real.rpow_nonneg (hT1_0.trans hT12) (2 * n)]
  rw [div_le_div_iff₀ hden1 hden2]
  have hTn_le : Real.tan α₁ ^ n ≤ Real.tan α₂ ^ n := Real.rpow_le_rpow hT1_0 hT12 hn.le
  have hprod_le : Real.tan α₁ ^ n * Real.tan α₂ ^ n ≤ 1 := by
    calc Real.tan α₁ ^ n * Real.tan α₂ ^ n ≤ 1 * 1 :=
          mul_le_mul (Real.rpow_le_one hT1_0 (hT12.trans hT2_1) hn.le)
            (Real.rpow_le_one (hT1_0.trans hT12) hT2_1 hn.le)
            (Real.rpow_nonneg (hT1_0.trans hT12) n) zero_le_one
      _ = 1 := mul_one 1
  have hsq1 : (Real.tan α₁ ^ n) ^ 2 = Real.tan α₁ ^ (2 * n) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hT1_0, mul_comm]
  have hsq2 : (Real.tan α₂ ^ n) ^ 2 = Real.tan α₂ ^ (2 * n) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (hT1_0.trans hT12), mul_comm]
  rw [← hsq1, ← hsq2]
  have hfac : 0 ≤ (Real.tan α₂ ^ n - Real.tan α₁ ^ n) *
      (1 - Real.tan α₁ ^ n * Real.tan α₂ ^ n) :=
    mul_nonneg (sub_nonneg.mpr hTn_le) (sub_nonneg.mpr hprod_le)
  nlinarith

private lemma continuous_lamePolarRadius {n : ℝ} (hn : 0 < n) :
    Continuous (lamePolarRadius n) := by
  have hfun : lamePolarRadius n =
      fun θ : ℝ ↦ (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (-(1 / (2 * n))) := by
    ext θ; rw [lamePolarRadius_def]
  rw [hfun]
  refine Continuous.rpow_const ?_ (fun θ ↦ Or.inl (cos_rpow_add_sin_rpow_pos hn θ).ne')
  exact (Real.continuous_cos.abs.rpow_const (fun _ ↦ Or.inr (by positivity))).add
    (Real.continuous_sin.abs.rpow_const (fun _ ↦ Or.inr (by positivity)))

/-- Section 5 Keplerian vs. uniform motion duality (sector–arc form): for `0 ≤ α₁ ≤ α₂ ≤ π / 4`,
the arc length of the sinusoidal spiral on `[siegelAngle n α₂, siegelAngle n α₁]` equals
`2^(1 + 1 / n)` times the radial sector area of the Lamé curve on `[α₁, α₂]`. -/
theorem kepler_uniform_sector_arc_duality {n α₁ α₂ : ℝ} (hn : 0 < n)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ Real.pi / 4) :
    (∫ θ in (siegelAngle n α₂)..(siegelAngle n α₁),
      (Real.cos (n * θ)) ^ (1 / n - 1)) =
    (2 : ℝ) ^ (1 + 1 / n) * polarSectorArea (lamePolarRadius n) α₁ α₂ := by
  have hcor1 := siegel_corollary hn hα₁ (hα₁₂.trans hα₂)
  have hcor2 := siegel_corollary hn (hα₁.trans hα₁₂) hα₂
  have harea_add : polarSectorArea (lamePolarRadius n) 0 α₁ +
      polarSectorArea (lamePolarRadius n) α₁ α₂ =
      polarSectorArea (lamePolarRadius n) 0 α₂ := by
    rw [polarSectorArea_def, polarSectorArea_def, polarSectorArea_def]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((continuous_const.mul ((continuous_lamePolarRadius hn).pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul ((continuous_lamePolarRadius hn).pow 2)).intervalIntegrable _ _)
  have hint_pos : ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / 4 →
      IntervalIntegrable (fun θ : ℝ ↦ (Real.cos (n * θ)) ^ (1 / n - 1)) volume
        (siegelAngle n α) (Real.pi / (2 * n)) := by
    intro α h0 h4
    set b := Real.pi / (2 * n)
    have hT0 : 0 ≤ Real.tan α :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (h4.trans_lt (by linarith [Real.pi_pos])).le
    have hβ0 : 0 ≤ siegelAngle n α := div_nonneg (Real.arccos_nonneg _) hn.le
    have hβb : siegelAngle n α ≤ b := by
      rw [siegelAngle_def]
      have harc : Real.arccos (2 * Real.tan α ^ n / (1 + Real.tan α ^ (2 * n))) ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.mpr (siegel_ratio_nonneg hT0)
      calc Real.arccos (2 * Real.tan α ^ n / (1 + Real.tan α ^ (2 * n))) / n
          ≤ (Real.pi / 2) / n := div_le_div_of_nonneg_right harc hn.le
        _ = b := by dsimp [b]; ring
    have hbase : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos (n * θ)) ^ (1 / n - 1)) volume 0 b := by
      have hsin_int : IntervalIntegrable
          (fun u : ℝ ↦ (Real.sin (n * u)) ^ (1 / n - 1)) volume 0 b := by
        by_cases hexp : 0 ≤ 1 / n - 1
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (by positivity)]
          refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr hexp)
          exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        · push Not at hexp
          have hgt : -1 < 1 / n - 1 := by linarith [show (0 : ℝ) < 1 / n by positivity]
          have hdom : IntervalIntegrable
              (fun u : ℝ ↦ (2 * n / Real.pi) ^ (1 / n - 1) * u ^ (1 / n - 1)) volume 0 b :=
            (intervalIntegral.intervalIntegrable_rpow' hgt).const_mul _
          refine hdom.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u _ humem
          rw [uIoc_of_le (by positivity)] at humem
          have hu0' : 0 < u := humem.1
          have hmul0 : 0 ≤ n * u := mul_nonneg hn.le hu0'.le
          have hmul1 : n * u ≤ Real.pi / 2 := by
            calc n * u ≤ n * b := mul_le_mul_of_nonneg_left humem.2 hn.le
              _ = Real.pi / 2 := by dsimp [b]; field_simp [hn.ne']
          have hsin_lb : (2 * n / Real.pi) * u ≤ Real.sin (n * u) := by
            calc (2 * n / Real.pi) * u = (2 / Real.pi) * (n * u) := by ring
              _ ≤ Real.sin (n * u) := Real.mul_le_sin hmul0 hmul1
          have hbase_pos : 0 < (2 * n / Real.pi) * u := by positivity
          have hsin_pos : 0 < Real.sin (n * u) := lt_of_lt_of_le hbase_pos hsin_lb
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le _),
            ← Real.mul_rpow (by positivity) hu0'.le]
          exact Real.rpow_le_rpow_of_nonpos hbase_pos hsin_lb hexp.le
      have hcomp := hsin_int.comp_sub_left b
      rw [sub_zero, sub_self] at hcomp
      refine hcomp.symm.congr fun θ _ ↦ ?_
      have harg : n * (b - θ) = Real.pi / 2 - n * θ := by dsimp [b]; field_simp [hn.ne']
      rw [harg, Real.sin_pi_div_two_sub]
    refine hbase.mono_set ?_
    rw [uIcc_of_le hβb, uIcc_of_le (by positivity)]
    exact Icc_subset_Icc hβ0 le_rfl
  have hle : siegelAngle n α₂ ≤ siegelAngle n α₁ := by
    rw [siegelAngle_def, siegelAngle_def]
    exact div_le_div_of_nonneg_right
      (Real.arccos_le_arccos (siegel_ratio_tan_mono hn hα₁ hα₁₂ hα₂)) hn.le
  have hβ1_le : siegelAngle n α₁ ≤ Real.pi / (2 * n) := by
    rw [siegelAngle_def]
    have harc : Real.arccos (2 * Real.tan α₁ ^ n / (1 + Real.tan α₁ ^ (2 * n))) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (siegel_ratio_nonneg
        (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₁
          ((hα₁₂.trans hα₂).trans_lt (by linarith [Real.pi_pos])).le))
    calc Real.arccos (2 * Real.tan α₁ ^ n / (1 + Real.tan α₁ ^ (2 * n))) / n
        ≤ (Real.pi / 2) / n := div_le_div_of_nonneg_right harc hn.le
      _ = Real.pi / (2 * n) := by ring
  have harc_add := intervalIntegral.integral_add_adjacent_intervals
    ((hint_pos α₂ (hα₁.trans hα₁₂) hα₂).mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le (hle.trans hβ1_le)]
      exact Icc_subset_Icc_right hβ1_le))
    (hint_pos α₁ hα₁ (hα₁₂.trans hα₂))
  rw [← harea_add, mul_add] at hcor2
  linarith

/-- Geometric `deriv` and 2D-Lebesgue-measure version of Section 5 Keplerian–uniform duality:
for `0 ≤ α₁ ≤ α₂ ≤ π / 4`, the sinusoidal spiral arc length on
`[siegelAngle n α₂, siegelAngle n α₁]` equals `2^(1 + 1/n)` times the 2D Lebesgue area of the
Lamé radial sector `polarSectorSet (lamePolarRadius n) α₁ α₂`. -/
theorem kepler_uniform_sector_volume_arc_duality {n α₁ α₂ : ℝ} (hn : 0 < n)
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ ≤ Real.pi / 4) :
    (∫ θ in (siegelAngle n α₂)..(siegelAngle n α₁),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
    (2 : ℝ) ^ (1 + 1 / n) * (volume (polarSectorSet (lamePolarRadius n) α₁ α₂)).toReal := by
  have hvol_12 := lame_polarSectorSet_volume_eq hn (by linarith [Real.pi_pos]) hα₁₂
    (hα₂.trans_lt (by linarith [Real.pi_pos]))
  have harea_nonneg : 0 ≤ polarSectorArea (lamePolarRadius n) α₁ α₂ := by
    rw [polarSectorArea_def]
    exact intervalIntegral.integral_nonneg hα₁₂ fun _ _ ↦ by positivity
  rw [hvol_12, ENNReal.toReal_ofReal harea_nonneg,
    ← kepler_uniform_sector_arc_duality hn hα₁ hα₁₂ hα₂]
  have hα₁_lt : α₁ < Real.pi / 2 := (hα₁₂.trans hα₂).trans_lt (by linarith [Real.pi_pos])
  have hα₂_lt : α₂ < Real.pi / 2 := hα₂.trans_lt (by linarith [Real.pi_pos])
  have hT1_0 : 0 ≤ Real.tan α₁ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₁ hα₁_lt.le
  have hT2_0 : 0 ≤ Real.tan α₂ :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hα₁.trans hα₁₂) hα₂_lt.le
  have hR_le : siegelRadius n (Real.tan α₁) ≤ siegelRadius n (Real.tan α₂) := by
    have h1 := siegelRadius_nonneg hT1_0 (n := n)
    have h2 := siegelRadius_nonneg hT2_0 (n := n)
    have hpow_le : siegelRadius n (Real.tan α₁) ^ n ≤ siegelRadius n (Real.tan α₂) ^ n := by
      rw [siegelRadius_rpow hn hT1_0, siegelRadius_rpow hn hT2_0]
      exact siegel_ratio_tan_mono hn hα₁ hα₁₂ hα₂
    calc siegelRadius n (Real.tan α₁) = (siegelRadius n (Real.tan α₁) ^ n) ^ (1 / n) := by
          rw [← Real.rpow_mul h1, mul_one_div_cancel hn.ne', Real.rpow_one]
      _ ≤ (siegelRadius n (Real.tan α₂) ^ n) ^ (1 / n) :=
          Real.rpow_le_rpow (Real.rpow_nonneg h1 n) hpow_le (by positivity)
      _ = siegelRadius n (Real.tan α₂) := by
          rw [← Real.rpow_mul h2, mul_one_div_cancel hn.ne', Real.rpow_one]
  have hR1_0 := siegelRadius_nonneg hT1_0 (n := n)
  have hR2_1 := siegelRadius_le_one hn.le hT2_0
  have hd := sinusoidalSpiral_angular_arcLength_deriv_eq hn hR1_0 hR_le hR2_1
  have ha := sinusoidalSpiral_arcLength_eq hn hR1_0 hR_le hR2_1
  have hb1 : Real.arccos (siegelRadius n (Real.tan α₁) ^ n) / n = siegelAngle n α₁ := by
    rw [siegelRadius_rpow hn hT1_0, siegelAngle_def]
  have hb2 : Real.arccos (siegelRadius n (Real.tan α₂) ^ n) / n = siegelAngle n α₂ := by
    rw [siegelRadius_rpow hn hT2_0, siegelAngle_def]
  rw [hb1, hb2] at hd ha
  exact hd.trans ha.symm

/-- Section 5 Keplerian vs. uniform motion duality (kinematic rate form): if a particle moves
along the Lamé curve in `0 < α(t) < π / 4` sweeping radial sector area at constant Keplerian
areal rate `h / 2`, then the paired point moves along the sinusoidal spiral at constant
speed `2^(1 / n) * h`. -/
theorem kepler_uniform_rate_duality {n h t : ℝ} {α : ℝ → ℝ} (hn : 0 < n)
    (hα_mem : ∀ᶠ τ in nhds t, 0 ≤ α τ ∧ α τ ≤ Real.pi / 4)
    (hkepler : HasDerivAt (fun τ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 (α τ)) (h / 2) t) :
    HasDerivAt (fun τ : ℝ ↦ ∫ θ in (siegelAngle n (α τ))..(Real.pi / (2 * n)),
      (Real.cos (n * θ)) ^ (1 / n - 1)) ((2 : ℝ) ^ (1 / n) * h) t := by
  have hev : (fun τ : ℝ ↦ ∫ θ in (siegelAngle n (α τ))..(Real.pi / (2 * n)),
        (Real.cos (n * θ)) ^ (1 / n - 1)) =ᶠ[nhds t]
      fun τ : ℝ ↦ (2 : ℝ) ^ (1 + 1 / n) * polarSectorArea (lamePolarRadius n) 0 (α τ) := by
    filter_upwards [hα_mem] with τ ⟨h0, h4⟩
    exact siegel_corollary hn h0 h4
  have hderiv := (hkepler.const_mul ((2 : ℝ) ^ (1 + 1 / n))).congr_of_eventuallyEq hev
  have h2_rel : (2 : ℝ) ^ (1 + 1 / n) * (h / 2) = (2 : ℝ) ^ (1 / n) * h := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    ring
  rwa [h2_rel] at hderiv

/-- Unconditional non-degenerate witness for `kepler_uniform_rate_duality`: for any `n > 0`
and areal rate parameter `h : ℝ`, there exists an angle trajectory `α : ℝ → ℝ` passing
through `α 0 = π / 8` inside `[0, π / 4]` that sweeps Lamé radial sector area at instantaneous
rate `h / 2` and drives the paired sinusoidal-spiral point at speed `2^(1 / n) * h`. -/
theorem exists_kepler_uniform_rate_duality_witness {n h : ℝ} (hn : 0 < n) :
    ∃ α : ℝ → ℝ, α 0 = Real.pi / 8 ∧
      (∀ᶠ τ in nhds (0 : ℝ), 0 ≤ α τ ∧ α τ ≤ Real.pi / 4) ∧
      HasDerivAt (fun τ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 (α τ)) (h / 2) 0 ∧
      HasDerivAt (fun τ : ℝ ↦ ∫ θ in (siegelAngle n (α τ))..(Real.pi / (2 * n)),
        (Real.cos (n * θ)) ^ (1 / n - 1)) ((2 : ℝ) ^ (1 / n) * h) 0 := by
  let θ₀ : ℝ := Real.pi / 8
  let r₀ : ℝ := lamePolarRadius n θ₀
  let c : ℝ := h / r₀ ^ 2
  let α : ℝ → ℝ := fun τ ↦ θ₀ + c * τ
  have hα0 : α 0 = Real.pi / 8 := by simp [α, θ₀]
  have hα_cont : Continuous α := continuous_const.add (continuous_const.mul continuous_id)
  have hα_mem : ∀ᶠ τ in nhds (0 : ℝ), 0 ≤ α τ ∧ α τ ≤ Real.pi / 4 := by
    have hmem : Icc (0 : ℝ) (Real.pi / 4) ∈ nhds (α 0) := by
      rw [hα0]
      exact Icc_mem_nhds (by positivity) (by linarith [Real.pi_pos])
    exact hα_cont.continuousAt hmem
  have hf_cont : Continuous (fun θ : ℝ ↦ (1 / 2) * lamePolarRadius n θ ^ 2) :=
    continuous_const.mul ((continuous_lamePolarRadius hn).pow 2)
  have hF : HasDerivAt (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, (1 / 2) * lamePolarRadius n θ ^ 2)
      ((1 / 2) * r₀ ^ 2) θ₀ :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 θ₀)
      (hf_cont.stronglyMeasurableAtFilter volume (nhds θ₀)) hf_cont.continuousAt
  have hα_deriv : HasDerivAt α c 0 := by
    simpa [α] using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add θ₀
  have hcomp : HasDerivAt
      (fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(α τ), (1 / 2) * lamePolarRadius n θ ^ 2)
      ((1 / 2) * r₀ ^ 2 * c) 0 := by
    have hF' : HasDerivAt (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, (1 / 2) * lamePolarRadius n θ ^ 2)
        ((1 / 2) * r₀ ^ 2) (α 0) := by
      rw [hα0]
      exact hF
    exact hF'.comp 0 hα_deriv
  have hr₀_ne : r₀ ≠ 0 := (lamePolarRadius_pos hn θ₀).ne'
  have hrate : (1 / 2) * r₀ ^ 2 * c = h / 2 := by
    dsimp [c]
    field_simp [hr₀_ne]
  have hkepler : HasDerivAt (fun τ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 (α τ))
    (h / 2) 0 := by
    have hfun : (fun τ : ℝ ↦ polarSectorArea (lamePolarRadius n) 0 (α τ)) =
        fun τ : ℝ ↦ ∫ θ in (0 : ℝ)..(α τ), (1 / 2) * lamePolarRadius n θ ^ 2 := by
      ext τ
      exact polarSectorArea_def _ _ _
    rw [hfun]
    rwa [hrate] at hcomp
  exact ⟨α, hα0, hα_mem, hkepler, kepler_uniform_rate_duality hn hα_mem hkepler⟩

private lemma lamePolarRadius_add_int_mul_pi_div_two (n : ℝ) (j : ℤ) (θ : ℝ) :
    lamePolarRadius n (θ + (j : ℝ) * (Real.pi / 2)) = lamePolarRadius n θ := by
  refine Int.induction_on j (by simp) (fun i ih ↦ ?_) (fun i ih ↦ ?_)
  · push_cast at ih ⊢
    rw [show θ + ((i : ℝ) + 1) * (Real.pi / 2) =
        (θ + (i : ℝ) * (Real.pi / 2)) + Real.pi / 2 by ring,
      lamePolarRadius_add_pi_div_two, ih]
  · push_cast at ih ⊢
    have h := lamePolarRadius_add_pi_div_two n (θ + (-(i : ℝ) - 1) * (Real.pi / 2))
    rw [show θ + (-(i : ℝ) - 1) * (Real.pi / 2) + Real.pi / 2 =
        θ + -(i : ℝ) * (Real.pi / 2) by ring] at h
    exact h.symm.trans ih

/-- Global octant and half-leaf symmetry extension of the Keplerian–uniform duality: for every
positive integer `n`, every Lamé octant `[k π / 4, (k + 1) π / 4]` (`k ∈ ℤ`) has the same
polar sector area as `[0, π / 4]`, and each of the two half-leaves of every `m`-th leaf
(`m ∈ ℤ`) of the sinusoidal spiral `r^n = cos(n θ)` has polar-derivative arc length equal to
`2^(1 + 1 / n)` times that octant area. -/
theorem kepler_uniform_global_octant_halfLeaf_duality {n : ℕ} (hn : 0 < n) (k m : ℤ) :
    let octArea : ℝ :=
      polarSectorArea (lamePolarRadius n) ((k : ℝ) * (Real.pi / 4))
        (((k : ℝ) + 1) * (Real.pi / 4))
    let halfArc1 : ℝ :=
      ∫ θ in (2 * Real.pi * (m : ℝ) / (n : ℝ) - Real.pi / (2 * (n : ℝ)))..
          (2 * Real.pi * (m : ℝ) / (n : ℝ)),
        Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 +
          deriv (sinusoidalSpiralRadius n) θ ^ 2)
    let halfArc2 : ℝ :=
      ∫ θ in (2 * Real.pi * (m : ℝ) / (n : ℝ))..
          (2 * Real.pi * (m : ℝ) / (n : ℝ) + Real.pi / (2 * (n : ℝ))),
        Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 +
          deriv (sinusoidalSpiralRadius n) θ ^ 2)
    octArea = polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) ∧
    halfArc1 = (2 : ℝ) ^ (1 + 1 / (n : ℝ)) * octArea ∧
    halfArc2 = (2 : ℝ) ^ (1 + 1 / (n : ℝ)) * octArea := by
  intro octArea halfArc1 halfArc2
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hoct : octArea = polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) := by
    dsimp [octArea]
    rw [polarSectorArea_def, polarSectorArea_def]
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · set d : ℝ := (j : ℝ) * (Real.pi / 2)
      have ha : ((j + j : ℤ) : ℝ) * (Real.pi / 4) = 0 + d := by
        push_cast; dsimp [d]; ring
      have hb : (((j + j : ℤ) : ℝ) + 1) * (Real.pi / 4) = Real.pi / 4 + d := by
        push_cast; dsimp [d]; ring
      rw [ha, hb, ← intervalIntegral.integral_comp_add_right
        (fun θ : ℝ ↦ (1 / 2) * lamePolarRadius n θ ^ 2) d]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [lamePolarRadius_add_int_mul_pi_div_two]
    · set d : ℝ := (j : ℝ) * (Real.pi / 2)
      have ha : ((2 * j + 1 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi / 4 + d := by
        push_cast; dsimp [d]; ring
      have hb : (((2 * j + 1 : ℤ) : ℝ) + 1) * (Real.pi / 4) = Real.pi / 2 + d := by
        push_cast; dsimp [d]; ring
      rw [ha, hb, ← intervalIntegral.integral_comp_add_right
        (fun θ : ℝ ↦ (1 / 2) * lamePolarRadius n θ ^ 2) d]
      have hshift : (∫ θ in (Real.pi / 4)..(Real.pi / 2),
            (1 / 2) * lamePolarRadius n (θ + d) ^ 2) =
          ∫ θ in (Real.pi / 4)..(Real.pi / 2), (1 / 2) * lamePolarRadius n θ ^ 2 := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [lamePolarRadius_add_int_mul_pi_div_two]
      rw [hshift]
      have hrefl := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ (1 / 2) * lamePolarRadius n θ ^ 2) (Real.pi / 2)
        (a := 0) (b := Real.pi / 4)
      have hsub1 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      have hsub2 : Real.pi / 2 - (0 : ℝ) = Real.pi / 2 := sub_zero _
      rw [hsub1, hsub2] at hrefl
      rw [← hrefl]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [lamePolarRadius_pi_div_two_sub]
  set c : ℝ := 2 * Real.pi * (m : ℝ) / (n : ℝ)
  set b : ℝ := Real.pi / (2 * (n : ℝ))
  let g : ℝ → ℝ := fun θ ↦
    Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)
  have hper_r : ∀ θ : ℝ, sinusoidalSpiralRadius n (c + θ) = sinusoidalSpiralRadius n θ := by
    intro θ
    rw [add_comm]
    exact sinusoidalSpiralRadius_add_two_pi_div hn.ne' m θ
  have hper_fun : (fun θ : ℝ ↦ sinusoidalSpiralRadius n (c + θ)) = sinusoidalSpiralRadius n :=
    funext hper_r
  have hper_d : ∀ θ : ℝ,
      deriv (sinusoidalSpiralRadius n) (c + θ) = deriv (sinusoidalSpiralRadius n) θ := by
    intro θ
    have hcomp : deriv (fun t : ℝ ↦ sinusoidalSpiralRadius n (c + t)) θ =
        deriv (sinusoidalSpiralRadius n) (c + θ) := by
      have hid := deriv_comp_add_const (f := sinusoidalSpiralRadius n) c θ
      simpa [add_comm] using hid
    rw [← hcomp, hper_fun]
  have hper_g : ∀ θ : ℝ, g (c + θ) = g θ := fun θ ↦ by
    dsimp [g]
    rw [hper_r, hper_d]
  have hneg_d : ∀ θ : ℝ,
      deriv (sinusoidalSpiralRadius n) (-θ) = -deriv (sinusoidalSpiralRadius n) θ := by
    intro θ
    have hcomp := deriv_comp_neg (sinusoidalSpiralRadius n) θ
    have hfun : (fun x : ℝ ↦ sinusoidalSpiralRadius n (-x)) = sinusoidalSpiralRadius n :=
      funext (sinusoidalSpiralRadius_neg (n : ℝ))
    rw [hfun] at hcomp
    linarith
  have hneg_g : ∀ θ : ℝ, g (-θ) = g θ := fun θ ↦ by
    dsimp [g]
    rw [sinusoidalSpiralRadius_neg, hneg_d, neg_sq]
  have hhalf2_eq : halfArc2 = ∫ θ in (0 : ℝ)..b, g θ := by
    have hshift := intervalIntegral.integral_comp_add_left g c (a := 0) (b := b)
    rw [add_zero] at hshift
    change ∫ θ in c..(c + b), g θ = ∫ θ in (0 : ℝ)..b, g θ
    rw [← hshift]
    exact intervalIntegral.integral_congr fun θ _ ↦ hper_g θ
  have hhalf1_eq : halfArc1 = ∫ θ in (0 : ℝ)..b, g θ := by
    have hshift := intervalIntegral.integral_comp_add_left g c (a := -b) (b := 0)
    rw [← sub_eq_add_neg c b, add_zero] at hshift
    change ∫ θ in (c - b)..c, g θ = ∫ θ in (0 : ℝ)..b, g θ
    rw [← hshift]
    have h1 : (∫ θ in (-b)..(0 : ℝ), g (c + θ)) = ∫ θ in (-b)..(0 : ℝ), g θ :=
      intervalIntegral.integral_congr fun θ _ ↦ hper_g θ
    rw [h1]
    have hrefl := intervalIntegral.integral_comp_neg g (a := 0) (b := b)
    rw [neg_zero] at hrefl
    rw [← hrefl]
    exact intervalIntegral.integral_congr fun θ _ ↦ hneg_g θ
  have hbase : (∫ θ in (0 : ℝ)..b, g θ) =
      (2 : ℝ) ^ (1 + 1 / (n : ℝ)) * polarSectorArea (lamePolarRadius n) 0 (Real.pi / 4) := by
    have hcor := siegel_corollary hn' (by positivity) le_rfl
    have hangle : siegelAngle (n : ℝ) (Real.pi / 4) = 0 := by
      rw [siegelAngle_def, Real.tan_pi_div_four, Real.one_rpow, Real.one_rpow]
      norm_num [Real.arccos_one]
    have h0_eq : Real.arccos ((0 : ℝ) ^ (n : ℝ)) / (n : ℝ) = b := by
      rw [Real.zero_rpow hn'.ne', Real.arccos_zero]
      dsimp [b]
      ring
    have h1_eq : Real.arccos ((1 : ℝ) ^ (n : ℝ)) / (n : ℝ) = 0 := by
      rw [Real.one_rpow, Real.arccos_one, zero_div]
    have hd := sinusoidalSpiral_angular_arcLength_deriv_eq hn' le_rfl zero_le_one le_rfl
    have ha := sinusoidalSpiral_arcLength_eq hn' le_rfl zero_le_one le_rfl
    rw [h0_eq, h1_eq] at hd ha
    rw [hangle] at hcor
    exact hd.trans (ha.symm.trans hcor)
  exact ⟨hoct, hhalf1_eq.trans (hbase.trans (by rw [hoct])),
    hhalf2_eq.trans (hbase.trans (by rw [hoct]))⟩

end Papers.arxiv_2601_17358
