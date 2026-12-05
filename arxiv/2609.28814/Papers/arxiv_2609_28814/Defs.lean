module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Wiman-Valiron
   inequalities in the unit disk outside sets of finite logarithmic measure", arXiv:2609.28814
   (v3), https://arxiv.org/abs/2609.28814v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ThreeCircles
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Core Objects, Maximum Modulus, Maximum Term, and Majorant Reduction

This module defines the fundamental complex-analytic objects for Víctor J. Maciá's paper
*"Wiman-Valiron inequalities in the unit disk outside sets of finite logarithmic measure"*
(`arXiv:2609.28814v3`), reusing canonical `Complex.circleMaxNorm` from `PaperLib`, and
establishes:

1. **Maximum modulus, Taylor coefficients, maximum term, and normalized growth coefficient**:
   `taylorCoeffAtZero`, `diskMaxModulus`, `maxTerm`, and `normGrowthCoeff`, together with
   Cauchy's estimate `maxTerm_le_diskMaxModulus` ($\mu(f, t) \le M(f, t)$) and attainment
   `exists_eq_maxTerm`.
2. **Coefficientwise majorant reduction (Section 2)**:
   `coeffMajorant` ($f_+(z) = \sum_{k \ge 0} |a_k| z^k$), `diskMaxModulus_le_coeffMajorant`,
   `diskMaxModulus_coeffMajorant_eq`, `maxTerm_coeffMajorant_eq`,
   `normGrowthCoeff_coeffMajorant_eq`, `tendsto_coeffMajorant_atTop`,
   `exists_two_ne_zero_taylorCoeffAtZero`, and `tendsto_normGrowthCoeff_atTop`.

## Main declarations

- `Papers.arxiv_2609_28814.taylorCoeffAtZero`, `Papers.arxiv_2609_28814.diskMaxModulus`,
  `Papers.arxiv_2609_28814.maxTerm`, `Papers.arxiv_2609_28814.normGrowthCoeff`,
  `Papers.arxiv_2609_28814.coeffMajorant`.
- `Papers.arxiv_2609_28814.maxTerm_le_diskMaxModulus`,
  `Papers.arxiv_2609_28814.diskMaxModulus_le_coeffMajorant`,
  `Papers.arxiv_2609_28814.diskMaxModulus_coeffMajorant_eq`,
  `Papers.arxiv_2609_28814.maxTerm_coeffMajorant_eq`,
  `Papers.arxiv_2609_28814.tendsto_coeffMajorant_atTop`,
  `Papers.arxiv_2609_28814.exists_two_ne_zero_taylorCoeffAtZero`,
  `Papers.arxiv_2609_28814.IsAdmissibleAux`.

## Source correspondence

- Section 1 (L60–65, 101–105): `taylorCoeffAtZero`, `diskMaxModulus`, `maxTerm`,
  `maxTerm_le_diskMaxModulus`, `normGrowthCoeff`.
- Section 2 intro (L193–203): `coeffMajorant`, `differentiableOn_coeffMajorant`,
  `diskMaxModulus_le_coeffMajorant`, `diskMaxModulus_coeffMajorant_eq`, `maxTerm_coeffMajorant_eq`,
  `normGrowthCoeff_coeffMajorant_eq`, `tendsto_coeffMajorant_atTop`,
  `exists_two_ne_zero_taylorCoeffAtZero`.
- Section 3 (`def:admissible`, `eq:L_integral`, `eq:L_composition`, L383–394): `IsAdmissibleAux`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_28814

/-! ### 1. Taylor coefficients, maximum modulus, maximum term, and coefficientwise majorant -/

/-- The `k`-th Taylor coefficient `f^{(k)}(0) / k!` of `f : ℂ → ℂ` at the origin. -/
noncomputable def taylorCoeffAtZero (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

/-- Definitional formula for `taylorCoeffAtZero`. -/
theorem taylorCoeffAtZero_def (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeffAtZero f k = iteratedDeriv k f 0 / (k.factorial : ℂ) := rfl

/-- Zero-th Taylor coefficient at the origin equals `f 0`. -/
@[simp, grind =]
theorem taylorCoeffAtZero_zero (f : ℂ → ℂ) : taylorCoeffAtZero f 0 = f 0 := by
  simp [taylorCoeffAtZero_def]

/-- First Taylor coefficient at the origin equals `deriv f 0`. -/
@[simp, grind =]
theorem taylorCoeffAtZero_one (f : ℂ → ℂ) : taylorCoeffAtZero f 1 = deriv f 0 := by
  simp [taylorCoeffAtZero_def]

/-- Taylor series convergence on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffAtZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ taylorCoeffAtZero f k * z ^ k) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun k ↦ ?_
  simp only [taylorCoeffAtZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]
  ring

/-- Taylor series expansion on any open disk `Metric.ball (0 : ℂ) R`. -/
theorem hasSum_taylorCoeffAtZero_mul_pow_of_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun k : ℕ ↦ taylorCoeffAtZero f k * z ^ k) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun k ↦ ?_
  simp only [taylorCoeffAtZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]
  ring

/-- Uniqueness of Taylor coefficients on an open disk `Metric.ball (0 : ℂ) R` (`0 < R`). -/
theorem taylorCoeffAtZero_eq_of_hasSum_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z)) (k : ℕ) :
    taylorCoeffAtZero f k = a k := by
  have hrad : (ENNReal.ofReal R) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρR : (ρ : ℝ) < R := by
      have h1 : (ρ : ℝ≥0∞) < ENNReal.ofReal R := hρ
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at h1
      exact h1
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact hρR
    have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have heball : Metric.eball (0 : ℂ) (ENNReal.ofReal R) = Metric.ball (0 : ℂ) R := by
    simp [ENNReal.ofReal_eq_coe_nnreal hR.le]
  have hrad_pos : (0 : ℝ≥0∞) < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR
  have hp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R) :=
    { r_le := hrad
      r_pos := hrad_pos
      hasSum := fun {y} hy ↦ by
        rw [heball] at hy
        rw [zero_add]
        exact (hsum y hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hev : f =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hR) fun z hz ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum z hz).tsum_eq.symm
  rw [taylorCoeffAtZero_def, hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a (hrad_pos.trans_le hp.r_le) k,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- An analytic function on `Metric.ball (0 : ℂ) R` (`0 < R`) with all Taylor coefficients at `0`
vanishing vanishes identically on `Metric.ball (0 : ℂ) R`. -/
theorem eqOn_zero_of_taylorCoeffAtZero_eq_zero {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hcoeff : ∀ k : ℕ, taylorCoeffAtZero f k = 0) :
    Set.EqOn f 0 (Metric.ball (0 : ℂ) R) := fun z hz ↦ by
  have hs := hasSum_taylorCoeffAtZero_mul_pow_of_ball hf hz
  simp only [hcoeff, zero_mul] at hs
  exact hs.unique hasSum_zero

/-- The maximum modulus `M(f, t) = sup_{|z| = t} |f(z)|`, using canonical
`Complex.circleMaxNorm f 0 t`. -/
noncomputable def diskMaxModulus (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  Complex.circleMaxNorm f 0 t

/-- Definitional formula for `diskMaxModulus`. -/
theorem diskMaxModulus_def (f : ℂ → ℂ) (t : ℝ) :
    diskMaxModulus f t = Complex.circleMaxNorm f 0 t := rfl

/-- Nonnegativity of `diskMaxModulus f t` when `f` is continuous on `Metric.sphere 0 t` and
`0 ≤ t`. -/
theorem diskMaxModulus_nonneg {f : ℂ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) t)) :
    0 ≤ diskMaxModulus f t :=
  Complex.circleMaxNorm_nonneg ht hf

/-- Pointwise bound `‖f z‖ ≤ diskMaxModulus f t` for `‖z‖ ≤ t`. -/
theorem norm_le_diskMaxModulus_of_mem_closedBall {f : ℂ → ℂ} {t : ℝ}
    (hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) t))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t))
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) t) :
    ‖f z‖ ≤ diskMaxModulus f t :=
  Complex.norm_le_circleMaxNorm_of_mem_closedBall hf_cont hf_diff hz

/-- Disc monotonicity of `diskMaxModulus f`. -/
theorem diskMaxModulus_mono {f : ℂ → ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) r₂))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r₂)) :
    diskMaxModulus f r₁ ≤ diskMaxModulus f r₂ :=
  Complex.circleMaxNorm_mono hr₁ hr hf_cont hf_diff

/-- An analytic function on `Metric.ball (0 : ℂ) 1` is unbounded if and only if `diskMaxModulus f`
is unbounded above on `(0, 1)`, or equivalently `Tendsto (diskMaxModulus f) (𝓝[<] 1) atTop`. -/
theorem tendsto_diskMaxModulus_of_not_bddAbove {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    Tendsto (diskMaxModulus f) (𝓝[<] (1 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hex : ∃ z ∈ Metric.ball (0 : ℂ) 1, M < ‖f z‖ := by
    by_contra! hle
    exact hub ⟨M, forall_mem_image.mpr hle⟩
  obtain ⟨z, hz, hMz⟩ := hex
  have hnorm_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  filter_upwards [Ico_mem_nhdsLT hnorm_lt] with r ⟨hzr, hr1⟩
  have hcb : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) r) :=
    hf.continuousOn.mono hcb
  have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r) :=
    hf.mono (Metric.ball_subset_ball hr1.le)
  have hzc : z ∈ Metric.closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr hzr
  exact hMz.le.trans (norm_le_diskMaxModulus_of_mem_closedBall hcont hdiff hzc)

/-- The maximum term `μ(f, t) = sup_{k ≥ 0} |a_k| t^k` of a complex function `f` at radius `t`. -/
noncomputable def maxTerm (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  ⨆ k : ℕ, ‖taylorCoeffAtZero f k‖ * t ^ k

/-- Definitional formula for `maxTerm`. -/
theorem maxTerm_def (f : ℂ → ℂ) (t : ℝ) :
    maxTerm f t = ⨆ k : ℕ, ‖taylorCoeffAtZero f k‖ * t ^ k := rfl

private lemma bddAbove_range_taylorTerm {f : ℂ → ℂ} {R t : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (ht0 : 0 ≤ t) (htR : t < R) :
    BddAbove (Set.range (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * t ^ k)) := by
  have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact htR
  have hsum : Summable (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * t ^ k) := by
    refine (hasSum_taylorCoeffAtZero_mul_pow_of_ball hf hmem).summable.norm.congr fun k ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
  have htend : Tendsto (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * t ^ k) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  exact (Metric.isBounded_range_of_tendsto _ htend).bddAbove

/-- Termwise lower bound `‖taylorCoeffAtZero f k‖ * t ^ k ≤ maxTerm f t`. -/
theorem norm_taylorCoeffAtZero_mul_pow_le_maxTerm {f : ℂ → ℂ} {R t : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (ht0 : 0 ≤ t) (htR : t < R) (k : ℕ) :
    ‖taylorCoeffAtZero f k‖ * t ^ k ≤ maxTerm f t :=
  le_ciSup (bddAbove_range_taylorTerm hf ht0 htR) k

/-- Nonnegativity of `maxTerm f t` for `0 ≤ t < R`. -/
theorem maxTerm_nonneg {f : ℂ → ℂ} {R t : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (ht0 : 0 ≤ t) (htR : t < R) :
    0 ≤ maxTerm f t := by
  have h0 : 0 ≤ ‖taylorCoeffAtZero f 0‖ * t ^ 0 := by positivity
  exact h0.trans (norm_taylorCoeffAtZero_mul_pow_le_maxTerm hf ht0 htR 0)

/-- At `t = 0`, `maxTerm f 0 = ‖f 0‖`. -/
@[simp]
theorem maxTerm_zero (f : ℂ → ℂ) : maxTerm f 0 = ‖f 0‖ := by
  rw [maxTerm_def, iSup]
  have hrange : Set.range (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * (0 : ℝ) ^ k) =
      Set.range (fun k : ℕ ↦ if k = 0 then ‖f 0‖ else 0) := by
    ext x
    simp only [mem_range]
    constructor <;> rintro ⟨k, rfl⟩
    · refine ⟨k, ?_⟩
      cases k with
      | zero => simp [taylorCoeffAtZero_zero]
      | succ k => simp
    · refine ⟨k, ?_⟩
      cases k with
      | zero => simp [taylorCoeffAtZero_zero]
      | succ k => simp
  rw [hrange]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨‖f 0‖, 0, rfl⟩
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, norm_nonneg]
  · intro w hw
    exact ⟨‖f 0‖, ⟨0, rfl⟩, hw⟩

/-- Existence of a coefficient index attaining `maxTerm f t` for `0 ≤ t < R`, since the terms tend
to `0`. -/
theorem exists_eq_maxTerm {f : ℂ → ℂ} {R t : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (ht0 : 0 ≤ t) (htR : t < R) :
    ∃ k : ℕ, ‖taylorCoeffAtZero f k‖ * t ^ k = maxTerm f t := by
  by_cases hzero : ∀ k, taylorCoeffAtZero f k = 0
  · refine ⟨0, ?_⟩
    have hzero_range : (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * t ^ k) = fun _ ↦ 0 := by
      funext k; simp [hzero k]
    simp [maxTerm_def, hzero_range, hzero 0]
  · push Not at hzero
    obtain ⟨k₀, hk₀⟩ := hzero
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · refine ⟨0, ?_⟩
      simp [maxTerm_zero]
    · have hpos_k0 : 0 < ‖taylorCoeffAtZero f k₀‖ * t ^ k₀ :=
        mul_pos (norm_pos_iff.mpr hk₀) (pow_pos ht_pos k₀)
      have hmem : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]
        exact htR
      have htend : Tendsto (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * t ^ k) atTop (𝓝 0) :=
        ((hasSum_taylorCoeffAtZero_mul_pow_of_ball hf hmem).summable.norm.congr fun k ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]).tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (htend.eventually (eventually_lt_nhds hpos_k0)).exists_forall_of_atTop
      let M := max N (k₀ + 1)
      have hk₀M : k₀ ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      obtain ⟨k_max, hk_max_mem, hk_max⟩ :=
        Finset.exists_max_image (Finset.range M) (fun k ↦ ‖taylorCoeffAtZero f k‖ * t ^ k)
          ⟨k₀, hk₀M⟩
      refine ⟨k_max, le_antisymm (norm_taylorCoeffAtZero_mul_pow_le_maxTerm hf ht0 htR k_max) ?_⟩
      refine ciSup_le fun k ↦ ?_
      by_cases hk : k < M
      · exact hk_max k (Finset.mem_range.mpr hk)
      · have hle_k0 : ‖taylorCoeffAtZero f k‖ * t ^ k ≤ ‖taylorCoeffAtZero f k₀‖ * t ^ k₀ :=
          (hN k (by omega)).le
        exact hle_k0.trans (hk_max k₀ hk₀M)

/-- Cauchy's coefficient estimate: `maxTerm f t ≤ diskMaxModulus f t` for `f` holomorphic on
`Metric.ball (0 : ℂ) R` and `0 ≤ t < R`. -/
theorem maxTerm_le_diskMaxModulus {f : ℂ → ℂ} {R t : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) (ht0 : 0 ≤ t) (htR : t < R) :
    maxTerm f t ≤ diskMaxModulus f t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [maxTerm_zero, diskMaxModulus_def]
  · refine ciSup_le fun k ↦ ?_
    have hcb : Metric.closedBall (0 : ℂ) t ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball htR
    have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) t) :=
      ⟨hf.mono (Metric.ball_subset_ball htR.le),
        hf.continuousOn.mono (by simpa [closure_ball (0 : ℂ) ht_pos.ne'] using hcb)⟩
    have hsphere : ContinuousOn f (Metric.sphere (0 : ℂ) t) :=
      hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans hcb)
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k ht_pos hd
      (fun z hz ↦ Complex.norm_le_circleMaxNorm hsphere hz)
    have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpow_pos : (0 : ℝ) < t ^ k := pow_pos ht_pos k
    have hle : ‖taylorCoeffAtZero f k‖ ≤ diskMaxModulus f t / t ^ k := by
      rw [taylorCoeffAtZero_def, norm_div, Complex.norm_natCast, div_le_iff₀ hfact_pos]
      calc ‖iteratedDeriv k f 0‖
          ≤ k.factorial * Complex.circleMaxNorm f 0 t / t ^ k := hC
        _ = (diskMaxModulus f t / t ^ k) * k.factorial := by
            rw [diskMaxModulus_def]; ring
    exact (mul_le_mul_of_nonneg_right hle hpow_pos.le).trans_eq (div_mul_cancel₀ _ hpow_pos.ne')

/-- The normalized ratio `A(t) = μ(f, t) / (1 - t)` appearing in disk Wiman-Valiron bounds. -/
noncomputable def normGrowthCoeff (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  maxTerm f t / (1 - t)

/-- Definitional formula for `normGrowthCoeff`. -/
theorem normGrowthCoeff_def (f : ℂ → ℂ) (t : ℝ) :
    normGrowthCoeff f t = maxTerm f t / (1 - t) := rfl

/-- The coefficientwise majorant power series `f_+(z) = ∑_{k ≥ 0} |a_k| z^k`. -/
noncomputable def coeffMajorant (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (‖taylorCoeffAtZero f k‖ : ℂ) * z ^ k

/-- Definitional formula for `coeffMajorant`. -/
theorem coeffMajorant_def (f : ℂ → ℂ) (z : ℂ) :
    coeffMajorant f z = ∑' k : ℕ, (‖taylorCoeffAtZero f k‖ : ℂ) * z ^ k := rfl

/-- Real-valued formula for `coeffMajorant f (t : ℂ)` when `t ≥ 0`. -/
theorem coeffMajorant_ofReal_eq (f : ℂ → ℂ) (t : ℝ) :
    coeffMajorant f (t : ℂ) = ((∑' k : ℕ, ‖taylorCoeffAtZero f k‖ * t ^ k : ℝ) : ℂ) := by
  rw [coeffMajorant_def]
  have h : (fun k : ℕ ↦ (‖taylorCoeffAtZero f k‖ : ℂ) * (t : ℂ) ^ k) =
      fun k : ℕ ↦ ((‖taylorCoeffAtZero f k‖ * t ^ k : ℝ) : ℂ) := by
    funext k; push_cast; rfl
  rw [h, ← Complex.ofReal_tsum]

/-- Real part of `coeffMajorant f (t : ℂ)`. -/
theorem re_coeffMajorant_ofReal (f : ℂ → ℂ) (t : ℝ) :
    (coeffMajorant f (t : ℂ)).re = ∑' k : ℕ, ‖taylorCoeffAtZero f k‖ * t ^ k := by
  rw [coeffMajorant_ofReal_eq, Complex.ofReal_re]

/-- Summability of the majorant series terms `‖a_k‖ * r ^ k` on `0 ≤ r < 1`. -/
theorem summable_coeffMajorant_real {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * r ^ k) := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  exact (hasSum_taylorCoeffAtZero_mul_pow hf hmem).summable.norm.congr fun k ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

/-- Power-series convergence and holomorphicity of `coeffMajorant f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_coeffMajorant_on_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (‖taylorCoeffAtZero f k‖ : ℂ) * z ^ k) (coeffMajorant f z) := by
  have hsum_r : Summable (fun k : ℕ ↦ ‖taylorCoeffAtZero f k‖ * ‖z‖ ^ k) :=
    summable_coeffMajorant_real hf (norm_nonneg z) (mem_ball_zero_iff.mp hz)
  have hsum_c : Summable (fun k : ℕ ↦ (‖taylorCoeffAtZero f k‖ : ℂ) * z ^ k) := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hsum_r
  exact hsum_c.hasSum

/-- `coeffMajorant f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_coeffMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (coeffMajorant f) (Metric.ball (0 : ℂ) 1) := by
  let a : ℕ → ℂ := fun k ↦ (‖taylorCoeffAtZero f k‖ : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    have hs := summable_coeffMajorant_real hf ρ.coe_nonneg hρ1
    have htend : Tendsto (fun k : ℕ ↦ ‖a k‖ * (ρ : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [a, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
        hs.tendsto_atTop_zero
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ htend).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm] using mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext w
    rw [Metric.mem_eball, Metric.mem_ball, edist_dist, dist_eq_norm, sub_zero,
      ENNReal.ofReal_lt_one]
  have hp : HasFPowerSeriesOnBall (coeffMajorant f) (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [heball] at hy
        rw [zero_add]
        exact (hasSum_coeffMajorant_on_ball hf hy).congr_fun fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [← heball]
  exact hp.analyticOnNhd.differentiableOn

/-- Taylor coefficients of `coeffMajorant f` equal `‖taylorCoeffAtZero f k‖`. -/
@[simp]
theorem taylorCoeffAtZero_coeffMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (k : ℕ) :
    taylorCoeffAtZero (coeffMajorant f) k = (‖taylorCoeffAtZero f k‖ : ℂ) :=
  taylorCoeffAtZero_eq_of_hasSum_on_ball one_pos
    (fun _ hz ↦ hasSum_coeffMajorant_on_ball hf hz) k

/-- For `t ∈ [0, 1)`, `coeffMajorant f (t : ℂ)` is real and equals
`re (coeffMajorant f (t : ℂ))`. -/
theorem norm_coeffMajorant_ofReal {f : ℂ → ℂ} {t : ℝ} (ht0 : 0 ≤ t) :
    ‖coeffMajorant f (t : ℂ)‖ = (coeffMajorant f (t : ℂ)).re := by
  rw [coeffMajorant_ofReal_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
  exact tsum_nonneg fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg ht0 k)

/-- For `f` holomorphic on `Metric.ball 0 1` and `0 ≤ t < 1`,
`diskMaxModulus f t ≤ (coeffMajorant f t).re = diskMaxModulus (coeffMajorant f) t`. -/
theorem diskMaxModulus_le_coeffMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    diskMaxModulus f t ≤ (coeffMajorant f (t : ℂ)).re := by
  have hsphere : ContinuousOn f (Metric.sphere (0 : ℂ) t) :=
    hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball ht1))
  refine (Complex.circleMaxNorm_le_iff ht0 hsphere).mpr fun z hz ↦ ?_
  have hznorm : ‖z‖ = t := mem_sphere_zero_iff_norm.mp hz
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hznorm ▸ ht1)
  have hsum := hasSum_taylorCoeffAtZero_mul_pow hf hzball
  rw [← hsum.tsum_eq, re_coeffMajorant_ofReal]
  refine (norm_tsum_le_tsum_norm hsum.summable.norm).trans_eq ?_
  congr 1 with k
  rw [norm_mul, norm_pow, hznorm]

/-- The maximum modulus of `coeffMajorant f` on `|z| = t` equals `coeffMajorant f t` (`0 ≤ t < 1`).
-/
theorem diskMaxModulus_coeffMajorant_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    diskMaxModulus (coeffMajorant f) t = (coeffMajorant f (t : ℂ)).re := by
  refine le_antisymm ?_ ?_
  · have hmaj := differentiableOn_coeffMajorant hf
    have hs : ContinuousOn (coeffMajorant f) (Metric.sphere (0 : ℂ) t) :=
      hmaj.continuousOn.mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball ht1))
    refine (Complex.circleMaxNorm_le_iff ht0 hs).mpr fun z hz ↦ ?_
    have hznorm : ‖z‖ = t := mem_sphere_zero_iff_norm.mp hz
    have hzball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hznorm ▸ ht1)
    have hsum := hasSum_coeffMajorant_on_ball hf hzball
    rw [← hsum.tsum_eq, re_coeffMajorant_ofReal]
    refine (norm_tsum_le_tsum_norm hsum.summable.norm).trans_eq ?_
    congr 1 with k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hznorm]
  · have htmem : (t : ℂ) ∈ Metric.sphere (0 : ℂ) t := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hs : ContinuousOn (coeffMajorant f) (Metric.sphere (0 : ℂ) t) :=
      (differentiableOn_coeffMajorant hf).continuousOn.mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball ht1))
    have hle := Complex.norm_le_circleMaxNorm hs htmem
    rwa [norm_coeffMajorant_ofReal ht0] at hle

/-- The maximum term of `coeffMajorant f` equals `maxTerm f t`. -/
@[simp]
theorem maxTerm_coeffMajorant_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (t : ℝ) :
    maxTerm (coeffMajorant f) t = maxTerm f t := by
  simp only [maxTerm_def, taylorCoeffAtZero_coeffMajorant hf, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

/-- Normalized growth coefficient `A(t)` is invariant under replacing `f` by `coeffMajorant f`. -/
@[simp]
theorem normGrowthCoeff_coeffMajorant_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (t : ℝ) :
    normGrowthCoeff (coeffMajorant f) t = normGrowthCoeff f t := by
  simp [normGrowthCoeff_def, maxTerm_coeffMajorant_eq hf]

/-- For an unbounded holomorphic function `f` on `Metric.ball (0 : ℂ) 1`, its majorant
`coeffMajorant f` tends to `+∞` along `𝓝[<] 1`. -/
theorem tendsto_coeffMajorant_atTop {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    Tendsto (fun t : ℝ ↦ (coeffMajorant f (t : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop := by
  have hM := tendsto_diskMaxModulus_of_not_bddAbove hf hub
  refine tendsto_atTop_mono' _ ?_ hM
  filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht0, ht1⟩
  exact diskMaxModulus_le_coeffMajorant hf ht0 ht1

/-- An unbounded holomorphic function on `Metric.ball (0 : ℂ) 1` cannot be a polynomial, so it has
at least two nonzero Taylor coefficients at `0` (in fact infinitely many). -/
theorem exists_two_ne_zero_taylorCoeffAtZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    ∃ j k : ℕ, j ≠ k ∧ taylorCoeffAtZero f j ≠ 0 ∧ taylorCoeffAtZero f k ≠ 0 := by
  have hinf : Set.Infinite {k : ℕ | taylorCoeffAtZero f k ≠ 0} := by
    by_contra hfin
    obtain ⟨N, hN⟩ := (Set.not_infinite.mp hfin).bddAbove
    have hbdd : BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1) := by
      refine ⟨∑ k ∈ Finset.range (N + 1), ‖taylorCoeffAtZero f k‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hs := hasSum_taylorCoeffAtZero_mul_pow hf hz
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hfinite : f z = ∑ k ∈ Finset.range (N + 1), taylorCoeffAtZero f k * z ^ k := by
        rw [← hs.tsum_eq]
        refine tsum_eq_sum fun k hk ↦ ?_
        have hkgt : N < k := by
          rw [Finset.mem_range, not_lt] at hk
          omega
        have hzero : taylorCoeffAtZero f k = 0 := by
          by_contra hne
          exact absurd (hN hne) (not_le_of_gt hkgt)
        simp [hzero]
      dsimp only
      rw [hfinite]
      calc ‖∑ k ∈ Finset.range (N + 1), taylorCoeffAtZero f k * z ^ k‖
          ≤ ∑ k ∈ Finset.range (N + 1), ‖taylorCoeffAtZero f k * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1), ‖taylorCoeffAtZero f k‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_pow]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg z) hz_lt.le)
    exact hub hbdd
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq 2
  rcases Finset.card_eq_two.mp hs_card with ⟨j, k, hjk, rfl⟩
  exact ⟨j, k, hjk, hs_sub (by simp), hs_sub (by simp)⟩

/-- For any holomorphic function `f` on `Metric.ball (0 : ℂ) 1` with at least one nonzero Taylor
coefficient, `normGrowthCoeff f t → +∞` as `t ↑ 1`. -/
theorem tendsto_normGrowthCoeff_atTop {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0) :
    Tendsto (normGrowthCoeff f) (𝓝[<] (1 : ℝ)) atTop := by
  obtain ⟨k, hk⟩ := hne
  have hc_pos : 0 < ‖taylorCoeffAtZero f k‖ := norm_pos_iff.mpr hk
  have hlim_sub : Tendsto (fun t : ℝ ↦ (‖taylorCoeffAtZero f k‖ * t ^ k) / (1 - t))
      (𝓝[<] (1 : ℝ)) atTop := by
    have hnum : Tendsto (fun t : ℝ ↦ ‖taylorCoeffAtZero f k‖ * t ^ k) (𝓝[<] (1 : ℝ))
        (𝓝 (‖taylorCoeffAtZero f k‖)) := by
      have hc : Tendsto (fun t : ℝ ↦ ‖taylorCoeffAtZero f k‖ * t ^ k) (𝓝 (1 : ℝ))
          (𝓝 (‖taylorCoeffAtZero f k‖ * (1 : ℝ) ^ k)) :=
        (continuous_const.mul (continuous_id.pow k)).tendsto 1
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht
    exact Tendsto.pos_mul_atTop hc_pos hnum (tendsto_inv_nhdsGT_zero.comp hden)
  refine tendsto_atTop_mono' _ ?_ hlim_sub
  filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht0, ht1⟩
  rw [normGrowthCoeff_def]
  exact div_le_div_of_nonneg_right (norm_taylorCoeffAtZero_mul_pow_le_maxTerm hf ht0 ht1 k)
    (sub_pos.mpr ht1).le

/-- Definition `def:admissible`: a continuous nondecreasing function `L : [y₀, ∞) → [1, ∞)` with
`y₀ > 1`, `∫_{y₀}^∞ (y * L y)⁻¹ dy < ∞`, and `L (2 * y * L y) ≤ K * L y` for `y ≥ y₀`. -/
structure IsAdmissibleAux (L : ℝ → ℝ) (y₀ K : ℝ) : Prop where
  /-- Threshold exceeds `1`. -/
  one_lt_y₀ : 1 < y₀
  /-- Multiplier satisfies `K ≥ 1`. -/
  one_le_K : 1 ≤ K
  /-- Continuity of `L` on `[y₀, ∞)`. -/
  continuousOn_L : ContinuousOn L (Set.Ici y₀)
  /-- Monotonicity of `L` on `[y₀, ∞)`. -/
  monotoneOn_L : MonotoneOn L (Set.Ici y₀)
  /-- Lower bound `1 ≤ L y` for `y ≥ y₀`. -/
  one_le_L : ∀ ⦃y : ℝ⦄, y₀ ≤ y → 1 ≤ L y
  /-- Integrability of `(y * L y)⁻¹` on `(y₀, ∞)` (`eq:L_integral`). -/
  integrableOn_inv : IntegrableOn (fun y : ℝ ↦ (y * L y)⁻¹) (Set.Ioi y₀)
  /-- Self-composition growth bound `L (2 * y * L y) ≤ K * L y` for `y ≥ y₀` (`eq:L_composition`).
  -/
  composition_le : ∀ ⦃y : ℝ⦄, y₀ ≤ y → L (2 * y * L y) ≤ K * L y

end Papers.arxiv_2609_28814
