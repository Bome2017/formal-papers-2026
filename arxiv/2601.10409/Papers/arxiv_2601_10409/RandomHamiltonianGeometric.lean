module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2601_10409.RandomHamiltonianSetup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Geometric Lattice-Packing Tail Bounds for Random Hamiltonians

This module formalizes the Euclidean ball volume bounds and geometric torus-density tail bounds of
Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence time in closed quantum systems"*
(`arXiv:2601.10409v3`, `PRL_supplement.tex:239-303, 474-502`):

1. **Euclidean ball volume bounds (`PRL_supplement.tex:295`)**: Gaussian-integral proof that
   `vol(B(0, √d)) ≤ (√(2πe))^d < 5^d`, together with radius scaling `volume_ball_mul_sqrt_dim_le`.
2. **Geometric probability bound for uniform superpositions (Proposition S5,
   , `PRL_supplement.tex:239-303`,  at `241-243`)**:
   projective-distance and nearest-lattice inequalities, exact double-sum trace-distance identity,
   `piFinSuccAbove` slice conditioning, and `prop_geometric_bound` (`≤ (80 * ε) ^ (d - 1)`).
3. **Geometric tail bound for low-effective-dimension states (Proposition S8,
   , `PRL_supplement.tex:474-502`)**: dimension reduction from `d` to
   `d - 1` proving `prop_eta_bound` and `prop_permuted_eta_bound` (`≤ (160 * ε) ^ (d - 2)`).

## Main declarations

* `volume_ball_sqrt_dim_le`, `volume_ball_sqrt_dim_lt_five_pow`, `volume_ball_mul_sqrt_dim_le`.
* `projEuclideanDist_sq_uniform_eq_iInf_sin_sq`, `two_div_dim_mul_sum_sin_sq_le_pureTraceDist_sq`,
  `sum_two_mul_sin_sq_ge_nearest_lattice`, `prop_geometric_bound`.
* `prop_eta_bound`, `prop_permuted_eta_bound`.

## Source correspondence

* `PRL_supplement.tex:295` ↔ `volume_ball_sqrt_dim_le`, `volume_ball_sqrt_dim_lt_five_pow`,
  `volume_ball_mul_sqrt_dim_le`.
* `PRL_supplement.tex:239-303` ( at `241-243`, Jordan bound at `273`) ↔
  `projEuclideanDist_sq_uniform_eq_iInf_sin_sq`, `two_div_dim_mul_sum_sin_sq_le_pureTraceDist_sq`,
  `sum_two_mul_sin_sq_ge_nearest_lattice`, `prop_geometric_bound`.
*  (`PRL_supplement.tex:474-502`) ↔
  `prop_eta_bound`, `prop_permuted_eta_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### 1. Euclidean Ball Volume Bounds (`PRL_supplement.tex:295`) -/

section BallVolumeBounds

/-- Gaussian-integral upper bound on the volume of the Euclidean ball of radius `√d` in `ℝ^d`
(`PRL_supplement.tex:295`): `vol(B(0, √d)) ≤ (√(2πe))^d`. -/
theorem volume_ball_sqrt_dim_le (d : ℕ) :
    (MeasureTheory.volume
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d))).toReal ≤
      (Real.sqrt (2 * Real.pi * Real.exp 1)) ^ d := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (Real.sqrt d)
  let S : Set (Fin d → ℝ) := (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' B
  have hS_meas : MeasurableSet S :=
    measurableSet_ball.preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have hvol_eq : MeasureTheory.volume S = MeasureTheory.volume B :=
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage measurableSet_ball.nullMeasurableSet
  have hS_lt_top : MeasureTheory.volume S < ⊤ := hvol_eq.trans_lt MeasureTheory.measure_ball_lt_top
  let g : (Fin d → ℝ) → ℝ := fun x ↦ ∏ k : Fin d, Real.exp (-(1 / 2 : ℝ) * (x k) ^ 2)
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume :=
    MeasureTheory.Integrable.fintype_prod fun _ ↦
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hind_int : MeasureTheory.Integrable
      (S.indicator fun _ : Fin d → ℝ ↦ Real.exp (-(d : ℝ) / 2)) MeasureTheory.volume :=
    (MeasureTheory.integrableOn_const (hs := hS_lt_top.ne)).integrable_indicator hS_meas
  have hpt : ∀ x : Fin d → ℝ, S.indicator (fun _ ↦ Real.exp (-(d : ℝ) / 2)) x ≤ g x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hlt : ‖WithLp.toLp 2 x‖ < Real.sqrt d := by simpa [S, B] using hx
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq
      have hsum_le : ∑ k : Fin d, (x k) ^ 2 ≤ (d : ℝ) := by
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      have hexp_le := Real.exp_le_exp.mpr (by linarith : -(d : ℝ) / 2 ≤
        -(1 / 2 : ℝ) * ∑ k : Fin d, (x k) ^ 2)
      rwa [Finset.mul_sum, Real.exp_sum] at hexp_le
    · rw [Set.indicator_of_notMem hx]; exact Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hint_le := MeasureTheory.integral_mono hind_int hg_int hpt
  rw [MeasureTheory.integral_indicator hS_meas, MeasureTheory.setIntegral_const,
    MeasureTheory.measureReal_def, hvol_eq, smul_eq_mul] at hint_le
  have hg_val : ∫ x : Fin d → ℝ, g x = (Real.sqrt (2 * Real.pi)) ^ d := by
    dsimp [g]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_pow
      (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)),
      Fintype.card_fin, integral_gaussian (1 / 2 : ℝ)]
    congr 2; ring
  rw [hg_val] at hint_le
  have h1 := mul_le_mul_of_nonneg_right hint_le (Real.exp_pos ((d : ℝ) / 2)).le
  rw [mul_assoc, ← Real.exp_add, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.exp_zero,
    mul_one] at h1
  have hexp_pow : Real.exp ((d : ℝ) / 2) = (Real.sqrt (Real.exp 1)) ^ d := by
    have hsq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq (Real.exp_pos (1 / 2 : ℝ)).le]; congr 1; rw [sq, ← Real.exp_add]; norm_num
    rw [hsq, ← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_pow, ← mul_pow, ← Real.sqrt_mul (by positivity)] at h1
  simpa [B, mul_assoc] using h1

/-- Strict numerical ball-volume bound `vol(B(0, √d)) < 5^d` for `1 ≤ d`
(`PRL_supplement.tex:295`). -/
theorem volume_ball_sqrt_dim_lt_five_pow {d : ℕ} (hd : 1 ≤ d) :
    (MeasureTheory.volume
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d))).toReal < (5 : ℝ) ^ d := by
  have hbase : Real.sqrt (2 * Real.pi * Real.exp 1) < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [Real.pi_lt_d2, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1])
  exact (volume_ball_sqrt_dim_le d).trans_lt
    (pow_lt_pow_left₀ hbase (Real.sqrt_nonneg _) (by omega))

/-- Scaled ball-volume upper bound in `EuclideanSpace ℝ (Fin d)`: for `1 ≤ d` and `0 ≤ s`,
`vol(B(c, s * √d)) ≤ (s * √(2πe))^d`. -/
theorem volume_ball_mul_sqrt_dim_le {d : ℕ} (hd : 1 ≤ d) (c : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 ≤ s) :
    (MeasureTheory.volume (Metric.ball c (s * Real.sqrt d))).toReal ≤
      (s * Real.sqrt (2 * Real.pi * Real.exp 1)) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hscale : MeasureTheory.volume (Metric.ball c (s * Real.sqrt d)) =
      (ENNReal.ofReal s) ^ d *
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d)) := by
    rw [EuclideanSpace.volume_ball (Fin d) c (s * Real.sqrt d),
      EuclideanSpace.volume_ball (Fin d) 0 (Real.sqrt d), Fintype.card_fin,
      ENNReal.ofReal_mul hs, mul_pow, mul_assoc]
  rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs, mul_pow]
  exact mul_le_mul_of_nonneg_left (volume_ball_sqrt_dim_le d) (pow_nonneg hs d)

end BallVolumeBounds

/-! ### 2. Geometric Probability Bound — Proposition S5
(, `PRL_supplement.tex:239-303`) -/

section GeometricBound

private lemma one_sub_cos_eq_two_sin_sq (u : ℝ) :
    1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
  nth_rw 1 [show u = 2 * (u / 2) by ring]
  rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq (u / 2)]

private lemma exp_neg_I_arg_mul (z : ℂ) :
    Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * z = (‖z‖ : ℂ) := by
  conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← mul_assoc, mul_comm (Complex.exp _) (‖z‖ : ℂ), mul_assoc, ← Complex.exp_add,
    show -Complex.I * (Complex.arg z : ℂ) + (Complex.arg z : ℂ) * Complex.I = 0 by ring,
    Complex.exp_zero, mul_one]

private lemma one_sub_re_exp_mul_inner_uniform {d : ℕ} (hd : 1 ≤ d) (lam : Fin d → ℝ)
    (t φ : ℝ) :
    1 - (Complex.exp (-Complex.I * (φ : ℂ)) *
        ⟪uniformSuperpositionVec d, eigenEvolveVec lam t (uniformSuperpositionVec d)⟫_ℂ).re =
      (2 / (d : ℝ)) * ∑ k : Fin d, Real.sin ((lam k * t + φ) / 2) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [inner_eigenEvolveVec, Finset.mul_sum, Complex.re_sum]
  have hterm : ∀ k : Fin d,
      (Complex.exp (-Complex.I * (φ : ℂ)) *
        ((‖uniformSuperpositionVec d k‖ ^ 2 : ℂ) *
          Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)))).re =
        (1 / (d : ℝ)) * Real.cos (lam k * t + φ) := fun k ↦ by
    rw [← Complex.ofReal_pow, norm_uniformSuperpositionVec_apply_sq hd]
    have hexp : Complex.exp (-Complex.I * (φ : ℂ)) *
        (((1 / (d : ℝ) : ℝ) : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * Complex.exp ((-(lam k * t + φ) : ℝ) * Complex.I) := by
      rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp_rw [hterm, ← Finset.mul_sum]
  have hones : (1 : ℝ) = (1 / (d : ℝ)) * ∑ _k : Fin d, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_div_mul_cancel hd_pos.ne']
  nth_rw 1 [hones]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [one_sub_cos_eq_two_sin_sq, ← Finset.mul_sum]; ring

/-- Projective-distance identity for the uniform superposition state in dimension `1 ≤ d`
(`PRL_supplement.tex:239-303`):
`(1 / 2) * projEuclideanDist ψ₀ ψ_t ^ 2 = ⨅ φ, (2 / d) * ∑_k sin²((λ_k t + φ) / 2)`. -/
theorem projEuclideanDist_sq_uniform_eq_iInf_sin_sq {d : ℕ} (hd : 1 ≤ d)
    (lam : Fin d → ℝ) (t : ℝ) :
    (1 / 2 : ℝ) * projEuclideanDist (uniformSuperpositionVec d)
        (eigenEvolveVec lam t (uniformSuperpositionVec d)) ^ 2 =
      ⨅ φ : ℝ, (2 / (d : ℝ)) * ∑ k : Fin d, Real.sin ((lam k * t + φ) / 2) ^ 2 := by
  let ψ₀ := uniformSuperpositionVec d
  let ψt := eigenEvolveVec lam t ψ₀
  have hψ₀ : IsPureStateVec ψ₀ := isPureStateVec_uniformSuperpositionVec hd
  have hψt : IsPureStateVec ψt := isPureStateVec_eigenEvolveVec hψ₀
  have hcs : ‖⟪ψ₀, ψt⟫_ℂ‖ ≤ 1 := by
    simpa [hψ₀.norm_eq_one, hψt.norm_eq_one] using norm_inner_le_norm ψ₀ ψt
  have hlhs : (1 / 2 : ℝ) * projEuclideanDist ψ₀ ψt ^ 2 = 1 - ‖⟪ψ₀, ψt⟫_ℂ‖ := by
    rw [projEuclideanDist_eq_sqrt hψ₀ hψt, Real.sq_sqrt (by linarith)]; ring
  rw [hlhs]
  apply le_antisymm
  · refine le_ciInf fun φ ↦ ?_
    rw [← one_sub_re_exp_mul_inner_uniform hd lam t φ]
    have hnorm_exp : ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    linarith [(Complex.re_le_norm (Complex.exp (-Complex.I * (φ : ℂ)) * ⟪ψ₀, ψt⟫_ℂ)).trans_eq
      (by rw [norm_mul, hnorm_exp, one_mul])]
  · have hbdd : BddBelow (Set.range fun φ : ℝ ↦
        (2 / (d : ℝ)) * ∑ k : Fin d, Real.sin ((lam k * t + φ) / 2) ^ 2) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
    refine (ciInf_le hbdd (Complex.arg ⟪ψ₀, ψt⟫_ℂ)).trans_eq ?_
    rw [← one_sub_re_exp_mul_inner_uniform hd lam t (Complex.arg ⟪ψ₀, ψt⟫_ℂ),
      exp_neg_I_arg_mul, Complex.ofReal_re]

/-- Projective-distance trace inequality for the uniform superposition state in dimension `1 ≤ d`
(`PRL_supplement.tex:239-303`): `⨅ φ, (2 / d) * ∑_k sin²((λ_k t + φ) / 2) ≤
  pureTraceDist ψ₀ ψ_t ^ 2`. -/
theorem two_div_dim_mul_sum_sin_sq_le_pureTraceDist_sq {d : ℕ} (hd : 1 ≤ d)
    (lam : Fin d → ℝ) (t : ℝ) :
    (⨅ φ : ℝ, (2 / (d : ℝ)) * ∑ k : Fin d, Real.sin ((lam k * t + φ) / 2) ^ 2) ≤
      pureTraceDist (uniformSuperpositionVec d)
        (eigenEvolveVec lam t (uniformSuperpositionVec d)) ^ 2 := by
  let ψ₀ := uniformSuperpositionVec d
  let ψt := eigenEvolveVec lam t ψ₀
  have hψ₀ : IsPureStateVec ψ₀ := isPureStateVec_uniformSuperpositionVec hd
  rw [← projEuclideanDist_sq_uniform_eq_iInf_sin_sq hd lam t]
  have hle := one_div_sqrt_two_mul_projEuclideanDist_le_pureTraceDist hψ₀
    (isPureStateVec_eigenEvolveVec (lam := lam) (t := t) hψ₀)
  have hproj_nn : 0 ≤ projEuclideanDist ψ₀ ψt := by
    rw [projEuclideanDist_def]; exact Real.iInf_nonneg fun _ ↦ norm_nonneg _
  have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) hproj_nn) hle 2
  rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

private noncomputable def nearestInt (r : ℝ) : ℤ := ⌊r / (2 * Real.pi) + 1 / 2⌋

private lemma abs_sub_two_pi_mul_nearestInt_le (r : ℝ) :
    |r - 2 * Real.pi * (nearestInt r : ℝ)| ≤ Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlo : (nearestInt r : ℝ) ≤ r / (2 * Real.pi) + 1 / 2 := Int.floor_le _
  have hhi : r / (2 * Real.pi) + 1 / 2 < (nearestInt r : ℝ) + 1 := Int.lt_floor_add_one _
  have hid : (r / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = r + Real.pi := by
    field_simp [h2pi.ne']
  have h1 := (mul_le_mul_of_nonneg_right hlo h2pi.le).trans_eq hid
  have h2 := hid.symm.trans_lt (mul_lt_mul_of_pos_right hhi h2pi)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Jordan's inequality on the torus (, `PRL_supplement.tex:273`): for
every `y : Fin d → ℝ`, choosing the nearest `(2πℤ)^d` lattice point `2π n` satisfies
`|y_k - 2π n_k| ≤ π` and `(2 / π²) * ∑_k (y_k - 2π n_k)² ≤ ∑_k 2 sin²(y_k / 2)`. -/
theorem sum_two_mul_sin_sq_ge_nearest_lattice {d : ℕ} (y : Fin d → ℝ) :
    ∃ n : Fin d → ℤ,
      (∀ k : Fin d, |y k - 2 * Real.pi * (n k : ℝ)| ≤ Real.pi) ∧
      (2 / Real.pi ^ 2) * ∑ k : Fin d, (y k - 2 * Real.pi * (n k : ℝ)) ^ 2 ≤
        ∑ k : Fin d, 2 * Real.sin (y k / 2) ^ 2 := by
  refine ⟨fun k ↦ nearestInt (y k), fun k ↦ abs_sub_two_pi_mul_nearestInt_le (y k), ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  let u := y k - 2 * Real.pi * (nearestInt (y k) : ℝ)
  have hu : |u| ≤ Real.pi := abs_sub_two_pi_mul_nearestInt_le (y k)
  have hcos_per : Real.cos (y k) = Real.cos u := by
    rw [show y k = u + (nearestInt (y k) : ℤ) * (2 * Real.pi) by dsimp [u]; ring,
      Real.cos_add_int_mul_two_pi]
  rw [← one_sub_cos_eq_two_sin_sq (y k), hcos_per]
  linarith [Real.cos_le_one_sub_mul_cos_sq hu]

private lemma isProbabilityMeasure_cond_Icc :
    MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1)) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num]; simp
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

private lemma norm_exp_neg_I_sub_sq (u v t : ℝ) :
    ‖Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ)) -
        Complex.exp (-Complex.I * (v : ℂ) * (t : ℂ))‖ ^ 2 =
      4 * Real.sin (((u - v) * t) / 2) ^ 2 := by
  let a : ℂ := Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ))
  let b : ℂ := Complex.exp (-Complex.I * (v : ℂ) * (t : ℂ))
  have ha_conj : starRingEnd ℂ a = Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) := by
    dsimp [a]; rw [← Complex.exp_conj]; simp
  have hb_conj : starRingEnd ℂ b = Complex.exp (Complex.I * (v : ℂ) * (t : ℂ)) := by
    dsimp [b]; rw [← Complex.exp_conj]; simp
  have haa : a * star a = 1 := by
    rw [RCLike.star_def,
      ha_conj]; dsimp [a]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hbb : b * star b = 1 := by
    rw [RCLike.star_def,
      hb_conj]; dsimp [b]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hab : a * star b = Complex.exp (((-(u - v) * t : ℝ) : ℂ) * Complex.I) := by
    rw [RCLike.star_def, hb_conj]; dsimp [a]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hba_re : (b * star a).re = (a * star b).re := by
    rw [← Complex.conj_re (a * star b), ← RCLike.star_def, star_mul, star_star, mul_comm]
  have hre : (a * star b).re = Real.cos ((u - v) * t) := by
    rw [hab, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]
  have hnorm : ‖a - b‖ ^ 2 = ((a - b) * star (a - b)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (a - b)),
      ← Complex.mul_conj, ← RCLike.star_def]
  rw [hnorm, star_sub, show (a - b) * (star a - star b) =
      a * star a + b * star b - a * star b - b * star a by ring]
  simp only [Complex.sub_re, Complex.add_re, haa, hbb, Complex.one_re, hba_re, hre]
  rw [show (1 + 1 - Real.cos ((u - v) * t) - Real.cos ((u - v) * t) : ℝ) =
      2 * (1 - Real.cos ((u - v) * t)) by ring, one_sub_cos_eq_two_sin_sq]
  ring

private lemma double_sum_sin_sq_eq_pureTraceDist_sq {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ℝ) (t : ℝ) :
    ∑ j : Fin d, ∑ k : Fin d, 4 * Real.sin (((x k - x j) * t) / 2) ^ 2 =
      2 * (d : ℝ) ^ 2 *
        pureTraceDist (uniformSuperpositionVec d)
          (eigenEvolveVec x t (uniformSuperpositionVec d)) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let ψ₀ := uniformSuperpositionVec d
  let z : Fin d → ℂ := fun k ↦ Complex.exp (-Complex.I * (x k : ℂ) * (t : ℂ))
  have ha_conj : ∀ k : Fin d,
      starRingEnd ℂ (z k) = Complex.exp (Complex.I * (x k : ℂ) * (t : ℂ)) := fun k ↦ by
    dsimp [z]; rw [← Complex.exp_conj]; simp
  have hzz : ∀ k : Fin d, z k * star (z k) = 1 := fun k ↦ by
    rw [RCLike.star_def, ha_conj k]; dsimp [z]; rw [← Complex.exp_add]; ring_nf
    exact Complex.exp_zero
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq w),
      ← Complex.mul_conj, ← RCLike.star_def]
  have hterm : ∀ j k : Fin d,
      4 * Real.sin (((x k - x j) * t) / 2) ^ 2 =
        2 - (z k * star (z j)).re - (z j * star (z k)).re := fun j k ↦ by
    rw [← norm_exp_neg_I_sub_sq (x k) (x j) t]
    change ‖z k - z j‖ ^ 2 = _
    rw [hnorm (z k - z j), star_sub, show (z k - z j) * (star (z k) - star (z j)) =
        z k * star (z k) + z j * star (z j) - z k * star (z j) - z j * star (z k) by ring]
    simp only [Complex.sub_re, Complex.add_re, hzz k, hzz j, Complex.one_re]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsum_re1 : ∑ j : Fin d, ∑ k : Fin d, (z k * star (z j)).re = ‖∑ k : Fin d, z k‖ ^ 2 := by
    rw [hnorm (∑ k : Fin d, z k), star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  have hsum_re2 : ∑ j : Fin d, ∑ k : Fin d, (z j * star (z k)).re = ‖∑ k : Fin d, z k‖ ^ 2 := by
    rw [Finset.sum_comm]; exact hsum_re1
  rw [hsum_re1, hsum_re2,
    pureTraceDist_sq_eigenEvolveVec (isPureStateVec_uniformSuperpositionVec hd) t]
  have hinner : ∑ k : Fin d, (‖ψ₀ k‖ ^ 2 : ℂ) * z k =
      ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ k : Fin d, z k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_pow, norm_uniformSuperpositionVec_apply_sq hd]
  rw [show (∑ k : Fin d, (‖ψ₀ k‖ ^ 2 : ℂ) *
      Complex.exp (-Complex.I * (x k : ℂ) * (t : ℂ))) =
      ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ k : Fin d, z k from hinner,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow]
  field_simp [hd_pos.ne']; ring

private lemma exists_succAbove_sum_two_sin_sq_lt {m : ℕ} (x : Fin (m + 1) → ℝ) {t ε : ℝ}
    (hdist : pureTraceDist (uniformSuperpositionVec (m + 1))
      (eigenEvolveVec x t (uniformSuperpositionVec (m + 1))) < ε) :
    ∃ j : Fin (m + 1),
      ∑ i : Fin m, 2 * Real.sin (((x (j.succAbove i) - x j) * t) / 2) ^ 2 <
        ((m + 1 : ℕ) : ℝ) * ε ^ 2 := by
  have hsq : pureTraceDist (uniformSuperpositionVec (m + 1))
      (eigenEvolveVec x t (uniformSuperpositionVec (m + 1))) ^ 2 < ε ^ 2 :=
    pow_lt_pow_left₀ hdist (pureTraceDist_nonneg _ _) (by decide : 2 ≠ 0)
  have hd_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdouble : ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
      4 * Real.sin (((x k - x j) * t) / 2) ^ 2 <
      2 * ((m + 1 : ℕ) : ℝ) ^ 2 * ε ^ 2 := by
    rw [double_sum_sin_sq_eq_pureTraceDist_sq (by omega) x t]
    exact mul_lt_mul_of_pos_left hsq (by positivity)
  have hsum_j : ∀ j : Fin (m + 1),
      ∑ k : Fin (m + 1), 4 * Real.sin (((x k - x j) * t) / 2) ^ 2 =
        ∑ i : Fin m, 4 * Real.sin (((x (j.succAbove i) - x j) * t) / 2) ^ 2 := fun j ↦ by
    rw [Fin.sum_univ_succAbove _ j]
    simp
  simp_rw [hsum_j] at hdouble
  have hrhs : 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * ε ^ 2 =
      ∑ _j : Fin (m + 1), (2 * ((m + 1 : ℕ) : ℝ) * ε ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hrhs] at hdouble
  rcases Finset.exists_lt_of_sum_lt hdouble with ⟨j, _, hj⟩
  refine ⟨j, ?_⟩
  have hj2 : 2 * ∑ i : Fin m, 2 * Real.sin (((x (j.succAbove i) - x j) * t) / 2) ^ 2 <
      2 * (((m + 1 : ℕ) : ℝ) * ε ^ 2) := by
    rw [Finset.mul_sum]
    simpa [mul_assoc, show (2 : ℝ) * (2 * _) = 4 * _ by ring] using hj
  linarith

private noncomputable def sliceBall (m : ℕ) (t R : ℝ) (n : Fin m → ℤ) (s : ℝ) :
    Set (Fin m → ℝ) :=
  (@WithLp.toLp 2 (Fin m → ℝ)) ⁻¹'
    Metric.ball (WithLp.toLp 2 fun i : Fin m ↦ s + 2 * Real.pi * (n i : ℝ) / t) (R / t)

private lemma mem_sliceBall_iff {m : ℕ} {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (n : Fin m → ℤ) (s : ℝ) (w : Fin m → ℝ) :
    w ∈ sliceBall m t R n s ↔
      ∑ i : Fin m, ((w i - s) * t - 2 * Real.pi * (n i : ℝ)) ^ 2 < R ^ 2 := by
  have hRt : 0 < R / t := div_pos hR ht
  simp only [sliceBall, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
  rw [← sq_lt_sq₀ (norm_nonneg _) hRt.le, EuclideanSpace.norm_sq_eq]
  have hnorm_sum : (∑ i : Fin m, ‖(WithLp.toLp 2 w -
      WithLp.toLp 2 fun i : Fin m ↦ s + 2 * Real.pi * (n i : ℝ) / t) i‖ ^ 2) =
      (∑ i : Fin m, ((w i - s) * t - 2 * Real.pi * (n i : ℝ)) ^ 2) / t ^ 2 := by
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change (∑ i : Fin m, (w i - (s + 2 * Real.pi * (n i : ℝ) / t)) ^ 2) = _
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [ht.ne']; ring
  rw [hnorm_sum, div_pow, div_lt_div_iff₀ (sq_pos_of_pos ht) (sq_pos_of_pos ht)]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_right h (sq_nonneg t),
    fun h ↦ mul_lt_mul_of_pos_right h (sq_pos_of_pos ht)⟩

private lemma succAbove_lattice_cover {m : ℕ} {x : Fin (m + 1) → ℝ} {t ε : ℝ} (ht : 0 < t)
    (hx_cube : ∀ k : Fin (m + 1), x k ∈ Set.Icc (-1 : ℝ) 1)
    (hdist : pureTraceDist (uniformSuperpositionVec (m + 1))
      (eigenEvolveVec x t (uniformSuperpositionVec (m + 1))) < ε) :
    let M : ℤ := ⌊t / Real.pi + 1 / 2⌋
    let R : ℝ := (Real.pi / Real.sqrt 2) * Real.sqrt ((m + 1 : ℕ) : ℝ) * ε
    ∃ j : Fin (m + 1), ∃ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-M) M),
      ∑ i : Fin m, ((x (j.succAbove i) - x j) * t - 2 * Real.pi * (n i : ℝ)) ^ 2 < R ^ 2 := by
  intro M R
  rcases exists_succAbove_sum_two_sin_sq_lt x hdist with ⟨j, hj⟩
  rcases sum_two_mul_sin_sq_ge_nearest_lattice (fun i : Fin m ↦ (x (j.succAbove i) - x j) * t)
    with ⟨n, hn_abs, hn_sum⟩
  refine ⟨j, n, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]; intro i
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hy_abs : |(x (j.succAbove i) - x j) * t| ≤ 2 * t := by
      have h1 : |x (j.succAbove i)| ≤ 1 := abs_le.mpr (hx_cube (j.succAbove i))
      have h2 : |x j| ≤ 1 := abs_le.mpr (hx_cube j)
      have hdiff : |x (j.succAbove i) - x j| ≤ 2 := by
        linarith [abs_sub (x (j.succAbove i)) (x j)]
      rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_right hdiff ht.le
    have hn_r : 2 * Real.pi * |(n i : ℝ)| ≤ Real.pi + 2 * t := by
      have htri : |2 * Real.pi * (n i : ℝ)| ≤
          |(x (j.succAbove i) - x j) * t - 2 * Real.pi * (n i : ℝ)| +
            |(x (j.succAbove i) - x j) * t| := by
        simpa [abs_sub_comm] using abs_add_le
          (2 * Real.pi * (n i : ℝ) - (x (j.succAbove i) - x j) * t)
          ((x (j.succAbove i) - x j) * t)
      rw [abs_mul, abs_of_pos h2pi] at htri
      linarith [hn_abs i]
    have hdiv : ((|n i| : ℤ) : ℝ) ≤ t / Real.pi + 1 / 2 := by
      rw [Int.cast_abs]
      have := (le_div_iff₀ h2pi).mpr (by linarith : |(n i : ℝ)| * (2 * Real.pi) ≤ Real.pi + 2 * t)
      linarith [show (Real.pi + 2 * t) / (2 * Real.pi) = t / Real.pi + 1 / 2 by
        field_simp [Real.pi_pos.ne']; ring]
    have hle_M : |n i| ≤ M := Int.le_floor.mpr hdiv
    rw [Finset.mem_Icc]; exact abs_le.mp hle_M
  · have hpi2 : 0 < Real.pi ^ 2 / 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left (hn_sum.trans_lt hj) hpi2
    have hcancel : (Real.pi ^ 2 / 2) * (2 / Real.pi ^ 2) = 1 := by
      field_simp [Real.pi_pos.ne']
    have hlhs : (Real.pi ^ 2 / 2) * ((2 / Real.pi ^ 2) *
        ∑ i : Fin m, ((x (j.succAbove i) - x j) * t - 2 * Real.pi * (n i : ℝ)) ^ 2) =
        ∑ i : Fin m, ((x (j.succAbove i) - x j) * t - 2 * Real.pi * (n i : ℝ)) ^ 2 := by
      rw [← mul_assoc, hcancel, one_mul]
    have hrhs : (Real.pi ^ 2 / 2) * (((m + 1 : ℕ) : ℝ) * ε ^ 2) = R ^ 2 := by
      dsimp [R]
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))]
      ring
    linarith

private lemma two_mul_floor_add_one_div_lt {t : ℝ} (ht : Real.sqrt 2 / 9 < t) :
    let M : ℤ := ⌊t / Real.pi + 1 / 2⌋
    0 ≤ M ∧ (2 * (M : ℝ) + 1) / (2 * t) < 9 / (2 * Real.sqrt 2) := by
  intro M
  have ht_pos : 0 < t := lt_trans (by positivity) ht
  have hM_nn : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
  refine ⟨hM_nn, ?_⟩
  by_cases hM0 : M = 0
  · rw [hM0]; simp only [Int.cast_zero, mul_zero, zero_add]
    have hdiv : 1 / (2 * t) < 1 / (2 * (Real.sqrt 2 / 9)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact hdiv.trans_eq (by ring)
  · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hM_le : (M : ℝ) ≤ t / Real.pi + 1 / 2 := Int.floor_le _
    have ht_pi : Real.pi / 2 ≤ t := by
      have h1 : (1 / 2 : ℝ) * Real.pi ≤ t := (le_div_iff₀ Real.pi_pos).mp (by linarith)
      linarith
    have hinv_t : 1 / t ≤ 2 / Real.pi := by
      have := one_div_le_one_div_of_le (by positivity : 0 < Real.pi / 2) ht_pi
      exact this.trans_eq (by ring)
    have hnum_le : 2 * (M : ℝ) + 1 ≤ 2 * t / Real.pi + 2 := by
      have h1 : 2 * (M : ℝ) + 1 ≤ 2 * (t / Real.pi + 1 / 2) + 1 := by linarith
      rwa [show 2 * (t / Real.pi + 1 / 2) + 1 = 2 * t / Real.pi + 2 by ring] at h1
    have hdiv_le : (2 * (M : ℝ) + 1) / (2 * t) ≤ 1 / Real.pi + 1 / t :=
      (div_le_div_of_nonneg_right hnum_le (by positivity : 0 ≤ 2 * t)).trans_eq
        (by field_simp [ht_pos.ne', Real.pi_pos.ne'])
    have hlt_one : 1 / Real.pi + 1 / t < 1 := by
      have h3 : 3 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr Real.pi_gt_three
      have h13 : 1 / Real.pi + 2 / Real.pi = 3 / Real.pi := by ring
      linarith
    have hs2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h1_lt : 1 < 9 / (2 * Real.sqrt 2) := (one_lt_div (by positivity)).mpr (by linarith)
    linarith

private lemma slice_measure_dim_one {t ε : ℝ} (ht : Real.sqrt 2 / 9 < t) (hε0 : 0 < ε) (s : ℝ) :
    let M : ℤ := ⌊t / Real.pi + 1 / 2⌋
    let Box : Finset (Fin 1 → ℤ) := Fintype.piFinset fun _ : Fin 1 ↦ Finset.Icc (-M) M
    let R : ℝ := (Real.pi / Real.sqrt 2) * Real.sqrt ((1 + 1 : ℕ) : ℝ) * ε
    (uniformCubeMeasure 1).real (⋃ n ∈ Box, sliceBall 1 t R n s) ≤ 40 * ε := by
  intro M Box R
  have ht_pos : 0 < t := lt_trans (by positivity) ht
  obtain ⟨hM_nn, hM_lt⟩ := two_mul_floor_add_one_div_lt ht
  have hR_eq : R = Real.pi * ε := by dsimp [R]; norm_num
  have hsingle : ∀ n : Fin 1 → ℤ,
      (uniformCubeMeasure 1).real (sliceBall 1 t R n s) ≤ Real.pi * ε / t := fun n ↦ by
    let c0 : ℝ := s + 2 * Real.pi * (n 0 : ℝ) / t
    let r : ℝ := Real.pi * ε / t
    have hball_eq : sliceBall 1 t R n s =
        Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (c0 - r) (c0 + r)) := by
      ext w
      simp only [sliceBall, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_univ_pi,
        Fin.forall_fin_one]
      have hnorm : ‖WithLp.toLp 2 w -
          WithLp.toLp 2 (fun i : Fin 1 ↦ s + 2 * Real.pi * (n i : ℝ) / t)‖ = |w 0 - c0| := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (abs_nonneg _),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [c0, Real.norm_eq_abs, sq_abs]
      rw [hnorm, hR_eq]; change |w 0 - c0| < r ↔ _
      rw [abs_sub_lt_iff, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith,
        by linarith⟩
    have hvol : MeasureTheory.volume (sliceBall 1 t R n s) = ENNReal.ofReal (2 * r) := by
      rw [hball_eq, MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Ioo]
      congr 1; ring
    have hle := uniformCubeMeasure_real_le (hvol ▸ ENNReal.ofReal_ne_top :
      MeasureTheory.volume (sliceBall 1 t R n s) ≠ ⊤)
    rw [MeasureTheory.measureReal_def (μ := MeasureTheory.volume), hvol,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] at hle
    exact hle.trans_eq (by dsimp [r]; ring)
  have hsum := (MeasureTheory.measureReal_biUnion_finset_le Box _).trans
    ((Finset.sum_le_sum fun n _ ↦ hsingle n).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hcard : (Box.card : ℝ) = 2 * (M : ℝ) + 1 := by
    dsimp [Box]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one, Int.card_Icc]
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega : 0 ≤ M + 1 - -M)]
    push_cast; ring
  rw [hcard] at hsum
  have hbound : (2 * (M : ℝ) + 1) * (Real.pi * ε / t) =
      ((2 * (M : ℝ) + 1) / (2 * t)) * (2 * Real.pi) * ε := by ring
  have hstep : ((2 * (M : ℝ) + 1) / (2 * t)) * (2 * Real.pi) * ε ≤
      (9 / (2 * Real.sqrt 2)) * (2 * Real.pi) * ε :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM_lt.le (by positivity)) hε0.le
  have hs2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hconst : (9 / (2 * Real.sqrt 2)) * (2 * Real.pi) ≤ 40 := by
    rw [show (9 / (2 * Real.sqrt 2)) * (2 * Real.pi) = 9 * Real.pi / Real.sqrt 2 by ring,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  exact hsum.trans (hbound.le.trans (hstep.trans (mul_le_mul_of_nonneg_right hconst hε0.le)))

private lemma slice_measure_dim_ge_two {m : ℕ} (hm : 2 ≤ m) {t ε : ℝ}
    (ht : Real.sqrt 2 / 9 < t) (hε0 : 0 < ε) (s : ℝ) :
    let M : ℤ := ⌊t / Real.pi + 1 / 2⌋
    let Box : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-M) M
    let R : ℝ := (Real.pi / Real.sqrt 2) * Real.sqrt ((m + 1 : ℕ) : ℝ) * ε
    ((m + 1 : ℕ) : ℝ) * (uniformCubeMeasure m).real (⋃ n ∈ Box, sliceBall m t R n s) ≤
      (80 * ε) ^ m := by
  intro M Box R
  have ht_pos : 0 < t := lt_trans (by positivity) ht
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hM_nn, hM_lt⟩ := two_mul_floor_add_one_div_lt ht
  let sRad : ℝ := (Real.pi * Real.sqrt 3 / (2 * t)) * ε
  have hsRad_nn : 0 ≤ sRad := by positivity
  have hR_le : R / t ≤ sRad * Real.sqrt m := by
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
      push_cast; linarith [show (2 : ℝ) ≤ m from Nat.ofNat_le_cast.mpr hm]
    have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (Real.sqrt 3 / Real.sqrt 2) * Real.sqrt m := by
      have h1 := Real.sqrt_le_sqrt hm_le
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_div (by norm_num)] at h1
      exact h1
    dsimp [R, sRad]
    calc (Real.pi / Real.sqrt 2) * Real.sqrt ((m + 1 : ℕ) : ℝ) * ε / t
        ≤ (Real.pi / Real.sqrt 2) * ((Real.sqrt 3 / Real.sqrt 2) * Real.sqrt m) * ε / t := by
          gcongr
      _ = (Real.pi * Real.sqrt 3 / (Real.sqrt 2 * Real.sqrt 2) / t * ε) * Real.sqrt m := by ring
      _ = ((Real.pi * Real.sqrt 3 / (2 * t)) * ε) * Real.sqrt m := by
          rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hsingle : ∀ n : Fin m → ℤ,
      (uniformCubeMeasure m).real (sliceBall m t R n s) ≤
        ((Real.pi * Real.sqrt 3 / (4 * t)) * Real.sqrt (2 * Real.pi * Real.exp 1) * ε) ^ m := by
    intro n
    let c : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun i : Fin m ↦ s + 2 * Real.pi * (n i : ℝ) / t
    let bigB : Set (Fin m → ℝ) :=
      (@WithLp.toLp 2 (Fin m → ℝ)) ⁻¹' Metric.ball c (sRad * Real.sqrt m)
    have hsub : sliceBall m t R n s ⊆ bigB :=
      Set.preimage_mono (Metric.ball_subset_ball hR_le)
    have hvol_big : MeasureTheory.volume bigB =
        MeasureTheory.volume (Metric.ball c (sRad * Real.sqrt m)) :=
      (PiLp.volume_preserving_toLp (Fin m)).measure_preimage measurableSet_ball.nullMeasurableSet
    have hvol_ne_top : MeasureTheory.volume bigB ≠ ⊤ :=
      hvol_big ▸ MeasureTheory.measure_ball_lt_top.ne
    have h1 := (MeasureTheory.measureReal_mono hsub
      (MeasureTheory.measure_ne_top (uniformCubeMeasure m) _)).trans
      (uniformCubeMeasure_real_le hvol_ne_top)
    rw [MeasureTheory.measureReal_def (μ := MeasureTheory.volume), hvol_big] at h1
    have h2 := volume_ball_mul_sqrt_dim_le hm1 c hsRad_nn
    exact h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans_eq
      (by rw [← div_pow]; dsimp [sRad]; congr 1; ring))
  have hslice_le : (uniformCubeMeasure m).real (⋃ n ∈ Box, sliceBall m t R n s) ≤
      (Box.card : ℝ) *
        ((Real.pi * Real.sqrt 3 / (4 * t)) * Real.sqrt (2 * Real.pi * Real.exp 1) * ε) ^ m :=
    (MeasureTheory.measureReal_biUnion_finset_le Box _).trans
      ((Finset.sum_le_sum fun n _ ↦ hsingle n).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hcard : (Box.card : ℝ) = (2 * (M : ℝ) + 1) ^ m := by
    dsimp [Box]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    rw [Nat.cast_pow, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega : 0 ≤ M + 1 - -M)]
    push_cast; ring
  rw [hcard] at hslice_le
  have hm_pow : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hmul_le : ((m + 1 : ℕ) : ℝ) *
      (uniformCubeMeasure m).real (⋃ n ∈ Box, sliceBall m t R n s) ≤
      ((2 : ℝ) * ((2 * (M : ℝ) + 1) / (2 * t)) * (Real.pi * Real.sqrt 3 / 2) *
        Real.sqrt (2 * Real.pi * Real.exp 1) * ε) ^ m := by
    have h0 := mul_le_mul_of_nonneg_left hslice_le (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))
    refine h0.trans ((mul_le_mul_of_nonneg_right hm_pow (by positivity)).trans_eq ?_)
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hstep_base : (2 : ℝ) * ((2 * (M : ℝ) + 1) / (2 * t)) * (Real.pi * Real.sqrt 3 / 2) *
      Real.sqrt (2 * Real.pi * Real.exp 1) * ε ≤
      ((9 * Real.sqrt 3 / (2 * Real.sqrt 2)) * Real.pi *
        Real.sqrt (2 * Real.pi * Real.exp 1)) * ε := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM_lt.le (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ (Real.pi * Real.sqrt 3 / 2) * Real.sqrt (2 * Real.pi * Real.exp 1)))
      hε0.le
    have hcancel : (2 : ℝ) * (9 / (2 * Real.sqrt 2)) = 9 / Real.sqrt 2 := by
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
    calc (2 : ℝ) * ((2 * (M : ℝ) + 1) / (2 * t)) * (Real.pi * Real.sqrt 3 / 2) *
          Real.sqrt (2 * Real.pi * Real.exp 1) * ε
        = (2 : ℝ) * ((2 * (M : ℝ) + 1) / (2 * t)) *
            ((Real.pi * Real.sqrt 3 / 2) * Real.sqrt (2 * Real.pi * Real.exp 1)) * ε := by ring
      _ ≤ (2 : ℝ) * (9 / (2 * Real.sqrt 2)) *
            ((Real.pi * Real.sqrt 3 / 2) * Real.sqrt (2 * Real.pi * Real.exp 1)) * ε := h1
      _ = ((9 * Real.sqrt 3 / (2 * Real.sqrt 2)) * Real.pi *
            Real.sqrt (2 * Real.pi * Real.exp 1)) * ε := by
          rw [hcancel]; ring
  have hconst_lt : (9 * Real.sqrt 3 / (2 * Real.sqrt 2)) * Real.pi *
      Real.sqrt (2 * Real.pi * Real.exp 1) < 80 := by
    have hsq : ((9 * Real.sqrt 3 / (2 * Real.sqrt 2)) * Real.pi *
        Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 < (80 : ℝ) ^ 2 := by
      have hsq_eq : ((9 * Real.sqrt 3 / (2 * Real.sqrt 2)) * Real.pi *
          Real.sqrt (2 * Real.pi * Real.exp 1)) ^ 2 =
          (243 / 4 : ℝ) * Real.pi ^ 3 * Real.exp 1 := by
        rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * Real.exp 1)]
        ring
      rw [hsq_eq]
      have hpi3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 3 ≠ 0)
      have hexp := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]
    nlinarith [show 0 ≤ (9 * Real.sqrt 3 / (2 * Real.sqrt 2)) * Real.pi *
      Real.sqrt (2 * Real.pi * Real.exp 1) by positivity]
  exact hmul_le.trans (pow_le_pow_left₀ (by positivity)
    (hstep_base.trans (mul_le_mul_of_nonneg_right hconst_lt.le hε0.le)) m)

/-- (, `PRL_supplement.tex:239-303`, display
 at `241-243`): for `1 ≤ d`, `IsUniformEigenvalues P lam`, `√2 / 9 < t`, and
`0 < ε`, `P.real {d_tr(ψ₀, ψ_t) < ε} ≤ (80 * ε) ^ (d - 1)`. -/
theorem prop_geometric_bound {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {t ε : ℝ} (ht : Real.sqrt 2 / 9 < t) (hε0 : 0 < ε) :
    P.real {ω : Ω |
      pureTraceDist (uniformSuperpositionVec d)
        (eigenEvolveVec (lam ω) t (uniformSuperpositionVec d)) < ε} ≤
      (80 * ε) ^ (d - 1) := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  by_cases hd1 : d = 1
  · subst hd1; simp [MeasureTheory.measureReal_le_one]
  · by_cases hε_big : 1 / 80 ≤ ε
    · have h1_le : 1 ≤ 80 * ε := by linarith
      exact MeasureTheory.measureReal_le_one.trans (one_le_pow₀ h1_le)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hm_pos : 1 ≤ m := by omega
      have ht_pos : 0 < t := lt_trans (by positivity) ht
      let M : ℤ := ⌊t / Real.pi + 1 / 2⌋
      let Box : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-M) M
      let R : ℝ := (Real.pi / Real.sqrt 2) * Real.sqrt ((m + 1 : ℕ) : ℝ) * ε
      have hR_pos : 0 < R := by positivity
      let S_pair : Set (ℝ × (Fin m → ℝ)) :=
        ⋃ n ∈ Box, {(s, w) : ℝ × (Fin m → ℝ) |
          ∑ i : Fin m, ((w i - s) * t - 2 * Real.pi * (n i : ℝ)) ^ 2 < R ^ 2}
      have hS_pair_meas : MeasurableSet S_pair := by
        refine Box.measurableSet_biUnion fun n _ ↦ measurableSet_lt ?_ measurable_const
        exact Finset.measurable_sum _ fun i _ ↦
          (((((continuous_apply (A := fun _ : Fin m ↦ ℝ) i).comp continuous_snd).measurable.sub
            measurable_fst).mul_const t).sub_const _).pow_const 2
      let e := fun j : Fin (m + 1) ↦ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
      let A : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun j ↦ (e j) ⁻¹' S_pair
      have hA_meas : ∀ j : Fin (m + 1), MeasurableSet (A j) := fun j ↦
        hS_pair_meas.preimage (e j).measurable
      let Q : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Icc (-1 : ℝ) 1
      have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
      let cover : Set (Fin (m + 1) → ℝ) := Qᶜ ∪ ⋃ j : Fin (m + 1), A j
      have hcover_meas : MeasurableSet cover :=
        hQ_meas.compl.union (MeasurableSet.iUnion hA_meas)
      have hsub : {ω : Ω |
          pureTraceDist (uniformSuperpositionVec (m + 1))
            (eigenEvolveVec (lam ω) t (uniformSuperpositionVec (m + 1))) < ε} ⊆
          {ω : Ω | lam ω ∈ cover} := fun ω hω ↦ by
        by_cases hxQ : lam ω ∈ Q
        · right
          rcases succAbove_lattice_cover ht_pos (fun k ↦ hxQ k (Set.mem_univ k)) hω with
            ⟨j, n, hnBox, hsum_lt⟩
          exact Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion hnBox hsum_lt⟩
        · exact Or.inl hxQ
      have hpush : P.real {ω : Ω | lam ω ∈ cover} = (uniformCubeMeasure (m + 1)).real cover :=
        h.hasLaw_uniformCubeMeasure.measureReal_eq hcover_meas
      have hQ_zero : (uniformCubeMeasure (m + 1)).real Qᶜ = 0 := by
        rw [MeasureTheory.measureReal_def, uniformCubeMeasure_compl_cube_eq_zero (m + 1),
          ENNReal.toReal_zero]
      have hslice_eq : ∀ (j : Fin (m + 1)) (s : ℝ),
          Prod.mk s ⁻¹' S_pair = ⋃ n ∈ Box, sliceBall m t R n s := fun _ s ↦ by
        ext w; simp only [S_pair, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq,
          mem_sliceBall_iff ht_pos hR_pos]
      let μ₁ : MeasureTheory.Measure ℝ :=
        ProbabilityTheory.cond MeasureTheory.volume (Set.Icc (-1 : ℝ) 1)
      have hμ₁_prob : MeasureTheory.IsProbabilityMeasure μ₁ := isProbabilityMeasure_cond_Icc
      have hA_prob : ∀ j : Fin (m + 1), ∀ B : ℝ, 0 ≤ B →
          (∀ s : ℝ, (uniformCubeMeasure m).real (⋃ n ∈ Box, sliceBall m t R n s) ≤ B) →
          (uniformCubeMeasure (m + 1)).real (A j) ≤ B := by
        intro j B hB_nn hB
        have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) j
        have hmeas_eq : uniformCubeMeasure (m + 1) (A j) =
            (μ₁.prod (uniformCubeMeasure m)) S_pair := by
          have h1 : uniformCubeMeasure (m + 1) =
              MeasureTheory.Measure.pi (fun _ : Fin (m + 1) ↦ μ₁) :=
            uniformCubeMeasure_def (m + 1)
          have h2 : (MeasureTheory.Measure.pi fun i : Fin m ↦ μ₁) = uniformCubeMeasure m :=
            (uniformCubeMeasure_def m).symm
          rw [h1, ← h2]
          exact hmp.measure_preimage hS_pair_meas.nullMeasurableSet
        have hprod : (μ₁.prod (uniformCubeMeasure m)) S_pair =
            ∫⁻ s : ℝ, (uniformCubeMeasure m) (Prod.mk s ⁻¹' S_pair) ∂μ₁ :=
          MeasureTheory.Measure.prod_apply hS_pair_meas
        have hlin_le : ∫⁻ s : ℝ, (uniformCubeMeasure m) (Prod.mk s ⁻¹' S_pair) ∂μ₁ ≤
            ENNReal.ofReal B := by
          refine (MeasureTheory.lintegral_mono (g := fun _ ↦ ENNReal.ofReal B)
            fun s ↦ ?_).trans_eq ?_
          · rw [← MeasureTheory.ofReal_measureReal
              (MeasureTheory.measure_ne_top (uniformCubeMeasure m) _)]
            rw [hslice_eq j s]
            exact ENNReal.ofReal_le_ofReal (hB s)
          · simp [MeasureTheory.IsProbabilityMeasure.measure_univ]
        rw [MeasureTheory.measureReal_def, hmeas_eq, hprod]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
          (ENNReal.toReal_ofReal hB_nn)
      have hcov_le : (uniformCubeMeasure (m + 1)).real cover ≤
          ∑ j : Fin (m + 1), (uniformCubeMeasure (m + 1)).real (A j) := by
        calc (uniformCubeMeasure (m + 1)).real cover
            ≤ (uniformCubeMeasure (m + 1)).real Qᶜ +
                (uniformCubeMeasure (m + 1)).real (⋃ j : Fin (m + 1), A j) :=
              MeasureTheory.measureReal_union_le _ _
          _ ≤ 0 + ∑ j : Fin (m + 1), (uniformCubeMeasure (m + 1)).real (A j) := by
              rw [hQ_zero]; gcongr; exact MeasureTheory.measureReal_iUnion_fintype_le A
          _ = ∑ j : Fin (m + 1), (uniformCubeMeasure (m + 1)).real (A j) := zero_add _
      have hmain : P.real {ω : Ω |
          pureTraceDist (uniformSuperpositionVec (m + 1))
            (eigenEvolveVec (lam ω) t (uniformSuperpositionVec (m + 1))) < ε} ≤
          ∑ j : Fin (m + 1), (uniformCubeMeasure (m + 1)).real (A j) :=
        (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top P _)).trans
          (hpush.symm ▸ hcov_le)
      rw [show m.succ - 1 = m by omega]
      by_cases hm1 : m = 1
      · subst hm1
        have hsum_le : ∑ j : Fin 2, (uniformCubeMeasure 2).real (A j) ≤ 2 * (40 * ε) := by
          have hterm : ∀ j : Fin 2, (uniformCubeMeasure 2).real (A j) ≤ 40 * ε := fun j ↦
            hA_prob j (40 * ε) (by positivity) (slice_measure_dim_one ht hε0)
          exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
        exact hmain.trans (hsum_le.trans_eq (by norm_num; ring))
      · have hm2 : 2 ≤ m := by omega
        let B : ℝ := (80 * ε) ^ m / ((m + 1 : ℕ) : ℝ)
        have hterm : ∀ j : Fin (m + 1), (uniformCubeMeasure (m + 1)).real (A j) ≤ B := fun j ↦
          hA_prob j B (by positivity) fun s ↦ by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)), mul_comm]
            exact slice_measure_dim_ge_two hm2 ht hε0 s
        have hsum_le : ∑ j : Fin (m + 1), (uniformCubeMeasure (m + 1)).real (A j) ≤
            (80 * ε) ^ m := by
          refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [B]; field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)]
        exact hmain.trans hsum_le

end GeometricBound

/-! ### 3. Geometric Tail Bound for Small Effective Dimension — Proposition S8
(, `PRL_supplement.tex:474-502`) -/

section EtaGeometricBound

/-- (, `PRL_supplement.tex:474-502`): for `2 ≤ d`,
`0 ≤ η ≤ 1`, `√η < ε`, and `√2 / 9 < t`,
`P.real {d_tr(ψ₀, ψ_t) < ε} ≤ (160 * ε) ^ (d - 2)`. -/
theorem prop_eta_bound {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {η t ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hε_eta : Real.sqrt η < ε) (ht : Real.sqrt 2 / 9 < t) :
    P.real {ω : Ω |
      pureTraceDist (smallEffDimStateVec d η)
        (eigenEvolveVec (lam ω) t (smallEffDimStateVec d η)) < ε} ≤
      (160 * ε) ^ (d - 2) := by
  have : MeasureTheory.IsProbabilityMeasure P := h.isProbabilityMeasure
  have hε0 : 0 < ε := lt_of_le_of_lt (Real.sqrt_nonneg η) hε_eta
  by_cases hhalf : 1 / 2 < ε
  · exact MeasureTheory.measureReal_le_one.trans (one_le_pow₀ (by linarith))
  · have hhalf_le : ε ≤ 1 / 2 := not_lt.mp hhalf
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hm : 1 ≤ m := by omega
    have hη_lt_sq : η < ε ^ 2 := by
      rw [← Real.sq_sqrt hη0]
      exact pow_lt_pow_left₀ hε_eta (Real.sqrt_nonneg η) (by decide : 2 ≠ 0)
    let lam' : Ω → Fin m → ℝ := fun ω i ↦ lam ω i.succ
    have hlam' : IsUniformEigenvalues P lam' := h.precomp (Fin.succ_injective m)
    let ψ₀ := smallEffDimStateVec m.succ η
    let φ₀ := uniformSuperpositionVec m
    have hψ₀ : IsPureStateVec ψ₀ := isPureStateVec_smallEffDimStateVec hd hη0 hη1
    have hφ₀ : IsPureStateVec φ₀ := isPureStateVec_uniformSuperpositionVec hm
    have hsub : {ω : Ω | pureTraceDist ψ₀ (eigenEvolveVec (lam ω) t ψ₀) < ε} ⊆
        {ω : Ω | pureTraceDist φ₀ (eigenEvolveVec (lam' ω) t φ₀) < 2 * ε} := fun ω hω ↦ by
      have hsq := pow_lt_pow_left₀ hω (pureTraceDist_nonneg _ _) (by decide : 2 ≠ 0)
      rw [pureTraceDist_sq_eigenEvolveVec hψ₀] at hsq
      let z₀ : ℂ := Complex.exp (-Complex.I * (lam ω 0 : ℂ) * (t : ℂ))
      let S' : ℂ := ∑ i : Fin m, (‖φ₀ i‖ ^ 2 : ℂ) *
        Complex.exp (-Complex.I * (lam' ω i : ℂ) * (t : ℂ))
      have hsplit : (∑ k : Fin m.succ, (‖ψ₀ k‖ ^ 2 : ℂ) *
          Complex.exp (-Complex.I * (lam ω k : ℂ) * (t : ℂ))) =
          (η : ℂ) * z₀ + ((1 - η : ℝ) : ℂ) * S' := by
        rw [Fin.sum_univ_succ]
        have h0 : ‖ψ₀ 0‖ ^ 2 = η := by
          simpa [ψ₀] using norm_smallEffDimStateVec_apply_sq hd hη0 hη1 0
        have hsucc : ∀ i : Fin m, ‖ψ₀ i.succ‖ ^ 2 = (1 - η) * ‖φ₀ i‖ ^ 2 := fun i ↦ by
          have hs := norm_smallEffDimStateVec_apply_sq hd hη0 hη1 i.succ
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte] at hs
          rw [show ((m.succ : ℝ) - 1) = (m : ℝ) by push_cast; ring] at hs
          rw [show ψ₀ i.succ = smallEffDimStateVec m.succ η i.succ from rfl, hs,
            show φ₀ i = uniformSuperpositionVec m i from rfl,
            norm_uniformSuperpositionVec_apply_sq hm]; ring
        rw [← Complex.ofReal_pow, h0]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hsucc i, Complex.ofReal_mul, mul_assoc]
      rw [hsplit] at hsq
      have hz₀_norm : ‖z₀‖ = 1 := by
        dsimp [z₀]
        rw [show -Complex.I * (lam ω 0 : ℂ) * (t : ℂ) =
          ((-lam ω 0 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have htri : ‖(η : ℂ) * z₀ + ((1 - η : ℝ) : ℂ) * S'‖ ≤ η + ‖S'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hz₀_norm, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hη0, Real.norm_of_nonneg (sub_nonneg.mpr hη1)]
        nlinarith [norm_nonneg S']
      have hnorm_gt : Real.sqrt (1 - ε ^ 2) < η + ‖S'‖ :=
        (Real.sqrt_lt_sqrt (by nlinarith)
          (by linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2])).trans_eq
          (Real.sqrt_sq (by positivity))
      have hsqrt_ineq : Real.sqrt (1 - 4 * ε ^ 2) + ε ^ 2 ≤ Real.sqrt (1 - ε ^ 2) := by
        have h4_nn : 0 ≤ 1 - 4 * ε ^ 2 := by nlinarith
        have h1_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith
        have hs_le1 : Real.sqrt (1 - 4 * ε ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
        have hε4 : ε ^ 4 ≤ ε ^ 2 := by
          have : ε ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (ε ^ 2)]
        have hsq_cmp : (Real.sqrt (1 - 4 * ε ^ 2) + ε ^ 2) ^ 2 ≤ (Real.sqrt (1 - ε ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt h1_nn]; nlinarith [Real.sq_sqrt h4_nn, sq_pos_of_pos hε0]
        nlinarith [Real.sqrt_nonneg (1 - 4 * ε ^ 2), Real.sqrt_nonneg (1 - ε ^ 2)]
      have hS'_gt : Real.sqrt (1 - 4 * ε ^ 2) < ‖S'‖ := by linarith
      have hS'_sq : 1 - 4 * ε ^ 2 < ‖S'‖ ^ 2 := by
        have hsq' := pow_lt_pow_left₀ hS'_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - 4 * ε ^ 2)] at hsq'
      change pureTraceDist φ₀ (eigenEvolveVec (lam' ω) t φ₀) < 2 * ε
      have hd_sq : pureTraceDist φ₀ (eigenEvolveVec (lam' ω) t φ₀) ^ 2 < (2 * ε) ^ 2 := by
        rw [pureTraceDist_sq_eigenEvolveVec hφ₀]; change 1 - ‖S'‖ ^ 2 < (2 * ε) ^ 2; linarith
      nlinarith [pureTraceDist_nonneg φ₀ (eigenEvolveVec (lam' ω) t φ₀)]
    have hb := prop_geometric_bound hm hlam' ht (by positivity : 0 < 2 * ε)
    refine (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top P _)).trans
      (hb.trans_eq ?_)
    rw [show m.succ - 2 = m - 1 by omega]; ring_nf

/-- (, `PRL_supplement.tex:474-502`) for
`permutedSmallEffDimStateVec d η σ` (`σ : Equiv.Perm (Fin d)`). -/
theorem prop_permuted_eta_bound {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {lam : Ω → Fin d → ℝ}
    (h : IsUniformEigenvalues P lam) {η t ε : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (σ : Equiv.Perm (Fin d)) (hε_eta : Real.sqrt η < ε) (ht : Real.sqrt 2 / 9 < t) :
    P.real {ω : Ω |
      pureTraceDist (permutedSmallEffDimStateVec d η σ)
        (eigenEvolveVec (lam ω) t (permutedSmallEffDimStateVec d η σ)) < ε} ≤
      (160 * ε) ^ (d - 2) := by
  have heq : ∀ ω : Ω,
      pureTraceDist (permutedSmallEffDimStateVec d η σ)
        (eigenEvolveVec (lam ω) t (permutedSmallEffDimStateVec d η σ)) =
      pureTraceDist (smallEffDimStateVec d η)
        (eigenEvolveVec (fun k ↦ lam ω (σ.symm k)) t (smallEffDimStateVec d η)) := fun ω ↦ by
    rw [pureTraceDist_def, pureTraceDist_def, pureFidelity_def, pureFidelity_def,
      inner_eigenEvolveVec, inner_eigenEvolveVec]
    congr 3; simp_rw [permutedSmallEffDimStateVec_apply]
    rw [← Equiv.sum_comp σ.symm (fun k : Fin d ↦ (‖smallEffDimStateVec d η (σ k)‖ ^ 2 : ℂ) *
      Complex.exp (-Complex.I * (lam ω k : ℂ) * (t : ℂ)))]
    simp
  simp_rw [heq]
  exact prop_eta_bound hd (h.perm σ.symm) hη0 hη1 hε_eta ht

end EtaGeometricBound

end Papers.arxiv_2601_10409

end
