module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_05680.CosineWiener
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.WitnessFamily

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness Periodic Orbit Scaled Action via Parseval Identity

Constructs `perpDerivL2, perpSecondDerivL2 : CosWienerPerp →L[ℝ] CosL2Perp`, the smooth
scaled action functional `witnessActionScaled`, and proves `periodicAction_witness_eq`:
`periodicAction (2 + ε⁴ s₂) (1 + ε² κ) (fun z ↦ ε t (cos z + ε⁴ evalCosPerp w z)) =`
`ε⁴ * witnessActionScaled ε t s₂ κ w`.

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

section WitnessAction

private lemma pow_mul_half_pow_le_four (r : ℕ) (hr : r ≤ 2) (n : ℕ) :
    (n : ℝ) ^ r * (1 / 2 : ℝ) ^ n ≤ 4 := by
  have hm0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : (n : ℝ) ^ r ≤ (n : ℝ) ^ 2 + 1 := by
    by_cases hm1 : (n : ℝ) ≤ 1
    · calc (n : ℝ) ^ r ≤ 1 ^ r := pow_le_pow_left₀ hm0 hm1 r
        _ = 1 := one_pow r
        _ ≤ (n : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (n : ℝ)]
    · have hge : (1 : ℝ) ≤ n := le_of_not_ge hm1
      calc (n : ℝ) ^ r ≤ (n : ℝ) ^ 2 := pow_le_pow_right₀ hge hr
        _ ≤ (n : ℝ) ^ 2 + 1 := by linarith
  have hind : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases k with _ | k
      · norm_num
      · rcases k with _ | k
        · norm_num
        · have hlin : (2 : ℝ) * (↑(k + 2) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (k + 2) := by
            clear ih
            induction k with
            | zero => norm_num
            | succ k ik =>
              have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
              push_cast at *
              linarith [show (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) by ring]
          have h2g : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
          push_cast at *
          linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n ≤ 2 := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ hpos]
    exact hind n
  have h2n1 : (1 : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    simpa using pow_le_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h2m : ((n : ℝ) ^ 2 + 1) * (1 / 2 : ℝ) ^ n ≤ 4 := by linarith
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans h2m

private lemma memℓp_perpDerivL2 (r : ℕ) (hr : r ≤ 2) (b : CosWienerPerp) :
    Memℓp (fun m : {n : ℕ // n ≠ 1} ↦
      Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * b m) 2 := by
  refine memℓp_gen ?_
  have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ |b m| := by simpa using b.2.summable
  have hb2 : Summable fun m : {n : ℕ // n ≠ 1} ↦ |b m| ^ 2 := by
    refine .of_norm_bounded (hb.mul_left ‖b‖) fun m ↦ ?_
    have hm_le : |b m| ≤ ‖b‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) b m
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc |b m| ^ 2 = |b m| * |b m| := sq _
      _ ≤ ‖b‖ * |b m| := mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
  refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hb2.mul_left 16)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2, Real.rpow_two, Real.norm_eq_abs]
  have hcm : ((m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1) ^ 2 ≤ 16 := by
    have hm0 : 0 ≤ (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 := by positivity
    nlinarith [pow_mul_half_pow_le_four r hr m.1]
  rw [abs_mul, abs_mul, abs_mul, mul_pow, mul_pow, mul_pow,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m.1 : ℝ) ^ r),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m.1)]
  calc
    (1 / 2 : ℝ) * ((m.1 : ℝ) ^ r) ^ 2 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * |b m| ^ 2
        = (1 / 2 : ℝ) * ((m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1) ^ 2 * |b m| ^ 2 := by ring
    _ ≤ (1 / 2 : ℝ) * 16 * |b m| ^ 2 := by gcongr
    _ ≤ 16 * |b m| ^ 2 := by linarith [sq_nonneg |b m|]

private lemma lp2_norm_sq_eq_tsum (y : CosL2Perp) :
    ‖y‖ ^ 2 = ∑' m : {n : ℕ // n ≠ 1}, ‖y m‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hnorm : ‖y‖ = (∑' m : {n : ℕ // n ≠ 1}, ‖y m‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa [h2] using lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
  rw [hnorm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity)]
  norm_num

private noncomputable def perpWeightedL2 (r : ℕ) (hr : r ≤ 2) :
    CosWienerPerp →L[ℝ] CosL2Perp :=
  LinearMap.mkContinuous
    { toFun := fun b ↦
        ⟨fun m ↦ Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * b m,
          memℓp_perpDerivL2 r hr b⟩
      map_add' := fun a b ↦ by
        ext m
        change Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * (a m + b m) =
          Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * a m +
          Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * b m
        ring
      map_smul' := fun c a ↦ by
        ext m
        change Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * (c * a m) =
          c * (Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * a m)
        ring }
    4 fun b ↦ by
      let y : CosL2Perp :=
        ⟨fun m ↦ Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * b m,
          memℓp_perpDerivL2 r hr b⟩
      change ‖y‖ ≤ 4 * ‖b‖
      have hy_sq : ‖y‖ ^ 2 ≤ (4 * ‖b‖) ^ 2 := by
        rw [lp2_norm_sq_eq_tsum y]
        have hy_sum : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖y m‖ ^ 2 := by
          have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
          simpa [h2, Real.rpow_ofNat] using y.2.summable
        have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ |b m| := by simpa using b.2.summable
        have hterm : ∀ m : {n : ℕ // n ≠ 1}, ‖y m‖ ^ 2 ≤ 16 * ‖b‖ * |b m| := fun m ↦ by
          have hm_le : |b m| ≤ ‖b‖ := by
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) b m
          have hcm : ((m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1) ^ 2 ≤ 16 := by
            have hm0 : 0 ≤ (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 := by positivity
            nlinarith [pow_mul_half_pow_le_four r hr m.1]
          change |Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1 * b m| ^ 2 ≤
            16 * ‖b‖ * |b m|
          rw [abs_mul, abs_mul, abs_mul, mul_pow, mul_pow, mul_pow,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m.1 : ℝ) ^ r),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m.1)]
          calc (1 / 2 : ℝ) * ((m.1 : ℝ) ^ r) ^ 2 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * |b m| ^ 2
              = (1 / 2 : ℝ) * ((m.1 : ℝ) ^ r * (1 / 2 : ℝ) ^ m.1) ^ 2 * (|b m| * |b m|) := by ring
            _ ≤ (1 / 2 : ℝ) * 16 * (‖b‖ * |b m|) := by gcongr
            _ ≤ 16 * ‖b‖ * |b m| := by
                have hb0 : 0 ≤ ‖b‖ * |b m| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
                linarith
        have hsum_bd := hy_sum.tsum_le_tsum hterm (hb.mul_left (16 * ‖b‖))
        have htsum_b : ∑' m : {n : ℕ // n ≠ 1}, |b m| = ‖b‖ := by
          rw [lp.norm_eq_tsum_rpow (by norm_num)]
          have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
          simp [h1, Real.norm_eq_abs]
        rw [Summable.tsum_mul_left _ hb, htsum_b] at hsum_bd
        linarith
      nlinarith [norm_nonneg y, norm_nonneg b]

/-- Bounded linear operator `CosWienerPerp →L[ℝ] CosL2Perp` capturing the `L²` norm of
`(evalCosPerp w)_z`. -/
noncomputable def perpDerivL2 : CosWienerPerp →L[ℝ] CosL2Perp := perpWeightedL2 1 (by norm_num)

/-- Bounded linear operator `CosWienerPerp →L[ℝ] CosL2Perp` capturing the `L²` norm of
`(evalCosPerp w)_{zz}`. -/
noncomputable def perpSecondDerivL2 : CosWienerPerp →L[ℝ] CosL2Perp := perpWeightedL2 2 le_rfl

/-- Smooth scaled action `A(ε, t, s₂) / ε⁴` defined purely by algebraic and Hilbert-norm
combinations of `(ε, t, s₂, κ, w)`. -/
noncomputable def witnessActionScaled (ε t s₂ κ : ℝ) (w : CosWienerPerp) : ℝ :=
  let k := 1 + ε ^ 2 * κ
  let σ := 2 + ε ^ 4 * s₂
  t ^ 2 * ((1 / 2 : ℝ) * k * (-4 * κ + ε ^ 2 * (s₂ - 2 * κ ^ 2)) +
    ε ^ 6 * (σ * k * ‖perpDerivL2 w‖ ^ 2 - 2 * k ^ 3 * ‖perpSecondDerivL2 w‖ ^ 2))

theorem witnessActionScaled_apply (ε t s₂ κ : ℝ) (w : CosWienerPerp) :
    witnessActionScaled ε t s₂ κ w =
      t ^ 2 * ((1 / 2 : ℝ) * (1 + ε ^ 2 * κ) * (-4 * κ + ε ^ 2 * (s₂ - 2 * κ ^ 2)) +
        ε ^ 6 * ((2 + ε ^ 4 * s₂) * (1 + ε ^ 2 * κ) * ‖perpDerivL2 w‖ ^ 2 -
          2 * (1 + ε ^ 2 * κ) ^ 3 * ‖perpSecondDerivL2 w‖ ^ 2)) := by rfl

theorem contDiff_witnessActionScaled :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      witnessActionScaled p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let hε : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.1.1) :=
    contDiff_fst.comp contDiff_fst
  let ht : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  let hs2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  let hκ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  let hw : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hk : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      1 + p.1.1 ^ 2 * p.2.1) :=
    contDiff_const.add ((hε.pow 2).mul hκ)
  have hσ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      2 + p.1.1 ^ 4 * p.1.2.2) :=
    contDiff_const.add ((hε.pow 4).mul hs2)
  have hmid : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      -4 * p.2.1 + p.1.1 ^ 2 * (p.1.2.2 - 2 * p.2.1 ^ 2)) :=
    (contDiff_const.mul hκ).add ((hε.pow 2).mul (hs2.sub (contDiff_const.mul (hκ.pow 2))))
  have hn1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      ‖perpDerivL2 p.2.2‖ ^ 2) :=
    ContDiff.norm_sq ℝ (perpDerivL2.contDiff.comp hw)
  have hn2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      ‖perpSecondDerivL2 p.2.2‖ ^ 2) :=
    ContDiff.norm_sq ℝ (perpSecondDerivL2.contDiff.comp hw)
  exact (ht.pow 2).mul
    (((contDiff_const.mul hk).mul hmid).add
      ((hε.pow 6).mul
        (((hσ.mul hk).mul hn1).sub ((contDiff_const.mul (hk.pow 3)).mul hn2))))

private lemma integral_cos_mul_cos_action (n m : ℕ) :
    (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (n * z) * Real.cos (m * z) =
      if n = m then (if n = 0 then 1 else 1 / 2) else 0 := by
  have htrig : ∀ z : ℝ, Real.cos (n * z) * Real.cos (m * z) =
      (1 / 2 : ℝ) * (Real.cos (((n + m : ℕ) : ℝ) * z) +
        Real.cos (((n : ℝ) - (m : ℝ)) * z)) := fun z ↦ by
    rw [Nat.cast_add, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [htrig, intervalIntegral.integral_const_mul]
  have hint1 : ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (((n + m : ℕ) : ℝ) * z) =
      if n + m = 0 then 2 * Real.pi else 0 := by
    split_ifs with h0
    · simp [h0]
    · have hne : ((n + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      have hint := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
        Real.cos hne
      simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hint
      have hsin : Real.sin (((n + m : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show ((n + m : ℕ) : ℝ) * (2 * Real.pi) = (((2 * (n + m) : ℕ) : ℝ) * Real.pi) by
          push_cast; ring]
        exact Real.sin_nat_mul_pi _
      rw [hint, hsin, mul_zero]
  have hint2 : ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (((n : ℝ) - (m : ℝ)) * z) =
      if n = m then 2 * Real.pi else 0 := by
    split_ifs with heq
    · simp [heq]
    · have hne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (mt Nat.cast_injective.eq_iff.mp heq)
      have hint := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
        Real.cos hne
      simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hint
      have hsin : Real.sin (((n : ℝ) - (m : ℝ)) * (2 * Real.pi)) = 0 := by
        rw [show ((n : ℝ) - (m : ℝ)) * (2 * Real.pi) =
          (((2 * ((n : ℤ) - (m : ℤ)) : ℤ) : ℝ) * Real.pi) by push_cast; ring]
        exact Real.sin_int_mul_pi _
      rw [hint, hsin, mul_zero]
  have hadd : IntervalIntegrable (fun z ↦ Real.cos (((n + m : ℕ) : ℝ) * z)) volume 0
      (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsub : IntervalIntegrable (fun z ↦ Real.cos (((n : ℝ) - (m : ℝ)) * z)) volume 0
      (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hadd hsub, hint1, hint2]
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  by_cases hnm : n = m
  · subst hnm
    by_cases hn0 : n = 0
    · subst hn0; simp; field_simp [hpi]; ring
    · have h2n : n + n ≠ 0 := by omega
      rw [ite_eq_right (fun h ↦ absurd h h2n), ite_eq_right (fun h ↦ absurd h hn0)]
      simp only [↓reduceIte]
      field_simp [hpi]; ring
  · have hsum0 : n + m ≠ 0 := by omega
    rw [ite_eq_right (fun h ↦ absurd h hsum0), ite_eq_right (fun h ↦ absurd h hnm),
      ite_eq_right (fun h ↦ absurd h hnm)]
    ring

private lemma integral_sin_mul_sin_action (n m : ℕ) :
    (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), Real.sin (n * z) * Real.sin (m * z) =
      if n = m then (if n = 0 then 0 else 1 / 2) else 0 := by
  have htrig : ∀ z : ℝ, Real.sin (n * z) * Real.sin (m * z) =
      (1 / 2 : ℝ) * (Real.cos (((n : ℝ) - (m : ℝ)) * z) -
        Real.cos (((n + m : ℕ) : ℝ) * z)) := fun z ↦ by
    rw [Nat.cast_add, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [htrig, intervalIntegral.integral_const_mul]
  have hint1 : ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (((n + m : ℕ) : ℝ) * z) =
      if n + m = 0 then 2 * Real.pi else 0 := by
    split_ifs with h0
    · simp [h0]
    · have hne : ((n + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      have hint := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
        Real.cos hne
      simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hint
      have hsin : Real.sin (((n + m : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show ((n + m : ℕ) : ℝ) * (2 * Real.pi) = (((2 * (n + m) : ℕ) : ℝ) * Real.pi) by
          push_cast; ring]
        exact Real.sin_nat_mul_pi _
      rw [hint, hsin, mul_zero]
  have hint2 : ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (((n : ℝ) - (m : ℝ)) * z) =
      if n = m then 2 * Real.pi else 0 := by
    split_ifs with heq
    · simp [heq]
    · have hne : (n : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (mt Nat.cast_injective.eq_iff.mp heq)
      have hint := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
        Real.cos hne
      simp only [mul_zero, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul] at hint
      have hsin : Real.sin (((n : ℝ) - (m : ℝ)) * (2 * Real.pi)) = 0 := by
        rw [show ((n : ℝ) - (m : ℝ)) * (2 * Real.pi) =
          (((2 * ((n : ℤ) - (m : ℤ)) : ℤ) : ℝ) * Real.pi) by push_cast; ring]
        exact Real.sin_int_mul_pi _
      rw [hint, hsin, mul_zero]
  have hadd : IntervalIntegrable (fun z ↦ Real.cos (((n + m : ℕ) : ℝ) * z)) volume 0
      (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsub : IntervalIntegrable (fun z ↦ Real.cos (((n : ℝ) - (m : ℝ)) * z)) volume 0
      (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hsub hadd, hint1, hint2]
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  by_cases hnm : n = m
  · subst hnm
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have h2n : n + n ≠ 0 := by omega
      rw [ite_eq_right (fun h ↦ absurd h h2n), ite_eq_right (fun h ↦ absurd h hn0)]
      simp only [↓reduceIte]
      field_simp [hpi]; ring
  · have hsum0 : n + m ≠ 0 := by omega
    rw [ite_eq_right (fun h ↦ absurd h hsum0), ite_eq_right (fun h ↦ absurd h hnm),
      ite_eq_right (fun h ↦ absurd h hnm)]
    ring

private lemma deriv_evalCos (a : CosWiener) (z : ℝ) :
    deriv (evalCos a) z =
      ∑' n : ℕ, -(n : ℝ) * a n * (1 / 2 : ℝ) ^ n * Real.sin (n * z) := by
  have h1 := iteratedDeriv_evalCos a 1 z
  rw [iteratedDeriv_one] at h1
  rw [h1]
  congr 1; ext n
  have hid := congrFun (iteratedDeriv_comp_const_mul (n := 1) Real.contDiff_cos (n : ℝ)) z
  rw [iteratedDeriv_const_mul_field]
  change a n * (1 / 2 : ℝ) ^ n * iteratedDeriv 1 (fun y : ℝ ↦ Real.cos (n * y)) z = _
  rw [show (fun x ↦ Real.cos ((n : ℝ) * x)) = fun y : ℝ ↦ Real.cos (n * y) from rfl] at hid
  rw [hid, iteratedDeriv_one, Real.deriv_cos]
  ring

private lemma evalCos_deriv2 (a : CosWiener) (z : ℝ) :
    iteratedDeriv 2 (evalCos a) z =
      ∑' n : ℕ, -((n : ℝ) ^ 2 * (a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z))) := by
  rw [iteratedDeriv_evalCos a 2 z]
  congr 1; ext n
  have hid := congrFun (iteratedDeriv_comp_const_mul (n := 2) Real.contDiff_cos (n : ℝ)) z
  rw [iteratedDeriv_const_mul_field]
  change a n * (1 / 2 : ℝ) ^ n * iteratedDeriv 2 (fun y : ℝ ↦ Real.cos (n * y)) z = _
  rw [show (fun x ↦ Real.cos ((n : ℝ) * x)) = fun y : ℝ ↦ Real.cos (n * y) from rfl] at hid
  rw [hid]
  have hc2 : iteratedDeriv 2 Real.cos ((n : ℝ) * z) = -Real.cos ((n : ℝ) * z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv Real.cos = fun w ↦ -Real.sin w := funext fun _ ↦ Real.deriv_cos
    rw [hd]
    exact (Real.hasDerivAt_sin _).neg.deriv
  rw [hc2]
  ring

private lemma periodicInnerProd_deriv_evalCos_sq (v : CosWiener) :
    periodicInnerProd (deriv (evalCos v)) (deriv (evalCos v)) =
      ∑' n : ℕ, (1 / 2 : ℝ) * (n : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * v n ^ 2 := by
  let f : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun z ↦ -(n : ℝ) * v n * (1 / 2 : ℝ) ^ n * Real.sin (n * z),
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))⟩
  have hsum_v : Summable fun n : ℕ ↦ (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ‖v‖
    refine .of_norm_bounded hs fun n ↦ ?_
    have hv_le : |v n| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) v n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n ≤ (n : ℝ) * ‖v‖ * (1 / 2 : ℝ) ^ n := by gcongr
      _ = ‖v‖ * ((n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) := by ring
  have hfnz_bd : ∀ n z, |(f n) z| ≤ (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n := fun n z ↦ by
    change |-(n : ℝ) * v n * (1 / 2 : ℝ) ^ n * Real.sin (n * z)| ≤ _
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    calc (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n * |Real.sin (n * z)|
        ≤ (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n := mul_one _
  have hderiv_eq : ∀ z, deriv (evalCos v) z = ∑' n : ℕ, (f n) z := fun z ↦ deriv_evalCos v z
  have hproj : ∀ m : ℕ, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      deriv (evalCos v) z * Real.sin (m * z) =
      -(1 / 2 : ℝ) * (m : ℝ) * (1 / 2 : ℝ) ^ m * v m := fun m ↦ by
    let g : ℕ → C(ℝ, ℝ) := fun n ↦
      ⟨fun z ↦ (f n) z * Real.sin (m * z),
        (f n).continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))⟩
    have hg_bd : ∀ n, ‖(g n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ ≤
        (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro z
      change |(f n) z * Real.sin (m * z)| ≤ _
      rw [abs_mul]
      calc |(f n) z| * |Real.sin (m * z)|
          ≤ ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) * 1 :=
            mul_le_mul (hfnz_bd n z) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n := mul_one _
    have hsum_g : Summable fun n ↦
        ‖(g n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ :=
      hsum_v.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_bd
    have htsum_z : (fun z ↦ deriv (evalCos v) z * Real.sin (m * z)) =
        fun z ↦ ∑' n : ℕ, (g n) z := funext fun z ↦ by
      have hsum_fz : Summable fun n : ℕ ↦ (f n) z :=
        .of_norm_bounded hsum_v fun n ↦ hfnz_bd n z
      rw [hderiv_eq z]
      exact (hsum_fz.tsum_mul_right (Real.sin (m * z))).symm
    rw [htsum_z, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum_g]
    have hsi : Summable fun n : ℕ ↦ ∫ z in (0 : ℝ)..(2 * Real.pi), (g n) z := by
      refine .of_norm_bounded (hsum_v.mul_left (2 * Real.pi)) fun n ↦ ?_
      have hle : ‖∫ z in (0 : ℝ)..(2 * Real.pi), (g n) z‖ ≤
          ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) * |2 * Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun z _ ↦ by
          change |(f n) z * Real.sin (m * z)| ≤ _
          rw [abs_mul]
          calc |(f n) z| * |Real.sin (m * z)|
              ≤ ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) * 1 :=
                mul_le_mul (hfnz_bd n z) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
            _ = (n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n := mul_one _
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
      linarith
    rw [show (1 / (2 * Real.pi)) * ∑' i : ℕ, ∫ z in (0 : ℝ)..(2 * Real.pi), (g i) z =
        ∑' i : ℕ, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (g i) z from
      (hsi.tsum_mul_left (1 / (2 * Real.pi))).symm]
    have hterm : ∀ n, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (g n) z =
        if n = m then -(1 / 2 : ℝ) * (m : ℝ) * (1 / 2 : ℝ) ^ m * v m else 0 := fun n ↦ by
      have hgn : (fun z ↦ (g n) z) =
          fun z ↦ (-(n : ℝ) * v n * (1 / 2 : ℝ) ^ n) * (Real.sin (n * z) * Real.sin (m * z)) :=
        funext fun z ↦ by dsimp [g, f]; ring
      rw [hgn, intervalIntegral.integral_const_mul,
        show (1 / (2 * Real.pi)) * ((-(n : ℝ) * v n * (1 / 2 : ℝ) ^ n) *
          ∫ z in (0 : ℝ)..(2 * Real.pi), Real.sin (n * z) * Real.sin (m * z)) =
          (-(n : ℝ) * v n * (1 / 2 : ℝ) ^ n) * ((1 / (2 * Real.pi)) *
            ∫ z in (0 : ℝ)..(2 * Real.pi), Real.sin (n * z) * Real.sin (m * z)) by ring,
        integral_sin_mul_sin_action]
      by_cases h : n = m
      · subst h
        by_cases hn0 : n = 0
        · subst hn0; simp
        · simp [hn0]; ring
      · simp [h]
    simp_rw [hterm]
    exact tsum_ite_eq m _
  rw [periodicInnerProd_apply]
  have hdv_cont : Continuous (deriv (evalCos v)) :=
    (contDiff_evalCos v).continuous_deriv (by simp)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
      |deriv (evalCos v) z| ≤ M := by
    obtain ⟨zmax, _, hzmax⟩ := isCompact_uIcc.exists_isMaxOn
      ⟨(0 : ℝ), Set.left_mem_uIcc⟩ hdv_cont.abs.continuousOn
    exact ⟨|deriv (evalCos v) zmax|, abs_nonneg _, fun z hz ↦ hzmax hz⟩
  let h : ℕ → C(ℝ, ℝ) := fun m ↦
    ⟨fun z ↦ (f m) z * deriv (evalCos v) z, (f m).continuous.mul hdv_cont⟩
  have hh_bd : ∀ n, ‖(h n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ ≤
      M * ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro z
    change |(f n) z * deriv (evalCos v) z| ≤ _
    rw [abs_mul]
    calc |(f n) z| * |deriv (evalCos v) z|
        ≤ ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) * M :=
          mul_le_mul (hfnz_bd n z) (hM z z.2) (abs_nonneg _) (by positivity)
      _ = M * ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) := by ring
  have hsum_h : Summable fun n ↦
      ‖(h n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ :=
    (hsum_v.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hh_bd
  have htsum_sq : (fun z ↦ deriv (evalCos v) z * deriv (evalCos v) z) =
      fun z ↦ ∑' n : ℕ, (h n) z := funext fun z ↦ by
    have hsum_fz : Summable fun n : ℕ ↦ (f n) z := .of_norm_bounded hsum_v fun n ↦ hfnz_bd n z
    conv_lhs => arg 1; rw [hderiv_eq z]
    exact (hsum_fz.tsum_mul_right (deriv (evalCos v) z)).symm
  rw [htsum_sq, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum_h]
  have hsi_h : Summable fun n : ℕ ↦ ∫ z in (0 : ℝ)..(2 * Real.pi), (h n) z := by
    refine .of_norm_bounded ((hsum_v.mul_left M).mul_left (2 * Real.pi)) fun n ↦ ?_
    have hle : ‖∫ z in (0 : ℝ)..(2 * Real.pi), (h n) z‖ ≤
        (M * ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n)) * |2 * Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ by
        change |(f n) z * deriv (evalCos v) z| ≤ _
        rw [abs_mul]
        calc |(f n) z| * |deriv (evalCos v) z|
            ≤ ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) * M :=
              mul_le_mul (hfnz_bd n z) (hM z (Set.uIoc_subset_uIcc hz)) (abs_nonneg _)
                (by positivity)
          _ = M * ((n : ℝ) * |v n| * (1 / 2 : ℝ) ^ n) := by ring
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
    linarith
  rw [show (Real.pi⁻¹ * 2⁻¹) * ∑' i : ℕ, ∫ z in (0 : ℝ)..(2 * Real.pi), (h i) z =
      ∑' i : ℕ, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (h i) z by
    have heq : (Real.pi⁻¹ * 2⁻¹ : ℝ) = 1 / (2 * Real.pi) := by ring
    rw [heq, (hsi_h.tsum_mul_left (1 / (2 * Real.pi))).symm]]
  congr 1; ext n
  have hhn : (fun z ↦ (h n) z) =
      fun z ↦ (-(n : ℝ) * v n * (1 / 2 : ℝ) ^ n) * (deriv (evalCos v) z * Real.sin (n * z)) :=
    funext fun z ↦ by dsimp [h, f]; ring
  rw [hhn, intervalIntegral.integral_const_mul,
    show (1 / (2 * Real.pi)) * ((-(n : ℝ) * v n * (1 / 2 : ℝ) ^ n) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), deriv (evalCos v) z * Real.sin (n * z)) =
      (-(n : ℝ) * v n * (1 / 2 : ℝ) ^ n) * ((1 / (2 * Real.pi)) *
        ∫ z in (0 : ℝ)..(2 * Real.pi), deriv (evalCos v) z * Real.sin (n * z)) by ring,
    hproj n]
  ring

private lemma periodicInnerProd_deriv2_evalCos_sq (v : CosWiener) :
    periodicInnerProd (iteratedDeriv 2 (evalCos v)) (iteratedDeriv 2 (evalCos v)) =
      ∑' n : ℕ, (if n = 0 then 0 else (1 / 2 : ℝ)) * (n : ℝ) ^ 4 *
        ((1 / 2 : ℝ) ^ n) ^ 2 * v n ^ 2 := by
  let f : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun z ↦ -((n : ℝ) ^ 2 * (v n * (1 / 2 : ℝ) ^ n * Real.cos (n * z))), by fun_prop⟩
  have hsum_v : Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 2
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ‖v‖
    refine .of_norm_bounded hs fun n ↦ ?_
    have hv_le : |v n| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) v n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * ‖v‖ * (1 / 2 : ℝ) ^ n := by gcongr
      _ = ‖v‖ * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by ring
  have hfnz_bd : ∀ n z, |(f n) z| ≤ (n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n := fun n z ↦ by
    change |-((n : ℝ) ^ 2 * (v n * (1 / 2 : ℝ) ^ n * Real.cos (n * z)))| ≤ _
    rw [abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    calc (n : ℝ) ^ 2 * (|v n| * (1 / 2 : ℝ) ^ n * |Real.cos (n * z)|)
        ≤ (n : ℝ) ^ 2 * (|v n| * (1 / 2 : ℝ) ^ n * 1) := by gcongr; exact Real.abs_cos_le_one _
      _ = (n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n := by ring
  have hderiv2_eq : ∀ z, iteratedDeriv 2 (evalCos v) z = ∑' n : ℕ, (f n) z := fun z ↦
    evalCos_deriv2 v z
  have hproj : ∀ m : ℕ, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv 2 (evalCos v) z * Real.cos (m * z) =
      -(if m = 0 then (1 : ℝ) else 1 / 2) * (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m * v m := fun m ↦ by
    let g : ℕ → C(ℝ, ℝ) := fun n ↦
      ⟨fun z ↦ (f n) z * Real.cos (m * z),
        (f n).continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))⟩
    have hg_bd : ∀ n, ‖(g n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ ≤
        (n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro z
      change |(f n) z * Real.cos (m * z)| ≤ _
      rw [abs_mul]
      calc |(f n) z| * |Real.cos (m * z)|
          ≤ ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) * 1 :=
            mul_le_mul (hfnz_bd n z) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n := mul_one _
    have hsum_g : Summable fun n ↦
        ‖(g n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ :=
      hsum_v.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_bd
    have htsum_z : (fun z ↦ iteratedDeriv 2 (evalCos v) z * Real.cos (m * z)) =
        fun z ↦ ∑' n : ℕ, (g n) z := funext fun z ↦ by
      have hsum_fz : Summable fun n : ℕ ↦ (f n) z := .of_norm_bounded hsum_v fun n ↦ hfnz_bd n z
      rw [hderiv2_eq z]
      exact (hsum_fz.tsum_mul_right (Real.cos (m * z))).symm
    rw [htsum_z, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum_g]
    have hsi : Summable fun n : ℕ ↦ ∫ z in (0 : ℝ)..(2 * Real.pi), (g n) z := by
      refine .of_norm_bounded (hsum_v.mul_left (2 * Real.pi)) fun n ↦ ?_
      have hle : ‖∫ z in (0 : ℝ)..(2 * Real.pi), (g n) z‖ ≤
          ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) * |2 * Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun z _ ↦ by
          change |(f n) z * Real.cos (m * z)| ≤ _
          rw [abs_mul]
          calc |(f n) z| * |Real.cos (m * z)|
              ≤ ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) * 1 :=
                mul_le_mul (hfnz_bd n z) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = (n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n := mul_one _
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
      linarith
    rw [show (1 / (2 * Real.pi)) * ∑' i : ℕ, ∫ z in (0 : ℝ)..(2 * Real.pi), (g i) z =
        ∑' i : ℕ, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (g i) z from
      (hsi.tsum_mul_left (1 / (2 * Real.pi))).symm]
    have hterm : ∀ n, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (g n) z =
        if n = m then
          -(if m = 0 then (1 : ℝ) else 1 / 2) * (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m * v m
        else 0 := fun n ↦ by
      have hgn : (fun z ↦ (g n) z) =
          fun z ↦ (-((n : ℝ) ^ 2 * v n * (1 / 2 : ℝ) ^ n)) * (Real.cos (n * z) * Real.cos (m * z))
            :=
        funext fun z ↦ by dsimp [g, f]; ring
      rw [hgn, intervalIntegral.integral_const_mul,
        show (1 / (2 * Real.pi)) * ((-((n : ℝ) ^ 2 * v n * (1 / 2 : ℝ) ^ n)) *
          ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (n * z) * Real.cos (m * z)) =
          (-((n : ℝ) ^ 2 * v n * (1 / 2 : ℝ) ^ n)) * ((1 / (2 * Real.pi)) *
            ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (n * z) * Real.cos (m * z)) by ring,
        integral_cos_mul_cos_action]
      by_cases h : n = m
      · subst h
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp [hn0]; ring
      · simp [h]
    simp_rw [hterm]
    exact tsum_ite_eq m _
  rw [periodicInnerProd_apply]
  have hd2_cont : Continuous (iteratedDeriv 2 (evalCos v)) :=
    (contDiff_evalCos v).continuous_iteratedDeriv 2 (by simp)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
      |iteratedDeriv 2 (evalCos v) z| ≤ M := by
    obtain ⟨zmax, _, hzmax⟩ := isCompact_uIcc.exists_isMaxOn
      ⟨(0 : ℝ), Set.left_mem_uIcc⟩ hd2_cont.abs.continuousOn
    exact ⟨|iteratedDeriv 2 (evalCos v) zmax|, abs_nonneg _, fun z hz ↦ hzmax hz⟩
  let h : ℕ → C(ℝ, ℝ) := fun m ↦
    ⟨fun z ↦ (f m) z * iteratedDeriv 2 (evalCos v) z, (f m).continuous.mul hd2_cont⟩
  have hh_bd : ∀ n, ‖(h n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ ≤
      M * ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro z
    change |(f n) z * iteratedDeriv 2 (evalCos v) z| ≤ _
    rw [abs_mul]
    calc |(f n) z| * |iteratedDeriv 2 (evalCos v) z|
        ≤ ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) * M :=
          mul_le_mul (hfnz_bd n z) (hM z z.2) (abs_nonneg _) (by positivity)
      _ = M * ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) := by ring
  have hsum_h : Summable fun n ↦
      ‖(h n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ :=
    (hsum_v.mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hh_bd
  have htsum_sq : (fun z ↦ iteratedDeriv 2 (evalCos v) z * iteratedDeriv 2 (evalCos v) z) =
      fun z ↦ ∑' n : ℕ, (h n) z := funext fun z ↦ by
    have hsum_fz : Summable fun n : ℕ ↦ (f n) z := .of_norm_bounded hsum_v fun n ↦ hfnz_bd n z
    conv_lhs => arg 1; rw [hderiv2_eq z]
    exact (hsum_fz.tsum_mul_right (iteratedDeriv 2 (evalCos v) z)).symm
  rw [htsum_sq, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum_h]
  have hsi_h : Summable fun n : ℕ ↦ ∫ z in (0 : ℝ)..(2 * Real.pi), (h n) z := by
    refine .of_norm_bounded ((hsum_v.mul_left M).mul_left (2 * Real.pi)) fun n ↦ ?_
    have hle : ‖∫ z in (0 : ℝ)..(2 * Real.pi), (h n) z‖ ≤
        (M * ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n)) * |2 * Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ by
        change |(f n) z * iteratedDeriv 2 (evalCos v) z| ≤ _
        rw [abs_mul]
        calc |(f n) z| * |iteratedDeriv 2 (evalCos v) z|
            ≤ ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) * M :=
              mul_le_mul (hfnz_bd n z) (hM z (Set.uIoc_subset_uIcc hz)) (abs_nonneg _)
                (by positivity)
          _ = M * ((n : ℝ) ^ 2 * |v n| * (1 / 2 : ℝ) ^ n) := by ring
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
    linarith
  rw [show (Real.pi⁻¹ * 2⁻¹) * ∑' i : ℕ, ∫ z in (0 : ℝ)..(2 * Real.pi), (h i) z =
      ∑' i : ℕ, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (h i) z by
    have heq : (Real.pi⁻¹ * 2⁻¹ : ℝ) = 1 / (2 * Real.pi) := by ring
    rw [heq, (hsi_h.tsum_mul_left (1 / (2 * Real.pi))).symm]]
  congr 1; ext n
  have hhn : (fun z ↦ (h n) z) =
      fun z ↦ (-((n : ℝ) ^ 2 * v n * (1 / 2 : ℝ) ^ n)) *
        (iteratedDeriv 2 (evalCos v) z * Real.cos (n * z)) :=
    funext fun z ↦ by dsimp [h, f]; ring
  rw [hhn, intervalIntegral.integral_const_mul,
    show (1 / (2 * Real.pi)) * ((-((n : ℝ) ^ 2 * v n * (1 / 2 : ℝ) ^ n)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 (evalCos v) z * Real.cos (n * z)) =
      (-((n : ℝ) ^ 2 * v n * (1 / 2 : ℝ) ^ n)) * ((1 / (2 * Real.pi)) *
        ∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 (evalCos v) z * Real.cos (n * z)) by ring,
    hproj n]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp [hn0]; ring

private lemma tsum_nat_split_one {f : ℕ → ℝ} (hf : Summable f) :
    ∑' n : ℕ, f n = f 1 + ∑' m : {n : ℕ // n ≠ 1}, f m.1 := by
  let S : Set ℕ := {n : ℕ | n ≠ 1}
  have hf_add := (hf.tsum_subtype_add_tsum_subtype_compl S).symm
  have hS_compl : (∑' m : ↥Sᶜ, f m.1) = f 1 := by
    refine tsum_eq_single (⟨1, by simp [S]⟩ : ↥Sᶜ) fun ⟨n, hn⟩ hne ↦ ?_
    exfalso; apply hne; ext
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hn
    exact hn
  rw [hS_compl] at hf_add
  change ∑' n : ℕ, f n = (∑' m : {n : ℕ // n ≠ 1}, f m.1) + f 1 at hf_add
  linarith

/-- Exact Parseval identity equating `periodicAction` of the witness orbit to
`ε⁴ * witnessActionScaled ε t s₂ κ w`. -/
theorem periodicAction_witness_eq (ε t s₂ κ : ℝ) (w : CosWienerPerp) :
    periodicAction (2 + ε ^ 4 * s₂) (1 + ε ^ 2 * κ)
        (fun z ↦ ε * t * (Real.cos z + ε ^ 4 * evalCosPerp w z)) =
      ε ^ 4 * witnessActionScaled ε t s₂ κ w := by
  let k := 1 + ε ^ 2 * κ
  let σ := 2 + ε ^ 4 * s₂
  let v : CosWiener := e1Cos + (ε ^ 4) • perpToCosWiener w
  have hv_eval : ∀ y, evalCos v y = Real.cos y + ε ^ 4 * evalCosPerp w y := fun y ↦ by
    dsimp [v]
    rw [evalCos_add, evalCos_smul, evalCos_e1Cos, evalCos_perpToCosWiener]
  have hu_eq : (fun y ↦ ε * t * (Real.cos y + ε ^ 4 * evalCosPerp w y)) =
      fun y ↦ (ε * t) * evalCos v y := funext fun y ↦ by rw [hv_eval y]
  have hv_cd : ContDiff ℝ ∞ (evalCos v) := contDiff_evalCos v
  have hu_cd : ContDiff ℝ ∞ (fun y ↦ (ε * t) * evalCos v y) := contDiff_const.mul hv_cd
  have h1 : IntervalIntegrable (fun z ↦ deriv (fun y ↦ (ε * t) * evalCos v y) z ^ 2) volume 0
      (2 * Real.pi) :=
    ((hu_cd.continuous_deriv (by simp)).pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun z ↦ iteratedDeriv 2 (fun y ↦ (ε * t) * evalCos v y) z ^ 2)
      volume 0 (2 * Real.pi) :=
    ((hu_cd.continuous_iteratedDeriv 2 (by simp)).pow 2).intervalIntegrable _ _
  rw [hu_eq, periodicAction_eq_periodicInnerProd h1 h2]
  have hd1 : deriv (fun y ↦ (ε * t) * evalCos v y) =
      fun z ↦ (ε * t) * deriv (evalCos v) z := funext fun z ↦
    deriv_const_mul (ε * t) (hv_cd.differentiable (by simp)).differentiableAt
  have hd2 : iteratedDeriv 2 (fun y ↦ (ε * t) * evalCos v y) =
      fun z ↦ (ε * t) * iteratedDeriv 2 (evalCos v) z := funext fun z ↦
    iteratedDeriv_const_mul_field (ε * t) (evalCos v)
  have hip1 : periodicInnerProd (fun z ↦ (ε * t) * deriv (evalCos v) z)
      (fun z ↦ (ε * t) * deriv (evalCos v) z) =
      (ε * t) ^ 2 * periodicInnerProd (deriv (evalCos v)) (deriv (evalCos v)) := by
    rw [periodicInnerProd_apply, periodicInnerProd_apply]
    have hfn : (fun z ↦ ((ε * t) * deriv (evalCos v) z) * ((ε * t) * deriv (evalCos v) z)) =
        fun z ↦ (ε * t) ^ 2 * (deriv (evalCos v) z * deriv (evalCos v) z) := funext fun z ↦ by ring
    rw [hfn, intervalIntegral.integral_const_mul]
    ring
  have hip2 : periodicInnerProd (fun z ↦ (ε * t) * iteratedDeriv 2 (evalCos v) z)
      (fun z ↦ (ε * t) * iteratedDeriv 2 (evalCos v) z) =
      (ε * t) ^ 2 *
        periodicInnerProd (iteratedDeriv 2 (evalCos v)) (iteratedDeriv 2 (evalCos v)) := by
    rw [periodicInnerProd_apply, periodicInnerProd_apply]
    have hfn : (fun z ↦ ((ε * t) * iteratedDeriv 2 (evalCos v) z) *
        ((ε * t) * iteratedDeriv 2 (evalCos v) z)) =
        fun z ↦ (ε * t) ^ 2 *
          (iteratedDeriv 2 (evalCos v) z * iteratedDeriv 2 (evalCos v) z) := funext fun z ↦ by
      ring
    rw [hfn, intervalIntegral.integral_const_mul]
    ring
  rw [hd1, hd2, hip1, hip2, periodicInnerProd_deriv_evalCos_sq v,
    periodicInnerProd_deriv2_evalCos_sq v]
  have hsum1 : Summable fun n : ℕ ↦
      (1 / 2 : ℝ) * (n : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * v n ^ 2 := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 2
      (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).mul_left ((1 / 2 : ℝ) * ‖v‖ ^ 2)
    refine .of_norm_bounded hs fun n ↦ ?_
    have hv_le : |v n| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) v n
    have h14 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hv_sq : v n ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs (v n)]
      exact pow_le_pow_left₀ (abs_nonneg _) hv_le 2
    calc (1 / 2 : ℝ) * (n : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * v n ^ 2
        = (1 / 2 : ℝ) * v n ^ 2 * ((n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n) := by rw [h14]; ring
      _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 * ((n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_sq (by norm_num)) (by positivity)
  have hsum2 : Summable fun n : ℕ ↦
      (if n = 0 then 0 else (1 / 2 : ℝ)) * (n : ℝ) ^ 4 * ((1 / 2 : ℝ) ^ n) ^ 2 * v n ^ 2 := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 4
      (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).mul_left ((1 / 2 : ℝ) * ‖v‖ ^ 2)
    refine .of_norm_bounded hs fun n ↦ ?_
    have hv_le : |v n| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) v n
    have hv_sq : v n ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs (v n)]
      exact pow_le_pow_left₀ (abs_nonneg _) hv_le 2
    have h14 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hif : (if n = 0 then (0 : ℝ) else 1 / 2) ≤ 1 / 2 := by split_ifs <;> norm_num
    calc (if n = 0 then (0 : ℝ) else 1 / 2) * (n : ℝ) ^ 4 * ((1 / 2 : ℝ) ^ n) ^ 2 * v n ^ 2
        ≤ (1 / 2 : ℝ) * v n ^ 2 * ((n : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n) := by
          rw [h14]
          calc _ = (if n = 0 then (0 : ℝ) else 1 / 2) * v n ^ 2 *
                ((n : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n) := by ring
            _ ≤ (1 / 2 : ℝ) * v n ^ 2 * ((n : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n) := by gcongr
      _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 * ((n : ℝ) ^ 4 * (1 / 4 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_sq (by norm_num)) (by positivity)
  rw [tsum_nat_split_one hsum1, tsum_nat_split_one hsum2]
  have hv1 : v 1 = 2 := by
    dsimp [v]; change e1Cos 1 + ε ^ 4 * perpToCosWiener w 1 = 2
    rw [e1Cos_apply_one, perpToCosWiener_apply_one]; ring
  have hvm : ∀ m : {n : ℕ // n ≠ 1}, v m.1 = ε ^ 4 * w m := fun m ↦ by
    dsimp [v]; change e1Cos m.1 + ε ^ 4 * perpToCosWiener w m.1 = ε ^ 4 * w m
    rw [e1Cos_apply_ne m.2, perpToCosWiener_apply_ne m.2]; ring
  have hn1 : ‖perpDerivL2 w‖ ^ 2 =
      ∑' m : {n : ℕ // n ≠ 1},
        (1 / 2 : ℝ) * (m.1 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * w m ^ 2 := by
    rw [lp2_norm_sq_eq_tsum (perpDerivL2 w)]
    congr 1; ext m
    change |Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m.1 * w m| ^ 2 = _
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hn2 : ‖perpSecondDerivL2 w‖ ^ 2 =
      ∑' m : {n : ℕ // n ≠ 1},
        (1 / 2 : ℝ) * (m.1 : ℝ) ^ 4 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * w m ^ 2 := by
    rw [lp2_norm_sq_eq_tsum (perpSecondDerivL2 w)]
    congr 1; ext m
    change |Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m.1 * w m| ^ 2 = _
    rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hp1 : ∑' m : {n : ℕ // n ≠ 1},
      (1 / 2 : ℝ) * (m.1 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * v m.1 ^ 2 =
      ε ^ 8 * ‖perpDerivL2 w‖ ^ 2 := by
    have hsum_l2 : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖perpDerivL2 w m‖ ^ 2 := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      simpa [h2, Real.rpow_ofNat] using (perpDerivL2 w).2.summable
    have hsum_eq : Summable fun m : {n : ℕ // n ≠ 1} ↦
        (1 / 2 : ℝ) * (m.1 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * w m ^ 2 := by
      convert hsum_l2 using 1; ext m
      change _ = |Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ m.1 * w m| ^ 2
      rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hn1, ← hsum_eq.tsum_mul_left (ε ^ 8)]
    congr 1; ext m
    rw [hvm m]; ring
  have hp2 : ∑' m : {n : ℕ // n ≠ 1},
      (if m.1 = 0 then 0 else (1 / 2 : ℝ)) * (m.1 : ℝ) ^ 4 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * v m.1 ^ 2 =
      ε ^ 8 * ‖perpSecondDerivL2 w‖ ^ 2 := by
    have hsum_l2 : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖perpSecondDerivL2 w m‖ ^ 2 := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      simpa [h2, Real.rpow_ofNat] using (perpSecondDerivL2 w).2.summable
    have hsum_eq : Summable fun m : {n : ℕ // n ≠ 1} ↦
        (1 / 2 : ℝ) * (m.1 : ℝ) ^ 4 * ((1 / 2 : ℝ) ^ m.1) ^ 2 * w m ^ 2 := by
      convert hsum_l2 using 1; ext m
      change _ = |Real.sqrt (1 / 2 : ℝ) * (m.1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m.1 * w m| ^ 2
      rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hn2, ← hsum_eq.tsum_mul_left (ε ^ 8)]
    congr 1; ext m
    rw [hvm m]
    by_cases hm0 : m.1 = 0
    · simp [hm0]
    · simp [hm0]; ring
  rw [hp1, hp2, hv1]
  dsimp [witnessActionScaled, k, σ]
  simp only [Nat.cast_one, one_pow, mul_one]
  ring

end WitnessAction

end Papers.arxiv_2602_05680
