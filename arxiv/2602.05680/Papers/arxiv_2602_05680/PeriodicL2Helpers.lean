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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_05680.CosineWiener
public import Papers.arxiv_2602_05680.FloquetJordan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sets.Compacts

/-!
# Periodic `L²` Inner-Product Inequalities and Cosine-Wiener Sup Bounds

Provides `cosSP`, `sinSP`, exact trigonometric moment identities on `[0, 2π]`, Cauchy–Schwarz
and sup-norm `L²` inequalities for `periodicInnerProd` and `periodicBilinForm`, odd-periodic
vanishing, orthogonality of `evalCosPerp` to `cos`, and the uniform `C⁰` bound for `evalCosPerp`.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

/-- Canonical `SmoothPeriodic` element `cos z`. -/
noncomputable def cosSP : SmoothPeriodic :=
  ⟨Real.cos, mem_smoothPeriodic.mpr ⟨Real.contDiff_cos, Real.cos_periodic⟩⟩

/-- Canonical `SmoothPeriodic` element `sin z`. -/
noncomputable def sinSP : SmoothPeriodic :=
  ⟨Real.sin, mem_smoothPeriodic.mpr ⟨Real.contDiff_sin, Real.sin_periodic⟩⟩

@[simp] theorem cosSP_apply (z : ℝ) : cosSP.1 z = Real.cos z := by rfl

@[simp] theorem sinSP_apply (z : ℝ) : sinSP.1 z = Real.sin z := by rfl

/-- `periodicInnerProd Real.cos Real.cos = 1 / 2`. -/
theorem periodicInnerProd_cos_cos : periodicInnerProd Real.cos Real.cos = 1 / 2 := by
  let F : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z + (1 / 4 : ℝ) * Real.sin (2 * z)
  have hF : ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (Real.cos z * Real.cos z) z := fun z _ ↦ by
    have hid : HasDerivAt (fun w : ℝ ↦ (2 : ℝ) * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun w : ℝ ↦ Real.sin (2 * w)) (Real.cos (2 * z) * 2) z :=
      (Real.hasDerivAt_sin (2 * z)).comp z hid
    have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w) (1 / 2 : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℝ)
    have hsum : HasDerivAt F ((1 / 2 : ℝ) + (1 / 4 : ℝ) * (Real.cos (2 * z) * 2)) z :=
      h1.add (hsin.const_mul (1 / 4 : ℝ))
    refine hsum.congr_deriv ?_
    rw [Real.cos_two_mul]; ring
  have hint : IntervalIntegrable (fun z ↦ Real.cos z * Real.cos z) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.mul Real.continuous_cos).intervalIntegrable _ _
  rw [periodicInnerProd_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 4
  simp only [F, mul_zero, Real.sin_zero, h4pi, add_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- `periodicInnerProd Real.sin Real.sin = 1 / 2`. -/
theorem periodicInnerProd_sin_sin : periodicInnerProd Real.sin Real.sin = 1 / 2 := by
  let F : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z - (1 / 4 : ℝ) * Real.sin (2 * z)
  have hF : ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (Real.sin z * Real.sin z) z := fun z _ ↦ by
    have hid : HasDerivAt (fun w : ℝ ↦ (2 : ℝ) * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun w : ℝ ↦ Real.sin (2 * w)) (Real.cos (2 * z) * 2) z :=
      (Real.hasDerivAt_sin (2 * z)).comp z hid
    have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w) (1 / 2 : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul (1 / 2 : ℝ)
    have hsum : HasDerivAt F ((1 / 2 : ℝ) - (1 / 4 : ℝ) * (Real.cos (2 * z) * 2)) z :=
      h1.sub (hsin.const_mul (1 / 4 : ℝ))
    refine hsum.congr_deriv ?_
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq z]
  have hint : IntervalIntegrable (fun z ↦ Real.sin z * Real.sin z) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_sin).intervalIntegrable _ _
  rw [periodicInnerProd_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 4
  simp only [F, mul_zero, Real.sin_zero, h4pi, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- `periodicInnerProd Real.cos Real.sin = 0`. -/
theorem periodicInnerProd_cos_sin : periodicInnerProd Real.cos Real.sin = 0 := by
  let F : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.sin z ^ 2
  have hF : ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (Real.cos z * Real.sin z) z := fun z _ ↦ by
    have hs := ((Real.hasDerivAt_sin z).pow 2).const_mul (1 / 2 : ℝ)
    refine hs.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun z ↦ Real.cos z * Real.sin z) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _
  rw [periodicInnerProd_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F, Real.sin_two_pi]

/-- `periodicInnerProd (fun z ↦ Real.cos z ^ 2) (fun z ↦ Real.cos z ^ 2) = 3 / 8`. -/
theorem periodicInnerProd_cos_pow4 :
    periodicInnerProd (fun z ↦ Real.cos z ^ 2) (fun z ↦ Real.cos z ^ 2) = 3 / 8 := by
  let F : ℝ → ℝ := fun z ↦
    (3 / 8 : ℝ) * z + (1 / 4 : ℝ) * Real.sin (2 * z) + (1 / 32 : ℝ) * Real.sin (4 * z)
  have hF : ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (Real.cos z ^ 2 * Real.cos z ^ 2) z := fun z _ ↦ by
    have hid2 : HasDerivAt (fun w : ℝ ↦ (2 : ℝ) * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have hs2 : HasDerivAt (fun w : ℝ ↦ Real.sin (2 * w)) (Real.cos (2 * z) * 2) z :=
      (Real.hasDerivAt_sin (2 * z)).comp z hid2
    have hid4 : HasDerivAt (fun w : ℝ ↦ (4 : ℝ) * w) 4 z := by
      simpa using (hasDerivAt_id z).const_mul (4 : ℝ)
    have hs4 : HasDerivAt (fun w : ℝ ↦ Real.sin (4 * w)) (Real.cos (4 * z) * 4) z :=
      (Real.hasDerivAt_sin (4 * z)).comp z hid4
    have h1 : HasDerivAt (fun w : ℝ ↦ (3 / 8 : ℝ) * w) (3 / 8 : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul (3 / 8 : ℝ)
    have hd := (h1.add (hs2.const_mul (1 / 4 : ℝ))).add (hs4.const_mul (1 / 32 : ℝ))
    refine hd.congr_deriv ?_
    have h4 : Real.cos (4 * z) = 2 * Real.cos (2 * z) ^ 2 - 1 := by
      rw [show (4 : ℝ) * z = 2 * (2 * z) by ring, Real.cos_two_mul]
    rw [h4, Real.cos_two_mul]; ring
  have hint : IntervalIntegrable (fun z ↦ Real.cos z ^ 2 * Real.cos z ^ 2) volume 0
      (2 * Real.pi) :=
    ((Real.continuous_cos.pow 2).mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  rw [periodicInnerProd_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 4
  have h8pi : Real.sin (4 * (2 * Real.pi)) = 0 := by
    rw [show (4 : ℝ) * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 8
  simp only [F, mul_zero, Real.sin_zero, h4pi, h8pi, add_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- `periodicInnerProd (fun z ↦ Real.cos z ^ 3) (fun z ↦ Real.cos z ^ 3) = 5 / 16`. -/
theorem periodicInnerProd_cos_pow6 :
    periodicInnerProd (fun z ↦ Real.cos z ^ 3) (fun z ↦ Real.cos z ^ 3) = 5 / 16 := by
  let F : ℝ → ℝ := fun z ↦
    (5 / 16 : ℝ) * z + (15 / 64 : ℝ) * Real.sin (2 * z) +
      (3 / 64 : ℝ) * Real.sin (4 * z) + (1 / 192 : ℝ) * Real.sin (6 * z)
  have hF : ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
      HasDerivAt F (Real.cos z ^ 3 * Real.cos z ^ 3) z := fun z _ ↦ by
    have hid2 : HasDerivAt (fun w : ℝ ↦ (2 : ℝ) * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
    have hs2 : HasDerivAt (fun w : ℝ ↦ Real.sin (2 * w)) (Real.cos (2 * z) * 2) z :=
      (Real.hasDerivAt_sin (2 * z)).comp z hid2
    have hid4 : HasDerivAt (fun w : ℝ ↦ (4 : ℝ) * w) 4 z := by
      simpa using (hasDerivAt_id z).const_mul (4 : ℝ)
    have hs4 : HasDerivAt (fun w : ℝ ↦ Real.sin (4 * w)) (Real.cos (4 * z) * 4) z :=
      (Real.hasDerivAt_sin (4 * z)).comp z hid4
    have hid6 : HasDerivAt (fun w : ℝ ↦ (6 : ℝ) * w) 6 z := by
      simpa using (hasDerivAt_id z).const_mul (6 : ℝ)
    have hs6 : HasDerivAt (fun w : ℝ ↦ Real.sin (6 * w)) (Real.cos (6 * z) * 6) z :=
      (Real.hasDerivAt_sin (6 * z)).comp z hid6
    have h1 : HasDerivAt (fun w : ℝ ↦ (5 / 16 : ℝ) * w) (5 / 16 : ℝ) z := by
      simpa using (hasDerivAt_id z).const_mul (5 / 16 : ℝ)
    have hd := ((h1.add (hs2.const_mul (15 / 64 : ℝ))).add
      (hs4.const_mul (3 / 64 : ℝ))).add (hs6.const_mul (1 / 192 : ℝ))
    refine hd.congr_deriv ?_
    have h4 : Real.cos (4 * z) = 2 * Real.cos (2 * z) ^ 2 - 1 := by
      rw [show (4 : ℝ) * z = 2 * (2 * z) by ring, Real.cos_two_mul]
    have h6 : Real.cos (6 * z) = 4 * Real.cos (2 * z) ^ 3 - 3 * Real.cos (2 * z) := by
      rw [show (6 : ℝ) * z = 3 * (2 * z) by ring, Real.cos_three_mul]
    rw [h4, h6, Real.cos_two_mul]; ring
  have hint : IntervalIntegrable (fun z ↦ Real.cos z ^ 3 * Real.cos z ^ 3) volume 0
      (2 * Real.pi) :=
    ((Real.continuous_cos.pow 3).mul (Real.continuous_cos.pow 3)).intervalIntegrable _ _
  rw [periodicInnerProd_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 4
  have h8pi : Real.sin (4 * (2 * Real.pi)) = 0 := by
    rw [show (4 : ℝ) * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 8
  have h12pi : Real.sin (6 * (2 * Real.pi)) = 0 := by
    rw [show (6 : ℝ) * (2 * Real.pi) = ((12 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi 12
  simp only [F, mul_zero, Real.sin_zero, h4pi, h8pi, h12pi, add_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

private lemma integral_cos_mul_cos_nat_eq_zero {n : ℕ} (hn : n ≠ 1) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * z) * Real.cos z = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hint : IntervalIntegrable Real.cos volume 0 (2 * Real.pi) :=
      Real.continuous_cos.intervalIntegrable _ _
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ Real.hasDerivAt_sin z) hint, Real.sin_two_pi, Real.sin_zero, sub_self]
  · have hge2 : 2 ≤ n := by omega
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      positivity
    let F : ℝ → ℝ := fun z ↦
      Real.sin (((n + 1 : ℕ) : ℝ) * z) / (2 * ((n + 1 : ℕ) : ℝ)) +
        Real.sin (((n - 1 : ℕ) : ℝ) * z) / (2 * ((n - 1 : ℕ) : ℝ))
    have hF : ∀ z ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt F (Real.cos ((n : ℝ) * z) * Real.cos z) z := fun z _ ↦ by
      have hid1 : HasDerivAt (fun w : ℝ ↦ ((n + 1 : ℕ) : ℝ) * w) ((n + 1 : ℕ) : ℝ) z := by
        simpa using (hasDerivAt_id z).const_mul ((n + 1 : ℕ) : ℝ)
      have hs1 : HasDerivAt (fun w : ℝ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * w))
          (Real.cos (((n + 1 : ℕ) : ℝ) * z) * ((n + 1 : ℕ) : ℝ)) z :=
        (Real.hasDerivAt_sin _).comp z hid1
      have hid2 : HasDerivAt (fun w : ℝ ↦ ((n - 1 : ℕ) : ℝ) * w) ((n - 1 : ℕ) : ℝ) z := by
        simpa using (hasDerivAt_id z).const_mul ((n - 1 : ℕ) : ℝ)
      have hs2 : HasDerivAt (fun w : ℝ ↦ Real.sin (((n - 1 : ℕ) : ℝ) * w))
          (Real.cos (((n - 1 : ℕ) : ℝ) * z) * ((n - 1 : ℕ) : ℝ)) z :=
        (Real.hasDerivAt_sin _).comp z hid2
      have hdiv := (hs1.div_const (2 * ((n + 1 : ℕ) : ℝ))).add
        (hs2.div_const (2 * ((n - 1 : ℕ) : ℝ)))
      refine hdiv.congr_deriv ?_
      have h1 : Real.cos (((n + 1 : ℕ) : ℝ) * z) =
          Real.cos ((n : ℝ) * z) * Real.cos z - Real.sin ((n : ℝ) * z) * Real.sin z := by
        rw [show ((n + 1 : ℕ) : ℝ) * z = (n : ℝ) * z + z by push_cast; ring, Real.cos_add]
      have h2 : Real.cos (((n - 1 : ℕ) : ℝ) * z) =
          Real.cos ((n : ℝ) * z) * Real.cos z + Real.sin ((n : ℝ) * z) * Real.sin z := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : 1 ≤ n := by omega
          rw [Nat.cast_sub this]; norm_num
        rw [hcast, show ((n : ℝ) - 1) * z = (n : ℝ) * z - z by ring, Real.cos_sub]
      rw [h1, h2]
      field_simp [hn1_pos.ne', hnm1_pos.ne']
      ring
    have hint : IntervalIntegrable (fun z ↦ Real.cos ((n : ℝ) * z) * Real.cos z)
        volume 0 (2 * Real.pi) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hs1 : Real.sin (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * (n + 1))
    have hs2 : Real.sin (((n - 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show ((n - 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (n - 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * (n - 1))
    dsimp only [F]
    rw [mul_zero, mul_zero, Real.sin_zero, hs1, hs2]
    norm_num

/-- Every `evalCosPerp b` is `L²`-orthogonal to `Real.cos` on `[0, 2π]`. -/
theorem periodicInnerProd_cos_evalCosPerp (b : CosWienerPerp) :
    periodicInnerProd Real.cos (evalCosPerp b) = 0 := by
  let a : CosWiener := perpToCosWiener b
  have ha1 : a 1 = 0 := perpToCosWiener_apply_one b
  have heval : evalCosPerp b = evalCos a := funext fun z ↦ (evalCos_perpToCosWiener b z).symm
  rw [heval, periodicInnerProd_apply]
  let f : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun z ↦ Real.cos z * (a n * (1 / 2 : ℝ) ^ n * Real.cos ((n : ℝ) * z)),
      Real.continuous_cos.mul
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))⟩
  have hsum_a : Summable fun n : ℕ ↦ |a n| := by simpa using a.2.summable
  have hf_bd : ∀ n z, |(f n) z| ≤ |a n| := fun n z ↦ by
    change |Real.cos z * (a n * (1 / 2 : ℝ) ^ n * Real.cos ((n : ℝ) * z))| ≤ |a n|
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
    calc |Real.cos z| * (|a n| * (1 / 2 : ℝ) ^ n * |Real.cos ((n : ℝ) * z)|)
        ≤ 1 * (|a n| * 1 * 1) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact pow_le_one₀ (by norm_num) (by norm_num)
          · exact Real.abs_cos_le_one _
      _ = |a n| := by ring
  have hsum_f : Summable fun n ↦
      ‖(f n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ := by
    refine hsum_a.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [ContinuousMap.norm_le _ (abs_nonneg _)]
    intro z
    exact hf_bd n z
  have htsum : (fun z ↦ Real.cos z * evalCos a z) = fun z ↦ ∑' n : ℕ, (f n) z :=
    funext fun z ↦ by
      have hsz : Summable fun n : ℕ ↦ a n * (1 / 2 : ℝ) ^ n * Real.cos ((n : ℝ) * z) := by
        refine hsum_a.of_norm_bounded fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
        calc |a n| * (1 / 2 : ℝ) ^ n * |Real.cos ((n : ℝ) * z)|
            ≤ |a n| * 1 * 1 := by
              gcongr
              · exact pow_le_one₀ (by norm_num) (by norm_num)
              · exact Real.abs_cos_le_one _
          _ = |a n| := by ring
      rw [evalCos_apply]
      exact (hsz.tsum_mul_left (Real.cos z)).symm
  rw [htsum, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum_f]
  have hzero : ∀ n : ℕ, ∫ z in (0 : ℝ)..(2 * Real.pi), (f n) z = 0 := fun n ↦ by
    have hfn : (fun z ↦ (f n) z) =
        fun z ↦ (a n * (1 / 2 : ℝ) ^ n) * (Real.cos ((n : ℝ) * z) * Real.cos z) :=
      funext fun z ↦ by dsimp [f]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    by_cases hn1 : n = 1
    · subst hn1; simp [ha1]
    · rw [integral_cos_mul_cos_nat_eq_zero hn1, mul_zero]
  simp_rw [hzero, tsum_zero, mul_zero]

/-- Any continuous `2π`-periodic odd function has vanishing integral on `[0, 2π]`. -/
theorem intervalIntegral_eq_zero_of_periodic_odd {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_odd : ∀ z, g (-z) = -g z) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), g z = 0 := by
  have hi1 : IntervalIntegrable g volume 0 Real.pi := hg_cont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume Real.pi (2 * Real.pi) := hg_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hcomp : ∫ z in Real.pi..(2 * Real.pi), g z = -∫ u in (0 : ℝ)..Real.pi, g u := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun x ↦ g x) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    have hper_eq : (fun u ↦ g (2 * Real.pi - u)) = fun u ↦ -g u := funext fun u ↦ by
      have h1 : g (-u + 2 * Real.pi) = g (-u) := hg_per (-u)
      rw [show 2 * Real.pi - u = -u + 2 * Real.pi by ring, h1, hg_odd u]
    rw [hper_eq, intervalIntegral.integral_neg] at hsub
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    linarith
  rw [hcomp, add_neg_cancel]

/-- Even `C¹` function has odd derivative. -/
theorem deriv_odd_of_even {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_even : ∀ z, f (-z) = f z) (z : ℝ) :
    deriv f (-z) = -deriv f z := by
  have hd : HasDerivAt (fun w : ℝ ↦ f (-w)) (-deriv f (-z)) z := by
    have hcomp := (hf_diff (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    simpa [Function.comp_def, mul_neg_one] using hcomp
  have heq : (fun w : ℝ ↦ f (-w)) = f := funext hf_even
  rw [heq] at hd
  linarith [hd.unique (hf_diff z).hasDerivAt]

/-- Cauchy–Schwarz inequality for `periodicInnerProd` on continuous functions. -/
theorem periodicInnerProd_sq_le {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    periodicInnerProd a b ^ 2 ≤ periodicInnerProd a a * periodicInnerProd b b := by
  let A := periodicInnerProd a a
  let B := periodicInnerProd b b
  let C := periodicInnerProd a b
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * C + t ^ 2 * B := fun t ↦ by
    have hnn := periodicInnerProd_self_nonneg (fun z ↦ a z + t * b z)
    have haa : IntervalIntegrable (fun z ↦ a z * a z) volume 0 (2 * Real.pi) :=
      (ha.mul ha).intervalIntegrable _ _
    have hab : IntervalIntegrable (fun z ↦ a z * (t * b z)) volume 0 (2 * Real.pi) :=
      (ha.mul (continuous_const.mul hb)).intervalIntegrable _ _
    have hba : IntervalIntegrable (fun z ↦ t * b z * a z) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul hb).mul ha).intervalIntegrable _ _
    have hbb : IntervalIntegrable (fun z ↦ t * b z * (t * b z)) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul hb).mul (continuous_const.mul hb)).intervalIntegrable _ _
    have h1 : IntervalIntegrable (fun z ↦ a z * (a z + t * b z)) volume 0 (2 * Real.pi) :=
      (ha.mul (ha.add (continuous_const.mul hb))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun z ↦ t * b z * (a z + t * b z)) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul hb).mul (ha.add (continuous_const.mul hb))).intervalIntegrable _ _
    rw [periodicInnerProd_add_left h1 h2, periodicInnerProd_add_right haa hab,
      periodicInnerProd_add_right hba hbb, periodicInnerProd_smul_right,
      periodicInnerProd_smul_left, periodicInnerProd_smul_left, periodicInnerProd_smul_right,
      periodicInnerProd_comm b a] at hnn
    linarith
  have hB0 : 0 ≤ B := periodicInnerProd_self_nonneg b
  by_cases hB : B = 0
  · have hC : C = 0 := by
      by_contra hCne
      have hbad := hquad (-(A + 1) / (2 * C))
      rw [hB, mul_zero, add_zero] at hbad
      have hsimp : 2 * (-(A + 1) / (2 * C)) * C = -(A + 1) := by
        field_simp [hCne]
      rw [hsimp] at hbad
      linarith
    change C ^ 2 ≤ A * B
    rw [hB, hC, mul_zero]; norm_num
  · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
    have hmin := hquad (-C / B)
    have hmin' : 0 ≤ A - C ^ 2 / B := by
      have heq : A + 2 * (-C / B) * C + (-C / B) ^ 2 * B = A - C ^ 2 / B := by
        field_simp [hBpos.ne']; ring
      linarith
    have hmul : C ^ 2 / B ≤ A := by linarith
    exact (div_le_iff₀ hBpos).mp hmul

/-- Cauchy–Schwarz for `periodicBilinForm`. -/
theorem periodicBilinForm_sq_le (a b : SmoothPeriodic) :
    periodicBilinForm a b ^ 2 ≤ periodicBilinForm a a * periodicBilinForm b b := by
  simp only [periodicBilinForm_apply]
  exact periodicInnerProd_sq_le (smoothPeriodic_contDiff_nat a 0).continuous
    (smoothPeriodic_contDiff_nat b 0).continuous

/-- `L²` norm squared is bounded by the uniform sup norm squared. -/
theorem periodicInnerProd_self_le_sq {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f)
    (_hM0 : 0 ≤ M) (hM : ∀ z, |f z| ≤ M) :
    periodicInnerProd f f ≤ M ^ 2 := by
  rw [periodicInnerProd_apply]
  have hint1 : IntervalIntegrable (fun z ↦ f z * f z) volume 0 (2 * Real.pi) :=
    (hf.mul hf).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ M ^ 2) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hle : ∫ z in (0 : ℝ)..(2 * Real.pi), f z * f z ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun z _ ↦ ?_
    have hz : f z * f z = |f z| ^ 2 := by rw [sq_abs, sq]
    rw [hz]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM z) 2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  calc Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi), f z * f z
      ≤ Real.pi⁻¹ * 2⁻¹ * (2 * Real.pi * M ^ 2) := by
        gcongr
    _ = M ^ 2 := by field_simp [Real.pi_ne_zero]

/-- Multiplicative `L²` weight bound `‖g * a‖₂² ≤ M² ‖a‖₂²`. -/
theorem periodicInnerProd_mul_self_le {g a : ℝ → ℝ} {M : ℝ}
    (hg : Continuous g) (ha : Continuous a) (_hM0 : 0 ≤ M) (hM : ∀ z, |g z| ≤ M) :
    periodicInnerProd (fun z ↦ g z * a z) (fun z ↦ g z * a z) ≤
      M ^ 2 * periodicInnerProd a a := by
  rw [periodicInnerProd_apply, periodicInnerProd_apply]
  have hint1 : IntervalIntegrable (fun z ↦ g z * a z * (g z * a z)) volume 0 (2 * Real.pi) :=
    ((hg.mul ha).mul (hg.mul ha)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun z ↦ M ^ 2 * (a z * a z)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (ha.mul ha)).intervalIntegrable _ _
  have hle : ∫ z in (0 : ℝ)..(2 * Real.pi), g z * a z * (g z * a z) ≤
      ∫ z in (0 : ℝ)..(2 * Real.pi), M ^ 2 * (a z * a z) := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun z _ ↦ ?_
    have hz : g z * a z * (g z * a z) = |g z| ^ 2 * (a z * a z) := by
      rw [sq_abs]; ring
    rw [hz]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM z) 2)
      (mul_self_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hle
  calc Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi), g z * a z * (g z * a z)
      ≤ Real.pi⁻¹ * 2⁻¹ * (M ^ 2 * ∫ z in (0 : ℝ)..(2 * Real.pi), a z * a z) := by gcongr
    _ = M ^ 2 * (Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi), a z * a z) := by ring

/-- Weighted inner-product Cauchy–Schwarz `|⟨g * a, b⟩|² ≤ M² ‖a‖₂² ‖b‖₂²`. -/
theorem periodicInnerProd_mul_sq_le {g a b : ℝ → ℝ} {M : ℝ}
    (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) (hM0 : 0 ≤ M)
    (hM : ∀ z, |g z| ≤ M) :
    periodicInnerProd (fun z ↦ g z * a z) b ^ 2 ≤
      M ^ 2 * periodicInnerProd a a * periodicInnerProd b b := by
  have hcs := periodicInnerProd_sq_le (hg.mul ha) hb
  have hmul := periodicInnerProd_mul_self_le hg ha hM0 hM
  calc periodicInnerProd (fun z ↦ g z * a z) b ^ 2
      ≤ periodicInnerProd (fun z ↦ g z * a z) (fun z ↦ g z * a z) *
          periodicInnerProd b b := hcs
    _ ≤ (M ^ 2 * periodicInnerProd a a) * periodicInnerProd b b :=
          mul_le_mul_of_nonneg_right hmul (periodicInnerProd_self_nonneg b)
    _ = M ^ 2 * periodicInnerProd a a * periodicInnerProd b b := by ring

private def natEquivNeOne : ℕ ≃ {n : ℕ // n ≠ 1} where
  toFun
    | 0 => ⟨0, by omega⟩
    | k + 1 => ⟨k + 2, by omega⟩
  invFun m := if m.1 = 0 then 0 else m.1 - 1
  left_inv
    | 0 => rfl
    | k + 1 => by simp
  right_inv m := by
    rcases m with ⟨n, hn⟩
    rcases n with _ | _ | k
    · rfl
    · exact absurd rfl hn
    · rfl

/-- `‖perpToCosWiener c‖ ≤ ‖c‖` for `c : CosWienerPerp`. -/
theorem norm_perpToCosWiener_le (c : CosWienerPerp) :
    ‖perpToCosWiener c‖ ≤ ‖c‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one, Real.norm_eq_abs]
  have hc : Summable fun m : {n : ℕ // n ≠ 1} ↦ |c m| := by simpa using c.2.summable
  have ha : Summable fun n : ℕ ↦ |perpToCosWiener c n| := by
    simpa using (perpToCosWiener c).2.summable
  have h2 : ∑' n : ℕ, |perpToCosWiener c n| =
      |perpToCosWiener c 0| + |perpToCosWiener c 1| +
        ∑' k : ℕ, |perpToCosWiener c (k + 2)| := by
    rw [← ha.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : perpToCosWiener c 1 = 0 := perpToCosWiener_apply_one c
  have h0 : perpToCosWiener c 0 = c ⟨0, by omega⟩ := perpToCosWiener_apply_ne (by omega)
  have hk : ∀ k : ℕ, perpToCosWiener c (k + 2) = c ⟨k + 2, by omega⟩ :=
    fun k ↦ perpToCosWiener_apply_ne (by omega)
  simp only [h1, abs_zero, add_zero, h0, hk] at h2
  have hc_nat : Summable fun k : ℕ ↦ |c (natEquivNeOne k)| :=
    hc.comp_injective natEquivNeOne.injective
  have hsum_eq : ∑' m : {n : ℕ // n ≠ 1}, |c m| =
      |c ⟨0, by omega⟩| + ∑' k : ℕ, |c ⟨k + 2, by omega⟩| := by
    rw [← natEquivNeOne.tsum_eq (fun m ↦ |c m|), hc_nat.tsum_eq_zero_add]
    rfl
  linarith

/-- Uniform sup bound `|evalCosPerp b z| ≤ ‖b‖`. -/
theorem abs_evalCosPerp_le (b : CosWienerPerp) (z : ℝ) :
    |evalCosPerp b z| ≤ ‖b‖ := by
  rw [← evalCos_perpToCosWiener b z, ← evalCosCLM_apply z (perpToCosWiener b), ← Real.norm_eq_abs]
  calc ‖evalCosCLM z (perpToCosWiener b)‖
      ≤ ‖evalCosCLM z‖ * ‖perpToCosWiener b‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖perpToCosWiener b‖ := by
          gcongr
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
          rw [one_mul, evalCosCLM_apply, evalCos_apply]
          have hsum_a : Summable fun n : ℕ ↦ ‖a n‖ := by simpa using a.2.summable
          have hterm : ∀ n : ℕ,
              ‖a n * (1 / 2 : ℝ) ^ n * Real.cos ((n : ℝ) * z)‖ ≤ ‖a n‖ := fun n ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]
            calc |a n| * (1 / 2 : ℝ) ^ n * |Real.cos ((n : ℝ) * z)|
                ≤ |a n| * 1 * 1 := by
                  gcongr
                  · exact pow_le_one₀ (by norm_num) (by norm_num)
                  · exact Real.abs_cos_le_one _
              _ = |a n| := by ring
          have hts := norm_tsum_le_tsum_norm (hsum_a.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
          have hle := (hsum_a.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum
            hterm hsum_a
          have hnorm : ∑' n : ℕ, ‖a n‖ = ‖a‖ := by
            rw [lp.norm_eq_tsum_rpow (by norm_num)]
            simp
          linarith
    _ ≤ ‖b‖ := by
          rw [one_mul]
          exact norm_perpToCosWiener_le b

end Papers.arxiv_2602_05680
