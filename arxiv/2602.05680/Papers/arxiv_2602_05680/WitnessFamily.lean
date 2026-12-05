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
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness Periodic Orbit Family via Implicit Function Theorem

Constructs the genuine finite-amplitude `2π`-periodic solution family
`(κ(ε, t, s₂), w(ε, t, s₂))` of
`k⁴ u_{zzzz} + σ k² u_{zz} + u + (32/3) ε² u³ - (24/5) u⁵ = 0` with
`u(z) = ε t (cos z + ε⁴ w(z))`, `k = 1 + ε² κ`, `σ = 2 + ε⁴ s₂`:
1. Diagonal operators `diagD4, diagD2, diagD0, projPerp` on `CosWienerPerp` and `CosWiener`.
2. Quintic polynomial nonlinearity `witnessNL` and explicit expansion at `e₁ = 2 • basisCos 1`.
3. `ContDiffAt.implicitFunction` at `((0, 1, 6), (1/2, w₀))` solving `(F₁, F₂) = (0, 0)`.
4. Exact fourth-order ODE residual vanishing (`witness_rescaled_residual_zero`).
5. Exact polynomial/Parseval formula for `witnessActionScaled` (`periodicAction_witness_eq`).

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

section WitnessFamily

/-- `ℓ²` complement space for Parseval norms of `(evalCosPerp w)_z` and `(evalCosPerp w)_{zz}`. -/
abbrev CosL2Perp : Type := lp (fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 2

private lemma memℓp_perpScaled (c : {n : ℕ // n ≠ 1} → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ m, |c m| ≤ C) (b : CosWienerPerp) :
    Memℓp (fun m ↦ c m * b m) 1 := by
  refine memℓp_gen ?_
  have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
  simpa using (hb.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
    simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul (hc m) le_rfl (abs_nonneg _) hC

private noncomputable def perpDiagLM (c : {n : ℕ // n ≠ 1} → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ m, |c m| ≤ C) : CosWienerPerp →ₗ[ℝ] CosWienerPerp where
  toFun := fun b ↦ ⟨fun m ↦ c m * b m, memℓp_perpScaled c C hC hc b⟩
  map_add' := fun a b ↦ by
    ext m
    change c m * (a m + b m) = c m * a m + c m * b m
    ring
  map_smul' := fun r a ↦ by
    ext m
    change c m * (r * a m) = r * (c m * a m)
    ring

/-- Bounded diagonal multiplier on `CosWienerPerp` with `|c m| ≤ C`. -/
noncomputable def perpDiagCLM (c : {n : ℕ // n ≠ 1} → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ m, |c m| ≤ C) : CosWienerPerp →L[ℝ] CosWienerPerp :=
  LinearMap.mkContinuous (perpDiagLM c C hC hc) C fun b ↦ by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
    simp only [h1, one_div, inv_one, Real.rpow_one]
    have hb : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖b m‖ := by simpa using b.2.summable
    have hmul : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖perpDiagLM c C hC hc b m‖ := by
      simpa using (perpDiagLM c C hC hc b).2.summable
    rw [← Summable.tsum_mul_left C hb]
    refine hmul.tsum_le_tsum (fun m ↦ ?_) (hb.mul_left C)
    change |c m * b m| ≤ C * |b m|
    rw [abs_mul]
    exact mul_le_mul (hc m) le_rfl (abs_nonneg _) hC

@[simp] theorem perpDiagCLM_apply (c : {n : ℕ // n ≠ 1} → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ m, |c m| ≤ C) (b : CosWienerPerp) (m : {n : ℕ // n ≠ 1}) :
    perpDiagCLM c C hC hc b m = c m * b m := by
  change c m * b m = c m * b m
  rfl

private lemma resolvent_weight_bound (r : ℕ) (hr : r ≤ 4) (n : ℕ) :
    |(n : ℝ) ^ r / ((n : ℝ) ^ 4 + 1)| ≤ 1 := by
  have hden : 0 < (n : ℝ) ^ 4 + 1 := by positivity
  rw [abs_of_nonneg (by positivity), div_le_one hden]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hn1 : (n : ℝ) ≤ 1
  · calc (n : ℝ) ^ r ≤ 1 ^ r := pow_le_pow_left₀ hn0 hn1 r
      _ = 1 := one_pow r
      _ ≤ (n : ℝ) ^ 4 + 1 := by linarith [pow_nonneg hn0 4]
  · have hge : (1 : ℝ) ≤ (n : ℝ) := le_of_not_ge hn1
    calc (n : ℝ) ^ r ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hge hr
      _ ≤ (n : ℝ) ^ 4 + 1 := by linarith

/-- Multiplier `m ↦ m^4 / (m^4 + 1)` on `CosWienerPerp`. -/
noncomputable def diagD4 : CosWienerPerp →L[ℝ] CosWienerPerp :=
  perpDiagCLM (fun m ↦ (m.1 : ℝ) ^ 4 / ((m.1 : ℝ) ^ 4 + 1)) 1 zero_le_one
    (fun m ↦ resolvent_weight_bound 4 le_rfl m.1)

/-- Multiplier `m ↦ m^2 / (m^4 + 1)` on `CosWienerPerp`. -/
noncomputable def diagD2 : CosWienerPerp →L[ℝ] CosWienerPerp :=
  perpDiagCLM (fun m ↦ (m.1 : ℝ) ^ 2 / ((m.1 : ℝ) ^ 4 + 1)) 1 zero_le_one
    (fun m ↦ resolvent_weight_bound 2 (by norm_num) m.1)

/-- Multiplier `m ↦ 1 / (m^4 + 1)` on `CosWienerPerp`. -/
noncomputable def diagD0 : CosWienerPerp →L[ℝ] CosWienerPerp :=
  perpDiagCLM (fun m ↦ 1 / ((m.1 : ℝ) ^ 4 + 1)) 1 zero_le_one
    (fun m ↦ by simpa using resolvent_weight_bound 0 (by norm_num) m.1)

@[simp] theorem diagD4_apply (b : CosWienerPerp) (m : {n : ℕ // n ≠ 1}) :
    diagD4 b m = (m.1 : ℝ) ^ 4 / ((m.1 : ℝ) ^ 4 + 1) * b m := by
  change (m.1 : ℝ) ^ 4 / ((m.1 : ℝ) ^ 4 + 1) * b m = _
  rfl

@[simp] theorem diagD2_apply (b : CosWienerPerp) (m : {n : ℕ // n ≠ 1}) :
    diagD2 b m = (m.1 : ℝ) ^ 2 / ((m.1 : ℝ) ^ 4 + 1) * b m := by
  change (m.1 : ℝ) ^ 2 / ((m.1 : ℝ) ^ 4 + 1) * b m = _
  rfl

@[simp] theorem diagD0_apply (b : CosWienerPerp) (m : {n : ℕ // n ≠ 1}) :
    diagD0 b m = 1 / ((m.1 : ℝ) ^ 4 + 1) * b m := by
  change 1 / ((m.1 : ℝ) ^ 4 + 1) * b m = _
  rfl

private lemma memℓp_projPerp (a : CosWiener) :
    Memℓp (fun m : {n : ℕ // n ≠ 1} ↦ (1 / ((m.1 : ℝ) ^ 4 + 1)) * a m.1) 1 := by
  refine memℓp_gen ?_
  have ha : Summable fun n : ℕ ↦ ‖a n‖ := by simpa using a.2.summable
  have hsub : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖a m.1‖ :=
    ha.comp_injective Subtype.val_injective
  refine hsub.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
  simp only [h1, Real.rpow_one, Real.norm_eq_abs, abs_mul]
  have hw : |1 / ((m.1 : ℝ) ^ 4 + 1)| ≤ 1 := by
    simpa using resolvent_weight_bound 0 (by norm_num) m.1
  calc |1 / ((m.1 : ℝ) ^ 4 + 1)| * |a m.1| ≤ 1 * |a m.1| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = |a m.1| := one_mul _

private noncomputable def projPerpLM : CosWiener →ₗ[ℝ] CosWienerPerp where
  toFun := fun a ↦ ⟨fun m ↦ (1 / ((m.1 : ℝ) ^ 4 + 1)) * a m.1, memℓp_projPerp a⟩
  map_add' := fun a b ↦ by
    ext m
    change (1 / ((m.1 : ℝ) ^ 4 + 1)) * (a m.1 + b m.1) =
      (1 / ((m.1 : ℝ) ^ 4 + 1)) * a m.1 + (1 / ((m.1 : ℝ) ^ 4 + 1)) * b m.1
    ring
  map_smul' := fun r a ↦ by
    ext m
    change (1 / ((m.1 : ℝ) ^ 4 + 1)) * (r * a m.1) = r * ((1 / ((m.1 : ℝ) ^ 4 + 1)) * a m.1)
    ring

/-- Weighted projection `P_perp : CosWiener →L[ℝ] CosWienerPerp` dividing mode `m` by `m^4 + 1`. -/
noncomputable def projPerp : CosWiener →L[ℝ] CosWienerPerp :=
  LinearMap.mkContinuous projPerpLM 1 fun a ↦ by
    rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
    simp only [h1, one_div, inv_one, Real.rpow_one]
    have ha : Summable fun n : ℕ ↦ ‖a n‖ := by simpa using a.2.summable
    have hmul : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖projPerpLM a m‖ := by
      simpa using (projPerpLM a).2.summable
    have hsub : Summable fun m : {n : ℕ // n ≠ 1} ↦ ‖a m.1‖ :=
      ha.comp_injective Subtype.val_injective
    have hle1 : (∑' m : {n : ℕ // n ≠ 1}, ‖projPerpLM a m‖) ≤
        ∑' m : {n : ℕ // n ≠ 1}, ‖a m.1‖ := by
      refine hmul.tsum_le_tsum (fun m ↦ ?_) hsub
      change |1 / ((m.1 : ℝ) ^ 4 + 1) * a m.1| ≤ |a m.1|
      rw [abs_mul]
      have hw : |1 / ((m.1 : ℝ) ^ 4 + 1)| ≤ 1 := by
        simpa using resolvent_weight_bound 0 (by norm_num) m.1
      calc |1 / ((m.1 : ℝ) ^ 4 + 1)| * |a m.1| ≤ 1 * |a m.1| :=
            mul_le_mul_of_nonneg_right hw (abs_nonneg _)
        _ = |a m.1| := one_mul _
    exact hle1.trans
      (tsum_comp_le_tsum_of_inj ha (fun _ ↦ norm_nonneg _) Subtype.val_injective)

@[simp] theorem projPerp_apply (a : CosWiener) (m : {n : ℕ // n ≠ 1}) :
    projPerp a m = 1 / ((m.1 : ℝ) ^ 4 + 1) * a m.1 := by
  change 1 / ((m.1 : ℝ) ^ 4 + 1) * a m.1 = _
  rfl

/-- Fundamental harmonic `e₁ := 2 • basisCos 1` in `CosWiener` with `evalCos e₁ z = cos z`. -/
noncomputable def e1Cos : CosWiener :=
  (2 : ℝ) • basisCos 1

theorem evalCos_e1Cos (z : ℝ) : evalCos e1Cos z = Real.cos z := by
  rw [e1Cos, evalCos_smul, evalCos_basisCos]
  simp only [Nat.cast_one, one_mul]
  ring

@[simp] theorem e1Cos_apply_one : e1Cos 1 = 2 := by
  change (2 : ℝ) * basisCos 1 1 = 2
  simp

@[simp] theorem e1Cos_apply_ne {n : ℕ} (hn : n ≠ 1) : e1Cos n = 0 := by
  change (2 : ℝ) * basisCos 1 n = 0
  simp [hn]

/-- Quintic Wiener nonlinearity `nl(t, v) = (32/3) t² v³ - (24/5) t⁴ v⁵`. -/
noncomputable def witnessNL (t : ℝ) (v : CosWiener) : CosWiener :=
  let v2 := wMul v v
  let v3 := wMul v2 v
  let v5 := wMul v3 v2
  ((32 / 3 : ℝ) * t ^ 2) • v3 + (-(24 / 5 : ℝ) * t ^ 4) • v5

theorem evalCos_witnessNL (t : ℝ) (v : CosWiener) (z : ℝ) :
    evalCos (witnessNL t v) z =
      (32 / 3 : ℝ) * t ^ 2 * (evalCos v z) ^ 3 - (24 / 5 : ℝ) * t ^ 4 * (evalCos v z) ^ 5 := by
  dsimp only [witnessNL]
  simp_rw [evalCos_add, evalCos_smul, evalCos_wMul]
  ring

private lemma contDiff_witnessNL_gen (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : ℝ × CosWiener ↦ witnessNL p.1 p.2) := by
  have hv : ContDiff ℝ n (fun p : ℝ × CosWiener ↦ p.2) := contDiff_snd
  have ht : ContDiff ℝ n (fun p : ℝ × CosWiener ↦ p.1) := contDiff_fst
  have hv2 : ContDiff ℝ n (fun p : ℝ × CosWiener ↦ wMul p.2 p.2) :=
    wMul.isBoundedBilinearMap.contDiff.comp (hv.prodMk hv)
  have hv3 : ContDiff ℝ n (fun p : ℝ × CosWiener ↦ wMul (wMul p.2 p.2) p.2) :=
    wMul.isBoundedBilinearMap.contDiff.comp (hv2.prodMk hv)
  have hv5 : ContDiff ℝ n (fun p : ℝ × CosWiener ↦
      wMul (wMul (wMul p.2 p.2) p.2) (wMul p.2 p.2)) :=
    wMul.isBoundedBilinearMap.contDiff.comp (hv3.prodMk hv2)
  have ht2 : ContDiff ℝ n (fun p : ℝ × CosWiener ↦ (32 / 3 : ℝ) * p.1 ^ 2) :=
    contDiff_const.mul (ht.pow 2)
  have ht4 : ContDiff ℝ n (fun p : ℝ × CosWiener ↦ -(24 / 5 : ℝ) * p.1 ^ 4) :=
    contDiff_const.mul (ht.pow 4)
  exact (ht2.smul hv3).add (ht4.smul hv5)

theorem contDiff_witnessNL : ContDiff ℝ ∞ (fun p : ℝ × CosWiener ↦ witnessNL p.1 p.2) :=
  contDiff_witnessNL_gen ∞

/-! ### Explicit Mode Computation on `e₁` via Cosine Orthogonality -/

private lemma integral_cos_mul_cos_eq (n m : ℕ) :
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

private lemma evalCos_mode_proj (a : CosWiener) (m : ℕ) :
    (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), evalCos a z * Real.cos (m * z) =
      a m * (1 / 2 : ℝ) ^ m * (if m = 0 then 1 else 1 / 2) := by
  let f : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun z ↦ a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z) * Real.cos (m * z),
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))⟩
  have hbd : ∀ n, ‖(f n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ ≤
      |a n| := fun n ↦ by
    rw [ContinuousMap.norm_le _ (abs_nonneg _)]
    intro z
    change |a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z) * Real.cos (m * z)| ≤ |a n|
    have hhalf : |(1 / 2 : ℝ) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_mul, abs_mul, abs_mul]
    calc |a n| * |(1 / 2 : ℝ) ^ n| * |Real.cos (n * z)| * |Real.cos (m * z)|
        ≤ |a n| * 1 * 1 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = |a n| := by ring
  have hsum_f : Summable fun n ↦
      ‖(f n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : Compacts ℝ)‖ :=
    (by simpa using a.2.summable : Summable fun n ↦ |a n|).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hbd
  have htsum_eq : (fun z ↦ evalCos a z * Real.cos (m * z)) = fun z ↦ ∑' n : ℕ, (f n) z :=
    funext fun z ↦ by
      have hsum_z : Summable fun n : ℕ ↦ a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z) := by
        refine .of_norm_bounded (by simpa using a.2.summable) fun n ↦ ?_
        have hhalf : |(1 / 2 : ℝ) ^ n| ≤ 1 := by
          rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
        simp only [Real.norm_eq_abs, abs_mul]
        calc |a n| * |(1 / 2 : ℝ) ^ n| * |Real.cos (n * z)| ≤ |a n| * 1 * 1 := by
              gcongr; exact Real.abs_cos_le_one _
          _ = ‖a n‖ := by simp
      rw [evalCos_apply]
      exact (hsum_z.tsum_mul_right (Real.cos (m * z))).symm
  rw [htsum_eq, ← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum_f]
  have hterm : ∀ n, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (f n) z =
      if n = m then a m * (1 / 2 : ℝ) ^ m * (if m = 0 then 1 else 1 / 2) else 0 := fun n ↦ by
    have hfn : (fun z ↦ (f n) z) =
        fun z ↦ (a n * (1 / 2 : ℝ) ^ n) * (Real.cos (n * z) * Real.cos (m * z)) :=
      funext fun z ↦ by dsimp [f]; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      show (1 / (2 * Real.pi)) * (a n * (1 / 2 : ℝ) ^ n *
        ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (n * z) * Real.cos (m * z)) =
        (a n * (1 / 2 : ℝ) ^ n) * ((1 / (2 * Real.pi)) *
          ∫ z in (0 : ℝ)..(2 * Real.pi), Real.cos (n * z) * Real.cos (m * z)) by ring,
      integral_cos_mul_cos_eq]
    by_cases h : n = m
    · subst h; simp
    · simp [h]
  have hmul : (1 / (2 * Real.pi)) * ∑' n : ℕ, ∫ z in (0 : ℝ)..(2 * Real.pi), (f n) z =
      ∑' n : ℕ, (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), (f n) z := by
    have hsi : Summable fun n : ℕ ↦ ∫ z in (0 : ℝ)..(2 * Real.pi), (f n) z := by
      refine .of_norm_bounded (by
        have ha : Summable fun n ↦ |a n| := by simpa using a.2.summable
        exact ha.mul_left (2 * Real.pi)) fun n ↦ ?_
      have hle : ‖∫ z in (0 : ℝ)..(2 * Real.pi), (f n) z‖ ≤ |a n| * |2 * Real.pi - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun z _ ↦ by
          change |a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z) * Real.cos (m * z)| ≤ |a n|
          have hhalf : |(1 / 2 : ℝ) ^ n| ≤ 1 := by
            rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
          rw [abs_mul, abs_mul, abs_mul]
          calc |a n| * |(1 / 2 : ℝ) ^ n| * |Real.cos (n * z)| * |Real.cos (m * z)|
              ≤ |a n| * 1 * 1 * 1 := by
                gcongr
                · exact Real.abs_cos_le_one _
                · exact Real.abs_cos_le_one _
            _ = |a n| := by ring
      rw [sub_zero, abs_of_pos Real.two_pi_pos] at hle
      linarith
    exact (hsi.tsum_mul_left (1 / (2 * Real.pi))).symm
  rw [hmul]
  simp_rw [hterm]
  exact tsum_ite_eq m _

theorem evalCos_injective : Function.Injective evalCos := by
  intro a b hab
  ext m
  have h1 := evalCos_mode_proj a m
  have h2 := evalCos_mode_proj b m
  rw [hab] at h1
  have heq : a m * ((1 / 2 : ℝ) ^ m * (if m = 0 then 1 else 1 / 2)) =
      b m * ((1 / 2 : ℝ) ^ m * (if m = 0 then 1 else 1 / 2)) := by
    linarith [h1.symm.trans h2]
  have hpow : (1 / 2 : ℝ) ^ m ≠ 0 := by positivity
  have hfac : (if m = 0 then (1 : ℝ) else 1 / 2) ≠ 0 := by split_ifs <;> norm_num
  exact mul_right_cancel₀ (mul_ne_zero hpow hfac) heq

theorem witnessNL_one_e1Cos :
    witnessNL 1 e1Cos =
      (10 : ℝ) • basisCos 1 + (28 / 3 : ℝ) • basisCos 3 + (-(48 / 5 : ℝ)) • basisCos 5 := by
  apply evalCos_injective
  ext z
  rw [evalCos_witnessNL, evalCos_e1Cos, evalCos_add, evalCos_add, evalCos_smul, evalCos_smul,
    evalCos_smul, evalCos_basisCos, evalCos_basisCos, evalCos_basisCos]
  have hc3 : Real.cos (3 * z) = 4 * Real.cos z ^ 3 - 3 * Real.cos z := Real.cos_three_mul z
  have hc5 : Real.cos (5 * z) =
      16 * Real.cos z ^ 5 - 20 * Real.cos z ^ 3 + 5 * Real.cos z := by
    have hs : Real.sin z ^ 2 = 1 - Real.cos z ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq z]
    rw [show (5 : ℝ) * z = 3 * z + 2 * z by ring, Real.cos_add, hc3, Real.cos_two_mul,
      Real.sin_three_mul, Real.sin_two_mul]
    calc
      (4 * Real.cos z ^ 3 - 3 * Real.cos z) * (2 * Real.cos z ^ 2 - 1) -
          (3 * Real.sin z - 4 * Real.sin z ^ 3) * (2 * Real.sin z * Real.cos z)
          = (4 * Real.cos z ^ 3 - 3 * Real.cos z) * (2 * Real.cos z ^ 2 - 1) -
              (6 * Real.sin z ^ 2 - 8 * (Real.sin z ^ 2) ^ 2) * Real.cos z := by ring
      _ = (4 * Real.cos z ^ 3 - 3 * Real.cos z) * (2 * Real.cos z ^ 2 - 1) -
              (6 * (1 - Real.cos z ^ 2) - 8 * (1 - Real.cos z ^ 2) ^ 2) * Real.cos z := by rw [hs]
      _ = 16 * Real.cos z ^ 5 - 20 * Real.cos z ^ 3 + 5 * Real.cos z := by ring
  simp only [Nat.cast_one, Nat.cast_ofNat, one_pow, mul_one, one_mul]
  rw [hc3, hc5]
  ring

/-- Base point `w₀ = (-7/48) • single 3 + (1/60) • single 5` in `CosWienerPerp`. -/
noncomputable def w0Perp : CosWienerPerp :=
  (-(7 / 48 : ℝ)) • lp.single 1 ⟨3, by omega⟩ 1 +
    (1 / 60 : ℝ) • lp.single 1 ⟨5, by omega⟩ 1

@[simp] theorem w0Perp_apply_three : w0Perp ⟨3, by omega⟩ = -(7 / 48 : ℝ) := by
  change (-(7 / 48 : ℝ)) * lp.single (E := fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1 ⟨3, by omega⟩ 1
      ⟨3, by omega⟩ +
    (1 / 60 : ℝ) * lp.single (E := fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1 ⟨5, by omega⟩ 1
      ⟨3, by omega⟩ = -(7 / 48 : ℝ)
  have h53 : (⟨5, by omega⟩ : {n : ℕ // n ≠ 1}) ≠ ⟨3, by omega⟩ := by decide
  rw [lp.single_apply_self, lp.single_apply_ne 1 _ _ h53.symm]
  norm_num

@[simp] theorem w0Perp_apply_five : w0Perp ⟨5, by omega⟩ = 1 / 60 := by
  change (-(7 / 48 : ℝ)) * lp.single (E := fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1 ⟨3, by omega⟩ 1
      ⟨5, by omega⟩ +
    (1 / 60 : ℝ) * lp.single (E := fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1 ⟨5, by omega⟩ 1
      ⟨5, by omega⟩ = 1 / 60
  have h35 : (⟨3, by omega⟩ : {n : ℕ // n ≠ 1}) ≠ ⟨5, by omega⟩ := by decide
  rw [lp.single_apply_ne 1 _ _ h35.symm, lp.single_apply_self]
  norm_num

@[simp] theorem w0Perp_apply_other {m : {n : ℕ // n ≠ 1}} (h3 : m.1 ≠ 3) (h5 : m.1 ≠ 5) :
    w0Perp m = 0 := by
  have hm3 : m ≠ ⟨3, by omega⟩ := fun h ↦ h3 (congrArg Subtype.val h)
  have hm5 : m ≠ ⟨5, by omega⟩ := fun h ↦ h5 (congrArg Subtype.val h)
  change (-(7 / 48 : ℝ)) * lp.single (E := fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1 ⟨3, by omega⟩ 1 m +
    (1 / 60 : ℝ) * lp.single (E := fun _ : {n : ℕ // n ≠ 1} ↦ ℝ) 1 ⟨5, by omega⟩ 1 m = 0
  rw [lp.single_apply_ne 1 _ _ hm3, lp.single_apply_ne 1 _ _ hm5]
  ring

/-! ### Implicit Function Theorem Construction of `(κ(ε, t, s₂), w(ε, t, s₂))` -/

/-- Rescaled nonlinear map `(F₁, F₂)` whose zero set defines the periodic orbit family
`u(z) = ε t (cos z + ε⁴ evalCosPerp w z)` with `k = 1 + ε² κ` and `σ = 2 + ε⁴ s₂`. -/
noncomputable def witnessMap :
    (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) → ℝ × CosWienerPerp :=
  fun p ↦
    let ε := p.1.1
    let t := p.1.2.1
    let s₂ := p.1.2.2
    let κ := p.2.1
    let w := p.2.2
    let k := 1 + ε ^ 2 * κ
    let σ := 2 + ε ^ 4 * s₂
    let K := k ^ 2
    let v : CosWiener := e1Cos + (ε ^ 4) • perpToCosWiener w
    let nl : CosWiener := witnessNL t v
    let F₁ : ℝ := κ ^ 2 * (2 + ε ^ 2 * κ) ^ 2 - s₂ * (1 + ε ^ 2 * κ) ^ 2 + (1 / 2 : ℝ) * nl 1
    let F₂ : CosWienerPerp :=
      (K ^ 2) • diagD4 w - (σ * K) • diagD2 w + diagD0 w + projPerp nl
    (F₁, F₂)

theorem witnessMap_apply_fst (ε t s₂ κ : ℝ) (w : CosWienerPerp) :
    (witnessMap ((ε, t, s₂), (κ, w))).1 =
      κ ^ 2 * (2 + ε ^ 2 * κ) ^ 2 - s₂ * (1 + ε ^ 2 * κ) ^ 2 +
        (1 / 2 : ℝ) * (witnessNL t (e1Cos + (ε ^ 4) • perpToCosWiener w)) 1 := by rfl

private lemma witnessMap_analytic : ContDiff ℝ ω witnessMap := by
  let hε : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.1.1) :=
    contDiff_fst.comp contDiff_fst
  let ht : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  let hs2 : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  let hκ : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  let hw : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hk : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      1 + p.1.1 ^ 2 * p.2.1) :=
    contDiff_const.add ((hε.pow 2).mul hκ)
  have hσ : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      2 + p.1.1 ^ 4 * p.1.2.2) :=
    contDiff_const.add ((hε.pow 4).mul hs2)
  have hK : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      (1 + p.1.1 ^ 2 * p.2.1) ^ 2) := hk.pow 2
  have hv : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      e1Cos + (p.1.1 ^ 4) • perpToCosWiener p.2.2) :=
    contDiff_const.add ((hε.pow 4).smul (perpToCosWiener.contDiff.comp hw))
  have hnl : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      witnessNL p.1.2.1 (e1Cos + (p.1.1 ^ 4) • perpToCosWiener p.2.2)) :=
    (contDiff_witnessNL_gen ω).comp (ht.prodMk hv)
  have hnl1 : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 1)
        (witnessNL p.1.2.1 (e1Cos + (p.1.1 ^ 4) • perpToCosWiener p.2.2))) :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 1).contDiff.comp hnl
  have hF₁ : ContDiff ℝ ω (fun p ↦ (witnessMap p).1) := by
    have h2 : ContDiff ℝ ω (fun p : (ℝ × ℝ × ℝ) × (ℝ × CosWienerPerp) ↦
        2 + p.1.1 ^ 2 * p.2.1) :=
      contDiff_const.add ((hε.pow 2).mul hκ)
    exact (((hκ.pow 2).mul (h2.pow 2)).sub (hs2.mul (hk.pow 2))).add (contDiff_const.mul hnl1)
  have hF₂ : ContDiff ℝ ω (fun p ↦ (witnessMap p).2) := by
    exact ((((hK.pow 2).smul (diagD4.contDiff.comp hw)).sub
      ((hσ.mul hK).smul (diagD2.contDiff.comp hw))).add (diagD0.contDiff.comp hw)).add
      (projPerp.contDiff.comp hnl)
  exact hF₁.prodMk hF₂

private lemma witnessMap_contDiff : ContDiff ℝ ∞ witnessMap :=
  witnessMap_analytic.of_le le_top

private lemma d0Perp_lo (m : {n : ℕ // n ≠ 1}) :
    (9 / 17 : ℝ) ≤ ((m.1 : ℝ) ^ 2 - 1) ^ 2 / ((m.1 : ℝ) ^ 4 + 1) := by
  have hden : 0 < (m.1 : ℝ) ^ 4 + 1 := by positivity
  rw [le_div_iff₀ hden]
  have hn : m.1 = 0 ∨ 2 ≤ m.1 := by omega
  rcases hn with h0 | h2
  · simp [h0]; norm_num
  · have hm : (2 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast h2
    have hm2 : (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith
    have hid : 8 * (m.1 : ℝ) ^ 4 - 34 * (m.1 : ℝ) ^ 2 + 8 =
        (8 * (m.1 : ℝ) ^ 2 - 2) * ((m.1 : ℝ) ^ 2 - 4) := by ring
    have hpos : 0 ≤ (8 * (m.1 : ℝ) ^ 2 - 2) * ((m.1 : ℝ) ^ 2 - 4) := by nlinarith
    linarith

private lemma d0Perp_hi (m : {n : ℕ // n ≠ 1}) :
    ((m.1 : ℝ) ^ 2 - 1) ^ 2 / ((m.1 : ℝ) ^ 4 + 1) ≤ (1 : ℝ) := by
  have hden : 0 < (m.1 : ℝ) ^ 4 + 1 := by positivity
  rw [div_le_one hden]
  have hn : m.1 = 0 ∨ 2 ≤ m.1 := by omega
  rcases hn with h0 | h2
  · simp [h0]
  · have hm : (2 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast h2
    have hm2 : (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith
    linarith [show ((m.1 : ℝ) ^ 2 - 1) ^ 2 ≤ (m.1 : ℝ) ^ 4 + 1 by nlinarith]

private noncomputable def d0PerpCLE : CosWienerPerp ≃L[ℝ] CosWienerPerp :=
  diagPerpCLE (fun m ↦ ((m.1 : ℝ) ^ 2 - 1) ^ 2 / ((m.1 : ℝ) ^ 4 + 1)) (9 / 17) 1 (by norm_num)
    d0Perp_lo d0Perp_hi

private lemma witnessMap_base_eq_zero :
    witnessMap ((0, 1, 6), (1 / 2, w0Perp)) = (0, 0) := by
  ext m
  · simp only [witnessMap, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_mul, add_zero, zero_smul, one_pow, mul_one]
    rw [witnessNL_one_e1Cos]
    have hnl : ((10 : ℝ) • basisCos 1 + (28 / 3 : ℝ) • basisCos 3 +
        (-(48 / 5 : ℝ)) • basisCos 5) 1 = 10 := by
      change (10 : ℝ) * basisCos 1 1 + (28 / 3 : ℝ) * basisCos 3 1 +
        (-(48 / 5 : ℝ)) * basisCos 5 1 = 10
      simp
    rw [hnl]
    norm_num
  · simp only [witnessMap, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_mul, add_zero, zero_smul, one_pow, mul_one, one_smul]
    rw [witnessNL_one_e1Cos]
    change ((m.1 : ℝ) ^ 4 / ((m.1 : ℝ) ^ 4 + 1) * w0Perp m -
        2 * ((m.1 : ℝ) ^ 2 / ((m.1 : ℝ) ^ 4 + 1) * w0Perp m) +
        1 / ((m.1 : ℝ) ^ 4 + 1) * w0Perp m) +
        1 / ((m.1 : ℝ) ^ 4 + 1) *
          (((10 : ℝ) * basisCos 1 m.1 + (28 / 3 : ℝ) * basisCos 3 m.1) +
            (-(48 / 5 : ℝ)) * basisCos 5 m.1) = 0
    have hm1 : basisCos 1 m.1 = 0 := by simp [m.2]
    rw [hm1]
    by_cases h3 : m.1 = 3
    · have h5 : m.1 ≠ 5 := by omega
      have hb3 : basisCos 3 m.1 = 1 := by simp [h3]
      have hb5 : basisCos 5 m.1 = 0 := by simp [h5]
      have hw3 : w0Perp m = -(7 / 48 : ℝ) := by
        have hm : m = ⟨3, by omega⟩ := Subtype.ext h3
        rw [hm, w0Perp_apply_three]
      rw [hb3, hb5, hw3, h3]
      norm_num
    · by_cases h5 : m.1 = 5
      · have hb3 : basisCos 3 m.1 = 0 := by simp [h3]
        have hb5 : basisCos 5 m.1 = 1 := by simp [h5]
        have hw5 : w0Perp m = 1 / 60 := by
          have hm : m = ⟨5, by omega⟩ := Subtype.ext h5
          rw [hm, w0Perp_apply_five]
        rw [hb3, hb5, hw5, h5]
        norm_num
      · have hb3 : basisCos 3 m.1 = 0 := by simp [h3]
        have hb5 : basisCos 5 m.1 = 0 := by simp [h5]
        have hwo : w0Perp m = 0 := w0Perp_apply_other h3 h5
        rw [hb3, hb5, hwo]
        ring

private lemma witnessMap_hasFDerivAt_snd :
    HasFDerivAt (fun x : ℝ × CosWienerPerp ↦ witnessMap ((0, 1, 6), x))
      (((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap
        (d0PerpCLE : CosWienerPerp →L[ℝ] CosWienerPerp)) (1 / 2, w0Perp) := by
  have hslice : (fun x : ℝ × CosWienerPerp ↦ witnessMap ((0, 1, 6), x)) =
      fun x : ℝ × CosWienerPerp ↦
        (4 * x.1 ^ 2 - 1, d0PerpCLE x.2 + projPerp (witnessNL 1 e1Cos)) := by
    ext x m
    · simp only [witnessMap, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        zero_mul, add_zero, zero_smul, one_pow, mul_one]
      rw [witnessNL_one_e1Cos]
      have hnl : ((10 : ℝ) • basisCos 1 + (28 / 3 : ℝ) • basisCos 3 +
          (-(48 / 5 : ℝ)) • basisCos 5) 1 = 10 := by
        change (10 : ℝ) * basisCos 1 1 + (28 / 3 : ℝ) * basisCos 3 1 +
          (-(48 / 5 : ℝ)) * basisCos 5 1 = 10
        simp
      rw [hnl]
      ring
    · simp only [witnessMap, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        zero_mul, add_zero, zero_smul, one_pow, mul_one, one_smul]
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, diagD4_apply, diagD2_apply, diagD0_apply, d0PerpCLE,
        diagPerpCLE_apply, projPerp_apply]
      ring
  rw [hslice]
  have hf1 : HasFDerivAt (fun κ : ℝ ↦ 4 * κ ^ 2 - 1)
      ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 / 2 : ℝ) := by
    have hd : HasDerivAt (fun κ : ℝ ↦ 4 * κ ^ 2 - 1) (4 : ℝ) (1 / 2 : ℝ) := by
      simpa using ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (4 : ℝ)).sub_const (1 : ℝ)
    convert hd.hasFDerivAt using 1
    ext
    simp [smul_eq_mul, mul_comm]
  have hf2 : HasFDerivAt (fun w : CosWienerPerp ↦ d0PerpCLE w + projPerp (witnessNL 1 e1Cos))
      (d0PerpCLE : CosWienerPerp →L[ℝ] CosWienerPerp) w0Perp :=
    (d0PerpCLE : CosWienerPerp →L[ℝ] CosWienerPerp).hasFDerivAt.add_const _
  exact HasFDerivAt.prodMap (p := ((1 / 2 : ℝ), w0Perp)) hf1 hf2

private lemma witnessMap_fderiv_inr_isInvertible :
    (fderiv ℝ witnessMap ((0, 1, 6), (1 / 2, w0Perp)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) (ℝ × CosWienerPerp)).IsInvertible := by
  have hdiff : DifferentiableAt ℝ witnessMap ((0, 1, 6), (1 / 2, w0Perp)) :=
    (witnessMap_contDiff.contDiffAt).differentiableAt (by simp)
  have hfd : HasFDerivAt (fun x : ℝ × CosWienerPerp ↦ witnessMap ((0, 1, 6), x))
      (fderiv ℝ witnessMap ((0, 1, 6), (1 / 2, w0Perp)) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) (ℝ × CosWienerPerp)) (1 / 2, w0Perp) :=
    hdiff.hasFDerivAt.comp (1 / 2, w0Perp) (hasFDerivAt_prodMk_right (0, 1, 6) (1 / 2, w0Perp))
  have heq : fderiv ℝ witnessMap ((0, 1, 6), (1 / 2, w0Perp)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) (ℝ × CosWienerPerp) =
      (((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap
        (d0PerpCLE : CosWienerPerp →L[ℝ] CosWienerPerp)) :=
    hfd.unique witnessMap_hasFDerivAt_snd
  rw [heq]
  let e1 : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (4 : ℝ) (by norm_num))
  let eProd : (ℝ × CosWienerPerp) ≃L[ℝ] (ℝ × CosWienerPerp) := e1.prodCongr d0PerpCLE
  have heProd : (eProd : (ℝ × CosWienerPerp) →L[ℝ] (ℝ × CosWienerPerp)) =
      (((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap
        (d0PerpCLE : CosWienerPerp →L[ℝ] CosWienerPerp)) := by
    ext x <;> simp [eProd, e1, ContinuousLinearEquiv.smulLeft]
  rw [← heProd]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Implicit solution `(κ, w)(ε, t, s₂)` of `witnessMap = 0` near `((0, 1, 6), (1/2, w₀))`. -/
noncomputable def witnessSol : ℝ × ℝ × ℝ → ℝ × CosWienerPerp :=
  (witnessMap_analytic.contDiffAt (x := ((0, 1, 6), (1 / 2, w0Perp)))).implicitFunction
    (n := ω) (by decide) witnessMap_fderiv_inr_isInvertible

/-- Wavenumber correction `κ(ε, t, s₂)` from the IFT branch. -/
noncomputable def witnessKap (ε t s₂ : ℝ) : ℝ := (witnessSol (ε, t, s₂)).1

theorem witnessKap_apply (ε t s₂ : ℝ) : witnessKap ε t s₂ = (witnessSol (ε, t, s₂)).1 := by
  rfl

theorem witnessKap_fn :
    (fun p : ℝ × ℝ × ℝ ↦ witnessKap p.1 p.2.1 p.2.2) = Prod.fst ∘ witnessSol := by rfl

/-- Orthogonal Fourier remainder `w(ε, t, s₂) ∈ CosWienerPerp` from the IFT branch. -/
noncomputable def witnessWPerp (ε t s₂ : ℝ) : CosWienerPerp := (witnessSol (ε, t, s₂)).2

theorem witnessWPerp_apply (ε t s₂ : ℝ) :
    witnessWPerp ε t s₂ = (witnessSol (ε, t, s₂)).2 := by rfl

theorem witnessWPerp_fn :
    (fun p : ℝ × ℝ × ℝ ↦ witnessWPerp p.1 p.2.1 p.2.2) = Prod.snd ∘ witnessSol := by rfl

theorem contDiffAt_witnessSol_omega : ContDiffAt ℝ ω witnessSol (0, 1, 6) :=
  (witnessMap_analytic.contDiffAt
    (x := ((0, 1, 6), (1 / 2, w0Perp)))).contDiffAt_implicitFunction
    (n := ω) (by decide) witnessMap_fderiv_inr_isInvertible

theorem contDiffOn_witnessSol :
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ (0, 1, 6) ∈ U ∧ ContDiffOn ℝ ω witnessSol U := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := contDiffAt_witnessSol_omega.contDiffOn le_top (fun _ ↦ rfl)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp hu_nhds
  exact ⟨U, hU_open, hU_mem, hu_cd.mono hU_sub⟩

theorem contDiffAt_witnessSol : ContDiffAt ℝ ∞ witnessSol (0, 1, 6) :=
  contDiffAt_witnessSol_omega.of_le le_top

theorem witnessSol_base : witnessSol (0, 1, 6) = (1 / 2, w0Perp) :=
  (witnessMap_analytic.contDiffAt (x := ((0, 1, 6), (1 / 2, w0Perp)))).implicitFunction_apply_self
    (n := ω) (by decide) witnessMap_fderiv_inr_isInvertible

theorem witnessKap_base : witnessKap 0 1 6 = 1 / 2 := by
  simp [witnessKap, witnessSol_base]

theorem witnessWPerp_base : witnessWPerp 0 1 6 = w0Perp := by
  simp [witnessWPerp, witnessSol_base]

theorem eventually_witnessMap_eq_zero :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 1, 6), witnessMap (p, witnessSol p) = (0, 0) := by
  filter_upwards [(witnessMap_analytic.contDiffAt
    (x := ((0, 1, 6), (1 / 2, w0Perp)))).eventually_apply_implicitFunction
    (n := ω) (by decide) witnessMap_fderiv_inr_isInvertible] with p hp
  exact hp.trans witnessMap_base_eq_zero

/-! ### Exact Fourth-Order ODE Residual Vanishing -/

private lemma rescaledFifthOrder_deriv2_term (n : ℕ) (a : ℝ) (z : ℝ) :
    iteratedDeriv 2 (fun y ↦ a * (1 / 2 : ℝ) ^ n * Real.cos (n * y)) z =
      -((n : ℝ) ^ 2 * (a * (1 / 2 : ℝ) ^ n * Real.cos (n * z))) := by
  have hid := congrFun (iteratedDeriv_comp_const_mul (n := 2) Real.contDiff_cos (n : ℝ)) z
  rw [iteratedDeriv_const_mul_field]
  change a * (1 / 2 : ℝ) ^ n * iteratedDeriv 2 (fun y : ℝ ↦ Real.cos (n * y)) z = _
  rw [show (fun x ↦ Real.cos ((n : ℝ) * x)) = fun y : ℝ ↦ Real.cos (n * y) from rfl] at hid
  rw [hid]
  have hc2 : iteratedDeriv 2 Real.cos ((n : ℝ) * z) = -Real.cos ((n : ℝ) * z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv Real.cos = fun w ↦ -Real.sin w := funext fun _ ↦ Real.deriv_cos
    rw [hd]
    exact (Real.hasDerivAt_sin _).neg.deriv
  rw [hc2]; ring

private lemma rescaledFifthOrder_deriv4_term (n : ℕ) (a : ℝ) (z : ℝ) :
    iteratedDeriv 4 (fun y ↦ a * (1 / 2 : ℝ) ^ n * Real.cos (n * y)) z =
      (n : ℝ) ^ 4 * (a * (1 / 2 : ℝ) ^ n * Real.cos (n * z)) := by
  have hid := congrFun (iteratedDeriv_comp_const_mul (n := 4) Real.contDiff_cos (n : ℝ)) z
  rw [iteratedDeriv_const_mul_field]
  change a * (1 / 2 : ℝ) ^ n * iteratedDeriv 4 (fun y : ℝ ↦ Real.cos (n * y)) z = _
  rw [show (fun x ↦ Real.cos ((n : ℝ) * x)) = fun y : ℝ ↦ Real.cos (n * y) from rfl] at hid
  rw [hid]
  have hc4 : iteratedDeriv 4 Real.cos ((n : ℝ) * z) = Real.cos ((n : ℝ) * z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv Real.cos = fun w ↦ -Real.sin w := funext fun _ ↦ Real.deriv_cos
    have h2 : deriv (fun w ↦ -Real.sin w) = fun w ↦ -Real.cos w := funext fun w ↦
      (Real.hasDerivAt_sin w).neg.deriv
    have h3 : deriv (fun w ↦ -Real.cos w) = Real.sin := funext fun w ↦
      (Real.hasDerivAt_cos w).neg.congr_deriv (by ring) |>.deriv
    rw [h1, h2, h3]
    exact congrFun Real.deriv_sin _
  rw [hc4]; ring

/-- Termwise differentiation of `evalCos a` of arbitrary order `m`. -/
theorem iteratedDeriv_evalCos (a : CosWiener) (m : ℕ) (z : ℝ) :
    iteratedDeriv m (evalCos a) z =
      ∑' n : ℕ, iteratedDeriv m (fun y ↦ a n * (1 / 2 : ℝ) ^ n * Real.cos (n * y)) z := by
  let f : ℕ → ℝ → ℝ := fun n y ↦ a n * (1 / 2 : ℝ) ^ n * Real.cos (n * y)
  have hf : ∀ n, ContDiff ℝ (m : ℕ∞) (f n) := fun n ↦
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  let v : ℕ → ℕ → ℝ := fun j n ↦ ‖a‖ * ((n : ℝ) ^ j * (1 / 2 : ℝ) ^ n)
  have hv : ∀ j : ℕ, (j : ℕ∞) ≤ m → Summable (v j) := fun j _ ↦
    (summable_pow_mul_geometric_of_norm_lt_one j (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ‖a‖
  have h'f : ∀ (j : ℕ) (n : ℕ) (x : ℝ), (j : ℕ∞) ≤ m →
      ‖iteratedFDeriv ℝ j (f n) x‖ ≤ v j n := fun j n x _ ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hid := congrFun (iteratedDeriv_comp_const_mul (n := j) Real.contDiff_cos (n : ℝ)) x
    rw [iteratedDeriv_const_mul_field]
    change |a n * (1 / 2 : ℝ) ^ n * iteratedDeriv j (fun y : ℝ ↦ Real.cos (n * y)) x| ≤ v j n
    rw [show (fun x ↦ Real.cos ((n : ℝ) * x)) = fun y : ℝ ↦ Real.cos (n * y) from rfl] at hid
    rw [hid, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ j)]
    have ha_le : |a n| ≤ ‖a‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) a n
    have hcos_le : |iteratedDeriv j Real.cos ((n : ℝ) * x)| ≤ 1 :=
      Real.abs_iteratedDeriv_cos_le_one j _
    calc |a n| * (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ j * |iteratedDeriv j Real.cos ((n : ℝ) * x)|)
        ≤ ‖a‖ * (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ j * 1) := by gcongr
      _ = v j n := by dsimp [v]; ring
  have htsum := iteratedFDeriv_tsum_apply hf hv h'f le_rfl z
  have hev : (fun y ↦ ∑' n : ℕ, f n y) = evalCos a := funext fun y ↦ (evalCos_apply a y).symm
  have hnorm_sum : Summable fun n : ℕ ↦ iteratedFDeriv ℝ m (f n) z :=
    .of_norm_bounded (hv m le_rfl) fun n ↦ h'f m n z le_rfl
  have hcm := ContinuousMultilinearMap.tsum_eval hnorm_sum (fun _ : Fin m ↦ (1 : ℝ))
  have hL : iteratedDeriv m (evalCos a) z =
      (∑' n : ℕ, iteratedFDeriv ℝ m (f n) z) (fun _ : Fin m ↦ (1 : ℝ)) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hev, htsum]
  rw [hL, hcm]
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  rfl

theorem contDiff_evalCos (a : CosWiener) : ContDiff ℝ ∞ (evalCos a) := by
  have hconst : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ a) Set.univ := contDiffOn_const
  have hcd := contDiffOn_evalCos_comp isOpen_univ hconst
  rw [Set.univ_prod_univ, contDiffOn_univ] at hcd
  exact hcd.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ ∞ fun y : ℝ ↦ ((0 : ℝ), y))

private lemma evalCos_deriv2 (a : CosWiener) (z : ℝ) :
    iteratedDeriv 2 (evalCos a) z =
      ∑' n : ℕ, -((n : ℝ) ^ 2 * (a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z))) := by
  rw [iteratedDeriv_evalCos a 2 z]
  congr 1; ext n
  exact rescaledFifthOrder_deriv2_term n (a n) z

private lemma evalCos_deriv4 (a : CosWiener) (z : ℝ) :
    iteratedDeriv 4 (evalCos a) z =
      ∑' n : ℕ, (n : ℝ) ^ 4 * (a n * (1 / 2 : ℝ) ^ n * Real.cos (n * z)) := by
  rw [iteratedDeriv_evalCos a 4 z]
  congr 1; ext n
  exact rescaledFifthOrder_deriv4_term n (a n) z

/-- Nonlinearity `V'_{w, ε}(u) = u + (32/3) ε² u³ - (24/5) u⁵` for the witness ODE. -/
noncomputable def witnessVDeriv (ε u : ℝ) : ℝ :=
  u + (32 / 3 : ℝ) * ε ^ 2 * u ^ 3 - (24 / 5 : ℝ) * u ^ 5

theorem witnessVDeriv_def (ε : ℝ) :
    witnessVDeriv ε = fun u ↦ u + (32 / 3 : ℝ) * ε ^ 2 * u ^ 3 - (24 / 5 : ℝ) * u ^ 5 := by rfl

@[simp] theorem witnessVDeriv_apply (ε u : ℝ) :
    witnessVDeriv ε u = u + (32 / 3 : ℝ) * ε ^ 2 * u ^ 3 - (24 / 5 : ℝ) * u ^ 5 := by rfl

/-- Whenever `witnessMap ((ε, t, s₂), (κ, w)) = (0, 0)`, the profile
`u(z) = ε * t * (cos z + ε⁴ evalCosPerp w z)` satisfies `rescaledFourthOrderResidual = 0`. -/
theorem witness_rescaled_residual_zero {ε t s₂ κ : ℝ} {w : CosWienerPerp}
    (hmap : witnessMap ((ε, t, s₂), (κ, w)) = (0, 0)) (z : ℝ) :
    rescaledFourthOrderResidual (2 + ε ^ 4 * s₂) (witnessVDeriv ε) (1 + ε ^ 2 * κ)
      (fun y ↦ ε * t * (Real.cos y + ε ^ 4 * evalCosPerp w y)) z = 0 := by
  let k := 1 + ε ^ 2 * κ
  let σ := 2 + ε ^ 4 * s₂
  let K := k ^ 2
  let v : CosWiener := e1Cos + (ε ^ 4) • perpToCosWiener w
  let nl : CosWiener := witnessNL t v
  have hv_eval : ∀ y, evalCos v y = Real.cos y + ε ^ 4 * evalCosPerp w y := fun y ↦ by
    dsimp [v]
    rw [evalCos_add, evalCos_smul, evalCos_e1Cos, evalCos_perpToCosWiener]
  have hu_eq : (fun y ↦ ε * t * (Real.cos y + ε ^ 4 * evalCosPerp w y)) =
      fun y ↦ (ε * t) * evalCos v y := funext fun y ↦ by rw [hv_eval y]
  have hu2 : iteratedDeriv 2 (fun y ↦ (ε * t) * evalCos v y) z =
      (ε * t) * iteratedDeriv 2 (evalCos v) z :=
    iteratedDeriv_const_mul_field (ε * t) (evalCos v)
  have hu4 : iteratedDeriv 4 (fun y ↦ (ε * t) * evalCos v y) z =
      (ε * t) * iteratedDeriv 4 (evalCos v) z :=
    iteratedDeriv_const_mul_field (ε * t) (evalCos v)
  rw [rescaledFourthOrderResidual_apply, hu_eq, hu4, hu2]
  have hnl_eq : evalCos nl z =
      (32 / 3 : ℝ) * t ^ 2 * (evalCos v z) ^ 3 - (24 / 5 : ℝ) * t ^ 4 * (evalCos v z) ^ 5 :=
    evalCos_witnessNL t v z
  have hsum_v : Summable fun m : ℕ ↦ v m * (1 / 2 : ℝ) ^ m * Real.cos (m * z) := by
    refine .of_norm_bounded (by simpa using v.2.summable) fun m ↦ ?_
    have hhalf : |(1 / 2 : ℝ) ^ m| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
    simp only [Real.norm_eq_abs, abs_mul]
    calc |v m| * |(1 / 2 : ℝ) ^ m| * |Real.cos (m * z)| ≤ |v m| * 1 * 1 := by
          gcongr; exact Real.abs_cos_le_one _
      _ = ‖v m‖ := by simp
  have hv_norm_tsum : Summable fun m : ℕ ↦ ‖v‖ * ((m : ℝ) ^ 4 * (1 / 2 : ℝ) ^ m) :=
    (summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ‖v‖
  have hv2_norm_tsum : Summable fun m : ℕ ↦ ‖v‖ * ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ‖v‖
  have hS4 : Summable fun m : ℕ ↦ (m : ℝ) ^ 4 * (v m * (1 / 2 : ℝ) ^ m * Real.cos (m * z)) := by
    refine .of_norm_bounded hv_norm_tsum fun m ↦ ?_
    have hm_le : |v m| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) v m
    simp only [Real.norm_eq_abs, abs_mul]
    calc |(m : ℝ) ^ 4| * (|v m| * |(1 / 2 : ℝ) ^ m| * |Real.cos (m * z)|)
        ≤ (m : ℝ) ^ 4 * (‖v‖ * (1 / 2 : ℝ) ^ m * 1) := by
          rw [abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)]
          gcongr; exact Real.abs_cos_le_one _
      _ = ‖v‖ * ((m : ℝ) ^ 4 * (1 / 2 : ℝ) ^ m) := by ring
  have hS2 : Summable fun m : ℕ ↦ -((m : ℝ) ^ 2 * (v m * (1 / 2 : ℝ) ^ m * Real.cos (m * z))) := by
    refine .of_norm_bounded hv2_norm_tsum fun m ↦ ?_
    have hm_le : |v m| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) v m
    simp only [Real.norm_eq_abs, abs_neg, abs_mul]
    calc |(m : ℝ) ^ 2| * (|v m| * |(1 / 2 : ℝ) ^ m| * |Real.cos (m * z)|)
        ≤ (m : ℝ) ^ 2 * (‖v‖ * (1 / 2 : ℝ) ^ m * 1) := by
          rw [abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)]
          gcongr; exact Real.abs_cos_le_one _
      _ = ‖v‖ * ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := by ring
  have hS0 : Summable fun m : ℕ ↦ v m * (1 / 2 : ℝ) ^ m * Real.cos (m * z) := hsum_v
  have hSnl : Summable fun m : ℕ ↦ nl m * (1 / 2 : ℝ) ^ m * Real.cos (m * z) := by
    refine .of_norm_bounded (by simpa using nl.2.summable) fun m ↦ ?_
    have hhalf : |(1 / 2 : ℝ) ^ m| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
    simp only [Real.norm_eq_abs, abs_mul]
    calc |nl m| * |(1 / 2 : ℝ) ^ m| * |Real.cos (m * z)| ≤ |nl m| * 1 * 1 := by
          gcongr; exact Real.abs_cos_le_one _
      _ = ‖nl m‖ := by simp
  have hV_eq : witnessVDeriv ε (ε * t * (Real.cos z + ε ^ 4 * evalCosPerp w z)) =
      (ε * t) * (evalCos v z + ε ^ 4 * evalCos nl z) := by
    rw [← hv_eval z, witnessVDeriv, hnl_eq]
    ring
  rw [hV_eq]
  have hcomb : k ^ 4 * iteratedDeriv 4 (evalCos v) z + σ * k ^ 2 * iteratedDeriv 2 (evalCos v) z +
      (evalCos v z + ε ^ 4 * evalCos nl z) = 0 := by
    rw [evalCos_deriv4, evalCos_deriv2, evalCos_apply v, evalCos_apply nl]
    rw [← hS4.tsum_mul_left (k ^ 4), ← hS2.tsum_mul_left (σ * k ^ 2), ← hSnl.tsum_mul_left (ε ^ 4)]
    have hlin : (∑' m : ℕ, k ^ 4 * ((m : ℝ) ^ 4 * (v m * (1 / 2 : ℝ) ^ m * Real.cos (m * z)))) +
        (∑' m : ℕ, σ * k ^ 2 * -((m : ℝ) ^ 2 * (v m * (1 / 2 : ℝ) ^ m * Real.cos (m * z)))) +
        ((∑' m : ℕ, v m * (1 / 2 : ℝ) ^ m * Real.cos (m * z)) +
          ∑' m : ℕ, ε ^ 4 * (nl m * (1 / 2 : ℝ) ^ m * Real.cos (m * z))) =
        ∑' m : ℕ, ((k ^ 4 * (m : ℝ) ^ 4 - σ * k ^ 2 * (m : ℝ) ^ 2 + 1) * v m +
          ε ^ 4 * nl m) * (1 / 2 : ℝ) ^ m * Real.cos (m * z) := by
      rw [← (hS4.mul_left (k ^ 4)).tsum_add (hS2.mul_left (σ * k ^ 2)),
        ← hS0.tsum_add (hSnl.mul_left (ε ^ 4)),
        ← ((hS4.mul_left (k ^ 4)).add (hS2.mul_left (σ * k ^ 2))).tsum_add
          (hS0.add (hSnl.mul_left (ε ^ 4)))]
      congr 1; ext m; ring
    rw [hlin]
    have hterm0 : ∀ m : ℕ, (k ^ 4 * (m : ℝ) ^ 4 - σ * k ^ 2 * (m : ℝ) ^ 2 + 1) * v m +
        ε ^ 4 * nl m = 0 := fun m ↦ by
      by_cases hm : m = 1
      · subst hm
        have hv1 : v 1 = 2 := by
          dsimp [v]
          change e1Cos 1 + ε ^ 4 * perpToCosWiener w 1 = 2
          rw [e1Cos_apply_one, perpToCosWiener_apply_one]
          ring
        have hF1 : (witnessMap ((ε, t, s₂), (κ, w))).1 = 0 := congrArg Prod.fst hmap
        change κ ^ 2 * (2 + ε ^ 2 * κ) ^ 2 - s₂ * (1 + ε ^ 2 * κ) ^ 2 + (1 / 2 : ℝ) * nl 1 = 0
          at hF1
        have hid : k ^ 4 * (1 : ℝ) ^ 4 - σ * k ^ 2 * (1 : ℝ) ^ 2 + 1 =
            ε ^ 4 * (κ ^ 2 * (2 + ε ^ 2 * κ) ^ 2 - s₂ * (1 + ε ^ 2 * κ) ^ 2) := by
          dsimp [k, σ]; ring
        rw [Nat.cast_one, hv1, hid]
        calc
          ε ^ 4 * (κ ^ 2 * (2 + ε ^ 2 * κ) ^ 2 - s₂ * (1 + ε ^ 2 * κ) ^ 2) * 2 + ε ^ 4 * nl 1
              = 2 * ε ^ 4 * (κ ^ 2 * (2 + ε ^ 2 * κ) ^ 2 - s₂ * (1 + ε ^ 2 * κ) ^ 2 +
                  (1 / 2 : ℝ) * nl 1) := by ring
          _ = 0 := by rw [hF1, mul_zero]
      · let m' : {n : ℕ // n ≠ 1} := ⟨m, hm⟩
        have hF2 : (witnessMap ((ε, t, s₂), (κ, w))).2 m' = 0 :=
          congrFun (congrArg (fun x : CosWienerPerp ↦ (x : {n : ℕ // n ≠ 1} → ℝ))
            (congrArg Prod.snd hmap)) m'
        have hvm : v m = ε ^ 4 * w m' := by
          dsimp [v]
          change e1Cos m + ε ^ 4 * perpToCosWiener w m = ε ^ 4 * w m'
          rw [e1Cos_apply_ne hm, perpToCosWiener_apply_ne hm]
          ring
        change (K ^ 2 * ((m : ℝ) ^ 4 / ((m : ℝ) ^ 4 + 1) * w m') -
            σ * K * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 4 + 1) * w m') +
            1 / ((m : ℝ) ^ 4 + 1) * w m') +
            1 / ((m : ℝ) ^ 4 + 1) * nl m = 0 at hF2
        have hden : (m : ℝ) ^ 4 + 1 ≠ 0 := by positivity
        have hF2' : (k ^ 4 * (m : ℝ) ^ 4 - σ * k ^ 2 * (m : ℝ) ^ 2 + 1) * w m' + nl m = 0 := by
          have := mul_eq_zero_of_left hF2 ((m : ℝ) ^ 4 + 1)
          dsimp [K] at this
          field_simp [hden] at this
          linarith
        rw [hvm]
        calc
          (k ^ 4 * (m : ℝ) ^ 4 - σ * k ^ 2 * (m : ℝ) ^ 2 + 1) * (ε ^ 4 * w m') + ε ^ 4 * nl m
              = ε ^ 4 * ((k ^ 4 * (m : ℝ) ^ 4 - σ * k ^ 2 * (m : ℝ) ^ 2 + 1) * w m' + nl m) := by
                  ring
          _ = 0 := by rw [hF2', mul_zero]
    simp_rw [hterm0, zero_mul]
    simp
  calc
    k ^ 4 * (ε * t * iteratedDeriv 4 (evalCos v) z) +
        σ * k ^ 2 * (ε * t * iteratedDeriv 2 (evalCos v) z) +
        ε * t * (evalCos v z + ε ^ 4 * evalCos nl z)
        = (ε * t) * (k ^ 4 * iteratedDeriv 4 (evalCos v) z +
            σ * k ^ 2 * iteratedDeriv 2 (evalCos v) z +
            (evalCos v z + ε ^ 4 * evalCos nl z)) := by ring
    _ = 0 := by rw [hcomb, mul_zero]

end WitnessFamily

end Papers.arxiv_2602_05680
