module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24595.ContinuousNominal
public import Papers.arxiv_2607_24595.ContinuousUnperturbedTraj

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Delay-Compensated Trajectories and Period Bounds (Remark 7)

Trajectory variation-of-constants identities and period-step bounds for the delay-compensated
act-and-wait controller `ctControlCompensated` (`arXiv:2607.24595v3`, Remark 7
`\label{remark_tv_delay}`, `paper.tex:886-914`):
* Gain cancellation `ctGainCompensated_mul_exp_neg` and `Δ((3l+3)h) = 0`
  (`ctRemark7_knownFastVaryingDelay_cancellation`).
* Measurement-disturbance gain `ctCompDeltaGain` and API lemmas.
* Wait/active variation-of-constants formulas (`compSol_eq_on_wait`, `compSol_eq_on_act`),
  period-endpoint expansion (`compSol_period_step`, `compSol_period_pow_eq`), and norm bounds
  (`norm_compPiW_le`, `norm_compSol_period_le`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_24595

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section SharedFastVaryingHelpers

/-- Continuity on a set `s` of the pointwise matrix product of two continuous matrix-valued
functions. -/
theorem continuousOn_matMul_fv {p q r : ℕ} {s : Set ℝ}
    {f : ℝ → Matrix (Fin p) (Fin q) ℝ} {g : ℝ → Matrix (Fin q) (Fin r) ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s := by
  let L : Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ]
      (Matrix (Fin q) (Fin r) ℝ →L[ℝ] Matrix (Fin p) (Fin r) ℝ) :=
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun N ↦ M * N, map_add' := fun _ _ ↦ Matrix.mul_add M _ _
          map_smul' := fun c N ↦ by ext i j; simp [Matrix.mul_apply, mul_left_comm,
            Finset.mul_sum] }
      map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun N ↦ Matrix.add_mul M₁ M₂ N
      map_smul' := fun c M ↦ ContinuousLinearMap.ext fun N ↦ Matrix.smul_mul c M N }
  exact (L.continuous_of_finiteDimensional.comp_continuousOn hf).clm_apply hg

private lemma matMulVec_integral_fv {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hM : IntervalIntegrable M volume a b) :
    matMulVec (∫ s in a..b, M s) v = ∫ s in a..b, matMulVec (M s) v :=
  (({ toFun := fun P ↦ matMulVec P v, map_add' := fun P Q ↦ add_matMulVec P Q v
      map_smul' := fun c P ↦ smul_matMulVec c P v } : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
    EuclideanSpace ℝ (Fin m)).toContinuousLinearMap.intervalIntegral_comp_comm hM).symm

/-- Interval integrability of `r ↦ matMulVec (NormedSpace.exp ((c - r) • A)) (v r)` whenever
`v` is interval integrable. -/
theorem intervalIntegrable_exp_sub_matMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) {v : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun r ↦ matMulVec (NormedSpace.exp ((c - r) • A)) (v r)) volume a b :=
  intervalIntegrable_continuousOn_matMulVec
    (show Continuous (fun r : ℝ ↦ NormedSpace.exp ((c - r) • A)) from
      (continuous_exp_smul A).comp (continuous_const.sub continuous_id)).continuousOn hv

end SharedFastVaryingHelpers

section CompensatedFastVaryingDelay

/-- **Remark 7 (`\label{remark_tv_delay}`, `paper.tex:889-913`, gain cancellation)**:
`K_τ(t) e^{-A τ(t - h)} = K(t)`. -/
theorem ctGainCompensated_mul_exp_neg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ) (t : ℝ) :
    ctGainCompensated A B₀ S h τ t * NormedSpace.exp ((-τ (t - h)) • A) =
      ctGain A B₀ S h t := by
  rw [ctGainCompensated_def, Matrix.mul_assoc, exp_smul_mul_exp_neg_smul, Matrix.mul_one]

/-- **Remark 7 (`\label{remark_tv_delay}`, `paper.tex:895-913`, cancellation & `Δ((3l+3)h) = 0`)**:
on `t ∈ [(3l+2)h, (3l+3)h]` with `0 ≤ τ(u) ≤ τM ≤ h`, delayed wait measurements satisfy
`e^{-A τ(t - h)} e^{A(t - h - 3lh)} x(3lh)`, `K_τ` cancels the delay factor, and
`Δ((3l+3)h) = 0`. -/
theorem ctRemark7_knownFastVaryingDelay_cancellation {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ} (τ : ℝ → ℝ) (l : ℕ)
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h) :
    (∀ t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * (l + 1) : ℕ) : ℝ) * h),
      t - h - τ (t - h) ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h) ∧
      ctGainCompensated A B₀ S h τ t * NormedSpace.exp ((-τ (t - h)) • A) =
        ctGain A B₀ S h t ∧
      (∀ x : ℝ → EuclideanSpace ℝ (Fin n),
        (∀ r ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h),
          x r = matMulVec (NormedSpace.exp ((r - 3 * (l : ℝ) * h) • A))
            (x (((3 * l : ℕ) : ℝ) * h))) →
        ctMeasVarying τ x 0 (t - h) =
          matMulVec (NormedSpace.exp ((-τ (t - h)) • A))
            (matMulVec (NormedSpace.exp ((t - h - 3 * (l : ℝ) * h) • A))
              (x (((3 * l : ℕ) : ℝ) * h))))) ∧
      ctDelta A B₀ S h 0 l (((3 * (l + 1) : ℕ) : ℝ) * h) = 0 := by
  have hh_pos := hS.pos_h; refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hdel : t - h - τ (t - h) ∈
        Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h) := by
      have h1 := ht.1; have h2 := ht.2; have hτ := hτ_range (t - h)
      push_cast at h1 h2 ⊢; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    refine ⟨hdel, ctGainCompensated_mul_exp_neg A B₀ S h τ t, fun x hwait ↦ ?_⟩
    have hpos : 0 < t - h := by
      have h1 := ht.1; have h0 : (0 : ℝ) < ((3 * l + 1 : ℕ) : ℝ) * h :=
        mul_pos (Nat.cast_pos.mpr (by omega)) hh_pos
      push_cast at h1 h0; linarith
    rw [ctMeasVarying_of_pos hpos, Pi.zero_apply, add_zero, hwait _ hdel, matMulVec_matMulVec,
      ← exp_smul_add,
      show (-τ (t - h)) + (t - h - 3 * (l : ℝ) * h) = t - h - τ (t - h) - 3 * (l : ℝ) * h by ring]
  · rw [ctDelta_def, show ((3 * (l + 1) : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 3 * h by push_cast; ring,
      ctDeltaBlock_three_mul 0 hctrl hS, neg_zero, zero_smul, NormedSpace.exp_zero, sub_self]

/-- **Remark 7 measurement-disturbance gain constant** $\delta_\tau$. -/
noncomputable def ctCompDeltaGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) : ℝ :=
  ctEta A B₀ dB S h 0 *
      sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h 0 ^ i‖) *
      Real.exp (3 * ‖A‖ * h) *
      (ctAlpha1 A B₀ (B₀ + dB) S h 0 + Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h) +
    Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
    Real.exp (3 * ‖A‖ * h) *
      (ctAlpha1 A B₀ (B₀ + dB) S h 0 + Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h)

/-- Nonnegativity of `sSup` over partial sums of operator norms `‖ctF A B₀ dB S h 0 ^ i‖`. -/
theorem sSup_range_sum_pow_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) :
    0 ≤ sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h 0 ^ i‖) :=
  Real.sSup_nonneg (by rintro _ ⟨l, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Defining equation for `ctCompDeltaGain`. -/
theorem ctCompDeltaGain_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) :
    ctCompDeltaGain A B₀ dB S h τM =
      ctEta A B₀ dB S h 0 *
          sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h 0 ^ i‖) *
          Real.exp (3 * ‖A‖ * h) *
          (ctAlpha1 A B₀ (B₀ + dB) S h 0 + Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h) +
        Real.exp (3 * ‖A‖ * h) * (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)) +
        Real.exp (3 * ‖A‖ * h) *
          (ctAlpha1 A B₀ (B₀ + dB) S h 0 + Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h) := by
  rfl

/-- Nonnegativity of `ctCompDeltaGain` when `0 ≤ h`. -/
theorem ctCompDeltaGain_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (τM : ℝ) (hh : 0 ≤ h) :
    0 ≤ ctCompDeltaGain A B₀ dB S h τM := by
  have ha1 := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh hh
  have ha2 := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh; have heta := ctEta_nonneg A B₀ dB S h 0
  have hint : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hsup := sSup_range_sum_pow_nonneg A B₀ dB S h; rw [ctCompDeltaGain_def]; positivity

/-- Strict positivity of `ctCompDeltaGain` when `0 < h`. -/
theorem ctCompDeltaGain_pos {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (τM : ℝ) (hh : 0 < h) :
    0 < ctCompDeltaGain A B₀ dB S h τM := by
  have ha1 := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh.le hh.le
  have ha2 := ctAlpha2_nonneg A B₀ (B₀ + dB) S hh.le; have heta := ctEta_nonneg A B₀ dB S h 0
  have hsup := sSup_range_sum_pow_nonneg A B₀ dB S h
  have hint : 0 < ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s) :=
    intervalIntegral.integral_pos (by linarith)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by linarith⟩, Real.exp_pos _⟩
  rw [ctCompDeltaGain_def]; positivity

/-- When `A = 0`, `ctCompDeltaGain` reduces identically to `ctDeltaGain`. -/
@[simp] theorem ctCompDeltaGain_eq_ctDeltaGain_of_zero_matrix {n m : ℕ}
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τM : ℝ) :
    ctCompDeltaGain (0 : Matrix (Fin n) (Fin n) ℝ) B₀ dB S h τM =
      ctDeltaGain (0 : Matrix (Fin n) (Fin n) ℝ) B₀ dB S h 0 := by
  simp [ctCompDeltaGain_def, ctDeltaGain_def]

/-- When `τM = 0`, `ctCompDeltaGain` reduces identically to `ctDeltaGain`. -/
@[simp] theorem ctCompDeltaGain_eq_ctDeltaGain_of_zero_delay {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) :
    ctCompDeltaGain A B₀ dB S h 0 = ctDeltaGain A B₀ dB S h 0 := by
  simp [ctCompDeltaGain_def, ctDeltaGain_def]

/-- Comparison
`ctCompDeltaGain A B₀ dB S h τM ≤ Real.exp (τM * ‖A‖) * ctDeltaGain A B₀ dB S h 0`. -/
theorem ctCompDeltaGain_le_exp_mul_ctDeltaGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h τM : ℝ} (hh : 0 ≤ h) (hτM : 0 ≤ τM) :
    ctCompDeltaGain A B₀ dB S h τM ≤ Real.exp (τM * ‖A‖) * ctDeltaGain A B₀ dB S h 0 := by
  set Eτ := Real.exp (τM * ‖A‖); set E3 := Real.exp (3 * ‖A‖ * h); set η := ctEta A B₀ dB S h 0
  set α₁ := ctAlpha1 A B₀ (B₀ + dB) S h 0; set α₂ := ctAlpha2 A B₀ (B₀ + dB) S h
  set S_F := sSup (Set.range fun l : ℕ ↦ ∑ i ∈ Finset.range l, ‖ctF A B₀ dB S h 0 ^ i‖)
  set J0 := ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖A‖ * s)
  have hEτ : 1 ≤ Eτ := Real.one_le_exp (mul_nonneg hτM (norm_nonneg _))
  have hE3 : 0 ≤ E3 := (Real.exp_pos _).le; have hη := ctEta_nonneg A B₀ dB S h 0
  have hα₁ := ctAlpha1_nonneg A B₀ (B₀ + dB) S hh hh; have hα₂ :=
    ctAlpha2_nonneg A B₀ (B₀ + dB) S hh
  have hS_F := sSup_range_sum_pow_nonneg A B₀ dB S h
  have hJ0 : 0 ≤ J0 := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  rw [ctCompDeltaGain_def, ctDeltaGain_def]
  change η * S_F * E3 * (α₁ + Eτ * α₂) + E3 * J0 + E3 * (α₁ + Eτ * α₂) ≤
    Eτ * (η * S_F * E3 * (α₁ + α₂) + E3 * J0 + E3 * (α₁ + α₂))
  nlinarith [mul_nonneg (mul_nonneg hη hS_F) hE3, le_mul_of_one_le_left hα₁ hEτ,
    le_mul_of_one_le_left hJ0 hEτ]

/-- Entrywise measurability of `s ↦ NormedSpace.exp (τ (s - h) • A)` for measurable `τ`. -/
theorem exp_measurable_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ → ℝ}
    (hτ : Measurable τ) (h : ℝ) :
    ∀ i j : Fin n, Measurable fun s ↦ (NormedSpace.exp (τ (s - h) • A)) i j := fun i j ↦
  ((LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun N : Matrix (Fin n) (Fin n) ℝ ↦ N i j, map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)).comp
    (continuous_exp_smul A)).measurable.comp (hτ.comp (measurable_id.sub measurable_const))

/-- Induced `L2` operator-norm bound `‖NormedSpace.exp (τ (s - h) • A)‖ ≤ Real.exp (τM * ‖A‖)`
when `0 ≤ τ s ≤ τM`. -/
theorem exp_norm_bound_of_range {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ → ℝ} {τM h : ℝ}
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (s : ℝ) :
    ‖NormedSpace.exp (τ (s - h) • A)‖ ≤ Real.exp (τM * ‖A‖) :=
  (l2_opNorm_exp_smul_le A (τ (s - h))).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((abs_of_nonneg (hτ_range _).1).symm ▸ (hτ_range _).2) (norm_nonneg _)))

/-- Variation-of-constants representation of `x t` on the wait interval `[3lh, (3l+2)h]` for the
delay-compensated closed-loop system. -/
theorem compSol_eq_on_wait {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ B : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h : ℝ} (τ : ℝ → ℝ)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCtSol A B (ctControlCompensated A B₀ S h τ y) f w₁ x) (hh : 0 < h) (l : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    x t = matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x (((3 * l : ℕ) : ℝ) * h)) +
      ∫ s in (((3 * l : ℕ) : ℝ) * h)..t,
        matMulVec (NormedSpace.exp ((t - s) • A)) (f s (x s) + w₁ s) := by
  let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hu_zero : ∀ s ∈ Set.Icc t₀ a, matMulVec B (ctControlCompensated A B₀ S h τ y s) = 0 :=
    fun s hs ↦ by rw [ctControlCompensated_eq_zero_of_mem_Icc A B₀ S τ y hh hs, matMulVec_zero]
  have hmid : (∫ s in t₀..t, matMulVec (NormedSpace.exp ((t - s) • A))
      (matMulVec B (ctControlCompensated A B₀ S h τ y s))) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; rw [hu_zero s ⟨hs.1, hs.2.trans ht.2⟩, matMulVec_zero],
      intervalIntegral.integral_zero]
  rw [hx.eq_variationOfConstants_forced (mul_nonneg (Nat.cast_nonneg _) hh.le) ht₀a
      (Set.uIcc_of_le ht₀a ▸ continuousOn_const.congr fun s hs ↦ hu_zero s hs).intervalIntegrable
      t ht, hmid, add_zero, show t - t₀ = t - 3 * (l : ℝ) * h by dsimp only [t₀]; push_cast; ring]

/-- Delay-compensated forcing residual on the `l`-th active window `[(3l+2)h, (3l+3)h]`. -/
noncomputable def compPiW {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ) (l : ℕ)
    (lam1 w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h;
  -(∫ s in a..t, matMulVec (ctActKernel A B₀ B S h t₀ s * NormedSpace.exp (τ (s - h) • A))
      (w₂ (s - h))) + (∫ s in t₀..t, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)) -
    (∫ s in a..t, matMulVec (ctActKernel A B₀ B S h t₀ s) (∫ r in t₀..(s - h - τ (s - h)),
      matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r)))

/-- Defining equation for `compPiW`. -/
theorem compPiW_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h : ℝ) (τ : ℝ → ℝ) (l : ℕ)
    (lam1 w₂ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    compPiW A B₀ B S h τ l lam1 w₂ t =
      -(∫ s in (((3 * l + 2 : ℕ) : ℝ) * h)..t,
          matMulVec (ctActKernel A B₀ B S h (((3 * l : ℕ) : ℝ) * h) s *
            NormedSpace.exp (τ (s - h) • A)) (w₂ (s - h))) +
        (∫ s in (((3 * l : ℕ) : ℝ) * h)..t,
          matMulVec (NormedSpace.exp ((((3 * l : ℕ) : ℝ) * h - s) • A)) (lam1 s)) -
        (∫ s in (((3 * l + 2 : ℕ) : ℝ) * h)..t,
          matMulVec (ctActKernel A B₀ B S h (((3 * l : ℕ) : ℝ) * h) s)
            (∫ r in (((3 * l : ℕ) : ℝ) * h)..(s - h - τ (s - h)),
              matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r))) := by
  rfl

private lemma compDoubleLam1_intervalIntegrable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {τ : ℝ → ℝ} {lam1 : ℝ → EuclideanSpace ℝ (Fin n)}
    {t₀ a b t h : ℝ} (hM : ContinuousOn M (Set.Icc a b)) (ht₀a : t₀ ≤ a) (hab : a ≤ b)
    (ht : t ∈ Set.Icc a b) (hτ_meas : Measurable τ) (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h)
    (ha_lo : a - h - h = t₀) (hb_hi : b - h = a) (hlam1 : IntervalIntegrable lam1 volume t₀ b) :
    IntervalIntegrable (fun s ↦ matMulVec (M s)
      (∫ r in t₀..(s - h - τ (s - h)), matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r)))
      volume a t := by
  have hexp_int := intervalIntegrable_continuousOn_matMulVec (show Continuous fun r : ℝ ↦
      NormedSpace.exp ((-r) • A) from (continuous_exp_smul A).comp continuous_neg).continuousOn
    (hlam1.mono_set (uIcc_subset_uIcc_of_le ht₀a (ht₀a.trans hab) le_rfl hab))
  let P : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦
    ∫ r in t₀..u, matMulVec (NormedSpace.exp ((-r) • A)) (lam1 r)
  have hP_cont : ContinuousOn P (Set.Icc t₀ a) :=
    (intervalIntegral.continuousOn_primitive_Icc
      (hexp_int.1.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm)).congr fun u hu ↦ by
      dsimp only [P]; rw [intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
  let PExt := fun u ↦ P (min a (max t₀ u)); let clamp := fun s : ℝ ↦ min b (max a s)
  have hPExt_cont : Continuous PExt := hP_cont.comp_continuous
    (continuous_const.min (continuous_const.max continuous_id))
    fun u ↦ ⟨le_min ht₀a (le_max_left _ _), min_le_left _ _⟩
  have hMExt_cont : Continuous fun s : ℝ ↦ M (clamp s) * NormedSpace.exp ((clamp s - h) • A) :=
    continuousOn_univ.mp (continuousOn_matMul_fv (hM.comp_continuous
      (continuous_const.min (continuous_const.max continuous_id))
      fun s ↦ ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩).continuousOn
      ((continuous_exp_smul A).comp ((continuous_const.min
        (continuous_const.max continuous_id)).sub continuous_const)).continuousOn)
  let fExt := fun s : ℝ ↦
    matMulVec (M (clamp s) * NormedSpace.exp ((clamp s - h) • A)) (PExt (s - h - τ (s - h)))
  have hfExt_meas : AEStronglyMeasurable fExt (volume.restrict (Set.Ioc a t)) :=
    continuous_matMulVec_uncurry.comp_aestronglyMeasurable (hMExt_cont.aestronglyMeasurable.prodMk
      (hPExt_cont.comp_aestronglyMeasurable (((measurable_id.sub measurable_const).sub
        (hτ_meas.comp (measurable_id.sub measurable_const))).aestronglyMeasurable)))
  have hdel_mem : ∀ s ∈ Set.Icc a b, s - h - τ (s - h) ∈ Set.Icc t₀ a := fun s hs ↦
    ⟨by linarith [hs.1, (hτ_range (s - h)).2, ha_lo],
     by linarith [hs.2, (hτ_range (s - h)).1, hb_hi]⟩
  obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_matMul_fv hM
    ((continuous_exp_smul A).comp (continuous_id.sub continuous_const)).continuousOn)
  obtain ⟨CP, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  have hfExt_int : IntervalIntegrable fExt volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hfExt_meas (max CM 0 * max CP 0)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hsab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩; have hm := hdel_mem s hsab
    dsimp only [fExt, PExt, clamp]
    rw [max_eq_right hsab.1, min_eq_right hsab.2, max_eq_right hm.1, min_eq_right hm.2]
    exact (norm_matMulVec_le _ _).trans (mul_le_mul ((hCM s hsab).trans (le_max_left _ _))
      ((hCP _ hm).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
  refine hfExt_int.congr_ae (Set.uIoc_of_le ht.1 ▸ (ae_restrict_mem measurableSet_Ioc).mono
    fun s hs ↦ ?_)
  have hsab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩; have hm := hdel_mem s hsab
  dsimp only [fExt, PExt, clamp]
  rw [max_eq_right hsab.1, min_eq_right hsab.2, max_eq_right hm.1, min_eq_right hm.2,
    ← matMulVec_matMulVec, matMulVec_intervalIntegral (NormedSpace.exp ((s - h) • A))
      (hexp_int.mono_set (uIcc_subset_uIcc_of_le hm.1 ht₀a le_rfl hm.2))]
  exact congrArg _ (intervalIntegral.integral_congr fun r _ ↦ by
    rw [matMulVec_matMulVec, ← exp_smul_add, show s - h + -r = s - h - r by ring])

/-- Interval integrability of delayed sensor noise, compensated control action, and forcing terms
on the `l`-th period `[3lh, (3l+3)h]`. -/
theorem compActControl_intervalIntegrable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ} (τ : ℝ → ℝ) (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h; let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
    let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
    IntervalIntegrable (fun s ↦ w₂ (s - h)) volume a b ∧
      IntervalIntegrable (fun s ↦ matMulVec (B₀ + dB)
        (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) s)) volume a b ∧
      IntervalIntegrable (fun s ↦ f s (x s) + w₁ s) volume t₀ b := by
  have hpos := hS.pos_h; intro t₀ a b
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hpos.le
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have ha_h : 0 ≤ a - h := by
    rw [show a - h = ((3 * l + 1 : ℕ) : ℝ) * h by dsimp only [a]; push_cast; ring]
    exact mul_nonneg (Nat.cast_nonneg _) hpos.le
  have hu_int : IntervalIntegrable (fun s ↦ matMulVec (B₀ + dB)
      (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) s)) volume a b := by
    rw [← genControl_eq_ctControlCompensated]
    exact intervalIntegrable_genControl_act A B₀ (B₀ + dB) l hS (exp_measurable_entries A hτ_meas h)
      (exp_norm_bound_of_range A hτ_range) hτ_meas (fun s ↦ ⟨(hτ_range s).1,
        (hτ_range s).2.trans hh⟩)
      (hx.continuousOn.mono fun _ hs ↦ ht₀_nn.trans hs.1) hw₂_int
  have hu_wait : IntervalIntegrable (fun s ↦ matMulVec (B₀ + dB)
      (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) s)) volume t₀ a :=
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n)))).intervalIntegrable.congr_ae
      (Set.uIoc_of_le ht₀a ▸ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only; rw [ctControlCompensated_eq_zero_of_mem_Icc A B₀ S τ _ hpos ⟨hs.1.le, hs.2⟩,
          matMulVec_zero])
  exact ⟨intervalIntegrable_shift_sub_const hab ha_h hw₂_int, hu_int,
    hx.intervalIntegrable_forcing_of_control ht₀_nn (ht₀a.trans hab) (hu_wait.trans hu_int)⟩

/-- Variation-of-constants decomposition on the `l`-th active interval `[(3l+2)h, (3l+3)h]`
for the delay-compensated closed-loop system. -/
theorem compSol_eq_on_act {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM t : ℝ} (τ : ℝ → ℝ) (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    x t = matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        ctDelta A B₀ S h 0 l t + ctTheta A B₀ dB S h 0 l t) (x (((3 * l : ℕ) : ℝ) * h)) +
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (compPiW A B₀ (B₀ + dB) S h τ l (fun s ↦ f s (x s) + w₁ s) w₂ t) := by
  have hh_pos := hS.pos_h; let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  let lam1 := fun s ↦ f s (x s) + w₁ s
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hτh : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h := fun s ↦ ⟨(hτ_range s).1, (hτ_range s).2.trans hh⟩
  obtain ⟨hw₂_sh, hu_int, hlam1_int⟩ :=
    compActControl_intervalIntegrable A B₀ dB τ l hS hτ_meas hτ_range hh hx hw₂_int
  have hsub1 := uIcc_subset_uIcc_of_le ht₀a (ht₀a.trans hab) le_rfl hab
  have hsub2 := uIcc_subset_uIcc_of_le ht.1 (ht₀a.trans hab) ht₀a ht.2
  have hint_t₀ := intervalIntegrable_exp_sub_matMulVec A t₀ hlam1_int
  have hfirst : matMulVec (NormedSpace.exp ((t - a) • A)) (x a) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x t₀) +
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (∫ s in t₀..a, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)) := by
    rw [compSol_eq_on_wait τ hx hh_pos l ⟨ht₀a, le_rfl⟩, matMulVec_add, matMulVec_matMulVec,
      ← exp_smul_add, show (t - a) + (a - 3 * (l : ℝ) * h) = t - 3 * (l : ℝ) * h by ring]
    congr 1; rw [matMulVec_intervalIntegral _ (intervalIntegrable_exp_sub_matMulVec A a
      (hlam1_int.mono_set hsub1)), matMulVec_intervalIntegral _ (hint_t₀.mono_set hsub1)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [matMulVec_matMulVec, ← exp_smul_add, matMulVec_matMulVec, ← exp_smul_add]
      exact congrArg (fun M ↦ matMulVec M _) (congrArg (fun c : ℝ ↦ NormedSpace.exp (c • A))
        (by dsimp only [t₀]; push_cast; ring))
  have hthird : (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (lam1 s)) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (∫ s in a..t, matMulVec (NormedSpace.exp ((t₀ - s) • A)) (lam1 s)) := by
    rw [matMulVec_intervalIntegral _ (hint_t₀.mono_set hsub2)]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [matMulVec_matMulVec, ← exp_smul_add]
      exact congrArg (fun M ↦ matMulVec M _) (congrArg (fun c : ℝ ↦ NormedSpace.exp (c • A))
        (by dsimp only [t₀]; push_cast; ring))
  have hcomb := intervalIntegral.integral_add_adjacent_intervals
    (hint_t₀.mono_set hsub1) (hint_t₀.mono_set hsub2)
  have hctrl_int : (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) s))) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        (ctDelta A B₀ S h 0 l t - 1) + ctTheta A B₀ dB S h 0 l t) (x t₀) +
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (-(∫ s in a..t, matMulVec (ctActKernel A B₀ (B₀ + dB) S h t₀ s *
            NormedSpace.exp (τ (s - h) • A)) (w₂ (s - h))) -
          ∫ s in a..t, matMulVec (ctActKernel A B₀ (B₀ + dB) S h t₀ s)
            (∫ r in t₀..(s - h - τ (s - h)),
              matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r))) := by
    have ha0 : ∀ s ∈ Set.Icc a b, (0 : ℝ) ≤ s := fun _ hs ↦ ht₀_nn.trans (ht₀a.trans hs.1)
    let M := ctActKernel A B₀ (B₀ + dB) S h t₀
    have hM_cont : ContinuousOn M (Set.Icc a b) :=
      (continuousOn_ctActKernel A B₀ (B₀ + dB) t₀ hS).mono ha0
    let M_blk : Matrix (Fin n) (Fin m) ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ := fun K s ↦
      -(NormedSpace.exp ((t - s) • A) * K * (S s • ctGainBlock A B₀ S h (s - t₀)) *
        NormedSpace.exp ((s - h - t₀) • A))
    have hMb_cont : ∀ K, ContinuousOn (M_blk K) (Set.Icc a b) := fun K ↦
      (continuousOn_matMul_fv (continuousOn_matMul_fv (continuousOn_matMul_fv
        ((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).continuousOn
        continuousOn_const) ((hS.continuousOn.mono ha0).smul
          ((continuous_ctGainBlock A B₀ S h).comp
            (continuous_id.sub continuous_const)).continuousOn))
        ((continuous_exp_smul A).comp
          ((continuous_id.sub continuous_const).sub continuous_const)).continuousOn).neg
    have hMb_int : ∀ K, IntervalIntegrable (M_blk K) volume a t := fun K ↦
      ((hMb_cont K).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    let T₁ := fun s ↦ matMulVec (M_blk B₀ s) (x t₀); let T₂ := fun s ↦ matMulVec (M_blk dB s) (x t₀)
    let T₃ := fun s ↦ matMulVec (NormedSpace.exp ((t - t₀) • A))
      (-matMulVec (M s * NormedSpace.exp (τ (s - h) • A)) (w₂ (s - h)))
    let T₄ := fun s ↦ matMulVec (NormedSpace.exp ((t - t₀) • A))
      (-matMulVec (M s) (∫ r in t₀..(s - h - τ (s - h)),
        matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r)))
    have hT_blk : ∀ K, IntervalIntegrable (fun s ↦ matMulVec (M_blk K s) (x t₀)) volume a t :=
      fun K ↦ (continuous_matMulVec_uncurry.comp_continuousOn (((hMb_cont K).mono
        (Set.Icc_subset_Icc_right ht.2)).prodMk continuousOn_const)).intervalIntegrable_of_Icc ht.1
    have hMw_int : IntervalIntegrable (fun s ↦ matMulVec (M s * NormedSpace.exp (τ (s - h) • A))
        (w₂ (s - h))) volume a t :=
      (intervalIntegrable_continuousOn_matMulVec (hM_cont.mono (Set.uIcc_of_le ht.1 ▸
        Set.Icc_subset_Icc_right ht.2)) (intervalIntegrable_measMatrix_matMulVec ht.1
          (exp_measurable_entries A hτ_meas h) (exp_norm_bound_of_range A hτ_range)
          (hw₂_sh.mono_set (uIcc_subset_uIcc_of_le ht.1 hab le_rfl ht.2)))).congr
        fun s _ ↦ matMulVec_matMulVec _ _ _
    have ha_lo : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
    have hb_hi : b - h = a := by dsimp only [b, a]; push_cast; ring
    have hMin_int := compDoubleLam1_intervalIntegrable A hM_cont ht₀a hab ht hτ_meas hτh ha_lo hb_hi
      hlam1_int
    have hT₃_int : IntervalIntegrable T₃ volume a t := intervalIntegrable_continuousOn_matMulVec
      (continuousOn_const (c := NormedSpace.exp ((t - t₀) • A))) hMw_int.neg
    have hT₄_int : IntervalIntegrable T₄ volume a t := intervalIntegrable_continuousOn_matMulVec
      (continuousOn_const (c := NormedSpace.exp ((t - t₀) • A))) hMin_int.neg
    have ht₀_cast : t₀ = 3 * (l : ℝ) * h := by dsimp only [t₀]; push_cast; ring
    have hae_eq : (fun s ↦ matMulVec (NormedSpace.exp ((t - s) • A))
          (matMulVec (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂) s))) =ᶠ[
            ae (volume.restrict (Set.uIoc a t))] (fun s ↦ T₁ s + T₂ s + T₃ s + T₄ s) := by
      rw [Set.uIoc_of_le ht.1]; refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      dsimp only; have hs_ioc : s ∈ Set.Ioc a b := ⟨hs.1, hs.2.trans ht.2⟩
      rw [ctControlCompensated_eq_block_measVarying A B₀ τ x w₂ hS hs_ioc, ← ht₀_cast]
      have hdel : s - h - τ (s - h) ∈ Set.Icc t₀ a :=
        ⟨by linarith [hs.1, (hτh (s - h)).2, ha_lo], by linarith [hs_ioc.2, (hτh (s - h)).1, hb_hi]⟩
      have hx_del := compSol_eq_on_wait τ hx hh_pos l hdel
      rw [← ht₀_cast, show ((3 * l : ℕ) : ℝ) * h = t₀ from rfl] at hx_del
      dsimp only [T₁, T₂, T₃, T₄, M_blk, M, lam1]; rw [ctActKernel_def]
      have hint_pull : matMulVec (NormedSpace.exp (τ (s - h) • A))
          (∫ r in t₀..(s - h - τ (s - h)),
            matMulVec (NormedSpace.exp ((s - h - τ (s - h) - r) • A)) (f r (x r) + w₁ r)) =
          ∫ r in t₀..(s - h - τ (s - h)),
            matMulVec (NormedSpace.exp ((s - h - r) • A)) (f r (x r) + w₁ r) := by
        rw [matMulVec_intervalIntegral _ (intervalIntegrable_exp_sub_matMulVec A (s - h - τ (s - h))
          (hlam1_int.mono_set (uIcc_subset_uIcc_of_le hdel.1 (ht₀a.trans hab) le_rfl
            (hdel.2.trans hab))))]
        exact intervalIntegral.integral_congr fun r _ ↦ by
          rw [matMulVec_matMulVec, ← exp_smul_add, show τ (s - h) + (s - h - τ (s - h) - r) =
            s - h - r by ring]
      rw [hx_del, matMulVec_add, matMulVec_add, matMulVec_smul, matMulVec_matMulVec,
        Matrix.mul_assoc _ (NormedSpace.exp (τ (s - h) • A)), ← exp_smul_add,
        show τ (s - h) + (s - h - τ (s - h) - t₀) = s - h - t₀ by ring,
        ← matMulVec_matMulVec (ctGainBlock A B₀ S h (s - t₀)) (NormedSpace.exp (τ (s - h) • A)),
        hint_pull, show NormedSpace.exp ((t - s) • A) = NormedSpace.exp ((t - t₀) • A) *
          NormedSpace.exp ((t₀ - s) • A) from by rw [← exp_smul_add, show t - t₀ + (t₀ - s) =
            t - s by ring]]
      simp_rw [show ∀ (P : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
        matMulVec (-P) v = -matMulVec P v from fun P v ↦ by
          rw [← neg_one_smul ℝ P, smul_matMulVec, neg_one_smul]]
      simp only [matMulVec_add, add_matMulVec, Matrix.add_mul, Matrix.mul_add, matMulVec_neg,
        neg_add, matMulVec_smul, Matrix.mul_smul, Matrix.smul_mul, smul_matMulVec,
        matMulVec_matMulVec, Matrix.mul_assoc, smul_add, neg_smul]; abel
    have ht_lo_2h : 2 * h ≤ t - 3 * (l : ℝ) * h := by have := ht.1; push_cast at this; linarith
    have ht_hi_3h : t - 3 * (l : ℝ) * h ≤ 3 * h := by have := ht.2; push_cast at this; linarith
    have hI_blk : ∀ K : Matrix (Fin n) (Fin m) ℝ, (∫ s in a..t, M_blk K s) =
        -(∫ σ in (2 * h)..(t - 3 * (l : ℝ) * h), NormedSpace.exp ((t - 3 * (l : ℝ) * h - σ) • A) *
          K * (S σ • ctGainBlock A B₀ S h σ) * NormedSpace.exp ((σ - h - 0) • A)) := fun K ↦ by
      conv_lhs => rw [show a = 2 * h + t₀ by dsimp only [a, t₀]; push_cast; ring,
        show t = (t - t₀) + t₀ from (sub_add_cancel t t₀).symm,
        ← intervalIntegral.integral_comp_add_right (M_blk K) t₀]
      rw [← intervalIntegral.integral_neg, ← ht₀_cast]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      dsimp only [M_blk]; rw [Set.uIcc_of_le (ht₀_cast ▸ ht_lo_2h)] at hσ
      rw [show t - (σ + t₀) = (t - 3 * (l : ℝ) * h) - σ by dsimp only [t₀]; push_cast; ring,
        add_sub_cancel_right, show σ + t₀ = σ + 3 * (l : ℝ) * h by dsimp only [t₀]; push_cast; ring,
        hS.add_three_mul l (by linarith [hσ.1]),
        show σ + 3 * (l : ℝ) * h - h - t₀ = σ - h - 0 by dsimp only [t₀]; push_cast; ring,
        ht₀_cast]
    have hI₁_eq : (∫ s in a..t, T₁ s) = matMulVec
        (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * (ctDelta A B₀ S h 0 l t - 1)) (x t₀) := by
      rw [← matMulVec_integral_fv (M_blk B₀) (x t₀) (hMb_int B₀), hI_blk B₀, ctDelta_def,
        ctDeltaBlock_def]; congr 1
      let L_m := (LinearMap.mulLeft ℝ (NormedSpace.exp ((t -
        3 * (l : ℝ) * h) • A))).toContinuousLinearMap
      let R_m := (LinearMap.mulRight ℝ ((ctGramian A B₀ S h)⁻¹ *
        NormedSpace.exp ((-0 : ℝ) • A))).toContinuousLinearMap
      let q_mat : ℝ → Matrix (Fin n) (Fin n) ℝ := fun σ ↦
        S σ • (NormedSpace.exp ((-σ) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-σ) • Aᵀ))
      have hq_int : IntervalIntegrable q_mat volume (2 * h) (t - 3 * (l : ℝ) * h) :=
        ((hS.continuousOn_act.mono (Set.Icc_subset_Icc_right ht_hi_3h)).smul (continuousOn_matMul_fv
          (continuousOn_matMul_fv (continuousOn_matMul_fv ((continuous_exp_smul A).comp
            continuous_neg).continuousOn continuousOn_const) continuousOn_const)
          ((continuous_exp_smul Aᵀ).comp continuous_neg).continuousOn)).intervalIntegrable_of_Icc
          ht_lo_2h
      rw [intervalIntegral.integral_congr (g := fun σ ↦ R_m (L_m (q_mat σ))) fun σ _ ↦ by
          dsimp only [L_m, R_m, q_mat]; simp only [LinearMap.coe_toContinuousLinearMap',
            LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
          rw [sub_eq_add_neg, exp_smul_add, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc _ (ctGainBlock A B₀ S h σ), ctGainBlock_mul_exp]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc],
        R_m.intervalIntegral_comp_comm ⟨L_m.integrable_comp hq_int.1, L_m.integrable_comp hq_int.2⟩,
        L_m.intervalIntegral_comp_comm hq_int]
      dsimp only [L_m, R_m, q_mat]; simp only [LinearMap.coe_toContinuousLinearMap',
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, sub_sub_cancel_left, Matrix.mul_neg,
        Matrix.mul_assoc]
    have hpull_neg : ∀ {g : ℝ → EuclideanSpace ℝ (Fin n)}, IntervalIntegrable g volume a t →
        (∫ s in a..t, matMulVec (NormedSpace.exp ((t - t₀) • A)) (-g s)) =
          matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (-(∫ s in a..t, g s)) := by
      intro g hg; simp_rw [matMulVec_neg]
      rw [intervalIntegral.integral_neg, ← matMulVec_intervalIntegral _ hg, ← ht₀_cast]
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae_eq),
      intervalIntegral.integral_add ((hT_blk B₀ |>.add (hT_blk dB)).add hT₃_int) hT₄_int,
      intervalIntegral.integral_add (hT_blk B₀ |>.add (hT_blk dB)) hT₃_int,
      intervalIntegral.integral_add (hT_blk B₀) (hT_blk dB), hI₁_eq,
      (by rw [← matMulVec_integral_fv (M_blk dB) (x t₀) (hMb_int dB), hI_blk dB, ctTheta_def,
        ctThetaBlock_def] : (∫ s in a..t, T₂ s) = matMulVec (ctTheta A B₀ dB S h 0 l t) (x t₀)),
      hpull_neg hMw_int, hpull_neg hMin_int,
      add_assoc (matMulVec _ (x t₀) + matMulVec _ (x t₀)) _ _, ← add_matMulVec, ← matMulVec_add,
      ← sub_eq_add_neg]
  dsimp only [compPiW]; dsimp only [t₀, a, lam1] at hfirst hthird hcomb hctrl_int ⊢
  rw [hx.eq_variationOfConstants_forced (ht₀_nn.trans ht₀a) hab hu_int t ht, hfirst, hctrl_int,
    hthird, add_assoc (matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x (↑(3 * l) * h))),
    add_left_comm (matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
      (∫ s in (↑(3 * l) * h)..(↑(3 * l + 2) * h), _)),
    ← add_assoc (matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) (x (↑(3 * l) * h))),
    ← add_matMulVec, Matrix.mul_sub, Matrix.mul_one, show ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
      X + (X * ctDelta A B₀ S h 0 l t - X + Y) = X * ctDelta A B₀ S h 0 l t + Y from
      fun _ _ ↦ by abel, add_assoc]
  congr 1; rw [← matMulVec_add, ← matMulVec_add]; congr 1
  rw [← hcomb, sub_eq_add_neg, add_comm (∫ s in (↑(3 * l) * h)..(↑(3 * l + 2) * h), _),
    add_right_comm (-∫ s in (↑(3 * l + 2) * h)..t, _),
    add_right_comm ((-∫ s in (↑(3 * l + 2) * h)..t, _) + _),
    ← add_assoc (-∫ s in (↑(3 * l + 2) * h)..t, _), ← sub_eq_add_neg]

/-- One-period transition equation relating `x ((3 * (l + 1)) * h)` to `x ((3 * l) * h)` via
`ctF` and `compPiW`. -/
theorem compSol_period_step {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ} (τ : ℝ → ℝ) (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    x (((3 * (l + 1) : ℕ) : ℝ) * h) = matMulVec (ctF A B₀ dB S h 0) (x (((3 * l : ℕ) : ℝ) * h)) +
      matMulVec (NormedSpace.exp ((3 * h) • A))
        (compPiW A B₀ (B₀ + dB) S h τ l (fun s ↦ f s (x s) + w₁ s) w₂
          (((3 * (l + 1) : ℕ) : ℝ) * h)) := by
  rw [compSol_eq_on_act A B₀ dB τ l hS hτ_meas hτ_range hh hx hw₂_int
      ((show ((3 * (l + 1) : ℕ) : ℝ) * h = ((3 * l + 3 : ℕ) : ℝ) * h by push_cast; ring) ▸
        ⟨by push_cast; linarith [hS.pos_h], le_rfl⟩),
    ctDelta_def, ctTheta_def, show ((3 * (l + 1) : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 3 * h by
      push_cast; ring, ctDeltaBlock_three_mul 0 hctrl hS, ctF_def]

/-- Iterated `l`-period trajectory expansion of `x ((3 * l) * h)` in powers of `ctF` and
`compPiW`. -/
theorem compSol_period_pow_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ dB : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM : ℝ} (τ : ℝ → ℝ) (l : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s) :
    x (((3 * l : ℕ) : ℝ) * h) = matMulVec (ctF A B₀ dB S h 0 ^ l) (x 0) +
      ∑ i ∈ Finset.range l,
        matMulVec (ctF A B₀ dB S h 0 ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
          (compPiW A B₀ (B₀ + dB) S h τ i (fun s ↦ f s (x s) + w₁ s) w₂
            (((3 * (i + 1) : ℕ) : ℝ) * h)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [compSol_period_step A B₀ dB τ l hctrl hS hτ_meas hτ_range hh hx hw₂_int, ih, matMulVec_add,
      matMulVec_matMulVec, ← pow_succ', Finset.sum_range_succ, add_assoc]
    congr 1; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    rw [← matMulVecCLM_apply (ctF A B₀ dB S h 0), map_sum]; congr 1
    refine Finset.sum_congr (M := EuclideanSpace ℝ (Fin n)) rfl fun i hi ↦ ?_
    have hil := Finset.mem_range.mp hi
    rw [matMulVecCLM_apply, matMulVec_matMulVec, ← Matrix.mul_assoc, ← pow_succ',
      show l - 1 - i + 1 = l - i by omega]

/-- Norm bound on the delay-compensated forcing residual `compPiW` over `[(3l+2)h, (3l+3)h]`. -/
theorem norm_compPiW_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ B : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τM lam1Max w₂Max t : ℝ}
    (τ : ℝ → ℝ) (l : ℕ) {lam1 w₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))
    (hΛ₁ : 0 ≤ lam1Max) (hw₂_nonneg : 0 ≤ w₂Max)
    (hlam1_bound : ∀ s ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) t, ‖lam1 s‖ ≤ lam1Max)
    (hw₂_bound : ∀ s ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) t, ‖w₂ s‖ ≤ w₂Max)
    (hlam1_int : IntervalIntegrable lam1 volume (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h))
    (hw₂_int : IntervalIntegrable (fun s ↦ w₂ (s - h)) volume
      (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    ‖compPiW A B₀ B S h τ l lam1 w₂ t‖ ≤
      ctAlpha1 A B₀ B S h 0 * lam1Max + Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ B S h * w₂Max := by
  have hh_pos := hS.pos_h; let t₀ : ℝ := ((3 * l : ℕ) : ℝ) * h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  let M := ctActKernel A B₀ B S h t₀
  have ht₀a : t₀ ≤ a := by dsimp only [t₀, a]; push_cast; linarith
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hM_cont : ContinuousOn M (Set.Icc a b) := (continuousOn_ctActKernel A B₀ B t₀ hS).mono
    fun _ hs ↦ (mul_nonneg (Nat.cast_nonneg _) hh_pos.le).trans hs.1
  have ht₀t : t₀ ≤ t := ht₀a.trans ht.1
  have hb_eq : b = 3 * h + t₀ := by dsimp only [b, t₀]; push_cast; ring
  have hτh : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ h := fun s ↦ ⟨(hτ_range s).1, (hτ_range s).2.trans hh⟩
  have ha_lo : a - h - h = t₀ := by dsimp only [a, t₀]; push_cast; ring
  have hb_hi : b - h = a := by dsimp only [b, a]; push_cast; ring
  have hMw_int : IntervalIntegrable
      (fun s ↦ matMulVec (M s * NormedSpace.exp (τ (s - h) • A)) (w₂ (s - h))) volume a t :=
    (intervalIntegrable_continuousOn_matMulVec (hM_cont.mono (Set.uIcc_of_le ht.1 ▸
      Set.Icc_subset_Icc_right ht.2)) (intervalIntegrable_measMatrix_matMulVec ht.1
        (exp_measurable_entries A hτ_meas h) (exp_norm_bound_of_range A hτ_range)
        (hw₂_int.mono_set (uIcc_subset_uIcc_of_le ht.1 hab le_rfl ht.2)))).congr
      fun s _ ↦ matMulVec_matMulVec _ _ _
  have hterm1 : ‖-(∫ s in a..t,
      matMulVec (M s * NormedSpace.exp (τ (s - h) • A)) (w₂ (s - h)))‖ ≤
      Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ B S h * w₂Max := by
    rw [norm_neg]
    have h2 : (∫ s in a..t, ‖matMulVec (M s * NormedSpace.exp (τ (s - h) • A)) (w₂ (s - h))‖) ≤
        (∫ s in a..t, ‖M s‖) * (Real.exp (τM * ‖A‖) * w₂Max) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht.1 hMw_int.norm (((hM_cont.mono
        (Set.Icc_subset_Icc_right ht.2)).norm.mul continuousOn_const).intervalIntegrable_of_Icc
          ht.1) fun s hs ↦ (norm_matMulVec_le _ _).trans ((mul_le_mul ((Matrix.l2_opNorm_mul
          _ _).trans (mul_le_mul_of_nonneg_left (exp_norm_bound_of_range A hτ_range s)
            (norm_nonneg _)))
        (hw₂_bound (s - h) ⟨by linarith [hs.1, ha_lo], by linarith [hs.2]⟩)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ((h2.trans
      (mul_le_mul_of_nonneg_right (integral_norm_ctActKernel_le A B₀ B l hS ht)
        (by positivity))).trans_eq (by ring))
  have hterm2 := norm_waitIntegral_le A (h := h) ht₀t (by linarith [ht.2, hb_eq]) hΛ₁ hlam1_bound
    (hlam1_int.mono_set (uIcc_subset_uIcc_of_le ht₀t (ht₀a.trans hab) le_rfl ht.2))
  let g_inner : ℝ → ℝ := fun s ↦ ∫ r in t₀..(s - h - 0), ‖NormedSpace.exp ((s - h - 0 - r) • A)‖
  have hg_shift : ∀ σ : ℝ, g_inner (σ + t₀) =
      ∫ u in (0 : ℝ)..(σ - h - 0), ‖NormedSpace.exp ((σ - h - 0 - u) • A)‖ := fun σ ↦ by
    dsimp only [g_inner]; rw [show (fun r : ℝ ↦ ‖NormedSpace.exp ((σ + t₀ - h - 0 - r) • A)‖) =
        fun r ↦ ‖NormedSpace.exp ((σ - h - 0 - (r - t₀)) • A)‖ from funext fun r ↦
          congrArg (fun c : ℝ ↦ ‖NormedSpace.exp (c • A)‖) (by ring),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ ‖NormedSpace.exp ((σ - h - 0 -
        u) • A)‖) t₀,
      sub_self, show σ + t₀ - h - 0 - t₀ = σ - h - 0 by ring_nf]
  have hg_cont : Continuous g_inner := by
    have hprim := intervalIntegral.continuous_primitive
      (fun a₁ b₁ ↦ ((continuous_exp_smul A).norm.intervalIntegrable a₁ b₁ (μ := volume))) 0
    rw [show g_inner = fun s ↦ ∫ u in (0 : ℝ)..(s - h - 0 - t₀), ‖NormedSpace.exp (u • A)‖ from
      funext fun s ↦ by dsimp only [g_inner]; rw [intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ ‖NormedSpace.exp (u • A)‖) (s - h - 0), sub_self]]
    exact hprim.comp
      (((continuous_id.sub continuous_const).sub continuous_const).sub continuous_const)
  let F₃ := fun s ↦ matMulVec (M s)
    (∫ r in t₀..(s - h - τ (s - h)), matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r))
  have hF₃_int :=
    compDoubleLam1_intervalIntegrable A hM_cont ht₀a hab ht hτ_meas hτh ha_lo hb_hi hlam1_int
  have hterm3 : ‖∫ s in a..t, F₃ s‖ ≤ (∫ σ in (2 * h)..(3 * h),
      ‖NormedSpace.exp ((-σ) • A) * B * (S σ • ctGainBlock A B₀ S h σ)‖ *
        (∫ u in (0 : ℝ)..(σ - h - 0), ‖NormedSpace.exp ((σ - h - 0 - u) • A)‖)) * lam1Max := by
    have h2 : (∫ s in a..t, ‖F₃ s‖) ≤ (∫ s in a..t, ‖M s‖ * g_inner s) * lam1Max := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht.1 hF₃_int.norm ((((hM_cont.mono
        (Set.Icc_subset_Icc_right ht.2)).norm.mul hg_cont.continuousOn).mul
          continuousOn_const).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
      have hs_lo : t₀ ≤ s - h - τ (s - h) := by linarith [hs.1, ha_lo, (hτh (s - h)).2]
      have hs_hi : s - h - τ (s - h) ≤ t := by linarith [hs.2, (hτh (s - h)).1]
      have hsub_int : (∫ r in t₀..(s - h - τ (s - h)), ‖NormedSpace.exp ((s - h - r) • A)‖) ≤
          g_inner s := by
        dsimp only [g_inner]; simp only [sub_zero]
        exact intervalIntegral.integral_mono_interval le_rfl hs_lo (by linarith [(hτh (s - h)).1])
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((continuous_exp_smul A).comp ((continuous_const (y := s - h)).sub
            continuous_id)).norm.intervalIntegrable t₀ (s - h))
      have hinner : ‖∫ r in t₀..(s - h - τ (s - h)),
          matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r)‖ ≤ g_inner s * lam1Max := by
        refine (intervalIntegral.norm_integral_le_integral_norm hs_lo).trans ((?_ : (∫ r in t₀..(s -
          h - τ (s - h)),
            ‖matMulVec (NormedSpace.exp ((s - h - r) • A)) (lam1 r)‖) ≤
              (∫ r in t₀..(s - h - τ (s - h)),
              ‖NormedSpace.exp ((s - h -
                r) • A)‖) * lam1Max).trans (mul_le_mul_of_nonneg_right hsub_int hΛ₁))
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_mono_on hs_lo (intervalIntegrable_exp_sub_matMulVec A (s -
          h) (hlam1_int.mono_set (uIcc_subset_uIcc_of_le hs_lo (ht₀a.trans hab) le_rfl
            (hs_hi.trans ht.2)))).norm
          (((show Continuous fun r : ℝ ↦ ‖NormedSpace.exp ((s - h - r) • A)‖ from
            ((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).norm).mul
              continuous_const).intervalIntegrable t₀ (s - h - τ (s - h))) fun r hr ↦
          (norm_matMulVec_le _ _).trans (mul_le_mul_of_nonneg_left
            (hlam1_bound r ⟨hr.1, hr.2.trans hs_hi⟩) (norm_nonneg _))
      exact (norm_matMulVec_le _ _).trans
        ((mul_le_mul_of_nonneg_left hinner (norm_nonneg _)).trans_eq (by ring))
    have h4 := (integral_norm_ctActKernel_mul_le A B₀ B l hS ht hg_cont (fun s hs ↦
      intervalIntegral.integral_nonneg (by linarith [hs, ha_lo]) fun _ _ ↦ norm_nonneg _)).trans_eq
      (intervalIntegral.integral_congr fun σ _ ↦ by rw [hg_shift σ])
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (h2.trans (mul_le_mul_of_nonneg_right h4 hΛ₁))
  rw [compPiW_def, ctAlpha1_def]
  refine ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)).trans_eq ?_
  ring

/-- Norm bound on the period-endpoint state `x ((3 * l) * h)` in terms of `‖x 0‖` and uniform
forcing/noise bounds on `[0, 3lh]`. -/
theorem norm_compSol_period_le {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τM lam1Max w₂Max : ℝ} (τ : ℝ → ℝ)
    (l : ℕ) {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hctrl : Matrix.IsControllable A B₀) (hS : IsAdmissibleWeight h S) (hτ_meas : Measurable τ)
    (hτ_range : ∀ s : ℝ, 0 ≤ τ s ∧ τ s ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A (B₀ + dB) (ctControlCompensated A B₀ S h τ (ctMeasVarying τ x w₂)) f w₁ x)
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hΛ₁ : 0 ≤ lam1Max) (hw₂_nonneg : 0 ≤ w₂Max)
    (hlam1_bound : ∀ s ∈ Set.Icc 0 (((3 * l : ℕ) : ℝ) * h), ‖f s (x s) + w₁ s‖ ≤ lam1Max)
    (hw₂_bound : ∀ s ∈ Set.Icc 0 (((3 * l : ℕ) : ℝ) * h), ‖w₂ s‖ ≤ w₂Max) :
    ‖x (((3 * l : ℕ) : ℝ) * h)‖ ≤ ‖ctF A B₀ dB S h 0 ^ l‖ * ‖x 0‖ +
      (∑ j ∈ Finset.range l, ‖ctF A B₀ dB S h 0 ^ j‖) * Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h 0 * lam1Max +
          Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max) := by
  have hh_pos := hS.pos_h
  rw [compSol_period_pow_eq A B₀ dB τ l hctrl hS hτ_meas hτ_range hh hx hw₂_int]
  have hexp3 : ‖NormedSpace.exp ((3 * h) • A)‖ ≤ Real.exp (3 * ‖A‖ * h) :=
    (l2_opNorm_exp_smul_le A (3 * h)).trans (Real.exp_le_exp.mpr
      (by rw [abs_of_nonneg (by positivity)]; ring_nf; rfl))
  have hterm : ∀ i ∈ Finset.range l,
      ‖matMulVec (ctF A B₀ dB S h 0 ^ (l - 1 - i) * NormedSpace.exp ((3 * h) • A))
        (compPiW A B₀ (B₀ + dB) S h τ i (fun s ↦ f s (x s) + w₁ s) w₂
          (((3 * (i + 1) : ℕ) : ℝ) * h))‖ ≤
      ‖ctF A B₀ dB S h 0 ^ (l - 1 - i)‖ * (Real.exp (3 * ‖A‖ * h) *
        (ctAlpha1 A B₀ (B₀ + dB) S h 0 * lam1Max +
          Real.exp (τM * ‖A‖) * ctAlpha2 A B₀ (B₀ + dB) S h * w₂Max)) := fun i hi ↦ by
    have hil : i + 1 ≤ l := Finset.mem_range.mp hi
    obtain ⟨hw₂_i, _, hlam1_i⟩ :=
      compActControl_intervalIntegrable A B₀ dB τ i hS hτ_meas hτ_range hh hx hw₂_int
    have hsub : ∀ s ∈ Set.Icc (((3 * i : ℕ) : ℝ) * h) (((3 * (i + 1) : ℕ) : ℝ) * h),
        s ∈ Set.Icc 0 (((3 * l : ℕ) : ℝ) * h) := fun s hs ↦
      ⟨(mul_nonneg (Nat.cast_nonneg _) hh_pos.le).trans hs.1, hs.2.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 3 hil) hh_pos.le)⟩
    have hpi := norm_compPiW_le A B₀ (B₀ + dB) τ i hS hτ_meas hτ_range hh
      ((show ((3 * (i + 1) : ℕ) : ℝ) * h = ((3 * i + 3 : ℕ) : ℝ) * h by push_cast; ring) ▸
        ⟨by push_cast; linarith, le_rfl⟩) hΛ₁ hw₂_nonneg
      (fun s hs ↦ hlam1_bound s (hsub s hs)) (fun s hs ↦ hw₂_bound s (hsub s hs)) hlam1_i hw₂_i
    exact (norm_matMulVec_le _ _).trans ((mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left hexp3 (norm_nonneg _))) hpi (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  exact (norm_add_le _ _).trans (add_le_add (norm_matMulVec_le _ _) ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum hterm).trans_eq (by
      rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j ↦ ‖ctF A B₀ dB S h 0 ^ j‖) l,
        ← mul_assoc]))))

end CompensatedFastVaryingDelay

end Papers.arxiv_2607_24595
