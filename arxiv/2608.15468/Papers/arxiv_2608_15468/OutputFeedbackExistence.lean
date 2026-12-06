module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15468.MultiObserver
public import Papers.arxiv_2608_15468.NormalForm
public import Papers.arxiv_2608_15468.StateFeedbackSMC

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Output-Feedback Sliding Mode Control and Closed-Loop Filippov Existence

Formalization of Section 4.3 (equations `(35)`--`(37)`) and global closed-loop Filippov trajectory
existence for Section 4.4 of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `hasDerivAt_outputFeedbackSlidingVar`, `hasDerivAt_half_sq_outputFeedbackSlidingVar`,
  `outputFeedback_filippov_dissipation_le`: time derivative of `s = y - K ηHat` and `V = s^2 / 2`
  and Filippov reaching-phase dissipation inequality.
* `IsOutputFeedbackModulation`, `isOutputFeedbackModulation_def`, `isOutputFeedbackModulation_iff`,
  `canonicalOutputFeedbackModulation`, `canonicalOutputFeedbackModulation_def`,
  `canonicalOutputFeedbackModulation_apply`,
  `isOutputFeedbackModulation_canonicalOutputFeedbackModulation`,
  `continuous_canonicalOutputFeedbackModulation`: output-feedback modulation inequality and
  canonical realization.
* `IsOutputFeedbackFilippovSol`, `isOutputFeedbackFilippovSol_def`,
  `isOutputFeedbackFilippovSol_iff`, `exists_isOutputFeedbackFilippovSol`: closed-loop Filippov
  differential inclusion predicate for the coupled plant, high-gain output observer, and ideal
  reduced-order observer, together with global Filippov solution existence from arbitrary initial
  states.
* `IsSubstitutedOutputFeedbackFilippovSol`, `isSubstitutedOutputFeedbackFilippovSol_def`,
  `isSubstitutedOutputFeedbackFilippovSol_iff`,
  `exists_isSubstitutedOutputFeedbackFilippovSol`: closed-loop Filippov differential inclusion
  predicate and global solution existence when the substituted reduced-order observer is used.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 4.3 (`Application of the Estimated Variables in the Control Law`):
  - Equation `(35)`: `slidingVar K ηHat y`.
  - Equation `(36)`: `hasDerivAt_outputFeedbackSlidingVar`.
  - Equation `(37)`: `IsOutputFeedbackModulation`.
- Section 4.4 (`Stability Analysis`):
  - Equation `(38)`: `canonicalOutputFeedbackModulation`,
    `isOutputFeedbackModulation_canonicalOutputFeedbackModulation`,
    `continuous_canonicalOutputFeedbackModulation`.
  - Equations `(39)`--`(47)`:
    `hasDerivAt_half_sq_outputFeedbackSlidingVar`, `outputFeedback_filippov_dissipation_le`.
  - Closed-loop Filippov trajectories and global existence: `IsOutputFeedbackFilippovSol`,
    `exists_isOutputFeedbackFilippovSol`, `IsSubstitutedOutputFeedbackFilippovSol`,
    `exists_isSubstitutedOutputFeedbackFilippovSol`.

## Formalization Notes

See `README.md#formalization-notes` for the observer-injection term `-K L Abar₁ (η - ηHat)`
omitted in eq. `(36)` and included in eq. `(40)`.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Section 4.3: Output-Feedback Sliding Variable and Modulation Function -/

section OutputFeedbackControl

/-- Time derivative of the observer-based sliding variable `s = y - K ηHat` along a normal-form
output equation and the ideal reduced-order observer. -/
theorem hasDerivAt_outputFeedbackSlidingVar {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    (K : Matrix (Fin 1) (Fin m) ℝ) (L : Matrix (Fin m) (Fin 1) ℝ)
    {u δ : ℝ → ℝ} {t₀ : ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hy : ∀ s ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hobs : IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun τ ↦ slidingVar K (ηHat τ) (y τ))
      ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t) -
        (matCLM (K * A₀) (ηHat t)) 0 - (matCLM (K * B₀) (scalarToEuclid (y t))) 0 -
        (matCLM (K * L * Abar₁) (η t - ηHat t)) 0) t := by
  have hZ := (isIdealReducedObserver_iff.1 hobs t ht.le).1
  have hLy := HasDerivAt.matCLM L (HasDerivAt.scalarToEuclid (hy t ht.le))
  have hsum : HasDerivAt (fun τ ↦ Z τ + matCLM L (scalarToEuclid (y τ)))
      (matCLM A₀ (ηHat t) + matCLM B₀ (scalarToEuclid (y t)) +
        matCLM (L * Abar₁) (η t - ηHat t)) t := by
    refine (hZ.add hLy).congr_deriv ?_
    have hrow : scalarToEuclid ((matCLM Abar₁ (η t)) 0) = matCLM Abar₁ (η t) :=
      scalarToEuclid_apply_zero (matCLM Abar₁ (η t))
    simp only [scalarToEuclid_add, scalarToEuclid_smul, hrow, map_add, map_sub, map_smul,
      matCLM_sub, matCLM_smul, matCLM_mul, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
    abel
  have hηHat : HasDerivAt ηHat
      (matCLM A₀ (ηHat t) + matCLM B₀ (scalarToEuclid (y t)) +
        matCLM (L * Abar₁) (η t - ηHat t)) t :=
    (hsum.hasDerivWithinAt.congr
      (fun s hs ↦ (isIdealReducedObserver_iff.1 hobs s hs).2)
      (isIdealReducedObserver_iff.1 hobs t ht.le).2).hasDerivAt (Ici_mem_nhds ht)
  refine (HasDerivAt.slidingVar K hηHat (hy t ht.le)).congr_deriv ?_
  rw [map_add, map_add, PiLp.add_apply, PiLp.add_apply, ← matCLM_mul_apply, ← matCLM_mul_apply,
    ← matCLM_mul_apply, ← Matrix.mul_assoc]
  ring

/-- Quadratic Lyapunov derivative `V' = s s'` for `V = s^2 / 2` with `s = y - K ηHat`. -/
theorem hasDerivAt_half_sq_outputFeedbackSlidingVar {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    (K : Matrix (Fin 1) (Fin m) ℝ) (L : Matrix (Fin m) (Fin 1) ℝ)
    {u δ : ℝ → ℝ} {t₀ : ℝ}
    {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hy : ∀ s ≥ t₀, HasDerivAt y ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s + k_p * (u s + δ s)) s)
    (hobs : IsIdealReducedObserver A₀ B₀ Abar₁ Bbar₁ k_p L u δ t₀ Z ηHat y)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun τ ↦ slidingVar K (ηHat τ) (y τ) ^ 2 / 2)
      (slidingVar K (ηHat t) (y t) *
        ((matCLM Abar₁ (η t)) 0 + Bbar₁ * y t + k_p * (u t + δ t) -
          (matCLM (K * A₀) (ηHat t)) 0 - (matCLM (K * B₀) (scalarToEuclid (y t))) 0 -
          (matCLM (K * L * Abar₁) (η t - ηHat t)) 0)) t := by
  refine ((hasDerivAt_outputFeedbackSlidingVar K L hy hobs ht).pow 2).div_const 2
    |>.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  ring

/-- Output-feedback modulation lower bound using estimated state `ηHat`, output `y`, and auxiliary
filter variable `l`. -/
@[nolint defsWithUnderscore]
def IsOutputFeedbackModulation {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (k_min c : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ) : Prop :=
  ∀ t ηHat y l,
    (‖Abar₁‖ * ‖ηHat‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖ηHat‖ + ‖K * B₀‖ * |y| + |l|) / k_min + c ≤
      ρ t ηHat y l

/-- Definitional unfolding of `IsOutputFeedbackModulation`. -/
theorem isOutputFeedbackModulation_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (k_min c : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ) :
    IsOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_min c ρ =
      (∀ t ηHat y l,
        (‖Abar₁‖ * ‖ηHat‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖ηHat‖ + ‖K * B₀‖ * |y| + |l|) / k_min + c ≤
          ρ t ηHat y l) := by
  unfold IsOutputFeedbackModulation; rfl

/-- Characterization of `IsOutputFeedbackModulation`. -/
@[simp, grind =]
theorem isOutputFeedbackModulation_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ : ℝ}
    {K : Matrix (Fin 1) (Fin m) ℝ} {k_min c : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} :
    IsOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_min c ρ ↔
      ∀ t ηHat y l,
        (‖Abar₁‖ * ‖ηHat‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖ηHat‖ + ‖K * B₀‖ * |y| + |l|) / k_min + c ≤
          ρ t ηHat y l := by
  unfold IsOutputFeedbackModulation; exact Iff.rfl

/-- Canonical output-feedback modulation function with `k_min = |k_p|`. -/
@[nolint defsWithUnderscore]
noncomputable def canonicalOutputFeedbackModulation {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (k_p c : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ :=
  fun _ ηHat y l ↦
    (‖Abar₁‖ * ‖ηHat‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖ηHat‖ + ‖K * B₀‖ * |y| + |l|) / |k_p| + c

/-- Definitional unfolding of `canonicalOutputFeedbackModulation`. -/
theorem canonicalOutputFeedbackModulation_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (k_p c t : ℝ) (ηHat : EuclideanSpace ℝ (Fin m)) (y l : ℝ) :
    canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c t ηHat y l =
      (‖Abar₁‖ * ‖ηHat‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖ηHat‖ + ‖K * B₀‖ * |y| + |l|) /
        |k_p| + c := by
  unfold canonicalOutputFeedbackModulation; rfl

/-- Evaluation of `canonicalOutputFeedbackModulation`. -/
@[simp, grind =]
theorem canonicalOutputFeedbackModulation_apply {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (k_p c t : ℝ) (ηHat : EuclideanSpace ℝ (Fin m)) (y l : ℝ) :
    canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c t ηHat y l =
      (‖Abar₁‖ * ‖ηHat‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖ηHat‖ + ‖K * B₀‖ * |y| + |l|) /
        |k_p| + c := by
  unfold canonicalOutputFeedbackModulation; rfl

/-- `canonicalOutputFeedbackModulation` satisfies `IsOutputFeedbackModulation` with `k_min = |k_p|`
whenever `k_p ≠ 0`. -/
theorem isOutputFeedbackModulation_canonicalOutputFeedbackModulation {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (k_p c : ℝ) (_hk_p : k_p ≠ 0) :
    IsOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K |k_p| c
      (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) := by
  rw [isOutputFeedbackModulation_iff]
  intro t ηHat y l
  rw [canonicalOutputFeedbackModulation_apply]

/-- Continuity of `canonicalOutputFeedbackModulation` in `(t, ηHat, y, l)`. -/
theorem continuous_canonicalOutputFeedbackModulation {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (k_p c : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) × ℝ × ℝ ↦
      canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c
        p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [canonicalOutputFeedbackModulation_def]
  fun_prop

/-- Reaching-phase dissipation inequality for `s = y - K ηHat` under set-valued output-feedback
sliding mode control `u = -sgn(k_p) ρ w` (`w ∈ setValuedSgn s`). -/
theorem outputFeedback_filippov_dissipation_le {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p k_min c : ℝ}
    (K : Matrix (Fin 1) (Fin m) ℝ) (L : Matrix (Fin m) (Fin 1) ℝ)
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ}
    (hk_min : 0 < k_min) (hk_le : k_min ≤ |k_p|)
    (hρ : IsOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_min c ρ)
    (t : ℝ) (η ηHat : EuclideanSpace ℝ (Fin m)) (y l δ : ℝ)
    {w : ℝ} (hw : w ∈ ODE.setValuedSgn (slidingVar K ηHat y)) :
    let u := -ODE.scalarSgn k_p * ρ t ηHat y l * w
    slidingVar K ηHat y *
      ((matCLM Abar₁ η) 0 + Bbar₁ * y + k_p * (u + δ) -
        (matCLM (K * A₀) ηHat) 0 - (matCLM (K * B₀) (scalarToEuclid y)) 0 -
        (matCLM (K * L * Abar₁) (η - ηHat)) 0) ≤
      -|k_p| * c * |slidingVar K ηHat y| +
        |slidingVar K ηHat y| *
          (‖Abar₁‖ * ‖η - ηHat‖ + ‖K * L * Abar₁‖ * ‖η - ηHat‖ + |k_p * δ + l|) := by
  intro u
  set s : ℝ := slidingVar K ηHat y
  obtain ⟨_, hsw⟩ := ODE.mem_setValuedSgn_iff.mp hw
  have hk_pos : 0 < |k_p| := hk_min.trans_le hk_le
  set N : ℝ := ‖Abar₁‖ * ‖ηHat‖ + |Bbar₁| * |y| + ‖K * A₀‖ * ‖ηHat‖ + ‖K * B₀‖ * |y| + |l|
  have hdiv_le : N / |k_p| ≤ N / k_min := div_le_div_of_nonneg_left (by positivity) hk_min hk_le
  have hρ_kp : N / |k_p| + c ≤ ρ t ηHat y l := by
    linarith [isOutputFeedbackModulation_iff.1 hρ t ηHat y l]
  have hmul_kp : N + |k_p| * c ≤ |k_p| * ρ t ηHat y l := by
    have h := mul_le_mul_of_nonneg_left hρ_kp hk_pos.le
    rwa [mul_add, mul_div_cancel₀ _ hk_pos.ne'] at h
  have hctrl : s * (k_p * u) = -(|k_p| * ρ t ηHat y l) * |s| := by
    calc s * (k_p * (-ODE.scalarSgn k_p * ρ t ηHat y l * w))
        = -(k_p * ODE.scalarSgn k_p) * ρ t ηHat y l * (s * w) := by ring
      _ = -(|k_p| * ρ t ηHat y l) * |s| := by rw [ODE.mul_scalarSgn_eq_abs k_p, hsw]; ring
  have h1 : s * (matCLM Abar₁ η) 0 ≤ |s| * (‖Abar₁‖ * ‖η‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_rowMul_le Abar₁ η) (abs_nonneg s)
  have h2 : s * (Bbar₁ * y) ≤ |s| * (|Bbar₁| * |y|) :=
    (le_abs_self _).trans (by rw [abs_mul, abs_mul])
  have h3 : -(s * (matCLM (K * A₀) ηHat) 0) ≤ |s| * (‖K * A₀‖ * ‖ηHat‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_rowMul_le (K * A₀) ηHat) (abs_nonneg s)
  have h4 : -(s * (matCLM (K * B₀) (scalarToEuclid y)) 0) ≤ |s| * (‖K * B₀‖ * |y|) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_scalarMatMul_le (K * B₀) y) (abs_nonneg s)
  have h5 : -(s * (matCLM (K * L * Abar₁) (η - ηHat)) 0) ≤
      |s| * (‖K * L * Abar₁‖ * ‖η - ηHat‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_rowMul_le (K * L * Abar₁) (η - ηHat)) (abs_nonneg s)
  have h6 : s * (k_p * δ) ≤ |s| * (|k_p * δ + l| + |l|) := by
    have htri : |k_p * δ| ≤ |k_p * δ + l| + |l| := by
      calc |k_p * δ| = |(k_p * δ + l) - l| := by ring_nf
        _ ≤ |k_p * δ + l| + |l| := abs_sub _ _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left htri (abs_nonneg s)
  have hnorm_diff : ‖η‖ - ‖ηHat‖ ≤ ‖η - ηHat‖ := norm_sub_norm_le η ηHat
  have hAbar_diff : |s| * (‖Abar₁‖ * ‖η‖) - |s| * (‖Abar₁‖ * ‖ηHat‖) ≤
      |s| * (‖Abar₁‖ * ‖η - ηHat‖) := by
    have hsub : ‖Abar₁‖ * ‖η‖ - ‖Abar₁‖ * ‖ηHat‖ ≤ ‖Abar₁‖ * ‖η - ηHat‖ := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg Abar₁)
    have hmul := mul_le_mul_of_nonneg_left hsub (abs_nonneg s)
    linarith
  have hsplit :
      s * ((matCLM Abar₁ η) 0 + Bbar₁ * y + k_p * (u + δ) -
        (matCLM (K * A₀) ηHat) 0 - (matCLM (K * B₀) (scalarToEuclid y)) 0 -
        (matCLM (K * L * Abar₁) (η - ηHat)) 0) =
      s * (matCLM Abar₁ η) 0 + s * (Bbar₁ * y) - s * (matCLM (K * A₀) ηHat) 0 -
        s * (matCLM (K * B₀) (scalarToEuclid y)) 0 -
        s * (matCLM (K * L * Abar₁) (η - ηHat)) 0 + s * (k_p * δ) + s * (k_p * u) := by
    ring
  rw [hsplit, hctrl]
  have hρ_prod : |s| * N + |k_p| * c * |s| ≤ (|k_p| * ρ t ηHat y l) * |s| := by
    nlinarith [abs_nonneg s]
  dsimp only [N] at hρ_prod
  linarith

end OutputFeedbackControl

/-! ### Section 4.4: Closed-Loop Output-Feedback Filippov Differential Inclusion & Existence -/

section ClosedLoopOutputFeedbackExistence

/-- Closed-loop Filippov differential inclusion predicate on `[t₀, ∞)` coupling the uncertain
normal-form plant, the high-gain output observer, the ideal reduced-order state observer, and
set-valued sliding-mode output feedback. -/
@[nolint defsWithUnderscore]
def IsOutputFeedbackFilippovSol {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ) (d : ℝ → ℝ) (ε t₀ : ℝ)
    (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))) ∧
  ODE.IsNonautDiffInclusionSolFrom
    (fun t (p : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))) ↦
      let η_p := p.1.1
      let y_p := p.1.2
      let yHat_p := p.2.1
      let Z_p := p.2.2
      let ηHat_p := Z_p + matCLM L (scalarToEuclid y_p)
      let l_p := auxFilterVar ε yHat_p y_p
      let δ_p := lumpedUncertainty k_p ΔA₁ ΔB₁ d η_p y_p t
      {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t ηHat_p y_p l_p) (slidingVar K ηHat_p y_p),
        v = ((matCLM A₀ η_p + matCLM B₀ (scalarToEuclid y_p),
              (matCLM (Abar₁ + ΔA₁) η_p) 0 + (Bbar₁ + ΔB₁) * y_p + k_p * (u + d t)),
             ((matCLM Abar₁ ηHat_p) 0 + Bbar₁ * y_p + k_p * u - (yHat_p - y_p) / ε,
              matCLM (A₀ - L * Abar₁) ηHat_p + matCLM (B₀ - Bbar₁ • L) (scalarToEuclid y_p) -
                matCLM L (scalarToEuclid (k_p * (u + δ_p)))))})
    t₀ (fun t ↦ ((η t, y t), (yHat t, Z t)))

/-- Definitional unfolding of `IsOutputFeedbackFilippovSol`. -/
theorem isOutputFeedbackFilippovSol_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ) (d : ℝ → ℝ) (ε t₀ : ℝ)
    (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀ yHat y η Z ηHat =
      ((∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))) ∧
       ODE.IsNonautDiffInclusionSolFrom
         (fun t (p : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))) ↦
           let η_p := p.1.1
           let y_p := p.1.2
           let yHat_p := p.2.1
           let Z_p := p.2.2
           let ηHat_p := Z_p + matCLM L (scalarToEuclid y_p)
           let l_p := auxFilterVar ε yHat_p y_p
           let δ_p := lumpedUncertainty k_p ΔA₁ ΔB₁ d η_p y_p t
           {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t ηHat_p y_p l_p)
                  (slidingVar K ηHat_p y_p),
             v = ((matCLM A₀ η_p + matCLM B₀ (scalarToEuclid y_p),
                   (matCLM (Abar₁ + ΔA₁) η_p) 0 + (Bbar₁ + ΔB₁) * y_p + k_p * (u + d t)),
                  ((matCLM Abar₁ ηHat_p) 0 + Bbar₁ * y_p + k_p * u - (yHat_p - y_p) / ε,
                   matCLM (A₀ - L * Abar₁) ηHat_p + matCLM (B₀ - Bbar₁ • L) (scalarToEuclid y_p) -
                     matCLM L (scalarToEuclid (k_p * (u + δ_p)))))})
         t₀ (fun t ↦ ((η t, y t), (yHat t, Z t)))) := by
  unfold IsOutputFeedbackFilippovSol; rfl

/-- Characterization of `IsOutputFeedbackFilippovSol`. -/
@[simp, grind =]
theorem isOutputFeedbackFilippovSol_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {ΔB₁ : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀ yHat y η Z ηHat ↔
      (∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))) ∧
      ODE.IsNonautDiffInclusionSolFrom
        (fun t (p : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))) ↦
          let η_p := p.1.1
          let y_p := p.1.2
          let yHat_p := p.2.1
          let Z_p := p.2.2
          let ηHat_p := Z_p + matCLM L (scalarToEuclid y_p)
          let l_p := auxFilterVar ε yHat_p y_p
          let δ_p := lumpedUncertainty k_p ΔA₁ ΔB₁ d η_p y_p t
          {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t ηHat_p y_p l_p)
                 (slidingVar K ηHat_p y_p),
            v = ((matCLM A₀ η_p + matCLM B₀ (scalarToEuclid y_p),
                  (matCLM (Abar₁ + ΔA₁) η_p) 0 + (Bbar₁ + ΔB₁) * y_p + k_p * (u + d t)),
                 ((matCLM Abar₁ ηHat_p) 0 + Bbar₁ * y_p + k_p * u - (yHat_p - y_p) / ε,
                  matCLM (A₀ - L * Abar₁) ηHat_p + matCLM (B₀ - Bbar₁ • L) (scalarToEuclid y_p) -
                    matCLM L (scalarToEuclid (k_p * (u + δ_p)))))})
        t₀ (fun t ↦ ((η t, y t), (yHat t, Z t))) := by
  unfold IsOutputFeedbackFilippovSol; exact Iff.rfl

/-- Restricting a global closed-loop output-feedback Filippov trajectory from `[t₀, ∞)` to any
sub-horizon `[t₁, ∞)` with `t₀ ≤ t₁`. -/
theorem IsOutputFeedbackFilippovSol.mono {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {ΔB₁ : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ t₁ : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht₀t₁ : t₀ ≤ t₁)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat) :
    IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₁
      yHat y η Z ηHat := by
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  refine isOutputFeedbackFilippovSol_iff.mpr
    ⟨fun t ht ↦ hηHat_eq t (ht₀t₁.trans ht),
     hinc.1.mono (Ici_subset_Ici.mpr ht₀t₁), fun T hT ↦
      (hinc.2 T (ht₀t₁.trans_lt hT)).mono ht₀t₁ hT.le le_rfl⟩

/-- Closed-loop Filippov differential inclusion predicate on `[t₀, ∞)` when the substituted
reduced-order state observer is coupled in place of the ideal reduced-order observer. -/
@[nolint defsWithUnderscore]
def IsSubstitutedOutputFeedbackFilippovSol {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ) (d : ℝ → ℝ) (ε t₀ : ℝ)
    (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))) ∧
  ODE.IsNonautDiffInclusionSolFrom
    (fun t (p : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))) ↦
      let η_p := p.1.1
      let y_p := p.1.2
      let yHat_p := p.2.1
      let Z_p := p.2.2
      let ηHat_p := Z_p + matCLM L (scalarToEuclid y_p)
      let l_p := auxFilterVar ε yHat_p y_p
      {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t ηHat_p y_p l_p) (slidingVar K ηHat_p y_p),
        v = ((matCLM A₀ η_p + matCLM B₀ (scalarToEuclid y_p),
              (matCLM (Abar₁ + ΔA₁) η_p) 0 + (Bbar₁ + ΔB₁) * y_p + k_p * (u + d t)),
             ((matCLM Abar₁ ηHat_p) 0 + Bbar₁ * y_p + k_p * u - (yHat_p - y_p) / ε,
              matCLM (A₀ - L * Abar₁) ηHat_p + matCLM (B₀ - Bbar₁ • L) (scalarToEuclid y_p) -
                matCLM L (scalarToEuclid (k_p * u - l_p))))})
    t₀ (fun t ↦ ((η t, y t), (yHat t, Z t)))

/-- Definitional unfolding of `IsSubstitutedOutputFeedbackFilippovSol`. -/
theorem isSubstitutedOutputFeedbackFilippovSol_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ) (d : ℝ → ℝ) (ε t₀ : ℝ)
    (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsSubstitutedOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat =
      ((∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))) ∧
       ODE.IsNonautDiffInclusionSolFrom
         (fun t (p : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))) ↦
           let η_p := p.1.1
           let y_p := p.1.2
           let yHat_p := p.2.1
           let Z_p := p.2.2
           let ηHat_p := Z_p + matCLM L (scalarToEuclid y_p)
           let l_p := auxFilterVar ε yHat_p y_p
           {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t ηHat_p y_p l_p)
                  (slidingVar K ηHat_p y_p),
             v = ((matCLM A₀ η_p + matCLM B₀ (scalarToEuclid y_p),
                   (matCLM (Abar₁ + ΔA₁) η_p) 0 + (Bbar₁ + ΔB₁) * y_p + k_p * (u + d t)),
                  ((matCLM Abar₁ ηHat_p) 0 + Bbar₁ * y_p + k_p * u - (yHat_p - y_p) / ε,
                   matCLM (A₀ - L * Abar₁) ηHat_p + matCLM (B₀ - Bbar₁ • L) (scalarToEuclid y_p) -
                     matCLM L (scalarToEuclid (k_p * u - l_p))))})
         t₀ (fun t ↦ ((η t, y t), (yHat t, Z t)))) := by
  unfold IsSubstitutedOutputFeedbackFilippovSol; rfl

/-- Characterization of `IsSubstitutedOutputFeedbackFilippovSol`. -/
@[simp, grind =]
theorem isSubstitutedOutputFeedbackFilippovSol_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {ΔB₁ : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsSubstitutedOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat ↔
      (∀ t ≥ t₀, ηHat t = Z t + matCLM L (scalarToEuclid (y t))) ∧
      ODE.IsNonautDiffInclusionSolFrom
        (fun t (p : (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))) ↦
          let η_p := p.1.1
          let y_p := p.1.2
          let yHat_p := p.2.1
          let Z_p := p.2.2
          let ηHat_p := Z_p + matCLM L (scalarToEuclid y_p)
          let l_p := auxFilterVar ε yHat_p y_p
          {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t ηHat_p y_p l_p)
                 (slidingVar K ηHat_p y_p),
            v = ((matCLM A₀ η_p + matCLM B₀ (scalarToEuclid y_p),
                  (matCLM (Abar₁ + ΔA₁) η_p) 0 + (Bbar₁ + ΔB₁) * y_p + k_p * (u + d t)),
                 ((matCLM Abar₁ ηHat_p) 0 + Bbar₁ * y_p + k_p * u - (yHat_p - y_p) / ε,
                  matCLM (A₀ - L * Abar₁) ηHat_p + matCLM (B₀ - Bbar₁ • L) (scalarToEuclid y_p) -
                    matCLM L (scalarToEuclid (k_p * u - l_p))))})
        t₀ (fun t ↦ ((η t, y t), (yHat t, Z t))) := by
  unfold IsSubstitutedOutputFeedbackFilippovSol; exact Iff.rfl

private abbrev OFState (m : ℕ) :=
  (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))

private noncomputable def ofScalarToEuclidCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  scalarToEuclidCLM

@[simp]
private lemma ofScalarToEuclidCLM_apply (r : ℝ) :
    ofScalarToEuclidCLM r = scalarToEuclid r :=
  scalarToEuclidCLM_apply r

private noncomputable def ofEuclidScalarCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private noncomputable def ofEtaCLM (m : ℕ) : OFState m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def ofYCLM (m : ℕ) : OFState m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def ofYHatCLM (m : ℕ) : OFState m →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def ofZCLM (m : ℕ) : OFState m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def ofEtaHatCLM {m : ℕ} (L : Matrix (Fin m) (Fin 1) ℝ) :
    OFState m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ofZCLM m + (matCLM L).comp (ofScalarToEuclidCLM.comp (ofYCLM m))

private noncomputable def ofSlidingCLM {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) : OFState m →L[ℝ] ℝ :=
  ofYCLM m - ofEuclidScalarCLM.comp ((matCLM K).comp (ofEtaHatCLM L))

@[simp]
private lemma ofSlidingCLM_apply {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (p : OFState m) :
    ofSlidingCLM K L p = slidingVar K (p.2.2 + matCLM L (scalarToEuclid p.1.2)) p.1.2 := by
  simp [ofSlidingCLM, ofEtaHatCLM, ofYCLM, ofZCLM, ofEuclidScalarCLM, slidingVar_apply]

private noncomputable def ofControlInjCLM {m : ℕ} (L : Matrix (Fin m) (Fin 1) ℝ) :
    ℝ →L[ℝ] OFState m :=
  (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)).prod
    ((ContinuousLinearMap.id ℝ ℝ).prod (-(matCLM L).comp ofScalarToEuclidCLM))

@[simp]
private lemma ofControlInjCLM_apply {m : ℕ} (L : Matrix (Fin m) (Fin 1) ℝ) (r : ℝ) :
    ofControlInjCLM L r =
      (((0 : EuclideanSpace ℝ (Fin m)), r), (r, -matCLM L (scalarToEuclid r))) := by
  simp [ofControlInjCLM, ofScalarToEuclidCLM_apply]

private lemma norm_ofControlInjCLM_le {m : ℕ} (L : Matrix (Fin m) (Fin 1) ℝ) (r : ℝ) :
    ‖ofControlInjCLM L r‖ ≤ (1 + ‖L‖) * |r| := by
  rw [ofControlInjCLM_apply, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  simp only [norm_zero, Real.norm_eq_abs, norm_neg]
  have hL : ‖matCLM L (scalarToEuclid r)‖ ≤ (1 + ‖L‖) * |r| :=
    (norm_colMulScalar_le L r).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg L]) (abs_nonneg r))
  have hr : |r| ≤ (1 + ‖L‖) * |r| := by
    calc |r| = 1 * |r| := (one_mul _).symm
      _ ≤ (1 + ‖L‖) * |r| := mul_le_mul_of_nonneg_right (by linarith [norm_nonneg L]) (abs_nonneg r)
  exact max_le (max_le (by positivity) hr) (max_le hr hL)

private noncomputable def ofSetMap {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (α : OFState m → ℝ) (p : OFState m) : Set (OFState m) :=
  {v | ∃ w ∈ ODE.setValuedSgn (ofSlidingCLM K L p), v = ofControlInjCLM L (α p * w)}

private lemma isMarchaudMap_ofSetMap {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) {α : OFState m → ℝ} (hα : Continuous α) :
    ODE.IsMarchaudMap (ofSetMap K L α) := by
  refine ⟨fun p ↦ ⟨ofControlInjCLM L (α p * ODE.scalarSgn (ofSlidingCLM K L p)),
      ODE.scalarSgn (ofSlidingCLM K L p), ODE.scalarSgn_mem_setValuedSgn _, rfl⟩,
    fun p ↦ ?_, ?_, ?_⟩
  · let T_lin : ℝ →ₗ[ℝ] OFState m :=
      (ofControlInjCLM L).toLinearMap.comp (LinearMap.mul ℝ ℝ (α p))
    have himg : ofSetMap K L α p = T_lin '' ODE.setValuedSgn (ofSlidingCLM K L p) := by
      ext v
      simp only [ofSetMap, Set.mem_ofPred_eq, Set.mem_image, T_lin, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearMap.mul_apply']
      exact ⟨fun ⟨w, hw, hv⟩ ↦ ⟨w, hw, hv.symm⟩, fun ⟨w, hw, hv⟩ ↦ ⟨w, hw, hv.symm⟩⟩
    rw [himg]
    exact (ODE.convex_setValuedSgn _).linear_image T_lin
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    intro seq ⟨p, v⟩ hmem hlim
    have hp_lim : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 p) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hv_lim : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 v) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    choose ws hws using hmem
    have hws_mem : ∀ n, ws n ∈ ODE.setValuedSgn (ofSlidingCLM K L (seq n).1) := fun n ↦ (hws n).1
    have hws_eq : ∀ n, (seq n).2 = ofControlInjCLM L (α (seq n).1 * ws n) := fun n ↦ (hws n).2
    have hws_icc : ∀ n, ws n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
      abs_le.mp (ODE.mem_setValuedSgn_iff.mp (hws_mem n)).1
    obtain ⟨w, _, φ, hφ_mono, hw_lim⟩ := isCompact_Icc.tendsto_subseq hws_icc
    have hw_mem : w ∈ ODE.setValuedSgn (ofSlidingCLM K L p) :=
      ODE.isMarchaudMap_setValuedSgn.hasClosedGraph.mem_of_tendsto
        ((ofSlidingCLM K L).continuous.continuousAt.tendsto.comp
          (hp_lim.comp hφ_mono.tendsto_atTop))
        hw_lim (fun n ↦ hws_mem (φ n))
    have hv_sub : Tendsto (fun n ↦ (seq (φ n)).2) atTop (𝓝 (ofControlInjCLM L (α p * w))) := by
      have hcont : Continuous (fun q : OFState m × ℝ ↦ ofControlInjCLM L (α q.1 * q.2)) :=
        (ofControlInjCLM L).continuous.comp ((hα.comp continuous_fst).mul continuous_snd)
      refine (hcont.continuousAt.tendsto.comp
        ((hp_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hw_lim)).congr fun n ↦ ?_
      exact (hws_eq (φ n)).symm
    exact ⟨w, hw_mem, tendsto_nhds_unique (hv_lim.comp hφ_mono.tendsto_atTop) hv_sub⟩
  · intro p
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hα.continuousAt 1 zero_lt_one
    refine ⟨Metric.ball p δ, Metric.ball_mem_nhds p hδ, (1 + ‖L‖) * (|α p| + 1), ?_⟩
    rintro q hq _ ⟨w, hw, rfl⟩
    have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
    have hq1 : |α q| ≤ |α p| + 1 := by
      have hdist : dist (α q) (α p) < 1 := hball (Metric.mem_ball.mp hq)
      rw [Real.dist_eq] at hdist
      linarith [abs_sub_abs_le_abs_sub (α q) (α p)]
    calc ‖ofControlInjCLM L (α q * w)‖
        ≤ (1 + ‖L‖) * |α q * w| := norm_ofControlInjCLM_le L _
      _ = (1 + ‖L‖) * (|α q| * |w|) := by rw [abs_mul]
      _ ≤ (1 + ‖L‖) * ((|α p| + 1) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hq1 hw1 (abs_nonneg w) (by positivity))
            (by linarith [norm_nonneg L])
      _ = (1 + ‖L‖) * (|α p| + 1) := by ring

private lemma intervalIntegrable_clm_comp_of {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {v : ℝ → E} {a b : ℝ} (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ T (v s)) volume a b :=
  ⟨T.integrable_comp hv.1, T.integrable_comp hv.2⟩

private lemma isAbsolutelyContinuousOn_mono_sub_of {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {a b c d : ℝ}
    (hγ : ODE.IsAbsolutelyContinuousOn γ a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ODE.IsAbsolutelyContinuousOn γ c d := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hcd_sub : Set.uIcc c d ⊆ Set.uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Set.Icc_subset_Icc hac hdb
  have hac_sub : Set.uIcc a c ⊆ Set.uIcc a b := by
    rw [uIcc_of_le hac, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right (hcd.trans hdb)
  refine ⟨v, hv.mono_set hcd_sub, fun t ht ↦ ?_⟩
  have hct_sub : Set.uIcc c t ⊆ Set.uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc hac (ht.2.trans hdb)
  rw [hrep t ⟨hac.trans ht.1, ht.2.trans hdb⟩, hrep c ⟨hac, hcd.trans hdb⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hv.mono_set hac_sub) (hv.mono_set hct_sub)]

private lemma gronwall_bound_of_truncated {m : ℕ}
    (A_clm : OFState m →L[ℝ] OFState m)
    (K : Matrix (Fin 1) (Fin m) ℝ) (L : Matrix (Fin m) (Fin 1) ℝ)
    (k_p C₁ C₀ Mg M : ℝ) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hMg : 0 ≤ Mg)
    {ρ₀ : OFState m → ℝ}
    (hρ₀_nn : ∀ p, 0 ≤ ρ₀ p) (hρ₀_le : ∀ p, ρ₀ p ≤ C₁ * ‖p‖ + C₀)
    {g : ℝ → OFState m} {a b : ℝ} (hab : a < b)
    (hg_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖g t‖ ≤ Mg)
    {γ : ℝ → OFState m}
    (hsol : ODE.IsNonautDiffInclusionSolOn
      (fun t p ↦ {v | ∃ w ∈ ofSetMap K L
        (fun q ↦ -|k_p| * (max 0 (min 1 (M + 1 - ‖q‖)) * ρ₀ q)) p,
        v = A_clm p + g t + w})
      a b γ) :
    let Kg := ‖A_clm‖ + (1 + ‖L‖) * |k_p| * C₁
    let Bg := Mg + (1 + ‖L‖) * |k_p| * C₀
    ∀ t ∈ Set.Icc a b,
      ‖γ t‖ ≤ Real.sqrt ((‖(γ a).1.1‖ ^ 2 + |(γ a).1.2| ^ 2 +
        |(γ a).2.1| ^ 2 + ‖(γ a).2.2‖ ^ 2 + 1) *
        Real.exp ((8 * Kg + 4 * Bg) * (b - a))) := by
  intro Kg Bg t ht
  obtain ⟨v, hv_int, hrep, hae_mem⟩ := hsol
  have hL1 : 0 ≤ 1 + ‖L‖ := by linarith [norm_nonneg L]
  have hKg : 0 ≤ Kg := by positivity
  have hBg : 0 ≤ Bg := by positivity
  have hae_v : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), ‖v s‖ ≤ Kg * ‖γ s‖ + Bg := by
    filter_upwards [hae_mem, hg_bdd] with s hsmem hgs
    rcases hsmem with ⟨_, ⟨w, hw, rfl⟩, hveq⟩
    rw [hveq]
    set χ : ℝ := max 0 (min 1 (M + 1 - ‖γ s‖))
    have hχ_nn : 0 ≤ χ := le_max_left _ _
    have hχ_le1 : χ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hχρ_le : χ * ρ₀ (γ s) ≤ C₁ * ‖γ s‖ + C₀ := by
      calc χ * ρ₀ (γ s) ≤ 1 * ρ₀ (γ s) := mul_le_mul_of_nonneg_right hχ_le1 (hρ₀_nn (γ s))
        _ = ρ₀ (γ s) := one_mul _
        _ ≤ C₁ * ‖γ s‖ + C₀ := hρ₀_le (γ s)
    have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
    have hinj : ‖ofControlInjCLM L (-|k_p| * (χ * ρ₀ (γ s)) * w)‖ ≤
        (1 + ‖L‖) * |k_p| * (C₁ * ‖γ s‖ + C₀) := by
      calc ‖ofControlInjCLM L (-|k_p| * (χ * ρ₀ (γ s)) * w)‖
          ≤ (1 + ‖L‖) * |-|k_p| * (χ * ρ₀ (γ s)) * w| := norm_ofControlInjCLM_le L _
        _ = (1 + ‖L‖) * (|k_p| * (χ * ρ₀ (γ s)) * |w|) := by
            rw [abs_mul, abs_mul, abs_neg, abs_abs,
              abs_of_nonneg (mul_nonneg hχ_nn (hρ₀_nn (γ s)))]
        _ ≤ (1 + ‖L‖) * (|k_p| * (C₁ * ‖γ s‖ + C₀) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hχρ_le (abs_nonneg k_p)) hw1
                (abs_nonneg w) (by positivity)) hL1
        _ = (1 + ‖L‖) * |k_p| * (C₁ * ‖γ s‖ + C₀) := by ring
    have h1 := A_clm.le_opNorm (γ s)
    calc ‖A_clm (γ s) + g s + ofControlInjCLM L (-|k_p| * (χ * ρ₀ (γ s)) * w)‖
        ≤ ‖A_clm (γ s) + g s‖ + ‖ofControlInjCLM L (-|k_p| * (χ * ρ₀ (γ s)) * w)‖ := norm_add_le _ _
      _ ≤ ‖A_clm (γ s)‖ + ‖g s‖ + ‖ofControlInjCLM L (-|k_p| * (χ * ρ₀ (γ s)) * w)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ Kg * ‖γ s‖ + Bg := by dsimp only [Kg, Bg]; nlinarith
  have hv11 := intervalIntegrable_clm_comp_of (ofEtaCLM m) hv_int
  have hv12 := intervalIntegrable_clm_comp_of (ofYCLM m) hv_int
  have hv21 := intervalIntegrable_clm_comp_of (ofYHatCLM m) hv_int
  have hv22 := intervalIntegrable_clm_comp_of (ofZCLM m) hv_int
  have hrep_proj : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (P : OFState m →L[ℝ] F) (s : ℝ), s ∈ Set.Icc a b →
      P (γ s) = P (γ a) + ∫ u in a..s, P (v u) := fun P s hs ↦ by
    have hsub : Set.uIcc a s ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])
    rw [P.intervalIntegral_comp_comm (hv_int.mono_set hsub), ← map_add, hrep s hs]
  obtain ⟨⟨w11, hw11_int, hrw11⟩, _⟩ :=
    ODE.norm_sq_sub_eq_intervalIntegral (γ := fun s ↦ ofEtaCLM m (γ s)) hab.le hv11
      fun s hs ↦ hrep_proj (ofEtaCLM m) s hs
  obtain ⟨⟨w12, hw12_int, hrw12⟩, _⟩ :=
    ODE.norm_sq_sub_eq_intervalIntegral (γ := fun s ↦ ofYCLM m (γ s)) hab.le hv12
      fun s hs ↦ hrep_proj (ofYCLM m) s hs
  obtain ⟨⟨w21, hw21_int, hrw21⟩, _⟩ :=
    ODE.norm_sq_sub_eq_intervalIntegral (γ := fun s ↦ ofYHatCLM m (γ s)) hab.le hv21
      fun s hs ↦ hrep_proj (ofYHatCLM m) s hs
  obtain ⟨⟨w22, hw22_int, hrw22⟩, _⟩ :=
    ODE.norm_sq_sub_eq_intervalIntegral (γ := fun s ↦ ofZCLM m (γ s)) hab.le hv22
      fun s hs ↦ hrep_proj (ofZCLM m) s hs
  let V : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * (‖(γ s).1.1‖ ^ 2 + ‖(γ s).1.2‖ ^ 2 + ‖(γ s).2.1‖ ^ 2 + ‖(γ s).2.2‖ ^ 2 + 1)
  have hV_ac : ODE.IsAbsolutelyContinuousOn V a b := by
    refine ⟨fun s ↦ (w11 s + w12 s) + (w21 s + w22 s),
      (hw11_int.add hw12_int).add (hw21_int.add hw22_int), fun s hs ↦ ?_⟩
    have hsub : Set.uIcc a s ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])
    rw [intervalIntegral.integral_add ((hw11_int.add hw12_int).mono_set hsub)
        ((hw21_int.add hw22_int).mono_set hsub),
      intervalIntegral.integral_add (hw11_int.mono_set hsub) (hw12_int.mono_set hsub),
      intervalIntegral.integral_add (hw21_int.mono_set hsub) (hw22_int.mono_set hsub)]
    dsimp only [V, ofEtaCLM, ofYCLM, ofYHatCLM, ofZCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hrw11 hrw12 hrw21 hrw22 ⊢
    linarith [hrw11 s hs, hrw12 s hs, hrw21 s hs, hrw22 s hs]
  have hae11 :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (γ := fun s ↦ ofEtaCLM m (γ s)) hab.le hv11
      fun s hs ↦ hrep_proj (ofEtaCLM m) s hs
  have hae12 :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (γ := fun s ↦ ofYCLM m (γ s)) hab.le hv12
      fun s hs ↦ hrep_proj (ofYCLM m) s hs
  have hae21 :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (γ := fun s ↦ ofYHatCLM m (γ s)) hab.le hv21
      fun s hs ↦ hrep_proj (ofYHatCLM m) s hs
  have hae22 :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (γ := fun s ↦ ofZCLM m (γ s)) hab.le hv22
      fun s hs ↦ hrep_proj (ofZCLM m) s hs
  have hV_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      deriv V s ≤ (8 * Kg + 4 * Bg) * V s := by
    filter_upwards [hae11, hae12, hae21, hae22, hae_v] with s hd11 hd12 hd21 hd22 hvs
    dsimp only [ofEtaCLM, ofYCLM, ofYHatCLM, ofZCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hd11 hd12 hd21 hd22
    have hsq11 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖(γ r).1.1‖ ^ 2)
        (inner ℝ (γ s).1.1 (v s).1.1) s := by
      convert (hd11.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1; ring
    have hsq12 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖(γ r).1.2‖ ^ 2)
        (inner ℝ (γ s).1.2 (v s).1.2) s := by
      convert ((hd12.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1
      · ext r; simp [Real.norm_eq_abs, sq_abs]
      · simp [mul_comm]; ring
    have hsq21 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖(γ r).2.1‖ ^ 2)
        (inner ℝ (γ s).2.1 (v s).2.1) s := by
      convert ((hd21.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1
      · ext r; simp [Real.norm_eq_abs, sq_abs]
      · simp [mul_comm]; ring
    have hsq22 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖(γ r).2.2‖ ^ 2)
        (inner ℝ (γ s).2.2 (v s).2.2) s := by
      convert (hd22.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1; ring
    have hdV : HasDerivAt V
        ((inner ℝ (γ s).1.1 (v s).1.1 + inner ℝ (γ s).1.2 (v s).1.2) +
         (inner ℝ (γ s).2.1 (v s).2.1 + inner ℝ (γ s).2.2 (v s).2.2)) s := by
      convert ((hsq11.fun_add hsq12).fun_add (hsq21.fun_add hsq22)).add_const (1 / 2 : ℝ) using 1
      ext r; dsimp only [V]; ring
    rw [hdV.deriv]
    have hn11 : ‖(γ s).1.1‖ ≤ ‖γ s‖ := (le_max_left _ _).trans (le_max_left _ _)
    have hn12 : ‖(γ s).1.2‖ ≤ ‖γ s‖ := (le_max_right _ _).trans (le_max_left _ _)
    have hn21 : ‖(γ s).2.1‖ ≤ ‖γ s‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hn22 : ‖(γ s).2.2‖ ≤ ‖γ s‖ := (le_max_right _ _).trans (le_max_right _ _)
    have hv11' : ‖(v s).1.1‖ ≤ ‖v s‖ := (le_max_left _ _).trans (le_max_left _ _)
    have hv12' : ‖(v s).1.2‖ ≤ ‖v s‖ := (le_max_right _ _).trans (le_max_left _ _)
    have hv21' : ‖(v s).2.1‖ ≤ ‖v s‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hv22' : ‖(v s).2.2‖ ≤ ‖v s‖ := (le_max_right _ _).trans (le_max_right _ _)
    have hp11 := (real_inner_le_norm (γ s).1.1 (v s).1.1).trans
      (mul_le_mul hn11 hv11' (norm_nonneg _) (norm_nonneg _))
    have hp12 := (real_inner_le_norm (γ s).1.2 (v s).1.2).trans
      (mul_le_mul hn12 hv12' (norm_nonneg _) (norm_nonneg _))
    have hp21 := (real_inner_le_norm (γ s).2.1 (v s).2.1).trans
      (mul_le_mul hn21 hv21' (norm_nonneg _) (norm_nonneg _))
    have hp22 := (real_inner_le_norm (γ s).2.2 (v s).2.2).trans
      (mul_le_mul hn22 hv22' (norm_nonneg _) (norm_nonneg _))
    have hnorm_sq : ‖γ s‖ ^ 2 ≤ 2 * V s - 1 := by
      dsimp only [V]
      have hmax1 : ‖(γ s).1‖ ^ 2 ≤ ‖(γ s).1.1‖ ^ 2 + ‖(γ s).1.2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖(γ s).1.1‖ ‖(γ s).1.2‖ with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ s).1.1‖]
        · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ s).1.2‖]
      have hmax2 : ‖(γ s).2‖ ^ 2 ≤ ‖(γ s).2.1‖ ^ 2 + ‖(γ s).2.2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖(γ s).2.1‖ ‖(γ s).2.2‖ with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ s).2.1‖]
        · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ s).2.2‖]
      have hmax : ‖γ s‖ ^ 2 ≤ ‖(γ s).1‖ ^ 2 + ‖(γ s).2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖(γ s).1‖ ‖(γ s).2‖ with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ s).1‖]
        · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ s).2‖]
      linarith
    have htwo_norm : 2 * ‖γ s‖ ≤ 2 * V s := by nlinarith [sq_nonneg (‖γ s‖ - 1)]
    calc (inner ℝ (γ s).1.1 (v s).1.1 + inner ℝ (γ s).1.2 (v s).1.2) +
            (inner ℝ (γ s).2.1 (v s).2.1 + inner ℝ (γ s).2.2 (v s).2.2)
        ≤ 4 * ‖γ s‖ * ‖v s‖ := by linarith
      _ ≤ 4 * ‖γ s‖ * (Kg * ‖γ s‖ + Bg) := mul_le_mul_of_nonneg_left hvs (by positivity)
      _ = Kg * (4 * ‖γ s‖ ^ 2) + Bg * (4 * ‖γ s‖) := by ring
      _ ≤ Kg * (4 * (2 * V s)) + Bg * (4 * V s) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) hKg)
            (mul_le_mul_of_nonneg_left (by linarith) hBg)
      _ = (8 * Kg + 4 * Bg) * V s := by ring
  have hVt : V t ≤ V a * Real.exp ((8 * Kg + 4 * Bg) * (t - a)) := by
    rcases ht.1.eq_or_lt with rfl | hat
    · simp
    · have hsub_icc : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
      have hle := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le
        (ρ := -(8 * Kg + 4 * Bg)) hat.le
        (isAbsolutelyContinuousOn_mono_sub_of hV_ac le_rfl hat.le ht.2)
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hV_deriv] with s hs
            linarith)
      simpa only [neg_neg] using hle
  have hexp_le : Real.exp ((8 * Kg + 4 * Bg) * (t - a)) ≤
      Real.exp ((8 * Kg + 4 * Bg) * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))
  have hVa_nn : 0 ≤ V a := by dsimp only [V]; positivity
  have hVt_bound : 2 * V t ≤
      (‖(γ a).1.1‖ ^ 2 + |(γ a).1.2| ^ 2 + |(γ a).2.1| ^ 2 + ‖(γ a).2.2‖ ^ 2 + 1) *
      Real.exp ((8 * Kg + 4 * Bg) * (b - a)) := by
    have h2Va : 2 * V a =
        ‖(γ a).1.1‖ ^ 2 + |(γ a).1.2| ^ 2 + |(γ a).2.1| ^ 2 + ‖(γ a).2.2‖ ^ 2 + 1 := by
      dsimp only [V, Real.norm_eq_abs]; ring
    calc 2 * V t ≤ 2 * (V a * Real.exp ((8 * Kg + 4 * Bg) * (t - a))) := by linarith
      _ ≤ 2 * (V a * Real.exp ((8 * Kg + 4 * Bg) * (b - a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hVa_nn) (by norm_num)
      _ = _ := by rw [← h2Va]; ring
  have hnorm_le_2V : ‖γ t‖ ^ 2 ≤ 2 * V t := by
    dsimp only [V]
    have hmax1 : ‖(γ t).1‖ ^ 2 ≤ ‖(γ t).1.1‖ ^ 2 + ‖(γ t).1.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖(γ t).1.1‖ ‖(γ t).1.2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ t).1.1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ t).1.2‖]
    have hmax2 : ‖(γ t).2‖ ^ 2 ≤ ‖(γ t).2.1‖ ^ 2 + ‖(γ t).2.2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖(γ t).2.1‖ ‖(γ t).2.2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ t).2.1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ t).2.2‖]
    have hmax : ‖γ t‖ ^ 2 ≤ ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖(γ t).1‖ ‖(γ t).2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ t).1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ t).2‖]
    linarith
  exact Real.le_sqrt_of_sq_le (hnorm_le_2V.trans hVt_bound)

private lemma exists_of_solFrom_affine {m : ℕ}
    (A_clm : OFState m →L[ℝ] OFState m)
    (K : Matrix (Fin 1) (Fin m) ℝ) (L : Matrix (Fin m) (Fin 1) ℝ)
    (k_p C₁ C₀ Mg : ℝ) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hMg : 0 ≤ Mg)
    {ρ₀ : OFState m → ℝ} (hρ₀_cont : Continuous ρ₀)
    (hρ₀_nn : ∀ p, 0 ≤ ρ₀ p) (hρ₀_le : ∀ p, ρ₀ p ≤ C₁ * ‖p‖ + C₀)
    {t₀ : ℝ} {g : ℝ → OFState m}
    (hg_meas : ∀ T > t₀, AEStronglyMeasurable g (volume.restrict (Set.Icc t₀ T)))
    (hg_bdd : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ‖g t‖ ≤ Mg)
    (p₀ : OFState m) :
    ∃ γ : ℝ → OFState m, γ t₀ = p₀ ∧
      ODE.IsNonautDiffInclusionSolFrom
        (fun t p ↦ {v | ∃ w ∈ ofSetMap K L (fun q ↦ -|k_p| * ρ₀ q) p,
          v = A_clm p + g t + w})
        t₀ γ := by
  classical
  let F₀ : ℝ → OFState m → Set (OFState m) :=
    fun t p ↦ {v | ∃ w ∈ ofSetMap K L (fun q ↦ -|k_p| * ρ₀ q) p, v = A_clm p + g t + w}
  have hex_on : ∀ {a b : ℝ} (hab : a < b),
      AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) →
      (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖g t‖ ≤ Mg) →
      ∀ x₀ : OFState m, ∃ γ : ℝ → OFState m, γ a = x₀ ∧
        ODE.IsNonautDiffInclusionSolOn F₀ a b γ := by
    intro a b hab hg_m hg_b x₀
    let Kg : ℝ := ‖A_clm‖ + (1 + ‖L‖) * |k_p| * C₁
    let Bg : ℝ := Mg + (1 + ‖L‖) * |k_p| * C₀
    let M : ℝ := Real.sqrt ((‖x₀.1.1‖ ^ 2 + |x₀.1.2| ^ 2 + |x₀.2.1| ^ 2 + ‖x₀.2.2‖ ^ 2 + 1) *
      Real.exp ((8 * Kg + 4 * Bg) * (b - a)))
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    let α_M : OFState m → ℝ := fun q ↦ -|k_p| * (max 0 (min 1 (M + 1 - ‖q‖)) * ρ₀ q)
    have hα_cont : Continuous α_M := by fun_prop
    have hK_march : ODE.IsMarchaudMap (ofSetMap K L α_M) := isMarchaudMap_ofSetMap K L hα_cont
    let R : ℝ := (1 + ‖L‖) * (|k_p| * (C₁ * (M + 1) + C₀))
    have hL1 : 0 ≤ 1 + ‖L‖ := by linarith [norm_nonneg L]
    have hR : 0 ≤ R := by positivity
    have hK_bdd : ∀ p, ∀ v ∈ ofSetMap K L α_M p, ‖v‖ ≤ R := by
      rintro p _ ⟨w, hw, rfl⟩
      set χ : ℝ := max 0 (min 1 (M + 1 - ‖p‖))
      have hχ_nn : 0 ≤ χ := le_max_left _ _
      have hχ_le1 : χ ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hχρ_le : χ * ρ₀ p ≤ C₁ * (M + 1) + C₀ := by
        rcases le_total ‖p‖ (M + 1) with hp | hp
        · calc χ * ρ₀ p ≤ 1 * ρ₀ p := mul_le_mul_of_nonneg_right hχ_le1 (hρ₀_nn p)
            _ = ρ₀ p := one_mul _
            _ ≤ C₁ * ‖p‖ + C₀ := hρ₀_le p
            _ ≤ C₁ * (M + 1) + C₀ := by gcongr
        · have hχ0 : χ = 0 := max_eq_left (le_trans (min_le_right _ _) (by linarith))
          rw [hχ0, zero_mul]; positivity
      have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
      calc ‖ofControlInjCLM L (α_M p * w)‖
          ≤ (1 + ‖L‖) * |α_M p * w| := norm_ofControlInjCLM_le L _
        _ = (1 + ‖L‖) * (|k_p| * (χ * ρ₀ p) * |w|) := by
            dsimp only [α_M]
            rw [abs_mul, abs_mul, abs_neg, abs_abs,
              abs_of_nonneg (mul_nonneg hχ_nn (hρ₀_nn p))]
        _ ≤ (1 + ‖L‖) * (|k_p| * (C₁ * (M + 1) + C₀) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hχρ_le (abs_nonneg k_p)) hw1
                (abs_nonneg w) (by positivity)) hL1
        _ = R := by dsimp only [R]; ring
    obtain ⟨γ, hγa, hsol⟩ := ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud
      A_clm hK_march hR hK_bdd hab hg_m hMg hg_b x₀
    have hgr : ∀ t ∈ Set.Icc a b, ‖γ t‖ ≤ M := by
      have h := gronwall_bound_of_truncated A_clm K L k_p C₁ C₀ Mg M
        hC₁ hC₀ hMg hρ₀_nn hρ₀_le hab hg_b hsol
      simpa only [hγa] using h
    refine ⟨γ, hγa, ?_⟩
    obtain ⟨v, hv_int, hrep, hae⟩ := hsol
    refine ⟨v, hv_int, hrep, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    rcases ht with ⟨w, hw, hveq⟩
    have hχ1 : max 0 (min 1 (M + 1 - ‖γ t‖)) = 1 := by
      have h1 : 1 ≤ M + 1 - ‖γ t‖ := by linarith [hgr t htmem]
      rw [min_eq_left h1, max_eq_right zero_le_one]
    rcases hw with ⟨u, hu, rfl⟩
    refine ⟨ofControlInjCLM L ((-|k_p| * ρ₀ (γ t)) * u), ⟨u, hu, rfl⟩, ?_⟩
    rw [hveq]; congr 2; dsimp only [α_M]; rw [hχ1, one_mul]
  have hex_unit : ∀ (k : ℕ) (x : OFState m),
      ∃ σ : ℝ → OFState m,
        σ (t₀ + k) = x ∧ ODE.IsNonautDiffInclusionSolOn F₀ (t₀ + k) (t₀ + (k + 1 : ℕ)) σ := by
    intro k x
    have hT : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    have hab : t₀ + k < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    have hsub : Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ⊆ Set.Icc t₀ (t₀ + (k + 1 : ℕ)) :=
      Set.Icc_subset_Icc_left (by linarith)
    exact hex_on hab ((hg_meas _ hT).mono_measure (Measure.restrict_mono hsub le_rfl))
      (ae_restrict_of_ae_restrict_of_subset hsub (hg_bdd _ hT)) x
  let step : ℕ → (OFState m × (ℝ → OFState m)) :=
    Nat.rec (p₀, (hex_unit 0 p₀).choose) fun k p ↦
      let yNext := p.2 (t₀ + (k + 1 : ℕ))
      (yNext, (hex_unit (k + 1) yNext).choose)
  let σ (k : ℕ) : ℝ → OFState m := (step k).2
  have hσ_sol (k : ℕ) : ODE.IsNonautDiffInclusionSolOn F₀ (t₀ + k) (t₀ + (k + 1 : ℕ)) (σ k) := by
    cases k with
    | zero => exact (hex_unit 0 p₀).choose_spec.2
    | succ k => exact (hex_unit (k + 1) _).choose_spec.2
  have hσ_init_zero : σ 0 t₀ = p₀ := by
    change (hex_unit 0 p₀).choose t₀ = p₀
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 p₀).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) (t₀ + (k + 1 : ℕ)) = σ k (t₀ + (k + 1 : ℕ)) :=
    (hex_unit (k + 1) ((step k).2 (t₀ + (k + 1 : ℕ)))).choose_spec.1
  let γ : ℝ → OFState m := fun t ↦ if t ≤ t₀ then p₀ else σ ⌊t - t₀⌋₊ t
  have hγ_t₀ : γ t₀ = p₀ := ite_eq_left le_rfl
  have hγ_nat : ∀ k : ℕ, γ (t₀ + (k + 1 : ℕ)) = σ (k + 1) (t₀ + (k + 1 : ℕ)) := fun k ↦ by
    have hgt : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hγ_on_cell : ∀ (k : ℕ) {t : ℝ},
      t ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) → γ t = σ k t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with
      | zero => simp [γ, hσ_init_zero]
      | succ k => exact hγ_nat k
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hγ_nat k, hσ_match k]
      · have hfl : ⌊t - t₀⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγ_N : ∀ N : ℕ, 0 < N → ODE.IsNonautDiffInclusionSolOn F₀ t₀ (t₀ + N) γ := by
    intro N hN
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih =>
      cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := hσ_sol 0
        simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at hv hrep hae ⊢
        refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
        · rw [hγ_on_cell 0 (by simpa using ht), hγ_t₀, ← hσ_init_zero]; exact hrep t ht
        · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
          rwa [hγ_on_cell 0 (by simpa using htmem)]
      | succ N =>
        have hprev := ih (Nat.succ_pos N)
        have hnext :
            ODE.IsNonautDiffInclusionSolOn F₀ (t₀ + (N + 1 : ℕ)) (t₀ + (N + 2 : ℕ)) γ := by
          obtain ⟨v, hv, hrep, hae⟩ := hσ_sol (N + 1)
          refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
          · rw [hγ_on_cell (N + 1) ht,
              hγ_on_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]
            exact hrep t ht
          · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
            rwa [hγ_on_cell (N + 1) htmem]
        simpa only [ite_self] using hprev.concat (by linarith) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > t₀, ODE.IsNonautDiffInclusionSolOn F₀ t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith
    exact (hγ_N N hNpos).mono le_rfl hT.le (by linarith)
  have hcont : ContinuousOn γ (Set.Ici t₀) := fun t ht ↦ by
    obtain ⟨v, hv, hrep, _⟩ := hsol_all (t + 1) (by linarith [mem_Ici.mp ht])
    have hle : t₀ ≤ t + 1 := by linarith [mem_Ici.mp ht]
    have hv_on : IntegrableOn v (Set.uIcc t₀ (t + 1)) volume := by
      rw [uIcc_of_le hle]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hv
    have hprim := intervalIntegral.continuousOn_primitive_interval hv_on
    rw [uIcc_of_le hle] at hprim
    have hseg : ContinuousOn γ (Set.Icc t₀ (t + 1)) :=
      (continuousOn_const.add hprim).congr fun s hs ↦ hrep s hs
    exact (hseg t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  exact ⟨γ, hγ_t₀, ⟨hcont, hsol_all⟩⟩

private noncomputable def ofLinearDriftCLM {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ ε : ℝ) : OFState m →L[ℝ] OFState m :=
  let ηL := ofEtaCLM m
  let yL := ofYCLM m
  let yHatL := ofYHatCLM m
  let ηHatL := ofEtaHatCLM L
  let lL : OFState m →L[ℝ] ℝ := (yHatL - yL).smulRight (1 / ε)
  let dy_unc : OFState m →L[ℝ] ℝ :=
    ofEuclidScalarCLM.comp ((matCLM ΔA₁).comp ηL) + yL.smulRight ΔB₁
  (((matCLM A₀).comp ηL + (matCLM B₀).comp (ofScalarToEuclidCLM.comp yL)).prod
    (ofEuclidScalarCLM.comp ((matCLM (Abar₁ + ΔA₁)).comp ηL) + yL.smulRight (Bbar₁ + ΔB₁))).prod
  (((ofEuclidScalarCLM.comp ((matCLM Abar₁).comp ηHatL) + yL.smulRight Bbar₁ - lL)).prod
    ((matCLM (A₀ - L * Abar₁)).comp ηHatL +
      (matCLM (B₀ - Bbar₁ • L)).comp (ofScalarToEuclidCLM.comp yL) -
      (matCLM L).comp (ofScalarToEuclidCLM.comp dy_unc)))

private noncomputable def ofSubLinearDriftCLM {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ ε : ℝ) : OFState m →L[ℝ] OFState m :=
  let ηL := ofEtaCLM m
  let yL := ofYCLM m
  let yHatL := ofYHatCLM m
  let ηHatL := ofEtaHatCLM L
  let lL : OFState m →L[ℝ] ℝ := (yHatL - yL).smulRight (1 / ε)
  (((matCLM A₀).comp ηL + (matCLM B₀).comp (ofScalarToEuclidCLM.comp yL)).prod
    (ofEuclidScalarCLM.comp ((matCLM (Abar₁ + ΔA₁)).comp ηL) + yL.smulRight (Bbar₁ + ΔB₁))).prod
  (((ofEuclidScalarCLM.comp ((matCLM Abar₁).comp ηHatL) + yL.smulRight Bbar₁ - lL)).prod
    ((matCLM (A₀ - L * Abar₁)).comp ηHatL +
      (matCLM (B₀ - Bbar₁ • L)).comp (ofScalarToEuclidCLM.comp yL) +
      (matCLM L).comp (ofScalarToEuclidCLM.comp lL)))

private lemma canonicalModulation_linear_growth {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ : ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (L : Matrix (Fin m) (Fin 1) ℝ)
    {k_p c ε : ℝ} (hc : 0 ≤ c) :
    ∃ C₁ ≥ 0, ∀ p : OFState m,
      0 ≤ canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c 0
            (p.2.2 + matCLM L (scalarToEuclid p.1.2)) p.1.2 (auxFilterVar ε p.2.1 p.1.2) ∧
      canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c 0
        (p.2.2 + matCLM L (scalarToEuclid p.1.2)) p.1.2 (auxFilterVar ε p.2.1 p.1.2) ≤
        C₁ * ‖p‖ + c := by
  let ηHatL := ofEtaHatCLM L
  let yL := ofYCLM m
  let lL : OFState m →L[ℝ] ℝ := (ofYHatCLM m - ofYCLM m).smulRight (1 / ε)
  let C₁ : ℝ :=
    ((‖Abar₁‖ + ‖K * A₀‖) * ‖ηHatL‖ + (|Bbar₁| + ‖K * B₀‖) * ‖yL‖ + ‖lL‖) / |k_p|
  refine ⟨C₁, by positivity, fun p ↦ ⟨?_, ?_⟩⟩
  · rw [canonicalOutputFeedbackModulation_apply]; positivity
  rw [canonicalOutputFeedbackModulation_apply]
  have hηHat : ‖p.2.2 + matCLM L (scalarToEuclid p.1.2)‖ ≤ ‖ηHatL‖ * ‖p‖ := by
    simpa [ηHatL, ofEtaHatCLM, ofZCLM, ofYCLM, ofScalarToEuclidCLM_apply] using ηHatL.le_opNorm p
  have hy : |p.1.2| ≤ ‖yL‖ * ‖p‖ := by
    have h := yL.le_opNorm p
    have heq : yL p = p.1.2 := rfl
    rwa [heq, Real.norm_eq_abs] at h
  have hl : |auxFilterVar ε p.2.1 p.1.2| ≤ ‖lL‖ * ‖p‖ := by
    have h := lL.le_opNorm p
    have heq : lL p = auxFilterVar ε p.2.1 p.1.2 := by
      simp [lL, ofYHatCLM, ofYCLM, auxFilterVar_apply, div_eq_mul_inv]
    rwa [heq, Real.norm_eq_abs] at h
  have hnum :
      ‖Abar₁‖ * ‖p.2.2 + matCLM L (scalarToEuclid p.1.2)‖ + |Bbar₁| * |p.1.2| +
      ‖K * A₀‖ * ‖p.2.2 + matCLM L (scalarToEuclid p.1.2)‖ + ‖K * B₀‖ * |p.1.2| +
      |auxFilterVar ε p.2.1 p.1.2| ≤
      ((‖Abar₁‖ + ‖K * A₀‖) * ‖ηHatL‖ + (|Bbar₁| + ‖K * B₀‖) * ‖yL‖ + ‖lL‖) * ‖p‖ := by
    have h1 := mul_le_mul_of_nonneg_left hηHat (by positivity : 0 ≤ ‖Abar₁‖ + ‖K * A₀‖)
    have h2 := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ |Bbar₁| + ‖K * B₀‖)
    linarith
  have hdiv :
      (‖Abar₁‖ * ‖p.2.2 + matCLM L (scalarToEuclid p.1.2)‖ + |Bbar₁| * |p.1.2| +
        ‖K * A₀‖ * ‖p.2.2 + matCLM L (scalarToEuclid p.1.2)‖ + ‖K * B₀‖ * |p.1.2| +
        |auxFilterVar ε p.2.1 p.1.2|) / |k_p| ≤ C₁ * ‖p‖ := by
    dsimp only [C₁]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum (abs_nonneg k_p)
  linarith

/-- Global Filippov trajectory existence for the closed-loop multi-observer output-feedback
system from any initial state `(η₀, y₀, yHat₀, Z₀)` under canonical modulation when `k_p ≠ 0` and
`0 < ε`. -/
theorem exists_isOutputFeedbackFilippovSol {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ c ε t₀ : ℝ)
    (hk_p : k_p ≠ 0) (hc : 0 ≤ c) (_hε : 0 < ε)
    {d : ℝ → ℝ}
    (hd_meas : ∀ T > t₀, AEStronglyMeasurable d (volume.restrict (Set.Icc t₀ T)))
    (hd_bdd : IsUniformlyBoundedFrom t₀ d)
    (η₀ : EuclideanSpace ℝ (Fin m)) (y₀ yHat₀ : ℝ) (Z₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)),
      η t₀ = η₀ ∧ y t₀ = y₀ ∧ yHat t₀ = yHat₀ ∧ Z t₀ = Z₀ ∧
      IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
        (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
        yHat y η Z ηHat := by
  obtain ⟨Md, hMd, hd_le⟩ := (isUniformlyBoundedFrom_iff t₀ d).mp hd_bdd
  obtain ⟨C₁, hC₁, hmod_growth⟩ :=
    canonicalModulation_linear_growth (ε := ε) A₀ B₀ Abar₁ Bbar₁ K L hc
  let ρ₀ : OFState m → ℝ := fun p ↦
    canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c 0
      (p.2.2 + matCLM L (scalarToEuclid p.1.2)) p.1.2 (auxFilterVar ε p.2.1 p.1.2)
  have hρ₀_cont : Continuous ρ₀ := by
    have hc_base := continuous_canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c
    have hc_arg : Continuous (fun p : OFState m ↦
        ((0 : ℝ), ofEtaHatCLM L p, p.1.2, (p.2.1 - p.1.2) / ε)) := by fun_prop
    exact (hc_base.comp hc_arg).congr fun p ↦ by
      simp [ρ₀, ofEtaHatCLM, ofZCLM, ofYCLM, auxFilterVar_apply]
  let distInj : ℝ →L[ℝ] OFState m :=
    (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)).prod
      (ContinuousLinearMap.prod 0 (-(matCLM L).comp ofScalarToEuclidCLM))
  let g : ℝ → OFState m := fun t ↦ distInj (k_p * d t)
  have hg_meas : ∀ T > t₀, AEStronglyMeasurable g (volume.restrict (Set.Icc t₀ T)) :=
    fun T hT ↦ distInj.continuous.comp_aestronglyMeasurable ((hd_meas T hT).const_mul k_p)
  let Mg : ℝ := ‖distInj‖ * (|k_p| * Md)
  have hg_bdd : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ‖g t‖ ≤ Mg := fun T _ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    calc ‖distInj (k_p * d t)‖ ≤ ‖distInj‖ * ‖k_p * d t‖ := distInj.le_opNorm _
      _ = ‖distInj‖ * (|k_p| * |d t|) := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ‖distInj‖ * (|k_p| * Md) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hd_le t ht.1) (abs_nonneg k_p)) (norm_nonneg _)
  obtain ⟨γ, hγ₀, hsol⟩ := exists_of_solFrom_affine
    (ofLinearDriftCLM A₀ B₀ Abar₁ Bbar₁ L ΔA₁ ΔB₁ ε) K L k_p C₁ c Mg
    hC₁ hc (by positivity) hρ₀_cont (fun p ↦ (hmod_growth p).1) (fun p ↦ (hmod_growth p).2)
    hg_meas hg_bdd ((η₀, y₀), (yHat₀, Z₀))
  let η := fun t ↦ (γ t).1.1
  let y := fun t ↦ (γ t).1.2
  let yHat := fun t ↦ (γ t).2.1
  let Z := fun t ↦ (γ t).2.2
  let ηHat := fun t ↦ Z t + matCLM L (scalarToEuclid (y t))
  refine ⟨yHat, y, η, Z, ηHat,
    congrArg (fun p : OFState m ↦ p.1.1) hγ₀,
    congrArg (fun p : OFState m ↦ p.1.2) hγ₀,
    congrArg (fun p : OFState m ↦ p.2.1) hγ₀,
    congrArg (fun p : OFState m ↦ p.2.2) hγ₀,
    ⟨fun _ _ ↦ rfl, ?_⟩⟩
  refine ⟨by simpa only [η, y, yHat, Z, Prod.mk.eta] using hsol.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv_int, hrep, hae⟩ := hsol.2 T hT
  refine ⟨v, hv_int, fun t ht ↦ by simpa only [η, y, yHat, Z, Prod.mk.eta] using hrep t ht, ?_⟩
  filter_upwards [hae] with t ht
  rcases ht with ⟨_, ⟨w, hw, rfl⟩, hveq⟩
  rw [ofSlidingCLM_apply] at hw
  refine ⟨-ODE.scalarSgn k_p * ρ₀ (γ t) * w,
    mem_stateFeedbackSetValuedControl_iff.mpr ⟨w, hw, by
      simp only [ρ₀, y, yHat, Z, canonicalOutputFeedbackModulation_apply]⟩, ?_⟩
  have hkp_u : k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w) = -|k_p| * ρ₀ (γ t) * w := by
    calc k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w)
        = -(k_p * ODE.scalarSgn k_p) * ρ₀ (γ t) * w := by ring
      _ = -|k_p| * ρ₀ (γ t) * w := by rw [ODE.mul_scalarSgn_eq_abs]
  have hkp_δ : k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w +
        lumpedUncertainty k_p ΔA₁ ΔB₁ d (γ t).1.1 (γ t).1.2 t) =
      -|k_p| * ρ₀ (γ t) * w + k_p * d t +
        ((matCLM ΔA₁ (γ t).1.1) 0 + ΔB₁ * (γ t).1.2) := by
    rw [mul_add, hkp_u, lumpedUncertainty_apply, mul_add, mul_div_cancel₀ _ hk_p]; ring
  rw [hveq]
  dsimp only [η, y, yHat, Z]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [ofLinearDriftCLM, ofEtaCLM, ofYCLM, g, distInj]
  · simp only [Prod.fst_add, Prod.snd_add, ofLinearDriftCLM, ofEtaCLM, ofYCLM, ofEuclidScalarCLM,
      g, distInj, ofControlInjCLM_apply, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_id',
      PiLp.proj_apply, smul_eq_mul, id_eq]
    linear_combination -hkp_u
  · simp only [Prod.snd_add, Prod.fst_add, ofLinearDriftCLM, ofYCLM, ofYHatCLM, ofEtaHatCLM,
      ofZCLM, ofEuclidScalarCLM, ofScalarToEuclidCLM_apply, g, distInj, ofControlInjCLM_apply,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_id', zero_apply, PiLp.proj_apply]
    rw [hkp_u]; ring
  · simp only [Prod.snd_add, ofLinearDriftCLM, ofEtaCLM, ofYCLM, ofEtaHatCLM, ofZCLM,
      ofEuclidScalarCLM, ofScalarToEuclidCLM_apply, g, distInj, ofControlInjCLM_apply,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul]
    rw [hkp_δ]
    simp only [scalarToEuclid_add, map_add, mul_comm ((γ t).1.2) ΔB₁]
    abel

/-- Global Filippov trajectory existence for the closed-loop output-feedback system when the
substituted reduced-order state observer is used, assuming `k_p ≠ 0` and `0 < ε`. -/
theorem exists_isSubstitutedOutputFeedbackFilippovSol {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (Abar₁ : Matrix (Fin 1) (Fin m) ℝ) (Bbar₁ k_p : ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (ΔA₁ : Matrix (Fin 1) (Fin m) ℝ) (ΔB₁ c ε t₀ : ℝ)
    (_hk_p : k_p ≠ 0) (hc : 0 ≤ c) (_hε : 0 < ε)
    {d : ℝ → ℝ}
    (hd_meas : ∀ T > t₀, AEStronglyMeasurable d (volume.restrict (Set.Icc t₀ T)))
    (hd_bdd : IsUniformlyBoundedFrom t₀ d)
    (η₀ : EuclideanSpace ℝ (Fin m)) (y₀ yHat₀ : ℝ) (Z₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ (yHat y : ℝ → ℝ) (η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)),
      η t₀ = η₀ ∧ y t₀ = y₀ ∧ yHat t₀ = yHat₀ ∧ Z t₀ = Z₀ ∧
      IsSubstitutedOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
        (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
        yHat y η Z ηHat := by
  obtain ⟨Md, hMd, hd_le⟩ := (isUniformlyBoundedFrom_iff t₀ d).mp hd_bdd
  obtain ⟨C₁, hC₁, hmod_growth⟩ :=
    canonicalModulation_linear_growth (ε := ε) A₀ B₀ Abar₁ Bbar₁ K L hc
  let ρ₀ : OFState m → ℝ := fun p ↦
    canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c 0
      (p.2.2 + matCLM L (scalarToEuclid p.1.2)) p.1.2 (auxFilterVar ε p.2.1 p.1.2)
  have hρ₀_cont : Continuous ρ₀ := by
    have hc_base := continuous_canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c
    have hc_arg : Continuous (fun p : OFState m ↦
        ((0 : ℝ), ofEtaHatCLM L p, p.1.2, (p.2.1 - p.1.2) / ε)) := by fun_prop
    exact (hc_base.comp hc_arg).congr fun p ↦ by
      simp [ρ₀, ofEtaHatCLM, ofZCLM, ofYCLM, auxFilterVar_apply]
  let distInj : ℝ →L[ℝ] OFState m :=
    (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)).prod 0
  let g : ℝ → OFState m := fun t ↦ distInj (k_p * d t)
  have hg_meas : ∀ T > t₀, AEStronglyMeasurable g (volume.restrict (Set.Icc t₀ T)) :=
    fun T hT ↦ distInj.continuous.comp_aestronglyMeasurable ((hd_meas T hT).const_mul k_p)
  let Mg : ℝ := ‖distInj‖ * (|k_p| * Md)
  have hg_bdd : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), ‖g t‖ ≤ Mg := fun T _ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    calc ‖distInj (k_p * d t)‖ ≤ ‖distInj‖ * ‖k_p * d t‖ := distInj.le_opNorm _
      _ = ‖distInj‖ * (|k_p| * |d t|) := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ‖distInj‖ * (|k_p| * Md) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hd_le t ht.1) (abs_nonneg k_p)) (norm_nonneg _)
  obtain ⟨γ, hγ₀, hsol⟩ := exists_of_solFrom_affine
    (ofSubLinearDriftCLM A₀ B₀ Abar₁ Bbar₁ L ΔA₁ ΔB₁ ε) K L k_p C₁ c Mg
    hC₁ hc (by positivity) hρ₀_cont (fun p ↦ (hmod_growth p).1) (fun p ↦ (hmod_growth p).2)
    hg_meas hg_bdd ((η₀, y₀), (yHat₀, Z₀))
  let η := fun t ↦ (γ t).1.1
  let y := fun t ↦ (γ t).1.2
  let yHat := fun t ↦ (γ t).2.1
  let Z := fun t ↦ (γ t).2.2
  let ηHat := fun t ↦ Z t + matCLM L (scalarToEuclid (y t))
  refine ⟨yHat, y, η, Z, ηHat,
    congrArg (fun p : OFState m ↦ p.1.1) hγ₀,
    congrArg (fun p : OFState m ↦ p.1.2) hγ₀,
    congrArg (fun p : OFState m ↦ p.2.1) hγ₀,
    congrArg (fun p : OFState m ↦ p.2.2) hγ₀,
    ⟨fun _ _ ↦ rfl, ?_⟩⟩
  refine ⟨by simpa only [η, y, yHat, Z, Prod.mk.eta] using hsol.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hv_int, hrep, hae⟩ := hsol.2 T hT
  refine ⟨v, hv_int, fun t ht ↦ by simpa only [η, y, yHat, Z, Prod.mk.eta] using hrep t ht, ?_⟩
  filter_upwards [hae] with t ht
  rcases ht with ⟨_, ⟨w, hw, rfl⟩, hveq⟩
  rw [ofSlidingCLM_apply] at hw
  refine ⟨-ODE.scalarSgn k_p * ρ₀ (γ t) * w,
    mem_stateFeedbackSetValuedControl_iff.mpr ⟨w, hw, by
      simp only [ρ₀, y, yHat, Z, canonicalOutputFeedbackModulation_apply]⟩, ?_⟩
  have hkp_u : k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w) = -|k_p| * ρ₀ (γ t) * w := by
    calc k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w)
        = -(k_p * ODE.scalarSgn k_p) * ρ₀ (γ t) * w := by ring
      _ = -|k_p| * ρ₀ (γ t) * w := by rw [ODE.mul_scalarSgn_eq_abs]
  rw [hveq]
  dsimp only [η, y, yHat, Z]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [ofSubLinearDriftCLM, ofEtaCLM, ofYCLM, g, distInj]
  · simp only [Prod.fst_add, Prod.snd_add, ofSubLinearDriftCLM, ofEtaCLM, ofYCLM,
      ofEuclidScalarCLM, g, distInj, ofControlInjCLM_apply, ContinuousLinearMap.prod_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_id',
      PiLp.proj_apply, smul_eq_mul, id_eq]
    linear_combination -hkp_u
  · simp only [Prod.snd_add, Prod.fst_add, ofSubLinearDriftCLM, ofYCLM, ofYHatCLM, ofEtaHatCLM,
      ofZCLM, ofEuclidScalarCLM, ofScalarToEuclidCLM_apply, g, distInj, ofControlInjCLM_apply,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_id', zero_apply, PiLp.proj_apply,
      Prod.fst_zero]
    rw [hkp_u]; ring
  · simp only [Prod.snd_add, ofSubLinearDriftCLM, ofYCLM, ofYHatCLM, ofEtaHatCLM, ofZCLM,
      ofScalarToEuclidCLM_apply, g, distInj, ofControlInjCLM_apply, ContinuousLinearMap.prod_apply,
      add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, Prod.snd_zero,
      smul_eq_mul]
    have hl_eq : ((γ t).2.1 - (γ t).1.2) * (1 / ε) = auxFilterVar ε (γ t).2.1 (γ t).1.2 := by
      rw [auxFilterVar_apply]; ring
    have hsub_sc : scalarToEuclid (-|k_p| * ρ₀ (γ t) * w - auxFilterVar ε (γ t).2.1 (γ t).1.2) =
        scalarToEuclid (-|k_p| * ρ₀ (γ t) * w) -
          scalarToEuclid (auxFilterVar ε (γ t).2.1 (γ t).1.2) := by
      rw [sub_eq_add_neg, scalarToEuclid_add, scalarToEuclid_neg, ← sub_eq_add_neg]
    rw [hl_eq, hkp_u, hsub_sc, map_sub]
    abel

end ClosedLoopOutputFeedbackExistence

end Papers.arxiv_2608_15468
