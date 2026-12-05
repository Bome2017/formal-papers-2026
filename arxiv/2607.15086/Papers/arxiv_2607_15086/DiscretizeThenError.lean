module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddy de Leon, Caroline Lasser,
   "Residual-Based Time Discretization on Nonlinear Approximation Manifolds: Analysis and
   Gaussian Applications", arXiv:2607.15086 (v1), https://arxiv.org/abs/2607.15086v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_15086.Defs
public import Papers.arxiv_2607_15086.LocalError

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Unified Error Analysis for Discretize-Then-Parametrize $\zeta$-Methods

Formalization of the unified global error analysis for residual-based discretize-then-parametrize
$\zeta$-methods from Eddy de Leon and Caroline Lasser, *Residual-Based Time Discretization on
Nonlinear Approximation Manifolds: Analysis and Gaussian Applications* (`arXiv:2607.15086v1`),
covering the exact global error recursion, the Lipschitz `(Lip)`, one-sided Lipschitz `(os-Lip)`,
and dissipative `(diss)` stability regimes, a sharp step-size counterexample on
`MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)`, and a concrete Gaussian wave-packet realization on
`MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)`. All declarations in this module are proved under
standard Lean axioms.

## Main declarations

* **Global step error, time-regularity constants, and error recursion**:
  `Papers.arxiv_2607_15086.globalStepError`, `Papers.arxiv_2607_15086.zetaTimeConst`,
  `Papers.arxiv_2607_15086.globalStepError_succ_discrOpt`.
* **Lipschitz regime `(Lip)` and step-size counterexample**:
  `Papers.arxiv_2607_15086.norm_globalStepError_le_discrOpt_lip`,
  `Papers.arxiv_2607_15086.norm_sub_le_discrOpt_lip`,
  `Papers.arxiv_2607_15086.norm_globalStepError_le_discrOpt_lip_firstOrder`,
  `Papers.arxiv_2607_15086.norm_globalStepError_le_discrOpt_lip_midpoint`,
  `Papers.arxiv_2607_15086.norm_sub_le_discrOpt_lip_of_two_le`,
  `Papers.arxiv_2607_15086.exists_discrOpt_lip_stepSize_counterexample`.
* **One-sided Lipschitz regime `(os-Lip)`**:
  `Papers.arxiv_2607_15086.osLipInitFactor`, `Papers.arxiv_2607_15086.osLipErrorFactor`,
  `Papers.arxiv_2607_15086.norm_globalStepError_le_discrOpt_osLip`,
  `Papers.arxiv_2607_15086.norm_sub_le_discrOpt_osLip`.
* **Dissipative regime `(diss)` and Gaussian $L^2(\mathbb{R})$ realization**:
  `Papers.arxiv_2607_15086.dissInitEnergy`,
  `Papers.arxiv_2607_15086.norm_globalStepError_le_discrOpt_diss`,
  `Papers.arxiv_2607_15086.norm_sub_le_discrOpt_diss`,
  `Papers.arxiv_2607_15086.norm_globalStepError_le_discrOpt_diss_firstOrder`,
  `Papers.arxiv_2607_15086.norm_globalStepError_le_discrOpt_diss_midpoint`,
  `Papers.arxiv_2607_15086.exists_lp_gaussian_discrOpt_error_bounds`.

## Source correspondence

Corresponds to Section 4.1 of
`main.tex` (`arXiv:2607.15086v1`), under standard Lean axioms.

## Formalization Notes

In `main.tex` (`arXiv:2607.15086v1`),
case `(Lip)` states the step-size condition $\lambda(1 - \zeta)h < 1/C < 1$ for $C > 1$, whereas
its proof invokes $1/(1 - \lambda(1 - \zeta)h) < C$, which requires
$\lambda(1 - \zeta)h < 1 - 1/C$. For $1 < C < 2$, $1 - 1/C < 1/C$, and the stated bound need not
hold under $\lambda(1 - \zeta)h < 1/C$ alone, as shown on `MeasureTheory.Lp ℂ 2 volume` by
`exists_discrOpt_lip_stepSize_counterexample` ($C = 10/9$, $\lambda = 1$, $\zeta = 0$, $h = 7/8$,
$T = 7/4$, $k = 1$). The sharp condition $\lambda(1 - \zeta)h \le 1 - 1/C$ is formalized in
`norm_globalStepError_le_discrOpt_lip` and `norm_sub_le_discrOpt_lip`, and the literal condition
$\lambda(1 - \zeta)h < 1/C$ holds unaltered whenever $C \ge 2$
(`norm_sub_le_discrOpt_lip_of_two_le`).
-/

public section

namespace Papers.arxiv_2607_15086

open Complex MeasureTheory Set
open scoped InnerProductSpace

/-! ### Global Step Error, Unified Time Constant, and Exact Error Recursion -/

section GlobalError

variable {P H : Type*} [AddCommGroup H]

/-- Global approximation error `ψ (timeGrid h k) - u (θ k)` at uniform grid step `k`. -/
def globalStepError (ψ : ℝ → H) (u : P → H) (h : ℝ) (θ : ℕ → P) (k : ℕ) : H :=
  ψ (timeGrid h k) - u (θ k)

lemma globalStepError_def (ψ : ℝ → H) (u : P → H) (h : ℝ) (θ : ℕ → P) (k : ℕ) :
    globalStepError ψ u h θ k = ψ (timeGrid h k) - u (θ k) := by rfl

@[simp, grind =] lemma globalStepError_apply (ψ : ℝ → H) (u : P → H) (h : ℝ) (θ : ℕ → P)
    (k : ℕ) : globalStepError ψ u h θ k = ψ (timeGrid h k) - u (θ k) := by rfl

lemma globalStepError_zero (ψ : ℝ → H) (u : P → H) (h : ℝ) (θ : ℕ → P) :
    globalStepError ψ u h θ 0 = ψ 0 - u (θ 0) := by simp

end GlobalError

section ErrorRecursion

variable {P H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Exact single-step global error recursion for the discretize-then-parametrize $\zeta$-method,
relating `globalStepError` at `k + 1` and `k` via the vector-field increments, the $\zeta$-method
local truncation error `zetaLocalError`, and the parametric step residual `discrOptResidual`. -/
theorem globalStepError_succ_discrOpt (f : ℝ → H → H) (ψ : ℝ → H) (u : P → H)
    (ζ h : ℝ) (θ : ℕ → P) (k : ℕ) :
    globalStepError ψ u h θ (k + 1) =
      globalStepError ψ u h θ k +
        (ζ * h) • (f (timeGrid h k) (ψ (timeGrid h k)) - f (timeGrid h k) (u (θ k))) +
        ((1 - ζ) * h) • (f (timeGrid h (k + 1)) (ψ (timeGrid h (k + 1))) -
          f (timeGrid h (k + 1)) (u (θ (k + 1)))) +
        zetaLocalError f ψ ζ h (timeGrid h k) -
        discrOptResidual u f ζ h (timeGrid h k) (θ k) (θ (k + 1)) := by
  rw [globalStepError_def, globalStepError_def, zetaLocalError_def, discrOptResidual_def,
    timeGrid_succ]
  simp only [smul_add, smul_sub, smul_smul, mul_comm ζ h, mul_comm (1 - ζ) h]; abel

end ErrorRecursion

section UnifiedTimeConst

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Unified time-regularity constant $c_s$ matching `firstOrderTimeConst ζ T ψ` for $s = 1$ and
`midpointThirdOrderConst T ψ` otherwise (used for $s \in \{1, 2\}$). -/
noncomputable def zetaTimeConst (s : ℕ) (ζ T : ℝ) (ψ : ℝ → H) : ℝ :=
  if s = 1 then firstOrderTimeConst ζ T ψ else midpointThirdOrderConst T ψ

lemma zetaTimeConst_def (s : ℕ) (ζ T : ℝ) (ψ : ℝ → H) :
    zetaTimeConst s ζ T ψ =
      if s = 1 then firstOrderTimeConst ζ T ψ else midpointThirdOrderConst T ψ := by rfl

@[simp, grind =] lemma zetaTimeConst_one (ζ T : ℝ) (ψ : ℝ → H) :
    zetaTimeConst 1 ζ T ψ = firstOrderTimeConst ζ T ψ := by simp [zetaTimeConst_def]

@[simp, grind =] lemma zetaTimeConst_two (ζ T : ℝ) (ψ : ℝ → H) :
    zetaTimeConst 2 ζ T ψ = midpointThirdOrderConst T ψ := by simp [zetaTimeConst_def]

lemma zetaTimeConst_nonneg (s : ℕ) (ζ T : ℝ) (ψ : ℝ → H) : 0 ≤ zetaTimeConst s ζ T ψ := by
  rw [zetaTimeConst_def]
  split_ifs
  · exact firstOrderTimeConst_nonneg ζ T ψ
  · exact midpointThirdOrderConst_nonneg T ψ

end UnifiedTimeConst

/-! ### Internal Recursion and Step-Budget Helpers -/

section DiscreteGronwallAux

private lemma affine_rec_le_geom_sum (a : ℕ → ℝ) {q B : ℝ} (hq : 0 ≤ q) :
    ∀ k : ℕ, (∀ j < k, a (j + 1) ≤ q * a j + B) →
      a k ≤ q ^ k * a 0 + B * ∑ j ∈ Finset.range k, q ^ j
  | 0, _ => by simp
  | k + 1, hstep => by
    have hk := affine_rec_le_geom_sum a hq k (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    have hsum : ∑ j ∈ Finset.range (k + 1), q ^ j = 1 + q * ∑ j ∈ Finset.range k, q ^ j := by
      rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring
    calc a (k + 1) ≤ q * a k + B := hstep k (Nat.lt_succ_self k)
      _ ≤ q * (q ^ k * a 0 + B * ∑ j ∈ Finset.range k, q ^ j) + B := by gcongr
      _ = q ^ (k + 1) * a 0 + B * (1 + q * ∑ j ∈ Finset.range k, q ^ j) := by ring
      _ = q ^ (k + 1) * a 0 + B * ∑ j ∈ Finset.range (k + 1), q ^ j := by rw [hsum]

private lemma floor_step_bound {T h : ℝ} {k : ℕ} (hT : 0 < T) (hh : 0 < h)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    (Nat.floor (T / h) : ℝ) * h ≤ T ∧ k ≤ Nat.floor (T / h) := by
  have hdiv : 0 ≤ T / h := div_nonneg hT.le hh.le
  exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le hdiv),
    Nat.le_of_succ_le ((Nat.le_floor_iff hdiv).mpr ((le_div_iff₀ hh).mpr hk))⟩

private lemma norm_add4_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a + b + c + d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  calc ‖a + b + c + d - e‖ ≤ ‖a + b + c + d‖ + ‖e‖ := norm_sub_le _ _
    _ ≤ ‖a + b + c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _

private lemma step_local_add_res_le {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {ψ : ℝ → E} {u : P → E} {s : ℕ} {ζ T h : ℝ} {θ : ℕ → P} {N k j : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hs : s ∈ ({1, 2} : Set ℕ)) (hmid : s = 2 → ζ = 1 / 2)
    (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) (hj : j < k) :
    ‖zetaLocalError f ψ ζ h (timeGrid h j)‖ +
        ‖discrOptResidual u f ζ h (timeGrid h j) (θ j) (θ (j + 1))‖ ≤
      maxResidualNorm (fun i ϑ ↦ discrOptResidual u f ζ h (timeGrid h i) (θ i) ϑ) θ N +
        zetaTimeConst s ζ T ψ * h ^ (s + 1) := by
  have hjN : j < N := hj.trans_le hk
  have hj1T : ((j + 1 : ℕ) : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hjN)) hh.le).trans hN
  have hr : ‖discrOptResidual u f ζ h (timeGrid h j) (θ j) (θ (j + 1))‖ ≤
      maxResidualNorm (fun i ϑ ↦ discrOptResidual u f ζ h (timeGrid h i) (θ i) ϑ) θ N :=
    norm_le_maxResidualNorm (fun i ϑ ↦ discrOptResidual u f ζ h (timeGrid h i) (θ i) ϑ) θ hjN
  have he : ‖zetaLocalError f ψ ζ h (timeGrid h j)‖ ≤ zetaTimeConst s ζ T ψ * h ^ (s + 1) := by
    rw [timeGrid_def]
    rcases hs with rfl | h2
    · rw [zetaTimeConst_one]; exact norm_zetaLocalError_le_firstOrder hT hh hψ hf hj1T
    · obtain rfl : s = 2 := Set.mem_singleton_iff.mp h2
      rw [hmid rfl, zetaTimeConst_two]
      exact norm_zetaLocalError_midpoint_le_thirdOrder hT hh hψ hf hj1T
  linarith

end DiscreteGronwallAux

/-! ### Lipschitz Regime `(Lip)` and Step-Size Counterexample -/

section LipRegime

variable {P H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Global error bound for the discretize-then-parametrize $\zeta$-method in the Lipschitz regime
`(Lip)` on a real Banach space: if `f` is `lam`-Lipschitz in its state argument and
`lam * (1 - ζ) * h ≤ 1 - 1 / C` (`C > 1`), then for every `k ≤ N` with `(N : ℝ) * h ≤ T`, the
step error is bounded by
`exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ + (exp (C * lam * T) / lam) * (ρ / h + c_s * h ^ s)`. -/
theorem norm_globalStepError_le_discrOpt_lip
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {s : ℕ} {ζ T h lam C : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hlam : 0 < lam) (hC : 1 < C)
    (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Set.Icc 0 1) (hmid : s = 2 → ζ = 1 / 2)
    (hstep : lam * (1 - ζ) * h ≤ 1 - 1 / C) (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖)
    (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) :
    ‖globalStepError ψ u h θ k‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (C * lam * T) / lam) *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ) θ N / h +
            zetaTimeConst s ζ T ψ * h ^ s) := by
  let rStep : ℕ → P → H := fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ
  let ρ : ℝ := maxResidualNorm rStep θ N
  let cs : ℝ := zetaTimeConst s ζ T ψ
  let α : ℝ := C * lam * h
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hα_pos : 0 < α := by positivity
  have hdenom_ge : 1 / C ≤ 1 - lam * (1 - ζ) * h := by linarith
  have hdenom_pos : 0 < 1 - lam * (1 - ζ) * h := (div_pos zero_lt_one hC_pos).trans_le hdenom_ge
  have hd_le : 1 / (1 - lam * (1 - ζ) * h) ≤ C := by
    rw [div_le_iff₀ hdenom_pos]
    calc (1 : ℝ) = C * (1 / C) := by field_simp
      _ ≤ C * (1 - lam * (1 - ζ) * h) := mul_le_mul_of_nonneg_left hdenom_ge hC_pos.le
  have hq_le : (1 + lam * ζ * h) / (1 - lam * (1 - ζ) * h) ≤ 1 + α := by
    have hsplit : (1 + lam * ζ * h) / (1 - lam * (1 - ζ) * h) =
        1 + lam * h * (1 / (1 - lam * (1 - ζ) * h)) := by
      rw [div_eq_iff hdenom_pos.ne', add_mul, mul_assoc (lam * h),
        one_div_mul_cancel hdenom_pos.ne']
      ring
    dsimp only [α]; linarith [mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ lam * h)]
  have hB_nonneg : 0 ≤ ρ + cs * h ^ (s + 1) :=
    add_nonneg (maxResidualNorm_nonneg rStep θ N)
      (mul_nonneg (zetaTimeConst_nonneg s ζ T ψ) (by positivity))
  have hrec : ∀ j < k, ‖globalStepError ψ u h θ (j + 1)‖ ≤
      (1 + α) * ‖globalStepError ψ u h θ j‖ + C * (ρ + cs * h ^ (s + 1)) := by
    intro j hj
    have hbud := step_local_add_res_le (u := u) (θ := θ) hT hh hs hmid hψ hf hN hk hj
    have h1 : ‖(ζ * h) • (f (timeGrid h j) (ψ (timeGrid h j)) - f (timeGrid h j) (u (θ j)))‖ ≤
        lam * ζ * h * ‖globalStepError ψ u h θ j‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hζ.1 hh.le), globalStepError_def]
      linarith [mul_le_mul_of_nonneg_left (hLip (timeGrid h j) (ψ (timeGrid h j)) (u (θ j)))
        (mul_nonneg hζ.1 hh.le)]
    have h2 : ‖((1 - ζ) * h) • (f (timeGrid h (j + 1)) (ψ (timeGrid h (j + 1))) -
          f (timeGrid h (j + 1)) (u (θ (j + 1))))‖ ≤
        lam * (1 - ζ) * h * ‖globalStepError ψ u h θ (j + 1)‖ := by
      have hζ1 : 0 ≤ 1 - ζ := sub_nonneg.mpr hζ.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hζ1 hh.le), globalStepError_def]
      linarith [mul_le_mul_of_nonneg_left
        (hLip (timeGrid h (j + 1)) (ψ (timeGrid h (j + 1))) (u (θ (j + 1))))
        (mul_nonneg hζ1 hh.le)]
    have hn := norm_add4_sub_le (globalStepError ψ u h θ j)
      ((ζ * h) • (f (timeGrid h j) (ψ (timeGrid h j)) - f (timeGrid h j) (u (θ j))))
      (((1 - ζ) * h) • (f (timeGrid h (j + 1)) (ψ (timeGrid h (j + 1))) -
        f (timeGrid h (j + 1)) (u (θ (j + 1)))))
      (zetaLocalError f ψ ζ h (timeGrid h j)) (rStep j (θ (j + 1)))
    rw [← globalStepError_succ_discrOpt f ψ u ζ h θ j] at hn
    have hmul_step : (1 - lam * (1 - ζ) * h) * ‖globalStepError ψ u h θ (j + 1)‖ ≤
        (1 + lam * ζ * h) * ‖globalStepError ψ u h θ j‖ + (ρ + cs * h ^ (s + 1)) := by
      dsimp only [ρ, cs, rStep] at hbud ⊢; linarith
    rw [← le_div_iff₀' hdenom_pos] at hmul_step
    calc ‖globalStepError ψ u h θ (j + 1)‖
        ≤ ((1 + lam * ζ * h) / (1 - lam * (1 - ζ) * h)) * ‖globalStepError ψ u h θ j‖ +
            (1 / (1 - lam * (1 - ζ) * h)) * (ρ + cs * h ^ (s + 1)) := by
          linarith [show ((1 + lam * ζ * h) * ‖globalStepError ψ u h θ j‖ +
              (ρ + cs * h ^ (s + 1))) / (1 - lam * (1 - ζ) * h) =
            ((1 + lam * ζ * h) / (1 - lam * (1 - ζ) * h)) * ‖globalStepError ψ u h θ j‖ +
              (1 / (1 - lam * (1 - ζ) * h)) * (ρ + cs * h ^ (s + 1)) by ring]
      _ ≤ (1 + α) * ‖globalStepError ψ u h θ j‖ + C * (ρ + cs * h ^ (s + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right hq_le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hd_le hB_nonneg)
  have hiter := affine_rec_le_geom_sum (fun j ↦ ‖globalStepError ψ u h θ j‖)
    (by positivity : 0 ≤ 1 + α) k hrec
  rw [globalStepError_zero] at hiter
  have hpow_exp : (1 + α) ^ k ≤ Real.exp (C * lam * T) := by
    have hkT : (k : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans hN
    calc (1 + α) ^ k
        ≤ (Real.exp α) ^ k := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp α]) k
      _ = Real.exp ((k : ℝ) * α) := (Real.exp_nat_mul α k).symm
      _ ≤ Real.exp (C * lam * T) := Real.exp_le_exp.mpr <| by
          calc (k : ℝ) * α = C * lam * ((k : ℝ) * h) := by dsimp only [α]; ring
            _ ≤ C * lam * T := mul_le_mul_of_nonneg_left hkT (by positivity)
  have hgeom_le : ∑ j ∈ Finset.range k, (1 + α) ^ j ≤ Real.exp (C * lam * T) / α := by
    have hg := geom_sum_mul (1 + α) k
    rw [show (1 + α) - 1 = α by ring] at hg; rw [le_div_iff₀ hα_pos, hg]; linarith [hpow_exp]
  calc ‖globalStepError ψ u h θ k‖
      ≤ (1 + α) ^ k * ‖ψ 0 - u (θ 0)‖ +
          C * (ρ + cs * h ^ (s + 1)) * ∑ j ∈ Finset.range k, (1 + α) ^ j := hiter
    _ ≤ Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
          C * (ρ + cs * h ^ (s + 1)) * (Real.exp (C * lam * T) / α) := by gcongr
    _ = Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
          (Real.exp (C * lam * T) / lam) * (ρ / h + cs * h ^ s) := by
        dsimp only [α]
        have hh_ne : h ≠ 0 := hh.ne'; have hC_ne : C ≠ 0 := hC_pos.ne'
        have hlam_ne : lam ≠ 0 := hlam.ne'; rw [pow_succ]; field_simp

/-- Direct formulation of `norm_globalStepError_le_discrOpt_lip` over all steps `0 ≤ t_{j+1} ≤ T`
(`Nat.floor (T / h)`) for any index `k` satisfying `((k + 1 : ℕ) : ℝ) * h ≤ T`. -/
theorem norm_sub_le_discrOpt_lip
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {s : ℕ} {ζ T h lam C : ℝ} {θ : ℕ → P} {k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hlam : 0 < lam) (hC : 1 < C)
    (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Set.Icc 0 1) (hmid : s = 2 → ζ = 1 / 2)
    (hstep : lam * (1 - ζ) * h ≤ 1 - 1 / C) (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖)
    (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖ψ (timeGrid h k) - u (θ k)‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (C * lam * T) / lam) *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ)
              θ (Nat.floor (T / h)) / h + zetaTimeConst s ζ T ψ * h ^ s) := by
  obtain ⟨hfl, hk_le⟩ := floor_step_bound hT hh hk
  exact norm_globalStepError_le_discrOpt_lip hT hh hlam hC hs hζ hmid hstep hLip hψ hf hfl hk_le

/-- First-order (`s = 1`, `C^2` regularity) specialization of
`norm_globalStepError_le_discrOpt_lip` for arbitrary `ζ ∈ [0, 1]`. -/
theorem norm_globalStepError_le_discrOpt_lip_firstOrder
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {ζ T h lam C : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hlam : 0 < lam) (hC : 1 < C)
    (hζ : ζ ∈ Set.Icc 0 1) (hstep : lam * (1 - ζ) * h ≤ 1 - 1 / C)
    (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) :
    ‖globalStepError ψ u h θ k‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (C * lam * T) / lam) *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ) θ N / h +
            firstOrderTimeConst ζ T ψ * h) := by
  simpa using norm_globalStepError_le_discrOpt_lip (u := u) (θ := θ) (s := 1) hT hh hlam hC
    (by simp) hζ (by omega) hstep hLip hψ hf hN hk

/-- Second-order (`s = 2`, midpoint parameter `ζ = 1 / 2`, `C^3` regularity) specialization of
`norm_globalStepError_le_discrOpt_lip`. -/
theorem norm_globalStepError_le_discrOpt_lip_midpoint
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {T h lam C : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hlam : 0 < lam) (hC : 1 < C)
    (hstep : lam * (1 - 1 / 2) * h ≤ 1 - 1 / C) (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖)
    (hψ : ContDiffOn ℝ 3 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) :
    ‖globalStepError ψ u h θ k‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (C * lam * T) / lam) *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f (1 / 2) h (timeGrid h j) (θ j) ϑ)
              θ N / h + midpointThirdOrderConst T ψ * h ^ 2) := by
  have hζ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  simpa using norm_globalStepError_le_discrOpt_lip (u := u) (θ := θ) (s := 2) (ζ := 1 / 2) hT hh
    hlam hC (by simp) hζ (fun _ ↦ rfl) hstep hLip hψ hf hN hk

/-- Whenever `2 ≤ C`, the literal step-size bound `lam * (1 - ζ) * h < 1 / C` implies
`lam * (1 - ζ) * h ≤ 1 - 1 / C` and therefore yields the `(Lip)` global error estimate without
modification. -/
theorem norm_sub_le_discrOpt_lip_of_two_le
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {s : ℕ} {ζ T h lam C : ℝ} {θ : ℕ → P} {k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hlam : 0 < lam) (hC : 2 ≤ C)
    (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Set.Icc 0 1) (hmid : s = 2 → ζ = 1 / 2)
    (hstep : lam * (1 - ζ) * h < 1 / C) (hLip : ∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖)
    (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖ψ (timeGrid h k) - u (θ k)‖ ≤
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (C * lam * T) / lam) *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ)
              θ (Nat.floor (T / h)) / h + zetaTimeConst s ζ T ψ * h ^ s) := by
  have h1C : 1 / C ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hC
  exact norm_sub_le_discrOpt_lip hT hh hlam (by linarith) hs hζ hmid (by linarith) hLip hψ hf hk

end LipRegime

/-! ### `Lp ℂ 2 volume` Gaussian Helper and `(Lip)` Step-Size Counterexample -/

section LpGaussianCounterexample

private lemma memLp_gaussian_discr :
    MemLp (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2))) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  have hfn : (fun x : ℝ ↦ ‖Complex.exp (-((x : ℂ) ^ 2))‖ ^ 2) =
      fun x : ℝ ↦ Real.exp (-2 * x ^ 2) := by
    ext x
    have hre : (-((x : ℂ) ^ 2)).re = -(x ^ 2) := by
      rw [show -((x : ℂ) ^ 2) = ((-x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [Complex.norm_exp, hre, ← Real.exp_nat_mul, show (2 : ℕ) * -(x ^ 2) = -2 * x ^ 2 by ring]
  rw [hfn]; simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)

private noncomputable def lpGaussianVec : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_gaussian_discr.toLp (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2)))

private lemma coeFn_lpGaussianVec :
    (lpGaussianVec : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2)) :=
  memLp_gaussian_discr.coeFn_toLp

private lemma lpGaussianVec_ne_zero : lpGaussianVec ≠ 0 := by
  intro hzero
  have hae : (fun x : ℝ ↦ Complex.exp (-((x : ℂ) ^ 2))) =ᵐ[volume] fun _ ↦ (0 : ℂ) :=
    coeFn_lpGaussianVec.symm.trans (by rw [hzero]; exact Lp.coeFn_zero ℂ 2 volume)
  have huniv : {x : ℝ | Complex.exp (-((x : ℂ) ^ 2)) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Complex.exp_ne_zero _
  have hnull := ae_iff.mp hae
  rw [huniv, Real.volume_univ] at hnull; exact ENNReal.top_ne_zero hnull

/-- Counterexample on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` showing that for `1 < C < 2`
(`C = 10 / 9`, `lam = 1`, `ζ = 0`, `h = 7 / 8`, `T = 7 / 4`, `k = 1`), the literal step-size
hypothesis `lam * (1 - ζ) * h < 1 / C < 1` does not suffice for the `(Lip)` error estimate even
when every step achieves exact zero residual (`IsResidualMinStep` with `ρ = 0`) and exact zero
local truncation constant (`c_1 = 0`). -/
theorem exists_discrOpt_lip_stepSize_counterexample :
    ∃ (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ))
      (u : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (Θ : Set (Lp ℂ 2 (volume : Measure ℝ))) (θ : ℕ → Lp ℂ 2 (volume : Measure ℝ))
      (ζ T h lam C : ℝ) (k : ℕ),
      0 < T ∧ 0 < h ∧ 0 < lam ∧ 1 < C ∧ ζ ∈ Set.Icc 0 1 ∧
      lam * (1 - ζ) * h < 1 / C ∧ 1 / C < 1 ∧ (∀ t x y, ‖f t x - f t y‖ ≤ lam * ‖x - y‖) ∧
      ContDiffOn ℝ 2 ψ (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t) ∧
      (∀ j, IsResidualMinStep (discrOptResidual u f ζ h (timeGrid h j) (θ j)) Θ (θ (j + 1))) ∧
      ((k + 1 : ℕ) : ℝ) * h ≤ T ∧
      Real.exp (C * lam * T) * ‖ψ 0 - u (θ 0)‖ +
        (Real.exp (C * lam * T) / lam) *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ)
              θ (Nat.floor (T / h)) / h + firstOrderTimeConst ζ T ψ * h ^ 1) <
        ‖ψ (timeGrid h k) - u (θ k)‖ := by
  let f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun _ v ↦ v
  let ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun _ ↦ 0
  let u : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := id
  let θ : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun j ↦ ((8 : ℝ) ^ j) • lpGaussianVec
  have hres_zero : ∀ j, discrOptResidual u f 0 (7 / 8) (timeGrid (7 / 8) j) (θ j) (θ (j + 1)) =
      0 := fun j ↦ by
    dsimp only [u, f, θ]; rw [discrOptResidual_zero]; simp only [id_eq, smul_smul]
    rw [← sub_smul, ← sub_smul,
      show (8 : ℝ) ^ (j + 1) - (8 : ℝ) ^ j - 7 / 8 * (8 : ℝ) ^ (j + 1) = 0 by ring, zero_smul]
  have hρ_zero : maxResidualNorm (fun j ϑ ↦ discrOptResidual u f 0 (7 / 8) (timeGrid (7 / 8) j)
      (θ j) ϑ) θ (Nat.floor ((7 / 4 : ℝ) / (7 / 8))) = 0 :=
    le_antisymm ((maxResidualNorm_le_iff le_rfl).mpr fun j _ ↦ by rw [hres_zero j, norm_zero])
      (maxResidualNorm_nonneg _ _ _)
  have hc1_zero : firstOrderTimeConst 0 (7 / 4) ψ = 0 := by
    rw [firstOrderTimeConst_eq_of_contDiff (by norm_num : (0 : ℝ) < 7 / 4) contDiff_const]
    have himg : ((fun t ↦ ‖iteratedDeriv 2 ψ t‖) '' Set.Icc 0 (7 / 4)) = {(0 : ℝ)} := by
      ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨?_, fun hy ↦ ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩⟩
      · rintro ⟨_, _, rfl⟩; dsimp only [ψ]; rw [iteratedDeriv_const]; simp
      · subst hy; dsimp only [ψ]; rw [iteratedDeriv_const]; simp
    rw [himg, csSup_singleton, mul_zero]
  have hexp_lt : Real.exp ((10 / 9 : ℝ) * 1 * (7 / 4)) < 8 := by
    have he1 : Real.exp 1 < 14 / 5 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((10 / 9 : ℝ) * 1 * (7 / 4))
        < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
      _ = (Real.exp 1) ^ 2 := by simp
      _ < (14 / 5 : ℝ) ^ 2 := pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by norm_num)
      _ < 8 := by norm_num
  refine ⟨f, ψ, u, Set.univ, θ, 0, 7 / 4, 7 / 8, 1, 10 / 9, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, fun _ x y ↦ by simp [f], contDiffOn_const,
    fun t _ ↦ hasDerivWithinAt_const t (Set.Icc 0 (7 / 4)) 0,
    fun j ↦ isResidualMinStep_of_eq_zero (Set.mem_univ _) (hres_zero j), by norm_num, ?_⟩
  rw [hρ_zero, hc1_zero, show ‖ψ 0 - u (θ 0)‖ = ‖lpGaussianVec‖ by simp [ψ, u, θ]]
  have h1 : ‖ψ (timeGrid (7 / 8) 1) - u (θ 1)‖ = 8 * ‖lpGaussianVec‖ := by
    dsimp only [ψ, u, θ]; rw [zero_sub, id_eq, norm_neg, pow_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  rw [h1, show (Real.exp ((10 / 9 : ℝ) * 1 * (7 / 4)) / 1) * (0 / (7 / 8) + 0 * (7 / 8) ^ 1) = 0
    by ring, add_zero]
  exact mul_lt_mul_of_pos_right hexp_lt (norm_pos_iff.mpr lpGaussianVec_ne_zero)

end LpGaussianCounterexample

/-! ### One-Sided Lipschitz Regime `(os-Lip)` -/

section OsLipRegime

/-- Initial-error amplification factor $C_0$ in the one-sided Lipschitz regime `(os-Lip)`:
equal to $e^{2 \ell T}$ when $\ell > 0$ and $1$ when $\ell \le 0$. -/
noncomputable def osLipInitFactor (ℓ T : ℝ) : ℝ :=
  if 0 < ℓ then Real.exp (2 * ℓ * T) else 1

lemma osLipInitFactor_def (ℓ T : ℝ) :
    osLipInitFactor ℓ T = if 0 < ℓ then Real.exp (2 * ℓ * T) else 1 := by rfl

@[simp, grind =] lemma osLipInitFactor_zero (T : ℝ) : osLipInitFactor 0 T = 1 := by
  simp [osLipInitFactor_def]

lemma osLipInitFactor_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (T : ℝ) :
    osLipInitFactor ℓ T = Real.exp (2 * ℓ * T) := by simp [osLipInitFactor_def, hℓ]

lemma osLipInitFactor_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) (T : ℝ) :
    osLipInitFactor ℓ T = 1 := by simp [osLipInitFactor_def, not_lt.mpr hℓ]

/-- Residual and truncation error amplification factor $M$ in the one-sided Lipschitz regime
`(os-Lip)`: $T$ when $\ell = 0$, $1 / |\ell|$ when $\ell < 0$, and $e^{2 \ell T} / \ell$ when
$\ell > 0$. -/
noncomputable def osLipErrorFactor (ℓ T : ℝ) : ℝ :=
  if ℓ = 0 then T else if ℓ < 0 then 1 / |ℓ| else Real.exp (2 * ℓ * T) / ℓ

lemma osLipErrorFactor_def (ℓ T : ℝ) :
    osLipErrorFactor ℓ T =
      if ℓ = 0 then T else if ℓ < 0 then 1 / |ℓ| else Real.exp (2 * ℓ * T) / ℓ := by rfl

@[simp, grind =] lemma osLipErrorFactor_zero (T : ℝ) : osLipErrorFactor 0 T = T := by
  simp [osLipErrorFactor_def]

lemma osLipErrorFactor_of_neg {ℓ : ℝ} (hℓ : ℓ < 0) (T : ℝ) :
    osLipErrorFactor ℓ T = 1 / |ℓ| := by simp [osLipErrorFactor_def, hℓ.ne, hℓ]

lemma osLipErrorFactor_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (T : ℝ) :
    osLipErrorFactor ℓ T = Real.exp (2 * ℓ * T) / ℓ := by
  simp [osLipErrorFactor_def, hℓ.ne', not_lt.mpr hℓ.le]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * x) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Nat.factorial, Nat.cast_one, div_one] at hs
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have hx_sq : 0 ≤ x * (1 - 2 * x ^ 2) := mul_nonneg hx0 (by nlinarith)
    calc (1 : ℝ) ≤ 1 + x * (1 - 2 * x ^ 2) := by linarith
      _ = (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by ring
      _ ≤ (1 - x) * Real.exp (2 * x) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-2 * x))
  rwa [one_mul, mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = (0 : ℝ) by ring,
    Real.exp_zero, mul_one] at hmul

variable {𝕜 P H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

/-- Global error bound for the discretize-then-parametrize implicit Euler method (`ζ = 0`,
`s = 1`) in the one-sided Lipschitz regime `(os-Lip)` over a Hilbert space: if
`RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ ℓ * ‖x - y‖ ^ 2` and `ℓ * h ≤ 1 / 2`, then for every
`k ≤ N` with `(N : ℝ) * h ≤ T`, the error is bounded by
`osLipInitFactor ℓ T * ‖ψ 0 - u (θ 0)‖ + osLipErrorFactor ℓ T * (ρ / h + c_1 * h)`. -/
theorem norm_globalStepError_le_discrOpt_osLip
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {ℓ T h : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hstep : ℓ * h ≤ 1 / 2)
    (hosLip : ∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ ℓ * ‖x - y‖ ^ 2)
    (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) :
    ‖globalStepError ψ u h θ k‖ ≤
      osLipInitFactor ℓ T * ‖ψ 0 - u (θ 0)‖ +
        osLipErrorFactor ℓ T *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f 0 h (timeGrid h j) (θ j) ϑ) θ N / h +
            firstOrderTimeConst 0 T ψ * h) := by
  let rStep : ℕ → P → H := fun j ϑ ↦ discrOptResidual u f 0 h (timeGrid h j) (θ j) ϑ
  let ρ : ℝ := maxResidualNorm rStep θ N
  let c1 : ℝ := firstOrderTimeConst 0 T ψ
  let B : ℝ := ρ + c1 * h ^ 2
  have hB_nonneg : 0 ≤ B := add_nonneg (maxResidualNorm_nonneg rStep θ N)
    (mul_nonneg (firstOrderTimeConst_nonneg 0 T ψ) (sq_nonneg h))
  have hdenom_pos : 0 < 1 - ℓ * h := by linarith
  let q : ℝ := 1 / (1 - ℓ * h)
  have hq_pos : 0 < q := div_pos zero_lt_one hdenom_pos
  have hrec : ∀ j < k,
      ‖globalStepError ψ u h θ (j + 1)‖ ≤ q * ‖globalStepError ψ u h θ j‖ + q * B := by
    intro j hj
    have hbud := step_local_add_res_le (u := u) (θ := θ) (s := 1) (ζ := 0) hT hh (by simp)
      (by omega) hψ hf hN hk hj
    rw [zetaTimeConst_one] at hbud
    let ε_curr := globalStepError ψ u h θ j
    let ε_next := globalStepError ψ u h θ (j + 1)
    let Δf_next := f (timeGrid h (j + 1)) (ψ (timeGrid h (j + 1))) -
      f (timeGrid h (j + 1)) (u (θ (j + 1)))
    let e_j := zetaLocalError f ψ 0 h (timeGrid h j)
    let r_j := rStep j (θ (j + 1))
    have hsucc : ε_next = ε_curr + h • Δf_next + e_j - r_j := by
      dsimp only [ε_curr, ε_next, Δf_next, e_j, r_j, rStep]
      rw [globalStepError_succ_discrOpt f ψ u 0 h θ j]
      simp only [zero_mul, zero_smul, sub_zero, one_mul, add_zero]
    have hre_le : ∀ w : H, RCLike.re ⟪w, ε_next⟫_𝕜 ≤ ‖w‖ * ‖ε_next‖ := fun w ↦
      (RCLike.re_le_norm _).trans (norm_inner_le_norm w ε_next)
    have hre_smul : RCLike.re ⟪h • Δf_next, ε_next⟫_𝕜 ≤ ℓ * h * ‖ε_next‖ ^ 2 := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_real_left, RCLike.smul_re]
      have hos := hosLip (timeGrid h (j + 1)) (ψ (timeGrid h (j + 1))) (u (θ (j + 1)))
      rw [← globalStepError_def ψ u h θ (j + 1)] at hos
      exact (mul_le_mul_of_nonneg_left hos hh.le).trans_eq (by ring)
    have hsq : ‖ε_next‖ ^ 2 ≤ (‖ε_curr‖ + ‖e_j‖ + ‖r_j‖ + ℓ * h * ‖ε_next‖) * ‖ε_next‖ := by
      have hlhs : ‖ε_next‖ ^ 2 = RCLike.re ⟪ε_curr + h • Δf_next + e_j - r_j, ε_next⟫_𝕜 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) ε_next]; nth_rw 1 [hsucc]
      rw [hlhs]; simp only [inner_sub_left, inner_add_left, map_sub, map_add]
      have hr_neg : -RCLike.re ⟪r_j, ε_next⟫_𝕜 ≤ ‖r_j‖ * ‖ε_next‖ := by
        simpa [inner_neg_left, norm_neg] using hre_le (-r_j)
      nlinarith [hre_le ε_curr, hre_le e_j, hr_neg, hre_smul]
    have hlin : ‖ε_next‖ ≤ ‖ε_curr‖ + ‖e_j‖ + ‖r_j‖ + ℓ * h * ‖ε_next‖ := by
      rcases eq_or_lt_of_le (norm_nonneg ε_next) with h0 | hpos
      · rw [← h0]; simp only [mul_zero, add_zero]; positivity
      · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
    have hmul_step : (1 - ℓ * h) * ‖ε_next‖ ≤ ‖ε_curr‖ + B := by
      change ‖e_j‖ + ‖r_j‖ ≤ ρ + c1 * h ^ 2 at hbud
      dsimp only [B]
      linarith
    rw [← le_div_iff₀' hdenom_pos] at hmul_step
    calc ‖ε_next‖ ≤ (‖ε_curr‖ + B) / (1 - ℓ * h) := hmul_step
      _ = q * ‖ε_curr‖ + q * B := by dsimp only [q]; ring
  have hiter := affine_rec_le_geom_sum (fun j ↦ ‖globalStepError ψ u h θ j‖) hq_pos.le k hrec
  rw [globalStepError_zero] at hiter
  have hkT : (k : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans hN
  have hBh : B / h = ρ / h + c1 * h := by
    dsimp only [B]; have hh_ne : h ≠ 0 := hh.ne'; field_simp
  rcases lt_trichotomy ℓ 0 with hℓ_neg | rfl | hℓ_pos
  · rw [osLipInitFactor_of_nonpos hℓ_neg.le, osLipErrorFactor_of_neg hℓ_neg]
    have hqk : q ^ k ≤ 1 := pow_le_one₀ hq_pos.le
      ((div_lt_one hdenom_pos).mpr (by linarith [mul_neg_of_neg_of_pos hℓ_neg hh])).le
    have hsum_le : q * ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (|ℓ| * h) := by
      rw [le_div_iff₀' (mul_pos (abs_pos.mpr hℓ_neg.ne) hh), abs_of_neg hℓ_neg]
      have h1q : 1 - q = (-ℓ * h) * q := by dsimp only [q]; field_simp; ring
      have heq : (-ℓ * h) * (q * ∑ j ∈ Finset.range k, q ^ j) = 1 - q ^ k := by
        calc (-ℓ * h) * (q * ∑ j ∈ Finset.range k, q ^ j)
            = (∑ j ∈ Finset.range k, q ^ j) * (1 - q) := by rw [h1q]; ring
          _ = -((∑ j ∈ Finset.range k, q ^ j) * (q - 1)) := by ring
          _ = 1 - q ^ k := by rw [geom_sum_mul]; ring
      linarith [pow_nonneg hq_pos.le k]
    calc ‖globalStepError ψ u h θ k‖
        ≤ q ^ k * ‖ψ 0 - u (θ 0)‖ + B * (q * ∑ j ∈ Finset.range k, q ^ j) := by linarith [hiter]
      _ ≤ 1 * ‖ψ 0 - u (θ 0)‖ + B * (1 / (|ℓ| * h)) :=
          add_le_add (mul_le_mul_of_nonneg_right hqk (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hsum_le hB_nonneg)
      _ = 1 * ‖ψ 0 - u (θ 0)‖ + 1 / |ℓ| * (ρ / h + c1 * h) := by rw [← hBh]; ring
  · rw [osLipInitFactor_zero, osLipErrorFactor_zero]
    rw [show q = 1 by norm_num [q]] at hiter
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hiter
    calc ‖globalStepError ψ u h θ k‖ ≤ ‖ψ 0 - u (θ 0)‖ + B * (k : ℝ) := hiter
      _ ≤ ‖ψ 0 - u (θ 0)‖ + B * (T / h) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mpr hkT) hB_nonneg)
      _ = 1 * ‖ψ 0 - u (θ 0)‖ + T * (ρ / h + c1 * h) := by rw [← hBh]; ring
  · rw [osLipInitFactor_of_pos hℓ_pos, osLipErrorFactor_of_pos hℓ_pos]
    have hℓh_pos : 0 < ℓ * h := mul_pos hℓ_pos hh
    have hq_exp : q ≤ Real.exp (2 * ℓ * h) := by
      have hexp_le := exp_neg_two_mul_le_one_sub hℓh_pos.le hstep
      dsimp only [q]; rw [div_le_iff₀' hdenom_pos]
      have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg (2 * ℓ * h))
      rwa [← Real.exp_add, show -2 * (ℓ * h) + 2 * ℓ * h = (0 : ℝ) by ring,
        Real.exp_zero] at hmul
    have hqk_exp : q ^ k ≤ Real.exp (2 * ℓ * T) := by
      calc q ^ k ≤ (Real.exp (2 * ℓ * h)) ^ k := pow_le_pow_left₀ hq_pos.le hq_exp k
        _ = Real.exp ((k : ℝ) * (2 * ℓ * h)) := (Real.exp_nat_mul (2 * ℓ * h) k).symm
        _ ≤ Real.exp (2 * ℓ * T) := Real.exp_le_exp.mpr <| by
            calc (k : ℝ) * (2 * ℓ * h) = 2 * ℓ * ((k : ℝ) * h) := by ring
              _ ≤ 2 * ℓ * T := mul_le_mul_of_nonneg_left hkT (by positivity)
    have hsum_le : q * ∑ j ∈ Finset.range k, q ^ j ≤ Real.exp (2 * ℓ * T) / (ℓ * h) := by
      rw [le_div_iff₀' hℓh_pos]
      have hq1 : q - 1 = (ℓ * h) * q := by dsimp only [q]; field_simp; ring
      have heq : (ℓ * h) * (q * ∑ j ∈ Finset.range k, q ^ j) = q ^ k - 1 := by
        calc (ℓ * h) * (q * ∑ j ∈ Finset.range k, q ^ j)
            = (∑ j ∈ Finset.range k, q ^ j) * (q - 1) := by rw [hq1]; ring
          _ = q ^ k - 1 := geom_sum_mul q k
      linarith [hqk_exp]
    calc ‖globalStepError ψ u h θ k‖
        ≤ q ^ k * ‖ψ 0 - u (θ 0)‖ + B * (q * ∑ j ∈ Finset.range k, q ^ j) := by linarith [hiter]
      _ ≤ Real.exp (2 * ℓ * T) * ‖ψ 0 - u (θ 0)‖ + B * (Real.exp (2 * ℓ * T) / (ℓ * h)) :=
          add_le_add (mul_le_mul_of_nonneg_right hqk_exp (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hsum_le hB_nonneg)
      _ = Real.exp (2 * ℓ * T) * ‖ψ 0 - u (θ 0)‖ +
            Real.exp (2 * ℓ * T) / ℓ * (ρ / h + c1 * h) := by rw [← hBh]; ring

/-- Direct formulation of `norm_globalStepError_le_discrOpt_osLip` over all steps
`0 ≤ t_{j+1} ≤ T` (`Nat.floor (T / h)`) for any index `k` with `((k + 1 : ℕ) : ℝ) * h ≤ T`. -/
theorem norm_sub_le_discrOpt_osLip
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {ℓ T h : ℝ} {θ : ℕ → P} {k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hstep : ℓ * h ≤ 1 / 2)
    (hosLip : ∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ ℓ * ‖x - y‖ ^ 2)
    (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖ψ (timeGrid h k) - u (θ k)‖ ≤
      osLipInitFactor ℓ T * ‖ψ 0 - u (θ 0)‖ +
        osLipErrorFactor ℓ T *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f 0 h (timeGrid h j) (θ j) ϑ)
              θ (Nat.floor (T / h)) / h + firstOrderTimeConst 0 T ψ * h) := by
  obtain ⟨hfl, hk_le⟩ := floor_step_bound hT hh hk
  exact norm_globalStepError_le_discrOpt_osLip hT hh hstep hosLip hψ hf hfl hk_le

end OsLipRegime

/-! ### Dissipative Regime `(diss)` -/

section DissRegime

section DissEnergyDef

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Modified initial/step energy
$\sqrt{\|\psi_0 - u_0\|^2 + \zeta^2 h^2 \|f(t_0, \psi_0) - f(t_0, u_0)\|^2}$ for the dissipative
regime `(diss)`. -/
noncomputable def dissInitEnergy (f : ℝ → H → H) (ψ₀ u₀ : H) (ζ h t₀ : ℝ) : ℝ :=
  Real.sqrt (‖ψ₀ - u₀‖ ^ 2 + ζ ^ 2 * h ^ 2 * ‖f t₀ ψ₀ - f t₀ u₀‖ ^ 2)

lemma dissInitEnergy_def (f : ℝ → H → H) (ψ₀ u₀ : H) (ζ h t₀ : ℝ) :
    dissInitEnergy f ψ₀ u₀ ζ h t₀ =
      Real.sqrt (‖ψ₀ - u₀‖ ^ 2 + ζ ^ 2 * h ^ 2 * ‖f t₀ ψ₀ - f t₀ u₀‖ ^ 2) := by rfl

lemma dissInitEnergy_nonneg (f : ℝ → H → H) (ψ₀ u₀ : H) (ζ h t₀ : ℝ) :
    0 ≤ dissInitEnergy f ψ₀ u₀ ζ h t₀ := Real.sqrt_nonneg _

@[simp, grind =] lemma dissInitEnergy_zero_zeta (f : ℝ → H → H) (ψ₀ u₀ : H) (h t₀ : ℝ) :
    dissInitEnergy f ψ₀ u₀ 0 h t₀ = ‖ψ₀ - u₀‖ := by
  rw [dissInitEnergy_def]; simp [Real.sqrt_sq (norm_nonneg _)]

lemma norm_sub_le_dissInitEnergy (f : ℝ → H → H) (ψ₀ u₀ : H) (ζ h t₀ : ℝ) :
    ‖ψ₀ - u₀‖ ≤ dissInitEnergy f ψ₀ u₀ ζ h t₀ := by
  rw [dissInitEnergy_def]; conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (ψ₀ - u₀))]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

end DissEnergyDef

variable {𝕜 P H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma re_inner_smul_real_right (x y : H) (r : ℝ) :
    RCLike.re ⟪x, r • y⟫_𝕜 = r * RCLike.re ⟪x, y⟫_𝕜 := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_real_right, RCLike.smul_re]

/-- Global error bound for the discretize-then-parametrize $\zeta$-method in the dissipative
regime `(diss)` (`ζ ∈ [0, 1 / 2]`, `s ∈ {1, 2}`, `RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ 0`):
for every `k ≤ N` with `(N : ℝ) * h ≤ T`, the error is bounded by
`dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 + T * (ρ / h + c_s * h ^ s)`. -/
theorem norm_globalStepError_le_discrOpt_diss
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {s : ℕ} {ζ T h : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hT : 0 < T) (hh : 0 < h)
    (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Set.Icc 0 (1 / 2)) (hmid : s = 2 → ζ = 1 / 2)
    (hdiss : ∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ 0)
    (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) :
    ‖globalStepError ψ u h θ k‖ ≤
      dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 +
        T * (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ) θ N / h +
          zetaTimeConst s ζ T ψ * h ^ s) := by
  let rStep : ℕ → P → H := fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ
  let ρ : ℝ := maxResidualNorm rStep θ N
  let cs : ℝ := zetaTimeConst s ζ T ψ
  let B : ℝ := ρ + cs * h ^ (s + 1)
  let E : ℕ → ℝ := fun j ↦ dissInitEnergy f (ψ (timeGrid h j)) (u (θ j)) ζ h (timeGrid h j)
  have hB_nonneg : 0 ≤ B := add_nonneg (maxResidualNorm_nonneg rStep θ N)
    (mul_nonneg (zetaTimeConst_nonneg s ζ T ψ) (by positivity))
  have hζ1 : 0 ≤ 1 - ζ := by linarith [hζ.2]
  have hrec : ∀ j < k, E (j + 1) ≤ 1 * E j + B := by
    intro j hj
    rw [one_mul]
    have hbud := step_local_add_res_le (u := u) (θ := θ) hT hh hs hmid hψ hf hN hk hj
    let ε_curr := globalStepError ψ u h θ j
    let ε_next := globalStepError ψ u h θ (j + 1)
    let Δf_curr := f (timeGrid h j) (ψ (timeGrid h j)) - f (timeGrid h j) (u (θ j))
    let Δf_next := f (timeGrid h (j + 1)) (ψ (timeGrid h (j + 1))) -
      f (timeGrid h (j + 1)) (u (θ (j + 1)))
    let e_j := zetaLocalError f ψ ζ h (timeGrid h j)
    let r_j := rStep j (θ (j + 1))
    have hrearr : ε_next - ((1 - ζ) * h) • Δf_next = ε_curr + (ζ * h) • Δf_curr + e_j - r_j := by
      dsimp only [ε_curr, ε_next, Δf_curr, Δf_next, e_j, r_j]
      rw [globalStepError_succ_discrOpt f ψ u ζ h θ j]; abel
    have htri : ‖ε_next - ((1 - ζ) * h) • Δf_next‖ ≤
        ‖ε_curr + (ζ * h) • Δf_curr‖ + ‖e_j‖ + ‖r_j‖ := by
      rw [hrearr]
      calc ‖ε_curr + (ζ * h) • Δf_curr + e_j - r_j‖
          ≤ ‖ε_curr + (ζ * h) • Δf_curr + e_j‖ + ‖r_j‖ := norm_sub_le _ _
        _ ≤ ‖ε_curr + (ζ * h) • Δf_curr‖ + ‖e_j‖ + ‖r_j‖ := by gcongr; exact norm_add_le _ _
    have hup : ‖ε_curr + (ζ * h) • Δf_curr‖ ≤ E j := by
      have hsq : ‖ε_curr + (ζ * h) • Δf_curr‖ ^ 2 ≤
          ‖ε_curr‖ ^ 2 + ζ ^ 2 * h ^ 2 * ‖Δf_curr‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := 𝕜) ε_curr ((ζ * h) • Δf_curr), re_inner_smul_real_right,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hζ.1 hh.le), inner_re_symm]
        have hnp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hζ.1 hh.le)
          (hdiss (timeGrid h j) (ψ (timeGrid h j)) (u (θ j)))
        rw [← globalStepError_def ψ u h θ j] at hnp
        dsimp only [ε_curr, Δf_curr]
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    have hlow : E (j + 1) ≤ ‖ε_next - ((1 - ζ) * h) • Δf_next‖ := by
      have hsq : ‖ε_next‖ ^ 2 + ζ ^ 2 * h ^ 2 * ‖Δf_next‖ ^ 2 ≤
          ‖ε_next - ((1 - ζ) * h) • Δf_next‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := 𝕜) ε_next (((1 - ζ) * h) • Δf_next), re_inner_smul_real_right,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hζ1 hh.le), inner_re_symm]
        have hnp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hζ1 hh.le)
          (hdiss (timeGrid h (j + 1)) (ψ (timeGrid h (j + 1))) (u (θ (j + 1))))
        rw [← globalStepError_def ψ u h θ (j + 1)] at hnp
        have htail : ζ ^ 2 * (h ^ 2 * ‖Δf_next‖ ^ 2) ≤ (1 - ζ) ^ 2 * (h ^ 2 * ‖Δf_next‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hζ.2]) (by positivity)
        dsimp only [ε_next, Δf_next] at htail ⊢
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg (ε_next - ((1 - ζ) * h) • Δf_next))]
      exact Real.sqrt_le_sqrt hsq
    dsimp only [B, ρ, cs, e_j, r_j, rStep] at hbud htri ⊢; linarith
  have hiter := affine_rec_le_geom_sum E zero_le_one k hrec
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at hiter
  rw [show E 0 = dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 by simp [E]] at hiter
  have hkT : (k : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans hN
  have hBh : B / h = ρ / h + cs * h ^ s := by
    dsimp only [B]; have hh_ne : h ≠ 0 := hh.ne'; rw [pow_succ]; field_simp
  calc ‖globalStepError ψ u h θ k‖
      ≤ E k := norm_sub_le_dissInitEnergy f (ψ (timeGrid h k)) (u (θ k)) ζ h (timeGrid h k)
    _ ≤ dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 + B * (k : ℝ) := hiter
    _ ≤ dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 + B * (T / h) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mpr hkT) hB_nonneg)
    _ = dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 + T * (ρ / h + cs * h ^ s) := by rw [← hBh]; ring

/-- Direct formulation of `norm_globalStepError_le_discrOpt_diss` over all steps
`0 ≤ t_{j+1} ≤ T` (`Nat.floor (T / h)`) for any index `k` with `((k + 1 : ℕ) : ℝ) * h ≤ T`. -/
theorem norm_sub_le_discrOpt_diss
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {s : ℕ} {ζ T h : ℝ} {θ : ℕ → P} {k : ℕ}
    (hT : 0 < T) (hh : 0 < h)
    (hs : s ∈ ({1, 2} : Set ℕ)) (hζ : ζ ∈ Set.Icc 0 (1 / 2)) (hmid : s = 2 → ζ = 1 / 2)
    (hdiss : ∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ 0)
    (hψ : ContDiffOn ℝ (s + 1 : ℕ) ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hk : ((k + 1 : ℕ) : ℝ) * h ≤ T) :
    ‖ψ (timeGrid h k) - u (θ k)‖ ≤
      dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 +
        T * (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ)
              θ (Nat.floor (T / h)) / h + zetaTimeConst s ζ T ψ * h ^ s) := by
  obtain ⟨hfl, hk_le⟩ := floor_step_bound hT hh hk
  exact norm_globalStepError_le_discrOpt_diss hT hh hs hζ hmid hdiss hψ hf hfl hk_le

/-- First-order (`s = 1`, `C^2` regularity) specialization of
`norm_globalStepError_le_discrOpt_diss` for `ζ ∈ [0, 1 / 2]`. -/
theorem norm_globalStepError_le_discrOpt_diss_firstOrder
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {ζ T h : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hT : 0 < T) (hh : 0 < h) (hζ : ζ ∈ Set.Icc 0 (1 / 2))
    (hdiss : ∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ 0)
    (hψ : ContDiffOn ℝ 2 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) :
    ‖globalStepError ψ u h θ k‖ ≤
      dissInitEnergy f (ψ 0) (u (θ 0)) ζ h 0 +
        T * (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f ζ h (timeGrid h j) (θ j) ϑ) θ N / h +
          firstOrderTimeConst ζ T ψ * h) := by
  simpa using norm_globalStepError_le_discrOpt_diss (u := u) (θ := θ) (s := 1) hT hh (by simp) hζ
    (by omega) hdiss hψ hf hN hk

/-- Second-order (`s = 2`, midpoint parameter `ζ = 1 / 2`, `C^3` regularity) specialization of
`norm_globalStepError_le_discrOpt_diss`. -/
theorem norm_globalStepError_le_discrOpt_diss_midpoint
    {f : ℝ → H → H} {ψ : ℝ → H} {u : P → H} {T h : ℝ} {θ : ℕ → P} {N k : ℕ}
    (hT : 0 < T) (hh : 0 < h)
    (hdiss : ∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_𝕜 ≤ 0)
    (hψ : ContDiffOn ℝ 3 ψ (Set.Icc 0 T))
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 T) t)
    (hN : (N : ℝ) * h ≤ T) (hk : k ≤ N) :
    ‖globalStepError ψ u h θ k‖ ≤
      dissInitEnergy f (ψ 0) (u (θ 0)) (1 / 2) h 0 +
        T * (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f (1 / 2) h (timeGrid h j) (θ j) ϑ)
              θ N / h + midpointThirdOrderConst T ψ * h ^ 2) := by
  have hζ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) := ⟨by norm_num, le_rfl⟩
  simpa using norm_globalStepError_le_discrOpt_diss (u := u) (θ := θ) (s := 2) (ζ := 1 / 2) hT hh
    (by simp) hζ (fun _ ↦ rfl) hdiss hψ hf hN hk

end DissRegime

/-! ### Non-Vacuous Gaussian Trajectory Realization on `Lp ℂ 2 volume` -/

section LpGaussianWitness

/-- Concrete realization on `MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)` of a nonzero decaying
Gaussian trajectory `ψ(t) = exp(-t) • ψ_gauss` solving `ψ'(t) = -ψ(t)` and simultaneously
satisfying the Lipschitz `(Lip)` (`lam = 1`), strictly dissipative one-sided Lipschitz `(os-Lip)`
(`ℓ = -1`), and dissipative midpoint `(diss)` (`ζ = 1 / 2`, `s = 2`) error bounds with residual-
minimizing parametric sequences and nonzero initial error. -/
theorem exists_lp_gaussian_discrOpt_error_bounds :
    ∃ (f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
      (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (u : ℝ → Lp ℂ 2 (volume : Measure ℝ))
      (θ_imp θ_mid : ℕ → ℝ),
      ψ 0 ≠ 0 ∧ ψ 0 ≠ u (θ_imp 0) ∧ ψ 0 ≠ u (θ_mid 0) ∧
      (∀ t x y, ‖f t x - f t y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_ℂ ≤ (-1 : ℝ) * ‖x - y‖ ^ 2) ∧
      (∀ t x y, RCLike.re ⟪f t x - f t y, x - y⟫_ℂ ≤ 0) ∧ ContDiff ℝ 3 ψ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 1) t) ∧
      (∀ j, IsResidualMinStep
        (discrOptResidual u f 0 (1 / 4) (timeGrid (1 / 4) j) (θ_imp j)) Set.univ (θ_imp (j + 1))) ∧
      (∀ j, IsResidualMinStep
        (discrOptResidual u f (1 / 2) (1 / 4) (timeGrid (1 / 4) j) (θ_mid j))
        Set.univ (θ_mid (j + 1))) ∧
      (∀ k ≤ 4, ‖globalStepError ψ u (1 / 4) θ_imp k‖ ≤
        osLipInitFactor (-1) 1 * ‖ψ 0 - u (θ_imp 0)‖ + osLipErrorFactor (-1) 1 *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f 0 (1 / 4) (timeGrid (1 / 4) j)
              (θ_imp j) ϑ) θ_imp 4 / (1 / 4) + firstOrderTimeConst 0 1 ψ * (1 / 4))) ∧
      (∀ k ≤ 4, ‖globalStepError ψ u (1 / 4) θ_mid k‖ ≤
        Real.exp (2 * 1 * 1) * ‖ψ 0 - u (θ_mid 0)‖ + (Real.exp (2 * 1 * 1) / 1) *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f (1 / 2) (1 / 4) (timeGrid (1 / 4) j)
              (θ_mid j) ϑ) θ_mid 4 / (1 / 4) + midpointThirdOrderConst 1 ψ * (1 / 4) ^ 2)) ∧
      (∀ k ≤ 4, ‖globalStepError ψ u (1 / 4) θ_mid k‖ ≤
        dissInitEnergy f (ψ 0) (u (θ_mid 0)) (1 / 2) (1 / 4) 0 + 1 *
          (maxResidualNorm (fun j ϑ ↦ discrOptResidual u f (1 / 2) (1 / 4) (timeGrid (1 / 4) j)
              (θ_mid j) ϑ) θ_mid 4 / (1 / 4) + midpointThirdOrderConst 1 ψ * (1 / 4) ^ 2)) := by
  let f : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun _ v ↦ -v
  let ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun t ↦ Real.exp (-t) • lpGaussianVec
  let u : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun a ↦ a • lpGaussianVec
  let θ_imp : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ j
  let θ_mid : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * (7 / 9 : ℝ) ^ j
  have hinit_ne : ψ 0 ≠ u (1 / 2) := by
    intro heq
    have hsub : ((1 : ℝ) - 1 / 2) • lpGaussianVec = 0 := by
      rw [sub_smul, one_smul]; simpa [ψ, u] using sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hsub with hnum | hvec
    · norm_num at hnum
    · exact lpGaussianVec_ne_zero hvec
  have hLip : ∀ t (x y : Lp ℂ 2 (volume : Measure ℝ)), ‖f t x - f t y‖ ≤ 1 * ‖x - y‖ := by
    intro _ x y; dsimp only [f]; rw [one_mul, show -x - -y = -(x - y) by abel, norm_neg]
  have hosLip : ∀ t (x y : Lp ℂ 2 (volume : Measure ℝ)),
      RCLike.re ⟪f t x - f t y, x - y⟫_ℂ ≤ (-1 : ℝ) * ‖x - y‖ ^ 2 := by
    intro _ x y; dsimp only [f]
    rw [show -x - -y = -(x - y) by abel, inner_neg_left, map_neg,
      inner_self_eq_norm_sq (𝕜 := ℂ)]; linarith
  have hdiss : ∀ t (x y : Lp ℂ 2 (volume : Measure ℝ)),
      RCLike.re ⟪f t x - f t y, x - y⟫_ℂ ≤ 0 := fun t x y ↦
    (hosLip t x y).trans (by nlinarith [sq_nonneg ‖x - y‖])
  have hψ_smooth : ContDiff ℝ 3 ψ := ((contDiff_id.neg).exp).smul contDiff_const
  have hf_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc 0 1) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    have hsmul : HasDerivAt ψ ((-Real.exp (-t)) • lpGaussianVec) t :=
      hexp.smul_const lpGaussianVec
    rw [neg_smul] at hsmul; exact hsmul.hasDerivWithinAt
  have himp_min : ∀ j, IsResidualMinStep
      (discrOptResidual u f 0 (1 / 4) (timeGrid (1 / 4) j) (θ_imp j))
      Set.univ (θ_imp (j + 1)) := fun j ↦ by
    refine isResidualMinStep_of_eq_zero (Set.mem_univ _) ?_
    rw [discrOptResidual_zero]; dsimp only [u, f, θ_imp]
    rw [smul_neg, sub_neg_eq_add, smul_smul, ← sub_smul, ← add_smul,
      show 1 / 2 * (4 / 5 : ℝ) ^ (j + 1) - 1 / 2 * (4 / 5 : ℝ) ^ j +
        1 / 4 * (1 / 2 * (4 / 5 : ℝ) ^ (j + 1)) = 0 by ring, zero_smul]
  have hmid_min : ∀ j, IsResidualMinStep
      (discrOptResidual u f (1 / 2) (1 / 4) (timeGrid (1 / 4) j) (θ_mid j))
      Set.univ (θ_mid (j + 1)) := fun j ↦ by
    refine isResidualMinStep_of_eq_zero (Set.mem_univ _) ?_
    rw [discrOptResidual_def]; dsimp only [u, f, θ_mid]
    simp only [smul_smul, ← neg_smul, ← add_smul, ← sub_smul]
    rw [show 1 / 2 * (7 / 9 : ℝ) ^ (j + 1) - 1 / 2 * (7 / 9 : ℝ) ^ j -
        1 / 4 * (1 / 2 * -(1 / 2 * (7 / 9 : ℝ) ^ j) +
          (1 - 1 / 2) * -(1 / 2 * (7 / 9 : ℝ) ^ (j + 1))) = 0 by ring, zero_smul]
  refine ⟨f, ψ, u, θ_imp, θ_mid, by simpa [ψ] using lpGaussianVec_ne_zero,
    by simpa [θ_imp] using hinit_ne, by simpa [θ_mid] using hinit_ne,
    hLip, hosLip, hdiss, hψ_smooth, hf_ode, himp_min, hmid_min, ?_, ?_, ?_⟩
  · exact fun k hk ↦ norm_globalStepError_le_discrOpt_osLip (𝕜 := ℂ) zero_lt_one (by norm_num)
      (by norm_num) hosLip (hψ_smooth.contDiffOn.of_le (by norm_num)) hf_ode (by norm_num) hk
  · exact fun k hk ↦ norm_globalStepError_le_discrOpt_lip_midpoint zero_lt_one (by norm_num)
      zero_lt_one one_lt_two (by norm_num) hLip hψ_smooth.contDiffOn hf_ode (by norm_num) hk
  · exact fun k hk ↦ norm_globalStepError_le_discrOpt_diss_midpoint (𝕜 := ℂ) zero_lt_one
      (by norm_num) hdiss hψ_smooth.contDiffOn hf_ode (by norm_num) hk

end LpGaussianWitness

end Papers.arxiv_2607_15086
