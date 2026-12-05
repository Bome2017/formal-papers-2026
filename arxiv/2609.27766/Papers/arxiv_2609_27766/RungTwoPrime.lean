module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.RungTwo

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Rung `2'` (`L log L` Moment) and Optional Crash-Only Majorant

This module formalizes Remarks `rem:rung2prime` and `rem:optional` from Section 4.2 (`sec:rung2`)
and Appendix A.6 (`app:rung2`) of Patrick Forré, *Type-II Error Bounds for Test Supermartingales
from Lower-Tail Hypotheses* (`arXiv:2609.27766v1`):

1. **Rung `2'`: `L log L` winning-side moment** (`rem:rung2prime`): truncation majorant
   `ψ_n(s; T) = m_{1,n} T / 2 * s^2 + M_n / log T * s + K_n s^2 / (a (a - s))` on `[0, a)` for
   `T > 1` under `E[(L_n - c_n)_+ | ℱ_n] ≤ m_{1,n}` and
   `E[(L_n - c_n)_+ log⁺((L_n - c_n)_+) | ℱ_n] ≤ M_n`, yielding
   `γ̄_t(α) ≤ γ_t(α) ≤ exp(-((1 - ϑ) / 2) s_ϑ Δ_t)` for every `ϑ ∈ (0, 1)`.
2. **Optional crash-only majorant and pointwise minimum** (`rem:optional`):
   `tilde ψ_n(s) = log(1 + K_n s / (a - s))` on `[0, a)` from the crash tail alone, its derivative
   `K_n / a` at `0⁺`, and stability of `IsMajorant` under pointwise `min`.
3. **Joint non-vacuity witness**: `exists_nontrivial_isCrashLLogLHyp_witness` constructs an explicit
   non-degenerate i.i.d. likelihood-ratio process on `ℕ → Bool` simultaneously witnessing
   `IsLocallyAbsCont`, `IsBettingSequence`, `IsDriftCertificate`, `IsCrashLLogLHyp`, positive
   parameters `a, c, K, m1, M > 0`, `isMajorant_rung2Prime`, Ville's type-I guarantee, and a
   nontrivial `< 1` Rung `2'` type-II bound.

## Main declarations

* `Papers.«arxiv-2609.27766».IsCrashLLogLHyp`, `Papers.«arxiv-2609.27766».rung2PrimeMajorant`,
  `Papers.«arxiv-2609.27766».isMajorant_rung2Prime`,
  `Papers.«arxiv-2609.27766».rung2PrimeAggregate`, `Papers.«arxiv-2609.27766».rung2PrimeTilt`,
  `Papers.«arxiv-2609.27766».rung2Prime_typeII_bound`,
  `Papers.«arxiv-2609.27766».exists_nontrivial_isCrashLLogLHyp_witness` (`rem:rung2prime`).
* `Papers.«arxiv-2609.27766».crashOptionalMajorant`,
  `Papers.«arxiv-2609.27766».isMajorant_crashOptional`,
  `Papers.«arxiv-2609.27766».hasDerivAt_crashOptionalMajorant`,
  `Papers.«arxiv-2609.27766».IsMajorant.min` (`rem:optional`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### 1. Rung `2'`: an `L log L` winning-side moment (`rem:rung2prime`) -/

section Rung2Prime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Rung `2'` hypothesis: crash tail and `L log L` winning-side moment** (`rem:rung2prime`):
`IsCrashTail E c a K ℱ P₁` together with predictable `m_{1,n}, M_n ≥ 0` bounding
`E_{P₁}[(L_n - c_n)_+ | ℱ_n] ≤ m_{1,n}` and
`E_{P₁}[(L_n - c_n)_+ log⁺((L_n - c_n)_+) | ℱ_n] ≤ M_n` `P₁`-a.s. -/
def IsCrashLLogLHyp (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a : ℝ) (K m1 M : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) : Prop :=
  IsCrashTail E c a K ℱ P₁ ∧
    (∀ n : ℕ, Measurable[ℱ n] (m1 n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ m1 n ω) ∧
    (∀ n : ℕ, Measurable[ℱ n] (M n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ M n ω) ∧
    (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal (max (logIncrementReal E n ω - c n ω) 0) | ℱ n]
      ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (m1 n ω)) ∧
    (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal
        (max (logIncrementReal E n ω - c n ω) 0 *
          max (Real.log (max (logIncrementReal E n ω - c n ω) 0)) 0) | ℱ n]
      ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (M n ω))

/-- Definitional unfolding of `IsCrashLLogLHyp`. -/
theorem isCrashLLogLHyp_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (a : ℝ) (K m1 M : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) :
    IsCrashLLogLHyp E c a K m1 M ℱ P₁ =
      (IsCrashTail E c a K ℱ P₁ ∧
        (∀ n : ℕ, Measurable[ℱ n] (m1 n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ m1 n ω) ∧
        (∀ n : ℕ, Measurable[ℱ n] (M n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ M n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal (max (logIncrementReal E n ω - c n ω) 0) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (m1 n ω)) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal
            (max (logIncrementReal E n ω - c n ω) 0 *
              max (Real.log (max (logIncrementReal E n ω - c n ω) 0)) 0) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (M n ω))) := by
  rfl

/-- Characterization of `IsCrashLLogLHyp`. -/
@[simp]
theorem isCrashLLogLHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K m1 M : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsCrashLLogLHyp E c a K m1 M ℱ P₁ ↔
      IsCrashTail E c a K ℱ P₁ ∧
        (∀ n : ℕ, Measurable[ℱ n] (m1 n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ m1 n ω) ∧
        (∀ n : ℕ, Measurable[ℱ n] (M n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ M n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal (max (logIncrementReal E n ω - c n ω) 0) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (m1 n ω)) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal
            (max (logIncrementReal E n ω - c n ω) 0 *
              max (Real.log (max (logIncrementReal E n ω - c n ω) 0)) 0) | ℱ n]
          ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (M n ω)) := by
  rfl

/-- Truncated rung-`2'` majorant (`rem:rung2prime`):
`ψ_n(s; T) = m_{1,n} T / 2 * s^2 + M_n / log T * s + K_n s^2 / (a (a - s))` on `[0, a)`
for `T > 1`. -/
noncomputable def rung2PrimeMajorant (a : ℝ) (K m1 M : ℕ → Ω → ℝ) (T : ℝ)
    (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (m1 n ω * T / 2 * s ^ 2 + M n ω / Real.log T * s +
    K n ω * s ^ 2 / (a * (a - s)))

/-- Definitional unfolding of `rung2PrimeMajorant`. -/
theorem rung2PrimeMajorant_def (a : ℝ) (K m1 M : ℕ → Ω → ℝ) (T : ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung2PrimeMajorant a K m1 M T n s ω =
      ENNReal.ofReal (m1 n ω * T / 2 * s ^ 2 + M n ω / Real.log T * s +
        K n ω * s ^ 2 / (a * (a - s))) := by
  rfl

private lemma exp_neg_sub_one_add_le_trunc_llogl {T s v : ℝ} (hT : 1 < T) (hs0 : 0 ≤ s)
    (hv : 0 ≤ v) :
    Real.exp (-s * v) - 1 + s * v ≤
      T / 2 * s ^ 2 * v + (s / Real.log T) * (v * max (Real.log v) 0) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hterm2_nn : 0 ≤ (s / Real.log T) * (v * max (Real.log v) 0) :=
    mul_nonneg (div_nonneg hs0 hlogT.le) (mul_nonneg hv (le_max_right _ _))
  rcases le_total v T with hvT | hvT
  · have hq := exp_neg_sub_one_add_le_sq_div_two (mul_nonneg hs0 hv)
    rw [show -(s * v) = -s * v by ring] at hq
    have hsq : (s * v) ^ 2 / 2 ≤ T / 2 * s ^ 2 * v := by
      have : s ^ 2 * v * v ≤ s ^ 2 * v * T :=
        mul_le_mul_of_nonneg_left hvT (mul_nonneg (sq_nonneg s) hv)
      linarith [show (s * v) ^ 2 / 2 = s ^ 2 * v * v / 2 by ring,
        show T / 2 * s ^ 2 * v = s ^ 2 * v * T / 2 by ring]
    linarith
  · have hv1 : 1 < v := lt_of_lt_of_le hT hvT
    have hlogv : Real.log T ≤ Real.log v := Real.log_le_log (by linarith) hvT
    have hmax_log : max (Real.log v) 0 = Real.log v := max_eq_left (by linarith)
    have h1_le : 1 ≤ Real.log v / Real.log T := (one_le_div hlogT).mpr hlogv
    have hexp_le : Real.exp (-s * v) - 1 + s * v ≤ s * v := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -s * v ≤ 0)]
    have hlin : s * v ≤ (s / Real.log T) * (v * max (Real.log v) 0) := by
      rw [hmax_log]
      calc
        s * v = (s * v) * 1 := by ring
        _ ≤ (s * v) * (Real.log v / Real.log T) :=
              mul_le_mul_of_nonneg_left h1_le (mul_nonneg hs0 hv)
        _ = (s / Real.log T) * (v * Real.log v) := by ring
    have hterm1_nn : 0 ≤ T / 2 * s ^ 2 * v := by positivity
    linarith

/-- **Majorant for rung `2'`** (`rem:rung2prime`): under `IsDriftCertificate` and
`IsCrashLLogLHyp`, for every `T > 1`, `rung2PrimeMajorant a K m1 M T` is a predictable majorant
on `sMax = ENNReal.ofReal a`. -/
theorem isMajorant_rung2Prime {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K m1 M : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hEmeas : ∀ n, Measurable (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (h : IsCrashLLogLHyp E c a K m1 M ℱ P₁)
    {T : ℝ} (hT : 1 < T) :
    IsMajorant E c (ENNReal.ofReal a) (rung2PrimeMajorant a K m1 M T) ℱ P₁ := by
  obtain ⟨hcrash, hm1m, hm1nn, hMm, hMnn, hm1bd, hMbd⟩ := h
  have ha0 : 0 < a := hcrash.a_pos
  have hlogT : 0 < Real.log T := Real.log_pos hT
  refine isMajorant_of_anchoredCondMGF_le (ENNReal.ofReal_pos.mpr ha0)
    (fun n s _ _ ↦ ?_) (fun n ω ↦ ?_) (fun n s hs0 hsa_enn ↦ ?_)
  · have hEq : rung2PrimeMajorant a K m1 M T n s =
        fun ω ↦ ENNReal.ofReal (m1 n ω * T / 2 * s ^ 2 + M n ω / Real.log T * s +
          K n ω * s ^ 2 / (a * (a - s))) := by
      ext ω; exact rung2PrimeMajorant_def a K m1 M T n s ω
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp
      ((((((hm1m n).mul_const T).div_const 2).mul_const _).add
        (((hMm n).div_const _).mul_const _)).add
          (((hcrash.measurable_K n).mul_const _).div_const _))
  · simp [rung2PrimeMajorant_def]
  · have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hsa_enn
    have has : 0 < a - s := sub_pos.mpr hsa
    let Y : Ω → ℝ := fun ω ↦ c n ω - logIncrementReal E n ω
    let V : Ω → ℝ := fun ω ↦ max (logIncrementReal E n ω - c n ω) 0
    let g : ℝ → ℝ := fun x ↦ s * (Real.exp (s * x) - 1)
    have hL_eq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal := by
      ext ω; exact logIncrementReal_def E n ω
    have hL_meas : Measurable (logIncrementReal E n) :=
      hL_eq ▸ measurable_ereal_toReal.comp (ENNReal.measurable_log.comp (hEmeas n))
    have hY_meas : Measurable Y := ((hc.measurable_pred n).mono (ℱ.le n) le_rfl).sub hL_meas
    have hV_meas : Measurable V :=
      (hL_meas.sub ((hc.measurable_pred n).mono (ℱ.le n) le_rfl)).max measurable_const
    have hVllog_meas : Measurable (fun ω ↦ V ω * max (Real.log (V ω)) 0) :=
      hV_meas.mul ((Real.measurable_log.comp hV_meas).max measurable_const)
    have hW1_meas : Measurable (fun ω ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hV_meas)
    have hW2_meas : Measurable
        (fun ω ↦ ENNReal.ofReal (s / Real.log T * (V ω * max (Real.log (V ω)) 0))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul hVllog_meas)
    have hint_eq : ∀ ω, ∫ x in (0 : ℝ)..(max (Y ω) 0), g x =
        Real.exp (s * max (Y ω) 0) - 1 - s * max (Y ω) 0 := fun ω ↦ by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) (max (Y ω) 0),
          HasDerivAt (fun t : ℝ ↦ Real.exp (s * t) - 1 - s * t) (g x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (s * t)) (s * Real.exp (s * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp
        have h2 : HasDerivAt (fun t : ℝ ↦ s * t) s x := by
          simpa using (hasDerivAt_id x).const_mul s
        convert (h1.sub_const 1).sub h2 using 1; dsimp [g]; ring
      have hcont : Continuous g := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      simp
    have hC_meas : Measurable (fun ω ↦ ENNReal.ofReal
        (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      simp_rw [hint_eq]
      have hYpos_meas : Measurable (fun ω ↦ max (Y ω) 0) := hY_meas.max measurable_const
      exact ENNReal.measurable_ofReal.comp
        (((Real.measurable_exp.comp (measurable_const.mul hYpos_meas)).sub measurable_const).sub
          (measurable_const.mul hYpos_meas))
    have hsplit_pt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * Y ω) - 1 - s * Y ω)) ≤ᵐ[P₁]
        (fun ω ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω) +
          ENNReal.ofReal (s / Real.log T * (V ω * max (Real.log (V ω)) 0)) +
          ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      refine ae_of_all P₁ fun ω ↦ ?_
      dsimp only
      rw [hint_eq]
      rcases le_total (Y ω) 0 with hY0 | hY0
      · have hV_eq : V ω = -Y ω := by
          dsimp [V]
          rw [show logIncrementReal E n ω - c n ω = -Y ω by dsimp [Y]; ring,
            max_eq_left (neg_nonneg.mpr hY0)]
        have hV_nn : 0 ≤ V ω := le_max_right (logIncrementReal E n ω - c n ω) 0
        have hC_eq : max (Y ω) 0 = 0 := max_eq_right hY0
        rw [hC_eq, mul_zero, Real.exp_zero, sub_self, sub_zero, ENNReal.ofReal_zero, add_zero,
          ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (div_nonneg hs0 hlogT.le) (mul_nonneg hV_nn (le_max_right _ _)))]
        refine ENNReal.ofReal_le_ofReal ?_
        have htr := exp_neg_sub_one_add_le_trunc_llogl hT hs0 hV_nn
        rw [hV_eq, show -s * -Y ω = s * Y ω by ring, show s * -Y ω = -s * Y ω by ring] at htr
        rw [hV_eq]
        linarith
      · have hV_eq : V ω = 0 := by
          dsimp [V]
          rw [show logIncrementReal E n ω - c n ω = -Y ω by dsimp [Y]; ring,
            max_eq_right (neg_nonpos.mpr hY0)]
        have hC_eq : max (Y ω) 0 = Y ω := max_eq_left hY0
        rw [hV_eq, hC_eq]
        simp
    have hsplit_cond := condLExp_mono (mΩ := ℱ n) hsplit_pt
    have hadd1 := condLExp_add_right
      (fun ω ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω) +
        ENNReal.ofReal (s / Real.log T * (V ω * max (Real.log (V ω)) 0)))
      hC_meas.aemeasurable (mΩ := ℱ n) (P := P₁)
    have hadd2 := condLExp_add_right
      (fun ω ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω))
      hW2_meas.aemeasurable (mΩ := ℱ n) (P := P₁)
    have h1_cond : P₁⁻[fun ω ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω) | ℱ n] ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (m1 n ω * T / 2 * s ^ 2) := by
      have hfactor : (fun ω ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω)) =
          fun ω ↦ ENNReal.ofReal (T / 2 * s ^ 2) * ENNReal.ofReal (V ω) := by
        ext ω; rw [ENNReal.ofReal_mul (by positivity)]
      rw [hfactor]
      have hsm := condLExp_smul (P := P₁) (mΩ := ℱ n) (fun ω ↦ ENNReal.ofReal (V ω))
        (ENNReal.measurable_ofReal.comp hV_meas).aemeasurable (ENNReal.ofReal (T / 2 * s ^ 2))
      filter_upwards [hsm, hm1bd n] with ω hsmω hm1ω
      calc
        P₁⁻[fun ω' ↦ ENNReal.ofReal (T / 2 * s ^ 2) * ENNReal.ofReal (V ω') | ℱ n] ω
            = ENNReal.ofReal (T / 2 * s ^ 2) * P₁⁻[fun ω' ↦ ENNReal.ofReal (V ω') | ℱ n] ω :=
              hsmω
        _ ≤ ENNReal.ofReal (T / 2 * s ^ 2) * ENNReal.ofReal (m1 n ω) := mul_le_mul_right hm1ω _
        _ = ENNReal.ofReal (m1 n ω * T / 2 * s ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have h2_cond : P₁⁻[fun ω ↦ ENNReal.ofReal
          (s / Real.log T * (V ω * max (Real.log (V ω)) 0)) | ℱ n] ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (M n ω / Real.log T * s) := by
      have hfactor : (fun ω ↦ ENNReal.ofReal
            (s / Real.log T * (V ω * max (Real.log (V ω)) 0))) =
          fun ω ↦ ENNReal.ofReal (s / Real.log T) *
            ENNReal.ofReal (V ω * max (Real.log (V ω)) 0) := by
        ext ω; rw [ENNReal.ofReal_mul (div_nonneg hs0 hlogT.le)]
      rw [hfactor]
      have hsm := condLExp_smul (P := P₁) (mΩ := ℱ n)
        (fun ω ↦ ENNReal.ofReal (V ω * max (Real.log (V ω)) 0))
        (ENNReal.measurable_ofReal.comp hVllog_meas).aemeasurable
        (ENNReal.ofReal (s / Real.log T))
      filter_upwards [hsm, hMbd n] with ω hsmω hMω
      calc
        P₁⁻[fun ω' ↦ ENNReal.ofReal (s / Real.log T) *
              ENNReal.ofReal (V ω' * max (Real.log (V ω')) 0) | ℱ n] ω
            = ENNReal.ofReal (s / Real.log T) *
                P₁⁻[fun ω' ↦ ENNReal.ofReal (V ω' * max (Real.log (V ω')) 0) | ℱ n] ω := hsmω
        _ ≤ ENNReal.ofReal (s / Real.log T) * ENNReal.ofReal (M n ω) := mul_le_mul_right hMω _
        _ = ENNReal.ofReal (M n ω / Real.log T * s) := by
              rw [← ENNReal.ofReal_mul (div_nonneg hs0 hlogT.le)]; congr 1; ring
    have ⟨hg_exp, hg_val⟩ := integral_crash_rung2 hs0 hsa
    have hg_cont : Continuous g := by fun_prop
    have hcrash_cond := condLExp_layercake_le_of_crashTail hEmeas hc.measurable_pred
      (fun k ↦ hc.ae_pos hEmeas k) hE_lt hcrash n
      hg_cont.measurable
      (fun x hx ↦ mul_nonneg hs0 (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs0 hx.le))))
      (fun y _ ↦ hg_cont.intervalIntegrable 0 y) hg_exp
    have hmgf := anchoredCondMGF_le_one_add_condLExp_rem hEmeas hE_lt hc n hs0
    filter_upwards [hmgf, hsplit_cond, hadd1, hadd2, h1_cond, h2_cond, hcrash_cond] with
        ω h1 h2 h3a h3b h4 h5 h6
    have h2' : P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * Y ω') - 1 - s * Y ω') | ℱ n] ω ≤
        ENNReal.ofReal (m1 n ω * T / 2 * s ^ 2) +
          ENNReal.ofReal (M n ω / Real.log T * s) +
          ENNReal.ofReal (K n ω * (s ^ 2 / (a * (a - s)))) := by
      have h3a' : P₁⁻[fun ω' ↦ (ENNReal.ofReal (T / 2 * s ^ 2 * V ω') +
            ENNReal.ofReal (s / Real.log T * (V ω' * max (Real.log (V ω')) 0))) +
          ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω =
        P₁⁻[fun ω' ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω') +
            ENNReal.ofReal (s / Real.log T * (V ω' * max (Real.log (V ω')) 0)) | ℱ n] ω +
          P₁⁻[fun ω' ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω := h3a
      have h3b' : P₁⁻[fun ω' ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω') +
            ENNReal.ofReal (s / Real.log T * (V ω' * max (Real.log (V ω')) 0)) | ℱ n] ω =
        P₁⁻[fun ω' ↦ ENNReal.ofReal (T / 2 * s ^ 2 * V ω') | ℱ n] ω +
          P₁⁻[fun ω' ↦ ENNReal.ofReal
            (s / Real.log T * (V ω' * max (Real.log (V ω')) 0)) | ℱ n] ω := h3b
      rw [← hg_val]
      exact (h2.trans_eq (h3a'.trans (by rw [h3b']))).trans
        (add_le_add (add_le_add h4 h5) h6)
    have hnn1 : 0 ≤ m1 n ω * T / 2 * s ^ 2 := by
      have := hm1nn n ω; positivity
    have hnn2 : 0 ≤ M n ω / Real.log T * s := by
      have := hMnn n ω; positivity
    have hnn3 : 0 ≤ K n ω * s ^ 2 / (a * (a - s)) :=
      div_nonneg (mul_nonneg (hcrash.K_nonneg n ω) (sq_nonneg s)) (mul_pos ha0 has).le
    have hpsi_val : EReal.exp (rung2PrimeMajorant a K m1 M T n s ω : EReal) =
        ENNReal.ofReal (Real.exp (m1 n ω * T / 2 * s ^ 2 + M n ω / Real.log T * s +
          K n ω * s ^ 2 / (a * (a - s)))) := by
      rw [rung2PrimeMajorant_def, EReal.coe_ennreal_ofReal,
        max_eq_left (add_nonneg (add_nonneg hnn1 hnn2) hnn3), EReal.exp_coe]
    rw [hpsi_val]
    calc
      anchoredCondMGF P₁ ℱ E c n s ω
          ≤ 1 + P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * Y ω') - 1 - s * Y ω') | ℱ n] ω := h1
      _ ≤ 1 + (ENNReal.ofReal (m1 n ω * T / 2 * s ^ 2) +
            ENNReal.ofReal (M n ω / Real.log T * s) +
            ENNReal.ofReal (K n ω * (s ^ 2 / (a * (a - s))))) := add_le_add_right h2' 1
      _ = ENNReal.ofReal (1 + (m1 n ω * T / 2 * s ^ 2 + M n ω / Real.log T * s +
            K n ω * s ^ 2 / (a * (a - s)))) := by
            rw [← mul_div_assoc, ← ENNReal.ofReal_add hnn1 hnn2,
              ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (add_nonneg (add_nonneg hnn1 hnn2) hnn3)]
      _ ≤ ENNReal.ofReal (Real.exp (m1 n ω * T / 2 * s ^ 2 + M n ω / Real.log T * s +
            K n ω * s ^ 2 / (a * (a - s)))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp_le := Real.add_one_le_exp
              (m1 n ω * T / 2 * s ^ 2 + M n ω / Real.log T * s +
                K n ω * s ^ 2 / (a * (a - s)))
            linarith

/-- Rung `2'` deterministic aggregate at truncation level `T > 1`:
`Ψ(s; T) = m_1 T / 2 * s^2 + M / log T * s + K s^2 / (a (a - s))` on `[0, a)`. -/
noncomputable def rung2PrimeAggregate (a K m1 M T s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (m1 * T / 2 * s ^ 2 + M / Real.log T * s + K * s ^ 2 / (a * (a - s)))

/-- Definitional unfolding of `rung2PrimeAggregate`. -/
theorem rung2PrimeAggregate_def (a K m1 M T s : ℝ) :
    rung2PrimeAggregate a K m1 M T s =
      ENNReal.ofReal (m1 * T / 2 * s ^ 2 + M / Real.log T * s + K * s ^ 2 / (a * (a - s))) := by
  rfl

/-- Explicit admissible tilt `s_ϑ` of `rem:rung2prime` for `ϑ ∈ (0, 1)` (handling `m_1 = 0`,
`K = 0`, or `Δ = 0` cleanly while keeping `0 ≤ s_ϑ ≤ a / 2 < a`). -/
noncomputable def rung2PrimeTilt (a K m1 M Δ ϑ : ℝ) : ℝ :=
  min (if m1 = 0 then a / 2 else (1 - ϑ) * Δ / (2 * m1) * Real.exp (-M / (ϑ * Δ)))
    (min (if K = 0 then a / 2 else (1 - ϑ) * a ^ 2 * Δ / (8 * K)) (a / 2))

/-- Definitional unfolding of `rung2PrimeTilt`. -/
theorem rung2PrimeTilt_def (a K m1 M Δ ϑ : ℝ) :
    rung2PrimeTilt a K m1 M Δ ϑ =
      min (if m1 = 0 then a / 2 else (1 - ϑ) * Δ / (2 * m1) * Real.exp (-M / (ϑ * Δ)))
        (min (if K = 0 then a / 2 else (1 - ϑ) * a ^ 2 * Δ / (8 * K)) (a / 2)) := by
  rfl

/-- **Rung `2'` type-II error bound** (`rem:rung2prime`): under `IsDriftCertificate` and
`IsCrashLLogLHyp`, for deterministic aggregates `C`, `K_tot ≥ ∑_{k < t} K_k`,
`m1_tot ≥ ∑_{k < t} m_{1,k}`, `M_tot ≥ ∑_{k < t} M_k`, and any `ϑ ∈ (0, 1)`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-((1 - ϑ) / 2) * s_ϑ * Δ_t)`. -/
theorem rung2Prime_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K m1 M : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (h : IsCrashLLogLHyp E c a K m1 M ℱ P₁)
    {C Ktot m1tot Mtot : ℕ → ℝ} (hC0 : C 0 = 0) (hK0 : Ktot 0 = 0)
    (hm10 : m1tot 0 = 0) (hM0 : Mtot 0 = 0)
    (hK_nn : ∀ t, 0 ≤ Ktot t) (hm1_nn : ∀ t, 0 ≤ m1tot t) (hM_nn : ∀ t, 0 ≤ Mtot t)
    (hC_le : ∀ t, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω)
    (hK_le : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, K k ω ≤ Ktot t)
    (hm1_le : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, m1 k ω ≤ m1tot t)
    (hM_le : ∀ t, ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, M k ω ≤ Mtot t)
    (t : ℕ) {α ϑ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        Real.exp (-((1 - ϑ) / 2 *
          rung2PrimeTilt a (Ktot t) (m1tot t) (Mtot t) (deviation C α t) ϑ *
          deviation C α t)) := by
  have hEmeas : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (ℱ.le (n + 1)) le_rfl
  obtain ⟨hcrash, _, hm1nn_pt, _, hMnn_pt, _, _⟩ := isCrashLLogLHyp_iff.mp h
  have ha0 : 0 < a := hcrash.a_pos
  set Δ : ℝ := deviation C α t
  have hΔ_nn : 0 ≤ Δ := deviation_nonneg C α t
  have hK_t : 0 ≤ Ktot t := hK_nn t
  have hm1_t : 0 ≤ m1tot t := hm1_nn t
  have hM_t : 0 ≤ Mtot t := hM_nn t
  set s : ℝ := rung2PrimeTilt a (Ktot t) (m1tot t) (Mtot t) Δ ϑ
  have hs_nn : 0 ≤ s := by
    dsimp [s]
    refine le_min ?_ (le_min ?_ (half_pos ha0).le)
    · split_ifs
      · exact (half_pos ha0).le
      · exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) hΔ_nn) (by positivity))
          (Real.exp_pos _).le
    · split_ifs
      · exact (half_pos ha0).le
      · exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg a)) hΔ_nn)
          (by positivity)
  have hs_half : s ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsa : s < a := lt_of_le_of_lt hs_half (half_lt_self ha0)
  have hsur_nn : 0 ≤ (1 - ϑ) / 2 * s * Δ :=
    mul_nonneg (mul_nonneg (by linarith) hs_nn) hΔ_nn
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hseq := sequentialTypeII_le_fixedHorizonTypeII P₁ E t hα0 hα1
    have hfix_le1 : fixedHorizonTypeII P₁ E t α ≤ 1 := by
      rw [fixedHorizonTypeII_def]; exact measureReal_le_one
    refine ⟨hseq, ?_⟩
    rw [← hΔ0]
    simpa using hfix_le1
  -- For `Δ > 0`, pick truncation level `T > 1`:
  -- `exp(M / (ϑ Δ))` if `M > 0`, else `1 + 4 ϑ / (1 - ϑ)`.
  set T : ℝ := if Mtot t = 0 then 1 + 4 * ϑ / (1 - ϑ) else Real.exp (Mtot t / (ϑ * Δ))
  have hT : 1 < T := by
    dsimp [T]
    split_ifs with hM0_eq
    · have : 0 < 4 * ϑ / (1 - ϑ) := div_pos (by linarith) (by linarith)
      linarith
    · have hM_pos : 0 < Mtot t := lt_of_le_of_ne hM_t (Ne.symm hM0_eq)
      exact Real.one_lt_exp_iff.mpr (by positivity)
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hm := isMajorant_rung2Prime hEmeas hE_lt hc h hT
  have hagg : IsAggregate c (ENNReal.ofReal a) (rung2PrimeMajorant a K m1 M T) C
      (fun k ↦ rung2PrimeAggregate a (Ktot k) (m1tot k) (Mtot k) T) P₁ := by
    refine isAggregate_iff.mpr ⟨hC0,
      fun u ↦ by simp [rung2PrimeAggregate_def, hK0, hm10, hM0],
      fun k ↦ by simp [rung2PrimeAggregate_def], hC_le,
      fun k u hu0 hua_enn ↦ ?_⟩
    have hua : u < a := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hua_enn
    have hau : 0 < a - u := sub_pos.mpr hua
    filter_upwards [hK_le k, hm1_le k, hM_le k] with ω hKω hm1ω hMω
    have hsum_eq : ∑ j ∈ Finset.range k, rung2PrimeMajorant a K m1 M T j u ω =
        ENNReal.ofReal (∑ j ∈ Finset.range k,
          (m1 j ω * T / 2 * u ^ 2 + M j ω / Real.log T * u +
            K j ω * u ^ 2 / (a * (a - u)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · rfl
      · intro j _
        have := hm1nn_pt j ω; have := hMnn_pt j ω; have := hcrash.K_nonneg j ω
        positivity
    rw [hsum_eq, rung2PrimeAggregate_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range k, m1 j ω * T / 2 * u ^ 2 =
        (∑ j ∈ Finset.range k, m1 j ω) * T / 2 * u ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
    have h2 : ∑ j ∈ Finset.range k, M j ω / Real.log T * u =
        (∑ j ∈ Finset.range k, M j ω) / Real.log T * u := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
    have h3 : ∑ j ∈ Finset.range k, K j ω * u ^ 2 / (a * (a - u)) =
        (∑ j ∈ Finset.range k, K j ω) * u ^ 2 / (a * (a - u)) := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [h1, h2, h3]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm1ω (by linarith)) (by norm_num))
        (sq_nonneg u))
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hMω hlogT.le) hu0))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKω (sq_nonneg u))
        (mul_pos ha0 hau).le)
  have hmaster := master_typeII_bound_of_combined hE hE_lt hc.measurable_pred hm
    hagg.isCombinedAggregate t hα0 hα1
  have hterm12 : m1tot t * T / 2 * s ^ 2 + Mtot t / Real.log T * s ≤
      ((1 - ϑ) / 4 + ϑ) * s * Δ := by
    by_cases hM0_eq : Mtot t = 0
    · have hT_eq : T = 1 + 4 * ϑ / (1 - ϑ) := by simp [T, hM0_eq]
      have hterm2_zero : Mtot t / Real.log T * s = 0 := by rw [hM0_eq]; simp
      rw [hterm2_zero, add_zero]
      rcases eq_or_lt_of_le hm1_t with hm1_eq | hm1_pos
      · rw [← hm1_eq]; simp only [zero_mul, zero_div]
        exact mul_nonneg (mul_nonneg (by linarith) hs_nn) hΔ_pos.le
      · have hs_cap : s ≤ (1 - ϑ) * Δ / (2 * m1tot t) * Real.exp (-Mtot t / (ϑ * Δ)) := by
          simp [s, rung2PrimeTilt_def, hm1_pos.ne']
        rw [hM0_eq, neg_zero, zero_div, Real.exp_zero, mul_one] at hs_cap
        have hsT : m1tot t * T / 2 * s ≤ ((1 - ϑ) / 4 + ϑ) * Δ := by
          calc
            m1tot t * T / 2 * s
                ≤ m1tot t * (1 + 4 * ϑ / (1 - ϑ)) / 2 *
                    ((1 - ϑ) * Δ / (2 * m1tot t)) := by
                  rw [hT_eq]
                  exact mul_le_mul_of_nonneg_left hs_cap (by positivity)
            _ = ((1 - ϑ) / 4 + ϑ) * Δ := by
                  have h1ϑ : 1 - ϑ ≠ 0 := by linarith
                  field_simp [hm1_pos.ne', h1ϑ]; ring
        calc
          m1tot t * T / 2 * s ^ 2 = (m1tot t * T / 2 * s) * s := by ring
          _ ≤ (((1 - ϑ) / 4 + ϑ) * Δ) * s := mul_le_mul_of_nonneg_right hsT hs_nn
          _ = ((1 - ϑ) / 4 + ϑ) * s * Δ := by ring
    · have hT_eq : T = Real.exp (Mtot t / (ϑ * Δ)) := by simp [T, hM0_eq]
      have hM_pos : 0 < Mtot t := lt_of_le_of_ne hM_t (Ne.symm hM0_eq)
      have hterm1 : m1tot t * T / 2 * s ^ 2 ≤ (1 - ϑ) / 4 * s * Δ := by
        rcases eq_or_lt_of_le hm1_t with hm1_eq | hm1_pos
        · rw [← hm1_eq]; simp only [zero_mul, zero_div]
          exact mul_nonneg (mul_nonneg (by linarith) hs_nn) hΔ_pos.le
        · have hs_cap : s ≤ (1 - ϑ) * Δ / (2 * m1tot t) * Real.exp (-Mtot t / (ϑ * Δ)) := by
            simp [s, rung2PrimeTilt_def, hm1_pos.ne']
          have hsT : m1tot t * T / 2 * s ≤ (1 - ϑ) * Δ / 4 := by
            calc
              m1tot t * T / 2 * s
                  ≤ m1tot t * Real.exp (Mtot t / (ϑ * Δ)) / 2 *
                      ((1 - ϑ) * Δ / (2 * m1tot t) * Real.exp (-Mtot t / (ϑ * Δ))) := by
                    rw [hT_eq]
                    exact mul_le_mul_of_nonneg_left hs_cap (by positivity)
              _ = (1 - ϑ) * Δ / 4 *
                    (Real.exp (Mtot t / (ϑ * Δ)) * Real.exp (-Mtot t / (ϑ * Δ))) := by
                    field_simp [hm1_pos.ne']; ring
              _ = (1 - ϑ) * Δ / 4 := by
                    rw [← Real.exp_add, show Mtot t / (ϑ * Δ) + -Mtot t / (ϑ * Δ) = 0 by ring,
                      Real.exp_zero, mul_one]
          calc
            m1tot t * T / 2 * s ^ 2 = (m1tot t * T / 2 * s) * s := by ring
            _ ≤ ((1 - ϑ) * Δ / 4) * s := mul_le_mul_of_nonneg_right hsT hs_nn
            _ = (1 - ϑ) / 4 * s * Δ := by ring
      have hterm2 : Mtot t / Real.log T * s ≤ ϑ * s * Δ := by
        rw [hT_eq, Real.log_exp]
        have heq : Mtot t / (Mtot t / (ϑ * Δ)) * s = ϑ * s * Δ := by
          field_simp [hM_pos.ne', hϑ0.ne', hΔ_pos.ne']
        exact heq.le
      linarith
  have hterm3 : Ktot t * s ^ 2 / (a * (a - s)) ≤ (1 - ϑ) / 4 * s * Δ := by
    rcases eq_or_lt_of_le hK_t with hK_eq | hK_pos
    · rw [← hK_eq]; simp only [zero_mul, zero_div]
      exact mul_nonneg (mul_nonneg (by linarith) hs_nn) hΔ_pos.le
    · have hs_cap : s ≤ (1 - ϑ) * a ^ 2 * Δ / (8 * Ktot t) := by
        simp [s, rung2PrimeTilt_def, hK_pos.ne']
      have has_ge : a / 2 ≤ a - s := by linarith
      calc
        Ktot t * s ^ 2 / (a * (a - s)) ≤ Ktot t * s ^ 2 / (a * (a / 2)) := by gcongr
        _ = 2 * Ktot t * s / a ^ 2 * s := by field_simp [ha0.ne']
        _ ≤ 2 * Ktot t * s / a ^ 2 * ((1 - ϑ) * a ^ 2 * Δ / (8 * Ktot t)) :=
              mul_le_mul_of_nonneg_left hs_cap (by positivity)
        _ = (1 - ϑ) / 4 * s * Δ := by field_simp [ha0.ne', hK_pos.ne']; ring
  have hΨ_tr : (rung2PrimeAggregate a (Ktot t) (m1tot t) (Mtot t) T s).toReal =
      m1tot t * T / 2 * s ^ 2 + Mtot t / Real.log T * s +
        Ktot t * s ^ 2 / (a * (a - s)) := by
    rw [rung2PrimeAggregate_def, ENNReal.toReal_ofReal]
    have has : 0 < a - s := sub_pos.mpr hsa
    positivity
  have hle_rf := le_rateFun (sMax := ENNReal.ofReal a)
    (Ψ := rung2PrimeAggregate a (Ktot t) (m1tot t) (Mtot t) T) (x := Δ)
    hs_nn ((ENNReal.ofReal_lt_ofReal_iff ha0).mpr hsa) (by simp [rung2PrimeAggregate_def])
  have hsur : ENNReal.ofReal ((1 - ϑ) / 2 * s * Δ) ≤
      rateFun (ENNReal.ofReal a)
        (rung2PrimeAggregate a (Ktot t) (m1tot t) (Mtot t) T) Δ := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle_rf
    rw [hΨ_tr]
    linarith
  exact ⟨hmaster.1,
    hmaster.2.trans ((expNegRate_antitone hsur).trans_eq (expNegRate_ofReal hsur_nn))⟩

end Rung2Prime

/-! ### 2. Optional crash-only majorant and pointwise minimum (`rem:optional`) -/

section OptionalMajorant

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Optional crash-only majorant (`rem:optional`):
`tilde ψ_n(s) = log(1 + K_n s / (a - s))` on `[0, a)`, obtained without any upper-tail moment. -/
noncomputable def crashOptionalMajorant (a : ℝ) (K : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (1 + K n ω * s / (a - s)))

/-- Definitional unfolding of `crashOptionalMajorant`. -/
theorem crashOptionalMajorant_def (a : ℝ) (K : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    crashOptionalMajorant a K n s ω =
      ENNReal.ofReal (Real.log (1 + K n ω * s / (a - s))) := by
  rfl

/-- **Optional crash-only majorant** (`rem:optional`): under `IsDriftCertificate` and
`IsCrashTail`, `crashOptionalMajorant a K` is a predictable majorant on `sMax = ENNReal.ofReal a`
without requiring any winning-side moment assumption. -/
theorem isMajorant_crashOptional {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hEmeas : ∀ n, Measurable (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hcrash : IsCrashTail E c a K ℱ P₁) :
    IsMajorant E c (ENNReal.ofReal a) (crashOptionalMajorant a K) ℱ P₁ := by
  have ha0 : 0 < a := hcrash.a_pos
  refine isMajorant_of_anchoredCondMGF_le (ENNReal.ofReal_pos.mpr ha0)
    (fun n s _ _ ↦ ?_) (fun n ω ↦ ?_) (fun n s hs0 hsa_enn ↦ ?_)
  · have hEq : crashOptionalMajorant a K n s =
        fun ω ↦ ENNReal.ofReal (Real.log (1 + K n ω * s / (a - s))) := by
      ext ω; exact crashOptionalMajorant_def a K n s ω
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (measurable_const.add
        (((hcrash.measurable_K n).mul_const s).div_const (a - s))))
  · simp [crashOptionalMajorant_def]
  · have hsa : s < a := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hsa_enn
    have has : 0 < a - s := sub_pos.mpr hsa
    let Y : Ω → ℝ := fun ω ↦ c n ω - logIncrementReal E n ω
    let g : ℝ → ℝ := fun x ↦ s * Real.exp (s * x)
    have hpos := hc.ae_pos hEmeas n
    have hint_eq : ∀ ω, ∫ x in (0 : ℝ)..(max (Y ω) 0), g x =
        Real.exp (s * max (Y ω) 0) - 1 := fun ω ↦ by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) (max (Y ω) 0),
          HasDerivAt (fun t : ℝ ↦ Real.exp (s * t) - 1) (g x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (s * t)) (s * Real.exp (s * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp
        convert h1.sub_const 1 using 1
      have hcont : Continuous g := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      simp
    have hpt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)) ≤ᵐ[P₁]
        (fun ω ↦ 1 + ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      filter_upwards [hpos, hE_lt n] with ω hp hlt
      rw [rpow_neg_eq_ofReal_exp_logIncrementReal hp hlt s,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        show s * c n ω + -s * logIncrementReal E n ω = s * Y ω by dsimp [Y]; ring,
        hint_eq, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (Real.one_le_exp
          (mul_nonneg hs0 (le_max_right _ _))))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : Real.exp (s * Y ω) ≤ Real.exp (s * max (Y ω) 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hs0)
      linarith
    have hmono := condLExp_mono (mΩ := ℱ n) hpt
    have hC_meas : Measurable (fun ω ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω) 0), g x)) := by
      simp_rw [hint_eq]
      have hL_eq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal := by
        ext ω; exact logIncrementReal_def E n ω
      have hY_meas : Measurable Y := ((hc.measurable_pred n).mono (ℱ.le n) le_rfl).sub
        (hL_eq ▸ measurable_ereal_toReal.comp (ENNReal.measurable_log.comp (hEmeas n)))
      exact ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp (measurable_const.mul (hY_meas.max measurable_const))).sub
          measurable_const)
    have hadd := condLExp_add_right (fun _ : Ω ↦ (1 : ℝ≥0∞)) hC_meas.aemeasurable
      (mΩ := ℱ n) (P := P₁)
    have h1 : P₁⁻[(fun _ : Ω ↦ (1 : ℝ≥0∞)) | ℱ n] = 1 := condLExp_one (ℱ.le n) P₁
    have hg_int : IntegrableOn (fun x : ℝ ↦ g x * Real.exp (-a * x)) (Ioi 0) volume := by
      have hfun : (fun x : ℝ ↦ g x * Real.exp (-a * x)) =
          fun x : ℝ ↦ s * Real.exp (-(a - s) * x) := by
        ext x; dsimp [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hfun]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr has) 0).const_mul s
    have hg_val : ∫ x in Ioi (0 : ℝ), g x * Real.exp (-a * x) = s / (a - s) := by
      have hfun : (fun x : ℝ ↦ g x * Real.exp (-a * x)) =
          fun x : ℝ ↦ s * Real.exp (-(a - s) * x) := by
        ext x; dsimp [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hfun, integral_const_mul, integral_Ioi_exp_neg_mul has]
      ring
    have hg_cont : Continuous g := by fun_prop
    have hcrash_cond := condLExp_layercake_le_of_crashTail hEmeas hc.measurable_pred
      (fun k ↦ hc.ae_pos hEmeas k) hE_lt hcrash n
      hg_cont.measurable (fun x _ ↦ by dsimp [g]; positivity)
      (fun y _ ↦ hg_cont.intervalIntegrable 0 y) hg_int
    filter_upwards [hmono, hadd, hcrash_cond] with ω hmω haω hcω
    have hK_nn : 0 ≤ K n ω := hcrash.K_nonneg n ω
    have hterm_nn : 0 ≤ K n ω * s / (a - s) := div_nonneg (mul_nonneg hK_nn hs0) has.le
    have harg_pos : 0 < 1 + K n ω * s / (a - s) := by linarith
    have hlog_nn : 0 ≤ Real.log (1 + K n ω * s / (a - s)) := Real.log_nonneg (by linarith)
    have hpsi_val : EReal.exp (crashOptionalMajorant a K n s ω : EReal) =
        ENNReal.ofReal (1 + K n ω * s / (a - s)) := by
      rw [crashOptionalMajorant_def, EReal.coe_ennreal_ofReal, max_eq_left hlog_nn,
        EReal.exp_coe, Real.exp_log harg_pos]
    rw [anchoredCondMGF_def, hpsi_val]
    have haω' : P₁⁻[fun ω' ↦ 1 + ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω =
        1 + P₁⁻[fun ω' ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω := by
      change P₁⁻[(fun _ : Ω ↦ (1 : ℝ≥0∞)) +
        (fun ω' ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x)) | ℱ n] ω = _
      rw [haω, Pi.add_apply, h1, Pi.one_apply]
    rw [hg_val] at hcω
    calc
      P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * c n ω')) * E n ω' ^ (-s) | ℱ n] ω
          ≤ 1 + P₁⁻[fun ω' ↦ ENNReal.ofReal (∫ x in (0 : ℝ)..(max (Y ω') 0), g x) | ℱ n] ω :=
            hmω.trans_eq haω'
      _ ≤ 1 + ENNReal.ofReal (K n ω * (s / (a - s))) := add_le_add_right hcω 1
      _ = ENNReal.ofReal (1 + K n ω * s / (a - s)) := by
            rw [← mul_div_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hterm_nn]

/-- **Linear slope at the origin of the optional majorant** (`rem:optional`):
`tilde ψ_n'(0^+) = K_n / a`. -/
theorem hasDerivAt_crashOptionalMajorant {a K : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + K * s / (a - s))) (K / a) 0 := by
  have hnum : HasDerivAt (fun s : ℝ ↦ K * s) K 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul K
  have hden : HasDerivAt (fun s : ℝ ↦ a - s) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub a
  have hquot : HasDerivAt (fun s : ℝ ↦ K * s / (a - s)) (K / a) 0 := by
    convert hnum.div hden (by simpa using ha.ne') using 1
    field_simp [ha.ne']; ring
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + K * s / (a - s)) (K / a) 0 := by
    simpa using hquot.const_add 1
  have hlog := (Real.hasDerivAt_log (by simp : (1 : ℝ) + K * 0 / (a - 0) ≠ 0)).comp 0 hinner
  simpa [Function.comp_def] using hlog

/-- **Pointwise minimum preserves majorants** (`rem:optional`): if `ψ₁` and `ψ₂` are both
majorants on `[0, s_max)`, then `fun n s ω ↦ min (ψ₁ n s ω) (ψ₂ n s ω)` is also a majorant. -/
theorem IsMajorant.min {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ₁ ψ₂ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    (h₁ : IsMajorant E c sMax ψ₁ ℱ P₁) (h₂ : IsMajorant E c sMax ψ₂ ℱ P₁) :
    IsMajorant E c sMax (fun n s ω ↦ min (ψ₁ n s ω) (ψ₂ n s ω)) ℱ P₁ := by
  obtain ⟨hsMax, hm₁, hz₁, hb₁⟩ := isMajorant_iff.mp h₁
  obtain ⟨_, hm₂, hz₂, hb₂⟩ := isMajorant_iff.mp h₂
  refine isMajorant_iff.mpr ⟨hsMax,
    fun n s hs0 hs ↦ (hm₁ n s hs0 hs).min (hm₂ n s hs0 hs),
    fun n ω ↦ by simp [hz₁ n ω, hz₂ n ω],
    fun n s hs0 hs ↦ ?_⟩
  filter_upwards [hb₁ n s hs0 hs, hb₂ n s hs0 hs] with ω hω₁ hω₂
  rcases le_total (ψ₁ n s ω) (ψ₂ n s ω) with hle | hle
  · rw [min_eq_left hle]; exact hω₁
  · rw [min_eq_right hle]; exact hω₂

end OptionalMajorant

/-! ### 3. Joint non-vacuity witness for Rung `2'` (`IsCrashLLogLHyp`) -/

section Rung2PrimeWitness

private noncomputable def crashLLogLμ₀ : Measure Bool :=
  ENNReal.ofReal (1 / 10) • Measure.dirac true + ENNReal.ofReal (9 / 10) • Measure.dirac false

private noncomputable def crashLLogLμ₁ : Measure Bool :=
  ENNReal.ofReal (9 / 10) • Measure.dirac true + ENNReal.ofReal (1 / 10) • Measure.dirac false

private noncomputable def crashLLogLeStep (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then 9 else 1 / 9)

private noncomputable def crashLLogLE (n : ℕ) (ω : ℕ → Bool) : ℝ≥0∞ :=
  crashLLogLeStep (ω n)

private lemma isProbabilityMeasure_crashLLogLμ₀ : IsProbabilityMeasure crashLLogLμ₀ := by
  refine ⟨?_⟩
  simp only [crashLLogLμ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  norm_num

private lemma isProbabilityMeasure_crashLLogLμ₁ : IsProbabilityMeasure crashLLogLμ₁ := by
  refine ⟨?_⟩
  simp only [crashLLogLμ₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  norm_num

private lemma crashLLogLμ₁_ac_crashLLogLμ₀ : crashLLogLμ₁ ≪ crashLLogLμ₀ := by
  intro s hs0
  simp only [crashLLogLμ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_eq_zero, mul_eq_zero] at hs0
  have ht : true ∉ s := by
    intro hmem
    rcases hs0.1 with h1 | hd
    · exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h1
    · simp [Measure.dirac_apply_of_mem hmem] at hd
  have hf : false ∉ s := by
    intro hmem
    rcases hs0.2 with h9 | hd
    · exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne' h9
    · simp [Measure.dirac_apply_of_mem hmem] at hd
  have hs_empty : s = ∅ := by ext b; cases b <;> simp [ht, hf]
  rw [hs_empty, measure_empty]

private lemma lintegral_crashLLogLμ₀ (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂crashLLogLμ₀ =
      ENNReal.ofReal (1 / 10) * g true + ENNReal.ofReal (9 / 10) * g false := by
  simp [crashLLogLμ₀, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private lemma lintegral_crashLLogLμ₁ (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂crashLLogLμ₁ =
      ENNReal.ofReal (9 / 10) * g true + ENNReal.ofReal (1 / 10) * g false := by
  simp [crashLLogLμ₁, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private lemma crashLLogLE_pos (n : ℕ) (ω : ℕ → Bool) : 0 < crashLLogLE n ω := by
  dsimp [crashLLogLE, crashLLogLeStep]
  split_ifs <;> exact ENNReal.ofReal_pos.mpr (by norm_num)

private lemma crashLLogLE_lt_top (n : ℕ) (ω : ℕ → Bool) : crashLLogLE n ω < ⊤ :=
  ENNReal.ofReal_lt_top

private lemma logIncrementReal_crashLLogLE (n : ℕ) (ω : ℕ → Bool) :
    logIncrementReal crashLLogLE n ω = if ω n then Real.log 9 else -Real.log 9 := by
  rw [logIncrementReal_eq_real_log (crashLLogLE_pos n ω) (crashLLogLE_lt_top n ω)]
  dsimp [crashLLogLE, crashLLogLeStep]
  split_ifs
  · rw [ENNReal.toReal_ofReal (by norm_num)]
  · rw [ENNReal.toReal_ofReal (by norm_num), one_div, Real.log_inv]

private lemma three_halves_lt_log_nine : (3 / 2 : ℝ) < Real.log 9 := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hexp32 : Real.exp (3 / 2) < 9 := by
    have hpow : Real.exp (3 / 2) =
        Real.exp (1 / 2) * (Real.exp (1 / 2) * Real.exp (1 / 2)) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + (1 / 2 + 1 / 2) by norm_num, Real.exp_add, Real.exp_add]
    rw [hpow]
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 2 * 2 :=
      mul_le_mul hexp_half hexp_half (Real.exp_pos _).le (by norm_num)
    have hcube : Real.exp (1 / 2) * (Real.exp (1 / 2) * Real.exp (1 / 2)) ≤ 2 * (2 * 2) :=
      mul_le_mul hexp_half hsq (by positivity) (by norm_num)
    linarith
  calc
    (3 / 2 : ℝ) = Real.log (Real.exp (3 / 2)) := (Real.log_exp _).symm
    _ < Real.log 9 := Real.log_lt_log (Real.exp_pos _) hexp32

private lemma crashLLogL_iid_condLExp_eq_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {g : 𝒳 → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    (iidMeasure μ)⁻[fun ω ↦ g (ω n) | iidFiltration 𝒳 n] =ᵐ[iidMeasure μ]
      fun _ ↦ ∫⁻ x, g x ∂μ := by
  have hind : Indep (MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω n) inferInstance)
      (iidFiltration 𝒳 n) (iidMeasure μ) := by
    have hpi : iIndep
        (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → 𝒳 ↦ ω k) inferInstance)
        (iidMeasure μ) := by
      rw [iidMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id
    simpa [iidFiltration_apply, iSup_singleton] using indep_iSup_of_disjoint
      (fun k ↦ (measurable_pi_apply k).comap_le) hpi
      (by simp [Set.disjoint_singleton_left] : Disjoint ({n} : Set ℕ) {k : ℕ | k < n})
  have hmap_eval : (iidMeasure μ).map (fun ω : ℕ → 𝒳 ↦ ω n) = μ := by
    rw [iidMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) n
  refine (ae_eq_condLExp ((iidFiltration 𝒳).le n) (iidMeasure μ)
    (fun ω ↦ g (ω n)) measurable_const fun A hA ↦ ?_).symm
  rw [setLIntegral_const, ← lintegral_indicator ((iidFiltration 𝒳).le n A hA)]
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (measurable_pi_apply n).comap_le ((iidFiltration 𝒳).le n) hind
    (hg.comp (Measurable.of_comap_le le_rfl))
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA)
  have h_ind : A.indicator (fun ω : ℕ → 𝒳 ↦ g (ω n)) =
      fun ω ↦ (g ∘ fun f : ℕ → 𝒳 ↦ f n) ω * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have hmap : ∫⁻ x, g x ∂μ = ∫⁻ ω, (g ∘ fun f : ℕ → 𝒳 ↦ f n) ω ∂iidMeasure μ := by
    conv_lhs => rw [← hmap_eval]
    exact lintegral_map hg (measurable_pi_apply (X := fun _ : ℕ ↦ 𝒳) n)
  rw [h_ind, hmul, show A.indicator (fun _ ↦ (1 : ℝ≥0∞)) = A.indicator 1 from rfl,
    lintegral_indicator_one ((iidFiltration 𝒳).le n A hA), hmap, mul_comm]

/-- **Joint non-vacuity witness for Rung `2'`** (`rem:rung2prime`): on the genuine i.i.d.
two-point likelihood-ratio space `(ℕ → Bool)` (`μ₀ = (1/10, 9/10)`, `μ₁ = (9/10, 1/10)`,
`E_n ∈ {9, 1/9}`, `c_n ≡ 1/2`), all standing assumptions (`IsLocallyAbsCont`, `IsBettingSequence`,
`IsDriftCertificate`), the Rung `2'` hypothesis `IsCrashLLogLHyp` with strictly positive
parameters (`a > 0`, `c > 0`, `K > 0`, `m1 > 0`, `M > 0`), `isMajorant_rung2Prime`, Ville's
type-I bound, and a nontrivial `< 1` Rung `2'` type-II bound hold simultaneously without any
external assumptions. -/
theorem exists_nontrivial_isCrashLLogLHyp_witness :
    ∃ (P₀ P₁ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P₀) (_ : IsProbabilityMeasure P₁)
      (E : ℕ → (ℕ → Bool) → ℝ≥0∞) (c : ℕ → (ℕ → Bool) → ℝ) (a : ℝ)
      (K m1 M : ℕ → (ℕ → Bool) → ℝ),
      IsLocallyAbsCont P₁ P₀ (iidFiltration Bool) ∧
        IsBettingSequence E (iidFiltration Bool) P₀ ∧
        IsDriftCertificate E c (iidFiltration Bool) P₁ ∧
        IsCrashLLogLHyp E c a K m1 M (iidFiltration Bool) P₁ ∧
        (∀ n ω, E n ω < ⊤) ∧
        0 < a ∧
        (∀ n ω, 0 < c n ω ∧ 0 < K n ω ∧ 0 < m1 n ω ∧ 0 < M n ω) ∧
        (∀ n ω₁ ω₂, ω₁ n ≠ ω₂ n → E n ω₁ ≠ E n ω₂) ∧
        IsMajorant E c (ENNReal.ofReal a) (rung2PrimeMajorant a K m1 M 2)
          (iidFiltration Bool) P₁ ∧
        P₀.real {ω | rejectionTime E (1 / 2) ω < ⊤} ≤ 1 / 2 ∧
        sequentialTypeII P₁ E 4 (1 / 2) ≤ fixedHorizonTypeII P₁ E 4 (1 / 2) ∧
        fixedHorizonTypeII P₁ E 4 (1 / 2) < 1 := by
  have : IsProbabilityMeasure crashLLogLμ₀ := isProbabilityMeasure_crashLLogLμ₀
  have : IsProbabilityMeasure crashLLogLμ₁ := isProbabilityMeasure_crashLLogLμ₁
  let P₀ : Measure (ℕ → Bool) := iidMeasure crashLLogLμ₀
  let P₁ : Measure (ℕ → Bool) := iidMeasure crashLLogLμ₁
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  let E : ℕ → (ℕ → Bool) → ℝ≥0∞ := crashLLogLE
  let c : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1 / 2
  let a : ℝ := 1
  let K₀ : ℝ := Real.exp (Real.log 9 + 1 / 2)
  let m₁₀ : ℝ := 9 / 10 * (Real.log 9 - 1 / 2)
  let M₀ : ℝ := 9 / 10 * ((Real.log 9 - 1 / 2) * Real.log (Real.log 9 - 1 / 2))
  let K : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ K₀
  let m1 : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ m₁₀
  let M : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ M₀
  refine ⟨P₀, P₁, hP₀, hP₁, E, c, a, K, m1, M, ?_⟩
  have hlog9 : (3 / 2 : ℝ) < Real.log 9 := three_halves_lt_log_nine
  have hwin_gt1 : 1 < Real.log 9 - 1 / 2 := by linarith
  have hwin_pos : 0 < Real.log 9 - 1 / 2 := by linarith
  have hlogwin_pos : 0 < Real.log (Real.log 9 - 1 / 2) := Real.log_pos hwin_gt1
  have hK0_pos : 0 < K₀ := Real.exp_pos _
  have hm10_pos : 0 < m₁₀ := by dsimp [m₁₀]; positivity
  have hM0_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hLAC : IsLocallyAbsCont P₁ P₀ (iidFiltration Bool) :=
    isLocallyAbsCont_iidMeasure crashLLogLμ₁_ac_crashLLogLμ₀
  have hBet : IsBettingSequence E (iidFiltration Bool) P₀ := by
    refine isBettingSequence_iid (measurable_of_countable crashLLogLeStep) ?_
    rw [lintegral_crashLLogLμ₀]
    dsimp [crashLLogLeStep]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hDrift : IsDriftCertificate E c (iidFiltration Bool) P₁ := by
    let gNeg : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then 0 else 1 / 2 + Real.log 9)
    let gPos : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then Real.log 9 - 1 / 2 else 0)
    have hneg_eq : ∀ n, logExcessNeg E c n = fun ω ↦ gNeg (ω n) := fun n ↦ by
      ext ω
      rw [logExcessNeg_def, logIncrement_eq_coe_logIncrementReal (crashLLogLE_pos n ω)
        (crashLLogLE_lt_top n ω), logIncrementReal_crashLLogLE]
      cases hω : ω n
      · dsimp [gNeg, c]
        rw [← EReal.coe_neg, ← EReal.coe_sub, sub_neg_eq_add,
          max_eq_left (EReal.coe_nonneg.mpr (by linarith)),
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      · dsimp [gNeg, c]
        rw [← EReal.coe_sub, max_eq_right (EReal.coe_nonpos.mpr (by linarith)),
          EReal.toENNReal_zero, ENNReal.ofReal_zero]
    have hpos_eq : ∀ n, logExcessPos E c n = fun ω ↦ gPos (ω n) := fun n ↦ by
      ext ω
      rw [logExcessPos_def, logIncrement_eq_coe_logIncrementReal (crashLLogLE_pos n ω)
        (crashLLogLE_lt_top n ω), logIncrementReal_crashLLogLE]
      cases hω : ω n
      · dsimp [gPos, c]
        rw [← EReal.coe_neg, ← EReal.coe_sub, max_eq_right (EReal.coe_nonpos.mpr (by linarith)),
          EReal.toENNReal_zero, ENNReal.ofReal_zero]
      · dsimp [gPos, c]
        rw [← EReal.coe_sub, max_eq_left (EReal.coe_nonneg.mpr (by linarith)),
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    refine isDriftCertificate_iff.mpr ⟨fun _ ↦ measurable_const, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [hneg_eq]
      filter_upwards [crashLLogL_iid_condLExp_eq_const (μ := crashLLogLμ₁)
        (measurable_of_countable gNeg) n] with ω hω
      rw [hω, lintegral_crashLLogLμ₁]
      dsimp [gNeg]
      simp only [ENNReal.ofReal_zero, mul_zero, zero_add]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · rw [hneg_eq, hpos_eq]
      filter_upwards [
        crashLLogL_iid_condLExp_eq_const (μ := crashLLogLμ₁) (measurable_of_countable gNeg) n,
        crashLLogL_iid_condLExp_eq_const (μ := crashLLogLμ₁) (measurable_of_countable gPos) n] with
        ω h1 h2
      rw [h1, h2, lintegral_crashLLogLμ₁, lintegral_crashLLogLμ₁]
      dsimp [gNeg, gPos]
      simp only [ENNReal.ofReal_zero, mul_zero, zero_add, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hCrash : IsCrashTail E c a K (iidFiltration Bool) P₁ := by
    refine isCrashTail_iff.mpr ⟨by norm_num, fun _ ↦ measurable_const, fun _ _ ↦ hK0_pos.le,
      fun n x _ ↦ ?_⟩
    let B : Set (ℕ → Bool) := {ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}
    have hpt : B.indicator (1 : (ℕ → Bool) → ℝ≥0∞) ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x)) := by
      refine ae_of_all P₁ fun ω ↦ ?_
      by_cases hmem : ω ∈ B
      · have hlog : logIncrement E n ω =
            ((if ω n then Real.log 9 else -Real.log 9 : ℝ) : EReal) := by
          rw [logIncrement_eq_coe_logIncrementReal (crashLLogLE_pos n ω)
            (crashLLogLE_lt_top n ω), logIncrementReal_crashLLogLE]
        have hleR : (if ω n then Real.log 9 else -Real.log 9) ≤ 1 / 2 - x := by
          have hmem' : ((if ω n then Real.log 9 else -Real.log 9 : ℝ) : EReal) ≤
              ((1 / 2 - x : ℝ) : EReal) := by
            simpa [B, hlog, c] using hmem
          exact EReal.coe_le_coe_iff.mp hmem'
        have hlo : -Real.log 9 ≤ if ω n then Real.log 9 else -Real.log 9 := by
          split_ifs <;> linarith
        have hx_le : x ≤ Real.log 9 + 1 / 2 := by linarith
        rw [Set.indicator_of_mem hmem, Pi.one_apply, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [K, K₀, a]
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
    have hconst : P₁⁻[fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x)) |
          iidFiltration Bool n] =
        fun ω ↦ ENNReal.ofReal (K n ω * Real.exp (-a * x)) :=
      condLExp_const ((iidFiltration Bool).le n) P₁ (ENNReal.ofReal (K₀ * Real.exp (-a * x)))
    filter_upwards [condLExp_mono (mΩ := iidFiltration Bool n) hpt] with ω hω
    exact hω.trans_eq (congrFun hconst ω)
  have hHyp : IsCrashLLogLHyp E c a K m1 M (iidFiltration Bool) P₁ := by
    refine isCrashLLogLHyp_iff.mpr ⟨hCrash, fun _ ↦ measurable_const, fun _ _ ↦ hm10_pos.le,
      fun _ ↦ measurable_const, fun _ _ ↦ hM0_pos.le, fun n ↦ ?_, fun n ↦ ?_⟩
    · let g1 : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (if b then Real.log 9 - 1 / 2 else 0)
      have hrew : (fun ω : ℕ → Bool ↦
            ENNReal.ofReal (max (logIncrementReal E n ω - c n ω) 0)) =
          fun ω ↦ g1 (ω n) := by
        ext ω
        rw [logIncrementReal_crashLLogLE]
        cases hω : ω n
        · simp only [g1, c, Bool.false_eq_true, ↓reduceIte]
          rw [max_eq_right (by linarith)]
        · simp only [g1, c, ↓reduceIte]
          rw [max_eq_left hwin_pos.le]
      rw [hrew]
      filter_upwards [crashLLogL_iid_condLExp_eq_const (μ := crashLLogLμ₁)
        (measurable_of_countable g1) n] with ω hω
      rw [hω, lintegral_crashLLogLμ₁]
      dsimp [g1, m1, m₁₀]
      simp only [ENNReal.ofReal_zero, mul_zero, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num)]
    · let g2 : Bool → ℝ≥0∞ := fun b ↦
        ENNReal.ofReal (if b then (Real.log 9 - 1 / 2) * Real.log (Real.log 9 - 1 / 2) else 0)
      have hrew : (fun ω : ℕ → Bool ↦ ENNReal.ofReal
            (max (logIncrementReal E n ω - c n ω) 0 *
              max (Real.log (max (logIncrementReal E n ω - c n ω) 0)) 0)) =
          fun ω ↦ g2 (ω n) := by
        ext ω
        rw [logIncrementReal_crashLLogLE]
        cases hω : ω n
        · simp only [g2, c, Bool.false_eq_true, ↓reduceIte]
          rw [max_eq_right (by linarith), zero_mul]
        · simp only [g2, c, ↓reduceIte]
          rw [max_eq_left hwin_pos.le, max_eq_left hlogwin_pos.le]
      rw [hrew]
      filter_upwards [crashLLogL_iid_condLExp_eq_const (μ := crashLLogLμ₁)
        (measurable_of_countable g2) n] with ω hω
      rw [hω, lintegral_crashLLogLμ₁]
      dsimp [g2, M, M₀]
      simp only [ENNReal.ofReal_zero, mul_zero, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num)]
  have hE_nonconst : ∀ n ω₁ ω₂, ω₁ n ≠ ω₂ n → E n ω₁ ≠ E n ω₂ := by
    intro n ω₁ ω₂ hne
    dsimp [E, crashLLogLE, crashLLogLeStep]
    cases h1 : ω₁ n <;> cases h2 : ω₂ n
    · exact absurd (h1.trans h2.symm) hne
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro heq
      have h' := congrArg ENNReal.toReal heq
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h'
      norm_num at h'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro heq
      have h' := congrArg ENNReal.toReal heq
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h'
      norm_num at h'
    · exact absurd (h1.trans h2.symm) hne
  have hMaj : IsMajorant E c (ENNReal.ofReal a) (rung2PrimeMajorant a K m1 M 2)
      (iidFiltration Bool) P₁ :=
    isMajorant_rung2Prime (fun n ↦ hBet.measurable n)
      (fun n ↦ ae_of_all _ (crashLLogLE_lt_top n)) hDrift hHyp (by norm_num : (1 : ℝ) < 2)
  let C : ℕ → ℝ := fun t ↦ (t : ℝ) * (1 / 2)
  let Ktot : ℕ → ℝ := fun t ↦ (t : ℝ) * K₀
  let m1tot : ℕ → ℝ := fun t ↦ (t : ℝ) * m₁₀
  let Mtot : ℕ → ℝ := fun t ↦ (t : ℝ) * M₀
  have hBd := rung2Prime_typeII_bound hBet.measurable_step
    (fun n ↦ ae_of_all _ (crashLLogLE_lt_top n)) hDrift hHyp
    (C := C) (Ktot := Ktot) (m1tot := m1tot) (Mtot := Mtot)
    (by simp [C]) (by simp [Ktot]) (by simp [m1tot]) (by simp [Mtot])
    (fun t ↦ by positivity) (fun t ↦ by positivity) (fun t ↦ by positivity)
    (fun t ↦ ae_of_all _ fun _ ↦ by simp [C, c])
    (fun t ↦ ae_of_all _ fun _ ↦ by simp [Ktot, K])
    (fun t ↦ ae_of_all _ fun _ ↦ by simp [m1tot, m1])
    (fun t ↦ ae_of_all _ fun _ ↦ by simp [Mtot, M])
    4 (α := 1 / 2) (ϑ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog2 : Real.log 2 < 1 := by
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        conv_lhs => rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      rw [h1]
      nlinarith
    calc
      Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp1
      _ = 1 := Real.log_exp 1
  have hΔ : 0 < deviation C (1 / 2) 4 := by
    rw [deviation_def, one_div_one_div]
    simp only [C, Nat.cast_ofNat]
    exact lt_max_of_lt_left (by linarith)
  have hm1_4 : m1tot 4 ≠ 0 := by simp only [m1tot, Nat.cast_ofNat]; positivity
  have hK_4 : Ktot 4 ≠ 0 := by simp only [Ktot, Nat.cast_ofNat]; positivity
  have hs_pos :
      0 < rung2PrimeTilt a (Ktot 4) (m1tot 4) (Mtot 4) (deviation C (1 / 2) 4) (1 / 2) := by
    rw [rung2PrimeTilt_def]
    refine lt_min ?_ (lt_min ?_ (by norm_num [a]))
    · simp only [hm1_4, ↓reduceIte]
      have h12 : (0 : ℝ) < 1 - 1 / 2 := by norm_num
      have hm1_pos4 : 0 < m1tot 4 := by simp only [m1tot, Nat.cast_ofNat]; positivity
      exact mul_pos (div_pos (mul_pos h12 hΔ) (mul_pos (by norm_num) hm1_pos4)) (Real.exp_pos _)
    · simp only [hK_4, ↓reduceIte]
      have h12 : (0 : ℝ) < 1 - 1 / 2 := by norm_num
      have hK_pos4 : 0 < Ktot 4 := by simp only [Ktot, Nat.cast_ofNat]; positivity
      exact div_pos (mul_pos (mul_pos h12 (by norm_num [a])) hΔ) (mul_pos (by norm_num) hK_pos4)
  have h12 : (0 : ℝ) < (1 - 1 / 2) / 2 := by norm_num
  have hexp_lt :
      Real.exp (-((1 - 1 / 2) / 2 *
        rung2PrimeTilt a (Ktot 4) (m1tot 4) (Mtot 4) (deviation C (1 / 2) 4) (1 / 2) *
        deviation C (1 / 2) 4)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos h12 hs_pos) hΔ))
  exact ⟨hLAC, hBet, hDrift, hHyp, fun n ω ↦ crashLLogLE_lt_top n ω, by norm_num,
    fun _ _ ↦ ⟨by norm_num, hK0_pos, hm10_pos, hM0_pos⟩, hE_nonconst, hMaj,
    typeI_error_le hBet (by norm_num), hBd.1, hBd.2.trans_lt hexp_lt⟩

end Rung2PrimeWitness

end Papers.arxiv_2609_27766
