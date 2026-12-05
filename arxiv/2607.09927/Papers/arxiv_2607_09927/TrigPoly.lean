module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krit Grover, "A λ-Resonance Theorem for
   Constrained QAOA: Spectral Structure and Recurrence Bounds", arXiv:2607.09927,
   https://arxiv.org/abs/2607.09927, DOI: https://doi.org/10.1088/2058-9565/aebe5b. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_09927.Bernstein

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Trigonometric Polynomials and Bohr Mean Orthogonality

Formalizes Definition 4 (`def:trig`), the finite trigonometric polynomial specializations of
Bernstein's inequality (Lemma 2, `lem:bernstein`), and Bohr mean orthogonality (used in
Proposition 1, `prop:coeff`) of Krit Grover, *A λ-Resonance Theorem for Constrained QAOA:
Spectral Structure and Recurrence Bounds* (`arXiv:2607.09927`).

## Main definitions

* `Papers.arxiv_2607_09927.trigSum` — finite exponential sum `∑ ω ∈ Ω, A ω * exp (-I * ω * z)`.
* `Papers.arxiv_2607_09927.trigPolyEval` — finite trigonometric polynomial indexed by `ℝ →₀ ℂ`.
* `Papers.arxiv_2607_09927.maxAbsFreq` — maximum absolute frequency `max_{ω ∈ Ω} |ω|`.
* `Papers.arxiv_2607_09927.trigPolyMaxFreq` — maximum frequency `Ω_max` of `A : ℝ →₀ ℂ`.

## Main results

* `Papers.arxiv_2607_09927.isExponentialType_trigPolyEval` — exponential type `Ω_max` (Def. 4).
* `Papers.arxiv_2607_09927.trigPoly_bernstein_deriv` — `‖T' x‖ ≤ Ω_max * sup ‖T‖` (Lemma 2).
* `Papers.arxiv_2607_09927.trigPoly_bernstein_second_deriv` — `‖T'' x‖ ≤ Ω_max^2 * sup ‖T‖`.
* `Papers.arxiv_2607_09927.bohrMean_trigSum` — Bohr mean coefficient extraction.
* `Papers.arxiv_2607_09927.trigPolyEval_real_iff` — real-valuedness iff `Ω = -Ω` and
  `A (-ω) = A ω*` (Definition 4).
-/

public section

namespace Papers.arxiv_2607_09927

open Complex Filter MeasureTheory Topology

/-- A finite exponential/trigonometric sum with frequency set `Ω : Finset ℝ` and complex
coefficients `A : ℝ → ℂ`, evaluated at `z : ℂ`: `∑ ω ∈ Ω, A ω * exp (-I * ω * z)`. -/
noncomputable def trigSum (Ω : Finset ℝ) (A : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑ ω ∈ Ω, A ω * Complex.exp (-I * (ω : ℂ) * z)

/-- Evaluation of a finitely supported trigonometric polynomial `A : ℝ →₀ ℂ` at `z : ℂ`
(Definition 4, `def:trig`). -/
noncomputable def trigPolyEval (A : ℝ →₀ ℂ) (z : ℂ) : ℂ :=
  trigSum A.support A z

/-- Maximum absolute frequency `Ω_max = max_{ω ∈ Ω} |ω|` of a finite set of frequencies `Ω`
(defaulting to `0` when `Ω` is empty). -/
noncomputable def maxAbsFreq (Ω : Finset ℝ) : ℝ :=
  ((Ω.sup fun ω ↦ ‖ω‖₊ : NNReal) : ℝ)

/-- Maximum absolute frequency of a finite trigonometric polynomial `A : ℝ →₀ ℂ` (Definition 4). -/
noncomputable def trigPolyMaxFreq (A : ℝ →₀ ℂ) : ℝ :=
  maxAbsFreq A.support

/-- Explicit finite-sum formula for `trigSum`. -/
theorem trigSum_eq_sum (Ω : Finset ℝ) (A : ℝ → ℂ) (z : ℂ) :
    trigSum Ω A z = ∑ ω ∈ Ω, A ω * Complex.exp (-I * (ω : ℂ) * z) := by rfl

/-- `trigPolyEval A z` equals `trigSum A.support A z`. -/
theorem trigPolyEval_eq_trigSum (A : ℝ →₀ ℂ) (z : ℂ) :
    trigPolyEval A z = trigSum A.support A z := by rfl

/-- `trigPolyMaxFreq A` equals `maxAbsFreq A.support`. -/
theorem trigPolyMaxFreq_eq_maxAbsFreq (A : ℝ →₀ ℂ) :
    trigPolyMaxFreq A = maxAbsFreq A.support := by rfl

theorem maxAbsFreq_nonneg (Ω : Finset ℝ) : 0 ≤ maxAbsFreq Ω :=
  NNReal.coe_nonneg _

theorem abs_le_maxAbsFreq {Ω : Finset ℝ} {ω : ℝ} (hω : ω ∈ Ω) : |ω| ≤ maxAbsFreq Ω := by
  have h : ‖ω‖₊ ≤ Ω.sup (fun ω' ↦ ‖ω'‖₊) := Finset.le_sup (f := fun ω' ↦ ‖ω'‖₊) hω
  exact_mod_cast h

theorem maxAbsFreq_le {Ω : Finset ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ ω ∈ Ω, |ω| ≤ B) :
    maxAbsFreq Ω ≤ B := by
  unfold maxAbsFreq
  have hnn : Ω.sup (fun ω ↦ ‖ω‖₊) ≤ ⟨B, hB⟩ := Finset.sup_le fun ω hω ↦ by
    change |ω| ≤ B
    exact h ω hω
  exact_mod_cast hnn

theorem differentiable_trigSum (Ω : Finset ℝ) (A : ℝ → ℂ) : Differentiable ℂ (trigSum Ω A) := by
  unfold trigSum
  refine Differentiable.fun_sum fun ω _ ↦ ?_
  fun_prop

theorem hasDerivAt_trigSum (Ω : Finset ℝ) (A : ℝ → ℂ) (z : ℂ) :
    HasDerivAt (trigSum Ω A)
      (∑ ω ∈ Ω, (-I * (ω : ℂ)) * A ω * Complex.exp (-I * (ω : ℂ) * z)) z := by
  unfold trigSum
  refine HasDerivAt.fun_sum fun ω _ ↦ ?_
  have h1 : HasDerivAt (fun w : ℂ ↦ -I * (ω : ℂ) * w) (-I * (ω : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (-I * (ω : ℂ))
  have h2 := (h1.cexp).const_mul (A ω)
  convert h2 using 1
  ring

theorem deriv_trigSum (Ω : Finset ℝ) (A : ℝ → ℂ) (z : ℂ) :
    deriv (trigSum Ω A) z = trigSum Ω (fun ω ↦ (-I * (ω : ℂ)) * A ω) z := by
  simpa [trigSum] using (hasDerivAt_trigSum Ω A z).deriv

/-- A finite trigonometric sum with frequency set `Ω` satisfies the exponential-type bound
`‖T z‖ ≤ (∑ ω ∈ Ω, ‖A ω‖) * exp (B * |z.im|)` for any `B ≥ maxAbsFreq Ω` (Definition 4). -/
theorem norm_trigSum_le_exp_im (Ω : Finset ℝ) (A : ℝ → ℂ) {B : ℝ}
    (hB : ∀ ω ∈ Ω, |ω| ≤ B) (z : ℂ) :
    ‖trigSum Ω A z‖ ≤ (∑ ω ∈ Ω, ‖A ω‖) * Real.exp (B * |z.im|) := by
  unfold trigSum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω hω ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-I * (ω : ℂ) * z).re = ω * z.im := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]
  have hle : ω * z.im ≤ B * |z.im| := by
    calc ω * z.im ≤ |ω * z.im| := le_abs_self _
      _ = |ω| * |z.im| := abs_mul _ _
      _ ≤ B * |z.im| := by gcongr; exact hB ω hω
  gcongr

/-- Every finite trigonometric sum extends to an entire function of exponential type `B` for any
`B ≥ 0` bounding `|ω|` on `Ω` (Definition 4, `def:trig`). -/
theorem isExponentialType_trigSum (Ω : Finset ℝ) (A : ℝ → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ω ∈ Ω, |ω| ≤ B) : IsExponentialType (trigSum Ω A) B :=
  isExponentialType_of_im_bound hB0 (differentiable_trigSum Ω A)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_trigSum_le_exp_im Ω A hB)

/-- Every `trigPolyEval A` has exponential type `trigPolyMaxFreq A` (Definition 4, `def:trig`). -/
theorem isExponentialType_trigPolyEval (A : ℝ →₀ ℂ) :
    IsExponentialType (trigPolyEval A) (trigPolyMaxFreq A) :=
  isExponentialType_trigSum A.support A (maxAbsFreq_nonneg _) fun _ hω ↦ abs_le_maxAbsFreq hω

/-- Bernstein's inequality for finite trigonometric polynomials (Lemma 2, `lem:bernstein`):
`‖T' x‖ ≤ Ω_max * sup_ℝ ‖T‖`. -/
theorem trigPoly_bernstein_deriv (A : ℝ →₀ ℂ) {M : ℝ}
    (hb : ∀ t : ℝ, ‖trigPolyEval A t‖ ≤ M) (x : ℝ) :
    ‖deriv (trigPolyEval A) x‖ ≤ trigPolyMaxFreq A * M :=
  bernstein_deriv_bound (maxAbsFreq_nonneg _) (isExponentialType_trigPolyEval A) hb x

/-- Iterated Bernstein's inequality for the second derivative of a finite trigonometric polynomial
(Lemma 2, `lem:bernstein`): `‖T'' x‖ ≤ Ω_max ^ 2 * sup_ℝ ‖T‖`. -/
theorem trigPoly_bernstein_second_deriv (A : ℝ →₀ ℂ) {M : ℝ}
    (hb : ∀ t : ℝ, ‖trigPolyEval A t‖ ≤ M) (x : ℝ) :
    ‖deriv (deriv (trigPolyEval A)) x‖ ≤ trigPolyMaxFreq A ^ 2 * M :=
  bernstein_second_deriv_bound (maxAbsFreq_nonneg _) (isExponentialType_trigPolyEval A) hb x

/-! ### Bohr mean orthogonality and real-valuedness characterization -/

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t : ℝ in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t : ℝ in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      have heq : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j := by ext t; simp [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum s hfs
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int, ih hfs]

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℂ)
    (a : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Bohr mean of `t ↦ exp (-I * ω * t)` is `1` when `ω = 0` and `0` when `ω ≠ 0`. -/
theorem bohrMean_cexp (ω : ℝ) :
    Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) * ∫ t : ℝ in (-T)..T, Complex.exp (-I * (ω : ℂ) * t))
      atTop (𝓝 (if ω = 0 then (1 : ℂ) else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    simp only [Complex.real_smul, mul_one]
    have hsub : ((T - -T : ℝ) : ℂ) = 2 * (T : ℂ) := by push_cast; ring
    rw [hsub]
    field_simp [hT']
  · simp only [hω, ↓reduceIte]
    have hc : (-I * (ω : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)
    have hint : ∀ T : ℝ,
        ∫ t : ℝ in (-T)..T, Complex.exp (-I * (ω : ℂ) * t) =
          (Complex.exp (-I * (ω : ℂ) * T) - Complex.exp (-I * (ω : ℂ) * (-T : ℝ))) /
            (-I * (ω : ℂ)) := by
      intro T
      rw [sub_div]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ Complex.exp (-I * (ω : ℂ) * t) / (-I * (ω : ℂ))) (fun t _ ↦ ?_) ?_
      · have h1 : HasDerivAt (fun s : ℝ ↦ -I * (ω : ℂ) * (s : ℂ)) (-I * (ω : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * (ω : ℂ))
        have h2 := h1.cexp.div_const (-I * (ω : ℂ))
        convert h2 using 1
        rw [mul_div_cancel_right₀ _ hc]
      · exact (Continuous.comp Complex.continuous_exp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨1 / (|ω| * ε) + 1, fun T hT ↦ ?_⟩
    have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT
    rw [dist_zero_right, hint T, norm_mul, norm_inv, norm_div, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTpos, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖Complex.exp (-I * (ω : ℂ) * T) - Complex.exp (-I * (ω : ℂ) * (-T : ℝ))‖ ≤ 2 := by
      have h1 : ‖Complex.exp (-I * (ω : ℂ) * T)‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      have h2 : ‖Complex.exp (-I * (ω : ℂ) * (-T : ℝ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      calc ‖Complex.exp (-I * (ω : ℂ) * T) - Complex.exp (-I * (ω : ℂ) * (-T : ℝ))‖
          ≤ ‖Complex.exp (-I * (ω : ℂ) * T)‖ + ‖Complex.exp (-I * (ω : ℂ) * (-T : ℝ))‖ :=
            norm_sub_le _ _
        _ = 2 := by rw [h1, h2]; norm_num
    have hωpos : 0 < |ω| := abs_pos.mpr hω
    calc (2 * T)⁻¹ * (‖Complex.exp (-I * (ω : ℂ) * T) -
            Complex.exp (-I * (ω : ℂ) * (-T : ℝ))‖ / |ω|)
        ≤ (2 * T)⁻¹ * (2 / |ω|) := by gcongr
      _ = 1 / (|ω| * T) := by field_simp [hTpos.ne', hωpos.ne']
      _ < ε := by
        rw [div_lt_iff₀ (mul_pos hωpos hTpos)]
        have hlt : 1 / (|ω| * ε) < T := by linarith
        rw [div_lt_iff₀ (mul_pos hωpos hε)] at hlt
        nlinarith

/-- Bohr mean coefficient extraction for a finite trigonometric sum:
`lim_{T → ∞} (2T)⁻¹ ∫_{-T}^{T} trigSum Ω A t * exp (I * ω₀ * t) dt = if ω₀ ∈ Ω then A ω₀ else 0`. -/
theorem bohrMean_trigSum (Ω : Finset ℝ) (A : ℝ → ℂ) (ω₀ : ℝ) :
    Tendsto (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) *
        ∫ t : ℝ in (-T)..T, trigSum Ω A t * Complex.exp (I * (ω₀ : ℂ) * t))
      atTop (𝓝 (if ω₀ ∈ Ω then A ω₀ else 0)) := by
  have heq : ∀ T : ℝ, ((2 * T)⁻¹ : ℂ) *
      ∫ t : ℝ in (-T)..T, trigSum Ω A t * Complex.exp (I * (ω₀ : ℂ) * t) =
      ∑ ω ∈ Ω, A ω * (((2 * T)⁻¹ : ℂ) *
        ∫ t : ℝ in (-T)..T, Complex.exp (-I * ((ω - ω₀ : ℝ) : ℂ) * t)) := by
    intro T
    have hpt : ∀ t : ℝ, trigSum Ω A t * Complex.exp (I * (ω₀ : ℂ) * t) =
        ∑ ω ∈ Ω, A ω * Complex.exp (-I * ((ω - ω₀ : ℝ) : ℂ) * t) := by
      intro t
      unfold trigSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hpt]
    rw [intervalIntegral_finset_sum' Ω
      (fun ω t ↦ A ω * Complex.exp (-I * ((ω - ω₀ : ℝ) : ℂ) * t)) (-T) T fun ω _ ↦
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [heq]
  have hlim := tendsto_finset_sum' Ω
    (fun ω (T : ℝ) ↦ A ω * (((2 * T)⁻¹ : ℂ) *
      ∫ t : ℝ in (-T)..T, Complex.exp (-I * ((ω - ω₀ : ℝ) : ℂ) * t)))
    (fun ω ↦ A ω * (if ω - ω₀ = 0 then (1 : ℂ) else 0))
    (fun ω _ ↦ (bohrMean_cexp (ω - ω₀)).const_mul (A ω))
  convert hlim using 1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : Ω.filter (fun ω ↦ ω - ω₀ = 0) = if ω₀ ∈ Ω then {ω₀} else ∅ := by
    split_ifs with h
    · ext ω; simp [sub_eq_zero]; grind
    · ext ω; simp [sub_eq_zero]; grind
  rw [hfilt]
  split_ifs <;> simp

/-- Real-valuedness characterization for a finite trigonometric polynomial (Definition 4,
`def:trig`): `T(λ)` is real for all `λ ∈ ℝ` iff its support `Ω = A.support` is symmetric
(`Ω = -Ω`) and `A (-ω) = star (A ω)` for all `ω`. -/
theorem trigPolyEval_real_iff (A : ℝ →₀ ℂ) :
    (∀ t : ℝ, (trigPolyEval A t).im = 0) ↔
      (∀ ω : ℝ, ω ∈ A.support → -ω ∈ A.support) ∧ ∀ ω : ℝ, A (-ω) = star (A ω) := by
  constructor
  · intro hreal
    have hconj : ∀ t : ℝ, star (trigPolyEval A t) = trigPolyEval A t := fun t ↦
      Complex.conj_eq_iff_im.mpr (hreal t)
    have hstar_sum : ∀ t : ℝ,
        star (trigPolyEval A t) =
          trigSum (A.support.image (- ·)) (fun ω ↦ star (A (-ω))) t := by
      intro t
      unfold trigPolyEval trigSum
      rw [star_sum, Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [star_mul']
      simp only [neg_neg]
      congr 1
      change starRingEnd ℂ (Complex.exp _) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hcoeff : ∀ ω : ℝ, A (-ω) = star (A ω) := by
      intro ω
      have h1 := bohrMean_trigSum A.support A (-ω)
      have h2 := bohrMean_trigSum (A.support.image (- ·)) (fun u ↦ star (A (-u))) (-ω)
      have heq_fn : (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) *
          ∫ t : ℝ in (-T)..T, trigSum A.support A t * Complex.exp (I * ((-ω : ℝ) : ℂ) * t)) =
          (fun T : ℝ ↦ ((2 * T)⁻¹ : ℂ) *
            ∫ t : ℝ in (-T)..T, trigSum (A.support.image (- ·)) (fun u ↦ star (A (-u))) t *
              Complex.exp (I * ((-ω : ℝ) : ℂ) * t)) := by
        ext T
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← hstar_sum t, hconj t]
        rfl
      rw [heq_fn] at h1
      have hu := tendsto_nhds_unique h1 h2
      have hmem2 : (-ω ∈ A.support.image (- ·)) ↔ (ω ∈ A.support) := by simp
      by_cases hmem : -ω ∈ A.support
      · by_cases hω : ω ∈ A.support
        · have hm2 : -ω ∈ A.support.image (- ·) := hmem2.mpr hω
          simpa [hmem, hm2] using hu
        · have hm2 : -ω ∉ A.support.image (- ·) := fun h ↦ hω (hmem2.mp h)
          have hAω : A ω = 0 := Finsupp.notMem_support_iff.mp hω
          simpa [hmem, hm2, hAω] using hu
      · have hAneg : A (-ω) = 0 := Finsupp.notMem_support_iff.mp hmem
        by_cases hω : ω ∈ A.support
        · have hm2 : -ω ∈ A.support.image (- ·) := hmem2.mpr hω
          have h0 : (0 : ℂ) = star (A ω) := by simpa [hmem, hm2] using hu
          rw [hAneg, h0]
        · rw [hAneg, Finsupp.notMem_support_iff.mp hω, star_zero]
    refine ⟨fun ω hω ↦ ?_, hcoeff⟩
    rw [Finsupp.mem_support_iff] at hω ⊢
    rw [hcoeff ω]
    exact star_ne_zero.mpr hω
  · rintro ⟨hsym, hconj⟩ t
    rw [← Complex.conj_eq_iff_im]
    change star (trigPolyEval A t) = trigPolyEval A t
    unfold trigPolyEval trigSum
    rw [star_sum]
    have hbij : ∑ ω ∈ A.support, star (A ω * Complex.exp (-I * (ω : ℂ) * t)) =
        ∑ ω ∈ A.support, A (-ω) * Complex.exp (-I * ((-ω : ℝ) : ℂ) * t) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [star_mul', ← hconj ω]
      congr 1
      change starRingEnd ℂ (Complex.exp _) = _
      rw [← Complex.exp_conj]
      congr 1
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hbij]
    refine Finset.sum_nbij (- ·) (fun ω hω ↦ hsym ω hω)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun ω hω ↦ ⟨-ω, hsym ω hω, neg_neg ω⟩) (fun _ _ ↦ rfl)

end Papers.arxiv_2607_09927
