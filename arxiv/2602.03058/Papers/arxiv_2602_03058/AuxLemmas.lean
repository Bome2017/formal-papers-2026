module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silouanos Brazitikos, Colin Tang, Tomasz
   Tkocz, "Moments of sums of exponentials, beyond CHS", arXiv:2602.03058,
   https://arxiv.org/abs/2602.03058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2602_03058.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Auxiliary Lemmas for Moments of Sums of Exponentials (`arXiv:2602.03058`)

This module formalizes Section 2.2 (Lemmas 6, 7, 9, 10 and Remark 8) of:

* Silouanos Brazitikos, Colin Tang, and Tomasz Tkocz,
  *"Moments of sums of exponentials, beyond CHS"*, `arXiv:2602.03058`.

## Main definitions

* `Papers.arxiv_2602_03058.HasPolyGrowth`: polynomial growth condition
  `|Φ(t)| ≤ C (1 + |t|^β)` for functions `Φ : ℝ → ℝ`.

## Main results

* `Papers.arxiv_2602_03058.integrable_rpow_abs_expLinearComb`: integrability of `|S_x|^p`
  under `iidExpMeasure n` for `p ≥ 0`.
* `Papers.arxiv_2602_03058.exp_by_parts_general` and `Papers.arxiv_2602_03058.exp_by_parts`:
  exponential integration by parts (Lemma 6, , and Remark 8).
* `Papers.arxiv_2602_03058.exp_diff_quotient_general`,
  `Papers.arxiv_2602_03058.exp_diff_quotient`,
  `Papers.arxiv_2602_03058.hasDerivAt_exp_add_general`,
  `Papers.arxiv_2602_03058.hasDerivAt_exp_add`, and
  `Papers.arxiv_2602_03058.hasDerivAt_integral_expLinearComb_update`:
  difference-quotient and differentiation identities (Lemma 7, , and Remark 8).
* `Papers.arxiv_2602_03058.integrableOn_one_sub_one_add_sq_div_rpow` and
  `Papers.arxiv_2602_03058.integral_one_sub_one_add_sq_div_rpow`:
  evaluation of the elementary improper integral (Lemma 9, ).
* `Papers.arxiv_2602_03058.strictAntiOn_ratioSpecialFun`,
  `Papers.arxiv_2602_03058.tendsto_psiSpecialFun_atTop`,
  `Papers.arxiv_2602_03058.psiSpecialFun_eq_mul_prod_ratioSpecialFun`,
  `Papers.arxiv_2602_03058.strictAntiOn_psiSpecialFun`, and
  `Papers.arxiv_2602_03058.one_lt_psiSpecialFun`:
  monotonicity and asymptotic limit of `Ψ_β(x)` (Lemma 10, ).

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2602_03058

/-! ### 1. Polynomial growth and integrability helpers -/

/-- Polynomial growth condition on `ℝ`: `|Φ(t)| ≤ C (1 + |t|^β)` for some `C ≥ 0` and `β ≥ 0`. -/
def HasPolyGrowth (Φ : ℝ → ℝ) : Prop :=
  ∃ C ≥ 0, ∃ β : ℝ, 0 ≤ β ∧ ∀ t : ℝ, |Φ t| ≤ C * (1 + |t| ^ β)

theorem hasPolyGrowth_def (Φ : ℝ → ℝ) :
    HasPolyGrowth Φ ↔ ∃ C ≥ 0, ∃ β : ℝ, 0 ≤ β ∧ ∀ t : ℝ, |Φ t| ≤ C * (1 + |t| ^ β) :=
  Iff.rfl

private theorem rpow_le_one_add_pow_ceil {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) :
    a ^ β ≤ 1 + a ^ ⌈β⌉₊ := by
  by_cases h1 : a ≤ 1
  · linarith [rpow_le_one ha h1 hβ, pow_nonneg ha ⌈β⌉₊]
  · push Not at h1
    have hle : a ^ β ≤ a ^ (⌈β⌉₊ : ℝ) := rpow_le_rpow_of_exponent_le h1.le (Nat.le_ceil β)
    rw [rpow_natCast] at hle
    linarith

private theorem pow_le_one_add_pow_of_le {a : ℝ} (ha : 0 ≤ a) {k m : ℕ} (hkm : k ≤ m) :
    a ^ k ≤ 1 + a ^ m := by
  by_cases h1 : a ≤ 1
  · linarith [pow_le_one₀ ha h1 (n := k), pow_nonneg ha m]
  · push Not at h1
    linarith [pow_le_pow_right₀ h1.le hkm]

private theorem add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ k ≤ 2 ^ k * (max a b) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg ha hb) h1 k
  have h3 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb k]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private theorem abs_add_mul_pow_le (a u b : ℝ) (k : ℕ) :
    |a + u * b| ^ k ≤ 2 ^ k * (|a| ^ k + |u| ^ k * |b| ^ k) := by
  calc
    |a + u * b| ^ k ≤ (|a| + |u * b|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k
    _ = (|a| + |u| * |b|) ^ k := by rw [abs_mul]
    _ ≤ 2 ^ k * (|a| ^ k + (|u| * |b|) ^ k) :=
        add_pow_le_two_pow_mul (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) k
    _ = 2 ^ k * (|a| ^ k + |u| ^ k * |b| ^ k) := by rw [mul_pow]

/-- A function with polynomial growth satisfies a bound with a natural-number exponent. -/
theorem HasPolyGrowth.exists_nat_bound {Φ : ℝ → ℝ} (hΦ : HasPolyGrowth Φ) :
    ∃ C ≥ 0, ∃ k : ℕ, ∀ t : ℝ, |Φ t| ≤ C * (1 + |t| ^ k) := by
  rcases (hasPolyGrowth_def Φ).mp hΦ with ⟨C, hC, β, hβ, hbound⟩
  refine ⟨2 * C, by linarith, ⌈β⌉₊, fun t ↦ ?_⟩
  have h1 := rpow_le_one_add_pow_ceil (abs_nonneg t) hβ
  have h2 : |Φ t| ≤ C * (1 + (1 + |t| ^ ⌈β⌉₊)) :=
    (hbound t).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have h3 : 0 ≤ |t| ^ ⌈β⌉₊ := pow_nonneg (abs_nonneg t) _
  nlinarith

theorem HasPolyGrowth.const (c : ℝ) : HasPolyGrowth (fun _ : ℝ ↦ c) := by
  rw [hasPolyGrowth_def]
  exact ⟨|c|, abs_nonneg c, 0, le_rfl, fun t ↦ by simp only [rpow_zero]; nlinarith [abs_nonneg c]⟩

theorem HasPolyGrowth.const_mul {Φ : ℝ → ℝ} (c : ℝ) (hΦ : HasPolyGrowth Φ) :
    HasPolyGrowth (fun t : ℝ ↦ c * Φ t) := by
  rcases (hasPolyGrowth_def Φ).mp hΦ with ⟨C, hC, β, hβ, hbound⟩
  rw [hasPolyGrowth_def]
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, β, hβ, fun t ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound t) (abs_nonneg c)

theorem HasPolyGrowth.neg {Φ : ℝ → ℝ} (hΦ : HasPolyGrowth Φ) :
    HasPolyGrowth (fun t : ℝ ↦ -Φ t) := by
  simpa using hΦ.const_mul (-1)

theorem HasPolyGrowth.add {Φ Ψ : ℝ → ℝ} (hΦ : HasPolyGrowth Φ) (hΨ : HasPolyGrowth Ψ) :
    HasPolyGrowth (fun t : ℝ ↦ Φ t + Ψ t) := by
  rcases hΦ.exists_nat_bound with ⟨C₁, hC₁, k₁, h1⟩
  rcases hΨ.exists_nat_bound with ⟨C₂, hC₂, k₂, h2⟩
  let k := max k₁ k₂
  rw [hasPolyGrowth_def]
  refine ⟨2 * (C₁ + C₂), by linarith, (k : ℝ), Nat.cast_nonneg k, fun t ↦ ?_⟩
  rw [rpow_natCast]
  have hp1 := pow_le_one_add_pow_of_le (abs_nonneg t) (le_max_left k₁ k₂)
  have hp2 := pow_le_one_add_pow_of_le (abs_nonneg t) (le_max_right k₁ k₂)
  have hb1 : |Φ t| ≤ C₁ * (2 + |t| ^ k) :=
    (h1 t).trans (mul_le_mul_of_nonneg_left (by linarith) hC₁)
  have hb2 : |Ψ t| ≤ C₂ * (2 + |t| ^ k) :=
    (h2 t).trans (mul_le_mul_of_nonneg_left (by linarith) hC₂)
  have habs := abs_add_le (Φ t) (Ψ t)
  have htk : 0 ≤ |t| ^ k := pow_nonneg (abs_nonneg t) k
  nlinarith

theorem HasPolyGrowth.sub {Φ Ψ : ℝ → ℝ} (hΦ : HasPolyGrowth Φ) (hΨ : HasPolyGrowth Ψ) :
    HasPolyGrowth (fun t : ℝ ↦ Φ t - Ψ t) := by
  simpa [sub_eq_add_neg] using hΦ.add hΨ.neg

theorem HasPolyGrowth.mul {Φ Ψ : ℝ → ℝ} (hΦ : HasPolyGrowth Φ) (hΨ : HasPolyGrowth Ψ) :
    HasPolyGrowth (fun t : ℝ ↦ Φ t * Ψ t) := by
  rcases hΦ.exists_nat_bound with ⟨C₁, hC₁, k₁, h1⟩
  rcases hΨ.exists_nat_bound with ⟨C₂, hC₂, k₂, h2⟩
  rw [hasPolyGrowth_def]
  refine ⟨4 * (C₁ * C₂), by positivity, ((k₁ + k₂ : ℕ) : ℝ), Nat.cast_nonneg _, fun t ↦ ?_⟩
  rw [rpow_natCast, abs_mul]
  have hm := mul_le_mul (h1 t) (h2 t) (abs_nonneg _) (mul_nonneg hC₁ (by positivity))
  have hp1 := pow_le_one_add_pow_of_le (abs_nonneg t) (Nat.le_add_right k₁ k₂)
  have hp2 := pow_le_one_add_pow_of_le (abs_nonneg t) (Nat.le_add_left k₂ k₁)
  have hprod : (1 + |t| ^ k₁) * (1 + |t| ^ k₂) ≤ 4 * (1 + |t| ^ (k₁ + k₂)) := by
    have hpow : |t| ^ k₁ * |t| ^ k₂ = |t| ^ (k₁ + k₂) := (pow_add |t| k₁ k₂).symm
    have htk : 0 ≤ |t| ^ (k₁ + k₂) := pow_nonneg (abs_nonneg t) _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg hC₁ hC₂)
  linarith

theorem hasPolyGrowth_abs_rpow {p : ℝ} (hp : 0 ≤ p) :
    HasPolyGrowth (fun t : ℝ ↦ |t| ^ p) := by
  rw [hasPolyGrowth_def]
  refine ⟨1, zero_le_one, p, hp, fun t ↦ ?_⟩
  rw [abs_of_nonneg (rpow_nonneg (abs_nonneg t) p), one_mul]
  linarith

theorem hasPolyGrowth_deriv_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    HasPolyGrowth (fun t : ℝ ↦ p * |t| ^ (p - 1) * Real.sign t) := by
  rw [hasPolyGrowth_def]
  refine ⟨p, by linarith, p - 1, by linarith, fun t ↦ ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p),
    abs_of_nonneg (rpow_nonneg (abs_nonneg t) (p - 1))]
  have hsign : |Real.sign t| ≤ 1 := by
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hsign
    (mul_nonneg (by linarith : 0 ≤ p) (rpow_nonneg (abs_nonneg t) (p - 1)))
  linarith

theorem hasPolyGrowth_second_deriv_abs_rpow {p : ℝ} (hp : 2 ≤ p) :
    HasPolyGrowth (fun t : ℝ ↦ p * (p - 1) * |t| ^ (p - 2)) :=
  (hasPolyGrowth_abs_rpow (by linarith : 0 ≤ p - 2)).const_mul (p * (p - 1))

/-- Every natural absolute power `|S_x|^k` is integrable under `iidExpMeasure n`. -/
theorem integrable_abs_pow_expLinearComb {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    Integrable (fun ω : Fin n → ℝ ↦ |expLinearComb x ω| ^ k) (iidExpMeasure n) := by
  have hdom : Integrable (fun ω : Fin n → ℝ ↦ (1 : ℝ) + (expLinearComb x ω) ^ (2 * k))
      (iidExpMeasure n) :=
    (integrable_const (1 : ℝ)).add (integrable_pow_expLinearComb x (2 * k))
  refine hdom.mono' ((continuous_expLinearComb x).abs.pow k).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k), ← Even.pow_abs (even_two_mul k)]
  exact pow_le_one_add_pow_of_le (abs_nonneg _) (by omega)

/-- For every `p ≥ 0`, `|S_x|^p` is integrable under `iidExpMeasure n`. -/
theorem integrable_rpow_abs_expLinearComb {n : ℕ} (x : Fin n → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω : Fin n → ℝ ↦ |expLinearComb x ω| ^ p) (iidExpMeasure n) := by
  have hdom : Integrable (fun ω : Fin n → ℝ ↦ (1 : ℝ) + |expLinearComb x ω| ^ ⌈p⌉₊)
      (iidExpMeasure n) :=
    (integrable_const (1 : ℝ)).add (integrable_abs_pow_expLinearComb x ⌈p⌉₊)
  refine hdom.mono' (((continuous_expLinearComb x).abs.rpow_const
      (fun _ ↦ Or.inr hp)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
  exact rpow_le_one_add_pow_ceil (abs_nonneg _) hp

private theorem integrable_abs_pow_expMeasure (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) (expMeasure 1) := by
  refine (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one k).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with t ht
  rw [abs_of_pos ht]

/-- If `μ` has finite absolute moments of all orders and `Φ` is continuous with polynomial growth,
then `Φ` is integrable under `μ`. -/
theorem integrable_of_hasPolyGrowth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μ)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_grow : HasPolyGrowth Φ) :
    Integrable Φ μ := by
  rcases hΦ_grow.exists_nat_bound with ⟨C, _, k, hbound⟩
  have hdom : Integrable (fun y : ℝ ↦ C * (1 + |y| ^ k)) μ :=
    ((integrable_const (1 : ℝ)).add (hμ k)).const_mul C
  refine hdom.mono' hΦ_cont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbound y

/-- If `μ` has finite absolute moments of all orders and `Φ` is continuous with polynomial growth,
then `(y, e) ↦ Φ (y + u * e)` is integrable under `μ.prod (expMeasure 1)`. -/
theorem integrable_comp_add_mul_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μ)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_grow : HasPolyGrowth Φ) (u : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Φ (p.1 + u * p.2)) (μ.prod (expMeasure 1)) := by
  rcases hΦ_grow.exists_nat_bound with ⟨C, hC, k, hbound⟩
  have h1 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ k) (μ.prod (expMeasure 1)) :=
    (hμ k).comp_fst (expMeasure 1)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ k) (μ.prod (expMeasure 1)) :=
    (integrable_abs_pow_expMeasure k).comp_snd μ
  have hdom : Integrable
      (fun p : ℝ × ℝ ↦ C * (1 + 2 ^ k * (|p.1| ^ k + |u| ^ k * |p.2| ^ k)))
      (μ.prod (expMeasure 1)) :=
    ((integrable_const (1 : ℝ)).add
      ((h1.add (h2.const_mul (|u| ^ k))).const_mul (2 ^ k))).const_mul C
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Φ (p.1 + u * p.2)) :=
    hΦ_cont.comp (by fun_prop)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hbound _).trans (mul_le_mul_of_nonneg_left
    (by linarith [abs_add_mul_pow_le p.1 u p.2 k]) hC)

private theorem integrable_abs_pow_add_mul_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μ) (u : ℝ) (k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1 + u * p.2| ^ k) (μ.prod (expMeasure 1)) := by
  have hpg : HasPolyGrowth (fun t : ℝ ↦ |t| ^ k) := by
    simpa [rpow_natCast] using hasPolyGrowth_abs_rpow (p := (k : ℝ)) (Nat.cast_nonneg k)
  exact integrable_comp_add_mul_prod hμ (continuous_abs.pow k) hpg u

private theorem integrable_abs_pow_map_expLinearComb {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ k) ((iidExpMeasure n).map (expLinearComb x)) :=
  (integrable_map_measure (continuous_abs.pow k).aestronglyMeasurable
    (measurable_expLinearComb x).aemeasurable).mpr (integrable_abs_pow_expLinearComb x k)

/-- If `Φ` is continuous with polynomial growth, then `ω ↦ Φ (S_x(ω))` is integrable under
`iidExpMeasure n`. -/
theorem integrable_comp_expLinearComb {n : ℕ} (x : Fin n → ℝ)
    {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_grow : HasPolyGrowth Φ) :
    Integrable (fun ω : Fin n → ℝ ↦ Φ (expLinearComb x ω)) (iidExpMeasure n) :=
  (integrable_map_measure hΦ_cont.aestronglyMeasurable
    (measurable_expLinearComb x).aemeasurable).mp
    (integrable_of_hasPolyGrowth (integrable_abs_pow_map_expLinearComb x) hΦ_cont hΦ_grow)

private theorem integral_map_expLinearComb_prod {n : ℕ} (x : Fin n → ℝ)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (u : ℝ) :
    (∫ p, Ψ (p.1 + u * p.2) ∂(((iidExpMeasure n).map (expLinearComb x)).prod (expMeasure 1))) =
      ∫ p, Ψ (expLinearComb x p.1 + u * p.2) ∂((iidExpMeasure n).prod (expMeasure 1)) := by
  have hmeas := measurable_expLinearComb x
  have hprod : ((iidExpMeasure n).map (expLinearComb x)).prod (expMeasure 1) =
      ((iidExpMeasure n).prod (expMeasure 1)).map (Prod.map (expLinearComb x) id) := by
    simpa [Measure.map_id] using
      Measure.map_prod_map (iidExpMeasure n) (expMeasure 1) hmeas measurable_id
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Ψ (p.1 + u * p.2)) := hΨ.comp (by fun_prop)
  rw [hprod]
  exact integral_map (hmeas.prodMap measurable_id).aemeasurable hcont.aestronglyMeasurable

private theorem integral_map_expLinearComb_prod_prod {n : ℕ} (x : Fin n → ℝ)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (u v : ℝ) :
    (∫ p, Ψ (p.1 + u * p.2.1 + v * p.2.2)
        ∂(((iidExpMeasure n).map (expLinearComb x)).prod ((expMeasure 1).prod (expMeasure 1)))) =
      ∫ p, Ψ (expLinearComb x p.1 + u * p.2.1 + v * p.2.2)
        ∂((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1))) := by
  have hmeas := measurable_expLinearComb x
  have hprod : ((iidExpMeasure n).map (expLinearComb x)).prod ((expMeasure 1).prod (expMeasure 1)) =
      ((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1))).map
        (Prod.map (expLinearComb x) id) := by
    simpa [Measure.map_id] using
      Measure.map_prod_map (iidExpMeasure n) ((expMeasure 1).prod (expMeasure 1))
        hmeas measurable_id
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Ψ (p.1 + u * p.2.1 + v * p.2.2)) :=
    hΨ.comp (by fun_prop)
  rw [hprod]
  exact integral_map (hmeas.prodMap measurable_id).aemeasurable hcont.aestronglyMeasurable

/-! ### 2. Lemma 6 and Remark 8: Exponential integration by parts -/

private theorem tendsto_polyGrowth_mul_exp_neg_atTop {Φ : ℝ → ℝ} (hΦ_grow : HasPolyGrowth Φ)
    (y u : ℝ) :
    Tendsto (fun t : ℝ ↦ -Φ (y + u * t) * exp (-t)) atTop (𝓝 0) := by
  rcases hΦ_grow.exists_nat_bound with ⟨C, hC, k, hbound⟩
  have hlim1 : Tendsto (fun t : ℝ ↦ (C * (1 + 2 ^ k * |y| ^ k)) * exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (C * (1 + 2 ^ k * |y| ^ k))
  have hlim2 : Tendsto (fun t : ℝ ↦ (C * 2 ^ k * |u| ^ k) * (t ^ k * exp (-t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (C * 2 ^ k * |u| ^ k)
  refine squeeze_zero_norm' ?_ (by simpa using hlim1.add hlim2)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos (-t))]
  have habs := abs_add_mul_pow_le y u t k
  rw [abs_of_nonneg ht] at habs
  have hΦt : |Φ (y + u * t)| ≤ C * (1 + 2 ^ k * (|y| ^ k + |u| ^ k * t ^ k)) :=
    (hbound _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have hmul := mul_le_mul_of_nonneg_right hΦt (exp_pos (-t)).le
  linarith

private theorem integrableOn_polyGrowth_mul_exp_neg_Ioi {Φ : ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_grow : HasPolyGrowth Φ) (y u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Φ (y + u * t) * exp (-t)) (Ioi 0) := by
  have hint : Integrable (fun t : ℝ ↦ Φ (y + u * t)) (expMeasure 1) := by
    rcases hΦ_grow.exists_nat_bound with ⟨C, hC, k, hbound⟩
    have hdom : Integrable
        (fun t : ℝ ↦ C * (1 + 2 ^ k * (|y| ^ k + |u| ^ k * |t| ^ k))) (expMeasure 1) :=
      ((integrable_const (1 : ℝ)).add
        (((integrable_const (|y| ^ k)).add
          ((integrable_abs_pow_expMeasure k).const_mul (|u| ^ k))).const_mul (2 ^ k))).const_mul C
    refine hdom.mono' (hΦ_cont.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hbound _).trans (mul_le_mul_of_nonneg_left
      (by linarith [abs_add_mul_pow_le y u t k]) hC)
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one
    (fun t : ℝ ↦ Φ (y + u * t))).mp hint
  refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  simp only [one_mul, smul_eq_mul]
  ring

private theorem exp_by_parts_pointwise {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ)) (y u : ℝ) :
    Φ y = (∫ t, Φ (y + u * t) ∂expMeasure 1) - u * ∫ t, deriv Φ (y + u * t) ∂expMeasure 1 := by
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  let F : ℝ → ℝ := fun t ↦ -Φ (y + u * t) * exp (-t)
  let f : ℝ → ℝ := fun t ↦ Φ (y + u * t) * exp (-t) - u * (deriv Φ (y + u * t) * exp (-t))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ y + u * s) u t := by
      simpa using ((hasDerivAt_id t).const_mul u).const_add y
    have h2 : HasDerivAt (fun s : ℝ ↦ -Φ (y + u * s)) (-(deriv Φ (y + u * t) * u)) t :=
      ((hΦ_diff (y + u * t)).hasDerivAt.comp t h1).neg
    have h3 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert h2.mul h3 using 1
    dsimp [f]; ring
  have hcontF : ContinuousWithinAt F (Ici 0) 0 :=
    ((hΦ.continuous.comp (by fun_prop)).neg.mul
      (continuous_exp.comp continuous_neg)).continuousAt.continuousWithinAt
  have hint1 := integrableOn_polyGrowth_mul_exp_neg_Ioi hΦ.continuous hΦ_grow y u
  have hint2 := integrableOn_polyGrowth_mul_exp_neg_Ioi hΦ'_cont hΦ'_grow y u
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcontF hderiv (hint1.sub (hint2.const_mul u))
    (tendsto_polyGrowth_mul_exp_neg_atTop hΦ_grow y u)
  have hF0 : F 0 = -Φ y := by simp [F]
  rw [hF0, sub_neg_eq_add, zero_add] at hftc
  have hsplit : (∫ t in Ioi (0 : ℝ), f t) =
      (∫ t in Ioi (0 : ℝ), Φ (y + u * t) * exp (-t)) -
        u * ∫ t in Ioi (0 : ℝ), deriv Φ (y + u * t) * exp (-t) := by
    dsimp [f]
    rw [integral_sub hint1 (hint2.const_mul u), integral_const_mul]
  rw [hsplit] at hftc
  have hE : ∀ Ψ : ℝ → ℝ, (∫ t, Ψ (y + u * t) ∂expMeasure 1) =
      ∫ t in Ioi (0 : ℝ), Ψ (y + u * t) * exp (-t) := by
    intro Ψ
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
    simp only [one_mul, smul_eq_mul]
    ring
  rw [hE Φ, hE (deriv Φ), ← hftc]

/-- **Lemma 6 and Remark 8**
(`exps-moments.tex:254, 301`): exponential integration by parts for an arbitrary probability
measure `μ` on `ℝ` with finite absolute moments of all orders. -/
theorem exp_by_parts_general {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ)) (u : ℝ) :
    (∫ y, Φ y ∂μ) =
      (∫ p, Φ (p.1 + u * p.2) ∂(μ.prod (expMeasure 1))) -
        u * ∫ p, deriv Φ (p.1 + u * p.2) ∂(μ.prod (expMeasure 1)) := by
  have hint1 := integrable_comp_add_mul_prod hμ hΦ.continuous hΦ_grow u
  have hint2 := integrable_comp_add_mul_prod hμ (hΦ.continuous_deriv le_rfl) hΦ'_grow u
  rw [integral_prod _ hint1, integral_prod _ hint2, ← integral_const_mul,
    ← integral_sub hint1.integral_prod_left (hint2.integral_prod_left.const_mul u)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦
    exp_by_parts_pointwise hΦ hΦ_grow hΦ'_grow y u)

/-- **Lemma 6** (`exps-moments.tex:254`):
for every `x ∈ ℝ^n` and `u ∈ ℝ`,
`𝔼[Φ(S_x)] = 𝔼[Φ(S_x + u ℰ)] - u 𝔼[Φ'(S_x + u ℰ)]`. -/
theorem exp_by_parts {n : ℕ} (x : Fin n → ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ)) (u : ℝ) :
    (∫ ω, Φ (expLinearComb x ω) ∂iidExpMeasure n) =
      (∫ p, Φ (expLinearComb x p.1 + u * p.2) ∂((iidExpMeasure n).prod (expMeasure 1))) -
        u * ∫ p, deriv Φ (expLinearComb x p.1 + u * p.2)
          ∂((iidExpMeasure n).prod (expMeasure 1)) := by
  have hgen := exp_by_parts_general (integrable_abs_pow_map_expLinearComb x) hΦ hΦ_grow hΦ'_grow u
  rw [integral_map (measurable_expLinearComb x).aemeasurable hΦ.continuous.aestronglyMeasurable,
    integral_map_expLinearComb_prod x hΦ.continuous u,
    integral_map_expLinearComb_prod x (hΦ.continuous_deriv le_rfl) u] at hgen
  exact hgen

/-! ### 3. Lemma 7 and Remark 8: Difference quotients and differentiation -/

private theorem exp_by_parts_iterated {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ)) (u v : ℝ) :
    (∫ p, Φ (p.1 + u * p.2) ∂(μ.prod (expMeasure 1))) =
      (∫ p, Φ (p.1 + u * p.2.1 + v * p.2.2) ∂(μ.prod ((expMeasure 1).prod (expMeasure 1)))) -
        v * ∫ p, deriv Φ (p.1 + u * p.2.1 + v * p.2.2)
          ∂(μ.prod ((expMeasure 1).prod (expMeasure 1))) := by
  let h : ℝ × ℝ → ℝ := fun p ↦ p.1 + u * p.2
  have hmeas : Measurable h := by fun_prop
  have hμu : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) ((μ.prod (expMeasure 1)).map h) := fun k ↦
    (integrable_map_measure (continuous_abs.pow k).aestronglyMeasurable
      hmeas.aemeasurable).mpr (integrable_abs_pow_add_mul_prod hμ u k)
  have hbp := exp_by_parts_general hμu hΦ hΦ_grow hΦ'_grow v
  have hmp := measurePreserving_prodAssoc μ (expMeasure 1) (expMeasure 1)
  have hprod : ((μ.prod (expMeasure 1)).map h).prod (expMeasure 1) =
      ((μ.prod (expMeasure 1)).prod (expMeasure 1)).map (Prod.map h id) := by
    simpa [Measure.map_id] using
      Measure.map_prod_map (μ.prod (expMeasure 1)) (expMeasure 1) hmeas measurable_id
  have hlift : ∀ {Ψ : ℝ → ℝ}, Continuous Ψ →
      (∫ q, Ψ (q.1 + v * q.2) ∂(((μ.prod (expMeasure 1)).map h).prod (expMeasure 1))) =
        ∫ p, Ψ (p.1 + u * p.2.1 + v * p.2.2)
          ∂(μ.prod ((expMeasure 1).prod (expMeasure 1))) := by
    intro Ψ hΨ
    have hcont : Continuous (fun q : ℝ × ℝ ↦ Ψ (q.1 + v * q.2)) := hΨ.comp (by fun_prop)
    rw [hprod, integral_map (hmeas.prodMap measurable_id).aemeasurable hcont.aestronglyMeasurable]
    exact hmp.integral_comp' (g := fun p : ℝ × ℝ × ℝ ↦ Ψ (p.1 + u * p.2.1 + v * p.2.2))
  rw [integral_map hmeas.aemeasurable hΦ.continuous.aestronglyMeasurable,
    hlift hΦ.continuous, hlift (hΦ.continuous_deriv le_rfl)] at hbp
  exact hbp

private theorem integral_swap_exp_pair {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (u v : ℝ) :
    (∫ p, g (p.1 + v * p.2.1 + u * p.2.2) ∂(μ.prod ((expMeasure 1).prod (expMeasure 1)))) =
      ∫ p, g (p.1 + u * p.2.1 + v * p.2.2) ∂(μ.prod ((expMeasure 1).prod (expMeasure 1))) := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.prodComm)
  have hmp : MeasurePreserving e
      (μ.prod ((expMeasure 1).prod (expMeasure 1)))
      (μ.prod ((expMeasure 1).prod (expMeasure 1))) :=
    (MeasurePreserving.id μ).prod
      (Measure.measurePreserving_swap (μ := expMeasure 1) (ν := expMeasure 1))
  have heq := hmp.integral_comp' (g := fun p : ℝ × ℝ × ℝ ↦ g (p.1 + u * p.2.1 + v * p.2.2))
  refine Eq.trans ?_ heq
  congr 1; ext p; congr 1
  change p.1 + v * p.2.1 + u * p.2.2 = p.1 + u * p.2.2 + v * p.2.1
  ring

/-- **Lemma 7 and Remark 8**
(`exps-moments.tex:272, 301`): difference-quotient identity for an arbitrary probability
measure `μ` on `ℝ` with finite absolute moments of all orders. -/
theorem exp_diff_quotient_general {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ))
    {u v : ℝ} (huv : u ≠ v) :
    ((∫ p, Φ (p.1 + v * p.2) ∂(μ.prod (expMeasure 1))) -
      (∫ p, Φ (p.1 + u * p.2) ∂(μ.prod (expMeasure 1)))) / (v - u) =
      ∫ p, deriv Φ (p.1 + u * p.2.1 + v * p.2.2)
        ∂(μ.prod ((expMeasure 1).prod (expMeasure 1))) := by
  have hu := exp_by_parts_iterated hμ hΦ hΦ_grow hΦ'_grow u v
  have hv := exp_by_parts_iterated hμ hΦ hΦ_grow hΦ'_grow v u
  rw [integral_swap_exp_pair (g := Φ) u v, integral_swap_exp_pair (g := deriv Φ) u v] at hv
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  rw [hv, hu]
  field_simp [hvu]
  ring

/-- **Lemma 7, difference-quotient identity** (`exps-moments.tex:272`):
for every `x ∈ ℝ^n` and `u ≠ v`,
`(𝔼[Φ(S_x + v ℰ)] - 𝔼[Φ(S_x + u ℰ)]) / (v - u) = 𝔼[Φ'(S_x + u ℰ + v ℰ')]`. -/
theorem exp_diff_quotient {n : ℕ} (x : Fin n → ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ))
    {u v : ℝ} (huv : u ≠ v) :
    ((∫ p, Φ (expLinearComb x p.1 + v * p.2) ∂((iidExpMeasure n).prod (expMeasure 1))) -
      (∫ p, Φ (expLinearComb x p.1 + u * p.2) ∂((iidExpMeasure n).prod (expMeasure 1)))) /
        (v - u) =
      ∫ p, deriv Φ (expLinearComb x p.1 + u * p.2.1 + v * p.2.2)
        ∂((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1))) := by
  have hgen := exp_diff_quotient_general (integrable_abs_pow_map_expLinearComb x)
    hΦ hΦ_grow hΦ'_grow huv
  rw [integral_map_expLinearComb_prod x hΦ.continuous v,
    integral_map_expLinearComb_prod x hΦ.continuous u,
    integral_map_expLinearComb_prod_prod x (hΦ.continuous_deriv le_rfl) u v] at hgen
  exact hgen

/-- **Lemma 7 and Remark 8, derivative formula**
(`exps-moments.tex:279, 301`): general independent random variable version. -/
theorem hasDerivAt_exp_add_general {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μ)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ)) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ p, Φ (p.1 + t * p.2) ∂(μ.prod (expMeasure 1)))
      (∫ p, deriv Φ (p.1 + u * p.2.1 + u * p.2.2)
        ∂(μ.prod ((expMeasure 1).prod (expMeasure 1)))) u := by
  let ν : Measure (ℝ × ℝ × ℝ) := μ.prod ((expMeasure 1).prod (expMeasure 1))
  have hΦ'_cont : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  rw [hasDerivAt_iff_tendsto_slope]
  have heq : ∀ᶠ v in 𝓝[≠] u,
      slope (fun t : ℝ ↦ ∫ p, Φ (p.1 + t * p.2) ∂(μ.prod (expMeasure 1))) u v =
        ∫ p, deriv Φ (p.1 + u * p.2.1 + v * p.2.2) ∂ν := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [slope_def_field]
    exact exp_diff_quotient_general hμ hΦ hΦ_grow hΦ'_grow (Ne.symm hv)
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  rcases hΦ'_grow.exists_nat_bound with ⟨C, hC, k, hbound⟩
  let B : ℝ × ℝ × ℝ → ℝ := fun p ↦
    C * (1 + 2 ^ k * (2 ^ k * (|p.1| ^ k + |u| ^ k * |p.2.1| ^ k) +
      (|u| + 1) ^ k * |p.2.2| ^ k))
  have hB_int : Integrable B ν := by
    have h1 : Integrable (fun p : ℝ × ℝ × ℝ ↦ |p.1| ^ k) ν :=
      (hμ k).comp_fst ((expMeasure 1).prod (expMeasure 1))
    have h2 : Integrable (fun p : ℝ × ℝ × ℝ ↦ |p.2.1| ^ k) ν :=
      ((integrable_abs_pow_expMeasure k).comp_fst (expMeasure 1)).comp_snd μ
    have h3 : Integrable (fun p : ℝ × ℝ × ℝ ↦ |p.2.2| ^ k) ν :=
      ((integrable_abs_pow_expMeasure k).comp_snd (expMeasure 1)).comp_snd μ
    exact ((integrable_const (1 : ℝ)).add
      ((((h1.add (h2.const_mul (|u| ^ k))).const_mul (2 ^ k)).add
        (h3.const_mul ((|u| + 1) ^ k))).const_mul (2 ^ k))).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
  · refine Eventually.of_forall fun v ↦
      (hΦ'_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦
        p.1 + u * p.2.1 + v * p.2.2)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds u zero_lt_one] with v hv
    refine Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs]
    have hv_abs : |v| ≤ |u| + 1 := by
      have hdist : |v - u| < 1 := by simpa [Real.dist_eq] using hv
      have htri : |v| ≤ |v - u| + |u| := by simpa [sub_add_cancel] using abs_add_le (v - u) u
      linarith
    have hp1 := abs_add_mul_pow_le p.1 u p.2.1 k
    have hp2 := abs_add_mul_pow_le (p.1 + u * p.2.1) v p.2.2 k
    have hpv : |v| ^ k * |p.2.2| ^ k ≤ (|u| + 1) ^ k * |p.2.2| ^ k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg v) hv_abs k)
        (pow_nonneg (abs_nonneg _) k)
    have hpow : |p.1 + u * p.2.1 + v * p.2.2| ^ k ≤
        2 ^ k * (2 ^ k * (|p.1| ^ k + |u| ^ k * |p.2.1| ^ k) + (|u| + 1) ^ k * |p.2.2| ^ k) :=
      hp2.trans (mul_le_mul_of_nonneg_left (add_le_add hp1 hpv) (by positivity))
    exact (hbound _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  · exact Eventually.of_forall fun p ↦
      (hΦ'_cont.comp (by fun_prop : Continuous fun v : ℝ ↦
        p.1 + u * p.2.1 + v * p.2.2)).tendsto u

/-- **Lemma 7, derivative formula for `S_x`** (`exps-moments.tex:279`):
`(∂/∂u) 𝔼[Φ(S_x + u ℰ)] = 𝔼[Φ'(S_x + u ℰ + u ℰ')]`. -/
theorem hasDerivAt_exp_add {n : ℕ} (x : Fin n → ℝ) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ)) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ p, Φ (expLinearComb x p.1 + t * p.2)
        ∂((iidExpMeasure n).prod (expMeasure 1)))
      (∫ p, deriv Φ (expLinearComb x p.1 + u * p.2.1 + u * p.2.2)
        ∂((iidExpMeasure n).prod ((expMeasure 1).prod (expMeasure 1)))) u := by
  have hgen := hasDerivAt_exp_add_general (integrable_abs_pow_map_expLinearComb x)
    hΦ hΦ_grow hΦ'_grow u
  have hfun : (fun t : ℝ ↦ ∫ p, Φ (p.1 + t * p.2)
        ∂(((iidExpMeasure n).map (expLinearComb x)).prod (expMeasure 1))) =
      fun t : ℝ ↦ ∫ p, Φ (expLinearComb x p.1 + t * p.2)
        ∂((iidExpMeasure n).prod (expMeasure 1)) := by
    ext t
    exact integral_map_expLinearComb_prod x hΦ.continuous t
  rw [hfun, integral_map_expLinearComb_prod_prod x (hΦ.continuous_deriv le_rfl) u u] at hgen
  exact hgen

/-- Coordinate partial derivative of `x ↦ 𝔼[Φ(S_x)]` via Lemma 7 (`exps-moments.tex:279`):
`(∂/∂x_j) 𝔼[Φ(S_x)] = 𝔼[Φ'(S_x + x_j ℰ')]`. -/
theorem hasDerivAt_integral_expLinearComb_update {n : ℕ} (x : Fin n → ℝ) (j : Fin n)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_grow : HasPolyGrowth Φ) (hΦ'_grow : HasPolyGrowth (deriv Φ)) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ ω, Φ (expLinearComb (Function.update x j t) ω) ∂iidExpMeasure n)
      (∫ p, deriv Φ (expLinearComb x p.1 + x j * p.2)
        ∂((iidExpMeasure n).prod (expMeasure 1))) (x j) := by
  let Y : (Fin n → ℝ) → ℝ := fun ω ↦ ∑ i ∈ Finset.univ.erase j, x i * ω i
  have hY_meas : Measurable Y :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hY_eq : ∀ (t : ℝ) (ω : Fin n → ℝ),
      expLinearComb (Function.update x j t) ω = Y ω + t * ω j := by
    intro t ω
    rw [expLinearComb_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hindep : IndepFun Y (fun ω : Fin n → ℝ ↦ ω j) (iidExpMeasure n) := by
    have hdisj : Disjoint (Finset.univ.erase j) ({j} : Finset (Fin n)) := by simp
    have hfin := (iIndepFun_eval_iidExpMeasure n).indepFun_finset (Finset.univ.erase j) {j}
      hdisj (fun _ ↦ measurable_pi_apply _)
    have h1 : Measurable (fun f : (i : Finset.univ.erase j) → ℝ ↦ ∑ i, x i.1 * f i) :=
      Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
    have h2 : Measurable (fun f : (i : ({j} : Finset (Fin n))) → ℝ ↦
        f ⟨j, Finset.mem_singleton_self j⟩) := measurable_pi_apply _
    have hcomp := hfin.comp h1 h2
    convert hcomp using 1
    · ext ω
      dsimp [Y]
      exact (Finset.sum_attach (Finset.univ.erase j) (fun i ↦ x i * ω i)).symm
    · rfl
  let μY := (iidExpMeasure n).map Y
  have hpair : (iidExpMeasure n).map (fun ω ↦ (Y ω, ω j)) = μY.prod (expMeasure 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hY_meas.aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hindep, (hasLaw_eval_iidExpMeasure j).map_eq]
  have hμY : ∀ k : ℕ, Integrable (fun y : ℝ ↦ |y| ^ k) μY := by
    intro k
    refine (integrable_map_measure (continuous_abs.pow k).aestronglyMeasurable
      hY_meas.aemeasurable).mpr ?_
    have hY_lc : Y = expLinearComb (Function.update x j 0) := by
      ext ω; rw [hY_eq 0 ω, zero_mul, add_zero]
    rw [hY_lc]
    exact integrable_abs_pow_expLinearComb (Function.update x j 0) k
  have hgen := hasDerivAt_exp_add_general hμY hΦ hΦ_grow hΦ'_grow (x j)
  have hfun : (fun t : ℝ ↦ ∫ p, Φ (p.1 + t * p.2) ∂(μY.prod (expMeasure 1))) =
      (fun t : ℝ ↦ ∫ ω, Φ (expLinearComb (Function.update x j t) ω) ∂iidExpMeasure n) := by
    ext t
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Φ (p.1 + t * p.2)) := hΦ.continuous.comp (by fun_prop)
    rw [← hpair, integral_map (hY_meas.prodMk (measurable_pi_apply j)).aemeasurable
      hcont.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hY_eq t ω])
  have hval : (∫ p, deriv Φ (p.1 + x j * p.2.1 + x j * p.2.2)
        ∂(μY.prod ((expMeasure 1).prod (expMeasure 1)))) =
      ∫ p, deriv Φ (expLinearComb x p.1 + x j * p.2)
        ∂((iidExpMeasure n).prod (expMeasure 1)) := by
    have hmp := measurePreserving_prodAssoc μY (expMeasure 1) (expMeasure 1)
    rw [← hmp.integral_comp'
      (g := fun p : ℝ × ℝ × ℝ ↦ deriv Φ (p.1 + x j * p.2.1 + x j * p.2.2))]
    change (∫ p : (ℝ × ℝ) × ℝ, deriv Φ (p.1.1 + x j * p.1.2 + x j * p.2)
        ∂((μY.prod (expMeasure 1)).prod (expMeasure 1))) = _
    have hprod : (μY.prod (expMeasure 1)).prod (expMeasure 1) =
        ((iidExpMeasure n).prod (expMeasure 1)).map
          (Prod.map (fun ω : Fin n → ℝ ↦ (Y ω, ω j)) id) := by
      rw [← hpair]
      simpa [Measure.map_id] using
        Measure.map_prod_map (iidExpMeasure n) (expMeasure 1)
          (hY_meas.prodMk (measurable_pi_apply j)) measurable_id
    have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ deriv Φ (p.1.1 + x j * p.1.2 + x j * p.2)) :=
      (hΦ.continuous_deriv le_rfl).comp (by fun_prop)
    rw [hprod, integral_map
      ((hY_meas.prodMk (measurable_pi_apply j)).prodMap measurable_id).aemeasurable
      hcont.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hxj : expLinearComb x p.1 = Y p.1 + x j * p.1 j := by
      simpa [Function.update_eq_self] using hY_eq (x j) p.1
    rw [hxj]; rfl
  rwa [hfun, hval] at hgen

/-! ### 4. Lemma 9: Evaluation of the elementary improper integral -/

private theorem integrableOn_one_sub_exp_neg_mul_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (fun u : ℝ ↦ (1 - exp (-u)) * u ^ (-1 - β)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-β)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine hpow.mono'
      (((continuous_const.sub (continuous_exp.comp continuous_neg)).continuousOn.mul
        (continuousOn_id.rpow_const
          (fun u (hu : u ∈ Ioc (0 : ℝ) 1) ↦ Or.inl (ne_of_gt hu.1)))).aestronglyMeasurable
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have h1 : 0 ≤ 1 - exp (-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - exp (-u) ≤ u := by linarith [add_one_le_exp (-u)]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (rpow_nonneg hu0.le _))]
    calc
      (1 - exp (-u)) * u ^ (-1 - β) ≤ u * u ^ (-1 - β) :=
          mul_le_mul_of_nonneg_right h2 (rpow_nonneg hu0.le _)
      _ = u ^ (1 : ℝ) * u ^ (-1 - β) := by rw [rpow_one]
      _ = u ^ (-β) := by rw [← rpow_add hu0]; ring_nf
  · have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-1 - β)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 - exp (-u)) * u ^ (-1 - β)) (Ioi 1) :=
      (continuous_const.sub (continuous_exp.comp continuous_neg)).continuousOn.mul
        (continuousOn_id.rpow_const
          (fun u (hu : u ∈ Ioi (1 : ℝ)) ↦ Or.inl (ne_of_gt (zero_lt_one.trans hu))))
    refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have h1 : 0 ≤ 1 - exp (-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - exp (-u) ≤ 1 := by linarith [exp_pos (-u)]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (rpow_nonneg hu0.le _))]
    simpa using mul_le_mul_of_nonneg_right h2 (rpow_nonneg hu0.le (-1 - β))

private theorem integral_one_sub_exp_neg_mul_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∫ u in Ioi (0 : ℝ), (1 - exp (-u)) * u ^ (-1 - β)) = Real.Gamma (1 - β) / β := by
  let G : ℝ → ℝ := fun u ↦ -(1 - exp (-u)) * u ^ (-β) / β
  let g : ℝ → ℝ := fun u ↦ (1 - exp (-u)) * u ^ (-1 - β) - exp (-u) * u ^ (-β) / β
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (g u) u := by
    intro u hu
    have h0 : HasDerivAt (fun t : ℝ ↦ 1 - exp (-t)) (exp (-u)) u := by
      have := (hasDerivAt_neg u).exp.const_sub (1 : ℝ)
      simpa using this
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 - exp (-t))) (-exp (-u)) u := h0.neg
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-β)) ((-β) * u ^ (-β - 1)) u :=
      hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))
    convert (h1.mul h2).div_const β using 1
    dsimp [g]
    rw [show -β - 1 = -1 - β by ring]
    field_simp [hβ0.ne']; ring
  have hlim0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun u : ℝ ↦ u ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow (by linarith : (1 - β : ℝ) ≠ 0)] using
        (continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto.mono_left
          nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa using hr.div_const β)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : 0 < u := hu
    have h1 : 0 ≤ 1 - exp (-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - exp (-u) ≤ u := by linarith [add_one_le_exp (-u)]
    dsimp [G]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg h1,
      abs_of_nonneg (rpow_nonneg hu0.le _), abs_of_pos hβ0]
    refine div_le_div_of_nonneg_right ?_ hβ0.le
    calc
      (1 - exp (-u)) * u ^ (-β) ≤ u * u ^ (-β) :=
          mul_le_mul_of_nonneg_right h2 (rpow_nonneg hu0.le _)
      _ = u ^ (1 : ℝ) * u ^ (-β) := by rw [rpow_one]
      _ = u ^ (1 - β) := by rw [← rpow_add hu0]; ring_nf
  have hcont0 : ContinuousWithinAt G (Ici 0) 0 := by
    have hG0 : G 0 = 0 := by simp [G]
    have hunion : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    rw [ContinuousWithinAt, hG0, hunion, nhdsWithin_union, tendsto_sup]
    refine ⟨hlim0, ?_⟩
    rw [nhdsWithin_singleton, tendsto_pure_left]
    intro s hs
    simpa [hG0] using mem_of_mem_nhds hs
  have hlimInf : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hβ0).div_const β)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have h1 : 0 ≤ 1 - exp (-u) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have h2 : 1 - exp (-u) ≤ 1 := by linarith [exp_pos (-u)]
    dsimp [G]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg h1,
      abs_of_nonneg (rpow_nonneg hu.le _), abs_of_pos hβ0]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right h2 (rpow_nonneg hu.le _)) hβ0.le
  have hint1 := integrableOn_one_sub_exp_neg_mul_rpow hβ0 hβ1
  have hint2 : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (-β) / β) (Ioi 0) := by
    have hgam := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 - β) (r := 1)
      (by linarith) zero_lt_one
    have hgam' : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ (-β)) (Ioi 0) :=
      hgam.congr_fun (fun u _ ↦ by
        dsimp only; rw [show 1 - β - 1 = -β by ring, one_mul, mul_comm]) measurableSet_Ioi
    exact hgam'.div_const β
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv (hint1.sub hint2) hlimInf
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_self] at hftc
  have hsplit : (∫ u in Ioi (0 : ℝ), g u) =
      (∫ u in Ioi (0 : ℝ), (1 - exp (-u)) * u ^ (-1 - β)) -
        (∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (-β)) / β := by
    dsimp [g]; rw [integral_sub hint1 hint2, integral_div]
  rw [hsplit] at hftc
  have hgam_val : (∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (-β)) = Real.Gamma (1 - β) := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < 1 - β)]
    exact setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ by rw [show 1 - β - 1 = -β by ring])
  rw [hgam_val] at hftc
  linarith

private theorem integral_one_sub_exp_neg_mul_x_rpow {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) :
    (∫ u in Ioi (0 : ℝ), (1 - exp (-(u * x))) * u ^ (-1 - β)) =
      x ^ β * (Real.Gamma (1 - β) / β) := by
  have hscale : (∫ u in Ioi (0 : ℝ), (1 - exp (-(x * u))) * (x * u) ^ (-1 - β)) =
      x⁻¹ * ∫ v in Ioi (0 : ℝ), (1 - exp (-v)) * v ^ (-1 - β) := by
    simpa [mul_zero, smul_eq_mul] using
      integral_comp_mul_left_Ioi (fun v : ℝ ↦ (1 - exp (-v)) * v ^ (-1 - β)) 0 hx
  have hcongr : (∫ u in Ioi (0 : ℝ), (1 - exp (-(u * x))) * u ^ (-1 - β)) =
      x ^ (1 + β) * ∫ u in Ioi (0 : ℝ), (1 - exp (-(x * u))) * (x * u) ^ (-1 - β) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ ?_)
    rw [mul_comm u x, mul_rpow hx.le hu.out.le]
    have hcancel : x ^ (1 + β) * x ^ (-1 - β) = 1 := by
      rw [← rpow_add hx, show (1 + β) + (-1 - β) = 0 by ring, rpow_zero]
    calc
      (1 - exp (-(x * u))) * u ^ (-1 - β)
          = (x ^ (1 + β) * x ^ (-1 - β)) * ((1 - exp (-(x * u))) * u ^ (-1 - β)) := by
            rw [hcancel, one_mul]
      _ = x ^ (1 + β) * ((1 - exp (-(x * u))) * (x ^ (-1 - β) * u ^ (-1 - β))) := by ring
  rw [hcongr, hscale, integral_one_sub_exp_neg_mul_rpow hβ0 hβ1, ← mul_assoc]
  rw [← rpow_neg_one, ← rpow_add hx, show 1 + β + -1 = β by ring]

private theorem integral_rpow_mul_exp_neg_mul_Ioi {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * exp (-(r * x))) = Real.Gamma α * r ^ (-α) := by
  have h1 := TauCeti.Probability.integral_rpow_expMeasure hr (q := α - 1) (by linarith)
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at h1
  have h2 : (∫ x in Ioi (0 : ℝ), (r * exp (-(r * x))) • x ^ (α - 1)) =
      r * ∫ x in Ioi (0 : ℝ), x ^ (α - 1) * exp (-(r * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    simp only [smul_eq_mul]; ring
  rw [h2, show 1 + (α - 1) = α by ring] at h1
  have h3 : (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * exp (-(r * x))) =
      Real.Gamma α / (r * r ^ (α - 1)) := by
    rw [eq_div_iff (mul_ne_zero hr.ne' (rpow_pos_of_pos hr _).ne')]
    have hne : r ^ (α - 1) ≠ 0 := (rpow_pos_of_pos hr _).ne'
    have hmul := congr_arg (· * r ^ (α - 1)) h1
    simp only [div_mul_cancel₀ _ hne] at hmul
    linarith
  rw [h3, rpow_neg hr.le, ← div_eq_mul_inv]
  congr 1
  rw [mul_comm, ← rpow_add_one hr.ne', show α - 1 + 1 = α by ring]

private theorem gamma_repr_one_sub_rpow {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) :
    (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * exp (-x) * (1 - exp (-(u * x)))) =
      Real.Gamma α * (1 - (1 + u) ^ (-α)) := by
  have hint1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα zero_lt_one
  have hint2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα (by linarith : 0 < 1 + u)
  have hsub : (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * exp (-x) * (1 - exp (-(u * x)))) =
      (∫ x in Ioi (0 : ℝ), x ^ (α - 1) * exp (-(1 * x))) -
        ∫ x in Ioi (0 : ℝ), x ^ (α - 1) * exp (-((1 + u) * x)) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
    rw [one_mul, add_mul, one_mul, neg_add, Real.exp_add]; ring
  rw [hsub, integral_rpow_mul_exp_neg_mul_Ioi hα zero_lt_one,
    integral_rpow_mul_exp_neg_mul_Ioi hα (by linarith), one_rpow, mul_one]
  ring

private theorem lintegral_one_sub_one_add_rpow_mul_rpow {α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - (1 + u) ^ (-α)) * u ^ (-1 - β))) =
      ENNReal.ofReal ((Real.Gamma (1 - β) / β) * (Real.Gamma (α + β) / Real.Gamma α)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ → ℝ → ℝ≥0∞ := fun x u ↦
    ENNReal.ofReal (x ^ (α - 1) * exp (-x) * (1 - exp (-(u * x))) * u ^ (-1 - β))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ennreal_ofReal ?_
    exact (((measurable_fst.pow_const (α - 1)).mul
      (Real.measurable_exp.comp measurable_fst.neg)).mul
      (measurable_const.sub (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg))).mul
      (measurable_snd.pow_const (-1 - β))
  have hswap : (∫⁻ u, ∫⁻ x, F x u ∂μ ∂μ) = ∫⁻ x, ∫⁻ u, F x u ∂μ ∂μ :=
    (lintegral_lintegral_swap hF_meas.aemeasurable).symm
  have hlhs : (∫⁻ u, ∫⁻ x, F x u ∂μ ∂μ) =
      ENNReal.ofReal (Real.Gamma α) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - (1 + u) ^ (-α)) * u ^ (-1 - β)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    have hnonneg : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ (α - 1) * exp (-x) * (1 - exp (-(u * x))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (mul_nonneg (rpow_nonneg hx.out.le _) (exp_pos _).le)
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [hx.out])))
    have hint_x : Integrable (fun x : ℝ ↦ x ^ (α - 1) * exp (-x) * (1 - exp (-(u * x)))) μ := by
      have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα zero_lt_one
      have h2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα (by linarith : 0 < 1 + u)
      refine (h1.sub h2).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.sub_apply]
      rw [one_mul, add_mul, one_mul, neg_add, Real.exp_add]; ring
    have hint_eq := ofReal_integral_eq_lintegral_ofReal hint_x hnonneg
    rw [gamma_repr_one_sub_rpow hα hu0.le] at hint_eq
    have hinner : (∫⁻ x, F x u ∂μ) =
        ENNReal.ofReal (u ^ (-1 - β)) *
          ENNReal.ofReal (Real.Gamma α * (1 - (1 + u) ^ (-α))) := by
      calc
        (∫⁻ x, F x u ∂μ)
            = ∫⁻ x, ENNReal.ofReal (u ^ (-1 - β)) *
                ENNReal.ofReal (x ^ (α - 1) * exp (-x) * (1 - exp (-(u * x)))) ∂μ := by
              refine lintegral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
              dsimp [F]
              rw [← ENNReal.ofReal_mul (rpow_nonneg hu0.le _), mul_comm (u ^ (-1 - β))]
        _ = ENNReal.ofReal (u ^ (-1 - β)) *
              ∫⁻ x, ENNReal.ofReal (x ^ (α - 1) * exp (-x) * (1 - exp (-(u * x)))) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (u ^ (-1 - β)) *
              ENNReal.ofReal (Real.Gamma α * (1 - (1 + u) ^ (-α))) := by rw [← hint_eq]
    rw [hinner, ← ENNReal.ofReal_mul (rpow_nonneg hu0.le _),
      ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos hα).le]
    congr 1; ring
  have hrhs : (∫⁻ x, ∫⁻ u, F x u ∂μ ∂μ) =
      ENNReal.ofReal ((Real.Gamma (1 - β) / β) * Real.Gamma (α + β)) := by
    have hstep1 : ∀ᵐ x ∂μ, (∫⁻ u, F x u ∂μ) =
        ENNReal.ofReal ((Real.Gamma (1 - β) / β) * (x ^ (α + β - 1) * exp (-x))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hint_u : Integrable (fun u : ℝ ↦ (1 - exp (-(u * x))) * u ^ (-1 - β)) μ := by
        have hcomp : IntegrableOn (fun u : ℝ ↦ (1 - exp (-(x * u))) * (x * u) ^ (-1 - β))
            (Ioi 0) :=
          (integrableOn_Ioi_comp_mul_left_iff
            (f := fun v : ℝ ↦ (1 - exp (-v)) * v ^ (-1 - β)) 0 hx0).mpr
            (by simpa [mul_zero] using integrableOn_one_sub_exp_neg_mul_rpow hβ0 hβ1)
        have hmul : IntegrableOn
            (fun u : ℝ ↦ x ^ (1 + β) * ((1 - exp (-(x * u))) * (x * u) ^ (-1 - β))) (Ioi 0) :=
          hcomp.const_mul (x ^ (1 + β))
        refine hmul.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [mul_comm u x, mul_rpow hx0.le hu.out.le]
        have hcancel : x ^ (1 + β) * x ^ (-1 - β) = 1 := by
          rw [← rpow_add hx0, show (1 + β) + (-1 - β) = 0 by ring, rpow_zero]
        calc
          x ^ (1 + β) * ((1 - exp (-(x * u))) * (x ^ (-1 - β) * u ^ (-1 - β)))
              = (x ^ (1 + β) * x ^ (-1 - β)) * ((1 - exp (-(x * u))) * u ^ (-1 - β)) := by ring
          _ = (1 - exp (-(x * u))) * u ^ (-1 - β) := by rw [hcancel, one_mul]
      have hnn_u : 0 ≤ᵐ[μ] fun u : ℝ ↦ (1 - exp (-(u * x))) * u ^ (-1 - β) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [hu.out])))
          (rpow_nonneg hu.out.le _)
      have hint_eq := ofReal_integral_eq_lintegral_ofReal hint_u hnn_u
      rw [integral_one_sub_exp_neg_mul_x_rpow hβ0 hβ1 hx0] at hint_eq
      have hfactor : (∫⁻ u, F x u ∂μ) =
          ENNReal.ofReal (x ^ (α - 1) * exp (-x)) *
            ∫⁻ u, ENNReal.ofReal ((1 - exp (-(u * x))) * u ^ (-1 - β)) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        dsimp [F]
        rw [← ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg hx0.le _) (exp_pos _).le)]
        congr 1; ring
      rw [hfactor, ← hint_eq,
        ← ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg hx0.le _) (exp_pos _).le)]
      congr 1
      have hpow : x ^ (α - 1) * x ^ β = x ^ (α + β - 1) := by
        rw [← rpow_add hx0]; congr 1; ring
      calc
        x ^ (α - 1) * exp (-x) * (x ^ β * (Real.Gamma (1 - β) / β))
            = (Real.Gamma (1 - β) / β) * ((x ^ (α - 1) * x ^ β) * exp (-x)) := by ring
        _ = (Real.Gamma (1 - β) / β) * (x ^ (α + β - 1) * exp (-x)) := by rw [hpow]
    rw [lintegral_congr_ae hstep1]
    have hint_x : Integrable
        (fun x : ℝ ↦ (Real.Gamma (1 - β) / β) * (x ^ (α + β - 1) * exp (-x))) μ := by
      have h1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
        (a := α + β) (r := 1) (by linarith) zero_lt_one
      have h1' : IntegrableOn (fun x : ℝ ↦ x ^ (α + β - 1) * exp (-x)) (Ioi 0) :=
        h1.congr_fun (fun x _ ↦ by dsimp only; rw [one_mul]) measurableSet_Ioi
      exact h1'.const_mul _
    have hnn_x : 0 ≤ᵐ[μ]
        fun x : ℝ ↦ (Real.Gamma (1 - β) / β) * (x ^ (α + β - 1) * exp (-x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le hβ0.le)
        (mul_nonneg (rpow_nonneg hx.out.le _) (exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x hnn_x, integral_const_mul]
    have hgam : (∫ x in Ioi (0 : ℝ), x ^ (α + β - 1) * exp (-x)) = Real.Gamma (α + β) := by
      simpa [one_mul, one_rpow] using
        integral_rpow_mul_exp_neg_mul_Ioi (α := α + β) (r := 1) (by linarith) zero_lt_one
    rw [hgam]
  rw [hlhs, hrhs] at hswap
  have hga_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hmul : ENNReal.ofReal (Real.Gamma α) *
      ENNReal.ofReal ((Real.Gamma (1 - β) / β) * (Real.Gamma (α + β) / Real.Gamma α)) =
      ENNReal.ofReal ((Real.Gamma (1 - β) / β) * Real.Gamma (α + β)) := by
    rw [← ENNReal.ofReal_mul hga_pos.le]; congr 1; field_simp [hga_pos.ne']
  rw [← hmul] at hswap
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hga_pos).ne' ENNReal.ofReal_ne_top).mp hswap

private theorem lintegral_one_sub_one_add_sq_div_rpow {s q : ℝ} (hs : 0 < s) (hq0 : 0 < q)
    (hq2 : q < 2) :
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - (1 + t ^ 2 / s) ^ (-(1 + s) / 2)) / t ^ (q + 1))) =
      ENNReal.ofReal ((1 / q) * Real.Gamma (1 - q / 2) *
        (Real.Gamma ((1 + q + s) / 2) / (s ^ (q / 2) * Real.Gamma ((1 + s) / 2)))) := by
  let α : ℝ := (1 + s) / 2
  let β : ℝ := q / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  let φ : ℝ → ℝ := fun t ↦ t ^ 2 / s
  let φ' : ℝ → ℝ := fun t ↦ 2 * t / s
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := fun t _ ↦ by
    simpa [φ, φ', pow_one] using ((hasDerivAt_pow 2 t).div_const s).hasDerivWithinAt (s := Ioi 0)
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    have hsq : a ^ 2 = b ^ 2 := (div_left_inj₀ hs.ne').mp hab
    exact (sq_eq_sq₀ ha.out.le hb.out.le).mp hsq
  have himg : φ '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact div_pos (sq_pos_of_pos ht) hs
    · intro hu
      refine ⟨Real.sqrt (s * u), Real.sqrt_pos.mpr (mul_pos hs hu), ?_⟩
      dsimp [φ]; rw [Real.sq_sqrt (mul_pos hs hu).le, mul_div_cancel_left₀ _ hs.ne']
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((1 - (1 + u) ^ (-α)) * u ^ (-1 - β))
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  have hlin := lintegral_one_sub_one_add_rpow_mul_rpow hα hβ0 hβ1
  rw [hcov] at hlin
  have hfactor : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |φ' t| * g (φ t)) =
      ENNReal.ofReal (2 * s ^ (q / 2)) *
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - (1 + t ^ 2 / s) ^ (-(1 + s) / 2)) / t ^ (q + 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    have hφ'_pos : 0 < φ' t := div_pos (mul_pos zero_lt_two ht0) hs
    dsimp [g, φ, α, β]
    rw [abs_of_pos hφ'_pos, ← ENNReal.ofReal_mul hφ'_pos.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * s ^ (q / 2))]
    congr 1
    rw [show -((1 + s) / 2) = -(1 + s) / 2 by ring]
    have hpow : (t ^ 2 / s) ^ (-1 - q / 2) = s ^ (1 + q / 2) / t ^ (q + 2) := by
      rw [div_rpow (sq_nonneg t) hs.le]
      have h1 : (t ^ 2) ^ (-1 - q / 2) = (t ^ (q + 2))⁻¹ := by
        rw [← rpow_natCast t 2, ← rpow_mul ht0.le, ← rpow_neg ht0.le]; congr 1; ring
      have h2 : s ^ (-1 - q / 2) = (s ^ (1 + q / 2))⁻¹ := by
        rw [← rpow_neg hs.le]; congr 1; ring
      rw [h1, h2, div_inv_eq_mul, inv_mul_eq_div]
    rw [hpow, rpow_add hs, rpow_one, show q + 2 = 1 + (q + 1) by ring, rpow_add ht0, rpow_one]
    dsimp [φ']
    have htn : t ^ (q + 1) ≠ 0 := (rpow_pos_of_pos ht0 _).ne'
    field_simp [hs.ne', ht0.ne', htn]
  rw [hfactor] at hlin
  have hc_pos : 0 < 2 * s ^ (q / 2) := by positivity
  have hval : ENNReal.ofReal (2 * s ^ (q / 2)) *
      ENNReal.ofReal ((1 / q) * Real.Gamma (1 - q / 2) *
        (Real.Gamma ((1 + q + s) / 2) / (s ^ (q / 2) * Real.Gamma ((1 + s) / 2)))) =
      ENNReal.ofReal ((Real.Gamma (1 - β) / β) * (Real.Gamma (α + β) / Real.Gamma α)) := by
    rw [← ENNReal.ofReal_mul hc_pos.le]
    congr 1; dsimp [α, β]
    rw [show (1 + s) / 2 + q / 2 = (1 + q + s) / 2 by ring]
    have hsp : s ^ (q / 2) ≠ 0 := (rpow_pos_of_pos hs _).ne'
    have hga : Real.Gamma ((1 + s) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hq0.ne', hsp, hga]
  rw [← hval] at hlin
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).mp hlin

/-- Integrability of the improper integral in **Lemma 9**
(`exps-moments.tex:310`): for `s > 0` and `0 < q < 2`,
`t ↦ (1 - (1 + t^2 / s)^(-(1 + s)/2)) / t^(q + 1)` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_sub_one_add_sq_div_rpow {s q : ℝ} (hs : 0 < s) (hq0 : 0 < q)
    (hq2 : q < 2) :
    IntegrableOn (fun t : ℝ ↦ (1 - (1 + t ^ 2 / s) ^ (-(1 + s) / 2)) / t ^ (q + 1)) (Ioi 0) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (1 - (1 + t ^ 2 / s) ^ (-(1 + s) / 2)) / t ^ (q + 1)) (Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (rpow_pos_of_pos ht _).ne')
    · refine continuousOn_const.sub (ContinuousOn.rpow_const
        (continuousOn_const.add ((continuousOn_id.pow 2).div_const s))
        (fun t _ ↦ Or.inl (by positivity)))
    · exact continuousOn_id.rpow_const (fun t ht ↦ Or.inl (ne_of_gt ht))
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · rw [lintegral_one_sub_one_add_sq_div_rpow hs hq0 hq2]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hbase : 1 ≤ 1 + t ^ 2 / s := le_add_of_nonneg_right (div_nonneg (sq_nonneg t) hs.le)
    have hpow := rpow_le_one_of_one_le_of_nonpos hbase (by linarith : -(1 + s) / 2 ≤ 0)
    exact div_nonneg (sub_nonneg.mpr hpow) (rpow_nonneg ht.out.le _)

/-- **Lemma 9** (`exps-moments.tex:310`): for `s > 0` and `0 < q < 2`,
`∫_0^∞ (1 - (1 + t^2/s)^(-(1+s)/2)) / t^(q+1) dt`
`= (1/q) Γ(1 - q/2) Γ((1 + q + s)/2) / (s^(q/2) Γ((1 + s)/2))`. -/
theorem integral_one_sub_one_add_sq_div_rpow {s q : ℝ} (hs : 0 < s) (hq0 : 0 < q)
    (hq2 : q < 2) :
    (∫ t in Ioi (0 : ℝ), (1 - (1 + t ^ 2 / s) ^ (-(1 + s) / 2)) / t ^ (q + 1)) =
      (1 / q) * Real.Gamma (1 - q / 2) *
        (Real.Gamma ((1 + q + s) / 2) / (s ^ (q / 2) * Real.Gamma ((1 + s) / 2))) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ (1 - (1 + t ^ 2 / s) ^ (-(1 + s) / 2)) / t ^ (q + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hbase : 1 ≤ 1 + t ^ 2 / s := le_add_of_nonneg_right (div_nonneg (sq_nonneg t) hs.le)
    have hpow := rpow_le_one_of_one_le_of_nonpos hbase (by linarith : -(1 + s) / 2 ≤ 0)
    exact div_nonneg (sub_nonneg.mpr hpow) (rpow_nonneg ht.out.le _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (integrableOn_one_sub_one_add_sq_div_rpow hs hq0 hq2).aestronglyMeasurable,
    lintegral_one_sub_one_add_sq_div_rpow hs hq0 hq2, ENNReal.toReal_ofReal]
  refine mul_nonneg (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le)
    (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg (rpow_nonneg hs.le _) (Real.Gamma_pos_of_pos (by linarith)).le))

/-! ### 5. Lemma 10 and Claim: Monotonicity and limit of `Ψ_β` -/

/-- **Claim in the proof of Lemma 10** (`exps-moments.tex:398`):
for every `β > 0`, `x ↦ R_β(x)` is strictly decreasing on `(0, +∞)`. -/
theorem strictAntiOn_ratioSpecialFun {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (ratioSpecialFun β) (Ioi 0) := by
  let L : ℝ → ℝ := fun x ↦ Real.log (ratioSpecialFun β x)
  have hL_eq : ∀ x ∈ Ioi (0 : ℝ),
      L x = β * Real.log (1 + 1 / x) + Real.log (x + 1 / 2) - Real.log (x + β + 1 / 2) := by
    intro x hx
    have hx0 : 0 < x := hx
    have h1 : 0 < 1 + 1 / x := by positivity
    have h2 : 0 < x + 1 / 2 := by linarith
    have h3 : 0 < x + β + 1 / 2 := by linarith
    dsimp [L]
    rw [ratioSpecialFun_def, Real.log_mul (rpow_pos_of_pos h1 β).ne' (div_pos h2 h3).ne',
      Real.log_rpow h1, Real.log_div h2.ne' h3.ne']
    ring
  have hL_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt L (-β / (x * (x + 1)) + β / ((x + 1 / 2) * (x + β + 1 / 2))) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have h1 : 0 < 1 + 1 / x := by positivity
    have h2 : 0 < x + 1 / 2 := by linarith
    have h3 : 0 < x + β + 1 / 2 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-(1 / x ^ 2)) x := by
      simpa [one_div] using (hasDerivAt_inv hx0.ne').const_add (1 : ℝ)
    have hd_log1 := (hd1.log h1.ne').const_mul β
    have hd_log2 : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1 / 2)) (1 / (x + 1 / 2)) x := by
      simpa using ((hasDerivAt_id x).add_const (1 / 2 : ℝ)).log h2.ne'
    have hd_log3 : HasDerivAt (fun t : ℝ ↦ Real.log (t + β + 1 / 2)) (1 / (x + β + 1 / 2)) x := by
      simpa using (((hasDerivAt_id x).add_const β).add_const (1 / 2 : ℝ)).log h3.ne'
    have hd_sum := (hd_log1.add hd_log2).sub hd_log3
    have hval : β * (-(1 / x ^ 2) / (1 + 1 / x)) + 1 / (x + 1 / 2) - 1 / (x + β + 1 / 2) =
        -β / (x * (x + 1)) + β / ((x + 1 / 2) * (x + β + 1 / 2)) := by
      field_simp [hx0.ne', (by linarith : x + 1 ≠ 0), h2.ne', h3.ne']; ring
    rw [hval] at hd_sum
    exact hd_sum.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) hL_eq)
  have hL_anti : StrictAntiOn L (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.congr (f := fun x : ℝ ↦
          β * Real.log (1 + 1 / x) + Real.log (x + 1 / 2) - Real.log (x + β + 1 / 2)) ?_ hL_eq
      have hc1 : ContinuousOn (fun x : ℝ ↦ β * Real.log (1 + 1 / x)) (Ioi 0) :=
        ((continuousOn_const.add (continuousOn_const.div continuousOn_id
          (fun x hx ↦ ne_of_gt hx))).log
          (fun x hx ↦ by
            simp only [Pi.add_apply, Pi.div_apply, id_eq]
            have : 0 < x := hx; positivity)).const_mul β
      have hc2 : ContinuousOn (fun x : ℝ ↦ Real.log (x + 1 / 2)) (Ioi 0) :=
        (continuousOn_id.add continuousOn_const).log
          (fun x hx ↦ by simp only [Pi.add_apply, id_eq]; have : 0 < x := hx; linarith)
      have hc3 : ContinuousOn (fun x : ℝ ↦ Real.log (x + β + 1 / 2)) (Ioi 0) :=
        ((continuousOn_id.add continuousOn_const).add continuousOn_const).log
          (fun x hx ↦ by simp only [Pi.add_apply, id_eq]; have : 0 < x := hx; linarith)
      exact (hc1.add hc2).sub hc3
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hL_deriv x hx).deriv]
      have hx0 : 0 < x := hx
      have hden1 : 0 < x * (x + 1) := by positivity
      have hcmp : x * (x + 1) < (x + 1 / 2) * (x + β + 1 / 2) := by nlinarith
      have hinv := one_div_lt_one_div_of_lt hden1 hcmp
      have hmul := mul_lt_mul_of_pos_left hinv hβ
      have h1 : β * (1 / ((x + 1 / 2) * (x + β + 1 / 2))) =
          β / ((x + 1 / 2) * (x + β + 1 / 2)) := by ring
      have h2 : β * (1 / (x * (x + 1))) = β / (x * (x + 1)) := by ring
      rw [h1, h2] at hmul
      rw [neg_div]
      linarith
  intro x hx y hy hxy
  have hlt := hL_anti hx hy hxy
  have hx_pos : 0 < ratioSpecialFun β x := ratioSpecialFun_pos hx (by linarith [hx.out])
  have hy_pos : 0 < ratioSpecialFun β y := ratioSpecialFun_pos hy (by linarith [hy.out])
  rw [← Real.exp_log hx_pos, ← Real.exp_log hy_pos]
  exact Real.exp_lt_exp.mpr hlt

private theorem tendsto_mul_div_add_atTop (β c : ℝ) :
    Tendsto (fun x : ℝ ↦ x * β / (x + c)) atTop (𝓝 β) := by
  have hinv : Tendsto (fun x : ℝ ↦ β / (1 + c / x)) atTop (𝓝 β) := by
    have hd : Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hden : Tendsto (fun x : ℝ ↦ 1 + c / x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hd
    have hq := (tendsto_const_nhds (x := β) (f := atTop)).div hden one_ne_zero
    rw [div_one] at hq
    exact hq
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hden : x + c ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 (-c)) hx]
  field_simp [hx0.ne', hden]

/-- **Lemma 10, asymptotic limit** (`exps-moments.tex:371`):
for every `β > 0`, `Ψ_β(x) → 1` as `x → +∞`. -/
theorem tendsto_psiSpecialFun_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (psiSpecialFun β) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (psiSpecialFun β x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ β * Real.log (1 + (β + 1 / 2) / x)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ ↦ (β + 1 / 2) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd : Tendsto (fun x : ℝ ↦ 1 + (β + 1 / 2) / x) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hdiv
      have hl : Tendsto (fun x : ℝ ↦ Real.log (1 + (β + 1 / 2) / x)) atTop (𝓝 0) := by
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
        simpa [Function.comp_def, Real.log_one] using this
      simpa using hl.const_mul β
    have h2 : Tendsto (fun x : ℝ ↦ x * Real.log ((x + β + 1 / 2) / (x + 1 / 2)) - β)
        atTop (𝓝 0) := by
      have hmid : Tendsto (fun x : ℝ ↦ x * Real.log ((x + β + 1 / 2) / (x + 1 / 2)))
          atTop (𝓝 β) := by
        have hlow : Tendsto (fun x : ℝ ↦ x * β / (x + β + 1 / 2)) atTop (𝓝 β) := by
          simpa only [← add_assoc] using tendsto_mul_div_add_atTop β (β + 1 / 2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          hlow (tendsto_mul_div_add_atTop β (1 / 2)) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hpos : 0 < (x + β + 1 / 2) / (x + 1 / 2) := div_pos (by linarith) (by linarith)
          have hlb := Real.one_sub_inv_le_log_of_pos hpos
          rw [inv_div, show 1 - (x + 1 / 2) / (x + β + 1 / 2) = β / (x + β + 1 / 2) by
            field_simp [(by linarith : x + β + 1 / 2 ≠ 0)]; ring] at hlb
          have hmul := mul_le_mul_of_nonneg_left hlb hx.le
          rwa [mul_div_assoc'] at hmul
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hpos : 0 < (x + β + 1 / 2) / (x + 1 / 2) := div_pos (by linarith) (by linarith)
          have hub := Real.log_le_sub_one_of_pos hpos
          rw [show (x + β + 1 / 2) / (x + 1 / 2) - 1 = β / (x + 1 / 2) by
            field_simp [(by linarith : x + 1 / 2 ≠ 0)]; ring] at hub
          simpa [mul_div_assoc'] using mul_le_mul_of_nonneg_left hub hx.le
      simpa [sub_self] using hmid.sub (tendsto_const_nhds (x := β))
    have hbinet : ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ ↦ Real.binetMu (x + c)) atTop (𝓝 0) := by
      intro c hc
      have htop : Tendsto (fun x : ℝ ↦ 1 / (12 * (x + c))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact (Real.binetMu_pos (by linarith)).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact (Real.binetMu_lt_inv_twelve_mul (by linarith)).le
    have hsum : Tendsto
        (fun x : ℝ ↦ β * Real.log (1 + (β + 1 / 2) / x) +
          (x * Real.log ((x + β + 1 / 2) / (x + 1 / 2)) - β) +
          Real.binetMu (x + (β + 1 / 2)) - Real.binetMu (x + 1 / 2)) atTop (𝓝 0) := by
      simpa using ((h1.add h2).add (hbinet (β + 1 / 2) (by linarith))).sub
        (hbinet (1 / 2) (by norm_num))
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hw1 : 0 < x + β + 1 / 2 := by linarith
    have hw2 : 0 < x + 1 / 2 := by linarith
    rw [psiSpecialFun_def,
      Real.log_div (Real.Gamma_pos_of_pos hw1).ne'
        (mul_pos (rpow_pos_of_pos hx β) (Real.Gamma_pos_of_pos hw2)).ne',
      Real.log_mul (rpow_pos_of_pos hx β).ne' (Real.Gamma_pos_of_pos hw2).ne',
      Real.log_rpow hx, Real.log_Gamma_eq_binetMu hw1, Real.log_Gamma_eq_binetMu hw2]
    have hlog1 : Real.log (1 + (β + 1 / 2) / x) = Real.log (x + β + 1 / 2) - Real.log x := by
      rw [show 1 + (β + 1 / 2) / x = (x + β + 1 / 2) / x by field_simp [hx.ne']; ring,
        Real.log_div hw1.ne' hx.ne']
    rw [hlog1, Real.log_div hw1.ne' hw2.ne', show x + (β + 1 / 2) = x + β + 1 / 2 by ring]
    ring
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.log (psiSpecialFun β x))) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hlog
    simpa [Function.comp_def, Real.exp_zero] using this
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact Real.exp_log (psiSpecialFun_pos hx (by linarith))

private theorem psiSpecialFun_eq_mul_ratioSpecialFun {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    psiSpecialFun β x = psiSpecialFun β (x + 1) * ratioSpecialFun β x := by
  rw [psiSpecialFun_def, psiSpecialFun_def, ratioSpecialFun_def]
  have hpos1 : 0 < x + β + 1 / 2 := by linarith
  have hpos2 : 0 < x + 1 / 2 := by linarith
  have hx1 : 0 < x + 1 := by linarith
  rw [show x + 1 + β + 1 / 2 = (x + β + 1 / 2) + 1 by ring,
    show x + 1 + 1 / 2 = (x + 1 / 2) + 1 by ring,
    Real.Gamma_add_one hpos1.ne', Real.Gamma_add_one hpos2.ne',
    show (1 + 1 / x) ^ β = (x + 1) ^ β / x ^ β by
      rw [show 1 + 1 / x = (x + 1) / x by field_simp [hx.ne'], div_rpow hx1.le hx.le]]
  have hg1 : Real.Gamma (x + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos2).ne'
  have hxp : x ^ β ≠ 0 := (rpow_pos_of_pos hx β).ne'
  have hx1p : (x + 1) ^ β ≠ 0 := (rpow_pos_of_pos hx1 β).ne'
  field_simp [hpos1.ne', hpos2.ne', hg1, hxp, hx1p]

/-- Telescoping product identity for `Ψ_β` in terms of `R_β` (`exps-moments.tex:390`):
`Ψ_β(x) = Ψ_β(x + n + 1) ∏_{k=0}^n R_β(x + k)`. -/
theorem psiSpecialFun_eq_mul_prod_ratioSpecialFun {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) (n : ℕ) :
    psiSpecialFun β x =
      psiSpecialFun β (x + (n + 1 : ℕ)) *
        ∏ k ∈ Finset.range (n + 1), ratioSpecialFun β (x + k) := by
  induction n with
  | zero =>
    simpa [Finset.prod_range_one] using psiSpecialFun_eq_mul_ratioSpecialFun hβ hx
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hstep := psiSpecialFun_eq_mul_ratioSpecialFun hβ (x := x + (m + 1 : ℕ)) (by positivity)
    rw [show x + ((m + 1 : ℕ) : ℝ) + 1 = x + ((m + 1 + 1 : ℕ) : ℝ) by push_cast; ring] at hstep
    rw [hstep]
    ring

private theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- **Lemma 10, strict monotonicity** (`exps-moments.tex:371`):
for every `β > 0`, `x ↦ Ψ_β(x)` is strictly decreasing on `(0, +∞)`. -/
theorem strictAntiOn_psiSpecialFun {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (psiSpecialFun β) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hψy_pos : 0 < psiSpecialFun β y := psiSpecialFun_pos hy0 (by linarith)
  have hRx_pos : 0 < ratioSpecialFun β x := ratioSpecialFun_pos hx0 (by linarith)
  have hRy_pos : 0 < ratioSpecialFun β y := ratioSpecialFun_pos hy0 (by linarith)
  have hR_lt : ratioSpecialFun β y < ratioSpecialFun β x :=
    strictAntiOn_ratioSpecialFun hβ hx hy hxy
  have hbound : ∀ n : ℕ,
      (psiSpecialFun β (x + (n + 1 : ℕ)) / psiSpecialFun β (y + (n + 1 : ℕ))) *
          (ratioSpecialFun β x / ratioSpecialFun β y) ≤
        psiSpecialFun β x / psiSpecialFun β y := by
    intro n
    rw [psiSpecialFun_eq_mul_prod_ratioSpecialFun hβ hx0 n,
      psiSpecialFun_eq_mul_prod_ratioSpecialFun hβ hy0 n, mul_div_mul_comm]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (psiSpecialFun_pos (by positivity) (by positivity)).le
        (psiSpecialFun_pos (by positivity) (by positivity)).le)
    rw [← Finset.prod_div_distrib, Finset.prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    have hprod_ge_one :
        1 ≤ ∏ k ∈ Finset.range n,
          (ratioSpecialFun β (x + (k + 1 : ℕ)) / ratioSpecialFun β (y + (k + 1 : ℕ))) := by
      refine one_le_prod_real _ _ (fun k _ ↦ ?_)
      have hkx : 0 < x + (k + 1 : ℕ) := by positivity
      have hky : 0 < y + (k + 1 : ℕ) := by positivity
      have hlt : ratioSpecialFun β (y + (k + 1 : ℕ)) < ratioSpecialFun β (x + (k + 1 : ℕ)) :=
        strictAntiOn_ratioSpecialFun hβ hkx hky (by linarith)
      exact (one_le_div (ratioSpecialFun_pos hky (by linarith))).mpr hlt.le
    calc
      ratioSpecialFun β x / ratioSpecialFun β y
          = 1 * (ratioSpecialFun β x / ratioSpecialFun β y) := (one_mul _).symm
      _ ≤ (∏ k ∈ Finset.range n,
            (ratioSpecialFun β (x + (k + 1 : ℕ)) / ratioSpecialFun β (y + (k + 1 : ℕ)))) *
            (ratioSpecialFun β x / ratioSpecialFun β y) :=
          mul_le_mul_of_nonneg_right hprod_ge_one (div_nonneg hRx_pos.le hRy_pos.le)
  have hlim_shift : ∀ z : ℝ, Tendsto (fun n : ℕ ↦ psiSpecialFun β (z + (n + 1 : ℕ))) atTop (𝓝 1) :=
    fun z ↦ (tendsto_psiSpecialFun_atTop hβ).comp
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hlim : Tendsto
      (fun n : ℕ ↦ (psiSpecialFun β (x + (n + 1 : ℕ)) / psiSpecialFun β (y + (n + 1 : ℕ))) *
        (ratioSpecialFun β x / ratioSpecialFun β y))
      atTop (𝓝 (ratioSpecialFun β x / ratioSpecialFun β y)) := by
    simpa using ((hlim_shift x).div (hlim_shift y) one_ne_zero).mul_const
      (ratioSpecialFun β x / ratioSpecialFun β y)
  have hratio_le := le_of_tendsto hlim (Eventually.of_forall hbound)
  have hone_lt : 1 < ratioSpecialFun β x / ratioSpecialFun β y := (one_lt_div hRy_pos).mpr hR_lt
  exact (one_lt_div hψy_pos).mp (hone_lt.trans_le hratio_le)

/-- For all `β > 0` and `x > 0`, `1 < Ψ_β(x)` (immediate consequence of Lemma 10). -/
theorem one_lt_psiSpecialFun {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    1 < psiSpecialFun β x := by
  have hge : 1 ≤ psiSpecialFun β (x + 1) := by
    refine le_of_tendsto (tendsto_psiSpecialFun_atTop hβ) ?_
    filter_upwards [eventually_gt_atTop (x + 1)] with y hy
    have hx1 : (0 : ℝ) < x + 1 := by linarith
    have hy0 : (0 : ℝ) < y := by linarith
    exact (strictAntiOn_psiSpecialFun hβ hx1 hy0 hy).le
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hlt : psiSpecialFun β (x + 1) < psiSpecialFun β x :=
    strictAntiOn_psiSpecialFun hβ hx hx1 (by linarith)
  exact hge.trans_lt hlt

end Papers.arxiv_2602_03058

end
