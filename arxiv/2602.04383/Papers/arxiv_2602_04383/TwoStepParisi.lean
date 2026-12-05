module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383. Original
paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exact Two-Step Parisi Functional Evaluation (`arXiv:2602.04383v1`)

Formalizes the two-atom (2-step replica symmetry breaking) Parisi probability measure
`twoAtomParisiMeasure` on `[0, 1]`, its cumulative distribution function, an exponential-growth
Gaussian convolution addition identity, and the exact closed-form evaluation of the Parisi
functional `paperParisiFunctional` at a two-atom measure under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_04383.twoAtomParisiMeasure`: two-atom Parisi measure
  $(1 - m)\delta_{q_1} + m\delta_{q_2}$ for $q_1, q_2 \in [0, 1]$ and $m \in (0, 1)$.
- `Papers.arxiv_2602_04383.parisiCDF_twoAtomParisiMeasure`: piecewise-constant evaluation of
  `parisiCDF` for `twoAtomParisiMeasure` when $q_1 \le q_2$.
- `Papers.arxiv_2602_04383.integral_gaussianReal_add_sqrt_exp_bound`: Gaussian convolution
  identity $\mathbb{E}[f(x + Z_1\sqrt{v_1} + Z_2\sqrt{v_2})] = \mathbb{E}[f(x + Z\sqrt{v_1+v_2})]$
  under exponential growth $|f(y)| \le A e^{B|y|}$.
- `Papers.arxiv_2602_04383.paperParisiFunctional_twoAtomParisiMeasure`: exact closed-form
  evaluation of `paperParisiFunctional c β h` at `twoAtomParisiMeasure` for $q_1 \le q_2$.
-/

public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Two-Atom Parisi Measure and Cumulative Distribution Function -/

section TwoAtomMeasure

/-- Two-atom Parisi probability measure $(1 - m)\delta_{q_1} + m\delta_{q_2}$ on $[0, 1]$ for
$q_1, q_2 \in [0, 1]$ and $m \in (0, 1)$. -/
@[expose] noncomputable def twoAtomParisiMeasure (q₁ q₂ : ℝ) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) : ParisiMeasure :=
  ProbabilityMeasure.convexComb
    ((ENNReal.ofReal_add (sub_nonneg.mpr hm1.le) hm0.le).symm.trans
      ((congrArg ENNReal.ofReal (sub_add_cancel 1 m)).trans ENNReal.ofReal_one))
    (parisiDirac q₁ hq₁) (parisiDirac q₂ hq₂)

lemma twoAtomParisiMeasure_def (q₁ q₂ : ℝ) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1 =
      ProbabilityMeasure.convexComb
        ((ENNReal.ofReal_add (sub_nonneg.mpr hm1.le) hm0.le).symm.trans
          ((congrArg ENNReal.ofReal (sub_add_cancel 1 m)).trans ENNReal.ofReal_one))
        (parisiDirac q₁ hq₁) (parisiDirac q₂ hq₂) := rfl

@[simp, grind =] lemma coe_twoAtomParisiMeasure (q₁ q₂ : ℝ) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) :
    (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1 : Measure (Set.Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (1 - m) • Measure.dirac ⟨q₁, hq₁⟩ +
        ENNReal.ofReal m • Measure.dirac ⟨q₂, hq₂⟩ := by
  rw [twoAtomParisiMeasure_def, ProbabilityMeasure.toMeasure_convexComb,
    coe_parisiDirac, coe_parisiDirac]

/-- Cumulative distribution function of `twoAtomParisiMeasure` for $q_1 \le q_2$:
$\alpha(t) = 0$ for $t < q_1$, $1 - m$ for $q_1 \le t < q_2$, and $1$ for $q_2 \le t$. -/
theorem parisiCDF_twoAtomParisiMeasure {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (t : ℝ) :
    parisiCDF (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) t =
      if t < q₁ then 0 else if t < q₂ then 1 - m else 1 := by
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hne₁ : ENNReal.ofReal (1 - m) *
      ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t}.indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞) ⟨q₁, hq₁⟩) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases h : q₁ ≤ t <;> simp [Set.indicator, h])
  have hne₂ : ENNReal.ofReal m *
      ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t}.indicator
        (1 : Set.Icc (0 : ℝ) 1 → ℝ≥0∞) ⟨q₂, hq₂⟩) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases h : q₂ ≤ t <;> simp [Set.indicator, h])
  rw [parisiCDF_def, Measure.real, coe_twoAtomParisiMeasure, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas,
    ENNReal.toReal_add hne₁ hne₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hm1.le), ENNReal.toReal_ofReal hm0.le]
  by_cases h1 : t < q₁
  · have h2 : ¬ q₁ ≤ t := not_le.mpr h1
    have h3 : ¬ q₂ ≤ t := not_le.mpr (lt_of_lt_of_le h1 hle)
    simp [Set.indicator, h1, h2, h3]
  · have h2 : q₁ ≤ t := not_lt.mp h1
    by_cases h3 : t < q₂
    · have h4 : ¬ q₂ ≤ t := not_le.mpr h3
      simp [Set.indicator, h1, h2, h3, h4]
    · have h4 : q₂ ≤ t := not_lt.mp h3
      simp [Set.indicator, h1, h2, h3, h4]

end TwoAtomMeasure

/-! ### Gaussian Convolution Addition under Exponential Growth -/

section GaussianAddition

private lemma integrable_exp_mul_abs_gaussianReal_local (C : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (C * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal |C|).add
    (integrable_exp_mul_gaussianReal (-|C|))).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 x with hx | hx
  · have hle : C * |x| ≤ |C| * x := by
      rw [abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hx
    exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hle : C * |x| ≤ (-|C|) * x := by
      rw [abs_of_neg hx, show (-|C|) * x = |C| * (-x) by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (neg_pos.mpr hx).le
    exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Gaussian convolution addition identity for continuous functions of exponential growth:
if $|f(y)| \le A e^{B|y|}$ ($A, B \ge 0$) and $v_1, v_2 \ge 0$, then summing independent centered
Gaussians of variances $v_1$ and $v_2$ yields a Gaussian of variance $v_1 + v_2$. -/
theorem integral_gaussianReal_add_sqrt_exp_bound {f : ℝ → ℝ} (hf : Continuous f)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hbound : ∀ y, |f y| ≤ A * Real.exp (B * |y|))
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (x : ℝ) :
    (∫ z₁, ∫ z₂, f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      ∫ z, f (x + z * Real.sqrt (v₁ + v₂)) ∂gaussianReal 0 1 := by
  let μ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hint₂ :
      Integrable (fun p : ℝ × ℝ ↦ f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) μ₂ := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (A * Real.exp (B * |x|)) *
        (Real.exp ((B * Real.sqrt v₁) * |p.1|) *
          Real.exp ((B * Real.sqrt v₂) * |p.2|))) μ₂ :=
      ((integrable_exp_mul_abs_gaussianReal_local (B * Real.sqrt v₁)).mul_prod
        (integrable_exp_mul_abs_gaussianReal_local (B * Real.sqrt v₂))).const_mul _
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂| ≤
        |x| + Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2| := by
      calc |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂|
        _ ≤ |x + p.1 * Real.sqrt v₁| + |p.2 * Real.sqrt v₂| := abs_add_le _ _
        _ ≤ (|x| + |p.1 * Real.sqrt v₁|) + |p.2 * Real.sqrt v₂| := by
          gcongr; exact abs_add_le _ _
        _ = |x| + Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _)]
          ring
    have hexp : Real.exp (B * |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂|) ≤
        Real.exp (B * |x|) * (Real.exp ((B * Real.sqrt v₁) * |p.1|) *
          Real.exp ((B * Real.sqrt v₂) * |p.2|)) := by
      have hmul : B * |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂| ≤
          B * |x| + ((B * Real.sqrt v₁) * |p.1| + (B * Real.sqrt v₂) * |p.2|) := by
        calc B * |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂|
          _ ≤ B * (|x| + Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2|) :=
            mul_le_mul_of_nonneg_left h1 hB
          _ = B * |x| + ((B * Real.sqrt v₁) * |p.1| + (B * Real.sqrt v₂) * |p.2|) := by ring
      calc Real.exp (B * |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂|)
        _ ≤ Real.exp (B * |x| + ((B * Real.sqrt v₁) * |p.1| +
              (B * Real.sqrt v₂) * |p.2|)) := Real.exp_le_exp.mpr hmul
        _ = Real.exp (B * |x|) * (Real.exp ((B * Real.sqrt v₁) * |p.1|) *
              Real.exp ((B * Real.sqrt v₂) * |p.2|)) := by
          rw [Real.exp_add, Real.exp_add]
    calc |f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)|
      _ ≤ A * Real.exp (B * |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂|) := hbound _
      _ ≤ A * (Real.exp (B * |x|) * (Real.exp ((B * Real.sqrt v₁) * |p.1|) *
            Real.exp ((B * Real.sqrt v₂) * |p.2|))) := mul_le_mul_of_nonneg_left hexp hA
      _ = (A * Real.exp (B * |x|)) * (Real.exp ((B * Real.sqrt v₁) * |p.1|) *
            Real.exp ((B * Real.sqrt v₂) * |p.2|)) := by ring
  have hlaw : μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)) := by
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    have hcf₁ : charFun (μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) t =
        Complex.exp (-(((v₁ + v₂ : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      have hsplit : (fun p : ℝ × ℝ ↦
          Complex.exp ((t : ℂ) * ((p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂ : ℝ) : ℂ) *
            Complex.I)) =
          fun p : ℝ × ℝ ↦
            Complex.exp (((t * Real.sqrt v₁ : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I) *
              Complex.exp (((t * Real.sqrt v₂ : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
        ext p
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hsplit]
      have hprod := integral_prod_mul
        (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun z₁ : ℝ ↦ Complex.exp (((t * Real.sqrt v₁ : ℝ) : ℂ) * (z₁ : ℂ) * Complex.I))
        (fun z₂ : ℝ ↦ Complex.exp (((t * Real.sqrt v₂ : ℝ) : ℂ) * (z₂ : ℂ) * Complex.I))
      dsimp only [μ₂]
      rw [hprod, ← charFun_apply_real, ← charFun_apply_real,
        charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul, Complex.ofReal_mul, Complex.ofReal_add]
      have hsq₁ : (Real.sqrt v₁ : ℂ) ^ 2 = (v₁ : ℂ) := by
        exact_mod_cast Real.sq_sqrt hv₁
      have hsq₂ : (Real.sqrt v₂ : ℂ) ^ 2 = (v₂ : ℂ) := by
        exact_mod_cast Real.sq_sqrt hv₂
      calc -(((t : ℂ) * Real.sqrt v₁) ^ 2 / 2) + -(((t : ℂ) * Real.sqrt v₂) ^ 2 / 2)
        _ = -(((t : ℂ) ^ 2 * ((Real.sqrt v₁ : ℂ) ^ 2 + (Real.sqrt v₂ : ℂ) ^ 2)) / 2) := by ring
        _ = -(((v₁ : ℂ) + (v₂ : ℂ)) * (t : ℂ) ^ 2 / 2) := by rw [hsq₁, hsq₂]; ring
    have hcf₂ : charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂))) t =
        Complex.exp (-(((v₁ + v₂ : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      have heq : (fun z : ℝ ↦
          Complex.exp ((t : ℂ) * ((z * Real.sqrt (v₁ + v₂) : ℝ) : ℂ) * Complex.I)) =
          fun z : ℝ ↦
            Complex.exp (((t * Real.sqrt (v₁ + v₂) : ℝ) : ℂ) * (z : ℂ) * Complex.I) := by
        ext z; congr 1; push_cast; ring
      rw [heq, ← charFun_apply_real, charFun_gaussianReal]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul, Complex.ofReal_mul]
      have hsq : (Real.sqrt (v₁ + v₂) : ℂ) ^ 2 = ((v₁ + v₂ : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (add_nonneg hv₁ hv₂)
      calc -(((t : ℂ) * Real.sqrt (v₁ + v₂)) ^ 2 / 2)
        _ = -((Real.sqrt (v₁ + v₂) : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) := by ring
        _ = -(((v₁ + v₂ : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by rw [hsq]
    exact hcf₁.trans hcf₂.symm
  calc (∫ z₁, ∫ z₂, f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1)
    _ = ∫ p : ℝ × ℝ, f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) ∂μ₂ := by
      simpa only [add_assoc] using (integral_prod _ hint₂).symm
    _ = ∫ y : ℝ, f (x + y)
          ∂(μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ y : ℝ, f (x + y) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂))) := by
      rw [hlaw]
    _ = ∫ z, f (x + z * Real.sqrt (v₁ + v₂)) ∂gaussianReal 0 1 := by
      rw [integral_map (by fun_prop) (by fun_prop)]

private lemma integral_gaussianReal_add_sqrt_linear {f : ℝ → ℝ} (hf : Continuous f)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hbound : ∀ y, |f y| ≤ A + B * |y|)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (x : ℝ) :
    (∫ z₁, ∫ z₂, f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      ∫ z, f (x + z * Real.sqrt (v₁ + v₂)) ∂gaussianReal 0 1 := by
  refine integral_gaussianReal_add_sqrt_exp_bound hf (add_nonneg hA hB) zero_le_one
    (fun y ↦ ?_) hv₁ hv₂ x
  have h1 : A + B * |y| ≤ (A + B) * (1 + |y|) := by nlinarith [abs_nonneg y]
  have h2 : (A + B) * (1 + |y|) ≤ (A + B) * Real.exp (1 * |y|) := by
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |y|]) (add_nonneg hA hB)
  exact (hbound y).trans (h1.trans h2)

end GaussianAddition

/-! ### Exact Two-Step Parisi Functional Evaluation -/

section TwoStepEvaluation

private lemma filter_range_eq_range_card {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ {a b : ℕ}, a ≤ b → P b → P a) (N : ℕ) :
    Finset.filter P (Finset.range N) =
      Finset.range (Finset.filter P (Finset.range N)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hPN : P N
    · have hall : Finset.filter P (Finset.range N) = Finset.range N :=
        Finset.filter_true_of_mem fun r hr ↦ hdown (Nat.le_of_lt (Finset.mem_range.mp hr)) hPN
      rw [ite_eq_left_iff.mpr fun h ↦ (h hPN).elim, hall,
        Finset.card_insert_of_notMem Finset.notMem_range_self, Finset.card_range,
        Finset.range_add_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hPN h).elim]
      exact ih

private noncomputable def dyadicCutoff (q : ℝ) (n : ℕ) : ℕ :=
  (Finset.filter (fun r : ℕ ↦ (r : ℝ) / (2 : ℝ) ^ n < q) (Finset.range (2 ^ n))).card

private lemma dyadicCutoff_le (q : ℝ) (n : ℕ) : dyadicCutoff q n ≤ 2 ^ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range (2 ^ n))

private lemma dyadicCutoff_mono {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (n : ℕ) :
    dyadicCutoff q₁ n ≤ dyadicCutoff q₂ n :=
  Finset.card_le_card fun _ hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨hr.1, lt_of_lt_of_le hr.2 hq⟩

private lemma lt_dyadicCutoff_iff (q : ℝ) (n r : ℕ) :
    r < dyadicCutoff q n ↔ r < 2 ^ n ∧ (r : ℝ) / (2 : ℝ) ^ n < q := by
  classical
  have hfilt : Finset.filter (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ n < q) (Finset.range (2 ^ n)) =
      Finset.range (dyadicCutoff q n) :=
    filter_range_eq_range_card (P := fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ n < q)
      (fun {a b} hab hb ↦ lt_of_le_of_lt
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)) hb) (2 ^ n)
  rw [← Finset.mem_range, ← hfilt, Finset.mem_filter, Finset.mem_range]

private lemma tendsto_dyadicCutoff_div {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 q) := by
  rcases hq.1.eq_or_lt with rfl | hq0
  · have hz : (fun n : ℕ ↦ (dyadicCutoff 0 n : ℝ) / (2 : ℝ) ^ n) = 0 := by
      ext n
      have h0 : dyadicCutoff 0 n = 0 := by
        by_contra hne
        have hlt := (lt_dyadicCutoff_iff 0 n 0).mp (Nat.pos_of_ne_zero hne)
        norm_num at hlt
      simp [h0]
    rw [hz]; exact tendsto_const_nhds
  · have hlo : ∀ n : ℕ, q ≤ (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n := fun n ↦ by
      rcases (dyadicCutoff_le q n).eq_or_lt with heq | hlt
      · rw [heq]; push_cast; rw [div_self (by positivity)]; exact hq.2
      · by_contra hnot
        push Not at hnot
        exact lt_irrefl _ ((lt_dyadicCutoff_iff q n (dyadicCutoff q n)).mpr ⟨hlt, hnot⟩)
    have hhi : ∀ n : ℕ, (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n ≤ q + (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hpos : 1 ≤ dyadicCutoff q n := by
        by_contra h0
        have hlt : 0 < dyadicCutoff q n := (lt_dyadicCutoff_iff q n 0).mpr ⟨by positivity, by simpa⟩
        omega
      have hprev := ((lt_dyadicCutoff_iff q n (dyadicCutoff q n - 1)).mp (by omega)).2
      rw [Nat.cast_sub hpos, Nat.cast_one, sub_div, one_div, ← inv_pow] at hprev
      linarith
    have htendHi : Tendsto (fun n : ℕ ↦ q + (1 / 2 : ℝ) ^ n) atTop (𝓝 q) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htendHi hlo hhi

private lemma continuous_parisiTerminal : Continuous parisiTerminal := by
  rw [show parisiTerminal = fun x : ℝ ↦ Real.log (2 * Real.cosh x) from
    funext parisiTerminal_def]
  exact (continuous_const.mul Real.continuous_cosh).log
    fun x ↦ (mul_pos two_pos (Real.cosh_pos x)).ne'

private lemma parisiTerminal_ge_log_two (x : ℝ) : Real.log 2 ≤ parisiTerminal x := by
  rw [parisiTerminal_def]
  exact Real.log_le_log (by norm_num) (by linarith [Real.one_le_cosh x])

private lemma parisiTerminal_le_log_two_add_abs (x : ℝ) :
    parisiTerminal x ≤ Real.log 2 + |x| := by
  have hle : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  rw [parisiTerminal_def, Real.log_mul two_ne_zero (Real.cosh_pos x).ne']
  linarith [(Real.log_le_log (Real.cosh_pos x) hle).trans_eq (Real.log_exp |x|)]

private lemma integrable_exp_mul_parisiTerminal_affine {a : ℝ} (ha : 0 ≤ a) (u b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (a * parisiTerminal (u + z * b))) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs_gaussianReal_local (a * |b|)).const_mul
    (Real.exp (a * (Real.log 2 + |u|)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_parisiTerminal.comp (by fun_prop)))).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hpt : parisiTerminal (u + z * b) ≤ (Real.log 2 + |u|) + |b| * |z| := by
    have h1 := parisiTerminal_le_log_two_add_abs (u + z * b)
    have h2 : |u + z * b| ≤ |u| + |b| * |z| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, mul_comm |z|])
    linarith
  have hmul : a * parisiTerminal (u + z * b) ≤ a * (Real.log 2 + |u|) + (a * |b|) * |z| := by
    nlinarith [mul_le_mul_of_nonneg_left hpt ha]
  calc Real.exp (a * parisiTerminal (u + z * b))
    _ ≤ Real.exp (a * (Real.log 2 + |u|) + (a * |b|) * |z|) := Real.exp_le_exp.mpr hmul
    _ = Real.exp (a * (Real.log 2 + |u|)) * Real.exp ((a * |b|) * |z|) := Real.exp_add _ _

private lemma integral_exp_mul_parisiTerminal_pos {a : ℝ} (ha : 0 ≤ a) (u b : ℝ) :
    0 < ∫ z : ℝ, Real.exp (a * parisiTerminal (u + z * b)) ∂gaussianReal 0 1 := by
  refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_mul_parisiTerminal_affine ha u b)).mpr ?_
  have hsupp : Function.support (fun z : ℝ ↦ Real.exp (a * parisiTerminal (u + z * b))) =
      Set.univ := by
    ext z; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]; norm_num

private noncomputable def twoStepInner (a v x : ℝ) : ℝ :=
  a⁻¹ * Real.log (∫ z₂, Real.exp (a * parisiTerminal (x + z₂ * Real.sqrt v)) ∂gaussianReal 0 1)

private lemma twoStepInner_zero_var {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    twoStepInner a 0 x = parisiTerminal x := by
  simp [twoStepInner, Real.sqrt_zero, inv_mul_cancel_left₀ ha]

private lemma continuous_twoStepInner {a : ℝ} (ha : 0 < a) (v : ℝ) :
    Continuous (twoStepInner a v) := by
  have hint : Continuous (fun y : ℝ ↦
      ∫ z₂, Real.exp (a * parisiTerminal (y + z₂ * Real.sqrt v)) ∂gaussianReal 0 1) := by
    rw [continuous_iff_continuousAt]
    intro y₀
    refine continuousAt_of_dominated
      (bound := fun z₂ : ℝ ↦
        Real.exp (a * (Real.log 2 + |y₀| + 1)) * Real.exp ((a * Real.sqrt v) * |z₂|))
      (Eventually.of_forall fun y ↦ (Real.continuous_exp.comp
        (continuous_const.mul (continuous_parisiTerminal.comp (by fun_prop)))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy ↦
        Eventually.of_forall fun z₂ ↦ ?_)
      ((integrable_exp_mul_abs_gaussianReal_local (a * Real.sqrt v)).const_mul _)
      (Eventually.of_forall fun z₂ ↦
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_parisiTerminal.comp (by fun_prop)))).continuousAt)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hyDist : |y - y₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hy' : |y| ≤ |y₀| + 1 := by linarith [abs_sub_abs_le_abs_sub y y₀]
    have hpt : parisiTerminal (y + z₂ * Real.sqrt v) ≤
        (Real.log 2 + |y₀| + 1) + Real.sqrt v * |z₂| := by
      have h1 := parisiTerminal_le_log_two_add_abs (y + z₂ * Real.sqrt v)
      have h2 : |y + z₂ * Real.sqrt v| ≤ |y| + Real.sqrt v * |z₂| := by
        calc |y + z₂ * Real.sqrt v|
          _ ≤ |y| + |z₂ * Real.sqrt v| := abs_add_le _ _
          _ = |y| + Real.sqrt v * |z₂| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      linarith
    have hmul : a * parisiTerminal (y + z₂ * Real.sqrt v) ≤
        a * (Real.log 2 + |y₀| + 1) + (a * Real.sqrt v) * |z₂| := by
      nlinarith [mul_le_mul_of_nonneg_left hpt ha.le]
    calc Real.exp (a * parisiTerminal (y + z₂ * Real.sqrt v))
      _ ≤ Real.exp (a * (Real.log 2 + |y₀| + 1) + (a * Real.sqrt v) * |z₂|) :=
        Real.exp_le_exp.mpr hmul
      _ = Real.exp (a * (Real.log 2 + |y₀| + 1)) * Real.exp ((a * Real.sqrt v) * |z₂|) :=
        Real.exp_add _ _
  exact continuous_const.mul (hint.log fun y ↦
    (integral_exp_mul_parisiTerminal_pos ha.le y (Real.sqrt v)).ne')

private lemma log_two_le_twoStepInner {a : ℝ} (ha : 0 < a) (v x : ℝ) :
    Real.log 2 ≤ twoStepInner a v x := by
  have h1 : ∫ _ : ℝ, Real.exp (a * Real.log 2) ∂gaussianReal 0 1 =
      Real.exp (a * Real.log 2) := by simp
  have hle : Real.exp (a * Real.log 2) ≤
      ∫ z₂, Real.exp (a * parisiTerminal (x + z₂ * Real.sqrt v)) ∂gaussianReal 0 1 := by
    rw [← h1]
    refine integral_mono (integrable_const _)
      (integrable_exp_mul_parisiTerminal_affine ha.le x (Real.sqrt v)) fun z₂ ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (parisiTerminal_ge_log_two _) ha.le)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ha.le)
  rwa [inv_mul_cancel_left₀ ha.ne'] at hmul

private lemma one_le_integral_exp_mul_abs_gaussianReal {C : ℝ} (hC : 0 ≤ C) :
    1 ≤ ∫ z : ℝ, Real.exp (C * |z|) ∂gaussianReal 0 1 := by
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  rw [← h1]
  refine integral_mono (integrable_const 1)
    (integrable_exp_mul_abs_gaussianReal_local C) fun z ↦
    Real.one_le_exp (mul_nonneg hC (abs_nonneg z))

private lemma twoStepInner_le_of_le {a : ℝ} (ha : 0 < a) {v M : ℝ} (hM : v ≤ M) (x : ℝ) :
    twoStepInner a v x ≤
      Real.log 2 + a⁻¹ * Real.log (∫ z₂, Real.exp (a * Real.sqrt M * |z₂|) ∂gaussianReal 0 1) +
        |x| := by
  set K : ℝ := ∫ z₂, Real.exp (a * Real.sqrt M * |z₂|) ∂gaussianReal 0 1
  have hK1 : 1 ≤ K := one_le_integral_exp_mul_abs_gaussianReal
    (mul_nonneg ha.le (Real.sqrt_nonneg M))
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hIpos : 0 < ∫ z₂, Real.exp (a * parisiTerminal (x + z₂ * Real.sqrt v)) ∂gaussianReal 0 1 :=
    integral_exp_mul_parisiTerminal_pos ha.le x (Real.sqrt v)
  have hsq : Real.sqrt v ≤ Real.sqrt M := Real.sqrt_le_sqrt hM
  have hle : ∫ z₂, Real.exp (a * parisiTerminal (x + z₂ * Real.sqrt v)) ∂gaussianReal 0 1 ≤
      Real.exp (a * (Real.log 2 + |x|)) * K := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_exp_mul_parisiTerminal_affine ha.le x (Real.sqrt v))
      ((integrable_exp_mul_abs_gaussianReal_local (a * Real.sqrt M)).const_mul _) fun z₂ ↦ ?_
    have h1 : |x + z₂ * Real.sqrt v| ≤ |x| + Real.sqrt M * |z₂| := by
      calc |x + z₂ * Real.sqrt v|
        _ ≤ |x| + |z₂ * Real.sqrt v| := abs_add_le _ _
        _ = |x| + Real.sqrt v * |z₂| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
        _ ≤ |x| + Real.sqrt M * |z₂| := by gcongr
    have hpt : parisiTerminal (x + z₂ * Real.sqrt v) ≤ Real.log 2 + |x| + Real.sqrt M * |z₂| :=
      (parisiTerminal_le_log_two_add_abs _).trans (by linarith)
    calc Real.exp (a * parisiTerminal (x + z₂ * Real.sqrt v))
      _ ≤ Real.exp (a * (Real.log 2 + |x|) + (a * Real.sqrt M) * |z₂|) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hpt ha.le])
      _ = Real.exp (a * (Real.log 2 + |x|)) * Real.exp (a * Real.sqrt M * |z₂|) := by
        rw [Real.exp_add, mul_assoc]
  have hlog := Real.log_le_log hIpos hle
  rw [Real.log_mul (Real.exp_pos _).ne' hKpos.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ha.le)
  rw [mul_add, inv_mul_cancel_left₀ ha.ne'] at hmul
  dsimp only [twoStepInner]
  linarith

private lemma twoStepInner_bounds {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : ℝ, |twoStepInner a v x| ≤ A + B * |x| := by
  let K : ℝ := ∫ z₂, Real.exp (a * Real.sqrt v * |z₂|) ∂gaussianReal 0 1
  have hK1 : 1 ≤ K :=
    one_le_integral_exp_mul_abs_gaussianReal (mul_nonneg ha.le (Real.sqrt_nonneg v))
  refine ⟨Real.log 2 + a⁻¹ * Real.log K, 1,
    add_nonneg (Real.log_nonneg one_le_two)
      (mul_nonneg (inv_nonneg.mpr ha.le) (Real.log_nonneg hK1)),
    zero_le_one, fun x ↦ ?_⟩
  have hnn : 0 ≤ twoStepInner a v x :=
    (Real.log_nonneg one_le_two).trans (log_two_le_twoStepInner ha v x)
  rw [abs_of_nonneg hnn, one_mul]
  exact twoStepInner_le_of_le ha le_rfl x

private lemma abs_twoStepInner_add_sqrt_le {a : ℝ} (ha : 0 < a) {v₁ v₂ M : ℝ}
    (hv₁M : v₁ ≤ M) (hv₂M : v₂ ≤ M) (h z₁ : ℝ) :
    |twoStepInner a v₂ (h + z₁ * Real.sqrt v₁)| ≤
      (Real.log 2 + |h| +
        a⁻¹ * Real.log (∫ z₂, Real.exp (a * Real.sqrt M * |z₂|) ∂gaussianReal 0 1)) +
        Real.sqrt M * |z₁| := by
  have hlo : 0 ≤ twoStepInner a v₂ (h + z₁ * Real.sqrt v₁) :=
    (Real.log_nonneg one_le_two).trans (log_two_le_twoStepInner ha _ _)
  have hhi := twoStepInner_le_of_le ha hv₂M (h + z₁ * Real.sqrt v₁)
  have hsq : Real.sqrt v₁ ≤ Real.sqrt M := Real.sqrt_le_sqrt hv₁M
  have habs : |h + z₁ * Real.sqrt v₁| ≤ |h| + Real.sqrt M * |z₁| := by
    calc |h + z₁ * Real.sqrt v₁|
      _ ≤ |h| + |z₁ * Real.sqrt v₁| := abs_add_le _ _
      _ = |h| + Real.sqrt v₁ * |z₁| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      _ ≤ |h| + Real.sqrt M * |z₁| := by gcongr
  rw [abs_of_nonneg hlo]
  linarith

private lemma tendsto_twoStepInner_add_sqrt {a : ℝ} (ha : 0 < a) {v₁ v₂ : ℕ → ℝ}
    {v₁Lim v₂Lim M : ℝ} (hv₁M : ∀ n, v₁ n ≤ M) (hv₂M : ∀ n, v₂ n ≤ M)
    (htend₁ : Tendsto v₁ atTop (𝓝 v₁Lim)) (htend₂ : Tendsto v₂ atTop (𝓝 v₂Lim))
    (h z₁ : ℝ) :
    Tendsto (fun n : ℕ ↦ twoStepInner a (v₂ n) (h + z₁ * Real.sqrt (v₁ n)))
      atTop (𝓝 (twoStepInner a v₂Lim (h + z₁ * Real.sqrt v₁Lim))) := by
  have htendInner : Tendsto (fun n : ℕ ↦
      ∫ z₂, Real.exp (a * parisiTerminal (h + z₁ * Real.sqrt (v₁ n) + z₂ * Real.sqrt (v₂ n)))
        ∂gaussianReal 0 1)
      atTop
      (𝓝 (∫ z₂, Real.exp (a * parisiTerminal
        (h + z₁ * Real.sqrt v₁Lim + z₂ * Real.sqrt v₂Lim)) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z₂ : ℝ ↦ Real.exp (a * (Real.log 2 + |h| + Real.sqrt M * |z₁|)) *
        Real.exp (a * Real.sqrt M * |z₂|))
      (fun n ↦ (Real.continuous_exp.comp (continuous_const.mul
        (continuous_parisiTerminal.comp (by fun_prop)))).aestronglyMeasurable)
      ((integrable_exp_mul_abs_gaussianReal_local (a * Real.sqrt M)).const_mul _)
      (fun n ↦ Eventually.of_forall fun z₂ ↦ ?_)
      (Eventually.of_forall fun z₂ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      have hsq₁ : Real.sqrt (v₁ n) ≤ Real.sqrt M := Real.sqrt_le_sqrt (hv₁M n)
      have hsq₂ : Real.sqrt (v₂ n) ≤ Real.sqrt M := Real.sqrt_le_sqrt (hv₂M n)
      have habs : |h + z₁ * Real.sqrt (v₁ n) + z₂ * Real.sqrt (v₂ n)| ≤
          |h| + Real.sqrt M * |z₁| + Real.sqrt M * |z₂| := by
        calc |h + z₁ * Real.sqrt (v₁ n) + z₂ * Real.sqrt (v₂ n)|
          _ ≤ |h + z₁ * Real.sqrt (v₁ n)| + |z₂ * Real.sqrt (v₂ n)| := abs_add_le _ _
          _ ≤ (|h| + |z₁ * Real.sqrt (v₁ n)|) + |z₂ * Real.sqrt (v₂ n)| := by
            gcongr; exact abs_add_le _ _
          _ = |h| + Real.sqrt (v₁ n) * |z₁| + Real.sqrt (v₂ n) * |z₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)]; ring
          _ ≤ |h| + Real.sqrt M * |z₁| + Real.sqrt M * |z₂| := by gcongr
      have hpt : parisiTerminal (h + z₁ * Real.sqrt (v₁ n) + z₂ * Real.sqrt (v₂ n)) ≤
          Real.log 2 + |h| + Real.sqrt M * |z₁| + Real.sqrt M * |z₂| :=
        (parisiTerminal_le_log_two_add_abs _).trans (by linarith)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hpt ha.le])
    · have hargLim : Tendsto (fun n : ℕ ↦
          h + z₁ * Real.sqrt (v₁ n) + z₂ * Real.sqrt (v₂ n)) atTop
          (𝓝 (h + z₁ * Real.sqrt v₁Lim + z₂ * Real.sqrt v₂Lim)) :=
        (tendsto_const_nhds.add (htend₁.sqrt.const_mul z₁)).add (htend₂.sqrt.const_mul z₂)
      exact ((Real.continuous_exp.comp
        (continuous_const.mul continuous_parisiTerminal)).tendsto _).comp hargLim
  have hposLim := integral_exp_mul_parisiTerminal_pos ha.le
    (h + z₁ * Real.sqrt v₁Lim) (Real.sqrt v₂Lim)
  exact (htendInner.log hposLim.ne').const_mul a⁻¹

private lemma tendsto_integral_twoStepInner_add_sqrt {a : ℝ} (ha : 0 < a) {v₁ v₂ : ℕ → ℝ}
    {v₁Lim v₂Lim M : ℝ} (hv₁M : ∀ n, v₁ n ≤ M) (hv₂M : ∀ n, v₂ n ≤ M)
    (htend₁ : Tendsto v₁ atTop (𝓝 v₁Lim)) (htend₂ : Tendsto v₂ atTop (𝓝 v₂Lim))
    (h : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ z₁, twoStepInner a (v₂ n) (h + z₁ * Real.sqrt (v₁ n)) ∂gaussianReal 0 1)
      atTop
      (𝓝 (∫ z₁, twoStepInner a v₂Lim (h + z₁ * Real.sqrt v₁Lim) ∂gaussianReal 0 1)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun z₁ : ℝ ↦ (Real.log 2 + |h| +
      a⁻¹ * Real.log (∫ z₂, Real.exp (a * Real.sqrt M * |z₂|) ∂gaussianReal 0 1)) +
      Real.sqrt M * |z₁|)
    (fun n ↦ ((continuous_twoStepInner ha (v₂ n)).comp (by fun_prop)).aestronglyMeasurable)
    ((integrable_const _).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
    (fun n ↦ Eventually.of_forall fun z₁ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_twoStepInner_add_sqrt_le ha (hv₁M n) (hv₂M n) h z₁)
    (Eventually.of_forall fun z₁ ↦
      tendsto_twoStepInner_add_sqrt ha hv₁M hv₂M htend₁ htend₂ h z₁)

private lemma parisiStepOp_twoStepInner_add {a : ℝ} (ha : 0 < a) {v₁ dv : ℝ} (hv₁ : 0 ≤ v₁)
    (hdv : 0 ≤ dv) (c x : ℝ) :
    parisiStepOp a dv (fun y ↦ twoStepInner a v₁ y + c) x =
      twoStepInner a (dv + v₁) x + c := by
  simp only [parisiStepOp_def, ha, ↓reduceIte, parisiLogMoment_def]
  have harg : (fun z₁ : ℝ ↦
      Real.exp (a * (twoStepInner a v₁ (x + z₁ * Real.sqrt dv) + c))) =
      fun z₁ : ℝ ↦ (∫ z₂, Real.exp (a * parisiTerminal
        (x + z₁ * Real.sqrt dv + z₂ * Real.sqrt v₁)) ∂gaussianReal 0 1) *
        Real.exp (a * c) := by
    ext z₁
    have hpos := integral_exp_mul_parisiTerminal_pos ha.le (x + z₁ * Real.sqrt dv) (Real.sqrt v₁)
    rw [mul_add, Real.exp_add, twoStepInner, mul_inv_cancel_left₀ ha.ne', Real.exp_log hpos]
  rw [harg, integral_mul_const]
  have hinner : (∫ z₁, ∫ z₂, Real.exp (a * parisiTerminal
      (x + z₁ * Real.sqrt dv + z₂ * Real.sqrt v₁)) ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      ∫ z, Real.exp (a * parisiTerminal (x + z * Real.sqrt (dv + v₁))) ∂gaussianReal 0 1 := by
    refine integral_gaussianReal_add_sqrt_exp_bound
      (Real.continuous_exp.comp (continuous_const.mul continuous_parisiTerminal))
      (A := Real.exp (a * Real.log 2)) (B := a)
      (Real.exp_pos _).le ha.le (fun u ↦ ?_) hdv hv₁ x
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [parisiTerminal_le_log_two_add_abs u])
  have hpos' := integral_exp_mul_parisiTerminal_pos ha.le x (Real.sqrt (dv + v₁))
  rw [hinner, Real.log_mul hpos'.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
    inv_mul_cancel_left₀ ha.ne']
  rfl

private lemma parisiDyadicBackward_twoAtom_upper {w : ℕ → ℝ} (hw : IsAdmissiblePSpinWeights w)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (n k : ℕ) (hk : k ≤ 2 ^ n - dyadicCutoff q₂ n)
    (x : ℝ) :
    parisiDyadicBackward w (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) n k x =
      parisiTerminal x +
        (1 / 2) * (pSpinCovDeriv w 1 - pSpinCovDeriv w (((2 ^ n - k : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hlt : k < 2 ^ n := Nat.lt_of_succ_le (hk.trans (Nat.sub_le _ _))
    rw [parisiDyadicBackward_succ, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    set r : ℕ := 2 ^ n - 1 - k
    have hrSucc : r + 1 = 2 ^ n - k := by omega
    have hrGe₂ : dyadicCutoff q₂ n ≤ r := by omega
    have hrGe₁ : dyadicCutoff q₁ n ≤ r := (dyadicCutoff_mono hle n).trans hrGe₂
    have hqr₂ : ¬ (r : ℝ) / (2 : ℝ) ^ n < q₂ := fun hnot ↦ by
      have := ((lt_dyadicCutoff_iff q₂ n r).mpr ⟨by omega, hnot⟩)
      omega
    have hqr₁ : ¬ (r : ℝ) / (2 : ℝ) ^ n < q₁ := fun hnot ↦ by
      have := ((lt_dyadicCutoff_iff q₁ n r).mpr ⟨by omega, hnot⟩)
      omega
    have hqNn : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
    have hqLe : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ r
    have hqNextLe : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv : 0 ≤ pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hw ⟨hqNn, hqLe.trans hqNextLe⟩
        ⟨hqNn.trans hqLe, hqNextLe⟩ hqLe)
    have hih : parisiDyadicBackward w (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) n k =
        fun y ↦ parisiTerminal y +
          (1 / 2) * (pSpinCovDeriv w 1 - pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
      ext y; rw [ih (Nat.le_of_lt hk) y, hrSucc]
    rw [parisiCDF_twoAtomParisiMeasure hq₁ hq₂ hle hm0 hm1,
      ite_eq_right_iff.mpr fun h ↦ (hqr₁ h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hqr₂ h).elim,
      hih, parisiStepOp_one_terminal_add hv, show 2 ^ n - (k + 1) = r by omega]
    ring

private lemma parisiDyadicBackward_twoAtom_middle {w : ℕ → ℝ} (hw : IsAdmissiblePSpinWeights w)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (n j : ℕ)
    (hj : j ≤ dyadicCutoff q₂ n - dyadicCutoff q₁ n) (x : ℝ) :
    parisiDyadicBackward w (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) n
        ((2 ^ n - dyadicCutoff q₂ n) + j) x =
      twoStepInner (1 - m) (pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w (((dyadicCutoff q₂ n - j : ℕ) : ℝ) / (2 : ℝ) ^ n)) x +
        (1 / 2) * (pSpinCovDeriv w 1 -
          pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n)) := by
  have hk₂Le := dyadicCutoff_le q₂ n
  have ha : 0 < 1 - m := sub_pos.mpr hm1
  induction j generalizing x with
  | zero =>
    have h0 := parisiDyadicBackward_twoAtom_upper hw hq₁ hq₂ hle hm0 hm1 n
      (2 ^ n - dyadicCutoff q₂ n) le_rfl x
    rw [add_zero, h0, show 2 ^ n - (2 ^ n - dyadicCutoff q₂ n) = dyadicCutoff q₂ n by omega,
      Nat.sub_zero, sub_self, twoStepInner_zero_var ha.ne']
  | succ j ih =>
    have hlt : (2 ^ n - dyadicCutoff q₂ n) + j < 2 ^ n := by omega
    rw [← add_assoc, parisiDyadicBackward_succ, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    set r : ℕ := 2 ^ n - 1 - ((2 ^ n - dyadicCutoff q₂ n) + j)
    have hrLt₂ : r < dyadicCutoff q₂ n := by omega
    have hrGe₁ : dyadicCutoff q₁ n ≤ r := by omega
    have hqr₂ : (r : ℝ) / (2 : ℝ) ^ n < q₂ := ((lt_dyadicCutoff_iff q₂ n r).mp hrLt₂).2
    have hqr₁ : ¬ (r : ℝ) / (2 : ℝ) ^ n < q₁ := fun hnot ↦ by
      have := ((lt_dyadicCutoff_iff q₁ n r).mpr ⟨by omega, hnot⟩)
      omega
    have hrEq : r = dyadicCutoff q₂ n - (j + 1) := by omega
    have hrSuccEq : r + 1 = dyadicCutoff q₂ n - j := by omega
    have hqRLe : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast (by omega : r + 1 ≤ dyadicCutoff q₂ n)
    have hqKLe : (dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk₂Le
    have hqLe : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ r
    have hdv : 0 ≤ pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hw ⟨by positivity, hqLe.trans (hqRLe.trans hqKLe)⟩
        ⟨by positivity, hqRLe.trans hqKLe⟩ hqLe)
    have hv₁ : 0 ≤ pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hw ⟨by positivity, hqRLe.trans hqKLe⟩
        ⟨by positivity, hqKLe⟩ hqRLe)
    have hih : parisiDyadicBackward w (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) n
          ((2 ^ n - dyadicCutoff q₂ n) + j) =
        fun y ↦ twoStepInner (1 - m) (pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) y +
          (1 / 2) * (pSpinCovDeriv w 1 -
            pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n)) := by
      ext y; rw [ih (Nat.le_of_lt hj) y, ← hrSuccEq]
    rw [parisiCDF_twoAtomParisiMeasure hq₁ hq₂ hle hm0 hm1,
      ite_eq_right_iff.mpr fun h ↦ (hqr₁ h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hqr₂).elim,
      hih, parisiStepOp_twoStepInner_add ha hv₁ hdv, hrEq]
    have htele : (pSpinCovDeriv w (((dyadicCutoff q₂ n - (j + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w (((dyadicCutoff q₂ n - (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
        (pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((dyadicCutoff q₂ n - (j + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
        pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((dyadicCutoff q₂ n - (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by ring
    rw [htele]

private lemma parisiDyadicBackward_twoAtom_lower {w : ℕ → ℝ} (hw : IsAdmissiblePSpinWeights w)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (n i : ℕ) (hi : i ≤ dyadicCutoff q₁ n) (x : ℝ) :
    parisiDyadicBackward w (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) n
        ((2 ^ n - dyadicCutoff q₁ n) + i) x =
      (∫ z₁, twoStepInner (1 - m)
          (pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n))
          (x + z₁ * Real.sqrt
            (pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv w (((dyadicCutoff q₁ n - i : ℕ) : ℝ) / (2 : ℝ) ^ n)))
          ∂gaussianReal 0 1) +
        (1 / 2) * (pSpinCovDeriv w 1 -
          pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n)) := by
  have hk₁Le := dyadicCutoff_le q₁ n
  have ha : 0 < 1 - m := sub_pos.mpr hm1
  obtain ⟨A, B, hA, hB, hbound⟩ := twoStepInner_bounds ha
    (pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n))
  have hcontInner : Continuous (twoStepInner (1 - m)
      (pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n))) :=
    continuous_twoStepInner ha _
  induction i generalizing x with
  | zero =>
    have hk₂Le := dyadicCutoff_le q₂ n
    have hk₁₂ : dyadicCutoff q₁ n ≤ dyadicCutoff q₂ n := dyadicCutoff_mono hle n
    have h0 := parisiDyadicBackward_twoAtom_middle hw hq₁ hq₂ hle hm0 hm1 n
      (dyadicCutoff q₂ n - dyadicCutoff q₁ n) le_rfl x
    rw [show (2 ^ n - dyadicCutoff q₂ n) + (dyadicCutoff q₂ n - dyadicCutoff q₁ n) =
        2 ^ n - dyadicCutoff q₁ n by omega,
      show dyadicCutoff q₂ n - (dyadicCutoff q₂ n - dyadicCutoff q₁ n) =
        dyadicCutoff q₁ n by omega] at h0
    rw [add_zero, h0, Nat.sub_zero, sub_self, Real.sqrt_zero]
    simp
  | succ i ih =>
    have hlt : (2 ^ n - dyadicCutoff q₁ n) + i < 2 ^ n := by omega
    rw [← add_assoc, parisiDyadicBackward_succ, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    set r : ℕ := 2 ^ n - 1 - ((2 ^ n - dyadicCutoff q₁ n) + i)
    have hrLt₁ : r < dyadicCutoff q₁ n := by omega
    have hqr₁ : (r : ℝ) / (2 : ℝ) ^ n < q₁ := ((lt_dyadicCutoff_iff q₁ n r).mp hrLt₁).2
    have hrEq : r = dyadicCutoff q₁ n - (i + 1) := by omega
    have hrSuccEq : r + 1 = dyadicCutoff q₁ n - i := by omega
    have hqRLe : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast (by omega : r + 1 ≤ dyadicCutoff q₁ n)
    have hqKLe : (dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk₁Le
    have hqLe : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ r
    have hdv : 0 ≤ pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hw ⟨by positivity, hqLe.trans (hqRLe.trans hqKLe)⟩
        ⟨by positivity, hqRLe.trans hqKLe⟩ hqLe)
    have hv₁ : 0 ≤ pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hw ⟨by positivity, hqRLe.trans hqKLe⟩
        ⟨by positivity, hqKLe⟩ hqRLe)
    rw [parisiCDF_twoAtomParisiMeasure hq₁ hq₂ hle hm0 hm1,
      ite_eq_left_iff.mpr fun h ↦ (h hqr₁).elim, parisiStepOp_zero_left]
    simp_rw [ih (Nat.le_of_lt hi), ← hrSuccEq]
    set s₁ : ℝ := Real.sqrt (pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n))
    set s₂ : ℝ := Real.sqrt (pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))
    let F := twoStepInner (1 - m)
      (pSpinCovDeriv w ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n))
    have hptBound : ∀ z₁ z₂ : ℝ, |F (x + z₁ * s₁ + z₂ * s₂)| ≤
        A + B * |x| + B * s₁ * |z₁| + B * s₂ * |z₂| := fun z₁ z₂ ↦ by
      have h1 : |x + z₁ * s₁ + z₂ * s₂| ≤ |x| + s₁ * |z₁| + s₂ * |z₂| := by
        calc |x + z₁ * s₁ + z₂ * s₂|
          _ ≤ |x + z₁ * s₁| + |z₂ * s₂| := abs_add_le _ _
          _ ≤ (|x| + |z₁ * s₁|) + |z₂ * s₂| := by gcongr; exact abs_add_le _ _
          _ = |x| + s₁ * |z₁| + s₂ * |z₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)]
            ring
      nlinarith [hbound (x + z₁ * s₁ + z₂ * s₂)]
    have hcont1 : Continuous (fun z₁ : ℝ ↦
        ∫ z₂, F (x + z₁ * s₁ + z₂ * s₂) ∂gaussianReal 0 1) := by
      rw [continuous_iff_continuousAt]
      intro z₀
      refine continuousAt_of_dominated
        (bound := fun z₂ : ℝ ↦ A + B * |x| + B * s₁ * (|z₀| + 1) + B * s₂ * |z₂|)
        (Eventually.of_forall fun z₁ ↦ (hcontInner.comp (by fun_prop)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun z₁ hz₁ ↦
          Eventually.of_forall fun z₂ ↦ ?_)
        ((integrable_const _).add
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
        (Eventually.of_forall fun z₂ ↦ (hcontInner.comp (by fun_prop)).continuousAt)
      rw [Real.norm_eq_abs]
      have hz₁Dist : |z₁ - z₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz₁
      have hz₁' : |z₁| ≤ |z₀| + 1 := by linarith [abs_sub_abs_le_abs_sub z₁ z₀]
      have hmul : B * s₁ * |z₁| ≤ B * s₁ * (|z₀| + 1) :=
        mul_le_mul_of_nonneg_left hz₁' (mul_nonneg hB (Real.sqrt_nonneg _))
      linarith [hptBound z₁ z₂]
    have hint1 : Integrable (fun z₁ : ℝ ↦
        ∫ z₂, F (x + z₁ * s₁ + z₂ * s₂) ∂gaussianReal 0 1) (gaussianReal 0 1) := by
      refine ((integrable_const (A + B * |x| + B * s₂ * ∫ z₂, |z₂| ∂gaussianReal 0 1)).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (B * s₁))).mono'
        hcont1.aestronglyMeasurable (Eventually.of_forall fun z₁ ↦ ?_)
      rw [Real.norm_eq_abs]
      have hdom₂ : Integrable (fun z₂ : ℝ ↦ (A + B * |x| + B * s₁ * |z₁|) + B * s₂ * |z₂|)
          (gaussianReal 0 1) :=
        (integrable_const _).add
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
      have hintz₂ : Integrable (fun z₂ : ℝ ↦ F (x + z₁ * s₁ + z₂ * s₂)) (gaussianReal 0 1) :=
        hdom₂.mono' (hcontInner.comp (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun z₂ ↦ by rw [Real.norm_eq_abs]; exact hptBound z₁ z₂)
      have hmono₂ := integral_mono hintz₂.abs hdom₂ fun z₂ ↦ hptBound z₁ z₂
      rw [integral_add (integrable_const _)
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hmono₂
      have habsInt := abs_integral_le_integral_abs
        (f := fun z₂ : ℝ ↦ F (x + z₁ * s₁ + z₂ * s₂)) (μ := gaussianReal 0 1)
      dsimp only [Pi.add_apply]
      linarith
    rw [integral_add hint1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_gaussianReal_add_sqrt_linear hcontInner hA hB hbound hdv hv₁, hrEq]
    have htele : pSpinCovDeriv w (((dyadicCutoff q₁ n - (i + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w (((dyadicCutoff q₁ n - (i + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((dyadicCutoff q₁ n - (i + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
        pSpinCovDeriv w ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((dyadicCutoff q₁ n - (i + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by ring
    rw [htele]

private lemma parisiInit_twoAtomParisiMeasure {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂)
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (β h : ℝ) :
    parisiInit (scaledPSpinWeight c β) (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) h =
      (∫ z₁, twoStepInner (1 - m) (xiDeriv c β q₂ - xiDeriv c β q₁)
          (h + z₁ * Real.sqrt (xiDeriv c β q₁)) ∂gaussianReal 0 1) +
        (1 / 2) * (xiDeriv c β 1 - xiDeriv c β q₂) := by
  let d₁ : ℕ → ℝ := fun n ↦ xiDeriv c β ((dyadicCutoff q₁ n : ℝ) / (2 : ℝ) ^ n)
  let d₂ : ℕ → ℝ := fun n ↦ xiDeriv c β ((dyadicCutoff q₂ n : ℝ) / (2 : ℝ) ^ n)
  have ha : 0 < 1 - m := sub_pos.mpr hm1
  have heq : (fun n : ℕ ↦ parisiDyadicInit (scaledPSpinWeight c β)
      (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) n h) =
      fun n : ℕ ↦
        (∫ z₁, twoStepInner (1 - m) (d₂ n - d₁ n) (h + z₁ * Real.sqrt (d₁ n)) ∂gaussianReal 0 1) +
          (1 / 2) * (xiDeriv c β 1 - d₂ n) := by
    ext n
    have hk₁Le := dyadicCutoff_le q₁ n
    have hstep := parisiDyadicBackward_twoAtom_lower (hc.isAdmissiblePSpinWeights_mul_sqrt β)
      hq₁ hq₂ hle hm0 hm1 n (dyadicCutoff q₁ n) le_rfl h
    rw [parisiDyadicInit_def]
    rw [show (2 ^ n - dyadicCutoff q₁ n) + dyadicCutoff q₁ n = 2 ^ n by omega,
      Nat.sub_self, Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero] at hstep
    simpa only [d₁, d₂, xiDeriv_def] using hstep
  have htend₁ : Tendsto d₁ atTop (𝓝 (xiDeriv c β q₁)) :=
    ((continuous_xiDeriv hc β).tendsto q₁).comp (tendsto_dyadicCutoff_div hq₁)
  have htend₂ : Tendsto d₂ atTop (𝓝 (xiDeriv c β q₂)) :=
    ((continuous_xiDeriv hc β).tendsto q₂).comp (tendsto_dyadicCutoff_div hq₂)
  have htendΔ : Tendsto (fun n ↦ d₂ n - d₁ n) atTop (𝓝 (xiDeriv c β q₂ - xiDeriv c β q₁)) :=
    htend₂.sub htend₁
  have hd₁Le : ∀ n, d₁ n ≤ xiDeriv c β 1 := fun n ↦
    monotoneOn_xiDeriv hc β (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr zero_le_one)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast dyadicCutoff_le q₁ n))
  have hd₂Le : ∀ n, d₂ n ≤ xiDeriv c β 1 := fun n ↦
    monotoneOn_xiDeriv hc β (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr zero_le_one)
      ((div_le_one (by positivity)).mpr (by exact_mod_cast dyadicCutoff_le q₂ n))
  have hd₁Nn : ∀ n, 0 ≤ d₁ n := fun n ↦ xiDeriv_nonneg (by positivity)
  have hΔLe : ∀ n, d₂ n - d₁ n ≤ xiDeriv c β 1 := fun n ↦ by
    linarith [hd₁Nn n, hd₂Le n]
  have htendOuter := tendsto_integral_twoStepInner_add_sqrt ha hd₁Le hΔLe htend₁ htendΔ h
  rw [parisiInit_def, heq]
  exact (htendOuter.add ((tendsto_const_nhds.sub htend₂).const_mul (1 / 2))).limUnder_eq

private lemma twoStepInner_eq_log_two_add_cosh {a : ℝ} (ha : 0 < a) (v x : ℝ) :
    twoStepInner a v x = Real.log 2 + a⁻¹ * Real.log
      (∫ z₂, (Real.cosh (x + z₂ * Real.sqrt v)) ^ a ∂gaussianReal 0 1) := by
  have hpt : (fun z₂ : ℝ ↦ Real.exp (a * parisiTerminal (x + z₂ * Real.sqrt v))) =
      fun z₂ : ℝ ↦ (2 : ℝ) ^ a * (Real.cosh (x + z₂ * Real.sqrt v)) ^ a := by
    ext z₂
    rw [parisiTerminal_def, mul_comm a,
      ← Real.rpow_def_of_pos (mul_pos two_pos (Real.cosh_pos _)),
      Real.mul_rpow zero_le_two (Real.cosh_pos _).le]
  have hpos := integral_exp_mul_parisiTerminal_pos ha.le x (Real.sqrt v)
  rw [hpt, integral_const_mul] at hpos
  rw [twoStepInner, hpt, integral_const_mul]
  have hposCosh : 0 < ∫ z₂, (Real.cosh (x + z₂ * Real.sqrt v)) ^ a ∂gaussianReal 0 1 := by
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos two_pos a).le hle
    linarith
  rw [Real.log_mul (Real.rpow_pos_of_pos two_pos a).ne' hposCosh.ne',
    Real.log_rpow two_pos, mul_add, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private lemma integral_mul_xiSecondDeriv_parisiCDF_twoAtom {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (β : ℝ) :
    (∫ t in Set.Icc (0 : ℝ) 1, t * xiSecondDeriv c β t *
        parisiCDF (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) t) =
      (1 - m) * (∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t) +
        (∫ t in Set.Icc q₂ 1, t * xiSecondDeriv c β t) := by
  let g : ℝ → ℝ := fun t ↦ t * xiSecondDeriv c β t
  have hgCont : Continuous g := continuous_id.mul (continuous_xiSecondDeriv hc β)
  have hgInt₁ : IntegrableOn g (Set.Ico q₁ q₂) :=
    hgCont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hgInt₂ : IntegrableOn g (Set.Icc q₂ 1) := hgCont.continuousOn.integrableOn_Icc
  have hind : EqOn (fun t ↦ t * xiSecondDeriv c β t *
      parisiCDF (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) t)
      (fun t ↦ (1 - m) * (Set.Ico q₁ q₂).indicator g t + (Set.Icc q₂ 1).indicator g t)
      (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    rw [parisiCDF_twoAtomParisiMeasure hq₁ hq₂ hle hm0 hm1 t]
    by_cases h1 : t < q₁
    · have hmIco : t ∉ Set.Ico q₁ q₂ := fun h ↦ absurd h1 (not_lt.mpr h.1)
      have hmIcc : t ∉ Set.Icc q₂ 1 := fun h ↦ absurd (lt_of_lt_of_le h1 hle) (not_lt.mpr h.1)
      simp [h1, hmIco, hmIcc]
    · have h1' : q₁ ≤ t := not_lt.mp h1
      by_cases h2 : t < q₂
      · have hmIco : t ∈ Set.Ico q₁ q₂ := ⟨h1', h2⟩
        have hmIcc : t ∉ Set.Icc q₂ 1 := fun h ↦ absurd h2 (not_lt.mpr h.1)
        simp [h1, h2, hmIco, hmIcc, g]; ring
      · have h2' : q₂ ≤ t := not_lt.mp h2
        have hmIco : t ∉ Set.Ico q₁ q₂ := fun h ↦ absurd h.2 (not_lt.mpr h2')
        have hmIcc : t ∈ Set.Icc q₂ 1 := ⟨h2', ht.2⟩
        simp [h1, h2, hmIco, hmIcc, g]
  have hsub₁ : Set.Ico q₁ q₂ ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨hq₁.1.trans ht.1, ht.2.le.trans hq₂.2⟩
  have hsub₂ : Set.Icc q₂ 1 ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨hq₂.1.trans ht.1, ht.2⟩
  have hintInd₁ : IntegrableOn ((Set.Ico q₁ q₂).indicator g) (Set.Icc (0 : ℝ) 1) :=
    ((integrable_indicator_iff measurableSet_Ico).mpr hgInt₁).integrableOn
  have hintInd₂ : IntegrableOn ((Set.Icc q₂ 1).indicator g) (Set.Icc (0 : ℝ) 1) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hgInt₂).integrableOn
  rw [setIntegral_congr_fun measurableSet_Icc hind,
    integral_add (hintInd₁.const_mul (1 - m)) hintInd₂,
    integral_const_mul,
    setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr hsub₁, Set.inter_eq_right.mpr hsub₂,
    setIntegral_congr_set Ico_ae_eq_Icc]

/-- Exact closed-form evaluation of `paperParisiFunctional` at `twoAtomParisiMeasure` for
$q_1 \le q_2$ and $m \in (0, 1)$. -/
theorem paperParisiFunctional_twoAtomParisiMeasure {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (β h : ℝ) :
    paperParisiFunctional c β h (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) =
      (∫ z₁, (1 - m)⁻¹ * Real.log (∫ z₂, (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁ +
          Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁) * z₂)) ^ (1 - m) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1) +
      (1 / 2) * (xiDeriv c β 1 - xiDeriv c β q₂) -
      (1 / 2) * (1 - m) * (∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t) -
      (1 / 2) * (∫ t in Set.Icc q₂ 1, t * xiSecondDeriv c β t) := by
  have ha : 0 < 1 - m := sub_pos.mpr hm1
  rw [paperParisiFunctional_def, parisiFunctional_def,
    parisiInit_twoAtomParisiMeasure hc hq₁ hq₂ hle hm0 hm1 β h]
  have hcdf : (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv (scaledPSpinWeight c β) t *
      parisiCDF (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) t) =
      (1 - m) * (∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t) +
        (∫ t in Set.Icc q₂ 1, t * xiSecondDeriv c β t) := by
    simpa only [xiSecondDeriv_def] using
      integral_mul_xiSecondDeriv_parisiCDF_twoAtom hc hq₁ hq₂ hle hm0 hm1 β
  have hinner : (∫ z₁, twoStepInner (1 - m) (xiDeriv c β q₂ - xiDeriv c β q₁)
      (h + z₁ * Real.sqrt (xiDeriv c β q₁)) ∂gaussianReal 0 1) =
      Real.log 2 + ∫ z₁, (1 - m)⁻¹ * Real.log (∫ z₂,
        (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁ +
          Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁) * z₂)) ^ (1 - m) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1 := by
    have hpt : (fun z₁ : ℝ ↦ twoStepInner (1 - m) (xiDeriv c β q₂ - xiDeriv c β q₁)
        (h + z₁ * Real.sqrt (xiDeriv c β q₁))) =
        fun z₁ : ℝ ↦ Real.log 2 + (1 - m)⁻¹ * Real.log (∫ z₂,
          (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁ +
            Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁) * z₂)) ^ (1 - m) ∂gaussianReal 0 1) := by
      ext z₁
      rw [twoStepInner_eq_log_two_add_cosh ha]
      refine congrArg (fun I ↦ Real.log 2 + (1 - m)⁻¹ * Real.log I) ?_
      refine integral_congr_ae (Eventually.of_forall fun z₂ ↦ ?_)
      dsimp only
      rw [mul_comm z₁ (Real.sqrt (xiDeriv c β q₁)),
        mul_comm z₂ (Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁))]
    have hintLhs : Integrable (fun z₁ : ℝ ↦
        twoStepInner (1 - m) (xiDeriv c β q₂ - xiDeriv c β q₁)
          (h + z₁ * Real.sqrt (xiDeriv c β q₁))) (gaussianReal 0 1) := by
      obtain ⟨A, B, _, hB, hbound⟩ :=
        twoStepInner_bounds ha (xiDeriv c β q₂ - xiDeriv c β q₁)
      refine ((integrable_const (A + B * |h|)).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
          (B * Real.sqrt (xiDeriv c β q₁)))).mono'
        ((continuous_twoStepInner ha _).comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun z₁ ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |h + z₁ * Real.sqrt (xiDeriv c β q₁)| ≤
          |h| + Real.sqrt (xiDeriv c β q₁) * |z₁| := by
        calc |h + z₁ * Real.sqrt (xiDeriv c β q₁)|
          _ ≤ |h| + |z₁ * Real.sqrt (xiDeriv c β q₁)| := abs_add_le _ _
          _ = |h| + Real.sqrt (xiDeriv c β q₁) * |z₁| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      dsimp only [Pi.add_apply]
      linarith [hbound (h + z₁ * Real.sqrt (xiDeriv c β q₁)),
        mul_le_mul_of_nonneg_left h1 hB]
    have hintRhs : Integrable (fun z₁ : ℝ ↦ (1 - m)⁻¹ * Real.log (∫ z₂,
        (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁ +
          Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁) * z₂)) ^ (1 - m) ∂gaussianReal 0 1))
        (gaussianReal 0 1) := by
      have heq : (fun z₁ : ℝ ↦ (1 - m)⁻¹ * Real.log (∫ z₂,
          (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁ +
            Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁) * z₂)) ^ (1 - m) ∂gaussianReal 0 1)) =
          fun z₁ : ℝ ↦ twoStepInner (1 - m) (xiDeriv c β q₂ - xiDeriv c β q₁)
            (h + z₁ * Real.sqrt (xiDeriv c β q₁)) - Real.log 2 := by
        ext z₁
        have := congr_fun hpt z₁
        linarith
      rw [heq]
      exact hintLhs.sub (integrable_const _)
    rw [hpt, integral_add (integrable_const _) hintRhs, integral_const, probReal_univ, one_smul]
  rw [hcdf, hinner]
  ring

end TwoStepEvaluation

end Papers.arxiv_2602_04383
