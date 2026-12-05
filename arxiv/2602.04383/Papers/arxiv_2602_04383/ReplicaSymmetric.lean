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

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Replica-Symmetric Free Energy and First-Order Stationarity (`arXiv:2602.04383v1`)

Formalizes the replica-symmetric (RS) free energy functional $F_{\mathrm{RS}}(q, \beta, h)$,
its exact identification with the Parisi functional evaluated at a Dirac mass $\delta_q$,
its joint continuity and first-order stationarity characterization of minimizers as elements of
$Q^*(\beta, h)$ (Remark 2), and the elementary fourth-order lower bound
yielding a local quadratic minimum at $q = 0$ for zero external field (Section 2, lines 552–577)
from Jean-Christophe Mourrat and Adrien Schertzer, *"On the local nature of the de
Almeida-Thouless line for mixed $p$-spin glasses"* (`arXiv:2602.04383v1`).

## Main declarations

- `Papers.arxiv_2602_04383.rsFreeEnergy`: the replica-symmetric free energy
  $F_{\mathrm{RS}}(q, \beta, h) = \mathbb{E}[\log\cosh(h + \beta\sqrt{\xi_0'(q)}\,Z)] +
  \frac{\beta^2}{2}(\xi_0(1) - \xi_0(q) - (1 - q)\xi_0'(q))$.
- `Papers.arxiv_2602_04383.paperParisiFunctional_parisiDirac_eq_rsFreeEnergy`: exact identity
  $\mathcal{P}(\delta_q; \xi_0, \beta, h) = F_{\mathrm{RS}}(q, \beta, h)$ for $q \in [0, 1]$.
- `Papers.arxiv_2602_04383.continuous_rsFreeEnergy`: joint continuity of $F_{\mathrm{RS}}$ in
  $(q, \beta, h) \in \mathbb{R}^3$.
- `Papers.arxiv_2602_04383.hasDerivAt_rsFreeEnergy`: first-order derivative
  $\partial_q F_{\mathrm{RS}}(q, \beta, h) =
  \frac{\beta^2}{2}\xi_0''(q)\bigl(q - \mathbb{E}[\tanh^2(h + \beta\sqrt{\xi_0'(q)}\,Z)]\bigr)$.
- `Papers.arxiv_2602_04383.isMinOn_rsFreeEnergy_mem_atFixedPoints`: any minimizer $q^* \in [0, 1]$
  of $q \mapsto F_{\mathrm{RS}}(q, \beta, h)$ belongs to $Q^*(\beta, h)$ (Remark 2).
- `Papers.arxiv_2602_04383.log_cosh_ge_half_sq_sub_twelfth_pow_four` and
  `Papers.arxiv_2602_04383.rsFreeEnergy_sub_zero_ge`: fourth-order lower bound
  $\log\cosh x \ge \frac{1}{2}x^2 - \frac{1}{12}x^4$ and resulting lower bound on
  $F_{\mathrm{RS}}(q, \beta, 0) - F_{\mathrm{RS}}(0, \beta, 0)$.

## Source correspondence

- `The_generalized_AT-line.tex` (`arXiv:2602.04383`):
  - Remark 2 (lines 257–271): `rsFreeEnergy`,
    `paperParisiFunctional_parisiDirac_eq_rsFreeEnergy`, `continuous_rsFreeEnergy`,
    `hasDerivAt_rsFreeEnergy`, `isMinOn_rsFreeEnergy_mem_atFixedPoints`.
  - Section 2, Step 2 (lines 552–577): `log_cosh_ge_half_sq_sub_twelfth_pow_four`,
    `rsFreeEnergy_sub_zero_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Replica-Symmetric Free Energy Definition and Basic Identities -/

section RSDefinition

/-- Replica-symmetric free energy functional
$F_{\mathrm{RS}}(q, \beta, h) = \mathbb{E}[\log\cosh(h + \beta\sqrt{\xi_0'(q)}\,Z)] +
\frac{\beta^2}{2}(\xi_0(1) - \xi_0(q) - (1 - q)\xi_0'(q))$ with $Z \sim \mathcal{N}(0, 1)$. -/
noncomputable def rsFreeEnergy (c : ℕ → ℝ) (q β h : ℝ) : ℝ :=
  (∫ z, Real.log (Real.cosh (h + β * Real.sqrt (xi0Deriv c q) * z)) ∂gaussianReal 0 1) +
    (1 / 2) * β ^ 2 * (xi0 c 1 - xi0 c q - (1 - q) * xi0Deriv c q)

lemma rsFreeEnergy_def (c : ℕ → ℝ) (q β h : ℝ) :
    rsFreeEnergy c q β h =
      (∫ z, Real.log (Real.cosh (h + β * Real.sqrt (xi0Deriv c q) * z)) ∂gaussianReal 0 1) +
        (1 / 2) * β ^ 2 * (xi0 c 1 - xi0 c q - (1 - q) * xi0Deriv c q) := rfl

@[simp, grind =] lemma rsFreeEnergy_zero_left (q β h : ℝ) :
    rsFreeEnergy 0 q β h = Real.log (Real.cosh h) := by
  have hw : pSpinWeight 0 = 0 := funext fun _ ↦ by simp [pSpinWeight_def]
  simp [rsFreeEnergy_def, xi0_def, xi0Deriv_def, hw]

@[simp, grind =] lemma rsFreeEnergy_zero_right (c : ℕ → ℝ) (β h : ℝ) :
    rsFreeEnergy c 0 β h = Real.log (Real.cosh h) + (1 / 2) * β ^ 2 * xi0 c 1 := by
  simp [rsFreeEnergy_def]

@[simp, grind =] lemma rsFreeEnergy_beta_zero (c : ℕ → ℝ) (q h : ℝ) :
    rsFreeEnergy c q 0 h = Real.log (Real.cosh h) := by
  simp [rsFreeEnergy_def]

@[grind =] lemma rsFreeEnergy_one (c : ℕ → ℝ) (β h : ℝ) :
    rsFreeEnergy c 1 β h =
      ∫ z, Real.log (Real.cosh (h + β * Real.sqrt (xi0Deriv c 1) * z)) ∂gaussianReal 0 1 := by
  simp [rsFreeEnergy_def]

end RSDefinition

/-! ### Exact Evaluation of the Parisi Functional at a Dirac Measure -/

section ParisiDiracEvaluation

private lemma continuous_log_cosh : Continuous fun x : ℝ ↦ Real.log (Real.cosh x) :=
  Real.continuous_cosh.log fun x ↦ (Real.cosh_pos x).ne'

private lemma continuous_parisiTerminal : Continuous parisiTerminal := by
  rw [show parisiTerminal = fun x : ℝ ↦ Real.log (2 * Real.cosh x) from
    funext parisiTerminal_def]
  exact (continuous_const.mul Real.continuous_cosh).log
    fun x ↦ (mul_pos two_pos (Real.cosh_pos x)).ne'

private lemma abs_log_cosh_le (x : ℝ) : |Real.log (Real.cosh x)| ≤ |x| := by
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x))]
  have hle : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  exact (Real.log_le_log (Real.cosh_pos x) hle).trans_eq (Real.log_exp |x|)

private lemma abs_parisiTerminal_le (x : ℝ) : |parisiTerminal x| ≤ Real.log 2 + 1 * |x| := by
  rw [one_mul, parisiTerminal_def, Real.log_mul two_ne_zero (Real.cosh_pos x).ne',
    abs_of_nonneg (add_nonneg (Real.log_nonneg one_le_two) (Real.log_nonneg (Real.one_le_cosh x)))]
  linarith [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x)), abs_log_cosh_le x]

private lemma integrable_log_cosh_affine (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (Real.cosh (a + b * z))) (gaussianReal 0 1) := by
  have hcont : Continuous fun z : ℝ ↦ Real.log (Real.cosh (a + b * z)) :=
    continuous_log_cosh.comp (continuous_const.add (continuous_const.mul continuous_id))
  refine ((integrable_const (|a|)).add
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |b|)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |Real.log (Real.cosh (a + b * z))| ≤ |a + b * z| := abs_log_cosh_le _
    _ ≤ |a| + |b * z| := abs_add_le _ _
    _ = |a| + |b| * |z| := by rw [abs_mul]

private lemma integrable_parisiTerminal_affine (a b : ℝ) :
    Integrable (fun z : ℝ ↦ parisiTerminal (a + b * z)) (gaussianReal 0 1) := by
  have heq : (fun z : ℝ ↦ parisiTerminal (a + b * z)) =
      fun z : ℝ ↦ Real.log 2 + Real.log (Real.cosh (a + b * z)) := by
    ext z; rw [parisiTerminal_def, Real.log_mul two_ne_zero (Real.cosh_pos _).ne']
  rw [heq]
  exact (integrable_const (Real.log 2)).add (integrable_log_cosh_affine a b)

private lemma integral_log_cosh_neg_scale (h s : ℝ) :
    (∫ z, Real.log (Real.cosh (h + (-s) * z)) ∂gaussianReal 0 1) =
      ∫ z, Real.log (Real.cosh (h + s * z)) ∂gaussianReal 0 1 := by
  have hsym : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hcont : Continuous fun z : ℝ ↦ Real.log (Real.cosh (h + (-s) * z)) :=
    continuous_log_cosh.comp (continuous_const.add (continuous_const.mul continuous_id))
  calc (∫ z, Real.log (Real.cosh (h + (-s) * z)) ∂gaussianReal 0 1)
    _ = ∫ z, Real.log (Real.cosh (h + (-s) * z)) ∂((gaussianReal 0 1).map fun z : ℝ ↦ -z) := by
      rw [hsym]
    _ = ∫ z, Real.log (Real.cosh (h + (-s) * (-z))) ∂gaussianReal 0 1 := by
      rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
    _ = ∫ z, Real.log (Real.cosh (h + s * z)) ∂gaussianReal 0 1 := by
      congr 1; ext z; ring_nf

private lemma integral_gaussianReal_add_sqrt {f : ℝ → ℝ} (hf : Continuous f)
    {A B : ℝ} (hbound : ∀ y, |f y| ≤ A + B * |y|)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (x : ℝ) :
    (∫ z₁, ∫ z₂, f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      ∫ z, f (x + z * Real.sqrt (v₁ + v₂)) ∂gaussianReal 0 1 := by
  let μ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hint₂ : Integrable (fun p : ℝ × ℝ ↦ f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) μ₂ := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (A + |B| * |x|) +
        (|B| * Real.sqrt v₁ + |B| * Real.sqrt v₂) * (|p.1| + |p.2|)) μ₂ :=
      (integrable_const _).add
        ((TauCeti.Probability.integrable_abs_add_abs_gaussianReal 0 0 1 1).const_mul _)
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
    have hB : B * |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂| ≤
        |B| * |x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂| :=
      mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _)
    have hcross : 0 ≤ |B| * Real.sqrt v₁ * |p.2| + |B| * Real.sqrt v₂ * |p.1| := by positivity
    have hB' : |B| * (|x| + Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2|) ≤
        |B| * |x| + (|B| * Real.sqrt v₁ + |B| * Real.sqrt v₂) * (|p.1| + |p.2|) := by
      linarith [show |B| * (|x| + Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2|) +
        (|B| * Real.sqrt v₁ * |p.2| + |B| * Real.sqrt v₂ * |p.1|) =
        |B| * |x| + (|B| * Real.sqrt v₁ + |B| * Real.sqrt v₂) * (|p.1| + |p.2|) by ring]
    linarith [hbound (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂),
      mul_le_mul_of_nonneg_left h1 (abs_nonneg B)]
  have hlaw : μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)) := by
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    have hcf₁ : charFun (μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) t =
        Complex.exp (-(((v₁ + v₂ : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      have hsplit : (fun p : ℝ × ℝ ↦
          Complex.exp ((t : ℂ) * ((p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂ : ℝ) : ℂ) * Complex.I)) =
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
          fun z : ℝ ↦ Complex.exp (((t * Real.sqrt (v₁ + v₂) : ℝ) : ℂ) * (z : ℂ) * Complex.I) := by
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
    _ = ∫ y : ℝ, f (x + y) ∂(μ₂.map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ y : ℝ, f (x + y) ∂((gaussianReal 0 1).map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂))) := by
      rw [hlaw]
    _ = ∫ z, f (x + z * Real.sqrt (v₁ + v₂)) ∂gaussianReal 0 1 := by
      rw [integral_map (by fun_prop) (by fun_prop)]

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

private lemma parisiDyadicBackward_succ (w : ℕ → ℝ) (ζ : ParisiMeasure) (n m : ℕ) :
    parisiDyadicBackward w ζ n (m + 1) =
      if m < 2 ^ n then
        let r : ℕ := 2 ^ n - 1 - m
        let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
        let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv w qNext - pSpinCovDeriv w qR)
          (parisiDyadicBackward w ζ n m)
      else
        parisiDyadicBackward w ζ n m := rfl

private lemma parisiDyadicBackward_parisiDirac_upper {w : ℕ → ℝ}
    (hw : IsAdmissiblePSpinWeights w) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (n m : ℕ)
    (hm : m ≤ 2 ^ n - dyadicCutoff q n) (x : ℝ) :
    parisiDyadicBackward w (parisiDirac q hq) n m x =
      parisiTerminal x +
        (1 / 2) * (pSpinCovDeriv w 1 - pSpinCovDeriv w (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le (hm.trans (Nat.sub_le _ _))
    rw [parisiDyadicBackward_succ, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    set r : ℕ := 2 ^ n - 1 - m
    have hrSucc : r + 1 = 2 ^ n - m := by omega
    have hrGe : dyadicCutoff q n ≤ r := by omega
    have hqr : q ≤ (r : ℝ) / (2 : ℝ) ^ n := by
      by_contra hnot
      push Not at hnot
      have := ((lt_dyadicCutoff_iff q n r).mpr ⟨by omega, hnot⟩)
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
    have hih : parisiDyadicBackward w (parisiDirac q hq) n m = fun y ↦ parisiTerminal y +
        (1 / 2) * (pSpinCovDeriv w 1 - pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
      ext y; rw [ih (Nat.le_of_lt hm) y, hrSucc]
    rw [parisiCDF_parisiDirac hq, ite_eq_left_iff.mpr fun h ↦ (h hqr).elim, hih,
      parisiStepOp_one_terminal_add hv, show 2 ^ n - (m + 1) = r by omega]; ring

private lemma parisiDyadicBackward_parisiDirac_lower {w : ℕ → ℝ}
    (hw : IsAdmissiblePSpinWeights w) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (n j : ℕ)
    (hj : j ≤ dyadicCutoff q n) (x : ℝ) :
    parisiDyadicBackward w (parisiDirac q hq) n ((2 ^ n - dyadicCutoff q n) + j) x =
      (∫ z, parisiTerminal (x + z * Real.sqrt
        (pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((dyadicCutoff q n - j : ℕ) : ℝ) / (2 : ℝ) ^ n))) ∂gaussianReal 0 1) +
        (1 / 2) * (pSpinCovDeriv w 1 -
          pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n)) := by
  have hkLe := dyadicCutoff_le q n
  induction j generalizing x with
  | zero =>
    have h0 := parisiDyadicBackward_parisiDirac_upper hw hq n (2 ^ n - dyadicCutoff q n) le_rfl x
    rw [add_zero, h0, show 2 ^ n - (2 ^ n - dyadicCutoff q n) = dyadicCutoff q n by omega,
      Nat.sub_zero, sub_self, Real.sqrt_zero]
    simp
  | succ j ih =>
    have hlt : (2 ^ n - dyadicCutoff q n) + j < 2 ^ n := by omega
    rw [← add_assoc, parisiDyadicBackward_succ, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    set r : ℕ := 2 ^ n - 1 - ((2 ^ n - dyadicCutoff q n) + j)
    have hrLt : r < dyadicCutoff q n := by omega
    have hqr : (r : ℝ) / (2 : ℝ) ^ n < q := ((lt_dyadicCutoff_iff q n r).mp hrLt).2
    have hrEq : r = dyadicCutoff q n - (j + 1) := by omega
    have hrSuccEq : r + 1 = dyadicCutoff q n - j := by omega
    have hqRLe : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast (by omega : r + 1 ≤ dyadicCutoff q n)
    have hqKLe : (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hkLe
    have hqLe : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ r
    have hdv : 0 ≤ pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hw ⟨by positivity, hqLe.trans (hqRLe.trans hqKLe)⟩
        ⟨by positivity, hqRLe.trans hqKLe⟩ hqLe)
    have hv1 : 0 ≤ pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hw ⟨by positivity, hqRLe.trans hqKLe⟩
        ⟨by positivity, hqKLe⟩ hqRLe)
    rw [parisiCDF_parisiDirac hq, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hqr h).elim,
      parisiStepOp_zero_left]
    simp_rw [ih (Nat.le_of_lt hj), ← hrSuccEq]
    set C : ℝ := (1 / 2) * (pSpinCovDeriv w 1 -
      pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n))
    set s₁ : ℝ := Real.sqrt (pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n))
    set s₂ : ℝ := Real.sqrt (pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))
    have hptBound : ∀ (z₁ z₂ : ℝ),
        |parisiTerminal (x + z₁ * s₁ + z₂ * s₂)| ≤
          Real.log 2 + |x| + s₁ * |z₁| + s₂ * |z₂| := fun z₁ z₂ ↦ by
      have h1 : |x + z₁ * s₁ + z₂ * s₂| ≤ |x| + s₁ * |z₁| + s₂ * |z₂| := by
        calc |x + z₁ * s₁ + z₂ * s₂|
          _ ≤ |x + z₁ * s₁| + |z₂ * s₂| := abs_add_le _ _
          _ ≤ (|x| + |z₁ * s₁|) + |z₂ * s₂| := by gcongr; exact abs_add_le _ _
          _ = |x| + s₁ * |z₁| + s₂ * |z₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)]
            ring
      linarith [abs_parisiTerminal_le (x + z₁ * s₁ + z₂ * s₂)]
    have hcont1 : Continuous (fun z₁ : ℝ ↦
        ∫ z₂, parisiTerminal (x + z₁ * s₁ + z₂ * s₂) ∂gaussianReal 0 1) := by
      rw [continuous_iff_continuousAt]
      intro z₀
      refine continuousAt_of_dominated
        (bound := fun z₂ : ℝ ↦ Real.log 2 + |x| + s₁ * (|z₀| + 1) + s₂ * |z₂|)
        (Eventually.of_forall fun z₁ ↦
          (continuous_parisiTerminal.comp (by fun_prop)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun z₁ hz₁ ↦
          Eventually.of_forall fun z₂ ↦ ?_)
        ((integrable_const _).add
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
        (Eventually.of_forall fun z₂ ↦ (continuous_parisiTerminal.comp (by fun_prop)).continuousAt)
      rw [Real.norm_eq_abs]
      have hz₁Dist : |z₁ - z₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz₁
      have hz₁' : |z₁| ≤ |z₀| + 1 := by linarith [abs_sub_abs_le_abs_sub z₁ z₀]
      have hs₁Mul : s₁ * |z₁| ≤ s₁ * (|z₀| + 1) :=
        mul_le_mul_of_nonneg_left hz₁' (Real.sqrt_nonneg _)
      linarith [hptBound z₁ z₂]
    have hint1 : Integrable (fun z₁ : ℝ ↦ ∫ z₂, parisiTerminal
        (x + z₁ * s₁ + z₂ * s₂) ∂gaussianReal 0 1) (gaussianReal 0 1) := by
      refine ((integrable_const (Real.log 2 + |x| + s₂ * ∫ z₂, |z₂| ∂gaussianReal 0 1)).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul s₁)).mono'
        hcont1.aestronglyMeasurable (Eventually.of_forall fun z₁ ↦ ?_)
      rw [Real.norm_eq_abs]
      have hdom₂ : Integrable (fun z₂ : ℝ ↦ (Real.log 2 + |x| + s₁ * |z₁|) + s₂ * |z₂|)
          (gaussianReal 0 1) :=
        (integrable_const _).add
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
      have hintz₂ : Integrable (fun z₂ : ℝ ↦ parisiTerminal (x + z₁ * s₁ + z₂ * s₂))
          (gaussianReal 0 1) :=
        hdom₂.mono' (continuous_parisiTerminal.comp (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun z₂ ↦ by rw [Real.norm_eq_abs]; exact hptBound z₁ z₂)
      have hmono₂ := integral_mono hintz₂.abs hdom₂ fun z₂ ↦ hptBound z₁ z₂
      rw [integral_add (integrable_const _)
          ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hmono₂
      have habsInt := abs_integral_le_integral_abs
        (f := fun z₂ : ℝ ↦ parisiTerminal (x + z₁ * s₁ + z₂ * s₂)) (μ := gaussianReal 0 1)
      dsimp only [Pi.add_apply]
      linarith
    rw [integral_add hint1 (integrable_const C), integral_const, probReal_univ, one_smul,
      integral_gaussianReal_add_sqrt continuous_parisiTerminal abs_parisiTerminal_le hdv hv1, hrEq]
    have htele : pSpinCovDeriv w (((dyadicCutoff q n - (j + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w (((dyadicCutoff q n - (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((dyadicCutoff q n - (j + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
        pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv w (((dyadicCutoff q n - (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by ring
    rw [htele]

private lemma continuous_integral_parisiTerminal_sqrt (x M : ℝ) :
    Continuous fun u : ℝ ↦
      ∫ z, parisiTerminal (x + z * Real.sqrt (min u M)) ∂gaussianReal 0 1 := by
  refine continuous_of_dominated
    (F := fun u z : ℝ ↦ parisiTerminal (x + z * Real.sqrt (min u M)))
    (bound := fun z : ℝ ↦ Real.log 2 + |x| + Real.sqrt (max M 0) * |z|)
    (fun u ↦ (continuous_parisiTerminal.comp (by fun_prop)).aestronglyMeasurable)
    (fun u ↦ Eventually.of_forall fun z ↦ ?_)
    ((integrable_const (Real.log 2 + |x|)).add
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
    (Eventually.of_forall fun z ↦ ?_)
  · rw [Real.norm_eq_abs]
    have hsq : Real.sqrt (min u M) ≤ Real.sqrt (max M 0) :=
      Real.sqrt_le_sqrt ((min_le_right u M).trans (le_max_left M 0))
    have habs : |x + z * Real.sqrt (min u M)| ≤ |x| + Real.sqrt (max M 0) * |z| := by
      calc |x + z * Real.sqrt (min u M)|
        _ ≤ |x| + |z * Real.sqrt (min u M)| := abs_add_le _ _
        _ = |x| + Real.sqrt (min u M) * |z| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
        _ ≤ |x| + Real.sqrt (max M 0) * |z| := by gcongr
    linarith [abs_parisiTerminal_le (x + z * Real.sqrt (min u M))]
  · exact continuous_parisiTerminal.comp
      (continuous_const.add (continuous_const.mul (continuous_id.min continuous_const).sqrt))

private lemma tendsto_parisiDyadicInit_aux {d : ℝ → ℝ}
    (hdCont : ContinuousOn d (Set.Icc (-1 : ℝ) 1)) (hdMono : MonotoneOn d (Set.Icc 0 1))
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
      (∫ z, parisiTerminal (x + z * Real.sqrt
        (min (d ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n)) (d 1))) ∂gaussianReal 0 1) +
        (1 / 2) * (d 1 - d ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n))) atTop
      (𝓝 ((∫ z, parisiTerminal (x + z * Real.sqrt (d q)) ∂gaussianReal 0 1) +
        (1 / 2) * (d 1 - d q))) := by
  have htendQ := tendsto_dyadicCutoff_div hq
  have hmemQ : ∀ n : ℕ, (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦ by
    have h0 : (0 : ℝ) ≤ (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n := by positivity
    refine ⟨by linarith, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast dyadicCutoff_le q n
  have hwithin : Tendsto (fun n : ℕ ↦ (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) atTop
      (𝓝[Set.Icc (-1 : ℝ) 1] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htendQ (Eventually.of_forall hmemQ)
  have htendDeriv : Tendsto
      (fun n : ℕ ↦ d ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 (d q)) :=
    Tendsto.comp (g := d) (f := fun n : ℕ ↦ (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n)
      (hdCont.continuousWithinAt ⟨by linarith [hq.1], hq.2⟩).tendsto hwithin
  have htendInt : Tendsto (fun n : ℕ ↦ ∫ z, parisiTerminal
      (x + z * Real.sqrt (min (d ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n)) (d 1)))
      ∂gaussianReal 0 1) atTop
      (𝓝 (∫ z, parisiTerminal (x + z * Real.sqrt (d q)) ∂gaussianReal 0 1)) := by
    have hminEq : min (d q) (d 1) = d q := min_eq_left (hdMono hq ⟨zero_le_one, le_rfl⟩ hq.2)
    rw [← hminEq]
    exact Tendsto.comp
      (g := fun u : ℝ ↦ ∫ z, parisiTerminal (x + z * Real.sqrt (min u (d 1))) ∂gaussianReal 0 1)
      (f := fun n : ℕ ↦ d ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n))
      ((continuous_integral_parisiTerminal_sqrt x (d 1)).tendsto (d q)) htendDeriv
  exact htendInt.add ((tendsto_const_nhds.sub htendDeriv).const_mul (1 / 2))

private lemma parisiInit_parisiDirac {w : ℕ → ℝ} (hw : IsAdmissiblePSpinWeights w)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    parisiInit w (parisiDirac q hq) x =
      (∫ z, parisiTerminal (x + z * Real.sqrt (pSpinCovDeriv w q)) ∂gaussianReal 0 1) +
        (1 / 2) * (pSpinCovDeriv w 1 - pSpinCovDeriv w q) := by
  have heq : (fun n : ℕ ↦ parisiDyadicInit w (parisiDirac q hq) n x) = fun n : ℕ ↦
      (∫ z, parisiTerminal (x + z * Real.sqrt
        (min (pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n))
          (pSpinCovDeriv w 1))) ∂gaussianReal 0 1) +
        (1 / 2) * (pSpinCovDeriv w 1 -
          pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n)) := by
    ext n
    have hkLe := dyadicCutoff_le q n
    have hstep := parisiDyadicBackward_parisiDirac_lower hw hq n (dyadicCutoff q n) le_rfl x
    rw [show (2 ^ n - dyadicCutoff q n) + dyadicCutoff q n = 2 ^ n by omega,
      Nat.sub_self, Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero] at hstep
    have hqMem : (dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      exact_mod_cast hkLe
    have hle1 : pSpinCovDeriv w ((dyadicCutoff q n : ℝ) / (2 : ℝ) ^ n) ≤ pSpinCovDeriv w 1 :=
      monotoneOn_pSpinCovDeriv hw hqMem ⟨zero_le_one, le_rfl⟩ hqMem.2
    rw [min_eq_left hle1]
    exact hstep
  rw [parisiInit_def, heq]
  exact (tendsto_parisiDyadicInit_aux (continuousOn_pSpinCovDeriv hw)
    (monotoneOn_pSpinCovDeriv hw) hq x).limUnder_eq

private lemma integral_mul_pSpinCovSecondDeriv_parisiDirac {w : ℕ → ℝ}
    (hw : IsAdmissiblePSpinWeights w) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv w t * parisiCDF (parisiDirac q hq) t) =
      (pSpinCovDeriv w 1 - pSpinCovSeries w 1) - (q * pSpinCovDeriv w q - pSpinCovSeries w q) := by
  have hind : (fun t : ℝ ↦ t * pSpinCovSecondDeriv w t * parisiCDF (parisiDirac q hq) t) =
      (Set.Ici q).indicator (fun t : ℝ ↦ t * pSpinCovSecondDeriv w t) := by
    ext t
    rw [parisiCDF_parisiDirac hq, Set.indicator_apply]
    by_cases hqt : q ≤ t <;> simp [hqt]
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici q = Set.Icc q 1 := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨⟨_, ht1⟩, hqt⟩ ↦ ⟨hqt, ht1⟩, fun ⟨hqt, ht1⟩ ↦ ⟨⟨hq.1.trans hqt, ht1⟩, hqt⟩⟩
  rw [hind, setIntegral_indicator measurableSet_Ici, hinter, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hq.2]
  have hcont : ContinuousOn (fun t ↦ t * pSpinCovSecondDeriv w t) (Set.uIcc q 1) := by
    rw [Set.uIcc_of_le hq.2]
    exact continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hw).mono
      (Set.Icc_subset_Icc (by linarith [hq.1]) le_rfl))
  have hderiv : ∀ t ∈ Set.uIcc q 1,
      HasDerivAt (pSpinCovTheta w) (t * pSpinCovSecondDeriv w t) t := by
    rw [Set.uIcc_of_le hq.2]
    intro t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1, ht.1], ht.2⟩
    have hd := ((hasDerivAt_id t).mul (hasDerivAt_pSpinCovDeriv hw htabs)).sub
      (hasDerivAt_pSpinCovSeries hw htabs)
    convert hd using 1
    · ext s; rfl
    · simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [pSpinCovTheta_def]

/-- Exact identity $\mathcal{P}(\delta_q; \xi_0, \beta, h) = F_{\mathrm{RS}}(q, \beta, h)$ for
every $q \in [0, 1]$ (Remark 2). -/
theorem paperParisiFunctional_parisiDirac_eq_rsFreeEnergy {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (β h : ℝ) :
    paperParisiFunctional c β h (parisiDirac q hq) = rsFreeEnergy c q β h := by
  set w := scaledPSpinWeight c β
  have hw : IsAdmissiblePSpinWeights w := hc.isAdmissiblePSpinWeights_mul_sqrt β
  have hsmul : w = β • pSpinWeight c := rfl
  have hser (r : ℝ) : pSpinCovSeries w r = β ^ 2 * xi0 c r := by
    rw [hsmul, pSpinCovSeries_smul, xi0_def]
  have hder (r : ℝ) : pSpinCovDeriv w r = β ^ 2 * xi0Deriv c r := by
    rw [hsmul, pSpinCovDeriv_smul, xi0Deriv_def]
  rw [paperParisiFunctional_def, parisiFunctional_def, parisiInit_parisiDirac hw hq h,
    integral_mul_pSpinCovSecondDeriv_parisiDirac hw hq, rsFreeEnergy_def]
  have hterm : (fun z : ℝ ↦ parisiTerminal (h + z * Real.sqrt (pSpinCovDeriv w q))) =
      fun z : ℝ ↦
        Real.log (Real.cosh (h + (|β| * Real.sqrt (xi0Deriv c q)) * z)) + Real.log 2 := by
    ext z
    rw [parisiTerminal_def, Real.log_mul two_ne_zero (Real.cosh_pos _).ne', add_comm, hder q,
      Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
    ring_nf
  rw [hterm, integral_add (integrable_log_cosh_affine h _) (integrable_const (Real.log 2)),
    integral_const, probReal_univ, one_smul]
  have hg : (∫ z, Real.log (Real.cosh (h + (|β| * Real.sqrt (xi0Deriv c q)) * z))
      ∂gaussianReal 0 1) =
      ∫ z, Real.log (Real.cosh (h + β * Real.sqrt (xi0Deriv c q) * z)) ∂gaussianReal 0 1 := by
    rcases le_or_gt 0 β with hβ | hβ
    · rw [abs_of_nonneg hβ]
    · rw [abs_of_neg hβ, neg_mul]
      exact integral_log_cosh_neg_scale h (β * Real.sqrt (xi0Deriv c q))
  rw [hg, hser 1, hser q, hder 1, hder q]
  ring

end ParisiDiracEvaluation

/-! ### Continuity and First-Order Stationarity of `rsFreeEnergy` -/

section ContinuityAndStationarity

private lemma continuous_real_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma hasDerivAt_real_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  rw [div_pow]
  field_simp [(Real.cosh_pos x).ne']

private lemma hasDerivAt_log_cosh (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (Real.cosh y)) (Real.tanh x) x := by
  convert ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne') using 1
  rw [Real.tanh_eq_sinh_div_cosh]

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have h1 : Real.tanh x ^ 2 ≤ 1 := (tanh_sq_lt_one x).le
  nlinarith [abs_nonneg (Real.tanh x), sq_abs (Real.tanh x)]

/-- Joint continuity of $(q, \beta, h) \mapsto F_{\mathrm{RS}}(q, \beta, h)$ on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
@[fun_prop] theorem continuous_rsFreeEnergy {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ rsFreeEnergy c p.1 p.2.1 p.2.2) := by
  have hint : Continuous (fun p : ℝ × ℝ × ℝ ↦
      ∫ z, Real.log (Real.cosh (p.2.2 + p.2.1 * Real.sqrt (xi0Deriv c p.1) * z))
        ∂gaussianReal 0 1) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨q₀, β₀, h₀⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall q₀ 1).exists_bound_of_continuousOn
      ((continuous_xi0Deriv hc).sqrt.continuousOn (s := Metric.closedBall q₀ 1))
    let M' : ℝ := max M 0
    let s : Set (ℝ × ℝ × ℝ) := Metric.ball q₀ 1 ×ˢ (Metric.ball β₀ 1 ×ˢ Metric.ball h₀ 1)
    have hs : s ∈ 𝓝 (q₀, β₀, h₀) :=
      (Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds
        ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one,
          Metric.mem_ball_self zero_lt_one⟩
    refine continuousAt_of_dominated
      (F := fun (p : ℝ × ℝ × ℝ) (z : ℝ) ↦
        Real.log (Real.cosh (p.2.2 + p.2.1 * Real.sqrt (xi0Deriv c p.1) * z)))
      (bound := fun z : ℝ ↦ (|h₀| + 1) + (|β₀| + 1) * M' * |z|)
      (Eventually.of_forall fun p ↦ (integrable_log_cosh_affine _ _).aestronglyMeasurable)
      (Filter.eventually_of_mem hs fun ⟨q, β, h⟩ ⟨hq, hβ, hh⟩ ↦ Eventually.of_forall fun z ↦ ?_)
      ((integrable_const _).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _))
      (Eventually.of_forall fun z ↦ ?_)
    · rw [Real.norm_eq_abs]
      have hqDist : |q - q₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hq
      have hβDist : |β - β₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hβ
      have hhDist : |h - h₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
      have hq' : |q| ≤ |q₀| + 1 := by linarith [abs_sub_abs_le_abs_sub q q₀]
      have hβ' : |β| ≤ |β₀| + 1 := by linarith [abs_sub_abs_le_abs_sub β β₀]
      have hh' : |h| ≤ |h₀| + 1 := by linarith [abs_sub_abs_le_abs_sub h h₀]
      have hsq : Real.sqrt (xi0Deriv c q) ≤ M' :=
        (le_abs_self _).trans ((hM q (Metric.ball_subset_closedBall hq)).trans (le_max_left M 0))
      calc |Real.log (Real.cosh (h + β * Real.sqrt (xi0Deriv c q) * z))|
        _ ≤ |h + β * Real.sqrt (xi0Deriv c q) * z| := abs_log_cosh_le _
        _ ≤ |h| + |β * Real.sqrt (xi0Deriv c q) * z| := abs_add_le _ _
        _ = |h| + |β| * Real.sqrt (xi0Deriv c q) * |z| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ (|h₀| + 1) + (|β₀| + 1) * M' * |z| := by gcongr
    · have hcont : Continuous fun p : ℝ × ℝ × ℝ ↦
          Real.log (Real.cosh (p.2.2 + p.2.1 * Real.sqrt (xi0Deriv c p.1) * z)) := by
        have h1 : Continuous fun p : ℝ × ℝ × ℝ ↦ xi0Deriv c p.1 :=
          (continuous_xi0Deriv hc).comp continuous_fst
        have h2 : Continuous fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (xi0Deriv c p.1) := h1.sqrt
        have h3 : Continuous fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1 * Real.sqrt (xi0Deriv c p.1) * z :=
          (continuous_snd.comp continuous_snd).add
            (((continuous_fst.comp continuous_snd).mul h2).mul continuous_const)
        exact continuous_log_cosh.comp h3
      exact hcont.continuousAt
  have hrem : Continuous (fun p : ℝ × ℝ × ℝ ↦
      (1 / 2) * p.2.1 ^ 2 * (xi0 c 1 - xi0 c p.1 - (1 - p.1) * xi0Deriv c p.1)) := by
    have h1 : Continuous fun p : ℝ × ℝ × ℝ ↦ xi0 c p.1 := (continuous_xi0 hc).comp continuous_fst
    have h2 : Continuous fun p : ℝ × ℝ × ℝ ↦ xi0Deriv c p.1 :=
      (continuous_xi0Deriv hc).comp continuous_fst
    fun_prop
  exact hint.add hrem

private lemma hasDerivAt_sqrt_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hpos : 0 < f x) :
    HasDerivAt (fun r ↦ Real.sqrt (f r)) (f' / (2 * Real.sqrt (f x))) x := by
  have hrpow : HasDerivAt (fun r ↦ (f r) ^ ((1 : ℝ) / 2))
      (f' * ((1 : ℝ) / 2) * (f x) ^ ((1 : ℝ) / 2 - 1)) x :=
    HasDerivAt.rpow_const hf (Or.inl hpos.ne')
  have heq : (fun r ↦ Real.sqrt (f r)) = fun r ↦ (f r) ^ ((1 : ℝ) / 2) :=
    funext fun r ↦ Real.sqrt_eq_rpow (f r)
  rw [heq]
  refine hrpow.congr_deriv ?_
  have hpow : (f x) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (f x))⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le,
      Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

/-- First-order derivative $\partial_q F_{\mathrm{RS}}(q, \beta, h) =
\frac{\beta^2}{2}\xi_0''(q)\bigl(q - \mathbb{E}[\tanh^2(h + \beta\sqrt{\xi_0'(q)}\,Z)]\bigr)$
for $q > 0$ and $\xi_0(1) > 0$. -/
theorem hasDerivAt_rsFreeEnergy {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {q : ℝ} (hq : 0 < q) (β h : ℝ) :
    HasDerivAt (fun r ↦ rsFreeEnergy c r β h)
      ((1 / 2) * β ^ 2 * xi0SecondDeriv c q *
        (q - ∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c q) * z) ^ 2 ∂gaussianReal 0 1)) q := by
  let s : ℝ → ℝ := fun r ↦ β * Real.sqrt (xi0Deriv c r)
  let s' : ℝ → ℝ := fun r ↦ β * (xi0SecondDeriv c r / (2 * Real.sqrt (xi0Deriv c r)))
  have hsDeriv : ∀ {r : ℝ}, 0 < r → HasDerivAt s (s' r) r := fun {r} hr ↦
    (hasDerivAt_sqrt_comp (hasDerivAt_xi0Deriv hc r) (hc.xi0Deriv_pos_of_pos hxi hr)).const_mul β
  have hFDeriv : ∀ {r : ℝ}, 0 < r → ∀ z : ℝ,
      HasDerivAt (fun u ↦ Real.log (Real.cosh (h + s u * z)))
        (Real.tanh (h + s r * z) * (s' r * z)) r := fun {r} hr z ↦ by
    have harg : HasDerivAt (fun u ↦ h + s u * z) (s' r * z) r :=
      ((hsDeriv hr).mul_const z).const_add h
    exact (hasDerivAt_log_cosh (h + s r * z)).comp r harg
  have hball : ∀ r ∈ Metric.ball q (q / 2), q / 2 < r := fun r hr ↦ by
    have := abs_lt.mp (Metric.mem_ball.mp hr)
    linarith
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall q (q / 2)).exists_bound_of_continuousOn
    ((continuous_xi0SecondDeriv hc).continuousOn (s := Metric.closedBall q (q / 2)))
  let M₂' : ℝ := max M₂ 0
  have hlowPos : 0 < Real.sqrt (xi0Deriv c (q / 2)) :=
    Real.sqrt_pos.mpr (hc.xi0Deriv_pos_of_pos hxi (half_pos hq))
  let C : ℝ := |β| * M₂' / (2 * Real.sqrt (xi0Deriv c (q / 2)))
  have hmeasDeriv : AEStronglyMeasurable
      (fun z : ℝ ↦ Real.tanh (h + s q * z) * (s' q * z)) (gaussianReal 0 1) := by
    have hcont : Continuous fun z : ℝ ↦ Real.tanh (h + s q * z) * (s' q * z) :=
      (continuous_real_tanh.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        (continuous_const.mul continuous_id)
    exact hcont.aestronglyMeasurable
  have hintDeriv : HasDerivAt
      (fun r ↦ ∫ z, Real.log (Real.cosh (h + s r * z)) ∂gaussianReal 0 1)
      (∫ z, Real.tanh (h + s q * z) * (s' q * z) ∂gaussianReal 0 1) q := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r z ↦ Real.log (Real.cosh (h + s r * z)))
      (F' := fun r z ↦ Real.tanh (h + s r * z) * (s' r * z))
      (Metric.ball_mem_nhds q (half_pos hq))
      (Eventually.of_forall fun r ↦ (integrable_log_cosh_affine h (s r)).aestronglyMeasurable)
      (integrable_log_cosh_affine h (s q))
      hmeasDeriv
      (Eventually.of_forall fun z r hr ↦ ?_)
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul C)
      (Eventually.of_forall fun z r hr ↦ hFDeriv (lt_trans (half_pos hq) (hball r hr)) z)).2
    have hrPos : 0 < r := lt_trans (half_pos hq) (hball r hr)
    have hsqGe : Real.sqrt (xi0Deriv c (q / 2)) ≤ Real.sqrt (xi0Deriv c r) :=
      Real.sqrt_le_sqrt (monotoneOn_xi0Deriv hc (half_pos hq).le hrPos.le (hball r hr).le)
    have hsecLe : xi0SecondDeriv c r ≤ M₂' :=
      (le_abs_self _).trans ((hM₂ r (Metric.ball_subset_closedBall hr)).trans (le_max_left M₂ 0))
    have hdivLe : xi0SecondDeriv c r / (2 * Real.sqrt (xi0Deriv c r)) ≤
        M₂' / (2 * Real.sqrt (xi0Deriv c (q / 2))) :=
      div_le_div₀ (le_max_right M₂ 0) hsecLe (by positivity)
        (mul_le_mul_of_nonneg_left hsqGe two_pos.le)
    have hs'Le : |s' r| ≤ C := by
      rw [show s' r = β * (xi0SecondDeriv c r / (2 * Real.sqrt (xi0Deriv c r))) from rfl,
        abs_mul, abs_div, abs_of_nonneg (xi0SecondDeriv_nonneg hrPos.le),
        abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
      exact (mul_le_mul_of_nonneg_left hdivLe (abs_nonneg β)).trans_eq (by dsimp only [C]; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |Real.tanh (h + s r * z)| * (|s' r| * |z|)
      _ ≤ 1 * (C * |z|) := by gcongr; exact abs_tanh_le_one _
      _ = C * |z| := one_mul _
  have hibp : (∫ z, Real.tanh (h + s q * z) * (s' q * z) ∂gaussianReal 0 1) =
      (1 / 2) * β ^ 2 * xi0SecondDeriv c q *
        (1 - ∫ z, Real.tanh (h + s q * z) ^ 2 ∂gaussianReal 0 1) := by
    have hfac : (fun z : ℝ ↦ Real.tanh (h + s q * z) * (s' q * z)) =
        fun z : ℝ ↦ s' q * (z * Real.tanh (h + s q * z)) := by ext z; ring
    rw [hfac, integral_const_mul,
      TauCeti.Probability.integral_mul_comp_affine_gaussianReal
        (f := Real.tanh) (A := 1) (B := 1)
        (by
          rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from
            funext Real.tanh_eq_sinh_div_cosh]
          exact Real.contDiff_sinh.div Real.contDiff_cosh fun y ↦ (Real.cosh_pos y).ne')
        abs_tanh_le_one
        (fun y ↦ by
          rw [(hasDerivAt_real_tanh y).deriv, abs_of_nonneg (sub_nonneg.mpr (tanh_sq_lt_one y).le)]
          linarith [sq_nonneg (Real.tanh y)])
        h (s q)]
    have hderTanh : (fun z : ℝ ↦ deriv Real.tanh (h + s q * z)) =
        fun z : ℝ ↦ 1 - Real.tanh (h + s q * z) ^ 2 := by
      ext z; exact (hasDerivAt_real_tanh _).deriv
    have hintTanhSq : Integrable (fun z : ℝ ↦ Real.tanh (h + s q * z) ^ 2) (gaussianReal 0 1) :=
      Integrable.of_bound
        ((continuous_real_tanh.comp
          (continuous_const.add (continuous_const.mul continuous_id))).pow 2).aestronglyMeasurable
        1 (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)
    rw [hderTanh, integral_sub (integrable_const 1) hintTanhSq, integral_const, probReal_univ,
      one_smul]
    have hsqPos : Real.sqrt (xi0Deriv c q) ≠ 0 :=
      (Real.sqrt_pos.mpr (hc.xi0Deriv_pos_of_pos hxi hq)).ne'
    have hprod : s' q * s q = (1 / 2) * β ^ 2 * xi0SecondDeriv c q := by
      dsimp only [s', s]
      field_simp [hsqPos]
    calc s' q * (s q * (1 - ∫ z, Real.tanh (h + s q * z) ^ 2 ∂gaussianReal 0 1))
      _ = (s' q * s q) * (1 - ∫ z, Real.tanh (h + s q * z) ^ 2 ∂gaussianReal 0 1) := by ring
      _ = (1 / 2) * β ^ 2 * xi0SecondDeriv c q *
            (1 - ∫ z, Real.tanh (h + s q * z) ^ 2 ∂gaussianReal 0 1) := by rw [hprod]
  have hremDeriv : HasDerivAt
      (fun r ↦ (1 / 2) * β ^ 2 * (xi0 c 1 - xi0 c r - (1 - r) * xi0Deriv c r))
      (-(1 / 2) * β ^ 2 * (1 - q) * xi0SecondDeriv c q) q := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * xi0Deriv c r)
        ((-1) * xi0Deriv c q + (1 - q) * xi0SecondDeriv c q) q := by
      simpa using
        ((hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id q)).fun_mul (hasDerivAt_xi0Deriv hc q)
    have hd2 := ((hasDerivAt_const q (xi0 c 1)).fun_sub (hasDerivAt_xi0 hc q)).fun_sub hd1
    exact (hd2.const_mul ((1 / 2) * β ^ 2)).congr_deriv (by ring)
  rw [hibp] at hintDeriv
  refine (hintDeriv.add hremDeriv).congr_deriv ?_
  dsimp only [s]
  ring

private lemma integral_tanh_sq_rs_eq (c : ℕ → ℝ) (q β h : ℝ) :
    (∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c q) * z) ^ 2 ∂gaussianReal 0 1) =
      ∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1 := by
  have hsq : Real.sqrt (xiDeriv c β q) = |β| * Real.sqrt (xi0Deriv c q) := by
    rw [xiDeriv_eq_sq_mul_xi0Deriv, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
  rw [hsq]
  rcases le_or_gt 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    congr 1; ext z; ring_nf
  · rw [abs_of_neg hβ]
    have hsym : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hcont : Continuous fun z : ℝ ↦ Real.tanh (h + β * Real.sqrt (xi0Deriv c q) * z) ^ 2 :=
      (continuous_real_tanh.comp
        (continuous_const.add (continuous_const.mul continuous_id))).pow 2
    calc (∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c q) * z) ^ 2 ∂gaussianReal 0 1)
      _ = ∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c q) * z) ^ 2
            ∂((gaussianReal 0 1).map fun z : ℝ ↦ -z) := by rw [hsym]
      _ = ∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c q) * (-z)) ^ 2 ∂gaussianReal 0 1 := by
        rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
      _ = ∫ z, Real.tanh (-β * Real.sqrt (xi0Deriv c q) * z + h) ^ 2 ∂gaussianReal 0 1 := by
        congr 1; ext z; ring_nf

private lemma integral_tanh_sq_affine_lt_one (a b : ℝ) :
    ∫ z, Real.tanh (a + b * z) ^ 2 ∂gaussianReal 0 1 < 1 := by
  have hint : Integrable (fun z ↦ Real.tanh (a + b * z) ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound
      ((continuous_real_tanh.comp
        (continuous_const.add (continuous_const.mul continuous_id))).pow 2).aestronglyMeasurable
      1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)
  have hpos : 0 < ∫ z, (1 - Real.tanh (a + b * z) ^ 2) ∂gaussianReal 0 1 := by
    have hintsub : Integrable (fun z ↦ 1 - Real.tanh (a + b * z) ^ 2) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).sub hint
    refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z ↦
      show (0 : ℝ) ≤ 1 - Real.tanh (a + b * z) ^ 2 by
        linarith [tanh_sq_lt_one (a + b * z)]) hintsub).mpr ?_
    have heq : Function.support (fun z ↦ 1 - Real.tanh (a + b * z) ^ 2) = Set.univ := by
      ext z; simp [(sub_pos.mpr (tanh_sq_lt_one (a + b * z))).ne']
    rw [heq, measure_univ]; norm_num
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hpos
  linarith

private lemma log_cosh_add_sub_log_cosh_le {h : ℝ} (hh : h ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ,
      Real.log (Real.cosh (h + y)) - Real.log (Real.cosh h) - y * Real.tanh h ≤
        (1 / 2) * (1 - (1 / 2) * Real.tanh h ^ 2) * y ^ 2 + B * |y| ^ 3 := by
  have htanhPos : 0 < Real.tanh h ^ 2 := by
    refine sq_pos_of_ne_zero fun ht0 ↦ hh ?_
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at ht0
    rcases ht0 with hsinh | hcosh
    · exact Real.sinh_eq_zero.mp hsinh
    · exact absurd hcosh (Real.cosh_pos h).ne'
  have hcont : Continuous (fun y : ℝ ↦ 1 - Real.tanh (h + y) ^ 2) :=
    continuous_const.sub ((continuous_real_tanh.comp (continuous_const.add continuous_id)).pow 2)
  obtain ⟨δ, hδ, hδBound⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0))
    ((1 / 2) * Real.tanh h ^ 2) (by positivity)
  let κ : ℝ := 1 - (1 / 2) * Real.tanh h ^ 2
  let ψ : ℝ → ℝ := fun y ↦
    (1 / 2) * κ * y ^ 2 + y * Real.tanh h + Real.log (Real.cosh h) - Real.log (Real.cosh (h + y))
  let ψ' : ℝ → ℝ := fun y ↦ κ * y + Real.tanh h - Real.tanh (h + y)
  have hψDeriv : ∀ y : ℝ, HasDerivAt ψ (ψ' y) y := fun y ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * κ * u ^ 2) (κ * y) y :=
      ((hasDerivAt_pow 2 y).const_mul ((1 / 2) * κ)).congr_deriv (by push_cast; ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u * Real.tanh h) (Real.tanh h) y :=
      ((hasDerivAt_id y).mul_const (Real.tanh h)).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * κ * u ^ 2 + u * Real.tanh h +
        Real.log (Real.cosh h)) (κ * y + Real.tanh h) y :=
      (hd1.fun_add hd2).add_const (Real.log (Real.cosh h))
    have hd4 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.cosh (h + u))) (Real.tanh (h + y)) y :=
      ((hasDerivAt_log_cosh (h + y)).comp y ((hasDerivAt_id y).const_add h)).congr_deriv
        (mul_one _)
    exact hd3.fun_sub hd4
  have hψ'Deriv : ∀ y : ℝ, HasDerivAt ψ' (κ - (1 - Real.tanh (h + y) ^ 2)) y := fun y ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ κ * u + Real.tanh h) κ y :=
      (((hasDerivAt_id y).const_mul κ).add_const (Real.tanh h)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.tanh (h + u)) (1 - Real.tanh (h + y) ^ 2) y :=
      ((hasDerivAt_real_tanh (h + y)).comp y ((hasDerivAt_id y).const_add h)).congr_deriv
        (mul_one _)
    exact hd1.fun_sub hd2
  have hψ''Nonneg : ∀ y ∈ Metric.ball (0 : ℝ) δ, 0 ≤ κ - (1 - Real.tanh (h + y) ^ 2) := by
    intro y hy
    have hdist := abs_lt.mp (by simpa [Real.dist_eq, add_zero] using hδBound hy)
    dsimp only [κ]; linarith
  have hψ'Mono : MonotoneOn ψ' (Metric.ball (0 : ℝ) δ) :=
    monotoneOn_of_deriv_nonneg (convex_ball 0 δ)
      (fun y _ ↦ (hψ'Deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hψ'Deriv y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hψ'Deriv y).deriv]
        exact hψ''Nonneg y ((Metric.isOpen_ball (x := (0 : ℝ)) (ε := δ)).interior_eq ▸ hy)
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [add_zero]; ring
  have hψ'0 : ψ' 0 = 0 := by dsimp only [ψ']; rw [add_zero]; ring
  have hlocal : ∀ y ∈ Metric.ball (0 : ℝ) δ,
      Real.log (Real.cosh (h + y)) - Real.log (Real.cosh h) - y * Real.tanh h ≤
        (1 / 2) * κ * y ^ 2 := by
    intro y hy
    suffices hnonneg : 0 ≤ ψ y by dsimp only [ψ] at hnonneg; linarith
    rcases le_or_gt 0 y with hy0 | hy0
    · have hmono : MonotoneOn ψ (Set.Icc 0 y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
          (fun u _ ↦ (hψDeriv u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hψDeriv u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [(hψDeriv u).deriv, ← hψ'0]
            have huBall : u ∈ Metric.ball (0 : ℝ) δ := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (interior_subset hu).1]
              exact lt_of_le_of_lt (interior_subset hu).2
                (by simpa [Real.dist_eq, abs_of_nonneg hy0] using hy)
            exact hψ'Mono (Metric.mem_ball_self hδ) huBall (interior_subset hu).1
      rw [← hψ0]; exact hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    · have hanti : AntitoneOn ψ (Set.Icc y 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc y 0)
          (fun u _ ↦ (hψDeriv u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hψDeriv u).differentiableAt.differentiableWithinAt)
          fun u hu ↦ by
            rw [(hψDeriv u).deriv, ← hψ'0]
            have huBall : u ∈ Metric.ball (0 : ℝ) δ := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero,
                abs_of_nonpos (interior_subset hu).2]
              have hyBall : -y < δ := by
                simpa [Real.dist_eq, abs_of_neg hy0] using hy
              linarith [(interior_subset hu).1]
            exact hψ'Mono huBall (Metric.mem_ball_self hδ) (interior_subset hu).2
      rw [← hψ0]; exact hanti ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0.le
  refine ⟨2 / δ ^ 2, by positivity, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.ball (0 : ℝ) δ
  · have h1 := hlocal y hy
    have h2 : 0 ≤ (2 / δ ^ 2) * |y| ^ 3 := by positivity
    dsimp only [κ] at h1; linarith
  · have hyGe : δ ≤ |y| := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hlip : Real.log (Real.cosh (h + y)) - Real.log (Real.cosh h) ≤ |y| := by
      have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u ↦ Real.log (Real.cosh u)) (f' := Real.tanh) (C := 1) (s := Set.univ)
        (fun u _ ↦ (hasDerivAt_log_cosh u).hasDerivWithinAt)
        (fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_tanh_le_one u) convex_univ
        (Set.mem_univ h) (Set.mem_univ (h + y))
      simp only [add_sub_cancel_left, Real.norm_eq_abs, one_mul] at hconv
      exact (le_abs_self _).trans hconv
    have hytanh : -y * Real.tanh h ≤ |y| := by
      calc -y * Real.tanh h ≤ |-y * Real.tanh h| := le_abs_self _
        _ = |y| * |Real.tanh h| := by rw [abs_mul, abs_neg]
        _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left (abs_tanh_le_one h) (abs_nonneg y)
        _ = |y| := mul_one _
    have hcube : 2 * |y| ≤ (2 / δ ^ 2) * |y| ^ 3 := by
      have hpow2 : δ ^ 2 ≤ |y| ^ 2 := by nlinarith
      have h4 : 2 * |y| * δ ^ 2 ≤ 2 * |y| ^ 3 := by
        calc 2 * |y| * δ ^ 2 ≤ 2 * |y| * |y| ^ 2 :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = 2 * |y| ^ 3 := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
      exact h4
    have hquadPos : 0 ≤ (1 / 2) * (1 - (1 / 2) * Real.tanh h ^ 2) * y ^ 2 := by
      have : 0 ≤ 1 - (1 / 2) * Real.tanh h ^ 2 := by linarith [tanh_sq_lt_one h]
      positivity
    linarith

private lemma not_isMinOn_zero_of_ne_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) {h : ℝ} (hh : h ≠ 0) :
    ¬ IsMinOn (fun q ↦ rsFreeEnergy c q β h) (Set.Icc (0 : ℝ) 1) 0 := by
  intro hmin
  obtain ⟨B, hB0, hB⟩ := log_cosh_add_sub_log_cosh_le hh
  have htanhPos : 0 < Real.tanh h ^ 2 := by
    refine sq_pos_of_ne_zero fun ht0 ↦ hh ?_
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at ht0
    rcases ht0 with hsinh | hcosh
    · exact Real.sinh_eq_zero.mp hsinh
    · exact absurd hcosh (Real.cosh_pos h).ne'
  let M₃ : ℝ := ∫ z, |z| ^ 3 ∂gaussianReal 0 1
  have hM₃0 : 0 ≤ M₃ := integral_nonneg fun _ ↦ by positivity
  have hint1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hint3 : Integrable (fun z : ℝ ↦ |z| ^ 3) (gaussianReal 0 1) := by
    have h3 := (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_rpow
      (by norm_num) ENNReal.ofNat_ne_top
    simpa [Real.norm_eq_abs] using h3
  have hcont : Continuous (fun q : ℝ ↦
      -(1 / 4) * Real.tanh h ^ 2 + B * M₃ * |β| * Real.sqrt (xi0Deriv c q) + (1 / 2) * q) :=
    (continuous_const.add (continuous_const.mul (continuous_xi0Deriv hc).sqrt)).add
      (continuous_const.mul continuous_id)
  have hlim : Tendsto (fun q : ℝ ↦
      -(1 / 4) * Real.tanh h ^ 2 + B * M₃ * |β| * Real.sqrt (xi0Deriv c q) + (1 / 2) * q)
      (𝓝[>] 0) (𝓝 (-(1 / 4) * Real.tanh h ^ 2)) := by
    convert hcont.continuousWithinAt.tendsto using 2
    simp
  obtain ⟨δ, hδ, hδSub⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ((1 / 4) * Real.tanh h ^ 2)
    (by positivity)
  set q₀ : ℝ := min (δ / 2) (1 / 2)
  have hq₀Pos : 0 < q₀ := lt_min (half_pos hδ) (by norm_num)
  have hq₀Lt1 : q₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hq₀Neg : -(1 / 4) * Real.tanh h ^ 2 +
      B * M₃ * |β| * Real.sqrt (xi0Deriv c q₀) + (1 / 2) * q₀ < 0 := by
    have hdist := abs_lt.mp (hδSub hq₀Pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq₀Pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
    linarith
  set s : ℝ := β * Real.sqrt (xi0Deriv c q₀)
  have hxi'Pos : 0 < xi0Deriv c q₀ := hc.xi0Deriv_pos_of_pos hxi hq₀Pos
  have hsSq : s ^ 2 = β ^ 2 * xi0Deriv c q₀ := by
    dsimp only [s]; rw [mul_pow, Real.sq_sqrt hxi'Pos.le]
  have hsCube : |s| ^ 3 = |β| ^ 3 * Real.sqrt (xi0Deriv c q₀) ^ 3 := by
    dsimp only [s]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  have hpt : ∀ z : ℝ,
      Real.log (Real.cosh (h + s * z)) - Real.log (Real.cosh h) ≤
        (s * Real.tanh h) * z +
          ((1 / 2) * (1 - (1 / 2) * Real.tanh h ^ 2) * s ^ 2) * z ^ 2 +
          (B * |s| ^ 3) * |z| ^ 3 := fun z ↦ by
    have h1 := hB (s * z)
    have h2 : |s * z| ^ 3 = |s| ^ 3 * |z| ^ 3 := by rw [abs_mul, mul_pow]
    linarith [show (s * z) * Real.tanh h = (s * Real.tanh h) * z by ring,
      show (1 / 2) * (1 - (1 / 2) * Real.tanh h ^ 2) * (s * z) ^ 2 =
        ((1 / 2) * (1 - (1 / 2) * Real.tanh h ^ 2) * s ^ 2) * z ^ 2 by ring,
      show B * |s * z| ^ 3 = (B * |s| ^ 3) * |z| ^ 3 by rw [h2]; ring]
  have hintDiff : (∫ z, Real.log (Real.cosh (h + s * z)) ∂gaussianReal 0 1) -
      Real.log (Real.cosh h) =
      ∫ z, (Real.log (Real.cosh (h + s * z)) - Real.log (Real.cosh h)) ∂gaussianReal 0 1 := by
    rw [integral_sub (integrable_log_cosh_affine h s) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hintBound := integral_mono
    ((integrable_log_cosh_affine h s).sub (integrable_const _))
    (((hint1.const_mul _).fun_add (hint2.const_mul _)).fun_add (hint3.const_mul _)) hpt
  rw [integral_add ((hint1.const_mul _).fun_add (hint2.const_mul _)) (hint3.const_mul _),
    integral_add (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal] at hintBound
  simp only [NNReal.coe_one, zero_pow two_ne_zero, add_zero, mul_zero, zero_add, mul_one]
    at hintBound
  have hdiff : rsFreeEnergy c q₀ β h - rsFreeEnergy c 0 β h < 0 := by
    have hsq3 : |β| ^ 3 * Real.sqrt (xi0Deriv c q₀) ^ 3 =
        β ^ 2 * xi0Deriv c q₀ * (|β| * Real.sqrt (xi0Deriv c q₀)) := by
      have hβ2 : |β| ^ 2 = β ^ 2 := sq_abs β
      have hxi2 : Real.sqrt (xi0Deriv c q₀) ^ 2 = xi0Deriv c q₀ := Real.sq_sqrt hxi'Pos.le
      calc |β| ^ 3 * Real.sqrt (xi0Deriv c q₀) ^ 3
        _ = |β| ^ 2 * Real.sqrt (xi0Deriv c q₀) ^ 2 * (|β| * Real.sqrt (xi0Deriv c q₀)) := by ring
        _ = β ^ 2 * xi0Deriv c q₀ * (|β| * Real.sqrt (xi0Deriv c q₀)) := by rw [hβ2, hxi2]
    have hstep1 : rsFreeEnergy c q₀ β h - rsFreeEnergy c 0 β h ≤
        β ^ 2 * xi0Deriv c q₀ *
          (-(1 / 4) * Real.tanh h ^ 2 + B * M₃ * |β| * Real.sqrt (xi0Deriv c q₀) +
            (1 / 2) * q₀) := by
      rw [rsFreeEnergy_def, rsFreeEnergy_zero_right]
      dsimp only [s, Pi.sub_apply] at hintDiff hintBound
      have hxiNonneg : 0 ≤ (1 / 2) * β ^ 2 * xi0 c q₀ :=
        mul_nonneg (by positivity) (xi0_nonneg hq₀Pos.le)
      have hbound2 : (1 / 2) * (1 - (1 / 2) * Real.tanh h ^ 2) * s ^ 2 + B * |s| ^ 3 * M₃ +
          (1 / 2) * β ^ 2 * (xi0 c 1 - xi0 c q₀ - (1 - q₀) * xi0Deriv c q₀) -
          (1 / 2) * β ^ 2 * xi0 c 1 ≤
          β ^ 2 * xi0Deriv c q₀ *
            (-(1 / 4) * Real.tanh h ^ 2 + B * M₃ * |β| * Real.sqrt (xi0Deriv c q₀) +
              (1 / 2) * q₀) := by
        rw [hsSq, hsCube, hsq3]
        nlinarith
      dsimp only [s] at hbound2
      linarith [hintDiff, hintBound, hbound2]
    have hpref : 0 < β ^ 2 * xi0Deriv c q₀ := mul_pos (sq_pos_of_ne_zero hβ) hxi'Pos
    exact lt_of_le_of_lt hstep1 (mul_neg_of_pos_of_neg hpref hq₀Neg)
  linarith [show rsFreeEnergy c 0 β h ≤ rsFreeEnergy c q₀ β h from
    hmin ⟨hq₀Pos.le, hq₀Lt1.le⟩]

private lemma not_isMinOn_one {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) (h : ℝ) :
    ¬ IsMinOn (fun q ↦ rsFreeEnergy c q β h) (Set.Icc (0 : ℝ) 1) 1 := by
  intro hmin
  have hd := hasDerivAt_rsFreeEnergy hc hxi zero_lt_one β h
  have hdPos : 0 < (1 / 2) * β ^ 2 * xi0SecondDeriv c 1 *
      (1 - ∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c 1) * z) ^ 2 ∂gaussianReal 0 1) := by
    have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    have hxi2 : 0 < xi0SecondDeriv c 1 := hc.xi0SecondDeriv_pos_of_pos hxi zero_lt_one
    have htanh : ∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c 1) * z) ^ 2 ∂gaussianReal 0 1 < 1 :=
      integral_tanh_sq_affine_lt_one h _
    positivity
  obtain ⟨δ, hδ, hδSub⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope_zero
    (((1 / 2) * β ^ 2 * xi0SecondDeriv c 1 *
      (1 - ∫ z, Real.tanh (h + β * Real.sqrt (xi0Deriv c 1) * z) ^ 2 ∂gaussianReal 0 1)) / 2)
    (half_pos hdPos)
  set t : ℝ := -(min (δ / 2) (1 / 2))
  have htNe : t ≠ 0 := by
    have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    linarith
  have htDist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hdistSlope := abs_lt.mp (hδSub htNe htDist)
  have htNeg : t < 0 := by
    have : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    linarith
  have htInvNeg : t⁻¹ < 0 := inv_lt_zero.mpr htNeg
  rw [smul_eq_mul] at hdistSlope
  have hposSlope : 0 < t⁻¹ * (rsFreeEnergy c (1 + t) β h - rsFreeEnergy c 1 β h) := by linarith
  have hlt1 : rsFreeEnergy c (1 + t) β h < rsFreeEnergy c 1 β h := by
    by_contra hle; push Not at hle
    exact lt_irrefl _ (lt_of_lt_of_le hposSlope
      (mul_nonpos_of_nonpos_of_nonneg htInvNeg.le (sub_nonneg.mpr hle)))
  have hmem : 1 + t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, by linarith⟩
    have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  linarith [show rsFreeEnergy c 1 β h ≤ rsFreeEnergy c (1 + t) β h from hmin hmem]

/-- **Remark 2 (`\label{rem:singl}`, line 268)**: every global minimizer $q^* \in [0, 1]$ of
$q \mapsto F_{\mathrm{RS}}(q, \beta, h)$ belongs to the self-consistency fixed-point set
$Q^*(\beta, h)$. -/
theorem isMinOn_rsFreeEnergy_mem_atFixedPoints {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) (h : ℝ) {qStar : ℝ}
    (hqStar : qStar ∈ Set.Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun q ↦ rsFreeEnergy c q β h) (Set.Icc (0 : ℝ) 1) qStar) :
    qStar ∈ atFixedPoints c β h := by
  rcases hqStar.1.eq_or_lt with rfl | hq0
  · by_cases hh : h = 0
    · subst hh; exact zero_mem_atFixedPoints_zero c β
    · exact absurd hmin (not_isMinOn_zero_of_ne_zero hc hxi hβ hh)
  · rcases hqStar.2.eq_or_lt with rfl | hq1
    · exact absurd hmin (not_isMinOn_one hc hxi hβ h)
    · have hloc : IsLocalMin (fun q ↦ rsFreeEnergy c q β h) qStar :=
        hmin.isLocalMin (Filter.mem_of_superset (Ioo_mem_nhds hq0 hq1) Set.Ioo_subset_Icc_self)
      have hd0 := hloc.hasDerivAt_eq_zero (hasDerivAt_rsFreeEnergy hc hxi hq0 β h)
      have hfacNe : (1 / 2) * β ^ 2 * xi0SecondDeriv c qStar ≠ 0 := by
        have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
        have hxi2 : 0 < xi0SecondDeriv c qStar := hc.xi0SecondDeriv_pos_of_pos hxi hq0
        positivity
      rw [mul_eq_zero] at hd0
      rcases hd0 with h0 | hsub0
      · exact absurd h0 hfacNe
      · refine ⟨hqStar, ?_⟩
        rw [← integral_tanh_sq_rs_eq c qStar β h]
        linarith

end ContinuityAndStationarity

/-! ### Elementary Fourth-Order Lower Bound and Zero-Field Local Minimum at `q = 0` -/

section FourthOrderBound

/-- Elementary fourth-order lower bound $\log\cosh x \ge \frac{1}{2}x^2 - \frac{1}{12}x^4$ for all
$x \in \mathbb{R}$. -/
theorem log_cosh_ge_half_sq_sub_twelfth_pow_four (x : ℝ) :
    (1 / 2) * x ^ 2 - (1 / 12) * x ^ 4 ≤ Real.log (Real.cosh x) := by
  let g : ℝ → ℝ := fun y ↦ Real.log (Real.cosh y) - (1 / 2) * y ^ 2 + (1 / 12) * y ^ 4
  let g' : ℝ → ℝ := fun y ↦ Real.tanh y - y + (1 / 3) * y ^ 3
  let g'' : ℝ → ℝ := fun y ↦ y ^ 2 - Real.tanh y ^ 2
  have hgDeriv : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (Real.cosh u) - (1 / 2) * u ^ 2)
        (Real.tanh y - y) y :=
      ((hasDerivAt_log_cosh y).fun_sub ((hasDerivAt_pow 2 y).const_mul (1 / 2))).congr_deriv
        (by push_cast; ring)
    have hd3 : HasDerivAt (fun u : ℝ ↦ (1 / 12) * u ^ 4) ((1 / 3) * y ^ 3) y :=
      ((hasDerivAt_pow 4 y).const_mul (1 / 12)).congr_deriv (by push_cast; ring)
    exact hd1.fun_add hd3
  have hg'Deriv : ∀ y : ℝ, HasDerivAt g' (g'' y) y := fun y ↦ by
    have hd1 := (hasDerivAt_real_tanh y).fun_sub (hasDerivAt_id y)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 3) * u ^ 3) (y ^ 2) y :=
      ((hasDerivAt_pow 3 y).const_mul (1 / 3)).congr_deriv (by push_cast; ring)
    exact (hd1.fun_add hd2).congr_deriv (by dsimp only [g'']; ring)
  have hg''Nonneg : ∀ y : ℝ, 0 ≤ g'' y := fun y ↦ by
    have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.tanh)
      (f' := fun u ↦ 1 - Real.tanh u ^ 2) (C := 1) (s := Set.univ)
      (fun u _ ↦ (hasDerivAt_real_tanh u).hasDerivWithinAt)
      (fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (tanh_sq_lt_one u).le)]
        linarith [sq_nonneg (Real.tanh u)])
      convex_univ (Set.mem_univ 0) (Set.mem_univ y)
    simp only [Real.tanh_zero, sub_zero, Real.norm_eq_abs, one_mul] at hconv
    dsimp only [g'']
    nlinarith [sq_abs (Real.tanh y), sq_abs y, abs_nonneg (Real.tanh y)]
  have hg'Mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun y ↦ (hg'Deriv y).differentiableAt)
      fun y ↦ by rw [(hg'Deriv y).deriv]; exact hg''Nonneg y
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hg'0 : g' 0 = 0 := by dsimp only [g']; rw [Real.tanh_zero]; ring
  suffices hnonneg : 0 ≤ g x by dsimp only [g] at hnonneg; linarith
  rcases le_or_gt 0 x with hx | hx
  · have hmono : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun y _ ↦ (hgDeriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hgDeriv y).differentiableAt.differentiableWithinAt)
        fun y hy ↦ by
          rw [(hgDeriv y).deriv, ← hg'0]
          exact hg'Mono (interior_subset hy).1
    rw [← hg0]; exact hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  · have hanti : AntitoneOn g (Set.Icc x 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc x 0)
        (fun y _ ↦ (hgDeriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hgDeriv y).differentiableAt.differentiableWithinAt)
        fun y hy ↦ by
          rw [(hgDeriv y).deriv, ← hg'0]
          exact hg'Mono (interior_subset hy).2
    rw [← hg0]; exact hanti ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx.le

/-- Zero-field fourth-order lower bound on
$F_{\mathrm{RS}}(q, \beta, 0) - F_{\mathrm{RS}}(0, \beta, 0)$ for all $q \ge 0$ and
$\beta \in \mathbb{R}$. -/
theorem rsFreeEnergy_sub_zero_ge {c : ℕ → ℝ}
    {q : ℝ} (hq : 0 ≤ q) (β : ℝ) :
    rsFreeEnergy c q β 0 - rsFreeEnergy c 0 β 0 ≥
      (1 / 2) * β ^ 2 * (q * xi0Deriv c q - xi0 c q) - (1 / 4) * β ^ 4 * (xi0Deriv c q) ^ 2 := by
  set s : ℝ := β * Real.sqrt (xi0Deriv c q)
  have hsSq : s ^ 2 = β ^ 2 * xi0Deriv c q := by
    dsimp only [s]; rw [mul_pow, Real.sq_sqrt (xi0Deriv_nonneg hq)]
  have hsPow4 : s ^ 4 = β ^ 4 * (xi0Deriv c q) ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (β ^ 2 * xi0Deriv c q) ^ 2 := by rw [hsSq]
      _ = β ^ 4 * (xi0Deriv c q) ^ 2 := by ring
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hint4 : Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 1) := by
    have h4 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_rpow
      (by norm_num) ENNReal.ofNat_ne_top
    refine h4.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Real.norm_eq_abs, id_eq]
    norm_num
    calc |z| ^ (4 : ℕ) = (|z| ^ 2) ^ 2 := by ring
      _ = (z ^ 2) ^ 2 := by rw [sq_abs]
      _ = z ^ 4 := by ring
  have hpt : ∀ z : ℝ,
      ((1 / 2) * s ^ 2) * z ^ 2 - ((1 / 12) * s ^ 4) * z ^ 4 ≤
        Real.log (Real.cosh (0 + s * z)) := fun z ↦ by
    rw [zero_add]
    have h1 := log_cosh_ge_half_sq_sub_twelfth_pow_four (s * z)
    linarith [show (1 / 2) * (s * z) ^ 2 - (1 / 12) * (s * z) ^ 4 =
      ((1 / 2) * s ^ 2) * z ^ 2 - ((1 / 12) * s ^ 4) * z ^ 4 by ring]
  have hintBound := integral_mono ((hint2.const_mul _).sub (hint4.const_mul _))
    (integrable_log_cosh_affine 0 s) hpt
  dsimp only [Pi.sub_apply] at hintBound
  rw [integral_sub (hint2.const_mul _) (hint4.const_mul _), integral_const_mul,
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal,
    show (∫ z, z ^ 4 ∂gaussianReal 0 1) = ∫ z, (z - 0) ^ 4 ∂gaussianReal 0 1 by simp,
    TauCeti.Probability.integral_sub_pow_four_gaussianReal] at hintBound
  simp only [NNReal.coe_one, zero_pow two_ne_zero, add_zero, mul_one, one_pow] at hintBound
  rw [ge_iff_le, rsFreeEnergy_def, rsFreeEnergy_zero_right, Real.cosh_zero, Real.log_one, zero_add]
  dsimp only [s] at hintBound
  rw [hsSq, hsPow4] at hintBound
  linarith

end FourthOrderBound

end Papers.arxiv_2602_04383
