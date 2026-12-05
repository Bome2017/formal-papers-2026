module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Greaves, "Extended One-Liners for the
   Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below One", arXiv:2604.11199
   (v1), https://arxiv.org/abs/2604.11199v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11199.ProposalCDF
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Real

/-!
# Conditional Mixture Density, Euler Reflection Formula, Derivative Identities, and Remark 3

This module formalizes the conditional density of $B$ given $P = p$, Euler's reflection formula for
the target $\mathrm{Beta}(a, 1 - a)$ density $g(b)$, the derivative $g'(b)$ and derivative-matching
cancellation identities, Remark 3, and the boundary products
$p g(p)$ and $(1 - p) g(p)$ from Section 2 (`algorithm.tex`, lines 118–204) of Dylan Greaves,
*Extended One-Liners for the Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below
One* (`arXiv:2604.11199v1`):

1. **Conditional mixture density $f_{B \mid P}(b \mid p)$ (`algorithm.tex`, lines 118–121)**:
   - Definition of `condMixturePDFReal a p b` and `condMixturePDF a p b`.
   - Conditional pushforward law `(uniformMeasure 0 1).map (condMixtureStep a p) =
     volume.withDensity (condMixturePDF a p)` for $0 < a < 1$ and $0 < p < 1$
     (`map_condMixtureStep_uniformMeasure`).
2. **Euler reflection formula, derivative $g'(b)$, and algebraic identities (`algorithm.tex`,
   lines 128–151)**:
   - Reflection formula for $g(b) = \mathrm{betaPDFReal}\;a\;(1 - a)\;b$ (Equation `(5)` /
     `\label{eq:beta-density}`, `betaPDFReal_one_sub_eq_Gamma`, `betaPDFReal_one_sub_eq_sin`).
   - Derivative formula $g'(b) = \left(\frac{a - 1}{b} + \frac{a}{1 - b}\right) g(b) =
     \frac{a + b - 1}{b(1 - b)} g(b)$ (Equation `(6)` / `\label{eq:beta-deriv}`,
     `hasDerivAt_betaPDFReal_one_sub`, `deriv_betaPDFReal_one_sub`).
   - Key cancellation identities $\frac{\alpha_a(p)}{p} f_P(p) = f_P(p) - (1 - p) g'(p)$ and
     $\frac{1 - \alpha_a(p)}{1 - p} f_P(p) = f_P(p) + p g'(p)$
     (`alphaWeight_div_mul_proposalPDFReal`, `one_sub_alphaWeight_div_mul_proposalPDFReal`).
3. **Remark 3 (`\label{eq:alpha-force}`, `algorithm.tex`, lines 185–204)**:
   - Uniqueness/forcing formula $\alpha(b) = b - \frac{b(1 - b) g'(b)}{f_P(b)}$
     (`alphaWeight_eq_of_leibniz`, `alphaWeight_eq_sub_deriv_div_proposalPDFReal`).
4. **Boundary products $p g(p)$ and $(1 - p) g(p)$ and $\epsilon \to 0^+$ limits (`algorithm.tex`,
   lines 164–175)**:
   - Explicit formulas
     $\epsilon g(\epsilon) = \frac{\sin(\pi a)}{\pi} (\frac{\epsilon}{1 - \epsilon})^a$ and
     $\epsilon g(1 - \epsilon) = \frac{\sin(\pi a)}{\pi} (\frac{\epsilon}{1 - \epsilon})^{1 - a}$,
     their $\epsilon \to 0^+$ limits (`tendsto_mul_betaPDFReal_nhdsWithin_zero`,
     `tendsto_eps_mul_betaPDFReal_one_sub_nhdsWithin_zero`), and derivatives
     (`hasDerivAt_mulBetaPDFReal`, `hasDerivAt_oneSubMulBetaPDFReal`).

## Source correspondence

- `algorithm.tex`:
  - Lines 118–151 (Equations `(5)`–`(6)`): `condMixturePDFReal`, `condMixturePDF`,
    `map_condMixtureStep_uniformMeasure`, `beta_one_sub_eq`, `beta_one_sub_eq_pi_div_sin`,
    `betaPDFReal_one_sub_eq_Gamma`, `betaPDFReal_one_sub_eq_sin`, `hasDerivAt_betaPDFReal_one_sub`,
    `deriv_betaPDFReal_one_sub`, `alphaWeight_div_mul_proposalPDFReal`,
    `one_sub_alphaWeight_div_mul_proposalPDFReal`.
  - Lines 164–175: `mulBetaPDFReal`, `oneSubMulBetaPDFReal`, `mul_betaPDFReal_eq_rpow_div`,
    `one_sub_mul_betaPDFReal_eq_rpow_div`, `eps_mul_betaPDFReal_one_sub`,
    `tendsto_mul_betaPDFReal_nhdsWithin_zero`,
    `tendsto_eps_mul_betaPDFReal_one_sub_nhdsWithin_zero`,
    `hasDerivAt_mulBetaPDFReal`, `hasDerivAt_oneSubMulBetaPDFReal`.
  - Lines 185–204 (Remark 3, Equation `(7)` / `\label{eq:alpha-force}`):
    `alphaWeight_eq_of_leibniz`, `alphaWeight_eq_sub_deriv_div_proposalPDFReal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11199

/-! ### 1. Conditional Density $f_{B \mid P}(b \mid p)$ and Conditional Law -/

/-- The conditional real density of $B$ given $P = p$ (`algorithm.tex`, line 120):
$$f_{B \mid P}(b \mid p) = \frac{\alpha_a(p)}{p} \mathbf{1}_{\{0 < b < p\}} +
  \frac{1 - \alpha_a(p)}{1 - p} \mathbf{1}_{\{p < b < 1\}}.$$ -/
def condMixturePDFReal (a p b : ℝ) : ℝ :=
  if 0 < b ∧ b < p then
    alphaWeight a p / p
  else if p < b ∧ b < 1 then
    (1 - alphaWeight a p) / (1 - p)
  else
    0

/-- Definitional expansion of `condMixturePDFReal a p b`. -/
theorem condMixturePDFReal_def (a p b : ℝ) :
    condMixturePDFReal a p b =
      if 0 < b ∧ b < p then
        alphaWeight a p / p
      else if p < b ∧ b < 1 then
        (1 - alphaWeight a p) / (1 - p)
      else
        0 :=
  rfl

/-- The `ℝ≥0∞`-valued conditional density $f_{B \mid P}(b \mid p)$. -/
def condMixturePDF (a p b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (condMixturePDFReal a p b)

/-- Definitional expansion of `condMixturePDF a p b`. -/
theorem condMixturePDF_def (a p b : ℝ) :
    condMixturePDF a p b = ENNReal.ofReal (condMixturePDFReal a p b) :=
  rfl

/-- Nonnegativity of `condMixturePDFReal a p b` for $0 < a < 1$ and $0 < p < 1$. -/
theorem condMixturePDFReal_nonneg {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (b : ℝ) :
    0 ≤ condMixturePDFReal a p b := by
  have hA := alphaWeight_mem_Ioo ha0 ha1 hp0 hp1
  have hA0 : 0 < alphaWeight a p := hA.1
  have h1A : 0 < 1 - alphaWeight a p := sub_pos.mpr hA.2
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  unfold condMixturePDFReal
  split_ifs <;> positivity

/-- Joint measurability of `condMixturePDFReal a`. -/
@[fun_prop]
theorem measurable_condMixturePDFReal_uncurry (a : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ condMixturePDFReal a z.1 z.2) := by
  unfold condMixturePDFReal
  have hs1 : MeasurableSet {z : ℝ × ℝ | (0 : ℝ) < z.2 ∧ z.2 < z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hs2 : MeasurableSet {z : ℝ × ℝ | z.1 < z.2 ∧ z.2 < (1 : ℝ)} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  refine Measurable.ite hs1 ?_ (Measurable.ite hs2 ?_ measurable_const)
  · exact ((measurable_alphaWeight a).comp measurable_fst).div measurable_fst
  · exact (measurable_const.sub ((measurable_alphaWeight a).comp measurable_fst)).div
      (measurable_const.sub measurable_fst)

/-- Measurability of `condMixturePDFReal a p` in $b$. -/
@[fun_prop]
theorem measurable_condMixturePDFReal (a p : ℝ) :
    Measurable (condMixturePDFReal a p) :=
  (measurable_condMixturePDFReal_uncurry a).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `condMixturePDF a`. -/
@[fun_prop]
theorem measurable_condMixturePDF_uncurry (a : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ condMixturePDF a z.1 z.2) :=
  (measurable_condMixturePDFReal_uncurry a).ennreal_ofReal

/-- Measurability of `condMixturePDF a p` in $b$. -/
@[fun_prop]
theorem measurable_condMixturePDF (a p : ℝ) :
    Measurable (condMixturePDF a p) :=
  (measurable_condMixturePDFReal a p).ennreal_ofReal

/-- Decomposition of `condMixturePDF a p` into the sum of two disjoint interval indicators. -/
theorem condMixturePDF_eq_add_indicator {a p : ℝ} (b : ℝ) :
    condMixturePDF a p b =
      (Ioo 0 p).indicator (fun _ ↦ ENNReal.ofReal (alphaWeight a p / p)) b +
        (Ioo p 1).indicator (fun _ ↦ ENNReal.ofReal ((1 - alphaWeight a p) / (1 - p))) b := by
  unfold condMixturePDF condMixturePDFReal
  by_cases h1 : 0 < b ∧ b < p
  · have h2 : b ∉ Ioo p 1 := fun h ↦ not_lt_of_ge h.1.le h1.2
    rw [ite_eq_left h1, indicator_of_mem h1, indicator_of_notMem h2, add_zero]
  · rw [ite_eq_right h1, indicator_of_notMem h1, zero_add]
    by_cases h2 : p < b ∧ b < 1
    · rw [ite_eq_left h2, indicator_of_mem h2]
    · rw [ite_eq_right h2, indicator_of_notMem h2, ENNReal.ofReal_zero]

/-- **Conditional law of $B$ given $P = p$ (`algorithm.tex`, lines 118–121)**:
For $0 < a < 1$ and $0 < p < 1$, pushing `uniformMeasure 0 1` forward by `condMixtureStep a p`
yields `volume.withDensity (condMixturePDF a p)`. -/
theorem map_condMixtureStep_uniformMeasure {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (uniformMeasure 0 1).map (condMixtureStep a p) =
      volume.withDensity (condMixturePDF a p) := by
  set A := alphaWeight a p
  have hA := alphaWeight_mem_Ioo ha0 ha1 hp0 hp1
  have hA0 : 0 < A := hA.1
  have hA1 : A < 1 := hA.2
  have h1A : 0 < 1 - A := sub_pos.mpr hA1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hunif : uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) A) +
      volume.restrict (Ioc A 1) := by
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      ← Ioc_union_Ioc_eq_Ioc hA0.le hA1.le,
      Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have hmap1 : (volume.restrict (Ioc 0 A)).map (condMixtureStep a p) =
      volume.withDensity ((Ioo 0 p).indicator fun _ ↦ ENNReal.ofReal (A / p)) := by
    have hcongr : (volume.restrict (Ioc 0 A)).map (condMixtureStep a p) =
        (volume.restrict (Ioc 0 A)).map (fun u : ℝ ↦ (p / A) * u) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact ite_eq_left hu.2
    have hpre : (fun u : ℝ ↦ (p / A) * u) ⁻¹' Ioc 0 p = Ioc 0 A := by
      ext u
      simp only [mem_preimage, mem_Ioc]
      have hdiv : 0 < p / A := div_pos hp0 hA0
      rw [mul_pos_iff_of_pos_left hdiv, ← le_div_iff₀' hdiv, div_div_eq_mul_div,
        mul_div_cancel_left₀ A hp0.ne']
    rw [hcongr, ← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      Real.map_volume_mul_left (div_pos hp0 hA0).ne', inv_div,
      abs_of_pos (div_pos hA0 hp0), Measure.restrict_smul,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      withDensity_indicator measurableSet_Ioo, withDensity_const]
  have hmap2 : (volume.restrict (Ioc A 1)).map (condMixtureStep a p) =
      volume.withDensity ((Ioo p 1).indicator fun _ ↦ ENNReal.ofReal ((1 - A) / (1 - p))) := by
    let c : ℝ := (1 - p) / (1 - A)
    let d : ℝ := p - c * A
    have hc : 0 < c := div_pos h1p h1A
    have hcongr : (volume.restrict (Ioc A 1)).map (condMixtureStep a p) =
        (volume.restrict (Ioc A 1)).map (fun u : ℝ ↦ c * u + d) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [condMixtureStep_def, ite_eq_right (not_le.mpr hu.1)]
      dsimp [A, c, d]
      ring
    have hpre : (fun u : ℝ ↦ c * u + d) ⁻¹' Ioc p 1 = Ioc A 1 := by
      ext u
      simp only [mem_preimage, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : c * A < c * u := by dsimp [d] at h1; linarith
        have h2' : c * u ≤ c * 1 := by
          have hcd : c * 1 + d = 1 := by
            dsimp [c, d]
            field_simp [h1A.ne']
            ring
          linarith
        exact ⟨lt_of_mul_lt_mul_left h1' hc.le, le_of_mul_le_mul_left h2' hc⟩
      · rintro ⟨h1, h2⟩
        have h1' : c * A < c * u := mul_lt_mul_of_pos_left h1 hc
        have h2' : c * u ≤ c * 1 := mul_le_mul_of_nonneg_left h2 hc.le
        have hcd : c * 1 + d = 1 := by
          dsimp [c, d]
          field_simp [h1A.ne']
          ring
        exact ⟨by dsimp [d]; linarith, by linarith⟩
    rw [hcongr, ← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      TauCeti.map_volume_mul_add hc.ne' d, inv_div,
      abs_of_pos (div_pos h1A h1p), Measure.restrict_smul,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      withDensity_indicator measurableSet_Ioo, withDensity_const]
  have hpdf : condMixturePDF a p =
      (Ioo 0 p).indicator (fun _ ↦ ENNReal.ofReal (A / p)) +
        (Ioo p 1).indicator (fun _ ↦ ENNReal.ofReal ((1 - A) / (1 - p))) := by
    ext b
    exact condMixturePDF_eq_add_indicator b
  rw [hunif, Measure.map_add _ _ (measurable_condMixtureStep_right a p), hmap1, hmap2,
    hpdf, withDensity_add_left (measurable_const.indicator measurableSet_Ioo)]

/-! ### 2. Euler Reflection Formula, Target Derivative $g'(b)$, and Cancellation Identities -/

/-- For $0 < a < 1$, $\mathrm{beta}\;a\;(1 - a) = \Gamma(a)\Gamma(1 - a) = \frac{\pi}{\sin(\pi a)}$.
-/
theorem beta_one_sub_eq {a : ℝ} :
    ProbabilityTheory.beta a (1 - a) = Real.Gamma a * Real.Gamma (1 - a) := by
  rw [ProbabilityTheory.beta, add_sub_cancel, Real.Gamma_one, div_one]

/-- Euler's reflection formula for `ProbabilityTheory.beta a (1 - a)`. -/
theorem beta_one_sub_eq_pi_div_sin (a : ℝ) :
    ProbabilityTheory.beta a (1 - a) = Real.pi / Real.sin (Real.pi * a) := by
  rw [beta_one_sub_eq, Real.Gamma_mul_Gamma_one_sub]

/-- First equality of Equation `(5)` (`\label{eq:beta-density}`, `algorithm.tex` line 130):
for $0 < b < 1$,
$g(b) = \frac{1}{\Gamma(a)\Gamma(1 - a)} b^{a - 1}(1 - b)^{-a}$. -/
theorem betaPDFReal_one_sub_eq_Gamma {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    betaPDFReal a (1 - a) b =
      (1 / (Real.Gamma a * Real.Gamma (1 - a))) * b ^ (a - 1) * (1 - b) ^ (-a) := by
  rw [betaPDFReal, ite_eq_left ⟨hb0, hb1⟩, beta_one_sub_eq, show 1 - a - 1 = -a by ring]

/-- Second equality of Equation `(5)` (`\label{eq:beta-density}`, `algorithm.tex` line 130):
by Euler's reflection formula, for $0 < b < 1$,
$g(b) = \frac{\sin(\pi a)}{\pi} b^{a - 1}(1 - b)^{-a}$. -/
theorem betaPDFReal_one_sub_eq_sin {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    betaPDFReal a (1 - a) b =
      (Real.sin (Real.pi * a) / Real.pi) * b ^ (a - 1) * (1 - b) ^ (-a) := by
  rw [betaPDFReal, ite_eq_left ⟨hb0, hb1⟩, beta_one_sub_eq_pi_div_sin, one_div_div,
    show 1 - a - 1 = -a by ring]

/-- For $0 < a < 1$, `betaPDFReal a (1 - a)` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_betaPDFReal_one_sub {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Integrable (betaPDFReal a (1 - a)) volume := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  refine ⟨(measurable_betaPDFReal a (1 - a)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (betaPDFReal_nonneg ha0 h1a))]
  change (∫⁻ x : ℝ, betaPDF a (1 - a) x) < ⊤
  rw [lintegral_betaPDF_eq_one ha0 h1a]
  exact ENNReal.one_lt_top

/-- For $0 < a < 1$, $\int_{\mathbb{R}} g(b) \, db = 1$. -/
@[simp]
theorem integral_betaPDFReal_one_sub_eq_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ b : ℝ, betaPDFReal a (1 - a) b) = 1 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (betaPDFReal_nonneg ha0 h1a))
    (measurable_betaPDFReal a (1 - a)).aestronglyMeasurable]
  change (∫⁻ b : ℝ, betaPDF a (1 - a) b).toReal = 1
  rw [lintegral_betaPDF_eq_one ha0 h1a, ENNReal.toReal_one]

/-- Interval integral form $\int_0^1 g(b) \, db = 1$ (`algorithm.tex`, lines 181–182). -/
@[simp]
theorem intervalIntegral_betaPDFReal_one_sub_zero_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∫ b in (0 : ℝ)..1, betaPDFReal a (1 - a) b) = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hcompl : ∀ b ∉ Ioo (0 : ℝ) 1, betaPDFReal a (1 - a) b = 0 := by
    intro b hb
    have hcond : ¬ (0 < b ∧ b < 1) := hb
    simp [betaPDFReal, ite_eq_right hcond]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact integral_betaPDFReal_one_sub_eq_one ha0 ha1

/-- **Derivative of the target $\mathrm{Beta}(a, 1 - a)$ density $g(b)$ (`algorithm.tex`,
Equation `(6)` / `\label{eq:beta-deriv}`, line 136)**:
For $0 < b < 1$,
$$g'(b) = \left(\frac{a - 1}{b} + \frac{a}{1 - b}\right) g(b)
        = \left(\frac{a + b - 1}{b(1 - b)}\right) g(b).$$ -/
theorem hasDerivAt_betaPDFReal_one_sub {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    HasDerivAt (betaPDFReal a (1 - a))
      (((a - 1) / b + a / (1 - b)) * betaPDFReal a (1 - a) b) b ∧
    ((a - 1) / b + a / (1 - b)) * betaPDFReal a (1 - a) b =
      ((a + b - 1) / (b * (1 - b))) * betaPDFReal a (1 - a) b := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hrat : ((a - 1) / b + a / (1 - b)) * betaPDFReal a (1 - a) b =
      ((a + b - 1) / (b * (1 - b))) * betaPDFReal a (1 - a) b := by
    congr 1
    field_simp [hb0.ne', h1b.ne']
    ring
  refine ⟨?_, hrat⟩
  let c : ℝ := Real.sin (Real.pi * a) / Real.pi
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (a - 1)) ((a - 1) * b ^ (a - 2)) b := by
    refine ((hasDerivAt_id b).rpow_const (p := a - 1) (Or.inl hb0.ne')).congr_deriv ?_
    simp only [id_eq]
    rw [show a - 1 - 1 = a - 2 by ring]
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-a)) (a * (1 - b) ^ (-a - 1)) b := by
    refine (((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).rpow_const
      (p := -a) (Or.inl h1b.ne')).congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    ring
  have hprod : HasDerivAt (fun t : ℝ ↦ c * (t ^ (a - 1) * (1 - t) ^ (-a)))
      (c * ((a - 1) * b ^ (a - 2) * (1 - b) ^ (-a) + b ^ (a - 1) * (a * (1 - b) ^ (-a - 1)))) b :=
    (hd1.mul hd2).const_mul c
  have hev : betaPDFReal a (1 - a) =ᶠ[𝓝 b]
      fun t : ℝ ↦ c * (t ^ (a - 1) * (1 - t) ^ (-a)) := by
    filter_upwards [Ioo_mem_nhds hb0 hb1] with t ht
    rw [betaPDFReal_one_sub_eq_sin ht.1 ht.2, mul_assoc]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [betaPDFReal_one_sub_eq_sin hb0 hb1]
  have hb_pow : b ^ (a - 2) = b ^ (a - 1) / b := by
    rw [show a - 2 = (a - 1) - 1 by ring, Real.rpow_sub_one hb0.ne', div_eq_mul_inv]
  have h1b_pow : (1 - b) ^ (-a - 1) = (1 - b) ^ (-a) / (1 - b) := by
    rw [Real.rpow_sub_one h1b.ne', div_eq_mul_inv]
  rw [hb_pow, h1b_pow]
  dsimp [c]
  ring

/-- Value of `deriv (betaPDFReal a (1 - a)) b` on $0 < b < 1$ (`algorithm.tex`, Equation `(6)`). -/
theorem deriv_betaPDFReal_one_sub {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    deriv (betaPDFReal a (1 - a)) b =
      ((a + b - 1) / (b * (1 - b))) * betaPDFReal a (1 - a) b := by
  obtain ⟨hd, heq⟩ := hasDerivAt_betaPDFReal_one_sub (a := a) hb0 hb1
  rw [hd.deriv, heq]

/-- Algebraic relation between `betaPDFReal a (1 - a) p` and `proposalPDFReal a p` on $(0, 1)$:
$g(p) = \kappa(a) \cdot \max(p, 1 - p) \cdot f_P(p)$. -/
theorem betaPDFReal_one_sub_eq_kappa_mul_proposalPDFReal {a p : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    betaPDFReal a (1 - a) p = kappa a * max p (1 - p) * proposalPDFReal a p := by
  have h1a : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hmax : max p (1 - p) ≠ 0 := (max_self_one_sub_pos hp0).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [betaPDFReal_one_sub_eq_sin hp0 hp1, proposalPDFReal_def, ite_eq_left ⟨hp0, hp1⟩, kappa_def]
  field_simp

/-- **First derivative-matching cancellation (`algorithm.tex`, line 145)**:
For $0 < a < 1$ and $0 < p < 1$,
$$\frac{\alpha_a(p)}{p} f_P(p) = f_P(p) - (1 - p) g'(p).$$ -/
theorem alphaWeight_div_mul_proposalPDFReal {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (alphaWeight a p / p) * proposalPDFReal a p =
      proposalPDFReal a p - (1 - p) * deriv (betaPDFReal a (1 - a)) p := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [deriv_betaPDFReal_one_sub hp0 hp1,
    betaPDFReal_one_sub_eq_kappa_mul_proposalPDFReal ha0 ha1 hp0 hp1, alphaWeight_def]
  field_simp [hp0.ne', h1p]
  ring

/-- **Second derivative-matching cancellation (`algorithm.tex`, line 149)**:
For $0 < a < 1$ and $0 < p < 1$,
$$\frac{1 - \alpha_a(p)}{1 - p} f_P(p) = f_P(p) + p g'(p).$$ -/
theorem one_sub_alphaWeight_div_mul_proposalPDFReal {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ((1 - alphaWeight a p) / (1 - p)) * proposalPDFReal a p =
      proposalPDFReal a p + p * deriv (betaPDFReal a (1 - a)) p := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [deriv_betaPDFReal_one_sub hp0 hp1,
    betaPDFReal_one_sub_eq_kappa_mul_proposalPDFReal ha0 ha1 hp0 hp1, alphaWeight_def]
  field_simp [hp0.ne', h1p]
  ring

/-! ### 3. Remark 3: Uniqueness / Forcing of the Mixture Weight -/

/-- **Remark 3 forcing identity (`algorithm.tex`, Equation `(7)` / `\label{eq:alpha-force}`,
lines 188–197)**:
For $0 < b < 1$ and $f_P(b) \ne 0$, the Leibniz derivative relation
$g'(b) = -\frac{\alpha}{b} f_P(b) + \frac{1 - \alpha}{1 - b} f_P(b)$ holds if and only if
$$\alpha = b - \frac{b(1 - b) g'(b)}{f_P(b)}.$$ -/
theorem alphaWeight_eq_of_leibniz {b α fP g' : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hfP : fP ≠ 0) :
    g' = -(α / b) * fP + ((1 - α) / (1 - b)) * fP ↔
      α = b - b * (1 - b) * g' / fP := by
  have h1b : 1 - b ≠ 0 := (sub_pos.mpr hb1).ne'
  constructor <;> intro h
  · rw [h]
    field_simp [hb0.ne', h1b, hfP]
    ring
  · rw [h]
    field_simp [hb0.ne', h1b, hfP]
    ring

/-- **Remark 3 substitution (`algorithm.tex`, lines 199–203)**:
For $0 < a < 1$ and $0 < b < 1$, substituting $f_P(b)$ and $g'(b)$ into
$b - \frac{b(1 - b) g'(b)}{f_P(b)}$ recovers $\alpha_a(b)$. -/
theorem alphaWeight_eq_sub_deriv_div_proposalPDFReal {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    b - b * (1 - b) * deriv (betaPDFReal a (1 - a)) b / proposalPDFReal a b =
      alphaWeight a b := by
  have hfP : proposalPDFReal a b ≠ 0 := (proposalPDFReal_pos ha0 ha1 hb0 hb1).ne'
  symm
  rw [← alphaWeight_eq_of_leibniz hb0 hb1 hfP]
  have h1 := alphaWeight_div_mul_proposalPDFReal ha0 ha1 hb0 hb1
  have h2 := one_sub_alphaWeight_div_mul_proposalPDFReal ha0 ha1 hb0 hb1
  linarith

/-! ### 4. Boundary Products $p g(p)$ and $(1 - p) g(p)$ and $\epsilon \to 0^+$ Limits -/

/-- The left boundary product $H_1(p) = p g(p)$, totalized to $0$ outside $(0, 1)$, matching
$\epsilon g(\epsilon) = \frac{\sin(\pi a)}{\pi} (\frac{\epsilon}{1 - \epsilon})^a$ on $(0, 1)$
(`algorithm.tex`, lines 164–168). -/
def mulBetaPDFReal (a p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if p < 1 then (Real.sin (Real.pi * a) / Real.pi) * (p / (1 - p)) ^ a
  else 0

/-- At $p = 0$, `mulBetaPDFReal a 0 = 0`. -/
@[simp]
theorem mulBetaPDFReal_zero (a : ℝ) :
    mulBetaPDFReal a 0 = 0 := by
  simp [mulBetaPDFReal]

/-- The right boundary product $H_2(p) = (1 - p) g(p)$, totalized to $0$ outside $(0, 1)$, matching
$\epsilon g(1 - \epsilon) = \frac{\sin(\pi a)}{\pi} (\frac{\epsilon}{1 - \epsilon})^{1 - a}$ on
$(0, 1)$ (`algorithm.tex`, lines 171–175). -/
def oneSubMulBetaPDFReal (a p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if p < 1 then (Real.sin (Real.pi * a) / Real.pi) * ((1 - p) / p) ^ (1 - a)
  else 0

/-- At $p = 1$, `oneSubMulBetaPDFReal a 1 = 0`. -/
@[simp]
theorem oneSubMulBetaPDFReal_one (a : ℝ) :
    oneSubMulBetaPDFReal a 1 = 0 := by
  unfold oneSubMulBetaPDFReal
  rw [ite_eq_right (by norm_num), ite_eq_right (not_lt.mpr le_rfl)]

/-- For $0 < p < 1$, $p g(p) = \frac{\sin(\pi a)}{\pi} (\frac{p}{1 - p})^a$
(`algorithm.tex`, line 168). -/
theorem mul_betaPDFReal_eq_rpow_div {a p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * betaPDFReal a (1 - a) p =
      (Real.sin (Real.pi * a) / Real.pi) * (p / (1 - p)) ^ a := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [betaPDFReal_one_sub_eq_sin hp0 hp1, Real.div_rpow hp0.le h1p.le,
    Real.rpow_neg h1p.le]
  have hp_pow : p * p ^ (a - 1) = p ^ a := by
    nth_rw 1 [← Real.rpow_one p]
    rw [← Real.rpow_add hp0, add_sub_cancel]
  calc p * (Real.sin (Real.pi * a) / Real.pi * p ^ (a - 1) * ((1 - p) ^ a)⁻¹)
      = (Real.sin (Real.pi * a) / Real.pi) * ((p * p ^ (a - 1)) / (1 - p) ^ a) := by ring
    _ = (Real.sin (Real.pi * a) / Real.pi) * (p ^ a / (1 - p) ^ a) := by rw [hp_pow]

/-- On $0 < p < 1$, `mulBetaPDFReal a p = p * betaPDFReal a (1 - a) p`. -/
theorem mulBetaPDFReal_of_mem_Ioo {a p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    mulBetaPDFReal a p = p * betaPDFReal a (1 - a) p := by
  unfold mulBetaPDFReal
  rw [ite_eq_right (not_le.mpr hp0), ite_eq_left hp1, mul_betaPDFReal_eq_rpow_div hp0 hp1]

/-- For $0 < p < 1$, $(1 - p) g(p) = \frac{\sin(\pi a)}{\pi} (\frac{1 - p}{p})^{1 - a}$
(`algorithm.tex`, line 175). -/
theorem one_sub_mul_betaPDFReal_eq_rpow_div {a p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * betaPDFReal a (1 - a) p =
      (Real.sin (Real.pi * a) / Real.pi) * ((1 - p) / p) ^ (1 - a) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [betaPDFReal_one_sub_eq_sin hp0 hp1, Real.div_rpow h1p.le hp0.le,
    show a - 1 = -(1 - a) by ring, Real.rpow_neg hp0.le]
  have h1p_pow : (1 - p) * (1 - p) ^ (-a) = (1 - p) ^ (1 - a) := by
    nth_rw 1 [← Real.rpow_one (1 - p)]
    rw [← Real.rpow_add h1p, ← sub_eq_add_neg]
  calc (1 - p) * (Real.sin (Real.pi * a) / Real.pi * (p ^ (1 - a))⁻¹ * (1 - p) ^ (-a))
      = (Real.sin (Real.pi * a) / Real.pi) * (((1 - p) * (1 - p) ^ (-a)) / p ^ (1 - a)) := by ring
    _ = (Real.sin (Real.pi * a) / Real.pi) * ((1 - p) ^ (1 - a) / p ^ (1 - a)) := by rw [h1p_pow]

/-- On $0 < p < 1$, `oneSubMulBetaPDFReal a p = (1 - p) * betaPDFReal a (1 - a) p`. -/
theorem oneSubMulBetaPDFReal_of_mem_Ioo {a p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    oneSubMulBetaPDFReal a p = (1 - p) * betaPDFReal a (1 - a) p := by
  unfold oneSubMulBetaPDFReal
  rw [ite_eq_right (not_le.mpr hp0), ite_eq_left hp1, one_sub_mul_betaPDFReal_eq_rpow_div hp0 hp1]

/-- For $0 < \epsilon < 1$, $\epsilon g(1 - \epsilon) =
\frac{\sin(\pi a)}{\pi} (\frac{\epsilon}{1 - \epsilon})^{1 - a}$ (`algorithm.tex`, line 175). -/
theorem eps_mul_betaPDFReal_one_sub {a ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε * betaPDFReal a (1 - a) (1 - ε) =
      (Real.sin (Real.pi * a) / Real.pi) * (ε / (1 - ε)) ^ (1 - a) := by
  have h := one_sub_mul_betaPDFReal_eq_rpow_div (a := a) (p := 1 - ε) (sub_pos.mpr hε1)
    (sub_lt_self 1 hε0)
  simpa [sub_sub_cancel] using h

/-- Continuity of `mulBetaPDFReal a` on $[0, b]$ for $0 < a$ and $b < 1$. -/
theorem continuousOn_mulBetaPDFReal {a b : ℝ} (ha0 : 0 < a) (hb1 : b < 1) :
    ContinuousOn (mulBetaPDFReal a) (Icc 0 b) := by
  have hcont : ContinuousOn
      (fun p : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * (p / (1 - p)) ^ a) (Icc 0 b) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr ha0.le))
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun p hp ↦ by linarith [hp.2])
  refine hcont.congr fun p hp ↦ ?_
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp [mulBetaPDFReal, Real.zero_rpow ha0.ne']
  · unfold mulBetaPDFReal
    rw [ite_eq_right (not_le.mpr hp0), ite_eq_left (lt_of_le_of_lt hp.2 hb1)]

/-- Continuity of `oneSubMulBetaPDFReal a` on $[b, 1]$ for $a < 1$ and $0 < b$. -/
theorem continuousOn_oneSubMulBetaPDFReal {a b : ℝ} (ha1 : a < 1) (hb0 : 0 < b) :
    ContinuousOn (oneSubMulBetaPDFReal a) (Icc b 1) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hcont : ContinuousOn
      (fun p : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * ((1 - p) / p) ^ (1 - a)) (Icc b 1) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr h1a.le))
    exact (continuousOn_const.sub continuousOn_id).div continuousOn_id
      (fun p hp ↦ by linarith [hp.1])
  refine hcont.congr fun p hp ↦ ?_
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · unfold oneSubMulBetaPDFReal
    dsimp only
    rw [ite_eq_right (by norm_num), ite_eq_right (not_lt.mpr le_rfl), sub_self, zero_div,
      Real.zero_rpow h1a.ne', mul_zero]
  · unfold oneSubMulBetaPDFReal
    rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le hb0 hp.1)), ite_eq_left hp1]

/-- **Left boundary limit (`algorithm.tex`, line 168)**:
For $0 < a$, $\lim_{\epsilon \to 0^+} \epsilon g(\epsilon) = 0$. -/
theorem tendsto_mul_betaPDFReal_nhdsWithin_zero {a : ℝ} (ha0 : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ε * betaPDFReal a (1 - a) ε) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * (ε / (1 - ε)) ^ a) 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.rpow_const ?_ (Or.inr ha0.le))
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have h0 : (Real.sin (Real.pi * a) / Real.pi) * ((0 : ℝ) / (1 - 0)) ^ a = 0 := by
    simp [Real.zero_rpow ha0.ne']
  have hlim : Tendsto (fun ε : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * (ε / (1 - ε)) ^ a)
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * (ε / (1 - ε)) ^ a)
        (𝓝[>] 0) (𝓝 ((Real.sin (Real.pi * a) / Real.pi) * ((0 : ℝ) / (1 - 0)) ^ a)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hε0 hε1
  exact (mul_betaPDFReal_eq_rpow_div hε0 hε1).symm

/-- **Right boundary limit (`algorithm.tex`, line 175)**:
For $a < 1$, $\lim_{\epsilon \to 0^+} \epsilon g(1 - \epsilon) = 0$. -/
theorem tendsto_eps_mul_betaPDFReal_one_sub_nhdsWithin_zero {a : ℝ} (ha1 : a < 1) :
    Tendsto (fun ε : ℝ ↦ ε * betaPDFReal a (1 - a) (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * (ε / (1 - ε)) ^ (1 - a)) 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.rpow_const ?_ (Or.inr h1a.le))
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have h0 : (Real.sin (Real.pi * a) / Real.pi) * ((0 : ℝ) / (1 - 0)) ^ (1 - a) = 0 := by
    simp [Real.zero_rpow h1a.ne']
  have hlim : Tendsto
      (fun ε : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * (ε / (1 - ε)) ^ (1 - a))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto
        (fun ε : ℝ ↦ (Real.sin (Real.pi * a) / Real.pi) * (ε / (1 - ε)) ^ (1 - a))
        (𝓝[>] 0) (𝓝 ((Real.sin (Real.pi * a) / Real.pi) * ((0 : ℝ) / (1 - 0)) ^ (1 - a))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ε hε0 hε1
  exact (eps_mul_betaPDFReal_one_sub hε0 hε1).symm

/-- Derivative of `mulBetaPDFReal a` on $(0, 1)$:
$(p g(p))' = g(p) + p g'(p)$. -/
theorem hasDerivAt_mulBetaPDFReal {a p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (mulBetaPDFReal a)
      (betaPDFReal a (1 - a) p + p * deriv (betaPDFReal a (1 - a)) p) p := by
  obtain ⟨hd, _⟩ := hasDerivAt_betaPDFReal_one_sub (a := a) hp0 hp1
  have hprod := (hasDerivAt_id p).mul hd
  rw [one_mul, id_eq, ← hd.deriv] at hprod
  have hev : mulBetaPDFReal a =ᶠ[𝓝 p] fun t : ℝ ↦ t * betaPDFReal a (1 - a) t := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with t ht
    exact mulBetaPDFReal_of_mem_Ioo ht.1 ht.2
  exact hprod.congr_of_eventuallyEq hev

/-- Derivative of `oneSubMulBetaPDFReal a` on $(0, 1)$:
$((1 - p) g(p))' = (1 - p) g'(p) - g(p)$. -/
theorem hasDerivAt_oneSubMulBetaPDFReal {a p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (oneSubMulBetaPDFReal a)
      ((1 - p) * deriv (betaPDFReal a (1 - a)) p - betaPDFReal a (1 - a) p) p := by
  obtain ⟨hd, _⟩ := hasDerivAt_betaPDFReal_one_sub (a := a) hp0 hp1
  have hprod := ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul hd
  have hev : oneSubMulBetaPDFReal a =ᶠ[𝓝 p] fun t : ℝ ↦ (1 - t) * betaPDFReal a (1 - a) t := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with t ht
    exact oneSubMulBetaPDFReal_of_mem_Ioo ht.1 ht.2
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← hd.deriv]
  simp only [Pi.sub_apply, id_eq]
  ring

end Papers.arxiv_2604_11199
