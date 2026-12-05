module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.Preliminaries

/-!
# Extended Logarithm, Extended Expectation, and E-Power (arXiv:2601.11347)

Formalizes the extended logarithm $\log : [0, \infty) \to [-\infty, \infty)$, extended expectation
$\mathbb{E}_Q[g]$ (returning $-\infty$ when $\mathbb{E}_Q[g^-] = \infty$), and e-power
$\mathbb{E}_Q[\log E]$ from Section 2 ("Preliminaries", `\label{sec:(RE)GRO(W)}`) of Sebastian
Arnold and Eugenio Clerico, *"Optimal e-values for testing the mean of a bounded random variable
against a composite alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- `erealLog`, `erealLog_def`, `erealLog_of_pos`, `erealLog_of_nonpos`, `erealLog_one`,
  `erealLog_zero`, `erealLog_mono`, `erealLog_mul`, `erealLog_div`, `erealLog_inv`,
  `measurable_erealLog`.
- `eExpectation`, `eExpectation_def`, `eExpectation_const`, `eExpectation_coe_of_integrable`,
  `eExpectation_diracIcc`, `eExpectation_mixProbMeas`, `eExpectation_twoPointIcc`,
  `eExpectation_mono_ae`, `eExpectation_mono`, `eExpectation_sub_coe`, `eExpectation_add_coe`.
- `ePower`, `ePower_def`, `ePower_one`, `ePower_diracIcc`, `ePower_mixProbMeas`,
  `ePower_twoPointIcc`, `ePower_mono`, `ePower_lt_top_of_bddAbove`,
  `ePower_le_log_integral_of_isEVariable`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 2 (`\label{sec:(RE)GRO(W)}`)**:
  `erealLog`, `eExpectation`, `ePower`, `ePower_le_log_integral_of_isEVariable`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Extended logarithm, extended expectation, and e-power -/

section ExtendedLogAndEPower

/-- Extended real logarithm `erealLog y = (Real.log y : EReal)` for `0 < y`, and `⊥` for
`y ≤ 0`. -/
noncomputable def erealLog (y : ℝ) : EReal :=
  if 0 < y then (Real.log y : EReal) else ⊥

/-- Definitional expansion of `erealLog`. -/
lemma erealLog_def (y : ℝ) :
    erealLog y = if 0 < y then (Real.log y : EReal) else ⊥ :=
  rfl

/-- Evaluation of `erealLog` at positive reals. -/
@[simp, grind =]
lemma erealLog_of_pos {y : ℝ} (hy : 0 < y) : erealLog y = (Real.log y : EReal) :=
  ite_eq_left hy

/-- Evaluation of `erealLog` at nonpositive reals. -/
@[simp, grind =]
lemma erealLog_of_nonpos {y : ℝ} (hy : y ≤ 0) : erealLog y = ⊥ :=
  ite_eq_right hy.not_gt

/-- `erealLog 1 = 0`. -/
@[grind =]
lemma erealLog_one : erealLog 1 = 0 := by
  simp

/-- `erealLog 0 = ⊥`. -/
@[grind =]
lemma erealLog_zero : erealLog 0 = ⊥ :=
  erealLog_of_nonpos le_rfl

/-- `erealLog` is monotone on `ℝ`. -/
theorem erealLog_mono : Monotone erealLog := by
  intro x y hxy
  by_cases hx : 0 < x
  · rw [erealLog_of_pos hx, erealLog_of_pos (hx.trans_le hxy), EReal.coe_le_coe_iff]
    exact Real.log_le_log hx hxy
  · rw [erealLog_of_nonpos (not_lt.mp hx)]
    exact bot_le

/-- `erealLog y` is always strictly less than `⊤`. -/
@[simp]
lemma erealLog_lt_top (y : ℝ) : erealLog y < ⊤ := by
  by_cases hy : 0 < y
  · simp [erealLog_of_pos hy]
  · simp [erealLog_of_nonpos (not_lt.mp hy)]

/-- `erealLog y` is never equal to `⊤`. -/
@[simp]
lemma erealLog_ne_top (y : ℝ) : erealLog y ≠ ⊤ :=
  (erealLog_lt_top y).ne

/-- Multiplicativity of `erealLog` for nonnegative real inputs. -/
theorem erealLog_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    erealLog (x * y) = erealLog x + erealLog y := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · rcases hy.eq_or_lt with rfl | hypos
    · simp
    · rw [erealLog_of_pos (mul_pos hxpos hypos), erealLog_of_pos hxpos, erealLog_of_pos hypos,
        ← EReal.coe_add, Real.log_mul hxpos.ne' hypos.ne']

/-- Quotient law for `erealLog` when the numerator is nonnegative and the denominator is
strictly positive. -/
theorem erealLog_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    erealLog (x / y) = erealLog x - erealLog y := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [erealLog_of_pos hy]
  · rw [erealLog_of_pos (div_pos hxpos hy), erealLog_of_pos hxpos, erealLog_of_pos hy,
      ← EReal.coe_sub, Real.log_div hxpos.ne' hy.ne']

/-- Reciprocal law `erealLog y⁻¹ = -erealLog y` for `0 < y`. -/
theorem erealLog_inv {y : ℝ} (hy : 0 < y) : erealLog y⁻¹ = -erealLog y := by
  rw [← one_div, erealLog_div zero_le_one hy, erealLog_one, zero_sub]

/-- `erealLog` is Borel measurable. -/
@[fun_prop]
theorem measurable_erealLog : Measurable erealLog :=
  Measurable.ite measurableSet_Ioi (measurable_coe_real_ereal.comp Real.measurable_log)
    measurable_const

/-- Extended expectation $\mathbb{E}_Q[g]$ of `g : Ω → EReal` under a probability measure `Q`,
defined as `∫⁻ g⁺ - ∫⁻ g⁻`, returning `⊥` whenever `∫⁻ g⁻ = ⊤`. -/
noncomputable def eExpectation {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    (g : Ω → EReal) : EReal :=
  let pos := ∫⁻ x, (g x).toENNReal ∂(Q : Measure Ω)
  let neg := ∫⁻ x, (-g x).toENNReal ∂(Q : Measure Ω)
  if neg = ⊤ then ⊥ else (pos : EReal) - (neg : EReal)

/-- Definitional expansion of `eExpectation`. -/
lemma eExpectation_def {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    (g : Ω → EReal) :
    eExpectation Q g =
      let pos := ∫⁻ x, (g x).toENNReal ∂(Q : Measure Ω)
      let neg := ∫⁻ x, (-g x).toENNReal ∂(Q : Measure Ω)
      if neg = ⊤ then ⊥ else (pos : EReal) - (neg : EReal) :=
  rfl

private lemma max_zero_sub_max_neg_zero (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total r 0 with h | h <;> simp [h]

private lemma ofReal_eq_ofReal_max (x : ℝ) :
    ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
  rcases le_total x 0 with h | h <;> simp [h]

/-- Extended expectation of a constant function `c : EReal` is `c`. -/
@[simp]
theorem eExpectation_const {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    (c : EReal) : eExpectation Q (fun _ ↦ c) = c := by
  rw [eExpectation_def]
  cases c using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    have hneg : (∫⁻ _ : Ω, (-(r : EReal)).toENNReal ∂(Q : Measure Ω)) ≠ ⊤ := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal, lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_ne_top
    rw [ite_eq_right hneg]
    simp only [lintegral_const, measure_univ, mul_one, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      EReal.coe_ennreal_ofReal]
    norm_cast
    exact max_zero_sub_max_neg_zero r

/-- For an integrable real function `f`, `eExpectation Q (fun x ↦ (f x : EReal))` coincides
with the Bochner integral `(∫ x, f x ∂Q : EReal)`. -/
theorem eExpectation_coe_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (Q : ProbabilityMeasure Ω) {f : Ω → ℝ} (hf : Integrable f (Q : Measure Ω)) :
    eExpectation Q (fun x ↦ (f x : EReal)) = ((∫ x, f x ∂(Q : Measure Ω) : ℝ) : EReal) := by
  rw [eExpectation_def]
  have hpos_ne : ∫⁻ x, ENNReal.ofReal (f x) ∂(Q : Measure Ω) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm f).trans_lt hf.2).ne
  have hneg_ne : ∫⁻ x, ENNReal.ofReal (-f x) ∂(Q : Measure Ω) ≠ ⊤ :=
    ((lintegral_ofReal_le_lintegral_eNorm (-f)).trans_lt hf.neg.2).ne
  have hneg : (∫⁻ x, (-(f x : EReal)).toENNReal ∂(Q : Measure Ω)) ≠ ⊤ := by
    simpa [← EReal.coe_neg, EReal.real_coe_toENNReal] using hneg_ne
  rw [ite_eq_right hneg]
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [← EReal.coe_ennreal_toReal hpos_ne, ← EReal.coe_ennreal_toReal hneg_ne]
  norm_cast
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm

/-- Extended expectation under a Dirac measure evaluates `g` at the point mass. -/
@[simp, grind =]
theorem eExpectation_diracIcc {a b : ℝ} (x : Set.Icc a b) (g : Set.Icc a b → EReal) :
    eExpectation (diracIcc x) g = g x := by
  rw [eExpectation_def, toMeasure_diracIcc, lintegral_dirac, lintegral_dirac]
  cases g x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    have hneg : (-(r : EReal)).toENNReal ≠ ⊤ := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
      exact ENNReal.ofReal_ne_top
    rw [ite_eq_right hneg]
    simp only [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.coe_ennreal_ofReal]
    norm_cast
    exact max_zero_sub_max_neg_zero r

private lemma coe_ennreal_sub_ne_bot {a b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (a : EReal) - (b : EReal) ≠ ⊥ := by
  rw [sub_eq_add_neg]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ennreal_ne_bot _, by simp [hb]⟩

private lemma eReal_coe_mul_add_coe_mul_eq {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (pP nP pQ nQ : ℝ≥0∞) :
    (let p := ENNReal.ofReal w * pP + ENNReal.ofReal (1 - w) * pQ
     let n := ENNReal.ofReal w * nP + ENNReal.ofReal (1 - w) * nQ
     if n = ⊤ then ⊥ else (p : EReal) - (n : EReal)) =
      (w : EReal) * (if nP = ⊤ then ⊥ else (pP : EReal) - (nP : EReal)) +
        ((1 - w : ℝ) : EReal) * (if nQ = ⊤ then ⊥ else (pQ : EReal) - (nQ : EReal)) := by
  rcases hw.1.eq_or_lt with rfl | hw0
  · simp
  rcases hw.2.eq_or_lt with rfl | hw1
  · simp
  have hw_pos : 0 < ENNReal.ofReal w := ENNReal.ofReal_pos.mpr hw0
  have h1w_pos : 0 < ENNReal.ofReal (1 - w) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hw1)
  have hwE : (0 : EReal) < (w : EReal) := EReal.coe_pos.mpr hw0
  have h1wE : (0 : EReal) < ((1 - w : ℝ) : EReal) := EReal.coe_pos.mpr (sub_pos.mpr hw1)
  by_cases hnP : nP = ⊤
  · subst hnP
    have hntop : ENNReal.ofReal w * ⊤ + ENNReal.ofReal (1 - w) * nQ = ⊤ := by simp [hw_pos.ne']
    rw [ite_eq_left hntop, ite_eq_left rfl, EReal.coe_mul_bot_of_pos hw0, EReal.bot_add]
  by_cases hnQ : nQ = ⊤
  · subst hnQ
    have hntop : ENNReal.ofReal w * nP + ENNReal.ofReal (1 - w) * ⊤ = ⊤ := by simp [h1w_pos.ne']
    rw [ite_eq_left hntop, ite_eq_left rfl, EReal.coe_mul_bot_of_pos (sub_pos.mpr hw1),
      EReal.add_bot]
  have hntop : ENNReal.ofReal w * nP + ENNReal.ofReal (1 - w) * nQ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnP,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnQ⟩
  rw [ite_eq_right hntop, ite_eq_right hnP, ite_eq_right hnQ]
  by_cases hpP : pP = ⊤
  · subst hpP
    have hptop : ENNReal.ofReal w * ⊤ + ENNReal.ofReal (1 - w) * pQ = ⊤ := by
      simp [hw_pos.ne']
    rw [hptop, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hntop),
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hnP),
      EReal.coe_mul_top_of_pos hw0]
    have hq_ne_bot : ((1 - w : ℝ) : EReal) * ((pQ : EReal) - (nQ : EReal)) ≠ ⊥ := by
      intro hbot
      rw [EReal.mul_eq_bot] at hbot
      rcases hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact EReal.coe_ne_bot _ h1
      · exact coe_ennreal_sub_ne_bot hnQ h2
      · exact EReal.coe_ne_top _ h1
      · exact h1wE.not_gt h1
    exact (EReal.top_add_of_ne_bot hq_ne_bot).symm
  by_cases hpQ : pQ = ⊤
  · subst hpQ
    have hptop : ENNReal.ofReal w * pP + ENNReal.ofReal (1 - w) * ⊤ = ⊤ := by
      simp [h1w_pos.ne']
    rw [hptop, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hntop),
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hnQ),
      EReal.coe_mul_top_of_pos (sub_pos.mpr hw1)]
    have hp_ne_bot : (w : EReal) * ((pP : EReal) - (nP : EReal)) ≠ ⊥ := by
      intro hbot
      rw [EReal.mul_eq_bot] at hbot
      rcases hbot with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact EReal.coe_ne_bot _ h1
      · exact coe_ennreal_sub_ne_bot hnP h2
      · exact EReal.coe_ne_top _ h1
      · exact hwE.not_gt h1
    exact (EReal.add_top_of_ne_bot hp_ne_bot).symm
  have hptop : ENNReal.ofReal w * pP + ENNReal.ofReal (1 - w) * pQ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpP,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpQ⟩
  have hpP_fin : ENNReal.ofReal w * pP ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpP
  have hpQ_fin : ENNReal.ofReal (1 - w) * pQ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpQ
  have hnP_fin : ENNReal.ofReal w * nP ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnP
  have hnQ_fin : ENNReal.ofReal (1 - w) * nQ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnQ
  rw [← EReal.coe_ennreal_toReal hptop, ← EReal.coe_ennreal_toReal hntop,
    ← EReal.coe_ennreal_toReal hpP, ← EReal.coe_ennreal_toReal hnP,
    ← EReal.coe_ennreal_toReal hpQ, ← EReal.coe_ennreal_toReal hnQ]
  norm_cast
  rw [ENNReal.toReal_add hpP_fin hpQ_fin, ENNReal.toReal_add hnP_fin hnQ_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw0.le, ENNReal.toReal_ofReal (sub_pos.mpr hw1).le]
  ring

/-- Linearity of `eExpectation` under convex combinations `mixProbMeas`. -/
theorem eExpectation_mixProbMeas {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure Ω) (g : Ω → EReal) :
    eExpectation (mixProbMeas w hw P Q) g =
      (w : EReal) * eExpectation P g + ((1 - w : ℝ) : EReal) * eExpectation Q g := by
  simp only [eExpectation_def, lintegral_mixProbMeas]
  exact eReal_coe_mul_add_coe_mul_eq hw _ _ _ _

/-- Evaluation of `eExpectation` under a two-point measure `twoPointIcc w hw x y`. -/
theorem eExpectation_twoPointIcc {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) (g : Set.Icc a b → EReal) :
    eExpectation (twoPointIcc w hw x y) g =
      (w : EReal) * g x + ((1 - w : ℝ) : EReal) * g y := by
  rw [twoPointIcc_def, eExpectation_mixProbMeas, eExpectation_diracIcc, eExpectation_diracIcc]

/-- Monotonicity of `eExpectation` under `Q`-almost everywhere inequalities. -/
theorem eExpectation_mono_ae {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    {g₁ g₂ : Ω → EReal} (h : ∀ᵐ x ∂(Q : Measure Ω), g₁ x ≤ g₂ x) :
    eExpectation Q g₁ ≤ eExpectation Q g₂ := by
  rw [eExpectation_def, eExpectation_def]
  set p₁ := ∫⁻ x, (g₁ x).toENNReal ∂(Q : Measure Ω)
  set n₁ := ∫⁻ x, (-g₁ x).toENNReal ∂(Q : Measure Ω)
  set p₂ := ∫⁻ x, (g₂ x).toENNReal ∂(Q : Measure Ω)
  set n₂ := ∫⁻ x, (-g₂ x).toENNReal ∂(Q : Measure Ω)
  by_cases hn₁ : n₁ = ⊤
  · simp [hn₁]
  have hp : p₁ ≤ p₂ := lintegral_mono_ae (h.mono fun x hx ↦ EReal.toENNReal_le_toENNReal hx)
  have hn : n₂ ≤ n₁ := lintegral_mono_ae
    (h.mono fun x hx ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx))
  have hn₂ : n₂ ≠ ⊤ := ne_top_of_le_ne_top hn₁ hn
  rw [ite_eq_right hn₁, ite_eq_right hn₂]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hp)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn)

/-- Monotonicity of `eExpectation` under pointwise inequalities. -/
theorem eExpectation_mono {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    {g₁ g₂ : Ω → EReal} (h : ∀ x, g₁ x ≤ g₂ x) :
    eExpectation Q g₁ ≤ eExpectation Q g₂ :=
  eExpectation_mono_ae Q (Eventually.of_forall h)

private lemma toENNReal_sub_coe_add_neg (y : EReal) (r : ℝ) :
    (y - (r : EReal)).toENNReal + (-y).toENNReal + ENNReal.ofReal r =
      y.toENNReal + (-(y - (r : EReal))).toENNReal + ENNReal.ofReal (-r) := by
  cases y using EReal.rec with
  | bot => simp
  | top => simp
  | coe t =>
    simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    have h1 : ENNReal.ofReal (t - r) + ENNReal.ofReal (-t) + ENNReal.ofReal r =
        ENNReal.ofReal (max (t - r) 0 + max (-t) 0 + max r 0) := by
      rw [ofReal_eq_ofReal_max (t - r), ofReal_eq_ofReal_max (-t), ofReal_eq_ofReal_max r,
        ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)]
    have h2 : ENNReal.ofReal t + ENNReal.ofReal (-(t - r)) + ENNReal.ofReal (-r) =
        ENNReal.ofReal (max t 0 + max (-(t - r)) 0 + max (-r) 0) := by
      rw [ofReal_eq_ofReal_max t, ofReal_eq_ofReal_max (-(t - r)), ofReal_eq_ofReal_max (-r),
        ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        ← ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)]
    rw [h1, h2]
    congr 1
    simp only [max_def]
    split_ifs <;> linarith

private lemma toENNReal_neg_sub_coe_le (y : EReal) (r : ℝ) :
    (-(y - (r : EReal))).toENNReal ≤ (-y).toENNReal + ENNReal.ofReal r := by
  cases y using EReal.rec with
  | bot => simp
  | top => simp
  | coe t =>
    simp only [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    calc
      ENNReal.ofReal (-(t - r)) ≤ ENNReal.ofReal (-t + r) := by
        apply ENNReal.ofReal_le_ofReal; linarith
      _ ≤ ENNReal.ofReal (-t) + ENNReal.ofReal r := ENNReal.ofReal_add_le

private lemma toENNReal_sub_coe_le (y : EReal) (r : ℝ) :
    (y - (r : EReal)).toENNReal ≤ y.toENNReal + ENNReal.ofReal (-r) := by
  cases y using EReal.rec with
  | bot => simp
  | top => simp
  | coe t =>
    simp only [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_add_le

/-- Subtracting a real constant commutes with `eExpectation` for measurable `g : Ω → EReal`. -/
theorem eExpectation_sub_coe {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    {g : Ω → EReal} (hg : Measurable g) (r : ℝ) :
    eExpectation Q (fun x ↦ g x - (r : EReal)) = eExpectation Q g - (r : EReal) := by
  rw [eExpectation_def, eExpectation_def]
  set p := ∫⁻ x, (g x).toENNReal ∂(Q : Measure Ω)
  set n := ∫⁻ x, (-g x).toENNReal ∂(Q : Measure Ω)
  set p' := ∫⁻ x, (g x - (r : EReal)).toENNReal ∂(Q : Measure Ω)
  set n' := ∫⁻ x, (-(g x - (r : EReal))).toENNReal ∂(Q : Measure Ω)
  have hm_sub : Measurable fun x ↦ g x - (r : EReal) := by
    simp_rw [sub_eq_add_neg]
    exact hg.add measurable_const
  have hm_p : Measurable fun x ↦ (g x).toENNReal := measurable_ereal_toENNReal.comp hg
  have hm_p' : Measurable fun x ↦ (g x - (r : EReal)).toENNReal :=
    measurable_ereal_toENNReal.comp hm_sub
  have hgx_eq : ∀ x, g x = (g x - (r : EReal)) - ((-r : ℝ) : EReal) := fun x ↦ by
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg, EReal.sub_add_cancel]
  have hn_le : n ≤ n' + ENNReal.ofReal (-r) := by
    calc
      n ≤ ∫⁻ x, ((-(g x - (r : EReal))).toENNReal + ENNReal.ofReal (-r)) ∂(Q : Measure Ω) :=
        lintegral_mono fun x ↦ by
          conv_lhs => rw [hgx_eq x]
          exact toENNReal_neg_sub_coe_le (g x - (r : EReal)) (-r)
      _ = n' + ENNReal.ofReal (-r) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hn'_le : n' ≤ n + ENNReal.ofReal r := by
    calc
      n' ≤ ∫⁻ x, ((-g x).toENNReal + ENNReal.ofReal r) ∂(Q : Measure Ω) :=
        lintegral_mono fun x ↦ toENNReal_neg_sub_coe_le (g x) r
      _ = n + ENNReal.ofReal r := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  by_cases hn : n = ⊤
  · have hn' : n' = ⊤ := by
      by_contra hne
      have htop : n < ⊤ :=
        hn_le.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hne, ENNReal.ofReal_lt_top⟩)
      exact htop.ne hn
    simp [hn, hn']
  have hn' : n' ≠ ⊤ := fun htop ↦
    (hn'_le.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hn, ENNReal.ofReal_lt_top⟩)).ne htop
  rw [ite_eq_right hn', ite_eq_right hn]
  have hp_le : p ≤ p' + ENNReal.ofReal r := by
    calc
      p ≤ ∫⁻ x, ((g x - (r : EReal)).toENNReal + ENNReal.ofReal r) ∂(Q : Measure Ω) :=
        lintegral_mono fun x ↦ by
          conv_lhs => rw [hgx_eq x]
          simpa using toENNReal_sub_coe_le (g x - (r : EReal)) (-r)
      _ = p' + ENNReal.ofReal r := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hp'_le : p' ≤ p + ENNReal.ofReal (-r) := by
    calc
      p' ≤ ∫⁻ x, ((g x).toENNReal + ENNReal.ofReal (-r)) ∂(Q : Measure Ω) :=
        lintegral_mono fun x ↦ toENNReal_sub_coe_le (g x) r
      _ = p + ENNReal.ofReal (-r) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  by_cases hp : p = ⊤
  · have hp' : p' = ⊤ := by
      by_contra hne
      have htop : p < ⊤ :=
        hp_le.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hne, ENNReal.ofReal_lt_top⟩)
      exact htop.ne hp
    rw [hp, hp', EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hn'),
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hn),
      EReal.top_sub (EReal.coe_ne_top _)]
  have hp' : p' ≠ ⊤ := fun htop ↦
    (hp'_le.trans_lt (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hp, ENNReal.ofReal_lt_top⟩)).ne htop
  have hsum : p' + n + ENNReal.ofReal r = p + n' + ENNReal.ofReal (-r) := by
    calc
      p' + n + ENNReal.ofReal r =
          ∫⁻ x, ((g x - (r : EReal)).toENNReal + (-g x).toENNReal + ENNReal.ofReal r)
            ∂(Q : Measure Ω) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hm_p',
          lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ x, ((g x).toENNReal + (-(g x - (r : EReal))).toENNReal + ENNReal.ofReal (-r))
            ∂(Q : Measure Ω) :=
        lintegral_congr fun x ↦ toENNReal_sub_coe_add_neg (g x) r
      _ = p + n' + ENNReal.ofReal (-r) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left hm_p,
          lintegral_const, measure_univ, mul_one]
  have hreal := congrArg ENNReal.toReal hsum
  simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hp', hn⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hp, hn'⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hp' hn, ENNReal.toReal_add hp hn'] at hreal
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at hreal
  have hr_eq : max r 0 - max (-r) 0 = r := max_zero_sub_max_neg_zero r
  rw [← EReal.coe_ennreal_toReal hp', ← EReal.coe_ennreal_toReal hn',
    ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn]
  norm_cast
  linarith

/-- Adding a real constant commutes with `eExpectation` for measurable `g : Ω → EReal`. -/
theorem eExpectation_add_coe {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    {g : Ω → EReal} (hg : Measurable g) (r : ℝ) :
    eExpectation Q (fun x ↦ g x + (r : EReal)) = eExpectation Q g + (r : EReal) := by
  have h : (fun x ↦ g x + (r : EReal)) = fun x ↦ g x - ((-r : ℝ) : EReal) := by
    ext x
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
  rw [h, eExpectation_sub_coe Q hg (-r), EReal.coe_neg, sub_eq_add_neg, neg_neg]

/-- The e-power $\mathbb{E}_Q[\log E]$ of a real function `E : Ω → ℝ` under `Q`, defined as
`eExpectation Q (fun x ↦ erealLog (E x))`. -/
noncomputable def ePower {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    (E : Ω → ℝ) : EReal :=
  eExpectation Q (fun x ↦ erealLog (E x))

/-- Definitional expansion of `ePower`. -/
lemma ePower_def {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) (E : Ω → ℝ) :
    ePower Q E = eExpectation Q (fun x ↦ erealLog (E x)) :=
  rfl

/-- The constant e-variable `1` has zero e-power under every probability measure. -/
@[simp, grind =]
theorem ePower_one {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω) :
    ePower Q 1 = 0 := by
  rw [ePower_def]
  change eExpectation Q (fun _ ↦ erealLog 1) = 0
  rw [erealLog_one, eExpectation_const]

/-- E-power under a Dirac measure evaluates `erealLog (E x)`. -/
@[simp, grind =]
theorem ePower_diracIcc {a b : ℝ} (x : Set.Icc a b) (E : Set.Icc a b → ℝ) :
    ePower (diracIcc x) E = erealLog (E x) := by
  rw [ePower_def, eExpectation_diracIcc]

/-- Affinity of `ePower` under convex combinations `mixProbMeas`. -/
theorem ePower_mixProbMeas {Ω : Type*} [MeasurableSpace Ω] {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (P Q : ProbabilityMeasure Ω) (E : Ω → ℝ) :
    ePower (mixProbMeas w hw P Q) E =
      (w : EReal) * ePower P E + ((1 - w : ℝ) : EReal) * ePower Q E :=
  eExpectation_mixProbMeas hw P Q (fun x ↦ erealLog (E x))

/-- Evaluation of `ePower` under a two-point measure `twoPointIcc w hw x y`. -/
theorem ePower_twoPointIcc {a b : ℝ} {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (x y : Set.Icc a b) (E : Set.Icc a b → ℝ) :
    ePower (twoPointIcc w hw x y) E =
      (w : EReal) * erealLog (E x) + ((1 - w : ℝ) : EReal) * erealLog (E y) :=
  eExpectation_twoPointIcc hw x y (fun z ↦ erealLog (E z))

/-- E-power is monotone under pointwise inequalities. -/
theorem ePower_mono {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    {E₁ E₂ : Ω → ℝ} (hle : ∀ x, E₁ x ≤ E₂ x) :
    ePower Q E₁ ≤ ePower Q E₂ :=
  eExpectation_mono Q fun x ↦ erealLog_mono (hle x)

/-- E-power of any bounded-above real function is strictly less than `⊤`. -/
theorem ePower_lt_top_of_bddAbove {Ω : Type*} [MeasurableSpace Ω] (Q : ProbabilityMeasure Ω)
    {E : Ω → ℝ} (hE : BddAbove (Set.range E)) :
    ePower Q E < ⊤ := by
  obtain ⟨C, hC⟩ := hE
  calc
    ePower Q E ≤ eExpectation Q (fun _ ↦ erealLog C) :=
      eExpectation_mono Q fun x ↦ erealLog_mono (hC ⟨x, rfl⟩)
    _ = erealLog C := eExpectation_const Q (erealLog C)
    _ < ⊤ := erealLog_lt_top C

/-- **Jensen's bound for e-power of an e-variable**: for any e-variable `E` under `Q`,
`ePower Q E ≤ erealLog (∫ x, E x ∂(Q : Measure Ω))`. -/
theorem ePower_le_log_integral_of_isEVariable {Ω : Type*} [MeasurableSpace Ω]
    (Q : ProbabilityMeasure Ω) {E : Ω → ℝ} (hE : IsEVariable E (Q : Measure Ω)) :
    ePower Q E ≤ erealLog (∫ x, E x ∂(Q : Measure Ω)) := by
  set μ : ℝ := ∫ x, E x ∂(Q : Measure Ω)
  have hμ_nn : 0 ≤ μ := hE.integral_nonneg
  rcases hμ_nn.eq_or_lt with hμ0 | hμpos
  · have hae0 : E =ᵐ[(Q : Measure Ω)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hE.ae_nonneg hE.integrable).mp hμ0.symm
    have hneg_top : ∫⁻ x, (-erealLog (E x)).toENNReal ∂(Q : Measure Ω) = ⊤ := by
      have hcongr : (fun x ↦ (-erealLog (E x)).toENNReal) =ᵐ[(Q : Measure Ω)] fun _ ↦ ⊤ :=
        hae0.mono fun x hx ↦ by simp [hx]
      rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
    rw [ePower_def, eExpectation_def, ite_eq_left hneg_top, ← hμ0, erealLog_zero]
  · have hlin_int : Integrable (fun x ↦ Real.log μ + E x / μ - 1) (Q : Measure Ω) :=
      ((integrable_const (Real.log μ)).add (hE.integrable.div_const μ)).sub (integrable_const 1)
    have hpt : ∀ x, erealLog (E x) ≤ ((Real.log μ + E x / μ - 1 : ℝ) : EReal) := fun x ↦ by
      by_cases hx : 0 < E x
      · rw [erealLog_of_pos hx, EReal.coe_le_coe_iff]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hx hμpos)
        rw [Real.log_div hx.ne' hμpos.ne'] at hlog
        linarith
      · rw [erealLog_of_nonpos (not_lt.mp hx)]
        exact bot_le
    calc
      ePower Q E ≤ eExpectation Q (fun x ↦ ((Real.log μ + E x / μ - 1 : ℝ) : EReal)) :=
        eExpectation_mono Q hpt
      _ = ((∫ x, (Real.log μ + E x / μ - 1) ∂(Q : Measure Ω) : ℝ) : EReal) :=
        eExpectation_coe_of_integrable Q hlin_int
      _ = erealLog μ := by
        rw [erealLog_of_pos hμpos]
        congr 1
        have hadd_int : Integrable (fun x ↦ Real.log μ + E x / μ) (Q : Measure Ω) :=
          (integrable_const (Real.log μ)).add (hE.integrable.div_const μ)
        have hne : (∫ x, E x ∂(Q : Measure Ω)) ≠ 0 := hμpos.ne'
        rw [integral_sub hadd_int (integrable_const 1),
          integral_add (f := fun _ ↦ Real.log μ) (g := fun x ↦ E x / μ)
            (integrable_const (Real.log μ)) (hE.integrable.div_const μ),
          integral_div, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
          probReal_univ, one_mul, one_mul, show μ = ∫ x, E x ∂(Q : Measure Ω) from rfl,
          div_eq_mul_inv, mul_inv_cancel₀ hne]
        ring

end ExtendedLogAndEPower


end Papers.arxiv_2601_11347
