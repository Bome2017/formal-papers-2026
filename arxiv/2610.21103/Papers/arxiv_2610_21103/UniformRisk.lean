module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Papers.arxiv_2610_21103.HeavyTailMcDiarmid

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Uniform Risk Bounds for Unbounded Heavy-Tailed Losses

This module formalizes the uniform risk bound over countable classes of nonnegative, possibly
unbounded losses from Section 3.2.3 and Appendix A.4 of
`arXiv:2610.21103` under standard Lean axioms:

1. **Population risk, uniform $p$-th moment, and extended Rademacher complexity**:
   - `popRisk P ℓ h` for population risk $R(h) = \mathbb{E}[\ell_h(X_1)]$, paired with
     `ProbabilityTheory.empiricalExpectation x (ℓ h)` for empirical risk $\widehat{R}_n(h)$;
   - non-totalized `ℝ≥0∞`-valued uniform $p$-th moment `lossSupMomentENN P ℓ p` and its real
     projection `lossSupMoment P ℓ p`;
   - `EReal`-valued empirical Rademacher complexity `empiricalRademacherEReal ℓ x` (shown
     everywhere nonnegative on nonempty classes) and `ℝ≥0∞`-valued expected Rademacher complexity
     `populationRademacherENN n P ℓ`, bridged under finiteness to
     `ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ)`.
2. **Coordinate gap moment bound for the supremum risk excess**:
   for $T_n(x) = \sup_{h \in \mathcal{H}} (R(h) - \widehat{R}_n(h))$ (`supRiskExcess`), using a
   coordinate-free first-qualifying-index measurable selector $h_{k,\eta}(x_{-k})$ for the
   leave-one-out supremum $T_{n,k}(x)$ and conditional Minkowski's inequality, we prove
   `mcdiarmidVarianceENN (fun _ : Fin n ↦ P) (supRiskExcess P ℓ) p ≤
   ENNReal.ofReal (n ^ (1 - p) * lossSupMoment P ℓ p)`.
3. **Symmetrization and high-probability uniform risk bound**:
   monotone/dominated approximation along finite subclasses yields
   `∫ x, supRiskExcess P ℓ x ≤ 2 * populationRademacherComplexity (Fin n) P (Set.range ℓ)`, and
   combining with `probReal_sub_integral_le_confidence` gives the `1 - δ` uniform risk bound both
   on `Measure.pi` and for i.i.d. random variables `X : Fin n → Ω → 𝒳`, together with a joint
   non-vacuity witness on an infinite countable class of infinite-variance `paretoMeasure 1 2`
   losses at `p = 3 / 2`.

## Main declarations

* `Papers.arxiv_2610_21103.popRisk`, `Papers.arxiv_2610_21103.lossSupMomentENN`,
  `Papers.arxiv_2610_21103.lossSupMoment`
* `Papers.arxiv_2610_21103.empiricalRademacherEReal`,
  `Papers.arxiv_2610_21103.empiricalRademacherEReal_nonneg`,
  `Papers.arxiv_2610_21103.populationRademacherENN`,
  `Papers.arxiv_2610_21103.integrable_and_toReal_populationRademacherENN`
* `Papers.arxiv_2610_21103.supRiskExcess`,
  `Papers.arxiv_2610_21103.mcdiarmidVarianceENN_supRiskExcess_le`,
  `Papers.arxiv_2610_21103.integral_supRiskExcess_le_two_mul_populationRademacherComplexity`
* `Papers.arxiv_2610_21103.uniform_risk_bound_confidence`,
  `Papers.arxiv_2610_21103.probReal_map_uniform_risk_bound_confidence`
* `Papers.arxiv_2610_21103.paretoScaleLoss`,
  `Papers.arxiv_2610_21103.paretoScaleLoss_uniform_risk_nonvacuity`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`):
  `\label{sec:empirical-processes}`,
  and `\label{eq:ep-uniform-risk}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Function
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_21103

/-! ### Population Risk and Non-Totalized Uniform $p$-th Moment -/

section RiskAndMoments

/-- Population risk $R(h) = \int \ell_h(z)\,dP(z)$ of hypothesis `h` under distribution `P`. -/
def popRisk {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (h : ℋ) : ℝ :=
  ∫ z, ℓ h z ∂P

/-- Unfolding lemma for `popRisk`. -/
theorem popRisk_def {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (h : ℋ) :
    popRisk P ℓ h = ∫ z, ℓ h z ∂P := by rfl

@[simp, grind =]
theorem popRisk_apply {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (h : ℋ) :
    popRisk P ℓ h = ∫ z, ℓ h z ∂P := by rfl

/-- Non-totalized uniform $p$-th moment $M_p = \sup_{h \in \mathcal{H}} \int^- \ell_h(z)^p\,dP(z)$
valued in `ℝ≥0∞`. -/
def lossSupMomentENN {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ h : ℋ, ∫⁻ z, ENNReal.ofReal (ℓ h z ^ p) ∂P

/-- Real projection `(lossSupMomentENN P ℓ p).toReal` of the uniform $p$-th moment. -/
def lossSupMoment {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (p : ℝ) : ℝ :=
  (lossSupMomentENN P ℓ p).toReal

/-- Unfolding lemma for `lossSupMomentENN`. -/
theorem lossSupMomentENN_def {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (p : ℝ) :
    lossSupMomentENN P ℓ p = ⨆ h : ℋ, ∫⁻ z, ENNReal.ofReal (ℓ h z ^ p) ∂P := by rfl

/-- Unfolding lemma for `lossSupMoment`. -/
theorem lossSupMoment_def {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (p : ℝ) :
    lossSupMoment P ℓ p = (lossSupMomentENN P ℓ p).toReal := by rfl

/-- Nonnegativity of `lossSupMoment`. -/
theorem lossSupMoment_nonneg {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (p : ℝ) :
    0 ≤ lossSupMoment P ℓ p :=
  ENNReal.toReal_nonneg

/-- Under `lossSupMomentENN P ℓ p < ⊤` (`0 < p`), every nonnegative measurable loss `ℓ h` satisfies
`eLpNorm (ℓ h) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p))`. -/
theorem eLpNorm_loss_le_of_lossSupMomentENN_lt_top
    {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {ℓ : ℋ → 𝒳 → ℝ}
    (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp : 0 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤) (h : ℋ) :
    eLpNorm (ℓ h) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p)) := by
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top (hℓ_meas h).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hlin : ∫⁻ z, ‖ℓ h z‖ₑ ^ p ∂P = ∫⁻ z, ENNReal.ofReal (ℓ h z ^ p) ∂P := by
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hℓ_nonneg h z),
      ENNReal.ofReal_rpow_of_nonneg (hℓ_nonneg h z) hp.le]
  rw [hlin, lossSupMoment_def,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_toReal hMp_lt.ne]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
  rw [lossSupMomentENN_def]
  exact le_iSup (fun h' : ℋ ↦ ∫⁻ z, ENNReal.ofReal (ℓ h' z ^ p) ∂P) h

/-- Under `lossSupMomentENN P ℓ p < ⊤` and `1 < p` on a probability space, every nonnegative
measurable loss `ℓ h` is `P`-integrable and satisfies
`0 ≤ popRisk P ℓ h ≤ lossSupMoment P ℓ p ^ (1 / p)`. -/
theorem integrable_and_popRisk_le_of_lossSupMomentENN_lt_top
    {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤) (h : ℋ) :
    Integrable (ℓ h) P ∧ 0 ≤ popRisk P ℓ h ∧ popRisk P ℓ h ≤ lossSupMoment P ℓ p ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hnorm_le := eLpNorm_loss_le_of_lossSupMomentENN_lt_top hℓ_meas hℓ_nonneg hp0 hMp_lt h
  have hmem : MemLp (ℓ h) (ENNReal.ofReal p) P :=
    lt_of_le_of_lt hnorm_le ENNReal.ofReal_lt_top
  have hint : Integrable (ℓ h) P := hmem.integrable (ENNReal.one_le_ofReal.mpr hp1.le)
  have hnn : 0 ≤ popRisk P ℓ h := by
    rw [popRisk_def]
    exact integral_nonneg (hℓ_nonneg h)
  refine ⟨hint, hnn, ?_⟩
  have hofR : ENNReal.ofReal (popRisk P ℓ h) ≤
      ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p)) := by
    calc
      ENNReal.ofReal (popRisk P ℓ h)
          = ‖∫ z, ℓ h z ∂P‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, ← popRisk_def, abs_of_nonneg hnn]
      _ ≤ ∫⁻ z, ‖ℓ h z‖ₑ ∂P := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (ℓ h) 1 P := (eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable).symm
      _ ≤ eLpNorm (ℓ h) (ENNReal.ofReal p) P :=
        eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp1.le)
      _ ≤ ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p)) := hnorm_le
  exact (ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_nonneg (lossSupMoment_nonneg P ℓ p) _)).mp hofR

end RiskAndMoments

/-! ### Non-Totalized Extended Rademacher Complexity and Bridge to `PaperLib` -/

section ExtendedRademacher

/-- `EReal`-valued empirical Rademacher complexity of an indexed loss class `ℓ : ℋ → 𝒳 → ℝ` on a
sample `x : Fin n → 𝒳`, avoiding `0`-totalization when the supremum over `ℋ` is `⊤`. -/
def empiricalRademacherEReal {n : ℕ} {𝒳 ℋ : Type*} (ℓ : ℋ → 𝒳 → ℝ) (x : Fin n → 𝒳) : EReal :=
  (((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ : ℝ) : EReal) *
    ∑ ε : Fin n → ℤˣ,
      ⨆ h : ℋ, (((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h (x k) : ℝ) : EReal)

/-- Unfolding lemma for `empiricalRademacherEReal`. -/
theorem empiricalRademacherEReal_def {n : ℕ} {𝒳 ℋ : Type*}
    (ℓ : ℋ → 𝒳 → ℝ) (x : Fin n → 𝒳) :
    empiricalRademacherEReal ℓ x =
      (((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ : ℝ) : EReal) *
        ∑ ε : Fin n → ℤˣ,
          ⨆ h : ℋ, (((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h (x k) : ℝ) : EReal) := by
  rfl

/-- Non-totalized `ℝ≥0∞`-valued expected Rademacher complexity $\mathfrak{R}_n(\mathcal{L})$ over
`Measure.pi (fun _ : Fin n ↦ P)`. -/
def populationRademacherENN (n : ℕ) {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → 𝒳, (empiricalRademacherEReal ℓ x).toENNReal ∂(Measure.pi fun _ : Fin n ↦ P)

/-- Unfolding lemma for `populationRademacherENN`. -/
theorem populationRademacherENN_def (n : ℕ) {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) :
    populationRademacherENN n P ℓ =
      ∫⁻ x : Fin n → 𝒳, (empiricalRademacherEReal ℓ x).toENNReal
        ∂(Measure.pi fun _ : Fin n ↦ P) := by rfl

private lemma ereal_sum_ne_bot_and_ne_top {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) :
    (∑ i ∈ s, f i ≠ ⊥) ∧ (∑ i ∈ s, f i ≠ ⊤ ↔ ∀ i ∈ s, f i ≠ ⊤) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_bot : f a ≠ ⊥ := hbot a (Finset.mem_insert_self a s)
    obtain ⟨hs_bot, hs_top⟩ := ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨ha_bot, hs_bot⟩, ?_⟩
    rw [EReal.add_ne_top_iff_ne_top₂ ha_bot hs_bot, hs_top, Finset.forall_mem_insert]

private lemma sum_coe_real_toEReal {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, ((g i : ℝ) : EReal) = (((∑ i ∈ s, g i : ℝ)) : EReal) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) g s).symm

/-- On any nonempty hypothesis index type `ℋ`, `empiricalRademacherEReal ℓ x` is nonnegative for
every sample `x : Fin n → 𝒳`. -/
theorem empiricalRademacherEReal_nonneg {n : ℕ} {𝒳 ℋ : Type*} [Nonempty ℋ]
    (ℓ : ℋ → 𝒳 → ℝ) (x : Fin n → 𝒳) :
    0 ≤ empiricalRademacherEReal ℓ x := by
  let h₀ : ℋ := Classical.arbitrary ℋ
  let u : (Fin n → ℤˣ) → ℝ :=
    fun ε ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h₀ (x k)
  have hu_sum : ∑ ε : Fin n → ℤˣ, u ε = 0 := by
    have hneg : (∑ ε : Fin n → ℤˣ, u ε) = -(∑ ε : Fin n → ℤˣ, u ε) := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun ε ↦ by
        simp [u, Finset.sum_neg_distrib, mul_neg]
    linarith
  have hsum_nn : (0 : EReal) ≤ ∑ ε : Fin n → ℤˣ,
      ⨆ h : ℋ, (((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h (x k) : ℝ) : EReal) := by
    calc
      (0 : EReal) = (((∑ ε : Fin n → ℤˣ, u ε : ℝ)) : EReal) := by rw [hu_sum, EReal.coe_zero]
      _ = ∑ ε : Fin n → ℤˣ, ((u ε : ℝ) : EReal) := (sum_coe_real_toEReal Finset.univ u).symm
      _ ≤ ∑ ε : Fin n → ℤˣ,
            ⨆ h : ℋ, (((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h (x k) : ℝ) : EReal) :=
        Finset.sum_le_sum fun ε _ ↦
          le_iSup (fun h : ℋ ↦
            (((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h (x k) : ℝ) : EReal)) h₀
  rw [empiricalRademacherEReal_def]
  exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) hsum_nn

/-- For countable `ℋ` and measurable losses `ℓ h`, `empiricalRademacherEReal ℓ` is measurable on
`Fin n → 𝒳`. -/
theorem measurable_empiricalRademacherEReal {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    [Countable ℋ] {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) :
    Measurable (empiricalRademacherEReal ℓ : (Fin n → 𝒳) → EReal) := by
  have hm_sum : Measurable (fun x : Fin n → 𝒳 ↦
      ∑ ε : Fin n → ℤˣ,
        ⨆ h : ℋ, (((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h (x k) : ℝ) : EReal)) := by
    refine Finset.measurable_sum Finset.univ fun ε _ ↦ Measurable.iSup fun h ↦ ?_
    exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul ((hℓ_meas h).comp (measurable_pi_apply k)))).coe_real_ereal
  exact measurable_const.mul hm_sum

private lemma empiricalRademacherComplexity_fin_eq {n : ℕ} {𝒳 : Type*}
    (ℱ : Set (𝒳 → ℝ)) (x : Fin n → 𝒳) :
    ProbabilityTheory.empiricalRademacherComplexity ℱ x =
      (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
        ∑ ε : Fin n → ℤˣ,
          sSup ((fun f : 𝒳 → ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * f (x k)) '' ℱ) := by
  have hdef := ProbabilityTheory.empiricalRademacherComplexity_def ℱ x
  dsimp only at hdef
  rw [hdef]
  have huniv : @Finset.univ (Fin n → ℤˣ)
      (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) (Classical.decEq (Fin n)) _ _) =
      @Finset.univ (Fin n → ℤˣ) Pi.instFintype := by
    ext ε
    simp
  change (@Finset.univ (Fin n → ℤˣ)
      (@Pi.instFintype (Fin n) (fun _ ↦ ℤˣ) (Classical.decEq (Fin n)) _ _)).expect (fun ε ↦
      sSup ((fun f : 𝒳 → ℝ ↦
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * f (x k)) '' ℱ)) = _
  rw [huniv, Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
  simp_rw [Fintype.card_fin]

/-- Pointwise bridge: whenever `(empiricalRademacherEReal ℓ x).toENNReal < ⊤` (`[Nonempty ℋ]`),
each Rademacher inner supremum over `Set.range ℓ` is `BddAbove`, the real empirical Rademacher
complexity `ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) x` is nonnegative, and
`(empiricalRademacherEReal ℓ x).toENNReal =
ENNReal.ofReal (ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) x)`. -/
theorem empiricalRademacherEReal_lt_top_bridge {n : ℕ} {𝒳 ℋ : Type*} [Nonempty ℋ]
    {ℓ : ℋ → 𝒳 → ℝ} {x : Fin n → 𝒳}
    (hlt : (empiricalRademacherEReal ℓ x).toENNReal < ⊤) :
    (∀ ε : Fin n → ℤˣ, BddAbove
      ((fun f : 𝒳 → ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * f (x k)) '' Set.range ℓ)) ∧
      0 ≤ ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) x ∧
      (empiricalRademacherEReal ℓ x).toENNReal =
        ENNReal.ofReal (ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) x) := by
  let h₀ : ℋ := Classical.arbitrary ℋ
  let g : (Fin n → ℤˣ) → ℋ → ℝ :=
    fun ε h ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * ℓ h (x k)
  let S : (Fin n → ℤˣ) → EReal := fun ε ↦ ⨆ h : ℋ, ((g ε h : ℝ) : EReal)
  have hS_ne_bot : ∀ ε : Fin n → ℤˣ, S ε ≠ ⊥ := fun ε hbot ↦ by
    have hle : ((g ε h₀ : ℝ) : EReal) ≤ S ε := le_iSup (fun h : ℋ ↦ ((g ε h : ℝ) : EReal)) h₀
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe _) hle
  obtain ⟨hsum_ne_bot, hsum_ne_top_iff⟩ :=
    ereal_sum_ne_bot_and_ne_top Finset.univ (f := S) (fun ε _ ↦ hS_ne_bot ε)
  have herad_ne_top : empiricalRademacherEReal ℓ x ≠ ⊤ := by
    intro htop
    rw [htop, EReal.toENNReal_top] at hlt
    exact lt_irrefl ⊤ hlt
  have hc_pos : (0 : ℝ) < (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum_ne_top : ∑ ε : Fin n → ℤˣ, S ε ≠ ⊤ := by
    intro htop
    apply herad_ne_top
    rw [empiricalRademacherEReal_def]
    change (((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ : ℝ) : EReal) * (∑ ε : Fin n → ℤˣ, S ε) = ⊤
    rw [htop, EReal.coe_mul_top_of_pos hc_pos]
  have hS_ne_top : ∀ ε : Fin n → ℤˣ, S ε ≠ ⊤ := fun ε ↦
    hsum_ne_top_iff.mp hsum_ne_top ε (Finset.mem_univ ε)
  have himg : ∀ ε : Fin n → ℤˣ,
      ((fun f : 𝒳 → ℝ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * f (x k)) '' Set.range ℓ) =
        Set.range (g ε) := fun ε ↦ by
    rw [← Set.range_comp]
    rfl
  have hbdd : ∀ ε : Fin n → ℤˣ, BddAbove (Set.range (g ε)) := fun ε ↦ by
    refine ⟨(S ε).toReal, ?_⟩
    rintro _ ⟨h, rfl⟩
    have hcoe : (((S ε).toReal : ℝ) : EReal) = S ε := EReal.coe_toReal (hS_ne_top ε) (hS_ne_bot ε)
    have hle : ((g ε h : ℝ) : EReal) ≤ S ε := le_iSup (fun h' : ℋ ↦ ((g ε h' : ℝ) : EReal)) h
    exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hle)
  have hsSup_eq : ∀ ε : Fin n → ℤˣ, ((sSup (Set.range (g ε)) : ℝ) : EReal) = S ε := fun ε ↦ by
    have hcoe : (((S ε).toReal : ℝ) : EReal) = S ε := EReal.coe_toReal (hS_ne_top ε) (hS_ne_bot ε)
    refine le_antisymm ?_ ?_
    · rw [← hcoe, EReal.coe_le_coe_iff]
      refine csSup_le (Set.range_nonempty (g ε)) ?_
      rintro _ ⟨h, rfl⟩
      have hle : ((g ε h : ℝ) : EReal) ≤ S ε := le_iSup (fun h' : ℋ ↦ ((g ε h' : ℝ) : EReal)) h
      exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hle)
    · exact iSup_le fun h ↦ EReal.coe_le_coe_iff.mpr (le_csSup (hbdd ε) ⟨h, rfl⟩)
  have herad_coe : empiricalRademacherEReal ℓ x =
      ((ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) x : ℝ) : EReal) := by
    rw [empiricalRademacherEReal_def, empiricalRademacherComplexity_fin_eq]
    change (((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ : ℝ) : EReal) * (∑ ε : Fin n → ℤˣ, S ε) = _
    simp_rw [himg, ← hsSup_eq]
    rw [sum_coe_real_toEReal, ← EReal.coe_mul]
  have hreal_nn : 0 ≤ ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) x :=
    EReal.coe_nonneg.mp (herad_coe ▸ empiricalRademacherEReal_nonneg ℓ x)
  refine ⟨fun ε ↦ by rw [himg]; exact hbdd ε, hreal_nn, ?_⟩
  rw [herad_coe, EReal.real_coe_toENNReal]

/-- **Bridge between `populationRademacherENN` and `PaperLib`'s
`ProbabilityTheory.populationRademacherComplexity`**: when `[Nonempty ℋ]`, `[Countable ℋ]`,
every `ℓ h` is measurable, and `populationRademacherENN n P ℓ < ⊤`, the real empirical Rademacher
complexity is integrable under `Measure.pi (fun _ : Fin n ↦ P)` and
`(populationRademacherENN n P ℓ).toReal =
ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ)`. -/
theorem integrable_and_toReal_populationRademacherENN
    {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h))
    (hRad_lt : populationRademacherENN n P ℓ < ⊤) :
    Integrable (ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ))
        (Measure.pi fun _ : Fin n ↦ P) ∧
      (populationRademacherENN n P ℓ).toReal =
        ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) := by
  let μ := Measure.pi fun _ : Fin n ↦ P
  have hcount_range : (Set.range ℓ).Countable := Set.countable_range ℓ
  have hm_range : ∀ f ∈ Set.range ℓ, Measurable f := by
    rintro _ ⟨h, rfl⟩
    exact hℓ_meas h
  have hm_erad : Measurable
      (ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) : (Fin n → 𝒳) → ℝ) :=
    ProbabilityTheory.measurable_empiricalRademacherComplexity hcount_range hm_range
  have hm_enn : Measurable (fun x : Fin n → 𝒳 ↦ (empiricalRademacherEReal ℓ x).toENNReal) :=
    (measurable_empiricalRademacherEReal hℓ_meas).ereal_toENNReal
  have hae_lt : ∀ᵐ x ∂μ, (empiricalRademacherEReal ℓ x).toENNReal < ⊤ :=
    ae_lt_top hm_enn hRad_lt.ne
  have hae_bridge := hae_lt.mono fun _ hx ↦ empiricalRademacherEReal_lt_top_bridge hx
  have hint : Integrable (ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ)) μ := by
    refine ⟨hm_erad.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae_enorm : (fun x : Fin n → 𝒳 ↦
        ‖ProbabilityTheory.empiricalRademacherComplexity (Set.range ℓ) x‖ₑ) =ᵐ[μ]
        fun x ↦ (empiricalRademacherEReal ℓ x).toENNReal := by
      filter_upwards [hae_bridge] with x ⟨_, hnn, heq⟩
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, heq]
    rw [lintegral_congr_ae hae_enorm]
    exact hRad_lt
  refine ⟨hint, ?_⟩
  rw [ProbabilityTheory.populationRademacherComplexity_def,
    integral_eq_lintegral_of_nonneg_ae (hae_bridge.mono fun _ hx ↦ hx.2.1)
      hm_erad.aestronglyMeasurable,
    populationRademacherENN_def]
  congr 1
  exact lintegral_congr_ae (hae_bridge.mono fun _ hx ↦ hx.2.2)

end ExtendedRademacher

/-! ### Supremum Risk Excess, McDiarmid Variance Bound, and Symmetrization -/

section UniformRiskProof

/-- One-sided supremum risk excess $T_n(x) = \sup_{h \in \mathcal{H}} (R(h) - \widehat{R}_n(h))$. -/
def supRiskExcess {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (x : Fin n → 𝒳) : ℝ :=
  ⨆ h : ℋ, (popRisk P ℓ h - ProbabilityTheory.empiricalExpectation x (ℓ h))

/-- Unfolding lemma for `supRiskExcess`. -/
theorem supRiskExcess_def {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (x : Fin n → 𝒳) :
    supRiskExcess P ℓ x =
      ⨆ h : ℋ, (popRisk P ℓ h - ProbabilityTheory.empiricalExpectation x (ℓ h)) := by rfl

private def leaveOneOutRiskExcess {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (k : Fin n) (x : Fin n → 𝒳) : ℝ :=
  ⨆ h : ℋ, (popRisk P ℓ h - (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, ℓ h (x j))

private lemma bddAbove_and_supRiskExcess_le
    {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤) (x : Fin n → 𝒳) :
    BddAbove (Set.range fun h : ℋ ↦
      popRisk P ℓ h - ProbabilityTheory.empiricalExpectation x (ℓ h)) ∧
      supRiskExcess P ℓ x ≤ lossSupMoment P ℓ p ^ (1 / p) := by
  have hbound : ∀ h : ℋ,
      popRisk P ℓ h - ProbabilityTheory.empiricalExpectation x (ℓ h) ≤
        lossSupMoment P ℓ p ^ (1 / p) := fun h ↦ by
    have hpop := (integrable_and_popRisk_le_of_lossSupMomentENN_lt_top
      hℓ_meas hℓ_nonneg hp1 hMp_lt h).2.2
    have hemp_nn : 0 ≤ ProbabilityTheory.empiricalExpectation x (ℓ h) := by
      simpa only [ProbabilityTheory.empiricalExpectation_zero] using
        ProbabilityTheory.empiricalExpectation_mono (x := x) (f := 0) (g := ℓ h)
          (fun k ↦ hℓ_nonneg h (x k))
    linarith
  exact ⟨⟨lossSupMoment P ℓ p ^ (1 / p), by rintro _ ⟨h, rfl⟩; exact hbound h⟩, ciSup_le hbound⟩

private lemma bddAbove_leaveOneOutRiskExcess
    {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤)
    (k : Fin n) (x : Fin n → 𝒳) :
    BddAbove (Set.range fun h : ℋ ↦
      popRisk P ℓ h - (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, ℓ h (x j)) := by
  refine ⟨lossSupMoment P ℓ p ^ (1 / p), ?_⟩
  rintro _ ⟨h, rfl⟩
  have hpop := (integrable_and_popRisk_le_of_lossSupMomentENN_lt_top
    hℓ_meas hℓ_nonneg hp1 hMp_lt h).2.2
  have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, ℓ h (x j) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ hℓ_nonneg h (x j))
  linarith

private lemma ciSup_eq_ereal_toReal {ι : Type*} [Nonempty ι] {u : ι → ℝ}
    (hbdd : BddAbove (Set.range u)) :
    (⨆ i : ι, u i) = (⨆ i : ι, ((u i : ℝ) : EReal)).toReal := by
  obtain ⟨B, hB⟩ := hbdd
  let i₀ : ι := Classical.arbitrary ι
  let S : EReal := ⨆ i : ι, ((u i : ℝ) : EReal)
  have hS_le : S ≤ ((B : ℝ) : EReal) :=
    iSup_le fun i ↦ EReal.coe_le_coe_iff.mpr (hB ⟨i, rfl⟩)
  have hS_ne_top : S ≠ ⊤ := (lt_of_le_of_lt hS_le (EReal.coe_lt_top B)).ne
  have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ by
    have hle : ((u i₀ : ℝ) : EReal) ≤ S := le_iSup (fun i : ι ↦ ((u i : ℝ) : EReal)) i₀
    rw [hbot] at hle
    exact not_le_of_gt (EReal.bot_lt_coe _) hle
  have hcoe : ((S.toReal : ℝ) : EReal) = S := EReal.coe_toReal hS_ne_top hS_ne_bot
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    have hle : ((u i : ℝ) : EReal) ≤ S := le_iSup (fun j : ι ↦ ((u j : ℝ) : EReal)) i
    exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hle)
  · rw [← EReal.coe_le_coe_iff, hcoe]
    exact iSup_le fun i ↦ EReal.coe_le_coe_iff.mpr (le_ciSup ⟨B, hB⟩ i)

/-- Under `[Nonempty ℋ]`, `[Countable ℋ]`, `1 < p`, and `lossSupMomentENN P ℓ p < ⊤`,
`supRiskExcess P ℓ` is measurable and integrable on `Measure.pi (fun _ : Fin n ↦ P)`. -/
theorem measurable_and_integrable_supRiskExcess
    {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤) :
    Measurable (supRiskExcess P ℓ : (Fin n → 𝒳) → ℝ) ∧
      Integrable (supRiskExcess P ℓ) (Measure.pi fun _ : Fin n ↦ P) := by
  have hm : Measurable (supRiskExcess P ℓ : (Fin n → 𝒳) → ℝ) := by
    have heq : (supRiskExcess P ℓ : (Fin n → 𝒳) → ℝ) = fun x ↦
        (⨆ h : ℋ, ((popRisk P ℓ h -
          ProbabilityTheory.empiricalExpectation x (ℓ h) : ℝ) : EReal)).toReal := by
      ext x
      exact ciSup_eq_ereal_toReal
        (bddAbove_and_supRiskExcess_le hℓ_meas hℓ_nonneg hp1 hMp_lt x).1
    rw [heq]
    exact (Measurable.iSup fun h ↦
      (measurable_const.sub (ProbabilityTheory.measurable_empiricalExpectation
        (hℓ_meas h))).coe_real_ereal).ereal_toReal
  refine ⟨hm, ?_⟩
  let h₀ : ℋ := Classical.arbitrary ℋ
  obtain ⟨hint_h₀, _, _⟩ :=
    integrable_and_popRisk_le_of_lossSupMomentENN_lt_top hℓ_meas hℓ_nonneg hp1 hMp_lt h₀
  have hemp_int : Integrable (fun x : Fin n → 𝒳 ↦
      ProbabilityTheory.empiricalExpectation x (ℓ h₀)) (Measure.pi fun _ : Fin n ↦ P) :=
    ProbabilityTheory.integrable_empiricalExpectation (fun k ↦ measurable_pi_apply k)
      (fun k ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) k).map_eq) hint_h₀
  let dom : (Fin n → 𝒳) → ℝ := fun x ↦
    |popRisk P ℓ h₀ - ProbabilityTheory.empiricalExpectation x (ℓ h₀)| +
      lossSupMoment P ℓ p ^ (1 / p)
  have hdom_int : Integrable dom (Measure.pi fun _ : Fin n ↦ P) :=
    (((integrable_const _).sub hemp_int).norm).add (integrable_const _)
  refine hdom_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨hbdd, hle_top⟩ := bddAbove_and_supRiskExcess_le hℓ_meas hℓ_nonneg hp1 hMp_lt x
  have hge_bot : popRisk P ℓ h₀ - ProbabilityTheory.empiricalExpectation x (ℓ h₀) ≤
      supRiskExcess P ℓ x :=
    le_ciSup hbdd h₀
  have hMp_nn : 0 ≤ lossSupMoment P ℓ p ^ (1 / p) :=
    Real.rpow_nonneg (lossSupMoment_nonneg P ℓ p) _
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · have : -|popRisk P ℓ h₀ - ProbabilityTheory.empiricalExpectation x (ℓ h₀)| ≤
        popRisk P ℓ h₀ - ProbabilityTheory.empiricalExpectation x (ℓ h₀) := neg_abs_le _
    dsimp only [dom]
    linarith
  · dsimp only [dom]
    linarith [abs_nonneg (popRisk P ℓ h₀ - ProbabilityTheory.empiricalExpectation x (ℓ h₀))]

private lemma measurable_leaveOneOutRiskExcess
    {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤) (k : Fin n) :
    Measurable (leaveOneOutRiskExcess P ℓ k) := by
  have heq : leaveOneOutRiskExcess P ℓ k = fun x : Fin n → 𝒳 ↦
      (⨆ h : ℋ, ((popRisk P ℓ h -
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, ℓ h (x j) : ℝ) : EReal)).toReal := by
    ext x
    exact ciSup_eq_ereal_toReal (bddAbove_leaveOneOutRiskExcess hℓ_meas hℓ_nonneg hp1 hMp_lt k x)
  rw [heq]
  exact (Measurable.iSup fun h ↦
    (measurable_const.sub (measurable_const.mul
      (Finset.measurable_sum (Finset.univ.erase k) fun j _ ↦
        (hℓ_meas h).comp (measurable_pi_apply j)))).coe_real_ereal).ereal_toReal

private lemma leaveOneOutRiskExcess_update_self
    {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳]
    (P : Measure 𝒳) (ℓ : ℋ → 𝒳 → ℝ) (k : Fin n) (x : Fin n → 𝒳) (z : 𝒳) :
    leaveOneOutRiskExcess P ℓ k (Function.update x k z) = leaveOneOutRiskExcess P ℓ k x := by
  dsimp only [leaveOneOutRiskExcess]
  congr 1
  ext h
  congr 2
  exact Finset.sum_congr rfl fun j hj ↦
    congrArg (ℓ h) (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)

private lemma empiricalExpectation_fin_split
    {n : ℕ} {𝒳 : Type*} (k : Fin n) (x : Fin n → 𝒳) (f : 𝒳 → ℝ) :
    ProbabilityTheory.empiricalExpectation x f =
      f (x k) / (n : ℝ) + (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, f (x j) := by
  rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), mul_add, inv_mul_eq_div]

private lemma exists_leaveOneOutSelector
    {n : ℕ} {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤)
    (k : Fin n) {η : ℝ} (hη : 0 < η) :
    ∃ hsel : (Fin n → 𝒳) → ℋ,
      (∀ x z, hsel (Function.update x k z) = hsel x) ∧
      (∀ h₀ : ℋ, MeasurableSet (hsel ⁻¹' {h₀})) ∧
      (∀ x : Fin n → 𝒳,
        leaveOneOutRiskExcess P ℓ k x - η ≤
          popRisk P ℓ (hsel x) - (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, ℓ (hsel x) (x j)) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat ℋ
  let φ : ℕ → (Fin n → 𝒳) → ℝ := fun m x ↦
    popRisk P ℓ (enum m) - (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, ℓ (enum m) (x j)
  have hφ_upd : ∀ m x z, φ m (Function.update x k z) = φ m x := fun m x z ↦ by
    dsimp only [φ]
    congr 2
    exact Finset.sum_congr rfl fun j hj ↦
      congrArg (ℓ (enum m)) (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
  have hφ_meas : ∀ m, Measurable (φ m) := fun m ↦
    measurable_const.sub (measurable_const.mul
      (Finset.measurable_sum (Finset.univ.erase k) fun j _ ↦
        (hℓ_meas (enum m)).comp (measurable_pi_apply j)))
  have hex : ∀ x : Fin n → 𝒳, ∃ m : ℕ, leaveOneOutRiskExcess P ℓ k x - η ≤ φ m x := fun x ↦ by
    have hlt : leaveOneOutRiskExcess P ℓ k x - η < leaveOneOutRiskExcess P ℓ k x := by linarith
    obtain ⟨h, hh⟩ := (lt_ciSup_iff
      (bddAbove_leaveOneOutRiskExcess hℓ_meas hℓ_nonneg hp1 hMp_lt k x)).mp hlt
    obtain ⟨m, rfl⟩ := henum h
    exact ⟨m, hh.le⟩
  let idx : (Fin n → 𝒳) → ℕ := fun x ↦ Nat.find (hex x)
  have hidx_upd : ∀ x z, idx (Function.update x k z) = idx x := fun x z ↦ by
    rw [Nat.find_eq_iff]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [leaveOneOutRiskExcess_update_self, hφ_upd]
      exact Nat.find_spec (hex x)
    · rw [leaveOneOutRiskExcess_update_self, hφ_upd]
      exact Nat.find_min (hex x) hl
  have hidx_meas_set : ∀ m : ℕ, MeasurableSet (idx ⁻¹' {m}) := fun m ↦ by
    have hset : idx ⁻¹' {m} =
        {x | leaveOneOutRiskExcess P ℓ k x - η ≤ φ m x} ∩
          ⋂ l ∈ Finset.range m, {x | leaveOneOutRiskExcess P ℓ k x - η ≤ φ l x}ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, idx, Nat.find_eq_iff, mem_inter_iff,
        mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_compl_iff]
    rw [hset]
    have hm_T := measurable_leaveOneOutRiskExcess hℓ_meas hℓ_nonneg hp1 hMp_lt k
    exact (measurableSet_le (hm_T.sub measurable_const) (hφ_meas m)).inter
      (Finset.measurableSet_biInter (Finset.range m) fun l _ ↦
        (measurableSet_le (hm_T.sub measurable_const) (hφ_meas l)).compl)
  refine ⟨fun x ↦ enum (idx x), fun x z ↦ congrArg enum (hidx_upd x z), fun h₀ ↦ ?_,
    fun x ↦ Nat.find_spec (hex x)⟩
  have hpre : (fun x ↦ enum (idx x)) ⁻¹' {h₀} = ⋃ m ∈ enum ⁻¹' {h₀}, idx ⁻¹' {m} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
    exact ⟨fun h ↦ ⟨idx x, h, rfl⟩, fun ⟨m, hm, hxm⟩ ↦ hxm.symm ▸ hm⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hidx_meas_set m

/-- **Uniform conditional $p$-th gap moment bound for `supRiskExcess`**: under `[NeZero n]`,
`[Nonempty ℋ]`, `[Countable ℋ]`, `1 < p`, and `lossSupMomentENN P ℓ p < ⊤`,
`mcdiarmidVarianceENN (fun _ : Fin n ↦ P) (supRiskExcess P ℓ) p ≤
ENNReal.ofReal ((n : ℝ) ^ (1 - p) * lossSupMoment P ℓ p)`. -/
theorem mcdiarmidVarianceENN_supRiskExcess_le
    {n : ℕ} [NeZero n] {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤) :
    mcdiarmidVarianceENN (fun _ : Fin n ↦ P) (supRiskExcess P ℓ) p ≤
      ENNReal.ofReal ((n : ℝ) ^ (1 - p) * lossSupMoment P ℓ p) := by
  let P_pi : Fin n → Measure 𝒳 := fun _ ↦ P
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hm_sup, _⟩ :=
    measurable_and_integrable_supRiskExcess (n := n) hℓ_meas hℓ_nonneg hp1 hMp_lt
  have hle_leave : ∀ (k : Fin n) (y : Fin n → 𝒳),
      supRiskExcess P ℓ y ≤ leaveOneOutRiskExcess P ℓ k y := fun k y ↦ by
    refine ciSup_le fun h ↦ ?_
    have hsplit := empiricalExpectation_fin_split k y (ℓ h)
    have hterm_nn : 0 ≤ ℓ h (y k) / (n : ℝ) := div_nonneg (hℓ_nonneg h (y k)) hn_pos.le
    have hle_h : popRisk P ℓ h - (n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, ℓ h (y j) ≤
        leaveOneOutRiskExcess P ℓ k y :=
      le_ciSup (bddAbove_leaveOneOutRiskExcess hℓ_meas hℓ_nonneg hp1 hMp_lt k y) h
    linarith
  have hmom_bound : ∀ (k : Fin n) (x : Fin n → 𝒳),
      condGapMomentENN P_pi (supRiskExcess P ℓ) p k x ≤
        ENNReal.ofReal (lossSupMoment P ℓ p / (n : ℝ) ^ p) := fun k x ↦ by
    have hess_le : coordEssSup P_pi (supRiskExcess P ℓ) k x ≤
        ((leaveOneOutRiskExcess P ℓ k x : ℝ) : EReal) := by
      refine essSup_le_of_ae_le _ (ae_of_all _ fun z ↦ EReal.coe_le_coe_iff.mpr ?_)
      simpa only [leaveOneOutRiskExcess_update_self] using hle_leave k (Function.update x k z)
    have hess_lt_top : coordEssSup P_pi (supRiskExcess P ℓ) k x < ⊤ :=
      lt_of_le_of_lt hess_le (EReal.coe_lt_top _)
    have hess_real_le : coordEssSupReal P_pi (supRiskExcess P ℓ) k x ≤
        leaveOneOutRiskExcess P ℓ k x :=
      coordEssSupReal_le_of_ae_le (P := P_pi) (ae_of_all _ fun z ↦ by
        simpa only [leaveOneOutRiskExcess_update_self] using hle_leave k (Function.update x k z))
    let g : 𝒳 → ℝ := fun z ↦ coordGap P_pi (supRiskExcess P ℓ) k (Function.update x k z)
    have hg_meas : Measurable g :=
      (measurable_coordGap P_pi hm_sup k).comp
        (measurable_update'.comp (measurable_const.prodMk measurable_id))
    have hg_nn : ∀ᵐ z ∂P, 0 ≤ g z := by
      filter_upwards [ae_le_coordEssSupReal (P := P_pi) hess_lt_top] with z hz
      dsimp only [g]
      rw [coordGap_def, coordEssSupReal_update_self]
      exact sub_nonneg.mpr hz
    have hbot : coordEssSup P_pi (supRiskExcess P ℓ) k x ≠ ⊥ :=
      (bot_lt_coordEssSup (P := P_pi) (supRiskExcess P ℓ) k x).ne'
    have hcoe : ((coordEssSupReal P_pi (supRiskExcess P ℓ) k x : ℝ) : EReal) =
        coordEssSup P_pi (supRiskExcess P ℓ) k x :=
      EReal.coe_toReal hess_lt_top.ne hbot
    have hmom_eq_Lp : condGapMomentENN P_pi (supRiskExcess P ℓ) p k x =
        eLpNorm g (ENNReal.ofReal p) P ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hg_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      simp only [one_div]
      rw [ENNReal.rpow_inv_rpow hp0.ne', condGapMomentENN_def]
      refine lintegral_congr_ae ?_
      filter_upwards [hg_nn] with z hz
      dsimp only [g] at hz ⊢
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz, coordGapENN_def, coordEssSup_update_self,
        coordGap_def, coordEssSupReal_update_self, ← hcoe, ← EReal.coe_sub,
        EReal.real_coe_toENNReal]
    have hLp_eta : ∀ {η : ℝ}, 0 < η →
        eLpNorm g (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p) / (n : ℝ) + η) := fun {η} hη ↦ by
      obtain ⟨hsel, _, _, hsel_spec⟩ :=
        exists_leaveOneOutSelector hℓ_meas hℓ_nonneg hp1 hMp_lt k hη
      let h₀ : ℋ := hsel x
      have hg_le : ∀ z : 𝒳, g z ≤ η + ℓ h₀ z / (n : ℝ) := fun z ↦ by
        dsimp only [g]
        rw [coordGap_def, coordEssSupReal_update_self]
        have hlow : popRisk P ℓ h₀ -
            ProbabilityTheory.empiricalExpectation (Function.update x k z) (ℓ h₀) ≤
            supRiskExcess P ℓ (Function.update x k z) :=
          le_ciSup (bddAbove_and_supRiskExcess_le hℓ_meas hℓ_nonneg hp1 hMp_lt _).1 h₀
        have hsplit := empiricalExpectation_fin_split k (Function.update x k z) (ℓ h₀)
        have hsum_eq : ∑ j ∈ Finset.univ.erase k, ℓ h₀ (Function.update x k z j) =
            ∑ j ∈ Finset.univ.erase k, ℓ h₀ (x j) :=
          Finset.sum_congr rfl fun j hj ↦
            congrArg (ℓ h₀) (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
        rw [Function.update_self, hsum_eq] at hsplit
        have hspec := hsel_spec x
        dsimp only [h₀] at hlow hsplit ⊢
        linarith
      have henorm_le : ∀ᵐ z ∂P,
          ‖g z‖ₑ ≤ ‖((fun _ : 𝒳 ↦ η) + fun w ↦ (n : ℝ)⁻¹ • ℓ h₀ w) z‖ₑ := by
        filter_upwards [hg_nn] with z hz
        simp only [Pi.add_apply, smul_eq_mul, inv_mul_eq_div]
        have hrhs_nn : 0 ≤ η + ℓ h₀ z / (n : ℝ) :=
          add_nonneg hη.le (div_nonneg (hℓ_nonneg h₀ z) hn_pos.le)
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz,
          abs_of_nonneg hrhs_nn]
        exact ENNReal.ofReal_le_ofReal (hg_le z)
      have hconst_Lp : eLpNorm (fun _ : 𝒳 ↦ η) (ENNReal.ofReal p) P = ENNReal.ofReal η := by
        rw [eLpNorm_const η hp_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
          ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_pos hη]
      have hsmul_Lp : eLpNorm (fun w : 𝒳 ↦ (n : ℝ)⁻¹ • ℓ h₀ w) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p) / (n : ℝ)) := by
        change eLpNorm ((n : ℝ)⁻¹ • ℓ h₀) (ENNReal.ofReal p) P ≤ _
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hn_pos)]
        calc
          ENNReal.ofReal (n : ℝ)⁻¹ * eLpNorm (ℓ h₀) (ENNReal.ofReal p) P
              ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p)) :=
            mul_le_mul_of_nonneg_left
              (eLpNorm_loss_le_of_lossSupMomentENN_lt_top hℓ_meas hℓ_nonneg hp0 hMp_lt h₀)
              zero_le
          _ = ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p) / (n : ℝ)) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
      calc
        eLpNorm g (ENNReal.ofReal p) P
            ≤ eLpNorm ((fun _ : 𝒳 ↦ η) + fun w ↦ (n : ℝ)⁻¹ • ℓ h₀ w) (ENNReal.ofReal p) P :=
          eLpNorm_mono_eNorm_ae hg_meas.aestronglyMeasurable henorm_le
        _ ≤ eLpNorm (fun _ : 𝒳 ↦ η) (ENNReal.ofReal p) P +
              eLpNorm (fun w : 𝒳 ↦ (n : ℝ)⁻¹ • ℓ h₀ w) (ENNReal.ofReal p) P :=
          eLpNorm_add_le hp_one_le
        _ ≤ ENNReal.ofReal η + ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p) / (n : ℝ)) :=
          add_le_add (le_of_eq hconst_Lp) hsmul_Lp
        _ = ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p) / (n : ℝ) + η) := by
          rw [add_comm, ENNReal.ofReal_add
            (div_nonneg (Real.rpow_nonneg (lossSupMoment_nonneg P ℓ p) _) hn_pos.le) hη.le]
    have hLp_lt_top : eLpNorm g (ENNReal.ofReal p) P < ⊤ :=
      lt_of_le_of_lt (hLp_eta zero_lt_one) ENNReal.ofReal_lt_top
    have hLp_le : eLpNorm g (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p) / (n : ℝ)) := by
      rw [← ENNReal.ofReal_toReal hLp_lt_top.ne]
      refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη ↦ ?_)
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLp_eta hη)
      rwa [ENNReal.toReal_ofReal (add_nonneg
        (div_nonneg (Real.rpow_nonneg (lossSupMoment_nonneg P ℓ p) _) hn_pos.le) hη.le)] at h1
    rw [hmom_eq_Lp]
    calc
      eLpNorm g (ENNReal.ofReal p) P ^ p
          ≤ ENNReal.ofReal (lossSupMoment P ℓ p ^ (1 / p) / (n : ℝ)) ^ p :=
        ENNReal.rpow_le_rpow hLp_le hp0.le
      _ = ENNReal.ofReal (lossSupMoment P ℓ p / (n : ℝ) ^ p) := by
        have hMp_nn : 0 ≤ lossSupMoment P ℓ p := lossSupMoment_nonneg P ℓ p
        rw [ENNReal.ofReal_rpow_of_nonneg
          (div_nonneg (Real.rpow_nonneg hMp_nn _) hn_pos.le) hp0.le,
          Real.div_rpow (Real.rpow_nonneg hMp_nn _) hn_pos.le]
        simp only [one_div]
        rw [Real.rpow_inv_rpow hMp_nn hp0.ne']
  rw [mcdiarmidVarianceENN_def]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
  calc
    ∑ k : Fin n, condGapMomentENN P_pi (supRiskExcess P ℓ) p k x
        ≤ ∑ _k : Fin n, ENNReal.ofReal (lossSupMoment P ℓ p / (n : ℝ) ^ p) :=
      Finset.sum_le_sum fun k _ ↦ hmom_bound k x
    _ = ENNReal.ofReal ((n : ℝ) ^ (1 - p) * lossSupMoment P ℓ p) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      have hpow : (n : ℝ) / (n : ℝ) ^ p = (n : ℝ) ^ (1 - p) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg]
      calc
        (n : ℝ) * (lossSupMoment P ℓ p / (n : ℝ) ^ p)
            = ((n : ℝ) / (n : ℝ) ^ p) * lossSupMoment P ℓ p := by ring
        _ = (n : ℝ) ^ (1 - p) * lossSupMoment P ℓ p := by rw [hpow]

/-- **One-sided symmetrization for countable unbounded nonnegative losses**: under `[NeZero n]`,
`[Nonempty ℋ]`, `[Countable ℋ]`, `1 < p`, `lossSupMomentENN P ℓ p < ⊤`, and
`populationRademacherENN n P ℓ < ⊤`,
`∫ x, supRiskExcess P ℓ x ∂(Measure.pi fun _ : Fin n ↦ P) ≤
2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ)`. -/
theorem integral_supRiskExcess_le_two_mul_populationRademacherComplexity
    {n : ℕ} [NeZero n] {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤)
    (hRad_lt : populationRademacherENN n P ℓ < ⊤) :
    ∫ x, supRiskExcess P ℓ x ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) := by
  classical
  let μ := Measure.pi fun _ : Fin n ↦ P
  obtain ⟨hint_rad, _⟩ := integrable_and_toReal_populationRademacherENN hℓ_meas hRad_lt
  obtain ⟨enum, henum⟩ := exists_surjective_nat ℋ
  have hint_ℓ : ∀ h : ℋ, Integrable (ℓ h) P := fun h ↦
    (integrable_and_popRisk_le_of_lossSupMomentENN_lt_top hℓ_meas hℓ_nonneg hp1 hMp_lt h).1
  let gm : ℕ → (Fin n → 𝒳) → ℝ := fun m x ↦
    (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      fun i ↦ popRisk P ℓ (enum i) - ProbabilityTheory.empiricalExpectation x (ℓ (enum i))
  let Sm : ℕ → Finset (𝒳 → ℝ) := fun m ↦ (Finset.range (m + 1)).image fun i ↦ -ℓ (enum i)
  let Lm : ℕ → Finset (𝒳 → ℝ) := fun m ↦ (Finset.range (m + 1)).image fun i ↦ ℓ (enum i)
  have hSm_ne : ∀ m, (Sm m).Nonempty := fun _ ↦ Finset.nonempty_range_add_one.image _
  have hLm_ne : ∀ m, (Lm m).Nonempty := fun _ ↦ Finset.nonempty_range_add_one.image _
  have hSm_eq_gm : ∀ m x, ProbabilityTheory.empiricalSupExcess P (Sm m : Set (𝒳 → ℝ)) x =
      gm m x := fun m x ↦ by
    rw [ProbabilityTheory.empiricalSupExcess_coe_finset_eq_sup' P (hSm_ne m), Finset.sup'_image]
    refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun i _ ↦ ?_
    change ProbabilityTheory.empiricalExpectation x (fun z ↦ -ℓ (enum i) z) -
        ∫ z, -ℓ (enum i) z ∂P =
      popRisk P ℓ (enum i) - ProbabilityTheory.empiricalExpectation x (ℓ (enum i))
    rw [ProbabilityTheory.empiricalExpectation_neg, integral_neg, popRisk_def]
    ring
  have hSm_eq_neg_Lm : ∀ m, (Sm m : Set (𝒳 → ℝ)) = (-·) '' (Lm m : Set (𝒳 → ℝ)) := fun m ↦ by
    ext f
    simp only [Sm, Lm, Finset.coe_image, mem_image]
    exact ⟨fun ⟨i, hi, hf⟩ ↦ ⟨ℓ (enum i), ⟨i, hi, rfl⟩, hf⟩,
      fun ⟨g, ⟨i, hi, hg⟩, hf⟩ ↦ ⟨i, hi, hg ▸ hf⟩⟩
  have hLm_sub : ∀ m, (Lm m : Set (𝒳 → ℝ)) ⊆ Set.range ℓ := fun m f hf ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨enum i, rfl⟩
  have hm_enn : Measurable (fun x : Fin n → 𝒳 ↦ (empiricalRademacherEReal ℓ x).toENNReal) :=
    (measurable_empiricalRademacherEReal hℓ_meas).ereal_toENNReal
  have hae_lt : ∀ᵐ x ∂μ, (empiricalRademacherEReal ℓ x).toENNReal < ⊤ :=
    ae_lt_top hm_enn hRad_lt.ne
  have hstep : ∀ m : ℕ, ∫ x, gm m x ∂μ ≤
      2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) := fun m ↦ by
    have hm_Sm : ∀ f ∈ Sm m, Measurable f := fun f hf ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (hℓ_meas (enum i)).neg
    have hi_Sm : ∀ f ∈ Sm m, Integrable f P := fun f hf ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (hint_ℓ (enum i)).neg
    have hm_Lm : ∀ f ∈ Lm m, Measurable f := fun f hf ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact hℓ_meas (enum i)
    have hi_Lm : ∀ f ∈ Lm m, Integrable f P := fun f hf ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact hint_ℓ (enum i)
    have hsym := ProbabilityTheory.integral_empiricalSupExcess_finset_le
      (κ := Fin n) P (hSm_ne m) hm_Sm hi_Sm
    simp_rw [hSm_eq_gm m] at hsym
    have hrad_le : ProbabilityTheory.populationRademacherComplexity (Fin n) P
          (Sm m : Set (𝒳 → ℝ)) ≤
        ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) := by
      rw [hSm_eq_neg_Lm m, ProbabilityTheory.populationRademacherComplexity_def,
        ProbabilityTheory.populationRademacherComplexity_def]
      simp_rw [ProbabilityTheory.empiricalRademacherComplexity_neg]
      refine integral_mono_ae
        (ProbabilityTheory.integrable_empiricalRademacherComplexity_finset P hm_Lm hi_Lm)
        hint_rad ?_
      filter_upwards [hae_lt] with x hx_lt
      obtain ⟨hbdd_eps, _, _⟩ := empiricalRademacherEReal_lt_top_bridge hx_lt
      rw [empiricalRademacherComplexity_fin_eq, empiricalRademacherComplexity_fin_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_) (by positivity)
      exact csSup_le_csSup (hbdd_eps ε) ((Finset.coe_nonempty.mpr (hLm_ne m)).image _)
        (Set.image_mono (hLm_sub m))
    linarith
  have hgm_meas : ∀ m, AEStronglyMeasurable (gm m) μ := fun m ↦ by
    have hm_Sm : ∀ f ∈ Sm m, Measurable f := fun f hf ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (hℓ_meas (enum i)).neg
    exact (ProbabilityTheory.measurable_empiricalSupExcess P
      (Sm m).finite_toSet.countable hm_Sm).aestronglyMeasurable.congr
      (ae_of_all _ fun x ↦ hSm_eq_gm m x)
  let dom : (Fin n → 𝒳) → ℝ := fun x ↦
    |popRisk P ℓ (enum 0) - ProbabilityTheory.empiricalExpectation x (ℓ (enum 0))| +
      lossSupMoment P ℓ p ^ (1 / p)
  have hemp0_int : Integrable (fun x : Fin n → 𝒳 ↦
      ProbabilityTheory.empiricalExpectation x (ℓ (enum 0))) μ :=
    ProbabilityTheory.integrable_empiricalExpectation (fun k ↦ measurable_pi_apply k)
      (fun k ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) k).map_eq) (hint_ℓ (enum 0))
  have hdom_int : Integrable dom μ :=
    (((integrable_const _).sub hemp0_int).norm).add (integrable_const _)
  have hgm_dom : ∀ m, ∀ᵐ x ∂μ, ‖gm m x‖ ≤ dom x := fun m ↦ ae_of_all _ fun x ↦ by
    have hlow : popRisk P ℓ (enum 0) - ProbabilityTheory.empiricalExpectation x (ℓ (enum 0)) ≤
        gm m x :=
      Finset.le_sup' (fun i ↦ popRisk P ℓ (enum i) -
        ProbabilityTheory.empiricalExpectation x (ℓ (enum i)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    obtain ⟨hbdd, htop⟩ := bddAbove_and_supRiskExcess_le hℓ_meas hℓ_nonneg hp1 hMp_lt x
    have hhigh : gm m x ≤ lossSupMoment P ℓ p ^ (1 / p) :=
      (Finset.sup'_le_iff Finset.nonempty_range_add_one _).mpr fun i _ ↦
        (le_ciSup hbdd (enum i)).trans htop
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have : -|popRisk P ℓ (enum 0) - ProbabilityTheory.empiricalExpectation x (ℓ (enum 0))| ≤
          popRisk P ℓ (enum 0) - ProbabilityTheory.empiricalExpectation x (ℓ (enum 0)) :=
        neg_abs_le _
      have hMp_nn : 0 ≤ lossSupMoment P ℓ p ^ (1 / p) :=
        Real.rpow_nonneg (lossSupMoment_nonneg P ℓ p) _
      dsimp only [dom]
      linarith
    · dsimp only [dom]
      linarith [abs_nonneg
        (popRisk P ℓ (enum 0) - ProbabilityTheory.empiricalExpectation x (ℓ (enum 0)))]
  have hgm_tendsto : ∀ᵐ x ∂μ, Tendsto (fun m ↦ gm m x) atTop (𝓝 (supRiskExcess P ℓ x)) :=
    ae_of_all _ fun x ↦ by
      obtain ⟨hbdd, _⟩ := bddAbove_and_supRiskExcess_le hℓ_meas hℓ_nonneg hp1 hMp_lt x
      refine tendsto_atTop_isLUB
        (fun m₁ m₂ hm ↦ Finset.sup'_mono _
          (Finset.range_mono (Nat.add_le_add_right hm 1)) Finset.nonempty_range_add_one)
        ⟨?_, ?_⟩
      · rintro _ ⟨m, rfl⟩
        exact (Finset.sup'_le_iff Finset.nonempty_range_add_one _).mpr fun i _ ↦
          le_ciSup hbdd (enum i)
      · intro b hb
        refine ciSup_le fun h ↦ ?_
        obtain ⟨k, rfl⟩ := henum h
        exact (Finset.le_sup' (fun i ↦ popRisk P ℓ (enum i) -
          ProbabilityTheory.empiricalExpectation x (ℓ (enum i)))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)
  have htend_int : Tendsto (fun m ↦ ∫ x, gm m x ∂μ) atTop (𝓝 (∫ x, supRiskExcess P ℓ x ∂μ)) :=
    tendsto_integral_of_dominated_convergence dom hgm_meas hdom_int hgm_dom hgm_tendsto
  exact le_of_tendsto htend_int (Eventually.of_forall hstep)

/-- **High-probability concentration of `supRiskExcess`** (`[NeZero n]`, `1 < p ≤ 2`,
`lossSupMomentENN P ℓ p < ⊤`): for every `δ ∈ Ioo 0 1`, with probability at least `1 - δ`,
`supRiskExcess P ℓ x ≤ ∫ supRiskExcess + lossSupMoment P ℓ p ^ (1 / p) *
(p / (p - 1) * (log (1 / δ) / n)) ^ ((p - 1) / p)`. -/
theorem probReal_supRiskExcess_sub_integral_le_confidence
    {n : ℕ} [NeZero n] {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hMp_lt : lossSupMomentENN P ℓ p < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ P) {x |
      supRiskExcess P ℓ x - ∫ y, supRiskExcess P ℓ y ∂(Measure.pi fun _ : Fin n ↦ P) ≤
        lossSupMoment P ℓ p ^ (1 / p) *
          (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal := by
  let P_pi : Fin n → Measure 𝒳 := fun _ ↦ P
  let μ := Measure.pi P_pi
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hm_sup, _⟩ :=
    measurable_and_integrable_supRiskExcess (n := n) hℓ_meas hℓ_nonneg hp1 hMp_lt
  have hV_le := mcdiarmidVarianceENN_supRiskExcess_le (n := n) hℓ_meas hℓ_nonneg hp1 hMp_lt
  have hV_lt : mcdiarmidVarianceENN P_pi (supRiskExcess P ℓ) p < ⊤ :=
    lt_of_le_of_lt hV_le ENNReal.ofReal_lt_top
  have hMp_nn : 0 ≤ lossSupMoment P ℓ p := lossSupMoment_nonneg P ℓ p
  have hV_real_le : mcdiarmidVariance P_pi (supRiskExcess P ℓ) p ≤
      (n : ℝ) ^ (1 - p) * lossSupMoment P ℓ p := by
    rw [mcdiarmidVariance_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV_le).trans_eq ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hMp_nn)
  have hlog_pos : 0 < Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, neg_pos]
    exact Real.log_neg hδ.1 hδ.2
  have hA_pos : 0 < p / (p - 1) * Real.log (1 / δ) := mul_pos (div_pos hp0 hp_sub) hlog_pos
  have hrad_bound : mcdiarmidVariance P_pi (supRiskExcess P ℓ) p ^ (1 / p) *
        (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p) ≤
      lossSupMoment P ℓ p ^ (1 / p) *
        (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p) := by
    calc
      mcdiarmidVariance P_pi (supRiskExcess P ℓ) p ^ (1 / p) *
          (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)
          ≤ ((n : ℝ) ^ (1 - p) * lossSupMoment P ℓ p) ^ (1 / p) *
              (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (mcdiarmidVariance_nonneg _ _ _) hV_real_le
            (one_div_nonneg.mpr hp0.le))
          (Real.rpow_nonneg hA_pos.le _)
      _ = lossSupMoment P ℓ p ^ (1 / p) *
            (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hMp_nn, ← Real.rpow_mul hn_pos.le]
        have hexp : (1 - p) * (1 / p) = -((p - 1) / p) := by ring
        rw [hexp, Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le]
        calc
          ((n : ℝ)⁻¹ ^ ((p - 1) / p) * lossSupMoment P ℓ p ^ (1 / p)) *
              (p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p)
              = lossSupMoment P ℓ p ^ (1 / p) *
                  ((p / (p - 1) * Real.log (1 / δ)) ^ ((p - 1) / p) *
                    (n : ℝ)⁻¹ ^ ((p - 1) / p)) := by ring
          _ = lossSupMoment P ℓ p ^ (1 / p) *
                ((p / (p - 1) * Real.log (1 / δ)) * (n : ℝ)⁻¹) ^ ((p - 1) / p) := by
            rw [← Real.mul_rpow hA_pos.le (inv_nonneg.mpr hn_pos.le)]
          _ = lossSupMoment P ℓ p ^ (1 / p) *
                (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p) := by
            congr 2
            ring
  have hconf := probReal_sub_integral_le_confidence hm_sup hp1 hp2 hV_lt hδ
  refine hconf.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx ↦ ?_))
  rw [mem_ofPred_eq] at hx ⊢
  exact hx.trans hrad_bound

/-- **Uniform risk bound for unbounded nonnegative losses on product spaces**: under `[NeZero n]`,
`[Nonempty ℋ]`, `[Countable ℋ]`, `[IsProbabilityMeasure P]`, measurable nonnegative losses `ℓ`,
`1 < p ≤ 2`, `0 < lossSupMomentENN P ℓ p < ⊤`, and
`populationRademacherENN n P ℓ < ⊤`, for every `δ ∈ Ioo (0 : ℝ) 1`, with probability at least
`1 - δ`, every `h : ℋ` satisfies
`popRisk P ℓ h ≤ empiricalExpectation x (ℓ h) + 2 * populationRademacherComplexity (Fin n) P
(Set.range ℓ) + lossSupMoment P ℓ p ^ (1 / p) * (p / (p - 1) * (log (1 / δ) / n)) ^ ((p - 1) / p)`.
-/
theorem uniform_risk_bound_confidence
    {n : ℕ} [NeZero n] {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hMp_pos : 0 < lossSupMomentENN P ℓ p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤)
    (hRad_lt : populationRademacherENN n P ℓ < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ P) {x | ∀ h : ℋ,
      popRisk P ℓ h ≤
        ProbabilityTheory.empiricalExpectation x (ℓ h) +
          2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) +
          lossSupMoment P ℓ p ^ (1 / p) *
            (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal := by
  let μ := Measure.pi fun _ : Fin n ↦ P
  have hMp_real_pos : 0 < lossSupMoment P ℓ p := ENNReal.toReal_pos hMp_pos.ne' hMp_lt.ne
  have hsym := integral_supRiskExcess_le_two_mul_populationRademacherComplexity
    (n := n) hℓ_meas hℓ_nonneg hp1 hMp_lt hRad_lt
  have hconf := probReal_supRiskExcess_sub_integral_le_confidence
    (n := n) hℓ_meas hℓ_nonneg hp1 hp2 hMp_lt hδ
  refine hconf.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx ↦ ?_))
  rw [mem_ofPred_eq] at hx ⊢
  intro h
  have hle_sup : popRisk P ℓ h - ProbabilityTheory.empiricalExpectation x (ℓ h) ≤
      supRiskExcess P ℓ x :=
    le_ciSup (bddAbove_and_supRiskExcess_le hℓ_meas hℓ_nonneg hp1 hMp_lt x).1 h
  have hMp_pow_pos : 0 < lossSupMoment P ℓ p ^ (1 / p) := Real.rpow_pos_of_pos hMp_real_pos _
  linarith [hMp_pow_pos]

/-- **Uniform risk bound for i.i.d. random variables `X : Fin n → Ω → 𝒳`**. -/
theorem probReal_map_uniform_risk_bound_confidence
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {𝒳 ℋ : Type*} [MeasurableSpace 𝒳] [Nonempty ℋ] [Countable ℋ]
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ k, μ.map (X k) = P)
    {ℓ : ℋ → 𝒳 → ℝ} (hℓ_meas : ∀ h, Measurable (ℓ h)) (hℓ_nonneg : ∀ h z, 0 ≤ ℓ h z)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hMp_pos : 0 < lossSupMomentENN P ℓ p) (hMp_lt : lossSupMomentENN P ℓ p < ⊤)
    (hRad_lt : populationRademacherENN n P ℓ < ⊤)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (μ {ω | ∀ h : ℋ,
      popRisk P ℓ h ≤
        ProbabilityTheory.empiricalExpectation (fun k ↦ X k ω) (ℓ h) +
          2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) +
          lossSupMoment P ℓ p ^ (1 / p) *
            (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}).toReal := by
  let Xvec : Ω → (Fin n → 𝒳) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi (fun _ : Fin n ↦ P) := by
    rw [hX_indep.map_fun_eq_pi_map (fun k ↦ (hX_meas k).aemeasurable)]
    exact congrArg Measure.pi (funext hX_ident)
  let c : ℝ := 2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) +
    lossSupMoment P ℓ p ^ (1 / p) *
      (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)
  let E : Set (Fin n → 𝒳) := {x | ∀ h : ℋ,
    popRisk P ℓ h ≤
      ProbabilityTheory.empiricalExpectation x (ℓ h) +
        2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P (Set.range ℓ) +
        lossSupMoment P ℓ p ^ (1 / p) *
          (p / (p - 1) * (Real.log (1 / δ) / (n : ℝ))) ^ ((p - 1) / p)}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ h : ℋ, {x : Fin n → 𝒳 |
        popRisk P ℓ h ≤ ProbabilityTheory.empiricalExpectation x (ℓ h) + c} := by
      ext x
      simp only [E, c, mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun _ ↦ by rw [← add_assoc]
    rw [hE_eq]
    exact MeasurableSet.iInter fun h ↦
      measurableSet_le measurable_const
        ((ProbabilityTheory.measurable_empiricalExpectation (hℓ_meas h)).add measurable_const)
  have hprob_eq : μ (Xvec ⁻¹' E) = (Measure.pi fun _ : Fin n ↦ P) E := by
    rw [← Measure.map_apply hXvec_meas hE_meas, hmap_eq]
  change 1 - δ ≤ (μ (Xvec ⁻¹' E)).toReal
  rw [hprob_eq]
  exact uniform_risk_bound_confidence hℓ_meas hℓ_nonneg hp1 hp2 hMp_pos hMp_lt hRad_lt hδ

end UniformRiskProof

/-! ### Non-Vacuity Witness on an Infinite Class of Infinite-Variance Pareto Losses -/

section ParetoNonVacuity

/-- Countably infinite family of unbounded nonnegative losses
$\ell_m(z) = \frac{m + 1}{m + 2} \max(z, 0)$ (`m : ℕ`) on `ℝ`. -/
def paretoScaleLoss (m : ℕ) (z : ℝ) : ℝ :=
  ((m + 1 : ℝ) / (m + 2 : ℝ)) * max z 0

/-- Unfolding lemma for `paretoScaleLoss`. -/
theorem paretoScaleLoss_def (m : ℕ) (z : ℝ) :
    paretoScaleLoss m z = ((m + 1 : ℝ) / (m + 2 : ℝ)) * max z 0 := by rfl

/-- Joint non-vacuity witness for `uniform_risk_bound_confidence` on `P = paretoMeasure 1 2` at
`p = 3 / 2` (`[NeZero n]`): `paretoScaleLoss` is injective (hence `Set.range paretoScaleLoss` is
countably infinite), every loss in the class has infinite second moment under `paretoMeasure 1 2`,
`0 < lossSupMomentENN (paretoMeasure 1 2) paretoScaleLoss (3 / 2) < ⊤`,
`populationRademacherENN n (paretoMeasure 1 2) paretoScaleLoss < ⊤`, and the `1 - δ` uniform risk
bound holds simultaneously over all `m : ℕ`. -/
theorem paretoScaleLoss_uniform_risk_nonvacuity {n : ℕ} [NeZero n] :
    let P : Measure ℝ := paretoMeasure 1 2
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
    Function.Injective paretoScaleLoss ∧
      (∀ m : ℕ, ¬ MemLp (paretoScaleLoss m) 2 P) ∧
      0 < lossSupMomentENN P paretoScaleLoss (3 / 2) ∧
      lossSupMomentENN P paretoScaleLoss (3 / 2) < ⊤ ∧
      populationRademacherENN n P paretoScaleLoss < ⊤ ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ P) {x | ∀ m : ℕ,
        popRisk P paretoScaleLoss m ≤
          ProbabilityTheory.empiricalExpectation x (paretoScaleLoss m) +
            2 * ProbabilityTheory.populationRademacherComplexity (Fin n) P
              (Set.range paretoScaleLoss) +
            lossSupMoment P paretoScaleLoss (3 / 2) ^ (1 / (3 / 2 : ℝ)) *
              ((3 / 2 : ℝ) / (3 / 2 - 1) * (Real.log (1 / δ) / (n : ℝ))) ^
                ((3 / 2 - 1) / (3 / 2 : ℝ))}).toReal) := by
  let P : Measure ℝ := paretoMeasure 1 2
  have : IsProbabilityMeasure P := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hmeas : ∀ m : ℕ, Measurable (paretoScaleLoss m) := fun m ↦
    measurable_const.mul (measurable_id.max measurable_const)
  have hnonneg : ∀ (m : ℕ) (z : ℝ), 0 ≤ paretoScaleLoss m z := fun m z ↦
    mul_nonneg (div_nonneg (by positivity) (by positivity)) (le_max_right z 0)
  have hcoeff_pos : ∀ m : ℕ, (0 : ℝ) < (m + 1 : ℝ) / (m + 2 : ℝ) := fun _ ↦
    div_pos (by positivity) (by positivity)
  have hcoeff_le_one : ∀ m : ℕ, (m + 1 : ℝ) / (m + 2 : ℝ) ≤ 1 := fun m ↦ by
    rw [div_le_one (by positivity : (0 : ℝ) < m + 2)]
    linarith
  have hinj : Function.Injective paretoScaleLoss := by
    intro m₁ m₂ heq
    have h1 := congrFun heq 1
    simp only [paretoScaleLoss_def, max_eq_left zero_le_one, mul_one] at h1
    have hd1 : (m₁ + 2 : ℝ) ≠ 0 := by positivity
    have hd2 : (m₂ + 2 : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hd1 hd2] at h1
    have hreal : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
    exact Nat.cast_injective hreal
  have hae_one : ∀ᵐ z ∂P, 1 ≤ z := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2
  have hnmem2 : ∀ m : ℕ, ¬ MemLp (paretoScaleLoss m) 2 P := fun m hmem ↦ by
    let c : ℝ := (m + 1 : ℝ) / (m + 2 : ℝ)
    have hc_pos : 0 < c := hcoeff_pos m
    have hid_ae : (fun z : ℝ ↦ c⁻¹ • paretoScaleLoss m z) =ᵐ[P] id := by
      filter_upwards [hae_one] with z hz
      simp only [smul_eq_mul, paretoScaleLoss_def, max_eq_left (le_trans zero_le_one hz), id_eq]
      exact inv_mul_cancel_left₀ hc_pos.ne' z
    have hid_mem : MemLp id 2 P := (hmem.const_smul c⁻¹).ae_eq hid_ae
    have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2) P := by
      simpa only [id_eq] using
        (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp hid_mem
    exact TauCeti.Probability.not_integrable_sq_paretoMeasure zero_lt_one zero_lt_two le_rfl
      hsq_int
  have hzp_int : Integrable (fun z : ℝ ↦ z ^ (3 / 2 : ℝ)) P :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one zero_lt_two
      (3 / 2)).mpr (by norm_num)
  have hzp_val : ∫ z : ℝ, z ^ (3 / 2 : ℝ) ∂P = 4 := by
    rw [TauCeti.Probability.integral_rpow_paretoMeasure zero_lt_one zero_lt_two
      (q := (3 / 2 : ℝ)) (by norm_num)]
    norm_num
  have hMp_pos : 0 < lossSupMomentENN P paretoScaleLoss (3 / 2) := by
    rw [lossSupMomentENN_def]
    have hae0 : (fun z : ℝ ↦ ENNReal.ofReal (paretoScaleLoss 0 z ^ (3 / 2 : ℝ))) =ᵐ[P]
        fun z : ℝ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) * z ^ (3 / 2 : ℝ)) := by
      filter_upwards [hae_one] with z hz
      have hz0 : 0 ≤ z := le_trans zero_le_one hz
      simp only [paretoScaleLoss_def, Nat.cast_zero, zero_add, max_eq_left hz0]
      norm_num [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hz0]
    have hnn0 : 0 ≤ᵐ[P] fun z : ℝ ↦ ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) * z ^ (3 / 2 : ℝ) :=
      hae_one.mono fun z hz ↦
        mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_nonneg (le_trans zero_le_one hz) _)
    have hpos0 : 0 < ∫⁻ z : ℝ, ENNReal.ofReal (paretoScaleLoss 0 z ^ (3 / 2 : ℝ)) ∂P := by
      rw [lintegral_congr_ae hae0, ← ofReal_integral_eq_lintegral_ofReal (hzp_int.const_mul _)
        hnn0, integral_const_mul, hzp_val]
      exact ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num))
    exact lt_of_lt_of_le hpos0
      (le_iSup (fun m : ℕ ↦ ∫⁻ z, ENNReal.ofReal (paretoScaleLoss m z ^ (3 / 2 : ℝ)) ∂P) 0)
  have hMp_lt : lossSupMomentENN P paretoScaleLoss (3 / 2) < ⊤ := by
    rw [lossSupMomentENN_def]
    have hub : ⨆ m : ℕ, ∫⁻ z, ENNReal.ofReal (paretoScaleLoss m z ^ (3 / 2 : ℝ)) ∂P ≤
        ENNReal.ofReal 4 := by
      refine iSup_le fun m ↦ ?_
      have hae_le : ∀ᵐ z ∂P, ENNReal.ofReal (paretoScaleLoss m z ^ (3 / 2 : ℝ)) ≤
          ENNReal.ofReal (z ^ (3 / 2 : ℝ)) := by
        filter_upwards [hae_one] with z hz
        have hz0 : 0 ≤ z := le_trans zero_le_one hz
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hnonneg m z) ?_ (by norm_num))
        rw [paretoScaleLoss_def, max_eq_left hz0]
        exact mul_le_of_le_one_left hz0 (hcoeff_le_one m)
      have hnn_zp : 0 ≤ᵐ[P] fun z : ℝ ↦ z ^ (3 / 2 : ℝ) :=
        hae_one.mono fun z hz ↦ Real.rpow_nonneg (le_trans zero_le_one hz) _
      calc
        ∫⁻ z, ENNReal.ofReal (paretoScaleLoss m z ^ (3 / 2 : ℝ)) ∂P
            ≤ ∫⁻ z, ENNReal.ofReal (z ^ (3 / 2 : ℝ)) ∂P := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (∫ z, z ^ (3 / 2 : ℝ) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hzp_int hnn_zp).symm
        _ = ENNReal.ofReal 4 := by rw [hzp_val]
    exact lt_of_le_of_lt hub ENNReal.ofReal_lt_top
  have hRad_lt : populationRademacherENN n P paretoScaleLoss < ⊤ := by
    rw [populationRademacherENN_def]
    have hid_int : Integrable id P :=
      (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one zero_lt_two).mpr one_lt_two
    have hmax_ae : (fun z : ℝ ↦ max z 0) =ᵐ[P] id :=
      hae_one.mono fun z hz ↦ max_eq_left (le_trans zero_le_one hz)
    have hmax_int : Integrable (fun z : ℝ ↦ max z 0) P := hid_int.congr hmax_ae.symm
    have hemp_max_int : Integrable
        (fun x : Fin n → ℝ ↦ ProbabilityTheory.empiricalExpectation x (fun z ↦ max z 0))
        (Measure.pi fun _ : Fin n ↦ P) :=
      ProbabilityTheory.integrable_empiricalExpectation (fun k ↦ measurable_pi_apply k)
        (fun k ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) k).map_eq) hmax_int
    have hemp_max_nn : ∀ x : Fin n → ℝ,
        0 ≤ ProbabilityTheory.empiricalExpectation x (fun z ↦ max z 0) := fun x ↦ by
      rw [ProbabilityTheory.empiricalExpectation_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun k _ ↦ le_max_right _ _)
    have hpt_le : ∀ x : Fin n → ℝ,
        (empiricalRademacherEReal paretoScaleLoss x).toENNReal ≤
          ENNReal.ofReal (ProbabilityTheory.empiricalExpectation x (fun z ↦ max z 0)) :=
      fun x ↦ by
        let B : ℝ := ProbabilityTheory.empiricalExpectation x (fun z ↦ max z 0)
        have herad_le : empiricalRademacherEReal paretoScaleLoss x ≤ ((B : ℝ) : EReal) := by
          rw [empiricalRademacherEReal_def]
          have hsum_le : ∑ ε : Fin n → ℤˣ,
              (⨆ m : ℕ, (((n : ℝ)⁻¹ * ∑ k : Fin n,
                ((ε k : ℤ) : ℝ) * paretoScaleLoss m (x k) : ℝ) : EReal)) ≤
              ∑ _ε : Fin n → ℤˣ, ((B : ℝ) : EReal) := by
            refine Finset.sum_le_sum fun ε _ ↦ iSup_le fun m ↦ EReal.coe_le_coe_iff.mpr ?_
            dsimp only [B]
            rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            have hle1 : paretoScaleLoss m (x k) ≤ max (x k) 0 :=
              mul_le_of_le_one_left (le_max_right _ _) (hcoeff_le_one m)
            rcases Int.units_eq_one_or (ε k) with hε | hε
            · simp only [hε, Units.val_one, Int.cast_one, one_mul]
              exact hle1
            · simp only [hε, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
                one_mul]
              linarith [hnonneg m (x k), le_max_right (x k) 0]
          calc
            (((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ : ℝ) : EReal) *
                ∑ ε : Fin n → ℤˣ, (⨆ m : ℕ, (((n : ℝ)⁻¹ * ∑ k : Fin n,
                  ((ε k : ℤ) : ℝ) * paretoScaleLoss m (x k) : ℝ) : EReal))
                ≤ (((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ : ℝ) : EReal) *
                    ∑ _ε : Fin n → ℤˣ, ((B : ℝ) : EReal) := by
              gcongr
            _ = ((B : ℝ) : EReal) := by
              rw [sum_coe_real_toEReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← EReal.coe_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
        exact (EReal.toENNReal_le_toENNReal herad_le).trans_eq (EReal.real_coe_toENNReal B)
    have hlin_lt : ∫⁻ x : Fin n → ℝ,
        ENNReal.ofReal (ProbabilityTheory.empiricalExpectation x (fun z ↦ max z 0))
          ∂(Measure.pi fun _ : Fin n ↦ P) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hemp_max_int (ae_of_all _ hemp_max_nn)]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (lintegral_mono hpt_le) hlin_lt
  exact ⟨hinj, hnmem2, hMp_pos, hMp_lt, hRad_lt,
    fun δ hδ ↦ uniform_risk_bound_confidence hmeas hnonneg (by norm_num) (by norm_num)
      hMp_pos hMp_lt hRad_lt hδ⟩

end ParetoNonVacuity

end Papers.arxiv_2610_21103

end

end
