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

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.LargeDeviations.HoeffdingSupermartingale
public import PaperLib.Probability.LargeDeviations.SequentialDeviation
public import Papers.arxiv_2609_27766.MasterPrinciple

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Rung 3 and Rung 3': Wealth Floor, Conditional Variance, and Bernstein Moments

Formalizes Section 4.3 and Appendices A.5 (`lem:elem`) and A.7 (`lem:floor-bernstein`, proofs of
`cor:rung3` and Rung 3') of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from
Lower-Tail Hypotheses* (`arXiv:2609.27766v1`):

* `lem:elem`: `bennettQuot_properties`, `bennett_scaled_quot_le`.
* `hyp:freedman`: `IsFreedmanHyp`, `freedman_secondMoment_of_variance_bias`.
* `cor:rung3`: `rung3Majorant`, `isMajorant_rung3`, `rung3AggFn`, `rung3OptTilt`, `rateFun_rung3`,
  `rung3_typeII_bound`.
* `lem:floor-bernstein` & `rem:rung3prime`: `IsBernsteinMomentsHyp`,
  `isBernsteinMomentsHyp_of_isFreedmanHyp`, `rung3PrimeMajorant`, `isMajorant_rung3Prime`,
  `rateFun_rung3Prime`, `rung3Prime_typeII_bound`.
* `rem:dichotomy`, `rem:fgl`, `ex:clipping`: `rung3_homogeneous_bernstein_bound`,
  `rung3_fanGramaLiu_bound`, `clippedBet`, `isBettingSequence_clippedBet`, `clippedBet_cramer`,
  `clippedBet_crash_tail`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Private conditional-expectation and single-horizon helpers -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma condLExp_ofReal_ae_eq_ofReal_condExp {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf : Integrable f P) (hnn : 0 ≤ᵐ[P] f) :
    P⁻[fun ω ↦ ENNReal.ofReal (f ω) | m] =ᵐ[P] fun ω ↦ ENNReal.ofReal (P[f | m] ω) := by
  refine (ae_eq_condLExp hm P _ (ENNReal.measurable_ofReal.comp
    stronglyMeasurable_condExp.measurable) fun s hs ↦ ?_).symm
  have hce_nn : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg hnn
  change ∫⁻ ω in s, ENNReal.ofReal (P[f | m] ω) ∂P = ∫⁻ ω in s, ENNReal.ofReal (f ω) ∂P
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae hce_nn),
    setIntegral_condExp hm hf hs,
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hnn)]

private lemma measurable_logExcessPos {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : ∀ n, Measurable[ℱ n] (c n)) (n : ℕ) :
    Measurable (logExcessPos E c n) := by
  have hEq : logExcessPos E c n =
      fun ω ↦ (max (logIncrement E n ω - (c n ω : EReal)) 0).toENNReal :=
    funext fun ω ↦ logExcessPos_def E c n ω
  rw [hEq]
  have hL : Measurable (logIncrement E n) :=
    (measurable_logIncrement hE n).mono (ℱ.le (n + 1)) le_rfl
  have hc' : Measurable (c n) := (hc n).mono (ℱ.le n) le_rfl
  exact measurable_ereal_toENNReal.comp
    ((hL.sub (measurable_coe_real_ereal.comp hc')).max measurable_const)

private lemma measurable_logExcessNeg {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : ∀ n, Measurable[ℱ n] (c n)) (n : ℕ) :
    Measurable (logExcessNeg E c n) := by
  have hEq : logExcessNeg E c n =
      fun ω ↦ (max ((c n ω : EReal) - logIncrement E n ω) 0).toENNReal :=
    funext fun ω ↦ logExcessNeg_def E c n ω
  rw [hEq]
  have hL : Measurable (logIncrement E n) :=
    (measurable_logIncrement hE n).mono (ℱ.le (n + 1)) le_rfl
  have hc' : Measurable (c n) := (hc n).mono (ℱ.le n) le_rfl
  exact measurable_ereal_toENNReal.comp
    (((measurable_coe_real_ereal.comp hc').sub hL).max measurable_const)

private lemma condLExp_fun_add_left {P : Measure Ω} {m : MeasurableSpace Ω}
    {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) :
    P⁻[fun ω ↦ X ω + Y ω | m] =ᵐ[P] fun ω ↦ P⁻[X | m] ω + P⁻[Y | m] ω :=
  condLExp_add_left Y hX

private lemma condLExp_fun_const_mul {P : Measure Ω} {m : MeasurableSpace Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (a : ℝ≥0∞) :
    P⁻[fun ω ↦ a * X ω | m] =ᵐ[P] fun ω ↦ a * P⁻[X | m] ω :=
  condLExp_smul X hX a

private lemma condLExp_fun_mul_left {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {G X : Ω → ℝ≥0∞}
    (hG : Measurable[m] G) (hX : AEMeasurable X P) :
    P⁻[fun ω ↦ G ω * X ω | m] =ᵐ[P] fun ω ↦ G ω * P⁻[X | m] ω :=
  TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm hG hX

private lemma single_horizon_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    {t : ℕ} {Ct : ℝ} {Ψt : ℝ → ℝ≥0∞} (hΨ0 : Ψt 0 = 0)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hΨt : ∀ s, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, ψ k s ω ≤ Ψt s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        expNegRate (rateFun sMax Ψt (max (Ct - Real.log (1 / α)) 0)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hCt0 : Ct ≤ 0 := by
      have hne : (ae P₁).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P₁)
      obtain ⟨ω, hω⟩ := hCt.exists
      simpa using hω
    have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
    rw [max_eq_right (by linarith), rateFun_zero, expNegRate_zero]
    refine ⟨sequentialTypeII_le_fixedHorizonTypeII P₁ E 0 hα0 hα1, ?_⟩
    rw [fixedHorizonTypeII_def, measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  · have h0t : (0 : ℕ) ≠ t := ht_pos.ne
    let C' : ℕ → ℝ := fun k ↦ if k = t then Ct else 0
    let Ψ' : ℕ → ℝ → ℝ≥0∞ := fun k s ↦
      if k = 0 then 0 else if k = t then Ψt s else if s = 0 then 0 else ⊤
    have hΨ'0 : ∀ k, Ψ' k 0 = 0 := fun k ↦ by
      dsimp [Ψ']
      by_cases hk0 : k = 0
      · simp [hk0]
      · by_cases hkt : k = t <;> simp [hk0, hkt, hΨ0]
    have hagg : IsCombinedAggregate c sMax ψ C' Ψ' P₁ := by
      refine isCombinedAggregate_iff.mpr ⟨by simp [C', h0t], fun _ ↦ by simp [Ψ'], hΨ'0,
        fun k s hs0 hsMax ↦ ?_⟩
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · refine ae_of_all _ fun ω ↦ ?_
        have hψz : ∑ j ∈ Finset.range k, ψ j 0 ω = 0 :=
          Finset.sum_eq_zero fun j _ ↦ (isMajorant_iff.mp hψ).2.2.1 j ω
        simp [hψz, hΨ'0 k]
      · by_cases hk0 : k = 0
        · subst hk0; simp [C', Ψ', h0t]
        · by_cases hkt : k = t
          · subst hkt
            filter_upwards [hCt, hΨt s hs0 hsMax] with ω hCω hΨω
            simp only [C', Ψ', hk0, ↓reduceIte]
            exact mul_le_mul'
              (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCω hs0)))
              (EReal.expOrderIso.monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hΨω))
          · refine ae_of_all _ fun ω ↦ ?_
            have hΨtop : Ψ' k s = ⊤ := by simp [Ψ', hk0, hkt, hs_pos.ne']
            rw [hΨtop, EReal.coe_ennreal_top, EReal.exp_top,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
            exact le_top
    have hres := master_typeII_bound_of_combined hE hE_lt hc hψ hagg t hα0 hα1
    have hCeq : deviation C' α t = max (Ct - Real.log (1 / α)) 0 := by simp [deviation_def, C']
    have hΨeq : Ψ' t = Ψt := by ext s; simp [Ψ', ht_pos.ne']
    rwa [hCeq, hΨeq] at hres

private lemma ae_condLExp_logExcessPos_lt_top {E : ℕ → Ω → ℝ≥0∞} {c w : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {n : ℕ} (hE_pos : ∀ᵐ ω ∂P₁, 0 < E n ω) (hE_lt : ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hw : P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (w n ω)) :
    ∀ᵐ ω ∂P₁, P₁⁻[logExcessPos E c n | ℱ n] ω < ⊤ := by
  have hle : logExcessPos E c n ≤ᵐ[P₁]
      fun ω ↦ (1 : ℝ≥0∞) + ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) := by
    filter_upwards [hE_pos, hE_lt] with ω hpos hlt
    rw [logExcessPos_of_pos_lt_top hpos hlt, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (logIncrementReal E n ω - c n ω - 1)])
  have hmono := condLExp_mono (mΩ := ℱ n) hle
  have hadd := condLExp_fun_add_left (m := ℱ n) (P := P₁) (X := fun _ ↦ (1 : ℝ≥0∞))
    (Y := fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2)) aemeasurable_const
  filter_upwards [hmono, hadd, hw] with ω h1 h2 h3
  have h1' : P₁⁻[fun _ ↦ (1 : ℝ≥0∞) | ℱ n] ω = 1 := by
    simp [condLExp_const (hm := ℱ.le n) P₁ 1]
  have h4 : P₁⁻[logExcessPos E c n | ℱ n] ω ≤ 1 + ENNReal.ofReal (w n ω) :=
    (h1.trans_eq (by rw [h2, h1'])).trans (add_le_add_right h3 1)
  exact lt_of_le_of_lt h4 (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

end Helpers

/-! ### Monotonicity of the Bennett quotient (`lem:elem`) -/

section BennettQuotient

/-- **Monotonicity of the Bennett quotient** (`lem:elem`): `g(z) = (e^z - z - 1) / z^2`
(`g(0) = 1 / 2`) is continuous, strictly positive, and strictly increasing on `ℝ`, and satisfies
`g(s y) ≤ g(s b)` whenever `0 ≤ s` and `y ≤ b`. -/
theorem bennettQuot_properties :
    Continuous ProbabilityTheory.bennettQuot ∧
      (∀ z : ℝ, 0 < ProbabilityTheory.bennettQuot z) ∧
      StrictMono ProbabilityTheory.bennettQuot ∧
      ∀ {s y b : ℝ}, 0 ≤ s → y ≤ b →
        ProbabilityTheory.bennettQuot (s * y) ≤ ProbabilityTheory.bennettQuot (s * b) :=
  ⟨ProbabilityTheory.continuous_bennettQuot,
    ProbabilityTheory.bennettQuot_pos,
    ProbabilityTheory.strictMono_bennettQuot,
    fun hs hyb ↦ ProbabilityTheory.bennettQuot_mul_le hs hyb⟩

/-- Scaled quotient consequence of `lem:elem`: for `0 ≤ s`, `y ≤ b`, `y ≠ 0`, and `b ≠ 0`,
`(exp (s * y) - s * y - 1) / y ^ 2 ≤ (exp (s * b) - s * b - 1) / b ^ 2`. -/
theorem bennett_scaled_quot_le {s y b : ℝ} (hs : 0 ≤ s) (hyb : y ≤ b)
    (hy : y ≠ 0) (hb : b ≠ 0) :
    (Real.exp (s * y) - s * y - 1) / y ^ 2 ≤ (Real.exp (s * b) - s * b - 1) / b ^ 2 := by
  have hrew : ∀ u : ℝ, u ≠ 0 →
      (Real.exp (s * u) - s * u - 1) / u ^ 2 = s ^ 2 * ProbabilityTheory.bennettQuot (s * u) := by
    intro u hu
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · rw [ProbabilityTheory.bennettQuot_of_ne_zero (mul_ne_zero hs_pos.ne' hu),
        ProbabilityTheory.bennettPhi_def]
      field_simp [hs_pos.ne', hu]
      ring
  rw [hrew y hy, hrew b hb]
  exact mul_le_mul_of_nonneg_left (ProbabilityTheory.bennettQuot_mul_le hs hyb) (sq_nonneg s)

end BennettQuotient

/-! ### Wealth floor and conditional variance (`hyp:freedman`) -/

section FreedmanHypothesis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Wealth floor and conditional variance** (`hyp:freedman`, `eq:h3`): predictable sequences
`b_n > 0` and `w_n ≥ 0` such that `P₁`-a.s. `exp (c_n - b_n) ≤ E_n` (equivalently
`c_n - b_n ≤ L_n`) and `E_{P₁}[(L_n - c_n)^2 | ℱ_n] ≤ w_n`. -/
def IsFreedmanHyp (E : ℕ → Ω → ℝ≥0∞) (c b w : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) : Prop :=
  (∀ n : ℕ, Measurable[ℱ n] (b n)) ∧
    (∀ n : ℕ, Measurable[ℱ n] (w n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 < b n ω) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w n ω) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂P₁, ENNReal.ofReal (Real.exp (c n ω - b n ω)) ≤ E n ω) ∧
    (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (w n ω))

/-- Definitional unfolding of `IsFreedmanHyp`. -/
theorem isFreedmanHyp_def (E : ℕ → Ω → ℝ≥0∞) (c b w : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) :
    IsFreedmanHyp E c b w ℱ P₁ =
      ((∀ n : ℕ, Measurable[ℱ n] (b n)) ∧
        (∀ n : ℕ, Measurable[ℱ n] (w n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 < b n ω) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w n ω) ∧
        (∀ n : ℕ, ∀ᵐ ω ∂P₁, ENNReal.ofReal (Real.exp (c n ω - b n ω)) ≤ E n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
          fun ω ↦ ENNReal.ofReal (w n ω))) := by
  rfl

/-- Characterization of `IsFreedmanHyp`. -/
@[simp]
theorem isFreedmanHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} :
    IsFreedmanHyp E c b w ℱ P₁ ↔
      (∀ n : ℕ, Measurable[ℱ n] (b n)) ∧
        (∀ n : ℕ, Measurable[ℱ n] (w n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 < b n ω) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w n ω) ∧
        (∀ n : ℕ, ∀ᵐ ω ∂P₁, ENNReal.ofReal (Real.exp (c n ω - b n ω)) ≤ E n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
          fun ω ↦ ENNReal.ofReal (w n ω)) := by
  rfl

/-- The wealth floor of `IsFreedmanHyp` implies `0 < E n` `P₁`-a.s. -/
theorem IsFreedmanHyp.ae_pos {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} (hF : IsFreedmanHyp E c b w ℱ P₁) (n : ℕ) :
    ∀ᵐ ω ∂P₁, 0 < E n ω := by
  filter_upwards [(isFreedmanHyp_iff.mp hF).2.2.2.2.1 n] with ω hω
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hω

/-- Equivalence of the wealth floor `exp (c_n - b_n) ≤ E_n` with `c_n - b_n ≤ L_n` on
`{E_n < ∞}`. -/
theorem wealth_floor_iff_logIncrementReal {E : ℕ → Ω → ℝ≥0∞} {c b : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hlt : E n ω < ⊤) :
    ENNReal.ofReal (Real.exp (c n ω - b n ω)) ≤ E n ω ↔
      0 < E n ω ∧ c n ω - b n ω ≤ logIncrementReal E n ω := by
  constructor
  · intro h
    have hpos : 0 < E n ω := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) h
    refine ⟨hpos, ?_⟩
    rw [← ofReal_exp_logIncrementReal hpos hlt] at h
    exact Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h)
  · rintro ⟨hpos, hle⟩
    rw [← ofReal_exp_logIncrementReal hpos hlt]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)

/-- Extracting the log-increment floor `c_n - b_n ≤ L_n` `P₁`-a.s. from `IsFreedmanHyp`. -/
theorem IsFreedmanHyp.ae_floor_logIncrementReal {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hF : IsFreedmanHyp E c b w ℱ P₁) {n : ℕ}
    (hE_lt : ∀ᵐ ω ∂P₁, E n ω < ⊤) :
    ∀ᵐ ω ∂P₁, c n ω - b n ω ≤ logIncrementReal E n ω := by
  filter_upwards [(isFreedmanHyp_iff.mp hF).2.2.2.2.1 n, hE_lt] with ω hfl hlt
  exact ((wealth_floor_iff_logIncrementReal hlt).mp hfl).2

/-- **Variance-plus-bias admissibility** (discussion after `hyp:freedman`): if
`P₁[(L_n - P₁[L_n | ℱ_n])^2 | ℱ_n] ≤ v_n` and `c_n ≤ P₁[L_n | ℱ_n] ≤ c̄_n` `P₁`-a.s., then
`w_n = v_n + (c̄_n - c_n)^2` dominates the anchored conditional second moment
`P₁⁻[(L_n - c_n)^2 | ℱ_n]`. -/
theorem freedman_secondMoment_of_variance_bias {E : ℕ → Ω → ℝ≥0∞} {c v cBar : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {n : ℕ}
    (hc_m : Measurable[ℱ n] (c n))
    (hL_L2 : MemLp (logIncrementReal E n) 2 P₁) (hc_L2 : MemLp (c n) 2 P₁)
    (hvar : P₁[fun ω ↦ (logIncrementReal E n ω - P₁[logIncrementReal E n | ℱ n] ω) ^ 2 | ℱ n]
      ≤ᵐ[P₁] v n)
    (hlo : c n ≤ᵐ[P₁] P₁[logIncrementReal E n | ℱ n])
    (hhi : P₁[logIncrementReal E n | ℱ n] ≤ᵐ[P₁] cBar n) :
    P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (v n ω + (cBar n ω - c n ω) ^ 2) := by
  let L : Ω → ℝ := logIncrementReal E n
  let m : Ω → ℝ := P₁[L | ℱ n]
  have hm_L2 : MemLp m 2 P₁ := hL_L2.condExp one_le_two
  have hL_int : Integrable L P₁ := hL_L2.integrable one_le_two
  have hm_int : Integrable m P₁ := hm_L2.integrable one_le_two
  have hLm_L2 : MemLp (fun ω ↦ L ω - m ω) 2 P₁ := hL_L2.sub hm_L2
  have hmc_L2 : MemLp (fun ω ↦ m ω - c n ω) 2 P₁ := hm_L2.sub hc_L2
  have hLc_L2 : MemLp (fun ω ↦ L ω - c n ω) 2 P₁ := hL_L2.sub hc_L2
  have hcross_int : Integrable (fun ω ↦ 2 * (m ω - c n ω) * (L ω - m ω)) P₁ := by
    simpa [mul_assoc] using (hmc_L2.integrable_mul hLm_L2).const_mul (2 : ℝ)
  have hmc_meas : StronglyMeasurable[ℱ n] (fun ω ↦ 2 * (m ω - c n ω)) :=
    (stronglyMeasurable_condExp.sub hc_m.stronglyMeasurable).const_mul 2
  have hmc2_meas : StronglyMeasurable[ℱ n] (fun ω ↦ (m ω - c n ω) ^ 2) :=
    (stronglyMeasurable_condExp.sub hc_m.stronglyMeasurable).pow 2
  have hcross_zero : P₁[fun ω ↦ 2 * (m ω - c n ω) * (L ω - m ω) | ℱ n] =ᵐ[P₁] 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hmc_meas hcross_int (hL_int.sub hm_int)
    have hLm0 : P₁[fun ω ↦ L ω - m ω | ℱ n] =ᵐ[P₁] 0 := by
      have hsub := condExp_sub hL_int hm_int (ℱ n)
      have hself : P₁[m | ℱ n] = m :=
        condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp hm_int
      filter_upwards [hsub] with ω hω
      change P₁[L - m | ℱ n] ω = 0
      rw [hω, Pi.sub_apply, hself, sub_self]
    filter_upwards [hpull, hLm0] with ω hp h0
    have hp' : P₁[fun ω' ↦ 2 * (m ω' - c n ω') * (L ω' - m ω') | ℱ n] ω =
        2 * (m ω - c n ω) * P₁[fun ω' ↦ L ω' - m ω' | ℱ n] ω := hp
    have h0' : P₁[fun ω' ↦ L ω' - m ω' | ℱ n] ω = 0 := h0
    change P₁[fun ω' ↦ 2 * (m ω' - c n ω') * (L ω' - m ω') | ℱ n] ω = 0
    rw [hp', h0', mul_zero]
  have hexpand : (fun ω ↦ (L ω - c n ω) ^ 2) =
      (fun ω ↦ (L ω - m ω) ^ 2) +
        ((fun ω ↦ 2 * (m ω - c n ω) * (L ω - m ω)) + fun ω ↦ (m ω - c n ω) ^ 2) := by
    ext ω; simp only [Pi.add_apply]; ring
  have hce_eq : P₁[fun ω ↦ (L ω - c n ω) ^ 2 | ℱ n] =ᵐ[P₁]
      fun ω ↦ P₁[fun ω' ↦ (L ω' - m ω') ^ 2 | ℱ n] ω + (m ω - c n ω) ^ 2 := by
    rw [hexpand]
    have h1 := condExp_add hLm_L2.integrable_sq (hcross_int.add hmc_L2.integrable_sq) (ℱ n)
    have h2 := condExp_add hcross_int hmc_L2.integrable_sq (ℱ n)
    have h3 : P₁[fun ω ↦ (m ω - c n ω) ^ 2 | ℱ n] = fun ω ↦ (m ω - c n ω) ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le n) hmc2_meas hmc_L2.integrable_sq
    filter_upwards [h1, h2, hcross_zero] with ω ha hb hz
    have hz' : P₁[fun ω' ↦ 2 * (m ω' - c n ω') * (L ω' - m ω') | ℱ n] ω = 0 := hz
    simp only [Pi.add_apply] at ha hb
    rw [ha, hb, h3, hz', zero_add]
  have hbridge := condLExp_ofReal_ae_eq_ofReal_condExp (ℱ.le n) hLc_L2.integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)
  filter_upwards [hbridge, hce_eq, hvar, hlo, hhi] with ω hb hce hv hloω hhiω
  rw [hb, hce]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbias : (m ω - c n ω) ^ 2 ≤ (cBar n ω - c n ω) ^ 2 := by
    have h1 : 0 ≤ m ω - c n ω := sub_nonneg.mpr hloω
    have h2 : m ω - c n ω ≤ cBar n ω - c n ω := sub_le_sub_right hhiω _
    nlinarith
  linarith

end FreedmanHypothesis

/-! ### Rung 3: Bennett/Freedman majorant, exact rate, and type-II bound (`cor:rung3`) -/

section RungThree

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Rung 3 predictable Bennett/Freedman majorant (`eq:maj-rung3`):
`ψ_n(s) = w_n / b_n^2 * (exp (s * b_n) - s * b_n - 1)`. -/
noncomputable def rung3Majorant (w b : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (w n ω / b n ω ^ 2 * (Real.exp (s * b n ω) - s * b n ω - 1))

/-- Definitional unfolding of `rung3Majorant`. -/
theorem rung3Majorant_def (w b : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung3Majorant w b n s ω =
      ENNReal.ofReal (w n ω / b n ω ^ 2 * (Real.exp (s * b n ω) - s * b n ω - 1)) := by
  rfl

/-- At `s = 0`, `rung3Majorant` vanishes. -/
@[simp]
theorem rung3Majorant_zero (w b : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rung3Majorant w b n 0 ω = 0 := by
  simp [rung3Majorant_def]

/-- **Rung 3 majorant** (`cor:rung3`, `eq:maj-rung3`): under a drift certificate and
`IsFreedmanHyp`, `rung3Majorant w b` is a predictable majorant on `sMax = ⊤`. -/
theorem isMajorant_rung3 {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hF : IsFreedmanHyp E c b w ℱ P₁) :
    IsMajorant E c ⊤ (rung3Majorant w b) ℱ P₁ := by
  obtain ⟨hb_m, hw_m, hb_pos, hw_nn, _, hw_bd⟩ := isFreedmanHyp_iff.mp hF
  refine isMajorant_of_anchoredCondMGF_le ENNReal.zero_lt_top (fun n s _ _ ↦ ?_)
    (fun n ω ↦ rung3Majorant_zero w b n ω) (fun n s hs0 _ ↦ ?_)
  · exact ENNReal.measurable_ofReal.comp
      (((hw_m n).div ((hb_m n).pow_const 2)).mul
        (((Real.measurable_exp.comp (measurable_const.mul (hb_m n))).sub
          (measurable_const.mul (hb_m n))).sub measurable_const))
  · have hE_pos := hF.ae_pos n
    have hfl := hF.ae_floor_logIncrementReal (hE_lt n)
    have hEmeas : Measurable (E n) := (hE n).mono (ℱ.le (n + 1)) le_rfl
    have hLmeas : Measurable (logIncrementReal E n) :=
      (measurable_logIncrementReal hE n).mono (ℱ.le (n + 1)) le_rfl
    have hcmeas : Measurable (c n) := (hc.measurable_pred n).mono (ℱ.le n) le_rfl
    let k : Ω → ℝ := fun ω ↦ (Real.exp (s * b n ω) - 1 - s * b n ω) / b n ω ^ 2
    have hk_m : Measurable[ℱ n] k :=
      (((Real.measurable_exp.comp (measurable_const.mul (hb_m n))).sub measurable_const).sub
        (measurable_const.mul (hb_m n))).div ((hb_m n).pow_const 2)
    have hk_nn : ∀ ω, 0 ≤ k ω := fun ω ↦ by
      have h := ProbabilityTheory.bennettPhi_nonneg (s * b n ω)
      rw [ProbabilityTheory.bennettPhi_def] at h
      exact div_nonneg h (sq_nonneg _)
    have hpt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s) +
          ENNReal.ofReal s * logExcessPos E c n ω) ≤ᵐ[P₁]
        (fun ω ↦ (1 : ℝ≥0∞) + ENNReal.ofReal s * logExcessNeg E c n ω +
          ENNReal.ofReal (k ω) * ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2)) := by
      filter_upwards [hE_pos, hE_lt n, hfl] with ω hpos hlt hfloor
      rw [rpow_neg_eq_ofReal_exp_logIncrementReal hpos hlt s,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        logExcessPos_of_pos_lt_top hpos hlt, logExcessNeg_of_pos_lt_top hpos hlt]
      set Y : ℝ := c n ω - logIncrementReal E n ω
      have harg : s * c n ω + -s * logIncrementReal E n ω = s * Y := by dsimp [Y]; ring
      rw [harg, show ENNReal.ofReal (logIncrementReal E n ω - c n ω) =
          ENNReal.ofReal (max (-Y) 0) by simp [Y, ENNReal.ofReal_max],
        show ENNReal.ofReal (c n ω - logIncrementReal E n ω) =
          ENNReal.ofReal (max Y 0) by simp [Y, ENNReal.ofReal_max],
        show (logIncrementReal E n ω - c n ω) ^ 2 = Y ^ 2 by dsimp [Y]; ring,
        ← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_add (Real.exp_nonneg _)
          (mul_nonneg hs0 (le_max_right _ _)),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hs0, ← ENNReal.ofReal_mul (hk_nn ω),
        ← ENNReal.ofReal_add zero_le_one (mul_nonneg hs0 (le_max_right _ _)),
        ← ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg hs0 (le_max_right _ _)))
          (mul_nonneg (hk_nn ω) (sq_nonneg Y))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hben := ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi
        (hb_pos n ω) hs0 (by linarith : Y ≤ b n ω)
      rw [ProbabilityTheory.bennettPhi_def] at hben
      have hsplit : Y = max Y 0 - max (-Y) 0 := by
        rcases le_total 0 Y with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      linarith [show Real.exp (s * Y) ≤ 1 + s * (max Y 0 - max (-Y) 0) + k ω * Y ^ 2 from by
        simpa [k, ← hsplit] using hben]
    have hX1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)) P₁ :=
      ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul hcmeas))).mul (hEmeas.pow_const (-s))).aemeasurable
    have hX2 : AEMeasurable (fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2)) P₁ :=
      (ENNReal.measurable_ofReal.comp ((hLmeas.sub hcmeas).pow_const 2)).aemeasurable
    have hneg_m : AEMeasurable (logExcessNeg E c n) P₁ :=
      (measurable_logExcessNeg hE hc.measurable_pred n).aemeasurable
    have hpos_m : AEMeasurable (logExcessPos E c n) P₁ :=
      (measurable_logExcessPos hE hc.measurable_pred n).aemeasurable
    have hmono := condLExp_mono (mΩ := ℱ n) hpt
    have hlhs := condLExp_fun_add_left (m := ℱ n) (P := P₁)
      (Y := fun ω ↦ ENNReal.ofReal s * logExcessPos E c n ω) hX1
    have hlhs_s := condLExp_fun_const_mul (m := ℱ n) (P := P₁) hpos_m (ENNReal.ofReal s)
    have hrhs1 := condLExp_fun_add_left (m := ℱ n) (P := P₁)
      (X := fun ω ↦ (1 : ℝ≥0∞) + ENNReal.ofReal s * logExcessNeg E c n ω)
      (Y := fun ω ↦ ENNReal.ofReal (k ω) * ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2))
      (aemeasurable_const.add (aemeasurable_const.mul hneg_m))
    have hrhs2 := condLExp_fun_add_left (m := ℱ n) (P := P₁)
      (X := fun _ ↦ (1 : ℝ≥0∞)) (Y := fun ω ↦ ENNReal.ofReal s * logExcessNeg E c n ω)
      aemeasurable_const
    have hrhs_s := condLExp_fun_const_mul (m := ℱ n) (P := P₁) hneg_m (ENNReal.ofReal s)
    have hrhs_k := condLExp_fun_mul_left (G := fun ω ↦ ENNReal.ofReal (k ω)) (ℱ.le n)
      (ENNReal.measurable_ofReal.comp hk_m) hX2
    have hpos_fin := ae_condLExp_logExcessPos_lt_top hE_pos (hE_lt n) (hw_bd n)
    filter_upwards [hmono, hlhs, hlhs_s, hrhs1, hrhs2, hrhs_s, hrhs_k,
      (isDriftCertificate_iff.mp hc).2.2 n, hw_bd n, hpos_fin] with
        ω hm hl hls hr1 hr2 hrs hrk hdrift hwω hfin
    have h1' : P₁⁻[fun _ ↦ (1 : ℝ≥0∞) | ℱ n] ω = 1 := by
      simp [condLExp_const (hm := ℱ.le n) P₁ 1]
    have hstep : anchoredCondMGF P₁ ℱ E c n s ω +
        ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω ≤
        1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
          ENNReal.ofReal (k ω) * ENNReal.ofReal (w n ω) := by
      calc
        anchoredCondMGF P₁ ℱ E c n s ω + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω
            = P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * c n ω')) * E n ω' ^ (-s) +
                ENNReal.ofReal s * logExcessPos E c n ω' | ℱ n] ω := by
              rw [anchoredCondMGF_def, hl, hls]
        _ ≤ 1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
              ENNReal.ofReal (k ω) *
                P₁⁻[fun ω' ↦ ENNReal.ofReal ((logIncrementReal E n ω' - c n ω') ^ 2) | ℱ n] ω := by
              exact hm.trans_eq (by rw [hr1, hr2, h1', hrs, hrk])
        _ ≤ 1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
              ENNReal.ofReal (k ω) * ENNReal.ofReal (w n ω) :=
              add_le_add_right (mul_le_mul_right hwω _) _
    have hcomb : anchoredCondMGF P₁ ℱ E c n s ω +
        ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω ≤
        (1 + ENNReal.ofReal (k ω * w n ω)) +
          ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω := by
      calc
        anchoredCondMGF P₁ ℱ E c n s ω + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω
            ≤ 1 + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω +
                ENNReal.ofReal (k ω * w n ω) := by
              rw [ENNReal.ofReal_mul (hk_nn ω)]
              exact hstep.trans (add_le_add_left (add_le_add_right (mul_le_mul_right hdrift _) 1) _)
        _ = (1 + ENNReal.ofReal (k ω * w n ω)) +
              ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω := by ring
    have hmgf_le : anchoredCondMGF P₁ ℱ E c n s ω ≤ 1 + ENNReal.ofReal (k ω * w n ω) :=
      (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)).mp hcomb
    have hkw_eq : k ω * w n ω =
        w n ω / b n ω ^ 2 * (Real.exp (s * b n ω) - s * b n ω - 1) := by dsimp [k]; ring
    have hkw_nn : 0 ≤ k ω * w n ω := mul_nonneg (hk_nn ω) (hw_nn n ω)
    calc
      anchoredCondMGF P₁ ℱ E c n s ω ≤ ENNReal.ofReal (1 + k ω * w n ω) := by
            rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hkw_nn] at hmgf_le
      _ ≤ ENNReal.ofReal (Real.exp (k ω * w n ω)) :=
            ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (k ω * w n ω)])
      _ = EReal.exp (rung3Majorant w b n s ω : EReal) := by
            rw [rung3Majorant_def, ← hkw_eq, EReal.coe_ennreal_ofReal, max_eq_left hkw_nn,
              EReal.exp_coe]

/-- Deterministic Bennett/Freedman aggregate function
`Ψ(s) = W / B^2 * (exp (s * B) - s * B - 1)`. -/
noncomputable def rung3AggFn (W B s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (W / B ^ 2 * (Real.exp (s * B) - s * B - 1))

/-- Definitional unfolding of `rung3AggFn`. -/
theorem rung3AggFn_def (W B s : ℝ) :
    rung3AggFn W B s = ENNReal.ofReal (W / B ^ 2 * (Real.exp (s * B) - s * B - 1)) := by
  rfl

/-- At `s = 0`, `rung3AggFn` vanishes. -/
@[simp]
theorem rung3AggFn_zero (W B : ℝ) : rung3AggFn W B 0 = 0 := by
  simp [rung3AggFn_def]

/-- Aggregation step of `cor:rung3`: if `0 < B`, `b_k ≤ B` for all `k < t`, and
`∑_{k < t} w_k ≤ W` `P₁`-a.s., then `∑_{k < t} rung3Majorant w b k s ≤ rung3AggFn W B s`
`P₁`-a.s. for every `s ≥ 0`. -/
theorem sum_rung3Majorant_le {b w : ℕ → Ω → ℝ} {P₁ : Measure Ω} {t : ℕ} {W B s : ℝ}
    (hb_pos : ∀ k < t, ∀ ω, 0 < b k ω) (hw_nn : ∀ k < t, ∀ ω, 0 ≤ w k ω)
    (hB_pos : 0 < B) (hs0 : 0 ≤ s)
    (hb_le : ∀ k < t, ∀ᵐ ω ∂P₁, b k ω ≤ B)
    (hw_sum : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, w k ω ≤ W) :
    ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, rung3Majorant w b k s ω ≤ rung3AggFn W B s := by
  have hall : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t, b k ω ≤ B :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hb_le k (Finset.mem_range.mp hk)
  filter_upwards [hall, hw_sum] with ω hbω hwω
  have hterm_nn : ∀ k ∈ Finset.range t,
      0 ≤ w k ω / b k ω ^ 2 * (Real.exp (s * b k ω) - s * b k ω - 1) := fun k hk ↦ by
    have hphi := ProbabilityTheory.bennettPhi_nonneg (s * b k ω)
    rw [ProbabilityTheory.bennettPhi_def] at hphi
    exact mul_nonneg (div_nonneg (hw_nn k (Finset.mem_range.mp hk) ω) (sq_nonneg _)) (by linarith)
  simp_rw [rung3Majorant_def]
  rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn, rung3AggFn_def]
  refine ENNReal.ofReal_le_ofReal ?_
  have hphiB : 0 ≤ (Real.exp (s * B) - s * B - 1) / B ^ 2 := by
    have h := ProbabilityTheory.bennettPhi_nonneg (s * B)
    rw [ProbabilityTheory.bennettPhi_def] at h
    exact div_nonneg (by linarith) (sq_nonneg B)
  calc
    ∑ k ∈ Finset.range t, w k ω / b k ω ^ 2 * (Real.exp (s * b k ω) - s * b k ω - 1)
        = ∑ k ∈ Finset.range t,
            w k ω * ((Real.exp (s * b k ω) - s * b k ω - 1) / b k ω ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ k ∈ Finset.range t, w k ω * ((Real.exp (s * B) - s * B - 1) / B ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (bennett_scaled_quot_le hs0 (hbω k hk) (hb_pos k (Finset.mem_range.mp hk) ω).ne'
              hB_pos.ne') (hw_nn k (Finset.mem_range.mp hk) ω)
    _ = (∑ k ∈ Finset.range t, w k ω) * ((Real.exp (s * B) - s * B - 1) / B ^ 2) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ W * ((Real.exp (s * B) - s * B - 1) / B ^ 2) := mul_le_mul_of_nonneg_right hwω hphiB
    _ = W / B ^ 2 * (Real.exp (s * B) - s * B - 1) := by ring

/-- Optimizing tilt for Rung 3 (`eq:sstar-rung3`): `s* = (1 / B) * log (1 + B * x / W)`. -/
noncomputable def rung3OptTilt (W B x : ℝ) : ℝ :=
  (1 / B) * Real.log (1 + B * x / W)

/-- Definitional unfolding of `rung3OptTilt`. -/
theorem rung3OptTilt_def (W B x : ℝ) :
    rung3OptTilt W B x = (1 / B) * Real.log (1 + B * x / W) := by
  rfl

/-- Exact Rung 3 Legendre rate function (`eq:rate-rung3`), attainment at `rung3OptTilt`, and
Bernstein lower bound: for `0 < W`, `0 < B`, and `0 ≤ x`,
`rateFun ⊤ (rung3AggFn W B) x = ENNReal.ofReal (W / B^2 * bennettRate (B * x / W))`,
attained at `s* = rung3OptTilt W B x`, and
`x^2 / (2 * (W + B * x / 3)) ≤ W / B^2 * bennettRate (B * x / W)`. -/
theorem rateFun_rung3 {W B x : ℝ} (hW : 0 < W) (hB : 0 < B) (hx : 0 ≤ x) :
    rateFun ⊤ (rung3AggFn W B) x =
        ENNReal.ofReal (W / B ^ 2 * ProbabilityTheory.bennettRate (B * x / W)) ∧
      0 ≤ rung3OptTilt W B x ∧
      rung3OptTilt W B x * x - (rung3AggFn W B (rung3OptTilt W B x)).toReal =
        W / B ^ 2 * ProbabilityTheory.bennettRate (B * x / W) ∧
      x ^ 2 / (2 * (W + B * x / 3)) ≤
        W / B ^ 2 * ProbabilityTheory.bennettRate (B * x / W) := by
  have hu : 0 ≤ B * x / W := by positivity
  have hobj : ∀ s : ℝ, s * x - (rung3AggFn W B s).toReal =
      W / B ^ 2 * ((s * B) * (B * x / W) - ProbabilityTheory.bennettPhi (s * B)) := by
    intro s
    have hphi : 0 ≤ Real.exp (s * B) - s * B - 1 := by
      have h := ProbabilityTheory.bennettPhi_nonneg (s * B)
      rw [ProbabilityTheory.bennettPhi_def] at h; linarith
    rw [rung3AggFn_def, ENNReal.toReal_ofReal (mul_nonneg (by positivity) hphi),
      ProbabilityTheory.bennettPhi_def]
    field_simp [hW.ne', hB.ne']; ring
  have hsStar_nn : 0 ≤ rung3OptTilt W B x :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hsStar_eq : rung3OptTilt W B x * x - (rung3AggFn W B (rung3OptTilt W B x)).toReal =
      W / B ^ 2 * ProbabilityTheory.bennettRate (B * x / W) := by
    rw [hobj, rung3OptTilt_def]
    have hmul : (1 / B) * Real.log (1 + B * x / W) * B = Real.log (1 + B * x / W) := by
      field_simp [hB.ne']
    rw [hmul, ProbabilityTheory.mul_sub_bennettPhi_log_one_add (by linarith : -1 < B * x / W)]
  have hrate : rateFun ⊤ (rung3AggFn W B) x =
      ENNReal.ofReal (W / B ^ 2 * ProbabilityTheory.bennettRate (B * x / W)) := by
    refine le_antisymm ?_ ?_
    · refine rateFun_le fun s _ _ _ ↦ ?_
      rw [hobj s]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (ProbabilityTheory.mul_sub_bennettPhi_le_bennettRate hu (s * B)) (by positivity))
    · rw [← hsStar_eq]
      exact le_rateFun hsStar_nn ENNReal.ofReal_lt_top ENNReal.ofReal_ne_top
  have hbern : x ^ 2 / (2 * (W + B * x / 3)) ≤
      W / B ^ 2 * ProbabilityTheory.bennettRate (B * x / W) := by
    have h := mul_le_mul_of_nonneg_left
      (ProbabilityTheory.bernstein_rate_le_bennettRate hu) (by positivity : 0 ≤ W / B ^ 2)
    have halg : W / B ^ 2 * ((B * x / W) ^ 2 / (2 * (1 + B * x / W / 3))) =
        x ^ 2 / (2 * (W + B * x / 3)) := by
      have h1 : 2 * (1 + B * x / W / 3) ≠ 0 := by positivity
      have h2 : 2 * (W + B * x / 3) ≠ 0 := by positivity
      field_simp [hW.ne', hB.ne', h1, h2]
    rwa [halg] at h
  exact ⟨hrate, hsStar_nn, hsStar_eq, hbern⟩

/-- **Rung 3 type-II error bound** (`cor:rung3`, `eq:bound-rung3`): under `IsDriftCertificate` and
`IsFreedmanHyp`, with deterministic horizon bounds `C_t ≤ ∑_{k < t} c_k`, `b_k ≤ B`, and
`∑_{k < t} w_k ≤ W` (`0 < W`, `0 < B`), letting `Δ = max (C_t - log (1 / α)) 0`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-(W/B^2) bennettRate(BΔ/W)) ≤ exp(-Δ^2 / (2(W + BΔ/3)))`. -/
theorem rung3_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hF : IsFreedmanHyp E c b w ℱ P₁)
    {t : ℕ} {Ct W B α : ℝ} (hW : 0 < W) (hB : 0 < B) (hα0 : 0 < α) (hα1 : α < 1)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hb_le : ∀ k < t, ∀ᵐ ω ∂P₁, b k ω ≤ B)
    (hw_sum : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, w k ω ≤ W) :
    let Δ := max (Ct - Real.log (1 / α)) 0
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        Real.exp (-(W / B ^ 2 * ProbabilityTheory.bennettRate (B * Δ / W))) ∧
      Real.exp (-(W / B ^ 2 * ProbabilityTheory.bennettRate (B * Δ / W))) ≤
        Real.exp (-Δ ^ 2 / (2 * (W + B * Δ / 3))) := by
  intro Δ
  have hΔ : 0 ≤ Δ := le_max_right _ _
  have hmaj := isMajorant_rung3 hE hE_lt hc hF
  obtain ⟨_, _, hb_pos, hw_nn, _, _⟩ := isFreedmanHyp_iff.mp hF
  have hbase := single_horizon_typeII_bound hE hE_lt hc.measurable_pred hmaj
    (rung3AggFn_zero W B) hCt
    (fun s hs0 _ ↦
      sum_rung3Majorant_le (fun k _ ↦ hb_pos k) (fun k _ ↦ hw_nn k) hB hs0 hb_le hw_sum)
    hα0 hα1
  obtain ⟨hrate, _, _, hbern⟩ := rateFun_rung3 hW hB hΔ
  have hrate_nn : 0 ≤ W / B ^ 2 * ProbabilityTheory.bennettRate (B * Δ / W) :=
    mul_nonneg (by positivity) (ProbabilityTheory.bennettRate_nonneg (by positivity))
  refine ⟨hbase.1, ?_, ?_⟩
  · have h2 := hbase.2
    rw [show max (Ct - Real.log (1 / α)) 0 = Δ from rfl, hrate, expNegRate_ofReal hrate_nn] at h2
    exact h2
  · rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hbern)

end RungThree

/-! ### Rung 3': Bernstein moments instead of a floor (`lem:floor-bernstein`, `rem:rung3prime`) -/

section RungThreePrime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Bernstein conditional moment condition** (`rem:rung3prime`): constant `τ > 0` and
predictable `w_n ≥ 0` with `E_{P₁}[(L_n - c_n)^2 | ℱ_n] ≤ w_n` and
`E_{P₁}[((c_n - L_n)_+)^k | ℱ_n] ≤ (k! / 2) * w_n * τ^{k - 2}` for every integer `k ≥ 3`. -/
def IsBernsteinMomentsHyp (E : ℕ → Ω → ℝ≥0∞) (c w : ℕ → Ω → ℝ) (τ : ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) : Prop :=
  0 < τ ∧
    (∀ n : ℕ, Measurable[ℱ n] (w n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w n ω) ∧
    (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (w n ω)) ∧
    (∀ n : ℕ, ∀ k : ℕ, 3 ≤ k →
      P₁⁻[fun ω ↦ logExcessNeg E c n ω ^ k | ℱ n] ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal ((k.factorial : ℝ) / 2 * w n ω * τ ^ (k - 2)))

/-- Definitional unfolding of `IsBernsteinMomentsHyp`. -/
theorem isBernsteinMomentsHyp_def (E : ℕ → Ω → ℝ≥0∞) (c w : ℕ → Ω → ℝ) (τ : ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) :
    IsBernsteinMomentsHyp E c w τ ℱ P₁ =
      (0 < τ ∧
        (∀ n : ℕ, Measurable[ℱ n] (w n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
          fun ω ↦ ENNReal.ofReal (w n ω)) ∧
        (∀ n : ℕ, ∀ k : ℕ, 3 ≤ k →
          P₁⁻[fun ω ↦ logExcessNeg E c n ω ^ k | ℱ n] ≤ᵐ[P₁]
            fun ω ↦ ENNReal.ofReal ((k.factorial : ℝ) / 2 * w n ω * τ ^ (k - 2)))) := by
  rfl

/-- Characterization of `IsBernsteinMomentsHyp`. -/
@[simp]
theorem isBernsteinMomentsHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c w : ℕ → Ω → ℝ} {τ : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsBernsteinMomentsHyp E c w τ ℱ P₁ ↔
      0 < τ ∧
        (∀ n : ℕ, Measurable[ℱ n] (w n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ w n ω) ∧
        (∀ n : ℕ, P₁⁻[fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) | ℱ n] ≤ᵐ[P₁]
          fun ω ↦ ENNReal.ofReal (w n ω)) ∧
        (∀ n : ℕ, ∀ k : ℕ, 3 ≤ k →
          P₁⁻[fun ω ↦ logExcessNeg E c n ω ^ k | ℱ n] ≤ᵐ[P₁]
            fun ω ↦ ENNReal.ofReal ((k.factorial : ℝ) / 2 * w n ω * τ ^ (k - 2))) := by
  rfl

/-- Elementary factorial comparison in `lem:floor-bernstein`: `3 ^ (k - 2) ≤ k! / 2` for every
`k ≥ 3` (with equality at `k = 3`). -/
theorem three_pow_le_factorial_div_two {k : ℕ} (hk : 3 ≤ k) :
    (3 : ℝ) ^ (k - 2) ≤ (k.factorial : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => norm_num [Nat.factorial]
  | succ m ih =>
    have ihm := ih (by omega)
    have hsub : m + 1 + 3 - 2 = (m + 3 - 2) + 1 := by omega
    rw [hsub, pow_succ, show m + 1 + 3 = (m + 3) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hge : (3 : ℝ) ≤ ((m + 3 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 3 + 1)
    calc
      (3 : ℝ) ^ (m + 3 - 2) * 3 ≤ ((m + 3).factorial : ℝ) / 2 * 3 := by gcongr
      _ ≤ ((m + 3).factorial : ℝ) / 2 * ((m + 3 + 1 : ℕ) : ℝ) := by gcongr
      _ = ((m + 3 + 1 : ℕ) : ℝ) * ((m + 3).factorial : ℝ) / 2 := by ring

/-- **A wealth floor supplies Bernstein moments** (`lem:floor-bernstein`): `IsFreedmanHyp` with
uniform floor ceiling `b_n ≤ B` (`0 < B`) implies `IsBernsteinMomentsHyp` with `τ = B / 3`. -/
theorem isBernsteinMomentsHyp_of_isFreedmanHyp {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc_m : ∀ n, Measurable[ℱ n] (c n)) (hF : IsFreedmanHyp E c b w ℱ P₁)
    {B : ℝ} (hB : 0 < B) (hb_le : ∀ n, ∀ᵐ ω ∂P₁, b n ω ≤ B) :
    IsBernsteinMomentsHyp E c w (B / 3) ℱ P₁ := by
  obtain ⟨_, hw_m, _, hw_nn, _, hw_bd⟩ := isFreedmanHyp_iff.mp hF
  refine isBernsteinMomentsHyp_iff.mpr ⟨by positivity, hw_m, hw_nn, hw_bd, fun n k hk ↦ ?_⟩
  have hE_pos := hF.ae_pos n
  have hfl := hF.ae_floor_logIncrementReal (hE_lt n)
  have hLmeas : Measurable (logIncrementReal E n) :=
    (measurable_logIncrementReal hE n).mono (ℱ.le (n + 1)) le_rfl
  have hcmeas : Measurable (c n) := (hc_m n).mono (ℱ.le n) le_rfl
  have hpt : (fun ω ↦ logExcessNeg E c n ω ^ k) ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (B ^ (k - 2)) *
        ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) := by
    filter_upwards [hE_pos, hE_lt n, hfl, hb_le n] with ω hpos hlt hfloor hbω
    rw [logExcessNeg_of_pos_lt_top hpos hlt,
      show ENNReal.ofReal (c n ω - logIncrementReal E n ω) =
        ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0) by simp [ENNReal.ofReal_max],
      ← ENNReal.ofReal_pow (le_max_right _ _), ← ENNReal.ofReal_mul (pow_nonneg hB.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    set y : ℝ := max (c n ω - logIncrementReal E n ω) 0
    have hy0 : 0 ≤ y := le_max_right _ _
    have hyB : y ≤ B := max_le (by linarith) hB.le
    have hy2 : y ^ 2 ≤ (logIncrementReal E n ω - c n ω) ^ 2 := by
      rcases le_total (c n ω - logIncrementReal E n ω) 0 with h | h
      · rw [show y = 0 from max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [show y = c n ω - logIncrementReal E n ω from max_eq_left h]; nlinarith
    have hk_eq : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk_eq, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hy0 hyB _) hy2 (sq_nonneg y) (pow_nonneg hB.le _)
  have hmono := condLExp_mono (mΩ := ℱ n) hpt
  have hsmul := condLExp_fun_const_mul (m := ℱ n) (P := P₁)
    (ENNReal.measurable_ofReal.comp ((hLmeas.sub hcmeas).pow_const 2)).aemeasurable
    (ENNReal.ofReal (B ^ (k - 2)))
  filter_upwards [hmono, hsmul, hw_bd n] with ω hm hs hwω
  calc
    P₁⁻[fun ω' ↦ logExcessNeg E c n ω' ^ k | ℱ n] ω
        ≤ ENNReal.ofReal (B ^ (k - 2)) *
            P₁⁻[fun ω' ↦ ENNReal.ofReal ((logIncrementReal E n ω' - c n ω') ^ 2) | ℱ n] ω :=
          hm.trans_eq hs
    _ ≤ ENNReal.ofReal (B ^ (k - 2)) * ENNReal.ofReal (w n ω) := mul_le_mul_right hwω _
    _ = ENNReal.ofReal (B ^ (k - 2) * w n ω) := (ENNReal.ofReal_mul (pow_nonneg hB.le _)).symm
    _ ≤ ENNReal.ofReal ((k.factorial : ℝ) / 2 * w n ω * (B / 3) ^ (k - 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := three_pow_le_factorial_div_two hk
          have hB_le : B ^ (k - 2) ≤ (k.factorial : ℝ) / 2 * (B / 3) ^ (k - 2) := by
            rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
            nlinarith [pow_nonneg hB.le (k - 2)]
          calc
            B ^ (k - 2) * w n ω ≤ ((k.factorial : ℝ) / 2 * (B / 3) ^ (k - 2)) * w n ω :=
              mul_le_mul_of_nonneg_right hB_le (hw_nn n ω)
            _ = (k.factorial : ℝ) / 2 * w n ω * (B / 3) ^ (k - 2) := by ring

/-- Sub-gamma majorant of Rung 3' (`rem:rung3prime`):
`ψ_n(s) = w_n * s^2 / (2 * (1 - τ * s))` on `sMax = ENNReal.ofReal (1 / τ)`. -/
noncomputable def rung3PrimeMajorant (w : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s)))

/-- Definitional unfolding of `rung3PrimeMajorant`. -/
theorem rung3PrimeMajorant_def (w : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung3PrimeMajorant w τ n s ω = ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s))) := by
  rfl

/-- At `s = 0`, `rung3PrimeMajorant` vanishes. -/
@[simp]
theorem rung3PrimeMajorant_zero (w : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (ω : Ω) :
    rung3PrimeMajorant w τ n 0 ω = 0 := by
  simp [rung3PrimeMajorant_def]

private lemma exp_le_quad_add_tsum_pos_part {s y : ℝ} (hs : 0 ≤ s) :
    ENNReal.ofReal (Real.exp (s * y)) + ENNReal.ofReal s * ENNReal.ofReal (max (-y) 0) ≤
      1 + ENNReal.ofReal s * ENNReal.ofReal (max y 0) +
        ENNReal.ofReal (s ^ 2 / 2) * ENNReal.ofReal (y ^ 2) +
        ∑' m : ℕ, ENNReal.ofReal (s ^ (m + 3) / ((m + 3).factorial : ℝ)) *
          ENNReal.ofReal (max y 0) ^ (m + 3) := by
  rcases le_total y 0 with hy | hy
  · have hsy : s * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hy
    have hq := Real.exp_le_one_add_add_sq_div_two_of_nonpos hsy
    have h1 : ENNReal.ofReal (Real.exp (s * y)) + ENNReal.ofReal s * ENNReal.ofReal (max (-y) 0) ≤
        1 + ENNReal.ofReal s * ENNReal.ofReal (max y 0) +
          ENNReal.ofReal (s ^ 2 / 2) * ENNReal.ofReal (y ^ 2) := by
      rw [max_eq_left (neg_nonneg.mpr hy), max_eq_right hy, ENNReal.ofReal_zero, mul_zero, add_zero,
        ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_add (Real.exp_nonneg _)
          (mul_nonneg hs (neg_nonneg.mpr hy)),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    exact h1.trans le_self_add
  · have hsy : 0 ≤ s * y := mul_nonneg hs hy
    have hsum : HasSum (fun n : ℕ ↦ (s * y) ^ n / (n.factorial : ℝ)) (Real.exp (s * y)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (s * y)
    have htail : HasSum (fun m : ℕ ↦ (s * y) ^ (m + 3) / ((m + 3).factorial : ℝ))
        (Real.exp (s * y) - ∑ i ∈ Finset.range 3, (s * y) ^ i / (i.factorial : ℝ)) :=
      (hasSum_nat_add_iff' 3).mpr hsum
    have hsum3 : ∑ i ∈ Finset.range 3, (s * y) ^ i / (i.factorial : ℝ) =
        1 + s * y + s ^ 2 / 2 * y ^ 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    have hexp_eq : Real.exp (s * y) =
        1 + s * y + s ^ 2 / 2 * y ^ 2 +
          ∑' m : ℕ, (s * y) ^ (m + 3) / ((m + 3).factorial : ℝ) := by
      linarith [htail.tsum_eq, hsum3]
    have htail_nn : ∀ m : ℕ, 0 ≤ (s * y) ^ (m + 3) / ((m + 3).factorial : ℝ) := fun m ↦ by
      positivity
    rw [max_eq_right (neg_nonpos.mpr hy), max_eq_left hy, ENNReal.ofReal_zero, mul_zero, add_zero,
      hexp_eq, ENNReal.ofReal_add (by positivity) (tsum_nonneg htail_nn),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add zero_le_one hsy, ENNReal.ofReal_one,
      ENNReal.ofReal_mul hs, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg htail_nn htail.summable]
    refine le_of_eq (congrArg _ (tsum_congr fun m ↦ ?_))
    rw [← ENNReal.ofReal_pow hy, ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1; ring

/-- **Rung 3' sub-gamma majorant** (`rem:rung3prime`): under `IsDriftCertificate` and
`IsBernsteinMomentsHyp`, `rung3PrimeMajorant w τ` is a predictable majorant on
`sMax = ENNReal.ofReal (1 / τ)`. -/
theorem isMajorant_rung3Prime {E : ℕ → Ω → ℝ≥0∞} {c w : ℕ → Ω → ℝ} {τ : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hB : IsBernsteinMomentsHyp E c w τ ℱ P₁) :
    IsMajorant E c (ENNReal.ofReal (1 / τ)) (rung3PrimeMajorant w τ) ℱ P₁ := by
  obtain ⟨hτ, hw_m, hw_nn, hw_bd, hm_bd⟩ := isBernsteinMomentsHyp_iff.mp hB
  refine isMajorant_of_anchoredCondMGF_le (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hτ))
    (fun n s _ _ ↦ ENNReal.measurable_ofReal.comp
      (((hw_m n).mul measurable_const).div measurable_const))
    (fun n ω ↦ rung3PrimeMajorant_zero w τ n ω) (fun n s hs0 hsMax ↦ ?_)
  have hs_lt : s < 1 / τ := (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hτ)).mp hsMax
  have hτs_lt : τ * s < 1 := by rwa [lt_div_iff₀' hτ] at hs_lt
  have hden : 0 < 1 - τ * s := sub_pos.mpr hτs_lt
  have hEmeas : Measurable (E n) := (hE n).mono (ℱ.le (n + 1)) le_rfl
  have hE_pos := hc.ae_pos (fun k ↦ (hE k).mono (ℱ.le (k + 1)) le_rfl) n
  have hLmeas : Measurable (logIncrementReal E n) :=
    (measurable_logIncrementReal hE n).mono (ℱ.le (n + 1)) le_rfl
  have hcmeas : Measurable (c n) := (hc.measurable_pred n).mono (ℱ.le n) le_rfl
  let term : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ENNReal.ofReal (s ^ (m + 3) / ((m + 3).factorial : ℝ)) * logExcessNeg E c n ω ^ (m + 3)
  have hpt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s) +
        ENNReal.ofReal s * logExcessPos E c n ω) ≤ᵐ[P₁]
      (fun ω ↦ (1 : ℝ≥0∞) + ENNReal.ofReal s * logExcessNeg E c n ω +
        ENNReal.ofReal (s ^ 2 / 2) * ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) +
        ∑' m : ℕ, term m ω) := by
    filter_upwards [hE_pos, hE_lt n] with ω hpos hlt
    rw [rpow_neg_eq_ofReal_exp_logIncrementReal hpos hlt s,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      logExcessPos_of_pos_lt_top hpos hlt]
    set Y : ℝ := c n ω - logIncrementReal E n ω
    have h1 : s * c n ω + -s * logIncrementReal E n ω = s * Y := by dsimp [Y]; ring
    have h2 : ENNReal.ofReal (logIncrementReal E n ω - c n ω) = ENNReal.ofReal (max (-Y) 0) := by
      simp [Y, ENNReal.ofReal_max]
    have h3 : logExcessNeg E c n ω = ENNReal.ofReal (max Y 0) := by
      rw [logExcessNeg_of_pos_lt_top hpos hlt]; simp [Y, ENNReal.ofReal_max]
    have h4 : (logIncrementReal E n ω - c n ω) ^ 2 = Y ^ 2 := by dsimp [Y]; ring
    simp only [term, h1, h2, h3, h4]
    exact exp_le_quad_add_tsum_pos_part hs0
  have hX1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)) P₁ :=
    ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul hcmeas))).mul (hEmeas.pow_const (-s))).aemeasurable
  have hneg_m : AEMeasurable (logExcessNeg E c n) P₁ :=
    (measurable_logExcessNeg hE hc.measurable_pred n).aemeasurable
  have hpos_m : AEMeasurable (logExcessPos E c n) P₁ :=
    (measurable_logExcessPos hE hc.measurable_pred n).aemeasurable
  have hsq_m : AEMeasurable (fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2)) P₁ :=
    (ENNReal.measurable_ofReal.comp ((hLmeas.sub hcmeas).pow_const 2)).aemeasurable
  have hterm_m : ∀ m : ℕ, AEMeasurable (term m) P₁ := fun m ↦
    aemeasurable_const.mul (hneg_m.pow_const (m + 3))
  have hmono := condLExp_mono (mΩ := ℱ n) hpt
  have hlhs := condLExp_fun_add_left (m := ℱ n) (P := P₁)
    (Y := fun ω ↦ ENNReal.ofReal s * logExcessPos E c n ω) hX1
  have hlhs_s := condLExp_fun_const_mul (m := ℱ n) (P := P₁) hpos_m (ENNReal.ofReal s)
  have hrhs0 := condLExp_fun_add_left (m := ℱ n) (P := P₁)
    (X := fun ω ↦ (1 : ℝ≥0∞) + ENNReal.ofReal s * logExcessNeg E c n ω +
      ENNReal.ofReal (s ^ 2 / 2) * ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2))
    (Y := fun ω ↦ ∑' m : ℕ, term m ω)
    ((aemeasurable_const.add (aemeasurable_const.mul hneg_m)).add (aemeasurable_const.mul hsq_m))
  have hrhs1 := condLExp_fun_add_left (m := ℱ n) (P := P₁)
    (X := fun ω ↦ (1 : ℝ≥0∞) + ENNReal.ofReal s * logExcessNeg E c n ω)
    (Y := fun ω ↦ ENNReal.ofReal (s ^ 2 / 2) *
      ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2))
    (aemeasurable_const.add (aemeasurable_const.mul hneg_m))
  have hrhs2 := condLExp_fun_add_left (m := ℱ n) (P := P₁)
    (X := fun _ ↦ (1 : ℝ≥0∞)) (Y := fun ω ↦ ENNReal.ofReal s * logExcessNeg E c n ω)
    aemeasurable_const
  have hrhs_s := condLExp_fun_const_mul (m := ℱ n) (P := P₁) hneg_m (ENNReal.ofReal s)
  have hrhs_q := condLExp_fun_const_mul (m := ℱ n) (P := P₁) hsq_m (ENNReal.ofReal (s ^ 2 / 2))
  have hrhs_tsum : P₁⁻[fun ω ↦ ∑' m : ℕ, term m ω | ℱ n] =ᵐ[P₁]
      fun ω ↦ ∑' m : ℕ, P₁⁻[term m | ℱ n] ω := by
    have hEq : (fun ω ↦ ∑' m : ℕ, term m ω) = ∑' m : ℕ, term m := by
      ext ω; exact (ENNReal.tsum_apply (f := term)).symm
    rw [hEq]
    filter_upwards [condLExp_tsum (P := P₁) (ℱ n) hterm_m] with ω hω
    simpa [ENNReal.tsum_apply] using hω
  have hrhs_term : ∀ᵐ ω ∂P₁, ∀ m : ℕ,
      P₁⁻[term m | ℱ n] ω ≤
        ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s) ^ (m + 1)) := by
    refine ae_all_iff.mpr fun m ↦ ?_
    have hsm := condLExp_fun_const_mul (m := ℱ n) (P := P₁) (hneg_m.pow_const (m + 3))
      (ENNReal.ofReal (s ^ (m + 3) / ((m + 3).factorial : ℝ)))
    filter_upwards [hsm, hm_bd n (m + 3) (by omega)] with ω hsmω hbdω
    have hfac_ne : ((m + 3).factorial : ℝ) ≠ 0 := by positivity
    calc
      P₁⁻[term m | ℱ n] ω
          = ENNReal.ofReal (s ^ (m + 3) / ((m + 3).factorial : ℝ)) *
              P₁⁻[fun ω' ↦ logExcessNeg E c n ω' ^ (m + 3) | ℱ n] ω := hsmω
      _ ≤ ENNReal.ofReal (s ^ (m + 3) / ((m + 3).factorial : ℝ)) *
            ENNReal.ofReal (((m + 3).factorial : ℝ) / 2 * w n ω * τ ^ (m + 3 - 2)) :=
            mul_le_mul_right hbdω _
      _ = ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s) ^ (m + 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show m + 3 - 2 = m + 1 by omega, mul_pow]
            field_simp [hfac_ne]; ring
  have hpos_fin := ae_condLExp_logExcessPos_lt_top hE_pos (hE_lt n) (hw_bd n)
  filter_upwards [hmono, hlhs, hlhs_s, hrhs0, hrhs1, hrhs2, hrhs_s, hrhs_q, hrhs_tsum, hrhs_term,
    (isDriftCertificate_iff.mp hc).2.2 n, hw_bd n, hpos_fin] with
      ω hm hl hls hr0 hr1 hr2 hrs hrq hrt hterm hdrift hwω hfin
  have hwn_nn : 0 ≤ w n ω := hw_nn n ω
  have hgeom_sum : ∑' m : ℕ, ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s) ^ (m + 1)) =
      ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s / (1 - τ * s))) := by
    have hhas : HasSum (fun m : ℕ ↦ (τ * s) ^ (m + 1)) (τ * s / (1 - τ * s)) :=
      ((hasSum_geometric_of_lt_one (mul_nonneg hτ.le hs0) hτs_lt).mul_left (τ * s)).congr_fun
        fun m ↦ by rw [pow_succ']
    have hhas' := hhas.mul_left (w n ω * s ^ 2 / 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hhas'.summable, hhas'.tsum_eq]
  have hval_nn : 0 ≤ w n ω * s ^ 2 / (2 * (1 - τ * s)) := by positivity
  have h1' : P₁⁻[fun _ ↦ (1 : ℝ≥0∞) | ℱ n] ω = 1 := by
    simp [condLExp_const (hm := ℱ.le n) P₁ 1]
  have hstep1 : anchoredCondMGF P₁ ℱ E c n s ω +
      ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω ≤
      1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
        ENNReal.ofReal (s ^ 2 / 2 * w n ω) +
        ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s / (1 - τ * s))) := by
    calc
      anchoredCondMGF P₁ ℱ E c n s ω + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω
          = P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (s * c n ω')) * E n ω' ^ (-s) +
              ENNReal.ofReal s * logExcessPos E c n ω' | ℱ n] ω := by
            rw [anchoredCondMGF_def, hl, hls]
      _ ≤ 1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
            ENNReal.ofReal (s ^ 2 / 2) *
              P₁⁻[fun ω' ↦ ENNReal.ofReal ((logIncrementReal E n ω' - c n ω') ^ 2) | ℱ n] ω +
            ∑' m : ℕ, P₁⁻[term m | ℱ n] ω :=
            hm.trans_eq (by rw [hr0, hr1, hr2, h1', hrs, hrq, hrt])
      _ ≤ 1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
            ENNReal.ofReal (s ^ 2 / 2) * ENNReal.ofReal (w n ω) +
            ∑' m : ℕ, ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s) ^ (m + 1)) :=
            add_le_add (add_le_add_right (mul_le_mul_right hwω _) _) (tsum_le_tsum hterm)
      _ = 1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
            ENNReal.ofReal (s ^ 2 / 2 * w n ω) +
            ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s / (1 - τ * s))) := by
            rw [← ENNReal.ofReal_mul (by positivity), hgeom_sum]
  have hsum_eq : ENNReal.ofReal (s ^ 2 / 2 * w n ω) +
      ENNReal.ofReal (w n ω * s ^ 2 / 2 * (τ * s / (1 - τ * s))) =
      ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [eq_div_iff (by positivity : 2 * (1 - τ * s) ≠ 0)]
    have hcalc : (s ^ 2 / 2 * w n ω + w n ω * s ^ 2 / 2 * (τ * s / (1 - τ * s))) *
          (2 * (1 - τ * s)) =
        s ^ 2 * w n ω * (1 - τ * s) +
          w n ω * s ^ 2 * ((τ * s / (1 - τ * s)) * (1 - τ * s)) := by ring
    rw [hcalc, div_mul_cancel₀ _ hden.ne']
    ring
  have hcomb : anchoredCondMGF P₁ ℱ E c n s ω +
      ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω ≤
      (1 + ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s)))) +
        ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω := by
    have hstep1' : anchoredCondMGF P₁ ℱ E c n s ω +
        ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω ≤
        1 + ENNReal.ofReal s * P₁⁻[logExcessNeg E c n | ℱ n] ω +
          ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s))) := by
      rwa [add_assoc, hsum_eq] at hstep1
    calc
      anchoredCondMGF P₁ ℱ E c n s ω + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω
          ≤ 1 + ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω +
              ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s))) :=
            hstep1'.trans (add_le_add_left (add_le_add_right (mul_le_mul_right hdrift _) 1) _)
      _ = (1 + ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s)))) +
            ENNReal.ofReal s * P₁⁻[logExcessPos E c n | ℱ n] ω := by ring
  have hmgf_le : anchoredCondMGF P₁ ℱ E c n s ω ≤
      1 + ENNReal.ofReal (w n ω * s ^ 2 / (2 * (1 - τ * s))) :=
    (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)).mp hcomb
  calc
    anchoredCondMGF P₁ ℱ E c n s ω
        ≤ ENNReal.ofReal (1 + w n ω * s ^ 2 / (2 * (1 - τ * s))) := by
          rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hval_nn] at hmgf_le
    _ ≤ ENNReal.ofReal (Real.exp (w n ω * s ^ 2 / (2 * (1 - τ * s)))) :=
          ENNReal.ofReal_le_ofReal
            (by linarith [Real.add_one_le_exp (w n ω * s ^ 2 / (2 * (1 - τ * s)))])
    _ = EReal.exp (rung3PrimeMajorant w τ n s ω : EReal) := by
          rw [rung3PrimeMajorant_def, EReal.coe_ennreal_ofReal, max_eq_left hval_nn, EReal.exp_coe]

/-- Deterministic sub-gamma aggregate function of Rung 3':
`Ψ(s) = W * s^2 / (2 * (1 - τ * s))`. -/
noncomputable def rung3PrimeAggFn (W τ s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (W * s ^ 2 / (2 * (1 - τ * s)))

/-- Definitional unfolding of `rung3PrimeAggFn`. -/
theorem rung3PrimeAggFn_def (W τ s : ℝ) :
    rung3PrimeAggFn W τ s = ENNReal.ofReal (W * s ^ 2 / (2 * (1 - τ * s))) := by
  rfl

/-- At `s = 0`, `rung3PrimeAggFn` vanishes. -/
@[simp]
theorem rung3PrimeAggFn_zero (W τ : ℝ) : rung3PrimeAggFn W τ 0 = 0 := by
  simp [rung3PrimeAggFn_def]

/-- Optimizing tilt for Rung 3' (`rem:rung3prime`):
`s* = (1 / τ) * (1 - (1 + 2 * τ * x / W) ^ (-(1 / 2 : ℝ)))`. -/
noncomputable def rung3PrimeOptTilt (W τ x : ℝ) : ℝ :=
  (1 / τ) * (1 - (1 + 2 * τ * x / W) ^ (-(1 / 2 : ℝ)))

/-- Definitional unfolding of `rung3PrimeOptTilt`. -/
theorem rung3PrimeOptTilt_def (W τ x : ℝ) :
    rung3PrimeOptTilt W τ x = (1 / τ) * (1 - (1 + 2 * τ * x / W) ^ (-(1 / 2 : ℝ))) := by
  rfl

/-- Exact Rung 3' Legendre rate function (`rem:rung3prime`), attainment at `rung3PrimeOptTilt`,
and rational Bernstein lower bound: for `0 < W`, `0 < τ`, and `0 ≤ x`,
`rateFun (ENNReal.ofReal (1 / τ)) (rung3PrimeAggFn W τ) x = ENNReal.ofReal (W / τ^2 * h₁(τ x / W))`
with `h₁ = ProbabilityTheory.subGammaRate`, attained at `rung3PrimeOptTilt W τ x ∈ [0, 1 / τ)`,
and `x^2 / (2 * (W + τ * x)) ≤ W / τ^2 * h₁(τ x / W)`. -/
theorem rateFun_rung3Prime {W τ x : ℝ} (hW : 0 < W) (hτ : 0 < τ) (hx : 0 ≤ x) :
    rateFun (ENNReal.ofReal (1 / τ)) (rung3PrimeAggFn W τ) x =
        ENNReal.ofReal (W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * x / W)) ∧
      0 ≤ rung3PrimeOptTilt W τ x ∧
      ENNReal.ofReal (rung3PrimeOptTilt W τ x) < ENNReal.ofReal (1 / τ) ∧
      rung3PrimeOptTilt W τ x * x - (rung3PrimeAggFn W τ (rung3PrimeOptTilt W τ x)).toReal =
        W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * x / W) ∧
      x ^ 2 / (2 * (W + τ * x)) ≤
        W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * x / W) := by
  let v : ℝ≥0 := ⟨W, hW.le⟩
  let c : ℝ≥0 := ⟨τ, hτ.le⟩
  have hv : 0 < v := hW
  have hc : 0 < c := hτ
  have hopt_eq : rung3PrimeOptTilt W τ x = ProbabilityTheory.subGammaOptTilt v c x := by
    rw [rung3PrimeOptTilt_def, ProbabilityTheory.subGammaOptTilt_def]
    have hpos : 0 ≤ 1 + 2 * τ * x / W := by positivity
    rw [Real.rpow_neg hpos, ← Real.sqrt_eq_rpow]
    change (1 / τ) * (1 - (√(1 + 2 * τ * x / W))⁻¹) = (1 - 1 / √(1 + 2 * τ * x / W)) / τ
    rw [one_div]; ring
  have hs0 : 0 ≤ rung3PrimeOptTilt W τ x := by
    rw [hopt_eq]; exact ProbabilityTheory.subGammaOptTilt_nonneg hv hc hx
  have hτs : τ * rung3PrimeOptTilt W τ x < 1 := by
    rw [hopt_eq]; exact ProbabilityTheory.mul_subGammaOptTilt_lt_one hv hc hx
  have hsMax : ENNReal.ofReal (rung3PrimeOptTilt W τ x) < ENNReal.ofReal (1 / τ) :=
    (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hτ)).mpr ((lt_div_iff₀' hτ).mpr hτs)
  have hval_eq : rung3PrimeOptTilt W τ x * x -
      (rung3PrimeAggFn W τ (rung3PrimeOptTilt W τ x)).toReal =
      W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * x / W) := by
    have hden : 0 < 1 - τ * rung3PrimeOptTilt W τ x := sub_pos.mpr hτs
    rw [rung3PrimeAggFn_def, ENNReal.toReal_ofReal (by positivity), hopt_eq]
    exact ProbabilityTheory.subGammaOptTilt_legendre_eq hv hc hx
  have hrate : rateFun (ENNReal.ofReal (1 / τ)) (rung3PrimeAggFn W τ) x =
      ENNReal.ofReal (W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * x / W)) := by
    refine le_antisymm ?_ ?_
    · refine rateFun_le fun s _ hsMax' _ ↦ ?_
      have hcs : τ * s < 1 :=
        (lt_div_iff₀' hτ).mp ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hτ)).mp hsMax')
      have hden : 0 < 1 - τ * s := sub_pos.mpr hcs
      rw [rung3PrimeAggFn_def, ENNReal.toReal_ofReal (by positivity)]
      exact ENNReal.ofReal_le_ofReal (ProbabilityTheory.legendre_le_subGammaRate hv hc hx hcs)
    · rw [← hval_eq]
      exact le_rateFun hs0 hsMax ENNReal.ofReal_ne_top
  exact ⟨hrate, hs0, hsMax, hval_eq, ProbabilityTheory.div_le_mul_subGammaRate hv hc hx⟩

/-- **Rung 3' type-II error bound** (`rem:rung3prime`): under `IsDriftCertificate` and
`IsBernsteinMomentsHyp`, with deterministic horizon bounds `C_t ≤ ∑_{k < t} c_k` and
`∑_{k < t} w_k ≤ W` (`0 < W`), letting `Δ = max (C_t - log (1 / α)) 0`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-(W / τ^2) * subGammaRate (τ * Δ / W)) ≤ exp(-Δ^2 / (2 * (W + τ * Δ)))`. -/
theorem rung3Prime_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c w : ℕ → Ω → ℝ} {τ : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hB : IsBernsteinMomentsHyp E c w τ ℱ P₁)
    {t : ℕ} {Ct W α : ℝ} (hW : 0 < W) (hα0 : 0 < α) (hα1 : α < 1)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hw_sum : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, w k ω ≤ W) :
    let Δ := max (Ct - Real.log (1 / α)) 0
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        Real.exp (-(W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * Δ / W))) ∧
      Real.exp (-(W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * Δ / W))) ≤
        Real.exp (-Δ ^ 2 / (2 * (W + τ * Δ))) := by
  intro Δ
  have hΔ : 0 ≤ Δ := le_max_right _ _
  obtain ⟨hτ, _, hw_nn, _, _⟩ := isBernsteinMomentsHyp_iff.mp hB
  have hmaj := isMajorant_rung3Prime hE hE_lt hc hB
  have hagg : ∀ s, 0 ≤ s → ENNReal.ofReal s < ENNReal.ofReal (1 / τ) →
      ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, rung3PrimeMajorant w τ k s ω ≤ rung3PrimeAggFn W τ s := by
    intro s _ hsMax
    have hτs : τ * s < 1 :=
      (lt_div_iff₀' hτ).mp ((ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hτ)).mp hsMax)
    have hden : 0 < 1 - τ * s := sub_pos.mpr hτs
    filter_upwards [hw_sum] with ω hwω
    simp_rw [rung3PrimeMajorant_def]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg
        (mul_nonneg (hw_nn k ω) (sq_nonneg s)) (by positivity)), rung3PrimeAggFn_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_div, ← Finset.sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwω (sq_nonneg s)) (by positivity)
  have hbase := single_horizon_typeII_bound hE hE_lt hc.measurable_pred hmaj
    (rung3PrimeAggFn_zero W τ) hCt hagg hα0 hα1
  obtain ⟨hrate, _, _, _, hbern⟩ := rateFun_rung3Prime hW hτ hΔ
  have hrate_nn : 0 ≤ W / τ ^ 2 * ProbabilityTheory.subGammaRate (τ * Δ / W) :=
    mul_nonneg (by positivity) (ProbabilityTheory.subGammaRate_nonneg (by positivity))
  refine ⟨hbase.1, ?_, ?_⟩
  · have h2 := hbase.2
    rw [show max (Ct - Real.log (1 / α)) 0 = Δ from rfl, hrate, expNegRate_ofReal hrate_nn] at h2
    exact h2
  · rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hbern)

end RungThreePrime

/-! ### Horizon dichotomy, Fan–Grama–Liu bound, and clipping (`rem:dichotomy`, `rem:fgl`,
`ex:clipping`) -/

section RemarksAndExamples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Horizon dichotomy in the homogeneous Bernstein form** (`rem:dichotomy`): when `c_n ≡ c`,
`b_n ≡ b > 0`, and `w_n ≡ wBar > 0`, for every `t > 0` and `α ∈ (0, 1)`, letting
`δ_t = max (c - log (1 / α) / t) 0`,
`γ_t(α) ≤ exp(-t * δ_t^2 / (2 * (wBar + (b / 3) * δ_t)))`. -/
theorem rung3_homogeneous_bernstein_bound {E : ℕ → Ω → ℝ≥0∞} {c b wBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E (fun _ _ ↦ c) ℱ P₁)
    (hF : IsFreedmanHyp E (fun _ _ ↦ c) (fun _ _ ↦ b) (fun _ _ ↦ wBar) ℱ P₁)
    {t : ℕ} (ht : 0 < t) (hb : 0 < b) (hwBar : 0 < wBar) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let δ := max (c - Real.log (1 / α) / (t : ℝ)) 0
    fixedHorizonTypeII P₁ E t α ≤
      Real.exp (-(t : ℝ) * δ ^ 2 / (2 * (wBar + b / 3 * δ))) := by
  intro δ
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hbd := rung3_typeII_bound hE hE_lt hc hF (t := t) (Ct := (t : ℝ) * c)
    (W := (t : ℝ) * wBar) (B := b) (mul_pos ht_pos hwBar) hb hα0 hα1
    (ae_of_all _ fun _ ↦ by simp) (fun _ _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    (ae_of_all _ fun _ ↦ by simp)
  have hΔ_eq : max ((t : ℝ) * c - Real.log (1 / α)) 0 = (t : ℝ) * δ := by
    dsimp [δ]
    rw [mul_max_of_nonneg _ _ ht_pos.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht_pos.ne']
  have hbound := hbd.2.1.trans hbd.2.2
  rw [hΔ_eq] at hbound
  refine hbound.trans_eq (congrArg Real.exp ?_)
  have hden1 : 2 * ((t : ℝ) * wBar + b * ((t : ℝ) * δ) / 3) ≠ 0 := by
    have : 0 ≤ δ := le_max_right _ _; positivity
  have hden2 : 2 * (wBar + b / 3 * δ) ≠ 0 := by
    have : 0 ≤ δ := le_max_right _ _; positivity
  field_simp [ht_pos.ne', hden1, hden2]

/-- **Fan–Grama–Liu strictly sharper Hoeffding-type bound** (`rem:fgl`): under the identical
hypotheses of `cor:rung3`, for `t ≥ 1`, `0 < B`, `0 ≤ W`, and
`Δ = max (C_t - log (1 / α)) 0 ≤ t * B`,
`γ̄_t(α) ≤ γ_t(α) ≤ H_t(Δ / B, √(W / B^2)) ≤ exp(-Δ^2 / (2 * (W + B * Δ / 3)))`,
where `H_t = ProbabilityTheory.fanGramaLiuHoeffdingBound`. -/
theorem rung3_fanGramaLiu_bound {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hF : IsFreedmanHyp E c b w ℱ P₁)
    {t : ℕ} (ht : 1 ≤ t) {Ct W B α : ℝ} (hW : 0 ≤ W) (hB : 0 < B)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hb_le : ∀ k < t, ∀ᵐ ω ∂P₁, b k ω ≤ B)
    (hw_sum : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, w k ω ≤ W)
    (hΔ_le : max (Ct - Real.log (1 / α)) 0 ≤ (t : ℝ) * B) :
    let Δ := max (Ct - Real.log (1 / α)) 0
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        ProbabilityTheory.fanGramaLiuHoeffdingBound (t : ℝ) (Δ / B) (√(W / B ^ 2)) ∧
      ProbabilityTheory.fanGramaLiuHoeffdingBound (t : ℝ) (Δ / B) (√(W / B ^ 2)) ≤
        Real.exp (-Δ ^ 2 / (2 * (W + B * Δ / 3))) := by
  intro Δ
  have ht_pos : (0 : ℝ) < t := by positivity
  have hΔ0 : 0 ≤ Δ := le_max_right _ _
  have hx0 : 0 ≤ Δ / B := div_nonneg hΔ0 hB.le
  have hxt : Δ / B ≤ (t : ℝ) := (div_le_iff₀ hB).mpr hΔ_le
  have hv0 : 0 ≤ √(W / B ^ 2) := Real.sqrt_nonneg _
  have hv2 : (√(W / B ^ 2)) ^ 2 = W / B ^ 2 := Real.sq_sqrt (by positivity)
  have hbern_fgl : ProbabilityTheory.fanGramaLiuHoeffdingBound (t : ℝ) (Δ / B) (√(W / B ^ 2)) ≤
      Real.exp (-Δ ^ 2 / (2 * (W + B * Δ / 3))) := by
    have h := ProbabilityTheory.fanGramaLiuHoeffdingBound_le_exp_bernstein ht_pos hx0 hxt hv0
    refine h.trans_eq (congrArg Real.exp ?_)
    rw [hv2]
    rcases eq_or_lt_of_le hΔ0 with hΔ_eq | hΔ_pos
    · simp [← hΔ_eq]
    · have h1 : 2 * (W / B ^ 2 + Δ / B / 3) ≠ 0 := by positivity
      have h2 : 2 * (W + B * Δ / 3) ≠ 0 := by positivity
      field_simp [hB.ne', h1, h2]
  refine ⟨sequentialTypeII_le_fixedHorizonTypeII P₁ E t hα0 hα1, ?_, hbern_fgl⟩
  rcases eq_or_lt_of_le hΔ0 with hΔ_eq | hΔ_pos
  · rw [← hΔ_eq, zero_div, ProbabilityTheory.fanGramaLiuHoeffdingBound_zero_x ht_pos,
      fixedHorizonTypeII_def, measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  obtain ⟨_, _, _, hw_nn, _, hw_bd⟩ := isFreedmanHyp_iff.mp hF
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ (c k ω - logIncrementReal E k ω) / B
  have hξ_meas : ∀ k < t, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k _ ↦
    ((((hc.measurable_pred k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).sub
      (measurable_logIncrementReal hE k)).div_const B).stronglyMeasurable
  have hdiff_L2 : ∀ k < t, MemLp (fun ω ↦ c k ω - logIncrementReal E k ω) 2 P₁ := fun k hk ↦ by
    have hmeas_d : AEStronglyMeasurable (fun ω ↦ c k ω - logIncrementReal E k ω) P₁ :=
      (((hc.measurable_pred k).mono (ℱ.le k) le_rfl).sub
        ((measurable_logIncrementReal hE k).mono (ℱ.le (k + 1)) le_rfl)).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_d]
    simp only [ENNReal.toReal_ofNat]
    have hsq_fin : ∫⁻ ω, ‖c k ω - logIncrementReal E k ω‖ₑ ^ (2 : ℝ) ∂P₁ < ⊤ := by
      have hrew : (fun ω ↦ ‖c k ω - logIncrementReal E k ω‖ₑ ^ (2 : ℝ)) =
          fun ω ↦ ENNReal.ofReal ((logIncrementReal E k ω - c k ω) ^ 2) := by
        ext ω
        rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
        congr 1; ring
      rw [hrew, ← lintegral_condLExp (hm := ℱ.le k) P₁]
      have hwk_le : ∀ᵐ ω ∂P₁, w k ω ≤ W := by
        filter_upwards [hw_sum] with ω hwω
        exact (Finset.single_le_sum (fun j _ ↦ hw_nn j ω) (Finset.mem_range.mpr hk)).trans hwω
      have hle_ae : P₁⁻[fun ω' ↦ ENNReal.ofReal ((logIncrementReal E k ω' - c k ω') ^ 2) | ℱ k]
          ≤ᵐ[P₁] fun _ ↦ ENNReal.ofReal W := by
        filter_upwards [hw_bd k, hwk_le] with ω h1 h2
        exact h1.trans (ENNReal.ofReal_le_ofReal h2)
      calc
        ∫⁻ ω, P₁⁻[fun ω' ↦ ENNReal.ofReal ((logIncrementReal E k ω' - c k ω') ^ 2) | ℱ k] ω ∂P₁
            ≤ ∫⁻ _ω, ENNReal.ofReal W ∂P₁ := lintegral_mono_ae hle_ae
        _ = ENNReal.ofReal W := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hsq_fin.ne
  have hξ_memLp : ∀ k < t, MemLp (ξ k) 2 P₁ := fun k hk ↦ by
    have hEq : ξ k = fun ω ↦ (c k ω - logIncrementReal E k ω) * B⁻¹ := by
      ext ω; simp [ξ, div_eq_mul_inv]
    rw [hEq]
    exact (hdiff_L2 k hk).mul_const B⁻¹
  have hξ_super : ∀ k < t, P₁[ξ k | ℱ k] ≤ᵐ[P₁] 0 := fun k hk ↦ by
    have hdef := hc.condExp_deficit_nonpos (fun j ↦ (hE j).mono (ℱ.le (j + 1)) le_rfl)
      (hE_lt k) ((hdiff_L2 k hk).integrable one_le_two)
    have hsm : P₁[ξ k | ℱ k] =ᵐ[P₁]
        fun ω ↦ B⁻¹ * P₁[fun ω' ↦ c k ω' - logIncrementReal E k ω' | ℱ k] ω := by
      have hEq : ξ k = fun ω ↦ B⁻¹ • (c k ω - logIncrementReal E k ω) := by
        ext ω; simp [ξ, div_eq_inv_mul]
      rw [hEq]
      exact (condExp_smul B⁻¹ _ (ℱ k)).mono fun _ h ↦ h
    filter_upwards [hsm, hdef] with ω h1 h2
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hB.le) h2
  have hξ_top : ∀ k < t, ∀ᵐ ω ∂P₁, ξ k ω ≤ 1 := fun k hk ↦ by
    filter_upwards [hF.ae_floor_logIncrementReal (hE_lt k), hb_le k hk] with ω hfl hbω
    dsimp [ξ]; rw [div_le_one hB]; linarith
  have hvar : ∀ᵐ ω ∂P₁,
      ∑ k ∈ Finset.range t, P₁[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω ≤ (√(W / B ^ 2)) ^ 2 := by
    have hstep : ∀ k < t, P₁[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ≤ᵐ[P₁] fun ω ↦ w k ω / B ^ 2 := by
      intro k hk
      have hsq_eq : (fun ω ↦ ξ k ω ^ 2) =
          fun ω ↦ (B ^ 2)⁻¹ • (logIncrementReal E k ω - c k ω) ^ 2 := by
        ext ω; dsimp [ξ]; rw [div_pow, div_eq_inv_mul]; ring
      have hsm := condExp_smul (μ := P₁) (B ^ 2)⁻¹
        (fun ω ↦ (logIncrementReal E k ω - c k ω) ^ 2) (ℱ k)
      have hint_sq : Integrable (fun ω ↦ (logIncrementReal E k ω - c k ω) ^ 2) P₁ :=
        (hdiff_L2 k hk).integrable_sq.congr (ae_of_all _ fun ω ↦ by ring)
      have hbridge := condLExp_ofReal_ae_eq_ofReal_condExp (ℱ.le k) hint_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
      filter_upwards [hsm, hbridge, hw_bd k] with ω h1 h2 h3
      rw [hsq_eq]
      have h1' : P₁[fun ω' ↦ (B ^ 2)⁻¹ • (logIncrementReal E k ω' - c k ω') ^ 2 | ℱ k] ω =
          (B ^ 2)⁻¹ * P₁[fun ω' ↦ (logIncrementReal E k ω' - c k ω') ^ 2 | ℱ k] ω := h1
      rw [h1', inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg B)
      exact (ENNReal.ofReal_le_ofReal_iff (hw_nn k ω)).mp (h2.symm.trans_le h3)
    have hall : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t,
        P₁[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω ≤ w k ω / B ^ 2 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hstep k (Finset.mem_range.mp hk)
    filter_upwards [hall, hw_sum] with ω hallω hwω
    rw [hv2]
    exact (Finset.sum_le_sum hallω).trans
      (by rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hwω (sq_nonneg B))
  have hfgl := ProbabilityTheory.measureReal_exists_sum_ge_le_fanGramaLiuHoeffdingBound
    ht hξ_meas hξ_memLp hξ_super hξ_top hv0 hx0 hxt hvar
  have hall_pos : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t, 0 < E k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hF.ae_pos k
  have hall_lt : ∀ᵐ ω ∂P₁, ∀ k ∈ Finset.range t, E k ω < ⊤ :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hE_lt k
  have hsub : {ω | wealth E t ω ≤ ENNReal.ofReal (1 / α)} ≤ᵐ[P₁]
      {ω | ∃ k ≤ t, Δ / B ≤ ∑ j ∈ Finset.range k, ξ j ω} := by
    filter_upwards [hall_pos, hall_lt, hCt] with ω hpos hlt hCω hWle
    refine ⟨t, le_rfl, ?_⟩
    have hlog_sum := log_wealth_toReal_eq_sum (fun k hk ↦ hpos k (Finset.mem_range.mpr hk))
      (fun k hk ↦ hlt k (Finset.mem_range.mpr hk))
    have hWpos : 0 < wealth E t ω := by
      rw [wealth_def, pos_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ (hpos k hk).ne'
    have hWlt : wealth E t ω < ⊤ := by
      rw [wealth_def]; exact ENNReal.prod_lt_top fun k hk ↦ hlt k hk
    have hlog_le : (ENNReal.log (wealth E t ω)).toReal ≤ Real.log (1 / α) := by
      have h1 := ENNReal.logOrderIso.monotone hWle
      rw [ENNReal.logOrderIso_apply, ENNReal.logOrderIso_apply,
        ENNReal.log_ofReal_of_pos (one_div_pos.mpr hα0),
        ← EReal.coe_toReal (ENNReal.log_eq_top_iff.not.mpr hWlt.ne)
          (ENNReal.log_eq_bot_iff.not.mpr hWpos.ne'),
        EReal.coe_le_coe_iff] at h1
      exact h1
    have hΔ_eq : Δ = Ct - Real.log (1 / α) := max_eq_left (by
      by_contra hnp; have h0 : Δ = 0 := max_eq_right (not_le.mp hnp).le; linarith)
    dsimp [ξ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hlog_sum]
    exact div_le_div_of_nonneg_right (by linarith) hB.le
  have hmeas_le : fixedHorizonTypeII P₁ E t α ≤
      P₁.real {ω | ∃ k ≤ t, Δ / B ≤ ∑ j ∈ Finset.range k, ξ j ω} := by
    rw [fixedHorizonTypeII_def, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact hmeas_le.trans hfgl

/-- **The `ν`-clipped betting sequence** (`ex:clipping`): `E^{(ν)}_n = (1 - ν) + ν * E_n`. -/
noncomputable def clippedBet (ν : ℝ) (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - ν) + ENNReal.ofReal ν * E n ω

/-- Definitional unfolding of `clippedBet`. -/
theorem clippedBet_def (ν : ℝ) (E : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    clippedBet ν E n ω = ENNReal.ofReal (1 - ν) + ENNReal.ofReal ν * E n ω := by
  rfl

/-- Clipping preserves `IsBettingSequence` for every `ν ∈ [0, 1]` (`ex:clipping`). -/
theorem isBettingSequence_clippedBet {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] (hE : IsBettingSequence E ℱ P₀) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) :
    IsBettingSequence (clippedBet ν E) ℱ P₀ := by
  refine isBettingSequence_iff.mpr ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · exact measurable_const.add (measurable_const.mul (hE.measurable_step n))
  · have hadd := condLExp_fun_add_left (m := ℱ n) (P := P₀)
      (X := fun _ ↦ ENNReal.ofReal (1 - ν)) (Y := fun ω ↦ ENNReal.ofReal ν * E n ω)
      aemeasurable_const
    have hsm := condLExp_fun_const_mul (m := ℱ n) (P := P₀) (hE.measurable n).aemeasurable
      (ENNReal.ofReal ν)
    filter_upwards [hadd, hsm, hE.condLExp_le_one n] with ω ha hs hle
    have hconst : P₀⁻[fun _ ↦ ENNReal.ofReal (1 - ν) | ℱ n] ω = ENNReal.ofReal (1 - ν) := by
      simp [condLExp_const (hm := ℱ.le n) P₀]
    have hEq : clippedBet ν E n = fun ω' ↦ ENNReal.ofReal (1 - ν) + ENNReal.ofReal ν * E n ω' :=
      funext fun ω' ↦ clippedBet_def ν E n ω'
    calc
      P₀⁻[clippedBet ν E n | ℱ n] ω
          = ENNReal.ofReal (1 - ν) + ENNReal.ofReal ν * P₀⁻[E n | ℱ n] ω := by
            rw [hEq, ha, hconst, hs]
      _ ≤ ENNReal.ofReal (1 - ν) + ENNReal.ofReal ν * 1 :=
            add_le_add_right (mul_le_mul_right hle _) _
      _ = 1 := by
            rw [mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hν1) hν0, sub_add_cancel,
              ENNReal.ofReal_one]

/-- Deterministic floor of `clippedBet` (`ex:clipping`): `1 - ν ≤ E^{(ν)}_n` pointwise. -/
theorem clippedBet_ge_floor {ν : ℝ} {E : ℕ → Ω → ℝ≥0∞} (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (1 - ν) ≤ clippedBet ν E n ω := by
  rw [clippedBet_def]; exact le_self_add

/-- Floor half of `IsFreedmanHyp` for `clippedBet` (`ex:clipping`): with
`b = c + log (1 / (1 - ν))`, `exp (c - b) ≤ E^{(ν)}_n` pointwise. -/
theorem clippedBet_freedman_floor {ν : ℝ} (hν1 : ν < 1) (E : ℕ → Ω → ℝ≥0∞)
    (c : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (Real.exp (c n ω - (c n ω + Real.log (1 / (1 - ν))))) ≤
      clippedBet ν E n ω := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hexp : Real.exp (c n ω - (c n ω + Real.log (1 / (1 - ν)))) = 1 - ν := by
    rw [show c n ω - (c n ω + Real.log (1 / (1 - ν))) = -Real.log (1 / (1 - ν)) by ring,
      one_div, Real.log_inv, neg_neg, Real.exp_log h1ν]
  rw [hexp]
  exact clippedBet_ge_floor n ω

/-- Automatic Cramér negative-moment condition for `clippedBet` at every `s₀ > 0` (`ex:clipping`):
`P₁⁻[(E^{(ν)}_n)^{-s₀} | ℱ_n] ≤ (1 - ν)^{-s₀}` `P₁`-a.s. -/
theorem clippedBet_cramer {ν s₀ : ℝ} (hν1 : ν < 1) (hs₀ : 0 < s₀) (E : ℕ → Ω → ℝ≥0∞)
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁] (n : ℕ) :
    P₁⁻[fun ω ↦ clippedBet ν E n ω ^ (-s₀) | ℱ n] ≤ᵐ[P₁]
      fun _ ↦ ENNReal.ofReal ((1 - ν) ^ (-s₀)) := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hpt : (fun ω ↦ clippedBet ν E n ω ^ (-s₀)) ≤ᵐ[P₁]
      fun _ ↦ ENNReal.ofReal ((1 - ν) ^ (-s₀)) := ae_of_all _ fun ω ↦ by
    have hfl := clippedBet_ge_floor (ν := ν) (E := E) n ω
    have hlt_top : clippedBet ν E n ω ^ (-s₀) ≤ ENNReal.ofReal (1 - ν) ^ (-s₀) := by
      by_cases htop : clippedBet ν E n ω = ⊤
      · rw [htop, ENNReal.top_rpow_of_neg (neg_lt_zero.mpr hs₀)]; exact zero_le (α := ℝ≥0∞)
      · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hfl hs₀.le)
    rwa [ENNReal.ofReal_rpow_of_pos h1ν] at hlt_top
  filter_upwards [condLExp_mono (mΩ := ℱ n) hpt] with ω hω
  simpa [condLExp_const (hm := ℱ.le n) P₁] using hω

/-- Automatic Rung 2 crash-tail bound for `clippedBet` at every exponent `a > 0` (`ex:clipping`):
with `b_n = c_n + log (1 / (1 - ν))` and `K_n = exp (a * b_n)`, for every `x ≥ 0`,
`P₁⁻[1_{E^{(ν)}_n ≤ exp(c_n - x)} | ℱ_n] ≤ K_n * exp (-a * x)` `P₁`-a.s. -/
theorem clippedBet_crash_tail {ν a x : ℝ} (hν1 : ν < 1) (ha : 0 < a) (E : ℕ → Ω → ℝ≥0∞)
    {c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hc_m : ∀ n, Measurable[ℱ n] (c n)) (n : ℕ) :
    let b := fun ω ↦ c n ω + Real.log (1 / (1 - ν))
    let K := fun ω ↦ Real.exp (a * b ω)
    P₁⁻[fun ω ↦ if clippedBet ν E n ω ≤ ENNReal.ofReal (Real.exp (c n ω - x)) then 1 else 0 |
        ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (K ω * Real.exp (-a * x)) := by
  intro b K
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hpt : (fun ω ↦ if clippedBet ν E n ω ≤ ENNReal.ofReal (Real.exp (c n ω - x))
        then (1 : ℝ≥0∞) else 0) ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (K ω * Real.exp (-a * x)) := ae_of_all _ fun ω ↦ by
    dsimp only
    split_ifs with hle
    · have h1 : ENNReal.ofReal (1 - ν) ≤ ENNReal.ofReal (Real.exp (c n ω - x)) :=
        (clippedBet_ge_floor n ω).trans hle
      have h2 : 1 - ν ≤ Real.exp (c n ω - x) :=
        (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h1
      have hlog : Real.log (1 - ν) ≤ c n ω - x := by
        simpa [Real.log_exp] using Real.log_le_log h1ν h2
      have hxb : x ≤ b ω := by dsimp [b]; rw [one_div, Real.log_inv]; linarith
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [K]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · exact zero_le (α := ℝ≥0∞)
  have hK_m : Measurable[ℱ n] (fun ω ↦ ENNReal.ofReal (K ω * Real.exp (-a * x))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul ((hc_m n).add measurable_const))).mul
        measurable_const)
  filter_upwards [condLExp_mono (mΩ := ℱ n) hpt] with ω hω
  rwa [condLExp_eq_self (ℱ.le n) P₁ hK_m] at hω

end RemarksAndExamples

end Papers.arxiv_2609_27766
