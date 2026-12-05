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

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_27766.RungFour

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Rung 4': Bounded Tilted Variance on Regular Conditional Distributions

Formalizes Rung 4' and Remark `rem:tiltvar` of Section 4.4 and Appendix A.7 (`hyp:tiltvar`,
`cor:rung4p`, `rem:tiltvar`) of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from
Lower-Tail Hypotheses* (`arXiv:2609.27766v1`):

* `hyp:tiltvar` & `cor:rung4p`: `condLogLaw` (regular conditional distribution via
  `ProbabilityTheory.condDistrib`), `tiltedCondLogLaw` (exponentially tilted conditional law via
  `Measure.tilted`), `IsTiltedVarianceHyp`, `rung4PrimeMajorant`, `isMajorant_rung4p`,
  `rung4PrimeOptTilt`, `rateFun_rung4p`, `rung4p_typeII_bound`.
* `rem:tiltvar`: `twoPointWitness_subgaussian_not_tiltvar` (equiprobable `{0, 2}` witness satisfying
  `IsSubGaussianHyp` with `σ² = 0` while `Var_{Q_{n,0}}(L_n) = 1`, separating `hyp:tiltvar` from
  `hyp:subgauss`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Private single-horizon helper -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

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
      have : (ae P₁).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P₁)
      obtain ⟨ω, hω⟩ := hCt.exists; simpa using hω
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
      dsimp [Ψ']; by_cases hk0 : k = 0 <;> by_cases hkt : k = t <;> simp [hk0, hkt, hΨ0]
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

end Helpers

/-! ### Rung 4': Bounded tilted variance on regular conditional distributions
(`hyp:tiltvar`, `cor:rung4p`, `rem:tiltvar`) -/

section RungFourPrime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Regular conditional distribution** `P₁(L_n ∈ · | ℱ_n)` of `logIncrementReal E n` given the
sub-σ-algebra `ℱ n`, constructed via `ProbabilityTheory.condDistrib` (`hyp:tiltvar`). -/
noncomputable def condLogLaw (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω)
    [IsFiniteMeasure P₁] (n : ℕ) : Kernel[ℱ n, inferInstance] Ω ℝ :=
  @ProbabilityTheory.condDistrib Ω Ω ℝ
    inferInstance inferInstance inferInstance mΩ (ℱ n) (logIncrementReal E n) id P₁ _

/-- Definitional unfolding of `condLogLaw`. -/
theorem condLogLaw_def (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω)
    [IsFiniteMeasure P₁] (n : ℕ) :
    condLogLaw E ℱ P₁ n =
      @ProbabilityTheory.condDistrib Ω Ω ℝ
        inferInstance inferInstance inferInstance mΩ (ℱ n) (logIncrementReal E n) id P₁ _ := by
  rfl

noncomputable instance instIsMarkovKernelCondLogLaw (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) [IsFiniteMeasure P₁] (n : ℕ) :
    IsMarkovKernel (condLogLaw E ℱ P₁ n) := by
  dsimp [condLogLaw]; infer_instance

/-- **Exponentially tilted conditional law** `Q_{n, s}(ω)` of `L_n` given `ℱ_n` (`eq:h4p`):
tilting `condLogLaw E ℱ P₁ n ω` by `y ↦ -s * y` (any shift `-s * (y - c_n(ω))` cancels in
`Measure.tilted` and leaves `ProbabilityTheory.variance` invariant). -/
noncomputable def tiltedCondLogLaw (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω)
    [IsFiniteMeasure P₁] (n : ℕ) (s : ℝ) (ω : Ω) : Measure ℝ :=
  (condLogLaw E ℱ P₁ n ω).tilted (fun y ↦ -s * y)

/-- Definitional unfolding of `tiltedCondLogLaw`. -/
theorem tiltedCondLogLaw_def (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω)
    [IsFiniteMeasure P₁] (n : ℕ) (s : ℝ) (ω : Ω) :
    tiltedCondLogLaw E ℱ P₁ n s ω =
      (condLogLaw E ℱ P₁ n ω).tilted (fun y ↦ -s * y) := by
  rfl

/-- **Bounded tilted variance** (`hyp:tiltvar`, `eq:h4p`): constant `sMax ∈ (0, ∞]` and
predictable `v_n ≥ 0` such that `P₁`-a.s. for every `n` and every `s ∈ [0, sMax)`,
`anchoredCondMGF P₁ ℱ E c n s < ⊤` and `Var_{Q_{n, s}}(L_n) ≤ v_n` (stated via `evariance` so
infinite-variance laws at `s = 0` are not vacuously accepted by `ENNReal.toReal ⊤ = 0`). -/
def IsTiltedVarianceHyp (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞) (v : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) [IsFiniteMeasure P₁] : Prop :=
  0 < sMax ∧
    (∀ n : ℕ, Measurable[ℱ n] (v n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, 0 ≤ v n ω) ∧
    (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, anchoredCondMGF P₁ ℱ E c n s ω < ⊤) ∧
    (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, ProbabilityTheory.evariance id (tiltedCondLogLaw E ℱ P₁ n s ω) ≤
        ENNReal.ofReal (v n ω))

/-- Definitional unfolding of `IsTiltedVarianceHyp`. -/
theorem isTiltedVarianceHyp_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (sMax : ℝ≥0∞)
    (v : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) [IsFiniteMeasure P₁] :
    IsTiltedVarianceHyp E c sMax v ℱ P₁ =
      (0 < sMax ∧
        (∀ n : ℕ, Measurable[ℱ n] (v n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ v n ω) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, anchoredCondMGF P₁ ℱ E c n s ω < ⊤) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, ProbabilityTheory.evariance id (tiltedCondLogLaw E ℱ P₁ n s ω) ≤
            ENNReal.ofReal (v n ω))) := by
  rfl

/-- Characterization of `IsTiltedVarianceHyp`. -/
@[simp]
theorem isTiltedVarianceHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {v : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsFiniteMeasure P₁] :
    IsTiltedVarianceHyp E c sMax v ℱ P₁ ↔
      0 < sMax ∧
        (∀ n : ℕ, Measurable[ℱ n] (v n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, 0 ≤ v n ω) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, anchoredCondMGF P₁ ℱ E c n s ω < ⊤) ∧
        (∀ n : ℕ, ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < sMax →
          ∀ᵐ ω ∂P₁, ProbabilityTheory.evariance id (tiltedCondLogLaw E ℱ P₁ n s ω) ≤
            ENNReal.ofReal (v n ω)) := by
  rfl

/-- Shifting the tilting exponent by `s * c` does not change `Measure.tilted` or `variance`. -/
theorem tiltedCondLogLaw_eq_tilted_sub (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) [IsFiniteMeasure P₁] (n : ℕ) (s : ℝ) (ω : Ω) :
    tiltedCondLogLaw E ℱ P₁ n s ω =
      (condLogLaw E ℱ P₁ n ω).tilted (fun y ↦ -s * (y - c n ω)) := by
  have hfun : (fun y : ℝ ↦ -s * (y - c n ω)) = fun y ↦ -s * y + s * c n ω := by ext y; ring
  rw [tiltedCondLogLaw, hfun, Measure.tilted, Measure.tilted]
  have hint : ∫ y, Real.exp (-s * y + s * c n ω) ∂(condLogLaw E ℱ P₁ n ω) =
      (∫ y, Real.exp (-s * y) ∂(condLogLaw E ℱ P₁ n ω)) * Real.exp (s * c n ω) := by
    simp_rw [Real.exp_add]
    exact integral_mul_const _ _
  rw [hint]
  congr with y
  rw [Real.exp_add, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- Conditional Lebesgue expectation of `ENNReal.ofReal (f (ω, L_n ω))` equals `P₁`-a.s. the
Lebesgue integral of `ENNReal.ofReal (f (ω, y))` against `condLogLaw`. -/
private lemma condLExp_ofReal_pair_ae_eq_lintegral {E : ℕ → Ω → ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (n : ℕ) {f : Ω × ℝ → ℝ}
    (hf : @Measurable (Ω × ℝ) ℝ ((ℱ n).prod inferInstance) inferInstance f) :
    P₁⁻[fun ω ↦ ENNReal.ofReal (f (ω, logIncrementReal E n ω)) | ℱ n] =ᵐ[P₁]
      fun ω ↦ ∫⁻ y, ENNReal.ofReal (f (ω, y)) ∂(condLogLaw E ℱ P₁ n ω) := by
  have hm : ℱ n ≤ mΩ := ℱ.le n
  have hL : Measurable (logIncrementReal E n) :=
    (measurable_logIncrementReal hE n).mono (ℱ.le (n + 1)) le_rfl
  have hid : @Measurable Ω Ω mΩ (ℱ n) id := measurable_id'' hm
  have hf_meas : @Measurable (Ω × ℝ) ℝ≥0∞ ((ℱ n).prod inferInstance) inferInstance
      (fun p ↦ ENNReal.ofReal (f p)) := ENNReal.measurable_ofReal.comp hf
  have hkern_meas : Measurable[ℱ n]
      (fun ω ↦ ∫⁻ y, ENNReal.ofReal (f (ω, y)) ∂(condLogLaw E ℱ P₁ n ω)) := by
    rw [condLogLaw]
    exact hf_meas.lintegral_kernel_prod_right'
  refine (ae_eq_condLExp hm P₁ _ hkern_meas fun s hs ↦ ?_).symm
  have hcomp : ((P₁.trim hm) ⊗ₘ condLogLaw E ℱ P₁ n) =
      @Measure.map Ω (Ω × ℝ) mΩ ((ℱ n).prod inferInstance)
        (fun ω ↦ (id ω, logIncrementReal E n ω)) P₁ := by
    rw [trim_eq_map hm, condLogLaw]
    exact compProd_map_condDistrib (mβ := ℱ n)
      (@Measurable.aemeasurable Ω Ω mΩ (ℱ n) id P₁ hid) hL.aemeasurable
  calc
    ∫⁻ ω in s, ∫⁻ y, ENNReal.ofReal (f (ω, y)) ∂(condLogLaw E ℱ P₁ n ω) ∂P₁
        = ∫⁻ ω in s, ∫⁻ y, ENNReal.ofReal (f (ω, y)) ∂(condLogLaw E ℱ P₁ n ω) ∂(P₁.trim hm) :=
          (setLIntegral_trim hm hkern_meas hs).symm
    _ = ∫⁻ p in s ×ˢ (univ : Set ℝ), ENNReal.ofReal (f p)
          ∂((P₁.trim hm) ⊗ₘ condLogLaw E ℱ P₁ n) := by
          simpa only [setLIntegral_univ] using
            (Measure.setLIntegral_compProd (mα := ℱ n) (μ := P₁.trim hm)
              (κ := condLogLaw E ℱ P₁ n) hf_meas hs MeasurableSet.univ).symm
    _ = ∫⁻ p in s ×ˢ (univ : Set ℝ), ENNReal.ofReal (f p)
          ∂(@Measure.map Ω (Ω × ℝ) mΩ ((ℱ n).prod inferInstance)
            (fun ω ↦ (id ω, logIncrementReal E n ω)) P₁) := by rw [hcomp]
    _ = ∫⁻ ω in (fun ω ↦ (id ω, logIncrementReal E n ω)) ⁻¹' (s ×ˢ (univ : Set ℝ)),
          ENNReal.ofReal (f (ω, logIncrementReal E n ω)) ∂P₁ :=
          @setLIntegral_map Ω (Ω × ℝ) mΩ ((ℱ n).prod inferInstance) P₁
            (fun p ↦ ENNReal.ofReal (f p)) (fun ω ↦ (id ω, logIncrementReal E n ω))
            (s ×ˢ (univ : Set ℝ)) (hs.prod MeasurableSet.univ) hf_meas (hid.prodMk hL)
    _ = ∫⁻ ω in s, ENNReal.ofReal (f (ω, logIncrementReal E n ω)) ∂P₁ := by
          rw [show (fun ω ↦ (id ω, logIncrementReal E n ω)) ⁻¹' (s ×ˢ (univ : Set ℝ)) = s by
            ext ω; simp]

/-- Bridge between `anchoredCondMGF` and the `mgf` of `id` under `condLogLaw E ℱ P₁ n ω`. -/
private lemma anchoredCondMGF_ae_eq_exp_mul_mgf_condLogLaw {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (n : ℕ) (s : ℝ) :
    anchoredCondMGF P₁ ℱ E c n s =ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂(condLogLaw E ℱ P₁ n ω) := by
  have hEmeas : Measurable (E n) := (hE n).mono (ℱ.le (n + 1)) le_rfl
  have hE_pos := hc.ae_pos (fun k ↦ (hE k).mono (ℱ.le (k + 1)) le_rfl) n
  have hpull := anchoredCondMGF_ae_eq_mul_condLExp P₁ (hc.measurable_pred n) hEmeas s
  have hcongr : P₁⁻[fun ω ↦ E n ω ^ (-s) | ℱ n] =ᵐ[P₁]
      P₁⁻[fun ω ↦ ENNReal.ofReal (Real.exp (-s * logIncrementReal E n ω)) | ℱ n] := by
    refine condLExp_congr_ae ?_
    filter_upwards [hE_pos, hE_lt n] with ω hpos hlt
    exact rpow_neg_eq_ofReal_exp_logIncrementReal hpos hlt s
  have hkern := condLExp_ofReal_pair_ae_eq_lintegral (P₁ := P₁) hE n
    (f := fun p : Ω × ℝ ↦ Real.exp (-s * p.2))
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp
      (@measurable_snd Ω ℝ (ℱ n) inferInstance))
  filter_upwards [hpull, hcongr, hkern] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- Convergence of `mgf id κ (-ε k)` to `1` when `0 ≤ ε k ≤ t` and `ε k → 0`. -/
private lemma tendsto_mgf_neg_of_tendsto_zero {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {t : ℝ} (hint : Integrable (fun y : ℝ ↦ Real.exp (-t * y)) κ)
    {ε : ℕ → ℝ} (hε0 : ∀ k, 0 ≤ ε k) (hεt : ∀ k, ε k ≤ t) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ mgf id κ (-ε k)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k ↦ ∫ y : ℝ, Real.exp (-ε k * y) ∂κ) atTop
      (𝓝 (∫ y : ℝ, Real.exp (-0 * y) ∂κ)) :=
    tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ 1 + Real.exp (-t * y))
      (F := fun k y ↦ Real.exp (-ε k * y))
      (fun k ↦ (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
      ((integrable_const 1).add hint)
      (fun k ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        rcases le_total 0 y with hy | hy
        · have : Real.exp (-ε k * y) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hε0 k)) hy)
          linarith [Real.exp_pos (-t * y)]
        · have : Real.exp (-ε k * y) ≤ Real.exp (-t * y) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg (hεt k)) hy)
          linarith)
      (ae_of_all _ fun y ↦ (Real.continuous_exp.tendsto _).comp ((hlim.neg).mul_const y))
  simpa [mgf, Real.exp_zero] using h0

/-- Analytic upper-bound lemma for Rung 4': if `κ` is a probability measure on `ℝ`, `(-s₀, 0] ⊆
integrableExpSet id κ`, `∫⁻ y, ofReal (c₀ - y) dκ ≤ ∫⁻ y, ofReal (y - c₀) dκ` (drift anchor),
and `iteratedDeriv 2 (cgf id κ) (-t) ≤ v₀` for all `t ∈ (0, s₀)`, then
`s * c₀ + cgf id κ (-s) ≤ v₀ * s^2 / 2` for all `s ∈ [0, s₀)`. -/
private lemma anchored_cgf_le_quad_of_tilted_var {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {s₀ c₀ v₀ : ℝ} (_hs₀ : 0 < s₀) (hv₀ : 0 ≤ v₀)
    (hint : ∀ t : ℝ, 0 ≤ t → t < s₀ → Integrable (fun y : ℝ ↦ Real.exp (-t * y)) κ)
    (_hdrift_lt : ∫⁻ y : ℝ, ENNReal.ofReal (c₀ - y) ∂κ < ⊤)
    (hdrift : ∫⁻ y : ℝ, ENNReal.ofReal (c₀ - y) ∂κ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (y - c₀) ∂κ)
    (hvar : ∀ t : ℝ, 0 < t → t < s₀ → iteratedDeriv 2 (cgf id κ) (-t) ≤ v₀) :
    ∀ s : ℝ, 0 ≤ s → s < s₀ → s * c₀ + cgf id κ (-s) ≤ v₀ * s ^ 2 / 2 := by
  intro s hs0 hs_lt
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp
  -- Step 1: every `u ∈ (-s₀, 0)` belongs to `interior (integrableExpSet id κ)`.
  have hmem_int : ∀ u : ℝ, -s₀ < u → u < 0 → u ∈ interior (integrableExpSet id κ) := by
    intro u hu_lo hu_hi
    let a : ℝ := (u - s₀) / 2
    have ha_mem : a ∈ integrableExpSet id κ := by
      simpa [integrableExpSet] using hint (-a) (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    have hsub : Ioo a 0 ⊆ integrableExpSet id κ := fun z hz ↦
      convex_integrableExpSet.ordConnected.out ha_mem (by simp [integrableExpSet])
        ⟨hz.1.le, hz.2.le⟩
    exact isOpen_Ioo.subset_interior_iff.mpr hsub ⟨by dsimp [a]; linarith, hu_hi⟩
  -- Step 2: define `g(t) = t * c₀ + cgf id κ (-t)` and show `g''(t) ≤ v₀` on `(0, s₀)`.
  let g : ℝ → ℝ := fun t ↦ t * c₀ + cgf id κ (-t)
  have hg_diff : ∀ t : ℝ, 0 < t → t < s₀ → DifferentiableAt ℝ g t := fun t ht0 hts ↦
    (differentiableAt_id.mul (differentiableAt_const c₀)).add
      ((analyticAt_cgf (hmem_int (-t) (by linarith) (by linarith))).differentiableAt.comp
        t differentiableAt_id.neg)
  have hg_deriv : ∀ t : ℝ, 0 < t → t < s₀ →
      deriv g t = c₀ - deriv (cgf id κ) (-t) := fun t ht0 hts ↦ by
    have h1 : HasDerivAt (fun x ↦ x * c₀) (1 * c₀) t := (hasDerivAt_id t).mul_const c₀
    have han := (analyticAt_cgf (hmem_int (-t) (by linarith) (by linarith))).differentiableAt
    have h2 : HasDerivAt (fun x ↦ cgf id κ (-x)) (deriv (cgf id κ) (-t) * (-1)) t :=
      han.hasDerivAt.comp t (hasDerivAt_id t).neg
    have h12 := (h1.add h2).deriv
    change deriv ((fun x ↦ x * c₀) + fun x ↦ cgf id κ (-x)) t = c₀ - deriv (cgf id κ) (-t)
    rw [h12]; ring
  have hdg_hasDeriv : ∀ t : ℝ, 0 < t → t < s₀ →
      HasDerivAt (deriv g) (iteratedDeriv 2 (cgf id κ) (-t)) t := fun t ht0 hts ↦ by
    have heq : deriv g =ᶠ[𝓝 t] fun x ↦ c₀ - deriv (cgf id κ) (-x) := by
      filter_upwards [Ioo_mem_nhds ht0 hts] with x hx using hg_deriv x hx.1 hx.2
    have hderiv_an : AnalyticAt ℝ (deriv (cgf id κ)) (-t) :=
      (analyticAt_cgf (hmem_int (-t) (by linarith) (by linarith))).iterated_deriv 1
    have h1 : HasDerivAt (fun x ↦ c₀ - deriv (cgf id κ) (-x))
        (0 - deriv (deriv (cgf id κ)) (-t) * (-1)) t :=
      (hasDerivAt_const t c₀).sub
        (hderiv_an.differentiableAt.hasDerivAt.comp t (hasDerivAt_id t).neg)
    have h2 : iteratedDeriv 2 (cgf id κ) (-t) = deriv (deriv (cgf id κ)) (-t) := by
      simp [iteratedDeriv_succ]
    have h3 : HasDerivAt (fun x ↦ c₀ - deriv (cgf id κ) (-x))
        (iteratedDeriv 2 (cgf id κ) (-t)) t := by convert h1 using 1; linarith
    exact h3.congr_of_eventuallyEq heq
  have hdg_diff : ∀ t : ℝ, 0 < t → t < s₀ → DifferentiableAt ℝ (deriv g) t :=
    fun t ht0 hts ↦ (hdg_hasDeriv t ht0 hts).differentiableAt
  have hdg_deriv : ∀ t : ℝ, 0 < t → t < s₀ →
      deriv (deriv g) t = iteratedDeriv 2 (cgf id κ) (-t) :=
    fun t ht0 hts ↦ (hdg_hasDeriv t ht0 hts).deriv
  -- Step 3: `t ↦ deriv g t - v₀ * t` is antitone on `(0, s₀)`.
  let h : ℝ → ℝ := fun t ↦ deriv g t - v₀ * t
  have hh_anti : AntitoneOn h (Ioo 0 s₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 s₀)
      (fun t ht ↦ ((hdg_diff t ht.1 ht.2).sub
        ((differentiableAt_const v₀).mul differentiableAt_id)).continuousAt.continuousWithinAt)
      (by rw [interior_Ioo]; exact fun t ht ↦ ((hdg_diff t ht.1 ht.2).sub
        ((differentiableAt_const v₀).mul differentiableAt_id)).differentiableWithinAt)
      (by
        rw [interior_Ioo]
        intro t ht
        have h1 : HasDerivAt (fun x ↦ deriv g x - v₀ * x)
            (deriv (deriv g) t - v₀ * 1) t :=
          (hdg_diff t ht.1 ht.2).hasDerivAt.sub ((hasDerivAt_id t).const_mul v₀)
        dsimp [h]
        rw [h1.deriv, hdg_deriv t ht.1 ht.2, mul_one, sub_nonpos]
        exact hvar t ht.1 ht.2)
  -- Step 4: show `∀ t ∈ Ioo 0 s₀, deriv g t ≤ v₀ * t`.
  have hderiv_le : ∀ t : ℝ, 0 < t → t < s₀ → deriv g t ≤ v₀ * t := by
    intro t ht0 hts
    by_contra hgt
    push Not at hgt
    set δ₀ : ℝ := deriv g t - v₀ * t
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hgt
    have hge_eps : ∀ ε : ℝ, 0 < ε → ε ≤ t → δ₀ ≤ deriv g ε := fun ε hε0 hεt ↦ by
      have h1 : h t ≤ h ε := hh_anti ⟨hε0, lt_of_le_of_lt hεt hts⟩ ⟨ht0, hts⟩ hεt
      dsimp [h, δ₀] at h1 ⊢
      nlinarith [mul_nonneg hv₀ hε0.le]
    let ε : ℕ → ℝ := fun k ↦ t / ((k : ℝ) + 1)
    have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
    have hε_le : ∀ k : ℕ, ε k ≤ t := fun k ↦ by
      dsimp [ε]; exact div_le_self ht0.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hm_neg : ∀ u : ℝ,
        AEStronglyMeasurable (fun y : ℝ ↦ max (-y) 0 * Real.exp (-u * y)) κ := fun u ↦
      ((measurable_id.neg.max measurable_const).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    have hm_pos : ∀ u : ℝ,
        AEStronglyMeasurable (fun y : ℝ ↦ max y 0 * Real.exp (-u * y)) κ := fun u ↦
      ((measurable_id.max measurable_const).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    have hlim_exp : ∀ c y : ℝ, Tendsto (fun k ↦ c * Real.exp (-ε k * y)) atTop (𝓝 c) :=
      fun c y ↦ by
        simpa [Real.exp_zero] using tendsto_const_nhds.mul
          ((Real.continuous_exp.tendsto _).comp ((hε_tendsto.neg).mul_const y))
    have hmgf_lim : Tendsto (fun k ↦ mgf id κ (-ε k)) atTop (𝓝 1) :=
      tendsto_mgf_neg_of_tendsto_zero (hint t ht0.le hts)
        (fun k ↦ (hε_pos k).le) hε_le hε_tendsto
    have hnum_le : ∀ k : ℕ, (∫ y : ℝ, y * Real.exp (-ε k * y) ∂κ) ≤
        (c₀ - δ₀) * mgf id κ (-ε k) := fun k ↦ by
      have hmemk := hmem_int (-ε k) (by linarith [hε_le k]) (by linarith [hε_pos k])
      have hdk := hg_deriv (ε k) (hε_pos k) (lt_of_le_of_lt (hε_le k) hts)
      have hmgf_pos : 0 < mgf id κ (-ε k) := mgf_pos (interior_subset hmemk)
      have hle1 : deriv (cgf id κ) (-ε k) ≤ c₀ - δ₀ := by
        linarith [hge_eps (ε k) (hε_pos k) (hε_le k), hdk]
      rw [deriv_cgf hmemk, div_le_iff₀ hmgf_pos] at hle1
      simpa [id] using hle1
    have hneg_dom : Integrable (fun y : ℝ ↦ max (-y) 0 * Real.exp (-t * y)) κ := by
      have habs := integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet
        (hmem_int (-t) (by linarith) (by linarith)) zero_le_one
      simp only [Real.rpow_one, id_eq] at habs
      refine habs.mono' (hm_neg t) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rcases le_total 0 y with hy | hy
      · rw [max_eq_right (neg_nonpos.mpr hy)]; exact abs_nonneg y
      · rw [max_eq_left (neg_nonneg.mpr hy), abs_of_nonpos hy]
    have hneg_le_pt : ∀ k : ℕ, ∀ y : ℝ,
        max (-y) 0 * Real.exp (-ε k * y) ≤ max (-y) 0 * Real.exp (-t * y) := fun k y ↦ by
      rcases le_total 0 y with hy | hy
      · simp [max_eq_right (neg_nonpos.mpr hy)]
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg (hε_le k)) hy))
          (le_max_right _ _)
    have hneg_int_k : ∀ k : ℕ, Integrable (fun y : ℝ ↦ max (-y) 0 * Real.exp (-ε k * y)) κ :=
      fun k ↦ hneg_dom.mono' (hm_neg (ε k)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
        exact hneg_le_pt k y)
    have hneg_lim : Tendsto (fun k ↦ ∫ y : ℝ, max (-y) 0 * Real.exp (-ε k * y) ∂κ) atTop
        (𝓝 (∫ y : ℝ, max (-y) 0 ∂κ)) :=
      tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ max (-y) 0 * Real.exp (-t * y))
        (F := fun k y ↦ max (-y) 0 * Real.exp (-ε k * y))
        (fun k ↦ hm_neg (ε k)) hneg_dom
        (fun k ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
          exact hneg_le_pt k y)
        (ae_of_all _ fun y ↦ hlim_exp (max (-y) 0) y)
    have hpos_int_k : ∀ k : ℕ, Integrable (fun y : ℝ ↦ max y 0 * Real.exp (-ε k * y)) κ :=
      fun k ↦ by
        have habs := integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet
          (hmem_int (-ε k) (by linarith [hε_le k]) (by linarith [hε_pos k])) zero_le_one
        simp only [Real.rpow_one, id_eq] at habs
        refine habs.mono' (hm_pos (ε k)) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rcases le_total 0 y with hy | hy
        · rw [max_eq_left hy, abs_of_nonneg hy]
        · rw [max_eq_right hy]; exact abs_nonneg y
    have hsplit_k : ∀ k : ℕ,
        (∫ y : ℝ, y * Real.exp (-ε k * y) ∂κ) =
          (∫ y : ℝ, max y 0 * Real.exp (-ε k * y) ∂κ) -
            (∫ y : ℝ, max (-y) 0 * Real.exp (-ε k * y) ∂κ) := fun k ↦ by
      rw [← integral_sub (hpos_int_k k) (hneg_int_k k)]
      congr with y
      rcases le_total 0 y with hy | hy
      · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]; ring
      · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]; ring
    have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := κ)
      (f := fun k y ↦ ENNReal.ofReal (max y 0 * Real.exp (-ε k * y)))
      (F := fun y ↦ ENNReal.ofReal (max y 0))
      (fun k ↦
        ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable (hm_pos (ε k)).aemeasurable)
      (ae_of_all _ fun y k m hkm ↦ by
        rcases le_total 0 y with hy | hy
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) hy))
            (le_max_right _ _))
          dsimp [ε]
          exact div_le_div_of_nonneg_left ht0.le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hkm 1)
        · simp [max_eq_right hy])
      (ae_of_all _ fun y ↦ ENNReal.tendsto_ofReal (hlim_exp (max y 0) y))
    have hpos_finite : ∫⁻ y : ℝ, ENNReal.ofReal (max y 0) ∂κ < ⊤ := by
      set B : ℝ := |c₀ - δ₀| * (1 + mgf id κ (-t)) +
        ∫ y : ℝ, max (-y) 0 * Real.exp (-t * y) ∂κ
      refine lt_of_le_of_lt (b := ENNReal.ofReal B)
        (le_of_tendsto hmct (Eventually.of_forall fun k ↦ ?_)) ENNReal.ofReal_lt_top
      rw [← ofReal_integral_eq_lintegral_ofReal (hpos_int_k k)
        (ae_of_all _ fun _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmemk := hmem_int (-ε k) (by linarith [hε_le k]) (by linarith [hε_pos k])
      have hmgf_pos : 0 < mgf id κ (-ε k) := mgf_pos (interior_subset hmemk)
      have hmgf_ub : mgf id κ (-ε k) ≤ 1 + mgf id κ (-t) := by
        have h1c : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂κ := by simp
        have hint_ek : Integrable (fun y : ℝ ↦ Real.exp (-ε k * y)) κ := by
          simpa [integrableExpSet, id_eq] using interior_subset hmemk
        simp only [mgf, id_eq]
        rw [h1c, ← integral_add (integrable_const 1) (hint t ht0.le hts)]
        refine integral_mono hint_ek ((integrable_const 1).add (hint t ht0.le hts)) fun y ↦ ?_
        rcases le_total 0 y with hy | hy
        · have : Real.exp (-ε k * y) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hε_pos k).le) hy)
          linarith [Real.exp_pos (-t * y)]
        · have : Real.exp (-ε k * y) ≤ Real.exp (-t * y) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg (hε_le k)) hy)
          linarith
      have hneg_le := integral_mono (hneg_int_k k) hneg_dom (hneg_le_pt k)
      have h1 : (c₀ - δ₀) * mgf id κ (-ε k) ≤ |c₀ - δ₀| * (1 + mgf id κ (-t)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) hmgf_pos.le).trans
          (mul_le_mul_of_nonneg_left hmgf_ub (abs_nonneg _))
      linarith [hnum_le k, hsplit_k k]
    have hpos_int : Integrable (fun y : ℝ ↦ max y 0) κ := by
      refine ⟨(measurable_id.max measurable_const).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      rwa [show (fun y : ℝ ↦ ‖max y 0‖ₑ) = fun y ↦ ENNReal.ofReal (max y 0) by
        ext y; exact Real.eNorm_of_nonneg (le_max_right _ _)]
    have hint_neg_pt : Integrable (fun y : ℝ ↦ max (-y) 0) κ := by
      refine hneg_dom.mono' (measurable_id.neg.max measurable_const).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      rcases le_total 0 y with hy | hy
      · simp [max_eq_right (neg_nonpos.mpr hy)]
      · exact le_mul_of_one_le_right (le_max_right _ _)
          (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht0.le) hy))
    have hpos_lim : Tendsto (fun k ↦ ∫ y : ℝ, max y 0 * Real.exp (-ε k * y) ∂κ) atTop
        (𝓝 (∫ y : ℝ, max y 0 ∂κ)) :=
      tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ max y 0)
        (F := fun k y ↦ max y 0 * Real.exp (-ε k * y))
        (fun k ↦ hm_pos (ε k)) hpos_int
        (fun k ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
          rcases le_total 0 y with hy | hy
          · exact mul_le_of_le_one_right (le_max_right _ _) (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hε_pos k).le) hy))
          · simp [max_eq_right hy])
        (ae_of_all _ fun y ↦ hlim_exp (max y 0) y)
    have hlim_rhs : Tendsto (fun k ↦ (c₀ - δ₀) * mgf id κ (-ε k) +
        ∫ y : ℝ, max (-y) 0 * Real.exp (-ε k * y) ∂κ)
        atTop (𝓝 (c₀ - δ₀ + ∫ y : ℝ, max (-y) 0 ∂κ)) := by
      simpa [mul_one] using (tendsto_const_nhds.mul hmgf_lim).add hneg_lim
    have hreal_bound : ∫ y : ℝ, max y 0 ∂κ ≤ c₀ - δ₀ + ∫ y : ℝ, max (-y) 0 ∂κ :=
      le_of_tendsto_of_tendsto' hpos_lim hlim_rhs fun k ↦ by linarith [hnum_le k, hsplit_k k]
    have hint_id : Integrable id κ := (hpos_int.sub hint_neg_pt).congr (ae_of_all _ fun y ↦ by
      rcases le_total 0 y with hy | hy
      · simp [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
      · simp [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)])
    have hsub_int : Integrable (fun y : ℝ ↦ y - c₀) κ := hint_id.sub (integrable_const c₀)
    have hint_c : Integrable (fun y : ℝ ↦ max (c₀ - y) 0) κ :=
      (hsub_int.neg.pos_part).congr (ae_of_all _ fun y ↦ by simp [neg_sub])
    have hneg_c : (∫⁻ y : ℝ, ENNReal.ofReal (c₀ - y) ∂κ).toReal =
        ∫ y : ℝ, max (c₀ - y) 0 ∂κ := by
      rw [show (fun y : ℝ ↦ ENNReal.ofReal (c₀ - y)) = fun y ↦ ENNReal.ofReal (max (c₀ - y) 0) by
          ext y; simp [ENNReal.ofReal_max],
        ← ofReal_integral_eq_lintegral_ofReal hint_c (ae_of_all _ fun _ ↦ le_max_right _ _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ : ℝ ↦ le_max_right _ (0 : ℝ))]
    have hpos_eq : ∫⁻ y : ℝ, ENNReal.ofReal (y - c₀) ∂κ =
        ENNReal.ofReal (∫ y : ℝ, max (y - c₀) 0 ∂κ) := by
      rw [show (fun y : ℝ ↦ ENNReal.ofReal (y - c₀)) = fun y ↦ ENNReal.ofReal (max (y - c₀) 0) by
          ext y; simp [ENNReal.ofReal_max],
        ← ofReal_integral_eq_lintegral_ofReal hsub_int.pos_part
          (ae_of_all _ fun _ ↦ le_max_right _ _)]
    have h1 := ENNReal.toReal_mono (hpos_eq ▸ ENNReal.ofReal_lt_top).ne hdrift
    rw [hneg_c, hpos_eq,
      ENNReal.toReal_ofReal (integral_nonneg fun _ : ℝ ↦ le_max_right _ (0 : ℝ))] at h1
    have h0_le : 0 ≤ ∫ y : ℝ, (y - c₀) ∂κ := by
      have hdiff : ∫ y : ℝ, (max (y - c₀) 0 - max (c₀ - y) 0) ∂κ =
          (∫ y : ℝ, max (y - c₀) 0 ∂κ) - ∫ y : ℝ, max (c₀ - y) 0 ∂κ :=
        integral_sub hsub_int.pos_part hint_c
      rw [show (fun y : ℝ ↦ max (y - c₀) 0 - max (c₀ - y) 0) = fun y ↦ y - c₀ by
        ext y; rcases le_total c₀ y with hy | hy
        · simp [max_eq_left (sub_nonneg.mpr hy), max_eq_right (sub_nonpos.mpr hy)]
        · simp [max_eq_right (sub_nonpos.mpr hy), max_eq_left (sub_nonneg.mpr hy)]] at hdiff
      linarith
    have hsub_eq : ∫ y : ℝ, (y - c₀) ∂κ =
        (∫ y : ℝ, max y 0 ∂κ) - (∫ y : ℝ, max (-y) 0 ∂κ) - c₀ := by
      have h1 : ∫ y : ℝ, (y - c₀) ∂κ = (∫ y : ℝ, y ∂κ) - ∫ _ : ℝ, c₀ ∂κ :=
        integral_sub hint_id (integrable_const c₀)
      rw [h1, integral_const, ← integral_sub hpos_int hint_neg_pt]
      simp only [measure_univ, ENNReal.toReal_one, one_smul, Measure.real]
      congr 2 with y; rcases le_total 0 y with hy | hy
      · simp [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
      · simp [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
    linarith
  -- Step 5: integrate `deriv g u ≤ v₀ * u` from `0` to `s` via MVT on `[ε k, s]` and `g(ε k) → 0`.
  let ε : ℕ → ℝ := fun k ↦ s / ((k : ℝ) + 2)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lt_s : ∀ k : ℕ, ε k < s := fun k ↦ by
    dsimp [ε]; exact div_lt_self hs_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmgf_lim : Tendsto (fun k ↦ mgf id κ (-ε k)) atTop (𝓝 1) :=
    tendsto_mgf_neg_of_tendsto_zero (hint s hs_pos.le hs_lt)
      (fun k ↦ (hε_pos k).le) (fun k ↦ (hε_lt_s k).le) hε_tendsto
  have hg_lim : Tendsto (fun k ↦ g (ε k)) atTop (𝓝 0) := by
    have hcgf_lim : Tendsto (fun k ↦ cgf id κ (-ε k)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hmgf_lim
    simpa [g, Real.log_one] using (hε_tendsto.mul_const c₀).add hcgf_lim
  let F : ℝ → ℝ := fun u ↦ g u - v₀ * u ^ 2 / 2
  have hF_bound_k : ∀ k : ℕ, F s ≤ F (ε k) := fun k ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope F (hε_lt_s k)
      (fun x hx ↦ ((hg_diff x (lt_of_lt_of_le (hε_pos k) hx.1)
        (lt_of_le_of_lt hx.2 hs_lt)).continuousAt.sub
        (((differentiableAt_const v₀).mul (differentiableAt_id.pow 2)).div_const
          2).continuousAt).continuousWithinAt)
      (fun x hx ↦ ((hg_diff x (lt_trans (hε_pos k) hx.1) (lt_trans hx.2 hs_lt)).sub
        (((differentiableAt_const v₀).mul (differentiableAt_id.pow 2)).div_const
          2)).differentiableWithinAt)
    have hdF : deriv F ξ = deriv g ξ - v₀ * ξ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ v₀ * x ^ 2 / 2) (v₀ * (2 * ξ ^ 1) / 2) ξ :=
        ((hasDerivAt_pow 2 ξ).const_mul v₀).div_const 2
      have hsub := ((hg_diff ξ (lt_trans (hε_pos k) hξ.1)
        (lt_trans hξ.2 hs_lt)).hasDerivAt.sub h1).deriv
      change deriv (g - fun x : ℝ ↦ v₀ * x ^ 2 / 2) ξ = deriv g ξ - v₀ * ξ
      rw [hsub]; ring
    have hnonpos : deriv F ξ ≤ 0 := by
      rw [hdF, sub_nonpos]
      exact hderiv_le ξ (lt_trans (hε_pos k) hξ.1) (lt_trans hξ.2 hs_lt)
    have hpos_ds : 0 < s - ε k := sub_pos.mpr (hε_lt_s k)
    have h1 : F s - F (ε k) = deriv F ξ * (s - ε k) := by
      rw [hslope, div_mul_cancel₀ _ hpos_ds.ne']
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hnonpos hpos_ds.le]
  have hF_lim : Tendsto (fun k ↦ F (ε k)) atTop (𝓝 0) := by
    have hq : Tendsto (fun k ↦ v₀ * (ε k) ^ 2 / 2) atTop (𝓝 (v₀ * 0 ^ 2 / 2)) :=
      ((tendsto_const_nhds.mul (hε_tendsto.pow 2)).div_const 2)
    simpa [F] using hg_lim.sub hq
  have hFs_le : F s ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hF_lim hF_bound_k
  dsimp [F, g] at hFs_le
  linarith

/-- Quadratic predictable majorant `ψ_n(s) = v_n * s^2 / 2` of Rung 4' (`cor:rung4p`). -/
noncomputable def rung4PrimeMajorant (v : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (v n ω * s ^ 2 / 2)

/-- Definitional unfolding of `rung4PrimeMajorant`. -/
theorem rung4PrimeMajorant_def (v : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung4PrimeMajorant v n s ω = ENNReal.ofReal (v n ω * s ^ 2 / 2) := by
  rfl

/-- At `s = 0`, `rung4PrimeMajorant` vanishes. -/
@[simp]
theorem rung4PrimeMajorant_zero (v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rung4PrimeMajorant v n 0 ω = 0 := by
  simp [rung4PrimeMajorant_def]

/-- **Rung 4' majorant** (`cor:rung4p`, Appendix A.8): under `IsDriftCertificate` and
`IsTiltedVarianceHyp`, `ψ_n(s) = v_n * s^2 / 2` is a predictable majorant on `[0, sMax)`. -/
theorem isMajorant_rung4p {E : ℕ → Ω → ℝ≥0∞} {c v : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hTV : IsTiltedVarianceHyp E c sMax v ℱ P₁) :
    IsMajorant E c sMax (rung4PrimeMajorant v) ℱ P₁ := by
  obtain ⟨hsMax, hv_meas, hv_nn, hmgf_lt, hvar_le⟩ := isTiltedVarianceHyp_iff.mp hTV
  refine isMajorant_iff.mpr ⟨hsMax, fun n s _ _ ↦ ?_,
    fun n ω ↦ rung4PrimeMajorant_zero v n ω, fun n s hs0 hs_lt_sMax ↦ ?_⟩
  · exact ENNReal.measurable_ofReal.comp (((hv_meas n).mul measurable_const).div_const 2)
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [anchoredCondCGF_zero]
    exact ae_of_all _ fun ω ↦ by simp [rung4PrimeMajorant_zero]
  obtain ⟨s₀, hss₀, hs₀_lt⟩ : ∃ s₀ : ℝ, s < s₀ ∧ ENNReal.ofReal s₀ < sMax := by
    by_cases htop : sMax = ⊤
    · exact ⟨s + 1, by linarith, by simp [htop]⟩
    · have hs_lt_r : s < sMax.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hs_pos.le htop).mp hs_lt_sMax
      refine ⟨(s + sMax.toReal) / 2, by linarith, ?_⟩
      have hlt' : ENNReal.ofReal ((s + sMax.toReal) / 2) < ENNReal.ofReal sMax.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal htop] at hlt'
  have hs₀_pos : 0 < s₀ := lt_trans hs_pos hss₀
  let Q₀ : Set ℚ := {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) < s₀}
  have hQ₀_mgf : ∀ᵐ ω ∂P₁, ∀ q ∈ Q₀,
      ProbabilityTheory.evariance id (tiltedCondLogLaw E ℱ P₁ n (q : ℝ) ω) ≤
        ENNReal.ofReal (v n ω) :=
    (ae_ball_iff (Set.to_countable Q₀)).mpr fun q hq ↦ hvar_le n q hq.1.le
      (lt_trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq.1.le).mpr hq.2) hs₀_lt)
  have hE_pos := hc.ae_pos (fun k ↦ (hE k).mono (ℱ.le (k + 1)) le_rfl) n
  have hneg_congr : P₁⁻[logExcessNeg E c n | ℱ n] =ᵐ[P₁]
      P₁⁻[fun ω ↦ ENNReal.ofReal (c n ω - logIncrementReal E n ω) | ℱ n] :=
    condLExp_congr_ae <| (hE_pos.and (hE_lt n)).mono fun _ ⟨hp, hl⟩ ↦
      logExcessNeg_of_pos_lt_top hp hl
  have hpos_congr : P₁⁻[logExcessPos E c n | ℱ n] =ᵐ[P₁]
      P₁⁻[fun ω ↦ ENNReal.ofReal (logIncrementReal E n ω - c n ω) | ℱ n] :=
    condLExp_congr_ae <| (hE_pos.and (hE_lt n)).mono fun _ ⟨hp, hl⟩ ↦
      logExcessPos_of_pos_lt_top hp hl
  have hn_pair := condLExp_ofReal_pair_ae_eq_lintegral (P₁ := P₁) hE n
    (f := fun p : Ω × ℝ ↦ c n p.1 - p.2)
    ((hc.measurable_pred n).comp measurable_fst |>.sub measurable_snd)
  have hp_pair := condLExp_ofReal_pair_ae_eq_lintegral (P₁ := P₁) hE n
    (f := fun p : Ω × ℝ ↦ p.2 - c n p.1)
    (measurable_snd.sub ((hc.measurable_pred n).comp measurable_fst))
  obtain ⟨_, hfin_neg_ae, hdrift_ae⟩ := isDriftCertificate_iff.mp hc
  filter_upwards [hQ₀_mgf, hmgf_lt n s₀ hs₀_pos.le hs₀_lt,
    anchoredCondMGF_ae_eq_exp_mul_mgf_condLogLaw hE hE_lt hc n s₀,
    anchoredCondMGF_ae_eq_exp_mul_mgf_condLogLaw hE hE_lt hc n s,
    hfin_neg_ae n, hdrift_ae n, hneg_congr, hpos_congr, hn_pair, hp_pair] with
    ω hQ hmgf_s₀ heq_s₀ heq_s hfin_neg hdrift_ineq hn_c hp_c hn_k hp_k
  let κ : Measure ℝ := condLogLaw E ℱ P₁ n ω
  have hκ_prob : IsProbabilityMeasure κ := by dsimp [κ, condLogLaw]; infer_instance
  have hint_s₀ : Integrable (fun y : ℝ ↦ Real.exp (-s₀ * y)) κ := by
    have hprod : ENNReal.ofReal (Real.exp (s₀ * c n ω)) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (-s₀ * y)) ∂κ) < ⊤ := heq_s₀ ▸ hmgf_s₀
    have hint_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (-s₀ * y)) ∂κ < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hprod
      exact lt_irrefl ⊤ hprod
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    rwa [show (fun y : ℝ ↦ ‖Real.exp (-s₀ * y)‖ₑ) = fun y ↦ ENNReal.ofReal (Real.exp (-s₀ * y)) by
      ext y; exact Real.eNorm_of_nonneg (Real.exp_pos _).le]
  have hint_all : ∀ t : ℝ, 0 ≤ t → t < s₀ → Integrable (fun y : ℝ ↦ Real.exp (-t * y)) κ := by
    intro t ht0 hts₀
    refine ((integrable_const (1 : ℝ)).add hint_s₀).mono'
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [Pi.add_apply]
    rcases le_total 0 y with hy | hy
    · have : Real.exp (-t * y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) hy)
      linarith [Real.exp_pos (-s₀ * y)]
    · have : Real.exp (-t * y) ≤ Real.exp (-s₀ * y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg hts₀.le) hy)
      linarith
  have hdrift_lt : ∫⁻ y : ℝ, ENNReal.ofReal (c n ω - y) ∂κ < ⊤ := by
    rw [← hn_k, ← hn_c]; exact hfin_neg
  have hdrift : ∫⁻ y : ℝ, ENNReal.ofReal (c n ω - y) ∂κ ≤
      ∫⁻ y : ℝ, ENNReal.ofReal (y - c n ω) ∂κ := by
    rw [← hn_k, ← hn_c, ← hp_k, ← hp_c]; exact hdrift_ineq
  have hmem_int : ∀ u : ℝ, -s₀ < u → u < 0 → u ∈ interior (integrableExpSet id κ) := by
    intro u hu_lo hu_hi
    let a : ℝ := (u - s₀) / 2
    have ha_mem : a ∈ integrableExpSet id κ := by
      simpa [integrableExpSet, neg_neg] using
        hint_all (-a) (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    have hsub : Ioo a 0 ⊆ integrableExpSet id κ := fun z hz ↦
      convex_integrableExpSet.ordConnected.out ha_mem (by simp [integrableExpSet])
        ⟨hz.1.le, hz.2.le⟩
    exact isOpen_Ioo.subset_interior_iff.mpr hsub ⟨by dsimp [a]; linarith, hu_hi⟩
  have hvar_q : ∀ q ∈ Q₀, iteratedDeriv 2 (cgf id κ) (-(q : ℝ)) ≤ v n ω := by
    intro q hq
    have hvq : ProbabilityTheory.variance id (tiltedCondLogLaw E ℱ P₁ n (q : ℝ) ω) ≤ v n ω := by
      simpa [ProbabilityTheory.variance, ENNReal.toReal_ofReal (hv_nn n ω)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hQ q hq)
    have hvt := variance_tilted_mul (X := id) (μ := κ) (t := -(q : ℝ))
      (hmem_int (-(q : ℝ)) (by linarith [hq.2]) (by linarith [hq.1]))
    have htilt_eq : κ.tilted (fun x ↦ -(q : ℝ) * id x) = tiltedCondLogLaw E ℱ P₁ n (q : ℝ) ω := rfl
    rwa [← htilt_eq, hvt] at hvq
  have hvar : ∀ t : ℝ, 0 < t → t < s₀ → iteratedDeriv 2 (cgf id κ) (-t) ≤ v n ω := by
    intro t ht0 hts₀
    have han_t : AnalyticAt ℝ (iteratedDeriv 2 (cgf id κ)) (-t) := by
      rw [iteratedDeriv_eq_iterate]
      exact (analyticAt_cgf (hmem_int (-t) (by linarith) (by linarith)) :
        AnalyticAt ℝ _ _).iterated_deriv 2
    have hcont : ContinuousAt (fun u : ℝ ↦ iteratedDeriv 2 (cgf id κ) (-u)) t :=
      han_t.continuousAt.comp continuousAt_id.neg
    have hbtwn : ∀ k : ℕ, t < t + (s₀ - t) / ((k : ℝ) + 2) := fun k ↦ by
      have : 0 < (s₀ - t) / ((k : ℝ) + 2) := by positivity
      linarith
    let seq : ℕ → ℚ := fun k ↦ Classical.choose (exists_rat_btwn (hbtwn k))
    have hspec : ∀ k : ℕ, t < (seq k : ℝ) ∧ (seq k : ℝ) < t + (s₀ - t) / ((k : ℝ) + 2) :=
      fun k ↦ Classical.choose_spec (exists_rat_btwn (hbtwn k))
    have hlim_seq : Tendsto (fun k : ℕ ↦ t + (s₀ - t) / ((k : ℝ) + 2)) atTop (𝓝 t) := by
      have h0 : Tendsto (fun k : ℕ ↦ (s₀ - t) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hseq_tendsto : Tendsto (fun k : ℕ ↦ (seq k : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_seq
        (fun k ↦ (hspec k).1.le) (fun k ↦ (hspec k).2.le)
    refine le_of_tendsto' (hcont.tendsto.comp hseq_tendsto) fun k ↦ ?_
    have hk_lt : (s₀ - t) / ((k : ℝ) + 2) < s₀ - t :=
      div_lt_self (sub_pos.mpr hts₀) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hvar_q (seq k) ⟨lt_trans ht0 (hspec k).1, by linarith [(hspec k).2]⟩
  have hcgf_le : s * c n ω + cgf id κ (-s) ≤ v n ω * s ^ 2 / 2 :=
    anchored_cgf_le_quad_of_tilted_var hs₀_pos (hv_nn n ω) hint_all hdrift_lt hdrift hvar s
      hs_pos.le hss₀
  have hint_s : Integrable (fun y : ℝ ↦ Real.exp (-s * y)) κ := hint_all s hs_pos.le hss₀
  have hlint_s : ∫⁻ y, ENNReal.ofReal (Real.exp (-s * y)) ∂κ = ENNReal.ofReal (mgf id κ (-s)) := by
    simp only [mgf, id_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  rw [anchoredCondCGF_def, heq_s, hlint_s,
    ← Real.exp_log (mgf_pos (interior_subset (hmem_int (-s) (by linarith) (by linarith)))),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have hexp_pos : 0 < Real.exp (s * c n ω + Real.log (mgf id κ (-s))) := Real.exp_pos _
  rw [ENNReal.log_ofReal_of_pos hexp_pos, rung4PrimeMajorant_def,
    EReal.coe_ennreal_ofReal, max_eq_left (by have := hv_nn n ω; positivity),
    EReal.coe_le_coe_iff, Real.log_exp]
  exact hcgf_le

/-- Optimizing tilt `s* = min (x / V) sMax` of Rung 4' (`eq:sstar-rung4p`). -/
noncomputable def rung4PrimeOptTilt (sMax : ℝ≥0∞) (V x : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (x / V)) sMax

/-- Definitional unfolding of `rung4PrimeOptTilt`. -/
theorem rung4PrimeOptTilt_def (sMax : ℝ≥0∞) (V x : ℝ) :
    rung4PrimeOptTilt sMax V x = min (ENNReal.ofReal (x / V)) sMax := by
  rfl

/-- Helper for `rateFun_rung4p` when `sMax ≠ ⊤`. -/
private lemma rateFun_rung4_lt_top {sMax : ℝ≥0∞} (hsMax : 0 < sMax) (htop : sMax ≠ ⊤)
    {V x : ℝ} (hV : 0 < V) (hx : 0 ≤ x) :
    rateFun sMax (rung4AggFn V) x =
      if x ≤ sMax.toReal * V then ENNReal.ofReal (x ^ 2 / (2 * V))
      else ENNReal.ofReal (sMax.toReal * x - V * sMax.toReal ^ 2 / 2) := by
  set m : ℝ := sMax.toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hsMax.ne' htop
  have hsMax_eq : sMax = ENNReal.ofReal m := (ENNReal.ofReal_toReal htop).symm
  have hlt_iff : ∀ s : ℝ, 0 ≤ s → (ENNReal.ofReal s < sMax ↔ s < m) := fun s hs0 ↦ by
    rw [hsMax_eq]; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0
  have hval : ∀ s : ℝ, s * x - (rung4AggFn V s).toReal =
      x ^ 2 / (2 * V) - V / 2 * (s - x / V) ^ 2 := fun s ↦ by
    rw [rung4AggFn_def, ENNReal.toReal_ofReal (by positivity)]
    field_simp [hV.ne']; ring
  have hlim_m : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((m - m / ((k : ℝ) + 2)) * x -
        (rung4AggFn V (m - m / ((k : ℝ) + 2))).toReal))
      atTop (𝓝 (ENNReal.ofReal (m * x - V * m ^ 2 / 2))) := by
    have h0 : Tendsto (fun k : ℕ ↦ m / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hs_lim : Tendsto (fun k : ℕ ↦ m - m / ((k : ℝ) + 2)) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.sub h0
    have hpoly_lim : Tendsto (fun k : ℕ ↦
        (m - m / ((k : ℝ) + 2)) * x - V * (m - m / ((k : ℝ) + 2)) ^ 2 / 2)
        atTop (𝓝 (m * x - V * m ^ 2 / 2)) :=
      ((hs_lim.mul_const x).sub ((tendsto_const_nhds.mul (hs_lim.pow 2)).div_const 2))
    have hcongr : (fun k : ℕ ↦ ENNReal.ofReal ((m - m / ((k : ℝ) + 2)) * x -
        (rung4AggFn V (m - m / ((k : ℝ) + 2))).toReal)) =
        fun k : ℕ ↦ ENNReal.ofReal ((m - m / ((k : ℝ) + 2)) * x -
          V * (m - m / ((k : ℝ) + 2)) ^ 2 / 2) := by
      ext k; rw [rung4AggFn_def, ENNReal.toReal_ofReal (by positivity)]
    rw [hcongr]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpoly_lim
  have hle_lim : ENNReal.ofReal (m * x - V * m ^ 2 / 2) ≤ rateFun sMax (rung4AggFn V) x := by
    refine le_of_tendsto' hlim_m fun k ↦ ?_
    have hk_pos : 0 < m / ((k : ℝ) + 2) := by positivity
    have hk_lt : m / ((k : ℝ) + 2) < m :=
      div_lt_self hm_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hsk0 : 0 ≤ m - m / ((k : ℝ) + 2) := by linarith
    exact le_rateFun hsk0 ((hlt_iff _ hsk0).mpr (by linarith))
      (by rw [rung4AggFn_def]; exact ENNReal.ofReal_ne_top)
  split_ifs with hxm
  · refine le_antisymm ?_ ?_
    · refine rateFun_le fun s _ _ _ ↦ ?_
      rw [hval s]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (s - x / V)])
    · by_cases heq : x = m * V
      · have heq_lim : m * x - V * m ^ 2 / 2 = x ^ 2 / (2 * V) := by
          subst heq; field_simp [hV.ne']; ring
        rwa [← heq_lim]
      · have hlt_m : x / V < m := (div_lt_iff₀ hV).mpr (lt_of_le_of_ne hxm heq)
        have hs0 : 0 ≤ x / V := div_nonneg hx hV.le
        have hEq : (x / V) * x - (rung4AggFn V (x / V)).toReal = x ^ 2 / (2 * V) := by
          rw [hval, sub_self]; ring
        rw [← hEq]
        exact le_rateFun hs0 ((hlt_iff _ hs0).mpr hlt_m)
          (by rw [rung4AggFn_def]; exact ENNReal.ofReal_ne_top)
  · push Not at hxm
    refine le_antisymm ?_ hle_lim
    refine rateFun_le fun s hs0 hs_lt _ ↦ ?_
    have hsm : s < m := (hlt_iff s hs0).mp hs_lt
    have hVs : V * s < V * m := mul_lt_mul_of_pos_left hsm hV
    rw [rung4AggFn_def, ENNReal.toReal_ofReal (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sub_pos.mpr hsm]

/-- **Rung 4' piecewise rate function and unified bound** (`cor:rung4p`, `eq:sstar-rung4p`,
`eq:bound-rung4p`): for `0 < V`, `0 < sMax`, and `0 ≤ x`,
* if `sMax = ⊤`, `rateFun ⊤ (rung4AggFn V) x = ENNReal.ofReal (x^2 / (2 * V))`;
* if `sMax < ⊤` with `m = sMax.toReal`, `rateFun sMax (rung4AggFn V) x` equals
  `ENNReal.ofReal (x^2 / (2 * V))` for `x ≤ m * V` and `ENNReal.ofReal (m * x - V * m^2 / 2)` for
  `m * V < x`;
* in every case, `expNegRate (rateFun sMax (rung4AggFn V) x) ≤
  Real.exp (-(x / 2) * (rung4PrimeOptTilt sMax V x).toReal)`. -/
theorem rateFun_rung4p {sMax : ℝ≥0∞} (hsMax : 0 < sMax) {V x : ℝ} (hV : 0 < V) (hx : 0 ≤ x) :
    (sMax = ⊤ → rateFun sMax (rung4AggFn V) x = ENNReal.ofReal (x ^ 2 / (2 * V))) ∧
      (sMax ≠ ⊤ →
        rateFun sMax (rung4AggFn V) x =
          if x ≤ sMax.toReal * V then ENNReal.ofReal (x ^ 2 / (2 * V))
          else ENNReal.ofReal (sMax.toReal * x - V * sMax.toReal ^ 2 / 2)) ∧
      expNegRate (rateFun sMax (rung4AggFn V) x) ≤
        Real.exp (-(x / 2) * (rung4PrimeOptTilt sMax V x).toReal) := by
  refine ⟨fun htop ↦ htop ▸ (rateFun_rung4 hV hx).1,
    fun htop ↦ rateFun_rung4_lt_top hsMax htop hV hx, ?_⟩
  by_cases htop : sMax = ⊤
  · subst htop
    rw [(rateFun_rung4 hV hx).1, expNegRate_ofReal (by positivity), rung4PrimeOptTilt_def,
      min_eq_left le_top, ENNReal.toReal_ofReal (div_nonneg hx hV.le),
      show -(x / 2) * (x / V) = -(x ^ 2 / (2 * V)) by field_simp [hV.ne']]
  · set m : ℝ := sMax.toReal
    have hm_pos : 0 < m := ENNReal.toReal_pos hsMax.ne' htop
    have hsMax_eq : sMax = ENNReal.ofReal m := (ENNReal.ofReal_toReal htop).symm
    rw [rateFun_rung4_lt_top hsMax htop hV hx]
    split_ifs with hxm
    · have hdiv_le : x / V ≤ m := (div_le_iff₀ hV).mpr hxm
      have hmin : (rung4PrimeOptTilt sMax V x).toReal = x / V := by
        rw [rung4PrimeOptTilt_def, hsMax_eq,
          min_eq_left (ENNReal.ofReal_le_ofReal hdiv_le),
          ENNReal.toReal_ofReal (div_nonneg hx hV.le)]
      rw [expNegRate_ofReal (by positivity), hmin,
        show -(x / 2) * (x / V) = -(x ^ 2 / (2 * V)) by field_simp [hV.ne']]
    · push Not at hxm
      have hm_le : m ≤ x / V := (le_div_iff₀ hV).mpr hxm.le
      have hmin : (rung4PrimeOptTilt sMax V x).toReal = m := by
        rw [rung4PrimeOptTilt_def, hsMax_eq,
          min_eq_right (ENNReal.ofReal_le_ofReal hm_le),
          ENNReal.toReal_ofReal hm_pos.le]
      rw [expNegRate_ofReal (by nlinarith), hmin]
      exact Real.exp_le_exp.mpr (by nlinarith)

/-- **Rung 4' fixed-horizon and sequential type-II error bound** (`cor:rung4p`,
`eq:bound-rung4p`): under `IsDriftCertificate` and `IsTiltedVarianceHyp` with `∑_{k < t} v_k ≤ V`
(`V > 0`) and `∑_{k < t} c_k ≥ C_t`, for `Δ_t = max (C_t - log(1 / α)) 0`,
`γ̄_t(α) ≤ γ_t(α) ≤ exp(-(Δ_t / 2) * min (Δ_t / V) sMax)`. -/
theorem rung4p_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c v : ℕ → Ω → ℝ} {sMax : ℝ≥0∞}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hTV : IsTiltedVarianceHyp E c sMax v ℱ P₁)
    {t : ℕ} {Ct V : ℝ} (hV : 0 < V)
    (hCt : ∀ᵐ ω ∂P₁, Ct ≤ ∑ k ∈ Finset.range t, c k ω)
    (hVsum : ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, v k ω ≤ V)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        Real.exp (-(max (Ct - Real.log (1 / α)) 0 / 2) *
          (rung4PrimeOptTilt sMax V (max (Ct - Real.log (1 / α)) 0)).toReal) := by
  obtain ⟨hsMax, _, hv_nn, _, _⟩ := isTiltedVarianceHyp_iff.mp hTV
  have hmaj := isMajorant_rung4p hE hE_lt hc hTV
  have hsum : ∀ s, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁, ∑ k ∈ Finset.range t, rung4PrimeMajorant v k s ω ≤ rung4AggFn V s := fun s _ _ ↦ by
    simpa only [rung4PrimeMajorant_def, ← rung4Majorant_def] using
      sum_rung4Majorant_le (s := s) (fun k _ ω ↦ hv_nn k ω) hVsum
  obtain ⟨h1, h2⟩ := single_horizon_typeII_bound hE hE_lt (hc.measurable_pred) hmaj
    (rung4AggFn_zero V) hCt hsum hα0 hα1
  exact ⟨h1, h2.trans (rateFun_rung4p hsMax hV (le_max_right _ _)).2.2⟩

end RungFourPrime

/-! ### Separation between `hyp:tiltvar` and `hyp:subgauss` (`rem:tiltvar`) -/

section Separation

/-- **Two-point separation witness** (`rem:tiltvar`): on the i.i.d. Bernoulli space `ℕ → Bool`,
taking `L_n(ω) ∈ {0, 2}` equiprobable (`E_n(ω) = exp(L_n(ω))`, `c_n ≡ 0`), we have
`φ_n(s) = -s + log cosh s ≤ 0`, so `IsSubGaussianHyp` holds with `σ²_n ≡ 0`, whereas
`Var_{Q_{n, 0}}(L_n) = 1 > 0` `P₁`-a.s., so `IsTiltedVarianceHyp` fails for `v_n ≡ 0`. -/
theorem twoPointWitness_subgaussian_not_tiltvar :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P),
      let ℱ : Filtration ℕ inferInstance := iidFiltration Bool
      let E : ℕ → (ℕ → Bool) → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (Real.exp (if ω n then 2 else 0))
      let c : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 0
      P = iidMeasure ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) ∧
        IsDriftCertificate E c ℱ P ∧
        IsSubGaussianHyp E c (fun _ _ ↦ 0) ℱ P ∧
        ¬ IsTiltedVarianceHyp E c ⊤ (fun _ _ ↦ 0) ℱ P := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (ℕ → Bool) := iidMeasure μ
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  refine ⟨P, hP_prob, ?_⟩
  intro ℱ E c
  have hE_meas : ∀ n, Measurable[ℱ (n + 1)] (E n) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp
        (measurable_coord_iidFiltration Bool n)))
  have hL_eq : ∀ n ω, logIncrementReal E n ω = if ω n then 2 else 0 := fun n ω ↦ by
    rw [logIncrementReal_eq_real_log (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      ENNReal.ofReal_lt_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hind : ∀ n,
      Indep (MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω n) inferInstance) (ℱ n) P := fun n ↦ by
    have hpi : iIndep
        (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance) P := by
      dsimp [P]; rw [iidMeasure_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id
    simpa [ℱ, iidFiltration_apply, iSup_singleton] using indep_iSup_of_disjoint
      (fun k ↦ (measurable_pi_apply k).comap_le) hpi
      (by simp [Set.disjoint_singleton_left] : Disjoint ({n} : Set ℕ) {k : ℕ | k < n})
  have hmap_n : ∀ n, P.map (fun ω : ℕ → Bool ↦ ω n) = μ := fun n ↦ by
    dsimp [P]; rw [iidMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) n
  have hμ_lint : ∀ g : Bool → ℝ≥0∞, ∫⁻ b, g b ∂μ = (1 / 2) * (g true + g false) := fun g ↦ by
    simp [μ, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, mul_add]
  have h0_neg : ∀ n, logExcessNeg E c n = 0 := fun n ↦ by
    ext ω; rw [logExcessNeg_def, logIncrement_eq_coe_logIncrementReal
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_lt_top, hL_eq]
    dsimp [c]; split_ifs <;> simp
  have hdrift : IsDriftCertificate E c ℱ P := by
    refine isDriftCertificate_iff.mpr ⟨fun _ ↦ measurable_const, fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      · filter_upwards with ω; rw [h0_neg, condLExp_zero P]; simp
  have hSG : IsSubGaussianHyp E c (fun _ _ ↦ 0) ℱ P := by
    refine isSubGaussianHyp_iff.mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun n s hs0 ↦ ?_⟩
    have hpull := anchoredCondMGF_ae_eq_mul_condLExp (ℱ := ℱ) (c := c) P measurable_const
      ((hE_meas n).mono (ℱ.le (n + 1)) le_rfl) s
    have hrew : (fun ω : ℕ → Bool ↦ E n ω ^ (-s)) =
        fun ω ↦ ENNReal.ofReal (Real.exp (-s * (if ω n then 2 else 0))) := by
      ext ω; rw [rpow_neg_eq_ofReal_exp_logIncrementReal
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) ENNReal.ofReal_lt_top s, hL_eq]
    have hmeas_b : Measurable
        (fun b : Bool ↦ ENNReal.ofReal (Real.exp (-s * (if b then 2 else 0)))) :=
      measurable_of_countable _
    have hcond :
        P⁻[fun ω : ℕ → Bool ↦ ENNReal.ofReal (Real.exp (-s * (if ω n then 2 else 0))) | ℱ n]
          =ᵐ[P] fun _ ↦ ∫⁻ b : Bool, ENNReal.ofReal (Real.exp (-s * (if b then 2 else 0))) ∂μ := by
      refine (ae_eq_condLExp (ℱ.le n) P _ measurable_const fun A hA ↦ ?_).symm
      rw [setLIntegral_const, ← lintegral_indicator (ℱ.le n A hA)]
      have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (measurable_pi_apply n).comap_le (ℱ.le n) (hind n)
        (hmeas_b.comp (Measurable.of_comap_le le_rfl))
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA)
      have h_ind : A.indicator (fun x : ℕ → Bool ↦
            ENNReal.ofReal (Real.exp (-s * (if x n then 2 else 0)))) =
          fun ω ↦ ((fun b : Bool ↦ ENNReal.ofReal (Real.exp (-s * (if b then 2 else 0)))) ∘
            fun f ↦ f n) ω * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        ext ω; by_cases hω : ω ∈ A <;> simp [hω]
      rw [h_ind, hmul, show A.indicator (fun _ ↦ (1 : ℝ≥0∞)) = A.indicator 1 from rfl,
        lintegral_indicator_one (ℱ.le n A hA), mul_comm, ← hmap_n n,
        lintegral_map hmeas_b (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) n), mul_comm]; rfl
    filter_upwards [hpull, hcond] with ω h1 h2
    rw [anchoredCondCGF_def, h1, hrew, h2, hμ_lint]
    dsimp [c]; simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    have hexp1 : ENNReal.ofReal (Real.exp (-s * 2)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hle1 : (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-s * 2)) + 1) ≤ 1 :=
      (mul_le_mul_right (add_le_add_left hexp1 1) _).trans_eq
        (by rw [mul_add, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two)
    exact ENNReal.log_monotone hle1 |>.trans (by simp)
  refine ⟨rfl, hdrift, hSG, fun hTV ↦ ?_⟩
  obtain ⟨_, _, _, _, hvar0⟩ := isTiltedVarianceHyp_iff.mp hTV
  have hv_ae : ∀ᵐ ω ∂P, ProbabilityTheory.variance id (condLogLaw E ℱ P 0 ω) = 0 := by
    filter_upwards [hvar0 0 0 le_rfl (by simp)] with ω hω
    have ht0 : tiltedCondLogLaw E ℱ P 0 0 ω = condLogLaw E ℱ P 0 ω := by
      have : IsProbabilityMeasure (condLogLaw E ℱ P 0 ω) := by dsimp [condLogLaw]; infer_instance
      rw [tiltedCondLogLaw, Measure.tilted]; simp
    have hev0 : ProbabilityTheory.evariance id (condLogLaw E ℱ P 0 ω) = 0 :=
      nonpos_iff_eq_zero.mp (by simpa [ht0] using hω)
    simp [ProbabilityTheory.variance, hev0]
  have hm : ℱ 0 ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := ℱ.le 0
  have hL0 : Measurable (logIncrementReal E 0) :=
    (measurable_logIncrementReal hE_meas 0).mono (ℱ.le 1) le_rfl
  have hid0 : @Measurable (ℕ → Bool) (ℕ → Bool) inferInstance (ℱ 0) id := measurable_id'' hm
  have hcomp : ((P.trim hm) ⊗ₘ condLogLaw E ℱ P 0) =
      @Measure.map (ℕ → Bool) ((ℕ → Bool) × ℝ) inferInstance ((ℱ 0).prod inferInstance)
        (fun ω ↦ (id ω, logIncrementReal E 0 ω)) P := by
    rw [trim_eq_map hm, condLogLaw]
    exact compProd_map_condDistrib
      (@Measurable.aemeasurable (ℕ → Bool) (ℕ → Bool) inferInstance (ℱ 0) id P hid0)
      hL0.aemeasurable
  have htot_eq : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ y, f y ∂(condLogLaw E ℱ P 0 ω) ∂P = (1 / 2) * (f 2 + f 0) := fun f hf ↦ by
    have hfp : @Measurable ((ℕ → Bool) × ℝ) ℝ≥0∞ ((ℱ 0).prod inferInstance) inferInstance
        (fun p ↦ f p.2) := hf.comp (@measurable_snd (ℕ → Bool) ℝ (ℱ 0) inferInstance)
    calc ∫⁻ ω, ∫⁻ y, f y ∂(condLogLaw E ℱ P 0 ω) ∂P
        = ∫⁻ p, f p.2 ∂((P.trim hm) ⊗ₘ condLogLaw E ℱ P 0) := by
          rw [condLogLaw, ← lintegral_trim hm hfp.lintegral_kernel_prod_right',
            Measure.lintegral_compProd hfp]
      _ = ∫⁻ ω, f (logIncrementReal E 0 ω) ∂P := by
          rw [hcomp]; exact @lintegral_map (ℕ → Bool) ((ℕ → Bool) × ℝ) inferInstance
            ((ℱ 0).prod inferInstance) P (fun p ↦ f p.2)
            (fun ω ↦ (id ω, logIncrementReal E 0 ω)) hfp (hid0.prodMk hL0)
      _ = ∫⁻ b : Bool, f (if b then 2 else 0) ∂μ := by
          rw [show (fun ω : ℕ → Bool ↦ f (logIncrementReal E 0 ω)) =
              fun ω ↦ (fun b : Bool ↦ f (if b then 2 else 0)) (ω 0) by ext ω; simp [hL_eq],
            ← hmap_n 0]
          exact (lintegral_map (hf.comp
            (measurable_of_countable (fun b : Bool ↦ if b then (2 : ℝ) else 0)))
            (measurable_pi_apply 0)).symm
      _ = (1 / 2) * (f 2 + f 0) := by rw [hμ_lint]; simp
  have hsupp_ae : ∀ᵐ ω ∂P, ∀ᵐ y ∂(condLogLaw E ℱ P 0 ω), y = 0 ∨ y = 2 := by
    have hf2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((y * (y - 2)) ^ 2)) := by fun_prop
    have hker2 : Measurable[ℱ 0]
        (fun ω ↦ ∫⁻ y, ENNReal.ofReal ((y * (y - 2)) ^ 2) ∂(condLogLaw E ℱ P 0 ω)) :=
      (hf2.comp (@measurable_snd (ℕ → Bool) ℝ (ℱ 0) inferInstance)).lintegral_kernel_prod_right'
    filter_upwards [(lintegral_eq_zero_iff (hker2.mono hm le_rfl)).mp
      (by rw [htot_eq _ hf2]; simp)] with ω hω
    filter_upwards [(lintegral_eq_zero_iff hf2).mp hω] with y hy
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hy
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg _)))).imp_right
      sub_eq_zero.mp
  have hg_const : ∀ ω, ∫⁻ y, ENNReal.ofReal y ∂(condLogLaw E ℱ P 0 ω) = 1 := by
    let g : (ℕ → Bool) → ℝ≥0∞ := fun ω ↦ ∫⁻ y, ENNReal.ofReal y ∂(condLogLaw E ℱ P 0 ω)
    have hg_meas : Measurable[⊥] g := iidFiltration_zero Bool ▸
      (ENNReal.measurable_ofReal.comp (@measurable_snd (ℕ → Bool) ℝ (ℱ 0)
        inferInstance)).lintegral_kernel_prod_right'
    have hconst : ∀ ω, g ω = g (fun _ ↦ false) := fun ω ↦ by
      have hmem0 : (fun _ : ℕ ↦ false) ∈ g ⁻¹' {g (fun _ ↦ false)} := rfl
      rcases MeasurableSpace.measurableSet_bot_iff.mp
        (hg_meas (measurableSet_singleton (g (fun _ ↦ false)))) with h | h
      · exact False.elim (Set.notMem_empty _ (h ▸ hmem0))
      · exact (Set.ext_iff.mp h ω).mpr trivial
    have hg0 : g (fun _ ↦ false) = 1 := by
      simpa [hconst] using (show ∫⁻ ω, g ω ∂P = 1 by
        rw [htot_eq _ ENNReal.measurable_ofReal]
        simp [ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)])
    exact fun ω ↦ (hconst ω).trans hg0
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hv0, hsupp⟩ := (hv_ae.and hsupp_ae).exists
  let κ : Measure ℝ := condLogLaw E ℱ P 0 ω
  have : IsProbabilityMeasure κ := by dsimp [κ, condLogLaw]; infer_instance
  have hmem2 : MemLp (id : ℝ → ℝ) 2 κ := MemLp.of_bound aestronglyMeasurable_id 2
    (hsupp.mono fun y hy ↦ by rcases hy with rfl | rfl <;> norm_num)
  have hae_mean : ∀ᵐ y ∂κ, (y - ∫ z, z ∂κ) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hmem2.sub (memLp_const _)).integrable_sq).mp
      (hv0 ▸ variance_eq_integral hmem2.aemeasurable).symm
  have : (ae κ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero κ)
  obtain ⟨y₀, hy₀_mean, hy₀_supp⟩ := (hae_mean.and hsupp).exists
  have hae_y₀ : ∀ᵐ y ∂κ, y = y₀ := hae_mean.mono fun y hy ↦ by
    linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hy), sub_eq_zero.mp (sq_eq_zero_iff.mp hy₀_mean)]
  have hg_val : ∫⁻ y, ENNReal.ofReal y ∂κ = ENNReal.ofReal y₀ := by
    rw [lintegral_congr_ae (hae_y₀.mono fun y hy ↦ show ENNReal.ofReal y = ENNReal.ofReal y₀ by
      rw [hy]), lintegral_const, measure_univ, mul_one]
  have h1_eq : ENNReal.ofReal y₀ = 1 := hg_val.symm.trans (hg_const ω)
  rcases hy₀_supp with rfl | rfl
  · simp at h1_eq
  · have h2 := congrArg ENNReal.toReal h1_eq; norm_num at h2

end Separation

end Papers.arxiv_2609_27766
