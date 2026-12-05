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

public import PaperLib.Probability.LargeDeviations.CramerRate
public import PaperLib.Probability.LargeDeviations.CramerTail
public import PaperLib.Probability.LargeDeviations.SequentialDeviation
public import Papers.arxiv_2609_27766.MasterPrinciple

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Rung 5: Bounded Log-Increments and Quadratic / Exact Chord Majorants

This module formalizes the bounded log-increment hypothesis (`hyp:bounded`, `eq:h5`) and the
stepwise quadratic and exact chord majorants (`cor:rung5`, `eq:maj-rung5`) of Patrick Forré,
*Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses* (`arXiv:2609.27766v1`):

1. **Bounded log-increments** (`hyp:bounded`, `eq:h5`): `IsBoundedLogHyp E lLo lHi ℱ P₁`,
   `boundedRange`, `downwardGap`, `driftPosition`, equivalence with `lLo ≤ logIncrementReal ≤ lHi`
   and `0 < E < ⊤` `P₁`-a.s., upper bound `c_n ≤ lHi_n` under a drift certificate, and
   `0 ≤ d_n ≤ r_n` (`y_n ∈ [0, 1]`) when `lLo_n ≤ c_n`.
2. **Quadratic and exact chord majorants** (`cor:rung5`, `eq:maj-rung5`): `rung5QuadMajorant`,
   `rung5ExactMajorant`, conditional Hoeffding majorant proof `isMajorant_rung5Quad`, chord-bound
   majorant proof `isMajorant_rung5Exact` (including on any enlarged range `r ≥ r_n`), and
   pointwise domination `rung5ExactMajorant_le_rung5QuadMajorant`.

The resulting Azuma–Hoeffding and binary-entropy type-II error bounds (`cor:rung5`(a)–(b),
`rem:rung5-order`), predictable aggregation (`rem:predictable`), two-sided clipping (`ex:twosided`),
betting e-variables (`ex:betting`), and two-point sharpness (`prp:bdd-sharp`) are formalized in
`Papers.«arxiv-2609.27766».RungFiveExamples`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Conditional-expectation and single-horizon helpers -/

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

/-- Conditional monotone convergence: `condLExp` commutes with countable monotone `iSup` a.e.
under a probability measure. -/
theorem condLExp_iSup_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ k, Measurable[mΩ] (f k)) (hmono : Monotone f) :
    P⁻[⨆ k, f k | m] =ᵐ[P] fun ω ↦ ⨆ k, P⁻[f k | m] ω := by
  refine (ae_eq_condLExp hm P (⨆ k, f k)
    (Measurable.iSup fun k ↦ measurable_condLExp m P (f k)) fun s hs ↦ ?_).symm
  have hae_mono : ∀ᵐ ω ∂P.restrict s, Monotone (fun k ↦ P⁻[f k | m] ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ a b : ℕ, a ≤ b → P⁻[f a | m] ω ≤ P⁻[f b | m] ω :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ by
        by_cases hab : a ≤ b
        · exact (condLExp_mono (mΩ := m) (ae_of_all _ (hmono hab))).mono fun _ h _ ↦ h
        · exact ae_of_all _ fun _ h ↦ absurd h hab
    exact ae_restrict_of_ae (hall.mono fun ω h a b hab ↦ h a b hab)
  have h1 : ∫⁻ ω in s, (⨆ k, P⁻[f k | m] ω) ∂P = ⨆ k, ∫⁻ ω in s, P⁻[f k | m] ω ∂P :=
    lintegral_iSup'
      (fun k ↦ ((measurable_condLExp m P (f k)).mono hm le_rfl).aemeasurable) hae_mono
  have h2 : ∫⁻ ω in s, (⨆ k, f k) ω ∂P = ⨆ k, ∫⁻ ω in s, f k ω ∂P := by
    simp_rw [iSup_apply]
    exact lintegral_iSup hf hmono
  change ∫⁻ ω in s, (⨆ k, P⁻[f k | m] ω) ∂P = ∫⁻ ω in s, (⨆ k, f k) ω ∂P
  rw [h1, h2]
  simp_rw [setLIntegral_condLExp (hm := hm) P _ hs]

/-- Conditional monotone convergence along an arbitrary sequence `ν k → 0⁺`: if `ν ↦ F ν ω` is
antitone on `(0, 1)`, bounded above by `G ω`, and converges pointwise to `G ω` as `ν → 0⁺`, then
`P⁻[F (ν k) | m] ω → P⁻[G | m] ω` `P`-a.s. -/
theorem condLExp_tendsto_ae_of_antitone_right {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {F : ℝ → Ω → ℝ≥0∞} {G : Ω → ℝ≥0∞}
    (hFm : ∀ ν ∈ Ioo (0 : ℝ) 1, Measurable[mΩ] (F ν))
    (hanti : ∀ ⦃ν₁ ν₂ : ℝ⦄, ν₁ ∈ Ioo (0 : ℝ) 1 → ν₂ ∈ Ioo (0 : ℝ) 1 → ν₁ ≤ ν₂ →
      ∀ ω, F ν₂ ω ≤ F ν₁ ω)
    (hle : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ ω, F ν ω ≤ G ω)
    (htend : ∀ ω, Tendsto (fun ν ↦ F ν ω) (𝓝[>] 0) (𝓝 (G ω)))
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop (𝓝[>] 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ P⁻[F (ν k) | m] ω) atTop (𝓝 (P⁻[G | m] ω)) := by
  let δ : ℕ → ℝ := fun j ↦ (1 : ℝ) / 2 ^ (j + 2)
  have hδ_mem : ∀ j : ℕ, δ j ∈ Ioo (0 : ℝ) 1 := fun j ↦
    ⟨by positivity, by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)⟩
  have hδ_anti : Antitone δ := fun a b hab ↦
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hδ_tend : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j ↦ (hδ_mem j).1⟩
    have hpow : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (j + 2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 2)
    simpa [δ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hpow
  have hmono_δ : Monotone (fun j ω ↦ F (δ j) ω) := fun a b hab ω ↦
    hanti (hδ_mem b) (hδ_mem a) (hδ_anti hab) ω
  have hsup_G : (⨆ j : ℕ, fun ω ↦ F (δ j) ω) = G := by
    ext ω
    have h1 : Tendsto (fun j ↦ F (δ j) ω) atTop (𝓝 (G ω)) := (htend ω).comp hδ_tend
    have h2 : Tendsto (fun j ↦ F (δ j) ω) atTop (𝓝 (⨆ j, F (δ j) ω)) :=
      tendsto_atTop_iSup fun a b hab ↦ hmono_δ hab ω
    rw [iSup_apply]
    exact tendsto_nhds_unique h2 h1
  have hsup_ce := condLExp_iSup_ae (P := P) hm (fun j ↦ hFm (δ j) (hδ_mem j)) hmono_δ
  rw [hsup_G] at hsup_ce
  have hlb : ∀ᵐ ω ∂P, ∀ j k : ℕ, ν k ∈ Ioo 0 (δ j) → P⁻[F (δ j) | m] ω ≤ P⁻[F (ν k) | m] ω :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ by
      by_cases hjk : ν k ∈ Ioo 0 (δ j)
      · have hmem : ν k ∈ Ioo 0 1 := ⟨hjk.1, hjk.2.trans (hδ_mem j).2⟩
        exact (condLExp_mono (mΩ := m) (ae_of_all _ fun ω ↦
          hanti hmem (hδ_mem j) hjk.2.le ω)).mono fun _ h _ ↦ h
      · exact ae_of_all _ fun _ h ↦ absurd h hjk
  have hub : ∀ᵐ ω ∂P, ∀ k : ℕ, ν k ∈ Ioo 0 1 → P⁻[F (ν k) | m] ω ≤ P⁻[G | m] ω :=
    ae_all_iff.mpr fun k ↦ by
      by_cases hk : ν k ∈ Ioo 0 1
      · exact (condLExp_mono (mΩ := m) (ae_of_all _ (hle (ν k) hk))).mono fun _ h _ ↦ h
      · exact ae_of_all _ fun _ h ↦ absurd h hk
  filter_upwards [hsup_ce, hlb, hub] with ω hsupω hlbω hubω
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hsupω, lt_iSup_iff] at hu
    obtain ⟨j, hj⟩ := hu
    filter_upwards [hν.eventually (Ioo_mem_nhdsGT (hδ_mem j).1)] with k hk
    exact hj.trans_le (hlbω j k hk)
  · filter_upwards [hν.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ))] with k hk
    exact (hubω k hk).trans_lt hv

/-- Conditional extended-expectation convergence of `fPos - fNeg` along `ν k → 0⁺` in `EReal`
when both parts satisfy `condLExp_tendsto_ae_of_antitone_right` and at least one conditional
limit part is `< ⊤` `P`-a.s. -/
theorem condLExp_sub_tendsto_ae_of_antitone_right {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {fPos fNeg : ℝ → Ω → ℝ≥0∞} {gPos gNeg : Ω → ℝ≥0∞}
    (hPm : ∀ ν ∈ Ioo (0 : ℝ) 1, Measurable[mΩ] (fPos ν))
    (hNm : ∀ ν ∈ Ioo (0 : ℝ) 1, Measurable[mΩ] (fNeg ν))
    (hPanti : ∀ ⦃ν₁ ν₂ : ℝ⦄, ν₁ ∈ Ioo (0 : ℝ) 1 → ν₂ ∈ Ioo (0 : ℝ) 1 → ν₁ ≤ ν₂ →
      ∀ ω, fPos ν₂ ω ≤ fPos ν₁ ω)
    (hNanti : ∀ ⦃ν₁ ν₂ : ℝ⦄, ν₁ ∈ Ioo (0 : ℝ) 1 → ν₂ ∈ Ioo (0 : ℝ) 1 → ν₁ ≤ ν₂ →
      ∀ ω, fNeg ν₂ ω ≤ fNeg ν₁ ω)
    (hPle : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ ω, fPos ν ω ≤ gPos ω)
    (hNle : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ ω, fNeg ν ω ≤ gNeg ω)
    (hPtend : ∀ ω, Tendsto (fun ν ↦ fPos ν ω) (𝓝[>] 0) (𝓝 (gPos ω)))
    (hNtend : ∀ ω, Tendsto (fun ν ↦ fNeg ν ω) (𝓝[>] 0) (𝓝 (gNeg ω)))
    (hwell : ∀ᵐ ω ∂P, P⁻[gPos | m] ω < ⊤ ∨ P⁻[gNeg | m] ω < ⊤)
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop (𝓝[>] 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
        (P⁻[fPos (ν k) | m] ω : EReal) - (P⁻[fNeg (ν k) | m] ω : EReal))
      atTop (𝓝 ((P⁻[gPos | m] ω : EReal) - (P⁻[gNeg | m] ω : EReal))) := by
  have hp := condLExp_tendsto_ae_of_antitone_right (P := P) hm hPm hPanti hPle hPtend hν
  have hn := condLExp_tendsto_ae_of_antitone_right (P := P) hm hNm hNanti hNle hNtend hν
  filter_upwards [hp, hn, hwell] with ω hpω hnω hwellω
  have hpE : Tendsto (fun k ↦ (P⁻[fPos (ν k) | m] ω : EReal)) atTop
      (𝓝 (P⁻[gPos | m] ω : EReal)) := EReal.tendsto_coe_ennreal.mpr hpω
  have hnE : Tendsto (fun k ↦ -(P⁻[fNeg (ν k) | m] ω : EReal)) atTop
      (𝓝 (-(P⁻[gNeg | m] ω : EReal))) :=
    continuous_neg.continuousAt.tendsto.comp (EReal.tendsto_coe_ennreal.mpr hnω)
  have hne1 : (P⁻[gPos | m] ω : EReal) ≠ ⊤ ∨ -(P⁻[gNeg | m] ω : EReal) ≠ ⊥ := by
    rcases hwellω with h | h
    · exact Or.inl (by simpa using (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr h).ne)
    · refine Or.inr fun hbot ↦ (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr h).ne ?_
      have hneg := congrArg (-·) hbot
      simpa using hneg
  have hne2 : (P⁻[gPos | m] ω : EReal) ≠ ⊥ ∨ -(P⁻[gNeg | m] ω : EReal) ≠ ⊤ :=
    Or.inl (EReal.bot_lt_coe_ennreal _).ne'
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (EReal.continuousAt_add hne1 hne2).tendsto.comp (hpE.prodMk_nhds hnE)

/-- **Pointwise monotonicity and `ν ↓ 0` convergence of two-sided clipping**:
for fixed `e ∈ [0, ∞]`, `ν ↦ ν + (1 - ν) min { e, 1 / ν }` is antitone on `(0, 1)` for `e > 1`,
monotone on `(0, 1)` for `e < 1`, and tends to `e` as `ν → 0⁺`. -/
theorem twoSidedClipVal_mono_and_tendsto (e : ℝ≥0∞) :
    (1 < e → AntitoneOn
      (fun ν ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min e (ENNReal.ofReal (1 / ν)))
      (Ioo 0 1)) ∧
    (e < 1 → MonotoneOn
      (fun ν ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min e (ENNReal.ofReal (1 / ν)))
      (Ioo 0 1)) ∧
    Tendsto
      (fun ν ↦ ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min e (ENNReal.ofReal (1 / ν)))
      (𝓝[>] 0) (𝓝 e) := by
  refine ⟨fun he1 ν₁ hν₁ ν₂ hν₂ hle ↦ ?_, fun he1 ν₁ hν₁ ν₂ hν₂ hle ↦ ?_, ?_⟩
  · dsimp only
    rcases le_or_gt e (ENNReal.ofReal (1 / ν₂)) with h2 | h2
    · have h1 : e ≤ ENNReal.ofReal (1 / ν₁) :=
        h2.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hν₁.1 hle))
      rw [min_eq_left h2, min_eq_left h1]
      obtain ⟨δ, rfl⟩ := exists_add_of_le he1.le
      rw [mul_add, mul_one, ← add_assoc,
        ← ENNReal.ofReal_add hν₂.1.le (sub_nonneg.mpr hν₂.2.le), add_sub_cancel,
        mul_add, mul_one, ← add_assoc,
        ← ENNReal.ofReal_add hν₁.1.le (sub_nonneg.mpr hν₁.2.le), add_sub_cancel]
      gcongr
    · rw [min_eq_right h2.le]
      have hν₂_inv : 0 ≤ 1 / ν₂ := one_div_nonneg.mpr hν₂.1.le
      have hν₁_inv : 0 ≤ 1 / ν₁ := one_div_nonneg.mpr hν₁.1.le
      have hrhs : ENNReal.ofReal ν₂ + ENNReal.ofReal (1 - ν₂) * ENNReal.ofReal (1 / ν₂) =
          ENNReal.ofReal (ν₂ + (1 - ν₂) * (1 / ν₂)) := by
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hν₂.2.le),
          ← ENNReal.ofReal_add hν₂.1.le (mul_nonneg (sub_nonneg.mpr hν₂.2.le) hν₂_inv)]
      rw [hrhs]
      rcases le_or_gt e (ENNReal.ofReal (1 / ν₁)) with h1 | h1
      · rw [min_eq_left h1]
        have hstep : ENNReal.ofReal (ν₂ + (1 - ν₂) * (1 / ν₂)) ≤
            ENNReal.ofReal ν₁ + ENNReal.ofReal (1 - ν₁) * ENNReal.ofReal (1 / ν₂) := by
          rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hν₁.2.le),
            ← ENNReal.ofReal_add hν₁.1.le (mul_nonneg (sub_nonneg.mpr hν₁.2.le) hν₂_inv)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1_lt : (1 : ℝ) ≤ 1 / ν₂ := (one_le_div hν₂.1).mpr hν₂.2.le
          nlinarith
        exact hstep.trans (by gcongr)
      · rw [min_eq_right h1.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hν₁.2.le),
          ← ENNReal.ofReal_add hν₁.1.le (mul_nonneg (sub_nonneg.mpr hν₁.2.le) hν₁_inv)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff : (ν₁ + (1 - ν₁) * (1 / ν₁)) - (ν₂ + (1 - ν₂) * (1 / ν₂)) =
            (ν₂ - ν₁) * (1 - ν₁ * ν₂) / (ν₁ * ν₂) := by
          field_simp [hν₁.1.ne', hν₂.1.ne']; ring
        have hnum : 0 ≤ (ν₂ - ν₁) * (1 - ν₁ * ν₂) :=
          mul_nonneg (by linarith) (by nlinarith [hν₁.1, hν₁.2, hν₂.1, hν₂.2])
        linarith [div_nonneg hnum (mul_pos hν₁.1 hν₂.1).le]
  · dsimp only
    have he_lt_top : e < ⊤ := he1.trans ENNReal.one_lt_top
    have hx_lt1 : e.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal he_lt_top.ne ENNReal.one_ne_top).mpr he1
    have hmin1 : e ≤ ENNReal.ofReal (1 / ν₁) := by
      rw [← ENNReal.ofReal_toReal he_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hx_lt1.le.trans ((one_le_div hν₁.1).mpr hν₁.2.le))
    have hmin2 : e ≤ ENNReal.ofReal (1 / ν₂) := by
      rw [← ENNReal.ofReal_toReal he_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hx_lt1.le.trans ((one_le_div hν₂.1).mpr hν₂.2.le))
    rw [min_eq_left hmin1, min_eq_left hmin2, ← ENNReal.ofReal_toReal he_lt_top.ne,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hν₁.2.le),
      ← ENNReal.ofReal_add hν₁.1.le (mul_nonneg (sub_nonneg.mpr hν₁.2.le) ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hν₂.2.le),
      ← ENNReal.ofReal_add hν₂.1.le (mul_nonneg (sub_nonneg.mpr hν₂.2.le) ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rcases eq_top_or_lt_top e with rfl | he_lt
    · have hev : ∀ᶠ ν : ℝ in 𝓝[>] 0,
          ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min ⊤ (ENNReal.ofReal (1 / ν)) =
            ENNReal.ofReal ((1 - ν + ν ^ 2) / ν) := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ν hν
        rw [min_eq_right le_top, ← ENNReal.ofReal_mul (sub_nonneg.mpr hν.2.le),
          ← ENNReal.ofReal_add hν.1.le
            (mul_nonneg (sub_nonneg.mpr hν.2.le) (one_div_nonneg.mpr hν.1.le))]
        congr 1; field_simp [hν.1.ne']; ring
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hnum : Tendsto (fun ν : ℝ ↦ 1 - ν + ν ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ν : ℝ ↦ 1 - ν + ν ^ 2) := by continuity
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun ν : ℝ ↦ (1 - ν + ν ^ 2) / ν) (𝓝[>] 0) atTop := by
        simp_rw [div_eq_mul_inv]
        exact Filter.Tendsto.pos_mul_atTop zero_lt_one hnum tendsto_inv_nhdsGT_zero
      exact ENNReal.tendsto_ofReal_atTop.comp hdiv
    · set x : ℝ := e.toReal
      have hev : ∀ᶠ ν : ℝ in 𝓝[>] 0,
          ENNReal.ofReal ν + ENNReal.ofReal (1 - ν) * min e (ENNReal.ofReal (1 / ν)) =
            ENNReal.ofReal (ν + (1 - ν) * x) := by
        have hmem : Ioo (0 : ℝ) (min 1 (1 / (x + 1))) ∈ 𝓝[>] 0 :=
          Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity))
        filter_upwards [hmem] with ν hν
        have hν1 : ν < 1 := lt_of_lt_of_le hν.2 (min_le_left _ _)
        have hνx : ν < 1 / (x + 1) := lt_of_lt_of_le hν.2 (min_le_right _ _)
        have hx_le : e ≤ ENNReal.ofReal (1 / ν) := by
          rw [← ENNReal.ofReal_toReal he_lt.ne]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hν.1]
          rw [lt_div_iff₀ (by positivity)] at hνx
          nlinarith [ENNReal.toReal_nonneg (a := e)]
        rw [min_eq_left hx_le, ← ENNReal.ofReal_toReal he_lt.ne,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hν1.le),
          ← ENNReal.ofReal_add hν.1.le (mul_nonneg (sub_nonneg.mpr hν1.le) ENNReal.toReal_nonneg)]
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hc : Continuous (fun ν : ℝ ↦ ENNReal.ofReal (ν + (1 - ν) * x)) :=
        ENNReal.continuous_ofReal.comp (by continuity)
      simpa [x, ENNReal.ofReal_toReal he_lt.ne] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Conditional extended-expectation convergence of two-sided clipped `log E` along any
sequence `ν k → 0⁺` without integrability or `(0, ∞)` hypotheses. -/
theorem condLExp_log_clip_tendsto_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {E : Ω → ℝ≥0∞} (hE_m : Measurable[mΩ] E)
    (hwell : ∀ᵐ ω ∂P,
      P⁻[fun ω' ↦ (max (ENNReal.log (E ω')) 0).toENNReal | m] ω < ⊤ ∨
      P⁻[fun ω' ↦ (max (-ENNReal.log (E ω')) 0).toENNReal | m] ω < ⊤)
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop (𝓝[>] 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦
        (P⁻[fun ω' ↦ (max (ENNReal.log (ENNReal.ofReal (ν k) +
          ENNReal.ofReal (1 - ν k) * min (E ω') (ENNReal.ofReal (1 / ν k)))) 0).toENNReal |
          m] ω : EReal) -
        (P⁻[fun ω' ↦ (max (-ENNReal.log (ENNReal.ofReal (ν k) +
          ENNReal.ofReal (1 - ν k) * min (E ω') (ENNReal.ofReal (1 / ν k)))) 0).toENNReal |
          m] ω : EReal))
      atTop
      (𝓝 ((P⁻[fun ω' ↦ (max (ENNReal.log (E ω')) 0).toENNReal | m] ω : EReal) -
        (P⁻[fun ω' ↦ (max (-ENNReal.log (E ω')) 0).toENNReal | m] ω : EReal))) := by
  let posLog : ℝ≥0∞ → ℝ≥0∞ := fun e ↦ (max (ENNReal.log e) 0).toENNReal
  let negLog : ℝ≥0∞ → ℝ≥0∞ := fun e ↦ (max (-ENNReal.log e) 0).toENNReal
  let clip : ℝ → ℝ≥0∞ → ℝ≥0∞ :=
    fun r e ↦ ENNReal.ofReal r + ENNReal.ofReal (1 - r) * min e (ENNReal.ofReal (1 / r))
  have hpos_cont : Continuous posLog :=
    EReal.continuous_toENNReal.comp (ENNReal.continuous_log.max continuous_const)
  have hneg_cont : Continuous negLog :=
    EReal.continuous_toENNReal.comp (ENNReal.continuous_log.neg.max continuous_const)
  have hpos_mono : Monotone posLog := fun a b hab ↦
    EReal.toENNReal_le_toENNReal (max_le_max_right 0 (ENNReal.logOrderIso.monotone hab))
  have hneg_anti : Antitone negLog := fun a b hab ↦
    EReal.toENNReal_le_toENNReal
      (max_le_max_right 0 (EReal.neg_le_neg_iff.mpr (ENNReal.logOrderIso.monotone hab)))
  have hsum1 : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ENNReal.ofReal r + ENNReal.ofReal (1 - r) = 1 :=
    fun hr ↦ by
      rw [← ENNReal.ofReal_add hr.1.le (sub_nonneg.mpr hr.2.le), add_sub_cancel, ENNReal.ofReal_one]
  have h1inv : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / r) := fun hr ↦
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_div hr.1).mpr hr.2.le)
  have hpos_zero : ∀ {x : ℝ≥0∞}, x ≤ 1 → posLog x = 0 := fun {x} hx ↦ by
    have hlog : ENNReal.log x ≤ 0 := ENNReal.log_one ▸ ENNReal.logOrderIso.monotone hx
    dsimp only [posLog]; rw [max_eq_right hlog, EReal.toENNReal_zero]
  have hneg_zero : ∀ {x : ℝ≥0∞}, 1 ≤ x → negLog x = 0 := fun {x} hx ↦ by
    have hlog : (0 : EReal) ≤ ENNReal.log x := ENNReal.log_one ▸ ENNReal.logOrderIso.monotone hx
    have hneg : -ENNReal.log x ≤ 0 := (neg_zero (G := EReal)) ▸ EReal.neg_le_neg_iff.mpr hlog
    dsimp only [negLog]; rw [max_eq_right hneg, EReal.toENNReal_zero]
  refine condLExp_sub_tendsto_ae_of_antitone_right (P := P) hm
    (fPos := fun r ω ↦ posLog (clip r (E ω)))
    (fNeg := fun r ω ↦ negLog (clip r (E ω)))
    (gPos := fun ω ↦ posLog (E ω))
    (gNeg := fun ω ↦ negLog (E ω))
    (fun r _ ↦ hpos_cont.measurable.comp
      (measurable_const.add (measurable_const.mul (hE_m.min measurable_const))))
    (fun r _ ↦ hneg_cont.measurable.comp
      (measurable_const.add (measurable_const.mul (hE_m.min measurable_const))))
    (fun r₁ r₂ hr₁ hr₂ hle ω ↦ by
      rcases le_or_gt (E ω) 1 with h1 | h1
      · have h2 : clip r₂ (E ω) ≤ 1 := by
          calc clip r₂ (E ω)
              ≤ ENNReal.ofReal r₂ + ENNReal.ofReal (1 - r₂) * 1 := by
                  dsimp only [clip]; gcongr; exact (min_le_left _ _).trans h1
            _ = 1 := by rw [mul_one, hsum1 hr₂]
        rw [hpos_zero h2]; exact zero_le
      · exact hpos_mono ((twoSidedClipVal_mono_and_tendsto (E ω)).1 h1 hr₁ hr₂ hle))
    (fun r₁ r₂ hr₁ hr₂ hle ω ↦ by
      rcases lt_or_ge (E ω) 1 with h1 | h1
      · exact hneg_anti ((twoSidedClipVal_mono_and_tendsto (E ω)).2.1 h1 hr₁ hr₂ hle)
      · have h2 : 1 ≤ clip r₂ (E ω) := by
          calc (1 : ℝ≥0∞) = ENNReal.ofReal r₂ + ENNReal.ofReal (1 - r₂) * 1 := by
                  rw [mul_one, hsum1 hr₂]
            _ ≤ clip r₂ (E ω) := by dsimp only [clip]; gcongr; exact le_min h1 (h1inv hr₂)
        rw [hneg_zero h2]; exact zero_le)
    (fun r hr ω ↦ by
      rcases le_or_gt (E ω) 1 with h1 | h1
      · have hr1 : clip r (E ω) ≤ 1 := by
          calc clip r (E ω)
              ≤ ENNReal.ofReal r + ENNReal.ofReal (1 - r) * 1 := by
                  dsimp only [clip]; gcongr; exact (min_le_left _ _).trans h1
            _ = 1 := by rw [mul_one, hsum1 hr]
        rw [hpos_zero hr1]; exact zero_le
      · refine hpos_mono ?_
        calc clip r (E ω)
            ≤ ENNReal.ofReal r * E ω + ENNReal.ofReal (1 - r) * E ω := by
                dsimp only [clip]
                gcongr
                · calc ENNReal.ofReal r = ENNReal.ofReal r * 1 := (mul_one _).symm
                    _ ≤ ENNReal.ofReal r * E ω := by gcongr
                · exact min_le_left _ _
          _ = (ENNReal.ofReal r + ENNReal.ofReal (1 - r)) * E ω := by ring
          _ = E ω := by rw [hsum1 hr, one_mul])
    (fun r hr ω ↦ by
      rcases lt_or_ge (E ω) 1 with h1 | h1
      · refine hneg_anti ?_
        have hmin : min (E ω) (ENNReal.ofReal (1 / r)) = E ω :=
          min_eq_left (h1.le.trans (h1inv hr))
        calc E ω = (ENNReal.ofReal r + ENNReal.ofReal (1 - r)) * E ω := by
                rw [hsum1 hr, one_mul]
          _ = ENNReal.ofReal r * E ω + ENNReal.ofReal (1 - r) * E ω := add_mul _ _ _
          _ ≤ ENNReal.ofReal r * 1 + ENNReal.ofReal (1 - r) * E ω := by gcongr
          _ = clip r (E ω) := by dsimp only [clip]; rw [mul_one, hmin]
      · have hr1 : 1 ≤ clip r (E ω) := by
          calc (1 : ℝ≥0∞) = ENNReal.ofReal r + ENNReal.ofReal (1 - r) * 1 := by
                  rw [mul_one, hsum1 hr]
            _ ≤ clip r (E ω) := by dsimp only [clip]; gcongr; exact le_min h1 (h1inv hr)
        rw [hneg_zero hr1]; exact zero_le)
    (fun ω ↦ hpos_cont.continuousAt.tendsto.comp (twoSidedClipVal_mono_and_tendsto (E ω)).2.2)
    (fun ω ↦ hneg_cont.continuousAt.tendsto.comp (twoSidedClipVal_mono_and_tendsto (E ω)).2.2)
    hwell hν

/-- Bridge between the positive/negative extended-log lintegrals and the Bochner integral of
`(ENNReal.log (F ω)).toReal` under `0 < F < ⊤` `P`-a.s. and `Integrable`. -/
theorem lintegral_logPos_sub_logNeg_eq_integral {P : Measure Ω}
    {F : Ω → ℝ≥0∞} (hF_ae : ∀ᵐ ω ∂P, 0 < F ω ∧ F ω < ⊤)
    (hF_int : Integrable (fun ω ↦ (ENNReal.log (F ω)).toReal) P) :
    ((∫⁻ ω, (max (ENNReal.log (F ω)) 0).toENNReal ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, (max (-ENNReal.log (F ω)) 0).toENNReal ∂P : ℝ≥0∞) : EReal) =
      ((∫ ω, (ENNReal.log (F ω)).toReal ∂P : ℝ) : EReal) ∧
    ∫⁻ ω, (max (ENNReal.log (F ω)) 0).toENNReal ∂P < ⊤ := by
  have hpos_ae : (fun ω ↦ (max (ENNReal.log (F ω)) 0).toENNReal) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (ENNReal.log (F ω)).toReal := by
    filter_upwards [hF_ae] with ω ⟨hp, ht⟩
    simpa [logExcessPos_def, logIncrement_def, logIncrementReal_def] using
      logExcessPos_of_pos_lt_top (E := fun _ ↦ F) (c := fun _ _ ↦ 0) (n := 0) hp ht
  have hneg_ae : (fun ω ↦ (max (-ENNReal.log (F ω)) 0).toENNReal) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (-(ENNReal.log (F ω)).toReal) := by
    filter_upwards [hF_ae] with ω ⟨hp, ht⟩
    simpa [logExcessNeg_def, logIncrement_def, logIncrementReal_def] using
      logExcessNeg_of_pos_lt_top (E := fun _ ↦ F) (c := fun _ _ ↦ 0) (n := 0) hp ht
  have hp_fin : ∫⁻ ω, ENNReal.ofReal (ENNReal.log (F ω)).toReal ∂P < ⊤ := by
    have hle : ∀ ω, ENNReal.ofReal (ENNReal.log (F ω)).toReal ≤
        ‖(ENNReal.log (F ω)).toReal‖ₑ := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (lintegral_mono hle).trans_lt hF_int.2
  have hn_fin : ∫⁻ ω, ENNReal.ofReal (-(ENNReal.log (F ω)).toReal) ∂P < ⊤ := by
    have hle : ∀ ω, ENNReal.ofReal (-(ENNReal.log (F ω)).toReal) ≤
        ‖(ENNReal.log (F ω)).toReal‖ₑ := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    exact (lintegral_mono hle).trans_lt hF_int.2
  rw [lintegral_congr_ae hpos_ae, lintegral_congr_ae hneg_ae]
  refine ⟨?_, hp_fin⟩
  rw [← EReal.coe_ennreal_toReal hp_fin.ne, ← EReal.coe_ennreal_toReal hn_fin.ne,
    ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF_int]

private lemma condExp_indicator_sub_nonneg {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hc : IsDriftCertificate E c ℱ P₁)
    {n : ℕ} (hIcc : ∀ᵐ ω ∂P₁, (0 < E n ω ∧ E n ω < ⊤) ∧
      logIncrementReal E n ω ∈ Icc (lLo n ω) (lHi n ω))
    {G : Set Ω} (hG_m : MeasurableSet[ℱ n] G) {K : ℝ} (hK : 0 ≤ K)
    (hG_bdd : ∀ ω ∈ G, |c n ω| ≤ K ∧ |lLo n ω| ≤ K ∧ |lHi n ω| ≤ K) :
    Integrable (G.indicator (fun ω ↦ logIncrementReal E n ω - c n ω)) P₁ ∧
      0 ≤ᵐ[P₁] P₁[G.indicator (fun ω ↦ logIncrementReal E n ω - c n ω) | ℱ n] := by
  have hG_amb : MeasurableSet G := ℱ.le n G hG_m
  have hL_meas : Measurable (logIncrementReal E n) := by
    have hEq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal :=
      funext fun ω ↦ logIncrementReal_def E n ω
    rw [hEq]
    exact measurable_ereal_toReal.comp
      (ENNReal.measurable_log.comp ((hE n).mono (ℱ.le (n + 1)) le_rfl))
  have hc_meas : Measurable (c n) := (hc.measurable_pred n).mono (ℱ.le n) le_rfl
  have hint : Integrable (G.indicator (fun ω ↦ logIncrementReal E n ω - c n ω)) P₁ := by
    refine Integrable.of_bound
      ((hL_meas.sub hc_meas).indicator hG_amb).aestronglyMeasurable (2 * K) ?_
    filter_upwards [hIcc] with ω ⟨_, hlo, hhi⟩
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ G
    · obtain ⟨hcK, hloK, hhiK⟩ := hG_bdd ω hω
      simp only [Set.indicator_of_mem hω, abs_le]
      exact ⟨by linarith [(abs_le.mp hcK).2, (abs_le.mp hloK).1],
        by linarith [(abs_le.mp hcK).1, (abs_le.mp hhiK).2]⟩
    · simp [Set.indicator_of_notMem hω, mul_nonneg zero_le_two hK]
  have hce_int_trim :
      Integrable (P₁[G.indicator (fun ω ↦ logIncrementReal E n ω - c n ω) | ℱ n])
        (P₁.trim (ℱ.le n)) :=
    (integrable_condExp (m := ℱ n) (μ := P₁)).trim (ℱ.le n) stronglyMeasurable_condExp
  refine ⟨hint, ae_of_ae_trim (ℱ.le n) (ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (μ := P₁.trim (ℱ.le n)) (f := P₁[G.indicator (fun ω ↦ logIncrementReal E n ω - c n ω) | ℱ n])
    (fun s _ _ ↦ hce_int_trim.integrableOn) fun s hs _ ↦ ?_)⟩
  rw [← setIntegral_trim (ℱ.le n) stronglyMeasurable_condExp hs,
    setIntegral_condExp (ℱ.le n) hint hs]
  have hSG_m : MeasurableSet[ℱ n] (s ∩ G) := hs.inter hG_m
  have hSG_amb : MeasurableSet (s ∩ G) := ℱ.le n (s ∩ G) hSG_m
  have hset_eq : ∫ ω in s, G.indicator (fun ω' ↦ logIncrementReal E n ω' - c n ω') ω ∂P₁ =
      ∫ ω in s ∩ G, (logIncrementReal E n ω - c n ω) ∂P₁ := by
    rw [← integral_indicator (ℱ.le n s hs), ← integral_indicator hSG_amb]
    congr 1 with ω
    by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ G <;> simp [h1, h2]
  rw [hset_eq]
  have hdiff_ae : ∀ᵐ ω ∂P₁.restrict (s ∩ G),
      logIncrementReal E n ω - c n ω =
        (logExcessPos E c n ω).toReal - (logExcessNeg E c n ω).toReal := by
    filter_upwards [ae_restrict_of_ae hIcc] with ω ⟨⟨hp, ht⟩, _⟩
    rw [logExcessPos_of_pos_lt_top hp ht, logExcessNeg_of_pos_lt_top hp ht]
    rcases le_total 0 (logIncrementReal E n ω - c n ω) with h0 | h0
    · rw [ENNReal.toReal_ofReal h0,
        ENNReal.ofReal_of_nonpos (by linarith : c n ω - logIncrementReal E n ω ≤ 0),
        ENNReal.toReal_zero, sub_zero]
    · rw [ENNReal.ofReal_of_nonpos h0, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ c n ω - logIncrementReal E n ω), zero_sub, neg_sub]
  rw [integral_congr_ae hdiff_ae]
  have hpos_meas : Measurable (logExcessPos E c n) := by
    have hEq : logExcessPos E c n =
        fun ω ↦ (max (logIncrement E n ω - (c n ω : EReal)) 0).toENNReal :=
      funext fun ω ↦ logExcessPos_def E c n ω
    rw [hEq]
    exact measurable_ereal_toENNReal.comp
      ((((measurable_logIncrement hE n).mono (ℱ.le (n + 1)) le_rfl).sub
        (measurable_coe_real_ereal.comp hc_meas)).max measurable_const)
  have hneg_meas : Measurable (logExcessNeg E c n) := by
    have hEq : logExcessNeg E c n =
        fun ω ↦ (max ((c n ω : EReal) - logIncrement E n ω) 0).toENNReal :=
      funext fun ω ↦ logExcessNeg_def E c n ω
    rw [hEq]
    exact measurable_ereal_toENNReal.comp
      (((measurable_coe_real_ereal.comp hc_meas).sub
        ((measurable_logIncrement hE n).mono (ℱ.le (n + 1)) le_rfl)).max measurable_const)
  have hpos_lint_lt : ∫⁻ ω in s ∩ G, logExcessPos E c n ω ∂P₁ < ⊤ := by
    have hae_le : ∀ᵐ ω ∂P₁.restrict (s ∩ G), logExcessPos E c n ω ≤ ENNReal.ofReal (2 * K) := by
      filter_upwards [ae_restrict_of_ae hIcc, ae_restrict_mem hSG_amb] with
        ω ⟨⟨hp, ht⟩, _, hhi⟩ ⟨_, hGω⟩
      obtain ⟨hcK, _, hhiK⟩ := hG_bdd ω hGω
      rw [logExcessPos_of_pos_lt_top hp ht]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hcK).1, (abs_le.mp hhiK).2])
    exact (lintegral_mono_ae hae_le).trans_lt (by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P₁ (s ∩ G)))
  have hneg_le_pos : ∫⁻ ω in s ∩ G, logExcessNeg E c n ω ∂P₁ ≤
      ∫⁻ ω in s ∩ G, logExcessPos E c n ω ∂P₁ := by
    rw [← setLIntegral_condLExp (hm := ℱ.le n) P₁ (logExcessNeg E c n) hSG_m,
      ← setLIntegral_condLExp (hm := ℱ.le n) P₁ (logExcessPos E c n) hSG_m]
    exact setLIntegral_mono_ae' hSG_amb (((isDriftCertificate_iff.mp hc).2.2 n).mono fun _ h _ ↦ h)
  have hneg_lint_lt : ∫⁻ ω in s ∩ G, logExcessNeg E c n ω ∂P₁ < ⊤ :=
    hneg_le_pos.trans_lt hpos_lint_lt
  have hpos_int : IntegrableOn (fun ω ↦ (logExcessPos E c n ω).toReal) (s ∩ G) P₁ :=
    integrable_toReal_of_lintegral_ne_top hpos_meas.aemeasurable hpos_lint_lt.ne
  have hneg_int : IntegrableOn (fun ω ↦ (logExcessNeg E c n ω).toReal) (s ∩ G) P₁ :=
    integrable_toReal_of_lintegral_ne_top hneg_meas.aemeasurable hneg_lint_lt.ne
  rw [integral_sub hpos_int hneg_int, sub_nonneg,
    integral_toReal hneg_meas.aemeasurable (ae_lt_top hneg_meas hneg_lint_lt.ne),
    integral_toReal hpos_meas.aemeasurable (ae_lt_top hpos_meas hpos_lint_lt.ne)]
  exact (ENNReal.toReal_le_toReal hneg_lint_lt.ne hpos_lint_lt.ne).mpr hneg_le_pos

/-- Single-horizon specialization of `master_typeII_bound_of_combined`: if at a fixed horizon `t`
one has deterministic `Ct` and `Ψt` (`Ψt 0 = 0`) satisfying
`exp(s Ct) * exp(∑_{k < t} ψ_k(s)) ≤ exp(s ∑_{k < t} c_k) * exp(Ψt(s))` `P₁`-a.s., then
`sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ≤ expNegRate (rateFun sMax Ψt Δ_t)`. -/
theorem single_horizon_combined_typeII_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {sMax : ℝ≥0∞} {ψ : ℕ → ℝ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : ∀ n, Measurable[ℱ n] (c n)) (hψ : IsMajorant E c sMax ψ ℱ P₁)
    {t : ℕ} {Ct : ℝ} {Ψt : ℝ → ℝ≥0∞} (hΨ0 : Ψt 0 = 0)
    (hcomb : ∀ s, 0 ≤ s → ENNReal.ofReal s < sMax →
      ∀ᵐ ω ∂P₁,
        ENNReal.ofReal (Real.exp (s * Ct)) *
            EReal.exp ((∑ k ∈ Finset.range t, ψ k s ω : ℝ≥0∞) : EReal) ≤
          ENNReal.ofReal (Real.exp (s * ∑ k ∈ Finset.range t, c k ω)) *
            EReal.exp (Ψt s : EReal))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    sequentialTypeII P₁ E t α ≤ fixedHorizonTypeII P₁ E t α ∧
      fixedHorizonTypeII P₁ E t α ≤
        expNegRate (rateFun sMax Ψt (max (Ct - Real.log (1 / α)) 0)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hrate0 : rateFun sMax Ψt (max (Ct - Real.log (1 / α)) 0) = 0 := by
      by_cases hle : Ct ≤ Real.log (1 / α)
      · rw [max_eq_right (sub_nonpos.mpr hle), rateFun_zero]
      · push Not at hle
        rw [max_eq_left (sub_nonneg.mpr hle.le)]
        refine le_antisymm (rateFun_le fun s hs0 hsMax hfin ↦ ?_) zero_le
        obtain ⟨ω, hω⟩ := (hcomb s hs0 hsMax).exists
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
          EReal.coe_ennreal_zero, EReal.exp_zero, mul_one, one_mul] at hω
        have hΨ_coe : EReal.exp (Ψt s : EReal) = ENNReal.ofReal (Real.exp (Ψt s).toReal) := by
          rw [← EReal.coe_ennreal_toReal hfin, EReal.exp_coe]
        rw [hΨ_coe] at hω
        have hsCt : s * Ct ≤ (Ψt s).toReal :=
          Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hω)
        have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
        exact (ENNReal.ofReal_eq_zero.mpr (by nlinarith)).le
    rw [hrate0, expNegRate_zero]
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
            filter_upwards [hcomb s hs0 hsMax] with ω hω
            simpa [C', Ψ', hk0] using hω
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

/-! ### Bounded log-increments (`hyp:bounded`, `eq:h5`) -/

section BoundedHypothesis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Bounded log-increments hypothesis** (`hyp:bounded`, `eq:h5`): predictable processes
`lLo n, lHi n : Ω → ℝ` with `lLo n ω < lHi n ω` and `exp(lLo n ω) ≤ E n ω ≤ exp(lHi n ω)`
`P₁`-a.s. for every `n : ℕ`. -/
def IsBoundedLogHyp (E : ℕ → Ω → ℝ≥0∞) (lLo lHi : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) : Prop :=
  (∀ n : ℕ, Measurable[ℱ n] (lLo n)) ∧
    (∀ n : ℕ, Measurable[ℱ n] (lHi n)) ∧
    (∀ n : ℕ, ∀ ω : Ω, lLo n ω < lHi n ω) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂P₁,
      ENNReal.ofReal (Real.exp (lLo n ω)) ≤ E n ω ∧
        E n ω ≤ ENNReal.ofReal (Real.exp (lHi n ω)))

/-- Definitional unfolding of `IsBoundedLogHyp`. -/
theorem isBoundedLogHyp_def (E : ℕ → Ω → ℝ≥0∞) (lLo lHi : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) :
    IsBoundedLogHyp E lLo lHi ℱ P₁ =
      ((∀ n : ℕ, Measurable[ℱ n] (lLo n)) ∧
        (∀ n : ℕ, Measurable[ℱ n] (lHi n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, lLo n ω < lHi n ω) ∧
        (∀ n : ℕ, ∀ᵐ ω ∂P₁,
          ENNReal.ofReal (Real.exp (lLo n ω)) ≤ E n ω ∧
            E n ω ≤ ENNReal.ofReal (Real.exp (lHi n ω)))) := by
  rfl

/-- Characterization of `IsBoundedLogHyp`. -/
@[simp]
theorem isBoundedLogHyp_iff {E : ℕ → Ω → ℝ≥0∞} {lLo lHi : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₁ : Measure Ω} :
    IsBoundedLogHyp E lLo lHi ℱ P₁ ↔
      (∀ n : ℕ, Measurable[ℱ n] (lLo n)) ∧
        (∀ n : ℕ, Measurable[ℱ n] (lHi n)) ∧
        (∀ n : ℕ, ∀ ω : Ω, lLo n ω < lHi n ω) ∧
        (∀ n : ℕ, ∀ᵐ ω ∂P₁,
          ENNReal.ofReal (Real.exp (lLo n ω)) ≤ E n ω ∧
            E n ω ≤ ENNReal.ofReal (Real.exp (lHi n ω))) := by
  rfl

/-- Stepwise log-increment **range** `r_n = lHi_n - lLo_n` (`hyp:bounded`). -/
def boundedRange (lLo lHi : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  lHi n ω - lLo n ω

/-- Definitional unfolding of `boundedRange`. -/
theorem boundedRange_def (lLo lHi : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    boundedRange lLo lHi n ω = lHi n ω - lLo n ω := by
  rfl

/-- Stepwise **downward gap** `d_n = c_n - lLo_n` (`hyp:bounded`). -/
def downwardGap (c lLo : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  c n ω - lLo n ω

/-- Definitional unfolding of `downwardGap`. -/
theorem downwardGap_def (c lLo : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    downwardGap c lLo n ω = c n ω - lLo n ω := by
  rfl

/-- Stepwise **drift position** `y_n = (c_n - lLo_n) / (lHi_n - lLo_n)` (`hyp:bounded`). -/
noncomputable def driftPosition (c lLo lHi : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (c n ω - lLo n ω) / (lHi n ω - lLo n ω)

/-- Definitional unfolding of `driftPosition`. -/
theorem driftPosition_def (c lLo lHi : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    driftPosition c lLo lHi n ω = (c n ω - lLo n ω) / (lHi n ω - lLo n ω) := by
  rfl

/-- Under `IsBoundedLogHyp`, `boundedRange lLo lHi n ω > 0` everywhere. -/
theorem IsBoundedLogHyp.boundedRange_pos {E : ℕ → Ω → ℝ≥0∞} {lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (n : ℕ) (ω : Ω) :
    0 < boundedRange lLo lHi n ω :=
  sub_pos.mpr ((isBoundedLogHyp_iff.mp h).2.2.1 n ω)

/-- Equivalence of `eq:h5` on `E_n` and on `L_n = logIncrementReal E n`:
`exp(lLo) ≤ E ≤ exp(lHi)` iff `(0 < E ∧ E < ⊤) ∧ lLo ≤ logIncrementReal E n ω ≤ lHi`. -/
theorem bounded_exp_iff_logIncrementReal {E : ℕ → Ω → ℝ≥0∞} {a b : ℝ} {n : ℕ} {ω : Ω} :
    (ENNReal.ofReal (Real.exp a) ≤ E n ω ∧ E n ω ≤ ENNReal.ofReal (Real.exp b)) ↔
      (0 < E n ω ∧ E n ω < ⊤) ∧
        (a ≤ logIncrementReal E n ω ∧ logIncrementReal E n ω ≤ b) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hpos : 0 < E n ω := (ENNReal.ofReal_pos.mpr (Real.exp_pos a)).trans_le hlo
    have hlt : E n ω < ⊤ := hhi.trans_lt ENNReal.ofReal_lt_top
    refine ⟨⟨hpos, hlt⟩, ?_, ?_⟩
    · have hlog := ENNReal.logOrderIso.monotone hlo
      rw [ENNReal.logOrderIso_apply, ENNReal.logOrderIso_apply,
        ENNReal.log_ofReal_of_pos (Real.exp_pos a), Real.log_exp, ← logIncrement_def,
        logIncrement_eq_coe_logIncrementReal hpos hlt, EReal.coe_le_coe_iff] at hlog
      exact hlog
    · have hlog := ENNReal.logOrderIso.monotone hhi
      rw [ENNReal.logOrderIso_apply, ENNReal.logOrderIso_apply,
        ENNReal.log_ofReal_of_pos (Real.exp_pos b), Real.log_exp, ← logIncrement_def,
        logIncrement_eq_coe_logIncrementReal hpos hlt, EReal.coe_le_coe_iff] at hlog
      exact hlog
  · rintro ⟨⟨hpos, hlt⟩, halo, hahi⟩
    rw [← ofReal_exp_logIncrementReal hpos hlt]
    exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr halo),
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hahi)⟩

/-- Under `IsBoundedLogHyp`, `0 < E n ω < ⊤` and `lLo n ω ≤ logIncrementReal E n ω ≤ lHi n ω`
`P₁`-a.s. -/
theorem IsBoundedLogHyp.ae_logIncrementReal_mem_Icc {E : ℕ → Ω → ℝ≥0∞} {lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (h : IsBoundedLogHyp E lLo lHi ℱ P₁) (n : ℕ) :
    ∀ᵐ ω ∂P₁, (0 < E n ω ∧ E n ω < ⊤) ∧
      logIncrementReal E n ω ∈ Icc (lLo n ω) (lHi n ω) := by
  filter_upwards [(isBoundedLogHyp_iff.mp h).2.2.2 n] with ω hω
  exact bounded_exp_iff_logIncrementReal.mp hω

/-- Under `IsBoundedLogHyp` and `IsDriftCertificate`, any valid drift certificate satisfies
`c n ω ≤ lHi n ω` (and hence `downwardGap c lLo n ω ≤ boundedRange lLo lHi n ω`) `P₁`-a.s. -/
theorem IsBoundedLogHyp.ae_le_upper {E : ℕ → Ω → ℝ≥0∞}
    {c lLo lHi : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (hE_meas : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (n : ℕ) :
    ∀ᵐ ω ∂P₁, c n ω ≤ lHi n ω ∧ downwardGap c lLo n ω ≤ boundedRange lLo lHi n ω := by
  obtain ⟨_, hhi_m, _, _⟩ := isBoundedLogHyp_iff.mp hbdd
  have hc_m := hc.measurable_pred n
  have hIcc := hbdd.ae_logIncrementReal_mem_Icc n
  let B : Set Ω := {ω | lHi n ω < c n ω}
  have hB_m : MeasurableSet[ℱ n] B := measurableSet_lt (hhi_m n) hc_m
  have hB_amb : MeasurableSet B := ℱ.le n B hB_m
  have hpos_zero : ∫⁻ ω in B, logExcessPos E c n ω ∂P₁ = 0 := by
    have hae0 : ∀ᵐ ω ∂P₁.restrict B, logExcessPos E c n ω = 0 := by
      filter_upwards [ae_restrict_of_ae hIcc, ae_restrict_mem hB_amb] with
        ω ⟨⟨hp, ht⟩, _, hhi⟩ hBω
      rw [logExcessPos_of_pos_lt_top hp ht]
      exact ENNReal.ofReal_of_nonpos (by dsimp [B] at hBω; linarith)
    exact (lintegral_congr_ae hae0).trans lintegral_zero
  have hneg_le_pos : ∫⁻ ω in B, logExcessNeg E c n ω ∂P₁ ≤
      ∫⁻ ω in B, logExcessPos E c n ω ∂P₁ := by
    rw [← setLIntegral_condLExp (hm := ℱ.le n) P₁ (logExcessNeg E c n) hB_m,
      ← setLIntegral_condLExp (hm := ℱ.le n) P₁ (logExcessPos E c n) hB_m]
    exact setLIntegral_mono_ae' hB_amb (((isDriftCertificate_iff.mp hc).2.2 n).mono fun _ h _ ↦ h)
  have hneg_zero : ∫⁻ ω in B, logExcessNeg E c n ω ∂P₁ = 0 :=
    nonpos_iff_eq_zero.mp (hneg_le_pos.trans_eq hpos_zero)
  have hneg_meas : Measurable (logExcessNeg E c n) := by
    have hEq : logExcessNeg E c n =
        fun ω ↦ (max ((c n ω : EReal) - logIncrement E n ω) 0).toENNReal :=
      funext fun ω ↦ logExcessNeg_def E c n ω
    rw [hEq]
    exact measurable_ereal_toENNReal.comp
      (((measurable_coe_real_ereal.comp (hc_m.mono (ℱ.le n) le_rfl)).sub
        ((measurable_logIncrement hE_meas n).mono (ℱ.le (n + 1)) le_rfl)).max measurable_const)
  have hae_neg0 : ∀ᵐ ω ∂P₁.restrict B, logExcessNeg E c n ω = 0 :=
    (lintegral_eq_zero_iff hneg_meas).mp hneg_zero
  have hB_null : P₁ B = 0 := by
    have hfalse : ∀ᵐ ω ∂P₁.restrict B, False := by
      filter_upwards [ae_restrict_of_ae hIcc, ae_restrict_mem hB_amb, hae_neg0] with
        ω ⟨⟨hp, ht⟩, _, hhi⟩ hBω h0
      rw [logExcessNeg_of_pos_lt_top hp ht, ENNReal.ofReal_eq_zero] at h0
      dsimp [B] at hBω
      linarith
    simpa [ae_iff] using hfalse
  have hc_le : ∀ᵐ ω ∂P₁, c n ω ≤ lHi n ω := by
    rw [ae_iff]; simpa [B, not_le] using hB_null
  filter_upwards [hc_le] with ω hω
  exact ⟨hω, sub_le_sub_right hω (lLo n ω)⟩

/-- Under `IsBoundedLogHyp` and `IsDriftCertificate`, whenever `lLo n ω ≤ c n ω` `P₁`-a.s.
(`hyp:bounded`), we have `0 ≤ d_n ≤ r_n` and `y_n ∈ [0, 1]` `P₁`-a.s. -/
theorem IsBoundedLogHyp.ae_downwardGap_and_driftPosition {E : ℕ → Ω → ℝ≥0∞}
    {c lLo lHi : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (hE_meas : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁)
    (hlo_c : ∀ n, ∀ᵐ ω ∂P₁, lLo n ω ≤ c n ω) (n : ℕ) :
    ∀ᵐ ω ∂P₁,
      (0 ≤ downwardGap c lLo n ω ∧ downwardGap c lLo n ω ≤ boundedRange lLo lHi n ω) ∧
        driftPosition c lLo lHi n ω ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [hbdd.ae_le_upper hE_meas hc n, hlo_c n] with ω ⟨_, hd_le⟩ hlo
  have hr_pos : 0 < boundedRange lLo lHi n ω := hbdd.boundedRange_pos n ω
  have hd_nn : 0 ≤ downwardGap c lLo n ω := sub_nonneg.mpr hlo
  refine ⟨⟨hd_nn, hd_le⟩, div_nonneg hd_nn hr_pos.le, (div_le_one hr_pos).mpr hd_le⟩

end BoundedHypothesis

/-! ### Quadratic and exact chord majorants (`cor:rung5`, `eq:maj-rung5`) -/

section Majorants

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Rung 5 quadratic (Hoeffding) majorant** (`cor:rung5`, `eq:maj-rung5`):
`ψ_n^{quad}(s) = r_n^2 s^2 / 8`. -/
noncomputable def rung5QuadMajorant (r : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (r n ω ^ 2 * s ^ 2 / 8)

/-- Definitional unfolding of `rung5QuadMajorant`. -/
theorem rung5QuadMajorant_def (r : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung5QuadMajorant r n s ω = ENNReal.ofReal (r n ω ^ 2 * s ^ 2 / 8) := by
  rfl

/-- At `s = 0`, `rung5QuadMajorant` vanishes. -/
@[simp]
theorem rung5QuadMajorant_zero (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rung5QuadMajorant r n 0 ω = 0 := by
  simp [rung5QuadMajorant]

/-- **Rung 5 exact chord majorant** (`cor:rung5`, `eq:maj-rung5`):
`ψ_n^{exact}(s) = s d_n + log((d_n / r_n) e^{-s r_n} + (1 - d_n / r_n))`. -/
noncomputable def rung5ExactMajorant (d r : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (s * d n ω +
    Real.log ((d n ω / r n ω) * Real.exp (-s * r n ω) + (1 - d n ω / r n ω)))

/-- Definitional unfolding of `rung5ExactMajorant`. -/
theorem rung5ExactMajorant_def (d r : ℕ → Ω → ℝ) (n : ℕ) (s : ℝ) (ω : Ω) :
    rung5ExactMajorant d r n s ω =
      ENNReal.ofReal (s * d n ω +
        Real.log ((d n ω / r n ω) * Real.exp (-s * r n ω) + (1 - d n ω / r n ω))) := by
  rfl

/-- At `s = 0`, `rung5ExactMajorant` vanishes. -/
@[simp]
theorem rung5ExactMajorant_zero (d r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rung5ExactMajorant d r n 0 ω = 0 := by
  simp [rung5ExactMajorant]

/-- **Conditional Hoeffding majorant** (`cor:rung5`, `eq:maj-rung5`): under `IsBoundedLogHyp` and
`IsDriftCertificate`, `rung5QuadMajorant (boundedRange lLo lHi)` is a valid `IsMajorant` on
`[0, ∞)`. -/
theorem isMajorant_rung5Quad {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) :
    IsMajorant E c ⊤ (rung5QuadMajorant (boundedRange lLo lHi)) ℱ P₁ := by
  obtain ⟨hlo_m, hhi_m, _, _⟩ := isBoundedLogHyp_iff.mp hbdd
  refine isMajorant_of_anchoredCondMGF_le ENNReal.zero_lt_top
    (fun n s _ _ ↦ by
      have hr_m : Measurable[ℱ n] (boundedRange lLo lHi n) := (hhi_m n).sub (hlo_m n)
      exact ENNReal.measurable_ofReal.comp (((hr_m.pow_const 2).mul_const (s ^ 2)).div_const 8))
    (fun n _ ↦ rung5QuadMajorant_zero _ n _)
    fun n s hs0 _ ↦ ?_
  have hIcc := hbdd.ae_logIncrementReal_mem_Icc n
  have hL_meas : Measurable (logIncrementReal E n) := by
    have hEq : logIncrementReal E n = fun ω ↦ (ENNReal.log (E n ω)).toReal :=
      funext fun ω ↦ logIncrementReal_def E n ω
    rw [hEq]
    exact measurable_ereal_toReal.comp
      (ENNReal.measurable_log.comp ((hE n).mono (ℱ.le (n + 1)) le_rfl))
  have hc_meas : Measurable (c n) := (hc.measurable_pred n).mono (ℱ.le n) le_rfl
  let G : ℕ → Set Ω := fun k ↦
    {ω | |c n ω| ≤ (k : ℝ) ∧ |lLo n ω| ≤ (k : ℝ) ∧ |lHi n ω| ≤ (k : ℝ)}
  have hG_m : ∀ k, MeasurableSet[ℱ n] (G k) := fun k ↦
    (measurableSet_le (continuous_abs.measurable.comp (hc.measurable_pred n))
        measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (hlo_m n)) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp (hhi_m n)) measurable_const))
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul hc_meas))).mul
      (((hE n).mono (ℱ.le (n + 1)) le_rfl).pow_const (-s))
  have hstep_k : ∀ k : ℕ,
      ∀ᵐ ω ∂P₁, P₁⁻[(G k).indicator F | ℱ n] ω ≤
        (rung5QuadMajorant (boundedRange lLo lHi) n s ω : EReal).exp := by
    intro k
    have hGk_amb : MeasurableSet (G k) := ℱ.le n (G k) (hG_m k)
    obtain ⟨hsub_int, hsub_nn⟩ :=
      condExp_indicator_sub_nonneg hE hc hIcc (hG_m k) (Nat.cast_nonneg k) fun _ hω ↦ hω
    let Dk : Ω → ℝ := (G k).indicator (fun ω ↦ c n ω - logIncrementReal E n ω)
    let Ak : Ω → ℝ := (G k).indicator (fun ω ↦ c n ω - lHi n ω)
    let Bk : Ω → ℝ := (G k).indicator (fun ω ↦ c n ω - lLo n ω)
    have hAk_m : Measurable[ℱ n] Ak :=
      ((hc.measurable_pred n).sub (hhi_m n)).indicator (hG_m k)
    have hBk_m : Measurable[ℱ n] Bk :=
      ((hc.measurable_pred n).sub (hlo_m n)).indicator (hG_m k)
    have hDk_eq :
        Dk = fun ω ↦ -((G k).indicator (fun ω' ↦ logIncrementReal E n ω' - c n ω') ω) := by
      ext ω; by_cases hω : ω ∈ G k <;> simp [Dk, hω]
    have hDk_int : Integrable Dk P₁ := by rw [hDk_eq]; exact hsub_int.neg
    have hDk_Icc : ∀ᵐ ω ∂P₁, Dk ω ∈ Icc (Ak ω) (Bk ω) := by
      filter_upwards [hIcc] with ω ⟨_, hlo, hhi⟩
      by_cases hω : ω ∈ G k
      · simp only [Dk, Ak, Bk, Set.indicator_of_mem hω, mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · simp [Dk, Ak, Bk, Set.indicator_of_notMem hω]
    have hwidth : ∀ᵐ ω ∂P₁, Bk ω - Ak ω ≤ 2 * (k : ℝ) := by
      refine ae_of_all _ fun ω ↦ ?_
      by_cases hω : ω ∈ G k
      · have ⟨_, hloK, hhiK⟩ := hω
        simp only [Ak, Bk, Set.indicator_of_mem hω]
        linarith [(abs_le.mp hloK).1, (abs_le.mp hhiK).2]
      · simp only [Ak, Bk, Set.indicator_of_notMem hω, sub_self]
        positivity
    have hexp_int : Integrable (fun ω ↦ Real.exp (s * Dk ω)) P₁ := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hDk_int.aestronglyMeasurable.const_mul s)) (Real.exp (s * (2 * (k : ℝ)))) ?_
      filter_upwards [hIcc] with ω ⟨_, hlo, hhi⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      by_cases hω : ω ∈ G k
      · have ⟨hcK, hloK, _⟩ := hω
        simp only [Dk, Set.indicator_of_mem hω]
        exact mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.mp hcK).2, (abs_le.mp hloK).1]) hs0
      · simp only [Dk, Set.indicator_of_notMem hω, mul_zero]
        positivity
    have hhoeff := condExp_exp_mul_le_exp_condExp_add_sq_of_mem_Icc (ℱ.le n) hAk_m hBk_m hDk_int
      hDk_Icc hwidth (r := s) hexp_int
    have hDk_ce_np : P₁[Dk | ℱ n] ≤ᵐ[P₁] 0 := by
      have h1 : P₁[Dk | ℱ n] =ᵐ[P₁]
          -P₁[(G k).indicator (fun ω ↦ logIncrementReal E n ω - c n ω) | ℱ n] := by
        rw [hDk_eq]; exact condExp_neg _ (ℱ n)
      filter_upwards [h1, hsub_nn] with ω hω hnnω
      rw [hω, Pi.neg_apply, Pi.zero_apply]
      exact neg_nonpos.mpr hnnω
    have hcond_ofReal := condLExp_ofReal_ae_eq_ofReal_condExp (ℱ.le n) hexp_int
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hGk_ind : P₁⁻[(G k).indicator F | ℱ n] =ᵐ[P₁]
        (G k).indicator (P₁⁻[fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω)) | ℱ n]) := by
      have hae_eq : (G k).indicator F =ᵐ[P₁]
          (G k).indicator (fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω))) := by
        filter_upwards [hIcc] with ω ⟨⟨hp, ht⟩, _⟩
        by_cases hω : ω ∈ G k
        · simp only [Set.indicator_of_mem hω, F, Dk]
          rw [rpow_neg_eq_ofReal_exp_logIncrementReal hp ht s,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        · simp [Set.indicator_of_notMem hω]
      have hpull := TauCeti.MeasureTheory.condLExp_mul_of_measurable_left
        (P := P₁) (m₀ := mΩ) (X := fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω))) (ℱ.le n)
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hG_m k))
        (hexp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      refine (condLExp_congr_ae (mΩ := ℱ n) hae_eq).trans ?_
      have hmul_eq : (fun ω ↦ (G k).indicator (1 : Ω → ℝ≥0∞) ω *
          ENNReal.ofReal (Real.exp (s * Dk ω))) =
          (G k).indicator (fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω))) := by
        ext ω; by_cases hω : ω ∈ G k <;> simp [hω]
      rw [← hmul_eq]
      refine hpull.trans (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ G k <;> simp [hω]
    filter_upwards [hGk_ind, hcond_ofReal, hhoeff, hDk_ce_np] with ω h1 h2 h3 h4
    rw [h1]
    by_cases hω : ω ∈ G k
    · simp only [Set.indicator_of_mem hω] at h2 ⊢
      rw [h2, rung5QuadMajorant_def, EReal.coe_ennreal_ofReal,
        max_eq_left (by positivity : 0 ≤ boundedRange lLo lHi n ω ^ 2 * s ^ 2 / 8),
        EReal.exp_coe]
      refine (ENNReal.ofReal_le_ofReal h3).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.exp_le_exp]
      have hsc : s * P₁[Dk | ℱ n] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 h4
      have hBA : Bk ω - Ak ω = boundedRange lLo lHi n ω := by
        simp only [Ak, Bk, Set.indicator_of_mem hω, boundedRange]
        ring
      rw [hBA]
      linarith
    · simp [Set.indicator_of_notMem hω]
  have hmono : Monotone (fun k ↦ (G k).indicator F) := by
    intro a b hab ω
    by_cases ha : ω ∈ G a
    · have hb : ω ∈ G b :=
        ⟨ha.1.trans (Nat.cast_le.mpr hab), ha.2.1.trans (Nat.cast_le.mpr hab),
          ha.2.2.trans (Nat.cast_le.mpr hab)⟩
      simp [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    · simp [Set.indicator_of_notMem ha]
  have hsup_eq : (⨆ k : ℕ, (G k).indicator F) = F := by
    ext ω
    obtain ⟨k, hk⟩ := exists_nat_ge (max (max |c n ω| |lLo n ω|) |lHi n ω|)
    have hωG : ω ∈ G k :=
      ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hk),
        (le_max_right _ _).trans ((le_max_left _ _).trans hk),
        (le_max_right _ _).trans hk⟩
    rw [iSup_apply]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨k, by simp [Set.indicator_of_mem hωG]⟩)
    rintro _ ⟨j, rfl⟩
    by_cases hj : ω ∈ G j <;> simp [hj]
  have hsup_ce := condLExp_iSup_ae (P := P₁) (ℱ.le n)
    (fun k ↦ hF_meas.indicator (ℱ.le n (G k) (hG_m k))) hmono
  rw [hsup_eq] at hsup_ce
  have hall_k : ∀ᵐ ω ∂P₁, ∀ k : ℕ,
      P₁⁻[(G k).indicator F | ℱ n] ω ≤
        (rung5QuadMajorant (boundedRange lLo lHi) n s ω : EReal).exp :=
    ae_all_iff.mpr hstep_k
  filter_upwards [hsup_ce, hall_k] with ω hsupω hkω
  rw [anchoredCondMGF_def]
  change P₁⁻[F | ℱ n] ω ≤ _
  rw [hsupω]
  exact ciSup_le hkω

/-- **Rung 5 exact chord majorant on any enlarged range** (`cor:rung5`, `eq:maj-rung5`,
`app:rung5`): for any `ℱ n`-measurable range bound `r n ω ≥ boundedRange lLo lHi n ω`,
`rung5ExactMajorant (downwardGap c lLo) r` is an `IsMajorant` on `[0, ∞)`. -/
theorem isMajorant_rung5Exact_of_le {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi r : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁)
    (hr_m : ∀ n, Measurable[ℱ n] (r n))
    (hr_ge : ∀ n ω, boundedRange lLo lHi n ω ≤ r n ω) :
    IsMajorant E c ⊤ (rung5ExactMajorant (downwardGap c lLo) r) ℱ P₁ := by
  obtain ⟨hlo_m, hhi_m, _, _⟩ := isBoundedLogHyp_iff.mp hbdd
  refine isMajorant_of_anchoredCondMGF_le ENNReal.zero_lt_top
    (fun n s _ _ ↦ by
      have hd_m : Measurable[ℱ n] (downwardGap c lLo n) :=
        (hc.measurable_pred n).sub (hlo_m n)
      refine ENNReal.measurable_ofReal.comp ((measurable_const.mul hd_m).add
        (Real.measurable_log.comp ?_))
      exact (((hd_m.div (hr_m n)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (hr_m n)))).add
        (measurable_const.sub (hd_m.div (hr_m n)))))
    (fun n _ ↦ rung5ExactMajorant_zero _ _ n _)
    fun n s hs0 _ ↦ ?_
  have hIcc := hbdd.ae_logIncrementReal_mem_Icc n
  have hL_meas : Measurable (logIncrementReal E n) :=
    (measurable_logIncrementReal hE n).mono (ℱ.le (n + 1)) le_rfl
  have hc_meas : Measurable (c n) := (hc.measurable_pred n).mono (ℱ.le n) le_rfl
  let G : ℕ → Set Ω := fun k ↦
    {ω | |c n ω| ≤ (k : ℝ) ∧ |lLo n ω| ≤ (k : ℝ) ∧ |lHi n ω| ≤ (k : ℝ) ∧
      r n ω ≤ (k : ℝ) ∧ 1 / ((k : ℝ) + 1) ≤ r n ω}
  have hG_m : ∀ k, MeasurableSet[ℱ n] (G k) := fun k ↦
    (measurableSet_le (continuous_abs.measurable.comp (hc.measurable_pred n))
        measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (hlo_m n)) measurable_const).inter
        ((measurableSet_le (continuous_abs.measurable.comp (hhi_m n)) measurable_const).inter
          ((measurableSet_le (hr_m n) measurable_const).inter
            (measurableSet_le measurable_const (hr_m n)))))
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul hc_meas))).mul
      (((hE n).mono (ℱ.le (n + 1)) le_rfl).pow_const (-s))
  have hstep_k : ∀ k : ℕ,
      ∀ᵐ ω ∂P₁, P₁⁻[(G k).indicator F | ℱ n] ω ≤
        (rung5ExactMajorant (downwardGap c lLo) r n s ω : EReal).exp := by
    intro k
    have hGk_amb : MeasurableSet (G k) := ℱ.le n (G k) (hG_m k)
    obtain ⟨hsub_int, hsub_nn⟩ := condExp_indicator_sub_nonneg hE hc hIcc (hG_m k)
      (Nat.cast_nonneg k) fun _ hω ↦ ⟨hω.1, hω.2.1, hω.2.2.1⟩
    let Dk : Ω → ℝ := (G k).indicator (fun ω ↦ c n ω - logIncrementReal E n ω)
    have hDk_eq :
        Dk = fun ω ↦ -((G k).indicator (fun ω' ↦ logIncrementReal E n ω' - c n ω') ω) := by
      ext ω; by_cases hω : ω ∈ G k <;> simp [Dk, hω]
    have hDk_int : Integrable Dk P₁ := by rw [hDk_eq]; exact hsub_int.neg
    have hexp_int : Integrable (fun ω ↦ Real.exp (s * Dk ω)) P₁ := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hDk_int.aestronglyMeasurable.const_mul s)) (Real.exp (s * (2 * (k : ℝ)))) ?_
      filter_upwards [hIcc] with ω ⟨_, hlo, _⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      by_cases hω : ω ∈ G k
      · have ⟨hcK, hloK, _⟩ := hω
        dsimp [Dk]
        rw [Set.indicator_of_mem hω]
        exact mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.mp hcK).2, (abs_le.mp hloK).1]) hs0
      · dsimp [Dk]
        rw [Set.indicator_of_notMem hω, mul_zero]
        positivity
    let base : Ω → ℝ := (G k).indicator (fun ω ↦
      Real.exp (s * downwardGap c lLo n ω) *
        ((downwardGap c lLo n ω / r n ω) * Real.exp (-s * r n ω) +
          (1 - downwardGap c lLo n ω / r n ω)))
    let slope : Ω → ℝ := (G k).indicator (fun ω ↦
      Real.exp (s * downwardGap c lLo n ω) * ((1 - Real.exp (-s * r n ω)) / r n ω))
    have hslope_m : StronglyMeasurable[ℱ n] slope := by
      have hm : Measurable[ℱ n] (fun ω ↦
          Real.exp (s * downwardGap c lLo n ω) * ((1 - Real.exp (-s * r n ω)) / r n ω)) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((hc.measurable_pred n).sub (hlo_m n)))).mul
          ((measurable_const.sub (Real.continuous_exp.measurable.comp
            (measurable_const.mul (hr_m n)))).div (hr_m n))
      exact (hm.indicator (hG_m k)).stronglyMeasurable
    have hbase_m : StronglyMeasurable[ℱ n] base := by
      have hm : Measurable[ℱ n] (fun ω ↦
          Real.exp (s * downwardGap c lLo n ω) *
            ((downwardGap c lLo n ω / r n ω) * Real.exp (-s * r n ω) +
              (1 - downwardGap c lLo n ω / r n ω))) :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((hc.measurable_pred n).sub (hlo_m n)))).mul
          (((((hc.measurable_pred n).sub (hlo_m n)).div (hr_m n)).mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul (hr_m n)))).add
            (measurable_const.sub (((hc.measurable_pred n).sub (hlo_m n)).div (hr_m n))))
      exact (hm.indicator (hG_m k)).stronglyMeasurable
    have hslope_nn : ∀ ω, 0 ≤ slope ω := fun ω ↦ by
      by_cases hω : ω ∈ G k
      · dsimp [slope]
        rw [Set.indicator_of_mem hω]
        have hr_pos : 0 < r n ω := (hbdd.boundedRange_pos n ω).trans_le (hr_ge n ω)
        exact mul_nonneg (Real.exp_pos _).le (div_nonneg
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) hr_pos.le)
      · dsimp [slope]; rw [Set.indicator_of_notMem hω]
    have hslope_bdd : ∀ ω, |slope ω| ≤ Real.exp (s * (2 * (k : ℝ))) * ((k : ℝ) + 1) := fun ω ↦ by
      by_cases hω : ω ∈ G k
      · have ⟨hcK, hloK, _, _, hr_lo⟩ := hω
        have hr_pos : 0 < r n ω := lt_of_lt_of_le (by positivity) hr_lo
        rw [abs_of_nonneg (hslope_nn ω)]
        dsimp [slope]
        rw [Set.indicator_of_mem hω]
        have hexp1 : Real.exp (s * downwardGap c lLo n ω) ≤ Real.exp (s * (2 * (k : ℝ))) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (by
            dsimp [downwardGap]; linarith [(abs_le.mp hcK).2, (abs_le.mp hloK).1]) hs0
        have hfrac : (1 - Real.exp (-s * r n ω)) / r n ω ≤ (k : ℝ) + 1 := by
          rw [div_le_iff₀ hr_pos]
          have h1 : 1 - Real.exp (-s * r n ω) ≤ 1 := by linarith [Real.exp_pos (-s * r n ω)]
          have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * r n ω := by
            have hmul := mul_le_mul_of_nonneg_left hr_lo (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
            rwa [mul_one_div_cancel (by positivity : ((k : ℝ) + 1) ≠ 0)] at hmul
          linarith
        exact mul_le_mul hexp1 hfrac (div_nonneg (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (by nlinarith))) hr_pos.le) (Real.exp_pos _).le
      · dsimp [slope]; rw [Set.indicator_of_notMem hω, abs_zero]; positivity
    have hbase_int : Integrable base P₁ := by
      refine Integrable.of_bound (hbase_m.mono (ℱ.le n)).aestronglyMeasurable
        (Real.exp (s * (2 * (k : ℝ))) * (2 * (2 * (k : ℝ)) * ((k : ℝ) + 1) + 1)) ?_
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hω : ω ∈ G k
      · have ⟨hcK, hloK, _, _, hr_lo⟩ := hω
        have hr_pos : 0 < r n ω := lt_of_lt_of_le (by positivity) hr_lo
        dsimp [base]
        rw [Set.indicator_of_mem hω, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp1 : Real.exp (s * downwardGap c lLo n ω) ≤ Real.exp (s * (2 * (k : ℝ))) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (by
            dsimp [downwardGap]; linarith [(abs_le.mp hcK).2, (abs_le.mp hloK).1]) hs0
        have hd_abs : |downwardGap c lLo n ω| ≤ 2 * (k : ℝ) := by
          dsimp [downwardGap]; rw [abs_le]
          exact ⟨by linarith [(abs_le.mp hcK).1, (abs_le.mp hloK).2],
            by linarith [(abs_le.mp hcK).2, (abs_le.mp hloK).1]⟩
        have hy_abs : |downwardGap c lLo n ω / r n ω| ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) := by
          rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
          have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * r n ω := by
            have hmul := mul_le_mul_of_nonneg_left hr_lo (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
            rwa [mul_one_div_cancel (by positivity : ((k : ℝ) + 1) ≠ 0)] at hmul
          nlinarith [abs_nonneg (downwardGap c lLo n ω)]
        have hlin_abs : |(downwardGap c lLo n ω / r n ω) * Real.exp (-s * r n ω) +
            (1 - downwardGap c lLo n ω / r n ω)| ≤ 2 * (2 * (k : ℝ)) * ((k : ℝ) + 1) + 1 := by
          have hexp_le1 : Real.exp (-s * r n ω) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          have htri := abs_add_le ((downwardGap c lLo n ω / r n ω) * Real.exp (-s * r n ω))
            (1 - downwardGap c lLo n ω / r n ω)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
          have htri2 := abs_sub (1 : ℝ) (downwardGap c lLo n ω / r n ω)
          rw [abs_one] at htri2
          nlinarith [abs_nonneg (downwardGap c lLo n ω / r n ω), Real.exp_pos (-s * r n ω)]
        exact mul_le_mul hexp1 hlin_abs (abs_nonneg _) (Real.exp_pos _).le
      · dsimp [base]; rw [Set.indicator_of_notMem hω, abs_zero]; positivity
    have hprod_int : Integrable (slope * Dk) P₁ :=
      hDk_int.bdd_mul (hslope_m.mono (ℱ.le n)).aestronglyMeasurable
        (ae_of_all _ hslope_bdd)
    have hchord_ae : (fun ω ↦ Real.exp (s * Dk ω)) ≤ᵐ[P₁]
        fun ω ↦ base ω + (slope * Dk) ω + (G k)ᶜ.indicator (1 : Ω → ℝ) ω := by
      filter_upwards [hIcc] with ω ⟨_, hlo, hhi⟩
      by_cases hω : ω ∈ G k
      · simp only [Dk, base, slope, Pi.mul_apply, Set.indicator_of_mem hω,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
        have hr_pos : 0 < r n ω := (hbdd.boundedRange_pos n ω).trans_le (hr_ge n ω)
        set d := downwardGap c lLo n ω
        set R := r n ω
        have hAB : d - R < d := by linarith
        have hy_mem : c n ω - logIncrementReal E n ω ∈ Icc (d - R) d := by
          have hr_ge_ω := hr_ge n ω
          dsimp [d, R, downwardGap, boundedRange] at *
          exact ⟨by linarith, by linarith⟩
        have hch := Real.exp_mul_le_add_mul (a := d - R) (b := d)
          (x := c n ω - logIncrementReal E n ω) hAB hy_mem s
        refine hch.trans_eq ?_
        have hexpA : Real.exp (s * (d - R)) = Real.exp (s * d) * Real.exp (-s * R) := by
          rw [← Real.exp_add]; congr 1; ring
        have hBA : d - (d - R) = R := by ring
        rw [hexpA, hBA]
        field_simp [hr_pos.ne']
        ring
      · simp [Dk, base, slope, Set.indicator_of_notMem hω,
          Set.indicator_of_mem (Set.mem_compl hω)]
    have hcompl_m : StronglyMeasurable[ℱ n] ((G k)ᶜ.indicator (1 : Ω → ℝ)) :=
      stronglyMeasurable_const.indicator (hG_m k).compl
    have hcompl_int : Integrable ((G k)ᶜ.indicator (1 : Ω → ℝ)) P₁ :=
      (integrable_const (1 : ℝ)).indicator (ℱ.le n _ (hG_m k).compl)
    have hce_mono := condExp_mono (m := ℱ n) hexp_int ((hbase_int.add hprod_int).add hcompl_int)
      hchord_ae
    have hce_add1 := condExp_add (hbase_int.add hprod_int) hcompl_int (ℱ n)
    have hce_add2 := condExp_add hbase_int hprod_int (ℱ n)
    have hce_base := condExp_of_stronglyMeasurable (ℱ.le n) hbase_m hbase_int
    have hce_compl := condExp_of_stronglyMeasurable (ℱ.le n) hcompl_m hcompl_int
    have hce_prod := condExp_mul_of_stronglyMeasurable_left (m := ℱ n) hslope_m hprod_int hDk_int
    have hDk_ce_np : P₁[Dk | ℱ n] ≤ᵐ[P₁] 0 := by
      have h1 : P₁[Dk | ℱ n] =ᵐ[P₁]
          -P₁[(G k).indicator (fun ω ↦ logIncrementReal E n ω - c n ω) | ℱ n] := by
        rw [hDk_eq]; exact condExp_neg _ (ℱ n)
      filter_upwards [h1, hsub_nn] with ω hω hnnω
      rw [hω, Pi.neg_apply, Pi.zero_apply]; exact neg_nonpos.mpr hnnω
    have hcond_ofReal := condLExp_ofReal_ae_eq_ofReal_condExp (ℱ.le n) hexp_int
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hGk_ind : P₁⁻[(G k).indicator F | ℱ n] =ᵐ[P₁]
        (G k).indicator (P₁⁻[fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω)) | ℱ n]) := by
      have hae_eq : (G k).indicator F =ᵐ[P₁]
          (G k).indicator (fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω))) := by
        filter_upwards [hIcc] with ω ⟨⟨hp, ht⟩, _⟩
        by_cases hω : ω ∈ G k
        · simp only [Set.indicator_of_mem hω, F, Dk]
          rw [rpow_neg_eq_ofReal_exp_logIncrementReal hp ht s,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        · simp [Set.indicator_of_notMem hω]
      have hpull := TauCeti.MeasureTheory.condLExp_mul_of_measurable_left
        (P := P₁) (m₀ := mΩ) (X := fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω))) (ℱ.le n)
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hG_m k))
        (hexp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      refine (condLExp_congr_ae (mΩ := ℱ n) hae_eq).trans ?_
      have hmul_eq : (fun ω ↦ (G k).indicator (1 : Ω → ℝ≥0∞) ω *
          ENNReal.ofReal (Real.exp (s * Dk ω))) =
          (G k).indicator (fun ω ↦ ENNReal.ofReal (Real.exp (s * Dk ω))) := by
        ext ω; by_cases hω : ω ∈ G k <;> simp [hω]
      rw [← hmul_eq]
      refine hpull.trans (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ G k <;> simp [hω]
    filter_upwards [hGk_ind, hcond_ofReal, hce_mono, hce_add1, hce_add2, hce_prod, hDk_ce_np]
      with ω h1 h2 h3 h4 h5 h6 h7
    rw [h1]
    by_cases hω : ω ∈ G k
    · simp only [Set.indicator_of_mem hω] at h2 ⊢
      rw [h2]
      refine (ENNReal.ofReal_le_ofReal h3).trans ?_
      rw [h4, Pi.add_apply, h5, Pi.add_apply, hce_base, hce_compl, h6, Pi.mul_apply]
      simp only [base, Set.indicator_of_mem hω,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
      have hsp_np : slope ω * P₁[Dk | ℱ n] ω ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hslope_nn ω) h7
      have hle_base : Real.exp (s * downwardGap c lLo n ω) *
          ((downwardGap c lLo n ω / r n ω) * Real.exp (-s * r n ω) +
            (1 - downwardGap c lLo n ω / r n ω)) + slope ω * P₁[Dk | ℱ n] ω ≤
          Real.exp (s * downwardGap c lLo n ω) *
            ((downwardGap c lLo n ω / r n ω) * Real.exp (-s * r n ω) +
              (1 - downwardGap c lLo n ω / r n ω)) := by linarith
      refine (ENNReal.ofReal_le_ofReal hle_base).trans ?_
      rw [rung5ExactMajorant_def, EReal.coe_ennreal_ofReal, EReal.exp_coe]
      set q := (downwardGap c lLo n ω / r n ω) * Real.exp (-s * r n ω) +
        (1 - downwardGap c lLo n ω / r n ω)
      by_cases hq : 0 < q
      · refine ENNReal.ofReal_le_ofReal ?_
        have hq_eq : Real.exp (s * downwardGap c lLo n ω) * q =
            Real.exp (s * downwardGap c lLo n ω + Real.log q) := by
          rw [Real.exp_add, Real.exp_log hq]
        rw [hq_eq, Real.exp_le_exp]
        exact le_max_left _ _
      · push Not at hq
        have hnp : Real.exp (s * downwardGap c lLo n ω) * q ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hq
        rw [ENNReal.ofReal_of_nonpos hnp]
        exact zero_le
    · simp [Set.indicator_of_notMem hω]
  have hmono : Monotone (fun k ↦ (G k).indicator F) := by
    intro a b hab ω
    by_cases ha : ω ∈ G a
    · have hb : ω ∈ G b :=
        ⟨ha.1.trans (Nat.cast_le.mpr hab), ha.2.1.trans (Nat.cast_le.mpr hab),
          ha.2.2.1.trans (Nat.cast_le.mpr hab), ha.2.2.2.1.trans (Nat.cast_le.mpr hab),
          le_trans (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hab 1)) ha.2.2.2.2⟩
      simp [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    · simp [Set.indicator_of_notMem ha]
  have hsup_eq : (⨆ k : ℕ, (G k).indicator F) = F := by
    ext ω
    have hr_pos : 0 < r n ω := (hbdd.boundedRange_pos n ω).trans_le (hr_ge n ω)
    obtain ⟨k₁, hk₁⟩ := exists_nat_ge (max (max (max |c n ω| |lLo n ω|) |lHi n ω|) (r n ω))
    obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hr_pos
    set k := max k₁ k₂
    have hk1_le : (k₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hk2_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₂ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1)
    have hωG : ω ∈ G k :=
      ⟨(le_max_left _ _).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (hk₁.trans hk1_le))),
        (le_max_right _ _).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (hk₁.trans hk1_le))),
        (le_max_right _ _).trans ((le_max_left _ _).trans (hk₁.trans hk1_le)),
        (le_max_right _ _).trans (hk₁.trans hk1_le),
        hk2_le.trans hk₂.le⟩
    rw [iSup_apply]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨k, by simp [Set.indicator_of_mem hωG]⟩)
    rintro _ ⟨j, rfl⟩
    by_cases hj : ω ∈ G j <;> simp [hj]
  have hsup_ce := condLExp_iSup_ae (P := P₁) (ℱ.le n)
    (fun k ↦ hF_meas.indicator (ℱ.le n (G k) (hG_m k))) hmono
  rw [hsup_eq] at hsup_ce
  have hall_k : ∀ᵐ ω ∂P₁, ∀ k : ℕ,
      P₁⁻[(G k).indicator F | ℱ n] ω ≤
        (rung5ExactMajorant (downwardGap c lLo) r n s ω : EReal).exp :=
    ae_all_iff.mpr hstep_k
  filter_upwards [hsup_ce, hall_k] with ω hsupω hkω
  rw [anchoredCondMGF_def]
  change P₁⁻[F | ℱ n] ω ≤ _
  rw [hsupω]
  exact ciSup_le hkω

/-- **Rung 5 exact chord majorant** (`cor:rung5`, `eq:maj-rung5`): under `IsBoundedLogHyp` and
`IsDriftCertificate`, `rung5ExactMajorant (downwardGap c lLo) (boundedRange lLo lHi)` is a valid
`IsMajorant` on `[0, ∞)`. -/
theorem isMajorant_rung5Exact {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁)
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) :
    IsMajorant E c ⊤ (rung5ExactMajorant (downwardGap c lLo) (boundedRange lLo lHi)) ℱ P₁ := by
  obtain ⟨hlo_m, hhi_m, _, _⟩ := isBoundedLogHyp_iff.mp hbdd
  exact isMajorant_rung5Exact_of_le hbdd hE hc (fun n ↦ (hhi_m n).sub (hlo_m n))
    fun _ _ ↦ le_rfl

/-- **Pointwise domination `ψ_n^{exact} ≤ ψ_n^{quad}`** (`cor:rung5`, `app:rung5`): for `0 < r_n`,
`d_n ≤ r_n` (`y_n ≤ 1`), and `0 ≤ s`, `rung5ExactMajorant d r n s ω ≤ rung5QuadMajorant r n s ω`. -/
theorem rung5ExactMajorant_le_rung5QuadMajorant {d r : ℕ → Ω → ℝ} {n : ℕ} {s : ℝ} {ω : Ω}
    (hr : 0 < r n ω) (hd_le : d n ω ≤ r n ω) (hs : 0 ≤ s) :
    rung5ExactMajorant d r n s ω ≤ rung5QuadMajorant r n s ω := by
  rw [rung5ExactMajorant_def, rung5QuadMajorant_def]
  refine ENNReal.ofReal_le_ofReal ?_
  set y : ℝ := d n ω / r n ω
  set u : ℝ := s * r n ω
  have hu_nn : 0 ≤ u := mul_nonneg hs hr.le
  have hy_le1 : y ≤ 1 := (div_le_one hr).mpr hd_le
  have hsd_eq : s * d n ω = y * u := by
    dsimp [y, u]; field_simp [hr.ne']
  have hr2s2 : r n ω ^ 2 * s ^ 2 / 8 = u ^ 2 / 8 := by dsimp [u]; ring
  have hneg : -s * r n ω = -u := by dsimp [u]; ring
  rw [hsd_eq, hr2s2, hneg]
  rcases le_or_gt y 0 with hy0 | hy_pos
  · have hq_ge1 : 1 ≤ y * Real.exp (-u) + (1 - y) := by
      have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hlog_le : Real.log (y * Real.exp (-u) + (1 - y)) ≤ -y * u := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < y * Real.exp (-u) + (1 - y))
      have h2 := Real.add_one_le_exp (-u)
      nlinarith
    have hsq_nn : 0 ≤ u ^ 2 / 8 := by positivity
    linarith
  · have hy_Icc : y ∈ Icc (0 : ℝ) 1 := ⟨hy_pos.le, hy_le1⟩
    let μ : Measure Bool := bernoulliMeasure true false ⟨y, hy_Icc⟩
    let D : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hD_bdd : ∀ b : Bool, |D b| ≤ 1 := fun b ↦ by cases b <;> simp [D]
    have hD_int : Integrable D μ :=
      Integrable.of_bound (measurable_of_countable D).aestronglyMeasurable 1
        (ae_of_all _ hD_bdd)
    have hexp_int : Integrable (fun b ↦ Real.exp (-u * D b)) μ :=
      Integrable.of_bound
        (measurable_of_countable (fun b ↦ Real.exp (-u * D b))).aestronglyMeasurable
        (Real.exp u) (ae_of_all _ fun b ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
          cases b <;> simp [D] <;> linarith)
    have hhoeff := condExp_exp_mul_le_exp_condExp_add_sq_of_mem_Icc (P := μ) (m := ⊥) bot_le
      (A := fun _ ↦ (0 : ℝ)) (B := fun _ ↦ (1 : ℝ)) (D := D) (R := 1)
      measurable_const measurable_const hD_int
      (ae_of_all _ fun b ↦ by cases b <;> simp [D]) (ae_of_all _ fun _ ↦ by norm_num)
      (r := -u) hexp_int
    rw [condExp_bot D] at hhoeff
    have hint_le := integral_mono_ae integrable_condExp
      (integrable_const (Real.exp (-u * (∫ b, D b ∂μ) + (-u) ^ 2 * (1 - 0) ^ 2 / 8))) hhoeff
    rw [integral_condExp bot_le] at hint_le
    have hμ_true : μ {true} = ENNReal.ofReal y := by
      simp [μ, ENNReal.coe_nnreal_eq]
    have hμ_false : μ {false} = ENNReal.ofReal (1 - y) := by
      simp [μ, ENNReal.coe_nnreal_eq]
    have hD_mean : ∫ b, D b ∂μ = y := by
      rw [integral_fintype hD_int]
      simp [D, measureReal_def, hμ_true, ENNReal.toReal_ofReal hy_Icc.1]
    have hexp_mean : ∫ b, Real.exp (-u * D b) ∂μ = y * Real.exp (-u) + (1 - y) := by
      rw [integral_fintype hexp_int]
      simp [D, measureReal_def, hμ_true, hμ_false,
        ENNReal.toReal_ofReal hy_Icc.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hy_Icc.2)]
    rw [hD_mean, integral_const, probReal_univ, smul_eq_mul, one_mul, hexp_mean] at hint_le
    have hlog := Real.log_le_log (by positivity : 0 < y * Real.exp (-u) + (1 - y)) hint_le
    rw [Real.log_exp] at hlog
    linarith [show -u * y + (-u) ^ 2 * 1 ^ 2 / 8 = -y * u + u ^ 2 / 8 by ring]

end Majorants

end Papers.arxiv_2609_27766
