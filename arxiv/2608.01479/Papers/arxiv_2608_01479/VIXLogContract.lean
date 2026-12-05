module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.BrownianMotion.Geometric.Basic
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Log-Contract Identity, VIX Settlement, Coupled Variance, and Non-Vacuity

Formalizes the log-contract valuation equivalence, `(Z_T, Y_T)` VIX settlement representation,
conditional expectation of coupled variance, and a Wiener-space joint witness for
`arXiv:2608.01479v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Correlated Brownian drivers reuse `ProbabilityTheory.correlatedBMCoord` and
`IsFilteredCorrelatedBrownian` from `PaperLib.Probability.BrownianMotion.Planar.Correlated`.

## Main declarations

* `Papers.arxiv_2608_01479.ito_log_SPX`, `Papers.arxiv_2608_01479.log_SPX_div_eq_ae`,
  `Papers.arxiv_2608_01479.log_contract_identity`
* `Papers.arxiv_2608_01479.condExp_forwardAvgVariance_eq_logSPX_ae`,
  `Papers.arxiv_2608_01479.vixFromVariance_eq_vixFromLogSPX_ae`,
  `Papers.arxiv_2608_01479.condExp_forwardAvgVariance_eq_joint_var`,
  `Papers.arxiv_2608_01479.vix_sq_settlement_joint_var`
* `Papers.arxiv_2608_01479.condExp_coupledVariance_eq`,
  `Papers.arxiv_2608_01479.ex_isJointSPXVIXFramework_constVol`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`):
  Section 1.1 (`sec:def_spxvix`, lines 189–231): `ito_log_SPX`, `log_contract_identity`,
  `vixFromVariance_eq_vixFromLogSPX_ae`, `vix_sq_settlement_joint_var`.
  Section 2.2 (`sec:coupling`, lines 276–280): `condExp_coupledVariance_eq`.

## Formalization Notes

None in Section 1.1 or Section 2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2608_01479

/-! ### 1. Itô Log-SPX Dynamics and Log-Contract Identity -/

section LogContract

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (f : ℝ≥0 → ℝ) {a b : ℝ≥0}
    (hab : a ≤ b) :
    (∫ s in Ioc a b, f s ∂nnvolume) = ∫ u in (a : ℝ)..(b : ℝ), f u.toNNReal := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ a.coe_nonneg.trans hx.1.le
  have hpre : NNReal.toReal ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by ext s; simp
  calc (∫ s in Ioc a b, f s ∂nnvolume)
      = ∫ s in NNReal.toReal ⁻¹' Ioc (a : ℝ) (b : ℝ), f s.toReal.toNNReal ∂nnvolume := by
          rw [hpre]; simp only [Real.toNNReal_coe]
    _ = ∫ u in Ioc (a : ℝ) (b : ℝ), f u.toNNReal ∂(Measure.map NNReal.toReal nnvolume) :=
          (NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
            (fun u : ℝ ↦ f u.toNNReal) (Ioc (a : ℝ) (b : ℝ))).symm
    _ = ∫ u in Ioc (a : ℝ) (b : ℝ), f u.toNNReal ∂volume := by
          rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr hsub]

/-- **Log-SPX Itô dynamics**: if `S` is a positive continuous Itô process solving
`dS_t = \sigma_t S_t dW_t` with strongly predictable `\sigma`, then `\log S` solves
`d(\log S_t) = -\frac{1}{2}\sigma_t^2\,dt + \sigma_t\,dW_t`. -/
theorem ito_log_SPX {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ_pred : IsStronglyPredictable ℱ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ Real.log (S t ω))
      (fun t ω ↦ -(1 / 2 : ℝ) * (σ t ω) ^ 2) σ := by
  have hcomp := hS.comp_contDiffOn isOpen_Ioi
    (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx) Real.measurable_log hS_pos
  have hW := hS.isFilteredPreBrownian
  have hd2 : ∀ x : ℝ, deriv (deriv Real.log) x = -(x ^ 2)⁻¹ := fun x ↦ by
    rw [Real.deriv_log', show (Inv.inv : ℝ → ℝ) = fun y ↦ y⁻¹ from rfl, deriv_inv']
  have hpt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (deriv Real.log (S t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω +
        (1 / 2 : ℝ) * deriv (deriv Real.log) (S t ω) * (σ t ω * S t ω) ^ 2 =
          -(1 / 2 : ℝ) * (σ t ω) ^ 2) ∧
      deriv Real.log (S t ω) * (σ t ω * S t ω) = σ t ω := by
    filter_upwards [hS_pos] with ω hpos t
    have hne : S t ω ≠ 0 := (hpos t).ne'
    exact ⟨by simp only [Pi.zero_apply, mul_zero, zero_add, hd2]; field_simp [hne],
      by rw [Real.deriv_log]; field_simp [hne]⟩
  have hloc := hW.localItoIntegral_congr_indist hS.ae_continuous_W
    hcomp.locallyBrownianIntegrable_diff hσ_pred fun _ ↦
      hpt.mono fun _ hω ↦ Eventually.of_forall fun s ↦ (hω s).2
  refine ⟨hW, hS.ae_continuous_W, hcomp.isStronglyPredictable_X, hcomp.ae_continuous_X,
    (hσ_pred.pow 2).const_mul (-(1 / 2 : ℝ)), ?_,
    hcomp.locallyBrownianIntegrable_diff.congr hσ_pred
      (hpt.mono fun _ hω _ ↦ Eventually.of_forall fun s ↦ (hω s).2), ?_⟩
  · filter_upwards [hcomp.ae_integrableOn_drift, hpt] with ω hi hω T
    exact (hi T).congr_fun (fun s _ ↦ (hω s).1) measurableSet_Ioc
  · filter_upwards [hcomp.eq_indist, hpt, hloc] with ω heq_c hω hl t
    have ht := heq_c t
    rwa [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (hω s).1, hl t] at ht

/-- **Log-SPX Itô dynamics (everywhere-positive price)**: when `S_t(\omega) > 0` everywhere,
strong predictability of `\sigma` follows from that of `\sigma S`. -/
theorem ito_log_SPX_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ t : ℝ≥0, ∀ ω : Ω, 0 < S t ω) :
    IsItoProcess ℱ W P (fun t ω ↦ Real.log (S t ω))
      (fun t ω ↦ -(1 / 2 : ℝ) * (σ t ω) ^ 2) σ := by
  have hmul : IsStronglyPredictable ℱ (fun t ω ↦ (σ t ω * S t ω) * (S t ω)⁻¹) :=
    hS.locallyBrownianIntegrable_diff.isStronglyPredictable.mul
      hS.isStronglyPredictable_X.measurable.inv.stronglyMeasurable
  rw [show (fun t ω ↦ (σ t ω * S t ω) * (S t ω)⁻¹) = σ by
    ext t ω; rw [mul_assoc, mul_inv_cancel₀ (hS_pos t ω).ne', mul_one]] at hmul
  exact ito_log_SPX hS (.of_forall fun ω t ↦ hS_pos t ω) hmul

/-- For `t_0 \le T` and `BrownianIntegrable \mathcal{F} P \sigma`, `\int_{t_0}^T \sigma_u^2\,du`
is `P`-integrable. -/
theorem integrable_intervalIntegral_sq_of_brownianIntegrable {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {σ : ℝ≥0 → Ω → ℝ} (hσ : BrownianIntegrable ℱ P σ) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) :
    Integrable (fun ω ↦ ∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2) P := by
  have hsq : Integrable (fun p : ℝ≥0 × Ω ↦ (σ p.1 p.2) ^ 2)
      ((nnvolume.restrict (Ioc t₀ T)).prod P) :=
    (by simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using
      (hσ.memLp T).integrable_sq :
      Integrable (fun x : ℝ≥0 × Ω ↦ Function.uncurry σ x ^ 2)
        ((nnvolume.restrict (Ioc 0 T)).prod P)).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_left zero_le) le_rfl) le_rfl)
  have : IsFiniteMeasure (nnvolume.restrict (Ioc t₀ T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  exact hsq.integral_prod_right.congr
    (.of_forall fun ω ↦ integral_Ioc_nnvolume_eq_intervalIntegral (fun s ↦ (σ s ω) ^ 2) ht₀T)

/-- **Pathwise log-SPX decomposition**: under `BrownianIntegrable \mathcal{F} P
\sigma` and `t_0 \le T`, `\log(S_T / S_{t_0})` equals `-\frac{1}{2}\int_{t_0}^T \sigma_u^2\,du
+ (\int_0^T \sigma_u\,dW_u - \int_0^{t_0} \sigma_u\,dW_u)` `P`-a.s. -/
theorem log_SPX_div_eq_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) :
    (fun ω ↦ Real.log (S T ω / S t₀ ω)) =ᵐ[P]
      fun ω ↦ -(1 / 2 : ℝ) * (∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2) +
        (hS.isFilteredPreBrownian.itoIntegral σ T ω -
          hS.isFilteredPreBrownian.itoIntegral σ t₀ ω) := by
  have hlog := ito_log_SPX hS hS_pos hσ.isStronglyPredictable
  have hW := hS.isFilteredPreBrownian
  filter_upwards [hS_pos, hlog.eq_indist,
    hW.localItoIntegral_eq_itoIntegral_indist hS.ae_continuous_W hσ,
    hlog.ae_integrableOn_drift] with ω hpos heq hito hi
  have hT := heq T; have ht₀ := heq t₀; rw [hito T] at hT; rw [hito t₀] at ht₀
  have hsplit : (∫ s in Ioc 0 T, -(1 / 2 : ℝ) * (σ s ω) ^ 2 ∂nnvolume) -
      ∫ s in Ioc 0 t₀, -(1 / 2 : ℝ) * (σ s ω) ^ 2 ∂nnvolume =
      -(1 / 2 : ℝ) * ∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2 := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le ht₀T,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hi T).mono_set (Ioc_subset_Ioc_right ht₀T))
        ((hi T).mono_set (Ioc_subset_Ioc_left zero_le)),
      add_sub_cancel_left, integral_const_mul,
      integral_Ioc_nnvolume_eq_intervalIntegral (fun s ↦ (σ s ω) ^ 2) ht₀T]
  rw [Real.log_div (hpos T).ne' (hpos t₀).ne', hT, ht₀]; linarith

/-- Under `BrownianIntegrable`, `\log(S_T / S_{t_0})` is `P`-integrable for `t_0 \le T`. -/
theorem integrable_log_SPX_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) :
    Integrable (fun ω ↦ Real.log (S T ω / S t₀ ω)) P := by
  have hW := hS.isFilteredPreBrownian; have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM := hW.martingale_itoIntegral hS.ae_continuous_W hσ
  exact (((integrable_intervalIntegral_sq_of_brownianIntegrable hσ ht₀T).const_mul
    (-(1 / 2 : ℝ))).add ((hM.integrable T).sub (hM.integrable t₀))).congr
    (log_SPX_div_eq_ae hS hS_pos hσ ht₀T).symm

/-- **SPX log-contract identity** (`eq:log_contract`): for `t_0 \le T` and
`BrownianIntegrable \mathcal{F} P \sigma`, `\mathbb{E}[\log(S_T / S_{t_0}) \mid \mathcal{F}_{t_0}]
= -\frac{1}{2} \mathbb{E}[\int_{t_0}^T \sigma_u^2\,du \mid \mathcal{F}_{t_0}]` `P`-a.s. -/
theorem log_contract_identity {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) :
    P[fun ω ↦ Real.log (S T ω / S t₀ ω) | ℱ t₀] =ᵐ[P]
      fun ω ↦ -(1 / 2 : ℝ) *
        P[fun ω' ↦ ∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω') ^ 2 | ℱ t₀] ω := by
  have hW := hS.isFilteredPreBrownian
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hM := hW.martingale_itoIntegral hS.ae_continuous_W hσ
  have hm_int : Integrable (fun ω ↦ hW.itoIntegral σ T ω - hW.itoIntegral σ t₀ ω) P :=
    (hM.integrable T).sub (hM.integrable t₀)
  have hmart_sub : P[fun ω ↦ hW.itoIntegral σ T ω - hW.itoIntegral σ t₀ ω | ℱ t₀] =ᵐ[P] 0 := by
    have hself := condExp_of_stronglyMeasurable (ℱ.le t₀) (hM.stronglyAdapted t₀) (hM.integrable t₀)
    filter_upwards [condExp_sub (m := ℱ t₀) (hM.integrable T) (hM.integrable t₀),
      hM.condExp_ae_eq ht₀T] with ω hs hmt
    have hs' : P[fun ω ↦ hW.itoIntegral σ T ω - hW.itoIntegral σ t₀ ω | ℱ t₀] ω =
        P[hW.itoIntegral σ T | ℱ t₀] ω - P[hW.itoIntegral σ t₀ | ℱ t₀] ω := hs
    rw [hs', hself, hmt, sub_self, Pi.zero_apply]
  filter_upwards [condExp_congr_ae (m := ℱ t₀) (log_SPX_div_eq_ae hS hS_pos hσ ht₀T),
    condExp_add (m := ℱ t₀)
      ((integrable_intervalIntegral_sq_of_brownianIntegrable hσ ht₀T).const_mul (-(1 / 2 : ℝ)))
      hm_int,
    condExp_smul (μ := P) (-(1 / 2 : ℝ))
      (fun ω ↦ ∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2) (ℱ t₀),
    hmart_sub] with ω hc ha hsm hm0
  have ha' : P[fun ω ↦ -(1 / 2 : ℝ) * (∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2) +
      (hW.itoIntegral σ T ω - hW.itoIntegral σ t₀ ω) | ℱ t₀] ω =
      P[fun ω ↦ -(1 / 2 : ℝ) * ∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2 | ℱ t₀] ω +
      P[fun ω ↦ hW.itoIntegral σ T ω - hW.itoIntegral σ t₀ ω | ℱ t₀] ω := ha
  have hsm' : P[fun ω ↦ -(1 / 2 : ℝ) * ∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2 |
      ℱ t₀] ω = -(1 / 2 : ℝ) * P[fun ω ↦ ∫ u in (t₀ : ℝ)..(T : ℝ), (σ u.toNNReal ω) ^ 2 |
        ℱ t₀] ω := hsm
  rw [hc, ha', hm0, Pi.zero_apply, add_zero]; exact hsm'

end LogContract

/-! ### 2. VIX Formulas and Joint Settlement -/

section VIXSettlement

private lemma le_add_toNNReal {Θ : ℝ} (hΘ : 0 ≤ Θ) (t : ℝ≥0) : t ≤ ((t : ℝ) + Θ).toNNReal := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (add_nonneg t.coe_nonneg hΘ)]; linarith

private lemma coe_add_toNNReal {Θ : ℝ} (hΘ : 0 ≤ Θ) (t : ℝ≥0) :
    (((t : ℝ) + Θ).toNNReal : ℝ) = (t : ℝ) + Θ :=
  Real.coe_toNNReal _ (add_nonneg t.coe_nonneg hΘ)

/-- `\mathbb{E}[\bar{v}_t \mid \mathcal{F}_t] = -(2/\Theta)\mathbb{E}[\log(S_{t+\Theta}/S_t)
\mid \mathcal{F}_t]` `P`-a.s. -/
theorem condExp_forwardAvgVariance_eq_logSPX_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {Θ : ℝ} (hΘ : 0 < Θ) (t : ℝ≥0) :
    P[forwardAvgVariance Θ (fun u ω ↦ σ u ω ^ 2) t | ℱ t] =ᵐ[P]
      fun ω ↦ -(2 / Θ) *
        P[fun ω' ↦ Real.log (S ((t : ℝ) + Θ).toNNReal ω' / S t ω') | ℱ t] ω := by
  have : IsProbabilityMeasure P := (hS.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hfwd : P[forwardAvgVariance Θ (fun u ω ↦ σ u ω ^ 2) t | ℱ t] =
      P[fun ω ↦ Θ⁻¹ * ∫ u in (t : ℝ)..((t : ℝ) + Θ), (σ u.toNNReal ω) ^ 2 | ℱ t] := by
    congr 1; ext ω; simp [forwardAvgVariance_apply]
  filter_upwards [log_contract_identity hS hS_pos hσ (le_add_toNNReal hΘ.le t),
    condExp_smul (μ := P) Θ⁻¹ (fun ω ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), (σ u.toNNReal ω) ^ 2)
      (ℱ t)] with ω hl hs
  have hs' : P[fun ω ↦ Θ⁻¹ * ∫ u in (t : ℝ)..((t : ℝ) + Θ), (σ u.toNNReal ω) ^ 2 | ℱ t] ω =
      Θ⁻¹ * P[fun ω ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), (σ u.toNNReal ω) ^ 2 | ℱ t] ω := hs
  rw [coe_add_toNNReal hΘ.le t] at hl
  rw [hfwd, hs', show Θ⁻¹ *
      P[fun ω' ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), (σ u.toNNReal ω') ^ 2 | ℱ t] ω =
      -(2 / Θ) * (-(1 / 2 : ℝ) *
        P[fun ω' ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), (σ u.toNNReal ω') ^ 2 | ℱ t] ω) by
    field_simp [hΘ.ne'], ← hl]

/-- **Equivalence of VIX definitions** (`def:VIX`): `vixFromVariance` equals `vixFromLogSPX` a.s. -/
theorem vixFromVariance_eq_vixFromLogSPX_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {Θ : ℝ} (hΘ : 0 < Θ) (t : ℝ≥0) :
    vixFromVariance ℱ P Θ (fun u ω ↦ σ u ω ^ 2) t =ᵐ[P] vixFromLogSPX ℱ P Θ S t :=
  (condExp_forwardAvgVariance_eq_logSPX_ae hS hS_pos hσ hΘ t).mono fun _ hω ↦ by
    simp only [vixFromVariance_apply, vixFromLogSPX_apply, hω]

/-- Integrability of `\log S_{T + \Theta}` given `\log S_T \in L^1(P)`. -/
theorem integrable_log_SPX_horizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {Θ : ℝ} (hΘ : 0 < Θ) {T : ℝ≥0}
    (hZ_int : Integrable (fun ω ↦ Real.log (S T ω)) P) :
    Integrable (fun ω ↦ Real.log (S ((T : ℝ) + Θ).toNNReal ω)) P :=
  ((integrable_log_SPX_div hS hS_pos hσ (le_add_toNNReal hΘ.le T)).add hZ_int).congr
    (hS_pos.mono fun _ hpos ↦ by
      simp [Real.log_div (hpos ((T : ℝ) + Θ).toNNReal).ne' (hpos T).ne'])

/-- Forward average variance in terms of `(Z_T, Y_T)`. -/
theorem condExp_forwardAvgVariance_eq_joint_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {Θ : ℝ} (hΘ : 0 < Θ) {T : ℝ≥0}
    (hZ_int : Integrable (fun ω ↦ Real.log (S T ω)) P) :
    P[forwardAvgVariance Θ (fun u ω ↦ σ u ω ^ 2) T | ℱ T] =ᵐ[P]
      fun ω ↦ -(2 / Θ) *
        (P[fun ω' ↦ Real.log (S ((T : ℝ) + Θ).toNNReal ω') | ℱ T] ω - Real.log (S T ω)) := by
  have : IsProbabilityMeasure P := (hS.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  let T' : ℝ≥0 := ((T : ℝ) + Θ).toNNReal
  have hself : P[fun ω ↦ Real.log (S T ω) | ℱ T] = fun ω ↦ Real.log (S T ω) :=
    condExp_of_stronglyMeasurable (ℱ.le T)
      (Real.measurable_log.comp (hS.stronglyAdapted_X T).measurable).stronglyMeasurable hZ_int
  filter_upwards [condExp_forwardAvgVariance_eq_logSPX_ae hS hS_pos hσ hΘ T,
    condExp_congr_ae (m := ℱ T) (hS_pos.mono fun _ hpos ↦ Real.log_div (hpos T').ne' (hpos T).ne'),
    condExp_sub (m := ℱ T) (integrable_log_SPX_horizon hS hS_pos hσ hΘ hZ_int) hZ_int] with
    ω hfwd hc hs
  have hs' : P[fun ω ↦ Real.log (S T' ω) - Real.log (S T ω) | ℱ T] ω =
      P[fun ω ↦ Real.log (S T' ω) | ℱ T] ω - P[fun ω ↦ Real.log (S T ω) | ℱ T] ω := hs
  rw [hfwd, hc, hs', hself]

/-- **VIX squared settlement**: if `X_T^2 = \mathbb{E}[\bar{v}_T \mid \mathcal{F}_T]`
a.s., then `X_T^2 = -(2/\Theta)(Y_T - Z_T)` `P`-a.s. -/
theorem vix_sq_settlement_joint_var {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {S X σ : ℝ≥0 → Ω → ℝ}
    (hS : IsItoProcess ℱ W P S 0 (fun t ω ↦ σ t ω * S t ω))
    (hS_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < S t ω) (hσ : BrownianIntegrable ℱ P σ)
    {Θ : ℝ} (hΘ : 0 < Θ) {T : ℝ≥0}
    (hZ_int : Integrable (fun ω ↦ Real.log (S T ω)) P)
    (hX : (fun ω ↦ X T ω ^ 2) =ᵐ[P]
      P[forwardAvgVariance Θ (fun u ω' ↦ σ u ω' ^ 2) T | ℱ T]) :
    (fun ω ↦ X T ω ^ 2) =ᵐ[P]
      fun ω ↦ -(2 / Θ) *
        (P[fun ω' ↦ Real.log (S ((T : ℝ) + Θ).toNNReal ω') | ℱ T] ω - Real.log (S T ω)) :=
  hX.trans (condExp_forwardAvgVariance_eq_joint_var hS hS_pos hσ hΘ hZ_int)

/-- Equivalence of `vixFromVariance` and `vixFromLogSPX` within `IsJointSPXVIXFramework`. -/
theorem IsJointSPXVIXFramework.vixFromVariance_eq_vixFromLogSPX_ae {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {t₀ : ℝ≥0} {Θ : ℝ} {S X σ : ℝ≥0 → Ω → ℝ} {cSPX pSPX cVIX pVIX fVIX : ℝ≥0 → ℝ → ℝ}
    (hF : IsJointSPXVIXFramework ℱ W P t₀ Θ S X σ cSPX pSPX cVIX pVIX fVIX)
    (hσ : BrownianIntegrable ℱ P σ) (t : ℝ≥0) :
    vixFromVariance ℱ P Θ (fun u ω ↦ σ u ω ^ 2) t =ᵐ[P] vixFromLogSPX ℱ P Θ S t :=
  (isJointSPXVIXFramework_iff.mp hF) |> fun h ↦
    Papers.arxiv_2608_01479.vixFromVariance_eq_vixFromLogSPX_ae h.2.1 h.2.2.1 hσ h.1 t

/-- Joint `(Z_T, Y_T)` settlement identity within `IsJointSPXVIXFramework`. -/
theorem IsJointSPXVIXFramework.vix_sq_settlement_joint_var {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {t₀ : ℝ≥0} {Θ : ℝ} {S X σ : ℝ≥0 → Ω → ℝ} {cSPX pSPX cVIX pVIX fVIX : ℝ≥0 → ℝ → ℝ}
    (hF : IsJointSPXVIXFramework ℱ W P t₀ Θ S X σ cSPX pSPX cVIX pVIX fVIX)
    (hσ : BrownianIntegrable ℱ P σ) {T : ℝ≥0} (hT : t₀ ≤ T)
    (hZ_int : Integrable (fun ω ↦ Real.log (S T ω)) P) :
    (fun ω ↦ X T ω ^ 2) =ᵐ[P]
      fun ω ↦ -(2 / Θ) *
        (P[fun ω' ↦ Real.log (S ((T : ℝ) + Θ).toNNReal ω') | ℱ T] ω - Real.log (S T ω)) :=
  (isJointSPXVIXFramework_iff.mp hF) |> fun h ↦
    Papers.arxiv_2608_01479.vix_sq_settlement_joint_var h.2.1 h.2.2.1 hσ h.1 hZ_int
      (h.2.2.2.2.1 T hT)

end VIXSettlement

/-! ### 3. Conditional Expectation of Coupled Variance -/

section CoupledVariance

/-- Compatibility of `\sigma(X_t)` with `\mathcal{F}_t` when `X` is strongly adapted. -/
theorem comap_vix_le_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted ℱ X) (t : ℝ≥0) :
    MeasurableSpace.comap (X t) inferInstance ≤ ℱ t := (hX t).measurable.comap_le

/-- **Conditional expectation of coupled variance**: if `v_t = \psi_t(X_t)` with
`\psi_t`, `X_t` measurable and `v_t \in L^1(P)`, then `\mathbb{E}[v_t \mid X_t] = v_t`. -/
theorem condExp_coupledVariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X v : ℝ≥0 → Ω → ℝ} {ψ : ℝ → ℝ → ℝ} {t : ℝ≥0}
    (hX_meas : Measurable (X t)) (hv : ∀ ω, v t ω = ψ (t : ℝ) (X t ω))
    (hψ : Measurable (ψ (t : ℝ))) (hv_int : Integrable (v t) P) :
    P[v t | MeasurableSpace.comap (X t) inferInstance] = v t :=
  condExp_of_stronglyMeasurable hX_meas.comap_le ((funext hv).symm ▸
    (hψ.comp (comap_measurable (X t))).stronglyMeasurable) hv_int

/-- Almost-everywhere form of `\mathbb{E}[v_t \mid X_t] = v_t`. -/
theorem condExp_coupledVariance_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X v : ℝ≥0 → Ω → ℝ} {ψ : ℝ → ℝ → ℝ} {t : ℝ≥0}
    (hX_meas : Measurable (X t)) (hv : ∀ ω, v t ω = ψ (t : ℝ) (X t ω))
    (hψ : Measurable (ψ (t : ℝ))) (hv_int : Integrable (v t) P) :
    P[v t | MeasurableSpace.comap (X t) inferInstance] =ᵐ[P] v t :=
  EventuallyEq.of_eq (condExp_coupledVariance_eq hX_meas hv hψ hv_int)

/-- Filtration form of `\mathbb{E}[v_t \mid \mathcal{F}_t] = v_t` for `v_t = \psi_t(X_t)`. -/
theorem condExp_coupledVariance_filtration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {X v : ℝ≥0 → Ω → ℝ}
    {ψ : ℝ → ℝ → ℝ} {t : ℝ≥0} (hX : StronglyAdapted ℱ X)
    (hv : ∀ ω, v t ω = ψ (t : ℝ) (X t ω)) (hψ : Measurable (ψ (t : ℝ)))
    (hv_int : Integrable (v t) P) :
    P[v t | ℱ t] = v t :=
  condExp_of_stronglyMeasurable (ℱ.le t) ((funext hv).symm ▸
    (hψ.comp (hX t).measurable).stronglyMeasurable) hv_int

end CoupledVariance

/-! ### 4. Non-Vacuity Witness on Canonical Wiener Space -/

section NonVacuityWitness

private lemma isItoProcess_gbm_zero_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (S₀ σ₀ : ℝ) :
    IsItoProcess ℱ W P (geometricBrownianMotion S₀ 0 σ₀ W) 0
      (fun t ω ↦ σ₀ * geometricBrownianMotion S₀ 0 σ₀ W t ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ (0 - σ₀ ^ 2 / 2) * (t : ℝ) + σ₀ * W t ω
  have hY_ito : IsItoProcess ℱ W P Y (fun _ _ ↦ -(σ₀ ^ 2 / 2)) (fun _ _ ↦ σ₀) := by
    refine ⟨hW, hcW, (((NNReal.continuous_coe.measurable.const_mul (0 - σ₀ ^ 2 / 2)).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable).add (hWp.const_mul σ₀),
      hcW.mono fun _ hc ↦
        (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hc),
      stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_const
        (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top),
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hW.eval_zero_ae_eq_zero,
      hW.localItoIntegral_const_indist hcW (ξ := fun _ ↦ σ₀) stronglyMeasurable_const] with
      ω hW0 hl t
    rw [show Y 0 ω = 0 by simp [Y, hW0], zero_add, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, hl t, hW0, sub_zero]
    simp only [Y]; ring
  let F : ℝ → ℝ := fun y ↦ S₀ * Real.exp y
  have hcomp := hY_ito.comp_contDiff (F := F) (contDiff_const.mul Real.contDiff_exp)
  have hd1 : deriv F = F := funext fun y ↦ by
    change deriv (fun z ↦ S₀ * Real.exp z) y = S₀ * Real.exp y
    rw [deriv_const_mul _ Real.differentiableAt_exp, Real.deriv_exp]
  rwa [show (fun t ω ↦ F (Y t ω)) = geometricBrownianMotion S₀ 0 σ₀ W by
      ext t ω; simp [F, Y, geometricBrownianMotion_def],
    show (fun t ω ↦ deriv F (Y t ω) * (-(σ₀ ^ 2 / 2)) +
      (1 / 2 : ℝ) * deriv (deriv F) (Y t ω) * (σ₀ : ℝ) ^ 2) = 0 by
      ext t ω; rw [hd1, hd1]; simp only [Pi.zero_apply]; ring,
    show (fun t ω ↦ deriv F (Y t ω) * (σ₀ : ℝ)) =
      fun t ω ↦ σ₀ * geometricBrownianMotion S₀ 0 σ₀ W t ω by
      ext t ω; rw [hd1]; simp [F, Y, geometricBrownianMotion_def, mul_comm]] at hcomp

/-- **Non-vacuity witness on canonical Wiener space**: `(S_t, \sigma_0)` on `stdWienerInfinitePi`
realizes `IsJointSPXVIXFramework` with `Nontrivial Ω` and `BrownianIntegrable`. -/
theorem ex_isJointSPXVIXFramework_constVol (σ₀ S₀ Θ : ℝ) (hσ₀ : 0 < σ₀) (hS₀ : 0 < S₀)
    (hΘ : 0 < Θ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (S X σ : ℝ≥0 → Ω → ℝ)
      (cSPX pSPX cVIX pVIX fVIX : ℝ≥0 → ℝ → ℝ),
      Nontrivial Ω ∧
        IsJointSPXVIXFramework ℱ W P 0 Θ S X σ cSPX pSPX cVIX pVIX fVIX ∧
        BrownianIntegrable ℱ P σ ∧
        (∀ T K, cVIX T K = callPayoff K σ₀ ∧ pVIX T K = max (K - σ₀) 0 ∧ fVIX T K = σ₀ - K) := by
  have hm t := (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let S := geometricBrownianMotion S₀ 0 σ₀ gluedWienerProcess
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, S, (fun _ _ ↦ σ₀), (fun _ _ ↦ σ₀),
    (fun T K ↦ ∫ ω, callPayoff K (S T ω) ∂stdWienerInfinitePi),
    (fun T K ↦ ∫ ω, max (K - S T ω) 0 ∂stdWienerInfinitePi),
    (fun _ K ↦ callPayoff K σ₀), (fun _ K ↦ max (K - σ₀) 0), (fun _ K ↦ σ₀ - K),
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩, ?_,
    (brownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr
      ⟨stronglyMeasurable_const, memLp_const σ₀⟩, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  rw [isJointSPXVIXFramework_iff]
  refine ⟨hΘ, isItoProcess_gbm_zero_drift
      (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm)
      (.of_forall continuous_gluedWienerProcess)
      ((Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
        continuous_gluedWienerProcess) S₀ σ₀,
    .of_forall fun ω t ↦ geometricBrownianMotion_pos hS₀ 0 σ₀ _ t ω,
    .of_forall fun _ _ ↦ hσ₀.le, fun t _ ↦ ?_, fun T _ K _ ↦ ⟨rfl, rfl, ?_, ?_, ?_⟩⟩
  · rw [show forwardAvgVariance Θ (fun _ _ ↦ σ₀ ^ 2) t = fun _ ↦ σ₀ ^ 2 by
        ext ω; simp only [forwardAvgVariance_apply, intervalIntegral.integral_const,
          add_sub_cancel_left, smul_eq_mul]; field_simp [hΘ.ne'],
      condExp_const (ℱ.le t)]
  all_goals simp

end NonVacuityWitness

end Papers.arxiv_2608_01479

end
