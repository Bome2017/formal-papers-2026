module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Diadie Ba, "Bias-Corrected
   Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the Discrete
   Bivariate Case: Theory and an Application to Motor Insurance", arXiv:2610.02558,
   https://arxiv.org/abs/2610.02558. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02558.Defs
public import Papers.arxiv_2610_02558.Bias
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.Asymptotic.ContingencyWilks
public import PaperLib.Statistics.Asymptotic.SalicruTest

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independence Characterization, Positive Mutual-Information Bias, and Wilks' Theorem

This module formalizes Sections 4.3–4.4 of Amadou Diadié Bâ
(*Bias-Corrected Estimators for Joint Entropy, Conditional Entropy, and Mutual Information in the
Discrete Bivariate Case: Theory and an Application to Motor Insurance*, `arXiv:2610.02558`):

1. **Independence and finite-sample positive bias of mutual information (§4.3)**:
   `bivarMutualInfo_eq_zero_iff_indep` bridges vanishing bivariate mutual information to
   `ProbabilityTheory.IndepFun`; `plugInMutualInfo_eq_zero_iff` characterizes exceptional
   finite-sample vanishing; and `exists_bound_integral_plugInMutualInfo_sub_of_indep`,
   `isLittleO_integral_plugInMutualInfo_of_indep`, `exists_bound_integral_corrMutualInfo_of_indep`,
   `isLittleO_integral_corrMutualInfo_of_indep`, `leadingBias_mutualInfo_pos`, and
   `eventually_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo` establish the positive
   leading bias under independence and improved centering of `corrMutualInfo`.
2. **Wilks' theorem and decision equivalence (§4.4, `\eqref{eq:wilks}`)**: `wilksStat` and
   `corrWilksStat`, χ²-limit theorems (`tendstoInDistribution_wilksStat_chiSquared`,
   `tendstoInDistribution_wilksStat_comp_symm_chiSquared`,
   `tendstoInDistribution_corrWilksStat_sub_chiSquared`), limiting mean and variance formulas,
   expectation convergence linking `E[Λ_n]` to the limiting χ² mean `(r - 1)(s - 1)`, exact
   finite-sample decision equivalence under shifted critical values, asymptotic level-`α`
   calibration, and the `2 × 2` illustrative example (`df = 1`, `α = 0.05`) with rigorous bounds
   on `(chiSquaredMeasure 1).quantile (19 / 20)`.
-/

public section

namespace Papers.arxiv_2610_02558

open scoped BigOperators ENNReal NNReal Topology
open Asymptotics Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open TauCeti.Probability InformationTheory

noncomputable section PrivateHelpers

private lemma natCast_df_eq {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) =
      ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1) := by
  rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

private lemma tendsto_of_bound_div_nat {f : ℕ → ℝ} {θ C : ℝ}
    (hbound : ∀ (n : ℕ) [NeZero n], |f n - θ| ≤ C / (n : ℝ)) :
    Tendsto f atTop (𝓝 θ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  simpa only [Real.norm_eq_abs] using hbound n

private lemma tendstoInDistribution_congr_eventually {Ω Ω' E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hY_aem : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω)
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' where
  forall_aemeasurable := hY_aem
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := hX.tendsto.congr' (heq.mono fun n hn ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    congr 1
    exact funext hn)

private lemma integrable_id_chiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure k) := by
  rcases hk.eq_or_lt' with rfl | hk_pos
  · rw [chiSquaredMeasure_zero]
    exact integrable_dirac (by norm_num)
  · have hrpow : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) (chiSquaredMeasure k) :=
      (integrable_rpow_chiSquaredMeasure_iff hk_pos 1).mpr (by linarith)
    simpa only [Real.rpow_one] using hrpow

private lemma integral_fin_plugIn_eq_corr_add {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {n : ℕ} [NeZero n] {XY : Fin n → Ω → α × β} (hXY : ∀ k, AEMeasurable (XY k) P) :
    ∫ ω, corrMutualInfo (fun k ↦ XY k ω) ∂P =
      (∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P) -
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)) := by
  simp_rw [corrMutualInfo_def]
  rw [integral_sub (integrable_plugInMutualInfo hXY) (integrable_const _), integral_const,
    probReal_univ, one_smul]

private lemma tendstoInDistribution_comp_symm_of {Ω Ω' α β γ : Type*} [Finite α] [Finite β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α × β ≃ γ) (p : PMF (α × β)) {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P)
    {X : ℕ → Ω → ℝ} {W : Ω' → ℝ}
    (h : ∀ [MeasurableSpace α] [MeasurableSingletonClass α]
      [MeasurableSpace β] [MeasurableSingletonClass β],
      iIndepFun (fun k ω ↦ e.symm (Z k ω)) P →
      (∀ k, HasLaw (fun ω ↦ e.symm (Z k ω)) p.toMeasure P) →
      TendstoInDistribution X atTop W (fun _ ↦ P) P') :
    TendstoInDistribution X atTop W (fun _ ↦ P) P' := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have _ : Finite γ := Finite.of_equiv (α × β) e
  exact h (iIndepFun_comp_symm e hindep) (fun k ↦ hasLaw_comp_symm e p (hZ k))

private lemma tendsto_atTop_congr_neZero {f g : ℕ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l))
    (heq : ∀ (n : ℕ) [NeZero n], f n = g n) : Tendsto g atTop (𝓝 l) :=
  hf.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    exact heq n)

end PrivateHelpers

/-! ### §4.3 Independence and Finite-Sample Positive Bias of Mutual Information -/

noncomputable section IndependenceAndBias

/-- Vanishing bivariate mutual information characterizes statistical independence of discrete
random variables (`\label{sec:wilks}`, §4.3): `bivarMutualInfo p = 0 ↔ IndepFun X Y P`. -/
theorem bivarMutualInfo_eq_zero_iff_indep {Ω α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF (α × β)) {X : Ω → α} {Y : Ω → β}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) p.toMeasure P) :
    bivarMutualInfo p = 0 ↔ IndepFun X Y P := by
  have _ : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  rw [bivarMutualInfo_eq_toReal_mutualInfo, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfo_ne_top_of_fintype p.toMeasure), ← hXY.map_eq, ← mutualInfoRV_def,
    mutualInfoRV_eq_zero_iff_indepFun hXY.aemeasurable.fst hXY.aemeasurable.snd]

/-- Exceptional vanishing of the plug-in mutual information estimator (§4.3):
`plugInMutualInfo xy = 0` iff the empirical joint `PMF` factorizes as the product of its
empirical marginals. -/
theorem plugInMutualInfo_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    plugInMutualInfo xy = 0 ↔
      empiricalPMF xy = (marginalFst (empiricalPMF xy)).prod (marginalSnd (empiricalPMF xy)) :=
  bivarMutualInfo_eq_zero_iff (empiricalPMF xy)

/-- Strict finite-sample positivity of `plugInMutualInfo` whenever the empirical joint `PMF` fails
to factorize as a product of its marginals (§4.3). -/
theorem plugInMutualInfo_pos_of_ne_prod {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] {xy : Fin n → α × β}
    (h : empiricalPMF xy ≠ (marginalFst (empiricalPMF xy)).prod (marginalSnd (empiricalPMF xy))) :
    0 < plugInMutualInfo xy :=
  lt_of_le_of_ne (plugInMutualInfo_nonneg xy)
    (Ne.symm ((plugInMutualInfo_eq_zero_iff xy).not.mpr h))

/-- Non-vacuity of both strict positivity and exceptional vanishing for `plugInMutualInfo` on
`Bool × Bool` (§4.3). -/
theorem exists_plugInMutualInfo_eq_zero_and_pos_bool :
    (∃ xy : Fin 4 → Bool × Bool, plugInMutualInfo xy = 0) ∧
      (∃ xy : Fin 2 → Bool × Bool, 0 < plugInMutualInfo xy) := by
  refine ⟨⟨![(true, true), (true, false), (false, true), (false, false)], ?_⟩,
      ⟨![(true, true), (false, false)], plugInMutualInfo_pos_of_ne_prod ?_⟩⟩
  · rw [plugInMutualInfo_eq_zero_iff]
    ext ⟨a, b⟩
    cases a <;> cases b <;>
      · simp only [marginalFst_empiricalPMF, marginalSnd_empiricalPMF, empiricalPMF_apply,
          empiricalDist_apply, empiricalCount_def, PMF.prod_apply, Finset.card_filter,
          Fin.sum_univ_four]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        norm_num
  · intro h
    have h0 := congr_arg (fun q : PMF (Bool × Bool) ↦ (q (true, false)).toReal) h
    simp only [marginalFst_empiricalPMF, marginalSnd_empiricalPMF, PMF.prod_apply,
      ENNReal.toReal_mul, toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def,
      Finset.card_filter, Fin.sum_univ_two] at h0
    norm_num at h0

/-- Under factorized joint law `p = (marginalFst p).prod (marginalSnd p)`, the true bivariate
mutual information vanishes (`bivarMutualInfo p = 0`). -/
lemma bivarMutualInfo_eq_zero_of_eq_prod {α β : Type*} [Fintype α] [Fintype β]
    {p : PMF (α × β)} (hp_prod : p = (marginalFst p).prod (marginalSnd p)) :
    bivarMutualInfo p = 0 :=
  (bivarMutualInfo_eq_zero_iff p).mpr hp_prod

/-- Strict finite-sample positivity of the leading bias term `((|α| - 1)(|β| - 1)) / (2n)` for
non-degenerate contingency tables (`2 ≤ |α|`, `2 ≤ |β|`, `n ≥ 1`). -/
theorem leadingBias_mutualInfo_pos {α β : Type*} [Fintype α] [Fintype β]
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β) (n : ℕ) [NeZero n] :
    0 < (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ)) := by
  have ha : (1 : ℝ) ≤ (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hα
    linarith
  have hb : (1 : ℝ) ≤ (Fintype.card β : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast hβ
    linarith
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  positivity

section PositiveBiasUnderIndependence

variable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Finite-sample `O(n⁻²)` positive-bias expansion of `plugInMutualInfo` under independence and
full support (§4.3): `|E[I(p̂_n)] - (|α| - 1)(|β| - 1)/(2n)| ≤ C / n²`. -/
theorem exists_bound_integral_plugInMutualInfo_sub_of_indep (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (hp_prod : p = (marginalFst p).prod (marginalSnd p)) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P -
          (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))| ≤
        C / (n : ℝ) ^ 2 := by
  simpa only [bivarMutualInfo_eq_zero_of_eq_prod hp_prod, zero_add] using
    exists_bound_integral_plugInMutualInfo_sub_of_pos (P := P) p hp

/-- Asymptotic `o(1/n)` positive-bias expansion of `plugInMutualInfo` under independence and full
support (§4.3). -/
theorem isLittleO_integral_plugInMutualInfo_of_indep (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, plugInMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P -
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  simpa only [bivarMutualInfo_eq_zero_of_eq_prod hp_prod, zero_add] using
    isLittleO_integral_plugInMutualInfo_sub_of_pos p hp hindep hXY

/-- Finite-sample `O(n⁻²)` zero-bias bound for `corrMutualInfo` under independence and full
support (§4.3): `|E[I^{(corr)}(p̂_n)]| ≤ C / n²`. -/
theorem exists_bound_integral_corrMutualInfo_of_indep (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (hp_prod : p = (marginalFst p).prod (marginalSnd p)) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, corrMutualInfo (fun k ↦ XY k ω) ∂P| ≤ C / (n : ℝ) ^ 2 := by
  simpa only [bivarMutualInfo_eq_zero_of_eq_prod hp_prod, sub_zero] using
    exists_bound_integral_corrMutualInfo_sub_of_pos (P := P) p hp

/-- Asymptotic `o(1/n)` zero-bias convergence for `corrMutualInfo` under independence and full
support (§4.3). -/
theorem isLittleO_integral_corrMutualInfo_of_indep (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    (fun n : ℕ ↦ if hn : n = 0 then 0 else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  simpa only [bivarMutualInfo_eq_zero_of_eq_prod hp_prod, sub_zero] using
    isLittleO_integral_corrMutualInfo_sub_of_pos p hp hindep hXY

/-- Under independence, full support, and `2 ≤ |α|, 2 ≤ |β|`, for all sufficiently large `n` the
bias-corrected estimator has expectation strictly closer to zero than the plug-in estimator:
`|E[I^{(corr)}(p̂_n)]| < E[I(p̂_n)]` (§4.3). -/
theorem exists_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
      |∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P| <
        ∫ ω, plugInMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_integral_corrMutualInfo_of_indep (P := P) p hp hp_prod
  let d : ℝ := ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)
  have hd_pos : 0 < d := by
    have ha : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hα
    have hb : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hβ
    dsimp [d]; nlinarith
  refine ⟨Nat.floor (4 * C / d) + 1, fun n _ hnN ↦ ?_⟩
  have hfloor : 4 * C / d < (n : ℝ) :=
    (Nat.lt_floor_add_one (4 * C / d)).trans_le (by exact_mod_cast hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hmul : 4 * C < d * (n : ℝ) := by nlinarith [(div_lt_iff₀ hd_pos).mp hfloor]
  have hgap : 2 * (C / (n : ℝ) ^ 2) < d / (2 * (n : ℝ)) := by
    rw [show 2 * (C / (n : ℝ) ^ 2) = 4 * C / (2 * (n : ℝ) ^ 2) by ring,
      show d / (2 * (n : ℝ)) = (d * (n : ℝ)) / (2 * (n : ℝ) ^ 2) by
        field_simp [hn_pos.ne']]
    exact div_lt_div_of_pos_right hmul (by positivity)
  have hbound : |∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P| ≤ C / (n : ℝ) ^ 2 :=
    hC n (fun k : Fin n ↦ XY k.val) (hindep.precomp Fin.val_injective) (fun k ↦ hXY k.val)
  have hlink := integral_fin_plugIn_eq_corr_add (P := P) fun k : Fin n ↦ (hXY k.val).aemeasurable
  have hneg : -|∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P| ≤
      ∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P := neg_abs_le _
  linarith

/-- Eventual version of `exists_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo`:
`|E[I^{(corr)}(p̂_n)]| < E[I(p̂_n)]` eventually as `n → ∞` (§4.3). -/
theorem eventually_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo
    (hα : 2 ≤ Fintype.card α) (hβ : 2 ≤ Fintype.card β)
    (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    ∀ᶠ n : ℕ in atTop, ∃ (_ : NeZero n),
      |∫ ω, corrMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P| <
        ∫ ω, plugInMutualInfo (fun k : Fin n ↦ XY k.val ω) ∂P := by
  obtain ⟨N, hN⟩ := exists_abs_integral_corrMutualInfo_lt_integral_plugInMutualInfo
    hα hβ p hp hp_prod hindep hXY
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  let hn0 : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.one_pos
    ((le_max_left 1 N).trans hn))⟩
  exact ⟨hn0, hN n ((le_max_right 1 N).trans hn)⟩

end PositiveBiasUnderIndependence

end IndependenceAndBias

/-! ### §4.4 Wilks' Theorem, Limiting Moments, and Test Equivalence -/

noncomputable section WilksDefinitions

/-- Likelihood-ratio / Wilks mutual-information statistic `Λ_n = 2 n I(\hat p_{X:Y}^{(n)})`
(`§4.4`). -/
@[expose] def wilksStat {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  2 * (n : ℝ) * plugInMutualInfo xy

/-- Definitional unfolding of `wilksStat`. -/
lemma wilksStat_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    wilksStat xy = 2 * (n : ℝ) * plugInMutualInfo xy := rfl

/-- Bias-corrected Wilks statistic `Λ_n^{(corr)} = 2 n I^{(corr)}(\hat p_{X:Y}^{(n)})`
(`§4.4`). -/
@[expose] def corrWilksStat {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) : ℝ :=
  2 * (n : ℝ) * corrMutualInfo xy

/-- Definitional unfolding of `corrWilksStat`. -/
lemma corrWilksStat_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrWilksStat xy = 2 * (n : ℝ) * corrMutualInfo xy := rfl

/-- Nonnegativity of `wilksStat`. -/
lemma wilksStat_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    0 ≤ wilksStat xy := by
  rw [wilksStat_def]
  exact mul_nonneg (by positivity) (plugInMutualInfo_nonneg xy)

/-- Measure-level bridge `wilksStat xy = 2 n (mutualInfo (empiricalPMF xy).toMeasure).toReal`. -/
lemma wilksStat_eq_two_mul_toReal_mutualInfo {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {n : ℕ} [NeZero n]
    (xy : Fin n → α × β) :
    wilksStat xy = 2 * (n : ℝ) * (mutualInfo (empiricalPMF xy).toMeasure).toReal := by
  rw [wilksStat_def, plugInMutualInfo_eq_toReal_mutualInfo]

private lemma wilksStat_ite_eq_two_mul {Ω α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (XY : ℕ → Ω → α × β) (n : ℕ) (ω : Ω) :
    (if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      wilksStat (fun k : Fin n ↦ XY k.val ω)) =
    if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      2 * (n : ℝ) * (mutualInfo (empiricalPMF fun k : Fin n ↦ XY k.val ω).toMeasure).toReal := by
  by_cases hn : n = 0 <;> simp [hn, wilksStat_eq_two_mul_toReal_mutualInfo]

/-- Exact shift identity `Λ_n^{(corr)} = Λ_n - (|α| - 1)(|β| - 1)` (`§4.4`). -/
lemma corrWilksStat_eq_sub {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (xy : Fin n → α × β) :
    corrWilksStat xy =
      wilksStat xy - ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [corrWilksStat_def, corrMutualInfo_def, wilksStat_def]
  field_simp [hn]

end WilksDefinitions

noncomputable section WilksLimitTheorems

variable {Ω Ω' α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **Wilks' theorem** (`\label{sec:wilks}`, `\eqref{eq:wilks}`): under independence
(`p = p_X ⊗ p_Y`) and full support (`∀ z, 0 < p z`), `Λ_n = 2 n I(\hat p_{X:Y}^{(n)})` converges
in distribution to `χ²_{(|α| - 1)(|β| - 1)}`. -/
theorem tendstoInDistribution_wilksStat_chiSquared
    {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        wilksStat (fun k : Fin n ↦ XY k.val ω))
      atTop W (fun _ ↦ P) P' := by
  have hp' : p = (p.map Prod.fst).prod (p.map Prod.snd) := by
    simpa only [marginalFst_def, marginalSnd_def] using hp_prod
  simpa only [wilksStat_eq_two_mul_toReal_mutualInfo] using
    tendstoInDistribution_two_mul_toReal_mutualInfo_empiricalPMF_of_eq_prod
      hp hp' hindep hXY hW

/-- **Shifted Wilks limit for `corrWilksStat`** (`§4.4`): under independence and full support,
`Λ_n^{(corr)}` converges in distribution to `χ²_{(|α| - 1)(|β| - 1)} - (|α| - 1)(|β| - 1)`. -/
theorem tendstoInDistribution_corrWilksStat_sub_chiSquared
    {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        corrWilksStat (fun k : Fin n ↦ XY k.val ω))
      atTop (fun ω' ↦ W ω' - (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ))
      (fun _ ↦ P) P' := by
  let df : ℝ := (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)
  have hsub := (tendstoInDistribution_wilksStat_chiSquared hp hp_prod hindep hXY hW).continuous_comp
    (g := fun x : ℝ ↦ x - df) (continuous_sub_right df)
  obtain ⟨z₀, _⟩ := p.support_nonempty
  have _ : Nonempty α := ⟨z₀.1⟩
  have _ : Nonempty β := ⟨z₀.2⟩
  have hdf_eq : df = ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1) := natCast_df_eq
  have hae (n : ℕ) : AEMeasurable (fun ω ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      corrWilksStat (fun k : Fin n ↦ XY k.val ω)) P := by
    by_cases hn : n = 0
    · simp [hn]
    · let _ : NeZero n := ⟨hn⟩
      have heq : (fun ω ↦ if hn' : n = 0 then (0 : ℝ) else
          let _ : NeZero n := ⟨hn'⟩
          corrWilksStat (fun k : Fin n ↦ XY k.val ω)) =
          (fun ω ↦ (if hn' : n = 0 then (0 : ℝ) else
            let _ : NeZero n := ⟨hn'⟩
            wilksStat (fun k : Fin n ↦ XY k.val ω)) - df) := by
        ext ω
        simp only [hn, ↓reduceDIte, corrWilksStat_eq_sub, hdf_eq]
      rw [heq]
      exact hsub.forall_aemeasurable n
  refine tendstoInDistribution_congr_eventually hae ?_ hsub
  filter_upwards [eventually_ge_atTop 1] with n hn ω
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  let _ : NeZero n := ⟨hn0⟩
  simp only [Function.comp_apply, hn0, ↓reduceDIte, corrWilksStat_eq_sub, hdf_eq]

end WilksLimitTheorems

noncomputable section UnivariateReductionWilks

/-- **Univariate-reduction Wilks' theorem** (`\label{sec:wilks}`, `\eqref{eq:wilks}`): for i.i.d.
univariate reduced samples `Z : ℕ → Ω → γ` with law `jointToUnivPMF e p`, `wilksStat` applied
to `e.symm ∘ Z` converges in distribution to `χ²_{(|α| - 1)(|β| - 1)}`. -/
theorem tendstoInDistribution_wilksStat_comp_symm_chiSquared
    {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α × β ≃ γ) {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        wilksStat (fun k : Fin n ↦ e.symm (Z k.val ω)))
      atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_comp_symm_of e p hindep hZ
    fun h1 h2 ↦ tendstoInDistribution_wilksStat_chiSquared hp hp_prod h1 h2 hW

/-- **Univariate-reduction shifted Wilks limit** for `corrWilksStat` (`§4.4`). -/
theorem tendstoInDistribution_corrWilksStat_comp_symm_sub_chiSquared
    {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α × β ≃ γ) {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {Z : ℕ → Ω → γ} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (jointToUnivPMF e p).toMeasure P)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        corrWilksStat (fun k : Fin n ↦ e.symm (Z k.val ω)))
      atTop (fun ω' ↦ W ω' - (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ))
      (fun _ ↦ P) P' :=
  tendstoInDistribution_comp_symm_of e p hindep hZ
    fun h1 h2 ↦ tendstoInDistribution_corrWilksStat_sub_chiSquared hp hp_prod h1 h2 hW

end UnivariateReductionWilks

noncomputable section LimitingMomentsAndExpectation

/-- Limiting mean of the Wilks χ² distribution with `df = (|α| - 1)(|β| - 1)` degrees of
freedom (§4.4). -/
theorem integral_id_chiSquaredMeasure_df (α β : Type*) [Fintype α] [Fintype β] :
    ∫ x, x ∂chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) =
      (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) :=
  TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg _)

/-- Limiting variance `2 df` of the Wilks χ² distribution with `df = (|α| - 1)(|β| - 1)` degrees
of freedom (§4.4). -/
theorem variance_id_chiSquaredMeasure_df (α β : Type*) [Fintype α] [Fintype β] :
    variance id (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) =
      2 * (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) :=
  TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg _)

/-- Mean zero of the shifted χ² distribution `χ²_{df} - df` (§4.4). -/
theorem integral_sub_df_chiSquaredMeasure (α β : Type*) [Fintype α] [Fintype β] :
    let df : ℝ := (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)
    ∫ x, (x - df) ∂chiSquaredMeasure df = 0 := by
  intro df
  have hdf : 0 ≤ df := Nat.cast_nonneg _
  let _ : IsProbabilityMeasure (chiSquaredMeasure df) := isProbabilityMeasure_chiSquaredMeasure hdf
  have hid : ∫ x : ℝ, x ∂chiSquaredMeasure df = df :=
    TauCeti.Probability.integral_id_chiSquaredMeasure hdf
  rw [integral_sub (integrable_id_chiSquaredMeasure hdf) (integrable_const df),
    integral_const, probReal_univ, one_smul, hid, sub_self]

/-- Preserved variance `2 df` of the shifted χ² distribution `χ²_{df} - df` (§4.4). -/
theorem variance_sub_df_chiSquaredMeasure (α β : Type*) [Fintype α] [Fintype β] :
    let df : ℝ := (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)
    variance (fun x ↦ x - df) (chiSquaredMeasure df) = 2 * df := by
  intro df
  have hdf : 0 ≤ df := Nat.cast_nonneg _
  let _ : IsProbabilityMeasure (chiSquaredMeasure df) := isProbabilityMeasure_chiSquaredMeasure hdf
  have hsub : (fun x : ℝ ↦ x - df) = (fun x : ℝ ↦ id x - df) := rfl
  rw [hsub, ProbabilityTheory.variance_sub_const aestronglyMeasurable_id df,
    TauCeti.Probability.variance_id_chiSquaredMeasure hdf]

section ExpectationLink

variable {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Finite-sample `O(n⁻¹)` link between `E[Λ_n]` and the limiting χ² mean `(r - 1)(s - 1)` under
independence and full support (§4.4). -/
theorem exists_bound_integral_wilksStat_sub_of_indep (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (hp_prod : p = (marginalFst p).prod (marginalSnd p)) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, wilksStat (fun k ↦ XY k ω) ∂P -
          (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)| ≤
        2 * C / (n : ℝ) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_integral_plugInMutualInfo_sub_of_indep (P := P) p hp hp_prod
  obtain ⟨z₀, _⟩ := p.support_nonempty
  have _ : Nonempty α := ⟨z₀.1⟩
  have _ : Nonempty β := ⟨z₀.2⟩
  refine ⟨C, hC_nn, fun n _ XY hindep hXY ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hint_eq : ∫ ω, wilksStat (fun k ↦ XY k ω) ∂P =
      2 * (n : ℝ) * ∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P := by
    simp_rw [wilksStat_def]
    exact integral_const_mul _ _
  have hsub : ∫ ω, wilksStat (fun k ↦ XY k ω) ∂P -
      (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) =
      2 * (n : ℝ) * (∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P -
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))) := by
    rw [hint_eq, natCast_df_eq]
    field_simp [hn_pos.ne']
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  calc
    2 * (n : ℝ) * |∫ ω, plugInMutualInfo (fun k ↦ XY k ω) ∂P -
        (((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1)) / (2 * (n : ℝ))|
        ≤ 2 * (n : ℝ) * (C / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hC n XY hindep hXY) (by positivity)
    _ = 2 * C / (n : ℝ) := by field_simp [hn_pos.ne']

/-- Asymptotic convergence `E[Λ_n] → (|α| - 1)(|β| - 1)`, explaining why the plug-in bias
`(|α| - 1)(|β| - 1)/(2n)` gives `Λ_n` the limiting χ² mean (§4.4). -/
theorem tendsto_integral_wilksStat (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, wilksStat (fun k : Fin n ↦ XY k.val ω) ∂P)
      atTop (𝓝 (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_integral_wilksStat_sub_of_indep (P := P) p hp hp_prod
  refine tendsto_of_bound_div_nat (C := 2 * C) fun n _ ↦ ?_
  simp only [NeZero.ne n, ↓reduceDIte]
  exact hC n (fun k : Fin n ↦ XY k.val) (hindep.precomp Fin.val_injective) fun k ↦ hXY k.val

/-- Finite-sample `O(n⁻¹)` bound `|E[Λ_n^{(corr)}]| ≤ 2 C / n` under independence and full
support (§4.4). -/
theorem exists_bound_integral_corrWilksStat_of_indep (p : PMF (α × β))
    (hp : ∀ z : α × β, 0 < p z) (hp_prod : p = (marginalFst p).prod (marginalSnd p)) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (XY : Fin n → Ω → α × β),
      iIndepFun XY P → (∀ k, HasLaw (XY k) p.toMeasure P) →
      |∫ ω, corrWilksStat (fun k ↦ XY k ω) ∂P| ≤ 2 * C / (n : ℝ) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_integral_wilksStat_sub_of_indep (P := P) p hp hp_prod
  obtain ⟨z₀, _⟩ := p.support_nonempty
  have _ : Nonempty α := ⟨z₀.1⟩
  have _ : Nonempty β := ⟨z₀.2⟩
  refine ⟨C, hC_nn, fun n _ XY hindep hXY ↦ ?_⟩
  have hint_wilks : Integrable (fun ω ↦ wilksStat (fun k ↦ XY k ω)) P := by
    simp_rw [wilksStat_def]
    exact (integrable_plugInMutualInfo fun k ↦ (hXY k).aemeasurable).const_mul _
  have hint_eq : ∫ ω, corrWilksStat (fun k ↦ XY k ω) ∂P =
      (∫ ω, wilksStat (fun k ↦ XY k ω) ∂P) -
        (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) := by
    simp_rw [corrWilksStat_eq_sub]
    rw [integral_sub hint_wilks (integrable_const _), integral_const, probReal_univ, one_smul,
      natCast_df_eq]
  rw [hint_eq]
  exact hC n XY hindep hXY

/-- Asymptotic convergence `E[Λ_n^{(corr)}] → 0` under independence and full support (§4.4). -/
theorem tendsto_integral_corrWilksStat (p : PMF (α × β)) (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P) :
    Tendsto (fun n : ℕ ↦ if hn : n = 0 then (0 : ℝ) else
      let _ : NeZero n := ⟨hn⟩
      ∫ ω, corrWilksStat (fun k : Fin n ↦ XY k.val ω) ∂P)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_integral_corrWilksStat_of_indep (P := P) p hp hp_prod
  refine tendsto_of_bound_div_nat (C := 2 * C) fun n _ ↦ ?_
  simp only [NeZero.ne n, ↓reduceDIte, sub_zero]
  exact hC n (fun k : Fin n ↦ XY k.val) (hindep.precomp Fin.val_injective) fun k ↦ hXY k.val

end ExpectationLink

end LimitingMomentsAndExpectation

noncomputable section TestingAndEquivalence

/-- Exact finite-sample rejection equivalence (`§4.4`): for any threshold `q`,
`q < Λ_n ↔ q - (|α| - 1)(|β| - 1) < Λ_n^{(corr)}`. -/
theorem corrWilksStat_gt_sub_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) (q : ℝ) :
    q < wilksStat xy ↔
      q - (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) < corrWilksStat xy := by
  have _ : Nonempty α := ⟨(xy ⟨0, NeZero.pos n⟩).1⟩
  have _ : Nonempty β := ⟨(xy ⟨0, NeZero.pos n⟩).2⟩
  rw [corrWilksStat_eq_sub, natCast_df_eq]
  constructor <;> intro h <;> linarith

/-- Exact finite-sample acceptance equivalence (`§4.4`): for any threshold `q`,
`Λ_n ≤ q ↔ Λ_n^{(corr)} ≤ q - (|α| - 1)(|β| - 1)`. -/
theorem corrWilksStat_le_sub_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (xy : Fin n → α × β) (q : ℝ) :
    wilksStat xy ≤ q ↔
      corrWilksStat xy ≤ q - (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) := by
  simpa only [not_lt] using not_congr (corrWilksStat_gt_sub_iff xy q)

/-- Event equality between the standard Wilks rejection event and the shifted-threshold
bias-corrected Wilks rejection event (`§4.4`). -/
theorem set_wilksStat_gt_eq_corrWilksStat_gt {Ω α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {n : ℕ} [NeZero n] (XY : Fin n → Ω → α × β) (q : ℝ) :
    {ω | q < wilksStat (fun k ↦ XY k ω)} =
      {ω | q - (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) <
        corrWilksStat (fun k ↦ XY k ω)} := by
  ext ω
  exact corrWilksStat_gt_sub_iff (fun k ↦ XY k ω) q

/-- Exact equality of finite-sample rejection probabilities under `wilksStat` and shifted
`corrWilksStat` (`§4.4`). -/
theorem measureReal_wilksStat_gt_eq_corrWilksStat_gt {Ω α β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (XY : Fin n → Ω → α × β) (q : ℝ) :
    P.real {ω | q < wilksStat (fun k ↦ XY k ω)} =
      P.real {ω | q - (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ) <
        corrWilksStat (fun k ↦ XY k ω)} := by
  rw [set_wilksStat_gt_eq_corrWilksStat_gt]

/-- Exact equality of finite-sample acceptance probabilities under `wilksStat` and shifted
`corrWilksStat` (`§4.4`). -/
theorem measureReal_wilksStat_le_eq_corrWilksStat_le {Ω α β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} [NeZero n] (XY : Fin n → Ω → α × β) (q : ℝ) :
    P.real {ω | wilksStat (fun k ↦ XY k ω) ≤ q} =
      P.real {ω | corrWilksStat (fun k ↦ XY k ω) ≤
        q - (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)} := by
  congr 1
  ext ω
  exact corrWilksStat_le_sub_iff (fun k ↦ XY k ω) q

section AsymptoticCalibration

variable {Ω α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Asymptotic rejection probability calibration `P(Λ_n > q_{df, 1-α}) → α` for the standard
Wilks mutual-information test (`§4.4`). -/
theorem tendsto_measureReal_gt_wilksStat (hα_card : 2 ≤ Fintype.card α)
    (hβ_card : 2 ≤ Fintype.card β) {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P)
    {α_sig : ℝ} (hα₀ : 0 < α_sig) (hα₁ : α_sig < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)).quantile
          (1 - α_sig) <
        if hn : n = 0 then (0 : ℝ) else
          let _ : NeZero n := ⟨hn⟩
          wilksStat (fun k : Fin n ↦ XY k.val ω)})
      atTop (𝓝 α_sig) := by
  simpa only [mem_chiSquaredRejectSet, id_eq, wilksStat_ite_eq_two_mul] using
    tendsto_measureReal_gt_chiSquaredQuantile_contingency hα_card hβ_card
      (marginalFst_pos_of_pos p hp) (marginalSnd_pos_of_pos p hp) hindep
      (fun k ↦ hp_prod ▸ hXY k) hα₀ hα₁

/-- Asymptotic rejection probability calibration
`P(Λ_n^{(corr)} > q_{df, 1-α} - df) → α` for the shifted bias-corrected Wilks test (`§4.4`).
-/
theorem tendsto_measureReal_gt_corrWilksStat (hα_card : 2 ≤ Fintype.card α)
    (hβ_card : 2 ≤ Fintype.card β) {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P)
    {α_sig : ℝ} (hα₀ : 0 < α_sig) (hα₁ : α_sig < 1) :
    let df : ℝ := (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)
    Tendsto (fun n : ℕ ↦ P.real {ω |
      (chiSquaredMeasure df).quantile (1 - α_sig) - df <
        if hn : n = 0 then (0 : ℝ) else
          let _ : NeZero n := ⟨hn⟩
          corrWilksStat (fun k : Fin n ↦ XY k.val ω)})
      atTop (𝓝 α_sig) := by
  intro df
  refine tendsto_atTop_congr_neZero
    (tendsto_measureReal_gt_wilksStat hα_card hβ_card hp hp_prod hindep hXY hα₀ hα₁)
    fun n _ ↦ ?_
  simp only [NeZero.ne n, ↓reduceDIte]
  exact measureReal_wilksStat_gt_eq_corrWilksStat_gt P (fun k : Fin n ↦ XY k.val)
    ((chiSquaredMeasure df).quantile (1 - α_sig))

/-- Asymptotic acceptance probability calibration `P(Λ_n ≤ q_{df, 1-α}) → 1 - α` for the
standard Wilks mutual-information test (`§4.4`). -/
theorem tendsto_measureReal_le_wilksStat (hα_card : 2 ≤ Fintype.card α)
    (hβ_card : 2 ≤ Fintype.card β) {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P)
    {α_sig : ℝ} (hα₀ : 0 < α_sig) (hα₁ : α_sig < 1) :
    Tendsto (fun n : ℕ ↦ P.real {ω |
      (if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        wilksStat (fun k : Fin n ↦ XY k.val ω)) ≤
      (chiSquaredMeasure (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)).quantile
        (1 - α_sig)})
      atTop (𝓝 (1 - α_sig)) := by
  simpa only [mem_chiSquaredAcceptSet, id_eq, wilksStat_ite_eq_two_mul] using
    tendsto_measureReal_le_chiSquaredQuantile_contingency hα_card hβ_card
      (marginalFst_pos_of_pos p hp) (marginalSnd_pos_of_pos p hp) hindep
      (fun k ↦ hp_prod ▸ hXY k) hα₀ hα₁

/-- Asymptotic acceptance probability calibration
`P(Λ_n^{(corr)} ≤ q_{df, 1-α} - df) → 1 - α` for the shifted bias-corrected Wilks test
(`§4.4`). -/
theorem tendsto_measureReal_le_corrWilksStat (hα_card : 2 ≤ Fintype.card α)
    (hβ_card : 2 ≤ Fintype.card β) {p : PMF (α × β)} (hp : ∀ z : α × β, 0 < p z)
    (hp_prod : p = (marginalFst p).prod (marginalSnd p))
    {XY : ℕ → Ω → α × β} (hindep : iIndepFun XY P)
    (hXY : ∀ k, HasLaw (XY k) p.toMeasure P)
    {α_sig : ℝ} (hα₀ : 0 < α_sig) (hα₁ : α_sig < 1) :
    let df : ℝ := (((Fintype.card α - 1) * (Fintype.card β - 1) : ℕ) : ℝ)
    Tendsto (fun n : ℕ ↦ P.real {ω |
      (if hn : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨hn⟩
        corrWilksStat (fun k : Fin n ↦ XY k.val ω)) ≤
      (chiSquaredMeasure df).quantile (1 - α_sig) - df})
      atTop (𝓝 (1 - α_sig)) := by
  intro df
  refine tendsto_atTop_congr_neZero
    (tendsto_measureReal_le_wilksStat hα_card hβ_card hp hp_prod hindep hXY hα₀ hα₁)
    fun n _ ↦ ?_
  simp only [NeZero.ne n, ↓reduceDIte]
  exact measureReal_wilksStat_le_eq_corrWilksStat_le P (fun k : Fin n ↦ XY k.val)
    ((chiSquaredMeasure df).quantile (1 - α_sig))

end AsymptoticCalibration

end TestingAndEquivalence

/-! ### Illustrative 2 × 2 Example and Non-Vacuity Witness -/

noncomputable section IllustrativeExample

/-- Exact representation `cdf (chiSquaredMeasure 1) (x ^ 2) = 1 - 2 * gaussianQ x` for `0 ≤ x`
via `TauCeti.Probability.gaussianReal_map_sq`. -/
theorem cdf_chiSquaredMeasure_one_sq {x : ℝ} (hx : 0 ≤ x) :
    cdf (chiSquaredMeasure 1) (x ^ 2) = 1 - 2 * gaussianQ x := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hpre : (fun y : ℝ ↦ y ^ 2) ⁻¹' Set.Iic (x ^ 2) = Set.Icc (-x) x := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
    rw [sq_le_sq, abs_of_nonneg hx, abs_le]
  have hcdf_eq : cdf (chiSquaredMeasure 1) (x ^ 2) = (gaussianReal 0 1).real (Set.Icc (-x) x) := by
    rw [cdf_eq_real, ← gaussianReal_map_sq, Measure.real,
      Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, ← Measure.real]
  rw [hcdf_eq, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith : -x ≤ x) Set.Ioo_subset_Icc_self Set.Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [← gaussianQ_eq_cdf_neg x, gaussianQ_eq_one_sub_cdf x]
  ring

private lemma gaussianQ_eight_fifths_gt : (1 / 40 : ℝ) < gaussianQ (8 / 5) := by
  have hpi : 2 * Real.pi < 9 := by linarith [Real.pi_lt_four]
  have hs2p_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs2p_lt : Real.sqrt (2 * Real.pi) < 3 := by
    calc
      Real.sqrt (2 * Real.pi) < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hs_lt : Real.sqrt ((8 / 5 : ℝ) ^ 2 + 4) < 3 := by
    calc
      Real.sqrt ((8 / 5 : ℝ) ^ 2 + 4) < Real.sqrt (3 ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hden_pos : 0 < Real.sqrt ((8 / 5 : ℝ) ^ 2 + 4) + 8 / 5 := by positivity
  have hden_lt : Real.sqrt ((8 / 5 : ℝ) ^ 2 + 4) + 8 / 5 < 23 / 5 := by linarith
  have hexp1 : (36 / 100 : ℝ) < Real.exp (-1) := by
    linarith [Real.exp_neg_one_gt_d9]
  have hexp2 : (18 / 25 : ℝ) ≤ Real.exp (-7 / 25) := by
    linarith [Real.add_one_le_exp (-7 / 25 : ℝ)]
  have hexp_prod : (648 / 2500 : ℝ) < Real.exp (-((8 / 5 : ℝ) ^ 2) / 2) := by
    have heq : -((8 / 5 : ℝ) ^ 2) / 2 = (-1 : ℝ) + (-7 / 25 : ℝ) := by norm_num
    rw [heq, Real.exp_add]
    calc
      (648 / 2500 : ℝ) = (36 / 100 : ℝ) * (18 / 25 : ℝ) := by norm_num
      _ < Real.exp (-1) * (18 / 25 : ℝ) := by gcongr
      _ ≤ Real.exp (-1) * Real.exp (-7 / 25) := by gcongr
  have hpdf : (1 / 3 : ℝ) * (648 / 2500 : ℝ) < gaussianPDFReal 0 1 (8 / 5) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -((8 / 5 : ℝ) ^ 2 / 2) =
      -((8 / 5 : ℝ) ^ 2) / 2 by ring]
    have hinv : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ :=
      one_div (3 : ℝ) ▸ inv_lt_inv₀ (by norm_num) hs2p_pos |>.mpr hs2p_lt
    exact mul_lt_mul'' hinv hexp_prod (by positivity) (by positivity)
  have hbirn : (1 / 40 : ℝ) <
      2 * gaussianPDFReal 0 1 (8 / 5) / (Real.sqrt ((8 / 5 : ℝ) ^ 2 + 4) + 8 / 5) := by
    rw [lt_div_iff₀ hden_pos]
    calc
      (1 / 40 : ℝ) * (Real.sqrt ((8 / 5 : ℝ) ^ 2 + 4) + 8 / 5)
          < (1 / 40 : ℝ) * (23 / 5 : ℝ) := by gcongr
      _ < 2 * ((1 / 3 : ℝ) * (648 / 2500 : ℝ)) := by norm_num
      _ < 2 * gaussianPDFReal 0 1 (8 / 5) := by gcongr
  exact hbirn.trans (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (8 / 5))

private lemma gaussianQ_two_lt : gaussianQ 2 < (1 / 40 : ℝ) := by
  have hs2p_gt : (244 / 100 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  have hpi_lt : Real.pi < 16 / 5 := by linarith [Real.pi_lt_d4]
  have h8pi : (5 / 2 : ℝ) < 8 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have hs_gt : (5 / 2 : ℝ) < Real.sqrt ((2 : ℝ) ^ 2 + 8 / Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hexp1_lt : Real.exp (-1) < (368 / 1000 : ℝ) := by
    linarith [Real.exp_neg_one_lt_d9]
  have hexp_sq : Real.exp (-((2 : ℝ) ^ 2 / 2)) < (368 / 1000 : ℝ) ^ 2 := by
    rw [show -((2 : ℝ) ^ 2 / 2) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.exp_add, ← sq]
    exact sq_lt_sq' (by linarith [Real.exp_pos (-1)]) hexp1_lt
  have hpdf : gaussianPDFReal 0 1 2 < (244 / 100 : ℝ)⁻¹ * (368 / 1000 : ℝ) ^ 2 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < (244 / 100 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hs2p_gt
    exact mul_lt_mul'' hinv hexp_sq (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hmit := gaussianQ_lt_mitrinovic zero_lt_two
  have hden_pos : (0 : ℝ) < 2 + Real.sqrt ((2 : ℝ) ^ 2 + 8 / Real.pi) := by positivity
  have hden_gt : (9 / 2 : ℝ) < 2 + Real.sqrt ((2 : ℝ) ^ 2 + 8 / Real.pi) := by linarith
  have hnum_lt : 2 * gaussianPDFReal 0 1 2 / (2 + Real.sqrt ((2 : ℝ) ^ 2 + 8 / Real.pi)) <
      1 / 40 := by
    rw [div_lt_iff₀ hden_pos]
    calc
      2 * gaussianPDFReal 0 1 2 < 2 * ((244 / 100 : ℝ)⁻¹ * (368 / 1000 : ℝ) ^ 2) := by gcongr
      _ < (1 / 40 : ℝ) * (9 / 2 : ℝ) := by norm_num
      _ < (1 / 40 : ℝ) * (2 + Real.sqrt ((2 : ℝ) ^ 2 + 8 / Real.pi)) := by gcongr
  exact hmit.trans hnum_lt

/-- Rigorous enclosure `2.5 < q_{1, 0.95} < 4.2` for the `0.95`-quantile of `chiSquaredMeasure 1`,
proved from Gaussian tail bounds (`MillsRatio`, `ExponentialBounds`, `Pi.Bounds`). -/
theorem chiSquaredMeasure_one_quantile_nineteen_div_twenty_mem_Ioo :
    2.5 < (chiSquaredMeasure 1).quantile (19 / 20) ∧
      (chiSquaredMeasure 1).quantile (19 / 20) < 4.2 := by
  have h19 : (19 / 20 : ℝ) = 1 - 1 / 20 := by norm_num
  have hq : cdf (chiSquaredMeasure 1) ((chiSquaredMeasure 1).quantile (19 / 20)) = 19 / 20 := by
    rw [h19]
    exact cdf_chiSquaredMeasure_quantile zero_lt_one (by norm_num) (by norm_num)
  have hlow : cdf (chiSquaredMeasure 1) 2.5 < 19 / 20 := by
    have h1 : cdf (chiSquaredMeasure 1) 2.5 ≤ cdf (chiSquaredMeasure 1) ((8 / 5 : ℝ) ^ 2) :=
      monotone_cdf (chiSquaredMeasure 1) (by norm_num)
    have h2 : cdf (chiSquaredMeasure 1) ((8 / 5 : ℝ) ^ 2) < 19 / 20 := by
      rw [cdf_chiSquaredMeasure_one_sq (by norm_num)]
      linarith [gaussianQ_eight_fifths_gt]
    exact h1.trans_lt h2
  have hhigh : (19 / 20 : ℝ) < cdf (chiSquaredMeasure 1) 4.2 := by
    have h1 : (19 / 20 : ℝ) < cdf (chiSquaredMeasure 1) ((2 : ℝ) ^ 2) := by
      rw [cdf_chiSquaredMeasure_one_sq (by norm_num)]
      linarith [gaussianQ_two_lt]
    have h2 : cdf (chiSquaredMeasure 1) ((2 : ℝ) ^ 2) ≤ cdf (chiSquaredMeasure 1) 4.2 :=
      monotone_cdf (chiSquaredMeasure 1) (by norm_num)
    exact h1.trans_le h2
  rw [← hq] at hlow hhigh
  exact ⟨(monotone_cdf (chiSquaredMeasure 1)).reflect_lt hlow,
    (monotone_cdf (chiSquaredMeasure 1)).reflect_lt hhigh⟩

private def boolTable100 (a b c : ℕ) (k : Fin 100) : Bool × Bool :=
  if k.1 < a then (true, true)
  else if k.1 < a + b then (true, false)
  else if k.1 < a + b + c then (false, true)
  else (false, false)

private lemma toReal_empiricalPMF_boolTable100 {a b c : ℕ} (ha : a ≤ 100) (hab : a + b ≤ 100)
    (habc : a + b + c ≤ 100) :
    (empiricalPMF (boolTable100 a b c) (true, true)).toReal = (a : ℝ) / 100 ∧
      (empiricalPMF (boolTable100 a b c) (true, false)).toReal = (b : ℝ) / 100 ∧
      (empiricalPMF (boolTable100 a b c) (false, true)).toReal = (c : ℝ) / 100 ∧
      (empiricalPMF (boolTable100 a b c) (false, false)).toReal = ((100 - (a + b + c) : ℕ) : ℝ) /
        100 := by
  have hcount (z : Bool × Bool) (P : ℕ → Prop) [DecidablePred P]
      (hP : ∀ k : Fin 100, (boolTable100 a b c k = z) ↔ P k.1)
      (lo hi cnt : ℕ) (hhi : hi ≤ 100)
      (hIco : ∀ k : Fin 100, P k.1 ↔ k.1 ∈ Finset.Ico lo hi) (hcnt : hi - lo = cnt) :
      (empiricalPMF (boolTable100 a b c) z).toReal = (cnt : ℝ) / 100 := by
    rw [toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def]
    simp only [Nat.cast_ofNat]
    congr 1
    norm_cast
    have hinj : ∀ x ∈ Finset.filter (fun k : Fin 100 ↦ boolTable100 a b c k = z) Finset.univ,
        (x : ℕ) ∈ Finset.Ico lo hi := fun k hk ↦
      (hIco k).mp ((hP k).mp (Finset.mem_filter.mp hk).2)
    have hcard :
        (Finset.filter (fun k : Fin 100 ↦ boolTable100 a b c k = z) Finset.univ).card =
          (Finset.Ico lo hi).card := by
      refine Finset.card_bij (fun k _ ↦ (k : ℕ)) hinj (fun k₁ _ k₂ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      have hm_lt : m < 100 := (Finset.mem_Ico.mp hm).2.trans_le hhi
      exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hP ⟨m, hm_lt⟩).mpr ((hIco ⟨m, hm_lt⟩).mpr hm)⟩, rfl⟩
    rw [hcard, Nat.card_Ico, hcnt]
  refine ⟨hcount (true, true) (fun m ↦ m < a) ?_ 0 a a ha ?_ rfl,
      hcount (true, false) (fun m ↦ a ≤ m ∧ m < a + b) ?_ a (a + b) b hab ?_ (by omega),
      hcount (false, true) (fun m ↦ a + b ≤ m ∧ m < a + b + c) ?_ (a + b) (a + b + c) c habc ?_
        (by omega),
      hcount (false, false) (fun m ↦ a + b + c ≤ m ∧ m < 100) ?_ (a + b + c) 100
        (100 - (a + b + c)) le_rfl ?_ rfl⟩
  · intro k; dsimp only [boolTable100]; split_ifs <;> simp_all
  · intro k; simp only [Finset.mem_Ico, Nat.zero_le, true_and]
  · intro k; dsimp only [boolTable100]; split_ifs <;> simp_all
  · intro k; simp only [Finset.mem_Ico]
  · intro k; dsimp only [boolTable100]; (split_ifs <;> simp_all); omega
  · intro k; simp only [Finset.mem_Ico]
  · intro k; dsimp only [boolTable100]; split_ifs <;> simp_all <;> omega
  · intro k; simp only [Finset.mem_Ico]

private lemma marginal_boolTable100 {a b c : ℕ} (ha : a ≤ 100) (hab : a + b ≤ 100)
    (habc : a + b + c ≤ 100) (hab_eq : a + b = 50) (hac_eq : a + c = 50) :
    (∀ i : Bool, (marginalFst (empiricalPMF (boolTable100 a b c)) i).toReal = 1 / 2) ∧
      (∀ j : Bool, (marginalSnd (empiricalPMF (boolTable100 a b c)) j).toReal = 1 / 2) := by
  obtain ⟨htt, htf, hft, hff⟩ := toReal_empiricalPMF_boolTable100 ha hab habc
  have h100 : ((100 - (a + b + c) : ℕ) : ℝ) = 100 - ((a : ℝ) + b + c) := by
    rw [Nat.cast_sub habc]; push_cast; ring
  have habr : (a : ℝ) + b = 50 := by exact_mod_cast hab_eq
  have hacr : (a : ℝ) + c = 50 := by exact_mod_cast hac_eq
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · cases i <;>
      · simp only [toReal_marginalFst_apply, Fintype.sum_bool, htt, htf, hft, hff, h100]
        linarith
  · cases j <;>
      · simp only [toReal_marginalSnd_apply, Fintype.sum_bool, htt, htf, hft, hff, h100]
        linarith

private lemma plugInMutualInfo_boolTable100 {a b c : ℕ} (ha : a ≤ 100) (hab : a + b ≤ 100)
    (habc : a + b + c ≤ 100) (hab_eq : a + b = 50) (hac_eq : a + c = 50) :
    plugInMutualInfo (boolTable100 a b c) =
      (2 * (a : ℝ) / 100) * Real.log ((a : ℝ) / 25) +
        (2 * (b : ℝ) / 100) * Real.log ((b : ℝ) / 25) := by
  obtain ⟨htt, htf, hft, hff⟩ := toReal_empiricalPMF_boolTable100 ha hab habc
  obtain ⟨hfst, hsnd⟩ := marginal_boolTable100 ha hab habc hab_eq hac_eq
  have hc : (c : ℝ) = (b : ℝ) := by
    have : c = b := by omega
    exact_mod_cast this
  have h100 : ((100 - (a + b + c) : ℕ) : ℝ) = (a : ℝ) := by
    have : 100 - (a + b + c) = a := by omega
    exact_mod_cast this
  rw [plugInMutualInfo_def, bivarMutualInfo_def, Fintype.sum_bool]
  simp only [Fintype.sum_bool, htt, htf, hft, hff, hfst, hsnd, h100]
  rw [hc]
  have ha_arg : ((a : ℝ) / 100) / ((1 / 2 : ℝ) * (1 / 2)) = (a : ℝ) / 25 := by ring
  have hb_arg : ((b : ℝ) / 100) / ((1 / 2 : ℝ) * (1 / 2)) = (b : ℝ) / 25 := by ring
  rw [ha_arg, hb_arg]
  ring

/-- **Illustrative `2 × 2` example** (`r = s = 2`, `df = 1`, `α = 0.05`, `§4.4`):
1. `q_{1, 0.95} = (chiSquaredMeasure 1).quantile (19 / 20) ∈ (2.5, 4.2)`.
2. Reference scalar computations around `q` and the rounded threshold `3.84` (`2.5 - 1 = 1.5`
   lies below `q - 1` and `2.84`, while `4.2 - 1 = 3.2` exceeds `q - 1` and `2.84`).
3. For any `2 × 2` contingency table, `Λ_n^{(corr)} = Λ_n - 1` yields the exact same decision as
   `Λ_n` against both the true `0.95`-quantile and `q - 1`.
4. Concrete inhabited `Fin 100 → Bool × Bool` contingency tables straddle the rejection boundary
   (`xy₁` with counts `(27, 23, 23, 27)` has `0 < Λ₁₀₀ ≤ 2.5 < q` and non-rejection; `xy₂` with
   counts `(35, 15, 15, 35)` has `q < 4.2 < Λ₁₀₀` and rejection). -/
theorem illustrative_example_two_by_two :
    let q := (chiSquaredMeasure 1).quantile (1 - 1 / 20 : ℝ)
    (2.5 < q ∧ q < 4.2) ∧
      ((2.5 : ℝ) - 1 = 1.5 ∧ 2.5 ≤ q ∧ (2.5 : ℝ) - 1 ≤ q - 1) ∧
      ((4.2 : ℝ) - 1 = 3.2 ∧ q < 4.2 ∧ q - 1 < (4.2 : ℝ) - 1) ∧
      ((2.5 : ℝ) ≤ 3.84 ↔ (2.5 : ℝ) - 1 ≤ 3.84 - 1) ∧
      ((3.84 : ℝ) < 4.2 ↔ (3.84 : ℝ) - 1 < 4.2 - 1) ∧
      ((2.5 : ℝ) ≤ 3.84 ∧ (2.5 : ℝ) - 1 ≤ 3.84 - 1) ∧
      ((3.84 : ℝ) < 4.2 ∧ (3.84 : ℝ) - 1 < 4.2 - 1) ∧
      (∀ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        {n : ℕ} [NeZero n] (xy : Fin n → α × β),
        Fintype.card α = 2 → Fintype.card β = 2 →
        corrWilksStat xy = wilksStat xy - 1 ∧
        (wilksStat xy ≤ q ↔ corrWilksStat xy ≤ q - 1) ∧
        (q < wilksStat xy ↔ q - 1 < corrWilksStat xy)) ∧
      (∃ xy₁ : Fin 100 → Bool × Bool,
        0 < wilksStat xy₁ ∧ wilksStat xy₁ ≤ 2.5 ∧ wilksStat xy₁ ≤ q ∧
          corrWilksStat xy₁ ≤ q - 1) ∧
      (∃ xy₂ : Fin 100 → Bool × Bool,
        q < wilksStat xy₂ ∧ 4.2 < wilksStat xy₂ ∧ q - 1 < corrWilksStat xy₂) := by
  intro q
  have hq_eq : q = (chiSquaredMeasure 1).quantile (19 / 20) := by
    dsimp [q]; norm_num
  obtain ⟨hq_lo, hq_hi⟩ := hq_eq ▸ chiSquaredMeasure_one_quantile_nineteen_div_twenty_mem_Ioo
  refine ⟨⟨hq_lo, hq_hi⟩, ⟨by norm_num, by linarith, by linarith⟩,
    ⟨by norm_num, hq_hi, by linarith⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    fun xy hα hβ ↦ ?_, ?_, ?_⟩
  · have hcorr : corrWilksStat xy = wilksStat xy - 1 := by
      rw [corrWilksStat_eq_sub, hα, hβ]
      norm_num
    have hle_iff : wilksStat xy ≤ q ↔ corrWilksStat xy ≤ q - 1 := by
      rw [hcorr]; constructor <;> intro h <;> linarith
    have hgt_iff : q < wilksStat xy ↔ q - 1 < corrWilksStat xy := by
      rw [hcorr]; constructor <;> intro h <;> linarith
    exact ⟨hcorr, hle_iff, hgt_iff⟩
  · refine ⟨boolTable100 27 23 23, ?_⟩
    have hmi := plugInMutualInfo_boolTable100 (a := 27) (b := 23) (c := 23)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl
    have hpos : 0 < plugInMutualInfo (boolTable100 27 23 23) := by
      refine plugInMutualInfo_pos_of_ne_prod fun heq ↦ ?_
      have h00 := congrArg (fun pm : PMF (Bool × Bool) ↦ (pm (true, true)).toReal) heq
      obtain ⟨htt, _, _, _⟩ := toReal_empiricalPMF_boolTable100 (a := 27) (b := 23) (c := 23)
        (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hfst, hsnd⟩ := marginal_boolTable100 (a := 27) (b := 23) (c := 23)
        (by norm_num) (by norm_num) (by norm_num) rfl rfl
      rw [marginalFst_empiricalPMF, marginalSnd_empiricalPMF, PMF.prod_apply, ENNReal.toReal_mul,
        ← marginalFst_empiricalPMF, ← marginalSnd_empiricalPMF, htt, hfst true, hsnd true] at h00
      norm_num at h00
    have hlog1 : Real.log ((27 : ℝ) / 25) ≤ 2 / 25 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 27 / 25)]
    have hlog2 : Real.log ((23 : ℝ) / 25) ≤ -(2 / 25) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 23 / 25)]
    have hwilks_pos : 0 < wilksStat (boolTable100 27 23 23) := by
      rw [wilksStat_def]
      positivity
    have hwilks_le : wilksStat (boolTable100 27 23 23) ≤ 2.5 := by
      rw [wilksStat_def, hmi]
      push_cast
      nlinarith
    have hcorr : corrWilksStat (boolTable100 27 23 23) = wilksStat (boolTable100 27 23 23) - 1 := by
      rw [corrWilksStat_eq_sub, Fintype.card_bool]
      norm_num
    exact ⟨hwilks_pos, hwilks_le, by linarith, by linarith⟩
  · refine ⟨boolTable100 35 15 15, ?_⟩
    have hmi := plugInMutualInfo_boolTable100 (a := 35) (b := 15) (c := 15)
      (by norm_num) (by norm_num) (by norm_num) rfl rfl
    have hlog1 : (1 / 3 : ℝ) ≤ Real.log ((35 : ℝ) / 25) := by
      have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [show (1 + 2 / 5 : ℝ) = (35 : ℝ) / 25 by norm_num] at h
      linarith
    have hlog2 : -(2 / 3 : ℝ) ≤ Real.log ((15 : ℝ) / 25) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 3)
      rw [show (15 : ℝ) / 25 = ((5 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hwilks_gt : 4.2 < wilksStat (boolTable100 35 15 15) := by
      rw [wilksStat_def, hmi]
      push_cast
      nlinarith
    have hcorr : corrWilksStat (boolTable100 35 15 15) = wilksStat (boolTable100 35 15 15) - 1 := by
      rw [corrWilksStat_eq_sub, Fintype.card_bool]
      norm_num
    exact ⟨by linarith, hwilks_gt, by linarith⟩

/-- **Active non-vacuity witness** on `ℕ → Bool × Bool`: constructs an i.i.d. sequence with full
support and product joint law `p = (marginalFst p).prod (marginalSnd p)` satisfying every hypothesis
of the `IndependenceWilks` theorems, together with Wilks' convergence, expectation link, and
asymptotic level-`1/20` rejection calibration. -/
theorem exists_independenceWilks_witness :
    let _ : MeasurableSpace Bool := ⊤
    let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      isProbabilityMeasure_chiSquaredMeasure zero_le_one
    (2 ≤ Fintype.card Bool) ∧
      ∃ (p : PMF (Bool × Bool)) (P : Measure (ℕ → Bool × Bool)),
        ∃ (_ : IsProbabilityMeasure P),
        (∀ z : Bool × Bool, 0 < p z) ∧
        p = (marginalFst p).prod (marginalSnd p) ∧
        bivarMutualInfo p = 0 ∧
        iIndepFun (fun k (ω : ℕ → Bool × Bool) ↦ ω k) P ∧
        (∀ k, HasLaw (fun ω : ℕ → Bool × Bool ↦ ω k) p.toMeasure P) ∧
        TendstoInDistribution
          (fun (n : ℕ) (ω : ℕ → Bool × Bool) ↦ if hn : n = 0 then (0 : ℝ) else
            let _ : NeZero n := ⟨hn⟩
            wilksStat (fun k : Fin n ↦ ω k.val))
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (chiSquaredMeasure 1) ∧
        Tendsto (fun n : ℕ ↦ P.real {ω : ℕ → Bool × Bool |
          (chiSquaredMeasure 1).quantile (1 - 1 / 20 : ℝ) <
            if hn : n = 0 then (0 : ℝ) else
              let _ : NeZero n := ⟨hn⟩
              wilksStat (fun k : Fin n ↦ ω k.val)})
          atTop (𝓝 (1 / 20 : ℝ)) := by
  let _ : MeasurableSpace Bool := ⊤
  have _ : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    isProbabilityMeasure_chiSquaredMeasure zero_le_one
  obtain ⟨_, p₁, p₂, P, hP, hp₁, hp₂, hindep, hlaw, _, _⟩ := exists_contingencyWilks_witness
  let p : PMF (Bool × Bool) := p₁.prod p₂
  have hp_pos : ∀ z : Bool × Bool, 0 < p z := fun ⟨a, b⟩ ↦ by
    rw [PMF.prod_apply]
    exact ENNReal.mul_pos (hp₁ a).ne' (hp₂ b).ne'
  have hsum₂ : ∑ i : Bool, p₂ i = 1 := (tsum_fintype fun i ↦ p₂ i).symm.trans p₂.tsum_coe
  have hsum₁ : ∑ i : Bool, p₁ i = 1 := (tsum_fintype fun i ↦ p₁ i).symm.trans p₁.tsum_coe
  have hfst : marginalFst p = p₁ := by
    rw [marginalFst_def]
    ext a
    rw [PMF.map_fst_apply_fintype]
    simp only [p, PMF.prod_apply, ← Finset.mul_sum, hsum₂, mul_one]
  have hsnd : marginalSnd p = p₂ := by
    rw [marginalSnd_def]
    ext b
    rw [PMF.map_snd_apply_fintype]
    simp only [p, PMF.prod_apply, ← Finset.sum_mul, hsum₁, one_mul]
  have hp_prod : p = (marginalFst p).prod (marginalSnd p) := by rw [hfst, hsnd]
  have h1 : (((Fintype.card Bool - 1) * (Fintype.card Bool - 1) : ℕ) : ℝ) = 1 := by
    norm_num [Fintype.card_bool]
  have hW : HasLaw (id : ℝ → ℝ)
      (chiSquaredMeasure (((Fintype.card Bool - 1) * (Fintype.card Bool - 1) : ℕ) : ℝ))
      (chiSquaredMeasure 1) := by
    rw [h1]; exact HasLaw.id
  have hdist := tendstoInDistribution_wilksStat_chiSquared hp_pos hp_prod hindep hlaw hW
  have hrej := tendsto_measureReal_gt_wilksStat (by decide : 2 ≤ Fintype.card Bool)
    (by decide : 2 ≤ Fintype.card Bool) hp_pos hp_prod hindep hlaw
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
  rw [h1] at hrej
  exact ⟨by decide, p, P, hP, hp_pos, hp_prod, bivarMutualInfo_eq_zero_of_eq_prod hp_prod,
    hindep, hlaw, hdist, hrej⟩

end IllustrativeExample

end Papers.arxiv_2610_02558
