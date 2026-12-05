module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Papers.arxiv_2606_04837.ResetWalk
public import Papers.arxiv_2606_04837.UniformAndRandom
public import Papers.arxiv_2606_04837.ExactFormula
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.PDF
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Exact Theory for Exponential Gaps and Uniform Order Statistics

Formalizes the exact distributional theory for i.i.d. rate-1 exponential spacings and the
equivalent uniform `[0, 1]` order-statistic model from Sections 3.2, 3.3, and 6 of
`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):

* Survival probability and explicit PDF of the minimal spacing `S^{(i)}` for a fixed admissible
  selection `i ∈ I_{M,N}` (`eq:density_S_i`).
* Shifted Poisson law `τ_1(s) - 1 ~ Poisson(s)` (`rem:memoryless`), explicit first-passage PGF
  `p_s(z) = z exp(s(z - 1))`, and Poisson reproductive law `τ_M(s) - M ~ Poisson(Ms)`.
* Exact tail, Poisson representation, `Gamma(N - M + 1, M)` law, and PDF of `S^*`
  (`thm:main-exp`, `eq:identity_S^*`, `eq:density_S^*`, `eq:claimed_identity`,
  `eq:claimed_identity_Poisson`).
* `Beta(N - M + 1, M - 1)` law of `M \widetilde{S}` via moment determinacy on `[0, 1]`, explicit
  Mellin convolution identity, PDF `f_{\widetilde{S}}` (`eq:identity_Stilde`, `eq:density_Stilde`),
  and the uniform order-statistic density corollary (`rmk:unif`).
* Exact means, variances, and `M = 1` / `M = N` boundary reductions.

## Main declarations

* `measureReal_le_selectionMinSpacing_eq_prod_gammaMeasure`,
  `hasPDF_selectionMinSpacing_exp`, `pdf_selectionMinSpacing_exp`.
* `firstPassageProb_exp`, `hasLaw_firstPassageNat_sub_one_exp`, `tauPgf_exp`,
  `tauPowerSeries_exp`, `coeff_pow_tauPowerSeries_exp`, `hasLaw_crossingTimeNat_sub_exp`.
* `maxMinSpacing_exp_tail`, `maxMinSpacing_exp_tail_poisson`, `hasLaw_maxMinSpacing_exp`,
  `hasPDF_maxMinSpacing_exp`, `pdf_maxMinSpacing_exp`.
* `hasLaw_mul_relMaxMinSpacing_exp`, `mellinConvolution_beta_gamma_exp`,
  `mellinConvolution_beta_gamma_exp_Ioi_zero`, `hasPDF_relMaxMinSpacing_exp`,
  `pdf_relMaxMinSpacing_exp`.
* `hasLaw_mul_maxMinSpacing_unifOrderWalk`, `hasPDF_maxMinSpacing_unifOrderWalk`,
  `pdf_maxMinSpacing_unifOrderWalk`.
* `integral_maxMinSpacing_exp`, `variance_maxMinSpacing_exp`,
  `integral_relMaxMinSpacing_exp`, `variance_relMaxMinSpacing_exp`,
  `maxMinSpacing_one_walkPos`, `hasLaw_maxMinSpacing_exp_one`,
  `maxMinSpacing_self_walkPos`, `hasLaw_maxMinSpacing_exp_self`.

## Source correspondence

`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):
* Lines 597–624:
  `measureReal_le_selectionMinSpacing_eq_prod_gammaMeasure`, `hasPDF_selectionMinSpacing_exp`,
  `pdf_selectionMinSpacing_exp`.
* `\label{rem:memoryless}` (L874–877) and L1319–1336: `firstPassageProb_exp`,
  `hasLaw_firstPassageNat_sub_one_exp`, `tauPgf_exp`, `tauPowerSeries_exp`,
  `coeff_pow_tauPowerSeries_exp`, `hasLaw_crossingTimeNat_sub_exp`.
* `\label{thm:main-exp}` (`\label{eq:identity_S^*}`, L632–680, L1312–1341):
  `maxMinSpacing_exp_tail`, `maxMinSpacing_exp_tail_poisson`, `hasLaw_maxMinSpacing_exp`,
  `hasPDF_maxMinSpacing_exp`, `pdf_maxMinSpacing_exp`.
* `\label{eq:identity_Stilde}`, Mellin convolution (L640–654,
  L1345–1449): `hasLaw_mul_relMaxMinSpacing_exp`, `mellinConvolution_beta_gamma_exp`,
  `mellinConvolution_beta_gamma_exp_Ioi_zero`, `hasPDF_relMaxMinSpacing_exp`,
  `pdf_relMaxMinSpacing_exp`.
* `\label{rmk:unif}` (L687–692): `hasLaw_mul_maxMinSpacing_unifOrderWalk`,
  `hasPDF_maxMinSpacing_unifOrderWalk`, `pdf_maxMinSpacing_unifOrderWalk`.
* Moments, variances, and `M = 1` / `M = N` remarks (L658–663, L693–701):
  `integral_maxMinSpacing_exp`, `variance_maxMinSpacing_exp`,
  `integral_relMaxMinSpacing_exp`, `variance_relMaxMinSpacing_exp`,
  `maxMinSpacing_one_walkPos`, `hasLaw_maxMinSpacing_exp_one`,
  `maxMinSpacing_self_walkPos`, `hasLaw_maxMinSpacing_exp_self`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2606_04837

/-! ### Measurable representatives and a.e. positivity for i.i.d. Exp(1) gaps -/

private noncomputable def expMeasurableRep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) : ℕ → Ω → ℝ :=
  fun j ↦ (hlaw j).aemeasurable.mk (T j)

private theorem measurable_expMeasurableRep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) (j : ℕ) :
    Measurable (expMeasurableRep hlaw j) :=
  (hlaw j).aemeasurable.measurable_mk

private theorem ae_eq_expMeasurableRep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) (j : ℕ) :
    T j =ᵐ[P] expMeasurableRep hlaw j :=
  (hlaw j).aemeasurable.ae_eq_mk

private theorem iIndepFun_expMeasurableRep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    iIndepFun (expMeasurableRep hlaw) P := by
  rw [iIndepFun_iff]
  intro S f' hf'
  have hsets : ∀ i ∈ S,
      ∃ A : Set ℝ, MeasurableSet A ∧ expMeasurableRep hlaw i ⁻¹' A = f' i :=
    fun i hi ↦ by simpa only [MeasurableSpace.measurableSet_comap] using hf' i hi
  choose A hA_meas hA_eq using fun (i : S) ↦ hsets i.1 i.2
  let B : ℕ → Set Ω := fun i ↦ if hi : i ∈ S then T i ⁻¹' A ⟨i, hi⟩ else Set.univ
  have hB_meas : ∀ i ∈ S, MeasurableSet[MeasurableSpace.comap (T i) inferInstance] (B i) :=
    fun i hi ↦ ⟨A ⟨i, hi⟩, hA_meas ⟨i, hi⟩, by simp [B, hi]⟩
  have hae_eq (i : ℕ) (hi : i ∈ S) : f' i =ᵐ[P] B i := by
    rw [← hA_eq ⟨i, hi⟩]
    simp only [B, hi, ↓reduceDIte]
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_eq_expMeasurableRep hlaw i] with ω hω
    simp [hω]
  have hinter : (⋂ i ∈ S, f' i) =ᵐ[P] ⋂ i ∈ S, B i := by
    refine eventuallyEqSet_iff.mpr ?_
    have hforall : ∀ᵐ ω ∂P, ∀ i ∈ S, (ω ∈ f' i ↔ ω ∈ B i) :=
      (ae_ball_iff S.countable_toSet).mpr fun i hi ↦ eventuallyEqSet_iff.mp (hae_eq i hi)
    filter_upwards [hforall] with ω hω
    simp only [Set.mem_iInter]
    exact forall₂_congr fun i hi ↦ hω i hi
  rw [measure_congr hinter, hindep.meas_biInter hB_meas]
  exact Finset.prod_congr rfl fun i hi ↦ (measure_congr (hae_eq i hi)).symm

private theorem hasLaw_expMeasurableRep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) (j : ℕ) :
    HasLaw (expMeasurableRep hlaw j) (expMeasure 1) P :=
  (hlaw j).congr (ae_eq_expMeasurableRep hlaw j).symm

private theorem identDistrib_expMeasurableRep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) (j : ℕ) :
    IdentDistrib (expMeasurableRep hlaw j) (expMeasurableRep hlaw 0) P P :=
  (hasLaw_expMeasurableRep hlaw j).identDistrib (hasLaw_expMeasurableRep hlaw 0)

private theorem ae_pos_expMeasurableRep_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, 0 < expMeasurableRep hlaw 0 ω :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_expMeasurableRep hlaw 0)

private theorem ae_nonneg_expMeasurableRep_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, 0 ≤ expMeasurableRep hlaw 0 ω :=
  (ae_pos_expMeasurableRep_zero hlaw).mono fun _ h ↦ h.le

private theorem measure_expMeasurableRep_zero_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    P {ω | expMeasurableRep hlaw 0 ω = 0} < 1 := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hz : P {ω | expMeasurableRep hlaw 0 ω = 0} = 0 :=
    measure_mono_null (fun _ (h : _ = 0) ↦ not_lt.mpr h.le)
      (ae_iff.mp (ae_pos_expMeasurableRep_zero hlaw))
  rw [hz]
  exact zero_lt_one

private theorem ae_walkPos_fun_eq_expMeasurableRep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, walkPos (fun j ↦ T j ω) = walkPos (fun j ↦ expMeasurableRep hlaw j ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ j, T j ω = expMeasurableRep hlaw j ω :=
    ae_all_iff.mpr (ae_eq_expMeasurableRep hlaw)
  filter_upwards [hall] with ω hω
  funext n
  simp only [walkPos_def]
  exact Finset.sum_congr rfl fun j _ ↦ hω j

private theorem ae_forall_pos_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ j, 0 < T j ω :=
  ae_all_iff.mpr fun j ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw j)

private theorem firstPassageProb_eq_rep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) (s : ℝ) (k : ℕ) :
    firstPassageProb T P s k = firstPassageProb (expMeasurableRep hlaw) P s k := by
  rw [firstPassageProb_def, firstPassageProb_def]
  refine measureReal_congr (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ae_walkPos_fun_eq_expMeasurableRep hlaw] with ω hω
  rw [hω]

private theorem ae_crossingTime_lt_top_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    (s : ℝ) (M : ℕ) :
    ∀ᵐ ω ∂P, crossingTime (walkPos fun j ↦ expMeasurableRep hlaw j ω) s M ≠ ⊤ :=
  ae_crossingTime_lt_top (iIndepFun_expMeasurableRep hindep hlaw)
    (identDistrib_expMeasurableRep hlaw) (ae_nonneg_expMeasurableRep_zero hlaw)
    (measure_expMeasurableRep_zero_lt_one hindep hlaw) s M

private theorem measureReal_lt_eq_of_tendsto_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {S : ℝ → ℝ} (hS_cont : Continuous S) {s : ℝ}
    (hle : ∀ n : ℕ, P.real {ω | s + 1 / ((n : ℝ) + 1) ≤ X ω} = S (s + 1 / ((n : ℝ) + 1))) :
    P.real {ω | s < X ω} = S s := by
  let u : ℕ → ℝ := fun n ↦ s + 1 / ((n : ℝ) + 1)
  have hu_mono : Monotone fun n : ℕ ↦ {ω | u n ≤ X ω} := fun m n hmn ω (hω : u m ≤ X ω) ↦
    le_trans (show u n ≤ u m by dsimp only [u]; gcongr) hω
  have hiUnion : (⋃ n : ℕ, {ω | u n ≤ X ω}) = {ω | s < X ω} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hlt ↦ ?_⟩
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [u] at hn
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, by dsimp only [u]; linarith⟩
  have ht1 : Tendsto (fun n : ℕ ↦ P.real {ω | u n ≤ X ω}) atTop (𝓝 (P.real {ω | s < X ω})) := by
    rw [← hiUnion]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hu_mono)
  have hu_lim : Tendsto u atTop (𝓝 s) := by
    simpa only [u, add_zero] using
      (tendsto_const_nhds (x := s)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht2 : Tendsto (fun n : ℕ ↦ S (u n)) atTop (𝓝 (S s)) :=
    hS_cont.continuousAt.tendsto.comp hu_lim
  exact tendsto_nhds_unique (ht1.congr fun n ↦ hle n) ht2

private theorem map_measureReal_Iic_of_lt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX_meas : AEMeasurable X P)
    (hY_meas : Measurable Y) (hae : X =ᵐ[P] Y) {x q : ℝ}
    (hlt : P.real {ω | x < X ω} = q) :
    (P.map X).real (Set.Iic x) = 1 - q := by
  have hmeas : MeasurableSet {ω | x < Y ω} := measurableSet_lt measurable_const hY_meas
  have hae_gt : {ω | x < X ω} =ᵐ[P] {ω | x < Y ω} :=
    eventuallyEqSet_iff.mpr <| hae.mono fun _ hω ↦ by simp [hω]
  have hae_le : ({ω | x < Y ω} : Set Ω)ᶜ =ᵐ[P] {ω | X ω ≤ x} :=
    eventuallyEqSet_iff.mpr <| hae.mono fun _ hω ↦ by simp [hω]
  have hm_compl := probReal_compl_eq_one_sub (μ := P) hmeas
  rw [← measureReal_congr hae_gt, measureReal_congr hae_le, hlt] at hm_compl
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hX_meas measurableSet_Iic,
    ← measureReal_def]
  exact hm_compl

/-! ### Individual selection survival and density (`eq:density_S_i`) -/

private noncomputable def erlangTailPoly (k : ℕ) (s : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), s ^ r / (r.factorial : ℝ)

private theorem hasDerivAt_erlangTailPoly (k : ℕ) (s : ℝ) :
    HasDerivAt (erlangTailPoly k) (∑ r ∈ Finset.range k, s ^ r / (r.factorial : ℝ)) s := by
  have hterm (r : ℕ) :
      HasDerivAt (fun x : ℝ ↦ x ^ r / (r.factorial : ℝ))
        ((r : ℝ) * s ^ (r - 1) / (r.factorial : ℝ)) s :=
    (hasDerivAt_pow r s).div_const _
  have hsum := HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun r _ ↦ hterm r
  change HasDerivAt (fun x : ℝ ↦ ∑ r ∈ Finset.range (k + 1), x ^ r / (r.factorial : ℝ)) _ s
  convert hsum using 1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp

private noncomputable def erlangSurvival (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-s) * ∑ r ∈ Finset.range n, s ^ r / (r.factorial : ℝ)

private theorem erlangSurvival_zero (n : ℕ) (hn : 1 ≤ n) : erlangSurvival n 0 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [erlangSurvival, neg_zero, Real.exp_zero, one_mul, Finset.sum_range_succ']
  simp

private theorem hasDerivAt_erlangSurvival {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt (erlangSurvival n)
      (-(s ^ (n - 1) * Real.exp (-s) / ((n - 1).factorial : ℝ))) s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have hmul := hexp.mul (hasDerivAt_erlangTailPoly k s)
  have hfun : (fun x : ℝ ↦ Real.exp (-x)) * erlangTailPoly k = erlangSurvival (k + 1) := rfl
  rw [hfun] at hmul
  convert hmul using 1
  simp only [Nat.add_sub_cancel, erlangTailPoly, Finset.sum_range_succ]
  ring

private theorem tendsto_erlangSurvival_atTop (n : ℕ) :
    Tendsto (erlangSurvival n) atTop (𝓝 0) := by
  have hterm (r : ℕ) :
      Tendsto (fun s : ℝ ↦ Real.exp (-s) * (s ^ r / (r.factorial : ℝ))) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).div_const (r.factorial : ℝ)
    rw [zero_div] at ht
    exact ht.congr fun s ↦ by ring
  have hsum : Tendsto (fun s : ℝ ↦ ∑ r ∈ Finset.range n,
      Real.exp (-s) * (s ^ r / (r.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range n) fun r _ ↦ hterm r
  exact hsum.congr fun s ↦ by rw [erlangSurvival, Finset.mul_sum]

private theorem measureReal_le_selectionMinSpacing_eq_prod_erlangSurvival {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) {i : Fin (M + 1) → ℕ}
    (hi : i ∈ admissibleSelections M N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i} =
      ∏ j : Fin M, erlangSurvival (i j.succ - i j.castSucc) s := by
  rw [measureReal_le_selectionMinSpacing_walkPos hM hi hindep hlaw hs]
  simp_rw [erlangSurvival, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul]
  ring_nf

/-- Survival probability of `S^{(i)}` for an admissible selection `i ∈ I_{M,N}` and i.i.d.
rate-1 exponential gaps (`L603–609`). -/
theorem measureReal_le_selectionMinSpacing_eq_prod_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) {i : Fin (M + 1) → ℕ}
    (hi : i ∈ admissibleSelections M N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) (s : ℝ) :
    P.real {ω | s ≤ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i} =
      ∏ j : Fin M, (gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1).real (Set.Ici s) := by
  have hi' := mem_admissibleSelections.mp hi
  have hB := hasLaw_blockSums_of_isAdmissibleSelection hM hi hindep hlaw
  have hpre : {ω | s ≤ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i} =
      (fun ω (j : Fin M) ↦ ∑ ℓ ∈ Finset.Ico (i j.castSucc) (i j.succ), T ℓ ω) ⁻¹'
        (Set.univ.pi fun _ : Fin M ↦ Set.Ici s) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ici,
      le_selectionMinSpacing_iff hM]
    refine forall_congr' fun j ↦ ?_
    rw [walkPos_sub_walkPos ((isAdmissibleSelection_strictMono hi').monotone
      (Fin.castSucc_le_succ j))]
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin M ↦ Set.Ici s) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hmr : P.real ((fun ω (j : Fin M) ↦
        ∑ ℓ ∈ Finset.Ico (i j.castSucc) (i j.succ), T ℓ ω) ⁻¹'
      (Set.univ.pi fun _ : Fin M ↦ Set.Ici s)) =
      (Measure.pi fun j : Fin M ↦ gammaMeasure ((i j.succ - i j.castSucc : ℕ) : ℝ) 1).real
        (Set.univ.pi fun _ : Fin M ↦ Set.Ici s) :=
    hB.measureReal_eq hmeas
  rw [hpre, hmr, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private noncomputable def selectionMinSpacingPDF {M : ℕ} (i : Fin (M + 1) → ℕ) (s : ℝ) : ℝ :=
  if 0 < s then
    ∑ j : Fin M, gammaPDFReal ((i j.succ - i j.castSucc : ℕ) : ℝ) 1 s *
      ∏ ℓ ∈ Finset.univ.erase j,
        (Real.exp (-s) * ∑ r ∈ Finset.range (i ℓ.succ - i ℓ.castSucc), s ^ r / (r.factorial : ℝ))
  else 0

private theorem measurable_selectionMinSpacingPDF {M : ℕ} (i : Fin (M + 1) → ℕ) :
    Measurable (selectionMinSpacingPDF i) := by
  refine Measurable.ite measurableSet_Ioi (Finset.measurable_sum _ fun j _ ↦ ?_) measurable_const
  refine (measurable_gammaPDFReal _ 1).mul (Finset.measurable_prod _ fun ℓ _ ↦ ?_)
  exact (measurable_id.neg.exp).mul (Finset.measurable_sum _ fun r _ ↦
    (measurable_id.pow_const r).div_const _)

private theorem selectionMinSpacing_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 1 ≤ M) {i : Fin (M + 1) → ℕ}
    (hi : i ∈ admissibleSelections M N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    P.map (fun ω ↦ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i) =
      volume.withDensity (fun s ↦ ENNReal.ofReal (selectionMinSpacingPDF i s)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hi' := mem_admissibleSelections.mp hi
  have hn_pos (j : Fin M) : 1 ≤ i j.succ - i j.castSucc := by
    have hlt := isAdmissibleSelection_strictMono hi' (Fin.castSucc_lt_succ (i := j))
    omega
  let X : Ω → ℝ := fun ω ↦ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i
  have hX_meas : AEMeasurable X P :=
    aemeasurable_selectionMinSpacing M (aemeasurable_walkPos fun j ↦ (hlaw j).aemeasurable) i
  have hX_pos : ∀ᵐ ω ∂P, 0 < X ω := by
    filter_upwards [ae_forall_pos_exp hlaw] with ω hω
    dsimp only [X]
    rw [selectionMinSpacing_walkPos hM _ hi']
    exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ Finset.sum_pos (fun ℓ _ ↦ hω ℓ)
      (Finset.nonempty_Ico.mpr (isAdmissibleSelection_strictMono hi'
        (Fin.castSucc_lt_succ (i := j))))
  let G : ℝ → ℝ := fun s ↦ ∏ j : Fin M, erlangSurvival (i j.succ - i j.castSucc) s
  let h : ℝ → ℝ := fun s ↦ ∑ j : Fin M,
    (s ^ (i j.succ - i j.castSucc - 1) * Real.exp (-s) /
      ((i j.succ - i j.castSucc - 1).factorial : ℝ)) *
      ∏ ℓ ∈ Finset.univ.erase j, erlangSurvival (i ℓ.succ - i ℓ.castSucc) s
  have hG0 : G 0 = 1 := Finset.prod_eq_one fun j _ ↦ erlangSurvival_zero _ (hn_pos j)
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have hprod : Tendsto (fun s ↦ ∏ j : Fin M, erlangSurvival (i j.succ - i j.castSucc) s)
        atTop (𝓝 (∏ _j : Fin M, (0 : ℝ))) :=
      tendsto_finsetProd _ fun j _ ↦ tendsto_erlangSurvival_atTop _
    have hM0 : M ≠ 0 := by omega
    simpa [G, zero_pow hM0] using hprod
  have hderiv (s : ℝ) : HasDerivAt (fun x ↦ 1 - G x) (h s) s := by
    have hG_deriv := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin M))) (x := s)
      fun j _ ↦ hasDerivAt_erlangSurvival (hn_pos j) s
    convert hG_deriv.const_sub 1 using 1
    simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h_eq_g {s : ℝ} (hs : 0 < s) : selectionMinSpacingPDF i s = h s := by
    simp only [selectionMinSpacingPDF, hs, ↓reduceIte, h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [TauCeti.Probability.gammaPDFReal_nat_eq (hn_pos j) hs.le, one_pow, one_mul, one_div]
    ring
  have hg_nonneg (s : ℝ) : 0 ≤ selectionMinSpacingPDF i s := by
    by_cases hs : 0 < s
    · simp only [selectionMinSpacingPDF, hs, ↓reduceIte]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (gammaPDFReal_nonneg (Nat.cast_pos.mpr (hn_pos j)) one_pos s)
        (Finset.prod_nonneg fun ℓ _ ↦ mul_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun r _ ↦ div_nonneg (pow_nonneg hs.le r) (Nat.cast_nonneg _)))
    · simp [selectionMinSpacingPDF, hs]
  let μ : Measure ℝ := volume.withDensity (fun s ↦ ENNReal.ofReal (selectionMinSpacingPDF i s))
  have hμ_nonpos {x : ℝ} (hx : x ≤ 0) : μ (Set.Iic x) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic, setLIntegral_eq_zero_iff measurableSet_Iic
      (measurable_selectionMinSpacingPDF i).ennreal_ofReal]
    exact ae_of_all _ fun s hs ↦ by simp [selectionMinSpacingPDF, not_lt.mpr (hs.trans hx)]
  have hμ_pos {x : ℝ} (hx : 0 < x) : μ (Set.Iic x) = ENNReal.ofReal (1 - G x) := by
    have hsplit : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := (Set.Iic_union_Ioc_eq_Iic hx.le).symm
    rw [hsplit, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      hμ_nonpos le_rfl, zero_add]
    have hcont : Continuous h := continuous_finsetSum _ fun j _ ↦ Continuous.mul
      (((continuous_pow _).mul continuous_neg.rexp).div_const _)
      (continuous_finsetProd _ fun ℓ _ ↦ (continuous_neg.rexp).mul
        (continuous_finsetSum _ fun r _ ↦ (continuous_pow r).div_const _))
    have hint_h : IntervalIntegrable h volume 0 x := hcont.intervalIntegrable 0 x
    have hftc : ∫ t in (0 : ℝ)..x, h t = 1 - G x := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_h
      rwa [hG0, sub_self, sub_zero] at hi
    have hint_g : IntegrableOn (selectionMinSpacingPDF i) (Set.Ioc 0 x) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hint_h |>.congr_fun
        (fun t ht ↦ (h_eq_g ht.1).symm) measurableSet_Ioc
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ hg_nonneg t),
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ h_eq_g ht.1,
      ← intervalIntegral.integral_of_le hx.le, hftc]
  have hμ_univ : μ Set.univ = 1 := by
    have huniv : Set.univ = ⋃ n : ℕ, Set.Iic ((n : ℝ) + 1) := by
      ext y; obtain ⟨n, hn⟩ := exists_nat_ge y
      exact ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨n, Set.mem_Iic.mpr (by linarith)⟩,
        fun _ ↦ Set.mem_univ y⟩
    have ht1 : Tendsto (fun n : ℕ ↦ μ (Set.Iic ((n : ℝ) + 1))) atTop (𝓝 (μ Set.univ)) := by
      rw [huniv]
      exact tendsto_measure_iUnion_atTop fun m n hmn ↦
        Set.Iic_subset_Iic.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have ht2 : Tendsto (fun n : ℕ ↦ μ (Set.Iic ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - G ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (hG_top.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at hsub
      have heq : (fun n : ℕ ↦ μ (Set.Iic ((n : ℝ) + 1))) =
          fun n : ℕ ↦ ENNReal.ofReal (1 - G ((n : ℝ) + 1)) :=
        funext fun n ↦ hμ_pos (by positivity)
      rw [heq, ← ENNReal.ofReal_one]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    exact tendsto_nhds_unique ht1 ht2
  have _ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX_meas).mpr ‹_›
  refine Measure.ext_of_Iic (P.map X) μ fun x ↦ ?_
  rcases le_or_gt x 0 with hx | hx
  · rw [hμ_nonpos hx, Measure.map_apply_of_aemeasurable hX_meas measurableSet_Iic]
    refine measure_mono_null_ae ?_ (ae_iff.mp hX_pos)
    filter_upwards with ω hω
    exact not_lt.mpr (hω.trans hx)
  · have hG_cont : Continuous G := continuous_finsetProd _ fun j _ ↦
      (continuous_neg.rexp).mul (continuous_finsetSum _ fun r _ ↦ (continuous_pow r).div_const _)
    have hlt_tail : P.real {ω | x < X ω} = G x := measureReal_lt_eq_of_tendsto_le hG_cont fun n ↦
      measureReal_le_selectionMinSpacing_eq_prod_erlangSurvival hM hi hindep hlaw (by positivity)
    have hY_meas : Measurable fun ω ↦
        selectionMinSpacing M (walkPos fun j ↦ expMeasurableRep hlaw j ω) i :=
      measurable_selectionMinSpacing M
        (measurable_walkPos fun j ↦ measurable_expMeasurableRep hlaw j) i
    have hae_XY : X =ᵐ[P]
        fun ω ↦ selectionMinSpacing M (walkPos fun j ↦ expMeasurableRep hlaw j ω) i :=
      (ae_walkPos_fun_eq_expMeasurableRep hlaw).mono fun _ hω ↦ by dsimp only [X]; rw [hω]
    have hmap_real := map_measureReal_Iic_of_lt_eq hX_meas hY_meas hae_XY hlt_tail
    rw [hμ_pos hx, ← ofReal_measureReal (μ := P.map X) (h := measure_ne_top _ _), hmap_real]

/-- The minimal spacing `S^{(i)}` for any fixed admissible selection `i ∈ I_{M,N}` under i.i.d.
rate-1 exponential gaps admits a Lebesgue density (`L610–624`). -/
theorem hasPDF_selectionMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) {i : Fin (M + 1) → ℕ} (hi : i ∈ admissibleSelections M N)
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasPDF (fun ω ↦ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i) P :=
  hasPDF_of_map_eq_withDensity
    (aemeasurable_selectionMinSpacing M (aemeasurable_walkPos fun j ↦ (hlaw j).aemeasurable) i)
    _ (measurable_selectionMinSpacingPDF i).ennreal_ofReal.aemeasurable
    (selectionMinSpacing_map_eq_withDensity hM hi hindep hlaw)

/-- Equation `eq:density_S_i` (`L612–624`): explicit density of `S^{(i)}` for a fixed admissible
selection `i ∈ I_{M,N}` and i.i.d. rate-1 exponential gaps. -/
theorem pdf_selectionMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) {i : Fin (M + 1) → ℕ} (hi : i ∈ admissibleSelections M N)
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    pdf (fun ω ↦ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i) P =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (if 0 < s then
        ∑ j : Fin M, gammaPDFReal ((i j.succ - i j.castSucc : ℕ) : ℝ) 1 s *
          ∏ ℓ ∈ Finset.univ.erase j,
            (Real.exp (-s) * ∑ r ∈ Finset.range (i ℓ.succ - i ℓ.castSucc),
              s ^ r / (r.factorial : ℝ))
        else 0) := by
  have _ : HasPDF (fun ω ↦ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i) P :=
    hasPDF_selectionMinSpacing_exp hM hi hindep hlaw
  have hlaw_with : HasLaw (fun ω ↦ selectionMinSpacing M (walkPos (fun j ↦ T j ω)) i)
      (volume.withDensity fun s ↦ ENNReal.ofReal (selectionMinSpacingPDF i s)) P :=
    ⟨aemeasurable_selectionMinSpacing M (aemeasurable_walkPos fun j ↦ (hlaw j).aemeasurable) i,
      selectionMinSpacing_map_eq_withDensity hM hi hindep hlaw⟩
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_selectionMinSpacingPDF i).ennreal_ofReal.aemeasurable hlaw_with

/-! ### Poisson first-passage law and PGF (`rem:memoryless`, `L1319–1336`) -/

/-- For i.i.d. rate-1 exponential gaps and `0 ≤ s`,
`\mathbb{P}(\tau_1(s) = k + 1) = e^{-s} s^k / k!`. -/
theorem firstPassageProb_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    firstPassageProb T P s (k + 1) = Real.exp (-s) * s ^ k / (k.factorial : ℝ) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let T' := expMeasurableRep hlaw
  rw [firstPassageProb_eq_rep hlaw s (k + 1)]
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [neg_zero, Real.exp_zero, one_mul]
    have hae_pos : ∀ᵐ ω ∂P, 0 < T' 0 ω := ae_pos_expMeasurableRep_zero hlaw
    cases k with
    | zero =>
      have heq : {ω | crossingTime (walkPos (fun j ↦ T' j ω)) 0 1 = ((1 : ℕ) : ℕ∞)} =ᵐ[P]
          Set.univ := by
        refine eventuallyEqSet_iff.mpr ?_
        filter_upwards [hae_pos] with ω hω
        simp only [Set.mem_univ, iff_true]
        rw [crossingTime_one, nextCrossing_eq_coe_iff]
        refine ⟨Nat.zero_lt_one, ?_, fun j hj0 hj1 ↦ by omega⟩
        simpa [walkPos_zero, walkPos_succ] using hω.le
      rw [firstPassageProb_def, measureReal_congr heq, probReal_univ]
      simp
    | succ k =>
      have heq : {ω | crossingTime (walkPos (fun j ↦ T' j ω)) 0 1 = ((k + 2 : ℕ) : ℕ∞)} =ᵐ[P]
          ∅ := by
        refine eventuallyEqSet_iff.mpr ?_
        filter_upwards [hae_pos] with ω hω
        simp only [Set.mem_empty_iff_false, iff_false]
        rw [crossingTime_one, nextCrossing_eq_coe_iff]
        rintro ⟨_, _, hmin⟩
        have hlt := hmin 1 Nat.zero_lt_one (by omega)
        simp only [walkPos_succ, walkPos_zero, sub_zero, zero_add] at hlt
        linarith
      rw [firstPassageProb_def, measureReal_congr heq, measureReal_empty]
      simp
  · rw [firstPassageProb_eq_sub (measurable_expMeasurableRep hlaw)
        (identDistrib_expMeasurableRep hlaw) (ae_nonneg_expMeasurableRep_zero hlaw)
        hs_pos (Nat.succ_pos k), Nat.succ_sub_one]
    have hlt_eq (m : ℕ) (hm : 1 ≤ m) :
        P.real {ω | walkPos (fun j ↦ T' j ω) m < s} =
          1 - Real.exp (-s) * ∑ j ∈ Finset.range m, s ^ j / (j.factorial : ℝ) := by
      have hm_law : HasLaw (fun ω ↦ walkPos (fun j ↦ T' j ω) m) (gammaMeasure (m : ℝ) 1) P :=
        hasLaw_walkPos_expMeasure_one hm (iIndepFun_expMeasurableRep hindep hlaw)
          (hasLaw_expMeasurableRep hlaw)
      have _ : NullSingletonClass (gammaMeasure (m : ℝ) 1) := inferInstance
      have hsingle : P {ω | walkPos (fun j ↦ T' j ω) m = s} = 0 := by
        rw [hm_law.measure_eq (p := (· = s)) (measurableSet_singleton s)]
        exact measure_singleton s
      have hne : ∀ᵐ ω ∂P, walkPos (fun j ↦ T' j ω) m ≠ s :=
        ae_iff.mpr (by simpa [Set.compl_ofPred] using hsingle)
      have hae_le : {ω | walkPos (fun j ↦ T' j ω) m < s} =ᵐ[P]
          {ω | walkPos (fun j ↦ T' j ω) m ≤ s} := by
        refine eventuallyEqSet_iff.mpr ?_
        filter_upwards [hne] with ω hω
        exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hω⟩
      rw [measureReal_congr hae_le,
        TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure (Nat.cast_pos.mpr hm) one_pos
          hm_law s,
        one_mul, TauCeti.regularizedGamma_natCast (by omega : m ≠ 0) hs_pos.le]
    cases k with
    | zero =>
      have h0 : P.real {ω | walkPos (fun j ↦ T' j ω) 0 < s} = 1 := by
        simp [walkPos_zero, hs_pos]
      rw [h0, hlt_eq 1 le_rfl]
      simp
    | succ k =>
      rw [hlt_eq (k + 1) (Nat.succ_pos k), hlt_eq (k + 2) (by omega),
        Finset.sum_range_succ _ (k + 1)]
      ring

/-- Remark `rem:memoryless` (exponential half, `L874`): for `0 ≤ s`, `\tau_1(s) - 1` has law
`Poisson(s)`. -/
theorem hasLaw_firstPassageNat_sub_one_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s : ℝ} (hs : 0 ≤ s) :
    HasLaw (fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) s - 1)
      (poissonMeasure s.toNNReal) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let T' := expMeasurableRep hlaw
  let Y : Ω → ℕ := fun ω ↦ firstPassageNat (walkPos fun j ↦ T' j ω) s - 1
  have hY_meas : Measurable Y :=
    (measurable_firstPassageNat
      (measurable_walkPos (measurable_expMeasurableRep hlaw)) s).sub_const 1
  have hae_eq : (fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) s - 1) =ᵐ[P] Y :=
    (ae_walkPos_fun_eq_expMeasurableRep hlaw).mono fun _ hω ↦ by dsimp only [Y, T']; rw [hω]
  have hX_aem : AEMeasurable (fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) s - 1) P :=
    hY_meas.aemeasurable.congr hae_eq.symm
  refine ⟨hX_aem, ?_⟩
  rw [Measure.map_congr hae_eq]
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hge1 : ∀ᵐ ω ∂P, 1 ≤ firstPassageNat (walkPos fun j ↦ T' j ω) s := by
    filter_upwards [ae_crossingTime_lt_top_exp hindep hlaw s 1] with ω hω
    rw [firstPassageNat_def, ← ENat.natCast_le_natCast, ENat.natCast_toNat hω, Nat.cast_one]
    exact le_crossingTime _ s 1
  have hset : Y ⁻¹' {k} =ᵐ[P]
      {ω | firstPassageNat (walkPos fun j ↦ T' j ω) s = k + 1} := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hge1] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Y]
    omega
  rw [Measure.map_apply hY_meas (measurableSet_singleton k), measure_congr hset,
    ← ofReal_measureReal (μ := P) (h := measure_ne_top P _),
    ← firstPassageProb_eq_firstPassageNat T' P s (Nat.succ_pos k),
    ← firstPassageProb_eq_rep hlaw s (k + 1), firstPassageProb_exp hindep hlaw hs k,
    ← ofReal_measureReal (μ := poissonMeasure s.toNNReal) (h := measure_ne_top _ _),
    poissonMeasure_real_singleton]
  congr 1
  rw [Real.coe_toNNReal s hs]

/-- Explicit PGF of `\tau_1(s)` (`L1327–1330`): for `0 ≤ s` and `z : ℂ`,
`p_s(z) = z e^{s(z - 1)}`. -/
theorem tauPgf_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    tauPgf T P s z = z * Complex.exp ((s : ℂ) * (z - 1)) := by
  have hsucc : HasSum (fun k : ℕ ↦ (firstPassageProb T P s (k + 1) : ℂ) * z ^ (k + 1))
      (z * Complex.exp ((s : ℂ) * (z - 1))) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp ((s : ℂ) * z)).mul_left
      (z * Complex.exp (-(s : ℂ)))
    convert hexp using 1
    · funext k
      rw [firstPassageProb_exp hindep hlaw hs k]
      push_cast
      rw [mul_pow, pow_succ']
      ring
    · rw [← Complex.exp_eq_exp_ℂ, mul_assoc, ← Complex.exp_add]
      congr 1
      ring_nf
  have hall : HasSum (fun k : ℕ ↦ (firstPassageProb T P s k : ℂ) * z ^ k)
      (z * Complex.exp ((s : ℂ) * (z - 1))) :=
    (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (firstPassageProb T P s k : ℂ) * z ^ k) 1).mp <| by
      simpa [Finset.sum_range_one, firstPassageProb_zero] using hsucc
  rw [tauPgf_def, hall.tsum_eq]

/-- Closed power-series formula for `tauPowerSeries T P s` under i.i.d. rate-1 exponential
spacings (`0 ≤ s`). -/
theorem tauPowerSeries_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s : ℝ} (hs : 0 ≤ s) :
    tauPowerSeries T P s =
      Real.exp (-s) • (PowerSeries.X * PowerSeries.rescale s (PowerSeries.exp ℝ)) := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_tauPowerSeries, firstPassageProb_exp hindep hlaw hs k, map_smul, smul_eq_mul,
      show (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 from (pow_one _).symm,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, mul_one_div]
    ring

private theorem pow_rescale_exp_real (s : ℝ) (M : ℕ) :
    (PowerSeries.rescale s (PowerSeries.exp ℝ)) ^ M =
      PowerSeries.rescale ((M : ℝ) * s) (PowerSeries.exp ℝ) := by
  induction M with
  | zero => simp [PowerSeries.constantCoeff_exp]
  | succ k ih =>
    rw [pow_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]

/-- `n`-th coefficient of `tauPowerSeries T P s ^ M` for `M ≤ n` (`L1331–1336`). -/
theorem coeff_pow_tauPowerSeries_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s : ℝ} (hs : 0 ≤ s) {M n : ℕ} (hMn : M ≤ n) :
    PowerSeries.coeff n (tauPowerSeries T P s ^ M) =
      Real.exp (-(M : ℝ) * s) * (((M : ℝ) * s) ^ (n - M) / ((n - M).factorial : ℝ)) := by
  rw [tauPowerSeries_exp hindep hlaw hs, smul_pow, mul_pow, pow_rescale_exp_real,
    map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hMn,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one,
    Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    ← Real.exp_nat_mul]
  ring_nf

/-- Reproductive Poisson law for the `M`-th crossing time (`rem:memoryless`, `L877`):
`\tau_M(s) - M` has law `Poisson(M * s)` for `0 ≤ s`. -/
theorem hasLaw_crossingTimeNat_sub_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P)
    {s : ℝ} (hs : 0 ≤ s) (M : ℕ) :
    HasLaw (fun ω ↦ crossingTimeNat (walkPos fun j ↦ T j ω) s M - M)
      (poissonMeasure ((M : ℝ≥0) * s.toNNReal)) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let T' := expMeasurableRep hlaw
  have hT'_indep := iIndepFun_expMeasurableRep hindep hlaw
  have hT'_id := identDistrib_expMeasurableRep hlaw
  have hT'_nn := ae_nonneg_expMeasurableRep_zero hlaw
  have hT'_zero := measure_expMeasurableRep_zero_lt_one hindep hlaw
  let L : ℕ → Ω → ℕ := fun j ω ↦ cycleLengthNat (walkPos fun i ↦ T' i ω) s j - 1
  have hL_meas (j : ℕ) : Measurable (L j) :=
    (measurable_cycleLengthNat
      (measurable_walkPos (measurable_expMeasurableRep hlaw)) s j).sub_const 1
  have hL_indep : iIndepFun L P :=
    (iIndepFun_cycleLengthNat (measurable_expMeasurableRep hlaw) hT'_indep hT'_id hT'_nn
      hT'_zero s).comp (fun _ n ↦ n - 1) (fun _ ↦ measurable_of_countable _)
  have hL_law (j : ℕ) : HasLaw (L j) (poissonMeasure s.toNNReal) P := by
    have hid := (identDistrib_cycleLengthNat_firstPassageNat (measurable_expMeasurableRep hlaw)
      hT'_indep hT'_id hT'_nn hT'_zero s j).comp (measurable_of_countable fun n : ℕ ↦ n - 1)
    have hfp := hasLaw_firstPassageNat_sub_one_exp hT'_indep (hasLaw_expMeasurableRep hlaw) hs
    exact ⟨(hL_meas j).aemeasurable, hid.map_eq.trans hfp.map_eq⟩
  have hsum_law (k : ℕ) :
      HasLaw (fun ω ↦ ∑ j ∈ Finset.range k, L j ω)
        (poissonMeasure ((k : ℝ≥0) * s.toNNReal)) P := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul,
        TauCeti.Probability.poissonMeasure_zero]
      exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ ↦ rfl)
    | succ k ih =>
      have hind := hL_indep.indepFun_sum_range_succ hL_meas k
      have hsum_fun : (∑ j ∈ Finset.range k, L j) = fun ω ↦ ∑ j ∈ Finset.range k, L j ω :=
        funext fun ω ↦ Finset.sum_apply ω (Finset.range k) L
      rw [hsum_fun] at hind
      have hadd := hind.hasLaw_add_poissonMeasure ih (hL_law k)
      change HasLaw (fun ω ↦ (∑ j ∈ Finset.range k, L j ω) + L k ω) _ P at hadd
      simpa only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hadd
  have hae_eq : (fun ω ↦ crossingTimeNat (walkPos fun j ↦ T j ω) s M - M) =ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range M, L j ω := by
    have hct := ae_crossingTime_lt_top_exp hindep hlaw s M
    have hcl : ∀ᵐ ω ∂P, ∀ j, 1 ≤ cycleLengthNat (walkPos fun i ↦ T' i ω) s j :=
      ae_all_iff.mpr fun j ↦ ae_cycleLengthNat_pos hT'_indep hT'_id hT'_nn hT'_zero s j
    filter_upwards [ae_walkPos_fun_eq_expMeasurableRep hlaw, hct, hcl] with ω hω hct_ω hcl_ω
    rw [hω, crossingTimeNat_eq_sum_cycleLengthNat hct_ω]
    have hsum_ge : ∑ j ∈ Finset.range M, cycleLengthNat (walkPos fun i ↦ T' i ω) s j =
        (∑ j ∈ Finset.range M, L j ω) + M := by
      have hterm (j : ℕ) : cycleLengthNat (walkPos fun i ↦ T' i ω) s j = L j ω + 1 :=
        (Nat.sub_add_cancel (hcl_ω j)).symm
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
    rw [hsum_ge, Nat.add_sub_cancel]
  exact (hsum_law M).congr hae_eq

/-! ### Exact distribution and density of `S^*` (`thm:main-exp`) -/

/-- Equation `eq:claimed_identity` (`L670–672`, `L1338–1340`): for `1 ≤ M ≤ N` and `0 ≤ s`,
`\mathbb{P}(S^* \ge s) = e^{-Ms} \sum_{k=0}^{N-M} (Ms)^k / k!`. -/
theorem maxMinSpacing_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ maxMinSpacing M N (walkPos (fun j ↦ T j ω))} =
      Real.exp (-(M : ℝ) * s) *
        ∑ k ∈ Finset.range (N - M + 1), ((M : ℝ) * s) ^ k / (k.factorial : ℝ) := by
  let T' := expMeasurableRep hlaw
  have hae : {ω | s ≤ maxMinSpacing M N (walkPos (fun j ↦ T j ω))} =ᵐ[P]
      {ω | s ≤ maxMinSpacing M N (walkPos (fun j ↦ T' j ω))} :=
    eventuallyEqSet_iff.mpr <| (ae_walkPos_fun_eq_expMeasurableRep hlaw).mono fun _ hω ↦ by
      simp [T', hω]
  rw [measureReal_congr hae,
    maxMinSpacing_ge_eq_sum_coeff (measurable_expMeasurableRep hlaw)
      (iIndepFun_expMeasurableRep hindep hlaw) (identDistrib_expMeasurableRep hlaw)
      (ae_nonneg_expMeasurableRep_zero hlaw) (measure_expMeasurableRep_zero_lt_one hindep hlaw)
      hM hMN s]
  have hcoeff (n : ℕ) (hn : n ∈ Finset.Icc M N) :
      PowerSeries.coeff n (tauPowerSeries T' P s ^ M) =
        Real.exp (-(M : ℝ) * s) * (((M : ℝ) * s) ^ (n - M) / ((n - M).factorial : ℝ)) :=
    coeff_pow_tauPowerSeries_exp (iIndepFun_expMeasurableRep hindep hlaw)
      (hasLaw_expMeasurableRep hlaw) hs (Finset.mem_Icc.mp hn).1
  rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum]
  congr 1
  refine (Finset.sum_bij (fun k _ ↦ M + k) ?_ ?_ ?_ fun k _ ↦ by simp).symm
  · intro k hk
    exact Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega)
  · exact fun _ _ _ _ h ↦ Nat.add_left_cancel h
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨n - M, Finset.mem_range.mpr (by omega), by omega⟩

/-- Equation `eq:claimed_identity_Poisson` (`L675–679`): for `1 ≤ M ≤ N` and `0 ≤ s`,
`\mathbb{P}(S^* \ge s) = \mathbb{P}(\mathrm{Poisson}(Ms) \le N - M)`. -/
theorem maxMinSpacing_exp_tail_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s ≤ maxMinSpacing M N (walkPos (fun j ↦ T j ω))} =
      (poissonMeasure (⟨(M : ℝ) * s, mul_nonneg (Nat.cast_nonneg M) hs⟩ : ℝ≥0)).real
        (Set.Iic (N - M)) := by
  let r : ℝ≥0 := ⟨(M : ℝ) * s, mul_nonneg (Nat.cast_nonneg M) hs⟩
  have hr : (r : ℝ) = (M : ℝ) * s := rfl
  have hset : Set.Iic (N - M) = ⋃ k ∈ Finset.range (N - M + 1), ({k} : Set ℕ) := by
    ext k; simp
  change _ = (poissonMeasure r).real (Set.Iic (N - M))
  rw [maxMinSpacing_exp_tail hM hMN hindep hlaw hs, hset, measureReal_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ measurableSet_singleton _) (fun _ _ ↦ measure_ne_top _ _)]
  simp_rw [poissonMeasure_real_singleton, hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [neg_mul]
  ring

/-- Theorem `thm:main-exp` (`\label{eq:identity_S^*}`, `L636–638`): for `1 ≤ M ≤ N`,
`S^*` has law `Gamma(N - M + 1, M)`. -/
theorem hasLaw_maxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω)))
      (gammaMeasure ((N - M + 1 : ℕ) : ℝ) (M : ℝ)) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω))
  have hX_meas : AEMeasurable X P :=
    aemeasurable_maxMinSpacing M N (aemeasurable_walkPos fun j ↦ (hlaw j).aemeasurable)
  let α : ℝ := ((N - M + 1 : ℕ) : ℝ)
  let r : ℝ := (M : ℝ)
  have hα : 0 < α := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hr : 0 < r := Nat.cast_pos.mpr hM
  have _ : IsProbabilityMeasure (gammaMeasure α r) := isProbabilityMeasure_gammaMeasure hα hr
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX_meas).mpr ‹_›
  refine ⟨hX_meas, Measure.ext_of_Iic (P.map X) (gammaMeasure α r) fun s ↦ ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · have hX_pos : ∀ᵐ ω ∂P, 0 < X ω := by
      obtain ⟨i, hi⟩ := admissibleSelections_nonempty hM hMN
      have hi' := mem_admissibleSelections.mp hi
      filter_upwards [ae_forall_pos_exp hlaw] with ω hω
      refine lt_of_lt_of_le ?_ (selectionMinSpacing_le_maxMinSpacing hM hMN _ hi)
      rw [selectionMinSpacing_walkPos hM _ hi']
      exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ Finset.sum_pos (fun ℓ _ ↦ hω ℓ)
        (Finset.nonempty_Ico.mpr (isAdmissibleSelection_strictMono hi'
          (Fin.castSucc_lt_succ (i := j))))
    have hP0 : P.map X (Set.Iic s) = 0 := by
      rw [Measure.map_apply_of_aemeasurable hX_meas measurableSet_Iic]
      refine measure_mono_null_ae ?_ (ae_iff.mp hX_pos)
      filter_upwards with ω hω
      exact not_lt.mpr (hω.trans hs)
    rw [hP0, ← ofReal_measureReal (μ := gammaMeasure α r) (h := measure_ne_top _ _),
      TauCeti.Probability.measureReal_Iic_gammaMeasure hα hr s,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right α (mul_nonpos_of_nonneg_of_nonpos hr.le hs),
      ENNReal.ofReal_zero]
  · let S : ℝ → ℝ := fun x ↦
      Real.exp (-r * x) * ∑ k ∈ Finset.range (N - M + 1), (r * x) ^ k / (k.factorial : ℝ)
    have hS_cont : Continuous S := (continuous_const.mul continuous_id).rexp.mul
      (continuous_finsetSum _ fun k _ ↦ ((continuous_const.mul continuous_id).pow k).div_const _)
    have hlt_tail : P.real {ω | s < X ω} = S s := measureReal_lt_eq_of_tendsto_le hS_cont fun n ↦
      maxMinSpacing_exp_tail hM hMN hindep hlaw (by positivity)
    have hY_meas : Measurable fun ω ↦
        maxMinSpacing M N (walkPos fun j ↦ expMeasurableRep hlaw j ω) :=
      measurable_maxMinSpacing M N
        (measurable_walkPos fun j ↦ measurable_expMeasurableRep hlaw j)
    have hae_XY : X =ᵐ[P]
        fun ω ↦ maxMinSpacing M N (walkPos fun j ↦ expMeasurableRep hlaw j ω) :=
      (ae_walkPos_fun_eq_expMeasurableRep hlaw).mono fun _ hω ↦ by dsimp only [X]; rw [hω]
    have hmap_real := map_measureReal_Iic_of_lt_eq hX_meas hY_meas hae_XY hlt_tail
    have hgamma_real : (gammaMeasure α r).real (Set.Iic s) = 1 - S s := by
      rw [TauCeti.Probability.measureReal_Iic_gammaMeasure hα hr s,
        TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero _) (mul_nonneg hr.le hs.le)]
      simp only [S, r, neg_mul]
    rw [← ofReal_measureReal (μ := P.map X) (h := measure_ne_top _ _),
      ← ofReal_measureReal (μ := gammaMeasure α r) (h := measure_ne_top _ _),
      hmap_real, hgamma_real]

/-- The max-min spacing `S^*` for i.i.d. rate-1 exponential gaps admits a Lebesgue density
(`L644–648`). -/
theorem hasPDF_maxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasPDF (fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω))) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_gammaMeasure (hasLaw_maxMinSpacing_exp hM hMN hindep hlaw)

/-- Equation `eq:density_S^*` (`L645–648`): explicit PDF of `S^*` for i.i.d. rate-1 exponential
gaps. -/
theorem pdf_maxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    pdf (fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω))) P =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (if 0 ≤ s then
        (M : ℝ) / ((N - M).factorial : ℝ) * ((M : ℝ) * s) ^ (N - M) * Real.exp (-(M : ℝ) * s)
        else 0) := by
  refine (TauCeti.Probability.pdf_eq_gammaPDF_of_hasLaw_gammaMeasure
    (hasLaw_maxMinSpacing_exp hM hMN hindep hlaw)).trans (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  by_cases hs : 0 ≤ s
  · rw [gammaPDF_of_nonneg hs, ite_eq_left hs]
    congr 1
    have hgam : Real.Gamma ((N - M + 1 : ℕ) : ℝ) = ((N - M).factorial : ℝ) := by
      rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    rw [hgam, show ((N - M + 1 : ℕ) : ℝ) - 1 = ((N - M : ℕ) : ℝ) by
        rw [Nat.cast_succ, add_sub_cancel_right],
      Real.rpow_natCast, Real.rpow_natCast, mul_pow, pow_succ']
    simp only [neg_mul]
    ring
  · rw [gammaPDF_of_neg (not_le.mp hs), ite_eq_right hs, ENNReal.ofReal_zero]

/-! ### Relative max-min spacing, Mellin convolution, and `rmk:unif` -/

/-- Theorem `thm:main-exp` (`\label{eq:identity_Stilde}`, `L640–643`, `L1345–1418`): for
`2 ≤ M ≤ N`, `M * \widetilde{S}` has law `Beta(N - M + 1, M - 1)`. -/
theorem hasLaw_mul_relMaxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ (M : ℝ) * relMaxMinSpacing M N (walkPos (fun j ↦ T j ω)))
      (betaMeasure ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ)) P := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  let α : ℝ := ((N - M + 1 : ℕ) : ℝ)
  let β : ℝ := ((M - 1 : ℕ) : ℝ)
  have hα : 0 < α := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hβ : 0 < β := Nat.cast_pos.mpr (by omega)
  have hαβ : α + β = (N : ℝ) := by
    dsimp only [α, β]
    exact_mod_cast (by omega : (N - M + 1) + (M - 1) = N)
  let W : Ω → ℝ := fun ω ↦ walkPos (fun j ↦ T j ω) N
  let St : Ω → ℝ := fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))
  let Y : Ω → ℝ := fun ω ↦ (M : ℝ) * St ω
  let X : Ω → ℝ := fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω))
  have hW_law : HasLaw W (gammaMeasure (N : ℝ) 1) P :=
    hasLaw_walkPos_expMeasure_one hN1 hindep hlaw
  have hY_aem : AEMeasurable Y P :=
    (aemeasurable_relMaxMinSpacing M N
      (aemeasurable_walkPos fun j ↦ (hlaw j).aemeasurable)).const_mul (M : ℝ)
  have hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_forall_pos_exp hlaw] with ω hω
    have h0N : walkPos (fun j ↦ T j ω) 0 < walkPos (fun j ↦ T j ω) N :=
      strictMono_walkPos hω hN1
    have hnn : 0 ≤ St ω := relMaxMinSpacing_nonneg hM1 hMN (monotone_walkPos fun j ↦ (hω j).le)
    have hle : St ω ≤ 1 / (M : ℝ) := relMaxMinSpacing_le_inv hM1 hMN h0N
    refine ⟨mul_nonneg hM0.le hnn, ?_⟩
    calc
      (M : ℝ) * St ω ≤ (M : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hle hM0.le
      _ = 1 := mul_one_div_cancel hM0.ne'
  have hWY_indep : IndepFun W Y P :=
    (indepFun_walkPos_relMaxMinSpacing hM1 hMN hindep hlaw).comp measurable_id
      (measurable_const_mul (M : ℝ))
  have hMX_law : HasLaw (fun ω ↦ (M : ℝ) * X ω) (gammaMeasure α 1) P := by
    have hscale : HasLaw (fun x : ℝ ↦ (M : ℝ) * x) (gammaMeasure α 1) (gammaMeasure α (M : ℝ)) :=
      ⟨(measurable_const_mul (M : ℝ)).aemeasurable, by
        rw [TauCeti.Probability.gammaMeasure_map_const_mul hM0, div_self hM0.ne']⟩
    exact hscale.fun_comp (hasLaw_maxMinSpacing_exp hM1 hMN hindep hlaw)
  have hWY_eq : (fun ω ↦ W ω * Y ω) =ᵐ[P] fun ω ↦ (M : ℝ) * X ω := by
    filter_upwards [maxMinSpacing_walkPos_ae_eq_mul_relMaxMinSpacing hM1 hMN hindep hlaw]
      with ω hω
    dsimp only [W, St, Y, X]
    rw [hω]
    ring
  have _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have _ : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hY_aem).mpr ‹_›
  have hmap_supp : (P.map Y) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY_aem measurableSet_Icc.compl]
    exact ae_iff.mp hY_mem
  have hbeta_supp : (betaMeasure α β) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure α β)
  refine ⟨hY_aem, TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    hmap_supp hbeta_supp fun n ↦ ?_⟩
  have hpow_meas : Measurable (fun x : ℝ ↦ x ^ n) := measurable_id.pow_const n
  have hWY_pow_indep : IndepFun (fun ω ↦ W ω ^ n) (fun ω ↦ Y ω ^ n) P :=
    hWY_indep.comp hpow_meas hpow_meas
  have hpow_int : ∫ ω, W ω ^ n * Y ω ^ n ∂P = (∫ ω, W ω ^ n ∂P) * ∫ ω, Y ω ^ n ∂P :=
    hWY_pow_indep.integral_fun_mul_eq_mul_integral
      (hpow_meas.aemeasurable.comp_aemeasurable hW_law.aemeasurable).aestronglyMeasurable
      (hpow_meas.aemeasurable.comp_aemeasurable hY_aem).aestronglyMeasurable
  have hLHS : ∫ ω, W ω ^ n * Y ω ^ n ∂P = ∏ i ∈ Finset.range n, (α + i) := by
    have hmul_pow : (fun ω ↦ W ω ^ n * Y ω ^ n) =ᵐ[P] fun ω ↦ ((M : ℝ) * X ω) ^ n := by
      filter_upwards [hWY_eq] with ω hω
      rw [← mul_pow, hω]
    rw [integral_congr_ae hmul_pow,
      ← integral_map hMX_law.aemeasurable hpow_meas.aestronglyMeasurable, hMX_law.map_eq,
      TauCeti.Probability.integral_pow_gammaMeasure hα one_pos n, one_pow, mul_one,
      ← Real.prod_range_add_mul_Gamma hα n, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hα).ne']
  have hW_pow : ∫ ω, W ω ^ n ∂P = ∏ i ∈ Finset.range n, (α + β + i) := by
    rw [← integral_map hW_law.aemeasurable hpow_meas.aestronglyMeasurable, hW_law.map_eq,
      TauCeti.Probability.integral_pow_gammaMeasure (Nat.cast_pos.mpr hN1) one_pos n,
      one_pow, mul_one, ← Real.prod_range_add_mul_Gamma (Nat.cast_pos.mpr hN1) n,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hN1)).ne', hαβ]
  have hprod_ne : (∏ i ∈ Finset.range n, (α + β + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hY_mom : ∫ ω, Y ω ^ n ∂P = ∏ i ∈ Finset.range n, (α + i) / (α + β + i) := by
    rw [hLHS, hW_pow] at hpow_int
    rw [Finset.prod_div_distrib, eq_div_iff hprod_ne, mul_comm]
    exact hpow_int.symm
  rw [integral_map hY_aem hpow_meas.aestronglyMeasurable, hY_mom,
    ← TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ n]

private theorem mellinConvolution_integrand_eq {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    {s w : ℝ} (hs : 0 < s) (hw : (M : ℝ) * s < w) :
    let α : ℝ := ((N - M + 1 : ℕ) : ℝ)
    let β : ℝ := ((M - 1 : ℕ) : ℝ)
    (betaPDFReal α β ((M : ℝ) * s / w) * (M : ℝ)) * gammaPDFReal (N : ℝ) 1 w / w =
      ((M : ℝ) * ((M : ℝ) * s) ^ (N - M) * Real.exp (-((M : ℝ) * s)) /
        (Real.Gamma α * Real.Gamma β)) *
        ((w - (M : ℝ) * s) ^ (β - 1) * Real.exp (-(w - (M : ℝ) * s))) := by
  intro α β
  have hN1 : 1 ≤ N := by omega
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hMs : 0 < (M : ℝ) * s := mul_pos hM0 hs
  have hw_pos : 0 < w := hMs.trans hw
  have hα : 0 < α := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hβ : 0 < β := Nat.cast_pos.mpr (by omega)
  have hαβ : α + β = (N : ℝ) := by
    dsimp only [α, β]
    exact_mod_cast (by omega : (N - M + 1) + (M - 1) = N)
  have h01 : 0 < (M : ℝ) * s / w ∧ (M : ℝ) * s / w < 1 :=
    ⟨div_pos hMs hw_pos, (div_lt_one hw_pos).mpr hw⟩
  have h1sub : 1 - (M : ℝ) * s / w = (w - (M : ℝ) * s) / w := by field_simp
  have hgamN : Real.Gamma (N : ℝ) = ((N - 1).factorial : ℝ) := by
    have hN_eq : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hN1).symm
    rw [hN_eq, Real.Gamma_nat_eq_factorial]
  have hpow_α : ((M : ℝ) * s / w) ^ (α - 1) = ((M : ℝ) * s) ^ (N - M) / w ^ (N - M) := by
    have hα1 : α - 1 = ((N - M : ℕ) : ℝ) := by
      dsimp only [α]; exact_mod_cast (by omega : ((N - M + 1 : ℕ) : ℤ) - 1 = (N - M : ℕ))
    rw [hα1, Real.rpow_natCast, div_pow]
  have hpow_β : ((w - (M : ℝ) * s) / w) ^ (β - 1) =
      (w - (M : ℝ) * s) ^ (β - 1) / w ^ (M - 2) := by
    have hβ1 : β - 1 = ((M - 2 : ℕ) : ℝ) := by
      dsimp only [β]; exact_mod_cast (by omega : ((M - 1 : ℕ) : ℤ) - 1 = (M - 2 : ℕ))
    rw [hβ1, Real.rpow_natCast, Real.rpow_natCast, div_pow]
  have hpow_w : w ^ (N - 1) = w ^ (N - M) * w ^ (M - 2) * w := by
    have hexp : N - 1 = (N - M) + (M - 2) + 1 := by omega
    conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
  have hexp_split : Real.exp (-(1 * w)) =
      Real.exp (-((M : ℝ) * s)) * Real.exp (-(w - (M : ℝ) * s)) := by
    rw [one_mul, ← Real.exp_add]
    congr 1
    ring
  rw [betaPDFReal, ite_eq_left h01, h1sub, hpow_α, hpow_β,
    TauCeti.Probability.gammaPDFReal_nat_eq hN1 hw_pos.le, one_pow,
    ProbabilityTheory.beta, hαβ, hgamN, hpow_w, hexp_split]
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hfac : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hGα, hGβ, hw_pos.ne', hfac]

/-- Explicit Mellin convolution integral identity (`L1422–1448`): for `2 ≤ M ≤ N` and `0 < s`,
the Mellin convolution of `f_{Beta(N - M + 1, M - 1)}` and `f_{Gamma(N, 1)}` equals
`f_{Gamma(N - M + 1, M)}(s)`. -/
theorem mellinConvolution_beta_gamma_exp {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    {s : ℝ} (hs : 0 < s) :
    ∫ w in Set.Ioi ((M : ℝ) * s),
      (betaPDFReal ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) ((M : ℝ) * s / w) * (M : ℝ)) *
        gammaPDFReal (N : ℝ) 1 w / w =
      gammaPDFReal ((N - M + 1 : ℕ) : ℝ) (M : ℝ) s := by
  let α : ℝ := ((N - M + 1 : ℕ) : ℝ)
  let β : ℝ := ((M - 1 : ℕ) : ℝ)
  have hβ : 0 < β := Nat.cast_pos.mpr (by omega)
  let F : ℝ → ℝ := fun w ↦
    (betaPDFReal α β ((M : ℝ) * s / w) * (M : ℝ)) * gammaPDFReal (N : ℝ) 1 w / w
  have htrans : ∫ w in Set.Ioi ((M : ℝ) * s), F w =
      ∫ r in Set.Ioi (0 : ℝ), F (r + (M : ℝ) * s) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ ((M : ℝ) * s),
      ← integral_indicator measurableSet_Ioi]
    congr 1
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (by linarith : (M : ℝ) * s < r + (M : ℝ) * s), indicator_of_mem hr]
    · rw [indicator_of_notMem (by linarith : ¬ ((M : ℝ) * s < r + (M : ℝ) * s)),
        indicator_of_notMem hr]
  let C : ℝ := (M : ℝ) * ((M : ℝ) * s) ^ (N - M) * Real.exp (-((M : ℝ) * s)) /
    (Real.Gamma α * Real.Gamma β)
  have hcongr : Set.EqOn (fun r ↦ F (r + (M : ℝ) * s))
      (fun r ↦ C * (r ^ (β - 1) * Real.exp (-r))) (Set.Ioi (0 : ℝ)) := fun r hr ↦ by
    simpa only [F, C, add_sub_cancel_right] using
      mellinConvolution_integrand_eq hM hMN hs (w := r + (M : ℝ) * s)
        (by linarith [Set.mem_Ioi.mp hr])
  rw [show (∫ w in Set.Ioi ((M : ℝ) * s),
      (betaPDFReal α β ((M : ℝ) * s / w) * (M : ℝ)) * gammaPDFReal (N : ℝ) 1 w / w) =
      ∫ w in Set.Ioi ((M : ℝ) * s), F w from rfl,
    htrans, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hint_gamma : ∫ r in Set.Ioi (0 : ℝ), r ^ (β - 1) * Real.exp (-r) = Real.Gamma β := by
    simpa only [one_mul, one_div, inv_one, Real.one_rpow] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi hβ one_pos
  have hGα : Real.Gamma α = ((N - M).factorial : ℝ) := by
    dsimp only [α]; rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  rw [hint_gamma, TauCeti.Probability.gammaPDFReal_nat_eq (Nat.succ_pos _) hs.le]
  dsimp only [C]
  rw [hGα, Nat.succ_sub_one, mul_pow, pow_succ']
  field_simp [(Real.Gamma_pos_of_pos hβ).ne']

/-- Full positive-half-line Mellin convolution integral identity (`L1425`): for `2 ≤ M ≤ N` and
`0 < s`, extending the lower limit to `0` preserves the integral. -/
theorem mellinConvolution_beta_gamma_exp_Ioi_zero {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N)
    {s : ℝ} (hs : 0 < s) :
    ∫ w in Set.Ioi (0 : ℝ),
      (betaPDFReal ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ) ((M : ℝ) * s / w) * (M : ℝ)) *
        gammaPDFReal (N : ℝ) 1 w / w =
      gammaPDFReal ((N - M + 1 : ℕ) : ℝ) (M : ℝ) s := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hMs : 0 < (M : ℝ) * s := mul_pos hM0 hs
  let α : ℝ := ((N - M + 1 : ℕ) : ℝ)
  let β : ℝ := ((M - 1 : ℕ) : ℝ)
  have hβ : 0 < β := Nat.cast_pos.mpr (by omega)
  let f : ℝ → ℝ := fun w ↦
    (betaPDFReal α β ((M : ℝ) * s / w) * (M : ℝ)) * gammaPDFReal (N : ℝ) 1 w / w
  have hzero : ∀ w ∈ Set.Ioc (0 : ℝ) ((M : ℝ) * s), f w = 0 := fun w hw ↦ by
    have hle : 1 ≤ (M : ℝ) * s / w := (one_le_div hw.1).mpr hw.2
    simp [f, betaPDFReal, not_lt.mpr hle]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) ((M : ℝ) * s) ∪ Set.Ioi ((M : ℝ) * s) :=
    (Set.Ioc_union_Ioi_eq_Ioi hMs.le).symm
  have hInt_Ioc : IntegrableOn f (Set.Ioc (0 : ℝ) ((M : ℝ) * s)) volume :=
    integrableOn_zero.congr_fun (fun w hw ↦ (hzero w hw).symm) measurableSet_Ioc
  have hInt_Ioi : IntegrableOn f (Set.Ioi ((M : ℝ) * s)) volume := by
    let C : ℝ := (M : ℝ) * ((M : ℝ) * s) ^ (N - M) * Real.exp (-((M : ℝ) * s)) /
      (Real.Gamma α * Real.Gamma β)
    have hint0 : IntegrableOn (fun r : ℝ ↦ C * (r ^ (β - 1) * Real.exp (-r)))
        (Set.Ioi 0) volume :=
      ((Real.GammaIntegral_convergent hβ).congr_fun (fun r _ ↦ mul_comm _ _)
        measurableSet_Ioi).const_mul C
    have hi := ((integrable_indicator_iff measurableSet_Ioi).mpr hint0).comp_sub_right
      ((M : ℝ) * s)
    have hind : (fun w : ℝ ↦ (Set.Ioi ((M : ℝ) * s)).indicator
          (fun w ↦ C * ((w - (M : ℝ) * s) ^ (β - 1) * Real.exp (-(w - (M : ℝ) * s)))) w) =
        fun t ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun r ↦ C * (r ^ (β - 1) * Real.exp (-r))) (t - (M : ℝ) * s) := funext fun w ↦ by
      by_cases hw : (M : ℝ) * s < w <;> simp [hw, sub_pos]
    rw [← hind] at hi
    have hint_shift : IntegrableOn (fun w : ℝ ↦ C * ((w - (M : ℝ) * s) ^ (β - 1) *
        Real.exp (-(w - (M : ℝ) * s)))) (Set.Ioi ((M : ℝ) * s)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mp hi
    exact hint_shift.congr_fun (fun w hw ↦ by
        simpa only [f, C, α, β] using (mellinConvolution_integrand_eq hM hMN hs hw).symm)
      measurableSet_Ioi
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hInt_Ioc hInt_Ioi,
    setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero, zero_add]
  exact mellinConvolution_beta_gamma_exp hM hMN hs

private noncomputable def relMaxMinSpacingPDF (M N : ℕ) (s : ℝ) : ℝ :=
  if s ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)) then
    ((N - 1).choose (M - 1) : ℝ) * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) * s) ^ (N - M) *
      (1 - (M : ℝ) * s) ^ (M - 2)
  else 0

private theorem measurable_relMaxMinSpacingPDF (M N : ℕ) :
    Measurable (relMaxMinSpacingPDF M N) := by
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact (measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)).mul
    ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _)

private theorem betaMeasure_map_inv_mul {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    (betaMeasure ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ)).map (fun x : ℝ ↦ (M : ℝ)⁻¹ * x) =
      volume.withDensity fun s ↦ ENNReal.ofReal (relMaxMinSpacingPDF M N s) := by
  let α : ℝ := ((N - M + 1 : ℕ) : ℝ)
  let β : ℝ := ((M - 1 : ℕ) : ℝ)
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hinv_pos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hM0
  have hT : Measurable fun x : ℝ ↦ (M : ℝ)⁻¹ * x := measurable_const_mul (M : ℝ)⁻¹
  let F : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((M : ℝ) * betaPDFReal α β ((M : ℝ) * s))
  have hF_meas : Measurable F := ((measurable_const_mul (M : ℝ)).comp
    ((measurable_betaPDFReal α β).comp (measurable_const_mul (M : ℝ)))).ennreal_ofReal
  have hmap_with : (betaMeasure α β).map (fun x : ℝ ↦ (M : ℝ)⁻¹ * x) = volume.withDensity F := by
    ext A hA
    rw [Measure.map_apply hT hA, betaMeasure, withDensity_apply _ (hT hA), withDensity_apply _ hA]
    have hfactor : ∀ x : ℝ, betaPDF α β x = ENNReal.ofReal (M : ℝ)⁻¹ * F ((M : ℝ)⁻¹ * x) :=
      fun x ↦ by
        simp only [F]
        rw [← ENNReal.ofReal_mul hinv_pos.le, betaPDF, ← mul_assoc, inv_mul_cancel₀ hM0.ne',
          one_mul, ← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul]
    calc
      ∫⁻ x in ((M : ℝ)⁻¹ * ·) ⁻¹' A, betaPDF α β x
          = ∫⁻ x in ((M : ℝ)⁻¹ * ·) ⁻¹' A, ENNReal.ofReal (M : ℝ)⁻¹ * F ((M : ℝ)⁻¹ * x) :=
            setLIntegral_congr_fun (hT hA) (fun x _ ↦ hfactor x)
      _ = ENNReal.ofReal (M : ℝ)⁻¹ * ∫⁻ x in ((M : ℝ)⁻¹ * ·) ⁻¹' A, F ((M : ℝ)⁻¹ * x) :=
          lintegral_const_mul _ (hF_meas.comp hT)
      _ = ENNReal.ofReal (M : ℝ)⁻¹ * ∫⁻ y in A, F y ∂(volume.map ((M : ℝ)⁻¹ * ·)) := by
          rw [setLIntegral_map hA hF_meas hT]
      _ = ∫⁻ y in A, F y := by
          rw [Real.map_volume_mul_left hinv_pos.ne', setLIntegral_smul_measure, smul_eq_mul,
            ← mul_assoc, inv_inv, abs_of_pos hM0, ← ENNReal.ofReal_mul hinv_pos.le,
            inv_mul_cancel₀ hM0.ne', ENNReal.ofReal_one, one_mul]
  rw [hmap_with]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := (volume : Measure ℝ).ae_ne 0
  have hneM : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 / (M : ℝ) :=
    (volume : Measure ℝ).ae_ne (1 / (M : ℝ))
  filter_upwards [hne0, hneM] with s hs0 hsM
  dsimp only [F]
  congr 1
  have hchoose : 1 / ProbabilityTheory.beta α β =
      ((N - 1).choose (M - 1) : ℝ) * ((M : ℝ) - 1) := by
    have hαβ : α + β = (N : ℝ) := by
      dsimp only [α, β]; exact_mod_cast (by omega : (N - M + 1) + (M - 1) = N)
    have hΓN : Real.Gamma (N : ℝ) = ((N - 1).factorial : ℝ) := by
      have hN_eq : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hN1).symm
      rw [hN_eq, Real.Gamma_nat_eq_factorial]
    have hΓα : Real.Gamma α = ((N - M).factorial : ℝ) := by
      dsimp only [α]; rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    have hΓβ : Real.Gamma β = ((M - 2).factorial : ℝ) := by
      dsimp only [β]
      have hM_eq : ((M - 1 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : M - 1 = (M - 2) + 1)
      rw [hM_eq, Real.Gamma_nat_eq_factorial]
    have hbin := Nat.choose_mul_factorial_mul_factorial (by omega : M - 1 ≤ N - 1)
    rw [show (N - 1) - (M - 1) = N - M by omega] at hbin
    have hbinR : ((N - 1).choose (M - 1) : ℝ) * ((M - 1).factorial : ℝ) *
        ((N - M).factorial : ℝ) = ((N - 1).factorial : ℝ) := by exact_mod_cast hbin
    have hMfac : ((M - 1).factorial : ℝ) = ((M : ℝ) - 1) * ((M - 2).factorial : ℝ) := by
      rw [show M - 1 = (M - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      congr 1
      exact_mod_cast (by omega : (M - 2) + 1 = M - 1)
    rw [ProbabilityTheory.beta, hαβ, hΓN, hΓα, hΓβ, one_div_div]
    have hfac1 : ((N - M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((M - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hbinR, hMfac]
    field_simp [hfac1, hfac2]
  by_cases hs_mem : s ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ))
  · have hs_oo : 0 < (M : ℝ) * s ∧ (M : ℝ) * s < 1 :=
      ⟨mul_pos hM0 (lt_of_le_of_ne hs_mem.1 hs0.symm),
        (lt_div_iff₀' hM0).mp (lt_of_le_of_ne hs_mem.2 hsM)⟩
    rw [relMaxMinSpacingPDF, ite_eq_left hs_mem, betaPDFReal, ite_eq_left hs_oo, hchoose]
    have hα1 : α - 1 = ((N - M : ℕ) : ℝ) := by
      dsimp only [α]; exact_mod_cast (by omega : ((N - M + 1 : ℕ) : ℤ) - 1 = (N - M : ℕ))
    have hβ1 : β - 1 = ((M - 2 : ℕ) : ℝ) := by
      dsimp only [β]; exact_mod_cast (by omega : ((M - 1 : ℕ) : ℤ) - 1 = (M - 2 : ℕ))
    rw [hα1, hβ1, Real.rpow_natCast, Real.rpow_natCast]
    ring
  · have hs_not_oo : ¬ (0 < (M : ℝ) * s ∧ (M : ℝ) * s < 1) := fun h ↦ hs_mem
      ⟨(mul_pos_iff_of_pos_left hM0).mp h.1 |>.le, ((lt_div_iff₀' hM0).mpr h.2).le⟩
    rw [relMaxMinSpacingPDF, ite_eq_right hs_mem, betaPDFReal, ite_eq_right hs_not_oo, mul_zero]

private theorem hasLaw_relMaxMinSpacing_exp_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ}
    (hindep : iIndepFun T P) (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω)))
      (volume.withDensity fun s ↦ ENNReal.ofReal (relMaxMinSpacingPDF M N s)) P := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hmul := hasLaw_mul_relMaxMinSpacing_exp hM hMN hindep hlaw
  have hfun : (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) =
      (fun x : ℝ ↦ (M : ℝ)⁻¹ * x) ∘
        fun ω ↦ (M : ℝ) * relMaxMinSpacing M N (walkPos (fun j ↦ T j ω)) := by
    funext ω; simp [hM0.ne']
  have hsc : HasLaw (fun x : ℝ ↦ (M : ℝ)⁻¹ * x)
      (volume.withDensity fun s ↦ ENNReal.ofReal (relMaxMinSpacingPDF M N s))
      (betaMeasure ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ)) :=
    ⟨(measurable_const_mul _).aemeasurable, betaMeasure_map_inv_mul hM hMN⟩
  rw [hfun]
  exact hsc.comp hmul

/-- For `2 ≤ M ≤ N` and i.i.d. rate-1 exponential gaps, `\widetilde{S}` admits a Lebesgue
density (`L649–654`). -/
theorem hasPDF_relMaxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasPDF (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) P :=
  hasPDF_of_map_eq_withDensity
    (aemeasurable_relMaxMinSpacing M N (aemeasurable_walkPos fun j ↦ (hlaw j).aemeasurable))
    _ (measurable_relMaxMinSpacingPDF M N).ennreal_ofReal.aemeasurable
    (hasLaw_relMaxMinSpacing_exp_withDensity hM hMN hindep hlaw).map_eq

/-- Equation `eq:density_Stilde` (`L650–654`): explicit PDF of `\widetilde{S}` for `2 ≤ M ≤ N`
and i.i.d. rate-1 exponential gaps. -/
theorem pdf_relMaxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    pdf (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) P =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (if s ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)) then
        ((N - 1).choose (M - 1) : ℝ) * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) * s) ^ (N - M) *
          (1 - (M : ℝ) * s) ^ (M - 2)
        else 0) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_relMaxMinSpacingPDF M N).ennreal_ofReal.aemeasurable
    (hasLaw_relMaxMinSpacing_exp_withDensity hM hMN hindep hlaw)

private noncomputable def canonicalExpPi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

private theorem iIndepFun_canonicalExpPi :
    iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) canonicalExpPi := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id

private theorem hasLaw_canonicalExpPi (j : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω j) (expMeasure 1) canonicalExpPi := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

private theorem identDistrib_unifOrderWalk_canonical {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {U : Fin (N - 1) → Ω' → ℝ}
    (hindepU : iIndepFun U P')
    (hlawU : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P') :
    IdentDistrib (fun ω ↦ maxMinSpacing M N (unifOrderWalk N U ω))
      (fun ω : ℕ → ℝ ↦ relMaxMinSpacing M N (walkPos ω)) P' canonicalExpPi :=
  identDistrib_relMaxMinSpacing_unifOrderWalk hM hMN iIndepFun_canonicalExpPi
    hasLaw_canonicalExpPi hindepU hlawU

/-- Remark `rmk:unif` (`L687–692`): for `2 ≤ M ≤ N`, `M` times the max-min spacing of `N - 1`
i.i.d. `Uniform(0, 1)` order statistics bordered by `0` and `1` has law
`Beta(N - M + 1, M - 1)`. -/
theorem hasLaw_mul_maxMinSpacing_unifOrderWalk {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {U : Fin (N - 1) → Ω' → ℝ}
    (hindepU : iIndepFun U P')
    (hlawU : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P') :
    HasLaw (fun ω ↦ (M : ℝ) * maxMinSpacing M N (unifOrderWalk N U ω))
      (betaMeasure ((N - M + 1 : ℕ) : ℝ) ((M - 1 : ℕ) : ℝ)) P' := by
  have hid := (identDistrib_unifOrderWalk_canonical (by omega) hMN hindepU hlawU).comp
    (measurable_const_mul (M : ℝ))
  have hcan := hasLaw_mul_relMaxMinSpacing_exp hM hMN iIndepFun_canonicalExpPi hasLaw_canonicalExpPi
  exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hcan.map_eq⟩

/-- Remark `rmk:unif` (`L691`): the max-min spacing of `N - 1` i.i.d. `Uniform(0, 1)` order
statistics bordered by `0` and `1` has a Lebesgue density for `2 ≤ M ≤ N`. -/
theorem hasPDF_maxMinSpacing_unifOrderWalk {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {U : Fin (N - 1) → Ω' → ℝ} (hindepU : iIndepFun U P')
    (hlawU : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P') :
    HasPDF (fun ω ↦ maxMinSpacing M N (unifOrderWalk N U ω)) P' := by
  have hid := identDistrib_unifOrderWalk_canonical (by omega) hMN hindepU hlawU
  have hpdf := hasPDF_relMaxMinSpacing_exp hM hMN iIndepFun_canonicalExpPi hasLaw_canonicalExpPi
  rw [hasPDF_iff_of_aemeasurable hid.aemeasurable_fst, hid.map_eq]
  rw [hasPDF_iff] at hpdf
  exact hpdf.2

/-- Remark `rmk:unif` (`L691`): the max-min spacing of `N - 1` i.i.d. `Uniform(0, 1)` order
statistics bordered by `0` and `1` has density `\eqref{eq:density_Stilde}`. -/
theorem pdf_maxMinSpacing_unifOrderWalk {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) {U : Fin (N - 1) → Ω' → ℝ} (hindepU : iIndepFun U P')
    (hlawU : ∀ j, HasLaw (U j) (TauCeti.Probability.uniformMeasure 0 1) P') :
    pdf (fun ω ↦ maxMinSpacing M N (unifOrderWalk N U ω)) P' =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (if s ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)) then
        ((N - 1).choose (M - 1) : ℝ) * (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) * s) ^ (N - M) *
          (1 - (M : ℝ) * s) ^ (M - 2)
        else 0) := by
  have hid := identDistrib_unifOrderWalk_canonical (by omega) hMN hindepU hlawU
  have heq : pdf (fun ω ↦ maxMinSpacing M N (unifOrderWalk N U ω)) P' =
      pdf (fun ω : ℕ → ℝ ↦ relMaxMinSpacing M N (walkPos ω)) canonicalExpPi := by
    simp only [pdf_def, hid.map_eq]
  rw [heq]
  exact pdf_relMaxMinSpacing_exp hM hMN iIndepFun_canonicalExpPi hasLaw_canonicalExpPi

/-! ### Moments, variances, and boundary remarks (`L658–663`, `L693–701`) -/

/-- Mean of `S^*` (`L659`): `\mathbb{E}[S^*] = (N - M + 1) / M` for `1 ≤ M ≤ N`. -/
theorem integral_maxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    ∫ ω, maxMinSpacing M N (walkPos (fun j ↦ T j ω)) ∂P =
      ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) := by
  have hα : (0 : ℝ) < ((N - M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [(hasLaw_maxMinSpacing_exp hM hMN hindep hlaw).integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure hα hr]
  congr 1
  exact_mod_cast (by omega : ((N - M + 1 : ℕ) : ℤ) = (N : ℤ) - (M : ℤ) + 1)

/-- Variance of `S^*` (`L660`): `\mathrm{Var}(S^*) = (N - M + 1) / M^2` for
`1 ≤ M ≤ N`. -/
theorem variance_maxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    variance (fun ω ↦ maxMinSpacing M N (walkPos (fun j ↦ T j ω))) P =
      ((N : ℝ) - (M : ℝ) + 1) / (M : ℝ) ^ 2 := by
  have hα : (0 : ℝ) < ((N - M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [(hasLaw_maxMinSpacing_exp hM hMN hindep hlaw).variance_eq,
    TauCeti.Probability.variance_id_gammaMeasure hα hr]
  congr 1
  exact_mod_cast (by omega : ((N - M + 1 : ℕ) : ℤ) = (N : ℤ) - (M : ℤ) + 1)

private theorem relMaxMinSpacing_one_ae_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {T : ℕ → Ω → ℝ} (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    (fun ω ↦ relMaxMinSpacing 1 N (walkPos (fun j ↦ T j ω))) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  filter_upwards [ae_forall_pos_exp hlaw] with ω hω
  have hpos : 0 < walkPos (fun j ↦ T j ω) N - walkPos (fun j ↦ T j ω) 0 :=
    sub_pos.mpr (strictMono_walkPos hω hN)
  rw [relMaxMinSpacing_def, maxMinSpacing_one hN, div_self hpos.ne']

/-- Mean of `\widetilde{S}` (`L661`): `\mathbb{E}[\widetilde{S}] = (N - M + 1) / (M N)` for
`1 ≤ M ≤ N`. -/
theorem integral_relMaxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    ∫ ω, relMaxMinSpacing M N (walkPos (fun j ↦ T j ω)) ∂P =
      ((N : ℝ) - (M : ℝ) + 1) / ((M : ℝ) * (N : ℝ)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_or_lt_of_le hM with rfl | hM2
  · rw [integral_congr_ae (relMaxMinSpacing_one_ae_eq_one hMN hlaw), integral_const,
      probReal_univ, smul_eq_mul, mul_one]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
    ring
  · have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hα : (0 : ℝ) < ((N - M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hβ : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) =
        fun ω ↦ (M : ℝ)⁻¹ * ((M : ℝ) * relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) := by
      funext ω; simp [hM0.ne']
    rw [hmul, integral_const_mul,
      (hasLaw_mul_relMaxMinSpacing_exp hM2 hMN hindep hlaw).integral_eq,
      TauCeti.Probability.integral_id_betaMeasure hα hβ]
    have hα_eq : ((N - M + 1 : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
      exact_mod_cast (by omega : ((N - M + 1 : ℕ) : ℤ) = (N : ℤ) - (M : ℤ) + 1)
    have hαβ_eq : ((N - M + 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : (N - M + 1) + (M - 1) = N)
    rw [hαβ_eq, hα_eq]
    ring

/-- Variance of `\widetilde{S}` (`L662`):
`\mathrm{Var}(\widetilde{S}) = (M - 1)(N - M + 1) / (M^2 N^2 (N + 1))` for
`1 ≤ M ≤ N`. -/
theorem variance_relMaxMinSpacing_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    variance (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) P =
      ((M : ℝ) - 1) * ((N : ℝ) - (M : ℝ) + 1) /
        ((M : ℝ) ^ 2 * (N : ℝ) ^ 2 * ((N : ℝ) + 1)) := by
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_or_lt_of_le hM with rfl | hM2
  · rw [(hasLaw_dirac_of_ae_eq (relMaxMinSpacing_one_ae_eq_one hMN hlaw)).variance_eq,
      variance_dirac]
    simp
  · have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hα : (0 : ℝ) < ((N - M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hβ : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (fun ω ↦ relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) =
        fun ω ↦ (M : ℝ)⁻¹ * ((M : ℝ) * relMaxMinSpacing M N (walkPos (fun j ↦ T j ω))) := by
      funext ω; simp [hM0.ne']
    rw [hmul, variance_const_mul,
      (hasLaw_mul_relMaxMinSpacing_exp hM2 hMN hindep hlaw).variance_eq,
      TauCeti.Probability.variance_id_betaMeasure hα hβ]
    have hα_eq : ((N - M + 1 : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
      exact_mod_cast (by omega : ((N - M + 1 : ℕ) : ℤ) = (N : ℤ) - (M : ℤ) + 1)
    have hβ_eq : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      exact_mod_cast (by omega : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1)
    have hαβ_eq : ((N - M + 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : (N - M + 1) + (M - 1) = N)
    rw [hαβ_eq, hα_eq, hβ_eq]
    field_simp [hM0.ne']

/-- Boundary remark `M = 1` (`L698`): `S^* = P_N - P_0 = ∑_{j < N} T_j`. -/
theorem maxMinSpacing_one_walkPos {N : ℕ} (hN : 1 ≤ N) (t : ℕ → ℝ) :
    maxMinSpacing 1 N (walkPos t) = ∑ j ∈ Finset.range N, t j := by
  rw [maxMinSpacing_one hN, walkPos_zero, sub_zero, walkPos_def]

/-- Boundary remark `M = 1` (`L698`): for `M = 1 ≤ N`, `S^*` has law `Gamma(N, 1)`. -/
theorem hasLaw_maxMinSpacing_exp_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ maxMinSpacing 1 N (walkPos (fun j ↦ T j ω)))
      (gammaMeasure (N : ℝ) 1) P := by
  have hN_eq : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
  simpa [hN_eq] using hasLaw_maxMinSpacing_exp le_rfl hN hindep hlaw

/-- Boundary remark `M = N` (`L699`): `S^* = \min_{0 ≤ j < N} T_j`. -/
theorem maxMinSpacing_self_walkPos {N : ℕ} (hN : 1 ≤ N) (t : ℕ → ℝ) :
    maxMinSpacing N N (walkPos t) =
      (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun j ↦ t j.1 := by
  rw [maxMinSpacing_self hN]
  refine congrArg _ (funext fun j ↦ ?_)
  rw [walkPos_succ, add_sub_cancel_left]

/-- Boundary remark `M = N` (`L699`): for `M = N ≥ 1`, `S^*` has law `Exp(N)`. -/
theorem hasLaw_maxMinSpacing_exp_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P)
    (hlaw : ∀ j, HasLaw (T j) (expMeasure 1) P) :
    HasLaw (fun ω ↦ maxMinSpacing N N (walkPos (fun j ↦ T j ω)))
      (expMeasure (N : ℝ)) P := by
  simpa [expMeasure] using hasLaw_maxMinSpacing_exp hN le_rfl hindep hlaw

end Papers.arxiv_2606_04837
