module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ansari, "Couplings with prescribed
   maxima: A short proof of the quasi-copula characterization", arXiv:2610.30642,
   https://arxiv.org/abs/2610.30642. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Papers.arxiv_2610_30642.QuantileCoupling
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Basic

/-!
# Couplings with Prescribed Marginals and Maximum Distribution

This module formalizes Section 2 (Theorem 1, ), Section 3 (Corollary 2,
), the increment characterization  in Section 4, and the
constructive proof in Section 6 of Jonathan Ansari, *Couplings with prescribed maxima: A short proof
of the quasi-copula characterization*, `arXiv:2610.30642`.

## Main declarations

* `Papers.arxiv_2610_30642.maxCouplingSet`: the set `Π_max(μ₁, …, μ_d; γ)` of probability
  measures on `ℝ^d` with marginal distributions `μ₁, …, μ_d` and pushforward maximum law `γ`.
* `Papers.arxiv_2610_30642.couplings_with_prescribed_maximum`: Theorem 1,
  characterizing the existence of a random vector `(X₁, …, X_d)` with `X_i ~ F_i` and
  `max_i X_i ~ G` by `G(t) ≤ F_i(t)` and `μ_G ≤ ∑_{i=1}^d μ_{F_i}`.
* `Papers.arxiv_2610_30642.maxCouplingSet_nonempty_iff`: Corollary 2,
  characterizing nonemptiness of `Π_max(μ₁, …, μ_d; γ)`.
* `Papers.arxiv_2610_30642.measure_le_sum_iff_forall_lt_increment_le`: equivalence between
  `μ_G ≤ ∑_{i=1}^d μ_{F_i}` and `G(t) - G(s) ≤ ∑_{i=1}^d (F_i(t) - F_i(s))` for all `s < t`.

## Source correspondence

* Section 2, Theorem 1 and Section 6 in
  `Quasi_Copulas.tex`:
  `Papers.arxiv_2610_30642.couplings_with_prescribed_maximum`.
* Section 3, Corollary 2 in `Quasi_Copulas.tex`:
  `Papers.arxiv_2610_30642.maxCouplingSet`,
  `Papers.arxiv_2610_30642.maxCouplingSet_nonempty_iff`.
* Section 4, Display  in `Quasi_Copulas.tex`:
  `Papers.arxiv_2610_30642.measure_le_sum_iff_forall_lt_increment_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2610_30642

/-- The set `Π_max(μ₁, …, μ_d; γ)` of probability measures `π` on `Fin d → ℝ` having marginal
laws `μ_i` and pushforward maximum distribution `γ` (, display equation). -/
def maxCouplingSet {d : ℕ} [NeZero d] (μ : Fin d → Measure ℝ) (γ : Measure ℝ) :
    Set (Measure (Fin d → ℝ)) :=
  {π | IsProbabilityMeasure π ∧ TauCeti.Measure.IsMultiCoupling π μ ∧
    π.map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i) = γ}

/-- Definitional unfolding of `maxCouplingSet`. -/
theorem maxCouplingSet_def {d : ℕ} [NeZero d] (μ : Fin d → Measure ℝ) (γ : Measure ℝ) :
    maxCouplingSet μ γ =
      {π | IsProbabilityMeasure π ∧ TauCeti.Measure.IsMultiCoupling π μ ∧
        π.map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i) = γ} := (rfl)

/-- Membership criterion for `maxCouplingSet`. -/
@[simp, grind =]
theorem mem_maxCouplingSet_iff {d : ℕ} [NeZero d] (μ : Fin d → Measure ℝ) (γ : Measure ℝ)
    (π : Measure (Fin d → ℝ)) :
    π ∈ maxCouplingSet μ γ ↔
      IsProbabilityMeasure π ∧ TauCeti.Measure.IsMultiCoupling π μ ∧
        π.map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i) = γ := Iff.rfl

section ProofOfTheorem1

private lemma sup'_measurable {d : ℕ} [NeZero d] :
    Measurable (fun x : Fin d → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i) := by
  have heq : (fun x : Fin d → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i) =
      fun x ↦ ⨆ i : Fin d, x i := by
    ext x
    exact le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Finite.bddAbove_range _) i)
      (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i))
  rw [heq]
  exact Measurable.iSup fun i ↦ measurable_pi_apply i

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_eq_of_le_of_univ_eq {μ ν : Measure ℝ} [IsFiniteMeasure ν]
    (hle : μ ≤ ν) (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  ext s hs
  refine le_antisymm (hle s) ?_
  have h1 : μ s + μ sᶜ = ν s + ν sᶜ := by
    rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self,
      ← measure_union disjoint_compl_right hs.compl, Set.union_compl_self, huniv]
  have hμs : μ s ≠ ⊤ := ((hle s).trans_lt (measure_lt_top ν s)).ne
  have hμsc : μ sᶜ ≠ ⊤ := ((hle sᶜ).trans_lt (measure_lt_top ν sᶜ)).ne
  have hνs : ν s ≠ ⊤ := measure_ne_top ν s
  have hνsc : ν sᶜ ≠ ⊤ := measure_ne_top ν sᶜ
  have hreal : (μ s).toReal + (μ sᶜ).toReal = (ν s).toReal + (ν sᶜ).toReal := by
    rw [← ENNReal.toReal_add hμs hμsc, ← ENNReal.toReal_add hνs hνsc, h1]
  have hsc_le : (μ sᶜ).toReal ≤ (ν sᶜ).toReal := ENNReal.toReal_mono hνsc (hle sᶜ)
  have hs_ge : (ν s).toReal ≤ (μ s).toReal := by linarith
  calc ν s = ENNReal.ofReal (ν s).toReal := (ENNReal.ofReal_toReal hνs).symm
    _ ≤ ENNReal.ofReal (μ s).toReal := ENNReal.ofReal_le_ofReal hs_ge
    _ = μ s := ENNReal.ofReal_toReal hμs

/-- Step 1 of Theorem 1: Radon–Nikodym subprobability decomposition `ν_i ≤ μ_i` with
`∑_{i=1}^d ν_i = γ`. -/
private lemma exists_subprob_allocation {d : ℕ} (μ : Fin d → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (γ : Measure ℝ) [IsFiniteMeasure γ]
    (hdom : γ ≤ Finset.univ.sum μ) :
    ∃ ν : Fin d → Measure ℝ,
      (∀ i, ν i ≤ μ i) ∧ Finset.univ.sum ν = γ := by
  let lam : Measure ℝ := Finset.univ.sum μ
  have hac : γ ≪ lam := Measure.absolutelyContinuous_of_le hdom
  let h : ℝ → ℝ≥0∞ := fun x ↦ min (γ.rnDeriv lam x) 1
  have hh_meas : Measurable h := (Measure.measurable_rnDeriv γ lam).min measurable_const
  have hae_le : γ.rnDeriv lam ≤ᵐ[lam] 1 := Measure.rnDeriv_le_one_of_le hdom
  have hae_eq : h =ᵐ[lam] γ.rnDeriv lam := by
    filter_upwards [hae_le] with x hx
    exact min_eq_left hx
  refine ⟨fun i ↦ (μ i).withDensity h, fun i B ↦ ?_, ?_⟩
  · rw [withDensity_apply' h B]
    calc ∫⁻ x in B, h x ∂μ i
        ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂μ i := lintegral_mono_ae (ae_of_all _ fun x ↦ min_le_right _ _)
      _ = μ i B := by simp
  · have hsum : (Finset.univ.sum fun i ↦ (μ i).withDensity h) = lam.withDensity h := by
      ext B hB
      simp only [lam, finset_sum_measure_apply, withDensity_apply _ hB]
      have hlin : ∀ s : Finset (Fin d),
          (∑ i ∈ s, ∫⁻ x in B, h x ∂μ i) = ∫⁻ x in B, h x ∂(∑ i ∈ s, μ i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha, Measure.restrict_add, lintegral_add_measure, ih]
      exact hlin Finset.univ
    rw [hsum, withDensity_congr_ae hae_eq, Measure.withDensity_rnDeriv_eq γ lam hac]

/-- Step 2 CDF inequality: for `0 ≤ p < 1`, if `ν ≤ μ`, `ν ≤ γ`, `ν univ = ofReal p`, and
`G(t) ≤ F(t)`, then `cdf β t ≤ cdf η t` where `β = (1 - p)⁻¹ • (γ - ν)` and
`η = (1 - p)⁻¹ • (μ - ν)`. -/
private lemma condCdf_le_of_cdf_le {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    (hGF : ∀ t, G t ≤ F t) {ν : Measure ℝ}
    (hνμ : ν ≤ hF.toStieltjesFunction.measure) (hνγ : ν ≤ hG.toStieltjesFunction.measure)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hν_univ : ν Set.univ = ENNReal.ofReal p) :
    let c : ℝ≥0∞ := ENNReal.ofReal ((1 - p)⁻¹)
    let β : Measure ℝ := c • (hG.toStieltjesFunction.measure - ν)
    let η : Measure ℝ := c • (hF.toStieltjesFunction.measure - ν)
    ∀ t : ℝ, cdf β t ≤ cdf η t := by
  intro c β η t
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  have : IsProbabilityMeasure hG.toStieltjesFunction.measure := hG.isProbabilityMeasure_measure
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  have hc_mul : c * ENNReal.ofReal (1 - p) = 1 := by
    simp only [c, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1p.le),
      inv_mul_cancel₀ h1p.ne', ENNReal.ofReal_one]
  have : IsProbabilityMeasure β := ⟨by
    simp only [β, smul_apply, smul_eq_mul,
      Measure.sub_apply MeasurableSet.univ hνγ, measure_univ, hν_univ]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0, hc_mul]; exact ENNReal.ofReal_one.symm⟩
  have : IsProbabilityMeasure η := ⟨by
    simp only [η, smul_apply, smul_eq_mul,
      Measure.sub_apply MeasurableSet.univ hνμ, measure_univ, hν_univ]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0, hc_mul]; exact ENNReal.ofReal_one.symm⟩
  rw [cdf_eq_real, cdf_eq_real]
  simp only [β, η, measureReal_def, smul_apply, smul_eq_mul,
    Measure.sub_apply measurableSet_Iic hνγ, Measure.sub_apply measurableSet_Iic hνμ]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr h1p.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1p.le)
  have hγ_sub : (hG.toStieltjesFunction.measure (Set.Iic t) - ν (Set.Iic t)).toReal =
      G t - ν.real (Set.Iic t) := by
    rw [ENNReal.toReal_sub_of_le (hνγ _) (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
      hG.cdf_measure]
    rfl
  have hμ_sub : (hF.toStieltjesFunction.measure (Set.Iic t) - ν (Set.Iic t)).toReal =
      F t - ν.real (Set.Iic t) := by
    rw [ENNReal.toReal_sub_of_le (hνμ _) (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
      hF.cdf_measure]
    rfl
  rw [hγ_sub, hμ_sub]
  linarith [hGF t]

/-- Pointwise CDF ordering `B ≤ A` implies inverse CDF ordering `genInvCdf A u ≤ genInvCdf B u`
for all `u ∈ (0, 1)`. -/
private lemma genInvCdf_le_of_cdf_le {A B : ℝ → ℝ} (hA : IsCdf A) (hB : IsCdf B)
    (hBA : ∀ t, B t ≤ A t) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    genInvCdf A u ≤ genInvCdf B u :=
  (hA.genInvCdf_le_iff hu0 hu1).mpr ((hB.le_apply_genInvCdf hu1).trans (hBA _))

/-- Step 2 conditional calculation for an index `i` with `p_i < 1` on
`Ω = (ℝ × Fin d) × ℝ` with `P = P₀.prod unitUniformMeasure`. -/
private lemma cond_step_of_lt_one {d : ℕ} {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    (hGF : ∀ t, G t ≤ F t) {P₀ : Measure (ℝ × Fin d)} [IsProbabilityMeasure P₀]
    {ν : Measure ℝ} (hνμ : ν ≤ hF.toStieltjesFunction.measure)
    (hνγ : ν ≤ hG.toStieltjesFunction.measure) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hν_univ : ν Set.univ = ENNReal.ofReal p) (i : Fin d)
    (hMJ_joint : ∀ {B : Set ℝ}, MeasurableSet B →
      (P₀.prod unitUniformMeasure) ({ω : (ℝ × Fin d) × ℝ | ω.1.1 ∈ B} ∩ {ω | ω.1.2 = i}) = ν B)
    (hM_law : (P₀.prod unitUniformMeasure).map (fun ω : (ℝ × Fin d) × ℝ ↦ ω.1.1) =
      hG.toStieltjesFunction.measure) :
    let P : Measure ((ℝ × Fin d) × ℝ) := P₀.prod unitUniformMeasure
    let c : ℝ≥0∞ := ENNReal.ofReal ((1 - p)⁻¹)
    let β : Measure ℝ := c • (hG.toStieltjesFunction.measure - ν)
    let η : Measure ℝ := c • (hF.toStieltjesFunction.measure - ν)
    let X : (ℝ × Fin d) × ℝ → ℝ := fun ω ↦
      if ω.1.2 = i then ω.1.1
      else genInvCdf (cdf η) (realDistributionalTransform (cdf β) ω.1.1 ω.2)
    (∀ᵐ ω ∂P, X ω ≤ ω.1.1) ∧ P.map X = hF.toStieltjesFunction.measure := by
  intro P c β η X
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let μ := hF.toStieltjesFunction.measure
  let γ := hG.toStieltjesFunction.measure
  have : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
  have : IsProbabilityMeasure γ := hG.isProbabilityMeasure_measure
  have : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.ofReal_lt_top⟩
  let M : (ℝ × Fin d) × ℝ → ℝ := fun ω ↦ ω.1.1
  let J : (ℝ × Fin d) × ℝ → Fin d := fun ω ↦ ω.1.2
  let V : (ℝ × Fin d) × ℝ → ℝ := fun ω ↦ ω.2
  have hM_meas : Measurable M := measurable_fst.comp measurable_fst
  have hJ_meas : Measurable J := measurable_snd.comp measurable_fst
  have hV_meas : Measurable V := measurable_snd
  have hV_law : P.map V = unitUniformMeasure := by
    change (P₀.prod unitUniformMeasure).map Prod.snd = unitUniformMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  let E : Set ((ℝ × Fin d) × ℝ) := {ω | J ω ≠ i}
  have hJi_meas : MeasurableSet {ω : (ℝ × Fin d) × ℝ | J ω = i} :=
    measurableSet_eq_fun hJ_meas measurable_const
  have hE_meas : MeasurableSet E := hJi_meas.compl
  have hJi_prob : P {ω | J ω = i} = ENNReal.ofReal p := by
    have heq : {ω : (ℝ × Fin d) × ℝ | J ω = i} =
        {ω | M ω ∈ (Set.univ : Set ℝ)} ∩ {ω | J ω = i} := by ext ω; simp
    rw [heq, hMJ_joint MeasurableSet.univ, hν_univ]
  have hE_prob : P E = ENNReal.ofReal (1 - p) := by
    change P {ω | J ω = i}ᶜ = ENNReal.ofReal (1 - p)
    rw [prob_compl_eq_one_sub hJi_meas, hJi_prob, ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
  let P_cond : Measure ((ℝ × Fin d) × ℝ) := c • P.restrict E
  have hc_mul : c * ENNReal.ofReal (1 - p) = 1 := by
    simp only [c, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1p.le),
      inv_mul_cancel₀ h1p.ne', ENNReal.ofReal_one]
  have hP_cond_prob : IsProbabilityMeasure P_cond := ⟨by
    simp only [P_cond, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hE_prob, hc_mul]⟩
  have hβ_prob : IsProbabilityMeasure β := ⟨by
    simp only [β, smul_apply, smul_eq_mul,
      Measure.sub_apply MeasurableSet.univ hνγ, measure_univ, hν_univ]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0, hc_mul]; exact ENNReal.ofReal_one.symm⟩
  have hη_prob : IsProbabilityMeasure η := ⟨by
    simp only [η, smul_apply, smul_eq_mul,
      Measure.sub_apply MeasurableSet.univ hνμ, measure_univ, hν_univ]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp0, hc_mul]; exact ENNReal.ofReal_one.symm⟩
  have hA_cdf : IsCdf (cdf η) := isCdf_cdf η
  have hB_cdf : IsCdf (cdf β) := isCdf_cdf β
  have hX_meas : Measurable X :=
    Measurable.ite hJi_meas hM_meas
      (hA_cdf.measurable_genInvCdf.comp
        ((measurable_realDistributionalTransform hB_cdf).comp (hM_meas.prodMk hV_meas)))
  have hM_cond : P_cond.map M = hB_cdf.toStieltjesFunction.measure := by
    have hβ_eq : hB_cdf.toStieltjesFunction.measure = β := by
      rw [hB_cdf.toStieltjesFunction_def]; exact measure_cdf β
    rw [hβ_eq]
    ext S hS
    rw [Measure.map_apply hM_meas hS]
    simp only [P_cond, β, smul_apply, smul_eq_mul, Measure.restrict_apply (hM_meas hS),
      Measure.sub_apply hS hνγ]
    congr 1
    have hpart : γ S = P {ω | M ω ∈ S} := by
      change hG.toStieltjesFunction.measure S = P (M ⁻¹' S)
      rw [← hM_law, Measure.map_apply hM_meas hS]
    have hunion : {ω : (ℝ × Fin d) × ℝ | M ω ∈ S} =
        ({ω | M ω ∈ S} ∩ {ω | J ω = i}) ∪ (M ⁻¹' S ∩ E) := by
      ext ω; simp only [mem_union, mem_inter_iff, mem_preimage, E, mem_ofPred_eq, ne_eq]; tauto
    have hdisj : Disjoint ({ω : (ℝ × Fin d) × ℝ | M ω ∈ S} ∩ {ω | J ω = i}) (M ⁻¹' S ∩ E) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [hpart, hunion, measure_union hdisj ((hM_meas hS).inter hE_meas), hMJ_joint hS,
      ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  have hE_prod : P E = P₀ {q : ℝ × Fin d | q.2 ≠ i} := by
    have hsetE : E = {q : ℝ × Fin d | q.2 ≠ i} ×ˢ (Set.univ : Set ℝ) := by ext ω; simp [E, J]
    rw [hsetE, Measure.prod_prod, measure_univ, mul_one]
  have hV_cond : P_cond.map V = unitUniformMeasure := by
    ext S hS
    rw [Measure.map_apply hV_meas hS]
    simp only [P_cond, smul_apply, smul_eq_mul, Measure.restrict_apply (hV_meas hS)]
    have hset : V ⁻¹' S ∩ E = {q : ℝ × Fin d | q.2 ≠ i} ×ˢ S := by ext ω; simp [V, E, J, and_comm]
    rw [hset, Measure.prod_prod, ← hE_prod, hE_prob, ← mul_assoc, hc_mul, one_mul]
  have hMV_cond : IndepFun M V P_cond := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    filter_upwards with _
    simp only [Kernel.const_apply, P_cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply ((hM_meas hS).inter (hV_meas hT)),
      Measure.restrict_apply (hM_meas hS), Measure.restrict_apply (hV_meas hT)]
    have h1 : (M ⁻¹' S ∩ V ⁻¹' T) ∩ E = {q : ℝ × Fin d | q.1 ∈ S ∧ q.2 ≠ i} ×ˢ T := by
      ext ω; simp only [mem_inter_iff, mem_preimage, Set.mem_prod, mem_ofPred_eq, M, V, J, E, ne_eq]
      tauto
    have h2 : M ⁻¹' S ∩ E = {q : ℝ × Fin d | q.1 ∈ S ∧ q.2 ≠ i} ×ˢ (Set.univ : Set ℝ) := by
      ext ω; simp [M, J, E]
    have h3 : V ⁻¹' T ∩ E = {q : ℝ × Fin d | q.2 ≠ i} ×ˢ T := by
      ext ω; simp [V, J, E, and_comm]
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      mul_one, ← hE_prod, hE_prob]
    calc c * (P₀ {q | q.1 ∈ S ∧ q.2 ≠ i} * unitUniformMeasure T)
        = (P₀ {q | q.1 ∈ S ∧ q.2 ≠ i} * unitUniformMeasure T) * (c * 1) := by ring
      _ = (P₀ {q | q.1 ∈ S ∧ q.2 ≠ i} * unitUniformMeasure T) *
            (c * (c * ENNReal.ofReal (1 - p))) := by
            rw [hc_mul]
      _ = c * P₀ {q | q.1 ∈ S ∧ q.2 ≠ i} *
            (c * (ENNReal.ofReal (1 - p) * unitUniformMeasure T)) := by
            ring
  obtain ⟨hW_cond, hBinv_cond⟩ :=
    randomized_quantile_coupling hB_cdf hM_meas hV_meas hM_cond hV_cond hMV_cond
  refine ⟨?_, ?_⟩
  · have haeW_cond : ∀ᵐ ω ∂P_cond,
        realDistributionalTransform (cdf β) (M ω) (V ω) ∈ Set.Ioo (0 : ℝ) 1 :=
      (ae_map_iff ((measurable_realDistributionalTransform hB_cdf).comp
        (hM_meas.prodMk hV_meas)).aemeasurable measurableSet_Ioo).mp
        (hW_cond ▸ ae_mem_Ioo_unitUniformMeasure)
    have hBA : ∀ t, cdf β t ≤ cdf η t :=
      condCdf_le_of_cdf_le hF hG hGF hνμ hνγ hp0 hp1 hν_univ
    have hae_le_cond : ∀ᵐ ω ∂P_cond, X ω ≤ M ω := by
      filter_upwards [haeW_cond, hBinv_cond] with ω hWω hBω
      by_cases hJi : J ω = i
      · simp [X, J, M, hJi]
      · simp only [X, J, M, hJi, ↓reduceIte]
        exact (genInvCdf_le_of_cdf_le hA_cdf hB_cdf hBA hWω.1 hWω.2).trans_eq hBω
    rw [ae_iff]
    have hsplit_bad : {ω | ¬ X ω ≤ M ω} = ({ω | ¬ X ω ≤ M ω} ∩ E) := by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, E, ne_eq]
      refine ⟨fun h ↦ ⟨h, fun hJi ↦ h (by simp [X, J, M, hJi])⟩, And.left⟩
    have hcond_zero : P_cond {ω | ¬ X ω ≤ M ω} = 0 := ae_iff.mp hae_le_cond
    simp only [P_cond, smul_apply, smul_eq_mul, Measure.restrict_apply' hE_meas] at hcond_zero
    rcases mul_eq_zero.mp hcond_zero with hc0 | hP0
    · exfalso
      have hpos : (0 : ℝ≥0∞) < c := ENNReal.ofReal_pos.mpr (inv_pos.mpr h1p)
      exact hpos.ne' hc0
    · rwa [hsplit_bad]
  · refine (map_eq_measure_iff_measureReal_Iic hF hX_meas).mpr fun t ↦ ?_
    let Y_alt : (ℝ × Fin d) × ℝ → ℝ := fun ω ↦
      genInvCdf (cdf η) (realDistributionalTransform (cdf β) (M ω) (V ω))
    have hY_alt_meas : Measurable Y_alt :=
      hA_cdf.measurable_genInvCdf.comp
        ((measurable_realDistributionalTransform hB_cdf).comp (hM_meas.prodMk hV_meas))
    have hY_alt_law : P_cond.map Y_alt = hA_cdf.toStieltjesFunction.measure :=
      map_genInvCdf_of_map_eq_unitUniformMeasure hA_cdf
        ((measurable_realDistributionalTransform hB_cdf).comp (hM_meas.prodMk hV_meas))
        hW_cond
    have hY_alt_cdf : P_cond.real {ω | Y_alt ω ≤ t} = cdf η t :=
      (map_eq_measure_iff_measureReal_Iic hA_cdf hY_alt_meas).mp hY_alt_law t
    have hsplit : {ω | X ω ≤ t} =
        ({ω | M ω ∈ Set.Iic t} ∩ {ω | J ω = i}) ∪ ({ω | Y_alt ω ≤ t} ∩ E) := by
      ext ω
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_Iic, E, ne_eq, X, Y_alt, J, M, V]
      by_cases hJi : ω.1.2 = i <;> simp [hJi]
    have hdisj : Disjoint ({ω | M ω ∈ Set.Iic t} ∩ {ω | J ω = i})
        ({ω | Y_alt ω ≤ t} ∩ E) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hmeas_E_part : MeasurableSet ({ω | Y_alt ω ≤ t} ∩ E) :=
      (measurableSet_le hY_alt_meas measurable_const).inter hE_meas
    rw [hsplit, measureReal_union hdisj hmeas_E_part]
    have hterm1 : P.real ({ω | M ω ∈ Set.Iic t} ∩ {ω | J ω = i}) = ν.real (Set.Iic t) := by
      rw [measureReal_def, hMJ_joint measurableSet_Iic, ← measureReal_def]
    have hterm2 : P.real ({ω | Y_alt ω ≤ t} ∩ E) = (1 - p) * cdf η t := by
      have h1 : P_cond.real {ω | Y_alt ω ≤ t} = (1 - p)⁻¹ * P.real ({ω | Y_alt ω ≤ t} ∩ E) := by
        simp only [P_cond, measureReal_def, smul_apply, smul_eq_mul,
          Measure.restrict_apply' hE_meas, c]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr h1p.le)]
      rw [hY_alt_cdf] at h1
      calc P.real ({ω | Y_alt ω ≤ t} ∩ E)
          = (1 - p) * ((1 - p)⁻¹ * P.real ({ω | Y_alt ω ≤ t} ∩ E)) := by
              rw [← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul]
        _ = (1 - p) * cdf η t := by rw [← h1]
    have hA_val : (cdf η : ℝ → ℝ) t = (1 - p)⁻¹ * (F t - ν.real (Set.Iic t)) := by
      rw [cdf_eq_real]
      simp only [η, measureReal_def, smul_apply, smul_eq_mul,
        Measure.sub_apply measurableSet_Iic hνμ, c]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr h1p.le),
        ENNReal.toReal_sub_of_le (hνμ _) (measure_ne_top _ _), ← measureReal_def,
        ← cdf_eq_real, hF.cdf_measure]
    rw [hterm1, hterm2, hA_val, ← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul, add_sub_cancel]

end ProofOfTheorem1

/-- **Theorem 1 (Couplings with prescribed maximum)**: for `d ≥ 2` and real distribution
functions `F₁, …, F_d, G`, there exists a random vector `(X₁, …, X_d)` with `X_i ~ F_i` and
`max_{1 ≤ i ≤ d} X_i ~ G` if and only if `G(t) ≤ F_i(t)` for all `t ∈ ℝ`, `i ∈ Fin d` and
`μ_G ≤ ∑_{i=1}^d μ_{F_i}`. -/
theorem couplings_with_prescribed_maximum {d : ℕ} (hd : 2 ≤ d)
    {F : Fin d → ℝ → ℝ} (hF : ∀ i, IsCdf (F i)) {G : ℝ → ℝ} (hG : IsCdf G) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : Fin d → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧
      (∀ i, P.map (X i) = (hF i).toStieltjesFunction.measure) ∧
      P.map (fun ω ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i ↦ X i ω) =
          hG.toStieltjesFunction.measure) ↔
    ((∀ (i : Fin d) (t : ℝ), G t ≤ F i t) ∧
      hG.toStieltjesFunction.measure ≤
        Finset.univ.sum fun i ↦ (hF i).toStieltjesFunction.measure) := by
  have : NeZero d := ⟨by omega⟩
  let μ : Fin d → Measure ℝ := fun i ↦ (hF i).toStieltjesFunction.measure
  let γ : Measure ℝ := hG.toStieltjesFunction.measure
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hF i).isProbabilityMeasure_measure
  have : IsProbabilityMeasure γ := hG.isProbabilityMeasure_measure
  let supX : (Fin d → ℝ) → ℝ := fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i
  have hsup_meas : Measurable supX := sup'_measurable
  constructor
  · rintro ⟨Ω, _, P, _, X, hX_meas, hX_law, hmax_law⟩
    have hvec_meas : Measurable (fun ω (i : Fin d) ↦ X i ω) := measurable_pi_iff.mpr hX_meas
    refine ⟨fun i t ↦ ?_, fun B ↦ ?_⟩
    · have hsub : {ω | Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j ω) ≤ t} ⊆
          {ω | X i ω ≤ t} := fun ω hω ↦
        (Finset.le_sup' (fun j ↦ X j ω) (Finset.mem_univ i)).trans hω
      have hle : P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j ω) ≤ t} ≤
          P.real {ω | X i ω ≤ t} := measureReal_mono hsub
      have hmax_t : P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X j ω) ≤ t} = G t :=
        (map_eq_measure_iff_measureReal_Iic hG (hsup_meas.comp hvec_meas)).mp hmax_law t
      have hXi_t : P.real {ω | X i ω ≤ t} = F i t :=
        (map_eq_measure_iff_measureReal_Iic (hF i) (hX_meas i)).mp (hX_law i) t
      linarith
    · let lam : Measure ℝ := Finset.univ.sum μ
      let B' := toMeasurable lam B
      have hB'_meas : MeasurableSet B' := measurableSet_toMeasurable lam B
      have hsub_set : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ⁻¹' B' ⊆
          ⋃ i : Fin d, X i ⁻¹' B' := by
        intro ω hω
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ X j ω)
        rw [mem_iUnion]
        refine ⟨i, ?_⟩
        change X i ω ∈ B'
        rw [← hi]
        exact hω
      calc γ B ≤ γ B' := measure_mono (subset_toMeasurable lam B)
        _ = (P.map (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω)) B' := by
              rw [hmax_law]
        _ = P ((fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) ⁻¹' B') :=
              Measure.map_apply (hsup_meas.comp hvec_meas) hB'_meas
        _ ≤ P (⋃ i : Fin d, X i ⁻¹' B') := measure_mono hsub_set
        _ ≤ ∑ i : Fin d, P (X i ⁻¹' B') := measure_iUnion_fintype_le P _
        _ = ∑ i : Fin d, (P.map (X i)) B' := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Measure.map_apply (hX_meas i) hB'_meas]
        _ = lam B' := by
              simp only [hX_law, μ, lam, finset_sum_measure_apply]
        _ = lam B := measure_toMeasurable B
  · rintro ⟨hGF, hdom⟩
    obtain ⟨ν, hνμ, hν_sum⟩ := exists_subprob_allocation μ γ hdom
    have hνγ : ∀ i, ν i ≤ γ := fun i B ↦ by
      rw [← hν_sum, finset_sum_measure_apply]
      exact Finset.single_le_sum (f := fun j ↦ ν j B)
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    have hν_fin : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ isFiniteMeasure_of_le (μ i) (hνμ i)
    let p : Fin d → ℝ := fun i ↦ (ν i).real Set.univ
    have hp0 : ∀ i, 0 ≤ p i := fun _ ↦ measureReal_nonneg
    have hp1 : ∀ i, p i ≤ 1 := fun i ↦ by
      have h1 : (ν i).real Set.univ ≤ γ.real Set.univ :=
        ENNReal.toReal_mono (measure_ne_top γ Set.univ) (hνγ i Set.univ)
      have hγ1 : γ.real Set.univ = 1 := probReal_univ
      linarith
    have hν_univ : ∀ i, ν i Set.univ = ENNReal.ofReal (p i) := fun i ↦
      (ofReal_measureReal).symm
    let P₀ : Measure (ℝ × Fin d) := Finset.univ.sum fun i ↦ (ν i).map (fun x ↦ (x, i))
    have hP₀_apply : ∀ (i : Fin d) {B : Set ℝ}, MeasurableSet B →
        P₀ (B ×ˢ ({i} : Set (Fin d))) = ν i B := by
      intro i B hB
      have hmeas_prod : MeasurableSet (B ×ˢ ({i} : Set (Fin d))) :=
        hB.prod (measurableSet_singleton i)
      simp only [P₀, finset_sum_measure_apply]
      rw [Finset.sum_eq_single i]
      · have hm : Measurable (fun x : ℝ ↦ (x, i)) := measurable_id.prodMk measurable_const
        rw [Measure.map_apply hm hmeas_prod]
        congr 1; ext x; simp
      · intro j _ hji
        have hm : Measurable (fun x : ℝ ↦ (x, j)) := measurable_id.prodMk measurable_const
        rw [Measure.map_apply hm hmeas_prod]
        have hemp : (fun x : ℝ ↦ (x, j)) ⁻¹' (B ×ˢ ({i} : Set (Fin d))) = ∅ := by
          ext x; simp [hji]
        rw [hemp, measure_empty]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hP₀_prob : IsProbabilityMeasure P₀ := ⟨by
      have huniv : (Set.univ : Set (ℝ × Fin d)) =
          ⋃ i : Fin d, (Set.univ : Set ℝ) ×ˢ ({i} : Set (Fin d)) := by
        ext ⟨x, i⟩; simp
      rw [huniv, measure_iUnion (fun i j hij ↦ disjoint_left.mpr fun ⟨_, k⟩ h1 h2 ↦
          hij (by simp_all))
        (fun i ↦ MeasurableSet.univ.prod (measurableSet_singleton i)), tsum_fintype]
      rw [Finset.sum_congr rfl (fun i _ ↦ hP₀_apply i MeasurableSet.univ),
        ← finset_sum_measure_apply, show Finset.univ.sum ν = γ from hν_sum, measure_univ]⟩
    let Ω := (ℝ × Fin d) × ℝ
    let P : Measure Ω := P₀.prod unitUniformMeasure
    let M : Ω → ℝ := fun ω ↦ ω.1.1
    let J : Ω → Fin d := fun ω ↦ ω.1.2
    let V : Ω → ℝ := fun ω ↦ ω.2
    have hM_meas : Measurable M := measurable_fst.comp measurable_fst
    have hJ_meas : Measurable J := measurable_snd.comp measurable_fst
    have hV_meas : Measurable V := measurable_snd
    have hMJ_joint : ∀ (i : Fin d) {B : Set ℝ}, MeasurableSet B →
        P ({ω | M ω ∈ B} ∩ {ω | J ω = i}) = ν i B := by
      intro i B hB
      have hset : ({ω : Ω | M ω ∈ B} ∩ {ω | J ω = i}) =
          (B ×ˢ ({i} : Set (Fin d))) ×ˢ (Set.univ : Set ℝ) := by
        ext ⟨⟨x, j⟩, v⟩
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · exact ⟨⟨h.1, h.2⟩, trivial⟩
        · exact ⟨h.1.1, h.1.2⟩
      rw [hset, Measure.prod_prod, hP₀_apply i hB, measure_univ, mul_one]
    have hM_law : P.map M = γ := by
      ext B hB
      rw [Measure.map_apply hM_meas hB]
      change P {ω : Ω | M ω ∈ B} = γ B
      have hsplit : {ω : Ω | M ω ∈ B} = ⋃ i : Fin d, ({ω : Ω | M ω ∈ B} ∩ {ω | J ω = i}) := by
        ext ω; simp [M, J]
      have hdisj : Pairwise
          (Function.onFun Disjoint fun i : Fin d ↦ ({ω : Ω | M ω ∈ B} ∩ {ω | J ω = i})) := by
        intro i j hij
        refine disjoint_left.mpr fun ω h1 h2 ↦ ?_
        simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2
        exact hij (h1.2.symm.trans h2.2)
      rw [hsplit, measure_iUnion hdisj
        (fun i ↦ (hM_meas hB).inter (measurableSet_eq_fun hJ_meas measurable_const)), tsum_fintype]
      rw [Finset.sum_congr rfl (fun i _ ↦ hMJ_joint i hB),
        ← finset_sum_measure_apply, hν_sum]
    let c : Fin d → ℝ≥0∞ := fun i ↦ ENNReal.ofReal ((1 - p i)⁻¹)
    let β : Fin d → Measure ℝ := fun i ↦ c i • (γ - ν i)
    let η : Fin d → Measure ℝ := fun i ↦ c i • (μ i - ν i)
    let X : Fin d → Ω → ℝ := fun i ω ↦
      if J ω = i then M ω
      else genInvCdf (cdf (η i)) (realDistributionalTransform (cdf (β i)) (M ω) (V ω))
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦
      Measurable.ite (measurableSet_eq_fun hJ_meas measurable_const) hM_meas
        ((isCdf_cdf (η i)).measurable_genInvCdf.comp
          ((measurable_realDistributionalTransform (isCdf_cdf (β i))).comp
            (hM_meas.prodMk hV_meas)))
    have hX_props : ∀ i, (∀ᵐ ω ∂P, X i ω ≤ M ω) ∧ P.map (X i) = μ i := by
      intro i
      rcases eq_or_lt_of_le (hp1 i) with hpi1 | hpi1
      · have hν_eq_μ : ν i = μ i :=
          measure_eq_of_le_of_univ_eq (hνμ i)
            (by rw [hν_univ i, hpi1, ENNReal.ofReal_one, measure_univ])
        have hν_eq_γ : ν i = γ :=
          measure_eq_of_le_of_univ_eq (hνγ i)
            (by rw [hν_univ i, hpi1, ENNReal.ofReal_one, measure_univ])
        have hJi_prob : P {ω | J ω = i} = 1 := by
          have heq : {ω : Ω | J ω = i} = {ω | M ω ∈ (Set.univ : Set ℝ)} ∩ {ω | J ω = i} := by
            ext ω; simp
          rw [heq, hMJ_joint i MeasurableSet.univ, hν_univ i, hpi1, ENNReal.ofReal_one]
        have haeJ : ∀ᵐ ω ∂P, J ω = i := by
          rw [ae_iff]
          change P {ω | J ω = i}ᶜ = 0
          rw [prob_compl_eq_one_sub (measurableSet_eq_fun hJ_meas measurable_const), hJi_prob,
            tsub_self]
        refine ⟨?_, ?_⟩
        · filter_upwards [haeJ] with ω hω
          simp [X, hω]
        · have hae_XM : X i =ᵐ[P] M := by
            filter_upwards [haeJ] with ω hω
            simp [X, hω]
          rw [Measure.map_congr hae_XM, hM_law, ← hν_eq_γ, hν_eq_μ]
      · exact cond_step_of_lt_one (hF i) hG (hGF i) (hνμ i) (hνγ i) (hp0 i) hpi1
          (hν_univ i) i (fun hB ↦ hMJ_joint i hB) hM_law
    have hae_max : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ X i ω) =ᵐ[P] M := by
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin d, X i ω ≤ M ω :=
        ae_all_iff.mpr fun i ↦ (hX_props i).1
      filter_upwards [hall] with ω hω
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hω i) ?_
      have hXJ : X (J ω) ω = M ω := by simp [X]
      rw [← hXJ]
      exact Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_univ (J ω))
    refine ⟨Ω, inferInstance, P, inferInstance, X, hX_meas, fun i ↦ (hX_props i).2, ?_⟩
    rw [Measure.map_congr hae_max, hM_law]

/-- **Corollary 2 (Couplings with given maximum law)**: for `d ≥ 2` and probability measures
`μ₁, …, μ_d, γ` on `ℝ` with distribution functions `F_i = cdf (μ i)` and `G = cdf γ`,
`Π_max(μ₁, …, μ_d; γ)` is nonempty if and only if `G(t) ≤ F_i(t)` for all `i, t` and
`γ ≤ ∑_{i=1}^d μ_i`. -/
theorem maxCouplingSet_nonempty_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] :
    (maxCouplingSet μ γ).Nonempty ↔
      ((∀ (i : Fin d) (t : ℝ), cdf γ t ≤ cdf (μ i) t) ∧ γ ≤ Finset.univ.sum μ) := by
  have hF : ∀ i, IsCdf (cdf (μ i)) := fun i ↦ isCdf_cdf (μ i)
  have hG : IsCdf (cdf γ) := isCdf_cdf γ
  have hμ_eq : ∀ i, (hF i).toStieltjesFunction.measure = μ i := fun i ↦ by
    rw [(hF i).toStieltjesFunction_def]; exact measure_cdf (μ i)
  have hγ_eq : hG.toStieltjesFunction.measure = γ := by
    rw [hG.toStieltjesFunction_def]; exact measure_cdf γ
  have hsum_eq : (Finset.univ.sum fun i ↦ (hF i).toStieltjesFunction.measure) =
      Finset.univ.sum μ := Finset.sum_congr rfl fun i _ ↦ hμ_eq i
  have hrhs : ((∀ (i : Fin d) (t : ℝ), cdf γ t ≤ cdf (μ i) t) ∧ γ ≤ Finset.univ.sum μ) ↔
      ((∀ (i : Fin d) (t : ℝ), cdf γ t ≤ cdf (μ i) t) ∧
        hG.toStieltjesFunction.measure ≤
          Finset.univ.sum fun i ↦ (hF i).toStieltjesFunction.measure) := by
    rw [hγ_eq, hsum_eq]
  rw [hrhs, ← couplings_with_prescribed_maximum hd hF hG]
  constructor
  · rintro ⟨π, hπ_prob, hπ_coup, hπ_max⟩
    exact ⟨Fin d → ℝ, inferInstance, π, hπ_prob, fun i x ↦ x i,
      fun i ↦ measurable_pi_apply i,
      fun i ↦ (hπ_coup.marginal_eq i).trans (hμ_eq i).symm,
      hπ_max.trans hγ_eq.symm⟩
  · rintro ⟨Ω, _, P, _, X, hX_meas, hX_law, hX_max⟩
    let Φ : Ω → Fin d → ℝ := fun ω i ↦ X i ω
    have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX_meas
    refine ⟨P.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance,
      ⟨fun i ↦ ?_⟩, ?_⟩
    · rw [Measure.map_map (measurable_pi_apply i) hΦ_meas]
      exact (hX_law i).trans (hμ_eq i)
    · rw [Measure.map_map sup'_measurable hΦ_meas]
      exact hX_max.trans hγ_eq

/-- **Increment characterization**: for real distribution functions
`F₁, …, F_d, G`, the measure inequality `μ_G ≤ ∑_{i=1}^d μ_{F_i}` holds if and only if
`G(t) - G(s) ≤ ∑_{i=1}^d (F_i(t) - F_i(s))` for all `s < t`. -/
theorem measure_le_sum_iff_forall_lt_increment_le {d : ℕ}
    {F : Fin d → ℝ → ℝ} (hF : ∀ i, IsCdf (F i)) {G : ℝ → ℝ} (hG : IsCdf G) :
    hG.toStieltjesFunction.measure ≤
        Finset.univ.sum (fun i ↦ (hF i).toStieltjesFunction.measure) ↔
      ∀ ⦃s t : ℝ⦄, s < t → G t - G s ≤ ∑ i : Fin d, (F i t - F i s) := by
  let μ : Fin d → Measure ℝ := fun i ↦ (hF i).toStieltjesFunction.measure
  let γ : Measure ℝ := hG.toStieltjesFunction.measure
  let lam : Measure ℝ := Finset.univ.sum μ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hF i).isProbabilityMeasure_measure
  have : IsProbabilityMeasure γ := hG.isProbabilityMeasure_measure
  have hIoc_val : ∀ {H : ℝ → ℝ} (hH : IsCdf H) {s t : ℝ}, s ≤ t →
      hH.toStieltjesFunction.measure.real (Set.Ioc s t) = H t - H s := by
    intro H hH s t hst
    have : IsProbabilityMeasure hH.toStieltjesFunction.measure := hH.isProbabilityMeasure_measure
    have hsplit : Set.Iic t = Set.Iic s ∪ Set.Ioc s t := (Set.Iic_union_Ioc_eq_Iic hst).symm
    have hdisj : Disjoint (Set.Iic s) (Set.Ioc s t) := Set.Iic_disjoint_Ioc le_rfl
    have h1 := measureReal_union (μ := hH.toStieltjesFunction.measure) hdisj measurableSet_Ioc
    rw [← hsplit, ← cdf_eq_real, hH.cdf_measure, ← cdf_eq_real, hH.cdf_measure] at h1
    linarith
  constructor
  · intro hdom s t hst
    have hle : γ.real (Set.Ioc s t) ≤ lam.real (Set.Ioc s t) :=
      ENNReal.toReal_mono (measure_ne_top lam _) (hdom _)
    rw [hIoc_val hG hst.le] at hle
    have hlam_real : lam.real (Set.Ioc s t) = ∑ i : Fin d, (F i t - F i s) := by
      simp only [lam, measureReal_def, finset_sum_measure_apply]
      rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← measureReal_def, hIoc_val (hF i) hst.le]
    rwa [hlam_real] at hle
  · intro hinc
    let H : ℝ → ℝ := fun x ↦ (∑ i : Fin d, F i x) - G x
    have hH_mono : Monotone H := by
      intro s t hst
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact le_rfl
      · have h1 := hinc hlt
        simp only [H, Finset.sum_sub_distrib] at h1 ⊢
        linarith
    have hH_rc : ∀ x, ContinuousWithinAt H (Set.Ici x) x := by
      intro x
      have hsum_rc : ∀ s : Finset (Fin d),
          ContinuousWithinAt (fun y ↦ ∑ i ∈ s, F i y) (Set.Ici x) x := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousWithinAt_const
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact ((hF a).continuousWithinAt_Ici x).add ih
      exact (hsum_rc Finset.univ).sub (hG.continuousWithinAt_Ici x)
    let Hs : StieltjesFunction ℝ := ⟨H, hH_mono, hH_rc⟩
    let σ : Measure ℝ := Hs.measure
    have hIoc_eq : ∀ {s t : ℝ}, s ≤ t → (σ + γ) (Set.Ioc s t) = lam (Set.Ioc s t) := by
      intro s t hst
      rw [add_apply, Hs.measure_Ioc s t, ← ofReal_measureReal, hIoc_val hG hst,
        ← ENNReal.ofReal_add (sub_nonneg.mpr (hH_mono hst))
          (sub_nonneg.mpr (hG.monotone hst))]
      have hdiff : (H t - H s) + (G t - G s) = ∑ i : Fin d, (F i t - F i s) := by
        simp only [H, Finset.sum_sub_distrib]; ring
      rw [hdiff]
      change ENNReal.ofReal (∑ i : Fin d, (F i t - F i s)) = (Finset.univ.sum μ) (Set.Ioc s t)
      rw [finset_sum_measure_apply,
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sub_nonneg.mpr ((hF i).monotone hst))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ofReal_measureReal, hIoc_val (hF i) hst]
    have hIic_eq : ∀ t : ℝ, (σ + γ) (Set.Iic t) = lam (Set.Iic t) := by
      intro t
      let a : ℕ → ℝ := fun n ↦ min (t - 1) (-(n : ℝ))
      have ha_le : ∀ n : ℕ, a n ≤ t := fun n ↦ (min_le_left _ _).trans (by linarith)
      have ha_anti : Antitone a := fun m n hmn ↦
        min_le_min le_rfl (neg_le_neg (Nat.cast_le.mpr hmn))
      have hunion : (⋃ n : ℕ, Set.Ioc (a n) t) = Set.Iic t := by
        ext x; simp only [mem_iUnion, mem_Ioc, mem_Iic]
        refine ⟨fun ⟨_, _, hxt⟩ ↦ hxt, fun hxt ↦ ?_⟩
        have hceil : -x ≤ (⌈max (-x) 0⌉₊ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
        refine ⟨⌈max (-x) 0⌉₊ + 1, ?_, hxt⟩
        dsimp only [a]
        have hcast : ((⌈max (-x) 0⌉₊ + 1 : ℕ) : ℝ) = (⌈max (-x) 0⌉₊ : ℝ) + 1 := by
          push_cast; rfl
        exact min_lt_iff.mpr (Or.inr (by linarith))
      have hmono_Ioc : Monotone (fun n : ℕ ↦ Set.Ioc (a n) t) := fun m n hmn ↦
        Set.Ioc_subset_Ioc_left (ha_anti hmn)
      have h1 := tendsto_measure_iUnion_atTop (μ := σ + γ) hmono_Ioc
      have h2 := tendsto_measure_iUnion_atTop (μ := lam) hmono_Ioc
      rw [hunion] at h1 h2
      have hseq : (fun n : ℕ ↦ (σ + γ) (Set.Ioc (a n) t)) = fun n : ℕ ↦ lam (Set.Ioc (a n) t) :=
        funext fun n ↦ hIoc_eq (ha_le n)
      change Tendsto (fun n ↦ (σ + γ) (Set.Ioc (a n) t)) atTop (𝓝 ((σ + γ) (Set.Iic t))) at h1
      change Tendsto (fun n ↦ lam (Set.Ioc (a n) t)) atTop (𝓝 (lam (Set.Iic t))) at h2
      rw [hseq] at h1
      exact tendsto_nhds_unique h1 h2
    have hσ_fin : IsFiniteMeasure σ := ⟨by
      have huniv : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic (n : ℝ) := by
        ext x; simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]
        exact ⟨⌈max x 0⌉₊, (le_max_left _ _).trans (Nat.le_ceil _)⟩
      have h1 := tendsto_measure_iUnion_atTop (μ := σ)
        (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
      rw [← huniv] at h1
      have hle_lam : ∀ n : ℕ, σ (Set.Iic (n : ℝ)) ≤ lam Set.univ := fun n ↦ by
        have hle1 : σ (Set.Iic (n : ℝ)) ≤ (σ + γ) (Set.Iic (n : ℝ)) := by
          rw [add_apply]; exact le_self_add
        calc σ (Set.Iic (n : ℝ)) ≤ (σ + γ) (Set.Iic (n : ℝ)) := hle1
          _ = lam (Set.Iic (n : ℝ)) := hIic_eq n
          _ ≤ lam Set.univ := measure_mono (Set.subset_univ _)
      exact lt_of_le_of_lt (le_of_tendsto' h1 hle_lam) (measure_lt_top lam Set.univ)⟩
    have hsum_eq : σ + γ = lam := Measure.ext_of_Iic (σ + γ) lam hIic_eq
    change γ ≤ lam
    rw [← hsum_eq]
    exact Measure.le_add_left le_rfl

end Papers.arxiv_2610_30642
