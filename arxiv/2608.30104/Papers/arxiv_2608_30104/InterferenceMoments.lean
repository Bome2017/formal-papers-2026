module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Zayyani, Felipe A. P. de Figueiredo,
   "Fluid Antenna Multiple Access for Noise Modulation", arXiv:2608.30104 (v1),
   https://arxiv.org/abs/2608.30104v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2608_30104.Interference
public import Papers.arxiv_2608_30104.Model

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Moments of Single-Port κ-μ Power and Random-Bit Aggregate Interference

This module formalizes the exact mean and variance formulas in Section IV of Zayyani and de
Figueiredo (`arXiv:2608.30104v1`): the closed-form
mean $\Omega$ and variance $\sigma_G^2 = \Omega^2 \frac{1 + 2\kappa}{\mu(1 + \kappa)^2}$ of the
integer-$\mu$ $\kappa$-$\mu$ channel power gain $G_k$, and the exact mean $\mathbb{E}[J]$ and
variance $\mathrm{Var}(J)$ of the random-bit
aggregate interference $J = \sum_{i=1}^{N_I} P_{i, B_i} G_i$ with heterogeneous user powers.

## Main declarations

* `kappaMuPowerVariance`, `kappaMu_mean_eq`, `kappaMu_variance_eq`: exact mean $\Omega$ and
  variance $\sigma_G^2 = \Omega^2 \frac{1 + 2\kappa}{\mu(1 + \kappa)^2}$ of $G$.
* `twoLevelSecondMoment`, `aggregateInterferenceMean`, `aggregateInterferenceVar`,
  `aggregateInterference_mean_eq`, `aggregateInterference_variance_eq`: exact mean and variance
  of $J$.

## Source correspondence

* `fama_noisemod_fama_journal.tex`:
  - Eq. (15): `kappaMuPowerVariance`, `kappaMu_variance_eq`.
  - `\label{eq:Jmean}`: `aggregateInterferenceMean`, `aggregateInterference_mean_eq`.
  - `\label{eq:Jvar}`: `twoLevelSecondMoment`, `aggregateInterferenceVar`,
    `aggregateInterference_variance_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_30104

/-! ### Exact mean and variance of single-port κ-μ power and aggregate interference -/

/-- Closed-form variance `σ_G^2 = Ω^2 * (1 + 2 * κ) / (μ * (1 + κ)^2)` of a single-port
integer-`μ` `κ`-`μ` channel power gain. -/
def kappaMuPowerVariance (Ω κ : ℝ) (μ : ℕ) : ℝ :=
  Ω ^ 2 * ((1 + 2 * κ) / ((μ : ℝ) * (1 + κ) ^ 2))

/-- Unfolding lemma for `kappaMuPowerVariance`. -/
theorem kappaMuPowerVariance_def (Ω κ : ℝ) (μ : ℕ) :
    kappaMuPowerVariance Ω κ μ = Ω ^ 2 * ((1 + 2 * κ) / ((μ : ℝ) * (1 + κ) ^ 2)) := by
  rfl

/-- Exact single-port mean `E[G] = Ω` for the integer-`μ` `κ`-`μ` channel power gain. -/
theorem kappaMu_mean_eq {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) :
    ∫ Z : Fin μ → Fin 1 → ℂ, kappaMuJointPower Ω κ μ Z 0
      ∂(kappaMuJointMeasure 1 μ Ω κ 0) = Ω := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  have hv : 0 < v := kappaMuScatterVar_pos hΩ hκ hμ
  have hv2 : 0 < v / 2 := half_pos hv
  have hlaw := hasLaw_kappaMuSinglePort_noncentralChiSquared hΩ hκ hμ
  have hscaled : (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) =
      fun Z ↦ (v / 2) * (kappaMuJointPower Ω κ μ Z 0 / (v / 2)) := by
    ext Z
    field_simp [hv2.ne']
  have hint_eq :
      ∫ Z : Fin μ → Fin 1 → ℂ, kappaMuJointPower Ω κ μ Z 0 / (v / 2)
        ∂(kappaMuJointMeasure 1 μ Ω κ 0) =
      ∫ x : ℝ, x
        ∂(TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
          (Real.toNNReal (2 * (μ : ℝ) * κ))) := by
    have hmap_int := integral_map hlaw.aemeasurable aestronglyMeasurable_id
    rw [hlaw.map_eq] at hmap_int
    simpa [id_eq, v] using hmap_int.symm
  rw [hscaled, MeasureTheory.integral_const_mul, hint_eq,
    TauCeti.Probability.integral_id_noncentralChiSquaredMeasure (Nat.cast_nonneg _) _,
    Real.coe_toNNReal _ (by positivity)]
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.2 hμ
  have h1κ : 1 + κ ≠ 0 := by linarith
  dsimp [v]
  rw [kappaMuScatterVar_def]
  push_cast
  field_simp [hμ_pos.ne', h1κ]

/-- Exact single-port variance `Var(G) = Ω^2 * (1 + 2 * κ) / (μ * (1 + κ)^2)` for the
integer-`μ` `κ`-`μ` channel power gain. -/
theorem kappaMu_variance_eq {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) :
    ProbabilityTheory.variance
        (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0)
        (kappaMuJointMeasure 1 μ Ω κ 0) =
      kappaMuPowerVariance Ω κ μ := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  have hv : 0 < v := kappaMuScatterVar_pos hΩ hκ hμ
  have hv2 : 0 < v / 2 := half_pos hv
  have hlaw := hasLaw_kappaMuSinglePort_noncentralChiSquared hΩ hκ hμ
  have hscaled : (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) =
      fun Z ↦ (v / 2) * (kappaMuJointPower Ω κ μ Z 0 / (v / 2)) := by
    ext Z
    field_simp [hv2.ne']
  have hvar_eq :
      ProbabilityTheory.variance
        (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0 / (v / 2))
        (kappaMuJointMeasure 1 μ Ω κ 0) =
      ProbabilityTheory.variance id
        (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
          (Real.toNNReal (2 * (μ : ℝ) * κ))) := by
    rw [ProbabilityTheory.variance_eq_integral hlaw.aemeasurable,
      ProbabilityTheory.variance_eq_integral aemeasurable_id, ← hlaw.map_eq,
      integral_map hlaw.aemeasurable (by fun_prop), integral_map hlaw.aemeasurable (by fun_prop)]
    rfl
  rw [hscaled, ProbabilityTheory.variance_const_mul, hvar_eq,
    TauCeti.Probability.variance_id_noncentralChiSquaredMeasure (Nat.cast_nonneg _) _,
    Real.coe_toNNReal _ (by positivity), kappaMuPowerVariance_def]
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.2 hμ
  have h1κ : 1 + κ ≠ 0 := by linarith
  dsimp [v]
  rw [kappaMuScatterVar_def]
  push_cast
  field_simp [hμ_pos.ne', h1κ]

/-- Second moment `q_{2,i} = (P_{i,0}^2 + P_{i,1}^2) / 2` of an equiprobable two-level
interferer's transmit variance. -/
def twoLevelSecondMoment (P₀ P₁ : ℝ) : ℝ :=
  (P₀ ^ 2 + P₁ ^ 2) / 2

/-- Unfolding lemma for `twoLevelSecondMoment`. -/
theorem twoLevelSecondMoment_def (P₀ P₁ : ℝ) :
    twoLevelSecondMoment P₀ P₁ = (P₀ ^ 2 + P₁ ^ 2) / 2 := by
  rfl

/-- Exact expected aggregate interference `E[J] = Ω * ∑_{i ∈ Iset} Pbar_i`. -/
def aggregateInterferenceMean {ι : Type*} (Ω : ℝ) (Pbar : ι → ℝ) (Iset : Finset ι) : ℝ :=
  Ω * ∑ i ∈ Iset, Pbar i

/-- Unfolding lemma for `aggregateInterferenceMean`. -/
theorem aggregateInterferenceMean_def {ι : Type*} (Ω : ℝ) (Pbar : ι → ℝ) (Iset : Finset ι) :
    aggregateInterferenceMean Ω Pbar Iset = Ω * ∑ i ∈ Iset, Pbar i := by
  rfl

/-- Exact variance of aggregate interference:
`Var(J) = ∑_{i ∈ Iset} [q_{2,i} * (Ω^2 + σ_G^2) - Pbar_i^2 * Ω^2]`. -/
def aggregateInterferenceVar {ι : Type*} (Ω κ : ℝ) (μ : ℕ)
    (P₀ P₁ Pbar : ι → ℝ) (Iset : Finset ι) : ℝ :=
  ∑ i ∈ Iset,
    (twoLevelSecondMoment (P₀ i) (P₁ i) * (Ω ^ 2 + kappaMuPowerVariance Ω κ μ) -
      Pbar i ^ 2 * Ω ^ 2)

/-- Unfolding lemma for `aggregateInterferenceVar`. -/
theorem aggregateInterferenceVar_def {ι : Type*} (Ω κ : ℝ) (μ : ℕ)
    (P₀ P₁ Pbar : ι → ℝ) (Iset : Finset ι) :
    aggregateInterferenceVar Ω κ μ P₀ P₁ Pbar Iset =
      ∑ i ∈ Iset,
        (twoLevelSecondMoment (P₀ i) (P₁ i) * (Ω ^ 2 + kappaMuPowerVariance Ω κ μ) -
          Pbar i ^ 2 * Ω ^ 2) := by
  rfl

private lemma memLp_kappaMuSinglePort_two {Ω κ : ℝ} {μ : ℕ}
    (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ) :
    MemLp (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) 2
      (kappaMuJointMeasure 1 μ Ω κ 0) := by
  set v : ℝ := kappaMuScatterVar Ω κ μ
  have hv : 0 < v := kappaMuScatterVar_pos hΩ hκ hμ
  have hv2 : 0 < v / 2 := half_pos hv
  have hlaw := hasLaw_kappaMuSinglePort_noncentralChiSquared hΩ hκ hμ
  have hsq_nc : Integrable (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
        (Real.toNNReal (2 * (μ : ℝ) * κ))) :=
    TauCeti.Probability.integrable_pow_noncentralChiSquaredMeasure _ _ 2
  have hmem_nc : MemLp id 2
      (TauCeti.Probability.noncentralChiSquaredMeasure ((2 * μ : ℕ) : ℝ)
        (Real.toNNReal (2 * (μ : ℝ) * κ))) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa using hsq_nc
  have hmem_div : MemLp (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0 / (v / 2)) 2
      (kappaMuJointMeasure 1 μ Ω κ 0) :=
    hlaw.memLp_fun_comp hmem_nc
  have hscaled : (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) =
      fun Z ↦ (v / 2) * (kappaMuJointPower Ω κ μ Z 0 / (v / 2)) := by
    ext Z
    field_simp [hv2.ne']
  rw [hscaled]
  exact hmem_div.const_mul (v / 2)

private lemma singleInterferer_mean_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    [IsProbabilityMeasure Prob]
    {P : Bool → ℝ} {Pbar : ℝ} {B : Ω₀ → Bool} {G : Ω₀ → ℝ}
    {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (hPbar : (P false + P true) / 2 = Pbar)
    (hB_meas : Measurable B) (_hG_meas : Measurable G)
    (hB_half : Prob {ω | B ω = false} = ENNReal.ofReal (1 / 2) ∧
      Prob {ω | B ω = true} = ENNReal.ofReal (1 / 2))
    (hBG_indep : ProbabilityTheory.IndepFun B G Prob)
    (hG_law : HasLaw G
      ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) Prob) :
    ∫ ω, P (B ω) * G ω ∂Prob = Ω * Pbar := by
  have hG_pow_meas : Measurable (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) := by
    simp_rw [kappaMuJointPower_def]
    fun_prop
  have hPB_meas : Measurable (fun ω ↦ P (B ω)) := Measurable.of_discrete.comp hB_meas
  have hPB_int : Integrable (fun ω ↦ P (B ω)) Prob :=
    Integrable.of_bound hPB_meas.aestronglyMeasurable (max |P false| |P true|)
      (Filter.Eventually.of_forall fun ω ↦ by
        cases B ω
        · exact le_max_left _ _
        · exact le_max_right _ _)
  have hG_int : Integrable G Prob := by
    have h1 : Integrable (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0)
        (kappaMuJointMeasure 1 μ Ω κ 0) :=
      (memLp_kappaMuSinglePort_two hΩ hκ hμ).integrable one_le_two
    have h2 : Integrable id
        ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) :=
      (integrable_map_measure aestronglyMeasurable_id hG_pow_meas.aemeasurable).2 h1
    exact hG_law.integrable_fun_comp h2
  have hPB_mean : ∫ ω, P (B ω) ∂Prob = Pbar := by
    let indB : Bool → Bool → ℝ := fun b x ↦ if x = b then 1 else 0
    have hindB_meas : ∀ b : Bool, Measurable (indB b) := fun _ ↦ Measurable.of_discrete
    have hint_indB : ∀ b : Bool, Integrable (fun ω ↦ indB b (B ω)) Prob := fun b ↦
      Integrable.of_bound ((hindB_meas b).comp hB_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by dsimp [indB]; split_ifs <;> norm_num)
    have hint_indB_val : ∀ b : Bool, ∫ ω, indB b (B ω) ∂Prob = 1 / 2 := by
      intro b
      have heq : (fun ω ↦ indB b (B ω)) = (B ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp [indB, Set.indicator]
      rw [heq, integral_indicator (hB_meas (measurableSet_singleton b)),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      cases b
      · change (Prob {ω | B ω = false}).toReal = 1 / 2
        rw [hB_half.1, ENNReal.toReal_ofReal (by norm_num)]
      · change (Prob {ω | B ω = true}).toReal = 1 / 2
        rw [hB_half.2, ENNReal.toReal_ofReal (by norm_num)]
    have hsplit : (fun ω ↦ P (B ω)) =
        fun ω ↦ P false * indB false (B ω) + P true * indB true (B ω) := by
      ext ω
      cases B ω <;> simp [indB]
    rw [hsplit, integral_add ((hint_indB false).const_mul _) ((hint_indB true).const_mul _),
      integral_const_mul, integral_const_mul, hint_indB_val false, hint_indB_val true]
    linarith [hPbar]
  have hG_mean : ∫ ω, G ω ∂Prob = Ω := by
    have h1 : ∫ ω, G ω ∂Prob = ∫ x : ℝ, id x ∂(Prob.map G) :=
      (integral_map hG_law.aemeasurable aestronglyMeasurable_id).symm
    rw [h1, hG_law.map_eq, integral_map hG_pow_meas.aemeasurable aestronglyMeasurable_id]
    exact kappaMu_mean_eq hΩ hκ hμ
  have hprod_int := (hBG_indep.comp (Measurable.of_discrete : Measurable P)
    measurable_id).integral_mul_eq_mul_integral
    hPB_int.aestronglyMeasurable hG_int.aestronglyMeasurable
  change (∫ ω, (P ∘ B) ω * (id ∘ G) ω ∂Prob) =
    (∫ ω, (P ∘ B) ω ∂Prob) * ∫ ω, (id ∘ G) ω ∂Prob at hprod_int
  simp only [Function.comp_apply, id_eq] at hprod_int
  rw [hprod_int, hPB_mean, hG_mean, mul_comm]

/-- Exact expected aggregate interference `E[J] = Ω * ∑_{i ∈ Iset} Pbar_i`. -/
theorem aggregateInterference_mean_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    [IsProbabilityMeasure Prob] {ι : Type*}
    {P : ι → Bool → ℝ} {Pbar : ι → ℝ} {B : ι → Ω₀ → Bool} {G : ι → Ω₀ → ℝ}
    {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (Iset : Finset ι)
    (hPbar : ∀ i ∈ Iset, (P i false + P i true) / 2 = Pbar i)
    (hB_meas : ∀ i, Measurable (B i))
    (hG_meas : ∀ i, Measurable (G i))
    (hB_half : ∀ i ∈ Iset, Prob {ω | B i ω = false} = ENNReal.ofReal (1 / 2) ∧
      Prob {ω | B i ω = true} = ENNReal.ofReal (1 / 2))
    (hBG_indep : ∀ i ∈ Iset, ProbabilityTheory.IndepFun (B i) (G i) Prob)
    (hG_law : ∀ i ∈ Iset, HasLaw (G i)
      ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) Prob) :
    ∫ ω, aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) Iset ∂Prob =
      aggregateInterferenceMean Ω Pbar Iset := by
  have hint : ∀ i ∈ Iset, Integrable (fun ω ↦ P i (B i ω) * G i ω) Prob := by
    intro i hi
    have hG_pow_meas : Measurable (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) := by
      simp_rw [kappaMuJointPower_def]
      fun_prop
    have hPB_int : Integrable (fun ω ↦ P i (B i ω)) Prob :=
      Integrable.of_bound ((Measurable.of_discrete.comp (hB_meas i)).aestronglyMeasurable)
        (max |P i false| |P i true|)
        (Filter.Eventually.of_forall fun ω ↦ by
          cases B i ω
          · exact le_max_left _ _
          · exact le_max_right _ _)
    have hG_int : Integrable (G i) Prob := by
      have h1 : Integrable (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0)
          (kappaMuJointMeasure 1 μ Ω κ 0) :=
        (memLp_kappaMuSinglePort_two hΩ hκ hμ).integrable one_le_two
      have h2 : Integrable id
          ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) :=
        (integrable_map_measure aestronglyMeasurable_id hG_pow_meas.aemeasurable).2 h1
      exact (hG_law i hi).integrable_fun_comp h2
    exact ((hBG_indep i hi).comp Measurable.of_discrete measurable_id).integrable_mul hPB_int hG_int
  classical
  have hsum_int : ∀ s : Finset ι, (∀ i ∈ s, Integrable (fun ω ↦ P i (B i ω) * G i ω) Prob) →
      Integrable (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) s) Prob := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp [aggregateInterference_def]
    | insert b s' hb ihs =>
      have hsplit' :
          (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) (insert b s')) =
            fun ω ↦ P b (B b ω) * G b ω +
              aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) s' := by
        ext ω
        simp [aggregateInterference_def, Finset.sum_insert hb]
      rw [hsplit']
      exact (hs b (Finset.mem_insert_self b s')).add
        (ihs fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  rw [aggregateInterferenceMean_def, Finset.mul_sum]
  induction Iset using Finset.induction_on with
  | empty =>
    simp [aggregateInterference_def]
  | insert a s ha ih =>
    have hsplit :
        (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) (insert a s)) =
          fun ω ↦ P a (B a ω) * G a ω +
            aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) s := by
      ext ω
      simp [aggregateInterference_def, Finset.sum_insert ha]
    have hint_s : Integrable
        (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) s) Prob :=
      hsum_int s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    rw [hsplit, integral_add (hint a (Finset.mem_insert_self a s)) hint_s,
      Finset.sum_insert ha,
      singleInterferer_mean_eq hΩ hκ hμ (hPbar a (Finset.mem_insert_self a s))
        (hB_meas a) (hG_meas a) (hB_half a (Finset.mem_insert_self a s))
        (hBG_indep a (Finset.mem_insert_self a s)) (hG_law a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hPbar i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hB_half i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hBG_indep i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hG_law i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))]

private lemma singleInterferer_memLp_and_variance {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Prob : Measure Ω₀} [IsProbabilityMeasure Prob]
    {P : Bool → ℝ} {Pbar : ℝ} {B : Ω₀ → Bool} {G : Ω₀ → ℝ}
    {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (hPbar : (P false + P true) / 2 = Pbar)
    (hB_meas : Measurable B) (hG_meas : Measurable G)
    (hB_half : Prob {ω | B ω = false} = ENNReal.ofReal (1 / 2) ∧
      Prob {ω | B ω = true} = ENNReal.ofReal (1 / 2))
    (hBG_indep : ProbabilityTheory.IndepFun B G Prob)
    (hG_law : HasLaw G
      ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) Prob) :
    MemLp (fun ω ↦ P (B ω) * G ω) 2 Prob ∧
      ProbabilityTheory.variance (fun ω ↦ P (B ω) * G ω) Prob =
        twoLevelSecondMoment (P false) (P true) * (Ω ^ 2 + kappaMuPowerVariance Ω κ μ) -
          Pbar ^ 2 * Ω ^ 2 := by
  have hG_pow_meas : Measurable (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0) := by
    simp_rw [kappaMuJointPower_def]
    fun_prop
  have hG_mem : MemLp G 2 Prob := by
    have h1 := memLp_kappaMuSinglePort_two hΩ hκ hμ
    have h2 : MemLp id 2
        ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hG_pow_meas.aemeasurable).2 h1
    exact hG_law.memLp_fun_comp h2
  have hPB_sq_int : Integrable (fun ω ↦ (P (B ω)) ^ 2) Prob :=
    Integrable.of_bound
      ((Measurable.of_discrete.pow_const 2).comp hB_meas).aestronglyMeasurable
      (max (|P false| ^ 2) (|P true| ^ 2))
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_pow]
        cases B ω
        · exact le_max_left _ _
        · exact le_max_right _ _)
  have hG_sq_int : Integrable (fun ω ↦ G ω ^ 2) Prob := hG_mem.integrable_sq
  have hprod_meas : Measurable (fun ω ↦ P (B ω) * G ω) :=
    (Measurable.of_discrete.comp hB_meas).mul hG_meas
  have hprod_sq_int : Integrable (fun ω ↦ (P (B ω) * G ω) ^ 2) Prob := by
    have hsq_eq : (fun ω ↦ (P (B ω) * G ω) ^ 2) = fun ω ↦ (P (B ω)) ^ 2 * G ω ^ 2 := by
      ext ω
      ring
    rw [hsq_eq]
    exact (hBG_indep.comp (Measurable.of_discrete : Measurable (fun b : Bool ↦ P b ^ 2))
      (measurable_id.pow_const 2)).integrable_mul hPB_sq_int hG_sq_int
  have hprod_mem : MemLp (fun ω ↦ P (B ω) * G ω) 2 Prob :=
    (memLp_two_iff_integrable_sq hprod_meas.aestronglyMeasurable).2 hprod_sq_int
  refine ⟨hprod_mem, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub hprod_mem]
  have hsq_mean : ∫ ω, (P (B ω) * G ω) ^ 2 ∂Prob =
      twoLevelSecondMoment (P false) (P true) * (Ω ^ 2 + kappaMuPowerVariance Ω κ μ) := by
    have hsq_eq : (fun ω ↦ (P (B ω) * G ω) ^ 2) = fun ω ↦ (P (B ω)) ^ 2 * G ω ^ 2 := by
      ext ω
      ring
    have hsq_prod := (hBG_indep.comp (Measurable.of_discrete : Measurable (fun b : Bool ↦ P b ^ 2))
      (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
      hPB_sq_int.aestronglyMeasurable hG_sq_int.aestronglyMeasurable
    change (∫ ω, P (B ω) ^ 2 * G ω ^ 2 ∂Prob) =
      (∫ ω, P (B ω) ^ 2 ∂Prob) * ∫ ω, G ω ^ 2 ∂Prob at hsq_prod
    rw [hsq_eq, hsq_prod]
    have hPB2 : ∫ ω, (P (B ω)) ^ 2 ∂Prob = twoLevelSecondMoment (P false) (P true) := by
      let indB : Bool → Bool → ℝ := fun b x ↦ if x = b then 1 else 0
      have hindB_meas : ∀ b : Bool, Measurable (indB b) := fun _ ↦ Measurable.of_discrete
      have hint_indB : ∀ b : Bool, Integrable (fun ω ↦ indB b (B ω)) Prob := fun b ↦
        Integrable.of_bound ((hindB_meas b).comp hB_meas).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by dsimp [indB]; split_ifs <;> norm_num)
      have hint_indB_val : ∀ b : Bool, ∫ ω, indB b (B ω) ∂Prob = 1 / 2 := by
        intro b
        have heq : (fun ω ↦ indB b (B ω)) = (B ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω
          simp [indB, Set.indicator]
        rw [heq, integral_indicator (hB_meas (measurableSet_singleton b)),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        cases b
        · change (Prob {ω | B ω = false}).toReal = 1 / 2
          rw [hB_half.1, ENNReal.toReal_ofReal (by norm_num)]
        · change (Prob {ω | B ω = true}).toReal = 1 / 2
          rw [hB_half.2, ENNReal.toReal_ofReal (by norm_num)]
      have hsplit : (fun ω ↦ (P (B ω)) ^ 2) =
          fun ω ↦ P false ^ 2 * indB false (B ω) + P true ^ 2 * indB true (B ω) := by
        ext ω
        cases B ω <;> simp [indB]
      rw [hsplit, integral_add ((hint_indB false).const_mul _) ((hint_indB true).const_mul _),
        integral_const_mul, integral_const_mul, hint_indB_val false, hint_indB_val true,
        twoLevelSecondMoment_def]
      ring
    have hG2 : ∫ ω, G ω ^ 2 ∂Prob = Ω ^ 2 + kappaMuPowerVariance Ω κ μ := by
      have hG_var := ProbabilityTheory.variance_eq_sub hG_mem
      have hG_var_val : ProbabilityTheory.variance G Prob = kappaMuPowerVariance Ω κ μ := by
        have hkm := kappaMu_variance_eq hΩ hκ hμ
        have heq_var : ProbabilityTheory.variance G Prob =
            ProbabilityTheory.variance
              (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0)
              (kappaMuJointMeasure 1 μ Ω κ 0) := by
          have hmap_lhs : ProbabilityTheory.variance G Prob =
              ProbabilityTheory.variance id (Prob.map G) := by
            rw [ProbabilityTheory.variance_eq_integral hG_law.aemeasurable,
              ProbabilityTheory.variance_eq_integral aemeasurable_id,
              integral_map hG_law.aemeasurable (by fun_prop),
              integral_map hG_law.aemeasurable aestronglyMeasurable_id]
            rfl
          have hmap_rhs :
              ProbabilityTheory.variance
                (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0)
                (kappaMuJointMeasure 1 μ Ω κ 0) =
              ProbabilityTheory.variance id
                ((kappaMuJointMeasure 1 μ Ω κ 0).map
                  (fun Z : Fin μ → Fin 1 → ℂ ↦ kappaMuJointPower Ω κ μ Z 0)) := by
            rw [ProbabilityTheory.variance_eq_integral hG_pow_meas.aemeasurable,
              ProbabilityTheory.variance_eq_integral aemeasurable_id,
              integral_map hG_pow_meas.aemeasurable (by fun_prop),
              integral_map hG_pow_meas.aemeasurable aestronglyMeasurable_id]
            rfl
          rw [hmap_lhs, hG_law.map_eq, ← hmap_rhs]
        exact heq_var.trans hkm
      have hG_mean : ∫ ω, G ω ∂Prob = Ω := by
        have hkm := kappaMu_mean_eq hΩ hκ hμ
        have h1 : ∫ ω, G ω ∂Prob = ∫ x : ℝ, id x ∂(Prob.map G) :=
          (integral_map hG_law.aemeasurable aestronglyMeasurable_id).symm
        rw [h1, hG_law.map_eq, integral_map hG_pow_meas.aemeasurable aestronglyMeasurable_id]
        exact hkm
      change ProbabilityTheory.variance G Prob =
          (∫ ω, (G ^ 2) ω ∂Prob) - (∫ ω, G ω ∂Prob) ^ 2 at hG_var
      have hsq_g : (∫ ω, (G ^ 2) ω ∂Prob) = ∫ ω, G ω ^ 2 ∂Prob := rfl
      rw [hsq_g, hG_var_val, hG_mean] at hG_var
      linarith
    change (∫ ω, P (B ω) ^ 2 ∂Prob) * (∫ ω, G ω ^ 2 ∂Prob) = _
    rw [hPB2, hG2]
  have hmean := singleInterferer_mean_eq hΩ hκ hμ hPbar hB_meas hG_meas hB_half hBG_indep hG_law
  change (∫ ω, (P (B ω) * G ω) ^ 2 ∂Prob) - (∫ ω, P (B ω) * G ω ∂Prob) ^ 2 = _
  rw [hsq_mean, hmean]
  ring

/-- Exact variance of aggregate interference:
`Var(J) = ∑_{i ∈ Iset} [q_{2,i} * (Ω^2 + σ_G^2) - Pbar_i^2 * Ω^2]`. -/
theorem aggregateInterference_variance_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {Prob : Measure Ω₀}
    [IsProbabilityMeasure Prob] {ι : Type*}
    {P : ι → Bool → ℝ} {Pbar : ι → ℝ} {B : ι → Ω₀ → Bool} {G : ι → Ω₀ → ℝ}
    {Ω κ : ℝ} {μ : ℕ} (hΩ : 0 < Ω) (hκ : 0 ≤ κ) (hμ : 1 ≤ μ)
    (Iset : Finset ι)
    (hPbar : ∀ i ∈ Iset, (P i false + P i true) / 2 = Pbar i)
    (hB_meas : ∀ i, Measurable (B i))
    (hG_meas : ∀ i, Measurable (G i))
    (hB_half : ∀ i ∈ Iset, Prob {ω | B i ω = false} = ENNReal.ofReal (1 / 2) ∧
      Prob {ω | B i ω = true} = ENNReal.ofReal (1 / 2))
    (hBG_indep : ∀ i ∈ Iset, ProbabilityTheory.IndepFun (B i) (G i) Prob)
    (hG_law : ∀ i ∈ Iset, HasLaw (G i)
      ((kappaMuJointMeasure 1 μ Ω κ 0).map (fun Z ↦ kappaMuJointPower Ω κ μ Z 0)) Prob)
    (h_indep : ProbabilityTheory.iIndepFun
      (fun i (ω : Ω₀) ↦ P i (B i ω) * G i ω) Prob) :
    ProbabilityTheory.variance
        (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) Iset) Prob =
      aggregateInterferenceVar Ω κ μ (fun i ↦ P i false) (fun i ↦ P i true) Pbar Iset := by
  have hsum_fn :
      (fun ω ↦ aggregateInterference P (fun i ↦ B i ω) (fun i ↦ G i ω) Iset) =
        ∑ i ∈ Iset, (fun ω ↦ P i (B i ω) * G i ω) := by
    ext ω
    simp [aggregateInterference_def]
  have hsingle : ∀ i ∈ Iset,
      MemLp (fun ω ↦ P i (B i ω) * G i ω) 2 Prob ∧
        ProbabilityTheory.variance (fun ω ↦ P i (B i ω) * G i ω) Prob =
          twoLevelSecondMoment (P i false) (P i true) * (Ω ^ 2 + kappaMuPowerVariance Ω κ μ) -
            Pbar i ^ 2 * Ω ^ 2 := fun i hi ↦
    singleInterferer_memLp_and_variance hΩ hκ hμ (hPbar i hi) (hB_meas i) (hG_meas i)
      (hB_half i hi) (hBG_indep i hi) (hG_law i hi)
  rw [hsum_fn, ProbabilityTheory.IndepFun.variance_sum
      (fun i hi ↦ (hsingle i hi).1)
      (fun i _ j _ hij ↦ h_indep.indepFun hij),
    aggregateInterferenceVar_def]
  exact Finset.sum_congr rfl fun i hi ↦ (hsingle i hi).2

end Papers.arxiv_2608_30104

end
