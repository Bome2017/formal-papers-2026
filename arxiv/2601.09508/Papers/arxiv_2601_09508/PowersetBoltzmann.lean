module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09508.PoissonIndependence

/-!
# Powerset Boltzmann Occupancy Sampler (Proposition 6)

This module formalizes Section 3 Proposition 6 (, Equations (9)–(10))
of Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`).

Specializing the occupancy model to the powerset box frequencies
`powersetBoltzmannFreq N z ℓ = Real.log (1 + z ^ N ℓ) / powersetLogGenFun N z` and a Poisson
ball count `M ~ Poiss(ln C(z))`, the realized finite subset `occupancyFinset M X` follows the
exact powerset Boltzmann distribution `powersetBoltzmannPMF N z γ = z ^ N(γ) / C(z)` on
`Finset A`.

## Main declarations

* `Papers.arxiv_2601_09508.powersetBoltzmannFreq`,
  `Papers.arxiv_2601_09508.powersetBoltzmannFreq_nonneg`,
  `Papers.arxiv_2601_09508.powersetLogGenFun_pos`,
  `Papers.arxiv_2601_09508.hasSum_powersetBoltzmannFreq`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_occupancyInd_eq_zero_powersetBoltzmann`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_occupancyInd_eq_one_powersetBoltzmann`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.prob_occupancyFinset_eq_powersetBoltzmannPMF`,
  `Papers.arxiv_2601_09508.powersetBoltzmannModel`,
  `Papers.arxiv_2601_09508.isOccupancyModel_powersetBoltzmannModel`,
  `Papers.arxiv_2601_09508.hasLaw_fst_powersetBoltzmannModel`,
  `Papers.arxiv_2601_09508.prob_occupancyFinset_powersetBoltzmannModel`,
  `Papers.arxiv_2601_09508.map_occupancyFinset_powersetBoltzmannModel_real_singleton`,
  `Papers.arxiv_2601_09508.hasSum_powersetBoltzmannPMF_eq_one`,
  `Papers.arxiv_2601_09508.tsum_powersetBoltzmannPMF_eq_one`:
  powerset Boltzmann occupancy frequencies, marginal inclusion laws, joint Boltzmann distribution on
  `Finset A`, canonical occupancy realization, and normalization (Proposition 6,
  Equations (9)–(10)).

## Source correspondence

* Section 3, Proposition 6 (, Equations (9)–(10), `main.tex`,
  lines 190–208) ↔ `powersetBoltzmannFreq`,
  `IsOccupancyModel.prob_occupancyInd_eq_one_powersetBoltzmann`,
  `IsOccupancyModel.prob_occupancyFinset_eq_powersetBoltzmannPMF`,
  `powersetBoltzmannModel`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Section 3, Proposition 6: Powerset Boltzmann occupancy sampler -/

section PowersetBoltzmann

/-- The box frequency distribution `f_ℓ = ln (1 + z ^ N(ℓ)) / ln C(z)` for sampling a powerset
Boltzmann model on `(A, N)` at parameter `z`. -/
def powersetBoltzmannFreq {A : Type*} (N : A → ℕ) (z : ℝ) (ℓ : A) : ℝ :=
  Real.log (1 + z ^ N ℓ) / powersetLogGenFun N z

theorem powersetBoltzmannFreq_def {A : Type*} (N : A → ℕ) (z : ℝ) (ℓ : A) :
    powersetBoltzmannFreq N z ℓ = Real.log (1 + z ^ N ℓ) / powersetLogGenFun N z := (rfl)

/-- For `0 ≤ z`, the powerset Boltzmann box frequencies are nonnegative. -/
theorem powersetBoltzmannFreq_nonneg {A : Type*} (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z) (ℓ : A) :
    0 ≤ powersetBoltzmannFreq N z ℓ := by
  rw [powersetBoltzmannFreq_def]
  exact div_nonneg (Real.log_nonneg (by linarith [pow_nonneg hz (N ℓ)]))
    (powersetLogGenFun_nonneg N hz)

/-- When `A` is nonempty, `0 < z`, and `∑' ℓ, Real.log (1 + z ^ N ℓ)` converges, the logarithmic
generating function `powersetLogGenFun N z` is strictly positive (so `powersetGenFun N z > 1`). -/
theorem powersetLogGenFun_pos {A : Type*} [Nonempty A] (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    0 < powersetLogGenFun N z := by
  obtain ⟨ℓ₀⟩ := ‹Nonempty A›
  have hpos₀ : 0 < Real.log (1 + z ^ N ℓ₀) :=
    Real.log_pos (by linarith [pow_pos hz (N ℓ₀)])
  rw [powersetLogGenFun_def]
  exact lt_of_lt_of_le hpos₀
    (hsum.le_tsum ℓ₀ fun ℓ _ ↦ Real.log_nonneg (by linarith [pow_nonneg hz.le (N ℓ)]))

/-- When `A` is nonempty, `0 < z`, and `∑' ℓ, Real.log (1 + z ^ N ℓ)` converges, the powerset
Boltzmann box frequencies `powersetBoltzmannFreq N z` form a probability distribution summing to
`1`. -/
theorem hasSum_powersetBoltzmannFreq {A : Type*} [Nonempty A] (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    HasSum (powersetBoltzmannFreq N z) 1 := by
  have hpos : powersetLogGenFun N z ≠ 0 := (powersetLogGenFun_pos N hz hsum).ne'
  have h1 : HasSum (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ) / powersetLogGenFun N z)
      (powersetLogGenFun N z / powersetLogGenFun N z) := by
    simpa only [← powersetLogGenFun_def] using hsum.hasSum.div_const (powersetLogGenFun N z)
  simpa only [← powersetBoltzmannFreq_def, div_self hpos] using h1

section OccupancyBoltzmann

variable {Ω A : Type*} [MeasurableSpace Ω] {M : Ω → ℕ} {X : ℕ → Ω → A} {P : Measure Ω}

/-- Under the powerset Boltzmann occupancy frequencies `powersetBoltzmannFreq N z` and Poisson ball
count `M ~ Poiss(ln C(z))`, box `ℓ` is empty with probability `1 / (1 + z ^ N(ℓ))`. -/
theorem IsOccupancyModel.prob_occupancyInd_eq_zero_powersetBoltzmann [Nonempty A]
    (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)))
    (h : IsOccupancyModel M X (powersetBoltzmannFreq N z) P)
    (hM : HasLaw M (poissonMeasure (powersetLogGenFun N z).toNNReal) P) (ℓ : A) :
    P.real {ω | occupancyInd M X ℓ ω = 0} = 1 / (1 + z ^ N ℓ) := by
  have hlog_pos : 0 < powersetLogGenFun N z := powersetLogGenFun_pos N hz hsum
  have hcoe : ((powersetLogGenFun N z).toNNReal : ℝ) = powersetLogGenFun N z :=
    Real.coe_toNNReal _ hlog_pos.le
  rw [h.prob_occupancyInd_eq_zero_of_hasLaw_poisson hM ℓ, powersetBoltzmannFreq_def, hcoe,
    neg_mul, mul_div_cancel₀ _ hlog_pos.ne', Real.exp_neg,
    Real.exp_log (by linarith [pow_pos hz (N ℓ)]), one_div]

/-- Under the powerset Boltzmann occupancy frequencies `powersetBoltzmannFreq N z` and Poisson ball
count `M ~ Poiss(ln C(z))`, box `ℓ` is occupied with probability `z ^ N(ℓ) / (1 + z ^ N(ℓ))`. -/
theorem IsOccupancyModel.prob_occupancyInd_eq_one_powersetBoltzmann [Nonempty A]
    (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)))
    (h : IsOccupancyModel M X (powersetBoltzmannFreq N z) P)
    (hM : HasLaw M (poissonMeasure (powersetLogGenFun N z).toNNReal) P) (ℓ : A) :
    P.real {ω | occupancyInd M X ℓ ω = 1} = z ^ N ℓ / (1 + z ^ N ℓ) := by
  have hlog_pos : 0 < powersetLogGenFun N z := powersetLogGenFun_pos N hz hsum
  have hcoe : ((powersetLogGenFun N z).toNNReal : ℝ) = powersetLogGenFun N z :=
    Real.coe_toNNReal _ hlog_pos.le
  have hden : 1 + z ^ N ℓ ≠ 0 := by linarith [pow_pos hz (N ℓ)]
  rw [h.prob_occupancyInd_eq_one_of_hasLaw_poisson hM ℓ, powersetBoltzmannFreq_def, hcoe,
    neg_mul, mul_div_cancel₀ _ hlog_pos.ne', Real.exp_neg,
    Real.exp_log (by linarith [pow_pos hz (N ℓ)])]
  field_simp
  ring

/-- Subset-containment probability for the realized subset `occupancyFinset M X` under the
powerset Boltzmann occupancy model: `ℙ(ν' ⊆ γ) = (∏ ℓ ∈ γ, (1 + z ^ N(ℓ))) / C(z)`. -/
theorem IsOccupancyModel.prob_subset_finset_powersetBoltzmann [Nonempty A]
    (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)))
    (h : IsOccupancyModel M X (powersetBoltzmannFreq N z) P)
    (hM : HasLaw M (poissonMeasure (powersetLogGenFun N z).toNNReal) P) (γ : Finset A) :
    P.real {ω | occupancyFinset M X ω ⊆ γ} =
      (∏ ℓ ∈ γ, (1 + z ^ N ℓ)) / powersetGenFun N z := by
  have hlog_pos : 0 < powersetLogGenFun N z := powersetLogGenFun_pos N hz hsum
  have hcoe : ((powersetLogGenFun N z).toNNReal : ℝ) = powersetLogGenFun N z :=
    Real.coe_toNNReal _ hlog_pos.le
  rw [h.prob_subset_finset γ, TauCeti.Probability.HasLaw.pgf_eq hM,
    TauCeti.Probability.pgf_poissonMeasure, hcoe]
  simp_rw [powersetBoltzmannFreq_def, ← Finset.sum_div]
  have harg : powersetLogGenFun N z *
      ((∑ ℓ ∈ γ, Real.log (1 + z ^ N ℓ)) / powersetLogGenFun N z - 1) =
      (∑ ℓ ∈ γ, Real.log (1 + z ^ N ℓ)) - powersetLogGenFun N z := by
    field_simp [hlog_pos.ne']
  rw [harg, Real.exp_sub, Real.exp_sum, ← powersetGenFun_def]
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  exact Real.exp_log (by linarith [pow_pos hz (N ℓ)])

/-- Finite-window cylinder probability under the powerset Boltzmann occupancy model. -/
theorem IsOccupancyModel.prob_occupancyInd_cylinder_powersetBoltzmann [Nonempty A] [DecidableEq A]
    (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)))
    (h : IsOccupancyModel M X (powersetBoltzmannFreq N z) P)
    (hM : HasLaw M (poissonMeasure (powersetLogGenFun N z).toNNReal) P)
    (E S : Finset A) :
    P.real {ω | (∀ ℓ ∈ S, occupancyInd M X ℓ ω = 1) ∧
        (∀ ℓ ∈ E \ S, occupancyInd M X ℓ ω = 0)} =
      (∏ ℓ ∈ S, (z ^ N ℓ / (1 + z ^ N ℓ))) *
        (∏ ℓ ∈ E \ S, (1 / (1 + z ^ N ℓ))) := by
  have hlog_pos : 0 < powersetLogGenFun N z := powersetLogGenFun_pos N hz hsum
  have hcoe : ((powersetLogGenFun N z).toNNReal : ℝ) = powersetLogGenFun N z :=
    Real.coe_toNNReal _ hlog_pos.le
  rw [h.prob_ind_cylinder_of_hasLaw_poisson hM E S]
  have hfac (ℓ : A) :
      Real.exp (-((powersetLogGenFun N z).toNNReal : ℝ) * powersetBoltzmannFreq N z ℓ) =
        1 / (1 + z ^ N ℓ) := by
    rw [hcoe, powersetBoltzmannFreq_def, neg_mul, mul_div_cancel₀ _ hlog_pos.ne',
      Real.exp_neg, Real.exp_log (by linarith [pow_pos hz (N ℓ)]), one_div]
  congr 1
  · refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [hfac ℓ]
    have hden : 1 + z ^ N ℓ ≠ 0 := by linarith [pow_pos hz (N ℓ)]
    field_simp
    ring
  · refine Finset.prod_congr rfl fun ℓ _ ↦ hfac ℓ

/-- Under the powerset Boltzmann frequencies `powersetBoltzmannFreq N z` and Poisson ball count
`M ~ Poiss(ln C(z))`, the realized finite subset `occupancyFinset M X` follows the powerset
Boltzmann distribution `powersetBoltzmannPMF N z γ = z ^ N(γ) / C(z)` on `Finset A`. -/
theorem IsOccupancyModel.prob_occupancyFinset_eq_powersetBoltzmannPMF [Nonempty A]
    (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)))
    (h : IsOccupancyModel M X (powersetBoltzmannFreq N z) P)
    (hM : HasLaw M (poissonMeasure (powersetLogGenFun N z).toNNReal) P) (γ : Finset A) :
    P.real {ω | occupancyFinset M X ω = γ} = powersetBoltzmannPMF N z γ := by
  classical
  have hlog_pos : 0 < powersetLogGenFun N z := powersetLogGenFun_pos N hz hsum
  have hcoe : ((powersetLogGenFun N z).toNNReal : ℝ) = powersetLogGenFun N z :=
    Real.coe_toNNReal _ hlog_pos.le
  rw [h.prob_occupancyFinset_eq γ]
  have hterm (T : Finset A) :
      TauCeti.Probability.pgf M P (∑ ℓ ∈ T, powersetBoltzmannFreq N z ℓ) =
        (∏ ℓ ∈ T, (1 + z ^ N ℓ)) / powersetGenFun N z := by
    rw [TauCeti.Probability.HasLaw.pgf_eq hM, TauCeti.Probability.pgf_poissonMeasure, hcoe]
    simp_rw [powersetBoltzmannFreq_def, ← Finset.sum_div]
    have harg : powersetLogGenFun N z *
        ((∑ ℓ ∈ T, Real.log (1 + z ^ N ℓ)) / powersetLogGenFun N z - 1) =
        (∑ ℓ ∈ T, Real.log (1 + z ^ N ℓ)) - powersetLogGenFun N z := by
      field_simp [hlog_pos.ne']
    rw [harg, Real.exp_sub, Real.exp_sum, ← powersetGenFun_def]
    congr 1
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    exact Real.exp_log (by linarith [pow_pos hz (N ℓ)])
  simp_rw [hterm]
  have hsum_alg :
      (∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) *
          ((∏ ℓ ∈ T, (1 + z ^ N ℓ)) / powersetGenFun N z)) =
        (∑ T ∈ γ.powerset, (∏ ℓ ∈ T, (1 + z ^ N ℓ)) * ∏ ℓ ∈ γ \ T, (-1 : ℝ)) /
          powersetGenFun N z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_powerset] at hT
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hT]
    ring
  rw [hsum_alg, ← Finset.prod_add (fun ℓ : A ↦ 1 + z ^ N ℓ) (fun _ : A ↦ (-1 : ℝ)) γ]
  have hnum : (∏ ℓ ∈ γ, ((1 + z ^ N ℓ) + (-1 : ℝ))) = z ^ powersetSize N γ := by
    simp_rw [add_neg_cancel_comm, powersetSize_def, Finset.prod_pow_eq_pow_sum]
  rw [hnum, powersetBoltzmannPMF_def]

/-- In any occupancy model, the realized finite subset map `occupancyFinset M X` is
measurable with respect to `Finset.instMeasurableSpace`. -/
theorem IsOccupancyModel.measurable_occupancyFinset {f : A → ℝ}
    (h : IsOccupancyModel M X f P) :
    Measurable (occupancyFinset M X) := by
  rw [measurable_finset_iff]
  intro ℓ
  have hpre : {ω | ℓ ∈ occupancyFinset M X ω} = {ω | occupancyMult M X ℓ ω ≠ 0} := by
    ext ω
    simp [mem_occupancyFinset_iff]
  change Measurable fun ω ↦ ℓ ∈ occupancyFinset M X ω
  apply measurable_to_countable
  intro y
  by_cases hy : ℓ ∈ occupancyFinset M X y
  · have hpre_y : (fun ω ↦ ℓ ∈ occupancyFinset M X ω) ⁻¹' {ℓ ∈ occupancyFinset M X y} =
        {ω | occupancyMult M X ℓ ω ≠ 0} := by
      ext ω
      simp [hy, mem_occupancyFinset_iff]
    rw [hpre_y]
    exact (h.measurable_occupancyMult ℓ (measurableSet_singleton 0)).compl
  · have hpre_y : (fun ω ↦ ℓ ∈ occupancyFinset M X ω) ⁻¹' {ℓ ∈ occupancyFinset M X y} =
        {ω | occupancyMult M X ℓ ω = 0} := by
      ext ω
      simp [hy, mem_occupancyFinset_iff]
    rw [hpre_y]
    exact h.measurable_occupancyMult ℓ (measurableSet_singleton 0)

end OccupancyBoltzmann

/-! ### Canonical realization on `OccupancySpace A` and normalization on `Finset A` -/

/-- Canonical occupancy probability measure on `OccupancySpace A` with Poisson ball count
`Poiss(ln C(z))` and box frequencies `powersetBoltzmannFreq N z` for `(A, N)` at parameter
`z > 0`. -/
def powersetBoltzmannModel {A : Type*} [Nonempty A] (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    Measure (OccupancySpace A) :=
  occupancyModelMeasure (poissonMeasure (powersetLogGenFun N z).toNNReal)
    (powersetBoltzmannFreq N z) (powersetBoltzmannFreq_nonneg N hz.le)
    (hasSum_powersetBoltzmannFreq N hz hsum)

theorem powersetBoltzmannModel_def {A : Type*} [Nonempty A] (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    powersetBoltzmannModel N hz hsum =
      occupancyModelMeasure (poissonMeasure (powersetLogGenFun N z).toNNReal)
        (powersetBoltzmannFreq N z) (powersetBoltzmannFreq_nonneg N hz.le)
        (hasSum_powersetBoltzmannFreq N hz hsum) := (rfl)

/-- The canonical powerset Boltzmann occupancy measure is a probability measure. -/
instance isProbabilityMeasure_powersetBoltzmannModel {A : Type*} [Nonempty A]
    (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    IsProbabilityMeasure (powersetBoltzmannModel N hz hsum) := by
  rw [powersetBoltzmannModel_def]
  infer_instance

/-- Under `powersetBoltzmannModel N hz hsum`, the ball count `Prod.fst` has law
`poissonMeasure (powersetLogGenFun N z).toNNReal`. -/
theorem hasLaw_fst_powersetBoltzmannModel {A : Type*} [Nonempty A] (N : A → ℕ) {z : ℝ}
    (hz : 0 < z) (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    HasLaw Prod.fst (poissonMeasure (powersetLogGenFun N z).toNNReal)
      (powersetBoltzmannModel N hz hsum) := by
  rw [powersetBoltzmannModel_def]
  exact hasLaw_fst_occupancyModelMeasure _ _ _ _

/-- The canonical measure `powersetBoltzmannModel N hz hsum` satisfies `IsOccupancyModel`
with box frequencies `powersetBoltzmannFreq N z`. -/
theorem isOccupancyModel_powersetBoltzmannModel {A : Type*} [Nonempty A] (N : A → ℕ) {z : ℝ}
    (hz : 0 < z) (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    IsOccupancyModel Prod.fst (fun k (ω : OccupancySpace A) ↦ (ω.2 k).val)
      (powersetBoltzmannFreq N z) (powersetBoltzmannModel N hz hsum) := by
  rw [powersetBoltzmannModel_def]
  exact isOccupancyModel_occupancyModelMeasure _ _ _ _

/-- Under the canonical measure `powersetBoltzmannModel N hz hsum`, the realized subset
`occupancyFinset Prod.fst (fun k ω ↦ (ω.2 k).val)` hits every finite set `γ : Finset A` with
probability `powersetBoltzmannPMF N z γ`. -/
theorem prob_occupancyFinset_powersetBoltzmannModel {A : Type*} [Nonempty A] (N : A → ℕ)
    {z : ℝ} (hz : 0 < z) (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)))
    (γ : Finset A) :
    (powersetBoltzmannModel N hz hsum).real
        {ω | occupancyFinset Prod.fst (fun k (ω : OccupancySpace A) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF N z γ :=
  (isOccupancyModel_powersetBoltzmannModel N hz hsum).prob_occupancyFinset_eq_powersetBoltzmannPMF
    N hz hsum (hasLaw_fst_powersetBoltzmannModel N hz hsum) γ

private lemma countable_of_summable_powersetLog {A : Type*} (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    Countable A := by
  have hsupp : Function.support (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ)) = Set.univ := by
    ext ℓ
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (Real.log_pos (by linarith [pow_pos hz (N ℓ)])).ne'
  have hcnt_univ : (Set.univ : Set A).Countable := hsupp ▸ hsum.countable_support
  exact Set.countable_univ_iff.mp hcnt_univ

/-- The pushforward of `powersetBoltzmannModel N hz hsum` along `occupancyFinset` assigns mass
`powersetBoltzmannPMF N z γ` to every singleton `{γ}`. -/
theorem map_occupancyFinset_powersetBoltzmannModel_real_singleton {A : Type*} [Nonempty A]
    (N : A → ℕ) {z : ℝ} (hz : 0 < z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) (γ : Finset A) :
    (Measure.map (occupancyFinset Prod.fst (fun k (ω : OccupancySpace A) ↦ (ω.2 k).val))
        (powersetBoltzmannModel N hz hsum)).real {γ} =
      powersetBoltzmannPMF N z γ := by
  have hcnt : Countable A := countable_of_summable_powersetLog N hz hsum
  have hmeas : Measurable (occupancyFinset (Prod.fst : OccupancySpace A → ℕ)
      (fun k ω ↦ (ω.2 k).val)) :=
    (isOccupancyModel_powersetBoltzmannModel N hz hsum).measurable_occupancyFinset
  rw [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton γ), ← measureReal_def]
  exact prob_occupancyFinset_powersetBoltzmannModel N hz hsum γ

/-- When `0 ≤ z` and `∑' ℓ, Real.log (1 + z ^ N ℓ)` converges, the powerset Boltzmann weights
`powersetBoltzmannPMF N z γ` over all `γ : Finset A` have `HasSum` equal to `1`. -/
theorem hasSum_powersetBoltzmannPMF_eq_one {A : Type*} (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    HasSum (powersetBoltzmannPMF N z) 1 := by
  classical
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · let S₀ : Set A := {ℓ : A | N ℓ = 0}
    have hS₀_fin : S₀.Finite := by
      have hsub : S₀ ⊆ {ℓ : A | Real.log 2 ≤ Real.log (1 + (0 : ℝ) ^ N ℓ)} := by
        intro ℓ hℓ
        simp only [S₀, Set.mem_ofPred_eq] at hℓ
        simp [hℓ]
        norm_num
      have hcof : {ℓ : A | Real.log 2 ≤ Real.log (1 + (0 : ℝ) ^ N ℓ)}.Finite := by
        have htend := hsum.tendsto_cofinite_zero
        have hlt := htend (Iio_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
        change {ℓ : A | Real.log (1 + (0 : ℝ) ^ N ℓ) < Real.log 2} ∈ cofinite at hlt
        rw [Filter.mem_cofinite] at hlt
        simpa only [Set.compl_ofPred, not_lt] using hlt
      exact hcof.subset hsub
    let F₀ : Finset A := hS₀_fin.toFinset
    have hlog_eq : powersetLogGenFun N 0 = (F₀.card : ℝ) * Real.log 2 := by
      rw [powersetLogGenFun_def, tsum_eq_sum (s := F₀)]
      · have hsum_F₀ : ∑ ℓ ∈ F₀, Real.log (1 + (0 : ℝ) ^ N ℓ) =
            ∑ _ℓ ∈ F₀, Real.log 2 := by
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          have hN0 : N ℓ = 0 := hS₀_fin.mem_toFinset.mp hℓ
          simp [hN0]
          norm_num
        rw [hsum_F₀, Finset.sum_const, nsmul_eq_mul]
      · intro ℓ hℓ
        have hN0 : N ℓ ≠ 0 := fun h0 ↦ hℓ (hS₀_fin.mem_toFinset.mpr h0)
        simp [zero_pow hN0]
    have hC_eq : powersetGenFun N 0 = (2 : ℝ) ^ F₀.card := by
      rw [powersetGenFun_def, hlog_eq, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hsupp : ∀ γ ∉ F₀.powerset, powersetBoltzmannPMF N 0 γ = 0 := by
      intro γ hγ
      rw [Finset.mem_powerset, Finset.not_subset] at hγ
      rcases hγ with ⟨ℓ, hℓγ, hℓF₀⟩
      have hN0 : N ℓ ≠ 0 := fun h0 ↦ hℓF₀ (hS₀_fin.mem_toFinset.mpr h0)
      have hsz_pos : powersetSize N γ ≠ 0 := by
        have hle : N ℓ ≤ powersetSize N γ := by
          rw [powersetSize_def]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hℓγ
        omega
      rw [powersetBoltzmannPMF_def, zero_pow hsz_pos, zero_div]
    have hfin_sum : ∑ γ ∈ F₀.powerset, powersetBoltzmannPMF N 0 γ = 1 := by
      have hterm : ∑ γ ∈ F₀.powerset, powersetBoltzmannPMF N 0 γ =
          ∑ _γ ∈ F₀.powerset, (1 / (2 : ℝ) ^ F₀.card) := by
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        rw [Finset.mem_powerset] at hγ
        have hsz0 : powersetSize N γ = 0 := by
          rw [powersetSize_def]
          exact Finset.sum_eq_zero fun ℓ hℓ ↦ hS₀_fin.mem_toFinset.mp (hγ hℓ)
        rw [powersetBoltzmannPMF_def, hsz0, pow_zero, hC_eq]
      rw [hterm, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, one_div]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    rw [← hfin_sum]
    exact hasSum_sum_of_ne_finset_zero hsupp
  · by_cases hne : Nonempty A
    · have hcnt : Countable A := countable_of_summable_powersetLog N hz_pos hsum
      let _ : Nonempty A := hne
      let P_out : Measure (Finset A) :=
        Measure.map (occupancyFinset Prod.fst (fun k (ω : OccupancySpace A) ↦ (ω.2 k).val))
          (powersetBoltzmannModel N hz_pos hsum)
      have hmeas : Measurable (occupancyFinset (Prod.fst : OccupancySpace A → ℕ)
          (fun k ω ↦ (ω.2 k).val)) :=
        (isOccupancyModel_powersetBoltzmannModel N hz_pos hsum).measurable_occupancyFinset
      have hprob : IsProbabilityMeasure P_out := inferInstance
      have hmass (γ : Finset A) : P_out.real {γ} = powersetBoltzmannPMF N z γ :=
        map_occupancyFinset_powersetBoltzmannModel_real_singleton N hz_pos hsum γ
      have huniv : P_out Set.univ = ∑' γ : Finset A, P_out {γ} := by
        have hdisj : Pairwise (fun γ₁ γ₂ : Finset A ↦ Disjoint ({γ₁} : Set (Finset A)) {γ₂}) :=
          fun a b hab ↦ Set.disjoint_singleton.mpr hab
        have hU : (⋃ γ : Finset A, ({γ} : Set (Finset A))) = Set.univ :=
          Set.iUnion_of_singleton _
        simpa only [hU] using measure_iUnion hdisj fun γ ↦ measurableSet_singleton γ
      have htsum_ne_top : (∑' γ : Finset A, ((P_out {γ}).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
        have hcoe_eq : (fun γ : Finset A ↦ ((P_out {γ}).toNNReal : ℝ≥0∞)) =
            fun γ ↦ P_out {γ} := funext fun γ ↦ ENNReal.coe_toNNReal (measure_ne_top P_out _)
        rw [hcoe_eq, ← huniv]
        exact measure_ne_top P_out Set.univ
      have hsumm_nn : Summable (fun γ : Finset A ↦ (P_out {γ}).toNNReal) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_ne_top
      have hsumm_real : Summable (fun γ : Finset A ↦ P_out.real {γ}) :=
        NNReal.summable_coe.mpr hsumm_nn
      have htsum_one : (∑' γ : Finset A, P_out.real {γ}) = 1 := by
        simp_rw [measureReal_def]
        rw [← ENNReal.tsum_toReal_eq fun γ ↦ measure_ne_top P_out _, ← huniv,
          ← measureReal_def, probReal_univ]
      have hhasSum : HasSum (fun γ : Finset A ↦ P_out.real {γ}) 1 := by
        rw [← htsum_one]
        exact hsumm_real.hasSum
      rwa [show (fun γ : Finset A ↦ P_out.real {γ}) = powersetBoltzmannPMF N z from funext hmass]
        at hhasSum
    · have hempty : IsEmpty A := not_nonempty_iff.mp hne
      have hpmf_empty : powersetBoltzmannPMF N z ∅ = 1 := by
        have hlog0 : powersetLogGenFun N z = 0 := by
          rw [powersetLogGenFun_def, tsum_empty]
        rw [powersetBoltzmannPMF_def, powersetSize_empty, pow_zero, powersetGenFun_def, hlog0,
          Real.exp_zero, div_one]
      have hsingle : ∀ γ : Finset A, γ = ∅ := fun γ ↦ Finset.eq_empty_of_isEmpty γ
      have heq_fn : powersetBoltzmannPMF N z = fun _ ↦ 1 :=
        funext fun γ ↦ by rw [hsingle γ, hpmf_empty]
      rw [heq_fn]
      simp

/-- When `0 ≤ z` and `∑' ℓ, Real.log (1 + z ^ N ℓ)` converges, the powerset Boltzmann weights
sum to `1` over `Finset A`. -/
theorem tsum_powersetBoltzmannPMF_eq_one {A : Type*} (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    ∑' γ : Finset A, powersetBoltzmannPMF N z γ = 1 :=
  (hasSum_powersetBoltzmannPMF_eq_one N hz hsum).tsum_eq

/-- When `0 ≤ z` and `∑' ℓ, Real.log (1 + z ^ N ℓ)` converges, the powerset generating series
`∑' γ : Finset A, z ^ powersetSize N γ` has `HasSum` equal to `powersetGenFun N z`. -/
theorem hasSum_pow_powersetSize {A : Type*} (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    HasSum (fun γ : Finset A ↦ z ^ powersetSize N γ) (powersetGenFun N z) := by
  have h1 := (hasSum_powersetBoltzmannPMF_eq_one N hz hsum).mul_right (powersetGenFun N z)
  rw [one_mul] at h1
  refine h1.congr_fun fun γ ↦ ?_
  rw [powersetBoltzmannPMF_def, div_mul_cancel₀ _ (powersetGenFun_ne_zero N z)]

/-- When `0 ≤ z` and `∑' ℓ, Real.log (1 + z ^ N ℓ)` converges, the ordinary generating function
`combGenFun (powersetSize N) z` on `Finset A` coincides with `powersetGenFun N z`. -/
theorem combGenFun_powersetSize_eq_powersetGenFun {A : Type*} (N : A → ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) :
    combGenFun (powersetSize N) z = powersetGenFun N z := by
  rw [combGenFun_def, (hasSum_pow_powersetSize N hz hsum).tsum_eq]

/-- When `0 ≤ z` and `∑' ℓ, Real.log (1 + z ^ N ℓ)` converges, the general Boltzmann weight
`boltzmannWeight (powersetSize N) z γ` on `Finset A` coincides with `powersetBoltzmannPMF N z γ`. -/
theorem boltzmannWeight_powersetSize_eq_powersetBoltzmannPMF {A : Type*} (N : A → ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hsum : Summable (fun ℓ : A ↦ Real.log (1 + z ^ N ℓ))) (γ : Finset A) :
    boltzmannWeight (powersetSize N) z γ = powersetBoltzmannPMF N z γ := by
  rw [boltzmannWeight_def, powersetBoltzmannPMF_def,
    combGenFun_powersetSize_eq_powersetGenFun N hz hsum]

end PowersetBoltzmann

end Papers.arxiv_2601_09508
