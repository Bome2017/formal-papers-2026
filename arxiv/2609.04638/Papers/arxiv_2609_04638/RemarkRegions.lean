module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.LogBounds

import Mathlib.Probability.Independence.Integration

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Figure 1 Parameter Regions, Bradley Weights, and Rademacher Witness (`arXiv:2609.04638`)

This module formalizes the Figure 1 parameter-region
partitions, Bradley's test weights of Remarks 2.5–2.8, and an explicit stationary $\rho$-mixing
Rademacher witness (`exists_rademacher_ibragimov_witness`) for Muneya Matsui, *"Can we further
improve the central limit theorem for stationary $\rho$-mixing sequences $?$"*, `arXiv:2609.04638`
(`v1`), proved under the standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section FigureOneRegions

/-- Figure 1(A) (`\label{fig:parameter_regions}`, Remark 2.5): the CLT-holds region
$\gamma \ge 2\alpha$ in the $(\alpha, \gamma)$-plane for $\rho(n) \sim \alpha (\log_2 n)^{-1}$. -/
def fig1ACltHolds (α γ : ℝ) : Prop :=
  0 < α ∧ 2 * α ≤ γ

/-- Figure 1(A) (`\label{fig:parameter_regions}`, Remark 2.5): the unresolved gap region
$d\alpha \le \gamma < 2\alpha$ depending on Bradley's constant $d > 0$. -/
def fig1AUnknown (d α γ : ℝ) : Prop :=
  0 < α ∧ d * α ≤ γ ∧ γ < 2 * α

/-- Figure 1(A) (`\label{fig:parameter_regions}`, Remark 2.5): the CLT-fails region
$0 < \gamma < d\alpha$ where Bradley's counterexample condition holds. -/
def fig1ACltFails (d α γ : ℝ) : Prop :=
  0 < α ∧ 0 < γ ∧ γ < d * α

lemma fig1ACltHolds_iff (α γ : ℝ) : fig1ACltHolds α γ ↔ 0 < α ∧ 2 * α ≤ γ := Iff.rfl

lemma fig1AUnknown_iff (d α γ : ℝ) :
    fig1AUnknown d α γ ↔ 0 < α ∧ d * α ≤ γ ∧ γ < 2 * α := Iff.rfl

lemma fig1ACltFails_iff (d α γ : ℝ) : fig1ACltFails d α γ ↔ 0 < α ∧ 0 < γ ∧ γ < d * α := Iff.rfl

/-- Pairwise disjointness of the three Figure 1(A) regions whenever $d \le 2$. -/
theorem fig1A_pairwise_disjoint {d : ℝ} (hd : d ≤ 2) (α γ : ℝ) :
    ¬ (fig1ACltHolds α γ ∧ fig1AUnknown d α γ) ∧
    ¬ (fig1ACltHolds α γ ∧ fig1ACltFails d α γ) ∧
    ¬ (fig1AUnknown d α γ ∧ fig1ACltFails d α γ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨_, h1⟩, ⟨_, _, h2⟩⟩; linarith
  · rintro ⟨⟨hα, h1⟩, ⟨_, _, h2⟩⟩; nlinarith
  · rintro ⟨⟨_, h1, _⟩, ⟨_, _, h2⟩⟩; linarith

/-- Trichotomy partitioning the positive quadrant $(\alpha, \gamma) \in (0, \infty)^2$ into the
three Figure 1(A) parameter regions when $0 < d \le 2$. -/
theorem fig1A_trichotomy {d α γ : ℝ} (_hd0 : 0 < d) (_hd2 : d ≤ 2) (hα : 0 < α) (hγ : 0 < γ) :
    fig1ACltHolds α γ ∨ fig1AUnknown d α γ ∨ fig1ACltFails d α γ := by
  by_cases h1 : 2 * α ≤ γ
  · exact Or.inl ⟨hα, h1⟩
  · push Not at h1
    by_cases h2 : d * α ≤ γ
    · exact Or.inr (Or.inl ⟨hα, h2, h1⟩)
    · push Not at h2
      exact Or.inr (Or.inr ⟨hα, hγ, h2⟩)

/-- Figure 1(B) (`\label{fig:parameter_regions}`, Remark 2.6): the CLT-holds region
$\gamma \in (0, 1/2)$ and $\alpha \le \gamma 2^{-(\gamma + 1)}$ along the borderline
$\beta + \gamma = 1$. -/
def fig1BCltHolds (α γ : ℝ) : Prop :=
  0 < α ∧ 0 < γ ∧ γ < 1 / 2 ∧ α ≤ γ * (2 : ℝ) ^ (-(γ + 1))

/-- Figure 1(B) (`\label{fig:parameter_regions}`, Remark 2.6): the CLT-fails region where
Bradley's counterexample condition applies ($\alpha > \gamma 2^{-\gamma} / d$, including the
boundary $\alpha = \gamma 2^{-\gamma} / d$ when $\gamma > 1/2$). -/
def fig1BCltFails (d α γ : ℝ) : Prop :=
  0 < α ∧ 0 < γ ∧ γ < 1 ∧
    (γ * (2 : ℝ) ^ (-γ) / d < α ∨ (1 / 2 < γ ∧ α = γ * (2 : ℝ) ^ (-γ) / d))

/-- Figure 1(B) (`\label{fig:parameter_regions}`, Remark 2.6): the unresolved gap region in
$(0, \infty) \times (0, 1)$ complementary to `fig1BCltHolds` and `fig1BCltFails`. -/
def fig1BUnknown (d α γ : ℝ) : Prop :=
  0 < α ∧ 0 < γ ∧ γ < 1 ∧ ¬ fig1BCltHolds α γ ∧ ¬ fig1BCltFails d α γ

lemma fig1BCltHolds_iff (α γ : ℝ) :
    fig1BCltHolds α γ ↔ 0 < α ∧ 0 < γ ∧ γ < 1 / 2 ∧ α ≤ γ * (2 : ℝ) ^ (-(γ + 1)) := Iff.rfl

lemma fig1BCltFails_iff (d α γ : ℝ) :
    fig1BCltFails d α γ ↔ 0 < α ∧ 0 < γ ∧ γ < 1 ∧
      (γ * (2 : ℝ) ^ (-γ) / d < α ∨ (1 / 2 < γ ∧ α = γ * (2 : ℝ) ^ (-γ) / d)) := Iff.rfl

lemma fig1BUnknown_iff (d α γ : ℝ) :
    fig1BUnknown d α γ ↔
      0 < α ∧ 0 < γ ∧ γ < 1 ∧ ¬ fig1BCltHolds α γ ∧ ¬ fig1BCltFails d α γ := Iff.rfl

/-- Pairwise disjointness and trichotomy of the Figure 1(B) parameter regions on
$(0, \infty) \times (0, 1)$ whenever $0 < d < 2$. -/
theorem fig1B_partition {d α γ : ℝ} (hd0 : 0 < d) (hd2 : d < 2)
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ (fig1BCltHolds α γ ∧ fig1BCltFails d α γ) ∧
    (fig1BCltHolds α γ ∨ fig1BUnknown d α γ ∨ fig1BCltFails d α γ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, _, hγ_half, hα_le⟩, ⟨_, _, _, hfail⟩⟩
    rcases hfail with hgt | ⟨hγ_gt, _⟩
    · have hpow : (2 : ℝ) ^ (-(γ + 1)) = (2 : ℝ) ^ (-γ) / 2 := by
        rw [show -(γ + 1) = -γ + (-1) by ring, Real.rpow_add (by norm_num),
          Real.rpow_neg_one, div_eq_mul_inv]
      have hcmp : γ * (2 : ℝ) ^ (-γ) / 2 < γ * (2 : ℝ) ^ (-γ) / d :=
        div_lt_div_of_pos_left (by positivity) hd0 hd2
      rw [hpow] at hα_le; linarith
    · linarith
  · by_cases hh : fig1BCltHolds α γ
    · exact Or.inl hh
    · by_cases hf : fig1BCltFails d α γ
      · exact Or.inr (Or.inr hf)
      · exact Or.inr (Or.inl ⟨hα, hγ0, hγ1, hh, hf⟩)

/-- Bradley's logarithmic test weight $q(x) = x^2 (\log_2^+ x)^\gamma$ from Remark 2.5(ii). -/
@[expose] noncomputable def bradleyWeightLog (γ x : ℝ) : ℝ :=
  x ^ 2 * log2Pos x ^ γ

/-- Bradley's stretched-exponential test weight $q(x) = x^2 \exp((\log_2^+ x)^\gamma)$ from
Remark 2.6(ii). -/
@[expose] noncomputable def bradleyWeightExp (γ x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (log2Pos x ^ γ)

/-- Bradley's iterated-logarithmic test weight $q(x) = x^2 (\log_2^{\vee 2} \log_2^+ x)^\gamma$
from Remark 2.7(ii). -/
@[expose] noncomputable def bradleyWeightIterLog (γ x : ℝ) : ℝ :=
  x ^ 2 * log2Vee2 (log2Pos x) ^ γ

/-- Bradley's iterated stretched-exponential test weight
$q(x) = x^2 \exp((\log_2^+ \log_2^+ x)^\gamma)$ from Remark 2.8(i). -/
@[expose] noncomputable def bradleyWeightIterExp (γ x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (log2Pos (log2Pos x) ^ γ)

lemma bradleyWeightLog_def (γ x : ℝ) : bradleyWeightLog γ x = x ^ 2 * log2Pos x ^ γ := rfl

lemma bradleyWeightExp_def (γ x : ℝ) :
    bradleyWeightExp γ x = x ^ 2 * Real.exp (log2Pos x ^ γ) := rfl

lemma bradleyWeightIterLog_def (γ x : ℝ) :
    bradleyWeightIterLog γ x = x ^ 2 * log2Vee2 (log2Pos x) ^ γ := rfl

lemma bradleyWeightIterExp_def (γ x : ℝ) :
    bradleyWeightIterExp γ x = x ^ 2 * Real.exp (log2Pos (log2Pos x) ^ γ) := rfl

end FigureOneRegions

section NonVacuityWitness

private noncomputable def rademacherFairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_rademacherFairCoin :
    IsProbabilityMeasure rademacherFairCoin := by
  refine ⟨?_⟩
  simp [rademacherFairCoin, ENNReal.inv_two_add_inv_two]

private def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

private def rademacherWitnessProcess (t : ℤ) (ω : ℤ → Bool) : ℝ :=
  rademacherSign (ω t)

/-- Concrete intended-domain non-vacuity witness: the i.i.d. symmetric Rademacher sequence
$X_t(\omega) = (-1)^{\mathbf{1}_{\omega_t = \mathrm{false}}}$ on $(\mathbb{Z} \to \mathrm{Bool},
\bigotimes_{t \in \mathbb{Z}} \mathrm{Bernoulli}(1/2))$ is strictly stationary, centered,
unit-variance ($\sigma_n = \sqrt{n} \to \infty$), satisfies $\rho(k) = 0$ for all $k \ge 1$,
and jointly satisfies `IbragimovCondition` together with all moment and mixing hypotheses of
`thm_main1`, `cor_clt_log_mixing`, `cor_clt_new_log_mixing`, `thm_Ibragimov`,
`peligrad_1987_clt_thm`, and `peligrad_1987_clt_cor12`. -/
theorem exists_rademacher_ibragimov_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (X : ℤ → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ μ ∧
      @IbragimovCondition Ω mΩ X μ ∧
      (∀ t : ℤ, ∀ ω : Ω, |X t ω| = 1) ∧
      (∀ k : ℕ, 1 ≤ k → @processRhoMixing Ω ℝ mΩ _ X μ k = 0) ∧
      (∀ n : ℕ, @partialSumStd Ω mΩ X μ n = Real.sqrt (n : ℝ)) ∧
      (∀ (G : ℝ → ℝ), Measurable G →
        Integrable (fun ω ↦ X 0 ω ^ 2 * G |X 0 ω|) μ) := by
  have : IsProbabilityMeasure rademacherFairCoin := isProbabilityMeasure_rademacherFairCoin
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ rademacherFairCoin
  let X : ℤ → (ℤ → Bool) → ℝ := rademacherWitnessProcess
  have hX_meas : ∀ t : ℤ, Measurable (X t) := fun t ↦
    Measurable.of_discrete.comp (measurable_pi_apply t)
  have hX_abs : ∀ t : ℤ, ∀ ω : ℤ → Bool, |X t ω| = 1 := by
    intro t ω
    dsimp only [X, rademacherWitnessProcess, rademacherSign]
    split_ifs <;> norm_num
  have hX_sq : ∀ t : ℤ, ∀ ω : ℤ → Bool, X t ω ^ 2 = 1 := by
    intro t ω; rw [← sq_abs, hX_abs t ω, one_pow]
  have hindep_coord : iIndepFun (fun (t : ℤ) (ω : ℤ → Bool) ↦ ω t) μ :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hindep_X : iIndepFun X μ :=
    hindep_coord.comp (fun _ ↦ rademacherSign) (fun _ ↦ Measurable.of_discrete)
  have hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω) := by
    rw [isStationaryIntLaw_iff]
    let ψ : (ℤ → Bool) → (ℤ → ℝ) := fun ω t ↦ rademacherSign (ω t)
    have hpsi : Measurable ψ := Measurable.of_eval hX_meas
    have hprob : IsProbabilityMeasure (μ.map fun ω t ↦ X t ω) := ⟨by simp⟩
    refine ⟨hprob, fun k ↦ ?_⟩
    have hcomm : intCoordShift k ∘ ψ = ψ ∘ intCoordShift k := by ext ω t; rfl
    have hmap_eq : (μ.map fun ω t ↦ X t ω) = μ.map ψ := rfl
    rw [hmap_eq, Measure.map_map (measurable_intCoordShift k) hpsi, hcomm,
      ← Measure.map_map hpsi (measurable_intCoordShift k),
      (isStationaryIntLaw_infinitePi rademacherFairCoin).map_intShift k]
  have hmap0 : μ.map (fun ω : ℤ → Bool ↦ ω 0) = rademacherFairCoin :=
    Measure.infinitePi_map_eval (fun _ : ℤ ↦ rademacherFairCoin) 0
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := by
    change ∫ ω : ℤ → Bool, rademacherSign (ω 0) ∂μ = 0
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hmap0]
    have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    rw [← setIntegral_univ, huniv, setIntegral_union hdisj (measurableSet_singleton false)
        Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn,
      MeasureTheory.integral_singleton, MeasureTheory.integral_singleton]
    have htrue : rademacherFairCoin.real {true} = 1 / 2 := by
      have h1 : rademacherFairCoin {true} = ENNReal.ofReal (1 / 2) := by
        simp [rademacherFairCoin, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : ENNReal.ofReal (rademacherFairCoin.real {true}) = ENNReal.ofReal (1 / 2) := by
        rwa [ofReal_measureReal]
      exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg (by norm_num)).mp h2
    have hfalse : rademacherFairCoin.real {false} = 1 / 2 := by
      have h1 : rademacherFairCoin {false} = ENNReal.ofReal (1 / 2) := by
        simp [rademacherFairCoin, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : ENNReal.ofReal (rademacherFairCoin.real {false}) = ENNReal.ofReal (1 / 2) := by
        rwa [ofReal_measureReal]
      exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg (by norm_num)).mp h2
    simp only [smul_eq_mul, htrue, hfalse, rademacherSign, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hmemLp : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦
    MemLp.of_bound (hX_meas t).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, hX_abs t ω])
  have hvar_each : ∀ t : ℤ, Var[X t; μ] = 1 := by
    intro t
    have hmean_t : ∫ ω, X t ω ∂μ = 0 := by
      have hmapt : μ.map (fun ω : ℤ → Bool ↦ ω t) = rademacherFairCoin :=
        Measure.infinitePi_map_eval (fun _ : ℤ ↦ rademacherFairCoin) t
      change ∫ ω : ℤ → Bool, rademacherSign (ω t) ∂μ = 0
      rw [← integral_map (measurable_pi_apply t).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hmapt, ← hmap0,
        integral_map (measurable_pi_apply 0).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      exact hmean0
    rw [variance_eq_sub (hmemLp t), hmean_t]
    simp [Pi.pow_apply, hX_sq t, integral_const, probReal_univ]
  have hrho_zero : ∀ k : ℕ, 1 ≤ k → processRhoMixing X μ k = 0 := fun k hk ↦
    processRhoMixing_eq_zero_of_iIndepFun hindep_X hX_meas hk
  have hstd_eq : ∀ n : ℕ, partialSumStd X μ n = Real.sqrt (n : ℝ) := by
    intro n
    rw [partialSumStd_def]
    congr 1
    have hsum_eq : partialSum X n = ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), X i := by
      ext ω; simp [partialSum_apply, shiftedPartialSum_apply]
    rw [hsum_eq, IndepFun.variance_sum (fun i _ ↦ hmemLp i)
      (fun i _ j _ hij ↦ hindep_X.indepFun hij)]
    simp only [hvar_each, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : (((n : ℤ) + 1 - 1).toNat : ℝ) = (n : ℝ) := by
      have : ((n : ℤ) + 1 - 1).toNat = n := by omega
      exact_mod_cast this
    exact hcard
  have hIbrag : IbragimovCondition X μ := by
    refine ⟨hX_meas, hstat, hmean0, hmemLp 0, ?_, ?_⟩
    · have h1 : (fun n : ℕ ↦ sigma X μ n) = fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
        ext n; rw [sigma_def, hstd_eq n]
      rw [h1]
      exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
      rw [rhoCoeff_def]; exact hrho_zero k hk
  refine ⟨ℤ → Bool, inferInstance, μ, X, inferInstance, hIbrag, hX_abs, hrho_zero, hstd_eq, ?_⟩
  intro G _
  have hpt : (fun ω ↦ X 0 ω ^ 2 * G |X 0 ω|) = fun _ ↦ G 1 := by
    ext ω; rw [hX_sq 0 ω, hX_abs 0 ω, one_mul]
  rw [hpt]
  exact integrable_const (G 1)

end NonVacuityWitness

end Papers.arxiv_2609_04638
