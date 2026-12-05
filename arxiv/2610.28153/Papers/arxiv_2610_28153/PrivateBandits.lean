module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Lower bounds for Bayesian CVaR in interactive problems with
   local differential privacy", arXiv:2610.28153 (v1), https://arxiv.org/abs/2610.28153.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28153.GeneralizedFano
public import Papers.arxiv_2610_28153.AdaptiveKL
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Gaussian Multi-Armed Bandits under Sequential Local Differential Privacy

This module formalizes Bayesian Conditional Value-at-Risk (CVaR) lower bounds for `K`-armed
Gaussian stochastic bandits under sequential local differential privacy (LDP) under standard Lean
axioms:

* Released-transcript pull counts `ldpArmPullCount` and cumulative pseudo-regret `ldpPseudoRegret`
  over arbitrary released observation spaces `Z`, with exact specialization bridges to
  `armPullCount` and `pseudoRegret` at `Z = ℝ`, pathwise pull conservation, measurability,
  boundedness, and uniform-prior average regret identity, together with the raw Gaussian bandit
  and null reference environments `gaussianRawBanditEnv` and `gaussianRawNullBanditEnv`.
* Reference excess-loss lower bounds on `ldpPseudoRegret` under `uniformArmPrior K`, raw Gaussian
  total-variation bounds via Pinsker's inequality and Gaussian KL divergence, and adaptive
  released-transcript KL divergence bounds per optimal arm and averaged across `uniformArmPrior K`.
* Fixed-prior Bayesian CVaR lower bounds for general privacy schedules and small-privacy schedules
  (`ε t ≤ 1`), optimized gap selection (`gaussianLDPBanditOptGapSq`, `gaussianLDPBanditOptGap`),
  homogeneous privacy minimax-style rates for general `K ≥ 2` and `K = 2` (both on the sharp tail
  sub-range for `gaussianLDPBanditOptGap` and unconditionally across all `α ∈ (0, 1)` via
  `gaussianLDPBanditRateGap`), a genuine-carrier counterexample near the threshold
  `1 - α = K / (8 (K - 1))`, and the zero-privacy `Λ_T = 0` lower bound.
-/

public section

namespace Papers.arxiv_2610_28153

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Released-Transcript Bandit Setup, Regret, and Raw Environments -/

/-- Number of pulls `N_j(T)` of arm `j : Fin K` along a `T`-round released bandit transcript
`h : Transcript (Fin K) Z T`. -/
def ldpArmPullCount {K T : ℕ} {Z : Type*} (j : Fin K) (h : Transcript (Fin K) Z T) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ (h t).1 = j).card

/-- Unapplied definitional equality for `ldpArmPullCount`. -/
theorem ldpArmPullCount_def {K T : ℕ} (Z : Type*) (j : Fin K) :
    ldpArmPullCount (T := T) (Z := Z) j =
      fun h ↦ (Finset.univ.filter fun t : Fin T ↦ (h t).1 = j).card := by
  rfl

@[simp, grind =]
theorem ldpArmPullCount_apply {K T : ℕ} {Z : Type*} (j : Fin K)
    (h : Transcript (Fin K) Z T) :
    ldpArmPullCount j h = (Finset.univ.filter fun t : Fin T ↦ (h t).1 = j).card := by rfl

/-- At `Z = ℝ`, `ldpArmPullCount` coincides with `armPullCount`. -/
@[simp]
theorem ldpArmPullCount_real_eq {K T : ℕ} :
    (ldpArmPullCount (K := K) (T := T) (Z := ℝ)) = armPullCount := by
  ext j h
  rw [ldpArmPullCount_apply, armPullCount_apply]

/-- Each arm's pull count over `T` rounds on a released transcript is at most `T`. -/
theorem ldpArmPullCount_le {K T : ℕ} {Z : Type*} (j : Fin K)
    (h : Transcript (Fin K) Z T) :
    ldpArmPullCount j h ≤ T := by
  rw [ldpArmPullCount_apply]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)

/-- Pathwise conservation of pulls across `Fin K` on any released transcript:
`∑ j : Fin K, ldpArmPullCount j h = T`. -/
theorem sum_ldpArmPullCount {K T : ℕ} {Z : Type*} (h : Transcript (Fin K) Z T) :
    ∑ j : Fin K, ldpArmPullCount j h = T := by
  simp only [ldpArmPullCount_apply]
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin T))) (t := (Finset.univ : Finset (Fin K)))
    (f := fun t : Fin T ↦ (h t).1) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hcard, Finset.card_univ, Fintype.card_fin]

/-- Measurability of `ldpArmPullCount j` on `Transcript (Fin K) Z T`. -/
theorem measurable_ldpArmPullCount {K T : ℕ} {Z : Type*} [MeasurableSpace Z] (j : Fin K) :
    Measurable (ldpArmPullCount (K := K) (T := T) (Z := Z) j) := by
  have heq : ldpArmPullCount (K := K) (T := T) (Z := Z) j =
      fun h : Transcript (Fin K) Z T ↦ ∑ t : Fin T, if (h t).1 = j then (1 : ℕ) else 0 := by
    funext h
    rw [ldpArmPullCount_apply, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hproj : Measurable fun h : Transcript (Fin K) Z T ↦ (h t).1 :=
    measurable_fst.comp (measurable_pi_apply t)
  exact Measurable.ite (hproj (MeasurableSet.singleton j)) measurable_const measurable_const

/-- Cumulative `T`-round pseudo-regret `g * (T - N_j(T))` on a released transcript under optimal
arm `j = p.1`. -/
def ldpPseudoRegret {K T : ℕ} {Z : Type*} (g : ℝ)
    (p : Fin K × Transcript (Fin K) Z T) : ℝ :=
  g * ((T : ℝ) - (ldpArmPullCount p.1 p.2 : ℝ))

/-- Unapplied definitional equality for `ldpPseudoRegret`. -/
theorem ldpPseudoRegret_def {K T : ℕ} (Z : Type*) (g : ℝ) :
    ldpPseudoRegret (K := K) (T := T) (Z := Z) g =
      fun p ↦ g * ((T : ℝ) - (ldpArmPullCount p.1 p.2 : ℝ)) := by rfl

@[simp, grind =]
theorem ldpPseudoRegret_apply {K T : ℕ} {Z : Type*} (g : ℝ)
    (p : Fin K × Transcript (Fin K) Z T) :
    ldpPseudoRegret g p = g * ((T : ℝ) - (ldpArmPullCount p.1 p.2 : ℝ)) := by rfl

/-- At `Z = ℝ`, `ldpPseudoRegret` coincides with `pseudoRegret`. -/
@[simp]
theorem ldpPseudoRegret_real_eq {K T : ℕ} :
    (ldpPseudoRegret (K := K) (T := T) (Z := ℝ)) = pseudoRegret := by
  ext g p
  rw [ldpPseudoRegret_apply, pseudoRegret_apply, ldpArmPullCount_real_eq]

/-- Joint measurability of `ldpPseudoRegret g` on `Fin K × Transcript (Fin K) Z T`. -/
theorem measurable_ldpPseudoRegret {K T : ℕ} {Z : Type*} [MeasurableSpace Z] (g : ℝ) :
    Measurable (ldpPseudoRegret (K := K) (T := T) (Z := Z) g) := by
  rw [ldpPseudoRegret_def]
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hpull : Measurable fun p : Fin K × Transcript (Fin K) Z T ↦
      (ldpArmPullCount p.1 p.2 : ℝ) := by
    have hsum : (fun p : Fin K × Transcript (Fin K) Z T ↦ (ldpArmPullCount p.1 p.2 : ℝ)) =
        fun p ↦ ∑ j : Fin K, if p.1 = j then (ldpArmPullCount j p.2 : ℝ) else 0 := by
      funext p
      simp
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Measurable.ite (measurable_fst (MeasurableSet.singleton j))
      (hcast.comp ((measurable_ldpArmPullCount j).comp measurable_snd)) measurable_const
  fun_prop

/-- For `0 ≤ g`, `ldpPseudoRegret g p` lies in `[0, T * g]`. -/
theorem ldpPseudoRegret_bounds {K T : ℕ} {Z : Type*} {g : ℝ} (hg : 0 ≤ g)
    (p : Fin K × Transcript (Fin K) Z T) :
    0 ≤ ldpPseudoRegret g p ∧ ldpPseudoRegret g p ≤ (T : ℝ) * g := by
  rw [ldpPseudoRegret_apply]
  have hle : (ldpArmPullCount p.1 p.2 : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr (ldpArmPullCount_le p.1 p.2)
  have hnn : 0 ≤ (ldpArmPullCount p.1 p.2 : ℝ) := Nat.cast_nonneg _
  exact ⟨mul_nonneg hg (sub_nonneg.mpr hle), by nlinarith⟩

/-- Bochner integrability of `ldpPseudoRegret g` (`0 ≤ g`) under any finite measure. -/
theorem integrable_ldpPseudoRegret {K T : ℕ} {Z : Type*} [MeasurableSpace Z] {g : ℝ}
    (hg : 0 ≤ g) (P : Measure (Fin K × Transcript (Fin K) Z T)) [IsFiniteMeasure P] :
    Integrable (ldpPseudoRegret g) P :=
  integrable_of_nonneg_of_le (measurable_ldpPseudoRegret g).aemeasurable
    (Filter.Eventually.of_forall (ldpPseudoRegret_bounds hg))

/-- Pathwise average of `ldpPseudoRegret` across `Fin K` (`0 < K`):
`(K : ℝ)⁻¹ * ∑ j : Fin K, ldpPseudoRegret g (j, h) = ((K : ℝ) - 1) / K * g * T`. -/
theorem avg_ldpPseudoRegret_eq {K T : ℕ} {Z : Type*} (hK : 0 < K) (g : ℝ)
    (h : Transcript (Fin K) Z T) :
    (K : ℝ)⁻¹ * ∑ j : Fin K, ldpPseudoRegret g (j, h) = ((K : ℝ) - 1) / K * g * T := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum : ∑ j : Fin K, ldpPseudoRegret g (j, h) = g * (((K : ℝ) - 1) * (T : ℝ)) := by
    simp only [ldpPseudoRegret_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, sum_ldpArmPullCount]
    ring
  rw [hsum]
  field_simp [hKne]

/-- Raw `K`-armed Gaussian stochastic bandit environment with optimal-arm model `Fin K`, gap `g`,
reward standard deviation `σ`, and released observation space `Z`. -/
noncomputable def gaussianRawBanditEnv (K : ℕ) (g σ : ℝ) (Z : Type*) [MeasurableSpace Z]
    (T : ℕ) : RawObsEnv (Fin K) (Fin K) ℝ Z T :=
  RawObsEnv.ofStationaryKernel T (gaussianBanditObsKernel K g σ)

/-- Definitional equality for `gaussianRawBanditEnv`. -/
theorem gaussianRawBanditEnv_def (K : ℕ) (g σ : ℝ) (Z : Type*) [MeasurableSpace Z] (T : ℕ) :
    gaussianRawBanditEnv K g σ Z T =
      RawObsEnv.ofStationaryKernel T (gaussianBanditObsKernel K g σ) := by rfl

@[simp, grind =]
theorem gaussianRawBanditEnv_rawObsKernel_apply (K : ℕ) (g σ : ℝ) (Z : Type*)
    [MeasurableSpace Z] (T : ℕ) (t : Fin T) (p : Fin K × (History (Fin K) Z t.1 × Fin K)) :
    (gaussianRawBanditEnv K g σ Z T).rawObsKernel t p = gaussianBanditObs K g σ p.1 p.2.2 := by
  rw [gaussianRawBanditEnv_def, RawObsEnv.ofStationaryKernel_rawObsKernel_apply,
    gaussianBanditObsKernel_apply]

/-- Null reference raw `K`-armed Gaussian bandit environment where every arm yields `𝒩(0, σ²)`. -/
noncomputable def gaussianRawNullBanditEnv (K : ℕ) (σ : ℝ) (Z : Type*) [MeasurableSpace Z]
    (T : ℕ) : RawObsEnv Unit (Fin K) ℝ Z T :=
  RawObsEnv.ofStationaryKernel T
    ((gaussianMeanObsKernel σ).comap (fun _ ↦ (0 : ℝ)) measurable_const)

/-- Definitional equality for `gaussianRawNullBanditEnv`. -/
theorem gaussianRawNullBanditEnv_def (K : ℕ) (σ : ℝ) (Z : Type*) [MeasurableSpace Z] (T : ℕ) :
    gaussianRawNullBanditEnv K σ Z T =
      RawObsEnv.ofStationaryKernel T
        ((gaussianMeanObsKernel σ).comap (fun _ ↦ (0 : ℝ)) measurable_const) := by rfl

@[simp, grind =]
theorem gaussianRawNullBanditEnv_rawObsKernel_apply (K : ℕ) (σ : ℝ) (Z : Type*)
    [MeasurableSpace Z] (T : ℕ) (t : Fin T) (p : Unit × (History (Fin K) Z t.1 × Fin K)) :
    (gaussianRawNullBanditEnv K σ Z T).rawObsKernel t p =
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [gaussianRawNullBanditEnv_def, RawObsEnv.ofStationaryKernel_rawObsKernel_apply,
    Kernel.comap_apply, gaussianMeanObsKernel_apply]

/-- Nonnegativity and horizon-gap upper bound `0 ≤ ldpBayesianCVaRReal ≤ T * g` for `0 < K`,
`0 ≤ g`, and `α ∈ Set.Ioo 0 1`. -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_bounds {K T : ℕ} (hK : 0 < K) {Z : Type*}
    [MeasurableSpace Z] {g σ α : ℝ} (hg : 0 ≤ g) (hα : α ∈ Set.Ioo 0 1)
    (alg : LDPProcedure (Fin K) ℝ Z T) :
    0 ≤ ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg α
        (ldpPseudoRegret g) ∧
      ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg α
        (ldpPseudoRegret g) ≤ (T : ℝ) * g := by
  have : NeZero K := ⟨hK.ne'⟩
  have hint := integrable_ldpPseudoRegret hg
    (ldpBayesianJointLaw (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg)
  have hcoe := ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal hα hint
  refine ⟨?_, ?_⟩
  · rw [← EReal.coe_nonneg, ← hcoe, ldpBayesianCVaR_apply, bayesianCVaR_apply]
    exact cvarEReal_nonneg hα
      (Filter.Eventually.of_forall fun p ↦ (ldpPseudoRegret_bounds hg p).1)
  · rw [← EReal.coe_le_coe_iff, ← hcoe, ldpBayesianCVaR_apply, bayesianCVaR_apply,
      cvarEReal_apply]
    refine (iInf_le _ ((T : ℝ) * g)).trans ?_
    rw [cvarERealObj_apply]
    have hzero : ∀ p : Fin K × Transcript (Fin K) Z T,
        ENNReal.ofReal (max (ldpPseudoRegret g p - (T : ℝ) * g) 0) = 0 := fun p ↦ by
      rw [max_eq_right (sub_nonpos.mpr (ldpPseudoRegret_bounds hg p).2), ENNReal.ofReal_zero]
    simp_rw [hzero]
    simp

/-- When `Z` is nonempty, `0 < K`, `0 ≤ g`, `α ∈ Set.Ioo 0 1`, and `∀ t, 0 ≤ ε t`, the extended
optimal Bayesian CVaR `optimalLDPBayesianCVaR` equals the coerced real infimum of
`ldpBayesianCVaRReal` over `{alg // IsSequentialLDP ε alg}`. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_eq_coe_iInf {K T : ℕ} (hK : 0 < K)
    {Z : Type*} [MeasurableSpace Z] [Nonempty Z] {g σ α : ℝ} (hg : 0 ≤ g)
    (hα : α ∈ Set.Ioo 0 1) {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) :
    optimalLDPBayesianCVaR ε (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) α
        (ldpPseudoRegret g) =
      ((⨅ alg : {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a},
        ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg.1 α
          (ldpPseudoRegret g) : ℝ) : EReal) := by
  have : NeZero K := ⟨hK.ne'⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have : Nonempty {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a} :=
    exists_isSequentialLDP hε
  set f : {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a} → ℝ := fun alg ↦
    ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg.1 α
      (ldpPseudoRegret g)
  have hf_bdd : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨alg, rfl⟩
    exact (ldpBayesianCVaRReal_gaussianRawBanditEnv_bounds hK hg hα alg.1).1
  have hcoe_alg : ∀ alg : {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a},
      ldpBayesianCVaR (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg.1 α
        (ldpPseudoRegret g) = (f alg : EReal) := fun alg ↦
    ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal hα (integrable_ldpPseudoRegret hg _)
  rw [optimalLDPBayesianCVaR_apply]
  simp_rw [hcoe_alg]
  refine le_antisymm ?_ (le_iInf fun alg ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hf_bdd alg))
  set y : EReal := ⨅ alg, (f alg : EReal)
  obtain ⟨alg₀⟩ := exists_isSequentialLDP (A := Fin K) (Y := ℝ) (Z := Z) hε
  have hy_top : y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ alg₀)
  have hy_nn : (0 : EReal) ≤ y := le_iInf fun alg ↦
    EReal.coe_nonneg.mpr (ldpBayesianCVaRReal_gaussianRawBanditEnv_bounds hK hg hα alg.1).1
  have hy_bot : y ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hy_nn)
  rw [← EReal.coe_toReal hy_top hy_bot, EReal.coe_le_coe_iff]
  refine le_ciInf fun alg ↦ ?_
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hy_top hy_bot]
  exact iInf_le _ alg

/-! ### 2. Reference Excess Loss and Released-Transcript KL Divergence -/

private lemma integrable_finset_sum_fun_local {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun_local {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun_local s hs), ih hs, Finset.sum_insert ha]

/-- Pointwise Jensen lower bound on the normalized reference excess loss of `ldpPseudoRegret`
under `uniformArmPrior K` and any reference transcript distribution `Q`:
`max (((K : ℝ) - 1) / K - s / (T * g)) 0 ≤ refExcessLoss (uniformArmPrior K) Q (T * g) ... s`. -/
theorem posPart_sub_le_refExcessLoss_ldpPseudoRegret {K T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (hK : 0 < K) (hT : 0 < T) {g : ℝ} (hg : 0 < g)
    (Q : Measure (Transcript (Fin K) Z T)) [IsProbabilityMeasure Q] {s : ℝ} (hs0 : 0 ≤ s) :
    max (((K : ℝ) - 1) / K - s / ((T : ℝ) * g)) 0 ≤
      refExcessLoss (uniformArmPrior K) Q ((T : ℝ) * g) (ldpPseudoRegret g) s := by
  have : NeZero K := ⟨hK.ne'⟩
  have hTg : 0 < (T : ℝ) * g := mul_pos (Nat.cast_pos.mpr hT) hg
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  let f : Fin K × Transcript (Fin K) Z T → ℝ := fun p ↦ max (ldpPseudoRegret g p - s) 0
  have hf_meas : Measurable f := by
    have hreg := measurable_ldpPseudoRegret (K := K) (T := T) (Z := Z) g
    fun_prop
  have hf_bdd : ∀ p, 0 ≤ f p ∧ f p ≤ (T : ℝ) * g := fun p ↦ by
    refine ⟨le_max_right _ _, max_le ?_ hTg.le⟩
    linarith [(ldpPseudoRegret_bounds hg.le p).2]
  have hf_int : Integrable f ((uniformArmPrior K).prod Q) :=
    integrable_of_nonneg_of_le hf_meas.aemeasurable (Filter.Eventually.of_forall hf_bdd)
  have hslice_ge : ∀ H : Transcript (Fin K) Z T,
      max (((K : ℝ) - 1) / K * g * T - s) 0 ≤ ∫ j, f (j, H) ∂(uniformArmPrior K) := by
    intro H
    rw [integral_uniformArmPrior]
    refine max_le ?_ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
    have hsum_le : ∑ j : Fin K, (ldpPseudoRegret g (j, H) - s) ≤ ∑ j : Fin K, f (j, H) :=
      Finset.sum_le_sum fun j _ ↦ le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg K))
    have hrew : (K : ℝ)⁻¹ * ∑ j : Fin K, (ldpPseudoRegret g (j, H) - s) =
        ((K : ℝ) - 1) / K * g * T - s := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, avg_ldpPseudoRegret_eq hK g H, ← mul_assoc,
        inv_mul_cancel₀ hKne, one_mul]
    rwa [hrew] at hmul
  have hint_Q : Integrable (fun H ↦ ∫ j, f (j, H) ∂(uniformArmPrior K)) Q :=
    hf_int.integral_prod_right
  have hint_ge : max (((K : ℝ) - 1) / K * g * T - s) 0 ≤
      ∫ p, f p ∂((uniformArmPrior K).prod Q) := by
    rw [integral_prod_symm _ hf_int]
    refine le_trans ?_ (integral_mono (integrable_const _) hint_Q hslice_ge)
    simp
  rw [refExcessLoss_apply]
  have hscaled := mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hTg.le)
  have hrew_lhs : ((T : ℝ) * g)⁻¹ * max (((K : ℝ) - 1) / K * g * T - s) 0 =
      max (((K : ℝ) - 1) / K - s / ((T : ℝ) * g)) 0 := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hTg.le), mul_zero]
    congr 1
    field_simp [hTg.ne']
  rwa [hrew_lhs] at hscaled

/-- Reference excess-loss quarter bound for `K`-armed bandits: when `2 ≤ K`, `0 < T`, `0 < g`,
and `s ∈ Set.Icc 0 (((K : ℝ) - 1) / (2 * K) * T * g)`,
`(1 / 4 : ℝ) ≤ refExcessLoss (uniformArmPrior K) Q (T * g) (ldpPseudoRegret g) s`. -/
theorem quarter_le_refExcessLoss_ldpPseudoRegret {K T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (hK : 2 ≤ K) (hT : 0 < T) {g : ℝ} (hg : 0 < g)
    (Q : Measure (Transcript (Fin K) Z T)) [IsProbabilityMeasure Q]
    {s : ℝ} (hs : s ∈ Set.Icc 0 (((K : ℝ) - 1) / (2 * K) * T * g)) :
    (1 / 4 : ℝ) ≤ refExcessLoss (uniformArmPrior K) Q (T * g) (ldpPseudoRegret g) s := by
  have hK0 : 0 < K := by omega
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hTg : 0 < (T : ℝ) * g := mul_pos (Nat.cast_pos.mpr hT) hg
  refine le_trans ?_ (posPart_sub_le_refExcessLoss_ldpPseudoRegret hK0 hT hg Q hs.1)
  refine le_trans ?_ (le_max_left _ _)
  have hs_div : s / ((T : ℝ) * g) ≤ ((K : ℝ) - 1) / (2 * K) := by
    rw [div_le_iff₀ hTg]
    linarith [hs.2]
  have hquarter : (1 / 4 : ℝ) ≤ ((K : ℝ) - 1) / (2 * K) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hhalf : ((K : ℝ) - 1) / K - ((K : ℝ) - 1) / (2 * K) = ((K : ℝ) - 1) / (2 * K) := by
    have hKne : (K : ℝ) ≠ 0 := by positivity
    field_simp [hKne]
    ring
  linarith

/-- Equal-variance Gaussian total-variation bound via Pinsker's inequality: for `0 < σ`,
`(tvDist (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal g ⟨σ ^ 2, sq_nonneg σ⟩) / 2) ^ 2 ≤
g ^ 2 / (4 * σ ^ 2)`. -/
theorem half_tvDist_gaussianReal_zero_sq_le {σ : ℝ} (hσ : 0 < σ) (g : ℝ) :
    (tvDist (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      (gaussianReal g ⟨σ ^ 2, sq_nonneg σ⟩) / 2) ^ 2 ≤ g ^ 2 / (4 * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have hsq : σ ^ 2 = 0 := congrArg Subtype.val h0
    exact (pow_ne_zero 2 hσ.ne') hsq
  set μ := gaussianReal 0 v
  set ν := gaussianReal g v
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [← ofReal_tvDist μ ν, ← ENNReal.ofReal_pow tvDist_nonneg 2,
    InformationTheory.klDiv_gaussianReal_same_var 0 g hv,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two] at hpinsker
  have hreal : tvDist μ ν ^ 2 ≤ 2 * ((0 - g) ^ 2 / (2 * (v : ℝ))) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpinsker
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  rw [hv_coe] at hreal
  have hsimp : 2 * ((0 - g) ^ 2 / (2 * σ ^ 2)) = g ^ 2 / σ ^ 2 := by
    field_simp [hσ.ne']
    ring
  rw [hsimp] at hreal
  calc (tvDist μ ν / 2) ^ 2 = tvDist μ ν ^ 2 / 4 := by ring
    _ ≤ (g ^ 2 / σ ^ 2) / 4 := div_le_div_of_nonneg_right hreal (by norm_num)
    _ = g ^ 2 / (4 * σ ^ 2) := by ring

/-- On any suboptimal arm `a ≠ j`, the raw observation distributions under the null environment
and optimal-arm-`j` bandit environment are identical, so `rawObsTVTwoEnv` vanishes. -/
theorem rawObsTVTwoEnv_gaussianRawBanditEnv_of_ne {K T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (g σ : ℝ) (j : Fin K) (t : Fin T) (h : History (Fin K) Z t.1) {a : Fin K} (haj : a ≠ j) :
    rawObsTVTwoEnv (gaussianRawNullBanditEnv K σ Z T) (gaussianRawBanditEnv K g σ Z T)
      () j t h a = 0 := by
  rw [rawObsTVTwoEnv_apply, gaussianRawNullBanditEnv_rawObsKernel_apply,
    gaussianRawBanditEnv_rawObsKernel_apply, gaussianBanditObs_apply,
    ite_eq_right_iff.mpr fun h_eq ↦ absurd h_eq haj, tvDist_self, zero_div]

/-- On the optimal arm `a = j` (`0 < σ`), the squared raw total-variation distance between the
null environment and optimal-arm-`j` bandit environment is at most `g ^ 2 / (4 * σ ^ 2)`. -/
theorem rawObsTVTwoEnv_gaussianRawBanditEnv_sq_le_self {K T : ℕ} {Z : Type*}
    [MeasurableSpace Z] (g : ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin K) (t : Fin T)
    (h : History (Fin K) Z t.1) :
    rawObsTVTwoEnv (gaussianRawNullBanditEnv K σ Z T) (gaussianRawBanditEnv K g σ Z T)
      () j t h j ^ 2 ≤ g ^ 2 / (4 * σ ^ 2) := by
  rw [rawObsTVTwoEnv_apply, gaussianRawNullBanditEnv_rawObsKernel_apply,
    gaussianRawBanditEnv_rawObsKernel_apply, gaussianBanditObs_apply,
    ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
  exact half_tvDist_gaussianReal_zero_sq_le hσ g

/-- Indicator upper bound on `rawObsTVTwoEnv ... ^ 2` across all arms `a : Fin K` (`0 < σ`). -/
theorem rawObsTVTwoEnv_gaussianRawBanditEnv_sq_le {K T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (g : ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin K) (t : Fin T) (h : History (Fin K) Z t.1)
    (a : Fin K) :
    rawObsTVTwoEnv (gaussianRawNullBanditEnv K σ Z T) (gaussianRawBanditEnv K g σ Z T)
      () j t h a ^ 2 ≤ if a = j then g ^ 2 / (4 * σ ^ 2) else 0 := by
  by_cases haj : a = j
  · subst haj
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    exact rawObsTVTwoEnv_gaussianRawBanditEnv_sq_le_self g hσ a t h
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq haj,
      rawObsTVTwoEnv_gaussianRawBanditEnv_of_ne g σ j t h haj]
    norm_num

private lemma measurable_armIndicatorContractionSum {K T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ε : Fin T → ℝ) (j : Fin K) :
    Measurable fun H : Transcript (Fin K) Z T ↦
      ∑ t : Fin T, if (H t).1 = j then ldpContractionCoeff (ε t) else 0 := by
  refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
  have hproj : Measurable fun H : Transcript (Fin K) Z T ↦ (H t).1 :=
    measurable_fst.comp (measurable_pi_apply t)
  exact Measurable.ite (hproj (MeasurableSet.singleton j)) measurable_const measurable_const

private lemma integrable_armIndicatorContractionSum {K T : ℕ} {Z : Type*} [MeasurableSpace Z]
    (ε : Fin T → ℝ) (j : Fin K) (P : Measure (Transcript (Fin K) Z T)) [IsFiniteMeasure P] :
    Integrable
      (fun H : Transcript (Fin K) Z T ↦
        ∑ t : Fin T, if (H t).1 = j then ldpContractionCoeff (ε t) else 0) P := by
  refine integrable_of_nonneg_of_le (L_max := ∑ t : Fin T, ldpContractionCoeff (ε t))
    (measurable_armIndicatorContractionSum ε j).aemeasurable
    (Filter.Eventually.of_forall fun H ↦ ⟨?_, ?_⟩)
  · refine Finset.sum_nonneg fun t _ ↦ ?_
    split_ifs <;> [exact ldpContractionCoeff_nonneg (ε t); exact le_rfl]
  · refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact ldpContractionCoeff_nonneg (ε t)]

/-- Single-arm released-transcript KL divergence bound between the null reference law and the
optimal-arm-`j` Gaussian bandit law under sequential LDP (`0 < σ`, `∀ t, 0 ≤ ε t`). -/
theorem klDiv_ldpTranscriptLaw_gaussianRawBanditEnv_le {K T : ℕ} {Z : Type*}
    [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] (g : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) {alg : LDPProcedure (Fin K) ℝ Z T}
    (halg : IsSequentialLDP ε alg) (j : Fin K) :
    klDiv (ldpTranscriptLaw (gaussianRawNullBanditEnv K σ Z T) alg ())
        (ldpTranscriptLaw (gaussianRawBanditEnv K g σ Z T) alg j) ≤
      ENNReal.ofReal (g ^ 2 / (4 * σ ^ 2) *
        ∫ H, (∑ t : Fin T, if (H t).1 = j then ldpContractionCoeff (ε t) else 0)
          ∂(ldpTranscriptLaw (gaussianRawNullBanditEnv K σ Z T) alg ())) := by
  set Q := ldpTranscriptLaw (gaussianRawNullBanditEnv K σ Z T) alg ()
  refine (klDiv_ldpTranscriptLaw_two_env_le hε (gaussianRawNullBanditEnv K σ Z T)
    (gaussianRawBanditEnv K g σ Z T) halg () j).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← integral_const_mul]
  refine integral_mono
    (integrable_sum_ldpContractionCoeff_mul_rawObsTVTwoEnv_sq ε
      (gaussianRawNullBanditEnv K σ Z T) (gaussianRawBanditEnv K g σ Z T) () j Q)
    ((integrable_armIndicatorContractionSum ε j Q).const_mul _) fun H ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have htv := rawObsTVTwoEnv_gaussianRawBanditEnv_sq_le g hσ j t (historyPrefix t.isLt.le H)
    (H t).1
  have hmul := mul_le_mul_of_nonneg_left htv (ldpContractionCoeff_nonneg (ε t))
  refine hmul.trans_eq ?_
  split_ifs <;> ring

/-- Prior-averaged released-transcript reverse-KL divergence budget under `uniformArmPrior K`
(`2 ≤ K`, `0 < σ`, `∀ t, 0 ≤ ε t`):
`∫⁻ j, klDiv Q ℙ_j ∂(uniformArmPrior K) ≤ ofReal (g ^ 2 * (∑ t, κ(ε_t)) / (4 * K * σ ^ 2))`. -/
theorem lintegral_klDiv_ldpTranscriptLaw_gaussianRawBanditEnv_le {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] (g : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) {alg : LDPProcedure (Fin K) ℝ Z T}
    (halg : IsSequentialLDP ε alg) :
    ∫⁻ j, klDiv (ldpTranscriptLaw (gaussianRawNullBanditEnv K σ Z T) alg ())
        (ldpTranscriptLaw (gaussianRawBanditEnv K g σ Z T) alg j) ∂(uniformArmPrior K) ≤
      ENNReal.ofReal
        (g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / (4 * (K : ℝ) * σ ^ 2)) := by
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set Q := ldpTranscriptLaw (gaussianRawNullBanditEnv K σ Z T) alg ()
  let indSum : Fin K → Transcript (Fin K) Z T → ℝ := fun j H ↦
    ∑ t : Fin T, if (H t).1 = j then ldpContractionCoeff (ε t) else 0
  have hind_nn : ∀ (j : Fin K) (H : Transcript (Fin K) Z T), 0 ≤ indSum j H := fun j H ↦ by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    split_ifs <;> [exact ldpContractionCoeff_nonneg (ε t); exact le_rfl]
  rw [lintegral_uniformArmPrior]
  have hcoe_inv : (((K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((K : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hK_pos, ENNReal.ofReal_natCast, ENNReal.coe_inv]
    · rfl
    · exact Nat.cast_ne_zero.mpr (by omega)
  rw [hcoe_inv]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦
      klDiv_ldpTranscriptLaw_gaussianRawBanditEnv_le g hσ hε halg j) bot_le).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      mul_nonneg (by positivity) (integral_nonneg (hind_nn j)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← Finset.mul_sum, ← integral_finset_sum_fun_local Finset.univ
    fun j _ ↦ integrable_armIndicatorContractionSum ε j Q]
  have hpath : ∀ H : Transcript (Fin K) Z T,
      (∑ j : Fin K, ∑ t : Fin T, if (H t).1 = j then ldpContractionCoeff (ε t) else 0) =
        ∑ t : Fin T, ldpContractionCoeff (ε t) := fun H ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp
  simp_rw [hpath]
  rw [integral_const, probReal_univ, one_smul]
  field_simp [hK_pos.ne', hσ.ne']

/-! ### 3. Fixed-Prior and Small-Privacy Bayesian CVaR Lower Bounds -/

/-- General positive-gap pointwise Bayesian CVaR lower bound for a `K`-armed Gaussian bandit
under sequential LDP (`2 ≤ K`, `0 < σ`, `0 < g`, `α ∈ (0, 1)`, `∀ t, 0 ≤ ε t`). -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_pos {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {g σ α : ℝ} (hg : 0 < g) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) {alg : LDPProcedure (Fin K) ℝ Z T}
    (halg : IsSequentialLDP ε alg) :
    (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * K))
        (1 / (16 * (1 - α)) *
          Real.exp (-g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2))) ≤
      ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg α
        (ldpPseudoRegret g) := by
  have hK0 : 0 < K := by omega
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Nat.cast_zero, zero_mul]
    exact (ldpBayesianCVaRReal_gaussianRawBanditEnv_bounds hK0 hg.le hα alg).1
  · have : NeZero K := ⟨hK0.ne'⟩
    have hTg : 0 < (T : ℝ) * g := mul_pos (Nat.cast_pos.mpr hT) hg
    let Q := ldpTranscriptLaw (gaussianRawNullBanditEnv K σ Z T) alg ()
    let B_bar : ℝ :=
      g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / (4 * (K : ℝ) * σ ^ 2)
    have hB_nn : 0 ≤ B_bar :=
      div_nonneg (mul_nonneg (sq_nonneg g)
        (Finset.sum_nonneg fun t _ ↦ ldpContractionCoeff_nonneg (ε t))) (by positivity)
    have hB_le : (∫⁻ j, klDiv Q
        (transcriptLaw (releasedISDMEnv (gaussianRawBanditEnv K g σ Z T) alg)
          (releasedISDMProcedure alg) j) ∂(uniformArmPrior K)) ≤ ENNReal.ofReal B_bar := by
      simp_rw [← ldpTranscriptLaw_apply]
      exact lintegral_klDiv_ldpTranscriptLaw_gaussianRawBanditEnv_le hK g hσ hε halg
    have hmain := bayesian_cvar_real_reverse_kl_quarter_method
      (μ := uniformArmPrior K) (releasedISDMEnv (gaussianRawBanditEnv K g σ Z T) alg)
      (releasedISDMProcedure alg) (Q := Q)
      (L_max := (T : ℝ) * g) (s₀ := ((K : ℝ) - 1) / (2 * K) * (T : ℝ) * g) (B_bar := B_bar)
      hα hTg (measurable_ldpPseudoRegret g) (ldpPseudoRegret_bounds hg.le)
      (fun _ ↦ le_rfl) (integrable_ldpPseudoRegret hg.le _)
      (fun s hs ↦ quarter_le_refExcessLoss_ldpPseudoRegret hK hT hg Q hs) hB_nn hB_le
    rw [ldpBayesianCVaRReal_apply]
    refine le_trans (le_of_eq ?_) hmain
    rw [mul_min_of_nonneg _ _ hTg.le]
    congr 1
    · ring
    · have hexp : -4 * B_bar =
          -g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2) := by
        dsimp [B_bar]
        ring
      rw [hexp]
      ring

/-- Fixed-prior pointwise Bayesian CVaR lower bound for `K`-armed Gaussian bandits under
sequential LDP across `g ∈ Set.Ioc 0 1` and `α ∈ Set.Ioo 0 1`. -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_ge {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {g σ α : ℝ} (hg : g ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) {alg : LDPProcedure (Fin K) ℝ Z T}
    (halg : IsSequentialLDP ε alg) :
    (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * K))
        (1 / (16 * (1 - α)) *
          Real.exp (-g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2))) ≤
      ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg α
        (ldpPseudoRegret g) :=
  ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_pos hK hg.1 hσ hα hε halg

/-- Fixed-prior optimal constrained Bayesian CVaR lower bound (`optimalLDPBayesianCVaR`) for
`K`-armed Gaussian bandits under sequential LDP across `g ∈ Set.Ioc 0 1` and `α ∈ Set.Ioo 0 1`. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_ge {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {g σ α : ℝ} (hg : g ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) :
    (((T : ℝ) * g * min (((K : ℝ) - 1) / (2 * K))
        (1 / (16 * (1 - α)) *
          Real.exp (-g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2))) :
        ℝ) : EReal) ≤
      optimalLDPBayesianCVaR ε (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) α
        (ldpPseudoRegret g) := by
  have : NeZero K := ⟨by omega⟩
  refine le_optimalLDPBayesianCVaR fun alg halg ↦ ?_
  rw [ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal hα (integrable_ldpPseudoRegret hg.1.le _),
    EReal.coe_le_coe_iff]
  exact ldpBayesianCVaRReal_gaussianRawBanditEnv_ge hK hg hσ hα hε halg

/-- Real-valued infimum form of the fixed-prior Bayesian CVaR lower bound over
`{alg // IsSequentialLDP ε alg}` when `Z` is nonempty. -/
theorem iInf_ldpBayesianCVaRReal_gaussianRawBanditEnv_ge {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] [Nonempty Z]
    {g σ α : ℝ} (hg : g ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) :
    (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * K))
        (1 / (16 * (1 - α)) *
          Real.exp (-g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2))) ≤
      ⨅ alg : {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a},
        ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg.1 α
          (ldpPseudoRegret g) := by
  rw [← EReal.coe_le_coe_iff,
    ← optimalLDPBayesianCVaR_gaussianRawBanditEnv_eq_coe_iInf (by omega) hg.1.le hα hε]
  exact optimalLDPBayesianCVaR_gaussianRawBanditEnv_ge hK hg hσ hα hε

/-- Small-privacy (`0 ≤ ε t ≤ 1`) pointwise Bayesian CVaR lower bound replacing
`∑ t, ldpContractionCoeff (ε t)` with `16 * ∑ t, ε t ^ 2`. -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_le_one {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {g σ α : ℝ} (hg : g ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t ∧ ε t ≤ 1) {alg : LDPProcedure (Fin K) ℝ Z T}
    (halg : IsSequentialLDP ε alg) :
    (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * K))
        (1 / (16 * (1 - α)) *
          Real.exp (-(16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ∑ t : Fin T, ε t ^ 2))) ≤
      ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg α
        (ldpPseudoRegret g) := by
  refine le_trans ?_
    (ldpBayesianCVaRReal_gaussianRawBanditEnv_ge hK hg hσ hα (fun t ↦ (hε t).1) halg)
  refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_)
    (mul_nonneg (Nat.cast_nonneg T) hg.1.le)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsum := sum_ldpContractionCoeff_le_sixteen_mul_sum_sq hε
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hscaled : g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2) ≤
      16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ∑ t : Fin T, ε t ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum
      (div_nonneg (sq_nonneg g) (mul_pos hKpos (sq_pos_of_pos hσ)).le)
    refine le_trans (le_of_eq (by ring)) (hmul.trans_eq (by ring))
  have hneg : -g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2) =
      -(g ^ 2 * (∑ t : Fin T, ldpContractionCoeff (ε t)) / ((K : ℝ) * σ ^ 2)) := by ring
  rw [hneg]
  exact neg_le_neg hscaled

/-- Small-privacy (`0 ≤ ε t ≤ 1`) optimal constrained Bayesian CVaR lower bound
(`optimalLDPBayesianCVaR`). -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_ge_of_le_one {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {g σ α : ℝ} (hg : g ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t ∧ ε t ≤ 1) :
    (((T : ℝ) * g * min (((K : ℝ) - 1) / (2 * K))
        (1 / (16 * (1 - α)) *
          Real.exp (-(16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ∑ t : Fin T, ε t ^ 2))) : ℝ) : EReal) ≤
      optimalLDPBayesianCVaR ε (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) α
        (ldpPseudoRegret g) := by
  have : NeZero K := ⟨by omega⟩
  refine le_optimalLDPBayesianCVaR fun alg halg ↦ ?_
  rw [ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal hα (integrable_ldpPseudoRegret hg.1.le _),
    EReal.coe_le_coe_iff]
  exact ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_le_one hK hg hσ hα hε halg

/-- Real-valued infimum form of the small-privacy (`0 ≤ ε t ≤ 1`) Bayesian CVaR lower bound when
`Z` is nonempty. -/
theorem iInf_ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_le_one {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] [Nonempty Z]
    {g σ α : ℝ} (hg : g ∈ Set.Ioc 0 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t ∧ ε t ≤ 1) :
    (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * K))
        (1 / (16 * (1 - α)) *
          Real.exp (-(16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ∑ t : Fin T, ε t ^ 2))) ≤
      ⨅ alg : {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a},
        ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g σ Z T) alg.1 α
          (ldpPseudoRegret g) := by
  rw [← EReal.coe_le_coe_iff, ← optimalLDPBayesianCVaR_gaussianRawBanditEnv_eq_coe_iInf
    (by omega) hg.1.le hα (fun t ↦ (hε t).1)]
  exact optimalLDPBayesianCVaR_gaussianRawBanditEnv_ge_of_le_one hK hg hσ hα hε

/-! ### 4. Optimized Gap Choice, Homogeneous Rates, Boundary Counterexample, and Zero Privacy -/

/-- Squared gap parameter balancing the two branches of the fixed-prior Gaussian LDP bandit
lower bound when `1 - α < K / (8 (K - 1))`. -/
noncomputable def gaussianLDPBanditOptGapSq (K : ℕ) (σ : ℝ) {T : ℕ} (ε : Fin T → ℝ)
    (α : ℝ) : ℝ :=
  min 1 ((K : ℝ) * σ ^ 2 / (∑ t : Fin T, ldpContractionCoeff (ε t)) *
    Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))

/-- Unapplied definitional equality for `gaussianLDPBanditOptGapSq`. -/
theorem gaussianLDPBanditOptGapSq_def (K : ℕ) (σ : ℝ) {T : ℕ} (ε : Fin T → ℝ) :
    gaussianLDPBanditOptGapSq K σ ε = fun α ↦
      min 1 ((K : ℝ) * σ ^ 2 / (∑ t : Fin T, ldpContractionCoeff (ε t)) *
        Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)))) := by rfl

@[simp, grind =]
theorem gaussianLDPBanditOptGapSq_apply (K : ℕ) (σ : ℝ) {T : ℕ} (ε : Fin T → ℝ) (α : ℝ) :
    gaussianLDPBanditOptGapSq K σ ε α =
      min 1 ((K : ℝ) * σ ^ 2 / (∑ t : Fin T, ldpContractionCoeff (ε t)) *
        Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)))) := by rfl

/-- Gap parameter `√(gaussianLDPBanditOptGapSq K σ ε α)` for the hard uniform prior in the
Gaussian LDP bandit lower bound. -/
noncomputable def gaussianLDPBanditOptGap (K : ℕ) (σ : ℝ) {T : ℕ} (ε : Fin T → ℝ)
    (α : ℝ) : ℝ :=
  √(gaussianLDPBanditOptGapSq K σ ε α)

/-- Unapplied definitional equality for `gaussianLDPBanditOptGap`. -/
theorem gaussianLDPBanditOptGap_def (K : ℕ) (σ : ℝ) {T : ℕ} (ε : Fin T → ℝ) :
    gaussianLDPBanditOptGap K σ ε = fun α ↦ √(gaussianLDPBanditOptGapSq K σ ε α) := by rfl

@[simp, grind =]
theorem gaussianLDPBanditOptGap_apply (K : ℕ) (σ : ℝ) {T : ℕ} (ε : Fin T → ℝ) (α : ℝ) :
    gaussianLDPBanditOptGap K σ ε α = √(gaussianLDPBanditOptGapSq K σ ε α) := by rfl

private lemma one_lt_ratio_of_lt_banditThreshold {K : ℕ} (hK : 2 ≤ K) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    1 < (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hden : 0 < 8 * ((K : ℝ) - 1) * (1 - α) := by positivity
  rw [one_lt_div hden]
  have hmul : (1 - α) * (8 * ((K : ℝ) - 1)) < (K : ℝ) :=
    (lt_div_iff₀ (by positivity)).mp hδ
  linarith

/-- Under `2 ≤ K`, `0 < σ`, `0 < ∑ t, ldpContractionCoeff (ε t)`, `α ∈ Set.Ioo 0 1`, and
`1 - α < K / (8 (K - 1))`, `gaussianLDPBanditOptGapSq K σ ε α ∈ Set.Ioc 0 1`. -/
theorem gaussianLDPBanditOptGapSq_mem_Ioc {K T : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    {ε : Fin T → ℝ} (hΛ : 0 < ∑ t : Fin T, ldpContractionCoeff (ε t))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    gaussianLDPBanditOptGapSq K σ ε α ∈ Set.Ioc 0 1 := by
  rw [gaussianLDPBanditOptGapSq_apply]
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog : 0 < Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))) :=
    Real.log_pos (one_lt_ratio_of_lt_banditThreshold hK hα hδ)
  exact ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩

/-- Under `2 ≤ K`, `0 < σ`, `0 < ∑ t, ldpContractionCoeff (ε t)`, `α ∈ Set.Ioo 0 1`, and
`1 - α < K / (8 (K - 1))`, `gaussianLDPBanditOptGap K σ ε α ∈ Set.Ioc 0 1`. -/
theorem gaussianLDPBanditOptGap_mem_Ioc {K T : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    {ε : Fin T → ℝ} (hΛ : 0 < ∑ t : Fin T, ldpContractionCoeff (ε t))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    gaussianLDPBanditOptGap K σ ε α ∈ Set.Ioc 0 1 := by
  have hsq := gaussianLDPBanditOptGapSq_mem_Ioc hK hσ hΛ hα hδ
  rw [gaussianLDPBanditOptGap_apply]
  exact ⟨Real.sqrt_pos.mpr hsq.1, Real.sqrt_le_one.mpr hsq.2⟩

private lemma gaussianLDPBanditOptGap_eq_min {K T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {ε : Fin T → ℝ} (hΛ : 0 < ∑ t : Fin T, ldpContractionCoeff (ε t)) {α : ℝ} :
    gaussianLDPBanditOptGap K σ ε α =
      min 1 (σ * √(K : ℝ) / √(∑ t : Fin T, ldpContractionCoeff (ε t)) *
        √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) := by
  rw [gaussianLDPBanditOptGap_apply, gaussianLDPBanditOptGapSq_apply,
    Real.sqrt_monotone.map_min, Real.sqrt_one]
  congr 1
  have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (mul_nonneg hKnn (sq_nonneg σ)),
    Real.sqrt_mul hKnn, Real.sqrt_sq hσ.le, mul_comm √(K : ℝ) σ]

/-- Optimized-gap pointwise Bayesian CVaR lower bound for `K`-armed Gaussian bandits under
sequential LDP when `0 < ∑ t, ldpContractionCoeff (ε t)` and `1 - α < K / (8 (K - 1))`. -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_optGap_ge {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) (hΛ : 0 < ∑ t : Fin T, ldpContractionCoeff (ε t))
    (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) {alg : LDPProcedure (Fin K) ℝ Z T}
    (halg : IsSequentialLDP ε alg) :
    ((K : ℝ) - 1) / (2 * K) * (T : ℝ) *
        min 1 (σ * √(K : ℝ) / √(∑ t : Fin T, ldpContractionCoeff (ε t)) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) ≤
      ldpBayesianCVaRReal (uniformArmPrior K)
        (gaussianRawBanditEnv K (gaussianLDPBanditOptGap K σ ε α) σ Z T) alg α
        (ldpPseudoRegret (gaussianLDPBanditOptGap K σ ε α)) := by
  set g := gaussianLDPBanditOptGap K σ ε α
  have hg_mem := gaussianLDPBanditOptGap_mem_Ioc hK hσ hΛ hα hδ
  have hsq_mem := gaussianLDPBanditOptGapSq_mem_Ioc hK hσ hΛ hα hδ
  refine le_trans ?_ (ldpBayesianCVaRReal_gaussianRawBanditEnv_ge hK hg_mem hσ hα hε halg)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  set Λ := ∑ t : Fin T, ldpContractionCoeff (ε t)
  set R := (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))
  have hR_pos : 0 < R := zero_lt_one.trans (one_lt_ratio_of_lt_banditThreshold hK hα hδ)
  have hg_sq : g ^ 2 = gaussianLDPBanditOptGapSq K σ ε α := by
    dsimp [g]
    rw [gaussianLDPBanditOptGap_apply, Real.sq_sqrt hsq_mem.1.le]
  have hg_sq_le : g ^ 2 ≤ (K : ℝ) * σ ^ 2 / Λ * Real.log R := by
    rw [hg_sq, gaussianLDPBanditOptGapSq_apply]
    exact min_le_right _ _
  have hexp_ge : ((K : ℝ) - 1) / (2 * K) ≤
      1 / (16 * (1 - α)) * Real.exp (-g ^ 2 * Λ / ((K : ℝ) * σ ^ 2)) := by
    have harg : -Real.log R ≤ -g ^ 2 * Λ / ((K : ℝ) * σ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hg_sq_le
        (div_nonneg hΛ.le (mul_pos hKpos (sq_pos_of_pos hσ)).le)
      have hcancel : ((K : ℝ) * σ ^ 2 / Λ * Real.log R) * (Λ / ((K : ℝ) * σ ^ 2)) =
          Real.log R := by
        field_simp [hΛ.ne', hKpos.ne', hσ.ne']
      have hrew : g ^ 2 * (Λ / ((K : ℝ) * σ ^ 2)) = g ^ 2 * Λ / ((K : ℝ) * σ ^ 2) := by ring
      rw [hcancel, hrew] at hmul
      have hneg : -g ^ 2 * Λ / ((K : ℝ) * σ ^ 2) = -(g ^ 2 * Λ / ((K : ℝ) * σ ^ 2)) := by ring
      rw [hneg]
      exact neg_le_neg hmul
    have hexp_R : Real.exp (-Real.log R) = R⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hR_pos]
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
      (by positivity : 0 ≤ 1 / (16 * (1 - α)))
    rw [hexp_R] at hmul
    refine le_trans (le_of_eq ?_) hmul
    dsimp [R]
    field_simp [hKpos.ne', hKm1.ne', h1α.ne']
    ring
  rw [min_eq_left hexp_ge, ← gaussianLDPBanditOptGap_eq_min hσ hΛ]
  exact le_of_eq (by ring)

/-- Optimized-gap optimal constrained Bayesian CVaR lower bound (`optimalLDPBayesianCVaR`) for
`K`-armed Gaussian bandits under sequential LDP. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_optGap_ge {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) (hΛ : 0 < ∑ t : Fin T, ldpContractionCoeff (ε t))
    (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    ((((K : ℝ) - 1) / (2 * K) * (T : ℝ) *
        min 1 (σ * √(K : ℝ) / √(∑ t : Fin T, ldpContractionCoeff (ε t)) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) : ℝ) : EReal) ≤
      optimalLDPBayesianCVaR ε (uniformArmPrior K)
        (gaussianRawBanditEnv K (gaussianLDPBanditOptGap K σ ε α) σ Z T) α
        (ldpPseudoRegret (gaussianLDPBanditOptGap K σ ε α)) := by
  have : NeZero K := ⟨by omega⟩
  have hg_mem := gaussianLDPBanditOptGap_mem_Ioc hK hσ hΛ hα hδ
  refine le_optimalLDPBayesianCVaR fun alg halg ↦ ?_
  rw [ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal hα (integrable_ldpPseudoRegret hg_mem.1.le _),
    EReal.coe_le_coe_iff]
  exact ldpBayesianCVaRReal_gaussianRawBanditEnv_optGap_ge hK hσ hα hε hΛ hδ halg

/-- Real-valued infimum form of the optimized-gap Bayesian CVaR lower bound when `Z` is
nonempty. -/
theorem iInf_ldpBayesianCVaRReal_gaussianRawBanditEnv_optGap_ge {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] [Nonempty Z]
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    {ε : Fin T → ℝ} (hε : ∀ t, 0 ≤ ε t) (hΛ : 0 < ∑ t : Fin T, ldpContractionCoeff (ε t))
    (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    ((K : ℝ) - 1) / (2 * K) * (T : ℝ) *
        min 1 (σ * √(K : ℝ) / √(∑ t : Fin T, ldpContractionCoeff (ε t)) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) ≤
      ⨅ alg : {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a},
        ldpBayesianCVaRReal (uniformArmPrior K)
          (gaussianRawBanditEnv K (gaussianLDPBanditOptGap K σ ε α) σ Z T) alg.1 α
          (ldpPseudoRegret (gaussianLDPBanditOptGap K σ ε α)) := by
  have hg_mem := gaussianLDPBanditOptGap_mem_Ioc hK hσ hΛ hα hδ
  rw [← EReal.coe_le_coe_iff,
    ← optimalLDPBayesianCVaR_gaussianRawBanditEnv_eq_coe_iInf (by omega) hg_mem.1.le hα hε]
  exact optimalLDPBayesianCVaR_gaussianRawBanditEnv_optGap_ge hK hσ hα hε hΛ hδ

private lemma sum_ldpContractionCoeff_homogeneous_pos {T : ℕ} (hT : 0 < T) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    0 < ∑ _ : Fin T, ldpContractionCoeff ε₀ := by
  have hκ_pos : 0 < ldpContractionCoeff ε₀ :=
    lt_of_le_of_ne (ldpContractionCoeff_nonneg ε₀)
      (fun h0 ↦ hε₀.ne' (ldpContractionCoeff_eq_zero_iff.mp h0.symm))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr hT) hκ_pos

private lemma lt_banditThreshold_of_le_sq {K : ℕ} (hK : 2 ≤ K) {α : ℝ}
    (hδ_sq : 1 - α ≤ ((K : ℝ) / (8 * ((K : ℝ) - 1))) ^ 2) :
    1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1)) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  set r := (K : ℝ) / (8 * ((K : ℝ) - 1))
  have hr_pos : 0 < r := div_pos hKpos (by positivity)
  have hr_le : r ≤ 1 / 4 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr_sq_lt : r ^ 2 < r := by nlinarith
  exact hδ_sq.trans_lt hr_sq_lt

/-- Homogeneous-privacy (`ε = fun _ ↦ ε₀`, `0 < ε₀ ≤ 1`) sharp sub-range rate achieved by
`gaussianLDPBanditOptGap` whenever `1 - α ≤ (K / (8 (K - 1))) ^ 2`. -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_homogeneous_optGap_rate {K T : ℕ} (hK : 2 ≤ K)
    (hT : 0 < T) {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1)
    (hδ_sq : 1 - α ≤ ((K : ℝ) / (8 * ((K : ℝ) - 1))) ^ 2)
    {alg : LDPProcedure (Fin K) ℝ Z T} (halg : IsSequentialLDP (fun _ : Fin T ↦ ε₀) alg) :
    (1 / (16 * √2)) *
        min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤
      ldpBayesianCVaRReal (uniformArmPrior K)
        (gaussianRawBanditEnv K (gaussianLDPBanditOptGap K σ (fun _ : Fin T ↦ ε₀) α) σ Z T) alg α
        (ldpPseudoRegret (gaussianLDPBanditOptGap K σ (fun _ : Fin T ↦ ε₀) α)) := by
  have hΛ : 0 < ∑ _ : Fin T, ldpContractionCoeff ε₀ :=
    sum_ldpContractionCoeff_homogeneous_pos hT hε₀
  have hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1)) := lt_banditThreshold_of_le_sq hK hδ_sq
  refine le_trans ?_
    (ldpBayesianCVaRReal_gaussianRawBanditEnv_optGap_ge hK hσ hα (fun _ ↦ hε₀.le) hΛ hδ halg)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  have hTpos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hquarter : (1 / 4 : ℝ) ≤ ((K : ℝ) - 1) / (2 * K) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  set r := (K : ℝ) / (8 * ((K : ℝ) - 1))
  have hr_pos : 0 < r := div_pos hKpos (by positivity)
  have hlog_ge : (1 / 2 : ℝ) * Real.log (1 / (1 - α)) ≤ Real.log (r / (1 - α)) := by
    have hsq_le : 1 / (1 - α) ≤ (r / (1 - α)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ h1α (sq_pos_of_pos h1α)]
      nlinarith [hδ_sq]
    have hlog2 := Real.log_le_log (by positivity) hsq_le
    rw [Real.log_pow] at hlog2
    linarith
  have hΛ_le : ∑ _ : Fin T, ldpContractionCoeff ε₀ ≤ 16 * (T : ℝ) * ε₀ ^ 2 := by
    have hle := sum_ldpContractionCoeff_le_sixteen_mul_sum_sq
      (ε := fun _ : Fin T ↦ ε₀) (fun _ ↦ ⟨hε₀.le, hε₁⟩)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle ⊢
    linarith
  have hsqrtΛ_le : √(∑ _ : Fin T, ldpContractionCoeff ε₀) ≤ 4 * ε₀ * √(T : ℝ) := by
    have h1 : √(∑ _ : Fin T, ldpContractionCoeff ε₀) ≤ √(16 * (T : ℝ) * ε₀ ^ 2) :=
      Real.sqrt_le_sqrt hΛ_le
    have h2 : √(16 * (T : ℝ) * ε₀ ^ 2) = 4 * ε₀ * √(T : ℝ) := by
      have hrew : 16 * (T : ℝ) * ε₀ ^ 2 = (4 * ε₀) ^ 2 * (T : ℝ) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact h1.trans_eq h2
  have hlog1α_nn : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div h1α).mpr (by linarith [hα.1]))
  have hbranch2 :
      (1 / (4 * √2)) * (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤
        (T : ℝ) * (σ * √(K : ℝ) / √(∑ _ : Fin T, ldpContractionCoeff ε₀) *
          √(Real.log (r / (1 - α)))) := by
    have hinvΛ : (4 * ε₀ * √(T : ℝ))⁻¹ ≤ (√(∑ _ : Fin T, ldpContractionCoeff ε₀))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hΛ) hsqrtΛ_le
    have hsqrt_log : (1 / √2) * √(Real.log (1 / (1 - α))) ≤ √(Real.log (r / (1 - α))) := by
      have h := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one] at h
    have hprod := mul_le_mul hinvΛ hsqrt_log (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (T : ℝ) * σ * √(K : ℝ))
    have hKT_sqrt : √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))) =
        √(K : ℝ) * √(T : ℝ) * √(Real.log (1 / (1 - α))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hKpos.le]
    rw [hKT_sqrt]
    set sK := √(K : ℝ)
    set sT := √(T : ℝ)
    set s2 := √(2 : ℝ)
    set sL := √(Real.log (1 / (1 - α)))
    have hsT_sq : (T : ℝ) = sT * sT := (Real.mul_self_sqrt hTpos.le).symm
    have hsT_ne : sT ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
    have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    refine le_trans (le_of_eq ?_) (hmul.trans_eq (by ring))
    rw [hsT_sq]
    field_simp [hε₀.ne', hsT_ne, hs2_ne]
  have hbranch1 : (1 / (4 * √2)) * (T : ℝ) ≤ (T : ℝ) * 1 := by
    have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr one_le_two
    have hle1 : (1 : ℝ) / (4 * √2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  have hmin_step :
      (1 / (4 * √2)) * min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤
        (T : ℝ) * min 1 (σ * √(K : ℝ) / √(∑ _ : Fin T, ldpContractionCoeff ε₀) *
          √(Real.log (r / (1 - α)))) := by
    rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ hTpos.le]
    exact min_le_min hbranch1 hbranch2
  have hquarter_mul := mul_le_mul hquarter hmin_step (by positivity) (by positivity)
  have hlhs_rew : (1 / 4 : ℝ) * ((1 / (4 * √2)) *
      min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))))) =
      (1 / (16 * √2)) *
        min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) := by ring
  have hr_div : r / (1 - α) = (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)) := by
    dsimp [r]
    rw [div_div]
  rw [hlhs_rew, hr_div] at hquarter_mul
  exact hquarter_mul.trans_eq (by ring)

/-- Constrained optimal (`optimalLDPBayesianCVaR`) homogeneous-privacy sharp sub-range rate for
`gaussianLDPBanditOptGap` when `1 - α ≤ (K / (8 (K - 1))) ^ 2`. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_optGap_rate {K T : ℕ}
    (hK : 2 ≤ K) (hT : 0 < T) {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀)
    (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1)
    (hδ_sq : 1 - α ≤ ((K : ℝ) / (8 * ((K : ℝ) - 1))) ^ 2) :
    (((1 / (16 * √2)) *
        min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) : ℝ) : EReal) ≤
      optimalLDPBayesianCVaR (fun _ : Fin T ↦ ε₀) (uniformArmPrior K)
        (gaussianRawBanditEnv K (gaussianLDPBanditOptGap K σ (fun _ : Fin T ↦ ε₀) α) σ Z T) α
        (ldpPseudoRegret (gaussianLDPBanditOptGap K σ (fun _ : Fin T ↦ ε₀) α)) := by
  have : NeZero K := ⟨by omega⟩
  have hΛ := sum_ldpContractionCoeff_homogeneous_pos hT hε₀
  have hδ := lt_banditThreshold_of_le_sq hK hδ_sq
  have hg_mem := gaussianLDPBanditOptGap_mem_Ioc hK hσ hΛ hα hδ
  refine le_optimalLDPBayesianCVaR fun alg halg ↦ ?_
  rw [ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal hα (integrable_ldpPseudoRegret hg_mem.1.le _),
    EReal.coe_le_coe_iff]
  exact ldpBayesianCVaRReal_gaussianRawBanditEnv_homogeneous_optGap_rate hK hT hσ hε₀ hε₁ hα
    hδ_sq halg

/-- Two-armed (`K = 2`) homogeneous-privacy sharp sub-range rate (`1 - α ≤ 1 / 16`) for
`gaussianLDPBanditOptGap` in `optimalLDPBayesianCVaR`. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_two_homogeneous_optGap_rate {T : ℕ}
    (hT : 0 < T) {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1)
    (hδ_sq : 1 - α ≤ 1 / 16) :
    (((1 / (16 * √2)) *
        min (T : ℝ) (σ / ε₀ * √((T : ℝ) * Real.log (1 / (1 - α)))) : ℝ) : EReal) ≤
      optimalLDPBayesianCVaR (fun _ : Fin T ↦ ε₀) (uniformArmPrior 2)
        (gaussianRawBanditEnv 2 (gaussianLDPBanditOptGap 2 σ (fun _ : Fin T ↦ ε₀) α) σ Z T) α
        (ldpPseudoRegret (gaussianLDPBanditOptGap 2 σ (fun _ : Fin T ↦ ε₀) α)) := by
  have hδ2 : 1 - α ≤ (((2 : ℕ) : ℝ) / (8 * (((2 : ℕ) : ℝ) - 1))) ^ 2 := by
    have hval : (((2 : ℕ) : ℝ) / (8 * (((2 : ℕ) : ℝ) - 1))) ^ 2 = 1 / 16 := by norm_num
    linarith
  refine le_trans ?_
    (optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_optGap_rate
      (by decide : 2 ≤ 2) hT hσ hε₀ hε₁ hα hδ2)
  rw [EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have hlog_nn : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hα.2)).mpr (by linarith [hα.1]))
  have hprod_nn : 0 ≤ (T : ℝ) * Real.log (1 / (1 - α)) := by positivity
  simp only [Nat.cast_ofNat]
  linarith

/-- Squared gap parameter `min 1 (K * σ ^ 2 / (16 * T * ε₀ ^ 2) * log (1 / (1 - α)))` achieving
the homogeneous-privacy minimax rate across all `α ∈ Set.Ioo 0 1`. -/
noncomputable def gaussianLDPBanditRateGapSq (K T : ℕ) (σ ε₀ α : ℝ) : ℝ :=
  min 1 ((K : ℝ) * σ ^ 2 / (16 * (T : ℝ) * ε₀ ^ 2) * Real.log (1 / (1 - α)))

/-- Unapplied definitional equality for `gaussianLDPBanditRateGapSq`. -/
theorem gaussianLDPBanditRateGapSq_def (K T : ℕ) (σ ε₀ : ℝ) :
    gaussianLDPBanditRateGapSq K T σ ε₀ = fun α ↦
      min 1 ((K : ℝ) * σ ^ 2 / (16 * (T : ℝ) * ε₀ ^ 2) * Real.log (1 / (1 - α))) := by rfl

@[simp, grind =]
theorem gaussianLDPBanditRateGapSq_apply (K T : ℕ) (σ ε₀ α : ℝ) :
    gaussianLDPBanditRateGapSq K T σ ε₀ α =
      min 1 ((K : ℝ) * σ ^ 2 / (16 * (T : ℝ) * ε₀ ^ 2) * Real.log (1 / (1 - α))) := by rfl

/-- Gap parameter `√(gaussianLDPBanditRateGapSq K T σ ε₀ α)` achieving the homogeneous-privacy
rate unconditionally across all `α ∈ Set.Ioo 0 1`. -/
noncomputable def gaussianLDPBanditRateGap (K T : ℕ) (σ ε₀ α : ℝ) : ℝ :=
  √(gaussianLDPBanditRateGapSq K T σ ε₀ α)

/-- Unapplied definitional equality for `gaussianLDPBanditRateGap`. -/
theorem gaussianLDPBanditRateGap_def (K T : ℕ) (σ ε₀ : ℝ) :
    gaussianLDPBanditRateGap K T σ ε₀ = fun α ↦ √(gaussianLDPBanditRateGapSq K T σ ε₀ α) := by
  rfl

@[simp, grind =]
theorem gaussianLDPBanditRateGap_apply (K T : ℕ) (σ ε₀ α : ℝ) :
    gaussianLDPBanditRateGap K T σ ε₀ α = √(gaussianLDPBanditRateGapSq K T σ ε₀ α) := by rfl

/-- For `2 ≤ K`, `0 < T`, `0 < σ`, `0 < ε₀`, and `α ∈ Set.Ioo 0 1`,
`gaussianLDPBanditRateGap K T σ ε₀ α ∈ Set.Ioc 0 1`. -/
theorem gaussianLDPBanditRateGap_mem_Ioc {K T : ℕ} (hK : 2 ≤ K) (hT : 0 < T)
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hα : α ∈ Set.Ioo 0 1) :
    gaussianLDPBanditRateGap K T σ ε₀ α ∈ Set.Ioc 0 1 := by
  have hKpos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hTpos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlog : 0 < Real.log (1 / (1 - α)) :=
    Real.log_pos ((one_lt_div h1α).mpr (by linarith [hα.1]))
  have hsq_pos : 0 < gaussianLDPBanditRateGapSq K T σ ε₀ α := by
    rw [gaussianLDPBanditRateGapSq_apply]
    exact lt_min zero_lt_one (by positivity)
  have hsq_le : gaussianLDPBanditRateGapSq K T σ ε₀ α ≤ 1 := by
    rw [gaussianLDPBanditRateGapSq_apply]
    exact min_le_left _ _
  rw [gaussianLDPBanditRateGap_apply]
  exact ⟨Real.sqrt_pos.mpr hsq_pos, Real.sqrt_le_one.mpr hsq_le⟩

/-- Unconditional homogeneous-privacy (`0 < ε₀ ≤ 1`) pointwise Bayesian CVaR lower bound at
`gaussianLDPBanditRateGap` across all `α ∈ Set.Ioo 0 1`:
`(1 / 64) * min T (σ / ε₀ * √(K * T * log (1 / (1 - α)))) ≤ ldpBayesianCVaRReal ...`. -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_homogeneous_rate {K T : ℕ} (hK : 2 ≤ K)
    (hT : 0 < T) {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1)
    {alg : LDPProcedure (Fin K) ℝ Z T} (halg : IsSequentialLDP (fun _ : Fin T ↦ ε₀) alg) :
    (1 / 64 : ℝ) *
        min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤
      ldpBayesianCVaRReal (uniformArmPrior K)
        (gaussianRawBanditEnv K (gaussianLDPBanditRateGap K T σ ε₀ α) σ Z T) alg α
        (ldpPseudoRegret (gaussianLDPBanditRateGap K T σ ε₀ α)) := by
  set g := gaussianLDPBanditRateGap K T σ ε₀ α
  have hg_mem := gaussianLDPBanditRateGap_mem_Ioc hK hT hσ hε₀ hα
  refine le_trans ?_
    (ldpBayesianCVaRReal_gaussianRawBanditEnv_ge_of_le_one hK hg_mem hσ hα
      (fun _ ↦ ⟨hε₀.le, hε₁⟩) halg)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hTpos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hg_sq : g ^ 2 = gaussianLDPBanditRateGapSq K T σ ε₀ α := by
    dsimp [g]
    rw [gaussianLDPBanditRateGap_apply, Real.sq_sqrt]
    exact (Real.sqrt_pos.mp hg_mem.1).le
  have hg_sq_le : g ^ 2 ≤ (K : ℝ) * σ ^ 2 / (16 * (T : ℝ) * ε₀ ^ 2) *
      Real.log (1 / (1 - α)) := by
    rw [hg_sq, gaussianLDPBanditRateGapSq_apply]
    exact min_le_right _ _
  have hmin_ge : (1 / 16 : ℝ) ≤ min (((K : ℝ) - 1) / (2 * K))
      (1 / (16 * (1 - α)) *
        Real.exp (-(16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ∑ _ : Fin T, ε₀ ^ 2))) := by
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hexp_arg : -Real.log (1 / (1 - α)) ≤
          -(16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ((T : ℝ) * ε₀ ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_right hg_sq_le
          (by positivity : 0 ≤ 16 * (T : ℝ) * ε₀ ^ 2 / ((K : ℝ) * σ ^ 2))
        have hcancel :
            ((K : ℝ) * σ ^ 2 / (16 * (T : ℝ) * ε₀ ^ 2) * Real.log (1 / (1 - α))) *
              (16 * (T : ℝ) * ε₀ ^ 2 / ((K : ℝ) * σ ^ 2)) = Real.log (1 / (1 - α)) := by
          field_simp [hKpos.ne', hσ.ne', hTpos.ne', hε₀.ne']
        have hrew : g ^ 2 * (16 * (T : ℝ) * ε₀ ^ 2 / ((K : ℝ) * σ ^ 2)) =
            16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ((T : ℝ) * ε₀ ^ 2) := by ring
        rw [hcancel, hrew] at hmul
        exact neg_le_neg hmul
      have hexp_ge : 1 - α ≤
          Real.exp (-(16 * g ^ 2 / ((K : ℝ) * σ ^ 2) * ((T : ℝ) * ε₀ ^ 2))) := by
        have h := Real.exp_le_exp.mpr hexp_arg
        have hexp_lhs : Real.exp (-Real.log (1 / (1 - α))) = 1 - α := by
          rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
        rwa [hexp_lhs] at h
      have hscaled := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 1 / (16 * (1 - α)))
      refine le_trans (le_of_eq ?_) hscaled
      field_simp [h1α.ne']
  have hTg_eq : (T : ℝ) * g =
      min (T : ℝ) ((1 / 4 : ℝ) * (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))))) := by
    dsimp [g]
    rw [gaussianLDPBanditRateGap_apply, gaussianLDPBanditRateGapSq_apply,
      Real.sqrt_monotone.map_min, Real.sqrt_one, mul_min_of_nonneg _ _ hTpos.le, mul_one]
    congr 1
    have hlog_nn : 0 ≤ Real.log (1 / (1 - α)) :=
      Real.log_nonneg ((one_le_div h1α).mpr (by linarith [hα.1]))
    have hrew_in : (K : ℝ) * σ ^ 2 / (16 * (T : ℝ) * ε₀ ^ 2) * Real.log (1 / (1 - α)) =
        (σ / (4 * ε₀ * √(T : ℝ))) ^ 2 * ((K : ℝ) * Real.log (1 / (1 - α))) := by
      have hT_sq : √(T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
      have hsT : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
      field_simp [hTpos.ne', hε₀.ne', hsT]
      rw [hT_sq]
      ring
    rw [hrew_in, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by positivity : 0 ≤ (K : ℝ) * (T : ℝ)), Real.sqrt_mul hKpos.le,
      Real.sqrt_mul hKpos.le]
    set sK := √(K : ℝ)
    set sT := √(T : ℝ)
    set sL := √(Real.log (1 / (1 - α)))
    have hsT_sq : (T : ℝ) = sT * sT := (Real.mul_self_sqrt hTpos.le).symm
    have hsT_ne : sT ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
    rw [hsT_sq]
    field_simp [hε₀.ne', hsT_ne]
  have hTg_ge : (1 / 4 : ℝ) *
      min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤ (T : ℝ) * g := by
    rw [hTg_eq, mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min_right _ (by linarith)
  have hprod := mul_le_mul hTg_ge hmin_ge (by norm_num) (mul_nonneg hTpos.le hg_mem.1.le)
  exact (le_of_eq (by ring)).trans hprod

/-- Unconditional homogeneous-privacy (`0 < ε₀ ≤ 1`) optimal constrained Bayesian CVaR lower bound
(`optimalLDPBayesianCVaR`) across all `α ∈ Set.Ioo 0 1` for general `K ≥ 2`. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_rate {K T : ℕ} (hK : 2 ≤ K)
    (hT : 0 < T) {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    (((1 / 64 : ℝ) *
        min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) : ℝ) : EReal) ≤
      optimalLDPBayesianCVaR (fun _ : Fin T ↦ ε₀) (uniformArmPrior K)
        (gaussianRawBanditEnv K (gaussianLDPBanditRateGap K T σ ε₀ α) σ Z T) α
        (ldpPseudoRegret (gaussianLDPBanditRateGap K T σ ε₀ α)) := by
  have : NeZero K := ⟨by omega⟩
  have hg_mem := gaussianLDPBanditRateGap_mem_Ioc hK hT hσ hε₀ hα
  refine le_optimalLDPBayesianCVaR fun alg halg ↦ ?_
  rw [ldpBayesianCVaR_eq_coe_ldpBayesianCVaRReal hα (integrable_ldpPseudoRegret hg_mem.1.le _),
    EReal.coe_le_coe_iff]
  exact ldpBayesianCVaRReal_gaussianRawBanditEnv_homogeneous_rate hK hT hσ hε₀ hε₁ hα halg

/-- Existential hard-prior form of the general-`K` homogeneous-privacy rate across all
`α ∈ Set.Ioo 0 1`. -/
theorem exists_prior_optimalLDPBayesianCVaR_homogeneous_rate {K T : ℕ} (hK : 2 ≤ K)
    (hT : 0 < T) {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    ∃ g ∈ Set.Ioc (0 : ℝ) 1,
      (((1 / 64 : ℝ) *
          min (T : ℝ) (σ / ε₀ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) : ℝ) : EReal) ≤
        optimalLDPBayesianCVaR (fun _ : Fin T ↦ ε₀) (uniformArmPrior K)
          (gaussianRawBanditEnv K g σ Z T) α (ldpPseudoRegret g) :=
  ⟨gaussianLDPBanditRateGap K T σ ε₀ α,
    gaussianLDPBanditRateGap_mem_Ioc hK hT hσ hε₀ hα,
    optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_rate hK hT hσ hε₀ hε₁ hα⟩

/-- Two-armed (`K = 2`) unconditional homogeneous-privacy (`0 < ε₀ ≤ 1`) Bayesian CVaR rate across
all `α ∈ Set.Ioo 0 1` at `gaussianLDPBanditRateGap 2 T σ ε₀ α`. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_two_homogeneous_rate {T : ℕ} (hT : 0 < T)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    (((1 / 64 : ℝ) *
        min (T : ℝ) (σ / ε₀ * √((T : ℝ) * Real.log (1 / (1 - α)))) : ℝ) : EReal) ≤
      optimalLDPBayesianCVaR (fun _ : Fin T ↦ ε₀) (uniformArmPrior 2)
        (gaussianRawBanditEnv 2 (gaussianLDPBanditRateGap 2 T σ ε₀ α) σ Z T) α
        (ldpPseudoRegret (gaussianLDPBanditRateGap 2 T σ ε₀ α)) := by
  refine le_trans ?_
    (optimalLDPBayesianCVaR_gaussianRawBanditEnv_homogeneous_rate
      (by decide : 2 ≤ 2) hT hσ hε₀ hε₁ hα)
  rw [EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have hlog_nn : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hα.2)).mpr (by linarith [hα.1]))
  have hprod_nn : 0 ≤ (T : ℝ) * Real.log (1 / (1 - α)) := by positivity
  simp only [Nat.cast_ofNat]
  linarith

/-- Existential hard-prior form of the two-armed (`K = 2`) homogeneous-privacy rate across all
`α ∈ Set.Ioo 0 1`. -/
theorem exists_prior_optimalLDPBayesianCVaR_two_homogeneous_rate {T : ℕ} (hT : 0 < T)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ ε₀ α : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    ∃ g ∈ Set.Ioc (0 : ℝ) 1,
      (((1 / 64 : ℝ) *
          min (T : ℝ) (σ / ε₀ * √((T : ℝ) * Real.log (1 / (1 - α)))) : ℝ) : EReal) ≤
        optimalLDPBayesianCVaR (fun _ : Fin T ↦ ε₀) (uniformArmPrior 2)
          (gaussianRawBanditEnv 2 g σ Z T) α (ldpPseudoRegret g) :=
  ⟨gaussianLDPBanditRateGap 2 T σ ε₀ α,
    gaussianLDPBanditRateGap_mem_Ioc (by decide) hT hσ hε₀ hα,
    optimalLDPBayesianCVaR_gaussianRawBanditEnv_two_homogeneous_rate hT hσ hε₀ hε₁ hα⟩

/-- Boundary degeneration of `gaussianLDPBanditOptGap` near `1 - α = K / (8 (K - 1))`: at
`T = 1`, `σ = 1`, `ε₀ = 1`, and `Z = Bool`, no positive constant `c > 0` makes the rate
`c * min 1 (1 / 1 * √(K * 1 * log (1 / (1 - α))))` hold uniformly over
`1 - α < K / (8 (K - 1))` at `g = gaussianLDPBanditOptGap K 1 (fun _ : Fin 1 ↦ 1) α`. -/
theorem gaussianLDPBanditOptGap_not_uniform_rate_near_threshold {K : ℕ} (hK : 2 ≤ K)
    {c : ℝ} (hc : 0 < c) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1)) ∧
        (⨅ alg : {a : LDPProcedure (Fin K) ℝ Bool 1 // IsSequentialLDP (fun _ : Fin 1 ↦ 1) a},
          ldpBayesianCVaRReal (uniformArmPrior K)
            (gaussianRawBanditEnv K
              (gaussianLDPBanditOptGap K 1 (fun _ : Fin 1 ↦ (1 : ℝ)) α) 1 Bool 1)
            alg.1 α
            (ldpPseudoRegret (gaussianLDPBanditOptGap K 1 (fun _ : Fin 1 ↦ (1 : ℝ)) α))) <
          c * min (1 : ℝ) ((1 : ℝ) / 1 * √((K : ℝ) * 1 * Real.log (1 / (1 - α)))) ∧
        optimalLDPBayesianCVaR (fun _ : Fin 1 ↦ (1 : ℝ)) (uniformArmPrior K)
            (gaussianRawBanditEnv K
              (gaussianLDPBanditOptGap K 1 (fun _ : Fin 1 ↦ (1 : ℝ)) α) 1 Bool 1) α
            (ldpPseudoRegret (gaussianLDPBanditOptGap K 1 (fun _ : Fin 1 ↦ (1 : ℝ)) α)) <
          ((c * min (1 : ℝ)
            ((1 : ℝ) / 1 * √((K : ℝ) * 1 * Real.log (1 / (1 - α)))) : ℝ) : EReal) := by
  have hK0 : 0 < K := by omega
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hKm1 : 0 < (K : ℝ) - 1 := by linarith
  set r := (K : ℝ) / (8 * ((K : ℝ) - 1))
  have hr_pos : 0 < r := div_pos hKpos (by positivity)
  have hr_le : r ≤ 1 / 4 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1r_gt : 1 < 1 / r := (one_lt_div hr_pos).mpr (by linarith)
  have hlog_r_pos : 0 < Real.log (1 / r) := Real.log_pos h1r_gt
  set M := min (1 : ℝ) ((1 : ℝ) / 1 * √((K : ℝ) * 1 * Real.log (1 / r)))
  have hM_pos : 0 < M := lt_min zero_lt_one (by positivity)
  set B := min 1 (c * M)
  have hB_pos : 0 < B := lt_min zero_lt_one (mul_pos hc hM_pos)
  set Λ₁ := ∑ _ : Fin 1, ldpContractionCoeff (1 : ℝ)
  have hΛ₁_pos : 0 < Λ₁ := sum_ldpContractionCoeff_homogeneous_pos Nat.one_pos zero_lt_one
  set η := B ^ 2 * Λ₁ / (2 * (K : ℝ))
  have hη_pos : 0 < η := by positivity
  set α := 1 - r * Real.exp (-η)
  have hexp_lt : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-η) := Real.exp_pos (-η)
  have h1α_eq : 1 - α = r * Real.exp (-η) := by ring
  have h1α_lt_r : 1 - α < r := by rw [h1α_eq]; nlinarith
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; positivity
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set g := gaussianLDPBanditOptGap K 1 (fun _ : Fin 1 ↦ (1 : ℝ)) α
  have hg_mem := gaussianLDPBanditOptGap_mem_Ioc hK zero_lt_one hΛ₁_pos hα_mem h1α_lt_r
  have hg_lt_B : g < B := by
    have hratio : (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)) = Real.exp η := by
      rw [h1α_eq]
      dsimp [r]
      have hexp_mul : Real.exp (-η) * Real.exp η = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp [hKpos.ne', hKm1.ne', hexp_pos.ne']
      linarith
    have hsq_le : gaussianLDPBanditOptGapSq K 1 (fun _ : Fin 1 ↦ (1 : ℝ)) α ≤ B ^ 2 / 2 := by
      rw [gaussianLDPBanditOptGapSq_apply, hratio, Real.log_exp]
      refine (min_le_right _ _).trans (le_of_eq ?_)
      have hΛ₁_ne : (∑ _ : Fin 1, ldpContractionCoeff (1 : ℝ)) ≠ 0 := hΛ₁_pos.ne'
      dsimp [η, Λ₁]
      field_simp [hΛ₁_ne, hKpos.ne']
    have hsq_lt : gaussianLDPBanditOptGapSq K 1 (fun _ : Fin 1 ↦ (1 : ℝ)) α < B ^ 2 :=
      hsq_le.trans_lt (by nlinarith [sq_pos_of_pos hB_pos])
    rw [← Real.sqrt_sq hB_pos.le]
    exact Real.sqrt_lt_sqrt (gaussianLDPBanditOptGapSq_mem_Ioc hK zero_lt_one hΛ₁_pos hα_mem
      h1α_lt_r).1.le hsq_lt
  have hB_le_target : B ≤ c * min (1 : ℝ)
      ((1 : ℝ) / 1 * √((K : ℝ) * 1 * Real.log (1 / (1 - α)))) := by
    refine (min_le_right 1 (c * M)).trans (mul_le_mul_of_nonneg_left (min_le_min_left 1 ?_) hc.le)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    exact one_div_le_one_div_of_le h1α_pos h1α_lt_r.le
  let alg₀ : LDPProcedure (Fin K) ℝ Bool 1 := constLDPProcedure 1 (⟨0, hK0⟩ : Fin K) false
  have halg₀ : IsSequentialLDP (fun _ : Fin 1 ↦ (1 : ℝ)) alg₀ :=
    isSequentialLDP_constLDPProcedure (Y := ℝ) (T := 1) (⟨0, hK0⟩ : Fin K) false
      (fun _ ↦ zero_le_one)
  have hf_bdd : BddBelow (Set.range fun alg :
      {a : LDPProcedure (Fin K) ℝ Bool 1 // IsSequentialLDP (fun _ : Fin 1 ↦ 1) a} ↦
        ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g 1 Bool 1) alg.1 α
          (ldpPseudoRegret g)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨alg, rfl⟩
    exact (ldpBayesianCVaRReal_gaussianRawBanditEnv_bounds hK0 hg_mem.1.le hα_mem alg.1).1
  have hinf_le_g :
      (⨅ alg : {a : LDPProcedure (Fin K) ℝ Bool 1 // IsSequentialLDP (fun _ : Fin 1 ↦ 1) a},
        ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g 1 Bool 1) alg.1 α
          (ldpPseudoRegret g)) ≤ g := by
    refine (ciInf_le hf_bdd ⟨alg₀, halg₀⟩).trans ?_
    have hbound := (ldpBayesianCVaRReal_gaussianRawBanditEnv_bounds (σ := 1) (g := g) hK0
      hg_mem.1.le hα_mem alg₀).2
    rwa [Nat.cast_one, one_mul] at hbound
  have hreal_lt :
      (⨅ alg : {a : LDPProcedure (Fin K) ℝ Bool 1 // IsSequentialLDP (fun _ : Fin 1 ↦ 1) a},
        ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K g 1 Bool 1) alg.1 α
          (ldpPseudoRegret g)) <
        c * min (1 : ℝ) ((1 : ℝ) / 1 * √((K : ℝ) * 1 * Real.log (1 / (1 - α)))) :=
    (hinf_le_g.trans_lt hg_lt_B).trans_le hB_le_target
  refine ⟨α, hα_mem, h1α_lt_r, hreal_lt, ?_⟩
  rw [optimalLDPBayesianCVaR_gaussianRawBanditEnv_eq_coe_iInf hK0 hg_mem.1.le hα_mem
    (fun _ ↦ zero_le_one), EReal.coe_lt_coe_iff]
  exact hreal_lt

/-- The cumulative contraction sum `∑ t, ldpContractionCoeff (ε t)` vanishes if and only if
`ε t = 0` at every round `t : Fin T`. -/
theorem sum_ldpContractionCoeff_eq_zero_iff {T : ℕ} {ε : Fin T → ℝ} :
    (∑ t : Fin T, ldpContractionCoeff (ε t)) = 0 ↔ ∀ t : Fin T, ε t = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ ldpContractionCoeff_nonneg (ε t)]
  exact ⟨fun h t ↦ ldpContractionCoeff_eq_zero_iff.mp (h t (Finset.mem_univ t)),
    fun h t _ ↦ ldpContractionCoeff_eq_zero_iff.mpr (h t)⟩

/-- Zero-privacy (`∑ t, ldpContractionCoeff (ε t) = 0`) characterization and pointwise Bayesian
CVaR lower bound at `g = 1`. -/
theorem ldpBayesianCVaRReal_gaussianRawBanditEnv_of_sum_eq_zero {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1) {ε : Fin T → ℝ}
    (hΛ0 : (∑ t : Fin T, ldpContractionCoeff (ε t)) = 0)
    {alg : LDPProcedure (Fin K) ℝ Z T} (halg : IsSequentialLDP ε alg) :
    (∀ t : Fin T, ε t = 0) ∧
      (T : ℝ) * min (((K : ℝ) - 1) / (2 * K)) (1 / (16 * (1 - α))) ≤
        ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K 1 σ Z T) alg α
          (ldpPseudoRegret 1) := by
  have hε0 : ∀ t : Fin T, ε t = 0 := sum_ldpContractionCoeff_eq_zero_iff.mp hΛ0
  refine ⟨hε0, ?_⟩
  have hfixed := ldpBayesianCVaRReal_gaussianRawBanditEnv_ge hK ⟨zero_lt_one, le_rfl⟩ hσ hα
    (fun t ↦ (hε0 t).ge) halg
  rw [hΛ0] at hfixed
  simpa using hfixed

/-- Zero-privacy (`∑ t, ldpContractionCoeff (ε t) = 0`) characterization and optimal constrained
Bayesian CVaR lower bound (`optimalLDPBayesianCVaR`) at `g = 1`. -/
theorem optimalLDPBayesianCVaR_gaussianRawBanditEnv_of_sum_eq_zero {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1) {ε : Fin T → ℝ}
    (hΛ0 : (∑ t : Fin T, ldpContractionCoeff (ε t)) = 0) :
    (∀ t : Fin T, ε t = 0) ∧
      (((T : ℝ) * min (((K : ℝ) - 1) / (2 * K)) (1 / (16 * (1 - α))) : ℝ) : EReal) ≤
        optimalLDPBayesianCVaR ε (uniformArmPrior K) (gaussianRawBanditEnv K 1 σ Z T) α
          (ldpPseudoRegret 1) := by
  have hε0 : ∀ t : Fin T, ε t = 0 := sum_ldpContractionCoeff_eq_zero_iff.mp hΛ0
  refine ⟨hε0, ?_⟩
  have hfixed := optimalLDPBayesianCVaR_gaussianRawBanditEnv_ge (Z := Z) hK
    ⟨zero_lt_one, le_rfl⟩ hσ hα (fun t ↦ (hε0 t).ge)
  rw [hΛ0] at hfixed
  simpa using hfixed

/-- Real-valued infimum form of the zero-privacy (`∑ t, ldpContractionCoeff (ε t) = 0`) Bayesian
CVaR lower bound at `g = 1` when `Z` is nonempty. -/
theorem iInf_ldpBayesianCVaRReal_gaussianRawBanditEnv_of_sum_eq_zero {K T : ℕ} (hK : 2 ≤ K)
    {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z] [Nonempty Z]
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1) {ε : Fin T → ℝ}
    (hΛ0 : (∑ t : Fin T, ldpContractionCoeff (ε t)) = 0) :
    (∀ t : Fin T, ε t = 0) ∧
      (T : ℝ) * min (((K : ℝ) - 1) / (2 * K)) (1 / (16 * (1 - α))) ≤
        ⨅ alg : {a : LDPProcedure (Fin K) ℝ Z T // IsSequentialLDP ε a},
          ldpBayesianCVaRReal (uniformArmPrior K) (gaussianRawBanditEnv K 1 σ Z T) alg.1 α
            (ldpPseudoRegret 1) := by
  have hε0 : ∀ t : Fin T, ε t = 0 := sum_ldpContractionCoeff_eq_zero_iff.mp hΛ0
  refine ⟨hε0, ?_⟩
  rw [← EReal.coe_le_coe_iff, ← optimalLDPBayesianCVaR_gaussianRawBanditEnv_eq_coe_iInf
    (by omega) zero_le_one hα (fun t ↦ (hε0 t).ge)]
  exact (optimalLDPBayesianCVaR_gaussianRawBanditEnv_of_sum_eq_zero hK hσ hα hΛ0).2

end Papers.arxiv_2610_28153
