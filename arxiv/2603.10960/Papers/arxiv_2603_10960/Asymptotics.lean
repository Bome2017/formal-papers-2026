module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Hariri, Michael Hinczewski, Jing Ma,
   Vipin Chaudhary, "Ranking Reasoning LLMs under Test-Time Scaling", arXiv:2603.10960 (v1),
   https://arxiv.org/abs/2603.10960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.PairedComparison.BradleyTerry
public import PaperLib.Statistics.Dependence.Concordance.KendallTauB
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2603_10960.Counterexample
public import Papers.arxiv_2603_10960.Defs
public import Papers.arxiv_2603_10960.Identities
public import Papers.arxiv_2603_10960.Replication
public import TauCeti.Probability.StrongLaw

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# I.i.d. Asymptotic Limits and Stochastic Bradley–Terry Disagreement

Formalization of `arXiv:2603.10960v1` (`appendix/gold_standard.tex`, Appendix C) for the i.i.d.
sampling model, strong-law limits, Bradley–Terry ML consistency, the stochastic `N = 1`
counterexample and sharp `N → ∞` convergence theorem for `bayesUniformBinary`, and explicit
`Measure.infinitePi` disagreement under standard Lean axioms.

## Main declarations

- Stream & population functionals: `popAccuracy`, `popWinProb`, `tensorOfStream`.
- Strong-law convergence & `N → ∞` `bayesUniformBinary` convergence:
  `tendsto_ae_meanAccuracy_of_stream`, `tendsto_ae_bayesUniformBinary_of_stream`,
  `tendsto_ae_winFreq_of_stream`, `not_tendsto_ae_bayesUniformBinary_one_trial`,
  `tendsto_ae_centeredBT_of_stream`.
- Stochastic disagreement witnesses: `stochastic_disagreement_of_iid`, `counterexampleOutcome`,
  `counterexampleAtomMeasure`, `counterexampleMeasure`, `counterexampleStream`,
  `counterexample_infinitePi_slln`, `counterexample_infinitePi_disagreement`.
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2603_10960

private lemma winDigraph_smul_pos {ι : Type*} (W : ι → ι → ℝ) {c : ℝ} (hc : 0 < c) :
    winDigraph (fun i j ↦ c * W i j) = winDigraph W := by
  ext i j; simp only [winDigraph_adj, mul_pos_iff_of_pos_left hc]

private lemma isMinOn_centered_smul_weights_iff {ι : Type*} [Fintype ι] (W : ι → ι → ℝ)
    {c : ℝ} (hc : 0 < c) (θ : EuclideanSpace ℝ ι) :
    IsMinOn (bradleyTerryNegLogLik (fun i j ↦ c * W i j)) (bradleyTerryCenteredSet ι) θ ↔
      IsMinOn (bradleyTerryNegLogLik W) (bradleyTerryCenteredSet ι) θ := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, bradleyTerryNegLogLik_smul_weights]
  exact forall_congr' fun φ ↦ imp_congr_right fun _ ↦ mul_le_mul_iff_right₀ hc

private lemma kendallTauB_order_012_vs_102 {x y : Fin 3 → ℝ}
    (hx : x 2 < x 1 ∧ x 1 < x 0) (hy : y 2 < y 0 ∧ y 0 < y 1) : kendallTauB x y = 1 / 3 := by
  have hs (a b : ℝ) (h : a < b) : Real.sign (b - a) = 1 ∧ Real.sign (a - b) = -1 :=
    ⟨Real.sign_of_pos (sub_pos.mpr h), Real.sign_of_neg (sub_neg.mpr h)⟩
  obtain ⟨hx01, hx10⟩ := hs _ _ hx.2; obtain ⟨hx12, hx21⟩ := hs _ _ hx.1
  obtain ⟨hx02, hx20⟩ := hs _ _ (hx.1.trans hx.2); obtain ⟨hy10, hy01⟩ := hs _ _ hy.2
  obtain ⟨hy02, hy20⟩ := hs _ _ hy.1; obtain ⟨hy12, hy21⟩ := hs _ _ (hy.1.trans hy.2)
  rw [kendallTauB_def, kendallConcordanceDiff_def, kendallPairNonTies_def, kendallPairNonTies_def]
  simp only [Fin.sum_univ_three, sub_self, Real.sign_zero, mul_zero, add_zero, zero_add,
    hx01, hx10, hx02, hx20, hx12, hx21, hy01, hy10, hy02, hy20, hy12, hy21]
  norm_num; rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-! ### I.i.d. SLLN limits and Bradley–Terry ML consistency -/

/-- Population marginal success probability `p_l = P(X_l = true)`. -/
noncomputable def popAccuracy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (X₀ : Ω → (Fin L → Bool)) (l : Fin L) : ℝ := (μ {ω | X₀ ω l = true}).toReal

/-- Definitional expansion of `popAccuracy`. -/
theorem popAccuracy_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (X₀ : Ω → (Fin L → Bool)) : popAccuracy μ X₀ = fun l ↦ (μ {ω | X₀ ω l = true}).toReal :=
  by rfl

/-- Pointwise evaluation of `popAccuracy`. -/
@[simp]
theorem popAccuracy_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (X₀ : Ω → (Fin L → Bool)) (l : Fin L) :
    popAccuracy μ X₀ l = (μ {ω | X₀ ω l = true}).toReal := by rfl

/-- Population decisive-win probability `w_{ij} = P(X_i = true ∧ X_j = false)`. -/
noncomputable def popWinProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (X₀ : Ω → (Fin L → Bool)) (i j : Fin L) : ℝ :=
  (μ {ω | X₀ ω i = true ∧ X₀ ω j = false}).toReal

/-- Definitional expansion of `popWinProb`. -/
theorem popWinProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (X₀ : Ω → (Fin L → Bool)) :
    popWinProb μ X₀ = fun i j ↦ (μ {ω | X₀ ω i = true ∧ X₀ ω j = false}).toReal := by rfl

/-- Pointwise evaluation of `popWinProb`. -/
@[simp]
theorem popWinProb_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (X₀ : Ω → (Fin L → Bool)) (i j : Fin L) :
    popWinProb μ X₀ i j = (μ {ω | X₀ ω i = true ∧ X₀ ω j = false}).toReal := by rfl

/-- Nonnegativity of `popWinProb`. -/
theorem popWinProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (X₀ : Ω → (Fin L → Bool)) (i j : Fin L) : 0 ≤ popWinProb μ X₀ i j := ENNReal.toReal_nonneg

/-- Response tensor packed from an i.i.d. stream `X : ℕ → Ω → (Fin L → Bool)` via
`finProdFinEquiv : Fin M × Fin N ≃ Fin (M * N)`. -/
def tensorOfStream {Ω : Type*} {L : ℕ} (M N : ℕ) (X : ℕ → Ω → (Fin L → Bool)) (ω : Ω) :
    ResponseTensor L M N := fun l m n ↦ X (finProdFinEquiv (m, n)).val ω l

/-- Definitional expansion of `tensorOfStream`. -/
theorem tensorOfStream_def {Ω : Type*} {L : ℕ} (M N : ℕ) (X : ℕ → Ω → (Fin L → Bool)) (ω : Ω) :
    tensorOfStream M N X ω = fun l m n ↦ X (finProdFinEquiv (m, n)).val ω l := by rfl

/-- Pointwise evaluation of `tensorOfStream`. -/
@[simp]
theorem tensorOfStream_apply {Ω : Type*} {L : ℕ} (M N : ℕ) (X : ℕ → Ω → (Fin L → Bool)) (ω : Ω)
    (l : Fin L) (m : Fin M) (n : Fin N) :
    tensorOfStream M N X ω l m n = X (finProdFinEquiv (m, n)).val ω l := by rfl

private def accInd {L : ℕ} (l : Fin L) (x : Fin L → Bool) : ℝ := if x l then 1 else 0
private def winInd {L : ℕ} (i j : Fin L) (x : Fin L → Bool) : ℝ :=
  if x i = true ∧ x j = false then 1 else 0

private lemma meanAccuracy_tensorOfStream {Ω : Type*} {L M N : ℕ}
    (X : ℕ → Ω → (Fin L → Bool)) (ω : Ω) (l : Fin L) :
    meanAccuracy (tensorOfStream M N X ω) l =
      ((M * N : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (M * N), accInd l (X t ω) := by
  rw [meanAccuracy_eq_totalSolveCount, totalSolveCount_apply, Nat.cast_sum]
  have hsum : (∑ m : Fin M, (solveCount (tensorOfStream M N X ω) l m : ℝ)) =
      ∑ t ∈ Finset.range (M * N), accInd l (X t ω) := by
    simp_rw [solveCount_apply, tensorOfStream_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    rw [← Fintype.sum_prod_type'
        (f := fun m n ↦ if X (finProdFinEquiv (m, n)).val ω l = true then (1 : ℝ) else 0),
      ← Fin.sum_univ_eq_sum_range (fun t ↦ accInd l (X t ω)),
      ← Equiv.sum_comp finProdFinEquiv (fun t : Fin (M * N) ↦ accInd l (X t.val ω))]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [accInd]
  rw [hsum, ← Nat.cast_mul, div_eq_inv_mul]

private lemma winCountReal_tensorOfStream {Ω : Type*} {L M N : ℕ}
    (X : ℕ → Ω → (Fin L → Bool)) (ω : Ω) (i j : Fin L) :
    winCountReal (tensorOfStream M N X ω) i j =
      ∑ t ∈ Finset.range (M * N), winInd i j (X t ω) := by
  rw [winCountReal_apply, winCount_apply]; simp_rw [tensorOfStream_apply]; push_cast
  rw [← Fintype.sum_prod_type' (f := fun m n ↦
        if X (finProdFinEquiv (m, n)).val ω i = true ∧
          X (finProdFinEquiv (m, n)).val ω j = false then (1 : ℝ) else 0),
    ← Fin.sum_univ_eq_sum_range (fun t ↦ winInd i j (X t ω)),
    ← Equiv.sum_comp finProdFinEquiv (fun t : Fin (M * N) ↦ winInd i j (X t.val ω))]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [winInd]

private lemma strong_law_bounded_ind {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} {X : ℕ → Ω → (Fin L → Bool)}
    (hmeas : ∀ t, Measurable (X t)) (hindep : Pairwise fun s t ↦ IndepFun (X s) (X t) μ)
    (hident : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (f : (Fin L → Bool) → ℝ) (hf_bound : ∀ x, |f x| ≤ 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (X t ω))
      atTop (𝓝 (∫ ω, f (X 0 ω) ∂μ)) := by
  have hf_meas : Measurable f := measurable_of_finite f
  have hint : Integrable (fun ω ↦ (f ∘ X 0) ω) μ :=
    Integrable.of_bound (hf_meas.comp (hmeas 0)).aestronglyMeasurable 1
      (ae_of_all μ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bound (X 0 ω))
  simpa only [Function.comp_apply, smul_eq_mul] using strong_law_ae
    (fun t ↦ f ∘ X t) hint (fun _ _ hst ↦ (hindep hst).comp hf_meas hf_meas)
    (fun t ↦ (hident t).comp hf_meas)

private lemma integral_accInd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    {X₀ : Ω → (Fin L → Bool)} (hX₀ : Measurable X₀) (l : Fin L) :
    ∫ ω, accInd l (X₀ ω) ∂μ = popAccuracy μ X₀ l := by
  have hset : MeasurableSet {ω | X₀ ω l = true} :=
    ((measurable_pi_apply l).comp hX₀) (measurableSet_singleton true)
  have heq : (fun ω ↦ accInd l (X₀ ω)) = Set.indicator {ω | X₀ ω l = true} 1 := by
    ext ω; by_cases h : X₀ ω l = true <;> simp [accInd, h]
  rw [heq, integral_indicator_one hset, popAccuracy_apply, Measure.real_def]

private lemma integral_winInd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    {X₀ : Ω → (Fin L → Bool)} (hX₀ : Measurable X₀) (i j : Fin L) :
    ∫ ω, winInd i j (X₀ ω) ∂μ = popWinProb μ X₀ i j := by
  have hset : MeasurableSet {ω | X₀ ω i = true ∧ X₀ ω j = false} :=
    (((measurable_pi_apply i).comp hX₀) (measurableSet_singleton true)).inter
      (((measurable_pi_apply j).comp hX₀) (measurableSet_singleton false))
  have heq :
      (fun ω ↦ winInd i j (X₀ ω)) = Set.indicator {ω | X₀ ω i = true ∧ X₀ ω j = false} 1 := by
    ext ω; by_cases h : X₀ ω i = true ∧ X₀ ω j = false <;> simp [winInd, h]
  rw [heq, integral_indicator_one hset, popWinProb_apply, Measure.real_def]

/-- SLLN for `meanAccuracy` on an i.i.d. stream along any `(M k, N k)` with `M k * N k → ∞`. -/
theorem tendsto_ae_meanAccuracy_of_stream {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} {X : ℕ → Ω → (Fin L → Bool)}
    (hmeas : ∀ t, Measurable (X t)) (hindep : Pairwise fun s t ↦ IndepFun (X s) (X t) μ)
    (hident : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {M N : ℕ → ℕ} (hMN : Tendsto (fun k ↦ M k * N k) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ l : Fin L,
      Tendsto (fun k ↦ meanAccuracy (tensorOfStream (M k) (N k) X ω) l)
        atTop (𝓝 (popAccuracy μ (X 0) l)) := by
  refine ae_all_iff.mpr fun l ↦ ?_
  have hlaw := strong_law_bounded_ind μ hmeas hindep hident (accInd l) fun x ↦ by
    dsimp only [accInd]; split_ifs <;> norm_num
  rw [integral_accInd μ (hmeas 0) l] at hlaw
  filter_upwards [hlaw] with ω hω
  exact (hω.comp hMN).congr fun k ↦ (meanAccuracy_tensorOfStream X ω l).symm

/-- Under i.i.d. draws from `P`, `bayesUniformBinary` converges a.e. to `popAccuracy` along any
`(M k, N k)` with `0 < M k` eventually and `N k → ∞` (including fixed `M ≥ 1`, `N → ∞`). -/
theorem tendsto_ae_bayesUniformBinary_of_stream {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} {X : ℕ → Ω → (Fin L → Bool)}
    (hmeas : ∀ t, Measurable (X t)) (hindep : Pairwise fun s t ↦ IndepFun (X s) (X t) μ)
    (hident : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {M N : ℕ → ℕ} (hM : ∀ᶠ k in atTop, 0 < M k) (hN : Tendsto N atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ l : Fin L,
      Tendsto (fun k ↦ bayesUniformBinary (tensorOfStream (M k) (N k) X ω) l)
        atTop (𝓝 (popAccuracy μ (X 0) l)) := by
  have hMN : Tendsto (fun k ↦ M k * N k) atTop atTop :=
    tendsto_atTop_mono' atTop (hM.mono fun _ hkM ↦ Nat.le_mul_of_pos_left _ hkM) hN
  have hmean := tendsto_ae_meanAccuracy_of_stream μ hmeas hindep hident hMN
  have hgap : Tendsto (fun k ↦ (1 : ℝ) / ((N k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_bayesUniformBinary_gap_bound.comp hN
  filter_upwards [hmean] with ω hω l
  have hdiff : Tendsto (fun k ↦ bayesUniformBinary (tensorOfStream (M k) (N k) X ω) l -
      meanAccuracy (tensorOfStream (M k) (N k) X ω) l) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using
        abs_bayesUniformBinary_sub_meanAccuracy_le (tensorOfStream (M k) (N k) X ω) l) hgap
  simpa using hdiff.add (hω l)

/-- SLLN for normalized pairwise win frequencies `(1 / (M k * N k)) * winCountReal` along any
`(M k, N k)` with `M k * N k → ∞`. -/
theorem tendsto_ae_winFreq_of_stream {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} {X : ℕ → Ω → (Fin L → Bool)}
    (hmeas : ∀ t, Measurable (X t)) (hindep : Pairwise fun s t ↦ IndepFun (X s) (X t) μ)
    (hident : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    {M N : ℕ → ℕ} (hMN : Tendsto (fun k ↦ M k * N k) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ i j : Fin L,
      Tendsto
        (fun k ↦ ((M k : ℝ) * (N k : ℝ))⁻¹ * winCountReal (tensorOfStream (M k) (N k) X ω) i j)
        atTop (𝓝 (popWinProb μ (X 0) i j)) := by
  have hpair : ∀ p : Fin L × Fin L, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ((M k : ℝ) * (N k : ℝ))⁻¹ *
        winCountReal (tensorOfStream (M k) (N k) X ω) p.1 p.2)
      atTop (𝓝 (popWinProb μ (X 0) p.1 p.2)) := fun ⟨i, j⟩ ↦ by
    have hlaw := strong_law_bounded_ind μ hmeas hindep hident (winInd i j) fun x ↦ by
      dsimp only [winInd]; split_ifs <;> norm_num
    rw [integral_winInd μ (hmeas 0) i j] at hlaw
    filter_upwards [hlaw] with ω hω
    refine (hω.comp hMN).congr fun k ↦ ?_
    rw [Function.comp_apply, winCountReal_tensorOfStream, Nat.cast_mul]
  filter_upwards [ae_all_iff.mpr hpair] with ω hω i j; exact hω (i, j)

/-- Stochastic counterexample: on `(Unit, Measure.dirac ())` with constant `X t ω 0 = true`,
at fixed `N = 1`, `bayesUniformBinary` equals `2 / 3` for all `M ≥ 1` and fails a.s. to converge
to `p_0 = 1` as `M → ∞`. -/
theorem not_tendsto_ae_bayesUniformBinary_one_trial :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (X : ℕ → Unit → (Fin 1 → Bool)),
      (∀ t, Measurable (X t)) ∧ (Pairwise fun s t ↦ IndepFun (X s) (X t) μ) ∧
      (∀ t, IdentDistrib (X t) (X 0) μ μ) ∧ popAccuracy μ (X 0) 0 = 1 ∧
      (∀ ω : Unit, ∀ M : ℕ, 1 ≤ M →
        bayesUniformBinary (tensorOfStream M 1 X ω) 0 = 2 / 3) ∧
      ¬ ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ ↦ bayesUniformBinary (tensorOfStream M 1 X ω) 0)
        atTop (𝓝 (popAccuracy μ (X 0) 0)) := by
  let μ : Measure Unit := Measure.dirac ()
  let X : ℕ → Unit → (Fin 1 → Bool) := fun _ _ _ ↦ true
  refine ⟨μ, Measure.dirac.isProbabilityMeasure, X, fun _ ↦ measurable_const,
    fun _ _ _ ↦ indepFun_const_left _ _, fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable,
    by simp [popAccuracy_apply, μ, X], fun ω M hM ↦ ?_, fun hlim ↦ ?_⟩
  · have ht : tensorOfStream M 1 X ω = allTrueTensor 1 M 1 := by ext l m n; simp [X]
    rw [ht, bayesUniformBinary_allTrueTensor hM]; norm_num
  · have hpt : Tendsto (fun M : ℕ ↦ bayesUniformBinary (allTrueTensor 1 M 1) 0)
        atTop (𝓝 (1 : ℝ)) := by simpa [μ, popAccuracy_apply, X] using hlim
    exact not_tendsto_bayesUniformBinary_allTrueTensor hpt

/-- Empirical BT-ML consistency along an i.i.d. stream `(M k, N k)` with `M k * N k → ∞`. -/
theorem tendsto_ae_centeredBT_of_stream {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} {X : ℕ → Ω → (Fin L → Bool)}
    (hmeas : ∀ t, Measurable (X t)) (hindep : Pairwise fun s t ↦ IndepFun (X s) (X t) μ)
    (hident : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hsc : (winDigraph (popWinProb μ (X 0))).IsStronglyConnected)
    {M N : ℕ → ℕ} (hMN : Tendsto (fun k ↦ M k * N k) atTop atTop) :
    ∃ θStar : EuclideanSpace ℝ (Fin L),
      θStar ∈ bradleyTerryCenteredSet (Fin L) ∧
      IsMinOn (bradleyTerryNegLogLik (popWinProb μ (X 0)))
        (bradleyTerryCenteredSet (Fin L)) θStar ∧
      (∀ θ ∈ bradleyTerryCenteredSet (Fin L),
        IsMinOn (bradleyTerryNegLogLik (popWinProb μ (X 0)))
          (bradleyTerryCenteredSet (Fin L)) θ → θ = θStar) ∧
      (∀ᵐ ω ∂μ, (∀ᶠ k in atTop,
          (winDigraph (winCountReal (tensorOfStream (M k) (N k) X ω))).IsStronglyConnected) ∧
        (∀ᶠ k in atTop, ∃! θ : EuclideanSpace ℝ (Fin L),
          θ ∈ bradleyTerryCenteredSet (Fin L) ∧
            IsMinOn (bradleyTerryNegLogLik (winCountReal (tensorOfStream (M k) (N k) X ω)))
              (bradleyTerryCenteredSet (Fin L)) θ) ∧
        (∀ θHat : ℕ → EuclideanSpace ℝ (Fin L),
          (∀ᶠ k in atTop, θHat k ∈ bradleyTerryCenteredSet (Fin L) ∧
            IsMinOn (bradleyTerryNegLogLik (winCountReal (tensorOfStream (M k) (N k) X ω)))
              (bradleyTerryCenteredSet (Fin L)) (θHat k)) →
          Tendsto θHat atTop (𝓝 θStar))) := by
  obtain ⟨θStar, ⟨hθ_mem, hθ_min⟩, hθ_uniq⟩ :=
    existsUnique_isMinOn_bradleyTerryNegLogLik (popWinProb_nonneg μ (X 0)) hsc
  refine ⟨θStar, hθ_mem, hθ_min, fun θ hm hmin ↦ hθ_uniq θ ⟨hm, hmin⟩, ?_⟩
  have hfreq := tendsto_ae_winFreq_of_stream μ hmeas hindep hident hMN
  have hc_pos : ∀ᶠ k in atTop, (0 : ℝ) < (M k : ℝ) * (N k : ℝ) :=
    (hMN.eventually (eventually_gt_atTop 0)).mono fun _ hk ↦ by
      rw [← Nat.cast_mul]; exact Nat.cast_pos.mpr hk
  filter_upwards [hfreq] with ω hω
  let W : ℕ → Fin L → Fin L → ℝ := fun k ↦ winCountReal (tensorOfStream (M k) (N k) X ω)
  let Wn : ℕ → Fin L → Fin L → ℝ := fun k i j ↦ ((M k : ℝ) * (N k : ℝ))⁻¹ * W k i j
  have hw_nn : ∀ k i j, 0 ≤ W k i j := fun k i j ↦ by
    dsimp only [W]; rw [winCountReal_apply]; exact Nat.cast_nonneg _
  have hwn_nn : ∀ k i j, 0 ≤ Wn k i j := fun k i j ↦ mul_nonneg (by positivity) (hw_nn k i j)
  have hsc_W : ∀ᶠ k in atTop, (winDigraph (W k)).IsStronglyConnected := by
    filter_upwards [hc_pos, eventually_isStronglyConnected_winDigraph hω hsc] with k hck hscn
    change (winDigraph (fun i j ↦ ((M k : ℝ) * (N k : ℝ))⁻¹ * W k i j)).IsStronglyConnected
      at hscn
    rwa [winDigraph_smul_pos (W k) (inv_pos.mpr hck)] at hscn
  refine ⟨hsc_W, hsc_W.mono (fun k hscn ↦
    existsUnique_isMinOn_bradleyTerryNegLogLik (hw_nn k) hscn), fun θHat hθHat ↦ ?_⟩
  have hmin_Wn : ∀ᶠ k in atTop, IsMinOn (bradleyTerryNegLogLik (Wn k))
      (bradleyTerryCenteredSet (Fin L)) (θHat k) := by
    filter_upwards [hc_pos, hθHat] with k hck hmin
    exact (isMinOn_centered_smul_weights_iff (W k) (inv_pos.mpr hck) (θHat k)).mpr hmin.2
  exact (tendsto_bradleyTerry_centeredMLE hwn_nn hω hsc hθ_mem hθ_min
    (hθHat.mono fun _ h ↦ h.1) hmin_Wn).2

/-! ### Stochastic disagreement witness -/

private lemma eventually_disagree_of_limits {W : ℕ → Fin 3 → Fin 3 → ℝ}
    (hw : ∀ k i j, 0 ≤ W k i j) {score₁ score₂ : ℕ → Fin 3 → ℝ}
    {pStar : Fin 3 → ℝ} (hp_ord : pStar 2 < pStar 1 ∧ pStar 1 < pStar 0)
    (h1 : ∀ l, Tendsto (fun k ↦ score₁ k l) atTop (𝓝 (pStar l)))
    (h2_iff : ∀ᶠ k in atTop, (score₂ k 2 < score₂ k 1 ∧ score₂ k 1 < score₂ k 0) ↔
      (score₁ k 2 < score₁ k 1 ∧ score₁ k 1 < score₁ k 0))
    (hsc : ∀ᶠ k in atTop, (winDigraph (W k)).IsStronglyConnected)
    (huniq : ∀ᶠ k in atTop, ∃! θ : EuclideanSpace ℝ (Fin 3),
      θ ∈ bradleyTerryCenteredSet (Fin 3) ∧
        IsMinOn (bradleyTerryNegLogLik (W k)) (bradleyTerryCenteredSet (Fin 3)) θ)
    {θStar : EuclideanSpace ℝ (Fin 3)} (hθ_ord : θStar 2 < θStar 0 ∧ θStar 0 < θStar 1)
    (htend : ∀ θHat : ℕ → EuclideanSpace ℝ (Fin 3),
      (∀ᶠ k in atTop, θHat k ∈ bradleyTerryCenteredSet (Fin 3) ∧
        IsMinOn (bradleyTerryNegLogLik (W k)) (bradleyTerryCenteredSet (Fin 3)) (θHat k)) →
      Tendsto θHat atTop (𝓝 θStar)) :
    ∀ᶠ k in atTop, (score₁ k 2 < score₁ k 1 ∧ score₁ k 1 < score₁ k 0) ∧
      (score₂ k 2 < score₂ k 1 ∧ score₂ k 1 < score₂ k 0) ∧
      (winDigraph (W k)).IsStronglyConnected ∧
      (∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
        IsMinOn (bradleyTerryNegLogLik (W k)) (bradleyTerryCenteredSet (Fin 3)) θ →
          θ 2 < θ 0 ∧ θ 0 < θ 1 ∧ kendallTauB (score₁ k) θ = 1 / 3 ∧
            kendallTauB (score₂ k) θ = 1 / 3) ∧
      (∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) →
        IsMaxOn (bradleyTerryLogLik (W k)) {p | ∀ i, 0 < p i} π →
          π 2 < π 0 ∧ π 0 < π 1 ∧ kendallTauB (score₁ k) π = 1 / 3 ∧
            kendallTauB (score₂ k) π = 1 / 3) := by
  classical
  let θHat : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    if h : ∃! θ : EuclideanSpace ℝ (Fin 3), θ ∈ bradleyTerryCenteredSet (Fin 3) ∧
      IsMinOn (bradleyTerryNegLogLik (W k)) (bradleyTerryCenteredSet (Fin 3)) θ
    then Classical.choose h.exists else 0
  have hθHat_ev : ∀ᶠ k in atTop, θHat k ∈ bradleyTerryCenteredSet (Fin 3) ∧
      IsMinOn (bradleyTerryNegLogLik (W k)) (bradleyTerryCenteredSet (Fin 3)) (θHat k) :=
    huniq.mono fun k hk ↦ by
      simp only [θHat, hk, ↓reduceDIte]; exact Classical.choose_spec hk.exists
  have hcoord (i : Fin 3) : Tendsto (fun k ↦ θHat k i) atTop (𝓝 (θStar i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).continuousAt.tendsto.comp
      (htend θHat hθHat_ev)
  have hs1 : ∀ᶠ k in atTop, score₁ k 2 < score₁ k 1 ∧ score₁ k 1 < score₁ k 0 :=
    ((h1 2).eventually_lt (h1 1) hp_ord.1).and ((h1 1).eventually_lt (h1 0) hp_ord.2)
  have hs2 : ∀ᶠ k in atTop, score₂ k 2 < score₂ k 1 ∧ score₂ k 1 < score₂ k 0 :=
    (hs1.and h2_iff).mono fun _ ⟨hk1, hk2⟩ ↦ hk2.mpr hk1
  have hθ_ev : ∀ᶠ k in atTop, θHat k 2 < θHat k 0 ∧ θHat k 0 < θHat k 1 :=
    ((hcoord 2).eventually_lt (hcoord 0) hθ_ord.1).and
      ((hcoord 0).eventually_lt (hcoord 1) hθ_ord.2)
  filter_upwards [hs1, hs2, hsc, huniq, hθHat_ev, hθ_ev] with k hk1 hk2 hsc_k huniq_k hmin_k hord_k
  refine ⟨hk1, hk2, hsc_k, ?_, ?_⟩
  · intro θ hm hmin; have heq : θ = θHat k := huniq_k.unique ⟨hm, hmin⟩ hmin_k; subst heq
    exact ⟨hord_k.1, hord_k.2, kendallTauB_order_012_vs_102 hk1 hord_k,
      kendallTauB_order_012_vs_102 hk2 hord_k⟩
  · intro π hπ hmax
    have hfoc := (isMinOn_centered_bradleyTerryNegLogLik_iff_foc (hw k) (θHat k)).mp hmin_k.2
    have hexp : ∀ i, 0 < Real.exp (θHat k i) := fun i ↦ Real.exp_pos _
    obtain ⟨c, hc, hc_eq⟩ := isMaxOn_pos_bradleyTerryLogLik_eq_smul (hw k) hsc_k hexp hπ
      ((isMaxOn_pos_bradleyTerryLogLik_iff_foc (hw k) hexp).mpr hfoc) hmax
    have hπ_ord : π 2 < π 0 ∧ π 0 < π 1 := by
      simp only [hc_eq, Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hord_k.1) hc,
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hord_k.2) hc⟩
    exact ⟨hπ_ord.1, hπ_ord.2, kendallTauB_order_012_vs_102 hk1 hπ_ord,
      kendallTauB_order_012_vs_102 hk2 hπ_ord⟩

private lemma pop_counterexample_of_types {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X₀ : Ω → (Fin 3 → Bool)} (hX₀ : Measurable X₀)
    (hA : μ {ω | X₀ ω = ![false, true, true]} = 2 / 8)
    (hB : μ {ω | X₀ ω = ![true, false, false]} = 3 / 8)
    (hC : μ {ω | X₀ ω = ![true, true, false]} = 3 / 8) :
    (∀ l : Fin 3, popAccuracy μ X₀ l = meanAccuracy counterexampleTensor l) ∧
      (∀ i j : Fin 3,
        popWinProb μ X₀ i j = (1 / 8 : ℝ) * winCountReal counterexampleTensor i j) := by
  classical
  let tA : Fin 3 → Bool := ![false, true, true]
  let tB : Fin 3 → Bool := ![true, false, false]
  let tC : Fin 3 → Bool := ![true, true, false]
  let sA : Set Ω := {ω | X₀ ω = tA}; let sB : Set Ω := {ω | X₀ ω = tB}
  let sC : Set Ω := {ω | X₀ ω = tC}
  have hm (t : Fin 3 → Bool) : MeasurableSet {ω | X₀ ω = t} := hX₀ (measurableSet_singleton t)
  have hdisj {t₁ t₂ : Fin 3 → Bool} (hne : t₁ ≠ t₂) :
      Disjoint {ω | X₀ ω = t₁} {ω | X₀ ω = t₂} :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)
  have hdAB := hdisj (by decide : tA ≠ tB); have hdAC := hdisj (by decide : tA ≠ tC)
  have hdBC := hdisj (by decide : tB ≠ tC)
  have hsum1 : (2 / 8 : ENNReal) + 3 / 8 + 3 / 8 = 1 := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]; norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hcompl0 : μ (sA ∪ sB ∪ sC)ᶜ = 0 := by
    rw [measure_compl (((hm tA).union (hm tB)).union (hm tC)) (measure_ne_top μ _), measure_univ,
      measure_union (hdAC.union_left hdBC) (hm tC), measure_union hdAB (hm tB), hA, hB, hC,
      hsum1, tsub_self]
  have hreal (q : (Fin 3 → Bool) → Prop) : (μ {ω | q (X₀ ω)}).toReal =
      (if q tA then (2 / 8 : ℝ) else 0) + (if q tB then (3 / 8 : ℝ) else 0) +
        (if q tC then (3 / 8 : ℝ) else 0) := by
    let E : Set Ω := {ω | q (X₀ ω)}
    have hmE : MeasurableSet E := hX₀ (MeasurableSet.of_discrete (s := {x | q x}))
    have hsplit : E ∩ (sA ∪ sB ∪ sC) = (E ∩ sA) ∪ (E ∩ sB) ∪ (E ∩ sC) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have hE_sum : μ E = μ (E ∩ sA) + μ (E ∩ sB) + μ (E ∩ sC) := by
      have hnull : μ (E \ (sA ∪ sB ∪ sC)) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl E (sA ∪ sB ∪ sC)) hcompl0
      rw [← measure_inter_add_sdiff E (((hm tA).union (hm tB)).union (hm tC)), hnull, add_zero,
        hsplit, measure_union ((hdAC.mono Set.inter_subset_right Set.inter_subset_right).union_left
          (hdBC.mono Set.inter_subset_right Set.inter_subset_right)) (hmE.inter (hm tC)),
        measure_union (hdAB.mono Set.inter_subset_right Set.inter_subset_right) (hmE.inter (hm tB))]
    have hpart (t : Fin 3 → Bool) (r : ENNReal) (hr : μ {ω | X₀ ω = t} = r) :
        μ (E ∩ {ω | X₀ ω = t}) = if q t then r else 0 := by
      by_cases hqt : q t
      · have hsub : {ω | X₀ ω = t} ⊆ E := fun ω (hω : X₀ ω = t) ↦ by
          dsimp only [E]; rw [Set.mem_ofPred_eq, hω]; exact hqt
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hqt),
          Set.inter_eq_right.mpr hsub, hr]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hqt h),
          show E ∩ {ω | X₀ ω = t} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
            fun ω ⟨h1, h2⟩ ↦ hqt (h2 ▸ h1), measure_empty]
    have hfin (t : Fin 3 → Bool) {r : ENNReal} (hr : r ≠ ⊤) : (if q t then r else 0) ≠ ⊤ := by
      split_ifs <;> simp [hr]
    have h28 : (2 / 8 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    have h38 : (3 / 8 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    rw [hE_sum, hpart tA (2 / 8) hA, hpart tB (3 / 8) hB, hpart tC (3 / 8) hC,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin _ h28, hfin _ h38⟩) (hfin _ h38),
      ENNReal.toReal_add (hfin _ h28) (hfin _ h38)]
    split_ifs <;> simp [ENNReal.toReal_div]
  refine ⟨fun l ↦ ?_, fun i j ↦ ?_⟩
  · rw [popAccuracy_apply, hreal fun x ↦ x l = true]
    rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · rw [meanAccuracy_counterexampleTensor_zero]; norm_num [tA, tB, tC]
    · rw [meanAccuracy_counterexampleTensor_one]; norm_num [tA, tB, tC]
    · rw [meanAccuracy_counterexampleTensor_two]; norm_num [tA, tB, tC]
  · rw [popWinProb_apply, hreal fun x ↦ x i = true ∧ x j = false, winCountReal_counterexampleTensor]
    fin_cases i <;> fin_cases j <;> simp [tA, tB, tC] <;> norm_num

/-- Abstract i.i.d. stochastic disagreement witness: under i.i.d. draws from the
`(2/8, 3/8, 3/8)` distribution on Types A/B/C, along any `(M k, N k)` with `M k * N k → ∞`, a.s.
eventually `meanAccuracy` and `bayesUniformBinary` rank `0 > 1 > 2` while centered and positive
BT-ML solutions rank `1 > 0 > 2` with Kendall's `τ_b = 1 / 3`. -/
theorem stochastic_disagreement_of_iid {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → (Fin 3 → Bool)}
    (hmeas : ∀ t, Measurable (X t)) (hindep : Pairwise fun s t ↦ IndepFun (X s) (X t) μ)
    (hident : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hA : μ {ω | X 0 ω = ![false, true, true]} = 2 / 8)
    (hB : μ {ω | X 0 ω = ![true, false, false]} = 3 / 8)
    (hC : μ {ω | X 0 ω = ![true, true, false]} = 3 / 8)
    {M N : ℕ → ℕ} (hMN : Tendsto (fun k ↦ M k * N k) atTop atTop) :
    (∀ l : Fin 3, popAccuracy μ (X 0) l = meanAccuracy counterexampleTensor l) ∧
      (∀ i j : Fin 3,
        popWinProb μ (X 0) i j = (1 / 8 : ℝ) * winCountReal counterexampleTensor i j) ∧
      (∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
        let R := tensorOfStream (M k) (N k) X ω
        (meanAccuracy R 2 < meanAccuracy R 1 ∧ meanAccuracy R 1 < meanAccuracy R 0) ∧
        (bayesUniformBinary R 2 < bayesUniformBinary R 1 ∧
          bayesUniformBinary R 1 < bayesUniformBinary R 0) ∧
        (winDigraph (winCountReal R)).IsStronglyConnected ∧
        (∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
          IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ →
            θ 2 < θ 0 ∧ θ 0 < θ 1 ∧ kendallTauB (meanAccuracy R) θ = 1 / 3 ∧
              kendallTauB (bayesUniformBinary R) θ = 1 / 3) ∧
        (∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) →
          IsMaxOn (bradleyTerryLogLik (winCountReal R)) {p | ∀ i, 0 < p i} π →
            π 2 < π 0 ∧ π 0 < π 1 ∧ kendallTauB (meanAccuracy R) π = 1 / 3 ∧
              kendallTauB (bayesUniformBinary R) π = 1 / 3)) := by
  obtain ⟨hp_eq, hW_eq⟩ := pop_counterexample_of_types μ (hmeas 0) hA hB hC
  have hW_fun : popWinProb μ (X 0) =
      fun i j ↦ (1 / 8 : ℝ) * winCountReal counterexampleTensor i j := funext₂ hW_eq
  have hsc : (winDigraph (popWinProb μ (X 0))).IsStronglyConnected := by
    rw [hW_fun, winDigraph_smul_pos _ (by norm_num : (0 : ℝ) < 1 / 8)]
    exact winDigraph_counterexampleTensor_isStronglyConnected
  have hM : ∀ᶠ k in atTop, 0 < M k :=
    (hMN.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ Nat.pos_of_mul_pos_right h
  have hmean := tendsto_ae_meanAccuracy_of_stream μ hmeas hindep hident hMN
  obtain ⟨θStar, _, hθStar_min, _, hbt⟩ :=
    tendsto_ae_centeredBT_of_stream μ hmeas hindep hident hsc hMN
  have hθStar_ord : θStar 2 < θStar 0 ∧ θStar 0 < θStar 1 := by
    rw [hW_fun, isMinOn_centered_smul_weights_iff _ (by norm_num : (0 : ℝ) < 1 / 8)] at hθStar_min
    exact counterexample_centered_minimizer_strictOrder hθStar_min
  refine ⟨hp_eq, hW_eq, ?_⟩
  filter_upwards [hmean, hbt] with ω hω_m ⟨hω_sc, hω_uniq, hω_lim⟩
  simp only [hp_eq] at hω_m
  have hbayes_iff : ∀ᶠ k in atTop,
      (bayesUniformBinary (tensorOfStream (M k) (N k) X ω) 2 <
          bayesUniformBinary (tensorOfStream (M k) (N k) X ω) 1 ∧
        bayesUniformBinary (tensorOfStream (M k) (N k) X ω) 1 <
          bayesUniformBinary (tensorOfStream (M k) (N k) X ω) 0) ↔
      (meanAccuracy (tensorOfStream (M k) (N k) X ω) 2 <
          meanAccuracy (tensorOfStream (M k) (N k) X ω) 1 ∧
        meanAccuracy (tensorOfStream (M k) (N k) X ω) 1 <
          meanAccuracy (tensorOfStream (M k) (N k) X ω) 0) :=
    hM.mono fun k hkM ↦ by
      rw [bayesUniformBinary_lt_iff_meanAccuracy_lt _ hkM,
        bayesUniformBinary_lt_iff_meanAccuracy_lt _ hkM]
  exact eventually_disagree_of_limits
    (fun k i j ↦ by rw [winCountReal_apply]; exact Nat.cast_nonneg _)
    meanAccuracy_counterexampleTensor_strictOrder hω_m hbayes_iff hω_sc hω_uniq hθStar_ord hω_lim

/-- Outcome vector in `Fin 3 → Bool` associated to atom `m : Fin 8`. -/
def counterexampleOutcome (m : Fin 8) : Fin 3 → Bool := fun l ↦ counterexampleTensor l m 0

/-- Definitional expansion of `counterexampleOutcome`. -/
theorem counterexampleOutcome_def :
    counterexampleOutcome = fun m l ↦ counterexampleTensor l m 0 := by rfl

/-- Pointwise evaluation of `counterexampleOutcome`. -/
@[simp]
theorem counterexampleOutcome_apply (m : Fin 8) (l : Fin 3) :
    counterexampleOutcome m l = counterexampleTensor l m 0 := by rfl

private lemma counterexampleOutcome_eq (m : Fin 8) :
    counterexampleOutcome m = if m.val < 2 then ![false, true, true]
      else if m.val < 5 then ![true, false, false] else ![true, true, false] := by
  ext l; simp [counterexampleOutcome_apply, counterexampleTensor_apply]; split_ifs <;> rfl

/-- Uniform probability measure on `Fin 8`, assigning mass `1 / 8` to each outcome atom. -/
noncomputable def counterexampleAtomMeasure : Measure (Fin 8) := ((8 : ENNReal)⁻¹) • Measure.count

/-- `counterexampleAtomMeasure` is a probability measure. -/
theorem isProbabilityMeasure_counterexampleAtomMeasure :
    IsProbabilityMeasure counterexampleAtomMeasure := by
  refine ⟨?_⟩
  rw [counterexampleAtomMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Canonical i.i.d. probability measure on `Ω = ℕ → Fin 8` via `Measure.infinitePi`. -/
noncomputable def counterexampleMeasure : Measure (ℕ → Fin 8) :=
  Measure.infinitePi fun _ : ℕ ↦ counterexampleAtomMeasure

/-- `counterexampleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  have := isProbabilityMeasure_counterexampleAtomMeasure; rw [counterexampleMeasure]; infer_instance

/-- Coordinate outcome stream `X t ω = counterexampleOutcome (ω t)` on `Ω = ℕ → Fin 8`. -/
def counterexampleStream (t : ℕ) (ω : ℕ → Fin 8) : Fin 3 → Bool := counterexampleOutcome (ω t)

/-- Definitional expansion of `counterexampleStream`. -/
theorem counterexampleStream_def (t : ℕ) :
    counterexampleStream t = fun ω ↦ counterexampleOutcome (ω t) := by rfl

/-- Pointwise evaluation of `counterexampleStream`. -/
@[simp]
theorem counterexampleStream_apply (t : ℕ) (ω : ℕ → Fin 8) :
    counterexampleStream t ω = counterexampleOutcome (ω t) := by rfl

/-- Explicit `infinitePi` strong-law convergence on `Ω = ℕ → Fin 8` proved directly via
`TauCeti.Probability.strong_law_ae_infinitePi`. -/
theorem counterexample_infinitePi_slln :
    ∀ᵐ ω ∂counterexampleMeasure,
      (∀ l : Fin 3, Tendsto
        (fun N : ℕ ↦ meanAccuracy (tensorOfStream 1 N counterexampleStream ω) l)
        atTop (𝓝 (meanAccuracy counterexampleTensor l))) ∧
      (∀ i j : Fin 3, Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * winCountReal (tensorOfStream 1 N counterexampleStream ω) i j)
        atTop (𝓝 ((1 / 8 : ℝ) * winCountReal counterexampleTensor i j))) := by
  have := isProbabilityMeasure_counterexampleAtomMeasure
  have hacc : ∀ l : Fin 3, ∀ᵐ ω ∂counterexampleMeasure,
      Tendsto (fun N : ℕ ↦ meanAccuracy (tensorOfStream 1 N counterexampleStream ω) l)
        atTop (𝓝 (meanAccuracy counterexampleTensor l)) := fun l ↦ by
    let f : Fin 8 → ℝ := fun m ↦ accInd l (counterexampleOutcome m)
    have hlaw := TauCeti.Probability.strong_law_ae_infinitePi counterexampleAtomMeasure
      (Integrable.of_finite : Integrable f counterexampleAtomMeasure)
    have hint_val : ∫ m, f m ∂counterexampleAtomMeasure = meanAccuracy counterexampleTensor l := by
      rw [counterexampleAtomMeasure, integral_smul_measure, integral_count, smul_eq_mul,
        ENNReal.toReal_inv, show (8 : ENNReal).toReal = (8 : ℝ) by norm_num,
        meanAccuracy_eq_totalSolveCount, totalSolveCount_apply, Nat.cast_sum]
      simp only [Nat.cast_one, mul_one, inv_mul_eq_div, solveCount_apply, Fin.sum_univ_one]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      cases h : counterexampleTensor l m 0 <;> simp [f, accInd, counterexampleOutcome_apply, h]
    rw [hint_val] at hlaw
    filter_upwards [hlaw] with ω hω
    refine hω.congr fun N ↦ ?_
    rw [meanAccuracy_tensorOfStream counterexampleStream ω l, one_mul, smul_eq_mul]; rfl
  have hwin : ∀ p : Fin 3 × Fin 3, ∀ᵐ ω ∂counterexampleMeasure, Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * winCountReal (tensorOfStream 1 N counterexampleStream ω) p.1 p.2)
        atTop (𝓝 ((1 / 8 : ℝ) * winCountReal counterexampleTensor p.1 p.2)) := fun ⟨i, j⟩ ↦ by
    let f : Fin 8 → ℝ := fun m ↦ winInd i j (counterexampleOutcome m)
    have hlaw := TauCeti.Probability.strong_law_ae_infinitePi counterexampleAtomMeasure
      (Integrable.of_finite : Integrable f counterexampleAtomMeasure)
    have hint_val : ∫ m, f m ∂counterexampleAtomMeasure =
        (1 / 8 : ℝ) * winCountReal counterexampleTensor i j := by
      rw [counterexampleAtomMeasure, integral_smul_measure, integral_count, smul_eq_mul,
        ENNReal.toReal_inv, show (8 : ENNReal).toReal = (8 : ℝ) by norm_num,
        winCountReal_apply, winCount_apply, Nat.cast_sum]
      simp only [one_div, Fin.sum_univ_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; congr 1
    rw [hint_val] at hlaw
    filter_upwards [hlaw] with ω hω
    refine hω.congr fun N ↦ ?_
    rw [winCountReal_tensorOfStream counterexampleStream ω i j, one_mul, smul_eq_mul]; rfl
  filter_upwards [ae_all_iff.mpr hacc, ae_all_iff.mpr hwin] with ω hm hw
  exact ⟨hm, fun i j ↦ hw (i, j)⟩

/-- Explicit `infinitePi` stochastic disagreement witness on `(ℕ → Fin 8, counterexampleMeasure)`:
along any `(M k, N k)` with `M k * N k → ∞` (in particular any fixed `M ≥ 1` with `N → ∞`),
a.s. eventually `meanAccuracy` and `bayesUniformBinary` rank `0 > 1 > 2` while centered and
positive BT-ML solutions rank `1 > 0 > 2` with Kendall's `τ_b = 1 / 3`. -/
theorem counterexample_infinitePi_disagreement {M N : ℕ → ℕ}
    (hMN : Tendsto (fun k ↦ M k * N k) atTop atTop) :
    (∀ l : Fin 3, popAccuracy counterexampleMeasure (counterexampleStream 0) l =
        meanAccuracy counterexampleTensor l) ∧
      (∀ i j : Fin 3, popWinProb counterexampleMeasure (counterexampleStream 0) i j =
        (1 / 8 : ℝ) * winCountReal counterexampleTensor i j) ∧
      (∀ᵐ ω ∂counterexampleMeasure, ∀ᶠ k in atTop,
        let R := tensorOfStream (M k) (N k) counterexampleStream ω
        (meanAccuracy R 2 < meanAccuracy R 1 ∧ meanAccuracy R 1 < meanAccuracy R 0) ∧
        (bayesUniformBinary R 2 < bayesUniformBinary R 1 ∧
          bayesUniformBinary R 1 < bayesUniformBinary R 0) ∧
        (winDigraph (winCountReal R)).IsStronglyConnected ∧
        (∀ θ ∈ bradleyTerryCenteredSet (Fin 3),
          IsMinOn (bradleyTerryNegLogLik (winCountReal R)) (bradleyTerryCenteredSet (Fin 3)) θ →
            θ 2 < θ 0 ∧ θ 0 < θ 1 ∧ kendallTauB (meanAccuracy R) θ = 1 / 3 ∧
              kendallTauB (bayesUniformBinary R) θ = 1 / 3) ∧
        (∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) →
          IsMaxOn (bradleyTerryLogLik (winCountReal R)) {p | ∀ i, 0 < p i} π →
            π 2 < π 0 ∧ π 0 < π 1 ∧ kendallTauB (meanAccuracy R) π = 1 / 3 ∧
              kendallTauB (bayesUniformBinary R) π = 1 / 3)) := by
  have := isProbabilityMeasure_counterexampleAtomMeasure
  have := isProbabilityMeasure_counterexampleMeasure
  have hmeas (t : ℕ) : Measurable (counterexampleStream t) :=
    (measurable_of_finite counterexampleOutcome).comp (measurable_pi_apply t)
  have hindep : Pairwise fun s t ↦
      IndepFun (counterexampleStream s) (counterexampleStream t) counterexampleMeasure :=
    fun _ _ hst ↦ (iIndepFun_infinitePi
      (fun _ : ℕ ↦ measurable_of_finite counterexampleOutcome)).indepFun hst
  have hident (t : ℕ) : IdentDistrib (counterexampleStream t) (counterexampleStream 0)
      counterexampleMeasure counterexampleMeasure := by
    refine ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    have hmap (s : ℕ) : Measure.map (counterexampleOutcome ∘ fun ω : ℕ → Fin 8 ↦ ω s)
        counterexampleMeasure = Measure.map counterexampleOutcome counterexampleAtomMeasure := by
      rw [← Measure.map_map (measurable_of_finite counterexampleOutcome) (measurable_pi_apply s),
        counterexampleMeasure, Measure.infinitePi_map_eval]
    change Measure.map (counterexampleOutcome ∘ fun ω ↦ ω t) counterexampleMeasure =
      Measure.map (counterexampleOutcome ∘ fun ω ↦ ω 0) counterexampleMeasure
    rw [hmap t, hmap 0]
  have hmass (t : Fin 3 → Bool) : counterexampleMeasure {ω | counterexampleStream 0 ω = t} =
      ((Finset.univ.filter fun m : Fin 8 ↦ counterexampleOutcome m = t).card : ENNReal) / 8 := by
    have hs : MeasurableSet {m : Fin 8 | counterexampleOutcome m = t} := MeasurableSet.of_discrete
    have hpre : counterexampleMeasure {ω | counterexampleStream 0 ω = t} =
        counterexampleAtomMeasure {m : Fin 8 | counterexampleOutcome m = t} := by
      have hm0 : Measurable (fun ω : ℕ → Fin 8 ↦ ω 0) :=
        measurable_pi_apply (a := (0 : ℕ))
      calc counterexampleMeasure {ω | counterexampleStream 0 ω = t}
          = (counterexampleMeasure.map (fun ω : ℕ → Fin 8 ↦ ω 0))
              {m : Fin 8 | counterexampleOutcome m = t} := by
            rw [Measure.map_apply hm0 hs]; rfl
        _ = counterexampleAtomMeasure {m : Fin 8 | counterexampleOutcome m = t} := by
            rw [counterexampleMeasure, Measure.infinitePi_map_eval]
    rw [hpre, counterexampleAtomMeasure, smul_apply, smul_eq_mul,
      show {m : Fin 8 | counterexampleOutcome m = t} =
        (Finset.univ.filter fun m : Fin 8 ↦ counterexampleOutcome m = t : Set (Fin 8)) from by
          ext m; simp, Measure.count_apply_finset, mul_comm, div_eq_mul_inv]
  have hcard (v : Fin 3 → Bool) :
      (Finset.univ.filter fun m : Fin 8 ↦ counterexampleOutcome m = v).card =
        ∑ m : Fin 8, if (if m.val < 2 then ![false, true, true] else
          if m.val < 5 then ![true, false, false] else ![true, true, false]) = v then
            1 else 0 := by
    rw [Finset.card_filter]; simp only [counterexampleOutcome_eq]
  have hcardA : (Finset.univ.filter fun m : Fin 8 ↦
      counterexampleOutcome m = ![false, true, true]).card = 2 := by
    rw [hcard, Fin.sum_univ_eight]; decide
  have hcardB : (Finset.univ.filter fun m : Fin 8 ↦
      counterexampleOutcome m = ![true, false, false]).card = 3 := by
    rw [hcard, Fin.sum_univ_eight]; decide
  have hcardC : (Finset.univ.filter fun m : Fin 8 ↦
      counterexampleOutcome m = ![true, true, false]).card = 3 := by
    rw [hcard, Fin.sum_univ_eight]; decide
  exact stochastic_disagreement_of_iid counterexampleMeasure hmeas hindep hident
    (by rw [hmass, hcardA]; norm_num) (by rw [hmass, hcardB]; norm_num)
    (by rw [hmass, hcardC]; norm_num) hMN

end Papers.arxiv_2603_10960
