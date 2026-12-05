module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Yetuyetu Kesiku, Begonya
   Garcia-Zapirain, "How Quantum Circuits Actually Learn: A Causal Identification of Genuine
   Quantum Contributions", arXiv:2603.16321 (v1), https://arxiv.org/abs/2603.16321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.Consistency
public import Papers.arxiv_2603_16321.StatisticalInference
public import Papers.arxiv_2603_16321.PureStateIdentifiability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix

/-!
# Asymptotic Consistency of Pooled OLS Estimators and Pure-State Bootstrap Invariance

This module formalizes the finite-sample and asymptotic consistency of the pooled ordinary least
squares (OLS) estimators for the causal mediation framework, the pure-state rank-deficient
reparameterization consistency and individual-slope non-consistency counterexample, the invariance
of paired bootstrap total indirect effects, and an infinite-product two-qubit quantum circuit
witness from Kesiku and Garcia-Zapirain (`arXiv:2603.16321v1`).

## Main declarations

- **Mediator OLS recovery & asymptotic consistency**:
  `pooledMediatorEstimate_treatmentInvariant_error`, `mediatorDiff_eq_add_of_linearSem`,
  `tendsto_ae_pooledMediatorEstimate`, `tendstoInMeasure_pooledMediatorEstimate`.
- **Full-rank outcome & joint OLS consistency**:
  `clusterScore_integrable_of_indep`, `clusterScore_integral_eq_zero_of_indep`,
  `tendsto_ae_pooledOutcomeOlsEstimate`, `tendstoInMeasure_pooledOutcomeOlsEstimate`,
  `consistency_of_ols_estimators_fullRank`.
- **Pure-state rank-deficient consistency, counterexample & bootstrap invariance**:
  `pairedPureStateReducedCluster`, `pairedClusterDesign_mediatorVector_eq_mul_reparam`,
  `pooledOutcomeDesign_mediatorVector_eq_pureStateOutcomeDesign`,
  `exists_pureState_olsMinimizer_not_consistent_beta`, `tendsto_ae_pureState_ols_effects`,
  `tendstoInMeasure_pureState_ols_effects`, `pureState_bootstrapTotalNIE_eq_of_normalEq`,
  `pureState_percentileBootstrapCI_totalNIE_invariant`.
- **Infinite-product two-qubit quantum circuit witness**:
  `uniformFin3BoolMeasure`, `quantumWitnessSampleMeasure`, `quantumWitnessClusterStates`,
  `quantumWitnessStateSeq`, `quantumWitnessOutcomeDisturbance`,
  `exists_consistent_pureState_quantum_ols`.

## Source correspondence

Source: `arXiv:2603.16321v1`:

- Section 4 (*Statistical Estimation and Inference*) and Appendix E.1 (`sec:inference`, Theorem
  *Consistency of OLS Estimators*): `pooledMediatorEstimate_treatmentInvariant_error`,
  `tendsto_ae_pooledMediatorEstimate`, `tendstoInMeasure_pooledMediatorEstimate`,
  `clusterScore_integral_eq_zero_of_indep`, `tendsto_ae_pooledOutcomeOlsEstimate`,
  `tendstoInMeasure_pooledOutcomeOlsEstimate`, `consistency_of_ols_estimators_fullRank`,
  `exists_pureState_olsMinimizer_not_consistent_beta`, `tendsto_ae_pureState_ols_effects`,
  `tendstoInMeasure_pureState_ols_effects`, `exists_consistent_pureState_quantum_ols`.
- Section 4 and Appendix E.3 (Definition *Nonparametric Percentile Bootstrap* combined with
  Appendix D.2 Proposition `prop:identifiable_indirect`):
  `pureState_bootstrapTotalNIE_eq_of_normalEq`,
  `pureState_percentileBootstrapCI_totalNIE_invariant`.

## Formalization notes

In `arXiv:2603.16321v1`, Appendix E.1, Theorem (*Consistency of OLS Estimators*) states that
$(\hat{\tau}, \hat{\bm{\beta}}, \hat{\bm{\alpha}}) \xrightarrow{p} (\tau, \bm{\beta}, \bm{\alpha})$
as $N_{\mathrm{test}} \to \infty$ under Assumptions 1--3 and standard regularity conditions. On
general $K$-mediator designs whose population cluster Gram matrix
$\mathbb{E}[\bm{X}_s^\top \bm{X}_s]$ is nonsingular, full coordinatewise consistency holds both
almost surely (`tendsto_ae_pooledOutcomeOlsEstimate`, `tendsto_ae_pooledMediatorEstimate`) and in
probability (`consistency_of_ols_estimators_fullRank`). However, when all four pure-state quantum
mediators $(S_A, \gamma_A, L_A, I(A{:}B))$ are included simultaneously in the 6-column outcome
design, `pureStateOutcomeDesign_rank_le_four` forces $\det(\bm{X}^\top \bm{X}) = 0$ for every
sample size $N$, so shifting any global OLS minimizer sequence along `pureStateKernelVec` produces
valid global OLS minimizers whose individual mediator slopes $\tilde{\beta}_{N,k}$ do not converge
in probability to $\beta_k$ (`exists_pureState_olsMinimizer_not_consistent_beta`). Under
nonsingularity of the reduced 4-column population Gram matrix on $(1, t, S_A, \gamma_A)$, the
mediator contrast $\hat{\bm{\alpha}}_N \to \bm{\alpha}$, the direct effect $\tilde{\tau}_N \to
\tau$, the composite slopes $(\tilde{\beta}_{N,0} + 2\tilde{\beta}_{N,3},
\tilde{\beta}_{N,1} - \tilde{\beta}_{N,2}) \to (\beta_0 + 2\beta_3, \beta_1 - \beta_2)$, and the
total indirect effect $\tilde{\bm{\beta}}_N^\top \hat{\bm{\alpha}}_N \to \bm{\beta}^\top
\bm{\alpha}$ converge both almost surely and in probability for every choice of normal-equation
solution (`tendsto_ae_pureState_ols_effects`, `tendstoInMeasure_pureState_ols_effects`).
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators Matrix Topology ProbabilityTheory ENNReal InnerProductSpace

namespace Papers.arxiv_2603_16321

/-! ### Private Measure-Theoretic and Variational Helpers -/

section PrivateHelpers

private lemma aestronglyMeasurable_finsetSum_local {Ω β : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (s : Finset β) (f : β → Ω → ℝ) (hf : ∀ b ∈ s, AEStronglyMeasurable (f b) P) :
    AEStronglyMeasurable (fun ω ↦ ∑ b ∈ s, f b ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma tendstoInMeasure_add_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop (fun _ ↦ c₁))
    (h₂ : TendstoInMeasure P f₂ atTop (fun _ ↦ c₂)) :
    TendstoInMeasure P (fun N ω ↦ f₁ N ω + f₂ N ω) atTop (fun _ ↦ c₁ + c₂) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have ht₁ := (tendstoInMeasure_iff_dist.1 h₁) (ε / 2) (half_pos hε)
  have ht₂ := (tendstoInMeasure_iff_dist.1 h₂) (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ht₁.add ht₂) (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun N ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  change ε ≤ dist (f₁ N ω + f₂ N ω) (c₁ + c₂) at hω
  have hdist : dist (f₁ N ω + f₂ N ω) (c₁ + c₂) ≤ dist (f₁ N ω) c₁ + dist (f₂ N ω) c₂ := by
    simp only [Real.dist_eq]
    rw [show f₁ N ω + f₂ N ω - (c₁ + c₂) = (f₁ N ω - c₁) + (f₂ N ω - c₂) by ring]
    exact abs_add_le _ _
  linarith

private lemma tendstoInMeasure_mul_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop (fun _ ↦ c₁))
    (h₂ : TendstoInMeasure P f₂ atTop (fun _ ↦ c₂)) :
    TendstoInMeasure P (fun N ω ↦ f₁ N ω * f₂ N ω) atTop (fun _ ↦ c₁ * c₂) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let M : ℝ := |c₁| + |c₂| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos zero_lt_two hM))
  have ht₁ := (tendstoInMeasure_iff_dist.1 h₁) δ hδ
  have ht₂ := (tendstoInMeasure_iff_dist.1 h₂) δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ht₁.add ht₂) (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun N ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  obtain ⟨hd₁, hd₂⟩ := hnot
  change ε ≤ dist (f₁ N ω * f₂ N ω) (c₁ * c₂) at hω
  have hMδ : M * δ ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 (ε / (2 * M))) hM.le
    have hrhs : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM.ne']
    linarith
  simp only [Real.dist_eq] at hd₁ hd₂ hω
  have htri₁ := abs_add_le
    ((f₁ N ω - c₁) * (f₂ N ω - c₂) + c₂ * (f₁ N ω - c₁)) (c₁ * (f₂ N ω - c₂))
  have htri₂ := abs_add_le ((f₁ N ω - c₁) * (f₂ N ω - c₂)) (c₂ * (f₁ N ω - c₁))
  rw [abs_mul] at htri₁
  rw [abs_mul, abs_mul] at htri₂
  have hquad : |f₁ N ω - c₁| * |f₂ N ω - c₂| ≤ 1 * δ :=
    mul_le_mul (hd₁.le.trans (min_le_left _ _)) hd₂.le (abs_nonneg _) zero_le_one
  have hc₂_le : |c₂| * |f₁ N ω - c₁| ≤ |c₂| * δ := mul_le_mul_of_nonneg_left hd₁.le (abs_nonneg _)
  have hc₁_le : |c₁| * |f₂ N ω - c₂| ≤ |c₁| * δ := mul_le_mul_of_nonneg_left hd₂.le (abs_nonneg _)
  have heq : f₁ N ω * f₂ N ω - c₁ * c₂ =
      (f₁ N ω - c₁) * (f₂ N ω - c₂) + c₂ * (f₁ N ω - c₁) + c₁ * (f₂ N ω - c₂) := by ring
  rw [heq] at hω
  have hexp : 1 * δ + |c₂| * δ + |c₁| * δ = M * δ := by dsimp [M]; ring
  linarith

private lemma tendstoInMeasure_finsetSum_const {Ω β : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (s : Finset β) {f : β → ℕ → Ω → ℝ} {c : β → ℝ}
    (hf : ∀ b ∈ s, TendstoInMeasure P (f b) atTop (fun _ ↦ c b)) :
    TendstoInMeasure P (fun N ω ↦ ∑ b ∈ s, f b N ω) atTop (fun _ ↦ ∑ b ∈ s, c b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [hε.not_ge]
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact tendstoInMeasure_add_const (hf b (Finset.mem_insert_self b s))
      (ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))

private lemma exists_isMinOn_olsObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    ∃ θ : κ → ℝ, IsMinOn (ProbabilityTheory.olsObjective X y) Set.univ θ := by
  classical
  let L : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin X
  let U : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range L
  let yE : EuclideanSpace ℝ ι := WithLp.toLp (2 : ℝ≥0∞) y
  obtain ⟨θE, hθE⟩ := (U.orthogonalProjectionOnto yE).2
  refine ⟨θE.ofLp, fun β _ ↦ ?_⟩
  change ProbabilityTheory.olsObjective X y θE.ofLp ≤ ProbabilityTheory.olsObjective X y β
  have hobj_eq : ∀ v : EuclideanSpace ℝ κ,
      ProbabilityTheory.olsObjective X y v.ofLp = ‖yE - L v‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, ProbabilityTheory.olsObjective_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [yE, L, Real.norm_eq_abs, sq_abs]
  let βE : EuclideanSpace ℝ κ := WithLp.toLp (2 : ℝ≥0∞) β
  have hproj : L θE = U.starProjection yE := hθE
  have horth : ⟪yE - U.starProjection yE, U.starProjection yE - L βE⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' U _).1 (U.sub_starProjection_mem_orthogonal yE) _
      (U.sub_mem (Submodule.coe_mem _) (LinearMap.mem_range_self L βE))
  have hpyth : ‖yE - L βE‖ ^ 2 =
      ‖yE - U.starProjection yE‖ ^ 2 + ‖U.starProjection yE - L βE‖ ^ 2 := by
    have hsplit : yE - L βE = (yE - U.starProjection yE) + (U.starProjection yE - L βE) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hθ_eta : WithLp.toLp (2 : ℝ≥0∞) θE.ofLp = θE := rfl
  rw [← hθ_eta, hobj_eq θE, hobj_eq βE, hproj, hpyth]
  linarith [sq_nonneg ‖U.starProjection yE - L βE‖]

end PrivateHelpers

/-! ### 1. Consistency of Mediator OLS Estimator `pooledMediatorEstimate` -/

section MediatorOlsConsistency

/-- Exact finite-sample parameter recovery for `pooledMediatorEstimate`: under Appendix B.1
(`eq:sem_mediator`) where
$M_{s,t,k} = \alpha_{0,k} + \alpha_k \mathbf{1}_{t} + \epsilon^{(M)}_{s,k}$ has sample-specific
treatment-invariant heterogeneity $\epsilon^{(M)}_s$, the paired difference cancels
$\epsilon^{(M)}_s$ identically so $\hat{\bm{\alpha}} = \bm{\alpha}$ for every $0 < N$. -/
theorem pooledMediatorEstimate_treatmentInvariant_error {N K : ℕ} (hN : 0 < N)
    (α₀ α : Fin K → ℝ) (εM : Fin N → Fin K → ℝ) (M : Fin N → Bool → Fin K → ℝ)
    (hM : ∀ (s : Fin N) (t : Bool) (k : Fin K),
      M s t k = α₀ k + (if t then α k else 0) + εM s k) :
    pooledMediatorEstimate M = α := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext k
  rw [pooledMediatorEstimate_apply]
  have hdiff : ∀ s : Fin N, M s true k - M s false k = α k := fun s ↦ by
    rw [hM s true k, hM s false k]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  simp_rw [hdiff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne]

/-- Algebraic decomposition of paired mediator differences under linear structural mediator
equations $M_{s,t,k}(\omega) = \alpha_{0,k} + \alpha_k \mathbf{1}_t + u^{(M)}_{s,t,k}(\omega)$. -/
theorem mediatorDiff_eq_add_of_linearSem {Ω : Type*} {K : ℕ}
    (α₀ α : Fin K → ℝ) (uM M_seq : ℕ → Ω → Bool → Fin K → ℝ)
    (hM : ∀ s ω t k, M_seq s ω t k = α₀ k + (if t then α k else 0) + uM s ω t k)
    (s : ℕ) (ω : Ω) (k : Fin K) :
    M_seq s ω true k - M_seq s ω false k = α k + (uM s ω true k - uM s ω false k) := by
  rw [hM s ω true k, hM s ω false k]; simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- **Strong Consistency of Pooled Mediator OLS Estimator**: if the paired mediator contrast
satisfies $M_{s,1,k}(\omega) - M_{s,0,k}(\omega) = \alpha_k + \delta^{(M)}_{s,k}(\omega)$ where for
each $k$ the disturbances $\delta^{(M)}_{s,k}$ are pairwise independent, identically distributed,
integrable, and mean-zero, then $\hat{\bm{\alpha}}_N \to \bm{\alpha}$ almost surely as
$N \to \infty$. -/
theorem tendsto_ae_pooledMediatorEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    (M_seq : ℕ → Ω → Bool → Fin K → ℝ) (α : Fin K → ℝ) (δM : ℕ → Ω → Fin K → ℝ)
    (hM : ∀ s ω k, M_seq s ω true k - M_seq s ω false k = α k + δM s ω k)
    (hδ_indep : ∀ k, Pairwise fun a b ↦
      ProbabilityTheory.IndepFun (fun ω ↦ δM a ω k) (fun ω ↦ δM b ω k) P)
    (hδ_ident : ∀ k s, ProbabilityTheory.IdentDistrib (fun ω ↦ δM s ω k) (fun ω ↦ δM 0 ω k) P P)
    (hδ_int : ∀ k, Integrable (fun ω ↦ δM 0 ω k) P)
    (hδ_mean : ∀ k, ∫ ω, δM 0 ω k ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ k : Fin K,
      Tendsto (fun N ↦ pooledMediatorEstimate (fun s : Fin N ↦ M_seq s ω) k) atTop (𝓝 (α k)) := by
  rw [ae_all_iff]; intro k
  have hslln := ProbabilityTheory.strong_law_ae_real (fun s ω ↦ δM s ω k)
    (hδ_int k) (hδ_indep k) (hδ_ident k)
  rw [hδ_mean k] at hslln
  filter_upwards [hslln] with ω hω
  have h_add : Tendsto (fun N : ℕ ↦ α k + (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, δM s ω k)
      atTop (𝓝 (α k)) := by
    simpa using tendsto_const_nhds.add (show Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, δM s ω k) atTop (𝓝 0) by simpa [div_eq_inv_mul] using hω)
  refine h_add.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [pooledMediatorEstimate_seq_eq_sum_range (fun s ↦ M_seq s ω) k]
  simp_rw [hM _ ω k]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- **Weak (In-Probability) Consistency of Pooled Mediator OLS Estimator**: on a probability space,
under pairwise independent identically distributed integrable mean-zero paired mediator
disturbances, every coordinate of `pooledMediatorEstimate` converges in probability
(`TendstoInMeasure`) to $\alpha_k$. -/
theorem tendstoInMeasure_pooledMediatorEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (M_seq : ℕ → Ω → Bool → Fin K → ℝ) (α : Fin K → ℝ) (δM : ℕ → Ω → Fin K → ℝ)
    (hM : ∀ s ω k, M_seq s ω true k - M_seq s ω false k = α k + δM s ω k)
    (hδ_indep : ∀ k, Pairwise fun a b ↦
      ProbabilityTheory.IndepFun (fun ω ↦ δM a ω k) (fun ω ↦ δM b ω k) P)
    (hδ_ident : ∀ k s, ProbabilityTheory.IdentDistrib (fun ω ↦ δM s ω k) (fun ω ↦ δM 0 ω k) P P)
    (hδ_int : ∀ k, Integrable (fun ω ↦ δM 0 ω k) P)
    (hδ_mean : ∀ k, ∫ ω, δM 0 ω k ∂P = 0) :
    ∀ k : Fin K, TendstoInMeasure P
      (fun N ω ↦ pooledMediatorEstimate (fun s : Fin N ↦ M_seq s ω) k) atTop (fun _ ↦ α k) := by
  have hae := tendsto_ae_pooledMediatorEstimate M_seq α δM hM hδ_indep hδ_ident hδ_int hδ_mean
  intro k
  refine tendstoInMeasure_of_tendsto_ae (fun N ↦ ?_) (by filter_upwards [hae] with ω hω; exact hω k)
  have h_eq : (fun ω ↦ pooledMediatorEstimate (fun s : Fin N ↦ M_seq s ω) k) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ s ∈ Finset.range N, (α k + δM s ω k) := by
    ext ω; rw [pooledMediatorEstimate_seq_eq_sum_range (fun s ↦ M_seq s ω) k]; simp_rw [hM _ ω k]
  rw [h_eq]
  refine (aestronglyMeasurable_finsetSum_local (Finset.range N) _ fun s _ ↦ ?_).const_mul _
  exact aestronglyMeasurable_const.add (hδ_ident k s).aemeasurable_fst.aestronglyMeasurable

end MediatorOlsConsistency

/-! ### 2. Full-Rank Outcome & Joint OLS Consistency -/

section FullRankOlsConsistency

/-- Entrywise integrability of the cluster cross-moment `(pairedClusterDesign (M₀ ω))ᵀ *ᵥ uY₀ ω`
when cluster mediators `M₀` and outcome disturbances `uY₀` are independent and integrable. -/
theorem clusterScore_integrable_of_indep
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    (M₀ : Ω → Bool → Fin K → ℝ) (uY₀ : Ω → Bool → ℝ)
    (h_indep : ProbabilityTheory.IndepFun M₀ uY₀ P)
    (hM_int : ∀ t k, Integrable (fun ω ↦ M₀ ω t k) P)
    (hu_int : ∀ t, Integrable (fun ω ↦ uY₀ ω t) P) :
    ∀ j : Fin (K + 2), Integrable (fun ω ↦ ((pairedClusterDesign (M₀ ω))ᵀ *ᵥ uY₀ ω) j) P := by
  intro j
  have hexp : (fun ω ↦ ((pairedClusterDesign (M₀ ω))ᵀ *ᵥ uY₀ ω) j) =
      fun ω ↦ pairedClusterDesign (M₀ ω) false j * uY₀ ω false +
        pairedClusterDesign (M₀ ω) true j * uY₀ ω true := by
    ext ω; simp [Matrix.mulVec, dotProduct]; ring
  rw [hexp]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i) j
  · simp only [pairedClusterDesign_apply, mkOutcomeParams_zero, one_mul]
    exact (hu_int false).add (hu_int true)
  · simpa [Fin.succ_zero_eq_one, pairedClusterDesign_apply, mkOutcomeParams_one] using hu_int true
  · simp only [pairedClusterDesign_apply, mkOutcomeParams_succ_succ]
    have hint : ∀ t : Bool, Integrable (fun ω ↦ M₀ ω t k * uY₀ ω t) P := fun t ↦
      (h_indep.comp ((measurable_pi_apply k).comp (measurable_pi_apply t))
        (measurable_pi_apply t)).integrable_mul (hM_int t k) (hu_int t)
    exact (hint false).add (hint true)

/-- **Cluster Score Orthogonality from Exogeneity**: if cluster mediators `M₀` and outcome
disturbances `uY₀` are independent (`IndepFun M₀ uY₀ P`), integrable, and mean-zero
(`∀ t, ∫ ω, uY₀ ω t ∂P = 0`), then every coordinate of `(pairedClusterDesign (M₀ ω))ᵀ *ᵥ uY₀ ω`
has expectation zero. -/
theorem clusterScore_integral_eq_zero_of_indep
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    (M₀ : Ω → Bool → Fin K → ℝ) (uY₀ : Ω → Bool → ℝ)
    (h_indep : ProbabilityTheory.IndepFun M₀ uY₀ P)
    (hM_int : ∀ t k, Integrable (fun ω ↦ M₀ ω t k) P)
    (hu_int : ∀ t, Integrable (fun ω ↦ uY₀ ω t) P)
    (hu_mean : ∀ t, ∫ ω, uY₀ ω t ∂P = 0) :
    ∀ j : Fin (K + 2), ∫ ω, ((pairedClusterDesign (M₀ ω))ᵀ *ᵥ uY₀ ω) j ∂P = 0 := by
  intro j
  have hexp : (fun ω ↦ ((pairedClusterDesign (M₀ ω))ᵀ *ᵥ uY₀ ω) j) =
      fun ω ↦ pairedClusterDesign (M₀ ω) false j * uY₀ ω false +
        pairedClusterDesign (M₀ ω) true j * uY₀ ω true := by
    ext ω; simp [Matrix.mulVec, dotProduct]; ring
  rw [hexp]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i) j
  · simp only [pairedClusterDesign_apply, mkOutcomeParams_zero, one_mul]
    rw [integral_add (hu_int false) (hu_int true), hu_mean false, hu_mean true, add_zero]
  · simp only [Fin.succ_zero_eq_one, pairedClusterDesign_apply, mkOutcomeParams_one,
      Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add]
    exact hu_mean true
  · simp only [pairedClusterDesign_apply, mkOutcomeParams_succ_succ]
    have hind : ∀ t : Bool,
        ProbabilityTheory.IndepFun (fun ω ↦ M₀ ω t k) (fun ω ↦ uY₀ ω t) P := fun t ↦
      h_indep.comp ((measurable_pi_apply k).comp (measurable_pi_apply t)) (measurable_pi_apply t)
    have hint : ∀ t : Bool, Integrable (fun ω ↦ M₀ ω t k * uY₀ ω t) P := fun t ↦
      (hind t).integrable_mul (hM_int t k) (hu_int t)
    have hmean : ∀ t : Bool, ∫ ω, M₀ ω t k * uY₀ ω t ∂P = 0 := fun t ↦ by
      have hmul := (hind t).integral_mul_eq_mul_integral
        (hM_int t k).aestronglyMeasurable (hu_int t).aestronglyMeasurable
      change ∫ ω, M₀ ω t k * uY₀ ω t ∂P = (∫ ω, M₀ ω t k ∂P) * ∫ ω, uY₀ ω t ∂P at hmul
      rw [hmul, hu_mean t, mul_zero]
    rw [integral_add (hint false) (hint true), hmean false, hmean true, add_zero]

/-- **Strong Consistency of Full-Rank Pooled Outcome OLS**: under the linear structural outcome
model $Y_{s,t} = \tau_0 + \tau \mathbf{1}_t + \sum_k \beta_k M_{s,t,k} + u^{(Y)}_{s,t}$, nonsingular
population cluster Gram matrix, and pairwise independent identically distributed integrable
mean-zero cluster cross-moments, `pooledOutcomeOlsEstimate` converges almost surely to
`mkOutcomeParams τ₀ τ β`. -/
theorem tendsto_ae_pooledOutcomeOlsEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    (M_seq : ℕ → Ω → Bool → Fin K → ℝ) (uY : ℕ → Ω → Bool → ℝ)
    (τ₀ τ : ℝ) (β : Fin K → ℝ) (Y_seq : ℕ → Ω → Bool → ℝ)
    (hY : ∀ s ω t,
      Y_seq s ω t = τ₀ + (if t then τ else 0) + (∑ k : Fin K, β k * M_seq s ω t k) + uY s ω t)
    (hG_indep : ∀ j l, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq a ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq b ω)) j l) P)
    (hG_ident : ∀ j l s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq s ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l) P P)
    (hG_int : ∀ j l,
      Integrable (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l) P)
    (hQ : IsUnit (Matrix.of fun j l : Fin (K + 2) ↦
      ∫ ω, ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l ∂P).det)
    (hXu_indep : ∀ j, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ((pairedClusterDesign (M_seq a ω))ᵀ *ᵥ uY a ω) j)
      (fun ω ↦ ((pairedClusterDesign (M_seq b ω))ᵀ *ᵥ uY b ω) j) P)
    (hXu_ident : ∀ j s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ((pairedClusterDesign (M_seq s ω))ᵀ *ᵥ uY s ω) j)
      (fun ω ↦ ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P P)
    (hXu_int : ∀ j, Integrable (fun ω ↦ ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P)
    (hXu_mean : ∀ j, ∫ ω, ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j ∂P = 0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N ↦
        pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω))
        atTop (𝓝 (mkOutcomeParams τ₀ τ β)) ∧
      Tendsto (fun N ↦ outcomeDirectEffect
        (pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω)))
        atTop (𝓝 τ) ∧
      ∀ k : Fin K, Tendsto (fun N ↦ outcomeMediatorSlope
        (pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω)) k)
        atTop (𝓝 (β k)) := by
  have hy_vec : ∀ s ω, Y_seq s ω = pairedClusterDesign (M_seq s ω) *ᵥ mkOutcomeParams τ₀ τ β +
      uY s ω := fun s ω ↦ funext fun t ↦ by
    rw [Pi.add_apply, pairedClusterDesign_mulVec_mkOutcomeParams, hY s ω t]
  have hae := ProbabilityTheory.tendsto_ae_pooledOlsEstimate
    (fun s ω ↦ pairedClusterDesign (M_seq s ω)) uY (mkOutcomeParams τ₀ τ β) Y_seq hy_vec
    hG_indep hG_ident hG_int hQ hXu_indep hXu_ident hXu_int hXu_mean
  filter_upwards [hae] with ω hω
  have hcoord : ∀ j : Fin (K + 2), Tendsto (fun N ↦
      pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω) j)
      atTop (𝓝 (mkOutcomeParams τ₀ τ β j)) := fun j ↦ by
    refine (hω j).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have heq := pooledOutcomeOlsEstimate_eq_pooledOlsEstimate hN
      (fun s ↦ M_seq s ω) (fun s ↦ Y_seq s ω)
    exact congrFun heq.symm j
  refine ⟨tendsto_pi_nhds.2 hcoord, ?_, fun k ↦ ?_⟩
  · simpa [outcomeDirectEffect_def, mkOutcomeParams_one] using hcoord 1
  · simpa [outcomeMediatorSlope_apply, mkOutcomeParams_succ_succ] using hcoord k.succ.succ

private lemma aestronglyMeasurable_pooledOutcomeOlsEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {K : ℕ}
    (M_seq : ℕ → Ω → Bool → Fin K → ℝ) (Y_seq : ℕ → Ω → Bool → ℝ)
    (hM_meas : ∀ s t k, AEMeasurable (fun ω ↦ M_seq s ω t k) P)
    (hY_meas : ∀ s t, AEMeasurable (fun ω ↦ Y_seq s ω t) P) (N : ℕ) (j : Fin (K + 2)) :
    AEStronglyMeasurable (fun ω ↦
      pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω) j) P := by
  by_cases hN : 0 < N
  · have hX_meas : ∀ s t (l : Fin (K + 2)),
        AEMeasurable (fun ω ↦ pairedClusterDesign (M_seq s ω) t l) P := fun s t l ↦ by
      refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i) l
      · simp
      · simp [Fin.succ_zero_eq_one]
      · simpa using hM_meas s t k
    have heq : (fun ω ↦
          pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω) j) =
        fun ω ↦ ProbabilityTheory.pooledOlsEstimate
          (fun s ↦ pairedClusterDesign (M_seq s ω)) (fun s ↦ Y_seq s ω) N j := funext fun ω ↦ by
      have h := pooledOutcomeOlsEstimate_eq_pooledOlsEstimate hN
        (fun s ↦ M_seq s ω) (fun s ↦ Y_seq s ω)
      exact congrFun h j
    rw [heq]
    exact ProbabilityTheory.aestronglyMeasurable_pooledOlsEstimate
      (fun s ω ↦ pairedClusterDesign (M_seq s ω)) Y_seq hX_meas hY_meas N j
  · obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hN
    have hconst : (fun ω ↦
        pooledOutcomeOlsEstimate (fun s : Fin 0 ↦ M_seq s ω) (fun s : Fin 0 ↦ Y_seq s ω) j) =
        fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
      rw [pooledOutcomeOlsEstimate_def, ProbabilityTheory.multipleOlsEstimate_apply]
      have hvec0 : (pooledOutcomeDesign fun s : Fin 0 ↦ M_seq s ω)ᵀ *ᵥ
          pooledOutcomeResponse (fun s : Fin 0 ↦ Y_seq s ω) = 0 := by
        ext l; simp [Matrix.mulVec, dotProduct]
      rw [hvec0, Matrix.mulVec_zero, Pi.zero_apply]
    rw [hconst]; exact aestronglyMeasurable_const

/-- **Weak (In-Probability) Consistency of Full-Rank Pooled Outcome OLS**: under entrywise
`AEMeasurable` cluster mediators and disturbances satisfying the nonsingular cluster Gram and
orthogonality conditions, every coordinate of `pooledOutcomeOlsEstimate` (including
`outcomeDirectEffect` and `outcomeMediatorSlope`) converges in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_pooledOutcomeOlsEstimate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (M_seq : ℕ → Ω → Bool → Fin K → ℝ) (uY : ℕ → Ω → Bool → ℝ)
    (τ₀ τ : ℝ) (β : Fin K → ℝ) (Y_seq : ℕ → Ω → Bool → ℝ)
    (hY : ∀ s ω t,
      Y_seq s ω t = τ₀ + (if t then τ else 0) + (∑ k : Fin K, β k * M_seq s ω t k) + uY s ω t)
    (hG_indep : ∀ j l, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq a ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq b ω)) j l) P)
    (hG_ident : ∀ j l s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq s ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l) P P)
    (hG_int : ∀ j l,
      Integrable (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l) P)
    (hQ : IsUnit (Matrix.of fun j l : Fin (K + 2) ↦
      ∫ ω, ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l ∂P).det)
    (hXu_indep : ∀ j, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ((pairedClusterDesign (M_seq a ω))ᵀ *ᵥ uY a ω) j)
      (fun ω ↦ ((pairedClusterDesign (M_seq b ω))ᵀ *ᵥ uY b ω) j) P)
    (hXu_ident : ∀ j s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ((pairedClusterDesign (M_seq s ω))ᵀ *ᵥ uY s ω) j)
      (fun ω ↦ ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P P)
    (hXu_int : ∀ j, Integrable (fun ω ↦ ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P)
    (hXu_mean : ∀ j, ∫ ω, ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j ∂P = 0)
    (hM_meas : ∀ s t k, AEMeasurable (fun ω ↦ M_seq s ω t k) P)
    (hu_meas : ∀ s t, AEMeasurable (fun ω ↦ uY s ω t) P) :
    (∀ j : Fin (K + 2), TendstoInMeasure P
      (fun N ω ↦
        pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω) j)
      atTop (fun _ ↦ mkOutcomeParams τ₀ τ β j)) ∧
    TendstoInMeasure P
      (fun N ω ↦ outcomeDirectEffect
        (pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω)))
      atTop (fun _ ↦ τ) ∧
    ∀ k : Fin K, TendstoInMeasure P
      (fun N ω ↦ outcomeMediatorSlope
        (pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω)) k)
      atTop (fun _ ↦ β k) := by
  have hY_meas : ∀ s t, AEMeasurable (fun ω ↦ Y_seq s ω t) P := fun s t ↦ by
    have hsum : AEMeasurable (fun ω ↦ ∑ k : Fin K, β k * M_seq s ω t k) P :=
      (aestronglyMeasurable_finsetSum_local Finset.univ _ fun k _ ↦
        (hM_meas s t k).aestronglyMeasurable.const_mul (β k)).aemeasurable
    have heq : (fun ω ↦ Y_seq s ω t) =
        fun ω ↦ (τ₀ + (if t then τ else 0)) + (∑ k : Fin K, β k * M_seq s ω t k) + uY s ω t :=
      funext fun ω ↦ by rw [hY s ω t, add_assoc]
    rw [heq]; exact (aemeasurable_const.add hsum).add (hu_meas s t)
  have hae := tendsto_ae_pooledOutcomeOlsEstimate M_seq uY τ₀ τ β Y_seq hY
    hG_indep hG_ident hG_int hQ hXu_indep hXu_ident hXu_int hXu_mean
  have hcoord : ∀ j : Fin (K + 2), TendstoInMeasure P
      (fun N ω ↦
        pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω) j)
      atTop (fun _ ↦ mkOutcomeParams τ₀ τ β j) := fun j ↦
    tendstoInMeasure_of_tendsto_ae
      (fun N ↦ aestronglyMeasurable_pooledOutcomeOlsEstimate M_seq Y_seq hM_meas hY_meas N j)
      (by filter_upwards [hae] with ω hω; exact tendsto_pi_nhds.1 hω.1 j)
  refine ⟨hcoord, ?_, fun k ↦ ?_⟩
  · simpa [outcomeDirectEffect_def, mkOutcomeParams_one] using hcoord 1
  · simpa [outcomeMediatorSlope_apply, mkOutcomeParams_succ_succ] using hcoord k.succ.succ

/-- **Theorem (Full-Rank Consistency of Joint OLS Causal Mediation Estimators, Appendix E.1)**:
on general $K$-mediator designs with nonsingular population cluster Gram matrix, $(\hat{\tau}_N,
\hat{\bm{\beta}}_N, \hat{\bm{\alpha}}_N)$ and the plug-in total indirect effect
$\sum_{k=1}^K \hat{\alpha}_{N,k} \hat{\beta}_{N,k}$ converge in probability (`TendstoInMeasure`) to
$(\tau, \bm{\beta}, \bm{\alpha})$ and $\sum_{k=1}^K \alpha_k \beta_k$. -/
theorem consistency_of_ols_estimators_fullRank
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (M_seq : ℕ → Ω → Bool → Fin K → ℝ) (δM : ℕ → Ω → Fin K → ℝ) (uY : ℕ → Ω → Bool → ℝ)
    (α : Fin K → ℝ) (τ₀ τ : ℝ) (β : Fin K → ℝ) (Y_seq : ℕ → Ω → Bool → ℝ)
    (hM : ∀ s ω k, M_seq s ω true k - M_seq s ω false k = α k + δM s ω k)
    (hY : ∀ s ω t,
      Y_seq s ω t = τ₀ + (if t then τ else 0) + (∑ k : Fin K, β k * M_seq s ω t k) + uY s ω t)
    (hδ_indep : ∀ k, Pairwise fun a b ↦
      ProbabilityTheory.IndepFun (fun ω ↦ δM a ω k) (fun ω ↦ δM b ω k) P)
    (hδ_ident : ∀ k s, ProbabilityTheory.IdentDistrib (fun ω ↦ δM s ω k) (fun ω ↦ δM 0 ω k) P P)
    (hδ_int : ∀ k, Integrable (fun ω ↦ δM 0 ω k) P)
    (hδ_mean : ∀ k, ∫ ω, δM 0 ω k ∂P = 0)
    (hG_indep : ∀ j l, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq a ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq b ω)) j l) P)
    (hG_ident : ∀ j l s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq s ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l) P P)
    (hG_int : ∀ j l,
      Integrable (fun ω ↦ ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l) P)
    (hQ : IsUnit (Matrix.of fun j l : Fin (K + 2) ↦
      ∫ ω, ProbabilityTheory.gramMatrix (pairedClusterDesign (M_seq 0 ω)) j l ∂P).det)
    (hXu_indep : ∀ j, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ((pairedClusterDesign (M_seq a ω))ᵀ *ᵥ uY a ω) j)
      (fun ω ↦ ((pairedClusterDesign (M_seq b ω))ᵀ *ᵥ uY b ω) j) P)
    (hXu_ident : ∀ j s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ((pairedClusterDesign (M_seq s ω))ᵀ *ᵥ uY s ω) j)
      (fun ω ↦ ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P P)
    (hXu_int : ∀ j, Integrable (fun ω ↦ ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P)
    (hXu_mean : ∀ j, ∫ ω, ((pairedClusterDesign (M_seq 0 ω))ᵀ *ᵥ uY 0 ω) j ∂P = 0)
    (hM_meas : ∀ s t k, AEMeasurable (fun ω ↦ M_seq s ω t k) P)
    (hu_meas : ∀ s t, AEMeasurable (fun ω ↦ uY s ω t) P) :
    TendstoInMeasure P
      (fun N ω ↦ outcomeDirectEffect
        (pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω)))
      atTop (fun _ ↦ τ) ∧
    (∀ k : Fin K, TendstoInMeasure P
      (fun N ω ↦ outcomeMediatorSlope
        (pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω)) k)
      atTop (fun _ ↦ β k)) ∧
    (∀ k : Fin K, TendstoInMeasure P
      (fun N ω ↦ pooledMediatorEstimate (fun s : Fin N ↦ M_seq s ω) k) atTop (fun _ ↦ α k)) ∧
    TendstoInMeasure P
      (fun N ω ↦ ∑ k : Fin K, pooledMediatorEstimate (fun s : Fin N ↦ M_seq s ω) k *
        outcomeMediatorSlope
          (pooledOutcomeOlsEstimate (fun s : Fin N ↦ M_seq s ω) (fun s : Fin N ↦ Y_seq s ω)) k)
      atTop (fun _ ↦ ∑ k : Fin K, α k * β k) := by
  have hα := tendstoInMeasure_pooledMediatorEstimate M_seq α δM hM hδ_indep hδ_ident hδ_int hδ_mean
  obtain ⟨_, hτ, hβ⟩ := tendstoInMeasure_pooledOutcomeOlsEstimate M_seq uY τ₀ τ β Y_seq hY
    hG_indep hG_ident hG_int hQ hXu_indep hXu_ident hXu_int hXu_mean hM_meas hu_meas
  exact ⟨hτ, hβ, hα, tendstoInMeasure_finsetSum_const Finset.univ fun k _ ↦
    tendstoInMeasure_mul_const (hα k) (hβ k)⟩

end FullRankOlsConsistency

/-! ### 3. Pure-State Rank-Deficient Consistency, Counterexample & Bootstrap Invariance -/

section PureStateOlsConsistency

/-- Two-row $2 \times 4$ reduced cluster design matrix for paired pure quantum states
$(\psi_{s,\mathrm{false}}, \psi_{s,\mathrm{true}})$ on $(1, t, S_A, \gamma_A)$. -/
noncomputable def pairedPureStateReducedCluster {n : ℕ}
    (ψ_s : Bool → QuantumInformation.QubitSpace n) : Matrix Bool (Fin 4) ℝ :=
  pureStateReducedDesign (fun t : Bool ↦ if t then 1 else 0) ψ_s

lemma pairedPureStateReducedCluster_def {n : ℕ} (ψ_s : Bool → QuantumInformation.QubitSpace n) :
    pairedPureStateReducedCluster ψ_s =
      pureStateReducedDesign (fun t : Bool ↦ if t then 1 else 0) ψ_s := by rfl

@[simp, grind =]
lemma pairedPureStateReducedCluster_apply {n : ℕ}
    (ψ_s : Bool → QuantumInformation.QubitSpace n) (t : Bool) (k : Fin 4) :
    pairedPureStateReducedCluster ψ_s t k =
      (![1, if t then 1 else 0, entanglementEntropy (ψ_s t),
        subsystemPurity (ψ_s t)] : Fin 4 → ℝ) k := by
  rw [pairedPureStateReducedCluster_def, pureStateReducedDesign_apply]

private lemma pairedClusterDesign_mediatorVector_eq_pureStateOutcomeDesign {n : ℕ}
    (ψ_s : Bool → QuantumInformation.QubitSpace n) :
    pairedClusterDesign (fun t ↦ mediatorVector (ψ_s t)) =
      pureStateOutcomeDesign (fun t : Bool ↦ if t then 1 else 0) ψ_s := by
  ext t j
  rw [pairedClusterDesign_apply, pureStateOutcomeDesign_apply]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i) j
  · simp
  · simp [Fin.succ_zero_eq_one]
  · rw [mkOutcomeParams_succ_succ]
    fin_cases k <;> simp

/-- For normalized pure quantum states $\psi_{s,t}$, the 6-column paired cluster design factors
through `pairedPureStateReducedCluster ψ_s` and `pureStateReparamMatrix`. -/
theorem pairedClusterDesign_mediatorVector_eq_mul_reparam {n : ℕ}
    {ψ_s : Bool → QuantumInformation.QubitSpace n}
    (hψ : ∀ t : Bool, QuantumInformation.IsNormalizedState (ψ_s t)) :
    pairedClusterDesign (fun t ↦ mediatorVector (ψ_s t)) =
      pairedPureStateReducedCluster ψ_s * pureStateReparamMatrix := by
  rw [pairedClusterDesign_mediatorVector_eq_pureStateOutcomeDesign,
    pureStateOutcomeDesign_eq_mul_reparam _ hψ, ← pairedPureStateReducedCluster_def]

/-- Identification of `pooledOutcomeDesign` on pure-state `mediatorVector` arrays with
`pureStateOutcomeDesign` over `Fin N × Bool`. -/
theorem pooledOutcomeDesign_mediatorVector_eq_pureStateOutcomeDesign {N n : ℕ}
    (ψ : Fin N → Bool → QuantumInformation.QubitSpace n) :
    pooledOutcomeDesign (fun s t ↦ mediatorVector (ψ s t)) =
      pureStateOutcomeDesign (fun p : Fin N × Bool ↦ if p.2 then 1 else 0)
        (fun p ↦ ψ p.1 p.2) := by
  ext p j
  rw [pooledOutcomeDesign_apply, pairedClusterDesign_mediatorVector_eq_pureStateOutcomeDesign,
    pureStateOutcomeDesign_apply, pureStateOutcomeDesign_apply]

/-- **Counterexample to Individual-$\beta$ Consistency on Pure-State Quantum Mediators**: on any
probability space, for any sequence of normalized pure-state clusters `ψ_seq`, any outcomes
`Y_seq`, any slope vector `β : Fin 4 → ℝ`, and any sequence `θ_hat` of global OLS minimizers on the
6-column pure-state design, there exists a sequence `θ_tilde` of global OLS minimizers preserving
every finite-sample direct effect and total indirect effect while failing to converge in probability
to $\beta_3$ at mediator index $3$ ($I(A{:}B)$). -/
theorem exists_pureState_olsMinimizer_not_consistent_beta
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (ψ_seq : ℕ → Ω → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ s ω t, QuantumInformation.IsNormalizedState (ψ_seq s ω t))
    (Y_seq : ℕ → Ω → Bool → ℝ) (β : Fin 4 → ℝ) (θ_hat : ℕ → Ω → Fin 6 → ℝ)
    (hmin : ∀ N ω, IsMinOn (ProbabilityTheory.olsObjective
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)))
      (pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s ω))) Set.univ (θ_hat N ω)) :
    ∃ θ_tilde : ℕ → Ω → Fin 6 → ℝ,
      (∀ N ω, IsMinOn (ProbabilityTheory.olsObjective
        (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)))
        (pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s ω))) Set.univ (θ_tilde N ω)) ∧
      (∀ N ω, outcomeDirectEffect (θ_tilde N ω) = outcomeDirectEffect (θ_hat N ω)) ∧
      (∀ N ω, (∑ k : Fin 4,
          pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k *
            outcomeMediatorSlope (θ_tilde N ω) k) =
        ∑ k : Fin 4,
          pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k *
            outcomeMediatorSlope (θ_hat N ω) k) ∧
      ¬ TendstoInMeasure P (fun N ω ↦ outcomeMediatorSlope (θ_tilde N ω) 3)
        atTop (fun _ ↦ β 3) := by
  by_cases hconv :
      TendstoInMeasure P (fun N ω ↦ outcomeMediatorSlope (θ_hat N ω) 3) atTop (fun _ ↦ β 3)
  · refine ⟨fun N ω ↦ θ_hat N ω + pureStateKernelVec 1 0, fun N ω ↦ ?_, fun N ω ↦ ?_,
        fun N ω ↦ ?_, ?_⟩
    · have hmin' := hmin N ω
      rw [pooledOutcomeDesign_mediatorVector_eq_pureStateOutcomeDesign] at hmin' ⊢
      exact (pureState_individual_beta_nonidentifiable (fun p : Fin N × Bool ↦ hψ p.1 ω p.2) hmin'
        (α := fun _ ↦ 0) (by norm_num) (by norm_num) 1 0).1
    · simp [outcomeDirectEffect_def]
    · obtain ⟨hMut, hLin⟩ := pooledMediatorEstimate_pureState_relations
        (fun s : Fin N ↦ fun t ↦ ψ_seq s ω t) (fun s t ↦ hψ s ω t)
      have hmin' := hmin N ω
      rw [pooledOutcomeDesign_mediatorVector_eq_pureStateOutcomeDesign] at hmin'
      simpa only [outcomeMediatorSlope_apply] using
        (pureState_individual_beta_nonidentifiable
          (fun p : Fin N × Bool ↦ hψ p.1 ω p.2) hmin' hMut hLin 1 0).2.2.1
    · intro hshift
      have ht₁ := (tendstoInMeasure_iff_dist.1 hconv) (1 / 2) (by norm_num)
      have ht₂ := (tendstoInMeasure_iff_dist.1 hshift) (1 / 2) (by norm_num)
      have hsum : Tendsto (fun N : ℕ ↦
          P {ω | (1 / 2 : ℝ) ≤ dist (outcomeMediatorSlope (θ_hat N ω) 3) (β 3)} +
            P {ω | (1 / 2 : ℝ) ≤
              dist (outcomeMediatorSlope (θ_hat N ω + pureStateKernelVec 1 0) 3) (β 3)})
          atTop (𝓝 0) := by simpa using ht₁.add ht₂
      have hle_one : ∀ N : ℕ, (1 : ℝ≥0∞) ≤
          P {ω | (1 / 2 : ℝ) ≤ dist (outcomeMediatorSlope (θ_hat N ω) 3) (β 3)} +
            P {ω | (1 / 2 : ℝ) ≤
              dist (outcomeMediatorSlope (θ_hat N ω + pureStateKernelVec 1 0) 3) (β 3)} := by
        intro N
        have huniv : (Set.univ : Set Ω) ⊆
            {ω | (1 / 2 : ℝ) ≤ dist (outcomeMediatorSlope (θ_hat N ω) 3) (β 3)} ∪
              {ω | (1 / 2 : ℝ) ≤
                dist (outcomeMediatorSlope (θ_hat N ω + pureStateKernelVec 1 0) 3) (β 3)} := by
          intro ω _; by_contra hnot
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.dist_eq,
            outcomeMediatorSlope_apply, Pi.add_apply,
            show ((3 : Fin 4).succ.succ : Fin 6) = 5 from rfl,
            pureStateKernelVec_apply, Matrix.cons_val] at hnot
          obtain ⟨hd₁, hd₂⟩ := hnot
          rw [abs_lt] at hd₁ hd₂; linarith
        exact measure_univ.symm.le.trans ((measure_mono huniv).trans (measure_union_le _ _))
      exact absurd (ge_of_tendsto' hsum hle_one) (by norm_num)
  · exact ⟨θ_hat, hmin, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hconv⟩

private lemma reparam_dot_w1 (v : Fin 6 → ℝ) :
    (pureStateReparamMatrixᵀ *ᵥ (![0, 1, 0, 0] : Fin 4 → ℝ)) ⬝ᵥ v = v 1 := by
  have hw : pureStateReparamMatrixᵀ *ᵥ (![0, 1, 0, 0] : Fin 4 → ℝ) = ![0, 1, 0, 0, 0, 0] := by
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hw]; simp [dotProduct, Fin.sum_univ_six]

private lemma reparam_dot_w2 (v : Fin 6 → ℝ) :
    (pureStateReparamMatrixᵀ *ᵥ (![0, 0, 1, 0] : Fin 4 → ℝ)) ⬝ᵥ v = v 2 + 2 * v 5 := by
  have hw : pureStateReparamMatrixᵀ *ᵥ (![0, 0, 1, 0] : Fin 4 → ℝ) = ![0, 0, 1, 0, 0, 2] := by
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hw]; simp [dotProduct, Fin.sum_univ_six]

private lemma reparam_dot_w3 (v : Fin 6 → ℝ) :
    (pureStateReparamMatrixᵀ *ᵥ (![0, 0, 0, 1] : Fin 4 → ℝ)) ⬝ᵥ v = v 3 - v 4 := by
  have hw : pureStateReparamMatrixᵀ *ᵥ (![0, 0, 0, 1] : Fin 4 → ℝ) = ![0, 0, 0, 1, -1, 0] := by
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [hw]; simp [dotProduct, Fin.sum_univ_six, ← sub_eq_add_neg]

private lemma pureState_sampleNIE_eq {n N : ℕ} (ψ : Fin N → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ s t, QuantumInformation.IsNormalizedState (ψ s t)) (θ : Fin 6 → ℝ) :
    (∑ k : Fin 4, pooledMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) k *
      outcomeMediatorSlope θ k) =
    pooledMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) 0 * (θ 2 + 2 * θ 5) +
      pooledMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) 1 * (θ 3 - θ 4) := by
  obtain ⟨hMut, hLin⟩ := pooledMediatorEstimate_pureState_relations ψ hψ
  rw [pureState_indirectEffect_reparameterization _ _ hMut hLin]
  simp only [outcomeMediatorSlope_apply, show ((0 : Fin 4).succ.succ : Fin 6) = 2 from rfl,
    show ((1 : Fin 4).succ.succ : Fin 6) = 3 from rfl,
    show ((2 : Fin 4).succ.succ : Fin 6) = 4 from rfl,
    show ((3 : Fin 4).succ.succ : Fin 6) = 5 from rfl]

private lemma pureState_alpha_relations_of_mean_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (ψ_seq : ℕ → Ω → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ s ω t, QuantumInformation.IsNormalizedState (ψ_seq s ω t))
    (α : Fin 4 → ℝ) (δM : ℕ → Ω → Fin 4 → ℝ)
    (hM : ∀ s ω k,
      mediatorVector (ψ_seq s ω true) k - mediatorVector (ψ_seq s ω false) k = α k + δM s ω k)
    (hδ_int : ∀ k, Integrable (fun ω ↦ δM 0 ω k) P)
    (hδ_mean : ∀ k, ∫ ω, δM 0 ω k ∂P = 0) :
    α 3 = 2 * α 0 ∧ α 2 = -α 1 := by
  have hint_const : ∀ c : ℝ, Integrable (fun _ : Ω ↦ c) P := fun c ↦ integrable_const c
  have h_int_val : ∀ k : Fin 4, ∫ ω, (α k + δM 0 ω k) ∂P = α k := fun k ↦ by
    rw [integral_add (hint_const (α k)) (hδ_int k), integral_const, probReal_univ, one_smul,
      hδ_mean k, add_zero]
  have h_mut_pt : (fun ω ↦ α 3 + δM 0 ω 3) = fun ω ↦ 2 * (α 0 + δM 0 ω 0) := by
    ext ω
    rw [← hM 0 ω 3, ← hM 0 ω 0]
    simp only [mediatorVector_three, mediatorVector_zero,
      bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ 0 ω true),
      bipartiteMutualInfo_eq_two_mul_entanglementEntropy (hψ 0 ω false)]
    ring
  have h_lin_pt : (fun ω ↦ α 2 + δM 0 ω 2) = fun ω ↦ -(α 1 + δM 0 ω 1) := by
    ext ω
    rw [← hM 0 ω 2, ← hM 0 ω 1]
    simp only [mediatorVector_two, mediatorVector_one,
      subsystemLinearEntropy_eq_one_sub_subsystemPurity]
    ring
  refine ⟨?_, ?_⟩
  · have h3 := h_int_val 3
    rw [h_mut_pt, integral_const_mul, h_int_val 0] at h3
    exact h3.symm
  · have h2 := h_int_val 2
    rw [h_lin_pt, integral_neg, h_int_val 1] at h2
    exact h2.symm

/-- **Repaired Strong Consistency of Pure-State OLS Estimators and Causal Effects**: on normalized
pure quantum states under paired structural mediator disturbances `δM` (pairwise independent,
identically distributed, integrable, mean-zero), nonsingular 4-column reduced population Gram matrix
on $(1, t, S_A, \gamma_A)$, and exogenous cluster outcome disturbances `uY`, the mediator OLS
estimator $\hat{\bm{\alpha}}_N \to \bm{\alpha}$ and — for *every* 6-column normal-equation solution
sequence `θ_hat` — the direct effect $\tilde{\tau}_N \to \tau$, composite slopes
$(\tilde{\beta}_{N,0} + 2 \tilde{\beta}_{N,3}, \tilde{\beta}_{N,1} - \tilde{\beta}_{N,2}) \to
(\beta_0 + 2 \beta_3, \beta_1 - \beta_2)$, and total indirect effect
$\sum_{k=0}^3 \hat{\alpha}_{N,k} \tilde{\beta}_{N,k} \to \sum_{k=0}^3 \alpha_k \beta_k$ all converge
almost surely as $N \to \infty$. -/
theorem tendsto_ae_pureState_ols_effects
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (ψ_seq : ℕ → Ω → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ s ω t, QuantumInformation.IsNormalizedState (ψ_seq s ω t))
    (α : Fin 4 → ℝ) (δM : ℕ → Ω → Fin 4 → ℝ)
    (hM : ∀ s ω k,
      mediatorVector (ψ_seq s ω true) k - mediatorVector (ψ_seq s ω false) k = α k + δM s ω k)
    (hδ_indep : ∀ k, Pairwise fun a b ↦
      ProbabilityTheory.IndepFun (fun ω ↦ δM a ω k) (fun ω ↦ δM b ω k) P)
    (hδ_ident : ∀ k s, ProbabilityTheory.IdentDistrib (fun ω ↦ δM s ω k) (fun ω ↦ δM 0 ω k) P P)
    (hδ_int : ∀ k, Integrable (fun ω ↦ δM 0 ω k) P)
    (hδ_mean : ∀ k, ∫ ω, δM 0 ω k ∂P = 0)
    (uY : ℕ → Ω → Bool → ℝ) (τ₀ τ : ℝ) (β : Fin 4 → ℝ) (Y_seq : ℕ → Ω → Bool → ℝ)
    (hY : ∀ s ω t, Y_seq s ω t = τ₀ + (if t then τ else 0) +
      (∑ k : Fin 4, β k * mediatorVector (ψ_seq s ω t) k) + uY s ω t)
    (hG_indep : ∀ j l, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq a ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq b ω)) j l) P)
    (hG_ident : ∀ j l s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq s ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq 0 ω)) j l) P P)
    (hG_int : ∀ j l, Integrable
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq 0 ω)) j l) P)
    (hQ₀ : IsUnit (Matrix.of fun j l : Fin 4 ↦
      ∫ ω, ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq 0 ω)) j l ∂P).det)
    (hZu_indep : ∀ j, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq a ω))ᵀ *ᵥ uY a ω) j)
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq b ω))ᵀ *ᵥ uY b ω) j) P)
    (hZu_ident : ∀ j s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq s ω))ᵀ *ᵥ uY s ω) j)
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P P)
    (hZu_int : ∀ j,
      Integrable (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P)
    (hZu_mean : ∀ j, ∫ ω, ((pairedPureStateReducedCluster (ψ_seq 0 ω))ᵀ *ᵥ uY 0 ω) j ∂P = 0)
    (θ_hat : ℕ → Ω → Fin 6 → ℝ)
    (h_norm : ∀ N ω, ProbabilityTheory.gramMatrix
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t))) *ᵥ θ_hat N ω =
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)))ᵀ *ᵥ
        pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s ω)) :
    ∀ᵐ ω ∂P,
      (∀ k : Fin 4, Tendsto (fun N ↦
        pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k)
        atTop (𝓝 (α k))) ∧
      Tendsto (fun N ↦ outcomeDirectEffect (θ_hat N ω)) atTop (𝓝 τ) ∧
      Tendsto (fun N ↦ θ_hat N ω 2 + 2 * θ_hat N ω 5) atTop (𝓝 (β 0 + 2 * β 3)) ∧
      Tendsto (fun N ↦ θ_hat N ω 3 - θ_hat N ω 4) atTop (𝓝 (β 1 - β 2)) ∧
      Tendsto (fun N ↦ ∑ k : Fin 4,
        pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k *
          outcomeMediatorSlope (θ_hat N ω) k) atTop (𝓝 (∑ k : Fin 4, α k * β k)) := by
  obtain ⟨hα_mut, hα_lin⟩ :=
    pureState_alpha_relations_of_mean_zero ψ_seq hψ α δM hM hδ_int hδ_mean
  have hα_ae := tendsto_ae_pooledMediatorEstimate
    (fun s ω t ↦ mediatorVector (ψ_seq s ω t)) α δM hM hδ_indep hδ_ident hδ_int hδ_mean
  let Z : ℕ → Ω → Matrix Bool (Fin 4) ℝ := fun s ω ↦ pairedPureStateReducedCluster (ψ_seq s ω)
  let X : ℕ → Ω → Matrix Bool (Fin 6) ℝ :=
    fun s ω ↦ pairedClusterDesign (fun t ↦ mediatorVector (ψ_seq s ω t))
  have hX : ∀ s ω, X s ω = Z s ω * pureStateReparamMatrix :=
    fun s ω ↦ pairedClusterDesign_mediatorVector_eq_mul_reparam (hψ s ω)
  let θ₀ : Fin 6 → ℝ := mkOutcomeParams τ₀ τ β
  have hy_vec : ∀ s ω, Y_seq s ω = X s ω *ᵥ θ₀ + uY s ω := fun s ω ↦ funext fun t ↦ by
    rw [Pi.add_apply, pairedClusterDesign_mulVec_mkOutcomeParams, hY s ω t]
  have h_norm_stack : ∀ N ω,
      ProbabilityTheory.gramMatrix (ProbabilityTheory.stackedDesignMatrix (X · ω) N) *ᵥ
        θ_hat N ω =
      (ProbabilityTheory.stackedDesignMatrix (X · ω) N)ᵀ *ᵥ
        ProbabilityTheory.stackedResponseVec (Y_seq · ω) N := fun N ω ↦ by
    have hd := pooledOutcomeDesign_eq_stackedDesignMatrix (N := N)
      (fun s t ↦ mediatorVector (ψ_seq s ω t))
    have hr := pooledOutcomeResponse_eq_stackedResponseVec (N := N) (fun s ↦ Y_seq s ω)
    dsimp only [X]
    rw [← hd, ← hr]
    exact h_norm N ω
  have hlin := fun w ↦ ProbabilityTheory.tendsto_ae_linear_functional_of_reparam Z
    pureStateReparamMatrix pureStateReparamRightInv pureStateReparamMatrix_mul_rightInv X hX uY θ₀
    Y_seq hy_vec hG_indep hG_ident hG_int hQ₀ hZu_indep hZu_ident hZu_int hZu_mean θ_hat
    h_norm_stack w
  have hc₀1 : θ₀ 2 + 2 * θ₀ 5 = β 0 + 2 * β 3 := by
    dsimp only [θ₀]
    rw [show (2 : Fin 6) = (0 : Fin 4).succ.succ from rfl,
      show (5 : Fin 6) = (3 : Fin 4).succ.succ from rfl,
      mkOutcomeParams_succ_succ, mkOutcomeParams_succ_succ]
  have hc₀2 : θ₀ 3 - θ₀ 4 = β 1 - β 2 := by
    dsimp only [θ₀]
    rw [show (3 : Fin 6) = (1 : Fin 4).succ.succ from rfl,
      show (4 : Fin 6) = (2 : Fin 4).succ.succ from rfl,
      mkOutcomeParams_succ_succ, mkOutcomeParams_succ_succ]
  filter_upwards [hlin ![0, 1, 0, 0], hlin ![0, 0, 1, 0], hlin ![0, 0, 0, 1], hα_ae]
    with ω h1 h2 h3 hαω
  have hτ_c : Tendsto (fun N ↦ outcomeDirectEffect (θ_hat N ω)) atTop (𝓝 τ) := by
    simpa only [reparam_dot_w1, outcomeDirectEffect_def, θ₀, mkOutcomeParams_one] using h1
  have hc1_c : Tendsto (fun N ↦ θ_hat N ω 2 + 2 * θ_hat N ω 5) atTop (𝓝 (β 0 + 2 * β 3)) := by
    simpa only [reparam_dot_w2, hc₀1] using h2
  have hc2_c : Tendsto (fun N ↦ θ_hat N ω 3 - θ_hat N ω 4) atTop (𝓝 (β 1 - β 2)) := by
    simpa only [reparam_dot_w3, hc₀2] using h3
  refine ⟨hαω, hτ_c, hc1_c, hc2_c, ?_⟩
  simp_rw [pureState_sampleNIE_eq _ (fun s t ↦ hψ s ω t)]
  rw [pureState_indirectEffect_reparameterization α β hα_mut hα_lin]
  exact ((hαω 0).mul hc1_c).add ((hαω 1).mul hc2_c)

/-- **Repaired Weak (In-Probability) Consistency of Pure-State OLS Estimators and Causal Effects**:
under paired structural mediator disturbances `δM`, nonsingular 4-column reduced population Gram
matrix on $(1, t, S_A, \gamma_A)$, and entrywise `AEMeasurable` reduced designs and exogenous
disturbances on `[IsProbabilityMeasure P]`, every coordinate of `pooledMediatorEstimate`
($\hat{\bm{\alpha}}_N \to \bm{\alpha}$) and — for *every* (even non-measurable) 6-column
normal-equation solution sequence `θ_hat` — the direct effect $\tilde{\tau}_N \to \tau$, composite
slopes, and total indirect effect $\sum_{k=0}^3 \hat{\alpha}_{N,k} \tilde{\beta}_{N,k} \to
\sum_{k=0}^3 \alpha_k \beta_k$ converge in probability (`TendstoInMeasure`). -/
theorem tendstoInMeasure_pureState_ols_effects
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (ψ_seq : ℕ → Ω → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ s ω t, QuantumInformation.IsNormalizedState (ψ_seq s ω t))
    (α : Fin 4 → ℝ) (δM : ℕ → Ω → Fin 4 → ℝ)
    (hM : ∀ s ω k,
      mediatorVector (ψ_seq s ω true) k - mediatorVector (ψ_seq s ω false) k = α k + δM s ω k)
    (hδ_indep : ∀ k, Pairwise fun a b ↦
      ProbabilityTheory.IndepFun (fun ω ↦ δM a ω k) (fun ω ↦ δM b ω k) P)
    (hδ_ident : ∀ k s, ProbabilityTheory.IdentDistrib (fun ω ↦ δM s ω k) (fun ω ↦ δM 0 ω k) P P)
    (hδ_int : ∀ k, Integrable (fun ω ↦ δM 0 ω k) P)
    (hδ_mean : ∀ k, ∫ ω, δM 0 ω k ∂P = 0)
    (uY : ℕ → Ω → Bool → ℝ) (τ₀ τ : ℝ) (β : Fin 4 → ℝ) (Y_seq : ℕ → Ω → Bool → ℝ)
    (hY : ∀ s ω t, Y_seq s ω t = τ₀ + (if t then τ else 0) +
      (∑ k : Fin 4, β k * mediatorVector (ψ_seq s ω t) k) + uY s ω t)
    (hG_indep : ∀ j l, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq a ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq b ω)) j l) P)
    (hG_ident : ∀ j l s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq s ω)) j l)
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq 0 ω)) j l) P P)
    (hG_int : ∀ j l, Integrable
      (fun ω ↦ ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq 0 ω)) j l) P)
    (hQ₀ : IsUnit (Matrix.of fun j l : Fin 4 ↦
      ∫ ω, ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq 0 ω)) j l ∂P).det)
    (hZu_indep : ∀ j, Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq a ω))ᵀ *ᵥ uY a ω) j)
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq b ω))ᵀ *ᵥ uY b ω) j) P)
    (hZu_ident : ∀ j s, ProbabilityTheory.IdentDistrib
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq s ω))ᵀ *ᵥ uY s ω) j)
      (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P P)
    (hZu_int : ∀ j,
      Integrable (fun ω ↦ ((pairedPureStateReducedCluster (ψ_seq 0 ω))ᵀ *ᵥ uY 0 ω) j) P)
    (hZu_mean : ∀ j, ∫ ω, ((pairedPureStateReducedCluster (ψ_seq 0 ω))ᵀ *ᵥ uY 0 ω) j ∂P = 0)
    (hZ_meas : ∀ s t j, AEMeasurable (fun ω ↦ pairedPureStateReducedCluster (ψ_seq s ω) t j) P)
    (hu_meas : ∀ s t, AEMeasurable (fun ω ↦ uY s ω t) P)
    (θ_hat : ℕ → Ω → Fin 6 → ℝ)
    (h_norm : ∀ N ω, ProbabilityTheory.gramMatrix
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t))) *ᵥ θ_hat N ω =
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)))ᵀ *ᵥ
        pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s ω)) :
    (∀ k : Fin 4, TendstoInMeasure P
      (fun N ω ↦ pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k)
      atTop (fun _ ↦ α k)) ∧
    TendstoInMeasure P (fun N ω ↦ outcomeDirectEffect (θ_hat N ω)) atTop (fun _ ↦ τ) ∧
    TendstoInMeasure P (fun N ω ↦ θ_hat N ω 2 + 2 * θ_hat N ω 5) atTop (fun _ ↦ β 0 + 2 * β 3) ∧
    TendstoInMeasure P (fun N ω ↦ θ_hat N ω 3 - θ_hat N ω 4) atTop (fun _ ↦ β 1 - β 2) ∧
    TendstoInMeasure P (fun N ω ↦ ∑ k : Fin 4,
      pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k *
        outcomeMediatorSlope (θ_hat N ω) k) atTop (fun _ ↦ ∑ k : Fin 4, α k * β k) := by
  obtain ⟨hα_mut, hα_lin⟩ :=
    pureState_alpha_relations_of_mean_zero ψ_seq hψ α δM hM hδ_int hδ_mean
  have hα_inMeas := tendstoInMeasure_pooledMediatorEstimate
    (fun s ω t ↦ mediatorVector (ψ_seq s ω t)) α δM hM hδ_indep hδ_ident hδ_int hδ_mean
  let Z : ℕ → Ω → Matrix Bool (Fin 4) ℝ := fun s ω ↦ pairedPureStateReducedCluster (ψ_seq s ω)
  let X : ℕ → Ω → Matrix Bool (Fin 6) ℝ :=
    fun s ω ↦ pairedClusterDesign (fun t ↦ mediatorVector (ψ_seq s ω t))
  have hX : ∀ s ω, X s ω = Z s ω * pureStateReparamMatrix :=
    fun s ω ↦ pairedClusterDesign_mediatorVector_eq_mul_reparam (hψ s ω)
  let θ₀ : Fin 6 → ℝ := mkOutcomeParams τ₀ τ β
  have hy_vec : ∀ s ω, Y_seq s ω = X s ω *ᵥ θ₀ + uY s ω := fun s ω ↦ funext fun t ↦ by
    rw [Pi.add_apply, pairedClusterDesign_mulVec_mkOutcomeParams, hY s ω t]
  have h_norm_stack : ∀ N ω,
      ProbabilityTheory.gramMatrix (ProbabilityTheory.stackedDesignMatrix (X · ω) N) *ᵥ
        θ_hat N ω =
      (ProbabilityTheory.stackedDesignMatrix (X · ω) N)ᵀ *ᵥ
        ProbabilityTheory.stackedResponseVec (Y_seq · ω) N := fun N ω ↦ by
    have hd := pooledOutcomeDesign_eq_stackedDesignMatrix (N := N)
      (fun s t ↦ mediatorVector (ψ_seq s ω t))
    have hr := pooledOutcomeResponse_eq_stackedResponseVec (N := N) (fun s ↦ Y_seq s ω)
    dsimp only [X]
    rw [← hd, ← hr]
    exact h_norm N ω
  have hlin := fun w ↦ ProbabilityTheory.tendstoInMeasure_linear_functional_of_reparam Z
    pureStateReparamMatrix pureStateReparamRightInv pureStateReparamMatrix_mul_rightInv X hX uY θ₀
    Y_seq hy_vec hG_indep hG_ident hG_int hQ₀ hZu_indep hZu_ident hZu_int hZu_mean hZ_meas hu_meas
    θ_hat h_norm_stack w
  have hc₀1 : θ₀ 2 + 2 * θ₀ 5 = β 0 + 2 * β 3 := by
    dsimp only [θ₀]
    rw [show (2 : Fin 6) = (0 : Fin 4).succ.succ from rfl,
      show (5 : Fin 6) = (3 : Fin 4).succ.succ from rfl,
      mkOutcomeParams_succ_succ, mkOutcomeParams_succ_succ]
  have hc₀2 : θ₀ 3 - θ₀ 4 = β 1 - β 2 := by
    dsimp only [θ₀]
    rw [show (3 : Fin 6) = (1 : Fin 4).succ.succ from rfl,
      show (4 : Fin 6) = (2 : Fin 4).succ.succ from rfl,
      mkOutcomeParams_succ_succ, mkOutcomeParams_succ_succ]
  have hτ_m : TendstoInMeasure P (fun N ω ↦ outcomeDirectEffect (θ_hat N ω)) atTop (fun _ ↦ τ) := by
    simpa only [reparam_dot_w1, outcomeDirectEffect_def, θ₀, mkOutcomeParams_one] using
      hlin ![0, 1, 0, 0]
  have hc1_m : TendstoInMeasure P (fun N ω ↦ θ_hat N ω 2 + 2 * θ_hat N ω 5)
      atTop (fun _ ↦ β 0 + 2 * β 3) := by simpa only [reparam_dot_w2, hc₀1] using hlin ![0, 0, 1, 0]
  have hc2_m : TendstoInMeasure P (fun N ω ↦ θ_hat N ω 3 - θ_hat N ω 4)
      atTop (fun _ ↦ β 1 - β 2) := by simpa only [reparam_dot_w3, hc₀2] using hlin ![0, 0, 0, 1]
  refine ⟨hα_inMeas, hτ_m, hc1_m, hc2_m, ?_⟩
  have hnie_eq : (fun N ω ↦ ∑ k : Fin 4,
      pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k *
        outcomeMediatorSlope (θ_hat N ω) k) =
      fun N ω ↦ pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) 0 *
        (θ_hat N ω 2 + 2 * θ_hat N ω 5) +
      pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) 1 *
        (θ_hat N ω 3 - θ_hat N ω 4) :=
    funext fun N ↦ funext fun ω ↦ pureState_sampleNIE_eq _ (fun s t ↦ hψ s ω t) (θ_hat N ω)
  have hlim_eq : (fun _ : Ω ↦ ∑ k : Fin 4, α k * β k) =
      fun _ ↦ α 0 * (β 0 + 2 * β 3) + α 1 * (β 1 - β 2) :=
    funext fun _ ↦ pureState_indirectEffect_reparameterization α β hα_mut hα_lin
  rw [hnie_eq, hlim_eq]
  exact tendstoInMeasure_add_const (tendstoInMeasure_mul_const (hα_inMeas 0) hc1_m)
    (tendstoInMeasure_mul_const (hα_inMeas 1) hc2_m)

/-- **Pure-State Bootstrap Total-NIE Invariance**: for normalized pure states `ψ`, any paired
bootstrap resample `resample : Fin N → Fin N` whose resampled 4-column reduced design has
nonsingular Gram matrix, any normal-equation solution `θ_b : Fin 6 → ℝ` on the resampled 6-column
design, and any basis `basis : PureStateMediatorBasis`, the bootstrap total indirect effect
$\sum_{k=0}^3 \hat{\alpha}_k^{(b)} \tilde{\beta}_k^{(b)}$ coincides with the uniquely identified
two-mediator bootstrap indirect effect in basis `basis`. -/
theorem pureState_bootstrapTotalNIE_eq_of_normalEq {N n : ℕ}
    (ψ : Fin N → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ s t, QuantumInformation.IsNormalizedState (ψ s t))
    (Y : Fin N → Bool → ℝ) (resample : Fin N → Fin N)
    (hZ : IsUnit (ProbabilityTheory.gramMatrix
      (pureStateReducedDesign (fun p : Fin N × Bool ↦ if p.2 then 1 else 0)
        (fun p ↦ ψ (resample p.1) p.2))).det)
    {θ_b : Fin 6 → ℝ}
    (h_norm : ProbabilityTheory.gramMatrix
      (pooledOutcomeDesign (fun i t ↦ mediatorVector (ψ (resample i) t))) *ᵥ θ_b =
      (pooledOutcomeDesign (fun i t ↦ mediatorVector (ψ (resample i) t)))ᵀ *ᵥ
        pooledOutcomeResponse (fun i ↦ Y (resample i)))
    (basis : PureStateMediatorBasis) :
    (∑ k : Fin 4,
      bootstrapMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) resample k *
        outcomeMediatorSlope θ_b k) =
      pureStateBasisIndirectEffect basis
        (bootstrapMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) resample)
        (ProbabilityTheory.multipleOlsEstimate
          (pureStateBasisDesign basis (fun p : Fin N × Bool ↦ if p.2 then 1 else 0)
            (fun p ↦ ψ (resample p.1) p.2))
          (pooledOutcomeResponse (fun i ↦ Y (resample i)))) := by
  obtain ⟨hMut, hLin⟩ := pooledMediatorEstimate_pureState_relations
    (fun i t ↦ ψ (resample i) t) (fun i t ↦ hψ (resample i) t)
  rw [← bootstrapMediatorEstimate_def (fun s t ↦ mediatorVector (ψ s t)) resample] at hMut hLin
  rw [pooledOutcomeDesign_mediatorVector_eq_pureStateOutcomeDesign
    (fun i t ↦ ψ (resample i) t)] at h_norm
  have hinv := (pureStateBasis_indirectEffect_invariant
    (fun p : Fin N × Bool ↦ hψ (resample p.1) p.2) hZ
    (pooledOutcomeResponse (fun i ↦ Y (resample i))) hMut hLin basis .entropyPurity).2 θ_b h_norm
  simpa only [outcomeMediatorSlope_apply] using hinv.symm

/-- **Basis & Normal-Equation Invariance of Percentile Bootstrap CIs for Total NIE**: across $B + 1$
paired bootstrap resamples with nonsingular reduced Gram matrices, `percentileBootstrapCI` (and
`percentileBootstrapCI95`) for the total indirect effect is invariant across all normal-equation
solution sequences `θ_rep` and all four `PureStateMediatorBasis` choices. -/
theorem pureState_percentileBootstrapCI_totalNIE_invariant {N B n : ℕ}
    (ψ : Fin N → Bool → QuantumInformation.QubitSpace n)
    (hψ : ∀ s t, QuantumInformation.IsNormalizedState (ψ s t))
    (Y : Fin N → Bool → ℝ) (resamples : Fin (B + 1) → Fin N → Fin N)
    (hZ : ∀ r, IsUnit (ProbabilityTheory.gramMatrix
      (pureStateReducedDesign (fun p : Fin N × Bool ↦ if p.2 then 1 else 0)
        (fun p ↦ ψ (resamples r p.1) p.2))).det)
    (θ_rep : Fin (B + 1) → Fin 6 → ℝ)
    (h_norm : ∀ r, ProbabilityTheory.gramMatrix
      (pooledOutcomeDesign (fun i t ↦ mediatorVector (ψ (resamples r i) t))) *ᵥ θ_rep r =
      (pooledOutcomeDesign (fun i t ↦ mediatorVector (ψ (resamples r i) t)))ᵀ *ᵥ
        pooledOutcomeResponse (fun i ↦ Y (resamples r i)))
    (α_sig : ℝ) (b₁ b₂ : PureStateMediatorBasis) :
    percentileBootstrapCI α_sig (fun r : Fin (B + 1) ↦ ∑ k : Fin 4,
      bootstrapMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) (resamples r) k *
        outcomeMediatorSlope (θ_rep r) k) =
      percentileBootstrapCI α_sig (fun r : Fin (B + 1) ↦
        pureStateBasisIndirectEffect b₁
          (bootstrapMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) (resamples r))
          (ProbabilityTheory.multipleOlsEstimate
            (pureStateBasisDesign b₁ (fun p : Fin N × Bool ↦ if p.2 then 1 else 0)
              (fun p ↦ ψ (resamples r p.1) p.2))
            (pooledOutcomeResponse (fun i ↦ Y (resamples r i))))) ∧
    percentileBootstrapCI95 (fun r : Fin (B + 1) ↦
      pureStateBasisIndirectEffect b₁
        (bootstrapMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) (resamples r))
        (ProbabilityTheory.multipleOlsEstimate
          (pureStateBasisDesign b₁ (fun p : Fin N × Bool ↦ if p.2 then 1 else 0)
            (fun p ↦ ψ (resamples r p.1) p.2))
          (pooledOutcomeResponse (fun i ↦ Y (resamples r i))))) =
      percentileBootstrapCI95 (fun r : Fin (B + 1) ↦
        pureStateBasisIndirectEffect b₂
          (bootstrapMediatorEstimate (fun s t ↦ mediatorVector (ψ s t)) (resamples r))
          (ProbabilityTheory.multipleOlsEstimate
            (pureStateBasisDesign b₂ (fun p : Fin N × Bool ↦ if p.2 then 1 else 0)
              (fun p ↦ ψ (resamples r p.1) p.2))
            (pooledOutcomeResponse (fun i ↦ Y (resamples r i))))) := by
  have hfn := fun b ↦ funext fun r ↦
    pureState_bootstrapTotalNIE_eq_of_normalEq ψ hψ Y (resamples r) (hZ r) (h_norm r) b
  exact ⟨congrArg (percentileBootstrapCI α_sig) (hfn b₁),
    congrArg percentileBootstrapCI95 ((hfn b₁).symm.trans (hfn b₂))⟩

end PureStateOlsConsistency

/-! ### 4. Genuine Infinite-Product Two-Qubit Quantum Witness -/

section QuantumInfiniteProductWitness

/-- Uniform discrete probability measure on `Fin 3 × Bool` assigning mass $1 / 6$ to each outcome.
-/
noncomputable def uniformFin3BoolMeasure : Measure (Fin 3 × Bool) :=
  (6 : ℝ≥0∞)⁻¹ • Measure.count

lemma uniformFin3BoolMeasure_def :
    uniformFin3BoolMeasure = (6 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

private instance instIsProbabilityMeasureUniformFin3Bool :
    IsProbabilityMeasure uniformFin3BoolMeasure := by
  constructor
  have huniv : (Set.univ : Set (Fin 3 × Bool)).encard = 6 := by
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]; rfl
  rw [uniformFin3BoolMeasure_def, smul_apply, Measure.count_apply MeasurableSet.univ, huniv,
    ENat.toENNReal_ofNat, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integral_uniformFin3BoolMeasure (f : Fin 3 × Bool → ℝ) :
    ∫ z, f z ∂uniformFin3BoolMeasure =
      (1 / 6 : ℝ) * ∑ c : Fin 3, (f (c, false) + f (c, true)) := by
  have hsing : ∀ z : Fin 3 × Bool, uniformFin3BoolMeasure {z} = (6 : ℝ≥0∞)⁻¹ := fun z ↦ by
    rw [uniformFin3BoolMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_prod_type]
  simp only [measureReal_def, hsing, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    Fintype.sum_bool, ← Finset.mul_sum]
  rw [show (∑ c : Fin 3, (f (c, true) + f (c, false))) = ∑ c : Fin 3, (f (c, false) + f (c, true))
    from Finset.sum_congr rfl fun c _ ↦ add_comm _ _]
  ring

/-- Infinite-product probability measure on `ℕ → Fin 3 × Bool` generating independent identically
distributed two-qubit paired quantum clusters and Rademacher outcome disturbances. -/
noncomputable def quantumWitnessSampleMeasure : Measure (ℕ → Fin 3 × Bool) :=
  Measure.infinitePi fun _ ↦ uniformFin3BoolMeasure

lemma quantumWitnessSampleMeasure_def :
    quantumWitnessSampleMeasure = Measure.infinitePi fun _ ↦ uniformFin3BoolMeasure := by rfl

private instance instIsProbabilityMeasureQuantumWitnessSample :
    IsProbabilityMeasure quantumWitnessSampleMeasure := by
  rw [quantumWitnessSampleMeasure_def]; infer_instance

private lemma quantumWitness_iid_moment (g : Fin 3 × Bool → ℝ) :
    (Pairwise fun a b ↦ ProbabilityTheory.IndepFun
      (fun ω : ℕ → Fin 3 × Bool ↦ g (ω a)) (fun ω ↦ g (ω b)) quantumWitnessSampleMeasure) ∧
    (∀ s : ℕ, ProbabilityTheory.IdentDistrib
      (fun ω : ℕ → Fin 3 × Bool ↦ g (ω s)) (fun ω ↦ g (ω 0))
      quantumWitnessSampleMeasure quantumWitnessSampleMeasure) ∧
    Integrable (fun ω : ℕ → Fin 3 × Bool ↦ g (ω 0)) quantumWitnessSampleMeasure ∧
    (∫ ω, g (ω 0) ∂quantumWitnessSampleMeasure =
      (1 / 6 : ℝ) * ∑ c : Fin 3, (g (c, false) + g (c, true))) := by
  have hg : Measurable g := measurable_of_countable g
  have heval : ∀ s : ℕ, quantumWitnessSampleMeasure.map (fun ω : ℕ → Fin 3 × Bool ↦ ω s) =
      uniformFin3BoolMeasure := fun s ↦ by
    rw [quantumWitnessSampleMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ ↦ uniformFin3BoolMeasure) s
  have hmp0 : MeasurePreserving (fun ω : ℕ → Fin 3 × Bool ↦ ω 0)
      quantumWitnessSampleMeasure uniformFin3BoolMeasure := ⟨measurable_pi_apply 0, heval 0⟩
  refine ⟨fun a b hab ↦ ?_, fun s ↦ ⟨(hg.comp (measurable_pi_apply s)).aemeasurable,
      (hg.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩,
    hmp0.integrable_comp_of_integrable Integrable.of_finite, ?_⟩
  · rw [quantumWitnessSampleMeasure_def]
    exact ((ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformFin3BoolMeasure)
      (X := fun (_ : ℕ) (z : Fin 3 × Bool) ↦ z) (fun _ ↦ measurable_id)).indepFun hab).comp hg hg
  · change quantumWitnessSampleMeasure.map (g ∘ fun ω ↦ ω s) =
      quantumWitnessSampleMeasure.map (g ∘ fun ω ↦ ω 0)
    rw [← Measure.map_map hg (measurable_pi_apply s), ← Measure.map_map hg (measurable_pi_apply 0),
      heval s, heval 0]
  · have hmap : ∫ ω, g (ω 0) ∂quantumWitnessSampleMeasure = ∫ z, g z ∂uniformFin3BoolMeasure := by
      rw [← heval 0, integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable]
    rw [hmap, integral_uniformFin3BoolMeasure]

/-- Three paired two-qubit circuit state configurations:
$0 \mapsto (|00\rangle, |\Phi^+\rangle)$, $1 \mapsto (|\Phi^+\rangle, |00\rangle)$, and
$2 \mapsto (|00\rangle, \mathrm{CNOT}_{0,1} R_{Y,0}(\pi / 3) |00\rangle)$. -/
noncomputable def quantumWitnessClusterStates : Fin 3 → Bool → QuantumInformation.QubitSpace 2
  | 0, false => zeroKet 2
  | 0, true => bellCircuitState
  | 1, false => bellCircuitState
  | 1, true => zeroKet 2
  | 2, false => zeroKet 2
  | 2, true => ryCnotTwoQubitState (Real.pi / 3)

lemma quantumWitnessClusterStates_def (c : Fin 3) (t : Bool) :
    quantumWitnessClusterStates c t =
      match c, t with
      | 0, false => zeroKet 2
      | 0, true => bellCircuitState
      | 1, false => bellCircuitState
      | 1, true => zeroKet 2
      | 2, false => zeroKet 2
      | 2, true => ryCnotTwoQubitState (Real.pi / 3) := by rfl

/-- Every state in `quantumWitnessClusterStates` is a normalized two-qubit pure state. -/
theorem isNormalizedState_quantumWitnessClusterStates (c : Fin 3) (t : Bool) :
    QuantumInformation.IsNormalizedState (quantumWitnessClusterStates c t) := by
  fin_cases c <;> cases t <;>
    first
    | exact isNormalizedState_zeroKet 2
    | exact isNormalizedState_bellCircuitState
    | exact isNormalizedState_ryCnotTwoQubitState (Real.pi / 3)

/-- Sequence of two-qubit pure-state clusters sampled from `ℕ → Fin 3 × Bool`. -/
noncomputable def quantumWitnessStateSeq (s : ℕ) (ω : ℕ → Fin 3 × Bool) (t : Bool) :
    QuantumInformation.QubitSpace 2 :=
  quantumWitnessClusterStates (ω s).1 t

lemma quantumWitnessStateSeq_def (s : ℕ) (ω : ℕ → Fin 3 × Bool) (t : Bool) :
    quantumWitnessStateSeq s ω t = quantumWitnessClusterStates (ω s).1 t := by rfl

@[simp, grind =]
lemma quantumWitnessStateSeq_apply (s : ℕ) (ω : ℕ → Fin 3 × Bool) (t : Bool) :
    quantumWitnessStateSeq s ω t = quantumWitnessClusterStates (ω s).1 t := by rfl

/-- Every state in `quantumWitnessStateSeq` is normalized. -/
theorem isNormalizedState_quantumWitnessStateSeq (s : ℕ) (ω : ℕ → Fin 3 × Bool) (t : Bool) :
    QuantumInformation.IsNormalizedState (quantumWitnessStateSeq s ω t) :=
  isNormalizedState_quantumWitnessClusterStates (ω s).1 t

/-- Zero-mean Rademacher outcome disturbance driven by the second coordinate `(ω s).2`. -/
def quantumWitnessOutcomeDisturbance (s : ℕ) (ω : ℕ → Fin 3 × Bool) (_t : Bool) : ℝ :=
  if (ω s).2 then 1 else -1

lemma quantumWitnessOutcomeDisturbance_def (s : ℕ) (ω : ℕ → Fin 3 × Bool) (t : Bool) :
    quantumWitnessOutcomeDisturbance s ω t = if (ω s).2 then 1 else -1 := by rfl

@[simp, grind =]
lemma quantumWitnessOutcomeDisturbance_apply (s : ℕ) (ω : ℕ → Fin 3 × Bool) (t : Bool) :
    quantumWitnessOutcomeDisturbance s ω t = if (ω s).2 then 1 else -1 := by rfl

private lemma entanglementEntropy_zeroKet_two_local : entanglementEntropy (zeroKet 2) = 0 :=
  entanglementEntropy_of_isBipartiteProductState (isBipartiteProductState_zeroKet 2)

private lemma subsystemPurity_zeroKet_two_local : subsystemPurity (zeroKet 2) = 1 :=
  subsystemPurity_of_isBipartiteProductState (isBipartiteProductState_zeroKet 2)

private lemma isUnit_det_quantumWitnessReducedPopGram :
    IsUnit (Matrix.of fun j l : Fin 4 ↦ ∫ ω, ProbabilityTheory.gramMatrix
      (pairedPureStateReducedCluster (quantumWitnessStateSeq 0 ω)) j l
      ∂quantumWitnessSampleMeasure).det := by
  set Q₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j l : Fin 4 ↦ ∫ ω,
    ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (quantumWitnessStateSeq 0 ω)) j l
      ∂quantumWitnessSampleMeasure
  have hQ : Q₀ = (1 / 3 : ℝ) • ∑ c : Fin 3, ProbabilityTheory.gramMatrix
      (pairedPureStateReducedCluster (quantumWitnessClusterStates c)) := by
    ext j l
    have hm := (quantumWitness_iid_moment fun z : Fin 3 × Bool ↦ ProbabilityTheory.gramMatrix
      (pairedPureStateReducedCluster (quantumWitnessClusterStates z.1)) j l).2.2.2
    dsimp only [Q₀]
    rw [Matrix.of_apply, show (fun ω : ℕ → Fin 3 × Bool ↦ ProbabilityTheory.gramMatrix
        (pairedPureStateReducedCluster (quantumWitnessStateSeq 0 ω)) j l) =
      fun ω ↦ ProbabilityTheory.gramMatrix
        (pairedPureStateReducedCluster (quantumWitnessClusterStates (ω 0).1)) j l from rfl,
      hm, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  let v : Fin 4 → ℝ := u - w
  have hv0 : Q₀ *ᵥ v = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have hquad : v ⬝ᵥ (Q₀ *ᵥ v) = (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ t : Bool,
      ((pairedPureStateReducedCluster (quantumWitnessClusterStates c) *ᵥ v) t) ^ 2 := by
    rw [hQ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    exact congrArg ((1 / 3 : ℝ) * ·)
      (Finset.sum_congr rfl fun c _ ↦ ProbabilityTheory.dotProduct_gramMatrix_mulVec _ v)
  have hsum0 : (∑ c : Fin 3, ∑ t : Bool,
      ((pairedPureStateReducedCluster (quantumWitnessClusterStates c) *ᵥ v) t) ^ 2) = 0 := by
    have h0 : v ⬝ᵥ (Q₀ *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
    linarith
  have hc_zero : ∀ c t,
      (pairedPureStateReducedCluster (quantumWitnessClusterStates c) *ᵥ v) t = 0 :=
    fun c t ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 c (Finset.mem_univ c)) t (Finset.mem_univ t))
  have he0f := hc_zero 0 false; have he1t := hc_zero 1 true
  have he1f := hc_zero 1 false; have he2t := hc_zero 2 true
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pairedPureStateReducedCluster_apply,
    quantumWitnessClusterStates, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul,
    entanglementEntropy_zeroKet_two_local, subsystemPurity_zeroKet_two_local,
    entanglementEntropy_bellCircuitState, subsystemPurity_bellCircuitState,
    subsystemPurity_ryCnot_pi_div_three] at he0f he1t he1f he2t
  have hs3 := three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three
  have hv1 : v 1 = 0 := by linarith
  have hv0_eq : v 0 = -v 3 := by linarith
  have hv2_eq : v 2 = (1 / 2) * v 3 := by linarith
  have hv3 : v 3 = 0 := by nlinarith
  have hv_all : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := ⟨by linarith, hv1, by linarith, hv3⟩
  ext j
  have hvj : v j = 0 := by fin_cases j <;> simp [hv_all.1, hv_all.2.1, hv_all.2.2.1, hv_all.2.2.2]
  exact sub_eq_zero.mp hvj

/-- **Infinite-Product Two-Qubit Quantum OLS Consistency & Rank-Deficiency Witness**: on the
genuine infinite-product probability space `(ℕ → Fin 3 × Bool, quantumWitnessSampleMeasure)` with
two-qubit pure circuit states and concrete parameters $\tau_0 = 1/2$, $\tau = 2$,
$\bm{\beta} = (3, 2, -1, 1)$:
1. `IsProbabilityMeasure quantumWitnessSampleMeasure` and all prepared circuit states are
   normalized;
2. the 4-column reduced population Gram matrix on $(1, t, S_A, \gamma_A)$ has invertible
   determinant, nonzero population mediator shift $\alpha_0 > 1/4 > 0$, nonzero direct effect
   $\tau = 2 \ne 0$, and nonzero true total indirect effect $\sum_k \alpha_k \beta_k > 0$;
3. $\hat{\bm{\alpha}}_N \to \bm{\alpha}$ almost surely and in probability;
4. there exists a global OLS minimizer sequence on the 6-column design whose direct effect and
   total indirect effect converge almost surely and in probability to $\tau$ and
   $\sum_k \alpha_k \beta_k$, yet whose individual slope $\tilde{\beta}_{N,3}$ fails to converge
   in probability to $\beta_3$. -/
theorem exists_consistent_pureState_quantum_ols :
    let P := quantumWitnessSampleMeasure
    let ψ_seq := quantumWitnessStateSeq
    let uY := quantumWitnessOutcomeDisturbance
    let s₃ := entanglementEntropy (ryCnotTwoQubitState (Real.pi / 3))
    let α : Fin 4 → ℝ := ![s₃ / 3, -1 / 8, 1 / 8, 2 * s₃ / 3]
    let τ₀ : ℝ := 1 / 2
    let τ : ℝ := 2
    let β : Fin 4 → ℝ := ![3, 2, -1, 1]
    let Y_seq : ℕ → (ℕ → Fin 3 × Bool) → Bool → ℝ := fun s ω t ↦
      τ₀ + (if t then τ else 0) + (∑ k : Fin 4, β k * mediatorVector (ψ_seq s ω t) k) + uY s ω t
    IsProbabilityMeasure P ∧
      (∀ s ω t, QuantumInformation.IsNormalizedState (ψ_seq s ω t)) ∧
      IsUnit (Matrix.of fun j l : Fin 4 ↦
        ∫ ω, ProbabilityTheory.gramMatrix (pairedPureStateReducedCluster (ψ_seq 0 ω)) j l ∂P).det ∧
      1 / 4 < α 0 ∧ τ ≠ 0 ∧ (∑ k : Fin 4, α k * β k) ≠ 0 ∧
      (∀ᵐ ω ∂P, ∀ k : Fin 4, Tendsto (fun N ↦
        pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k)
        atTop (𝓝 (α k))) ∧
      (∀ k : Fin 4, TendstoInMeasure P (fun N ω ↦
        pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k)
        atTop (fun _ ↦ α k)) ∧
      ∃ θ_tilde : ℕ → (ℕ → Fin 3 × Bool) → Fin 6 → ℝ,
        (∀ N ω, IsMinOn (ProbabilityTheory.olsObjective
          (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)))
          (pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s ω))) Set.univ (θ_tilde N ω)) ∧
        (∀ᵐ ω ∂P,
          Tendsto (fun N ↦ outcomeDirectEffect (θ_tilde N ω)) atTop (𝓝 τ) ∧
          Tendsto (fun N ↦ ∑ k : Fin 4,
            pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k *
              outcomeMediatorSlope (θ_tilde N ω) k) atTop (𝓝 (∑ k : Fin 4, α k * β k))) ∧
        TendstoInMeasure P (fun N ω ↦ outcomeDirectEffect (θ_tilde N ω)) atTop (fun _ ↦ τ) ∧
        TendstoInMeasure P (fun N ω ↦ ∑ k : Fin 4,
          pooledMediatorEstimate (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)) k *
            outcomeMediatorSlope (θ_tilde N ω) k) atTop (fun _ ↦ ∑ k : Fin 4, α k * β k) ∧
        ¬ TendstoInMeasure P (fun N ω ↦ outcomeMediatorSlope (θ_tilde N ω) 3)
          atTop (fun _ ↦ β 3) := by
  intro P ψ_seq uY s₃ α τ₀ τ β Y_seq
  have hs3_gt : 3 / 4 < s₃ := three_div_four_lt_entanglementEntropy_ryCnot_pi_div_three
  have hα0_gt : 1 / 4 < α 0 := by change 1 / 4 < s₃ / 3; linarith
  have hnie_ne : (∑ k : Fin 4, α k * β k) ≠ 0 := by
    rw [Fin.sum_univ_four]; simp only [α, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith
  let δM_base : Fin 4 → Fin 3 × Bool → ℝ := fun k z ↦
    mediatorVector (quantumWitnessClusterStates z.1 true) k -
      mediatorVector (quantumWitnessClusterStates z.1 false) k - α k
  let δM : ℕ → (ℕ → Fin 3 × Bool) → Fin 4 → ℝ := fun s ω k ↦ δM_base k (ω s)
  have hM_diff : ∀ s ω (k : Fin 4),
      mediatorVector (ψ_seq s ω true) k - mediatorVector (ψ_seq s ω false) k = α k + δM s ω k :=
    fun s ω k ↦ by dsimp [δM, δM_base, ψ_seq]; simp only [quantumWitnessStateSeq_apply]; ring
  have hδ_mom := fun k ↦ quantumWitness_iid_moment (δM_base k)
  have hδ_mean : ∀ k : Fin 4, ∫ ω, δM 0 ω k ∂P = 0 := fun k ↦ by
    dsimp only [δM, P]
    rw [(hδ_mom k).2.2.2, Fin.sum_univ_three]
    have hb2_0 : bipartiteMutualInfo (zeroKet 2) = 0 := by
      rw [bipartiteMutualInfo_eq_two_mul_entanglementEntropy (isNormalizedState_zeroKet 2),
        entanglementEntropy_zeroKet_two_local, mul_zero]
    have hb2_ry : bipartiteMutualInfo (ryCnotTwoQubitState (Real.pi / 3)) = 2 * s₃ :=
      bipartiteMutualInfo_eq_two_mul_entanglementEntropy
        (isNormalizedState_ryCnotTwoQubitState (Real.pi / 3))
    have hl_0 : subsystemLinearEntropy (zeroKet 2) = 0 := by
      rw [subsystemLinearEntropy_eq_one_sub_subsystemPurity, subsystemPurity_zeroKet_two_local,
        sub_self]
    fin_cases k <;> dsimp [δM_base, quantumWitnessClusterStates, α, s₃] <;>
      simp [entanglementEntropy_zeroKet_two_local, subsystemPurity_zeroKet_two_local, hl_0, hb2_0,
        entanglementEntropy_bellCircuitState, subsystemPurity_bellCircuitState,
        subsystemLinearEntropy_bellCircuitState, bipartiteMutualInfo_bellCircuitState,
        subsystemPurity_ryCnot_pi_div_three, subsystemLinearEntropy_ryCnot_pi_div_three, hb2_ry] <;>
      ring
  have hG_mom := fun j l ↦ quantumWitness_iid_moment fun z : Fin 3 × Bool ↦
    ProbabilityTheory.gramMatrix
      (pairedPureStateReducedCluster (quantumWitnessClusterStates z.1)) j l
  have hZu_mom := fun j ↦ quantumWitness_iid_moment fun z : Fin 3 × Bool ↦
    ((pairedPureStateReducedCluster (quantumWitnessClusterStates z.1))ᵀ *ᵥ
      fun _ : Bool ↦ if z.2 then (1 : ℝ) else -1) j
  have hZu_mean : ∀ j : Fin 4,
      ∫ ω, ((pairedPureStateReducedCluster (ψ_seq 0 ω))ᵀ *ᵥ uY 0 ω) j ∂P = 0 := fun j ↦ by
    change ∫ ω, (((pairedPureStateReducedCluster (quantumWitnessClusterStates (ω 0).1))ᵀ *ᵥ
      fun _ : Bool ↦ if (ω 0).2 then (1 : ℝ) else -1) j) ∂quantumWitnessSampleMeasure = 0
    rw [(hZu_mom j).2.2.2, Fin.sum_univ_three]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Matrix.transpose_apply,
      ↓reduceIte, Bool.false_eq_true]
    ring
  have hZ_meas : ∀ s t j, AEMeasurable (fun ω ↦ pairedPureStateReducedCluster (ψ_seq s ω) t j) P :=
    fun s t j ↦ ((measurable_of_countable fun z : Fin 3 × Bool ↦
      pairedPureStateReducedCluster (quantumWitnessClusterStates z.1) t j).comp
        (measurable_pi_apply s)).aemeasurable
  have hu_meas : ∀ s t, AEMeasurable (fun ω ↦ uY s ω t) P := fun s _ ↦
    ((measurable_of_countable fun z : Fin 3 × Bool ↦ if z.2 then (1 : ℝ) else -1).comp
      (measurable_pi_apply s)).aemeasurable
  let θ_base : ℕ → (ℕ → Fin 3 × Bool) → Fin 6 → ℝ := fun N ω ↦ Classical.choose
    (exists_isMinOn_olsObjective
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)))
      (pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s ω)))
  obtain ⟨θ_tilde, hmin_tilde, _, _, hnot_beta3⟩ :=
    exists_pureState_olsMinimizer_not_consistent_beta (P := P) ψ_seq
      isNormalizedState_quantumWitnessStateSeq Y_seq β θ_base
      fun N ω ↦ Classical.choose_spec (exists_isMinOn_olsObjective _ _)
  have hnorm_tilde : ∀ N ω, ProbabilityTheory.gramMatrix
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t))) *ᵥ θ_tilde N ω =
      (pooledOutcomeDesign (fun s : Fin N ↦ fun t ↦ mediatorVector (ψ_seq s ω t)))ᵀ *ᵥ
        pooledOutcomeResponse (fun s : Fin N ↦ Y_seq s ω) := fun N ω ↦
    (ProbabilityTheory.isMinOn_olsObjective_iff_normalEq _ _ _).mp (hmin_tilde N ω)
  have hae_eff := tendsto_ae_pureState_ols_effects ψ_seq isNormalizedState_quantumWitnessStateSeq
    α δM hM_diff (fun k ↦ (hδ_mom k).1) (fun k ↦ (hδ_mom k).2.1) (fun k ↦ (hδ_mom k).2.2.1)
    hδ_mean uY τ₀ τ β Y_seq (fun _ _ _ ↦ rfl) (fun j l ↦ (hG_mom j l).1)
    (fun j l ↦ (hG_mom j l).2.1) (fun j l ↦ (hG_mom j l).2.2.1)
    isUnit_det_quantumWitnessReducedPopGram (fun j ↦ (hZu_mom j).1) (fun j ↦ (hZu_mom j).2.1)
    (fun j ↦ (hZu_mom j).2.2.1) hZu_mean θ_tilde hnorm_tilde
  obtain ⟨hα_inM, hτ_inM, _, _, hnie_inM⟩ := tendstoInMeasure_pureState_ols_effects ψ_seq
    isNormalizedState_quantumWitnessStateSeq α δM hM_diff (fun k ↦ (hδ_mom k).1)
    (fun k ↦ (hδ_mom k).2.1) (fun k ↦ (hδ_mom k).2.2.1) hδ_mean uY τ₀ τ β Y_seq
    (fun _ _ _ ↦ rfl) (fun j l ↦ (hG_mom j l).1) (fun j l ↦ (hG_mom j l).2.1)
    (fun j l ↦ (hG_mom j l).2.2.1) isUnit_det_quantumWitnessReducedPopGram
    (fun j ↦ (hZu_mom j).1) (fun j ↦ (hZu_mom j).2.1) (fun j ↦ (hZu_mom j).2.2.1) hZu_mean
    hZ_meas hu_meas θ_tilde hnorm_tilde
  refine ⟨inferInstance, isNormalizedState_quantumWitnessStateSeq,
    isUnit_det_quantumWitnessReducedPopGram, hα0_gt, by norm_num [τ], hnie_ne, ?_, hα_inM,
    θ_tilde, hmin_tilde, ?_, hτ_inM, hnie_inM, hnot_beta3⟩
  · filter_upwards [hae_eff] with ω hω
    exact hω.1
  · filter_upwards [hae_eff] with ω hω
    exact ⟨hω.2.1, hω.2.2.2.2⟩

end QuantumInfiniteProductWitness

end Papers.arxiv_2603_16321
