module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chon Wai Ho, Sumeetpal S. Singh, Jiaqi Guo,
   "Bayesian learning for the stochastic shortest path problem", arXiv:2606.04845 (v1),
   https://arxiv.org/abs/2606.04845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04845.SSP
public import PaperLib.Geometry.MeasureTheory.RectifiableSlicing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Bayesian Bellman Likelihood and Hausdorff Manifold Posterior

Bellman-residual likelihoods (`eqn:def_of_g`, `eqn:llhpstarnoisy`, `eqn:llhpstarnoisyfull`,
`eq:ts_mdp`), unique non-goal state-action datasets (`rem:dataset`), regular conditional
probabilities (`def:rcp`), Diaconis–Ylvisaker splicing (`lem:complete_diaconis`), coarea Jacobian
formula (`def:coareaformula`), and Theorem 2 (`\label{thm:hausdorff_maintext}`) establishing the
Hausdorff manifold posterior without assuming positive probability on the regular preimage locus.

## Main declarations

- `Papers.«arxiv-2606.04845».FiniteMDP.bellmanResidual`,
  `Papers.«arxiv-2606.04845».FiniteMDP.bellmanLikelihoodNoisy`,
  `Papers.«arxiv-2606.04845».FiniteMDP.posteriorOptimalPolicyProb`: parametric Bellman residuals,
  noisy likelihoods (`eqn:llhpstarnoisyfull`), and posterior policy optimality probabilities
  (`eq:ts_mdp`).
- `Papers.«arxiv-2606.04845».FiniteMDP.UniqueDataset`,
  `Papers.«arxiv-2606.04845».FiniteMDP.constraintMap`,
  `Papers.«arxiv-2606.04845».bellmanFiber`: unique non-goal dataset (`\label{rem:dataset}`),
  constraint map `G_τ`, and preimage manifold `\mathcal{O}_τ^{\bar{r}}`.
- `Papers.«arxiv-2606.04845».IsRegularCondProb`,
  `Papers.«arxiv-2606.04845».isRegularCondProb_condDistrib`,
  `Papers.«arxiv-2606.04845».isRegularCondProb_splice`: regular conditional probabilities
  (`\label{def:rcp}`) and splicing lemma (`\label{lem:complete_diaconis}`).
- `Papers.«arxiv-2606.04845».coarea_formula_jacobian`: coarea formula (`\label{def:coareaformula}`).
- `Papers.«arxiv-2606.04845».hausdorffNormalizingConst`,
  `Papers.«arxiv-2606.04845».hausdorffPosteriorMeasure`,
  `Papers.«arxiv-2606.04845».exists_isRegularCondProb_hausdorffDensity`: Theorem 2
  (`\label{thm:hausdorff_maintext}`), regular conditional probability with Hausdorff density on the
  regular level-set locus.

## Source correspondence

- `sections/learning.tex:12-55`: `bellmanResidual` (`\label{eqn:def_of_g}`),
  `noisyStepLikelihood` (`\label{eqn:llhpstarnoisy}`), `bellmanLikelihoodNoisy`
  (`\label{eqn:llhpstarnoisyfull}`), `posteriorOptimalPolicyProb` (`\label{eq:ts_mdp}`).
- `sections/theoretical_results.tex:9-39`: `UniqueDataset` (`\label{rem:dataset}`),
  `hausdorffNormalizingConst`, `hausdorffPosteriorMeasure`,
  `exists_isRegularCondProb_hausdorffDensity` (`\label{thm:hausdorff_maintext}`).
- `sections/appendix.tex:11-137`: `IsRegularCondProb` (`\label{def:rcp}`),
  `isRegularCondProb_splice` (`\label{lem:complete_diaconis}`), `coarea_formula_jacobian`
  (`\label{def:coareaformula}`), proof of Theorem 2 via `AnalyticSet.nullMeasurableSet`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Module Set
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2606_04845

section LearningModel

namespace FiniteMDP

variable {S : Type*} {A : Type*} [Fintype S] [Fintype A] (M : FiniteMDP S A)

/-- Bellman residual functional
`g_{s, a}(θ) := Q_θ(s, a) - ∑_{s'} p^S(s'|s, a) max_{a' ∈ A_{s'}} Q_θ(s', a')`
(`eqn:def_of_g`). -/
def bellmanResidual {Θ : Type*} (Qparam : Θ → S → A → ℝ) (θ : Θ) (s : S) (a : A) : ℝ :=
  Qparam θ s a -
    ∑ s' : S, (M.trans s a s').toReal *
      finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s')

lemma bellmanResidual_def {Θ : Type*} (Qparam : Θ → S → A → ℝ) (θ : Θ) (s : S) (a : A) :
    M.bellmanResidual Qparam θ s a = Qparam θ s a -
      ∑ s' : S, (M.trans s a s').toReal *
        finsetMax (M.admissible s') (M.nonempty_admissible s') (Qparam θ s') := rfl

/-- Bellman optimality equation characterization: `g_{s, a}(θ) = r̄_{s, a}` iff `Q_θ` satisfies the
Bellman optimality equation at `(s, a)`. -/
lemma bellmanResidual_eq_meanReward_iff {Θ : Type*} (Qparam : Θ → S → A → ℝ) (θ : Θ) (s : S)
    (a : A) : M.bellmanResidual Qparam θ s a = M.meanReward s a ↔
      M.bellmanQOp 1 (Qparam θ) s a = Qparam θ s a := by
  rw [bellmanResidual_def, FiniteMDP.bellmanQOp_def, one_mul, sub_eq_iff_eq_add]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Single-observation noisy Bellman-residual likelihood (`eqn:llhpstarnoisy`). -/
def noisyStepLikelihood {Θ Ψ : Type*} (Qparam : Θ → S → A → ℝ)
    (pW : S → A → ℝ → ℝ) (η : Ψ → ℝ) (θ : Θ) (ψ : Ψ) (s : S) (a : A) (r : ℝ) : ℝ :=
  (η ψ)⁻¹ * pW s a ((η ψ)⁻¹ * (r - M.bellmanResidual Qparam θ s a))

/-- Overall noisy likelihood over an observed dataset `{(s_t, a_t, r_t)}_{t=0}^{τ}`
(`eqn:llhpstarnoisyfull`). -/
def bellmanLikelihoodNoisy {Θ Ψ : Type*} {τ : ℕ} (Qparam : Θ → S → A → ℝ)
    (pW : S → A → ℝ → ℝ) (η : Ψ → ℝ) (θ : Θ) (ψ : Ψ) (data : Fin (τ + 1) → S × A × ℝ) : ℝ :=
  ∏ t : Fin (τ + 1), M.noisyStepLikelihood Qparam pW η θ ψ (data t).1 (data t).2.1 (data t).2.2

/-- Parameter region on which deterministic policy `μ` is greedy w.r.t. `Q_θ` (`eq:ts_mdp`). -/
def greedyParamSet {Θ : Type*} (Qparam : Θ → S → A → ℝ) (μ : S → A) : Set Θ :=
  {θ : Θ | ∀ s : S, μ s ∈ finsetArgmax (M.admissible s) (Qparam θ s)}

/-- Posterior probability that `μ` is optimal under posterior measure `pPost` (`eq:ts_mdp`). -/
def posteriorOptimalPolicyProb {Θ : Type*} [MeasurableSpace Θ] (Qparam : Θ → S → A → ℝ)
    (pPost : Measure Θ) (μ : S → A) : ℝ≥0∞ :=
  pPost (M.greedyParamSet Qparam μ)

/-- Unique non-goal observed state-action pairs `\mathcal{D}_\tau^{\mathcal{S}, \mathcal{A}}`
(`rem:dataset`). -/
structure UniqueDataset (sg : S) (n : ℕ) where
  /-- State component of each unique observed pair. -/
  state : Fin n → S
  /-- Action component of each unique observed pair. -/
  action : Fin n → A
  /-- The goal state `sg` is excluded. -/
  ne_goal : ∀ i : Fin n, state i ≠ sg
  /-- Each observed action is admissible at its state. -/
  admissible : ∀ i : Fin n, action i ∈ M.admissible (state i)
  /-- Observed state-action pairs are pairwise distinct. -/
  pairwise_ne : Function.Injective (fun i ↦ (state i, action i))

/-- Constraint map `G_τ : Θ → EuclideanSpace ℝ (Fin n)` with `G_τ(θ)_i = g_{s_i, a_i}(θ)`
(`thm:hausdorff_maintext`). -/
def constraintMap {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (θ : Θ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ M.bellmanResidual Qparam θ (D.state i) (D.action i)

lemma constraintMap_apply {Θ : Type*} {sg : S} {n : ℕ} (D : M.UniqueDataset sg n)
    (Qparam : Θ → S → A → ℝ) (θ : Θ) (i : Fin n) :
    M.constraintMap D Qparam θ i = M.bellmanResidual Qparam θ (D.state i) (D.action i) := rfl

/-- Observed expected-reward vector `\bar{r} = (\bar{r}_{s_1, a_1}, ..., \bar{r}_{s_n, a_n})`. -/
def datasetMeanReward {sg : S} {n : ℕ} (D : M.UniqueDataset sg n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ M.meanReward (D.state i) (D.action i)

end FiniteMDP

/-- Preimage fiber `\mathcal{O}_\tau^{\bar{r}} := \{\theta \in \Theta \mid G_\tau(\theta) =`
`\bar{r}\}` (`thm:hausdorff_maintext`). -/
def bellmanFiber {Θ F : Type*} (G : Θ → F) (rBar : F) : Set Θ :=
  G ⁻¹' {rBar}

end LearningModel

section RegularConditionalProbability

/-- **Regular conditional probability** (`\label{def:rcp}`, Parthasarathy 1967): given measurable
`π : X → Y` and probability measure `P` on `X`, a family `y ↦ Pcond y` satisfying conditions 1–3. -/
structure IsRegularCondProb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : X → Y) (P : Measure X) (Pcond : Y → Measure X) : Prop where
  /-- Condition 1: `Pcond y` is a probability measure on `X` for every `y : Y`. -/
  isProb : ∀ y : Y, IsProbabilityMeasure (Pcond y)
  /-- Condition 2: there is a `Q`-null measurable set `N` outside which `Pcond y` concentrates on
  `π ⁻¹' {y}`. -/
  fiber_full : ∃ N : Set Y, MeasurableSet N ∧ P (π ⁻¹' N) = 0 ∧
    ∀ y ∉ N, Pcond y (π ⁻¹' {y}) = 1
  /-- Condition 3: for every measurable `A`, `y ↦ Pcond y A` is measurable and integrates against
  `P.map π` to `P A`. -/
  disintegrate : ∀ A : Set X, MeasurableSet A →
    Measurable (fun y : Y ↦ Pcond y A) ∧ P A = ∫⁻ y : Y, Pcond y A ∂(P.map π)

/-- Existence of a regular conditional probability via Mathlib's `condDistrib` on a standard Borel
space `X`. -/
theorem isRegularCondProb_condDistrib {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    {π : X → Y} (hπ : Measurable π) (P : Measure X) [IsProbabilityMeasure P] :
    IsRegularCondProb π P (fun y ↦ condDistrib id π P y) := by
  refine ⟨fun _ ↦ inferInstance, ?_, fun A hA ↦ ?_⟩
  · have hdiag : MeasurableSet {p : Y × X | π p.2 = p.1} :=
      measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
    have hcomp := compProd_map_condDistrib hπ.aemeasurable measurable_id.aemeasurable (μ := P)
    have h1 : ((P.map π) ⊗ₘ condDistrib id π P) {p : Y × X | π p.2 = p.1} = 1 := by
      rw [hcomp, Measure.map_apply (hπ.prodMk measurable_id) hdiag]
      have hpre : (fun x : X ↦ (π x, id x)) ⁻¹' {p : Y × X | π p.2 = p.1} = Set.univ := by
        ext x; simp
      rw [hpre, measure_univ]
    rw [Measure.compProd_apply hdiag] at h1
    have hpre_eq (y : Y) : Prod.mk y ⁻¹' {p : Y × X | π p.2 = p.1} = π ⁻¹' {y} := by
      ext x; simp
    simp_rw [hpre_eq] at h1
    have hmeas : Measurable (fun y : Y ↦ condDistrib id π P y (π ⁻¹' {y})) := by
      simpa only [hpre_eq] using
        Kernel.measurable_kernel_prodMk_left (κ := condDistrib id π P) hdiag
    have hae : ∀ᵐ y ∂(P.map π), condDistrib id π P y (π ⁻¹' {y}) = 1 := by
      have hle : ∀ y : Y, condDistrib id π P y (π ⁻¹' {y}) ≤ 1 := fun _ ↦ prob_le_one
      have hzero : ∫⁻ y : Y, (1 - condDistrib id π P y (π ⁻¹' {y})) ∂(P.map π) = 0 := by
        have hsum : (∫⁻ y, condDistrib id π P y (π ⁻¹' {y}) ∂P.map π) +
            (∫⁻ y, (1 - condDistrib id π P y (π ⁻¹' {y})) ∂P.map π) = 1 := by
          rw [← lintegral_add_left hmeas]
          calc ∫⁻ y,
                (condDistrib id π P y (π ⁻¹' {y}) + (1 - condDistrib id π P y (π ⁻¹' {y})))
                ∂P.map π
              = ∫⁻ _, (1 : ℝ≥0∞) ∂P.map π :=
                lintegral_congr fun y ↦ add_tsub_cancel_of_le (hle y)
            _ = (P.map π) Set.univ := lintegral_one
            _ = 1 := measure_univ
        rw [h1] at hsum
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (hsum.trans (add_zero 1).symm)
      have hzero' : (fun y : Y ↦ 1 - condDistrib id π P y (π ⁻¹' {y})) =ᵐ[P.map π] 0 :=
        (lintegral_eq_zero_iff (measurable_const.sub hmeas)).1 hzero
      filter_upwards [hzero'] with y hy
      exact le_antisymm (hle y) (tsub_eq_zero_iff_le.1 hy)
    let N₀ : Set Y := {y | condDistrib id π P y (π ⁻¹' {y}) ≠ 1}
    have hN₀_meas : MeasurableSet N₀ := (measurableSet_singleton 1).compl.preimage hmeas
    refine ⟨N₀, hN₀_meas, ?_, fun y hy ↦ by simpa [N₀] using hy⟩
    rw [← Measure.map_apply hπ hN₀_meas]
    exact ae_iff.1 hae
  · refine ⟨Kernel.measurable_coe _ hA, ?_⟩
    have hcomp := compProd_map_condDistrib hπ.aemeasurable measurable_id.aemeasurable (μ := P)
    have hset : P A = ((P.map π) ⊗ₘ condDistrib id π P) (Set.univ ×ˢ A) := by
      rw [hcomp, Measure.map_apply (hπ.prodMk measurable_id) (MeasurableSet.univ.prod hA)]
      congr 1; ext x; simp
    rw [hset, Measure.compProd_apply (MeasurableSet.univ.prod hA)]
    refine lintegral_congr fun y ↦ ?_
    simp

/-- **Lemma 3 (`\label{lem:complete_diaconis}`)**: splicing a regular conditional probability on a
measurable set `Γ` with positive probability `P(π⁻¹ Γ) > 0` with any fallback regular conditional
probability yields a regular conditional probability for `(π, P)`. -/
theorem isRegularCondProb_splice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : X → Y} (hπ : Measurable π) {P : Measure X} [IsProbabilityMeasure P]
    {Γ : Set Y} [∀ y, Decidable (y ∈ Γ)] (hΓ : MeasurableSet Γ) (hpos : P (π ⁻¹' Γ) ≠ 0)
    {PbarCond Pcond : Y → Measure X}
    (hPbar : IsRegularCondProb π ((P (π ⁻¹' Γ))⁻¹ • P.restrict (π ⁻¹' Γ)) PbarCond)
    (hP : IsRegularCondProb π P Pcond) :
    IsRegularCondProb π P (fun y ↦ if y ∈ Γ then PbarCond y else Pcond y) := by
  let Pbar : Measure X := (P (π ⁻¹' Γ))⁻¹ • P.restrict (π ⁻¹' Γ)
  have hP_fin : P (π ⁻¹' Γ) < ⊤ := measure_lt_top _ _
  refine ⟨fun y ↦ by split_ifs; exacts [hPbar.isProb y, hP.isProb y], ?_, fun A hA ↦ ?_⟩
  · obtain ⟨N, hN_meas, hN_null, hN_fib⟩ := hP.fiber_full
    obtain ⟨Nbar, hNbar_meas, hNbar_null, hNbar_fib⟩ := hPbar.fiber_full
    let N' := (Nbar ∩ Γ) ∪ (N ∩ Γᶜ)
    have hN'_meas : MeasurableSet N' :=
      (hNbar_meas.inter hΓ).union (hN_meas.inter hΓ.compl)
    have hPbar_null : P (π ⁻¹' (Nbar ∩ Γ)) = 0 := by
      have h1 : Pbar (π ⁻¹' Nbar) = 0 := hNbar_null
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hNbar_meas.preimage hπ)] at h1
      rcases mul_eq_zero.1 h1 with hinv | hm
      · exact absurd hinv (ENNReal.inv_ne_zero.2 hP_fin.ne)
      · simpa only [Set.preimage_inter] using hm
    have hN'_null : P (π ⁻¹' N') = 0 := by
      rw [Set.preimage_union, measure_union_null_iff]
      refine ⟨hPbar_null, measure_mono_null (Set.preimage_mono Set.inter_subset_left) hN_null⟩
    refine ⟨N', hN'_meas, hN'_null, fun y hy ↦ ?_⟩
    split_ifs with hyΓ
    · exact hNbar_fib y fun hybar ↦ hy (Or.inl ⟨hybar, hyΓ⟩)
    · exact hN_fib y fun hyn ↦ hy (Or.inr ⟨hyn, hyΓ⟩)
  · have hmPbar := (hPbar.disintegrate A hA).1
    have hmP := (hP.disintegrate A hA).1
    have hm_ite : (fun y : Y ↦ (if y ∈ Γ then PbarCond y else Pcond y) A) =
        fun y : Y ↦ if y ∈ Γ then PbarCond y A else Pcond y A := by
      ext y; split_ifs <;> rfl
    refine ⟨hm_ite ▸ Measurable.ite hΓ hmPbar hmP, ?_⟩
    let Q := P.map π
    let Qbar := Pbar.map π
    have hQΓ : ∀ C : Set Y, MeasurableSet C → Qbar C = (P (π ⁻¹' Γ))⁻¹ * Q (C ∩ Γ) := by
      intro C hC
      rw [Measure.map_apply hπ hC, Measure.map_apply hπ (hC.inter hΓ), smul_apply,
        smul_eq_mul, Measure.restrict_apply (hC.preimage hπ), Set.preimage_inter]
    have h1 : (∫⁻ y in Γ, PbarCond y A ∂Q) = P (A ∩ π ⁻¹' Γ) := by
      have hdis : Pbar A = ∫⁻ y : Y, PbarCond y A ∂Qbar := (hPbar.disintegrate A hA).2
      have hQbar_eq : Qbar = (P (π ⁻¹' Γ))⁻¹ • Q.restrict Γ := by
        ext C hC
        rw [hQΓ C hC, smul_apply, smul_eq_mul, Measure.restrict_apply hC]
      rw [hQbar_eq, lintegral_smul_measure] at hdis
      have hmul := congrArg (fun x ↦ P (π ⁻¹' Γ) * x) hdis
      simp only [smul_eq_mul] at hmul
      rw [← mul_assoc, ENNReal.mul_inv_cancel hpos hP_fin.ne, one_mul] at hmul
      rw [← hmul, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
        ← mul_assoc, ENNReal.mul_inv_cancel hpos hP_fin.ne, one_mul]
    have h2 : (∫⁻ y in Γᶜ, Pcond y A ∂Q) = P (A ∩ π ⁻¹' Γᶜ) := by
      obtain ⟨N, hN_meas, _, hN_fib⟩ := hP.fiber_full
      have hN_Q : Q N = 0 := by rwa [Measure.map_apply hπ hN_meas]
      have hzero_disj : ∀ (y : Y) {B : Set X}, y ∉ N → MeasurableSet B →
          Disjoint B (π ⁻¹' {y}) → Pcond y B = 0 := by
        intro y B hyN hB hdisj
        have := hP.isProb y
        have hsum : Pcond y B + Pcond y Bᶜ = 1 := by
          rw [measure_add_measure_compl hB, measure_univ]
        have hge : 1 ≤ Pcond y Bᶜ := by
          rw [← hN_fib y hyN]
          exact measure_mono fun x hx ↦ hdisj.notMem_of_mem_right hx
        have hBc : Pcond y Bᶜ = 1 := le_antisymm prob_le_one hge
        rw [hBc] at hsum
        exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (hsum.trans (zero_add 1).symm)
      have hae_on_compl :
          (fun y ↦ Pcond y A) =ᵐ[Q.restrict Γᶜ] fun y ↦ Pcond y (A ∩ π ⁻¹' Γᶜ) := by
        have hae1 : ∀ᵐ y ∂(Q.restrict Γᶜ), y ∈ Γᶜ := ae_restrict_mem hΓ.compl
        have hae2 : ∀ᵐ y ∂(Q.restrict Γᶜ), y ∉ N :=
          ae_restrict_of_ae (compl_mem_ae_iff.2 hN_Q)
        filter_upwards [hae1, hae2] with y hyΓc hyN
        have hdisj : Disjoint (A ∩ π ⁻¹' Γᶜ) (A ∩ π ⁻¹' Γ) :=
          Disjoint.mono Set.inter_subset_right Set.inter_subset_right
            (disjoint_compl_left.preimage π)
        have hzero : Pcond y (A ∩ π ⁻¹' Γ) = 0 := by
          refine hzero_disj y hyN (hA.inter (hΓ.preimage hπ)) ?_
          exact Set.disjoint_left.2 fun x hx hxy ↦ hyΓc (Set.mem_preimage.mp hxy ▸ hx.2)
        have hun : A = (A ∩ π ⁻¹' Γᶜ) ∪ (A ∩ π ⁻¹' Γ) := by
          ext x; by_cases h : π x ∈ Γ <;> simp [h]
        conv_lhs => rw [hun]
        rw [measure_union hdisj (hA.inter (hΓ.preimage hπ)), hzero, add_zero]
      have hae_ind :
          (fun y ↦ Γᶜ.indicator (fun y ↦ Pcond y (A ∩ π ⁻¹' Γᶜ)) y) =ᵐ[Q]
            fun y ↦ Pcond y (A ∩ π ⁻¹' Γᶜ) := by
        filter_upwards [compl_mem_ae_iff.2 hN_Q] with y hyN
        by_cases hyΓ : y ∈ Γ
        · have hyc : y ∉ Γᶜ := by simpa using hyΓ
          rw [Set.indicator_of_notMem hyc]
          have hzero : Pcond y (A ∩ π ⁻¹' Γᶜ) = 0 := by
            refine hzero_disj y hyN (hA.inter (hΓ.compl.preimage hπ)) ?_
            exact Set.disjoint_left.2 fun x hx hxy ↦ hx.2 (Set.mem_preimage.mp hxy ▸ hyΓ)
          exact hzero.symm
        · exact Set.indicator_of_mem (show y ∈ Γᶜ from hyΓ) _
      calc (∫⁻ y in Γᶜ, Pcond y A ∂Q)
          = ∫⁻ y in Γᶜ, Pcond y (A ∩ π ⁻¹' Γᶜ) ∂Q := lintegral_congr_ae hae_on_compl
        _ = ∫⁻ y : Y, Γᶜ.indicator (fun y ↦ Pcond y (A ∩ π ⁻¹' Γᶜ)) y ∂Q :=
            (lintegral_indicator hΓ.compl _).symm
        _ = ∫⁻ y : Y, Pcond y (A ∩ π ⁻¹' Γᶜ) ∂Q := lintegral_congr_ae hae_ind
        _ = P (A ∩ π ⁻¹' Γᶜ) :=
            (hP.disintegrate (A ∩ π ⁻¹' Γᶜ) (hA.inter (hΓ.compl.preimage hπ))).2.symm
    have hsplit : (∫⁻ y : Y, (if y ∈ Γ then PbarCond y A else Pcond y A) ∂Q) =
        (∫⁻ y in Γ, PbarCond y A ∂Q) + (∫⁻ y in Γᶜ, Pcond y A ∂Q) := by
      rw [← lintegral_add_compl _ hΓ]
      congr 1
      · refine setLIntegral_congr_fun hΓ fun y hy ↦ by simp [hy]
      · refine setLIntegral_congr_fun hΓ.compl fun y (hy : y ∉ Γ) ↦ by simp [hy]
    have heq_ite : (∫⁻ y : Y, (if y ∈ Γ then PbarCond y else Pcond y) A ∂Q) =
        ∫⁻ y : Y, (if y ∈ Γ then PbarCond y A else Pcond y A) ∂Q :=
      lintegral_congr fun y ↦ by split_ifs <;> rfl
    rw [show P.map π = Q from rfl, heq_ite, hsplit, h1, h2]
    have hunion : A = (A ∩ π ⁻¹' Γ) ∪ (A ∩ π ⁻¹' Γᶜ) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      tauto
    conv_lhs => rw [hunion]
    exact measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (disjoint_compl_right.preimage π)) (hA.inter (hΓ.compl.preimage hπ))

end RegularConditionalProbability

section CoareaAndHausdorffPosterior

/-- Coarea Jacobian `JG(x) := ‖(Df(x))†‖_det = √det(Df(x) Df(x)†)` (`\label{def:coareaformula}`,
`\label{thm:hausdorff_maintext}`). -/
def jacobianNormDet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (x : E) : ℝ :=
  (fderiv ℝ f x).adjoint.normDet

lemma jacobianNormDet_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (x : E) :
    jacobianNormDet f x = (fderiv ℝ f x).adjoint.normDet := rfl

lemma jacobianNormDet_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (x : E) : 0 ≤ jacobianNormDet f x :=
  LinearMap.normDet_nonneg _

lemma jacobianNormDet_pos_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : E → F) (x : E) :
    0 < jacobianNormDet f x ↔ Function.Surjective (fderiv ℝ f x) := by
  simpa [jacobianNormDet_def, ContinuousLinearMap.adjoint_toLinearMap] using
    (LinearMap.normDet_adjoint_pos_iff (f := (fderiv ℝ f x : E →ₗ[ℝ] F)))

lemma measurable_jacobianNormDet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E → F) :
    Measurable (jacobianNormDet f) :=
  (ContinuousLinearMap.continuous_normDet.comp
    ContinuousLinearMap.adjoint.continuous).measurable.comp (measurable_fderiv ℝ f)

private lemma jacobianNormDet_le_of_lipschitz {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (x : E) :
    jacobianNormDet f x ≤ (K : ℝ) ^ finrank ℝ F := by
  have hprod : ((fderiv ℝ f x).adjoint : F →ₗ[ℝ] E).normDet ≤
      ‖(fderiv ℝ f x).adjoint‖ ^ finrank ℝ F := by
    calc ((fderiv ℝ f x).adjoint : F →ₗ[ℝ] E).normDet
        = ∏ i ∈ Finset.range (finrank ℝ F),
            ((fderiv ℝ f x).adjoint : F →ₗ[ℝ] E).singularValues i :=
          LinearMap.normDet_eq_prod_singularValues _
      _ ≤ ∏ _ ∈ Finset.range (finrank ℝ F), ‖(fderiv ℝ f x).adjoint‖ :=
          Finset.prod_le_prod₀
            (fun i _ ↦ LinearMap.singularValues_nonneg _ i)
            (fun i _ ↦ LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg _)
              (fderiv ℝ f x).adjoint.le_opNorm i)
      _ = ‖(fderiv ℝ f x).adjoint‖ ^ finrank ℝ F := by
          rw [Finset.prod_const, Finset.card_range]
  rw [jacobianNormDet_def]
  change ((fderiv ℝ f x).adjoint : F →ₗ[ℝ] E).normDet ≤ (K : ℝ) ^ finrank ℝ F
  refine hprod.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  rw [LinearIsometryEquiv.norm_map]
  by_cases hd : DifferentiableAt ℝ f x
  · exact norm_fderiv_le_of_lipschitz ℝ hf
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.coe_nonneg

/-- Jacobian matrix `Df(θ) ∈ ℝ^{n × d}` in the standard orthonormal bases of Euclidean space. -/
def jacobianMatrix {d n : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderiv ℝ f θ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

@[simp]
lemma jacobianMatrix_apply {d n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) (j : Fin d) :
    jacobianMatrix f θ i j =
      (fderiv ℝ f θ (EuclideanSpace.basisFun (Fin d) ℝ j)) i := by
  simp [jacobianMatrix, LinearMap.toMatrix_apply]

/-- Equivalence between `jacobianNormDet f θ` and `√(det (Df(θ) Df(θ)^T))`
(`thm:hausdorff_maintext`, `def:coareaformula`). -/
theorem jacobianNormDet_eq_sqrt_det_mul_transpose {d n : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin d)) :
    jacobianNormDet f θ = √((jacobianMatrix f θ * (jacobianMatrix f θ)ᵀ).det) := by
  let bE := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let bF := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A := fderiv ℝ f θ
  have hsq : jacobianNormDet f θ ^ 2 = (A ∘L A.adjoint).det := by
    rw [jacobianNormDet_def]
    simpa [ContinuousLinearMap.adjoint_adjoint] using
      (ContinuousLinearMap.normDet_sq A.adjoint)
  have hmat : LinearMap.toMatrix bF bF ((A ∘L A.adjoint :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
      jacobianMatrix f θ * (jacobianMatrix f θ)ᵀ := by
    change LinearMap.toMatrix bF bF ((A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)).comp (A.adjoint : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d))) = _
    rw [LinearMap.toMatrix_comp bF bE bF, ← ContinuousLinearMap.adjoint_toLinearMap,
      LinearMap.toMatrix_adjoint]
    simp [jacobianMatrix, Matrix.conjTranspose_eq_transpose_of_trivial, bE, bF, A]
  have hdet : (A ∘L A.adjoint).det = (jacobianMatrix f θ * (jacobianMatrix f θ)ᵀ).det := by
    change LinearMap.det ((A ∘L A.adjoint :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) = _
    rw [← LinearMap.det_toMatrix bF, hmat]
  rw [← Real.sqrt_sq (jacobianNormDet_nonneg f θ), hsq, hdet]

/-- **Coarea formula (`\label{def:coareaformula}`)**: for Lipschitz `π : E → F` with
`finrank ℝ F ≤ finrank ℝ E` and Lebesgue-integrable `h : E → ℝ`, `h * Jπ` is integrable and
satisfies the coarea disintegration against `μHE[finrank ℝ E - finrank ℝ F]`. -/
theorem coarea_formula_jacobian {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {K : ℝ≥0} {π : E → F} (hπ : LipschitzWith K π) (hdim : finrank ℝ F ≤ finrank ℝ E)
    {h : E → ℝ} (hh : Integrable h volume) :
    Integrable (fun x ↦ h x * jacobianNormDet π x) volume ∧
      ∫ x : E, h x * jacobianNormDet π x =
        ∫ y : F, ∫ x in π ⁻¹' {y}, h x ∂μHE[finrank ℝ E - finrank ℝ F] := by
  have hint : Integrable (fun x ↦ jacobianNormDet π x * h x) volume := by
    have hsm : AEStronglyMeasurable (fun x ↦ jacobianNormDet π x * h x) volume :=
      (measurable_jacobianNormDet π).aestronglyMeasurable.mul hh.1
    refine (hh.norm.const_mul ((K : ℝ) ^ finrank ℝ F)).mono' hsm
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (jacobianNormDet_nonneg π x)]
    exact mul_le_mul_of_nonneg_right (jacobianNormDet_le_of_lipschitz hπ x) (norm_nonneg _)
  have hint_swap : Integrable (fun x ↦ h x * jacobianNormDet π x) volume :=
    hint.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hint_smul : IntegrableOn (fun x ↦ (fderiv ℝ π x).adjoint.normDet • h x)
      Set.univ volume := by
    rw [IntegrableOn, Measure.restrict_univ]
    simpa only [smul_eq_mul, jacobianNormDet_def] using hint
  have hco := hπ.integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber
    hdim MeasurableSet.univ.nullMeasurableSet hh.1.restrict hint_smul
  refine ⟨hint_swap, ?_⟩
  simp only [Measure.restrict_univ, Set.univ_inter] at hco
  simpa only [smul_eq_mul, mul_comm, jacobianNormDet_def] using hco

/-- Unnormalized Hausdorff fiber measure on `G ⁻¹' {y}` weighted by `pPrior / JG` on the
regular differentiable locus. -/
def hausdorffFiberMeasure {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (pPrior : E → ℝ≥0∞) (G : E → F)
    (y : F) : Measure E :=
  (μHE[finrank ℝ E - finrank ℝ F].restrict
    (bellmanFiber G y ∩ {x | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x})).withDensity
    (fun x ↦ pPrior x / ENNReal.ofReal (jacobianNormDet G x))

/-- Normalizing constant `m(y)` for the Hausdorff conditional density (`eqn:hausdorff`). -/
def hausdorffNormalizingConst {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (pPrior : E → ℝ≥0∞) (G : E → F)
    (y : F) : ℝ≥0∞ :=
  hausdorffFiberMeasure pPrior G y Set.univ

/-- Normalized Hausdorff posterior probability measure `P'(· | G(θ) = y)` (`eqn:hausdorff`). -/
def hausdorffPosteriorMeasure {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (pPrior : E → ℝ≥0∞) (G : E → F)
    (y : F) : Measure E :=
  (hausdorffNormalizingConst pPrior G y)⁻¹ • hausdorffFiberMeasure pPrior G y

lemma hausdorffFiberMeasure_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (pPrior : E → ℝ≥0∞) (G : E → F)
    (y : F) {A : Set E} (hA : MeasurableSet A) :
    hausdorffFiberMeasure pPrior G y A =
      ∫⁻ x in A ∩ (bellmanFiber G y ∩ {x | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x}),
        pPrior x / ENNReal.ofReal (jacobianNormDet G x) ∂μHE[finrank ℝ E - finrank ℝ F] := by
  rw [hausdorffFiberMeasure, withDensity_apply _ hA, Measure.restrict_restrict hA]

lemma hausdorffNormalizingConst_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (pPrior : E → ℝ≥0∞) (G : E → F) (y : F) :
    hausdorffNormalizingConst pPrior G y =
      ∫⁻ x in bellmanFiber G y ∩ {x | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x},
        pPrior x / ENNReal.ofReal (jacobianNormDet G x) ∂μHE[finrank ℝ E - finrank ℝ F] := by
  simpa [hausdorffNormalizingConst] using hausdorffFiberMeasure_apply pPrior G y MeasurableSet.univ

lemma hausdorffPosteriorMeasure_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (pPrior : E → ℝ≥0∞) (G : E → F) (y : F) {A : Set E} (hA : MeasurableSet A) :
    hausdorffPosteriorMeasure pPrior G y A =
      (hausdorffNormalizingConst pPrior G y)⁻¹ *
        ∫⁻ x in A ∩ (bellmanFiber G y ∩ {x | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x}),
          pPrior x / ENNReal.ofReal (jacobianNormDet G x)
          ∂μHE[finrank ℝ E - finrank ℝ F] := by
  rw [hausdorffPosteriorMeasure, smul_apply, smul_eq_mul,
    hausdorffFiberMeasure_apply pPrior G y hA]

lemma isProbabilityMeasure_hausdorffPosteriorMeasure {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {pPrior : E → ℝ≥0∞} {G : E → F} {y : F}
    (hpos : hausdorffNormalizingConst pPrior G y ≠ 0)
    (hlt : hausdorffNormalizingConst pPrior G y < ⊤) :
    IsProbabilityMeasure (hausdorffPosteriorMeasure pPrior G y) := by
  refine ⟨?_⟩
  rw [hausdorffPosteriorMeasure, smul_apply, smul_eq_mul,
    ← hausdorffNormalizingConst, ENNReal.inv_mul_cancel hpos hlt.ne]

lemma hausdorffPosteriorMeasure_fiber_eq_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {pPrior : E → ℝ≥0∞} {G : E → F} (hG : Measurable G) {y : F}
    (hpos : hausdorffNormalizingConst pPrior G y ≠ 0)
    (hlt : hausdorffNormalizingConst pPrior G y < ⊤) :
    hausdorffPosteriorMeasure pPrior G y (G ⁻¹' {y}) = 1 := by
  have hm : MeasurableSet (G ⁻¹' {y}) := (measurableSet_singleton y).preimage hG
  rw [hausdorffPosteriorMeasure_apply pPrior G y hm]
  have hinter : G ⁻¹' {y} ∩
      (bellmanFiber G y ∩ {x | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x}) =
      bellmanFiber G y ∩ {x | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x} :=
    Set.inter_eq_right.2 Set.inter_subset_left
  rw [hinter, ← hausdorffNormalizingConst_eq, ENNReal.inv_mul_cancel hpos hlt.ne]

/-- Regular preimage locus `Γ := {y ∈ range G | G ⁻¹' {y} ∩ {DG exists} ⊆ {DG exists ∧ JG > 0}}`
(`appendix.tex:112`). -/
def bellmanRegularFibers {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (G : E → F) : Set F :=
  {y : F | y ∈ Set.range G ∧
    ∀ x ∈ G ⁻¹' {y}, DifferentiableAt ℝ G x → 0 < jacobianNormDet G x}

private lemma measurableSet_surjDerivLoc {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (G : E → F) :
    MeasurableSet {x : E | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x} :=
  (measurableSet_of_differentiableAt ℝ G).inter
    (measurableSet_Ioi.preimage (measurable_jacobianNormDet G))

private lemma bellmanRegularFibers_eq_image_diff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (G : E → F) :
    bellmanRegularFibers G = (G '' Set.univ) \ (G '' MeasureTheory.nonSurjDerivSet G) := by
  ext y
  simp only [bellmanRegularFibers, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_image,
    Set.image_univ, Set.mem_range, MeasureTheory.mem_nonSurjDerivSet, jacobianNormDet_pos_iff]
  constructor
  · rintro ⟨hy, hreg⟩
    refine ⟨hy, fun ⟨x, ⟨hx1, hx2⟩, hxy⟩ ↦ hx2 (hreg x hxy hx1)⟩
  · rintro ⟨hy, hno⟩
    refine ⟨hy, fun x hxy hd ↦ ?_⟩
    by_contra hns
    exact hno ⟨x, ⟨hd, hns⟩, hxy⟩

private lemma isSigmaCompact_inter_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) : IsSigmaCompact (K ∩ U) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense E
  have hDc_nat : Countable D := hDc.to_subtype
  let I : Set (D × ℕ) :=
    {p | Metric.closedBall (p.1 : E) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  have hcov : U = ⋃ p : I, Metric.closedBall ((p.1.1 : D) : E) (1 / ((p.1.2 : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hxU
      obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.1 hU x hxU
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < r / 2 by positivity)
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨d, hdD, hdx⟩ := Metric.mem_closure_iff.1 (hD x) _ hpos
      refine ⟨⟨⟨d, hdD⟩, k⟩, fun z hz ↦ hrU ?_, ?_⟩
      · have hzd : dist z d ≤ 1 / ((k : ℝ) + 1) := Metric.mem_closedBall.1 hz
        have hxd : dist d x < 1 / ((k : ℝ) + 1) := by simpa [dist_comm] using hdx
        have hzx : dist z x < r := by
          calc dist z x ≤ dist z d + dist d x := dist_triangle _ _ _
            _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add_of_le_of_lt hzd hxd
            _ < r := by linarith
        exact Metric.mem_ball.2 hzx
      · exact Metric.mem_closedBall.2 (by simpa [dist_comm] using hdx.le)
    · rintro ⟨⟨d, k⟩, hsub, hx⟩
      exact hsub hx
  have hun : K ∩ U = ⋃ p : I,
      K ∩ Metric.closedBall ((p.1.1 : D) : E) (1 / ((p.1.2 : ℝ) + 1)) := by
    rw [hcov, Set.inter_iUnion]
  rw [hun]
  exact isSigmaCompact_iUnion_of_isCompact _ fun p ↦
    hK.inter_right Metric.isClosed_closedBall

private lemma measurable_indicator_compact_fiber_setLIntegral {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {G : E → F} (hGc : Continuous G) {K : Set E} (hK : IsCompact K)
    {Ninf : Set F} (hNinf_meas : MeasurableSet Ninf)
    (hfin : ∀ y ∉ Ninf, μHE[finrank ℝ E - finrank ℝ F] (K ∩ G ⁻¹' {y}) < ⊤)
    {w : E → ℝ≥0∞} (hw : Measurable w) {A : Set E} (hA : MeasurableSet A) :
    Measurable ((Ninfᶜ).indicator
      (fun y : F ↦ ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), w x ∂μHE[finrank ℝ E - finrank ℝ F])) := by
  set d := finrank ℝ E - finrank ℝ F
  have hmeas_set : ∀ B : Set E, MeasurableSet B →
      Measurable ((Ninfᶜ).indicator
        (fun y : F ↦ μHE[d] ((K ∩ B) ∩ G ⁻¹' {y}))) := by
    intro B hB
    refine MeasurableSpace.induction_on_inter
      (C := fun B _ ↦ Measurable ((Ninfᶜ).indicator
        (fun y : F ↦ μHE[d] ((K ∩ B) ∩ G ⁻¹' {y}))))
      (s := {U : Set E | IsOpen U})
      BorelSpace.measurable_eq
      isPiSystem_isOpen
      ?_ ?_ ?_ ?_ B hB
    · simp
    · intro U hU
      have hsc : IsSigmaCompact (K ∩ U) := isSigmaCompact_inter_isOpen hK hU
      have hmU : Measurable fun y : F ↦ μHE[d] (K ∩ U ∩ G ⁻¹' {y}) := by
        simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def]
        exact (hsc.measurable_hausdorffMeasure_inter_preimage hGc.continuousOn
          (d : ℝ)).const_mul _
      exact hmU.indicator hNinf_meas.compl
    · intro S hS hSm
      have htop : Measurable ((Ninfᶜ).indicator
          (fun y : F ↦ μHE[d] (K ∩ G ⁻¹' {y}))) := by
        have hmK : Measurable fun y : F ↦ μHE[d] (K ∩ G ⁻¹' {y}) := by
          simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def]
          exact (hK.measurable_hausdorffMeasure_inter_preimage hGc.continuousOn
            (d : ℝ)).const_mul _
        exact hmK.indicator hNinf_meas.compl
      have heq : (Ninfᶜ).indicator (fun y : F ↦ μHE[d] ((K ∩ Sᶜ) ∩ G ⁻¹' {y})) =
          fun y ↦ (Ninfᶜ).indicator (fun y : F ↦ μHE[d] (K ∩ G ⁻¹' {y})) y -
            (Ninfᶜ).indicator (fun y : F ↦ μHE[d] ((K ∩ S) ∩ G ⁻¹' {y})) y := by
        ext y
        by_cases hy : y ∈ Ninf
        · have hyc : y ∉ Ninfᶜ := by simp [hy]
          simp [hyc]
        · have hyc : y ∈ Ninfᶜ := hy
          simp only [Set.indicator_of_mem hyc]
          have hdisj : Disjoint ((K ∩ S) ∩ G ⁻¹' {y}) ((K ∩ Sᶜ) ∩ G ⁻¹' {y}) :=
            Disjoint.mono Set.inter_subset_left Set.inter_subset_left
              (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right)
          have hmeas_S : MeasurableSet ((K ∩ S) ∩ G ⁻¹' {y}) :=
            (hK.isClosed.measurableSet.inter hS).inter
              ((measurableSet_singleton y).preimage hGc.measurable)
          have hmeas_Sc : MeasurableSet ((K ∩ Sᶜ) ∩ G ⁻¹' {y}) :=
            (hK.isClosed.measurableSet.inter hS.compl).inter
              ((measurableSet_singleton y).preimage hGc.measurable)
          have hun : (K ∩ G ⁻¹' {y}) = ((K ∩ S) ∩ G ⁻¹' {y}) ∪ ((K ∩ Sᶜ) ∩ G ⁻¹' {y}) := by
            ext x; by_cases hx : x ∈ S <;> simp [hx]
          have hsum : μHE[d] (K ∩ G ⁻¹' {y}) =
              μHE[d] ((K ∩ S) ∩ G ⁻¹' {y}) + μHE[d] ((K ∩ Sᶜ) ∩ G ⁻¹' {y}) := by
            conv_lhs => rw [hun]
            exact measure_union hdisj hmeas_Sc
          have hlt : μHE[d] ((K ∩ S) ∩ G ⁻¹' {y}) ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left))
              (hfin y hy)).ne
          refine ENNReal.eq_sub_of_add_eq hlt ?_
          rw [add_comm, ← hsum]
      rw [heq]
      exact htop.sub hSm
    · intro f hdisj hf_meas hf_ind
      have heq : (Ninfᶜ).indicator (fun y : F ↦ μHE[d] ((K ∩ ⋃ i, f i) ∩ G ⁻¹' {y})) =
          fun y ↦ ∑' i, (Ninfᶜ).indicator (fun y : F ↦ μHE[d] ((K ∩ f i) ∩ G ⁻¹' {y})) y := by
        ext y
        by_cases hy : y ∈ Ninf
        · have hyc : y ∉ Ninfᶜ := by simp [hy]
          simp [hyc]
        · have hyc : y ∈ Ninfᶜ := hy
          simp only [Set.indicator_of_mem hyc]
          have hun : (K ∩ ⋃ i, f i) ∩ G ⁻¹' {y} = ⋃ i, ((K ∩ f i) ∩ G ⁻¹' {y}) := by
            rw [Set.inter_iUnion, Set.iUnion_inter]
          rw [hun, measure_iUnion]
          · intro i j hij
            exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left
              (Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdisj hij))
          · intro i
            exact (hK.isClosed.measurableSet.inter (hf_meas i)).inter
              ((measurableSet_singleton y).preimage hGc.measurable)
      rw [heq]
      exact Measurable.tsum hf_ind
  refine Measurable.ennreal_induction
    (motive := fun w ↦ Measurable ((Ninfᶜ).indicator
      (fun y : F ↦ ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), w x ∂μHE[d]))) ?_ ?_ ?_ hw
  · intro c t ht
    have hcongr (y : F) : ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), t.indicator (fun _ ↦ c) x ∂μHE[d] =
        c * μHE[d] ((K ∩ (A ∩ t)) ∩ G ⁻¹' {y}) := by
      have hm_at : MeasurableSet (A ∩ t) := hA.inter ht
      have hm_fib : MeasurableSet (A ∩ (K ∩ G ⁻¹' {y})) :=
        hA.inter
          (hK.isClosed.measurableSet.inter ((measurableSet_singleton y).preimage hGc.measurable))
      rw [lintegral_indicator ht, Measure.restrict_restrict ht, lintegral_const,
        Measure.restrict_apply_univ]
      congr 2
      ext x; simp [and_assoc, and_comm]
    simp_rw [hcongr]
    have hind : (Ninfᶜ).indicator (fun y : F ↦ c * μHE[d] ((K ∩ (A ∩ t)) ∩ G ⁻¹' {y})) =
        fun y ↦ c * (Ninfᶜ).indicator (fun y : F ↦ μHE[d] ((K ∩ (A ∩ t)) ∩ G ⁻¹' {y})) y := by
      ext y; by_cases hy : y ∈ Ninfᶜ <;> simp [hy]
    rw [hind]
    exact (hmeas_set (A ∩ t) (hA.inter ht)).const_mul c
  · intro g h _ hg hh ihg ihh
    have heq : (Ninfᶜ).indicator (fun y : F ↦ ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), (g + h) x ∂μHE[d]) =
        fun y ↦ (Ninfᶜ).indicator (fun y : F ↦ ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), g x ∂μHE[d]) y +
          (Ninfᶜ).indicator (fun y : F ↦ ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), h x ∂μHE[d]) y := by
      ext y; by_cases hy : y ∈ Ninfᶜ <;> simp [hy, Pi.add_apply, lintegral_add_left hg]
    rw [heq]
    exact ihg.add ihh
  · intro g hg hmono ih
    have heq :
        (Ninfᶜ).indicator (fun y : F ↦ ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), ⨆ n, g n x ∂μHE[d]) =
        fun y ↦ ⨆ n,
          (Ninfᶜ).indicator (fun y : F ↦ ∫⁻ x in A ∩ (K ∩ G ⁻¹' {y}), g n x ∂μHE[d]) y := by
      ext y
      by_cases hy : y ∈ Ninfᶜ
      · simp [hy, lintegral_iSup hg hmono]
      · simp [hy]
    rw [heq]
    exact Measurable.iSup ih

/-- Diaconis–Ylvisaker splicing theorem (`appendix.tex:104-137`): when the prior assigns positive
probability to the regular preimage locus `Γ = bellmanRegularFibers G`, there is a regular
conditional probability `Pcond` for `(G, P)` equal `(P.map G).restrict Γ`-almost everywhere to
`hausdorffPosteriorMeasure pPrior G y`. -/
theorem hausdorffCondKernel_isRegularCondProb_on_locus {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {pPrior : E → ℝ≥0∞} (hpMeas : Measurable pPrior)
    (hP_prob : IsProbabilityMeasure (volume.withDensity pPrior))
    {K : ℝ≥0} {G : E → F} (hG_lip : LipschitzWith K G) (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hpos_locus : (volume.withDensity pPrior) (G ⁻¹' bellmanRegularFibers G) ≠ 0) :
    ∃ Pcond : F → Measure E,
      IsRegularCondProb G (volume.withDensity pPrior) Pcond ∧
        (∀ᵐ y ∂(((volume.withDensity pPrior).map G).restrict (bellmanRegularFibers G)),
          Pcond y = hausdorffPosteriorMeasure pPrior G y) := by
  classical
  have := hP_prob
  have : Nonempty E := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 := hP_prob.measure_univ
    rw [Set.univ_eq_empty_iff.2 hne, measure_empty] at h0
    exact zero_ne_one h0
  let P : Measure E := volume.withDensity pPrior
  let Q : Measure F := P.map G
  let μQ : Measure F := Q + (volume : Measure F)
  let d : ℕ := finrank ℝ E - finrank ℝ F
  let Γ := bellmanRegularFibers G
  let regSet : Set E := {x : E | DifferentiableAt ℝ G x ∧ 0 < jacobianNormDet G x}
  let diffSet : Set E := {x : E | DifferentiableAt ℝ G x}
  have hreg_meas : MeasurableSet regSet := measurableSet_surjDerivLoc G
  have hdiff_meas : MeasurableSet diffSet := measurableSet_of_differentiableAt ℝ G
  have hdiff_ae : volume diffSetᶜ = 0 := ae_iff.1 (hG_lip.ae_differentiableAt (μ := volume))
  -- Step 1: Analytic-set null-measurability of `Γ = bellmanRegularFibers G` under `Q + volume`.
  have hΓ_nm : NullMeasurableSet Γ μQ := by
    dsimp only [Γ]
    rw [bellmanRegularFibers_eq_image_diff]
    have h1 : AnalyticSet (G '' Set.univ) :=
      MeasurableSet.univ.analyticSet_image hG_lip.continuous.measurable
    have h2 : AnalyticSet (G '' nonSurjDerivSet G) :=
      (measurableSet_nonSurjDerivSet G).analyticSet_image hG_lip.continuous.measurable
    exact (h1.nullMeasurableSet _).diff (h2.nullMeasurableSet _)
  obtain ⟨Γ₀, hΓ₀_sub, hΓ₀_meas, hΓ₀_ae⟩ := hΓ_nm.exists_measurable_subset_ae_eq
  obtain ⟨Γ₁, hΓ₁_sup, hΓ₁_meas, hΓ₁_ae⟩ := hΓ_nm.exists_measurable_superset_ae_eq
  have hΓ_diff_Q_meas : Q (Γ₁ \ Γ₀) = 0 := by
    have hsum1 : μQ (Γ₁ \ Γ) = 0 := (ae_eq_set.1 hΓ₁_ae).1
    have hsum2 : μQ (Γ \ Γ₀) = 0 := (ae_eq_set.1 hΓ₀_ae).2
    have hsub : Γ₁ \ Γ₀ ⊆ (Γ₁ \ Γ) ∪ (Γ \ Γ₀) := fun y hy ↦ by
      by_cases hyΓ : y ∈ Γ
      · exact Or.inr ⟨hyΓ, hy.2⟩
      · exact Or.inl ⟨hy.1, hyΓ⟩
    have hsum : μQ (Γ₁ \ Γ₀) = 0 :=
      measure_mono_null hsub (measure_union_null hsum1 hsum2)
    dsimp only [μQ] at hsum
    rw [add_apply] at hsum
    exact (add_eq_zero.1 hsum).1
  have hP_Γ₀_pos : P (G ⁻¹' Γ₀) ≠ 0 := by
    intro h0
    apply hpos_locus
    have hsub : G ⁻¹' Γ ⊆ G ⁻¹' Γ₀ ∪ G ⁻¹' (Γ₁ \ Γ₀) := fun x hx ↦ by
      by_cases hx0 : G x ∈ Γ₀
      · exact Or.inl hx0
      · exact Or.inr ⟨hΓ₁_sup hx, hx0⟩
    refine measure_mono_null hsub (measure_union_null h0 ?_)
    rwa [← Measure.map_apply hG_lip.continuous.measurable (hΓ₁_meas.diff hΓ₀_meas)]
  -- Step 2: `IsSigmaCompact` core `S₀ ⊆ diffSet` with `volume (diffSet \ S₀) = 0`.
  obtain ⟨S₀, hS₀_sub, hS₀_sc, hS₀_ae⟩ :=
    (hdiff_meas.nullMeasurableSet (μ := volume)).exists_isSigmaCompact_subset_ae_eq
  obtain ⟨Kc, hKc_comp, hS₀_eq⟩ := hS₀_sc
  let Kseq : ℕ → Set E := Set.accumulate Kc
  have hKseq_comp (k : ℕ) : IsCompact (Kseq k) := isCompact_accumulate hKc_comp k
  have hKseq_mono : Monotone Kseq := Set.monotone_accumulate
  have hKseq_eq : ⋃ k, Kseq k = S₀ := by rw [Set.iUnion_accumulate, hS₀_eq]
  have hS₀_diff_null : volume (diffSet \ S₀) = 0 := (ae_eq_set.1 hS₀_ae).2
  -- Step 3: Borel `volume`-null set `N_null` outside which `Kseq k` fibers are finite
  -- and `(diffSet \ S₀)` fibers are `μHE[d]`-null.
  let BadInf (k : ℕ) : Set F := {y : F | μHE[d] (Kseq k ∩ G ⁻¹' {y}) = ⊤}
  have hKseq_fib_meas (k : ℕ) : Measurable fun y : F ↦ μHE[d] (Kseq k ∩ G ⁻¹' {y}) := by
    simp_rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def]
    exact ((hKseq_comp k).measurable_hausdorffMeasure_inter_preimage
      hG_lip.continuous.continuousOn _).const_mul _
  have hBadInf_meas (k : ℕ) : MeasurableSet (BadInf k) :=
    (measurableSet_singleton ⊤).preimage (hKseq_fib_meas k)
  have hBadInf_vol (k : ℕ) : volume (BadInf k) = 0 := by
    have hint_k :=
      hG_lip.lintegral_normDet_adjoint_fderiv_eq_lintegral_euclideanHausdorffMeasure_fiber
        hdim (hKseq_comp k).isClosed.measurableSet.nullMeasurableSet
    have hlt : ∫⁻ y : F, μHE[d] (Kseq k ∩ G ⁻¹' {y}) < ⊤ := by
      rw [← hint_k]
      have hle : ∫⁻ x in Kseq k, ENNReal.ofReal (fderiv ℝ G x).adjoint.normDet ≤
          ENNReal.ofReal ((K : ℝ) ^ finrank ℝ F) * volume (Kseq k) := by
        calc ∫⁻ x in Kseq k, ENNReal.ofReal (fderiv ℝ G x).adjoint.normDet
            ≤ ∫⁻ _ in Kseq k, ENNReal.ofReal ((K : ℝ) ^ finrank ℝ F) :=
              setLIntegral_mono' (hKseq_comp k).isClosed.measurableSet fun x _ ↦
                ENNReal.ofReal_le_ofReal (by
                  simpa only [jacobianNormDet_def] using jacobianNormDet_le_of_lipschitz hG_lip x)
          _ = ENNReal.ofReal ((K : ℝ) ^ finrank ℝ F) * volume (Kseq k) := by
              rw [lintegral_const, Measure.restrict_apply_univ]
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hKseq_comp k).measure_lt_top)
    have hae_lt : ∀ᵐ y : F, μHE[d] (Kseq k ∩ G ⁻¹' {y}) < ⊤ :=
      ae_lt_top' (hKseq_fib_meas k).aemeasurable hlt.ne
    have hbad : ∀ᵐ y : F, y ∉ BadInf k := hae_lt.mono fun y hy hmem ↦ hy.ne hmem
    exact measure_mono_null (fun y hy ↦ not_not.2 hy) (ae_iff.1 hbad)
  let Ninf : Set F := ⋃ k : ℕ, BadInf k
  have hNinf_meas : MeasurableSet Ninf := MeasurableSet.iUnion hBadInf_meas
  have hNinf_vol : volume Ninf = 0 := measure_iUnion_null hBadInf_vol
  have hae_diff_fib : ∀ᵐ y : F, μHE[d] ((diffSet \ S₀) ∩ G ⁻¹' {y}) = 0 := by
    have hnull : μHE[finrank ℝ F + d] (diffSet \ S₀) = 0 := by
      rw [Nat.add_sub_of_le hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact hS₀_diff_null
    exact _root_.LipschitzOnWith.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero
      volume hG_lip.lipschitzOnWith hnull
  let BadDiff : Set F := {y : F | μHE[d] ((diffSet \ S₀) ∩ G ⁻¹' {y}) ≠ 0}
  have hBadDiff_vol : volume BadDiff = 0 := ae_iff.1 (by simpa [BadDiff] using hae_diff_fib)
  let Ndiff : Set F := toMeasurable volume BadDiff
  have hNdiff_meas : MeasurableSet Ndiff := measurableSet_toMeasurable volume BadDiff
  have hNdiff_vol : volume Ndiff = 0 := (measure_toMeasurable BadDiff).trans hBadDiff_vol
  let Nnull : Set F := Ninf ∪ Ndiff
  have hNnull_meas : MeasurableSet Nnull := hNinf_meas.union hNdiff_meas
  have hNnull_vol : volume Nnull = 0 := measure_union_null hNinf_vol hNdiff_vol
  -- Step 4: Coarea identity on `Γ₀`: for any measurable `A : Set E`, `B : Set F`,
  -- `P (A ∩ G ⁻¹' (Γ₀ ∩ B)) = ∫⁻ y in Γ₀ ∩ B, hausdorffFiberMeasure pPrior G y A ∂volume`.
  let w : E → ℝ≥0∞ := fun x ↦ pPrior x / ENNReal.ofReal (jacobianNormDet G x)
  have hw_meas : Measurable w :=
    hpMeas.div (ENNReal.measurable_ofReal.comp (measurable_jacobianNormDet G))
  have hcoarea_fib (A : Set E) (hA : MeasurableSet A) (B : Set F) (hB : MeasurableSet B) :
      P (A ∩ G ⁻¹' (Γ₀ ∩ B)) =
        ∫⁻ y in Γ₀ ∩ B, hausdorffFiberMeasure pPrior G y A ∂volume := by
    let s : Set E := regSet ∩ G ⁻¹' Γ₀
    have hs_meas : MeasurableSet s :=
      hreg_meas.inter (hΓ₀_meas.preimage hG_lip.continuous.measurable)
    let g : E → ℝ≥0∞ := (A ∩ G ⁻¹' B).indicator w
    have hg_meas : Measurable g :=
      hw_meas.indicator (hA.inter (hB.preimage hG_lip.continuous.measurable))
    have hco := hG_lip.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      hdim hs_meas.nullMeasurableSet hg_meas
    have hlhs : ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).adjoint.normDet * g x =
        P (A ∩ G ⁻¹' (Γ₀ ∩ B)) := by
      have hm_set : MeasurableSet (A ∩ G ⁻¹' (Γ₀ ∩ B)) :=
        hA.inter ((hΓ₀_meas.inter hB).preimage hG_lip.continuous.measurable)
      have hsub_m : MeasurableSet (A ∩ G ⁻¹' B) :=
        hA.inter (hB.preimage hG_lip.continuous.measurable)
      have hl1 : ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ G x).adjoint.normDet * g x =
          ∫⁻ x in s ∩ (A ∩ G ⁻¹' B), pPrior x := by
        have hmul_ind : (fun x ↦ ENNReal.ofReal (fderiv ℝ G x).adjoint.normDet * g x) =
            (A ∩ G ⁻¹' B).indicator
              (fun x ↦ ENNReal.ofReal (fderiv ℝ G x).adjoint.normDet * w x) := by
          ext x; by_cases hx : x ∈ A ∩ G ⁻¹' B <;> simp [g, hx]
        rw [hmul_ind, setLIntegral_indicator hsub_m, inter_comm]
        refine setLIntegral_congr_fun (hs_meas.inter hsub_m) fun x hx ↦ ?_
        have hJ_pos : 0 < jacobianNormDet G x := hx.1.1.2
        have hJ_ne0 : ENNReal.ofReal (jacobianNormDet G x) ≠ 0 :=
          (ENNReal.ofReal_pos.2 hJ_pos).ne'
        simp only [jacobianNormDet_def] at hJ_ne0
        dsimp only [w]
        rw [jacobianNormDet_def, ENNReal.mul_div_cancel hJ_ne0 ENNReal.ofReal_ne_top]
      rw [hl1, show P (A ∩ G ⁻¹' (Γ₀ ∩ B)) = ∫⁻ x in A ∩ G ⁻¹' (Γ₀ ∩ B), pPrior x from
        withDensity_apply pPrior hm_set]
      refine setLIntegral_congr (ae_eq_set.2 ⟨?_, ?_⟩)
      · refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) measure_empty
        exact False.elim (hx2 ⟨hx1.2.1, Set.mem_preimage.2 ⟨hx1.1.2, hx1.2.2⟩⟩)
      · refine measure_mono_null (fun x ⟨⟨hxA, hxΓB⟩, hxs⟩ ↦ ?_) hdiff_ae
        intro hxd
        apply hxs
        exact ⟨⟨⟨hxd, (hΓ₀_sub hxΓB.1).2 x (rfl : G x = G x) hxd⟩, hxΓB.1⟩, hxA, hxΓB.2⟩
    have hrhs : (∫⁻ y : F, ∫⁻ x in s ∩ G ⁻¹' {y}, g x ∂μHE[d]) =
        ∫⁻ y in Γ₀ ∩ B, hausdorffFiberMeasure pPrior G y A ∂volume := by
      rw [← lintegral_indicator (hΓ₀_meas.inter hB)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Γ₀ ∩ B
      · rw [Set.indicator_of_mem hy, hausdorffFiberMeasure_apply pPrior G y hA]
        have hs_eq : s ∩ G ⁻¹' {y} = bellmanFiber G y ∩ regSet := by
          ext x
          simp only [s, bellmanFiber, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨hxr, _⟩, hxy⟩ ↦ ⟨hxy, hxr⟩,
            fun ⟨hxy, hxr⟩ ↦ ⟨⟨hxr, Set.mem_preimage.2 (by rw [hxy]; exact hy.1)⟩, hxy⟩⟩
        rw [hs_eq]
        have hsub_m : MeasurableSet (A ∩ G ⁻¹' B) :=
          hA.inter (hB.preimage hG_lip.continuous.measurable)
        have hg_ind : ∫⁻ x in bellmanFiber G y ∩ regSet, g x ∂μHE[d] =
            ∫⁻ x in (A ∩ G ⁻¹' B) ∩ (bellmanFiber G y ∩ regSet), w x ∂μHE[d] := by
          dsimp only [g]
          rw [setLIntegral_indicator hsub_m, inter_comm]
        have heq_set : (A ∩ G ⁻¹' B) ∩ (bellmanFiber G y ∩ regSet) =
            A ∩ (bellmanFiber G y ∩ regSet) := by
          ext x
          simp only [bellmanFiber, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨hxA, _⟩, hxy, hxr⟩ ↦ ⟨hxA, hxy, hxr⟩,
            fun ⟨hxA, hxy, hxr⟩ ↦ ⟨⟨hxA, Set.mem_preimage.2 (by rw [hxy]; exact hy.2)⟩,
              hxy, hxr⟩⟩
        rw [hg_ind, heq_set]
      · rw [Set.indicator_of_notMem hy]
        by_cases hyΓ : y ∈ Γ₀
        · have hyB : y ∉ B := fun h ↦ hy ⟨hyΓ, h⟩
          have hs_y_m : MeasurableSet (s ∩ G ⁻¹' {y}) :=
            hs_meas.inter ((measurableSet_singleton y).preimage hG_lip.continuous.measurable)
          have h0 : ∀ x ∈ s ∩ G ⁻¹' {y}, g x = 0 := by
            intro x hx
            have hnot : x ∉ A ∩ G ⁻¹' B := fun h ↦
              hyB (by rw [← show G x = y from hx.2]; exact h.2)
            simp [g, hnot]
          rw [setLIntegral_congr_fun hs_y_m h0, lintegral_zero]
        · have hemp : s ∩ G ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
            hyΓ (by rw [← show G x = y from hx.2]; exact hx.1.2)
          rw [hemp, setLIntegral_empty]
    rw [← hlhs, hco, hrhs]
  -- Step 5: Exact Borel measurability of `hausdorffFiberMeasure` on `Γ₀ \ Nnull`.
  have hfib_borel_meas (A : Set E) (hA : MeasurableSet A) :
      Measurable ((Γ₀ \ Nnull).indicator (fun y : F ↦ hausdorffFiberMeasure pPrior G y A)) := by
    have hK_meas (k : ℕ) : Measurable ((Ninfᶜ).indicator
        (fun y : F ↦ ∫⁻ x in A ∩ (Kseq k ∩ G ⁻¹' {y}), w x ∂μHE[d])) :=
      measurable_indicator_compact_fiber_setLIntegral hG_lip.continuous (hKseq_comp k)
        hNinf_meas (fun y hy ↦ by
          by_contra hnot
          apply hy
          exact Set.mem_iUnion.2 ⟨k, top_le_iff.1 (not_lt.1 hnot)⟩) hw_meas hA
    have hS0_meas : Measurable ((Nnullᶜ).indicator
        (fun y : F ↦ ∫⁻ x in A ∩ (S₀ ∩ G ⁻¹' {y}), w x ∂μHE[d])) := by
      have hsup : ∀ y : F,
          (∫⁻ x in A ∩ (S₀ ∩ G ⁻¹' {y}), w x ∂μHE[d]) =
            ⨆ k : ℕ, ∫⁻ x in A ∩ (Kseq k ∩ G ⁻¹' {y}), w x ∂μHE[d] := by
        intro y
        have hfib_m (k : ℕ) : MeasurableSet (A ∩ (Kseq k ∩ G ⁻¹' {y})) :=
          hA.inter ((hKseq_comp k).isClosed.measurableSet.inter
            ((measurableSet_singleton y).preimage hG_lip.continuous.measurable))
        have hun : A ∩ (S₀ ∩ G ⁻¹' {y}) = ⋃ k : ℕ, A ∩ (Kseq k ∩ G ⁻¹' {y}) := by
          rw [← hKseq_eq, Set.iUnion_inter, Set.inter_iUnion]
        have hm_un : MeasurableSet (A ∩ (S₀ ∩ G ⁻¹' {y})) := by rw [hun]; exact .iUnion hfib_m
        rw [← lintegral_indicator hm_un]
        have hind_eq : (A ∩ (S₀ ∩ G ⁻¹' {y})).indicator w =
            ⨆ k : ℕ, (A ∩ (Kseq k ∩ G ⁻¹' {y})).indicator w := by
          ext x
          rw [iSup_apply]
          by_cases hx : x ∈ A ∩ (S₀ ∩ G ⁻¹' {y})
          · rw [Set.indicator_of_mem hx]
            rw [hun] at hx
            obtain ⟨k0, hk0⟩ := Set.mem_iUnion.1 hx
            refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
            · refine le_iSup_of_le k0 ?_
              rw [Set.indicator_of_mem hk0]
            · by_cases hk : x ∈ A ∩ (Kseq k ∩ G ⁻¹' {y})
              · rw [Set.indicator_of_mem hk]
              · rw [Set.indicator_of_notMem hk]; exact bot_le
          · rw [Set.indicator_of_notMem hx]
            symm
            rw [ENNReal.iSup_eq_zero]
            intro k
            have hxk : x ∉ A ∩ (Kseq k ∩ G ⁻¹' {y}) :=
              fun h ↦ hx (hun ▸ Set.mem_iUnion.2 ⟨k, h⟩)
            rw [Set.indicator_of_notMem hxk]
        rw [hind_eq]
        simp_rw [iSup_apply]
        rw [lintegral_iSup]
        · refine iSup_congr fun k ↦ ?_
          rw [lintegral_indicator (hfib_m k)]
        · exact fun k ↦ hw_meas.indicator (hfib_m k)
        · intro k₁ k₂ hk x
          by_cases hx : x ∈ A ∩ (Kseq k₁ ∩ G ⁻¹' {y})
          · have hx2 : x ∈ A ∩ (Kseq k₂ ∩ G ⁻¹' {y}) :=
              ⟨hx.1, hKseq_mono hk hx.2.1, hx.2.2⟩
            simp [hx, hx2]
          · simp [hx]
      have h_iSup : (Nnullᶜ).indicator
          (fun y : F ↦ ∫⁻ x in A ∩ (S₀ ∩ G ⁻¹' {y}), w x ∂μHE[d]) =
          fun y ↦ ⨆ k : ℕ, (Ndiffᶜ).indicator
            ((Ninfᶜ).indicator (fun y : F ↦
              ∫⁻ x in A ∩ (Kseq k ∩ G ⁻¹' {y}), w x ∂μHE[d])) y := by
        ext y
        by_cases hy : y ∈ Nnull
        · have hyn : y ∉ Nnullᶜ := by simp [hy]
          simp only [Set.indicator_of_notMem hyn]
          rcases hy with hy1 | hy2
          · symm; simp [Set.indicator_of_notMem (by simpa using hy1 : y ∉ Ninfᶜ)]
          · symm; simp [Set.indicator_of_notMem (by simpa using hy2 : y ∉ Ndiffᶜ)]
        · have hyn : y ∈ Nnullᶜ := hy
          have hy1 : y ∈ Ninfᶜ := fun h ↦ hy (Or.inl h)
          have hy2 : y ∈ Ndiffᶜ := fun h ↦ hy (Or.inr h)
          simp [hyn, hy1, hy2, hsup y]
      rw [h_iSup]
      exact Measurable.iSup fun k ↦ (hK_meas k).indicator hNdiff_meas.compl
    have heq_Γ : (Γ₀ \ Nnull).indicator (fun y : F ↦ hausdorffFiberMeasure pPrior G y A) =
        (Γ₀ \ Nnull).indicator
          ((Nnullᶜ).indicator (fun y : F ↦ ∫⁻ x in A ∩ (S₀ ∩ G ⁻¹' {y}), w x ∂μHE[d])) := by
      ext y
      by_cases hy : y ∈ Γ₀ \ Nnull
      · have hyΓ : y ∈ Γ₀ := hy.1
        have hyN : y ∉ Nnull := hy.2
        have hyn : y ∈ Nnullᶜ := hyN
        simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hyn]
        rw [hausdorffFiberMeasure_apply pPrior G y hA]
        have hy_diff : μHE[d] ((diffSet \ S₀) ∩ G ⁻¹' {y}) = 0 := by
          by_contra hne
          exact hyN (Or.inr (subset_toMeasurable volume BadDiff hne))
        have hreg_eq : (bellmanFiber G y ∩ regSet) = (bellmanFiber G y ∩ diffSet) := by
          ext x
          simp only [bellmanFiber, regSet, diffSet, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hx, hd, _⟩ ↦ ⟨hx, hd⟩,
            fun ⟨hx, hd⟩ ↦ ⟨hx, hd, (hΓ₀_sub hyΓ).2 x hx hd⟩⟩
        rw [hreg_eq]
        have hrest : μHE[d].restrict (A ∩ (bellmanFiber G y ∩ diffSet)) =
            μHE[d].restrict (A ∩ (S₀ ∩ G ⁻¹' {y})) := by
          refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
          · refine measure_mono_null (t := (diffSet \ S₀) ∩ G ⁻¹' {y}) ?_ hy_diff
            intro x ⟨⟨hxA, hxG, hxd⟩, hxnot⟩
            exact ⟨⟨hxd, fun hxs ↦ hxnot ⟨hxA, hxs, hxG⟩⟩, hxG⟩
          · refine measure_mono_null (t := ∅) ?_ measure_empty
            intro x ⟨⟨hxA, hxS, hxG⟩, hxnot⟩
            exact hxnot ⟨hxA, hxG, hS₀_sub hxS⟩
        rw [hrest]
      · simp [hy]
    rw [heq_Γ]
    exact hS0_meas.indicator (hΓ₀_meas.diff hNnull_meas)
  -- Step 6: Good positive-finite locus `Γ_m ⊆ Γ₀ \ Nnull` with `P (G ⁻¹' (Γ₀ \ Γ_m)) = 0`.
  let mFun : F → ℝ≥0∞ :=
    (Γ₀ \ Nnull).indicator (hausdorffNormalizingConst pPrior G)
  have hmFun_meas : Measurable mFun := hfib_borel_meas Set.univ MeasurableSet.univ
  let Γ_m : Set F :=
    (Γ₀ \ Nnull) ∩ mFun ⁻¹' Set.Ioo 0 ⊤
  have hΓ_m_meas : MeasurableSet Γ_m :=
    (hΓ₀_meas.diff hNnull_meas).inter (measurableSet_Ioo.preimage hmFun_meas)
  have hΓ_m_sub : Γ_m ⊆ Γ₀ := Set.inter_subset_left.trans Set.sdiff_subset
  have hP_Γ₀_diff_Γ_m : P (G ⁻¹' (Γ₀ \ Γ_m)) = 0 := by
    let Z₀ : Set F := {y ∈ Γ₀ \ Nnull | hausdorffNormalizingConst pPrior G y = 0}
    let Ztop : Set F := {y ∈ Γ₀ \ Nnull | hausdorffNormalizingConst pPrior G y = ⊤}
    have hZ₀_meas : MeasurableSet Z₀ := by
      have : Z₀ = (Γ₀ \ Nnull) ∩ mFun ⁻¹' {0} := by
        ext y
        simp only [Z₀, mFun, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [Set.indicator_of_mem h1, h2]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [Set.indicator_of_mem h1] at h2⟩⟩
      rw [this]
      exact (hΓ₀_meas.diff hNnull_meas).inter ((measurableSet_singleton 0).preimage hmFun_meas)
    have hZtop_meas : MeasurableSet Ztop := by
      have : Ztop = (Γ₀ \ Nnull) ∩ mFun ⁻¹' {⊤} := by
        ext y
        simp only [Ztop, mFun, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [Set.indicator_of_mem h1, h2]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [Set.indicator_of_mem h1] at h2⟩⟩
      rw [this]
      exact (hΓ₀_meas.diff hNnull_meas).inter ((measurableSet_singleton ⊤).preimage hmFun_meas)
    have hsub : Γ₀ \ Γ_m ⊆ (Γ₀ ∩ Nnull) ∪ Z₀ ∪ Ztop := by
      intro y ⟨hyΓ, hynm⟩
      by_cases hyN : y ∈ Nnull
      · exact Or.inl (Or.inl ⟨hyΓ, hyN⟩)
      · have hy' : y ∈ Γ₀ \ Nnull := ⟨hyΓ, hyN⟩
        have hm_not : mFun y ∉ Set.Ioo 0 ⊤ := fun h ↦ hynm ⟨hy', h⟩
        simp only [mFun, Set.indicator_of_mem hy', Set.mem_Ioo, not_and_or, not_lt,
          nonpos_iff_eq_zero, top_le_iff] at hm_not
        rcases hm_not with h0 | htop
        · exact Or.inl (Or.inr ⟨hy', h0⟩)
        · exact Or.inr ⟨hy', htop⟩
    have hN_null_P : P (G ⁻¹' (Γ₀ ∩ Nnull)) = 0 := by
      have h0 := hcoarea_fib Set.univ MeasurableSet.univ Nnull hNnull_meas
      rw [Set.univ_inter] at h0
      rw [h0]
      exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_right hNnull_vol)
    have hZ₀_P : P (G ⁻¹' Z₀) = 0 := by
      have heq : Γ₀ ∩ Z₀ = Z₀ := Set.inter_eq_right.2 (fun _ h ↦ h.1.1)
      have h1 := hcoarea_fib Set.univ MeasurableSet.univ Z₀ hZ₀_meas
      rw [Set.univ_inter, heq] at h1
      rw [h1]
      exact (setLIntegral_congr_fun hZ₀_meas fun y hy ↦ hy.2).trans lintegral_zero
    have hZtop_vol : volume Ztop = 0 := by
      have heq : Γ₀ ∩ Ztop = Ztop := Set.inter_eq_right.2 (fun _ h ↦ h.1.1)
      have h1 := hcoarea_fib Set.univ MeasurableSet.univ Ztop hZtop_meas
      rw [Set.univ_inter, heq] at h1
      have htop_int : ∫⁻ _ in Ztop, (⊤ : ℝ≥0∞) ∂volume = P (G ⁻¹' Ztop) := by
        rw [h1]
        refine setLIntegral_congr_fun hZtop_meas fun y hy ↦ hy.2.symm
      rw [lintegral_const, Measure.restrict_apply_univ] at htop_int
      by_contra hne
      have hmul : ⊤ * volume Ztop = ⊤ := ENNReal.top_mul hne
      rw [hmul] at htop_int
      exact measure_ne_top P _ htop_int.symm
    have hZtop_P : P (G ⁻¹' Ztop) = 0 := by
      have heq : Γ₀ ∩ Ztop = Ztop := Set.inter_eq_right.2 (fun _ h ↦ h.1.1)
      have h1 := hcoarea_fib Set.univ MeasurableSet.univ Ztop hZtop_meas
      rw [Set.univ_inter, heq] at h1
      rw [h1]
      exact setLIntegral_measure_zero _ _ hZtop_vol
    refine measure_mono_null (Set.preimage_mono hsub) ?_
    rw [Set.preimage_union, Set.preimage_union]
    exact measure_union_null (measure_union_null hN_null_P hZ₀_P) hZtop_P
  -- Step 7: Build regular conditional probability `PbarCond` for `Pbar` and splice via Lemma 3.
  let x₀ : E := Classical.arbitrary E
  let PbarCond : F → Measure E := fun y ↦
    if y ∈ Γ_m then hausdorffPosteriorMeasure pPrior G y else Measure.dirac x₀
  let c : ℝ≥0∞ := P (G ⁻¹' Γ₀)
  let Pbar : Measure E := c⁻¹ • P.restrict (G ⁻¹' Γ₀)
  have hc_lt : c < ⊤ := measure_lt_top P _
  have hPbar_prob : IsProbabilityMeasure Pbar := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hP_Γ₀_pos hc_lt.ne]
  have hPbar_rcp : IsRegularCondProb G Pbar PbarCond := by
    refine ⟨fun y ↦ ?_, ?_, fun A hA ↦ ?_⟩
    · by_cases hy : y ∈ Γ_m
      · simp only [PbarCond, hy, ↓reduceIte]
        have hm_eq : mFun y = hausdorffNormalizingConst pPrior G y :=
          Set.indicator_of_mem hy.1 _
        exact isProbabilityMeasure_hausdorffPosteriorMeasure
          (hm_eq ▸ hy.2.1.ne') (hm_eq ▸ hy.2.2)
      · simp only [PbarCond, hy, ↓reduceIte]
        infer_instance
    · refine ⟨Γ_mᶜ, hΓ_m_meas.compl, ?_, fun y hy ↦ ?_⟩
      · have hy_c : Pbar (G ⁻¹' Γ_mᶜ) = c⁻¹ * P (G ⁻¹' (Γ₀ ∩ Γ_mᶜ)) := by
          rw [smul_apply, smul_eq_mul,
            Measure.restrict_apply (hΓ_m_meas.compl.preimage hG_lip.continuous.measurable),
            Set.inter_comm, ← Set.preimage_inter]
        rw [hy_c, show Γ₀ ∩ Γ_mᶜ = Γ₀ \ Γ_m from rfl, hP_Γ₀_diff_Γ_m, mul_zero]
      · have hy' : y ∈ Γ_m := by simpa using hy
        simp only [PbarCond, hy', ↓reduceIte]
        have hm_eq : mFun y = hausdorffNormalizingConst pPrior G y :=
          Set.indicator_of_mem hy'.1 _
        exact hausdorffPosteriorMeasure_fiber_eq_one hG_lip.continuous.measurable
          (hm_eq ▸ hy'.2.1.ne') (hm_eq ▸ hy'.2.2)
    · have hm_post : Measurable (fun y : F ↦ PbarCond y A) := by
        have hm1 : Measurable (fun y : F ↦
            ((Γ₀ \ Nnull).indicator (hausdorffNormalizingConst pPrior G) y)⁻¹ *
              (Γ₀ \ Nnull).indicator (fun z ↦ hausdorffFiberMeasure pPrior G z A) y) :=
          hmFun_meas.inv.mul (hfib_borel_meas A hA)
        have hm_eq : (fun y : F ↦ PbarCond y A) = fun y : F ↦
            if y ∈ Γ_m then
              ((Γ₀ \ Nnull).indicator (hausdorffNormalizingConst pPrior G) y)⁻¹ *
                (Γ₀ \ Nnull).indicator (fun z ↦ hausdorffFiberMeasure pPrior G z A) y
            else (Measure.dirac x₀) A := by
          ext y
          by_cases hy : y ∈ Γ_m
          · simp [PbarCond, hy, hy.1, hausdorffPosteriorMeasure]
          · simp [PbarCond, hy]
        rw [hm_eq]
        exact Measurable.ite hΓ_m_meas hm1 measurable_const
      refine ⟨hm_post, ?_⟩
      let mBar : F → ℝ≥0∞ :=
        Γ_m.indicator (fun y ↦ c⁻¹ * hausdorffNormalizingConst pPrior G y)
      have hmBar_meas : Measurable mBar := by
        have hm_eq : mBar = Γ_m.indicator (fun y ↦ c⁻¹ * mFun y) := by
          ext y
          by_cases hy : y ∈ Γ_m
          · simp [mBar, mFun, hy, hy.1]
          · simp [mBar, hy]
        rw [hm_eq]
        exact (hmFun_meas.const_mul c⁻¹).indicator hΓ_m_meas
      have hQbar_eq : Pbar.map G = volume.withDensity mBar := by
        ext C hC
        have hΓ₀C : P (G ⁻¹' (Γ₀ ∩ C)) = P (G ⁻¹' (Γ_m ∩ C)) := by
          refine le_antisymm ?_ (measure_mono (Set.preimage_mono
            (Set.inter_subset_inter_left C hΓ_m_sub)))
          have hsub : Γ₀ ∩ C ⊆ (Γ_m ∩ C) ∪ (Γ₀ \ Γ_m) := fun y ⟨hy1, hy2⟩ ↦ by
            by_cases hym : y ∈ Γ_m
            · exact Or.inl ⟨hym, hy2⟩
            · exact Or.inr ⟨hy1, hym⟩
          calc P (G ⁻¹' (Γ₀ ∩ C))
              ≤ P (G ⁻¹' (Γ_m ∩ C) ∪ G ⁻¹' (Γ₀ \ Γ_m)) := measure_mono (Set.preimage_mono hsub)
            _ ≤ P (G ⁻¹' (Γ_m ∩ C)) + P (G ⁻¹' (Γ₀ \ Γ_m)) := measure_union_le _ _
            _ = P (G ⁻¹' (Γ_m ∩ C)) := by rw [hP_Γ₀_diff_Γ_m, add_zero]
        rw [Measure.map_apply hG_lip.continuous.measurable hC,
          smul_apply, smul_eq_mul,
          Measure.restrict_apply (hC.preimage hG_lip.continuous.measurable),
          Set.inter_comm, ← Set.preimage_inter, hΓ₀C,
          withDensity_apply mBar hC]
        have hco_C := hcoarea_fib Set.univ MeasurableSet.univ (Γ_m ∩ C) (hΓ_m_meas.inter hC)
        rw [Set.univ_inter, Set.inter_eq_right.2 (Set.inter_subset_left.trans hΓ_m_sub)] at hco_C
        rw [hco_C, ← lintegral_const_mul' c⁻¹ _ (ENNReal.inv_ne_top.2 hP_Γ₀_pos),
          ← lintegral_indicator (hΓ_m_meas.inter hC), ← lintegral_indicator hC]
        refine lintegral_congr fun y ↦ ?_
        by_cases hyC : y ∈ C
        · by_cases hyΓ : y ∈ Γ_m
          · simp [mBar, hyC, hyΓ, hausdorffNormalizingConst]
          · simp [mBar, hyC, hyΓ]
        · simp [mBar, hyC]
      rw [hQbar_eq, lintegral_withDensity_eq_lintegral_mul volume hmBar_meas hm_post]
      have hPbar_A : Pbar A = c⁻¹ * P (A ∩ G ⁻¹' Γ_m) := by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA]
        congr 1
        refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right A
          (Set.preimage_mono hΓ_m_sub)))
        have hsub : A ∩ G ⁻¹' Γ₀ ⊆ (A ∩ G ⁻¹' Γ_m) ∪ G ⁻¹' (Γ₀ \ Γ_m) := fun x ⟨hxA, hxΓ⟩ ↦ by
          by_cases hxm : G x ∈ Γ_m
          · exact Or.inl ⟨hxA, hxm⟩
          · exact Or.inr ⟨hxΓ, hxm⟩
        calc P (A ∩ G ⁻¹' Γ₀)
            ≤ P ((A ∩ G ⁻¹' Γ_m) ∪ G ⁻¹' (Γ₀ \ Γ_m)) := measure_mono hsub
          _ ≤ P (A ∩ G ⁻¹' Γ_m) + P (G ⁻¹' (Γ₀ \ Γ_m)) := measure_union_le _ _
          _ = P (A ∩ G ⁻¹' Γ_m) := by rw [hP_Γ₀_diff_Γ_m, add_zero]
      rw [hPbar_A]
      have hco_A := hcoarea_fib A hA Γ_m hΓ_m_meas
      rw [Set.inter_eq_right.2 hΓ_m_sub] at hco_A
      rw [hco_A, ← lintegral_const_mul' c⁻¹ _ (ENNReal.inv_ne_top.2 hP_Γ₀_pos),
        ← lintegral_indicator hΓ_m_meas]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Γ_m
      · simp only [Pi.mul_apply, PbarCond, mBar, hy, ↓reduceIte, Set.indicator_of_mem]
        rw [hausdorffPosteriorMeasure_apply pPrior G y hA,
          ← hausdorffFiberMeasure_apply pPrior G y hA]
        have hm_eq : mFun y = hausdorffNormalizingConst pPrior G y :=
          Set.indicator_of_mem hy.1 _
        have hm0 : hausdorffNormalizingConst pPrior G y ≠ 0 := hm_eq ▸ hy.2.1.ne'
        have hmtop : hausdorffNormalizingConst pPrior G y ≠ ⊤ := hm_eq ▸ hy.2.2.ne
        rw [← mul_assoc, mul_assoc c⁻¹, ENNReal.mul_inv_cancel hm0 hmtop, mul_one]
      · simp [Pi.mul_apply, mBar, hy]
  have hP_rcp := isRegularCondProb_condDistrib hG_lip.continuous.measurable P
  let Pcond : F → Measure E := fun y ↦
    if y ∈ Γ₀ then PbarCond y else condDistrib id G P y
  refine ⟨Pcond, isRegularCondProb_splice hG_lip.continuous.measurable hΓ₀_meas
    hP_Γ₀_pos hPbar_rcp hP_rcp, ?_⟩
  have hQ_Γ_diff : Q (Γ \ Γ_m) = 0 := by
    have hsub : Γ \ Γ_m ⊆ (Γ₁ \ Γ₀) ∪ (Γ₀ \ Γ_m) := fun y ⟨hy1, hy2⟩ ↦ by
      by_cases hy0 : y ∈ Γ₀
      · exact Or.inr ⟨hy0, hy2⟩
      · exact Or.inl ⟨hΓ₁_sup hy1, hy0⟩
    refine measure_mono_null hsub (measure_union_null hΓ_diff_Q_meas ?_)
    rwa [Measure.map_apply hG_lip.continuous.measurable (hΓ₀_meas.diff hΓ_m_meas)]
  have hae_m : ∀ᵐ y ∂(Q.restrict Γ), y ∈ Γ_m := by
    have hres : (Q.restrict Γ) (Γ_mᶜ) = 0 := by
      rw [Measure.restrict_apply hΓ_m_meas.compl, show Γ_mᶜ ∩ Γ = Γ \ Γ_m from Set.inter_comm _ _]
      exact hQ_Γ_diff
    exact Filter.eventually_mem_set.2 (by simpa only [compl_compl] using compl_mem_ae_iff.2 hres)
  filter_upwards [hae_m] with y hy
  simp only [Pcond, hΓ_m_sub hy, ↓reduceIte, PbarCond, hy]

private lemma isRegularCondProb_update_of_null {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSingletonClass F] [DecidableEq F]
    {π : E → F} (hπ : Measurable π)
    {P : Measure E} {Pcond : F → Measure E} (hrcp : IsRegularCondProb π P Pcond)
    {y₀ : F} (hy₀_null : P (π ⁻¹' {y₀}) = 0) {μ₀ : Measure E} (hμ₀_prob : IsProbabilityMeasure μ₀)
    (hμ₀_fib : μ₀ (π ⁻¹' {y₀}) = 1) :
    IsRegularCondProb π P (Function.update Pcond y₀ μ₀) := by
  refine ⟨fun y ↦ ?_, ?_, fun A hA ↦ ?_⟩
  · by_cases hy : y = y₀
    · subst hy; simpa using hμ₀_prob
    · simpa [Function.update_of_ne hy] using hrcp.isProb y
  · obtain ⟨N, hN_meas, hN_null, hN_fib⟩ := hrcp.fiber_full
    refine ⟨N, hN_meas, hN_null, fun y hyN ↦ ?_⟩
    by_cases hy : y = y₀
    · subst hy; simpa using hμ₀_fib
    · simpa [Function.update_of_ne hy] using hN_fib y hyN
  · have hm := (hrcp.disintegrate A hA).1
    have hdis := (hrcp.disintegrate A hA).2
    have hmeas : Measurable (fun y : F ↦ Function.update Pcond y₀ μ₀ y A) := by
      have heq : (fun y : F ↦ Function.update Pcond y₀ μ₀ y A) = fun y : F ↦
          if y = y₀ then μ₀ A else Pcond y A := by
        ext y; by_cases hy : y = y₀ <;> simp [hy]
      rw [heq]
      exact Measurable.ite (measurableSet_singleton y₀) measurable_const hm
    refine ⟨hmeas, ?_⟩
    have hae : (fun y : F ↦ Function.update Pcond y₀ μ₀ y A) =ᵐ[P.map π] fun y ↦ Pcond y A := by
      have hQ0 : (P.map π) {y₀} = 0 := by rwa [Measure.map_apply hπ (measurableSet_singleton y₀)]
      filter_upwards [compl_mem_ae_iff.2 hQ0] with y hy
      have hy' : y ≠ y₀ := by simpa using hy
      simp [Function.update_of_ne hy']
    rw [lintegral_congr_ae hae, ← hdis]

/-- **Theorem 2 (`\label{thm:hausdorff_maintext}`)**: Let `P = volume.withDensity pPrior` be a
prior probability measure on `EuclideanSpace ℝ (Fin dΘ)` and `G : EuclideanSpace ℝ (Fin dΘ) →
EuclideanSpace ℝ (Fin n)` be Lipschitz continuous. For any `rBar` whose fiber satisfies
`JG(θ) > 0` at every differentiable point and `0 < m(rBar) < ∞`, there exists a regular
conditional probability `Pcond` for `(G, P)` such that `Pcond rBar = hausdorffPosteriorMeasure
pPrior G rBar` (`\label{eqn:hausdorff}`). -/
theorem exists_isRegularCondProb_hausdorffDensity {dΘ n : ℕ}
    {pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ≥0∞} (hpMeas : Measurable pPrior)
    (hP_prob : IsProbabilityMeasure (volume.withDensity pPrior))
    {K : ℝ≥0} {G : EuclideanSpace ℝ (Fin dΘ) → EuclideanSpace ℝ (Fin n)}
    (hG_lip : LipschitzWith K G) {rBar : EuclideanSpace ℝ (Fin n)}
    (hreg_fiber : ∀ θ ∈ bellmanFiber G rBar, DifferentiableAt ℝ G θ → 0 < jacobianNormDet G θ)
    (hm_pos : hausdorffNormalizingConst pPrior G rBar ≠ 0)
    (hm_lt : hausdorffNormalizingConst pPrior G rBar < ⊤) :
    ∃ Pcond : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin dΘ)),
      IsRegularCondProb G (volume.withDensity pPrior) Pcond ∧
        Pcond rBar = hausdorffPosteriorMeasure pPrior G rBar := by
  classical
  have := hP_prob
  have hne : (bellmanFiber G rBar ∩
      {θ | DifferentiableAt ℝ G θ ∧ 0 < jacobianNormDet G θ}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hm_pos
    rw [hausdorffNormalizingConst_eq, hemp, setLIntegral_empty]
  obtain ⟨θ₀, hθ₀_fib, hθ₀_diff, hθ₀_pos⟩ := hne
  have hsurj₀ : Function.Surjective (fderiv ℝ G θ₀) :=
    (jacobianNormDet_pos_iff G θ₀).1 hθ₀_pos
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
      finrank ℝ (EuclideanSpace ℝ (Fin dΘ)) := by
    have hr := (fderiv ℝ G θ₀ : EuclideanSpace ℝ (Fin dΘ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj₀, finrank_top] at hr
    omega
  have hrBar_mem : rBar ∈ bellmanRegularFibers G :=
    ⟨⟨θ₀, hθ₀_fib⟩, hreg_fiber⟩
  let P : Measure (EuclideanSpace ℝ (Fin dΘ)) := volume.withDensity pPrior
  obtain ⟨Pcond₀, hPcond₀, hae_locus⟩ :
      ∃ Pcond₀, IsRegularCondProb G P Pcond₀ ∧
        ((P (G ⁻¹' bellmanRegularFibers G) ≠ 0) →
          ∀ᵐ y ∂((P.map G).restrict (bellmanRegularFibers G)),
            Pcond₀ y = hausdorffPosteriorMeasure pPrior G y) := by
    by_cases hpos : P (G ⁻¹' bellmanRegularFibers G) = 0
    · exact ⟨fun y ↦ condDistrib id G P y,
        isRegularCondProb_condDistrib hG_lip.continuous.measurable P,
        fun hne ↦ absurd hpos hne⟩
    · obtain ⟨Pcond₀, hrcp, hae⟩ :=
        hausdorffCondKernel_isRegularCondProb_on_locus hpMeas hP_prob hG_lip hdim hpos
      exact ⟨Pcond₀, hrcp, fun _ ↦ hae⟩
  by_cases hn : n = 0
  · subst hn
    have hΓ_univ : bellmanRegularFibers G = Set.univ := by
      ext y; simpa [Subsingleton.elim y rBar] using hrBar_mem
    have hP_pos : P (G ⁻¹' bellmanRegularFibers G) ≠ 0 := by
      simp [hΓ_univ, measure_univ]
    have hae := hae_locus hP_pos
    rw [hΓ_univ, Measure.restrict_univ] at hae
    have hQ_pos : (P.map G) {rBar} ≠ 0 := by
      have huniv : ({rBar} : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by
        ext y; simp [Subsingleton.elim y rBar]
      simp [huniv, measure_univ]
    have heq_rBar : Pcond₀ rBar = hausdorffPosteriorMeasure pPrior G rBar := by
      by_contra hne_post
      apply hQ_pos
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 hae)
      simpa [Set.mem_singleton_iff.1 hy] using hne_post
    exact ⟨Pcond₀, hPcond₀, heq_rBar⟩
  · have hn_pos : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      simpa using Nat.pos_of_ne_zero hn
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hn_pos
    have hrBar_vol : volume ({rBar} : Set (EuclideanSpace ℝ (Fin n))) = 0 := measure_singleton rBar
    let s : Set (EuclideanSpace ℝ (Fin dΘ)) :=
      G ⁻¹' {rBar} ∩ {θ | DifferentiableAt ℝ G θ}
    have hs_meas : MeasurableSet s :=
      ((measurableSet_singleton rBar).preimage hG_lip.continuous.measurable).inter
        (measurableSet_of_differentiableAt ℝ G)
    have hco := hG_lip.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
      hdim hs_meas.nullMeasurableSet (g := 1) measurable_one
    simp only [Pi.one_apply, mul_one] at hco
    have hrhs_zero : (∫⁻ y : EuclideanSpace ℝ (Fin n),
        ∫⁻ _ in s ∩ G ⁻¹' {y}, (1 : ℝ≥0∞) ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin dΘ)) -
          finrank ℝ (EuclideanSpace ℝ (Fin n))]) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [compl_mem_ae_iff.2 hrBar_vol] with y hy
      have hemp : s ∩ G ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun θ ⟨hθs, hθy⟩ ↦
        hy (hθy.symm.trans hθs.1)
      simp [hemp]
    rw [hrhs_zero] at hco
    have hs_vol : volume s = 0 := by
      have hae_J : ∀ᵐ θ ∂(volume.restrict s),
          ENNReal.ofReal (fderiv ℝ G θ).adjoint.normDet = 0 :=
        (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp
          (measurable_jacobianNormDet G)).aemeasurable).1 hco
      have hpos_ae : ∀ᵐ θ ∂(volume.restrict s),
          0 < ENNReal.ofReal (fderiv ℝ G θ).adjoint.normDet := by
        filter_upwards [ae_restrict_mem hs_meas] with θ hθ
        exact ENNReal.ofReal_pos.2 (hreg_fiber θ hθ.1 hθ.2)
      have hfalse : ∀ᵐ θ ∂(volume.restrict s), False := by
        filter_upwards [hae_J, hpos_ae] with θ h0 hp
        exact hp.ne' h0
      have h0 : (volume.restrict s) Set.univ = 0 := by simpa using ae_iff.1 hfalse
      rwa [Measure.restrict_apply_univ] at h0
    have hfib_vol : volume (G ⁻¹' {rBar}) = 0 := by
      have hdiff_vol : volume {θ : EuclideanSpace ℝ (Fin dΘ) | ¬ DifferentiableAt ℝ G θ} = 0 :=
        ae_iff.1 (hG_lip.ae_differentiableAt (μ := volume))
      refine measure_mono_null (fun θ hθ ↦ ?_) (measure_union_null hs_vol hdiff_vol)
      by_cases hd : DifferentiableAt ℝ G θ
      · exact Or.inl ⟨hθ, hd⟩
      · exact Or.inr hd
    have hfib_P : P (G ⁻¹' {rBar}) = 0 := by
      rw [withDensity_apply pPrior ((measurableSet_singleton rBar).preimage
        hG_lip.continuous.measurable)]
      exact setLIntegral_measure_zero _ _ hfib_vol
    refine ⟨Function.update Pcond₀ rBar (hausdorffPosteriorMeasure pPrior G rBar),
      isRegularCondProb_update_of_null hG_lip.continuous.measurable hPcond₀ hfib_P
        (isProbabilityMeasure_hausdorffPosteriorMeasure hm_pos hm_lt)
        (hausdorffPosteriorMeasure_fiber_eq_one hG_lip.continuous.measurable hm_pos hm_lt),
      by simp⟩

/-- MDP specialization of Theorem 2 (`\label{thm:hausdorff_maintext}`) for the constraint map
`G_τ = M.constraintMap D Qparam` and deterministic observed rewards `rDet` (`M.reward s a =
Measure.dirac (rDet s a)`). -/
theorem FiniteMDP.exists_isRegularCondProb_bellmanPosterior {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {sg : S} {n dΘ : ℕ} (D : M.UniqueDataset sg n)
    (rDet : S → A → ℝ) (hdet : ∀ s : S, ∀ a : A, M.reward s a = Measure.dirac (rDet s a))
    (Qparam : EuclideanSpace ℝ (Fin dΘ) → S → A → ℝ)
    {pPrior : EuclideanSpace ℝ (Fin dΘ) → ℝ≥0∞} (hpMeas : Measurable pPrior)
    (hP_prob : IsProbabilityMeasure (volume.withDensity pPrior))
    {K : ℝ≥0} (hG_lip : LipschitzWith K (M.constraintMap D Qparam))
    (hreg_fiber : ∀ θ ∈ bellmanFiber (M.constraintMap D Qparam)
      (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)),
      DifferentiableAt ℝ (M.constraintMap D Qparam) θ →
      0 < jacobianNormDet (M.constraintMap D Qparam) θ)
    (hm_pos : hausdorffNormalizingConst pPrior (M.constraintMap D Qparam)
      (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) ≠ 0)
    (hm_lt : hausdorffNormalizingConst pPrior (M.constraintMap D Qparam)
      (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) < ⊤) :
    ∃ Pcond : EuclideanSpace ℝ (Fin n) → Measure (EuclideanSpace ℝ (Fin dΘ)),
      IsRegularCondProb (M.constraintMap D Qparam) (volume.withDensity pPrior) Pcond ∧
        Pcond (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) =
          hausdorffPosteriorMeasure pPrior (M.constraintMap D Qparam)
            (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) := by
  have hmean : ∀ s a, M.meanReward s a = rDet s a := fun s a ↦ by
    simp [FiniteMDP.meanReward_def, hdet s a]
  have hr : (WithLp.toLp 2 fun i ↦ rDet (D.state i) (D.action i)) = M.datasetMeanReward D := by
    ext i; simp [FiniteMDP.datasetMeanReward, hmean]
  rw [hr] at hreg_fiber hm_pos hm_lt ⊢
  exact exists_isRegularCondProb_hausdorffDensity hpMeas hP_prob hG_lip hreg_fiber hm_pos hm_lt

end CoareaAndHausdorffPosterior

end Papers.arxiv_2606_04845

end
end
