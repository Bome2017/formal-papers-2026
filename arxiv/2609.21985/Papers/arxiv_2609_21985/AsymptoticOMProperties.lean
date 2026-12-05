module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottavio Khalifa, "Consistency of Optimal
   Matching-based Clustering for Mixtures of Markov Chains", arXiv:2609.21985 (v1),
   https://arxiv.org/abs/2609.21985. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21985.AsymptoticOM
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Regularity and Stationary Transport Bounds for the Asymptotic OM Distance

This module establishes the topological regularity and stationary distribution bounds for the
asymptotic normalized Optimal Matching (OM) distance `\gamma(P, Q)`:
1. Upper semi-continuity of `(P, Q) \mapsto \gamma(P, Q)` on the space `\mathcal S^\circ_d` of
   irreducible aperiodic stochastic matrices (`prop:usc`) and openness of the sublevel sets
   `\{P \in \mathcal S^\circ_d : \gamma(P, P) < c\}` (`rmk:usc-consequence`).
2. The Kantorovich–Rubinstein `1`-Wasserstein lower bound
   `W_{\bar d}(\pi_P, \pi_Q) \le \gamma(P, Q)` on `(\Sigma_\bot, \bar d)` and the product
   substitution upper bound `\gamma(P, Q) \le \pi_P^\top S \pi_Q` (`prop:bounds`).

## Main declarations

- `upperSemicontinuousOn_omGamma`, `limsup_omGamma_le_of_tendsto`: upper semi-continuity of
  `(P, Q) \mapsto \gamma(P, Q)` on irreducible aperiodic stochastic matrices (`prop:usc`).
- `upperSemicontinuousOn_omGamma_self`, `isOpen_omGamma_self_lt`: upper semi-continuity of
  `P \mapsto \gamma(P, P)` and openness of sublevel sets `\{\gamma(P, P) < c\}`
  (`rmk:usc-consequence`).
- `wasserstein_le_omGamma_and_le_prod`: `1`-Wasserstein lower bound and product substitution upper
  bound (`prop:bounds`, `\eqref{eq:bounds}`).

## Source correspondence

- `main.tex` (Sections 2.4–2.5 and Section 6.1):
  - `prop:usc`: `upperSemicontinuousOn_omGamma`, `limsup_omGamma_le_of_tendsto`.
  - `rmk:usc-consequence`: `upperSemicontinuousOn_omGamma_self`, `isOpen_omGamma_self_lt`.
  - `prop:bounds` (`\eqref{eq:bounds}`): `wasserstein_le_omGamma_and_le_prod`.

-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_21985

/-! ### 1. Upper Semi-Continuity of `\gamma` on Irreducible Aperiodic Stochastic Matrices -/

section UpperSemicontinuity

private noncomputable def cylinderProb
    {Alpha : Type*} [Fintype Alpha] [Nonempty Alpha]
    (P : Matrix Alpha Alpha ℝ) : (n : ℕ) → (Fin n → Alpha) → ℝ
  | 0, _ => 1
  | m + 1, x => stationaryDist P (x 0) * ∏ i : Fin m, P (x i.castSucc) (x i.succ)

private lemma continuousOn_cylinderProb
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    (n : ℕ) (x : Fin n → Alpha) :
    ContinuousOn (fun P : Matrix Alpha Alpha ℝ ↦ cylinderProb P n x)
      {P | IsIrredAperiodicStochastic P} := by
  cases n with
  | zero => exact continuousOn_const
  | succ m =>
    have hstat : ContinuousOn (fun P : Matrix Alpha Alpha ℝ ↦ stationaryDist P (x 0))
        {P | IsIrredAperiodicStochastic P} :=
      (continuous_apply (x 0)).comp_continuousOn continuousOn_stationaryDist_irredAperiodic
    have hprod : ContinuousOn
        (fun P : Matrix Alpha Alpha ℝ ↦ ∏ i : Fin m, P (x i.castSucc) (x i.succ))
        {P | IsIrredAperiodicStochastic P} := by
      have hcont_prod : Continuous
          (fun P : Matrix Alpha Alpha ℝ ↦
            ∏ i ∈ (Finset.univ : Finset (Fin m)), P (x i.castSucc) (x i.succ)) := by
        refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
        · simpa only [Finset.prod_empty] using continuous_const
        · intro i s hi ih
          simp only [Finset.prod_insert hi]
          have hentry : Continuous (fun P : Matrix Alpha Alpha ℝ ↦ P (x i.castSucc) (x i.succ)) :=
            (continuous_apply (x i.succ)).comp (continuous_apply (x i.castSucc))
          exact hentry.mul ih
      exact hcont_prod.continuousOn
    exact hstat.mul hprod

private lemma stationaryMeanOM_eq_cylinder_sum
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {P Q : Matrix Alpha Alpha ℝ} (hP : IsIrredStochastic P) (hQ : IsIrredStochastic Q)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) (n : ℕ) :
    stationaryMeanOM P Q cSub δ n =
      ∑ p : (Fin n → Alpha) × (Fin n → Alpha),
        omDistVec cSub δ δ p.1 p.2 * (cylinderProb P n p.1 * cylinderProb Q n p.2) := by
  let mP := markovChainLaw (probDistToMeasure (stationaryDist P)
    (isProbDist_stationaryDist hP)) (stochasticToKernel P hP.isStochasticMatrix)
  let mQ := markovChainLaw (probDistToMeasure (stationaryDist Q)
    (isProbDist_stationaryDist hQ)) (stochasticToKernel Q hQ.isStochasticMatrix)
  have hcyl_single : ∀ {R : Matrix Alpha Alpha ℝ} (hR : IsIrredStochastic R)
      (k : ℕ) (x : Fin k → Alpha),
      (markovChainLaw (probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR))
        (stochasticToKernel R hR.isStochasticMatrix))
        {z : ℕ → Alpha | ∀ i : Fin k, z i.1 = x i} =
      ENNReal.ofReal (cylinderProb R k x) := by
    intro R hR k x
    cases k with
    | zero =>
      have huniv : {z : ℕ → Alpha | ∀ i : Fin 0, z i.1 = x i} = Set.univ := by
        ext z; simp
      rw [huniv, measure_univ]; simp [cylinderProb]
    | succ m =>
      have hpre := Measure.markovChainLaw_prefixLaw_singleton
        (probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR))
        (stochasticToKernel R hR.isStochasticMatrix) m x
      rw [TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun t ↦ (measurable_pi_apply t).aemeasurable)] at hpre
      change (markovChainLaw (probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR))
        (stochasticToKernel R hR.isStochasticMatrix))
        {z : ℕ → Alpha | ∀ i : Fin (m + 1), z i.1 = x i} = _ at hpre
      rw [hpre]
      have h0 : probDistToMeasure (stationaryDist R) (isProbDist_stationaryDist hR) {x 0} =
          ENNReal.ofReal (stationaryDist R (x 0)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
          probDistToMeasure_apply_singleton_toReal]
      have hstep : ∀ i : Fin m,
          stochasticToKernel R hR.isStochasticMatrix (x i.castSucc) {x i.succ} =
            ENNReal.ofReal (R (x i.castSucc) (x i.succ)) := fun i ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
          stochasticToKernel_apply_singleton_toReal]
      simp_rw [h0, hstep,
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hR.nonneg _ _),
        ← ENNReal.ofReal_mul ((isProbDist_stationaryDist hR).nonneg _),
        cylinderProb]
  have hcyl_nn : ∀ {R : Matrix Alpha Alpha ℝ} (hR : IsIrredStochastic R)
      (k : ℕ) (x : Fin k → Alpha), 0 ≤ cylinderProb R k x := by
    intro R hR k x
    cases k with
    | zero => simp [cylinderProb]
    | succ m =>
      exact mul_nonneg ((isProbDist_stationaryDist hR).nonneg _)
        (Finset.prod_nonneg fun i _ ↦ hR.nonneg _ _)
  rw [stationaryMeanOM_eq_integral hP hQ]
  let πn : (ℕ → Alpha) × (ℕ → Alpha) → (Fin n → Alpha) × (Fin n → Alpha) :=
    fun ω ↦ ((fun i : Fin n ↦ ω.1 i.1), (fun j : Fin n ↦ ω.2 j.1))
  let C : (Fin n → Alpha) × (Fin n → Alpha) → Set ((ℕ → Alpha) × (ℕ → Alpha)) :=
    fun p ↦ {ω | πn ω = p}
  have hπn : Measurable πn :=
    (measurable_pi_iff.mpr fun i : Fin n ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j : Fin n ↦ (measurable_pi_apply j.1).comp measurable_snd)
  have hC_meas : ∀ p, MeasurableSet (C p) := fun p ↦
    (measurableSet_singleton p).preimage hπn
  have hC_disj : (↑(Finset.univ : Finset ((Fin n → Alpha) × (Fin n → Alpha))) :
      Set ((Fin n → Alpha) × (Fin n → Alpha))).PairwiseDisjoint C := fun p _ q _ hpq ↦
    Set.disjoint_left.mpr fun ω hp hq ↦ hpq (hp.symm.trans hq)
  have huniv : (⋃ p ∈ (Finset.univ : Finset ((Fin n → Alpha) × (Fin n → Alpha))), C p) =
      Set.univ := by
    ext ω; simp [C]
  have hint_eq :
      (∫ ω : (ℕ → Alpha) × (ℕ → Alpha),
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) ∂(mP.prod mQ)) =
      ∫ ω in (⋃ p ∈ (Finset.univ : Finset ((Fin n → Alpha) × (Fin n → Alpha))), C p),
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1) ∂(mP.prod mQ) := by
    rw [huniv, Measure.restrict_univ]
  have hfn_meas : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) :=
    Measurable.comp (g := fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦ omDistVec cSub δ δ p.1 p.2)
      (fun _ _ ↦ (Set.toFinite _).measurableSet) hπn
  have hfn_int : Integrable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
      omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) (mP.prod mQ) := by
    refine Integrable.of_bound hfn_meas.aestronglyMeasurable
      (maxSubst cSub * n) (Eventually.of_forall fun ω ↦ ?_)
    rw [omDistVec_def, Real.norm_of_nonneg (omDissim_nonneg hcost.toIsOMCost _ _)]
    exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn
  rw [hint_eq,
    integral_biUnion_finset Finset.univ (fun p _ ↦ hC_meas p) hC_disj
      (fun p _ ↦ hfn_int.integrableOn)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcongr : Set.EqOn
      (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1))
      (fun _ ↦ omDistVec cSub δ δ p.1 p.2) (C p) := by
    intro ω hω
    simp only [C, πn, Set.mem_ofPred_eq, Prod.ext_iff] at hω
    dsimp only
    rw [hω.1, hω.2]
  rw [setIntegral_congr_fun (hC_meas p) hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  have hset : C p =
      {z : ℕ → Alpha | ∀ i : Fin n, z i.1 = p.1 i} ×ˢ
        {z : ℕ → Alpha | ∀ j : Fin n, z j.1 = p.2 j} := by
    ext ⟨z₁, z₂⟩
    simp only [C, πn, Set.mem_ofPred_eq, Set.mem_prod, Prod.ext_iff, funext_iff]
  rw [measureReal_def, hset, Measure.prod_prod, hcyl_single hP n p.1, hcyl_single hQ n p.2,
    ← ENNReal.ofReal_mul (hcyl_nn hP n p.1),
    ENNReal.toReal_ofReal (mul_nonneg (hcyl_nn hP n p.1) (hcyl_nn hQ n p.2))]

/-- **Upper semi-continuity of `\gamma` on irreducible aperiodic stochastic matrices** (`prop:usc`).
-/
theorem upperSemicontinuousOn_omGamma
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    UpperSemicontinuousOn
      (fun pq : Matrix Alpha Alpha ℝ × Matrix Alpha Alpha ℝ ↦ omGamma pq.1 pq.2 cSub δ)
      ({P : Matrix Alpha Alpha ℝ | IsIrredAperiodicStochastic P} ×ˢ
        {Q : Matrix Alpha Alpha ℝ | IsIrredAperiodicStochastic Q}) := by
  let S : Set (Matrix Alpha Alpha ℝ) := {P | IsIrredAperiodicStochastic P}
  let g : ℕ+ → Matrix Alpha Alpha ℝ × Matrix Alpha Alpha ℝ → ℝ :=
    fun n pq ↦
      (∑ p : (Fin (n : ℕ) → Alpha) × (Fin (n : ℕ) → Alpha),
        omDistVec cSub δ δ p.1 p.2 *
          (cylinderProb pq.1 (n : ℕ) p.1 * cylinderProb pq.2 (n : ℕ) p.2)) / ((n : ℕ) : ℝ)
  have hcont : ∀ n : ℕ+, ContinuousOn (g n) (S ×ˢ S) := by
    intro n
    have hsum_cont : ContinuousOn
        (fun pq : Matrix Alpha Alpha ℝ × Matrix Alpha Alpha ℝ ↦
          ∑ p ∈ (Finset.univ : Finset ((Fin (n : ℕ) → Alpha) × (Fin (n : ℕ) → Alpha))),
            omDistVec cSub δ δ p.1 p.2 *
              (cylinderProb pq.1 (n : ℕ) p.1 * cylinderProb pq.2 (n : ℕ) p.2)) (S ×ˢ S) := by
      classical
      refine Finset.induction_on
        (Finset.univ : Finset ((Fin (n : ℕ) → Alpha) × (Fin (n : ℕ) → Alpha))) ?_ ?_
      · simpa only [Finset.sum_empty] using continuousOn_const
      · intro p s hp ih
        simp only [Finset.sum_insert hp]
        refine ContinuousOn.add ?_ ih
        exact continuousOn_const.mul
          (((continuousOn_cylinderProb (n : ℕ) p.1).comp continuousOn_fst
              (fun _ (hpq : _ ∈ S ×ˢ S) ↦ hpq.1)).mul
            ((continuousOn_cylinderProb (n : ℕ) p.2).comp continuousOn_snd
              (fun _ (hpq : _ ∈ S ×ˢ S) ↦ hpq.2)))
    exact hsum_cont.div_const ((n : ℕ) : ℝ)
  have hgamma_eq : ∀ pq ∈ S ×ˢ S, omGamma pq.1 pq.2 cSub δ = ⨅ n : ℕ+, g n pq := by
    rintro ⟨P, Q⟩ ⟨hP, hQ⟩
    rw [omGamma_def, omGammaHMM_def]
    congr 1; ext n
    change stationaryMeanOM P Q cSub δ (n : ℕ) / ((n : ℕ) : ℝ) = g n (P, Q)
    rw [stationaryMeanOM_eq_cylinder_sum hP.toIsIrredStochastic hQ.toIsIrredStochastic hcost]
  have hbdd : ∀ pq ∈ S ×ˢ S, BddBelow (Set.range fun n : ℕ+ ↦ g n pq) := by
    rintro ⟨P, Q⟩ ⟨hP, hQ⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    change 0 ≤ g n (P, Q)
    dsimp only [g]
    rw [← stationaryMeanOM_eq_cylinder_sum hP.toIsIrredStochastic hQ.toIsIrredStochastic hcost,
      stationaryMeanOM_def, stationaryMeanOMHMM_def,
      dite_eq_left ⟨hP.toIsIrredStochastic, hQ.toIsIrredStochastic⟩]
    exact div_nonneg (integral_nonneg fun _ ↦ omDissim_nonneg hcost.toIsOMCost _ _)
      (Nat.cast_nonneg _)
  have husc_inf : UpperSemicontinuousOn (fun pq ↦ ⨅ n : ℕ+, g n pq) (S ×ˢ S) :=
    upperSemicontinuousOn_ciInf hbdd fun n ↦ (hcont n).upperSemicontinuousOn
  intro pq hpq y hy
  have hy' : (⨅ n : ℕ+, g n pq) < y := (hgamma_eq pq hpq) ▸ hy
  filter_upwards [husc_inf pq hpq y hy', self_mem_nhdsWithin] with pq' hlt hpq'
  exact (hgamma_eq pq' hpq').symm ▸ hlt

/-- Sequential form of upper semi-continuity of `\gamma` (`prop:usc`): if
`(P_m, Q_m) \to (P_0, Q_0)` in `\mathcal S^\circ_d \times \mathcal S^\circ_d`, then
`\limsup_{m \to \infty} \gamma(P_m, Q_m) \le \gamma(P_0, Q_0)`. -/
theorem limsup_omGamma_le_of_tendsto
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ)
    {Pseq Qseq : ℕ → Matrix Alpha Alpha ℝ} {P₀ Q₀ : Matrix Alpha Alpha ℝ}
    (hseq : ∀ m, IsIrredAperiodicStochastic (Pseq m) ∧ IsIrredAperiodicStochastic (Qseq m))
    (h₀ : IsIrredAperiodicStochastic P₀ ∧ IsIrredAperiodicStochastic Q₀)
    (htend : Tendsto (fun m ↦ (Pseq m, Qseq m)) atTop (𝓝 (P₀, Q₀))) :
    Filter.limsup (fun m ↦ omGamma (Pseq m) (Qseq m) cSub δ) atTop ≤ omGamma P₀ Q₀ cSub δ := by
  let S : Set (Matrix Alpha Alpha ℝ) := {P | IsIrredAperiodicStochastic P}
  have husc := upperSemicontinuousOn_omGamma hcost (P₀, Q₀) h₀
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have hev_nhds : ∀ᶠ pq in 𝓝[(S ×ˢ S)] (P₀, Q₀), omGamma pq.1 pq.2 cSub δ < y := husc y hy
  have hmem : ∀ᶠ m in atTop, (Pseq m, Qseq m) ∈ S ×ˢ S :=
    Eventually.of_forall fun m ↦ hseq m
  have htend_within : Tendsto (fun m ↦ (Pseq m, Qseq m)) atTop (𝓝[(S ×ˢ S)] (P₀, Q₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, hmem⟩
  have hev_m : ∀ᶠ m in atTop, omGamma (Pseq m) (Qseq m) cSub δ ≤ y := by
    filter_upwards [htend_within.eventually hev_nhds] with m hm
    exact hm.le
  refine Filter.limsup_le_of_le ?_ hev_m
  exact Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
    (Eventually.of_forall fun m ↦
      (hmm_om_subadditive_convergence (hseq m).1.toIsIrredStochastic
        (hseq m).2.toIsIrredStochastic measurable_fst measurable_fst hcost).1)

/-- Upper semi-continuity of the diagonal dispersion `P \mapsto \gamma(P, P)` on
`\mathcal S^\circ_d` (`rmk:usc-consequence`). -/
theorem upperSemicontinuousOn_omGamma_self
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    UpperSemicontinuousOn (fun P : Matrix Alpha Alpha ℝ ↦ omGamma P P cSub δ)
      {P : Matrix Alpha Alpha ℝ | IsIrredAperiodicStochastic P} := by
  let S : Set (Matrix Alpha Alpha ℝ) := {P | IsIrredAperiodicStochastic P}
  have hdiag : ContinuousOn (fun P : Matrix Alpha Alpha ℝ ↦ (P, P)) S :=
    (continuous_id.prodMk continuous_id).continuousOn
  intro P hP y hy
  have hwithin : Tendsto (fun Q : Matrix Alpha Alpha ℝ ↦ (Q, Q)) (𝓝[S] P) (𝓝[S ×ˢ S] (P, P)) :=
    (hdiag P hP).tendsto_nhdsWithin fun Q hQ ↦ ⟨hQ, hQ⟩
  exact hwithin.eventually (upperSemicontinuousOn_omGamma hcost (P, P) ⟨hP, hP⟩ y hy)

/-- Openness of sublevel sets `\{P \in \mathcal S^\circ_d : \gamma(P, P) < c\}` in the subspace
topology on `\mathcal S^\circ_d` (`rmk:usc-consequence`). -/
theorem isOpen_omGamma_self_lt
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) (c : ℝ) :
    ∃ U : Set (Matrix Alpha Alpha ℝ), IsOpen U ∧
      ({P : Matrix Alpha Alpha ℝ | IsIrredAperiodicStochastic P} ∩
        {P : Matrix Alpha Alpha ℝ | omGamma P P cSub δ < c}) =
      {P : Matrix Alpha Alpha ℝ | IsIrredAperiodicStochastic P} ∩ U :=
  upperSemicontinuousOn_iff_preimage_Iio.mp (upperSemicontinuousOn_omGamma_self hcost) c

end UpperSemicontinuity

/-! ### 2. `1`-Wasserstein Lower Bound and Product Substitution Upper Bound -/

section StationaryTransportBounds

private lemma length_eq_filterMap_add_countP_isNone {α : Type*} (L : List (Option α)) :
    L.length = (L.filterMap id).length + L.countP Option.isNone := by
  induction L with
  | nil => simp
  | cons o L ih =>
    cases o with
    | none => simp [ih]; omega
    | some a => simp [ih]; omega

private lemma sum_gapAlphabet_eq_filterMap_add_countP_isNone
    {Alpha : Type*} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    {hcost : IsMetricOMCost cSub δ δ} (f : GapAlphabet Alpha cSub δ hcost → ℝ) :
    ∀ L : List (Option Alpha),
      (L.map fun o ↦ f ⟨o⟩).sum =
        ((L.filterMap id).map fun a ↦ f ⟨some a⟩).sum +
          (L.countP Option.isNone : ℝ) * f ⟨none⟩
  | [] => by simp
  | none :: L => by
    simp [sum_gapAlphabet_eq_filterMap_add_countP_isNone f L]
    ring
  | some a :: L => by
    simp [sum_gapAlphabet_eq_filterMap_add_countP_isNone f L]
    ring

private lemma abs_sum_sub_sum_le_zip_dBar
    {Alpha : Type*} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    {hcost : IsMetricOMCost cSub δ δ} {f : GapAlphabet Alpha cSub δ hcost → ℝ}
    (hf : LipschitzWith 1 f) :
    ∀ {ax ay : List (Option Alpha)}, ax.length = ay.length →
      |(ax.map fun o ↦ f ⟨o⟩).sum - (ay.map fun o ↦ f ⟨o⟩).sum| ≤
        ((List.zip ax ay).map fun p ↦ dBar cSub δ p.1 p.2).sum
  | [], [], _ => by simp
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: ax, b :: ay, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.map_cons, List.sum_cons, List.zip_cons_cons]
    have hstep : |f ⟨a⟩ - f ⟨b⟩| ≤ dBar cSub δ a b := by
      have hlip := hf.dist_le_mul (⟨a⟩ : GapAlphabet Alpha cSub δ hcost) ⟨b⟩
      simpa [Real.dist_eq, gapAlphabet_dist_eq] using hlip
    calc |(f ⟨a⟩ + (ax.map fun o ↦ f ⟨o⟩).sum) - (f ⟨b⟩ + (ay.map fun o ↦ f ⟨o⟩).sum)|
        = |(f ⟨a⟩ - f ⟨b⟩) + ((ax.map fun o ↦ f ⟨o⟩).sum - (ay.map fun o ↦ f ⟨o⟩).sum)| := by
          ring_nf
      _ ≤ |f ⟨a⟩ - f ⟨b⟩| + |(ax.map fun o ↦ f ⟨o⟩).sum - (ay.map fun o ↦ f ⟨o⟩).sum| :=
          abs_add_le _ _
      _ ≤ dBar cSub δ a b + ((List.zip ax ay).map fun p ↦ dBar cSub δ p.1 p.2).sum :=
          add_le_add hstep (abs_sum_sub_sum_le_zip_dBar hf h)

private lemma abs_fin_sum_sub_le_omDistVec_of_lipschitz
    {Alpha : Type*} {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ}
    {hcost : IsMetricOMCost cSub δ δ} {f : GapAlphabet Alpha cSub δ hcost → ℝ}
    (hf : LipschitzWith 1 f) {n : ℕ} (x y : Fin n → Alpha) :
    |(∑ i : Fin n, f ⟨some (x i)⟩) - (∑ j : Fin n, f ⟨some (y j)⟩)| ≤
      omDistVec cSub δ δ x y := by
  obtain ⟨ax, ay, halign, hcost_eq⟩ := exists_optimal_alignment hcost (List.ofFn x) (List.ofFn y)
  rw [omDistVec_def, ← hcost_eq, alignmentCost_def]
  have hcount : ax.countP Option.isNone = ay.countP Option.isNone := by
    have h1 := length_eq_filterMap_add_countP_isNone ax
    have h2 := length_eq_filterMap_add_countP_isNone ay
    rw [halign.filterMap_left, List.length_ofFn] at h1
    rw [halign.filterMap_right, List.length_ofFn] at h2
    have hlen := halign.length_eq
    omega
  have hsum_x : ((List.ofFn x).map fun a ↦ f ⟨some a⟩).sum = ∑ i : Fin n, f ⟨some (x i)⟩ := by
    rw [← Fin.sum_ofFn]; simp [List.map_ofFn, Function.comp_def]
  have hsum_y : ((List.ofFn y).map fun a ↦ f ⟨some a⟩).sum = ∑ j : Fin n, f ⟨some (y j)⟩ := by
    rw [← Fin.sum_ofFn]; simp [List.map_ofFn, Function.comp_def]
  have hdiff_eq : (ax.map fun o ↦ f ⟨o⟩).sum - (ay.map fun o ↦ f ⟨o⟩).sum =
      (∑ i : Fin n, f ⟨some (x i)⟩) - (∑ j : Fin n, f ⟨some (y j)⟩) := by
    rw [sum_gapAlphabet_eq_filterMap_add_countP_isNone f ax,
      sum_gapAlphabet_eq_filterMap_add_countP_isNone f ay,
      halign.filterMap_left, halign.filterMap_right, hsum_x, hsum_y, hcount]
    ring
  rw [← hdiff_eq]
  exact abs_sum_sub_sum_le_zip_dBar hf halign.length_eq

/-- **`1`-Wasserstein lower bound and product substitution upper bound on `\gamma(P, Q)`**
(`prop:bounds`, `\eqref{eq:bounds}`): for irreducible transition matrices `P, Q` on `\Sigma` with
stationary distributions `\pi_P, \pi_Q`, embedding `\pi_P, \pi_Q` into
`(\Sigma_\bot, \bar d) = \mathrm{GapAlphabet}`,
`W_{\bar d}(\pi_P, \pi_Q) \le \gamma(P, Q) \le \pi_P^\top S \pi_Q`. -/
theorem wasserstein_le_omGamma_and_le_prod
    {Alpha : Type*} [Fintype Alpha] [DecidableEq Alpha] [Nonempty Alpha]
    [MeasurableSpace Alpha] [MeasurableSingletonClass Alpha]
    {P Q : Matrix Alpha Alpha ℝ} (hP : IsIrredStochastic P) (hQ : IsIrredStochastic Q)
    {cSub : Alpha → Alpha → ℝ} {δ : Alpha → ℝ} (hcost : IsMetricOMCost cSub δ δ) :
    let emb : Alpha → GapAlphabet Alpha cSub δ hcost := fun a ↦ ⟨some a⟩
    let μP : Measure (GapAlphabet Alpha cSub δ hcost) :=
      Measure.map emb (probDistToMeasure (stationaryDist P) (isProbDist_stationaryDist hP))
    let μQ : Measure (GapAlphabet Alpha cSub δ hcost) :=
      Measure.map emb (probDistToMeasure (stationaryDist Q) (isProbDist_stationaryDist hQ))
    TauCeti.wassersteinEDist 1 μP μQ ≤ ENNReal.ofReal (omGamma P Q cSub δ) ∧
      omGamma P Q cSub δ ≤
        ∑ a : Alpha, ∑ b : Alpha, stationaryDist P a * cSub a b * stationaryDist Q b := by
  dsimp only
  let emb : Alpha → GapAlphabet Alpha cSub δ hcost := fun a ↦ ⟨some a⟩
  have hemb_meas : Measurable emb := fun _ _ ↦ (Set.toFinite _).measurableSet
  let πP_meas := probDistToMeasure (stationaryDist P) (isProbDist_stationaryDist hP)
  let πQ_meas := probDistToMeasure (stationaryDist Q) (isProbDist_stationaryDist hQ)
  let μP : Measure (GapAlphabet Alpha cSub δ hcost) := Measure.map emb πP_meas
  let μQ : Measure (GapAlphabet Alpha cSub δ hcost) := Measure.map emb πQ_meas
  have : IsProbabilityMeasure μP :=
    ⟨by rw [Measure.map_apply hemb_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μQ :=
    ⟨by rw [Measure.map_apply hemb_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : CompactSpace (GapAlphabet Alpha cSub δ hcost) := Finite.compactSpace
  have hconv := hmm_om_subadditive_convergence hP hQ
    (ν₁ := Measure.dirac PUnit.unit) (ν₂ := Measure.dirac PUnit.unit)
    measurable_fst measurable_fst hcost
  refine ⟨?_, ?_⟩
  · rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine iSup_le fun f ↦ iSup_le fun hf ↦ ENNReal.ofReal_le_ofReal ?_
    refine (le_abs_self _).trans ?_
    refine ge_of_tendsto hconv.2.2.2.1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let mP := markovChainLaw πP_meas (stochasticToKernel P hP.isStochasticMatrix)
    let mQ := markovChainLaw πQ_meas (stochasticToKernel Q hQ.isStochasticMatrix)
    have hmpP : MeasurePreserving (TauCeti.Probability.shift Alpha) mP mP :=
      Kernel.Invariant.measurePreserving_shift_markovChainLaw (invariant_stationaryDist_measure hP)
    have hmpQ : MeasurePreserving (TauCeti.Probability.shift Alpha) mQ mQ :=
      Kernel.Invariant.measurePreserving_shift_markovChainLaw (invariant_stationaryDist_measure hQ)
    have h0_P : mP.map (fun z : ℕ → Alpha ↦ z 0) = πP_meas :=
      TauCeti.Probability.markovChainLaw_map_eval_zero πP_meas
        (stochasticToKernel P hP.isStochasticMatrix)
    have h0_Q : mQ.map (fun z : ℕ → Alpha ↦ z 0) = πQ_meas :=
      TauCeti.Probability.markovChainLaw_map_eval_zero πQ_meas
        (stochasticToKernel Q hQ.isStochasticMatrix)
    have hfemb_meas : Measurable (f ∘ emb) := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hshift_P : ∀ k : ℕ, ∫ z : ℕ → Alpha, f (emb (z k)) ∂mP = ∫ w, f w ∂μP := by
      intro k
      have hmpk := hmpP.iterate k
      let G0 : (ℕ → Alpha) → ℝ := fun z ↦ f (emb (z 0))
      have hm_eval0 : Measurable G0 := hfemb_meas.comp (measurable_pi_apply 0)
      have heq_shift : (fun z : ℕ → Alpha ↦ f (emb (z k))) =
          fun z ↦ G0 ((TauCeti.Probability.shift Alpha)^[k] z) := by
        ext z; dsimp only [G0]; rw [shift_iterate_apply, zero_add]
      have hmap_k : ∫ z, G0 ((TauCeti.Probability.shift Alpha)^[k] z) ∂mP = ∫ z, G0 z ∂mP :=
        (integral_map (f := G0) hmpk.aemeasurable
          (by rw [hmpk.map_eq]; exact hm_eval0.aestronglyMeasurable)).symm.trans
          (congrArg (integral · G0) hmpk.map_eq)
      have hmap_0 : ∫ z, G0 z ∂mP = ∫ a, (f ∘ emb) a ∂πP_meas :=
        (integral_map (f := f ∘ emb) (measurable_pi_apply 0).aemeasurable
          (by rw [h0_P]; exact hfemb_meas.aestronglyMeasurable)).symm.trans
          (congrArg (integral · (f ∘ emb)) h0_P)
      rw [heq_shift, hmap_k, hmap_0]
      dsimp only [μP]
      rw [integral_map hemb_meas.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
      rfl
    have hshift_Q : ∀ k : ℕ, ∫ z : ℕ → Alpha, f (emb (z k)) ∂mQ = ∫ w, f w ∂μQ := by
      intro k
      have hmpk := hmpQ.iterate k
      let G0 : (ℕ → Alpha) → ℝ := fun z ↦ f (emb (z 0))
      have hm_eval0 : Measurable G0 := hfemb_meas.comp (measurable_pi_apply 0)
      have heq_shift : (fun z : ℕ → Alpha ↦ f (emb (z k))) =
          fun z ↦ G0 ((TauCeti.Probability.shift Alpha)^[k] z) := by
        ext z; dsimp only [G0]; rw [shift_iterate_apply, zero_add]
      have hmap_k : ∫ z, G0 ((TauCeti.Probability.shift Alpha)^[k] z) ∂mQ = ∫ z, G0 z ∂mQ :=
        (integral_map (f := G0) hmpk.aemeasurable
          (by rw [hmpk.map_eq]; exact hm_eval0.aestronglyMeasurable)).symm.trans
          (congrArg (integral · G0) hmpk.map_eq)
      have hmap_0 : ∫ z, G0 z ∂mQ = ∫ a, (f ∘ emb) a ∂πQ_meas :=
        (integral_map (f := f ∘ emb) (measurable_pi_apply 0).aemeasurable
          (by rw [h0_Q]; exact hfemb_meas.aestronglyMeasurable)).symm.trans
          (congrArg (integral · (f ∘ emb)) h0_Q)
      rw [heq_shift, hmap_k, hmap_0]
      dsimp only [μQ]
      rw [integral_map hemb_meas.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)]
      rfl
    have hpair_P : ∀ i : Fin n,
        ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), f (emb (ω.1 i.1)) ∂(mP.prod mQ) = ∫ w, f w ∂μP := by
      intro i
      have hm_i : Measurable (fun z : ℕ → Alpha ↦ f (emb (z i.1))) :=
        hfemb_meas.comp (measurable_pi_apply i.1)
      rw [← integral_map (f := fun z : ℕ → Alpha ↦ f (emb (z i.1)))
        measurable_fst.aemeasurable hm_i.aestronglyMeasurable,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact hshift_P i.1
    have hpair_Q : ∀ j : Fin n,
        ∫ ω : (ℕ → Alpha) × (ℕ → Alpha), f (emb (ω.2 j.1)) ∂(mP.prod mQ) = ∫ w, f w ∂μQ := by
      intro j
      have hm_j : Measurable (fun z : ℕ → Alpha ↦ f (emb (z j.1))) :=
        hfemb_meas.comp (measurable_pi_apply j.1)
      rw [← integral_map (f := fun z : ℕ → Alpha ↦ f (emb (z j.1)))
        measurable_snd.aemeasurable hm_j.aestronglyMeasurable,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact hshift_Q j.1
    have hint_P : ∀ i : Fin n,
        Integrable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦ f (emb (ω.1 i.1))) (mP.prod mQ) := by
      intro i
      refine Integrable.of_bound
        ((hfemb_meas.comp ((measurable_pi_apply i.1).comp measurable_fst)).aestronglyMeasurable)
        (∑ w : GapAlphabet Alpha cSub δ hcost, |f w|) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun w _ ↦ abs_nonneg (f w)) (Finset.mem_univ _)
    have hint_Q : ∀ j : Fin n,
        Integrable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦ f (emb (ω.2 j.1))) (mP.prod mQ) := by
      intro j
      refine Integrable.of_bound
        ((hfemb_meas.comp ((measurable_pi_apply j.1).comp measurable_snd)).aestronglyMeasurable)
        (∑ w : GapAlphabet Alpha cSub δ hcost, |f w|) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun w _ ↦ abs_nonneg (f w)) (Finset.mem_univ _)
    have hint_sum : ∀ (s : Finset (Fin n))
        (h : Fin n → (ℕ → Alpha) × (ℕ → Alpha) → ℝ),
        (∀ i ∈ s, Integrable (h i) (mP.prod mQ)) →
        Integrable (fun ω ↦ ∑ i ∈ s, h i ω) (mP.prod mQ) ∧
          (∫ ω, (∑ i ∈ s, h i ω) ∂(mP.prod mQ) = ∑ i ∈ s, ∫ ω, h i ω ∂(mP.prod mQ)) := by
      intro s h hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ih_s := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        have ha_int := hs a (Finset.mem_insert_self a s)
        simp only [Finset.sum_insert ha]
        exact ⟨ha_int.add ih_s.1, (integral_add ha_int ih_s.1).trans (by rw [ih_s.2])⟩
    have hint_sumP := hint_sum Finset.univ (fun i ω ↦ f (emb (ω.1 i.1))) fun i _ ↦ hint_P i
    have hint_sumQ := hint_sum Finset.univ (fun j ω ↦ f (emb (ω.2 j.1))) fun j _ ↦ hint_Q j
    have hint_om : Integrable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
        omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) (mP.prod mQ) := by
      have hm_om : Measurable (fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
          omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1) (fun j : Fin n ↦ ω.2 j.1)) := by
        change Measurable ((fun p : (Fin n → Alpha) × (Fin n → Alpha) ↦
          omDistVec cSub δ δ p.1 p.2) ∘
          fun ω : (ℕ → Alpha) × (ℕ → Alpha) ↦
            ((fun i : Fin n ↦ ω.1 i.1), (fun j : Fin n ↦ ω.2 j.1)))
        exact Measurable.comp (fun _ _ ↦ (Set.toFinite _).measurableSet)
          ((measurable_pi_iff.mpr fun i : Fin n ↦
              (measurable_pi_apply i.1).comp measurable_fst).prodMk
            (measurable_pi_iff.mpr fun j : Fin n ↦
              (measurable_pi_apply j.1).comp
                (measurable_snd :
                  Measurable (Prod.snd : (ℕ → Alpha) × (ℕ → Alpha) → ℕ → Alpha))))
      refine Integrable.of_bound hm_om.aestronglyMeasurable
        (maxSubst cSub * n) (Eventually.of_forall fun ω ↦ ?_)
      rw [omDistVec_def, Real.norm_of_nonneg (omDissim_nonneg hcost.toIsOMCost _ _)]
      exact omDissim_le_maxSubst_mul hcost.toIsOMCost List.length_ofFn List.length_ofFn
    let G : (ℕ → Alpha) × (ℕ → Alpha) → ℝ := fun ω ↦
      (∑ i : Fin n, f (emb (ω.1 i.1))) - (∑ j : Fin n, f (emb (ω.2 j.1)))
    have hG_int : Integrable G (mP.prod mQ) := hint_sumP.1.sub hint_sumQ.1
    have hG_exp : ∫ ω, G ω ∂(mP.prod mQ) = (n : ℝ) * (∫ w, f w ∂μP - ∫ w, f w ∂μQ) := by
      dsimp only [G]
      rw [integral_sub hint_sumP.1 hint_sumQ.1, hint_sumP.2, hint_sumQ.2]
      simp_rw [hpair_P, hpair_Q, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hle_om : |∫ ω, G ω ∂(mP.prod mQ)| ≤ stationaryMeanOM P Q cSub δ n := by
      rw [stationaryMeanOM_eq_integral hP hQ]
      calc |∫ ω, G ω ∂(mP.prod mQ)|
          ≤ ∫ ω, |G ω| ∂(mP.prod mQ) := abs_integral_le_integral_abs
        _ ≤ ∫ ω, omDistVec cSub δ δ (fun i : Fin n ↦ ω.1 i.1)
              (fun j : Fin n ↦ ω.2 j.1) ∂(mP.prod mQ) :=
            integral_mono hG_int.abs hint_om fun ω ↦
              abs_fin_sum_sub_le_omDistVec_of_lipschitz hf _ _
    rw [hG_exp, abs_mul, abs_of_pos hnpos] at hle_om
    change |∫ w, f w ∂μP - ∫ w, f w ∂μQ| ≤ stationaryMeanOM P Q cSub δ n / (n : ℝ)
    rwa [le_div_iff₀' hnpos]
  · have hle1 : omGamma P Q cSub δ ≤ stationaryMeanOM P Q cSub δ 1 / (1 : ℕ) :=
      hconv.2.2.1 1 le_rfl
    rw [Nat.cast_one, div_one] at hle1
    refine hle1.trans ?_
    rw [stationaryMeanOM_eq_cylinder_sum hP hQ hcost 1]
    have hpt1 : ∀ p : (Fin 1 → Alpha) × (Fin 1 → Alpha),
        omDistVec cSub δ δ p.1 p.2 ≤ cSub (p.1 0) (p.2 0) := by
      intro p
      have halign1 : IsAlignment (List.ofFn p.1) (List.ofFn p.2) [some (p.1 0)] [some (p.2 0)] := by
        rw [isAlignment_iff]
        refine ⟨rfl, fun q hq ↦ by
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
          rw [hq]; simp, ?_, ?_⟩
        · simp [List.ofFn_succ]
        · simp [List.ofFn_succ]
      rw [omDistVec_def, omDissim_eq_sInf_alignmentCost hcost]
      have hbdd : BddBelow {r : ℝ | ∃ ax ay,
          IsAlignment (List.ofFn p.1) (List.ofFn p.2) ax ay ∧ alignmentCost cSub δ ax ay = r} :=
        ⟨0, fun _ ⟨ax, ay, _, h'⟩ ↦ h' ▸ alignmentCost_nonneg hcost ax ay⟩
      exact (csInf_le hbdd ⟨[some (p.1 0)], [some (p.2 0)], halign1, rfl⟩).trans_eq
        (by simp [alignmentCost_def])
    have hcyl1 : ∀ (R : Matrix Alpha Alpha ℝ) (_ : IsIrredStochastic R) (x : Fin 1 → Alpha),
        cylinderProb R 1 x = stationaryDist R (x 0) := fun R _ x ↦ by
      simp [cylinderProb]
    calc ∑ p : (Fin 1 → Alpha) × (Fin 1 → Alpha),
          omDistVec cSub δ δ p.1 p.2 * (cylinderProb P 1 p.1 * cylinderProb Q 1 p.2)
        ≤ ∑ p : (Fin 1 → Alpha) × (Fin 1 → Alpha),
            cSub (p.1 0) (p.2 0) * (stationaryDist P (p.1 0) * stationaryDist Q (p.2 0)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [hcyl1 P hP p.1, hcyl1 Q hQ p.2]
          exact mul_le_mul_of_nonneg_right (hpt1 p)
            (mul_nonneg ((isProbDist_stationaryDist hP).nonneg _)
              ((isProbDist_stationaryDist hQ).nonneg _))
      _ = ∑ q : Alpha × Alpha, stationaryDist P q.1 * cSub q.1 q.2 * stationaryDist Q q.2 := by
          let e : ((Fin 1 → Alpha) × (Fin 1 → Alpha)) ≃ Alpha × Alpha :=
            (Equiv.funUnique (Fin 1) Alpha).prodCongr (Equiv.funUnique (Fin 1) Alpha)
          refine Fintype.sum_equiv e _ _ fun p ↦ ?_
          simp [e]; ring
      _ = ∑ a : Alpha, ∑ b : Alpha, stationaryDist P a * cSub a b * stationaryDist Q b :=
          Fintype.sum_prod_type _

end StationaryTransportBounds

end Papers.arxiv_2609_21985
