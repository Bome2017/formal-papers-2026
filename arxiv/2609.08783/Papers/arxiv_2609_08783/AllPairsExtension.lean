module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.AllPairsWeights
public import Papers.arxiv_2609_08783.AvailabilityPoisson
public import Papers.arxiv_2609_08783.CertificateBoxes
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ErrorMoments
public import Papers.arxiv_2609_08783.IdealAndFeasibleEstimators
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.ProjectedPairBias
public import Papers.arxiv_2609_08783.WitnessScreen
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Numerically Stable All-Pairs Extension: Risk Analysis

Formalizes Appendix B and Appendix B.1 (`prop:stable-est-lr`, `eq:stable-generic-risk`,
`eq:stable-optimal-rate`, and `lem:pe-conditional risk-new`, `m.tex:2364--2389, 2415--2519`) of
Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`): measurability and integrability of
`allPairsUnclippedEst` and `allPairsClippedEst`, quadratic form representation `A_X`, Frobenius
and signal-projection bounds, conditional risk (`lem:pe-conditional risk-new`), and generic and
optimal-bandwidth risk rates (`prop:stable-est-lr`) for both clipped and unclipped estimators.

## Main declarations

* `Papers.«arxiv-2609.08783».measurable_allPairsUnclippedEst`,
  `Papers.«arxiv-2609.08783».measurable_allPairsClippedEst`,
  `Papers.«arxiv-2609.08783».integrable_allPairsUnclippedEst_sq_sub`,
  `Papers.«arxiv-2609.08783».integrable_allPairsClippedEst_sq_sub`: measurability and second-moment
  integrability.
* `Papers.«arxiv-2609.08783».allPairsQuadMatrix`,
  `Papers.«arxiv-2609.08783».allPairsQuadMatrix_frob_sq_le`,
  `Papers.«arxiv-2609.08783».allPairsQuadMatrix_mulVec_sq_le`: symmetric trace-1 block matrix
  `A_X` and Frobenius/projection bounds.
* `Papers.«arxiv-2609.08783».allPairs_condBias_le`,
  `Papers.«arxiv-2609.08783».allPairs_condVar_le`,
  `Papers.«arxiv-2609.08783».allPairs_condMSE_le`,
  `Papers.«arxiv-2609.08783».allPairsClipped_condMSE_le`: conditional risk bounds
  (`lem:pe-conditional risk-new`).
* `Papers.«arxiv-2609.08783».allPairs_generic_risk_bound`,
  `Papers.«arxiv-2609.08783».allPairs_optimal_rate` (and `_sSup` corollaries): unconditional and
  optimal-bandwidth risk rates (`prop:stable-est-lr`).

## Source correspondence

* `m.tex`, Appendix B and Appendix B.1 (`sec:est_num_stable`, lines 2364--2519):
  `prop:stable-est-lr`, `eq:stable-generic-risk`, `eq:stable-optimal-bandwidth`,
  `eq:stable-optimal-rate`, and `lem:pe-conditional risk-new`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

private lemma measurable_of_finset_partition_ap {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {g : α → γ} (hg : Measurable g) (F : γ → α → β) (hF : ∀ S : γ, Measurable (F S)) :
    Measurable (fun x => F (g x) x) := by
  intro A hA
  have hpre : (fun x => F (g x) x) ⁻¹' A = ⋃ S : γ, (g ⁻¹' {S}) ∩ (F S ⁻¹' A) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g x, rfl, h⟩, fun ⟨S, hS, hFA⟩ => hS ▸ hFA⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun S => (hg (measurableSet_singleton S)).inter ((hF S) hA)

private lemma measurableSet_stableRetainedPairs_mem {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (n N_max : ℕ) (κ h v0 : ℝ)
    (e : CellIndex d r × Fin n × Fin n) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
      e ∈ stableRetainedPairs hd r ψ X N_max κ h v0} := by
  classical
  let P (S : Finset (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d)) : Bool :=
    if hc : q < S.card ∧ S.card ≤ N_max ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 < e.2.2 then
      let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, hc.2.2.1⟩
      let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, hc.2.2.2.1⟩
      if κ ≤ scaledGramMinEig ψ (finsetNormCoords e.1 S X) ∧
        linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ h ∧
        v0 ≤ pairResidNormSq ψ (finsetNormCoords e.1 S X) r₀ s₀ then true else false
    else false
  have hP : ∀ S : Finset (Fin n), Measurable (P S) := fun S => by
    by_cases hc : q < S.card ∧ S.card ≤ N_max ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S ∧ e.2.1 < e.2.2
    · let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, hc.2.2.1⟩
      let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, hc.2.2.2.1⟩
      have hm1 := (continuous_scaledGramMinEig ψ).measurable.comp
        (measurable_finsetNormCoords e.1 S)
      have hm2 : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
          linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2))) :=
        (measurable_linfNorm d).comp (((measurable_normCoord e.1).comp
          (measurable_pi_apply e.2.1)).sub ((measurable_normCoord e.1).comp
            (measurable_pi_apply e.2.2)))
      have hm3 := (measurable_pairResidNormSq ψ r₀ s₀).comp (measurable_finsetNormCoords e.1 S)
      let T := {X : Fin n → EuclideanSpace ℝ (Fin d) |
        κ ≤ scaledGramMinEig ψ (finsetNormCoords e.1 S X) ∧
        linfNorm (normCoord e.1 (X e.2.1) - normCoord e.1 (X e.2.2)) ≤ h ∧
        v0 ≤ pairResidNormSq ψ (finsetNormCoords e.1 S X) r₀ s₀}
      have hT : MeasurableSet T := (measurableSet_le measurable_const hm1).inter
        ((measurableSet_le hm2 measurable_const).inter (measurableSet_le measurable_const hm3))
      have heqP : P S = fun X => if X ∈ T then true else false := by
        ext X; simp [P, hc, r₀, s₀, T]
      rw [heqP]
      exact Measurable.ite hT measurable_const measurable_const
    · simp only [P, hc, ↓reduceDIte]; exact measurable_const
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) |
      e ∈ stableRetainedPairs hd r ψ X N_max κ h v0} =
      (fun X => P (cellIndices hd r e.1 X) X) ⁻¹' {true} := by
    ext X
    simp only [Set.mem_ofPred_eq, mem_stableRetainedPairs_iff, isStableRetainedCell_def,
      Set.mem_preimage, Set.mem_singleton_iff, P]
    rw [← finsetNormCoords_cellIndices_comp hd r e.1 X,
      scaledGramMinEig_comp_cast (cellOccupancy_def hd r e.1 X), cellOccupancy_def]
    by_cases hc : q < (cellIndices hd r e.1 X).card ∧ (cellIndices hd r e.1 X).card ≤ N_max ∧
        e.2.1 ∈ cellIndices hd r e.1 X ∧ e.2.2 ∈ cellIndices hd r e.1 X ∧ e.2.1 < e.2.2
    · rw [dite_eq_left_of_eq_true (eq_true hc)]; split_ifs with hcond
      · exact ⟨fun _ => rfl, fun _ => ⟨⟨hc.1, hc.2.1, hcond.1⟩, hc.2.2.1, hc.2.2.2.1,
          hc.2.2.2.2, hcond.2.1, hcond.2.2⟩⟩
      · exact ⟨fun ⟨hscr, _, _, _, h1, h2⟩ => absurd ⟨hscr.2.2, h1, h2⟩ hcond, by simp⟩
    · rw [dite_eq_right_of_eq_false (eq_false hc)]
      exact ⟨fun ⟨⟨h1, h2, _⟩, hi, hj, hlt, _⟩ => absurd ⟨h1, h2, hi, hj, hlt⟩ hc, by simp⟩
  rw [heq]; exact measurable_of_cellIndices_partition hd r e.1 P hP (measurableSet_singleton true)

private lemma measurable_stableRetainedPairs {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (n N_max : ℕ) (κ h v0 : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      stableRetainedPairs hd r ψ X N_max κ h v0) := by
  refine measurable_to_countable' fun E => ?_
  have hpre : (fun X => stableRetainedPairs hd r ψ X N_max κ h v0) ⁻¹' {E} =
      (⋂ e ∈ E, {X | e ∈ stableRetainedPairs hd r ψ X N_max κ h v0}) ∩
        (⋂ e ∈ Eᶜ, {X | e ∉ stableRetainedPairs hd r ψ X N_max κ h v0}) := by
    ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_compl, Finset.ext_iff]
    exact ⟨fun hX => ⟨fun e he => (hX e).mpr he, fun e he hm => he ((hX e).mp hm)⟩,
      fun ⟨h1, h2⟩ e => ⟨fun hm => by_contra fun hn => h2 e hn hm, fun he => h1 e he⟩⟩
  rw [hpre]
  exact (MeasurableSet.biInter E.countable_toSet fun e _ =>
      measurableSet_stableRetainedPairs_mem hd r ψ n N_max κ h v0 e).inter
    (MeasurableSet.biInter Eᶜ.countable_toSet fun e _ =>
      (measurableSet_stableRetainedPairs_mem hd r ψ n N_max κ h v0 e).compl)

private lemma measurable_stableRetainedPairs_card {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (n N_max : ℕ) (κ h v0 : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      (stableRetainedPairs hd r ψ X N_max κ h v0).card) :=
  measurable_of_finset_partition_ap (measurable_stableRetainedPairs hd r ψ n N_max κ h v0)
    (fun E _ => E.card) fun _ => measurable_const

private lemma measurable_stablePairDist {d : ℕ} (r n : ℕ) (h : ℝ)
    (e : CellIndex d r × Fin n × Fin n) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) => stablePairDist r X h e) := by
  simp_rw [stablePairDist_def]
  exact ((((continuous_normCoord e.1).comp (continuous_apply e.2.1)).sub
    ((continuous_normCoord e.1).comp (continuous_apply e.2.2))).norm.pow 2).div_const
      _|>.measurable

private lemma measurable_stableWeight {d ℓ q : ℕ} (hd : 0 < d) (r n : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    (e : CellIndex d r × Fin n × Fin n) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      stableWeight hd r ψ X N_max κ h v0 lam e) := by
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      stableWeight hd r ψ X N_max κ h v0 lam e) = fun X =>
      let E := stableRetainedPairs hd r ψ X N_max κ h v0
      (E.card : ℝ)⁻¹ - ((E.card : ℝ)⁻¹ * ∑ e' ∈ E, stablePairDist r X h e') *
        (stablePairDist r X h e - (E.card : ℝ)⁻¹ * ∑ e' ∈ E, stablePairDist r X h e') /
        (∑ e' ∈ E, (stablePairDist r X h e' -
          (E.card : ℝ)⁻¹ * ∑ e'' ∈ E, stablePairDist r X h e'') ^ 2 +
          lam * (E.card : ℝ)) := by
    ext X; simp only [stableWeight_def, stableAvgDist_def, stableSumSqDist_def]
  rw [heq]
  refine measurable_of_finset_partition_ap (measurable_stableRetainedPairs hd r ψ n N_max κ h v0)
    (fun E X => (E.card : ℝ)⁻¹ - ((E.card : ℝ)⁻¹ * ∑ e' ∈ E, stablePairDist r X h e') *
      (stablePairDist r X h e - (E.card : ℝ)⁻¹ * ∑ e' ∈ E, stablePairDist r X h e') /
      (∑ e' ∈ E, (stablePairDist r X h e' -
        (E.card : ℝ)⁻¹ * ∑ e'' ∈ E, stablePairDist r X h e'') ^ 2 + lam * (E.card : ℝ)))
    fun E => ?_
  have hsBar : Measurable (fun X => (E.card : ℝ)⁻¹ * ∑ e' ∈ E, stablePairDist r X h e') :=
    measurable_const.mul (Finset.measurable_sum E fun e' _ => measurable_stablePairDist r n h e')
  have hSs := Finset.measurable_sum E fun e' _ =>
    ((measurable_stablePairDist r n h e').sub hsBar).pow_const 2
  exact measurable_const.sub
    ((hsBar.mul ((measurable_stablePairDist r n h e).sub hsBar)).div (hSs.add measurable_const))

private lemma measurable_stablePairContrastGlobal {d ℓ q : ℕ} (hd : 0 < d) (r n : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (e : CellIndex d r × Fin n × Fin n) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) =>
      stablePairContrastGlobal hd r ψ X e) := by
  simp_rw [stablePairContrastGlobal_def]
  refine measurable_of_cellIndices_partition hd r e.1
    (fun S X => if he : e.2.1 ∈ S ∧ e.2.2 ∈ S then
      let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, he.1⟩
      let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, he.2⟩
      let U := finsetNormCoords e.1 S X
      finsetLiftVec S ((Real.sqrt (pairResidNormSq ψ U r₀ s₀))⁻¹ •
        (residMatrix ψ U *ᵥ pairContrast r₀ s₀))
    else 0) fun S => ?_
  by_cases he : e.2.1 ∈ S ∧ e.2.2 ∈ S
  · simp only [he]
    let r₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.1, he.1⟩
    let s₀ := (S.orderIsoOfFin rfl).symm ⟨e.2.2, he.2⟩
    refine measurable_finsetLiftVec S (Measurable.smul
      ((Real.continuous_sqrt.measurable.comp ((measurable_pairResidNormSq ψ r₀ s₀).comp
        (measurable_finsetNormCoords e.1 S))).inv) (measurable_pi_iff.mpr fun i => ?_))
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      (((measurable_residMatrix ψ).comp (measurable_finsetNormCoords e.1 S)).eval_matrix
        (i := i) (j := j)).mul measurable_const
  · simp only [he]; exact measurable_const

theorem measurable_allPairsUnclippedEst (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    (n : ℕ) :
    Measurable (allPairsUnclippedEst c hd r (n := n) ψ N_max κ h v0 lam) := by
  have heq : allPairsUnclippedEst c hd r (n := n) ψ N_max κ h v0 lam = fun ω =>
      if 0 < (stableRetainedPairs hd r ψ ω.1 N_max κ h v0).card then
        ∑ e ∈ stableRetainedPairs hd r ψ ω.1 N_max κ h v0,
          stableWeight hd r ψ ω.1 N_max κ h v0 lam e *
            (stablePairContrastGlobal hd r ψ ω.1 e ⬝ᵥ ω.2) ^ 2
      else c.vMin := by
    ext ω; rw [allPairsUnclippedEst_def]; simp_rw [stablePairStat_def]
  rw [heq]
  refine measurable_of_finset_partition_ap
    ((measurable_stableRetainedPairs hd r ψ n N_max κ h v0).comp measurable_fst)
    (fun E (ω : SampleSpace c.d n) => if 0 < E.card then
      ∑ e ∈ E, stableWeight hd r ψ ω.1 N_max κ h v0 lam e *
        (stablePairContrastGlobal hd r ψ ω.1 e ⬝ᵥ ω.2) ^ 2
    else c.vMin) fun E => ?_
  split_ifs
  · exact Finset.measurable_sum E fun e _ =>
      ((measurable_stableWeight hd r n ψ N_max κ h v0 lam e).comp measurable_fst).mul
        ((Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply i).comp
            ((measurable_stablePairContrastGlobal hd r n ψ e).comp measurable_fst)).mul
            ((measurable_pi_apply i).comp measurable_snd)).pow_const 2)
  · exact measurable_const

private lemma continuous_clipInterval (a b : ℝ) : Continuous (fun z : ℝ => clipInterval a b z) := by
  simp only [clipInterval_def]; exact continuous_const.min (continuous_const.max continuous_id)

theorem measurable_allPairsClippedEst (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    (n : ℕ) :
    Measurable (allPairsClippedEst c hd r (n := n) ψ N_max κ h v0 lam) := by
  have heq : allPairsClippedEst c hd r (n := n) ψ N_max κ h v0 lam = fun ω =>
      clipInterval c.vMin c.vMax (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam ω) :=
    funext fun ω => allPairsClippedEst_def c hd r ψ N_max κ h v0 lam ω
  rw [heq]
  exact (continuous_clipInterval c.vMin c.vMax).measurable.comp
    (measurable_allPairsUnclippedEst c hd r ψ N_max κ h v0 lam n)

private lemma integrable_sum_pow_four_pi (c : ModelConstants) {θ : RegressionParam c.d}
    {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin c.d)}
    (herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) :
    let μ := Measure.pi fun i : Fin n => θ.Q (x i)
    Integrable (fun ε : Fin n → ℝ => ∑ i : Fin n, ε i ^ 4) μ ∧
      ∫ ε : Fin n → ℝ, (∑ i : Fin n, ε i ^ 4) ∂μ ≤ (n : ℝ) * c.M4 := by
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have herr' := fun i => (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i)
  have hint : ∀ i : Fin n, Integrable (fun ε : Fin n → ℝ => ε i ^ 4)
      (Measure.pi fun j => θ.Q (x j)) := fun i =>
    (measurePreserving_eval (fun j => θ.Q (x j)) i).integrable_comp_of_integrable (herr' i).2.2.1
  refine ⟨integrable_finsetSum Finset.univ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ => hint i]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hi_eq : (∫ u : ℝ, u ^ 4 ∂Measure.map (Function.eval i) (Measure.pi fun j => θ.Q (x j))) =
      ∫ a : Fin n → ℝ, a i ^ 4 ∂(Measure.pi fun j => θ.Q (x j)) :=
    integral_map (measurable_pi_apply i).aemeasurable
      ((measurable_id' (α := ℝ)).pow_const 4).aestronglyMeasurable
  rw [← hi_eq, (measurePreserving_eval (fun j => θ.Q (x j)) i).map_eq]; exact (herr' i).2.2.2

private lemma allPairsUnclippedEst_fiber_bound (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {ℓ q n : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ)
    {κ h v0 lam : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hv0 : 0 < v0) (hlam : 0 < lam)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) (x : Fin n → EuclideanSpace ℝ (Fin c.d))
    {B_f : ℝ} (hBf : 0 ≤ B_f) (hf_sq : ∑ i : Fin n, θ.f (x i) ^ 2 ≤ B_f)
    (herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) :
    let K := 2 * ((1 + (c.d : ℝ) ^ 2 / lam) ^ 2 * (8 * B_f ^ 2 + 8 * (n : ℝ)) +
      c.vMax ^ 2 + (c.vMax - c.vMin) ^ 2 + 1)
    let g : (Fin n → ℝ) → ℝ := fun ε =>
      (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
        θ.sigmaSq) ^ 2
    Integrable g (Measure.pi fun i => θ.Q (x i)) ∧
      ∫ ε, ‖g ε‖ ∂(Measure.pi fun i => θ.Q (x i)) ≤ K * (1 + (n : ℝ) * c.M4) := by
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  let C_w : ℝ := 1 + (c.d : ℝ) ^ 2 / lam
  let K : ℝ := 2 * (C_w ^ 2 * (8 * B_f ^ 2 + 8 * (n : ℝ)) + c.vMax ^ 2 + (c.vMax - c.vMin) ^ 2 + 1)
  have hθ' := (InTheta_def c θ).mp hθ
  have hpt : ∀ ε : Fin n → ℝ,
      (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
        θ.sigmaSq) ^ 2 ≤ K * (1 + ∑ i : Fin n, ε i ^ 4) := fun ε => by
    have hsum4 : 0 ≤ ∑ i : Fin n, ε i ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
    rw [allPairsUnclippedEst_def]; dsimp only
    split_ifs with hE
    · let y : Fin n → ℝ := fun i => θ.f (x i) + ε i
      have hy_sq : ∑ i : Fin n, y i ^ 2 ≤ 2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2 := by
        have h1 : ∑ i : Fin n, y i ^ 2 ≤ ∑ i : Fin n, (2 * θ.f (x i) ^ 2 + 2 * ε i ^ 2) :=
          Finset.sum_le_sum fun i _ => by dsimp only [y]; nlinarith [sq_nonneg (θ.f (x i) - ε i)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1; linarith
      have hstat_le : ∀ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
          stablePairStat hd r ψ x y e ≤ 2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2 := fun e he => by
        rw [stablePairStat_def]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (stablePairContrastGlobal hd r ψ x e) y
        have hu : ∑ i : Fin n, stablePairContrastGlobal hd r ψ x e i ^ 2 = 1 := by
          simpa [dotProduct, sq] using stablePairContrastGlobal_unit hd r ψ x hκ hv0 he
        rw [hu, one_mul] at hcs; exact hcs.trans hy_sq
      have hsum_nn2 : 0 ≤ 2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2 := by
        have : 0 ≤ ∑ i : Fin n, ε i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity
      have hest_abs : |∑ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
          stableWeight hd r ψ x N_max κ h v0 lam e * stablePairStat hd r ψ x y e| ≤
          C_w * (2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2) := by
        calc |∑ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
              stableWeight hd r ψ x N_max κ h v0 lam e * stablePairStat hd r ψ x y e|
            ≤ ∑ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
                |stableWeight hd r ψ x N_max κ h v0 lam e * stablePairStat hd r ψ x y e| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
                |stableWeight hd r ψ x N_max κ h v0 lam e| *
                  (2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2) :=
              Finset.sum_le_sum fun e he => by
                rw [abs_mul, abs_of_nonneg (a := stablePairStat hd r ψ x y e)
                  (by rw [stablePairStat_def]; positivity)]
                exact mul_le_mul_of_nonneg_left (hstat_le e he) (abs_nonneg _)
          _ = (∑ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
                |stableWeight hd r ψ x N_max κ h v0 lam e|) *
                  (2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ C_w * (2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2) :=
              mul_le_mul_of_nonneg_right (sum_abs_stableWeight_le hd r ψ x N_max hh hlam hE)
                hsum_nn2
      have hcs2 : (∑ i : Fin n, ε i ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ε i ^ 4 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin n => (1 : ℝ)) (fun i => ε i ^ 2)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        exact h1.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ => by ring))
      have hquad_le : (2 * B_f + 2 * ∑ i : Fin n, ε i ^ 2) ^ 2 ≤
          (8 * B_f ^ 2 + 8 * (n : ℝ)) * (1 + ∑ i : Fin n, ε i ^ 4) := by
        have hBf2 : 0 ≤ 8 * B_f ^ 2 := by positivity
        nlinarith [sq_nonneg (B_f - ∑ i : Fin n, ε i ^ 2), hcs2]
      have hest_sq : (∑ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
          stableWeight hd r ψ x N_max κ h v0 lam e * stablePairStat hd r ψ x y e) ^ 2 ≤
          C_w ^ 2 * (8 * B_f ^ 2 + 8 * (n : ℝ)) * (1 + ∑ i : Fin n, ε i ^ 4) := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hest_abs 2).trans (by
          rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hquad_le (sq_nonneg C_w))
      have hs : θ.sigmaSq ^ 2 ≤ c.vMax ^ 2 :=
        pow_le_pow_left₀ (c.zero_lt_vMin.le.trans hθ'.2.2.1) hθ'.2.2.2.1 2
      have hK_ge : 2 * (C_w ^ 2 * (8 * B_f ^ 2 + 8 * (n : ℝ)) + c.vMax ^ 2) ≤ K := by
        dsimp only [K]; nlinarith [sq_nonneg (c.vMax - c.vMin)]
      have hCw2 : 0 ≤ C_w ^ 2 * (8 * B_f ^ 2 + 8 * (n : ℝ)) := by positivity
      nlinarith [sq_nonneg c.vMax, sq_nonneg ((∑ e ∈ stableRetainedPairs hd r ψ x N_max κ h v0,
        stableWeight hd r ψ x N_max κ h v0 lam e * stablePairStat hd r ψ x y e) + θ.sigmaSq)]
    · have hsub : (c.vMin - θ.sigmaSq) ^ 2 ≤ (c.vMax - c.vMin) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [hθ'.2.2.1, hθ'.2.2.2.1], by linarith [hθ'.2.2.1, hθ'.2.2.2.1]⟩) 2
      have hK_ge : (c.vMax - c.vMin) ^ 2 ≤ K := by
        dsimp only [K]
        have : 0 ≤ C_w ^ 2 * (8 * B_f ^ 2 + 8 * (n : ℝ)) + c.vMax ^ 2 := by positivity
        nlinarith
      nlinarith
  have hg_meas : Measurable (fun ε : Fin n → ℝ =>
      (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
        θ.sigmaSq) ^ 2) :=
    (((measurable_allPairsUnclippedEst c hd r ψ N_max κ h v0 lam n).comp
      (measurable_const.prodMk (measurable_pi_iff.mpr fun i =>
        measurable_const.add (measurable_pi_apply i)))).sub_const θ.sigmaSq).pow_const 2
  have hK_pos : 0 < K := by positivity
  obtain ⟨hsum_int, hsum_le⟩ := integrable_sum_pow_four_pi c herr
  have hdom_int : Integrable (fun ε : Fin n → ℝ => K * (1 + ∑ i : Fin n, ε i ^ 4))
      (Measure.pi fun i => θ.Q (x i)) := ((integrable_const (1 : ℝ)).add hsum_int).const_mul K
  have hg_int := hdom_int.mono' hg_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ε => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ε)
  refine ⟨hg_int, ?_⟩
  have h1 : ∫ ε, ‖(allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
      (x, fun i => θ.f (x i) + ε i) - θ.sigmaSq) ^ 2‖ ∂(Measure.pi fun i => θ.Q (x i)) ≤
      ∫ ε, K * (1 + ∑ i : Fin n, ε i ^ 4) ∂(Measure.pi fun i => θ.Q (x i)) :=
    integral_mono hg_int.norm hdom_int fun ε => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ε
  have h2 : ∫ ε, K * (1 + ∑ i : Fin n, ε i ^ 4) ∂(Measure.pi fun i => θ.Q (x i)) =
      K * (1 + ∫ ε, ∑ i : Fin n, ε i ^ 4 ∂(Measure.pi fun i => θ.Q (x i))) := by
    rw [integral_const_mul, integral_add (integrable_const _) hsum_int, integral_const,
      probReal_univ, one_smul]
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (by linarith) hK_pos.le)

private lemma memLp_allPairsUnclippedEst_fiber (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {ℓ q n : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ)
    {κ h v0 lam : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hv0 : 0 < v0) (hlam : 0 < lam)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) (x : Fin n → EuclideanSpace ℝ (Fin c.d))
    (herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) :
    MemLp (fun ε : Fin n → ℝ =>
      allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i))
      2 (errorPiKernel θ.Q n x) := by
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have hobs : Measurable (fun ε : Fin n → ℝ =>
      allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i)) :=
    (measurable_allPairsUnclippedEst c hd r ψ N_max κ h v0 lam n).comp
      (measurable_const.prodMk (measurable_pi_iff.mpr fun i =>
        measurable_const.add (measurable_pi_apply i)))
  rw [memLp_two_iff_integrable_sq hobs.aestronglyMeasurable,
    errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
  have hsub := (allPairsUnclippedEst_fiber_bound c hd r ψ N_max hκ hh hv0 hlam hθ x
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl herr).1
  refine ((hsub.const_mul 2).add (integrable_const (2 * θ.sigmaSq ^ 2))).mono'
    (hobs.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ε => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
    (x, fun i => θ.f (x i) + ε i) - 2 * θ.sigmaSq)]

theorem integrable_allPairsUnclippedEst_sq_sub (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {ℓ q n : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ)
    {κ h v0 lam : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hv0 : 0 < v0) (hlam : 0 < lam)
    {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    Integrable (fun ω : SampleSpace c.d n =>
      (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
        (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) := by
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by rw [designPiMeasure_def]; infer_instance
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  let g : SampleSpace c.d n → ℝ := fun ω =>
    (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
      (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
  have hg_meas : Measurable g :=
    (((measurable_allPairsUnclippedEst c hd r ψ N_max κ h v0 lam n).comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
        (θ.measurable_f.comp ((measurable_pi_apply i).comp measurable_fst)).add
          ((measurable_pi_apply i).comp measurable_snd)))).sub_const θ.sigmaSq).pow_const 2
  let B_f : ℝ := (n : ℝ) * c.L ^ 2
  have hBf_nn : 0 ≤ B_f := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  have hf_le : ∀ x : Fin n → EuclideanSpace ℝ (Fin c.d), (∀ i, x i ∈ unitCube c.d) →
      ∑ i : Fin n, θ.f (x i) ^ 2 ≤ B_f := fun x hx =>
    (Finset.sum_le_sum fun i _ => (sq_abs (θ.f (x i))).symm ▸
      pow_le_pow_left₀ (abs_nonneg _) (abs_f_le_of_inTheta hθ (hx i)) 2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [jointSampleLaw_def]
  refine (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine (ae_mem_unitCube_and_errorMomentsAt_of_inTheta hθ n).mono fun x ⟨hx_cube, herr⟩ => ?_
    rw [errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
    exact (allPairsUnclippedEst_fiber_bound c hd r ψ N_max hκ hh hv0 hlam hθ x hBf_nn
      (hf_le x hx_cube) herr).1
  · let K : ℝ := 2 * ((1 + (c.d : ℝ) ^ 2 / lam) ^ 2 * (8 * B_f ^ 2 + 8 * (n : ℝ)) +
      c.vMax ^ 2 + (c.vMax - c.vMin) ^ 2 + 1)
    refine (integrable_const (K * (1 + (n : ℝ) * c.M4))).mono'
      (hg_meas.norm.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable ?_
    refine (ae_mem_unitCube_and_errorMomentsAt_of_inTheta hθ n).mono fun x ⟨hx_cube, herr⟩ => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
    exact (allPairsUnclippedEst_fiber_bound c hd r ψ N_max hκ hh hv0 hlam hθ x hBf_nn
      (hf_le x hx_cube) herr).2

theorem integrable_allPairsClippedEst_sq_sub (c : ModelConstants) (hd : 0 < c.d) (r : ℕ)
    {ℓ q n : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ)
    (κ h v0 lam : ℝ) {θ : RegressionParam c.d} (hθ : InTheta c θ) :
    Integrable (fun ω : SampleSpace c.d n =>
      (allPairsClippedEst c hd r ψ N_max κ h v0 lam
        (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) := by
  have : IsProbabilityMeasure (jointSampleLaw θ n) :=
    isProbabilityMeasure_jointSampleLaw_of_inTheta hθ n
  have hmeas : Measurable (fun ω : SampleSpace c.d n =>
      (allPairsClippedEst c hd r ψ N_max κ h v0 lam
        (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2) :=
    (((measurable_allPairsClippedEst c hd r ψ N_max κ h v0 lam n).comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
        (θ.measurable_f.comp ((measurable_pi_apply i).comp measurable_fst)).add
          ((measurable_pi_apply i).comp measurable_snd)))).sub_const θ.sigmaSq).pow_const 2
  refine (integrable_const ((c.vMax - c.vMin) ^ 2)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), allPairsClippedEst_def, ← sq_abs]
  have hm := clipInterval_mem_Icc c.vMin_le_vMax
    (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (ω.1, fun i => θ.f (ω.1 i) + ω.2 i))
  have hsig := (InTheta_def c θ).mp hθ
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hm.1, hsig.2.2.2.1], by linarith [hm.2, hsig.2.2.1]⟩) 2

/-! ### 4. Conditional bias, variance, and MSE (`lem:pe-conditional risk-new`) -/

/-- Quadratic-form matrix `A_X = ∑_{e ∈ ℰ_n} w_e u_e u_eᵀ` (`eq:pe-quadratic-form`,
`m.tex:2431`). -/
noncomputable def allPairsQuadMatrix {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
    stableWeight hd r ψ X N_max κ h v0 lam e •
      Matrix.vecMulVec (stablePairContrastGlobal hd r ψ X e)
        (stablePairContrastGlobal hd r ψ X e)

lemma allPairsQuadMatrix_apply {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 lam : ℝ) (i j : Fin n) :
    allPairsQuadMatrix hd r ψ X N_max κ h v0 lam i j =
      ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
        stableWeight hd r ψ X N_max κ h v0 lam e *
          stablePairContrastGlobal hd r ψ X e i *
          stablePairContrastGlobal hd r ψ X e j := by
  simp only [allPairsQuadMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma allPairsQuadMatrix_isSymm {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 lam : ℝ) :
    (allPairsQuadMatrix hd r ψ X N_max κ h v0 lam).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, allPairsQuadMatrix_apply]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma allPairsQuadMatrix_trace {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) {κ h v0 lam : ℝ}
    (hκ : 0 < κ) (hv0 : 0 < v0)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card) :
    (allPairsQuadMatrix hd r ψ X N_max κ h v0 lam).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, allPairsQuadMatrix_apply]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun e he => ?_).trans
    (stableWeight_sum_eq_one hd r ψ X N_max κ h v0 lam hM)
  have hu := stablePairContrastGlobal_unit hd r ψ X hκ hv0 he
  calc ∑ i : Fin n, stableWeight hd r ψ X N_max κ h v0 lam e *
          stablePairContrastGlobal hd r ψ X e i * stablePairContrastGlobal hd r ψ X e i
      = stableWeight hd r ψ X N_max κ h v0 lam e *
          (stablePairContrastGlobal hd r ψ X e ⬝ᵥ stablePairContrastGlobal hd r ψ X e) := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = stableWeight hd r ψ X N_max κ h v0 lam e := by rw [hu, mul_one]

lemma allPairsQuadMatrix_quad_eq {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 lam : ℝ) (Y : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n,
        allPairsQuadMatrix hd r ψ X N_max κ h v0 lam i j * Y i * Y j =
      ∑ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
        stableWeight hd r ψ X N_max κ h v0 lam e *
          (stablePairContrastGlobal hd r ψ X e ⬝ᵥ Y) ^ 2 := by
  simp only [allPairsQuadMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma allPairsUnclippedEst_eq_quadForm (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) (κ h v0 lam : ℝ)
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin c.d)) (Y : Fin n → ℝ)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card) :
    allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (X, Y) =
      ∑ i : Fin n, ∑ j : Fin n,
        allPairsQuadMatrix hd r ψ X N_max κ h v0 lam i j * Y i * Y j := by
  rw [allPairsUnclippedEst_def]
  split_ifs with hE
  · rw [allPairsQuadMatrix_quad_eq]
    exact Finset.sum_congr rfl fun e _ => by rw [stablePairStat_def]
  · exact absurd (Nat.lt_of_lt_of_le Nat.zero_lt_one hM) hE

private lemma sum_pair_block_le {d ℓ q n : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) (κ h v0 : ℝ)
    (g : CellIndex d r × Fin n × Fin n → CellIndex d r × Fin n × Fin n → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hdisj : ∀ e₁ ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
      ∀ e₂ ∈ stableRetainedPairs hd r ψ X N_max κ h v0, e₁.1 ≠ e₂.1 → g e₁ e₂ = 0)
    (hdiag : ∀ e₁ ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
      ∀ e₂ ∈ stableRetainedPairs hd r ψ X N_max κ h v0, e₁.1 = e₂.1 → g e₁ e₂ ≤ B) :
    ∑ e₁ ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
      ∑ e₂ ∈ stableRetainedPairs hd r ψ X N_max κ h v0, g e₁ e₂ ≤
      ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ) * ((N_max.choose 2 : ℝ) * B) := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  refine (Finset.sum_le_sum fun e₁ he₁ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hsub : ∑ e₂ ∈ E, g e₁ e₂ =
      ∑ e₂ ∈ cellStableRetainedPairs hd r ψ X N_max κ h v0 e₁.1, g e₁ e₂ :=
    (Finset.sum_subset (fun e₂ he₂ =>
        ((mem_cellStableRetainedPairs_iff hd r ψ X N_max κ h v0 e₁.1 e₂).mp he₂).1)
      fun e₂ he₂ hnot => hdisj e₁ he₁ e₂ he₂ fun heq =>
        hnot ((mem_cellStableRetainedPairs_iff hd r ψ X N_max κ h v0 e₁.1 e₂).mpr
          ⟨he₂, heq.symm⟩)).symm
  rw [hsub]
  refine (Finset.sum_le_sum fun e₂ he₂ => ?_).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_cellStableRetainedPairs_le hd r ψ X N_max κ h v0 e₁.1)) hB)
  have hm := (mem_cellStableRetainedPairs_iff hd r ψ X N_max κ h v0 e₁.1 e₂).mp he₂
  exact hdiag e₁ he₁ e₂ hm.1 hm.2.symm

private lemma sum_weighted_outer_quad_ap {n : ℕ} {ι : Type*} (E : Finset ι)
    (u : ι → Fin n → ℝ) (α : ι → ℝ) :
    ∑ i : Fin n, (∑ e ∈ E, α e * u e i) ^ 2 =
      ∑ e₁ ∈ E, ∑ e₂ ∈ E, α e₁ * α e₂ * (u e₁ ⬝ᵥ u e₂) := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ i : Fin n, (∑ e₁ ∈ E, ∑ e₂ ∈ E, (α e₁ * u e₁ i) * (α e₂ * u e₂ i)) =
      ∑ e₁ ∈ E, ∑ e₂ ∈ E, α e₁ * α e₂ * (u e₁ i * u e₂ i) :=
    fun _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1]; rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := E)]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := E)]
  refine Finset.sum_congr rfl fun e₂ _ => ?_; simp only [dotProduct, Finset.mul_sum]

private lemma stablePairContrastGlobal_dot_sq_le_one {d ℓ q n : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {N_max : ℕ} {κ h v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0)
    {e₁ e₂ : CellIndex d r × Fin n × Fin n}
    (he₁ : e₁ ∈ stableRetainedPairs hd r ψ X N_max κ h v0)
    (he₂ : e₂ ∈ stableRetainedPairs hd r ψ X N_max κ h v0) :
    (stablePairContrastGlobal hd r ψ X e₁ ⬝ᵥ stablePairContrastGlobal hd r ψ X e₂) ^ 2 ≤ 1 := by
  have hu₁ : ∑ i : Fin n, stablePairContrastGlobal hd r ψ X e₁ i ^ 2 = 1 := by
    simpa [dotProduct, sq] using stablePairContrastGlobal_unit hd r ψ X hκ hv0 he₁
  have hu₂ : ∑ i : Fin n, stablePairContrastGlobal hd r ψ X e₂ i ^ 2 = 1 := by
    simpa [dotProduct, sq] using stablePairContrastGlobal_unit hd r ψ X hκ hv0 he₂
  simpa [dotProduct, hu₁, hu₂] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (stablePairContrastGlobal hd r ψ X e₁) (stablePairContrastGlobal hd r ψ X e₂)

theorem allPairsQuadMatrix_frob_sq_le {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) {κ h v0 lam : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hv0 : 0 < v0) (hlam : 0 < lam)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card) :
    (allPairsQuadMatrix hd r ψ X N_max κ h v0 lam *
        allPairsQuadMatrix hd r ψ X N_max κ h v0 lam).trace ≤
      (N_max.choose 2 : ℝ) * (1 + (d : ℝ) ^ 2 / lam) ^ 2 /
        ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ) := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  set w := stableWeight hd r ψ X N_max κ h v0 lam
  set u := stablePairContrastGlobal hd r ψ X
  let C_w : ℝ := 1 + (d : ℝ) ^ 2 / lam
  have hM_pos : (0 : ℝ) < E.card := by positivity
  rw [← sum_sq_eq_trace_mul_self (allPairsQuadMatrix_isSymm hd r ψ X N_max κ h v0 lam)]
  have hexp : ∑ i : Fin n, ∑ j : Fin n, allPairsQuadMatrix hd r ψ X N_max κ h v0 lam i j ^ 2 =
      ∑ e₁ ∈ E, ∑ e₂ ∈ E, w e₁ * w e₂ * (u e₁ ⬝ᵥ u e₂) ^ 2 := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, allPairsQuadMatrix hd r ψ X N_max κ h v0 lam i j ^ 2 =
        ∑ e₁ ∈ E, ∑ e₂ ∈ E, (w e₁ * u e₁ i) * (w e₂ * u e₂ i) * (u e₁ ⬝ᵥ u e₂) := fun i => by
      simp only [allPairsQuadMatrix_apply]
      exact sum_weighted_outer_quad_ap E u (fun e => w e * u e i)
    simp_rw [hinner]; rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := E)]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := E)]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [sq, ← mul_assoc]
    have hd : (w e₁ * w e₂ * (u e₁ ⬝ᵥ u e₂)) * ∑ i : Fin n, u e₁ i * u e₂ i =
        ∑ i : Fin n, w e₁ * u e₁ i * (w e₂ * u e₂ i) * (u e₁ ⬝ᵥ u e₂) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact hd.symm
  rw [hexp]
  have hblk := sum_pair_block_le hd r ψ X N_max κ h v0
    (fun e₁ e₂ => w e₁ * w e₂ * (u e₁ ⬝ᵥ u e₂) ^ 2) (B := (C_w / (E.card : ℝ)) ^ 2) (by positivity)
    (fun e₁ _ e₂ _ hne => by
      rw [stablePairContrastGlobal_disjoint_dot hd r ψ X hne, zero_pow two_ne_zero, mul_zero])
    (fun e₁ he₁ e₂ he₂ _ => by
      have hw₁ := abs_stableWeight_le hd r ψ X N_max hh hlam hM he₁
      have hw₂ := abs_stableWeight_le hd r ψ X N_max hh hlam hM he₂
      have hd_le := stablePairContrastGlobal_dot_sq_le_one hd r ψ X hκ hv0 he₁ he₂
      refine (mul_le_mul (le_trans (le_abs_self _) (abs_mul _ _).le) hd_le
        (sq_nonneg _) (by positivity)).trans ?_
      rw [mul_one, sq]; exact mul_le_mul hw₁ hw₂ (abs_nonneg _) (by positivity))
  refine hblk.trans_eq ?_; dsimp only [C_w]; field_simp [hM_pos.ne']; ring

theorem allPairsQuadMatrix_mulVec_sq_le {d ℓ q : ℕ} (hd : 0 < d) (r : ℕ)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (N_max : ℕ) {κ h v0 lam : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hv0 : 0 < v0) (hlam : 0 < lam)
    (hM : 1 ≤ (stableRetainedPairs hd r ψ X N_max κ h v0).card)
    (fVec : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ e ∈ stableRetainedPairs hd r ψ X N_max κ h v0,
      (stablePairContrastGlobal hd r ψ X e ⬝ᵥ fVec) ^ 2 ≤ B) :
    ∑ i : Fin n, (∑ j : Fin n,
        allPairsQuadMatrix hd r ψ X N_max κ h v0 lam i j * fVec j) ^ 2 ≤
      (N_max.choose 2 : ℝ) * (1 + (d : ℝ) ^ 2 / lam) ^ 2 * B /
        ((stableRetainedPairs hd r ψ X N_max κ h v0).card : ℝ) := by
  set E := stableRetainedPairs hd r ψ X N_max κ h v0
  set w := stableWeight hd r ψ X N_max κ h v0 lam
  set u := stablePairContrastGlobal hd r ψ X
  let C_w : ℝ := 1 + (d : ℝ) ^ 2 / lam
  have hM_pos : (0 : ℝ) < E.card := by positivity
  let α : CellIndex d r × Fin n × Fin n → ℝ := fun e => w e * (u e ⬝ᵥ fVec)
  have hrow : ∀ i : Fin n, ∑ j : Fin n,
      allPairsQuadMatrix hd r ψ X N_max κ h v0 lam i j * fVec j = ∑ e ∈ E, α e * u e i :=
    fun i => by
      simp only [allPairsQuadMatrix_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [α, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [(Finset.sum_congr rfl fun i _ => by rw [hrow i]).trans (sum_weighted_outer_quad_ap E u α)]
  have hblk := sum_pair_block_le hd r ψ X N_max κ h v0
    (fun e₁ e₂ => α e₁ * α e₂ * (u e₁ ⬝ᵥ u e₂)) (B := (C_w / (E.card : ℝ)) ^ 2 * B) (by positivity)
    (fun e₁ _ e₂ _ hne => by rw [stablePairContrastGlobal_disjoint_dot hd r ψ X hne, mul_zero])
    (fun e₁ he₁ e₂ he₂ _ => by
      have hw₁ := abs_stableWeight_le hd r ψ X N_max hh hlam hM he₁
      have hw₂ := abs_stableWeight_le hd r ψ X N_max hh hlam hM he₂
      have hd_abs : |u e₁ ⬝ᵥ u e₂| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
        (stablePairContrastGlobal_dot_sq_le_one hd r ψ X hκ hv0 he₁ he₂)
      have hf12 : |u e₁ ⬝ᵥ fVec| * |u e₂ ⬝ᵥ fVec| ≤ B := by
        nlinarith [sq_nonneg (|u e₁ ⬝ᵥ fVec| - |u e₂ ⬝ᵥ fVec|),
          sq_abs (u e₁ ⬝ᵥ fVec), sq_abs (u e₂ ⬝ᵥ fVec), hf e₁ he₁, hf e₂ he₂]
      refine (le_abs_self _).trans ?_
      rw [show |α e₁ * α e₂ * (u e₁ ⬝ᵥ u e₂)| =
          (|w e₁| * |w e₂|) * (|u e₁ ⬝ᵥ fVec| * |u e₂ ⬝ᵥ fVec|) * |u e₁ ⬝ᵥ u e₂| by
        simp only [α, abs_mul]; ring, sq]
      exact (mul_le_mul (mul_le_mul (mul_le_mul hw₁ hw₂ (abs_nonneg _) (by positivity)) hf12
        (by positivity) (by positivity)) hd_abs (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _))
  refine hblk.trans_eq ?_; dsimp only [C_w]; field_simp [hM_pos.ne']; ring

private lemma quadForm_affine_expand_ap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (fVec ε : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, A i j * (fVec i + ε i) * (fVec j + ε j)) =
      (∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * fVec j) +
        2 * (∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) * ε i) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * ε i * ε j) := by
  have h1 : (∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * ε j) =
      ∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) * ε i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [hA.apply i j]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, A i j * ε i * fVec j) =
      ∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) * ε i :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : (∑ i : Fin n, ∑ j : Fin n, A i j * (fVec i + ε i) * (fVec j + ε j)) =
      (∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * fVec j) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * ε j) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * ε i * fVec j) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * ε i * ε j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma allPairs_condExp_eq (c : ModelConstants) (hd : 0 < c.d) (r : ℕ) {ℓ q n : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) (N_max : ℕ) {κ h v0 lam : ℝ}
    (hκ : 0 < κ) (hv0 : 0 < v0) (θ : RegressionParam c.d)
    (x : Fin n → EuclideanSpace ℝ (Fin c.d))
    (hM : 1 ≤ (stableRetainedPairs hd r ψ x N_max κ h v0).card)
    (herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) :
    condExpGivenX θ (fun ω => allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
      (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)) x =
      θ.sigmaSq + ∑ i : Fin n, ∑ j : Fin n,
        allPairsQuadMatrix hd r ψ x N_max κ h v0 lam i j * θ.f (x i) * θ.f (x j) := by
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have herr' := fun i => (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i)
  have h2 : ∀ i, Integrable (fun u : ℝ => u ^ 2) (θ.Q (x i)) := fun i =>
    (herr i).integrable_pow (this i) (k := 2) (by omega)
  have h1 : ∀ i, Integrable (fun u : ℝ => u) (θ.Q (x i)) := fun i => by
    simpa using (herr i).integrable_pow (this i) (k := 1) (by omega)
  let A := allPairsQuadMatrix hd r ψ x N_max κ h v0 lam
  let fVec : Fin n → ℝ := fun i => θ.f (x i)
  have hA := allPairsQuadMatrix_isSymm hd r ψ x N_max κ h v0 lam
  have hTr := allPairsQuadMatrix_trace hd r ψ x N_max (lam := lam) hκ hv0 hM
  rw [condExpGivenX_def, errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
  have heq : (fun ε : Fin n → ℝ => allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
      (x, fun i => fVec i + ε i)) = fun ε =>
      ((∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * fVec j) +
        2 * ∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) * ε i) +
        ∑ i : Fin n, ∑ j : Fin n, A i j * ε i * ε j := by
    ext ε; rw [allPairsUnclippedEst_eq_quadForm c hd r ψ N_max κ h v0 lam x _ hM]
    exact quadForm_affine_expand_ap hA fVec ε
  have hc0 : Integrable (fun _ : Fin n → ℝ =>
      ∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * fVec j) (Measure.pi fun i => θ.Q (x i)) :=
    integrable_const _
  have hlin : Integrable (fun ε : Fin n → ℝ =>
      2 * ∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) * ε i) (Measure.pi fun i => θ.Q (x i)) :=
    (integrable_pi_linear h1 fun i => ∑ j : Fin n, A i j * fVec j).const_mul 2
  have hf_lin : Integrable (fun ε : Fin n → ℝ =>
      (∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * fVec j) +
        2 * ∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) * ε i) (Measure.pi fun i => θ.Q (x i)) :=
    hc0.add hlin
  rw [heq, integral_add hf_lin (integrable_pi_quadForm h2 A), integral_add hc0 hlin,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_pi_linear_eq_zero h1 (fun i => (herr' i).1), mul_zero, add_zero,
    integral_pi_quadForm_eq_trace (fun i => (herr' i).1) h2 (fun i => (herr' i).2.1) A,
    hTr, mul_one, add_comm]

/-- Conditional bias bound (`lem:pe-conditional risk-new`, `eq:stable-conditional risk`,
`m.tex:2418--2421, 2435--2445`). -/
theorem allPairs_condBias_le (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C_bias > 0, ∀ (r : ℕ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin c.d)) (N_max : ℕ)
      {h lam : ℝ}, 0 < h → h ≤ 1 → 0 < lam →
      1 ≤ (stableRetainedPairs hd r ψ x N_max κ h v0).card →
      ∀ {θ : RegressionParam c.d}, InTheta c θ →
      (∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) →
      |condExpGivenX θ (fun ω => allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
          (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)) x - θ.sigmaSq| ≤
        (1 + (c.d : ℝ) ^ 2 / lam) * C_bias ^ 2 *
          ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2 := by
  obtain ⟨C_bias, hCb_pos, hCb⟩ := stablePairContrastGlobal_bias_le c hd ψ hκ hv0
  refine ⟨C_bias, hCb_pos, fun r n x N_max h lam hh hh1 hlam hM θ hθ herr => ?_⟩
  rw [allPairs_condExp_eq c hd r ψ N_max hκ hv0 θ x hM herr, add_sub_cancel_left,
    allPairsQuadMatrix_quad_eq]
  set E := stableRetainedPairs hd r ψ x N_max κ h v0
  let B : ℝ := C_bias ^ 2 * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2
  calc |∑ e ∈ E, stableWeight hd r ψ x N_max κ h v0 lam e *
          (stablePairContrastGlobal hd r ψ x e ⬝ᵥ fun i => θ.f (x i)) ^ 2|
      ≤ ∑ e ∈ E, |stableWeight hd r ψ x N_max κ h v0 lam e| *
          (stablePairContrastGlobal hd r ψ x e ⬝ᵥ fun i => θ.f (x i)) ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun e _ => by rw [abs_mul, abs_sq])
    _ ≤ (∑ e ∈ E, |stableWeight hd r ψ x N_max κ h v0 lam e|) * B := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun e he =>
          mul_le_mul_of_nonneg_left (hCb r x N_max hh.le hh1 he hθ) (abs_nonneg _)
    _ ≤ (1 + (c.d : ℝ) ^ 2 / lam) * B := mul_le_mul_of_nonneg_right
        (sum_abs_stableWeight_le hd r ψ x N_max hh hlam hM) (by positivity)
    _ = _ := by dsimp only [B]; ring

/-- Conditional variance bound (`lem:pe-conditional risk-new`, `eq:stable-conditional risk`,
`m.tex:2422--2425, 2447--2492`). -/
theorem allPairs_condVar_le (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C_bias > 0, ∀ (r : ℕ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin c.d)) (N_max : ℕ)
      {h lam : ℝ}, 0 < h → h ≤ 1 → 0 < lam →
      1 ≤ (stableRetainedPairs hd r ψ x N_max κ h v0).card →
      ∀ {θ : RegressionParam c.d}, InTheta c θ →
      (∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) →
      condVarGivenX θ (fun ω => allPairsUnclippedEst c hd r ψ N_max κ h v0 lam
          (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)) x ≤
        (N_max.choose 2 : ℝ) * (1 + (c.d : ℝ) ^ 2 / lam) ^ 2 *
          (8 * c.vMax * C_bias ^ 2 + 4 * c.M4) /
          ((stableRetainedPairs hd r ψ x N_max κ h v0).card : ℝ) := by
  obtain ⟨C_bias, hCb_pos, hCb⟩ := stablePairContrastGlobal_bias_le c hd ψ hκ hv0
  refine ⟨C_bias, hCb_pos, fun r n x N_max h lam hh hh1 hlam hM θ hθ herr => ?_⟩
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have herr' := fun i => (ErrorMomentsAt_def c.M4 θ.sigmaSq θ.Q (x i)).mp (herr i)
  have hθ' := (InTheta_def c θ).mp hθ
  have hsig4 : θ.sigmaSq ^ 2 ≤ c.M4 :=
    (pow_le_pow_left₀ (c.zero_lt_vMin.trans_le hθ'.2.2.1).le hθ'.2.2.2.1 2).trans c.vMax_sq_lt_M4.le
  let F : SampleSpace c.d n → ℝ := fun ω =>
    allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)
  have hpyth := condMSE_eq_condVar_add_condBias_sq θ F x θ.sigmaSq
    (memLp_allPairsUnclippedEst_fiber c hd r ψ N_max hκ hh hv0 hlam hθ x herr)
  have hce := allPairs_condExp_eq c hd r ψ N_max hκ hv0 (lam := lam) θ x hM herr
  let A := allPairsQuadMatrix hd r ψ x N_max κ h v0 lam
  let fVec : Fin n → ℝ := fun i => θ.f (x i)
  have hmse_pi := integral_pi_affine_quadForm_mse_le (μ := fun i => θ.Q (x i))
    (fun i => (herr' i).1) (fun i => (herr' i).2.1) (fun i => (herr' i).2.2.1)
    (fun i => (herr i).integral_sq_sub_sq_le (this i)) c.zero_lt_M4.le hsig4
    (allPairsQuadMatrix_isSymm hd r ψ x N_max κ h v0 lam)
    (allPairsQuadMatrix_trace hd r ψ x N_max (lam := lam) hκ hv0 hM) fVec
  have hmse_eq : ∫ ε : Fin n → ℝ, (F (x, ε) - θ.sigmaSq) ^ 2 ∂(errorPiKernel θ.Q n x) =
      ∫ ε : Fin n → ℝ, ((∑ i : Fin n, ∑ j : Fin n,
        A i j * (fVec i + ε i) * (fVec j + ε j)) - θ.sigmaSq) ^ 2
        ∂(Measure.pi fun i => θ.Q (x i)) := by
    rw [errorPiKernel_apply θ.Q θ.isMarkovKernel_Q n x]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ε => by
      dsimp only [F]; rw [allPairsUnclippedEst_eq_quadForm c hd r ψ N_max κ h v0 lam x _ hM])
  have hvar_le : condVarGivenX θ F x ≤
      8 * θ.sigmaSq * ∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) ^ 2 +
        4 * c.M4 * (A * A).trace := by
    have hbias_sq : (condExpGivenX θ F x - θ.sigmaSq) ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, A i j * fVec i * fVec j) ^ 2 := by
      dsimp only [F, A, fVec]; rw [hce, add_sub_cancel_left]
    linarith [hpyth, hmse_eq, hmse_pi, hbias_sq]
  let H : ℝ := (2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)
  have hH_le1 : H ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast Nat.one_le_pow r 2 zero_lt_two)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hB_le : C_bias ^ 2 * H ^ (2 * c.β_b) * h ^ 2 ≤ C_bias ^ 2 := by
    have h1 : H ^ (2 * c.β_b) ≤ 1 :=
      Real.rpow_le_one (by positivity) hH_le1 (by linarith [c.one_lt_βb])
    have h2 : h ^ 2 ≤ 1 := by nlinarith
    calc C_bias ^ 2 * H ^ (2 * c.β_b) * h ^ 2 ≤ C_bias ^ 2 * 1 * 1 := by gcongr
      _ = C_bias ^ 2 := by ring
  have hAf := allPairsQuadMatrix_mulVec_sq_le hd r ψ x N_max hκ hh hv0 hlam hM fVec (sq_nonneg _)
    fun e he => (hCb r x N_max hh.le hh1 he hθ).trans hB_le
  have hFr := allPairsQuadMatrix_frob_sq_le hd r ψ x N_max hκ hh hv0 hlam hM
  have h1 : 8 * θ.sigmaSq * ∑ i : Fin n, (∑ j : Fin n, A i j * fVec j) ^ 2 ≤
      8 * c.vMax * ((N_max.choose 2 : ℝ) * (1 + (c.d : ℝ) ^ 2 / lam) ^ 2 * C_bias ^ 2 /
        ((stableRetainedPairs hd r ψ x N_max κ h v0).card : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hθ'.2.2.2.1 (by norm_num)) hAf
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by linarith [c.zero_lt_vMin, hθ'.2.2.1, hθ'.2.2.2.1])
  have h2 : 4 * c.M4 * (A * A).trace ≤ 4 * c.M4 * ((N_max.choose 2 : ℝ) *
      (1 + (c.d : ℝ) ^ 2 / lam) ^ 2 / ((stableRetainedPairs hd r ψ x N_max κ h v0).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hFr (by linarith [c.zero_lt_M4])
  exact hvar_le.trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Conditional MSE bound for `allPairsUnclippedEst` (`lem:pe-conditional risk-new`). -/
theorem allPairs_condMSE_le (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C_b > 0, ∃ C_v > 0, ∀ (r : ℕ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin c.d))
      (N_max : ℕ) {h lam : ℝ}, 0 < h → h ≤ 1 → 0 < lam →
      1 ≤ (stableRetainedPairs hd r ψ x N_max κ h v0).card →
      ∀ {θ : RegressionParam c.d}, InTheta c θ →
      (∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) →
      ∫ ε : Fin n → ℝ,
        (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
          θ.sigmaSq) ^ 2 ∂(errorPiKernel θ.Q n x) ≤
        ((1 + (c.d : ℝ) ^ 2 / lam) * C_b *
          ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2) ^ 2 +
          (N_max.choose 2 : ℝ) * (1 + (c.d : ℝ) ^ 2 / lam) ^ 2 * C_v /
            ((stableRetainedPairs hd r ψ x N_max κ h v0).card : ℝ) := by
  obtain ⟨Cb1, hCb1, hbias⟩ := allPairs_condBias_le c hd ψ hκ hv0
  obtain ⟨Cb2, hCb2, hvar⟩ := allPairs_condVar_le c hd ψ hκ hv0
  let C_b : ℝ := max Cb1 Cb2 ^ 2; let C_v : ℝ := 8 * c.vMax * Cb2 ^ 2 + 4 * c.M4
  have hCv_pos : 0 < C_v := by
    have : 0 ≤ c.vMax := c.zero_lt_vMin.le.trans c.vMin_le_vMax
    have : 0 < c.M4 := c.zero_lt_M4; positivity
  refine ⟨C_b, by positivity, C_v, hCv_pos, fun r n x N_max h lam hh hh1 hlam hM θ hθ herr => ?_⟩
  let F : SampleSpace c.d n → ℝ := fun ω =>
    allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)
  have hpyth := condMSE_eq_condVar_add_condBias_sq θ F x θ.sigmaSq
    (memLp_allPairsUnclippedEst_fiber c hd r ψ N_max hκ hh hv0 hlam hθ x herr)
  have hb1 : |condExpGivenX θ F x - θ.sigmaSq| ≤ (1 + (c.d : ℝ) ^ 2 / lam) * C_b *
      ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2 := by
    refine (hbias r x N_max hh hh1 hlam hM hθ herr).trans ?_
    have hsq : Cb1 ^ 2 ≤ C_b := pow_le_pow_left₀ hCb1.le (le_max_left _ _) 2; gcongr
  rw [hpyth]
  exact (add_le_add (hvar r x N_max hh hh1 hlam hM hθ herr)
    ((sq_abs (condExpGivenX θ F x - θ.sigmaSq)).symm ▸
      pow_le_pow_left₀ (abs_nonneg _) hb1 2)).trans_eq (add_comm _ _)

/-- Conditional MSE bound for `allPairsClippedEst` (`lem:pe-conditional risk-new`). -/
theorem allPairsClipped_condMSE_le (c : ModelConstants) (hd : 0 < c.d) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    {κ v0 : ℝ} (hκ : 0 < κ) (hv0 : 0 < v0) :
    ∃ C_b > 0, ∃ C_v > 0, ∀ (r : ℕ) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin c.d))
      (N_max : ℕ) {h lam : ℝ}, 0 < h → h ≤ 1 → 0 < lam →
      1 ≤ (stableRetainedPairs hd r ψ x N_max κ h v0).card →
      ∀ {θ : RegressionParam c.d}, InTheta c θ →
      (∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i)) →
      ∫ ε : Fin n → ℝ,
        (allPairsClippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
          θ.sigmaSq) ^ 2 ∂(errorPiKernel θ.Q n x) ≤
        ((1 + (c.d : ℝ) ^ 2 / lam) * C_b *
          ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h ^ 2) ^ 2 +
          (N_max.choose 2 : ℝ) * (1 + (c.d : ℝ) ^ 2 / lam) ^ 2 * C_v /
            ((stableRetainedPairs hd r ψ x N_max κ h v0).card : ℝ) := by
  obtain ⟨C_b, hCb, C_v, hCv, hmse⟩ := allPairs_condMSE_le c hd ψ hκ hv0
  refine ⟨C_b, hCb, C_v, hCv, fun r n x N_max h lam hh hh1 hlam hM θ hθ herr => ?_⟩
  have : ∀ i, IsProbabilityMeasure (θ.Q (x i)) := fun i =>
    θ.isMarkovKernel_Q.isProbabilityMeasure (x i)
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  have hθ' := (InTheta_def c θ).mp hθ
  have hclip_meas : Measurable (fun ε : Fin n → ℝ =>
      (allPairsClippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
        θ.sigmaSq) ^ 2) :=
    ((((measurable_allPairsClippedEst c hd r ψ N_max κ h v0 lam n).comp
      (measurable_const.prodMk (measurable_pi_iff.mpr fun i =>
        measurable_const.add (measurable_pi_apply i)))).sub_const θ.sigmaSq).pow_const 2)
  have hclip_int : Integrable (fun ε : Fin n → ℝ =>
      (allPairsClippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
        θ.sigmaSq) ^ 2) (errorPiKernel θ.Q n x) := by
    refine (integrable_const ((c.vMax - c.vMin) ^ 2)).mono' hclip_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ε => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), allPairsClippedEst_def, ← sq_abs]
    have hm := clipInterval_mem_Icc c.vMin_le_vMax
      (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i))
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hm.1, hθ'.2.2.2.1], by linarith [hm.2, hθ'.2.2.1]⟩) 2
  have hunclip_int : Integrable (fun ε : Fin n → ℝ =>
      (allPairsUnclippedEst c hd r ψ N_max κ h v0 lam (x, fun i => θ.f (x i) + ε i) -
        θ.sigmaSq) ^ 2) (errorPiKernel θ.Q n x) :=
    ((memLp_allPairsUnclippedEst_fiber c hd r ψ N_max hκ hh hv0 hlam hθ x herr).sub
      (memLp_const θ.sigmaSq)).integrable_sq
  exact (integral_mono hclip_int hunclip_int fun ε => by
      rw [allPairsClippedEst_def]; exact clipInterval_sub_sq_le ⟨hθ'.2.2.1, hθ'.2.2.2.1⟩ _).trans
    (hmse r x N_max hh hh1 hlam hM hθ herr)


/-! ### 5. Unconditional risk and optimal-bandwidth rate (`prop:stable-est-lr`) -/

private lemma cellScale_eq_two_pow_ap (d : ℕ) (lam0 : ℝ) (n : ℕ) :
    cellScale d lam0 n = (2 ^ dyadicScaleExp lam0 n : ℝ) ^ (-(1 : ℝ) / d) := by
  rw [cellScale_def, cellCount_def]; push_cast; rfl

private lemma sSup_inTheta_le_ap (c : ModelConstants) (F : RegressionParam c.d → ℝ) {B : ℝ}
    (hF : ∀ θ : RegressionParam c.d, InTheta c θ → F θ ≤ B) :
    sSup (F '' {θ | InTheta c θ}) ≤ B := by
  let ⟨θ₀, hθ₀⟩ := exists_mem_inTheta c
  refine csSup_le ⟨_, θ₀, hθ₀, rfl⟩ ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hF θ hθ

/-- Generic exponential-tail risk bound for both `allPairsClippedEst` and `allPairsUnclippedEst`
(`prop:stable-est-lr`, `eq:stable-generic-risk`, `m.tex:2364--2376, 2494--2507`). -/
theorem allPairs_generic_risk_bound (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ N_max : ℕ, q + 2 ≤ N_max ∧ ∃ κ > 0, ∃ v0 > 0, ∃ c_exp > 0,
      ∀ {lam : ℝ}, 0 < lam → ∀ {h_n : ℕ → ℝ},
        (∀ᶠ n : ℕ in atTop, 0 < h_n n) → Tendsto h_n atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ) * h_n n ^ c.d) atTop atTop →
        ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
          (∫ ω : SampleSpace c.d n,
            (allPairsClippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) ≤
            C * (((n : ℝ) * h_n n ^ c.d)⁻¹ +
              cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 +
              Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)))) ∧
          (∫ ω : SampleSpace c.d n,
            (allPairsUnclippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) ≤
            C * (((n : ℝ) * h_n n ^ c.d)⁻¹ +
              cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 +
              Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)))) := by
  obtain ⟨c₀, hc₀, C_po, hC_po, c_exp, hc_exp, N₀, hpo⟩ :=
    fixed_sample_availability_poisson (c := c) hd hlam ψ
  obtain ⟨C_b, hCb, C_v, hCv, hmse⟩ :=
    allPairs_condMSE_le c hd ψ (certKappa_pos hd ψ) certV0_pos
  refine ⟨q + 2, le_rfl, certKappa hd ψ, certKappa_pos hd ψ, certV0, certV0_pos,
    c_exp, hc_exp, fun {lam} hlam_r {h_n} hh_pos hh_zero hh_scale => ?_⟩
  let N_max : ℕ := q + 2
  let κ : ℝ := certKappa hd ψ
  let v0 : ℝ := certV0
  let C_w : ℝ := 1 + (c.d : ℝ) ^ 2 / lam
  let K : ℝ := (N_max.choose 2 : ℝ)
  let C_var_c : ℝ := K * C_w ^ 2 * C_v / c₀
  let C_bias_c : ℝ := (C_w * C_b) ^ 2
  let C_fail : ℝ := max ((C_w * C_b) ^ 2 + K * C_w ^ 2 * C_v) ((c.vMax - c.vMin) ^ 2)
  let C : ℝ := max (max C_var_c C_bias_c) (C_fail * C_po)
  have hCw_pos : 0 < C_w := by positivity
  have hC_pos : 0 < C := by
    have : 0 < C_bias_c := by positivity
    exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, ?_⟩
  have hle_h0 : ∀ᶠ n : ℕ in atTop, h_n n ≤ certH0 hd ψ :=
    hh_zero.eventually (eventually_le_nhds (certH0_pos hd ψ))
  have hsc_ge1 : ∀ᶠ n : ℕ in atTop, 1 / c₀ ≤ (n : ℝ) * h_n n ^ c.d :=
    hh_scale.eventually (eventually_ge_atTop (1 / c₀))
  filter_upwards [eventually_ge_atTop N₀, hh_pos, hle_h0, hsc_ge1] with n hn hh0 hhh0 hsc θ hθ
  have hh1 : h_n n ≤ 1 := hhh0.trans (certH0_le_one hd ψ)
  have hm_ge1 : 1 ≤ c₀ * (n : ℝ) * h_n n ^ c.d := by
    have h1 := mul_le_mul_of_nonneg_left hsc hc₀.le
    rw [mul_div_cancel₀ _ hc₀.ne'] at h1
    linarith
  let r := dyadicScaleExp lam0 n
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by
    rw [designPiMeasure_def]; infer_instance
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ.Q n) :=
    isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n
  have : IsProbabilityMeasure (jointSampleLaw θ n) :=
    isProbabilityMeasure_jointSampleLaw_of_inTheta hθ n
  have hθ' := (InTheta_def c θ).mp hθ
  let F_un : SampleSpace c.d n → ℝ := fun ω =>
    allPairsUnclippedEst c hd r ψ N_max κ (h_n n) v0 lam
      (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)
  let F_cl : SampleSpace c.d n → ℝ := fun ω =>
    allPairsClippedEst c hd r ψ N_max κ (h_n n) v0 lam
      (ω.1, fun i => θ.f (ω.1 i) + ω.2 i)
  have hF_un_int : Integrable (fun ω => (F_un ω - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) :=
    integrable_allPairsUnclippedEst_sq_sub c hd r ψ N_max (certKappa_pos hd ψ) hh0 certV0_pos
      hlam_r hθ
  have hF_cl_int : Integrable (fun ω => (F_cl ω - θ.sigmaSq) ^ 2) (jointSampleLaw θ n) :=
    integrable_allPairsClippedEst_sq_sub c hd r ψ N_max κ (h_n n) v0 lam hθ
  have hclip_le : ∫ ω, (F_cl ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) ≤
      ∫ ω, (F_un ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) :=
    integral_mono hF_cl_int hF_un_int fun ω => by
      dsimp only [F_cl, F_un]
      rw [allPairsClippedEst_def]
      exact clipInterval_sub_sq_le ⟨hθ'.2.2.1, hθ'.2.2.2.1⟩ _
  suffices hmain : ∫ ω, (F_un ω - θ.sigmaSq) ^ 2 ∂(jointSampleLaw θ n) ≤
      C * (((n : ℝ) * h_n n ^ c.d)⁻¹ + cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 +
        Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d))) from
    ⟨hclip_le.trans hmain, hmain⟩
  rw [integral_jointSampleLaw_eq θ hF_un_int]
  let P_X := designPiMeasure θ.p n
  let condRisk : (Fin n → EuclideanSpace ℝ (Fin c.d)) → ℝ := fun x =>
    condExpGivenX θ (fun ω => (F_un ω - θ.sigmaSq) ^ 2) x
  have hF_un_int' : Integrable (fun ω => (F_un ω - θ.sigmaSq) ^ 2)
      (P_X ⊗ₘ errorPiKernel θ.Q n) := by
    rwa [← jointSampleLaw_def]
  have hcondRisk_int : Integrable condRisk P_X := by
    have hce_eq : condRisk = fun x =>
        ∫ ε, (F_un (x, ε) - θ.sigmaSq) ^ 2 ∂(errorPiKernel θ.Q n x) :=
      funext fun x => condExpGivenX_def θ (fun ω => (F_un ω - θ.sigmaSq) ^ 2) x
    rw [hce_eq]; exact hF_un_int'.integral_compProd
  let G_good : Set (Fin n → EuclideanSpace ℝ (Fin c.d)) :=
    {x | c₀ * (n : ℝ) * h_n n ^ c.d ≤
      ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ)}
  have hG_meas : MeasurableSet G_good := measurableSet_le measurable_const
    (measurable_from_top.comp (measurable_stableRetainedPairs_card hd r ψ n N_max κ (h_n n) v0))
  have hA_ae : ∀ᵐ x ∂P_X, (∀ i : Fin n, x i ∈ unitCube c.d) ∧
      ∀ i : Fin n, ErrorMomentsAt c.M4 θ.sigmaSq θ.Q (x i) :=
    ae_mem_unitCube_and_errorMomentsAt_of_inTheta hθ n
  have hH_nn : 0 ≤ cellScale c.d lam0 n := (cellScale_pos c.d lam0 n).le
  have hH_le1 : (2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Nat.one_le_pow r 2 zero_lt_two)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hH_pow_eq : (((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h_n n ^ 2) ^ 2 =
      cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 := by
    rw [← cellScale_eq_two_pow_ap c.d lam0 n, mul_pow,
      ← Real.rpow_natCast (cellScale c.d lam0 n ^ (2 * c.β_b)) 2,
      ← Real.rpow_mul hH_nn, Nat.cast_ofNat]
    congr 1
    · congr 1; ring
    · ring
  let R_good : ℝ := C_var_c * ((n : ℝ) * h_n n ^ c.d)⁻¹ +
    C_bias_c * (cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4)
  have hcond_good : ∀ᵐ x ∂(P_X.restrict G_good), condRisk x ≤ R_good := by
    have hG_ae : ∀ᵐ x ∂(P_X.restrict G_good), x ∈ G_good := ae_restrict_mem hG_meas
    filter_upwards [ae_restrict_of_ae hA_ae, hG_ae] with x ⟨_, herr⟩ hx
    have hx_ge : c₀ * (n : ℝ) * h_n n ^ c.d ≤
        ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ) := hx
    have hM_ge1_r : (1 : ℝ) ≤ ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ) :=
      hm_ge1.trans hx_ge
    have hM : 1 ≤ (stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card := by
      exact_mod_cast hM_ge1_r
    have hcond_x := hmse r x N_max hh0 hh1 hlam_r hM hθ herr
    have hcond_eq : condRisk x = ∫ ε : Fin n → ℝ,
        (allPairsUnclippedEst c hd r ψ N_max κ (h_n n) v0 lam
          (x, fun i => θ.f (x i) + ε i) - θ.sigmaSq) ^ 2 ∂(errorPiKernel θ.Q n x) :=
      condExpGivenX_def θ (fun ω => (F_un ω - θ.sigmaSq) ^ 2) x
    rw [hcond_eq]
    have hbias_term : (C_w * C_b * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) *
        h_n n ^ 2) ^ 2 = C_bias_c * (cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4) := by
      rw [mul_assoc (C_w * C_b), mul_pow, hH_pow_eq]
    have hinv_le : ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ)⁻¹ ≤
        c₀⁻¹ * ((n : ℝ) * h_n n ^ c.d)⁻¹ := by
      have hpos_m : 0 < c₀ * ((n : ℝ) * h_n n ^ c.d) := by linarith
      calc ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ)⁻¹
          ≤ (c₀ * ((n : ℝ) * h_n n ^ c.d))⁻¹ := by
            refine inv_anti₀ hpos_m ?_; linarith
        _ = c₀⁻¹ * ((n : ℝ) * h_n n ^ c.d)⁻¹ := mul_inv c₀ _
    have hvar_term : K * C_w ^ 2 * C_v /
        ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ) ≤
        C_var_c * ((n : ℝ) * h_n n ^ c.d)⁻¹ := by
      rw [div_eq_mul_inv]
      calc K * C_w ^ 2 * C_v * ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ)⁻¹
          ≤ K * C_w ^ 2 * C_v * (c₀⁻¹ * ((n : ℝ) * h_n n ^ c.d)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = C_var_c * ((n : ℝ) * h_n n ^ c.d)⁻¹ := by dsimp [C_var_c]; ring
    dsimp only [N_max, κ, v0, C_w, K] at hbias_term hvar_term ⊢
    linarith [hcond_x, hbias_term, hvar_term]
  have hcond_bad : ∀ᵐ x ∂(P_X.restrict G_goodᶜ), condRisk x ≤ C_fail := by
    filter_upwards [ae_restrict_of_ae hA_ae] with x ⟨_, herr⟩
    have hcond_eq : condRisk x = ∫ ε : Fin n → ℝ,
        (allPairsUnclippedEst c hd r ψ N_max κ (h_n n) v0 lam
          (x, fun i => θ.f (x i) + ε i) - θ.sigmaSq) ^ 2 ∂(errorPiKernel θ.Q n x) :=
      condExpGivenX_def θ (fun ω => (F_un ω - θ.sigmaSq) ^ 2) x
    rw [hcond_eq]
    by_cases hM : 1 ≤ (stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card
    · have hcond_x := hmse r x N_max hh0 hh1 hlam_r hM hθ herr
      have hH_b : ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) ≤ 1 :=
        Real.rpow_le_one (by positivity) hH_le1 (by linarith [c.one_lt_βb])
      have hh_sq : h_n n ^ 2 ≤ 1 := by nlinarith
      have hb_le : (C_w * C_b * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) *
          h_n n ^ 2) ^ 2 ≤ (C_w * C_b) ^ 2 := by
        have h1 : 0 ≤ C_w * C_b * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) *
            h_n n ^ 2 := by positivity
        have h2 : C_w * C_b * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h_n n ^ 2 ≤
            C_w * C_b := by
          calc C_w * C_b * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / c.d)) ^ (2 * c.β_b) * h_n n ^ 2
              ≤ C_w * C_b * 1 * 1 := by gcongr
            _ = C_w * C_b := by ring
        exact pow_le_pow_left₀ h1 h2 2
      have hv_le : K * C_w ^ 2 * C_v /
          ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ) ≤ K * C_w ^ 2 * C_v :=
        div_le_self (by positivity) (by exact_mod_cast hM)
      dsimp only [N_max, κ, v0, C_w, K] at hb_le hv_le ⊢
      exact hcond_x.trans (le_trans (add_le_add hb_le hv_le) (le_max_left _ _))
    · have hM0 : (stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card = 0 := by omega
      have hzero : ∀ ε : Fin n → ℝ,
          (allPairsUnclippedEst c hd r ψ N_max κ (h_n n) v0 lam
            (x, fun i => θ.f (x i) + ε i) - θ.sigmaSq) ^ 2 = (c.vMin - θ.sigmaSq) ^ 2 :=
        fun ε => by rw [allPairsUnclippedEst_def]; simp [hM0]
      simp_rw [hzero]
      have : IsProbabilityMeasure (errorPiKernel θ.Q n x) :=
        (isMarkovKernel_errorPiKernel θ.Q θ.isMarkovKernel_Q n).isProbabilityMeasure x
      rw [integral_const, probReal_univ, one_smul]
      have hsub : (c.vMin - θ.sigmaSq) ^ 2 ≤ (c.vMax - c.vMin) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [hθ'.2.2.1, hθ'.2.2.2.1],
            by linarith [hθ'.2.2.1, hθ'.2.2.2.1]⟩) 2
      exact hsub.trans (le_max_right _ _)
  have hbad_prob : P_X.real G_goodᶜ ≤ C_po * Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)) := by
    have hsub : G_goodᶜ ⊆ {x | ((goodWitnessCells hd r ψ x κ (h_n n) v0).card : ℝ) <
        c₀ * n * h_n n ^ c.d} := by
      intro x hx
      change ¬ c₀ * (n : ℝ) * h_n n ^ c.d ≤
        ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ) at hx
      have hlt : ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ) <
          c₀ * n * h_n n ^ c.d := lt_of_not_ge hx
      have hle : ((goodWitnessCells hd r ψ x κ (h_n n) v0).card : ℝ) ≤
          ((stableRetainedPairs hd r ψ x N_max κ (h_n n) v0).card : ℝ) := by
        exact_mod_cast goodWitnessCells_card_le_stableRetainedPairs_card
          hd r ψ x le_rfl κ (h_n n) v0
      exact hle.trans_lt hlt
    exact (measureReal_mono hsub).trans (hpo n hn θ hθ (h_n n) hh0 hhh0)
  have hint_good : ∫ x in G_good, condRisk x ∂P_X ≤ R_good := by
    have h1 := integral_mono_ae hcondRisk_int.integrableOn (integrable_const R_good) hcond_good
    have hm_le : (P_X.restrict G_good).real Set.univ ≤ 1 := by
      rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    rw [integral_const, smul_eq_mul] at h1
    have hR_nn : 0 ≤ R_good := by positivity
    exact h1.trans (mul_le_of_le_one_left hR_nn hm_le)
  have hint_bad : ∫ x in G_goodᶜ, condRisk x ∂P_X ≤
      C_fail * C_po * Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)) := by
    have h1 := integral_mono_ae hcondRisk_int.integrableOn (integrable_const C_fail) hcond_bad
    rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, smul_eq_mul,
      mul_comm] at h1
    have hCf_nn : 0 ≤ C_fail := by positivity
    exact h1.trans ((mul_le_mul_of_nonneg_left hbad_prob hCf_nn).trans_eq (mul_assoc _ _ _).symm)
  have hsplit : ∫ x, condRisk x ∂P_X =
      ∫ x in G_good, condRisk x ∂P_X + ∫ x in G_goodᶜ, condRisk x ∂P_X :=
    (integral_add_compl hG_meas hcondRisk_int).symm
  rw [hsplit]
  have hC1 : C_var_c ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C_bias_c ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : C_fail * C_po ≤ C := le_max_right _ _
  have hT1 : 0 ≤ ((n : ℝ) * h_n n ^ c.d)⁻¹ := by positivity
  have hT2 : 0 ≤ cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 := by positivity
  have hT3 : 0 ≤ Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)) := (Real.exp_pos _).le
  calc ∫ x in G_good, condRisk x ∂P_X + ∫ x in G_goodᶜ, condRisk x ∂P_X
      ≤ R_good + C_fail * C_po * Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)) :=
        add_le_add hint_good hint_bad
    _ ≤ C * ((n : ℝ) * h_n n ^ c.d)⁻¹ +
          C * (cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4) +
          C * Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)) := by
        dsimp [R_good]
        gcongr
    _ = C * (((n : ℝ) * h_n n ^ c.d)⁻¹ + cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 +
          Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d))) := by ring

/-- Supremum corollary of `allPairs_generic_risk_bound` over `InTheta c`
(`eq:stable-generic-risk`, `m.tex:2367--2375`). -/
theorem allPairs_generic_risk_bound_sSup (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b))) :
    ∃ N_max : ℕ, q + 2 ≤ N_max ∧ ∃ κ > 0, ∃ v0 > 0, ∃ c_exp > 0,
      ∀ {lam : ℝ}, 0 < lam → ∀ {h_n : ℕ → ℝ},
        (∀ᶠ n : ℕ in atTop, 0 < h_n n) → Tendsto h_n atTop (𝓝 0) →
        Tendsto (fun n : ℕ => (n : ℝ) * h_n n ^ c.d) atTop atTop →
        ∃ C > 0, ∀ᶠ n : ℕ in atTop,
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (allPairsClippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C * (((n : ℝ) * h_n n ^ c.d)⁻¹ +
              cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 +
              Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d))) ∧
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (allPairsUnclippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C * (((n : ℝ) * h_n n ^ c.d)⁻¹ +
              cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 +
              Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d))) := by
  obtain ⟨N_max, hN, κ, hκ, v0, hv0, c_exp, hc_exp, hgen⟩ :=
    allPairs_generic_risk_bound c hd hlam ψ
  refine ⟨N_max, hN, κ, hκ, v0, hv0, c_exp, hc_exp,
    fun {lam} hlam_r {h_n} hh_pos hh_zero hh_scale => ?_⟩
  obtain ⟨C, hC, hb⟩ := hgen hlam_r hh_pos hh_zero hh_scale
  exact ⟨C, hC, hb.mono fun _ hn =>
    ⟨sSup_inTheta_le_ap c _ fun θ hθ => (hn θ hθ).1,
     sSup_inTheta_le_ap c _ fun θ hθ => (hn θ hθ).2⟩⟩

/-- Optimal-bandwidth rate `n^{-4(β_b + 1)/(d + 4)}` for both `allPairsClippedEst` and
`allPairsUnclippedEst` (`prop:stable-est-lr`, `eq:stable-optimal-bandwidth`,
`eq:stable-optimal-rate`, `m.tex:2377--2389, 2508--2518`). -/
theorem allPairs_optimal_rate (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ N_max : ℕ, q + 2 ≤ N_max ∧ ∃ κ > 0, ∃ v0 > 0,
      ∀ {lam : ℝ}, 0 < lam → ∀ {h_n : ℕ → ℝ} {c_bw C_bw : ℝ},
        0 < c_bw → 0 < C_bw →
        (∀ᶠ n : ℕ in atTop,
          c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ h_n n ∧
            h_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
        ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
          (∫ ω : SampleSpace c.d n,
            (allPairsClippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) ≤
            C * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) ∧
          (∫ ω : SampleSpace c.d n,
            (allPairsUnclippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
              (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
              ∂(jointSampleLaw θ n) ≤
            C * (n : ℝ) ^ (-lrRateExp c.β_b c.d)) := by
  obtain ⟨N_max, hN, κ, hκ, v0, hv0, c_exp, hc_exp, hgen⟩ :=
    allPairs_generic_risk_bound c hd hlam ψ
  refine ⟨N_max, hN, κ, hκ, v0, hv0,
    fun {lam} hlam_r {h_n c_bw C_bw} hc_bw hC_bw hh => ?_⟩
  obtain ⟨hh_zero, hh_scale, ⟨C1, _, h1⟩, ⟨C2, _, h2⟩, h3_fn⟩ :=
    lr_bandwidth_balance c hlam hbd hc_bw hC_bw hh
  obtain ⟨C3, _, h3⟩ := h3_fn hc_exp
  have hh_pos : ∀ᶠ n : ℕ in atTop, 0 < h_n n := by
    filter_upwards [hh, eventually_ge_atTop 1] with n hn hn1
    exact lt_of_lt_of_le (mul_pos hc_bw (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)) hn.1
  obtain ⟨C_g, hCg, hg⟩ := hgen hlam_r hh_pos hh_zero hh_scale
  refine ⟨C_g * (C1 + C2 + C3), by positivity, ?_⟩
  filter_upwards [hg, h1, h2, h3] with n hn ht1 ht2 ht3 θ hθ
  have hsum : ((n : ℝ) * h_n n ^ c.d)⁻¹ + cellScale c.d lam0 n ^ (4 * c.β_b) * h_n n ^ 4 +
      Real.exp (-(c_exp * (n : ℝ) * h_n n ^ c.d)) ≤
      (C1 + C2 + C3) * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hCg.le
  rw [← mul_assoc] at hmul
  exact ⟨(hn θ hθ).1.trans hmul, (hn θ hθ).2.trans hmul⟩

/-- Supremum corollary of `allPairs_optimal_rate` over `InTheta c` (`eq:stable-optimal-rate`,
`m.tex:2382--2389`). -/
theorem allPairs_optimal_rate_sSup (c : ModelConstants) (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {q : ℕ}
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d (ellSmooth c.β_b)))
    (hbd : 4 * c.β_b < c.d) :
    ∃ N_max : ℕ, q + 2 ≤ N_max ∧ ∃ κ > 0, ∃ v0 > 0,
      ∀ {lam : ℝ}, 0 < lam → ∀ {h_n : ℕ → ℝ} {c_bw C_bw : ℝ},
        0 < c_bw → 0 < C_bw →
        (∀ᶠ n : ℕ in atTop,
          c_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d) ≤ h_n n ∧
            h_n n ≤ C_bw * (n : ℝ) ^ (-lrOptExp c.β_b c.d)) →
        ∃ C > 0, ∀ᶠ n : ℕ in atTop,
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (allPairsClippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) ∧
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (allPairsUnclippedEst c hd (dyadicScaleExp lam0 n) ψ N_max κ (h_n n) v0 lam
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
            C * (n : ℝ) ^ (-lrRateExp c.β_b c.d) := by
  obtain ⟨N_max, hN, κ, hκ, v0, hv0, hopt⟩ := allPairs_optimal_rate c hd hlam ψ hbd
  refine ⟨N_max, hN, κ, hκ, v0, hv0,
    fun {lam} hlam_r {h_n c_bw C_bw} hc_bw hC_bw hh => ?_⟩
  obtain ⟨C, hC, hb⟩ := hopt hlam_r hc_bw hC_bw hh
  exact ⟨C, hC, hb.mono fun _ hn =>
    ⟨sSup_inTheta_le_ap c _ fun θ hθ => (hn θ hθ).1,
     sSup_inTheta_le_ap c _ fun θ hθ => (hn θ hθ).2⟩⟩

end Papers.arxiv_2609_08783
