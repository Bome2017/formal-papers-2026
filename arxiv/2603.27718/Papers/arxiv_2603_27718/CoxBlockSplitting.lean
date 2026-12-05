module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27718.CoxScoreLindeberg
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Section 7 Random Equal-Block Splitting for Cox Partial Likelihood

This module formalizes equal-block sample splitting and within-block Cox partial-likelihood scores
supporting Section 7 (`secSynthetic`, `examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`,
lines 682–716; note line 711 prints product index `l` with `\mathscr{R}_j`) of H. S. Battey and
N. Reid, *Induced replication and the assessment of models* (`arXiv:2603.27718v3`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».blockSplitIndex`, `blockCoxPartialLogLik`, `blockCoxScore`,
  `blockCoxInfoQuadForm`: equal-block sample splitting and within-block Cox partial log-likelihood,
  score vector, and observed information quadratic form.
* `Papers.«arxiv-2603.27718».hasDerivAt_blockCoxPartialLogLik_line_zero`,
  `concaveOn_blockCoxPartialLogLik`, `exp_blockCoxPartialLogLik_eq_prod`: block score gradient
  identity, global concavity, and within-block `eqPartialLik` product form.
* `Papers.«arxiv-2603.27718».hasLaw_blockObs_of_fixed_split`,
  `iIndepFun_blockCoxScore_of_fixed_split`, `iIndepFun_blockCoxPartialLogLik_of_fixed_split`:
  exact block independence under fixed sample splitting.
* `Papers.«arxiv-2603.27718».hasLaw_blockObs_of_random_split`,
  `iIndepFun_blockCoxScore_of_random_split`, `identDistrib_blockCoxScore_of_random_split`,
  `iIndepFun_identDistrib_blockCoxScore_pit_of_random_split`: exact independence and identical
  distribution of block scores and Gaussian probability integral transforms under random splitting
  of i.i.d. observations.
* `Papers.«arxiv-2603.27718».tendstoInDistribution_cdf_gaussianReal_uniformMeasure`,
  `tendstoInDistribution_blockCoxScore_of_isCoxPHLaw`: grounded asymptotic normality and uniform
  PIT convergence of randomly split block Cox scores under `IsCoxPHLaw` and `IsBaselineSurvival`.

## Source correspondence

* `inducedRepl20261115.tex` Section 7 (`secSynthetic`, `examplePH`, `eqPartialLik`), lines
  682–716 (note line 711 prints product index `l` with `\mathscr{R}_j`).
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

private lemma uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-! ### Random equal-block splitting and block Cox partial-likelihood scores (`examplePH`) -/

/-- Index in `Fin (m * b)` assigned to position `k : Fin b` of block `j : Fin m` under split `π`. -/
def blockSplitIndex (m b : ℕ) (π : Equiv.Perm (Fin (m * b))) (j : Fin m) (k : Fin b) :
    Fin (m * b) :=
  π (finProdFinEquiv (j, k))

theorem blockSplitIndex_def (m b : ℕ) (π : Equiv.Perm (Fin (m * b))) :
    blockSplitIndex m b π = fun j k ↦ π (finProdFinEquiv (j, k)) := by rfl

@[simp]
theorem blockSplitIndex_apply (m b : ℕ) (π : Equiv.Perm (Fin (m * b))) (j : Fin m) (k : Fin b) :
    blockSplitIndex m b π j k = π (finProdFinEquiv (j, k)) := by rfl

section BlockCoxDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Within-block Breslow--Cox partial log-likelihood `ℓ_j(β)` on block `j` under split `π`. -/
noncomputable def blockCoxPartialLogLik (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β : E) : ℝ :=
  coxPartialLogLikelihood (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
    (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) β

theorem blockCoxPartialLogLik_def (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E) (j : Fin m) :
    blockCoxPartialLogLik m b π t δ z j =
      coxPartialLogLikelihood (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
        (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) := by
  rfl

@[simp]
theorem blockCoxPartialLogLik_apply (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β : E) :
    blockCoxPartialLogLik m b π t δ z j β =
      coxPartialLogLikelihood (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
        (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) β := by
  rfl

/-- Within-block Cox partial-likelihood score vector `S_j(β) = ∇_β ℓ_j(β)`. -/
noncomputable def blockCoxScore (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β : E) : E :=
  coxScore (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
    (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) β

theorem blockCoxScore_def (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E) (j : Fin m) :
    blockCoxScore m b π t δ z j =
      coxScore (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
        (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) := by
  rfl

@[simp]
theorem blockCoxScore_apply (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β : E) :
    blockCoxScore m b π t δ z j β =
      coxScore (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
        (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) β := by
  rfl

/-- Within-block Cox observed information quadratic form `I_j(β)[v]`. -/
noncomputable def blockCoxInfoQuadForm (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β v : E) : ℝ :=
  coxInfoQuadForm (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
    (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) β v

theorem blockCoxInfoQuadForm_def (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E) (j : Fin m) :
    blockCoxInfoQuadForm m b π t δ z j =
      coxInfoQuadForm (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
        (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) := by
  rfl

@[simp]
theorem blockCoxInfoQuadForm_apply (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β v : E) :
    blockCoxInfoQuadForm m b π t δ z j β v =
      coxInfoQuadForm (fun k : Fin b ↦ t (blockSplitIndex m b π j k))
        (fun k ↦ δ (blockSplitIndex m b π j k)) (fun k ↦ z (blockSplitIndex m b π j k)) β v := by
  rfl

/-- Directional derivative identity `S_j(β) = ∇_β ℓ_j(β)` along every line `β + s • v`. -/
theorem hasDerivAt_blockCoxPartialLogLik_line_zero (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β v : E) :
    HasDerivAt (fun s : ℝ ↦ blockCoxPartialLogLik m b π t δ z j (β + s • v))
      (inner ℝ (blockCoxScore m b π t δ z j β) v) 0 :=
  hasDerivAt_coxPartialLogLikelihood_line_zero _ _ _ β v

/-- Global concavity of the within-block Cox partial log-likelihood `ℓ_j` on `E`. -/
theorem concaveOn_blockCoxPartialLogLik (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E) (j : Fin m) :
    ConcaveOn ℝ Set.univ (blockCoxPartialLogLik m b π t δ z j) :=
  concaveOn_coxPartialLogLikelihood _ _ _

/-- When all events in block `j` are uncensored, `exp (ℓ_j(β))` equals the `eqPartialLik`
within-block partial-likelihood product. -/
theorem exp_blockCoxPartialLogLik_eq_prod (m b : ℕ) (π : Equiv.Perm (Fin (m * b)))
    (t : Fin (m * b) → ℝ) (δ : Fin (m * b) → Bool) (z : Fin (m * b) → E)
    (j : Fin m) (β : E) (hδ : ∀ k : Fin b, δ (blockSplitIndex m b π j k) = true) :
    Real.exp (blockCoxPartialLogLik m b π t δ z j β) =
      ∏ k : Fin b, Real.exp (inner ℝ β (z (blockSplitIndex m b π j k))) /
        coxRiskSum (fun k' ↦ t (blockSplitIndex m b π j k'))
          (fun k' ↦ z (blockSplitIndex m b π j k')) β k := by
  rw [blockCoxPartialLogLik_apply, coxPartialLogLikelihood_def]
  have hfilt : (Finset.univ.filter fun k : Fin b ↦ δ (blockSplitIndex m b π j k) = true) =
      Finset.univ := Finset.filter_true_of_mem fun k _ ↦ hδ k
  rw [hfilt, Real.exp_sum]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Real.exp_sub, Real.exp_log (coxRiskSum_pos _ _ β k)]

end BlockCoxDefs

section BlockMeasurabilityAndSplitting

private lemma measurable_coxRiskSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : ℕ) (β : E) (i : Fin b) :
    Measurable fun x : Fin b → ℝ × Bool × E ↦
      coxRiskSum (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i := by
  have heq : (fun x : Fin b → ℝ × Bool × E ↦
      coxRiskSum (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i) =
      fun x ↦ ∑ j : Fin b,
        if (x i).1 ≤ (x j).1 then Real.exp (inner ℝ β (x j).2.2) else 0 := by
    ext x; rw [coxRiskSum_def, coxRiskSet_def, Finset.sum_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (measurable_fst.comp (measurable_pi_apply i))
      (measurable_fst.comp (measurable_pi_apply j))
  · have hinner : Continuous fun w : E ↦ Real.exp (inner ℝ β w) :=
      Real.continuous_exp.comp (continuous_const.inner continuous_id)
    exact hinner.measurable.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))

private lemma measurable_coxRiskWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : ℕ) (β : E) (i j : Fin b) :
    Measurable fun x : Fin b → ℝ × Bool × E ↦
      coxRiskWeight (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i j := by
  have heq : (fun x : Fin b → ℝ × Bool × E ↦
      coxRiskWeight (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i j) =
      fun x ↦ if (x i).1 ≤ (x j).1 then
        Real.exp (inner ℝ β (x j).2.2) /
          coxRiskSum (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i
        else 0 := funext fun _ ↦ coxRiskWeight_eq_ite _ _ _ _ _
  rw [heq]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (measurable_fst.comp (measurable_pi_apply i))
      (measurable_fst.comp (measurable_pi_apply j))
  · have hinner : Continuous fun w : E ↦ Real.exp (inner ℝ β w) :=
      Real.continuous_exp.comp (continuous_const.inner continuous_id)
    exact (hinner.measurable.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))).div
      (measurable_coxRiskSum b β i)

private lemma measurable_coxRiskMean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (b : ℕ) (β : E) (i : Fin b) :
    Measurable fun x : Fin b → ℝ × Bool × E ↦
      coxRiskMean (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i := by
  have heq : (fun x : Fin b → ℝ × Bool × E ↦
      coxRiskMean (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i) =
      fun x ↦ ∑ j : Fin b,
        coxRiskWeight (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i j • (x j).2.2 := by
    ext x; rw [coxRiskMean_def]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [coxRiskWeight_of_notMem hj, zero_smul]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_coxRiskWeight b β i j).smul
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))

private lemma measurable_coxPartialLogLikelihood {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (b : ℕ) (β : E) :
    Measurable fun x : Fin b → ℝ × Bool × E ↦
      coxPartialLogLikelihood (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β := by
  have heq : (fun x : Fin b → ℝ × Bool × E ↦
      coxPartialLogLikelihood (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β) =
      fun x ↦ ∑ i : Fin b, if (x i).2.1 = true then
        inner ℝ β (x i).2.2 - Real.log (coxRiskSum (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i)
        else 0 := by
    ext x; rw [coxPartialLogLikelihood_def, Finset.sum_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
      (measurableSet_singleton true)
  · have hinner : Continuous fun w : E ↦ inner ℝ β w := continuous_const.inner continuous_id
    exact (hinner.measurable.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))).sub
      (Real.measurable_log.comp (measurable_coxRiskSum b β i))

lemma measurable_coxScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (b : ℕ) (β : E) :
    Measurable fun x : Fin b → ℝ × Bool × E ↦
      coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β := by
  have heq : (fun x : Fin b → ℝ × Bool × E ↦
      coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β) =
      fun x ↦ ∑ i : Fin b, if (x i).2.1 = true then
        (x i).2.2 - coxRiskMean (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i else 0 := by
    ext x; rw [coxScore_def, Finset.sum_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
      (measurableSet_singleton true)
  · exact (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))).sub
      (measurable_coxRiskMean b β i)

lemma measurable_coxInfoQuadForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (b : ℕ) (β v : E) :
    Measurable fun x : Fin b → ℝ × Bool × E ↦
      coxInfoQuadForm (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β v := by
  have heq : (fun x : Fin b → ℝ × Bool × E ↦
      coxInfoQuadForm (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β v) =
      fun x ↦ ∑ i : Fin b, if (x i).2.1 = true then
        ∑ j : Fin b, coxRiskWeight (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i j *
          (inner ℝ v ((x j).2.2 - coxRiskMean (fun k ↦ (x k).1) (fun k ↦ (x k).2.2) β i)) ^ 2
        else 0 := by
    ext x; rw [coxInfoQuadForm_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> [skip; rfl]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [coxRiskWeight_of_notMem hj, zero_mul]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
      (measurableSet_singleton true)
  · refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hinner : Continuous fun w : E ↦ inner ℝ v w := continuous_const.inner continuous_id
    have hdiff := (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j))).sub
      (measurable_coxRiskMean b β i)
    exact (measurable_coxRiskWeight b β i j).mul
      (((hinner.measurable.comp hdiff)).pow_const 2)

private lemma measurePreserving_blockCurry {α : Type*} [MeasurableSpace α] (m b : ℕ)
    (π : Equiv.Perm (Fin (m * b))) (ρ : Fin (m * b) → Measure α)
    [∀ i, IsProbabilityMeasure (ρ i)] :
    MeasurePreserving
      (fun (x : Fin (m * b) → α) (j : Fin m) (k : Fin b) ↦ x (blockSplitIndex m b π j k))
      (Measure.pi ρ)
      (Measure.pi fun j : Fin m ↦ Measure.pi fun k : Fin b ↦ ρ (blockSplitIndex m b π j k)) := by
  let e : Fin m × Fin b ≃ Fin (m * b) := finProdFinEquiv.trans π
  let f : (Fin (m * b) → α) → (Fin m → Fin b → α) := fun x j k ↦ x (e (j, k))
  let g : (Fin m → Fin b → α) → (Fin (m * b) → α) := fun y i ↦ y (e.symm i).1 (e.symm i).2
  have hfm : Measurable f :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ measurable_pi_apply (e (j, k))
  have hgm : Measurable g :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (e.symm i).2).comp
      (measurable_pi_apply (e.symm i).1)
  refine ⟨hfm, ?_⟩
  suffices hback :
      (Measure.pi fun j : Fin m ↦ Measure.pi fun k : Fin b ↦ ρ (e (j, k))).map g =
        Measure.pi ρ by
    change Measure.map f (Measure.pi ρ) = _
    rw [← hback, Measure.map_map hfm hgm]
    have hcomp : f ∘ g = id := funext fun y ↦ funext₂ fun j k ↦ by
      simp [f, g, e.symm_apply_apply]
    rw [hcomp, Measure.map_id]; rfl
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hgm (MeasurableSet.univ_pi hs)]
  have hpre : g ⁻¹' Set.univ.pi s =
      Set.univ.pi fun j : Fin m ↦ Set.univ.pi fun k : Fin b ↦ s (e (j, k)) := by
    ext y; simp only [g, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j k ↦ by simpa [e.symm_apply_apply] using h (e (j, k)),
      fun h i ↦ by simpa [e.apply_symm_apply] using h (e.symm i).1 (e.symm i).2⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (f := fun p : Fin m × Fin b ↦ ρ (e p) (s (e p)))).symm.trans
    (Fintype.prod_equiv e _ (fun i ↦ ρ i (s i)) fun _ ↦ rfl)

lemma measurable_blockSplit {α : Type*} [MeasurableSpace α] (m b : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin (m * b)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m * b)))] :
    Measurable (fun p : Equiv.Perm (Fin (m * b)) × (Fin (m * b) → α) ↦
      fun j k ↦ p.2 (blockSplitIndex m b p.1 j k)) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ fun s hs ↦ by
    have hpre : (fun p : Equiv.Perm (Fin (m * b)) × (Fin (m * b) → α) ↦
        p.2 (blockSplitIndex m b p.1 j k)) ⁻¹' s =
        ⋃ σ : Equiv.Perm (Fin (m * b)),
          ({σ} : Set _) ×ˢ (Function.eval (blockSplitIndex m b σ j k) ⁻¹' s) := by
      ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun hp ↦ ⟨p.1, rfl, hp⟩, fun ⟨σ, hσ, hp⟩ ↦ hσ ▸ hp⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun σ ↦
      (measurableSet_singleton σ).prod (hs.preimage (measurable_pi_apply _))

/-- Under fixed split `π` and independent observations `obs`, the `m` blocks have independent
product laws. -/
theorem hasLaw_blockObs_of_fixed_split {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {m b : ℕ} (π : Equiv.Perm (Fin (m * b)))
    {obs : Fin (m * b) → Ω → α} (hindep : iIndepFun obs P) (hmeas : ∀ i, AEMeasurable (obs i) P) :
    HasLaw (fun ω j k ↦ obs (blockSplitIndex m b π j k) ω)
      (Measure.pi fun j : Fin m ↦ Measure.pi fun k : Fin b ↦
        P.map (obs (blockSplitIndex m b π j k))) P := by
  have _ : ∀ i, IsProbabilityMeasure (P.map (obs i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hmeas i)).mpr inferInstance
  have hpi : HasLaw (fun ω i ↦ obs i ω) (Measure.pi fun i ↦ P.map (obs i)) P :=
    hindep.hasLaw_pi (fun i ↦ ⟨hmeas i, rfl⟩)
  exact (measurePreserving_blockCurry m b π (fun i ↦ P.map (obs i))).hasLaw.comp hpi

/-- Under fixed split `π` and independent observations `obs`, the block Cox scores `S_j(β)` are
mutually independent across `j : Fin m`. -/
theorem iIndepFun_blockCoxScore_of_fixed_split {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P] {m b : ℕ}
    (π : Equiv.Perm (Fin (m * b))) {obs : Fin (m * b) → Ω → ℝ × Bool × E}
    (hindep : iIndepFun obs P) (hmeas : ∀ i, AEMeasurable (obs i) P) (β : E) :
    iIndepFun (fun j ω ↦
      blockCoxScore m b π (fun i ↦ (obs i ω).1) (fun i ↦ (obs i ω).2.1)
        (fun i ↦ (obs i ω).2.2) j β) P := by
  have _ : ∀ i, IsProbabilityMeasure (P.map (obs i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hmeas i)).mpr inferInstance
  have hblk := hasLaw_blockObs_of_fixed_split π hindep hmeas
  have hind_blk : iIndepFun (fun j ω k ↦ obs (blockSplitIndex m b π j k) ω) P :=
    (iIndepFun_iff_hasLaw_pi_pi fun j ↦
      (measurePreserving_eval _ j).hasLaw.comp hblk).mpr hblk
  exact hind_blk.comp (fun _ x ↦ coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1)
    (fun k ↦ (x k).2.2) β) (fun _ ↦ measurable_coxScore b β)

/-- Under fixed split `π` and independent observations `obs`, the block Cox partial
log-likelihoods `ℓ_j(β)` are mutually independent across `j : Fin m`. -/
theorem iIndepFun_blockCoxPartialLogLik_of_fixed_split {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {m b : ℕ}
    (π : Equiv.Perm (Fin (m * b))) {obs : Fin (m * b) → Ω → ℝ × Bool × E}
    (hindep : iIndepFun obs P) (hmeas : ∀ i, AEMeasurable (obs i) P) (β : E) :
    iIndepFun (fun j ω ↦
      blockCoxPartialLogLik m b π (fun i ↦ (obs i ω).1) (fun i ↦ (obs i ω).2.1)
        (fun i ↦ (obs i ω).2.2) j β) P := by
  have _ : ∀ i, IsProbabilityMeasure (P.map (obs i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hmeas i)).mpr inferInstance
  have hblk := hasLaw_blockObs_of_fixed_split π hindep hmeas
  have hind_blk : iIndepFun (fun j ω k ↦ obs (blockSplitIndex m b π j k) ω) P :=
    (iIndepFun_iff_hasLaw_pi_pi fun j ↦
      (measurePreserving_eval _ j).hasLaw.comp hblk).mpr hblk
  exact hind_blk.comp (fun _ x ↦ coxPartialLogLikelihood (fun k ↦ (x k).1) (fun k ↦ (x k).2.1)
    (fun k ↦ (x k).2.2) β) (fun _ ↦ measurable_coxPartialLogLikelihood b β)

/-- Under i.i.d. observations `obs` and an independent random permutation `π`, the randomly split
blocks `(obs (π (j, k)))_{j, k}` have i.i.d. product law
`Measure.pi (fun _ ↦ Measure.pi (fun _ ↦ μ))`. -/
theorem hasLaw_blockObs_of_random_split {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α} [IsProbabilityMeasure μ]
    {m b : ℕ} {obs : Ω → Fin (m * b) → α} (hobs : HasLaw obs (Measure.pi fun _ ↦ μ) P)
    [MeasurableSpace (Equiv.Perm (Fin (m * b)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m * b)))]
    {π : Ω → Equiv.Perm (Fin (m * b))} (hπ : AEMeasurable π P) (hindep : IndepFun π obs P) :
    HasLaw (fun ω j k ↦ obs ω (blockSplitIndex m b (π ω) j k))
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin b ↦ μ) P := by
  let F : Equiv.Perm (Fin (m * b)) × (Fin (m * b) → α) → (Fin m → Fin b → α) :=
    fun p j k ↦ p.2 (blockSplitIndex m b p.1 j k)
  have hFm : Measurable F := measurable_blockSplit m b
  have _ : IsProbabilityMeasure (P.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ).mpr inferInstance
  have hjoint_law : HasLaw (fun ω ↦ (π ω, obs ω))
      ((P.map π).prod (Measure.pi fun _ ↦ μ)) P := by
    refine ⟨hπ.prodMk hobs.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hπ hobs.aemeasurable).mp hindep, hobs.map_eq]
  have hF_law : HasLaw F (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin b ↦ μ)
      ((P.map π).prod (Measure.pi fun _ ↦ μ)) := by
    refine ⟨hFm.aemeasurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hFm hs, Measure.prod_apply (hFm hs)]
    have hslice : ∀ σ : Equiv.Perm (Fin (m * b)),
        (Measure.pi fun _ : Fin (m * b) ↦ μ) (Prod.mk σ ⁻¹' (F ⁻¹' s)) =
          (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin b ↦ μ) s := fun σ ↦ by
      have hFσ : Measurable (fun x : Fin (m * b) → α ↦ F (σ, x)) :=
        (measurePreserving_blockCurry m b σ (fun _ ↦ μ)).measurable
      change (Measure.pi fun _ : Fin (m * b) ↦ μ) ((fun x ↦ F (σ, x)) ⁻¹' s) = _
      rw [← Measure.map_apply hFσ hs, (measurePreserving_blockCurry m b σ (fun _ ↦ μ)).map_eq]
    simp_rw [hslice]
    rw [lintegral_const, measure_univ, mul_one]
  exact hF_law.comp hjoint_law

/-- Under random splitting of i.i.d. observations `obs`, the block Cox partial-likelihood scores
`S_j(β)` are mutually independent across `j : Fin m`. -/
theorem iIndepFun_blockCoxScore_of_random_split {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (ℝ × Bool × E)} [IsProbabilityMeasure μ] {m b : ℕ}
    {obs : Ω → Fin (m * b) → ℝ × Bool × E} (hobs : HasLaw obs (Measure.pi fun _ ↦ μ) P)
    [MeasurableSpace (Equiv.Perm (Fin (m * b)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m * b)))]
    {π : Ω → Equiv.Perm (Fin (m * b))} (hπ : AEMeasurable π P) (hindep : IndepFun π obs P)
    (β : E) :
    iIndepFun (fun j ω ↦
      blockCoxScore m b (π ω) (fun i ↦ (obs ω i).1) (fun i ↦ (obs ω i).2.1)
        (fun i ↦ (obs ω i).2.2) j β) P := by
  have hblk := hasLaw_blockObs_of_random_split hobs hπ hindep
  have hind_blk : iIndepFun (fun j ω k ↦ obs ω (blockSplitIndex m b (π ω) j k)) P :=
    (iIndepFun_iff_hasLaw_pi_pi fun j ↦
      (measurePreserving_eval _ j).hasLaw.comp hblk).mpr hblk
  exact hind_blk.comp (fun _ x ↦ coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1)
    (fun k ↦ (x k).2.2) β) (fun _ ↦ measurable_coxScore b β)

/-- Under random splitting of i.i.d. observations `obs`, any two blocks have identically
distributed Cox partial-likelihood scores `S_{j₁}(β)` and `S_{j₂}(β)`. -/
theorem identDistrib_blockCoxScore_of_random_split {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (ℝ × Bool × E)} [IsProbabilityMeasure μ] {m b : ℕ}
    {obs : Ω → Fin (m * b) → ℝ × Bool × E} (hobs : HasLaw obs (Measure.pi fun _ ↦ μ) P)
    [MeasurableSpace (Equiv.Perm (Fin (m * b)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m * b)))]
    {π : Ω → Equiv.Perm (Fin (m * b))} (hπ : AEMeasurable π P) (hindep : IndepFun π obs P)
    (β : E) (j₁ j₂ : Fin m) :
    IdentDistrib
      (fun ω ↦ blockCoxScore m b (π ω) (fun i ↦ (obs ω i).1) (fun i ↦ (obs ω i).2.1)
        (fun i ↦ (obs ω i).2.2) j₁ β)
      (fun ω ↦ blockCoxScore m b (π ω) (fun i ↦ (obs ω i).1) (fun i ↦ (obs ω i).2.1)
        (fun i ↦ (obs ω i).2.2) j₂ β) P P := by
  have hblk := hasLaw_blockObs_of_random_split hobs hπ hindep
  let scoreOfBlock : (Fin b → ℝ × Bool × E) → E := fun x ↦
    coxScore (fun k ↦ (x k).1) (fun k ↦ (x k).2.1) (fun k ↦ (x k).2.2) β
  have hscore_law : HasLaw scoreOfBlock ((Measure.pi fun _ : Fin b ↦ μ).map scoreOfBlock)
      (Measure.pi fun _ : Fin b ↦ μ) :=
    ⟨(measurable_coxScore b β).aemeasurable, rfl⟩
  have h1 := hscore_law.comp ((measurePreserving_eval _ j₁).hasLaw.comp hblk)
  have h2 := hscore_law.comp ((measurePreserving_eval _ j₂).hasLaw.comp hblk)
  exact h1.identDistrib h2

/-- Under random splitting of i.i.d. observations `obs` into non-empty blocks (`1 ≤ b`) with
strictly positive standardization `0 < I`, the standardized Gaussian probability integral
transforms `U_j(β) = Φ(I⁻¹/² ⟨S_j(β), v⟩)` are mutually independent and identically distributed
across `j : Fin m`. -/
theorem iIndepFun_identDistrib_blockCoxScore_pit_of_random_split {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (ℝ × Bool × E)} [IsProbabilityMeasure μ] {m b : ℕ} (_hb : 1 ≤ b)
    {obs : Ω → Fin (m * b) → ℝ × Bool × E} (hobs : HasLaw obs (Measure.pi fun _ ↦ μ) P)
    [MeasurableSpace (Equiv.Perm (Fin (m * b)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (m * b)))]
    {π : Ω → Equiv.Perm (Fin (m * b))} (hπ : AEMeasurable π P) (hindep : IndepFun π obs P)
    (β v : E) (I : ℝ) (_hI : 0 < I) :
    let U : Fin m → Ω → ℝ := fun j ω ↦
      cdf (gaussianReal 0 1) ((√I)⁻¹ * inner ℝ
        (blockCoxScore m b (π ω) (fun i ↦ (obs ω i).1) (fun i ↦ (obs ω i).2.1)
          (fun i ↦ (obs ω i).2.2) j β) v)
    iIndepFun U P ∧ ∀ j₁ j₂ : Fin m, IdentDistrib (U j₁) (U j₂) P P := by
  intro U
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  let g : E → ℝ := fun w ↦ cdf (gaussianReal 0 1) ((√I)⁻¹ * inner ℝ w v)
  have hg : Measurable g :=
    hcont_cdf.measurable.comp
      (measurable_const.mul (continuous_id.inner continuous_const).measurable)
  refine ⟨(iIndepFun_blockCoxScore_of_random_split hobs hπ hindep β).comp (fun _ ↦ g) fun _ ↦ hg,
    fun j₁ j₂ ↦ (identDistrib_blockCoxScore_of_random_split hobs hπ hindep β j₁ j₂).comp hg⟩

end BlockMeasurabilityAndSplitting

section BlockAsymptoticNormalityAndPIT

/-- Continuous mapping of standard Gaussian convergence in distribution: if `T n → N(0, 1)` in
distribution, then `Φ(T n) → Uniform(0, 1)` in distribution. -/
theorem tendstoInDistribution_cdf_gaussianReal_uniformMeasure {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hT : TendstoInDistribution T atTop Z P P') :
    TendstoInDistribution (fun n ω ↦ cdf (gaussianReal 0 1) (T n ω)) atTop (id : ℝ → ℝ) P
      (uniformMeasure 0 1) := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hc := hT.continuous_comp hcont
  have hcdf_law : HasLaw (cdf (gaussianReal 0 1)) (uniformMeasure 0 1) (gaussianReal 0 1) :=
    ⟨hcont.measurable.aemeasurable,
      (Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1)).trans
        uniformMeasure_zero_one_eq_restrict_Icc.symm⟩
  have hcomp_law : HasLaw (fun ω' ↦ cdf (gaussianReal 0 1) (Z ω')) (uniformMeasure 0 1) P' :=
    hcdf_law.comp hZ
  refine ⟨hc.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hlim : (⟨P'.map (fun ω' ↦ cdf (gaussianReal 0 1) (Z ω')), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(uniformMeasure 0 1).map id, inferInstance⟩ := by
    ext1; simp [hcomp_law.map_eq, Measure.map_id]
  exact hlim ▸ hc.tendsto

/-- Grounded asymptotic normality and uniform probability integral transform convergence of
randomly split block Cox partial-likelihood scores under `IsBaselineSurvival` and `IsCoxPHLaw`
(`secSynthetic`, `examplePH`, `eqPartialLik`, `inducedRepl20261115.tex`, lines 682–716). -/
theorem tendstoInDistribution_blockCoxScore_of_isCoxPHLaw
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {μ : Measure (ℝ × Bool × E)} {μ₀ : Measure ℝ} {β_star v : E}
    (h₀ : IsBaselineSurvival μ₀)
    (hph : IsCoxPHLaw (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) μ₀ β_star)
    (huncens : ∀ᵐ x ∂μ, x.2.1 = true)
    (hnonconst : ¬ ∃ c : ℝ, ∀ᵐ z ∂(μ.map fun x : ℝ × Bool × E ↦ x.2.2), inner ℝ v z = c)
    {m b : ℕ → ℕ} (hb : Tendsto b atTop atTop) (j : (n : ℕ) → Fin (m n))
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (m n * b n)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (Fin (m n * b n)))]
    {obs : (n : ℕ) → Ω n → Fin (m n * b n) → ℝ × Bool × E}
    (hobs : ∀ n, HasLaw (obs n) (Measure.pi fun _ : Fin (m n * b n) ↦ μ) (P n))
    {π : (n : ℕ) → Ω n → Equiv.Perm (Fin (m n * b n))}
    (hπ : ∀ n, AEMeasurable (π n) (P n))
    (hindep : ∀ n, IndepFun (π n) (obs n) (P n)) :
    let I_inf : ℝ := coxAsympInfo (μ.map fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) β_star β_star v
    TendstoInDistribution
      (fun n ω ↦ (√(I_inf * (b n : ℝ)))⁻¹ *
        inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star) v)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) ∧
    TendstoInDistribution
      (fun n ω ↦ cdf (gaussianReal 0 1) ((√(I_inf * (b n : ℝ)))⁻¹ *
        inner ℝ (blockCoxScore (m n) (b n) (π n ω) (fun i ↦ (obs n ω i).1)
          (fun i ↦ (obs n ω i).2.1) (fun i ↦ (obs n ω i).2.2) (j n) β_star) v))
      atTop (id : ℝ → ℝ) P (uniformMeasure 0 1) := by
  have hproj_meas : Measurable (fun x : ℝ × Bool × E ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mp
      ((isCoxPHLaw_def _ μ₀ β_star).mp hph).1
  have hblk_law : ∀ n, HasLaw (fun ω k ↦ obs n ω (blockSplitIndex (m n) (b n) (π n ω) (j n) k))
      (Measure.pi fun _ : Fin (b n) ↦ μ) (P n) := fun n ↦
    (measurePreserving_eval _ (j n)).hasLaw.comp
      (hasLaw_blockObs_of_random_split (hobs n) (hπ n) (hindep n))
  exact tendstoInDistribution_coxScore_of_isCoxPHLaw h₀ hph huncens hnonconst hb hblk_law

end BlockAsymptoticNormalityAndPIT

end Papers.arxiv_2603_27718
