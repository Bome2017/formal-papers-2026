module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun
   Shi, "Perturbation is All You Need for Extrapolating Language Models", arXiv:2605.04344 (v2),
   https://arxiv.org/abs/2605.04344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04344.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Autoregressive Factorization, Perturbed Objectives, and Algorithms 1–2

Formalization of Section 2 and Appendix S1.1 of Cen–Zhu–Shen–Shi (`arXiv:2605.04344v2`,
`main_v3_arxiv.tex`) under standard Lean axioms:

1. **Autoregressive factorization (Sec 2, lines 554–601)**: `prefixOf`, `autoregStepKernel`,
   `autoregMeasure`, `autoregMeasure_apply_singleton`, and ground-truth/model comparison.
2. **Perturbed model & Jensen ELBO (Sec 2, lines 573–586)**: `perturbedKernel` bridge,
   `log_expected_ge_expected_log`, `log_expected_ge_expected_log_fintype`, and
   `perturbed_logLik_ge_expected_log`.
3. **Training objectives & proper scoring rules (`eqn: obj_log`, lines 594–600;
   `eqn: loss_score_population`, `eqn: obj_brier`, App S1.1, lines 1318–1359)**: `tokenProb`,
   `logObjective`, `scoreObjective`, `brierObjective`, `brierObjective_eq_powerScore_two`,
   `expected_powerScore_two_eq_sub_sqDist`, and `powerScore_unique_maximizer` ($\alpha > 1$).
4. **Algorithms 1–2 (`alg: pretrain`, lines 607–624; `alg: inference`, lines 627–643)**:
   `algPretrainLog`, `IsAlgPretrainLogMaximizer`, `algPretrainScore`, `IsAlgPretrainMaximizer`,
   `algInferenceStep`, `algInferenceKernel`, and EOS stability.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_04344

section AutoregressiveFactorization

variable {𝒱 : Type*}

/-- Prefix projection $\bm{X}_{<t} = (X_1, \dots, X_{t-1})$ in `Fin t.1 → 𝒱`. -/
def prefixOf {L : ℕ} (t : Fin L) (x : Fin L → 𝒱) : Fin t.1 → 𝒱 :=
  fun j ↦ x ⟨j.1, lt_trans j.2 t.isLt⟩

/-- Definitional unfolding of `prefixOf`. -/
lemma prefixOf_def {L : ℕ} (t : Fin L) (x : Fin L → 𝒱) :
    prefixOf t x = fun j ↦ x ⟨j.1, lt_trans j.2 t.isLt⟩ := by rfl

/-- Pointwise evaluation of `prefixOf`. -/
@[simp, grind =]
lemma prefixOf_apply {L : ℕ} (t : Fin L) (x : Fin L → 𝒱) (j : Fin t.1) :
    prefixOf t x j = x ⟨j.1, lt_trans j.2 t.isLt⟩ := by rfl

/-- Restriction of `prefixOf` along `Fin.castSucc` equals `prefixOf` of `Fin.init`. -/
lemma prefixOf_castSucc {L : ℕ} (t : Fin L) (x : Fin (L + 1) → 𝒱) :
    prefixOf t.castSucc x = prefixOf t (Fin.init x) := by ext j; rfl

/-- `prefixOf` at the final index `Fin.last L` equals `Fin.init x`. -/
lemma prefixOf_last {L : ℕ} (x : Fin (L + 1) → 𝒱) :
    prefixOf (Fin.last L) x = Fin.init x := by ext j; rfl

section MeasureConstruction

variable [MeasurableSpace 𝒱]

private lemma measurable_finSnoc (L : ℕ) :
    Measurable (fun p : (Fin L → 𝒱) × 𝒱 ↦ Fin.snoc (α := fun _ ↦ 𝒱) p.1 p.2) := by
  rw [measurable_pi_iff]
  refine Fin.lastCases ?_ fun j ↦ ?_
  · have h : (fun p : (Fin L → 𝒱) × 𝒱 ↦
        Fin.snoc (α := fun _ ↦ 𝒱) p.1 p.2 (Fin.last L)) = Prod.snd :=
      funext fun p ↦ Fin.snoc_last _ _
    rw [h]; exact measurable_snd
  · have h : (fun p : (Fin L → 𝒱) × 𝒱 ↦
        Fin.snoc (α := fun _ ↦ 𝒱) p.1 p.2 j.castSucc) = fun p ↦ p.1 j :=
      funext fun p ↦ Fin.snoc_castSucc _ _ _
    rw [h]; exact (measurable_pi_apply j).comp measurable_fst

/-- One-step extension kernel mapping `y : Fin L → 𝒱` to `Fin.snoc y v` with `v ~ K y`. -/
noncomputable def autoregStepKernel {L : ℕ} (K : Kernel (Fin L → 𝒱) 𝒱) :
    Kernel (Fin L → 𝒱) (Fin (L + 1) → 𝒱) :=
  (Kernel.id ×ₖ K).map fun p ↦ Fin.snoc (α := fun _ ↦ 𝒱) p.1 p.2

/-- Definitional unfolding of `autoregStepKernel`. -/
lemma autoregStepKernel_def {L : ℕ} (K : Kernel (Fin L → 𝒱) 𝒱) :
    autoregStepKernel K =
      (Kernel.id ×ₖ K).map fun p ↦ Fin.snoc (α := fun _ ↦ 𝒱) p.1 p.2 := by rfl

/-- `autoregStepKernel K` is a Markov kernel whenever `K` is a Markov kernel. -/
instance instIsMarkovKernelAutoregStepKernel {L : ℕ} (K : Kernel (Fin L → 𝒱) 𝒱)
    [IsMarkovKernel K] : IsMarkovKernel (autoregStepKernel K) := by
  rw [autoregStepKernel_def]; exact Kernel.IsMarkovKernel.map _ (measurable_finSnoc L)

private lemma autoregStepKernel_apply_singleton [MeasurableSingletonClass 𝒱] {L : ℕ}
    (K : Kernel (Fin L → 𝒱) 𝒱) [IsMarkovKernel K] (y : Fin L → 𝒱) (x : Fin (L + 1) → 𝒱) :
    autoregStepKernel K y {x} =
      Set.indicator {Fin.init x} (fun _ ↦ K (Fin.init x) {x (Fin.last L)}) y := by
  have hpre : (fun p : (Fin L → 𝒱) × 𝒱 ↦ Fin.snoc (α := fun _ ↦ 𝒱) p.1 p.2) ⁻¹' {x} =
      ({Fin.init x} : Set (Fin L → 𝒱)) ×ˢ ({x (Fin.last L)} : Set 𝒱) := by
    ext ⟨z, v⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
    exact ⟨fun h ↦ Fin.snoc_inj.mp (h.trans (Fin.snoc_init_self x).symm),
      fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Fin.snoc_init_self x⟩
  rw [autoregStepKernel_def,
    Kernel.map_apply' _ (measurable_finSnoc L) _ (measurableSet_singleton x), hpre,
    Kernel.prod_apply_prod, Kernel.id_apply,
    Measure.dirac_apply' y (measurableSet_singleton (Fin.init x))]
  by_cases hy : y = Fin.init x <;> simp [hy]

/-- Joint sequence distribution induced inductively on `L` by conditional kernels `P`. -/
noncomputable def autoregMeasure :
    ∀ {L : ℕ} (_P : ∀ t : Fin L, Kernel (Fin t.1 → 𝒱) 𝒱), Measure (Fin L → 𝒱)
  | 0, _ => Measure.dirac Fin.elim0
  | L + 1, P =>
      (autoregMeasure (fun t : Fin L ↦ P t.castSucc)).bind (autoregStepKernel (P (Fin.last L)))

/-- Base case `L = 0` for `autoregMeasure`. -/
lemma autoregMeasure_zero (P : ∀ t : Fin 0, Kernel (Fin t.1 → 𝒱) 𝒱) :
    autoregMeasure P = Measure.dirac Fin.elim0 := by rfl

/-- Inductive step `L + 1` for `autoregMeasure`. -/
lemma autoregMeasure_succ {L : ℕ} (P : ∀ t : Fin (L + 1), Kernel (Fin t.1 → 𝒱) 𝒱) :
    autoregMeasure P = (autoregMeasure (fun t : Fin L ↦ P t.castSucc)).bind
      (autoregStepKernel (P (Fin.last L))) := by rfl

/-- `autoregMeasure P` is a probability measure when each conditional kernel is Markov. -/
instance instIsProbabilityMeasureAutoregMeasure :
    ∀ {L : ℕ} (P : ∀ t : Fin L, Kernel (Fin t.1 → 𝒱) 𝒱) [∀ t, IsMarkovKernel (P t)],
      IsProbabilityMeasure (autoregMeasure P)
  | 0, P, _ => by rw [autoregMeasure_zero]; infer_instance
  | L + 1, P, _ => by
      have ih := instIsProbabilityMeasureAutoregMeasure (fun t : Fin L ↦ P t.castSucc)
      rw [autoregMeasure_succ]
      exact ⟨by rw [Measure.bind_apply MeasurableSet.univ
        (autoregStepKernel (P (Fin.last L))).measurable.aemeasurable]; simp⟩

/-- Chain-rule factorization of `autoregMeasure P` on singletons in `ℝ≥0∞`. -/
theorem autoregMeasure_singleton [MeasurableSingletonClass 𝒱] :
    ∀ {L : ℕ} (P : ∀ t : Fin L, Kernel (Fin t.1 → 𝒱) 𝒱) [∀ t, IsMarkovKernel (P t)]
      (x : Fin L → 𝒱), autoregMeasure P {x} = ∏ t : Fin L, P t (prefixOf t x) {x t}
  | 0, P, _, x => by
      rw [autoregMeasure_zero, Measure.dirac_apply' Fin.elim0 (measurableSet_singleton x)]
      simp [Subsingleton.elim Fin.elim0 x]
  | L + 1, P, _, x => by
      have ih := autoregMeasure_singleton (fun t : Fin L ↦ P t.castSucc) (Fin.init x)
      rw [autoregMeasure_succ, Measure.bind_apply (measurableSet_singleton x)
        (autoregStepKernel (P (Fin.last L))).measurable.aemeasurable]
      have hfun : (fun y ↦ autoregStepKernel (P (Fin.last L)) y {x}) =
          Set.indicator {Fin.init x} (fun _ ↦ P (Fin.last L) (Fin.init x) {x (Fin.last L)}) :=
        funext fun y ↦ autoregStepKernel_apply_singleton (P (Fin.last L)) y x
      rw [hfun, lintegral_indicator_const (measurableSet_singleton (Fin.init x)), ih,
        Fin.prod_univ_castSucc, mul_comm, prefixOf_last x]
      refine congrArg (· * P (Fin.last L) (Fin.init x) {x (Fin.last L)})
        (Finset.prod_congr rfl fun t _ ↦ by rw [← prefixOf_castSucc t x]; rfl)

/-- Chain-rule factorization of `autoregMeasure P` on singletons (Section 2, lines 554–559):
`(autoregMeasure P).real {x} = ∏ t : Fin L, (P t (prefixOf t x)).real {x t}`. -/
theorem autoregMeasure_apply_singleton [MeasurableSingletonClass 𝒱] {L : ℕ}
    (P : ∀ t : Fin L, Kernel (Fin t.1 → 𝒱) 𝒱) [∀ t, IsMarkovKernel (P t)] (x : Fin L → 𝒱) :
    (autoregMeasure P).real {x} = ∏ t : Fin L, (P t (prefixOf t x)).real {x t} := by
  simp_rw [measureReal_def]; rw [autoregMeasure_singleton P x, ENNReal.toReal_prod]

/-- Simultaneous chain-rule factorization for ground truth `Pstar` and model `P θ`. -/
theorem autoregMeasure_true_and_model_apply_singleton {Θ : Type*} [MeasurableSingletonClass 𝒱]
    {L : ℕ} (Pstar : ∀ t : Fin L, Kernel (Fin t.1 → 𝒱) 𝒱) [∀ t, IsMarkovKernel (Pstar t)]
    (P : Θ → ∀ t : Fin L, Kernel (Fin t.1 → 𝒱) 𝒱) [∀ θ t, IsMarkovKernel (P θ t)]
    (θ : Θ) (x : Fin L → 𝒱) :
    (autoregMeasure Pstar).real {x} = ∏ t : Fin L, (Pstar t (prefixOf t x)).real {x t} ∧
      (autoregMeasure (P θ)).real {x} = ∏ t : Fin L, (P θ t (prefixOf t x)).real {x t} :=
  ⟨autoregMeasure_apply_singleton Pstar x, autoregMeasure_apply_singleton (P θ) x⟩

/-- Agreement of all conditional kernels `P₁ t y = P₂ t y` implies equal sequence laws. -/
theorem autoregMeasure_eq_of_cond_eq :
    ∀ {L : ℕ} {P₁ P₂ : ∀ t : Fin L, Kernel (Fin t.1 → 𝒱) 𝒱},
      (∀ (t : Fin L) (y : Fin t.1 → 𝒱), P₁ t y = P₂ t y) →
      autoregMeasure P₁ = autoregMeasure P₂
  | 0, _, _, _ => by simp only [autoregMeasure_zero]
  | L + 1, P₁, P₂, heq => by
      have hinit := autoregMeasure_eq_of_cond_eq fun t y ↦ heq t.castSucc y
      have hlast : P₁ (Fin.last L) = P₂ (Fin.last L) := by ext1 y; exact heq (Fin.last L) y
      rw [autoregMeasure_succ, autoregMeasure_succ, hinit, hlast]

end MeasureConstruction

end AutoregressiveFactorization

section PerturbedAutoregressiveAndJensen

variable {𝓧 𝒱 𝓥 Θ : Type*}

/-- Singleton evaluation of `perturbedKernel P T θ x` as a Bochner integral over `T x`. -/
theorem perturbedKernel_real_singleton [MeasurableSpace 𝓧] [MeasurableSpace 𝓥]
    [MeasurableSingletonClass 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    (θ : Θ) [IsMarkovKernel (P θ)] (x : 𝓧) (v : 𝓥) :
    (perturbedKernel P T θ x).real {v} = ∫ y, (P θ y).real {v} ∂T x :=
  perturbedKernel_real_apply_set P T θ x (measurableSet_singleton v)

/-- Induced sequence law along measurable prefix embeddings `φ t : (Fin t.1 → 𝒱) → 𝓧`. -/
theorem autoregMeasure_perturbedKernel_apply_singleton [MeasurableSpace 𝓧] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] {L : ℕ} (P : Θ → Kernel 𝓧 𝒱) (T : Kernel 𝓧 𝓧) (θ : Θ)
    [IsMarkovKernel (P θ)] [IsMarkovKernel T]
    (φ : ∀ t : Fin L, (Fin t.1 → 𝒱) → 𝓧) (hφ : ∀ t, Measurable (φ t)) (x : Fin L → 𝒱) :
    (autoregMeasure (fun t ↦ (perturbedKernel P T θ).comap (φ t) (hφ t))).real {x} =
      ∏ t : Fin L, ∫ y, (P θ y).real {x t} ∂T (φ t (prefixOf t x)) := by
  rw [autoregMeasure_apply_singleton]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Kernel.comap_apply, perturbedKernel_real_singleton]

/-- General Jensen lower bound for `Real.log` via `ConvexOn.map_integral_le` on `-Real.log` over
`Set.Ici c` (`c > 0`). -/
theorem log_expected_ge_expected_log {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hfc : ∀ᵐ y ∂μ, c ≤ f y) (hf : Integrable f μ)
    (hlog : Integrable (fun y ↦ Real.log (f y)) μ) :
    ∫ y, Real.log (f y) ∂μ ≤ Real.log (∫ y, f y ∂μ) := by
  have hconv : ConvexOn ℝ (Set.Ici c) (fun t : ℝ ↦ -Real.log t) :=
    (strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ici_subset_Ioi.mpr hc) (convex_Ici c)).neg
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log t) (Set.Ici c) :=
    (Real.continuousOn_log.mono fun t ht ↦ (lt_of_lt_of_le hc ht).ne').neg
  have hmap := hconv.map_integral_le hcont isClosed_Ici hfc hf hlog.neg
  have hneg : ∫ y, -Real.log (f y) ∂μ = -(∫ y, Real.log (f y) ∂μ) := integral_neg _
  change -Real.log (∫ y, f y ∂μ) ≤ ∫ y, -Real.log (f y) ∂μ at hmap
  rw [hneg] at hmap; linarith

/-- Jensen lower bound for `Real.log` when `f y ∈ Set.Icc c M` `μ`-a.e. with `0 < c`. -/
theorem log_expected_ge_expected_log_of_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {c M : ℝ} (hc : 0 < c)
    (hfm : AEStronglyMeasurable f μ) (hf_mem : ∀ᵐ y ∂μ, f y ∈ Set.Icc c M) :
    ∫ y, Real.log (f y) ∂μ ≤ Real.log (∫ y, f y ∂μ) := by
  have hf_int : Integrable f μ := Integrable.of_bound hfm (max |c| |M|) (by
    filter_upwards [hf_mem] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (lt_of_lt_of_le hc hy.1).le]
    exact hy.2.trans ((le_abs_self M).trans (le_max_right |c| |M|)))
  have hlog_int : Integrable (fun y ↦ Real.log (f y)) μ := Integrable.of_bound
    (Real.measurable_log.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable
    (max |Real.log c| |Real.log M|) (by
      filter_upwards [hf_mem] with y hy
      rw [Real.norm_eq_abs, abs_le]
      have hlo := Real.log_le_log hc hy.1
      have h1 : -max |Real.log c| |Real.log M| ≤ -|Real.log c| := neg_le_neg (le_max_left _ _)
      exact ⟨by linarith [neg_abs_le (Real.log c)],
        (Real.log_le_log (lt_of_lt_of_le hc hy.1) hy.2).trans
          ((le_abs_self (Real.log M)).trans (le_max_right _ _))⟩)
  exact log_expected_ge_expected_log μ hc
    (by filter_upwards [hf_mem] with y hy; exact hy.1) hf_int hlog_int

/-- Finite-support Jensen lower bound for `Real.log` when `0 < q y` for all `y : α`, via
`c = Finset.univ.inf' Finset.univ_nonempty q`. -/
theorem log_expected_ge_expected_log_fintype {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {q : α → ℝ}
    (hq : ∀ y, 0 < q y) : ∫ y, Real.log (q y) ∂μ ≤ Real.log (∫ y, q y ∂μ) := by
  let _ := Fintype.ofFinite α
  have hne : Nonempty α := by
    by_contra! h; simpa [Set.eq_empty_of_isEmpty (Set.univ : Set α)] using measure_univ (μ := μ)
  have hneU : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  exact log_expected_ge_expected_log_of_mem_Icc (M := Finset.univ.sup' hneU q) μ
    ((Finset.lt_inf'_iff hneU).mpr fun y _ ↦ hq y) Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦
      ⟨Finset.inf'_le q (Finset.mem_univ y), Finset.le_sup' q (Finset.mem_univ y)⟩)

/-- Jensen ELBO lower bound for the perturbed autoregressive log-likelihood (lines 580–586). -/
theorem perturbed_logLik_ge_expected_log [MeasurableSpace 𝓧] [MeasurableSpace 𝓥]
    [MeasurableSingletonClass 𝓥] (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧)
    (θ : Θ) [IsMarkovKernel (P θ)] [IsMarkovKernel T] (x : 𝓧) (v : 𝓥)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ᵐ y ∂T x, c ≤ (P θ y).real {v}) :
    ∫ y, Real.log ((P θ y).real {v}) ∂T x ≤ Real.log ((perturbedKernel P T θ x).real {v}) := by
  rw [perturbedKernel_real_singleton]
  have hm : AEStronglyMeasurable (fun y ↦ (P θ y).real {v}) (T x) :=
    (Kernel.measurable_coe (P θ) (measurableSet_singleton v)).ennreal_toReal.aestronglyMeasurable
  exact log_expected_ge_expected_log_of_mem_Icc (T x) hc hm
    (by filter_upwards [hbound] with y hy; exact ⟨hy, measureReal_le_one⟩)

/-- Finite-prefix-space specialization of `perturbed_logLik_ge_expected_log`. -/
theorem perturbed_logLik_ge_expected_log_fintype [Finite 𝓧] [MeasurableSpace 𝓧]
    [MeasurableSingletonClass 𝓧] [MeasurableSpace 𝓥] [MeasurableSingletonClass 𝓥]
    (P : Θ → Kernel 𝓧 𝓥) (T : Kernel 𝓧 𝓧) (θ : Θ) [IsMarkovKernel (P θ)]
    [IsMarkovKernel T] (x : 𝓧) (v : 𝓥) (hpos : ∀ y : 𝓧, 0 < (P θ y).real {v}) :
    ∫ y, Real.log ((P θ y).real {v}) ∂T x ≤ Real.log ((perturbedKernel P T θ x).real {v}) := by
  rw [perturbedKernel_real_singleton]
  exact log_expected_ge_expected_log_fintype (T x) hpos

end PerturbedAutoregressiveAndJensen

section TrainingObjectivesAndScoringRules

variable {𝓧 𝒱 Θ : Type*}

section ProperScorePrimitives

/-- Probability simplex predicate on a finite vocabulary `𝒱`: nonnegativity and unit total mass. -/
def IsProbDist [Fintype 𝒱] (p : 𝒱 → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ ∑ v : 𝒱, p v = 1

/-- Definitional unfolding of `IsProbDist`. -/
lemma isProbDist_iff [Fintype 𝒱] (p : 𝒱 → ℝ) :
    IsProbDist p ↔ (∀ v, 0 ≤ p v) ∧ ∑ v : 𝒱, p v = 1 := by rfl

/-- One-hot indicator vector at token `v : 𝒱`. -/
noncomputable def onehot (v : 𝒱) : 𝒱 → ℝ :=
  by classical exact fun w ↦ if w = v then 1 else 0

/-- Expected score `∑ v, q v * S p v` of a scoring rule `S` under target distribution `q`. -/
def expectedScore [Fintype 𝒱] (S : (𝒱 → ℝ) → 𝒱 → ℝ) (p q : 𝒱 → ℝ) : ℝ :=
  ∑ v : 𝒱, q v * S p v

/-- Definitional unfolding of `expectedScore`. -/
lemma expectedScore_def [Fintype 𝒱] (S : (𝒱 → ℝ) → 𝒱 → ℝ) (p q : 𝒱 → ℝ) :
    expectedScore S p q = ∑ v : 𝒱, q v * S p v := by rfl

/-- Evaluating `expectedScore` against a one-hot target recovers the pointwise score `S p v`. -/
@[simp]
lemma expectedScore_onehot_right [Fintype 𝒱] (S : (𝒱 → ℝ) → 𝒱 → ℝ) (p : 𝒱 → ℝ) (v : 𝒱) :
    expectedScore S p (onehot v) = S p v := by
  rw [expectedScore_def, Finset.sum_eq_single v]
  · simp [onehot]
  · intro w _ hne; simp [onehot, hne]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- Real-valued logarithmic loss `-Real.log (p v)`. -/
noncomputable def realLogLoss (p : 𝒱 → ℝ) (v : 𝒱) : ℝ :=
  -Real.log (p v)

/-- Definitional unfolding of `realLogLoss`. -/
lemma realLogLoss_def (p : 𝒱 → ℝ) (v : 𝒱) :
    realLogLoss p v = -Real.log (p v) := by rfl

/-- Selten's `α`-power scoring rule `α * (p v) ^ (α - 1) - (α - 1) * ∑ j, (p j) ^ α`. -/
noncomputable def powerScore [Fintype 𝒱] (α : ℝ) (p : 𝒱 → ℝ) (v : 𝒱) : ℝ :=
  α * (p v) ^ (α - 1) - (α - 1) * ∑ j : 𝒱, (p j) ^ α

/-- Definitional unfolding of `powerScore`. -/
lemma powerScore_def [Fintype 𝒱] (α : ℝ) (p : 𝒱 → ℝ) (v : 𝒱) :
    powerScore α p v = α * (p v) ^ (α - 1) - (α - 1) * ∑ j : 𝒱, (p j) ^ α := by rfl

/-- Negated `α`-power score (the `α`-power loss). -/
noncomputable def powerLoss [Fintype 𝒱] (α : ℝ) (p : 𝒱 → ℝ) (v : 𝒱) : ℝ :=
  -powerScore α p v

/-- Relationship between `powerLoss` and `powerScore`. -/
lemma powerLoss_eq_neg_powerScore [Fintype 𝒱] (α : ℝ) (p : 𝒱 → ℝ) (v : 𝒱) :
    powerLoss α p v = -powerScore α p v := by rfl

end ProperScorePrimitives

section MeasureVocabulary

variable [MeasurableSpace 𝓧] [MeasurableSpace 𝒱]

/-- Real-valued token-level conditional probability vector `v ↦ (K y).real {v}`. -/
noncomputable def tokenProb (K : Kernel 𝓧 𝒱) (y : 𝓧) (v : 𝒱) : ℝ := (K y).real {v}

/-- Definitional unfolding of `tokenProb`. -/
lemma tokenProb_def (K : Kernel 𝓧 𝒱) (y : 𝓧) :
    tokenProb K y = fun v ↦ (K y).real {v} := by rfl

/-- Coordinate evaluation of `tokenProb`. -/
@[simp, grind =]
lemma tokenProb_apply (K : Kernel 𝓧 𝒱) (y : 𝓧) (v : 𝒱) :
    tokenProb K y v = (K y).real {v} := by rfl

/-- For any Markov kernel `K`, `tokenProb K y` lies in the probability simplex `IsProbDist`. -/
lemma isProbDist_tokenProb [Fintype 𝒱] [MeasurableSingletonClass 𝒱] (K : Kernel 𝓧 𝒱)
    [IsMarkovKernel K] (y : 𝓧) : IsProbDist (tokenProb K y) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  simp only [tokenProb_apply, measureReal_def]
  rw [← ENNReal.toReal_sum (fun v _ ↦ measure_ne_top (K y) {v}), sum_measure_singleton]; simp

/-- Two Markov kernels into a finite discrete vocabulary agree at `y` iff `tokenProb` agrees. -/
lemma kernel_apply_eq_iff_tokenProb_eq [Finite 𝒱] [MeasurableSingletonClass 𝒱]
    (K₁ K₂ : Kernel 𝓧 𝒱) [IsMarkovKernel K₁] [IsMarkovKernel K₂] (y : 𝓧) :
    K₁ y = K₂ y ↔ tokenProb K₁ y = tokenProb K₂ y := by
  classical
  let _ := Fintype.ofFinite 𝒱
  refine ⟨fun h ↦ by ext v; simp [tokenProb_apply, h], fun h ↦ ?_⟩
  ext s _
  have hsum (K : Kernel 𝓧 𝒱) [IsMarkovKernel K] :
      K y s = ∑ v ∈ Finset.univ.filter (· ∈ s), ENNReal.ofReal (tokenProb K y v) := by
    conv_lhs => rw [show s = ↑(Finset.univ.filter (· ∈ s)) by ext v; simp]
    rw [← sum_measure_singleton]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [tokenProb_apply, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsum K₁, hsum K₂, h]

/-- Perturbed log-likelihood training objective `eqn: obj_log` (lines 594–600). -/
noncomputable def logObjective {L m : ℕ} (P : Θ → Kernel 𝓧 𝒱) (θ : Θ)
    (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ t : Fin L, Real.log (tokenProb (P θ) (tildeX t i) (x t))

/-- Definitional unfolding of `logObjective`. -/
lemma logObjective_def {L m : ℕ} (P : Θ → Kernel 𝓧 𝒱) (θ : Θ)
    (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) : logObjective P θ tildeX x =
      (1 / (m : ℝ)) * ∑ i : Fin m, ∑ t : Fin L,
        Real.log (tokenProb (P θ) (tildeX t i) (x t)) := by rfl

/-- Perturbed scoring-rule training objective `eqn: loss_score_population`
(Appendix S1.1, lines 1346–1348) via `expectedScore` against `onehot (x t)`. -/
noncomputable def scoreObjective [Fintype 𝒱] {L m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ)
    (P : Θ → Kernel 𝓧 𝒱) (θ : Θ) (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) : ℝ :=
  (1 / (m : ℝ)) * ∑ t : Fin L, ∑ i : Fin m,
    expectedScore S (tokenProb (P θ) (tildeX t i)) (onehot (x t))

/-- Definitional unfolding of `scoreObjective`. -/
lemma scoreObjective_def [Fintype 𝒱] {L m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ)
    (P : Θ → Kernel 𝓧 𝒱) (θ : Θ) (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) :
    scoreObjective S P θ tildeX x = (1 / (m : ℝ)) * ∑ t : Fin L, ∑ i : Fin m,
      expectedScore S (tokenProb (P θ) (tildeX t i)) (onehot (x t)) := by rfl

/-- Direct evaluation of `scoreObjective` as a double sum of point scores. -/
theorem scoreObjective_eq_sum [Fintype 𝒱] {L m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ)
    (P : Θ → Kernel 𝓧 𝒱) (θ : Θ) (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) :
    scoreObjective S P θ tildeX x =
      (1 / (m : ℝ)) * ∑ t : Fin L, ∑ i : Fin m, S (tokenProb (P θ) (tildeX t i)) (x t) := by
  simp only [scoreObjective_def, expectedScore_onehot_right]

/-- Identification of `logObjective` with `scoreObjective` for `-realLogLoss`. -/
theorem logObjective_eq_scoreObjective [Fintype 𝒱] {L m : ℕ} (P : Θ → Kernel 𝓧 𝒱) (θ : Θ)
    (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) : logObjective P θ tildeX x =
      scoreObjective (fun p v ↦ -realLogLoss p v) P θ tildeX x := by
  rw [logObjective_def, scoreObjective_eq_sum, Finset.sum_comm]
  simp only [realLogLoss_def, neg_neg]

/-- Perturbed Brier training objective `eqn: obj_brier` (Appendix S1.1, lines 1351–1358). -/
noncomputable def brierObjective [Fintype 𝒱] {L m : ℕ} (P : Θ → Kernel 𝓧 𝒱) (θ : Θ)
    (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ t : Fin L,
    (2 * tokenProb (P θ) (tildeX t i) (x t) - ∑ v : 𝒱, tokenProb (P θ) (tildeX t i) v ^ 2)

/-- Definitional unfolding of `brierObjective`. -/
lemma brierObjective_def [Fintype 𝒱] {L m : ℕ} (P : Θ → Kernel 𝓧 𝒱) (θ : Θ)
    (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) :
    brierObjective P θ tildeX x = (1 / (m : ℝ)) * ∑ i : Fin m, ∑ t : Fin L,
      (2 * tokenProb (P θ) (tildeX t i) (x t) -
        ∑ v : 𝒱, tokenProb (P θ) (tildeX t i) v ^ 2) := by rfl

end MeasureVocabulary

section ProperScoreIdentities

variable [Fintype 𝒱]

private lemma mul_rpow_sub_one {x α : ℝ} (hx : 0 ≤ x) (hα : 1 < α) :
    x * x ^ (α - 1) = x ^ α := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · rw [show x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) by rw [Real.rpow_one],
      ← Real.rpow_add hpos, add_sub_cancel]

private lemma powerScore_gap_term_pos {α a b : ℝ} (hα : 1 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : a ≠ b) :
    0 < a ^ α + (α - 1) * b ^ α - α * a * b ^ (α - 1) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_pos : 0 < b := lt_of_le_of_ne hb hne
    rw [Real.zero_rpow hα0.ne', mul_zero, zero_mul, zero_add, sub_zero]
    exact mul_pos hα1 (Real.rpow_pos_of_pos hb_pos α)
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [Real.zero_rpow hα0.ne', Real.zero_rpow hα1.ne', mul_zero, mul_zero, add_zero, sub_zero]
    exact Real.rpow_pos_of_pos ha_pos α
  set t : ℝ := a / b
  have ht : 0 < t := div_pos ha_pos hb_pos
  have ht_ne : t ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hb_pos.ne').mp h)
  have h1 : (α - 1) * Real.log t ≤ t ^ (α - 1) - 1 := by
    have hle := Real.add_one_le_exp (Real.log (t ^ (α - 1)))
    rw [Real.exp_log (Real.rpow_pos_of_pos ht _), Real.log_rpow ht] at hle
    linarith
  have hlog_ne : Real.log t⁻¹ ≠ 0 := by
    intro hzero
    have hexp := congrArg Real.exp hzero
    rw [Real.exp_log (inv_pos.mpr ht), Real.exp_zero] at hexp
    exact ht_ne (inv_eq_one.mp hexp)
  have h2 : -Real.log t < t⁻¹ - 1 := by
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (inv_pos.mpr ht), Real.log_inv] at hlt
    linarith
  have h3 : 0 < (t ^ (α - 1) - 1) + (α - 1) * (t⁻¹ - 1) := by
    have h2' : -((α - 1) * Real.log t) < (α - 1) * (t⁻¹ - 1) := by
      simpa [mul_neg] using mul_lt_mul_of_pos_left h2 hα1
    linarith
  have h4 : 0 < t ^ α + (α - 1) - α * t := by
    have hEq : t * ((t ^ (α - 1) - 1) + (α - 1) * (t⁻¹ - 1)) = t ^ α + (α - 1) - α * t := by
      have ht1 : t * t ^ (α - 1) = t ^ α := mul_rpow_sub_one ht.le hα
      have ht2 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      calc
        t * ((t ^ (α - 1) - 1) + (α - 1) * (t⁻¹ - 1))
          = t * t ^ (α - 1) - t + (α - 1) * (t * t⁻¹ - t) := by ring
        _ = t ^ α - t + (α - 1) * (1 - t) := by rw [ht1, ht2]
        _ = t ^ α + (α - 1) - α * t := by ring
    rw [← hEq]
    exact mul_pos ht h3
  have hbα : 0 < b ^ α := Real.rpow_pos_of_pos hb_pos α
  have h5 : b ^ α * (t ^ α + (α - 1) - α * t) =
      a ^ α + (α - 1) * b ^ α - α * a * b ^ (α - 1) := by
    have hba1 : b ^ α * t ^ α = a ^ α := by
      rw [show t = a / b from rfl, Real.div_rpow ha_pos.le hb_pos.le, mul_comm,
        div_mul_cancel₀ _ hbα.ne']
    have hba2 : b ^ α * t = a * b ^ (α - 1) := by
      have hbb : b * b ^ (α - 1) = b ^ α := mul_rpow_sub_one hb_pos.le hα
      rw [show t = a / b from rfl, ← hbb]
      calc
        b * b ^ (α - 1) * (a / b) = (a / b * b) * b ^ (α - 1) := by ring
        _ = a * b ^ (α - 1) := by rw [div_mul_cancel₀ _ hb_pos.ne']
    calc
      b ^ α * (t ^ α + (α - 1) - α * t)
        = b ^ α * t ^ α + (α - 1) * b ^ α - α * (b ^ α * t) := by ring
      _ = a ^ α + (α - 1) * b ^ α - α * (a * b ^ (α - 1)) := by rw [hba1, hba2]
      _ = a ^ α + (α - 1) * b ^ α - α * a * b ^ (α - 1) := by ring
  rw [← h5]
  exact mul_pos hbα h4

private lemma powerScore_gap_term_nonneg {α a b : ℝ} (hα : 1 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a ^ α + (α - 1) * b ^ α - α * a * b ^ (α - 1) := by
  by_cases h : a = b
  · subst h
    have hmul : a * a ^ (α - 1) = a ^ α := mul_rpow_sub_one ha hα
    rw [mul_assoc, hmul, show a ^ α + (α - 1) * a ^ α - α * a ^ α = 0 by ring]
  · exact (powerScore_gap_term_pos hα ha hb h).le

private lemma expectedScore_powerScore_gap {α : ℝ} (hα : 1 < α) {p q : 𝒱 → ℝ}
    (hq : IsProbDist q) :
    expectedScore (powerScore α) q q - expectedScore (powerScore α) p q =
      ∑ v : 𝒱, (q v ^ α + (α - 1) * p v ^ α - α * q v * p v ^ (α - 1)) := by
  have hq0 : ∀ v, 0 ≤ q v := hq.1
  have hq1 : ∑ v : 𝒱, q v = 1 := hq.2
  have heval (r : 𝒱 → ℝ) :
      expectedScore (powerScore α) r q =
        ∑ v : 𝒱, (α * q v * r v ^ (α - 1) - (α - 1) * r v ^ α) := by
    rw [expectedScore_def]
    simp_rw [powerScore_def, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [heval q, heval p, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hqq : q v * q v ^ (α - 1) = q v ^ α := mul_rpow_sub_one (hq0 v) hα
  calc
    α * q v * q v ^ (α - 1) - (α - 1) * q v ^ α -
        (α * q v * p v ^ (α - 1) - (α - 1) * p v ^ α)
      = α * (q v * q v ^ (α - 1)) - (α - 1) * q v ^ α -
          (α * q v * p v ^ (α - 1) - (α - 1) * p v ^ α) := by ring
    _ = α * q v ^ α - (α - 1) * q v ^ α -
          (α * q v * p v ^ (α - 1) - (α - 1) * p v ^ α) := by rw [hqq]
    _ = q v ^ α + (α - 1) * p v ^ α - α * q v * p v ^ (α - 1) := by ring

/-- Pointwise identity `2 * p y - ∑ j, p j ^ 2 = powerScore 2 p y`. -/
theorem two_mul_sub_sum_sq_eq_powerScore_two (p : 𝒱 → ℝ) (y : 𝒱) :
    2 * p y - ∑ j : 𝒱, p j ^ 2 = powerScore 2 p y := by
  rw [powerScore_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul]
  simp_rw [Real.rpow_two]

/-- Exact equivalence between `brierObjective` and the $\alpha = 2$ power-score objective. -/
theorem brierObjective_eq_powerScore_two [MeasurableSpace 𝓧] [MeasurableSpace 𝒱]
    {L m : ℕ} (P : Θ → Kernel 𝓧 𝒱) (θ : Θ) (tildeX : Fin L → Fin m → 𝓧) (x : Fin L → 𝒱) :
    brierObjective P θ tildeX x = scoreObjective (powerScore 2) P θ tildeX x := by
  rw [brierObjective_def, scoreObjective_eq_sum, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact two_mul_sub_sum_sq_eq_powerScore_two (tokenProb (P θ) (tildeX t i)) (x t)

/-- Expected $\alpha$-power reward equals negated expected $\alpha$-power loss. -/
lemma expectedScore_powerScore_eq_neg_expectedScore_powerLoss (α : ℝ) (p q : 𝒱 → ℝ) :
    expectedScore (powerScore α) p q =
      -expectedScore (powerLoss α) p q := by
  simp only [expectedScore_def, powerLoss_eq_neg_powerScore, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

/-- Single-step identity connecting expected `powerScore 2` to squared Euclidean distance. -/
theorem expectedScore_powerScore_two_eq_sub_sqDist {q : 𝒱 → ℝ} (hq : ∑ v : 𝒱, q v = 1)
    (p : 𝒱 → ℝ) : expectedScore (powerScore 2) p q =
      ∑ v : 𝒱, q v ^ 2 - ∑ v : 𝒱, (p v - q v) ^ 2 := by
  rw [expectedScore_def]
  simp_rw [← two_mul_sub_sum_sq_eq_powerScore_two, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Cumulative sequence identity (Appendix S1.1, lines 1330–1331): expected `powerScore 2`
equals `∑ t, ∑ v, q t v ^ 2 - ∑ t, ∑ v, (p t v - q t v) ^ 2`. -/
theorem expected_powerScore_two_eq_sub_sqDist {L : ℕ} {q : Fin L → 𝒱 → ℝ}
    (hq : ∀ t, ∑ v : 𝒱, q t v = 1) (p : Fin L → 𝒱 → ℝ) :
    ∑ t : Fin L, expectedScore (powerScore 2) (p t) (q t) =
      (∑ t : Fin L, ∑ v : 𝒱, q t v ^ 2) - ∑ t : Fin L, ∑ v : 𝒱, (p t v - q t v) ^ 2 := by
  simp_rw [expectedScore_powerScore_two_eq_sub_sqDist (hq _), Finset.sum_sub_distrib]

/-- Maximizing cumulative expected Brier score equals minimizing cumulative squared Euclidean
distance (Appendix S1.1, lines 1330–1331). -/
theorem sum_expectedScore_powerScore_two_le_iff_sqDist {L : ℕ} {q : Fin L → 𝒱 → ℝ}
    (hq : ∀ t, ∑ v : 𝒱, q t v = 1) (p₁ p₂ : Fin L → 𝒱 → ℝ) :
    ∑ t : Fin L, expectedScore (powerScore 2) (p₁ t) (q t) ≤
        ∑ t : Fin L, expectedScore (powerScore 2) (p₂ t) (q t) ↔
      ∑ t : Fin L, ∑ v : 𝒱, (p₂ t v - q t v) ^ 2 ≤
        ∑ t : Fin L, ∑ v : 𝒱, (p₁ t v - q t v) ^ 2 := by
  rw [expected_powerScore_two_eq_sub_sqDist hq p₁, expected_powerScore_two_eq_sub_sqDist hq p₂]
  constructor <;> intro h <;> linarith

/-- Propriety of `powerScore α` for `α > 1`. -/
theorem expectedScore_powerScore_le_self {α : ℝ} (hα : 1 < α) {p q : 𝒱 → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    expectedScore (powerScore α) p q ≤
      expectedScore (powerScore α) q q := by
  have hgap := expectedScore_powerScore_gap hα hq (p := p)
  have hnonneg : 0 ≤ ∑ v : 𝒱, (q v ^ α + (α - 1) * p v ^ α - α * q v * p v ^ (α - 1)) :=
    Finset.sum_nonneg fun v _ ↦ powerScore_gap_term_nonneg hα (hq.1 v) (hp.1 v)
  linarith

/-- Strict propriety of `powerScore α` for `α > 1`
(Appendix S1.1, lines 1327–1330). -/
theorem expectedScore_powerScore_eq_self_iff {α : ℝ} (hα : 1 < α) {p q : 𝒱 → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    expectedScore (powerScore α) p q =
        expectedScore (powerScore α) q q ↔ p = q := by
  constructor
  · intro heq
    have hsum0 : ∑ v : 𝒱, (q v ^ α + (α - 1) * p v ^ α - α * q v * p v ^ (α - 1)) = 0 := by
      linarith [expectedScore_powerScore_gap hα hq (p := p)]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ ↦ powerScore_gap_term_nonneg hα (hq.1 v) (hp.1 v))).mp hsum0
    ext v
    by_contra hne
    have hpos := powerScore_gap_term_pos hα (hq.1 v) (hp.1 v) (Ne.symm hne)
    linarith [hzero v (Finset.mem_univ v)]
  · intro h; subst h; rfl

/-- Unique maximizer recovery for Selten's $\alpha$-power score ($\alpha > 1$). -/
theorem powerScore_unique_maximizer {α : ℝ} (hα : 1 < α) {p q : 𝒱 → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    (∀ p', IsProbDist p' →
        expectedScore (powerScore α) p' q ≤
          expectedScore (powerScore α) p q) ↔ p = q := by
  refine ⟨fun hmax ↦ ?_, fun h p' hp' ↦ ?_⟩
  · exact (expectedScore_powerScore_eq_self_iff hα hp hq).mp
      (le_antisymm (expectedScore_powerScore_le_self hα hp hq) (hmax q hq))
  · subst h; exact expectedScore_powerScore_le_self hα hp' hq

/-- Kernel-level unique maximizer recovery under `powerScore α` ($\alpha > 1$). -/
theorem kernel_eq_of_powerScore_maximizer [MeasurableSpace 𝓧] [MeasurableSpace 𝒱]
    [MeasurableSingletonClass 𝒱] {α : ℝ} (hα : 1 < α) (P : Θ → Kernel 𝓧 𝒱)
    (Pstar : Kernel 𝓧 𝒱) [∀ θ, IsMarkovKernel (P θ)] [IsMarkovKernel Pstar]
    (θ : Θ) (x : 𝓧)
    (hmax : ∀ p', IsProbDist p' →
      expectedScore (powerScore α) p' (tokenProb Pstar x) ≤
        expectedScore (powerScore α) (tokenProb (P θ) x)
          (tokenProb Pstar x)) : P θ x = Pstar x :=
  (kernel_apply_eq_iff_tokenProb_eq (P θ) Pstar x).mpr
    ((powerScore_unique_maximizer hα (isProbDist_tokenProb (P θ) x)
      (isProbDist_tokenProb Pstar x)).mp hmax)

end ProperScoreIdentities

end TrainingObjectivesAndScoringRules

section AlgorithmsOneAndTwo

variable {𝓧 𝒱 Θ : Type*}

section AlgPretrain

section AlgPretrainScore

variable [Fintype 𝒱] [MeasurableSpace 𝓧] [MeasurableSpace 𝒱]

/-- General scoring-rule empirical pretraining objective extending Algorithm 1
(`alg: pretrain`, lines 607–624) to a scoring rule `S` (Appendix S1.1, lines 1346–1349). -/
noncomputable def algPretrainScore {n m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ) (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧) (θ : Θ) : ℝ :=
  ∑ i : Fin n, ∑ t : Fin (D i).length, ∑ j : Fin m,
    expectedScore S (tokenProb (P θ) (tildeX i t j)) (onehot (D i)[t])

/-- Definitional unfolding of `algPretrainScore`. -/
lemma algPretrainScore_def {n m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ) (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧) (θ : Θ) :
    algPretrainScore S P D tildeX θ = ∑ i : Fin n, ∑ t : Fin (D i).length, ∑ j : Fin m,
      expectedScore S (tokenProb (P θ) (tildeX i t j)) (onehot (D i)[t]) := by rfl

/-- Simplified sum representation of `algPretrainScore`. -/
theorem algPretrainScore_eq_sum {n m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ) (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧) (θ : Θ) :
    algPretrainScore S P D tildeX θ = ∑ i : Fin n, ∑ t : Fin (D i).length, ∑ j : Fin m,
      S (tokenProb (P θ) (tildeX i t j)) (D i)[t] := by
  simp only [algPretrainScore_def, expectedScore_onehot_right]

/-- Bridge between `algPretrainScore` on `D i = List.ofFn (X i)` and `scoreObjective`. -/
theorem algPretrainScore_ofFn {n L m : ℕ} (hm : m ≠ 0) (S : (𝒱 → ℝ) → 𝒱 → ℝ)
    (P : Θ → Kernel 𝓧 𝒱) (X : Fin n → Fin L → 𝒱)
    (tildeX : Fin n → Fin L → Fin m → 𝓧) (θ : Θ) :
    algPretrainScore S P (fun i ↦ List.ofFn (X i))
        (fun i t j ↦ tildeX i (Fin.cast (List.length_ofFn (f := X i)) t) j) θ =
      ∑ i : Fin n, (m : ℝ) * scoreObjective S P θ (tildeX i) (X i) := by
  rw [algPretrainScore_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scoreObjective_eq_sum, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hm), one_mul]
  let e : Fin (List.ofFn (X i)).length ≃ Fin L := finCongr (List.length_ofFn (f := X i))
  refine Fintype.sum_equiv e _ _ fun t ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [e, List.getElem_ofFn]; rfl

/-- Global maximizer predicate for the scoring-rule empirical pretraining objective
(`alg: pretrain`, line 622; Appendix S1.1, line 1349). -/
def IsAlgPretrainMaximizer {n m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ) (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧)
    (θstar : Θ) : Prop :=
  ∀ θ : Θ, algPretrainScore S P D tildeX θ ≤ algPretrainScore S P D tildeX θstar

/-- Definitional unfolding of `IsAlgPretrainMaximizer`. -/
lemma isAlgPretrainMaximizer_def {n m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ) (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧)
    (θstar : Θ) : IsAlgPretrainMaximizer S P D tildeX θstar =
      (∀ θ : Θ, algPretrainScore S P D tildeX θ ≤ algPretrainScore S P D tildeX θstar) := by rfl

/-- Characterization of `IsAlgPretrainMaximizer`. -/
@[simp, grind =]
lemma isAlgPretrainMaximizer_iff {n m : ℕ} (S : (𝒱 → ℝ) → 𝒱 → ℝ) (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧)
    (θstar : Θ) : IsAlgPretrainMaximizer S P D tildeX θstar ↔
      ∀ θ : Θ, algPretrainScore S P D tildeX θ ≤ algPretrainScore S P D tildeX θstar := by rfl

end AlgPretrainScore

section AlgPretrainLog

variable [MeasurableSpace 𝓧] [MeasurableSpace 𝒱]

/-- Empirical log-likelihood pretraining objective from Algorithm 1 (`alg: pretrain`,
lines 607–624). -/
noncomputable def algPretrainLog {n m : ℕ} (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧) (θ : Θ) : ℝ :=
  ∑ i : Fin n, ∑ t : Fin (D i).length, ∑ j : Fin m,
    Real.log (tokenProb (P θ) (tildeX i t j) (D i)[t])

/-- Definitional unfolding of `algPretrainLog`. -/
lemma algPretrainLog_def {n m : ℕ} (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧) (θ : Θ) :
    algPretrainLog P D tildeX θ = ∑ i : Fin n, ∑ t : Fin (D i).length, ∑ j : Fin m,
      Real.log (tokenProb (P θ) (tildeX i t j) (D i)[t]) := by rfl

/-- Identification of Algorithm 1's log-likelihood objective `algPretrainLog` with
`algPretrainScore` for `-realLogLoss`. -/
theorem algPretrainLog_eq_algPretrainScore [Fintype 𝒱] {n m : ℕ} (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧) (θ : Θ) :
    algPretrainLog P D tildeX θ =
      algPretrainScore (fun p v ↦ -realLogLoss p v) P D tildeX θ := by
  rw [algPretrainLog_def, algPretrainScore_eq_sum]
  simp only [realLogLoss_def, neg_neg]

/-- Bridge between `algPretrainLog` on `D i = List.ofFn (X i)` and `logObjective`. -/
theorem algPretrainLog_ofFn {n L m : ℕ} (hm : m ≠ 0) (P : Θ → Kernel 𝓧 𝒱)
    (X : Fin n → Fin L → 𝒱) (tildeX : Fin n → Fin L → Fin m → 𝓧) (θ : Θ) :
    algPretrainLog P (fun i ↦ List.ofFn (X i))
        (fun i t j ↦ tildeX i (Fin.cast (List.length_ofFn (f := X i)) t) j) θ =
      ∑ i : Fin n, (m : ℝ) * logObjective P θ (tildeX i) (X i) := by
  rw [algPretrainLog_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [logObjective_def, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hm), one_mul,
    Finset.sum_comm]
  let e : Fin (List.ofFn (X i)).length ≃ Fin L := finCongr (List.length_ofFn (f := X i))
  refine Finset.sum_congr rfl fun j _ ↦ Fintype.sum_equiv e _ _ fun t ↦ ?_
  simp [e, List.getElem_ofFn]; rfl

/-- Global maximizer predicate for Algorithm 1 (`alg: pretrain`, line 622). -/
def IsAlgPretrainLogMaximizer {n m : ℕ} (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧)
    (θstar : Θ) : Prop :=
  ∀ θ : Θ, algPretrainLog P D tildeX θ ≤ algPretrainLog P D tildeX θstar

/-- Definitional unfolding of `IsAlgPretrainLogMaximizer`. -/
lemma isAlgPretrainLogMaximizer_def {n m : ℕ} (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧)
    (θstar : Θ) : IsAlgPretrainLogMaximizer P D tildeX θstar =
      (∀ θ : Θ, algPretrainLog P D tildeX θ ≤ algPretrainLog P D tildeX θstar) := by rfl

/-- Characterization of `IsAlgPretrainLogMaximizer`. -/
@[simp, grind =]
lemma isAlgPretrainLogMaximizer_iff {n m : ℕ} (P : Θ → Kernel 𝓧 𝒱)
    (D : Fin n → List 𝒱) (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧)
    (θstar : Θ) : IsAlgPretrainLogMaximizer P D tildeX θstar ↔
      ∀ θ : Θ, algPretrainLog P D tildeX θ ≤ algPretrainLog P D tildeX θstar := by rfl

/-- Equivalence between `IsAlgPretrainLogMaximizer` and `IsAlgPretrainMaximizer` for
`-realLogLoss`. -/
theorem isAlgPretrainLogMaximizer_iff_isAlgPretrainMaximizer [Fintype 𝒱] {n m : ℕ}
    (P : Θ → Kernel 𝓧 𝒱) (D : Fin n → List 𝒱)
    (tildeX : ∀ i : Fin n, Fin (D i).length → Fin m → 𝓧) (θstar : Θ) :
    IsAlgPretrainLogMaximizer P D tildeX θstar ↔
      IsAlgPretrainMaximizer (fun p v ↦ -realLogLoss p v) P D tildeX θstar := by
  simp only [isAlgPretrainLogMaximizer_iff, isAlgPretrainMaximizer_iff,
    algPretrainLog_eq_algPretrainScore]

end AlgPretrainLog

end AlgPretrain

/-- State transition appending sampled token `v : 𝒱` and setting the EOS termination flag. -/
noncomputable def appendToken (eos : 𝒱) (seq : List 𝒱) (v : 𝒱) : List 𝒱 × Bool :=
  by classical exact (seq ++ [v], decide (v = eos))

/-- Definitional unfolding of `appendToken`. -/
lemma appendToken_def (eos : 𝒱) (seq : List 𝒱) (v : 𝒱) :
    appendToken eos seq v = by classical exact (seq ++ [v], decide (v = eos)) := by rfl

/-- First component of `appendToken eos seq v` is `seq ++ [v]`. -/
@[simp]
lemma appendToken_fst (eos : 𝒱) (seq : List 𝒱) (v : 𝒱) :
    (appendToken eos seq v).1 = seq ++ [v] := by rw [appendToken_def]

/-- Second component of `appendToken eos seq v` equals `true` iff `v = eos`. -/
@[simp]
lemma appendToken_snd_eq_true (eos : 𝒱) (seq : List 𝒱) (v : 𝒱) :
    (appendToken eos seq v).2 = true ↔ v = eos := by classical rw [appendToken_def]; simp

/-- Measurability of the EOS-stopped state locus `{s : α × Bool | s.2 = true}`. -/
lemma measurableSet_stoppedState {α : Type*} [MeasurableSpace α] :
    MeasurableSet {s : α × Bool | s.2 = true} :=
  (measurableSet_singleton true).preimage measurable_snd

section AlgInference

variable [MeasurableSpace 𝒱] {mList : MeasurableSpace (List 𝒱)}
variable (P : Θ → Kernel (List 𝒱) 𝒱) (T : Kernel (List 𝒱) (List 𝒱)) (θ : Θ) (eos : 𝒱)

/-- One-step perturbed autoregressive decoding kernel on `(List 𝒱 × Bool)` (Algorithm 2,
`alg: inference`, lines 627–643). -/
noncomputable def algInferenceStep : Kernel (List 𝒱 × Bool) (List 𝒱 × Bool) :=
  Kernel.piecewise measurableSet_stoppedState Kernel.id
    ((Kernel.id ×ₖ ((perturbedKernel P T θ).comap Prod.fst measurable_fst)).map
      fun p : (List 𝒱 × Bool) × 𝒱 ↦ appendToken eos p.1.1 p.2)

/-- Definitional unfolding of `algInferenceStep`. -/
lemma algInferenceStep_def : algInferenceStep P T θ eos =
    Kernel.piecewise measurableSet_stoppedState Kernel.id
      ((Kernel.id ×ₖ ((perturbedKernel P T θ).comap Prod.fst measurable_fst)).map
        fun p : (List 𝒱 × Bool) × 𝒱 ↦ appendToken eos p.1.1 p.2) := by rfl

/-- `algInferenceStep` is a Markov kernel whenever `P θ` and `T` are Markov kernels. -/
lemma isMarkovKernel_algInferenceStep
    (happend : Measurable (fun p : (List 𝒱 × Bool) × 𝒱 ↦ appendToken eos p.1.1 p.2))
    [IsMarkovKernel (P θ)] [IsMarkovKernel T] :
    IsMarkovKernel (algInferenceStep P T θ eos) := by
  rw [algInferenceStep_def]
  have hm : IsMarkovKernel ((Kernel.id ×ₖ ((perturbedKernel P T θ).comap Prod.fst
      measurable_fst)).map fun p : (List 𝒱 × Bool) × 𝒱 ↦ appendToken eos p.1.1 p.2) :=
    Kernel.IsMarkovKernel.map _ happend
  infer_instance

/-- Once EOS has been reached (`s.2 = true`), `algInferenceStep` freezes at `Measure.dirac s`. -/
theorem algInferenceStep_eq_dirac_of_stopped {s : List 𝒱 × Bool} (hs : s.2 = true) :
    algInferenceStep P T θ eos s = Measure.dirac s := by
  have hmem : s ∈ ({s : List 𝒱 × Bool | s.2 = true} : Set (List 𝒱 × Bool)) := hs
  rw [algInferenceStep_def, Kernel.piecewise_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
    Kernel.id_apply]

/-- Active decoding step from `(seq, false)` pushes `perturbedKernel P T θ seq` forward. -/
theorem algInferenceStep_false
    (happend : Measurable (fun p : (List 𝒱 × Bool) × 𝒱 ↦ appendToken eos p.1.1 p.2))
    [IsMarkovKernel (P θ)] [IsMarkovKernel T] (seq : List 𝒱) :
    algInferenceStep P T θ eos (seq, false) =
      (perturbedKernel P T θ seq).map (appendToken eos seq) := by
  have hnot : (seq, false) ∉ ({s : List 𝒱 × Bool | s.2 = true} : Set (List 𝒱 × Bool)) := by simp
  rw [algInferenceStep_def, Kernel.piecewise_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    Kernel.map_apply _ happend, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply]; dsimp only
  have hprod : Measurable (Prod.mk (seq, false) : 𝒱 → (List 𝒱 × Bool) × 𝒱) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod, Measure.map_map happend hprod]; rfl

/-- One-step EOS stopping probability from `(seq, false)`. -/
theorem algInferenceStep_false_eos_prob
    (happend : Measurable (fun p : (List 𝒱 × Bool) × 𝒱 ↦ appendToken eos p.1.1 p.2))
    [IsMarkovKernel (P θ)] [IsMarkovKernel T] (seq : List 𝒱) :
    algInferenceStep P T θ eos (seq, false) {u : List 𝒱 × Bool | u.2 = true} =
      perturbedKernel P T θ seq {eos} := by
  have hprod : Measurable (Prod.mk (seq, false) : 𝒱 → (List 𝒱 × Bool) × 𝒱) :=
    measurable_const.prodMk measurable_id
  have hseq : Measurable (appendToken eos seq) := happend.comp hprod
  rw [algInferenceStep_false P T θ eos happend seq,
    Measure.map_apply hseq measurableSet_stoppedState]
  congr 1; ext v; simp

/-- `n`-step rollout kernel for Algorithm 2 (`alg: inference`) via `n`-fold composition. -/
noncomputable def algInferenceKernel (n : ℕ) : Kernel (List 𝒱 × Bool) (List 𝒱 × Bool) :=
  (algInferenceStep P T θ eos) ^ n

/-- Definitional unfolding of `algInferenceKernel`. -/
lemma algInferenceKernel_def (n : ℕ) :
    algInferenceKernel P T θ eos n = (algInferenceStep P T θ eos) ^ n := by rfl

/-- Zero-step rollout equals the identity kernel. -/
lemma algInferenceKernel_zero : algInferenceKernel P T θ eos 0 = Kernel.id := by
  rw [algInferenceKernel_def, pow_zero]; rfl

/-- `(n + 1)`-step rollout factors as `algInferenceStep ∘ₖ algInferenceKernel n`. -/
lemma algInferenceKernel_succ (n : ℕ) : algInferenceKernel P T θ eos (n + 1) =
    algInferenceStep P T θ eos ∘ₖ algInferenceKernel P T θ eos n := by
  rw [algInferenceKernel_def, algInferenceKernel_def, pow_succ']; rfl

/-- Chapman–Kolmogorov composition for `algInferenceKernel`. -/
theorem algInferenceKernel_add (m n : ℕ) : algInferenceKernel P T θ eos (m + n) =
    algInferenceKernel P T θ eos m ∘ₖ algInferenceKernel P T θ eos n := by
  rw [algInferenceKernel_def, algInferenceKernel_def, algInferenceKernel_def, Kernel.pow_add]

/-- `algInferenceKernel` is a Markov kernel at every rollout horizon `n : ℕ`. -/
lemma isMarkovKernel_algInferenceKernel
    (happend : Measurable (fun p : (List 𝒱 × Bool) × 𝒱 ↦ appendToken eos p.1.1 p.2))
    [IsMarkovKernel (P θ)] [IsMarkovKernel T] :
    ∀ n : ℕ, IsMarkovKernel (algInferenceKernel P T θ eos n)
  | 0 => by rw [algInferenceKernel_zero]; infer_instance
  | n + 1 => by
      have ih := isMarkovKernel_algInferenceKernel happend n
      have hstep := isMarkovKernel_algInferenceStep P T θ eos happend
      rw [algInferenceKernel_succ]; infer_instance

/-- EOS-absorption stability: once `s.2 = true`, `algInferenceKernel` fixes `Measure.dirac s`. -/
theorem algInferenceKernel_eq_dirac_of_stopped : ∀ (n : ℕ) {s : List 𝒱 × Bool},
    s.2 = true → algInferenceKernel P T θ eos n s = Measure.dirac s
  | 0, s, _ => by rw [algInferenceKernel_zero, Kernel.id_apply]
  | n + 1, s, hs => by
      rw [algInferenceKernel_succ, Kernel.comp_apply,
        algInferenceKernel_eq_dirac_of_stopped n hs,
        Measure.dirac_bind (algInferenceStep P T θ eos).measurable s,
        algInferenceStep_eq_dirac_of_stopped P T θ eos hs]

/-- Monotonicity of EOS termination probability along rollout horizon `n`. -/
theorem algInferenceKernel_stopped_mono (n : ℕ) (s : List 𝒱 × Bool) :
    algInferenceKernel P T θ eos n s {u : List 𝒱 × Bool | u.2 = true} ≤
      algInferenceKernel P T θ eos (n + 1) s {u : List 𝒱 × Bool | u.2 = true} := by
  rw [algInferenceKernel_succ, Kernel.comp_apply' _ _ _ measurableSet_stoppedState]
  have hle : ∀ u : List 𝒱 × Bool,
      ({u : List 𝒱 × Bool | u.2 = true} : Set (List 𝒱 × Bool)).indicator 1 u ≤
        algInferenceStep P T θ eos u {u : List 𝒱 × Bool | u.2 = true} := by
    intro u; by_cases hu : u.2 = true
    · rw [Set.indicator_of_mem hu, algInferenceStep_eq_dirac_of_stopped P T θ eos hu,
        Measure.dirac_apply' _ measurableSet_stoppedState, Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; exact zero_le
  exact (lintegral_indicator_one measurableSet_stoppedState).symm.trans_le (lintegral_mono hle)

end AlgInference

end AlgorithmsOneAndTwo

end Papers.arxiv_2605_04344
