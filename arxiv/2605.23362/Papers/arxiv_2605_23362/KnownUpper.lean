module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_23362.Defs

import all Papers.arxiv_2605_23362.Defs
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bernstein

/-!
# Oracle Allocation and Known-Variance Upper Bounds for IVWE

Section 3 (`003KnownUpper.tex`) and Appendix A (`901Proof-Known.tex`) of `arXiv:2605.23362v1`
(*Instance-Optimal Estimation with Multiple LLM Judges on a Budget*):

1. **Schedule & IVWE trajectory law**: `scheduleList_length`, `scheduleList_count`,
   `pullCount_of_scheduledAction`, `trajMeasure_ivweAlgorithm`, `runMeasure_ivweAlgorithm`, and
   `histIvweEstimator_sub_eq_filter_sum`.
2. **Explicit $\ell_p$ formulas for $\mathcal{A}_p$ and $\mathcal{B}_p$**:
   `allocObjective_eq_rpow_sum`, `allocObjective_top`, `bernsteinObjective_eq_rpow_sum`,
   `bernsteinObjective_eq_rpow_sum_sup'`, and `bernsteinObjective_top`.
3. **Finite-sample and asymptotic error rates**:
   `measureReal_abs_histIvweEstimator_sub_gt_le`, `ivwe_env_budgetEfficient`,
   `ivwe_bounded_budgetEfficient`, `ivwe_rate_sub_leading_isBigO`, and
   `eventually_ivwe_bounded_budgetEfficient_isBigO`.
4. **Oracle allocation optimality**:
   `oracleAlloc_mem_allocSimplex`, `allocObjective_oracleAlloc`,
   `optimalAllocObj_le_allocObjective`, `eq_zero_of_minCostVar_lt_of_allocObjective_le`,
   `isLeast_allocObjectiveENNReal_allocSimplex`, and `iInf_allocObjectiveENNReal_allocSimplex`.

## Source correspondence

- `003KnownUpper.tex`: Section 3 asymptotic proposition (`ivwe_rate_sub_leading_isBigO`,
  `eventually_ivwe_bounded_budgetEfficient_isBigO`), and sparsity.
- `901Proof-Known.tex`: `\label{prop:upper-bound-allocation}` (`ivwe_bounded_budgetEfficient`) and
  Appendix A.2 proof of Theorem 3.2 (`optimalAllocObj_le_allocObjective`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal NNReal

/-! ### 1. Deterministic schedule combinatorics and fixed-allocation IVWE trajectory law -/

private lemma scheduleList_eq {K J : ℕ} (N : Fin K → Fin J → ℕ) :
    scheduleList N = (List.finRange K).flatMap fun k ↦
      (List.finRange J).flatMap fun j ↦ List.replicate (N k j) (k, j) := rfl

private lemma scheduledAction_eq {K J : ℕ} (N : Fin K → Fin J → ℕ) (s : ℕ) :
    scheduledAction N s = match (scheduleList N)[s]? with
      | some (k, j) => QueryAct.query k j
      | none => QueryAct.abstain := rfl

private lemma histPairSum_eq {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) :
    histPairSum h k j = ∑ i : Fin t, if (h i).1 = QueryAct.query k j then (h i).2 else 0 := rfl

private lemma histPairMean_eq {K J t : ℕ} (h : Hist K J t) (k : Fin K) (j : Fin J) :
    histPairMean h k j =
      if pullCount h k j = 0 then 0 else histPairSum h k j / (pullCount h k j : ℝ) := rfl

private lemma histIvweEstimator_eq {K J t : ℕ} (σ_proxy : Fin K → Fin J → ℝ) (h : Hist K J t) :
    histIvweEstimator σ_proxy h = ivweCombine (pullCount h) σ_proxy (histPairMean h) := rfl

private lemma bernsteinTerm_eq {K J : ℕ} (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ)
    (ω : Fin K → Fin J → ℝ) (k : Fin K) :
    bernsteinTerm σ c ω k = by
      classical
      let S : Finset (Fin J) := Finset.univ.filter fun j : Fin J ↦ 0 < ω k j
      exact if h : S.Nonempty then S.sup' h (fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k)⁻¹)
        else 0 := rfl

private lemma sum_fin_eq_map_sum {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ i : Fin n, f i = ((List.finRange n).map f).sum := by rw [Fin.sum_univ_def]

/-- Total length of `scheduleList N` equals `∑ k, ∑ j, N k j`. -/
theorem scheduleList_length {K J : ℕ} (N : Fin K → Fin J → ℕ) :
    (scheduleList N).length = ∑ k : Fin K, ∑ j : Fin J, N k j := by
  rw [scheduleList_eq]
  simp only [List.length_flatMap, List.length_replicate, sum_fin_eq_map_sum]

/-- Multiplicity of `(k, j)` in `scheduleList N` equals `N k j`. -/
theorem scheduleList_count {K J : ℕ} (N : Fin K → Fin J → ℕ) (k : Fin K) (j : Fin J) :
    (scheduleList N).count (k, j) = N k j := by
  classical
  rw [scheduleList_eq]
  simp only [List.count_flatMap, Function.comp_apply, List.count_replicate, ← sum_fin_eq_map_sum]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k' _ hk'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma list_count_eq_card_fin {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    l.count a = (Finset.univ.filter fun i : Fin l.length ↦ l[i] = a).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.count_cons, ih]
      simp only [Finset.card_filter]
      change (∑ i : Fin xs.length, if xs[i.1] = a then 1 else 0) +
          (if (x == a) = true then 1 else 0) =
        ∑ i : Fin (xs.length + 1), if (x :: xs)[i.1] = a then 1 else 0
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        beq_iff_eq]
      by_cases hx : x = a <;> simp [hx, add_comm]

lemma scheduledAction_eq_query_iff {K J : ℕ} {N : Fin K → Fin J → ℕ} {s : ℕ}
    {k : Fin K} {j : Fin J} :
    scheduledAction N s = QueryAct.query k j ↔ (scheduleList N)[s]? = some (k, j) := by
  rw [scheduledAction_eq]
  cases (scheduleList N)[s]? with
  | none => simp
  | some p => rcases p with ⟨k', j'⟩; simp [Prod.ext_iff]

lemma card_filter_scheduledAction_eq_query {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) (k : Fin K) (j : Fin J) :
    (Finset.univ.filter fun t : Fin T ↦ scheduledAction N t.1 = QueryAct.query k j).card =
      N k j := by
  classical
  have hlen : (scheduleList N).length ≤ T := by rwa [scheduleList_length]
  rw [← scheduleList_count N k j, list_count_eq_card_fin]
  refine Finset.card_bij (fun (t : Fin T) ht ↦ ⟨t.1, ?_⟩) (fun t ht ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, scheduledAction_eq_query_iff,
      List.getElem?_eq_some_iff] at ht; exact ht.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, scheduledAction_eq_query_iff,
      List.getElem?_eq_some_iff] at ht ⊢; exact ht.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hlen⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, scheduledAction_eq_query_iff,
      List.getElem?_eq_some_iff]; exact ⟨i.2, hi⟩

/-- Any history `h` following `scheduledAction N` over `T ≥ ∑ k, ∑ j, N k j` rounds makes `N k j`
pulls of pair `(k, j)`. -/
theorem pullCount_of_scheduledAction {K J T : ℕ} {N : Fin K → Fin J → ℕ} {h : Hist K J T}
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T)
    (hh : ∀ t : Fin T, (h t).1 = scheduledAction N t.1) (k : Fin K) (j : Fin J) :
    pullCount h k j = N k j := by
  rw [pullCount_def, show (Finset.univ.filter fun t : Fin T ↦ (h t).1 = QueryAct.query k j) =
      Finset.univ.filter fun t : Fin T ↦ scheduledAction N t.1 = QueryAct.query k j by
    ext t; simp [hh t], card_filter_scheduledAction_eq_query hT]

/-- Any history `h` following `scheduledAction N` over `T ≥ ∑ k, ∑ j, N k j` rounds incurs total
cost `∑ j, c j * ∑ k, N k j`. -/
theorem totalCost_of_scheduledAction {K J T : ℕ} {N : Fin K → Fin J → ℕ} {c : Fin J → ℝ}
    {h : Hist K J T} (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T)
    (hh : ∀ t : Fin T, (h t).1 = scheduledAction N t.1) :
    totalCost c h = ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ) := by
  simp [totalCost_def, pullCount_of_scheduledAction hT hh]

private lemma stepKernel_ivweAlgorithm {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] (t : Fin T) :
    stepKernel (ivweAlgorithm N σ_proxy T) ν t =
      Kernel.const (Hist K J t)
        ((obsKernel ν (scheduledAction N t.1)).map (Prod.mk (scheduledAction N t.1))) := by
  ext h s hs; rw [stepKernel_apply, Kernel.const_apply]
  change (Measure.dirac (scheduledAction N t.1) ⊗ₘ obsKernel ν) s = _
  have hmk : Measurable (Prod.mk (scheduledAction N t.1) : ℝ → QueryAct K J × ℝ) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_compProd_apply hs, Measure.map_apply hmk hs]

private lemma pi_snoc_map {t : ℕ} (μ : Fin (t + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi fun i : Fin t ↦ μ i.castSucc).prod (μ (Fin.last t))).map
        (fun p : (Fin t → ℝ) × ℝ ↦ @Fin.snoc t (fun _ ↦ ℝ) p.1 p.2) = Measure.pi μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ ℝ) (Fin.last t)
  have hmp : MeasurePreserving e.symm
      ((μ (Fin.last t)).prod (Measure.pi fun i : Fin t ↦ μ ((Fin.last t).succAbove i)))
      (Measure.pi μ) := (measurePreserving_piFinSuccAbove μ (Fin.last t)).symm
  have hsucc : (fun i : Fin t ↦ μ ((Fin.last t).succAbove i)) = fun i ↦ μ i.castSucc := by
    ext i; rw [Fin.succAbove_last]
  rw [hsucc] at hmp
  have hfun : (fun p : (Fin t → ℝ) × ℝ ↦ @Fin.snoc t (fun _ ↦ ℝ) p.1 p.2) =
      e.symm ∘ Prod.swap := by
    ext ⟨xs, xlast⟩ i; refine congr_fun (e.injective (Prod.ext ?_ ?_)) i
    · simp [e, MeasurableEquiv.piFinSuccAbove]
    · ext j; simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [hfun, ← Measure.map_map e.symm.measurable measurable_swap, Measure.prod_swap, hmp.map_eq]

/-- Prefix trajectory law of `ivweAlgorithm N σ_proxy T` at step `t ≤ T` as a pushforward of the
product observation measure. -/
theorem trajPrefixMeasure_ivweAlgorithm {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] (t : ℕ) (ht : t ≤ T) :
    trajPrefixMeasure (ivweAlgorithm N σ_proxy T) ν t ht =
      (Measure.pi fun i : Fin t ↦ obsKernel ν (scheduledAction N i.1)).map
        (fun x i ↦ (scheduledAction N i.1, x i)) := by
  induction t with
  | zero =>
      rw [trajPrefixMeasure_zero, show (fun (x : Fin 0 → ℝ) (i : Fin 0) ↦
          (scheduledAction N i.1, x i)) = fun _ ↦ Fin.elim0 by funext _ i; exact Fin.elim0 i,
        Measure.map_const, measure_univ, one_smul]
  | succ t ih =>
      let a : ℕ → QueryAct K J := scheduledAction N
      let μ : Fin (t + 1) → Measure ℝ := fun i ↦ obsKernel ν (a i.1)
      let emb : (Fin t → ℝ) → Hist K J t := fun x i ↦ (a i.1, x i)
      let emb' : (Fin (t + 1) → ℝ) → Hist K J (t + 1) := fun x i ↦ (a i.1, x i)
      have hemb : Measurable emb :=
        measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
      have hemb' : Measurable emb' :=
        measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
      have hmk : Measurable (Prod.mk (a t) : ℝ → QueryAct K J × ℝ) :=
        measurable_const.prodMk measurable_id
      have hsnoc : Measurable (fun p : (Fin t → ℝ) × ℝ ↦ @Fin.snoc t (fun _ ↦ ℝ) p.1 p.2) :=
        measurable_pi_iff.mpr fun i ↦ Fin.lastCases
          (by simp only [Fin.snoc_last]; exact measurable_snd)
          (fun j ↦ by
            simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst)
          i
      rw [trajPrefixMeasure_succ, stepKernel_ivweAlgorithm, Measure.compProd_const,
        ih (Nat.le_of_succ_le ht)]
      change (((Measure.pi fun i : Fin t ↦ μ i.castSucc).map emb).prod
          ((μ (Fin.last t)).map (Prod.mk (a t)))).map snocHist = (Measure.pi μ).map emb'
      rw [Measure.map_prod_map _ _ hemb hmk, Measure.map_map measurable_snocHist (hemb.prodMap hmk)]
      have hcomp : snocHist ∘ Prod.map emb (Prod.mk (a t)) =
          emb' ∘ (fun p : (Fin t → ℝ) × ℝ ↦ @Fin.snoc t (fun _ ↦ ℝ) p.1 p.2) := by
        funext ⟨xs, xlast⟩ i
        exact Fin.lastCases (by simp [snocHist_apply, Fin.snoc_last, emb', a])
          (fun j ↦ by simp [snocHist_apply, Fin.snoc_castSucc, emb, emb', a]) i
      rw [hcomp, ← Measure.map_map hemb' hsnoc, pi_snoc_map]

/-- Full `T`-round trajectory measure of `ivweAlgorithm N σ_proxy T` as a pushforward of the
product measure `Measure.pi (fun t : Fin T ↦ obsKernel ν (scheduledAction N t.1))`. -/
theorem trajMeasure_ivweAlgorithm {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] :
    trajMeasure (ivweAlgorithm N σ_proxy T) ν =
      (Measure.pi fun t : Fin T ↦ obsKernel ν (scheduledAction N t.1)).map
        (fun x t ↦ (scheduledAction N t.1, x t)) := by
  rw [trajMeasure_def]; exact trajPrefixMeasure_ivweAlgorithm N σ_proxy ν T le_rfl

/-- Joint `(history, estimate)` measure `runMeasure` of `ivweAlgorithm N σ_proxy T` as a
pushforward of the `T`-fold product observation measure. -/
theorem runMeasure_ivweAlgorithm {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] :
    runMeasure (ivweAlgorithm N σ_proxy T) ν =
      (Measure.pi fun t : Fin T ↦ obsKernel ν (scheduledAction N t.1)).map
        (fun x ↦
          let h : Hist K J T := fun t ↦ (scheduledAction N t.1, x t)
          (h, histIvweEstimator σ_proxy h)) := by
  have hemb : Measurable (fun (x : Fin T → ℝ) (t : Fin T) ↦ (scheduledAction N t.1, x t)) :=
    measurable_pi_iff.mpr fun t ↦ measurable_const.prodMk (measurable_pi_apply t)
  have hest : Measurable (fun h : Hist K J T ↦ (h, histIvweEstimator σ_proxy h)) :=
    measurable_id.prodMk (measurable_histIvweEstimator σ_proxy)
  rw [runMeasure_def, trajMeasure_ivweAlgorithm]
  change _ ⊗ₘ Kernel.deterministic (histIvweEstimator σ_proxy)
      (measurable_histIvweEstimator σ_proxy) = _
  rw [Measure.compProd_deterministic, Measure.map_map hest hemb]; rfl

/-- Under `runMeasure (ivweAlgorithm N σ_proxy T) ν` with `∑ k, ∑ j, N k j ≤ T`, the realized
total query cost equals `∑ j, c j * ∑ k, N k j` almost surely. -/
theorem ae_totalCost_ivweAlgorithm {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy : Fin K → Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    [∀ k j, IsProbabilityMeasure (ν k j)] {c : Fin J → ℝ}
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) :
    ∀ᵐ ω ∂(runMeasure (ivweAlgorithm N σ_proxy T) ν),
      totalCost c ω.1 = ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ) := by
  have hf : Measurable (fun x : Fin T → ℝ ↦
      let h : Hist K J T := fun t ↦ (scheduledAction N t.1, x t)
      (h, histIvweEstimator σ_proxy h)) :=
    (measurable_id.prodMk (measurable_histIvweEstimator σ_proxy)).comp
      (measurable_pi_iff.mpr fun t ↦ measurable_const.prodMk (measurable_pi_apply t))
  have hp : MeasurableSet
      {ω : Hist K J T × (Fin K → ℝ) |
        totalCost c ω.1 = ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ)} :=
    measurableSet_eq_fun ((measurable_totalCost c).comp measurable_fst) measurable_const
  rw [runMeasure_ivweAlgorithm, ae_map_iff hf.aemeasurable hp]
  exact Filter.Eventually.of_forall fun _ ↦ totalCost_of_scheduledAction hT (fun _ ↦ rfl)

/-- Mutual independence of coordinate observations `x ↦ x t` under the product schedule law. -/
theorem iIndepFun_scheduledObs {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (ν : Fin K → Fin J → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν k j)] :
    iIndepFun (fun (t : Fin T) (x : Fin T → ℝ) ↦ x t)
      (Measure.pi fun t : Fin T ↦ obsKernel ν (scheduledAction N t.1)) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Step weight `((∑ j', N_{k,j'} / σ_proxy_{k,j'}^2) * σ_proxy_{k,j}^2)⁻¹` assigned by IVWE to
round `t` when `scheduledAction N t.1 = QueryAct.query k j` (and `0` otherwise). -/
noncomputable def ivweStepWeight {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (k : Fin K) (t : Fin T) : ℝ :=
  match scheduledAction N t.1 with
  | QueryAct.query k' j =>
      if k' = k then ((∑ j' : Fin J, (N k j' : ℝ) / (σ_proxy k j') ^ 2) * (σ_proxy k j) ^ 2)⁻¹
      else 0
  | QueryAct.abstain => 0

lemma ivweStepWeight_of_query {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy : Fin K → Fin J → ℝ} {k : Fin K} {j : Fin J} {t : Fin T}
    (ht : scheduledAction N t.1 = QueryAct.query k j) :
    ivweStepWeight N σ_proxy k t =
      ((∑ j' : Fin J, (N k j' : ℝ) / (σ_proxy k j') ^ 2) * (σ_proxy k j) ^ 2)⁻¹ := by
  simp [ivweStepWeight, ht]

lemma ivweStepWeight_of_not_query {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy : Fin K → Fin J → ℝ} {k : Fin K} {t : Fin T}
    (ht : ¬ ∃ j : Fin J, scheduledAction N t.1 = QueryAct.query k j) :
    ivweStepWeight N σ_proxy k t = 0 := by
  unfold ivweStepWeight
  cases h : scheduledAction N t.1 with
  | abstain => rfl
  | query k' j =>
      have hk : k' ≠ k := by rintro rfl; exact ht ⟨j, h⟩
      simp [hk]

lemma ivweStepWeight_nonneg {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (σ_proxy : Fin K → Fin J → ℝ) (k : Fin K) (t : Fin T) :
    0 ≤ ivweStepWeight N σ_proxy k t := by
  unfold ivweStepWeight
  cases scheduledAction N t.1 with
  | abstain => simp
  | query k' j =>
      simp only; split_ifs
      · exact inv_nonneg.mpr (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _))
      · exact le_rfl

private lemma ivwePrecision_pos {K J : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy : Fin K → Fin J → ℝ} {k : Fin K}
    (hσ : ∀ j : Fin J, σ_proxy k j ≠ 0) (hN : ∃ j : Fin J, 0 < N k j) :
    0 < ∑ j : Fin J, (N k j : ℝ) / (σ_proxy k j) ^ 2 := by
  rcases hN with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨j₀, Finset.mem_univ j₀, div_pos (Nat.cast_pos.mpr hj₀) (pow_two_pos_of_ne_zero (hσ j₀))⟩

private lemma sum_filter_exists_scheduledAction_eq_query {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (k : Fin K) (g : Fin T → ℝ) :
    (∑ t ∈ Finset.univ.filter
        (fun t : Fin T ↦ ∃ j : Fin J, scheduledAction N t.1 = QueryAct.query k j), g t) =
      ∑ j : Fin J, ∑ t ∈ Finset.univ.filter
        (fun t : Fin T ↦ scheduledAction N t.1 = QueryAct.query k j), g t := by
  classical
  let S : Fin J → Finset (Fin T) := fun j ↦
    Finset.univ.filter fun t : Fin T ↦ scheduledAction N t.1 = QueryAct.query k j
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin J))) S := fun j₁ _ j₂ _ hj ↦
    Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hj <| by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact (QueryAct.query.inj (ht₁.symm.trans ht₂)).2
  rw [show Finset.univ.filter (fun t : Fin T ↦ ∃ j, scheduledAction N t.1 = QueryAct.query k j) =
      Finset.univ.biUnion S by ext t; simp [S], Finset.sum_biUnion hdisj]

/-- Algebraic decomposition of the IVWE estimation error `ŝ_k - s_k` along a scheduled run into a
weighted sum of centered observations over rounds querying `k`. -/
theorem histIvweEstimator_sub_eq_filter_sum {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy : Fin K → Fin J → ℝ} {k : Fin K}
    (hT : ∑ k' : Fin K, ∑ j' : Fin J, N k' j' ≤ T)
    (hσ : ∀ j : Fin J, σ_proxy k j ≠ 0) (hN : ∃ j : Fin J, 0 < N k j)
    (sk : ℝ) (x : Fin T → ℝ) :
    histIvweEstimator σ_proxy (fun t : Fin T ↦ (scheduledAction N t.1, x t)) k - sk =
      ∑ t ∈ Finset.univ.filter
          (fun t : Fin T ↦ ∃ j : Fin J, scheduledAction N t.1 = QueryAct.query k j),
        ivweStepWeight N σ_proxy k t * (x t - sk) := by
  classical
  let h : Hist K J T := fun t ↦ (scheduledAction N t.1, x t)
  let W : ℝ := ∑ j : Fin J, (N k j : ℝ) / (σ_proxy k j) ^ 2
  have hW_ne : W ≠ 0 := (ivwePrecision_pos hσ hN).ne'
  have hpull : ∀ j : Fin J, pullCount h k j = N k j :=
    fun j ↦ pullCount_of_scheduledAction hT (fun _ ↦ rfl) k j
  let S : Fin J → Finset (Fin T) := fun j ↦
    Finset.univ.filter fun t : Fin T ↦ scheduledAction N t.1 = QueryAct.query k j
  have hmean : ∀ j : Fin J, (N k j : ℝ) * histPairMean h k j = ∑ t ∈ S j, x t := fun j ↦ by
    rw [histPairMean_eq, hpull j, histPairSum_eq]
    have hsum : (∑ i : Fin T, if (h i).1 = QueryAct.query k j then (h i).2 else 0) =
        ∑ t ∈ S j, x t := by simp [h, S, Finset.sum_filter]
    rw [hsum]
    by_cases hj0 : N k j = 0
    · have hempty : S j = ∅ :=
        Finset.card_eq_zero.mp (by rw [card_filter_scheduledAction_eq_query hT k j, hj0])
      simp [hj0, hempty]
    · have hj0' : (N k j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
      simp [hj0, mul_div_cancel₀ _ hj0']
  rw [sum_filter_exists_scheduledAction_eq_query]
  change histIvweEstimator σ_proxy h k - sk = _
  rw [histIvweEstimator_eq, ivweCombine_def]
  simp only [hpull]
  change W⁻¹ * (∑ j : Fin J, (N k j : ℝ) * histPairMean h k j / (σ_proxy k j) ^ 2) - sk = _
  have hsk : sk = W⁻¹ * ∑ j : Fin J, (N k j : ℝ) * sk / (σ_proxy k j) ^ 2 := by
    rw [show (∑ j : Fin J, (N k j : ℝ) * sk / (σ_proxy k j) ^ 2) = W * sk by
      dsimp [W]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      inv_mul_cancel_left₀ hW_ne]
  conv_lhs => rw [hsk]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : (N k j : ℝ) * sk = ∑ _t ∈ S j, sk := by
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_scheduledAction_eq_query hT k j]
  rw [← sub_div, hmean j, hconst, ← Finset.sum_sub_distrib, show
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ scheduledAction N t.1 = QueryAct.query k j),
        ivweStepWeight N σ_proxy k t * (x t - sk)) =
      (W * (σ_proxy k j) ^ 2)⁻¹ * ∑ t ∈ S j, (x t - sk) by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ivweStepWeight_of_query ht], mul_inv]
  ring

/-- Unfiltered form of `histIvweEstimator_sub_eq_filter_sum` over all `t : Fin T`. -/
theorem histIvweEstimator_sub_eq_sum {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy : Fin K → Fin J → ℝ} {k : Fin K}
    (hT : ∑ k' : Fin K, ∑ j' : Fin J, N k' j' ≤ T)
    (hσ : ∀ j : Fin J, σ_proxy k j ≠ 0) (hN : ∃ j : Fin J, 0 < N k j)
    (sk : ℝ) (x : Fin T → ℝ) :
    histIvweEstimator σ_proxy (fun t : Fin T ↦ (scheduledAction N t.1, x t)) k - sk =
      ∑ t : Fin T, ivweStepWeight N σ_proxy k t * (x t - sk) := by
  classical
  rw [histIvweEstimator_sub_eq_filter_sum hT hσ hN sk x]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  rw [ivweStepWeight_of_not_query ht, zero_mul]

/-- Exact sum of per-step weighted variances for query `k` under proxy `σ_proxy` and true standard
deviations `σ`. -/
theorem sum_ivweStepWeight_sq_mul_var {K J T : ℕ} {N : Fin K → Fin J → ℕ}
    {σ_proxy σ : Fin K → Fin J → ℝ} {k : Fin K}
    (hT : ∑ k' : Fin K, ∑ j' : Fin J, N k' j' ≤ T) :
    (∑ t ∈ Finset.univ.filter
        (fun t : Fin T ↦ ∃ j : Fin J, scheduledAction N t.1 = QueryAct.query k j),
      (ivweStepWeight N σ_proxy k t) ^ 2 *
        match scheduledAction N t.1 with
        | QueryAct.query _ j => (σ k j) ^ 2
        | QueryAct.abstain => 0) =
      (∑ j : Fin J, (N k j : ℝ) / (σ_proxy k j) ^ 2)⁻¹ ^ 2 *
        ∑ j : Fin J, (N k j : ℝ) * (σ k j) ^ 2 / (σ_proxy k j) ^ 4 := by
  rw [sum_filter_exists_scheduledAction_eq_query, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine (Finset.sum_congr
    (g := fun _ ↦ (((∑ j' : Fin J, (N k j' : ℝ) / (σ_proxy k j') ^ 2) *
      (σ_proxy k j) ^ 2)⁻¹ ^ 2 * (σ k j) ^ 2)) rfl fun t ht ↦ ?_).trans ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [ivweStepWeight_of_query ht, ht]
  · rw [Finset.sum_const, nsmul_eq_mul, card_filter_scheduledAction_eq_query hT k j,
      mul_inv, mul_pow]
    ring

/-! ### 2. Explicit $\ell_p$ formulas for $\mathcal{A}_p$ and $\mathcal{B}_p$ -/

lemma queryInfo_nonneg {K J : ℕ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {ω : Fin K → Fin J → ℝ} {k : Fin K} (hc : ∀ j, 0 ≤ c j) (hω : ∀ j, 0 ≤ ω k j) :
    0 ≤ queryInfo σ c ω k := by
  rw [queryInfo_def]
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (hω j) (mul_nonneg (hc j) (sq_nonneg _))

lemma queryInfo_pos_iff {K J : ℕ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {ω : Fin K → Fin J → ℝ} {k : Fin K}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (hω : ∀ j, 0 ≤ ω k j) :
    0 < queryInfo σ c ω k ↔ ∃ j : Fin J, 0 < ω k j := by
  rw [queryInfo_def, Finset.sum_pos_iff_of_nonneg
    (fun j _ ↦ div_nonneg (hω j) (mul_nonneg (hc j).le (sq_nonneg _)))]
  exact ⟨fun ⟨j, _, hj⟩ ↦
      ⟨j, (div_pos_iff_of_pos_right (mul_pos (hc j) (sq_pos_of_pos (hσ k j)))).mp hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ j, div_pos hj (mul_pos (hc j) (sq_pos_of_pos (hσ k j)))⟩⟩

lemma bernsteinTerm_nonneg {K J : ℕ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {ω : Fin K → Fin J → ℝ} {k : Fin K} (hinfo : 0 ≤ queryInfo σ c ω k) :
    0 ≤ bernsteinTerm σ c ω k := by
  classical
  rw [bernsteinTerm_eq]; dsimp only; split_ifs with h
  · obtain ⟨j₀, hj₀⟩ := h
    exact (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) hinfo)).trans
      (Finset.le_sup' (fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k)⁻¹) hj₀)
  · exact le_rfl

/-- Explicit sum formula for `allocObjective p σ c ω` when `1 ≤ p < ∞` (`003KnownUpper.tex:22`,
`901Proof-Known.tex:16`). -/
theorem allocObjective_eq_rpow_sum {K J : ℕ} {p : ℝ≥0∞} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ}
    (hp : 1 ≤ p) (htop : p ≠ ⊤) (hinfo : ∀ k : Fin K, 0 ≤ queryInfo σ c ω k) :
    allocObjective p σ c ω =
      (∑ k : Fin K, (queryInfo σ c ω k) ^ (-p.toReal / 2)) ^ (2 / p.toReal) := by
  have hp_pos : 0 < p.toReal := by
    linarith [show (1 : ℝ) ≤ p.toReal by simpa using ENNReal.toReal_mono htop hp]
  rw [allocObjective_def, PiLp.norm_eq_sum hp_pos, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    show 1 / p.toReal * ((2 : ℕ) : ℝ) = 2 / p.toReal by push_cast; ring]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hinfo k) _), ← Real.rpow_mul (hinfo k)]
  congr 1; ring

private lemma sq_rpow_neg_half {x : ℝ} (hx : 0 ≤ x) : ((x ^ (-(1 / 2 : ℝ))) ^ 2) = x⁻¹ := by
  rcases hx.eq_or_lt with rfl | hpos
  · norm_num
  · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; norm_num [Real.rpow_neg_one]

/-- Explicit `p = ∞` maximum formula for `allocObjective ⊤ σ c ω` (`901Proof-Known.tex:14`). -/
theorem allocObjective_top {K J : ℕ} [NeZero K] {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ} (hinfo : ∀ k : Fin K, 0 ≤ queryInfo σ c ω k) :
    allocObjective ⊤ σ c ω =
      Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ (queryInfo σ c ω k)⁻¹) := by
  rw [allocObjective_def, PiLp.norm_eq_ciSup]
  let g : Fin K → ℝ := fun k ↦ (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ))
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ Real.rpow_nonneg (hinfo k) _
  change (⨆ k : Fin K, ‖g k‖) ^ 2 = _
  rw [← Finset.sup'_univ_eq_ciSup,
    Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ Real.norm_of_nonneg (hg_nn k)]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    rw [hk₀, sq_rpow_neg_half (hinfo k₀)]
    exact Finset.le_sup' (fun k : Fin K ↦ (queryInfo σ c ω k)⁻¹) (Finset.mem_univ k₀)
  · rw [← sq_rpow_neg_half (hinfo k)]
    exact pow_le_pow_left₀ (hg_nn k) (Finset.le_sup' g (Finset.mem_univ k)) 2

/-- Explicit sum formula for `bernsteinObjective p σ c ω` when `1 ≤ p < ∞`. -/
theorem bernsteinObjective_eq_rpow_sum {K J : ℕ} {p : ℝ≥0∞} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ}
    (hp : 1 ≤ p) (htop : p ≠ ⊤) (hinfo : ∀ k : Fin K, 0 ≤ queryInfo σ c ω k) :
    bernsteinObjective p σ c ω =
      (∑ k : Fin K, (bernsteinTerm σ c ω k) ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := by
    linarith [show (1 : ℝ) ≤ p.toReal by simpa using ENNReal.toReal_mono htop hp]
  rw [bernsteinObjective_def, PiLp.norm_eq_sum hp_pos]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Real.norm_of_nonneg (bernsteinTerm_nonneg (hinfo k))]

/-- Explicit `901Proof-Known.tex:18` formula for `bernsteinObjective p σ c ω` on interior
allocations with `∀ k, ∃ j, 0 < ω k j` and `1 ≤ p < ∞`. -/
theorem bernsteinObjective_eq_rpow_sum_sup' {K J : ℕ} {p : ℝ≥0∞} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ}
    (hp : 1 ≤ p) (htop : p ≠ ⊤) (hinfo : ∀ k : Fin K, 0 ≤ queryInfo σ c ω k)
    (hω : ∀ k : Fin K, ∃ j : Fin J, 0 < ω k j) :
    bernsteinObjective p σ c ω =
      (∑ k : Fin K,
        (Finset.univ.filter fun j : Fin J ↦ 0 < ω k j).sup'
          (let ⟨j, hj⟩ := hω k; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
          (fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k) ^ (-p.toReal))) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := by
    linarith [show (1 : ℝ) ≤ p.toReal by simpa using ENNReal.toReal_mono htop hp]
  rw [bernsteinObjective_eq_rpow_sum hp htop hinfo]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  let S : Finset (Fin J) := Finset.univ.filter fun j : Fin J ↦ 0 < ω k j
  have hne : S.Nonempty := let ⟨j, hj⟩ := hω k; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  rw [bernsteinTerm_of_nonempty hne]
  let f : Fin J → ℝ := fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k)⁻¹
  have hpow : ∀ j, (f j) ^ p.toReal = ((σ k j) ^ 2 * queryInfo σ c ω k) ^ (-p.toReal) := fun j ↦ by
    dsimp [f]
    rw [Real.inv_rpow (mul_nonneg (sq_nonneg _) (hinfo k)),
      Real.rpow_neg (mul_nonneg (sq_nonneg _) (hinfo k))]
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun j hj ↦ ?_)
  · obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup' hne f
    rw [hsup, hpow j₀]
    exact Finset.le_sup' (fun j ↦ ((σ k j) ^ 2 * queryInfo σ c ω k) ^ (-p.toReal)) hj₀
  · rw [← hpow j]
    exact Real.rpow_le_rpow (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (hinfo k)))
      (Finset.le_sup' f hj) hp_pos.le

/-- Explicit `p = ∞` maximum formula for `bernsteinObjective ⊤ σ c ω`. -/
theorem bernsteinObjective_top {K J : ℕ} [NeZero K] {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ} (hinfo : ∀ k : Fin K, 0 ≤ queryInfo σ c ω k) :
    bernsteinObjective ⊤ σ c ω =
      Finset.univ.sup' Finset.univ_nonempty (bernsteinTerm σ c ω) := by
  rw [bernsteinObjective_def, PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦
    Real.norm_of_nonneg (bernsteinTerm_nonneg (hinfo k))

/-! ### 3. Bernstein concentration and finite-sample / asymptotic error rates of IVWE -/

private lemma measureReal_sum_ge_quantile_le {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {V b L : ℝ}
    (hV_pos : 0 < V) (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ V)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_nn : 0 ≤ b) (hL : 0 ≤ L) :
    μ.real {ω | √(2 * V * L) + (b / 3) * L ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-L) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let ε : ℝ := √(2 * V * L) + (b / 3) * L
  let u : ℝ := √(2 * L / V)
  let D : ℝ := 1 + (b / 3) * u
  let t : ℝ := u / D
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have ht_nn : 0 ≤ t := div_nonneg hu_nn hD_pos.le
  have htb : t * b < 3 := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]
    dsimp [D]
    linarith
  have hS_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω ≤ (s.card : ℝ) * b := by
    filter_upwards [(Filter.eventually_all_finset s).2 hb] with ω hω
    simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) b hω
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  have h1tb : 1 - t * b / 3 = D⁻¹ := by
    rw [show t = u / D from rfl]; field_simp [hD_pos.ne']; dsimp [D]; ring
  have hden_pos : 0 < 2 * (1 - t * b / 3) := by rw [h1tb]; positivity
  have hvar_exp : (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3)) ≤
      V * t ^ 2 / (2 * (1 - t * b / 3)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg t)) hden_pos.le
  have hu_sq : u ^ 2 = 2 * L / V := Real.sq_sqrt (by positivity)
  have hu_sqrt : u * √(2 * V * L) = 2 * L := by
    dsimp [u]
    rw [← Real.sqrt_mul (by positivity),
      show (2 * L / V) * (2 * V * L) = (2 * L) ^ 2 by field_simp [hV_pos.ne'],
      Real.sqrt_sq (by positivity)]
  have halg : -t * ε + V * t ^ 2 / (2 * (1 - t * b / 3)) = -L := by
    rw [h1tb]
    have hV_term : V * t ^ 2 / (2 * D⁻¹) = L / D := by
      dsimp [t]
      rw [div_pow, show V * (u ^ 2 / D ^ 2) / (2 * D⁻¹) = (V * u ^ 2) / (2 * D) by
        field_simp [hD_pos.ne'], hu_sq]
      field_simp [hV_pos.ne', hD_pos.ne']
    have hε_term : t * ε = (2 * L + (b / 3) * u * L) / D := by
      dsimp [t, ε]
      rw [div_mul_eq_mul_div, mul_add, hu_sqrt]
      congr 1; ring
    rw [hV_term, neg_mul, hε_term]
    field_simp [hD_pos.ne']
    dsimp [D]; ring
  calc μ.real {ω | ε ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ε ht_nn (integrable_exp_mul_of_le t _ ht_nn hS_meas hS_le)
    _ ≤ Real.exp (-t * ε) *
          Real.exp ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_of_ae_le hX hmean hb ht_nn htb
    _ ≤ Real.exp (-t * ε) * Real.exp (V * t ^ 2 / (2 * (1 - t * b / 3))) := by gcongr
    _ = Real.exp (-L) := by rw [← Real.exp_add, halg]

/-- Two-sided Bernstein quantile tail bound for `histIvweEstimator σ_proxy · k - s k` under the
product schedule measure induced by any bounded score environment `IsBoundedScoreEnv R s σ ν` and
positive proxy `σ_proxy`. -/
theorem measureReal_abs_histIvweEstimator_sub_gt_le {K J T : ℕ} {R : ℝ}
    {N : Fin K → Fin J → ℕ} {σ_proxy σ : Fin K → Fin J → ℝ}
    {s : Fin K → ℝ} {ν : Fin K → Fin J → Measure ℝ} {k : Fin K} {V b L : ℝ}
    (hR : 0 ≤ R) (hν : IsBoundedScoreEnv R s σ ν)
    (hT : ∑ k' : Fin K, ∑ j' : Fin J, N k' j' ≤ T)
    (hσ_proxy : ∀ j : Fin J, 0 < σ_proxy k j) (hN : ∃ j : Fin J, 0 < N k j)
    (hV : (∑ j : Fin J, (N k j : ℝ) / (σ_proxy k j) ^ 2)⁻¹ ^ 2 *
        ∑ j : Fin J, (N k j : ℝ) * (σ k j) ^ 2 / (σ_proxy k j) ^ 4 ≤ V)
    (hV_nn : 0 ≤ V)
    (hb : ∀ t ∈ Finset.univ.filter
        (fun t : Fin T ↦ ∃ j : Fin J, scheduledAction N t.1 = QueryAct.query k j),
        ivweStepWeight N σ_proxy k t * R ≤ b)
    (hb_nn : 0 ≤ b) (hL : 0 ≤ L) :
    (Measure.pi fun t : Fin T ↦ obsKernel ν (scheduledAction N t.1)).real
        {x : Fin T → ℝ |
          √(2 * V * L) + (b / 3) * L <
            |histIvweEstimator σ_proxy (fun t : Fin T ↦ (scheduledAction N t.1, x t)) k - s k|} ≤
      2 * Real.exp (-L) := by
  classical
  have : ∀ k' j', IsProbabilityMeasure (ν k' j') := hν.isProbabilityMeasure
  let Q : Measure (Fin T → ℝ) := Measure.pi fun t : Fin T ↦ obsKernel ν (scheduledAction N t.1)
  have : IsProbabilityMeasure Q := inferInstance
  let S : Finset (Fin T) :=
    Finset.univ.filter fun t : Fin T ↦ ∃ j : Fin J, scheduledAction N t.1 = QueryAct.query k j
  let X : Fin T → (Fin T → ℝ) → ℝ := fun t x ↦ ivweStepWeight N σ_proxy k t * (x t - s k)
  let ε : ℝ := √(2 * V * L) + (b / 3) * L
  have hε_nn : 0 ≤ ε :=
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg hb_nn (by norm_num)) hL)
  have hsub_eq : ∀ x : Fin T → ℝ,
      histIvweEstimator σ_proxy (fun t : Fin T ↦ (scheduledAction N t.1, x t)) k - s k =
        ∑ t ∈ S, X t x := fun x ↦
    histIvweEstimator_sub_eq_filter_sum hT (fun j ↦ (hσ_proxy j).ne') hN (s k) x
  simp_rw [hsub_eq]
  have hindep : iIndepFun X Q :=
    (iIndepFun_scheduledObs N ν).comp (fun t y ↦ ivweStepWeight N σ_proxy k t * (y - s k))
      (fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const))
  have hstep : ∀ t ∈ S, Q[X t] = 0 ∧ (∀ᵐ x ∂Q, |X t x| ≤ b) ∧
      ∫ x, (X t x) ^ 2 ∂Q = (ivweStepWeight N σ_proxy k t) ^ 2 *
        match scheduledAction N t.1 with
        | QueryAct.query _ j => (σ k j) ^ 2
        | QueryAct.abstain => 0 := by
    intro t ht
    have htb_step := hb t ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨j, hact⟩
    have : IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure k j
    have hmp : MeasurePreserving (fun x : Fin T → ℝ ↦ x t) Q (ν k j) := by
      simpa [Q, Function.eval, hact] using measurePreserving_eval
        (μ := fun i : Fin T ↦ obsKernel ν (scheduledAction N i.1)) t
    have hae := hν.ae_mem_Icc k j
    have hint : Integrable (fun y : ℝ ↦ y) (ν k j) := by
      refine Integrable.of_bound aestronglyMeasurable_id R ?_
      filter_upwards [hae] with y hy; rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hy.1, hR], hy.2⟩
    have hs_mem : s k ∈ Icc 0 R := by
      rw [← hν.integral_eq k j]
      exact ⟨by simpa using integral_mono_ae (integrable_const 0) hint (hae.mono fun _ hy ↦ hy.1),
        by simpa using integral_mono_ae hint (integrable_const R) (hae.mono fun _ hy ↦ hy.2)⟩
    have hproj : Measurable (fun x : Fin T → ℝ ↦ x t) := measurable_pi_apply t
    have hmean : Q[X t] = 0 := by
      have hm1 : AEStronglyMeasurable (fun y : ℝ ↦ ivweStepWeight N σ_proxy k t * (y - s k))
          (Q.map fun x : Fin T → ℝ ↦ x t) := by fun_prop
      have hi1 := (integral_map hproj.aemeasurable hm1).symm
      rw [hmp.map_eq] at hi1
      rw [hi1, integral_const_mul, integral_sub hint (integrable_const _), hν.integral_eq k j]; simp
    have hw_nn : 0 ≤ ivweStepWeight N σ_proxy k t := ivweStepWeight_nonneg N σ_proxy k t
    have hb_ae : ∀ᵐ x ∂Q, |X t x| ≤ b := by
      filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx
      dsimp [X] at hx ⊢; rw [abs_mul, abs_of_nonneg hw_nn]
      exact (mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hs_mem.1], by linarith [hx.1, hs_mem.2]⟩)
        hw_nn).trans htb_step
    have hvar : ∫ x, (X t x) ^ 2 ∂Q = (ivweStepWeight N σ_proxy k t) ^ 2 *
        match scheduledAction N t.1 with
        | QueryAct.query _ j => (σ k j) ^ 2
        | QueryAct.abstain => 0 := by
      have hm2 :
          AEStronglyMeasurable (fun y : ℝ ↦ (ivweStepWeight N σ_proxy k t) ^ 2 * (y - s k) ^ 2)
            (Q.map fun x : Fin T → ℝ ↦ x t) := by fun_prop
      have hi2 := (integral_map hproj.aemeasurable hm2).symm
      rw [hmp.map_eq] at hi2
      rw [hact]; dsimp only
      rw [show (fun x : Fin T → ℝ ↦ (X t x) ^ 2) =
          fun x ↦ (ivweStepWeight N σ_proxy k t) ^ 2 * (x t - s k) ^ 2 by ext x; dsimp [X]; ring,
        hi2, integral_const_mul, ← hν.variance_eq k j, variance_eq_integral aemeasurable_id]
      simp only [id_eq, hν.integral_eq k j]
    exact ⟨hmean, hb_ae, hvar⟩
  have hmean : ∀ t ∈ S, Q[X t] = 0 := fun t ht ↦ (hstep t ht).1
  have hb_ae : ∀ t ∈ S, ∀ᵐ x ∂Q, |X t x| ≤ b := fun t ht ↦ (hstep t ht).2.1
  have hX_L2 : ∀ t ∈ S, MemLp (X t) 2 Q := fun t ht ↦
    MemLp.of_bound
      (measurable_const.mul ((measurable_pi_apply t).sub measurable_const)).aestronglyMeasurable
      b (by simpa using hb_ae t ht)
  have hv_le : ∑ t ∈ S, ∫ x, (X t x) ^ 2 ∂Q ≤ V := by
    rw [Finset.sum_congr rfl fun t ht ↦ (hstep t ht).2.2]
    dsimp [S]
    refine le_trans (le_of_eq ?_) hV
    convert sum_ivweStepWeight_sq_mul_var (σ_proxy := σ_proxy) (σ := σ) (k := k) hT; rfl
  rcases hV_nn.eq_or_lt with rfl | hV_pos
  · have hv_nn : 0 ≤ ∑ t ∈ S, ∫ x, (X t x) ^ 2 ∂Q :=
      Finset.sum_nonneg fun t _ ↦ integral_nonneg fun x ↦ sq_nonneg _
    have hv0 : ∑ t ∈ S, ∫ x, (X t x) ^ 2 ∂Q = 0 := le_antisymm hv_le hv_nn
    have hzero := TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero hX_L2 hv0
    have hnull : Q.real {x : Fin T → ℝ | ε < |∑ t ∈ S, X t x|} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hzero)
      simp only [Set.mem_ofPred_eq] at hx ⊢
      intro hsum; rw [hsum, abs_zero] at hx; linarith
    rw [hnull]; positivity
  · have hneg_indep : iIndepFun (fun t x ↦ -X t x) Q :=
      hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have hup := measureReal_sum_ge_quantile_le hindep hV_pos hv_le hX_L2 hmean
      (fun t ht ↦ (hb_ae t ht).mono fun x hx ↦ (le_abs_self _).trans hx) hb_nn hL
    have hlow := measureReal_sum_ge_quantile_le hneg_indep hV_pos
      (by simpa [neg_sq] using hv_le) (fun t ht ↦ (hX_L2 t ht).neg)
      (fun t ht ↦ by simpa [integral_neg] using hmean t ht)
      (fun t ht ↦ (hb_ae t ht).mono fun x hx ↦ (neg_le_abs _).trans hx) hb_nn hL
    simp only [Finset.sum_neg_distrib] at hlow
    calc Q.real {x : Fin T → ℝ | ε < |∑ t ∈ S, X t x|}
        ≤ Q.real {x : Fin T → ℝ | ε ≤ |∑ t ∈ S, X t x|} :=
          measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
      _ ≤ Q.real {x : Fin T → ℝ | ε ≤ ∑ t ∈ S, X t x} +
            Q.real {x : Fin T → ℝ | ε ≤ -∑ t ∈ S, X t x} :=
          TauCeti.measureReal_le_abs_le_add
      _ ≤ Real.exp (-L) + Real.exp (-L) := add_le_add hup hlow
      _ = 2 * Real.exp (-L) := by ring

private lemma queryInfo_budgetWeights {K J : ℕ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {B : ℝ} (hc : ∀ j, 0 < c j) (hB : 0 < B) (N : Fin K → Fin J → ℕ) (k : Fin K) :
    queryInfo σ c (budgetWeights c B N) k = (∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2) / B := by
  rw [queryInfo_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [budgetWeights_apply]; field_simp [(hc j).ne', hB.ne']

/-- Finite-sample `(B, δ, ℓ_p)`-budget efficiency of fixed-allocation **IVWE** on a single
bounded score environment `ν` (`\label{prop:upper-bound-allocation}`, `901Proof-Known.tex:5-19`). -/
theorem ivwe_env_budgetEfficient {K J T : ℕ} [NeZero K] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R B δ : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {N : Fin K → Fin J → ℕ} {ν : Fin K → Fin J → Measure ℝ}
    (hR : 0 < R) (hB_pos : 0 < B) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hB : ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ) ≤ B)
    (hN_pos : ∀ k : Fin K, ∃ j : Fin J, 0 < N k j)
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T)
    (hν : IsBoundedScoreEnv R s σ ν) :
    IsEnvBudgetEfficient (ivweAlgorithm N σ T) ν s c p B δ
      (√(2 * allocObjective p σ c (budgetWeights c B N) * Real.log (2 * (K : ℝ) / δ) / B) +
        R * bernsteinObjective p σ c (budgetWeights c B N) *
          Real.log (2 * (K : ℝ) / δ) / (3 * B)) := by
  classical
  have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  let ω := budgetWeights c B N
  let L : ℝ := Real.log (2 * (K : ℝ) / δ)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ge_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos K))
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
  let Q : Measure (Fin T → ℝ) := Measure.pi fun t : Fin T ↦ obsKernel ν (scheduledAction N t.1)
  have : IsProbabilityMeasure Q := inferInstance
  let W : Fin K → ℝ := fun k ↦ ∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2
  have hW_pos : ∀ k, 0 < W k := fun k ↦ ivwePrecision_pos (fun j ↦ (hσ k j).ne') (hN_pos k)
  have hinfo_eq : ∀ k, queryInfo σ c ω k = W k / B := fun k ↦ queryInfo_budgetWeights hc hB_pos N k
  have hinfo_pos : ∀ k, 0 < queryInfo σ c ω k := fun k ↦ by
    rw [hinfo_eq k]; exact div_pos (hW_pos k) hB_pos
  let q₁ : Fin K → ℝ := fun k ↦ √(2 * L / B) * (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ))
  let q₂ : Fin K → ℝ := fun k ↦ (R * L / (3 * B)) * bernsteinTerm σ c ω k
  let q : Fin K → ℝ := fun k ↦ q₁ k + q₂ k
  let ε : ℝ := √(2 * allocObjective p σ c ω * L / B) + R * bernsteinObjective p σ c ω * L / (3 * B)
  rw [isEnvBudgetEfficient_iff]
  refine ⟨?_, ?_⟩
  · have htail : ∀ k : Fin K, Q.real {x : Fin T → ℝ |
        q k < |histIvweEstimator σ (fun t ↦ (scheduledAction N t.1, x t)) k - s k|} ≤
          δ / (K : ℝ) := by
      intro k
      let Vk : ℝ := (W k)⁻¹
      let bk : ℝ := (R / B) * bernsteinTerm σ c ω k
      have hv_simp : (W k)⁻¹ ^ 2 * ∑ j : Fin J, (N k j : ℝ) * (σ k j) ^ 2 / (σ k j) ^ 4 ≤
          Vk := by
        refine le_of_eq ?_
        rw [show (∑ j : Fin J, (N k j : ℝ) * (σ k j) ^ 2 / (σ k j) ^ 4) = W k by
          dsimp [W]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [(hσ k j).ne'],
          sq, mul_assoc, inv_mul_cancel₀ (hW_pos k).ne', mul_one]
      have hsup_le : ∀ t ∈ Finset.univ.filter
          (fun t : Fin T ↦ ∃ j : Fin J, scheduledAction N t.1 = QueryAct.query k j),
          ivweStepWeight N σ k t * R ≤ bk := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨j, hact⟩
        have hNkj : 0 < N k j := by
          rw [← scheduleList_count N k j]
          exact List.count_pos_iff.mpr (List.mem_of_getElem? (scheduledAction_eq_query_iff.mp hact))
        have hj_mem : j ∈ Finset.univ.filter (fun j' : Fin J ↦ 0 < ω k j') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            div_pos (mul_pos (hc j) (Nat.cast_pos.mpr hNkj)) hB_pos⟩
        have hbt : (W k * (σ k j) ^ 2)⁻¹ ≤ B⁻¹ * bernsteinTerm σ c ω k := by
          rw [bernsteinTerm_of_nonempty ⟨j, hj_mem⟩, show (W k * (σ k j) ^ 2)⁻¹ =
              B⁻¹ * ((σ k j) ^ 2 * queryInfo σ c ω k)⁻¹ by
            rw [hinfo_eq k]; field_simp [hB_pos.ne']]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j' ↦ ((σ k j') ^ 2 * queryInfo σ c ω k)⁻¹) hj_mem)
            (inv_nonneg.mpr hB_pos.le)
        rw [ivweStepWeight_of_query hact]
        exact (mul_le_mul_of_nonneg_right hbt hR.le).trans_eq (by dsimp [bk]; ring)
      have hquant : √(2 * Vk * L) + (bk / 3) * L = q k := by
        have hvk : Vk = (B * queryInfo σ c ω k)⁻¹ := by
          dsimp [Vk]; rw [hinfo_eq k, mul_div_cancel₀ _ hB_pos.ne']
        have h1 : √(2 * Vk * L) = q₁ k := by
          rw [hvk]; dsimp [q₁]
          rw [Real.rpow_neg (hinfo_pos k).le, ← Real.sqrt_eq_rpow,
            show 2 * (B * queryInfo σ c ω k)⁻¹ * L = (2 * L / B) * (queryInfo σ c ω k)⁻¹ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_inv]
        have h2 : (bk / 3) * L = q₂ k := by dsimp [bk, q₂]; ring
        dsimp [q]; rw [h1, h2]
      have htail0 := measureReal_abs_histIvweEstimator_sub_gt_le (σ_proxy := σ) (k := k)
        hR.le hν hT (hσ k) (hN_pos k) hv_simp (inv_nonneg.mpr (hW_pos k).le) hsup_le
        (mul_nonneg (div_nonneg hR.le hB_pos.le) (bernsteinTerm_nonneg (hinfo_pos k).le))
        hL_pos.le
      rw [hquant] at htail0
      refine htail0.trans_eq ?_; dsimp [L]
      rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1)]
      field_simp [hK_pos.ne', hδ.1.ne']
    let bad : Set (Fin T → ℝ) := ⋃ k : Fin K,
      {x | q k < |histIvweEstimator σ (fun t ↦ (scheduledAction N t.1, x t)) k - s k|}
    let good : Set (Fin T → ℝ) :=
      {x | ‖WithLp.toLp p (histIvweEstimator σ (fun t ↦ (scheduledAction N t.1, x t)) - s)‖ ≤ ε}
    have hbad : Q.real bad ≤ δ :=
      (measureReal_iUnion_fintype_le _).trans <|
        (Finset.sum_le_sum fun k _ ↦ htail k).trans_eq <| by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hK_pos.ne']
    have hnorm_q : ‖WithLp.toLp p q‖ ≤ ε := by
      have h1 : ‖WithLp.toLp p q₁‖ = √(2 * allocObjective p σ c ω * L / B) := by
        change ‖√(2 * L / B) • WithLp.toLp p (fun k ↦ (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ)))‖ = _
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          show ‖WithLp.toLp p (fun k ↦ (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ)))‖ =
            √(allocObjective p σ c ω) by rw [allocObjective_def, Real.sqrt_sq (norm_nonneg _)],
          ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have h2 : ‖WithLp.toLp p q₂‖ = R * bernsteinObjective p σ c ω * L / (3 * B) := by
        change ‖(R * L / (3 * B)) • WithLp.toLp p (bernsteinTerm σ c ω)‖ = _
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← bernsteinObjective_def]; ring
      exact (norm_add_le (WithLp.toLp p q₁) (WithLp.toLp p q₂)).trans_eq (by dsimp [ε]; rw [h1, h2])
    have hcover : Set.univ ⊆ bad ∪ good := fun x _ ↦ by
      by_cases hx : x ∈ bad
      · exact Or.inl hx
      · refine Or.inr ((PiLp.norm_mono fun k ↦ ?_).trans hnorm_q)
        simp only [bad, mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hx
        have hq_nn : 0 ≤ q k := add_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (hinfo_pos k).le _))
          (mul_nonneg (by positivity) (bernsteinTerm_nonneg (hinfo_pos k).le))
        rw [Real.norm_eq_abs, Real.norm_of_nonneg hq_nn]; exact hx k
    have hf : Measurable (fun x : Fin T → ℝ ↦
        let h : Hist K J T := fun t ↦ (scheduledAction N t.1, x t)
        (h, histIvweEstimator σ h)) :=
      (measurable_id.prodMk (measurable_histIvweEstimator σ)).comp
        (measurable_pi_iff.mpr fun t ↦ measurable_const.prodMk (measurable_pi_apply t))
    have hcont : Continuous (fun v : Fin K → ℝ ↦ ‖WithLp.toLp p (v - s)‖) :=
      continuous_norm.comp ((PiLp.continuous_toLp p _).comp (continuous_id.sub continuous_const))
    have hev : MeasurableSet {p_ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (p_ω.2 - s)‖ ≤ ε} :=
      measurableSet_le (hcont.measurable.comp measurable_snd) measurable_const
    change 1 - δ ≤ (runMeasure (ivweAlgorithm N σ T) ν).real
      {p_ω | ‖WithLp.toLp p (p_ω.2 - s)‖ ≤ ε}
    rw [runMeasure_ivweAlgorithm, measureReal_def, Measure.map_apply hf hev, ← measureReal_def]
    change 1 - δ ≤ Q.real good
    linarith [probReal_univ (μ := Q), measureReal_mono (μ := Q) hcover,
      measureReal_union_le (μ := Q) bad good]
  · filter_upwards [ae_totalCost_ivweAlgorithm (σ_proxy := σ) (ν := ν) (c := c) hT] with p_ω hp_ω
    exact hp_ω.trans_le hB

/-- **Proposition A.1** (`\label{prop:upper-bound-allocation}`, `901Proof-Known.tex:5-19`):
fixed-allocation **IVWE** is `(B, δ, ℓ_p)`-budget efficient across all `[0, R]`-bounded score
environments with mean `s` and standard-deviation profile `σ`. -/
theorem ivwe_bounded_budgetEfficient {K J T : ℕ} [NeZero K] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R B δ : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {N : Fin K → Fin J → ℕ}
    (hR : 0 < R) (hB_pos : 0 < B) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hB : ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ) ≤ B)
    (hN_pos : ∀ k : Fin K, ∃ j : Fin J, 0 < N k j)
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) :
    IsBoundedBudgetEfficient R (ivweAlgorithm N σ T) s σ c p B δ
      (√(2 * allocObjective p σ c (budgetWeights c B N) * Real.log (2 * (K : ℝ) / δ) / B) +
        R * bernsteinObjective p σ c (budgetWeights c B N) *
          Real.log (2 * (K : ℝ) / δ) / (3 * B)) := by
  rw [isBoundedBudgetEfficient_iff]
  exact fun _ hν ↦ ivwe_env_budgetEfficient hR hB_pos hδ hσ hc hB hN_pos hT hν

/-- **Section 3 Asymptotic Rate Remainder** (`003KnownUpper.tex:18-25`): for any fixed
budget-share matrix `ω`, the difference between the full Proposition A.1 finite-sample error rate
and its leading variance term `√(2 * 𝒜_p(ω; σ, c) * log(2K/δ) / B)` is `O(1 / B)` as `B → ∞`. -/
theorem ivwe_rate_sub_leading_isBigO {K J : ℕ} (R : ℝ) (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) (ω : Fin K → Fin J → ℝ) (δ : ℝ) :
    (fun B : ℝ ↦
      (√(2 * allocObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / B) +
        R * bernsteinObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / (3 * B)) -
      √(2 * allocObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / B)) =O[atTop]
      (fun B : ℝ ↦ 1 / B) := by
  rw [show (fun B : ℝ ↦
      (√(2 * allocObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / B) +
        R * bernsteinObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / (3 * B)) -
      √(2 * allocObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / B)) =
      fun B : ℝ ↦ (R * bernsteinObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / 3) * (1 / B) by
    ext B; ring]
  exact Asymptotics.isBigO_const_mul_self _ _ _

/-- **Section 3 Proposition (Integer-Realized Asymptotic Form)** (`003KnownUpper.tex:18-25`):
for any fixed interior budget-share matrix `ω ∈ knapsackSimplex K J` with `∀ k, ∃ j, 0 < ω k j`,
running **IVWE** with integer pull counts `N_B(k, j) = ⌊B * ω_{k,j} / c_j⌋₊` is `(B, δ, ℓ_p)`-budget
efficient for all sufficiently large `B` at an error rate `ε(B)` whose deviation from
`√(2 * 𝒜_p(ω; σ, c) * log(2K/δ) / B)` is `O(1 / B)` as `B → ∞`. -/
theorem eventually_ivwe_bounded_budgetEfficient_isBigO {K J : ℕ} [NeZero K]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {R δ : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {ω : Fin K → Fin J → ℝ}
    (hR : 0 < R) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hω : ω ∈ knapsackSimplex K J) (hω_pos : ∀ k : Fin K, ∃ j : Fin J, 0 < ω k j) :
    ∃ ε : ℝ → ℝ,
      ((fun B : ℝ ↦ ε B - √(2 * allocObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / B))
        =O[atTop] (fun B : ℝ ↦ 1 / B)) ∧
      ∀ᶠ B : ℝ in atTop,
        let N_B : Fin K → Fin J → ℕ := fun k j ↦ ⌊B * ω k j / c j⌋₊
        IsBoundedBudgetEfficient R (ivweAlgorithm N_B σ (∑ k, ∑ j, N_B k j)) s σ c p B δ (ε B) := by
  classical
  rw [mem_knapsackSimplex_iff] at hω
  let N_of : ℝ → Fin K → Fin J → ℕ := fun B k j ↦ ⌊B * ω k j / c j⌋₊
  let ω_of : ℝ → Fin K → Fin J → ℝ := fun B ↦ budgetWeights c B (N_of B)
  let L : ℝ := Real.log (2 * (K : ℝ) / δ)
  let ε : ℝ → ℝ := fun B ↦ √(2 * allocObjective p σ c (ω_of B) * L / B) +
    R * bernsteinObjective p σ c (ω_of B) * L / (3 * B)
  choose j_w hj_w using hω_pos
  let B₀ : ℝ := max 1
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦ 2 * c (j_w k) / ω k (j_w k))
  have hL_pos : 0 < L := by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos K))
    exact Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
  refine ⟨ε, ?_, ?_⟩
  · let q_min : Fin K → ℝ := fun k ↦ (ω k (j_w k) / 2) / (c (j_w k) * (σ k (j_w k)) ^ 2)
    have hq_pos : ∀ k, 0 < q_min k := fun k ↦
      div_pos (half_pos (hj_w k)) (mul_pos (hc _) (sq_pos_of_pos (hσ k _)))
    let C₁ : Fin K → ℝ := fun k ↦ (∑ j : Fin J, ((σ k j) ^ 2)⁻¹) / (q_min k * √(q_min k))
    let C₂ : Fin K → ℝ := fun k ↦
      Finset.univ.sup' ⟨j_w k, Finset.mem_univ _⟩ (fun j ↦ ((σ k j) ^ 2 * q_min k)⁻¹)
    refine Asymptotics.IsBigO.of_bound
      (√(2 * L) * ‖WithLp.toLp p C₁‖ + R * ‖WithLp.toLp p C₂‖ * L / 3) ?_
    filter_upwards [eventually_ge_atTop B₀] with B hB
    have hB1 : 1 ≤ B := (le_max_left _ _).trans hB
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have hω_le : ∀ k j, ω_of B k j ≤ ω k j := fun k j ↦ by
      simp only [ω_of, budgetWeights_apply, N_of]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.floor_le (div_nonneg (mul_nonneg hB_pos.le (hω.1 k j)) (hc j).le)) (hc j).le)
        hB_pos.le).trans_eq ?_
      field_simp [(hc j).ne', hB_pos.ne']
    have hω_sub : ∀ k j, ω k j - ω_of B k j ≤ c j / B := fun k j ↦ by
      simp only [ω_of, budgetWeights_apply, N_of]
      have hlt : B * ω k j / c j - 1 ≤ (⌊B * ω k j / c j⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (B * ω k j / c j)]
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlt (hc j).le) hB_pos.le
      linarith [show c j * (B * ω k j / c j - 1) / B = ω k j - c j / B by
        field_simp [(hc j).ne', hB_pos.ne']]
    have hω_jw : ∀ k, ω k (j_w k) / 2 ≤ ω_of B k (j_w k) := fun k ↦ by
      have hkB := (Finset.le_sup' (fun k' : Fin K ↦ 2 * c (j_w k') / ω k' (j_w k'))
        (Finset.mem_univ k)).trans ((le_max_right _ _).trans hB)
      have hcb : c (j_w k) / B ≤ ω k (j_w k) / 2 := by
        rw [div_le_div_iff₀ hB_pos zero_lt_two]; linarith [(div_le_iff₀ (hj_w k)).mp hkB]
      linarith [hω_sub k (j_w k)]
    have hq_lb : ∀ k, q_min k ≤ queryInfo σ c (ω_of B) k := fun k ↦
      (div_le_div_of_nonneg_right (hω_jw k) (mul_nonneg (hc _).le (sq_nonneg _))).trans <| by
        rw [queryInfo_def]; exact Finset.single_le_sum
          (fun j _ ↦ div_nonneg (div_nonneg (mul_nonneg (hc j).le (Nat.cast_nonneg _)) hB_pos.le)
            (mul_nonneg (hc j).le (sq_nonneg _))) (Finset.mem_univ (j_w k))
    have hq_ub : ∀ k, queryInfo σ c (ω_of B) k ≤ queryInfo σ c ω k := fun k ↦ by
      rw [queryInfo_def, queryInfo_def]
      exact Finset.sum_le_sum fun j _ ↦
        div_le_div_of_nonneg_right (hω_le k j) (mul_nonneg (hc j).le (sq_nonneg _))
    have hq_diff : ∀ k, |(queryInfo σ c (ω_of B) k) ^ (-(1 / 2 : ℝ)) -
        (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ))| ≤ C₁ k / B := fun k ↦ by
      let u := queryInfo σ c (ω_of B) k; let v := queryInfo σ c ω k
      have hqm := hq_pos k; have hu := hqm.trans_le (hq_lb k)
      have huv := hq_ub k; have hv := hu.trans_le huv
      have hdiff_uv : v - u ≤ (∑ j : Fin J, ((σ k j) ^ 2)⁻¹) / B := by
        dsimp [u, v]; rw [queryInfo_def, queryInfo_def, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← sub_div]
        exact (div_le_div_of_nonneg_right (hω_sub k j)
          (mul_nonneg (hc j).le (sq_nonneg _))).trans_eq (by field_simp [(hc j).ne', hB_pos.ne'])
      rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hd_nn : 0 ≤ (√u)⁻¹ - (√v)⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt huv))
      rw [abs_of_nonneg hd_nn, show C₁ k / B =
        ((∑ j : Fin J, ((σ k j) ^ 2)⁻¹) / B) / (q_min k * √(q_min k)) by dsimp [C₁]; ring,
        le_div_iff₀' (mul_pos hqm (Real.sqrt_pos.mpr hqm))]
      have hsu_lb := Real.sqrt_le_sqrt (hq_lb k)
      have hsv_lb := hsu_lb.trans (Real.sqrt_le_sqrt huv)
      have hden_lb : q_min k * √(q_min k) ≤ √u * √v * (√v + √u) :=
        mul_le_mul ((Real.mul_self_sqrt hqm.le).symm.trans_le
          (mul_le_mul hsu_lb hsv_lb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (by linarith [Real.sqrt_nonneg v, hsu_lb]) (Real.sqrt_nonneg _) (by positivity)
      have hid : (√u * √v * (√v + √u)) * ((√u)⁻¹ - (√v)⁻¹) = v - u := by
        have hsu : √u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
        have hsv : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
        field_simp [hsu, hsv]; nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
      exact ((mul_le_mul_of_nonneg_right hden_lb hd_nn).trans_eq hid).trans hdiff_uv
    have hlead : |√(2 * allocObjective p σ c (ω_of B) * L / B) -
        √(2 * allocObjective p σ c ω * L / B)| ≤ √(2 * L) * ‖WithLp.toLp p C₁‖ * (1 / B) := by
      let fB := WithLp.toLp p (fun k ↦ (queryInfo σ c (ω_of B) k) ^ (-(1 / 2 : ℝ)))
      let f0 := WithLp.toLp p (fun k ↦ (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ)))
      have hsq : ∀ ω', √(2 * allocObjective p σ c ω' * L / B) =
          √(2 * L / B) * ‖WithLp.toLp p (fun k ↦ (queryInfo σ c ω' k) ^ (-(1 / 2 : ℝ)))‖ :=
        fun ω' ↦ by
          rw [show 2 * allocObjective p σ c ω' * L / B = (2 * L / B) * allocObjective p σ c ω' by
            ring, Real.sqrt_mul (by positivity), allocObjective_def, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq (ω_of B), hsq ω, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hnsub : |‖fB‖ - ‖f0‖| ≤ (1 / B) * ‖WithLp.toLp p C₁‖ := by
        refine (abs_norm_sub_norm_le fB f0).trans ?_
        have hm : ‖fB - f0‖ ≤ ‖(1 / B) • WithLp.toLp p C₁‖ := PiLp.norm_mono fun k ↦ by
          have hqm := hq_pos k
          have hC₁_nn : 0 ≤ C₁ k := by dsimp [C₁]; positivity
          change |fB k - f0 k| ≤ |(1 / B) * C₁ k|
          rw [abs_of_nonneg (mul_nonneg (by positivity) hC₁_nn), one_div_mul_eq_div]
          exact hq_diff k
        rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at hm
      exact (mul_le_mul (Real.sqrt_le_sqrt (div_le_self (by positivity) hB1)) hnsub
        (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hbern : bernsteinObjective p σ c (ω_of B) ≤ ‖WithLp.toLp p C₂‖ := by
      rw [bernsteinObjective_def]; refine PiLp.norm_mono fun k ↦ ?_
      have hiB := (hq_pos k).trans_le (hq_lb k)
      have hC₂_nn : 0 ≤ C₂ k := (inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (hq_pos k).le)).trans
        (Finset.le_sup' (fun j ↦ ((σ k j) ^ 2 * q_min k)⁻¹) (Finset.mem_univ (j_w k)))
      rw [Real.norm_of_nonneg (bernsteinTerm_nonneg hiB.le), Real.norm_of_nonneg hC₂_nn]
      have hSB : (Finset.univ.filter fun j : Fin J ↦ 0 < ω_of B k j).Nonempty :=
        ⟨j_w k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (half_pos (hj_w k)).trans_le (hω_jw k)⟩⟩
      rw [bernsteinTerm_of_nonempty hSB]
      exact Finset.sup'_le hSB _ fun j _ ↦ (inv_anti₀
        (mul_pos (sq_pos_of_pos (hσ k j)) (hq_pos k))
        (mul_le_mul_of_nonneg_left (hq_lb k) (sq_nonneg _))).trans
        (Finset.le_sup' (fun j' ↦ ((σ k j') ^ 2 * q_min k)⁻¹) (Finset.mem_univ j))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.mpr hB_pos.le)]
    change |√(2 * allocObjective p σ c (ω_of B) * L / B) +
      R * bernsteinObjective p σ c (ω_of B) * L / (3 * B) -
      √(2 * allocObjective p σ c ω * L / B)| ≤ _
    rw [add_sub_right_comm]
    have hbo_nn : 0 ≤ bernsteinObjective p σ c (ω_of B) := by
      rw [bernsteinObjective_def]; exact norm_nonneg _
    have hrem_nn : 0 ≤ R * bernsteinObjective p σ c (ω_of B) * L / (3 * B) := by positivity
    have hrem_ub : R * bernsteinObjective p σ c (ω_of B) * L / (3 * B) ≤
        (R * ‖WithLp.toLp p C₂‖ * L / 3) * (1 / B) := by
      have hm := mul_le_mul_of_nonneg_left hbern (show 0 ≤ R * L / (3 * B) by positivity)
      linarith [show (R * L / (3 * B)) * bernsteinObjective p σ c (ω_of B) =
        R * bernsteinObjective p σ c (ω_of B) * L / (3 * B) by ring,
        show (R * L / (3 * B)) * ‖WithLp.toLp p C₂‖ =
          (R * ‖WithLp.toLp p C₂‖ * L / 3) * (1 / B) by ring]
    have htri := abs_add_le
      (√(2 * allocObjective p σ c (ω_of B) * L / B) - √(2 * allocObjective p σ c ω * L / B))
      (R * bernsteinObjective p σ c (ω_of B) * L / (3 * B))
    rw [abs_of_nonneg hrem_nn] at htri
    exact (htri.trans (add_le_add hlead hrem_ub)).trans_eq (by ring)
  · filter_upwards [eventually_ge_atTop B₀] with B hB
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hB)
    have hcost : ∑ j : Fin J, c j * ∑ k : Fin K, (N_of B k j : ℝ) ≤ B := by
      rw [show ∑ j : Fin J, c j * ∑ k : Fin K, (N_of B k j : ℝ) =
          ∑ k : Fin K, ∑ j : Fin J, c j * (N_of B k j : ℝ) by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
      calc ∑ k : Fin K, ∑ j : Fin J, c j * (N_of B k j : ℝ)
          ≤ ∑ k : Fin K, ∑ j : Fin J, B * ω k j := Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left
              (Nat.floor_le (div_nonneg (mul_nonneg hB_pos.le (hω.1 k j)) (hc j).le))
              (hc j).le).trans_eq (mul_div_cancel₀ _ (hc j).ne')
        _ = B * ∑ k : Fin K, ∑ j : Fin J, ω k j := by simp_rw [← Finset.mul_sum]
        _ ≤ B := (mul_le_mul_of_nonneg_left hω.2 hB_pos.le).trans_eq (mul_one B)
    have hN_pos : ∀ k : Fin K, ∃ j : Fin J, 0 < N_of B k j := fun k ↦ by
      refine ⟨j_w k, Nat.floor_pos.mpr ?_⟩
      have hkB := (Finset.le_sup' (fun k' : Fin K ↦ 2 * c (j_w k') / ω k' (j_w k'))
        (Finset.mem_univ k)).trans ((le_max_right _ _).trans hB)
      rw [le_div_iff₀ (hc _)]; linarith [(div_le_iff₀ (hj_w k)).mp hkB, hc (j_w k)]
    exact ivwe_bounded_budgetEfficient hR hB_pos hδ hσ hc hcost hN_pos le_rfl

/-! ### 4. Theorem 3.2: Oracle allocation and exact minimization of $\mathcal{A}_p$ -/

/-- Sparsity of `oracleAlloc`: zero budget is assigned to any `j ≠ optimalJudge σ c k`
(`003KnownUpper.tex:33-37`). -/
theorem oracleAlloc_eq_zero_of_ne {K J : ℕ} [NeZero J] {p : ℝ≥0∞}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {k : Fin K} {j : Fin J}
    (hj : j ≠ optimalJudge σ c k) : oracleAlloc p σ c k j = 0 := by
  simp [oracleAlloc_apply, hj]

lemma oracleAlloc_nonneg {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hc : ∀ j, 0 ≤ c j) (k : Fin K) (j : Fin J) :
    0 ≤ oracleAlloc p σ c k j := by
  rw [oracleAlloc_apply]; split_ifs
  · exact div_nonneg (Real.rpow_nonneg (minCostVar_nonneg hc k) _)
      (Finset.sum_nonneg fun k' _ ↦ Real.rpow_nonneg (minCostVar_nonneg hc k') _)
  · exact le_rfl

private lemma sum_minCostVar_rpow_pos {K J : ℕ} [NeZero K] [NeZero J] (p : ℝ≥0∞)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    0 < ∑ k : Fin K, (minCostVar σ c k) ^ (allocExp p) :=
  Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ hc k) _) Finset.univ_nonempty

/-- `oracleAlloc p σ c` belongs to `allocSimplex K J`. -/
theorem oracleAlloc_mem_allocSimplex {K J : ℕ} [NeZero K] [NeZero J] (p : ℝ≥0∞)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    oracleAlloc p σ c ∈ allocSimplex K J := by
  rw [mem_allocSimplex_iff]
  refine ⟨oracleAlloc_nonneg p (fun j ↦ (hc j).le), ?_⟩
  have hrow : ∀ k : Fin K, ∑ j : Fin J, oracleAlloc p σ c k j =
      (minCostVar σ c k) ^ (allocExp p) / ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) :=
    fun k ↦ by
      rw [Finset.sum_eq_single (optimalJudge σ c k)]
      · simp [oracleAlloc_apply]
      · intro j _ hj; exact oracleAlloc_eq_zero_of_ne hj
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow, ← Finset.sum_div]
  exact div_self (sum_minCostVar_rpow_pos p hσ hc).ne'

/-- `oracleAlloc p σ c` belongs to `knapsackSimplex K J`. -/
theorem oracleAlloc_mem_knapsackSimplex {K J : ℕ} [NeZero K] [NeZero J] (p : ℝ≥0∞)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    oracleAlloc p σ c ∈ knapsackSimplex K J :=
  allocSimplex_subset_knapsackSimplex K J (oracleAlloc_mem_allocSimplex p hσ hc)

/-- Exact closed form of `queryInfo σ c (oracleAlloc p σ c) k`. -/
theorem queryInfo_oracleAlloc {K J : ℕ} [NeZero J] (p : ℝ≥0∞)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (k : Fin K) :
    queryInfo σ c (oracleAlloc p σ c) k =
      (minCostVar σ c k) ^ (allocExp p - 1) /
        ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) := by
  rw [queryInfo_def, Finset.sum_eq_single (optimalJudge σ c k)]
  · simp only [oracleAlloc_apply, ↓reduceIte, ← minCostVar_def]
    rw [div_right_comm, Real.rpow_sub (minCostVar_pos hσ hc k), Real.rpow_one]
  · intro j _ hj; rw [oracleAlloc_eq_zero_of_ne hj, zero_div]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `oracleAlloc p σ c` assigns strictly positive inverse-variance information to every query. -/
theorem queryInfo_oracleAlloc_pos {K J : ℕ} [NeZero K] [NeZero J] (p : ℝ≥0∞)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (k : Fin K) :
    0 < queryInfo σ c (oracleAlloc p σ c) k := by
  rw [queryInfo_oracleAlloc p hσ hc k]
  exact div_pos (Real.rpow_pos_of_pos (minCostVar_pos hσ hc k) _) (sum_minCostVar_rpow_pos p hσ hc)

/-- Strict positivity of `optimalAllocObj p σ c`. -/
theorem optimalAllocObj_pos {K J : ℕ} [NeZero K] [NeZero J] (p : ℝ≥0∞)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    0 < optimalAllocObj p σ c := by
  rw [optimalAllocObj_def]; exact Real.rpow_pos_of_pos (sum_minCostVar_rpow_pos p hσ hc) _

/-- Evaluating `allocObjective` at `oracleAlloc p σ c` yields `optimalAllocObj p σ c`
(`901Proof-Known.tex:117, 159-163`). -/
theorem allocObjective_oracleAlloc {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    allocObjective p σ c (oracleAlloc p σ c) = optimalAllocObj p σ c := by
  have hp : 1 ≤ p := Fact.out
  have hinfo_nn : ∀ k, 0 ≤ queryInfo σ c (oracleAlloc p σ c) k :=
    fun k ↦ (queryInfo_oracleAlloc_pos p hσ hc k).le
  by_cases htop : p = ⊤
  · subst htop; rw [allocObjective_top hinfo_nn, optimalAllocObj_top]
    have hconst : ∀ k : Fin K, (queryInfo σ c (oracleAlloc ⊤ σ c) k)⁻¹ =
        ∑ k' : Fin K, minCostVar σ c k' := fun k ↦ by rw [queryInfo_oracleAlloc ⊤ hσ hc k]; simp
    simp_rw [hconst, Finset.sup'_const]
  · rw [allocObjective_eq_rpow_sum hp htop hinfo_nn, optimalAllocObj_def]
    let r : ℝ := p.toReal
    have hr_pos : 0 < r := by
      linarith [show (1 : ℝ) ≤ r by simpa [r] using ENNReal.toReal_mono htop hp]
    have he : allocExp p = r / (r + 2) := allocExp_of_ne_top htop
    let S : ℝ := ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p)
    have hS_pos : 0 < S := sum_minCostVar_rpow_pos p hσ hc
    have hterm : ∀ k : Fin K, (queryInfo σ c (oracleAlloc p σ c) k) ^ (-r / 2) =
        (minCostVar σ c k) ^ (allocExp p) * S ^ (r / 2) := fun k ↦ by
      have hm_pos := minCostVar_pos hσ hc k
      rw [queryInfo_oracleAlloc p hσ hc k]
      change ((minCostVar σ c k) ^ (allocExp p - 1) / S) ^ (-r / 2) = _
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (inv_nonneg.mpr hS_pos.le),
        ← Real.rpow_mul hm_pos.le, Real.inv_rpow hS_pos.le, ← Real.rpow_neg hS_pos.le,
        show (allocExp p - 1) * (-r / 2) = allocExp p by rw [he]; field_simp; ring,
        show -(-r / 2) = r / 2 by ring]
    have hsum_eq : ∑ k : Fin K, (queryInfo σ c (oracleAlloc p σ c) k) ^ (-r / 2) =
        S ^ ((r + 2) / 2) := by
      simp_rw [hterm, ← Finset.sum_mul]
      rw [← Real.rpow_one_add' hS_pos.le (by positivity), show 1 + r / 2 = (r + 2) / 2 by ring]
    change (∑ k : Fin K, (queryInfo σ c (oracleAlloc p σ c) k) ^ (-r / 2)) ^ (2 / r) =
      S ^ (1 / allocExp p)
    rw [hsum_eq, ← Real.rpow_mul hS_pos.le]; congr 1; rw [he]; field_simp

/-- Extended-real evaluation `allocObjectiveENNReal p σ c (oracleAlloc p σ c)` equals
`ENNReal.ofReal (optimalAllocObj p σ c)`. -/
theorem allocObjectiveENNReal_oracleAlloc {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    allocObjectiveENNReal p σ c (oracleAlloc p σ c) = ENNReal.ofReal (optimalAllocObj p σ c) := by
  rw [allocObjectiveENNReal_of_pos (queryInfo_oracleAlloc_pos p hσ hc),
    allocObjective_oracleAlloc hσ hc]

private lemma holder_minCostVar_bound {K J : ℕ} [NeZero J]
    {r : ℝ} (hr : 0 < r) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {w q : Fin K → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hw : ∀ k, 0 < w k) (hw_sum : ∑ k : Fin K, w k ≤ 1)
    (hq_pos : ∀ k, 0 < q k) (hq_ub : ∀ k, q k ≤ w k / minCostVar σ c k) :
    (∑ k : Fin K, (minCostVar σ c k) ^ (r / (r + 2))) ≤
      (∑ k : Fin K, ((minCostVar σ c k / w k) ^ (r / 2))) ^ (2 / (r + 2)) ∧
    ∀ k : Fin K, (minCostVar σ c k / w k) ^ (r / 2) ≤ (q k) ^ (-r / 2) := by
  let α : ℝ := (r + 2) / 2; let β : ℝ := (r + 2) / r
  have hconj : α.HolderConjugate β :=
    Real.holderConjugate_iff.mpr ⟨by dsimp [α]; linarith, by dsimp [α, β]; field_simp; ring⟩
  let f : Fin K → ℝ := fun k ↦ (minCostVar σ c k / w k) ^ (r / (r + 2))
  let g : Fin K → ℝ := fun k ↦ (w k) ^ (r / (r + 2))
  have hf_nn : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ f k := fun k _ ↦
    Real.rpow_nonneg (div_nonneg (minCostVar_pos hσ hc k).le (hw k).le) _
  have hg_nn : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ g k := fun k _ ↦
    Real.rpow_nonneg (hw k).le _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj hf_nn hg_nn
  have hfg : ∀ k, f k * g k = (minCostVar σ c k) ^ (r / (r + 2)) := fun k ↦ by
    dsimp [f, g]
    rw [← Real.mul_rpow (div_nonneg (minCostVar_pos hσ hc k).le (hw k).le) (hw k).le,
      div_mul_cancel₀ _ (hw k).ne']
  have hfp : ∀ k, (f k) ^ α = (minCostVar σ c k / w k) ^ (r / 2) := fun k ↦ by
    dsimp [f, α]; rw [← Real.rpow_mul (div_nonneg (minCostVar_pos hσ hc k).le (hw k).le)]
    congr 1; field_simp
  have hgp : ∀ k, (g k) ^ β = w k := fun k ↦ by
    dsimp [g, β]
    rw [← Real.rpow_mul (hw k).le, show r / (r + 2) * ((r + 2) / r) = 1 by field_simp,
      Real.rpow_one]
  simp_rw [hfg, hfp, hgp] at hholder
  refine ⟨?_, fun k ↦ ?_⟩
  · refine (hholder.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (Finset.sum_nonneg fun k _ ↦ (hw k).le) hw_sum (by dsimp [β]; positivity))
      (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg
        (div_nonneg (minCostVar_pos hσ hc k).le (hw k).le) _) _))).trans_eq ?_
    rw [mul_one]; congr 1; dsimp [α]; field_simp
  · rw [show q k ^ (-r / 2) = ((q k)⁻¹) ^ (r / 2) by
      rw [Real.inv_rpow (hq_pos k).le, ← Real.rpow_neg (hq_pos k).le]; ring_nf]
    exact Real.rpow_le_rpow (div_nonneg (minCostVar_pos hσ hc k).le (hw k).le)
      ((inv_div (w k) (minCostVar σ c k)).symm.trans_le (inv_anti₀ (hq_pos k) (hq_ub k)))
      (by positivity)

/-- **Theorem 3.2 Lower Bound** (`\label{thm:optimal-allocation}`, `901Proof-Known.tex:53-165`):
for every budget-share matrix `ω ∈ knapsackSimplex K J` (hence every `ω ∈ allocSimplex K J`)
assigning positive weight to each query, `optimalAllocObj p σ c ≤ allocObjective p σ c ω`. -/
theorem optimalAllocObj_le_allocObjective {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {ω : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hω : ω ∈ knapsackSimplex K J) (hω_pos : ∀ k : Fin K, ∃ j : Fin J, 0 < ω k j) :
    optimalAllocObj p σ c ≤ allocObjective p σ c ω := by
  rw [mem_knapsackSimplex_iff] at hω
  have hp : 1 ≤ p := Fact.out
  let w : Fin K → ℝ := fun k ↦ ∑ j : Fin J, ω k j
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    let ⟨j, hj⟩ := hω_pos k; Finset.sum_pos' (fun j' _ ↦ hω.1 k j') ⟨j, Finset.mem_univ j, hj⟩
  have hinfo_pos : ∀ k, 0 < queryInfo σ c ω k :=
    fun k ↦ (queryInfo_pos_iff hσ hc (hω.1 k)).mpr (hω_pos k)
  have hinfo_ub : ∀ k, queryInfo σ c ω k ≤ w k / minCostVar σ c k := fun k ↦ by
    rw [queryInfo_def, Finset.sum_div]; exact Finset.sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_left (hω.1 k j) (minCostVar_pos hσ hc k) (minCostVar_le σ c k j)
  by_cases htop : p = ⊤
  · subst htop; rw [optimalAllocObj_top, allocObjective_top (fun k ↦ (hinfo_pos k).le)]
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ (queryInfo σ c ω k)⁻¹)
    have hM_nn : 0 ≤ M := (inv_pos.mpr (hinfo_pos 0)).le.trans
      (Finset.le_sup' (fun k : Fin K ↦ (queryInfo σ c ω k)⁻¹) (Finset.mem_univ 0))
    calc ∑ k : Fin K, minCostVar σ c k
        ≤ ∑ k : Fin K, M * w k := Finset.sum_le_sum fun k _ ↦ (div_le_iff₀ (hw_pos k)).mp <|
          (inv_div (w k) (minCostVar σ c k)).symm.trans_le <|
            (inv_anti₀ (hinfo_pos k) (hinfo_ub k)).trans
              (Finset.le_sup' (fun k' : Fin K ↦ (queryInfo σ c ω k')⁻¹) (Finset.mem_univ k))
      _ = M * ∑ k : Fin K, w k := (Finset.mul_sum _ _ _).symm
      _ ≤ M := (mul_le_mul_of_nonneg_left hω.2 hM_nn).trans_eq (mul_one M)
  · rw [optimalAllocObj_def, allocObjective_eq_rpow_sum hp htop (fun k ↦ (hinfo_pos k).le)]
    let r : ℝ := p.toReal
    have hr_pos : 0 < r := by
      linarith [show (1 : ℝ) ≤ r by simpa [r] using ENNReal.toReal_mono htop hp]
    have he : allocExp p = r / (r + 2) := allocExp_of_ne_top htop
    obtain ⟨hS, hpt⟩ := holder_minCostVar_bound hr_pos hσ hc hw_pos hω.2 hinfo_pos hinfo_ub
    have hsum_le : ∑ k : Fin K, (minCostVar σ c k) ^ (allocExp p) ≤
        (∑ k : Fin K, (queryInfo σ c ω k) ^ (-r / 2)) ^ (2 / (r + 2)) := by
      rw [he]
      exact hS.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (div_nonneg (minCostVar_pos hσ hc k).le (hw_pos k).le) _)
        (Finset.sum_le_sum fun k _ ↦ hpt k) (by positivity))
    refine (Real.rpow_le_rpow (sum_minCostVar_rpow_pos p hσ hc).le hsum_le
      (by rw [he]; positivity)).trans_eq ?_
    rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hinfo_pos k).le _)]
    dsimp [r] at he ⊢; congr 1; rw [he]; field_simp

/-- **KKT Strict Sparsity of Optimal Allocations** (`003KnownUpper.tex:37`,
`901Proof-Known.tex:92-99, 139-142`): any allocation `ω ∈ knapsackSimplex K J` achieving
`allocObjective p σ c ω ≤ optimalAllocObj p σ c` with `∀ k, 0 < queryInfo σ c ω k` assigns zero
budget to every strictly suboptimal judge (`minCostVar σ c k < c j * (σ k j) ^ 2`). -/
theorem eq_zero_of_minCostVar_lt_of_allocObjective_le {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {ω : Fin K → Fin J → ℝ} {k₀ : Fin K} {j₀ : Fin J}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hω : ω ∈ knapsackSimplex K J) (hinfo : ∀ k : Fin K, 0 < queryInfo σ c ω k)
    (hopt : allocObjective p σ c ω ≤ optimalAllocObj p σ c)
    (hsub : minCostVar σ c k₀ < c j₀ * (σ k₀ j₀) ^ 2) :
    ω k₀ j₀ = 0 := by
  rw [mem_knapsackSimplex_iff] at hω
  by_contra hne
  have hpos₀ : 0 < ω k₀ j₀ := lt_of_le_of_ne (hω.1 k₀ j₀) (Ne.symm hne)
  let w : Fin K → ℝ := fun k ↦ ∑ j : Fin J, ω k j
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    let ⟨j, hj⟩ := (queryInfo_pos_iff hσ hc (hω.1 k)).mp (hinfo k)
    Finset.sum_pos' (fun j' _ ↦ hω.1 k j') ⟨j, Finset.mem_univ j, hj⟩
  have hinfo_ub : ∀ k, queryInfo σ c ω k ≤ w k / minCostVar σ c k := fun k ↦ by
    rw [queryInfo_def, Finset.sum_div]; exact Finset.sum_le_sum fun j _ ↦
      div_le_div_of_nonneg_left (hω.1 k j) (minCostVar_pos hσ hc k) (minCostVar_le σ c k j)
  have hstrict₀ : queryInfo σ c ω k₀ < w k₀ / minCostVar σ c k₀ := by
    rw [queryInfo_def, Finset.sum_div]
    exact Finset.sum_lt_sum (fun j _ ↦ div_le_div_of_nonneg_left (hω.1 k₀ j)
      (minCostVar_pos hσ hc k₀) (minCostVar_le σ c k₀ j))
      ⟨j₀, Finset.mem_univ j₀, div_lt_div_of_pos_left hpos₀ (minCostVar_pos hσ hc k₀) hsub⟩
  have hp : 1 ≤ p := Fact.out
  by_cases htop : p = ⊤
  · subst htop; rw [allocObjective_top (fun k ↦ (hinfo k).le), optimalAllocObj_top] at hopt
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ (queryInfo σ c ω k)⁻¹)
    have hM_nn : 0 ≤ M := (inv_pos.mpr (hinfo k₀)).le.trans
      (Finset.le_sup' (fun k : Fin K ↦ (queryInfo σ c ω k)⁻¹) (Finset.mem_univ k₀))
    refine (not_lt_of_ge hopt) ?_
    calc ∑ k : Fin K, minCostVar σ c k
        < ∑ k : Fin K, M * w k := Finset.sum_lt_sum
          (fun k _ ↦ (div_le_iff₀ (hw_pos k)).mp <|
            (inv_div (w k) (minCostVar σ c k)).symm.trans_le <|
              (inv_anti₀ (hinfo k) (hinfo_ub k)).trans
                (Finset.le_sup' (fun k' : Fin K ↦ (queryInfo σ c ω k')⁻¹) (Finset.mem_univ k)))
          ⟨k₀, Finset.mem_univ k₀, (div_lt_iff₀ (hw_pos k₀)).mp <|
            (inv_div (w k₀) (minCostVar σ c k₀)).symm.trans_lt <|
              (inv_strictAnti₀ (hinfo k₀) hstrict₀).trans_le
                (Finset.le_sup' (fun k' : Fin K ↦ (queryInfo σ c ω k')⁻¹) (Finset.mem_univ k₀))⟩
      _ = M * ∑ k : Fin K, w k := (Finset.mul_sum _ _ _).symm
      _ ≤ M := (mul_le_mul_of_nonneg_left hω.2 hM_nn).trans_eq (mul_one M)
  · rw [allocObjective_eq_rpow_sum hp htop (fun k ↦ (hinfo k).le), optimalAllocObj_def] at hopt
    let r : ℝ := p.toReal
    have hr_pos : 0 < r := by
      linarith [show (1 : ℝ) ≤ r by simpa [r] using ENNReal.toReal_mono htop hp]
    have he : allocExp p = r / (r + 2) := allocExp_of_ne_top htop
    obtain ⟨hS, hpt⟩ := holder_minCostVar_bound hr_pos hσ hc hw_pos hω.2 hinfo hinfo_ub
    have hpt_lt : (minCostVar σ c k₀ / w k₀) ^ (r / 2) < (queryInfo σ c ω k₀) ^ (-r / 2) := by
      rw [show (queryInfo σ c ω k₀) ^ (-r / 2) = ((queryInfo σ c ω k₀)⁻¹) ^ (r / 2) by
        rw [Real.inv_rpow (hinfo k₀).le, ← Real.rpow_neg (hinfo k₀).le]; ring_nf]
      exact Real.rpow_lt_rpow (div_nonneg (minCostVar_pos hσ hc k₀).le (hw_pos k₀).le)
        ((inv_div (w k₀) (minCostVar σ c k₀)).symm.trans_lt (inv_strictAnti₀ (hinfo k₀) hstrict₀))
        (by positivity)
    have hsum_pos : 0 < ∑ k : Fin K, (minCostVar σ c k / w k) ^ (r / 2) := Finset.sum_pos
      (fun k _ ↦ Real.rpow_pos_of_pos (div_pos (minCostVar_pos hσ hc k) (hw_pos k)) _)
      Finset.univ_nonempty
    have hsum_lt := Finset.sum_lt_sum (fun k _ ↦ hpt k) ⟨k₀, Finset.mem_univ k₀, hpt_lt⟩
    have hS_lt : ∑ k : Fin K, (minCostVar σ c k) ^ (allocExp p) <
        (∑ k : Fin K, (queryInfo σ c ω k) ^ (-r / 2)) ^ (2 / (r + 2)) := by
      rw [he]; exact hS.trans_lt (Real.rpow_lt_rpow hsum_pos.le hsum_lt (by positivity))
    have hstrict := Real.rpow_lt_rpow (sum_minCostVar_rpow_pos p hσ hc).le hS_lt
      (by rw [he]; positivity : 0 < 1 / allocExp p)
    rw [← Real.rpow_mul (hsum_pos.trans hsum_lt).le,
      show 2 / (r + 2) * (1 / allocExp p) = 2 / r by rw [he]; field_simp] at hstrict
    exact (not_lt_of_ge hopt) hstrict

/-- Pointwise extended-real lower bound on `knapsackSimplex K J`. -/
theorem ofReal_optimalAllocObj_le_allocObjectiveENNReal {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {ω : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hω : ω ∈ knapsackSimplex K J) :
    ENNReal.ofReal (optimalAllocObj p σ c) ≤ allocObjectiveENNReal p σ c ω := by
  by_cases hpos : ∀ k : Fin K, 0 < queryInfo σ c ω k
  · rw [allocObjectiveENNReal_of_pos hpos]
    have hω' := (mem_knapsackSimplex_iff.mp hω).1
    exact ENNReal.ofReal_le_ofReal (optimalAllocObj_le_allocObjective hσ hc hω
      (fun k ↦ (queryInfo_pos_iff hσ hc (hω' k)).mp (hpos k)))
  · rw [allocObjectiveENNReal_of_not_pos hpos]; exact le_top

/-- **Theorem 3.2 (`IsLeast` on `allocSimplex`)**: `ENNReal.ofReal (optimalAllocObj p σ c)` is the
minimum value of `allocObjectiveENNReal p σ c` over `allocSimplex K J`. -/
theorem isLeast_allocObjectiveENNReal_allocSimplex {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    IsLeast (allocObjectiveENNReal p σ c '' allocSimplex K J)
      (ENNReal.ofReal (optimalAllocObj p σ c)) :=
  ⟨⟨oracleAlloc p σ c, oracleAlloc_mem_allocSimplex p hσ hc,
    allocObjectiveENNReal_oracleAlloc hσ hc⟩,
    fun _ ⟨_, hω, h_eq⟩ ↦ h_eq ▸ ofReal_optimalAllocObj_le_allocObjectiveENNReal hσ hc
      (allocSimplex_subset_knapsackSimplex K J hω)⟩

/-- **Theorem 3.2 (`IsLeast` on `knapsackSimplex`)**: `ENNReal.ofReal (optimalAllocObj p σ c)` is
also the minimum value of `allocObjectiveENNReal p σ c` over `knapsackSimplex K J`. -/
theorem isLeast_allocObjectiveENNReal_knapsackSimplex {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    IsLeast (allocObjectiveENNReal p σ c '' knapsackSimplex K J)
      (ENNReal.ofReal (optimalAllocObj p σ c)) :=
  ⟨⟨oracleAlloc p σ c, oracleAlloc_mem_knapsackSimplex p hσ hc,
    allocObjectiveENNReal_oracleAlloc hσ hc⟩,
    fun _ ⟨_, hω, h_eq⟩ ↦ h_eq ▸ ofReal_optimalAllocObj_le_allocObjectiveENNReal hσ hc hω⟩

/-- **Theorem 3.2 (`⨅` on `allocSimplex`)** (`\label{thm:optimal-allocation}`,
`003KnownUpper.tex:29-34`). -/
theorem iInf_allocObjectiveENNReal_allocSimplex {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    (⨅ ω ∈ allocSimplex K J, allocObjectiveENNReal p σ c ω) =
      ENNReal.ofReal (optimalAllocObj p σ c) :=
  le_antisymm
    (iInf₂_le_of_le (oracleAlloc p σ c) (oracleAlloc_mem_allocSimplex p hσ hc)
      (allocObjectiveENNReal_oracleAlloc hσ hc).le)
    (le_iInf₂ fun _ hω ↦ ofReal_optimalAllocObj_le_allocObjectiveENNReal hσ hc
      (allocSimplex_subset_knapsackSimplex K J hω))

/-- **Theorem 3.2 (`⨅` on `knapsackSimplex`)**. -/
theorem iInf_allocObjectiveENNReal_knapsackSimplex {K J : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    (⨅ ω ∈ knapsackSimplex K J, allocObjectiveENNReal p σ c ω) =
      ENNReal.ofReal (optimalAllocObj p σ c) :=
  le_antisymm
    (iInf₂_le_of_le (oracleAlloc p σ c) (oracleAlloc_mem_knapsackSimplex p hσ hc)
      (allocObjectiveENNReal_oracleAlloc hσ hc).le)
    (le_iInf₂ fun _ hω ↦ ofReal_optimalAllocObj_le_allocObjectiveENNReal hσ hc hω)

/-- Single-judge (`J = 1`), unit-cost (`c = 1`), `p = ∞` specialization (`003KnownUpper.tex:37`,
recovering Saha et al. 2026, Theorem 3). -/
theorem optimalAllocObj_top_single_judge (K : ℕ) (σ : Fin K → Fin 1 → ℝ) :
    optimalAllocObj ⊤ σ (fun _ ↦ 1) = ∑ k : Fin K, (σ k 0) ^ 2 ∧
      ∀ k : Fin K, oracleAlloc ⊤ σ (fun _ ↦ 1) k 0 =
        (σ k 0) ^ 2 / ∑ k' : Fin K, (σ k' 0) ^ 2 := by
  have hj : ∀ k : Fin K, optimalJudge σ (fun _ ↦ 1) k = 0 := fun k ↦ Subsingleton.elim _ _
  have hm : ∀ k : Fin K, minCostVar σ (fun _ ↦ 1) k = (σ k 0) ^ 2 := fun k ↦ by
    rw [minCostVar_def, hj k, one_mul]
  refine ⟨by rw [optimalAllocObj_top]; simp_rw [hm], fun k ↦ ?_⟩
  simp only [oracleAlloc_apply, hj k, ↓reduceIte, allocExp_top, Real.rpow_one, hm]

end Papers.arxiv_2605_23362
