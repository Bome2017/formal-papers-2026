module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.Defs
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Threshold-Class Empirical Risk Minimization and Localized Rademacher Bounds

Deterministic finite-candidate empirical risk minimization over the threshold binary class
`Papers.arxiv_2608_06363.thresholdClass`, excess-risk difference functions, and localized
population Rademacher complexity bounds via Dudley's metric entropy integral for Section 3.3 of
*An Optimal Agnostic PAC Algorithm* (`arXiv:2608.06363v1`).

## Main declarations

- `Papers.arxiv_2608_06363.valThresholdERM`,
  `Papers.arxiv_2608_06363.valThresholdERM_def`,
  `Papers.arxiv_2608_06363.valThresholdERM_mem_thresholdClass`,
  `Papers.arxiv_2608_06363.empBinaryRisk_valThresholdERM_le`,
  `Papers.arxiv_2608_06363.measurable_uncurry_valThresholdERM`: deterministic finite-candidate
  validation ERM with canonical tie-breaking, optimality over `thresholdClass`, and joint
  measurability.
- `Papers.arxiv_2608_06363.excessDiff`, `Papers.arxiv_2608_06363.excessDiff_def`,
  `Papers.arxiv_2608_06363.excessDiff_self`, `Papers.arxiv_2608_06363.abs_excessDiff_le_one`,
  `Papers.arxiv_2608_06363.measurable_excessDiff`,
  `Papers.arxiv_2608_06363.integrable_excessDiff`,
  `Papers.arxiv_2608_06363.integral_excessDiff`,
  `Papers.arxiv_2608_06363.excessDiff_sq_eq`,
  `Papers.arxiv_2608_06363.integral_excessDiff_sq`,
  `Papers.arxiv_2608_06363.measureReal_disagree_le_add`,
  `Papers.arxiv_2608_06363.sum_excessDiff_eq`: binary excess-risk difference functional and its
  variance/disagreement identities.
- `Papers.arxiv_2608_06363.topThreshRule`, `Papers.arxiv_2608_06363.topThreshRule_def`,
  `Papers.arxiv_2608_06363.exists_topThreshRule_eq`,
  `Papers.arxiv_2608_06363.measurable_topThreshRule`: `WithTop ℝ`-indexed threshold rules
  unifying `constNegRule` and `threshRule`.
- `Papers.arxiv_2608_06363.populationRademacherComplexity_excessDiff_le`: localized population
  Rademacher complexity bound $28\sqrt{s/k}$ for finite subsets of `thresholdClass` with variance
  at most $s$.

## Source correspondence

Corresponds to the validation ERM and local Rademacher chaining step in Section 3.3
(, lines 1138–1241) of
`main.tex` (`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_06363

public section

/-! ### 1. Deterministic Finite-Candidate Validation ERM -/

section ValidationERM

/-- Deterministic finite-candidate empirical risk minimizer over `thresholdClass p` on sample
$S : \mathrm{Fin}\,k \to \mathcal{X} \times \mathbb{Z}^\times$, minimizing empirical error over
$\{\text{constNegRule}\} \cup \{\text{threshRule}\,p\,(p(X_j)) : j \in \mathrm{Fin}\,k\}$ with
canonical tie-breaking on `Option (Fin k)`. -/
def valThresholdERM {𝒳 : Type*} (p : 𝒳 → ℝ) {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) : 𝒳 → ℤˣ :=
  let cand : Option (Fin k) → 𝒳 → ℤˣ :=
    Option.rec constNegRule (fun j ↦ threshRule p (p (S j).1))
  let step : ℕ → Option (Fin k) → Option (Fin k) := fun m prev ↦
    if h : m < k then
      if empErrCount S (cand (some ⟨m, h⟩)) < empErrCount S (cand prev) then
        some ⟨m, h⟩
      else prev
    else prev
  cand (Nat.rec (motive := fun _ ↦ Option (Fin k)) none step k)

/-- Definitional expansion of `valThresholdERM`. -/
lemma valThresholdERM_def {𝒳 : Type*} (p : 𝒳 → ℝ) {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) :
    valThresholdERM p S =
      let cand : Option (Fin k) → 𝒳 → ℤˣ :=
        Option.rec constNegRule (fun j ↦ threshRule p (p (S j).1))
      let step : ℕ → Option (Fin k) → Option (Fin k) := fun m prev ↦
        if h : m < k then
          if empErrCount S (cand (some ⟨m, h⟩)) < empErrCount S (cand prev) then
            some ⟨m, h⟩
          else prev
        else prev
      cand (Nat.rec (motive := fun _ ↦ Option (Fin k)) none step k) := by rfl

private abbrev valCand {𝒳 : Type*} (p : 𝒳 → ℝ) {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) :
    Option (Fin k) → 𝒳 → ℤˣ := Option.rec constNegRule (fun j ↦ threshRule p (p (S j).1))

private abbrev bestValCandAux {𝒳 : Type*} (p : 𝒳 → ℝ) {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) :
    ℕ → Option (Fin k) :=
  Nat.rec (motive := fun _ ↦ Option (Fin k)) none fun m prev ↦
    if h : m < k then
      if empErrCount S (valCand p S (some ⟨m, h⟩)) < empErrCount S (valCand p S prev) then
        some ⟨m, h⟩
      else prev
    else prev

/-- When $p$ takes values in $[-1, 1]$, `valThresholdERM p S` belongs to `thresholdClass p`. -/
theorem valThresholdERM_mem_thresholdClass {𝒳 : Type*} (p : 𝒳 → ℝ)
    (hp_range : ∀ x, p x ∈ Set.Icc (-1 : ℝ) 1) {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) :
    valThresholdERM p S ∈ thresholdClass p := by
  change valCand p S (bestValCandAux p S k) ∈ thresholdClass p
  rcases bestValCandAux p S k with _ | j
  · exact constNegRule_mem_thresholdClass p
  · exact threshRule_mem_thresholdClass p (hp_range (S j).1)

private lemma empErrCount_bestValCandAux_le {𝒳 : Type*} (p : 𝒳 → ℝ) {k : ℕ}
    (S : Fin k → 𝒳 × ℤˣ) (m : ℕ) :
    empErrCount S (valCand p S (bestValCandAux p S m)) ≤ empErrCount S (valCand p S none) ∧
    ∀ j : Fin k, (j : ℕ) < m →
      empErrCount S (valCand p S (bestValCandAux p S m)) ≤
        empErrCount S (valCand p S (some j)) := by
  induction m with
  | zero => exact ⟨le_rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | @succ m ih =>
    rcases ih with ⟨ih0, ihj⟩
    have hstep : bestValCandAux p S (m + 1) = if h : m < k then
        if empErrCount S (valCand p S (some ⟨m, h⟩)) <
          empErrCount S (valCand p S (bestValCandAux p S m))
        then some ⟨m, h⟩ else bestValCandAux p S m else bestValCandAux p S m := rfl
    rw [hstep]; split_ifs with hm hlt
    · refine ⟨hlt.le.trans ih0, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt_m | heq_m
      · exact hlt.le.trans (ihj j hlt_m)
      · obtain rfl : j = ⟨m, hm⟩ := Fin.ext heq_m; exact le_rfl
    · refine ⟨ih0, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt_m | heq_m
      · exact ihj j hlt_m
      · obtain rfl : j = ⟨m, hm⟩ := Fin.ext heq_m; exact not_lt.mp hlt
    · exact ⟨ih0, fun j hj ↦ ihj j (lt_of_lt_of_le j.isLt (not_lt.mp hm))⟩

private lemma measurable_sample_eval {𝒳 : Type*} [MeasurableSpace 𝒳] {k : ℕ} (i : Fin k) :
    Measurable (fun S : Fin k → 𝒳 × ℤˣ ↦ S i) := measurable_pi_apply i

/-- `valThresholdERM p S` minimizes `empBinaryRisk S` over all classifiers in `thresholdClass p`. -/
theorem empBinaryRisk_valThresholdERM_le {𝒳 : Type*} (p : 𝒳 → ℝ) {k : ℕ}
    (S : Fin k → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh : h ∈ thresholdClass p) :
    empBinaryRisk S (valThresholdERM p S) ≤ empBinaryRisk S h := by
  rw [empBinaryRisk_eq_mul_empErrCount, empBinaryRisk_eq_mul_empErrCount]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg k))
  norm_cast
  have hbest := empErrCount_bestValCandAux_le p S k
  change empErrCount S (valCand p S (bestValCandAux p S k)) ≤ empErrCount S h
  rw [thresholdClass_def] at hh
  rcases Set.mem_insert_iff.mp hh with rfl | ⟨u, _, rfl⟩
  · exact hbest.1
  · let posIdx : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ u ≤ p (S i).1
    rcases posIdx.eq_empty_or_nonempty with hempty | hne
    · suffices empErrCount S (threshRule p u) = empErrCount S (valCand p S none) from
        this ▸ hbest.1
      rw [empErrCount_def, empErrCount_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi : ¬ u ≤ p (S i).1 := fun hu ↦ by
        have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hu⟩
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
      dsimp only [valCand]; simp only [threshRule_apply, constNegRule_apply]; split_ifs; rfl
    · obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image posIdx (fun j ↦ p (S j).1) hne
      have hj₀_ge : u ≤ p (S j₀).1 := (Finset.mem_filter.mp hj₀_mem).2
      suffices empErrCount S (threshRule p u) = empErrCount S (valCand p S (some j₀)) from
        this ▸ hbest.2 j₀ j₀.isLt
      rw [empErrCount_def, empErrCount_def]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [valCand]; simp only [threshRule_apply]
      by_cases hi : u ≤ p (S i).1
      · have hle := hj₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩); split_ifs; rfl
      · have hnle : ¬ p (S j₀).1 ≤ p (S i).1 := not_le.mpr ((lt_of_not_ge hi).trans_le hj₀_ge)
        split_ifs; rfl

private lemma measurable_empErrCount_valCand {𝒳 : Type*} [MeasurableSpace 𝒳] {p : 𝒳 → ℝ}
    (hp : Measurable p) {k : ℕ} (c : Option (Fin k)) :
    Measurable (fun S : Fin k → 𝒳 × ℤˣ ↦ empErrCount S (valCand p S c)) := by
  have hterm : ∀ i : Fin k, Measurable (fun S : Fin k → 𝒳 × ℤˣ ↦
      if valCand p S c (S i).1 ≠ (S i).2 then (1 : ℕ) else 0) := fun i ↦ by
    have h1 : Measurable (fun S : Fin k → 𝒳 × ℤˣ ↦ valCand p S c (S i).1) := by
      rw [measurable_units_int_iff]
      cases c with
      | none => simp [valCand]
      | some j =>
        convert measurableSet_le (hp.comp (measurable_fst.comp (measurable_sample_eval j)))
          (hp.comp (measurable_fst.comp (measurable_sample_eval i))) using 1
        ext S; by_cases h : p (S j).1 ≤ p (S i).1 <;> simp [valCand, h]
    exact Measurable.ite
      (measurableSet_units_int_ne h1 (measurable_snd.comp (measurable_sample_eval i)))
      measurable_const measurable_const
  convert Finset.measurable_sum Finset.univ fun i _ ↦ hterm i using 1
  ext S; simp [empErrCount_def, Finset.card_filter]

private lemma measurableSet_bestValCandAux_eq {𝒳 : Type*} [MeasurableSpace 𝒳] {p : 𝒳 → ℝ}
    (hp : Measurable p) {k : ℕ} (m : ℕ) (c : Option (Fin k)) :
    MeasurableSet {S : Fin k → 𝒳 × ℤˣ | bestValCandAux p S m = c} := by
  induction m generalizing c with
  | zero => by_cases h : (none : Option (Fin k)) = c <;> simp [bestValCandAux, h]
  | @succ m ih =>
    let prev : (Fin k → 𝒳 × ℤˣ) → Option (Fin k) := fun S ↦ bestValCandAux p S m
    change MeasurableSet {S : Fin k → 𝒳 × ℤˣ | (if h : m < k then
      if empErrCount S (valCand p S (some ⟨m, h⟩)) < empErrCount S (valCand p S (prev S))
      then some ⟨m, h⟩ else prev S else prev S) = c}
    split_ifs with hm
    · let cand : Option (Fin k) := some ⟨m, hm⟩
      have hprev_err : Measurable (fun S ↦ empErrCount S (valCand p S (prev S))) := by
        have heq : (fun S ↦ empErrCount S (valCand p S (prev S))) = fun S ↦
            ∑ d : Option (Fin k), if prev S = d then empErrCount S (valCand p S d) else 0 := by
          ext S; rw [Finset.sum_eq_single (prev S)]
          · simp
          · intro d _ hd; simp [Ne.symm hd]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun d _ ↦
          Measurable.ite (ih d) (measurable_empErrCount_valCand hp d) measurable_const
      let A : Set (Fin k → 𝒳 × ℤˣ) :=
        {S | empErrCount S (valCand p S cand) < empErrCount S (valCand p S (prev S))}
      have hA : MeasurableSet A :=
        measurableSet_lt (measurable_empErrCount_valCand hp cand) hprev_err
      have hset : {S : Fin k → 𝒳 × ℤˣ | (if S ∈ A then cand else prev S) = c} =
          (A ∩ {S | cand = c}) ∪ (Aᶜ ∩ {S | prev S = c}) := by
        ext S; by_cases hS : S ∈ A <;> simp [hS]
      change MeasurableSet {S : Fin k → 𝒳 × ℤˣ | (if S ∈ A then cand else prev S) = c}
      rw [hset]
      exact (hA.inter (by by_cases h : cand = c <;> simp [h])).union (hA.compl.inter (ih c))
    · exact ih c

/-- Joint measurability of `(S, x) ↦ valThresholdERM p S x` on `(Fin k → 𝒳 × ℤˣ) × 𝒳` when $p$ is
measurable. -/
theorem measurable_uncurry_valThresholdERM {𝒳 : Type*} [MeasurableSpace 𝒳] {p : 𝒳 → ℝ}
    (hp : Measurable p) (k : ℕ) :
    Measurable (Function.uncurry (valThresholdERM p (k := k))) := by
  rw [measurable_units_int_iff]
  have hset : {pSx : (Fin k → 𝒳 × ℤˣ) × 𝒳 |
      Function.uncurry (valThresholdERM p) pSx = 1} = ⋃ j : Fin k,
        ({S : Fin k → 𝒳 × ℤˣ | bestValCandAux p S k = some j} ×ˢ Set.univ) ∩
        {pSx : (Fin k → 𝒳 × ℤˣ) × 𝒳 | p (pSx.1 j).1 ≤ p pSx.2} := by
    ext ⟨S, x⟩; change (valCand p S (bestValCandAux p S k) x = 1) ↔ _
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_ofPred_eq]
    rcases hc : bestValCandAux p S k with _ | j₀
    · simp [valCand]
    · exact ⟨fun h1 ↦ ⟨j₀, rfl, by by_contra hnle; simp [valCand, hnle] at h1⟩,
        fun ⟨j, hj, hle⟩ ↦ by obtain rfl : j₀ = j := Option.some.inj hj; simp [valCand, hle]⟩
  rw [hset]
  refine MeasurableSet.iUnion fun j ↦
    (MeasurableSet.prod (measurableSet_bestValCandAux_eq hp k (some j))
      MeasurableSet.univ).inter ?_
  exact measurableSet_le
    (hp.comp (measurable_fst.comp ((measurable_sample_eval j).comp measurable_fst)))
    (hp.comp measurable_snd)

end ValidationERM

/-! ### 2. Excess Risk Differences, Nested Branch Decomposition, and Dudley Chaining -/

section ExcessDiffAndChaining

private lemma indicator_one_mem_Icc {α : Type*} (s : Set α) (x : α) :
    0 ≤ s.indicator (fun _ ↦ (1 : ℝ)) x ∧ s.indicator (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  by_cases hx : x ∈ s <;> simp [hx]

/-- Excess binary loss difference $\mathbf{1}\{h^*(x) \ne y\} - \mathbf{1}\{h(x) \ne y\}$ at
a labeled point $z = (x, y) \in \mathcal{X} \times \mathbb{Z}^\times$. -/
def excessDiff {𝒳 : Type*} (hStar h : 𝒳 → ℤˣ) (z : 𝒳 × ℤˣ) : ℝ :=
  (if hStar z.1 ≠ z.2 then (1 : ℝ) else 0) - (if h z.1 ≠ z.2 then (1 : ℝ) else 0)

/-- Definitional expansion of `excessDiff`. -/
lemma excessDiff_def {𝒳 : Type*} (hStar h : 𝒳 → ℤˣ) (z : 𝒳 × ℤˣ) :
    excessDiff hStar h z =
      (if hStar z.1 ≠ z.2 then (1 : ℝ) else 0) - (if h z.1 ≠ z.2 then (1 : ℝ) else 0) := by rfl

/-- `excessDiff h h z` vanishes identically. -/
theorem excessDiff_self {𝒳 : Type*} (h : 𝒳 → ℤˣ) (z : 𝒳 × ℤˣ) :
    excessDiff h h z = 0 := by simp [excessDiff]

/-- Every value of `excessDiff hStar h` lies in `[-1, 1]`. -/
theorem abs_excessDiff_le_one {𝒳 : Type*} (hStar h : 𝒳 → ℤˣ) (z : 𝒳 × ℤˣ) :
    |excessDiff hStar h z| ≤ 1 := by dsimp only [excessDiff]; split_ifs <;> norm_num

/-- Measurability of `excessDiff hStar h` for measurable classifiers `hStar` and `h`. -/
theorem measurable_excessDiff {𝒳 : Type*} [MeasurableSpace 𝒳] {hStar h : 𝒳 → ℤˣ}
    (hhStar : Measurable hStar) (hh : Measurable h) : Measurable (excessDiff hStar h) :=
  (Measurable.ite (measurableSet_units_int_ne (hhStar.comp measurable_fst) measurable_snd)
    measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_units_int_ne (hh.comp measurable_fst) measurable_snd)
      measurable_const measurable_const)

/-- Integrability of `excessDiff hStar h` under a probability measure `P`. -/
theorem integrable_excessDiff {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] {hStar h : 𝒳 → ℤˣ} (hhStar : Measurable hStar) (hh : Measurable h) :
    Integrable (excessDiff hStar h) P :=
  Integrable.of_bound (measurable_excessDiff hhStar hh).aestronglyMeasurable 1
    (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (abs_excessDiff_le_one hStar h z))

/-- Expectation of `excessDiff hStar h` under a probability measure equals
`binaryRisk P hStar - binaryRisk P h`. -/
theorem integral_excessDiff {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] {hStar h : 𝒳 → ℤˣ} (hhStar : Measurable hStar) (hh : Measurable h) :
    ∫ z, excessDiff hStar h z ∂P = binaryRisk P hStar - binaryRisk P h := by
  have hint : ∀ f : 𝒳 → ℤˣ, Measurable f →
      Integrable (fun z : 𝒳 × ℤˣ ↦ if f z.1 ≠ z.2 then (1 : ℝ) else 0) P := fun f hf ↦
    Integrable.of_bound
      (Measurable.ite (measurableSet_units_int_ne (hf.comp measurable_fst) measurable_snd)
        measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all P fun z ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  dsimp only [excessDiff]
  rw [integral_sub (hint hStar hhStar) (hint h hh),
    binaryRisk_eq_integral P hhStar, binaryRisk_eq_integral P hh]

/-- Squared excess difference `excessDiff hStar h z ^ 2` equals the disagreement indicator
`1{h(z.1) ≠ hStar(z.1)}`. -/
theorem excessDiff_sq_eq {𝒳 : Type*} (hStar h : 𝒳 → ℤˣ) (z : 𝒳 × ℤˣ) :
    excessDiff hStar h z ^ 2 = if h z.1 ≠ hStar z.1 then (1 : ℝ) else 0 := by
  rcases z with ⟨x, y⟩; dsimp only [excessDiff]
  rcases Int.units_eq_one_or (hStar x) with h1 | h1 <;>
    rcases Int.units_eq_one_or (h x) with h2 | h2 <;>
    rcases Int.units_eq_one_or y with hy | hy <;> simp [h1, h2, hy]

/-- Second moment of `excessDiff hStar h` equals the disagreement probability
`P.real {z | h z.1 ≠ hStar z.1}`. -/
theorem integral_excessDiff_sq {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    {hStar h : 𝒳 → ℤˣ} (hhStar : Measurable hStar) (hh : Measurable h) :
    ∫ z, excessDiff hStar h z ^ 2 ∂P = P.real {z : 𝒳 × ℤˣ | h z.1 ≠ hStar z.1} := by
  let D : Set (𝒳 × ℤˣ) := {z : 𝒳 × ℤˣ | h z.1 ≠ hStar z.1}
  have hD : MeasurableSet D :=
    measurableSet_units_int_ne (hh.comp measurable_fst) (hhStar.comp measurable_fst)
  have hind : (fun z : 𝒳 × ℤˣ ↦ excessDiff hStar h z ^ 2) = D.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; rw [excessDiff_sq_eq]; by_cases hz : h z.1 = hStar z.1 <;> simp [D, hz]
  rw [hind, integral_indicator_const 1 hD, smul_eq_mul, mul_one]

/-- Disagreement probability `P.real {z | h z.1 ≠ hStar z.1}` is bounded by
`binaryRisk P h + binaryRisk P hStar`. -/
theorem measureReal_disagree_le_add {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (hStar h : 𝒳 → ℤˣ) :
    P.real {z : 𝒳 × ℤˣ | h z.1 ≠ hStar z.1} ≤ binaryRisk P h + binaryRisk P hStar := by
  rw [binaryRisk_def, binaryRisk_def]
  refine (measureReal_mono ?_).trans
    (measureReal_union_le {z : 𝒳 × ℤˣ | h z.1 ≠ z.2} {z : 𝒳 × ℤˣ | hStar z.1 ≠ z.2})
  rintro ⟨x, y⟩ hne; by_cases hy : h x = y
  · exact Or.inr fun heq ↦ hne (hy.trans heq.symm)
  · exact Or.inl hy

/-- Sum of `excessDiff hStar h` over a finite sample equals
`empErrCount S hStar - empErrCount S h`. -/
theorem sum_excessDiff_eq {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (hStar h : 𝒳 → ℤˣ) :
    ∑ i : Fin k, excessDiff hStar h (S i) = (empErrCount S hStar : ℝ) - (empErrCount S h : ℝ) := by
  simp only [excessDiff, Finset.sum_sub_distrib, empErrCount_def, Finset.card_filter, Nat.cast_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Threshold rule indexed by `WithTop ℝ`, sending `⊤` to `constNegRule` and `(u : ℝ)` to
`threshRule p u`. -/
def topThreshRule {𝒳 : Type*} (p : 𝒳 → ℝ) : WithTop ℝ → 𝒳 → ℤˣ
  | ⊤ => constNegRule
  | (u : ℝ) => threshRule p u

/-- Definitional expansion of `topThreshRule`. -/
lemma topThreshRule_def {𝒳 : Type*} (p : 𝒳 → ℝ) (θ : WithTop ℝ) :
    topThreshRule p θ = match θ with
      | ⊤ => constNegRule
      | (u : ℝ) => threshRule p u := by
  cases θ <;> rfl

/-- Every classifier in `thresholdClass p` is represented by `topThreshRule p θ` for some
`θ : WithTop ℝ`. -/
theorem exists_topThreshRule_eq {𝒳 : Type*} (p : 𝒳 → ℝ) {h : 𝒳 → ℤˣ}
    (hh : h ∈ thresholdClass p) : ∃ θ : WithTop ℝ, topThreshRule p θ = h := by
  rw [thresholdClass_def] at hh
  rcases Set.mem_insert_iff.mp hh with rfl | ⟨u, _, rfl⟩
  · exact ⟨⊤, rfl⟩
  · exact ⟨(u : WithTop ℝ), rfl⟩

/-- Measurability of `topThreshRule p θ` when `p` is measurable. -/
theorem measurable_topThreshRule {𝒳 : Type*} [MeasurableSpace 𝒳] {p : 𝒳 → ℝ}
    (hp : Measurable p) (θ : WithTop ℝ) : Measurable (topThreshRule p θ) := by
  cases θ with | top => exact measurable_constNegRule | coe u => exact measurable_threshRule hp u

private def signedDisagree {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    (θ : WithTop ℝ) (x : 𝒳) : ℝ :=
  (((topThreshRule p θ x : ℤ) : ℝ) - ((hStar x : ℤ) : ℝ)) / 2

private lemma excessDiff_topThreshRule_eq {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    (θ : WithTop ℝ) (z : 𝒳 × ℤˣ) :
    excessDiff hStar (topThreshRule p θ) z =
      ((z.2 : ℤ) : ℝ) * signedDisagree p hStar θ z.1 := by
  rcases z with ⟨x, y⟩; dsimp only [excessDiff, signedDisagree]
  rcases Int.units_eq_one_or (topThreshRule p θ x) with h1 | h1 <;>
    rcases Int.units_eq_one_or (hStar x) with h2 | h2 <;>
    rcases Int.units_eq_one_or y with hy | hy <;>
    rw [h1, h2, hy]
  all_goals norm_num

private lemma signedDisagree_antitone {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ) (x : 𝒳) :
    Antitone (fun θ : WithTop ℝ ↦ signedDisagree p hStar θ x) := by
  intro θ₁ θ₂ hle; dsimp only [signedDisagree]
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by norm_num)
  cases θ₁ with
  | top => obtain rfl : θ₂ = ⊤ := top_le_iff.mp hle; exact le_rfl
  | coe u₁ =>
    cases θ₂ with
    | top =>
      dsimp only [topThreshRule]; simp only [constNegRule_apply, threshRule_apply]
      split_ifs <;> norm_num
    | coe u₂ =>
      have hu : u₁ ≤ u₂ := WithTop.coe_le_coe.mp hle
      dsimp only [topThreshRule]; simp only [threshRule_apply]
      by_cases h2 : u₂ ≤ p x
      · simp [h2, hu.trans h2]
      · split_ifs <;> norm_num

private lemma excessDiff_sub_sq_of_le {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    {θ₁ θ₂ : WithTop ℝ} (hle : θ₁ ≤ θ₂) (z : 𝒳 × ℤˣ) :
    (excessDiff hStar (topThreshRule p θ₁) z - excessDiff hStar (topThreshRule p θ₂) z) ^ 2 =
      signedDisagree p hStar θ₁ z.1 - signedDisagree p hStar θ₂ z.1 := by
  have hanti := signedDisagree_antitone p hStar z.1 hle
  have hy2 : ((z.2 : ℤ) : ℝ) ^ 2 = 1 := unitsIntCast_sq z.2
  rw [excessDiff_topThreshRule_eq, excessDiff_topThreshRule_eq, ← mul_sub, mul_pow, hy2,
    one_mul]
  dsimp only [signedDisagree] at hanti ⊢
  rcases Int.units_eq_one_or (topThreshRule p θ₁ z.1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (topThreshRule p θ₂ z.1) with h2 | h2 <;>
    rcases Int.units_eq_one_or (hStar z.1) with hs | hs <;>
    rw [h1, h2, hs] at hanti ⊢
  all_goals first | (norm_num at hanti; done) | norm_num

private def empSignedDisagree {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (θ : WithTop ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, signedDisagree p hStar θ (S i).1

private lemma empiricalL2Dist_excessDiff_sq {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (θ₁ θ₂ : WithTop ℝ) :
    empiricalL2Dist S (excessDiff hStar (topThreshRule p θ₁))
        (excessDiff hStar (topThreshRule p θ₂)) ^ 2 =
      |empSignedDisagree p hStar S θ₁ - empSignedDisagree p hStar S θ₂| := by
  wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
  · rw [empiricalL2Dist_comm, abs_sub_comm]; exact this θ₂ θ₁ (le_of_not_ge hle)
  rw [empiricalL2Dist_sq, empiricalExpectation_def, Fintype.card_fin]
  have hdiff_eq : (k : ℝ)⁻¹ * ∑ i : Fin k,
      (signedDisagree p hStar θ₁ (S i).1 - signedDisagree p hStar θ₂ (S i).1) =
      empSignedDisagree p hStar S θ₁ - empSignedDisagree p hStar S θ₂ := by
    dsimp only [empSignedDisagree]; rw [Finset.sum_sub_distrib, mul_sub]
  have hnn : 0 ≤ empSignedDisagree p hStar S θ₁ - empSignedDisagree p hStar S θ₂ := by
    rw [← hdiff_eq]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (signedDisagree_antitone p hStar (S i).1 hle))
  rw [Finset.sum_congr rfl fun i _ ↦ excessDiff_sub_sq_of_le p hStar hle (S i), hdiff_eq,
    abs_of_nonneg hnn]

private def posDisagree {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ) (θ : WithTop ℝ) : Set 𝒳 :=
  {x : 𝒳 | topThreshRule p θ x = 1 ∧ hStar x = -1}

private def negDisagree {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ) (θ : WithTop ℝ) : Set 𝒳 :=
  {x : 𝒳 | topThreshRule p θ x = -1 ∧ hStar x = 1}

private lemma posDisagree_anti {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    {θ₁ θ₂ : WithTop ℝ} (hle : θ₁ ≤ θ₂) : posDisagree p hStar θ₂ ⊆ posDisagree p hStar θ₁ := by
  rintro x ⟨h2, hs⟩; refine ⟨?_, hs⟩
  have hanti := signedDisagree_antitone p hStar x hle; dsimp only [signedDisagree] at hanti
  rcases Int.units_eq_one_or (topThreshRule p θ₁ x) with h1 | h1
  · exact h1
  · rw [h1, h2, hs] at hanti; norm_num at hanti

private lemma negDisagree_mono {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    {θ₁ θ₂ : WithTop ℝ} (hle : θ₁ ≤ θ₂) : negDisagree p hStar θ₁ ⊆ negDisagree p hStar θ₂ := by
  rintro x ⟨h1, hs⟩; refine ⟨?_, hs⟩
  have hanti := signedDisagree_antitone p hStar x hle; dsimp only [signedDisagree] at hanti
  rcases Int.units_eq_one_or (topThreshRule p θ₂ x) with h2 | h2
  · rw [h1, h2, hs] at hanti; norm_num at hanti
  · exact h2

private lemma signedDisagree_bounds {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    (θ_min θ θ_max : WithTop ℝ) (h1 : θ_min ≤ θ) (h2 : θ ≤ θ_max) (x : 𝒳) :
    -(negDisagree p hStar θ_max).indicator (fun _ ↦ (1 : ℝ)) x ≤
        signedDisagree p hStar θ x ∧
      signedDisagree p hStar θ x ≤
        (posDisagree p hStar θ_min).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hneg_nn := (indicator_one_mem_Icc (negDisagree p hStar θ_max) x).1
  have hpos_nn := (indicator_one_mem_Icc (posDisagree p hStar θ_min) x).1
  rcases Int.units_eq_one_or (topThreshRule p θ x) with ht | ht <;>
    rcases Int.units_eq_one_or (hStar x) with hs | hs
  · have h0 : signedDisagree p hStar θ x = 0 := by dsimp [signedDisagree]; rw [ht, hs]; norm_num
    rw [h0]; exact ⟨neg_nonpos.mpr hneg_nn, hpos_nn⟩
  · have hp : x ∈ posDisagree p hStar θ_min := posDisagree_anti p hStar h1 ⟨ht, hs⟩
    have h1' : signedDisagree p hStar θ x = 1 := by dsimp [signedDisagree]; rw [ht, hs]; norm_num
    rw [h1', Set.indicator_of_mem hp]; exact ⟨by linarith, le_rfl⟩
  · have hn : x ∈ negDisagree p hStar θ_max := negDisagree_mono p hStar h2 ⟨ht, hs⟩
    have hm1 : signedDisagree p hStar θ x = -1 := by dsimp [signedDisagree]; rw [ht, hs]; norm_num
    rw [hm1, Set.indicator_of_mem hn]; exact ⟨le_rfl, by linarith⟩
  · have h0 : signedDisagree p hStar θ x = 0 := by dsimp [signedDisagree]; rw [ht, hs]; norm_num
    rw [h0]; exact ⟨neg_nonpos.mpr hneg_nn, hpos_nn⟩

private lemma posDisagree_disjoint_negDisagree {𝒳 : Type*} (p : 𝒳 → ℝ) (hStar : 𝒳 → ℤˣ)
    (θ₁ θ₂ : WithTop ℝ) : Disjoint (posDisagree p hStar θ₁) (negDisagree p hStar θ₂) := by
  rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩
  rw [h1] at h2; exact absurd h2 (by decide)

private lemma intervalIntegral_sqrt_log_one_add_div_sq_le {q : ℝ} (hq : 0 ≤ q)
    {g : ℝ → ℝ} (hg_le : ∀ u ∈ Set.Ioc 0 (√q), g u ≤ √(Real.log (1 + q / u ^ 2)))
    (hg_int : IntervalIntegrable g volume 0 (√q)) :
    ∫ u in (0 : ℝ)..√q, g u ≤ √(2 + Real.log 2) * √q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp
  let D : ℝ := √q
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hq_pos
  have hD_sq : D ^ 2 = q := Real.sq_sqrt hq
  let c : ℝ := √(2 + Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 2 + Real.log 2 := Real.sq_sqrt (by linarith)
  let H : ℝ → ℝ := fun u ↦ c * u + (u * Real.log D - u * Real.log u) / c
  let H' : ℝ → ℝ := fun u ↦ c + (Real.log D - (Real.log u + 1)) / c
  have hcont : ContinuousOn H (Set.Icc 0 D) := ((continuous_const.mul continuous_id).add
    (((continuous_id.mul continuous_const).sub Real.continuous_mul_log).div_const c)).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo 0 D, HasDerivAt H (H' u) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun x ↦ c * x) c u := by simpa using (hasDerivAt_id u).const_mul c
    have h2 : HasDerivAt (fun x ↦ x * Real.log D) (Real.log D) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.log D)
    exact h1.add ((h2.sub (Real.hasDerivAt_mul_log hu.1.ne')).div_const c)
  have hH'_int : IntervalIntegrable H' volume 0 D := intervalIntegrable_const.add
    ((intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_log'.add
      intervalIntegrable_const)).div_const c)
  have hftc : ∫ u in (0 : ℝ)..D, H' u = c * D := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hD_pos.le hcont hderiv hH'_int]
    dsimp only [H]; simp only [mul_zero, zero_mul, sub_self, zero_div, add_zero, sub_zero]
  rw [← hftc, intervalIntegral.integral_of_le hD_pos.le, intervalIntegral.integral_of_le hD_pos.le]
  refine setIntegral_mono_ae_restrict hg_int.1 hH'_int.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · have hlog_le : Real.log (1 + q / D ^ 2) ≤ Real.log 2 := by
      rw [hD_sq, div_self hq_pos.ne']; norm_num
    have hnn : 0 ≤ c - 1 / c := by rw [sub_nonneg, div_le_iff₀ hc_pos, ← sq, hc_sq]; linarith
    have hle1 : √(Real.log 2) ≤ c - 1 / c := by
      rw [← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_
      rw [sub_sq, one_div, inv_pow, hc_sq, mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
      linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 + Real.log 2)]
    rw [show H' D = c - 1 / c from by dsimp [H']; ring]
    exact (hg_le D hu).trans ((Real.sqrt_le_sqrt hlog_le).trans hle1)
  · have hu0 : 0 < u := hu.1
    let t : ℝ := Real.log D - Real.log u
    have ht_pos : 0 < t := sub_pos.mpr (Real.log_lt_log hu0 hu_lt)
    have h1_lt : 1 < D / u := (one_lt_div hu0).mpr hu_lt
    have harg_le : 1 + q / u ^ 2 ≤ 2 * (D / u) ^ 2 := by rw [← hD_sq, ← div_pow]; nlinarith
    have hlog_le : Real.log (1 + q / u ^ 2) ≤ Real.log 2 + 2 * t := by
      refine (Real.log_le_log (by positivity) harg_le).trans_eq ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_div hD_pos.ne' hu0.ne']
      dsimp only [t]; ring
    have hH'_eq : H' u = (1 + Real.log 2 + t) / c := by
      dsimp only [H', t]
      rw [eq_div_iff hc_pos.ne', add_mul, div_mul_cancel₀ _ hc_pos.ne', ← sq, hc_sq]; ring
    have hsq_le : Real.log 2 + 2 * t ≤ H' u ^ 2 := by
      rw [hH'_eq, div_pow, le_div_iff₀ (sq_pos_of_pos hc_pos), hc_sq]
      nlinarith [sq_nonneg (1 - t)]
    exact (hg_le u hu).trans ((Real.sqrt_le_sqrt hlog_le).trans
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by rw [hH'_eq]; positivity))))

private lemma empiricalRademacherComplexity_excessDiff_le {𝒳 : Type*} (p : 𝒳 → ℝ)
    (hStar : 𝒳 → ℤˣ) {k : ℕ} (hk : 1 ≤ k) (S : Fin k → 𝒳 × ℤˣ)
    (Θ : Finset (WithTop ℝ)) (hΘ : Θ.Nonempty) :
    let θ_min := Θ.min' hΘ
    let θ_max := Θ.max' hΘ
    let q : ℝ :=
      (k : ℝ)⁻¹ *
          ∑ i : Fin k, (posDisagree p hStar θ_min).indicator (fun _ ↦ (1 : ℝ)) (S i).1 +
        (k : ℝ)⁻¹ *
          ∑ i : Fin k, (negDisagree p hStar θ_max).indicator (fun _ ↦ (1 : ℝ)) (S i).1
    empiricalRademacherComplexity
        ((fun θ ↦ excessDiff hStar (topThreshRule p θ)) '' (Θ : Set (WithTop ℝ))) S ≤
      (12 / √(k : ℝ)) * √(2 + Real.log 2) * √q := by
  classical
  intro θ_min θ_max q
  have hkne : NeZero k := ⟨by omega⟩
  let qPlus : ℝ :=
    (k : ℝ)⁻¹ * ∑ i : Fin k, (posDisagree p hStar θ_min).indicator (fun _ ↦ (1 : ℝ)) (S i).1
  let qMinus : ℝ :=
    (k : ℝ)⁻¹ * ∑ i : Fin k, (negDisagree p hStar θ_max).indicator (fun _ ↦ (1 : ℝ)) (S i).1
  have hq_nn : 0 ≤ q := add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun i _ ↦ (indicator_one_mem_Icc _ _).1))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun i _ ↦ (indicator_one_mem_Icc _ _).1))
  have ht_mem : ∀ θ ∈ Θ,
      -qMinus ≤ empSignedDisagree p hStar S θ ∧ empSignedDisagree p hStar S θ ≤ qPlus :=
    fun θ hθ ↦ by
      have hb := fun i : Fin k ↦ signedDisagree_bounds p hStar θ_min θ θ_max
        (Finset.min'_le Θ θ hθ) (Finset.le_max' Θ θ hθ) (S i).1
      have hneg : -qMinus = (k : ℝ)⁻¹ * ∑ i : Fin k,
          -(negDisagree p hStar θ_max).indicator (fun _ ↦ (1 : ℝ)) (S i).1 := by
        dsimp only [qMinus]; rw [Finset.sum_neg_distrib, mul_neg]
      dsimp only [empSignedDisagree, qPlus]; rw [hneg]
      exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hb i).1)
        (inv_nonneg.mpr (Nat.cast_nonneg k)),
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hb i).2)
        (inv_nonneg.mpr (Nat.cast_nonneg k))⟩
  let ℱ : Finset ((𝒳 × ℤˣ) → ℝ) := Θ.image (fun θ ↦ excessDiff hStar (topThreshRule p θ))
  have hℱ_coe : (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) =
      (fun θ ↦ excessDiff hStar (topThreshRule p θ)) '' (Θ : Set (WithTop ℝ)) := Finset.coe_image
  have hdiam : ∀ g₁ ∈ ℱ, ∀ g₂ ∈ ℱ, empiricalL2Dist S g₁ g₂ ≤ √q := by
    rintro g₁ hg₁ g₂ hg₂
    obtain ⟨θ₁, hθ₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨θ₂, hθ₂, rfl⟩ := Finset.mem_image.mp hg₂
    rw [← Real.sqrt_sq (empiricalL2Dist_nonneg S _ _), empiricalL2Dist_excessDiff_sq]
    refine Real.sqrt_le_sqrt ?_
    rw [abs_sub_le_iff]; constructor <;> linarith [ht_mem θ₁ hθ₁, ht_mem θ₂ hθ₂]
  have hℱ_ne : ℱ.Nonempty := hΘ.image _
  have hrad := empiricalRademacherComplexity_finset_le_dudleyEntropyIntegral S hℱ_ne
    (Real.sqrt_nonneg q) hdiam
  rw [Fintype.card_fin, hℱ_coe] at hrad
  refine hrad.trans ?_; rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [dudleyEntropyIntegral_eq_intervalIntegral (Real.sqrt_nonneg q)]
  refine intervalIntegral_sqrt_log_one_add_div_sq_le hq_nn (fun u hu ↦ ?_) ?_
  · have hu0 : 0 < u := hu.1
    let w : ℝ := u ^ 2
    have hw_pos : 0 < w := sq_pos_of_pos hu0
    let N : ℕ := Nat.floor (q / w) + 1
    let bucket : WithTop ℝ → Fin N := fun θ ↦
      ⟨min (Nat.floor ((empSignedDisagree p hStar S θ + qMinus) / w)) (N - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos)⟩
    have hbucket_val : ∀ θ ∈ Θ,
        (bucket θ : ℕ) = Nat.floor ((empSignedDisagree p hStar S θ + qMinus) / w) := fun θ hθ ↦
      min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right
        (by dsimp only [q]; linarith [(ht_mem θ hθ).2]) hw_pos.le))
    choose rep hrep_mem hrep_eq using fun m (hm : m ∈ Θ.image bucket) ↦ Finset.mem_image.mp hm
    let f : WithTop ℝ → (𝒳 × ℤˣ) → ℝ := fun θ ↦ excessDiff hStar (topThreshRule p θ)
    let C : Finset (EmpiricalL2 S) :=
      (Θ.image bucket).attach.image fun m ↦ toEmpiricalL2 S (f (rep m.1 m.2))
    have hC_sub : (C : Set (EmpiricalL2 S)) ⊆
        toEmpiricalL2 S '' (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) := by
      rintro y hy; obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨f (rep m hm), Finset.mem_coe.mpr (Finset.mem_image_of_mem f (hrep_mem m hm)), rfl⟩
    have hC_cov : Metric.IsCover (Real.toNNReal u)
        (toEmpiricalL2 S '' (ℱ : Set ((𝒳 × ℤˣ) → ℝ))) (C : Set (EmpiricalL2 S)) := by
      rintro x ⟨g, hg, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      have hm : bucket θ ∈ Θ.image bucket := Finset.mem_image_of_mem bucket hθ
      let θ' := rep (bucket θ) hm
      refine ⟨toEmpiricalL2 S (f θ'), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨bucket θ, hm⟩)), ?_⟩
      change edist (toEmpiricalL2 S (f θ)) (toEmpiricalL2 S (f θ')) ≤ (Real.toNNReal u : ℝ≥0∞)
      rw [edist_dist, dist_toEmpiricalL2, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal u hu0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.sqrt_sq (empiricalL2Dist_nonneg S _ _), empiricalL2Dist_excessDiff_sq,
        ← Real.sqrt_sq hu0.le]
      refine Real.sqrt_le_sqrt ?_
      have heq_b : (bucket θ : ℕ) = (bucket θ' : ℕ) :=
        congrArg Fin.val (hrep_eq (bucket θ) hm).symm
      rw [hbucket_val θ hθ, hbucket_val θ' (hrep_mem _ hm)] at heq_b
      have hnum1 : 0 ≤ empSignedDisagree p hStar S θ + qMinus := by linarith [(ht_mem θ hθ).1]
      have hnum2 : 0 ≤ empSignedDisagree p hStar S θ' + qMinus := by
        linarith [(ht_mem θ' (hrep_mem _ hm)).1]
      have hlo1 := Nat.floor_le (div_nonneg hnum1 hw_pos.le)
      have hhi1 := Nat.lt_floor_add_one ((empSignedDisagree p hStar S θ + qMinus) / w)
      have hlo2 := Nat.floor_le (div_nonneg hnum2 hw_pos.le)
      have hhi2 := Nat.lt_floor_add_one ((empSignedDisagree p hStar S θ' + qMinus) / w)
      rw [← heq_b] at hlo2 hhi2
      have hdiff : |(empSignedDisagree p hStar S θ - empSignedDisagree p hStar S θ') / w| ≤ 1 := by
        rw [show (empSignedDisagree p hStar S θ - empSignedDisagree p hStar S θ') / w =
            (empSignedDisagree p hStar S θ + qMinus) / w -
              (empSignedDisagree p hStar S θ' + qMinus) / w from by ring, abs_sub_le_iff]
        constructor <;> linarith
      rw [abs_div, abs_of_pos hw_pos] at hdiff
      exact (div_le_one hw_pos).mp hdiff
    have hcov_le : Metric.coveringNumber (Real.toNNReal u)
        (toEmpiricalL2 S '' (ℱ : Set ((𝒳 × ℤˣ) → ℝ))) ≤ (N : ℕ∞) :=
      (hC_cov.coveringNumber_le_encard hC_sub).trans (by
        rw [Set.encard_coe_eq_coe_finsetCard]; norm_cast
        exact Finset.card_image_le.trans (Finset.card_attach.le.trans
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))))
    have hcov_ne : Metric.coveringNumber (Real.toNNReal u)
        (toEmpiricalL2 S '' (ℱ : Set ((𝒳 × ℤˣ) → ℝ))) ≠ ⊤ :=
      (hcov_le.trans_lt (ENat.natCast_lt_top N)).ne
    have htoNat_pos : (0 : ℝ) < ((Metric.coveringNumber (Real.toNNReal u)
        (toEmpiricalL2 S '' (ℱ : Set ((𝒳 × ℤˣ) → ℝ)))).toNat : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦
        (Metric.coveringNumber_pos_iff.mpr (hℱ_ne.to_set.image _)).ne'
          ((ENat.natCast_toNat hcov_ne).symm.trans (by simp [h0])))
    have htoNat_le : ((Metric.coveringNumber (Real.toNNReal u)
        (toEmpiricalL2 S '' (ℱ : Set ((𝒳 × ℤˣ) → ℝ)))).toNat : ℝ) ≤ 1 + q / u ^ 2 := by
      have h1 : ((Metric.coveringNumber (Real.toNNReal u)
          (toEmpiricalL2 S '' (ℱ : Set ((𝒳 × ℤˣ) → ℝ)))).toNat : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (ENat.toNat_le_toNat hcov_le (ENat.natCast_ne_top N)).trans_eq
          (ENat.toNat_natCast N)
      have h2 : (N : ℝ) ≤ 1 + q / u ^ 2 := by
        dsimp only [N, w]; push_cast; linarith [Nat.floor_le (div_nonneg hq_nn hw_pos.le)]
      exact h1.trans h2
    rw [← hℱ_coe]; exact Real.sqrt_le_sqrt (Real.log_le_log htoNat_pos htoNat_le)
  · rw [← hℱ_coe]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.sqrt_nonneg q)).mpr
      (integrableOn_dudleyEntropyIntegrand_of_finite
        (ℱ.finite_toSet.image (toEmpiricalL2 S)) (√q))

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hQ_meas : Measurable Q) (hQ_nn : ∀ ω, 0 ≤ Q ω)
    (hQ_le : ∀ ω, Q ω ≤ 1) : ∫ ω, √(Q ω) ∂μ ≤ √(∫ ω, Q ω ∂μ) := by
  let f : Ω → ℝ := fun ω ↦ √(Q ω)
  have hf_int : Integrable f μ := Integrable.of_bound hQ_meas.sqrt.aestronglyMeasurable 1
    (ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hQ_le ω))
  have hQ_int : Integrable Q μ := Integrable.of_bound hQ_meas.aestronglyMeasurable 1
    (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hQ_nn ω)]; exact hQ_le ω)
  let m : ℝ := ∫ ω, f ω ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun ω ↦ Real.sqrt_nonneg _
  have hvar : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂μ = ∫ ω, Q ω ∂μ - m ^ 2 := by
    have hfun : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (Q ω - 2 * m * f ω) + m ^ 2 := by
      ext ω; dsimp only [f]; rw [sub_sq, Real.sq_sqrt (hQ_nn ω)]; ring
    have hsub_int : Integrable (fun ω ↦ Q ω - 2 * m * f ω) μ :=
      hQ_int.sub (hf_int.const_mul (2 * m))
    rw [hfun, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hQ_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change ∫ ω, Q ω ∂μ - 2 * m * m + m ^ 2 = ∫ ω, Q ω ∂μ - m ^ 2; ring
  have hm2_le : m ^ 2 ≤ ∫ ω, Q ω ∂μ := by linarith
  change m ≤ √(∫ ω, Q ω ∂μ)
  rw [← Real.sqrt_sq hm_nn]; exact Real.sqrt_le_sqrt hm2_le

/-- Localized population Rademacher complexity bound for excess-risk differences over any nonempty
finite subset `Θ : Finset (WithTop ℝ)` of `thresholdClass p` whose disagreement variance relative
to `hStar` is bounded by `s`. -/
theorem populationRademacherComplexity_excessDiff_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (p : 𝒳 → ℝ) (hp : Measurable p)
    {hStar : 𝒳 → ℤˣ} (hhStar : Measurable hStar) {k : ℕ} (hk : 1 ≤ k)
    (Θ : Finset (WithTop ℝ)) (hΘ : Θ.Nonempty) {s : ℝ} (hs : 0 ≤ s)
    (hvar : ∀ θ ∈ Θ, ∫ z, excessDiff hStar (topThreshRule p θ) z ^ 2 ∂P ≤ s) :
    populationRademacherComplexity (Fin k) P
        ((fun θ ↦ excessDiff hStar (topThreshRule p θ)) '' (Θ : Set (WithTop ℝ))) ≤
      28 * √(s / k) := by
  classical
  have hkne : NeZero k := ⟨by omega⟩
  let θ_min := Θ.min' hΘ
  let θ_max := Θ.max' hΘ
  let indPos : (𝒳 × ℤˣ) → ℝ :=
    fun z ↦ (posDisagree p hStar θ_min).indicator (fun _ ↦ (1 : ℝ)) z.1
  let indNeg : (𝒳 × ℤˣ) → ℝ :=
    fun z ↦ (negDisagree p hStar θ_max).indicator (fun _ ↦ (1 : ℝ)) z.1
  have hindPos_meas : Measurable indPos := by
    have h1 : MeasurableSet {z : 𝒳 × ℤˣ | topThreshRule p θ_min z.1 = 1} :=
      (measurable_units_int_iff (fun z : 𝒳 × ℤˣ ↦ topThreshRule p θ_min z.1)).mp
        ((measurable_topThreshRule hp θ_min).comp measurable_fst)
    have h2 : MeasurableSet {z : 𝒳 × ℤˣ | hStar z.1 = -1} := by
      convert ((measurable_units_int_iff (fun z : 𝒳 × ℤˣ ↦ hStar z.1)).mp
        (hhStar.comp measurable_fst)).compl using 1
      ext z; rcases Int.units_eq_one_or (hStar z.1) with h | h <;> simp [h]
    exact measurable_const.indicator (h1.inter h2)
  have hindNeg_meas : Measurable indNeg := by
    have h1 : MeasurableSet {z : 𝒳 × ℤˣ | topThreshRule p θ_max z.1 = -1} := by
      convert ((measurable_units_int_iff (fun z : 𝒳 × ℤˣ ↦ topThreshRule p θ_max z.1)).mp
        ((measurable_topThreshRule hp θ_max).comp measurable_fst)).compl using 1
      ext z; rcases Int.units_eq_one_or (topThreshRule p θ_max z.1) with h | h <;> simp [h]
    have h2 : MeasurableSet {z : 𝒳 × ℤˣ | hStar z.1 = 1} :=
      (measurable_units_int_iff (fun z : 𝒳 × ℤˣ ↦ hStar z.1)).mp (hhStar.comp measurable_fst)
    exact measurable_const.indicator (h1.inter h2)
  have hindPos_int : Integrable indPos P :=
    Integrable.of_bound hindPos_meas.aestronglyMeasurable 1 (ae_of_all P fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_one_mem_Icc _ _).1]
      exact (indicator_one_mem_Icc _ _).2)
  have hindNeg_int : Integrable indNeg P :=
    Integrable.of_bound hindNeg_meas.aestronglyMeasurable 1 (ae_of_all P fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_one_mem_Icc _ _).1]
      exact (indicator_one_mem_Icc _ _).2)
  let Q : (Fin k → 𝒳 × ℤˣ) → ℝ := fun S ↦
    empiricalExpectation S indPos + empiricalExpectation S indNeg
  have hQ_meas : Measurable Q :=
    (measurable_empiricalExpectation hindPos_meas).add
      (measurable_empiricalExpectation hindNeg_meas)
  have hQ_nn : ∀ S, 0 ≤ Q S := fun S ↦ add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ (indicator_one_mem_Icc _ _).1))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ (indicator_one_mem_Icc _ _).1))
  have hQ_le : ∀ S, Q S ≤ 1 := fun S ↦ by
    dsimp [Q]; rw [← empiricalExpectation_add]
    refine (empiricalExpectation_mono fun i ↦ ?_).trans_eq (empiricalExpectation_const S 1)
    dsimp [indPos, indNeg]
    by_cases hp1 : (S i).1 ∈ posDisagree p hStar θ_min
    · rw [Set.indicator_of_mem hp1, Set.indicator_of_notMem
        (Set.disjoint_left.mp (posDisagree_disjoint_negDisagree p hStar θ_min θ_max) hp1)]
      norm_num
    · rw [Set.indicator_of_notMem hp1, zero_add]; exact (indicator_one_mem_Icc _ _).2
  have hEQ_le : ∫ S, Q S ∂(Measure.pi fun _ : Fin k ↦ P) ≤ 2 * s := by
    have hi1 := integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ P) i).map_eq) hindPos_int
    have hi2 := integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ P) i).map_eq) hindNeg_int
    dsimp only [Q]
    rw [integral_add hi1 hi2, integral_empiricalExpectation_pi hindPos_int,
      integral_empiricalExpectation_pi hindNeg_int]
    have hsq_int : ∀ θ, Integrable (fun z ↦ excessDiff hStar (topThreshRule p θ) z ^ 2) P :=
      fun θ ↦ Integrable.of_bound ((measurable_excessDiff hhStar
        (measurable_topThreshRule hp θ)).pow_const 2).aestronglyMeasurable 1
        (ae_of_all P fun z ↦ by rw [Real.norm_eq_abs, excessDiff_sq_eq]; split_ifs <;> norm_num)
    have hle1 : ∫ z, indPos z ∂P ≤ s := by
      refine (integral_mono hindPos_int (hsq_int θ_min) fun z ↦ ?_).trans
        (hvar θ_min (Finset.min'_mem Θ hΘ))
      rw [excessDiff_sq_eq]; dsimp [indPos]
      by_cases h1 : z.1 ∈ posDisagree p hStar θ_min
      · simp [h1, show topThreshRule p θ_min z.1 ≠ hStar z.1 from by rw [h1.1, h1.2]; decide]
      · rw [Set.indicator_of_notMem h1]; split_ifs <;> norm_num
    have hle2 : ∫ z, indNeg z ∂P ≤ s := by
      refine (integral_mono hindNeg_int (hsq_int θ_max) fun z ↦ ?_).trans
        (hvar θ_max (Finset.max'_mem Θ hΘ))
      rw [excessDiff_sq_eq]; dsimp [indNeg]
      by_cases h1 : z.1 ∈ negDisagree p hStar θ_max
      · simp [h1, show topThreshRule p θ_max z.1 ≠ hStar z.1 from by rw [h1.1, h1.2]; decide]
      · rw [Set.indicator_of_notMem h1]; split_ifs <;> norm_num
    linarith
  let ℱ : Finset ((𝒳 × ℤˣ) → ℝ) := Θ.image (fun θ ↦ excessDiff hStar (topThreshRule p θ))
  have hℱ_coe : (ℱ : Set ((𝒳 × ℤˣ) → ℝ)) =
      (fun θ ↦ excessDiff hStar (topThreshRule p θ)) '' (Θ : Set (WithTop ℝ)) := Finset.coe_image
  have hmℱ : ∀ g ∈ ℱ, Measurable g := fun g hg ↦ by
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp hg
    exact measurable_excessDiff hhStar (measurable_topThreshRule hp θ)
  have hiℱ : ∀ g ∈ ℱ, Integrable g P := fun g hg ↦ by
    obtain ⟨θ, _, rfl⟩ := Finset.mem_image.mp hg
    exact integrable_excessDiff P hhStar (measurable_topThreshRule hp θ)
  have hsqrt_int : Integrable (fun S ↦ (12 / √(k : ℝ)) * √(2 + Real.log 2) * √(Q S))
      (Measure.pi fun _ : Fin k ↦ P) :=
    (Integrable.of_bound hQ_meas.sqrt.aestronglyMeasurable 1 (ae_of_all _ fun S ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hQ_le S))).const_mul _
  rw [← hℱ_coe, populationRademacherComplexity_def]
  have hint_mono := integral_mono (integrable_empiricalRademacherComplexity_finset P hmℱ hiℱ)
    hsqrt_int fun S ↦ by
      rw [hℱ_coe]
      simpa [Q, empiricalExpectation_def, Fintype.card_fin] using
        empiricalRademacherComplexity_excessDiff_le p hStar hk S Θ hΘ
  rw [integral_const_mul] at hint_mono
  have hstep := hint_mono.trans (mul_le_mul_of_nonneg_left
    ((integral_sqrt_le_sqrt_integral hQ_meas hQ_nn hQ_le).trans (Real.sqrt_le_sqrt hEQ_le))
    (by positivity))
  refine hstep.trans ?_
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [← Real.sqrt_sq
      (by positivity : (0 : ℝ) ≤ 12 / √(k : ℝ) * √(2 + Real.log 2) * √(2 * s)),
    ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 28 * √(s / k))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    show (12 ^ 2 / (k : ℝ)) * (2 + Real.log 2) * (2 * s) =
      288 * (s / (k : ℝ) * (2 + Real.log 2)) by ring]
  have hlog2 : Real.log 2 ≤ 0.72 := by
    have h1 : Real.log (15 / 14 : ℝ) ≤ 1 / 14 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 14)]
    have h2 : Real.log (2 * (14 / 15 : ℝ) ^ 10) ≤ 2 * (14 / 15 : ℝ) ^ 10 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hpow : Real.log (2 : ℝ) =
        10 * Real.log (15 / 14 : ℝ) + Real.log (2 * (14 / 15 : ℝ) ^ 10) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (14 / 15 : ℝ) = (15 / 14 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    linarith
  have hdiv : s / (k : ℝ) * (2 + Real.log 2) ≤ s / (k : ℝ) * 2.72 :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hs hk_pos.le)
  nlinarith [div_nonneg hs hk_pos.le]

end ExcessDiffAndChaining

end

end Papers.arxiv_2608_06363
