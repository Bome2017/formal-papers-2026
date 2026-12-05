module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Papers.arxiv_2609_40077.TreeHistory

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Exogenous Tree-Growth Laws, Total Variation, and Affine Forecasts

This module formalizes exogenous tree-growth laws `P`, induced finite-horizon path probability
measures, conditional total-variation model error `\mathcal{E}_n(P, Q)`, and deterministic affine
attachment forecasts (including the uniform--preferential attachment mixture family) from
Sections 1--2 of Gałązka and Wdowicka, *Robust and Learned Online Matching in Growing Trees*
(`arXiv:2609.40077v1`), linking directly to canonical `PaperLib` finite probability
distributions (`ProbabilityTheory.IsProbDist`, `PMF`, `ProbabilityTheory.finTvDist`) and
`Mathlib`'s `MeasureTheory.tvDist`.

## Main declarations

* `Papers.arxiv_2609_40077.GrowthLaw`: exogenous conditional parent distribution law.
* `Papers.arxiv_2609_40077.GrowthLaw.histProb`,
  `Papers.arxiv_2609_40077.GrowthLaw.expect`, `Papers.arxiv_2609_40077.GrowthLaw.prob`:
  path probabilities, finite-horizon expectations `\mathbb{E}_P[f(\mathcal{H}_t)]`, and event
  probabilities `\Pr_P(E)`.
* `Papers.arxiv_2609_40077.GrowthLaw.isProbDist_parentProb`,
  `Papers.arxiv_2609_40077.GrowthLaw.parentPMF`,
  `Papers.arxiv_2609_40077.GrowthLaw.isProbDist_histProb`,
  `Papers.arxiv_2609_40077.GrowthLaw.histPMF`,
  `Papers.arxiv_2609_40077.finTvDist_parentPMF_eq_half_tvDist`: bridges to canonical
  `ProbabilityTheory.IsProbDist`, `PMF`, and `MeasureTheory.tvDist`.
* `Papers.arxiv_2609_40077.abs_sum_mul_sub_le_finTvDist`,
  `Papers.arxiv_2609_40077.cumTVError`: unit-span expectation difference bound in terms of
  `ProbabilityTheory.finTvDist` and cumulative expected conditional total-variation error
  `\mathcal{E}_n(P, Q)`.
* `Papers.arxiv_2609_40077.AffineForecast`, `Papers.arxiv_2609_40077.mixtureScheduleForecast`,
  `Papers.arxiv_2609_40077.mixtureForecast`, `Papers.arxiv_2609_40077.mixtureLaw`:
  deterministic affine attachment forecasts and uniform--preferential attachment mixtures.

## Source correspondence

* `\label{eq:intro-error}` (Section 1): `cumTVError` with `ProbabilityTheory.finTvDist`.
* `\label{sec:model}` (Section 2): `GrowthLaw`, `histProb`, `expect`, `prob`.
* `\label{def:affine}` (Definition 2.1): `AffineForecast`, `AffineForecast.kernel`,
  `AffineForecast.toGrowthLaw`.
* `\label{eq:mixture}` (Section 2): `mixtureScheduleForecast`, `mixtureForecast`, `mixtureLaw`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Exogenous growth laws, `IsProbDist`/`PMF` bridges, and finite-horizon expectations -/

/-- An exogenous tree-growth law specifying for each time `t` and observed history
`h : TreeHistory t` the conditional parent probability distribution `parentProb t h : Fin t → ℝ`. -/
structure GrowthLaw where
  /-- Conditional probability that vertex `t + 1` attaches to parent `v : Fin t` given `h`. -/
  parentProb : ∀ (t : ℕ), TreeHistory t → Fin t → ℝ
  /-- Conditional parent probabilities are nonnegative for `2 ≤ t`. -/
  parentProb_nonneg : ∀ {t : ℕ}, 2 ≤ t → ∀ (h : TreeHistory t) (v : Fin t), 0 ≤ parentProb t h v
  /-- Conditional parent probabilities sum to `1` for `2 ≤ t`. -/
  sum_parentProb : ∀ {t : ℕ}, 2 ≤ t → ∀ (h : TreeHistory t), ∑ v : Fin t, parentProb t h v = 1

/-- Induced path probability of observing history `h : TreeHistory t` under `P : GrowthLaw`. -/
def GrowthLaw.histProb (P : GrowthLaw) : ∀ {t : ℕ}, TreeHistory t → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | 2, _ => 1
  | s + 3, (h, p) => P.histProb h * P.parentProb (s + 2) h p

/-- Finite-horizon expectation `\mathbb{E}_P[f(\mathcal{H}_t)]` under `P : GrowthLaw`. -/
noncomputable def GrowthLaw.expect (P : GrowthLaw) {t : ℕ} (f : TreeHistory t → ℝ) : ℝ :=
  ∑ h : TreeHistory t, P.histProb h * f h

/-- Finite-horizon event probability `\Pr_P(E)` under `P : GrowthLaw`. -/
noncomputable def GrowthLaw.prob (P : GrowthLaw) {t : ℕ} (E : Set (TreeHistory t)) : ℝ :=
  ∑ h : TreeHistory t, by classical exact if h ∈ E then P.histProb h else 0

theorem GrowthLaw.parentProb_le_one (P : GrowthLaw) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) (v : Fin t) : P.parentProb t h v ≤ 1 := by
  rw [← P.sum_parentProb ht h]
  exact Finset.single_le_sum (fun u _ ↦ P.parentProb_nonneg ht h u) (Finset.mem_univ v)

/-- The conditional parent probabilities `P.parentProb t h` form a canonical `IsProbDist` for
`2 ≤ t`. -/
theorem GrowthLaw.isProbDist_parentProb (P : GrowthLaw) {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    ProbabilityTheory.IsProbDist (P.parentProb t h) :=
  ⟨P.parentProb_nonneg ht h, P.sum_parentProb ht h⟩

/-- Canonical `PMF (Fin t)` induced by the conditional parent distribution `P.parentProb t h`. -/
noncomputable def GrowthLaw.parentPMF (P : GrowthLaw) {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    PMF (Fin t) :=
  (P.isProbDist_parentProb ht h).toPMF

theorem GrowthLaw.parentPMF_def (P : GrowthLaw) {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    P.parentPMF ht h = (P.isProbDist_parentProb ht h).toPMF := by
  unfold GrowthLaw.parentPMF; rfl

@[simp]
theorem GrowthLaw.toProbDist_parentPMF (P : GrowthLaw) {t : ℕ} (ht : 2 ≤ t) (h : TreeHistory t) :
    (P.parentPMF ht h).toProbDist = P.parentProb t h :=
  (P.isProbDist_parentProb ht h).toProbDist_toPMF

theorem histProb_init (P : GrowthLaw) : P.histProb initHistory = 1 := by
  rfl

@[simp] theorem histProb_two (P : GrowthLaw) (h : TreeHistory 2) : P.histProb h = 1 := by
  rw [treeHistory_two_eq_initHistory h]; exact histProb_init P

@[simp]
theorem histProb_extendHistory {t : ℕ} (ht : 2 ≤ t) (P : GrowthLaw)
    (h : TreeHistory t) (p : Fin t) :
    P.histProb (extendHistory h p) = P.histProb h * P.parentProb t h p := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht)).elim
    | succ t => cases t <;> rfl

/-- Path probabilities under a growth law are nonnegative. -/
theorem histProb_nonneg {t : ℕ} (P : GrowthLaw) (h : TreeHistory t) : 0 ≤ P.histProb h := by
  induction t with
  | zero => exact zero_le_one
  | succ t ih => cases t with
    | zero => exact zero_le_one
    | succ t => cases t with
      | zero => exact zero_le_one
      | succ s =>
        rcases h with ⟨h', p⟩
        exact mul_nonneg (ih h') (P.parentProb_nonneg (by omega) h' p)

/-- Path probabilities over `TreeHistory t` sum to `1`. -/
@[simp]
theorem sum_histProb {t : ℕ} (P : GrowthLaw) : ∑ h : TreeHistory t, P.histProb h = 1 := by
  induction t with
  | zero => change ∑ _ : PUnit.{1}, (1 : ℝ) = 1; simp
  | succ t ih => cases t with
    | zero => change ∑ _ : PUnit.{1}, (1 : ℝ) = 1; simp
    | succ t => cases t with
      | zero => change ∑ _ : PUnit.{1}, (1 : ℝ) = 1; simp
      | succ s =>
        rw [Fintype.sum_equiv (treeHistorySuccEquiv (by omega : 2 ≤ s + 2)) _
          (fun hp ↦ P.histProb (extendHistory hp.1 hp.2))
          (fun h ↦ by simp only [treeHistorySuccEquiv_apply, extendHistory_prevHistory_lastParent])]
        simp_rw [histProb_extendHistory (by omega : 2 ≤ s + 2)]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, P.sum_parentProb (by omega : 2 ≤ s + 2), mul_one]
        exact ih

/-- The path distribution `P.histProb` on `TreeHistory t` forms a canonical `IsProbDist`. -/
theorem GrowthLaw.isProbDist_histProb (P : GrowthLaw) (t : ℕ) :
    ProbabilityTheory.IsProbDist (P.histProb (t := t)) :=
  ⟨fun h ↦ histProb_nonneg P h, sum_histProb P⟩

/-- Canonical `PMF (TreeHistory t)` induced by `P : GrowthLaw`. -/
noncomputable def GrowthLaw.histPMF (P : GrowthLaw) (t : ℕ) : PMF (TreeHistory t) :=
  (P.isProbDist_histProb t).toPMF

theorem GrowthLaw.histPMF_def (P : GrowthLaw) (t : ℕ) :
    P.histPMF t = (P.isProbDist_histProb t).toPMF := by
  unfold GrowthLaw.histPMF; rfl

@[simp]
theorem GrowthLaw.toProbDist_histPMF (P : GrowthLaw) (t : ℕ) :
    (P.histPMF t).toProbDist = P.histProb :=
  (P.isProbDist_histProb t).toProbDist_toPMF

theorem expect_def (P : GrowthLaw) {t : ℕ} (f : TreeHistory t → ℝ) :
    P.expect f = ∑ h : TreeHistory t, P.histProb h * f h := by
  unfold GrowthLaw.expect; rfl

@[simp] theorem expect_const (P : GrowthLaw) {t : ℕ} (c : ℝ) :
    P.expect (fun _ : TreeHistory t ↦ c) = c := by simp [expect_def, ← Finset.sum_mul]

/-- The expectation of the identically zero function under any growth law is `0`. -/
theorem expect_zero (P : GrowthLaw) {t : ℕ} :
    P.expect (fun _ : TreeHistory t ↦ (0 : ℝ)) = 0 := expect_const P 0

@[simp]
theorem expect_two (P : GrowthLaw) (f : TreeHistory 2 → ℝ) : P.expect f = f initHistory := by
  unfold GrowthLaw.expect
  have huniv : (Finset.univ : Finset (TreeHistory 2)) = {initHistory} := by
    ext h
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact treeHistory_two_eq_initHistory h
  rw [huniv, Finset.sum_singleton, histProb_init, one_mul]

theorem expect_add (P : GrowthLaw) {t : ℕ} (f g : TreeHistory t → ℝ) :
    P.expect (fun h ↦ f h + g h) = P.expect f + P.expect g := by
  simp only [expect_def, mul_add, Finset.sum_add_distrib]

theorem expect_sub (P : GrowthLaw) {t : ℕ} (f g : TreeHistory t → ℝ) :
    P.expect (fun h ↦ f h - g h) = P.expect f - P.expect g := by
  simp only [expect_def, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul (P : GrowthLaw) {t : ℕ} (c : ℝ) (f : TreeHistory t → ℝ) :
    P.expect (fun h ↦ c * f h) = c * P.expect f := by
  simp only [expect_def, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem expect_mul_const (P : GrowthLaw) {t : ℕ} (f : TreeHistory t → ℝ) (c : ℝ) :
    P.expect (fun h ↦ f h * c) = P.expect f * c := by
  simp only [expect_def, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem expect_sum {ι : Type*} (P : GrowthLaw) {t : ℕ} (s : Finset ι)
    (f : ι → TreeHistory t → ℝ) :
    P.expect (fun h ↦ ∑ i ∈ s, f i h) = ∑ i ∈ s, P.expect (f i) := by
  simp only [expect_def, Finset.mul_sum]; exact Finset.sum_comm

theorem expect_nonneg (P : GrowthLaw) {t : ℕ} {f : TreeHistory t → ℝ}
    (hf : ∀ h, 0 ≤ f h) : 0 ≤ P.expect f :=
  Finset.sum_nonneg (fun h _ ↦ mul_nonneg (histProb_nonneg P h) (hf h))

theorem expect_mono (P : GrowthLaw) {t : ℕ} {f g : TreeHistory t → ℝ}
    (hfg : ∀ h, f h ≤ g h) : P.expect f ≤ P.expect g :=
  Finset.sum_le_sum (fun h _ ↦ mul_le_mul_of_nonneg_left (hfg h) (histProb_nonneg P h))

theorem abs_expect_le (P : GrowthLaw) {t : ℕ} (f : TreeHistory t → ℝ) :
    |P.expect f| ≤ P.expect (fun h ↦ |f h|) := by
  unfold GrowthLaw.expect
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun h _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (histProb_nonneg P h)]

/-- Tower property for one-step conditional expectation under `P : GrowthLaw`. -/
theorem expect_succ {t : ℕ} (ht : 2 ≤ t) (P : GrowthLaw) (f : TreeHistory (t + 1) → ℝ) :
    P.expect f = P.expect (fun h : TreeHistory t ↦
      ∑ p : Fin t, P.parentProb t h p * f (extendHistory h p)) := by
  unfold GrowthLaw.expect
  rw [Fintype.sum_equiv (treeHistorySuccEquiv ht) _
    (fun hp ↦ P.histProb (extendHistory hp.1 hp.2) * f (extendHistory hp.1 hp.2)) ?_]
  · simp_rw [histProb_extendHistory ht]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun h _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ ↦ by ring)
  · intro h
    simp only [treeHistorySuccEquiv_apply, extendHistory_prevHistory_lastParent ht]

/-- Marginal consistency of `P.expect` with history truncation from time `t` to `k ≤ t`. -/
theorem expect_comp_truncateHistory {k t : ℕ} (hkt : k ≤ t) (P : GrowthLaw)
    (f : TreeHistory k → ℝ) :
    P.expect (fun h : TreeHistory t ↦ f (truncateHistory k hkt h)) = P.expect f := by
  induction t with
  | zero => have hk0 : k = 0 := Nat.le_zero.mp hkt; subst hk0; simp
  | succ t ih =>
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · simp
    · have hkt' : k ≤ t := Nat.le_of_lt_succ hlt
      by_cases ht2 : 2 ≤ t
      · rw [expect_succ ht2]
        simp_rw [truncateHistory_extendHistory hkt', ← Finset.sum_mul,
          P.sum_parentProb ht2, one_mul]
        exact ih hkt'
      · have hle : t ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge ht2)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
        · have hk0 : k = 0 := Nat.le_zero.mp hkt'; subst hk0; rfl
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkt' with rfl | rfl <;> rfl

theorem GrowthLaw.prob_def (P : GrowthLaw) {t : ℕ} (E : Set (TreeHistory t)) :
    P.prob E = ∑ h : TreeHistory t, by classical exact if h ∈ E then P.histProb h else 0 := by
  unfold GrowthLaw.prob; rfl

theorem GrowthLaw.prob_eq_expect (P : GrowthLaw) {t : ℕ} (E : Set (TreeHistory t)) :
    P.prob E = P.expect (fun h ↦ by classical exact if h ∈ E then 1 else 0) := by
  rw [GrowthLaw.prob_def, expect_def]
  refine Finset.sum_congr rfl (fun h _ ↦ ?_)
  by_cases hmem : h ∈ E <;> simp [hmem]

/-- Equivalence between `P.prob E` and the real-valued `PMF.toMeasure` of `(P.histPMF t)` on
any measurable space making singletons measurable. -/
theorem GrowthLaw.prob_eq_toMeasure (P : GrowthLaw) {t : ℕ}
    [MeasurableSpace (TreeHistory t)] [MeasurableSingletonClass (TreeHistory t)]
    (E : Set (TreeHistory t)) :
    P.prob E = ((P.histPMF t).toMeasure E).toReal := by
  classical
  rw [GrowthLaw.prob_def, PMF.toMeasure_apply_fintype (P.histPMF t) E]
  have hsum :
      (∑ h : TreeHistory t, Set.indicator E (fun a ↦ (P.histPMF t) a) h) =
        ∑ h : TreeHistory t, ENNReal.ofReal (if h ∈ E then P.histProb h else 0) := by
    refine Finset.sum_congr rfl (fun h _ ↦ ?_)
    by_cases hmem : h ∈ E
    · simp only [Set.indicator_of_mem hmem, hmem, ↓reduceIte, GrowthLaw.histPMF_def,
        ProbabilityTheory.IsProbDist.toPMF_apply]
    · simp only [Set.indicator_of_notMem hmem, hmem, ↓reduceIte, ENNReal.ofReal_zero]
  rw [hsum, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl (fun h _ ↦ ?_)
  rw [ENNReal.toReal_ofReal (by split_ifs <;> [exact histProb_nonneg P h; exact le_rfl])]

theorem GrowthLaw.prob_nonneg (P : GrowthLaw) {t : ℕ} (E : Set (TreeHistory t)) : 0 ≤ P.prob E := by
  classical
  rw [GrowthLaw.prob_def]
  exact Finset.sum_nonneg (fun h _ ↦ by split_ifs <;> [exact histProb_nonneg P h; exact le_rfl])

theorem GrowthLaw.prob_le_one (P : GrowthLaw) {t : ℕ} (E : Set (TreeHistory t)) : P.prob E ≤ 1 := by
  classical
  rw [GrowthLaw.prob_def, ← sum_histProb P]
  exact Finset.sum_le_sum (fun h _ ↦ by split_ifs <;> [exact le_rfl; exact histProb_nonneg P h])

theorem GrowthLaw.prob_mono (P : GrowthLaw) {t : ℕ} {E₁ E₂ : Set (TreeHistory t)}
    (hE : E₁ ⊆ E₂) : P.prob E₁ ≤ P.prob E₂ := by
  classical
  rw [GrowthLaw.prob_def, GrowthLaw.prob_def]
  refine Finset.sum_le_sum (fun h _ ↦ ?_)
  by_cases h1 : h ∈ E₁
  · have h2 : h ∈ E₂ := hE h1
    simp [h1, h2]
  · by_cases h2 : h ∈ E₂
    · simp [h1, h2, histProb_nonneg P h]
    · simp [h1, h2]

theorem GrowthLaw.prob_union_le (P : GrowthLaw) {t : ℕ} (E₁ E₂ : Set (TreeHistory t)) :
    P.prob (E₁ ∪ E₂) ≤ P.prob E₁ + P.prob E₂ := by
  classical
  rw [GrowthLaw.prob_def, GrowthLaw.prob_def, GrowthLaw.prob_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun h _ ↦ ?_)
  have hnonneg : 0 ≤ P.histProb h := histProb_nonneg P h
  by_cases h1 : h ∈ E₁ <;> by_cases h2 : h ∈ E₂ <;> simp [h1, h2, hnonneg]

/-! ### 2. Total variation distance and cumulative conditional model error -/

/-- Exact bridge relating `ProbabilityTheory.finTvDist` of conditional parent laws to
`MeasureTheory.tvDist` of their `PMF` measures. -/
theorem finTvDist_parentPMF_eq_half_tvDist (P Q : GrowthLaw) {t : ℕ} (ht : 2 ≤ t)
    (h : TreeHistory t) [MeasurableSpace (Fin t)] [MeasurableSingletonClass (Fin t)] :
    ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) =
      (1 / 2 : ℝ) *
        MeasureTheory.tvDist (P.parentPMF ht h).toMeasure (Q.parentPMF ht h).toMeasure := by
  rw [← P.toProbDist_parentPMF ht h, ← Q.toProbDist_parentPMF ht h]
  exact ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist (P.parentPMF ht h) (Q.parentPMF ht h)

/-- For any function `g : Fin t → ℝ` contained in an interval `[C, C + 1]` of unit length and any
two distributions `p, q` summing to `1`, the expectation difference under `p` and `q` is at most
`ProbabilityTheory.finTvDist p q`. -/
theorem abs_sum_mul_sub_le_finTvDist {t : ℕ} {p q g : Fin t → ℝ}
    (hp : ∑ v : Fin t, p v = 1) (hq : ∑ v : Fin t, q v = 1)
    {C : ℝ} (hlo : ∀ v, C ≤ g v) (hhi : ∀ v, g v ≤ C + 1) :
    |∑ v : Fin t, p v * g v - ∑ v : Fin t, q v * g v| ≤ ProbabilityTheory.finTvDist p q := by
  have hshift : ∑ v : Fin t, p v * g v - ∑ v : Fin t, q v * g v =
      ∑ v : Fin t, (p v - q v) * (g v - (C + 1 / 2)) := by
    have hconst : ∑ v : Fin t, (p v - q v) * (C + 1 / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp, hq, sub_self, zero_mul]
    calc
      ∑ v : Fin t, p v * g v - ∑ v : Fin t, q v * g v
          = (∑ v : Fin t, (p v * g v - q v * g v)) -
              ∑ v : Fin t, (p v - q v) * (C + 1 / 2) := by
            rw [Finset.sum_sub_distrib, hconst, sub_zero]
      _ = ∑ v : Fin t, (p v - q v) * (g v - (C + 1 / 2)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hshift, ProbabilityTheory.finTvDist_apply, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun v _ ↦ ?_))
  rw [abs_mul]
  have hg : |g v - (C + 1 / 2)| ≤ 1 / 2 := by
    rw [abs_le]; have h1 := hlo v; have h2 := hhi v; constructor <;> linarith
  have hpq : 0 ≤ |p v - q v| := abs_nonneg _
  linarith [mul_le_mul_of_nonneg_left hg hpq]

/-- Cumulative expected conditional total-variation error `\mathcal{E}_n(P, Q)` across arrival
steps `2 ≤ t < n`. -/
noncomputable def cumTVError (n : ℕ) (P Q : GrowthLaw) : ℝ :=
  ∑ t ∈ Finset.Ico 2 n,
    P.expect (fun h : TreeHistory t ↦
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h))

theorem cumTVError_def (n : ℕ) (P Q : GrowthLaw) :
    cumTVError n P Q =
      ∑ t ∈ Finset.Ico 2 n,
        P.expect (fun h : TreeHistory t ↦
          ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h)) := by
  unfold cumTVError; rfl

theorem cumTVError_nonneg (n : ℕ) (P Q : GrowthLaw) : 0 ≤ cumTVError n P Q :=
  Finset.sum_nonneg (fun _ _ ↦ expect_nonneg P (fun _ ↦ ProbabilityTheory.finTvDist_nonneg _ _))

@[simp]
theorem cumTVError_self (n : ℕ) (P : GrowthLaw) : cumTVError n P P = 0 := by
  simp [cumTVError_def]

/-! ### 3. Affine attachment forecasts and uniform--preferential mixture family -/

/-- A deterministic affine attachment forecast on horizon `n`, specified by coefficients
`a_t, β_t` for `2 ≤ t < n` such that `q_t(d) = a_t + β_t d ∈ [0, 1]` on legal degrees `1 ≤ d < t`,
with nonnegative degree reinforcement `β_t ≥ 0` and normalization `t a_t + 2(t - 1) β_t = 1`. -/
structure AffineForecast (n : ℕ) where
  /-- Intercept schedule `a_t`. -/
  a : ℕ → ℝ
  /-- Degree-reinforcement slope schedule `β_t`. -/
  β : ℕ → ℝ
  /-- Nonnegative degree reinforcement `0 ≤ β_t` for `2 ≤ t < n`. -/
  β_nonneg : ∀ t, 2 ≤ t → t < n → 0 ≤ β t
  /-- Normalization identity `t a_t + 2(t - 1) β_t = 1` for `2 ≤ t < n`. -/
  norm_eq : ∀ t, 2 ≤ t → t < n → (t : ℝ) * a t + 2 * ((t : ℝ) - 1) * β t = 1
  /-- Kernel nonnegativity `0 ≤ a_t + β_t d` on legal degrees `1 ≤ d < t`. -/
  prob_nonneg : ∀ t d, 2 ≤ t → t < n → 1 ≤ d → d < t → 0 ≤ a t + β t * (d : ℝ)
  /-- Kernel upper bound `a_t + β_t d ≤ 1` on legal degrees `1 ≤ d < t`. -/
  prob_le_one : ∀ t d, 2 ≤ t → t < n → 1 ≤ d → d < t → a t + β t * (d : ℝ) ≤ 1

/-- The affine degree attachment kernel `q_t(d) = a_t + β_t d`. -/
def AffineForecast.kernel {n : ℕ} (Q : AffineForecast n) (t d : ℕ) : ℝ := Q.a t + Q.β t * (d : ℝ)

theorem AffineForecast.kernel_def {n : ℕ} (Q : AffineForecast n) (t d : ℕ) :
    Q.kernel t d = Q.a t + Q.β t * (d : ℝ) := by
  unfold AffineForecast.kernel; rfl

theorem AffineForecast.kernel_nonneg {n : ℕ} (Q : AffineForecast n) {t d : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (hd1 : 1 ≤ d) (hdt : d < t) :
    0 ≤ Q.kernel t d := by
  rw [AffineForecast.kernel_def]
  exact Q.prob_nonneg t d ht2 htn hd1 hdt

theorem AffineForecast.kernel_le_one {n : ℕ} (Q : AffineForecast n) {t d : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (hd1 : 1 ≤ d) (hdt : d < t) :
    Q.kernel t d ≤ 1 := by
  rw [AffineForecast.kernel_def]
  exact Q.prob_le_one t d ht2 htn hd1 hdt

theorem AffineForecast.kernel_mono {n : ℕ} (Q : AffineForecast n) {t d₁ d₂ : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (hdd : d₁ ≤ d₂) :
    Q.kernel t d₁ ≤ Q.kernel t d₂ := by
  rw [AffineForecast.kernel_def, AffineForecast.kernel_def]
  have hβ : 0 ≤ Q.β t := Q.β_nonneg t ht2 htn
  have hd : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr hdd
  linarith [mul_le_mul_of_nonneg_left hd hβ]

/-- For every tree history `h : TreeHistory t` at `2 ≤ t < n`, the affine kernel probabilities
`Q.kernel t (deg h v)` sum over `v : Fin t` to `1`. -/
theorem AffineForecast.sum_kernel_deg {n : ℕ} (Q : AffineForecast n) {t : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (h : TreeHistory t) :
    ∑ v : Fin t, Q.kernel t (deg h v) = 1 := by
  simp only [AffineForecast.kernel_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum, sum_deg ht2 h]
  have hcast : ((2 * (t - 1) : ℕ) : ℝ) = 2 * ((t : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub (by omega)]; push_cast; rfl
  rw [hcast]; linarith [Q.norm_eq t ht2 htn]

/-- Exogenous growth law induced by an affine attachment forecast `Q : AffineForecast n`. -/
noncomputable def AffineForecast.toGrowthLaw {n : ℕ} (Q : AffineForecast n) : GrowthLaw where
  parentProb t h v := if 2 ≤ t ∧ t < n then Q.kernel t (deg h v) else 1 / (t : ℝ)
  parentProb_nonneg {t} ht2 h v := by
    split_ifs with hcond
    · exact Q.kernel_nonneg ht2 hcond.2 (deg_pos ht2 h v) (deg_lt ht2 h v)
    · positivity
  sum_parentProb {t} ht2 h := by
    split_ifs with hcond
    · exact Q.sum_kernel_deg ht2 hcond.2 h
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (by positivity)

@[simp]
theorem AffineForecast.toGrowthLaw_parentProb {n : ℕ} (Q : AffineForecast n) {t : ℕ}
    (ht2 : 2 ≤ t) (htn : t < n) (h : TreeHistory t) (v : Fin t) :
    Q.toGrowthLaw.parentProb t h v = Q.kernel t (deg h v) := by
  change (if 2 ≤ t ∧ t < n then Q.kernel t (deg h v) else 1 / (t : ℝ)) = Q.kernel t (deg h v)
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot ⟨ht2, htn⟩).elim)

/-- Uniform--preferential attachment mixture forecast with deterministic time-varying parameter
schedule `θ_t ∈ [0, 1]`, assigning `q_t(d) = (1 - θ_t) / t + θ_t d / (2(t - 1))`. -/
noncomputable def mixtureScheduleForecast (n : ℕ) (θ : ℕ → ℝ)
    (hθ0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θ t)
    (hθ1 : ∀ t, 2 ≤ t → t < n → θ t ≤ 1) : AffineForecast n where
  a t := (1 - θ t) / (t : ℝ)
  β t := θ t / (2 * ((t : ℝ) - 1))
  β_nonneg t ht2 htn := by
    have h0 := hθ0 t ht2 htn; have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    exact div_nonneg h0 (by linarith)
  norm_eq t ht2 _ := by
    have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have ht0 : (t : ℝ) ≠ 0 := by linarith
    have ht1 : 2 * ((t : ℝ) - 1) ≠ 0 := by linarith
    rw [mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht1, sub_add_cancel]
  prob_nonneg t d ht2 htn _ _ := by
    have h0 := hθ0 t ht2 htn; have h1 := hθ1 t ht2 htn
    have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    exact add_nonneg (div_nonneg (by linarith) (by linarith))
      (mul_nonneg (div_nonneg h0 (by linarith)) (Nat.cast_nonneg d))
  prob_le_one t d ht2 htn _ hdt := by
    have h0 := hθ0 t ht2 htn; have h1 := hθ1 t ht2 htn
    have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have hdt' : (d : ℝ) ≤ (t : ℝ) - 1 := by
      have : (d : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hdt
      linarith
    have hterm1 : (1 - θ t) / (t : ℝ) ≤ 1 - θ t := div_le_self (by linarith) (by linarith)
    have hterm2 : θ t / (2 * ((t : ℝ) - 1)) * (d : ℝ) ≤ θ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith

@[simp]
theorem mixtureScheduleForecast_a (n : ℕ) (θ : ℕ → ℝ)
    (hθ0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θ t) (hθ1 : ∀ t, 2 ≤ t → t < n → θ t ≤ 1) (t : ℕ) :
    (mixtureScheduleForecast n θ hθ0 hθ1).a t = (1 - θ t) / (t : ℝ) := by
  unfold mixtureScheduleForecast; rfl

@[simp]
theorem mixtureScheduleForecast_β (n : ℕ) (θ : ℕ → ℝ)
    (hθ0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θ t) (hθ1 : ∀ t, 2 ≤ t → t < n → θ t ≤ 1) (t : ℕ) :
    (mixtureScheduleForecast n θ hθ0 hθ1).β t = θ t / (2 * ((t : ℝ) - 1)) := by
  unfold mixtureScheduleForecast; rfl

theorem mixtureScheduleForecast_kernel (n : ℕ) (θ : ℕ → ℝ)
    (hθ0 : ∀ t, 2 ≤ t → t < n → 0 ≤ θ t) (hθ1 : ∀ t, 2 ≤ t → t < n → θ t ≤ 1) (t d : ℕ) :
    (mixtureScheduleForecast n θ hθ0 hθ1).kernel t d =
      (1 - θ t) / (t : ℝ) + θ t * (d : ℝ) / (2 * ((t : ℝ) - 1)) := by
  simp only [AffineForecast.kernel_def, mixtureScheduleForecast_a, mixtureScheduleForecast_β,
    div_mul_eq_mul_div]

/-- Uniform--preferential attachment mixture forecast with constant parameter `θ ∈ [0, 1]`. -/
noncomputable def mixtureForecast (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    AffineForecast n :=
  mixtureScheduleForecast n (fun _ ↦ θ) (fun _ _ _ ↦ hθ0) (fun _ _ _ ↦ hθ1)

@[simp] theorem mixtureForecast_a (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t : ℕ) :
    (mixtureForecast n θ hθ0 hθ1).a t = (1 - θ) / (t : ℝ) := by
  unfold mixtureForecast mixtureScheduleForecast; rfl

@[simp] theorem mixtureForecast_β (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t : ℕ) :
    (mixtureForecast n θ hθ0 hθ1).β t = θ / (2 * ((t : ℝ) - 1)) := by
  unfold mixtureForecast mixtureScheduleForecast; rfl

theorem mixtureForecast_kernel (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t d : ℕ) :
    (mixtureForecast n θ hθ0 hθ1).kernel t d =
      (1 - θ) / (t : ℝ) + θ * (d : ℝ) / (2 * ((t : ℝ) - 1)) := by
  simp only [AffineForecast.kernel_def, mixtureForecast_a, mixtureForecast_β, div_mul_eq_mul_div]

/-- Horizon-independent uniform--preferential attachment growth law `P_θ` for `θ ∈ [0, 1]`. -/
noncomputable def mixtureLaw (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : GrowthLaw where
  parentProb t h v := (1 - θ) / (t : ℝ) + θ * (deg h v : ℝ) / (2 * ((t : ℝ) - 1))
  parentProb_nonneg {t} ht2 h v := by
    have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    exact add_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg (mul_nonneg hθ0 (Nat.cast_nonneg _)) (by linarith))
  sum_parentProb {t} ht2 h := by
    have hQ := (mixtureForecast (t + 1) θ hθ0 hθ1).sum_kernel_deg ht2 (Nat.lt_succ_self t) h
    simpa only [mixtureForecast_kernel] using hQ

@[simp]
theorem mixtureLaw_parentProb (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (t : ℕ) (h : TreeHistory t) (v : Fin t) :
    (mixtureLaw θ hθ0 hθ1).parentProb t h v =
      (1 - θ) / (t : ℝ) + θ * (deg h v : ℝ) / (2 * ((t : ℝ) - 1)) := by
  unfold mixtureLaw; rfl

theorem mixtureForecast_toGrowthLaw_parentProb {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℕ} (ht2 : 2 ≤ t) (htn : t < n) (h : TreeHistory t) (v : Fin t) :
    (mixtureForecast n θ hθ0 hθ1).toGrowthLaw.parentProb t h v =
      (mixtureLaw θ hθ0 hθ1).parentProb t h v := by
  rw [AffineForecast.toGrowthLaw_parentProb _ ht2 htn, mixtureForecast_kernel,
    mixtureLaw_parentProb]

end Papers.arxiv_2609_40077

end
