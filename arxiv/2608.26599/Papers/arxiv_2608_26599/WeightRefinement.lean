module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_26599.FullRelaxationTime

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Random Hole-Weight Refinement Algorithm (`thm:hole-weight-boosting`)

Formalization of Section 4.3 (`thm:hole-weight-boosting`, lines 325–350 and 1183–1272) of
Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang, *Faster FPRAS for the Permanent via Restricted
Poincaré Inequalities and Coupled Flows* (`arXiv:2608.26599v1`), together with finite-prefix
Markov chain PMF bridges and median-of-`R` Chernoff concentration over product PMFs, strictly under
standard Lean axioms.

## Main declarations

* `chainPrefixProb`, `chainPrefixPMF`, `toReal_chainPrefixPMF_toOuterMeasure`: finite-prefix PMF
  for Markov chains on finite state spaces and exact agreement with `chainLawFrom`.
* `prodPMF_median_badCount_le_exp`, `repPMF`, `repPMF_median_badCount_le_exp`: $e^{-R/8}$
  Chernoff concentration for the median of $R$ independent trials with single-trial failure
  probability at most $1/4$ (both for finite-type `prodPMF` and general `PMF` repetitions).
* `weightRefineBurnIn`, `weightRefineWindow`, `weightRefineReps`, `weightRefinementAlg`,
  `weightRefineCost`: the $O(n^5 \log n \log(2n/\delta))$ weight-refinement algorithm.
* `weightRefinementAlg_accurate`, `weightRefineCost_le`: proof of `thm:hole-weight-boosting`
  showing simultaneous $[1/\sqrt{2}, \sqrt{2}]$ accuracy with probability at least $1 - \delta$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26599

/-! ### 1. Outer-Measure Helpers, Median Order Bounds, and Finite-Prefix Markov PMF -/

section OuterAndMedian

/-- Real-valued outer measure of a finite type under a `PMF` equals the finite indicator sum. -/
theorem toReal_toOuterMeasure_eq_sum_indicator {α : Type*} [Fintype α]
    (p : PMF α) (E : Set α) :
    (p.toOuterMeasure E).toReal = ∑ x : α, E.indicator (fun y ↦ (p y).toReal) x := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      by_cases hx : x ∈ E <;> simp [hx, p.apply_ne_top x]]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ E <;> simp [hx]

/-- Monotonicity and finiteness of `PMF.toOuterMeasure` probabilities in `ℝ`. -/
theorem toReal_toOuterMeasure_le_one {α : Type*} (p : PMF α) (E : Set α) :
    (p.toOuterMeasure E).toReal ≤ 1 := by
  have hle : p.toOuterMeasure E ≤ 1 :=
    (p.toOuterMeasure.mono (Set.subset_univ E)).trans_eq
      ((p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _))
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

theorem toOuterMeasure_ne_top {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E ≠ ∞ := by
  have h1 : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hlt : p.toOuterMeasure E < ∞ := by
    refine (p.toOuterMeasure.mono (Set.subset_univ E)).trans_lt ?_
    change p.toOuterMeasure Set.univ < ∞
    rw [h1]
    exact ENNReal.one_lt_top
  exact hlt.ne

theorem toOuterMeasure_add_compl {α : Type*} (p : PMF α) (E : Set α) :
    p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← Summable.tsum_add (CompleteLattice.summable (f := E.indicator p))
      (CompleteLattice.summable (f := Eᶜ.indicator p))]
  have hpt : (fun x : α ↦ E.indicator p x + Eᶜ.indicator p x) = p := funext fun x ↦ by
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hpt, p.tsum_coe]

theorem toReal_toOuterMeasure_compl {α : Type*} (p : PMF α) (E : Set α) :
    (p.toOuterMeasure Eᶜ).toReal = 1 - (p.toOuterMeasure E).toReal := by
  have hsum := congrArg ENNReal.toReal (toOuterMeasure_add_compl p E)
  rw [ENNReal.toReal_add (toOuterMeasure_ne_top p E) (toOuterMeasure_ne_top p Eᶜ),
    ENNReal.toReal_one] at hsum
  linarith

theorem ofReal_one_sub_le_toOuterMeasure_compl {α : Type*} (p : PMF α) {E : Set α} {δ : ℝ}
    (hfail : (p.toOuterMeasure E).toReal ≤ δ) :
    ENNReal.ofReal (1 - δ) ≤ p.toOuterMeasure Eᶜ := by
  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top p Eᶜ), toReal_toOuterMeasure_compl]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Real-valued union bound for `PMF.toOuterMeasure` over a finite family of events. -/
theorem toReal_toOuterMeasure_biUnion_finset_le {α ι : Type*} (p : PMF α)
    (I : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ I, E i)).toReal ≤ ∑ i ∈ I, (p.toOuterMeasure (E i)).toReal := by
  have hle : p.toOuterMeasure (⋃ i ∈ I, E i) ≤ ∑ i ∈ I, p.toOuterMeasure (E i) :=
    measure_biUnion_finset_le (μ := p.toOuterMeasure) I E
  have hne : ∑ i ∈ I, p.toOuterMeasure (E i) ≠ ∞ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦
      lt_of_le_of_ne le_top (toOuterMeasure_ne_top p (E i)))
  exact (ENNReal.toReal_mono hne hle).trans_eq
    (ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top p (E i))

/-- Median order-statistic guarantee: if at least `R / 2 + 1` of the `R` samples (for odd `R`)
lie in `[a, b]`, then `sampleMedian x ∈ [a, b]`. -/
theorem sampleMedian_mem_Icc_of_odd {R : ℕ} (hodd : Odd R) (x : Fin R → ℝ) {a b : ℝ}
    (hcnt : R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ x r ∈ Set.Icc a b)).card) :
    sampleMedian x ∈ Set.Icc a b := by
  obtain ⟨k, rfl⟩ := hodd
  have hkdiv : (2 * k + 1) / 2 = k := by omega
  let L : List ℝ := (List.ofFn x).mergeSort (· ≤ ·)
  have hlen : L.length = 2 * k + 1 := by simp [L]
  have hpairs : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · simpa [L] using List.pairwise_iff_getElem.mp
        (List.pairwise_mergeSort' (· ≤ ·) (List.ofFn x)) i j hi hj hlt
  have hcntP (p : ℝ → Bool) :
      (univ.filter (fun r : Fin (2 * k + 1) ↦ p (x r))).card = L.countP p := by
    have hset : univ.filter (fun r : Fin (2 * k + 1) ↦ p (x r)) =
        ((List.finRange (2 * k + 1)).filter (p ∘ x)).toFinset := by ext r; simp
    rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange (2 * k + 1)).filter _),
      ← List.countP_eq_length_filter,
      (List.mergeSort_perm (List.ofFn x) (· ≤ ·)).countP_eq p, List.ofFn_eq_map, List.countP_map]
  have hget : sampleMedian x = L[k]'(by omega) := by
    rw [sampleMedian_def, hkdiv]
    change L[k]?.getD 0 = L[k]'(by omega)
    rw [List.getElem?_eq_getElem (by omega : k < L.length), Option.getD_some]
  rw [hget]
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hlen_take : (L.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
    have htake : (L.take (k + 1)).countP (fun y ↦ decide (y < a)) = k + 1 := by
      rw [List.countP_eq_length.mpr, hlen_take]
      intro y hy; rw [List.mem_iff_getElem] at hy; obtain ⟨i, hi, rfl⟩ := hy
      have hi' : i < k + 1 := by omega
      rw [List.getElem_take, decide_eq_true_iff]
      exact lt_of_le_of_lt (hpairs i k (by omega) (by omega) (by omega)) hlt
    have hle_cnt : k + 1 ≤ L.countP (fun y ↦ decide (y < a)) :=
      htake ▸ (List.take_sublist (k + 1) L).countP_le
    have hcnt_lt : k + 1 ≤ (univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a)).card := by
      have hflt : univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a) =
          univ.filter (fun r : Fin (2 * k + 1) ↦ (decide (x r < a) : Bool)) := by
        ext r; simp
      rw [hflt, hcntP (fun y ↦ decide (y < a))]
      exact hle_cnt
    have hdisj : Disjoint (univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a))
        (univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b)) :=
      disjoint_left.mpr fun r hr1 hr2 ↦ by
        simp only [mem_filter, Set.mem_Icc] at hr1 hr2; linarith [hr1.2, hr2.2.1]
    have hcard_le := card_le_univ (univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a) ∪
      univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b))
    rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hcard_le; omega
  · by_contra! hgt
    have hlen_drop : (L.drop k).length = k + 1 := by rw [List.length_drop]; omega
    have hdrop : (L.drop k).countP (fun y ↦ decide (b < y)) = k + 1 := by
      rw [List.countP_eq_length.mpr, hlen_drop]
      intro y hy; rw [List.mem_iff_getElem] at hy; obtain ⟨i, hi, rfl⟩ := hy
      have hi' : i < k + 1 := by omega
      rw [List.getElem_drop, decide_eq_true_iff]
      exact lt_of_lt_of_le hgt (hpairs k (k + i) (by omega) (by omega) (by omega))
    have hle_cnt : k + 1 ≤ L.countP (fun y ↦ decide (b < y)) :=
      hdrop ▸ (List.drop_sublist k L).countP_le
    have hcnt_gt : k + 1 ≤ (univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r)).card := by
      have hflt : univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r) =
          univ.filter (fun r : Fin (2 * k + 1) ↦ (decide (b < x r) : Bool)) := by
        ext r; simp
      rw [hflt, hcntP (fun y ↦ decide (b < y))]
      exact hle_cnt
    have hdisj : Disjoint (univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r))
        (univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b)) :=
      disjoint_left.mpr fun r hr1 hr2 ↦ by
        simp only [mem_filter, Set.mem_Icc] at hr1 hr2; linarith [hr1.2, hr2.2.2]
    have hcard_le := card_le_univ (univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r) ∪
      univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b))
    rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hcard_le; omega

end OuterAndMedian

section ChainPrefixPMF

private def prefixSnocEquiv {S : Type*} (k : ℕ) : (Fin (k + 1) → S) × S ≃ (Fin (k + 2) → S) where
  toFun qy := Fin.snoc (α := fun _ ↦ S) qy.1 qy.2
  invFun p := (Fin.init p, p (Fin.last (k + 1)))
  left_inv qy := Prod.ext (by simp) (by simp)
  right_inv p := Fin.snoc_init_self p

@[simp] private lemma prefixSnocEquiv_apply {S : Type*} (k : ℕ) (qy : (Fin (k + 1) → S) × S) :
    prefixSnocEquiv k qy = Fin.snoc (α := fun _ ↦ S) qy.1 qy.2 := rfl

/-- Exact finite-prefix probability weight of a trajectory `p : Fin (k + 1) → S` under transition
matrix `P` started deterministically at `x₀`. -/
def chainPrefixProb {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) (x₀ : S) (k : ℕ)
    (p : Fin (k + 1) → S) : ℝ :=
  diracProbVec x₀ (p 0) * ∏ i : Fin k, P (p i.castSucc) (p i.succ)

theorem chainPrefixProb_def {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) (x₀ : S) (k : ℕ) :
    chainPrefixProb P x₀ k =
      fun p ↦ diracProbVec x₀ (p 0) * ∏ i : Fin k, P (p i.castSucc) (p i.succ) := by rfl

theorem isProbDist_chainPrefixProb {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (k : ℕ) :
    IsProbDist (chainPrefixProb P x₀ k) := by
  refine ⟨fun p ↦ mul_nonneg ((diracProbVec_isProbDist x₀).nonneg (p 0))
      (prod_nonneg fun i _ ↦ hP.nonneg _ _), ?_⟩
  induction k with
  | zero =>
    simp only [chainPrefixProb_def, Finset.univ_eq_empty, prod_empty, mul_one]
    rw [Fintype.sum_bijective (fun p : Fin 1 → S ↦ p 0)
      ⟨fun p q hpq ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact hpq,
       fun x ↦ ⟨fun _ ↦ x, rfl⟩⟩ _ _ fun _ ↦ rfl]
    exact (diracProbVec_isProbDist x₀).sum_eq_one
  | succ m ih =>
    rw [chainPrefixProb_def, ← (prefixSnocEquiv (S := S) m).sum_comp, Fintype.sum_prod_type]
    have h0 (q : Fin (m + 1) → S) (y : S) : Fin.snoc (α := fun _ ↦ S) q y 0 = q 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ S) y q 0
    simp only [prefixSnocEquiv_apply, h0, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.succ_last,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hrew : ∑ q : Fin (m + 1) → S, ∑ y : S,
        diracProbVec x₀ (q 0) * ((∏ i : Fin m, P (q i.castSucc) (q i.succ)) *
          P (q (Fin.last m)) y) =
        ∑ q : Fin (m + 1) → S,
          chainPrefixProb P x₀ m q * ∑ y : S, P (q (Fin.last m)) y := by
      refine sum_congr rfl fun q _ ↦ ?_
      rw [mul_sum, chainPrefixProb_def]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [hrew]
    simp_rw [hP.row_sum, mul_one]
    exact ih

/-- Canonical finite-prefix `PMF` on `Fin (k + 1) → S` for the Markov chain with transition
matrix `P` started at `x₀`. -/
def chainPrefixPMF {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (k : ℕ) :
    PMF (Fin (k + 1) → S) :=
  (isProbDist_chainPrefixProb hP x₀ k).toPMF

theorem chainPrefixPMF_def {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (k : ℕ) :
    chainPrefixPMF hP x₀ k = (isProbDist_chainPrefixProb hP x₀ k).toPMF := by rfl

/-- Exact equality between the outer measure under `chainPrefixPMF hP x₀ k` and the corresponding
prefix event under the infinite-horizon measure `chainLawFrom hP x₀`. -/
theorem toReal_chainPrefixPMF_toOuterMeasure {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (k : ℕ)
    (E : Set (Fin (k + 1) → S)) :
    ((chainPrefixPMF hP x₀ k).toOuterMeasure E).toReal =
      (chainLawFrom hP x₀).real {ω | (fun i : Fin (k + 1) ↦ ω i) ∈ E} := by
  classical
  rw [toReal_toOuterMeasure_eq_sum_indicator, chainLawFrom_def,
    measureReal_markovChainLaw_prefix (diracProbVec_isProbDist x₀).nonneg
      (diracProbVec_isProbDist x₀).sum_eq_one hP.nonneg hP.row_sum k E]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ E
  · simp only [hp, Set.indicator_of_mem]
    rw [chainPrefixPMF_def, IsProbDist.toReal_toPMF_apply, chainPrefixProb_def]
  · simp [hp]

end ChainPrefixPMF

/-! ### 2. Chernoff Concentration for Median-of-`R` Trials (`≤ exp(-R/8)`) -/

section MedianChernoff

private theorem sqrt_three_div_two_le_exp_neg_eighth :
    √(3 : ℝ) / 2 ≤ Real.exp (-(1 / 8 : ℝ)) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
  have h2 : (√(3 : ℝ) / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : (Real.exp (-(1 / 8 : ℝ))) ^ 2 = Real.exp (-(1 / 4 : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq : (√(3 : ℝ) / 2) ^ 2 ≤ (Real.exp (-(1 / 8 : ℝ))) ^ 2 := by linarith
  calc √(3 : ℝ) / 2 = √((√(3 : ℝ) / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √((Real.exp (-(1 / 8 : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.exp (-(1 / 8 : ℝ)) := Real.sqrt_sq (Real.exp_pos _).le

/-- Median-of-`R` Chernoff bound for independent finite-state trials: if `R` is odd and each trial
`P r` fails event `E r` with probability at most `1 / 4`, then strictly more than half of the `R`
trials fail with probability at most `Real.exp (-((R : ℝ) / 8))`. -/
theorem prodPMF_median_badCount_le_exp {α : Type*} [Fintype α] {R : ℕ} (hodd : Odd R)
    (P : Fin R → PMF α) (E : Fin R → Set α) [∀ r, DecidablePred (· ∈ E r)]
    (hfail : ∀ r : Fin R, ((P r).toOuterMeasure (E r)).toReal ≤ 1 / 4) :
    ((prodPMF P).toOuterMeasure
      {Ω : Fin R → α |
        R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ Ω r ∈ E r)).card}).toReal ≤
      Real.exp (-((R : ℝ) / 8)) := by
  let badCount (Ω : Fin R → α) : ℕ := (univ.filter (fun r : Fin R ↦ Ω r ∈ E r)).card
  let A : Set (Fin R → α) := {Ω | R / 2 + 1 ≤ badCount Ω}
  change ((prodPMF P).toOuterMeasure A).toReal ≤ _
  have hs3_pos : (0 : ℝ) < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs3_R_pos : (0 : ℝ) < √(3 : ℝ) ^ R := pow_pos hs3_pos R
  have hpow_le : ∀ Ω ∈ A, √(3 : ℝ) ^ R ≤ (3 : ℝ) ^ badCount Ω := fun Ω hΩ ↦ by
    obtain ⟨k, hkR⟩ := hodd
    have hbad : R / 2 + 1 ≤ badCount Ω := hΩ
    have h2k : R ≤ 2 * badCount Ω := by rw [hkR]; omega
    calc √(3 : ℝ) ^ R ≤ √(3 : ℝ) ^ (2 * badCount Ω) :=
          pow_le_pow_right₀ (by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num) h2k
      _ = (√(3 : ℝ) ^ 2) ^ badCount Ω := by rw [pow_mul]
      _ = (3 : ℝ) ^ badCount Ω := by rw [Real.sq_sqrt (by norm_num)]
  have hwt (Ω : Fin R → α) :
      (3 : ℝ) ^ badCount Ω = ∏ r : Fin R, (if Ω r ∈ E r then (3 : ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hexp_prod : ∑ Ω : Fin R → α, ((prodPMF P) Ω).toReal * (3 : ℝ) ^ badCount Ω =
      ∏ r : Fin R, (1 + 2 * ((P r).toOuterMeasure (E r)).toReal) := by
    calc ∑ Ω : Fin R → α, ((prodPMF P) Ω).toReal * (3 : ℝ) ^ badCount Ω
        = ∑ Ω : Fin R → α,
            ∏ r : Fin R, ((P r (Ω r)).toReal * (if Ω r ∈ E r then (3 : ℝ) else 1)) := by
            refine sum_congr rfl fun Ω _ ↦ ?_
            rw [hwt, toReal_prodPMF_apply, ← Finset.prod_mul_distrib]
      _ = ∏ r : Fin R, ∑ x : α, (P r x).toReal * (if x ∈ E r then (3 : ℝ) else 1) :=
            (Fintype.prod_sum fun r (x : α) ↦
              (P r x).toReal * (if x ∈ E r then (3 : ℝ) else 1)).symm
      _ = ∏ r : Fin R, (1 + 2 * ((P r).toOuterMeasure (E r)).toReal) := by
            refine prod_congr rfl fun r _ ↦ ?_
            have hpt (x : α) : (P r x).toReal * (if x ∈ E r then (3 : ℝ) else 1) =
                (P r x).toReal + 2 * (E r).indicator (fun y ↦ (P r y).toReal) x := by
              by_cases hx : x ∈ E r <;> simp [hx]; ring
            simp_rw [hpt, sum_add_distrib, ← mul_sum, ← toReal_toOuterMeasure_eq_sum_indicator]
            have hsum1 : ∑ y : α, (P r y).toReal = 1 :=
              (P r).isProbDist_toProbDist.sum_eq_one
            rw [hsum1]
  have hexp_le : ∑ Ω : Fin R → α, ((prodPMF P) Ω).toReal * (3 : ℝ) ^ badCount Ω ≤
      (3 / 2 : ℝ) ^ R := by
    rw [hexp_prod]
    have hle_prod :
        ∏ r : Fin R, (1 + 2 * ((P r).toOuterMeasure (E r)).toReal) ≤ ∏ _r : Fin R, (3 / 2 : ℝ) :=
      Finset.prod_le_prod₀ (fun r _ ↦ by positivity) fun r _ ↦ by linarith [hfail r]
    refine hle_prod.trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  have hmarkov : √(3 : ℝ) ^ R * ((prodPMF P).toOuterMeasure A).toReal ≤
      ∑ Ω : Fin R → α, ((prodPMF P) Ω).toReal * (3 : ℝ) ^ badCount Ω := by
    rw [toReal_toOuterMeasure_eq_sum_indicator, mul_sum]
    refine sum_le_sum fun Ω _ ↦ ?_
    by_cases hΩ : Ω ∈ A
    · simp only [Set.indicator_of_mem hΩ]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hpow_le Ω hΩ) ENNReal.toReal_nonneg
    · simp only [Set.indicator_of_notMem hΩ, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
  have hratio : ((prodPMF P).toOuterMeasure A).toReal ≤ (√(3 : ℝ) / 2) ^ R := by
    have hdiv : ((prodPMF P).toOuterMeasure A).toReal ≤ (3 / 2 : ℝ) ^ R / √(3 : ℝ) ^ R :=
      (le_div_iff₀ hs3_R_pos).mpr (by linarith [hmarkov.trans hexp_le])
    refine hdiv.trans_eq ?_
    rw [← div_pow]
    congr 1
    have hs3_ne : √(3 : ℝ) ≠ 0 := hs3_pos.ne'
    have hsq : √(3 : ℝ) * √(3 : ℝ) = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs3_ne]; linarith
  calc ((prodPMF P).toOuterMeasure A).toReal
      ≤ (√(3 : ℝ) / 2) ^ R := hratio
    _ ≤ (Real.exp (-(1 / 8 : ℝ))) ^ R :=
        pow_le_pow_left₀ (by positivity) sqrt_three_div_two_le_exp_neg_eighth R
    _ = Real.exp (-((R : ℝ) / 8)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Independent `R`-fold product of an arbitrary `PMF α` via recursive `PMF.bind`. -/
def repPMF {α : Type*} (p : PMF α) : ∀ R : ℕ, PMF (Fin R → α)
  | 0 => PMF.pure Fin.elim0
  | R + 1 => (repPMF p R).bind fun f ↦ p.map fun x ↦ Fin.snoc (α := fun _ ↦ α) f x

theorem repPMF_zero {α : Type*} (p : PMF α) : repPMF p 0 = PMF.pure Fin.elim0 := by rfl

theorem repPMF_succ {α : Type*} (p : PMF α) (R : ℕ) :
    repPMF p (R + 1) = (repPMF p R).bind fun f ↦ p.map fun x ↦ Fin.snoc (α := fun _ ↦ α) f x :=
  by rfl

private theorem repPMF_map_decide_eq_prodPMF {α : Type*} (p : PMF α) (E : Set α)
    [DecidablePred (· ∈ E)] :
    ∀ R : ℕ,
      (repPMF p R).map (fun Ω r ↦ decide (Ω r ∈ E)) =
        prodPMF (fun _ : Fin R ↦ p.map (fun a ↦ decide (a ∈ E)))
  | 0 => by
    ext b
    rw [repPMF_zero, PMF.pure_map, PMF.pure_apply, prodPMF_apply, Finset.univ_eq_empty,
      prod_empty]
    have hb : b = fun r : Fin 0 ↦ decide (r.elim0 ∈ E) := Subsingleton.elim _ _
    simp [hb]
  | R + 1 => by
    ext b
    let g : α → Bool := fun a ↦ decide (a ∈ E)
    let F : (Fin (R + 1) → α) → (Fin (R + 1) → Bool) := fun Ω r ↦ g (Ω r)
    let F' : (Fin R → α) → (Fin R → Bool) := fun Ω r ↦ g (Ω r)
    change ((repPMF p (R + 1)).map F) b =
      (prodPMF (fun _ : Fin (R + 1) ↦ p.map g)) b
    rw [repPMF_succ, PMF.map_bind, PMF.bind_apply, prodPMF_apply, Fin.prod_univ_castSucc]
    have hsnoc (Ω : Fin R → α) (x : α) :
        F (Fin.snoc (α := fun _ ↦ α) Ω x) = Fin.snoc (α := fun _ ↦ Bool) (F' Ω) (g x) := by
      ext r; refine Fin.lastCases ?_ ?_ r <;> simp [F, F']
    have hinner (Ω : Fin R → α) :
        (∑' a : α, if b = F (Fin.snoc (α := fun _ ↦ α) Ω a) then p a else 0) =
          (if F' Ω = Fin.init b then 1 else 0) *
            ∑' a : α, if b (Fin.last R) = g a then p a else 0 := by
      have hterm (x : α) :
          (if b = F (Fin.snoc (α := fun _ ↦ α) Ω x) then p x else 0) =
            (if F' Ω = Fin.init b then 1 else 0) * (if b (Fin.last R) = g x then p x else 0) := by
        rw [hsnoc]
        have heq : b = Fin.snoc (α := fun _ ↦ Bool) (F' Ω) (g x) ↔
            F' Ω = Fin.init b ∧ b (Fin.last R) = g x := by
          constructor
          · intro hb
            refine ⟨?_, by simp [hb]⟩
            ext r
            have hrb := congrFun hb r.castSucc
            simpa [Fin.init_def] using hrb.symm
          · rintro ⟨h1, h2⟩
            ext r; refine Fin.lastCases ?_ ?_ r
            · simpa using h2
            · intro i
              have hi := congrFun h1 i
              simpa [Fin.init_def] using hi.symm
        by_cases h1 : F' Ω = Fin.init b <;> by_cases h2 : b (Fin.last R) = g x
        · have heq' : b = Fin.snoc (α := fun _ ↦ Bool) (F' Ω) (g x) := heq.mpr ⟨h1, h2⟩
          simp only [eq_true heq', eq_true h1, eq_true h2, ↓reduceIte, one_mul]
        · have hne : b ≠ Fin.snoc (α := fun _ ↦ Bool) (F' Ω) (g x) :=
            fun h ↦ h2 (heq.mp h).2
          simp only [eq_false hne, eq_false h2, ↓reduceIte, mul_zero]
        · have hne : b ≠ Fin.snoc (α := fun _ ↦ Bool) (F' Ω) (g x) :=
            fun h ↦ h1 (heq.mp h).1
          simp only [eq_false hne, eq_false h1, ↓reduceIte, zero_mul]
        · have hne : b ≠ Fin.snoc (α := fun _ ↦ Bool) (F' Ω) (g x) :=
            fun h ↦ h1 (heq.mp h).1
          simp only [eq_false hne, eq_false h1, ↓reduceIte, zero_mul]
      calc (∑' a : α, if b = F (Fin.snoc (α := fun _ ↦ α) Ω a) then p a else 0)
          = ∑' a : α,
              (if F' Ω = Fin.init b then 1 else 0) * (if b (Fin.last R) = g a then p a else 0) :=
            tsum_congr hterm
        _ = (if F' Ω = Fin.init b then 1 else 0) *
              ∑' a : α, if b (Fin.last R) = g a then p a else 0 :=
            ENNReal.tsum_mul_left
    have hinner' (Ω : Fin R → α) :
        ((p.map fun x ↦ Fin.snoc (α := fun _ ↦ α) Ω x).map F) b =
          (if F' Ω = Fin.init b then 1 else 0) * (p.map g) (b (Fin.last R)) := by
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      dsimp only [Function.comp_def]
      convert hinner Ω using 2
      · ext a; by_cases h : b = F (Fin.snoc (α := fun _ ↦ α) Ω a) <;> simp [h]
      · congr 1; ext a; by_cases h : b (Fin.last R) = g a <;> simp [h]
    simp_rw [hinner']
    change (∑' a : Fin R → α,
        repPMF p R a * ((if F' a = Fin.init b then 1 else 0) * (p.map g) (b (Fin.last R)))) = _
    have hmul_assoc : (∑' a : Fin R → α,
        repPMF p R a * ((if F' a = Fin.init b then 1 else 0) * (p.map g) (b (Fin.last R)))) =
        ∑' a : Fin R → α,
          (repPMF p R a * (if F' a = Fin.init b then 1 else 0)) * (p.map g) (b (Fin.last R)) :=
      tsum_congr fun a ↦ (mul_assoc _ _ _).symm
    rw [hmul_assoc, ENNReal.tsum_mul_right]
    have hih := congrFun (congrArg DFunLike.coe (repPMF_map_decide_eq_prodPMF p E R)) (Fin.init b)
    change ((repPMF p R).map F') (Fin.init b) = (prodPMF (fun _ : Fin R ↦ p.map g)) (Fin.init b)
      at hih
    rw [PMF.map_apply, prodPMF_apply] at hih
    have hrew : (∑' a : Fin R → α, repPMF p R a * if F' a = Fin.init b then 1 else 0) =
        ∑' a : Fin R → α,
          @ite ℝ≥0∞ (Fin.init b = F' a) (Classical.propDecidable _) (repPMF p R a) 0 := by
      refine tsum_congr fun a ↦ ?_
      by_cases h : F' a = Fin.init b <;> simp [h, eq_comm]
    have hprod_eq : (∏ i : Fin R, (p.map g) (Fin.init b i)) =
        ∏ i : Fin R, (p.map g) (b i.castSucc) :=
      prod_congr rfl fun i _ ↦ by simp [Fin.init_def]
    exact congrArg (· * (p.map g) (b (Fin.last R))) ((hrew.trans hih).trans hprod_eq)

/-- Median-of-`R` Chernoff bound for independent copies `repPMF p R` on an arbitrary (possibly
infinite) sample space `α`. -/
theorem repPMF_median_badCount_le_exp {α : Type*} {R : ℕ} (hodd : Odd R)
    (p : PMF α) (E : Set α) [DecidablePred (· ∈ E)]
    (hfail : (p.toOuterMeasure E).toReal ≤ 1 / 4) :
    ((repPMF p R).toOuterMeasure
      {Ω : Fin R → α |
        R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ Ω r ∈ E)).card}).toReal ≤
      Real.exp (-((R : ℝ) / 8)) := by
  let g : α → Bool := fun a ↦ decide (a ∈ E)
  let ber : PMF Bool := p.map g
  have hber : ((ber).toOuterMeasure {true}).toReal ≤ 1 / 4 := by
    have hpre : g ⁻¹' {true} = E := by ext a; simp [g]
    simpa only [ber, PMF.toOuterMeasure_map_apply, hpre] using hfail
  have hpre_cnt : (fun Ω : Fin R → α ↦ fun r ↦ g (Ω r)) ⁻¹'
      {B : Fin R → Bool |
        R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ B r ∈ ({true} : Set Bool))).card} =
      {Ω : Fin R → α | R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ Ω r ∈ E)).card} := by
    ext Ω; simp [g]
  have heq : (repPMF p R).toOuterMeasure
      {Ω : Fin R → α | R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ Ω r ∈ E)).card} =
      (prodPMF (fun _ : Fin R ↦ ber)).toOuterMeasure
        {B : Fin R → Bool | R / 2 + 1 ≤
          (univ.filter (fun r : Fin R ↦ B r ∈ ({true} : Set Bool))).card} := by
    have hm := repPMF_map_decide_eq_prodPMF p E R
    change (repPMF p R).map (fun Ω r ↦ g (Ω r)) = prodPMF (fun _ : Fin R ↦ ber) at hm
    rw [← hm, PMF.toOuterMeasure_map_apply, hpre_cnt]
  rw [heq]
  exact prodPMF_median_badCount_le_exp hodd (fun _ : Fin R ↦ ber) (fun _ ↦ {true}) fun _ ↦ hber

end MedianChernoff

/-! ### 3. Random Weight-Refinement Algorithm and Complexity Bounds -/

section AlgorithmDefs

/-- Burn-in transition count for random weight refinement: `⌈(1536 n^4) log(1 / (2 (1/8) p_min))⌉₊`
where `p_min = 1 / ((1 + 2 n^2) n!)`, giving $O(n^5 \log n)$ mixing steps. -/
def weightRefineBurnIn (n : ℕ) : ℕ :=
  burnInSteps (1536 * (n : ℝ) ^ 4) (1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ))) (1 / 8)

theorem weightRefineBurnIn_def (n : ℕ) :
    weightRefineBurnIn n =
      burnInSteps (1536 * (n : ℝ) ^ 4) (1 / ((1 + 2 * (n : ℝ) ^ 2) * (n.factorial : ℝ)))
        (1 / 8) := by rfl

/-- Trajectory window length for random weight refinement: `⌈1600 * (256 n^3) * (4 (n^2 + 1))⌉₊`,
which is $O(n^5)$. -/
def weightRefineWindow (n : ℕ) : ℕ :=
  ⌈1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1))⌉₊

theorem weightRefineWindow_def (n : ℕ) :
    weightRefineWindow n = ⌈1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1))⌉₊ := by rfl

theorem one_le_weightRefineWindow {n : ℕ} (hn : 1 ≤ n) : 1 ≤ weightRefineWindow n := by
  rw [weightRefineWindow_def]
  exact Nat.ceil_pos.mpr (by
    have h0 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
    have h1 : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
    positivity)

/-- Number of independent burn-in + sampling trajectories in `weightRefinementAlg`:
least odd integer `2 * ⌈4 log((n^2 + 1) / δ)⌉₊ + 1 ≥ 8 log((n^2 + 1) / δ)`. -/
def weightRefineReps (n : ℕ) (δ : ℝ) : ℕ :=
  2 * ⌈4 * Real.log (((n : ℝ) ^ 2 + 1) / δ)⌉₊ + 1

theorem weightRefineReps_def (n : ℕ) (δ : ℝ) :
    weightRefineReps n δ = 2 * ⌈4 * Real.log (((n : ℝ) ^ 2 + 1) / δ)⌉₊ + 1 := by rfl

theorem odd_weightRefineReps (n : ℕ) (δ : ℝ) : Odd (weightRefineReps n δ) :=
  ⟨⌈4 * Real.log (((n : ℝ) ^ 2 + 1) / δ)⌉₊, rfl⟩

theorem eight_log_le_weightRefineReps (n : ℕ) {δ : ℝ} :
    8 * Real.log (((n : ℝ) ^ 2 + 1) / δ) ≤ (weightRefineReps n δ : ℝ) := by
  rw [weightRefineReps_def]; push_cast
  linarith [Nat.le_ceil (4 * Real.log (((n : ℝ) ^ 2 + 1) / δ))]

/-- Empirical visit frequency of block `B` on the post-burn-in window `t_burn .. t_burn + m - 1`
extracted from a finite prefix trajectory `p : Fin (t_burn + m + 1) → MatchingSpace n`. -/
def prefixBlockFreq {n : ℕ} (t_burn m : ℕ) (B : Finset (MatchingSpace n))
    (p : Fin (t_burn + m + 1) → MatchingSpace n) : ℝ :=
  (1 / (m : ℝ)) *
    ∑ i : Fin m, if p ⟨t_burn + i.1, by have hi := i.2; omega⟩ ∈ B then 1 else 0

theorem prefixBlockFreq_def {n : ℕ} (t_burn m : ℕ) (B : Finset (MatchingSpace n))
    (p : Fin (t_burn + m + 1) → MatchingSpace n) :
    prefixBlockFreq t_burn m B p =
      (1 / (m : ℝ)) *
        ∑ i : Fin m, if p ⟨t_burn + i.1, by have hi := i.2; omega⟩ ∈ B then 1 else 0 := by rfl

/-- Deterministic weight update computed from a batch of `R` trajectories: takes the median visit
frequency for each of the `n^2 + 1` hole blocks and updates `w'(u, z) = w(u, z) * (p₀ / p_{uz})`
when all median block estimates are strictly positive, falling back to `w` otherwise. -/
def refineWeightsFromBatch {n R : ℕ} (t_burn m : ℕ) (w : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin R → Fin (t_burn + m + 1) → MatchingSpace n) : Matrix (Fin n) (Fin n) ℝ :=
  let _ := Classical.propDecidable
  let p0 : ℝ := sampleMedian (fun r ↦ prefixBlockFreq t_burn m (perfectBlock n) (Ω r))
  let puv : Fin n → Fin n → ℝ := fun u z ↦
    sampleMedian (fun r ↦ prefixBlockFreq t_burn m (nearPerfectBlock u z) (Ω r))
  if 0 < p0 ∧ ∀ u z : Fin n, 0 < puv u z then
    Matrix.of fun u z ↦ w u z * (p0 / puv u z)
  else
    w

theorem refineWeightsFromBatch_def {n R : ℕ} (t_burn m : ℕ) (w : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin R → Fin (t_burn + m + 1) → MatchingSpace n) :
    refineWeightsFromBatch t_burn m w Ω =
      let _ := Classical.propDecidable
      let p0 : ℝ := sampleMedian (fun r ↦ prefixBlockFreq t_burn m (perfectBlock n) (Ω r))
      let puv : Fin n → Fin n → ℝ := fun u z ↦
        sampleMedian (fun r ↦ prefixBlockFreq t_burn m (nearPerfectBlock u z) (Ω r))
      if 0 < p0 ∧ ∀ u z : Fin n, 0 < puv u z then
        Matrix.of fun u z ↦ w u z * (p0 / puv u z)
      else
        w := by rfl

private noncomputable def weightRefinementBatchPMF {n : ℕ} (lam w : Matrix (Fin n) (Fin n) ℝ)
    (δ : ℝ) (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z) :
    PMF (Matrix (Fin n) (Fin n) ℝ) :=
  (prodPMF (fun _ : Fin (weightRefineReps n δ) ↦
    chainPrefixPMF (isStochasticMatrix_jsvMatrix hlam hw)
      (MatchingSpace.perfect (maxWeightMatching lam))
      (weightRefineBurnIn n + weightRefineWindow n))).map
    (refineWeightsFromBatch (weightRefineBurnIn n) (weightRefineWindow n) w)

/-- The random weight-refinement algorithm $\mathcal{R}(\lambda, w, \delta)$ from Section 4.3:
runs `R` independent copies of the JSV chain $\mathrm{MC}(\lambda, w)$ started at
`MatchingSpace.perfect (maxWeightMatching lam)` for `weightRefineBurnIn n + weightRefineWindow n`
transitions each, computes the block median visit frequencies on the post-burn-in windows, and
outputs the updated hole weights. -/
def weightRefinementAlg {n : ℕ} (lam w : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    PMF (Matrix (Fin n) (Fin n) ℝ) :=
  let _ := Classical.propDecidable
  if h : (∀ i j, 0 < lam i j) ∧ (∀ u z, 0 < w u z) then
    weightRefinementBatchPMF lam w δ h.1 h.2
  else
    PMF.pure w

theorem weightRefinementAlg_eq_map {n : ℕ} {lam w : Matrix (Fin n) (Fin n) ℝ} (δ : ℝ)
    (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z) :
    weightRefinementAlg lam w δ =
      (prodPMF (fun _ : Fin (weightRefineReps n δ) ↦
        chainPrefixPMF (isStochasticMatrix_jsvMatrix hlam hw)
          (MatchingSpace.perfect (maxWeightMatching lam))
          (weightRefineBurnIn n + weightRefineWindow n))).map
        (refineWeightsFromBatch (weightRefineBurnIn n) (weightRefineWindow n) w) := by
  have hcond : (∀ i j, 0 < lam i j) ∧ (∀ u z, 0 < w u z) := ⟨hlam, hw⟩
  change (let _ := Classical.propDecidable
    if h : (∀ i j, 0 < lam i j) ∧ (∀ u z, 0 < w u z) then
      weightRefinementBatchPMF lam w δ h.1 h.2
    else PMF.pure w) = weightRefinementBatchPMF lam w δ hlam hw
  dsimp only
  split_ifs
  rfl

/-- Total number of Markov chain transitions executed by `weightRefinementAlg`. -/
def weightRefineCost (n : ℕ) (δ : ℝ) : ℕ :=
  weightRefineReps n δ * (weightRefineBurnIn n + weightRefineWindow n)

theorem weightRefineCost_def (n : ℕ) (δ : ℝ) :
    weightRefineCost n δ =
      weightRefineReps n δ * (weightRefineBurnIn n + weightRefineWindow n) := by rfl

/-- Positivity invariance: if `w` has positive entries, then every weight matrix in the support of
`weightRefinementAlg lam w δ` has positive entries. -/
theorem pos_of_mem_support_weightRefinementAlg {n : ℕ} {lam w w' : Matrix (Fin n) (Fin n) ℝ}
    {δ : ℝ} (hlam : ∀ i j, 0 < lam i j) (hw : ∀ u z, 0 < w u z)
    (hw' : w' ∈ (weightRefinementAlg lam w δ).support) (u z : Fin n) : 0 < w' u z := by
  rw [weightRefinementAlg_eq_map δ hlam hw, PMF.support_map] at hw'
  obtain ⟨Ω, _, rfl⟩ := hw'
  rw [refineWeightsFromBatch_def]
  dsimp only
  split_ifs with hpos
  · exact mul_pos (hw u z) (div_pos hpos.1 (hpos.2 u z))
  · exact hw u z

end AlgorithmDefs

/-! ### 4. Proof of `thm:hole-weight-boosting` (Accuracy and Running Time) -/

section WeightBoostingProof

private lemma nine_elevenths_mem_inv_sqrt_two_sqrt_two :
    (9 / 11 : ℝ) ∈ Set.Icc (1 / √(2 : ℝ)) (√(2 : ℝ)) := by
  have hs2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hs2_pos (by norm_num)]
    have hsq : (11 : ℝ) ^ 2 ≤ (9 * √(2 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  · exact ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))

private lemma eleven_ninths_mem_inv_sqrt_two_sqrt_two :
    (11 / 9 : ℝ) ∈ Set.Icc (1 / √(2 : ℝ)) (√(2 : ℝ)) := by
  have hs2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · refine (div_le_one_of_le₀ ((Real.le_sqrt zero_le_one (by norm_num)).mpr (by norm_num))
      hs2_pos.le).trans (by norm_num)
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private lemma singleTrial_block_fail_le {n : ℕ} (hn : 2 ≤ n)
    {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hw : IsRoughHoleWeight lam w) {B : Finset (MatchingSpace n)}
    (hB : B ∈ (holePartition n).parts) :
    ((chainPrefixPMF (isStochasticMatrix_jsvMatrix hlam (hw.pos hlam))
      (MatchingSpace.perfect (maxWeightMatching lam))
      (weightRefineBurnIn n + weightRefineWindow n)).toOuterMeasure
        {p | (1 / 10 : ℝ) * blockMass (jsvStationary lam w) B <
          |prefixBlockFreq (weightRefineBurnIn n) (weightRefineWindow n) B p -
            blockMass (jsvStationary lam w) B|}).toReal ≤ 1 / 4 := by
  let _ : MeasurableSpace (MatchingSpace n) := ⊤
  have _ : MeasurableSingletonClass (MatchingSpace n) := ⟨fun _ ↦ trivial⟩
  have hw_pos := hw.pos hlam
  let P := jsvMatrix lam w
  let π := jsvStationary lam w
  let x₀ := MatchingSpace.perfect (maxWeightMatching lam)
  let t_burn := weightRefineBurnIn n
  let m := weightRefineWindow n
  have hP := isStochasticMatrix_jsvMatrix hlam hw_pos
  have hIrr := isIrreducible_jsvMatrix hlam hw_pos
  have hrev := isReversibleMeasure_jsvMatrix hlam hw_pos
  have hπ_prob := isProbDist_jsvStationary hlam hw_pos
  have hspec := spectrum_nonneg_jsvMatrix hlam hw_pos
  have htv : tvDistVec ((P ^ t_burn) x₀) π ≤ 1 / 8 :=
    tvDistVec_pow_maxWeightMatching_le (by omega) hlam hw_pos (by positivity)
      (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]) (by norm_num)
      (fullRelaxationTime_rough_le hlam hw)
      (jsvStationary_maxWeightMatching_ge_of_isRoughHoleWeight hlam hw) le_rfl
  let g : MatchingSpace n → ℝ := fun s ↦ if s ∈ B then 1 else 0
  have hg_block : IsBlockConstant (holePartition n) g :=
    (isBlockConstant_iff (holePartition n) g).mpr fun B' hB' s₁ hs₁ s₂ hs₂ ↦ by
      rcases eq_or_ne B' B with rfl | hne
      · simp [g, hs₁, hs₂]
      · have hdisj : Disjoint B' B := (holePartition n).supIndep.pairwiseDisjoint hB' hB hne
        have h1 : s₁ ∉ B := Finset.disjoint_left.mp hdisj hs₁
        have h2 : s₂ ∉ B := Finset.disjoint_left.mp hdisj hs₂
        simp [g, h1, h2]
  have hg_range : ∀ s, g s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
    dsimp only [g]; by_cases hs : s ∈ B <;> simp [hs]
  have hμ_eq : stationaryExp π g = blockMass π B := by
    rw [stationaryExp_def, blockMass_def]
    simp only [g, mul_ite, mul_one, mul_zero, ← sum_filter]
    refine sum_congr (by ext s; simp) fun _ _ ↦ rfl
  have hmass_lb : 1 / (4 * ((n : ℝ) ^ 2 + 1)) ≤ blockMass π B :=
    blockMass_ge_of_isRoughHoleWeight hlam hw hB
  have hmass_pos : 0 < blockMass π B := lt_of_lt_of_le (by positivity) hmass_lb
  have hμ_pos : 0 < stationaryExp π g := hμ_eq ▸ hmass_pos
  have hm_pos : 1 ≤ m := one_le_weightRefineWindow (by omega)
  have hm_req : 16 * restrictedRelaxationTime P π (holePartition n) /
      (stationaryExp π g * (1 / 10 : ℝ) ^ 2) ≤ (m : ℝ) := by
    have hrel : restrictedRelaxationTime P π (holePartition n) ≤ 256 * (n : ℝ) ^ 3 :=
      holeRelaxationTime_def lam w ▸ holeRelaxationTime_rough_le hlam hw
    have hden : 0 < stationaryExp π g * (1 / 10 : ℝ) ^ 2 := mul_pos hμ_pos (by norm_num)
    rw [div_le_iff₀ hden, hμ_eq]
    have h1 : 16 * (256 * (n : ℝ) ^ 3) ≤
        (1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1))) *
          ((1 / (4 * ((n : ℝ) ^ 2 + 1))) * (1 / 10 : ℝ) ^ 2) := by
      have hn2 : (0 : ℝ) < 4 * ((n : ℝ) ^ 2 + 1) := by positivity
      field_simp [hn2.ne']; norm_num
    have h2 : 1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1)) ≤ (m : ℝ) := Nat.le_ceil _
    have hprod_le : (1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1))) *
        ((1 / (4 * ((n : ℝ) ^ 2 + 1))) * (1 / 10 : ℝ) ^ 2) ≤
        (m : ℝ) * (blockMass π B * (1 / 10 : ℝ) ^ 2) :=
      mul_le_mul h2 (mul_le_mul_of_nonneg_right hmass_lb (by norm_num))
        (by positivity) (Nat.cast_nonneg m)
    nlinarith
  have hcheb : (stationaryChainLaw hP hπ_prob).real
      {ω | (1 / 10 : ℝ) * blockMass π B < |pathMean g m ω - blockMass π B|} ≤ 1 / 8 := by
    have hc := chebyshev_pathMean_prob_le_eighth hP hIrr hrev hπ_prob hspec (holePartition n)
      hg_block hg_range hμ_pos (by norm_num : (0 : ℝ) < 1 / 10) hm_pos hm_req
    change (stationaryChainLaw hP hπ_prob).real
        {ω | (1 / 10 : ℝ) * stationaryExp π g < |pathMean g m ω - stationaryExp π g|} ≤ 1 / 8
      at hc
    rwa [hμ_eq] at hc
  have hpre_eq : {ω : ℕ → MatchingSpace n |
      (fun i : Fin (t_burn + m + 1) ↦ ω i) ∈
        {p | (1 / 10 : ℝ) * blockMass π B < |prefixBlockFreq t_burn m B p - blockMass π B|}} =
      {ω | (1 / 10 : ℝ) * blockMass π B <
        |pathMean g m (fun t ↦ ω (t_burn + t)) - blockMass π B|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, prefixBlockFreq_def, pathMean_apply, g]
  rw [toReal_chainPrefixPMF_toOuterMeasure hP x₀ (t_burn + m), hpre_eq]
  have hshift := measureReal_pathMean_shift_chainLawFrom_le hP hπ_prob x₀ t_burn m g
    {y : ℝ | (1 / 10 : ℝ) * blockMass π B < |y - blockMass π B|}
  change (chainLawFrom hP x₀).real
      {ω | (1 / 10 : ℝ) * blockMass π B < |pathMean g m (fun t ↦ ω (t_burn + t)) - blockMass π B|} ≤
    (stationaryChainLaw hP hπ_prob).real
      {ω | (1 / 10 : ℝ) * blockMass π B < |pathMean g m ω - blockMass π B|} +
      tvDistVec ((P ^ t_burn) x₀) π at hshift
  linarith [hshift, hcheb, htv]

private lemma preimage_not_isAccurate_subset {n R : ℕ}
    {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hw : IsRoughHoleWeight lam w) (t_burn m : ℕ) :
    (refineWeightsFromBatch (R := R) t_burn m w) ⁻¹' {w' | ¬ IsAccurateHoleWeight lam w'} ⊆
      ⋃ B ∈ (holePartition n).parts,
        {Ω : Fin R → Fin (t_burn + m + 1) → MatchingSpace n |
          (1 / 10 : ℝ) * blockMass (jsvStationary lam w) B <
            |sampleMedian (fun r ↦ prefixBlockFreq t_burn m B (Ω r)) -
              blockMass (jsvStationary lam w) B|} := by
  classical
  have hw_pos := hw.pos hlam
  let π := jsvStationary lam w
  intro Ω hΩ
  rw [Set.mem_preimage, Set.mem_ofPred_eq] at hΩ
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at hnot
  apply hΩ
  have hp0_err : |sampleMedian (fun r ↦ prefixBlockFreq t_burn m (perfectBlock n) (Ω r)) -
      blockMass π (perfectBlock n)| ≤ (1 / 10 : ℝ) * blockMass π (perfectBlock n) :=
    hnot (perfectBlock n) (mem_holePartition_parts_iff.mpr (Or.inl rfl))
  have hp0_mem := abs_le.mp hp0_err
  have hm0_pos : 0 < blockMass π (perfectBlock n) :=
    lt_of_lt_of_le (by positivity)
      (blockMass_ge_of_isRoughHoleWeight hlam hw
        (mem_holePartition_parts_iff.mpr (Or.inl rfl)))
  have hp0_pos : 0 < sampleMedian (fun r ↦ prefixBlockFreq t_burn m (perfectBlock n) (Ω r)) := by
    linarith
  have hpuv_err : ∀ u z : Fin n,
      |sampleMedian (fun r ↦ prefixBlockFreq t_burn m (nearPerfectBlock u z) (Ω r)) -
        blockMass π (nearPerfectBlock u z)| ≤ (1 / 10 : ℝ) * blockMass π (nearPerfectBlock u z) :=
    fun u z ↦ hnot (nearPerfectBlock u z) (mem_holePartition_parts_iff.mpr (Or.inr ⟨u, z, rfl⟩))
  have hmuv_pos : ∀ u z : Fin n, 0 < blockMass π (nearPerfectBlock u z) := fun u z ↦
    lt_of_lt_of_le (by positivity)
      (blockMass_ge_of_isRoughHoleWeight hlam hw
        (mem_holePartition_parts_iff.mpr (Or.inr ⟨u, z, rfl⟩)))
  have hpuv_pos : ∀ u z : Fin n,
      0 < sampleMedian (fun r ↦ prefixBlockFreq t_burn m (nearPerfectBlock u z) (Ω r)) :=
    fun u z ↦ by linarith [(abs_le.mp (hpuv_err u z)).1, hmuv_pos u z]
  have hbranch : refineWeightsFromBatch t_burn m w Ω = Matrix.of fun u z ↦ w u z *
      (sampleMedian (fun r ↦ prefixBlockFreq t_burn m (perfectBlock n) (Ω r)) /
        sampleMedian (fun r ↦ prefixBlockFreq t_burn m (nearPerfectBlock u z) (Ω r))) := by
    rw [refineWeightsFromBatch_def]
    dsimp only
    split_ifs with hpos
    · rfl
    · exact absurd ⟨hp0_pos, hpuv_pos⟩ hpos
  rw [hbranch, isAccurateHoleWeight_iff]
  intro u z
  have hpuv_mem := abs_le.mp (hpuv_err u z)
  set p0 := sampleMedian (fun r ↦ prefixBlockFreq t_burn m (perfectBlock n) (Ω r))
  set puv := sampleMedian (fun r ↦ prefixBlockFreq t_burn m (nearPerfectBlock u z) (Ω r))
  set m0 := blockMass π (perfectBlock n)
  set muv := blockMass π (nearPerfectBlock u z)
  have hr0_lo : (9 / 10 : ℝ) ≤ p0 / m0 :=
    (le_div_iff₀ hm0_pos).mpr (by linarith [hp0_mem.1])
  have hr0_hi : p0 / m0 ≤ 11 / 10 :=
    (div_le_iff₀ hm0_pos).mpr (by linarith [hp0_mem.2])
  have hruv_lo : (9 / 10 : ℝ) ≤ puv / muv :=
    (le_div_iff₀ (hmuv_pos u z)).mpr (by linarith [hpuv_mem.1])
  have hruv_hi : puv / muv ≤ 11 / 10 :=
    (div_le_iff₀ (hmuv_pos u z)).mpr (by linarith [hpuv_mem.2])
  have hratio_eq : Matrix.of (fun u' z' ↦ w u' z' *
      (sampleMedian (fun r ↦ prefixBlockFreq t_burn m (perfectBlock n) (Ω r)) /
        sampleMedian (fun r ↦ prefixBlockFreq t_burn m (nearPerfectBlock u' z') (Ω r)))) u z /
        idealHoleWeight lam u z =
      (p0 / m0) / (puv / muv) := by
    have hid := idealHoleWeight_eq_stationary_ratio hlam hw_pos u z
    change idealHoleWeight lam u z = w u z * (m0 / muv) at hid
    rw [Matrix.of_apply, hid]
    change w u z * (p0 / puv) / (w u z * (m0 / muv)) = (p0 / m0) / (puv / muv)
    field_simp [(hw_pos u z).ne', hm0_pos.ne', (hmuv_pos u z).ne', (hpuv_pos u z).ne']
  rw [hratio_eq]
  have h911_lo : (9 / 11 : ℝ) ≤ (p0 / m0) / (puv / muv) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h119_hi : (p0 / m0) / (puv / muv) ≤ 11 / 9 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨nine_elevenths_mem_inv_sqrt_two_sqrt_two.1.trans h911_lo,
    h119_hi.trans eleven_ninths_mem_inv_sqrt_two_sqrt_two.2⟩

/-- Accuracy guarantee for `thm:hole-weight-boosting`: for `n ≥ 2`, positive activities `lam`,
rough hole weights `w`, and `0 < δ < 1`, `weightRefinementAlg lam w δ` fails to output accurate
weights with probability at most `δ` (and succeeds with probability at least `1 - δ`). -/
theorem weightRefinementAlg_accurate {n : ℕ} (hn : 2 ≤ n)
    {lam w : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hw : IsRoughHoleWeight lam w) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ((weightRefinementAlg lam w δ).toOuterMeasure
      {w' | ¬ IsAccurateHoleWeight lam w'}).toReal ≤ δ ∧
      ENNReal.ofReal (1 - δ) ≤
        (weightRefinementAlg lam w δ).toOuterMeasure {w' | IsAccurateHoleWeight lam w'} := by
  classical
  have hw_pos : ∀ u z, 0 < w u z := hw.pos hlam
  let P := jsvMatrix lam w
  let π := jsvStationary lam w
  let x₀ := MatchingSpace.perfect (maxWeightMatching lam)
  let t_burn := weightRefineBurnIn n
  let m := weightRefineWindow n
  let R := weightRefineReps n δ
  have hP := isStochasticMatrix_jsvMatrix hlam hw_pos
  let singleTrialPMF := chainPrefixPMF hP x₀ (t_burn + m)
  let batchPMF := prodPMF (fun _ : Fin R ↦ singleTrialPMF)
  let E_block (B : Finset (MatchingSpace n)) :
      Set (Fin (t_burn + m + 1) → MatchingSpace n) :=
    {p | (1 / 10 : ℝ) * blockMass π B < |prefixBlockFreq t_burn m B p - blockMass π B|}
  let F_block (B : Finset (MatchingSpace n)) :
      Set (Fin R → Fin (t_burn + m + 1) → MatchingSpace n) :=
    {Ω | (1 / 10 : ℝ) * blockMass π B <
      |sampleMedian (fun r ↦ prefixBlockFreq t_burn m B (Ω r)) - blockMass π B|}
  have hblock_med : ∀ B ∈ (holePartition n).parts,
      (batchPMF.toOuterMeasure (F_block B)).toReal ≤ δ / ((n : ℝ) ^ 2 + 1) := by
    intro B hB
    have hsub : F_block B ⊆
        {Ω | R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ Ω r ∈ E_block B)).card} := by
      intro Ω hΩ
      rw [Set.mem_ofPred_eq] at hΩ ⊢
      have hgood_lt : (univ.filter (fun r : Fin R ↦
          prefixBlockFreq t_burn m B (Ω r) ∈
            Set.Icc ((9 / 10 : ℝ) * blockMass π B) ((11 / 10 : ℝ) * blockMass π B))).card <
          R / 2 + 1 := by
        by_contra! hge
        have hmed := sampleMedian_mem_Icc_of_odd (odd_weightRefineReps n δ)
          (fun r ↦ prefixBlockFreq t_burn m B (Ω r)) hge
        rw [Set.mem_Icc] at hmed
        have habs : |sampleMedian (fun r ↦ prefixBlockFreq t_burn m B (Ω r)) - blockMass π B| ≤
            (1 / 10 : ℝ) * blockMass π B :=
          abs_le.mpr ⟨by linarith [hmed.1], by linarith [hmed.2]⟩
        linarith
      have hgood_eq : univ.filter (fun r : Fin R ↦ prefixBlockFreq t_burn m B (Ω r) ∈
          Set.Icc ((9 / 10 : ℝ) * blockMass π B) ((11 / 10 : ℝ) * blockMass π B)) =
          univ.filter (fun r : Fin R ↦ ¬ (Ω r ∈ E_block B)) := by
        ext r; simp only [mem_filter, mem_univ, true_and, Set.mem_Icc, E_block,
          Set.mem_ofPred_eq, not_lt, abs_le]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
        (p := fun r : Fin R ↦ Ω r ∈ E_block B)
      rw [card_univ, Fintype.card_fin, ← hgood_eq] at hpart
      obtain ⟨k, hkR⟩ := odd_weightRefineReps n δ
      omega
    have hmono : (batchPMF.toOuterMeasure (F_block B)).toReal ≤
        (batchPMF.toOuterMeasure
          {Ω | R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ Ω r ∈ E_block B)).card}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top batchPMF _) (batchPMF.toOuterMeasure.mono hsub)
    have hchernoff := prodPMF_median_badCount_le_exp (odd_weightRefineReps n δ)
      (fun _ : Fin R ↦ singleTrialPMF) (fun _ ↦ E_block B)
      (fun _ ↦ singleTrial_block_fail_le hn hlam hw hB)
    have hexp_le : Real.exp (-((R : ℝ) / 8)) ≤ δ / ((n : ℝ) ^ 2 + 1) := by
      have hR_ge : 8 * Real.log (((n : ℝ) ^ 2 + 1) / δ) ≤ (R : ℝ) :=
        eight_log_le_weightRefineReps n
      have hpos : 0 < δ / ((n : ℝ) ^ 2 + 1) := by positivity
      have hlog : Real.log (((n : ℝ) ^ 2 + 1) / δ) = -Real.log (δ / ((n : ℝ) ^ 2 + 1)) := by
        rw [show (((n : ℝ) ^ 2 + 1) / δ) = (δ / ((n : ℝ) ^ 2 + 1))⁻¹ by field_simp [hδ0.ne'],
          Real.log_inv]
      calc Real.exp (-((R : ℝ) / 8))
          ≤ Real.exp (Real.log (δ / ((n : ℝ) ^ 2 + 1))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = δ / ((n : ℝ) ^ 2 + 1) := Real.exp_log hpos
    exact hmono.trans (hchernoff.trans hexp_le)
  have hpre_acc := preimage_not_isAccurate_subset (R := R) hlam hw t_burn m
  have hfail : ((weightRefinementAlg lam w δ).toOuterMeasure
      {w' | ¬ IsAccurateHoleWeight lam w'}).toReal ≤ δ := by
    rw [weightRefinementAlg_eq_map δ hlam hw_pos, PMF.toOuterMeasure_map_apply]
    have h1 : (batchPMF.toOuterMeasure
        (refineWeightsFromBatch t_burn m w ⁻¹' {w' | ¬ IsAccurateHoleWeight lam w'})).toReal ≤
        (batchPMF.toOuterMeasure (⋃ B ∈ (holePartition n).parts, F_block B)).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top batchPMF _) (batchPMF.toOuterMeasure.mono hpre_acc)
    have h2 : (batchPMF.toOuterMeasure (⋃ B ∈ (holePartition n).parts, F_block B)).toReal ≤
        ∑ B ∈ (holePartition n).parts, (batchPMF.toOuterMeasure (F_block B)).toReal :=
      toReal_toOuterMeasure_biUnion_finset_le batchPMF _ _
    have h3 : ∑ B ∈ (holePartition n).parts, (batchPMF.toOuterMeasure (F_block B)).toReal ≤ δ :=
      (sum_le_sum fun B hB ↦ hblock_med B hB).trans_eq (by
        rw [sum_const, card_holePartition_parts, nsmul_eq_mul, Nat.cast_add, Nat.cast_pow,
          Nat.cast_one]
        have hpos : (n : ℝ) ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hpos])
    exact h1.trans (h2.trans h3)
  refine ⟨hfail, ?_⟩
  simpa only [Set.compl_ofPred, Classical.not_not] using
    ofReal_one_sub_le_toOuterMeasure_compl (weightRefinementAlg lam w δ) hfail

/-- Explicit $O(n^5 \log n \log(2n / \delta))$ transition-count bound for `weightRefinementAlg`:
for all `2 ≤ n` and `0 < δ < 1`, `weightRefineCost n δ ≤ C * n^5 * log n * log(2 n / δ)`. -/
theorem weightRefineCost_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    (weightRefineCost n δ : ℝ) ≤
      16 * 10 ^ 8 * (n : ℝ) ^ 5 * Real.log (n : ℝ) * Real.log (2 * (n : ℝ) / δ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 1 / 2 ≤ Real.log (n : ℝ) :=
    (by linarith [half_le_log_two] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hn2)
  have hlog_nd : 1 ≤ Real.log (2 * (n : ℝ) / δ) := by
    have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [half_le_log_two]
    calc (1 : ℝ) ≤ 2 * Real.log 2 := h1
      _ = Real.log 4 := by
          have := Real.log_pow (2 : ℝ) 2
          norm_num at this ⊢; linarith
      _ ≤ Real.log (2 * (n : ℝ) / δ) := Real.log_le_log (by norm_num) h4
  have hburn : (weightRefineBurnIn n : ℝ) ≤ 32768 * (n : ℝ) ^ 5 * Real.log (n : ℝ) := by
    have hb := burnInSteps_rough_le hn (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
    have h8n : (n : ℝ) / (1 / 8 : ℝ) = 8 * (n : ℝ) := by ring
    rw [h8n] at hb
    calc (weightRefineBurnIn n : ℝ)
        ≤ 8192 * (n : ℝ) ^ 5 * Real.log (8 * (n : ℝ)) := hb
      _ ≤ 8192 * (n : ℝ) ^ 5 * (4 * Real.log (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.log (8 * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 4) :=
                Real.log_le_log (by positivity) (by nlinarith [show (8 : ℝ) ≤ n ^ 3 by nlinarith])
            _ = 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      _ = 32768 * (n : ℝ) ^ 5 * Real.log (n : ℝ) := by ring
  have hwin : (weightRefineWindow n : ℝ) ≤ 4200000 * (n : ℝ) ^ 5 * Real.log (n : ℝ) := by
    rw [weightRefineWindow_def]
    have hceil : (⌈1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1))⌉₊ : ℝ) ≤
        1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hn_sq1 : (n : ℝ) ^ 2 + 1 ≤ (5 / 4 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
    have hn5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    have hmain : 1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1)) + 1 ≤
        2050000 * (n : ℝ) ^ 5 := by
      have hmul : 1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1)) ≤
          1600 * (256 * (n : ℝ) ^ 3) * (4 * ((5 / 4 : ℝ) * (n : ℝ) ^ 2)) := by
        gcongr
      linarith
    calc (⌈1600 * (256 * (n : ℝ) ^ 3) * (4 * ((n : ℝ) ^ 2 + 1))⌉₊ : ℝ)
        ≤ 2050000 * (n : ℝ) ^ 5 := hceil.trans hmain
      _ ≤ 2050000 * (n : ℝ) ^ 5 * (2 * Real.log (n : ℝ)) := by
          nlinarith [show (1 : ℝ) ≤ 2 * Real.log (n : ℝ) by linarith]
      _ ≤ 4200000 * (n : ℝ) ^ 5 * Real.log (n : ℝ) := by linarith
  have hreps : (weightRefineReps n δ : ℝ) ≤ 19 * Real.log (2 * (n : ℝ) / δ) := by
    rw [weightRefineReps_def]; push_cast
    have harg_ge : 1 ≤ ((n : ℝ) ^ 2 + 1) / δ := by
      rw [one_le_div hδ0]; nlinarith
    have hceil : (⌈4 * Real.log (((n : ℝ) ^ 2 + 1) / δ)⌉₊ : ℝ) ≤
        4 * Real.log (((n : ℝ) ^ 2 + 1) / δ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.log_nonneg harg_ge))).le
    have hsq_le : ((n : ℝ) ^ 2 + 1) / δ ≤ (2 * (n : ℝ) / δ) ^ 2 := by
      have hn1 : (n : ℝ) ^ 2 + 1 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
      have hδ_le : 1 / δ ≤ 1 / δ ^ 2 := by
        rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith
      calc ((n : ℝ) ^ 2 + 1) / δ = ((n : ℝ) ^ 2 + 1) * (1 / δ) := by ring
        _ ≤ (4 * (n : ℝ) ^ 2) * (1 / δ ^ 2) :=
            mul_le_mul hn1 hδ_le (by positivity) (by positivity)
        _ = (2 * (n : ℝ) / δ) ^ 2 := by ring
    have hlog_le : Real.log (((n : ℝ) ^ 2 + 1) / δ) ≤ 2 * Real.log (2 * (n : ℝ) / δ) := by
      calc Real.log (((n : ℝ) ^ 2 + 1) / δ)
          ≤ Real.log ((2 * (n : ℝ) / δ) ^ 2) := Real.log_le_log (by positivity) hsq_le
        _ = 2 * Real.log (2 * (n : ℝ) / δ) := by rw [Real.log_pow]; norm_num
    nlinarith
  rw [weightRefineCost_def, Nat.cast_mul, Nat.cast_add]
  have hstep : (weightRefineBurnIn n : ℝ) + (weightRefineWindow n : ℝ) ≤
      4300000 * (n : ℝ) ^ 5 * Real.log (n : ℝ) := by linarith
  have hmul :
      (weightRefineReps n δ : ℝ) * ((weightRefineBurnIn n : ℝ) + (weightRefineWindow n : ℝ)) ≤
        (19 * Real.log (2 * (n : ℝ) / δ)) * (4300000 * (n : ℝ) ^ 5 * Real.log (n : ℝ)) :=
    mul_le_mul hreps hstep (by positivity) (by positivity)
  have hconst : (19 : ℝ) * 4300000 ≤ 16 * 10 ^ 8 := by norm_num
  have hlog_prod : 0 ≤ (n : ℝ) ^ 5 * Real.log (n : ℝ) * Real.log (2 * (n : ℝ) / δ) := by
    positivity
  calc (weightRefineReps n δ : ℝ) * ((weightRefineBurnIn n : ℝ) + (weightRefineWindow n : ℝ))
      ≤ 19 * 4300000 * ((n : ℝ) ^ 5 * Real.log (n : ℝ) * Real.log (2 * (n : ℝ) / δ)) := by
        linarith
    _ ≤ (16 * 10 ^ 8) * ((n : ℝ) ^ 5 * Real.log (n : ℝ) * Real.log (2 * (n : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_right hconst hlog_prod
    _ = 16 * 10 ^ 8 * (n : ℝ) ^ 5 * Real.log (n : ℝ) * Real.log (2 * (n : ℝ) / δ) := by ring

end WeightBoostingProof

end Papers.arxiv_2608_26599
