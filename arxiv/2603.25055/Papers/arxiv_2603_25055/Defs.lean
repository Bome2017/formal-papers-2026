module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Stepanov, "Kendall Correlation
   Coefficient for non-Identically Distributed Variables", arXiv:2603.25055,
   https://arxiv.org/abs/2603.25055v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for Non-Identical Kendall Correlation Coefficients

This module defines the sample and theoretical Kendall correlation coefficients for
non-identically distributed bivariate observations `(X_1, Y_1), ..., (X_n, Y_n)` from
Section 1 of Alexei Stepanov, *"Kendall Correlation Coefficient for non-Identically Distributed
Variables"* (`arXiv:2603.25055v1`), connecting them to the canonical `TauCeti` and `PaperLib`
carriers (`TauCeti.orderStatistic`, `ProbabilityTheory.jointCdf`, `ProbabilityTheory.kendallTau`,
and `ProbabilityTheory.kendallUStat`).

## Main declarations

* `Papers.arxiv_2603_25055.concomitant`,
  `Papers.arxiv_2603_25055.concomitantConcordanceInd`,
  `Papers.arxiv_2603_25055.rankKendallTau`,
  `Papers.arxiv_2603_25055.rankKendallTauRV`: concomitant `Y_{j,n}` of the `j`-th order
  statistic `X_{j,n}`, concordance indicator `I_{ji} = 1_{Y_{j,n} ≤ Y_{i,n}}`, and the rank
  Kendall correlation coefficient `\tilde{τ}_n` (Equation `(1.1)`).
* `Papers.arxiv_2603_25055.rankKendallTau_eq_kendallUStat`: equivalence between `\tilde{τ}_n`
  and `ProbabilityTheory.kendallUStat` when there are no ties.
* `Papers.arxiv_2603_25055.jointLaw`,
  `Papers.arxiv_2603_25055.crossConcordanceProb`,
  `Papers.arxiv_2603_25055.lawCrossConcordance`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTau`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws`: pairwise cross-concordance
  probabilities `p_{ji} = P(X_j ≤ X_i, Y_j ≤ Y_i)` and the theoretical non-identical Kendall
  correlation coefficient `τ_n` (Equation `(1.2)`).
* `Papers.arxiv_2603_25055.nonIdenticalKendallTau_eq_integral_jointCdf`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_eq_integral_density`,
  `Papers.arxiv_2603_25055.nonIdenticalKendallTauOfLaws_const`: equivalence of all three
  representations in Equation `(1.2)` and reduction to `ProbabilityTheory.kendallTau` in the
  i.i.d. case.
* `Papers.arxiv_2603_25055.ae_ne_of_indepFun_nullSingletonClass`,
  `Papers.arxiv_2603_25055.ae_injective_of_iIndepFun_nullSingletonClass`,
  `Papers.arxiv_2603_25055.nullSingletonClass_map_of_absolutelyContinuous`: almost-sure
  distinctness of independent atom-free or absolutely continuous random variables.

## Source correspondence

* Section 1 (`Kendall_non-Identically_Distributed.tex`, lines 101–106, Equation `(1.1)`):
  `concomitant`, `concomitantConcordanceInd`, `rankKendallTau`, `rankKendallTauRV`,
  `rankKendallTau_eq_kendallUStat`.
* Section 1 (`Kendall_non-Identically_Distributed.tex`, lines 133–139, Equation `(1.2)`):
  `jointLaw`, `crossConcordanceProb`, `lawCrossConcordance`, `nonIdenticalKendallTau`,
  `nonIdenticalKendallTauOfLaws`, `nonIdenticalKendallTau_eq_integral_jointCdf`,
  `nonIdenticalKendallTauOfLaws_eq_integral_density`, `nonIdenticalKendallTauOfLaws_const`.

## Formalization Notes

* In Equation `(1.2)` (`Kendall_non-Identically_Distributed.tex`, lines 134–138), the first two
  lines write `E[F_i(X_j, Y_j)] = \int F_i(x, y) f_j(x, y)\,dx\,dy = P(X_i ≤ X_j, Y_i ≤ Y_j)`,
  whereas the third line writes `P(X_j ≤ X_i, Y_j ≤ Y_i)`. While the two summands swap
  `i ↔ j` termwise, the double sums over all `i ≠ j` coincide identically; our lemmas prove
  both the exact termwise identity `P(X_i ≤ X_j, Y_i ≤ Y_j) = E[F_i(X_j, Y_j)]` and the
  double-sum equivalence in Equation `(1.2)`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2603_25055

/-! ### 1. Order Statistics, Concomitants, and Rank Kendall Coefficient -/

/-- The `j`-th **concomitant** `Y_{j,n}` of the `j`-th order statistic
`X_{j,n} = TauCeti.orderStatistic j x = x (Tuple.sort x j)` for a bivariate sample `(x, y)`. -/
def concomitant {n : ℕ} (x y : Fin n → ℝ) (j : Fin n) : ℝ :=
  y (Tuple.sort x j)

/-- Definitional unfolding of `concomitant`. -/
theorem concomitant_def {n : ℕ} (x y : Fin n → ℝ) (j : Fin n) :
    concomitant x y j = y (Tuple.sort x j) := rfl

/-- When the `x` coordinates are pairwise distinct, if `x m` equals the `j`-th order statistic
`TauCeti.orderStatistic j x`, then the `j`-th concomitant is `y m`. -/
theorem eq_concomitant_of_eq_orderStatistic {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) {m j : Fin n} (hm : x m = TauCeti.orderStatistic j x) :
    concomitant x y j = y m := by
  have hidx : m = Tuple.sort x j := hx (hm.trans (TauCeti.orderStatistic_def j x))
  rw [concomitant_def, hidx]

private lemma sort_eq_iff {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Tuple.sort x = σ ↔
      ∀ j k : Fin n, j < k → x (σ j) < x (σ k) ∨ (x (σ j) = x (σ k) ∧ σ j < σ k) := by
  constructor
  · rintro rfl j k hjk
    have hlt := (Tuple.graphEquiv₂ x).strictMono hjk
    rw [Tuple.graphEquiv₂_apply, Tuple.graphEquiv₂_apply] at hlt
    exact (Prod.Lex.lt_iff).mp hlt
  · intro h
    ext k
    have hstrict : StrictMono (fun i : Fin n ↦ toLex (x (σ i), σ i)) := by
      intro j i hji
      exact (Prod.Lex.lt_iff).mpr (h j i hji)
    let f : Fin n ↪o Tuple.graph x :=
      ⟨⟨fun i ↦ ⟨toLex (x (σ i), σ i), Finset.mem_image.mpr ⟨σ i, Finset.mem_univ _, rfl⟩⟩,
        fun i₁ i₂ hi ↦ hstrict.injective (Subtype.mk.inj hi)⟩,
        fun {i₁ i₂} ↦ hstrict.le_iff_le⟩
    have hcard : Fintype.card (Fin n) = Fintype.card (Tuple.graph x) := by
      simp [Tuple.graph.card x]
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩).2
    let e : Fin n ≃o Tuple.graph x :=
      RelIso.ofSurjective f hsurj
    have heq : ∀ m : ℕ, ∀ (hm : m < n), e ⟨m, hm⟩ = Tuple.graphEquiv₂ x ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        let i : Fin n := ⟨m, hm⟩
        rcases lt_trichotomy (e i) (Tuple.graphEquiv₂ x i) with hlt | heq_i | hgt
        · obtain ⟨j, hj⟩ := (Tuple.graphEquiv₂ x).surjective (e i)
          have hji : j < i := (Tuple.graphEquiv₂ x).lt_iff_lt.mp (hj.symm ▸ hlt)
          have hj_eq := ih j.1 hji j.2
          rw [← hj_eq] at hj
          have : j = i := e.injective hj
          exact absurd this hji.ne
        · exact heq_i
        · obtain ⟨j, hj⟩ := e.surjective (Tuple.graphEquiv₂ x i)
          have hji : j < i := e.lt_iff_lt.mp (hj.symm ▸ hgt)
          have hj_eq := ih j.1 hji j.2
          rw [hj_eq] at hj
          have : j = i := (Tuple.graphEquiv₂ x).injective hj
          exact absurd this hji.ne
    have happ : (e k).1.2 = (Tuple.graphEquiv₂ x k).1.2 :=
      congrArg (fun g : Tuple.graph x ↦ g.1.2) (heq k.1 k.2)
    have h1 : (e k).1.2 = σ k := by
      change (f k).1.2 = σ k
      rfl
    have h2 : (Tuple.graphEquiv₂ x k).1.2 = Tuple.sort x k := by
      rw [Tuple.graphEquiv₂_apply]
      simp [Tuple.graphEquiv₁]
    exact congrArg Fin.val (h2.symm.trans (happ.symm.trans h1))

/-- Borel measurability of `fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ concomitant p.1 p.2 j`. -/
@[fun_prop]
theorem measurable_concomitant {n : ℕ} (j : Fin n) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ concomitant p.1 p.2 j := by
  classical
  have hrepr : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ concomitant p.1 p.2 j) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin n),
        if Tuple.sort p.1 = σ then p.2 (σ j) else 0 := by
    ext p
    rw [concomitant_def, Finset.sum_eq_single (Tuple.sort p.1)]
    · simp
    · intro σ _ hσ
      simp [hσ.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hrepr]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  have hset : MeasurableSet {x : Fin n → ℝ | Tuple.sort x = σ} := by
    have heq : {x : Fin n → ℝ | Tuple.sort x = σ} =
        ⋂ (p : Fin n × Fin n) (_ : p.1 < p.2),
          {x : Fin n → ℝ |
            x (σ p.1) < x (σ p.2) ∨ (x (σ p.1) = x (σ p.2) ∧ σ p.1 < σ p.2)} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_iInter, Prod.forall, sort_eq_iff]
    rw [heq]
    refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hm1 : Measurable fun x : Fin n → ℝ ↦ x (σ p.1) := measurable_pi_apply (σ p.1)
    have hm2 : Measurable fun x : Fin n → ℝ ↦ x (σ p.2) := measurable_pi_apply (σ p.2)
    rw [Set.ofPred_or, Set.ofPred_and]
    exact (measurableSet_lt hm1 hm2).union
      ((measurableSet_eq_fun hm1 hm2).inter (MeasurableSet.const _))
  exact Measurable.ite (hset.preimage measurable_fst)
    ((measurable_pi_apply (σ j)).comp measurable_snd) measurable_const

/-- The **concomitant concordance indicator** `I_{ji} = 1_{Y_{j,n} ≤ Y_{i,n}}`. -/
def concomitantConcordanceInd {n : ℕ} (x y : Fin n → ℝ) (j i : Fin n) : ℝ :=
  if concomitant x y j ≤ concomitant x y i then 1 else 0

/-- Definitional unfolding of `concomitantConcordanceInd`. -/
theorem concomitantConcordanceInd_def {n : ℕ} (x y : Fin n → ℝ) (j i : Fin n) :
    concomitantConcordanceInd x y j i =
      if concomitant x y j ≤ concomitant x y i then 1 else 0 := rfl

/-- Evaluation of `concomitantConcordanceInd` when `Y_{j,n} ≤ Y_{i,n}`. -/
@[simp]
theorem concomitantConcordanceInd_of_le {n : ℕ} {x y : Fin n → ℝ} {j i : Fin n}
    (h : concomitant x y j ≤ concomitant x y i) :
    concomitantConcordanceInd x y j i = 1 :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Evaluation of `concomitantConcordanceInd` when `Y_{i,n} < Y_{j,n}`. -/
@[simp]
theorem concomitantConcordanceInd_of_gt {n : ℕ} {x y : Fin n → ℝ} {j i : Fin n}
    (h : concomitant x y i < concomitant x y j) :
    concomitantConcordanceInd x y j i = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

/-- Nonnegativity of `concomitantConcordanceInd`. -/
theorem concomitantConcordanceInd_nonneg {n : ℕ} (x y : Fin n → ℝ) (j i : Fin n) :
    0 ≤ concomitantConcordanceInd x y j i := by
  rw [concomitantConcordanceInd_def]
  split_ifs <;> norm_num

/-- Upper bound `concomitantConcordanceInd x y j i ≤ 1`. -/
theorem concomitantConcordanceInd_le_one {n : ℕ} (x y : Fin n → ℝ) (j i : Fin n) :
    concomitantConcordanceInd x y j i ≤ 1 := by
  rw [concomitantConcordanceInd_def]
  split_ifs <;> norm_num

/-- Idempotence `I_{ji} ^ 2 = I_{ji}` of the concomitant concordance indicator. -/
@[simp]
theorem concomitantConcordanceInd_sq {n : ℕ} (x y : Fin n → ℝ) (j i : Fin n) :
    concomitantConcordanceInd x y j i ^ 2 = concomitantConcordanceInd x y j i := by
  rw [concomitantConcordanceInd_def]
  split_ifs <;> norm_num

/-- Borel measurability of `concomitantConcordanceInd`. -/
@[fun_prop]
theorem measurable_concomitantConcordanceInd {n : ℕ} (j i : Fin n) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      concomitantConcordanceInd p.1 p.2 j i :=
  Measurable.ite (measurableSet_le (measurable_concomitant j) (measurable_concomitant i))
    measurable_const measurable_const

/-- The **rank Kendall correlation coefficient** `\tilde{τ}_n` defined in Equation `(1.1)` via
concomitants of order statistics:
`\tilde{τ}_n = (4 / (n (n - 1))) ∑_{i} ∑_{j < i} I_{ji} - 1`. -/
def rankKendallTau {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  4 * (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) /
    ((n : ℝ) * ((n : ℝ) - 1)) - 1

/-- Definitional unfolding of `rankKendallTau`. -/
theorem rankKendallTau_def {n : ℕ} (x y : Fin n → ℝ) :
    rankKendallTau x y =
      4 * (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1 := rfl

/-- Rewriting the nested `Iio` sum in `rankKendallTau` as a single sum over ordered pairs
`p.1 < p.2` in `Fin n × Fin n`. -/
theorem rankKendallTau_eq_sum_lt {n : ℕ} (x y : Fin n → ℝ) :
    rankKendallTau x y =
      4 * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        concomitantConcordanceInd x y p.1 p.2) / ((n : ℝ) * ((n : ℝ) - 1)) - 1 := by
  rw [rankKendallTau_def]
  congr 3
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- When both `x` and `y` have distinct entries (`Function.Injective`), the concomitant-based
rank Kendall coefficient `rankKendallTau x y` coincides with the canonical U-statistic
`ProbabilityTheory.kendallUStat (fun i ↦ (x i, y i))`. -/
theorem rankKendallTau_eq_kendallUStat {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    rankKendallTau x y = ProbabilityTheory.kendallUStat (fun i ↦ (x i, y i)) := by
  let σ := Tuple.sort x
  have hmono : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hsum :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        ProbabilityTheory.concordanceKernel (x p.1, y p.1) (x p.2, y p.2) =
      2 * (2 * (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) -
        ((n : ℝ) * ((n : ℝ) - 1)) / 2) := by
    have hperm :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          ProbabilityTheory.concordanceKernel (x p.1, y p.1) (x p.2, y p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          ProbabilityTheory.concordanceKernel (x (σ p.1), y (σ p.1)) (x (σ p.2), y (σ p.2)) := by
      refine Finset.sum_bij (fun p _ ↦ (σ.symm p.1, σ.symm p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact σ.symm.injective.ne hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (σ.symm.injective (Prod.mk.inj h).1) (σ.symm.injective (Prod.mk.inj h).2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(σ q.1, σ q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact σ.injective.ne hq
      · intro p _
        simp only [Equiv.apply_symm_apply]
    rw [hperm]
    have hsplit :
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)) =
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    rw [hsplit, Finset.sum_union hdisj]
    have hswap :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
          ProbabilityTheory.concordanceKernel (x (σ p.1), y (σ p.1)) (x (σ p.2), y (σ p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ProbabilityTheory.concordanceKernel (x (σ p.1), y (σ p.1)) (x (σ p.2), y (σ p.2)) := by
      refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        simpa using hp
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro q hq
        exact ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩
      · intro p _
        exact ProbabilityTheory.concordanceKernel_comm _ _
    rw [hswap, ← two_mul]
    congr 1
    have hterm :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ProbabilityTheory.concordanceKernel (x (σ p.1), y (σ p.1)) (x (σ p.2), y (σ p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (2 * concomitantConcordanceInd x y p.1 p.2 - 1) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hxlt : x (σ p.1) < x (σ p.2) := hmono hp
      have hyne : y (σ p.1) ≠ y (σ p.2) := hy.ne (σ.injective.ne hp.ne)
      rw [ProbabilityTheory.concordanceKernel_eq_mul_sign,
        Real.sign_of_neg (sub_neg.mpr hxlt)]
      rcases lt_or_gt_of_ne hyne with hylt | hygt
      · have hle : concomitant x y p.1 ≤ concomitant x y p.2 := hylt.le
        rw [Real.sign_of_neg (sub_neg.mpr hylt), concomitantConcordanceInd_of_le hle]
        norm_num
      · have hgt : concomitant x y p.2 < concomitant x y p.1 := hygt
        rw [Real.sign_of_pos (sub_pos.mpr hygt), concomitantConcordanceInd_of_gt hgt]
        norm_num
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card : ℝ) =
        ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
      have hnat : 2 * (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card =
          n * (n - 1) := by
        have htot : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card =
            n * (n - 1) := by
          have hoff : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)) =
              (Finset.univ : Finset (Fin n)).offDiag := by
            ext p
            simp [Finset.mem_offDiag]
          rw [hoff, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
            omega
        rw [← htot, hsplit, Finset.card_union_of_disjoint hdisj]
        have hcard_eq : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)).card =
            (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card := by
          refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
          · intro p hp; simpa using hp
          · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
          · intro q hq; exact ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩
        omega
      cases n with
      | zero => simp at hnat ⊢
      | succ m =>
        have hcast : (2 : ℝ) * ((Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦
            p.1 < p.2)).card : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
    rw [hcard]
    have hsum_eq :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          concomitantConcordanceInd x y p.1 p.2) =
        ∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [hsum_eq]
  rw [rankKendallTau_def, ProbabilityTheory.kendallUStat_def, hsum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  field_simp [hn0, hn1]
  ring

/-- Pointwise bound `|rankKendallTau x y| ≤ 1` for `2 ≤ n`. -/
theorem abs_rankKendallTau_le_one {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    |rankKendallTau x y| ≤ 1 := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      concomitantConcordanceInd_nonneg x y j i
  have hcard_iio : ∀ i : Fin n, (Finset.Iio i).card = (i : ℕ) := fun i ↦ Fin.card_Iio i
  have hsum_le : (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) ≤
      ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
    calc (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i)
        ≤ ∑ i : Fin n, ∑ _j ∈ Finset.Iio i, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            concomitantConcordanceInd_le_one x y j i
      _ = ∑ i : Fin n, (i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [hcard_iio]
      _ = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
          have hnat : (∑ i : Fin n, (i : ℕ)) * 2 = n * (n - 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id_mul_two]
          cases n with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel] at hnat
            have hcast : (∑ i : Fin (m + 1), (i : ℝ)) * 2 =
                ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
              exact_mod_cast hnat
            push_cast at hcast ⊢
            linarith
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    nlinarith
  rw [rankKendallTau_def, abs_le]
  constructor
  · have hq : 0 ≤ 4 * (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by positivity
    linarith
  · have hq : 4 * (∑ i : Fin n, ∑ j ∈ Finset.Iio i, concomitantConcordanceInd x y j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 := by
      rw [div_le_iff₀ hden]
      linarith
    linarith

/-- Membership `rankKendallTau x y ∈ Set.Icc (-1) 1` for `2 ≤ n`. -/
theorem rankKendallTau_mem_Icc {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) :
    rankKendallTau x y ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_rankKendallTau_le_one hn x y)

private lemma measurable_sum_concomitantConcordanceInd {n : ℕ}
    (t : Finset (Fin n × Fin n)) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ q ∈ t, concomitantConcordanceInd p.1 p.2 q.1 q.2 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert q t hq ih =>
    have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ r ∈ insert q t, concomitantConcordanceInd p.1 p.2 r.1 r.2) =
        fun p ↦ concomitantConcordanceInd p.1 p.2 q.1 q.2 +
          ∑ r ∈ t, concomitantConcordanceInd p.1 p.2 r.1 r.2 := by
      ext p
      exact Finset.sum_insert hq
    rw [hfun]
    exact (measurable_concomitantConcordanceInd q.1 q.2).add ih

/-- Borel measurability of `rankKendallTau`. -/
@[fun_prop]
theorem measurable_rankKendallTau {n : ℕ} :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ rankKendallTau p.1 p.2 := by
  have hrepr : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ rankKendallTau p.1 p.2) =
      fun p ↦ (4 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2),
          concomitantConcordanceInd p.1 p.2 q.1 q.2) - 1 := by
    ext p
    rw [rankKendallTau_eq_sum_lt]
    ring
  rw [hrepr]
  exact ((measurable_sum_concomitantConcordanceInd _).const_mul _).sub_const 1

/-- The rank Kendall correlation coefficient `\tilde{τ}_n(ω)` as a random variable on `Ω`. -/
def rankKendallTauRV {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  rankKendallTau (fun i ↦ X i ω) (fun i ↦ Y i ω)

/-- Definitional unfolding of `rankKendallTauRV`. -/
theorem rankKendallTauRV_def {Ω : Type*} {n : ℕ} (X Y : Fin n → Ω → ℝ) (ω : Ω) :
    rankKendallTauRV X Y ω = rankKendallTau (fun i ↦ X i ω) (fun i ↦ Y i ω) := rfl

/-- Measurability of `rankKendallTauRV X Y` when each `X i` and `Y i` is measurable. -/
@[fun_prop]
theorem measurable_rankKendallTauRV {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X Y : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    Measurable (rankKendallTauRV X Y) :=
  Measurable.comp (g := fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ rankKendallTau p.1 p.2)
    (f := fun ω ↦ ((fun i ↦ X i ω), (fun i ↦ Y i ω)))
    measurable_rankKendallTau ((Measurable.of_eval hX).prodMk (Measurable.of_eval hY))

/-! ### 2. Theoretical Non-Identical Kendall Coefficient and Equation (1.2) -/

/-- The joint distribution `P_i = μ.map (fun ω ↦ (X i ω, Y i ω))` on `ℝ × ℝ` of `(X_i, Y_i)`. -/
def jointLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X Y : Fin n → Ω → ℝ) (i : Fin n) : Measure (ℝ × ℝ) :=
  μ.map (fun ω ↦ (X i ω, Y i ω))

/-- Definitional unfolding of `jointLaw`. -/
theorem jointLaw_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X Y : Fin n → Ω → ℝ) (i : Fin n) :
    jointLaw μ X Y i = μ.map (fun ω ↦ (X i ω, Y i ω)) := rfl

/-- `jointLaw μ X Y i` is a probability measure whenever `μ` is a probability measure and
`(X i, Y i)` is measurable. -/
theorem isProbabilityMeasure_jointLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ} {i : Fin n}
    (hX : Measurable (X i)) (hY : Measurable (Y i)) :
    IsProbabilityMeasure (jointLaw μ X Y i) := by
  have : AEMeasurable (fun ω ↦ (X i ω, Y i ω)) μ := (hX.prodMk hY).aemeasurable
  rw [jointLaw_def]
  infer_instance

/-- Evaluation of the canonical bivariate CDF `ProbabilityTheory.jointCdf (jointLaw μ X Y i) x y`
as `P(X_i ≤ x, Y_i ≤ y)`. -/
theorem jointCdf_jointLaw_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {X Y : Fin n → Ω → ℝ} {i : Fin n}
    (hX : Measurable (X i)) (hY : Measurable (Y i)) (x y : ℝ) :
    ProbabilityTheory.jointCdf (jointLaw μ X Y i) x y =
      μ.real {ω | X i ω ≤ x ∧ Y i ω ≤ y} := by
  rw [ProbabilityTheory.jointCdf_def, jointLaw_def,
    map_measureReal_apply (hX.prodMk hY) (measurableSet_Iic.prod measurableSet_Iic)]
  rfl

/-- Pairwise **cross-concordance probability** `p_{ji} = P(X_j ≤ X_i, Y_j ≤ Y_i)` from
Equation `(1.2)`. -/
def crossConcordanceProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X Y : Fin n → Ω → ℝ) (j i : Fin n) : ℝ :=
  μ.real {ω | X j ω ≤ X i ω ∧ Y j ω ≤ Y i ω}

/-- Definitional unfolding of `crossConcordanceProb`. -/
theorem crossConcordanceProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X Y : Fin n → Ω → ℝ) (j i : Fin n) :
    crossConcordanceProb μ X Y j i = μ.real {ω | X j ω ≤ X i ω ∧ Y j ω ≤ Y i ω} := rfl

/-- Nonnegativity of `crossConcordanceProb`. -/
theorem crossConcordanceProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X Y : Fin n → Ω → ℝ) (j i : Fin n) :
    0 ≤ crossConcordanceProb μ X Y j i :=
  measureReal_nonneg

/-- Upper bound `crossConcordanceProb μ X Y j i ≤ 1` for a probability measure `μ`. -/
theorem crossConcordanceProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (X Y : Fin n → Ω → ℝ) (j i : Fin n) :
    crossConcordanceProb μ X Y j i ≤ 1 :=
  measureReal_le_one

private lemma measurable_jointCdf (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    Measurable fun z : ℝ × ℝ ↦ ProbabilityTheory.jointCdf π z.1 z.2 := by
  let g : ℕ → ℝ × ℝ → ℝ := fun m z ↦
    ProbabilityTheory.jointCdf π ((⌈(2 : ℝ) ^ m * z.1⌉ : ℝ) / (2 : ℝ) ^ m)
      ((⌈(2 : ℝ) ^ m * z.2⌉ : ℝ) / (2 : ℝ) ^ m)
  have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m ↦ by
    have hmono1 : Monotone fun x : ℝ ↦ ⌈(2 : ℝ) ^ m * x⌉ := fun _ _ hab ↦
      Int.ceil_mono (mul_le_mul_of_nonneg_left hab (by positivity))
    have h1 : Measurable fun z : ℝ × ℝ ↦ ⌈(2 : ℝ) ^ m * z.1⌉ :=
      hmono1.measurable.comp measurable_fst
    have h2 : Measurable fun z : ℝ × ℝ ↦ ⌈(2 : ℝ) ^ m * z.2⌉ :=
      hmono1.measurable.comp measurable_snd
    have hpair : Measurable fun z : ℝ × ℝ ↦ (⌈(2 : ℝ) ^ m * z.1⌉, ⌈(2 : ℝ) ^ m * z.2⌉) :=
      h1.prodMk h2
    exact (measurable_of_countable
      (f := fun q : ℤ × ℤ ↦ ProbabilityTheory.jointCdf π
        ((q.1 : ℝ) / (2 : ℝ) ^ m) ((q.2 : ℝ) / (2 : ℝ) ^ m))).comp hpair
  have hceil_anti : ∀ x : ℝ, Antitone fun m : ℕ ↦ (⌈(2 : ℝ) ^ m * x⌉ : ℝ) / (2 : ℝ) ^ m := by
    intro x a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      refine le_trans ?_ ih
      dsimp only
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      have hceil : ⌈2 * ((2 : ℝ) ^ k * x)⌉ ≤ 2 * ⌈(2 : ℝ) ^ k * x⌉ := by
        rw [Int.ceil_le]
        push_cast
        have hx := Int.le_ceil ((2 : ℝ) ^ k * x)
        linarith
      have hcast : ((⌈(2 : ℝ) ^ (k + 1) * x⌉ : ℝ)) ≤ 2 * (⌈(2 : ℝ) ^ k * x⌉ : ℝ) := by
        have hceil' : ⌈(2 : ℝ) ^ (k + 1) * x⌉ ≤ 2 * ⌈(2 : ℝ) ^ k * x⌉ := by
          rw [hpow, mul_assoc]
          exact hceil
        exact_mod_cast hceil'
      rw [hpow] at hcast ⊢
      calc (⌈2 * (2 : ℝ) ^ k * x⌉ : ℝ) / (2 * (2 : ℝ) ^ k)
          ≤ (2 * (⌈(2 : ℝ) ^ k * x⌉ : ℝ)) / (2 * (2 : ℝ) ^ k) :=
            div_le_div_of_nonneg_right hcast (by positivity)
        _ = (⌈(2 : ℝ) ^ k * x⌉ : ℝ) / (2 : ℝ) ^ k :=
            mul_div_mul_left _ _ two_ne_zero
  have hceil_tendsto : ∀ x : ℝ,
      Tendsto (fun m : ℕ ↦ (⌈(2 : ℝ) ^ m * x⌉ : ℝ) / (2 : ℝ) ^ m) atTop (nhds x) := by
    intro x
    have hupper : Tendsto (fun m : ℕ ↦ x + 1 / ((m : ℝ) + 1)) atTop (nhds x) := by
      have h1 : Tendsto (fun _ : ℕ ↦ x) atTop (nhds x) := tendsto_const_nhds
      have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ ↦ x) (h := fun m : ℕ ↦ x + 1 / ((m : ℝ) + 1))
      tendsto_const_nhds hupper (fun m ↦ ?_) (fun m ↦ ?_)
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [le_div_iff₀ hpos, mul_comm]
      exact Int.le_ceil _
    · have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hlt := Int.ceil_lt_add_one ((2 : ℝ) ^ m * x)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpow_ge : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.lt_two_pow_self
      have hinv : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / ((m : ℝ) + 1) := by
        rw [one_div]
        exact inv_anti₀ hm1 hpow_ge
      calc (⌈(2 : ℝ) ^ m * x⌉ : ℝ) / (2 : ℝ) ^ m
          ≤ ((2 : ℝ) ^ m * x + 1) / (2 : ℝ) ^ m :=
            div_le_div_of_nonneg_right hlt.le hpos.le
        _ = x + ((2 : ℝ) ^ m)⁻¹ := by
            rw [add_div, mul_div_cancel_left₀ _ hpos.ne', one_div]
        _ ≤ x + 1 / ((m : ℝ) + 1) := add_le_add_right hinv x
  have hinf : (fun z : ℝ × ℝ ↦ ProbabilityTheory.jointCdf π z.1 z.2) = fun z ↦ ⨅ m : ℕ, g m z := by
    ext z
    have hanti_g : Antitone fun m : ℕ ↦ g m z := fun a b hab ↦
      ProbabilityTheory.jointCdf_mono π (hceil_anti z.1 hab) (hceil_anti z.2 hab)
    have htend : Tendsto (fun m : ℕ ↦ g m z) atTop (nhds (ProbabilityTheory.jointCdf π z.1 z.2)) :=
      ProbabilityTheory.tendsto_jointCdf_of_antitone π
        (hceil_anti z.1) (hceil_anti z.2) (hceil_tendsto z.1) (hceil_tendsto z.2)
    have hbdd : BddBelow (range fun m : ℕ ↦ g m z) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; exact ProbabilityTheory.jointCdf_nonneg π _ _⟩
    exact tendsto_nhds_unique htend (tendsto_atTop_ciInf hanti_g hbdd)
  rw [hinf]
  exact Measurable.iInf hg_meas

/-- Law-level **cross-concordance** `∫ F_i(x, y) dP_j(x, y)` for a family of bivariate
distributions `P : Fin n → Measure (ℝ × ℝ)`. -/
def lawCrossConcordance {n : ℕ} (P : Fin n → Measure (ℝ × ℝ)) (j i : Fin n) : ℝ :=
  ∫ z, ProbabilityTheory.jointCdf (P i) z.1 z.2 ∂(P j)

/-- Definitional unfolding of `lawCrossConcordance`. -/
theorem lawCrossConcordance_def {n : ℕ} (P : Fin n → Measure (ℝ × ℝ)) (j i : Fin n) :
    lawCrossConcordance P j i = ∫ z, ProbabilityTheory.jointCdf (P i) z.1 z.2 ∂(P j) := rfl

/-- Nonnegativity of `lawCrossConcordance`. -/
theorem lawCrossConcordance_nonneg {n : ℕ} (P : Fin n → Measure (ℝ × ℝ)) (j i : Fin n) :
    0 ≤ lawCrossConcordance P j i :=
  integral_nonneg fun z ↦ ProbabilityTheory.jointCdf_nonneg (P i) z.1 z.2

/-- Upper bound `lawCrossConcordance P j i ≤ 1` for probability measures `P`. -/
theorem lawCrossConcordance_le_one {n : ℕ} (P : Fin n → Measure (ℝ × ℝ))
    [∀ k, IsProbabilityMeasure (P k)] (j i : Fin n) :
    lawCrossConcordance P j i ≤ 1 := by
  rw [lawCrossConcordance_def]
  have hint : Integrable (fun z : ℝ × ℝ ↦ ProbabilityTheory.jointCdf (P i) z.1 z.2) (P j) := by
    refine Integrable.of_bound (measurable_jointCdf (P i)).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.jointCdf_nonneg _ _ _)]
    exact ProbabilityTheory.jointCdf_le_one _ _ _
  calc ∫ z, ProbabilityTheory.jointCdf (P i) z.1 z.2 ∂(P j)
      ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(P j) :=
        integral_mono hint (integrable_const 1) fun z ↦ ProbabilityTheory.jointCdf_le_one _ _ _
    _ = 1 := by simp

/-- For independent bivariate vectors `(X_i, Y_i)` and `(X_j, Y_j)`,
`P(X_i ≤ X_j, Y_i ≤ Y_j) = ∫ F_i(x, y) dP_j(x, y) = E[F_i(X_j, Y_j)]`. -/
theorem crossConcordanceProb_eq_lawCrossConcordance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ} {i j : Fin n}
    (hXi : Measurable (X i)) (hYi : Measurable (Y i))
    (hXj : Measurable (X j)) (hYj : Measurable (Y j))
    (hindep : IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ) :
    crossConcordanceProb μ X Y i j = lawCrossConcordance (jointLaw μ X Y) j i := by
  let Pi := jointLaw μ X Y i
  let Pj := jointLaw μ X Y j
  have : IsProbabilityMeasure Pi := isProbabilityMeasure_jointLaw μ hXi hYi
  have : IsProbabilityMeasure Pj := isProbabilityMeasure_jointLaw μ hXj hYj
  let Q : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2}
  have hQ : MeasurableSet Q :=
    (measurableSet_le (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have hmap_prod :
      μ.map (fun ω ↦ ((X i ω, Y i ω), (X j ω, Y j ω))) = Pi.prod Pj :=
    (indepFun_iff_map_prod_eq_prod_map_map (hXi.prodMk hYi).aemeasurable
      (hXj.prodMk hYj).aemeasurable).mp hindep
  have h1 : crossConcordanceProb μ X Y i j = (Pi.prod Pj).real Q := by
    rw [crossConcordanceProb_def, ← hmap_prod, map_measureReal_apply
      ((hXi.prodMk hYi).prodMk (hXj.prodMk hYj)) hQ]
    rfl
  have hQ_int : Integrable (Q.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)) (Pi.prod Pj) :=
    (integrable_const (1 : ℝ)).indicator hQ
  rw [h1, ← integral_indicator_one hQ, integral_prod_symm _ hQ_int, lawCrossConcordance_def]
  refine integral_congr_ae (ae_of_all _ fun z₂ ↦ ?_)
  dsimp only
  have hind : (fun z₁ : ℝ × ℝ ↦ Q.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (z₁, z₂)) =
      (Set.Iic z₂.1 ×ˢ Set.Iic z₂.2).indicator (1 : ℝ × ℝ → ℝ) := by
    ext z₁
    by_cases h : z₁ ∈ Set.Iic z₂.1 ×ˢ Set.Iic z₂.2
    · have hQ' : (z₁, z₂) ∈ Q := h
      rw [indicator_of_mem hQ', indicator_of_mem h]
      rfl
    · have hQ' : (z₁, z₂) ∉ Q := h
      rw [indicator_of_notMem hQ', indicator_of_notMem h]
  rw [hind, integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic),
    ProbabilityTheory.jointCdf_def]

/-- For independent bivariate vectors `(X_i, Y_i)` and `(X_j, Y_j)`,
`P(X_i ≤ X_j, Y_i ≤ Y_j) = E[F_i(X_j, Y_j)]`. -/
theorem crossConcordanceProb_eq_integral_jointCdf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ} {i j : Fin n}
    (hXi : Measurable (X i)) (hYi : Measurable (Y i))
    (hXj : Measurable (X j)) (hYj : Measurable (Y j))
    (hindep : IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ) :
    crossConcordanceProb μ X Y i j =
      ∫ ω, ProbabilityTheory.jointCdf (jointLaw μ X Y i) (X j ω) (Y j ω) ∂μ := by
  have : IsProbabilityMeasure (jointLaw μ X Y i) := isProbabilityMeasure_jointLaw μ hXi hYi
  rw [crossConcordanceProb_eq_lawCrossConcordance μ hXi hYi hXj hYj hindep,
    lawCrossConcordance_def, jointLaw_def]
  exact integral_map (hXj.prodMk hYj).aemeasurable
    (measurable_jointCdf (jointLaw μ X Y i)).aestronglyMeasurable

/-- When `P j` has density `f j` with respect to planar Lebesgue measure `volume`,
`lawCrossConcordance P j i = ∫ p : ℝ × ℝ, jointCdf (P i) p.1 p.2 * f j p.1 p.2`
(second line of Equation `(1.2)`). -/
theorem lawCrossConcordance_eq_integral_density {n : ℕ} (P : Fin n → Measure (ℝ × ℝ))
    (j i : Fin n) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ p, 0 ≤ f p)
    (hPj : P j = volume.withDensity (fun p ↦ ENNReal.ofReal (f p))) :
    lawCrossConcordance P j i =
      ∫ p : ℝ × ℝ, ProbabilityTheory.jointCdf (P i) p.1 p.2 * f p := by
  rw [lawCrossConcordance_def, hPj,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp [ENNReal.toReal_ofReal (hf_nonneg p), smul_eq_mul, mul_comm]

/-- The **theoretical non-identical Kendall correlation coefficient** `\tau_n` defined in
Equation `(1.2)`:
`\tau_n = (4 / (n (n - 1))) ∑_{i} ∑_{j ≠ i} P(X_j ≤ X_i, Y_j ≤ Y_i) - 1`. -/
def nonIdenticalKendallTau {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (X Y : Fin n → Ω → ℝ) : ℝ :=
  4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, crossConcordanceProb μ X Y j i) /
    ((n : ℝ) * ((n : ℝ) - 1)) - 1

/-- Definitional unfolding of `nonIdenticalKendallTau`. -/
theorem nonIdenticalKendallTau_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (X Y : Fin n → Ω → ℝ) :
    nonIdenticalKendallTau μ X Y =
      4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, crossConcordanceProb μ X Y j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1 := rfl

/-- Law-level **theoretical non-identical Kendall correlation coefficient** `\tau_n` for a
family of bivariate distributions `P : Fin n → Measure (ℝ × ℝ)`. -/
def nonIdenticalKendallTauOfLaws {n : ℕ} (P : Fin n → Measure (ℝ × ℝ)) : ℝ :=
  4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i) /
    ((n : ℝ) * ((n : ℝ) - 1)) - 1

/-- Definitional unfolding of `nonIdenticalKendallTauOfLaws`. -/
theorem nonIdenticalKendallTauOfLaws_def {n : ℕ} (P : Fin n → Measure (ℝ × ℝ)) :
    nonIdenticalKendallTauOfLaws P =
      4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, lawCrossConcordance P j i) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1 := rfl

/-- Equivalence between `nonIdenticalKendallTau μ X Y` and `nonIdenticalKendallTauOfLaws`
for pairwise independent bivariate observations (Equation `(1.2)`). -/
theorem nonIdenticalKendallTau_eq_nonIdenticalKendallTauOfLaws {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ) :
    nonIdenticalKendallTau μ X Y = nonIdenticalKendallTauOfLaws (jointLaw μ X Y) := by
  rw [nonIdenticalKendallTau_def, nonIdenticalKendallTauOfLaws_def]
  congr 3
  have hswap :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, crossConcordanceProb μ X Y j i) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, crossConcordanceProb μ X Y i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp ⊢
      exact ⟨Ne.symm hp.1, trivial⟩
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and]
      exact ⟨Ne.symm hq.1, trivial⟩
    · intro p _
      rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact crossConcordanceProb_eq_lawCrossConcordance μ (hX i) (hY i) (hX j) (hY j) (hindep hne)

/-- First representation in Equation `(1.2)`:
`\tau_n = (4 / (n (n - 1))) ∑_{i} ∑_{j ≠ i} E[F_i(X_j, Y_j)] - 1`. -/
theorem nonIdenticalKendallTau_eq_integral_jointCdf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ) :
    nonIdenticalKendallTau μ X Y =
      4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ∫ ω, ProbabilityTheory.jointCdf (jointLaw μ X Y i) (X j ω) (Y j ω) ∂μ) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1 := by
  rw [nonIdenticalKendallTau_eq_nonIdenticalKendallTauOfLaws μ hX hY hindep,
    nonIdenticalKendallTauOfLaws_def]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  calc lawCrossConcordance (jointLaw μ X Y) j i
      = crossConcordanceProb μ X Y i j :=
        (crossConcordanceProb_eq_lawCrossConcordance μ (hX i) (hY i) (hX j) (hY j)
          (hindep hne)).symm
    _ = ∫ ω, ProbabilityTheory.jointCdf (jointLaw μ X Y i) (X j ω) (Y j ω) ∂μ :=
        crossConcordanceProb_eq_integral_jointCdf μ (hX i) (hY i) (hX j) (hY j) (hindep hne)

/-- Second representation in Equation `(1.2)` when each `P j` has joint density `f j` with
respect to planar Lebesgue measure:
`\tau_n = (4 / (n (n - 1))) ∑_{i} ∑_{j ≠ i} ∫_{\mathbb{R}^2} F_i(x, y) f_j(x, y) dx dy - 1`. -/
theorem nonIdenticalKendallTauOfLaws_eq_integral_density {n : ℕ}
    (P : Fin n → Measure (ℝ × ℝ)) (f : Fin n → ℝ × ℝ → ℝ)
    (hf_meas : ∀ j, Measurable (f j)) (hf_nonneg : ∀ j p, 0 ≤ f j p)
    (hP : ∀ j, P j = volume.withDensity (fun p ↦ ENNReal.ofReal (f j p))) :
    nonIdenticalKendallTauOfLaws P =
      4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ∫ p : ℝ × ℝ, ProbabilityTheory.jointCdf (P i) p.1 p.2 * f j p) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1 := by
  rw [nonIdenticalKendallTauOfLaws_def]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact lawCrossConcordance_eq_integral_density P j i (hf_meas j) (hf_nonneg j) (hP j)

/-- **I.i.d. reduction (Section 1, line 139)**: when all `n ≥ 2` observations share the same
planar probability law `π` with atom-free marginals, `nonIdenticalKendallTauOfLaws (fun _ ↦ π)`
reduces to `ProbabilityTheory.kendallTau π`. -/
theorem nonIdenticalKendallTauOfLaws_const {n : ℕ} (hn : 2 ≤ n) (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    nonIdenticalKendallTauOfLaws (fun _ : Fin n ↦ π) = ProbabilityTheory.kendallTau π := by
  rw [nonIdenticalKendallTauOfLaws_def,
    ProbabilityTheory.kendallTau_eq_four_mul_integral_jointCdf_sub_one π]
  have hsum :
      (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, lawCrossConcordance (fun _ : Fin n ↦ π) _j i) =
      ((n : ℝ) * ((n : ℝ) - 1)) * (∫ z, ProbabilityTheory.jointCdf π z.1 z.2 ∂π) := by
    have hcard : ∀ i : Fin n, (Finset.univ.erase i).card = n - 1 := fun i ↦ by
      simp [Finset.card_erase_of_mem]
    calc (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, lawCrossConcordance (fun _ : Fin n ↦ π) _j i)
        = ∑ i : Fin n, ((n - 1 : ℕ) : ℝ) * (∫ z, ProbabilityTheory.jointCdf π z.1 z.2 ∂π) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Finset.sum_const, hcard i, nsmul_eq_mul, lawCrossConcordance_def]
      _ = (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (∫ z, ProbabilityTheory.jointCdf π z.1 z.2 ∂π)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) * ((n : ℝ) - 1)) * (∫ z, ProbabilityTheory.jointCdf π z.1 z.2 ∂π) := by
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [hsub]
          ring
  rw [hsum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  field_simp [hn0, hn1]

/-! ### 3. Almost-Sure Distinctness under Atom-Free or Absolutely Continuous Marginals -/

/-- Any pushforward measure `μ.map f` into `ℝ` that is absolutely continuous with respect to
Lebesgue measure `volume` has no atoms (`NullSingletonClass (μ.map f)`). -/
theorem nullSingletonClass_map_of_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ} (hac : μ.map f ≪ volume) :
    NullSingletonClass (μ.map f) :=
  ⟨fun _ ↦ hac Real.volume_singleton⟩

/-- Independent measurable real random variables `X_i` and `X_j` where `X_i` has an atom-free law
(`NullSingletonClass (μ.map X_i)`) are almost surely distinct (`X_i ≠ X_j` a.e.). -/
theorem ae_ne_of_indepFun_nullSingletonClass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X₁ X₂ : Ω → ℝ}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hindep : IndepFun X₁ X₂ μ) [NullSingletonClass (μ.map X₁)] :
    ∀ᵐ ω ∂μ, X₁ ω ≠ X₂ ω := by
  have : AEMeasurable X₁ μ := hX₁.aemeasurable
  have : AEMeasurable X₂ μ := hX₂.aemeasurable
  have : IsProbabilityMeasure (μ.map X₁) := inferInstance
  have : IsProbabilityMeasure (μ.map X₂) := inferInstance
  have hmap_prod : μ.map (fun ω ↦ (X₁ ω, X₂ ω)) = (μ.map X₁).prod (μ.map X₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable).mp hindep
  rw [ae_iff]
  simp only [not_not]
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {ω | X₁ ω = X₂ ω} := rfl
  rw [← hpre, ← Measure.map_apply (hX₁.prodMk hX₂) hdiag, hmap_prod,
    Measure.prod_apply_symm hdiag]
  have hslice : ∀ y : ℝ, (μ.map X₁) ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
    fun y ↦ by
      have hs : ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {y} :=
        Set.ext fun _ ↦ Iff.rfl
      rw [hs, measure_singleton]
  simp_rw [hslice, lintegral_zero]

/-- Mutually independent measurable real random variables `X_1, ..., X_n` with atom-free laws
have pairwise distinct sample values almost surely (`Function.Injective (fun i ↦ X i ω)` a.e.). -/
theorem ae_injective_of_iIndepFun_nullSingletonClass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i ↦ X i ω) := by
  have hpair : ∀ p : Fin n × Fin n, ∀ᵐ ω ∂μ, p.1 ≠ p.2 → X p.1 ω ≠ X p.2 ω := by
    intro p
    by_cases hne : p.1 = p.2
    · exact ae_of_all _ fun _ h ↦ absurd hne h
    · have : NullSingletonClass (μ.map (X p.1)) := hatom p.1
      filter_upwards [ae_ne_of_indepFun_nullSingletonClass μ (hX p.1) (hX p.2)
        (hindep.indepFun hne)] with ω hω _ using hω
  have hall := ae_all_iff.mpr hpair
  filter_upwards [hall] with ω hω i j hij
  by_contra hne
  exact hω (i, j) hne hij

end Papers.arxiv_2603_25055
