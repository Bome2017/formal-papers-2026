module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.SmoothMin

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Probabilistic Weights, Active-Set Convergence, and Log-Sum-Exp Comparison

Formalization of the probabilistic weight recursion, asymptotic active-index concentration,
gradient active-set convergence, and Log-Sum-Exp comparison for
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`) in Lean with
standard Lean axioms:

1. **Prefix projections and recursive probability formulas**: `prefixVec` and `prefixProbWeight`,
   the recursive identity `prefixProbWeight_succ`, and the closed-form iterated product formulas
   `prefixProbWeight_eq_prod`, `probWeight_eq_prod`, `probWeight_zero_eq_prod`, and
   `probWeight_eq_prod_of_pos`.
2. **Upper-bound monotonicity**: `exactMin_le_smoothMin` and `minEnvelope_le_smoothMinEnvelope`
   under `IsPositivePartUpperBound`.
3. **Asymptotic concentration of gradient weights and envelope gradients**:
   `tendsto_probWeight_zero_of_notMem_activeIndices`,
   `tendsto_probWeight_one_of_unique_activeIndices`,
   `tendsto_probWeight_maxActiveIndex_one`,
   `tendsto_probWeight_indicator_maxActiveIndex`,
   `limitProbWeight_eq_indicator_maxActiveIndex`, and
   `tendsto_gradient_smoothMinEnvelope`.
4. **Gradient active-set convergence**:
   `eventually_mem_gradientActiveSet_iff_mem_limitGradientActiveSet`,
   `tendsto_indicator_gradientActiveSet`, and
   `limitGradientActiveSet_eq_argmax_of_hypotheses`.
5. **Regularization comparison and Log-Sum-Exp calculus**:
   `moreauPosPart` convergence corollary, `sqrtPosPart` counterexample at `n = 2` and `a = 0`,
   smoothness/concavity/Lipschitzness of `logSumExpMin`, exact soft-min gradient formula
   (`hasFDerivAt_logSumExpMin`, `gradient_logSumExpMin`), pointwise active-average limit
   (`tendsto_softmin_weight`, `tendsto_gradient_logSumExpMinEnvelope`), and envelope
   regularity (`lipschitzOnWith_logSumExpMinEnvelope`, `isSemiConcaveOn_logSumExpMinEnvelope`).

## Main declarations

* `Papers.«arxiv-2602.07770».prefixVec`, `Papers.«arxiv-2602.07770».prefixProbWeight`,
  `Papers.«arxiv-2602.07770».prefixProbWeight_succ`,
  `Papers.«arxiv-2602.07770».prefixProbWeight_eq_prod`,
  `Papers.«arxiv-2602.07770».probWeight_eq_prod`,
  `Papers.«arxiv-2602.07770».probWeight_zero_eq_prod`,
  `Papers.«arxiv-2602.07770».probWeight_eq_prod_of_pos`
* `Papers.«arxiv-2602.07770».exactMin_le_smoothMin`,
  `Papers.«arxiv-2602.07770».minEnvelope_le_smoothMinEnvelope`
* `Papers.«arxiv-2602.07770».tendsto_probWeight_zero_of_notMem_activeIndices`,
  `Papers.«arxiv-2602.07770».tendsto_probWeight_one_of_unique_activeIndices`,
  `Papers.«arxiv-2602.07770».tendsto_probWeight_maxActiveIndex_one`,
  `Papers.«arxiv-2602.07770».tendsto_probWeight_indicator_maxActiveIndex`,
  `Papers.«arxiv-2602.07770».limitProbWeight_eq_indicator_maxActiveIndex`,
  `Papers.«arxiv-2602.07770».tendsto_gradient_smoothMinEnvelope`
* `Papers.«arxiv-2602.07770».eventually_mem_gradientActiveSet_iff_mem_limitGradientActiveSet`,
  `Papers.«arxiv-2602.07770».tendsto_indicator_gradientActiveSet`,
  `Papers.«arxiv-2602.07770».limitGradientActiveSet_eq_argmax_of_hypotheses`
* `Papers.«arxiv-2602.07770».probWeight_sqrtPosPart_two_zero`,
  `Papers.«arxiv-2602.07770».limitProbWeight_sqrtPosPart_two_zero`,
  `Papers.«arxiv-2602.07770».contDiff_logSumExpMin`,
  `Papers.«arxiv-2602.07770».hasFDerivAt_logSumExpMin`,
  `Papers.«arxiv-2602.07770».gradient_logSumExpMin`,
  `Papers.«arxiv-2602.07770».tendsto_softmin_weight`,
  `Papers.«arxiv-2602.07770».gradient_logSumExpMinEnvelope`,
  `Papers.«arxiv-2602.07770».tendsto_gradient_logSumExpMinEnvelope`,
  `Papers.«arxiv-2602.07770».concaveOn_logSumExpMin`,
  `Papers.«arxiv-2602.07770».lipschitzOnWith_logSumExpMinEnvelope`,
  `Papers.«arxiv-2602.07770».isSemiConcaveOn_logSumExpMinEnvelope`

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2602.07770v2`),
lines 596–759 (`sec:ProbInt`) and lines 809–890 (`(3.25)`–`rem:kk2`):
* Recursive formulas `(3.3)`–`(3.6)`: `prefixProbWeight_succ`, `prefixProbWeight_eq_prod`,
  `probWeight_eq_prod`, `probWeight_zero_eq_prod`, `probWeight_eq_prod_of_pos` (where the
  1-based `j = 1` / 0-based `j = 0` boundary replaces the omitted `ψ_0` term by `1`, matching
  `p_{1,1,ε} = 1`).
* Lemma 3.1 (`lemma:upperboundPsi`): `exactMin_le_smoothMin`, `minEnvelope_le_smoothMinEnvelope`.
* Proposition 3.1 (`lemma:prob`) and `(3.11)`–`(3.13)`:
  `tendsto_probWeight_zero_of_notMem_activeIndices`,
  `tendsto_probWeight_one_of_unique_activeIndices`,
  `tendsto_probWeight_maxActiveIndex_one`, `tendsto_probWeight_indicator_maxActiveIndex`,
  `limitProbWeight_eq_indicator_maxActiveIndex` (using `(m - 1) * ε` in place of `δ / (2(j - 2))`
  so the `j = 2` case requires no division-by-zero guard).
* Corollary 3.1 (lines 727–730): `tendsto_gradient_smoothMinEnvelope`.
* Proposition 3.2 (`lemma:gradientActiveSetConv`) and `(3.25)`–`(3.27)`:
  `eventually_mem_gradientActiveSet_iff_mem_limitGradientActiveSet`,
  `tendsto_indicator_gradientActiveSet`, `limitGradientActiveSet_eq_argmax_of_hypotheses`.
* Remark 3.3 (`rem:kk2`, lines 845–890) and `(3.28)`–`(3.29)` (lines 885–889):
  `tendsto_probWeight_moreauPosPart`, `probWeight_sqrtPosPart_two_zero`,
  `limitProbWeight_sqrtPosPart_two_zero`, `contDiff_logSumExpMin`, `hasFDerivAt_logSumExpMin`,
  `gradient_logSumExpMin`, `tendsto_softmin_weight`, `gradient_logSumExpMinEnvelope`,
  `tendsto_gradient_logSumExpMinEnvelope`, `concaveOn_logSumExpMin`,
  `lipschitzOnWith_logSumExpMinEnvelope`, `isSemiConcaveOn_logSumExpMinEnvelope`.

## Formalization notes

* Remark 3.3 (`rem:kk2`, lines 845–890; line 849 of `arXiv:2602.07770v2`): claims that
  `sqrtPosPart` (`g_{ε,A}`) satisfies `(3.8)` (`HasLeftZeroGradLimit`) and therefore the `0`/`1`
  limit weight formula `(3.13)`. Because `deriv (sqrtPosPart ε) 0 = 1 / 2` for every `ε > 0`, at
  `n = 2` and `a = 0` we have `probWeight (sqrtPosPart ε) 2 0 0 = 1 / 2` and
  `probWeight (sqrtPosPart ε) 2 1 0 = 1 / 2` for all `ε > 0` (`probWeight_sqrtPosPart_two_zero`),
  so `limitProbWeight sqrtPosPart 2 0 0 = 1 / 2` and `limitProbWeight sqrtPosPart 2 1 0 = 1 / 2`
  (`limitProbWeight_sqrtPosPart_two_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Prefix projections and recursive probability formulas -/

section PrefixAndProducts

/-- Continuous linear projection onto the first `m` coordinates of `EuclideanSpace ℝ (Fin n)`. -/
def prefixVec {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin m ↦ ContinuousLinearMap.proj (i.castLE hm)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap)

theorem prefixVec_def {n : ℕ} (m : ℕ) (hm : m ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    prefixVec m hm a = WithLp.toLp 2 (fun i : Fin m ↦ a.ofLp (i.castLE hm)) := by
  ext i
  simp [prefixVec]

@[simp]
theorem prefixVec_ofLp {n : ℕ} (m : ℕ) (hm : m ≤ n) (a : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (prefixVec m hm a).ofLp i = a.ofLp (i.castLE hm) := by
  simp [prefixVec]

@[simp]
theorem prefixVec_self {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) : prefixVec n le_rfl a = a := by
  ext i
  simp

theorem dropLast_prefixVec {n m : ℕ} (hm : m + 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    dropLast (prefixVec (m + 1) hm a) = prefixVec m (Nat.le_of_succ_le hm) a := by
  ext i
  simp

theorem prefixVec_last {n m : ℕ} (hm : m + 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    (prefixVec (m + 1) hm a).ofLp (Fin.last m) = a.ofLp ⟨m, hm⟩ := by
  rw [prefixVec_ofLp]
  rfl

theorem prefixVec_one_ofLp {n : ℕ} (hm : 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    (prefixVec 1 hm a).ofLp 0 = a.ofLp ⟨0, hm⟩ := by
  rw [prefixVec_ofLp]
  rfl

theorem exactMin_prefixVec_one {n : ℕ} (hm : 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    exactMin 1 (prefixVec 1 hm a) = a.ofLp ⟨0, hm⟩ := by
  rw [exactMin_one, prefixVec_one_ofLp]

theorem smoothMin_prefixVec_one (g : ℝ → ℝ) {n : ℕ} (hm : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    smoothMin g 1 (prefixVec 1 hm a) = a.ofLp ⟨0, hm⟩ := by
  rw [smoothMin_one, prefixVec_one_ofLp]

theorem exactMin_prefixVec_succ {n m : ℕ} (hm1 : 1 ≤ m) (hm : m + 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    exactMin (m + 1) (prefixVec (m + 1) hm a) =
      min (a.ofLp ⟨m, hm⟩) (exactMin m (prefixVec m (Nat.le_of_succ_le hm) a)) := by
  rw [exactMin_succ hm1, prefixVec_last, dropLast_prefixVec]

theorem smoothMin_prefixVec_succ (g : ℝ → ℝ) {n m : ℕ} (hm1 : 1 ≤ m) (hm : m + 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    smoothMin g (m + 1) (prefixVec (m + 1) hm a) =
      a.ofLp ⟨m, hm⟩ -
        g (a.ofLp ⟨m, hm⟩ - smoothMin g m (prefixVec m (Nat.le_of_succ_le hm) a)) := by
  rw [smoothMin_succ g hm1, prefixVec_last, dropLast_prefixVec]

theorem exactMin_prefixVec_le {n k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hm : m ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    exactMin m (prefixVec m hm a) ≤ exactMin k (prefixVec k (hkm.trans hm) a) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hkm ih =>
    have hm1 : 1 ≤ m := hk1.trans hkm
    rw [exactMin_prefixVec_succ hm1 hm a]
    exact (min_le_right _ _).trans (ih (Nat.le_of_succ_le hm))

theorem exactMin_le_exactMin_prefixVec {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    exactMin n a ≤ exactMin m (prefixVec m hm a) := by
  simpa [prefixVec_self] using exactMin_prefixVec_le hm1 hm le_rfl a

theorem exactMin_prefixVec_le_ofLp {n m : ℕ} {i : Fin n} (hi : i.1 < m) (hm : m ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    exactMin m (prefixVec m hm a) ≤ a.ofLp i :=
  (exactMin_le_ofLp (prefixVec m hm a) ⟨i.1, hi⟩).trans_eq (prefixVec_ofLp m hm a ⟨i.1, hi⟩)

/-- Partial-derivative weight of coordinate `j` with respect to the prefix smooth minimum on the
first `m` coordinates, extended by `0` for `m ≤ j.1`. -/
def prefixProbWeight (g : ℝ → ℝ) {n : ℕ} (m : ℕ) (hm : m ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hj : j.1 < m then probWeight g m ⟨j.1, hj⟩ (prefixVec m hm a) else 0

theorem prefixProbWeight_def (g : ℝ → ℝ) {n : ℕ} (m : ℕ) (hm : m ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    prefixProbWeight g m hm j a =
      if hj : j.1 < m then probWeight g m ⟨j.1, hj⟩ (prefixVec m hm a) else 0 := rfl

theorem prefixProbWeight_lt (g : ℝ → ℝ) {n m : ℕ} (hm : m ≤ n) {j : Fin n} (hj : j.1 < m)
    (a : EuclideanSpace ℝ (Fin n)) :
    prefixProbWeight g m hm j a = probWeight g m ⟨j.1, hj⟩ (prefixVec m hm a) := by
  rw [prefixProbWeight_def, dite_eq_left hj]

@[simp]
theorem prefixProbWeight_self (g : ℝ → ℝ) {n : ℕ} (j : Fin n) (a : EuclideanSpace ℝ (Fin n)) :
    prefixProbWeight g n le_rfl j a = probWeight g n j a := by
  rw [prefixProbWeight_lt g le_rfl j.isLt a, prefixVec_self]

theorem prefixProbWeight_one (g : ℝ → ℝ) {n : ℕ} (hm : 1 ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    prefixProbWeight g 1 hm j a = if j.1 = 0 then 1 else 0 := by
  rw [prefixProbWeight_def]
  by_cases hj : j.1 = 0
  · have hlt : j.1 < 1 := Nat.lt_one_iff.2 hj
    rw [dite_eq_left hlt, ite_eq_left_iff.2 (fun hne ↦ absurd hj hne)]
    have hidx : (⟨j.1, hlt⟩ : Fin 1) = 0 := Fin.ext hj
    rw [hidx, probWeight_one]
  · have hnlt : ¬ j.1 < 1 := fun hlt ↦ hj (Nat.lt_one_iff.1 hlt)
    rw [dite_eq_right_iff.2 (fun hlt ↦ absurd hlt hnlt),
      ite_eq_right_iff.2 (fun h ↦ absurd h hj)]

theorem prefixProbWeight_of_le (g : ℝ → ℝ) {n m : ℕ} (hm : m ≤ n) {j : Fin n} (hmj : m ≤ j.1)
    (a : EuclideanSpace ℝ (Fin n)) :
    prefixProbWeight g m hm j a = 0 := by
  rw [prefixProbWeight_def]
  split_ifs with hj
  · exact absurd hj (not_lt.2 hmj)
  · rfl

/-- Recursive identity expressing prefix probability weights at stage `m + 1` in terms of stage
`m` and the derivative of `g` at the `m`-th residual. -/
theorem prefixProbWeight_succ {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n m : ℕ} (hm1 : 1 ≤ m)
    (hm' : m + 1 ≤ n) (j : Fin n) (a : EuclideanSpace ℝ (Fin n)) :
    prefixProbWeight g (m + 1) hm' j a =
      (if j.1 = m then (1 : ℝ) else 0) -
        deriv g (a.ofLp ⟨m, hm'⟩ - smoothMin g m (prefixVec m (Nat.le_of_succ_le hm') a)) *
          ((if j.1 = m then (1 : ℝ) else 0) -
            prefixProbWeight g m (Nat.le_of_succ_le hm') j a) := by
  have hm : m ≤ n := Nat.le_of_succ_le hm'
  rcases lt_trichotomy j.1 m with hlt | heq | hgt
  · have hjm1 : j.1 < m + 1 := Nat.lt_succ_of_lt hlt
    have hne : j.1 ≠ m := hlt.ne
    rw [prefixProbWeight_lt g hm' hjm1 a, prefixProbWeight_lt g hm hlt a]
    have hidx : (⟨j.1, hjm1⟩ : Fin (m + 1)) = (⟨j.1, hlt⟩ : Fin m).castSucc := Fin.ext rfl
    rw [hidx, probWeight_succ_castSucc hg hm1 ⟨j.1, hlt⟩ (prefixVec (m + 1) hm' a),
      prefixVec_last, dropLast_prefixVec]
    simp [hne]
  · have hjm1 : j.1 < m + 1 := heq ▸ Nat.lt_succ_self m
    rw [prefixProbWeight_lt g hm' hjm1 a, prefixProbWeight_of_le g hm (le_of_eq heq.symm) a]
    have hidx : (⟨j.1, hjm1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
    rw [hidx, probWeight_succ_last hg hm1 (prefixVec (m + 1) hm' a), prefixVec_last,
      dropLast_prefixVec]
    simp [heq]
  · have hm1j : m + 1 ≤ j.1 := hgt
    have hmj : m ≤ j.1 := Nat.le_of_succ_le hgt
    have hne : j.1 ≠ m := hgt.ne'
    rw [prefixProbWeight_of_le g hm' hm1j a, prefixProbWeight_of_le g hm hmj a]
    simp [hne]

/-- Closed-form iterated product formula for the prefix probability weight at stage `m`. -/
theorem prefixProbWeight_eq_prod {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ n) {j : Fin n} (hj : j.1 < m) (a : EuclideanSpace ℝ (Fin n)) :
    prefixProbWeight g m hm j a =
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 < m),
        deriv g (a.ofLp k - smoothMin g k.1 (prefixVec k.1 k.isLt.le a))) *
        (if j.1 = 0 then 1 else
          1 - deriv g (a.ofLp j - smoothMin g j.1 (prefixVec j.1 j.isLt.le a))) := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    have hj0 : j.1 = 0 := Nat.lt_one_iff.1 hj
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 < 1) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [prefixProbWeight_one g hm j a, hfilt, Finset.prod_empty, one_mul]
    simp [hj0]
  | succ m hm1 ih =>
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | hjeq
    · have ih_m := ih hm' hjlt
      have hrec := prefixProbWeight_succ hg hm1 hm j a
      have hne : j.1 ≠ m := hjlt.ne
      simp only [hne, ite_false, zero_sub, mul_neg, neg_neg] at hrec
      rw [hrec, ih_m]
      let k0 : Fin n := ⟨m, hm⟩
      have hk0_notMem :
          k0 ∉ Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 < m) := by
        simp [k0]
      have hfilt_eq :
          Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 < m + 1) =
            insert k0 (Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 < m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k0, Fin.ext_iff]
        omega
      rw [hfilt_eq, Finset.prod_insert hk0_notMem]
      ring
    · have hrec := prefixProbWeight_succ hg hm1 hm j a
      have hof : prefixProbWeight g m hm' j a = 0 :=
        prefixProbWeight_of_le g hm' (le_of_eq hjeq.symm) a
      rw [hrec, hof]
      simp only [hjeq, ite_true, sub_zero, mul_one]
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ m < k.1 ∧ k.1 < m + 1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hfilt, Finset.prod_empty, one_mul]
      have hne0 : m ≠ 0 := Nat.pos_iff_ne_zero.1 hm1
      simp only [hne0, ite_false]
      rcases j with ⟨jval, hjlt⟩
      dsimp only at hjeq
      subst hjeq
      rfl

/-- Closed-form iterated product formula for `probWeight g n j a` when `1 ≤ n`. -/
theorem probWeight_eq_prod {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin n) (a : EuclideanSpace ℝ (Fin n)) :
    probWeight g n j a =
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1),
        deriv g (a.ofLp k - smoothMin g k.1 (prefixVec k.1 k.isLt.le a))) *
        (if j.1 = 0 then 1 else
          1 - deriv g (a.ofLp j - smoothMin g j.1 (prefixVec j.1 j.isLt.le a))) := by
  have h := prefixProbWeight_eq_prod hg hn le_rfl j.isLt a
  rw [prefixProbWeight_self] at h
  have hfilt :
      Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1 ∧ k.1 < n) =
        Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _
    exact k.isLt
  rwa [hfilt] at h

/-- Closed-form iterated product formula for the zeroth coordinate weight `probWeight g n 0 a`. -/
theorem probWeight_zero_eq_prod {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    probWeight g n ⟨0, hn⟩ a =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ 0 < k.1),
        deriv g (a.ofLp k - smoothMin g k.1 (prefixVec k.1 k.isLt.le a)) := by
  simpa using probWeight_eq_prod hg hn ⟨0, hn⟩ a

/-- Closed-form iterated product formula for `probWeight g n j a` when `0 < j.1`. -/
theorem probWeight_eq_prod_of_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {n : ℕ} (hn : 1 ≤ n)
    {j : Fin n} (hj : 0 < j.1) (a : EuclideanSpace ℝ (Fin n)) :
    probWeight g n j a =
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1),
        deriv g (a.ofLp k - smoothMin g k.1 (prefixVec k.1 k.isLt.le a))) *
        (1 - deriv g (a.ofLp j - smoothMin g j.1 (prefixVec j.1 j.isLt.le a))) := by
  have h := probWeight_eq_prod hg hn j a
  have hne : j.1 ≠ 0 := hj.ne'
  simpa [hne] using h

end PrefixAndProducts

/-! ### Upper-bound monotonicity for regularized minima -/

section UpperBoundMonotonicity

/-- Under `IsPositivePartUpperBound g`, `exactMin m a ≤ smoothMin g m a` for every dimension
`m : ℕ` and vector `a : EuclideanSpace ℝ (Fin m)`. -/
theorem exactMin_le_smoothMin {g : ℝ → ℝ} (hg : IsPositivePartUpperBound g) (m : ℕ)
    (a : EuclideanSpace ℝ (Fin m)) : exactMin m a ≤ smoothMin g m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [exactMin_one, smoothMin_one]
    · rw [exactMin_succ_eq_sub_posPart hm a, smoothMin_succ g hm a]
      have hih : exactMin m (dropLast a) ≤ smoothMin g m (dropLast a) := ih (dropLast a)
      have hmax :
          max (a.ofLp (Fin.last m) - smoothMin g m (dropLast a)) 0 ≤
            max (a.ofLp (Fin.last m) - exactMin m (dropLast a)) 0 :=
        max_le_max (sub_le_sub_left hih _) le_rfl
      have hg_le :
          g (a.ofLp (Fin.last m) - smoothMin g m (dropLast a)) ≤
            max (a.ofLp (Fin.last m) - smoothMin g m (dropLast a)) 0 :=
        hg _
      linarith

/-- Under `IsPositivePartUpperBound g`, `minEnvelope φ x ≤ smoothMinEnvelope g φ x` everywhere. -/
theorem minEnvelope_le_smoothMinEnvelope {d n : ℕ} {g : ℝ → ℝ} (hg : IsPositivePartUpperBound g)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    minEnvelope φ x ≤ smoothMinEnvelope g φ x :=
  exactMin_le_smoothMin hg n _

end UpperBoundMonotonicity

/-! ### Asymptotic concentration of probabilistic weights and envelope gradients -/

section WeightConvergence

private lemma tendsto_smoothMin_prefixVec {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ smoothMin (g ε) m (prefixVec m hm a)) (𝓝[>] 0)
      (𝓝 (exactMin m (prefixVec m hm a))) := by
  have hlim : Tendsto (fun ε : ℝ ↦ ((m : ℝ) - 1) * ε) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' ?_ ?_ hlim)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_smoothMin_sub_exactMin_le (hg.reg (Set.mem_Ioi.1 hε)) hm1 (prefixVec m hm a)

private lemma tendsto_deriv_of_tendstoUniformlyOn_const {F : ℝ → ℝ → ℝ} {c : ℝ} {K : Set ℝ}
    {l : Filter ℝ} {u : ℝ → ℝ} (hF : TendstoUniformlyOn F (fun _ ↦ c) l K)
    (hu : ∀ᶠ x in l, u x ∈ K) :
    Tendsto (fun x ↦ F x (u x)) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hF) η hη, hu] with x hxF hxu
  simpa [dist_comm] using hxF (u x) hxu

private lemma tendsto_deriv_smoothMin_gap_zero {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    {n : ℕ} {k : Fin n} (hk : 0 < k.1) (a : EuclideanSpace ℝ (Fin n))
    (hlt : a.ofLp k < exactMin k.1 (prefixVec k.1 k.isLt.le a)) :
    Tendsto
      (fun ε ↦ deriv (g ε) (a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a)))
      (𝓝[>] 0) (𝓝 0) := by
  set r : ℝ := a.ofLp k - exactMin k.1 (prefixVec k.1 k.isLt.le a)
  have hr : r < 0 := sub_neg.2 hlt
  set K : Set ℝ := Set.Icc (3 * r / 2) (r / 2)
  have hK0 : K ⊆ ({0} : Set ℝ)ᶜ := fun s hs h0 ↦ by
    have : s ≤ r / 2 := hs.2
    linarith [h0 ▸ this]
  have hF : TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (fun _ ↦ (0 : ℝ)) (𝓝[>] 0) K := by
    refine (hg.tendstoUniformlyOn_deriv isCompact_Icc hK0).congr_right fun s hs ↦ ?_
    have hs_lt : s < 0 := lt_of_le_of_lt hs.2 (by linarith)
    rw [Set.indicator_of_notMem (by simp [hs_lt])]
  have hlim :
      Tendsto (fun ε ↦ a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a))
        (𝓝[>] 0) (𝓝 r) :=
    tendsto_const_nhds.sub (tendsto_smoothMin_prefixVec hg hk k.isLt.le a)
  have hK_mem : K ∈ 𝓝 r :=
    mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) Set.Ioo_subset_Icc_self
  exact tendsto_deriv_of_tendstoUniformlyOn_const hF (hlim.eventually hK_mem)

private lemma tendsto_deriv_smoothMin_gap_one {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    {n : ℕ} {k : Fin n} (hk : 0 < k.1) (a : EuclideanSpace ℝ (Fin n))
    (hlt : exactMin k.1 (prefixVec k.1 k.isLt.le a) < a.ofLp k) :
    Tendsto
      (fun ε ↦ deriv (g ε) (a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a)))
      (𝓝[>] 0) (𝓝 1) := by
  set r : ℝ := a.ofLp k - exactMin k.1 (prefixVec k.1 k.isLt.le a)
  have hr : 0 < r := sub_pos.2 hlt
  set K : Set ℝ := Set.Icc (r / 2) (3 * r / 2)
  have hK0 : K ⊆ ({0} : Set ℝ)ᶜ := fun s hs h0 ↦ by
    have : r / 2 ≤ s := hs.1
    linarith [h0 ▸ this]
  have hF : TendstoUniformlyOn (fun ε ↦ deriv (g ε)) (fun _ ↦ (1 : ℝ)) (𝓝[>] 0) K := by
    refine (hg.tendstoUniformlyOn_deriv isCompact_Icc hK0).congr_right fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Ici (0 : ℝ) := le_trans (by linarith) hs.1
    rw [Set.indicator_of_mem hs_mem, Pi.one_apply]
  have hlim :
      Tendsto (fun ε ↦ a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a))
        (𝓝[>] 0) (𝓝 r) :=
    tendsto_const_nhds.sub (tendsto_smoothMin_prefixVec hg hk k.isLt.le a)
  have hK_mem : K ∈ 𝓝 r :=
    mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) Set.Ioo_subset_Icc_self
  exact tendsto_deriv_of_tendstoUniformlyOn_const hF (hlim.eventually hK_mem)

private lemma finset_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right ha1 hprod_nn
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := hprod_le

private lemma exists_lt_prefix_exactMin_of_eq_prefix {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} {j : Fin n} (hj_not : j ∉ activeIndices a)
    (hj_eq : exactMin (j.1 + 1) (prefixVec (j.1 + 1) j.isLt a) = a.ofLp j) :
    ∃ k : Fin n, j.1 < k.1 ∧ a.ofLp k < exactMin k.1 (prefixVec k.1 k.isLt.le a) := by
  by_contra hno
  push Not at hno
  have hge : ∀ m : ℕ, j.1 + 1 ≤ m → ∀ hm : m ≤ n,
      exactMin (j.1 + 1) (prefixVec (j.1 + 1) j.isLt a) ≤ exactMin m (prefixVec m hm a) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ m hm1 ih =>
      intro hm'
      have hm : m ≤ n := Nat.le_of_succ_le hm'
      have hmpos : 1 ≤ m := le_trans (Nat.le_add_left 1 j.1) hm1
      rw [exactMin_prefixVec_succ hmpos hm' a, le_min_iff]
      refine ⟨?_, ih hm⟩
      exact (ih hm).trans (hno ⟨m, hm'⟩ (Nat.lt_of_succ_le hm1))
  have hcontr : a.ofLp j ≤ exactMin n a := by
    calc a.ofLp j = exactMin (j.1 + 1) (prefixVec (j.1 + 1) j.isLt a) := hj_eq.symm
      _ ≤ exactMin n (prefixVec n le_rfl a) := hge n j.isLt le_rfl
      _ = exactMin n a := by rw [prefixVec_self]
  exact hj_not ((mem_activeIndices_iff a j).2 (le_antisymm (exactMin_le_ofLp a j) hcontr))

/-- If `j` is not an active index of `a`, then `probWeight (g ε) n j a → 0` as `ε → 0⁺`. -/
theorem tendsto_probWeight_zero_of_notMem_activeIndices {g : ℝ → ℝ → ℝ}
    (hg : IsPositivePartApprox g) {n : ℕ} (hn : 1 ≤ n) {a : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (hj : j ∉ activeIndices a) :
    Tendsto (fun ε ↦ probWeight (g ε) n j a) (𝓝[>] 0) (𝓝 0) := by
  by_cases hj_case :
      j.1 = 0 ∨ (0 < j.1 ∧ a.ofLp j ≤ exactMin j.1 (prefixVec j.1 j.isLt.le a))
  · have hj_eq : exactMin (j.1 + 1) (prefixVec (j.1 + 1) j.isLt a) = a.ofLp j := by
      rcases hj_case with hj0 | ⟨hjpos, hle⟩
      · rcases j with ⟨jval, hjlt⟩
        dsimp only at hj0
        subst hj0
        exact exactMin_prefixVec_one hjlt a
      · have hsucc := exactMin_prefixVec_succ hjpos j.isLt a
        rw [min_eq_left] at hsucc
        · exact hsucc
        · exact hle
    obtain ⟨k, hjk, hlt⟩ := exists_lt_prefix_exactMin_of_eq_prefix hj hj_eq
    have hkpos : 0 < k.1 := lt_of_le_of_lt (Nat.zero_le j.1) hjk
    have ht_k := tendsto_deriv_smoothMin_gap_zero hg hkpos a hlt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_k ?_ ?_
    · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
      exact probWeight_nonneg (hg.reg (Set.mem_Ioi.1 hε)) hn j a
    · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
      have hreg := hg.reg (Set.mem_Ioi.1 hε)
      rw [probWeight_eq_prod hreg.contDiff hn j a]
      set S := Finset.univ.filter (fun i : Fin n ↦ j.1 < i.1)
      have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k, hjk⟩
      have hprod_le :
          ∏ i ∈ S, deriv (g ε) (a.ofLp i - smoothMin (g ε) i.1 (prefixVec i.1 i.isLt.le a)) ≤
            deriv (g ε) (a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a)) := by
        rw [← Finset.mul_prod_erase S _ hkS]
        have hrem_le :
            ∏ i ∈ S.erase k,
              deriv (g ε) (a.ofLp i - smoothMin (g ε) i.1 (prefixVec i.1 i.isLt.le a)) ≤ 1 :=
          finset_prod_le_one (fun i _ ↦ hreg.deriv_nonneg _) fun i _ ↦ hreg.deriv_le_one _
        exact mul_le_of_le_one_right (hreg.deriv_nonneg _) hrem_le
      have hprod_nn :
          0 ≤ ∏ i ∈ S,
            deriv (g ε) (a.ofLp i - smoothMin (g ε) i.1 (prefixVec i.1 i.isLt.le a)) :=
        Finset.prod_nonneg fun i _ ↦ hreg.deriv_nonneg _
      have htail_le :
          (if j.1 = 0 then (1 : ℝ) else
            1 - deriv (g ε) (a.ofLp j - smoothMin (g ε) j.1 (prefixVec j.1 j.isLt.le a))) ≤
            1 := by
        split_ifs
        · exact le_rfl
        · linarith [hreg.deriv_nonneg
            (a.ofLp j - smoothMin (g ε) j.1 (prefixVec j.1 j.isLt.le a))]
      exact (mul_le_of_le_one_right hprod_nn htail_le).trans hprod_le
  · push Not at hj_case
    have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj_case.1
    have hlt : exactMin j.1 (prefixVec j.1 j.isLt.le a) < a.ofLp j := hj_case.2 hjpos
    have ht_j :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_deriv_smoothMin_gap_one hg hjpos a hlt)
    rw [sub_self] at ht_j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_j ?_ ?_
    · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
      exact probWeight_nonneg (hg.reg (Set.mem_Ioi.1 hε)) hn j a
    · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
      have hreg := hg.reg (Set.mem_Ioi.1 hε)
      rw [probWeight_eq_prod_of_pos hreg.contDiff hn hjpos a]
      have hprod_le :
          ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1),
            deriv (g ε) (a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a)) ≤ 1 :=
        finset_prod_le_one (fun k _ ↦ hreg.deriv_nonneg _) fun k _ ↦ hreg.deriv_le_one _
      have htail_nn :
          0 ≤ 1 - deriv (g ε)
            (a.ofLp j - smoothMin (g ε) j.1 (prefixVec j.1 j.isLt.le a)) := by
        linarith [hreg.deriv_le_one
          (a.ofLp j - smoothMin (g ε) j.1 (prefixVec j.1 j.isLt.le a))]
      exact mul_le_of_le_one_left htail_nn hprod_le

/-- If `activeIndices a` is a singleton `{maxActiveIndex hn a}`, then
`probWeight (g ε) n (maxActiveIndex hn a) a → 1` as `ε → 0⁺`. -/
theorem tendsto_probWeight_one_of_unique_activeIndices {g : ℝ → ℝ → ℝ}
    (hg : IsPositivePartApprox g) {n : ℕ} (hn : 1 ≤ n) {a : EuclideanSpace ℝ (Fin n)}
    (huniq : activeIndices a = {maxActiveIndex hn a}) :
    Tendsto (fun ε ↦ probWeight (g ε) n (maxActiveIndex hn a) a) (𝓝[>] 0) (𝓝 1) := by
  set i0 := maxActiveIndex hn a
  have hsum :
      Tendsto (fun ε ↦ ∑ j ∈ Finset.univ.erase i0, probWeight (g ε) n j a) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ.erase i0) fun j hj ↦
      tendsto_probWeight_zero_of_notMem_activeIndices hg hn (a := a) (j := j) (by
        rw [huniq, Finset.mem_singleton]
        exact (Finset.mem_erase.1 hj).1)
  have h1 : Tendsto (fun ε ↦ 1 - ∑ j ∈ Finset.univ.erase i0, probWeight (g ε) n j a)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum
  refine h1.congr' ?_
  refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
  have hsum_one := sum_probWeight_eq_one (hg.reg (Set.mem_Ioi.1 hε)) hn a
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ probWeight (g ε) n j a)
    (Finset.mem_univ i0)] at hsum_one
  linarith

/-- Under `IsPositivePartApprox`, `IsPositivePartUpperBound`, and `HasLeftZeroGradLimit`, all
probability mass concentrates on `maxActiveIndex hn a` as `ε → 0⁺`. -/
theorem tendsto_probWeight_maxActiveIndex_one {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε)) (hleft : HasLeftZeroGradLimit g)
    {n : ℕ} (hn : 1 ≤ n) (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ probWeight (g ε) n (maxActiveIndex hn a) a) (𝓝[>] 0) (𝓝 1) := by
  set iHat := maxActiveIndex hn a
  have hprod :
      Tendsto
        (fun ε ↦ ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ iHat.1 < k.1),
          deriv (g ε) (a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a)))
        (𝓝[>] 0) (𝓝 1) := by
    have hterm :
        ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ iHat.1 < k.1),
          Tendsto (fun ε ↦
            deriv (g ε) (a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a)))
            (𝓝[>] 0) (𝓝 1) := by
      intro k hk
      have hik : iHat.1 < k.1 := (Finset.mem_filter.1 hk).2
      have hkpos : 0 < k.1 := lt_of_le_of_lt (Nat.zero_le _) hik
      have hk_not : k ∉ activeIndices a := fun hk_mem ↦
        (not_le_of_gt hik) (Fin.le_iff_val_le_val.1 (le_maxActiveIndex hn hk_mem))
      have hmin_lt : exactMin n a < a.ofLp k :=
        lt_of_le_of_ne (exactMin_le_ofLp a k) ((mem_activeIndices_iff a k).not.1 hk_not)
      have hpre_le : exactMin k.1 (prefixVec k.1 k.isLt.le a) ≤ exactMin n a := by
        calc exactMin k.1 (prefixVec k.1 k.isLt.le a)
            ≤ (prefixVec k.1 k.isLt.le a).ofLp ⟨iHat.1, hik⟩ :=
              exactMin_le_ofLp (prefixVec k.1 k.isLt.le a) ⟨iHat.1, hik⟩
          _ = a.ofLp iHat := by simp
          _ = exactMin n a := (exactMin_eq_maxActiveIndex hn a).symm
      exact tendsto_deriv_smoothMin_gap_one hg hkpos a (lt_of_le_of_lt hpre_le hmin_lt)
    simpa using tendsto_finsetProd _ hterm
  have htail :
      Tendsto
        (fun ε ↦ if iHat.1 = 0 then (1 : ℝ) else
          1 - deriv (g ε)
            (a.ofLp iHat - smoothMin (g ε) iHat.1 (prefixVec iHat.1 iHat.isLt.le a)))
        (𝓝[>] 0) (𝓝 1) := by
    by_cases hi0 : iHat.1 = 0
    · simp [hi0]
    · have hipos : 0 < iHat.1 := Nat.pos_of_ne_zero hi0
      have hderiv0 :
          Tendsto (fun ε ↦ deriv (g ε)
            (a.ofLp iHat - smoothMin (g ε) iHat.1 (prefixVec iHat.1 iHat.isLt.le a)))
            (𝓝[>] 0) (𝓝 0) := by
        set r0 : ℝ := a.ofLp iHat - exactMin iHat.1 (prefixVec iHat.1 iHat.isLt.le a)
        have hr0_nonpos : r0 ≤ 0 := by
          have hle := exactMin_le_exactMin_prefixVec hipos iHat.isLt.le a
          rw [exactMin_eq_maxActiveIndex hn a] at hle
          exact sub_nonpos.2 hle
        obtain ⟨s0, hs0, hleft_unif⟩ := hleft
        by_cases hr0_gt : -s0 < r0
        · have hr_lim :
              Tendsto
                (fun ε ↦ a.ofLp iHat - smoothMin (g ε) iHat.1 (prefixVec iHat.1 iHat.isLt.le a))
                (𝓝[>] 0) (𝓝 r0) :=
            tendsto_const_nhds.sub (tendsto_smoothMin_prefixVec hg hipos iHat.isLt.le a)
          have hgt_ev :
              ∀ᶠ ε in 𝓝[>] 0,
                -s0 ≤ a.ofLp iHat - smoothMin (g ε) iHat.1 (prefixVec iHat.1 iHat.isLt.le a) :=
            hr_lim.eventually (mem_of_superset (isOpen_Ioi.mem_nhds hr0_gt) fun _ hx ↦ hx.le)
          have hle_ev :
              ∀ᶠ ε in 𝓝[>] 0,
                a.ofLp iHat - smoothMin (g ε) iHat.1 (prefixVec iHat.1 iHat.isLt.le a) ≤ 0 := by
            refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
            have hle := exactMin_le_smoothMin (hupper ε (Set.mem_Ioi.1 hε)) iHat.1
              (prefixVec iHat.1 iHat.isLt.le a)
            have hr0_le := exactMin_le_exactMin_prefixVec hipos iHat.isLt.le a
            rw [exactMin_eq_maxActiveIndex hn a] at hr0_le
            linarith
          exact tendsto_deriv_of_tendstoUniformlyOn_const hleft_unif (hgt_ev.and hle_ev)
        · have hr0_lt : a.ofLp iHat < exactMin iHat.1 (prefixVec iHat.1 iHat.isLt.le a) := by
            have : r0 ≤ -s0 := not_lt.1 hr0_gt
            linarith [show r0 < 0 by linarith]
          exact tendsto_deriv_smoothMin_gap_zero hg hipos a hr0_lt
      simpa [hi0] using (tendsto_const_nhds (x := (1 : ℝ))).sub hderiv0
  have hmul :
      Tendsto
        (fun ε ↦
          (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ iHat.1 < k.1),
            deriv (g ε) (a.ofLp k - smoothMin (g ε) k.1 (prefixVec k.1 k.isLt.le a))) *
            (if iHat.1 = 0 then (1 : ℝ) else
              1 - deriv (g ε)
                (a.ofLp iHat - smoothMin (g ε) iHat.1 (prefixVec iHat.1 iHat.isLt.le a))))
        (𝓝[>] 0) (𝓝 1) := by
    simpa using hprod.mul htail
  refine hmul.congr' ?_
  refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
  exact (probWeight_eq_prod (hg.reg (Set.mem_Ioi.1 hε)).contDiff hn iHat a).symm

/-- Pointwise convergence of every probability weight `probWeight (g ε) n j a` to the indicator of
`maxActiveIndex hn a`. -/
theorem tendsto_probWeight_indicator_maxActiveIndex {g : ℝ → ℝ → ℝ}
    (hg : IsPositivePartApprox g) (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε))
    (hleft : HasLeftZeroGradLimit g) {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ probWeight (g ε) n j a) (𝓝[>] 0)
      (𝓝 (if j = maxActiveIndex hn a then (1 : ℝ) else 0)) := by
  by_cases hj : j = maxActiveIndex hn a
  · subst hj
    simpa using tendsto_probWeight_maxActiveIndex_one hg hupper hleft hn a
  · simp only [hj, ite_false]
    have h1 := tendsto_probWeight_maxActiveIndex_one hg hupper hleft hn a
    have hsub : Tendsto (fun ε ↦ 1 - probWeight (g ε) n (maxActiveIndex hn a) a) (𝓝[>] 0)
        (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub ?_ ?_
    · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
      exact probWeight_nonneg (hg.reg (Set.mem_Ioi.1 hε)) hn j a
    · refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
      have hreg := hg.reg (Set.mem_Ioi.1 hε)
      have hsum_le :
          probWeight (g ε) n j a + probWeight (g ε) n (maxActiveIndex hn a) a ≤
            ∑ k : Fin n, probWeight (g ε) n k a := by
        have hpair : ({j, maxActiveIndex hn a} : Finset (Fin n)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair fun k _ _ ↦
          probWeight_nonneg hreg hn k a
        rwa [Finset.sum_pair hj] at hle
      linarith [sum_probWeight_eq_one hreg hn a]

/-- Exact formula for `limitProbWeight g n j a` as the indicator of `maxActiveIndex hn a`. -/
theorem limitProbWeight_eq_indicator_maxActiveIndex {g : ℝ → ℝ → ℝ}
    (hg : IsPositivePartApprox g) (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε))
    (hleft : HasLeftZeroGradLimit g) {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    limitProbWeight g n j a = if j = maxActiveIndex hn a then 1 else 0 :=
  (tendsto_probWeight_indicator_maxActiveIndex hg hupper hleft hn j a).limUnder_eq

/-- On `Ω`, the gradient `∇ (smoothMinEnvelope (g ε) φ) x` converges as `ε → 0⁺` to the gradient
of the active component with the largest index. -/
theorem tendsto_gradient_smoothMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {g : ℝ → ℝ → ℝ}
    (hg : IsPositivePartApprox g) (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε))
    (hleft : HasLeftZeroGradLimit g) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    Tendsto (fun ε ↦ ∇ (smoothMinEnvelope (g ε) φ) x) (𝓝[>] 0)
      (𝓝 (∇ (φ (maxActiveIndex hn (WithLp.toLp 2 fun k ↦ φ k x))) x)) := by
  set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
  have hsum :
      Tendsto (fun ε ↦ ∑ i : Fin n, probWeight (g ε) n i a • ∇ (φ i) x) (𝓝[>] 0)
        (𝓝 (∑ i : Fin n, (if i = maxActiveIndex hn a then (1 : ℝ) else 0) • ∇ (φ i) x)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_probWeight_indicator_maxActiveIndex hg hupper hleft hn i a).smul_const _
  have htarget :
      (∑ i : Fin n, (if i = maxActiveIndex hn a then (1 : ℝ) else 0) • ∇ (φ i) x) =
        ∇ (φ (maxActiveIndex hn a)) x := by
    have hite : ∀ i : Fin n,
        (if i = maxActiveIndex hn a then (1 : ℝ) else 0) • ∇ (φ i) x =
          if i = maxActiveIndex hn a then ∇ (φ i) x else 0 := fun i ↦ by
      split_ifs <;> simp
    simp_rw [hite]
    simp
  rw [htarget] at hsum
  refine hsum.congr' ?_
  refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
  exact (gradient_smoothMinEnvelope_eq hΩ hφ (hg.reg (Set.mem_Ioi.1 hε)) hx).symm

end WeightConvergence

/-! ### Gradient active-set convergence -/

section GradientActiveSets

/-- For every `x` and `i : Fin n`, membership in `gradientActiveSet Ω (g ε) φ i`
eventually agrees with membership in `limitGradientActiveSet Ω φ i` as `ε → 0⁺`. -/
theorem eventually_mem_gradientActiveSet_iff_mem_limitGradientActiveSet {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε)) (hleft : HasLeftZeroGradLimit g)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ ε in 𝓝[>] 0, x ∈ gradientActiveSet Ω (g ε) φ i ↔ x ∈ limitGradientActiveSet Ω φ i := by
  set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
  set iHat : Fin n := maxActiveIndex i.pos a
  have hgt : ∀ᶠ ε in 𝓝[>] 0, (1 / 2 : ℝ) < probWeight (g ε) n iHat a := by
    have ht := tendsto_probWeight_indicator_maxActiveIndex hg hupper hleft i.pos iHat a
    simp only [iHat, ite_true] at ht
    exact ht.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hlt : ∀ j : Fin n, ∀ᶠ ε in 𝓝[>] 0, j ≠ iHat → probWeight (g ε) n j a < 1 / 2 := by
    intro j
    by_cases hj : j = iHat
    · exact Eventually.of_forall fun _ hne ↦ absurd hj hne
    · have ht := tendsto_probWeight_indicator_maxActiveIndex hg hupper hleft i.pos j a
      simp only [iHat, hj, ite_false] at ht
      filter_upwards [ht.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with ε hε _
      exact hε
  filter_upwards [hgt, Filter.eventually_all.2 hlt] with ε hgt_ε hlt_ε
  rw [mem_gradientActiveSet_iff, mem_limitGradientActiveSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmax ↦ ?_, fun heq j ↦ ?_⟩
  · by_contra hne
    have h1 := hmax iHat
    have h2 := hlt_ε i hne
    linarith
  · by_cases hj : j = i
    · rw [hj]
    · have hj_ne : j ≠ iHat := fun hji ↦ hj (hji.trans heq.symm)
      have hi_eq : probWeight (g ε) n i a = probWeight (g ε) n iHat a := by rw [heq]
      rw [hi_eq]
      exact (hlt_ε j hj_ne).le.trans hgt_ε.le

/-- Pointwise convergence of the indicator functions of `gradientActiveSet Ω (g ε) φ i` to the
indicator of `limitGradientActiveSet Ω φ i` as `ε → 0⁺`. -/
theorem tendsto_indicator_gradientActiveSet {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε)) (hleft : HasLeftZeroGradLimit g)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε ↦ (gradientActiveSet Ω (g ε) φ i).indicator (fun _ ↦ (1 : ℝ)) x)
      (𝓝[>] 0) (𝓝 ((limitGradientActiveSet Ω φ i).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_gradientActiveSet_iff_mem_limitGradientActiveSet
    Ω hg hupper hleft φ i x] with ε hiff
  by_cases hmem : x ∈ limitGradientActiveSet Ω φ i
  · simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.2 hmem)]
  · simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (hiff.not.2 hmem)]

/-- Under `IsPositivePartApprox`, `IsPositivePartUpperBound`, and `HasLeftZeroGradLimit`,
`limitGradientActiveSet Ω φ i` coincides with the argmax set of `limitProbWeight g`. -/
theorem limitGradientActiveSet_eq_argmax_of_hypotheses {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {g : ℝ → ℝ → ℝ} (hg : IsPositivePartApprox g)
    (hupper : ∀ ε > 0, IsPositivePartUpperBound (g ε)) (hleft : HasLeftZeroGradLimit g)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ limitGradientActiveSet Ω φ i ↔
      x ∈ closure Ω ∧
        ∀ j : Fin n, limitProbWeight g n j (WithLp.toLp 2 fun k ↦ φ k x) ≤
          limitProbWeight g n i (WithLp.toLp 2 fun k ↦ φ k x) :=
  limitGradientActiveSet_eq_argmax_limitProbWeight
    (fun j ↦ tendsto_probWeight_indicator_maxActiveIndex hg hupper hleft i.pos j _)

end GradientActiveSets

/-! ### Moreau vs square-root comparison and Log-Sum-Exp calculus -/

section ExamplesAndLogSumExp

/-- For the Moreau positive-part regularization, all gradient weight concentrates on
`maxActiveIndex hn a`. -/
theorem tendsto_probWeight_moreauPosPart {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ probWeight (moreauPosPart ε) n j a) (𝓝[>] 0)
      (𝓝 (if j = maxActiveIndex hn a then (1 : ℝ) else 0)) :=
  tendsto_probWeight_indicator_maxActiveIndex isPositivePartApprox_moreauPosPart
    (fun _ hε ↦ isPositivePartUpperBound_moreauPosPart hε) hasLeftZeroGradLimit_moreauPosPart
    hn j a

theorem limitProbWeight_moreauPosPart {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    limitProbWeight moreauPosPart n j a = if j = maxActiveIndex hn a then 1 else 0 :=
  limitProbWeight_eq_indicator_maxActiveIndex isPositivePartApprox_moreauPosPart
    (fun _ hε ↦ isPositivePartUpperBound_moreauPosPart hε) hasLeftZeroGradLimit_moreauPosPart
    hn j a

/-- The square-root regularization `sqrtPosPart ε` satisfies the upper-bound condition
`sqrtPosPart ε s ≤ max s 0` for `0 < ε`. -/
theorem isPositivePartUpperBound_sqrtPosPart {ε : ℝ} (hε : 0 < ε) :
    IsPositivePartUpperBound (sqrtPosPart ε) := fun s ↦ by
  have hsqrt : Real.sqrt (s ^ 2 + ε ^ 2) ≤ |s| + ε :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [add_sq, sq_abs]
      nlinarith [abs_nonneg s, hε.le]⟩
  have hmax : max s 0 = (s + |s|) / 2 := by
    rcases le_total s 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [sqrtPosPart_def, hmax]
  linarith

/-- Explicit counterexample at `n = 2`, `a = 0`: for every `ε > 0`, `sqrtPosPart ε` assigns
equal probability weight `1 / 2` to both coordinates instead of concentrating on the largest
active index `1`. -/
theorem probWeight_sqrtPosPart_two_zero {ε : ℝ} (hε : 0 < ε) :
    probWeight (sqrtPosPart ε) 2 0 (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 2 ∧
      probWeight (sqrtPosPart ε) 2 1 (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := by
  have hc1 : ContDiff ℝ 1 (sqrtPosPart ε) := (contDiff_sqrtPosPart hε).of_le (by norm_num)
  have hdrop : dropLast (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    simp
  have hsm : smoothMin (sqrtPosPart ε) 1 (dropLast (0 : EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [hdrop, smoothMin_one]
    simp
  have h1 : probWeight (sqrtPosPart ε) 2 1 (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := by
    change probWeight (sqrtPosPart ε) 2 (Fin.last 1) 0 = 1 / 2
    rw [probWeight_succ_last hc1 le_rfl (0 : EuclideanSpace ℝ (Fin 2)), PiLp.zero_apply, hsm,
      sub_zero, deriv_sqrtPosPart_zero hε]
    norm_num
  have h0 : probWeight (sqrtPosPart ε) 2 0 (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := by
    change probWeight (sqrtPosPart ε) 2 (0 : Fin 1).castSucc 0 = 1 / 2
    rw [probWeight_succ_castSucc hc1 le_rfl 0 (0 : EuclideanSpace ℝ (Fin 2)), PiLp.zero_apply,
      hsm, sub_zero, deriv_sqrtPosPart_zero hε, hdrop, probWeight_one]
    norm_num
  exact ⟨h0, h1⟩

/-- Refutation of the `0`/`1` limit weight claim for `sqrtPosPart` at `n = 2`, `a = 0`:
`maxActiveIndex _ 0 = 1`, yet both `limitProbWeight sqrtPosPart 2 0 0` and
`limitProbWeight sqrtPosPart 2 1 0` equal `1 / 2`. -/
theorem limitProbWeight_sqrtPosPart_two_zero :
    maxActiveIndex (by omega : 0 < 2) (0 : EuclideanSpace ℝ (Fin 2)) = 1 ∧
      limitProbWeight sqrtPosPart 2 0 (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 2 ∧
      limitProbWeight sqrtPosPart 2 1 (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 2 := by
  have hmax : maxActiveIndex (by omega : 0 < 2) (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by
    refine le_antisymm (Fin.le_last _) (le_maxActiveIndex (by omega : 0 < 2) ?_)
    rw [mem_activeIndices_iff, exactMin_eq_inf' (by omega : 0 < 2)]
    simp
  have ht0 :
      Tendsto (fun ε ↦ probWeight (sqrtPosPart ε) 2 0 (0 : EuclideanSpace ℝ (Fin 2)))
        (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦
      (probWeight_sqrtPosPart_two_zero (Set.mem_Ioi.1 hε)).1.symm))
  have ht1 :
      Tendsto (fun ε ↦ probWeight (sqrtPosPart ε) 2 1 (0 : EuclideanSpace ℝ (Fin 2)))
        (𝓝[>] 0) (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦
      (probWeight_sqrtPosPart_two_zero (Set.mem_Ioi.1 hε)).2.symm))
  exact ⟨hmax, ht0.limUnder_eq, ht1.limUnder_eq⟩

private lemma logSumExpMin_denom_pos (ε : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ i : Fin n, Real.exp (-a.ofLp i / ε) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma logSumExpMin_arg_pos (ε : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    0 < (1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  exact mul_pos (one_div_pos.2 hn_pos) (logSumExpMin_denom_pos ε hn a)

/-- When `1 ≤ n`, `logSumExpMin ε n` is analytic (`ContDiff ℝ ⊤`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_logSumExpMin (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ContDiff ℝ ⊤ (logSumExpMin ε n) := by
  have hfun : logSumExpMin ε n = fun a : EuclideanSpace ℝ (Fin n) ↦
      -ε * Real.log ((1 / (n : ℝ)) * ∑ i : Fin n,
        Real.exp (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) a / ε)) := by
    ext a
    simp [logSumExpMin_def]
  rw [hfun]
  refine contDiff_const.mul ((contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)).log fun a ↦
    (logSumExpMin_arg_pos ε hn a).ne')
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.neg.div_const ε).exp

theorem differentiable_logSumExpMin (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℝ (logSumExpMin ε n) :=
  (contDiff_logSumExpMin ε hn).differentiable (by simp)

/-- Fréchet derivative of `logSumExpMin ε n` for `ε ≠ 0` and `1 ≤ n`. -/
theorem hasFDerivAt_logSumExpMin {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (logSumExpMin ε n)
      (∑ i : Fin n,
        (Real.exp (-a.ofLp i / ε) / ∑ k : Fin n, Real.exp (-a.ofLp k / ε)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) a := by
  have hfun : logSumExpMin ε n = fun x : EuclideanSpace ℝ (Fin n) ↦
      -ε * Real.log ((1 / (n : ℝ)) * ∑ i : Fin n,
        Real.exp (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x / ε)) := by
    ext x
    simp [logSumExpMin_def]
  rw [hfun]
  have hterm : ∀ i : Fin n, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x / ε))
      (Real.exp (-a.ofLp i / ε) •
        ((-ε⁻¹) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) a := fun i ↦ by
    have hp : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          -(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x / ε)
        ((-ε⁻¹) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) a := by
      convert (((EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := a)).neg.const_mul ε⁻¹) using 1
      · ext x
        simp [div_eq_mul_inv, mul_comm]
      · ext v
        simp
    simpa [PiLp.proj_apply] using hp.exp
  have hsum : HasFDerivAt
      (fun x ↦ ∑ i : Fin n, Real.exp (-(EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x / ε))
      (∑ i : Fin n, Real.exp (-a.ofLp i / ε) •
        ((-ε⁻¹) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) a :=
    (HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦ hterm i).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp)
  have hlog := (hsum.const_mul (1 / (n : ℝ))).log (logSumExpMin_arg_pos ε hn a).ne'
  refine (hlog.const_mul (-ε)).congr_fderiv ?_
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  set S : ℝ := ∑ k : Fin n, Real.exp (-a.ofLp k / ε)
  have hS0 : S ≠ 0 := (logSumExpMin_denom_pos ε hn a).ne'
  ext v
  simp only [smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul]
  change -ε * ((1 / (n : ℝ) * S)⁻¹ *
      ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε) * (-ε⁻¹ * v.ofLp i))) =
    ∑ i : Fin n, Real.exp (-a.ofLp i / ε) / S * v.ofLp i
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hε, hn0, hS0]

/-- Gradient characterization of `logSumExpMin ε n` as the soft-min weight vector. -/
theorem hasGradientAt_logSumExpMin {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logSumExpMin ε n)
      (WithLp.toLp 2 fun j ↦
        Real.exp (-a.ofLp j / ε) / ∑ i : Fin n, Real.exp (-a.ofLp i / ε)) a := by
  refine hasGradientAt_iff_hasFDerivAt.2 ((hasFDerivAt_logSumExpMin hε hn a).congr_fderiv ?_)
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem gradient_logSumExpMin {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    ∇ (logSumExpMin ε n) a =
      WithLp.toLp 2 fun j ↦
        Real.exp (-a.ofLp j / ε) / ∑ i : Fin n, Real.exp (-a.ofLp i / ε) :=
  (hasGradientAt_logSumExpMin hε hn a).gradient

theorem gradient_logSumExpMin_ofLp {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∇ (logSumExpMin ε n) a).ofLp j =
      Real.exp (-a.ofLp j / ε) / ∑ i : Fin n, Real.exp (-a.ofLp i / ε) := by
  rw [gradient_logSumExpMin hε hn a]

/-- Pointwise convergence of the soft-min gradient weights to the uniform distribution on
`activeIndices a` as `ε → 0⁺`. -/
theorem tendsto_softmin_weight {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    (a : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ (∇ (logSumExpMin ε n) a).ofLp j) (𝓝[>] 0)
      (𝓝 (if j ∈ activeIndices a then 1 / ((activeIndices a).card : ℝ) else 0)) := by
  set m : ℝ := exactMin n a
  have hshift : ∀ ε : ℝ,
      Real.exp (-a.ofLp j / ε) / ∑ i : Fin n, Real.exp (-a.ofLp i / ε) =
        Real.exp (-(a.ofLp j - m) / ε) / ∑ i : Fin n, Real.exp (-(a.ofLp i - m) / ε) := by
    intro ε
    have hmul : ∀ i : Fin n,
        Real.exp (-a.ofLp i / ε) * Real.exp (m / ε) = Real.exp (-(a.ofLp i - m) / ε) := fun i ↦ by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-a.ofLp j / ε) / ∑ i : Fin n, Real.exp (-a.ofLp i / ε)
        = (Real.exp (-a.ofLp j / ε) * Real.exp (m / ε)) /
            ((∑ i : Fin n, Real.exp (-a.ofLp i / ε)) * Real.exp (m / ε)) :=
          (mul_div_mul_right _ _ (Real.exp_pos _).ne').symm
      _ = Real.exp (-(a.ofLp j - m) / ε) / ∑ i : Fin n, Real.exp (-(a.ofLp i - m) / ε) := by
          rw [hmul j, Finset.sum_mul]
          simp_rw [hmul]
  have hterm : ∀ i : Fin n,
      Tendsto (fun ε ↦ Real.exp (-(a.ofLp i - m) / ε)) (𝓝[>] 0)
        (𝓝 (if i ∈ activeIndices a then (1 : ℝ) else 0)) := by
    intro i
    by_cases hi : i ∈ activeIndices a
    · have heq : a.ofLp i = m := ((mem_activeIndices_iff a i).1 hi).symm
      simp [hi, heq]
    · have hlt : m < a.ofLp i :=
        lt_of_le_of_ne (exactMin_le_ofLp a i) ((mem_activeIndices_iff a i).not.1 hi)
      have hc : 0 < a.ofLp i - m := sub_pos.2 hlt
      simp only [hi, ite_false]
      have hdiv : Tendsto (fun ε : ℝ ↦ -(a.ofLp i - m) / ε) (𝓝[>] 0) atBot := by
        simpa [div_eq_mul_inv, neg_mul] using
          Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hc) tendsto_inv_nhdsGT_zero
      exact Real.tendsto_exp_atBot.comp hdiv
  have hdenom :
      Tendsto (fun ε ↦ ∑ i : Fin n, Real.exp (-(a.ofLp i - m) / ε)) (𝓝[>] 0)
        (𝓝 ((activeIndices a).card : ℝ)) := by
    have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
    have hcard :
        (∑ i : Fin n, if i ∈ activeIndices a then (1 : ℝ) else 0) =
          ((activeIndices a).card : ℝ) := by
      simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rwa [hcard] at hsum
  have hcard_ne : ((activeIndices a).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 (activeIndices_nonempty hn a)).ne'
  have hdiv := (hterm j).div hdenom hcard_ne
  have hval :
      (if j ∈ activeIndices a then (1 : ℝ) else 0) / ((activeIndices a).card : ℝ) =
        if j ∈ activeIndices a then 1 / ((activeIndices a).card : ℝ) else 0 := by
    split_ifs <;> simp
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [← hshift ε, gradient_logSumExpMin_ofLp (Set.mem_Ioi.1 hε).ne' hn a j]

/-- Chain rule formula for the gradient of the Log-Sum-Exp envelope on `Ω`. -/
theorem gradient_logSumExpMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {ε : ℝ} (hε : ε ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∇ (fun y ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i y)) x =
      ∑ i : Fin n,
        (Real.exp (-φ i x / ε) / ∑ k : Fin n, Real.exp (-φ k x / ε)) • ∇ (φ i) x := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ WithLp.toLp 2 fun k ↦ φ k z
  have hΦ_eq : Φ = ∑ k : Fin n, fun z ↦ φ k z • EuclideanSpace.single k (1 : ℝ) := by
    ext z i
    simp [Φ, Finset.sum_apply, Pi.single_apply]
  have hφ_diff : ∀ i : Fin n, DifferentiableAt ℝ (φ i) x := fun i ↦
    ((hφ i).mono subset_closure).differentiableOn (by norm_num) x hx
      |>.differentiableAt (hΩ.isOpen.mem_nhds hx)
  have hΦ_deriv : HasFDerivAt Φ
      (∑ k : Fin n, (fderiv ℝ (φ k) x).smulRight (EuclideanSpace.single k (1 : ℝ))) x := by
    rw [hΦ_eq]
    exact HasFDerivAt.sum fun k _ ↦ (hφ_diff k).hasFDerivAt.smul_const _
  have hcomp := ((hasGradientAt_logSumExpMin hε hn (Φ x)).hasFDerivAt).comp x hΦ_deriv
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (hcomp.congr_fderiv ?_))
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_left, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, (hφ_diff i).hasGradientAt.hasFDerivAt.fderiv]
  simp only [InnerProductSpace.toDual_apply_apply, Φ]
  ring

/-- Pointwise convergence of the Log-Sum-Exp envelope gradient on `Ω` to the uniform average of
active component gradients as `ε → 0⁺`. -/
theorem tendsto_gradient_logSumExpMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    Tendsto (fun ε ↦ ∇ (fun y ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i y)) x) (𝓝[>] 0)
      (𝓝 ((1 / ((activeIndices (WithLp.toLp 2 fun i ↦ φ i x)).card : ℝ)) •
        ∑ i ∈ activeIndices (WithLp.toLp 2 fun i ↦ φ i x), ∇ (φ i) x)) := by
  set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ φ k x
  have hsum :
      Tendsto (fun ε ↦ ∑ i : Fin n, (∇ (logSumExpMin ε n) a).ofLp i • ∇ (φ i) x)
        (𝓝[>] 0)
        (𝓝 (∑ i : Fin n,
          (if i ∈ activeIndices a then 1 / ((activeIndices a).card : ℝ) else 0) •
            ∇ (φ i) x)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_softmin_weight hn i a).smul_const _
  have htarget :
      (∑ i : Fin n,
          (if i ∈ activeIndices a then 1 / ((activeIndices a).card : ℝ) else 0) •
            ∇ (φ i) x) =
        (1 / ((activeIndices a).card : ℝ)) • ∑ i ∈ activeIndices a, ∇ (φ i) x := by
    have hite : ∀ i : Fin n,
        (if i ∈ activeIndices a then 1 / ((activeIndices a).card : ℝ) else 0) •
            ∇ (φ i) x =
          if i ∈ activeIndices a then
            (1 / ((activeIndices a).card : ℝ)) • ∇ (φ i) x else 0 := fun i ↦ by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.smul_sum]
  rw [htarget] at hsum
  refine hsum.congr' ?_
  refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun ε hε ↦ ?_)
  dsimp only
  have hε0 : ε ≠ 0 := (Set.mem_Ioi.1 hε).ne'
  rw [gradient_logSumExpMinEnvelope hΩ hn hφ hε0 hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_logSumExpMin_ofLp hε0 hn a i]

/-- Global concavity of `logSumExpMin ε n` on `EuclideanSpace ℝ (Fin n)` for `0 < ε` and
`1 ≤ n`. -/
theorem concaveOn_logSumExpMin {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ConcaveOn ℝ Set.univ (logSumExpMin ε n) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    subst ht1
    simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hs1 : s = 1 := by linarith
    subst hs1
    simp
  have hpq : (1 / s).HolderConjugate (1 / t) := Real.holderConjugate_one_div hs_pos ht_pos hst
  let f : Fin n → ℝ := fun i ↦ Real.exp (-a.ofLp i / ε) ^ s
  let g : Fin n → ℝ := fun i ↦ Real.exp (-b.ofLp i / ε) ^ t
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin n)))
    (f := f) (g := g) hpq
    (fun i _ ↦ Real.rpow_nonneg (Real.exp_pos (-a.ofLp i / ε)).le s)
    (fun i _ ↦ Real.rpow_nonneg (Real.exp_pos (-b.ofLp i / ε)).le t)
  have hprod_eq : ∀ i : Fin n, f i * g i = Real.exp (-(s • a + t • b).ofLp i / ε) := fun i ↦ by
    simp only [f, g, ← Real.exp_mul, ← Real.exp_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    ring
  have hf_pow : ∀ i : Fin n, f i ^ (1 / s) = Real.exp (-a.ofLp i / ε) := fun i ↦ by
    dsimp only [f]
    rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hg_pow : ∀ i : Fin n, g i ^ (1 / t) = Real.exp (-b.ofLp i / ε) := fun i ↦ by
    dsimp only [g]
    rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel ht_pos.ne', Real.rpow_one]
  simp_rw [hprod_eq, hf_pow, hg_pow, one_div_one_div] at hholder
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hinv_n : (1 / (n : ℝ)) = (1 / (n : ℝ)) ^ s * (1 / (n : ℝ)) ^ t := by
    rw [← Real.rpow_add (one_div_pos.2 hn_pos), hst, Real.rpow_one]
  have havg_le :
      (1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-(s • a + t • b).ofLp i / ε) ≤
        ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε)) ^ s *
          ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-b.ofLp i / ε)) ^ t := by
    calc (1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-(s • a + t • b).ofLp i / ε)
        ≤ (1 / (n : ℝ)) * ((∑ i : Fin n, Real.exp (-a.ofLp i / ε)) ^ s *
            (∑ i : Fin n, Real.exp (-b.ofLp i / ε)) ^ t) :=
          mul_le_mul_of_nonneg_left hholder (one_div_nonneg.2 hn_pos.le)
      _ = ((1 / (n : ℝ)) ^ s * (∑ i : Fin n, Real.exp (-a.ofLp i / ε)) ^ s) *
            ((1 / (n : ℝ)) ^ t * (∑ i : Fin n, Real.exp (-b.ofLp i / ε)) ^ t) := by
          conv_lhs => rw [hinv_n]
          ring
      _ = ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-a.ofLp i / ε)) ^ s *
            ((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp (-b.ofLp i / ε)) ^ t := by
          rw [← Real.mul_rpow (one_div_nonneg.2 hn_pos.le) (logSumExpMin_denom_pos ε hn a).le,
            ← Real.mul_rpow (one_div_nonneg.2 hn_pos.le) (logSumExpMin_denom_pos ε hn b).le]
  have ha_pos := logSumExpMin_arg_pos ε hn a
  have hb_pos := logSumExpMin_arg_pos ε hn b
  have hlog := Real.log_le_log (logSumExpMin_arg_pos ε hn (s • a + t • b)) havg_le
  rw [Real.log_mul (Real.rpow_pos_of_pos ha_pos s).ne' (Real.rpow_pos_of_pos hb_pos t).ne',
    Real.log_rpow ha_pos, Real.log_rpow hb_pos] at hlog
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.2 hε.le)
  simp only [logSumExpMin_def, smul_eq_mul]
  linarith

theorem norm_gradient_logSumExpMin_le_one {ε : ℝ} (hε : ε ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (logSumExpMin ε n) a‖ ≤ 1 := by
  have hsq : ‖∇ (logSumExpMin ε n) a‖ ^ 2 ≤ 1 := by
    have hw_nn : ∀ i : Fin n, 0 ≤ (∇ (logSumExpMin ε n) a).ofLp i := fun i ↦ by
      rw [gradient_logSumExpMin_ofLp hε hn a i]
      exact div_nonneg (Real.exp_pos _).le (logSumExpMin_denom_pos ε hn a).le
    have hsum : ∑ i : Fin n, (∇ (logSumExpMin ε n) a).ofLp i = 1 := by
      simp_rw [gradient_logSumExpMin_ofLp hε hn a]
      rw [← Finset.sum_div, div_self (logSumExpMin_denom_pos ε hn a).ne']
    have hw_le : ∀ i : Fin n, (∇ (logSumExpMin ε n) a).ofLp i ≤ 1 := fun i ↦ by
      have h1 := Finset.single_le_sum (fun k _ ↦ hw_nn k) (Finset.mem_univ i)
      linarith
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(∇ (logSumExpMin ε n) a).ofLp i‖ ^ 2
        = ∑ i : Fin n, (∇ (logSumExpMin ε n) a).ofLp i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin n, (∇ (logSumExpMin ε n) a).ofLp i :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hw_nn i, hw_le i]
      _ = 1 := hsum
  exact (abs_le_of_sq_le_sq' (by simpa using hsq) zero_le_one).2

theorem lipschitzWith_logSumExpMin (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    LipschitzWith 1 (logSumExpMin ε n) := by
  by_cases hε : ε = 0
  · subst hε
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simp [logSumExpMin_def]
  · refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ differentiable_logSumExpMin ε hn x)
      (fun x _ ↦ (TauCeti.norm_gradient_eq_norm_fderiv _ x).symm.trans_le
        (norm_gradient_logSumExpMin_le_one hε hn x)) (Set.mem_univ b) (Set.mem_univ a)

/-- Smoothness (`ContDiffOn ℝ 2`) of the Log-Sum-Exp envelope on `closure Ω`. -/
theorem contDiffOn_logSumExpMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (ε : ℝ) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) :
    ContDiffOn ℝ 2 (fun x ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i x)) (closure Ω) :=
  ((contDiff_logSumExpMin ε hn).of_le le_top).contDiffOn.comp
    ((PiLp.contDiff_toLp (p := 2) (E := fun _ : Fin n ↦ ℝ)).comp_contDiffOn
      (contDiffOn_pi' hφ)) fun _ _ ↦ Set.mem_univ _

private lemma isPaperDomain_mem_nhds_closure_aux {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : closure Ω ∈ 𝓝 x :=
  mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure

private lemma lipschitzOnWith_closure_aux {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {s : Set E} {f : E → F} {K : ℝ≥0} (hlip : LipschitzOnWith K f s)
    (hcont : ContinuousOn f (closure s)) :
    LipschitzOnWith K f (closure s) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨xs, hxs, hxlim⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨ys, hys, hylim⟩ := mem_closure_iff_seq_limit.1 hy
  have h1 : Tendsto (fun k ↦ dist (f (xs k)) (f (ys k))) atTop (𝓝 (dist (f x) (f y))) :=
    ((hcont.continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxlim
          (Eventually.of_forall fun k ↦ subset_closure (hxs k)))).dist
      ((hcont.continuousWithinAt hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hylim
          (Eventually.of_forall fun k ↦ subset_closure (hys k))))
  exact le_of_tendsto_of_tendsto h1 ((hxlim.dist hylim).const_mul _)
    (Eventually.of_forall fun k ↦ hlip.dist_le_mul (xs k) (hxs k) (ys k) (hys k))

/-- Uniform Lipschitz bound on `closure Ω` for the Log-Sum-Exp envelope. -/
theorem lipschitzOnWith_logSumExpMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {L : ℝ}
    (hL : ∀ i, ∀ x ∈ closure Ω, ‖fderivWithin ℝ (φ i) (closure Ω) x‖ ≤ L)
    {ε : ℝ} (hε : ε ≠ 0) :
    LipschitzOnWith L.toNNReal
      (fun x ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i x)) (closure Ω) := by
  have hL_nn : 0 ≤ L := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    exact (norm_nonneg _).trans (hL ⟨0, hn⟩ x₀ hx₀)
  refine lipschitzOnWith_closure_aux (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_)
    (contDiffOn_logSumExpMinEnvelope ε hn hφ).continuousOn
  rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, dist_eq_norm]
  have hdiff : ∀ z ∈ Ω,
      DifferentiableAt ℝ (fun w ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i w)) z :=
    fun z hz ↦ (((contDiffOn_logSumExpMinEnvelope ε hn hφ).mono subset_closure).differentiableOn
      (by norm_num) z hz).differentiableAt (hΩ.isOpen.mem_nhds hz)
  have hbd : ∀ z ∈ Ω,
      ‖fderiv ℝ (fun w ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i w)) z‖ ≤ L := fun z hz ↦ by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv, gradient_logSumExpMinEnvelope hΩ hn hφ hε hz]
    set a := WithLp.toLp 2 fun k ↦ φ k z
    have h1 :
        ‖∑ i : Fin n,
          (Real.exp (-φ i z / ε) / ∑ k : Fin n, Real.exp (-φ k z / ε)) • ∇ (φ i) z‖ ≤
          ∑ i : Fin n,
            (Real.exp (-φ i z / ε) / ∑ k : Fin n, Real.exp (-φ k z / ε)) * ‖∇ (φ i) z‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg
          (div_nonneg (Real.exp_pos _).le (logSumExpMin_denom_pos ε hn a).le)])
    have h2 :
        ∑ i : Fin n,
            (Real.exp (-φ i z / ε) / ∑ k : Fin n, Real.exp (-φ k z / ε)) * ‖∇ (φ i) z‖ ≤
          ∑ i : Fin n,
            (Real.exp (-φ i z / ε) / ∑ k : Fin n, Real.exp (-φ k z / ε)) * L :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
        rw [TauCeti.norm_gradient_eq_norm_fderiv,
          ← fderivWithin_of_mem_nhds (isPaperDomain_mem_nhds_closure_aux hΩ hz)]
        exact hL i z (subset_closure hz))
        (div_nonneg (Real.exp_pos _).le (logSumExpMin_denom_pos ε hn a).le)
    rw [← Finset.sum_mul, ← Finset.sum_div,
      div_self (logSumExpMin_denom_pos ε hn a).ne', one_mul] at h2
    exact h1.trans h2
  simpa [Real.norm_eq_abs] using hΩ.convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hy hx

/-- Preservation of `C`-semiconcavity under the Log-Sum-Exp envelope on `Ω`. -/
theorem isSemiConcaveOn_logSumExpMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {C : ℝ}
    (hC : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemiConcaveOn C Ω (fun x ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i x)) := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨x₀, hx₀⟩ := hΩ.closure_nonempty
    exact (norm_nonneg _).trans (hC ⟨0, hn⟩ x₀ hx₀)
  have hφ_par : ∀ i : Fin n, ∀ x ∈ Ω, ∀ y ∈ Ω,
      φ i y ≤ φ i x + ⟪∇ (φ i) x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := fun i x hx y hy ↦ by
    have hgrad_diff : ∀ z ∈ Ω, DifferentiableAt ℝ (∇ (φ i)) z := fun z hz ↦ by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (φ i)) z :=
        (((hφ i).mono subset_closure) z hz).contDiffAt (hΩ.isOpen.mem_nhds hz)
          |>.fderiv_right (m := 1) (by norm_num)
      exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.differentiableAt.comp z
        (hf1.differentiableAt one_ne_zero)
    have hgrad_norm : ∀ z ∈ Ω, ‖fderiv ℝ (∇ (φ i)) z‖ ≤ C := fun z hz ↦ by
      have hf1 : ContDiffAt ℝ 1 (fderiv ℝ (φ i)) z :=
        (((hφ i).mono subset_closure) z hz).contDiffAt (hΩ.isOpen.mem_nhds hz)
          |>.fderiv_right (m := 1) (by norm_num)
      have hfd : fderiv ℝ (∇ (φ i)) z =
          (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (φ i)) z) :=
        ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp z
          (hf1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
      have hnorm_fd : ‖fderiv ℝ (∇ (φ i)) z‖ = ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ :=
        ContinuousLinearMap.opNorm_ext _ _ fun v ↦ by
          rw [hfd, ContinuousLinearMap.comp_apply]
          simp
      have h2_le : ‖fderiv ℝ (fderiv ℝ (φ i)) z‖ ≤ ‖iteratedFDeriv ℝ 2 (φ i) z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            fun w ↦ ?_
        have hvw : ((fderiv ℝ (fderiv ℝ (φ i)) z) v) w = iteratedFDeriv ℝ 2 (φ i) z ![v, w] := by
          simp [iteratedFDeriv_two_apply]
        rw [hvw]
        simpa [Fin.prod_univ_two, mul_assoc] using (iteratedFDeriv ℝ 2 (φ i) z).le_opNorm ![v, w]
      have h2_eq := iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
        ((hφ i z (subset_closure hz)).contDiffAt (isPaperDomain_mem_nhds_closure_aux hΩ hz))
        (subset_closure hz)
      rw [hnorm_fd]
      exact h2_le.trans (by rw [← h2_eq]; exact hC i z (subset_closure hz))
    have hgrad_lip : LipschitzOnWith C.toNNReal (∇ (φ i)) Ω :=
      LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
        rw [Real.coe_toNNReal C hC_nn, dist_eq_norm, dist_eq_norm]
        exact hΩ.convex.norm_image_sub_le_of_norm_fderiv_le hgrad_diff hgrad_norm hz₂ hz₁
    have hdiff_φ : ∀ z ∈ Ω, DifferentiableAt ℝ (φ i) z := fun z hz ↦
      (((hφ i).mono subset_closure).differentiableOn (by norm_num) z hz).differentiableAt
        (hΩ.isOpen.mem_nhds hz)
    have hsc := TauCeti.isSemiConcaveOn_of_lipschitzOnWith_gradient hΩ.convex hdiff_φ hgrad_lip
    rw [Real.coe_toNNReal C hC_nn] at hsc
    obtain ⟨p, hp⟩ := hsc x hx
    rw [TauCeti.eq_gradient_of_paraboloid (hdiff_φ x hx)
      (eventually_of_mem (hΩ.isOpen.mem_nhds hx) hp)] at hp
    exact hp y hy
  have hconc_tan : ∀ a b : EuclideanSpace ℝ (Fin n),
      logSumExpMin ε n b ≤ logSumExpMin ε n a + ⟪∇ (logSumExpMin ε n) a, b - a⟫_ℝ := fun a b ↦ by
    have hsub := (neg_convexOn_iff.2 (concaveOn_logSumExpMin hε hn)).inner_gradient_sub_le
      (differentiable_logSumExpMin ε hn a).neg b
    have hgrad_neg : ∇ (-logSumExpMin ε n) a = -∇ (logSumExpMin ε n) a :=
      HasGradientAt.gradient (by
        rw [hasGradientAt_iff_hasFDerivAt, map_neg]
        exact (differentiable_logSumExpMin ε hn a).hasGradientAt.hasFDerivAt.neg)
    rw [hgrad_neg, inner_neg_left, Pi.neg_apply, Pi.neg_apply] at hsub
    linarith
  intro x hx
  refine ⟨∇ (fun y ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i y)) x, fun y hy ↦ ?_⟩
  set ax := WithLp.toLp 2 fun k ↦ φ k x
  set ay := WithLp.toLp 2 fun k ↦ φ k y
  set w : Fin n → ℝ := fun i ↦ (∇ (logSumExpMin ε n) ax).ofLp i
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i ↦ by
    dsimp only [w]
    rw [gradient_logSumExpMin_ofLp hε.ne' hn ax i]
    exact div_nonneg (Real.exp_pos _).le (logSumExpMin_denom_pos ε hn ax).le
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    dsimp only [w]
    simp_rw [gradient_logSumExpMin_ofLp hε.ne' hn ax]
    rw [← Finset.sum_div, div_self (logSumExpMin_denom_pos ε hn ax).ne']
  have hinner :
      ⟪∇ (logSumExpMin ε n) ax, ay - ax⟫_ℝ = ∑ i : Fin n, w i * (φ i y - φ i x) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ax, ay, w]
    ring
  have hsum_le :
      ∑ i : Fin n, w i * (φ i y - φ i x) ≤
        ∑ i : Fin n, w i * (⟪∇ (φ i) x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (by linarith [hφ_par i x hx y hy]) (hw_nn i)
  have hrhs :
      ∑ i : Fin n, w i * (⟪∇ (φ i) x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2) =
        ⟪∇ (fun z ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i z)) x, y - x⟫_ℝ +
          (C / 2) * ‖y - x‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hw_sum, one_mul, gradient_logSumExpMinEnvelope hΩ hn hφ hε.ne' hx, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [gradient_logSumExpMin_ofLp hε.ne' hn ax i, real_inner_smul_left]
  change logSumExpMin ε n ay ≤ _
  linarith [hconc_tan ax ay]

/-- Preservation of unit-quadratic `(C / 2)`-semiconcavity under the Log-Sum-Exp envelope
on `Ω`. -/
theorem isSemiConcaveUnitOn_logSumExpMinEnvelope {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsPaperDomain Ω) (hn : 1 ≤ n) {φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ i, ContDiffOn ℝ 2 (φ i) (closure Ω)) {C : ℝ}
    (hC : ∀ i, ∀ x ∈ closure Ω, ‖iteratedFDerivWithin ℝ 2 (φ i) (closure Ω) x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    IsSemiConcaveUnitOn (C / 2) Ω
      (fun x ↦ logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i x)) := by
  rw [isSemiConcaveUnitOn_iff_isSemiConcaveOn hΩ.isOpen hΩ.convex, show 2 * (C / 2) = C by ring]
  exact isSemiConcaveOn_logSumExpMinEnvelope hΩ hn hφ hC hε

/-- Uniform approximation error bound on `closure Ω` for the Log-Sum-Exp envelope. -/
theorem abs_logSumExpMinEnvelope_sub_minEnvelope_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hn : 1 ≤ n)
    (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ x ∈ closure Ω,
      |logSumExpMin ε n (WithLp.toLp 2 fun i ↦ φ i x) - minEnvelope φ x| ≤ ε * Real.log n := by
  intro x _
  set a := WithLp.toLp 2 fun i ↦ φ i x
  have h1 : exactMin n a ≤ logSumExpMin ε n a := exactMin_le_logSumExpMin hε hn a
  have h2 : logSumExpMin ε n a ≤ exactMin n a + ε * Real.log n :=
    logSumExpMin_le_exactMin_add hε hn a
  rw [minEnvelope_def, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

end ExamplesAndLogSumExp

end Papers.arxiv_2602_07770
