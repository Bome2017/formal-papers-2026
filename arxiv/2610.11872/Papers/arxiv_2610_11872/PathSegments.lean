module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.DiscreteKernel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2610_11872.Model
public import Papers.arxiv_2610_11872.SibuyaSteps

import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Random Monotone Path Space and Minimal Segment Decomposition

This module constructs the infinite-product measure on random monotone paths with i.i.d. step
distribution $\pi : \mathbb{N}^+ \to \mathbb{R}$, establishes the renewal visit identity and
overlap sum $W(\pi) = \sum_{x \ge 0} u(x)^2$, defines abstract finite monotone paths and bonds on
$\mathbb{N}$, and evaluates the minimal common-site segment-pair weight integral under the
two-path product measure.

## Main declarations

- `Papers.arxiv_2610_11872.stepPMF`, `Papers.arxiv_2610_11872.pathSpaceMeasure`,
  `Papers.arxiv_2610_11872.twoPathMeasure`: step PMF on $\mathbb{N}^+$, i.i.d. path space
  measure, and two-path product measure.
- `Papers.arxiv_2610_11872.infPathPos`, `Papers.arxiv_2610_11872.visitsSite`,
  `Papers.arxiv_2610_11872.pathSpaceMeasure_visitsSite`,
  `Papers.arxiv_2610_11872.overlapSum`: path positions, visit event, renewal identity, and
  overlap sum $W(\pi)$.
- `Papers.arxiv_2610_11872.NatBond`, `Papers.arxiv_2610_11872.natPathPos`,
  `Papers.arxiv_2610_11872.natPathBond`, `Papers.arxiv_2610_11872.isOpenAbstractPath`,
  `Papers.arxiv_2610_11872.percolatesFromZero`: abstract monotone paths and percolation from $0$.
- `Papers.arxiv_2610_11872.pathSpaceCyl`, `Papers.arxiv_2610_11872.segPairWeight`,
  `Papers.arxiv_2610_11872.lintegral_segPairWeight_twoPathMeasure`,
  `Papers.arxiv_2610_11872.natSites_natBonds_prod_le_lintegral_segPairWeight`: minimal-segment
  pair weight evaluation and cylinder-pair upper bound.

## Source correspondence

In `lr_upper_bound_arxiv.tex`:

- `\label{eq:W}`: `overlapSum`.
- `\label{sec:proof}` (Steps 1--7): `pathSpaceMeasure_visitsSite`,
  `lintegral_segPairWeight_twoPathMeasure`, `natSites_natBonds_prod_le_lintegral_segPairWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_11872

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Discrete measurable space structure on $\mathbb{N}^+$. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- `ℕ+` is a discrete measurable space under `instMeasurableSpacePNat`. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ ↦ trivial⟩

section RandomPaths

/-- Probability mass function on $\mathbb{N}^+$ associated with a nonnegative step distribution
$\pi : \mathbb{N}^+ \to \mathbb{R}$ summing to $1$. -/
@[expose] noncomputable def stepPMF (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) : PMF ℕ+ :=
  ⟨fun r ↦ ENNReal.ofReal (π r), by
    have h : ∑' r : ℕ+, ENNReal.ofReal (π r) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hπ_nn hπ_sum.summable, hπ_sum.tsum_eq, ENNReal.ofReal_one]
    exact h ▸ CompleteLattice.summable.hasSum⟩

/-- Definitional expansion of `stepPMF`. -/
theorem stepPMF_def (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1) :
    stepPMF π hπ_nn hπ_sum = ⟨fun r ↦ ENNReal.ofReal (π r), by
      have h : ∑' r : ℕ+, ENNReal.ofReal (π r) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hπ_nn hπ_sum.summable, hπ_sum.tsum_eq,
          ENNReal.ofReal_one]
      exact h ▸ CompleteLattice.summable.hasSum⟩ := rfl

/-- Pointwise evaluation of `stepPMF`. -/
@[simp, grind =]
theorem stepPMF_apply (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1) (r : ℕ+) :
    stepPMF π hπ_nn hπ_sum r = ENNReal.ofReal (π r) := rfl

/-- Singleton measure of `stepPMF.toMeasure`. -/
@[simp, grind =]
theorem stepPMF_toMeasure_singleton (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (r : ℕ+) :
    (stepPMF π hπ_nn hπ_sum).toMeasure {r} = ENNReal.ofReal (π r) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r), stepPMF_apply]

/-- Infinite-product measure on random monotone path step sequences `ℕ → ℕ+`. -/
@[expose] noncomputable def pathSpaceMeasure (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) : Measure (ℕ → ℕ+) :=
  Measure.infinitePi (fun _ : ℕ ↦ (stepPMF π hπ_nn hπ_sum).toMeasure)

/-- Definitional expansion of `pathSpaceMeasure`. -/
theorem pathSpaceMeasure_def (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1) :
    pathSpaceMeasure π hπ_nn hπ_sum =
      Measure.infinitePi (fun _ : ℕ ↦ (stepPMF π hπ_nn hπ_sum).toMeasure) := rfl

/-- `pathSpaceMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePathSpaceMeasure (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) : IsProbabilityMeasure (pathSpaceMeasure π hπ_nn hπ_sum) := by
  rw [pathSpaceMeasure_def]; infer_instance

/-- Two-path product measure `(pathSpaceMeasure π).prod (pathSpaceMeasure π)`. -/
@[expose] noncomputable def twoPathMeasure (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) : Measure ((ℕ → ℕ+) × (ℕ → ℕ+)) :=
  (pathSpaceMeasure π hπ_nn hπ_sum).prod (pathSpaceMeasure π hπ_nn hπ_sum)

/-- Definitional expansion of `twoPathMeasure`. -/
theorem twoPathMeasure_def (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1) :
    twoPathMeasure π hπ_nn hπ_sum =
      (pathSpaceMeasure π hπ_nn hπ_sum).prod (pathSpaceMeasure π hπ_nn hπ_sum) := rfl

/-- `twoPathMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTwoPathMeasure (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) : IsProbabilityMeasure (twoPathMeasure π hπ_nn hπ_sum) := by
  rw [twoPathMeasure_def]; infer_instance

/-- Site $X_k = \sum_{i < k} \gamma(i)$ visited at step $k \in \mathbb{N}$ along $\gamma$. -/
@[expose] def infPathPos (γ : ℕ → ℕ+) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (γ i : ℕ)

/-- Definitional expansion of `infPathPos`. -/
theorem infPathPos_def (γ : ℕ → ℕ+) (k : ℕ) :
    infPathPos γ k = ∑ i ∈ Finset.range k, (γ i : ℕ) := rfl

/-- An infinite random monotone path starts at $X_0 = 0$. -/
@[simp, grind =]
theorem infPathPos_zero (γ : ℕ → ℕ+) : infPathPos γ 0 = 0 := by simp [infPathPos_def]

/-- Step recurrence $X_{k+1} = X_k + \gamma(k)$ for `infPathPos`. -/
@[simp, grind =]
theorem infPathPos_succ (γ : ℕ → ℕ+) (k : ℕ) :
    infPathPos γ (k + 1) = infPathPos γ k + (γ k : ℕ) := by
  simp [infPathPos_def, Finset.sum_range_succ]

/-- Additive shift decomposition $X_{L + t}(\gamma) = X_L(\gamma) + X_t(\gamma_{L + \cdot})$. -/
theorem infPathPos_add (γ : ℕ → ℕ+) (L t : ℕ) :
    infPathPos γ (L + t) = infPathPos γ L + infPathPos (fun i ↦ γ (L + i)) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [← add_assoc, infPathPos_succ, infPathPos_succ, ih, add_assoc]

/-- Positions along an infinite monotone path are strictly increasing. -/
theorem infPathPos_strictMono (γ : ℕ → ℕ+) : StrictMono (infPathPos γ) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [infPathPos_succ]; exact Nat.lt_add_of_pos_right (γ k).pos

/-- Every step $k$ satisfies $k \le X_k$. -/
theorem infPathPos_ge (γ : ℕ → ℕ+) (k : ℕ) : k ≤ infPathPos γ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [infPathPos_succ]; have hk : 1 ≤ (γ k : ℕ) := (γ k).pos; omega

/-- Measurability of the $k$-th site position $\gamma \mapsto X_k(\gamma)$. -/
theorem measurable_infPathPos (k : ℕ) : Measurable (fun γ : ℕ → ℕ+ ↦ infPathPos γ k) :=
  Finset.measurable_sum (Finset.range k) fun i _ ↦
    (Measurable.of_discrete (f := (PNat.val : ℕ+ → ℕ))).comp (measurable_pi_apply i)

/-- Predicate that an infinite monotone path $\gamma$ visits site $x \in \mathbb{N}$. -/
@[expose] def visitsSite (γ : ℕ → ℕ+) (x : ℕ) : Prop := ∃ k : ℕ, infPathPos γ k = x

/-- Definitional expansion of `visitsSite`. -/
theorem visitsSite_def (γ : ℕ → ℕ+) (x : ℕ) :
    visitsSite γ x ↔ ∃ k : ℕ, infPathPos γ k = x := Iff.rfl

/-- Every infinite monotone path visits site $0$. -/
@[simp]
theorem visitsSite_zero (γ : ℕ → ℕ+) : visitsSite γ 0 := ⟨0, infPathPos_zero γ⟩

/-- Bounded-step characterization of `visitsSite`. -/
theorem visitsSite_iff_exists_le (γ : ℕ → ℕ+) (x : ℕ) :
    visitsSite γ x ↔ ∃ k ≤ x, infPathPos γ k = x :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (infPathPos_ge γ k).trans_eq hk, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩

/-- For every site $x \in \mathbb{N}$, `{γ | visitsSite γ x}` is measurable. -/
theorem measurableSet_visitsSite (x : ℕ) : MeasurableSet {γ : ℕ → ℕ+ | visitsSite γ x} := by
  rw [show {γ : ℕ → ℕ+ | visitsSite γ x} = ⋃ k : ℕ, {γ | infPathPos γ k = x} by
    ext γ; simp [visitsSite_def]]
  exact .iUnion fun k ↦ (measurableSet_singleton x).preimage (measurable_infPathPos k)

private lemma map_pnatVal_stepPMF (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1) :
    ((stepPMF π hπ_nn hπ_sum).toMeasure).map PNat.val =
      discreteRenewalMeasure (stepExtend π) := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton n),
    discreteRenewalMeasure_singleton]
  cases n with
  | zero =>
    rw [show (PNat.val : ℕ+ → ℕ) ⁻¹' {0} = ∅ by ext r; simp [r.pos.ne'],
      measure_empty, stepExtend_zero, ENNReal.ofReal_zero]
  | succ m =>
    let r₀ : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    rw [show (PNat.val : ℕ+ → ℕ) ⁻¹' {m + 1} = {r₀} by
      ext r; exact ⟨fun h ↦ PNat.eq h, fun h ↦ congrArg PNat.val h⟩,
      stepPMF_toMeasure_singleton, stepExtend_succ]

private lemma hasLaw_infPathPos (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (k : ℕ) :
    HasLaw (fun γ ↦ infPathPos γ k)
      ((discreteRenewalMeasure (stepExtend π)).convolutionPower k)
      (pathSpaceMeasure π hπ_nn hπ_sum) := by
  have hind : iIndepFun (fun i (γ : ℕ → ℕ+) ↦ (γ i : ℕ)) (pathSpaceMeasure π hπ_nn hπ_sum) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ (stepPMF π hπ_nn hπ_sum).toMeasure)).comp
      (fun _ ↦ (PNat.val : ℕ+ → ℕ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw : ∀ i : ℕ, HasLaw (fun γ : ℕ → ℕ+ ↦ (γ i : ℕ))
      (discreteRenewalMeasure (stepExtend π)) (pathSpaceMeasure π hπ_nn hπ_sum) := fun i ↦
    ⟨(Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable, by
      have hm : (fun γ : ℕ → ℕ+ ↦ (γ i : ℕ)) = PNat.val ∘ (fun γ ↦ γ i) := rfl
      rw [hm, ← Measure.map_map (Measurable.of_discrete (f := PNat.val)) (measurable_pi_apply i),
        pathSpaceMeasure_def, Measure.infinitePi_map_eval, map_pnatVal_stepPMF]⟩
  simpa only [Finset.card_range, Finset.sum_fn, infPathPos_def] using
    hind.hasLaw_finset_sum_convolutionPower hlaw (Finset.range k)

/-- Renewal identity: the probability that a random monotone path visits site $x$ equals
`renewalSeq π x`. -/
theorem pathSpaceMeasure_visitsSite (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (x : ℕ) :
    (pathSpaceMeasure π hπ_nn hπ_sum).real {γ | visitsSite γ x} = renewalSeq π x := by
  have hset : {γ : ℕ → ℕ+ | visitsSite γ x} =
      ⋃ k ∈ Finset.range (x + 1), {γ : ℕ → ℕ+ | infPathPos γ k = x} := by
    ext γ; simp [visitsSite_iff_exists_le]
  have hdisj : Set.PairwiseDisjoint (Finset.range (x + 1) : Set ℕ)
      (fun k ↦ {γ : ℕ → ℕ+ | infPathPos γ k = x}) := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun γ hi hj ↦ hij ((infPathPos_strictMono γ).injective (hi.trans hj.symm))
  rw [hset, measureReal_biUnion_finset hdisj fun k _ ↦
      (measurableSet_singleton x).preimage (measurable_infPathPos k),
    renewalSeq_eq_sum_discreteRenewalConv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hreal_eq : (pathSpaceMeasure π hπ_nn hπ_sum).real {γ | infPathPos γ k = x} =
      ((discreteRenewalMeasure (stepExtend π)).convolutionPower k).real {x} := by
    rw [show {γ : ℕ → ℕ+ | infPathPos γ k = x} = (fun γ ↦ infPathPos γ k) ⁻¹' {x} from rfl,
      ← (hasLaw_infPathPos π hπ_nn hπ_sum k).map_eq, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_infPathPos k) (measurableSet_singleton x)]
  exact hreal_eq.trans (convolutionPower_discreteRenewalMeasure_real_singleton (stepExtend_zero π)
    (fun n ↦ by cases n with | zero => exact le_rfl | succ m => exact hπ_nn _) k x)

/-- Extended-real probability that a random monotone path visits site $x$. -/
theorem pathSpaceMeasure_visitsSite_ennreal (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (x : ℕ) :
    pathSpaceMeasure π hπ_nn hπ_sum {γ | visitsSite γ x} = ENNReal.ofReal (renewalSeq π x) := by
  rw [← pathSpaceMeasure_visitsSite π hπ_nn hπ_sum x, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Extended-real probability under `twoPathMeasure` that two independent random monotone paths
both visit site $x \in \mathbb{N}$. -/
theorem twoPathMeasure_bothVisit (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (x : ℕ) :
    twoPathMeasure π hπ_nn hπ_sum {p | visitsSite p.1 x ∧ visitsSite p.2 x} =
      ENNReal.ofReal (renewalSeq π x ^ 2) := by
  rw [twoPathMeasure_def, show {p : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite p.1 x ∧ visitsSite p.2 x} =
      {γ | visitsSite γ x} ×ˢ {γ' | visitsSite γ' x} from rfl,
    Measure.prod_prod, pathSpaceMeasure_visitsSite_ennreal,
    ← ENNReal.ofReal_mul (renewalSeq_nonneg hπ_nn x), ← sq]

/-- Overlap sum $W(\pi) = \sum_{x \ge 0} u(x)^2$ of a step distribution $\pi$. -/
@[expose] noncomputable def overlapSum (π : ℕ+ → ℝ) : ℝ := ∑' x : ℕ, renewalSeq π x ^ 2

/-- Definitional expansion of `overlapSum`. -/
theorem overlapSum_def (π : ℕ+ → ℝ) : overlapSum π = ∑' x : ℕ, renewalSeq π x ^ 2 := rfl

/-- Nonnegativity of `overlapSum π`. -/
theorem overlapSum_nonneg (π : ℕ+ → ℝ) : 0 ≤ overlapSum π := tsum_nonneg fun _ ↦ sq_nonneg _

/-- Since $0$ is always a common site ($u(0) = 1$), $1 \le W(\pi)$ whenever summable. -/
theorem one_le_overlapSum {π : ℕ+ → ℝ} (hW : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2)) :
    1 ≤ overlapSum π := by
  rw [overlapSum_def, ← show renewalSeq π 0 ^ 2 = 1 by simp]
  exact hW.le_tsum 0 (fun _ _ ↦ sq_nonneg _)

/-- Splitting $W(\pi) = 1 + \sum_{x \ge 0} u(x + 1)^2$ when the overlap series is summable. -/
theorem overlapSum_eq_one_add {π : ℕ+ → ℝ} (hW : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2)) :
    overlapSum π = 1 + ∑' x : ℕ, renewalSeq π (x + 1) ^ 2 := by
  rw [overlapSum_def, hW.tsum_eq_zero_add]; simp

end RandomPaths

section AbstractPathsAndBonds

/-- Site $x_j = \sum_{i < j} r_i$ visited at step $j$ along a finite monotone path from $0$. -/
@[expose] def natPathPos {n : ℕ} (r : Fin n → ℕ+) (j : Fin (n + 1)) : ℕ :=
  ∑ i : Fin j.1, (r (Fin.castLE (Nat.le_of_lt_succ j.2) i) : ℕ)

/-- Definitional expansion of `natPathPos`. -/
theorem natPathPos_def {n : ℕ} (r : Fin n → ℕ+) (j : Fin (n + 1)) :
    natPathPos r j = ∑ i : Fin j.1, (r (Fin.castLE (Nat.le_of_lt_succ j.2) i) : ℕ) := rfl

/-- A finite monotone path from $0$ starts at $0$ at step $0$. -/
@[simp, grind =]
theorem natPathPos_zero {n : ℕ} (r : Fin n → ℕ+) : natPathPos r 0 = 0 := by
  change ∑ i : Fin 0, _ = 0; simp

/-- Step recurrence $x_{k+1} = x_k + r_k$ for `natPathPos`. -/
theorem natPathPos_succ {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    natPathPos r k.succ = natPathPos r k.castSucc + (r k : ℕ) := by
  change ∑ i : Fin (k.1 + 1), (r (Fin.castLE (Nat.le_of_lt_succ k.succ.2) i) : ℕ) =
    (∑ i : Fin k.1, (r (Fin.castLE (Nat.le_of_lt_succ k.castSucc.2) i) : ℕ)) + (r k : ℕ)
  rw [Fin.sum_univ_castSucc]; simp [Fin.castLE]

/-- Endpoint of a finite monotone path of length $n$ starting at $0$. -/
theorem natPathPos_last {n : ℕ} (r : Fin n → ℕ+) :
    natPathPos r (Fin.last n) = ∑ i : Fin n, (r i : ℕ) := by rw [natPathPos_def]; congr 1

/-- Each step of `natPathPos` strictly increases position. -/
theorem natPathPos_castSucc_lt_succ {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    natPathPos r k.castSucc < natPathPos r k.succ := by
  rw [natPathPos_succ]; exact Nat.lt_add_of_pos_right (r k).pos

/-- Positions along `natPathPos r` are strictly increasing. -/
theorem natPathPos_strictMono {n : ℕ} (r : Fin n → ℕ+) : StrictMono (natPathPos r) :=
  Fin.strictMono_iff_lt_succ.mpr (natPathPos_castSucc_lt_succ r)

/-- Prefix restriction of `natPathPos` agrees on positions $\le m$. -/
theorem natPathPos_castLE {m n : ℕ} (hmn : m ≤ n) (r : Fin n → ℕ+) (j : Fin (m + 1)) :
    natPathPos (fun i : Fin m ↦ r (Fin.castLE hmn i)) j =
      natPathPos r (Fin.castLE (Nat.succ_le_succ hmn) j) := by
  rw [natPathPos_def, natPathPos_def]; congr 1

/-- Integer coercion of `natPathPos r j` agrees with `pathPos 0 r j`. -/
@[simp, grind =]
theorem natPathPos_coe_int {n : ℕ} (r : Fin n → ℕ+) (j : Fin (n + 1)) :
    (natPathPos r j : ℤ) = pathPos 0 r j := by
  rw [natPathPos_def, pathPos_def, zero_add]; push_cast; rfl

/-- Canonical unordered bond $\{a, b\}$ on $\mathbb{N}$ represented by $a < b$. -/
abbrev NatBond := {p : ℕ × ℕ // p.1 < p.2}

/-- Positive step length $b - a$ of a bond $e = (a, b)$ on $\mathbb{N}$. -/
@[expose] def natBondLen (e : NatBond) : ℕ+ := ⟨e.1.2 - e.1.1, Nat.sub_pos_of_lt e.2⟩

/-- Definitional expansion of `natBondLen`. -/
theorem natBondLen_def (e : NatBond) :
    natBondLen e = ⟨e.1.2 - e.1.1, Nat.sub_pos_of_lt e.2⟩ := rfl

/-- Natural-number coercion of `natBondLen e`. -/
@[simp, grind =]
theorem natBondLen_coe (e : NatBond) : (natBondLen e : ℕ) = e.1.2 - e.1.1 := rfl

/-- Canonical bond on $\mathbb{N}$ traversed at step $k \in \mathrm{Fin}\,n$ along $r$. -/
@[expose] def natPathBond {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) : NatBond :=
  ⟨(natPathPos r k.castSucc, natPathPos r k.succ), natPathPos_castSucc_lt_succ r k⟩

/-- Definitional expansion of `natPathBond`. -/
theorem natPathBond_def {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    natPathBond r k =
      ⟨(natPathPos r k.castSucc, natPathPos r k.succ), natPathPos_castSucc_lt_succ r k⟩ := rfl

/-- Length of `natPathBond r k` equals `r k`. -/
@[simp, grind =]
theorem natBondLen_natPathBond {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    natBondLen (natPathBond r k) = r k := by
  apply PNat.eq; rw [natBondLen_coe, natPathBond_def]
  change natPathPos r k.succ - natPathPos r k.castSucc = (r k : ℕ); rw [natPathPos_succ]; omega

/-- Distinct steps of a finite monotone path traverse distinct `NatBond`s. -/
theorem injective_natPathBond {n : ℕ} (r : Fin n → ℕ+) :
    Function.Injective (natPathBond r) := fun j k hjk ↦ by
  have hfst : natPathPos r j.castSucc = natPathPos r k.castSucc := by
    simpa [natPathBond_def] using congrArg (fun e : NatBond ↦ e.1.1) hjk
  exact Fin.ext (by simpa using congrArg Fin.val ((natPathPos_strictMono r).injective hfst))

/-- Finset of sites visited by a finite monotone path $r : \mathrm{Fin}\,n \to \mathbb{N}^+$. -/
@[expose] def natSites {n : ℕ} (r : Fin n → ℕ+) : Finset ℕ := Finset.univ.image (natPathPos r)

/-- Definitional expansion of `natSites`. -/
theorem natSites_def {n : ℕ} (r : Fin n → ℕ+) :
    natSites r = Finset.univ.image (natPathPos r) := rfl

/-- Cardinality of `natSites r` is $n + 1$. -/
@[simp]
theorem card_natSites {n : ℕ} (r : Fin n → ℕ+) : (natSites r).card = n + 1 := by
  rw [natSites_def, Finset.card_image_of_injective _ (natPathPos_strictMono r).injective,
    Finset.card_fin]

/-- Finset of bonds traversed by a finite monotone path $r : \mathrm{Fin}\,n \to \mathbb{N}^+$. -/
@[expose] def natBonds {n : ℕ} (r : Fin n → ℕ+) : Finset NatBond :=
  Finset.univ.image (natPathBond r)

/-- Definitional expansion of `natBonds`. -/
theorem natBonds_def {n : ℕ} (r : Fin n → ℕ+) :
    natBonds r = Finset.univ.image (natPathBond r) := rfl

/-- Predicate that an infinite monotone path $\gamma$ makes a single step from $a$ to $b$. -/
@[expose] def isStepBond (γ : ℕ → ℕ+) (a b : ℕ) : Prop :=
  ∃ k : ℕ, infPathPos γ k = a ∧ infPathPos γ (k + 1) = b

/-- Definitional expansion of `isStepBond`. -/
theorem isStepBond_def (γ : ℕ → ℕ+) (a b : ℕ) :
    isStepBond γ a b ↔ ∃ k : ℕ, infPathPos γ k = a ∧ infPathPos γ (k + 1) = b := Iff.rfl

/-- Predicate that finite monotone path $r : \mathrm{Fin}\,n \to \mathbb{N}^+$ is open with
respect to node indicators $G$ and link indicators $L$. -/
@[expose] def isOpenAbstractPath {Ω : Type*} (G : ℕ → Ω → Bool) (L : NatBond → Ω → Bool)
    {n : ℕ} (r : Fin n → ℕ+) (ω : Ω) : Prop :=
  (∀ j : Fin (n + 1), G (natPathPos r j) ω = true) ∧
    (∀ k : Fin n, L (natPathBond r k) ω = true)

/-- Definitional expansion of `isOpenAbstractPath`. -/
theorem isOpenAbstractPath_def {Ω : Type*} (G : ℕ → Ω → Bool) (L : NatBond → Ω → Bool)
    {n : ℕ} (r : Fin n → ℕ+) (ω : Ω) :
    isOpenAbstractPath G L r ω ↔
      (∀ j : Fin (n + 1), G (natPathPos r j) ω = true) ∧
        (∀ k : Fin n, L (natPathBond r k) ω = true) := Iff.rfl

/-- Prefix restriction of an open abstract path is an open abstract path. -/
theorem isOpenAbstractPath_castLE {Ω : Type*} {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    {m n : ℕ} (hmn : m ≤ n) {r : Fin n → ℕ+} {ω : Ω} (hr : isOpenAbstractPath G L r ω) :
    isOpenAbstractPath G L (fun i : Fin m ↦ r (Fin.castLE hmn i)) ω := by
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · rw [natPathPos_castLE hmn r j]; exact hr.1 (Fin.castLE (Nat.succ_le_succ hmn) j)
  · have hbond : natPathBond (fun i : Fin m ↦ r (Fin.castLE hmn i)) k =
        natPathBond r (Fin.castLE hmn k) := by
      apply Subtype.ext; ext
      · change natPathPos (fun i : Fin m ↦ r (Fin.castLE hmn i)) k.castSucc =
          natPathPos r (Fin.castLE hmn k).castSucc
        rw [natPathPos_castLE hmn r k.castSucc]; rfl
      · change natPathPos (fun i : Fin m ↦ r (Fin.castLE hmn i)) k.succ =
          natPathPos r (Fin.castLE hmn k).succ
        rw [natPathPos_castLE hmn r k.succ]; rfl
    rw [hbond]; exact hr.2 (Fin.castLE hmn k)

/-- Measurability of `{ω | isOpenAbstractPath G L r ω}`. -/
theorem measurableSet_isOpenAbstractPath {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hG : ∀ i, Measurable (G i)) (hL : ∀ e, Measurable (L e))
    {n : ℕ} (r : Fin n → ℕ+) :
    MeasurableSet {ω | isOpenAbstractPath G L r ω} := by
  rw [show {ω | isOpenAbstractPath G L r ω} =
      (⋂ j : Fin (n + 1), {ω | G (natPathPos r j) ω = true}) ∩
        (⋂ k : Fin n, {ω | L (natPathBond r k) ω = true}) by
    ext ω; simp [isOpenAbstractPath_def]]
  exact (MeasurableSet.iInter fun j ↦ (measurableSet_singleton true).preimage (hG _)).inter
    (MeasurableSet.iInter fun k ↦ (measurableSet_singleton true).preimage (hL _))

/-- Percolation event from $0$ for the abstract node-and-link model $(G, L)$. -/
@[expose] def percolatesFromZero {Ω : Type*} (G : ℕ → Ω → Bool) (L : NatBond → Ω → Bool)
    (ω : Ω) : Prop :=
  ∀ n : ℕ, ∃ r : Fin n → ℕ+, isOpenAbstractPath G L r ω

/-- Definitional expansion of `percolatesFromZero`. -/
theorem percolatesFromZero_def {Ω : Type*} (G : ℕ → Ω → Bool) (L : NatBond → Ω → Bool) (ω : Ω) :
    percolatesFromZero G L ω ↔ ∀ n : ℕ, ∃ r : Fin n → ℕ+, isOpenAbstractPath G L r ω := Iff.rfl

/-- Measurability of `{ω | percolatesFromZero G L ω}`. -/
theorem measurableSet_percolatesFromZero {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → Ω → Bool} {L : NatBond → Ω → Bool}
    (hG : ∀ i, Measurable (G i)) (hL : ∀ e, Measurable (L e)) :
    MeasurableSet {ω | percolatesFromZero G L ω} := by
  rw [show {ω | percolatesFromZero G L ω} =
      ⋂ n : ℕ, ⋃ r : Fin n → ℕ+, {ω | isOpenAbstractPath G L r ω} by
    ext ω; simp [percolatesFromZero_def]]
  exact .iInter fun n ↦ .iUnion fun r ↦ measurableSet_isOpenAbstractPath hG hL r

/-- Cylinder event on `ℕ → ℕ+` fixing the first $n$ steps to
$r : \mathrm{Fin}\,n \to \mathbb{N}^+$. -/
@[expose] def pathSpaceCyl {n : ℕ} (r : Fin n → ℕ+) : Set (ℕ → ℕ+) :=
  {γ | ∀ k : Fin n, γ k.1 = r k}

/-- Definitional expansion of `pathSpaceCyl`. -/
theorem pathSpaceCyl_def {n : ℕ} (r : Fin n → ℕ+) :
    pathSpaceCyl r = {γ : ℕ → ℕ+ | ∀ k : Fin n, γ k.1 = r k} := rfl

/-- Cylinder events on `ℕ → ℕ+` are measurable. -/
theorem measurableSet_pathSpaceCyl {n : ℕ} (r : Fin n → ℕ+) : MeasurableSet (pathSpaceCyl r) := by
  rw [show pathSpaceCyl r = ⋂ k : Fin n, {γ : ℕ → ℕ+ | γ k.1 = r k} by
    ext γ; simp [pathSpaceCyl_def]]
  exact .iInter fun k ↦ (measurableSet_singleton _).preimage (measurable_pi_apply k.1)

/-- Cylinder pairs `pathSpaceCyl p.1 ×ˢ pathSpaceCyl p.2` cover the entire two-path space. -/
theorem iUnion_pathSpaceCyl_prod_eq_univ (n : ℕ) :
    (⋃ p : (Fin n → ℕ+) × (Fin n → ℕ+), pathSpaceCyl p.1 ×ˢ pathSpaceCyl p.2) = Set.univ := by
  ext q'
  simp only [Set.mem_iUnion, Set.mem_prod, pathSpaceCyl_def, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact ⟨(fun k ↦ q'.1 k.1, fun k ↦ q'.2 k.1), ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- Cylinder pairs indexed by distinct `(r₁, r₂)` are pairwise disjoint. -/
theorem disjoint_pathSpaceCyl_prod {n : ℕ} :
    Pairwise fun p₁ p₂ : (Fin n → ℕ+) × (Fin n → ℕ+) ↦
      Disjoint (pathSpaceCyl p₁.1 ×ˢ pathSpaceCyl p₁.2) (pathSpaceCyl p₂.1 ×ˢ pathSpaceCyl p₂.2) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h11, h12⟩ ⟨h21, h22⟩ ↦ hne <|
    Prod.ext (funext fun k ↦ (h11 k).symm.trans (h21 k))
      (funext fun k ↦ (h12 k).symm.trans (h22 k))

/-- Product of `tsum` over `Fin n → α` in `ℝ≥0∞`. -/
theorem tsum_fin_prod_ennreal {α : Type*} (f : α → ℝ≥0∞) :
    ∀ n : ℕ, (∑' r : Fin n → α, ∏ k : Fin n, f (r k)) = (∑' a : α, f a) ^ n
  | 0 => by have : Unique (Fin 0 → α) := ⟨⟨finZeroElim⟩, fun g ↦ funext fun i ↦ i.elim0⟩; simp
  | n + 1 => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun g ↦ (g 0, fun i ↦ g i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun g ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl }
    rw [← e.symm.tsum_eq, _root_.tsum_prod']
    simp_rw [show ∀ a r', (∏ k : Fin (n + 1), f (e.symm (a, r') k)) = f a * ∏ k : Fin n, f (r' k)
      from fun a r' ↦ by simp [e, Fin.prod_univ_succ], ENNReal.tsum_mul_left,
      tsum_fin_prod_ennreal f n, ENNReal.tsum_mul_right, pow_succ']

end AbstractPathsAndBonds

section MinimalSegmentsAndPairWeight

private def listSum (u : List ℕ+) : ℕ := (u.map PNat.val).sum
@[simp] private lemma listSum_nil : listSum [] = 0 := rfl
@[simp] private lemma listSum_cons (a : ℕ+) (u : List ℕ+) :
    listSum (a :: u) = (a : ℕ) + listSum u := rfl
@[simp] private lemma listSum_append (u v : List ℕ+) :
    listSum (u ++ v) = listSum u + listSum v := by simp [listSum]

private lemma listSum_pos_of_ne_nil {u : List ℕ+} (hu : u ≠ []) : 0 < listSum u := by
  cases u with | nil => exact absurd rfl hu | cons a _ => exact Nat.add_pos_left a.pos _

private lemma listSum_take_lt {u : List ℕ+} {i : ℕ} (hi : i < u.length) :
    listSum (u.take i) < listSum u := by
  have hdrop : u.drop i ≠ [] := fun hd ↦ by
    have := congrArg List.length hd; simp only [List.length_drop, List.length_nil] at this; omega
  conv_rhs => rw [← List.take_append_drop i u, listSum_append]
  exact Nat.lt_add_of_pos_right (listSum_pos_of_ne_nil hdrop)

private def listProd (f : ℕ+ → ℝ) (u : List ℕ+) : ℝ := (u.map f).prod
@[simp] private lemma listProd_nil (f : ℕ+ → ℝ) : listProd f [] = 1 := rfl
@[simp] private lemma listProd_cons (f : ℕ+ → ℝ) (a : ℕ+) (u : List ℕ+) :
    listProd f (a :: u) = f a * listProd f u := rfl
@[simp] private lemma listProd_append (f : ℕ+ → ℝ) (u v : List ℕ+) :
    listProd f (u ++ v) = listProd f u * listProd f v := by simp [listProd]

private lemma listProd_nonneg {f : ℕ+ → ℝ} (hf : ∀ r, 0 ≤ f r) (u : List ℕ+) :
    0 ≤ listProd f u := by
  induction u with | nil => simp | cons a _ ih => simp [mul_nonneg (hf a) ih]

private def IsMinimalSegPair (u u' : List ℕ+) : Prop :=
  u ≠ [] ∧ u' ≠ [] ∧ listSum u = listSum u' ∧
    ∀ i j : ℕ, 0 < i → i < u.length → 0 < j → j < u'.length →
      listSum (u.take i) ≠ listSum (u'.take j)

private abbrev Seg := {p : List ℕ+ × List ℕ+ // IsMinimalSegPair p.1 p.2}

private def segConcatL (σ : List Seg) : List ℕ+ := (σ.map (·.1.1)).flatten
private def segConcatR (σ : List Seg) : List ℕ+ := (σ.map (·.1.2)).flatten
@[simp] private lemma segConcatL_nil : segConcatL [] = [] := rfl
@[simp] private lemma segConcatR_nil : segConcatR [] = [] := rfl
@[simp] private lemma segConcatL_cons (s : Seg) (τ : List Seg) :
    segConcatL (s :: τ) = s.1.1 ++ segConcatL τ := rfl
@[simp] private lemma segConcatR_cons (s : Seg) (τ : List Seg) :
    segConcatR (s :: τ) = s.1.2 ++ segConcatR τ := rfl

private lemma listSum_segConcatL_eq_R (σ : List Seg) :
    listSum (segConcatL σ) = listSum (segConcatR σ) := by
  induction σ with
  | nil => simp
  | cons s _ ih =>
    rw [segConcatL_cons, segConcatR_cons, listSum_append, listSum_append, s.2.2.2.1, ih]

private def shiftPath (L : ℕ) (γ : ℕ → ℕ+) : ℕ → ℕ+ := fun t ↦ γ (L + t)
@[simp] private lemma shiftPath_zero (γ : ℕ → ℕ+) : shiftPath 0 γ = γ := by ext i; simp [shiftPath]
private lemma shiftPath_add (L₁ L₂ : ℕ) (γ : ℕ → ℕ+) :
    shiftPath L₂ (shiftPath L₁ γ) = shiftPath (L₁ + L₂) γ := by ext i; simp [shiftPath, add_assoc]
private lemma measurable_shiftPath (L : ℕ) : Measurable (shiftPath L) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (L + t)

private def hasPrefix (γ : ℕ → ℕ+) (u : List ℕ+) : Prop := ∀ i : Fin u.length, γ i = u[i]
private lemma hasPrefix_nil (γ : ℕ → ℕ+) : hasPrefix γ [] := fun i ↦ i.elim0

private lemma hasPrefix_append (γ : ℕ → ℕ+) (u v : List ℕ+) :
    hasPrefix γ (u ++ v) ↔ hasPrefix γ u ∧ hasPrefix (shiftPath u.length γ) v := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hu, hv⟩ ⟨k, hk⟩ ↦ ?_⟩
  · simpa [List.getElem_append_left i.isLt] using h ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by simp)⟩
  · simpa [shiftPath, List.getElem_append_right (Nat.le_add_right u.length j.1)] using
      h ⟨u.length + j.1, by rw [List.length_append]; exact Nat.add_lt_add_left j.isLt _⟩
  · simp only [List.length_append] at hk
    by_cases hku : k < u.length
    · simpa [List.getElem_append_left hku] using hu ⟨k, hku⟩
    · have hle : u.length ≤ k := Nat.le_of_not_lt hku
      have h1 := hv ⟨k - u.length, by omega⟩
      simp only [shiftPath, Nat.add_sub_cancel' hle] at h1
      simpa [List.getElem_append_right hle] using h1

private lemma infPathPos_take_of_hasPrefix {γ : ℕ → ℕ+} {u : List ℕ+} (h : hasPrefix γ u)
    {k : ℕ} (hk : k ≤ u.length) : infPathPos γ k = listSum (u.take k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < u.length := hk
    have hk_eq : γ k = u[k] := h ⟨k, hk_lt⟩
    rw [infPathPos_succ, ih (Nat.le_of_lt hk_lt), List.take_succ_eq_append_getElem hk_lt,
      listSum_append, listSum_cons, listSum_nil, add_zero, hk_eq]

private lemma infPathPos_of_hasPrefix {γ : ℕ → ℕ+} {u : List ℕ+} (h : hasPrefix γ u) :
    infPathPos γ u.length = listSum u := by simpa using infPathPos_take_of_hasPrefix h le_rfl

private lemma measurableSet_hasPrefix (u : List ℕ+) :
    MeasurableSet {γ : ℕ → ℕ+ | hasPrefix γ u} := by
  rw [show {γ : ℕ → ℕ+ | hasPrefix γ u} = ⋂ i : Fin u.length, {γ | γ i.1 = u[i]} by
    ext γ; simp [hasPrefix]]
  exact .iInter fun i ↦ (measurableSet_singleton _).preimage (measurable_pi_apply i.1)

private def neverMeet (γ γ' : ℕ → ℕ+) : Prop :=
  ∀ x : ℕ, 0 < x → ¬(visitsSite γ x ∧ visitsSite γ' x)

private lemma measurableSet_neverMeet :
    MeasurableSet {p : (ℕ → ℕ+) × (ℕ → ℕ+) | neverMeet p.1 p.2} := by
  rw [show {p : (ℕ → ℕ+) × (ℕ → ℕ+) | neverMeet p.1 p.2} = ⋂ x : ℕ, ⋂ _ : 0 < x,
      ((Prod.fst ⁻¹' {γ | visitsSite γ x}) ∩ (Prod.snd ⁻¹' {γ' | visitsSite γ' x}))ᶜ by
    ext p; simp only [neverMeet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_inter_iff, Set.mem_preimage]]
  exact .iInter fun x ↦ .iInter fun _ ↦
    ((measurableSet_visitsSite x).preimage measurable_fst |>.inter
      ((measurableSet_visitsSite x).preimage measurable_snd)).compl

private def segEvent (σ : List Seg) : Set ((ℕ → ℕ+) × (ℕ → ℕ+)) :=
  {p | hasPrefix p.1 (segConcatL σ) ∧ hasPrefix p.2 (segConcatR σ) ∧
    neverMeet (shiftPath (segConcatL σ).length p.1) (shiftPath (segConcatR σ).length p.2)}

private lemma measurableSet_segEvent (σ : List Seg) : MeasurableSet (segEvent σ) := by
  rw [show segEvent σ = (Prod.fst ⁻¹' {γ | hasPrefix γ (segConcatL σ)}) ∩
      (Prod.snd ⁻¹' {γ' | hasPrefix γ' (segConcatR σ)}) ∩
      ((fun p : (ℕ → ℕ+) × (ℕ → ℕ+) ↦
        (shiftPath (segConcatL σ).length p.1, shiftPath (segConcatR σ).length p.2)) ⁻¹'
        {q | neverMeet q.1 q.2}) by ext p; simp [segEvent, and_assoc]]
  exact ((measurableSet_hasPrefix _).preimage measurable_fst |>.inter
    ((measurableSet_hasPrefix _).preimage measurable_snd)).inter
    (measurableSet_neverMeet.preimage (((measurable_shiftPath _).comp measurable_fst).prodMk
      ((measurable_shiftPath _).comp measurable_snd)))

private def segCumSite (σ : List Seg) (j : ℕ) : ℕ := listSum (segConcatL (σ.take j))
@[simp] private lemma segCumSite_zero (σ : List Seg) : segCumSite σ 0 = 0 := by simp [segCumSite]
@[simp] private lemma segCumSite_succ_cons (s : Seg) (τ : List Seg) (j : ℕ) :
    segCumSite (s :: τ) (j + 1) = listSum s.1.1 + segCumSite τ j := by simp [segCumSite]

private lemma segCumSite_strictMono (σ : List Seg) {i j : ℕ} (hij : i < j) (hj : j ≤ σ.length) :
    segCumSite σ i < segCumSite σ j := by
  induction σ generalizing i j with
  | nil => simp at hj; omega
  | cons s τ ih =>
    cases j with | zero => omega | succ j =>
    cases i with
    | zero =>
      rw [segCumSite_zero, segCumSite_succ_cons]
      exact Nat.add_pos_left (listSum_pos_of_ne_nil s.2.1) _
    | succ i =>
      rw [segCumSite_succ_cons, segCumSite_succ_cons]
      exact Nat.add_lt_add_left (ih (by omega) (Nat.le_of_succ_le_succ hj)) _

private lemma segCumSite_injective (σ : List Seg) :
    Set.InjOn (segCumSite σ) {j : ℕ | j ≤ σ.length} := fun i hi j hj hij ↦ by
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd hij (segCumSite_strictMono σ h hj).ne
  · rfl
  · exact absurd hij.symm (segCumSite_strictMono σ h hi).ne

private lemma infPathPos_segCumLen_of_mem {σ : List Seg} {p : (ℕ → ℕ+) × (ℕ → ℕ+)}
    (hp : p ∈ segEvent σ) {j : ℕ} :
    infPathPos p.1 (segConcatL (σ.take j)).length = segCumSite σ j ∧
      infPathPos p.2 (segConcatR (σ.take j)).length = segCumSite σ j := by
  have hL : segConcatL (σ.take j) ++ segConcatL (σ.drop j) = segConcatL σ := by
    simp only [segConcatL, ← List.flatten_append, ← List.map_append, List.take_append_drop]
  have hR : segConcatR (σ.take j) ++ segConcatR (σ.drop j) = segConcatR σ := by
    simp only [segConcatR, ← List.flatten_append, ← List.map_append, List.take_append_drop]
  exact ⟨infPathPos_of_hasPrefix ((hasPrefix_append p.1 _ _).mp (hL ▸ hp.1)).1, by
    rw [infPathPos_of_hasPrefix ((hasPrefix_append p.2 _ _).mp (hR ▸ hp.2.1)).1,
      ← listSum_segConcatL_eq_R, segCumSite]⟩

private lemma visitsSite_shift_iff {γ : ℕ → ℕ+} {u : List ℕ+} (hu : hasPrefix γ u) {x : ℕ}
    (hx : listSum u ≤ x) :
    visitsSite γ x ↔ visitsSite (shiftPath u.length γ) (x - listSum u) := by
  have hLu := infPathPos_of_hasPrefix hu
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have hle : u.length ≤ k := by
      by_contra hlt; have := infPathPos_strictMono γ (Nat.lt_of_not_le hlt); omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hadd := infPathPos_add γ u.length t; rw [hLu, hk] at hadd
    exact ⟨t, by change infPathPos (fun i ↦ γ (u.length + i)) t = _; omega⟩
  · change infPathPos (fun i ↦ γ (u.length + i)) t = x - listSum u at ht
    exact ⟨u.length + t, by rw [infPathPos_add γ u.length t, hLu, ht]; omega⟩

private lemma segEvent_cons_iff (s : Seg) (τ : List Seg) (p : (ℕ → ℕ+) × (ℕ → ℕ+)) :
    p ∈ segEvent (s :: τ) ↔ hasPrefix p.1 s.1.1 ∧ hasPrefix p.2 s.1.2 ∧
      (shiftPath s.1.1.length p.1, shiftPath s.1.2.length p.2) ∈ segEvent τ := by
  simp only [segEvent, Set.mem_ofPred_eq, segConcatL_cons, segConcatR_cons, hasPrefix_append,
    List.length_append, ← shiftPath_add]; tauto

private lemma commonSites_segEvent {σ : List Seg} {p : (ℕ → ℕ+) × (ℕ → ℕ+)}
    (hp : p ∈ segEvent σ) (x : ℕ) :
    (visitsSite p.1 x ∧ visitsSite p.2 x) ↔ ∃ j ≤ σ.length, x = segCumSite σ j := by
  constructor
  · intro ⟨hx1, hx2⟩
    induction σ generalizing p x with
    | nil =>
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, le_rfl, rfl⟩
      · simp only [segEvent, Set.mem_ofPred_eq, segConcatL_nil, segConcatR_nil, List.length_nil,
          shiftPath_zero] at hp
        exact absurd ⟨hx1, hx2⟩ (hp.2.2 x (Nat.pos_of_ne_zero hx0))
    | cons s τ ih =>
      rw [segEvent_cons_iff] at hp; rcases hp with ⟨hp1, hp2, htail⟩
      set S := listSum s.1.1; have hS2 : listSum s.1.2 = S := s.2.2.2.1.symm
      rcases lt_trichotomy x S with hxS | rfl | hSx
      · rcases eq_or_ne x 0 with rfl | hx0
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · rcases hx1 with ⟨k₁, hk₁⟩; rcases hx2 with ⟨k₂, hk₂⟩
          have hk₁_lt : k₁ < s.1.1.length := by
            by_contra hge; have := (infPathPos_strictMono p.1).monotone (Nat.le_of_not_lt hge)
            rw [infPathPos_of_hasPrefix hp1, hk₁] at this; omega
          have hk₂_lt : k₂ < s.1.2.length := by
            by_contra hge; have := (infPathPos_strictMono p.2).monotone (Nat.le_of_not_lt hge)
            rw [infPathPos_of_hasPrefix hp2, hk₂, hS2] at this; omega
          have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk₁; omega
          have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk₂; omega
          exact absurd ((by rw [← infPathPos_take_of_hasPrefix hp1 hk₁_lt.le, hk₁] :
            listSum (s.1.1.take k₁) = x).trans
            (by rw [← infPathPos_take_of_hasPrefix hp2 hk₂_lt.le, hk₂] :
              listSum (s.1.2.take k₂) = x).symm) (s.2.2.2.2 k₁ k₂ hk₁_pos hk₁_lt hk₂_pos hk₂_lt)
      · exact ⟨1, by simp, by simp [S]⟩
      · have hv2 := (visitsSite_shift_iff hp2 (hS2 ▸ hSx.le)).mp hx2; rw [hS2] at hv2
        obtain ⟨j, hj_le, hj_eq⟩ := ih htail (x - S) ((visitsSite_shift_iff hp1 hSx.le).mp hx1) hv2
        exact ⟨j + 1, Nat.succ_le_succ hj_le, by rw [segCumSite_succ_cons, ← hj_eq]; omega⟩
  · rintro ⟨j, _, rfl⟩
    obtain ⟨h1, h2⟩ := infPathPos_segCumLen_of_mem hp (j := j); exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

private lemma sharedBond_of_segEvent {σ : List Seg} {p : (ℕ → ℕ+) × (ℕ → ℕ+)}
    (hp : p ∈ segEvent σ) {a b : ℕ} (hab : a < b)
    (h1 : isStepBond p.1 a b) (h2 : isStepBond p.2 a b) :
    ∃ (j : ℕ) (hj : j < σ.length), a = segCumSite σ j ∧ b = segCumSite σ (j + 1) ∧
      σ[j].1.1.length = 1 ∧ σ[j].1.2.length = 1 ∧ b - a = listSum σ[j].1.1 := by
  rcases h1 with ⟨k₁, hk₁a, hk₁b⟩; rcases h2 with ⟨k₂, hk₂a, hk₂b⟩
  obtain ⟨i, hi_le, ha_eq⟩ := (commonSites_segEvent hp a).mp ⟨⟨k₁, hk₁a⟩, ⟨k₂, hk₂a⟩⟩
  obtain ⟨j, hj_le, hb_eq⟩ := (commonSites_segEvent hp b).mp ⟨⟨k₁ + 1, hk₁b⟩, ⟨k₂ + 1, hk₂b⟩⟩
  have hij : i < j := by
    by_contra hge; rcases (Nat.le_of_not_lt hge).lt_or_eq with hji | rfl
    · have := segCumSite_strictMono σ hji hi_le; omega
    · omega
  have hj_eq : j = i + 1 := by
    by_contra hne
    obtain ⟨km, hkm⟩ :=
      ((commonSites_segEvent hp (segCumSite σ (i + 1))).mpr ⟨i + 1, by omega, rfl⟩).1
    have hlt1 : k₁ < km := (infPathPos_strictMono p.1).lt_iff_lt.mp <|
      by rw [hk₁a, ha_eq, hkm]; exact segCumSite_strictMono σ (by omega) (by omega)
    have hlt2 : km < k₁ + 1 := (infPathPos_strictMono p.1).lt_iff_lt.mp <|
      by rw [hk₁b, hb_eq, hkm]; exact segCumSite_strictMono σ (by omega) hj_le
    omega
  subst hj_eq; have hi_lt : i < σ.length := Nat.lt_of_succ_le hj_le
  obtain ⟨ha1, ha2⟩ := infPathPos_segCumLen_of_mem hp (j := i)
  obtain ⟨hb1, hb2⟩ := infPathPos_segCumLen_of_mem hp (j := i + 1)
  rw [ha_eq] at hk₁a hk₂a; rw [hb_eq] at hk₁b hk₂b
  have hk₁_eq := (infPathPos_strictMono p.1).injective (hk₁a.trans ha1.symm)
  have hk₁'_eq := (infPathPos_strictMono p.1).injective (hk₁b.trans hb1.symm)
  have hk₂_eq := (infPathPos_strictMono p.2).injective (hk₂a.trans ha2.symm)
  have hk₂'_eq := (infPathPos_strictMono p.2).injective (hk₂b.trans hb2.symm)
  have hlenL : (segConcatL (σ.take (i + 1))).length =
      (segConcatL (σ.take i)).length + σ[i].1.1.length := by
    rw [List.take_succ_eq_append_getElem hi_lt, segConcatL, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.length_append]; rfl
  have hlenR : (segConcatR (σ.take (i + 1))).length =
      (segConcatR (σ.take i)).length + σ[i].1.2.length := by
    rw [List.take_succ_eq_append_getElem hi_lt, segConcatR, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.length_append]; rfl
  have hsub : segCumSite σ (i + 1) - segCumSite σ i = listSum σ[i].1.1 := by
    simp only [segCumSite, List.take_succ_eq_append_getElem hi_lt, segConcatL, List.map_append,
      List.map_singleton, List.flatten_append, List.flatten_singleton, listSum_append]; omega
  exact ⟨i, hi_lt, ha_eq, hb_eq, by omega, by omega, by rw [ha_eq, hb_eq, hsub]⟩

private noncomputable def segWeight (q : ℕ+ → ℝ) (s : Seg) : ℝ :=
  if s.1.1.length = 1 ∧ s.1.2.length = 1 then
    1 / q ⟨listSum s.1.1, listSum_pos_of_ne_nil s.2.1⟩
  else 1

private lemma one_le_segWeight {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r) (hq1 : ∀ r, q r ≤ 1) (s : Seg) :
    1 ≤ segWeight q s := by
  rw [segWeight]; split_ifs; exacts [one_le_one_div (hq0 _) (hq1 _), le_rfl]

/-- Minimal-segment pair weight $\Phi_{g,q}(\gamma^{(1)}, \gamma^{(2)})$ assigning $(1/g)^{m+1}
\prod_{j=1}^m w_j$ on the minimal segment decomposition of $(\gamma^{(1)}, \gamma^{(2)})$. -/
noncomputable def segPairWeight (g : ℝ) (q : ℕ+ → ℝ) (p : (ℕ → ℕ+) × (ℕ → ℕ+)) : ℝ≥0∞ :=
  ∑' σ : List Seg, (segEvent σ).indicator
    (fun _ ↦ ENNReal.ofReal (1 / g) ^ (σ.length + 1) *
      ∏ j : Fin σ.length, ENNReal.ofReal (segWeight q σ[j])) p

private lemma segEvent_disjoint {σ₁ σ₂ : List Seg} {p : (ℕ → ℕ+) × (ℕ → ℕ+)}
    (hp₁ : p ∈ segEvent σ₁) (hp₂ : p ∈ segEvent σ₂) : σ₁ = σ₂ := by
  have hne_nil : ∀ {s : Seg} {τ : List Seg} {q : (ℕ → ℕ+) × (ℕ → ℕ+)},
      q ∈ segEvent [] → q ∈ segEvent (s :: τ) → False := fun {s τ _} h0 hs ↦ by
    obtain ⟨j, hj, heq⟩ := (commonSites_segEvent h0 (segCumSite (s :: τ) 1)).mp
      ((commonSites_segEvent hs (segCumSite (s :: τ) 1)).mpr ⟨1, by simp, rfl⟩)
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp only [segCumSite_zero, segCumSite_succ_cons, add_zero] at heq
    have := listSum_pos_of_ne_nil s.2.1; omega
  induction σ₁ generalizing σ₂ p with
  | nil => cases σ₂ with | nil => rfl | cons s₂ τ₂ => exact (hne_nil hp₁ hp₂).elim
  | cons s₁ τ₁ ih =>
    cases σ₂ with | nil => exact (hne_nil hp₂ hp₁).elim | cons s₂ τ₂ =>
    have hS1 : segCumSite (s₁ :: τ₁) 1 = listSum s₁.1.1 := by simp
    have hS2 : segCumSite (s₂ :: τ₂) 1 = listSum s₂.1.1 := by simp
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := (commonSites_segEvent hp₂ (listSum s₁.1.1)).mp <|
      (commonSites_segEvent hp₁ (listSum s₁.1.1)).mpr ⟨1, by simp, hS1.symm⟩
    obtain ⟨j₁, hj₁, hj₁_eq⟩ := (commonSites_segEvent hp₁ (listSum s₂.1.1)).mp <|
      (commonSites_segEvent hp₂ (listSum s₂.1.1)).mpr ⟨1, by simp, hS2.symm⟩
    have hle : ∀ {s : Seg} {τ : List Seg} {S' j} (_ : 1 ≤ j) (_ : j ≤ (s :: τ).length)
        (_ : S' = segCumSite (s :: τ) j), listSum s.1.1 ≤ S' := by
      intro s τ S' j hj1 hjlen heq
      rcases hj1.lt_or_eq with h | rfl
      · exact (by simpa using (segCumSite_strictMono (s :: τ) h hjlen).le :
          listSum s.1.1 ≤ segCumSite (s :: τ) j).trans heq.symm.le
      · simpa [segCumSite] using heq.symm.le
    have hS_eq : listSum s₁.1.1 = listSum s₂.1.1 := le_antisymm
      (hle (Nat.pos_of_ne_zero fun h ↦ by
        simp [h] at hj₁_eq; have := listSum_pos_of_ne_nil s₂.2.1; omega) hj₁ hj₁_eq)
      (hle (Nat.pos_of_ne_zero fun h ↦ by
        simp [h] at hj₂_eq; have := listSum_pos_of_ne_nil s₁.2.1; omega) hj₂ hj₂_eq)
    rw [segEvent_cons_iff] at hp₁ hp₂
    have hlen1 : s₁.1.1.length = s₂.1.1.length := (infPathPos_strictMono p.1).injective <| by
      rw [infPathPos_of_hasPrefix hp₁.1, infPathPos_of_hasPrefix hp₂.1, hS_eq]
    have hlen2 : s₁.1.2.length = s₂.1.2.length := (infPathPos_strictMono p.2).injective <| by
      rw [infPathPos_of_hasPrefix hp₁.2.1, infPathPos_of_hasPrefix hp₂.2.1,
        ← s₁.2.2.2.1, ← s₂.2.2.2.1, hS_eq]
    have hs_eq : s₁ = s₂ := Subtype.ext (Prod.ext
      (List.ext_getElem hlen1 fun i hi₁ hi₂ ↦ (hp₁.1 ⟨i, hi₁⟩).symm.trans (hp₂.1 ⟨i, hi₂⟩))
      (List.ext_getElem hlen2 fun i hi₁ hi₂ ↦ (hp₁.2.1 ⟨i, hi₁⟩).symm.trans (hp₂.2.1 ⟨i, hi₂⟩)))
    subst hs_eq; exact congrArg (s₁ :: ·) (ih hp₁.2.2 hp₂.2.2)

private lemma exists_segEvent_of_finite {p : (ℕ → ℕ+) × (ℕ → ℕ+)}
    (hfin : ({x : ℕ | visitsSite p.1 x ∧ visitsSite p.2 x}).Finite) :
    ∃ σ : List Seg, p ∈ segEvent σ := by
  have hnil : ∀ q : (ℕ → ℕ+) × (ℕ → ℕ+),
      {x : ℕ | 0 < x ∧ visitsSite q.1 x ∧ visitsSite q.2 x} = ∅ → q ∈ segEvent [] := fun q h ↦ by
    simp only [segEvent, Set.mem_ofPred_eq, segConcatL_nil, segConcatR_nil, List.length_nil,
      shiftPath_zero]
    refine ⟨hasPrefix_nil _, hasPrefix_nil _, fun x hx hb ↦ ?_⟩
    have hm : x ∈ ({x : ℕ | 0 < x ∧ visitsSite q.1 x ∧ visitsSite q.2 x} : Set ℕ) := ⟨hx, hb⟩
    rw [h] at hm; exact hm
  have hrec : ∀ N : ℕ, ∀ q : (ℕ → ℕ+) × (ℕ → ℕ+),
      ({x : ℕ | 0 < x ∧ visitsSite q.1 x ∧ visitsSite q.2 x}).Finite →
      ({x : ℕ | 0 < x ∧ visitsSite q.1 x ∧ visitsSite q.2 x}).ncard ≤ N →
      ∃ σ : List Seg, q ∈ segEvent σ := fun N ↦ by
    induction N with
    | zero => exact fun q hf hc ↦ ⟨[], hnil q ((Set.ncard_eq_zero hf).mp (Nat.le_zero.mp hc))⟩
    | succ N ih =>
      intro q hq_fin hq_card
      by_cases hne : ({x : ℕ | 0 < x ∧ visitsSite q.1 x ∧ visitsSite q.2 x}).Nonempty
      · set F := hq_fin.toFinset
        have hF_ne : F.Nonempty := hne.imp fun x hx ↦ hq_fin.mem_toFinset.mpr hx
        let S := F.min' hF_ne
        have hS : 0 < S ∧ visitsSite q.1 S ∧ visitsSite q.2 S :=
          hq_fin.mem_toFinset.mp (F.min'_mem hF_ne)
        obtain ⟨k₁, hk₁⟩ := hS.2.1; obtain ⟨k₂, hk₂⟩ := hS.2.2
        have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk₁; omega
        have hk₂_pos : 0 < k₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk₂; omega
        let u₁ := List.ofFn (fun i : Fin k₁ ↦ q.1 i); let u₂ := List.ofFn (fun i : Fin k₂ ↦ q.2 i)
        have hlen₁ : u₁.length = k₁ := List.length_ofFn
        have hlen₂ : u₂.length = k₂ := List.length_ofFn
        have hpre₁ : hasPrefix q.1 u₁ := fun i ↦ by simp [u₁]
        have hpre₂ : hasPrefix q.2 u₂ := fun i ↦ by simp [u₂]
        have hsum₁ : listSum u₁ = S := by
          conv_lhs => rw [← infPathPos_of_hasPrefix hpre₁]; rw [hlen₁, hk₁]
        have hsum₂ : listSum u₂ = S := by
          conv_lhs => rw [← infPathPos_of_hasPrefix hpre₂]; rw [hlen₂, hk₂]
        have hmin : IsMinimalSegPair u₁ u₂ := by
          refine ⟨List.ne_nil_of_length_pos (hlen₁ ▸ hk₁_pos),
            List.ne_nil_of_length_pos (hlen₂ ▸ hk₂_pos),
            hsum₁.trans hsum₂.symm, fun i j _ hik _ hjk heq ↦ ?_⟩
          have hy_pos : 0 < listSum (u₁.take i) := listSum_pos_of_ne_nil fun ht ↦ by
            have := congrArg List.length ht
            rw [List.length_take_of_le hik.le, List.length_nil] at this; omega
          exact absurd (F.min'_le _ (hq_fin.mem_toFinset.mpr ⟨hy_pos,
            ⟨i, by rw [infPathPos_take_of_hasPrefix hpre₁ hik.le]⟩,
            ⟨j, by rw [infPathPos_take_of_hasPrefix hpre₂ hjk.le, ← heq]⟩⟩))
            (not_le_of_gt (by simpa [hsum₁] using listSum_take_lt hik))
        let q' : (ℕ → ℕ+) × (ℕ → ℕ+) := (shiftPath k₁ q.1, shiftPath k₂ q.2)
        have hsub : (fun y ↦ S + y) '' {y : ℕ | 0 < y ∧ visitsSite q'.1 y ∧ visitsSite q'.2 y} ⊂
            {x : ℕ | 0 < x ∧ visitsSite q.1 x ∧ visitsSite q.2 x} := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
          · rintro _ ⟨y, ⟨_, hy1, hy2⟩, rfl⟩; dsimp only
            exact ⟨Nat.add_pos_left hS.1 y,
              (visitsSite_shift_iff hpre₁ (hsum₁ ▸ Nat.le_add_right S y)).mpr
                (by simpa only [q', hlen₁, hsum₁, Nat.add_sub_cancel_left] using hy1),
              (visitsSite_shift_iff hpre₂ (hsum₂ ▸ Nat.le_add_right S y)).mpr
                (by simpa only [q', hlen₂, hsum₂, Nat.add_sub_cancel_left] using hy2)⟩
          · have hm : S ∈ (fun y ↦ S + y) ''
                {y : ℕ | 0 < y ∧ visitsSite q'.1 y ∧ visitsSite q'.2 y} := heq.symm ▸ hS
            obtain ⟨y, ⟨hy0, _⟩, hy_eq⟩ := hm; dsimp only at hy_eq; omega
        have hq'_fin := (hq_fin.subset hsub.subset).of_finite_image
          (fun _ _ _ _ hab ↦ Nat.add_left_cancel hab)
        have hcard_lt : ({y : ℕ | 0 < y ∧ visitsSite q'.1 y ∧ visitsSite q'.2 y}).ncard <
            ({x : ℕ | 0 < x ∧ visitsSite q.1 x ∧ visitsSite q.2 x}).ncard := by
          have hinj : Set.InjOn (fun y ↦ S + y)
              {y : ℕ | 0 < y ∧ visitsSite q'.1 y ∧ visitsSite q'.2 y} :=
            fun _ _ _ _ hab ↦ Nat.add_left_cancel hab
          rw [← hinj.ncard_image]; exact Set.ncard_lt_ncard hsub hq_fin
        obtain ⟨τ, hτ⟩ := ih q' hq'_fin (by omega)
        exact ⟨⟨(u₁, u₂), hmin⟩ :: τ, (segEvent_cons_iff ⟨(u₁, u₂), hmin⟩ τ q).mpr
          ⟨hpre₁, hpre₂, by simpa only [q', hlen₁, hlen₂] using hτ⟩⟩
      · exact ⟨[], hnil q (Set.not_nonempty_iff_eq_empty.mp hne)⟩
  exact hrec _ p (hfin.subset fun _ h ↦ h.2) le_rfl

private noncomputable def commonCount (p : (ℕ → ℕ+) × (ℕ → ℕ+)) : ℝ≥0∞ :=
  ∑' x : ℕ, {q : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite q.1 x ∧ visitsSite q.2 x}.indicator 1 p

private lemma lintegral_commonCount (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2)) :
    ∫⁻ p, commonCount p ∂twoPathMeasure π hπ_nn hπ_sum = ENNReal.ofReal (overlapSum π) := by
  have hm : ∀ x : ℕ, AEMeasurable
      ({q : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite q.1 x ∧ visitsSite q.2 x}.indicator
        (1 : (ℕ → ℕ+) × (ℕ → ℕ+) → ℝ≥0∞)) (twoPathMeasure π hπ_nn hπ_sum) := fun x ↦
    (measurable_one.indicator (((measurableSet_visitsSite x).preimage measurable_fst).inter
      ((measurableSet_visitsSite x).preimage measurable_snd))).aemeasurable
  change ∫⁻ p, ∑' x : ℕ, {q : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite q.1 x ∧ visitsSite q.2 x}.indicator
      (1 : (ℕ → ℕ+) × (ℕ → ℕ+) → ℝ≥0∞) p ∂twoPathMeasure π hπ_nn hπ_sum = _
  rw [lintegral_tsum hm]
  simp_rw [show ∀ x : ℕ,
      ∫⁻ p, {q : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite q.1 x ∧ visitsSite q.2 x}.indicator
        (1 : (ℕ → ℕ+) × (ℕ → ℕ+) → ℝ≥0∞) p ∂twoPathMeasure π hπ_nn hπ_sum =
        ENNReal.ofReal (renewalSeq π x ^ 2) from fun x ↦ by
    rw [show {q : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite q.1 x ∧ visitsSite q.2 x} =
        {γ | visitsSite γ x} ×ˢ {γ' | visitsSite γ' x} from rfl,
      lintegral_indicator_one ((measurableSet_visitsSite x).prod (measurableSet_visitsSite x))]
    exact twoPathMeasure_bothVisit π hπ_nn hπ_sum x, overlapSum_def]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hW_sum).symm

private lemma commonCount_eq_on_segEvent {σ : List Seg} {p : (ℕ → ℕ+) × (ℕ → ℕ+)}
    (hp : p ∈ segEvent σ) : commonCount p = (σ.length : ℝ≥0∞) + 1 := by
  classical
  let S := (Finset.univ : Finset (Fin (σ.length + 1))).image (fun j ↦ segCumSite σ j.1)
  have hsupp : ∀ x : ℕ, {q : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite q.1 x ∧ visitsSite q.2 x}.indicator
      (1 : (ℕ → ℕ+) × (ℕ → ℕ+) → ℝ≥0∞) p = if x ∈ S then 1 else 0 := fun x ↦ by
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, S, Finset.mem_image,
      Finset.mem_univ, true_and, commonSites_segEvent hp x]
    by_cases hx : ∃ j ≤ σ.length, x = segCumSite σ j
    · obtain ⟨j, hj, rfl⟩ := hx
      rw [ite_eq_left ⟨j, hj, rfl⟩, ite_eq_left ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩]
    · have h2 : ¬∃ a : Fin (σ.length + 1), segCumSite σ a.1 = x := by
        rintro ⟨a, ha⟩; exact hx ⟨a.1, Nat.le_of_lt_succ a.2, ha.symm⟩
      rw [ite_eq_right hx, ite_eq_right h2]
  simp_rw [commonCount, hsupp]; rw [tsum_eq_sum (s := S) (fun _ hb ↦ ite_eq_right hb)]
  have hcard : S.card = σ.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_fin]
    exact fun a _ b _ hab ↦
      Fin.ext (segCumSite_injective σ (Nat.le_of_lt_succ a.2) (Nat.le_of_lt_succ b.2) hab)
  rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx, Finset.sum_const, nsmul_eq_mul, mul_one,
    hcard]; push_cast; ring

private lemma twoPathMeasure_iUnion_segEvent_eq_one (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2)) :
    twoPathMeasure π hπ_nn hπ_sum (⋃ σ : List Seg, segEvent σ) = 1 := by
  have hmeas_cnt : Measurable commonCount := Measurable.tsum fun x ↦ measurable_one.indicator
    (((measurableSet_visitsSite x).preimage measurable_fst).inter
      ((measurableSet_visitsSite x).preimage measurable_snd))
  have hlt : ∫⁻ p, commonCount p ∂twoPathMeasure π hπ_nn hπ_sum ≠ ⊤ := by
    rw [lintegral_commonCount π hπ_nn hπ_sum hW_sum]; exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ p ∂twoPathMeasure π hπ_nn hπ_sum, p ∈ ⋃ σ : List Seg, segEvent σ := by
    filter_upwards [ae_lt_top hmeas_cnt hlt] with p hp
    have henc : ({x : ℕ | visitsSite p.1 x ∧ visitsSite p.2 x}.encard : ℝ≥0∞) < ⊤ := by
      rw [show ({x : ℕ | visitsSite p.1 x ∧ visitsSite p.2 x}.encard : ℝ≥0∞) =
          ∑' _ : {x : ℕ | visitsSite p.1 x ∧ visitsSite p.2 x}, (1 : ℝ≥0∞) by simp,
        tsum_subtype _ (fun _ : ℕ ↦ (1 : ℝ≥0∞))]
      rwa [tsum_congr (f := fun x ↦ {x : ℕ | visitsSite p.1 x ∧ visitsSite p.2 x}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) x) (g := fun x ↦
          {q : (ℕ → ℕ+) × (ℕ → ℕ+) | visitsSite q.1 x ∧ visitsSite q.2 x}.indicator 1 p)
          fun x ↦ by by_cases hx : visitsSite p.1 x ∧ visitsSite p.2 x <;> simp [hx]]
    have hfin : ({x : ℕ | visitsSite p.1 x ∧ visitsSite p.2 x}).Finite := by
      refine Set.encard_lt_top_iff.mp ?_
      by_contra htop; rw [not_lt, top_le_iff] at htop; simp [htop] at henc
    obtain ⟨σ, hσ⟩ := exists_segEvent_of_finite hfin; exact Set.mem_iUnion.mpr ⟨σ, hσ⟩
  exact (prob_compl_eq_zero_iff (.iUnion measurableSet_segEvent)).mp (ae_iff.mp hae)

private def segProb (π : ℕ+ → ℝ) (s : Seg) : ℝ≥0∞ :=
  ENNReal.ofReal (listProd π s.1.1 * listProd π s.1.2)

private lemma hasPrefix_eq_vec {L : ℕ} (u : List ℕ+) (hu : u.length = L) (γ : ℕ → ℕ+) :
    hasPrefix γ u ↔ (fun i : Fin L ↦ γ i.1) = (fun i : Fin L ↦ u[i.1]'(hu ▸ i.2)) :=
  ⟨fun h ↦ funext fun i ↦ h ⟨i.1, hu ▸ i.2⟩, fun h ⟨i, hi⟩ ↦ congrFun h ⟨i, hu ▸ hi⟩⟩

private lemma prod_ofReal_list (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (u : List ℕ+) :
    (∏ i : Fin u.length, ENNReal.ofReal (π u[i.1])) = ENNReal.ofReal (listProd π u) := by
  induction u with | nil => simp | cons a t ih =>
    change (∏ i : Fin (t.length + 1), ENNReal.ofReal (π (a :: t)[i.1])) = _
    rw [Fin.prod_univ_succ]
    change ENNReal.ofReal (π a) * (∏ i : Fin t.length, ENNReal.ofReal (π t[i.1])) =
      ENNReal.ofReal (listProd π (a :: t))
    rw [ih, ← ENNReal.ofReal_mul (hπ_nn a), listProd_cons]

private lemma lintegral_hasPrefix_mul (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (u : List ℕ+) {f : (ℕ → ℕ+) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ γ, {γ' : ℕ → ℕ+ | hasPrefix γ' u}.indicator (fun γ' ↦ f (shiftPath u.length γ')) γ
        ∂pathSpaceMeasure π hπ_nn hπ_sum =
      ENNReal.ofReal (listProd π u) * ∫⁻ t, f t ∂pathSpaceMeasure π hπ_nn hπ_sum := by
  classical
  let μ₀ := pathSpaceMeasure π hπ_nn hπ_sum; let L := u.length; let v : Fin L → ℕ+ := fun i ↦ u[i.1]
  let φ : (ℕ → ℕ+) → (Fin L → ℕ+) × (ℕ → ℕ+) := fun γ ↦ (fun i : Fin L ↦ γ i.1, fun t ↦ γ (L + t))
  have hφ : Measurable φ := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
    (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (L + t))
  have hdisj : Disjoint (Set.range (Fin.val : Fin L → ℕ)) (Set.range (L + · : ℕ → ℕ)) := by
    rw [Set.disjoint_left]; rintro x ⟨i, rfl⟩ ⟨t, h⟩
    have hi : i.1 < u.length := i.isLt; dsimp only [L] at h; omega
  have hmap : μ₀.map φ =
      (Measure.infinitePi (fun _ : Fin L ↦ (stepPMF π hπ_nn hπ_sum).toMeasure)).prod μ₀ := by
    dsimp only [μ₀, φ]
    rw [pathSpaceMeasure_def, TauCeti.Probability.infinitePi_map_pair_comp _
      (add_right_injective L) hdisj, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
  let g : (Fin L → ℕ+) × (ℕ → ℕ+) → ℝ≥0∞ := fun y ↦ if y.1 = v then f y.2 else 0
  have hg : Measurable g := .ite ((measurableSet_singleton v).preimage measurable_fst)
    (hf.comp measurable_snd) measurable_const
  have hcon : {γ' : ℕ → ℕ+ | hasPrefix γ' u}.indicator (fun γ' ↦ f (shiftPath u.length γ')) =
      fun γ ↦ g (φ γ) := by
    ext γ; by_cases hγ : hasPrefix γ u
    · have hv : (fun i : Fin L ↦ γ i.1) = v := (hasPrefix_eq_vec u rfl γ).mp hγ
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hγ, ↓reduceIte, g, φ, hv]; rfl
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hγ, ↓reduceIte, g, φ,
        show (φ γ).1 ≠ v from fun h ↦ hγ ((hasPrefix_eq_vec u rfl γ).mpr h)]
  rw [hcon, ← lintegral_map hg hφ, hmap, lintegral_prod _ hg.aemeasurable]
  simp_rw [show ∀ a : Fin L → ℕ+, (∫⁻ t, g (a, t) ∂μ₀) = if a = v then ∫⁻ t, f t ∂μ₀ else 0 from
    fun a ↦ by by_cases ha : a = v <;> simp [g, ha]]
  rw [show (fun a : Fin L → ℕ+ ↦ if a = v then ∫⁻ t, f t ∂μ₀ else 0) =
      ({v} : Set (Fin L → ℕ+)).indicator (fun _ ↦ ∫⁻ t, f t ∂μ₀) by
    ext a; by_cases ha : a = v <;> simp [ha],
    lintegral_indicator_const (measurableSet_singleton v),
    show ({v} : Set (Fin L → ℕ+)) = ⋂ i ∈ (Finset.univ : Finset (Fin L)),
      (fun a : Fin L → ℕ+ ↦ a i) ⁻¹' {v i} by ext a; simp [funext_iff],
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Fin L ↦ (stepPMF π hπ_nn hπ_sum).toMeasure)).measure_inter_preimage_eq_mul
      Finset.univ (sets := fun i ↦ {v i}) (fun _ _ ↦ measurableSet_singleton _)]
  rw [show (∏ i : Fin L, Measure.infinitePi
      (fun _ : Fin L ↦ (stepPMF π hπ_nn hπ_sum).toMeasure) ((fun a : Fin L → ℕ+ ↦ a i) ⁻¹' {v i})) =
      ∏ i : Fin L, ENNReal.ofReal (π (v i)) from Finset.prod_congr rfl fun i _ ↦ by
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton (v i)),
      Measure.infinitePi_map_eval, stepPMF_toMeasure_singleton],
    prod_ofReal_list π hπ_nn u, mul_comm]

private lemma hasPrefix_listOfFn_iff (γ : ℕ → ℕ+) {n : ℕ} (r : Fin n → ℕ+) :
    hasPrefix γ (List.ofFn r) ↔ γ ∈ pathSpaceCyl r := by
  refine ⟨fun h k ↦ by simpa [List.getElem_ofFn] using h ⟨k.1, by simp⟩, fun h ⟨i, hi⟩ ↦ ?_⟩
  have hi' : i < n := List.length_ofFn (f := r) ▸ hi
  simpa [List.getElem_ofFn] using h ⟨i, hi'⟩

/-- Measure of a finite-prefix cylinder event `pathSpaceCyl r` under `pathSpaceMeasure`. -/
theorem pathSpaceMeasure_pathSpaceCyl (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) {n : ℕ} (r : Fin n → ℕ+) :
    pathSpaceMeasure π hπ_nn hπ_sum (pathSpaceCyl r) = ENNReal.ofReal (∏ k : Fin n, π (r k)) := by
  have h := lintegral_hasPrefix_mul π hπ_nn hπ_sum (List.ofFn r)
    (measurable_const (a := (1 : ℝ≥0∞)))
  rw [show {γ' : ℕ → ℕ+ | hasPrefix γ' (List.ofFn r)} = pathSpaceCyl r from
      Set.ext fun γ ↦ hasPrefix_listOfFn_iff γ r,
    show (fun _ : ℕ → ℕ+ ↦ (1 : ℝ≥0∞)) = (1 : (ℕ → ℕ+) → ℝ≥0∞) from rfl,
    lintegral_indicator_one (measurableSet_pathSpaceCyl r),
    show lintegral (pathSpaceMeasure π hπ_nn hπ_sum) 1 = 1 from by
      rw [show (1 : (ℕ → ℕ+) → ℝ≥0∞) = fun _ ↦ 1 from rfl,
        lintegral_const, one_mul, measure_univ], mul_one] at h
  rw [h]; congr 1
  change (List.map π (List.ofFn r)).prod = _; rw [List.map_ofFn]; exact List.prod_ofFn

private lemma prod_segProb (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r) (σ : List Seg) :
    ENNReal.ofReal (listProd π (segConcatL σ) * listProd π (segConcatR σ)) =
      ∏ j : Fin σ.length, segProb π σ[j] := by
  induction σ with | nil => simp | cons s τ ih =>
    rw [segConcatL_cons, segConcatR_cons, listProd_append, listProd_append,
      show listProd π s.1.1 * listProd π (segConcatL τ) *
          (listProd π s.1.2 * listProd π (segConcatR τ)) =
        (listProd π s.1.1 * listProd π s.1.2) *
          (listProd π (segConcatL τ) * listProd π (segConcatR τ)) by ring,
      ENNReal.ofReal_mul (mul_nonneg (listProd_nonneg hπ_nn _) (listProd_nonneg hπ_nn _))]
    change segProb π s * ENNReal.ofReal (listProd π (segConcatL τ) * listProd π (segConcatR τ)) = _
    rw [ih]; exact (Fin.prod_univ_succ (fun j : Fin (τ.length + 1) ↦ segProb π (s :: τ)[j.1])).symm

private lemma twoPathMeasure_segEvent (π : ℕ+ → ℝ) (hπ_nn : ∀ r, 0 ≤ π r)
    (hπ_sum : HasSum π 1) (σ : List Seg) :
    twoPathMeasure π hπ_nn hπ_sum (segEvent σ) =
      (∏ j : Fin σ.length, segProb π σ[j]) *
        twoPathMeasure π hπ_nn hπ_sum {p | neverMeet p.1 p.2} := by
  classical
  let μ₀ := pathSpaceMeasure π hπ_nn hπ_sum
  let indN : (ℕ → ℕ+) × (ℕ → ℕ+) → ℝ≥0∞ :=
    {q : (ℕ → ℕ+) × (ℕ → ℕ+) | neverMeet q.1 q.2}.indicator 1
  have hmeas_sec : Measurable (fun t₁ : ℕ → ℕ+ ↦ ∫⁻ t₂, indN (t₁, t₂) ∂μ₀) :=
    (measurable_one.indicator measurableSet_neverMeet).lintegral_prod_right'
  have hprod_ind : twoPathMeasure π hπ_nn hπ_sum (segEvent σ) =
      ∫⁻ γ, {γ₁ : ℕ → ℕ+ | hasPrefix γ₁ (segConcatL σ)}.indicator
        (fun γ₁ ↦ ∫⁻ γ', {γ₂ : ℕ → ℕ+ | hasPrefix γ₂ (segConcatR σ)}.indicator
          (fun γ₂ ↦ indN
            (shiftPath (segConcatL σ).length γ₁, shiftPath (segConcatR σ).length γ₂)) γ' ∂μ₀)
        γ ∂μ₀ := by
    rw [twoPathMeasure_def, ← lintegral_indicator_one (measurableSet_segEvent σ),
      lintegral_prod _ (measurable_one.indicator (measurableSet_segEvent σ)).aemeasurable]
    refine lintegral_congr fun γ ↦ ?_
    by_cases hγ : hasPrefix γ (segConcatL σ)
    · rw [Set.indicator_of_mem (s := {γ₁ : ℕ → ℕ+ | hasPrefix γ₁ (segConcatL σ)}) hγ]
      refine lintegral_congr fun γ' ↦ ?_
      by_cases hγ' : hasPrefix γ' (segConcatR σ) <;>
        simp [segEvent, indN, Set.indicator_apply, hγ, hγ']
    · rw [Set.indicator_of_notMem (s := {γ₁ : ℕ → ℕ+ | hasPrefix γ₁ (segConcatL σ)}) hγ]
      simp [segEvent, hγ]
  simp_rw [show ∀ γ : ℕ → ℕ+,
      (∫⁻ γ', {γ₂ : ℕ → ℕ+ | hasPrefix γ₂ (segConcatR σ)}.indicator (fun γ₂ ↦ indN
        (shiftPath (segConcatL σ).length γ, shiftPath (segConcatR σ).length γ₂)) γ' ∂μ₀) =
      ENNReal.ofReal (listProd π (segConcatR σ)) *
        ∫⁻ t₂, indN (shiftPath (segConcatL σ).length γ, t₂) ∂μ₀ from fun γ ↦
    lintegral_hasPrefix_mul π hπ_nn hπ_sum (segConcatR σ)
      ((measurable_one.indicator measurableSet_neverMeet).comp
        (measurable_const.prodMk measurable_id))] at hprod_ind
  have houter := lintegral_hasPrefix_mul π hπ_nn hπ_sum (segConcatL σ)
    (measurable_const (a := ENNReal.ofReal (listProd π (segConcatR σ))) |>.mul hmeas_sec)
  dsimp only [Pi.mul_apply] at houter; rw [lintegral_const_mul _ hmeas_sec] at houter
  rw [houter, ← lintegral_prod _ (measurable_one.indicator measurableSet_neverMeet).aemeasurable,
    ← twoPathMeasure_def, lintegral_indicator_one measurableSet_neverMeet, ← mul_assoc,
    ← ENNReal.ofReal_mul (listProd_nonneg hπ_nn _), prod_segProb π hπ_nn σ] at hprod_ind
  exact hprod_ind

private lemma sigma_fin_ext {α : Type*} {m n : ℕ} (h : m = n) {f : Fin m → α} {g : Fin n → α}
    (hfg : ∀ i : Fin m, f i = g (i.cast h)) : (⟨m, f⟩ : Σ k, (Fin k → α)) = ⟨n, g⟩ := by
  subst h; congr; ext i; exact hfg i

private def listEquivSigmaFin (α : Type*) : List α ≃ Σ k : ℕ, (Fin k → α) where
  toFun l := ⟨l.length, fun i ↦ l[i]⟩
  invFun p := List.ofFn p.2
  left_inv _ := List.ofFn_getElem
  right_inv p := by
    rcases p with ⟨k, f⟩; refine sigma_fin_ext List.length_ofFn fun i ↦ ?_
    change (List.ofFn f)[i.1] = f (Fin.cast List.length_ofFn i)
    simp only [List.getElem_ofFn]; exact congrArg f (Fin.ext rfl)

private lemma tsum_list_weighted_ennreal {α : Type*} (c : ℕ → ℝ≥0∞) (f : α → ℝ≥0∞) :
    (∑' σ : List α, c σ.length * ∏ j : Fin σ.length, f σ[j]) =
      ∑' k : ℕ, c k * (∑' a : α, f a) ^ k := by
  rw [← (listEquivSigmaFin α).symm.tsum_eq, tsum_sigma' (fun p : Σ k : ℕ, (Fin k → α) ↦
    c ((listEquivSigmaFin α).symm p).length *
      ∏ j : Fin ((listEquivSigmaFin α).symm p).length, f ((listEquivSigmaFin α).symm p)[j])]
  refine tsum_congr fun k ↦ ?_; rw [← tsum_fin_prod_ennreal f k, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun g ↦ ?_
  rw [show c ((listEquivSigmaFin α).symm ⟨k, g⟩).length = c k by simp [listEquivSigmaFin]]; congr 1
  change (∏ j : Fin (List.ofFn g).length, f (List.ofFn g)[j]) = ∏ i : Fin k, f (g i)
  rw [← (finCongr List.length_ofFn.symm).prod_comp
    (fun j : Fin (List.ofFn g).length ↦ f (List.ofFn g)[j])]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma tsum_list_prod_ennreal {α : Type*} (f : α → ℝ≥0∞) :
    (∑' σ : List α, ∏ j : Fin σ.length, f σ[j]) = ∑' k : ℕ, (∑' a : α, f a) ^ k := by
  simpa using tsum_list_weighted_ennreal (fun _ ↦ 1) f

private lemma hasSum_succ_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) ((1 - r)⁻¹ ^ 2) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rwa [Real.norm_of_nonneg hr0])
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  convert h1.add h2 using 1; · ext k; ring
  · field_simp [hne]; ring

private def oneStepSeg (r : ℕ+) : Seg :=
  ⟨([r], [r]), ⟨by simp, by simp, rfl, fun i j _ hik _ _ ↦ by simp at hik; omega⟩⟩

private lemma oneStepSeg_inj : Function.Injective oneStepSeg := fun _ _ h ↦ by
  have := congrArg (fun s : Seg ↦ s.1.1) h; simpa [oneStepSeg] using this

private lemma oneStepSeg_range_iff (s : Seg) :
    s ∈ Set.range oneStepSeg ↔ s.1.1.length = 1 ∧ s.1.2.length = 1 := by
  refine ⟨fun ⟨r, hr⟩ ↦ by subst hr; simp [oneStepSeg], fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1; obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp h2
  have hab : a = b := PNat.eq <| by
    have := s.2.2.2.1; rw [ha, hb] at this; simpa [listSum] using this
  subst hab; exact ⟨a, Subtype.ext (Prod.ext ha.symm hb.symm)⟩

private noncomputable def segExcess (q π : ℕ+ → ℝ) (s : Seg) : ℝ≥0∞ :=
  if s.1.1.length = 1 ∧ s.1.2.length = 1 then
    ENNReal.ofReal (π ⟨listSum s.1.1, listSum_pos_of_ne_nil s.2.1⟩ ^ 2 *
      (1 / q ⟨listSum s.1.1, listSum_pos_of_ne_nil s.2.1⟩ - 1))
  else 0

/-- Exact evaluation of the integral of `segPairWeight g q` under `twoPathMeasure π`. -/
theorem lintegral_segPairWeight_twoPathMeasure {g : ℝ} (hg0 : 0 < g)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r) (hq1 : ∀ r, q r ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    (hS_sum : Summable (fun r : ℕ+ ↦ π r ^ 2 * (1 / q r - 1)))
    (hPos : 0 < 1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1))) :
    ∫⁻ p, segPairWeight g q p ∂twoPathMeasure π hπ_nn hπ_sum =
      ENNReal.ofReal
        (1 / (1 - overlapSum π * ((1 - g) + ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1)))) := by
  classical
  let ν := twoPathMeasure π hπ_nn hπ_sum
  let q_never : ℝ≥0∞ := ν {p | neverMeet p.1 p.2}; let ρ_enn : ℝ≥0∞ := ∑' s : Seg, segProb π s
  have h1 : (1 : ℝ≥0∞) = (∑' k : ℕ, ρ_enn ^ k) * q_never := by
    calc (1 : ℝ≥0∞) = ν (⋃ σ : List Seg, segEvent σ) :=
          (twoPathMeasure_iUnion_segEvent_eq_one π hπ_nn hπ_sum hW_sum).symm
      _ = ∑' σ : List Seg, ν (segEvent σ) := measure_iUnion
          (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (segEvent_disjoint h1 h2))
          measurableSet_segEvent
      _ = (∑' σ : List Seg, ∏ j : Fin σ.length, segProb π σ[j]) * q_never := by
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun σ ↦ twoPathMeasure_segEvent π hπ_nn hπ_sum σ
      _ = (∑' k : ℕ, ρ_enn ^ k) * q_never := by rw [tsum_list_prod_ennreal]
  have hq_ne0 : q_never ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact one_ne_zero h1
  have hρ_lt1 : ρ_enn < 1 := by
    by_contra hge; have h1le : 1 ≤ ρ_enn := not_lt.mp hge
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hq_ne0 ENNReal.one_ne_top
    exact absurd
      (calc (N : ℝ≥0∞) * q_never = (∑ _ ∈ Finset.range N, (1 : ℝ≥0∞)) * q_never := by simp
        _ ≤ (∑ k ∈ Finset.range N, ρ_enn ^ k) * q_never := by
            gcongr with k _; exact one_le_pow₀ h1le
        _ ≤ (∑' k : ℕ, ρ_enn ^ k) * q_never := by gcongr; exact sum_le_tsum _
        _ = 1 := h1.symm) (not_le_of_gt hN)
  set ρ : ℝ := ρ_enn.toReal; have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hρ_lt_real : ρ < 1 := by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hρ_lt1
  have hρ_enn : ρ_enn = ENNReal.ofReal ρ :=
    (ENNReal.ofReal_toReal (hρ_lt1.trans ENNReal.one_lt_top).ne).symm
  have hgeom_sum : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      ∑' k : ℕ, (ENNReal.ofReal r) ^ k = ENNReal.ofReal (1 - r)⁻¹ := fun {r} hr0 hr1 ↦ by
    have hg := hasSum_geometric_of_lt_one hr0 hr1
    rw [show (fun k : ℕ ↦ (ENNReal.ofReal r) ^ k) = fun k ↦ ENNReal.ofReal (r ^ k) from
      funext fun k ↦ (ENNReal.ofReal_pow hr0 k).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr0 k) hg.summable, hg.tsum_eq]
  have hq_eq_sub : q_never = ENNReal.ofReal (1 - ρ) := by
    have hq_fin : q_never = ENNReal.ofReal q_never.toReal :=
      (ENNReal.ofReal_toReal
        (lt_of_le_of_lt (prob_le_one : q_never ≤ 1) ENNReal.one_lt_top).ne).symm
    rw [hρ_enn, hgeom_sum hρ0 hρ_lt_real, hq_fin,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hρ_lt_real.le)), ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff zero_le_one
        (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hρ_lt_real.le)) ENNReal.toReal_nonneg)] at h1
    have hne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_lt_real.ne'
    rw [hq_fin, show q_never.toReal = 1 - ρ by field_simp [hne] at h1; linarith]
  have hW_eq : overlapSum π = (1 - ρ)⁻¹ := by
    let segCnt : (ℕ → ℕ+) × (ℕ → ℕ+) → ℝ≥0∞ :=
      fun p ↦ ∑' σ : List Seg, (segEvent σ).indicator (fun _ ↦ (σ.length : ℝ≥0∞) + 1) p
    have hae_cnt : commonCount =ᵐ[ν] segCnt := by
      filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff (.iUnion measurableSet_segEvent)).mpr
        (twoPathMeasure_iUnion_segEvent_eq_one π hπ_nn hπ_sum hW_sum))] with p hp
      obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hp; rw [commonCount_eq_on_segEvent hσ]
      symm; simpa [segCnt, hσ] using tsum_eq_single σ fun τ hne ↦
        Set.indicator_of_notMem (fun hτ ↦ hne (segEvent_disjoint hτ hσ)) _
    have hcnt : ENNReal.ofReal (overlapSum π) = ∫⁻ p, segCnt p ∂ν := by
      rw [← lintegral_congr_ae hae_cnt, lintegral_commonCount π hπ_nn hπ_sum hW_sum]
    change ENNReal.ofReal (overlapSum π) =
      ∫⁻ p, ∑' σ : List Seg, (segEvent σ).indicator (fun _ ↦ (σ.length : ℝ≥0∞) + 1) p ∂ν at hcnt
    rw [lintegral_tsum fun σ ↦
      (measurable_const.indicator (measurableSet_segEvent σ)).aemeasurable] at hcnt
    simp_rw [show ∀ σ : List Seg,
        ∫⁻ p, (segEvent σ).indicator (fun _ ↦ (σ.length : ℝ≥0∞) + 1) p ∂ν =
          (((σ.length : ℝ≥0∞) + 1) * ∏ j : Fin σ.length, segProb π σ[j]) * q_never from fun σ ↦ by
      rw [lintegral_indicator_const (measurableSet_segEvent σ),
        twoPathMeasure_segEvent π hπ_nn hπ_sum σ, mul_assoc],
      ENNReal.tsum_mul_right,
      tsum_list_weighted_ennreal (fun k ↦ (k : ℝ≥0∞) + 1) (segProb π)] at hcnt
    have hss := hasSum_succ_mul_pow_of_lt_one hρ0 hρ_lt_real
    have hsum_k : ∑' k : ℕ, ((k : ℝ≥0∞) + 1) * ρ_enn ^ k = ENNReal.ofReal ((1 - ρ)⁻¹ ^ 2) := by
      rw [show (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1) * ρ_enn ^ k) =
          fun k : ℕ ↦ ENNReal.ofReal (((k : ℝ) + 1) * ρ ^ k) from funext fun k ↦ by
        rw [hρ_enn, ← ENNReal.ofReal_pow hρ0 k, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
          ← ENNReal.ofReal_mul (by positivity)],
        ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hss.summable, hss.tsum_eq]
    change ENNReal.ofReal (overlapSum π) =
      (∑' k : ℕ, ((k : ℝ≥0∞) + 1) * ρ_enn ^ k) * q_never at hcnt
    rw [hsum_k, hq_eq_sub, ← ENNReal.ofReal_mul (sq_nonneg _),
      show (1 - ρ)⁻¹ ^ 2 * (1 - ρ) = (1 - ρ)⁻¹ by field_simp [sub_ne_zero.mpr hρ_lt_real.ne'],
      ENNReal.ofReal_eq_ofReal_iff (overlapSum_nonneg π)
        (inv_nonneg.mpr (sub_nonneg.mpr hρ_lt_real.le))] at hcnt
    exact hcnt
  let S_real := ∑' r : ℕ+, π r ^ 2 * (1 / q r - 1)
  have hS_nn : 0 ≤ S_real := tsum_nonneg fun r ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_one_div (hq0 r) (hq1 r)))
  let m_seg : Seg → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (1 / g) * (ENNReal.ofReal (segWeight q s) * segProb π s)
  have hm_sum : ∑' s : Seg, m_seg s = ENNReal.ofReal ((ρ + S_real) / g) := by
    have hsplit : ∀ s : Seg, ENNReal.ofReal (segWeight q s) * segProb π s =
        segProb π s + segExcess q π s := fun s ↦ by
      by_cases hs : s.1.1.length = 1 ∧ s.1.2.length = 1
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hs.1
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hs.2
        have hab : a = b := PNat.eq <| by
          have := s.2.2.2.1; rw [ha, hb] at this; simpa [listSum] using this
        subst hab
        rw [segWeight, ite_eq_left hs, segExcess, ite_eq_left hs,
          show (⟨listSum s.1.1, listSum_pos_of_ne_nil s.2.1⟩ : ℕ+) = a from PNat.eq <| by
            change listSum s.1.1 = (a : ℕ); rw [ha]; simp [listSum],
          show segProb π s = ENNReal.ofReal (π a ^ 2) by
            rw [segProb, ha, hb, listProd_cons, listProd_nil, mul_one, ← sq],
          ← ENNReal.ofReal_mul (div_nonneg zero_le_one (hq0 a).le),
          ← ENNReal.ofReal_add (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_one_div (hq0 a) (hq1 a))))]
        congr 1; ring
      · rw [segWeight, ite_eq_right hs, segExcess, ite_eq_right hs, ENNReal.ofReal_one, one_mul,
          add_zero]
    have hex_sum : ∑' s : Seg, segExcess q π s = ENNReal.ofReal S_real := by
      have hsupp : Function.support (segExcess q π) ⊆ Set.range oneStepSeg := fun s hs ↦ by
        rw [oneStepSeg_range_iff]; by_contra h; exact hs (ite_eq_right h)
      rw [← oneStepSeg_inj.tsum_eq hsupp]
      change ∑' r : ℕ+, segExcess q π (oneStepSeg r) = ENNReal.ofReal S_real
      rw [show (fun r : ℕ+ ↦ segExcess q π (oneStepSeg r)) =
          fun r ↦ ENNReal.ofReal (π r ^ 2 * (1 / q r - 1)) from funext fun r ↦ by
        have hlen : (oneStepSeg r).1.1.length = 1 ∧ (oneStepSeg r).1.2.length = 1 := ⟨rfl, rfl⟩
        simp only [segExcess, ite_eq_left hlen,
          show (⟨listSum (oneStepSeg r).1.1, listSum_pos_of_ne_nil (oneStepSeg r).2.1⟩ : ℕ+) = r
            from PNat.eq <| by simp [oneStepSeg, listSum]],
        ← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (one_le_one_div (hq0 r) (hq1 r)))) hS_sum]
    simp_rw [m_seg, ENNReal.tsum_mul_left, hsplit, tsum_add, hex_sum,
      show ∑' s : Seg, segProb π s = ρ_enn from rfl, hρ_enn, ← ENNReal.ofReal_add hρ0 hS_nn,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_one hg0.le), one_div_mul_eq_div]
  have hm_lt1 : (ρ + S_real) / g < 1 := by
    have hW_pos : 0 < overlapSum π := by linarith [one_le_overlapSum hW_sum]
    have hdiv := (lt_div_iff₀' hW_pos).mpr (by linarith : overlapSum π * (1 - g + S_real) < 1)
    rw [div_eq_mul_inv, mul_comm, show (overlapSum π)⁻¹ = 1 - ρ by rw [hW_eq, inv_inv]] at hdiv
    exact (div_lt_one hg0).mpr (by linarith)
  change ∫⁻ p, ∑' σ : List Seg, (segEvent σ).indicator
      (fun _ ↦ ENNReal.ofReal (1 / g) ^ (σ.length + 1) *
        ∏ j : Fin σ.length, ENNReal.ofReal (segWeight q σ[j])) p ∂ν = _
  rw [lintegral_tsum fun σ ↦
    (measurable_const.indicator (measurableSet_segEvent σ)).aemeasurable]
  simp_rw [show ∀ σ : List Seg, ∫⁻ p, (segEvent σ).indicator (fun _ ↦ ENNReal.ofReal (1 / g) ^
      (σ.length + 1) * ∏ j : Fin σ.length, ENNReal.ofReal (segWeight q σ[j])) p ∂ν =
      (ENNReal.ofReal (1 / g) * q_never) * ∏ j : Fin σ.length, m_seg σ[j] from fun σ ↦ by
    rw [lintegral_indicator_const (measurableSet_segEvent σ),
      twoPathMeasure_segEvent π hπ_nn hπ_sum σ]
    simp only [m_seg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, pow_succ']; ring,
    ENNReal.tsum_mul_left, tsum_list_prod_ennreal, hm_sum,
    hgeom_sum (div_nonneg (add_nonneg hρ0 hS_nn) hg0.le) hm_lt1, hq_eq_sub,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one hg0.le),
    ← ENNReal.ofReal_mul
      (mul_nonneg (div_nonneg zero_le_one hg0.le) (sub_nonneg.mpr hρ_lt_real.le))]
  congr 1
  have hW_inv : 1 - ρ = (overlapSum π)⁻¹ := by rw [hW_eq, inv_inv]
  have hρ_eq : ρ = 1 - 1 / overlapSum π := by rw [one_div, ← hW_inv]; ring
  have hW_ne : overlapSum π ≠ 0 := by linarith [one_le_overlapSum hW_sum]
  have hden :
      1 - (ρ + S_real) / g = (1 - overlapSum π * ((1 - g) + S_real)) / (overlapSum π * g) := by
    rw [hρ_eq]; field_simp [hW_ne, hg0.ne']; ring
  change (1 / g) * (1 - ρ) * (1 - (ρ + S_real) / g)⁻¹ = 1 / (1 - overlapSum π * ((1 - g) + S_real))
  rw [hW_inv, hden, inv_div]; field_simp [hW_ne, hg0.ne', hPos.ne']

private lemma infPathPos_of_mem_pathSpaceCyl {γ : ℕ → ℕ+} {n : ℕ} {r : Fin n → ℕ+}
    (hγ : γ ∈ pathSpaceCyl r) {m : ℕ} (hm : m ≤ n) :
    infPathPos γ m = natPathPos r ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsucc : (⟨m, hm⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
    have hcast : (⟨m, hm⟩ : Fin n).castSucc = ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩ := rfl
    rw [infPathPos_succ, ih (Nat.le_of_lt hm), ← hsucc, natPathPos_succ r ⟨m, hm⟩, hcast,
      hγ ⟨m, hm⟩]

private def segBond (σ : List Seg) (j : Fin σ.length) : NatBond :=
  ⟨(segCumSite σ j.1, segCumSite σ (j.1 + 1)), segCumSite_strictMono σ (Nat.lt_succ_self j.1) j.2⟩

private lemma segPair_bound_of_mem_cyl_segEvent {σ : List Seg} {n : ℕ} {r₁ r₂ : Fin n → ℕ+}
    {p : (ℕ → ℕ+) × (ℕ → ℕ+)} (hp₁ : p.1 ∈ pathSpaceCyl r₁) (hp₂ : p.2 ∈ pathSpaceCyl r₂)
    (hpσ : p ∈ segEvent σ) {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r) (hq1 : ∀ r, q r ≤ 1) :
    ENNReal.ofReal (1 / g) ^ (natSites r₁ ∩ natSites r₂).card *
        (∏ e ∈ natBonds r₁ ∩ natBonds r₂, ENNReal.ofReal (1 / q (natBondLen e))) ≤
      ENNReal.ofReal (1 / g) ^ (σ.length + 1) *
        ∏ j : Fin σ.length, ENNReal.ofReal (segWeight q σ[j]) := by
  classical
  have hS_sub : natSites r₁ ∩ natSites r₂ ⊆ (Finset.range (σ.length + 1)).image (segCumSite σ) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    rcases Finset.mem_image.mp (natSites_def r₁ ▸ h1) with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp (natSites_def r₂ ▸ h2) with ⟨j₂, _, h2eq⟩
    have hv₁ : visitsSite p.1 (natPathPos r₁ j₁) :=
      ⟨j₁.1, infPathPos_of_mem_pathSpaceCyl hp₁ (Nat.le_of_lt_succ j₁.2)⟩
    have hv₂ : visitsSite p.2 (natPathPos r₁ j₁) :=
      ⟨j₂.1, (infPathPos_of_mem_pathSpaceCyl hp₂ (Nat.le_of_lt_succ j₂.2)).trans h2eq⟩
    obtain ⟨j, hj, hj_eq⟩ := (commonSites_segEvent hpσ _).mp ⟨hv₁, hv₂⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hj_eq.symm⟩
  have hS_card : (natSites r₁ ∩ natSites r₂).card ≤ σ.length + 1 :=
    (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans (by simp))
  have h1le_g : 1 ≤ ENNReal.ofReal (1 / g) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_one_div hg0 hg1)
  have hpow : ENNReal.ofReal (1 / g) ^ (natSites r₁ ∩ natSites r₂).card ≤
      ENNReal.ofReal (1 / g) ^ (σ.length + 1) := pow_le_pow_right₀ h1le_g hS_card
  let T : Finset (Fin σ.length) :=
    Finset.univ.filter fun j ↦ segBond σ j ∈ natBonds r₁ ∩ natBonds r₂
  have hinj : Function.Injective (segBond σ) := fun j₁ j₂ h ↦ by
    have h1 : segCumSite σ j₁.1 = segCumSite σ j₂.1 := congrArg (fun e : NatBond ↦ e.1.1) h
    exact Fin.ext (segCumSite_injective σ (Nat.le_of_lt j₁.2) (Nat.le_of_lt j₂.2) h1)
  have hstep : ∀ {r : Fin n → ℕ+} {γ : ℕ → ℕ+} (hγ : γ ∈ pathSpaceCyl r) {e : NatBond},
      e ∈ natBonds r → isStepBond γ e.1.1 e.1.2 := fun {r γ} hγ {e} he ↦ by
    rcases Finset.mem_image.mp (natBonds_def r ▸ he) with ⟨k, _, hk⟩
    exact ⟨k.1, (infPathPos_of_mem_pathSpaceCyl hγ k.isLt.le).trans
        (congrArg (fun b : NatBond ↦ b.1.1) hk),
      (infPathPos_of_mem_pathSpaceCyl hγ k.isLt).trans (congrArg (fun b : NatBond ↦ b.1.2) hk)⟩
  have hT_eq : T.image (segBond σ) = natBonds r₁ ∩ natBonds r₂ := by
    ext e; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun he ↦ ?_⟩
    rcases Finset.mem_inter.mp he with ⟨h1, h2⟩
    obtain ⟨j, hj, ha, hb, _, _, _⟩ :=
      sharedBond_of_segEvent hpσ e.2 (hstep hp₁ h1) (hstep hp₂ h2)
    have heq : segBond σ ⟨j, hj⟩ = e := Subtype.ext (Prod.ext ha.symm hb.symm)
    exact ⟨⟨j, hj⟩, heq ▸ he, heq⟩
  have hB_eq : (∏ e ∈ natBonds r₁ ∩ natBonds r₂, ENNReal.ofReal (1 / q (natBondLen e))) =
      ∏ j ∈ T, ENNReal.ofReal (segWeight q σ[j]) := by
    rw [← hT_eq, Finset.prod_image (fun j₁ _ j₂ _ h ↦ hinj h)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_inter.mp (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    obtain ⟨j', hj', ha, _, hl1, hl2, hsub⟩ :=
      sharedBond_of_segEvent hpσ (segBond σ j).2 (hstep hp₁ h1) (hstep hp₂ h2)
    have hj_eq : j' = j.1 := segCumSite_injective σ hj'.le j.2.le ha.symm
    subst hj_eq
    have hlen : natBondLen (segBond σ j) =
        ⟨listSum σ[j.1].1.1, listSum_pos_of_ne_nil σ[j.1].2.1⟩ := PNat.eq <| by
      rw [natBondLen_coe]; exact hsub
    simp only [Fin.getElem_fin] at hl1 hl2 hlen ⊢
    rw [segWeight, ite_eq_left ⟨hl1, hl2⟩, hlen]
  have hB_le : (∏ j ∈ T, ENNReal.ofReal (segWeight q σ[j])) ≤
      ∏ j : Fin σ.length, ENNReal.ofReal (segWeight q σ[j]) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ T) fun j _ _ ↦ by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_segWeight hq0 hq1 _)
  exact mul_le_mul' hpow (hB_eq.le.trans hB_le)

/-- Bounding the cylinder-pair shared-site and shared-bond overlap weight by the integral of
`segPairWeight g q` over `pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂`. -/
theorem natSites_natBonds_prod_le_lintegral_segPairWeight
    {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    {q : ℕ+ → ℝ} (hq0 : ∀ r, 0 < q r) (hq1 : ∀ r, q r ≤ 1)
    {π : ℕ+ → ℝ} (hπ_nn : ∀ r, 0 ≤ π r) (hπ_sum : HasSum π 1)
    (hW_sum : Summable (fun x : ℕ ↦ renewalSeq π x ^ 2))
    {n : ℕ} (r₁ r₂ : Fin n → ℕ+) :
    twoPathMeasure π hπ_nn hπ_sum (pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂) *
        (ENNReal.ofReal (1 / g) ^ (natSites r₁ ∩ natSites r₂).card *
          ∏ e ∈ natBonds r₁ ∩ natBonds r₂, ENNReal.ofReal (1 / q (natBondLen e))) ≤
      ∫⁻ q' in pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂,
        segPairWeight g q q' ∂twoPathMeasure π hπ_nn hπ_sum := by
  let ν := twoPathMeasure π hπ_nn hπ_sum
  change ν (pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂) * _ ≤
    ∫⁻ q' in pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂, segPairWeight g q q' ∂ν
  rw [mul_comm (ν (pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂)),
    ← setLIntegral_const (pathSpaceCyl r₁ ×ˢ pathSpaceCyl r₂)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_iff.mpr ((prob_compl_eq_zero_iff
      (.iUnion measurableSet_segEvent)).mpr
      (twoPathMeasure_iUnion_segEvent_eq_one π hπ_nn hπ_sum hW_sum))),
    ae_restrict_mem ((measurableSet_pathSpaceCyl r₁).prod (measurableSet_pathSpaceCyl r₂))]
    with q' hq'_seg ⟨hq'1, hq'2⟩
  obtain ⟨σ, hq'σ⟩ := Set.mem_iUnion.mp hq'_seg
  refine (segPair_bound_of_mem_cyl_segEvent hq'1 hq'2 hq'σ hg0 hg1 hq0 hq1).trans ?_
  have hmem : q' ∈ segEvent σ := hq'σ
  rw [segPairWeight]
  exact le_trans (by simp [hmem]) (le_tsum _ σ)

end MinimalSegmentsAndPairWeight

end Papers.arxiv_2610_11872
