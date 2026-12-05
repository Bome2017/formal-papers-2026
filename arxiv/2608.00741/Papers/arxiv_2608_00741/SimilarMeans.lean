module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Convex.Function

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Testing Similar Means: Distributional Geometry and Extremal Means

This module formalizes the classical distributional definitions and structural lemmas from
Section 2 (`Preliminaries`) of Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"*
(`arXiv:2608.00741`):

- Section 2.1 (`Notations`): the $\ell_\alpha$ and $\ell_1$ distances on distributions over
  $\{0, \ldots, n\}$, the mean $\mu(D)$, $\gamma$-similar means, $\epsilon$-farness, and the
  minimum $\ell_1$ distance $d_1(D, z)$ to a distribution of mean $z$.
- Definition 2.1 (`def: extremal mean`): the extremal feasible means $\mu_\beta^>(D)$ and
  $\mu_\beta^<(D)$.
- Lemma 2.2 (`lem: distance sum`): variational characterization
  $\mu_\beta^>(D) = \sup\{\mu(D') : \|D' - D\|_1 \le \beta\}$ and
  $\mu_\beta^<(D) = \inf\{\mu(D') : \|D' - D\|_1 \le \beta\}$.
- Lemma 2.3 (`lem: property of far from`, Lemma 2 of Levi–Ron–Rubinfeld 2014): separating interval
  $[x, y] \subseteq [0, n]$ of length $\gamma n$ for $\epsilon$-far collections.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators NNReal ENNReal
open Cslib.Probability.PMF

/-! ### Distributions on `{0, ..., n}`, Distances, and Means -/

/-- The $\ell_\alpha$ distance between two probability distributions over `{0, ..., n}`
(Section 2.1 of `arXiv:2608.00741`). -/
noncomputable def lpDist {n : ℕ} (α : ℝ) (D₁ D₂ : PMF (Fin (n + 1))) : ℝ :=
  (∑ j : Fin (n + 1), |(D₁ j).toReal - (D₂ j).toReal| ^ α) ^ (1 / α)

/-- The $\ell_1$ distance $\|D_1 - D_2\|_1 = \sum_{j=0}^n |D_1(j) - D_2(j)|$ between two
probability distributions over `{0, ..., n}` (Section 2.1 of `arXiv:2608.00741`). -/
noncomputable def l1Dist {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) : ℝ :=
  ∑ j : Fin (n + 1), |(D₁ j).toReal - (D₂ j).toReal|

/-- Explicit sum formula for `l1Dist`. -/
theorem l1Dist_eq {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    l1Dist D₁ D₂ = ∑ j : Fin (n + 1), |(D₁ j).toReal - (D₂ j).toReal| := by rfl

/-- The $\ell_1$ distance coincides with `lpDist 1`. -/
theorem lpDist_one {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    lpDist 1 D₁ D₂ = l1Dist D₁ D₂ := by
  simp [lpDist, l1Dist]

/-- The $\ell_1$ distance is twice the Cslib statistical (total variation) distance `dist`. -/
theorem l1Dist_eq_two_mul_dist {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    l1Dist D₁ D₂ = 2 * dist D₁ D₂ := by
  rw [Cslib.Probability.PMF.dist_eq, l1Dist]
  ring

/-- Nonnegativity of the $\ell_1$ distance. -/
theorem l1Dist_nonneg {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) : 0 ≤ l1Dist D₁ D₂ := by
  rw [l1Dist_eq_two_mul_dist]
  exact mul_nonneg (by norm_num) dist_nonneg

/-- Symmetry of the $\ell_1$ distance. -/
theorem l1Dist_comm {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) : l1Dist D₁ D₂ = l1Dist D₂ D₁ := by
  rw [l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist, dist_comm]

/-- Self-distance is zero. -/
@[simp]
theorem l1Dist_self {n : ℕ} (D : PMF (Fin (n + 1))) : l1Dist D D = 0 := by
  rw [l1Dist_eq_two_mul_dist, dist_self, mul_zero]

/-- Upper bound $\|D_1 - D_2\|_1 \le 2$. -/
theorem l1Dist_le_two {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) : l1Dist D₁ D₂ ≤ 2 := by
  rw [l1Dist_eq_two_mul_dist]
  linarith [Cslib.Probability.PMF.dist_le_one D₁ D₂]

/-- Triangle inequality for the $\ell_1$ distance. -/
theorem l1Dist_triangle {n : ℕ} (D₁ D₂ D₃ : PMF (Fin (n + 1))) :
    l1Dist D₁ D₃ ≤ l1Dist D₁ D₂ + l1Dist D₂ D₃ := by
  rw [l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist, l1Dist_eq_two_mul_dist]
  linarith [dist_triangle D₁ D₂ D₃]

/-- Two distributions have $\ell_1$ distance zero iff they are equal. -/
theorem l1Dist_eq_zero_iff {n : ℕ} {D₁ D₂ : PMF (Fin (n + 1))} :
    l1Dist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  rw [l1Dist_eq_two_mul_dist]
  constructor
  · intro h
    have hd : dist D₁ D₂ = 0 := by linarith
    exact dist_eq_zero.mp hd
  · rintro rfl
    simp

/-- The mean $\mu(D) = \sum_{j=0}^n j \cdot D(j)$ of a distribution over `{0, ..., n}`
(Section 2.1 of `arXiv:2608.00741`). -/
noncomputable def distMean {n : ℕ} (D : PMF (Fin (n + 1))) : ℝ :=
  ∑ j : Fin (n + 1), (j.1 : ℝ) * (D j).toReal

/-- Explicit sum formula for `distMean`. -/
theorem distMean_eq {n : ℕ} (D : PMF (Fin (n + 1))) :
    distMean D = ∑ j : Fin (n + 1), (j.1 : ℝ) * (D j).toReal := by rfl

/-- The mean of a distribution on `{0, ..., n}` is nonnegative. -/
theorem distMean_nonneg {n : ℕ} (D : PMF (Fin (n + 1))) : 0 ≤ distMean D :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg j.1) ENNReal.toReal_nonneg

/-- The mean of a distribution on `{0, ..., n}` is at most `n`. -/
theorem distMean_le {n : ℕ} (D : PMF (Fin (n + 1))) : distMean D ≤ n := by
  calc distMean D
      = ∑ j : Fin (n + 1), (j.1 : ℝ) * (D j).toReal := rfl
    _ ≤ ∑ j : Fin (n + 1), (n : ℝ) * (D j).toReal := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2))
          ENNReal.toReal_nonneg
    _ = (n : ℝ) * ∑ j : Fin (n + 1), (D j).toReal := by rw [← Finset.mul_sum]
    _ = n := by rw [Cslib.Probability.PMF.sum_toReal, mul_one]

/-- The mean of a Dirac mass at `j` is `j`. -/
@[simp]
theorem distMean_pure {n : ℕ} (j : Fin (n + 1)) : distMean (PMF.pure j) = j.1 := by
  classical
  simp only [distMean, PMF.pure_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Construct a `PMF` on a finite type from real nonnegative weights summing to `1`. -/
noncomputable def pmfOfWeights {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw a), hsum, ENNReal.ofReal_one])

/-- Evaluating `pmfOfWeights` recovers the original real weight. -/
theorem pmfOfWeights_toReal {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) (a : α) :
    (pmfOfWeights w hw hsum a).toReal = w a := by
  simp [pmfOfWeights, ENNReal.toReal_ofReal (hw a)]

/-- Convex combination of two distributions with weight `t ∈ [0, 1]` on `D₂`. -/
noncomputable def convexCombPMF {α : Type*} [Fintype α] (D₁ D₂ : PMF α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : PMF α :=
  pmfOfWeights (fun a ↦ (1 - t) * (D₁ a).toReal + t * (D₂ a).toReal)
    (fun a ↦ add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
      (mul_nonneg ht0 ENNReal.toReal_nonneg))
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Cslib.Probability.PMF.sum_toReal, Cslib.Probability.PMF.sum_toReal]
      ring)

/-- Probability mass of a convex combination. -/
theorem convexCombPMF_toReal {α : Type*} [Fintype α] (D₁ D₂ : PMF α)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : α) :
    (convexCombPMF D₁ D₂ t ht0 ht1 a).toReal =
      (1 - t) * (D₁ a).toReal + t * (D₂ a).toReal :=
  pmfOfWeights_toReal _ _ a

/-- The mean is affine under convex combinations. -/
theorem distMean_convexCombPMF {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    distMean (convexCombPMF D₁ D₂ t ht0 ht1) =
      (1 - t) * distMean D₁ + t * distMean D₂ := by
  simp only [distMean, convexCombPMF_toReal]
  calc ∑ j : Fin (n + 1), (j.1 : ℝ) * ((1 - t) * (D₁ j).toReal + t * (D₂ j).toReal)
      = ∑ j : Fin (n + 1), ((1 - t) * ((j.1 : ℝ) * (D₁ j).toReal) +
          t * ((j.1 : ℝ) * (D₂ j).toReal)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = (1 - t) * ∑ j : Fin (n + 1), (j.1 : ℝ) * (D₁ j).toReal +
          t * ∑ j : Fin (n + 1), (j.1 : ℝ) * (D₂ j).toReal := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Every value `z ∈ [0, n]` is the mean of a distribution supported on `{0, n}`. -/
theorem exists_pmf_distMean_eq {n : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hzn : z ≤ n) :
    ∃ D : PMF (Fin (n + 1)), distMean D = z := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · refine ⟨PMF.pure 0, ?_⟩
    have hz : z = 0 := le_antisymm (by simpa using hzn) hz0
    simp [hz]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ht0 : 0 ≤ z / n := div_nonneg hz0 hn'.le
    have ht1 : z / n ≤ 1 := (div_le_one hn').mpr hzn
    refine ⟨convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) (z / n) ht0 ht1, ?_⟩
    rw [distMean_convexCombPMF, distMean_pure, distMean_pure]
    simp [div_mul_cancel₀ _ hn'.ne']

/-- Mirror distribution obtained by reversing `{0, ..., n}` via `j ↦ n - j`. -/
noncomputable def revDist {n : ℕ} (D : PMF (Fin (n + 1))) : PMF (Fin (n + 1)) :=
  D.map Fin.rev

/-- Evaluating the mirror distribution `revDist D` at `j`. -/
theorem revDist_apply {n : ℕ} (D : PMF (Fin (n + 1))) (j : Fin (n + 1)) :
    revDist D j = D j.rev := by
  classical
  simp only [revDist, PMF.map_apply]
  rw [tsum_eq_single j.rev]
  · simp
  · intro k hk
    have : j ≠ k.rev := by
      intro h
      apply hk
      rw [h, Fin.rev_rev]
    simp [this]

/-- Mirroring is an involution on distributions. -/
@[simp]
theorem revDist_revDist {n : ℕ} (D : PMF (Fin (n + 1))) : revDist (revDist D) = D := by
  ext j
  simp [revDist_apply]

/-- Mirroring preserves $\ell_1$ distance. -/
theorem l1Dist_revDist {n : ℕ} (D₁ D₂ : PMF (Fin (n + 1))) :
    l1Dist (revDist D₁) (revDist D₂) = l1Dist D₁ D₂ := by
  simp only [l1Dist, revDist_apply]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ ↦ rfl)

/-- The mean of the mirror distribution is `n - μ(D)`. -/
theorem distMean_revDist {n : ℕ} (D : PMF (Fin (n + 1))) :
    distMean (revDist D) = (n : ℝ) - distMean D := by
  simp only [distMean, revDist_apply]
  rw [Fintype.sum_equiv Fin.revPerm _ (fun j ↦ ((n - j.1 : ℕ) : ℝ) * (D j).toReal)]
  · calc ∑ j : Fin (n + 1), ((n - j.1 : ℕ) : ℝ) * (D j).toReal
        = ∑ j : Fin (n + 1), ((n : ℝ) * (D j).toReal - (j.1 : ℝ) * (D j).toReal) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.cast_sub (Nat.lt_succ_iff.mp j.2)]
          ring
      _ = (n : ℝ) * ∑ j : Fin (n + 1), (D j).toReal -
            ∑ j : Fin (n + 1), (j.1 : ℝ) * (D j).toReal := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (n : ℝ) - ∑ j : Fin (n + 1), (j.1 : ℝ) * (D j).toReal := by
          rw [Cslib.Probability.PMF.sum_toReal, mul_one]
  · intro j
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega

/-! ### $\gamma$-Similar Means and $\epsilon$-Farness -/

/-- A collection $\mathcal{D} = (D_1, \dots, D_m)$ has $\gamma$-similar means if there exists an
interval $[a, b] \subseteq \mathbb{R}$ of length at most $\gamma n$ containing every $\mu(D_i)$
(Section 1 of `arXiv:2608.00741`). -/
def HasSimilarMeans {m n : ℕ} (γ : ℝ) (𝒟 : Fin m → PMF (Fin (n + 1))) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b - a ≤ γ * (n : ℝ) ∧ ∀ i : Fin m, distMean (𝒟 i) ∈ Set.Icc a b

/-- A collection $\mathcal{D}$ is $\epsilon$-far from having $\gamma$-similar means if every
collection $\mathcal{D}^*$ with $\gamma$-similar means satisfies
$\frac{1}{m} \sum_{i=1}^m \|D_i - D_i^*\|_1 > \epsilon$ (Section 1 of `arXiv:2608.00741`). -/
def IsFarFromSimilarMeans {m n : ℕ} (γ ε : ℝ) (𝒟 : Fin m → PMF (Fin (n + 1))) : Prop :=
  ∀ 𝒟' : Fin m → PMF (Fin (n + 1)), HasSimilarMeans γ 𝒟' →
    (1 / (m : ℝ)) * ∑ i : Fin m, l1Dist (𝒟 i) (𝒟' i) > ε

/-- Unfolded characterization of `HasSimilarMeans`. -/
theorem hasSimilarMeans_iff {m n : ℕ} {γ : ℝ} {𝒟 : Fin m → PMF (Fin (n + 1))} :
    HasSimilarMeans γ 𝒟 ↔
      ∃ a b : ℝ, a ≤ b ∧ b - a ≤ γ * (n : ℝ) ∧ ∀ i : Fin m, distMean (𝒟 i) ∈ Set.Icc a b := by
  rfl

/-- Unfolded characterization of `IsFarFromSimilarMeans`. -/
theorem isFarFromSimilarMeans_iff {m n : ℕ} {γ ε : ℝ} {𝒟 : Fin m → PMF (Fin (n + 1))} :
    IsFarFromSimilarMeans γ ε 𝒟 ↔
      ∀ 𝒟' : Fin m → PMF (Fin (n + 1)), HasSimilarMeans γ 𝒟' →
        (1 / (m : ℝ)) * ∑ i : Fin m, l1Dist (𝒟 i) (𝒟' i) > ε := by
  rfl

/-- Equivalent pairwise characterization of $\gamma$-similar means for nonempty collections. -/
theorem hasSimilarMeans_iff_diff_le {m n : ℕ} [Nonempty (Fin m)] {γ : ℝ}
    {𝒟 : Fin m → PMF (Fin (n + 1))} :
    HasSimilarMeans γ 𝒟 ↔ ∀ i j : Fin m, distMean (𝒟 i) - distMean (𝒟 j) ≤ γ * (n : ℝ) := by
  constructor
  · rintro ⟨a, b, _, hlen, hmem⟩ i j
    have hi := hmem i
    have hj := hmem j
    linarith [hi.2, hj.1]
  · intro hdiff
    obtain ⟨i_min, _, hi_min⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ distMean (𝒟 i)) Finset.univ_nonempty
    obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ distMean (𝒟 i)) Finset.univ_nonempty
    refine ⟨distMean (𝒟 i_min), distMean (𝒟 i_max),
      hi_min i_max (Finset.mem_univ _), hdiff i_max i_min, fun i ↦ ?_⟩
    exact ⟨hi_min i (Finset.mem_univ _), hi_max i (Finset.mem_univ _)⟩

/-! ### Minimum $\ell_1$ Distance to Mean $z$: Compactness, Convexity, and Continuity -/

/-- The minimum $\ell_1$ distance $d_1(D, z) = \inf_{D' : \mu(D') = z} \|D - D'\|_1$
from `D` to a distribution with mean `z` (Section 2.1 of `arXiv:2608.00741`). -/
noncomputable def minL1ToMean {n : ℕ} (D : PMF (Fin (n + 1))) (z : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ D' : PMF (Fin (n + 1)), distMean D' = z ∧ r = l1Dist D D' }

/-- The real probability simplex of distributions on `Fin (n + 1)` with fixed mean `z` is
compact. -/
private lemma isCompact_simplex_with_mean (n : ℕ) (z : ℝ) :
    IsCompact { w : Fin (n + 1) → ℝ |
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∑ j : Fin (n + 1), (j.1 : ℝ) * w j = z) } := by
  have hsub : { w : Fin (n + 1) → ℝ |
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∑ j : Fin (n + 1), (j.1 : ℝ) * w j = z) } ⊆
      Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    intro w ⟨hnn, hsum, _⟩ j _
    refine ⟨hnn j, ?_⟩
    calc w j ≤ ∑ k : Fin (n + 1), w k :=
          Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)
      _ = 1 := hsum
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed { w : Fin (n + 1) → ℝ | ∀ j, 0 ≤ w j } := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun j : Fin (n + 1) ↦ isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed { w : Fin (n + 1) → ℝ | ∑ j, w j = 1 } :=
    isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const
  have h3 : IsClosed { w : Fin (n + 1) → ℝ | ∑ j : Fin (n + 1), (j.1 : ℝ) * w j = z } :=
    isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j))
      continuous_const
  exact h1.inter (h2.inter h3)

/-- The infimum defining `minL1ToMean D z` is attained for every `z ∈ [0, n]`. -/
theorem exists_pmf_distMean_eq_and_l1Dist_eq {n : ℕ} (D : PMF (Fin (n + 1))) {z : ℝ}
    (hz0 : 0 ≤ z) (hzn : z ≤ n) :
    ∃ D' : PMF (Fin (n + 1)), distMean D' = z ∧ l1Dist D D' = minL1ToMean D z := by
  let S : Set (Fin (n + 1) → ℝ) :=
    { w | (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∑ j : Fin (n + 1), (j.1 : ℝ) * w j = z) }
  obtain ⟨D₀, hD₀⟩ := exists_pmf_distMean_eq (n := n) hz0 hzn
  have hSne : S.Nonempty := ⟨fun j ↦ (D₀ j).toReal,
    fun _ ↦ ENNReal.toReal_nonneg, Cslib.Probability.PMF.sum_toReal D₀, hD₀⟩
  let f : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ ∑ j : Fin (n + 1), |(D j).toReal - w j|
  have hf : ContinuousOn f S :=
    (continuous_finsetSum _ fun j _ ↦
      (continuous_const.sub (continuous_apply j)).abs).continuousOn
  obtain ⟨w, hwS, hwmin⟩ := (isCompact_simplex_with_mean n z).exists_isMinOn hSne hf
  refine ⟨pmfOfWeights w hwS.1 hwS.2.1, ?_, ?_⟩
  · simpa [distMean, pmfOfWeights_toReal] using hwS.2.2
  · apply le_antisymm
    · apply le_csInf
      · exact ⟨l1Dist D D₀, D₀, hD₀, rfl⟩
      · rintro r ⟨D₁, hD₁, rfl⟩
        have hD₁S : (fun j ↦ (D₁ j).toReal) ∈ S :=
          ⟨fun _ ↦ ENNReal.toReal_nonneg, Cslib.Probability.PMF.sum_toReal D₁, hD₁⟩
        have hle := hwmin hD₁S
        simpa [f, l1Dist, pmfOfWeights_toReal] using hle
    · apply csInf_le
      · exact ⟨0, by rintro r ⟨D₁, _, rfl⟩; exact l1Dist_nonneg D D₁⟩
      · refine ⟨pmfOfWeights w hwS.1 hwS.2.1, ?_, rfl⟩
        simpa [distMean, pmfOfWeights_toReal] using hwS.2.2

/-- Upper bound on `minL1ToMean D z` from any distribution with mean `z`. -/
theorem minL1ToMean_le_of_distMean {n : ℕ} (D D' : PMF (Fin (n + 1))) :
    minL1ToMean D (distMean D') ≤ l1Dist D D' := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨D₁, _, rfl⟩; exact l1Dist_nonneg D D₁⟩
  · exact ⟨D', rfl, rfl⟩

/-- Nonnegativity of `minL1ToMean D z`. -/
theorem minL1ToMean_nonneg {n : ℕ} (D : PMF (Fin (n + 1))) (z : ℝ) :
    0 ≤ minL1ToMean D z := by
  apply Real.sInf_nonneg
  rintro r ⟨D', _, rfl⟩
  exact l1Dist_nonneg D D'

/-- For `z ∈ [0, n]`, `minL1ToMean D z ≤ 2`. -/
theorem minL1ToMean_le_two {n : ℕ} (D : PMF (Fin (n + 1))) {z : ℝ}
    (hz0 : 0 ≤ z) (hzn : z ≤ n) : minL1ToMean D z ≤ 2 := by
  obtain ⟨D', hD', hEq⟩ := exists_pmf_distMean_eq_and_l1Dist_eq D hz0 hzn
  rw [← hEq]
  exact l1Dist_le_two D D'

/-- At the distribution's own mean, `d_1(D, μ(D)) = 0`. -/
@[simp]
theorem minL1ToMean_self {n : ℕ} (D : PMF (Fin (n + 1))) :
    minL1ToMean D (distMean D) = 0 :=
  le_antisymm (by simpa using minL1ToMean_le_of_distMean D D) (minL1ToMean_nonneg D _)

/-- For `z ∈ [0, n]` different from `μ(D)`, `d_1(D, z) > 0`. -/
theorem minL1ToMean_pos_of_ne {n : ℕ} (D : PMF (Fin (n + 1))) {z : ℝ}
    (hz0 : 0 ≤ z) (hzn : z ≤ n) (hne : z ≠ distMean D) :
    0 < minL1ToMean D z := by
  obtain ⟨D', hD', hEq⟩ := exists_pmf_distMean_eq_and_l1Dist_eq D hz0 hzn
  rw [← hEq]
  refine lt_of_le_of_ne (l1Dist_nonneg D D') ?_
  intro h0
  have hDD' : D = D' := l1Dist_eq_zero_iff.mp h0.symm
  exact hne (hD' ▸ congrArg distMean hDD'.symm)

/-- Symmetry of `minL1ToMean` under mirror reversal `j ↦ n - j`. -/
theorem minL1ToMean_revDist {n : ℕ} (D : PMF (Fin (n + 1))) (z : ℝ) :
    minL1ToMean (revDist D) ((n : ℝ) - z) = minL1ToMean D z := by
  simp only [minL1ToMean]
  congr 1
  ext r
  constructor
  · rintro ⟨D', hD', rfl⟩
    refine ⟨revDist D', ?_, ?_⟩
    · rw [distMean_revDist, hD']; ring
    · rw [← l1Dist_revDist (revDist D) D', revDist_revDist]
  · rintro ⟨D', hD', rfl⟩
    refine ⟨revDist D', ?_, ?_⟩
    · rw [distMean_revDist, hD']
    · exact (l1Dist_revDist D D').symm

/-- `minL1ToMean D` is convex on `[0, n]`. -/
theorem convexOn_minL1ToMean {n : ℕ} (D : PMF (Fin (n + 1))) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) n) (minL1ToMean D) := by
  refine ⟨convex_Icc (0 : ℝ) (n : ℝ), ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨Dx, hDx, hEx⟩ := exists_pmf_distMean_eq_and_l1Dist_eq D hx.1 hx.2
  obtain ⟨Dy, hDy, hEy⟩ := exists_pmf_distMean_eq_and_l1Dist_eq D hy.1 hy.2
  have hb1 : b ≤ 1 := by linarith
  let Dcomb := convexCombPMF Dx Dy b hb hb1
  have hmean : distMean Dcomb = a * x + b * y := by
    rw [distMean_convexCombPMF, hDx, hDy]
    have ha_eq : 1 - b = a := by linarith
    rw [ha_eq]
  have hle : minL1ToMean D (a * x + b * y) ≤ l1Dist D Dcomb := by
    rw [← hmean]
    exact minL1ToMean_le_of_distMean D Dcomb
  have hdist : l1Dist D Dcomb ≤ a * l1Dist D Dx + b * l1Dist D Dy := by
    have ha_eq : 1 - b = a := by linarith
    calc l1Dist D Dcomb
        = ∑ j : Fin (n + 1), |(D j).toReal - (a * (Dx j).toReal + b * (Dy j).toReal)| := by
          simp only [l1Dist, Dcomb, convexCombPMF_toReal, ha_eq]
      _ = ∑ j : Fin (n + 1),
            |a * ((D j).toReal - (Dx j).toReal) + b * ((D j).toReal - (Dy j).toReal)| := by
          apply Finset.sum_congr rfl
          intro j _
          congr 1
          calc (D j).toReal - (a * (Dx j).toReal + b * (Dy j).toReal)
              = (a + b) * (D j).toReal - (a * (Dx j).toReal + b * (Dy j).toReal) := by
                rw [hab, one_mul]
            _ = a * ((D j).toReal - (Dx j).toReal) + b * ((D j).toReal - (Dy j).toReal) := by
                ring
      _ ≤ ∑ j : Fin (n + 1),
            (a * |(D j).toReal - (Dx j).toReal| + b * |(D j).toReal - (Dy j).toReal|) := by
          apply Finset.sum_le_sum
          intro j _
          calc |a * ((D j).toReal - (Dx j).toReal) + b * ((D j).toReal - (Dy j).toReal)|
              ≤ |a * ((D j).toReal - (Dx j).toReal)| + |b * ((D j).toReal - (Dy j).toReal)| :=
                abs_add_le _ _
            _ = a * |(D j).toReal - (Dx j).toReal| + b * |(D j).toReal - (Dy j).toReal| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * l1Dist D Dx + b * l1Dist D Dy := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, l1Dist, l1Dist]
  rw [← hEx, ← hEy]
  exact hle.trans hdist

/-- Endpoint Lipschitz bound at `0`: any distribution with mean `z` has $\ell_1$ distance at most
`2 * z` to `δ_0`. -/
private lemma l1Dist_pure_zero_le_two_mul_distMean {n : ℕ} (D : PMF (Fin (n + 1))) :
    l1Dist D (PMF.pure 0) ≤ 2 * distMean D := by
  rw [l1Dist_eq_two_mul_dist, dist_comm, Cslib.Probability.PMF.dist_pure_left]
  have h1 : 1 - (D 0).toReal ≤ distMean D := by
    have hsum : ∑ j : Fin (n + 1), (D j).toReal = 1 := Cslib.Probability.PMF.sum_toReal D
    have hsplit : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (D j).toReal = 1 - (D 0).toReal := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hsum]
    rw [← hsplit, distMean]
    calc ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (D j).toReal
        ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (j.1 : ℝ) * (D j).toReal := by
          apply Finset.sum_le_sum
          intro j hj
          have hj0 : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h))
          have h1j : (1 : ℝ) ≤ j.1 := Nat.one_le_cast.mpr hj0
          nlinarith [ENNReal.toReal_nonneg (a := D j)]
      _ ≤ ∑ j : Fin (n + 1), (j.1 : ℝ) * (D j).toReal := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          intro j _ _
          exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  linarith

/-- Endpoint bound at `0`: `|d_1(D, z) - d_1(D, 0)| ≤ 2 * z` for `z ∈ [0, n]`. -/
theorem abs_minL1ToMean_sub_zero_le {n : ℕ} (D : PMF (Fin (n + 1))) {z : ℝ}
    (hz0 : 0 ≤ z) (hzn : z ≤ n) :
    |minL1ToMean D z - minL1ToMean D 0| ≤ 2 * z := by
  obtain ⟨Dz, hDz, hEz⟩ := exists_pmf_distMean_eq_and_l1Dist_eq D hz0 hzn
  obtain ⟨D0, hD0, hE0⟩ := exists_pmf_distMean_eq_and_l1Dist_eq D le_rfl (Nat.cast_nonneg n)
  have hD0_eq : D0 = PMF.pure 0 := by
    have hle := l1Dist_pure_zero_le_two_mul_distMean D0
    rw [hD0, mul_zero] at hle
    exact l1Dist_eq_zero_iff.mp (le_antisymm hle (l1Dist_nonneg D0 _))
  have hDz0 : l1Dist Dz (PMF.pure 0) ≤ 2 * z := by
    simpa [hDz] using l1Dist_pure_zero_le_two_mul_distMean Dz
  have hupper : minL1ToMean D 0 - minL1ToMean D z ≤ 2 * z := by
    have h0le : minL1ToMean D 0 ≤ l1Dist D (PMF.pure 0) := by
      have : distMean (PMF.pure (0 : Fin (n + 1))) = 0 := by simp
      simpa [this] using minL1ToMean_le_of_distMean D (PMF.pure 0)
    have htri := l1Dist_triangle D Dz (PMF.pure 0)
    linarith
  have hlower : minL1ToMean D z - minL1ToMean D 0 ≤ 2 * z := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · have hz : z = 0 := le_antisymm (by simpa using hzn) hz0
      simp [hz]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have ht0 : 0 ≤ z / n := div_nonneg hz0 hn'.le
      have ht1 : z / n ≤ 1 := (div_le_one hn').mpr hzn
      let Dmix := convexCombPMF (PMF.pure 0) (PMF.pure (Fin.last n)) (z / n) ht0 ht1
      have hmix_mean : distMean Dmix = z := by
        rw [distMean_convexCombPMF, distMean_pure, distMean_pure]
        simp [div_mul_cancel₀ _ hn'.ne']
      have hle : minL1ToMean D z ≤ l1Dist D Dmix := hmix_mean ▸ minL1ToMean_le_of_distMean D Dmix
      have hdm : l1Dist (PMF.pure 0) Dmix ≤ 2 * z := by
        rw [l1Dist_comm]
        simpa [hmix_mean] using l1Dist_pure_zero_le_two_mul_distMean Dmix
      have htri := l1Dist_triangle D (PMF.pure 0) Dmix
      rw [← hE0, hD0_eq]
      linarith
  exact abs_le.mpr ⟨by linarith, hlower⟩

/-- Endpoint bound at `n`: `|d_1(D, z) - d_1(D, n)| ≤ 2 * (n - z)` for `z ∈ [0, n]`. -/
theorem abs_minL1ToMean_sub_top_le {n : ℕ} (D : PMF (Fin (n + 1))) {z : ℝ}
    (hz0 : 0 ≤ z) (hzn : z ≤ n) :
    |minL1ToMean D z - minL1ToMean D n| ≤ 2 * ((n : ℝ) - z) := by
  have hrev := abs_minL1ToMean_sub_zero_le (revDist D) (z := (n : ℝ) - z)
    (by linarith) (by linarith)
  have h1 : minL1ToMean (revDist D) ((n : ℝ) - z) = minL1ToMean D z := minL1ToMean_revDist D z
  have h2 : minL1ToMean (revDist D) 0 = minL1ToMean D n := by
    have := minL1ToMean_revDist D n
    simpa using this
  rwa [h1, h2] at hrev

/-- `minL1ToMean D` is continuous on the closed interval `[0, n]`. -/
theorem continuousOn_minL1ToMean {n : ℕ} (D : PMF (Fin (n + 1))) :
    ContinuousOn (minL1ToMean D) (Set.Icc (0 : ℝ) n) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, by linarith, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have habs := abs_minL1ToMean_sub_zero_le D hy.1 hy.2
    have hy_lt : y < ε / 2 := by
      have : |y - 0| = y := by simp [abs_of_nonneg hy.1]
      linarith
    linarith
  · rcases eq_or_lt_of_le hx.2 with rfl | hxn
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / 2, by linarith, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have habs := abs_minL1ToMean_sub_top_le D hy.1 hy.2
      have hyn : (n : ℝ) - y < ε / 2 := by
        have : |y - (n : ℝ)| = (n : ℝ) - y := by
          rw [abs_of_nonpos (by linarith [hy.2])]; ring
        linarith
      linarith
    · have hcont : ContinuousOn (minL1ToMean D) (interior (Set.Icc (0 : ℝ) n)) :=
        (convexOn_minL1ToMean D).continuousOn_interior
      have hxint : x ∈ interior (Set.Icc (0 : ℝ) n) := by
        rw [interior_Icc]
        exact ⟨hx0, hxn⟩
      exact (hcont.continuousAt (isOpen_interior.mem_nhds hxint)).continuousWithinAt

/-- `minL1ToMean D` is strictly increasing on `[μ(D), n]`. -/
theorem strictMonoOn_minL1ToMean_right {n : ℕ} (D : PMF (Fin (n + 1))) :
    StrictMonoOn (minL1ToMean D) (Set.Icc (distMean D) n) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · rw [minL1ToMean_self]
    exact minL1ToMean_pos_of_ne D ((distMean_nonneg D).trans hy.1) hy.2 (ne_of_gt hxy)
  · have hμy : 0 < y - distMean D := by linarith
    let t : ℝ := (x - distMean D) / (y - distMean D)
    have ht0 : 0 < t := div_pos (by linarith) hμy
    have ht1 : t < 1 := (div_lt_one hμy).mpr (by linarith)
    have hx_eq : x = (1 - t) * distMean D + t * y := by
      simp only [t]
      field_simp [hμy.ne']
      ring
    have hconv := (convexOn_minL1ToMean D).2
      ⟨distMean_nonneg D, distMean_le D⟩ ⟨(distMean_nonneg D).trans hy.1, hy.2⟩
      (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul, ← hx_eq, minL1ToMean_self, mul_zero, zero_add] at hconv
    have hgy_pos : 0 < minL1ToMean D y :=
      minL1ToMean_pos_of_ne D ((distMean_nonneg D).trans hy.1) hy.2 (by linarith)
    calc minL1ToMean D x ≤ t * minL1ToMean D y := hconv
      _ < 1 * minL1ToMean D y := mul_lt_mul_of_pos_right ht1 hgy_pos
      _ = minL1ToMean D y := one_mul _

/-- `minL1ToMean D` is strictly decreasing on `[0, μ(D)]`. -/
theorem strictAntiOn_minL1ToMean_left {n : ℕ} (D : PMF (Fin (n + 1))) :
    StrictAntiOn (minL1ToMean D) (Set.Icc (0 : ℝ) (distMean D)) := by
  intro x hx y hy hxy
  have h1 := strictMonoOn_minL1ToMean_right (revDist D)
    (a := (n : ℝ) - y) (b := (n : ℝ) - x)
    ⟨by rw [distMean_revDist]; linarith [hy.2], by linarith [hy.1]⟩
    ⟨by rw [distMean_revDist]; linarith [hx.2], by linarith [hx.1]⟩
    (by linarith)
  rwa [minL1ToMean_revDist, minL1ToMean_revDist] at h1

/-! ### Definition 2.1 (`def: extremal mean`) and Lemma 2.2 (`lem: distance sum`) -/

/-- Existence of a unique solution `μ ∈ [μ(D), n]` to `d_1(D, μ) = β` when `0 ≤ β ≤ d_1(D, n)`. -/
theorem existsUnique_minL1ToMean_right {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβn : β ≤ minL1ToMean D n) :
    ∃! μ ∈ Set.Icc (distMean D) n, minL1ToMean D μ = β := by
  have hsub : Set.Icc (distMean D) n ⊆ Set.Icc (0 : ℝ) n :=
    Set.Icc_subset_Icc_left (distMean_nonneg D)
  have hcont : ContinuousOn (minL1ToMean D) (Set.Icc (distMean D) n) :=
    (continuousOn_minL1ToMean D).mono hsub
  have hmem : β ∈ Set.Icc (minL1ToMean D (distMean D)) (minL1ToMean D n) := by
    rw [minL1ToMean_self]
    exact ⟨hβ0, hβn⟩
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc (distMean_le D) hcont hmem
  refine ⟨μ, ⟨hμ_mem, hμ_eq⟩, ?_⟩
  rintro μ' ⟨hμ'_mem, hμ'_eq⟩
  exact (strictMonoOn_minL1ToMean_right D).injOn hμ'_mem hμ_mem (hμ'_eq.trans hμ_eq.symm)

/-- The upper extremal feasible mean $\mu_\beta^>(D)$ (Definition 2.1, `def: extremal mean`,
of `arXiv:2608.00741`): if $d_1(D, n) \ge \beta$ and $\beta \ge 0$, the unique
$\mu \in [\mu(D), n]$ with $d_1(D, \mu) = \beta$; otherwise $n$. -/
noncomputable def upperExtremalMean {n : ℕ} (D : PMF (Fin (n + 1))) (β : ℝ) : ℝ :=
  if h : 0 ≤ β ∧ β ≤ minL1ToMean D n then
    (existsUnique_minL1ToMean_right D h.1 h.2).exists.choose
  else
    n

/-- The lower extremal feasible mean $\mu_\beta^<(D)$ (Definition 2.1, `def: extremal mean`,
of `arXiv:2608.00741`), defined symmetrically as `n - upperExtremalMean (revDist D) β`. -/
noncomputable def lowerExtremalMean {n : ℕ} (D : PMF (Fin (n + 1))) (β : ℝ) : ℝ :=
  (n : ℝ) - upperExtremalMean (revDist D) β

/-- `upperExtremalMean D β` always lies in `[μ(D), n]`. -/
theorem upperExtremalMean_mem_Icc {n : ℕ} (D : PMF (Fin (n + 1))) (β : ℝ) :
    upperExtremalMean D β ∈ Set.Icc (distMean D) n := by
  unfold upperExtremalMean
  split_ifs with h
  · exact (existsUnique_minL1ToMean_right D h.1 h.2).exists.choose_spec.1
  · exact ⟨distMean_le D, le_rfl⟩

/-- When `0 ≤ β ≤ d_1(D, n)`, `d_1(D, μ_β^>(D)) = β`. -/
theorem minL1ToMean_upperExtremalMean {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβn : β ≤ minL1ToMean D n) :
    minL1ToMean D (upperExtremalMean D β) = β := by
  unfold upperExtremalMean
  split_ifs with hc
  · exact (existsUnique_minL1ToMean_right D hβ0 hβn).exists.choose_spec.2
  · exact absurd ⟨hβ0, hβn⟩ hc

/-- When `0 < β ≤ d_1(D, n)`, `μ_β^>(D) > μ(D)` (exact match with Definition 2.1). -/
theorem distMean_lt_upperExtremalMean {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (hβ0 : 0 < β) (hβn : β ≤ minL1ToMean D n) :
    distMean D < upperExtremalMean D β := by
  have hmem := upperExtremalMean_mem_Icc D β
  refine lt_of_le_of_ne hmem.1 ?_
  intro heq
  have h0 := minL1ToMean_upperExtremalMean D hβ0.le hβn
  rw [← heq, minL1ToMean_self] at h0
  linarith

/-- When `d_1(D, n) < β`, `μ_β^>(D) = n`. -/
theorem upperExtremalMean_eq_top_of_lt {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (h : minL1ToMean D n < β) :
    upperExtremalMean D β = n := by
  unfold upperExtremalMean
  split_ifs with hc
  · linarith [hc.2]
  · rfl

/-- In all cases with `0 ≤ β`, `d_1(D, μ_β^>(D)) ≤ β`. -/
theorem minL1ToMean_upperExtremalMean_le {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (hβ0 : 0 ≤ β) :
    minL1ToMean D (upperExtremalMean D β) ≤ β := by
  by_cases h : β ≤ minL1ToMean D n
  · rw [minL1ToMean_upperExtremalMean D hβ0 h]
  · push Not at h
    rw [upperExtremalMean_eq_top_of_lt D h]
    exact h.le

/-- `lowerExtremalMean D β` always lies in `[0, μ(D)]`. -/
theorem lowerExtremalMean_mem_Icc {n : ℕ} (D : PMF (Fin (n + 1))) (β : ℝ) :
    lowerExtremalMean D β ∈ Set.Icc (0 : ℝ) (distMean D) := by
  have h := upperExtremalMean_mem_Icc (revDist D) β
  rw [distMean_revDist] at h
  exact ⟨by unfold lowerExtremalMean; linarith [h.2], by unfold lowerExtremalMean; linarith [h.1]⟩

/-- When `0 ≤ β ≤ d_1(D, 0)`, `d_1(D, μ_β^<(D)) = β`. -/
theorem minL1ToMean_lowerExtremalMean {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ0' : β ≤ minL1ToMean D 0) :
    minL1ToMean D (lowerExtremalMean D β) = β := by
  have hrev : minL1ToMean (revDist D) n = minL1ToMean D 0 := by
    have := minL1ToMean_revDist D 0
    simpa using this
  have h1 := minL1ToMean_upperExtremalMean (revDist D) hβ0 (hrev ▸ hβ0')
  have h2 := minL1ToMean_revDist D (lowerExtremalMean D β)
  have h3 : (n : ℝ) - lowerExtremalMean D β = upperExtremalMean (revDist D) β := by
    unfold lowerExtremalMean; ring
  rw [h3, h1] at h2
  exact h2.symm

/-- When `d_1(D, 0) < β`, `μ_β^<(D) = 0`. -/
theorem lowerExtremalMean_eq_zero_of_lt {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ}
    (h : minL1ToMean D 0 < β) :
    lowerExtremalMean D β = 0 := by
  have hrev : minL1ToMean (revDist D) n < β := by
    have h0 := minL1ToMean_revDist D 0
    rw [sub_zero] at h0
    rwa [h0]
  unfold lowerExtremalMean
  rw [upperExtremalMean_eq_top_of_lt (revDist D) hrev, sub_self]

/-- **Lemma 2.2 (`lem: distance sum`, upper half)** of `arXiv:2608.00741`:
for `0 ≤ β`, $\mu_\beta^>(D) = \sup\{\mu(D') : \|D' - D\|_1 \le \beta\}$. -/
theorem upperExtremalMean_eq_sSup {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ} (hβ0 : 0 ≤ β) :
    upperExtremalMean D β = sSup { z : ℝ | ∃ D' : PMF (Fin (n + 1)), l1Dist D' D ≤ β ∧
      distMean D' = z } := by
  let S : Set ℝ := { z : ℝ | ∃ D' : PMF (Fin (n + 1)), l1Dist D' D ≤ β ∧ distMean D' = z }
  have hSne : S.Nonempty := ⟨distMean D, D, by simpa using hβ0, rfl⟩
  have hSbdd : BddAbove S := ⟨n, by rintro z ⟨D', _, rfl⟩; exact distMean_le D'⟩
  apply le_antisymm
  · apply le_csSup hSbdd
    have hmem := upperExtremalMean_mem_Icc D β
    obtain ⟨D', hD'_mean, hD'_dist⟩ := exists_pmf_distMean_eq_and_l1Dist_eq D
      ((distMean_nonneg D).trans hmem.1) hmem.2
    refine ⟨D', ?_, hD'_mean⟩
    rw [l1Dist_comm, hD'_dist]
    exact minL1ToMean_upperExtremalMean_le D hβ0
  · apply csSup_le hSne
    rintro z ⟨D', hD'_dist, rfl⟩
    by_cases htop : β ≤ minL1ToMean D n
    · by_contra hgt
      push Not at hgt
      have hmem := upperExtremalMean_mem_Icc D β
      have hlt : minL1ToMean D (upperExtremalMean D β) < minL1ToMean D (distMean D') :=
        strictMonoOn_minL1ToMean_right D hmem
          ⟨hmem.1.trans hgt.le, distMean_le D'⟩ hgt
      rw [minL1ToMean_upperExtremalMean D hβ0 htop] at hlt
      have hle : minL1ToMean D (distMean D') ≤ l1Dist D D' := minL1ToMean_le_of_distMean D D'
      rw [l1Dist_comm] at hle
      linarith
    · push Not at htop
      rw [upperExtremalMean_eq_top_of_lt D htop]
      exact distMean_le D'

/-- **Lemma 2.2 (`lem: distance sum`, lower half)** of `arXiv:2608.00741`:
for `0 ≤ β`, $\mu_\beta^<(D) = \inf\{\mu(D') : \|D' - D\|_1 \le \beta\}$. -/
theorem lowerExtremalMean_eq_sInf {n : ℕ} (D : PMF (Fin (n + 1))) {β : ℝ} (hβ0 : 0 ≤ β) :
    lowerExtremalMean D β = sInf { z : ℝ | ∃ D' : PMF (Fin (n + 1)), l1Dist D' D ≤ β ∧
      distMean D' = z } := by
  let S : Set ℝ := { z : ℝ | ∃ D' : PMF (Fin (n + 1)), l1Dist D' D ≤ β ∧ distMean D' = z }
  have hSne : S.Nonempty := ⟨distMean D, D, by simpa using hβ0, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro z ⟨D', _, rfl⟩; exact distMean_nonneg D'⟩
  have hrev := upperExtremalMean_eq_sSup (revDist D) hβ0
  let S' : Set ℝ :=
    { z : ℝ | ∃ D' : PMF (Fin (n + 1)), l1Dist D' (revDist D) ≤ β ∧ distMean D' = z }
  have hS'ne : S'.Nonempty := ⟨distMean (revDist D), revDist D, by simpa using hβ0, rfl⟩
  have hS'bdd : BddAbove S' := ⟨n, by rintro z ⟨D', _, rfl⟩; exact distMean_le D'⟩
  unfold lowerExtremalMean
  rw [hrev]
  apply le_antisymm
  · apply le_csInf hSne
    rintro z ⟨D', hD'_dist, rfl⟩
    have hmem : (n : ℝ) - distMean D' ∈ S' := by
      refine ⟨revDist D', ?_, distMean_revDist D'⟩
      rwa [l1Dist_revDist]
    linarith [le_csSup hS'bdd hmem]
  · have hle : sSup S' ≤ (n : ℝ) - sInf S := by
      apply csSup_le hS'ne
      rintro z ⟨D', hD'_dist, rfl⟩
      have hmem : (n : ℝ) - distMean D' ∈ S := by
        refine ⟨revDist D', ?_, distMean_revDist D'⟩
        have h1 := l1Dist_revDist D' (revDist D)
        rw [revDist_revDist] at h1
        rwa [h1]
      linarith [csInf_le hSbdd hmem]
    linarith

/-- Any distribution `D'` within $\ell_1$-distance `β` of `D` has mean at most `μ_β^>(D)`. -/
theorem distMean_le_upperExtremalMean_of_l1Dist_le {n : ℕ} {D D' : PMF (Fin (n + 1))} {β : ℝ}
    (h : l1Dist D' D ≤ β) : distMean D' ≤ upperExtremalMean D β := by
  have hβ0 : 0 ≤ β := (l1Dist_nonneg D' D).trans h
  rw [upperExtremalMean_eq_sSup D hβ0]
  have hbdd : BddAbove { z : ℝ | ∃ D₁ : PMF (Fin (n + 1)), l1Dist D₁ D ≤ β ∧ distMean D₁ = z } :=
    ⟨(n : ℝ), by rintro z ⟨D₁, _, rfl⟩; exact distMean_le D₁⟩
  exact le_csSup hbdd ⟨D', h, rfl⟩

/-- Any distribution `D'` within $\ell_1$-distance `β` of `D` has mean at least `μ_β^<(D)`. -/
theorem lowerExtremalMean_le_distMean_of_l1Dist_le {n : ℕ} {D D' : PMF (Fin (n + 1))} {β : ℝ}
    (h : l1Dist D' D ≤ β) : lowerExtremalMean D β ≤ distMean D' := by
  have hβ0 : 0 ≤ β := (l1Dist_nonneg D' D).trans h
  rw [lowerExtremalMean_eq_sInf D hβ0]
  apply csInf_le ⟨0, by rintro z ⟨D₁, _, rfl⟩; exact distMean_nonneg D₁⟩
  exact ⟨D', h, rfl⟩

/-- If `μ(D) < x ≤ n` and `β < d_1(D, x)`, then `μ_β^>(D) < x`. -/
theorem upperExtremalMean_lt_of_lt_minL1ToMean {n : ℕ} {D : PMF (Fin (n + 1))} {x β : ℝ}
    (hβ0 : 0 ≤ β) (hμx : distMean D < x) (hxn : x ≤ n) (hβx : β < minL1ToMean D x) :
    upperExtremalMean D β < x := by
  have hxn_le : minL1ToMean D x ≤ minL1ToMean D n := by
    rcases eq_or_lt_of_le hxn with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_minL1ToMean_right D ⟨hμx.le, hxn⟩ ⟨distMean_le D, le_rfl⟩ hlt).le
  have htop : β ≤ minL1ToMean D n := hβx.le.trans hxn_le
  by_contra hge
  push Not at hge
  have hmem := upperExtremalMean_mem_Icc D β
  have hle : minL1ToMean D x ≤ minL1ToMean D (upperExtremalMean D β) := by
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_minL1ToMean_right D ⟨hμx.le, hxn⟩ hmem hlt).le
  rw [minL1ToMean_upperExtremalMean D hβ0 htop] at hle
  linarith

/-- If `0 ≤ y < μ(D)` and `β < d_1(D, y)`, then `y < μ_β^<(D)`. -/
theorem lt_lowerExtremalMean_of_lt_minL1ToMean {n : ℕ} {D : PMF (Fin (n + 1))} {y β : ℝ}
    (hβ0 : 0 ≤ β) (hy0 : 0 ≤ y) (hyμ : y < distMean D) (hβy : β < minL1ToMean D y) :
    y < lowerExtremalMean D β := by
  have h1 := upperExtremalMean_lt_of_lt_minL1ToMean (D := revDist D) (x := (n : ℝ) - y) (β := β)
    hβ0 (by rw [distMean_revDist]; linarith) (by linarith) (by rwa [minL1ToMean_revDist])
  unfold lowerExtremalMean
  linarith

/-! ### Lemma 2.3 (`lem: property of far from`, Lemma 2 of Levi–Ron–Rubinfeld 2014) -/

/-- Left-tail excess cost $L(D, x) = d_1(D, x)$ if $\mu(D) < x$, else $0$. -/
private noncomputable def leftCost {n : ℕ} (D : PMF (Fin (n + 1))) (x : ℝ) : ℝ :=
  if distMean D < x then minL1ToMean D x else 0

/-- Right-tail excess cost $R(D, y) = d_1(D, y)$ if $\mu(D) > y$, else $0$. -/
private noncomputable def rightCost {n : ℕ} (D : PMF (Fin (n + 1))) (y : ℝ) : ℝ :=
  if y < distMean D then minL1ToMean D y else 0

private lemma continuousOn_leftCost {n : ℕ} (D : PMF (Fin (n + 1))) :
    ContinuousOn (leftCost D) (Set.Icc (0 : ℝ) n) := by
  have heq : Set.EqOn (leftCost D) (fun x ↦ minL1ToMean D (max x (distMean D)))
      (Set.Icc (0 : ℝ) n) := by
    intro x _
    dsimp only [leftCost]
    by_cases h : distMean D < x
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (le_of_not_gt h)]
  refine ContinuousOn.congr ?_ heq
  refine (continuousOn_minL1ToMean D).comp
    (continuous_id.max continuous_const).continuousOn ?_
  intro x hx
  exact ⟨(distMean_nonneg D).trans (le_max_right _ _), max_le hx.2 (distMean_le D)⟩

private lemma continuousOn_rightCost {n : ℕ} (D : PMF (Fin (n + 1))) :
    ContinuousOn (rightCost D) (Set.Icc (0 : ℝ) n) := by
  have heq : Set.EqOn (rightCost D) (fun y ↦ minL1ToMean D (min y (distMean D)))
      (Set.Icc (0 : ℝ) n) := by
    intro y _
    dsimp only [rightCost]
    by_cases h : y < distMean D
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (le_of_not_gt h)]
  refine ContinuousOn.congr ?_ heq
  refine (continuousOn_minL1ToMean D).comp
    (continuous_id.min continuous_const).continuousOn ?_
  intro y hy
  exact ⟨le_min hy.1 (distMean_nonneg D), (min_le_right _ _).trans (distMean_le D)⟩

/-- **Lemma 2.3 (`lem: property of far from`, Lemma 2 of Levi–Ron–Rubinfeld 2014)** of
`arXiv:2608.00741`: if $\mathcal{D}$ is $\epsilon$-far from having $\gamma$-similar means
(with $m \ge 1$, $\gamma \in [0, 1]$, $\epsilon > 0$), then there exists an interval
$[x, y] \subseteq [0, n]$ of length $y - x = \gamma n$ such that both the left-tail and right-tail
$\ell_1$ costs exceed $(\epsilon / 4) m$ (in fact, exceed $(\epsilon / 2) m$). -/
theorem exists_interval_far_from_similar_means {m n : ℕ} (hm : 0 < m)
    {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε)
    {𝒟 : Fin m → PMF (Fin (n + 1))} (hfar : IsFarFromSimilarMeans γ ε 𝒟) :
    ∃ x y : ℝ, 0 ≤ x ∧ y ≤ n ∧ y - x = γ * (n : ℝ) ∧
      (∑ i ∈ Finset.univ.filter (fun i ↦ y < distMean (𝒟 i)), minL1ToMean (𝒟 i) y) >
        (ε / 4) * (m : ℝ) ∧
      (∑ i ∈ Finset.univ.filter (fun i ↦ distMean (𝒟 i) < x), minL1ToMean (𝒟 i) x) >
        (ε / 4) * (m : ℝ) := by
  classical
  let L : ℝ → ℝ := fun x ↦ ∑ i : Fin m, leftCost (𝒟 i) x
  let R : ℝ → ℝ := fun x ↦ ∑ i : Fin m, rightCost (𝒟 i) (x + γ * (n : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlen_nonneg : 0 ≤ (1 - γ) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  have hsum_gt : ∀ x ∈ Set.Icc (0 : ℝ) ((1 - γ) * (n : ℝ)), L x + R x > ε * (m : ℝ) := by
    intro x hx
    have hy0 : 0 ≤ x + γ * (n : ℝ) := by
      have : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ0 (Nat.cast_nonneg n)
      linarith [hx.1]
    have hyn : x + γ * (n : ℝ) ≤ n := by linarith [hx.2]
    have hxn : x ≤ n := by
      have : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ0 (Nat.cast_nonneg n)
      linarith [hyn]
    have hD' : ∀ i : Fin m, ∃ D' : PMF (Fin (n + 1)),
        distMean D' ∈ Set.Icc x (x + γ * (n : ℝ)) ∧
        l1Dist (𝒟 i) D' = leftCost (𝒟 i) x + rightCost (𝒟 i) (x + γ * (n : ℝ)) := by
      intro i
      by_cases hlt : distMean (𝒟 i) < x
      · obtain ⟨D', hmean, hdist⟩ := exists_pmf_distMean_eq_and_l1Dist_eq (𝒟 i) hx.1 hxn
        have hnotgt : ¬ (x + γ * (n : ℝ) < distMean (𝒟 i)) := by
          have : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ0 (Nat.cast_nonneg n)
          linarith
        refine ⟨D', ⟨hmean.ge, ?_⟩, ?_⟩
        · have : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ0 (Nat.cast_nonneg n)
          linarith [hmean]
        · simp [leftCost, rightCost, hlt, hnotgt, hdist]
      · by_cases hgt : x + γ * (n : ℝ) < distMean (𝒟 i)
        · obtain ⟨D', hmean, hdist⟩ := exists_pmf_distMean_eq_and_l1Dist_eq (𝒟 i) hy0 hyn
          refine ⟨D', ⟨?_, hmean.le⟩, ?_⟩
          · have : 0 ≤ γ * (n : ℝ) := mul_nonneg hγ0 (Nat.cast_nonneg n)
            linarith [hmean]
          · simp [leftCost, rightCost, hlt, hgt, hdist]
        · refine ⟨𝒟 i, ⟨le_of_not_gt hlt, le_of_not_gt hgt⟩, ?_⟩
          simp [leftCost, rightCost, hlt, hgt]
    choose 𝒟' hmem hcost using hD'
    have hsim : HasSimilarMeans γ 𝒟' :=
      ⟨x, x + γ * (n : ℝ), by linarith [mul_nonneg hγ0 (Nat.cast_nonneg n)], by linarith, hmem⟩
    have havg := hfar 𝒟' hsim
    have htot : ∑ i : Fin m, l1Dist (𝒟 i) (𝒟' i) = L x + R x := by
      simp only [L, R, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hcost i
    rw [htot] at havg
    have hmul : (1 / (m : ℝ)) * (L x + R x) * (m : ℝ) > ε * (m : ℝ) :=
      mul_lt_mul_of_pos_right havg hm_pos
    have hcancel : (1 / (m : ℝ)) * (L x + R x) * (m : ℝ) = L x + R x := by
      field_simp [hm_pos.ne']
    linarith
  have hL0 : L 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [leftCost, not_lt.mpr (distMean_nonneg (𝒟 i))]
  have hRtop : R ((1 - γ) * (n : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have htop : (1 - γ) * (n : ℝ) + γ * (n : ℝ) = (n : ℝ) := by ring
    simp [rightCost, htop, not_lt.mpr (distMean_le (𝒟 i))]
  have hcontL : ContinuousOn L (Set.Icc (0 : ℝ) ((1 - γ) * (n : ℝ))) := by
    apply continuousOn_finsetSum
    intro i _
    refine (continuousOn_leftCost (𝒟 i)).mono ?_
    intro x hx
    exact ⟨hx.1, hx.2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hcontR : ContinuousOn R (Set.Icc (0 : ℝ) ((1 - γ) * (n : ℝ))) := by
    apply continuousOn_finsetSum
    intro i _
    refine (continuousOn_rightCost (𝒟 i)).comp
      (continuous_id.add continuous_const).continuousOn ?_
    intro x hx
    exact ⟨by linarith [hx.1, mul_nonneg hγ0 (Nat.cast_nonneg (α := ℝ) n)], by linarith [hx.2]⟩
  have hcontDiff : ContinuousOn (fun x ↦ L x - R x) (Set.Icc (0 : ℝ) ((1 - γ) * (n : ℝ))) :=
    hcontL.sub hcontR
  have h0_le : L 0 - R 0 ≤ 0 := by
    have h0 := hsum_gt 0 ⟨le_rfl, hlen_nonneg⟩
    rw [hL0, zero_add] at h0
    have : 0 < ε * (m : ℝ) := mul_pos hε hm_pos
    linarith
  have htop_ge : 0 ≤ L ((1 - γ) * (n : ℝ)) - R ((1 - γ) * (n : ℝ)) := by
    have ht := hsum_gt ((1 - γ) * (n : ℝ)) ⟨hlen_nonneg, le_rfl⟩
    rw [hRtop, add_zero] at ht
    have : 0 < ε * (m : ℝ) := mul_pos hε hm_pos
    linarith
  obtain ⟨x, hx, hLR⟩ := intermediate_value_Icc hlen_nonneg hcontDiff ⟨h0_le, htop_ge⟩
  have hLeqR : L x = R x := sub_eq_zero.mp hLR
  have hsum_x := hsum_gt x hx
  have hL_gt : L x > (ε / 4) * (m : ℝ) := by
    have : 0 < ε * (m : ℝ) := mul_pos hε hm_pos
    linarith
  have hR_gt : R x > (ε / 4) * (m : ℝ) := by linarith
  refine ⟨x, x + γ * (n : ℝ), hx.1, by linarith [hx.2], by ring, ?_, ?_⟩
  · simpa [R, rightCost, Finset.sum_filter] using hR_gt
  · simpa [L, leftCost, Finset.sum_filter] using hL_gt

end Papers.arxiv_2608_00741
