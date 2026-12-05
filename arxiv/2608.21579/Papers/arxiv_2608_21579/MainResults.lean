module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21579.ArbitraryUpper
public import Papers.arxiv_2608_21579.ArbitraryLower
public import Papers.arxiv_2608_21579.CenterpointUpper
public import Papers.arxiv_2608_21579.GeometricLower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Count

/-!
# Headline Results and Intended-Domain Witnesses

This module states and proves the two main headline theorems of Noga Alon, Shay Moran, and
Shlomo Moran, *Sorting from Counterexamples* (`arXiv:2608.21579v1`, Section 1.1), together with
concrete non-vacuity and figure witnesses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.arbitrary_rankings_lower_bound_of_two_le`: extension of the
  `Ω(n log n + n k)` lower bound to all `n ≥ 2`.
* `Papers.arxiv_2608_21579.arbitrary_rankings_optimal_query_complexity`: Headline Theorem 1.1
  (`Θ(n log n + n k)` optimal query complexity for arbitrary rankings, achieved deterministically
  without knowing `k`).
* `Papers.arxiv_2608_21579.geometric_rankings_query_complexity`: Headline Theorem 1.2
  (`O(d^2 log n + d k)` deterministic `k`-oblivious upper bound, including geometric realizability
  via centerpoints, and `Ω(d log n + d k)` randomized lower bound for `2 ≤ d ≤ n`).
* `Papers.arxiv_2608_21579.condorcet_three_cycle_witness`,
  `Papers.arxiv_2608_21579.two_item_rankingCells_witness`,
  `Papers.arxiv_2608_21579.two_dim_geometric_ranking_witness`,
  `Papers.arxiv_2608_21579.joint_hypotheses_nonvacuous_witness`: concrete non-vacuity and
  figure witnesses.

## Source correspondence

* Theorem 1.1: `main.tex` (Section 1.1, lines 273–281).
* Theorem 1.2 and geometric realizability: `main.tex`
  (Section 1.1, lines 455–485).
* Figures `fig:condorcet`, `fig:geometric-ranking`, `fig:ranking-cells`:
  `main.tex` (lines 211–238, 342–446, 608–660).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

universe u

/-! ### Headline Theorem 1.1: `Θ(n log n + n k)` for arbitrary rankings -/

/-- **Lower bound for arbitrary rankings (`n ≥ 2`)**: extends `arbitrary_rankings_lower_bound`
from `n ≥ 3` to every `n ≥ 2` and `k ≥ 0`. -/
theorem arbitrary_rankings_lower_bound_of_two_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 2 ≤ n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {L : Ω → DetLearner n}, IsMeasurableLearner L →
        ENNReal.ofReal (c * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (k : ℝ))) ≤
          worstCaseExpectedQueries Set.univ k μ L := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_lt : 1 / (24 * Real.log 2) ≤ 1 / 4 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog4 : 1 < Real.log 4 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    have h2log2 : 1 < 2 * Real.log 2 := by
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog4
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  refine ⟨1 / (24 * Real.log 2), by positivity, fun n k hn Ω _ μ _ L hL ↦ ?_⟩
  have hsort := arbitrary_sorting_lower_bound hn k μ hL
  have hcyc := arbitrary_condorcet_lower_bound hn k μ hL
  have hterm2 : ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)) ≤
      worstCaseExpectedQueries Set.univ k μ L := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hcyc
    have hnk : (n : ℝ) * (k : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
      have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  have hmax : ENNReal.ofReal ((1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) +
      (1 / 4 : ℝ) * (n : ℝ) * (k : ℝ)) ≤ worstCaseExpectedQueries Set.univ k μ L := by
    have havg : (1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) +
        (1 / 4 : ℝ) * (n : ℝ) * (k : ℝ) ≤
        max ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
          ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)) := by
      have h1 := le_max_left ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
        ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ))
      have h2 := le_max_right ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
        ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ))
      have hhalf : (1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) =
          2 * ((1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ)) := by ring
      linarith
    refine (ENNReal.ofReal_le_ofReal havg).trans ?_
    rcases le_total ((1 / (12 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ))
        ((1 / 2 : ℝ) * (n : ℝ) * (k : ℝ)) with hle | hle
    · rw [max_eq_right hle]; exact hterm2
    · rw [max_eq_left hle]; exact hsort
  refine (ENNReal.ofReal_le_ofReal ?_).trans hmax
  have hnk_nonneg : 0 ≤ (n : ℝ) * (k : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hc_lt hnk_nonneg
  have hdist : (1 / (24 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (k : ℝ)) =
      (1 / (24 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) +
      (1 / (24 * Real.log 2)) * ((n : ℝ) * (k : ℝ)) := by ring
  rw [hdist]
  linarith

/-- **Headline Theorem 1.1**: for an arbitrary target ranking over `n` items in the presence of
at most `k` untruthful counterexamples, the deterministic `k`-oblivious learner
`arbitraryRankingLearner` achieves worst-case query complexity `O(n log n + n k)` (for `n ≥ 2`,
and `O(n log n + (n + 1) k + 1)` for all `n`), while for every `n ≥ 2` (and in particular every
`n ≥ 3`), every measurable randomized proper learner requires `Ω(n log n + n k)` expected queries
in the worst case. -/
theorem arbitrary_rankings_optimal_query_complexity :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ n : ℕ,
        (∀ k : ℕ, worstCaseDetQueries (Set.univ : Set (Equiv.Perm (Fin n))) k
          arbitraryRankingLearner ≤
          ENNReal.ofReal (C * ((n : ℝ) * Real.log (n : ℝ) + ((n : ℝ) + 1) * (k : ℝ)) + 1)) ∧
        (2 ≤ n → ∀ k : ℕ, worstCaseDetQueries (Set.univ : Set (Equiv.Perm (Fin n))) k
          arbitraryRankingLearner ≤
          ENNReal.ofReal (C * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (k : ℝ))))) ∧
      (∀ (n k : ℕ), 2 ≤ n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          {L : Ω → DetLearner n}, IsMeasurableLearner L →
          ENNReal.ofReal (c * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (k : ℝ))) ≤
            worstCaseExpectedQueries Set.univ k μ L) := by
  obtain ⟨C, hC_pos, hup⟩ := arbitrary_rankings_upper_bound
  obtain ⟨c, hc_pos, hlow⟩ := arbitrary_rankings_lower_bound_of_two_le.{u}
  exact ⟨c, C, hc_pos, hC_pos, hup, hlow⟩

/-! ### Headline Theorem 1.2: `O(d^2 log n + d k)` and `Ω(d log n + d k)` for geometric rankings -/

/-- **Headline Theorem 1.2**: every `d`-dimensional geometric ranking class `H` over `n` items can
be learned deterministically without knowing `k` in `O(d^2 log n + d k)` queries (both by the
strong-majority learner `geometricLearner H d` and by the centerpoint learner
`centerpointGeometricLearner v H` whose queries are all direction-induced under `v` and belong
to `H` whenever `H` contains all direction-induced rankings). Conversely, for every `2 ≤ d ≤ n`,
there is a `d`-dimensional geometric ranking class over `n` items (`polynomialRankingClass n d`)
requiring `Ω(d log n + d k)` expected queries for every measurable randomized proper learner. -/
theorem geometric_rankings_query_complexity :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (n d : ℕ) (H : Set (Equiv.Perm (Fin n))), IsGeometricRankingClass d H →
        (∀ k : ℕ, worstCaseDetQueries H k (geometricLearner H d) ≤
          ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)) + 1)) ∧
        (2 ≤ n → ∀ k : ℕ, worstCaseDetQueries H k (geometricLearner H d) ≤
          ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ))))) ∧
      (∀ (n d : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (H : Set (Equiv.Perm (Fin n))),
        (∀ π ∈ H, ∃ w : EuclideanSpace ℝ (Fin d), IsDirectionInduced v w π) →
        ((H.Nonempty → ∀ cs : List (ItemPair n),
          ∃ w : EuclideanSpace ℝ (Fin d),
            IsDirectionInduced v w (centerpointGeometricLearner v H cs)) ∧
         (∀ k : ℕ, worstCaseDetQueries H k (centerpointGeometricLearner v H) ≤
           ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)) + 1)) ∧
         (2 ≤ n → ∀ k : ℕ, worstCaseDetQueries H k (centerpointGeometricLearner v H) ≤
           ENNReal.ofReal (C * ((d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ)))))) ∧
      (∀ (n d k : ℕ), 2 ≤ d → d ≤ n →
        ∃ H : Set (Equiv.Perm (Fin n)), IsGeometricRankingClass d H ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            {L : Ω → DetLearner n}, IsMeasurableLearner L →
            ENNReal.ofReal (c * ((d : ℝ) * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ))) ≤
              worstCaseExpectedQueries H k μ L) := by
  obtain ⟨C₁, hC₁_pos, hup₁⟩ := geometric_rankings_upper_bound
  obtain ⟨C₂, hC₂_pos, hup₂⟩ := centerpoint_geometric_rankings_upper_bound
  obtain ⟨c, hc_pos, hlow⟩ := geometric_rankings_lower_bound.{u}
  refine ⟨c, max C₁ C₂, hc_pos, lt_max_of_lt_left hC₁_pos, ?_, ?_, hlow⟩
  · intro n d H hgeom
    obtain ⟨h1, h2⟩ := hup₁ n d H hgeom
    have hB0 : ∀ k : ℕ, 0 ≤ (d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ) := fun k ↦ by
      have hlogn : 0 ≤ Real.log (n : ℝ) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)
      positivity
    refine ⟨fun k ↦ (h1 k).trans (ENNReal.ofReal_le_ofReal ?_),
      fun hn k ↦ (h2 hn k).trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;>
    · have := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (hB0 k)
      linarith
  · intro n d v H hv
    obtain ⟨hdir, h1, h2⟩ := hup₂ n d v H hv
    have hB0 : ∀ k : ℕ, 0 ≤ (d : ℝ) ^ 2 * Real.log (n : ℝ) + (d : ℝ) * (k : ℝ) := fun k ↦ by
      have hlogn : 0 ≤ Real.log (n : ℝ) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)
      positivity
    refine ⟨hdir, fun k ↦ (h1 k).trans (ENNReal.ofReal_le_ofReal ?_),
      fun hn k ↦ (h2 hn k).trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;>
    · have := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (hB0 k)
      linarith

/-! ### Concrete intended-domain non-vacuity and figure witnesses -/

/-- **Condorcet-cycle witness (`fig:condorcet`)**: on `Fin 3`, the three cyclic rankings
`σ₀ = cyclePerm 3 _ 0`, `σ₁ = cyclePerm 3 _ 1`, `σ₂ = cyclePerm 3 _ 2` are pairwise distinct,
every two of the three agree on a directed 3-cycle `0 → 1 → 2 → 0`, and `σ r` violates only
edge `r → (r + 1) mod 3`. -/
theorem condorcet_three_cycle_witness :
    let hm : 2 ≤ 3 := by omega
    let σ := cyclePerm 3 hm
    (σ 0 ≠ σ 1 ∧ σ 1 ≠ σ 2 ∧ σ 0 ≠ σ 2) ∧
    (Precedes (σ 1) 0 1 ∧ Precedes (σ 2) 0 1) ∧
    (Precedes (σ 2) 1 2 ∧ Precedes (σ 0) 1 2) ∧
    (Precedes (σ 0) 2 0 ∧ Precedes (σ 1) 2 0) ∧
    (∀ r s : Fin 3, r ≠ s → Precedes (σ r) s (nextMod 3 hm s)) := by
  intro hm σ
  have hn0 : nextMod 3 hm 0 = 1 := Fin.ext (by rw [val_nextMod]; decide)
  have hn1 : nextMod 3 hm 1 = 2 := Fin.ext (by rw [val_nextMod]; decide)
  have hn2 : nextMod 3 hm 2 = 0 := Fin.ext (by rw [val_nextMod]; decide)
  have h10 : Precedes (σ 1) 0 1 := by
    simpa [hn0] using precedes_cyclePerm hm (by decide : (1 : Fin 3) ≠ 0)
  have h20 : Precedes (σ 2) 0 1 := by
    simpa [hn0] using precedes_cyclePerm hm (by decide : (2 : Fin 3) ≠ 0)
  have h21 : Precedes (σ 2) 1 2 := by
    simpa [hn1] using precedes_cyclePerm hm (by decide : (2 : Fin 3) ≠ 1)
  have h01 : Precedes (σ 0) 1 2 := by
    simpa [hn1] using precedes_cyclePerm hm (by decide : (0 : Fin 3) ≠ 1)
  have h02 : Precedes (σ 0) 2 0 := by
    simpa [hn2] using precedes_cyclePerm hm (by decide : (0 : Fin 3) ≠ 2)
  have h12 : Precedes (σ 1) 2 0 := by
    simpa [hn2] using precedes_cyclePerm hm (by decide : (1 : Fin 3) ≠ 2)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨h10, h20⟩, ⟨h21, h01⟩, ⟨h02, h12⟩,
    fun r s hrs ↦ precedes_cyclePerm hm hrs⟩
  · intro heq
    have h10' : Precedes (σ 0) 0 1 := heq ▸ h10
    exact precedes_asymm (precedes_trans h01 h02) h10'
  · intro heq
    have h21' : Precedes (σ 1) 1 2 := heq ▸ h21
    exact precedes_asymm (precedes_trans h12 h10) h21'
  · intro heq
    have h02' : Precedes (σ 2) 2 0 := heq ▸ h02
    exact precedes_asymm (precedes_trans h20 h21) h02'

/-- **Two-item ranking-cells witness (`fig:ranking-cells`)**: for `n = 2`, the two open ranking
cells `rankingCell (1 : Equiv.Perm (Fin 2))` and `rankingCell (Equiv.swap 0 1)` are nonempty,
disjoint, and each has Lebesgue volume `1 / 2`. -/
theorem two_item_rankingCells_witness :
    let π₁ : Equiv.Perm (Fin 2) := 1
    let π₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    π₁ ≠ π₂ ∧
    Disjoint (rankingCell π₁) (rankingCell π₂) ∧
    (rankingCell π₁).Nonempty ∧
    (rankingCell π₂).Nonempty ∧
    volume (rankingCell π₁) = ((2 : ℝ≥0∞))⁻¹ ∧
    volume (rankingCell π₂) = ((2 : ℝ≥0∞))⁻¹ := by
  let π₁ : Equiv.Perm (Fin 2) := 1
  let π₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : π₁ ≠ π₂ := by
    intro h
    have hv := Equiv.Perm.ext_iff.mp h 0
    simp [π₁, π₂] at hv
  let x₁ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 3, 2 / 3]
  let x₂ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 / 3, 1 / 3]
  have hx₁ : x₁ ∈ rankingCell π₁ := by
    rw [mem_rankingCell_iff_precedes]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [x₁] <;> norm_num
    · rw [precedes_iff] at hij
      have hij' : i < j := by simpa [π₁, Equiv.Perm.one_def] using hij
      fin_cases i <;> fin_cases j <;> simp at hij'
      norm_num [x₁]
  have hx₂ : x₂ ∈ rankingCell π₂ := by
    rw [mem_rankingCell_iff_precedes]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [x₂] <;> norm_num
    · rw [precedes_iff] at hij
      fin_cases i <;> fin_cases j <;> simp [π₂] at hij
      norm_num [x₂]
  refine ⟨hne, disjoint_rankingCell_of_ne hne, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ?_, ?_⟩
  · simpa [Nat.factorial_two] using volume_rankingCell π₁
  · simpa [Nat.factorial_two] using volume_rankingCell π₂

/-- **Two-dimensional geometric ranking witness (`fig:geometric-ranking`)**: four concrete item
vectors `v₀, v₁, v₂, v₃ ∈ ℝ^2` and direction `w = (1, 0)` induce a genuine strict linear order on
`Fin 4`, and `polynomialRankingClass 4 2` is a nontrivial `2`-dimensional geometric class
containing at least two distinct rankings. -/
theorem two_dim_geometric_ranking_witness :
    (∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2))
        (π : Equiv.Perm (Fin 4)), IsDirectionInduced v w π) ∧
    IsGeometricRankingClass 2 (polynomialRankingClass 4 2) ∧
    ∃ π₁ π₂ : Equiv.Perm (Fin 4), π₁ ≠ π₂ ∧
      π₁ ∈ polynomialRankingClass 4 2 ∧ π₂ ∈ polynomialRankingClass 4 2 := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 1],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, 0],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2],
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, -1]
  ]
  let w : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let π : Equiv.Perm (Fin 4) :=
    ⟨![2, 0, 3, 1], ![1, 3, 0, 2], fun i ↦ by fin_cases i <;> rfl,
      fun i ↦ by fin_cases i <;> rfl⟩
  have hind : IsDirectionInduced v w π := by
    rw [isDirectionInduced_def]
    intro i j
    have hinner : ∀ k : Fin 4, ⟪v k, w⟫ =
        if k = 0 then 2 else if k = 1 then 4 else if k = 2 then 1 else 3 := fun k ↦ by
      fin_cases k <;> simp [v, w, PiLp.inner_apply, Fin.sum_univ_two]
    rw [precedes_iff, hinner i, hinner j]
    fin_cases i <;> fin_cases j <;> simp [π] <;> norm_num
  have hdn2 : 2 ≤ 4 := by omega
  let π₁ : Equiv.Perm (Fin 4) := extendPolyPerm hdn2 1
  let π₂ : Equiv.Perm (Fin 4) := extendPolyPerm hdn2 (Equiv.swap 0 1)
  have hne : π₁ ≠ π₂ := by
    intro h
    have h1 : Precedes π₁ (embedPrefix hdn2 0) (embedPrefix hdn2 1) :=
      (precedes_extendPolyPerm_embedPrefix hdn2 1 0 1).mpr
        (by simp [precedes_iff, Equiv.Perm.one_def])
    have h2 : Precedes π₂ (embedPrefix hdn2 1) (embedPrefix hdn2 0) :=
      (precedes_extendPolyPerm_embedPrefix hdn2 (Equiv.swap 0 1) 1 0).mpr (by simp [precedes_iff])
    exact precedes_asymm h1 (h ▸ h2)
  refine ⟨⟨v, w, π, hind⟩, isGeometricRankingClass_polynomialRankingClass 4 2,
    π₁, π₂, hne,
    extendPolyPerm_mem_polynomialRankingClass (by omega) hdn2 1,
    extendPolyPerm_mem_polynomialRankingClass (by omega) hdn2 (Equiv.swap 0 1)⟩

/-- **Intended-domain joint satisfiability witness**: on a non-degenerate `Bool` probability
space `(μ = (2⁻¹) • Measure.count)` and concrete `1`-lie admissible oracle
`canonicalTruthfulOracle target`, all hypotheses of Theorem 1.1 (`n = 3, k = 1`) and Theorem 1.2
(`n = 4, d = 2, k = 1, H = polynomialRankingClass 4 2`) are jointly satisfied without vacuity. -/
theorem joint_hypotheses_nonvacuous_witness :
    let μ : Measure Bool := ((2 : ℝ≥0∞)⁻¹) • Measure.count
    let target₃ : Equiv.Perm (Fin 3) := cyclePerm 3 (by omega) 0
    let target₄ : Equiv.Perm (Fin 4) := extendPolyPerm (by omega : 2 ≤ 4) (Equiv.swap 0 1)
    let L₃ : Bool → DetLearner 3 := fun b cs ↦ if b then arbitraryRankingLearner cs else 1
    let L₄ : Bool → DetLearner 4 :=
      fun b cs ↦ if b then geometricLearner (polynomialRankingClass 4 2) 2 cs else 1
    IsProbabilityMeasure μ ∧
    IsMeasurableLearner L₃ ∧
    IsMeasurableLearner L₄ ∧
    IsAdmissibleOracle 1 target₃ (canonicalTruthfulOracle target₃) ∧
    IsAdmissibleOracle 1 target₄ (canonicalTruthfulOracle target₄) ∧
    target₄ ∈ polynomialRankingClass 4 2 ∧
    IsGeometricRankingClass 2 (polynomialRankingClass 4 2) := by
  let μ : Measure Bool := ((2 : ℝ≥0∞)⁻¹) • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change ((2 : ℝ≥0∞)⁻¹) * Measure.count (Set.univ : Set Bool) = 1
    rw [Measure.count_univ]
    simp [ENNReal.inv_mul_cancel]
  have hmeas₃ : IsMeasurableLearner (fun b : Bool ↦ fun cs ↦
      if b then arbitraryRankingLearner cs else (1 : Equiv.Perm (Fin 3))) := by
    rw [isMeasurableLearner_def]
    intro _ _
    exact MeasurableSet.of_discrete
  have hmeas₄ : IsMeasurableLearner (fun b : Bool ↦ fun cs ↦
      if b then geometricLearner (polynomialRankingClass 4 2) 2 cs else
        (1 : Equiv.Perm (Fin 4))) := by
    rw [isMeasurableLearner_def]
    intro _ _
    exact MeasurableSet.of_discrete
  exact ⟨hprob, hmeas₃, hmeas₄,
    isAdmissibleOracle_canonicalTruthfulOracle 1 _,
    isAdmissibleOracle_canonicalTruthfulOracle 1 _,
    extendPolyPerm_mem_polynomialRankingClass (by omega) (by omega) (Equiv.swap 0 1),
    isGeometricRankingClass_polynomialRankingClass 4 2⟩

end Papers.arxiv_2608_21579
