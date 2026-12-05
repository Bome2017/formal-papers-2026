module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Darya Melnyk, Maciej Pacut,
   Stefan Schmid, "Online Graph Embedding in Star Graphs", arXiv:2605.17051,
   https://arxiv.org/abs/2605.17051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.DataStructure.Online.Behavioral
public import Papers.arxiv_2605_17051.Deterministic
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Finset.Card

/-!
# Randomized PivotTracking and the `11/9` Upper Bound

This module formalizes Section 4.2 (`alg:rand_leadertracking`, `th:rand-ub`) of
Julien Dallot, Darya Melnyk, Maciej Pacut, and Stefan Schmid,
*Online Graph Embedding in Star Graphs* (`arXiv:2605.17051`):

* Algorithm 2 (`alg:rand_leadertracking`): Randomized PivotTracking as a
  `Cslib.DataStructure.Online.BehavioralStrategy`.
* Theorem 4 (`th:rand-ub`): Randomized PivotTracking is `11/9`-competitive against the oblivious
  adversary (zero additive constant).

## Proof notes

The proof tracks the center-node marginal `centerPMF r μ` across the unique block decomposition
`σ = Γ* (E+ Γ+)* E*` from `Deterministic.lean`. At the end of every block, the candidate set `C`
satisfies `C.card ∈ {1, 2}` and when `C.card = 2` (ambiguous block), each candidate has center
probability at least `1/3` (we also prove `ambiguous_block_nonuniform_witness`, showing that an
ambiguous block with `ε = 2` yields probabilities `7/18` and `11/18` rather than uniform `1/2`).
Pairing this invariant with the block potential `Φ(C) = 0` for `|C| = 1` and `Φ(C) = 1/3` for
`|C| = 2` gives `E[ALG(B)] + Φ(C_end) ≤ (11/9) * OPT*(B) + Φ(C_start)` on every block `B`.

## Main definitions

* `Papers.arxiv_2605_17051.randomizedPivotTracking`: Algorithm 2 as a
  `Cslib.DataStructure.Online.BehavioralStrategy`.
* `Papers.arxiv_2605_17051.centerPMF`: marginal distribution of the central guest node.

## Main results

* `Papers.arxiv_2605_17051.randomizedPivotTracking_isCompetitive`: Theorem 4 (`th:rand-ub`).
* `Papers.arxiv_2605_17051.ambiguous_block_nonuniform_witness`: explicit finite witness showing
  that after an ambiguous block with two expensive requests, the center distribution is
  `(7/18, 11/18)`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2605_17051

open Cslib.DataStructure.Online
open Cslib.Probability

section RandomizedAlgorithm

variable {X H : Type} [DecidableEq X] [DecidableEq H]

/-- Randomized PivotTracking (Algorithm 2, `alg:rand_leadertracking`) as a behavioural randomized
online strategy. On intersection steps with the current center outside `C ∩ req`, it migrates
uniformly at random to an element of `C ∩ req`. On union steps, it uniformly chooses among keeping
the current center or migrating either endpoint of `req` to the center. -/
noncomputable abbrev randomizedPivotTracking (r : H) :
    BehavioralStrategy (starEmbeddingProblem (X := X) r) where
  Mem := (X ≃ H) × Finset X
  ValidMem m := m.1.symm r ∈ m.2
  project m := m.1
  init φ₀ := (φ₀, {φ₀.symm r})
  step m req :=
    if h : isIntersection m.2 req then
      let C' := m.2 ∩ req.toFinset
      if m.1.symm r ∈ C' then PMF.pure (m.1, C')
      else (PMF.uniformOfFinset C' (isIntersection_nonempty h)).map
        fun x ↦ (moveToCenter r m.1 x, C')
    else
      (PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset) (Finset.insert_nonempty _ _)).map
        fun x ↦ (moveToCenter r m.1 x, m.2 ∪ req.toFinset)
  valid_init _ := ⟨Finset.mem_singleton_self _, rfl⟩
  valid_step {m} req hm m' hm' := by
    refine ⟨?_, trivial⟩
    by_cases h : isIntersection m.2 req
    · simp only [h, ↓reduceDIte] at hm'
      split_ifs at hm' with hmem
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hm'
        subst hm'
        exact hmem
      · rw [PMF.mem_support_map_iff] at hm'
        obtain ⟨x, hx, rfl⟩ := hm'
        rw [PMF.mem_support_uniformOfFinset_iff] at hx
        simpa [moveToCenter_symm_center] using hx
    · simp only [h, ↓reduceDIte] at hm'
      rw [PMF.mem_support_map_iff] at hm'
      obtain ⟨x, hx, rfl⟩ := hm'
      rw [PMF.mem_support_uniformOfFinset_iff, Finset.mem_insert] at hx
      rw [moveToCenter_symm_center]
      rcases hx with rfl | hx
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ hx

/-- Marginal probability distribution of the central guest node induced by a memory distribution
`μ`. -/
noncomputable def centerPMF (r : H) (μ : PMF ((X ≃ H) × Finset X)) : PMF X :=
  μ.map fun m ↦ m.1.symm r

/-- Predicate asserting that every memory `(φ, C')` in the support of `μ` has candidate set `C` and
satisfies the representation invariant `φ.symm r ∈ C`. -/
def HasCandSet (r : H) (C : Finset X) (μ : PMF ((X ≃ H) × Finset X)) : Prop :=
  ∀ m ∈ μ.support, m.2 = C ∧ m.1.symm r ∈ C

private theorem hasCandSet_validMem {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) :
    ∀ m ∈ μ.support, (randomizedPivotTracking r).ValidMem m := by
  intro m hm
  obtain ⟨h2, hmem⟩ := h m hm
  change m.1.symm r ∈ m.2
  rw [h2]
  exact hmem

private theorem hasCandSet_pure_init (r : H) (φ₀ : X ≃ H) :
    HasCandSet r {φ₀.symm r} (PMF.pure ((randomizedPivotTracking r).init φ₀)) := by
  intro m hm
  rw [PMF.support_pure, Set.mem_singleton_iff] at hm
  subst hm
  exact ⟨rfl, Finset.mem_singleton_self _⟩

private theorem hasCandSet_step {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) (req : Request X) :
    HasCandSet r (candStep C req)
      (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) := by
  intro m' hm'
  obtain ⟨m, hm, hm's⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm'
  obtain ⟨hC, hmem⟩ := h m hm
  have hval : (randomizedPivotTracking r).ValidMem m' :=
    ((randomizedPivotTracking r).valid_step req (by change m.1.symm r ∈ m.2; rw [hC]; exact hmem)
      m' hm's).1
  have hm'2 : m'.2 = candStep C req := by
    change m' ∈ (if hint : isIntersection m.2 req then
        let C' := m.2 ∩ req.toFinset
        if m.1.symm r ∈ C' then PMF.pure (m.1, C')
        else (PMF.uniformOfFinset C' (isIntersection_nonempty hint)).map
          fun x ↦ (moveToCenter r m.1 x, C')
      else
        (PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset) (Finset.insert_nonempty _ _)).map
          fun x ↦ (moveToCenter r m.1 x, m.2 ∪ req.toFinset)).support at hm's
    rw [hC] at hm's
    by_cases hint : isIntersection C req
    · rw [candStep_of_isIntersection hint]
      simp only [hint, ↓reduceDIte] at hm's
      split_ifs at hm's
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hm's
        rw [hm's]
      · rw [PMF.mem_support_map_iff] at hm's
        obtain ⟨x, -, rfl⟩ := hm's
        rfl
    · rw [candStep_of_not_isIntersection hint]
      simp only [hint, ↓reduceDIte] at hm's
      rw [PMF.mem_support_map_iff] at hm's
      obtain ⟨x, -, rfl⟩ := hm's
      rfl
  refine ⟨hm'2, ?_⟩
  rw [← hm'2]
  exact hval

private theorem hasCandSet_runMemDist {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) (reqs : List (Request X)) :
    HasCandSet r (candSetFrom C reqs) ((randomizedPivotTracking r).runMemDist μ reqs) := by
  induction reqs generalizing C μ with
  | nil =>
    rw [candSetFrom_nil, BehavioralStrategy.runMemDist_nil (B := randomizedPivotTracking r)]
    exact h
  | cons req reqs ih =>
    rw [BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r), candSetFrom_cons]
    exact ih (hasCandSet_step h req)

/-! ### Step cost and center-marginal evolution lemmas -/

private theorem stepCost_le_two_of_support (r : H) {m : (X ≃ H) × Finset X}
    (req : Request X) {m' : (X ≃ H) × Finset X}
    (hm' : m' ∈ ((randomizedPivotTracking r).step m req).support) :
    (starEmbeddingProblem (X := X) r).stepCost m.1 req m'.1 ≤ 2 := by
  change m' ∈ (if hint : isIntersection m.2 req then
      let C' := m.2 ∩ req.toFinset
      if m.1.symm r ∈ C' then PMF.pure (m.1, C')
      else (PMF.uniformOfFinset C' (isIntersection_nonempty hint)).map
        fun x ↦ (moveToCenter r m.1 x, C')
    else
      (PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset) (Finset.insert_nonempty _ _)).map
        fun x ↦ (moveToCenter r m.1 x, m.2 ∪ req.toFinset)).support at hm'
  by_cases hint : isIntersection m.2 req
  · simp only [hint, ↓reduceDIte] at hm'
    split_ifs at hm' with hmem
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hm'
      subst hm'
      change starSwapDist r m.1 m.1 + serveCost r m.1 req ≤ 2
      rw [starSwapDist_self, serveCost_eq_ite,
        ite_eq_left (Request.mem_toFinset.mp (Finset.mem_inter.mp hmem).2)]
      omega
    · rw [PMF.mem_support_map_iff] at hm'
      obtain ⟨x, hx, rfl⟩ := hm'
      rw [PMF.mem_support_uniformOfFinset_iff, Finset.mem_inter, Request.mem_toFinset] at hx
      change starSwapDist r m.1 (moveToCenter r m.1 x) +
        serveCost r (moveToCenter r m.1 x) req ≤ 2
      rw [starSwapDist_moveToCenter, serveCost_eq_ite, moveToCenter_symm_center, ite_eq_left hx.2]
      split_ifs <;> omega
  · simp only [hint, ↓reduceDIte] at hm'
    rw [PMF.mem_support_map_iff] at hm'
    obtain ⟨x, hx, rfl⟩ := hm'
    rw [PMF.mem_support_uniformOfFinset_iff, Finset.mem_insert, Request.mem_toFinset] at hx
    change starSwapDist r m.1 (moveToCenter r m.1 x) +
      serveCost r (moveToCenter r m.1 x) req ≤ 2
    rw [starSwapDist_moveToCenter, serveCost_eq_ite, moveToCenter_symm_center]
    rcases hx with rfl | hx
    · rw [ite_eq_left rfl]; split_ifs <;> omega
    · rw [ite_eq_left hx]; split_ifs <;> omega

private theorem expectedCostDist_ne_top {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) (reqs : List (Request X)) :
    (randomizedPivotTracking r).expectedCostDist μ reqs ≠ ∞ := by
  have hle : (randomizedPivotTracking r).expectedCostDist μ reqs ≤ (2 : ℝ≥0∞) * reqs.length := by
    rw [BehavioralStrategy.expectedCostDist]
    calc ∑' m, μ m * (randomizedPivotTracking r).expectedCostFrom m reqs
        ≤ ∑' m, μ m * ((2 : ℝ≥0∞) * reqs.length) := by
          refine tsum_le_tsum fun m ↦ ?_
          by_cases hm : m ∈ μ.support
          · gcongr
            exact (randomizedPivotTracking r).expectedCostFrom_le_mul_length
              (fun _ r' m'' hm'' ↦ stepCost_le_two_of_support r r' hm'')
              (hasCandSet_validMem h m hm) reqs
          · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
      _ = (2 : ℝ≥0∞) * reqs.length := by
          rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)) hle

private theorem stepExpectedCost_union (r : H) {m : (X ≃ H) × Finset X}
    (hm : m.1.symm r ∈ m.2) {req : Request X} (h : ¬ isIntersection m.2 req) :
    (randomizedPivotTracking r).stepExpectedCost m req = 2 := by
  rw [BehavioralStrategy.stepExpectedCost]
  have hstep : (randomizedPivotTracking r).step m req =
      (PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset) (Finset.insert_nonempty _ _)).map
        fun x ↦ (moveToCenter r m.1 x, m.2 ∪ req.toFinset) := by
    change (if hint : isIntersection m.2 req then _ else _) = _
    simp only [h, ↓reduceDIte]
  rw [hstep, Cslib.Probability.PMF.tsum_map_mul]
  have hnotmem : m.1.symm r ∉ req := by
    intro hmem
    exact h ((isIntersection_iff_exists_mem m.2 req).mpr ⟨m.1.symm r, hm, hmem⟩)
  have hconst : ∀ x,
      PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset) (Finset.insert_nonempty _ _) x *
          ((starEmbeddingProblem (X := X) r).stepCost m.1 req (moveToCenter r m.1 x) : ℝ≥0∞) =
        PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset) (Finset.insert_nonempty _ _) x *
          (2 : ℝ≥0∞) := by
    intro x
    by_cases hx : x ∈ insert (m.1.symm r) req.toFinset
    · congr 1
      have hsc : (starEmbeddingProblem (X := X) r).stepCost m.1 req (moveToCenter r m.1 x) = 2 := by
        change starSwapDist r m.1 (moveToCenter r m.1 x) +
          serveCost r (moveToCenter r m.1 x) req = 2
        rw [starSwapDist_moveToCenter, serveCost_eq_ite, moveToCenter_symm_center]
        rw [Finset.mem_insert, Request.mem_toFinset] at hx
        rcases hx with rfl | hx
        · rw [ite_eq_left rfl, ite_eq_right hnotmem]
        · have hne : m.1.symm r ≠ x := fun heq ↦ hnotmem (heq ▸ hx)
          rw [ite_eq_right hne, ite_eq_left hx]
      exact_mod_cast hsc
    · rw [PMF.uniformOfFinset_apply, ite_eq_right hx, zero_mul, zero_mul]
  simp_rw [hconst]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem stepExpectedCost_inter (r : H) {m : (X ≃ H) × Finset X}
    {req : Request X} (h : isIntersection m.2 req) :
    (randomizedPivotTracking r).stepExpectedCost m req =
      if m.1.symm r ∈ m.2 ∩ req.toFinset then 1 else 2 := by
  rw [BehavioralStrategy.stepExpectedCost]
  have hstep : (randomizedPivotTracking r).step m req =
      if m.1.symm r ∈ m.2 ∩ req.toFinset then PMF.pure (m.1, m.2 ∩ req.toFinset)
      else (PMF.uniformOfFinset (m.2 ∩ req.toFinset) (isIntersection_nonempty h)).map
        fun x ↦ (moveToCenter r m.1 x, m.2 ∩ req.toFinset) := by
    change (if hint : isIntersection m.2 req then _ else _) = _
    simp only [h, ↓reduceDIte]
  rw [hstep]
  split_ifs with hmem
  · rw [tsum_eq_single (m.1, m.2 ∩ req.toFinset) (fun _ hne ↦ by
      simp [PMF.pure_apply_of_ne _ _ hne])]
    rw [PMF.pure_apply_self, one_mul]
    have hsc : (starEmbeddingProblem (X := X) r).stepCost m.1 req m.1 = 1 := by
      change starSwapDist r m.1 m.1 + serveCost r m.1 req = 1
      rw [starSwapDist_self, serveCost_eq_ite,
        ite_eq_left (Request.mem_toFinset.mp (Finset.mem_inter.mp hmem).2)]
    exact_mod_cast hsc
  · rw [Cslib.Probability.PMF.tsum_map_mul]
    have hconst : ∀ x,
        PMF.uniformOfFinset (m.2 ∩ req.toFinset) (isIntersection_nonempty h) x *
            ((starEmbeddingProblem (X := X) r).stepCost m.1 req (moveToCenter r m.1 x) : ℝ≥0∞) =
          PMF.uniformOfFinset (m.2 ∩ req.toFinset) (isIntersection_nonempty h) x * (2 : ℝ≥0∞) := by
      intro x
      by_cases hx : x ∈ m.2 ∩ req.toFinset
      · congr 1
        have hne : m.1.symm r ≠ x := fun heq ↦ hmem (heq ▸ hx)
        have hsc :
            (starEmbeddingProblem (X := X) r).stepCost m.1 req (moveToCenter r m.1 x) = 2 := by
          change starSwapDist r m.1 (moveToCenter r m.1 x) +
            serveCost r (moveToCenter r m.1 x) req = 2
          rw [starSwapDist_moveToCenter, ite_eq_right hne, serveCost_eq_ite,
            moveToCenter_symm_center,
            ite_eq_left (Request.mem_toFinset.mp (Finset.mem_inter.mp hx).2)]
        exact_mod_cast hsc
      · rw [PMF.uniformOfFinset_apply, ite_eq_right hx, zero_mul, zero_mul]
    simp_rw [hconst]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [DecidableEq H] in
private theorem centerPMF_apply_eq (r : H) (μ : PMF ((X ≃ H) × Finset X)) (x : X) :
    centerPMF r μ x = ∑' m, μ m * if m.1.symm r = x then 1 else 0 := by
  unfold centerPMF
  rw [PMF.map_apply]
  refine tsum_congr fun m ↦ ?_
  by_cases h : x = m.1.symm r
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

omit [DecidableEq X] [DecidableEq H] in
private theorem centerPMF_apply_eq_zero_of_notMem {r : H} {C : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ) {x : X} (hx : x ∉ C) :
    centerPMF r μ x = 0 := by
  classical
  rw [centerPMF_apply_eq]
  refine tsum_eq_zero_iff.mpr fun m ↦ ?_
  by_cases hm : m ∈ μ.support
  · have hmem := (h m hm).2
    have hne : m.1.symm r ≠ x := fun heq ↦ hx (heq ▸ hmem)
    rw [ite_eq_right hne, mul_zero]
  · rw [(PMF.apply_eq_zero_iff μ m).mpr hm, zero_mul]

omit [DecidableEq X] [DecidableEq H] in
private theorem sum_centerPMF_eq_one {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) :
    ∑ x ∈ C, centerPMF r μ x = 1 := by
  rw [← (centerPMF r μ).tsum_coe, tsum_eq_sum]
  intro x hx
  exact centerPMF_apply_eq_zero_of_notMem h hx

omit [DecidableEq X] [DecidableEq H] in
private theorem sum_centerPMF_toReal_eq_one {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) :
    ∑ x ∈ C, (centerPMF r μ x).toReal = 1 := by
  have h1 := sum_centerPMF_eq_one h
  rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x), h1, ENNReal.toReal_one]

omit [DecidableEq X] [DecidableEq H] in
private theorem sum_centerPMF_subset_le_one {r : H} {C S : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ) (hSC : S ⊆ C) :
    ∑ x ∈ S, (centerPMF r μ x).toReal ≤ 1 := by
  rw [← sum_centerPMF_toReal_eq_one h]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSC (fun _ _ _ ↦ ENNReal.toReal_nonneg)

omit [DecidableEq H] in
private theorem tsum_mul_indicator_finset (r : H) (μ : PMF ((X ≃ H) × Finset X)) (S : Finset X) :
    (∑' m, μ m * (if m.1.symm r ∈ S then (1 : ℝ≥0∞) else 0)) = ∑ x ∈ S, centerPMF r μ x := by
  have hswap : ∀ (T : Finset X) (f : X → (X ≃ H) × Finset X → ℝ≥0∞),
      (∑ x ∈ T, ∑' m, f x m) = ∑' m, ∑ x ∈ T, f x m := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, ih, ← tsum_add]
  simp_rw [centerPMF_apply_eq]
  rw [hswap]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hm : m.1.symm r ∈ S
  · rw [ite_eq_left hm, Finset.sum_eq_single (m.1.symm r)]
    · rw [ite_eq_left rfl]
    · intro x _ hne; rw [ite_eq_right hne.symm]
    · intro hnot; exact (hnot hm).elim
  · rw [ite_eq_right hm]
    refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
    have hne : m.1.symm r ≠ x := fun heq ↦ hm (heq ▸ hx)
    rw [ite_eq_right hne]

private theorem centerPMF_step_union {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) {req : Request X} (hnot : ¬ isIntersection C req) (x : X) :
    centerPMF r (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) x =
      if x ∈ req.toFinset then (3 : ℝ≥0∞)⁻¹ else (3 : ℝ≥0∞)⁻¹ * centerPMF r μ x := by
  unfold centerPMF
  rw [PMF.map_bind, PMF.bind_apply]
  have hterm : ∀ m,
      μ m * (((randomizedPivotTracking r).step m req).map fun m' ↦ m'.1.symm r) x =
        μ m * (if x ∈ req.toFinset then (3 : ℝ≥0∞)⁻¹
          else if m.1.symm r = x then (3 : ℝ≥0∞)⁻¹ else 0) := by
    intro m
    by_cases hm : m ∈ μ.support
    · obtain ⟨hC, hmem⟩ := h m hm
      have hnotm : ¬ isIntersection m.2 req := by rw [hC]; exact hnot
      have hstep : (randomizedPivotTracking r).step m req =
          (PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset)
            (Finset.insert_nonempty _ _)).map
            fun z ↦ (moveToCenter r m.1 z, m.2 ∪ req.toFinset) := by
        change (if hint : isIntersection m.2 req then _ else _) = _
        simp only [hnotm, ↓reduceDIte]
      have hmap : (((randomizedPivotTracking r).step m req).map fun m' ↦ m'.1.symm r) =
          PMF.uniformOfFinset (insert (m.1.symm r) req.toFinset)
            (Finset.insert_nonempty _ _) := by
        rw [hstep, PMF.map_comp]
        have hid : ((fun m' : (X ≃ H) × Finset X ↦ m'.1.symm r) ∘
            fun z ↦ (moveToCenter r m.1 z, m.2 ∪ req.toFinset)) = id := by
          funext z; simp [moveToCenter_symm_center]
        rw [hid, PMF.map_id]
      rw [hmap]
      have hnot_in : m.1.symm r ∉ req.toFinset := by
        intro hin
        exact hnot ((isIntersection_iff_exists_mem C req).mpr
          ⟨m.1.symm r, hmem, Request.mem_toFinset.mp hin⟩)
      have hcard : (insert (m.1.symm r) req.toFinset).card = 3 := by
        rw [Finset.card_insert_of_notMem hnot_in, req.card_toFinset]
      congr 1
      by_cases hx : x ∈ req.toFinset
      · rw [ite_eq_left hx, PMF.uniformOfFinset_apply, ite_eq_left (Finset.mem_insert_of_mem hx),
          hcard]
        norm_num
      · rw [ite_eq_right hx]
        by_cases hxm : m.1.symm r = x
        · subst hxm
          rw [ite_eq_left rfl, PMF.uniformOfFinset_apply, ite_eq_left (Finset.mem_insert_self _ _),
            hcard]
          norm_num
        · have hnot_ins : x ∉ insert (m.1.symm r) req.toFinset := by
            simp [Finset.mem_insert, Ne.symm hxm, hx]
          rw [ite_eq_right hxm, PMF.uniformOfFinset_apply, ite_eq_right hnot_ins]
    · rw [(PMF.apply_eq_zero_iff μ m).mpr hm, zero_mul, zero_mul]
  simp_rw [hterm]
  by_cases hx : x ∈ req.toFinset
  · simp only [ite_eq_left hx]
    rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  · simp only [ite_eq_right hx]
    have hmul : ∀ m, μ m * (if m.1.symm r = x then (3 : ℝ≥0∞)⁻¹ else 0) =
        (3 : ℝ≥0∞)⁻¹ * (μ m * if m.1.symm r = x then 1 else 0) := by
      intro m
      split_ifs <;> ring
    simp_rw [hmul, ENNReal.tsum_mul_left]
    rw [← centerPMF_apply_eq]
    rfl

private theorem centerPMF_step_inter {r : H} {C : Finset X} {μ : PMF ((X ≃ H) × Finset X)}
    (h : HasCandSet r C μ) {req : Request X} (hint : isIntersection C req) (x : X) :
    centerPMF r (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) x =
      if x ∈ C ∩ req.toFinset then
        centerPMF r μ x +
          ((C ∩ req.toFinset).card : ℝ≥0∞)⁻¹ *
            (∑' m, μ m * (if m.1.symm r ∈ C ∩ req.toFinset then 0 else 1))
      else 0 := by
  set C' := C ∩ req.toFinset
  have hne : C'.Nonempty := isIntersection_nonempty hint
  unfold centerPMF
  rw [PMF.map_bind, PMF.bind_apply]
  have hterm : ∀ m,
      μ m * (((randomizedPivotTracking r).step m req).map fun m' ↦ m'.1.symm r) x =
        if x ∈ C' then
          μ m * (if m.1.symm r = x then 1 else 0) +
            ((C'.card : ℝ≥0∞)⁻¹ * (μ m * if m.1.symm r ∈ C' then 0 else 1))
        else 0 := by
    intro m
    by_cases hm : m ∈ μ.support
    · obtain ⟨hC, -⟩ := h m hm
      have hstep : (randomizedPivotTracking r).step m req =
          if m.1.symm r ∈ C' then PMF.pure (m.1, C')
          else (PMF.uniformOfFinset C' hne).map fun z ↦ (moveToCenter r m.1 z, C') := by
        change (if hint' : isIntersection m.2 req then _ else _) = _
        simp only [hC, hint, ↓reduceDIte, C']
      have hmap : (((randomizedPivotTracking r).step m req).map fun m' ↦ m'.1.symm r) =
          if m.1.symm r ∈ C' then PMF.pure (m.1.symm r) else PMF.uniformOfFinset C' hne := by
        rw [hstep]
        split_ifs
        · rw [PMF.pure_map]
        · rw [PMF.map_comp]
          have hid : ((fun m' : (X ≃ H) × Finset X ↦ m'.1.symm r) ∘
              fun z ↦ (moveToCenter r m.1 z, C')) = id := by
            funext z; simp [moveToCenter_symm_center]
          rw [hid, PMF.map_id]
      rw [hmap]
      by_cases hx : x ∈ C'
      · rw [ite_eq_left hx]
        by_cases hmc : m.1.symm r ∈ C'
        · rw [ite_eq_left hmc, ite_eq_left hmc, mul_zero, mul_zero, add_zero, PMF.pure_apply]
          by_cases heq : m.1.symm r = x
          · rw [ite_eq_left heq.symm, ite_eq_left heq, mul_one]
          · rw [ite_eq_right (Ne.symm heq), ite_eq_right heq, mul_zero]
        · have hne_x : m.1.symm r ≠ x := fun heq ↦ hmc (heq ▸ hx)
          rw [ite_eq_right hmc, ite_eq_right hmc, ite_eq_right hne_x, mul_zero, zero_add,
            mul_one, PMF.uniformOfFinset_apply, ite_eq_left hx]
          ring
      · rw [ite_eq_right hx]
        by_cases hmc : m.1.symm r ∈ C'
        · have hne_x : x ≠ m.1.symm r := fun heq ↦ hx (heq ▸ hmc)
          rw [ite_eq_left hmc, PMF.pure_apply_of_ne _ _ hne_x, mul_zero]
        · rw [ite_eq_right hmc, PMF.uniformOfFinset_apply, ite_eq_right hx, mul_zero]
    · rw [(PMF.apply_eq_zero_iff μ m).mpr hm, zero_mul]
      split_ifs <;> simp
  simp_rw [hterm]
  by_cases hx : x ∈ C'
  · simp only [ite_eq_left hx]
    rw [tsum_add, ENNReal.tsum_mul_left, ← centerPMF_apply_eq]
    rfl
  · simp only [ite_eq_right hx, tsum_zero]

omit [DecidableEq H] in
private theorem tsum_complement_indicator_toReal (r : H) (S : Finset X)
    (μ : PMF ((X ≃ H) × Finset X)) :
    (∑' m, μ m * (if m.1.symm r ∈ S then (0 : ℝ≥0∞) else 1)).toReal =
      1 - ∑ x ∈ S, (centerPMF r μ x).toReal := by
  have hadd :
      (∑' m, μ m * (if m.1.symm r ∈ S then (1 : ℝ≥0∞) else 0)) +
        (∑' m, μ m * (if m.1.symm r ∈ S then (0 : ℝ≥0∞) else 1)) = 1 := by
    rw [← tsum_add]
    have h1 : ∀ m, μ m * (if m.1.symm r ∈ S then (1 : ℝ≥0∞) else 0) +
        μ m * (if m.1.symm r ∈ S then (0 : ℝ≥0∞) else 1) = μ m := by
      intro m; split_ifs <;> simp
    simp_rw [h1, μ.tsum_coe]
  rw [tsum_mul_indicator_finset] at hadd
  have hne1 : (∑ x ∈ S, centerPMF r μ x) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (hadd ▸ le_self_add)
  have hne2 : (∑' m, μ m * (if m.1.symm r ∈ S then (0 : ℝ≥0∞) else 1)) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (hadd ▸ le_add_self)
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x),
    ENNReal.toReal_one] at hreal
  linarith

private theorem stepExpectedCost_dist_union_toReal {r : H} {C : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ)
    {req : Request X} (hnot : ¬ isIntersection C req) :
    (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req).toReal = 2 := by
  have htsum : (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req) = 2 := by
    have hcongr : ∀ m, μ m * (randomizedPivotTracking r).stepExpectedCost m req = μ m * 2 := by
      intro m
      by_cases hm : m ∈ μ.support
      · obtain ⟨hC, hmem⟩ := h m hm
        rw [stepExpectedCost_union r (by rw [hC]; exact hmem) (by rw [hC]; exact hnot)]
      · rw [(PMF.apply_eq_zero_iff μ m).mpr hm, zero_mul, zero_mul]
    simp_rw [hcongr, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  rw [htsum]
  norm_num

private theorem stepExpectedCost_dist_inter_toReal {r : H} {C : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ)
    {req : Request X} (hint : isIntersection C req) :
    (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req).toReal =
      2 - ∑ x ∈ C ∩ req.toFinset, (centerPMF r μ x).toReal := by
  set C' := C ∩ req.toFinset
  have htsum : (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req) =
      1 + ∑' m, μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1) := by
    have hcongr : ∀ m, μ m * (randomizedPivotTracking r).stepExpectedCost m req =
        μ m + μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1) := by
      intro m
      by_cases hm : m ∈ μ.support
      · obtain ⟨hC, -⟩ := h m hm
        rw [stepExpectedCost_inter r (by rw [hC]; exact hint), hC]
        split_ifs <;> ring
      · rw [(PMF.apply_eq_zero_iff μ m).mpr hm, zero_mul, zero_mul, add_zero]
    simp_rw [hcongr, tsum_add, μ.tsum_coe]
  have hne : (∑' m, μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1)) ≠ ∞ := by
    have hle : (∑' m, μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1)) ≤ 1 := by
      calc ∑' m, μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1)
          ≤ ∑' m, μ m * 1 := tsum_le_tsum fun m ↦ by split_ifs <;> simp
        _ = 1 := by simp [μ.tsum_coe]
    exact ne_top_of_le_ne_top (by simp) hle
  rw [htsum, ENNReal.toReal_add (by simp) hne, ENNReal.toReal_one,
    tsum_complement_indicator_toReal r C' μ]
  ring

private theorem centerPMF_step_inter_toReal {r : H} {C : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ)
    {req : Request X} (hint : isIntersection C req) {x : X} (hx : x ∈ C ∩ req.toFinset) :
    (centerPMF r (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) x).toReal =
      (centerPMF r μ x).toReal +
        (1 - ∑ y ∈ C ∩ req.toFinset, (centerPMF r μ y).toReal) /
          ((C ∩ req.toFinset).card : ℝ) := by
  set C' := C ∩ req.toFinset
  rw [centerPMF_step_inter h hint x, ite_eq_left hx]
  have hne_c : (C'.card : ℝ≥0∞)⁻¹ ≠ ∞ := by
    have hpos : 0 < C'.card := Finset.card_pos.mpr (isIntersection_nonempty hint)
    exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos.ne')
  have hne_t : (∑' m, μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1)) ≠ ∞ := by
    have hle : (∑' m, μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1)) ≤ 1 := by
      calc ∑' m, μ m * (if m.1.symm r ∈ C' then (0 : ℝ≥0∞) else 1)
          ≤ ∑' m, μ m * 1 := tsum_le_tsum fun m ↦ by split_ifs <;> simp
        _ = 1 := by simp [μ.tsum_coe]
    exact ne_top_of_le_ne_top (by simp) hle
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top hne_c hne_t),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    tsum_complement_indicator_toReal r C' μ, div_eq_inv_mul]

private theorem centerPMF_step_union_toReal {r : H} {C : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ)
    {req : Request X} (hnot : ¬ isIntersection C req) (x : X) :
    (centerPMF r (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) x).toReal =
      if x ∈ req.toFinset then (1 / 3 : ℝ) else (centerPMF r μ x).toReal / 3 := by
  rw [centerPMF_step_union h hnot x]
  by_cases hx : x ∈ req.toFinset
  · rw [ite_eq_left hx, ite_eq_left hx, ENNReal.toReal_inv]
    norm_num
  · rw [ite_eq_right hx, ite_eq_right hx, ENNReal.toReal_mul, ENNReal.toReal_inv]
    norm_num
    ring

private theorem expectedCostDist_cons_toReal {r : H} {C : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ)
    (req : Request X) (reqs : List (Request X)) :
    ((randomizedPivotTracking r).expectedCostDist μ (req :: reqs)).toReal =
      (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req).toReal +
        ((randomizedPivotTracking r).expectedCostDist
          (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) reqs).toReal := by
  rw [BehavioralStrategy.expectedCostDist_cons (B := randomizedPivotTracking r)]
  have hne1 : (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req) ≠ ∞ := by
    have hle : (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req) ≤ 2 := by
      calc ∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req
          ≤ ∑' m, μ m * 2 := by
            refine tsum_le_tsum fun m ↦ ?_
            by_cases hm : m ∈ μ.support
            · gcongr
              exact (randomizedPivotTracking r).stepExpectedCost_le
                (fun _ r' m'' hm'' ↦ stepCost_le_two_of_support r r' hm'')
                (hasCandSet_validMem h m hm) req
            · simp [(PMF.apply_eq_zero_iff μ m).mpr hm]
        _ = 2 := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    exact ne_top_of_le_ne_top (by norm_num) hle
  have hne2 := expectedCostDist_ne_top (hasCandSet_step h req) reqs
  exact ENNReal.toReal_add hne1 hne2

private theorem expectedCostDist_append_toReal {r : H} {C : Finset X}
    {μ : PMF ((X ≃ H) × Finset X)} (h : HasCandSet r C μ)
    (reqs₁ reqs₂ : List (Request X)) :
    ((randomizedPivotTracking r).expectedCostDist μ (reqs₁ ++ reqs₂)).toReal =
      ((randomizedPivotTracking r).expectedCostDist μ reqs₁).toReal +
        ((randomizedPivotTracking r).expectedCostDist
          ((randomizedPivotTracking r).runMemDist μ reqs₁) reqs₂).toReal := by
  rw [BehavioralStrategy.expectedCostDist_append (B := randomizedPivotTracking r)]
  exact ENNReal.toReal_add (expectedCostDist_ne_top h reqs₁)
    (expectedCostDist_ne_top (hasCandSet_runMemDist h reqs₁) reqs₂)

/-! ### Multi-step union, intersection, and amortized block analysis -/

private theorem rand_all_union (r : H) (C : Finset X) (μ : PMF ((X ≃ H) × Finset X))
    (h : HasCandSet r C μ) (rs : List (Request X))
    (hE : tagRequests C rs = rs.map (·, false)) :
    let μ' := (randomizedPivotTracking r).runMemDist μ rs
    let C' := candSetFrom C rs
    ((randomizedPivotTracking r).expectedCostDist μ rs).toReal = 2 * (rs.length : ℝ) ∧
    optCostFrom C rs = 2 * rs.length ∧
    (∀ x ∈ C, (centerPMF r μ' x).toReal = (centerPMF r μ x).toReal / (3 : ℝ) ^ rs.length) ∧
    (∀ x ∈ C', x ∉ C → (1 : ℝ) / (3 : ℝ) ^ rs.length ≤ (centerPMF r μ' x).toReal) ∧
    (0 < rs.length → ∀ x : X, (centerPMF r μ' x).toReal ≤ 1 / 3) := by
  induction rs generalizing C μ with
  | nil =>
    refine ⟨?_, by simp, fun x _ ↦ ?_, fun x hx hnx ↦ ?_, fun h0 ↦ by simp at h0⟩
    · rw [BehavioralStrategy.expectedCostDist_nil (B := randomizedPivotTracking r)]; simp
    · rw [BehavioralStrategy.runMemDist_nil (B := randomizedPivotTracking r)]; simp
    · rw [candSetFrom_nil] at hx; exact (hnx hx).elim
  | cons req rs ih =>
    simp only [tagRequests_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hE
    have hnot : ¬ isIntersection C req := by simpa using hE.1
    set μ₁ := μ.bind fun m ↦ (randomizedPivotTracking r).step m req
    set C₁ := candStep C req
    have hC₁ : C₁ = C ∪ req.toFinset := candStep_of_not_isIntersection hnot
    have h1 : HasCandSet r C₁ μ₁ := hasCandSet_step h req
    obtain ⟨hcost_rs, hopt_rs, hold_rs, hnew_rs, hcap_rs⟩ := ih C₁ μ₁ h1 hE.2
    have hstep_cost := stepExpectedCost_dist_union_toReal h hnot
    have hdisj : Disjoint C req.toFinset := (not_isIntersection_iff_disjoint C req).mp hnot
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [expectedCostDist_cons_toReal h, hstep_cost, hcost_rs, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      ring
    · rw [optCostFrom_cons, ite_eq_right hnot, hopt_rs, List.length_cons]
      omega
    · intro x hxC
      have hxC₁ : x ∈ C₁ := by rw [hC₁]; exact Finset.mem_union_left _ hxC
      have hx_not_req : x ∉ req.toFinset := Finset.disjoint_left.mp hdisj hxC
      rw [BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r), hold_rs x hxC₁,
        centerPMF_step_union_toReal h hnot x, ite_eq_right hx_not_req, List.length_cons, pow_succ]
      ring
    · intro x hxC' hxnotC
      rw [BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r)]
      by_cases hxC₁ : x ∈ C₁
      · have hx_req : x ∈ req.toFinset := by
          rw [hC₁, Finset.mem_union] at hxC₁
          exact hxC₁.resolve_left hxnotC
        rw [hold_rs x hxC₁, centerPMF_step_union_toReal h hnot x, ite_eq_left hx_req,
          List.length_cons, pow_succ]
        have : (1 / 3 : ℝ) / (3 : ℝ) ^ rs.length = 1 / ((3 : ℝ) ^ rs.length * 3) := by ring
        rw [this]
      · rw [candSetFrom_cons] at hxC'
        have hle := hnew_rs x hxC' hxC₁
        have hpow : (1 : ℝ) / (3 : ℝ) ^ (rs.length + 1) ≤ (1 : ℝ) / (3 : ℝ) ^ rs.length := by
          gcongr
          · norm_num
          · exact Nat.le_succ _
        rw [List.length_cons]
        exact le_trans hpow hle
    · intro _ x
      rw [BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r)]
      cases hrs : rs with
      | nil =>
        rw [BehavioralStrategy.runMemDist_nil (B := randomizedPivotTracking r),
          centerPMF_step_union_toReal h hnot x]
        split_ifs
        · exact le_rfl
        · have hle1 : (centerPMF r μ x).toReal ≤ 1 := by
            have := PMF.coe_le_one (centerPMF r μ) x
            have h1' := ENNReal.toReal_mono (by simp) this
            simpa using h1'
          linarith
      | cons r' rs' =>
        rw [← hrs]
        exact hcap_rs (by simp [hrs]) x

private theorem rand_all_inter_card_one (r : H) (C : Finset X) (μ : PMF ((X ≃ H) × Finset X))
    (h : HasCandSet r C μ) (hcard : C.card = 1) (rs : List (Request X))
    (hG : tagRequests C rs = rs.map (·, true)) :
    candSetFrom C rs = C ∧
    (randomizedPivotTracking r).runMemDist μ rs = μ ∧
    ((randomizedPivotTracking r).expectedCostDist μ rs).toReal = (rs.length : ℝ) ∧
    optCostFrom C rs = rs.length := by
  induction rs generalizing C μ with
  | nil =>
    refine ⟨candSetFrom_nil C, BehavioralStrategy.runMemDist_nil (B := randomizedPivotTracking r) μ,
      ?_, by simp⟩
    rw [BehavioralStrategy.expectedCostDist_nil (B := randomizedPivotTracking r)]; simp
  | cons req rs ih =>
    simp only [tagRequests_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hG
    have hint : isIntersection C req := by simpa using hG.1
    have hsub : candStep C req ⊆ C := by
      rw [candStep_of_isIntersection hint]; exact Finset.inter_subset_left
    have hne : (candStep C req).Nonempty := by
      rw [candStep_of_isIntersection hint]; exact isIntersection_nonempty hint
    have heqC : candStep C req = C := by
      apply Finset.eq_of_subset_of_card_le hsub
      have hpos : 1 ≤ (candStep C req).card := Finset.card_pos.mpr hne
      omega
    have hinter_eq : C ∩ req.toFinset = C := by
      rw [← candStep_of_isIntersection hint, heqC]
    have hstep_pure : (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) = μ := by
      have hcongr : ∀ m ∈ μ.support, (randomizedPivotTracking r).step m req = PMF.pure m := by
        intro m hm
        obtain ⟨hC, hmem⟩ := h m hm
        change (if hint' : isIntersection m.2 req then
            let C' := m.2 ∩ req.toFinset
            if m.1.symm r ∈ C' then PMF.pure (m.1, C') else _
          else _) = PMF.pure m
        simp only [hC, hint, ↓reduceDIte, hinter_eq, hmem, ↓reduceIte]
        rcases m with ⟨φ, C'⟩
        simp only at hC
        subst hC
        rfl
      ext m'
      rw [PMF.bind_apply]
      have hterm : ∀ m, μ m * (randomizedPivotTracking r).step m req m' =
          μ m * PMF.pure m m' := by
        intro m
        by_cases hm : m ∈ μ.support
        · rw [hcongr m hm]
        · rw [(PMF.apply_eq_zero_iff μ m).mpr hm, zero_mul, zero_mul]
      simp_rw [hterm]
      rw [← PMF.bind_apply, PMF.bind_pure]
    have hcost1 : (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req).toReal = 1 := by
      rw [stepExpectedCost_dist_inter_toReal h hint, hinter_eq, sum_centerPMF_toReal_eq_one h]
      norm_num
    obtain ⟨hCrs, hμrs, hcost_rs, hopt_rs⟩ := ih C μ h hcard (by rw [← heqC]; exact hG.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [candSetFrom_cons, heqC, hCrs]
    · rw [BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r), hstep_pure, hμrs]
    · rw [expectedCostDist_cons_toReal h, hcost1, hstep_pure, hcost_rs, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring
    · rw [optCostFrom_cons, ite_eq_left hint, heqC, hopt_rs, List.length_cons]
      omega

private theorem rand_all_inter_card_two (r : H) (C : Finset X) (μ : PMF ((X ≃ H) × Finset X))
    (h : HasCandSet r C μ) (hcard : C.card = 2) (rs : List (Request X))
    (hG : tagRequests C rs = rs.map (·, true)) :
    let C_end := candSetFrom C rs
    let μ_end := (randomizedPivotTracking r).runMemDist μ rs
    optCostFrom C rs = rs.length ∧
    ((C_end = C ∧ μ_end = μ ∧
        ((randomizedPivotTracking r).expectedCostDist μ rs).toReal = (rs.length : ℝ)) ∨
     (∃ x ∈ C, C_end = {x} ∧ 0 < rs.length ∧
        ((randomizedPivotTracking r).expectedCostDist μ rs).toReal =
          (rs.length : ℝ) + (1 - (centerPMF r μ x).toReal))) := by
  induction rs generalizing C μ with
  | nil =>
    refine ⟨by simp, Or.inl ⟨candSetFrom_nil C,
      BehavioralStrategy.runMemDist_nil (B := randomizedPivotTracking r) μ, ?_⟩⟩
    rw [BehavioralStrategy.expectedCostDist_nil (B := randomizedPivotTracking r)]; simp
  | cons req rs ih =>
    simp only [tagRequests_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hG
    have hint : isIntersection C req := by simpa using hG.1
    set C' := candStep C req
    have hC'_eq : C' = C ∩ req.toFinset := candStep_of_isIntersection hint
    have hsub : C' ⊆ C := by rw [hC'_eq]; exact Finset.inter_subset_left
    have hpos : 1 ≤ C'.card :=
      Finset.card_pos.mpr (by rw [hC'_eq]; exact isIntersection_nonempty hint)
    have hle2 : C'.card ≤ 2 := by rw [← hcard]; exact Finset.card_le_card hsub
    by_cases hcard' : C'.card = 2
    · -- No reduction at `req`: C' = C and μ stays unchanged
      have heqC : C' = C := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hinter_eq : C ∩ req.toFinset = C := by rw [← hC'_eq, heqC]
      have hstep_pure : (μ.bind fun m ↦ (randomizedPivotTracking r).step m req) = μ := by
        have hcongr : ∀ m ∈ μ.support, (randomizedPivotTracking r).step m req = PMF.pure m := by
          intro m hm
          obtain ⟨hC, hmem⟩ := h m hm
          change (if hint' : isIntersection m.2 req then
              let C'' := m.2 ∩ req.toFinset
              if m.1.symm r ∈ C'' then PMF.pure (m.1, C'') else _
            else _) = PMF.pure m
          simp only [hC, hint, ↓reduceDIte, hinter_eq, hmem, ↓reduceIte]
          rcases m with ⟨φ, C''⟩
          simp only at hC
          subst hC
          rfl
        ext m'
        rw [PMF.bind_apply]
        have hterm : ∀ m, μ m * (randomizedPivotTracking r).step m req m' =
            μ m * PMF.pure m m' := by
          intro m
          by_cases hm : m ∈ μ.support
          · rw [hcongr m hm]
          · rw [(PMF.apply_eq_zero_iff μ m).mpr hm, zero_mul, zero_mul]
        simp_rw [hterm]
        rw [← PMF.bind_apply, PMF.bind_pure]
      have hcost1 :
          (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req).toReal = 1 := by
        rw [stepExpectedCost_dist_inter_toReal h hint, hinter_eq, sum_centerPMF_toReal_eq_one h]
        norm_num
      obtain ⟨hopt_rs, hdisj⟩ := ih C μ h hcard (by rw [← heqC]; exact hG.2)
      have heqC_step : candStep C req = C := heqC
      refine ⟨by
        rw [optCostFrom_cons, ite_eq_left hint, heqC_step, hopt_rs, List.length_cons]
        omega, ?_⟩
      rcases hdisj with ⟨hC_end, hμ_end, hcost_rs⟩ | ⟨x, hxC, hC_end, -, hcost_rs⟩
      · left
        refine ⟨by rw [candSetFrom_cons, heqC_step, hC_end],
          by
            rw [BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r),
              hstep_pure, hμ_end],
          ?_⟩
        rw [expectedCostDist_cons_toReal h, hcost1, hstep_pure, hcost_rs, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        ring
      · right
        refine ⟨x, hxC, by rw [candSetFrom_cons, heqC_step, hC_end], by simp, ?_⟩
        rw [expectedCostDist_cons_toReal h, hcost1, hstep_pure, hcost_rs, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        ring
    · -- Strict reduction at `req`: C'.card = 1, so C' = {x} for some x ∈ C
      have hcard1 : C'.card = 1 := by omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard1
      have hxC : x ∈ C := hsub (by rw [hx_eq]; exact Finset.mem_singleton_self x)
      set μ₁ := μ.bind fun m ↦ (randomizedPivotTracking r).step m req
      have h1 : HasCandSet r C' μ₁ := hasCandSet_step h req
      obtain ⟨hC_rs, -, hcost_rs, hopt_rs⟩ := rand_all_inter_card_one r C' μ₁ h1 hcard1 rs hG.2
      have hstep_cost : (∑' m, μ m * (randomizedPivotTracking r).stepExpectedCost m req).toReal =
          2 - (centerPMF r μ x).toReal := by
        rw [stepExpectedCost_dist_inter_toReal h hint, ← hC'_eq, hx_eq, Finset.sum_singleton]
      refine ⟨by rw [optCostFrom_cons, ite_eq_left hint, hopt_rs, List.length_cons]; omega,
        Or.inr ⟨x, hxC, ?_, by simp, ?_⟩⟩
      · rw [candSetFrom_cons, hC_rs, hx_eq]
      · rw [expectedCostDist_cons_toReal h, hstep_cost, hcost_rs, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        ring

/-- Block-boundary invariant for Randomized PivotTracking: the candidate set has size `1` or `2`,
and in an ambiguous state (`|C| = 2`), each candidate holds center probability at least `1/3`. -/
private def BlockInv (r : H) (C : Finset X) (μ : PMF ((X ≃ H) × Finset X)) : Prop :=
  HasCandSet r C μ ∧ (C.card = 1 ∨ C.card = 2) ∧
    (C.card = 2 → ∀ x ∈ C, (1 / 3 : ℝ) ≤ (centerPMF r μ x).toReal)

/-- Block potential: `0` after a simple block (`|C| = 1`), `1/3` after an ambiguous block
(`|C| = 2`). -/
private noncomputable def blockPot (C : Finset X) : ℝ :=
  if C.card = 1 then 0 else 1 / 3

omit [DecidableEq X] in
private theorem blockPot_nonneg (C : Finset X) : 0 ≤ blockPot C := by
  unfold blockPot
  split_ifs <;> norm_num

private theorem pow_three_ge_aux (n : ℕ) : (3 : ℝ) ^ n ≥ 1 := by
  have : (1 : ℝ) ^ n ≤ (3 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  simpa using this

private theorem rand_block_bound (r : H) (C : Finset X) (μ : PMF ((X ≃ H) × Finset X))
    (hinv : BlockInv r C μ) (B : Block (Request X))
    (hB : tagRequests C B.toList = B.toTagged) :
    let C_end := candSetFrom C B.toList
    let μ_end := (randomizedPivotTracking r).runMemDist μ B.toList
    BlockInv r C_end μ_end ∧
      ((randomizedPivotTracking r).expectedCostDist μ B.toList).toReal + blockPot C_end ≤
        (11 / 9 : ℝ) * (optCostFrom C B.toList : ℝ) + blockPot C := by
  obtain ⟨hCand, hcard12, hge13⟩ := hinv
  have hsplit : tagRequests C B.expensive = B.expensive.map (·, false) ∧
      tagRequests (candSetFrom C B.expensive) B.cheap = B.cheap.map (·, true) := by
    rw [Block.toList_eq_append, Block.toTagged_eq_append, tagRequests_append] at hB
    exact List.append_inj hB (by simp [length_tagRequests])
  set ε := B.expensive.length
  have hε : 1 ≤ ε := List.length_pos_of_ne_nil B.expensive_ne_nil
  set μ₁ := (randomizedPivotTracking r).runMemDist μ B.expensive
  set C₁ := candSetFrom C B.expensive
  have hCand₁ : HasCandSet r C₁ μ₁ := hasCandSet_runMemDist hCand B.expensive
  obtain ⟨hcostE, hoptE, holdE, hnewE, hcapE⟩ := rand_all_union r C μ hCand B.expensive hsplit.1
  have hcap1 : ∀ z : X, (centerPMF r μ₁ z).toReal ≤ 1 / 3 := hcapE (by omega)
  -- Lower bounds on single elements and pairs in C₁ after the ε expensive requests
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ ε := by positivity
  have hsingle_card1 : C.card = 1 →
      ∀ z ∈ C₁, (1 : ℝ) / (3 : ℝ) ^ ε ≤ (centerPMF r μ₁ z).toReal := by
    intro hc1 z hz
    by_cases hzC : z ∈ C
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      have hza : z = a := Finset.mem_singleton.mp hzC
      subst hza
      have hpa : (centerPMF r μ z).toReal = 1 := by
        simpa using sum_centerPMF_toReal_eq_one hCand
      rw [holdE z hzC, hpa]
    · exact hnewE z hz hzC
  have hsingle_card2 : C.card = 2 →
      ∀ z ∈ C₁, (1 : ℝ) / (3 * (3 : ℝ) ^ ε) ≤ (centerPMF r μ₁ z).toReal := by
    intro hc2 z hz
    by_cases hzC : z ∈ C
    · rw [holdE z hzC]
      have h13 := hge13 hc2 z hzC
      rw [show (1 : ℝ) / (3 * (3 : ℝ) ^ ε) = (1 / 3 : ℝ) / (3 : ℝ) ^ ε by ring]
      exact div_le_div_of_nonneg_right h13 hpow_pos.le
    · have h1 := hnewE z hz hzC
      have h2 : (1 : ℝ) / (3 * (3 : ℝ) ^ ε) ≤ (1 : ℝ) / (3 : ℝ) ^ ε := by
        have : (3 : ℝ) ^ ε ≤ 3 * (3 : ℝ) ^ ε := by linarith
        exact one_div_le_one_div_of_le hpow_pos this
      exact le_trans h2 h1
  have hpair_card2 : C.card = 2 →
      ∀ x y : X, x ∈ C₁ → y ∈ C₁ → x ≠ y →
        (1 : ℝ) / (3 : ℝ) ^ ε ≤ (centerPMF r μ₁ x).toReal + (centerPMF r μ₁ y).toReal := by
    intro hc2 x y hx hy hxy
    by_cases hxC : x ∈ C
    · by_cases hyC : y ∈ C
      · have hpair_eq : ({x, y} : Finset X) = C := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [Finset.card_pair hxy, hc2]
        have hsum1 : (centerPMF r μ x).toReal + (centerPMF r μ y).toReal = 1 := by
          have := sum_centerPMF_toReal_eq_one hCand
          rw [← hpair_eq, Finset.sum_pair hxy] at this
          exact this
        rw [holdE x hxC, holdE y hyC, ← add_div, hsum1]
      · have hynew := hnewE y hy hyC
        have hxnn : 0 ≤ (centerPMF r μ₁ x).toReal := ENNReal.toReal_nonneg
        linarith
    · have hxnew := hnewE x hx hxC
      have hynn : 0 ≤ (centerPMF r μ₁ y).toReal := ENNReal.toReal_nonneg
      linarith
  -- Now process B.cheap = g₀ :: gs
  cases hC : B.cheap with
  | nil => exact (B.cheap_ne_nil hC).elim
  | cons g₀ gs =>
    have hG : tagRequests C₁ (g₀ :: gs) = (g₀ :: gs).map (·, true) := by
      rw [← hC]; exact hsplit.2
    simp only [tagRequests_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at hG
    have hint : isIntersection C₁ g₀ := by simpa using hG.1
    set C₂ := candStep C₁ g₀
    have hC₂_eq : C₂ = C₁ ∩ g₀.toFinset := candStep_of_isIntersection hint
    have hC₂_sub : C₂ ⊆ C₁ := by rw [hC₂_eq]; exact Finset.inter_subset_left
    have hC₂_pos : 1 ≤ C₂.card :=
      Finset.card_pos.mpr (by rw [hC₂_eq]; exact isIntersection_nonempty hint)
    have hC₂_le2 : C₂.card ≤ 2 := card_candStep_le_two_of_isIntersection hint
    set μ₂ := μ₁.bind fun m ↦ (randomizedPivotTracking r).step m g₀
    have hCand₂ : HasCandSet r C₂ μ₂ := hasCandSet_step hCand₁ g₀
    have hcost_g₀ := stepExpectedCost_dist_inter_toReal hCand₁ hint
    have hcost_total :
        ((randomizedPivotTracking r).expectedCostDist μ B.toList).toReal =
          2 * (ε : ℝ) +
            (2 - ∑ z ∈ C₂, (centerPMF r μ₁ z).toReal) +
            ((randomizedPivotTracking r).expectedCostDist μ₂ gs).toReal := by
      rw [Block.toList_eq_append, expectedCostDist_append_toReal hCand, hcostE, hC,
        expectedCostDist_cons_toReal hCand₁, hcost_g₀, hC₂_eq]
      ring
    have hopt_total : optCostFrom C B.toList = 2 * ε + (1 + optCostFrom C₂ gs) := by
      rw [Block.toList_eq_append, optCostFrom_append, hoptE, hC, optCostFrom_cons, ite_eq_left hint]
    have hC_end_eq : candSetFrom C B.toList = candSetFrom C₂ gs := by
      rw [Block.toList_eq_append, candSetFrom_append, hC, candSetFrom_cons]
    have hμ_end_eq : (randomizedPivotTracking r).runMemDist μ B.toList =
        (randomizedPivotTracking r).runMemDist μ₂ gs := by
      rw [Block.toList_eq_append,
        BehavioralStrategy.runMemDist_append (B := randomizedPivotTracking r), hC,
        BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r)]
    -- Case split on C₂.card = 1 vs C₂.card = 2
    by_cases hC₂_1 : C₂.card = 1
    · -- 1 reduction at g₀: block ends simple with C_end = C₂ = {x}
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hC₂_1
      have hxC₁ : x ∈ C₁ := hC₂_sub (by rw [hx_eq]; exact Finset.mem_singleton_self x)
      obtain ⟨hC_gs, hμ_gs, hcost_gs, hopt_gs⟩ :=
        rand_all_inter_card_one r C₂ μ₂ hCand₂ hC₂_1 gs hG.2
      have hC_end : candSetFrom C B.toList = C₂ := by rw [hC_end_eq, hC_gs]
      have hμ_end : (randomizedPivotTracking r).runMemDist μ B.toList = μ₂ := by
        rw [hμ_end_eq, hμ_gs]
      refine ⟨⟨by rw [hC_end, hμ_end]; exact hCand₂, Or.inl (by rw [hC_end, hC₂_1]),
        fun h2 ↦ by rw [hC_end, hC₂_1] at h2; omega⟩, ?_⟩
      rw [hcost_total, hcost_gs, hopt_total, hopt_gs, hx_eq, Finset.sum_singleton]
      have hpot_end : blockPot (candSetFrom C B.toList) = 0 := by
        unfold blockPot; rw [ite_eq_left (by rw [hC_end, hC₂_1])]
      rw [hpot_end, add_zero]
      push_cast
      have hgs_nn : (0 : ℝ) ≤ (gs.length : ℝ) := Nat.cast_nonneg _
      rcases hcard12 with hc1 | hc2
      · -- S → S (1 reduction)
        have hpotC : blockPot C = 0 := by unfold blockPot; rw [ite_eq_left hc1]
        rw [hpotC, add_zero]
        have hpx := hsingle_card1 hc1 x hxC₁
        by_cases hε1 : ε = 1
        · rw [hε1] at hpx ⊢; norm_num at hpx ⊢; linarith
        · have hε2 : (2 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast (show 2 ≤ ε by omega)
          have hpx_nn : 0 ≤ (centerPMF r μ₁ x).toReal := ENNReal.toReal_nonneg
          linarith
      · -- A → S (1 reduction)
        have hpotC : blockPot C = 1 / 3 := by
          unfold blockPot; rw [ite_eq_right (by omega)]
        rw [hpotC]
        have hε_r : (1 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
        have hpx_nn : 0 ≤ (centerPMF r μ₁ x).toReal := ENNReal.toReal_nonneg
        linarith
    · -- C₂.card = 2: C₂ = {x, y} with x ≠ y
      have hC₂_2 : C₂.card = 2 := by omega
      obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hC₂_2
      have hxC₂ : x ∈ C₂ := by rw [hxy_eq]; simp
      have hyC₂ : y ∈ C₂ := by rw [hxy_eq]; simp
      have hxC₁ : x ∈ C₁ := hC₂_sub hxC₂
      have hyC₁ : y ∈ C₁ := hC₂_sub hyC₂
      have hsum_C₂ : ∑ z ∈ C₂, (centerPMF r μ₁ z).toReal =
          (centerPMF r μ₁ x).toReal + (centerPMF r μ₁ y).toReal := by
        rw [hxy_eq, Finset.sum_pair hxy]
      have hp₂_x : (centerPMF r μ₂ x).toReal =
          (1 + (centerPMF r μ₁ x).toReal - (centerPMF r μ₁ y).toReal) / 2 := by
        rw [centerPMF_step_inter_toReal hCand₁ hint (by rw [← hC₂_eq]; exact hxC₂),
          ← hC₂_eq, hsum_C₂, hC₂_2]
        norm_num
        ring
      have hp₂_y : (centerPMF r μ₂ y).toReal =
          (1 + (centerPMF r μ₁ y).toReal - (centerPMF r μ₁ x).toReal) / 2 := by
        rw [centerPMF_step_inter_toReal hCand₁ hint (by rw [← hC₂_eq]; exact hyC₂),
          ← hC₂_eq, hsum_C₂, hC₂_2]
        norm_num
        ring
      have hp₂_ge13 : ∀ z ∈ C₂, (1 / 3 : ℝ) ≤ (centerPMF r μ₂ z).toReal := by
        intro z hz
        rw [hxy_eq, Finset.mem_insert, Finset.mem_singleton] at hz
        have hx_nn : 0 ≤ (centerPMF r μ₁ x).toReal := ENNReal.toReal_nonneg
        have hy_nn : 0 ≤ (centerPMF r μ₁ y).toReal := ENNReal.toReal_nonneg
        have hx_le := hcap1 x
        have hy_le := hcap1 y
        rcases hz with rfl | rfl
        · rw [hp₂_x]; linarith
        · rw [hp₂_y]; linarith
      obtain ⟨hopt_gs, hdisj⟩ := rand_all_inter_card_two r C₂ μ₂ hCand₂ hC₂_2 gs hG.2
      rcases hdisj with ⟨hC_gs, hμ_gs, hcost_gs⟩ | ⟨z, hzC₂, hC_gs, hgs_pos, hcost_gs⟩
      · -- Block ends ambiguous: C_end = C₂, μ_end = μ₂
        have hC_end : candSetFrom C B.toList = C₂ := by rw [hC_end_eq, hC_gs]
        have hμ_end : (randomizedPivotTracking r).runMemDist μ B.toList = μ₂ := by
          rw [hμ_end_eq, hμ_gs]
        refine ⟨⟨by rw [hC_end, hμ_end]; exact hCand₂, Or.inr (by rw [hC_end, hC₂_2]),
          fun _ ↦ by rw [hC_end, hμ_end]; exact hp₂_ge13⟩, ?_⟩
        rw [hcost_total, hcost_gs, hopt_total, hopt_gs, hsum_C₂]
        have hpot_end : blockPot (candSetFrom C B.toList) = 1 / 3 := by
          unfold blockPot; rw [ite_eq_right (by rw [hC_end, hC₂_2]; omega)]
        rw [hpot_end]
        push_cast
        have hgs_nn : (0 : ℝ) ≤ (gs.length : ℝ) := Nat.cast_nonneg _
        rcases hcard12 with hc1 | hc2
        · -- S → A
          have hpotC : blockPot C = 0 := by unfold blockPot; rw [ite_eq_left hc1]
          rw [hpotC, add_zero]
          have hpx := hsingle_card1 hc1 x hxC₁
          have hpy := hsingle_card1 hc1 y hyC₁
          by_cases hε1 : ε = 1
          · rw [hε1] at hpx hpy ⊢; norm_num at hpx hpy ⊢; linarith
          · by_cases hε2 : ε = 2
            · rw [hε2] at hpx hpy ⊢; norm_num at hpx hpy ⊢; linarith
            · have hε3 : (3 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast (show 3 ≤ ε by omega)
              have hx_nn : 0 ≤ (centerPMF r μ₁ x).toReal := ENNReal.toReal_nonneg
              have hy_nn : 0 ≤ (centerPMF r μ₁ y).toReal := ENNReal.toReal_nonneg
              linarith
        · -- A → A
          have hpotC : blockPot C = 1 / 3 := by
            unfold blockPot; rw [ite_eq_right (by omega)]
          rw [hpotC]
          have hpxy := hpair_card2 hc2 x y hxC₁ hyC₁ hxy
          by_cases hε1 : ε = 1
          · rw [hε1] at hpxy ⊢; norm_num at hpxy ⊢; linarith
          · have hε2 : (2 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast (show 2 ≤ ε by omega)
            have hx_nn : 0 ≤ (centerPMF r μ₁ x).toReal := ENNReal.toReal_nonneg
            have hy_nn : 0 ≤ (centerPMF r μ₁ y).toReal := ENNReal.toReal_nonneg
            linarith
      · -- 2 reductions: block ends simple with C_end = {z}, z ∈ {x, y}, gs.length ≥ 1 (γ ≥ 2)
        have hC_end : candSetFrom C B.toList = {z} := by rw [hC_end_eq, hC_gs]
        have hC_end_card : (candSetFrom C B.toList).card = 1 := by
          rw [hC_end, Finset.card_singleton]
        refine ⟨⟨hasCandSet_runMemDist hCand B.toList,
          Or.inl hC_end_card, fun h2 ↦ by omega⟩, ?_⟩
        rw [hcost_total, hcost_gs, hopt_total, hopt_gs, hsum_C₂]
        have hpot_end : blockPot (candSetFrom C B.toList) = 0 := by
          unfold blockPot; rw [ite_eq_left hC_end_card]
        rw [hpot_end, add_zero]
        push_cast
        have hgs_ge1 : (1 : ℝ) ≤ (gs.length : ℝ) := by exact_mod_cast hgs_pos
        -- Express the extra cost symmetrically in the surviving node `z` and evicted node `w`
        have hextra : ∃ w ∈ C₁, z ∈ C₁ ∧ z ≠ w ∧
            (2 - ((centerPMF r μ₁ x).toReal + (centerPMF r μ₁ y).toReal)) +
              (1 - (centerPMF r μ₂ z).toReal) =
            5 / 2 - (3 / 2) * (centerPMF r μ₁ z).toReal - (1 / 2) * (centerPMF r μ₁ w).toReal := by
          rw [hxy_eq, Finset.mem_insert, Finset.mem_singleton] at hzC₂
          rcases hzC₂ with rfl | rfl
          · refine ⟨y, hyC₁, hxC₁, hxy, ?_⟩
            rw [hp₂_x]; ring
          · refine ⟨x, hxC₁, hyC₁, hxy.symm, ?_⟩
            rw [hp₂_y]; ring
        obtain ⟨w, hwC₁, hzC₁, hzw, hcomb⟩ := hextra
        have hrew :
            2 * (ε : ℝ) + (2 - ((centerPMF r μ₁ x).toReal + (centerPMF r μ₁ y).toReal)) +
              ((gs.length : ℝ) + (1 - (centerPMF r μ₂ z).toReal)) =
            2 * (ε : ℝ) + (gs.length : ℝ) + 5 / 2 -
              (3 / 2) * (centerPMF r μ₁ z).toReal - (1 / 2) * (centerPMF r μ₁ w).toReal := by
          linarith
        rw [hrew]
        rcases hcard12 with hc1 | hc2
        · -- S → S (2 reductions)
          have hpotC : blockPot C = 0 := by unfold blockPot; rw [ite_eq_left hc1]
          rw [hpotC, add_zero]
          have hpz := hsingle_card1 hc1 z hzC₁
          have hpw := hsingle_card1 hc1 w hwC₁
          by_cases hε1 : ε = 1
          · rw [hε1] at hpz hpw ⊢; norm_num at hpz hpw ⊢; linarith
          · by_cases hε2 : ε = 2
            · rw [hε2] at hpz hpw ⊢; norm_num at hpz hpw ⊢; linarith
            · have hε3 : (3 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast (show 3 ≤ ε by omega)
              have hz_nn : 0 ≤ (centerPMF r μ₁ z).toReal := ENNReal.toReal_nonneg
              have hw_nn : 0 ≤ (centerPMF r μ₁ w).toReal := ENNReal.toReal_nonneg
              linarith
        · -- A → S (2 reductions)
          have hpotC : blockPot C = 1 / 3 := by
            unfold blockPot; rw [ite_eq_right (by omega)]
          rw [hpotC]
          have hpz := hsingle_card2 hc2 z hzC₁
          have hpzw := hpair_card2 hc2 z w hzC₁ hwC₁ hzw
          by_cases hε1 : ε = 1
          · rw [hε1] at hpz hpzw ⊢; norm_num at hpz hpzw ⊢; linarith
          · have hε2 : (2 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast (show 2 ≤ ε by omega)
            have hz_nn : 0 ≤ (centerPMF r μ₁ z).toReal := ENNReal.toReal_nonneg
            have hw_nn : 0 ≤ (centerPMF r μ₁ w).toReal := ENNReal.toReal_nonneg
            linarith

private theorem rand_blocks_bound (r : H) (C : Finset X) (μ : PMF ((X ≃ H) × Finset X))
    (hinv : BlockInv r C μ) (bs : List (Block (Request X)))
    (hbs : tagRequests C (bs.flatMap Block.toList) = bs.flatMap Block.toTagged) :
    let C_end := candSetFrom C (bs.flatMap Block.toList)
    let μ_end := (randomizedPivotTracking r).runMemDist μ (bs.flatMap Block.toList)
    BlockInv r C_end μ_end ∧
      ((randomizedPivotTracking r).expectedCostDist μ (bs.flatMap Block.toList)).toReal +
          blockPot C_end ≤
        (11 / 9 : ℝ) * (optCostFrom C (bs.flatMap Block.toList) : ℝ) + blockPot C := by
  induction bs generalizing C μ with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_nil, candSetFrom_nil,
        BehavioralStrategy.runMemDist_nil (B := randomizedPivotTracking r)]
      exact hinv
    · simp only [List.flatMap_nil, candSetFrom_nil,
        BehavioralStrategy.expectedCostDist_nil (B := randomizedPivotTracking r),
        ENNReal.toReal_zero, zero_add, optCostFrom_nil, Nat.cast_zero, mul_zero, le_refl]
  | cons B Bs ih =>
    simp only [List.flatMap_cons] at hbs ⊢
    rw [tagRequests_append] at hbs
    have hinj := List.append_inj hbs (by
      rw [length_tagRequests, Block.toList_eq_append, Block.toTagged_eq_append]
      simp)
    obtain ⟨hinv₁, hbound₁⟩ := rand_block_bound r C μ hinv B hinj.1
    set C₁ := candSetFrom C B.toList
    set μ₁ := (randomizedPivotTracking r).runMemDist μ B.toList
    obtain ⟨hinv₂, hbound₂⟩ := ih C₁ μ₁ hinv₁ hinj.2
    rw [candSetFrom_append,
      BehavioralStrategy.runMemDist_append (B := randomizedPivotTracking r),
      expectedCostDist_append_toReal hinv.1, optCostFrom_append]
    push_cast
    refine ⟨hinv₂, ?_⟩
    linarith

/-- Theorem 4 (`th:rand-ub`): Randomized PivotTracking is `11/9`-competitive against the
oblivious adversary (zero additive constant). -/
theorem randomizedPivotTracking_isCompetitive [Finite X] [Finite H] (r : H) :
    (randomizedPivotTracking (X := X) r).IsCompetitive (11 / 9 : ℝ≥0∞) 0 := by
  intro φ₀ _ reqs offStates hv
  rw [add_zero]
  obtain ⟨cs, hopt⟩ := exists_isOptStar (φ₀.symm r) reqs
  have hoff_ge : optCostFrom {φ₀.symm r} reqs ≤
      (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates := by
    rw [optCostFrom_eq_optStar hopt]
    calc centerScheduleCost (φ₀.symm r) reqs cs
        ≤ centerScheduleCost (φ₀.symm r) reqs (offStates.map fun φ ↦ φ.symm r) :=
          hopt.cost_le _ (by simp [hv.length_eq])
      _ ≤ (starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates :=
          centerScheduleCost_le_scheduleCost r φ₀ reqs offStates hv.length_eq
  set μ₀ := PMF.pure ((randomizedPivotTracking r).init φ₀)
  have hCand₀ : HasCandSet r {φ₀.symm r} μ₀ := hasCandSet_pure_init r φ₀
  have hexp_eq : (randomizedPivotTracking r).expectedCost φ₀ reqs =
      (randomizedPivotTracking r).expectedCostDist μ₀ reqs := by
    rw [BehavioralStrategy.expectedCostDist_pure (B := randomizedPivotTracking r)]
    rfl
  rw [hexp_eq]
  have hne_top : (randomizedPivotTracking r).expectedCostDist μ₀ reqs ≠ ∞ :=
    expectedCostDist_ne_top hCand₀ reqs
  -- Prove the real-valued inequality via the unique block decomposition
  have hreal : ((randomizedPivotTracking r).expectedCostDist μ₀ reqs).toReal ≤
      (11 / 9 : ℝ) * (optCostFrom {φ₀.symm r} reqs : ℝ) := by
    obtain ⟨d, hd⟩ := exists_blockDecomposition (tagRequests {φ₀.symm r} reqs)
    have hreqs : reqs = d.toList := by
      have hfst := congrArg (List.map Prod.fst) hd
      rw [BlockDecomposition.map_fst_toTagged, map_fst_tagRequests] at hfst
      exact hfst.symm
    rw [hreqs] at hd ⊢
    rw [BlockDecomposition.toList_eq_append] at hd ⊢
    rw [BlockDecomposition.toTagged_eq_append] at hd
    rw [tagRequests_append, tagRequests_append] at hd
    have hlen_bl : (d.blocks.flatMap Block.toTagged).length =
        (d.blocks.flatMap Block.toList).length := by
      induction d.blocks with
      | nil => simp
      | cons B Bs ihB =>
        simp [Block.toTagged_eq_append, Block.toList_eq_append, ihB]
    have hsplit1 := List.append_inj hd (by simp [length_tagRequests, hlen_bl])
    have hsplit2 := List.append_inj hsplit1.1 (by simp [length_tagRequests])
    have hcard₀ : ({φ₀.symm r} : Finset X).card = 1 := Finset.card_singleton (φ₀.symm r)
    rw [expectedCostDist_append_toReal hCand₀,
      expectedCostDist_append_toReal hCand₀,
      BehavioralStrategy.runMemDist_append (B := randomizedPivotTracking r),
      optCostFrom_append, optCostFrom_append, candSetFrom_append]
    -- Prefix Γ*
    obtain ⟨hC_pref, hμ_pref, hcost_pref, hopt_pref⟩ :=
      rand_all_inter_card_one r {φ₀.symm r} μ₀ hCand₀ hcard₀ d.prefixCheap hsplit2.1.symm
    rw [hC_pref, hμ_pref]
    -- Blocks (E+ Γ+)*
    have hinv₀ : BlockInv r {φ₀.symm r} μ₀ :=
      ⟨hCand₀, Or.inl hcard₀, fun h2 ↦ by omega⟩
    obtain ⟨hinv_bl, hbound_bl⟩ :=
      rand_blocks_bound r {φ₀.symm r} μ₀ hinv₀ d.blocks (by rw [← hC_pref]; exact hsplit2.2.symm)
    -- Suffix E*
    set C₂ := candSetFrom {φ₀.symm r} (d.blocks.flatMap Block.toList)
    set μ₂ := (randomizedPivotTracking r).runMemDist μ₀ (d.blocks.flatMap Block.toList)
    obtain ⟨hcost_suf, hopt_suf, -, -, -⟩ :=
      rand_all_union r C₂ μ₂ hinv_bl.1 d.suffixExpensive (by
        have hC₂_eq : candSetFrom {φ₀.symm r} (d.prefixCheap ++ d.blocks.flatMap Block.toList) =
            C₂ := by
          rw [candSetFrom_append, hC_pref]
        rw [← hC₂_eq]
        exact hsplit1.2.symm)
    have hpot₀ : blockPot ({φ₀.symm r} : Finset X) = 0 := by
      unfold blockPot; rw [ite_eq_left hcard₀]
    have hpot₂ : 0 ≤ blockPot C₂ := blockPot_nonneg C₂
    rw [hpot₀, add_zero] at hbound_bl
    rw [hcost_pref, hopt_pref, hcost_suf, hopt_suf]
    push_cast
    have hpref_nn : (0 : ℝ) ≤ (d.prefixCheap.length : ℝ) := Nat.cast_nonneg _
    have hsuf_nn : (0 : ℝ) ≤ (d.suffixExpensive.length : ℝ) := Nat.cast_nonneg _
    linarith
  have hreal_off : ((randomizedPivotTracking r).expectedCostDist μ₀ reqs).toReal ≤
      (11 / 9 : ℝ) * ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ) := by
    have hcast : (optCostFrom {φ₀.symm r} reqs : ℝ) ≤
        ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ) := by
      exact_mod_cast hoff_ge
    linarith
  have h119_ne : (11 / 9 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hrhs_ne :
      (11 / 9 : ℝ≥0∞) *
        ((starEmbeddingProblem (X := X) r).scheduleCost φ₀ reqs offStates : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top h119_ne (ENNReal.natCast_ne_top _)
  rw [← ENNReal.toReal_le_toReal hne_top hrhs_ne, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_natCast]
  simpa using hreal_off

/-! ### Explicit witness: ambiguous blocks need not yield uniform `(1/2, 1/2)` probabilities -/

/-- On `Fin 5` starting at center `0`, after the ambiguous block `[(1, 2), (3, 4), (1, 3)]`
(`ε = 2`, `γ = 1`), the candidate set is `{1, 3}` and the center probabilities are `7/18` on `1`
and `11/18` on `3` (rather than uniform `1/2`), illustrating why the proof uses the invariant
`p ≥ 1/3` with potential `Φ(C) ∈ {0, 1/3}`. -/
theorem ambiguous_block_nonuniform_witness :
    let r : Fin 5 := 0
    let φ₀ : Fin 5 ≃ Fin 5 := Equiv.refl (Fin 5)
    let req₁ : Request (Fin 5) := Request.mkPair (by decide : (1 : Fin 5) ≠ 2)
    let req₂ : Request (Fin 5) := Request.mkPair (by decide : (3 : Fin 5) ≠ 4)
    let req₃ : Request (Fin 5) := Request.mkPair (by decide : (1 : Fin 5) ≠ 3)
    let μ := (randomizedPivotTracking r).runMemDist
      (PMF.pure ((randomizedPivotTracking r).init φ₀)) [req₁, req₂, req₃]
    candSet (0 : Fin 5) [req₁, req₂, req₃] = {1, 3} ∧
      (centerPMF r μ 1).toReal = 7 / 18 ∧
      (centerPMF r μ 3).toReal = 11 / 18 := by
  intro r φ₀ req₁ req₂ req₃ μ
  have htf₁ : req₁.toFinset = ({1, 2} : Finset (Fin 5)) := Request.toFinset_mkPair _
  have htf₂ : req₂.toFinset = ({3, 4} : Finset (Fin 5)) := Request.toFinset_mkPair _
  have htf₃ : req₃.toFinset = ({1, 3} : Finset (Fin 5)) := Request.toFinset_mkPair _
  set μ₀ := PMF.pure ((randomizedPivotTracking r).init φ₀)
  have hCand₀ : HasCandSet r ({0} : Finset (Fin 5)) μ₀ := hasCandSet_pure_init r φ₀
  have hnot₁ : ¬ isIntersection ({0} : Finset (Fin 5)) req₁ := by
    rw [isIntersection_iff_exists_mem]
    simp only [req₁, Request.mem_mkPair]
    decide
  set μ₁ := μ₀.bind fun m ↦ (randomizedPivotTracking r).step m req₁
  have hC₁_eq : candStep ({0} : Finset (Fin 5)) req₁ = {0, 1, 2} := by
    rw [candStep_of_not_isIntersection hnot₁, htf₁]
    decide
  have hCand₁ : HasCandSet r ({0, 1, 2} : Finset (Fin 5)) μ₁ := by
    have h := hasCandSet_step hCand₀ req₁
    rwa [hC₁_eq] at h
  have hnot₂ : ¬ isIntersection ({0, 1, 2} : Finset (Fin 5)) req₂ := by
    rw [isIntersection_iff_exists_mem]
    simp only [req₂, Request.mem_mkPair]
    decide
  set μ₂ := μ₁.bind fun m ↦ (randomizedPivotTracking r).step m req₂
  have hC₂_eq : candStep ({0, 1, 2} : Finset (Fin 5)) req₂ = {0, 1, 2, 3, 4} := by
    rw [candStep_of_not_isIntersection hnot₂, htf₂]
    decide
  have hCand₂ : HasCandSet r ({0, 1, 2, 3, 4} : Finset (Fin 5)) μ₂ := by
    have h := hasCandSet_step hCand₁ req₂
    rwa [hC₂_eq] at h
  have hint₃ : isIntersection ({0, 1, 2, 3, 4} : Finset (Fin 5)) req₃ := by
    rw [isIntersection_iff_exists_mem]
    simp only [req₃, Request.mem_mkPair]
    decide
  have hC₃_eq : ({0, 1, 2, 3, 4} : Finset (Fin 5)) ∩ req₃.toFinset = {1, 3} := by
    rw [htf₃]; decide
  have hμ_eq : μ = μ₂.bind fun m ↦ (randomizedPivotTracking r).step m req₃ := by
    change (randomizedPivotTracking r).runMemDist μ₀ [req₁, req₂, req₃] = _
    rw [BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r),
      BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r),
      BehavioralStrategy.runMemDist_cons (B := randomizedPivotTracking r),
      BehavioralStrategy.runMemDist_nil (B := randomizedPivotTracking r)]
  have hp₁_1 : (centerPMF r μ₁ 1).toReal = 1 / 3 := by
    rw [centerPMF_step_union_toReal hCand₀ hnot₁ 1, htf₁, ite_eq_left (by decide)]
  have hp₂_1 : (centerPMF r μ₂ 1).toReal = 1 / 9 := by
    rw [centerPMF_step_union_toReal hCand₁ hnot₂ 1, htf₂, ite_eq_right (by decide), hp₁_1]
    norm_num
  have hp₂_3 : (centerPMF r μ₂ 3).toReal = 1 / 3 := by
    rw [centerPMF_step_union_toReal hCand₁ hnot₂ 3, htf₂, ite_eq_left (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · have hcs : candSet (0 : Fin 5) [req₁, req₂, req₃] = candSetFrom {0} [req₁, req₂, req₃] := by
      have h := candSet_append (0 : Fin 5) [] [req₁, req₂, req₃]
      simpa [candSet_nil] using h
    rw [hcs, candSetFrom_cons, hC₁_eq, candSetFrom_cons, hC₂_eq, candSetFrom_cons,
      candStep_of_isIntersection hint₃, hC₃_eq, candSetFrom_nil]
  · rw [hμ_eq, centerPMF_step_inter_toReal hCand₂ hint₃ (by rw [hC₃_eq]; decide), hC₃_eq,
      Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3), Finset.card_pair (by decide : (1 : Fin 5) ≠ 3),
      hp₂_1, hp₂_3]
    norm_num
  · rw [hμ_eq, centerPMF_step_inter_toReal hCand₂ hint₃ (by rw [hC₃_eq]; decide), hC₃_eq,
      Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3), Finset.card_pair (by decide : (1 : Fin 5) ≠ 3),
      hp₂_1, hp₂_3]
    norm_num

end RandomizedAlgorithm

end Papers.arxiv_2605_17051
