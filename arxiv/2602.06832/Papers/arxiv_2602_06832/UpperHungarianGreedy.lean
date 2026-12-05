module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.AlgorithmsRelaxed
public import Papers.arxiv_2602_06832.GreedyMatching
public import Papers.arxiv_2602_06832.Model

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Papers.arxiv_2602_06832.ScoreConcentration

/-!
# Exact Recovery Upper Bounds for Hungarian and Greedy Seeded Graph Matching

Formalization of the algorithmic achievability upper bounds above the information-theoretic
threshold `((a + b) / 2) * s^2 > 1 - α` for both the Hungarian neighborhood-overlap estimator and
the greedy neighborhood-overlap estimator in the Seeded Correlated Stochastic Block Model
(`SCSBM`), proved under standard Lean axioms from Nicolas Fraiman and Michael Nisenzon,
*Exact recovery for seeded graph matching* (`arXiv:2602.06832`):

1. **Simultaneous pairwise score separation**: specialization of uniform off-target LP score-gap
   concentration (`scoreGapLP_all`) to Dirac point masses on off-target unrevealed candidates,
   yielding strict pairwise overlap-score dominance simultaneously across all unrevealed pairs
   with probability `1 - o(1)`, together with congruence invariance of `unrevealedTarget` and
   `overlapScore` under revealed-seed maps `πR` agreeing with `π` on `R`.
2. **Hungarian exact recovery**: deterministic trace-maximality uniqueness
   `eq_of_isHungarianOutput_of_strict_overlapScore` and high-probability exact recovery
   `isHungarianOutput_exactRecovery`, `hungarian_exactRecovery`, and
   `tendsto_hungarian_exactRecovery`.
3. **Greedy exact recovery**: deterministic error-permutation cycle-decomposition uniqueness
   `eq_of_isGreedyOutput_of_strict_overlapScore` (showing that any nontrivial cycle of the
   unrevealed error permutation forces an earliest greedy pair selection with inverted overlap
   score) and high-probability exact recovery `isGreedyOutput_exactRecovery`,
   `greedy_exactRecovery`, and `tendsto_greedy_exactRecovery`.

## Main declarations

- `strict_overlapScore_whp`.
- `eq_of_isHungarianOutput_of_strict_overlapScore`, `isHungarianOutput_exactRecovery`,
  `hungarian_exactRecovery`, `tendsto_hungarian_exactRecovery`.
- `eq_of_isGreedyOutput_of_strict_overlapScore`, `isGreedyOutput_exactRecovery`,
  `greedy_exactRecovery`, `tendsto_greedy_exactRecovery`.

## Source correspondence

- `graph_matching.tex`, Section 4.2 (`th:upper_SBM` for `alg:seeded_matching`, and
  `th:greedy_SBM` for `alg:greedy_matching`), `arXiv:2602.06832`.

## Formalization Notes

See `README.md#formalization-notes` for the interior seed-exponent range `α ∈ (0, 1)` captured
by `IsAdmissibleSCBMSeq`.
-/

public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter

/-! ### 1. Seed-alignment congruence and simultaneous strict overlap-score separation -/

section SeedCongruenceAndScoreGap

private lemma unrevealedTarget_congr {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {πR₁ πR₂ : V → V} (hR : ∀ r ∈ R, πR₁ r = πR₂ r) :
    unrevealedTarget R πR₁ = unrevealedTarget R πR₂ := by
  ext v
  simp only [mem_unrevealedTarget]
  exact forall₂_congr fun r hr ↦ by rw [hR r hr]

private def unrevealedTargetEquiv {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {πR₁ πR₂ : V → V} (hR : ∀ r ∈ R, πR₁ r = πR₂ r) :
    unrevealedTarget R πR₁ ≃ unrevealedTarget R πR₂ :=
  Equiv.subtypeEquivRight fun v ↦ by rw [unrevealedTarget_congr hR]

@[simp]
private lemma unrevealedTargetEquiv_coe {V : Type*} [Fintype V] [DecidableEq V] {R : Finset V}
    {πR₁ πR₂ : V → V} (hR : ∀ r ∈ R, πR₁ r = πR₂ r) (v : unrevealedTarget R πR₁) :
    (unrevealedTargetEquiv hR v).1 = v.1 := rfl

@[simp]
private lemma unrevealedTargetEquiv_symm_coe {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR₁ πR₂ : V → V} (hR : ∀ r ∈ R, πR₁ r = πR₂ r)
    (v : unrevealedTarget R πR₂) :
    ((unrevealedTargetEquiv hR).symm v).1 = v.1 := rfl

private lemma overlapScore_congr_seeds {V : Type*} (A B : SimpleGraph V) {R : Finset V}
    {πR₁ πR₂ : V → V} (hR : ∀ r ∈ R, πR₁ r = πR₂ r) (u v : V) :
    overlapScore A B R πR₁ u v = overlapScore A B R πR₂ u v := by
  classical
  rw [overlapScore_eq_card_filter, overlapScore_eq_card_filter]
  congr 1
  refine Finset.filter_congr fun r hr ↦ ?_
  rw [hR r hr]

private lemma injOn_of_eq_perm_on_seeds {V : Type*} {R : Finset V} {πR : V → V}
    {π : Equiv.Perm V} (hπR : ∀ r ∈ R, πR r = π r) :
    Set.InjOn πR R := fun r₁ hr₁ r₂ hr₂ heq ↦
  π.injective ((hπR r₁ hr₁).symm.trans (heq.trans (hπR r₂ hr₂)))

private lemma combineMatchings_eq_perm_iff {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} {π : Equiv.Perm V} (hπR : ∀ r ∈ R, πR r = π r)
    (πU : unrevealedSet R ≃ unrevealedTarget R πR) :
    combineMatchings R πR πU = (π : V → V) ↔ ∀ u : unrevealedSet R, (πU u).1 = π u.1 := by
  constructor
  · intro heq u
    have hu : u.1 ∉ R := (mem_unrevealedSet R u.1).mp u.2
    have hval := congrFun heq u.1
    rwa [combineMatchings_of_notMem πU hu] at hval
  · intro hU
    ext x
    by_cases hx : x ∈ R
    · rw [combineMatchings_of_mem πU hx, hπR x hx]
    · rw [combineMatchings_of_notMem πU hx]
      exact hU ⟨x, (mem_unrevealedSet R x).mpr hx⟩

private lemma pos_coe_of_gap {α a b : ℝ} (hα : α < 1) {s : unitInterval}
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) : 0 < (s : ℝ) := by
  have hne : (s : ℝ) ≠ 0 := by
    intro hs0
    rw [hs0] at hgap
    norm_num at hgap
    linarith
  exact lt_of_le_of_ne s.2.1 hne.symm

private lemma isOffTargetProbVec_pointMass {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {x v : V} (hv_mem : v ∈ unrevealedTarget R π)
    (hv_ne : v ≠ π x) :
    IsOffTargetProbVec R π x (fun w ↦ if w = v then (1 : ℝ) else 0) := by
  rw [isOffTargetProbVec_iff]
  refine ⟨fun w ↦ by split_ifs <;> norm_num, by simp, ?_, fun w hw ↦ ?_⟩
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hv_ne
  · exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hv_mem) hw

/-- Above the threshold `((a + b) / 2) * s^2 > 1 - α`, with probability `1 - o(1)` uniformly over
all ground-truth permutations `π`, every unrevealed vertex `x ∈ U_n` has strictly larger overlap
score with its true match `π x` than with any other unrevealed target vertex `v ≠ π x`. -/
theorem strict_overlapScore_whp {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2))),
        let n := 2 * m + 2
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | ∀ x ∈ unrevealedSet (Rseq n), ∀ v ∈ unrevealedTarget (Rseq n) π, v ≠ π x →
              overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v <
                overlapScore (graphA ω) (graphB π ω) (Rseq n) π x (π x)} := by
  have hs_pos : 0 < (s : ℝ) := pos_coe_of_gap hadm.alpha_mem.2 hgap
  obtain ⟨c₀, hc₀, err, herr, hLP⟩ := scoreGapLP_all hadm ha hb hs_pos hgap
  refine ⟨err, herr, fun m π ↦ ?_⟩
  dsimp only
  refine (hLP m π).trans (measureReal_mono fun ω hω x hx v hv hv_ne ↦ ?_)
  have hd := isOffTargetProbVec_pointMass (R := Rseq (2 * m + 2)) (π := π) (x := x) hv hv_ne
  have hineq := hω x hx _ hd
  have hsum : (∑ w : Fin (2 * m + 2), (if w = v then (1 : ℝ) else 0) *
      (overlapScore (graphA ω) (graphB π ω) (Rseq (2 * m + 2)) π x w : ℝ)) =
      (overlapScore (graphA ω) (graphB π ω) (Rseq (2 * m + 2)) π x v : ℝ) := by
    simp
  rw [hsum] at hineq
  have hn_gt_one : (1 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by norm_cast; omega
  have hgap_pos : 0 < c₀ * Real.log ((2 * m + 2 : ℕ) : ℝ) :=
    mul_pos hc₀ (Real.log_pos hn_gt_one)
  have hlt : (overlapScore (graphA ω) (graphB π ω) (Rseq (2 * m + 2)) π x v : ℝ) <
      (overlapScore (graphA ω) (graphB π ω) (Rseq (2 * m + 2)) π x (π x) : ℝ) := by linarith
  exact Nat.cast_lt.mp hlt

end SeedCongruenceAndScoreGap

/-! ### 2. Exact recovery for Hungarian seeded matching (`th:upper_SBM`) -/

section HungarianExactRecovery

private lemma sum_overlapScore_lt_of_exists_ne {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} {R : Finset V} {π : Equiv.Perm V} {πR : V → V}
    (hπR : ∀ r ∈ R, πR r = π r)
    (hstrict : ∀ u ∈ unrevealedSet R, ∀ v ∈ unrevealedTarget R π, v ≠ π u →
      overlapScore A B R π u v < overlapScore A B R π u (π u))
    (πU : unrevealedSet R ≃ unrevealedTarget R πR)
    {u₀ : unrevealedSet R} (hu₀ : (πU u₀).1 ≠ π u₀.1) :
    ∑ u : unrevealedSet R, overlapScore A B R π u.1 (πU u).1 <
      ∑ u : unrevealedSet R, overlapScore A B R π u.1 (π u.1) := by
  let eTarget := unrevealedTargetEquiv hπR
  refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
  · by_cases h_eq : (πU u).1 = π u.1
    · rw [h_eq]
    · exact (hstrict u.1 u.2 (πU u).1 (eTarget (πU u)).2 h_eq).le
  · exact hstrict u₀.1 u₀.2 (πU u₀).1 (eTarget (πU u₀)).2 hu₀

/-- **Deterministic exact recovery for Hungarian matching**: if `πR` agrees with the ground-truth
permutation `π` on `R` and every unrevealed vertex `u ∈ U` has strictly larger overlap score with
`π u` than with any off-target candidate `v ∈ V \ π(R)`, then every Hungarian matching output
`πhat` equals `π`. -/
theorem eq_of_isHungarianOutput_of_strict_overlapScore {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} {R : Finset V} {π : Equiv.Perm V} {πR : V → V}
    (hπR : ∀ r ∈ R, πR r = π r)
    (hstrict : ∀ u ∈ unrevealedSet R, ∀ v ∈ unrevealedTarget R π, v ≠ π u →
      overlapScore A B R π u v < overlapScore A B R π u (π u))
    {πhat : V → V} (hout : IsHungarianOutput R A B πR πhat) :
    πhat = π := by
  rw [isHungarianOutput_iff_max_score] at hout
  rcases hout with ⟨πU, rfl, hmax⟩
  rw [combineMatchings_eq_perm_iff hπR]
  let eTarget := unrevealedTargetEquiv hπR
  let πTrueU : unrevealedSet R ≃ unrevealedTarget R πR :=
    (permRestrictToTarget R π).trans eTarget.symm
  have hge_πR := hmax πTrueU
  have hsum_true : ∑ u : unrevealedSet R, overlapScore A B R πR u.1 (πTrueU u).1 =
      ∑ u : unrevealedSet R, overlapScore A B R π u.1 (π u.1) :=
    Finset.sum_congr rfl fun u _ ↦ by
      change overlapScore A B R πR u.1 (π u.1) = overlapScore A B R π u.1 (π u.1)
      exact overlapScore_congr_seeds A B hπR u.1 (π u.1)
  have hsum_cand : ∑ u : unrevealedSet R, overlapScore A B R πR u.1 (πU u).1 =
      ∑ u : unrevealedSet R, overlapScore A B R π u.1 (πU u).1 :=
    Finset.sum_congr rfl fun u _ ↦ overlapScore_congr_seeds A B hπR u.1 (πU u).1
  rw [hsum_true, hsum_cand] at hge_πR
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  exact (lt_irrefl _) ((sum_overlapScore_lt_of_exists_ne hπR hstrict πU hu₀).trans_le hge_πR)

/-- **Uniform exact recovery for all Hungarian outputs**: in an admissible `SCSBM` sequence with
connectivity parameters `a, b > 0` and `((a + b) / 2) * s^2 > 1 - α`, there exists `err : ℕ → ℝ`
tending to `0` such that for every `m`, every permutation `π`, and every seed map `πR` agreeing
with `π` on `R_n`, with probability at least `1 - err m`, every Hungarian maximizer `πhat` equals
`π`. -/
theorem isHungarianOutput_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2)))
        (πR : Fin (2 * m + 2) → Fin (2 * m + 2)),
        (∀ r ∈ Rseq (2 * m + 2), πR r = π r) →
        let n := 2 * m + 2
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | ∀ πhat : Fin n → Fin n,
              IsHungarianOutput (Rseq n) (graphA ω) (graphB π ω) πR πhat → πhat = π} := by
  obtain ⟨err, herr, hwhp⟩ := strict_overlapScore_whp hadm ha hb s hgap
  refine ⟨err, herr, fun m π πR hπR ↦ ?_⟩
  dsimp only
  exact (hwhp m π).trans (measureReal_mono fun ω hstrict _ hout ↦
    eq_of_isHungarianOutput_of_strict_overlapScore hπR hstrict hout)

/-- **Exact recovery for the Hungarian seeded matching estimator**: in an admissible `SCSBM`
sequence with `a, b > 0` and `((a + b) / 2) * s^2 > 1 - α`, `hungarianEstimator` recovers the
ground-truth permutation `π` with probability `1 - o(1)` uniformly over `π`, `πR`, and `σR`. -/
theorem hungarian_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2)))
        (πR : Fin (2 * m + 2) → Fin (2 * m + 2))
        (σR : Fin (2 * m + 2) → Bool),
        (∀ r ∈ Rseq (2 * m + 2), πR r = π r) →
        let n := 2 * m + 2
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | hungarianEstimator (Rseq n) (graphA ω) (graphB π ω) πR σR = π} := by
  obtain ⟨err, herr, hhun⟩ := isHungarianOutput_exactRecovery hadm ha hb s hgap
  refine ⟨err, herr, fun m π πR σR hπR ↦ ?_⟩
  dsimp only
  have hinj : Set.InjOn πR (Rseq (2 * m + 2)) := injOn_of_eq_perm_on_seeds hπR
  exact (hhun m π πR hπR).trans (measureReal_mono fun ω hω ↦
    hω _ (isHungarianOutput_hungarianEstimator (graphA ω) (graphB π ω) hinj σR))

/-- Asymptotic limit `P(hungarianEstimator = π_m) → 1` along any sequence of ground-truth
permutations and revealed seed maps above the threshold `((a + b) / 2) * s^2 > 1 - α`. -/
theorem tendsto_hungarian_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2)
    (πSeq : (m : ℕ) → Equiv.Perm (Fin (2 * m + 2)))
    (πRSeq : (m : ℕ) → Fin (2 * m + 2) → Fin (2 * m + 2))
    (σRSeq : (m : ℕ) → Fin (2 * m + 2) → Bool)
    (hπR : ∀ m, ∀ r ∈ Rseq (2 * m + 2), πRSeq m r = πSeq m r) :
    Tendsto (fun m : ℕ ↦
      let n := 2 * m + 2
      (scbmModelMeasure a b s (labSeq n)).real
        {ω | hungarianEstimator (Rseq n) (graphA ω) (graphB (πSeq m) ω)
          (πRSeq m) (σRSeq m) = πSeq m}) atTop (nhds 1) := by
  obtain ⟨err, herr, hprob⟩ := hungarian_exactRecovery hadm ha hb s hgap
  have hlow : Tendsto (fun m ↦ 1 - err m) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub herr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun m ↦ hprob m (πSeq m) (πRSeq m) (σRSeq m) (hπR m))
    (fun m ↦ probReal_univ (μ := scbmModelMeasure a b s (labSeq (2 * m + 2))) ▸
      measureReal_mono (Set.subset_univ _))

end HungarianExactRecovery

/-! ### 3. Error-permutation cycles and exact recovery for greedy matching (`th:greedy_SBM`) -/

section GreedyExactRecovery

private def errorPermUnrevealed {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {πR : V → V} (hπR : ∀ r ∈ R, πR r = π r)
    (πU : unrevealedSet R ≃ unrevealedTarget R πR) :
    Equiv.Perm (unrevealedSet R) :=
  (πU.trans (unrevealedTargetEquiv hπR)).trans (permRestrictToTarget R π).symm

private lemma apply_errorPermUnrevealed {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {πR : V → V} (hπR : ∀ r ∈ R, πR r = π r)
    (πU : unrevealedSet R ≃ unrevealedTarget R πR) (u : unrevealedSet R) :
    π (errorPermUnrevealed hπR πU u).1 = (πU u).1 := by
  have heq : permRestrictToTarget R π (errorPermUnrevealed hπR πU u) =
      unrevealedTargetEquiv hπR (πU u) :=
    (permRestrictToTarget R π).apply_symm_apply _
  simpa only [permRestrictToTarget_apply, unrevealedTargetEquiv_coe] using
    congrArg Subtype.val heq

private lemma errorPermUnrevealed_eq_self_iff {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {πR : V → V} (hπR : ∀ r ∈ R, πR r = π r)
    (πU : unrevealedSet R ≃ unrevealedTarget R πR) (u : unrevealedSet R) :
    errorPermUnrevealed hπR πU u = u ↔ (πU u).1 = π u.1 := by
  constructor
  · intro h
    rw [← apply_errorPermUnrevealed hπR πU u, h]
  · intro h
    apply Subtype.ext
    apply π.injective
    rw [apply_errorPermUnrevealed hπR πU u, h]

private lemma piU_errorPermUnrevealed_symm {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {π : Equiv.Perm V} {πR : V → V} (hπR : ∀ r ∈ R, πR r = π r)
    (πU : unrevealedSet R ≃ unrevealedTarget R πR) (x : unrevealedSet R) :
    πU ((errorPermUnrevealed hπR πU).symm x) =
      (unrevealedTargetEquiv hπR).symm (permRestrictToTarget R π x) :=
  πU.apply_symm_apply _

/-- On the nontrivial cycle of the unrevealed error permutation containing a misaligned vertex
`u₁`, the earliest pair selected by `greedyMatchPairs` yields a misaligned vertex `u₀` whose
assigned partner `(πU u₀).1` has overlap score at least as large as the true match `π u₀.1`. -/
private lemma exists_cycle_score_inversion_of_misaligned {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} {R : Finset V} {π : Equiv.Perm V} {πR : V → V}
    (hπR : ∀ r ∈ R, πR r = π r) (hinj : Set.InjOn πR R)
    {L : List (unrevealedSet R × unrevealedTarget R πR)} (hord : IsGreedyOrder A B R πR L)
    {u₁ : unrevealedSet R}
    (hu₁_ne : (greedyMatchingOfOrder R πR hinj L hord.2.1 u₁).1 ≠ π u₁.1) :
    ∃ u₀ : unrevealedSet R,
      (greedyMatchingOfOrder R πR hinj L hord.2.1 u₀).1 ≠ π u₀.1 ∧
      overlapScore A B R π u₀.1 (π u₀.1) ≤
        overlapScore A B R π u₀.1 (greedyMatchingOfOrder R πR hinj L hord.2.1 u₀).1 := by
  classical
  let πU := greedyMatchingOfOrder R πR hinj L hord.2.1
  let eTarget := unrevealedTargetEquiv hπR
  let ρ := errorPermUnrevealed hπR πU
  have hρ_u₁ : ρ u₁ ≠ u₁ := mt (errorPermUnrevealed_eq_self_iff hπR πU u₁).mp hu₁_ne
  let S : Finset (unrevealedSet R) := Finset.univ.filter (ρ.SameCycle u₁)
  have hu₁_S : u₁ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, Equiv.Perm.SameCycle.refl ρ u₁⟩
  have hS_ne : S.Nonempty := ⟨u₁, hu₁_S⟩
  have hS_mis : ∀ u ∈ S, (πU u).1 ≠ π u.1 := fun u hu ↦ by
    have hcyc : ρ.SameCycle u₁ u := (Finset.mem_filter.mp hu).2
    have hρ_u : ρ u ≠ u := fun hfix ↦ hρ_u₁ (hcyc.apply_eq_self_iff.mpr hfix)
    exact mt (errorPermUnrevealed_eq_self_iff hπR πU u).mpr hρ_u
  let T : Finset (unrevealedTarget R πR) :=
    S.image fun u ↦ eTarget.symm (permRestrictToTarget R π u)
  have hTS : ∀ v ∈ T, ∃ u ∈ S, πU u = v := by
    intro v hv
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hv
    have hx_cyc : ρ.SameCycle u₁ x := (Finset.mem_filter.mp hxS).2
    have hsymm_S : ρ.symm x ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_symm_apply_right.mpr hx_cyc⟩
    exact ⟨ρ.symm x, hsymm_S, piU_errorPermUnrevealed_symm hπR πU x⟩
  obtain ⟨u₀, hu₀S, hu₀_le⟩ := overlapScore_le_of_greedyMatchPairs_first hinj hord hS_ne hTS
  have hv₀T : eTarget.symm (permRestrictToTarget R π u₀) ∈ T := Finset.mem_image_of_mem _ hu₀S
  have hle_πR := hu₀_le _ hv₀T
  change overlapScore A B R πR u₀.1 (π u₀.1) ≤ overlapScore A B R πR u₀.1 (πU u₀).1 at hle_πR
  rw [overlapScore_congr_seeds A B hπR, overlapScore_congr_seeds A B hπR] at hle_πR
  exact ⟨u₀, hS_mis u₀ hu₀S, hle_πR⟩

/-- **Deterministic exact recovery for greedy matching**: if `πR` agrees with the ground-truth
permutation `π` on `R` and every unrevealed vertex `u ∈ U` has strictly larger overlap score with
`π u` than with any off-target candidate `v ∈ V \ π(R)`, then every greedy matching output `πhat`
equals `π`. -/
theorem eq_of_isGreedyOutput_of_strict_overlapScore {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} {R : Finset V} {π : Equiv.Perm V} {πR : V → V}
    (hπR : ∀ r ∈ R, πR r = π r)
    (hstrict : ∀ u ∈ unrevealedSet R, ∀ v ∈ unrevealedTarget R π, v ≠ π u →
      overlapScore A B R π u v < overlapScore A B R π u (π u))
    {πhat : V → V} (hout : IsGreedyOutput R A B πR πhat) :
    πhat = π := by
  rcases hout with ⟨hinj, L, hord, rfl⟩
  rw [combineMatchings_eq_perm_iff hπR]
  by_contra hnot
  push Not at hnot
  obtain ⟨u₁, hu₁_ne⟩ := hnot
  obtain ⟨u₀, hu₀_ne, hle⟩ := exists_cycle_score_inversion_of_misaligned hπR hinj hord hu₁_ne
  let eTarget := unrevealedTargetEquiv hπR
  have hlt := hstrict u₀.1 u₀.2
    (greedyMatchingOfOrder R πR hinj L hord.2.1 u₀).1
    (eTarget (greedyMatchingOfOrder R πR hinj L hord.2.1 u₀)).2 hu₀_ne
  exact (lt_irrefl _) (hlt.trans_le hle)

/-- **Uniform exact recovery for all greedy outputs**: in an admissible `SCSBM` sequence with
connectivity parameters `a, b > 0` and `((a + b) / 2) * s^2 > 1 - α`, there exists `err : ℕ → ℝ`
tending to `0` such that for every `m`, every permutation `π`, and every seed map `πR` agreeing
with `π` on `R_n`, with probability at least `1 - err m`, every greedy matching output `πhat`
equals `π`. -/
theorem isGreedyOutput_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2)))
        (πR : Fin (2 * m + 2) → Fin (2 * m + 2)),
        (∀ r ∈ Rseq (2 * m + 2), πR r = π r) →
        let n := 2 * m + 2
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | ∀ πhat : Fin n → Fin n,
              IsGreedyOutput (Rseq n) (graphA ω) (graphB π ω) πR πhat → πhat = π} := by
  obtain ⟨err, herr, hwhp⟩ := strict_overlapScore_whp hadm ha hb s hgap
  refine ⟨err, herr, fun m π πR hπR ↦ ?_⟩
  dsimp only
  exact (hwhp m π).trans (measureReal_mono fun ω hstrict _ hout ↦
    eq_of_isGreedyOutput_of_strict_overlapScore hπR hstrict hout)

/-- **Exact recovery for the greedy seeded matching estimator**: in an admissible `SCSBM` sequence
with `a, b > 0` and `((a + b) / 2) * s^2 > 1 - α`, `greedyEstimator` recovers the ground-truth
permutation `π` with probability `1 - o(1)` uniformly over `π`, `πR`, and `σR`. -/
theorem greedy_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2)))
        (πR : Fin (2 * m + 2) → Fin (2 * m + 2))
        (σR : Fin (2 * m + 2) → Bool),
        (∀ r ∈ Rseq (2 * m + 2), πR r = π r) →
        let n := 2 * m + 2
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | greedyEstimator (Rseq n) (graphA ω) (graphB π ω) πR σR = π} := by
  obtain ⟨err, herr, hgr⟩ := isGreedyOutput_exactRecovery hadm ha hb s hgap
  refine ⟨err, herr, fun m π πR σR hπR ↦ ?_⟩
  dsimp only
  have hinj : Set.InjOn πR (Rseq (2 * m + 2)) := injOn_of_eq_perm_on_seeds hπR
  exact (hgr m π πR hπR).trans (measureReal_mono fun ω hω ↦
    hω _ (isGreedyOutput_greedyEstimator (graphA ω) (graphB π ω) hinj σR))

/-- Asymptotic limit `P(greedyEstimator = π_m) → 1` along any sequence of ground-truth
permutations and revealed seed maps above the threshold `((a + b) / 2) * s^2 > 1 - α`. -/
theorem tendsto_greedy_exactRecovery {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2)
    (πSeq : (m : ℕ) → Equiv.Perm (Fin (2 * m + 2)))
    (πRSeq : (m : ℕ) → Fin (2 * m + 2) → Fin (2 * m + 2))
    (σRSeq : (m : ℕ) → Fin (2 * m + 2) → Bool)
    (hπR : ∀ m, ∀ r ∈ Rseq (2 * m + 2), πRSeq m r = πSeq m r) :
    Tendsto (fun m : ℕ ↦
      let n := 2 * m + 2
      (scbmModelMeasure a b s (labSeq n)).real
        {ω | greedyEstimator (Rseq n) (graphA ω) (graphB (πSeq m) ω)
          (πRSeq m) (σRSeq m) = πSeq m}) atTop (nhds 1) := by
  obtain ⟨err, herr, hprob⟩ := greedy_exactRecovery hadm ha hb s hgap
  have hlow : Tendsto (fun m ↦ 1 - err m) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub herr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun m ↦ hprob m (πSeq m) (πRSeq m) (σRSeq m) (hπR m))
    (fun m ↦ probReal_univ (μ := scbmModelMeasure a b s (labSeq (2 * m + 2))) ▸
      measureReal_mono (Set.subset_univ _))

end GreedyExactRecovery

end Papers.arxiv_2602_06832
