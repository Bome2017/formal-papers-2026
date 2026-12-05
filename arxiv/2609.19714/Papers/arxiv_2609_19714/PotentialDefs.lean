module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19714.WalkTermination

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tracked Exponential Potential, Invariants, and Initial/Frozen Bounds

This module constructs the Markovian exponential-potential infrastructure for Section 3.3
("The joint tail") of Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala with
Bounded Sets"*:

1. **Independent-set row indexing (`indepRows`, `uniqueIndepCol`, `rowWeight`,
   `trackedActiveRows`)**: establishes uniqueness of the column in an independent set `R` meeting
   each row `i ∈ ℐ`, the total weight bound `≤ r * 2d`, and the active-level column budget
   (`eq:tracked-row-sum`).
2. **Raw updated potential (`rawYHat`)**: formalizes `widehat{Y}_i` and `eq:raw-Y`.
3. **Markovian tracked state (`TrackedWalkState`, `trackedStepPMF`, `iterTrackedPMF`, `trackedX`,
   `trackedPsi`)**: proves projection `(iterTrackedPMF ... t).map walk = iterWalkPMF ... t`,
   `eq:potential-initial` (`Ψ(0) < r/1000`), `eq:process-bounds` (`0 < X_i ≤ p_l⁻¹`,
   `X_{t+1} ≤ XHat_{t+1}`), `TrackedInvariant`, `eq:tracked-row-sum`, and `{R ⊆ B} ⟹ {Ψ > r/100}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

/-! ### Independent-Set Row Indexing and Active Row Weight Sums -/

section IndepSetRows

/-- Signed rows `i` meeting at least one column of `R`. -/
noncomputable def indepRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) : Finset (Fin (2 * m)) := by
  classical
  exact Finset.univ.filter fun i : Fin (2 * m) ↦ ∃ j ∈ R, signedRows A i j ≠ 0

/-- Definitional formula for `indepRows`. -/
theorem indepRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (R : Finset (Fin n))
    [DecidablePred fun i : Fin (2 * m) ↦ ∃ j ∈ R, signedRows A i j ≠ 0] :
    indepRows A R = Finset.univ.filter fun i : Fin (2 * m) ↦ ∃ j ∈ R, signedRows A i j ≠ 0 := by
  dsimp [indepRows]; congr!

/-- Membership characterization for `indepRows`. -/
@[simp]
theorem mem_indepRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) (i : Fin (2 * m)) :
    i ∈ indepRows A R ↔ ∃ j ∈ R, signedRows A i j ≠ 0 := by
  classical rw [indepRows_def]; simp

/-- Column index in `R` meeting signed row `i`, if any exists. -/
noncomputable def uniqueIndepCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) (i : Fin (2 * m)) : Option (Fin n) := by
  classical
  exact if h : ∃ j ∈ R, signedRows A i j ≠ 0 then some (Classical.choose h) else none

/-- Definitional formula for `uniqueIndepCol`. -/
theorem uniqueIndepCol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (R : Finset (Fin n))
    (i : Fin (2 * m)) [Decidable (∃ j ∈ R, signedRows A i j ≠ 0)] :
    uniqueIndepCol A R i =
      if h : ∃ j ∈ R, signedRows A i j ≠ 0 then some (Classical.choose h) else none := by
  dsimp [uniqueIndepCol]; congr!

/-- When `R` is an independent set in `columnGraph A`, `uniqueIndepCol A R i = some j`
characterizes `j ∈ R ∧ signedRows A i j ≠ 0`. -/
theorem uniqueIndepCol_eq_some_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {R : Finset (Fin n)} (hR : (columnGraph A).IsIndepSet (R : Set (Fin n)))
    (i : Fin (2 * m)) (j : Fin n) :
    uniqueIndepCol A R i = some j ↔ j ∈ R ∧ signedRows A i j ≠ 0 := by
  classical
  have hRs : (columnGraph (signedRows A)).IsIndepSet (R : Set (Fin n)) :=
    (isIndepSet_columnGraph_signedRows_iff A (R : Set (Fin n))).mpr hR
  rw [uniqueIndepCol_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    have hc := Classical.choose_spec h
    constructor
    · rintro rfl; exact hc
    · intro hj
      exact isIndepSet_columnGraph_unique_col hRs hc.1 hj.1 hc.2 hj.2
  · simp only [false_iff]
    intro hj; exact h ⟨j, hj⟩

/-- Whenever `uniqueIndepCol A R i = some j`, we have `j ∈ R`, `signedRows A i j ≠ 0`, and
`i ∈ indepRows A R`. -/
theorem mem_of_uniqueIndepCol_eq_some {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {R : Finset (Fin n)} {i : Fin (2 * m)} {j : Fin n}
    (h : uniqueIndepCol A R i = some j) :
    j ∈ R ∧ signedRows A i j ≠ 0 ∧ i ∈ indepRows A R := by
  classical
  rw [uniqueIndepCol_def] at h
  split_ifs at h with hex
  · simp only [Option.some.injEq] at h
    have hc := Classical.choose_spec hex
    rw [← h]
    exact ⟨hc.1, hc.2, (mem_indepRows_iff A R i).mpr hex⟩

/-- Row weight `w_i = |a_{i, j(i)}|` of row `i` on its matched column in `R`. -/
noncomputable def rowWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) (i : Fin (2 * m)) : ℝ :=
  match uniqueIndepCol A R i with
  | some j => |signedRows A i j|
  | none => 0

/-- Definitional formula for `rowWeight`. -/
theorem rowWeight_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) (i : Fin (2 * m)) :
    rowWeight A R i = match uniqueIndepCol A R i with
      | some j => |signedRows A i j|
      | none => 0 := by rfl

/-- `rowWeight` is always nonnegative. -/
theorem rowWeight_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) (i : Fin (2 * m)) : 0 ≤ rowWeight A R i := by
  rw [rowWeight_def]
  cases uniqueIndepCol A R i <;> simp [abs_nonneg]

/-- When all entries of `A` satisfy `|A r c| ≤ 1`, `rowWeight A R i ≤ 1`. -/
theorem rowWeight_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (R : Finset (Fin n)) (i : Fin (2 * m)) :
    rowWeight A R i ≤ 1 := by
  rw [rowWeight_def]
  cases h : uniqueIndepCol A R i with
  | none => norm_num
  | some j => exact abs_signedRows_le_one hA i j

/-- Evaluation of `rowWeight A R i` whenever `uniqueIndepCol A R i = some j`. -/
theorem rowWeight_eq_abs_of_uniqueIndepCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) {i : Fin (2 * m)} {j : Fin n}
    (h : uniqueIndepCol A R i = some j) :
    rowWeight A R i = |signedRows A i j| := by
  rw [rowWeight_def, h]

/-- Decomposition of a sum over any subset `I ⊆ indepRows A R` into disjoint fibers over `j ∈ R`.
-/
theorem sum_subset_indepRows_eq_sum_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin n)) {I : Finset (Fin (2 * m))} (hI : I ⊆ indepRows A R)
    (f : Fin (2 * m) → ℝ) :
    ∑ i ∈ I, f i =
      ∑ j ∈ R, ∑ i ∈ I.filter (fun i ↦ uniqueIndepCol A R i = some j), f i := by
  classical
  let F : Fin n → Finset (Fin (2 * m)) :=
    fun j ↦ I.filter fun i ↦ uniqueIndepCol A R i = some j
  have hbiU : I = R.biUnion F := by
    ext i
    simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    constructor
    · intro hi
      have hmem := (mem_indepRows_iff A R i).mp (hI hi)
      by_cases h : ∃ j ∈ R, signedRows A i j ≠ 0
      · refine ⟨Classical.choose h, (Classical.choose_spec h).1, hi, ?_⟩
        rw [uniqueIndepCol_def]
        exact dite_eq_left h
      · exact absurd hmem h
    · rintro ⟨j, _, hi, _⟩; exact hi
  have hdisj : (R : Set (Fin n)).PairwiseDisjoint F := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    simp only [F, Finset.mem_filter] at hi1 hi2
    exact hne (Option.some.inj (hi1.2.symm.trans hi2.2))
  conv_lhs => rw [hbiU]
  exact Finset.sum_biUnion hdisj

/-- Total weight bound over all rows in `indepRows A R`: `∑ i ∈ indepRows A R, w_i ≤ r * (2 * d)`.
-/
theorem sum_indepRows_rowWeight_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {R : Finset (Fin n)} {d : ℝ} (hd_col : ∀ j : Fin n, absColSum A j ≤ d) :
    ∑ i ∈ indepRows A R, rowWeight A R i ≤ (R.card : ℝ) * (2 * d) := by
  rw [sum_subset_indepRows_eq_sum_cols A R Finset.Subset.rfl]
  calc ∑ j ∈ R, ∑ i ∈ (indepRows A R).filter (fun i ↦ uniqueIndepCol A R i = some j),
          rowWeight A R i
      ≤ ∑ _j ∈ R, (2 * d) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc ∑ i ∈ (indepRows A R).filter (fun i ↦ uniqueIndepCol A R i = some j),
                rowWeight A R i
            = ∑ i ∈ (indepRows A R).filter (fun i ↦ uniqueIndepCol A R i = some j),
                |signedRows A i j| := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [Finset.mem_filter] at hi
              exact rowWeight_eq_abs_of_uniqueIndepCol A R hi.2
          _ ≤ ∑ i : Fin (2 * m), |signedRows A i j| :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
          _ ≤ 2 * d := sum_abs_signedRows_le hd_col j
    _ = (R.card : ℝ) * (2 * d) := by simp

/-- Active tracked rows `ℐ_l(st)` at state `st` and level `l`: rows in `indepRows A R ∩ M_l(st)`
whose matched column in `R` is still alive (`∈ st.alive`). -/
noncomputable def trackedActiveRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (R : Finset (Fin n)) (st : WalkState m n) (l : ℕ) : Finset (Fin (2 * m)) := by
  classical
  exact (indepRows A R).filter fun i ↦
    i ∈ mediumRows A d b st l ∧ ∃ j ∈ st.alive, uniqueIndepCol A R i = some j

/-- Definitional formula for `trackedActiveRows`. -/
theorem trackedActiveRows_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (st : WalkState m n) (l : ℕ)
    [DecidablePred fun i : Fin (2 * m) ↦
      i ∈ mediumRows A d b st l ∧ ∃ j ∈ st.alive, uniqueIndepCol A R i = some j] :
    trackedActiveRows A d b R st l = (indepRows A R).filter fun i ↦
      i ∈ mediumRows A d b st l ∧ ∃ j ∈ st.alive, uniqueIndepCol A R i = some j := by
  dsimp [trackedActiveRows]; congr!

/-- Membership characterization for `trackedActiveRows`. -/
@[simp]
theorem mem_trackedActiveRows_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (st : WalkState m n) (l : ℕ) (i : Fin (2 * m)) :
    i ∈ trackedActiveRows A d b R st l ↔
      i ∈ indepRows A R ∧ i ∈ mediumRows A d b st l ∧
        ∃ j ∈ st.alive, uniqueIndepCol A R i = some j := by
  classical rw [trackedActiveRows_def, Finset.mem_filter]

/-- `trackedActiveRows A d b R st l` is a subset of `indepRows A R`. -/
theorem trackedActiveRows_subset_indepRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (st : WalkState m n) (l : ℕ) :
    trackedActiveRows A d b R st l ⊆ indepRows A R := fun _ hi ↦
  ((mem_trackedActiveRows_iff A d b R st l _).mp hi).1

/-- `trackedActiveRows A d b R st l` is a subset of `mediumRows A d b st l`. -/
theorem trackedActiveRows_subset_mediumRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (st : WalkState m n) (l : ℕ) :
    trackedActiveRows A d b R st l ⊆ mediumRows A d b st l := fun _ hi ↦
  ((mem_trackedActiveRows_iff A d b R st l _).mp hi).2.1

/-- Equation `eq:tracked-row-sum`: at any state `st` satisfying `WalkInvariant` and any level
`l ≤ walkL d b`, `∑ i ∈ ℐ_l(st), w_i ≤ r * walkK d l`. -/
theorem sum_trackedActiveRows_rowWeight_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {st : WalkState m n}
    (hd : 0 < d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (hinv : WalkInvariant A d b z eps st) {l : ℕ} (hl : l ≤ walkL d b) :
    ∑ i ∈ trackedActiveRows A d b R st l, rowWeight A R i ≤ (R.card : ℝ) * walkK d l := by
  classical
  rw [sum_subset_indepRows_eq_sum_cols A R (trackedActiveRows_subset_indepRows A d b R st l)]
  calc ∑ j ∈ R, ∑ i ∈ (trackedActiveRows A d b R st l).filter
          (fun i ↦ uniqueIndepCol A R i = some j), rowWeight A R i
      ≤ ∑ _j ∈ R, walkK d l := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hjS : j ∈ st.alive
        · have hsub : (trackedActiveRows A d b R st l).filter
              (fun i ↦ uniqueIndepCol A R i = some j) ⊆
              Finset.univ.filter (fun i : Fin (2 * m) ↦ l ≤ st.level i) := by
            intro i hi
            rw [Finset.mem_filter, mem_trackedActiveRows_iff] at hi
            have hlv := ((mem_mediumRows_iff A d b st l i).mp hi.1.2.1).1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          calc ∑ i ∈ (trackedActiveRows A d b R st l).filter
                  (fun i ↦ uniqueIndepCol A R i = some j), rowWeight A R i
              = ∑ i ∈ (trackedActiveRows A d b R st l).filter
                  (fun i ↦ uniqueIndepCol A R i = some j), |signedRows A i j| := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                exact rowWeight_eq_abs_of_uniqueIndepCol A R (Finset.mem_filter.mp hi).2
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ l ≤ st.level i),
                  |signedRows A i j| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
            _ ≤ walkK d l := by
                rcases Nat.eq_zero_or_pos l with rfl | hl1
                · rw [walkK_zero]
                  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans
                    (sum_abs_signedRows_le hd_col j)
                · exact hinv.col_budget j hjS l hl1 (hl.trans (Nat.le_succ _))
        · have hempty : (trackedActiveRows A d b R st l).filter
              (fun i ↦ uniqueIndepCol A R i = some j) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            rw [Finset.mem_filter, mem_trackedActiveRows_iff] at hi
            rcases hi.1.2.2 with ⟨j', hj'S, hj'eq⟩
            have hjj' : j' = j := Option.some.inj (hj'eq.symm.trans hi.2)
            exact hjS (hjj' ▸ hj'S)
          rw [hempty, Finset.sum_empty]
          exact walkK_nonneg hd.le l
    _ = (R.card : ℝ) * walkK d l := by simp

end IndepSetRows

/-! ### Pathwise Stopping Times and Auxiliary Exponential Processes -/

section PathwiseProcesses

/-- Raw updated potential `widehat{Y}_i` immediately after stepping `x ↦ x + eps • v`, before
level increments or column removals (`eq:raw-Y`). -/
noncomputable def rawYHat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (i : Fin (2 * m)) : ℝ :=
  rowPotential A d b { st with x := st.x + eps • v } i

/-- Definitional formula for `rawYHat`. -/
theorem rawYHat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) (v : Fin n → ℝ) (i : Fin (2 * m)) :
    rawYHat A d b eps st v i = rowPotential A d b { st with x := st.x + eps • v } i := by rfl

/-- Linear + quadratic increment formula (`eq:raw-Y`) for `rawYHat` along `v` supported on
`st.alive`. -/
theorem rawYHat_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (st : WalkState m n) {v : Fin n → ℝ}
    (hv : ∀ j ∉ st.alive, v j = 0) (i : Fin (2 * m)) :
    rawYHat A d b eps st v i = rowPotential A d b st i + eps * (rowGrad A d b st i ⬝ᵥ v) -
      walkBeta d b (min (st.level i) (walkL d b)) * eps ^ 2 *
        ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 := by
  rw [rawYHat_def]
  linarith [rowPotential_add_eq A d b eps st hv i]

end PathwiseProcesses

/-! ### Markovian Tracked Walk State, Invariant, and Initial/Frozen Bounds -/

section MarkovTrackedWalk

/-- Markovian state augmenting `WalkState m n` with frozen exit values `exited i l` once `(i, l)`
leaves `trackedActiveRows A d b R _ l`. -/
@[ext]
structure TrackedWalkState (m n : ℕ) where
  /-- Current state of Algorithm 1 (`alg:partial`). -/
  walk : WalkState m n
  /-- Frozen exit value `some val` once `(i, l)` exits `ℐ_l`, or `none` prior to exit. -/
  exited : Fin (2 * m) → ℕ → Option ℝ

/-- Initial tracked state at `t = 0`. -/
noncomputable def initTrackedWalkState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) : TrackedWalkState m n :=
  { walk := initWalkState A z eps, exited := fun _ _ ↦ none }

/-- Definitional formula for `initTrackedWalkState`. -/
theorem initTrackedWalkState_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) :
    initTrackedWalkState A z eps =
      { walk := initWalkState A z eps, exited := fun _ _ ↦ none } := by rfl

/-- Single-step tracked batch update applying `walkBatchUpdate` and capping/freezing any `(i, l)`
that exits `trackedActiveRows` on this step. -/
noncomputable def trackedBatchUpdate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) :
    TrackedWalkState m n :=
  let st' := walkBatchUpdate A d b eps ts.walk v
  { walk := st'
    exited := fun i l ↦
      match ts.exited i l with
      | some val => some val
      | none =>
        if i ∈ trackedActiveRows A d b R ts.walk l ∧
            i ∉ trackedActiveRows A d b R st' l then
          some (min (expP l)⁻¹
            (Real.exp (expLambda b l * (rawYHat A d b eps ts.walk v i - walkB b l))))
        else none }

/-- The underlying `WalkState` of `trackedBatchUpdate` equals `walkBatchUpdate`. -/
@[simp]
theorem trackedBatchUpdate_walk {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) :
    (trackedBatchUpdate A d b eps R ts v).walk = walkBatchUpdate A d b eps ts.walk v := by rfl

/-- Entry of `(trackedBatchUpdate ...).exited`. -/
@[simp]
theorem trackedBatchUpdate_exited {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ)
    (i : Fin (2 * m)) (l : ℕ) :
    (trackedBatchUpdate A d b eps R ts v).exited i l =
      match ts.exited i l with
      | some val => some val
      | none =>
        if i ∈ trackedActiveRows A d b R ts.walk l ∧
            i ∉ trackedActiveRows A d b R (walkBatchUpdate A d b eps ts.walk v) l then
          some (min (expP l)⁻¹
            (Real.exp (expLambda b l * (rawYHat A d b eps ts.walk v i - walkB b l))))
        else none := by rfl

/-- Single-step `PMF` on `TrackedWalkState m n`. -/
noncomputable def trackedStepPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) :
    PMF (TrackedWalkState m n) :=
  if 100 < ts.walk.alive.card then
    (walkCovPMF A d b ts.walk).map (trackedBatchUpdate A d b eps R ts)
  else PMF.pure ts

/-- Definitional formula for `trackedStepPMF`. -/
theorem trackedStepPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) :
    trackedStepPMF A d b eps R ts =
      if 100 < ts.walk.alive.card then
        (walkCovPMF A d b ts.walk).map (trackedBatchUpdate A d b eps R ts)
      else PMF.pure ts := by rfl

/-- `trackedStepPMF` has finite support. -/
theorem trackedStepPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) :
    (trackedStepPMF A d b eps R ts).support.Finite := by
  rw [trackedStepPMF_def]
  split_ifs
  · rw [PMF.support_map]
    exact (walkCovPMF_support_finite A d b ts.walk).image _
  · rw [PMF.support_pure]
    exact Set.finite_singleton ts

/-- Pushing `trackedStepPMF` forward along `.walk` recovers `walkStepPMF`. -/
theorem trackedStepPMF_map_walk {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (ts : TrackedWalkState m n) :
    (trackedStepPMF A d b eps R ts).map TrackedWalkState.walk = walkStepPMF A d b eps ts.walk := by
  rw [trackedStepPMF_def, walkStepPMF_def]
  split_ifs with h
  · rw [PMF.map_comp]; rfl
  · exact PMF.pure_map TrackedWalkState.walk ts

/-- `t`-step tracked distribution initialized at `initTrackedWalkState A z eps`. -/
noncomputable def iterTrackedPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (z : Fin n → ℝ) : ℕ → PMF (TrackedWalkState m n)
  | 0 => PMF.pure (initTrackedWalkState A z eps)
  | t + 1 => (iterTrackedPMF A d b eps R z t).bind (trackedStepPMF A d b eps R)

/-- Base case of `iterTrackedPMF` at `t = 0`. -/
@[simp]
theorem iterTrackedPMF_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (z : Fin n → ℝ) :
    iterTrackedPMF A d b eps R z 0 = PMF.pure (initTrackedWalkState A z eps) := by rfl

/-- Recursive step of `iterTrackedPMF` at `t + 1`. -/
@[simp]
theorem iterTrackedPMF_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (z : Fin n → ℝ) (t : ℕ) :
    iterTrackedPMF A d b eps R z (t + 1) =
      (iterTrackedPMF A d b eps R z t).bind (trackedStepPMF A d b eps R) := by rfl

/-- `iterTrackedPMF` has finite support for every `t : ℕ`. -/
theorem iterTrackedPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (z : Fin n → ℝ) (t : ℕ) :
    (iterTrackedPMF A d b eps R z t).support.Finite := by
  induction t with
  | zero => rw [iterTrackedPMF_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ t ih =>
    rw [iterTrackedPMF_succ, PMF.support_bind]
    exact Set.Finite.biUnion ih fun ts _ ↦ trackedStepPMF_support_finite A d b eps R ts

/-- Pushing `iterTrackedPMF` forward along `TrackedWalkState.walk` recovers `iterWalkPMF`. -/
theorem iterTrackedPMF_map_walk {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (R : Finset (Fin n)) (z : Fin n → ℝ) (t : ℕ) :
    (iterTrackedPMF A d b eps R z t).map TrackedWalkState.walk = iterWalkPMF A d b eps z t := by
  induction t with
  | zero =>
    rw [iterTrackedPMF_zero, iterWalkPMF_zero]
    exact PMF.pure_map TrackedWalkState.walk (initTrackedWalkState A z eps)
  | succ t ih =>
    rw [iterTrackedPMF_succ, iterWalkPMF_succ, PMF.map_bind, ← ih, PMF.bind_map]
    exact congrArg _ (funext fun ts ↦ trackedStepPMF_map_walk A d b eps R ts)

/-- Markovian tracked value `trackedX` matching `auxProcessX`. -/
noncomputable def trackedX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (i : Fin (2 * m)) (l : ℕ) : ℝ :=
  match ts.exited i l with
  | some val => val
  | none =>
    if i ∈ trackedActiveRows A d b R ts.walk l then
      Real.exp (expLambda b l * (rowPotential A d b ts.walk i - walkB b l))
    else 1

/-- Definitional formula for `trackedX`. -/
theorem trackedX_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (i : Fin (2 * m)) (l : ℕ) :
    trackedX A d b R ts i l = match ts.exited i l with
      | some val => val
      | none =>
        if i ∈ trackedActiveRows A d b R ts.walk l then
          Real.exp (expLambda b l * (rowPotential A d b ts.walk i - walkB b l))
        else 1 := by rfl

/-- Markovian raw updated value `trackedXHat` matching `auxProcessXHat`. -/
noncomputable def trackedXHat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b eps : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ)
    (i : Fin (2 * m)) (l : ℕ) : ℝ :=
  match ts.exited i l with
  | some val => val
  | none =>
    if i ∈ trackedActiveRows A d b R ts.walk l then
      Real.exp (expLambda b l * (rawYHat A d b eps ts.walk v i - walkB b l))
    else 1

/-- Definitional formula for `trackedXHat`. -/
theorem trackedXHat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b eps : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ)
    (i : Fin (2 * m)) (l : ℕ) :
    trackedXHat A d b eps R ts v i l = match ts.exited i l with
      | some val => val
      | none =>
        if i ∈ trackedActiveRows A d b R ts.walk l then
          Real.exp (expLambda b l * (rawYHat A d b eps ts.walk v i - walkB b l))
        else 1 := by rfl

/-- Level-`l` potential `Ψ_l(ts) = (p_l / k_l) ∑_{i ∈ ℐ} w_i X_i^{(l)}` (`eq:potential`). -/
noncomputable def trackedPsiLevel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (l : ℕ) : ℝ :=
  (expP l / walkK d l) * ∑ i ∈ indepRows A R, rowWeight A R i * trackedX A d b R ts i l

/-- Raw updated level-`l` potential `widehat{Ψ}_l(ts, v)`. -/
noncomputable def trackedPsiLevelHat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b eps : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) (l : ℕ) : ℝ :=
  (expP l / walkK d l) * ∑ i ∈ indepRows A R, rowWeight A R i * trackedXHat A d b eps R ts v i l

/-- Total exponential potential `Ψ(ts) = ∑_{l=0}^L Ψ_l(ts)` (`eq:potential`). -/
noncomputable def trackedPsi {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) : ℝ :=
  ∑ l ∈ Finset.range (walkL d b + 1), trackedPsiLevel A d b R ts l

/-- Total raw updated potential `widehat{Ψ}(ts, v) = ∑_{l=0}^L widehat{Ψ}_l(ts, v)`. -/
noncomputable def trackedPsiHat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b eps : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (walkL d b + 1), trackedPsiLevelHat A d b eps R ts v l

/-- Definitional formula for `trackedPsiLevel`. -/
theorem trackedPsiLevel_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (l : ℕ) :
    trackedPsiLevel A d b R ts l =
      (expP l / walkK d l) * ∑ i ∈ indepRows A R, rowWeight A R i * trackedX A d b R ts i l := by
  rfl

/-- Definitional formula for `trackedPsiLevelHat`. -/
theorem trackedPsiLevelHat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b eps : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) (l : ℕ) :
    trackedPsiLevelHat A d b eps R ts v l =
      (expP l / walkK d l) *
        ∑ i ∈ indepRows A R, rowWeight A R i * trackedXHat A d b eps R ts v i l := by rfl

/-- Definitional formula for `trackedPsi`. -/
theorem trackedPsi_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) :
    trackedPsi A d b R ts = ∑ l ∈ Finset.range (walkL d b + 1), trackedPsiLevel A d b R ts l := by
  rfl

/-- Definitional formula for `trackedPsiHat`. -/
theorem trackedPsiHat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d b eps : ℝ)
    (R : Finset (Fin n)) (ts : TrackedWalkState m n) (v : Fin n → ℝ) :
    trackedPsiHat A d b eps R ts v =
      ∑ l ∈ Finset.range (walkL d b + 1), trackedPsiLevelHat A d b eps R ts v l := by rfl

/-- Step-by-step invariant maintained on `TrackedWalkState` along `iterTrackedPMF`. -/
structure TrackedInvariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b : ℝ) (z : Fin n → ℝ) (eps : ℝ) (R : Finset (Fin n))
    (ts : TrackedWalkState m n) : Prop where
  /-- Underlying `WalkState` satisfies `WalkInvariant`. -/
  walk_inv : WalkInvariant A d b z eps ts.walk
  /-- Underlying `WalkState` satisfies `FrozenNonBInvariant`. -/
  frozen_nonB : FrozenNonBInvariant eps ts.walk
  /-- Every frozen exit value lies in `(0, (expP l)⁻¹]`. -/
  exited_bounds : ∀ i l val, ts.exited i l = some val → 0 < val ∧ val ≤ (expP l)⁻¹
  /-- Any exited `(i, l)` already satisfies `l ≤ level i`, `rowSize ≤ H_l`, and is no longer in
  `trackedActiveRows`. -/
  exited_past : ∀ i l, ts.exited i l ≠ none →
    l ≤ ts.walk.level i ∧ rowSize A ts.walk.alive i ≤ walkH d l ∧
      i ∉ trackedActiveRows A d b R ts.walk l
  /-- Every row meeting an alive column `j ∈ R` that has reached level `l + 1` exited with
  value `some (expP l)⁻¹`. -/
  alive_exited : ∀ j ∈ R ∩ ts.walk.alive, ∀ i ∈ indepRows A R,
    uniqueIndepCol A R i = some j → ∀ l : ℕ, l ≤ walkL d b → l + 1 ≤ ts.walk.level i →
    ts.exited i l = some (expP l)⁻¹
  /-- Every frozen exceptional column `j ∈ R ∩ frozenB` has a witnessing level `l ≤ L` whose
  exited rows with value `(expP l)⁻¹` carry weight strictly exceeding `walkK d (l + 1)`. -/
  frozen_witness : ∀ j ∈ R ∩ ts.walk.frozenB, ∃ l : ℕ, l ≤ walkL d b ∧
    walkK d (l + 1) <
      ∑ i ∈ (indepRows A R).filter
        (fun i ↦ uniqueIndepCol A R i = some j ∧ ts.exited i l = some (expP l)⁻¹),
        rowWeight A R i

/-- Initial tracked state satisfies `TrackedInvariant`. -/
theorem trackedInvariant_init {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : 0 < d) (hb : 0 < b) (heps : 0 ≤ eps) :
    TrackedInvariant A d b z eps R (initTrackedWalkState A z eps) where
  walk_inv := walkInvariant_initWalkState hA hz hd hb heps
  frozen_nonB := frozenNonBInvariant_initWalkState A z eps
  exited_bounds _ _ _ h := by simp [initTrackedWalkState] at h
  exited_past _ _ h := by simp [initTrackedWalkState] at h
  alive_exited _ _ _ _ _ _ _ hl := by simp [initTrackedWalkState] at hl
  frozen_witness _ hj := by simp [initTrackedWalkState] at hj

/-- `trackedBatchUpdate` preserves `TrackedInvariant` along any `v ∈ (walkCovPMF ...).support`. -/
theorem trackedInvariant_batchUpdate {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d) (heps : 0 ≤ eps)
    (hR : (columnGraph A).IsIndepSet (R : Set (Fin n)))
    (halive : 100 < ts.walk.alive.card) (htrack : TrackedInvariant A d b z eps R ts)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b ts.walk).support) :
    TrackedInvariant A d b z eps R (trackedBatchUpdate A d b eps R ts v) := by
  obtain ⟨hinv', hfrz', _⟩ := walkBatchUpdate_invariant_and_sq_norm hA hd hb hbd hd_col heps
    halive htrack.walk_inv htrack.frozen_nonB hv
  set st := ts.walk
  set st' := walkBatchUpdate A d b eps st v
  have hex_step : ∀ j ∈ R ∩ st.alive, ∀ i ∈ indepRows A R, uniqueIndepCol A R i = some j →
      ∀ l : ℕ, l ≤ walkL d b → l + 1 ≤ st'.level i →
      (trackedBatchUpdate A d b eps R ts v).exited i l = some (expP l)⁻¹ := by
    intro j hj i hiI hij l hlL hl_succ
    have hjS : j ∈ st.alive := (Finset.mem_inter.mp hj).2
    by_cases hprev : l + 1 ≤ st.level i
    · have hex := htrack.alive_exited j hj i hiI hij l hlL hprev
      rw [trackedBatchUpdate_exited, hex]
    · have hst'_le : st'.level i ≤ st.level i + 1 := by
        rw [show st'.level i = (walkBatchUpdate A d b eps st v).level i from rfl,
          walkBatchUpdate_level]
        split_ifs <;> omega
      have hlv_eq : st.level i = l := by omega
      have hlv'_eq : st'.level i = l + 1 := by omega
      have hQ : i ∈ crossingRows A d b eps st v := by
        by_contra hnotQ
        have heq : st'.level i = st.level i := by
          rw [show st'.level i = (walkBatchUpdate A d b eps st v).level i from rfl,
            walkBatchUpdate_level]
          simp only [hnotQ, ↓reduceIte]
        omega
      have hcross := (mem_crossingRows_iff A d b eps st v i).mp hQ
      have hiM : i ∈ mediumRows A d b st l := hlv_eq ▸ hcross.1
      have hyhat : 2 * walkB b l ≤ rawYHat A d b eps st v i := hlv_eq ▸ hcross.2
      have hi_act : i ∈ trackedActiveRows A d b R st l :=
        (mem_trackedActiveRows_iff A d b R st l i).mpr ⟨hiI, hiM, j, hjS, hij⟩
      have hnot_act' : i ∉ trackedActiveRows A d b R st' l := by
        intro hmem'
        have hlv_m := ((mem_mediumRows_iff A d b st' l i).mp
          ((mem_trackedActiveRows_iff A d b R st' l i).mp hmem').2.1).1
        omega
      have hex_none : ts.exited i l = none := by
        by_contra hne
        exact (htrack.exited_past i l hne).2.2 hi_act
      rw [trackedBatchUpdate_exited, hex_none]
      split_ifs with hc
      · simp only [Option.some.injEq]
        have hexp_ge : (expP l)⁻¹ ≤
            Real.exp (expLambda b l * (rawYHat A d b eps st v i - walkB b l)) := by
          have hmul : 10 * ((l : ℝ) + 1) ≤
              expLambda b l * (rawYHat A d b eps st v i - walkB b l) := by
            rw [← expLambda_mul_walkB hb l]
            exact mul_le_mul_of_nonneg_left (by linarith) (expLambda_nonneg hb.le l)
          rw [expP_def, ← Real.exp_neg, neg_neg]
          exact Real.exp_le_exp.mpr hmul
        exact min_eq_left hexp_ge
      · exact absurd ⟨hi_act, hnot_act'⟩ hc
  refine ⟨hinv', hfrz', ?_, ?_, ?_, ?_⟩
  · intro i l val hval
    rw [trackedBatchUpdate_exited] at hval
    cases hts : ts.exited i l with
    | some v₀ =>
      rw [hts] at hval
      simp only [Option.some.injEq] at hval
      subst hval
      exact htrack.exited_bounds i l v₀ hts
    | none =>
      rw [hts] at hval
      split_ifs at hval
      simp only [Option.some.injEq] at hval
      subst hval
      exact ⟨lt_min (inv_pos.mpr (expP_pos l)) (Real.exp_pos _), min_le_left _ _⟩
  · intro i l hne
    rw [trackedBatchUpdate_exited] at hne
    cases hts : ts.exited i l with
    | some v₀ =>
      have hpast := htrack.exited_past i l (by simp [hts])
      refine ⟨hpast.1.trans (walkBatchUpdate_level_ge A d b eps st v i),
        (rowSize_mono A (walkBatchUpdate_alive_subset A d b eps st v) i).trans hpast.2.1, ?_⟩
      intro hmem'
      apply hpast.2.2
      rw [trackedBatchUpdate_walk] at hmem'
      rw [mem_trackedActiveRows_iff, mem_mediumRows_iff] at hmem' ⊢
      have hlv_eq : st.level i = l := by
        have hge : st.level i ≤ (walkBatchUpdate A d b eps st v).level i :=
          walkBatchUpdate_level_ge A d b eps st v i
        have hl' : (walkBatchUpdate A d b eps st v).level i = l := hmem'.2.1.1
        have hp : l ≤ st.level i := hpast.1
        omega
      refine ⟨hmem'.1, ⟨hlv_eq, hmem'.2.1.2.1,
        hmem'.2.1.2.2.1.trans_le (rowSize_mono A (walkBatchUpdate_alive_subset A d b eps st v) i),
        hlv_eq ▸ hpast.2.1⟩, ?_⟩
      rcases hmem'.2.2 with ⟨j, hj', hjeq⟩
      exact ⟨j, walkBatchUpdate_alive_subset A d b eps st v hj', hjeq⟩
    | none =>
      rw [hts] at hne
      dsimp only at hne
      split_ifs at hne with hc
      · rw [trackedBatchUpdate_walk]
        have hact := (mem_trackedActiveRows_iff A d b R st l i).mp hc.1
        have hm := (mem_mediumRows_iff A d b st l i).mp hact.2.1
        refine ⟨hm.1 ▸ walkBatchUpdate_level_ge A d b eps st v i,
          (rowSize_mono A (walkBatchUpdate_alive_subset A d b eps st v) i).trans hm.2.2.2, hc.2⟩
      · exact absurd rfl hne
  · intro j hj i hiI hij l hlL hl_succ
    rcases Finset.mem_inter.mp hj with ⟨hjR, hjS'⟩
    exact hex_step j (Finset.mem_inter.mpr ⟨hjR, walkBatchUpdate_alive_subset A d b eps st v hjS'⟩)
      i hiI hij l hlL hl_succ
  · intro j hj
    rcases Finset.mem_inter.mp hj with ⟨hjR, hjB'⟩
    by_cases hjB : j ∈ st.frozenB
    · obtain ⟨l, hlL, hlt⟩ := htrack.frozen_witness j (Finset.mem_inter.mpr ⟨hjR, hjB⟩)
      refine ⟨l, hlL, hlt.trans_le ?_⟩
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
        (fun _ _ _ ↦ rowWeight_nonneg _ _ _)
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, hi.2.1, ?_⟩
      rw [trackedBatchUpdate_exited, hi.2.2]
    · have hjviol : j ∈ violatingCols A d b st'.level st.alive := by
        have hm := (mem_walkBatchUpdate_frozenB_iff A d b eps st v j).mp hjB'
        exact hm.resolve_left hjB
      rw [mem_violatingCols_iff] at hjviol
      rcases hjviol with ⟨hjS, l₁, hl1, hlL1, hlt⟩
      refine ⟨l₁ - 1, by omega, ?_⟩
      have hl_succ : l₁ - 1 + 1 = l₁ := Nat.sub_add_cancel hl1
      rw [hl_succ]
      let F₀ := Finset.univ.filter fun i : Fin (2 * m) ↦ l₁ ≤ st'.level i
      let F₁ := Finset.univ.filter fun i : Fin (2 * m) ↦ l₁ ≤ st'.level i ∧ signedRows A i j ≠ 0
      let F₂ := (indepRows A R).filter fun i ↦
        uniqueIndepCol A R i = some j ∧
          (trackedBatchUpdate A d b eps R ts v).exited i (l₁ - 1) = some (expP (l₁ - 1))⁻¹
      have hF₁_sub : F₁ ⊆ F₀ := fun i hi ↦ by
        simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      have hsum_drop : ∑ i ∈ F₀, |signedRows A i j| = ∑ i ∈ F₁, |signedRows A i j| := by
        symm
        refine Finset.sum_subset hF₁_sub fun i hi0 hi1 ↦ ?_
        simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and,
          not_and, not_not] at hi0 hi1
        rw [hi1 hi0, abs_zero]
      have hsum_eq : ∑ i ∈ F₀, |signedRows A i j| = ∑ i ∈ F₁, rowWeight A R i := by
        rw [hsum_drop]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (rowWeight_eq_abs_of_uniqueIndepCol A R
          ((uniqueIndepCol_eq_some_iff hR i j).mpr ⟨hjR, hi.2⟩)).symm
      have hsub : F₁ ⊆ F₂ := by
        intro i hi
        simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiI : i ∈ indepRows A R := (mem_indepRows_iff A R i).mpr ⟨j, hjR, hi.2⟩
        have hij : uniqueIndepCol A R i = some j :=
          (uniqueIndepCol_eq_some_iff hR i j).mpr ⟨hjR, hi.2⟩
        have hex := hex_step j (Finset.mem_inter.mpr ⟨hjR, hjS⟩) i hiI hij (l₁ - 1) (by omega)
          (hl_succ ▸ hi.1)
        exact Finset.mem_filter.mpr ⟨hiI, hij, hex⟩
      calc walkK d l₁
          < ∑ i ∈ F₀, |signedRows A i j| := hlt
        _ = ∑ i ∈ F₁, rowWeight A R i := hsum_eq
        _ ≤ ∑ i ∈ F₂, rowWeight A R i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ rowWeight_nonneg _ _ _

/-- Every state in `(iterTrackedPMF A d b eps R z t).support` satisfies `TrackedInvariant`. -/
theorem iterTrackedPMF_support_invariant {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps : 0 ≤ eps) (hR : (columnGraph A).IsIndepSet (R : Set (Fin n))) :
    ∀ t : ℕ, ∀ ts ∈ (iterTrackedPMF A d b eps R z t).support,
      TrackedInvariant A d b z eps R ts := by
  intro t
  induction t with
  | zero =>
    intro ts hts
    rw [iterTrackedPMF_zero, PMF.mem_support_pure_iff] at hts
    subst hts
    exact trackedInvariant_init hA hz hd hb heps
  | succ t ih =>
    intro ts' hts'
    rw [iterTrackedPMF_succ, PMF.mem_support_bind_iff] at hts'
    rcases hts' with ⟨ts, hts, hstep⟩
    have htrack := ih ts hts
    rw [trackedStepPMF_def] at hstep
    split_ifs at hstep with halive
    · rw [PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨v, hv, rfl⟩
      exact trackedInvariant_batchUpdate hA hd hb hbd hd_col heps hR halive htrack hv
    · rw [PMF.mem_support_pure_iff] at hstep
      subst hstep
      exact htrack

/-- Positivity of `trackedX` under `TrackedInvariant`. -/
theorem trackedX_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d b eps : ℝ}
    {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (htrack : TrackedInvariant A d b z eps R ts) (i : Fin (2 * m)) (l : ℕ) :
    0 < trackedX A d b R ts i l := by
  rw [trackedX_def]
  cases h : ts.exited i l with
  | some val => exact (htrack.exited_bounds i l val h).1
  | none =>
    split_ifs
    · exact Real.exp_pos _
    · exact zero_lt_one

/-- Upper cap `trackedX ≤ (expP l)⁻¹` (`eq:process-bounds`) under `TrackedInvariant`. -/
theorem trackedX_le_inv_expP {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d b eps : ℝ}
    {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hb : 0 < b) (htrack : TrackedInvariant A d b z eps R ts) (i : Fin (2 * m)) (l : ℕ) :
    trackedX A d b R ts i l ≤ (expP l)⁻¹ := by
  rw [trackedX_def]
  cases h : ts.exited i l with
  | some val => exact (htrack.exited_bounds i l val h).2
  | none =>
    split_ifs with hact
    · have hiM := (mem_trackedActiveRows_iff A d b R ts.walk l i).mp hact |>.2.1
      have hpot := htrack.walk_inv.medium_potential_lt l i hiM
      have hmul : expLambda b l * (rowPotential A d b ts.walk i - walkB b l) ≤
          10 * ((l : ℝ) + 1) := by
        rw [← expLambda_mul_walkB hb l]
        exact mul_le_mul_of_nonneg_left (by linarith) (expLambda_nonneg hb.le l)
      rw [expP_def, ← Real.exp_neg, neg_neg]
      exact Real.exp_le_exp.mpr hmul
    · rw [one_le_inv₀ (expP_pos l)]
      exact expP_le_one l

/-- Monotonicity bound `trackedX (trackedBatchUpdate ts v) ≤ trackedXHat ts v`
(`eq:process-bounds`). -/
theorem trackedX_succ_le_trackedXHat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 ≤ d) (hb : 0 < b)
    (v : Fin n → ℝ) (hx'_le : ∀ j : Fin n, |(ts.walk.x + eps • v) j| ≤ 1)
    (i : Fin (2 * m)) (l : ℕ) :
    trackedX A d b R (trackedBatchUpdate A d b eps R ts v) i l ≤
      trackedXHat A d b eps R ts v i l := by
  rw [trackedX_def, trackedXHat_def, trackedBatchUpdate_exited, trackedBatchUpdate_walk]
  cases hts : ts.exited i l with
  | some val => exact le_rfl
  | none =>
    dsimp only
    by_cases hact : i ∈ trackedActiveRows A d b R ts.walk l
    · by_cases hact' : i ∈ trackedActiveRows A d b R (walkBatchUpdate A d b eps ts.walk v) l
      · simp only [hact, hact', not_true_eq_false, and_false, ↓reduceIte]
        have hm := (mem_mediumRows_iff A d b ts.walk l i).mp
          ((mem_trackedActiveRows_iff A d b R ts.walk l i).mp hact).2.1
        have hm' := (mem_mediumRows_iff A d b (walkBatchUpdate A d b eps ts.walk v) l i).mp
          ((mem_trackedActiveRows_iff A d b R (walkBatchUpdate A d b eps ts.walk v) l i).mp
            hact').2.1
        have hrec' : (walkBatchUpdate A d b eps ts.walk v).recSum i = ts.walk.recSum i := by
          rw [walkBatchUpdate_recSum]
          split_ifs with hnew
          · exfalso
            rcases hnew with ⟨l₀, hl₀', hl₀⟩
            have hl₀_eq :=
              ((mem_mediumRows_iff A d b (walkBatchUpdate A d b eps ts.walk v) l₀ i).mp hl₀').1
            have : l₀ = l := hl₀_eq.symm.trans hm'.1
            exact hl₀ (this ▸ ((mem_trackedActiveRows_iff A d b R ts.walk l i).mp hact).2.1)
          · rfl
        have hpot_eq : rowPotential A d b (walkBatchUpdate A d b eps ts.walk v) i =
            rowPotential A d b { { ts.walk with x := ts.walk.x + eps • v } with
              alive := (walkBatchUpdate A d b eps ts.walk v).alive } i := by
          rw [rowPotential_def, rowPotential_def]
          dsimp only
          rw [← walkBatchUpdate_x A d b eps ts.walk v, hrec', hm'.1, hm.1]
        have hmono := rowPotential_mono_alive A hd hb.le { ts.walk with x := ts.walk.x + eps • v }
          hx'_le (walkBatchUpdate_alive_subset A d b eps ts.walk v) i
        have hpot_le : rowPotential A d b (walkBatchUpdate A d b eps ts.walk v) i ≤
            rawYHat A d b eps ts.walk v i := by
          rw [rawYHat_def]
          exact hpot_eq.symm ▸ hmono
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hpot_le _) (expLambda_nonneg hb.le l))
      · simp only [hact, hact', not_false_eq_true, and_self, ↓reduceIte]
        exact min_le_right _ _
    · by_cases hact' : i ∈ trackedActiveRows A d b R (walkBatchUpdate A d b eps ts.walk v) l
      · simp only [hact, false_and, ↓reduceIte, hact']
        have hact'_mem :=
          (mem_trackedActiveRows_iff A d b R (walkBatchUpdate A d b eps ts.walk v) l i).mp hact'
        have hm' :=
          (mem_mediumRows_iff A d b (walkBatchUpdate A d b eps ts.walk v) l i).mp hact'_mem.2.1
        have hnotM : i ∉ mediumRows A d b ts.walk l := by
          intro hiM
          apply hact
          refine (mem_trackedActiveRows_iff A d b R ts.walk l i).mpr ⟨hact'_mem.1, hiM, ?_⟩
          rcases hact'_mem.2.2 with ⟨j, hj', hjeq⟩
          exact ⟨j, walkBatchUpdate_alive_subset A d b eps ts.walk v hj', hjeq⟩
        have hrec' : (walkBatchUpdate A d b eps ts.walk v).recSum i =
            ∑ j : Fin n, signedRows A i j * (walkBatchUpdate A d b eps ts.walk v).x j := by
          rw [walkBatchUpdate_recSum]
          have hnew : ∃ l₀ : ℕ,
              i ∈ mediumRows A d b (walkBatchUpdate A d b eps ts.walk v) l₀ ∧
                i ∉ mediumRows A d b ts.walk l₀ := ⟨l, hact'_mem.2.1, hnotM⟩
          simp only [hnew, ↓reduceIte, walkBatchUpdate_x]
        have hhd : 0 < d := by
          have hH_pos : 0 < walkH d l := (hb.trans hm'.2.2.1).trans_le hm'.2.2.2
          by_contra! hle0
          have heq0 : d = 0 := le_antisymm hle0 hd
          rw [heq0, walkH_eq] at hH_pos
          simp at hH_pos
        have hpot := rowPotential_le_walkB_of_recSum_eq hhd hb.le hA hm'.1 hm'.2.1 hm'.2.2.2 hrec'
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (expLambda_nonneg hb.le l) (sub_nonpos.mpr hpot))
      · simp only [hact, false_and, ↓reduceIte, hact', le_rfl]

/-- Nonnegativity of `trackedPsiLevel` under `TrackedInvariant`. -/
theorem trackedPsiLevel_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d b eps : ℝ}
    {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hd : 0 < d) (htrack : TrackedInvariant A d b z eps R ts) (l : ℕ) :
    0 ≤ trackedPsiLevel A d b R ts l := by
  rw [trackedPsiLevel_def]
  refine mul_nonneg (div_nonneg (expP_pos l).le (walkK_pos hd l).le) ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (rowWeight_nonneg A R i) (trackedX_pos htrack i l).le

/-- Nonnegativity of `trackedPsi` under `TrackedInvariant`. -/
theorem trackedPsi_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d b eps : ℝ}
    {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hd : 0 < d) (htrack : TrackedInvariant A d b z eps R ts) :
    0 ≤ trackedPsi A d b R ts :=
  Finset.sum_nonneg fun l _ ↦ trackedPsiLevel_nonneg hd htrack l

/-- Monotonicity `trackedPsiLevel (trackedBatchUpdate ts v) l ≤ trackedPsiLevelHat ts v l`. -/
theorem trackedPsiLevel_succ_le_trackedPsiLevelHat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 < b)
    (v : Fin n → ℝ) (hx'_le : ∀ j : Fin n, |(ts.walk.x + eps • v) j| ≤ 1) (l : ℕ) :
    trackedPsiLevel A d b R (trackedBatchUpdate A d b eps R ts v) l ≤
      trackedPsiLevelHat A d b eps R ts v l := by
  rw [trackedPsiLevel_def, trackedPsiLevelHat_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (expP_pos l).le (walkK_pos hd l).le)
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (rowWeight_nonneg A R i)
  exact trackedX_succ_le_trackedXHat hA hd.le hb v hx'_le i l

/-- Monotonicity `trackedPsi (trackedBatchUpdate ts v) ≤ trackedPsiHat ts v`
(`eq:process-bounds`). -/
theorem trackedPsi_succ_le_trackedPsiHat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 < b)
    (v : Fin n → ℝ) (hx'_le : ∀ j : Fin n, |(ts.walk.x + eps • v) j| ≤ 1) :
    trackedPsi A d b R (trackedBatchUpdate A d b eps R ts v) ≤
      trackedPsiHat A d b eps R ts v := by
  rw [trackedPsi_def, trackedPsiHat_def]
  exact Finset.sum_le_sum fun l _ ↦ trackedPsiLevel_succ_le_trackedPsiLevelHat hA hd hb v hx'_le l

/-- Initial bound `trackedX ≤ 1` at `initTrackedWalkState`. -/
theorem trackedX_init_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d b eps : ℝ}
    {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 ≤ b) (i : Fin (2 * m)) (l : ℕ) :
    trackedX A d b R (initTrackedWalkState A z eps) i l ≤ 1 := by
  rw [trackedX_def, initTrackedWalkState_def]
  dsimp only
  split_ifs with hact
  · have hiM := ((mem_trackedActiveRows_iff A d b R (initWalkState A z eps) l i).mp hact).2.1
    have hm := (mem_mediumRows_iff A d b (initWalkState A z eps) l i).mp hiM
    have hpot := rowPotential_le_walkB_of_recSum_eq hd hb hA hm.1 hm.2.1 hm.2.2.2
      (by simp [initWalkState_recSum, initWalkState_x])
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (expLambda_nonneg hb l) (sub_nonpos.mpr hpot)
  · exact le_rfl

/-- Initial potential upper bound `Ψ(0) ≤ r * ∑_{l=0}^L (2d / k_l) p_l`. -/
theorem trackedPsi_init_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d b eps : ℝ}
    {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 ≤ b)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d) :
    trackedPsi A d b R (initTrackedWalkState A z eps) ≤
      (R.card : ℝ) * ∑ l ∈ Finset.range (walkL d b + 1), (2 * d / walkK d l) * expP l := by
  rw [trackedPsi_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [trackedPsiLevel_def]
  have hsum : ∑ i ∈ indepRows A R,
      rowWeight A R i * trackedX A d b R (initTrackedWalkState A z eps) i l ≤
      (R.card : ℝ) * (2 * d) := by
    calc ∑ i ∈ indepRows A R,
            rowWeight A R i * trackedX A d b R (initTrackedWalkState A z eps) i l
        ≤ ∑ i ∈ indepRows A R, rowWeight A R i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_of_le_one_right (rowWeight_nonneg A R i)
            (trackedX_init_le_one hA hd hb i l)
      _ ≤ (R.card : ℝ) * (2 * d) := sum_indepRows_rowWeight_le hd_col
  have hk := walkK_pos hd l
  calc (expP l / walkK d l) *
          ∑ i ∈ indepRows A R,
            rowWeight A R i * trackedX A d b R (initTrackedWalkState A z eps) i l
      ≤ (expP l / walkK d l) * ((R.card : ℝ) * (2 * d)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (expP_pos l).le hk.le)
    _ = (R.card : ℝ) * ((2 * d / walkK d l) * expP l) := by ring

/-- Equation `eq:potential-initial`: when `R` is nonempty, `Ψ(0) < r / 1000`. -/
theorem trackedPsi_init_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d b eps : ℝ}
    {z : Fin n → ℝ} {R : Finset (Fin n)}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 ≤ b)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d) (hR_ne : R.Nonempty) :
    trackedPsi A d b R (initTrackedWalkState A z eps) < (R.card : ℝ) / 1000 := by
  have hr_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr hR_ne.card_pos
  calc trackedPsi A d b R (initTrackedWalkState A z eps)
      ≤ (R.card : ℝ) * ∑ l ∈ Finset.range (walkL d b + 1), (2 * d / walkK d l) * expP l :=
        trackedPsi_init_le hA hd hb hd_col
    _ < (R.card : ℝ) * (1 / 1000) :=
        mul_lt_mul_of_pos_left (sum_walkD_div_walkK_mul_expP_lt hd) hr_pos
    _ = (R.card : ℝ) / 1000 := by ring

/-- Equation `eq:tracked-row-sum` (second half): the evolving active-row contribution to `Ψ_l` is
at most `r`. -/
theorem sum_trackedActiveRows_trackedX_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hd : 0 < d) (hb : 0 < b) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (htrack : TrackedInvariant A d b z eps R ts) {l : ℕ} (hl : l ≤ walkL d b) :
    (expP l / walkK d l) *
        ∑ i ∈ trackedActiveRows A d b R ts.walk l,
          rowWeight A R i * trackedX A d b R ts i l ≤ (R.card : ℝ) := by
  have hp := expP_pos l
  have hk := walkK_pos hd l
  calc (expP l / walkK d l) *
          ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * trackedX A d b R ts i l
      ≤ (expP l / walkK d l) *
          ∑ i ∈ trackedActiveRows A d b R ts.walk l,
            rowWeight A R i * (expP l)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (div_nonneg hp.le hk.le)
        exact mul_le_mul_of_nonneg_left (trackedX_le_inv_expP hb htrack i l)
          (rowWeight_nonneg A R i)
    _ = (1 / walkK d l) * ∑ i ∈ trackedActiveRows A d b R ts.walk l, rowWeight A R i := by
        rw [← Finset.sum_mul]
        field_simp [hp.ne', hk.ne']
    _ ≤ (1 / walkK d l) * ((R.card : ℝ) * walkK d l) :=
        mul_le_mul_of_nonneg_left
          (sum_trackedActiveRows_rowWeight_le hd hd_col htrack.walk_inv hl)
          (one_div_nonneg.mpr hk.le)
    _ = (R.card : ℝ) := by field_simp [hk.ne']

/-- Event implication `{R ⊆ B} ⟹ {Ψ > r / 100}` under `TrackedInvariant` when `R` is nonempty.
-/
theorem trackedPsi_gt_card_div_hundred_of_subset_frozenB {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {R : Finset (Fin n)} {ts : TrackedWalkState m n}
    (hd : 0 < d) (htrack : TrackedInvariant A d b z eps R ts)
    (hR_ne : R.Nonempty) (hRB : R ⊆ ts.walk.frozenB) :
    (R.card : ℝ) / 100 < trackedPsi A d b R ts := by
  classical
  let contrib : Fin n → ℕ → ℝ := fun j l ↦
    (expP l / walkK d l) *
      ∑ i ∈ (indepRows A R).filter (fun i ↦ uniqueIndepCol A R i = some j),
        rowWeight A R i * trackedX A d b R ts i l
  have hlevel_eq : ∀ l : ℕ, trackedPsiLevel A d b R ts l = ∑ j ∈ R, contrib j l := by
    intro l
    rw [trackedPsiLevel_def, sum_subset_indepRows_eq_sum_cols A R Finset.Subset.rfl,
      Finset.mul_sum]
  have hpsi_eq : trackedPsi A d b R ts =
      ∑ j ∈ R, ∑ l ∈ Finset.range (walkL d b + 1), contrib j l := by
    rw [trackedPsi_def]
    simp_rw [hlevel_eq]
    exact Finset.sum_comm
  have hcontrib_nonneg : ∀ j l, 0 ≤ contrib j l := fun j l ↦
    mul_nonneg (div_nonneg (expP_pos l).le (walkK_pos hd l).le)
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (rowWeight_nonneg A R i) (trackedX_pos htrack i l).le)
  have hcol_gt : ∀ j ∈ R, (1 : ℝ) / 100 < ∑ l ∈ Finset.range (walkL d b + 1), contrib j l := by
    intro j hjR
    obtain ⟨l, hlL, hlt⟩ := htrack.frozen_witness j (Finset.mem_inter.mpr ⟨hjR, hRB hjR⟩)
    let F_wit := (indepRows A R).filter
      (fun i ↦ uniqueIndepCol A R i = some j ∧ ts.exited i l = some (expP l)⁻¹)
    let F_all := (indepRows A R).filter (fun i ↦ uniqueIndepCol A R i = some j)
    have hF_sub : F_wit ⊆ F_all := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.1⟩
    have hX_wit : ∀ i ∈ F_wit, rowWeight A R i * trackedX A d b R ts i l =
        rowWeight A R i * (expP l)⁻¹ := by
      intro i hi
      have hex := (Finset.mem_filter.mp hi).2.2
      rw [trackedX_def, hex]
    have hcontrib_gt : (1 : ℝ) / 100 < contrib j l := by
      have hp := expP_pos l
      have hk := walkK_pos hd l
      calc (1 : ℝ) / 100
          = (1 / walkK d l) * walkK d (l + 1) := by rw [walkK_succ]; field_simp [hk.ne']
        _ < (1 / walkK d l) * ∑ i ∈ F_wit, rowWeight A R i :=
            mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hk)
        _ = (expP l / walkK d l) * ∑ i ∈ F_wit, rowWeight A R i * (expP l)⁻¹ := by
            rw [← Finset.sum_mul]; field_simp [hp.ne', hk.ne']
        _ = (expP l / walkK d l) * ∑ i ∈ F_wit, rowWeight A R i * trackedX A d b R ts i l := by
            congr 1; exact Finset.sum_congr rfl fun i hi ↦ (hX_wit i hi).symm
        _ ≤ (expP l / walkK d l) * ∑ i ∈ F_all, rowWeight A R i * trackedX A d b R ts i l := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun i _ _ ↦
                mul_nonneg (rowWeight_nonneg A R i) (trackedX_pos htrack i l).le)
              (div_nonneg hp.le hk.le)
        _ = contrib j l := rfl
    exact hcontrib_gt.trans_le (Finset.single_le_sum (fun l' _ ↦ hcontrib_nonneg j l')
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hlL)))
  rw [hpsi_eq]
  have hsum_gt : ∑ _j ∈ R, ((1 : ℝ) / 100) <
      ∑ j ∈ R, ∑ l ∈ Finset.range (walkL d b + 1), contrib j l :=
    Finset.sum_lt_sum_of_nonempty hR_ne hcol_gt
  simpa [div_eq_mul_inv] using hsum_gt

end MarkovTrackedWalk

end Papers.arxiv_2609_19714
