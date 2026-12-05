module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Landers, Sahil Pontula, Shiekh Zia
   Uddin, Sachin Vaidya, Marin Soljačić, Steven G. Johnson, "CLUSTER: Derivative-free
   optimization of smooth functions with parameter-change costs", arXiv:2606.20498,
   https://arxiv.org/abs/2606.20498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20498.Defs
public import Papers.arxiv_2606_20498.FrobeniusUpdate

/-!
# Coordinate-Level Trust-Region Step Evaluation and Refinement (CLUSTER)

Formalization under standard Lean axioms of the CLUSTER coordinate-level trust-region step on
`EuclideanSpace ℝ (Fin n)`, its structural invariants, boundary cases, and parameter-cost bounds:

1. **Decrease ratio, loop state, and step operators**: actual-to-predicted ratio `agreementRatio`,
   loop state `ClusterLoopState`, `initClusterLoopState`, `ClusterStepResult`, parameterized loop
   `clusterLoopBody` / `runClusterLoop` / `clusterStepWithUpdater`, and `clusterTrustRegionStep`.
2. **Model invariants and single-cluster recovery**: set-membership preservation
   `clusterStepWithUpdater_qFinal_mem`, fixed center `clusterTrustRegionStep_xc`, center value
   `clusterTrustRegionStep_c`, interpolation preservation `clusterTrustRegionStep_interp_X`, and
   exact single-cluster recovery `clusterTrustRegionStep_singleClusterPartition`.
3. **First-cluster progress and closed-ball containment**: non-empty evaluation
   `clusterTrustRegionStep_evalPoints_ne_nil`, positive leading movement
   `clusterTrustRegionStep_first_eval_ne_xc`, and closed-ball containment
   `clusterTrustRegionStep_mem_closedBall`.
4. **Best-value safeguard, parameter-change cost, and two-dimensional witnesses**: optimality
   `clusterTrustRegionStep_f_xBest_le`, safeguard `clusterTrustRegionStep_f_xNew_le_of_exists_lt`,
   cost bound `clusterTrustRegionStep_traceCoordChanges_le`, skip savings
   `clusterTrustRegionStep_traceCoordChanges_le_sub_of_skip` /
   `clusterTrustRegionStep_exists_skip_of_length_lt`, and two-dimensional witnesses of skipping,
   safeguard activation, and intermediate Frobenius model refinement.

## Main declarations

- **Carriers & operators**: `agreementRatio`, `ClusterLoopState`, `ClusterStepResult`,
  `initClusterLoopState`, `clusterLoopBody`, `runClusterLoop`, `clusterStepWithUpdater`,
  `clusterTrustRegionStep`.
- **Invariants & recovery**: `clusterStepWithUpdater_qFinal_mem`, `clusterTrustRegionStep_xc`,
  `clusterTrustRegionStep_c`, `clusterTrustRegionStep_interp_X`,
  `clusterTrustRegionStep_singleClusterPartition`, `clusterTrustRegionStep_evalPoints_ne_nil`,
  `clusterTrustRegionStep_first_eval_ne_xc`, `clusterTrustRegionStep_mem_closedBall`.
- **Safeguard, cost & witnesses**: `clusterTrustRegionStep_f_xBest_le`,
  `clusterTrustRegionStep_f_xNew_le_of_exists_lt`, `clusterTrustRegionStep_traceCoordChanges_le`,
  `clusterTrustRegionStep_traceCoordChanges_le_sub_of_skip`,
  `clusterTrustRegionStep_exists_skip_of_length_lt`,
  `clusterTrustRegionStep_skip_speedup_witness`, `clusterTrustRegionStep_safeguard_witness`,
  `clusterTrustRegionStep_model_refinement_witness`.

## Source correspondence

- `article.tex`, Section 2  (lines 104–194)
  and Section 3.1  (line 209):
  - Line 106: `clusterTrustRegionStep_singleClusterPartition`.
  - Lines 114–163: `agreementRatio`, `ClusterLoopState`,
    `ClusterStepResult`, `clusterLoopBody`, `runClusterLoop`, `clusterTrustRegionStep`.
  - Lines 181–193: `clusterTrustRegionStep_first_eval_ne_xc`, `clusterTrustRegionStep_xc`,
    `clusterTrustRegionStep_mem_closedBall`, `clusterTrustRegionStep_f_xBest_le`,
    `clusterTrustRegionStep_f_xNew_le_of_exists_lt`.
  - Line 209: `clusterTrustRegionStep_traceCoordChanges_le`,
    `clusterTrustRegionStep_traceCoordChanges_le_sub_of_skip`,
    `clusterTrustRegionStep_exists_skip_of_length_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20498

/-! ### Decrease Agreement Ratio, Loop State, and Step Result -/

/-- Trust-region actual-to-predicted decrease ratio `(f q.xc - f x) / (q.eval q.xc - q.eval x)`
relative to `q.xc`. Defaults to `0` under division by zero when `q.eval q.xc = q.eval x`. -/
noncomputable def agreementRatio {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (f q.xc - f x) / (q.eval q.xc - q.eval x)

lemma agreementRatio_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) :
    agreementRatio f q x = (f q.xc - f x) / (q.eval q.xc - q.eval x) := rfl

lemma agreementRatio_eq_div_c {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) (x : EuclideanSpace ℝ (Fin n)) :
    agreementRatio f q x = (f q.xc - f x) / (q.c - q.eval x) := by
  rw [agreementRatio_def, q.eval_xc]

@[simp, grind =] lemma agreementRatio_xc {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : CenteredQuadPoly n) : agreementRatio f q q.xc = 0 := by
  rw [agreementRatio_def, sub_self, zero_div]

lemma agreementRatio_self_eval {n : ℕ} (q : CenteredQuadPoly n) {x : EuclideanSpace ℝ (Fin n)}
    (hne : q.eval x ≠ q.eval q.xc) : agreementRatio q.eval q x = 1 := by
  rw [agreementRatio_def, div_self (sub_ne_zero.mpr hne.symm)]

/-- Mutable state threaded through the coordinate-cluster loop of a CLUSTER trust-region step. -/
@[ext]
structure ClusterLoopState (n : ℕ) where
  /-- Current centered quadratic interpolation model `q`. -/
  q : CenteredQuadPoly n
  /-- Current potential minimizer `x_pot`. -/
  xPot : EuclideanSpace ℝ (Fin n)
  /-- Current candidate point `x_cur`. -/
  xCur : EuclideanSpace ℝ (Fin n)
  /-- Most recently evaluated physical configuration `x_rec`. -/
  xRec : EuclideanSpace ℝ (Fin n)
  /-- Point achieving the smallest objective value seen so far `x_best`. -/
  xBest : EuclideanSpace ℝ (Fin n)
  /-- Union of coordinate clusters already visited by the loop. -/
  completedCoords : Finset (Fin n)
  /-- Ordered list of points evaluated during the cluster loop. -/
  evalPoints : List (EuclideanSpace ℝ (Fin n))

/-- Result bundle returned by a single CLUSTER trust-region step. -/
@[ext]
structure ClusterStepResult (n : ℕ) where
  /-- Returned iterate `x_new` after the final best-point safeguard. -/
  xNew : EuclideanSpace ℝ (Fin n)
  /-- Final centered quadratic model returned by the cluster loop. -/
  qFinal : CenteredQuadPoly n
  /-- Best intermediate point tracked during the cluster loop. -/
  xBest : EuclideanSpace ℝ (Fin n)
  /-- Final physical point `x_rec` at loop termination. -/
  xRecFinal : EuclideanSpace ℝ (Fin n)
  /-- Ordered list of all intermediate points evaluated during the cluster loop. -/
  evalPoints : List (EuclideanSpace ℝ (Fin n))

/-- Initial loop state prior to traversing sorted coordinate clusters. -/
def initClusterLoopState {n : ℕ} (q₀ : CenteredQuadPoly n)
    (xPot xRec : EuclideanSpace ℝ (Fin n)) : ClusterLoopState n :=
  { q := q₀, xPot := xPot, xCur := xRec, xRec := xRec, xBest := q₀.xc
    completedCoords := ∅, evalPoints := [] }

section InitStateAPI
variable {n : ℕ} (q₀ : CenteredQuadPoly n) (xPot xRec : EuclideanSpace ℝ (Fin n))
lemma initClusterLoopState_def : initClusterLoopState q₀ xPot xRec =
    { q := q₀, xPot := xPot, xCur := xRec, xRec := xRec, xBest := q₀.xc
      completedCoords := ∅, evalPoints := [] } := rfl
@[simp, grind =] lemma initClusterLoopState_q : (initClusterLoopState q₀ xPot xRec).q = q₀ := rfl
@[simp, grind =] lemma initClusterLoopState_xPot :
    (initClusterLoopState q₀ xPot xRec).xPot = xPot := rfl
@[simp, grind =] lemma initClusterLoopState_xCur :
    (initClusterLoopState q₀ xPot xRec).xCur = xRec := rfl
@[simp, grind =] lemma initClusterLoopState_xRec :
    (initClusterLoopState q₀ xPot xRec).xRec = xRec := rfl
@[simp, grind =] lemma initClusterLoopState_xBest :
    (initClusterLoopState q₀ xPot xRec).xBest = q₀.xc := rfl
@[simp, grind =] lemma initClusterLoopState_completedCoords :
    (initClusterLoopState q₀ xPot xRec).completedCoords = ∅ := rfl
@[simp, grind =] lemma initClusterLoopState_evalPoints :
    (initClusterLoopState q₀ xPot xRec).evalPoints = [] := rfl
end InitStateAPI

/-! ### Parameterized Cluster Loop and Algorithm 1 (`clusterTrustRegionStep`) -/

/-- Single coordinate-cluster iteration of the CLUSTER trust-region loop at zero-based index `idx`
out of `totalClusters` sorted clusters, parameterized by model update operator `updater`. -/
noncomputable def clusterLoopBody {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (totalClusters idx : ℕ) (C : Finset (Fin n)) (st : ClusterLoopState n) : ClusterLoopState n :=
  let xCand := clusterOverwrite C st.xCur st.xPot
  if 0 < idx ∧ ‖xCand - st.xRec‖ < κ₁ * R then
    { st with
      xCur := clusterOverwrite C xCand st.xRec, completedCoords := st.completedCoords ∪ C }
  else
    let evalPoints' := st.evalPoints ++ [xCand]
    let xBest' := if f xCand < f st.xBest then xCand else st.xBest
    let r := agreementRatio f st.q xCand
    let completed' := st.completedCoords ∪ C
    if (1 - κ₂ ≤ r ∧ r ≤ 1 + κ₂) ∨ totalClusters ≤ idx + 1 then
      { st with
        xCur := xCand, xRec := xCand, xBest := xBest'
        completedCoords := completed', evalPoints := evalPoints' }
    else
      let q' := updater xCand st.q
      let xPot' := subspaceTRMinimizer q' xCand R completed'
      { q := q', xPot := xPot', xCur := xCand, xRec := xCand
        xBest := xBest', completedCoords := completed', evalPoints := evalPoints' }

lemma clusterLoopBody_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (totalClusters idx : ℕ) (C : Finset (Fin n)) (st : ClusterLoopState n) :
    clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st =
      let xCand := clusterOverwrite C st.xCur st.xPot
      if 0 < idx ∧ ‖xCand - st.xRec‖ < κ₁ * R then
        { st with
          xCur := clusterOverwrite C xCand st.xRec, completedCoords := st.completedCoords ∪ C }
      else
        let evalPoints' := st.evalPoints ++ [xCand]
        let xBest' := if f xCand < f st.xBest then xCand else st.xBest
        let r := agreementRatio f st.q xCand
        let completed' := st.completedCoords ∪ C
        if (1 - κ₂ ≤ r ∧ r ≤ 1 + κ₂) ∨ totalClusters ≤ idx + 1 then
          { st with
            xCur := xCand, xRec := xCand, xBest := xBest'
            completedCoords := completed', evalPoints := evalPoints' }
        else
          let q' := updater xCand st.q
          let xPot' := subspaceTRMinimizer q' xCand R completed'
          { q := q', xPot := xPot', xCur := xCand, xRec := xCand
            xBest := xBest', completedCoords := completed', evalPoints := evalPoints' } := rfl

lemma clusterLoopBody_of_skip {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {R κ₁ κ₂ : ℝ}
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    {totalClusters idx : ℕ} {C : Finset (Fin n)} {st : ClusterLoopState n}
    (hskip : 0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R) :
    clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st =
      { st with
        xCur := clusterOverwrite C (clusterOverwrite C st.xCur st.xPot) st.xRec
        completedCoords := st.completedCoords ∪ C } := by
  rw [clusterLoopBody_def]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hskip h

lemma clusterLoopBody_of_eval_skip_update {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {R κ₁ κ₂ : ℝ}
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    {totalClusters idx : ℕ} {C : Finset (Fin n)} {st : ClusterLoopState n}
    (hnoskip : ¬(0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R))
    (hnoupd : (1 - κ₂ ≤ agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ∧
        agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ≤ 1 + κ₂) ∨
      totalClusters ≤ idx + 1) :
    clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st =
      { st with
        xCur := clusterOverwrite C st.xCur st.xPot, xRec := clusterOverwrite C st.xCur st.xPot
        xBest := if f (clusterOverwrite C st.xCur st.xPot) < f st.xBest then
          clusterOverwrite C st.xCur st.xPot else st.xBest
        completedCoords := st.completedCoords ∪ C
        evalPoints := st.evalPoints ++ [clusterOverwrite C st.xCur st.xPot] } := by
  rw [clusterLoopBody_def]
  change (if 0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnoskip]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hnoupd h

lemma clusterLoopBody_of_eval_update {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {R κ₁ κ₂ : ℝ}
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    {totalClusters idx : ℕ} {C : Finset (Fin n)} {st : ClusterLoopState n}
    (hnoskip : ¬(0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R))
    (hupd : ¬((1 - κ₂ ≤ agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ∧
        agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ≤ 1 + κ₂) ∨
      totalClusters ≤ idx + 1)) :
    clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st =
      { q := updater (clusterOverwrite C st.xCur st.xPot) st.q
        xPot := subspaceTRMinimizer (updater (clusterOverwrite C st.xCur st.xPot) st.q)
          (clusterOverwrite C st.xCur st.xPot) R (st.completedCoords ∪ C)
        xCur := clusterOverwrite C st.xCur st.xPot, xRec := clusterOverwrite C st.xCur st.xPot
        xBest := if f (clusterOverwrite C st.xCur st.xPot) < f st.xBest then
          clusterOverwrite C st.xCur st.xPot else st.xBest
        completedCoords := st.completedCoords ∪ C
        evalPoints := st.evalPoints ++ [clusterOverwrite C st.xCur st.xPot] } := by
  rw [clusterLoopBody_def]
  change (if 0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnoskip]; dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hupd

private lemma clusterLoopBody_cases {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (totalClusters idx : ℕ) (C : Finset (Fin n)) (st : ClusterLoopState n) :
    (0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R ∧
      clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st =
        { st with
          xCur := clusterOverwrite C (clusterOverwrite C st.xCur st.xPot) st.xRec
          completedCoords := st.completedCoords ∪ C }) ∨
    (¬(0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R) ∧
      ((1 - κ₂ ≤ agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ∧
          agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ≤ 1 + κ₂) ∨
        totalClusters ≤ idx + 1) ∧
      clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st =
        { st with
          xCur := clusterOverwrite C st.xCur st.xPot, xRec := clusterOverwrite C st.xCur st.xPot
          xBest := if f (clusterOverwrite C st.xCur st.xPot) < f st.xBest then
            clusterOverwrite C st.xCur st.xPot else st.xBest
          completedCoords := st.completedCoords ∪ C
          evalPoints := st.evalPoints ++ [clusterOverwrite C st.xCur st.xPot] }) ∨
    (¬(0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R) ∧
      ¬((1 - κ₂ ≤ agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ∧
          agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ≤ 1 + κ₂) ∨
        totalClusters ≤ idx + 1) ∧
      clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st =
        { q := updater (clusterOverwrite C st.xCur st.xPot) st.q
          xPot := subspaceTRMinimizer (updater (clusterOverwrite C st.xCur st.xPot) st.q)
            (clusterOverwrite C st.xCur st.xPot) R (st.completedCoords ∪ C)
          xCur := clusterOverwrite C st.xCur st.xPot, xRec := clusterOverwrite C st.xCur st.xPot
          xBest := if f (clusterOverwrite C st.xCur st.xPot) < f st.xBest then
            clusterOverwrite C st.xCur st.xPot else st.xBest
          completedCoords := st.completedCoords ∪ C
          evalPoints := st.evalPoints ++ [clusterOverwrite C st.xCur st.xPot] }) := by
  by_cases hskip : 0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R
  · exact Or.inl ⟨hskip.1, hskip.2, clusterLoopBody_of_skip hskip⟩
  · by_cases hnoupd : (1 - κ₂ ≤ agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ∧
        agreementRatio f st.q (clusterOverwrite C st.xCur st.xPot) ≤ 1 + κ₂) ∨
      totalClusters ≤ idx + 1
    · exact Or.inr (Or.inl ⟨hskip, hnoupd, clusterLoopBody_of_eval_skip_update hskip hnoupd⟩)
    · exact Or.inr (Or.inr ⟨hskip, hnoupd, clusterLoopBody_of_eval_update hskip hnoupd⟩)

/-- Traverses a list of coordinate clusters sequentially using `clusterLoopBody`. -/
noncomputable def runClusterLoop {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (totalClusters idx : ℕ) : List (Finset (Fin n)) → ClusterLoopState n → ClusterLoopState n
  | [], st => st
  | C :: cs, st =>
      runClusterLoop f R κ₁ κ₂ updater totalClusters (idx + 1) cs
        (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st)

section RunLoopAPI

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
  (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
  (totalClusters idx : ℕ)

@[simp, grind =] lemma runClusterLoop_nil (st : ClusterLoopState n) :
    runClusterLoop f R κ₁ κ₂ updater totalClusters idx [] st = st := rfl

@[simp, grind =] lemma runClusterLoop_cons (C : Finset (Fin n)) (cs : List (Finset (Fin n)))
    (st : ClusterLoopState n) :
    runClusterLoop f R κ₁ κ₂ updater totalClusters idx (C :: cs) st =
      runClusterLoop f R κ₁ κ₂ updater totalClusters (idx + 1) cs
        (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st) := rfl

lemma runClusterLoop_append (cs₁ cs₂ : List (Finset (Fin n))) (st : ClusterLoopState n) :
    runClusterLoop f R κ₁ κ₂ updater totalClusters idx (cs₁ ++ cs₂) st =
      runClusterLoop f R κ₁ κ₂ updater totalClusters (idx + cs₁.length) cs₂
        (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs₁ st) := by
  induction cs₁ generalizing idx st with
  | nil => simp
  | cons C rest ih =>
    simp only [List.cons_append, runClusterLoop_cons, List.length_cons, ih]
    rw [show idx + 1 + rest.length = idx + (rest.length + 1) by omega]

/-- `runClusterLoop` coincides with folding `clusterLoopBody` over `cs.zipIdx idx`. -/
lemma runClusterLoop_eq_foldl_zipIdx (cs : List (Finset (Fin n))) (st : ClusterLoopState n) :
    runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st =
      (cs.zipIdx idx).foldl
        (fun s p ↦ clusterLoopBody f R κ₁ κ₂ updater totalClusters p.2 p.1 s) st := by
  induction cs generalizing idx st with
  | nil => rfl
  | cons C rest ih => simp only [runClusterLoop_cons, List.zipIdx_cons, List.foldl_cons, ih]

end RunLoopAPI

/-- Parameterized CLUSTER trust-region step running `runClusterLoop` across
`sortClusters P xPot q₀.xc`, followed by the final `xBest` safeguard. -/
noncomputable def clusterStepWithUpdater {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    ClusterStepResult n :=
  let sorted := sortClusters P xPot q₀.xc
  let final := runClusterLoop f R κ₁ κ₂ updater sorted.length 0 sorted
    (initClusterLoopState q₀ xPot xRec)
  { xNew := if f final.xBest < f q₀.xc ∧ f q₀.xc < f final.xCur then final.xBest else final.xCur,
    qFinal := final.q, xBest := final.xBest, xRecFinal := final.xRec,
    evalPoints := final.evalPoints }

lemma clusterStepWithUpdater_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater =
      let sorted := sortClusters P xPot q₀.xc
      let final := runClusterLoop f R κ₁ κ₂ updater sorted.length 0 sorted
        (initClusterLoopState q₀ xPot xRec)
      { xNew :=
          if f final.xBest < f q₀.xc ∧ f q₀.xc < f final.xCur then final.xBest else final.xCur,
        qFinal := final.q, xBest := final.xBest, xRecFinal := final.xRec,
        evalPoints := final.evalPoints } := rfl

/-- **CLUSTER trust-region step**: evaluates candidate cluster updates in descending order of
projected step length `‖clusterProj C (xPot - q₀.xc)‖`, skips non-initial updates smaller than
`κ₁ * R`, refines the quadratic model via `frobUpdateQuadPoly f X` and re-optimizes remaining
coordinates via `subspaceTRMinimizer` whenever the decrease agreement ratio falls outside
`[1 - κ₂, 1 + κ₂]` prior to the last cluster, and applies the final `xBest` safeguard. -/
noncomputable def clusterTrustRegionStep {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    ClusterStepResult n :=
  clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ (fun xCand q ↦ frobUpdateQuadPoly f X xCand q)

lemma clusterTrustRegionStep_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂ =
      clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂
        (fun xCand q ↦ frobUpdateQuadPoly f X xCand q) := rfl

/-! ### Structural Loop Invariants on Coordinates, `xCur = xRec`, and `evalPoints` -/

section LoopInvariants

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
  (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
  (totalClusters idx : ℕ)

@[simp, grind =]
lemma clusterLoopBody_completedCoords (C : Finset (Fin n)) (st : ClusterLoopState n) :
    (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).completedCoords =
      st.completedCoords ∪ C := by
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h]

lemma runClusterLoop_completedCoords (cs : List (Finset (Fin n))) (st : ClusterLoopState n) :
    (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).completedCoords =
      st.completedCoords ∪ cs.toFinset.biUnion id := by
  induction cs generalizing idx st with
  | nil => simp
  | cons C rest ih =>
    rw [runClusterLoop_cons, ih, clusterLoopBody_completedCoords, List.toFinset_cons,
      Finset.biUnion_insert, id_eq, Finset.union_assoc]

lemma clusterLoopBody_xCur_eq_xRec (C : Finset (Fin n)) {st : ClusterLoopState n}
    (hcur : st.xCur = st.xRec) :
    (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).xCur =
      (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).xRec := by
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h, clusterOverwrite_overwrite_left, hcur, clusterOverwrite_self]
  · rw [h]
  · rw [h]

lemma runClusterLoop_xCur_eq_xRec (cs : List (Finset (Fin n))) {st : ClusterLoopState n}
    (hcur : st.xCur = st.xRec) :
    (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).xCur =
      (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).xRec := by
  induction cs generalizing idx st with
  | nil => exact hcur
  | cons C rest ih =>
    exact ih (idx + 1) (clusterLoopBody_xCur_eq_xRec f R κ₁ κ₂ updater totalClusters idx C hcur)

lemma clusterLoopBody_evalPoints_prefix (C : Finset (Fin n)) (st : ClusterLoopState n) :
    st.evalPoints <+: (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).evalPoints := by
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h]
  · rw [h]; exact List.prefix_append _ _
  · rw [h]; exact List.prefix_append _ _

lemma runClusterLoop_evalPoints_prefix (cs : List (Finset (Fin n))) (st : ClusterLoopState n) :
    st.evalPoints <+: (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).evalPoints := by
  induction cs generalizing idx st with
  | nil => exact List.prefix_rfl
  | cons C rest ih =>
    exact (clusterLoopBody_evalPoints_prefix f R κ₁ κ₂ updater totalClusters idx C st).trans
      (ih (idx + 1) _)

lemma clusterLoopBody_length_evalPoints_le (C : Finset (Fin n)) (st : ClusterLoopState n) :
    (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).evalPoints.length ≤
      st.evalPoints.length + 1 := by
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h]; exact Nat.le_succ _
  · rw [h]; simp
  · rw [h]; simp

lemma runClusterLoop_length_evalPoints_le (cs : List (Finset (Fin n))) (st : ClusterLoopState n) :
    (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).evalPoints.length ≤
      st.evalPoints.length + cs.length := by
  induction cs generalizing idx st with
  | nil => simp
  | cons C rest ih =>
    rw [runClusterLoop_cons, List.length_cons]
    have hstep := clusterLoopBody_length_evalPoints_le f R κ₁ κ₂ updater totalClusters idx C st
    have hrest := ih (idx + 1) (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st)
    omega

end LoopInvariants

/-- Traversing all sorted clusters of `P` from `initClusterLoopState` marks every coordinate in
`Fin n` as completed (`Finset.univ`). -/
theorem runClusterLoop_sortClusters_completedCoords {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    (runClusterLoop f R κ₁ κ₂ updater (sortClusters P xPot q₀.xc).length 0
      (sortClusters P xPot q₀.xc) (initClusterLoopState q₀ xPot xRec)).completedCoords =
      Finset.univ := by
  rw [runClusterLoop_completedCoords, initClusterLoopState_completedCoords, Finset.empty_union]
  have hfin : (sortClusters P xPot q₀.xc).toFinset = P.clusters.toFinset := by
    ext C; simp [mem_sortClusters]
  rw [hfin, P.biUnion_toFinset_eq_univ]

/-- `clusterStepWithUpdater` performs at most `P.clusters.length` objective evaluations. -/
theorem clusterStepWithUpdater_length_evalPoints_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints.length ≤
      P.clusters.length := by
  rw [clusterStepWithUpdater_def]; dsimp only
  simpa using runClusterLoop_length_evalPoints_le f R κ₁ κ₂ updater
    (sortClusters P xPot q₀.xc).length 0 (sortClusters P xPot q₀.xc)
    (initClusterLoopState q₀ xPot xRec)

/-- `clusterTrustRegionStep` performs at most `P.clusters.length` objective evaluations. -/
theorem clusterTrustRegionStep_length_evalPoints_le {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints.length ≤ P.clusters.length :=
  clusterStepWithUpdater_length_evalPoints_le f P R xPot xRec q₀ κ₁ κ₂ _

/-! ### Model Invariant Preservation and Fixed-Center / Center-Value Theorems -/

lemma runClusterLoop_q_mem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {R κ₁ κ₂ : ℝ}
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    {totalClusters idx : ℕ} {cs : List (Finset (Fin n))} {st : ClusterLoopState n}
    {S : Set (CenteredQuadPoly n)} (hst : st.q ∈ S)
    (hUpd : ∀ x ∈ (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).evalPoints,
      ∀ q ∈ S, updater x q ∈ S) :
    (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).q ∈ S := by
  induction cs generalizing idx st with
  | nil => exact hst
  | cons C rest ih =>
    rw [runClusterLoop_cons] at hUpd ⊢; refine ih ?_ hUpd
    rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · rw [h]; exact hst
    · rw [h]; exact hst
    · have hmem : clusterOverwrite C st.xCur st.xPot ∈
          (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).evalPoints := by rw [h]; simp
      have hpref := runClusterLoop_evalPoints_prefix f R κ₁ κ₂ updater totalClusters (idx + 1)
        rest (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st)
      rw [h]; exact hUpd _ (hpref.subset hmem) st.q hst

/-- **General model-set preservation**: if `q₀ ∈ S` and `updater x q ∈ S` along `evalPoints`, then
`qFinal ∈ S`. -/
theorem clusterStepWithUpdater_qFinal_mem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : ClusterPartition n} {R : ℝ} {xPot xRec : EuclideanSpace ℝ (Fin n)}
    {q₀ : CenteredQuadPoly n} {κ₁ κ₂ : ℝ}
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    {S : Set (CenteredQuadPoly n)} (hq₀ : q₀ ∈ S)
    (hUpd : ∀ x ∈ (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints,
      ∀ q ∈ S, updater x q ∈ S) :
    (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).qFinal ∈ S := by
  rw [clusterStepWithUpdater_def] at hUpd ⊢; exact runClusterLoop_q_mem hq₀ hUpd

/-- Center preservation for `clusterStepWithUpdater` whenever `updater` preserves `.xc`. -/
theorem clusterStepWithUpdater_xc {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    (hUpd : ∀ x q, (updater x q).xc = q.xc) :
    (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).qFinal.xc = q₀.xc :=
  clusterStepWithUpdater_qFinal_mem (S := {q | q.xc = q₀.xc}) rfl fun x _ _ hq ↦ (hUpd x _).trans hq

/-- Center-value preservation for `clusterStepWithUpdater` whenever `updater` preserves `.c`. -/
theorem clusterStepWithUpdater_c {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    (hUpd : ∀ x q, (updater x q).c = q.c) :
    (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).qFinal.c = q₀.c :=
  clusterStepWithUpdater_qFinal_mem (S := {q | q.c = q₀.c}) rfl fun x _ _ hq ↦ (hUpd x _).trans hq

/-- **Fixed trust-region center invariant**: `clusterTrustRegionStep` leaves `xc` unchanged. -/
@[simp, grind =] theorem clusterTrustRegionStep_xc {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).qFinal.xc = q₀.xc :=
  clusterStepWithUpdater_xc f P R xPot xRec q₀ κ₁ κ₂ fun x q ↦ frobUpdateQuadPoly_xc f X x q

/-- **Fixed center-value invariant**: `clusterTrustRegionStep` leaves `c = q(xc)` unchanged. -/
@[simp, grind =] theorem clusterTrustRegionStep_c {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).qFinal.c = q₀.c :=
  clusterStepWithUpdater_c f P R xPot xRec q₀ κ₁ κ₂ fun x q ↦ frobUpdateQuadPoly_c f X x q

/-- **Interpolation preservation on `X`**: if `q₀` interpolates `f` on `X`, so does `qFinal`. -/
theorem clusterTrustRegionStep_interp_X {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    {X : Fin m → EuclideanSpace ℝ (Fin n)} {q₀ : CenteredQuadPoly n} (κ₁ κ₂ : ℝ)
    (hq₀ : ∀ k : Fin m, q₀.eval (X k) = f (X k)) :
    ∀ k : Fin m,
      (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).qFinal.eval (X k) = f (X k) := by
  rw [clusterTrustRegionStep_def]
  refine clusterStepWithUpdater_qFinal_mem
    (S := {q : CenteredQuadPoly n | ∀ k : Fin m, q.eval (X k) = f (X k)}) hq₀ fun x _ q hq ↦ ?_
  by_cases hfeas : ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
      ΔH.IsSymm ∧ IsFrobUpdateFeasible q.xc X x (f x - q.eval x) 0 Δg ΔH
  · exact (frobUpdateQuadPoly_spec hq hfeas).1
  · rw [frobUpdateQuadPoly_def, dite_eq_right_of_eq_false (eq_false hfeas)]; exact hq

/-! ### Single-Cluster Exact Recovery of the Standard Trust-Region Step -/

section SingleAndFirstCluster

variable {n m : ℕ}

/-- **Single-cluster exact recovery (`clusterStepWithUpdater`)**: on `singleClusterPartition n hn`,
the cluster loop evaluates `f` solely at `xPot`, leaves `qFinal = q₀`, and returns `xNew = xPot`. -/
theorem clusterStepWithUpdater_singleClusterPartition (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    clusterStepWithUpdater f (singleClusterPartition n hn) R xPot xRec q₀ κ₁ κ₂ updater =
      { xNew := xPot, qFinal := q₀, xBest := if f xPot < f q₀.xc then xPot else q₀.xc,
        xRecFinal := xPot, evalPoints := [xPot] } := by
  rw [clusterStepWithUpdater_def]
  simp only [sortClusters_singleClusterPartition, List.length_singleton, runClusterLoop_cons,
    runClusterLoop_nil]
  rw [clusterLoopBody_of_eval_skip_update (by simp) (Or.inr le_rfl)]
  simp only [initClusterLoopState_q, initClusterLoopState_xPot, initClusterLoopState_xCur,
    initClusterLoopState_xBest, initClusterLoopState_evalPoints, clusterOverwrite_univ,
    List.nil_append]
  have hfalse :
      ¬(f (if f xPot < f q₀.xc then xPot else q₀.xc) < f q₀.xc ∧ f q₀.xc < f xPot) := by
    by_cases hlt : f xPot < f q₀.xc
    · rintro ⟨_, hgt⟩; exact lt_asymm hlt hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; rintro ⟨hirr, _⟩; exact lt_irrefl _ hirr
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]

/-- **Single-cluster exact recovery of the standard trust-region step**: on
`singleClusterPartition n hn` (`0 < n`), `clusterTrustRegionStep` evaluates `f` once at `xPot`,
leaves `q₀` untouched, and returns `xNew = xPot`. -/
theorem clusterTrustRegionStep_singleClusterPartition (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    let res := clusterTrustRegionStep f (singleClusterPartition n hn) R xPot xRec X q₀ κ₁ κ₂
    res.xNew = xPot ∧ res.qFinal = q₀ ∧ res.evalPoints = [xPot] ∧ res.xRecFinal = xPot := by
  dsimp only; rw [clusterTrustRegionStep_def, clusterStepWithUpdater_singleClusterPartition]
  exact ⟨rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem clusterTrustRegionStep_singleClusterPartition_xNew (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    (clusterTrustRegionStep f (singleClusterPartition n hn) R xPot xRec X q₀ κ₁ κ₂).xNew = xPot :=
  (clusterTrustRegionStep_singleClusterPartition hn f R xPot xRec X q₀ κ₁ κ₂).1

@[simp, grind =] theorem clusterTrustRegionStep_singleClusterPartition_qFinal (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    (clusterTrustRegionStep f (singleClusterPartition n hn) R xPot xRec X q₀ κ₁ κ₂).qFinal = q₀ :=
  (clusterTrustRegionStep_singleClusterPartition hn f R xPot xRec X q₀ κ₁ κ₂).2.1

@[simp, grind =] theorem clusterTrustRegionStep_singleClusterPartition_evalPoints (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    (clusterTrustRegionStep f (singleClusterPartition n hn) R xPot xRec X q₀ κ₁ κ₂).evalPoints =
      [xPot] :=
  (clusterTrustRegionStep_singleClusterPartition hn f R xPot xRec X q₀ κ₁ κ₂).2.2.1

/-! ### First-Cluster Progress and Non-Empty Evaluation -/

/-- For `0 < n`, `evalPoints` of `clusterStepWithUpdater` begins with
`clusterOverwrite C₀ xRec xPot` on the leading sorted cluster `C₀`. -/
theorem exists_cons_evalPoints_clusterStepWithUpdater (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    ∃ rest : List (EuclideanSpace ℝ (Fin n)),
      (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints =
        clusterOverwrite ((sortClusters P xPot q₀.xc).head (sortClusters_ne_nil P hn xPot q₀.xc))
          xRec xPot :: rest := by
  rw [clusterStepWithUpdater_def]; dsimp only
  obtain ⟨C₀, cs, hcons⟩ := List.exists_cons_of_ne_nil (sortClusters_ne_nil P hn xPot q₀.xc)
  simp only [hcons, List.head_cons, runClusterLoop_cons]
  have hst₁_eval :
      (clusterLoopBody f R κ₁ κ₂ updater (C₀ :: cs).length 0 C₀
        (initClusterLoopState q₀ xPot xRec)).evalPoints = [clusterOverwrite C₀ xRec xPot] := by
    rcases clusterLoopBody_cases f R κ₁ κ₂ updater (C₀ :: cs).length 0 C₀
      (initClusterLoopState q₀ xPot xRec) with ⟨h0, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact absurd h0 (lt_irrefl 0)
    · rw [h]; rfl
    · rw [h]; rfl
  have hpref := runClusterLoop_evalPoints_prefix f R κ₁ κ₂ updater (C₀ :: cs).length 1 cs
    (clusterLoopBody f R κ₁ κ₂ updater (C₀ :: cs).length 0 C₀ (initClusterLoopState q₀ xPot xRec))
  rw [hst₁_eval] at hpref; obtain ⟨rest, hrest⟩ := hpref; exact ⟨rest, hrest.symm⟩

/-- For `0 < n`, `evalPoints` of `clusterTrustRegionStep` begins with
`clusterOverwrite C₀ xRec xPot` on the leading sorted cluster `C₀`. -/
theorem exists_cons_evalPoints_clusterTrustRegionStep (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    ∃ rest : List (EuclideanSpace ℝ (Fin n)),
      (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints =
        clusterOverwrite ((sortClusters P xPot q₀.xc).head (sortClusters_ne_nil P hn xPot q₀.xc))
          xRec xPot :: rest :=
  exists_cons_evalPoints_clusterStepWithUpdater f P hn R xPot xRec q₀ κ₁ κ₂ _

theorem clusterStepWithUpdater_evalPoints_ne_nil (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints ≠ [] := by
  obtain ⟨rest, hcons⟩ :=
    exists_cons_evalPoints_clusterStepWithUpdater f P hn R xPot xRec q₀ κ₁ κ₂ updater
  rw [hcons]; exact List.cons_ne_nil _ _

/-- **Non-empty evaluation guarantee**: for `0 < n`, `clusterTrustRegionStep` evaluates `f` at
least once. -/
theorem clusterTrustRegionStep_evalPoints_ne_nil (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints ≠ [] :=
  clusterStepWithUpdater_evalPoints_ne_nil f P hn R xPot xRec q₀ κ₁ κ₂ _

theorem clusterStepWithUpdater_head_evalPoints (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    ((clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints).head
      (clusterStepWithUpdater_evalPoints_ne_nil f P hn R xPot xRec q₀ κ₁ κ₂ updater) =
      clusterOverwrite ((sortClusters P xPot q₀.xc).head (sortClusters_ne_nil P hn xPot q₀.xc))
        xRec xPot := by
  obtain ⟨rest, hcons⟩ :=
    exists_cons_evalPoints_clusterStepWithUpdater f P hn R xPot xRec q₀ κ₁ κ₂ updater
  simp [hcons]

/-- Explicit formula for the first point evaluated by `clusterTrustRegionStep` (`0 < n`). -/
theorem clusterTrustRegionStep_head_evalPoints (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    ((clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints).head
      (clusterTrustRegionStep_evalPoints_ne_nil f P hn R xPot xRec X q₀ κ₁ κ₂) =
      clusterOverwrite ((sortClusters P xPot q₀.xc).head (sortClusters_ne_nil P hn xPot q₀.xc))
        xRec xPot :=
  clusterStepWithUpdater_head_evalPoints f P hn R xPot xRec q₀ κ₁ κ₂ _

/-- **First-cluster progress (`clusterStepWithUpdater`)**: when `0 < n`, `xRec = q₀.xc`, and
`xPot ≠ q₀.xc`, the first evaluated point `x₁` satisfies `x₁ ≠ q₀.xc` and
`0 < changedCoordCount q₀.xc x₁`. -/
theorem clusterStepWithUpdater_first_eval_ne_xc (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) {xPot xRec : EuclideanSpace ℝ (Fin n)}
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (hxRec : xRec = q₀.xc) (hne : xPot ≠ q₀.xc) :
    let x₁ := ((clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints).head
      (clusterStepWithUpdater_evalPoints_ne_nil f P hn R xPot xRec q₀ κ₁ κ₂ updater)
    x₁ ≠ q₀.xc ∧ 0 < changedCoordCount q₀.xc x₁ := by
  intro x₁
  have hx₁ : x₁ = clusterOverwrite
      ((sortClusters P xPot q₀.xc).head (sortClusters_ne_nil P hn xPot q₀.xc)) q₀.xc xPot := by
    dsimp only [x₁]; rw [clusterStepWithUpdater_head_evalPoints f P hn, hxRec]
  have hne_xc : x₁ ≠ q₀.xc := by rw [hx₁]; exact clusterOverwrite_head_sortClusters_ne P hn hne
  exact ⟨hne_xc, changedCoordCount_pos_iff.mpr hne_xc.symm⟩

/-- **First-cluster progress (`clusterTrustRegionStep`)**: when `0 < n`, `xRec = q₀.xc`, and
`xPot ≠ q₀.xc`, the first evaluated point `x₁` strictly moves away from `q₀.xc` and satisfies
`0 < changedCoordCount q₀.xc x₁`, preventing zero-parameter-change trust-region steps. -/
theorem clusterTrustRegionStep_first_eval_ne_xc (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (hn : 0 < n) (R : ℝ) {xPot xRec : EuclideanSpace ℝ (Fin n)}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ : ℝ) (hxRec : xRec = q₀.xc) (hne : xPot ≠ q₀.xc) :
    let x₁ := ((clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints).head
      (clusterTrustRegionStep_evalPoints_ne_nil f P hn R xPot xRec X q₀ κ₁ κ₂)
    x₁ ≠ q₀.xc ∧ 0 < changedCoordCount q₀.xc x₁ :=
  clusterStepWithUpdater_first_eval_ne_xc f P hn R q₀ κ₁ κ₂ _ hxRec hne

end SingleAndFirstCluster

/-! ### Trust-Region Closed-Ball Containment Invariant -/

private lemma norm_sq_eq_sum_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ∑ i, (v.ofLp i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

private lemma mem_closedBall_of_coord_abs_le {n : ℕ} {xc u v : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hv : v ∈ Metric.closedBall xc R)
    (hcoord : ∀ i : Fin n, |u.ofLp i - xc.ofLp i| ≤ |v.ofLp i - xc.ofLp i|) :
    u ∈ Metric.closedBall xc R := by
  rw [mem_closedBall_iff_norm] at hv ⊢
  have hR : 0 ≤ R := (norm_nonneg _).trans hv
  have hsq : ‖u - xc‖ ^ 2 ≤ ‖v - xc‖ ^ 2 := by
    rw [norm_sq_eq_sum_ofLp, norm_sq_eq_sum_ofLp]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [PiLp.sub_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  nlinarith [norm_nonneg (u - xc), pow_le_pow_left₀ (norm_nonneg _) hv 2]

private def loopBallInv {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (st : ClusterLoopState n) : Prop :=
  st.q.xc = xc ∧ st.xCur = st.xRec ∧
  (∀ i ∉ st.completedCoords, st.xCur.ofLp i = xc.ofLp i) ∧
  (∀ i ∈ st.completedCoords, |st.xCur.ofLp i - xc.ofLp i| ≤ |st.xPot.ofLp i - xc.ofLp i|) ∧
  st.xCur ∈ Metric.closedBall xc R ∧ st.xBest ∈ Metric.closedBall xc R ∧
  st.xPot ∈ Metric.closedBall xc R ∧ (∀ z ∈ st.evalPoints, z ∈ Metric.closedBall xc R)

private lemma loopBallInv_init {n : ℕ} (q₀ : CenteredQuadPoly n)
    {xPot xRec : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hxRec : xRec = q₀.xc) (hxPot : xPot ∈ Metric.closedBall q₀.xc R) :
    loopBallInv q₀.xc R (initClusterLoopState q₀ xPot xRec) := by
  have hxc_mem : q₀.xc ∈ Metric.closedBall q₀.xc R :=
    Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.mp hxPot))
  exact ⟨rfl, rfl, fun i _ ↦ by simp [hxRec], fun i hi ↦ absurd hi (Finset.notMem_empty i),
    by simpa [hxRec] using hxc_mem, hxc_mem, hxPot, fun _ hz ↦ absurd hz List.not_mem_nil⟩

private lemma loopBallInv_clusterLoopBody {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {xc : EuclideanSpace ℝ (Fin n)} (R κ₁ κ₂ : ℝ)
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    (hUpd : ∀ x ∈ Metric.closedBall xc R, ∀ q : CenteredQuadPoly n,
      q.xc = xc → (updater x q).xc = xc)
    (totalClusters idx : ℕ) (C : Finset (Fin n)) {st : ClusterLoopState n}
    (hinv : loopBallInv xc R st) :
    loopBallInv xc R (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st) := by
  rcases hinv with ⟨hq_xc, hxCur_rec, hunvis, hdom, hxCur_mem, hxBest_mem, hxPot_mem, heval_mem⟩
  set xCand := clusterOverwrite C st.xCur st.xPot
  have hxCand_dom : ∀ i : Fin n, |xCand.ofLp i - xc.ofLp i| ≤ |st.xPot.ofLp i - xc.ofLp i| := by
    intro i; by_cases hiC : i ∈ C
    · rw [clusterOverwrite_apply_of_mem hiC]
    · rw [clusterOverwrite_apply_of_notMem hiC]
      by_cases hiF : i ∈ st.completedCoords
      · exact hdom i hiF
      · rw [hunvis i hiF, sub_self, abs_zero]; exact abs_nonneg _
  have hxCand_mem : xCand ∈ Metric.closedBall xc R :=
    mem_closedBall_of_coord_abs_le hxPot_mem hxCand_dom
  have hxCand_unvis : ∀ i ∉ st.completedCoords ∪ C, xCand.ofLp i = xc.ofLp i := fun i hi ↦ by
    rw [Finset.mem_union, not_or] at hi; rw [clusterOverwrite_apply_of_notMem hi.2, hunvis i hi.1]
  have hxBest'_mem :
      (if f xCand < f st.xBest then xCand else st.xBest) ∈ Metric.closedBall xc R := by
    split_ifs <;> assumption
  have heval'_mem : ∀ z ∈ st.evalPoints ++ [xCand], z ∈ Metric.closedBall xc R := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    · exact heval_mem z h
    · rw [List.mem_singleton.mp h]; exact hxCand_mem
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h]
    have hreset : clusterOverwrite C xCand st.xRec = st.xCur := by
      dsimp only [xCand]; rw [clusterOverwrite_overwrite_left, hxCur_rec, clusterOverwrite_self]
    refine ⟨hq_xc, by dsimp only; rw [hreset, hxCur_rec], ?_, ?_,
      by dsimp only; rwa [hreset], hxBest_mem, hxPot_mem, heval_mem⟩
    · intro i hi; dsimp only at hi ⊢; rw [hreset]
      exact hunvis i fun hmem ↦ hi (Finset.mem_union_left C hmem)
    · intro i hi; dsimp only at hi ⊢; rw [hreset]
      by_cases hiF : i ∈ st.completedCoords
      · exact hdom i hiF
      · rw [hunvis i hiF, sub_self, abs_zero]; exact abs_nonneg _
  · rw [h]
    exact ⟨hq_xc, rfl, hxCand_unvis, fun i _ ↦ hxCand_dom i,
      hxCand_mem, hxBest'_mem, hxPot_mem, heval'_mem⟩
  · rw [h]
    set q' := updater xCand st.q
    set completed' := st.completedCoords ∪ C
    have hq'_xc : q'.xc = xc := hUpd xCand hxCand_mem st.q hq_xc
    have hproj_le : ‖clusterProj completed' (xCand - q'.xc)‖ ≤ R := by
      rw [hq'_xc]; exact (norm_clusterProj_le completed' (xCand - xc)).trans
        (mem_closedBall_iff_norm.mp hxCand_mem)
    have hxPot'_mem : subspaceTRMinimizer q' xCand R completed' ∈ Metric.closedBall xc R := by
      simpa only [hq'_xc] using (subspaceTRMinimizer_mem q' hproj_le).1
    refine ⟨hq'_xc, rfl, hxCand_unvis, ?_, hxCand_mem, hxBest'_mem, hxPot'_mem, heval'_mem⟩
    intro i hi; dsimp only at hi ⊢
    rw [subspaceTRMinimizer_fixed_coords q' xCand R completed' hi]

private lemma loopBallInv_runClusterLoop {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {xc : EuclideanSpace ℝ (Fin n)} (R κ₁ κ₂ : ℝ)
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    (hUpd : ∀ x ∈ Metric.closedBall xc R, ∀ q : CenteredQuadPoly n,
      q.xc = xc → (updater x q).xc = xc)
    (totalClusters idx : ℕ) (cs : List (Finset (Fin n))) {st : ClusterLoopState n}
    (hinv : loopBallInv xc R st) :
    loopBallInv xc R (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st) := by
  induction cs generalizing idx st with
  | nil => exact hinv
  | cons C rest ih =>
    exact ih (idx + 1) (loopBallInv_clusterLoopBody f R κ₁ κ₂ hUpd totalClusters idx C hinv)

/-- **Closed-ball containment (`clusterStepWithUpdater`)**: when `xRec = q₀.xc`,
`xPot ∈ Metric.closedBall q₀.xc R`, and `updater` preserves `.xc` on `Metric.closedBall q₀.xc R`,
every point in `evalPoints`, `xBest`, `xRecFinal`, and `xNew` lie in `Metric.closedBall q₀.xc R`. -/
theorem clusterStepWithUpdater_mem_closedBall {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) {xPot xRec : EuclideanSpace ℝ (Fin n)}
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    {updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n}
    (hUpd : ∀ x ∈ Metric.closedBall q₀.xc R, ∀ q : CenteredQuadPoly n,
      q.xc = q₀.xc → (updater x q).xc = q₀.xc)
    (hxRec : xRec = q₀.xc) (hxPot : xPot ∈ Metric.closedBall q₀.xc R) :
    let res := clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater
    (∀ z ∈ res.evalPoints, z ∈ Metric.closedBall q₀.xc R) ∧ res.xBest ∈ Metric.closedBall q₀.xc R ∧
      res.xRecFinal ∈ Metric.closedBall q₀.xc R ∧ res.xNew ∈ Metric.closedBall q₀.xc R := by
  dsimp only; rw [clusterStepWithUpdater_def]; dsimp only
  rcases loopBallInv_runClusterLoop f R κ₁ κ₂ hUpd
    (sortClusters P xPot q₀.xc).length 0 (sortClusters P xPot q₀.xc)
    (loopBallInv_init q₀ hxRec hxPot) with ⟨_, hxCur_rec, _, _, hxCur_mem, hxBest_mem, _, heval⟩
  refine ⟨heval, hxBest_mem, hxCur_rec ▸ hxCur_mem, ?_⟩; split_ifs <;> assumption

/-- **Trust-region closed-ball containment (`clusterTrustRegionStep`)**: when `xRec = q₀.xc` and
`xPot ∈ Metric.closedBall q₀.xc R`, every evaluated intermediate point in `evalPoints`, `xBest`,
`xRecFinal`, and `xNew` lie inside `Metric.closedBall q₀.xc R`. -/
theorem clusterTrustRegionStep_mem_closedBall {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) {xPot xRec : EuclideanSpace ℝ (Fin n)}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ : ℝ) (hxRec : xRec = q₀.xc) (hxPot : xPot ∈ Metric.closedBall q₀.xc R) :
    let res := clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂
    (∀ z ∈ res.evalPoints, z ∈ Metric.closedBall q₀.xc R) ∧ res.xBest ∈ Metric.closedBall q₀.xc R ∧
      res.xRecFinal ∈ Metric.closedBall q₀.xc R ∧ res.xNew ∈ Metric.closedBall q₀.xc R :=
  clusterStepWithUpdater_mem_closedBall f P R q₀ κ₁ κ₂
    (fun x _ q hq ↦ (frobUpdateQuadPoly_xc f X x q).trans hq) hxRec hxPot

theorem clusterTrustRegionStep_xNew_mem_closedBall {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) {xPot xRec : EuclideanSpace ℝ (Fin n)}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (hxRec : xRec = q₀.xc) (hxPot : xPot ∈ Metric.closedBall q₀.xc R) :
    (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).xNew ∈ Metric.closedBall q₀.xc R :=
  (clusterTrustRegionStep_mem_closedBall f P R X q₀ κ₁ κ₂ hxRec hxPot).2.2.2

/-! ### Best-Value Safeguard Theorems -/

section BestHelpers

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xc : EuclideanSpace ℝ (Fin n)) (R κ₁ κ₂ : ℝ)
  (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
  (totalClusters idx : ℕ)

private lemma xBest_inv_clusterLoopBody (C : Finset (Fin n)) {st : ClusterLoopState n}
    (hle_xc : f st.xBest ≤ f xc) (hmem : st.xBest = xc ∨ st.xBest ∈ st.evalPoints)
    (hle_eval : ∀ z ∈ st.evalPoints, f st.xBest ≤ f z) :
    let st' := clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st
    f st'.xBest ≤ f xc ∧ (st'.xBest = xc ∨ st'.xBest ∈ st'.evalPoints) ∧
      (∀ z ∈ st'.evalPoints, f st'.xBest ≤ f z) := by
  dsimp only; set xCand := clusterOverwrite C st.xCur st.xPot
  have hxBest'_le_old : f (if f xCand < f st.xBest then xCand else st.xBest) ≤ f st.xBest := by
    split_ifs with hlt <;> [exact hlt.le; exact le_rfl]
  have hxBest'_le_cand : f (if f xCand < f st.xBest then xCand else st.xBest) ≤ f xCand := by
    split_ifs with hlt <;> [exact le_rfl; exact not_lt.mp hlt]
  have hxBest'_mem : (if f xCand < f st.xBest then xCand else st.xBest) = xc ∨
      (if f xCand < f st.xBest then xCand else st.xBest) ∈ st.evalPoints ++ [xCand] := by
    split_ifs with hlt
    · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self xCand))
    · exact hmem.imp id (List.mem_append_left _)
  have hxBest'_all : ∀ z ∈ st.evalPoints ++ [xCand],
      f (if f xCand < f st.xBest then xCand else st.xBest) ≤ f z := fun z hz ↦ by
    rcases List.mem_append.mp hz with h | h
    · exact hxBest'_le_old.trans (hle_eval z h)
    · rw [List.mem_singleton.mp h]; exact hxBest'_le_cand
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h]; exact ⟨hle_xc, hmem, hle_eval⟩
  · rw [h]; exact ⟨hxBest'_le_old.trans hle_xc, hxBest'_mem, hxBest'_all⟩
  · rw [h]; exact ⟨hxBest'_le_old.trans hle_xc, hxBest'_mem, hxBest'_all⟩

private lemma xBest_inv_runClusterLoop (cs : List (Finset (Fin n))) {st : ClusterLoopState n}
    (hle_xc : f st.xBest ≤ f xc) (hmem : st.xBest = xc ∨ st.xBest ∈ st.evalPoints)
    (hle_eval : ∀ z ∈ st.evalPoints, f st.xBest ≤ f z) :
    let st' := runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st
    f st'.xBest ≤ f xc ∧ (st'.xBest = xc ∨ st'.xBest ∈ st'.evalPoints) ∧
      (∀ z ∈ st'.evalPoints, f st'.xBest ≤ f z) := by
  induction cs generalizing idx st with
  | nil => exact ⟨hle_xc, hmem, hle_eval⟩
  | cons C rest ih =>
    rcases xBest_inv_clusterLoopBody f xc R κ₁ κ₂ updater totalClusters idx C
      hle_xc hmem hle_eval with ⟨h₁, h₂, h₃⟩
    exact ih (idx + 1) h₁ h₂ h₃

end BestHelpers

/-- **Best-point optimality (`clusterStepWithUpdater`)**: `xBest` minimizes `f` across `q₀.xc` and
every evaluated intermediate point in `evalPoints`. -/
theorem clusterStepWithUpdater_f_xBest_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    let res := clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater
    f res.xBest ≤ f q₀.xc ∧ (res.xBest = q₀.xc ∨ res.xBest ∈ res.evalPoints) ∧
      (∀ z ∈ res.evalPoints, f res.xBest ≤ f z) := by
  dsimp only; rw [clusterStepWithUpdater_def]; dsimp only
  exact xBest_inv_runClusterLoop f q₀.xc R κ₁ κ₂ updater
    (sortClusters P xPot q₀.xc).length 0 (sortClusters P xPot q₀.xc)
    le_rfl (Or.inl rfl) (fun _ hz ↦ absurd hz List.not_mem_nil)

/-- **Best-point optimality (`clusterTrustRegionStep`)**: `xBest` satisfies `f xBest ≤ f q₀.xc`,
belongs to `{q₀.xc} ∪ evalPoints`, and achieves `f xBest ≤ f z` for every `z ∈ evalPoints`. -/
theorem clusterTrustRegionStep_f_xBest_le {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) :
    let res := clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂
    f res.xBest ≤ f q₀.xc ∧ (res.xBest = q₀.xc ∨ res.xBest ∈ res.evalPoints) ∧
      (∀ z ∈ res.evalPoints, f res.xBest ≤ f z) :=
  clusterStepWithUpdater_f_xBest_le f P R xPot xRec q₀ κ₁ κ₂ _

/-- **Best-value descent safeguard (`clusterStepWithUpdater`)**: if some `z ∈ evalPoints` satisfies
`f z < f q₀.xc`, then `f xBest < f q₀.xc` and `f xNew ≤ f q₀.xc`. -/
theorem clusterStepWithUpdater_f_xNew_le_of_exists_lt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (hex : ∃ z ∈ (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints,
      f z < f q₀.xc) :
    let res := clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater
    f res.xBest < f q₀.xc ∧ f res.xNew ≤ f q₀.xc := by
  dsimp only; obtain ⟨z, hz, hfz⟩ := hex
  have hlt_best : f (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).xBest < f q₀.xc :=
    ((clusterStepWithUpdater_f_xBest_le f P R xPot xRec q₀ κ₁ κ₂ updater).2.2 z hz).trans_lt hfz
  refine ⟨hlt_best, ?_⟩
  rw [clusterStepWithUpdater_def] at hlt_best ⊢; dsimp only at hlt_best ⊢
  split_ifs with hsafeguard
  · exact hlt_best.le
  · exact not_lt.mp fun h ↦ hsafeguard ⟨hlt_best, h⟩

/-- **Best-value descent safeguard (`clusterTrustRegionStep`)**: if some `z ∈ evalPoints` satisfies
`f z < f q₀.xc`, then `f xBest < f q₀.xc` and `f xNew ≤ f q₀.xc`. -/
theorem clusterTrustRegionStep_f_xNew_le_of_exists_lt {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (hex : ∃ z ∈ (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints,
      f z < f q₀.xc) :
    let res := clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂
    f res.xBest < f q₀.xc ∧ f res.xNew ≤ f q₀.xc :=
  clusterStepWithUpdater_f_xNew_le_of_exists_lt f P R xPot xRec q₀ κ₁ κ₂ _ hex

/-! ### Parameter-Change Cost Bound and Cluster-Skip Savings -/

/-- Appending `z` to a nonempty trace `L` adds `changedCoordCount (L.getLast hL) z`. -/
theorem traceCoordChanges_append_singleton {n : ℕ} {L : List (EuclideanSpace ℝ (Fin n))}
    (hL : L ≠ []) (z : EuclideanSpace ℝ (Fin n)) :
    traceCoordChanges (L ++ [z]) = traceCoordChanges L + changedCoordCount (L.getLast hL) z := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have hne : b :: tail ≠ [] := List.cons_ne_nil b tail
      have hstep : traceCoordChanges (a :: ((b :: tail) ++ [z])) =
          changedCoordCount a b + traceCoordChanges ((b :: tail) ++ [z]) := by
        rw [List.cons_append]; rfl
      rw [List.cons_append, hstep, ih hne, List.getLast_cons hne, ← add_assoc]; rfl

section ParamCostHelpers

variable {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
  (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
  (totalClusters idx : ℕ)

private lemma getLast_cons_evalPoints_clusterLoopBody (C : Finset (Fin n)) {st : ClusterLoopState n}
    (hlast : (x₀ :: st.evalPoints).getLast (List.cons_ne_nil _ _) = st.xRec) :
    (x₀ :: (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).evalPoints).getLast
      (List.cons_ne_nil _ _) =
      (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).xRec := by
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h]; exact hlast
  · rw [h]; simp
  · rw [h]; simp

private lemma getLast_cons_evalPoints_runClusterLoop (cs : List (Finset (Fin n)))
    {st : ClusterLoopState n}
    (hlast : (x₀ :: st.evalPoints).getLast (List.cons_ne_nil _ _) = st.xRec) :
    (x₀ :: (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).evalPoints).getLast
      (List.cons_ne_nil _ _) =
      (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).xRec := by
  induction cs generalizing idx st with
  | nil => exact hlast
  | cons C rest ih =>
    exact ih (idx + 1)
      (getLast_cons_evalPoints_clusterLoopBody x₀ f R κ₁ κ₂ updater totalClusters idx C hlast)

private lemma traceCoordChanges_clusterLoopBody_le (C : Finset (Fin n)) {st : ClusterLoopState n}
    (hcur : st.xCur = st.xRec)
    (hlast : (x₀ :: st.evalPoints).getLast (List.cons_ne_nil _ _) = st.xRec) :
    traceCoordChanges
      (x₀ :: (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).evalPoints) ≤
      traceCoordChanges (x₀ :: st.evalPoints) + C.card := by
  have hstep : traceCoordChanges (x₀ :: (st.evalPoints ++ [clusterOverwrite C st.xCur st.xPot])) ≤
      traceCoordChanges (x₀ :: st.evalPoints) + C.card := by
    rw [← List.cons_append, traceCoordChanges_append_singleton (List.cons_ne_nil _ _), hlast, hcur]
    exact Nat.add_le_add_left (changedCoordCount_clusterOverwrite_le_card C st.xRec st.xPot) _
  rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h]; exact Nat.le_add_right _ _
  · rw [h]; exact hstep
  · rw [h]; exact hstep

private lemma traceCoordChanges_runClusterLoop_le (cs : List (Finset (Fin n)))
    {st : ClusterLoopState n} (hcur : st.xCur = st.xRec)
    (hlast : (x₀ :: st.evalPoints).getLast (List.cons_ne_nil _ _) = st.xRec) :
    traceCoordChanges
      (x₀ :: (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).evalPoints) ≤
      traceCoordChanges (x₀ :: st.evalPoints) + (cs.map Finset.card).sum := by
  induction cs generalizing idx st with
  | nil => simp
  | cons C rest ih =>
    rw [runClusterLoop_cons, List.map_cons, List.sum_cons]
    have h₁ := traceCoordChanges_clusterLoopBody_le x₀ f R κ₁ κ₂ updater totalClusters idx C
      hcur hlast
    have h₂ := ih (idx + 1)
      (clusterLoopBody_xCur_eq_xRec f R κ₁ κ₂ updater totalClusters idx C hcur)
      (getLast_cons_evalPoints_clusterLoopBody x₀ f R κ₁ κ₂ updater totalClusters idx C hlast)
    omega

end ParamCostHelpers

private lemma sum_card_sortClusters {n : ℕ} (P : ClusterPartition n)
    (xPot xc : EuclideanSpace ℝ (Fin n)) : ((sortClusters P xPot xc).map Finset.card).sum = n :=
  ((perm_sortClusters P xPot xc).map Finset.card).sum_eq.trans P.sum_card_clusters

/-- **Parameter-change cost bound (`clusterStepWithUpdater`)**: total coordinate changes from `xRec`
across `evalPoints` do not exceed `n`. -/
theorem clusterStepWithUpdater_traceCoordChanges_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot xRec : EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n) :
    traceCoordChanges
      (xRec :: (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints) ≤ n := by
  rw [clusterStepWithUpdater_def]; dsimp only
  simpa [sum_card_sortClusters] using traceCoordChanges_runClusterLoop_le xRec f R κ₁ κ₂ updater
    (sortClusters P xPot q₀.xc).length 0 (sortClusters P xPot q₀.xc)
    (st := initClusterLoopState q₀ xPot xRec) rfl rfl

/-- **Parameter-change cost bound (`clusterTrustRegionStep`)**: when `xRec = q₀.xc`, the cumulative
coordinate-change cost `traceCoordChanges (q₀.xc :: evalPoints)` is at most `n`. -/
theorem clusterTrustRegionStep_traceCoordChanges_le {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPot : EuclideanSpace ℝ (Fin n))
    {xRec : EuclideanSpace ℝ (Fin n)} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ) (hxRec : xRec = q₀.xc) :
    traceCoordChanges
      (q₀.xc :: (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints) ≤ n := by
  subst hxRec; exact clusterStepWithUpdater_traceCoordChanges_le f P R xPot q₀.xc q₀ κ₁ κ₂ _

private lemma runClusterLoop_take_drop {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (totalClusters idx : ℕ) (cs : List (Finset (Fin n))) {k : ℕ} (hk : k < cs.length)
    (st : ClusterLoopState n) :
    runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st =
      runClusterLoop f R κ₁ κ₂ updater totalClusters (idx + k + 1) (cs.drop (k + 1))
        (clusterLoopBody f R κ₁ κ₂ updater totalClusters (idx + k) cs[k]
          (runClusterLoop f R κ₁ κ₂ updater totalClusters idx (cs.take k) st)) := by
  have hsplit : cs = cs.take k ++ cs[k] :: cs.drop (k + 1) :=
    (List.take_append_drop k cs).symm.trans (by rw [List.drop_eq_getElem_cons hk])
  conv_lhs => rw [hsplit]
  rw [runClusterLoop_append, List.length_take_of_le hk.le, runClusterLoop_cons]

/-- **Strict parameter-change saving on a skipped cluster (`clusterStepWithUpdater`)**: if the
`k`-th sorted cluster `C` triggers the `< κ₁ * R` skip check,
`traceCoordChanges (xRec :: evalPoints) ≤ n - C.card < n`. -/
theorem clusterStepWithUpdater_traceCoordChanges_le_sub_of_skip {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : ClusterPartition n) (R : ℝ)
    (xPot xRec : EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    {k : ℕ} (hk : k < (sortClusters P xPot q₀.xc).length)
    (hskip : let sorted := sortClusters P xPot q₀.xc
      let stk := runClusterLoop f R κ₁ κ₂ updater sorted.length 0 (sorted.take k)
        (initClusterLoopState q₀ xPot xRec)
      0 < k ∧ ‖clusterOverwrite sorted[k] stk.xCur stk.xPot - stk.xRec‖ < κ₁ * R) :
    let C := (sortClusters P xPot q₀.xc)[k]
    traceCoordChanges
      (xRec :: (clusterStepWithUpdater f P R xPot xRec q₀ κ₁ κ₂ updater).evalPoints) ≤
        n - C.card ∧ n - C.card < n := by
  dsimp only
  have hC_pos : 0 < (sortClusters P xPot q₀.xc)[k].card :=
    (P.nonempty_mem _ (mem_sortClusters.mp (List.getElem_mem hk))).card_pos
  have hsum_split : (((sortClusters P xPot q₀.xc).take k).map Finset.card).sum +
      (sortClusters P xPot q₀.xc)[k].card +
      (((sortClusters P xPot q₀.xc).drop (k + 1)).map Finset.card).sum = n := by
    have hsplit : sortClusters P xPot q₀.xc = (sortClusters P xPot q₀.xc).take k ++
        (sortClusters P xPot q₀.xc)[k] :: (sortClusters P xPot q₀.xc).drop (k + 1) :=
      (List.take_append_drop k _).symm.trans (by rw [List.drop_eq_getElem_cons hk])
    have hsum := sum_card_sortClusters P xPot q₀.xc
    conv_lhs at hsum => rw [hsplit]
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum; omega
  have htrace_take := traceCoordChanges_runClusterLoop_le xRec f R κ₁ κ₂ updater
    (sortClusters P xPot q₀.xc).length 0 ((sortClusters P xPot q₀.xc).take k)
    (st := initClusterLoopState q₀ xPot xRec) rfl rfl
  rw [initClusterLoopState_evalPoints, traceCoordChanges_singleton, zero_add] at htrace_take
  have hcur_k := runClusterLoop_xCur_eq_xRec f R κ₁ κ₂ updater
    (sortClusters P xPot q₀.xc).length 0 ((sortClusters P xPot q₀.xc).take k)
    (st := initClusterLoopState q₀ xPot xRec) rfl
  have hlast_k := getLast_cons_evalPoints_runClusterLoop xRec f R κ₁ κ₂ updater
    (sortClusters P xPot q₀.xc).length 0 ((sortClusters P xPot q₀.xc).take k)
    (st := initClusterLoopState q₀ xPot xRec) rfl
  have htrace_drop := traceCoordChanges_runClusterLoop_le xRec f R κ₁ κ₂ updater
    (sortClusters P xPot q₀.xc).length (k + 1) ((sortClusters P xPot q₀.xc).drop (k + 1))
    (clusterLoopBody_xCur_eq_xRec f R κ₁ κ₂ updater (sortClusters P xPot q₀.xc).length k
      (sortClusters P xPot q₀.xc)[k] hcur_k)
    (getLast_cons_evalPoints_clusterLoopBody xRec f R κ₁ κ₂ updater
      (sortClusters P xPot q₀.xc).length k (sortClusters P xPot q₀.xc)[k] hlast_k)
  have hloop := runClusterLoop_take_drop f R κ₁ κ₂ updater (sortClusters P xPot q₀.xc).length 0
    (sortClusters P xPot q₀.xc) hk (initClusterLoopState q₀ xPot xRec)
  rw [Nat.zero_add] at hloop
  rw [clusterLoopBody_of_skip hskip] at htrace_drop hloop; dsimp only at htrace_drop
  rw [clusterStepWithUpdater_def]; dsimp only; rw [hloop]
  exact ⟨by omega, by omega⟩

/-- **Strict parameter-change saving on a skipped cluster (`clusterTrustRegionStep`)**: when
`xRec = q₀.xc` and the `k`-th sorted cluster `C` triggers the `< κ₁ * R` skip check,
`traceCoordChanges (q₀.xc :: evalPoints) ≤ n - C.card < n`. -/
theorem clusterTrustRegionStep_traceCoordChanges_le_sub_of_skip {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : ClusterPartition n) (R : ℝ)
    (xPot : EuclideanSpace ℝ (Fin n)) {xRec : EuclideanSpace ℝ (Fin n)}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (hxRec : xRec = q₀.xc) {k : ℕ} (hk : k < (sortClusters P xPot q₀.xc).length)
    (hskip : let sorted := sortClusters P xPot q₀.xc
      let stk := runClusterLoop f R κ₁ κ₂ (fun xCand q ↦ frobUpdateQuadPoly f X xCand q)
        sorted.length 0 (sorted.take k) (initClusterLoopState q₀ xPot xRec)
      0 < k ∧ ‖clusterOverwrite sorted[k] stk.xCur stk.xPot - stk.xRec‖ < κ₁ * R) :
    let C := (sortClusters P xPot q₀.xc)[k]
    traceCoordChanges (q₀.xc :: (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints) ≤
      n - C.card ∧ n - C.card < n := by
  subst hxRec
  exact clusterStepWithUpdater_traceCoordChanges_le_sub_of_skip f P R xPot q₀.xc q₀ κ₁ κ₂ _ hk hskip

private lemma exists_skip_idx_of_length_evalPoints_lt {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R κ₁ κ₂ : ℝ)
    (updater : EuclideanSpace ℝ (Fin n) → CenteredQuadPoly n → CenteredQuadPoly n)
    (totalClusters idx : ℕ) (cs : List (Finset (Fin n))) (st : ClusterLoopState n)
    (hlt : (runClusterLoop f R κ₁ κ₂ updater totalClusters idx cs st).evalPoints.length <
      st.evalPoints.length + cs.length) :
    ∃ k : ℕ, ∃ hk : k < cs.length,
      let stk := runClusterLoop f R κ₁ κ₂ updater totalClusters idx (cs.take k) st
      0 < idx + k ∧ ‖clusterOverwrite cs[k] stk.xCur stk.xPot - stk.xRec‖ < κ₁ * R := by
  induction cs generalizing idx st with
  | nil => simp at hlt
  | cons C rest ih =>
    rw [runClusterLoop_cons, List.length_cons] at hlt
    by_cases hskip : 0 < idx ∧ ‖clusterOverwrite C st.xCur st.xPot - st.xRec‖ < κ₁ * R
    · exact ⟨0, Nat.zero_lt_succ rest.length, by simpa using hskip⟩
    · have hst₁_len : (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st).evalPoints.length =
          st.evalPoints.length + 1 := by
        rcases clusterLoopBody_cases f R κ₁ κ₂ updater totalClusters idx C st with
          ⟨h0, hn, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact absurd ⟨h0, hn⟩ hskip
        · rw [h]; simp
        · rw [h]; simp
      obtain ⟨k, hk, hk_skip⟩ := ih (idx + 1)
        (clusterLoopBody f R κ₁ κ₂ updater totalClusters idx C st) (by omega)
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      simp only [List.take_succ_cons, runClusterLoop_cons, List.getElem_cons_succ]
      rwa [show idx + (k + 1) = (idx + 1) + k by omega]

/-- **Observable skip criterion**: whenever `evalPoints.length < P.clusters.length` from
`xRec = q₀.xc`, some cluster `C ∈ sortClusters P xPot q₀.xc` was skipped and
`traceCoordChanges (q₀.xc :: evalPoints) ≤ n - C.card < n`. -/
theorem clusterTrustRegionStep_exists_skip_of_length_lt {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : ClusterPartition n) (R : ℝ)
    (xPot : EuclideanSpace ℝ (Fin n)) {xRec : EuclideanSpace ℝ (Fin n)}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n) (κ₁ κ₂ : ℝ)
    (hxRec : xRec = q₀.xc)
    (hlt : (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints.length <
      P.clusters.length) :
    ∃ C ∈ sortClusters P xPot q₀.xc,
      traceCoordChanges (q₀.xc :: (clusterTrustRegionStep f P R xPot xRec X q₀ κ₁ κ₂).evalPoints) ≤
        n - C.card ∧ n - C.card < n := by
  rw [clusterTrustRegionStep_def, clusterStepWithUpdater_def] at hlt; dsimp only at hlt
  rw [← length_sortClusters P xPot q₀.xc] at hlt
  obtain ⟨k, hk, hskip⟩ := exists_skip_idx_of_length_evalPoints_lt f R κ₁ κ₂
    (fun xCand q ↦ frobUpdateQuadPoly f X xCand q) (sortClusters P xPot q₀.xc).length 0
    (sortClusters P xPot q₀.xc) (initClusterLoopState q₀ xPot xRec) (by
      rw [initClusterLoopState_evalPoints, List.length_nil, zero_add]; exact hlt)
  rw [zero_add] at hskip
  exact ⟨(sortClusters P xPot q₀.xc)[k], List.getElem_mem hk,
    clusterTrustRegionStep_traceCoordChanges_le_sub_of_skip f P R xPot X q₀ κ₁ κ₂ hxRec hk hskip⟩

/-! ### Non-Degenerate Two-Dimensional Benchmark Witnesses -/

private lemma norm_clusterProj_singleton_two (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖clusterProj {i} v‖ = |v.ofLp i| := by
  have hsq := norm_clusterProj_sq ({i} : Finset (Fin 2)) v
  rw [Finset.sum_singleton, ← sq_abs (v.ofLp i)] at hsq
  nlinarith [norm_nonneg (clusterProj ({i} : Finset (Fin 2)) v), abs_nonneg (v.ofLp i)]

private lemma sortClusters_coordClusterPartition_two {xPot xc : EuclideanSpace ℝ (Fin 2)}
    (hdom : |(xPot - xc).ofLp 1| < |(xPot - xc).ofLp 0|) :
    sortClusters (coordClusterPartition 2) xPot xc = [{0}, {1}] := by
  have hclusters : (coordClusterPartition 2).clusters = [{0}, {1}] := by
    rw [coordClusterPartition_clusters]; rfl
  have hp : (sortClusters (coordClusterPartition 2) xPot xc).Perm [{0}, {1}] := by
    simpa only [hclusters] using perm_sortClusters (coordClusterPartition 2) xPot xc
  have hpw := pairwise_ge_sortClusters (coordClusterPartition 2) xPot xc
  have hnd := nodup_sortClusters (coordClusterPartition 2) xPot xc
  have hlen : (sortClusters (coordClusterPartition 2) xPot xc).length = 2 := by simp [hp.length_eq]
  have hlt_norm : ‖clusterProj ({1} : Finset (Fin 2)) (xPot - xc)‖ <
      ‖clusterProj ({0} : Finset (Fin 2)) (xPot - xc)‖ := by
    rwa [norm_clusterProj_singleton_two 1, norm_clusterProj_singleton_two 0]
  rcases heq : sortClusters (coordClusterPartition 2) xPot xc with _ | ⟨A, _ | ⟨B, _ | _⟩⟩
  · simp [heq] at hlen
  · simp [heq] at hlen
  · rw [heq] at hp hpw hnd
    have hAB : A ≠ B := by simpa using (List.nodup_cons.mp hnd).1
    have hA : A = {0} ∨ A = {1} := by simpa using hp.subset (by simp)
    have hB : B = {0} ∨ B = {1} := by simpa using hp.subset (by simp)
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · rfl
    · exact absurd ((List.pairwise_cons.mp hpw).1 {0} (List.mem_singleton_self _))
        (not_le.mpr hlt_norm)
    · exact absurd rfl hAB
  · simp [heq] at hlen

private def linearModelTwo (g₀ g₁ : ℝ) : CenteredQuadPoly 2 :=
  { xc := 0, c := 0, g := WithLp.toLp 2 ![g₀, g₁], H := 0, hSymm := Matrix.isSymm_zero }

private lemma linearModelTwo_eval (g₀ g₁ a b : ℝ) :
    (linearModelTwo g₀ g₁).eval (WithLp.toLp 2 ![a, b]) = g₀ * a + g₁ * b := by
  have hsub := (linearModelTwo g₀ g₁).eval_sub_xc (WithLp.toLp 2 ![a, b])
  change (linearModelTwo g₀ g₁).eval (WithLp.toLp 2 ![a, b]) - 0 =
    ⟪WithLp.toLp 2 ![g₀, g₁], WithLp.toLp 2 ![a, b] - 0⟫_ℝ +
      (1 / 2 : ℝ) * ⟪WithLp.toLp 2 ![a, b] - 0, hessCLM 0 (WithLp.toLp 2 ![a, b] - 0)⟫_ℝ at hsub
  rw [sub_zero, sub_zero, hessCLM_zero, zero_apply, inner_zero_right, PiLp.inner_apply,
    Fin.sum_univ_two] at hsub
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
  linarith

private lemma mem_closedBall_origin_two {a b R : ℝ} (hab : a ^ 2 + b ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 R := by
  rw [mem_closedBall_iff_norm, sub_zero]
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_sq_eq_sum_ofLp, Fin.sum_univ_two]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hab
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))]

private lemma step0_skip_update_two {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 2)) (q₀ : CenteredQuadPoly 2)
    (xPot x₁ : EuclideanSpace ℝ (Fin 2)) (κ₁ : ℝ)
    (hcand0 : clusterOverwrite ({0} : Finset (Fin 2)) q₀.xc xPot = x₁)
    (hfx₁ : f x₁ < f q₀.xc) (hr0 : agreementRatio f q₀ x₁ = 1) :
    clusterLoopBody f 1 κ₁ (1 / 10) (fun xCand q ↦ frobUpdateQuadPoly f X xCand q)
      2 0 {0} (initClusterLoopState q₀ xPot q₀.xc) =
      { q := q₀, xPot := xPot, xCur := x₁, xRec := x₁, xBest := x₁
        completedCoords := {0}, evalPoints := [x₁] } := by
  rw [clusterLoopBody_of_eval_skip_update (by simp) (Or.inl (by
    rw [initClusterLoopState_q, initClusterLoopState_xCur, initClusterLoopState_xPot, hcand0, hr0]
    constructor <;> norm_num))]
  simp only [initClusterLoopState_q, initClusterLoopState_xPot, initClusterLoopState_xCur,
    initClusterLoopState_xBest, initClusterLoopState_completedCoords,
    initClusterLoopState_evalPoints, hcand0, Finset.empty_union, List.nil_append,
    ite_eq_left_iff.mpr fun h ↦ absurd hfx₁ h]

/-- **Two-dimensional cluster-skipping and parameter-change speedup witness**: on
`EuclideanSpace ℝ (Fin 2)` with `coordClusterPartition 2`, `clusterTrustRegionStep` evaluates `{0}`,
skips `{1}` under `< κ₁ * R`, incurs `1 < 2` change, and achieves `speedupFactor 2 1 > 1`. -/
theorem clusterTrustRegionStep_skip_speedup_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x.ofLp 0
    let q₀ : CenteredQuadPoly 2 :=
      { xc := 0, c := 0, g := WithLp.toLp 2 ![-1, 0], H := 0, hSymm := Matrix.isSymm_zero }
    let xPot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 1 / 100]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let res := clusterTrustRegionStep f (coordClusterPartition 2) 1 xPot 0 (fun _ : Fin 1 ↦ 0)
      q₀ (1 / 10) (1 / 10)
    xPot ∈ Metric.closedBall q₀.xc 1 ∧ res.evalPoints = [x₁] ∧ res.xNew = x₁ ∧
      res.xNew ∈ Metric.closedBall q₀.xc 1 ∧ traceCoordChanges (q₀.xc :: res.evalPoints) = 1 ∧
      1 < speedupFactor 2 (traceCoordChanges (q₀.xc :: res.evalPoints)) := by
  intro f q₀ xPot x₁ res
  have hxPot_ball : xPot ∈ Metric.closedBall q₀.xc 1 :=
    mem_closedBall_origin_two (by norm_num) zero_le_one
  have hsort := sortClusters_coordClusterPartition_two (xPot := xPot) (xc := q₀.xc)
    (by simp [xPot, q₀]; norm_num)
  have hcand0 : clusterOverwrite ({0} : Finset (Fin 2)) q₀.xc xPot = x₁ := by
    ext i; fin_cases i <;> simp [x₁, xPot, q₀]
  have hr0 : agreementRatio f q₀ x₁ = 1 := by
    rw [agreementRatio_eq_div_c]
    have hq : q₀.eval x₁ = (-1) * (4 / 5) + 0 * 0 := linearModelTwo_eval (-1) 0 (4 / 5) 0
    rw [hq]; dsimp only [f, q₀, x₁]; norm_num
  have hcand1_norm : ‖clusterOverwrite ({1} : Finset (Fin 2)) x₁ xPot - x₁‖ < (1 / 10 : ℝ) * 1 := by
    rw [norm_clusterOverwrite_sub, norm_clusterProj_singleton_two]; simp [xPot, x₁]; norm_num
  have hstep1 := clusterLoopBody_of_skip (f := f) (κ₂ := 1 / 10)
    (updater := fun xCand q ↦ frobUpdateQuadPoly f (fun _ : Fin 1 ↦ 0) xCand q) (totalClusters := 2)
    (st := { q := q₀, xPot := xPot, xCur := x₁, xRec := x₁, xBest := x₁,
             completedCoords := {0}, evalPoints := [x₁] }) ⟨Nat.zero_lt_one, hcand1_norm⟩
  have hres_eq :
      res = { xNew := x₁, qFinal := q₀, xBest := x₁, xRecFinal := x₁, evalPoints := [x₁] } := by
    dsimp only [res]; rw [clusterTrustRegionStep_def, clusterStepWithUpdater_def]
    simp only [hsort, List.length_cons, List.length_nil, runClusterLoop_cons, runClusterLoop_nil]
    rw [step0_skip_update_two f _ q₀ xPot x₁ (1 / 10) hcand0 (by simp [f, x₁, q₀]) hr0, hstep1]
    simp only [clusterOverwrite_overwrite_left, clusterOverwrite_self]
    exact congr_arg (fun z ↦ ClusterStepResult.mk z q₀ x₁ x₁ [x₁])
      (ite_eq_right_iff.mpr fun h ↦ absurd h fun ⟨h₁, h₂⟩ ↦ lt_asymm h₁ h₂)
  have htrace : traceCoordChanges [q₀.xc, x₁] = 1 := by
    rw [traceCoordChanges_pair, changedCoordCount_def]
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ q₀.xc.ofLp i ≠ x₁.ofLp i) = {0} := by
      ext i; fin_cases i <;> simp [q₀, x₁] <;> norm_num
    rw [hfilt, Finset.card_singleton]
  refine ⟨hxPot_ball, by rw [hres_eq], by rw [hres_eq], ?_, by rw [hres_eq]; exact htrace, ?_⟩
  · exact clusterTrustRegionStep_xNew_mem_closedBall f (coordClusterPartition 2) 1 _ q₀
      (1 / 10) (1 / 10) rfl hxPot_ball
  · rw [hres_eq, htrace, one_lt_speedupFactor_iff Nat.zero_lt_one]; omega

/-- **Two-dimensional best-point safeguard witness**: when `{0}` lowers `f` below `f q₀.xc` while
`{1}` overshoots above `f q₀.xc`, `clusterTrustRegionStep` returns `xNew = xBest ≠ xRecFinal`. -/
theorem clusterTrustRegionStep_safeguard_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x.ofLp 0 + 3 * x.ofLp 1
    let q₀ : CenteredQuadPoly 2 :=
      { xc := 0, c := 0, g := WithLp.toLp 2 ![-1, 3], H := 0, hSymm := Matrix.isSymm_zero }
    let xPot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 3 / 5]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let res := clusterTrustRegionStep f (coordClusterPartition 2) 1 xPot 0 (fun _ : Fin 1 ↦ 0)
      q₀ (1 / 100) (1 / 10)
    xPot ∈ Metric.closedBall q₀.xc 1 ∧ res.evalPoints = [x₁, xPot] ∧
      res.xRecFinal = xPot ∧ res.xBest = x₁ ∧ res.xNew = x₁ ∧
      res.xNew ≠ res.xRecFinal ∧ f res.xNew < f q₀.xc := by
  intro f q₀ xPot x₁ res
  have hxPot_ball : xPot ∈ Metric.closedBall q₀.xc 1 :=
    mem_closedBall_origin_two (by norm_num) zero_le_one
  have hsort := sortClusters_coordClusterPartition_two (xPot := xPot) (xc := q₀.xc)
    (by simp [xPot, q₀]; norm_num)
  have hcand0 : clusterOverwrite ({0} : Finset (Fin 2)) q₀.xc xPot = x₁ := by
    ext i; fin_cases i <;> simp [x₁, xPot, q₀]
  have hcand1 : clusterOverwrite ({1} : Finset (Fin 2)) x₁ xPot = xPot := by
    ext i; fin_cases i <;> simp [x₁, xPot]
  have hr0 : agreementRatio f q₀ x₁ = 1 := by
    rw [agreementRatio_eq_div_c]
    have hq : q₀.eval x₁ = (-1) * (4 / 5) + 3 * 0 := linearModelTwo_eval (-1) 3 (4 / 5) 0
    rw [hq]; simp [f, q₀, x₁]
  have hnoskip1 : ¬(0 < (1 : ℕ) ∧ ‖xPot - x₁‖ < (1 / 100 : ℝ) * 1) := by
    rintro ⟨_, hlt⟩
    have hproj : clusterProj ({1} : Finset (Fin 2)) (xPot - x₁) = xPot - x₁ := by
      ext i; fin_cases i <;> simp [xPot, x₁]
    rw [← hproj, norm_clusterProj_singleton_two] at hlt; simp [xPot, x₁] at hlt; norm_num at hlt
  have hstep1 := clusterLoopBody_of_eval_skip_update (f := f) (R := 1) (κ₁ := 1 / 100)
    (κ₂ := 1 / 10) (updater := fun xCand q ↦ frobUpdateQuadPoly f (fun _ : Fin 1 ↦ 0) xCand q)
    (totalClusters := 2) (idx := 1) (C := {1})
    (st := { q := q₀, xPot := xPot, xCur := x₁, xRec := x₁, xBest := x₁,
             completedCoords := {0}, evalPoints := [x₁] })
    (by simpa only [hcand1] using hnoskip1) (Or.inr le_rfl)
  have hres_eq : res =
      { xNew := x₁, qFinal := q₀, xBest := x₁, xRecFinal := xPot, evalPoints := [x₁, xPot] } := by
    dsimp only [res]; rw [clusterTrustRegionStep_def, clusterStepWithUpdater_def]
    simp only [hsort, List.length_cons, List.length_nil, runClusterLoop_cons, runClusterLoop_nil]
    rw [step0_skip_update_two f _ q₀ xPot x₁ (1 / 100) hcand0 (by simp [f, x₁, q₀]) hr0, hstep1]
    simp only [hcand1, List.singleton_append]
    have hnotlt : ¬(f xPot < f x₁) := by simp [f, xPot, x₁]; norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt]
    have hsafe : f x₁ < f q₀.xc ∧ f q₀.xc < f xPot := by simp [f, x₁, q₀, xPot]; norm_num
    exact congr_arg (fun z ↦ ClusterStepResult.mk z q₀ x₁ xPot [x₁, xPot])
      (ite_eq_left_iff.mpr fun h ↦ absurd hsafe h)
  have hne : x₁ ≠ xPot := fun heq ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
    simp [x₁, xPot] at h1; norm_num at h1
  exact ⟨hxPot_ball, by rw [hres_eq], by rw [hres_eq], by rw [hres_eq], by rw [hres_eq],
    by rw [hres_eq]; exact hne, by rw [hres_eq]; simp [f, x₁, q₀]⟩

/-- **Two-dimensional intermediate Frobenius model-refinement witness**: when `r = 2` on `{0}` falls
outside `[1 - κ₂, 1 + κ₂]`, `clusterTrustRegionStep` invokes `frobUpdateQuadPoly` and
`subspaceTRMinimizer`, returning `qFinal ≠ q₀` interpolating `f` at both `X 0` and `x₁`. -/
theorem clusterTrustRegionStep_model_refinement_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -2 * x.ofLp 0 - x.ofLp 1
    let q₀ : CenteredQuadPoly 2 :=
      { xc := 0, c := 0, g := WithLp.toLp 2 ![-1, 0], H := 0, hSymm := Matrix.isSymm_zero }
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let xPot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 3 / 5]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]
    let res := clusterTrustRegionStep f (coordClusterPartition 2) 1 xPot 0 X q₀ (1 / 100) (1 / 10)
    xPot ∈ Metric.closedBall q₀.xc 1 ∧ res.qFinal ≠ q₀ ∧
      res.qFinal.eval (X 0) = f (X 0) ∧ res.qFinal.eval x₁ = f x₁ ∧
      res.xNew ∈ Metric.closedBall q₀.xc 1 := by
  intro f q₀ X xPot x₁ res
  have hxPot_ball : xPot ∈ Metric.closedBall q₀.xc 1 :=
    mem_closedBall_origin_two (by norm_num) zero_le_one
  have hsort := sortClusters_coordClusterPartition_two (xPot := xPot) (xc := q₀.xc)
    (by simp [xPot, q₀]; norm_num)
  have hcand0 : clusterOverwrite ({0} : Finset (Fin 2)) 0 xPot = x₁ := by
    ext i; fin_cases i <;> simp [x₁, xPot]
  have hq₀_x₁ : q₀.eval x₁ = -4 / 5 := by
    have hq : q₀.eval x₁ = (-1) * (4 / 5) + 0 * 0 := linearModelTwo_eval (-1) 0 (4 / 5) 0; linarith
  have hr0 : agreementRatio f q₀ x₁ = 2 := by
    rw [agreementRatio_eq_div_c, hq₀_x₁]; simp [f, q₀, x₁]; norm_num
  have hqFinal_eq : res.qFinal = frobUpdateQuadPoly f X x₁ q₀ := by
    dsimp only [res]; rw [clusterTrustRegionStep_def, clusterStepWithUpdater_def]
    simp only [hsort, List.length_cons, List.length_nil, runClusterLoop_cons, runClusterLoop_nil]
    have hstep0 : clusterLoopBody f 1 (1 / 100) (1 / 10)
        (fun xCand q ↦ frobUpdateQuadPoly f X xCand q) 2 0 {0} (initClusterLoopState q₀ xPot 0) =
        { q := frobUpdateQuadPoly f X x₁ q₀
          xPot := subspaceTRMinimizer (frobUpdateQuadPoly f X x₁ q₀) x₁ 1 {0}
          xCur := x₁, xRec := x₁, xBest := x₁
          completedCoords := {0}, evalPoints := [x₁] } := by
      rw [clusterLoopBody_of_eval_update (by simp) (by
        simp only [initClusterLoopState_q, initClusterLoopState_xCur, initClusterLoopState_xPot,
          hcand0, hr0]; norm_num)]
      simp only [initClusterLoopState_q, initClusterLoopState_xPot, initClusterLoopState_xCur,
        initClusterLoopState_xBest, initClusterLoopState_completedCoords,
        initClusterLoopState_evalPoints, hcand0, Finset.empty_union, List.nil_append]
      have hfx₁ : f x₁ < f q₀.xc := by simp [f, x₁, q₀]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hfx₁ h]
    rw [hstep0]
    rcases clusterLoopBody_cases f 1 (1 / 100) (1 / 10)
      (fun xCand q ↦ frobUpdateQuadPoly f X xCand q) 2 1 {1} _ with
      ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h₂, _⟩
    · rw [h]
    · rw [h]
    · exact absurd (Or.inr le_rfl) h₂
  have hx₁_ne : x₁ ≠ q₀.xc := fun heq ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq; simp [x₁, q₀] at h0
  have hOld : ∀ k : Fin 1, q₀.eval (X k) = f (X k) := fun k ↦ by
    fin_cases k; change q₀.eval q₀.xc = f 0; rw [q₀.eval_xc]; simp [q₀, f]
  have hfeas := exists_feasible_of_forall_eq_xc (X := X) (fun _ ↦ rfl) hx₁_ne (f x₁ - q₀.eval x₁)
  have hspec := frobUpdateQuadPoly_spec hOld hfeas
  have hqFinal_x₁ : res.qFinal.eval x₁ = f x₁ := by rw [hqFinal_eq]; exact hspec.2.1
  have hqFinal_ne : res.qFinal ≠ q₀ := fun heq ↦ by
    rw [heq, hq₀_x₁] at hqFinal_x₁; simp [f, x₁] at hqFinal_x₁; norm_num at hqFinal_x₁
  refine ⟨hxPot_ball, hqFinal_ne, by rw [hqFinal_eq]; exact hspec.1 0, hqFinal_x₁, ?_⟩
  exact clusterTrustRegionStep_xNew_mem_closedBall f (coordClusterPartition 2) 1 X q₀
    (1 / 100) (1 / 10) rfl hxPot_ball

end Papers.arxiv_2606_20498
