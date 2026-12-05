module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19089.Problem
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.MFCQ

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# GOPP DC Convexifications, Nonlinear-Program Embedding, and Slater/MFCQ KKT Theory

Formalizes Section 4 (`sec:RDDP_GOPP`) of `arXiv:2605.19089v2` (`2026-10-30`) under standard
Lean axioms: DC convexifications (Eqs. 19–20), canonical `Optimization.NonlinearProgram`
embedding, fixed-point KKT/LICQ/MFCQ agreement, and refined Slater/MFCQ/LICQ KKT theory.

## Main declarations (in `Papers.arxiv_2605_19089`)

- `OppProgram.withExtraStateCon`, `OppProgram.isCOPP_withExtraStateCon`, `GoppProgram.convexifyAt`,
  `GoppProgram.conservativeConvexifyAt`, `GoppProgram.isCOPP_convexifyAt`
- `GoppEqIdx`, `GoppIneqIdx`, `GoppProgram.toNonlinearProgram`,
  `GoppProgram.convexifiedNonlinearProgram`, `GoppProgram.IsRefIndepAffineIneq`
- `GoppProgram.HasRefinedConvexifiedSlaterAt`, `GoppProgram.HasConvexifiedSlaterAt`,
  `GoppProgram.hasConvexifiedSlaterAt_of_hasMFCQ`,
  `GoppProgram.exists_isKKTPoint_of_isLocalMinOn_convexified_refinedSlater`,
  `GoppProgram.exists_isKKTPoint_of_isLocalMinOn_convexified_slater`,
  `GoppProgram.isGlobalOptimalTrajectory_of_isKKTPoint_of_f₂_zero`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Sec. 4.1: `\label{eq:op_discretize_convexity}`
  (`document.tex:595-603`) and `\label{eq:op_discretize_convexity_conservative}`
  (`document.tex:608-614`)
- Sec. 4.2: `\label{def:slater}` (`document.tex:659-661`, refined
  Slater condition) and KKT / MFCQ / LICQ / convex KKT sufficiency bridges

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset
open scoped Topology BigOperators

namespace Papers.arxiv_2605_19089

/-! ### 1. Extra State Constraints & GOPP Convexifications (Eqs. 19–20) -/

namespace OppProgram

section ExtraStateCon
variable {d N : ℕ} {ιf ιr : Fin N → Type*} {ιh : Fin N → Type*}
  (P : OppProgram d N ιf ιh) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr k → ℝ)

/-- Augment an `OppProgram` with additional stage state inequality constraints `r_k(x_k) ≤ 0`
(used for conservative reachable-set approximations in Eq. 20). -/
def withExtraStateCon : OppProgram d N (fun k ↦ ιf k ⊕ ιr k) ιh where
  dynMat := P.dynMat
  dynVec := P.dynVec
  stageCost := P.stageCost
  termCost := P.termCost
  stateCon k x := Sum.elim (P.stateCon k x) (rCon k x)
  mixCon := P.mixCon
  initSet := P.initSet
  termSet := P.termSet

@[simp] theorem withExtraStateCon_dynMat : (P.withExtraStateCon rCon).dynMat = P.dynMat := by rfl
@[simp] theorem withExtraStateCon_dynVec : (P.withExtraStateCon rCon).dynVec = P.dynVec := by rfl
@[simp] theorem withExtraStateCon_stageCost :
    (P.withExtraStateCon rCon).stageCost = P.stageCost := by rfl
@[simp] theorem withExtraStateCon_termCost :
    (P.withExtraStateCon rCon).termCost = P.termCost := by rfl
@[simp] theorem withExtraStateCon_stateCon_inl (k : Fin N) (x : EuclideanSpace ℝ (Fin d))
    (i : ιf k) : (P.withExtraStateCon rCon).stateCon k x (Sum.inl i) = P.stateCon k x i := by rfl
@[simp] theorem withExtraStateCon_stateCon_inr (k : Fin N) (x : EuclideanSpace ℝ (Fin d))
    (i : ιr k) : (P.withExtraStateCon rCon).stateCon k x (Sum.inr i) = rCon k x i := by rfl
@[simp] theorem withExtraStateCon_mixCon : (P.withExtraStateCon rCon).mixCon = P.mixCon := by rfl
@[simp] theorem withExtraStateCon_initSet :
    (P.withExtraStateCon rCon).initSet = P.initSet := by rfl
@[simp] theorem withExtraStateCon_termSet :
    (P.withExtraStateCon rCon).termSet = P.termSet := by rfl

@[simp] theorem withExtraStateCon_totalCost
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    (P.withExtraStateCon rCon).totalCost x u = P.totalCost x u := by simp [totalCost_def]

@[simp] theorem withExtraStateCon_tailCost (k : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    (P.withExtraStateCon rCon).tailCost k x u = P.tailCost k x u := by simp [tailCost_def]

/-- Trajectory feasibility for `P.withExtraStateCon rCon` is equivalent to feasibility for `P`
together with `r_k(x_k) ≤ 0` for all `k` and `i`. -/
theorem isFeasibleTrajectory_withExtraStateCon_iff
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    (P.withExtraStateCon rCon).IsFeasibleTrajectory x u ↔
      P.IsFeasibleTrajectory x u ∧ ∀ (k : Fin N) (i : ιr k), rCon k (x k.castSucc) i ≤ 0 := by
  simp only [isFeasibleTrajectory_iff, Sum.forall, forall_and, withExtraStateCon_dynMat,
    withExtraStateCon_dynVec, withExtraStateCon_stateCon_inl, withExtraStateCon_stateCon_inr,
    withExtraStateCon_mixCon, withExtraStateCon_initSet, withExtraStateCon_termSet]
  tauto

/-- Tail feasibility for `P.withExtraStateCon rCon` from stage `k`. -/
theorem isTailFeasibleFrom_withExtraStateCon_iff (k : ℕ)
    (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    (P.withExtraStateCon rCon).IsTailFeasibleFrom k x u ↔
      P.IsTailFeasibleFrom k x u ∧
        ∀ j : Fin N, k ≤ (j : ℕ) → ∀ i : ιr j, rCon j (x j.castSucc) i ≤ 0 := by
  simp only [isTailFeasibleFrom_iff, Sum.forall, withExtraStateCon_dynMat,
    withExtraStateCon_dynVec, withExtraStateCon_stateCon_inl, withExtraStateCon_stateCon_inr,
    withExtraStateCon_mixCon, withExtraStateCon_termSet]
  exact ⟨fun ⟨hd, hs, hm, ht⟩ ↦ ⟨⟨hd, fun j hj ↦ (hs j hj).1, hm, ht⟩, fun j hj ↦ (hs j hj).2⟩,
    fun ⟨⟨hd, hs, hm, ht⟩, hr⟩ ↦ ⟨hd, fun j hj ↦ ⟨hs j hj, hr j hj⟩, hm, ht⟩⟩

/-- Adding extra state constraints shrinks backward reachable sets
(`\mathcal{B}_{ck} ⊆ \mathcal{B}_{ek}`). -/
theorem backwardReachableSet_subset (k : Fin (N + 1)) :
    (P.withExtraStateCon rCon).backwardReachableSet k ⊆ P.backwardReachableSet k := by
  rintro z hz
  obtain ⟨x, u, rfl, htail⟩ := (mem_backwardReachableSet_iff _).1 hz
  exact (mem_backwardReachableSet_iff _).2
    ⟨x, u, rfl, ((P.isTailFeasibleFrom_withExtraStateCon_iff rCon (k : ℕ) x u).1 htail).1⟩

/-- `IsCOPP` is preserved when augmenting `P` with convex, locally Lipschitz extra state
constraints `rCon` such that `P.withExtraStateCon rCon` remains feasible. -/
theorem isCOPP_withExtraStateCon {P : OppProgram d N ιf ιh}
    {rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr k → ℝ}
    (hP : IsCOPP P)
    (hr_conv : ∀ (k : Fin N) (i : ιr k), ConvexOn ℝ Set.univ (fun z ↦ rCon k z i))
    (hr_lip : ∀ (k : Fin N) (i : ιr k) (x : EuclideanSpace ℝ (Fin d)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rCon k z i) x)
    (hfeas : ∃ x u, (P.withExtraStateCon rCon).IsFeasibleTrajectory x u) :
    IsCOPP (P.withExtraStateCon rCon) where
  stageCost_locLip := hP.stageCost_locLip
  termCost_locLip := hP.termCost_locLip
  stateCon_locLip k idx x := idx.recOn (fun i ↦ hP.stateCon_locLip k i x) (fun i ↦ hr_lip k i x)
  mixCon_locLip := hP.mixCon_locLip
  initSet_compact := hP.initSet_compact
  termSet_compact := hP.termSet_compact
  stageSet_compact k := by
    rw [show { p : EuclideanSpace ℝ (Fin d) × ℝ |
        (∀ idx : ιf k ⊕ ιr k, (P.withExtraStateCon rCon).stateCon k p.1 idx ≤ 0) ∧
          (∀ j : ιh k, (P.withExtraStateCon rCon).mixCon k p.1 p.2 j ≤ 0) } =
        { p : EuclideanSpace ℝ (Fin d) × ℝ |
          (∀ i : ιf k, P.stateCon k p.1 i ≤ 0) ∧ (∀ j : ιh k, P.mixCon k p.1 p.2 j ≤ 0) } ∩
        ⋂ i : ιr k, { p : EuclideanSpace ℝ (Fin d) × ℝ | rCon k p.1 i ≤ 0 } by
      ext p; simp only [Sum.forall, withExtraStateCon_stateCon_inl, withExtraStateCon_stateCon_inr,
        withExtraStateCon_mixCon, mem_ofPred_eq, mem_inter_iff, mem_iInter]; tauto]
    exact (hP.stageSet_compact k).inter_right (isClosed_iInter fun i ↦ isClosed_le
      ((continuous_iff_continuousAt.2 fun x ↦ (hr_lip k i x).continuousAt).comp continuous_fst)
      continuous_const)
  stageCost_convex := hP.stageCost_convex
  termCost_convex := hP.termCost_convex
  stateCon_convex k idx := idx.recOn (fun i ↦ hP.stateCon_convex k i) (fun i ↦ hr_conv k i)
  mixCon_convex := hP.mixCon_convex
  initSet_convex := hP.initSet_convex
  termSet_convex := hP.termSet_convex
  feasible := hfeas

end ExtraStateCon

end OppProgram

namespace DcFun

section Continuity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `DcFun Set.univ` has globally continuous `val`. -/
theorem continuous_val_univ (d : DcFun (Set.univ : Set E)) : Continuous d.val :=
  continuous_iff_continuousAt.2 fun x ↦ (d.hasFDerivAt_val (mem_univ x)).continuousAt

/-- Every `DcFun Set.univ` has globally continuous `convexify xRef`. -/
theorem continuous_convexify_univ (d : DcFun (Set.univ : Set E)) (xRef : E) :
    Continuous (d.convexify xRef) :=
  continuous_iff_continuousAt.2 fun x ↦ (d.hasFDerivAt_convexify xRef (mem_univ x)).continuousAt

/-- Joint continuity of `(x, xRef) ↦ d.convexify xRef x` on `E × E` for a `C^1` DC function
`d : DcFun Set.univ`. -/
theorem continuous_convexify_prod (d : DcFun (Set.univ : Set E)) :
    Continuous (fun p : E × E ↦ d.convexify p.2 p.1) := by
  have hf₁ : Continuous d.f₁ :=
    continuous_iff_continuousAt.2 fun x ↦ (d.f₁_diff x (mem_univ x)).continuousAt
  have hf₂ : Continuous d.f₂ :=
    continuous_iff_continuousAt.2 fun x ↦ (d.f₂_diff x (mem_univ x)).continuousAt
  have hdf₂ : Continuous (fderiv ℝ d.f₂) :=
    continuous_iff_continuousAt.2 fun x ↦ (d.f₂_fderiv_cont x (mem_univ x)).continuousAt univ_mem
  rw [show (fun p : E × E ↦ d.convexify p.2 p.1) =
      fun p : E × E ↦ d.f₁ p.1 - (d.f₂ p.2 + fderiv ℝ d.f₂ p.2 (p.1 - p.2)) from
      funext fun p ↦ d.convexify_apply p.2 p.1]
  exact (hf₁.comp continuous_fst).sub ((hf₂.comp continuous_snd).add
    ((hdf₂.comp continuous_snd).clm_apply (continuous_fst.sub continuous_snd)))

end Continuity

end DcFun

namespace DcSet

section Closed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ιIneq ιEq : Type*}

/-- Every `DcSet` has closed underlying set `toSet`. -/
theorem isClosed_toSet (S : DcSet (E := E) ιIneq ιEq) : IsClosed S.toSet := by
  rw [show S.toSet = (⋂ i : ιIneq, {x : E | (S.ineq i).val x ≤ 0}) ∩
      (⋂ j : ιEq, {x : E | S.eqLin j x + S.eqConst j = 0}) by ext x; simp [mem_toSet_iff]]
  exact (isClosed_iInter fun i ↦ isClosed_le (S.ineq i).continuous_val_univ continuous_const).inter
    (isClosed_iInter fun j ↦
      isClosed_eq ((S.eqLin j).continuous.add continuous_const) continuous_const)

/-- Every convexified `DcSet` `S.convexify xRef` is closed. -/
theorem isClosed_convexify (S : DcSet (E := E) ιIneq ιEq) (xRef : E) :
    IsClosed (S.convexify xRef) := by
  rw [show S.convexify xRef = (⋂ i : ιIneq, {x : E | (S.ineq i).convexify xRef x ≤ 0}) ∩
      (⋂ j : ιEq, {x : E | S.eqLin j x + S.eqConst j = 0}) by ext x; simp [mem_convexify_iff]]
  exact (isClosed_iInter fun i ↦
      isClosed_le ((S.ineq i).continuous_convexify_univ xRef) continuous_const).inter
    (isClosed_iInter fun j ↦
      isClosed_eq ((S.eqLin j).continuous.add continuous_const) continuous_const)

end Closed

end DcSet

/-- Continuous linear map extracting the stage `(x_k, u_k)` pair in `WithLp 2 (ℝ^d × ℝ)` from a
joint trajectory vector `z : JointTrajSpace d N`. -/
def jointTrajStagePairCLM (d N : ℕ) (k : Fin N) :
    JointTrajSpace d N →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.toContinuousLinearMap
    ∘L ((jointTrajStateCLM d N k.castSucc).prod (jointTrajControlCLM d N k))

@[simp] theorem jointTrajStagePairCLM_apply {d N : ℕ} (k : Fin N) (z : JointTrajSpace d N) :
    jointTrajStagePairCLM d N k z =
      WithLp.toLp 2 (jointTrajState z k.castSucc, jointTrajControl z k) := by
  simp [jointTrajStagePairCLM]

namespace GoppProgram

section Convexification
variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}
  (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)

/-- Convexified subproblem (Eq. 19, `eq:op_discretize_convexity`) of a `GoppProgram` at reference
trajectory `(xRef, uRef)`. -/
def convexifyAt (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef : Fin N → ℝ) :
    OppProgram d N ιf ιh where
  dynMat := G.dynMat
  dynVec := G.dynVec
  stageCost k x u :=
    (G.stageCostDc k).convexify (WithLp.toLp 2 (xRef k.castSucc, uRef k)) (WithLp.toLp 2 (x, u))
  termCost x := G.termCostDc.convexify (xRef (Fin.last N)) x
  stateCon k x i := (G.stateConDc k i).convexify (xRef k.castSucc) x
  mixCon k x u j :=
    (G.mixConDc k j).convexify (WithLp.toLp 2 (xRef k.castSucc, uRef k)) (WithLp.toLp 2 (x, u))
  initSet := G.initDcSet.convexify (xRef 0)
  termSet := G.termDcSet.convexify (xRef (Fin.last N))

@[simp] theorem convexifyAt_dynMat (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) : (G.convexifyAt xRef uRef).dynMat = G.dynMat := by rfl
@[simp] theorem convexifyAt_dynVec (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) : (G.convexifyAt xRef uRef).dynVec = G.dynVec := by rfl
@[simp] theorem convexifyAt_stageCost (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    (G.convexifyAt xRef uRef).stageCost k x u =
      (G.stageCostDc k).convexify (WithLp.toLp 2 (xRef k.castSucc, uRef k))
        (WithLp.toLp 2 (x, u)) := by rfl
@[simp] theorem convexifyAt_termCost (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (G.convexifyAt xRef uRef).termCost x = G.termCostDc.convexify (xRef (Fin.last N)) x := by rfl
@[simp] theorem convexifyAt_stateCon (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) (i : ιf k) :
    (G.convexifyAt xRef uRef).stateCon k x i =
      (G.stateConDc k i).convexify (xRef k.castSucc) x := by rfl
@[simp] theorem convexifyAt_mixCon (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) (j : ιh k) :
    (G.convexifyAt xRef uRef).mixCon k x u j =
      (G.mixConDc k j).convexify (WithLp.toLp 2 (xRef k.castSucc, uRef k))
        (WithLp.toLp 2 (x, u)) := by rfl
@[simp] theorem convexifyAt_initSet (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) : (G.convexifyAt xRef uRef).initSet = G.initDcSet.convexify (xRef 0) := by
  rfl
@[simp] theorem convexifyAt_termSet (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uRef : Fin N → ℝ) :
    (G.convexifyAt xRef uRef).termSet = G.termDcSet.convexify (xRef (Fin.last N)) := by rfl

/-- Conservative convexified subproblem (Eq. 20, `eq:op_discretize_convexity_conservative`) at
`(xRef, uRef)` with additional stage state constraints `r_k(x_k) ≤ 0`. -/
def conservativeConvexifyAt {ιr : Fin N → Type*}
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef : Fin N → ℝ)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr k → ℝ) :
    OppProgram d N (fun k ↦ ιf k ⊕ ιr k) ιh :=
  (G.convexifyAt xRef uRef).withExtraStateCon rCon

theorem conservativeConvexifyAt_def {ιr : Fin N → Type*}
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef : Fin N → ℝ)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr k → ℝ) :
    G.conservativeConvexifyAt xRef uRef rCon =
      (G.convexifyAt xRef uRef).withExtraStateCon rCon := by rfl

/-- DC majorization of feasibility (`document.tex:605`): every trajectory feasible for the
convexified subproblem `G.convexifyAt xRef uRef` is feasible for `G.toOppProgram`. -/
theorem isFeasibleTrajectory_toOppProgram_of_convexifyAt
    {xRef x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uRef u : Fin N → ℝ}
    (h : (G.convexifyAt xRef uRef).IsFeasibleTrajectory x u) :
    G.toOppProgram.IsFeasibleTrajectory x u := by
  simp only [OppProgram.isFeasibleTrajectory_iff, convexifyAt_dynMat, convexifyAt_dynVec,
    convexifyAt_stateCon, convexifyAt_mixCon, convexifyAt_initSet, convexifyAt_termSet] at h
  simp only [OppProgram.isFeasibleTrajectory_iff, toOppProgram_dynMat, toOppProgram_dynVec,
    toOppProgram_stateCon, toOppProgram_mixCon, toOppProgram_initSet, toOppProgram_termSet]
  rcases h with ⟨hd, hs, hm, hi, hf⟩
  exact ⟨hd,
    fun k i ↦ ((G.stateConDc k i).val_le_convexify (mem_univ _) (mem_univ _)).trans (hs k i),
    fun k j ↦ ((G.mixConDc k j).val_le_convexify (mem_univ _) (mem_univ _)).trans (hm k j),
    G.initDcSet.convexify_subset (xRef 0) hi,
    G.termDcSet.convexify_subset (xRef (Fin.last N)) hf⟩

/-- Backward reachable sets of `G.convexifyAt xRef uRef` are subsets of those of `G.toOppProgram`
(`document.tex:616-619`). -/
theorem backwardReachableSet_convexifyAt_subset
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef : Fin N → ℝ) (k : Fin (N + 1)) :
    (G.convexifyAt xRef uRef).backwardReachableSet k ⊆ G.toOppProgram.backwardReachableSet k := by
  rintro z hz
  obtain ⟨x, u, rfl, htail⟩ := (OppProgram.mem_backwardReachableSet_iff _).1 hz
  simp only [OppProgram.isTailFeasibleFrom_iff, convexifyAt_dynMat, convexifyAt_dynVec,
    convexifyAt_stateCon, convexifyAt_mixCon, convexifyAt_termSet] at htail
  rcases htail with ⟨hd, hs, hm, hf⟩
  refine (OppProgram.mem_backwardReachableSet_iff _).2 ⟨x, u, rfl, ?_⟩
  simp only [OppProgram.isTailFeasibleFrom_iff, toOppProgram_dynMat, toOppProgram_dynVec,
    toOppProgram_stateCon, toOppProgram_mixCon, toOppProgram_termSet]
  exact ⟨hd,
    fun j hj i ↦ ((G.stateConDc j i).val_le_convexify (mem_univ _) (mem_univ _)).trans (hs j hj i),
    fun j hj i ↦ ((G.mixConDc j i).val_le_convexify (mem_univ _) (mem_univ _)).trans (hm j hj i),
    G.termDcSet.convexify_subset (xRef (Fin.last N)) hf⟩

/-- At `(xRef, uRef)` itself, feasibility for `G.convexifyAt xRef uRef` is equivalent to
feasibility for `G.toOppProgram`. -/
theorem isFeasibleTrajectory_convexifyAt_self_iff
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef : Fin N → ℝ) :
    (G.convexifyAt xRef uRef).IsFeasibleTrajectory xRef uRef ↔
      G.toOppProgram.IsFeasibleTrajectory xRef uRef := by
  simp [OppProgram.isFeasibleTrajectory_iff]

/-- DC majorization of the objective: `G.toOppProgram.totalCost x u` is upper-bounded by
`(G.convexifyAt xRef uRef).totalCost x u`. -/
theorem totalCost_toOppProgram_le_convexifyAt
    (xRef x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef u : Fin N → ℝ) :
    G.toOppProgram.totalCost x u ≤ (G.convexifyAt xRef uRef).totalCost x u := by
  rw [OppProgram.totalCost_def, OppProgram.totalCost_def]
  simp only [toOppProgram_stageCost, convexifyAt_stageCost, toOppProgram_termCost,
    convexifyAt_termCost]
  exact add_le_add
    (Finset.sum_le_sum fun k _ ↦ (G.stageCostDc k).val_le_convexify (mem_univ _) (mem_univ _))
    (G.termCostDc.val_le_convexify (mem_univ _) (mem_univ _))

/-- Exact objective agreement of `G.convexifyAt xRef uRef` and `G.toOppProgram` at
`(xRef, uRef)`. -/
@[simp] theorem totalCost_convexifyAt_self
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uRef : Fin N → ℝ) :
    (G.convexifyAt xRef uRef).totalCost xRef uRef = G.toOppProgram.totalCost xRef uRef := by
  simp [OppProgram.totalCost_def]

/-- Any feasible convexified subproblem `G.convexifyAt xRef uRef` of a `GOPP` instance `G` is a
valid `COPP` instance (`IsCOPP`). -/
theorem isCOPP_convexifyAt {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uRef : Fin N → ℝ}
    (hG : IsGOPP G)
    (hfeas : ∃ x u, (G.convexifyAt xRef uRef).IsFeasibleTrajectory x u) :
    IsCOPP (G.convexifyAt xRef uRef) := by
  rw [isGOPP_iff] at hG
  let toLpCLM : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.toContinuousLinearMap
  refine
    { stageCost_locLip := fun k p ↦ isLocallyLipschitzAt_comp_toLp
        ((G.stageCostDc k).isLocallyLipschitzAt_convexify_univ _ (WithLp.toLp 2 p))
      termCost_locLip := fun x ↦ G.termCostDc.isLocallyLipschitzAt_convexify_univ _ x
      stateCon_locLip := fun k i x ↦ (G.stateConDc k i).isLocallyLipschitzAt_convexify_univ _ x
      mixCon_locLip := fun k j p ↦ isLocallyLipschitzAt_comp_toLp
        ((G.mixConDc k j).isLocallyLipschitzAt_convexify_univ _ (WithLp.toLp 2 p))
      initSet_compact := IsCompact.of_isClosed_subset
        (by simpa [toOppProgram_initSet] using hG.initSet_compact)
        (G.initDcSet.isClosed_convexify (xRef 0)) (G.initDcSet.convexify_subset (xRef 0))
      termSet_compact := IsCompact.of_isClosed_subset
        (by simpa [toOppProgram_termSet] using hG.termSet_compact)
        (G.termDcSet.isClosed_convexify (xRef (Fin.last N)))
        (G.termDcSet.convexify_subset (xRef (Fin.last N)))
      stageSet_compact := fun k ↦ ?_
      stageCost_convex := fun k ↦
        ((G.stageCostDc k).convexOn_convexify _).comp_linearMap toLpCLM.toLinearMap
      termCost_convex := G.termCostDc.convexOn_convexify _
      stateCon_convex := fun k i ↦ (G.stateConDc k i).convexOn_convexify _
      mixCon_convex := fun k j ↦
        ((G.mixConDc k j).convexOn_convexify _).comp_linearMap toLpCLM.toLinearMap
      initSet_convex := G.initDcSet.convex_convexify _
      termSet_convex := G.termDcSet.convex_convexify _
      feasible := hfeas }
  refine (hG.stageSet_compact k).of_isClosed_subset ?_ ?_
  · rw [show { p : EuclideanSpace ℝ (Fin d) × ℝ |
        (∀ i : ιf k, (G.convexifyAt xRef uRef).stateCon k p.1 i ≤ 0) ∧
          (∀ j : ιh k, (G.convexifyAt xRef uRef).mixCon k p.1 p.2 j ≤ 0) } =
        (⋂ i : ιf k, { p : EuclideanSpace ℝ (Fin d) × ℝ |
          (G.stateConDc k i).convexify (xRef k.castSucc) p.1 ≤ 0 }) ∩
        (⋂ j : ιh k, { p : EuclideanSpace ℝ (Fin d) × ℝ |
          (G.mixConDc k j).convexify (WithLp.toLp 2 (xRef k.castSucc, uRef k)) (toLpCLM p) ≤ 0 })
        by ext p; simp [toLpCLM]]
    exact (isClosed_iInter fun i ↦ isClosed_le
        (((G.stateConDc k i).continuous_convexify_univ _).comp continuous_fst)
        continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_le
        (((G.mixConDc k j).continuous_convexify_univ _).comp toLpCLM.continuous)
        continuous_const)
  · rintro p ⟨hs, hm⟩
    simp only [mem_ofPred_eq, toOppProgram_stateCon, toOppProgram_mixCon]
    exact ⟨fun i ↦ ((G.stateConDc k i).val_le_convexify (mem_univ _) (mem_univ _)).trans (hs i),
      fun j ↦ ((G.mixConDc k j).val_le_convexify (mem_univ _) (mem_univ _)).trans (hm j)⟩

/-- Any feasible conservative convexified subproblem `G.conservativeConvexifyAt xRef uRef rCon`
with convex locally Lipschitz extra state constraints is a `COPP` instance (`IsCOPP`). -/
theorem isCOPP_conservativeConvexifyAt {ιr : Fin N → Type*}
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uRef : Fin N → ℝ}
    {rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr k → ℝ}
    (hG : IsGOPP G)
    (hr_conv : ∀ (k : Fin N) (i : ιr k), ConvexOn ℝ Set.univ (fun z ↦ rCon k z i))
    (hr_lip : ∀ (k : Fin N) (i : ιr k) (x : EuclideanSpace ℝ (Fin d)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rCon k z i) x)
    (hfeas : ∃ x u, (G.conservativeConvexifyAt xRef uRef rCon).IsFeasibleTrajectory x u) :
    IsCOPP (G.conservativeConvexifyAt xRef uRef rCon) := by
  rw [conservativeConvexifyAt_def] at hfeas ⊢
  exact OppProgram.isCOPP_withExtraStateCon (G.isCOPP_convexifyAt hG <| by
    rcases hfeas with ⟨x, u, hxu⟩
    exact ⟨x, u, ((OppProgram.isFeasibleTrajectory_withExtraStateCon_iff _ _ x u).1 hxu).1⟩)
    hr_conv hr_lip hfeas

/-- Joint continuity of the convexified total cost `(z, zRef) ↦ J̄_0(z; zRef)` on
`JointTrajSpace d N × JointTrajSpace d N`. -/
theorem continuous_convexifyAt_totalCost :
    Continuous (fun p : JointTrajSpace d N × JointTrajSpace d N ↦
      (G.convexifyAt (jointTrajState p.2) (jointTrajControl p.2)).totalCost
        (jointTrajState p.1) (jointTrajControl p.1)) := by
  rw [show (fun p : JointTrajSpace d N × JointTrajSpace d N ↦
      (G.convexifyAt (jointTrajState p.2) (jointTrajControl p.2)).totalCost
        (jointTrajState p.1) (jointTrajControl p.1)) =
      fun p : JointTrajSpace d N × JointTrajSpace d N ↦
        (∑ k : Fin N, (G.stageCostDc k).convexify (jointTrajStagePairCLM d N k p.2)
          (jointTrajStagePairCLM d N k p.1)) +
        G.termCostDc.convexify (jointTrajStateCLM d N (Fin.last N) p.2)
          (jointTrajStateCLM d N (Fin.last N) p.1) from
      funext fun p ↦ by simp [OppProgram.totalCost_def]]
  refine Continuous.add (by
    classical
    refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun k s hks ih ↦ ?_
    rw [show (fun p : JointTrajSpace d N × JointTrajSpace d N ↦
        ∑ j ∈ insert k s, (G.stageCostDc j).convexify (jointTrajStagePairCLM d N j p.2)
          (jointTrajStagePairCLM d N j p.1)) = fun p ↦
        (G.stageCostDc k).convexify (jointTrajStagePairCLM d N k p.2)
          (jointTrajStagePairCLM d N k p.1) +
        ∑ j ∈ s, (G.stageCostDc j).convexify (jointTrajStagePairCLM d N j p.2)
          (jointTrajStagePairCLM d N j p.1) from funext fun _ ↦ Finset.sum_insert hks]
    exact ((G.stageCostDc k).continuous_convexify_prod.comp
      (((jointTrajStagePairCLM d N k).continuous.comp continuous_fst).prodMk
        ((jointTrajStagePairCLM d N k).continuous.comp continuous_snd))).add ih)
    (G.termCostDc.continuous_convexify_prod.comp
      (((jointTrajStateCLM d N (Fin.last N)).continuous.comp continuous_fst).prodMk
        ((jointTrajStateCLM d N (Fin.last N)).continuous.comp continuous_snd)))

end Convexification

end GoppProgram

/-! ### 2. Canonical `Optimization.NonlinearProgram` Embedding & Fixed-Point KKT Equivalence -/

/-- Equality constraint index type for `GoppProgram`: stage dynamics `(k, i)` together with
initial and terminal affine equality indices. -/
abbrev GoppEqIdx (d N : ℕ) (ιX0Eq ιXfEq : Type*) :=
  (Fin N × Fin d) ⊕ ιX0Eq ⊕ ιXfEq

/-- Inequality constraint index type for `GoppProgram`: stage state constraints, mixed
state-control constraints, and initial/terminal DC inequality constraints. -/
abbrev GoppIneqIdx (N : ℕ) (ιf : Fin N → Type*) (ιh : Fin N → Type*)
    (ιX0Ineq ιXfIneq : Type*) :=
  (Σ k : Fin N, ιf k) ⊕ (Σ k : Fin N, ιh k) ⊕ ιX0Ineq ⊕ ιXfIneq

private def euclidCoordCLM (d : ℕ) (i : Fin d) : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  ({ toFun := fun v ↦ v.ofLp i, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] private theorem euclidCoordCLM_apply {d : ℕ} (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    euclidCoordCLM d i v = v.ofLp i := by rfl

private theorem hasFDerivAt_neg_convexify_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DcFun (Set.univ : Set E)) (T : F →L[ℝ] E) {g : F → ℝ} (zRef z : F)
    (hg : ∀ w, g w = -d.convexify (T zRef) (T w)) :
    HasFDerivAt g (-((fderiv ℝ d.f₁ (T z) - fderiv ℝ d.f₂ (T zRef)).comp T)) z := by
  rw [show g = fun w ↦ -d.convexify (T zRef) (T w) from funext hg]
  exact ((d.hasFDerivAt_convexify (T zRef) (mem_univ _)).comp z T.hasFDerivAt).fun_neg

private theorem hasFDerivAt_neg_val_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DcFun (Set.univ : Set E)) (T : F →L[ℝ] E) {g : F → ℝ} (z : F)
    (hg : ∀ w, g w = -d.val (T w)) :
    HasFDerivAt g (-((fderiv ℝ d.f₁ (T z) - fderiv ℝ d.f₂ (T z)).comp T)) z := by
  rw [show g = fun w ↦ -d.val (T w) from funext hg]
  exact ((d.hasFDerivAt_val (mem_univ _)).comp z T.hasFDerivAt).fun_neg

private theorem jointTraj_dyn_eq_iff {d N : ℕ}
    (dynMat : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dynVec : Fin N → EuclideanSpace ℝ (Fin d)) (z : JointTrajSpace d N) :
    (∀ (k : Fin N) (i : Fin d),
      (jointTrajState z k.succ - dynMat k (jointTrajState z k.castSucc) -
        jointTrajControl z k • dynVec k).ofLp i = 0) ↔
    ∀ k : Fin N, jointTrajState z k.succ =
      dynMat k (jointTrajState z k.castSucc) + jointTrajControl z k • dynVec k :=
  ⟨fun h k ↦ sub_eq_zero.1 (by ext i; simpa [sub_sub] using h k i), fun h k i ↦ by simp [h k]⟩

namespace GoppProgram

section NonlinearProgramEmbedding
variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}
  (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)

/-- Continuous linear functional `L_i : StrongDual ℝ (JointTrajSpace d N)` representing the linear
part of equality constraint `i : GoppEqIdx d N ιX0Eq ιXfEq`. -/
def eqConCLM : GoppEqIdx d N ιX0Eq ιXfEq → StrongDual ℝ (JointTrajSpace d N)
  | Sum.inl (k, i) =>
      euclidCoordCLM d i ∘L
        (jointTrajStateCLM d N k.succ - (G.dynMat k).comp (jointTrajStateCLM d N k.castSucc) -
          (jointTrajControlCLM d N k).smulRight (G.dynVec k))
  | Sum.inr (Sum.inl j) => (G.initDcSet.eqLin j).comp (jointTrajStateCLM d N 0)
  | Sum.inr (Sum.inr j) => (G.termDcSet.eqLin j).comp (jointTrajStateCLM d N (Fin.last N))

/-- Constant offset `c_i : ℝ` of equality constraint `i : GoppEqIdx d N ιX0Eq ιXfEq`. -/
def eqConConst : GoppEqIdx d N ιX0Eq ιXfEq → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl j) => G.initDcSet.eqConst j
  | Sum.inr (Sum.inr j) => G.termDcSet.eqConst j

/-- Canonical `Optimization.NonlinearProgram` representation of a `GoppProgram` on
`JointTrajSpace d N` (negating `≤ 0` inequality constraints to match `0 ≤ ineqCon`). -/
def toNonlinearProgram : Optimization.NonlinearProgram (JointTrajSpace d N)
    (GoppEqIdx d N ιX0Eq ιXfEq) (GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) where
  obj z := G.toOppProgram.totalCost (jointTrajState z) (jointTrajControl z)
  eqCon idx z := match idx with
    | Sum.inl (k, i) =>
        (jointTrajState z k.succ - G.dynMat k (jointTrajState z k.castSucc) -
          jointTrajControl z k • G.dynVec k).ofLp i
    | Sum.inr (Sum.inl j) => G.initDcSet.eqLin j (jointTrajState z 0) + G.initDcSet.eqConst j
    | Sum.inr (Sum.inr j) =>
        G.termDcSet.eqLin j (jointTrajState z (Fin.last N)) + G.termDcSet.eqConst j
  ineqCon idx z := match idx with
    | Sum.inl ⟨k, i⟩ => -(G.stateConDc k i).val (jointTrajState z k.castSucc)
    | Sum.inr (Sum.inl ⟨k, j⟩) =>
        -(G.mixConDc k j).val (WithLp.toLp 2 (jointTrajState z k.castSucc, jointTrajControl z k))
    | Sum.inr (Sum.inr (Sum.inl j)) => -(G.initDcSet.ineq j).val (jointTrajState z 0)
    | Sum.inr (Sum.inr (Sum.inr j)) => -(G.termDcSet.ineq j).val (jointTrajState z (Fin.last N))

/-- Canonical `Optimization.NonlinearProgram` representation of the convexified subproblem
`G.convexifyAt (jointTrajState zRef) (jointTrajControl zRef)` at reference `zRef`. -/
def convexifiedNonlinearProgram (zRef : JointTrajSpace d N) :
    Optimization.NonlinearProgram (JointTrajSpace d N)
      (GoppEqIdx d N ιX0Eq ιXfEq) (GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) where
  obj z := (G.convexifyAt (jointTrajState zRef) (jointTrajControl zRef)).totalCost
    (jointTrajState z) (jointTrajControl z)
  eqCon := G.toNonlinearProgram.eqCon
  ineqCon idx z := match idx with
    | Sum.inl ⟨k, i⟩ =>
        -(G.stateConDc k i).convexify (jointTrajState zRef k.castSucc)
          (jointTrajState z k.castSucc)
    | Sum.inr (Sum.inl ⟨k, j⟩) =>
        -(G.mixConDc k j).convexify
          (WithLp.toLp 2 (jointTrajState zRef k.castSucc, jointTrajControl zRef k))
          (WithLp.toLp 2 (jointTrajState z k.castSucc, jointTrajControl z k))
    | Sum.inr (Sum.inr (Sum.inl j)) =>
        -(G.initDcSet.ineq j).convexify (jointTrajState zRef 0) (jointTrajState z 0)
    | Sum.inr (Sum.inr (Sum.inr j)) =>
        -(G.termDcSet.ineq j).convexify (jointTrajState zRef (Fin.last N))
          (jointTrajState z (Fin.last N))

@[simp] theorem toNonlinearProgram_obj (z : JointTrajSpace d N) :
    G.toNonlinearProgram.obj z =
      G.toOppProgram.totalCost (jointTrajState z) (jointTrajControl z) := by rfl

@[simp] theorem convexifiedNonlinearProgram_obj (zRef z : JointTrajSpace d N) :
    (G.convexifiedNonlinearProgram zRef).obj z =
      (G.convexifyAt (jointTrajState zRef) (jointTrajControl zRef)).totalCost
        (jointTrajState z) (jointTrajControl z) := by rfl
@[simp] theorem convexifiedNonlinearProgram_eqCon (zRef : JointTrajSpace d N) :
    (G.convexifiedNonlinearProgram zRef).eqCon = G.toNonlinearProgram.eqCon := by rfl
theorem toNonlinearProgram_eqCon_inl (k : Fin N) (i : Fin d) (z : JointTrajSpace d N) :
    G.toNonlinearProgram.eqCon (Sum.inl (k, i)) z =
      (jointTrajState z k.succ - G.dynMat k (jointTrajState z k.castSucc) -
        jointTrajControl z k • G.dynVec k).ofLp i := by rfl
theorem toNonlinearProgram_eqCon_inr_inl (j : ιX0Eq) (z : JointTrajSpace d N) :
    G.toNonlinearProgram.eqCon (Sum.inr (Sum.inl j)) z =
      G.initDcSet.eqLin j (jointTrajState z 0) + G.initDcSet.eqConst j := by rfl
theorem toNonlinearProgram_eqCon_inr_inr (j : ιXfEq) (z : JointTrajSpace d N) :
    G.toNonlinearProgram.eqCon (Sum.inr (Sum.inr j)) z =
      G.termDcSet.eqLin j (jointTrajState z (Fin.last N)) + G.termDcSet.eqConst j := by rfl
theorem toNonlinearProgram_ineqCon_inl (k : Fin N) (i : ιf k) (z : JointTrajSpace d N) :
    G.toNonlinearProgram.ineqCon (Sum.inl ⟨k, i⟩) z =
      -(G.stateConDc k i).val (jointTrajState z k.castSucc) := by rfl
theorem toNonlinearProgram_ineqCon_inr_inl (k : Fin N) (j : ιh k) (z : JointTrajSpace d N) :
    G.toNonlinearProgram.ineqCon (Sum.inr (Sum.inl ⟨k, j⟩)) z =
      -(G.mixConDc k j).val
        (WithLp.toLp 2 (jointTrajState z k.castSucc, jointTrajControl z k)) := by rfl
theorem toNonlinearProgram_ineqCon_inr_inr_inl (j : ιX0Ineq) (z : JointTrajSpace d N) :
    G.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr (Sum.inl j))) z =
      -(G.initDcSet.ineq j).val (jointTrajState z 0) := by rfl
theorem toNonlinearProgram_ineqCon_inr_inr_inr (j : ιXfIneq) (z : JointTrajSpace d N) :
    G.toNonlinearProgram.ineqCon (Sum.inr (Sum.inr (Sum.inr j))) z =
      -(G.termDcSet.ineq j).val (jointTrajState z (Fin.last N)) := by rfl
theorem convexifiedNonlinearProgram_ineqCon_inl (zRef z : JointTrajSpace d N)
    (k : Fin N) (i : ιf k) :
    (G.convexifiedNonlinearProgram zRef).ineqCon (Sum.inl ⟨k, i⟩) z =
      -(G.stateConDc k i).convexify (jointTrajState zRef k.castSucc)
        (jointTrajState z k.castSucc) := by rfl
theorem convexifiedNonlinearProgram_ineqCon_inr_inl (zRef z : JointTrajSpace d N)
    (k : Fin N) (j : ιh k) :
    (G.convexifiedNonlinearProgram zRef).ineqCon (Sum.inr (Sum.inl ⟨k, j⟩)) z =
      -(G.mixConDc k j).convexify
        (WithLp.toLp 2 (jointTrajState zRef k.castSucc, jointTrajControl zRef k))
        (WithLp.toLp 2 (jointTrajState z k.castSucc, jointTrajControl z k)) := by rfl
theorem convexifiedNonlinearProgram_ineqCon_inr_inr_inl (zRef z : JointTrajSpace d N)
    (j : ιX0Ineq) :
    (G.convexifiedNonlinearProgram zRef).ineqCon (Sum.inr (Sum.inr (Sum.inl j))) z =
      -(G.initDcSet.ineq j).convexify (jointTrajState zRef 0) (jointTrajState z 0) := by rfl
theorem convexifiedNonlinearProgram_ineqCon_inr_inr_inr (zRef z : JointTrajSpace d N)
    (j : ιXfIneq) :
    (G.convexifiedNonlinearProgram zRef).ineqCon (Sum.inr (Sum.inr (Sum.inr j))) z =
      -(G.termDcSet.ineq j).convexify (jointTrajState zRef (Fin.last N))
        (jointTrajState z (Fin.last N)) := by rfl

/-- Every equality constraint of `G.toNonlinearProgram` has the affine form `L_i z + c_i`. -/
theorem toNonlinearProgram_eqCon_eq_affine (idx : GoppEqIdx d N ιX0Eq ιXfEq)
    (z : JointTrajSpace d N) :
    G.toNonlinearProgram.eqCon idx z = G.eqConCLM idx z + G.eqConConst idx := by
  rcases idx with ⟨k, i⟩ | (j | j) <;> simp [toNonlinearProgram, eqConCLM, eqConConst]

/-- Feasibility in `G.toNonlinearProgram` is equivalent to trajectory feasibility in
`G.toOppProgram`. -/
theorem toNonlinearProgram_isFeasible_iff (z : JointTrajSpace d N) :
    G.toNonlinearProgram.IsFeasible z ↔
      G.toOppProgram.IsFeasibleTrajectory (jointTrajState z) (jointTrajControl z) := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, OppProgram.isFeasibleTrajectory_iff,
    Sum.forall, Prod.forall, Sigma.forall, toNonlinearProgram, neg_nonneg, toOppProgram_dynMat,
    toOppProgram_dynVec, toOppProgram_stateCon, toOppProgram_mixCon, toOppProgram_initSet,
    toOppProgram_termSet, DcSet.mem_toSet_iff]
  rw [jointTraj_dyn_eq_iff]; tauto

/-- Feasibility in `G.convexifiedNonlinearProgram zRef` is equivalent to trajectory feasibility in
`G.convexifyAt (jointTrajState zRef) (jointTrajControl zRef)`. -/
theorem convexifiedNonlinearProgram_isFeasible_iff (zRef z : JointTrajSpace d N) :
    (G.convexifiedNonlinearProgram zRef).IsFeasible z ↔
      (G.convexifyAt (jointTrajState zRef) (jointTrajControl zRef)).IsFeasibleTrajectory
        (jointTrajState z) (jointTrajControl z) := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, OppProgram.isFeasibleTrajectory_iff,
    Sum.forall, Prod.forall, Sigma.forall, convexifiedNonlinearProgram, toNonlinearProgram,
    neg_nonneg, convexifyAt_dynMat, convexifyAt_dynVec, convexifyAt_stateCon, convexifyAt_mixCon,
    convexifyAt_initSet, convexifyAt_termSet, DcSet.mem_convexify_iff]
  rw [jointTraj_dyn_eq_iff]; tauto

theorem convexifiedNonlinearProgram_feasibleSet_subset (zRef : JointTrajSpace d N) :
    (G.convexifiedNonlinearProgram zRef).feasibleSet ⊆ G.toNonlinearProgram.feasibleSet :=
  fun _ hz ↦ (Optimization.NonlinearProgram.mem_feasibleSet_iff _).2 <|
    (G.toNonlinearProgram_isFeasible_iff _).2 <|
      G.isFeasibleTrajectory_toOppProgram_of_convexifyAt <|
        (G.convexifiedNonlinearProgram_isFeasible_iff zRef _).1
          ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).1 hz)

/-- Every equality constraint of `G.toNonlinearProgram` is strictly Fréchet differentiable with
derivative `G.eqConCLM idx` everywhere. -/
theorem hasStrictFDerivAt_toNonlinearProgram_eqCon (idx : GoppEqIdx d N ιX0Eq ιXfEq)
    (z : JointTrajSpace d N) :
    HasStrictFDerivAt (G.toNonlinearProgram.eqCon idx) (G.eqConCLM idx) z := by
  rw [show G.toNonlinearProgram.eqCon idx = fun w ↦ G.eqConCLM idx w + G.eqConConst idx from
    funext (G.toNonlinearProgram_eqCon_eq_affine idx)]
  exact (G.eqConCLM idx).hasStrictFDerivAt.add_const (G.eqConConst idx)

/-- Every equality constraint of `G.convexifiedNonlinearProgram zRef` is strictly Fréchet
differentiable with derivative `G.eqConCLM idx` everywhere. -/
theorem hasStrictFDerivAt_convexifiedNonlinearProgram_eqCon (zRef : JointTrajSpace d N)
    (idx : GoppEqIdx d N ιX0Eq ιXfEq) (z : JointTrajSpace d N) :
    HasStrictFDerivAt ((G.convexifiedNonlinearProgram zRef).eqCon idx) (G.eqConCLM idx) z :=
  G.hasStrictFDerivAt_toNonlinearProgram_eqCon idx z

@[simp] theorem fderiv_toNonlinearProgram_eqCon (idx : GoppEqIdx d N ιX0Eq ιXfEq)
    (z : JointTrajSpace d N) : fderiv ℝ (G.toNonlinearProgram.eqCon idx) z = G.eqConCLM idx :=
  (G.hasStrictFDerivAt_toNonlinearProgram_eqCon idx z).hasFDerivAt.fderiv

/-- Explicit Fréchet derivative functional of the convexified objective at `z` for reference
`zRef`. -/
def convexifiedObjFDeriv (zRef z : JointTrajSpace d N) : StrongDual ℝ (JointTrajSpace d N) :=
  (∑ k : Fin N,
    (fderiv ℝ (G.stageCostDc k).f₁ (jointTrajStagePairCLM d N k z) -
      fderiv ℝ (G.stageCostDc k).f₂ (jointTrajStagePairCLM d N k zRef)).comp
      (jointTrajStagePairCLM d N k)) +
  (fderiv ℝ G.termCostDc.f₁ (jointTrajStateCLM d N (Fin.last N) z) -
    fderiv ℝ G.termCostDc.f₂ (jointTrajStateCLM d N (Fin.last N) zRef)).comp
    (jointTrajStateCLM d N (Fin.last N))

/-- Explicit Fréchet derivative functional of convexified inequality constraint `idx` at `z` for
reference `zRef`. -/
def convexifiedIneqFDeriv (zRef : JointTrajSpace d N)
    (idx : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) (z : JointTrajSpace d N) :
    StrongDual ℝ (JointTrajSpace d N) :=
  match idx with
  | Sum.inl ⟨k, i⟩ =>
      -((fderiv ℝ (G.stateConDc k i).f₁ (jointTrajStateCLM d N k.castSucc z) -
          fderiv ℝ (G.stateConDc k i).f₂ (jointTrajStateCLM d N k.castSucc zRef)).comp
          (jointTrajStateCLM d N k.castSucc))
  | Sum.inr (Sum.inl ⟨k, j⟩) =>
      -((fderiv ℝ (G.mixConDc k j).f₁ (jointTrajStagePairCLM d N k z) -
          fderiv ℝ (G.mixConDc k j).f₂ (jointTrajStagePairCLM d N k zRef)).comp
          (jointTrajStagePairCLM d N k))
  | Sum.inr (Sum.inr (Sum.inl j)) =>
      -((fderiv ℝ (G.initDcSet.ineq j).f₁ (jointTrajStateCLM d N 0 z) -
          fderiv ℝ (G.initDcSet.ineq j).f₂ (jointTrajStateCLM d N 0 zRef)).comp
          (jointTrajStateCLM d N 0))
  | Sum.inr (Sum.inr (Sum.inr j)) =>
      -((fderiv ℝ (G.termDcSet.ineq j).f₁ (jointTrajStateCLM d N (Fin.last N) z) -
          fderiv ℝ (G.termDcSet.ineq j).f₂ (jointTrajStateCLM d N (Fin.last N) zRef)).comp
          (jointTrajStateCLM d N (Fin.last N)))

/-- Explicit `HasFDerivAt` for `(G.convexifiedNonlinearProgram zRef).obj` at every `z`. -/
theorem hasFDerivAt_convexifiedNonlinearProgram_obj (zRef z : JointTrajSpace d N) :
    HasFDerivAt (G.convexifiedNonlinearProgram zRef).obj (G.convexifiedObjFDeriv zRef z) z := by
  rw [show (G.convexifiedNonlinearProgram zRef).obj =
      fun w ↦ (∑ k : Fin N, (G.stageCostDc k).convexify (jointTrajStagePairCLM d N k zRef)
        (jointTrajStagePairCLM d N k w)) +
      G.termCostDc.convexify (jointTrajStateCLM d N (Fin.last N) zRef)
        (jointTrajStateCLM d N (Fin.last N) w) from
      funext fun w ↦ by simp [convexifiedNonlinearProgram_obj, OppProgram.totalCost_def],
    convexifiedObjFDeriv]
  exact (HasFDerivAt.fun_sum fun k _ ↦
    ((G.stageCostDc k).hasFDerivAt_convexify (jointTrajStagePairCLM d N k zRef) (mem_univ _)).comp
      z (jointTrajStagePairCLM d N k).hasFDerivAt).fun_add
    ((G.termCostDc.hasFDerivAt_convexify (jointTrajStateCLM d N (Fin.last N) zRef)
      (mem_univ _)).comp z (jointTrajStateCLM d N (Fin.last N)).hasFDerivAt)

/-- Explicit `HasFDerivAt` for `G.toNonlinearProgram.obj` at every `z`. -/
theorem hasFDerivAt_toNonlinearProgram_obj (z : JointTrajSpace d N) :
    HasFDerivAt G.toNonlinearProgram.obj (G.convexifiedObjFDeriv z z) z := by
  rw [show G.toNonlinearProgram.obj =
      fun w ↦ (∑ k : Fin N, (G.stageCostDc k).val (jointTrajStagePairCLM d N k w)) +
      G.termCostDc.val (jointTrajStateCLM d N (Fin.last N) w) from
      funext fun w ↦ by simp [toNonlinearProgram_obj, OppProgram.totalCost_def],
    convexifiedObjFDeriv]
  exact (HasFDerivAt.fun_sum fun k _ ↦
    ((G.stageCostDc k).hasFDerivAt_val (mem_univ _)).comp z
      (jointTrajStagePairCLM d N k).hasFDerivAt).fun_add
    ((G.termCostDc.hasFDerivAt_val (mem_univ _)).comp z
      (jointTrajStateCLM d N (Fin.last N)).hasFDerivAt)

/-- Explicit `HasFDerivAt` for each inequality constraint of
`G.convexifiedNonlinearProgram zRef`. -/
theorem hasFDerivAt_convexifiedNonlinearProgram_ineqCon (zRef : JointTrajSpace d N)
    (idx : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) (z : JointTrajSpace d N) :
    HasFDerivAt ((G.convexifiedNonlinearProgram zRef).ineqCon idx)
      (G.convexifiedIneqFDeriv zRef idx z) z := by
  rcases idx with ⟨k, i⟩ | (⟨k, j⟩ | (j | j))
  · exact hasFDerivAt_neg_convexify_comp (G.stateConDc k i) (jointTrajStateCLM d N k.castSucc)
      zRef z fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hasFDerivAt_neg_convexify_comp (G.mixConDc k j) (jointTrajStagePairCLM d N k)
      zRef z fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hasFDerivAt_neg_convexify_comp (G.initDcSet.ineq j) (jointTrajStateCLM d N 0)
      zRef z fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hasFDerivAt_neg_convexify_comp (G.termDcSet.ineq j)
      (jointTrajStateCLM d N (Fin.last N)) zRef z fun _ ↦ by simp [convexifiedNonlinearProgram]

/-- Explicit `HasFDerivAt` for each inequality constraint of `G.toNonlinearProgram`. -/
theorem hasFDerivAt_toNonlinearProgram_ineqCon (idx : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq)
    (z : JointTrajSpace d N) :
    HasFDerivAt (G.toNonlinearProgram.ineqCon idx) (G.convexifiedIneqFDeriv z idx z) z := by
  rcases idx with ⟨k, i⟩ | (⟨k, j⟩ | (j | j))
  · exact hasFDerivAt_neg_val_comp (G.stateConDc k i) (jointTrajStateCLM d N k.castSucc) z
      fun _ ↦ by simp [toNonlinearProgram]
  · exact hasFDerivAt_neg_val_comp (G.mixConDc k j) (jointTrajStagePairCLM d N k) z
      fun _ ↦ by simp [toNonlinearProgram]
  · exact hasFDerivAt_neg_val_comp (G.initDcSet.ineq j) (jointTrajStateCLM d N 0) z
      fun _ ↦ by simp [toNonlinearProgram]
  · exact hasFDerivAt_neg_val_comp (G.termDcSet.ineq j) (jointTrajStateCLM d N (Fin.last N)) z
      fun _ ↦ by simp [toNonlinearProgram]

/-- Joint continuity of each convexified inequality constraint `(z, zRef) ↦ ineqCon idx z` on
`JointTrajSpace d N × JointTrajSpace d N`. -/
theorem continuous_convexifiedNonlinearProgram_ineqCon
    (idx : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) :
    Continuous (fun p : JointTrajSpace d N × JointTrajSpace d N ↦
      (G.convexifiedNonlinearProgram p.2).ineqCon idx p.1) := by
  have hcomp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (dc : DcFun (Set.univ : Set E)) (T : JointTrajSpace d N →L[ℝ] E)
      {g : JointTrajSpace d N × JointTrajSpace d N → ℝ}
      (_ : ∀ p, g p = -dc.convexify (T p.2) (T p.1)), Continuous g := by
    intro E _ _ dc T g hg
    rw [show g = fun p ↦ -dc.convexify (T p.2) (T p.1) from funext hg]
    exact (dc.continuous_convexify_prod.comp
      ((T.continuous.comp continuous_fst).prodMk (T.continuous.comp continuous_snd))).neg
  rcases idx with ⟨k, i⟩ | (⟨k, j⟩ | (j | j))
  · exact hcomp (G.stateConDc k i) (jointTrajStateCLM d N k.castSucc)
      fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hcomp (G.mixConDc k j) (jointTrajStagePairCLM d N k)
      fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hcomp (G.initDcSet.ineq j) (jointTrajStateCLM d N 0)
      fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hcomp (G.termDcSet.ineq j) (jointTrajStateCLM d N (Fin.last N))
      fun _ ↦ by simp [convexifiedNonlinearProgram]

/-- Convexity of the convexified objective `(G.convexifiedNonlinearProgram zRef).obj`. -/
theorem convexOn_convexifiedNonlinearProgram_obj (zRef : JointTrajSpace d N) :
    ConvexOn ℝ Set.univ (G.convexifiedNonlinearProgram zRef).obj := by
  rw [show (G.convexifiedNonlinearProgram zRef).obj =
      (fun z ↦ ∑ k : Fin N, (G.stageCostDc k).convexify (jointTrajStagePairCLM d N k zRef)
        (jointTrajStagePairCLM d N k z)) +
      (G.termCostDc.convexify (jointTrajStateCLM d N (Fin.last N) zRef) ∘
        jointTrajStateCLM d N (Fin.last N)) from
      funext fun z ↦ by simp [convexifiedNonlinearProgram_obj, OppProgram.totalCost_def]]
  refine ConvexOn.add ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    ((G.termCostDc.convexOn_convexify _).comp_linearMap
      (jointTrajStateCLM d N (Fin.last N)).toLinearMap)
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcv := ((G.stageCostDc k).convexOn_convexify
    (jointTrajStagePairCLM d N k zRef)).comp_linearMap (jointTrajStagePairCLM d N k).toLinearMap
  simpa [smul_eq_mul] using hcv.2 (mem_univ x) (mem_univ y) ha hb hab

/-- Concavity of each inequality constraint of `G.convexifiedNonlinearProgram zRef`. -/
theorem concaveOn_convexifiedNonlinearProgram_ineqCon (zRef : JointTrajSpace d N)
    (idx : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) :
    ConcaveOn ℝ Set.univ ((G.convexifiedNonlinearProgram zRef).ineqCon idx) := by
  rw [← neg_convexOn_iff]
  have hconv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (dc : DcFun (Set.univ : Set E)) (T : JointTrajSpace d N →L[ℝ] E)
      {g : JointTrajSpace d N → ℝ} (_ : ∀ w, g w = dc.convexify (T zRef) (T w)),
      ConvexOn ℝ Set.univ g := by
    intro E _ _ dc T g hg
    rw [show g = dc.convexify (T zRef) ∘ T.toLinearMap from funext hg]
    exact (dc.convexOn_convexify _).comp_linearMap T.toLinearMap
  rcases idx with ⟨k, i⟩ | (⟨k, j⟩ | (j | j))
  · exact hconv (G.stateConDc k i) (jointTrajStateCLM d N k.castSucc)
      fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hconv (G.mixConDc k j) (jointTrajStagePairCLM d N k)
      fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hconv (G.initDcSet.ineq j) (jointTrajStateCLM d N 0)
      fun _ ↦ by simp [convexifiedNonlinearProgram]
  · exact hconv (G.termDcSet.ineq j) (jointTrajStateCLM d N (Fin.last N))
      fun _ ↦ by simp [convexifiedNonlinearProgram]

/-- Fixed-point inequality evaluation agreement at `zRef = z`. -/
@[simp] theorem convexifiedNonlinearProgram_ineqCon_self (z : JointTrajSpace d N)
    (idx : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) :
    (G.convexifiedNonlinearProgram z).ineqCon idx z = G.toNonlinearProgram.ineqCon idx z := by
  rcases idx with ⟨k, i⟩ | (⟨k, j⟩ | (j | j)) <;>
    simp [convexifiedNonlinearProgram, toNonlinearProgram]

/-- Fixed-point active-set agreement at `zRef = z`. -/
@[simp] theorem convexifiedNonlinearProgram_activeSet_self (z : JointTrajSpace d N) :
    (G.convexifiedNonlinearProgram z).activeSet z = G.toNonlinearProgram.activeSet z := by
  ext idx; simp [Optimization.NonlinearProgram.mem_activeSet_iff]

/-- Fixed-point objective Fréchet derivative agreement at `zRef = z`. -/
@[simp] theorem fderiv_convexifiedNonlinearProgram_obj_self (z : JointTrajSpace d N) :
    fderiv ℝ (G.convexifiedNonlinearProgram z).obj z = fderiv ℝ G.toNonlinearProgram.obj z := by
  rw [(G.hasFDerivAt_convexifiedNonlinearProgram_obj z z).fderiv,
    (G.hasFDerivAt_toNonlinearProgram_obj z).fderiv]

/-- Fixed-point equality Fréchet derivative agreement at `zRef = z`. -/
theorem fderiv_convexifiedNonlinearProgram_eqCon_self (z : JointTrajSpace d N)
    (idx : GoppEqIdx d N ιX0Eq ιXfEq) :
    fderiv ℝ ((G.convexifiedNonlinearProgram z).eqCon idx) z =
      fderiv ℝ (G.toNonlinearProgram.eqCon idx) z := by rw [convexifiedNonlinearProgram_eqCon]

/-- Fixed-point inequality Fréchet derivative agreement at `zRef = z`. -/
@[simp] theorem fderiv_convexifiedNonlinearProgram_ineqCon_self (z : JointTrajSpace d N)
    (idx : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) :
    fderiv ℝ ((G.convexifiedNonlinearProgram z).ineqCon idx) z =
      fderiv ℝ (G.toNonlinearProgram.ineqCon idx) z := by
  rw [(G.hasFDerivAt_convexifiedNonlinearProgram_ineqCon z idx z).fderiv,
    (G.hasFDerivAt_toNonlinearProgram_ineqCon idx z).fderiv]

/-- Fixed-point KKT equivalence: `(z, μ, lam)` is a KKT point of `G.convexifiedNonlinearProgram z`
if and only if it is a KKT point of `G.toNonlinearProgram`. -/
theorem convexifiedNonlinearProgram_isKKTPoint_self_iff
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    (z : JointTrajSpace d N) (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ)
    (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ) :
    (G.convexifiedNonlinearProgram z).IsKKTPoint z μ lam ↔
      G.toNonlinearProgram.IsKKTPoint z μ lam := by
  simp [Optimization.NonlinearProgram.isKKTPoint_iff]

/-- Fixed-point LICQ equivalence between `G.convexifiedNonlinearProgram z` and
`G.toNonlinearProgram` at `z`. -/
theorem convexifiedNonlinearProgram_hasLICQ_self_iff (z : JointTrajSpace d N) :
    (G.convexifiedNonlinearProgram z).HasLICQ z ↔ G.toNonlinearProgram.HasLICQ z := by
  simp only [Optimization.NonlinearProgram.hasLICQ_iff]
  let e : GoppEqIdx d N ιX0Eq ιXfEq ⊕ {j // (G.convexifiedNonlinearProgram z).ineqCon j z = 0} ≃
      GoppEqIdx d N ιX0Eq ιXfEq ⊕ {j // G.toNonlinearProgram.ineqCon j z = 0} :=
    Equiv.sumCongr (Equiv.refl _)
      (Equiv.subtypeEquivRight fun j ↦ by rw [G.convexifiedNonlinearProgram_ineqCon_self z j])
  let g₁ := Sum.elim (fun i ↦ fderiv ℝ ((G.convexifiedNonlinearProgram z).eqCon i) z)
    (fun j : {j // (G.convexifiedNonlinearProgram z).ineqCon j z = 0} ↦
      fderiv ℝ ((G.convexifiedNonlinearProgram z).ineqCon j.1) z)
  let g₂ := Sum.elim (fun i ↦ fderiv ℝ (G.toNonlinearProgram.eqCon i) z)
    (fun j : {j // G.toNonlinearProgram.ineqCon j z = 0} ↦
      fderiv ℝ (G.toNonlinearProgram.ineqCon j.1) z)
  exact ⟨fun h ↦ by
      change LinearIndependent ℝ g₂
      rw [show g₂ = g₁ ∘ e.symm by ext k; rcases k with i | ⟨j, hj⟩ <;> simp [g₁, g₂, e]]
      exact h.comp e.symm e.symm.injective,
    fun h ↦ by
      change LinearIndependent ℝ g₁
      rw [show g₁ = g₂ ∘ e by ext k; rcases k with i | ⟨j, hj⟩ <;> simp [g₁, g₂, e]]
      exact h.comp e e.injective⟩

/-- Fixed-point MFCQ equivalence between `G.convexifiedNonlinearProgram z` and
`G.toNonlinearProgram` at `z`. -/
theorem convexifiedNonlinearProgram_hasMFCQ_self_iff (z : JointTrajSpace d N) :
    (G.convexifiedNonlinearProgram z).HasMFCQ z ↔ G.toNonlinearProgram.HasMFCQ z := by
  simp [Optimization.NonlinearProgram.hasMFCQ_iff]

end NonlinearProgramEmbedding

/-! ### 3. Refined Slater Condition, MFCQ/LICQ Bridge & KKT Necessity / Convex Sufficiency -/

section SlaterAndKKT
variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*}

/-- Inequality constraint `j` of `G` is affine and independent of the DC reference trajectory
`zRef` in `G.convexifiedNonlinearProgram zRef` (`def:slater`, `document.tex:659-661`). -/
def IsRefIndepAffineIneq (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) : Prop :=
  ∃ (L : StrongDual ℝ (JointTrajSpace d N)) (c : ℝ),
    ∀ zRef z : JointTrajSpace d N, (G.convexifiedNonlinearProgram zRef).ineqCon j z = L z + c

theorem isRefIndepAffineIneq_def (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) :
    G.IsRefIndepAffineIneq j =
      (∃ (L : StrongDual ℝ (JointTrajSpace d N)) (c : ℝ),
        ∀ zRef z : JointTrajSpace d N,
          (G.convexifiedNonlinearProgram zRef).ineqCon j z = L z + c) := by rfl

@[simp, grind =] theorem isRefIndepAffineIneq_iff
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) :
    G.IsRefIndepAffineIneq j ↔
      ∃ (L : StrongDual ℝ (JointTrajSpace d N)) (c : ℝ),
        ∀ zRef z : JointTrajSpace d N,
          (G.convexifiedNonlinearProgram zRef).ineqCon j z = L z + c := Iff.rfl

section RefIndepAffineHelpers
variable (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)

private theorem isRefIndepAffineIneq_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq) (dc : DcFun (Set.univ : Set E))
    (T : JointTrajSpace d N →L[ℝ] E)
    (hineq : ∀ zRef z, (G.convexifiedNonlinearProgram zRef).ineqCon j z =
      -dc.convexify (T zRef) (T z))
    (hf₁ : ∃ (L₁ : StrongDual ℝ E) (c₁ : ℝ), ∀ x, dc.f₁ x = L₁ x + c₁)
    (hf₂ : ∃ (L₂ : StrongDual ℝ E) (c₂ : ℝ), ∀ x, dc.f₂ x = L₂ x + c₂) :
    G.IsRefIndepAffineIneq j := by
  rcases hf₁ with ⟨L₁, c₁, h₁⟩; rcases hf₂ with ⟨L₂, c₂, h₂⟩
  have hderiv : ∀ xRef, fderiv ℝ dc.f₂ xRef = L₂ := fun _ ↦ by
    rw [show dc.f₂ = fun w ↦ L₂ w + c₂ from funext h₂]
    exact (L₂.hasStrictFDerivAt.add_const c₂).hasFDerivAt.fderiv
  refine ⟨(L₂ - L₁).comp T, c₂ - c₁, fun zRef z ↦ ?_⟩
  rw [hineq, dc.convexify_apply, h₁, h₂, hderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]; ring

/-- A stage state DC constraint with affine `f₁` and `f₂` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_state (k : Fin N) (i : ιf k)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₁ : ℝ),
      ∀ x, (G.stateConDc k i).f₁ x = L₁ x + c₁)
    (hf₂ : ∃ (L₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₂ : ℝ),
      ∀ x, (G.stateConDc k i).f₂ x = L₂ x + c₂) :
    G.IsRefIndepAffineIneq (Sum.inl ⟨k, i⟩) :=
  G.isRefIndepAffineIneq_of_comp _ _ (jointTrajStateCLM d N k.castSucc)
    (fun _ _ ↦ by simp [convexifiedNonlinearProgram]) hf₁ hf₂

/-- A mixed DC constraint with affine `f₁` and `f₂` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_mix (k : Fin N) (j : ιh k)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) (c₁ : ℝ),
      ∀ p, (G.mixConDc k j).f₁ p = L₁ p + c₁)
    (hf₂ : ∃ (L₂ : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) (c₂ : ℝ),
      ∀ p, (G.mixConDc k j).f₂ p = L₂ p + c₂) :
    G.IsRefIndepAffineIneq (Sum.inr (Sum.inl ⟨k, j⟩)) :=
  G.isRefIndepAffineIneq_of_comp _ _ (jointTrajStagePairCLM d N k)
    (fun _ _ ↦ by simp [convexifiedNonlinearProgram]) hf₁ hf₂

/-- An initial-state DC inequality with affine `f₁, f₂` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_init (j : ιX0Ineq)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₁ : ℝ),
      ∀ x, (G.initDcSet.ineq j).f₁ x = L₁ x + c₁)
    (hf₂ : ∃ (L₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₂ : ℝ),
      ∀ x, (G.initDcSet.ineq j).f₂ x = L₂ x + c₂) :
    G.IsRefIndepAffineIneq (Sum.inr (Sum.inr (Sum.inl j))) :=
  G.isRefIndepAffineIneq_of_comp _ _ (jointTrajStateCLM d N 0)
    (fun _ _ ↦ by simp [convexifiedNonlinearProgram]) hf₁ hf₂

/-- A terminal-state DC inequality with affine `f₁, f₂` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_term (j : ιXfIneq)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₁ : ℝ),
      ∀ x, (G.termDcSet.ineq j).f₁ x = L₁ x + c₁)
    (hf₂ : ∃ (L₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₂ : ℝ),
      ∀ x, (G.termDcSet.ineq j).f₂ x = L₂ x + c₂) :
    G.IsRefIndepAffineIneq (Sum.inr (Sum.inr (Sum.inr j))) :=
  G.isRefIndepAffineIneq_of_comp _ _ (jointTrajStateCLM d N (Fin.last N))
    (fun _ _ ↦ by simp [convexifiedNonlinearProgram]) hf₁ hf₂

/-- A stage state DC constraint with affine `f₁` and `f₂ = 0` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_state_of_f₂_zero (k : Fin N) (i : ιf k)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₁ : ℝ),
      ∀ x, (G.stateConDc k i).f₁ x = L₁ x + c₁)
    (hf₂ : (G.stateConDc k i).f₂ = 0) : G.IsRefIndepAffineIneq (Sum.inl ⟨k, i⟩) :=
  G.isRefIndepAffineIneq_state k i hf₁ ⟨0, 0, fun _ ↦ by simp [hf₂]⟩

/-- A mixed DC constraint with affine `f₁` and `f₂ = 0` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_mix_of_f₂_zero (k : Fin N) (j : ιh k)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))) (c₁ : ℝ),
      ∀ p, (G.mixConDc k j).f₁ p = L₁ p + c₁)
    (hf₂ : (G.mixConDc k j).f₂ = 0) : G.IsRefIndepAffineIneq (Sum.inr (Sum.inl ⟨k, j⟩)) :=
  G.isRefIndepAffineIneq_mix k j hf₁ ⟨0, 0, fun _ ↦ by simp [hf₂]⟩

/-- Initial-state DC inequality with affine `f₁` and `f₂ = 0` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_init_of_f₂_zero (j : ιX0Ineq)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₁ : ℝ),
      ∀ x, (G.initDcSet.ineq j).f₁ x = L₁ x + c₁)
    (hf₂ : (G.initDcSet.ineq j).f₂ = 0) : G.IsRefIndepAffineIneq (Sum.inr (Sum.inr (Sum.inl j))) :=
  G.isRefIndepAffineIneq_init j hf₁ ⟨0, 0, fun _ ↦ by simp [hf₂]⟩

/-- Terminal-state DC inequality with affine `f₁` and `f₂ = 0` satisfies `IsRefIndepAffineIneq`. -/
theorem isRefIndepAffineIneq_term_of_f₂_zero (j : ιXfIneq)
    (hf₁ : ∃ (L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c₁ : ℝ),
      ∀ x, (G.termDcSet.ineq j).f₁ x = L₁ x + c₁)
    (hf₂ : (G.termDcSet.ineq j).f₂ = 0) : G.IsRefIndepAffineIneq (Sum.inr (Sum.inr (Sum.inr j))) :=
  G.isRefIndepAffineIneq_term j hf₁ ⟨0, 0, fun _ ↦ by simp [hf₂]⟩

end RefIndepAffineHelpers

/-- Strong all-strict Slater constraint qualification for `G.convexifiedNonlinearProgram` at
`zRef`, strengthening `HasRefinedConvexifiedSlaterAt`. -/
def HasConvexifiedSlaterAt (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (zRef : JointTrajSpace d N) : Prop :=
  ∃ z : JointTrajSpace d N,
    (∀ i, (G.convexifiedNonlinearProgram zRef).eqCon i z = 0) ∧
    (∀ j, 0 < (G.convexifiedNonlinearProgram zRef).ineqCon j z)

theorem hasConvexifiedSlaterAt_def (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (zRef : JointTrajSpace d N) :
    G.HasConvexifiedSlaterAt zRef =
      (∃ z : JointTrajSpace d N,
        (∀ i, (G.convexifiedNonlinearProgram zRef).eqCon i z = 0) ∧
        (∀ j, 0 < (G.convexifiedNonlinearProgram zRef).ineqCon j z)) := by rfl

@[simp, grind =] theorem hasConvexifiedSlaterAt_iff
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) (zRef : JointTrajSpace d N) :
    G.HasConvexifiedSlaterAt zRef ↔
      ∃ z : JointTrajSpace d N,
        (∀ i, (G.convexifiedNonlinearProgram zRef).eqCon i z = 0) ∧
        (∀ j, 0 < (G.convexifiedNonlinearProgram zRef).ineqCon j z) := Iff.rfl

/-- Refined Slater condition (`def:slater`, `document.tex:659-661`) for the convexified
subproblem `eq:op_discretize_convexity` (`document.tex:595-603`) at reference trajectory `zRef`:
existence of a feasible trajectory at which all inequality constraints hold strictly, except for
affine inequalities independent of the reference point (`IsRefIndepAffineIneq`). -/
def HasRefinedConvexifiedSlaterAt (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (zRef : JointTrajSpace d N) : Prop :=
  ∃ z : JointTrajSpace d N,
    (G.convexifiedNonlinearProgram zRef).IsFeasible z ∧
    ∀ j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq,
      ¬ G.IsRefIndepAffineIneq j → 0 < (G.convexifiedNonlinearProgram zRef).ineqCon j z

theorem hasRefinedConvexifiedSlaterAt_def
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) (zRef : JointTrajSpace d N) :
    G.HasRefinedConvexifiedSlaterAt zRef =
      (∃ z : JointTrajSpace d N,
        (G.convexifiedNonlinearProgram zRef).IsFeasible z ∧
        ∀ j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq, ¬ G.IsRefIndepAffineIneq j →
          0 < (G.convexifiedNonlinearProgram zRef).ineqCon j z) := by rfl

@[simp, grind =] theorem hasRefinedConvexifiedSlaterAt_iff
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) (zRef : JointTrajSpace d N) :
    G.HasRefinedConvexifiedSlaterAt zRef ↔
      ∃ z : JointTrajSpace d N,
        (G.convexifiedNonlinearProgram zRef).IsFeasible z ∧
        ∀ j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq, ¬ G.IsRefIndepAffineIneq j →
          0 < (G.convexifiedNonlinearProgram zRef).ineqCon j z := Iff.rfl

/-- Strong all-strict Slater implies the refined Slater condition (`def:slater`). -/
theorem HasConvexifiedSlaterAt.hasRefinedConvexifiedSlaterAt
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} {zRef : JointTrajSpace d N}
    (h : G.HasConvexifiedSlaterAt zRef) : G.HasRefinedConvexifiedSlaterAt zRef := by
  rcases h with ⟨z, heq, hineq⟩; exact ⟨z, ⟨heq, fun j ↦ (hineq j).le⟩, fun j _ ↦ hineq j⟩

private theorem tendsto_fderiv_ray_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {z : E} (hg : DifferentiableAt ℝ g z) (v : E) :
    Tendsto (fun t : ℝ ↦ (g (z + t • v) - g z) / t) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g z v)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hg' : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  refine ((hasDerivAt_iff_tendsto_slope.1 (hg'.comp_hasDerivAt 0 hline)).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field]

private theorem convexOn_univ_le_add_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hconv : ConvexOn ℝ Set.univ g) {z : E} (hdiff : DifferentiableAt ℝ g z) (w : E) :
    g z + fderiv ℝ g z (w - z) ≤ g w := by
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1, (g (z + t • (w - z)) - g z) / t ≤ g w - g z := by
    intro t ⟨ht0, ht1⟩
    have hcomb : z + t • (w - z) = (1 - t) • z + t • w := by rw [sub_smul, one_smul, smul_sub]; abel
    have hcv := hconv.2 (mem_univ z) (mem_univ w) (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    rw [div_le_iff₀ ht0]; linarith
  have hle := le_of_tendsto (tendsto_fderiv_ray_slope hdiff (w - z)) (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht using hslope t ht)
  linarith

private theorem concaveOn_univ_sub_le_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hconc : ConcaveOn ℝ Set.univ h) {z : E} (hdiff : DifferentiableAt ℝ h z) (w : E) :
    h w - h z ≤ fderiv ℝ h z (w - z) := by
  have hle := convexOn_univ_le_add_fderiv (neg_convexOn_iff.2 hconc) hdiff.neg w
  rw [hdiff.hasFDerivAt.neg.fderiv] at hle
  simp only [Pi.neg_apply, neg_apply] at hle; linarith

private theorem convexified_eqCon_along_ray
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) {z w : JointTrajSpace d N}
    (hz : ∀ i, G.toNonlinearProgram.eqCon i z = 0) (hw : ∀ i, G.eqConCLM i w = 0)
    (t : ℝ) (i : GoppEqIdx d N ιX0Eq ιXfEq) :
    (G.convexifiedNonlinearProgram z).eqCon i (z + t • w) = 0 := by
  have h1 := G.toNonlinearProgram_eqCon_eq_affine i (z + t • w)
  have h2 := G.toNonlinearProgram_eqCon_eq_affine i z
  simp only [convexifiedNonlinearProgram_eqCon]
  rw [h1, map_add, map_smul, hw i, smul_zero, add_zero, ← h2, hz i]

private theorem eventually_ineqCon_pos_along_ray_of_pos_fderiv
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) {z v : JointTrajSpace d N}
    (hfeas : (G.convexifiedNonlinearProgram z).IsFeasible z)
    (j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq)
    (hj_dir : j ∈ (G.convexifiedNonlinearProgram z).activeSet z →
      0 < fderiv ℝ ((G.convexifiedNonlinearProgram z).ineqCon j) z v) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < (G.convexifiedNonlinearProgram z).ineqCon j (z + t • v) := by
  let P := G.convexifiedNonlinearProgram z
  have hdiff : DifferentiableAt ℝ (P.ineqCon j) z :=
    (G.hasFDerivAt_convexifiedNonlinearProgram_ineqCon z j z).differentiableAt
  by_cases hj : j ∈ P.activeSet z
  · have hj0 : P.ineqCon j z = 0 := hj
    filter_upwards [(tendsto_fderiv_ray_slope hdiff v).eventually (Ioi_mem_nhds (hj_dir hj)),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
    rwa [hj0, sub_zero, div_pos_iff_of_pos_right ht0] at ht
  · have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hdiff' : HasFDerivAt (P.ineqCon j) (fderiv ℝ (P.ineqCon j) z) (z + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
    have hcont : Tendsto (fun t : ℝ ↦ P.ineqCon j (z + t • v))
        (𝓝 (0 : ℝ)) (𝓝 (P.ineqCon j z)) := by
      simpa [Function.comp_def] using (hdiff'.comp_hasDerivAt 0 hline).continuousAt.tendsto
    exact nhdsWithin_le_nhds
      (hcont.eventually (Ioi_mem_nhds (hfeas.ineqCon_pos_of_not_mem_activeSet hj)))

private theorem eventually_feasible_along_ray_of_refinedSlater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) {z zHat v : JointTrajSpace d N}
    (hfeas : (G.convexifiedNonlinearProgram z).IsFeasible z)
    (hzHat_feas : (G.convexifiedNonlinearProgram z).IsFeasible zHat)
    (hzHat_strict : ∀ j, ¬ G.IsRefIndepAffineIneq j →
      0 < (G.convexifiedNonlinearProgram z).ineqCon j zHat)
    (hv : v ∈ (G.convexifiedNonlinearProgram z).linearizedFeasibleCone z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (G.convexifiedNonlinearProgram z).IsFeasible (z + t • (v + ε • (zHat - z))) := by
  let P := G.convexifiedNonlinearProgram z
  let vε := v + ε • (zHat - z)
  have hvε_eq : ∀ i, G.eqConCLM i vε = 0 := fun i ↦ by
    have hv_clm : G.eqConCLM i v = 0 := by
      simpa [P, fderiv_convexifiedNonlinearProgram_eqCon_self, fderiv_toNonlinearProgram_eqCon]
        using hv.1 i
    have h1 : G.eqConCLM i zHat + G.eqConConst i = 0 :=
      (G.toNonlinearProgram_eqCon_eq_affine i zHat).symm.trans (hzHat_feas.1 i)
    have h2 : G.eqConCLM i z + G.eqConConst i = 0 :=
      (G.toNonlinearProgram_eqCon_eq_affine i z).symm.trans (hfeas.1 i)
    have hdiff : G.eqConCLM i zHat - G.eqConCLM i z = 0 := by linarith
    simp only [vε, map_add, map_smul, map_sub, smul_eq_mul, hv_clm, hdiff, mul_zero, add_zero]
  have hineq_evt : ∀ j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq,
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ P.ineqCon j (z + t • vε) := by
    intro j
    by_cases haff : G.IsRefIndepAffineIneq j ∧ j ∈ P.activeSet z
    · rcases haff with ⟨⟨L, c, hLc⟩, hj_act⟩
      have hPz : ∀ w, P.ineqCon j w = L w + c := hLc z
      have hfderiv : fderiv ℝ (P.ineqCon j) z = L := by
        rw [show P.ineqCon j = fun w ↦ L w + c from funext hPz]
        exact (L.hasStrictFDerivAt.add_const c).hasFDerivAt.fderiv
      have hLv : 0 ≤ L v := hfderiv ▸ hv.2 j hj_act
      have hj0 : L z + c = 0 := by rw [← hPz]; exact hj_act
      have hjHat : 0 ≤ L zHat + c := by rw [← hPz]; exact hzHat_feas.2 j
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      have hprod : 0 ≤ t * (L v + ε * (L zHat - L z)) :=
        mul_nonneg ht.le (add_nonneg hLv (mul_nonneg hε.le (by linarith)))
      rw [hPz, map_add, map_smul, smul_eq_mul]
      dsimp only [vε]
      rw [map_add, map_smul, smul_eq_mul, map_sub]; linarith
    · refine (eventually_ineqCon_pos_along_ray_of_pos_fderiv G hfeas j fun hj_act ↦ ?_).mono
        fun _ h ↦ h.le
      have hj0 : P.ineqCon j z = 0 := hj_act
      have hbound := concaveOn_univ_sub_le_fderiv
        (G.concaveOn_convexifiedNonlinearProgram_ineqCon z j)
        (G.hasFDerivAt_convexifiedNonlinearProgram_ineqCon z j z).differentiableAt zHat
      have hpos0 : 0 < fderiv ℝ (P.ineqCon j) z (zHat - z) := by
        linarith [hzHat_strict j fun ha ↦ haff ⟨ha, hj_act⟩]
      rw [show fderiv ℝ (P.ineqCon j) z vε = fderiv ℝ (P.ineqCon j) z v +
        ε * fderiv ℝ (P.ineqCon j) z (zHat - z) by simp [vε, map_add, map_smul, smul_eq_mul]]
      exact add_pos_of_nonneg_of_pos (hv.2 j hj_act) (mul_pos hε hpos0)
  filter_upwards [Filter.eventually_all.2 hineq_evt] with t ht using
    ⟨convexified_eqCon_along_ray G hfeas.1 hvε_eq t, ht⟩

/-- **MFCQ implies Slater for the convexified subproblem**: if `z` is feasible for `G` and
satisfies `HasMFCQ` for `G.toNonlinearProgram`, then `G.HasConvexifiedSlaterAt z` holds. -/
theorem hasConvexifiedSlaterAt_of_hasMFCQ
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} {z : JointTrajSpace d N}
    (hfeas : G.toNonlinearProgram.IsFeasible z)
    (hmfcq : G.toNonlinearProgram.HasMFCQ z) : G.HasConvexifiedSlaterAt z := by
  have hfeas' : (G.convexifiedNonlinearProgram z).IsFeasible z := by
    rwa [convexifiedNonlinearProgram_isFeasible_iff, isFeasibleTrajectory_convexifyAt_self_iff,
      ← toNonlinearProgram_isFeasible_iff]
  rcases ((G.convexifiedNonlinearProgram_hasMFCQ_self_iff z).2 hmfcq).2 with ⟨v, hv_eq, hv_ineq⟩
  have hv_clm : ∀ i, G.eqConCLM i v = 0 := fun i ↦ by
    simpa [fderiv_convexifiedNonlinearProgram_eqCon_self, fderiv_toNonlinearProgram_eqCon] using
      hv_eq i
  obtain ⟨t, ht⟩ := (Filter.eventually_all.2 fun j ↦
    eventually_ineqCon_pos_along_ray_of_pos_fderiv G hfeas' j (hv_ineq j)).exists
  exact ⟨z + t • v, convexified_eqCon_along_ray G hfeas'.1 hv_clm t, ht⟩

/-- **LICQ implies Slater for the convexified subproblem**. -/
theorem hasConvexifiedSlaterAt_of_hasLICQ
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    [Finite ιX0Ineq] [Finite ιX0Eq] [Finite ιXfIneq] [Finite ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} {z : JointTrajSpace d N}
    (hfeas : G.toNonlinearProgram.IsFeasible z)
    (hlicq : G.toNonlinearProgram.HasLICQ z) : G.HasConvexifiedSlaterAt z :=
  G.hasConvexifiedSlaterAt_of_hasMFCQ hfeas hlicq.hasMFCQ

/-- **KKT necessity under the refined Slater condition** (`def:slater`, `document.tex:659-661`):
if `z` is feasible for `G`, satisfies `G.HasRefinedConvexifiedSlaterAt z`, and is a local minimizer
of `G.convexifiedNonlinearProgram z` on its feasible set, then `z` is a KKT point of
`G.toNonlinearProgram`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_convexified_refinedSlater
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} {z : JointTrajSpace d N}
    (hfeas : G.toNonlinearProgram.IsFeasible z)
    (hslater : G.HasRefinedConvexifiedSlaterAt z)
    (hmin : IsLocalMinOn (G.convexifiedNonlinearProgram z).obj
      (G.convexifiedNonlinearProgram z).feasibleSet z) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint z μ lam := by
  classical
  let P := G.convexifiedNonlinearProgram z
  have hfeas' : P.IsFeasible z := by
    rwa [convexifiedNonlinearProgram_isFeasible_iff, isFeasibleTrajectory_convexifyAt_self_iff,
      ← toNonlinearProgram_isFeasible_iff]
  rcases hslater with ⟨zHat, hzHat_feas, hzHat_strict⟩
  let v₀ : JointTrajSpace d N := zHat - z
  have hobj_nonneg : ∀ v ∈ P.linearizedFeasibleCone z, 0 ≤ fderiv ℝ P.obj z v := by
    intro v hv
    have heps : ∀ ε : ℝ, 0 < ε → 0 ≤ fderiv ℝ P.obj z v + ε * fderiv ℝ P.obj z v₀ := by
      intro ε hε
      let vε := v + ε • v₀
      have hcont : Tendsto (fun t : ℝ ↦ z + t • vε) (𝓝 (0 : ℝ)) (𝓝 z) := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const vε).const_add z).continuousAt.tendsto
      have htend : Tendsto (fun t : ℝ ↦ z + t • vε) (𝓝[>] (0 : ℝ)) (𝓝[P.feasibleSet] z) :=
        tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds,
          eventually_feasible_along_ray_of_refinedSlater G hfeas' hzHat_feas hzHat_strict hv hε⟩
      have hge : 0 ≤ fderiv ℝ P.obj z vε := by
        refine ge_of_tendsto (tendsto_fderiv_ray_slope
          (G.hasFDerivAt_convexifiedNonlinearProgram_obj z z).differentiableAt vε) ?_
        filter_upwards [htend.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
        exact div_nonneg (sub_nonneg.2 ht) ht0.le
      simpa [vε, map_add, map_smul, smul_eq_mul] using hge
    by_contra hneg; push Not at hneg
    by_cases hb : fderiv ℝ P.obj z v₀ ≤ 0
    · linarith [heps 1 zero_lt_one]
    · push Not at hb
      let ε := (-fderiv ℝ P.obj z v) / (2 * fderiv ℝ P.obj z v₀)
      have hstep := heps ε (div_pos (neg_pos.2 hneg) (mul_pos zero_lt_two hb))
      have hcalc : ε * fderiv ℝ P.obj z v₀ = (-fderiv ℝ P.obj z v) / 2 := by
        dsimp only [ε]; field_simp [hb.ne']
      linarith
  let A := {j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq // P.ineqCon j z = 0}
  let f : (GoppEqIdx d N ιX0Eq ιXfEq ⊕ GoppEqIdx d N ιX0Eq ιXfEq) ⊕ A →
      StrongDual ℝ (JointTrajSpace d N) :=
    Sum.elim (Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) z) (fun i ↦ -fderiv ℝ (P.eqCon i) z))
      (fun j ↦ fderiv ℝ (P.ineqCon j.1) z)
  obtain ⟨c, hc_nonneg, hcsum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f (fderiv ℝ P.obj z) fun v hv ↦
      hobj_nonneg v ⟨fun i ↦ by
          linarith [show 0 ≤ fderiv ℝ (P.eqCon i) z v from hv (Sum.inl (Sum.inl i)),
            show 0 ≤ -(fderiv ℝ (P.eqCon i) z v) from hv (Sum.inl (Sum.inr i))],
        fun j hj ↦ hv (Sum.inr ⟨j, hj⟩)⟩
  let μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ :=
    fun i ↦ c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))
  let lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ :=
    fun j ↦ if h : P.ineqCon j z = 0 then c (Sum.inr ⟨j, h⟩) else 0
  have hsum_lam : ∑ j : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq, lam j • fderiv ℝ (P.ineqCon j) z =
      ∑ j : A, c (Sum.inr j) • fderiv ℝ (P.ineqCon j.1) z := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ P.ineqCon j z = 0),
      show ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ P.ineqCon j z = 0),
        lam j • fderiv ℝ (P.ineqCon j) z = 0 from
        Finset.sum_eq_zero fun j hj ↦ by simp [lam, (Finset.mem_filter.1 hj).2], add_zero]
    exact (Finset.sum_subtype (Finset.univ.filter fun j ↦ P.ineqCon j z = 0)
      (fun _ ↦ by simp) _).trans (Finset.sum_congr rfl fun j _ ↦ by simp [lam, j.2])
  have hsum_eq : ∑ i : GoppEqIdx d N ιX0Eq ιXfEq, μ i • fderiv ℝ (P.eqCon i) z =
      (∑ i, c (Sum.inl (Sum.inl i)) • fderiv ℝ (P.eqCon i) z) +
      (∑ i, c (Sum.inl (Sum.inr i)) • (-fderiv ℝ (P.eqCon i) z)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [μ]; rw [sub_smul, smul_neg, sub_eq_add_neg]
  have hkktP : P.IsKKTPoint z μ lam := by
    refine ⟨hfeas', fun j ↦ by
        dsimp only [lam]; split_ifs
        · exact hc_nonneg _
        · exact le_rfl,
      fun j ↦ by dsimp only [lam]; split_ifs with h <;> simp [h], ?_⟩
    rw [sub_sub, hsum_eq, hsum_lam]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hcsum
    simpa [f] using sub_eq_zero.2 hcsum.symm
  exact ⟨μ, lam, (G.convexifiedNonlinearProgram_isKKTPoint_self_iff z μ lam).1 hkktP⟩

/-- **KKT necessity under convexified Slater**: if `z` is feasible for `G`, satisfies
`G.HasConvexifiedSlaterAt z`, and is a local minimizer of `G.convexifiedNonlinearProgram z` on its
feasible set, then `z` is a KKT point of `G.toNonlinearProgram`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_convexified_slater
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} {z : JointTrajSpace d N}
    (hfeas : G.toNonlinearProgram.IsFeasible z)
    (hslater : G.HasConvexifiedSlaterAt z)
    (hmin : IsLocalMinOn (G.convexifiedNonlinearProgram z).obj
      (G.convexifiedNonlinearProgram z).feasibleSet z) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint z μ lam :=
  G.exists_isKKTPoint_of_isLocalMinOn_convexified_refinedSlater hfeas
    hslater.hasRefinedConvexifiedSlaterAt hmin

/-- **KKT necessity for fixed points of the convexified subproblem under MFCQ** on `G`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_convexified_hasMFCQ
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} {z : JointTrajSpace d N}
    (hfeas : G.toNonlinearProgram.IsFeasible z) (hmfcq : G.toNonlinearProgram.HasMFCQ z)
    (hmin : IsLocalMinOn (G.convexifiedNonlinearProgram z).obj
      (G.convexifiedNonlinearProgram z).feasibleSet z) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint z μ lam :=
  G.exists_isKKTPoint_of_isLocalMinOn_convexified_slater hfeas
    (G.hasConvexifiedSlaterAt_of_hasMFCQ hfeas hmfcq) hmin

/-- **KKT necessity for fixed points of the convexified subproblem under LICQ** on `G`. -/
theorem exists_isKKTPoint_of_isLocalMinOn_convexified_hasLICQ
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq} {z : JointTrajSpace d N}
    (hfeas : G.toNonlinearProgram.IsFeasible z) (hlicq : G.toNonlinearProgram.HasLICQ z)
    (hmin : IsLocalMinOn (G.convexifiedNonlinearProgram z).obj
      (G.convexifiedNonlinearProgram z).feasibleSet z) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint z μ lam :=
  G.exists_isKKTPoint_of_isLocalMinOn_convexified_hasMFCQ hfeas hlicq.hasMFCQ hmin

/-- **KKT sufficiency for convex `GoppProgram`**: when `G.toNonlinearProgram.obj` is convex and
each `G.toNonlinearProgram.ineqCon j` is concave, any KKT point `z` of `G.toNonlinearProgram`
yields a globally optimal trajectory `(jointTrajState z, jointTrajControl z)` of
`G.toOppProgram`. -/
theorem isGlobalOptimalTrajectory_of_isKKTPoint_of_convex
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {z : JointTrajSpace d N} {μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ}
    {lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ}
    (hobj_conv : ConvexOn ℝ Set.univ G.toNonlinearProgram.obj)
    (hineq_conc : ∀ j, ConcaveOn ℝ Set.univ (G.toNonlinearProgram.ineqCon j))
    (hkkt : G.toNonlinearProgram.IsKKTPoint z μ lam) :
    G.toOppProgram.IsGlobalOptimalTrajectory (jointTrajState z) (jointTrajControl z) := by
  let P := G.toNonlinearProgram
  rw [OppProgram.isGlobalOptimalTrajectory_iff]
  refine ⟨(G.toNonlinearProgram_isFeasible_iff z).1 hkkt.1, fun x' u' hfeas' ↦ ?_⟩
  let z' : JointTrajSpace d N := jointTrajMk x' u'
  have hx' : jointTrajState z' = x' := by ext k i; simp [z']
  have hu' : jointTrajControl z' = u' := by ext k; exact jointTrajControl_jointTrajMk x' u' k
  have hfeas_z' : P.IsFeasible z' := (G.toNonlinearProgram_isFeasible_iff _).2 (by rwa [hx', hu'])
  have hsub_obj := convexOn_univ_le_add_fderiv hobj_conv
    (G.hasFDerivAt_toNonlinearProgram_obj z).differentiableAt z'
  have heq_zero : ∀ i, fderiv ℝ (P.eqCon i) z (z' - z) = 0 := fun i ↦ by
    rw [G.fderiv_toNonlinearProgram_eqCon i z, map_sub]
    have hz1 : P.eqCon i z' = 0 := hfeas_z'.1 i
    have hz2 : P.eqCon i z = 0 := hkkt.1.1 i
    rw [G.toNonlinearProgram_eqCon_eq_affine] at hz1 hz2; linarith
  have hineq_nonneg : ∀ j, 0 ≤ lam j * fderiv ℝ (P.ineqCon j) z (z' - z) := fun j ↦ by
    have hle := concaveOn_univ_sub_le_fderiv (hineq_conc j)
      (G.hasFDerivAt_toNonlinearProgram_ineqCon j z).differentiableAt z'
    have hmul := mul_le_mul_of_nonneg_left hle (hkkt.2.1 j)
    linarith [hkkt.compl_slackness j, mul_nonneg (hkkt.2.1 j) (hfeas_z'.2 j)]
  have hstat := congrArg (fun L : StrongDual ℝ (JointTrajSpace d N) ↦ L (z' - z)) hkkt.stationarity
  simp only [sub_apply, zero_apply, sum_apply, smul_apply, smul_eq_mul] at hstat
  have hobj_le : P.obj z ≤ P.obj z' := by
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦
        show μ i * fderiv ℝ (P.eqCon i) z (z' - z) = 0 by rw [heq_zero i, mul_zero],
      Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hineq_nonneg j]
  simpa [P, toNonlinearProgram_obj, hx', hu'] using hobj_le

/-- **KKT sufficiency when all concave DC parts vanish (`f₂ = 0`)**: when `G` is purely convex
(`f₂ = 0` on every DC objective and constraint component), any KKT point `z` of
`G.toNonlinearProgram` yields a globally optimal trajectory of `G.toOppProgram`. -/
theorem isGlobalOptimalTrajectory_of_isKKTPoint_of_f₂_zero
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {z : JointTrajSpace d N} {μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ}
    {lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ}
    (hStage : ∀ k, (G.stageCostDc k).f₂ = 0) (hTerm : G.termCostDc.f₂ = 0)
    (hState : ∀ k i, (G.stateConDc k i).f₂ = 0) (hMix : ∀ k j, (G.mixConDc k j).f₂ = 0)
    (hInit : ∀ j, (G.initDcSet.ineq j).f₂ = 0) (hFinal : ∀ j, (G.termDcSet.ineq j).f₂ = 0)
    (hkkt : G.toNonlinearProgram.IsKKTPoint z μ lam) :
    G.toOppProgram.IsGlobalOptimalTrajectory (jointTrajState z) (jointTrajControl z) := by
  refine G.isGlobalOptimalTrajectory_of_isKKTPoint_of_convex ?_ ?_ hkkt
  · rw [show G.toNonlinearProgram.obj = (G.convexifiedNonlinearProgram 0).obj by
      ext w; simp [toNonlinearProgram_obj, convexifiedNonlinearProgram_obj,
        OppProgram.totalCost_def, DcFun.val_apply, DcFun.convexify_apply, hStage, hTerm]]
    exact G.convexOn_convexifiedNonlinearProgram_obj 0
  · intro idx
    rw [show G.toNonlinearProgram.ineqCon idx = (G.convexifiedNonlinearProgram 0).ineqCon idx by
      ext w; rcases idx with ⟨k, i⟩ | (⟨k, j⟩ | (j | j)) <;>
        simp [toNonlinearProgram, convexifiedNonlinearProgram, DcFun.val_apply,
          DcFun.convexify_apply, hState, hMix, hInit, hFinal]]
    exact G.concaveOn_convexifiedNonlinearProgram_ineqCon 0 idx

end SlaterAndKKT

end GoppProgram

end Papers.arxiv_2605_19089
