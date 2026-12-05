module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089 (v2), https://arxiv.org/abs/2605.19089v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19089.CoppConvergence
public import Papers.arxiv_2605_19089.GoppConvergence
public import Papers.arxiv_2605_19089.Copp3LocalExactness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# RDDP for GOPP: Inexact Conservative DC Process, One-Step Local Exactness & Theorem 3

Formalizes v2 Section 4 (`subsec:gopp_process`, Algorithm 2 `alg:ardp_gopp`, `subsec:GOPP_KKT`,
`def:local_exactness`, `eq:KKT_approximate_reachable_set_condition`, Theorem 3 `thm:general_KKT`,
and Remarks 1–3, lines 586–695 and 1165–1181) of `arXiv:2605.19089v2` (`2026-10-30`) under standard
Lean axioms, plus the COPP3 one-step bridge and multi-dimensional affine
`HasLipschitzControlBounds`.

## Main declarations

- `Papers.arxiv_2605_19089.OppProgram.oneStepExactWithExtraStateCon_subset_backwardReachableSet`,
  `Papers.arxiv_2605_19089.HasOneStepLocalExactness`,
  `Papers.arxiv_2605_19089.HasLocalReachableExactness.hasOneStepLocalExactness`,
  `isFeasibleTrajectory_conservativeConvexifyAt_self_of_mem_backwardReachableSet`
  (in `Papers.arxiv_2605_19089`)
- `Papers.arxiv_2605_19089.IsInexactConservativeDcSequence`,
  `Papers.arxiv_2605_19089.exists_inexactConservativeDcSequence`
- `Papers.arxiv_2605_19089.thm_general_KKT_feasible`,
  `Papers.arxiv_2605_19089.thm_general_KKT_cost_le_succ`,
  `Papers.arxiv_2605_19089.thm_general_KKT_cost_tendsto`,
  `Papers.arxiv_2605_19089.thm_general_KKT_exists_clusterPt`,
  `Papers.arxiv_2605_19089.isLocalMinOn_convexified_of_mapClusterPt_inexact_refinedSlater`,
  `Papers.arxiv_2605_19089.thm_general_KKT_isKKTPoint_of_hasRefinedConvexifiedSlaterAt`,
  `Papers.arxiv_2605_19089.thm_general_KKT_of_sequence`,
  `Papers.arxiv_2605_19089.thm_general_KKT`
- `Papers.arxiv_2605_19089.thm_general_KKT_exact_reachable_set`,
  `Papers.arxiv_2605_19089.thm_general_KKT_exact_subproblems_of_oneStepLocalExact`,
  `Papers.arxiv_2605_19089.cor_general_KKT_convex_globalOptimal_via_kkt`,
  `Papers.arxiv_2605_19089.cor_general_KKT_convex_globalOptimal_of_isCOPP`,
  `Papers.arxiv_2605_19089.copp3_gopp_inexact_conservative_sequence_local_exactness`,
  `Papers.arxiv_2605_19089.hasLipschitzControlBounds_of_polyhedral_affine`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 4.1: Algorithm 2, Eqs. (21) & (22a)–(22b)
- Section 4.2: Definition `\label{def:local_exactness}`, Theorem `\label{thm:general_KKT}`
  (Parts 1–3), Remarks 1–3 (`document.tex:692-694`), and
  Appendix B proof (`document.tex:1165-1181`)

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Finset
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2605_19089

/-! ### Private Helpers -/

section Helpers

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}

private lemma jointTrajState_mk_eq (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    jointTrajState (jointTrajMk x u) = x := funext (jointTrajState_jointTrajMk x u)

private lemma jointTrajControl_mk_eq (x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    jointTrajControl (jointTrajMk x u) = u := funext (jointTrajControl_jointTrajMk x u)

private lemma isFeasible_of_isGlobalOptimal {P : OppProgram d N ιf ιh}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (h : P.IsGlobalOptimalTrajectory x u) : P.IsFeasibleTrajectory x u :=
  ((P.isGlobalOptimalTrajectory_iff x u).1 h).1

private lemma totalCost_le_of_isGlobalOptimal {P : OppProgram d N ιf ιh}
    {x x' : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u u' : Fin N → ℝ}
    (h : P.IsGlobalOptimalTrajectory x u) (hf : P.IsFeasibleTrajectory x' u') :
    P.totalCost x u ≤ P.totalCost x' u' := ((P.isGlobalOptimalTrajectory_iff x u).1 h).2 x' u' hf

private lemma exists_le_on_compact {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Continuous f) : ∃ M : ℝ, ∀ x ∈ K, M ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  · rcases hK.exists_isMinOn hne hf.continuousOn with ⟨m, _, hm⟩
    exact ⟨f m, fun _ hx ↦ hm hx⟩

private lemma cutApproxValue_withExtraStateCon_le_tailCost {ιr₀ : Fin N → Type*}
    {P : OppProgram d N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {r : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ} {C_V : Fin (N + 1) → ℝ}
    {C : RddpCutPass d N} (hcut : IsBoundedSubgradCutPass (P.withExtraStateCon r) C_V C) :
    ∀ k : Fin (N + 1), (∃ M, ∀ z ∈ (P.withExtraStateCon r).backwardReachableSet k,
        M ≤ C.cutApproxValue (P.withExtraStateCon r) k z) ∧
      (∀ x u, (P.withExtraStateCon r).IsTailFeasibleFrom (k : ℕ) x u →
        C.cutApproxValue (P.withExtraStateCon r) k (x k) ≤
          (P.withExtraStateCon r).tailCost (k : ℕ) x u) := by
  let Pc := P.withExtraStateCon r
  let Q : Fin (N + 1) → Prop := fun k ↦ (∃ M, ∀ z ∈ Pc.backwardReachableSet k,
    M ≤ C.cutApproxValue Pc k z) ∧ (∀ x u, Pc.IsTailFeasibleFrom (k : ℕ) x u →
      C.cutApproxValue Pc k (x k) ≤ Pc.tailCost (k : ℕ) x u)
  suffices h : ∀ s : ℕ, s ≤ N → Q ⟨N - s, by omega⟩ from fun k ↦
    (Fin.ext (by dsimp; omega) : (⟨N - (N - (k : ℕ)), by omega⟩ : Fin (N + 1)) = k) ▸
      h (N - (k : ℕ)) (Nat.sub_le N k)
  intro s; induction s with
  | zero =>
      intro _; refine (Fin.ext (by simp) : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N) ▸ ?_
      obtain ⟨Mt, hMt⟩ := exists_le_on_compact hsm.termSet_compact
        (continuous_iff_continuousAt.2 fun x ↦ (hsm.termCost_locLip x).continuousAt)
      refine ⟨⟨Mt, fun z hz ↦ ?_⟩, fun x u _ ↦ ?_⟩
      · rw [C.cutApproxValue_last Pc z, OppProgram.withExtraStateCon_termCost]
        rw [OppProgram.backwardReachableSet_last, OppProgram.withExtraStateCon_termSet] at hz
        exact hMt z hz
      · rw [C.cutApproxValue_last Pc (x (Fin.last N)), Fin.val_last, Pc.tailCost_last]
  | succ s ih =>
      intro hs; let k : Fin N := ⟨N - (s + 1), by omega⟩
      rcases ((Fin.ext (by dsimp [k]; omega) : k.succ = ⟨N - s, by omega⟩) ▸ ih (by omega) :
        Q k.succ) with ⟨⟨Ms, hMs⟩, ih_tail⟩
      obtain ⟨Mk, hMk⟩ := exists_le_on_compact (hsm.stageSet_compact k)
        (continuous_iff_continuousAt.2 fun p ↦ (hsm.stageCost_locLip k p).continuousAt)
      have hbdd : ∀ z ∈ Pc.backwardReachableSet k.castSucc, BddBelow ((fun u ↦ Pc.stageCost k z u +
          C.cutApproxValue Pc k.succ (Pc.dynMat k z + u • Pc.dynVec k)) ''
          Pc.admissibleControlSet k z) := fun z hz ↦ ⟨Mk + Ms, by
        rintro _ ⟨u, hu, rfl⟩
        have hs' := ((Pc.mem_backwardReachableSet_castSucc_iff k z).1 hz).1
        have hm' := Pc.mem_admissibleControlSet_iff.1 hu
        rw [OppProgram.withExtraStateCon_stageCost]
        exact add_le_add (hMk (z, u) ⟨fun i ↦ by
            simpa only [Pc, OppProgram.withExtraStateCon_stateCon_inl] using hs' (Sum.inl i),
          fun j ↦ by simpa only [Pc, OppProgram.withExtraStateCon_mixCon] using hm'.1 j⟩)
          (hMs _ hm'.2)⟩
      let xi₀ := (C.sampleSet_nonempty k).choose
      obtain ⟨Mr, hMr⟩ := exists_le_on_compact (isCompact_backwardReachableSet hsm k.castSucc)
        ((continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)) :
          Continuous fun z ↦ C.oneStepApproxValue Pc k xi₀ + ⟪C.cutSlope k xi₀, z - xi₀⟫_ℝ))
      have hk_cs : (⟨N - (s + 1), by omega⟩ : Fin (N + 1)) = k.castSucc := rfl
      rw [hk_cs]
      refine ⟨⟨Mr, fun z hz ↦ (hMr z (P.backwardReachableSet_subset r k.castSucc hz)).trans (by
          rw [C.cutApproxValue_castSucc Pc k z]
          exact Finset.le_sup' (fun xi ↦ C.oneStepApproxValue Pc k xi + ⟪C.cutSlope k xi, z - xi⟫_ℝ)
            (C.sampleSet_nonempty k).choose_spec)⟩, fun x u htail ↦ ?_⟩
      have hx_mem : x k.castSucc ∈ Pc.backwardReachableSet k.castSucc :=
        Pc.mem_backwardReachableSet_iff.2 ⟨x, u, rfl, htail⟩
      rcases (Pc.isTailFeasibleFrom_iff _ _ _).1 htail with ⟨hd, _, hm, _⟩
      have htail_s : Pc.IsTailFeasibleFrom (k.succ : ℕ) x u := by
        simpa only [Fin.val_castSucc, Fin.val_succ] using htail.step_of_lt
      have hcut_le : C.cutApproxValue Pc k.castSucc (x k.castSucc) ≤
          C.oneStepApproxValue Pc k (x k.castSucc) := by
        rw [C.cutApproxValue_castSucc Pc k, Finset.sup'_le_iff]
        exact fun xi hxi ↦ ((isBoundedSubgradCutPass_iff.1 hcut).2 k xi hxi).2
          (x k.castSucc) hx_mem
      have hone_le : C.oneStepApproxValue Pc k (x k.castSucc) ≤
          Pc.stageCost k (x k.castSucc) (u k) + C.cutApproxValue Pc k.succ (x k.succ) := by
        rw [C.oneStepApproxValue_def, hd k (by simp)]
        refine csInf_le (hbdd (x k.castSucc) hx_mem) ⟨u k, Pc.mem_admissibleControlSet_iff.2
          ⟨hm k (by simp), ?_⟩, rfl⟩
        rw [← hd k (by simp)]
        exact Pc.mem_backwardReachableSet_iff.2 ⟨x, u, rfl, htail_s⟩
      have hsp := Pc.tailCost_succ_of_lt k.isLt x u
      have iht := ih_tail x u htail_s
      simp only [Fin.eta, Fin.val_castSucc, Fin.val_succ] at hsp iht ⊢
      linarith [hcut_le, hone_le, iht, hsp]

private lemma exists_cutPass_ddpGap_le_or_optimal {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hlip : HasLipschitzControlBounds P) {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    {u0 : Fin N → ℝ} (hfeas0 : P.IsFeasibleTrajectory x0 u0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C x' u', IsClarkeCutPass P C ∧ P.IsFeasibleTrajectory x' u' ∧
      (IsForwardTrialPass P C x' u' ∨ P.IsGlobalOptimalTrajectory x' u') ∧
      ddpGap P C x' u' ≤ ε ∧ P.totalCost x' u' ≤ P.totalCost x0 u0 := by
  have hsm := hcopp.toHasSmoothCompactAssumptions
  rcases exists_rddpCoppSequence_of_isCOPP hcopp hlip with ⟨cutSeq, xSeq, uSeq, hrddp⟩
  rcases hrddp.isRddpCoppSubgradSequence hcopp hlip with ⟨_, hsub⟩
  rcases isRddpCoppSubgradSequence_iff.1 hsub with ⟨_, hcut, _, _, hfwd, _⟩
  rcases thm_adrp_optimal_of_subgrad hcopp hsub with ⟨hgap, _, hmore, _, _, _⟩
  by_cases hopt0 : P.totalCost x0 u0 = P.optimalValue
  · have hg := (totalCost_eq_optimalValue_iff_isGlobalOptimalTrajectory hsm hfeas0).1 hopt0
    rcases (Metric.tendsto_atTop.1 (hmore x0 u0 hg)) ε hε with ⟨p, hp⟩
    have hd := hp p le_rfl; rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (ddpGap_nonneg_of_isFeasibleTrajectory_of_subgrad hcopp (hcut p) hfeas0)] at hd
    exact ⟨cutSeq p, x0, u0, (isRddpCoppSequence_iff.1 hrddp).1 p, hfeas0, Or.inr hg, hd.le, le_rfl⟩
  · have hlt := lt_of_le_of_ne (optimalValue_le_totalCost hsm hfeas0) (Ne.symm hopt0)
    rcases (Metric.tendsto_atTop.1 hgap) (min ε (P.totalCost x0 u0 - P.optimalValue))
        (lt_min hε (sub_pos.2 hlt)) with ⟨p, hp⟩
    have hd := hp p le_rfl; rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (ddpGap_nonneg_of_forwardTrialPass_of_subgrad (hcut p) (hfwd p))] at hd
    exact ⟨cutSeq p, xSeq p, uSeq p, (isRddpCoppSequence_iff.1 hrddp).1 p,
      (hfwd p).isFeasibleTrajectory, Or.inl (hfwd p), hd.le.trans (min_le_left _ _),
      by linarith [(thm_near_optimality_gap_of_subgrad hcopp (hcut p) (hfwd p)).2,
        hd.le.trans (min_le_right ε (P.totalCost x0 u0 - P.optimalValue))]⟩

private lemma exists_pos_strictMono_tendsto_of_mapClusterPt {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {u : ℕ → X} {x : X} (hacc : MapClusterPt x atTop u) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ (∀ j, 1 ≤ α j) ∧ Tendsto (u ∘ α) atTop (𝓝 x) := by
  rcases hacc.tendsto_subseq with ⟨ψ, hψ, htend⟩
  exact ⟨fun j ↦ ψ (j + 1), hψ.comp (fun _ _ h ↦ Nat.add_lt_add_right h 1),
    fun j ↦ (Nat.succ_le_succ (Nat.zero_le j)).trans (hψ.id_le (j + 1)),
    htend.comp (tendsto_add_atTop_nat 1)⟩

private lemma mem_of_mapClusterPt_of_isClosed {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsClosed K) {u : ℕ → X} (hu : ∀ q ≥ 1, u q ∈ K)
    {z : X} (hacc : MapClusterPt z atTop u) : z ∈ K :=
  let ⟨_, _, hpos, ht⟩ := exists_pos_strictMono_tendsto_of_mapClusterPt hacc
  hK.mem_of_tendsto ht (Filter.Eventually.of_forall fun j ↦ hu _ (hpos j))

private lemma exists_totalCost_tendsto_of_succ_le
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} (hG : IsGOPP G)
    (hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q))
    (hcost : ∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q)) : ∃ L : ℝ,
    Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1))) atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun q ↦ hcost (q + 1) (by omega))
    ⟨G.toOppProgram.optimalValue, by
      rintro _ ⟨q, rfl⟩; exact optimalValue_le_totalCost (isGOPP_iff.1 hG) (hfeas (q +
        1) (by omega))⟩⟩

private lemma toNonlinearProgram_isFeasible_of_mapClusterPt
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q))
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) :
    G.toNonlinearProgram.IsFeasible zStar :=
  (G.toNonlinearProgram_isFeasible_iff zStar).2 <| (G.toOppProgram.mem_feasibleSetJoint_iff).1 <|
    mem_of_mapClusterPt_of_isClosed (isCompact_feasibleSetJoint (isGOPP_iff.1 hG)).isClosed
      (fun q hq ↦ by
        rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
        exact hfeas q hq) hacc

private lemma continuous_convexified_obj_prod
    (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq) : Continuous
    (fun p : JointTrajSpace d N × JointTrajSpace d N ↦ (G.convexifiedNonlinearProgram p.2).obj p.1)
      := by
  simpa only [GoppProgram.convexifiedNonlinearProgram_obj] using G.continuous_convexifyAt_totalCost

private lemma tendsto_convex_segment_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w zHat : E) : Tendsto (fun t : ℝ ↦ (1 - t) • w + t • zHat) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
  have hc : Continuous (fun t : ℝ ↦ (1 - t) • w + t • zHat) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private lemma exists_cluster_pair_obj_eq_inexact
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q))
    (hstep_le : ∀ q ≥ 1, (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q))
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) :
    zStar ∈ G.toOppProgram.feasibleSetJoint ∧ ∃ (zNext : JointTrajSpace d N) (r : ℕ → ℕ),
      StrictMono r ∧ (∀ j, 1 ≤ r j) ∧
      Tendsto (fun j ↦ jointTrajMk (xSeq (r j)) (uSeq (r j))) atTop (𝓝 zStar) ∧
      Tendsto (fun j ↦ jointTrajMk (xSeq (r j + 1)) (uSeq (r j + 1))) atTop (𝓝 zNext) ∧
      (G.convexifiedNonlinearProgram zStar).obj zNext =
        (G.convexifiedNonlinearProgram zStar).obj zStar := by
  let zSeq : ℕ → JointTrajSpace d N := fun q ↦ jointTrajMk (xSeq q) (uSeq q)
  have hz_mem : ∀ q ≥ 1, zSeq q ∈ G.toOppProgram.feasibleSetJoint := fun q hq ↦ by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact hfeas q hq
  have hcpt := isCompact_feasibleSetJoint (isGOPP_iff.1 hG)
  have hzStar_mem := mem_of_mapClusterPt_of_isClosed hcpt.isClosed hz_mem hacc
  rcases exists_pos_strictMono_tendsto_of_mapClusterPt hacc with ⟨α, hα, hα_pos, hα_tend⟩
  rcases hcpt.tendsto_subseq (fun j ↦ hz_mem (α j + 1) (by omega)) with ⟨zNext, _, ψ, hψ, hψ_tend⟩
  let r : ℕ → ℕ := α ∘ ψ; have hr_mono : StrictMono r := hα.comp hψ
  have hr_pos : ∀ j, 1 ≤ r j := fun j ↦ hα_pos (ψ j)
  have hr_tend : Tendsto (fun j ↦ zSeq (r j)) atTop (𝓝 zStar) := hα_tend.comp hψ.tendsto_atTop
  let c : ℕ → ℝ := fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1))
  let L : ℝ := G.toOppProgram.totalCost (jointTrajState zStar) (jointTrajControl zStar)
  have hL : (G.convexifiedNonlinearProgram zStar).obj zStar = L := by
    simp [GoppProgram.convexifiedNonlinearProgram_obj, GoppProgram.totalCost_convexifyAt_self, L]
  have hc_sub : Tendsto (c ∘ fun j ↦ r j - 1) atTop (𝓝 L) := by
    rw [← hL]
    refine (((continuous_convexified_obj_prod G).comp
      (continuous_id.prodMk continuous_id) |>.tendsto zStar).comp hr_tend).congr fun j ↦ ?_
    simp only [Function.comp_apply, id_eq, c, Nat.sub_add_cancel (hr_pos j), zSeq,
      GoppProgram.convexifiedNonlinearProgram_obj, GoppProgram.totalCost_convexifyAt_self,
      jointTrajState_mk_eq, jointTrajControl_mk_eq]
  have hpred : Tendsto (fun j ↦ r j - 1) atTop atTop := tendsto_atTop_mono
    (fun j ↦ Nat.sub_le_sub_right (hr_mono.id_le j) 1)
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1) fun b ↦ ⟨b +
      1, by simp⟩)
  obtain ⟨_, hc_tend⟩ := exists_totalCost_tendsto_of_succ_le hG hfeas fun q hq ↦
    (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans (hstep_le q hq)
  have hmid : Tendsto (fun j ↦
      (G.convexifyAt (xSeq (r j)) (uSeq (r j))).totalCost (xSeq (r j + 1)) (uSeq (r j + 1)))
      atTop (𝓝 ((G.convexifiedNonlinearProgram zStar).obj zNext)) :=
    (((continuous_convexified_obj_prod G).tendsto (zNext, zStar)).comp
      (hψ_tend.prodMk_nhds hr_tend)).congr fun j ↦ by
      simp only [Function.comp_apply, GoppProgram.convexifiedNonlinearProgram_obj, zSeq, r,
        jointTrajState_mk_eq, jointTrajControl_mk_eq]
  have hle1 : L ≤ (G.convexifiedNonlinearProgram zStar).obj zNext := le_of_tendsto_of_tendsto
    ((tendsto_nhds_unique (hc_tend.comp hpred) hc_sub) ▸ hc_tend.comp hr_mono.tendsto_atTop) hmid
    (Filter.Eventually.of_forall fun j ↦ G.totalCost_toOppProgram_le_convexifyAt _ _ _ _)
  have hle2 : (G.convexifiedNonlinearProgram zStar).obj zNext ≤ L := le_of_tendsto_of_tendsto
    hmid hc_sub (Filter.Eventually.of_forall fun j ↦ by
      simpa only [Function.comp_apply, c, Nat.sub_add_cancel (hr_pos j)] using
        hstep_le (r j) (hr_pos j))
  exact ⟨hzStar_mem, zNext, r, hr_mono, hr_pos, hr_tend, hψ_tend, by linarith [hle1, hle2, hL]⟩

private lemma tendsto_ray_slope_inexact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {z : E} (hg : DifferentiableAt ℝ g z) (v : E) :
    Tendsto (fun t : ℝ ↦ (g (z + t • v) - g z) / t) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g z v)) := by
  have hl : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hg' : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  refine ((hasDerivAt_iff_tendsto_slope.1 (hg'.comp_hasDerivAt 0 hl)).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _; simp [slope_def_field]

private lemma dcFun_convexify_eq_val_of_f₂_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : DcFun (Set.univ : Set E)} (hd : d.f₂ = 0) (xRef x : E) : d.convexify xRef x = d.val x := by
  have h0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) xRef = 0 := (hasFDerivAt_const (0 : ℝ) xRef).fderiv
  rw [DcFun.convexify_apply, DcFun.val_apply, hd]
  change d.f₁ x - ((0 : ℝ) + fderiv ℝ (fun _ : E ↦ (0 : ℝ)) xRef (x - xRef)) = d.f₁ x - (0 : ℝ)
  rw [h0, zero_apply, add_zero]

private lemma obj_le_of_eventually_convexifyAt_feasible_of_oneStep
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ} {eps : ℕ → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar zNext wt : JointTrajSpace d N} {r : ℕ → ℕ} {δ : ℝ} (heps_tend : Tendsto eps atTop (𝓝 0))
    (hnear_opt : ∀ q (w : JointTrajSpace d N),
      (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
        (jointTrajState w) (jointTrajControl w) →
      (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        (G.convexifyAt (xSeq q) (uSeq q)).totalCost (jointTrajState w) (jointTrajControl w) + eps q)
    (hloc : ∀ q ≥ 1, ∀ k : Fin N,
      (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k.castSucc ∩
          Metric.ball (xSeq q k.castSucc) δ =
        (G.convexifyAt (xSeq q) (uSeq q)).oneStepExactWithExtraStateCon (rCon q) k ∩
          Metric.ball (xSeq q k.castSucc) δ)
    (hδ : 0 < δ) (hr_mono : StrictMono r) (hr_pos : ∀ j, 1 ≤ r j)
    (hr_tend : Tendsto (fun j ↦ jointTrajMk (xSeq (r j)) (uSeq (r j))) atTop (𝓝 zStar))
    (hr_next_tend : Tendsto (fun j ↦ jointTrajMk (xSeq (r j + 1)) (uSeq (r j + 1))) atTop (𝓝 zNext))
    (hobj_eq : (G.convexifiedNonlinearProgram zStar).obj zNext =
      (G.convexifiedNonlinearProgram zStar).obj zStar) (hwt_ball : wt ∈ Metric.ball zStar (δ / 2))
    (hwt_ev : ∀ᶠ j in atTop, wt ∈ (G.convexifyAt (xSeq (r j)) (uSeq (r j))).feasibleSetJoint) :
    (G.convexifiedNonlinearProgram zStar).obj zStar ≤
      (G.convexifiedNonlinearProgram zStar).obj wt := by
  rw [← hobj_eq]
  refine le_of_tendsto_of_tendsto
    (((continuous_convexified_obj_prod G).tendsto (zNext, zStar)).comp
      (hr_next_tend.prodMk_nhds hr_tend))
    (by simpa only [add_zero] using ((((continuous_convexified_obj_prod G).tendsto (wt, zStar)).comp
      (tendsto_const_nhds.prodMk_nhds hr_tend)).add (heps_tend.comp hr_mono.tendsto_atTop))) ?_
  filter_upwards [hwt_ev,
    hr_tend.eventually (Metric.ball_mem_nhds zStar (half_pos hδ))] with j hw hn
  have hwt_near : wt ∈ Metric.ball (jointTrajMk (xSeq (r j)) (uSeq (r j))) δ := by
    rw [Metric.mem_ball]; linarith [dist_triangle wt zStar (jointTrajMk (xSeq (r j)) (uSeq (r j))),
      dist_comm zStar (jointTrajMk (xSeq (r j)) (uSeq (r j))),
      Metric.mem_ball.1 hwt_ball, Metric.mem_ball.1 hn]
  have hball_eq := withExtraStateCon_feasibleSetJoint_inter_ball_eq_of_oneStep
    (G.convexifyAt (xSeq (r j)) (uSeq (r j))) (rCon (r j)) (jointTrajMk (xSeq (r j)) (uSeq (r j)))
    δ fun k ↦ by
      have hk := hloc (r j) (hr_pos j) k; rw [G.conservativeConvexifyAt_def] at hk
      simpa only [jointTrajState_jointTrajMk] using ((G.convexifyAt (xSeq (r j))
        (uSeq (r j))).withExtraStateCon_backwardReachableSet_inter_ball_eq_oneStep_iff
          (rCon (r j)) k (xSeq (r j) k.castSucc) δ).1 hk
  have hmem' : wt ∈ (G.conservativeConvexifyAt (xSeq (r j)) (uSeq (r j))
      (rCon (r j))).feasibleSetJoint ∩ Metric.ball (jointTrajMk (xSeq (r j)) (uSeq (r j))) δ := by
    rw [G.conservativeConvexifyAt_def, hball_eq]; exact ⟨hw, hwt_near⟩
  simpa only [Function.comp_apply, GoppProgram.convexifiedNonlinearProgram_obj,
    jointTrajState_mk_eq, jointTrajControl_mk_eq] using
    hnear_opt (r j) wt ((OppProgram.mem_feasibleSetJoint_iff _).1 hmem'.1)

end Helpers

/-! ### 1. One-Step Local Exactness (`def:local_exactness`) -/

section OneStepLocalExactness

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}

/-- Every state in `P.oneStepExactWithExtraStateCon rCon k` belongs to `P.backwardReachableSet
k.castSucc` (`def:local_exactness`, `document.tex:665-668`). -/
theorem OppProgram.oneStepExactWithExtraStateCon_subset_backwardReachableSet {ιr₀ : Fin N → Type*}
    (P : OppProgram d N ιf ιh) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ)
    (k : Fin N) : P.oneStepExactWithExtraStateCon rCon k ⊆ P.backwardReachableSet k.castSucc := by
  intro x hx; rcases (P.mem_oneStepExactWithExtraStateCon_iff rCon).1 hx with ⟨hs, u, hm, hsucc⟩
  exact (P.mem_backwardReachableSet_castSucc_iff k x).2
    ⟨hs, u, P.mem_admissibleControlSet_iff.2 ⟨hm, P.backwardReachableSet_subset rCon k.succ hsucc⟩⟩

/-- Uniform one-step local exactness (`def:local_exactness`, `document.tex:669-672`). -/
def HasOneStepLocalExactness (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) : Prop :=
  ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin N,
    (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k.castSucc ∩
        Metric.ball (xSeq q k.castSucc) δ =
      (G.convexifyAt (xSeq q) (uSeq q)).oneStepExactWithExtraStateCon (rCon q) k ∩
        Metric.ball (xSeq q k.castSucc) δ

theorem hasOneStepLocalExactness_def (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ)
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ) :
    HasOneStepLocalExactness G rCon xSeq uSeq = (∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin N,
      (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k.castSucc ∩
          Metric.ball (xSeq q k.castSucc) δ =
        (G.convexifyAt (xSeq q) (uSeq q)).oneStepExactWithExtraStateCon (rCon q) k ∩
          Metric.ball (xSeq q k.castSucc) δ) := by
  rfl

@[simp, grind =] theorem hasOneStepLocalExactness_iff
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ} :
    HasOneStepLocalExactness G rCon xSeq uSeq ↔ ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin N,
      (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k.castSucc ∩
          Metric.ball (xSeq q k.castSucc) δ =
        (G.convexifyAt (xSeq q) (uSeq q)).oneStepExactWithExtraStateCon (rCon q) k ∩
          Metric.ball (xSeq q k.castSucc) δ := Iff.rfl

/-- Multi-step `HasLocalReachableExactness` implies `HasOneStepLocalExactness`. -/
theorem HasLocalReachableExactness.hasOneStepLocalExactness
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (h : HasLocalReachableExactness G rCon xSeq uSeq)
      : HasOneStepLocalExactness G rCon xSeq uSeq := by
  rcases (hasLocalReachableExactness_iff).1 h with ⟨δ, hδ, hloc⟩
  refine ⟨δ, hδ, fun q hq k ↦ ?_⟩; let P := G.convexifyAt (xSeq q) (uSeq q)
  rw [G.conservativeConvexifyAt_def,
    P.withExtraStateCon_backwardReachableSet_inter_ball_eq_oneStep_iff]
  intro x hx
  have hx' : x ∈ P.backwardReachableSet k.castSucc ∩ Metric.ball (xSeq q k.castSucc) δ :=
    ⟨P.oneStepExactWithExtraStateCon_subset_backwardReachableSet (rCon q) k hx.1, hx.2⟩
  rw [← hloc q hq k.castSucc, G.conservativeConvexifyAt_def] at hx'; exact hx'.1

/-- Eq. (21) (`document.tex:625-627, 1166`): a GOPP-feasible trajectory lying in all conservative
backward reachable sets is feasible for `G.conservativeConvexifyAt x u r`. -/
theorem isFeasibleTrajectory_conservativeConvexifyAt_self_of_mem_backwardReachableSet
    {ιr₀ : Fin N → Type*} {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    {r : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ}
    (hfeas : G.toOppProgram.IsFeasibleTrajectory x u)
    (hmem : ∀ k : Fin N,
      x k.castSucc ∈ (G.conservativeConvexifyAt x u r).backwardReachableSet k.castSucc) :
    (G.conservativeConvexifyAt x u r).IsFeasibleTrajectory x u := by
  rw [G.conservativeConvexifyAt_def, OppProgram.isFeasibleTrajectory_withExtraStateCon_iff]
  refine ⟨(G.isFeasibleTrajectory_convexifyAt_self_iff x u).2 hfeas, fun k i ↦ ?_⟩
  have hk := ((G.conservativeConvexifyAt x u r).mem_backwardReachableSet_castSucc_iff k
    (x k.castSucc)).1 (hmem k)
  simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_stateCon_inr] using
    hk.1 (Sum.inr i)

end OneStepLocalExactness

/-! ### 2. Inexact Conservative DC Sequence (Section 4.1, Algorithm 2, Eqs. 21 & 22) -/

section InexactSequence

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}

/-- Predicate characterizing an iterate sequence `(cutSeq, xSeq, uSeq)` of Algorithm 2
(`alg:ardp_gopp`, Eqs. 21 & 22a–22b) with conservative reachable sets and tolerances `eps`. -/
def IsInexactConservativeDcSequence (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ) (eps : ℕ → ℝ)
    (cutSeq : ℕ → RddpCutPass d N) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) : Prop :=
  (∀ q, ∃ C_V, IsBoundedSubgradCutPass (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)) C_V
    (cutSeq q)) ∧
  (∀ q, IsForwardTrialPass (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)) (cutSeq q)
      (xSeq (q + 1)) (uSeq (q + 1)) ∨
    (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsGlobalOptimalTrajectory
      (xSeq (q + 1)) (uSeq (q + 1))) ∧
  (∀ q ≥ 1, ∀ k : Fin (N + 1),
    xSeq q k ∈ (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k) ∧
  (∀ q, ddpGap (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q))
    (cutSeq q) (xSeq (q + 1)) (uSeq (q + 1)) ≤ eps q) ∧
  (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).totalCost
      (xSeq (q + 1)) (uSeq (q + 1)) ≤
    (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).totalCost (xSeq q) (uSeq q))

theorem isInexactConservativeDcSequence_def (G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq)
    (rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ) (eps : ℕ → ℝ)
    (cutSeq : ℕ → RddpCutPass d N) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (uSeq : ℕ → Fin N → ℝ) : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq =
      ((∀ q, ∃ C_V, IsBoundedSubgradCutPass (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q))
        C_V (cutSeq q)) ∧
      (∀ q, IsForwardTrialPass (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)) (cutSeq q)
          (xSeq (q + 1)) (uSeq (q + 1)) ∨
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsGlobalOptimalTrajectory
          (xSeq (q + 1)) (uSeq (q + 1))) ∧
      (∀ q ≥ 1, ∀ k : Fin (N + 1),
        xSeq q k ∈ (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k) ∧
      (∀ q, ddpGap (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q))
        (cutSeq q) (xSeq (q + 1)) (uSeq (q + 1)) ≤ eps q) ∧
      (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).totalCost
          (xSeq (q + 1)) (uSeq (q + 1)) ≤
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).totalCost (xSeq q) (uSeq q))) := by
  rfl

@[simp, grind =] theorem isInexactConservativeDcSequence_iff
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ} {eps : ℕ → ℝ}
    {cutSeq : ℕ → RddpCutPass d N} {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    {uSeq : ℕ → Fin N → ℝ} : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq ↔
      (∀ q, ∃ C_V, IsBoundedSubgradCutPass (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q))
        C_V (cutSeq q)) ∧
      (∀ q, IsForwardTrialPass (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)) (cutSeq q)
          (xSeq (q + 1)) (uSeq (q + 1)) ∨
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsGlobalOptimalTrajectory
          (xSeq (q + 1)) (uSeq (q + 1))) ∧
      (∀ q ≥ 1, ∀ k : Fin (N + 1),
        xSeq q k ∈ (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k) ∧
      (∀ q, ddpGap (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q))
        (cutSeq q) (xSeq (q + 1)) (uSeq (q + 1)) ≤ eps q) ∧
      (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).totalCost
          (xSeq (q + 1)) (uSeq (q + 1)) ≤
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).totalCost (xSeq q) (uSeq q)) :=
          Iff.rfl

/-- Constructive well-definedness of Algorithm 2 (`alg:ardp_gopp`). -/
theorem exists_inexactConservativeDcSequence {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u0 : Fin N → ℝ}
    (rConFn : ∀ q, (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ) →
      (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr q k → ℝ) {eps : ℕ → ℝ} (hG : IsGOPP G)
    (hr_conv : ∀ q xRef uRef (k : Fin N) (i : ιr q k),
      ConvexOn ℝ Set.univ (fun z ↦ rConFn q xRef uRef k z i))
    (hr_lip : ∀ q xRef uRef (k : Fin N) (i : ιr q k) (x : EuclideanSpace ℝ (Fin d)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rConFn q xRef uRef k z i) x)
    (hlip_sub : ∀ q xRef uRef,
      (∃ x u, (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).IsFeasibleTrajectory x u) →
      HasLipschitzControlBounds (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)))
    (hfeas0 : ∃ x u, (G.conservativeConvexifyAt x0 u0 (rConFn 0 x0 u0)).IsFeasibleTrajectory x u)
    (hreq21 : ∀ q ≥ 1, ∀ xRef uRef, G.toOppProgram.IsFeasibleTrajectory xRef uRef →
      ∀ k : Fin (N + 1),
      xRef k ∈ (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).backwardReachableSet k)
    (heps : ∀ q, 0 < eps q) :
    ∃ (cutSeq : ℕ → RddpCutPass d N) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
      (uSeq : ℕ → Fin N → ℝ), xSeq 0 = x0 ∧ uSeq 0 = u0 ∧
      IsInexactConservativeDcSequence G (fun q ↦ rConFn q (xSeq q) (uSeq q)) eps cutSeq xSeq uSeq ∧
      ∀ q : ℕ, IsClarkeCutPass
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rConFn q (xSeq q) (uSeq q))) (cutSeq q) := by
  let State : ℕ → Type _ := fun q ↦ { p : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) //
    (1 ≤ q → G.toOppProgram.IsFeasibleTrajectory p.1 p.2 ∧ ∀ k : Fin (N + 1),
      p.1 k ∈ (G.conservativeConvexifyAt p.1 p.2 (rConFn q p.1 p.2)).backwardReachableSet k) ∧
    ∃ x u, (G.conservativeConvexifyAt p.1 p.2 (rConFn q p.1 p.2)).IsFeasibleTrajectory x u }
  have step : ∀ (q : ℕ) (s : State q), { res : RddpCutPass d N × State (q + 1) //
      let Pc := G.conservativeConvexifyAt s.1.1 s.1.2 (rConFn q s.1.1 s.1.2)
      IsClarkeCutPass Pc res.1 ∧ (∃ C_V, IsBoundedSubgradCutPass Pc C_V res.1) ∧
      (IsForwardTrialPass Pc res.1 res.2.1.1 res.2.1.2 ∨
        Pc.IsGlobalOptimalTrajectory res.2.1.1 res.2.1.2) ∧ ddpGap Pc res.1 res.2.1.1 res.2.1.2 ≤
        eps q ∧ (1 ≤ q → Pc.totalCost res.2.1.1 res.2.1.2 ≤ Pc.totalCost s.1.1 s.1.2) } := by
    intro q s; let Pc := G.conservativeConvexifyAt s.1.1 s.1.2 (rConFn q s.1.1 s.1.2)
    have hcopp := G.isCOPP_conservativeConvexifyAt hG (hr_conv q s.1.1 s.1.2)
      (hr_lip q s.1.1 s.1.2) s.2.2
    have hlip := hlip_sub q s.1.1 s.1.2 s.2.2
    have hinit : ∃ xi ui, Pc.IsFeasibleTrajectory xi ui ∧ (1 ≤ q → xi = s.1.1 ∧ ui = s.1.2) := by
      rcases q with _ | _
      · rcases s.2.2 with ⟨xi, ui, hfi⟩; exact ⟨xi, ui, hfi, fun h ↦ absurd h (by decide)⟩
      · exact ⟨s.1.1, s.1.2,
        isFeasibleTrajectory_conservativeConvexifyAt_self_of_mem_backwardReachableSet
          (s.2.1 (by omega)).1 (fun k ↦ (s.2.1 (by omega)).2 k.castSucc), fun _ ↦ ⟨rfl, rfl⟩⟩
    let hr :=
      exists_cutPass_ddpGap_le_or_optimal hcopp hlip hinit.choose_spec.choose_spec.1 (heps q)
    let C := hr.choose; let x' := hr.choose_spec.choose; let u' := hr.choose_spec.choose_spec.choose
    have hsp := hr.choose_spec.choose_spec.choose_spec
    have hfeasG' : G.toOppProgram.IsFeasibleTrajectory x' u' :=
      G.isFeasibleTrajectory_toOppProgram_of_convexifyAt
        ((OppProgram.isFeasibleTrajectory_withExtraStateCon_iff _ _ _ _).1
          (Eq.mp (congrArg (fun P' ↦ P'.IsFeasibleTrajectory x' u')
            (G.conservativeConvexifyAt_def s.1.1 s.1.2 (rConFn q s.1.1 s.1.2))) hsp.2.1)).1
    have hreach' := hreq21 (q + 1) (by omega) x' u' hfeasG'
    refine ⟨(C, ⟨(x', u'), fun _ ↦ ⟨hfeasG', hreach'⟩, ⟨x', u',
      isFeasibleTrajectory_conservativeConvexifyAt_self_of_mem_backwardReachableSet
        hfeasG' fun k ↦ hreach' k.castSucc⟩⟩), hsp.1,
      let ⟨C_V, _, hs⟩ := hsp.1.isBoundedSubgradCutPass hcopp hlip; ⟨C_V, hs⟩,
      hsp.2.2.1, hsp.2.2.2.1, fun hq ↦ ?_⟩
    rcases hinit.choose_spec.choose_spec.2 hq with ⟨hx, hu⟩
    exact hsp.2.2.2.2.trans_eq (congrArg₂ Pc.totalCost hx hu)
  let stateSeq : ∀ q : ℕ, State q :=
    Nat.rec ⟨(x0, u0), fun h ↦ absurd h (by decide), hfeas0⟩ fun q s ↦ (step q s).1.2
  refine ⟨fun q ↦ (step q (stateSeq q)).1.1, fun q ↦ (stateSeq q).1.1, fun q ↦ (stateSeq q).1.2,
    rfl, rfl, isInexactConservativeDcSequence_iff.2 ⟨fun q ↦ (step q (stateSeq q)).2.2.1,
      fun q ↦ (step q (stateSeq q)).2.2.2.1, fun q hq ↦ ((stateSeq q).2.1 hq).2,
      fun q ↦ (step q (stateSeq q)).2.2.2.2.1, fun q hq ↦ (step q (stateSeq q)).2.2.2.2.2 hq⟩,
    fun q ↦ (step q (stateSeq q)).2.1⟩

end InexactSequence

/-! ### 3. Theorem 3 (`thm:general_KKT`, `document.tex:678-688`, `1165-1181`) -/

section Theorem3GeneralKKT

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}
  {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
  {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ} {eps : ℕ → ℝ}
  {cutSeq : ℕ → RddpCutPass d N}
  {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}

/-- **Theorem 3, Part 1 (`subthm:general_KKT_feasible`)**: feasibility without local exactness,
`eps → 0`, or CQ. -/
theorem thm_general_KKT_feasible
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq) :
    (∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
        (xSeq (q + 1)) (uSeq (q + 1)) ∧
      G.toOppProgram.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1))) ∧
    (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
        (xSeq q) (uSeq q) ∧ G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) := by
  rcases isInexactConservativeDcSequence_iff.1 hseq with ⟨_, hstep, h21, _, _⟩
  have hsucc : ∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
      (xSeq (q + 1)) (uSeq (q + 1)) ∧
      G.toOppProgram.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1)) := fun q ↦ by
    have hpc := (hstep q).elim (fun h ↦ h.isFeasibleTrajectory) isFeasible_of_isGlobalOptimal
    refine ⟨hpc, ?_⟩
    rw [G.conservativeConvexifyAt_def, OppProgram.isFeasibleTrajectory_withExtraStateCon_iff] at hpc
    exact G.isFeasibleTrajectory_toOppProgram_of_convexifyAt hpc.1
  refine ⟨hsucc, fun q hq ↦ ?_⟩
  have hG_q : G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q) := by
    rw [← Nat.sub_add_cancel hq]; exact (hsucc (q - 1)).2
  exact ⟨isFeasibleTrajectory_conservativeConvexifyAt_self_of_mem_backwardReachableSet hG_q
    (fun k ↦ h21 q hq k.castSucc), hG_q⟩

/-- **Theorem 3, Part 2 (`subthm:general_KKT_decresing`, `eq:non_increasing_KKT`)**: real GOPP
cost monotonicity for `q ≥ 1` without local exactness or `eps → 0`. -/
theorem thm_general_KKT_cost_le_succ
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    {q : ℕ} (hq : 1 ≤ q) : G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q) := by
  have hdec := (isInexactConservativeDcSequence_iff.1 hseq).2.2.2.2 q hq
  rw [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
    OppProgram.withExtraStateCon_totalCost, G.totalCost_convexifyAt_self] at hdec
  exact (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans hdec

/-- **Theorem 3, Part 2 (convergence of real costs)** without local exactness or `eps → 0`. -/
theorem thm_general_KKT_cost_tendsto (hG : IsGOPP G)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq) : ∃ L : ℝ,
    Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1))) atTop (𝓝 L) :=
  exists_totalCost_tendsto_of_succ_le hG (fun q hq ↦ ((thm_general_KKT_feasible hseq).2 q hq).2)
    (fun _ hq ↦ thm_general_KKT_cost_le_succ hseq hq)

/-- **Theorem 3, Part 3 (cluster-point existence)** under `IsGOPP G`. -/
theorem thm_general_KKT_exists_clusterPt (hG : IsGOPP G)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq) :
    ∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) := by
  rcases (isCompact_feasibleSetJoint (isGOPP_iff.1 hG)).tendsto_subseq (fun q ↦ by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq, jointTrajControl_mk_eq]
    exact ((thm_general_KKT_feasible hseq).1 q).2) with ⟨zStar, hzStar, φ, hφ, htend⟩
  exact ⟨zStar, hzStar, ((mapClusterPt_comp (φ := fun j ↦ φ j + 1)
    (u := fun q ↦ jointTrajMk (xSeq q) (uSeq q))).1 htend.mapClusterPt).mono
    (StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right (hφ h) 1)⟩

private lemma near_optimal_cost_of_inexact_seq (hG : IsGOPP G)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq) (q : ℕ)
    (w : JointTrajSpace d N)
    (hw_c : (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
      (jointTrajState w) (jointTrajControl w)) :
    (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      (G.convexifyAt (xSeq q) (uSeq q)).totalCost (jointTrajState w) (jointTrajControl w) +
        eps q := by
  let Pe := G.convexifyAt (xSeq q) (uSeq q)
  let Pc := G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)
  rcases isInexactConservativeDcSequence_iff.1 hseq with ⟨hcut_ex, hstep, _, hgap, _⟩
  rcases hcut_ex q with ⟨C_V, hcut⟩
  have hfeas_succ := ((thm_general_KKT_feasible hseq).1 q).1
  have hPc : Pc = Pe.withExtraStateCon (rCon q) := G.conservativeConvexifyAt_def _ _ _
  have hfeas_Pe : Pe.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1)) := by
    have h := hfeas_succ
    rw [G.conservativeConvexifyAt_def, OppProgram.isFeasibleTrajectory_withExtraStateCon_iff] at h
    exact h.1
  have hcut_le : ∀ x' u', Pc.IsFeasibleTrajectory x' u' →
      (cutSeq q).cutApproxValue Pc 0 (x' 0) ≤ Pc.totalCost x' u' := fun x' u' hfx ↦ by
    have hfx' : (Pe.withExtraStateCon (rCon q)).IsFeasibleTrajectory x' u' := hPc ▸ hfx
    have hcut' : IsBoundedSubgradCutPass (Pe.withExtraStateCon (rCon q)) C_V (cutSeq q) :=
      G.conservativeConvexifyAt_def _ _ _ ▸ hcut
    have hb := (cutApproxValue_withExtraStateCon_le_tailCost
      (G.isCOPP_convexifyAt hG ⟨_, _, hfeas_Pe⟩).toHasSmoothCompactAssumptions hcut' 0).2 x' u'
      (((Pe.withExtraStateCon (rCon q)).isTailFeasibleFrom_zero_iff x' u').1 hfx').1
    rw [hPc]
    simpa only [Fin.val_zero, OppProgram.tailCost_zero] using hb
  have hgap_q := hgap q; rw [ddpGap_apply] at hgap_q
  have hle_Pc : Pc.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      Pc.totalCost (jointTrajState w) (jointTrajControl w) + eps q := by
    rcases hstep q with hfwd | hopt
    · have hw_x0 : jointTrajState w 0 ∈ Pc.backwardReachableSet 0 ∩ Pc.initSet :=
        ⟨hw_c.mem_backwardReachableSet Pc 0, ((Pc.isFeasibleTrajectory_iff _ _).1 hw_c).2.2.2.1⟩
      linarith [hgap_q, (isForwardTrialPass_iff.1 hfwd).2.1 (jointTrajState w 0) hw_x0,
        hcut_le (jointTrajState w) (jointTrajControl w) hw_c]
    · linarith [hgap_q, totalCost_le_of_isGlobalOptimal hopt hw_c,
        hcut_le (xSeq (q + 1)) (uSeq (q + 1)) hfeas_succ]
  simpa only [Pc, Pe, G.conservativeConvexifyAt_def,
    OppProgram.withExtraStateCon_totalCost] using hle_Pc

private lemma isLocalMinOn_convexified_of_oneStep_refinedSlater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q))
    (hstep_le : ∀ q ≥ 1, (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q))
    (hnear_opt : ∀ q (w : JointTrajSpace d N),
      (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
        (jointTrajState w) (jointTrajControl w) →
      (G.convexifyAt (xSeq q) (uSeq q)).totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        (G.convexifyAt (xSeq q) (uSeq q)).totalCost (jointTrajState w) (jointTrajControl w) + eps q)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet ∧
      IsLocalMinOn (G.convexifiedNonlinearProgram zStar).obj
        (G.convexifiedNonlinearProgram zStar).feasibleSet zStar := by
  rcases hasOneStepLocalExactness_iff.1 hloc with ⟨δ, hδ, hloc_eq⟩
  rcases exists_cluster_pair_obj_eq_inexact hG hfeas hstep_le hacc with
    ⟨hzStar_mem, zNext, r, hr_mono, hr_pos, hr_tend, hr_next_tend, hobj_eq⟩
  refine ⟨?_, ?_⟩
  · rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      G.convexifiedNonlinearProgram_isFeasible_iff, G.isFeasibleTrajectory_convexifyAt_self_iff]
    exact (G.toOppProgram.mem_feasibleSetJoint_iff).1 hzStar_mem
  rcases (G.hasRefinedConvexifiedSlaterAt_iff zStar).1 hslater with ⟨zHat, hzHat_feas, hzHat_strict⟩
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds zStar (half_pos hδ)))
    fun w ⟨hw, hw_ball⟩ ↦ ?_
  have hline := tendsto_convex_segment_right w zHat
  refine ge_of_tendsto ((((continuous_convexified_obj_prod G).comp
    (continuous_id.prodMk continuous_const)).tendsto w).comp hline) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    hline.eventually (Metric.isOpen_ball.mem_nhds hw_ball)] with t ⟨ht0, ht1⟩ hwt_ball
  refine obj_le_of_eventually_convexifyAt_feasible_of_oneStep heps_tend hnear_opt hloc_eq hδ
    hr_mono hr_pos hr_tend hr_next_tend hobj_eq hwt_ball ?_
  refine (eventually_mem_convexified_feasibleSet_of_refinedSlater
    hr_tend hzHat_feas hzHat_strict hw ht0 ht1).mono fun j hj ↦ ?_
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    G.convexifiedNonlinearProgram_isFeasible_iff, jointTrajState_mk_eq,
      jointTrajControl_mk_eq] at hj
  exact (OppProgram.mem_feasibleSetJoint_iff _).2 hj

/-- Local minimality of `zStar` for `G.convexifiedNonlinearProgram zStar` under `ε_q → 0`,
`HasOneStepLocalExactness`, and refined Slater (`def:slater`, `document.tex:686, 1170-1178`). -/
theorem isLocalMinOn_convexified_of_mapClusterPt_inexact_refinedSlater
    [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)] [Finite ιX0Ineq] [Finite ιXfIneq]
    {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    zStar ∈ (G.convexifiedNonlinearProgram zStar).feasibleSet ∧
      IsLocalMinOn (G.convexifiedNonlinearProgram zStar).obj
        (G.convexifiedNonlinearProgram zStar).feasibleSet zStar :=
  isLocalMinOn_convexified_of_oneStep_refinedSlater hG
    (fun q hq ↦ ((thm_general_KKT_feasible hseq).2 q hq).2)
    (fun q hq ↦ by
      simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
        G.totalCost_convexifyAt_self] using
          (isInexactConservativeDcSequence_iff.1 hseq).2.2.2.2 q hq)
    (near_optimal_cost_of_inexact_seq hG hseq) heps_tend hloc hacc hslater

section GeneralKKTPoint

variable [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
  [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]

/-- **Theorem 3, Part 3 (`subthm:general_KKT_convergence`)**: KKT stationarity under `ε_q → 0`,
one-step local exactness, and refined Slater (`def:slater`). -/
theorem thm_general_KKT_isKKTPoint_of_hasRefinedConvexifiedSlaterAt {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasRefinedConvexifiedSlaterAt zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam := by
  rcases isLocalMinOn_convexified_of_mapClusterPt_inexact_refinedSlater
      hG hseq heps_tend hloc hacc hslater with ⟨hmem, hmin⟩
  exact G.exists_isKKTPoint_of_isLocalMinOn_convexified_refinedSlater
    ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).1
      (G.convexifiedNonlinearProgram_feasibleSet_subset zStar hmem)) hslater hmin

/-- KKT convergence under strong convexified Slater. -/
theorem thm_general_KKT_isKKTPoint_of_hasConvexifiedSlaterAt {zStar : JointTrajSpace d N}
    (hG : IsGOPP G) (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hslater : G.HasConvexifiedSlaterAt zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_general_KKT_isKKTPoint_of_hasRefinedConvexifiedSlaterAt
    hG hseq heps_tend hloc hacc hslater.hasRefinedConvexifiedSlaterAt

/-- KKT convergence under MFCQ at `zStar`. -/
theorem thm_general_KKT_isKKTPoint_of_hasMFCQ {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hmfcq : G.toNonlinearProgram.HasMFCQ zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_general_KKT_isKKTPoint_of_hasConvexifiedSlaterAt hG hseq heps_tend hloc hacc
    (G.hasConvexifiedSlaterAt_of_hasMFCQ (toNonlinearProgram_isFeasible_of_mapClusterPt hG
      (fun q hq ↦ ((thm_general_KKT_feasible hseq).2 q hq).2) hacc) hmfcq)

/-- KKT convergence under LICQ at `zStar`. -/
theorem thm_general_KKT_isKKTPoint_of_hasLICQ {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hlicq : G.toNonlinearProgram.HasLICQ zStar) :
    ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
      G.toNonlinearProgram.IsKKTPoint zStar μ lam :=
  thm_general_KKT_isKKTPoint_of_hasMFCQ hG hseq heps_tend hloc hacc hlicq.hasMFCQ

/-- **Theorem 3 (`thm:general_KKT`, sequence form)**: bundles Parts 1, 2, and 3. -/
theorem thm_general_KKT_of_sequence (hG : IsGOPP G)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq) :
    (∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
        (xSeq (q + 1)) (uSeq (q + 1)) ∧
      G.toOppProgram.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1))) ∧
    (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
        (xSeq q) (uSeq q) ∧ G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
    (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
    (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
      atTop (𝓝 L)) ∧
    (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
    (Tendsto eps atTop (𝓝 0) → HasOneStepLocalExactness G rCon xSeq uSeq →
      ∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
        (G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
          G.toNonlinearProgram.HasLICQ zStar) →
        ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
          G.toNonlinearProgram.IsKKTPoint zStar μ lam) :=
  ⟨(thm_general_KKT_feasible hseq).1, (thm_general_KKT_feasible hseq).2,
   fun _ hq ↦ thm_general_KKT_cost_le_succ hseq hq, thm_general_KKT_cost_tendsto hG hseq,
   thm_general_KKT_exists_clusterPt hG hseq, fun heps hloc _ hacc hcq ↦ match hcq with
     | Or.inl hs =>
         thm_general_KKT_isKKTPoint_of_hasRefinedConvexifiedSlaterAt hG hseq heps hloc hacc hs
     | Or.inr (Or.inl hm) => thm_general_KKT_isKKTPoint_of_hasMFCQ hG hseq heps hloc hacc hm
     | Or.inr (Or.inr hl) => thm_general_KKT_isKKTPoint_of_hasLICQ hG hseq heps hloc hacc hl⟩

/-- **Theorem 3 (`thm:general_KKT`, `document.tex:678-688`)**: constructs an Algorithm 2 sequence
and establishes Parts 1, 2, and 3. -/
theorem thm_general_KKT {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u0 : Fin N → ℝ}
    (rConFn : ∀ q, (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ) →
      (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr q k → ℝ) {eps : ℕ → ℝ} (hG : IsGOPP G)
    (hr_conv : ∀ q xRef uRef (k : Fin N) (i : ιr q k),
      ConvexOn ℝ Set.univ (fun z ↦ rConFn q xRef uRef k z i))
    (hr_lip : ∀ q xRef uRef (k : Fin N) (i : ιr q k) (x : EuclideanSpace ℝ (Fin d)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rConFn q xRef uRef k z i) x)
    (hlip_sub : ∀ q xRef uRef,
      (∃ x u, (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).IsFeasibleTrajectory x u) →
      HasLipschitzControlBounds (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)))
    (hfeas0 : ∃ x u, (G.conservativeConvexifyAt x0 u0 (rConFn 0 x0 u0)).IsFeasibleTrajectory x u)
    (hreq21 : ∀ q ≥ 1, ∀ xRef uRef, G.toOppProgram.IsFeasibleTrajectory xRef uRef →
      ∀ k : Fin (N + 1),
      xRef k ∈ (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).backwardReachableSet k)
    (heps : ∀ q, 0 < eps q) :
    ∃ (cutSeq : ℕ → RddpCutPass d N) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
      (uSeq : ℕ → Fin N → ℝ), xSeq 0 = x0 ∧ uSeq 0 = u0 ∧
      IsInexactConservativeDcSequence G (fun q ↦ rConFn q (xSeq q) (uSeq q)) eps cutSeq xSeq uSeq ∧
      (∀ q : ℕ, IsClarkeCutPass
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rConFn q (xSeq q) (uSeq q))) (cutSeq q)) ∧
      (∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q)
          (rConFn q (xSeq q) (uSeq q))).IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1)) ∧
        G.toOppProgram.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1))) ∧
      (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q)
          (rConFn q (xSeq q) (uSeq q))).IsFeasibleTrajectory (xSeq q) (uSeq q) ∧
        G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
      (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
      (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
        atTop (𝓝 L)) ∧
      (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
        MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
      (Tendsto eps atTop (𝓝 0) →
        HasOneStepLocalExactness G (fun q ↦ rConFn q (xSeq q) (uSeq q)) xSeq uSeq →
        ∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
          (G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
            G.toNonlinearProgram.HasLICQ zStar) →
          ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
            G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  rcases exists_inexactConservativeDcSequence rConFn hG hr_conv hr_lip hlip_sub hfeas0 hreq21 heps
    with ⟨cutSeq, xSeq, uSeq, hx0, hu0, hseq, hcl⟩
  exact ⟨cutSeq, xSeq, uSeq, hx0, hu0, hseq, hcl, thm_general_KKT_of_sequence hG hseq⟩

end GeneralKKTPoint

end Theorem3GeneralKKT

/-! ### 4. Remarks 1–3, COPP3 One-Step Bridge & Multi-Dimensional Affine Control Bounds -/

section RemarksAndBridges

variable {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
  {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}

private lemma backwardReachableSet_withExtraStateCon_eq_of_nonpos {ιr₀ : Fin N → Type*}
    (P : OppProgram d N ιf ιh) {r : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ}
    (hr : ∀ k x i, r k x i ≤ 0) (k : Fin (N + 1)) :
    (P.withExtraStateCon r).backwardReachableSet k = P.backwardReachableSet k := by
  refine Set.Subset.antisymm (P.backwardReachableSet_subset r k) fun z hz ↦ ?_
  rcases (P.mem_backwardReachableSet_iff).1 hz with ⟨x, u, rfl, htail⟩
  exact ((P.withExtraStateCon r).mem_backwardReachableSet_iff).2
    ⟨x, u, rfl, ((P.isTailFeasibleFrom_withExtraStateCon_iff r _ _ _).2
      ⟨htail, fun j _ i ↦ hr j (x j.castSucc) i⟩)⟩

/-- **Remark 1 (`document.tex:692`)**: when `rCon ≤ 0`, `HasOneStepLocalExactness` holds. -/
theorem hasOneStepLocalExactness_of_nonpos {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)) (uSeq : ℕ → Fin N → ℝ)
    (hr_nonpos : ∀ q k x i, rCon q k x i ≤ 0) : HasOneStepLocalExactness G rCon xSeq uSeq := by
  refine ⟨1, one_pos, fun q _ k ↦ ?_⟩; let P := G.convexifyAt (xSeq q) (uSeq q)
  rw [G.conservativeConvexifyAt_def,
    P.withExtraStateCon_backwardReachableSet_inter_ball_eq_oneStep_iff]
  intro x hx; rw [backwardReachableSet_withExtraStateCon_eq_of_nonpos P (hr_nonpos q) k.castSucc]
  exact P.oneStepExactWithExtraStateCon_subset_backwardReachableSet (rCon q) k hx.1

/-- **Remark 1 (`document.tex:692`)**: when `r ≤ 0`, Eq. (21) holds automatically. -/
theorem mem_conservativeConvexifyAt_backwardReachableSet_of_nonpos {ιr₀ : Fin N → Type*}
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {r : (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr₀ k → ℝ}
    {xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uRef : Fin N → ℝ}
    (hfeas : G.toOppProgram.IsFeasibleTrajectory xRef uRef)
    (hr_nonpos : ∀ k x i, r k x i ≤ 0) (k : Fin (N + 1)) :
    xRef k ∈ (G.conservativeConvexifyAt xRef uRef r).backwardReachableSet k := by
  rw [G.conservativeConvexifyAt_def,
    backwardReachableSet_withExtraStateCon_eq_of_nonpos _ hr_nonpos k]
  exact ((G.isFeasibleTrajectory_convexifyAt_self_iff xRef uRef).2 hfeas).mem_backwardReachableSet
    _ k

/-- **Remark 1 (`thm_general_KKT_exact_reachable_set`, `document.tex:692`)**: when `rConFn ≤ 0`,
Eq. (21) and `HasOneStepLocalExactness` hold automatically and Theorem 3 applies directly. -/
theorem thm_general_KKT_exact_reachable_set [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {x0 : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u0 : Fin N → ℝ}
    (rConFn : ∀ q, (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ) →
      (k : Fin N) → EuclideanSpace ℝ (Fin d) → ιr q k → ℝ) {eps : ℕ → ℝ} (hG : IsGOPP G)
    (hr_conv : ∀ q xRef uRef (k : Fin N) (i : ιr q k),
      ConvexOn ℝ Set.univ (fun z ↦ rConFn q xRef uRef k z i))
    (hr_lip : ∀ q xRef uRef (k : Fin N) (i : ιr q k) (x : EuclideanSpace ℝ (Fin d)),
      VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rConFn q xRef uRef k z i) x)
    (hr_nonpos : ∀ q xRef uRef k x i, rConFn q xRef uRef k x i ≤ 0)
    (hlip_sub : ∀ q xRef uRef,
      (∃ x u, (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)).IsFeasibleTrajectory x u) →
      HasLipschitzControlBounds (G.conservativeConvexifyAt xRef uRef (rConFn q xRef uRef)))
    (hfeas0 : ∃ x u, (G.convexifyAt x0 u0).IsFeasibleTrajectory x u) (heps : ∀ q, 0 < eps q) :
    ∃ (cutSeq : ℕ → RddpCutPass d N) (xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
      (uSeq : ℕ → Fin N → ℝ), xSeq 0 = x0 ∧ uSeq 0 = u0 ∧
      IsInexactConservativeDcSequence G (fun q ↦ rConFn q (xSeq q) (uSeq q)) eps cutSeq xSeq uSeq ∧
      (∀ q : ℕ, IsClarkeCutPass
        (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rConFn q (xSeq q) (uSeq q))) (cutSeq q)) ∧
      HasOneStepLocalExactness G (fun q ↦ rConFn q (xSeq q) (uSeq q)) xSeq uSeq ∧
      (∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q)
          (rConFn q (xSeq q) (uSeq q))).IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1)) ∧
        G.toOppProgram.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1))) ∧
      (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q)
          (rConFn q (xSeq q) (uSeq q))).IsFeasibleTrajectory (xSeq q) (uSeq q) ∧
        G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
      (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
      (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
        atTop (𝓝 L)) ∧
      (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
        MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
      (Tendsto eps atTop (𝓝 0) →
        ∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
          (G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
            G.toNonlinearProgram.HasLICQ zStar) →
          ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
            G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  have hfeas0' : ∃ x u,
    (G.conservativeConvexifyAt x0 u0 (rConFn 0 x0 u0)).IsFeasibleTrajectory x u := by
    rcases hfeas0 with ⟨x, u, hx⟩
    exact ⟨x, u, (G.conservativeConvexifyAt_def x0 u0 _).symm ▸
      (OppProgram.isFeasibleTrajectory_withExtraStateCon_iff _ _ _ _).2
        ⟨hx, fun k i ↦ hr_nonpos 0 x0 u0 k (x k.castSucc) i⟩⟩
  rcases thm_general_KKT rConFn hG hr_conv hr_lip hlip_sub hfeas0'
      (fun q _ _ _ hfeas k ↦
        mem_conservativeConvexifyAt_backwardReachableSet_of_nonpos hfeas (hr_nonpos q _ _) k)
      heps with ⟨cutSeq, xSeq, uSeq, hx0, hu0, hseq, hcl, hf1, hf2, hle, htend, hcl_pt, hkkt⟩
  have hloc : HasOneStepLocalExactness G (fun q ↦ rConFn q (xSeq q) (uSeq q)) xSeq uSeq :=
    hasOneStepLocalExactness_of_nonpos xSeq uSeq fun q k x i ↦
      hr_nonpos q (xSeq q) (uSeq q) k x i
  exact ⟨cutSeq, xSeq, uSeq, hx0, hu0, hseq, hcl, hloc, hf1, hf2, hle, htend, hcl_pt,
    fun heps_t ↦ hkkt heps_t hloc⟩

/-- **Remark 2 (`document.tex:692-693`)**: along an exact conservative DC sequence (`ε_q ≡ 0`),
Eq. (21) alone yields real-cost monotonicity for `q ≥ 1`. -/
theorem thm_kkt_approximate_cost_le_succ_of_eq21
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (heq21 : ∀ q ≥ 1, ∀ k : Fin (N + 1),
      xSeq q k ∈ (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k)
    {q : ℕ} (hq : 1 ≤ q) : G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q) := by
  have hopt := totalCost_le_of_isGlobalOptimal ((isConservativeDcSequence_iff.1 hseq) q)
    (isFeasibleTrajectory_conservativeConvexifyAt_self_of_mem_backwardReachableSet
      (thm_kkt_approximate_feasible hseq hq) fun k ↦ heq21 q hq k.castSucc)
  rw [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
    OppProgram.withExtraStateCon_totalCost, G.totalCost_convexifyAt_self] at hopt
  exact (G.totalCost_toOppProgram_le_convexifyAt _ _ _ _).trans hopt

/-- **Remark 2 (`document.tex:692-693`)**: along an exact conservative DC sequence (`ε_q ≡ 0`)
satisfying Eq. (21), `HasOneStepLocalExactness` suffices for full Theorem 3 KKT convergence. -/
theorem thm_general_KKT_exact_subproblems_of_oneStepLocalExact
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    (hG : IsGOPP G) (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (heq21 : ∀ q ≥ 1, ∀ k : Fin (N + 1),
      xSeq q k ∈ (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).backwardReachableSet k)
    (hloc : HasOneStepLocalExactness G rCon xSeq uSeq) :
    (∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
    (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
    (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
      atTop (𝓝 L)) ∧
    (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
      MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
    (∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
      (G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
        G.toNonlinearProgram.HasLICQ zStar) →
      ∃ (μ : GoppEqIdx d N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
        G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  have hfeas : ∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q) :=
    fun _ hq ↦ thm_kkt_approximate_feasible hseq hq
  have hcost : ∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
      G.toOppProgram.totalCost (xSeq q) (uSeq q) :=
    fun _ hq ↦ thm_kkt_approximate_cost_le_succ_of_eq21 hseq heq21 hq
  refine ⟨hfeas, hcost, exists_totalCost_tendsto_of_succ_le hG hfeas hcost,
    thm_kkt_approximate_exists_clusterPt hG hseq, fun zStar hacc hcq ↦ ?_⟩
  have hslater : G.HasRefinedConvexifiedSlaterAt zStar := match hcq with
    | Or.inl hs => hs
    | Or.inr (Or.inl hm) => (G.hasConvexifiedSlaterAt_of_hasMFCQ
        (toNonlinearProgram_isFeasible_of_mapClusterPt hG hfeas hacc)
        hm).hasRefinedConvexifiedSlaterAt
    | Or.inr (Or.inr hl) => (G.hasConvexifiedSlaterAt_of_hasLICQ
        (toNonlinearProgram_isFeasible_of_mapClusterPt hG hfeas hacc)
        hl).hasRefinedConvexifiedSlaterAt
  rcases isLocalMinOn_convexified_of_oneStep_refinedSlater (eps := fun _ ↦ (0 : ℝ)) hG hfeas
      (fun q hq ↦ by
        simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
          G.totalCost_convexifyAt_self] using totalCost_le_of_isGlobalOptimal
          ((isConservativeDcSequence_iff.1 hseq) q)
          (isFeasibleTrajectory_conservativeConvexifyAt_self_of_mem_backwardReachableSet
            (hfeas q hq) fun k ↦ heq21 q hq k.castSucc))
      (fun q _ hw ↦ by
        simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost, add_zero]
          using totalCost_le_of_isGlobalOptimal ((isConservativeDcSequence_iff.1 hseq) q) hw)
      tendsto_const_nhds hloc hacc hslater with ⟨hmem, hmin⟩
  exact G.exists_isKKTPoint_of_isLocalMinOn_convexified_refinedSlater
    ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).1
      (G.convexifiedNonlinearProgram_feasibleSet_subset zStar hmem)) hslater hmin

/-- **Remark 3 (via KKT with `f₂ = 0` and CQ, `document.tex:693`)**. -/
theorem cor_general_KKT_convex_globalOptimal_via_kkt [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    [Finite ιX0Ineq] [Finite ιX0Eq] [Finite ιXfIneq] [Finite ιXfEq]
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ} {eps : ℕ → ℝ}
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N} (hG : IsGOPP G)
    (hStage : ∀ k, (G.stageCostDc k).f₂ = 0) (hTerm : G.termCostDc.f₂ = 0)
    (hState : ∀ k i, (G.stateConDc k i).f₂ = 0) (hMix : ∀ k j, (G.mixConDc k j).f₂ = 0)
    (hInit : ∀ j, (G.initDcSet.ineq j).f₂ = 0) (hFinal : ∀ j, (G.termDcSet.ineq j).f₂ = 0)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)))
    (hcq : G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
      G.toNonlinearProgram.HasLICQ zStar) :
    G.toOppProgram.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
  let _ : ∀ k, Fintype (ιf k) := fun k ↦ Fintype.ofFinite (ιf k)
  let _ : ∀ k, Fintype (ιh k) := fun k ↦ Fintype.ofFinite (ιh k)
  let _ := Fintype.ofFinite ιX0Ineq; let _ := Fintype.ofFinite ιX0Eq
  let _ := Fintype.ofFinite ιXfIneq; let _ := Fintype.ofFinite ιXfEq
  rcases (match hcq with
    | Or.inl hs => thm_general_KKT_isKKTPoint_of_hasRefinedConvexifiedSlaterAt
        hG hseq heps_tend hloc hacc hs
    | Or.inr (Or.inl hm) => thm_general_KKT_isKKTPoint_of_hasMFCQ hG hseq heps_tend hloc hacc hm
    | Or.inr (Or.inr hl) => thm_general_KKT_isKKTPoint_of_hasLICQ hG hseq heps_tend hloc hacc hl)
    with ⟨_, _, hkkt⟩
  exact G.isGlobalOptimalTrajectory_of_isKKTPoint_of_f₂_zero
    hStage hTerm hState hMix hInit hFinal hkkt

private lemma convexOn_oppProgram_totalCost_inexact
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P) :
    ConvexOn ℝ Set.univ (fun z : JointTrajSpace d N ↦
      P.totalCost (jointTrajState z) (jointTrajControl z)) := by
  have heq : (fun z : JointTrajSpace d N ↦
      P.totalCost (jointTrajState z) (jointTrajControl z)) =
      (fun z ↦ ∑ k : Fin N, (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ P.stageCost k p.1 p.2)
        (((jointTrajStateCLM d N k.castSucc).prod (jointTrajControlCLM d N k)) z)) +
      (P.termCost ∘ (jointTrajStateCLM d N (Fin.last N)).toLinearMap) := by
    ext z; simp [OppProgram.totalCost_def]
  rw [heq]
  have hsum : ConvexOn ℝ Set.univ (fun z : JointTrajSpace d N ↦
      ∑ k : Fin N, (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ P.stageCost k p.1 p.2)
        (((jointTrajStateCLM d N k.castSucc).prod (jointTrajControlCLM d N k)) z)) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcv := (hcopp.stageCost_convex k).comp_linearMap
      ((jointTrajStateCLM d N k.castSucc).prod (jointTrajControlCLM d N k)).toLinearMap
    simpa [smul_eq_mul] using hcv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  exact hsum.add (hcopp.termCost_convex.comp_linearMap
    (jointTrajStateCLM d N (Fin.last N)).toLinearMap)

/-- **Remark 3 (CQ-free convex global optimality, `document.tex:693`)**: when `G.toOppProgram` is a
COPP and constraint concave parts vanish, every accumulation point is globally optimal. -/
theorem cor_general_KKT_convex_globalOptimal_of_isCOPP
    {G : GoppProgram d N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin d) → ιr q k → ℝ} {eps : ℕ → ℝ}
    {cutSeq : ℕ → RddpCutPass d N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {uSeq : ℕ → Fin N → ℝ}
    {zStar : JointTrajSpace d N} (hcopp : IsCOPP G.toOppProgram)
    (hState : ∀ k i, (G.stateConDc k i).f₂ = 0) (hMix : ∀ k j, (G.mixConDc k j).f₂ = 0)
    (hInit : ∀ j, (G.initDcSet.ineq j).f₂ = 0) (hFinal : ∀ j, (G.termDcSet.ineq j).f₂ = 0)
    (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (heps_tend : Tendsto eps atTop (𝓝 0)) (hloc : HasOneStepLocalExactness G rCon xSeq uSeq)
    (hacc : MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) :
    G.toOppProgram.IsGlobalOptimalTrajectory (jointTrajState zStar) (jointTrajControl zStar) := by
  have hG : IsGOPP G := isGOPP_iff.2 hcopp.toHasSmoothCompactAssumptions
  rcases hasOneStepLocalExactness_iff.1 hloc with ⟨δ, hδ, hloc_eq⟩
  rcases exists_cluster_pair_obj_eq_inexact hG
      (fun q hq ↦ ((thm_general_KKT_feasible hseq).2 q hq).2) (fun q hq ↦ by
        simpa only [G.conservativeConvexifyAt_def, OppProgram.withExtraStateCon_totalCost,
          G.totalCost_convexifyAt_self] using
            (isInexactConservativeDcSequence_iff.1 hseq).2.2.2.2 q hq)
      hacc with ⟨hzStar_mem, zNext, r, hr_mono, hr_pos, hr_tend, hr_next_tend, hobj_eq⟩
  have hfeas_eq : ∀ xRef uRef,
      (G.convexifyAt xRef uRef).feasibleSetJoint = G.toOppProgram.feasibleSetJoint := by
    intro xRef uRef; ext z
    simp only [OppProgram.mem_feasibleSetJoint_iff, OppProgram.isFeasibleTrajectory_iff,
      G.convexifyAt_dynMat, G.convexifyAt_dynVec, G.convexifyAt_stateCon, G.convexifyAt_mixCon,
      G.convexifyAt_initSet, G.convexifyAt_termSet, G.toOppProgram_dynMat, G.toOppProgram_dynVec,
      G.toOppProgram_stateCon, G.toOppProgram_mixCon, G.toOppProgram_initSet,
        G.toOppProgram_termSet,
      DcSet.mem_convexify_iff, DcSet.mem_toSet_iff,
      fun k i ↦ dcFun_convexify_eq_val_of_f₂_zero (hState k i),
      fun k j ↦ dcFun_convexify_eq_val_of_f₂_zero (hMix k j),
      fun j ↦ dcFun_convexify_eq_val_of_f₂_zero (hInit j),
      fun j ↦ dcFun_convexify_eq_val_of_f₂_zero (hFinal j)]
  rw [OppProgram.isGlobalOptimalTrajectory_iff]
  refine ⟨(G.toOppProgram.mem_feasibleSetJoint_iff).1 hzStar_mem, fun x' u' hfeas' ↦ ?_⟩
  let w : JointTrajSpace d N := jointTrajMk x' u'
  have hw_mem : w ∈ G.toOppProgram.feasibleSetJoint := by
    rw [OppProgram.mem_feasibleSetJoint_iff, jointTrajState_mk_eq,
      jointTrajControl_mk_eq]; exact hfeas'
  have hderiv_nn : 0 ≤ fderiv ℝ (G.convexifiedNonlinearProgram zStar).obj zStar (w - zStar) := by
    refine ge_of_tendsto (tendsto_ray_slope_inexact
      (G.hasFDerivAt_convexifiedNonlinearProgram_obj zStar zStar).differentiableAt (w - zStar)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_convex_segment_right zStar w).eventually (Metric.ball_mem_nhds zStar (half_pos hδ))]
      with t ⟨ht0, ht1⟩ hball
    rw [show zStar + t • (w - zStar) = (1 - t) • zStar + t • w by module]
    refine div_nonneg (sub_nonneg.2 (obj_le_of_eventually_convexifyAt_feasible_of_oneStep
      heps_tend (near_optimal_cost_of_inexact_seq hG hseq) hloc_eq hδ hr_mono hr_pos hr_tend
      hr_next_tend hobj_eq hball (Filter.Eventually.of_forall fun j ↦ ?_))) ht0.le
    rw [hfeas_eq]
    exact (convex_feasibleSetJoint hcopp) hzStar_mem hw_mem (sub_nonneg.2 ht1.le) ht0.le
      (sub_add_cancel 1 t)
  rw [G.fderiv_convexifiedNonlinearProgram_obj_self zStar] at hderiv_nn
  have hconv_np : ConvexOn ℝ Set.univ G.toNonlinearProgram.obj := by
    rw [show G.toNonlinearProgram.obj = fun z ↦
        G.toOppProgram.totalCost (jointTrajState z) (jointTrajControl z) from
      funext G.toNonlinearProgram_obj]
    exact convexOn_oppProgram_totalCost_inexact hcopp
  have hslope_le :
      fderiv ℝ G.toNonlinearProgram.obj zStar (w - zStar) ≤
        G.toNonlinearProgram.obj w - G.toNonlinearProgram.obj zStar :=
    le_of_tendsto (tendsto_ray_slope_inexact
      (G.hasFDerivAt_toNonlinearProgram_obj zStar).differentiableAt (w - zStar)) (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
      have hcomb : zStar + t • (w - zStar) = (1 - t) • zStar + t • w := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hcv := hconv_np.2 (mem_univ zStar) (mem_univ w) (sub_nonneg.2 ht1.le) ht0.le
        (sub_add_cancel 1 t)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv; rw [div_le_iff₀ ht0]; linarith)
  have hobj_le : G.toNonlinearProgram.obj zStar ≤ G.toNonlinearProgram.obj w := by
    linarith [hderiv_nn, hslope_le]
  simpa only [GoppProgram.toNonlinearProgram_obj, w, jointTrajState_mk_eq,
    jointTrajControl_mk_eq] using hobj_le

/-- **COPP3 one-step local exactness bridge (`sub2sec:OPP3_feasible_KKT`, `thm:general_KKT`,
`document.tex:794-801`)**. -/
theorem copp3_gopp_inexact_conservative_sequence_local_exactness {N : ℕ} {ιf ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram 2 N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin 2) → ιr q k → ℝ} {eps : ℕ → ℝ}
    {cutSeq : ℕ → RddpCutPass 2 N}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} {uSeq : ℕ → Fin N → ℝ}
    (B_c : ℕ → Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)))
    (hG : IsGOPP G) (hseq : IsInexactConservativeDcSequence G rCon eps cutSeq xSeq uSeq)
    (hterm : ∀ q ≥ 1, B_c q (Fin.last N) = (G.convexifyAt (xSeq q) (uSeq q)).termSet)
    (hrep : ∀ q ≥ 1, ∀ k : Fin N, B_c q k.castSucc = { x | ∀ i : ιr q k, rCon q k x i ≤ 0 })
    (hsub : ∀ q ≥ 1, ∀ k : Fin N,
      B_c q k.castSucc ⊆ copp3OneStepExactSet (G.convexifyAt (xSeq q) (uSeq q)) (B_c q k.succ) k)
    (hloc : ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin N,
      copp3OneStepExactSet (G.convexifyAt (xSeq q) (uSeq q)) (B_c q k.succ) k ∩
          Metric.ball (xSeq q k.castSucc) δ ⊆ B_c q k.castSucc) :
    HasOneStepLocalExactness G rCon xSeq uSeq ∧
      (∀ q : ℕ, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
          (xSeq (q + 1)) (uSeq (q + 1)) ∧
        G.toOppProgram.IsFeasibleTrajectory (xSeq (q + 1)) (uSeq (q + 1))) ∧
      (∀ q ≥ 1, (G.conservativeConvexifyAt (xSeq q) (uSeq q) (rCon q)).IsFeasibleTrajectory
          (xSeq q) (uSeq q) ∧ G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
      (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
      (∃ L : ℝ, Tendsto (fun q ↦ G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)))
        atTop (𝓝 L)) ∧
      (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
        MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
      (Tendsto eps atTop (𝓝 0) →
        ∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
          (G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
            G.toNonlinearProgram.HasLICQ zStar) →
          ∃ (μ : GoppEqIdx 2 N ιX0Eq ιXfEq → ℝ) (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
            G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  rcases hloc with ⟨δ, hδ, hloc_sub⟩
  have hOS : HasOneStepLocalExactness G rCon xSeq uSeq := by
    rw [hasOneStepLocalExactness_iff]; refine ⟨δ, hδ, fun q hq k ↦ ?_⟩
    let P := G.convexifyAt (xSeq q) (uSeq q)
    have hback := backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet
      P (B_c q) (rCon q) (hterm q hq) (hrep q hq) (hsub q hq)
    rw [G.conservativeConvexifyAt_def,
      P.withExtraStateCon_backwardReachableSet_inter_ball_eq_oneStep_iff
        (rCon q) k (xSeq q k.castSucc) δ,
      ← copp3OneStepExactSet_withExtraStateCon_eq P (rCon q) k, hback k.succ, hback k.castSucc]
    exact hloc_sub q hq k
  rcases thm_general_KKT_of_sequence hG hseq with ⟨hf1, hf2, hle, htend, hcl, hkkt⟩
  exact ⟨hOS, hf1, hf2, hle, htend, hcl, fun heps ↦ hkkt heps hOS⟩

private lemma convexOn_sup'_strongDual_affine {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    (L : ι → StrongDual ℝ E) (c : ι → ℝ) {B : Set E} (hB : Convex ℝ B) :
    ConvexOn ℝ B (fun x ↦ Finset.univ.sup' hne fun i ↦ L i x + c i) := by
  refine ⟨hB, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul,
    Finset.sup'_le_iff]; intro i _
  have hc : c i = a * c i + b * c i := by rw [← add_mul, hab, one_mul]
  rw [show L i (a • x + b • y) + c i = a * (L i x + c i) + b * (L i y + c i) by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; linarith [hc]]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ L j x + c j)
    (Finset.mem_univ i)) ha) (mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun j ↦ L j y + c j) (Finset.mem_univ i)) hb)

private lemma abs_sup'_strongDual_affine_sub_le {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] (hne : (Finset.univ : Finset ι).Nonempty)
    (L : ι → StrongDual ℝ E) (c : ι → ℝ) (y₁ y₂ : E) :
    |Finset.univ.sup' hne (fun i ↦ L i y₁ + c i) - Finset.univ.sup' hne (fun i ↦ L i y₂ + c i)| ≤
      (Finset.univ.sup' hne fun i ↦ ‖L i‖) * ‖y₁ - y₂‖ := by
  set M := Finset.univ.sup' hne fun i ↦ ‖L i‖
  have hstep : ∀ s₁ s₂ : E, Finset.univ.sup' hne (fun i ↦ L i s₁ + c i) -
      Finset.univ.sup' hne (fun i ↦ L i s₂ + c i) ≤ M * ‖s₁ - s₂‖ := fun s₁ s₂ ↦ by
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ L i s₁ + c i
    have hle := Finset.le_sup' (fun i ↦ L i s₂ + c i) hi₀
    have hdiff : (L i₀ s₁ + c i₀) - (L i₀ s₂ + c i₀) = L i₀ (s₁ - s₂) := by rw [map_sub]; ring
    have hbd : L i₀ (s₁ - s₂) ≤ M * ‖s₁ - s₂‖ := calc
      L i₀ (s₁ - s₂) ≤ |L i₀ (s₁ - s₂)| := le_abs_self _
      _ = ‖L i₀ (s₁ - s₂)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L i₀‖ * ‖s₁ - s₂‖ := (L i₀).le_opNorm (s₁ - s₂)
      _ ≤ M * ‖s₁ - s₂‖ :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' (fun i ↦ ‖L i‖) hi₀) (norm_nonneg _)
    linarith [hi₀_eq, hle, hdiff, hbd]
  exact abs_sub_le_iff.2 ⟨hstep y₁ y₂, (hstep y₂ y₁).trans_eq (by rw [norm_sub_rev])⟩

/-- **Multi-dimensional affine `HasLipschitzControlBounds`**: for arbitrary `d : ℕ`, polyhedral
terminal set, finitely many affine state constraints, and finitely many affine mixed constraints
with both positive and negative control coefficients at every stage. -/
theorem hasLipschitzControlBounds_of_polyhedral_affine
    {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*} [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hterm_poly : TauCeti.IsConvexPolyhedron P.termSet)
    (hstate_aff : ∀ (k : Fin N) (i : ιf k),
      ∃ (L : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c : ℝ), ∀ x, P.stateCon k x i = L x + c)
    (hmix_aff : ∀ k : Fin N,
      ∃ (L : ιh k → StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (b c : ιh k → ℝ),
        (∀ x u j, P.mixCon k x u j = L j x + b j * u + c j) ∧
        (∃ j : ιh k, 0 < b j) ∧ (∃ j : ιh k, b j < 0)) : HasLipschitzControlBounds P := by
  have hstate_cam : ∀ k i, ∃ g : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x :=
    fun k i ↦ by
      rcases hstate_aff k i with ⟨L, c, hc⟩
      refine ⟨{ toFun := fun x ↦ L x + c
                linear := L.toLinearMap
                map_vadd' := fun p v ↦ by
                  simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
                cont := L.continuous.add continuous_const }, hc⟩
  have hmix_cam : ∀ k j, ∃ g : (EuclideanSpace ℝ (Fin d) × ℝ) →ᴬ[ℝ] ℝ,
      ∀ x u, P.mixCon k x u j = g (x, u) := fun k j ↦ by
    rcases hmix_aff k with ⟨L, b, c, hm, _, _⟩
    refine ⟨((L j).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) +
        b j • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin d) × ℝ) (c j), fun x u ↦ by
      rw [hm x u j]
      simp only [ContinuousAffineMap.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        ContinuousAffineMap.coe_const, Function.const_apply, add_apply,
        ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
      rfl⟩
  rw [hasLipschitzControlBounds_iff]; intro k
  rcases isConvexPolyhedron_iff_exists_strongDual_halfspace.1
    (isCompactPolyhedron_backwardReachableSet_of_affine
      hcopp hstate_cam hmix_cam hterm_poly k.succ).2.2
    with ⟨r, φ, d₀, hB_eq⟩
  rcases hmix_aff k with ⟨Lk, bk, ck, hmix_k, ⟨jPos, hjPos⟩, ⟨jNeg, hjNeg⟩⟩
  let I := ιh k ⊕ Fin r
  let Ltot : I → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    Sum.elim Lk (fun m ↦ (φ m).comp (P.dynMat k))
  let btot : I → ℝ := Sum.elim bk (fun m ↦ φ m (P.dynVec k))
  let ctot : I → ℝ := Sum.elim ck (fun m ↦ -d₀ m)
  have hadm_iff : ∀ x u,
      u ∈ P.admissibleControlSet k x ↔ ∀ i, Ltot i x + btot i * u + ctot i ≤ 0 := by
    intro x u; rw [P.mem_admissibleControlSet_iff, hB_eq, Set.mem_iInter]
    simp only [Set.mem_ofPred_eq]
    rw [show (∀ i : I, Ltot i x + btot i * u + ctot i ≤ 0) ↔
        (∀ j : ιh k, Ltot (Sum.inl j) x + btot (Sum.inl j) * u + ctot (Sum.inl j) ≤ 0) ∧
        (∀ m : Fin r, Ltot (Sum.inr m) x + btot (Sum.inr m) * u + ctot (Sum.inr m) ≤ 0) from
      Sum.forall]
    refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun m ↦ ?_)
    · rw [hmix_k]; rfl
    · change φ m (P.dynMat k x + u • P.dynVec k) ≤ d₀ m ↔
        φ m (P.dynMat k x) + φ m (P.dynVec k) * u + -d₀ m ≤ 0
      rw [map_add, map_smul, smul_eq_mul]; constructor <;> intro h <;> linarith
  let _ : Fintype I := Fintype.ofFinite _
  let ILow := { i : I // btot i < 0 }; let IUpp := { i : I // 0 < btot i }
  let _ : Fintype ILow := Fintype.ofFinite _; let _ : Fintype IUpp := Fintype.ofFinite _
  have hneLow : (Finset.univ : Finset ILow).Nonempty := ⟨⟨Sum.inl jNeg, hjNeg⟩, Finset.mem_univ _⟩
  have hneUpp : (Finset.univ : Finset IUpp).Nonempty := ⟨⟨Sum.inl jPos, hjPos⟩, Finset.mem_univ _⟩
  let Llow : ILow → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦ ((-btot i.1)⁻¹) • Ltot i.1
  let clow : ILow → ℝ := fun i ↦ (-btot i.1)⁻¹ * ctot i.1
  let Lupp : IUpp → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦ (-(btot i.1)⁻¹) • Ltot i.1
  let cupp : IUpp → ℝ := fun i ↦ -(btot i.1)⁻¹ * ctot i.1
  have hlow_iff : ∀ (i : ILow) x u,
      Llow i x + clow i ≤ u ↔ Ltot i.1 x + btot i.1 * u + ctot i.1 ≤ 0 := fun i x u ↦ by
    rw [show Llow i x + clow i = (Ltot i.1 x + ctot i.1) / (-btot i.1) by
      simp only [Llow, clow, smul_apply, smul_eq_mul]; ring,
      div_le_iff₀ (neg_pos.2 i.2)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hupp_iff : ∀ (i : IUpp) x u,
      u ≤ Lupp i x + cupp i ↔ Ltot i.1 x + btot i.1 * u + ctot i.1 ≤ 0 := fun i x u ↦ by
    rw [show Lupp i x + cupp i = (-(Ltot i.1 x + ctot i.1)) / (btot i.1) by
      simp only [Lupp, cupp, smul_apply, smul_eq_mul]; ring, le_div_iff₀ i.2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let uLow : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Finset.univ.sup' hneLow fun i ↦ Llow i x + clow i
  let uUpp : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Finset.univ.inf' hneUpp fun i ↦ Lupp i x + cupp i
  have hIcc : ∀ x ∈ P.backwardReachableSet k.castSucc,
      P.admissibleControlSet k x = Set.Icc (uLow x) (uUpp x) := fun x hx ↦ by
    rcases ((P.mem_backwardReachableSet_castSucc_iff k x).1 hx).2 with ⟨u₀, hu₀⟩
    have hx0 : ∀ i, btot i = 0 → Ltot i x + ctot i ≤ 0 := fun i hbi ↦ by
      simpa only [hbi, zero_mul, add_zero] using (hadm_iff x u₀).1 hu₀ i
    ext u; rw [hadm_iff x u, Set.mem_Icc]; simp only [uLow, uUpp, Finset.sup'_le_iff,
      Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]
    refine ⟨fun hall ↦ ⟨fun i ↦ (hlow_iff i x u).2 (hall i.1),
      fun i ↦ (hupp_iff i x u).2 (hall i.1)⟩, fun ⟨hlo, hhi⟩ i ↦ ?_⟩
    rcases lt_trichotomy (btot i) 0 with hi | hi | hi
    · exact (hlow_iff ⟨i, hi⟩ x u).1 (hlo ⟨i, hi⟩)
    · simpa only [hi, zero_mul, add_zero] using hx0 i hi
    · exact (hupp_iff ⟨i, hi⟩ x u).1 (hhi ⟨i, hi⟩)
  have hneg_uUpp : ∀ x, -uUpp x = Finset.univ.sup' hneUpp fun i ↦ (-Lupp i) x + (-cupp i) := fun x ↦
    le_antisymm
      (neg_le.2 (Finset.le_inf' hneUpp _ fun i hi ↦ by
        have h := Finset.le_sup' (fun j ↦ (-Lupp j) x + (-cupp j)) hi
        rw [neg_apply] at h; linarith [h]))
      (Finset.sup'_le hneUpp _ fun i hi ↦ by
        have h := Finset.inf'_le (fun j ↦ Lupp j x + cupp j) hi
        rw [neg_apply]; linarith [h])
  let Mlow := Finset.univ.sup' hneLow fun i ↦ ‖Llow i‖
  let Mupp := Finset.univ.sup' hneUpp fun i ↦ ‖-Lupp i‖
  have hMlow_nn : 0 ≤ Mlow := by
    rcases hneLow with ⟨i₀, hi₀⟩
    exact (norm_nonneg (Llow i₀)).trans (Finset.le_sup' (fun i ↦ ‖Llow i‖) hi₀)
  refine ⟨uLow, uUpp, hIcc, convexOn_sup'_strongDual_affine hneLow Llow clow
    (convex_backwardReachableSet hcopp k.castSucc), by
      rw [show (fun x ↦ -uUpp x) = fun x ↦ Finset.univ.sup' hneUpp fun i ↦ (-Lupp i) x + (-cupp i)
        from funext hneg_uUpp]
      exact convexOn_sup'_strongDual_affine hneUpp _ _
        (convex_backwardReachableSet hcopp k.castSucc),
    fun _ _ ↦ ⟨1, one_pos, max Mlow Mupp + 1, by linarith [hMlow_nn, le_max_left Mlow Mupp],
      fun y₁ _ y₂ _ ↦ ⟨?_, ?_⟩⟩⟩
  · exact (abs_sup'_strongDual_affine_sub_le hneLow Llow clow y₁ y₂).trans
      (mul_le_mul_of_nonneg_right ((le_max_left Mlow Mupp).trans (by linarith)) (norm_nonneg _))
  · rw [show |uUpp y₁ - uUpp y₂| = |-uUpp y₁ - (-uUpp y₂)| by rw [← abs_neg]; congr 1; ring,
      hneg_uUpp, hneg_uUpp]
    exact (abs_sup'_strongDual_affine_sub_le hneUpp (fun i ↦ -Lupp i) (fun i ↦ -cupp i) y₁ y₂).trans
      (mul_le_mul_of_nonneg_right ((le_max_right Mlow Mupp).trans (by linarith)) (norm_nonneg _))

end RemarksAndBridges

end Papers.arxiv_2605_19089

end
